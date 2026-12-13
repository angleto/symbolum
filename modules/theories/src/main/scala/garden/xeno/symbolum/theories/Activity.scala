package garden.xeno.symbolum.theories

import java.io.PrintStream
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicInteger
import scala.jdk.CollectionConverters.*
import scala.annotation.tailrec
import scala.util.control.NonFatal

/**
 * What the system is doing right now, so a run that takes a long time can be told from one that is
 * stuck.
 *
 * Until this existed a long run said nothing until it ended. Measured on 2026-12-11: a probe
 * putting 708 claims to `Prove` ran 38 minutes with no output, the only sign of life a JVM at 191%
 * CPU in `ps`; inside `SweepSpec`, 1062 seconds of one suite, nothing said which claim was being
 * tried; and a single `Ask` on a claim that reaches a bound of `LINARITH` said nothing until it
 * refused.
 *
 * == How it works ==
 *
 * Code that does a unit of work names it with [[Activity.within]], and a pass over many items opens
 * a [[Activity.Batch]] and advances it per item. Both are records in a [[Activity.Register]], one
 * stack of frames per thread, and recording costs a list cons and a map write: nothing is printed
 * and nothing is rendered there. Beside the stack each thread has a [[Activity.Run]], its outermost
 * units one after another with pauses no longer than [[Activity.GapSeconds]], which is what makes a
 * loop of short units as visible as one long unit. A daemon thread, the [[Activity.Heartbeat]], looks
 * at the register once a second and prints, at most once per period, only when an open batch or a
 * busy thread's run is older than that period. Then it prints, on standard error, one line per open
 * batch (how many of how many, and for how long) and one per busy thread: how many units its run
 * has finished and since when, the unit it started with and the innermost one it is in, each with
 * its age.
 *
 * So a run shorter than the period prints nothing at all, which is most of the suite, and a long
 * one prints a status every period until it ends. That is the trade the suite log asks for: a
 * healthy log that grows lines nobody needs is how a reader stops reading it, and
 * `tools/sbt fatalWarnings` is written around the same cost.
 *
 * == The period ==
 *
 * A minute by default, and [[Activity.HeartbeatProperty]] sets it in seconds, with `0` turning the
 * heartbeat off. A minute because that is the length past which the question "slow or stuck" was
 * asked, and below which an answer arrives before anybody has wondered. The status a reader sees is
 * therefore at most one period old.
 *
 * == What it is not ==
 *
 * **Standard error and never standard output.** The language server speaks its protocol on standard
 * output, and a document checker or `Ask` prints its answer there for a program to read.
 *
 * **An observer that cannot break what it observes.** Rendering a unit's detail runs on the
 * heartbeat's thread, from a closure the unit left, and a closure that throws is reported as such
 * on that line rather than propagated; the thread recording a frame only ever conses and writes a
 * map entry. A heartbeat that cannot render a detail costs a line, never a proof.
 *
 * **Not a profiler.** The ages are wall-clock times of units still open, not an account of where
 * the time went. A unit that finishes inside one period is never seen.
 */
object Activity {

  /** The system property that sets the heartbeat's period, in seconds; `0` turns it off. */
  val HeartbeatProperty: String = "symbolum.heartbeat"

  /** The period when [[HeartbeatProperty]] is not set. */
  val DefaultSeconds: Int = 60

  /** A detail longer than this is cut, so one enormous goal cannot fill the log. */
  val DetailLimit: Int = 200

  /** Busy threads named on one status, the oldest first; the rest are counted. */
  val ThreadsShown: Int = 4

  /**
   * The longest pause between two units on one thread that still counts them as one run.
   *
   * A corpus is a loop of short units, each well under a period: `ReachSpec` puts a statement to the
   * prover at a time, and in the whole suite of 2026-12-13 it ran its minute and a half with nothing
   * printed, because no single unit was ever a minute old. What is long there is the run, so the
   * register keeps one per thread, from the first outermost unit after a pause to now. Five seconds
   * is far above the bookkeeping between two items of a loop and far below a period, so a run is a
   * loop and a thread that went idle and came back is a new one.
   */
  val GapSeconds: Int = 5

  /** A thread's outermost units one after another: when the first began, how many have ended, when the last did. */
  final case class Run(started: Long, finished: Int, lastEnded: Long)

  /** One unit of work open on one thread: what it is, a detail rendered only when printed, and when it began. */
  final case class Frame(what: String, detail: () => String, started: Long)

  /** A pass over a known number of items, advanced as each one is done. */
  final class Batch private[Activity] (val title: String, val total: Int, val started: Long) {
    private val count = new AtomicInteger

    /** One more item done. */
    def advance(): Unit = { count.incrementAndGet(); () }

    /** How many are done. */
    def done: Int = count.get
  }

  /**
   * The open units of every thread, and the open batches.
   *
   * A class rather than state in the object, so a test can build one over a clock it controls and
   * read what a heartbeat would print without waiting a period or sharing the process's register.
   */
  final class Register(val clock: () => Long) {
    private val stacks = new ConcurrentHashMap[Thread, List[Frame]]
    private val runs = new ConcurrentHashMap[Thread, Run]
    private val batches = ConcurrentHashMap.newKeySet[Batch]()
    private val gap = GapSeconds * 1000000000L

    /** `body`, recorded as the unit `what` on this thread for as long as it runs. */
    def within[A](what: String, detail: () => String)(body: => A): A = {
      val thread = Thread.currentThread
      val outer = Option(stacks.get(thread)).getOrElse(Nil)
      val now = clock()
      // An outermost unit continues the thread's run when the last one ended under a gap ago, and
      // starts one otherwise. Only this thread writes its own entries, in both maps.
      val run =
        if (outer.nonEmpty) None
        else {
          val current = Option(runs.get(thread)).filter(previous => now - previous.lastEnded <= gap)
            .getOrElse(Run(now, 0, now))
          runs.put(thread, current)
          Some(current)
        }
      stacks.put(thread, Frame(what, detail, now) :: outer)
      try body
      finally {
        if (outer.isEmpty) stacks.remove(thread) else stacks.put(thread, outer)
        run.foreach(current => runs.put(thread, current.copy(finished = current.finished + 1, lastEnded = clock())))
      }
    }

    /** `body`, given a batch of `total` items that is open for as long as it runs. */
    def batch[A](title: String, total: Int)(body: Batch => A): A = {
      val opened = new Batch(title, total, clock())
      batches.add(opened)
      try body(opened)
      finally { batches.remove(opened); () }
    }

    /**
     * What a heartbeat prints now: nothing when every open batch, and every busy thread's run, is
     * younger than `period` nanoseconds, otherwise a line per batch and per busy thread.
     *
     * A thread is busy while a unit is open on it, and busy since its run began; a run of one unit
     * is that unit, so a single long unit is reported as it always was. A thread between two units
     * of a run is not named, and nothing is lost by that: a gap is a few milliseconds of a loop's
     * bookkeeping, and the next look finds it inside the next unit.
     */
    def status(period: Long): Vector[String] = {
      val now = clock()
      // A run whose thread went idle for longer than a gap is over, and this is where it is let go,
      // so the map holds the threads busy recently rather than every thread that ever recorded.
      runs.asScala.foreach { case (thread, run) =>
        if (!stacks.containsKey(thread) && now - run.lastEnded > gap) runs.remove(thread, run)
      }
      val open = batches.asScala.toVector.sortBy(_.started)
      val busy = stacks.asScala.toVector
        .collect { case (thread, frames) if frames.nonEmpty =>
          val run = Option(runs.get(thread)).filter(_.started <= frames.last.started)
          (thread, frames, run.fold(frames.last.started)(_.started), run.fold(0)(_.finished))
        }
        .sortBy(_._3)
      val oldest = (open.map(_.started) ++ busy.map(_._3)).minOption
      oldest match {
        case Some(started) if now - started >= period =>
          val since = s"[symbolum ${age(now - started)}]"
          val passes = open.map(batch => s"$since ${batch.title}: ${batch.done} of ${batch.total}, ${age(now - batch.started)}")
          val threads = busy.take(ThreadsShown).map { case (thread, frames, busySince, finished) =>
            val first = frames.last
            val inner = frames.head
            val path =
              if (frames.size == 1) s"${first.what} ${age(now - first.started)}"
              else s"${first.what} ${age(now - first.started)} > ${inner.what} ${age(now - inner.started)}"
            val sofar = if (finished == 0) "" else s"$finished done in ${age(now - busySince)}, now "
            val detail = rendered(if (inner.detail eq NoDetail) first.detail else inner.detail)
            s"$since ${thread.getName}: $sofar$path${if (detail.isEmpty) "" else s": $detail"}"
          }
          val more = busy.size - ThreadsShown
          passes ++ threads ++ (if (more > 0) Vector(s"$since and $more more thread(s) busy") else Vector.empty)
        case _ => Vector.empty
      }
    }
  }

  /** The detail of a unit that has none of its own. */
  val NoDetail: () => String = () => ""

  /** A detail rendered for a status line: cut at [[DetailLimit]], one line, and never an exception. */
  private[theories] def rendered(detail: () => String): String = {
    val text =
      try detail()
      catch { case NonFatal(failure) => s"<the detail could not be rendered: ${failure.getClass.getSimpleName}>" }
    val oneLine = text.replaceAll("\\s+", " ").trim
    if (oneLine.length <= DetailLimit) oneLine else oneLine.take(DetailLimit) + "..."
  }

  /** Nanoseconds as a reader reads an age: `42s`, `6m10s`, `1h02m`. */
  private[theories] def age(nanoseconds: Long): String = {
    val seconds = nanoseconds / 1000000000L
    if (seconds < 60) s"${seconds}s"
    else if (seconds < 3600) f"${seconds / 60}%dm${seconds % 60}%02ds"
    else f"${seconds / 3600}%dh${seconds % 3600 / 60}%02dm"
  }

  /**
   * The period read from the setting it is given: seconds as a whole number, `0` for none, and a
   * value that is neither refused by name, since a typo silently read as the default would be a
   * heartbeat nobody asked for, or none where one was.
   */
  private[theories] def periodFrom(setting: Option[String]): Option[Long] =
    setting match {
      case None => Some(DefaultSeconds * 1000000000L)
      case Some(text) =>
        text.trim.toIntOption.filter(_ >= 0) match {
          case Some(0) => None
          case Some(seconds) => Some(seconds * 1000000000L)
          case None =>
            throw new IllegalArgumentException(
              s"$HeartbeatProperty is '$text', and it has to be a whole number of seconds, 0 for none")
        }
    }

  /**
   * The thread that prints a register's status once per period, on its own and as a daemon, so it
   * never keeps a JVM alive.
   */
  final class Heartbeat(register: Register, period: Long, out: PrintStream) extends Thread("symbolum-heartbeat") {
    setDaemon(true)

    /**
     * It looks once a second and prints at most once a period. Sleeping a whole period between
     * looks put the first line between one and two periods after the unit began, seen on
     * 2026-12-13 at a period of five seconds: the first look found the unit a hair younger than
     * the period, so a unit that began a minute ago waited for a second minute to be named.
     */
    override def run(): Unit =
      try looked(Never)
      catch { case _: InterruptedException => () }

    private val Never = Long.MinValue

    /** One look, then the next, carrying when a line was last printed. */
    @tailrec private def looked(printed: Long): Unit = {
      Thread.sleep(math.min(period / 1000000L, 1000L).max(1L))
      val now = register.clock()
      val printedNow =
        if (printed != Never && now - printed < period) false
        else
          try {
            val lines = register.status(period)
            lines.foreach(out.println)
            lines.nonEmpty
          } catch { case NonFatal(_) => false }
      looked(if (printedNow) now else printed)
    }
  }

  /** The process's register, over the JVM's monotonic clock. */
  val register: Register = new Register(() => System.nanoTime())

  /**
   * Started the first time anything is recorded, and only if the period is not `0`. With the
   * heartbeat off nothing is recorded either, since nobody would read it: a run is let go by the
   * status that finds it idle, so recording with no status would keep one per thread for the life
   * of the process.
   */
  private lazy val heartbeat: Option[Heartbeat] =
    periodFrom(Option(System.getProperty(HeartbeatProperty))).map { period =>
      val beating = new Heartbeat(register, period, System.err)
      beating.start()
      beating
    }

  /** `body`, recorded in the process's register as the unit `what`, with `detail` printed if it runs long. */
  def within[A](what: String, detail: => String)(body: => A): A =
    if (heartbeat.isEmpty) body else register.within(what, () => detail)(body)

  /** `body`, recorded as the unit `what`, with no detail. */
  def within[A](what: String)(body: => A): A =
    if (heartbeat.isEmpty) body else register.within(what, NoDetail)(body)

  /** `body`, given a batch of `total` items in the process's register. */
  def batch[A](title: String, total: Int)(body: Batch => A): A =
    if (heartbeat.isEmpty) body(new Batch(title, total, 0L)) else register.batch(title, total)(body)
}
