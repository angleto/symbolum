package garden.xeno.symbolum.theories

import java.io.PrintStream
import java.util.concurrent.atomic.{AtomicInteger, AtomicReference}
import scala.annotation.tailrec
import scala.util.control.NonFatal

import garden.xeno.symbolum.logic.Depth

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
 * stack of frames per thread, and recording costs a list cons and a swap of one reference: nothing
 * is printed and nothing is rendered there. Beside the stack each thread has a [[Activity.Run]], its outermost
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
 * == When the thread lives ==
 *
 * From the first unit or batch recorded until nothing is: no unit open, no batch open, and no run
 * that a next unit could still continue, which is [[Activity.GapSeconds]] after the last unit
 * ended. The thread looks once a second, so it is gone about six seconds after the work is, and the
 * next unit recorded starts another. A process that ends with its main sees no difference.
 *
 * It ends because a JVM can outlive a main. sbt runs one inside its own launcher, in a class loader
 * made for it, and a live thread keeps the loader of the class it runs, with every static in it: a
 * finished chain of theories, about 570 MB. The thread never ended at first, and on 2026-12-25 the
 * fourth main in one launcher of 2048 MB died of `OutOfMemoryError`; with the heartbeat off the same
 * four came back to the heap they started from, so nothing else held them.
 *
 * **No unit is left without a thread**, and the reason is in the shape of [[Activity.Register]]
 * rather than in a second check. What is recorded and whether a thread is looking are one value,
 * replaced in one step, so a unit recorded and the thread's decision to end cannot overlap; one
 * comes first:
 *
 *  - the unit first: the decision reads a register that holds it, and the thread stays;
 *  - the decision first: the unit's own step finds that nobody is looking, says that somebody is, and
 *    the thread that took that step starts the next heartbeat before its unit's work begins;
 *  - two units after the decision, on two threads: only the earlier finds nobody looking, so one
 *    heartbeat is started and not two. It sees the later unit as well, which may have been at work
 *    for the moment it takes the other thread to start it;
 *  - a unit that ends beside the decision: either it is still open there, and the thread stays, or it
 *    has just ended, and its run keeps the thread for a gap.
 *
 * What is outside that argument is a thread that cannot be started, or that dies. Either says that
 * nobody is looking, so the next unit recorded, an inner one included, starts another; the units
 * already open have no heartbeat until then.
 *
 * **Why it waits for the runs and not only for the open units.** Ending at the first look that finds
 * nothing open would let go five seconds sooner, and would tie the looks to the units: in a loop of
 * half a second of work and a second of pause, each new thread would look one second after a unit
 * began, which is always in a pause, and the run would go unnamed however long it lasted. As it is,
 * whatever a new thread finds was recorded after the one before it ended, so it carries nothing over
 * and the status is still at most one per period.
 *
 * **Why not an executor whose worker times out.** It moves the question without answering it: a
 * repeating look keeps its worker for ever, so it has to be cancelled when nothing is recorded and
 * scheduled again by the next unit, which is the same decision over the same state. One delayed look
 * per run needs no decision, and keeps the worker, and the chain with it, for a period after the
 * last run began: a minute rather than six seconds.
 *
 * == What it is not ==
 *
 * **Standard error and never standard output.** The language server speaks its protocol on standard
 * output, and a document checker or `Ask` prints its answer there for a program to read.
 *
 * **An observer that cannot break what it observes.** Rendering a unit's detail runs on the
 * heartbeat's thread, from a closure the unit left, and a closure that throws is reported as such
 * on that line rather than propagated; the thread recording a frame only ever conses and swaps a
 * reference. A heartbeat that cannot render a detail costs a line, never a proof, and one whose
 * thread the system refuses to start costs the lines and not the unit.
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

  /** What one thread is doing: the run it is in, and the units open on it now, the innermost first. */
  private final case class Track(run: Run, frames: List[Frame])

  /** [[GapSeconds]] as the clock counts. */
  private val Gap: Long = GapSeconds * 1000000000L

  /**
   * Everything a register holds, with whether a heartbeat is `looking` at it, as one value.
   *
   * One value and not a map beside a flag, because the two are only ever right together: `looking`
   * is true whenever anything is recorded, and each step below keeps that by itself.
   */
  private final case class Held(tracks: Map[Thread, Track], batches: Set[Batch], looking: Boolean) {

    /**
     * With `frame` open on `thread`. An outermost unit continues the thread's run when the last one
     * ended under a gap ago, and starts one otherwise.
     */
    def opened(thread: Thread, frame: Frame): Held = {
      val track = tracks.get(thread)
        .filter(last => last.frames.nonEmpty || frame.started - last.run.lastEnded <= Gap)
        .getOrElse(Track(Run(frame.started, 0, frame.started), Nil))
      copy(tracks = tracks.updated(thread, track.copy(frames = frame :: track.frames)), looking = true)
    }

    /**
     * With the innermost unit of `thread` ended at `now`. The thread is always here: its units close
     * in the order they nest, and only a track with none open is ever let go.
     */
    def closed(thread: Thread, now: Long): Held = {
      val track = tracks(thread)
      val outer = track.frames.drop(1)
      val run = if (outer.isEmpty) track.run.copy(finished = track.run.finished + 1, lastEnded = now) else track.run
      copy(tracks = tracks.updated(thread, Track(run, outer)))
    }

    /** With `batch` open. */
    def opened(batch: Batch): Held = copy(batches = batches + batch, looking = true)

    /** With `batch` ended. */
    def closed(batch: Batch): Held = copy(batches = batches - batch)

    /**
     * Without the runs whose thread went idle for longer than a gap, which are over: what is left is
     * the threads busy recently rather than every thread that ever recorded.
     */
    def lapsed(now: Long): Held = {
      val recent = tracks.filter { case (_, track) => track.frames.nonEmpty || now - track.run.lastEnded <= Gap }
      if (recent.size == tracks.size) this else copy(tracks = recent)
    }

    /** What is left at `now`, with nobody looking if that is nothing. */
    def rested(now: Long): Held = {
      val left = lapsed(now)
      if (left.tracks.isEmpty && left.batches.isEmpty) left.unwatched else left
    }

    /** With nobody looking. */
    def unwatched: Held = copy(looking = false)
  }

  /**
   * The open units of every thread, and the open batches.
   *
   * A class rather than state in the object, so a test can build one over a clock it controls and
   * read what a heartbeat would print without waiting a period or sharing the process's register.
   *
   * `beat` starts a thread that looks at the register it is given. It is called on the thread that
   * recorded something nobody was looking at, once for each time that happens. A register without
   * one is looked at by whoever holds it, and since it could not start another thread it lets none
   * end.
   */
  final class Register(val clock: () => Long, beat: Option[Register => Unit] = None) {
    private val held = new AtomicReference(Held(Map.empty, Set.empty, looking = false))

    /** `body`, recorded as the unit `what` on this thread for as long as it runs. */
    def within[A](what: String, detail: () => String)(body: => A): A = {
      val thread = Thread.currentThread
      val frame = Frame(what, detail, clock())
      val before = held.getAndUpdate(_.opened(thread, frame))
      try {
        watched(before)
        body
      } finally {
        val now = clock()
        held.updateAndGet(_.closed(thread, now)); ()
      }
    }

    /** `body`, given a batch of `total` items that is open for as long as it runs. */
    def batch[A](title: String, total: Int)(body: Batch => A): A = {
      val batch = new Batch(title, total, clock())
      val before = held.getAndUpdate(_.opened(batch))
      try {
        watched(before)
        body(batch)
      } finally { held.updateAndGet(_.closed(batch)); () }
    }

    /**
     * Starts a heartbeat if nobody was looking `before` the step just taken, which says that
     * somebody is.
     *
     * Everything thrown is caught, errors included, because the one to expect is one: a system out
     * of threads answers `Thread.start` with `OutOfMemoryError`. The unit this is called for goes
     * on, and the next one tries again.
     */
    private def watched(before: Held): Unit =
      if (!before.looking) beat.foreach { start =>
        try start(this)
        catch { case _: Throwable => unwatched() }
      }

    /** Says that nobody is looking, for a heartbeat that did not start or did not end by [[letGo]]. */
    private[theories] def unwatched(): Unit = { held.updateAndGet(_.unwatched); () }

    /**
     * Whether the heartbeat that asks is to end, because nothing is recorded any more.
     *
     * Deciding it and saying that nobody is looking are one step, so what is recorded next finds
     * that said, and starts another.
     */
    private[theories] def letGo(): Boolean =
      beat.nonEmpty && {
        val now = clock()
        !held.updateAndGet(_.rested(now)).looking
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
      val Held(tracks, batches, _) = held.updateAndGet(_.lapsed(now))
      val open = batches.toVector.sortBy(_.started)
      val busy = tracks.toVector
        .collect { case (thread, Track(run, frames)) if frames.nonEmpty => (thread, frames, run.started, run.finished) }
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
   * never keeps a JVM alive. It ends when the register lets it go, so that it does not keep a class
   * loader alive either.
   *
   * It has the stack a claim is read on, because it prints one. Seen on 2026-12-26 on the JVM's own: a
   * claim more than 8000 levels deep, which its prover settled, ended this thread with a
   * `StackOverflowError`.
   */
  final class Heartbeat(register: Register, period: Long, out: PrintStream)
    extends Thread(None.orNull, None.orNull, "symbolum-heartbeat", Depth.Stack) {
    setDaemon(true)

    /**
     * It looks once a second and prints at most once a period. Sleeping a whole period between
     * looks put the first line between one and two periods after the unit began, seen on
     * 2026-12-13 at a period of five seconds: the first look found the unit a hair younger than
     * the period, so a unit that began a minute ago waited for a second minute to be named.
     */
    override def run(): Unit =
      try looked(Never)
      catch {
        case ended: Throwable =>
          // Not let go but interrupted, or killed by what it rendered: the register is told, or it
          // would go on saying that somebody is looking.
          register.unwatched()
          ended match {
            case _: InterruptedException => ()
            case failure => throw failure
          }
      }

    private val Never = Long.MinValue

    /** One look, then the next until the register lets go, carrying when a line was last printed. */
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
      if (!register.letGo()) looked(if (printedNow) now else printed)
    }
  }

  /**
   * This process's period, read when something is first recorded. With none nothing is recorded
   * either, since nobody would read it: a run is let go by the look that finds it over, so recording
   * with nobody looking would keep one per thread for the life of the process.
   */
  private lazy val period: Option[Long] = periodFrom(Option(System.getProperty(HeartbeatProperty)))

  /** Where every heartbeat of this process prints: standard error as it was when the first started. */
  private lazy val out: PrintStream = System.err

  /** The process's register, over the JVM's monotonic clock. */
  val register: Register =
    new Register(() => System.nanoTime(), Some(looked => period.foreach(new Heartbeat(looked, _, out).start())))

  /** `body`, recorded in the process's register as the unit `what`, with `detail` printed if it runs long. */
  def within[A](what: String, detail: => String)(body: => A): A =
    if (period.isEmpty) body else register.within(what, () => detail)(body)

  /** `body`, recorded as the unit `what`, with no detail. */
  def within[A](what: String)(body: => A): A =
    if (period.isEmpty) body else register.within(what, NoDetail)(body)

  /** `body`, given a batch of `total` items in the process's register. */
  def batch[A](title: String, total: Int)(body: Batch => A): A =
    if (period.isEmpty) body(new Batch(title, total, 0L)) else register.batch(title, total)(body)
}
