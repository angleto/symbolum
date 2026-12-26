package garden.xeno.symbolum.published

import java.io.IOException
import java.lang.management.ManagementFactory
import java.net.{StandardProtocolFamily, UnixDomainSocketAddress}
import java.nio.channels.{ClosedChannelException, FileChannel, OverlappingFileLockException, ServerSocketChannel, SocketChannel}
import java.nio.file.{Files, Path, StandardOpenOption}
import java.util.concurrent.atomic.AtomicReference
import java.util.concurrent.{CompletableFuture, Executors, TimeUnit}

import scala.annotation.tailrec
import scala.concurrent.duration.{DurationInt, FiniteDuration}
import scala.util.Using

import garden.xeno.symbolum.logic.Depth
import garden.xeno.symbolum.tactics.Check.Outcome

/**
 * The process that keeps the chain: it builds it once and answers [[Recheck]] at a socket, several
 * checks at a time, until it is told to stop, is idle for long, or can no longer be trusted.
 *
 * == When it can no longer be trusted, it ends ==
 *
 * It is replaced by a new one for the price of a chain, so nothing here tries to recover. Three
 * things end it: a check past its limit, whose thread nothing can stop because no search looks at a
 * clock; an `Error` out of a check, since one thrown while an object initialises leaves its class
 * dead for the rest of the process; and a file of the classpath that is no longer the one it
 * started from. In each, no new check is taken, the ones in hand are finished, and the check that
 * caused it, alone, is told there is no verdict.
 *
 * == Several at a time ==
 *
 * A report depends on the document and not on what the process does beside it. That was measured
 * before it was relied on, on 2026-12-25: four documents checked four at once and one by one, twice
 * each, gave the same bytes. One at a time was the first design, and its cost is that a search that
 * does not end takes the only slot with it.
 */
private[published] final class Resident private (address: Address, settings: Resident.Settings, intact: () => Boolean, say: String => Unit) {
  import Resident.*

  private val state = new AtomicReference(State(None, Vector.empty, Map.empty, 0, System.nanoTime()))
  private val chain = new CompletableFuture[Checking]
  private val ended = new CompletableFuture[Ended]
  private val slots = Executors.newFixedThreadPool(settings.slots, carrier(_))
  private val clock = Executors.newSingleThreadScheduledExecutor(carrier(_))

  /** Answer at `server` until there is a reason to end, and say which. */
  private def run(server: ServerSocketChannel, build: => Checking): Ended = {
    Thread.ofVirtual().start(() => accept(server))
    clock.scheduleWithFixedDelay(() => look(), settings.tick.toMillis, settings.tick.toMillis, TimeUnit.MILLISECONDS)
    say(s"process ${ProcessHandle.current.pid}, in ${address.directory}, is building the chain; questions wait for it")
    // Not on this thread, which waits for the end: told to stop, a process ends whatever it is doing.
    carrier { () =>
      try {
        val built = build
        state.updateAndGet(_.touchedNow)
        chain.complete(built)
        say(s"ready, ${settings.slots} checks at once")
      } catch {
        case fault: Throwable =>
          chain.completeExceptionally(fault)
          close(s"the chain did not build: $fault")
      }
    }.start()
    val why = ended.get()
    slots.shutdownNow()
    clock.shutdownNow()
    why
  }

  @tailrec private def accept(server: ServerSocketChannel): Unit = {
    val open =
      try {
        val caller = server.accept()
        Thread.ofVirtual().start(() => converse(caller))
        true
      } catch {
        case _: ClosedChannelException => false
        // Out of file descriptors, say. Asking again at once would spend a processor on it.
        case fault: IOException => say(s"a question could not be taken: $fault"); Thread.sleep(100); true
      }
    if (open) accept(server)
  }

  /** One caller, from its question to its answer. One that goes away costs nobody else anything. */
  private def converse(caller: SocketChannel): Unit =
    try Using.resource(caller) { _ =>
      val next = Wire.receiver(caller)
      next().foreach {
        case build +: _ if build != address.build => Wire.send(caller, Refused("the process there keeps another build"))
        case Vector(_, "status") => Wire.send(caller, Vector("said", shown))
        case Vector(_, "stop") =>
          Wire.send(caller, Vector("said", s"process ${ProcessHandle.current.pid} stopped"))
          ended.complete(Ended("told to stop", 0))
        case _ +: "check" +: names if !names.forall(Address.shared(_, settings.names)) =>
          Wire.send(caller, Refused(s"the process there writes the names of files in ${settings.names}, which has no way to write these"))
        case _ +: "check" +: directory +: arguments => check(caller, next, new Question(arguments, Path.of(directory)))
        case _ => Wire.send(caller, Refused("the process there did not understand the question"))
      }
    } catch { case _: IOException => () }

  private def check(caller: SocketChannel, next: () => Option[Vector[String]], question: Question): Unit = {
    if (!intact()) close(Replaced)
    val now = state.updateAndGet(_.taking(question, settings))
    // Whether it was taken is read off the state and not asked again: how many wait goes down on its
    // own as answers arrive, and the second look could say yes to a question the first left out.
    if (!now.questions.contains(question)) Wire.send(caller, Refused(now.closing.fold(Full)(why => s"the process there is ending: $why")))
    else
      try {
        Wire.send(caller, Taken)
        slots.execute(() => work(question))
        // A caller says nothing more, so the next thing heard from it is that it went away, and a
        // check nobody waits for is not started.
        Thread.ofVirtual().start { () =>
          next()
          if (!state.get.running.contains(question)) question.answer.complete(Gone)
        }
        Wire.send(caller, question.answer.get())
      } finally state.updateAndGet(_.without(question))
  }

  private def work(question: Question): Unit =
    if (!question.answer.isDone) {
      val answer =
        try {
          val checking = chain.get()
          // Asked again, because the chain can take minutes and whoever asked may have left in them.
          if (question.answer.isDone) Gone
          else {
            state.updateAndGet(_.starting(question, Running(Thread.currentThread.threadId, spent(Thread.currentThread.threadId))))
            val outcome = checking(question.arguments, question.directory)
            if (intact()) Answered(outcome) else { close(Replaced); NoVerdict(Replaced) }
          }
        } catch {
          case fault: Error => close(s"a check ended in $fault"); NoVerdict(s"the check ended in $fault")
          case fault: Exception => NoVerdict(s"the check ended in $fault")
        }
      question.answer.complete(answer)
      state.updateAndGet(_.finished(question))
    }

  /** Take nothing new and end when what is in hand is answered. The first reason is the one kept. */
  private def close(why: String): Unit =
    if (state.getAndUpdate(_.ending(why)).closing.isEmpty) say(s"ending: $why")

  /** What the clock does at each tick: the limit, the idle end, and the end of an ending process. */
  private def look(): Unit =
    try {
      val now = state.get
      val lost = now.running.filter { case (_, running) => spent(running.thread) - running.from > settings.limit.toNanos }.keySet
      if (lost.nonEmpty) {
        close(s"a check went past ${settings.limit.toCoarsest} of processor time")
        lost.foreach(_.answer.complete(
          NoVerdict(s"no answer in ${settings.limit.toCoarsest} of processor time; symbolum-check has no such limit")))
        // With every slot lost, nothing will ever start the ones that wait.
        if (lost.size == settings.slots) now.questions.foreach(_.answer.complete(NoVerdict("the process is ending, and no slot is left to check it")))
      }
      // Building is not idling: the time counts from when it could first have answered.
      if (chain.isDone && now.idle(settings.idle) && state.getAndUpdate(at => if (at.idle(settings.idle)) at.ending("idle") else at).idle(settings.idle))
        ended.complete(Ended(s"nothing asked for ${settings.idle.toCoarsest}", 0))
      now.closing.filter(_ => now.questions.forall(_.answer.isDone)).foreach { why =>
        // Answered and not yet sent is a caller that does not read, or one being written to now.
        if (now.questions.isEmpty) ended.complete(Ended(why, 1))
        else clock.schedule((() => ended.complete(Ended(why, 1))): Runnable, settings.grace.toMillis, TimeUnit.MILLISECONDS)
      }
    } catch { case fault: Throwable => ended.complete(Ended(s"its clock ended in $fault", 1)) }

  private def shown: String = {
    val now = state.get
    val runtime = Runtime.getRuntime
    val phase = now.closing.fold(if (chain.isDone) "ready" else "building the chain")(why => s"ending, $why")
    val up = TimeUnit.MILLISECONDS.toMinutes(ManagementFactory.getRuntimeMXBean.getUptime)
    s"process ${ProcessHandle.current.pid}, build ${address.build.take(16)}: $phase; ${now.running.size} of ${settings.slots} slots in use, " +
      s"${now.waiting} waiting, ${now.answered} answered; heap ${(runtime.totalMemory - runtime.freeMemory) >> 20} MB " +
      s"of ${runtime.maxMemory >> 20}; up $up minutes"
  }

  private def spent(thread: Long): Long = ManagementFactory.getThreadMXBean.getThreadCpuTime(thread)
}

private[published] object Resident {

  /** What checks one invocation of the command, asked from a directory. */
  type Checking = (Vector[String], Path) => Outcome

  /**
   * @param slots how many checks run at once
   * @param waiting how many more may wait for a slot
   * @param limit the processor time a check may take. Twenty times the heaviest document measured,
   *   45 s on 2026-12-25 in a process that had just started. Processor time and not the clock on the
   *   wall, because the same document took 17 minutes of that with the machine shared by a hundred
   *   others, and it was not a search that does not end. How long a caller waits is the caller's
   *   `--wait`.
   * @param idle how long without a question before it ends by itself
   * @param grace how long a caller has to read its answer once the process is ending
   * @param tick how often the clock looks
   * @param names what this process writes the names of files in
   */
  final case class Settings(
    slots: Int = 2,
    waiting: Int = 64,
    limit: FiniteDuration = 15.minutes,
    idle: FiniteDuration = 2.hours,
    grace: FiniteDuration = 10.seconds,
    tick: FiniteDuration = 1.second,
    names: String = Address.Names
  )

  /** Why the process ended, and the status it exits with: 0 where it was meant to. */
  final case class Ended(why: String, status: Int)

  /**
   * Keep what `chain` builds and answer at `address` until there is a reason to end; `Left`, with
   * `chain` never evaluated, where it cannot be kept there.
   *
   * The lock comes first, so of two started together one builds and the other says so at once, and
   * the socket second, so a question asked while the chain is building waits for it rather than
   * building another.
   */
  def serve(address: Address, settings: Settings, intact: () => Boolean, say: String => Unit)(chain: => Checking): Either[String, Ended] =
    Address.prepare(address.directory).toLeft(()).flatMap { _ =>
      Using.resource(FileChannel.open(address.lock, StandardOpenOption.CREATE, StandardOpenOption.WRITE)) { file =>
        if (!locked(file)) Left("a process already keeps this build's chain; --status says which")
        else {
          // A process that was killed leaves its socket behind, and nothing can bind where one is.
          Files.deleteIfExists(address.socket)
          val server = ServerSocketChannel.open(StandardProtocolFamily.UNIX)
          try {
            server.bind(UnixDomainSocketAddress.of(address.socket))
            Right(new Resident(address, settings, intact, say).run(server, chain))
          } catch { case fault: IOException => Left(s"it cannot answer at ${address.socket}: $fault") }
          finally {
            server.close()
            Files.deleteIfExists(address.socket)
          }
        }
      }
    }

  private def locked(file: FileChannel): Boolean =
    try Option(file.tryLock()).isDefined
    catch { case _: OverlappingFileLockException => false }

  // What the process answers. `Recheck` reads these.

  val Taken: Vector[String] = Vector("taken")
  def Refused(why: String): Vector[String] = Vector("refused", why)
  def NoVerdict(why: String): Vector[String] = Vector("none", why)
  def Answered(outcome: Outcome): Vector[String] =
    Vector("outcome", outcome.status.toString, outcome.out.size.toString) ++ outcome.out ++ outcome.err

  private val Gone = NoVerdict("nobody was waiting for it")
  private val Full = "as many checks are waiting there as may wait"
  private val Replaced = "a file it was started from is no longer the same"

  /** One check asked for: by identity, since two callers may ask for the same thing. */
  private final class Question(val arguments: Vector[String], val directory: Path) {
    val answer = new CompletableFuture[Vector[String]]
  }

  /** Where a check runs, and the processor time that thread had spent before it. */
  private final case class Running(thread: Long, from: Long)

  /**
   * @param closing why nothing new is taken
   * @param questions the ones whose answer has not been sent
   * @param running the ones on a slot, among them those answered without it because it passed the limit
   */
  private final case class State(
    closing: Option[String],
    questions: Vector[Question],
    running: Map[Question, Running],
    answered: Long,
    touched: Long
  ) {
    def waiting: Int = questions.count(question => !running.contains(question) && !question.answer.isDone)

    def taking(question: Question, settings: Settings): State =
      if (closing.isDefined || waiting >= settings.waiting) this
      else copy(questions = questions :+ question, touched = System.nanoTime())

    def starting(question: Question, at: Running): State = copy(running = running + (question -> at))
    def finished(question: Question): State = copy(running = running - question, answered = answered + 1, touched = System.nanoTime())
    def without(question: Question): State = copy(questions = questions.filterNot(_ == question))
    def touchedNow: State = copy(touched = System.nanoTime())
    def ending(why: String): State = if (closing.isDefined) this else copy(closing = Some(why))
    def idle(after: FiniteDuration): Boolean =
      closing.isEmpty && questions.isEmpty && running.isEmpty && System.nanoTime() - touched > after.toNanos
  }

  /**
   * With the stack a check runs on wherever it is made, so that `Depth.within` stays on the thread
   * whose processor time the limit counts; and none of them keeps the process alive, whatever it runs.
   */
  private def carrier(work: Runnable): Thread = Depth.thread("symbolum-recheck")(work)
}
