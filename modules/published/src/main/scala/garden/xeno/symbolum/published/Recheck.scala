package garden.xeno.symbolum.published

import java.io.IOException
import java.net.{StandardProtocolFamily, UnixDomainSocketAddress}
import java.nio.channels.SocketChannel
import java.nio.file.{Files, Path}
import java.util.concurrent.{CompletableFuture, ExecutionException, TimeUnit, TimeoutException}

import scala.concurrent.duration.{DurationInt, FiniteDuration}
import scala.util.Using

import garden.xeno.symbolum.tactics.Check.Outcome
import garden.xeno.symbolum.tactics.Elaborate

/**
 * [[Check]] for a document that is being written: `bin/symbolum-recheck --serve` once, in a terminal
 * of its own, and after each edit `bin/symbolum-recheck [--json] FILE...`, which prints what
 * `symbolum-check` prints and exits as it exits, without building the chain again.
 *
 * Only a process of this very build is asked ([[Address.build]]). With none there, or one that
 * takes no more, the check is made here as `symbolum-check` makes it, and the error stream says so:
 * whoever asks wants a verdict, and it is the same one, later.
 *
 * == What it exits with ==
 *
 * Asked for a check, 0, 1 and 2 are `symbolum-check`'s, and two are its own that say nothing about the
 * document. 3 is `--wait` run out. 4 is no verdict: the check passed the limit, or ended in a fault,
 * or the process ended before it answered. `symbolum-check` ends with 1 on a fault, which is also
 * its status for a document that does not check; here the two are told apart.
 *
 * With `--serve`, 0 is an end it was meant to have, 1 one it was not, 2 that it never began, and 3 an
 * exhausted heap, which is the JVM's own: the launcher tells it to end there, on whatever thread
 * it happened, since what a thread had half done when the memory ran out is not to be relied on.
 * So whatever keeps it up starts another after anything but 0 and 2.
 */
object Recheck {

  val Late = 3
  val NoVerdict = 4

  /**
   * How long a caller waits for its answer when it does not say. The slowest chain measured took 50
   * minutes and the slowest document 18, on 2026-12-25 with a hundred other processes at work.
   */
  private[published] val Patience = 2.hours

  /** How long a process has to say that it takes the question, which costs it nothing. */
  private val Handshake = 1.minute

  private val Usage = Outcome(2, Vector.empty, Vector(
    "usage: symbolum-recheck [--wait SECONDS] [--json] FILE...",
    "       symbolum-recheck --serve [SLOTS] | --status | --stop"))

  def main(arguments: Array[String]): Unit = {
    val outcome = command(arguments.toVector, Address.here(), Path.of("").toAbsolutePath, System.err.println)
    outcome.out.foreach(println)
    outcome.err.foreach(System.err.println)
    sys.exit(outcome.status)
  }

  /** What `main` does, but for where it is and what it prints on. */
  private[published] def command(arguments: Vector[String], setting: Address.Setting, from: Path, say: String => Unit): Outcome =
    arguments match {
      case "--serve" +: rest => serve(rest, setting, say)
      case others => run(others, setting.address, from, say)(Check.run(_, from))
    }

  private def serve(options: Vector[String], setting: Address.Setting, say: String => Unit): Outcome = {
    val asked = if (options.isEmpty) Some(Resident.Settings().slots) else Option.when(options.size == 1)(options.head).flatMap(_.toIntOption)
    asked.filter(_ >= 2).fold(Usage.copy(err = Usage.err :+ "SLOTS is how many checks run at once, 2 or more")) { slots =>
      // Before the digest, so that a file replaced while it is read is seen as replaced.
      val stamps = setting.stamps
      setting.address.flatMap(Resident.serve(_, Resident.Settings(slots), () => setting.stamps == stamps, say) {
        Elaborate.standard
        (files, from) => Check.run(files, from)
      }).fold(why => Outcome(2, Vector.empty, Vector(why)), ended => Outcome(ended.status, Vector.empty, Vector(s"ended: ${ended.why}")))
    }
  }

  /**
   * What the command prints and the status it exits with, without the process. `cold` is the check
   * made here, `say` what tells the caller so before it starts, since it takes a while.
   *
   * A fault of this process ends it with [[NoVerdict]] as well: Java's own status for one is 1.
   */
  private[published] def run(
    arguments: Vector[String],
    address: => Either[String, Address],
    from: Path,
    say: String => Unit,
    handshake: FiniteDuration = Handshake
  )(cold: Vector[String] => Outcome): Outcome =
    try answer(arguments, address, from, say, handshake)(cold)
    catch { case fault: Throwable => Outcome(NoVerdict, Vector.empty, Vector(s"no verdict: $fault")) }

  private def answer(arguments: Vector[String], address: => Either[String, Address], from: Path, say: String => Unit, handshake: FiniteDuration)(
    cold: Vector[String] => Outcome
  ): Outcome = arguments match {
    case Vector(verb @ ("--status" | "--stop")) =>
      address.fold(NotTaken(_), ask(_, Vector(verb.drop(2)), handshake)) match {
        case Said(text) => Outcome(0, Vector(text), Vector.empty)
        case NotTaken(why) => Outcome(1, Vector.empty, Vector(why))
        case other => Outcome(1, Vector.empty, Vector(s"not an answer to $verb: $other"))
      }
    case "--wait" +: seconds +: files if files.nonEmpty && seconds.toIntOption.exists(_ > 0) =>
      check(files, address, from, say, handshake, seconds.toInt.seconds)(cold)
    case files if files.nonEmpty && !files.contains("--wait") => check(files, address, from, say, handshake, Patience)(cold)
    case _ => Usage
  }

  /**
   * All of it within `wait`: telling which build this is, asking, and the check made here where
   * nobody was asked. Until 2026-12-26 only the asking was, and `--wait 20` with no process there was
   * still running after 300 seconds on a document whose check does not end.
   */
  private def check(files: Vector[String], address: => Either[String, Address], from: Path, say: String => Unit, handshake: FiniteDuration, wait: FiniteDuration)(
    cold: Vector[String] => Outcome
  ): Outcome =
    within(wait) {
      val reply = files.find(ownTo(_, from)).map(file => NotTaken(s"$file is a name of this process alone"))
        .getOrElse(address.fold(NotTaken(_), ask(_, "check" +: from.toString +: files, handshake)))
      reply match {
        case Verdict(outcome) => outcome
        case NotTaken(why) => say(s"$why; checking here, which builds the chain first"); cold(files)
        case Lost(why) => Outcome(NoVerdict, Vector.empty, Vector(s"no verdict: $why"))
        case Said(text) => Outcome(NoVerdict, Vector.empty, Vector(s"no verdict: the process said $text"))
      }
    }.getOrElse(Outcome(Late, Vector.empty,
      Vector(s"no answer in ${wait.toSeconds} s; a process that was asked may go on with the check, and one made here ends with this command")))

  /**
   * Whether `file` can name one thing in this process and another in the one that is asked: the
   * streams and the processes, as `/dev/stdin`, and a name this one does not write as others do.
   */
  private def ownTo(file: String, from: Path): Boolean = {
    def stream = Vector("/dev", "/proc").exists(from.resolve(file).normalize.startsWith(_))
    !Address.shared(s"$from$file", Address.Names) || stream
  }

  private sealed trait Reply
  private final case class Verdict(outcome: Outcome) extends Reply
  private final case class Said(text: String) extends Reply
  /** Nobody has the question, so nothing of it is running anywhere. */
  private final case class NotTaken(why: String) extends Reply
  /** Somebody had it, and there is no answer. */
  private final case class Lost(why: String) extends Reply

  private def ask(address: Address, question: Vector[String], handshake: FiniteDuration): Reply =
    if (!Files.exists(address.directory)) NotTaken(nobody(address))
    else Address.refusal(address.directory).fold(converse(address, question, handshake))(NotTaken(_))

  /** With the place, because one started where the environment named another is not found from here. */
  private def nobody(address: Address): String = s"no process keeps this build's chain in ${address.directory}"

  private def converse(address: Address, question: Vector[String], handshake: FiniteDuration): Reply =
    Using.resource(SocketChannel.open(StandardProtocolFamily.UNIX)) { channel =>
      val next = Wire.receiver(channel)
      val taken =
        try within(handshake) {
          channel.connect(UnixDomainSocketAddress.of(address.socket))
          Wire.send(channel, address.build +: question)
          next()
        } catch { case _: IOException => Some(Option.empty) }
      taken match {
        case Some(Some(Resident.Taken)) =>
          next().flatMap(verdict).getOrElse(Lost("the process ended before it answered"))
        case Some(Some(Vector("said", text))) => Said(text)
        case Some(Some(Vector("refused", why))) => NotTaken(why)
        case Some(_) => NotTaken(nobody(address))
        case _ => NotTaken(s"the process there did not answer in ${handshake.toSeconds} s")
      }
    }

  private def verdict(message: Vector[String]): Option[Reply] = message match {
    case Vector("none", why) => Some(Lost(why))
    case "outcome" +: status +: printed +: lines =>
      for (code <- status.toIntOption; out <- printed.toIntOption if out <= lines.size) yield
        Verdict(Outcome(code, lines.take(out), lines.drop(out)))
    case _ => Option.empty
  }

  /**
   * `body` on a thread of its own, and nothing where it is not done in time; what it throws is thrown
   * here. Out of time, its thread is interrupted, which closes the socket it reads from: the process
   * then knows that nobody waits, and does not start what it has not started.
   */
  private def within[A](time: FiniteDuration)(body: => A): Option[A] = {
    val done = new CompletableFuture[A]
    val working = Thread.ofVirtual().start { () =>
      try done.complete(body)
      catch { case fault: Throwable => done.completeExceptionally(fault) }
    }
    try Some(done.get(time.toMillis, TimeUnit.MILLISECONDS))
    catch {
      case _: TimeoutException => working.interrupt(); Option.empty
      case fault: ExecutionException => throw fault.getCause
    }
  }
}
