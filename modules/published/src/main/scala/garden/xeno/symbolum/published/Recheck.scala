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
 * Two statuses are its own, and neither says anything about the document. 3 is `--wait` run out: the
 * check may still be going on there. 4 is no verdict: the check passed the limit, or ended in a fault,
 * or the process ended before it answered. `symbolum-check` ends with 1 on a fault, which is also
 * its status for a document that does not check; here the two are told apart.
 */
object Recheck {

  val Late = 3
  val NoVerdict = 4

  /**
   * How long a caller waits for its answer when it does not say. The slowest chain measured took 50
   * minutes and the slowest document 18, on 2026-12-25 with a hundred other processes at work.
   */
  private val Patience = 2.hours

  /** How long a process has to say that it takes the question, which costs it nothing. */
  private val Handshake = 1.minute

  private val Usage = Outcome(2, Vector.empty, Vector(
    "usage: symbolum-recheck [--wait SECONDS] [--json] FILE...",
    "       symbolum-recheck --serve [SLOTS] | --status | --stop"))

  def main(arguments: Array[String]): Unit = {
    val outcome = arguments.toVector match {
      case "--serve" +: rest => serve(rest)
      case others => run(others, Address.standard(), Path.of("").toAbsolutePath, System.err.println)(Check.run(_))
    }
    outcome.out.foreach(println)
    outcome.err.foreach(System.err.println)
    sys.exit(outcome.status)
  }

  private def serve(options: Vector[String]): Outcome = {
    val asked = if (options.isEmpty) Some(Resident.Settings().slots) else Option.when(options.size == 1)(options.head).flatMap(_.toIntOption)
    asked.filter(_ >= 2).fold(Usage.copy(err = Usage.err :+ "SLOTS is how many checks run at once, 2 or more")) { slots =>
      // Before the digest, so that a file replaced while it is read is seen as replaced.
      val stamps = Address.stamps(Address.classpath())
      val address = Address.standard()
      Resident.serve(address, Resident.Settings(slots), () => Address.stamps(Address.classpath()) == stamps, System.err.println) {
        Elaborate.standard
        (files, from) => Check.run(files, from)
      }.fold(why => Outcome(2, Vector.empty, Vector(why)), ended => Outcome(ended.status, Vector.empty, Vector(s"ended: ${ended.why}")))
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
    address: => Address,
    from: Path,
    say: String => Unit,
    handshake: FiniteDuration = Handshake
  )(cold: Vector[String] => Outcome): Outcome =
    try answer(arguments, address, from, say, handshake)(cold)
    catch { case fault: Throwable => Outcome(NoVerdict, Vector.empty, Vector(s"no verdict: $fault")) }

  private def answer(arguments: Vector[String], address: => Address, from: Path, say: String => Unit, handshake: FiniteDuration)(
    cold: Vector[String] => Outcome
  ): Outcome = arguments match {
    case Vector(verb @ ("--status" | "--stop")) =>
      ask(address, Vector(verb.drop(2)), handshake, Patience) match {
        case Said(text) => Outcome(0, Vector(text), Vector.empty)
        case NotTaken(why) => Outcome(1, Vector.empty, Vector(why))
        case other => Outcome(1, Vector.empty, Vector(s"not an answer to $verb: $other"))
      }
    case "--wait" +: seconds +: files if files.nonEmpty && seconds.toIntOption.exists(_ > 0) =>
      check(files, address, from, say, handshake, seconds.toInt.seconds)(cold)
    case files if files.nonEmpty && !files.contains("--wait") => check(files, address, from, say, handshake, Patience)(cold)
    case _ => Usage
  }

  private def check(files: Vector[String], address: Address, from: Path, say: String => Unit, handshake: FiniteDuration, wait: FiniteDuration)(
    cold: Vector[String] => Outcome
  ): Outcome =
    ask(address, "check" +: from.toString +: files, handshake, wait) match {
      case Verdict(outcome) => outcome
      case NotTaken(why) => say(s"$why; checking here, which builds the chain first"); cold(files)
      case OutOfTime => Outcome(Late, Vector.empty, Vector(s"no answer in ${wait.toSeconds} s; the check may still be running there"))
      case Lost(why) => Outcome(NoVerdict, Vector.empty, Vector(s"no verdict: $why"))
      case Said(text) => Outcome(NoVerdict, Vector.empty, Vector(s"no verdict: the process said $text"))
    }

  private sealed trait Reply
  private final case class Verdict(outcome: Outcome) extends Reply
  private final case class Said(text: String) extends Reply
  /** Nobody has the question, so nothing of it is running anywhere. */
  private final case class NotTaken(why: String) extends Reply
  /** Somebody had it, and there is no answer. */
  private final case class Lost(why: String) extends Reply
  private case object OutOfTime extends Reply

  private def ask(address: Address, question: Vector[String], handshake: FiniteDuration, wait: FiniteDuration): Reply =
    if (!Files.exists(address.directory)) NotTaken(nobody(address))
    else Address.refusal(address.directory).fold(converse(address, question, handshake, wait))(NotTaken(_))

  /** With the place, because one started where the environment named another is not found from here. */
  private def nobody(address: Address): String = s"no process keeps this build's chain in ${address.directory}"

  private def converse(address: Address, question: Vector[String], handshake: FiniteDuration, wait: FiniteDuration): Reply =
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
          within(wait)(next()).fold[Reply](OutOfTime)(_.flatMap(verdict).getOrElse(Lost("the process ended before it answered")))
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

  /** `body` on a thread of its own, and nothing where it is not done in time; what it throws is thrown here. */
  private def within[A](time: FiniteDuration)(body: => A): Option[A] = {
    val done = new CompletableFuture[A]
    Thread.ofVirtual().start { () =>
      try done.complete(body)
      catch { case fault: Throwable => done.completeExceptionally(fault) }
    }
    try Some(done.get(time.toMillis, TimeUnit.MILLISECONDS))
    catch {
      case _: TimeoutException => Option.empty
      case fault: ExecutionException => throw fault.getCause
    }
  }
}
