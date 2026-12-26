package garden.xeno.symbolum.published

import java.net.{StandardProtocolFamily, URLClassLoader, UnixDomainSocketAddress}
import java.nio.ByteBuffer
import java.nio.channels.{ServerSocketChannel, SocketChannel}
import java.nio.file.attribute.PosixFilePermissions
import java.nio.file.{Files, Path}
import java.util.concurrent.atomic.{AtomicBoolean, AtomicInteger}
import java.util.concurrent.CountDownLatch

import scala.concurrent.ExecutionContext.Implicits.global
import scala.concurrent.duration.{DurationInt, FiniteDuration}
import scala.concurrent.{Await, Future, blocking}
import scala.jdk.CollectionConverters.*
import scala.util.Using

import org.scalatest.concurrent.Eventually
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import org.scalatest.time.Span

import garden.xeno.symbolum.kernel.{Term, Type}
import garden.xeno.symbolum.logic.Conv
import garden.xeno.symbolum.tactics.Check.Outcome
import garden.xeno.symbolum.tactics.Elaborate

/**
 * The process that keeps the chain and the command that asks it, over a real socket. What a report
 * says is asked once, with the real checker, against `Check`; everything else is about who answers
 * and what happens when nobody can, and is asked with a check the test holds.
 */
class RecheckSpec extends AnyFlatSpec with Matchers with Eventually {
  import Resident.{Checking, Ended, Settings}

  /**
   * How long anything that needs no chain is waited for before the test is red. On a quiet machine
   * the longest of these tests took 1.8 seconds in all, waits made on purpose included. At a load of
   * 112 on 8 cores the longest took 32, several waits together, so no single one is near a minute
   * there and half a minute would have been. It was ten in places, and a broken process waited them out.
   */
  private val Soon = 60.seconds

  /** The same for what builds the chain: 50 seconds on a quiet machine, and 30 minutes at that load. */
  private val WithTheChain = 2.hours

  implicit override val patienceConfig: PatienceConfig = PatienceConfig(Span.convertDurationToSpan(Soon), Span.convertDurationToSpan(20.millis))

  private val Build = "0123456789abcdef" * 4
  private val quick = Settings(grace = 1.second, tick = 20.millis)
  private val proved = Outcome(0, Vector("proved"), Vector.empty)

  /** A directory to meet in, deleted afterwards. In `/tmp` by name, since a build's own temporary directory can be too long. */
  private def meeting[A](body: Address => A): A = {
    val parent = Files.createTempDirectory(Path.of("/tmp"), "recheck-")
    try body(Address(parent.resolve("meet"), Build))
    finally Using.resource(Files.walk(parent))(_.iterator.asScala.toVector).reverse.foreach(Files.delete)
  }

  private final class Kept(val address: Address, val said: java.util.Queue[String], val ending: Future[Either[String, Ended]], within: FiniteDuration = Soon) {
    def ask(arguments: String*): Outcome = from(Path.of("/"), arguments*)
    /** Bounded, because what is asked here is often whether an answer comes at all. */
    def from(directory: Path, arguments: String*): Outcome =
      Await.result(Future(blocking(Recheck.run(arguments.toVector, Right(address), directory, said.add(_), Soon)(_ => cold))), within)
    def end: Either[String, Ended] = Await.result(ending, Soon)
  }

  private def keep(address: Address, settings: Settings = quick, intact: () => Boolean = () => true, within: FiniteDuration = Soon)(chain: => Checking): Kept = {
    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    val kept = new Kept(address, said, Future(blocking(Resident.serve(address, settings, intact, said.add(_))(chain))), within)
    eventually(Files.exists(address.socket) || kept.ending.isCompleted shouldBe true)
    kept
  }

  /** A process at an address of its own, told to stop afterwards if it has not ended. */
  private def keeping[A](settings: Settings = quick, intact: () => Boolean = () => true, within: FiniteDuration = Soon)(chain: => Checking)(body: Kept => A): A =
    meeting { address =>
      val kept = keep(address, settings, intact, within)(chain)
      try body(kept)
      finally { kept.ask("--stop"); kept.end }
    }

  private val cold = Outcome(0, Vector("cold"), Vector.empty)

  "A check asked of the process that keeps the chain" should
    "print the bytes the checker prints and exit as it exits, before and after ten thousand other atoms" in {
    // Every sample alone and all of them together, in both forms, then the refusals of the command
    // line. The process is asked, the test's own `Check` answers beside it, and then the process
    // meets more atoms than the 8192 at which a proof's price used to move (`Leaves` in `logic`)
    // and is asked again; the second time with the names of a claim changed, because on the old
    // table only a claim over atoms first met past the bound became dearer. That claim is proved by
    // rewriting, which asks the table for the names it walks over. Proved by `ring`, as it was first,
    // it says nothing: on the released 7.0.17 such a claim keeps its price after 3000 others.
    Samples.within { directory =>
      val files = Samples.Texts.map { case (name, _) => s"$name.sym" }
      val asked = files.map(Vector(_)) ++ Vector(files, "--json" +: files, Vector("nowhere.sym"), Vector("--jsno", files.head), Vector("--json"))
      keeping(Settings(), within = WithTheChain) { Elaborate.standard; (arguments, from) => Check.run(arguments, from) } { kept =>
        def answers = asked.map(arguments => arguments -> kept.from(directory, arguments*))
        val before = answers
        before shouldBe asked.map(arguments => arguments -> Check.run(arguments, directory))
        before.map(_._2.status).toSet shouldBe Set(0, 1, 2)
        before.flatMap(_._2.err) should not be empty

        def renamed(name: String): String = {
          val (a, b, c) = (s"a_$name", s"b_$name", s"c_$name")
          Samples.write(directory, "Renamed",
            s"""theorem SAME : !$a:num. !$b:num. !$c:num. ($a + 0) * $c + ($b + 0) * $c = $a * $c + $b * $c
               |proof
               |  fix $a $b $c
               |  by rewrite NUM_ADD_ZERO
               |qed
               |""".stripMargin)
          kept.from(directory, "Renamed.sym").out.mkString("\n").replace(s"_$name", "")
        }
        val price = renamed("early")
        price should include("line 1: theorem SAME: proved")
        val met = Vector.tabulate(10000) { i =>
          val atom = Term.variable(s"met $i", Type.Bool)
          (atom, Conv.refl(atom))
        }

        answers shouldBe before
        renamed("late") shouldBe price
        // The witness that the bound was passed, and not by names nobody held any more: ten thousand
        // leaves held here, and each of them still the one its atom is given. No table that stops at
        // 8192 does that, whatever the collector took from it before the claim above was priced.
        met.count { case (atom, leaf) => Conv.refl(atom) eq leaf } shouldBe 10000
        kept.said.asScala.filter(_.contains("checking here")) shouldBe empty
      }
    }
  }

  it should "read an import that changed on the disk since the last time" in {
    Samples.within { directory =>
      keeping(Settings(), within = WithTheChain) { Elaborate.standard; (arguments, from) => Check.run(arguments, from) } { kept =>
        kept.from(directory, "Importing.sym").status shouldBe 0
        Samples.write(directory, "Local", Samples.Local.replace("TWICE_N 0 = 0", "TWICE_N 0 = SUC 0"))
        kept.from(directory, "Importing.sym").status shouldBe 1
        Samples.write(directory, "Local", Samples.Local)
        kept.from(directory, "Importing.sym").status shouldBe 0
      }
    }
  }

  it should "wait for a chain that is still being built, and not build another" in {
    val built = new CountDownLatch(1)
    keeping() { built.await(); (_, _) => proved } { kept =>
      val answer = Future(blocking(kept.ask("A.sym")))
      eventually(kept.ask("--status").out.head should include("building the chain; 0 of 2 slots in use, 1 waiting"))
      built.countDown()
      Await.result(answer, Soon) shouldBe proved
      kept.ask("--status").out.head should include("ready; 0 of 2 slots in use, 0 waiting, 1 answered")
    }
  }

  it should "not be kept waiting by a chain nobody wants any more: told to stop, the process ends" in meeting { address =>
    // The first version built the chain on the thread that waits for the end, and answered "stopped"
    // with the chain still to finish: this timed out.
    val built = new CountDownLatch(1)
    val kept = keep(address) { built.await(); (_, _) => proved }
    val waiting = Future(blocking(kept.ask("A.sym")))
    eventually(kept.ask("--status").out.head should include("1 waiting"))
    kept.ask("--stop").status shouldBe 0
    kept.end shouldBe Right(Ended("told to stop", 0))
    built.countDown()
    Await.ready(waiting, Soon)
  }

  it should "not wait for another check that is running" in {
    val held = new CountDownLatch(1)
    keeping() { (arguments, _) => if (arguments == Vector("long.sym")) held.await(); Outcome(0, arguments, Vector.empty) } { kept =>
      val long = Future(blocking(kept.ask("long.sym")))
      eventually(kept.ask("--status").out.head should include("1 of 2 slots in use"))
      kept.ask("short.sym").out shouldBe Vector("short.sym")
      long.isCompleted shouldBe false
      held.countDown()
      Await.result(long, Soon).out shouldBe Vector("long.sym")
    }
  }

  "The command" should "check by itself, and say so, where no process keeps its build" in meeting { address =>
    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    def ask(address: Address, arguments: String*) =
      Recheck.run(arguments.toVector, Right(address), Path.of("/"), said.add(_), Soon)(files => Outcome(0, "cold" +: files, Vector.empty))

    ask(address, "--json", "A.sym").out shouldBe Vector("cold", "--json", "A.sym")
    said.asScala.toVector shouldBe Vector(s"no process keeps this build's chain in ${address.directory}; checking here, which builds the chain first")
    ask(address, "--status") shouldBe Outcome(1, Vector.empty, Vector(s"no process keeps this build's chain in ${address.directory}"))
    // A fault here is not 1, which is what a document that does not check gives.
    Recheck.run(Vector("A.sym"), Right(address), Path.of("/"), _ => ())(_ => throw new StackOverflowError("deep")).status shouldBe Recheck.NoVerdict

    // One that is there and keeps another build whose name is as short.
    val kept = keep(address)((_, _) => proved)
    ask(address.copy(build = address.build.updated(40, 'f')), "A.sym").out shouldBe Vector("cold", "A.sym")
    said.asScala.last should include("keeps another build")
    ask(address, "A.sym") shouldBe proved
    ask(address, "--stop").status shouldBe 0
    kept.end shouldBe Right(Ended("told to stop", 0))
    Files.exists(address.socket) shouldBe false
    ask(address, "A.sym").out shouldBe Vector("cold", "A.sym")
  }

  it should "check by itself where one was killed and left its socket, and one that starts there answers" in meeting { address =>
    Address.prepare(address.directory) shouldBe None
    ServerSocketChannel.open(StandardProtocolFamily.UNIX).bind(UnixDomainSocketAddress.of(address.socket)).close()
    Files.exists(address.socket) shouldBe true
    Recheck.run(Vector("A.sym"), Right(address), Path.of("/"), _ => (), Soon)(_ => cold) shouldBe cold

    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    val kept = new Kept(address, said, Future(blocking(Resident.serve(address, quick, () => true, said.add(_))((_, _) => proved))))
    eventually(kept.ask("--status").status shouldBe 0)
    kept.ask("A.sym") shouldBe proved
    kept.ask("--stop")
    kept.end shouldBe Right(Ended("told to stop", 0))
  }

  it should "take half an answer for none, and a question nobody took for one to answer itself" in meeting { address =>
    Address.prepare(address.directory) shouldBe None
    val whole = Resident.Answered(Outcome(0, Vector("== A.sym", "line 1: theorem A: proved"), Vector.empty))
    def answered(write: SocketChannel => Unit): Outcome =
      Using.resource(ServerSocketChannel.open(StandardProtocolFamily.UNIX)) { server =>
        server.bind(UnixDomainSocketAddress.of(address.socket))
        Future(blocking(Using.resource(server.accept()) { caller => Wire.receiver(caller)(); write(caller) }))
        try Recheck.run(Vector("A.sym"), Right(address), Path.of("/"), _ => (), Soon)(_ => cold)
        finally Files.delete(address.socket)
      }

    answered { caller => Wire.send(caller, Resident.Taken); Wire.send(caller, whole) }.status shouldBe 0
    answered { caller => Wire.send(caller, Resident.Taken); Wire.send(caller, whole.dropRight(1)) }.status shouldBe Recheck.NoVerdict
    answered { caller =>
      Wire.send(caller, Resident.Taken)
      val bytes = new java.io.ByteArrayOutputStream
      val out = new java.io.DataOutputStream(bytes)
      out.writeInt(whole.size)
      whole.foreach { part => out.writeInt(part.length); out.writeBytes(part) }
      caller.write(ByteBuffer.wrap(bytes.toByteArray.dropRight(8)))
    } shouldBe Outcome(Recheck.NoVerdict, Vector.empty, Vector("no verdict: the process ended before it answered"))
    answered(_ => ()) shouldBe cold
  }

  it should "stop waiting when it is told to, with a status that is neither a verdict nor a fault" in {
    val held = new CountDownLatch(1)
    keeping() { (_, _) => held.await(); proved } { kept =>
      kept.ask("--wait", "1", "A.sym").status shouldBe Recheck.Late
      held.countDown()
      kept.ask("--wait", "60", "A.sym") shouldBe proved
      Vector(Vector.empty, Vector("--wait"), Vector("--wait", "1"), Vector("--wait", "soon", "A.sym"), Vector("--wait", "99999999999", "A.sym"), Vector("A.sym", "--wait", "1"))
        .map(kept.ask(_*).status).distinct shouldBe Vector(2)
    }
  }

  it should "stop waiting for the check it makes itself as well" in meeting { address =>
    // Until 2026-12-26 the wait was the process's to run out, and with no process there this did not
    // come back: it was the check made here that did not end.
    val held = new CountDownLatch(1)
    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    def waiting(address: => Either[String, Address], cold: => Outcome): Outcome =
      Await.result(Future(blocking(Recheck.run(Vector("--wait", "1", "A.sym"), address, Path.of("/"), said.add(_), Soon)(_ => cold))), Soon)
    waiting(Right(address), { held.await(); proved }).status shouldBe Recheck.Late
    said.asScala.last should endWith("checking here, which builds the chain first")
    // Telling which build this is reads every jar, and is waited for like the rest.
    waiting({ held.await(); Right(address) }, proved).status shouldBe Recheck.Late
    held.countDown()
    waiting(Right(address), proved) shouldBe proved
  }

  it should "not ask another process about a file that is this one's alone" in {
    // `/dev/stdin` there is the other process's. Until 2026-12-26 it was asked, and answered that there is no such file.
    val ran = new AtomicInteger
    keeping() { (_, _) => ran.incrementAndGet(); proved } { kept =>
      kept.ask("--json", "/dev/stdin") shouldBe cold
      kept.from(Path.of("/dev"), "fd/3") shouldBe cold
      kept.said.asScala.last shouldBe "fd/3 is a name of this process alone; checking here, which builds the chain first"
      ran.get shouldBe 0
      kept.from(Path.of("/dev"), "/A.sym") shouldBe proved
    }
  }

  it should "be told by a process that cannot write a file's name, and check it here" in {
    // As one started with `LC_ALL=C` cannot. It answered that there was no verdict, until 2026-12-26.
    val ran = new java.util.concurrent.ConcurrentLinkedQueue[String]
    keeping(quick.copy(names = "ANSI_X3.4-1968")) { (arguments, _) => ran.add(arguments.last); proved } { kept =>
      kept.ask("Perch\u00e9.sym") shouldBe cold
      kept.said.asScala.last should startWith("the process there writes the names of files in ANSI_X3.4-1968")
      kept.from(Path.of("/citt\u00e0"), "A.sym") shouldBe cold
      kept.ask("--json", "Why.sym") shouldBe proved
      ran.asScala.toVector shouldBe Vector("Why.sym")
    }
    Address.shared("Perch\u00e9.sym", "UTF-8") shouldBe true
    Address.shared("Perch\u00e9.sym", "ISO-8859-1") shouldBe false
    Address.shared("Why.sym", "ISO-8859-1") shouldBe true
  }

  it should "say it cannot tell which build it is, and ask nobody, where it cannot" in meeting { address =>
    // Loaded by something that does not say from where, two builds would have one address.
    val setting = Address.here().copy(classpath = Vector(address.directory.resolveSibling("sbt-launch.jar")))
    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    def command(arguments: String*) = Recheck.command(arguments.toVector, setting, Path.of("/"), said.add(_))
    command("--serve").err.head should include("cannot tell which build it is")
    command("--serve").status shouldBe 2
    command("--status").err.head should include("cannot tell which build it is")
    command("nowhere.sym") shouldBe Outcome(2, Vector.empty, Vector("no such file: nowhere.sym"))
    said.asScala.last should include("cannot tell which build it is")
  }

  "The command as it is started" should "serve this build from its own files, and check what another directory names" in meeting { address =>
    // Through `command`, which is `main` without the exit, so that what it is wired to is asked: the
    // files of its classpath, the stamps of them, and the directory of whoever asks. With the three
    // of them taken away every other test here was green.
    Samples.within { directory =>
      val runtime = Files.createDirectory(address.directory.resolveSibling("runtime"))
      val replaced = Files.writeString(runtime.resolveSibling("replaced.jar"), "one")
      val here = Address.here()
      val setting = here.copy(runtime = Some(runtime), classpath = here.classpath :+ replaced)
      val at = setting.address
      val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
      def command(from: Path, arguments: String*) = Recheck.command(arguments.toVector, setting, from, said.add(_))

      val serving = Future(blocking(command(Path.of("/"), "--serve", "3")))
      eventually(command(directory, "--status").status shouldBe 0)
      command(directory, "Local.sym") shouldBe Check.run(Vector("Local.sym"), directory)
      command(directory, "--status").out.head should include("ready; 0 of 3 slots in use, 0 waiting, 1 answered")
      said.asScala.filter(_.contains("checking here")) shouldBe empty

      // With a file replaced this is another build, and nobody keeps that one; and the process that
      // was started from the file as it was answers no more.
      Files.writeString(replaced, "and two")
      command(directory, "--status").status shouldBe 1
      Recheck.run(Vector("Local.sym"), at, directory, said.add(_), Soon)(_ => cold) shouldBe cold
      said.asScala.last should include("a file it was started from is no longer the same")
      Await.result(serving, Soon) shouldBe Outcome(1, Vector.empty, Vector("ended: a file it was started from is no longer the same"))
    }
  }

  it should "exit with the status, having printed each stream on its own" in {
    // `main` itself, in a JVM of its own because it ends the one it runs in.
    val launcher = Path.of(System.getProperty("java.home"), "bin", "java").toString
    val started = new ProcessBuilder(launcher, "-Xmx64m", "-cp", System.getProperty("java.class.path"), "garden.xeno.symbolum.published.Recheck", "--serve", "1").start()
    val err = new String(started.getErrorStream.readAllBytes, java.nio.charset.StandardCharsets.UTF_8)
    val out = new String(started.getInputStream.readAllBytes, java.nio.charset.StandardCharsets.UTF_8)
    started.waitFor() shouldBe 2
    out shouldBe empty
    err should include("SLOTS is how many checks run at once, 2 or more")
  }

  "The process" should "answer the next question when a caller goes away in the middle of an answer, or stops reading it" in {
    // An answer far larger than a socket holds, so that the process is still writing it when the first
    // caller closes and when the second just stops reading. What keeps the next one from waiting is
    // that each caller has a thread of its own, and with one thread for all of them this fails: the
    // next question is not taken, and is checked cold.
    val large = Outcome(0, Vector("x" * 8000000), Vector.empty)
    keeping() { (arguments, _) => if (arguments == Vector("large.sym")) large else proved } { kept =>
      def begun: SocketChannel = {
        val caller = SocketChannel.open(UnixDomainSocketAddress.of(kept.address.socket))
        Wire.send(caller, Vector(Build, "check", "/", "large.sym"))
        val taken = ByteBuffer.allocate(4096)
        Iterator.continually(caller.read(taken)).find(_ => taken.position() > 64)
        caller
      }
      begun.close()
      kept.ask("A.sym") shouldBe proved
      Using.resource(begun) { _ =>
        kept.ask("A.sym") shouldBe proved
        eventually(kept.ask("--status").out.head should include("0 of 2 slots in use, 0 waiting"))
      }
      kept.ask("large.sym") shouldBe large
    }
  }

  it should "be one for a build, and the second never build a chain" in {
    val built = new AtomicInteger
    keeping() { built.incrementAndGet(); (_, _) => proved } { kept =>
      Resident.serve(kept.address, quick, () => true, _ => ()) { built.incrementAndGet(); (_, _) => proved } shouldBe
        Left("a process already keeps this build's chain; --status says which")
      kept.ask("A.sym") shouldBe proved
      built.get shouldBe 1
      kept.ask("--stop")
      kept.end
      // The lock file stays, and the next one takes it.
      Files.exists(kept.address.lock) shouldBe true
      val next = keep(kept.address) { built.incrementAndGet(); (_, _) => proved }
      next.ask("A.sym") shouldBe proved
      built.get shouldBe 2
      next.ask("--stop")
      next.end.map(_.status) shouldBe Right(0)
    }
  }

  it should "stand beside the one of another build, each asked by its own" in meeting { address =>
    // Two versions installed on one machine, or one upgraded while its process was up.
    val other = address.copy(build = address.build.reverse)
    val kept = Vector(address, other).map(at => keep(at)((_, _) => Outcome(0, Vector(at.build), Vector.empty)))
    kept.map(_.ask("A.sym").out) shouldBe Vector(Vector(address.build), Vector(other.build))
    kept.head.ask("--stop").status shouldBe 0
    kept.head.end.map(_.status) shouldBe Right(0)
    kept.last.ask("A.sym").out shouldBe Vector(other.build)
    kept.last.ask("--stop").status shouldBe 0
    kept.last.end.map(_.status) shouldBe Right(0)
  }

  it should "end after a check past its limit, whose caller alone has no verdict" in {
    val held = new CountDownLatch(1)
    val over = new AtomicBoolean
    keeping(quick.copy(limit = 200.millis)) { (arguments, _) =>
      if (arguments == Vector("endless.sym")) Iterator.continually(over.get).find(identity)
      if (arguments == Vector("beside.sym")) held.await()
      proved
    } { kept =>
      val beside = Future(blocking(kept.ask("beside.sym")))
      eventually(kept.ask("--status").out.head should include("1 of 2 slots in use"))
      val lost = kept.ask("endless.sym")
      lost.status shouldBe Recheck.NoVerdict
      lost.err.head should include("symbolum-check has no such limit")
      // It takes nothing new, and what it had in hand it finishes.
      kept.ask("--status").out.head should include("ending, a check went past")
      kept.ask("new.sym") shouldBe cold
      beside.isCompleted shouldBe false
      held.countDown()
      Await.result(beside, Soon) shouldBe proved
      kept.end.map(_.status) shouldBe Right(1)
      over.set(true)
    }
  }

  it should "not make a check asked for while the chain was being built by a caller that left" in {
    val built = new CountDownLatch(1)
    val ran = new java.util.concurrent.ConcurrentLinkedQueue[String]
    keeping() { built.await(); (arguments, _) => ran.add(arguments.head); proved } { kept =>
      kept.ask("--wait", "1", "left.sym").status shouldBe Recheck.Late
      eventually(kept.ask("--status").out.head should include("building the chain; 0 of 2 slots in use, 0 waiting"))
      built.countDown()
      kept.ask("A.sym") shouldBe proved
      kept.ask("B.sym") shouldBe proved
      ran.asScala.toVector shouldBe Vector("A.sym", "B.sym")
    }
  }

  it should "tell the ones that wait as well, when every slot is lost" in {
    val over = new AtomicBoolean
    keeping(quick.copy(limit = 200.millis)) { (_, _) => Iterator.continually(over.get).find(identity); proved } { kept =>
      val asked = Vector.fill(3)(Future(blocking(kept.ask("endless.sym"))))
      asked.map(Await.result(_, Soon).status).distinct shouldBe Vector(Recheck.NoVerdict)
      kept.end.map(_.status) shouldBe Right(1)
      over.set(true)
    }
  }

  it should "go on after a check that failed, and end after one that ended in an error" in {
    keeping() { (arguments, _) =>
      if (arguments == Vector("gone.sym")) throw new java.nio.file.NoSuchFileException("gone.sym")
      if (arguments == Vector("deep.sym")) throw new StackOverflowError("deep")
      proved
    } { kept =>
      kept.ask("gone.sym").status shouldBe Recheck.NoVerdict
      kept.ask("A.sym") shouldBe proved
      val deep = kept.ask("deep.sym")
      deep.status shouldBe Recheck.NoVerdict
      deep.err.head should include("StackOverflowError")
      kept.end.map(_.status) shouldBe Right(1)
    }
  }

  it should "end when a file it was started from is replaced, and answer nothing from then on" in {
    val same = new AtomicBoolean(true)
    val ran = new AtomicInteger
    val replacing = new AtomicBoolean
    keeping(intact = () => same.get) { (_, _) => ran.incrementAndGet(); if (replacing.get) same.set(false); proved } { kept =>
      kept.ask("A.sym") shouldBe proved
      replacing.set(true)
      // Replaced while it was checking: what it answered may have come out of either.
      kept.ask("A.sym").status shouldBe Recheck.NoVerdict
      kept.ask("A.sym") shouldBe cold
      ran.get shouldBe 2
      kept.end.map(_.status) shouldBe Right(1)
    }
  }

  it should "say why, to whoever waits, when the chain does not build" in meeting { address =>
    val fail = new CountDownLatch(1)
    val kept = keep(address) { fail.await(); throw new IllegalStateException("no chain today") }
    val waiting = Future(blocking(kept.ask("A.sym")))
    eventually(kept.ask("--status").out.head should include("1 waiting"))
    fail.countDown()
    Await.result(waiting, Soon).err.head should include("no chain today")
    kept.end shouldBe Right(Ended("the chain did not build: java.lang.IllegalStateException: no chain today", 1))
  }

  it should "end by itself when nobody asks, and neither while it builds nor while a check runs" in {
    // The question is there before the chain is, so that no machine is slow enough to let the process
    // idle in between: with a chain that took no time this was red at a load of 118 on 8 cores.
    val (built, held) = (new CountDownLatch(1), new CountDownLatch(1))
    meeting { address =>
      val kept = keep(address, quick.copy(idle = 300.millis)) { built.await(); (_, _) => held.await(); proved }
      Thread.sleep(1000)
      val long = Future(blocking(kept.ask("A.sym")))
      eventually(kept.ask("--status").out.head should include("1 waiting"))
      built.countDown()
      Thread.sleep(1500)
      kept.ending.isCompleted shouldBe false
      held.countDown()
      Await.result(long, Soon) shouldBe proved
      kept.end.map(_.status) shouldBe Right(0)
    }
  }

  it should "not start a check whose caller went away, and refuse one more than may wait" in {
    val held = new CountDownLatch(1)
    val ran = new java.util.concurrent.ConcurrentLinkedQueue[String]
    keeping(quick.copy(waiting = 1)) { (arguments, _) => ran.add(arguments.head); held.await(); proved } { kept =>
      val running = Vector("one.sym", "two.sym").map { name =>
        val asked = Future(blocking(kept.ask(name)))
        eventually(ran.contains(name) shouldBe true)
        asked
      }
      kept.ask("--wait", "1", "left.sym").status shouldBe Recheck.Late
      eventually(kept.ask("--status").out.head should include("0 waiting"))
      val third = Future(blocking(kept.ask("three.sym")))
      eventually(kept.ask("--status").out.head should include("1 waiting"))
      kept.ask("four.sym") shouldBe cold
      held.countDown()
      (running :+ third).map(Await.result(_, Soon)).distinct shouldBe Vector(proved)
      ran.asScala.toVector shouldBe Vector("one.sym", "two.sym", "three.sym")
    }
  }

  "What the language reference says of the command" should "be what the command does" in {
    val page = Files.readString(Path.of("docs/language.md")).replaceAll("\\s+", " ")
    val settings = Settings()
    Vector(
      s"| ${Recheck.Late} | `--wait` ran out |",
      s"| ${Recheck.NoVerdict} | there is no verdict |",
      s"passed ${settings.limit.toMinutes} minutes of processor time",
      s"how long you wait in all, ${Recheck.Patience.toHours} hours when it is not given",
      s"it ends by itself after ${settings.idle.toHours} hours without a question",
      s"it was told to stop, or nobody asked for ${settings.idle.toHours} hours |",
      s"how many documents to check at once, ${settings.slots} unless told otherwise"
    ).filterNot(page.contains(_)) shouldBe empty
  }

  "The place they meet in" should "be refused by both where others can enter, and through a link" in meeting { address =>
    Files.createDirectory(address.directory)
    Files.setPosixFilePermissions(address.directory, PosixFilePermissions.fromString("rwxr-x---"))
    Resident.serve(address, quick, () => true, _ => ())((_, _) => proved).left.getOrElse("") should include("can be entered by others")
    Files.createFile(address.socket)
    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    Recheck.run(Vector("A.sym"), Right(address), Path.of("/"), said.add(_), Soon)(_ => cold) shouldBe cold
    said.peek should include("can be entered by others")
    Files.delete(address.socket)

    val own = address.directory.resolveSibling("own")
    Address.prepare(own) shouldBe None
    val link = Files.createSymbolicLink(address.directory.resolveSibling("link"), own)
    Address.prepare(link).getOrElse("") should include("is not a directory")
  }

  it should "be the runtime directory the environment names only where it is there and is the user's" in meeting { address =>
    val temporary = address.directory.getParent
    val runtime = Files.createDirectory(temporary.resolve("runtime"))
    val user = Files.getOwner(runtime).getName
    def place(runtime: Option[Path], user: String) = Address.directory(runtime, temporary, user)

    place(Some(runtime), user) shouldBe runtime.resolve("symbolum")
    val own = temporary.resolve(s"symbolum-$user")
    place(None, user) shouldBe own
    place(Some(temporary.resolve("absent")), user) shouldBe own
    place(Some(Path.of("runtime")), user) shouldBe own
    // What a session opened for another user is given. The first version took it, and `--serve` ended.
    val other = if (user == "root") "nobody" else "root"
    place(Some(runtime), other) shouldBe temporary.resolve(s"symbolum-$other")
  }

  it should "be named with the reason by both, where it is the user's and nothing can be made in it" in meeting { address =>
    val closed = Files.createDirectory(address.directory.getParent.resolve("closed"))
    Files.setPosixFilePermissions(closed, PosixFilePermissions.fromString("r-x------"))
    assume(!Files.isWritable(closed), "root can write anywhere")
    val at = address.copy(directory = closed.resolve("symbolum"))

    val why = Resident.serve(at, quick, () => true, _ => ())((_, _) => proved).left.getOrElse("")
    why should startWith(s"${at.directory} cannot be made: ")
    why should include("AccessDenied")
    val said = new java.util.concurrent.ConcurrentLinkedQueue[String]
    Recheck.run(Vector("A.sym"), Right(at), Path.of("/"), said.add(_), Soon)(_ => cold) shouldBe cold
    said.peek should include(s"in ${at.directory}; checking here")
  }

  it should "have a name for its socket that fits where the system's temporary directory is long" in {
    // A macOS user's, whose limit for the whole path is 104 bytes with the zero that ends it.
    val directory = Path.of("/var/folders/zz/zyxvpxvq6csfxvn_n0000000000000/T", "symbolum-a_long_user_name")
    Address(directory, Build).socket.toString.length should be < 104
  }

  "What this process was started from" should "be found where its classes are, whoever loaded them" in meeting { address =>
    val here = Address.here()
    here.address.map(_.directory) shouldBe Right(Address.directory(here.runtime, here.temporary, here.user))
    here.address.map(_.build) shouldBe Right(Address.build(here.classpath, here.java))
    here.address.map(_.build) should not be Right(Address.build(Vector.empty, here.java))
    here.stamps should not be empty

    // As sbt has it: the JVM was launched with one jar, the same whatever the checkout, and the
    // classes come from loaders made since.
    val parent = Files.createDirectories(address.directory.resolveSibling("loaders"))
    val (launched, above, near) = (parent.resolve("sbt-launch.jar"), parent.resolve("scala library.jar"), Files.createDirectories(parent.resolve("classes")))
    Using.resource(new URLClassLoader(Array(above.toUri.toURL), ClassLoader.getPlatformClassLoader)) { outer =>
      Using.resource(new URLClassLoader(Array(near.toUri.toURL, launched.toUri.toURL), outer)) { inner =>
        Address.classpath(inner, launched.toString) shouldBe Vector(near, launched, above)
      }
    }
  }

  "A build" should "be another as soon as one byte of any entry is, and the same wherever it lies" in meeting { address =>
    val parent = address.directory.getParent
    def laid(name: String, jar: String, inside: String): Vector[Path] = {
      val root = Files.createDirectories(parent.resolve(name))
      Files.createDirectories(root.resolve("classes/deep"))
      Files.writeString(root.resolve("classes/deep/A.class"), inside)
      Vector(Files.writeString(root.resolve("one.jar"), jar), root.resolve("classes"), root.resolve("absent.jar"))
    }
    val one = laid("one", "jar", "class")
    val build = Address.build(one, "21")
    build should have length 64
    Address.build(laid("two", "jar", "class"), "21") shouldBe build
    Vector(
      Address.build(laid("three", "jaR", "class"), "21"),
      Address.build(laid("four", "jar", "clasS"), "21"),
      Address.build(one.reverse, "21"),
      Address.build(one.take(1), "21"),
      Address.build(one, "22")
    ) should not contain build

    val stamps = Address.stamps(one)
    Address.stamps(one) shouldBe stamps
    Files.writeString(one.head, "jar, and more")
    Address.stamps(one) should not be stamps
  }
}
