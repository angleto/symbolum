package garden.xeno.symbolum.warm

import garden.xeno.symbolum.warm.Server.Reply

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import java.net.{StandardProtocolFamily, UnixDomainSocketAddress}
import java.nio.channels.{ServerSocketChannel, SocketChannel}
import java.nio.file.attribute.PosixFilePermissions
import java.nio.file.{Files, Path}

import scala.concurrent.ExecutionContext.Implicits.global
import scala.concurrent.duration.DurationInt
import scala.concurrent.{Await, Future, Promise, blocking}
import scala.util.Using

/** The server and the command that asks it, over a real socket; the chain is a function here. */
class ServerSpec extends AnyFlatSpec with Matchers {

  /** A chain that passes when asked for what was edited and fails when asked for all of it. */
  private def chain(all: Boolean): Reply = if (all) Reply(1, "FAILS\nin two lines") else Reply(0, "BUILDS")

  private def within[A](directory: Path => A): A = {
    val at = Files.createTempDirectory("warm-")
    try directory(at)
    finally Compiler.delete(at)
  }

  /** `asking` run while a server answers at `directory`, which is then stopped and has to say it served. */
  private def serving[A](directory: Path)(asking: => A): A = {
    val ready = Promise[Unit]()
    val served = Future(blocking(Server.serve(directory, said => if (said == "ready") ready.success(()))(chain)))
    // Whichever comes first, so a server that could not start fails here with its own reason.
    Await.result(Future.firstCompletedOf(Vector(ready.future, served)), 30.seconds)
    try asking
    finally {
      Server.ask(directory, "stop") shouldBe Reply(0, "stopped")
      Await.result(served, 30.seconds) shouldBe true
    }
  }

  private def socket(directory: Path): Path = directory.resolve("socket")

  "A server" should "hand each question to the chain and its whole answer back" in within { directory =>
    serving(directory) {
      Server.ask(directory, "check") shouldBe Reply(0, "BUILDS")
      Server.ask(directory, "all") shouldBe Reply(1, "FAILS\nin two lines")
    }
  }

  it should "refuse a question it does not know, and go on answering" in within { directory =>
    serving(directory) {
      Server.ask(directory, "chekc") shouldBe Reply(2, "no such question: chekc")
      Server.ask(directory, "check").exit shouldBe 0
    }
  }

  it should "go on answering after a caller that left without asking" in within { directory =>
    serving(directory) {
      SocketChannel.open(UnixDomainSocketAddress.of(socket(directory))).close()
      Server.ask(directory, "check") shouldBe Reply(0, "BUILDS")
    }
  }

  it should "listen where its owner alone can enter, and leave no socket once stopped" in within { directory =>
    Files.setPosixFilePermissions(directory, PosixFilePermissions.fromString("rwxr-xr-x"))
    serving(directory) {
      PosixFilePermissions.toString(Files.getPosixFilePermissions(directory)) shouldBe "rwx------"
      Files.exists(socket(directory)) shouldBe true
    }
    Files.exists(socket(directory)) shouldBe false
  }

  it should "not start beside one that is answering, nor build a chain to find out" in within { directory =>
    serving(directory) {
      Server.serve(directory, said => fail(said))(fail("a second chain was built")) shouldBe false
      Server.ask(directory, "check") shouldBe Reply(0, "BUILDS")
    }
  }

  it should "start where one that was killed left its socket" in within { directory =>
    Using.resource(ServerSocketChannel.open(StandardProtocolFamily.UNIX))(
      _.bind(UnixDomainSocketAddress.of(socket(directory))))
    Files.exists(socket(directory)) shouldBe true
    serving(directory)(Server.ask(directory, "check") shouldBe Reply(0, "BUILDS"))
  }

  "Asking" should "say which command starts a server where none answers" in within { directory =>
    val reply = Server.ask(directory, "check")
    reply.exit shouldBe 3
    reply.text should include("tools/warm.sh serve")
  }
}
