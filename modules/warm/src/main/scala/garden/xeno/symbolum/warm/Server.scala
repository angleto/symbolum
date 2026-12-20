package garden.xeno.symbolum.warm

import java.net.{StandardProtocolFamily, UnixDomainSocketAddress}
import java.nio.channels.{Channels, ServerSocketChannel, SocketChannel}
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.attribute.PosixFilePermissions
import java.nio.file.{Files, Path}

/**
 * The command line of [[Warm]]: one process that keeps the chain, and one per question.
 *
 * They meet at a socket in a directory only its owner can enter, since a check compiles and runs the
 * sources of the checkout and prints what they say. `tools/warm.sh` is what a person types.
 */
object Server {

  /** What a question gets back: the exit code of the command that asked, and what it prints. */
  final case class Reply(exit: Int, text: String)

  private val NoServer = Reply(3, "no server is keeping this checkout's chain: tools/warm.sh serve")

  def main(arguments: Array[String]): Unit = arguments.toList match {
    case "serve" :: root :: directory :: classes :: options =>
      val served = serve(Path.of(directory), println) {
        val warm = Warm.start(Path.of(root), Path.of(classes), System.getProperty("java.class.path"), options.toVector)
        all => {
          val verdict = warm.check(all)
          Reply(verdict.exit, verdict.shown)
        }
      }
      if (!served) end(Reply(2, "a server is already keeping this checkout's chain"))
    case "ask" :: directory :: question :: Nil => end(ask(Path.of(directory), question))
    case _ => end(Reply(2, "usage: serve ROOT DIRECTORY CLASSES OPTION... | ask DIRECTORY check|all|stop"))
  }

  private def end(reply: Reply): Nothing = {
    if (reply.text.nonEmpty) (if (reply.exit < 2) System.out else System.err).println(reply.text)
    sys.exit(reply.exit)
  }

  private def address(directory: Path): UnixDomainSocketAddress = UnixDomainSocketAddress.of(directory.resolve("socket"))

  /**
   * Answer at `directory` until told to stop; `false`, and `check` never evaluated, where a server
   * already does.
   *
   * `check` is by name because evaluating it builds the chain, and what it evaluates to is asked
   * whether the whole chain is wanted.
   */
  def serve(directory: Path, say: String => Unit)(check: => Boolean => Reply): Boolean = {
    Files.createDirectories(directory)
    Files.setPosixFilePermissions(directory, PosixFilePermissions.fromString("rwx------"))
    val free = ask(directory, "ping") == NoServer
    if (free) {
      say("building the chain once; this takes as long as it takes the suite")
      val kept = check
      // A server that was killed leaves its socket behind, and nothing can bind where one is.
      Files.deleteIfExists(address(directory).getPath)
      scala.util.Using.resource(ServerSocketChannel.open(StandardProtocolFamily.UNIX)) { server =>
        server.bind(address(directory))
        say("ready")
        Iterator.continually(answer(server, kept)).takeWhile(identity).foreach(_ => ())
      }
      Files.deleteIfExists(address(directory).getPath)
    }
    free
  }

  /** Answer one question; `false` once told to stop. A caller that went away costs its own answer only. */
  private def answer(server: ServerSocketChannel, check: Boolean => Reply): Boolean =
    scala.util.Using.resource(server.accept()) { caller =>
      try {
        val question = new String(Channels.newInputStream(caller).readAllBytes(), UTF_8)
        val reply = question match {
          case "check" => check(false)
          case "all"   => check(true)
          case "ping"  => Reply(0, "")
          case "stop"  => Reply(0, "stopped")
          case other   => Reply(2, s"no such question: $other")
        }
        Channels.newOutputStream(caller).write(s"${reply.exit}\n${reply.text}".getBytes(UTF_8))
        question != "stop"
      } catch { case _: java.io.IOException => true }
    }

  /** What the server at `directory` answers to `question`. */
  def ask(directory: Path, question: String): Reply =
    try
      scala.util.Using.resource(SocketChannel.open(address(directory))) { server =>
        Channels.newOutputStream(server).write(question.getBytes(UTF_8))
        server.shutdownOutput()
        val (exit, text) = new String(Channels.newInputStream(server).readAllBytes(), UTF_8).span(_ != '\n')
        exit.toIntOption.fold(Reply(3, "the server went away before it answered"))(Reply(_, text.drop(1)))
      }
    catch { case _: java.io.IOException => NoServer }
}
