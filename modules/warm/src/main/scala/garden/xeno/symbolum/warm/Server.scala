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

  def main(arguments: Array[String]): Unit = arguments.toList match {
    case "serve" :: root :: directory :: classes :: options =>
      serve(Path.of(directory), Warm.start(Path.of(root), Path.of(classes), System.getProperty("java.class.path"), options.toVector))
    case "ask" :: directory :: question :: Nil => sys.exit(ask(Path.of(directory), question))
    case _ => refuse("usage: serve ROOT DIRECTORY CLASSES OPTION... | ask DIRECTORY check|all|stop")
  }

  private def refuse(why: String): Nothing = {
    System.err.println(why)
    sys.exit(2)
  }

  private def address(directory: Path): UnixDomainSocketAddress = UnixDomainSocketAddress.of(directory.resolve("socket"))

  private def serve(directory: Path, warm: => Warm): Unit = {
    Files.createDirectories(directory)
    Files.setPosixFilePermissions(directory, PosixFilePermissions.fromString("rwx------"))
    if (ask(directory, "ping") == 0) refuse("a server is already keeping this checkout's chain")
    println("building the chain once; this takes as long as it takes the suite")
    val chain = warm
    Files.deleteIfExists(address(directory).getPath)
    scala.util.Using.resource(ServerSocketChannel.open(StandardProtocolFamily.UNIX)) { server =>
      server.bind(address(directory))
      println("ready")
      Iterator.continually(answer(server, chain)).takeWhile(identity).foreach(_ => ())
    }
    Files.deleteIfExists(address(directory).getPath)
  }

  /** Answer one question; `false` once told to stop. A caller that went away costs its own answer only. */
  private def answer(server: ServerSocketChannel, chain: Warm): Boolean =
    scala.util.Using.resource(server.accept()) { caller =>
      try {
        val question = new String(Channels.newInputStream(caller).readAllBytes(), UTF_8)
        val (exit, text) = question match {
          case "check" | "all" =>
            val verdict = chain.check(all = question == "all")
            (verdict.exit, verdict.shown)
          case "ping" => (0, "")
          case "stop" => (0, "stopped")
          case other  => (2, s"no such question: $other")
        }
        Channels.newOutputStream(caller).write(s"$exit\n$text".getBytes(UTF_8))
        question != "stop"
      } catch { case _: java.io.IOException => true }
    }

  private def ask(directory: Path, question: String): Int =
    try
      scala.util.Using.resource(SocketChannel.open(address(directory))) { server =>
        Channels.newOutputStream(server).write(question.getBytes(UTF_8))
        server.shutdownOutput()
        val (exit, text) = new String(Channels.newInputStream(server).readAllBytes(), UTF_8).span(_ != '\n')
        if (text.length > 1) println(text.drop(1))
        exit.toIntOption.getOrElse { System.err.println("the server went away before it answered"); 3 }
      }
    catch {
      case _: java.io.IOException =>
        if (question != "ping") System.err.println("no server is keeping this checkout's chain: tools/warm.sh serve")
        3
    }
}
