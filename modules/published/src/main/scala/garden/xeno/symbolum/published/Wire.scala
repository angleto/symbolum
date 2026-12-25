package garden.xeno.symbolum.published

import java.io.{BufferedInputStream, BufferedOutputStream, DataInputStream, DataOutputStream, EOFException, IOException}
import java.nio.channels.{Channels, SocketChannel}
import java.nio.charset.StandardCharsets.UTF_8

/**
 * What [[Recheck]] and [[Resident]] say to each other: a vector of strings, each with its length in
 * front of it and the count of them in front of all.
 *
 * With the lengths, a message cut short is told from a whole one. Without them the end of the stream
 * is the end of the message, and the half of a report a process wrote before it was killed reads as
 * a report: a document that fails would read as one with fewer problems.
 */
private[published] object Wire {

  /** More strings than any message here has, so that bytes from something else are not a count to wait for. */
  private val Most = 1 << 20

  def send(channel: SocketChannel, message: Vector[String]): Unit = {
    val out = new DataOutputStream(new BufferedOutputStream(Channels.newOutputStream(channel)))
    out.writeInt(message.size)
    message.map(_.getBytes(UTF_8)).foreach { part =>
      out.writeInt(part.length)
      out.write(part)
    }
    out.flush()
  }

  /** The messages that arrive on `channel`, one a call; `None` where one is cut, or never comes. */
  def receiver(channel: SocketChannel): () => Option[Vector[String]] = {
    val in = new DataInputStream(new BufferedInputStream(Channels.newInputStream(channel)))
    () =>
      try Some(Vector.fill(length(in, Most))(part(in)))
      catch { case _: IOException => None }
  }

  private def part(in: DataInputStream): String = {
    val size = length(in, Int.MaxValue)
    val bytes = in.readNBytes(size)
    if (bytes.length < size) throw new EOFException(s"${bytes.length} bytes of $size") else new String(bytes, UTF_8)
  }

  private def length(in: DataInputStream, most: Int): Int = {
    val size = in.readInt()
    if (size < 0 || size > most) throw new IOException(s"not a length: $size") else size
  }
}
