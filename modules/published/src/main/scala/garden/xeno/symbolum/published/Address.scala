package garden.xeno.symbolum.published

import java.io.{IOException, OutputStream}
import java.nio.ByteBuffer
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.attribute.{BasicFileAttributes, PosixFileAttributes, PosixFilePermissions, UserPrincipal}
import java.nio.file.{FileAlreadyExistsException, Files, LinkOption, Path}
import java.security.{DigestInputStream, MessageDigest}
import java.util.HexFormat

import scala.jdk.CollectionConverters.*
import scala.util.Using

/**
 * Where the process that keeps one build's chain answers, and which build that is.
 *
 * The file name holds the first sixteen digits of the build and the first message the whole of it. A
 * socket's path has a limit, 104 bytes on macOS and 108 on Linux, and the temporary directory of a
 * macOS user takes about fifty of them, so a whole digest does not fit there.
 */
private[published] final case class Address(directory: Path, build: String) {
  private def file(kind: String): Path = directory.resolve(s"${build.take(16)}.$kind")

  def socket: Path = file("sock")

  /**
   * What the process holds for as long as it lives, and nobody ever deletes. A lock is on the file
   * and not on the name: were the name given to a new file while the old one is held, two processes
   * would each hold a lock and both would think themselves alone. Measured on 2026-12-25.
   */
  def lock: Path = file("lock")
}

private[published] object Address {

  /** The address of the build this process is. */
  def standard(): Address =
    Address(
      directory(
        Option(System.getenv("XDG_RUNTIME_DIR")).map(Path.of(_)),
        Path.of(System.getProperty("java.io.tmpdir")),
        System.getProperty("user.name")),
      build(classpath(), System.getProperty("java.runtime.version")))

  /** Every entry of this process's classpath, in its order. */
  def classpath(): Vector[Path] =
    System.getProperty("java.class.path").split(java.io.File.pathSeparator).toVector.filter(_.nonEmpty).map(Path.of(_))

  /**
   * A digest of every byte that can decide an answer: each entry of the classpath in order, and the
   * version of Java.
   *
   * Every entry, and not the jars of this repository alone, because a development an import names is
   * found on the whole classpath (`Importable.discovered`): with a third party's jar replaced and
   * the rest as it was, the process keeping the old one would still be asked, and would answer about
   * a development that is gone. The bytes, and not the version, because every build of a checkout
   * has the same version. The distribution's 94 MB are read at each question.
   */
  def build(entries: Vector[Path], java: String): String = {
    val digest = MessageDigest.getInstance("SHA-256")
    def number(value: Long): Unit = digest.update(ByteBuffer.allocate(8).putLong(value).flip())
    def text(value: String): Unit = { val bytes = value.getBytes(UTF_8); number(bytes.length); digest.update(bytes) }
    text(java)
    entries.foreach { entry =>
      val files = contents(entry)
      number(files.size)
      files.foreach { case (name, file) =>
        text(name)
        number(Files.size(file))
        Using.resource(new DigestInputStream(Files.newInputStream(file), digest))(_.transferTo(OutputStream.nullOutputStream()))
      }
    }
    HexFormat.of.formatHex(digest.digest())
  }

  /**
   * What says, without reading them, that the files of `entries` are still the ones that were there:
   * the size, the time and the identity of each.
   *
   * A process that keeps a build loads its classes as it needs them, so one whose jars are replaced
   * where they stand can go on as a mixture of two builds. [[Resident]] asks this before and after
   * each check, and stops at the first difference.
   */
  def stamps(entries: Vector[Path]): Vector[String] =
    entries.flatMap(contents).map { case (_, file) =>
      try {
        val attributes = Files.readAttributes(file, classOf[BasicFileAttributes])
        s"$file ${attributes.size} ${attributes.lastModifiedTime} ${attributes.fileKey}"
      } catch { case gone: IOException => s"$file $gone" }
    }

  /** The files of an entry by the name each has inside it: itself, or what is under a directory, or nothing. */
  private def contents(entry: Path): Vector[(String, Path)] =
    if (Files.isDirectory(entry))
      Using.resource(Files.walk(entry))(_.iterator.asScala.filter(Files.isRegularFile(_)).toVector)
        .map(file => (entry.relativize(file).toString, file)).sortBy(_._1)
    else if (Files.isRegularFile(entry)) Vector((entry.getFileName.toString, entry))
    else Vector.empty

  /**
   * The directory the processes of `user` meet in: `runtime`, what the environment calls the user's
   * runtime directory, where it is one and belongs to them, and otherwise one of their own in
   * `temporary`.
   *
   * The environment can name somebody else's. Measured on 2026-12-25: a command run for a second
   * user through `sudo` was given the first one's, where it could make nothing. Root can, and what it
   * made there would be a directory the owner is then refused for. Only the owner is asked about and
   * not whether it can be written, because the one that serves and the one that asks have to come to
   * the same place, and an owner does not change between the two.
   */
  def directory(runtime: Option[Path], temporary: Path, user: String): Path =
    runtime.filter(path => path.isAbsolute && Files.isDirectory(path) && belongs(path, user))
      .map(_.resolve("symbolum"))
      .getOrElse(temporary.resolve(s"symbolum-$user"))

  private def belongs(path: Path, user: String): Boolean =
    try Files.getOwner(path) == principal(path, user)
    catch {
      case _: IOException => false
      case _: UnsupportedOperationException => false
    }

  private def principal(path: Path, user: String): UserPrincipal =
    path.getFileSystem.getUserPrincipalLookupService.lookupPrincipalByName(user)

  /**
   * Why `directory` is not one to meet in, and nothing where it is: a directory of this user that
   * nobody else can enter, and not a link to one.
   *
   * Both sides ask. The process that serves reads any file it is told to with its user's rights, and
   * the one that asks believes the verdict it gets; in a directory somebody else made under `/tmp`,
   * either could be talking to them.
   */
  def refusal(directory: Path): Option[String] =
    try {
      val attributes = Files.readAttributes(directory, classOf[PosixFileAttributes], LinkOption.NOFOLLOW_LINKS)
      val user = principal(directory, System.getProperty("user.name"))
      if (!attributes.isDirectory) Some(s"$directory is not a directory")
      else if (attributes.owner != user) Some(s"$directory belongs to ${attributes.owner}")
      else if (attributes.permissions != Owner) Some(s"$directory can be entered by others")
      else None
    } catch {
      case error: IOException => Some(s"$directory cannot be read: $error")
      case _: UnsupportedOperationException => Some(s"$directory is on a file system that does not say who may enter")
    }

  /** Make `directory` where there is none, and answer what [[refusal]] answers about it. */
  def prepare(directory: Path): Option[String] =
    try {
      Files.createDirectory(directory, PosixFilePermissions.asFileAttribute(Owner))
      refusal(directory)
    } catch {
      case _: FileAlreadyExistsException => refusal(directory)
      case error: IOException => Some(s"$directory cannot be made: $error")
      case _: UnsupportedOperationException => Some(s"$directory is on a file system that does not say who may enter")
    }

  private val Owner = PosixFilePermissions.fromString("rwx------")
}
