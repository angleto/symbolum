package garden.xeno.symbolum.published

import java.io.{File, IOException, OutputStream}
import java.net.URLClassLoader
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

  /**
   * What a process is started with that says where it meets the others and which build it is.
   * Gathered in one value so that a test can start the command somewhere else than where it runs.
   */
  final case class Setting(runtime: Option[Path], temporary: Path, user: String, classpath: Vector[Path], java: String) {

    /** The address of the build, or why it cannot be told which build this is. */
    def address: Either[String, Address] =
      if (tells(classpath)) Right(Address(directory(runtime, temporary, user), build(classpath, java)))
      else Left("this process cannot tell which build it is: what it was started with does not name the files its classes came from")

    def stamps: Vector[String] = Address.stamps(classpath)
  }

  /** What this JVM writes the names of files in, which is the locale's and nobody can set later. */
  val Names: String = System.getProperty("sun.jnu.encoding", "")

  /**
   * Whether `name` is the same file to a process that writes names in `encoding` as to one that writes
   * them in UTF-8. Outside ASCII it is not: a process started with `LC_ALL=C` cannot say `Perché.sym`
   * at all, and one started in Latin-1 looks for another file.
   */
  def shared(name: String, encoding: String): Boolean = encoding == "UTF-8" || name.forall(_ < 128)

  /** The setting of this process. */
  def here(): Setting =
    Setting(
      Option(System.getenv("XDG_RUNTIME_DIR")).map(Path.of(_)),
      Path.of(System.getProperty("java.io.tmpdir")),
      System.getProperty("user.name"),
      classpath(getClass.getClassLoader, System.getProperty("java.class.path")),
      System.getProperty("java.runtime.version"))

  /**
   * Every entry a class of `loader` can come from: what the loaders name, the nearest first, and then
   * what the JVM was launched with.
   *
   * The loaders, because the launch alone is not the build everywhere. Through sbt it is sbt's own
   * jar, the same whatever the checkout, and this repository's classes come from a loader sbt made:
   * measured on 2026-12-26, a checkout asked that way was answered by the process of another one.
   */
  def classpath(loader: ClassLoader, launched: String): Vector[Path] = {
    val named = Iterator.iterate(Option(loader))(_.flatMap(inner => Option(inner.getParent))).takeWhile(_.isDefined).flatten
      .collect { case urls: URLClassLoader => urls.getURLs.toVector }.flatten
      .filter(_.getProtocol == "file").map(url => Path.of(url.toURI))
    (named.toVector ++ launched.split(File.pathSeparator).filter(_.nonEmpty).map(Path.of(_))).distinct
  }

  /**
   * Whether `entries` hold the file this very class was loaded from. Where they do not, whatever
   * loaded it is of a kind [[classpath]] does not read, and a digest of the rest would be the same
   * for two builds.
   */
  private def tells(entries: Vector[Path]): Boolean =
    Option(getClass.getProtectionDomain.getCodeSource).map(source => Path.of(source.getLocation.toURI))
      .exists(own => entries.exists(entry => Files.exists(entry) && Files.isSameFile(entry, own)))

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
