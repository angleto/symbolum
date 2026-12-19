package garden.xeno.symbolum.warm

import java.io.{ByteArrayInputStream, DataInputStream}
import java.nio.charset.StandardCharsets
import java.nio.file.{FileSystems, Files, Path}

import scala.jdk.CollectionConverters.*
import scala.util.Using

/**
 * The classes of one module, read once into memory, with what refers to what.
 *
 * Read whole at the start because a class loader reads a class when it is first needed, and the
 * directory it would read is the one the next compile writes over.
 *
 * `bytes` is by binary name. A **unit** is the name up to the first `$`: an object, its companion and
 * everything nested in them, which is what is compiled together and reloaded together.
 */
final class Classes private (val bytes: Map[String, Array[Byte]], private val mentions: Map[String, Set[String]]) {

  private lazy val forward: Map[String, Set[String]] =
    mentions.toVector
      .groupMap((name, _) => Classes.unit(name))(_._2)
      .view.mapValues(_.foldLeft(Set.empty[String])(_ ++ _)).toMap

  /** These classes with `later` put over them. What each mentions is read once, when it is first met. */
  def withOver(later: Classes): Classes = new Classes(bytes ++ later.bytes, mentions ++ later.mentions)

  /** The units of this module `unit` mentions. */
  def refersTo(unit: String): Set[String] = forward.getOrElse(unit, Set.empty).filter(units)

  lazy val units: Set[String] = bytes.keySet.map(Classes.unit)

  private lazy val backward: Map[String, Set[String]] =
    forward.toVector.flatMap((from, to) => to.map(_ -> from)).groupMap(_._1)(_._2).view.mapValues(_.toSet).toMap

  /** Every unit reachable from `start` along `next`, `start` included, not going on from a unit in `through`. */
  private def closure(start: Set[String], stop: String => Boolean)(next: String => Set[String]): Set[String] = {
    @scala.annotation.tailrec
    def go(open: List[String], seen: Set[String]): Set[String] = open match {
      case Nil => seen
      case unit :: rest =>
        val fresh = if (stop(unit)) Set.empty else next(unit) -- seen
        go(fresh.toList ++ rest, seen ++ fresh)
    }
    go(start.toList, start)
  }

  /**
   * What must be loaded afresh when `changed` is: every unit that mentions one of them, since a class
   * sees one class under each name and would otherwise be handed an object of the other.
   *
   * Not followed through `chain`. Every development mentions the chain, for its own `standard`, and
   * the chain mentions every development, so following it answers with the whole module whatever
   * changed. No development reads the chain while it is being built by it.
   */
  def reloading(changed: Set[String], chain: String): Set[String] =
    closure(changed + chain, _ == chain)(unit => backward.getOrElse(unit, Set.empty))

  /**
   * Whether building `owner` can run code of `changed` before any step inside it does: some unit of
   * them is reachable from it without passing through another owner, whose code runs in a step of its
   * own, and is not one of `inside`, the owners whose steps `owner`'s step contains.
   *
   * Those are left out because a step that contains others mentions all of them, so counting them
   * would call it changed from its start whichever of them was edited, and every step before that one
   * would run again. What this gives up: a constant of an inner development that the outer one reads
   * before building it.
   */
  def runs(owner: String, changed: Set[String], owners: Set[String], inside: Set[String]): Boolean =
    closure(Set(owner), unit => unit != owner && owners(unit))(refersTo).exists(unit => changed(unit) && !inside(unit))
}

object Classes {

  def apply(bytes: Map[String, Array[Byte]]): Classes =
    new Classes(bytes, bytes.view.mapValues(referred).toMap)

  /** `a/b/C$D` and `a.b.C$D` are both of the unit `a.b.C`. */
  def unit(name: String): String = name.replace('/', '.').takeWhile(_ != '$')

  /** The classes in `home`, a directory or a jar: sbt hands a module over as either. */
  def read(home: Path): Classes =
    if (Files.isDirectory(home)) under(home)
    else Using.resource(FileSystems.newFileSystem(home))(jar => under(jar.getPath("/")))

  private def under(root: Path): Classes =
    Classes(Using.resource(Files.walk(root)) { paths =>
      paths.iterator.asScala.filter(_.toString.endsWith(".class")).map { path =>
        val name = root.relativize(path).iterator.asScala.mkString(".").stripSuffix(".class")
        name -> Files.readAllBytes(path)
      }.toMap
    })

  /** The names in `text` shaped like a class's: parts of a name with slashes between them. */
  private def names(text: String): Iterator[String] =
    // Most entries are no such thing, and the shapes are looked for by splitting and not by a
    // pattern, which went back over every long entry once per character of it.
    if (text.indexOf('/') < 0) Iterator.empty
    else text.split("[^A-Za-z0-9_$/]+").iterator.filter(_.indexOf('/') > 0)

  /**
   * The units a class file mentions, read off the text entries of its constant pool: the classes it
   * names, the types in its descriptors and in its signatures.
   *
   * It answers with more than the class uses, a string that happens to be shaped like a class name
   * included, and never with less. The error costs a step run that need not have been.
   */
  def referred(code: Array[Byte]): Set[String] = {
    val in = new DataInputStream(new ByteArrayInputStream(code))
    require(in.readInt() == 0xcafebabe, "not a class file")
    in.skipNBytes(4)
    val entries = in.readUnsignedShort()
    @scala.annotation.tailrec
    def go(index: Int, found: Set[String]): Set[String] =
      if (index >= entries) found
      else
        in.readUnsignedByte() match {
          case 1 =>
            val text = new String(in.readNBytes(in.readUnsignedShort()), StandardCharsets.UTF_8)
            // A descriptor's `L` is part of the name read, and a name can begin with one.
            go(index + 1, found ++ names(text).flatMap(name => Iterator(name) ++ Option.when(name.startsWith("L"))(name.drop(1))).map(unit))
          case 3 | 4 | 9 | 10 | 11 | 12 | 17 | 18 =>
            in.skipNBytes(4)
            go(index + 1, found)
          case 5 | 6 =>
            in.skipNBytes(8)
            go(index + 2, found) // a long or a double takes two places in the pool
          case 7 | 8 | 16 | 19 | 20 =>
            in.skipNBytes(2)
            go(index + 1, found)
          case 15 =>
            in.skipNBytes(3)
            go(index + 1, found)
          case tag => throw new IllegalArgumentException(s"a constant pool entry of unknown tag $tag")
        }
    go(1, Set.empty)
  }

  /** A loader that defines `own` itself and asks `parent` for everything else. */
  final class Loader(own: Map[String, Array[Byte]], parent: ClassLoader) extends ClassLoader(parent) {
    override def loadClass(name: String, resolve: Boolean): Class[?] =
      own.get(name) match {
        case None => super.loadClass(name, resolve)
        case Some(code) =>
          getClassLoadingLock(name).synchronized {
            val loaded = Option(findLoadedClass(name)).getOrElse(defineClass(name, code, 0, code.length))
            if (resolve) resolveClass(loaded)
            loaded
          }
      }
  }
}
