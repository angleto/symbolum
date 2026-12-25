package licences

import java.nio.file.Path
import java.util.zip.ZipFile

import scala.jdk.CollectionConverters.*
import scala.util.Using

/**
 * What the distribution says about the libraries it carries: which they are, under which licence,
 * and where the notice each one asks to keep is.
 *
 * The list is generated from what sbt resolved, so a dependency that arrives through another one is
 * on it without anybody writing it down, and one that cannot be accounted for stops the packaging
 * instead of shipping. `docs/adr/0105` is the decision. This file holds the rules and nothing of
 * sbt's: `build.sbt` hands it the resolution, and `ThirdPartySpec` in `modules/dist` compiles this
 * same file into its test scope, so every refusal below is seen refusing without a build inside the
 * build.
 *
 * What it does not establish: that a licence declared in a POM is the one the authors meant, and
 * that a jar with a notice of its own has a complete one. Where somebody read further than the POM,
 * what they found is in `modules/dist/licences/recorded.txt`.
 */
object ThirdParty {

  /** A licence this distribution knows how to carry, with the ways a POM writes it. */
  enum Licence(val id: String, val names: Set[String], val addresses: Set[String]) {
    case Apache2
        extends Licence(
          "Apache-2.0",
          Set(
            "apache-2.0",
            "apache 2.0",
            "apache license, version 2.0",
            "the apache license, version 2.0",
            "the apache software license, version 2.0"
          ),
          Set("apache.org/licenses/license-2.0", "opensource.org/licenses/apache-2.0")
        )
    case Bsd2
        extends Licence(
          "BSD-2-Clause",
          Set("bsd-2-clause", "bsd 2-clause"),
          Set("opensource.org/licenses/bsd-2-clause")
        )
    case Bsd3
        extends Licence(
          "BSD-3-Clause",
          Set("bsd-3-clause", "bsd 3-clause"),
          Set("opensource.org/licenses/bsd-3-clause")
        )
    case Mit
        extends Licence(
          "MIT",
          Set("mit", "mit license", "the mit license", "the mit license (mit)"),
          Set("opensource.org/licenses/mit", "opensource.org/license/mit", "spdx.org/licenses/mit")
        )
    case Cc0
        extends Licence(
          "CC0-1.0",
          Set("cc0-1.0", "public domain, per creative commons cc0"),
          Set("creativecommons.org/publicdomain/zero/1.0")
        )
    // The two below are met only inside a jar whose own licence is another one. Neither has a way a
    // POM writes it, so a library declaring one is refused until somebody has read what it asks.
    case Mpl2 extends Licence("MPL-2.0", Set.empty, Set.empty)
    case CcBy25 extends Licence("CC-BY-2.5", Set.empty, Set.empty)
  }

  object Licence {
    def withId(id: String): Option[Licence] = Licence.values.find(_.id == id)

    /** The licence a POM means by a name and an address, either of which may be the one that says. */
    def declared(name: String, address: Option[String]): Option[Licence] = {
      val bare = address.map(
        _.trim.toLowerCase
          .replaceFirst("^https?://(www\\.)?", "")
          .replaceFirst("(\\.txt|\\.html|\\.php|/)$", "")
      )
      Licence.values
        .find(licence => bare.exists(licence.addresses))
        .orElse(Licence.values.find(_.names(name.trim.toLowerCase)))
    }
  }

  /** A library as the resolution has it: `organization:name:version`, and what its POM declares. */
  final case class Library(coordinate: String, declared: Seq[(String, Option[String])])

  /** A jar of the archive: its path there, its file here, and its library unless it is our own. */
  final case class Carried(path: String, file: Path, library: Option[Library])

  /** One entry of `recorded.txt`, about whole libraries or about a part inside one. */
  final case class Recorded(
      libraries: Seq[String],
      part: Option[String],
      at: Option[String],
      licence: Option[String],
      texts: Seq[String],
      source: Option[String],
      reason: Option[String]
  ) {
    def subject: String = libraries.mkString(", ") + part.fold("")(name => s" ($name)")
  }

  /** The list as the archive carries it, and the texts beside `recorded.txt` that it names. */
  final case class Listing(text: String, texts: Seq[String])

  val ListName = "THIRD-PARTY-LICENCES.txt"
  val TextDirectory = "licences"

  /** The one text many libraries share, because the licence asks for a copy of itself. */
  val ApacheText = "Apache-2.0.txt"

  private val OwnIdentity = "META-INF/symbolum/build.properties"

  private val Keys = Seq("library", "part", "at", "licence", "text", "source", "reason")

  /**
   * `recorded.txt` read: entries separated by blank lines, `key: value` lines, `#` for a comment,
   * and a line starting with a space continuing the one above it.
   */
  def recorded(text: String): Either[Seq[String], Seq[Recorded]] = {
    val lines = text.linesIterator.filterNot(_.startsWith("#")).toVector
    val blocks = lines
      .foldLeft(Vector(Vector.empty[String])) { (blocks, line) =>
        if (line.trim.isEmpty) blocks :+ Vector.empty
        else if (line.startsWith(" ") && blocks.last.nonEmpty)
          blocks.init :+ (blocks.last.init :+ s"${blocks.last.last} ${line.trim}")
        else blocks.init :+ (blocks.last :+ line)
      }
      .filter(_.nonEmpty)

    val read = blocks.map { block =>
      val pairs = block.map { line =>
        line.split(": ", 2) match {
          case Array(key, value) if Keys.contains(key) => Right(key -> value.trim)
          case _ => Left(s"recorded.txt: `$line` is not `key: value`, a key being one of ${Keys.mkString(", ")}")
        }
      }
      val fields = pairs.collect { case Right(pair) => pair }
      def all(key: String): Seq[String] = fields.collect { case (`key`, value) => value }
      val entry = Recorded(
        all("library"),
        all("part").headOption,
        all("at").headOption,
        all("licence").headOption,
        all("text"),
        all("source").headOption,
        all("reason").headOption
      )
      val faults =
        pairs.collect { case Left(fault) => fault } ++
          Seq("part", "at", "licence", "source", "reason")
            .filter(all(_).size > 1)
            .map(key => s"recorded.txt: ${entry.subject} gives `$key` more than once") ++
          incomplete(entry)
      if (faults.isEmpty) Right(entry) else Left(faults)
    }
    val faults = read.collect { case Left(faults) => faults }.flatten
    if (faults.nonEmpty) Left(faults) else Right(read.collect { case Right(entry) => entry })
  }

  private def incomplete(entry: Recorded): Seq[String] = {
    val named = if (entry.libraries.isEmpty) "an entry with no `library`" else entry.subject
    Seq(
      Option.when(entry.libraries.isEmpty)("names no library"),
      Option.when(entry.source.isEmpty)("has no `source`, so nobody can read it again"),
      Option.when(entry.reason.isEmpty)("has no `reason`"),
      Option.when(entry.part.isDefined && (entry.at.isEmpty || entry.licence.isEmpty || entry.texts.isEmpty))(
        "is about a part, which needs `at`, `licence` and `text`"
      ),
      Option.when(entry.part.isEmpty && entry.at.isDefined)("says `at` and names no part"),
      Option.when(entry.part.isEmpty && entry.licence.isEmpty && entry.texts.isEmpty)(
        "gives neither a `licence` nor a `text`"
      ),
      entry.licence.filter(Licence.withId(_).isEmpty).map(id => s"says `$id`, which is no licence known here")
    ).flatten.map(fault => s"recorded.txt: $named $fault")
  }

  /**
   * The list, or every reason there is none. `texts` are the files beside `recorded.txt`, and
   * `origin` is the paragraph that says where the source of this build is.
   */
  def listing(
      carried: Seq[Carried],
      entries: Seq[Recorded],
      texts: Set[String],
      origin: String
  ): Either[Seq[String], Listing] = {
    val whole = entries.filter(_.part.isEmpty)
    val parts = entries.filter(_.part.isDefined)
    val inside = carried.map(jar => jar.path -> entriesOf(jar.file)).toMap
    val libraries = carried.flatMap(_.library.map(_.coordinate)).toSet
    val (own, others) = carried.partition(_.library.isEmpty)

    val sections = for {
      jar <- others.sortBy(_.path)
      library <- jar.library
    } yield section(jar, library, inside(jar.path), whole, parts)
    val used = sections.collect { case Right((_, names)) => names }.flatten.distinct.sorted

    val strangers = own.filterNot(jar => inside(jar.path).contains(OwnIdentity)).map { jar =>
      s"${jar.path} is neither a library the build resolved nor a jar of this build"
    }
    val faults =
      strangers ++
        repeated(carried.map(_.path)).map(path => s"$path is in the archive more than once") ++
        repeated(whole.flatMap(_.libraries)).map(library => s"recorded.txt: $library has more than one entry") ++
        entries.flatMap(_.libraries).distinct.filterNot(libraries).map(stale(_, libraries)) ++
        sections.collect { case Left(faults) => faults }.flatten ++
        entries.flatMap(_.texts).distinct.filterNot(texts)
          .map(name => s"recorded.txt names $name, which is not beside it") ++
        // Asked only of a list that is otherwise whole, since a refused library uses no text.
        (if (sections.forall(_.isRight))
           (texts -- used).toSeq.sorted.map(name => s"$TextDirectory/$name is named by nothing: delete it")
         else Seq.empty)

    if (faults.nonEmpty) Left(faults)
    else
      Right(
        Listing(
          (heading(origin) ++ own.map(_.path).sorted ++ Seq("", Others, "") ++
            sections.collect { case Right((lines, _)) => lines }.flatten).mkString("", "\n", "\n"),
          used
        )
      )
  }

  /** What the list says of one library, with the texts it names beside itself, or why it cannot. */
  private def section(
      jar: Carried,
      library: Library,
      inside: Set[String],
      whole: Seq[Recorded],
      parts: Seq[Recorded]
  ): Either[Seq[String], (Seq[String], Seq[String])] = {
    val coordinate = library.coordinate
    val entry = whole.find(_.libraries.contains(coordinate))
    val held = inside.filter(isNotice).toSeq.sorted
    val written = library.declared.map((name, address) => name + address.fold("")(at => s" <$at>"))

    val licences: Either[Seq[String], Seq[Licence]] = entry.flatMap(_.licence).flatMap(Licence.withId) match {
      case Some(licence) => Right(Seq(licence))
      case None =>
        val read = library.declared.map((name, address) => Licence.declared(name, address))
        if (read.nonEmpty && read.forall(_.isDefined)) Right(read.flatten)
        else
          Left(
            Seq(
              s"$coordinate declares ${if (written.isEmpty) "no licence" else written.mkString(" or ")}, which is " +
                "not one this distribution knows how to carry: read it, and record what it asks in recorded.txt"
            )
          )
    }

    licences.flatMap { licences =>
      val shared = if (licences.contains(Licence.Apache2)) Seq(ApacheText) else Seq.empty
      val beside = shared ++ entry.fold(Seq.empty)(_.texts)
      val textless = Option.when(beside.isEmpty && !held.exists(isLicence))(
        s"$coordinate is under ${licences.map(_.id).mkString(" or ")}, which asks for its notice to travel " +
          "with every copy, and neither its jar nor recorded.txt has the text"
      )
      val inner = parts.filter(_.libraries.contains(coordinate))
      val absent = for {
        part <- inner
        at <- part.at.toSeq
        if !inside.exists(_.startsWith(at))
      } yield s"recorded.txt: $coordinate holds nothing at $at, so ${part.part.mkString} is no longer in it"
      val faults = textless.toSeq ++ absent
      val lines =
        Seq(
          jar.path,
          s"  library: $coordinate",
          s"  licence: ${licences.map(_.id).distinct.mkString(" OR ")}"
        ) ++
          written.map(text => s"  as its POM declares it: $text") ++
          beside.map(name => s"  text: $TextDirectory/$name") ++
          held.map(name => s"  text in the jar: $name") ++
          entry.flatMap(_.source).map(source => s"  read at: $source") ++
          inner.flatMap(part =>
            Seq(
              s"  part: ${part.part.mkString}, at ${part.at.mkString}",
              s"    licence: ${part.licence.mkString}"
            ) ++
              part.texts.map(name => s"    text: $TextDirectory/$name") ++
              part.source.map(source => s"    read at: $source")
          ) :+ ""
      if (faults.isEmpty) Right(lines -> (beside ++ inner.flatMap(_.texts))) else Left(faults)
    }
  }

  private def heading(origin: String): Seq[String] =
    s"""The jars this distribution carries, and the licence of each
       |
       |Generated when the distribution is packaged, from the libraries the build resolved. A path after
       |`text:` is a file of this distribution. A path after `text in the jar:` is a file inside the jar
       |above it, where its authors put it. A `part:` is somebody else's work inside that jar, under a
       |licence of its own.
       |
       |$origin
       |
       |Symbolum is under the GNU Affero General Public License, version 3 or any later version, whose
       |text is in LICENSE. These jars are its own:
       |""".stripMargin.linesIterator.toSeq :+ ""

  private val Others = "These are libraries of others, each under its own licence:"

  private def stale(library: String, resolved: Set[String]): String = {
    val name = library.split(":").init.mkString(":")
    resolved.find(_.split(":").init.mkString(":") == name) match {
      case Some(now) =>
        s"recorded.txt is about $library and the build resolves $now: read its licence again at that version"
      case None =>
        s"recorded.txt is about $library, which the distribution does not carry: delete the entry"
    }
  }

  private def repeated(names: Seq[String]): Seq[String] =
    names.groupBy(identity).collect { case (name, all) if all.size > 1 => name }.toSeq.sorted

  private def entriesOf(jar: Path): Set[String] =
    Using.resource(new ZipFile(jar.toFile))(_.entries.asScala.filterNot(_.isDirectory).map(_.getName).toSet)

  // A file whose name says so, at any depth, since jars put them at the root, under `META-INF` and
  // under `META-INF/license`. Code is left out because a class may be called `LicenseHeader`.
  private val Notice = """(?i).*(licen[cs]e|notice|copying|copyright)[^/]*""".r
  private val LicenceText = """(?i).*(licen[cs]e|copying)[^/]*""".r
  private val Code = Set("class", "tasty", "java", "scala", "sjsir")

  private def isNotice(entry: String): Boolean =
    Notice.matches(entry) && !Code(entry.split('.').last)

  private def isLicence(entry: String): Boolean = isNotice(entry) && LicenceText.matches(entry)
}
