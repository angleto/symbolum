package garden.xeno.symbolum.dist

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import java.util.zip.{ZipEntry, ZipOutputStream}

import scala.jdk.CollectionConverters.*
import scala.util.Using

import org.scalatest.{BeforeAndAfterAll, LoneElement}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import licences.ThirdParty
import licences.ThirdParty.{Carried, Library, Licence, Recorded}

/**
 * The list of third-party licences, over jars built for the purpose: what it says, and every library
 * it refuses to say anything about.
 *
 * The subject is `project/ThirdParty.scala`, which the build runs when it packages the distribution
 * and `build.sbt` compiles into this test scope as well. Packaging puts one input to it, the
 * libraries there are, and that input is accepted; the refusals are what keep the next library from
 * shipping without its notice, and they are seen here or nowhere.
 *
 * What no test here says is that the archive is right once packaged. That is asked of the finished
 * file, by `tools/distribution_licences.py` in CI and before a release.
 */
final class ThirdPartySpec extends AnyFlatSpec with Matchers with LoneElement with BeforeAndAfterAll {

  private val Origin = "This is a version of the tests."
  private val Apache = Seq("Apache 2.0" -> Some("http://www.apache.org/licenses/LICENSE-2.0.txt"))
  private val Mit = Seq("MIT License" -> Some("https://opensource.org/license/mit"))
  private val Epl = Seq("Eclipse Public License, Version 2.0" -> Some("http://www.eclipse.org/legal/epl-2.0"))

  private lazy val work: Path = Files.createTempDirectory("third-party-spec")

  override protected def afterAll(): Unit =
    Using.resource(Files.walk(work))(_.iterator.asScala.toVector.reverse.foreach(Files.delete))

  private def jar(name: String, entries: String*): Path = {
    val path = work.resolve(name)
    Using.resource(new ZipOutputStream(Files.newOutputStream(path))) { out =>
      entries.foreach { entry =>
        out.putNextEntry(new ZipEntry(entry))
        out.write("text".getBytes(StandardCharsets.UTF_8))
        out.closeEntry()
      }
    }
    path
  }

  private def library(
      name: String,
      declared: Seq[(String, Option[String])],
      entries: String*
  ): Carried =
    Carried(
      s"lib/$name.jar",
      jar(s"$name.jar", "a/A.class" +: entries*),
      Some(Library(s"org:$name:1", declared))
    )

  private def entry(text: String): Recorded =
    ThirdParty.recorded(text) match {
      case Right(Seq(one)) => one
      case other => fail(s"not one entry: $other")
    }

  private def text(name: String): Recorded =
    entry(s"library: org:$name:1\ntext: $name.txt\nsource: https://example.invalid\nreason: none in the jar")

  private def faults(
      carried: Seq[Carried],
      entries: Seq[Recorded] = Seq.empty,
      texts: Set[String] = Set.empty
  ): Seq[String] =
    ThirdParty.listing(carried, entries, texts, Origin) match {
      case Left(found) => found
      case Right(listing) => fail(s"accepted:\n${listing.text}")
    }

  private def accepted(
      carried: Seq[Carried],
      entries: Seq[Recorded],
      texts: Set[String]
  ): ThirdParty.Listing =
    ThirdParty.listing(carried, entries, texts, Origin) match {
      case Right(listing) => listing
      case Left(found) => fail(found.mkString("refused:\n  ", "\n  ", ""))
    }

  "A licence" should "be read off the name or the address a POM gives, whichever says" in {
    Licence.declared("The Apache Software License, Version 2.0", None) shouldBe Some(Licence.Apache2)
    // jline's POM: the name says which family and only the address says which licence.
    Licence.declared("The BSD License", Some("https://opensource.org/licenses/BSD-3-Clause")) shouldBe
      Some(Licence.Bsd3)
    Licence.declared("The BSD License", None) shouldBe None
    // util-interface's: the address is a page of its repository.
    Licence.declared("Apache-2.0", Some("https://github.com/sbt/sbt/blob/develop/LICENSE")) shouldBe
      Some(Licence.Apache2)
    Licence.declared("GNU General Public License, version 2", None) shouldBe None
  }

  "The list" should "name every jar, its licence, and where each text is" in {
    val own = Carried("lib/own.jar", jar("own.jar", "META-INF/symbolum/build.properties"), None)
    val listing = accepted(
      Seq(
        library("shared", Apache, "META-INF/NOTICE"),
        library("bare", Mit),
        library("full", Mit, "META-INF/LICENSE"),
        own
      ),
      Seq(
        text("bare"),
        entry(
          "library: org:full:1\npart: a part\nat: a/\nlicence: BSD-3-Clause\ntext: part.txt\n" +
            "source: https://example.invalid/part\nreason: not said by the jar"
        )
      ),
      Set("Apache-2.0.txt", "bare.txt", "part.txt")
    )

    listing.texts shouldBe Seq("Apache-2.0.txt", "bare.txt", "part.txt")
    listing.text should include(Origin)
    val lines = listing.text.linesIterator.toVector
    lines.filter(_.startsWith("lib/")) shouldBe
      Vector("lib/own.jar", "lib/bare.jar", "lib/full.jar", "lib/shared.jar")
    lines.slice(lines.indexOf("lib/full.jar"), lines.indexOf("lib/shared.jar")) shouldBe Vector(
      "lib/full.jar",
      "  library: org:full:1",
      "  licence: MIT",
      "  as its POM declares it: MIT License <https://opensource.org/license/mit>",
      "  text in the jar: META-INF/LICENSE",
      "  part: a part, at a/",
      "    licence: BSD-3-Clause",
      "    text: licences/part.txt",
      "    read at: https://example.invalid/part",
      ""
    )
    lines should contain allOf (
      "  text: licences/Apache-2.0.txt",
      "  text in the jar: META-INF/NOTICE",
      "  text: licences/bare.txt"
    )
  }

  it should "refuse a library whose licence asks for its notice and which has none anywhere" in {
    faults(Seq(library("bare", Mit))) shouldBe Seq(
      "org:bare:1 is under MIT, which asks for its notice to travel with every copy, and neither its jar nor " +
        "recorded.txt has the text"
    )
    // A NOTICE is not the text of a licence, and a class called after one is no text at all.
    faults(Seq(library("noticed", Mit, "META-INF/NOTICE", "a/License.class"))) should have size 1
  }

  it should "refuse a licence it does not know, and take the one an entry says it is taken under" in {
    val eclipse = library("eclipse", Epl)
    faults(Seq(eclipse)).loneElement should include(
      "org:eclipse:1 declares Eclipse Public License, Version 2.0 <http://www.eclipse.org/legal/epl-2.0>"
    )
    faults(Seq(library("silent", Seq.empty))).loneElement should include("declares no licence")

    val taken = entry(
      "library: org:eclipse:1\nlicence: BSD-3-Clause\ntext: edl.txt\n" +
        "source: https://example.invalid\nreason: two offered"
    )
    accepted(Seq(eclipse), Seq(taken), Set("edl.txt")).text should include("  licence: BSD-3-Clause\n")
  }

  it should "refuse a jar that is neither a library it was given nor one of this build's" in {
    faults(Seq(Carried("lib/stray.jar", jar("stray.jar", "a/A.class"), None))) shouldBe Seq(
      "lib/stray.jar is neither a library the build resolved nor a jar of this build"
    )
  }

  it should "refuse an entry about a version the build no longer resolves, saying which it does" in {
    val moved = entry(
      "library: org:bare:0\ntext: bare.txt\nsource: https://example.invalid\nreason: none in the jar"
    )
    val found = faults(Seq(library("bare", Mit, "LICENSE")), Seq(moved), Set("bare.txt"))
    found should contain(
      "recorded.txt is about org:bare:0 and the build resolves org:bare:1: " +
        "read its licence again at that version"
    )

    faults(Seq(library("bare", Mit, "LICENSE")), Seq(text("gone")), Set("gone.txt")) should contain(
      "recorded.txt is about org:gone:1, which the distribution does not carry: delete the entry"
    )
  }

  it should "refuse a part that is no longer in its jar" in {
    val part = entry(
      "library: org:full:1\npart: a part\nat: gone/\nlicence: MIT\ntext: part.txt\n" +
        "source: https://example.invalid\nreason: x"
    )
    faults(Seq(library("full", Mit, "LICENSE")), Seq(part), Set("part.txt")) shouldBe Seq(
      "recorded.txt: org:full:1 holds nothing at gone/, so a part is no longer in it"
    )
  }

  it should "refuse a text that is missing, and one that nothing names" in {
    faults(Seq(library("bare", Mit)), Seq(text("bare")), Set.empty) shouldBe Seq(
      "recorded.txt names bare.txt, which is not beside it"
    )
    faults(Seq(library("bare", Mit)), Seq(text("bare")), Set("bare.txt", "left.txt")) shouldBe Seq(
      "licences/left.txt is named by nothing: delete it"
    )
  }

  it should "refuse two entries about one library, and one path carried twice" in {
    val bare = library("bare", Mit)
    faults(Seq(bare), Seq(text("bare"), text("bare")), Set("bare.txt")) shouldBe Seq(
      "recorded.txt: org:bare:1 has more than one entry"
    )
    faults(Seq(bare, bare), Seq(text("bare")), Set("bare.txt")) shouldBe Seq(
      "lib/bare.jar is in the archive more than once"
    )
  }

  "An entry" should "say where it was read and why it exists, and name keys that are known" in {
    def refused(text: String): Seq[String] = ThirdParty.recorded(text).left.getOrElse(fail(s"accepted: $text"))

    Seq(
      "library: org:a:1\ntext: a.txt\nreason: x" -> "has no `source`",
      "library: org:a:1\ntext: a.txt\nsource: x" -> "has no `reason`",
      "text: a.txt\nsource: x\nreason: x" -> "names no library",
      "library: org:a:1\nsource: x\nreason: x" -> "gives neither a `licence` nor a `text`",
      "library: org:a:1\nlicence: WTFPL\nsource: x\nreason: x" -> "says `WTFPL`",
      "library: org:a:1\npart: b\ntext: a.txt\nsource: x\nreason: x" -> "needs `at`",
      "library: org:a:1\nat: b/\ntext: a.txt\nsource: x\nreason: x" -> "says `at` and names no part",
      "library: org:a:1\nlicense: MIT\ntext: a.txt\nsource: x\nreason: x" -> "`license: MIT`",
      "library: org:a:1\ntext: a.txt\nsource: x\nsource: y\nreason: x" -> "gives `source` more than once"
    ).foreach((text, fault) => withClue(s"$text\n")(refused(text).loneElement should include(fault)))
  }

  it should "run over several lines and be apart from its neighbours and from comments" in {
    val read = ThirdParty.recorded(
      "# a comment\nlibrary: org:a:1\nlibrary: org:b:1\ntext: a.txt\nsource: x\nreason: one\n  two\n\n\n# another\n" +
        "library: org:c:1\ntext: c.txt\nsource: x\nreason: three\n"
    )
    read.map(_.map(_.libraries)) shouldBe Right(Seq(Seq("org:a:1", "org:b:1"), Seq("org:c:1")))
    read.map(_.flatMap(_.reason)) shouldBe Right(Seq("one two", "three"))
  }

  "The entries this repository keeps" should "be readable, and have beside them the texts they name and no others" in {
    // Whether each is about a library the distribution carries is the resolution's to say, and the
    // packaging asks it. This is the half a suite can ask without packaging anything.
    val directory = Paths.get("modules/dist/licences")
    val beside = Using.resource(Files.list(directory))(_.iterator.asScala.map(_.getFileName.toString).toSet)
    val read = ThirdParty.recorded(Files.readString(directory.resolve("recorded.txt")))
    val entries = read.fold(found => fail(found.mkString("\n")), identity)

    entries should not be empty
    entries.flatMap(_.texts).toSet + ThirdParty.ApacheText + "recorded.txt" shouldBe beside
  }
}
