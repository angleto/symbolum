package garden.xeno.symbolum.scan

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import Figures.figures

/**
 * What a suite hears about a figure in a sentence, and what the command does to the file.
 *
 * Every document here is made for the case and thrown away: the working tree is not written to.
 */
class HeldFiguresSpec extends AnyFlatSpec with Matchers {

  private final case class After(answer: Option[String], text: String, said: String)

  /** Ask one sentence of one document, at a path under a directory of its own. */
  private def ask(text: String, sentence: Figures, rewrite: Boolean, name: String = "page.md"): After = {
    val directory = Files.createTempDirectory("symbolum-figures-")
    val path = directory.resolve(name)
    try {
      Files.createDirectories(path.getParent)
      Files.writeString(path, text)
      val out = new ByteArrayOutputStream()
      val answer = Console.withOut(out)(sentence.heldIn(path, rewrite))
      After(answer, Files.readString(path), out.toString(StandardCharsets.UTF_8))
    } finally {
      Files.deleteIfExists(path)
      Iterator.iterate[Path](path.getParent)(_.getParent).takeWhile(_.startsWith(directory))
        .foreach(Files.deleteIfExists(_))
    }
  }

  private val library = figures"the library holds ${1303} entries and ${1300} names"

  "A sentence with the right figures" should "be held, wherever the document breaks its lines" in {
    Vector(
      "Today the library holds 1303 entries and 1300 names.",
      "Today the library\nholds 1303\nentries and 1300 names.",
      "/**\n * Today the library holds 1303\n * entries and 1300 names.\n */",
      "// Today the library holds 1303 entries\n// and 1300 names."
    ).foreach { text =>
      withClue(s"$text\n") {
        ask(text, library, rewrite = false) shouldBe After(None, text, "")
        // The command on a tree that is in step writes nothing and says nothing.
        ask(text, library, rewrite = true) shouldBe After(None, text, "")
      }
    }
  }

  it should "not be held by a longer number that ends or begins with the figure" in {
    val steps = figures"in ${640} steps"
    ask("in 1640 steps", figures"${640} steps", rewrite = false).answer shouldBe defined
    ask("in 640 steps", steps, rewrite = false).answer shouldBe None
  }

  "A stale figure" should "be reported with what it says, what the code says and the command" in {
    val text = "the library holds 1302 entries and 1300 names"
    val after = ask(text, library, rewrite = false)

    after.text shouldBe text
    after.answer.get should include("1302 -> 1303, in: the library holds 1303 entries")
    after.answer.get should include(Figures.Command)
    after.answer.get should not include "1300 ->"
  }

  it should "be put right by the command, and nothing beside it moved" in {
    val after = ask("Of 9 kinds\n * the library holds 1302\n * entries and 7 names, 1302 then.\n", library, rewrite = true)

    after.answer shouldBe None
    after.text shouldBe "Of 9 kinds\n * the library holds 1303\n * entries and 1300 names, 1302 then.\n"
    after.said should startWith(Figures.Mark)
    after.said should include("page.md: 1302 -> 1303, 7 -> 1300, in: ")
  }

  it should "leave a dated measurement quoted beside it alone, since the suite spells that one" in {
    ask("it measures 2213 and it measured 625 then", figures"it measures ${2214} and it measured 625 then", rewrite = true)
      .text shouldBe "it measures 2214 and it measured 625 then"
  }

  it should "be read as a word where the document writes a small one so, and as a share" in {
    ask("over two axioms", figures"over ${"three"} axioms", rewrite = true).text shouldBe "over three axioms"
    ask("over ten axioms", figures"over ${11} axioms", rewrite = true).text shouldBe "over 11 axioms"
    ask("| 97 (88.2%) |", figures"| ${98} (${"89.1"}%) |", rewrite = true).text shouldBe "| 98 (89.1%) |"
  }

  "A value that is not a figure" should "be part of the sentence, which has to hold it" in {
    val sentence = figures"`${"Ring"}` proves ${4} of them"
    ask("`Ring` proves 3 of them", sentence, rewrite = true).text shouldBe "`Ring` proves 4 of them"
    ask("`Linarith` proves 3 of them", sentence, rewrite = true).answer shouldBe defined
  }

  "The command" should "refuse a document that does not hold the sentence, and one that holds it twice" in {
    val none = "the library holds a lot"
    val absent = ask(none, library, rewrite = true)
    absent.text shouldBe none
    absent.said shouldBe empty
    absent.answer.get should include("does not hold the sentence")

    val twice = "the library holds 1 entries and 2 names; the library holds 3 entries and 4 names"
    val after = ask(twice, library, rewrite = true)
    after.text shouldBe twice
    after.answer.get should include("2 times")
  }

  it should "never meet a sentence it could not repair, because the suite is told while it is right" in {
    val rows = "| 26 (57.8%) | 10 of 10 |\n| 27 (60.0%) | 10 of 10 |"
    val row = figures"| ${26} (${"57.8"}%) | ${10} of ${10} |"
    ask(rows, row, rewrite = false).answer.get should include("say more of it")
    // A record is never rewritten, so there it does not matter which of the two was meant.
    ask(rows, row, rewrite = false, name = "docs/adr/0001-a-record.md").answer shouldBe None
  }

  it should "leave a decision record and a release note as they are, and keep them red" in {
    Figures.Dated.foreach { directory =>
      val text = "the library holds 1302 entries and 1300 names"
      val after = ask(text, library, rewrite = true, name = s"${directory}0001-a-record.md")

      withClue(directory) {
        after.text shouldBe text
        after.said shouldBe empty
        after.answer.get should include("a dated record")
      }
    }
  }

  it should "be on only where it was asked for, and never in a pipeline" in {
    Figures.rewriting(Map.empty) shouldBe false
    Figures.rewriting(Map(Figures.Switch -> "")) shouldBe false
    Figures.rewriting(Map(Figures.Switch -> "1")) shouldBe true
    Figures.rewriting(Map(Figures.Switch -> "1", "CI" -> "true")) shouldBe false
  }

  "A suite" should "ask by a path from the root of the repository" in {
    Figures.held("README.md", figures"no document of ours says this ${3} times").get should include("README.md")
  }
}
