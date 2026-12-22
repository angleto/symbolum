package garden.xeno.symbolum.temporal

import java.nio.file.{Files, Paths}

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/** `docs/temporal-worker.md` names what the code names: a caller writes these words in its own. */
class ReferenceSpec extends AnyFlatSpec with Matchers {

  private lazy val page: String = Files.readString(Paths.get("docs/temporal-worker.md"))

  /** The first cell of every row of the table under `heading`, without its backticks. */
  private def rows(heading: String): Vector[String] =
    page.linesIterator.dropWhile(_ != heading).drop(1).takeWhile(!_.startsWith("## ")).toVector
      .filter(_.startsWith("| `")).map(_.split('|')(1).trim.stripPrefix("`").stripSuffix("`"))

  "The reference" should "have a section for each activity, and one for nothing else" in {
    page.linesIterator.filter(_.startsWith("## `Symbolum")).map(_.drop(4).stripSuffix("`")).toVector shouldBe
      Vector(Questions.AskClaims, Questions.CheckDocument)
  }

  it should "list every field of a claim's answer and every type of failure, with whether it is retried" in {
    rows(s"## `${Questions.AskClaims}`") shouldBe classOf[ClaimAnswer].getDeclaredFields.toVector.map(_.getName)
    rows("## When the activity fails") shouldBe Fault.values.toVector.map(_.name)
    Fault.values.foreach { fault =>
      page should include regex s"\\| `${fault.name}` \\|[^|]*\\| ${if (fault.retried) "yes" else "no"} \\|"
    }
  }

  it should "name every outcome, and every flag the command's usage names" in {
    val row = page.linesIterator.find(_.startsWith("| `outcome` |")).get
    "`([a-z]+)`".r.findAllMatchIn(row).map(_.group(1)).toSet - "outcome" shouldBe Answers.Outcomes.toSet
    val flags = "--[a-z-]+".r
    flags.findAllIn(Settings.Usage).toSet.diff(flags.findAllIn(page).toSet) shouldBe empty
    page should include("bin/symbolum-worker --target HOST:PORT --namespace NAME --task-queue NAME")
  }

  it should "give the time the worker waits when it is asked to stop" in {
    Worker.Draining.toSeconds shouldBe 20
    page should include("waits up to twenty seconds")
  }
}
