package garden.xeno.symbolum.tactics

import java.nio.file.{Files, Paths}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * What the sources of candidates hold, and the figures of `docs/evaluation.md` that can be taken
 * again without the prover.
 *
 * The rates and the prover's shares in that table are a photograph of one run. What is checked here
 * is what does not depend on the machine: how many candidates each source has, and the whole of the
 * Collatz row's screen and of its control, which take seconds.
 */
class VolumeSpec extends AnyFlatSpec with Matchers {

  private lazy val document = Files.readString(Paths.get("docs/evaluation.md")).replaceAll("\\s+", " ")
  private lazy val screened = Volume(Parallel.threads).screened(Volume.Source.Collatz)

  "The table of sources" should "quote the candidates each source has" in {
    document should include(s"| `algebraic` | ${Volume.Radicals.length} |")
    document should include(s"| `family` | ${Volume.SummandSample} of ${Volume.Summands.length} |")
    document should include(s"| `collatz` | ${Census.Questions.length} |")
    Volume.Radicals.distinct.length shouldBe Volume.Radicals.length
    Volume.Summands.distinct.length shouldBe Volume.Summands.length
  }

  "The Collatz source" should "fit what the table says it fits, and lose all but one of it to the control" in {
    val fitted = screened.tally.survivors.map(_.label).toSet
    val different = Census.Questions.filterNot(Volume.unchanged)
    val about = different.map(_.show).filter(fitted.contains)

    document should include(s"| ${screened.passed} (${"%.1f".format(100.0 * screened.passed / screened.candidates)}%) | " +
      s"${screened.survivors.length} of ${screened.survivors.length} |")
    document should include(s"Of the ${fitted.size} counts that fit a closed form, ${fitted.size - about.size} are the same")
    about shouldBe Vector(Census.Question.Landing(3, 0).show)

    // And the one the control leaves says nothing either: the count is nought along the map.
    Census.counts(Census.Question.Landing(3, 0), Census.Collatz).forall(_.isZero) shouldBe true
  }

  "A share" should "say there was nothing to take one of rather than that it is nought" in {
    Volume.share(0, 0) shouldBe "none"
    Volume.share(3, 4) shouldBe "3 of 4, 75.0%"
  }
}
