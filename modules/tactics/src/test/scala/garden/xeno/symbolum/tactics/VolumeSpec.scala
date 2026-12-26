package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.{Term, Type}
import garden.xeno.symbolum.scan.Figures.{figures, held}

/**
 * What the sources of candidates hold, and the figures of `docs/evaluation.md` that can be taken
 * again without the prover.
 *
 * The rates and the prover's shares in that table are a photograph of one run. What is checked here
 * is what does not depend on the machine: how many candidates each source has, and the whole of the
 * Collatz row's screen and of its control, which take seconds. The other three sources are run on a
 * few candidates each, chosen so that every outcome the screen has is one of them.
 */
class VolumeSpec extends AnyFlatSpec with Matchers {

  private val Page = "docs/evaluation.md"
  private lazy val volume = Volume(Parallel.threads)
  private lazy val screened = volume.screened(Volume.Source.Collatz)

  private def square(n: Int): Algebraic.Root = Algebraic.Root(2, BigInt(n))

  "The table of sources" should "quote the candidates each source has" in {
    held(Page, figures"| `algebraic` | ${Volume.Radicals.length} |") shouldBe None
    held(Page, figures"| `family` | ${Volume.SummandSample} of ${Volume.Summands.length} |") shouldBe None
    held(Page, figures"| `collatz` | ${Census.Questions.length} |") shouldBe None
    Volume.Radicals.distinct.length shouldBe Volume.Radicals.length
    Volume.Summands.distinct.length shouldBe Volume.Summands.length
  }

  "The Collatz source" should "fit what the table says it fits, and lose all but one of it to the control" in {
    val fitted = screened.tally.survivors.map(_.label).toSet
    val different = Census.Questions.filterNot(Volume.unchanged)
    val about = different.map(_.show).filter(fitted.contains)

    val share = "%.1f".format(100.0 * screened.passed / screened.candidates)
    // 17.1 is the rate of the run the table is a photograph of, spelled because it is what tells this
    // row from the other three.
    held(Page, figures"| 17.1 | ${screened.passed} ($share%) | ${screened.survivors.length} of ${screened.survivors.length} |") shouldBe None
    held(Page, figures"Of the ${fitted.size} counts that fit a closed form, ${fitted.size - about.size} are the same") shouldBe None
    about shouldBe Vector(Census.Question.Landing(3, 0).show)

    // And the one the control leaves says nothing either: the count is nought along the map.
    Census.counts(Census.Question.Landing(3, 0), Census.Collatz).forall(_.isZero) shouldBe true
  }

  "A share" should "say there was nothing to take one of rather than that it is nought" in {
    Volume.share(0, 0) shouldBe "none"
    Volume.share(3, 4) shouldBe "3 of 4, 75.0%"
  }

  "A row" should "count each of its columns from its own standing" in {
    // A different number at every standing and at none, so a column counted from another one is
    // another figure. `Not Immediate` is every claim read but the four, the refused ones among them.
    // Seen failing with `Known` counted there, 33 of 36 for 32, `tools/verify/perturb-volume-row.sh`.
    val standings = Vector(
      Some(Novelty.Standing.Open) -> 1,
      Some(Novelty.Standing.Earned) -> 2,
      Some(Novelty.Standing.Known) -> 3,
      Some(Novelty.Standing.Immediate) -> 4,
      Some(Novelty.Standing.Decided) -> 5,
      Some(Novelty.Standing.False) -> 6,
      Some(Novelty.Standing.Unreadable) -> 7,
      None -> 8
    )
    standings.flatMap(_._1).toSet shouldBe Novelty.Standing.values.toSet

    val survivor = Volume.Survivor("p", Term.variable("p", Type.Bool), () => false)
    val read = standings
      .flatMap { case (standing, count) => Vector.fill(count)(standing) }
      .zipWithIndex
      .map { case (standing, index) => Volume.Read(survivor, standing, proved = index < 10) }
    val screened = Volume.Screened(Volume.Tally(50, Vector.fill(40)(survivor), Vector.empty), 2.0)

    Volume.row(Volume.Source.Family, screened, read) shouldBe
      "| Family | 50 | 25.0 | 40 of 50, 80.0% | 32 of 36, 88.9% | 3 of 36, 8.3% | 10 of 36, 27.8% |"
  }

  "The sums of radicals" should "pass what holds of every choice of the roots and nothing else" in {
    // The second is the case `Volume.Radicals` keeps 8 for: a polynomial the numbers support.
    val made = volume.radicals(Vector(Vector(square(2), square(3)), Vector(square(2), square(8))))

    made.outcomes shouldBe Vector("in the ideal" -> 1, "not in the ideal" -> 1)
    made.survivors.map(_.label) shouldBe Vector("2^(1/2) + 3^(1/2)")
    made.survivors.map(_.certified()) shouldBe Vector(true)
  }

  "The finite sums" should "keep a fitted one apart from one with no fit and from a text that is not a term" in {
    val made = volume.sums(Vector("\\i:num. real_of_num i", "\\i:num. Power 2 i", "\\i:num."))

    made.outcomes shouldBe Vector("NotPolynomial" -> 1, "fitted" -> 1, "not a term" -> 1)
    made.survivors.map(_.label) shouldBe Vector("\\i:num. real_of_num i")
    made.survivors.map(_.certified()) shouldBe Vector(true)
  }

  "The mutations" should "lose the refuted ones and count every one made" in {
    val made = volume.mutations(FewLemmas.library)

    made.candidates should be > 0
    made.outcomes.map(_._2).sum shouldBe made.candidates
    val refuted = made.outcomes.toMap.getOrElse("Found", 0)
    refuted should be > 0
    made.passed should be > 0
    made.passed shouldBe made.candidates - refuted
  }

  "A run" should "print the row it was asked for, and what each claim read came to" in {
    val lines = Volume.report(volume, Volume.Source.Family, volume.sums(Vector("\\i:num. real_of_num i")), 5)

    lines(1) should endWith("s: fitted 1")
    lines(2) shouldBe "1 different claims among the 1 that passed"
    lines(3) should startWith("read 1: ")
    lines(4) should (startWith("| Family | 1 | ") and endWith(" | 1 of 1, 100.0% |"))
  }

  it should "print the control beside the Collatz row, and only there" in {
    val lines = Volume.report(volume, Volume.Source.Collatz, screened, 1)

    lines(3) should include(s"the fitted ones that do not: ${Census.Question.Landing(3, 0).show}")
    lines(5) should startWith(s"| Collatz | ${screened.candidates} | ")
  }

  "A request" should "be a source in any case and a number, forty where none is given" in {
    Volume.request(Vector("collatz", "7")) shouldBe Some((Volume.Source.Collatz, 7))
    Volume.request(Vector("Family")) shouldBe Some((Volume.Source.Family, 40))
    Volume.request(Vector("family", "many")) shouldBe None
    Volume.request(Vector("lemmas")) shouldBe None
    Volume.request(Vector.empty) shouldBe None
  }
}
