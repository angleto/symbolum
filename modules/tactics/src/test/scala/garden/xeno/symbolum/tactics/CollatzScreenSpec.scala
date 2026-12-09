package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.*
import garden.xeno.symbolum.Dsl.*

/**
 * The screen a candidate closed form goes through before anyone spends time on it.
 *
 * Three things have to hold and the third is the one a screen usually lacks: it accepts what is
 * true, it refuses what is false with the point, and it says so when it has stopped being exact
 * rather than reporting the rounding as a verdict.
 */
class CollatzScreenSpec extends AnyFlatSpec with Matchers {

  private val n = Var("n")

  "The residue classes" should "cover every parity path, twice each" in {
    // What the screen rests on. Every class mod 2^k appears, with two representatives, so a
    // candidate affine in `n` that agrees on both agrees on the whole class.
    val points = CollatzScreen.residues(3)

    points.size shouldBe 16
    points.map(_ % 8).distinct.sorted shouldBe (0 to 7).map(BigInt(_)).toVector
    points.foreach(point => point should be > BigInt(0))
    points.groupBy(_ % 8).values.foreach(_.size shouldBe 2)
  }

  "The form this repository ships" should "agree with iteration on every class" in {
    // The must-accept half. `CollatzSeries.symbolic(k)` is the cosine sum over all 2^k parity
    // paths, and `CollatzSeriesSpec` checks it against iteration directly; here it goes through the
    // screen, which is the thing being tested rather than the formula.
    (1 to 3).foreach { k =>
      withClue(s"k = $k: ") {
        CollatzScreen.screenByClass(CollatzSeries.symbolic(k), k) shouldBe
          CollatzScreen.Agreed(BigInt(2).pow(k).toInt * 2)
      }
    }
  }

  it should "agree one step at a time as well, through the identity rather than the sum" in {
    CollatzScreen.screenByClass(CollatzSeries.symbolicStep(n), 1) shouldBe CollatzScreen.Agreed(4)
  }

  "A candidate with the wrong slope" should "be caught, which is what two per class is for" in {
    // The error a plausible formula makes: right on one representative of a class and wrong on the
    // next. `T(n)` is `n / 2` on the even classes, and this candidate agrees with it at `n = 2` and
    // nowhere else in that class, so a screen with one point per class would have passed it.
    val candidate = CollatzSeries.symbolicStep(n) + (n - Num(2)) * (Num(1) - cos(n * pi)) * Num(1, 2)

    CollatzScreen.screen(candidate, 1, Vector(BigInt(2))) shouldBe CollatzScreen.Agreed(1)

    CollatzScreen.screenByClass(candidate, 1) match {
      case CollatzScreen.Disagrees(point, expected, got) =>
        point shouldBe BigInt(3)
        expected shouldBe CollatzSeries.iterate(3, 1)
        // `T(3) = 5`, and the added term is `(3 - 2) * 2 / 2 = 1` on the odd class.
        got shouldBe Exact.Number.Rational(BigRational(6))
      case other => fail(s"expected a disagreement on the odd class, got $other")
    }
  }

  "A candidate off by a fraction" should "disagree rather than be rounded onto the truth" in {
    // The defect exact evaluation removed. Until 2026-12-08 the screen rounded the candidate's
    // `Double` value to the nearest integer before comparing, so this candidate agreed with
    // iteration on every class. Observed failing against that screen on 2026-12-08, with the
    // message `expected a disagreement by three tenths, got Agreed(4)`.
    val candidate = CollatzSeries.symbolicStep(n) + Num(3, 10)

    CollatzScreen.screenByClass(candidate, 1) match {
      case CollatzScreen.Disagrees(point, expected, got) =>
        got shouldBe Exact.Number.Rational(BigRational(expected) + BigRational(3, 10))
        point should be > BigInt(0)
      case other => fail(s"expected a disagreement by three tenths, got $other")
    }
  }

  "A candidate that is simply false" should "come back with the point that shows it" in {
    CollatzScreen.screenByClass(n * Num(3) + Num(1), 1) match {
      case CollatzScreen.Disagrees(point, expected, got) =>
        expected shouldBe CollatzSeries.iterate(point, 1)
        got shouldBe Exact.Number.Rational(BigRational(point * 3 + 1))
      case other => fail(s"expected a disagreement, got $other")
    }
  }

  "A value past what a double holds exactly" should "be compared exactly, not refused" in {
    // Past `2^53` a double no longer holds consecutive integers apart, and until 2026-12-08 the
    // screen refused there. The values are exact now, so a representative far past the bound is
    // as good a point as any: agreement for the form this repository ships, and a disagreement by
    // exactly one for a candidate off by one, which a double at this size could not see.
    val huge = BigInt(2).pow(80) + 5

    CollatzScreen.screen(CollatzSeries.symbolic(3), 3, Vector(huge, huge + 1)) shouldBe
      CollatzScreen.Agreed(2)

    CollatzScreen.screen(CollatzSeries.symbolic(3) + Num(1), 3, Vector(huge)) shouldBe
      CollatzScreen.Disagrees(huge, CollatzSeries.iterate(huge, 3),
        Exact.Number.Rational(BigRational(CollatzSeries.iterate(huge, 3) + 1)))
  }

  "The form this repository ships, deeper" should "agree on every class where the projectors are irrational" in {
    // From four steps the projectors take `cos(pi n / 8)` and beyond, irrational one at a time,
    // so this is the cyclotomic arithmetic doing the work rather than Niven's five values.
    (4 to 6).foreach { k =>
      withClue(s"k = $k: ") {
        CollatzScreen.screenByClass(CollatzSeries.symbolic(k), k) shouldBe
          CollatzScreen.Agreed(BigInt(2).pow(k).toInt * 2)
      }
    }
  }

  "A candidate outside the exact fragment" should "be refused with the evaluator's reason" in {
    // `cos(n)` at a whole `n` is transcendental, so no exact value exists to compare; the screen
    // says so rather than comparing a double.
    CollatzScreen.screen(cos(n), 1, Vector(BigInt(3))) match {
      case CollatzScreen.NotExact(point, Exact.Refusal.Transcendental(_)) => point shouldBe BigInt(3)
      case other => fail(s"expected a refusal naming a transcendental value, got $other")
    }
  }

  it should "be told apart from a candidate that cannot be evaluated at all" in {
    // Two absences that are not each other, which is the rule `Refutation.Outcome`'s cases keep.
    CollatzScreen.screen(Num(1) / (n - n), 1, Vector(BigInt(3))) match {
      case CollatzScreen.NotEvaluable(point) => point shouldBe BigInt(3)
      case other => fail(s"expected an inevaluable candidate, got $other")
    }
  }
}
