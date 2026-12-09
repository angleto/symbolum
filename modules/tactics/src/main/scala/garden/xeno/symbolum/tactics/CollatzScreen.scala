package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.{BigRational, CollatzSeries, Exact, Expr}

/**
 * A candidate closed form for the Collatz iterate, screened against exact integer iteration.
 *
 * `docs/evaluation.md` has this as what is left of the falsification harness: `CollatzSeriesSpec`
 * checks the forms this repository ships, and what was missing is the screen a **new** candidate
 * goes through before anyone spends time on it. The arm this uses is the refutation arm, which is
 * the half of the discovery loop that reaches past the fragment `Translate` reads: the cosines of
 * the parity projectors are evaluated exactly here and translated by no tactic. A point where a
 * candidate disagrees with iteration is a fact, and no theorem is produced or claimed.
 *
 * == Why the points are residue classes and not a range ==
 *
 * The `k`-th iterate depends on `n` only through the parity of the first `k` steps, and those are
 * fixed by `n mod 2^k`. So a range of the first few hundred integers tests the low classes many
 * times over and the rest not at all, while one representative of each class mod `2^k` tests every
 * parity path exactly once.
 *
 * **Two representatives per class, not one**, and that is the whole reason to say the number out
 * loud. Inside a class the true iterate is `(3^s n + c) / 2^k`, which is affine in `n`, and every
 * closed form anyone proposes here has that shape; a candidate that is also affine and agrees with
 * the truth at two points of a class agrees on the whole class. One point per class would be
 * satisfied by a candidate with the wrong slope, which is exactly the error a plausible-looking
 * formula makes.
 *
 * == Exact, or a refusal that names why not ==
 *
 * The candidate is evaluated by `Exact` at the integer point, so the comparison with iteration is
 * an equality of numbers and never a rounding. That covers the closed forms this repository writes,
 * whose parity projectors are cosines at rational multiples of pi: their value at an integer is an
 * element of a cyclotomic field, irrational term by term and whole in sum. A candidate outside that
 * fragment, a cosine of a plain number or a literal held inexactly, is [[CollatzScreen.NotExact]]
 * with the evaluator's reason, rather than a verdict the arithmetic cannot support.
 *
 * Until 2026-12-08 the value was a double, rounded to the nearest integer and compared. Two things
 * followed from that and both are gone: past `2^53` the screen had to refuse outright, and below it
 * a candidate off by a fraction was rounded onto the truth, so `T(n) + 3/10` agreed with iteration
 * on every class. `CollatzScreenSpec` holds the second, observed failing against the rounding
 * screen before it changed.
 */
object CollatzScreen {

  /** What the screen found. */
  sealed trait Verdict

  /**
   * A point where the candidate and iteration differ, which is a fact about the candidate.
   *
   * `got` is the candidate's exact value, a rational or an irrational number, either of which can
   * differ from the integer iteration gives; it is never rounded.
   */
  final case class Disagrees(n: BigInt, expected: BigInt, got: Exact.Number) extends Verdict

  /** Agreement at every point tried, with how many, since four points and four hundred differ. */
  final case class Agreed(points: Int) extends Verdict

  /** The refusal: the exact evaluator could not give the candidate's value, and says why. */
  final case class NotExact(n: BigInt, why: Exact.Refusal) extends Verdict

  /**
   * The candidate has no value at a point, a division by zero or a variable other than the one
   * substituted, which is not a disagreement.
   */
  final case class NotEvaluable(n: BigInt) extends Verdict

  /**
   * Representatives of every residue class mod `2^k`, `perClass` of them, all positive.
   *
   * The `j`-th representative of class `c` is `c + j * 2^k`, offset so that nothing is zero: the
   * iteration is defined for positive `n` only, and class zero would otherwise start there.
   */
  def residues(k: Int, perClass: Int = 2): Vector[BigInt] = {
    require(k >= 0, "k must be non-negative")
    require(perClass >= 1, "a class needs at least one representative")

    val modulus = BigInt(2).pow(k)
    for {
      residue <- (BigInt(0) until modulus).toVector
      copy <- (0 until perClass).toVector
    } yield residue + (copy + 1) * modulus
  }

  /**
   * Screen a candidate for `T^k`, written in `variable`, against exact iteration.
   *
   * The first disagreement stops it, because one is enough to settle the candidate and the point is
   * what a reader checks by hand.
   */
  def screen(
    candidate: Expr,
    k: Int,
    points: Vector[BigInt],
    variable: String = "n"
  ): Verdict = {
    val verdicts = points.iterator.map { n =>
      val expected = CollatzSeries.iterate(n, k)
      Exact.value(candidate, Map(variable -> BigRational(n))) match {
        case Left(Exact.Refusal.DivisionByZero(_) | Exact.Refusal.Unbound(_)) => NotEvaluable(n)
        case Left(why) => NotExact(n, why)
        case Right(Exact.Number.Rational(value)) if value == BigRational(expected) => Agreed(points.size)
        case Right(got) => Disagrees(n, expected, got)
      }
    }

    verdicts
      .find {
        case _: Agreed => false
        case _ => true
      }
      .getOrElse(Agreed(points.size))
  }

  /** The same, over two representatives of every residue class mod `2^k`. */
  def screenByClass(candidate: Expr, k: Int, variable: String = "n"): Verdict =
    screen(candidate, k, residues(k), variable)
}
