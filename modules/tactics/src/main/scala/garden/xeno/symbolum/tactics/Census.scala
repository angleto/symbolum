package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.theories.Rational

/**
 * Counts of residue classes along the Collatz map, as sequences to fit a closed form to, and the
 * same counts along other maps of the same shape as the control.
 *
 * The iterates of `n -> (a n + b) / 2^v` depend on `n` through the parities its shortcut form
 * `n -> (a n + b) / 2` or `n / 2` meets, and the first `k` parities are fixed by `n mod 2^k`. So a
 * question about the first `k` steps is a set of residue classes modulo `2^k`, and its size as `k`
 * grows is a sequence of naturals. The count the collatz repository quotes most, the classes whose
 * valuations are all one or two, is `Fib(k + 1)` and is [[Question.Avoiding]] here.
 *
 * == The control, and what it is for ==
 *
 * **A count that is the same along another map says nothing about this one.** For every odd `a` and
 * `b` each of the `2^k` parity words is met by exactly one class (`TERRAS`, and the triangular maps
 * it is an instance of), so any count of classes by their parities alone is a count of words: true,
 * and as true of `5 n + 1`, where orbits are believed to diverge. Such a sequence can have a closed
 * form and the form can be proved, and it is still not a fact about Collatz. `Volume` runs every
 * question along the [[Controls]] and reports how many of the fits survive that.
 *
 * Nothing here is trusted and nothing here is a theorem about the map: the counts are taken by
 * running it on every class, and that a sequence of counts **is** its fitted form past the last one
 * taken is what no proof here says.
 */
object Census {

  /** The map `n -> (a n + b) / 2` on the odd and `n / 2` on the even, for `a` and `b` odd. */
  final case class Shortcut(a: Int, b: Int) {
    require(a % 2 != 0 && b % 2 != 0, s"$a n + $b does not halve on the odd numbers")

    def show: String = s"$a n + $b"

    def apply(n: BigInt): BigInt = if (n.testBit(0)) (n * a + b) / 2 else n / 2

    /** The parities of the first `k` steps from `n`, `true` at an odd one. */
    def parities(n: BigInt, k: Int): Vector[Boolean] =
      Iterator.iterate(n)(apply).take(k).map(_.testBit(0)).toVector
  }

  /** The Collatz map. */
  val Collatz: Shortcut = Shortcut(3, 1)

  /** The perturbed maps: another multiplier, another shift, and both. */
  val Controls: Vector[Shortcut] = Vector(Shortcut(5, 1), Shortcut(3, 5), Shortcut(7, 3))

  /**
   * A property of a class modulo `2^k`, from the class and its first `k` parities.
   *
   * The first group reads the parities alone. The second compares them with the size of the
   * multiplier, and the third reads the value reached, which are the two ways a question here can
   * be about one map rather than about words.
   */
  enum Question {

    /** Exactly `s` odd steps, and at most `s`. */
    case Odd(s: Int)
    case AtMostOdd(s: Int)

    /** Exactly `s` even steps. */
    case Even(s: Int)

    /** The parity changes exactly `s` times. */
    case Changes(s: Int)

    /** Exactly `s` odd steps, no two of them in a row. */
    case Apart(s: Int)

    /** No `r` odd steps in a row, and no `r` even ones. */
    case NoOddRun(r: Int)
    case NoEvenRun(r: Int)

    /** The first step is odd and no two even steps are consecutive: every valuation is one or two. */
    case Avoiding

    /** The same, with exactly `s` even steps: `s` valuations of two. */
    case AvoidingWith(s: Int)

    /** The multipliers of the odd steps outweigh the halvings after `k` steps, or after every step. */
    case Expanding
    case NeverContracted

    /** The value reached after `k` steps is below the start, is `value`, or is `residue` modulo `modulus`. */
    case Below
    case Reaching(value: Int)
    case Landing(modulus: Int, residue: Int)

    def show: String = toString

    /**
     * The smallest `k` the question is asked at, where the count begins to follow its pattern: a
     * question about `s` steps has nothing to count before there are `s` of them.
     */
    def from: Int = this match {
      case Changes(_) | Avoiding => 1
      case Apart(s) => s
      case AvoidingWith(s) => s + 1
      case _ => 0
    }

    def holds(map: Shortcut, n: BigInt, k: Int): Boolean = {
      lazy val parities = map.parities(n, k)
      lazy val odd = parities.count(identity)
      def run(of: Boolean, length: Int): Boolean =
        parities.sliding(length).exists(window => window.length == length && window.forall(_ == of))
      def reached: BigInt = Iterator.iterate(n)(map.apply).drop(k).next()
      def outweighs(odds: Int, steps: Int): Boolean = BigInt(map.a).pow(odds) > BigInt(2).pow(steps)
      this match {
        case Odd(s) => odd == s
        case AtMostOdd(s) => odd <= s
        case Even(s) => k - odd == s
        case Changes(s) => parities.zip(parities.drop(1)).count(_ != _) == s
        case Apart(s) => odd == s && !run(of = true, 2)
        case NoOddRun(r) => !run(of = true, r)
        case NoEvenRun(r) => !run(of = false, r)
        case Avoiding => parities.headOption.contains(true) && !run(of = false, 2)
        case AvoidingWith(s) => k - odd == s && parities.headOption.contains(true) && !run(of = false, 2)
        case Expanding => outweighs(odd, k)
        case NeverContracted =>
          parities.scanLeft(0)((so, bit) => if (bit) so + 1 else so).zipWithIndex.drop(1).forall(outweighs(_, _))
        case Below => reached < n
        case Reaching(value) => reached == value
        case Landing(modulus, residue) => reached.mod(modulus) == residue
      }
    }
  }

  /** The largest parameter a family of questions is asked at, before [[Questions]], which reads it. */
  val Parameters: Int = 3

  /** Every question, each family at the parameters whose counts this can take. */
  val Questions: Vector[Question] = {
    import Question.*
    val small = (0 to Parameters).toVector
    small.map(Odd(_)) ++ small.map(AtMostOdd(_)) ++ small.map(Even(_)) ++ small.map(Changes(_)) ++
      small.map(Apart(_)) ++ small.map(AvoidingWith(_)) ++
      Vector(2, 3, 4).flatMap(r => Vector(NoOddRun(r), NoEvenRun(r))) ++
      Vector(Avoiding, Expanding, NeverContracted, Below) ++
      Vector(0, 1, 2).map(Reaching(_)) ++
      Vector(3, 5).flatMap(modulus => (0 until modulus).map(Landing(modulus, _)))
  }

  /**
   * How many classes modulo `2^k` answer the question along the map, for [[Terms]] values of `k`
   * from the question's own first.
   *
   * Counted on the representatives `1` to `2^k`, every class once, so that no start is nought.
   */
  def counts(question: Question, map: Shortcut): Vector[Rational] =
    Vector.tabulate(Terms) { at =>
      val k = question.from + at
      Rational.of(BigInt((1 to (1 << k)).count(n => question.holds(map, BigInt(n), k))))
    }

  /**
   * How many counts are taken: one more than [[Family.Points]] gives the fit, since what is fitted
   * is the difference of consecutive ones.
   */
  val Terms: Int = Family.Points + 1
}
