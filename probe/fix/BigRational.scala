package garden.xeno.symbolum

/**
 * A rational number held as a pair of arbitrary-size integers, always in lowest terms.
 *
 * The exact counterpart of [[Rational]], and not a replacement for it. [[Num]] stores its literal
 * as a pair of doubles because it must also carry the irrational results of `sin` and `exp`, which
 * no integer pair can hold, and that is still the right choice for the algebra side. What this is
 * for is [[Exact]]: an evaluation that is either exact or refuses, where a double pair silently
 * leaves the exact regime past `2^53`.
 *
 * The denominator is positive and shares no factor with the numerator, so equality is structural.
 */
final class BigRational private (val numerator: BigInt, val denominator: BigInt)
    extends Ordered[BigRational] {

  def +(that: BigRational): BigRational =
    BigRational(numerator * that.denominator + that.numerator * denominator, denominator * that.denominator)

  def -(that: BigRational): BigRational =
    BigRational(numerator * that.denominator - that.numerator * denominator, denominator * that.denominator)

  def *(that: BigRational): BigRational =
    BigRational(numerator * that.numerator, denominator * that.denominator)

  /** The quotient, or nothing when `that` is zero. */
  def over(that: BigRational): Option[BigRational] =
    if (that.isZero) None else Some(BigRational(numerator * that.denominator, denominator * that.numerator))

  /** One over this, or nothing when this is zero. Swapping the two keeps them in lowest terms. */
  private[symbolum] def reciprocal: Option[BigRational] =
    if (isZero) None else Some(new BigRational(if (numerator.signum < 0) -denominator else denominator, numerator.abs))

  def unary_- : BigRational = new BigRational(-numerator, denominator)

  def isZero: Boolean = numerator.signum == 0

  def isWhole: Boolean = denominator == 1

  /** The larger of the two sizes in bits, which is what the cost of the next operation grows with. */
  def bits: Long = math.max(numerator.bitLength, denominator.bitLength).toLong

  def compare(that: BigRational): Int = (numerator * that.denominator).compare(that.numerator * denominator)

  override def equals(other: Any): Boolean = other match {
    case that: BigRational => numerator == that.numerator && denominator == that.denominator
    case _ => false
  }

  override def hashCode(): Int = 31 * numerator.hashCode + denominator.hashCode

  override def toString: String = if (isWhole) numerator.toString else s"$numerator/$denominator"
}

object BigRational {

  import Allowance.{commonDivisor, exact, Counted, Done}

  val Zero: BigRational = new BigRational(0, 1)
  val One: BigRational = new BigRational(1, 1)

  def apply(n: BigInt): BigRational = new BigRational(n, 1)

  /** `numerator / denominator` in lowest terms; the denominator must not be zero. */
  def apply(numerator: BigInt, denominator: BigInt): BigRational = {
    require(denominator != 0, "a rational number needs a non-zero denominator")
    val divisor = numerator.gcd(denominator)
    val sign = if (denominator < 0) -1 else 1
    new BigRational(sign * numerator / divisor, sign * denominator / divisor)
  }

  // The counted operations. Each looks for a common divisor only where there can be one: the parts of a
  // number in lowest terms have none, so a square takes no divisor at all, and a sum or a product looks
  // among the parts of its operands, which are half as long as the parts of its result.

  /** `numerator / denominator` in lowest terms, the denominator positive. */
  private[symbolum] def lowest(numerator: BigInt, denominator: BigInt, work: Allowance): Counted[BigRational] =
    if (numerator.signum == 0) Right(Done(Zero, work))
    else if (denominator == 1) Right(Done(BigRational(numerator), work))
    else
      for {
        common <- commonDivisor(numerator, denominator, work)
        top <- exact(numerator, common.value, common.left)
        bottom <- exact(denominator, common.value, top.left)
      } yield bottom.map(new BigRational(top.value, _))

  /** `p + q`: over the common divisor of the denominators, which is all the result can have in common. */
  private[symbolum] def sum(p: BigRational, q: BigRational, work: Allowance): Counted[BigRational] =
    if (p.isZero) Right(Done(q, work))
    else if (q.isZero) Right(Done(p, work))
    else
      for {
        common <- commonDivisor(p.denominator, q.denominator, work)
        b <- exact(p.denominator, common.value, common.left)
        d <- exact(q.denominator, common.value, b.left)
        numerator <- d.left.buy(steps(p.numerator, d.value) + steps(q.numerator, b.value))(
          p.numerator * d.value + q.numerator * b.value
        )
        again <- commonDivisor(numerator.value, common.value, numerator.left)
        top <- exact(numerator.value, again.value, again.left)
        rest <- exact(q.denominator, again.value, top.left)
        sum <- rest.left.buy(steps(b.value, rest.value))(new BigRational(top.value, b.value * rest.value))
      } yield sum

  /** `p * q`: a numerator and a denominator of the same number have nothing in common. */
  private[symbolum] def product(p: BigRational, q: BigRational, work: Allowance): Counted[BigRational] = {
    def parts(a: BigInt, b: BigInt, c: BigInt, d: BigInt, left: Allowance): Counted[BigRational] =
      left.buy(steps(a, c) + steps(b, d))(new BigRational(a * c, b * d))
    if (p.isZero || q.isZero) Right(Done(Zero, work))
    else if (p eq q) parts(p.numerator, p.denominator, p.numerator, p.denominator, work)
    else
      for {
        g <- commonDivisor(p.numerator, q.denominator, work)
        h <- commonDivisor(q.numerator, p.denominator, g.left)
        a <- exact(p.numerator, g.value, h.left)
        b <- exact(p.denominator, h.value, a.left)
        c <- exact(q.numerator, h.value, b.left)
        d <- exact(q.denominator, g.value, c.left)
        product <- parts(a.value, b.value, c.value, d.value, d.left)
      } yield product
  }

  private def steps(a: BigInt, b: BigInt): Long = Allowance.product(Allowance.words(a), Allowance.words(b))
}
