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

  def unary_- : BigRational = new BigRational(-numerator, denominator)

  def isZero: Boolean = numerator == 0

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
}
