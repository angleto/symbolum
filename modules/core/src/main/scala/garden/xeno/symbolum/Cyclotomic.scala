package garden.xeno.symbolum

import java.util.concurrent.ConcurrentHashMap

/**
 * An element of the cyclotomic field `Q(z)`, `z = exp(2 pi i / order)`, held exactly.
 *
 * This is what makes a cosine at a rational multiple of pi an exact value rather than a double.
 * `cos(pi a / b)` is `(w^a + w^-a) / 2` with `w = exp(i pi / b)`, a root of unity of order `2b`,
 * and every expression built from such cosines with `+`, `-`, `*` and `/` lives in one such field.
 * The parity projectors of the Collatz closed forms are exactly that: `CollatzSeries.symbolic`
 * evaluated at an integer takes `cos(pi n / 2^j)`, irrational one at a time for `j >= 2`, and the
 * sum comes back a whole number. A rational evaluator would refuse it; a double would round it.
 *
 * == Representation ==
 *
 * The coefficients in the basis `1, z, ..., z^(d-1)`, `d` the degree of the cyclotomic polynomial
 * `Phi(order)`, which is the minimal polynomial of `z` over the rationals. The representation is
 * therefore unique: an element is zero exactly when every coefficient is, and rational exactly when
 * every coefficient but the constant one is zero. That uniqueness is the whole reason to reduce
 * after every product rather than once at the end, and it is what lets [[rational]] answer
 * "irrational" as a fact rather than as "could not tell".
 *
 * Two elements of different orders meet in the field of the least common multiple, which contains
 * both: `z(n)` is `z(m)^(m / n)` there.
 *
 * Nothing here is trusted. A defect costs a wrong screening verdict, never a theorem.
 */
final class Cyclotomic private (val order: Int, val coefficients: Vector[BigRational]) {

  def +(that: Cyclotomic): Cyclotomic = combine(that)((a, b) => a.coefficients.lazyZip(b.coefficients).map(_ + _))

  def -(that: Cyclotomic): Cyclotomic = combine(that)((a, b) => a.coefficients.lazyZip(b.coefficients).map(_ - _))

  def *(that: Cyclotomic): Cyclotomic = {
    val common = Cyclotomic.lcm(order, that.order)
    val a = lift(common).coefficients
    val b = that.lift(common).coefficients
    val product = Array.fill(math.max(0, a.length + b.length - 1))(BigRational.Zero)
    for {
      i <- a.indices if !a(i).isZero
      j <- b.indices if !b(j).isZero
    } product(i + j) = product(i + j) + a(i) * b(j)
    Cyclotomic.reduced(common, product.toVector)
  }

  def unary_- : Cyclotomic = new Cyclotomic(order, coefficients.map(c => -c))

  def isZero: Boolean = coefficients.forall(_.isZero)

  /** The value as a rational number, or nothing when it is irrational, which is then a fact. */
  def rational: Option[BigRational] =
    if (coefficients.drop(1).forall(_.isZero)) Some(coefficients.headOption.getOrElse(BigRational.Zero))
    else None

  /**
   * The multiplicative inverse, or nothing for zero.
   *
   * The extended Euclidean algorithm on this element's polynomial and `Phi(order)`: the cyclotomic
   * polynomial is irreducible over the rationals, so their greatest common divisor is a non-zero
   * constant for every non-zero element, and the cofactor of the element is its inverse. What it
   * costs is estimated by [[Cyclotomic.inverseCost]] and not here: this does the work it is asked.
   */
  def inverse: Option[Cyclotomic] =
    if (isZero) None
    else {
      val (cofactor, constant) = Cyclotomic.euclid(Cyclotomic.trim(numerators), Cyclotomic.phi(order))
      // `cofactor * numerators = constant`, and the element is `numerators / denominator`.
      Some(Cyclotomic.reduced(order, cofactor.map(c => BigRational(c * denominator, constant))))
    }

  /** The least common denominator of the coefficients. */
  lazy val denominator: BigInt =
    coefficients.foldLeft(BigInt(1))((l, c) => l / l.gcd(c.denominator) * c.denominator)

  /** The coefficients over [[denominator]]. */
  private def numerators: Vector[BigInt] = coefficients.map(c => c.numerator * (denominator / c.denominator))

  /**
   * The sum of the absolute values of the coefficients' numerators over [[denominator]].
   *
   * This and not the largest coefficient is what the estimates are made from, because it is what an
   * operation multiplies: before reduction the weight of a product is at most the product of the
   * weights, and every conjugate of the numerator is at most the weight in absolute value, so its
   * norm is at most the weight to the power of the degree.
   */
  lazy val weight: BigInt = numerators.foldLeft(BigInt(0))((sum, n) => sum + n.abs)

  /** The larger size in bits of [[denominator]] and [[weight]], a bound on every coefficient's. */
  def bits: Long = math.max(denominator.bitLength, weight.bitLength).toLong

  /** The same element written in a field of an order this one divides. */
  def lift(target: Int): Cyclotomic =
    if (target == order) this
    else {
      require(target % order == 0, s"order $order does not divide $target")
      val step = target / order
      val spread = Array.fill(math.max(1, (coefficients.length - 1) * step + 1))(BigRational.Zero)
      coefficients.indices.foreach(i => spread(i * step) = coefficients(i))
      Cyclotomic.reduced(target, spread.toVector)
    }

  private def combine(that: Cyclotomic)(op: (Cyclotomic, Cyclotomic) => Vector[BigRational]): Cyclotomic = {
    val common = Cyclotomic.lcm(order, that.order)
    new Cyclotomic(common, op(lift(common), that.lift(common)))
  }

  override def equals(other: Any): Boolean = other match {
    case that: Cyclotomic => (this - that).isZero
    case _ => false
  }

  // Equal values of different orders must hash alike, and only a rational value has a form that
  // does not depend on the order it is written in.
  override def hashCode(): Int = rational.map(_.hashCode).getOrElse(0)

  override def toString: String =
    rational.map(_.toString).getOrElse {
      coefficients.zipWithIndex
        .collect { case (c, i) if !c.isZero => if (i == 0) c.toString else s"($c)z^$i" }
        .mkString(" + ") + s"  [z = exp(2 pi i / $order)]"
    }
}

object Cyclotomic {

  /** A rational number, as an element of the field of order one, which is the rationals. */
  def apply(q: BigRational): Cyclotomic = new Cyclotomic(1, Vector(q))

  /** `z^power`, `z` a primitive root of unity of the given order. */
  def unity(order: Int, power: Int): Cyclotomic = {
    require(order >= 1, "a root of unity has a positive order")
    val exponent = Math.floorMod(power, order)
    val coefficients = Vector.fill(exponent + 1)(BigRational.Zero).updated(exponent, BigRational.One)
    reduced(order, coefficients)
  }

  /**
   * The degree of `Phi(order)`, which is Euler's totient and the length of every element of that
   * order: the number a product's cost is quadratic in.
   */
  def degree(order: Int): Int = phi(order).length - 1

  /**
   * What an operation is estimated to cost, before it is done.
   *
   * @param bits
   *   an upper bound on the size of the result, [[Cyclotomic.bits]] of it
   * @param products
   *   how many products of two integers of that size the operation costs as much as
   */
  final case class Cost(bits: Long, products: Long) {

    /** The estimate in steps on one machine word: a product of two integers of `w` words takes `w * w`. */
    def work: BigInt = {
      val words = BigInt(bits / 32 + 1)
      BigInt(products) * words * words
    }
  }

  /**
   * What an operation on two fractions costs, in products of their integers: the greatest common
   * divisor that puts the result back in lowest terms goes over every word once for every bit or two
   * it takes off, which is some tens of times what the product took.
   */
  private val Fraction = 64L

  /** The cost of `a + b` and of `a - b`: one pass over the coefficients, over a common denominator. */
  def sumCost(a: Cyclotomic, b: Cyclotomic): Cost = {
    val order = lcm(a.order, b.order)
    Cost(sumBits(a.bits, a.denominator, b.bits, b.denominator) + growth(order), Fraction * degree(order))
  }

  /**
   * The size of `p / c + q / d`, from the sizes of the two fractions and their denominators: the
   * denominators multiply, and each numerator is multiplied by the other's.
   */
  private[symbolum] def sumBits(p: Long, c: BigInt, q: Long, d: BigInt): Long =
    if (c == d) math.max(p, q) + 1 else math.max(p + d.bitLength, q + c.bitLength) + 1

  /**
   * The cost of `a * b`. The sizes add, and so do the bits a reduction can put on top; the products
   * are one for each pair of coefficients that are not zero, and those of the reduction, which are
   * none when the highest exponent stays below the degree.
   */
  def productCost(a: Cyclotomic, b: Cyclotomic): Cost = {
    val order = lcm(a.order, b.order)
    val d = degree(order)
    // A lift that stays below the degree moves the coefficients and reduces nothing, which is every
    // lift of a rational and every lift between powers of two; any other can fill the whole basis.
    def lifted(c: Cyclotomic): (Int, Int) = {
      val top = c.coefficients.lastIndexWhere(!_.isZero) * (order / c.order)
      if (top < d) (top, c.coefficients.count(!_.isZero)) else (d - 1, d)
    }
    val ((topA, termsA), (topB, termsB)) = (lifted(a), lifted(b))
    val reduction = if (topA + topB < d) 0L else d.toLong * phi(order).count(_ != 0)
    Cost(a.bits + b.bits + growth(order), Fraction * (termsA.toLong * termsB + reduction))
  }

  /**
   * The cost of `a.inverse`, which is not that of a product.
   *
   * The inverse of `A / D` is `D` times the product of the other conjugates of `A`, over the norm of
   * `A`. The norm is a product of `d` numbers of absolute value at most `A`'s weight, `d` the degree,
   * and the product of the conjugates has at most that weight before it is reduced, so the inverse
   * can have `d` times the bits the element has. That factor is what an estimate made from the
   * operands' sizes alone does not see.
   *
   * There are up to `d` divisions, each of two passes over a remainder and a cofactor that have `d`
   * coefficients or so between them, with two products of integers for a coefficient, and as much
   * again to take the common factor out: eight for each of the `d * d`.
   */
  def inverseCost(a: Cyclotomic): Cost = {
    val d = degree(a.order).toLong
    Cost(a.denominator.bitLength + d * a.weight.bitLength + growth(a.order), 8 * d * d)
  }

  /**
   * The bits a reduction by `Phi(order)` can add to a weight. A power of the root of unity written in
   * the basis has a weight of at most the order: computed for every power at every order up to
   * `Exact.MaxOrder`, on 2026-12-25, and not proved past it.
   */
  private def growth(order: Int): Long = BigInt(order).bitLength.toLong

  private def reduced(order: Int, polynomial: Vector[BigRational]): Cyclotomic = {
    val modulus = phi(order)
    val d = modulus.length - 1
    val work = polynomial.toArray.padTo(math.max(polynomial.length, d), BigRational.Zero)
    // `Phi` is monic, so long division needs no inverse: subtract `c x^(i-d) Phi` from the top down.
    for (i <- (work.length - 1) to d by -1) {
      val c = work(i)
      if (!c.isZero)
        (0 to d).foreach { k =>
          if (modulus(k) != 0) work(i - d + k) = work(i - d + k) - c * BigRational(modulus(k))
        }
    }
    new Cyclotomic(order, work.take(d).toVector)
  }

  /** `Phi(n)`, integer coefficients from the constant term up, cached. */
  private[symbolum] def phi(n: Int): Vector[BigInt] = {
    Option(phis.get(n)).getOrElse {
      // `x^n - 1` is the product of `Phi(d)` over the divisors `d` of `n`, so dividing out every
      // proper divisor's leaves `Phi(n)`. Each division is exact and by a monic polynomial.
      val whole: Vector[BigInt] = (BigInt(-1) +: Vector.fill(n - 1)(BigInt(0))) :+ BigInt(1)
      val p = (1 until n).filter(n % _ == 0).foldLeft(whole)((rest, d) => exactQuotient(rest, phi(d)))
      phis.putIfAbsent(n, p)
      p
    }
  }

  private val phis = new ConcurrentHashMap[Int, Vector[BigInt]]()

  private def exactQuotient(dividend: Vector[BigInt], divisor: Vector[BigInt]): Vector[BigInt] = {
    val work = dividend.toArray
    val d = divisor.length - 1
    val quotient = Array.fill(dividend.length - d)(BigInt(0))
    for (i <- (dividend.length - 1) to d by -1) {
      val c = work(i)
      quotient(i - d) = c
      if (c != 0) (0 to d).foreach(k => work(i - d + k) -= c * divisor(k))
    }
    require(work.take(d).forall(_ == 0), "the division was supposed to be exact")
    quotient.toVector
  }

  private[symbolum] def lcm(a: Int, b: Int): Int = {
    val g = BigInt(a).gcd(BigInt(b)).toInt
    Math.multiplyExact(a / g, b)
  }

  private def trim(p: Vector[BigInt]): Vector[BigInt] = p.take(p.lastIndexWhere(_ != 0) + 1)

  /**
   * `(s, g)` with `g` a constant and `s * a = g` modulo `m`, for an `a` that is not zero and an
   * irreducible `m` of higher degree.
   *
   * == Integers, with the common factor taken out at every step ==
   *
   * Over the rationals the textbook algorithm is the same dozen lines, and it is what stood here until
   * 2026-12-25. Its remainders are right and their coefficients are not small: each remainder is a
   * constant times one that nobody would call large, the constant of two steps ago multiplies into
   * the next, and with a hundred steps the constants are all the work there is. Measured that day on
   * a divisor of twelve bits at order 176, they reached 29 314 bits where the remainders themselves
   * need 1 004 and the inverse has 266: the old sequence was stopped unfinished after 58 seconds of
   * CPU, and this one takes 72 milliseconds.
   *
   * Here a division multiplies through by the leading coefficient instead of dividing by it, and what
   * a remainder and its cofactor then have in common is divided out of both, which leaves
   * `s * a = r` modulo `m` true. The subresultants bound what is left, and they have the size of the
   * inverse at its largest, which is what [[inverseCost]] estimates. Dividing by the factor their
   * theory gives, without looking for a common one, was measured beside this on ten such divisors:
   * between 0.6 and 2.3 times the time, with coefficients of 990 bits where these have 105. Rational
   * remainders made monic are as small as these and ten to fifty times slower, for the greatest
   * common divisor every one of their operations takes.
   */
  private def euclid(a: Vector[BigInt], m: Vector[BigInt]): (Vector[BigInt], BigInt) = {

    /** `l * p - k * x^shift * q`. */
    def combined(l: BigInt, p: Vector[BigInt], k: BigInt, shift: Int, q: Vector[BigInt]): Vector[BigInt] =
      trim(Vector.tabulate(math.max(p.length, q.length + shift)) { i =>
        val kept = if (i < p.length) l * p(i) else BigInt(0)
        if (i >= shift && i - shift < q.length) kept - k * q(i - shift) else kept
      })

    /** The remainder of `r` by `by` up to a constant factor, and `s` taken through the same steps. */
    @annotation.tailrec
    def divided(
      r: Vector[BigInt],
      s: Vector[BigInt],
      by: Vector[BigInt],
      cofactor: Vector[BigInt]
    ): (Vector[BigInt], Vector[BigInt]) =
      if (r.length < by.length) (r, s)
      else {
        val common = r.last.gcd(by.last)
        val (l, k, shift) = (by.last / common, r.last / common, r.length - by.length)
        divided(combined(l, r, k, shift, by), combined(l, s, k, shift, cofactor), by, cofactor)
      }

    @annotation.tailrec
    def step(
      r0: Vector[BigInt],
      s0: Vector[BigInt],
      r1: Vector[BigInt],
      s1: Vector[BigInt]
    ): (Vector[BigInt], BigInt) =
      if (r1.length == 1) (s1, r1.head)
      else {
        val (r, s) = divided(r0, s0, r1, s1)
        val content = (r.iterator ++ s.iterator).foldLeft(BigInt(0))(_ gcd _)
        step(r1, s1, r.map(_ / content), s.map(_ / content))
      }

    step(m, Vector.empty, a, Vector(BigInt(1)))
  }
}
