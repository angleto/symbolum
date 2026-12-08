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
   * constant for every non-zero element, and the cofactor of the element is its inverse.
   */
  def inverse: Option[Cyclotomic] =
    if (isZero) None
    else {
      val modulus = Cyclotomic.phi(order).map(BigRational(_))
      val (g, s) = Cyclotomic.euclid(Cyclotomic.trim(coefficients), modulus)
      // `g` is a non-zero constant by irreducibility; dividing by it makes `s * this = 1`.
      val scale = BigRational.One.over(g.head).get
      Some(Cyclotomic.reduced(order, s.map(_ * scale)))
    }

  /** The largest coefficient size in bits, which is what the next product's cost grows with. */
  def bits: Long = coefficients.iterator.map(_.bits).foldLeft(0L)(math.max)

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

  private[symbolum] def trim(p: Vector[BigRational]): Vector[BigRational] = {
    val last = p.lastIndexWhere(!_.isZero)
    p.take(last + 1)
  }

  /** `(g, s)` with `g = gcd(a, m)` and `s * a = g` modulo `m`, over the rationals. */
  private def euclid(a: Vector[BigRational], m: Vector[BigRational]): (Vector[BigRational], Vector[BigRational]) = {
    @annotation.tailrec
    def step(
      r0: Vector[BigRational],
      r1: Vector[BigRational],
      s0: Vector[BigRational],
      s1: Vector[BigRational]
    ): (Vector[BigRational], Vector[BigRational]) =
      if (r1.isEmpty) (r0, s0)
      else {
        val (q, r) = divide(r0, r1)
        step(r1, r, s1, subtract(s0, multiply(q, s1)))
      }

    step(trim(m), trim(a), Vector.empty, Vector(BigRational.One))
  }

  private def divide(a: Vector[BigRational], b: Vector[BigRational]): (Vector[BigRational], Vector[BigRational]) = {
    val work = a.toArray
    val db = b.length - 1
    val lead = b.last
    val quotient = Array.fill(math.max(0, a.length - db))(BigRational.Zero)
    for (i <- (a.length - 1) to db by -1) {
      val c = work(i).over(lead).get
      quotient(i - db) = c
      if (!c.isZero) (0 to db).foreach(k => work(i - db + k) = work(i - db + k) - c * b(k))
    }
    (trim(quotient.toVector), trim(work.take(db).toVector))
  }

  private def multiply(a: Vector[BigRational], b: Vector[BigRational]): Vector[BigRational] =
    if (a.isEmpty || b.isEmpty) Vector.empty
    else {
      val out = Array.fill(a.length + b.length - 1)(BigRational.Zero)
      for (i <- a.indices; j <- b.indices) out(i + j) = out(i + j) + a(i) * b(j)
      trim(out.toVector)
    }

  private def subtract(a: Vector[BigRational], b: Vector[BigRational]): Vector[BigRational] = {
    val n = math.max(a.length, b.length)
    trim(Vector.tabulate(n)(i => a.lift(i).getOrElse(BigRational.Zero) - b.lift(i).getOrElse(BigRational.Zero)))
  }
}
