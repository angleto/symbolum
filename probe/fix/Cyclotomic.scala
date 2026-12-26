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

  def +(that: Cyclotomic): Cyclotomic = Allowance.unlimited(Cyclotomic.sum(this, that, _))

  def -(that: Cyclotomic): Cyclotomic = this + -that

  def *(that: Cyclotomic): Cyclotomic = Allowance.unlimited(Cyclotomic.product(this, that, _))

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
  def inverse: Option[Cyclotomic] = if (isZero) None else Some(Allowance.unlimited(Cyclotomic.inverse(this, _)))

  /** The largest coefficient size in bits, which is what the next product's cost grows with. */
  def bits: Long = coefficients.iterator.map(_.bits).foldLeft(0L)(math.max)

  /** The same element written in a field of an order this one divides. */
  def lift(target: Int): Cyclotomic = Allowance.unlimited(Cyclotomic.lifted(this, target, _))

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

  import Allowance.{commonDivisor, each, exact, words, Counted, Done}

  /** A rational number, as an element of the field of order one, which is the rationals. */
  def apply(q: BigRational): Cyclotomic = new Cyclotomic(1, Vector(q))

  /** `z^power`, `z` a primitive root of unity of the given order. */
  def unity(order: Int, power: Int): Cyclotomic = Allowance.unlimited(unity(order, power, _))

  /**
   * The degree of `Phi(order)`, which is Euler's totient and the length of every element of that
   * order: the number a product's cost is quadratic in.
   */
  def degree(order: Int): Int = phi(order).length - 1

  /* ------------------------------------------------------------------------ the counted operations */

  // Each takes what may still be spent and gives back what is left with its result. An integer
  // operation is charged before it is done, one coefficient or one row of them at a time, so the count
  // is of the sizes the coefficients have and not of a bound on them.
  //
  // A rational operand, which has order one, is not lifted: it changes the constant coefficient of a sum
  // and scales what is not zero in a product. The Collatz closed forms are mostly these two.

  private[symbolum] def unity(order: Int, power: Int, work: Allowance): Counted[Cyclotomic] = {
    require(order >= 1, "a root of unity has a positive order")
    val monomial = Vector.fill(Math.floorMod(power, order))(BigInt(0)) :+ BigInt(1)
    reduced(order, Fractions(monomial, 1), work)
  }

  private[symbolum] def sum(a: Cyclotomic, b: Cyclotomic, work: Allowance): Counted[Cyclotomic] =
    if (a.order == 1) shifted(b, a.coefficients.head, work)
    else if (b.order == 1) shifted(a, b.coefficients.head, work)
    else {
      val common = lcm(a.order, b.order)
      for {
        x <- lifted(a, common, work)
        y <- lifted(b, common, x.left)
        sums <- each(x.value.coefficients.zip(y.value.coefficients), y.left) { case ((p, q), left) =>
          BigRational.sum(p, q, left)
        }
      } yield sums.map(new Cyclotomic(common, _))
    }

  /** `a + q`. */
  private def shifted(a: Cyclotomic, q: BigRational, work: Allowance): Counted[Cyclotomic] =
    BigRational.sum(a.coefficients.head, q, work).map(_.map(c => new Cyclotomic(a.order, a.coefficients.updated(0, c))))

  /** `q * a`. */
  private def scaled(a: Cyclotomic, q: BigRational, work: Allowance): Counted[Cyclotomic] =
    each(a.coefficients, work)(BigRational.product(_, q, _)).map(_.map(new Cyclotomic(a.order, _)))

  /**
   * The product, over the integers: one common denominator for each operand, and one greatest common
   * divisor for each coefficient of the result.
   */
  private[symbolum] def product(a: Cyclotomic, b: Cyclotomic, work: Allowance): Counted[Cyclotomic] =
    if (a.order == 1) scaled(b, a.coefficients.head, work)
    else if (b.order == 1) scaled(a, b.coefficients.head, work)
    else {
      val common = lcm(a.order, b.order)
      for {
        x <- lifted(a, common, work)
        y <- lifted(b, common, x.left)
        p <- fractions(x.value, y.left)
        q <- fractions(y.value, p.left)
        numerators <- convolution(p.value.numerators, q.value.numerators, q.left)
        denominator <- numerators.left.buy(product(p.value.denominator, q.value.denominator))(
          p.value.denominator * q.value.denominator
        )
        result <- reduced(common, Fractions(numerators.value, denominator.value), denominator.left)
      } yield result
    }

  /** The inverse of an element that is not zero. */
  private[symbolum] def inverse(a: Cyclotomic, work: Allowance): Counted[Cyclotomic] =
    for {
      element <- fractions(a, work)
      denominator = element.value.denominator
      // `cofactor * numerators = constant`, and the element is `numerators / denominator`.
      divided <- euclid(trim(element.value.numerators), phi(a.order), element.left)
      (cofactor, constant) = divided.value
      // The constant has either sign, and a denominator has one.
      factor = denominator * constant.signum
      scaled <- divided.left.buy(products(factor, cofactor))(cofactor.map(_ * factor))
      result <- reduced(a.order, Fractions(scaled.value, constant.abs), scaled.left)
    } yield result

  private def lifted(a: Cyclotomic, target: Int, work: Allowance): Counted[Cyclotomic] =
    if (target == a.order) Right(Done(a, work))
    else {
      require(target % a.order == 0, s"order ${a.order} does not divide $target")
      val (step, d) = (target / a.order, degree(target))
      def spread[A](coefficients: Vector[A], zero: A, length: Int): Vector[A] =
        Vector.tabulate(length)(i => if (i % step == 0 && i / step < coefficients.length) coefficients(i / step) else zero)
      // Below the degree nothing is reduced and the coefficients only move: every lift of a rational,
      // and every lift between two powers of two.
      if ((a.coefficients.length - 1) * step < d)
        work.buy(Allowance.pass(d))(new Cyclotomic(target, spread(a.coefficients, BigRational.Zero, d)))
      else
        for {
          p <- fractions(a, work)
          numerators = spread(p.value.numerators, BigInt(0), a.coefficients.length * step)
          result <- reduced(target, p.value.copy(numerators = numerators), p.left)
        } yield result
    }

  /** A polynomial in the root of unity: integers over one positive denominator. */
  private final case class Fractions(numerators: Vector[BigInt], denominator: BigInt)

  /**
   * An element's coefficients over their least common denominator. Most denominators are the one already
   * found, or one, and those take no arithmetic.
   */
  private def fractions(a: Cyclotomic, work: Allowance): Counted[Fractions] = {
    val pass = a.coefficients.foldLeft(Allowance.pass(a.coefficients.length))((sum, c) => sum + words(c.denominator))
    for {
      denominator <- a.coefficients.foldLeft(work.buy(pass)(BigInt(1))) { (before, c) =>
        before.flatMap { found =>
          if (c.isWhole || c.denominator == found.value) before
          else
            for {
              common <- commonDivisor(found.value, c.denominator, found.left)
              rest <- exact(c.denominator, common.value, common.left)
              least <- rest.left.buy(product(found.value, rest.value))(found.value * rest.value)
            } yield least
        }
      }
      numerators <- each(a.coefficients, denominator.left) { (c, left) =>
        if (c.isZero || c.denominator == denominator.value) Right(Done(c.numerator, left))
        else
          exact(denominator.value, c.denominator, left).flatMap { factor =>
            factor.left.buy(product(c.numerator, factor.value))(c.numerator * factor.value)
          }
      }
    } yield numerators.map(Fractions(_, denominator.value))
  }

  /** The sum, the shortest first: then no term is added to a longer sum than itself, by more than a carry. */
  private def total(terms: Array[BigInt]): BigInt = {
    val lengths = terms.map(_.bitLength)
    val ordered = if (terms.isEmpty || lengths.max - lengths.min < 64) terms else terms.sortBy(_.bitLength)
    ordered.foldLeft(BigInt(0))(_ + _)
  }

  /** The product of two polynomials, a coefficient at a time, going over the terms of the one that has fewer. */
  private def convolution(p: Vector[BigInt], q: Vector[BigInt], work: Allowance): Counted[Vector[BigInt]] = {
    def terms(of: Vector[BigInt]): Array[Int] = of.indices.filter(of(_).signum != 0).toArray
    val (few, many, rows) = {
      val (inP, inQ) = (terms(p), terms(q))
      if (inP.length <= inQ.length) (p, q, inP) else (q, p, inQ)
    }
    each(Vector.range(0, math.max(0, p.length + q.length - 1)), work) { (k, left) =>
      val pairs = rows.filter(i => k - i >= 0 && k - i < many.length && many(k - i).signum != 0)
      left.buy(pairs.foldLeft(0L)((sum, i) => sum + product(few(i), many(k - i))))(
        total(pairs.map(i => few(i) * many(k - i)))
      )
    }
  }

  /** A polynomial in the root of unity, written in the basis. */
  private def reduced(order: Int, p: Fractions, work: Allowance): Counted[Cyclotomic] = {
    val modulus = phi(order)
    val d = modulus.length - 1
    val top = math.max(p.numerators.length, d)
    val rest = p.numerators.toArray.padTo(top, BigInt(0))
    // `Phi` is monic, so long division needs no inverse. From the top down each coefficient is what is left of it
    // when the multiples of `Phi` taken off above it are; those are added up before they meet it.
    lazy val terms = modulus.indices.init.filter(modulus(_) != 0).toArray
    val taken = scala.collection.mutable.ArrayBuffer.empty[Int]
    def settled(i: Int): BigInt =
      if (taken.isEmpty) rest(i)
      else {
        val off =
          if (taken.length <= terms.length)
            taken.iterator.filter(j => i - j + d >= 0 && modulus(i - j + d) != 0).map(j => -(rest(j) * modulus(i - j + d))).toArray
          else
            terms.iterator
              .filter(k => i - k + d >= d && i - k + d < top && rest(i - k + d).signum != 0)
              .map(k => -(rest(i - k + d) * modulus(k)))
              .toArray
        if (off.isEmpty) rest(i) else total(off :+ rest(i))
      }
    val divided = (top - 1 to d by -1).foldLeft(work.spend(Allowance.pass(top))) { (before, i) =>
      before.flatMap { left =>
        rest(i) = settled(i)
        if (rest(i).signum == 0) Right(left)
        else {
          taken += i
          left.spend((terms.length + 1) * Allowance.product(words(rest(i)), 1))
        }
      }
    }.map { left =>
      (0 until d).foreach(i => rest(i) = settled(i))
      left
    }
    for {
      left <- divided
      coefficients <- each(rest.take(d).toVector, left)(BigRational.lowest(_, p.denominator, _))
    } yield coefficients.map(new Cyclotomic(order, _))
  }

  private def product(a: BigInt, b: BigInt): Long = Allowance.product(words(a), words(b))

  /** The steps of multiplying every integer of `p` by `c`. */
  private def products(c: BigInt, p: Iterable[BigInt]): Long = {
    val size = words(c)
    p.foldLeft(0L)((sum, n) => sum + Allowance.product(size, words(n)))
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
   * a divisor of fourteen bits at order 176, they reached 29 314 bits where the remainders themselves
   * need 1 004 and the inverse has 266: the old sequence took 240 seconds of CPU on a CI runner, and
   * this one 72 milliseconds on another machine.
   *
   * Here a division multiplies through by the leading coefficient instead of dividing by it, and what
   * a remainder and its cofactor then have in common is divided out of both, which leaves
   * `s * a = r` modulo `m` true. The subresultants bound what is left, and they have the size of the
   * inverse at its largest. That size is not known before: it can be the degree times the bits of `a`,
   * and for a cosine it is a few bits, after two or three divisions where another element of the same
   * size takes three hundred. So the work is counted here and not estimated from `a`. Dividing by the
   * factor their theory gives, without looking for a common one, was measured beside this on ten such divisors:
   * between 0.6 and 2.3 times the time, with coefficients of 990 bits where these have 105. Rational
   * remainders made monic are as small as these and ten to fifty times slower, for the greatest
   * common divisor every one of their operations takes.
   */
  private def euclid(a: Vector[BigInt], m: Vector[BigInt], work: Allowance): Counted[(Vector[BigInt], BigInt)] = {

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
      cofactor: Vector[BigInt],
      work: Allowance
    ): Counted[(Vector[BigInt], Vector[BigInt])] =
      if (r.length < by.length) Right(Done((r, s), work))
      else {
        val shift = r.length - by.length
        val once = for {
          common <- commonDivisor(r.last, by.last, work)
          l <- exact(by.last, common.value, common.left)
          k <- exact(r.last, common.value, l.left)
          both <- k.left.buy(
            products(l.value, r) + products(l.value, s) + products(k.value, by) + products(k.value, cofactor)
          )((combined(l.value, r, k.value, shift, by), combined(l.value, s, k.value, shift, cofactor)))
        } yield both
        once match {
          case Left(steps) => Left(steps)
          case Right(Done((rest, multiple), left)) => divided(rest, multiple, by, cofactor, left)
        }
      }

    /** What `found` and every integer of `p` have in common, which nothing after a one can change. */
    @annotation.tailrec
    def content(found: BigInt, p: List[BigInt], work: Allowance): Counted[BigInt] = p match {
      case n :: rest if found != 1 =>
        if (n == 0) content(found, rest, work)
        else
          commonDivisor(n, found, work) match {
            case Left(steps) => Left(steps)
            case Right(common) => content(common.value, rest, common.left)
          }
      case _ => Right(Done(found, work))
    }

    def over(g: BigInt, p: Vector[BigInt], work: Allowance): Counted[Vector[BigInt]] =
      if (g == 1) Right(Done(p, work)) else each(p, work)(exact(_, g, _))

    @annotation.tailrec
    def step(
      r0: Vector[BigInt],
      s0: Vector[BigInt],
      r1: Vector[BigInt],
      s1: Vector[BigInt],
      work: Allowance
    ): Counted[(Vector[BigInt], BigInt)] =
      if (r1.length == 1) Right(Done((s1, r1.head), work))
      else {
        val next = for {
          rest <- divided(r0, s0, r1, s1, work)
          common <- content(0, rest.value._1.toList ++ rest.value._2, rest.left)
          r <- over(common.value, rest.value._1, common.left)
          s <- over(common.value, rest.value._2, r.left)
        } yield s.map((r.value, _))
        next match {
          case Left(steps) => Left(steps)
          case Right(Done((r, s), left)) => step(r1, s1, r, s, left)
        }
      }

    step(m, Vector.empty, a, Vector(BigInt(1)), work)
  }
}
