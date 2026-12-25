package garden.xeno.symbolum

/**
 * The value of an expression at a rational point, exactly, or a refusal that names why not.
 *
 * The third evaluator, beside `Expr.eval` over doubles and [[Precise]] at a chosen number of
 * digits. Both of those approximate, and a caller comparing their answer with an integer has to
 * decide how close is equal, which is the decision a screen should not be making: until this file
 * `CollatzScreen` rounded a double to the nearest integer, so a candidate off by three tenths agreed
 * with iteration on every class, and past `2^53` it had to refuse outright.
 *
 * == The fragment, and why it is this one ==
 *
 * Sums, differences, products, quotients and whole powers of rational numbers, and the sine,
 * cosine and tangent of **rational multiples of pi**. The second half is what the Collatz closed
 * forms are written in: their parity projectors are `cos(pi x)` taken at `x = n / 2^j`, each
 * irrational on its own for `j >= 2` and the whole sum a whole number. A cosine at a rational
 * multiple of pi is an element of a cyclotomic field, so everything in the fragment is a number
 * [[Cyclotomic]] holds exactly, and the answer is a rational or a proof of irrationality rather
 * than a digit string.
 *
 * Outside it the evaluator refuses, and every refusal is a fact about the fragment rather than about
 * the value: `cos(1)` is transcendental, `x^(1/2)` is not a whole power, a literal held as a double
 * past the exact regime is not the number it prints as. Three cases are answered because the
 * answer is a theorem: `sin`, `cos` and `tan` at rational multiples of pi by the above, `exp(0)`
 * and `log(1)`, and Niven's theorem, which says that the only rational values `cos(pi q)` takes at
 * a rational `q` are `0`, `1/2` and `1` and their negatives, so those are answered without
 * entering a field at all.
 *
 * == Two arithmetics, one evaluator ==
 *
 * [[value]] works in the cyclotomic field and is exact. [[residue]] works modulo a prime `p`: a
 * root of unity of order `n` exists there when `n` divides `p - 1`, and sending one to it is a
 * ring homomorphism, so the residue is the exact value reduced mod `p`. Two residues that differ
 * prove two values differ; two that agree are an indication, wrong for a fixed pair of distinct
 * values at no more than a few primes. It is the form that runs on integers of one machine word,
 * which is what a graphics card computes with; `scratch/gpu-screen` in a checkout holds the
 * measurement of that, and nothing in this repository depends on it.
 *
 * == Limits stated in the resource ==
 *
 * Exact arithmetic grows: a whole power multiplies the size of its base by the exponent, a product
 * in a cyclotomic field costs the square of its degree, and an inverse there has the degree times
 * the bits of what it inverts. [[Budget]] bounds a size, [[MaxOrder]] a field and [[MaxWork]] what
 * one operation does with the two together, each from an estimate made of the operands, and a
 * candidate past any of them is refused as [[Exact.Refusal.TooLarge]] before the work is attempted
 * rather than after it has failed to return. The bounds are on one operation, so what an evaluation
 * can cost is theirs times the operations its expression writes, a whole power counting as the
 * products it is done with.
 *
 * Nothing here is trusted: a wrong value is a wrong screening verdict, never a theorem.
 */
object Exact {

  import Cyclotomic.Cost

  /**
   * The largest size, in bits, a numerator, denominator or coefficient may be estimated to reach.
   *
   * A million bits is about three hundred thousand decimal digits. A Collatz iterate after `k`
   * steps from `n` has at most `log2(n) + 1.6 k` bits, so this is a bound nobody screening a closed
   * form approaches; it exists so that `2^(10^9)` is refused in a microsecond rather than tried.
   */
  val Budget: Long = 1L << 20

  /**
   * The largest order of a cyclotomic field the arithmetic will enter, whether a root of unity asks
   * for it or two elements of smaller orders meet in it.
   *
   * A product costs the square of the field's degree, so this is a bound on the cost of one
   * multiplication. Measured on 2026-12-08 on a dense element, one product took 45 ms at order 512,
   * 205 ms at 1024, 853 ms at 2048 and 1.6 s at 4096, on a laptop under a load average near twenty.
   * A thousand and twenty-four keeps the worst product near a fifth of a second. `cos(pi n / 2^j)`
   * needs order `2^(j+1)`, so this admits the parity projectors of the closed forms up to nine
   * steps.
   *
   * The second clause is the one that bites: cosines whose orders are each small can still meet in
   * a field whose order is their least common multiple, and orders up to twenty-four reach 27 720.
   * The first version bounded only the roots it was asked for, and a generated expression mixing
   * five such cosines held a property test for two minutes.
   */
  val MaxOrder: Int = 1 << 10

  /**
   * The largest work one operation on field elements may be estimated to take, in steps on a machine
   * word: the `work` of a [[Cyclotomic.Cost]].
   *
   * [[Budget]] and [[MaxOrder]] each admit what the two together cannot afford: at order 770 the
   * inverse of an element of fifty-two bits can have twelve thousand, and both are far under their
   * limits. It is estimated at 2^36 and took eight seconds on a CI runner on 2026-12-25.
   * Until that day nothing was asked about an inverse at all.
   *
   * This is a second line and not what keeps an inverse cheap, which is how `Cyclotomic.inverse` is
   * computed. Measured the same day on a CI runner, an inverse estimated just under this limit took
   * 0.28 seconds of CPU, and the dearest of 756 expressions built to be dear, refused here and done
   * all the same, took four. An estimate is an upper bound, so what is refused may have been cheaper,
   * and little is refused: 163 of the 532 967 inverses in three million samples of `ExactSpec`'s
   * generators.
   */
  val MaxWork: Long = 1L << 31

  /** Why a value was not produced. A closed set: a caller decides by matching, never by message. */
  enum Refusal:

    /** A variable with no value at the point and not named as pi. */
    case Unbound(name: String)

    /** A literal held as a double outside the exact regime of `Rational`, so not the number it prints. */
    case InexactLiteral(literal: String)

    /** A function at an argument where its value is transcendental, or at least not in the fragment. */
    case Transcendental(expression: String)

    /** Pi somewhere other than as a rational multiple of itself inside `sin`, `cos` or `tan`. */
    case UnsupportedPi(expression: String)

    /** A divisor that is exactly zero, or a negative power of zero. */
    case DivisionByZero(expression: String)

    /** An exponent that is not a whole number. */
    case NonIntegerExponent(expression: String)

    /** Estimated past [[Budget]] bits, [[MaxOrder]] or [[MaxWork]], and not attempted. */
    case TooLarge(expression: String, estimate: Long)

    /** A node this evaluator does not read: see [[Exact.Declined]]. */
    case Declined(node: String)

    /** Modulo a prime: a root of unity whose order does not divide `p - 1`, so has no image. */
    case NoRootOfUnity(order: Int, modulus: BigInt)

    /**
     * Modulo a prime: a divisor that is zero modulo `p`. Not a division by zero, because the
     * residue cannot tell a zero from a multiple of `p`; an absence, not a verdict.
     */
    case VanishesModulo(expression: String, modulus: BigInt)

  /** An exact value: a rational number, or an irrational one written in a cyclotomic field. */
  enum Number:
    case Rational(value: BigRational)
    case Irrational(value: Cyclotomic)

  /** The node types this evaluates, and those it declines: `ExactSpec` holds them to the module. */
  val Handled: Vector[String] =
    Vector("Num", "Var", "Add", "Mul", "Sub", "Div", "Neg", "Pow", "Exp", "Log", "Sin", "Cos", "Tan")

  /**
   * Approximations in every evaluator, by a step size rather than by arithmetic, so there is no
   * exact value of them to give: the same reason `Precise.Declined` gives.
   */
  val Declined: Vector[String] = Vector("Derivative", "Integral")

  /** The exact value at the point; names in `pi` stand for pi and take no value from the point. */
  def value(
    expression: Expr,
    point: Map[String, BigRational],
    pi: Set[String] = Set("pi")
  ): Either[Refusal, Number] =
    new Evaluator(Field, point, pi).at(expression).flatMap {
      case Known(q) => Right(Number.Rational(q))
      case Element(c) => Right(c.rational.fold(Number.Irrational(c))(Number.Rational(_)))
      case PiTimes(_) => Left(Refusal.UnsupportedPi(expression.toString))
    }

  /**
   * The exact value reduced modulo the prime `modulus`, through the same evaluator.
   *
   * Agrees with [[value]] reduced by [[Modular.image]] wherever both answer, which `ExactSpec`
   * checks over generated expressions; refuses where a root of unity has no image or a divisor
   * vanishes, which are facts about the prime rather than about the value.
   */
  def residue(
    expression: Expr,
    point: Map[String, BigRational],
    modulus: Modular,
    pi: Set[String] = Set("pi")
  ): Either[Refusal, BigInt] =
    new Evaluator(modulus, point, pi).at(expression).flatMap {
      case Known(q) => modulus.rational(q, expression)
      case Element(r) => Right(r)
      case PiTimes(_) => Left(Refusal.UnsupportedPi(expression.toString))
    }

  /* ------------------------------------------------------------------------ the arithmetics */

  /** What the evaluator needs of a number system beyond the rationals it carries itself. */
  sealed trait Arithmetic[A] {
    def rational(q: BigRational, at: Expr): Either[Refusal, A]
    def plus(a: A, b: A): A
    def minus(a: A, b: A): A
    def times(a: A, b: A): A
    def inverse(a: A, at: Expr): Either[Refusal, A]
    def unity(order: Int, power: Int, at: Expr): Either[Refusal, A]
    def bits(a: A): Long

    /** What `plus` and `minus`, `times`, and `inverse` are estimated to cost on these operands. */
    def sumCost(a: A, b: A): Cost
    def productCost(a: A, b: A): Cost
    def inverseCost(a: A): Cost

    /** The order of the field `a` and `b` meet in, which is what an operation on them costs in. */
    def order(a: A, b: A): Long
  }

  /** The cyclotomic fields, exactly. */
  object Field extends Arithmetic[Cyclotomic] {
    def rational(q: BigRational, at: Expr): Either[Refusal, Cyclotomic] = Right(Cyclotomic(q))
    def plus(a: Cyclotomic, b: Cyclotomic): Cyclotomic = a + b
    def minus(a: Cyclotomic, b: Cyclotomic): Cyclotomic = a - b
    def times(a: Cyclotomic, b: Cyclotomic): Cyclotomic = a * b
    def inverse(a: Cyclotomic, at: Expr): Either[Refusal, Cyclotomic] =
      a.inverse.toRight(Refusal.DivisionByZero(at.toString))
    def unity(order: Int, power: Int, at: Expr): Either[Refusal, Cyclotomic] =
      if (order > MaxOrder) Left(Refusal.TooLarge(at.toString, order.toLong))
      else Right(Cyclotomic.unity(order, power))
    def bits(a: Cyclotomic): Long = a.bits
    def sumCost(a: Cyclotomic, b: Cyclotomic): Cost = Cyclotomic.sumCost(a, b)
    def productCost(a: Cyclotomic, b: Cyclotomic): Cost = Cyclotomic.productCost(a, b)
    def inverseCost(a: Cyclotomic): Cost = Cyclotomic.inverseCost(a)
    def order(a: Cyclotomic, b: Cyclotomic): Long = {
      val g = BigInt(a.order).gcd(BigInt(b.order)).toLong
      a.order.toLong / g * b.order.toLong
    }
  }

  /**
   * Residues modulo a prime.
   *
   * The roots of unity it can give are those whose order divides [[smooth]], the part of `p - 1`
   * made of primes below a thousand; one element of exactly that order is found once, and every
   * root of a smaller order is a power of it. Taking them all from one element is what makes the
   * choice compatible across orders, `z(n) = z(m)^(m/n)` as in the field, and so what makes this a
   * homomorphism rather than a different answer at every order.
   */
  final class Modular(val modulus: BigInt) extends Arithmetic[BigInt] {
    require(modulus > 3 && modulus.isProbablePrime(64), s"$modulus is not a prime above three")

    /** The `1000`-smooth part of `p - 1`, the orders this prime has roots of unity for. */
    val smooth: BigInt = {
      val primes = (2 until 1000).filter(q => BigInt(q).isProbablePrime(64)).map(BigInt(_))
      primes.foldLeft(BigInt(1)) { (m, q) =>
        val times = Iterator.iterate((modulus - 1) / m)(_ / q).takeWhile(_ % q == 0).size
        m * q.pow(times)
      }
    }

    private lazy val generator: BigInt = {
      val factors = (2 until 1000).map(BigInt(_)).filter(q => q.isProbablePrime(64) && smooth % q == 0)
      Iterator
        .from(2)
        .map(c => BigInt(c).modPow((modulus - 1) / smooth, modulus))
        .find(h => factors.forall(q => h.modPow(smooth / q, modulus) != 1))
        .get
    }

    def rational(q: BigRational, at: Expr): Either[Refusal, BigInt] = {
      val d = q.denominator.mod(modulus)
      if (d == 0) Left(Refusal.VanishesModulo(at.toString, modulus))
      else Right((q.numerator.mod(modulus) * d.modInverse(modulus)).mod(modulus))
    }
    def plus(a: BigInt, b: BigInt): BigInt = (a + b).mod(modulus)
    def minus(a: BigInt, b: BigInt): BigInt = (a - b).mod(modulus)
    def times(a: BigInt, b: BigInt): BigInt = (a * b).mod(modulus)
    def inverse(a: BigInt, at: Expr): Either[Refusal, BigInt] =
      if (a == 0) Left(Refusal.VanishesModulo(at.toString, modulus)) else Right(a.modInverse(modulus))
    def unity(order: Int, power: Int, at: Expr): Either[Refusal, BigInt] =
      if (smooth % order != 0) Left(Refusal.NoRootOfUnity(order, modulus))
      else Right(generator.modPow(smooth / order, modulus).modPow(BigInt(Math.floorMod(power, order)), modulus))
    def bits(a: BigInt): Long = modulus.bitLength.toLong
    def sumCost(a: BigInt, b: BigInt): Cost = Cost(bits(a), 1L)
    def productCost(a: BigInt, b: BigInt): Cost = Cost(bits(a), 1L)
    def inverseCost(a: BigInt): Cost = Cost(bits(a), 1L)
    def order(a: BigInt, b: BigInt): Long = 1L

    /** A field element's image under the same choice of roots, for comparing the two arithmetics. */
    def image(c: Cyclotomic): Either[Refusal, BigInt] =
      unity(c.order, 1, Num(0)).flatMap { z =>
        c.coefficients.zipWithIndex.foldLeft[Either[Refusal, BigInt]](Right(BigInt(0))) {
          case (sum, (coefficient, power)) =>
            for {
              s <- sum
              k <- rational(coefficient, Num(0))
            } yield (s + k * z.modPow(BigInt(power), modulus)).mod(modulus)
        }
      }
  }

  object Modular {

    /**
     * `15 * 2^27 + 1`, a prime below `2^31` whose `p - 1` is divisible by `2^27`, `3` and `5`: every
     * order the Collatz projectors need, `2^(j+1)`, has a root here, and so do the orders `3`, `5`
     * and `6` of the cosines Niven's theorem does not already settle at the small denominators. Below
     * `2^31` so that a product of two residues fits in sixty-four bits.
     */
    lazy val standard: Modular = new Modular(BigInt(15) * BigInt(2).pow(27) + 1)
  }

  /* ------------------------------------------------------------------------ the evaluator */

  /** What a subexpression evaluates to: a rational known exactly, pi times one, or a field element. */
  private sealed trait Value[+A]
  private final case class Known(q: BigRational) extends Value[Nothing]
  private final case class PiTimes(q: BigRational) extends Value[Nothing]
  private final case class Element[A](a: A) extends Value[A]

  private final class Evaluator[A](ar: Arithmetic[A], point: Map[String, BigRational], pi: Set[String]) {

    def at(e: Expr): Either[Refusal, Value[A]] = e match {
      case literal: Num => literalValue(literal)
      case Var(name) if pi.contains(name) => Right(PiTimes(BigRational.One))
      case Var(name) => point.get(name).map(Known(_)).toRight(Refusal.Unbound(name))
      case Add(terms) => fold(terms, e)(add)
      case Mul(factors) => fold(factors, e)(multiply)
      case Sub(parts) => fold(parts, e)((a, b, at) => negate(b).flatMap(add(a, _, at)))
      case Div(operands) => fold(operands, e)(divide)
      case Neg(argument) => at(argument).flatMap(negate)
      case Pow(base, exponent) =>
        for {
          b <- at(base)
          n <- at(exponent)
          v <- power(b, n, e)
        } yield v
      case Cos(argument) => at(argument).flatMap(cosine(_, e))
      case Sin(argument) => at(argument).flatMap(sine(_, e))
      case Tan(argument) =>
        for {
          x <- at(argument)
          s <- sine(x, e)
          c <- cosine(x, e)
          t <- divide(s, c, e)
        } yield t
      case Exp(argument) =>
        at(argument).flatMap {
          case Known(q) if q.isZero => Right(Known(BigRational.One))
          case _ => Left(Refusal.Transcendental(e.toString))
        }
      case Log(argument) =>
        at(argument).flatMap {
          case Known(q) if q == BigRational.One => Right(Known(BigRational.Zero))
          case _ => Left(Refusal.Transcendental(e.toString))
        }
      case other => Left(Refusal.Declined(other.getClass.getSimpleName))
    }

    private def literalValue(literal: Num): Either[Refusal, Value[A]] =
      if (Rational.isExact(literal.numerator, literal.denominator) &&
          Rational.isWhole(literal.numerator) && Rational.isWhole(literal.denominator))
        Right(Known(BigRational(BigInt(literal.numerator.toLong), BigInt(literal.denominator.toLong))))
      else Left(Refusal.InexactLiteral(literal.toString))

    private def fold(parts: Vector[Expr], e: Expr)(
      op: (Value[A], Value[A], Expr) => Either[Refusal, Value[A]]
    ): Either[Refusal, Value[A]] =
      parts.tail.foldLeft(at(parts.head)) { (done, part) =>
        for {
          a <- done
          b <- at(part)
          v <- op(a, b, e)
        } yield v
      }

    private def element(v: Value[A], e: Expr): Either[Refusal, A] = v match {
      case Known(q) => ar.rational(q, e)
      case Element(a) => Right(a)
      case PiTimes(_) => Left(Refusal.UnsupportedPi(e.toString))
    }

    /** An operation on two elements, done only when the field they meet in and its cost are allowed. */
    private def both(a: Value[A], b: Value[A], e: Expr)(
      cost: (A, A) => Cost,
      op: (A, A) => A
    ): Either[Refusal, Value[A]] =
      for {
        x <- element(a, e)
        y <- element(b, e)
        order = ar.order(x, y)
        // The order first: an estimate asks for the degree of the field, and so for its polynomial.
        _ <- if (order > MaxOrder) Left(Refusal.TooLarge(e.toString, order)) else Right(())
        _ <- affordable(cost(x, y), e)
      } yield Element(op(x, y))

    private def affordable(cost: Cost, e: Expr): Either[Refusal, Unit] =
      if (cost.bits > Budget) Left(Refusal.TooLarge(e.toString, cost.bits))
      else if (cost.work > MaxWork) Left(Refusal.TooLarge(e.toString, cost.work.toLong))
      else Right(())

    private def add(a: Value[A], b: Value[A], e: Expr): Either[Refusal, Value[A]] = (a, b) match {
      case (Known(p), Known(q)) =>
        sized(Known(p + q), Cyclotomic.sumBits(p.bits, p.denominator, q.bits, q.denominator), e)
      case (PiTimes(p), PiTimes(q)) => Right(if ((p + q).isZero) Known(BigRational.Zero) else PiTimes(p + q))
      case (Known(z), PiTimes(_)) if z.isZero => Right(b)
      case (PiTimes(_), Known(z)) if z.isZero => Right(a)
      case _ => both(a, b, e)(ar.sumCost, ar.plus)
    }

    private def negate(v: Value[A]): Either[Refusal, Value[A]] = v match {
      case Known(q) => Right(Known(-q))
      case PiTimes(q) => Right(PiTimes(-q))
      case Element(a) => ar.rational(BigRational.Zero, Num(0)).map(z => Element(ar.minus(z, a)))
    }

    private def multiply(a: Value[A], b: Value[A], e: Expr): Either[Refusal, Value[A]] = (a, b) match {
      case (Known(p), Known(q)) => sized(Known(p * q), p.bits + q.bits, e)
      case (Known(p), PiTimes(q)) => Right(if (p.isZero) Known(BigRational.Zero) else PiTimes(p * q))
      case (PiTimes(p), Known(q)) => Right(if (q.isZero) Known(BigRational.Zero) else PiTimes(p * q))
      case (PiTimes(_), _) | (_, PiTimes(_)) => Left(Refusal.UnsupportedPi(e.toString))
      case _ => both(a, b, e)(ar.productCost, ar.times)
    }

    private def divide(a: Value[A], b: Value[A], e: Expr): Either[Refusal, Value[A]] = b match {
      case Known(q) if q.isZero => Left(Refusal.DivisionByZero(e.toString))
      case Known(q) => multiply(a, Known(BigRational.One.over(q).get), e)
      case PiTimes(_) => Left(Refusal.UnsupportedPi(e.toString))
      case Element(y) =>
        for {
          _ <- affordable(ar.inverseCost(y), e)
          inverse <- ar.inverse(y, e)
          v <- multiply(a, Element(inverse), e)
        } yield v
    }

    private def power(base: Value[A], exponent: Value[A], e: Expr): Either[Refusal, Value[A]] =
      exponent match {
        case Known(n) if n.isWhole =>
          val k = n.numerator
          base match {
            case _ if k == 0 => Right(Known(BigRational.One))
            case PiTimes(_) if k == 1 => Right(base)
            case PiTimes(_) => Left(Refusal.UnsupportedPi(e.toString))
            case Known(q) if q.isZero && k < 0 => Left(Refusal.DivisionByZero(e.toString))
            case _ =>
              val size = base match {
                case Known(q) => q.bits
                case Element(a) => ar.bits(a)
                case PiTimes(_) => 0L
              }
              val estimate = BigInt(size) * k.abs
              if (estimate > Budget) Left(Refusal.TooLarge(e.toString, estimate.min(Long.MaxValue).toLong))
              else {
                val positive = repeated(base, k.abs.toLong, e)
                if (k > 0) positive else positive.flatMap(divide(Known(BigRational.One), _, e))
              }
          }
        case Known(_) | PiTimes(_) | Element(_) => Left(Refusal.NonIntegerExponent(e.toString))
      }

    private def repeated(base: Value[A], k: Long, e: Expr): Either[Refusal, Value[A]] =
      if (k == 1) Right(base)
      else
        repeated(base, k / 2, e).flatMap { half =>
          multiply(half, half, e).flatMap(square => if (k % 2 == 0) Right(square) else multiply(square, base, e))
        }

    /** The value when its estimated size is allowed; by name, so that it is not computed when it is not. */
    private def sized(v: => Value[A], estimate: Long, e: Expr): Either[Refusal, Value[A]] =
      if (estimate > Budget) Left(Refusal.TooLarge(e.toString, estimate)) else Right(v)

    /**
     * `cos(pi q)`: one of Niven's five rational values when `q` has denominator one, two or three,
     * and otherwise `(w^a + w^-a) / 2` with `w` of order `2b` for `q = a / b`.
     */
    private def cosine(x: Value[A], e: Expr): Either[Refusal, Value[A]] = x match {
      case Known(q) if q.isZero => Right(Known(BigRational.One))
      case PiTimes(q) =>
        val r = reduced(q)
        val niven = Map(
          BigRational(0) -> BigRational(1),
          BigRational(1) -> BigRational(-1),
          BigRational(1, 2) -> BigRational(0),
          BigRational(3, 2) -> BigRational(0),
          BigRational(1, 3) -> BigRational(1, 2),
          BigRational(5, 3) -> BigRational(1, 2),
          BigRational(2, 3) -> BigRational(-1, 2),
          BigRational(4, 3) -> BigRational(-1, 2)
        )
        niven.get(r) match {
          case Some(value) => Right(Known(value))
          case None =>
            val order = r.denominator * 2
            if (order > MaxOrder) Left(Refusal.TooLarge(e.toString, order.min(Long.MaxValue).toLong))
            else {
              val a = r.numerator.toInt
              for {
                up <- ar.unity(order.toInt, a, e)
                down <- ar.unity(order.toInt, -a, e)
                half <- ar.rational(BigRational(1, 2), e)
              } yield Element(ar.times(ar.plus(up, down), half))
            }
        }
      case _ => Left(Refusal.Transcendental(e.toString))
    }

    /** `sin(pi q) = cos(pi (q - 1/2))`, so the field and Niven's values serve both. */
    private def sine(x: Value[A], e: Expr): Either[Refusal, Value[A]] = x match {
      case Known(q) if q.isZero => Right(Known(BigRational.Zero))
      case PiTimes(q) => cosine(PiTimes(q - BigRational(1, 2)), e)
      case _ => Left(Refusal.Transcendental(e.toString))
    }

    /** `q` modulo two, into `[0, 2)`, since `cos(pi q)` has period two in `q`. */
    private def reduced(q: BigRational): BigRational = {
      val twice = q.denominator * 2
      BigRational(q.numerator.mod(twice), q.denominator)
    }
  }
}
