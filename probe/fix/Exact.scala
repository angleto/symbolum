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
 * in a cyclotomic field costs the square of its degree, and an inverse there can have the degree
 * times the bits of what it inverts, or a handful. Three limits answer that, and a value past one of
 * them is refused as [[Exact.Refusal.TooLarge]], which names it.
 *
 * [[Budget]] is on the size of a number and [[MaxOrder]] on a field. Both are read off the operands
 * before a power or a product is attempted. [[MaxWork]] is on the work of the whole evaluation, and it
 * is counted while the work is done: every operation, on rationals and on field elements, takes its
 * cost from one allowance before it starts, and the evaluation stops at the first one that does not
 * fit. So an expression that costs little is never refused for what it might have cost, and one that
 * costs much is refused once and not once for each of its terms.
 *
 * The count is of the sizes of integers and of nothing else, so it is the same on every machine: an
 * expression refused here is refused everywhere, at the same step.
 *
 * Nothing here is trusted: a wrong value is a wrong screening verdict, never a theorem.
 */
object Exact {

  import Allowance.Done

  /**
   * The largest size, in bits, a numerator, denominator or coefficient may be estimated to reach in a
   * power or a product. A sum is asked nothing: its size is at most that of its operands together.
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
   * The most work one evaluation does, in the steps `Allowance` counts.
   *
   * The longest an evaluation took on a CI runner, on 2026-12-26 under Java 21, was 8.4 seconds: thirty
   * inverses in the field of order 990, refused when the allowance was gone. The longest that ended in a
   * value took 7.7, `1 / ((x + cos(pi/11)) (cos(pi/7) + cos(pi/5)))` at `x = 2^43 + 1/3`, two thousandths
   * under the limit. To look for a step worth more time than these, one shape at a time was added to itself
   * until the allowance was gone and nothing else was paid for: twenty-three shapes, from a literal to the
   * closed form of nine Collatz steps, in the field and modulo a prime. They took from 0.6 seconds to 7.1.
   * The steps are the same on every machine and the seconds are not: of two runners of the same kind one took
   * 10.5 seconds and the other 14.5 for the same expression.
   *
   * The number was chosen for what a caller loses by it. Release 7.0.17 counted no work, and gave a value
   * to 2883 of 3584 expressions chosen to be dear or to look it. The value is the same here for all but
   * five of them, which are refused. In 7.0.17 they took, over one to four runs:
   *
   *  - nine Collatz steps in closed form at `2^4000 + 5`, 17 to 20 seconds;
   *  - eight at `2^40000 + 5`, 26 to 31 seconds;
   *  - `1/3^125000` and thirty times `1/5^83333`, added one by one, 29 seconds;
   *  - nine Collatz steps at `2^40000 + 5`, 122 to 147 seconds;
   *  - `1/3^312500` and thirty times `1/5^208333`, 181 seconds.
   *
   * Half the allowance would refuse nine Collatz steps at 1 as well, 4 to 6 seconds in 7.0.17. Twice as
   * much would give three of the five back, and take twice the time to refuse anything. The cheapest of
   * what is refused would have taken 1.6 seconds, the second in the list: a step takes less time on long
   * numbers. A caller who would rather wait, or not, passes its own `work`.
   */
  val MaxWork: Long = 1L << 35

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

    /**
     * Past a limit at `expression`, which `limit` names. A size or an order that `reached` is what the
     * operation would have needed, and it was not attempted. Work that `reached` is what had been counted
     * with the operation that did not fit, so the whole evaluation takes at least that.
     */
    case TooLarge(expression: String, reached: Long, limit: Limit)

    /** A node this evaluator does not read: see [[Exact.Declined]]. */
    case Declined(node: String)

    /** Modulo a prime: a root of unity whose order does not divide `p - 1`, so has no image. */
    case NoRootOfUnity(order: Int, modulus: BigInt)

    /**
     * Modulo a prime: a divisor that is zero modulo `p`. Not a division by zero, because the
     * residue cannot tell a zero from a multiple of `p`; an absence, not a verdict.
     */
    case VanishesModulo(expression: String, modulus: BigInt)

  /** The limits an evaluation can run into, each with what it allows and the name it has here. */
  enum Limit(val name: String):

    def allowed: Long

    /** Bits in one number. */
    case Size(allowed: Long) extends Limit("Exact.Budget")

    /** The order of the cyclotomic field an operation needs. */
    case Order(allowed: Long) extends Limit("Exact.MaxOrder")

    /** Steps in one evaluation, which [[value]] and [[residue]] take as `work`. */
    case Work(allowed: Long) extends Limit("Exact.MaxWork")

    /** What passed this limit at `reached`, and what a caller can do about it. */
    def exceeded(reached: Long): String = this match {
      case Size(_) =>
        s"a number of $reached bits where $allowed are allowed; a smaller exponent or a smaller point stays under it"
      case Order(_) =>
        s"a cyclotomic field of order $reached where $allowed is allowed; angles whose denominators have a " +
          "smaller common multiple stay under it"
      case Work(_) =>
        s"at least $reached steps of work where $allowed are allowed; `Exact.value` takes a larger `work`, and " +
          "the parts of the expression can be evaluated one by one"
    }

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

  /**
   * The exact value at the point; names in `pi` stand for pi and take no value from the point. The
   * evaluation stops at `work` steps, for a caller who would rather wait longer, or less.
   */
  def value(
    expression: Expr,
    point: Map[String, BigRational],
    pi: Set[String] = Set("pi"),
    work: Long = MaxWork
  ): Either[Refusal, Number] =
    counting(expression, point, pi, work).map(_.value)

  /** [[value]], with what it left of the work it was allowed. */
  private[symbolum] def counting(
    expression: Expr,
    point: Map[String, BigRational],
    pi: Set[String] = Set("pi"),
    work: Long = MaxWork
  ): Counted[Number] =
    new Evaluator(Field, point, pi).at(expression, Allowance(work)).flatMap {
      case Done(Known(q), left) => Right(Done(Number.Rational(q), left))
      case Done(Element(c), left) => Right(Done(c.rational.fold(Number.Irrational(c))(Number.Rational(_)), left))
      case Done(PiTimes(_), _) => Left(Refusal.UnsupportedPi(shown(expression)))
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
    pi: Set[String] = Set("pi"),
    work: Long = MaxWork
  ): Either[Refusal, BigInt] =
    new Evaluator(modulus, point, pi).at(expression, Allowance(work)).flatMap {
      case Done(Known(q), left) => modulus.rationalWithin(q, expression, left).map(_.value)
      case Done(Element(r), _) => Right(r)
      case Done(PiTimes(_), _) => Left(Refusal.UnsupportedPi(shown(expression)))
    }

  /** The steps of an evaluation in either arithmetic, whatever it comes to: a multiple of pi has some too. */
  private[symbolum] def steps[A](
    arithmetic: Arithmetic[A],
    expression: Expr,
    point: Map[String, BigRational]
  ): Either[Refusal, Long] =
    new Evaluator(arithmetic, point, Set("pi")).at(expression, Allowance(MaxWork)).map(_.left.spent)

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

    /** The order of the field `a` and `b` meet in, which is what an operation on them costs in. */
    def order(a: A, b: A): Long

    // The same operations with their work counted, which is how the evaluator asks for them.
    private[symbolum] def rationalWithin(q: BigRational, at: Expr, work: Allowance): Counted[A]
    private[symbolum] def plusWithin(a: A, b: A, at: Expr, work: Allowance): Counted[A]
    private[symbolum] def timesWithin(a: A, b: A, at: Expr, work: Allowance): Counted[A]
    private[symbolum] def negatedWithin(a: A, at: Expr, work: Allowance): Counted[A]
    private[symbolum] def inverseWithin(a: A, at: Expr, work: Allowance): Counted[A]
    private[symbolum] def unityWithin(order: Int, power: Int, at: Expr, work: Allowance): Counted[A]
  }

  /** A result and what is left to spend after it, or the reason there is none. */
  private[symbolum] type Counted[+A] = Either[Refusal, Done[A]]

  /** An operation of the expression `at`, refused there when it comes to more steps than are left. */
  private def counted[A](at: Expr, work: Allowance)(operation: Allowance => Allowance.Counted[A]): Counted[A] =
    operation(work).left.map(Refusal.TooLarge(shown(at), _, Limit.Work(work.limit)))

  /** The most parts an expression has and is still written out in a refusal. */
  private val Written = 1000

  /**
   * How a refusal names an expression: as it is written, or by the node at its head when it has more than
   * `Written` parts. Writing is work too, and no step pays for it. An expression that shares its parts is
   * written part by part, so twenty-two sums of a sum with itself, refused at the first visit, took
   * forty-eight seconds to say so in sixteen million characters.
   */
  private def shown(e: Expr): String = {
    @annotation.tailrec
    def fits(waiting: List[Expr], left: Int): Boolean = waiting match {
      case Nil => true
      case _ if left == 0 => false
      case part :: rest => fits(Symbols.children(part).toList ::: rest, left - 1)
    }
    if (fits(List(e), Written)) e.toString
    else s"an expression of more than $Written parts, ${e.getClass.getSimpleName} at its head"
  }

  private def tooHigh(at: Expr, order: Long): Refusal =
    Refusal.TooLarge(shown(at), order, Limit.Order(MaxOrder.toLong))

  private def tooBig(at: Expr, bits: Long): Refusal = Refusal.TooLarge(shown(at), bits, Limit.Size(Budget))

  /** The cyclotomic fields, exactly. */
  object Field extends Arithmetic[Cyclotomic] {
    def rational(q: BigRational, at: Expr): Either[Refusal, Cyclotomic] = Right(Cyclotomic(q))
    def plus(a: Cyclotomic, b: Cyclotomic): Cyclotomic = a + b
    def minus(a: Cyclotomic, b: Cyclotomic): Cyclotomic = a - b
    def times(a: Cyclotomic, b: Cyclotomic): Cyclotomic = a * b
    def inverse(a: Cyclotomic, at: Expr): Either[Refusal, Cyclotomic] =
      a.inverse.toRight(Refusal.DivisionByZero(shown(at)))
    def unity(order: Int, power: Int, at: Expr): Either[Refusal, Cyclotomic] =
      if (order > MaxOrder) Left(tooHigh(at, order.toLong))
      else Right(Cyclotomic.unity(order, power))
    def bits(a: Cyclotomic): Long = a.bits
    def order(a: Cyclotomic, b: Cyclotomic): Long = {
      val g = BigInt(a.order).gcd(BigInt(b.order)).toLong
      a.order.toLong / g * b.order.toLong
    }

    private[symbolum] def rationalWithin(q: BigRational, at: Expr, work: Allowance) = Right(Done(Cyclotomic(q), work))
    private[symbolum] def plusWithin(a: Cyclotomic, b: Cyclotomic, at: Expr, work: Allowance) =
      counted(at, work)(Cyclotomic.sum(a, b, _))
    private[symbolum] def timesWithin(a: Cyclotomic, b: Cyclotomic, at: Expr, work: Allowance) =
      counted(at, work)(Cyclotomic.product(a, b, _))
    private[symbolum] def negatedWithin(a: Cyclotomic, at: Expr, work: Allowance) =
      counted(at, work)(_.buy(Allowance.pass(a.coefficients.length))(-a))
    private[symbolum] def inverseWithin(a: Cyclotomic, at: Expr, work: Allowance) =
      if (a.isZero) Left(Refusal.DivisionByZero(shown(at))) else counted(at, work)(Cyclotomic.inverse(a, _))
    private[symbolum] def unityWithin(order: Int, power: Int, at: Expr, work: Allowance) =
      if (order > MaxOrder) Left(tooHigh(at, order.toLong))
      else counted(at, work)(Cyclotomic.unity(order, power, _))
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
      if (d == 0) Left(Refusal.VanishesModulo(shown(at), modulus))
      else Right((q.numerator.mod(modulus) * d.modInverse(modulus)).mod(modulus))
    }
    def plus(a: BigInt, b: BigInt): BigInt = (a + b).mod(modulus)
    def minus(a: BigInt, b: BigInt): BigInt = (a - b).mod(modulus)
    def times(a: BigInt, b: BigInt): BigInt = (a * b).mod(modulus)
    def inverse(a: BigInt, at: Expr): Either[Refusal, BigInt] =
      if (a == 0) Left(Refusal.VanishesModulo(shown(at), modulus)) else Right(a.modInverse(modulus))
    def unity(order: Int, power: Int, at: Expr): Either[Refusal, BigInt] =
      if (smooth % order != 0) Left(Refusal.NoRootOfUnity(order, modulus))
      else Right(generator.modPow(smooth / order, modulus).modPow(BigInt(Math.floorMod(power, order)), modulus))
    def bits(a: BigInt): Long = modulus.bitLength.toLong
    def order(a: BigInt, b: BigInt): Long = 1L

    private val words = Allowance.words(modulus)

    /** The steps of a product of two residues with its remainder. */
    private val product = Allowance.product(words, words) + Allowance.quotient(2 * words, words)

    /** The steps of a power, which is a product or two for every bit; an inverse is within it. */
    private val power = 2 * modulus.bitLength * product

    private def charged(steps: Long, at: Expr, work: Allowance)(result: => Either[Refusal, BigInt]): Counted[BigInt] =
      counted(at, work)(_.buy(steps)(result)).flatMap(done => done.value.map(Done(_, done.left)))

    private[symbolum] def rationalWithin(q: BigRational, at: Expr, work: Allowance) = {
      val remainders = Vector(q.numerator, q.denominator).map(n => Allowance.quotient(Allowance.words(n), words)).sum
      charged(remainders + power, at, work)(rational(q, at))
    }
    private[symbolum] def plusWithin(a: BigInt, b: BigInt, at: Expr, work: Allowance) =
      charged(product, at, work)(Right(plus(a, b)))
    private[symbolum] def timesWithin(a: BigInt, b: BigInt, at: Expr, work: Allowance) =
      charged(product, at, work)(Right(times(a, b)))
    private[symbolum] def negatedWithin(a: BigInt, at: Expr, work: Allowance) =
      charged(product, at, work)(Right((-a).mod(modulus)))
    private[symbolum] def inverseWithin(a: BigInt, at: Expr, work: Allowance) =
      charged(power, at, work)(inverse(a, at))
    private[symbolum] def unityWithin(order: Int, power: Int, at: Expr, work: Allowance) =
      charged(2 * this.power, at, work)(unity(order, power, at))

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

  /** `cos(pi a / b)` where it is rational, `a / b` in lowest terms and from zero to two. */
  private val Niven: Map[(Int, Int), BigRational] = Map(
    (0, 1) -> BigRational(1),
    (1, 1) -> BigRational(-1),
    (1, 2) -> BigRational(0),
    (3, 2) -> BigRational(0),
    (1, 3) -> BigRational(1, 2),
    (5, 3) -> BigRational(1, 2),
    (2, 3) -> BigRational(-1, 2),
    (4, 3) -> BigRational(-1, 2)
  )

  /** What a subexpression evaluates to: a rational known exactly, pi times one, or a field element. */
  private sealed trait Value[+A]
  private final case class Known(q: BigRational) extends Value[Nothing]
  private final case class PiTimes(q: BigRational) extends Value[Nothing]
  private final case class Element[A](a: A) extends Value[A]

  /**
   * One pass over the expression. Every operation, on rationals and on field elements alike, is given
   * what is left to spend and hands on what is left after it, so the limit is on the whole evaluation.
   */
  private final class Evaluator[A](ar: Arithmetic[A], point: Map[String, BigRational], pi: Set[String]) {

    private type Answer = Counted[Value[A]]

    /**
     * The value of `e`. A visit is charged whatever it finds, because an expression can share its parts:
     * `x + x` of itself forty times over is forty nodes in memory and a million million here.
     */
    def at(e: Expr, work: Allowance): Answer =
      counted(e, work)(_.buy(Allowance.Visit)(e)).flatMap(seen => valueOf(e, seen.left))

    private def valueOf(e: Expr, work: Allowance): Answer = e match {
      case literal: Num => literalValue(literal).map(Done(_, work))
      case Var(name) if pi.contains(name) => Right(Done(PiTimes(BigRational.One), work))
      case Var(name) => point.get(name).map(q => Done(Known(q), work)).toRight(Refusal.Unbound(name))
      case Add(terms) => fold(terms, e, work)(add)
      case Mul(factors) => fold(factors, e, work)(multiply)
      case Sub(parts) =>
        fold(parts, e, work) { (a, b, at, left) =>
          negate(b, at, left).flatMap(minus => add(a, minus.value, at, minus.left))
        }
      case Div(operands) => fold(operands, e, work)(divide)
      case Neg(argument) => at(argument, work).flatMap(v => negate(v.value, e, v.left))
      case Pow(base, exponent) =>
        for {
          b <- at(base, work)
          n <- at(exponent, b.left)
          v <- power(b.value, n.value, e, n.left)
        } yield v
      case Cos(argument) => at(argument, work).flatMap(x => cosine(x.value, e, x.left))
      case Sin(argument) => at(argument, work).flatMap(x => sine(x.value, e, x.left))
      case Tan(argument) =>
        for {
          x <- at(argument, work)
          s <- sine(x.value, e, x.left)
          c <- cosine(x.value, e, s.left)
          t <- divide(s.value, c.value, e, c.left)
        } yield t
      case Exp(argument) =>
        at(argument, work).flatMap {
          case Done(Known(q), left) if q.isZero => Right(Done(Known(BigRational.One), left))
          case _ => Left(Refusal.Transcendental(shown(e)))
        }
      case Log(argument) =>
        at(argument, work).flatMap {
          case Done(Known(q), left) if q == BigRational.One => Right(Done(Known(BigRational.Zero), left))
          case _ => Left(Refusal.Transcendental(shown(e)))
        }
      case other => Left(Refusal.Declined(other.getClass.getSimpleName))
    }

    private def literalValue(literal: Num): Either[Refusal, Value[A]] =
      if (Rational.isExact(literal.numerator, literal.denominator) &&
          Rational.isWhole(literal.numerator) && Rational.isWhole(literal.denominator))
        Right(Known(BigRational(BigInt(literal.numerator.toLong), BigInt(literal.denominator.toLong))))
      else Left(Refusal.InexactLiteral(literal.toString))

    private def fold(parts: Vector[Expr], e: Expr, work: Allowance)(
      op: (Value[A], Value[A], Expr, Allowance) => Answer
    ): Answer =
      parts.tail.foldLeft(at(parts.head, work)) { (before, part) =>
        for {
          a <- before
          b <- at(part, a.left)
          v <- op(a.value, b.value, e, b.left)
        } yield v
      }

    private def element(v: Value[A], e: Expr, work: Allowance): Counted[A] = v match {
      case Known(q) => ar.rationalWithin(q, e, work)
      case Element(a) => Right(Done(a, work))
      case PiTimes(_) => Left(Refusal.UnsupportedPi(shown(e)))
    }

    /** An operation on two elements, done only when the field they meet in is allowed. */
    private def both(a: Value[A], b: Value[A], e: Expr, work: Allowance)(op: (A, A, Allowance) => Counted[A]): Answer =
      for {
        x <- element(a, e, work)
        y <- element(b, e, x.left)
        order = ar.order(x.value, y.value)
        _ <- if (order > MaxOrder) Left(tooHigh(e, order)) else Right(())
        result <- op(x.value, y.value, y.left)
      } yield result.map(Element(_))

    /** A result whose size was estimated first, computed only when that is allowed. */
    private def sized[B](estimate: Long, e: Expr)(result: => Counted[B]): Counted[B] =
      if (estimate > Budget) Left(tooBig(e, estimate)) else result

    private def plus(p: BigRational, q: BigRational, e: Expr, work: Allowance): Counted[BigRational] =
      counted(e, work)(BigRational.sum(p, q, _))

    private def times(p: BigRational, q: BigRational, e: Expr, work: Allowance): Counted[BigRational] =
      counted(e, work)(BigRational.product(p, q, _))

    private def add(a: Value[A], b: Value[A], e: Expr, work: Allowance): Answer = (a, b) match {
      case (Known(p), Known(q)) => plus(p, q, e, work).map(_.map(Known(_)))
      case (PiTimes(p), PiTimes(q)) => plus(p, q, e, work).map(_.map(ofPi))
      case (Known(z), PiTimes(_)) if z.isZero => Right(Done(b, work))
      case (PiTimes(_), Known(z)) if z.isZero => Right(Done(a, work))
      case _ => both(a, b, e, work)(ar.plusWithin(_, _, e, _))
    }

    /** `q` times pi, which is the rational zero when `q` is. */
    private def ofPi(q: BigRational): Value[A] = if (q.isZero) Known(q) else PiTimes(q)

    private def negate(v: Value[A], e: Expr, work: Allowance): Answer = v match {
      case Known(q) => Right(Done(Known(-q), work))
      case PiTimes(q) => Right(Done(PiTimes(-q), work))
      case Element(a) => ar.negatedWithin(a, e, work).map(_.map(Element(_)))
    }

    private def multiply(a: Value[A], b: Value[A], e: Expr, work: Allowance): Answer = (a, b) match {
      case (Known(p), Known(q)) => sized(p.bits + q.bits, e)(times(p, q, e, work)).map(_.map(Known(_)))
      case (Known(p), PiTimes(q)) => times(p, q, e, work).map(_.map(ofPi))
      case (PiTimes(p), Known(q)) => times(p, q, e, work).map(_.map(ofPi))
      case (PiTimes(_), _) | (_, PiTimes(_)) => Left(Refusal.UnsupportedPi(shown(e)))
      case _ =>
        both(a, b, e, work)((x, y, left) => sized(ar.bits(x) + ar.bits(y), e)(ar.timesWithin(x, y, e, left)))
    }

    private def divide(a: Value[A], b: Value[A], e: Expr, work: Allowance): Answer = b match {
      case Known(q) =>
        q.reciprocal.toRight(Refusal.DivisionByZero(shown(e))).flatMap(r => multiply(a, Known(r), e, work))
      case PiTimes(_) => Left(Refusal.UnsupportedPi(shown(e)))
      case Element(y) =>
        ar.inverseWithin(y, e, work).flatMap(i => multiply(a, Element(i.value), e, i.left))
    }

    private def power(base: Value[A], exponent: Value[A], e: Expr, work: Allowance): Answer =
      exponent match {
        case Known(n) if n.isWhole =>
          val k = n.numerator
          base match {
            case _ if k == 0 => Right(Done(Known(BigRational.One), work))
            case PiTimes(_) if k == 1 => Right(Done(base, work))
            case PiTimes(_) => Left(Refusal.UnsupportedPi(shown(e)))
            case Known(q) if q.isZero && k < 0 => Left(Refusal.DivisionByZero(shown(e)))
            // Zero, one and minus one do not grow, whatever the exponent, which the estimate cannot see.
            case Known(q) if q.isWhole && q.numerator.abs <= 1 =>
              Right(Done(Known(if (k.testBit(0)) q else q * q), work))
            case _ =>
              val size = base match {
                case Known(q) => q.bits
                case Element(a) => ar.bits(a)
                case PiTimes(_) => 0L
              }
              val estimate = BigInt(size) * k.abs
              if (estimate > Budget) Left(tooBig(e, estimate.min(Long.MaxValue).toLong))
              else {
                val positive = repeated(base, k.abs.toLong, e, work)
                if (k > 0) positive
                else positive.flatMap(p => divide(Known(BigRational.One), p.value, e, p.left))
              }
          }
        case Known(_) | PiTimes(_) | Element(_) => Left(Refusal.NonIntegerExponent(shown(e)))
      }

    private def repeated(base: Value[A], k: Long, e: Expr, work: Allowance): Answer =
      if (k == 1) Right(Done(base, work))
      else
        for {
          half <- repeated(base, k / 2, e, work)
          square <- multiply(half.value, half.value, e, half.left)
          v <- if (k % 2 == 0) Right(square) else multiply(square.value, base, e, square.left)
        } yield v

    /**
     * `cos(pi q)`: one of Niven's five rational values when `q` has denominator one, two or three,
     * and otherwise `(w^a + w^-a) / 2` with `w` of order `2b` for `q = a / b`.
     */
    private def cosine(x: Value[A], e: Expr, work: Allowance): Answer = x match {
      case Known(q) if q.isZero => Right(Done(Known(BigRational.One), work))
      case PiTimes(q) =>
        val order = q.denominator * 2
        if (order > MaxOrder) Left(tooHigh(e, order.min(Long.MaxValue).toLong))
        else
          for {
            // `cos(pi q)` has period two in `q`, and whole turns share no factor with the denominator.
            turn <- counted(e, work)(
              _.buy(Allowance.quotient(Allowance.words(q.numerator), 1))(q.numerator.mod(order).toInt)
            )
            value <- Niven.get((turn.value, q.denominator.toInt)) match {
              case Some(known) => Right(Done(Known(known), turn.left))
              case None => halfSum(order.toInt, turn.value, e, turn.left)
            }
          } yield value
      case _ => Left(Refusal.Transcendental(shown(e)))
    }

    /** `(w^a + w^-a) / 2`, `w` of the given order. */
    private def halfSum(order: Int, a: Int, e: Expr, work: Allowance): Answer =
      for {
        up <- ar.unityWithin(order, a, e, work)
        down <- ar.unityWithin(order, -a, e, up.left)
        half <- ar.rationalWithin(BigRational(1, 2), e, down.left)
        sum <- ar.plusWithin(up.value, down.value, e, half.left)
        cosine <- ar.timesWithin(sum.value, half.value, e, sum.left)
      } yield cosine.map(Element(_))

    /** `sin(pi q) = cos(pi (q - 1/2))`, so the field and Niven's values serve both. */
    private def sine(x: Value[A], e: Expr, work: Allowance): Answer = x match {
      case Known(q) if q.isZero => Right(Done(Known(BigRational.Zero), work))
      case PiTimes(q) =>
        plus(q, BigRational(-1, 2), e, work).flatMap(shifted => cosine(PiTimes(shifted.value), e, shifted.left))
      case _ => Left(Refusal.Transcendental(shown(e)))
    }
  }
}
