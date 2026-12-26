package garden.xeno.symbolum

/**
 * The work an evaluation may do, and how much of it is done.
 *
 * The work is counted as it is done: an operation on integers says what it costs from the sizes of the
 * integers it is about to work on, takes that much from here, and only then is carried out. So a limit
 * needs no proof that some estimate bounds a computation: what is past the limit is not reached, what
 * is under it is never refused, and nothing is computed only to find out what it would cost.
 *
 * It is a value. An operation is handed one and hands back what is left, so that two operands, or the
 * thirty terms of a sum, draw on the same allowance.
 *
 * == The unit ==
 *
 * A step is the product of two machine words inside a longer product, 0.18 nanoseconds on the machine
 * the prices below were taken on. They are fitted to the time of each operation of `BigInteger` on
 * integers of 1 to 32 768 words, on a CI runner under Java 21 on 2026-12-25, and there each is between
 * 0.7 and 1.8 times what it stands for, with one exception: the remainder of two integers of 32 words is
 * charged four times over. `Exact.MaxWork` says what that makes of whole evaluations.
 *
 * @param limit
 *   the steps that may be taken in all
 * @param spent
 *   the steps taken so far
 */
private[symbolum] final case class Allowance(limit: Long, spent: Long = 0L) {

  import Allowance.{Counted, Done}

  /**
   * This allowance with `steps` more taken from it, or, when that passes the limit, the number of steps
   * it would have come to.
   *
   * No sum here overflows. A charge is for one pass over at most a few thousand integers, or for one
   * operation on two integers of any size the JVM can hold, which is at most `2^60`; and what is spent
   * is under the limit.
   */
  def spend(steps: Long): Either[Long, Allowance] =
    if (steps > limit - spent) Left(spent + steps) else Right(copy(spent = spent + steps))

  /** `result`, computed when its `steps` may be taken. */
  def buy[A](steps: Long)(result: => A): Counted[A] = spend(steps).map(Done(result, _))
}

private[symbolum] object Allowance {

  /** What an operation computed and what is left after it. */
  final case class Done[+A](value: A, left: Allowance) {
    def map[B](f: A => B): Done[B] = Done(f(value), left)
  }

  /** What an operation gives, or the steps it would have come to when that passes the limit. */
  type Counted[+A] = Either[Long, Done[A]]

  /** `f` on every element, each given what the ones after it left, and the pass over them charged first. */
  def each[A, B](all: Vector[A], work: Allowance)(f: (A, Allowance) => Counted[B]): Counted[Vector[B]] = {
    @annotation.tailrec
    def from(i: Int, done: List[B], left: Allowance): Counted[Vector[B]] =
      if (i < 0) Right(Done(done.toVector, left))
      else
        f(all(i), left) match {
          case Left(steps) => Left(steps)
          case Right(next) => from(i - 1, next.value :: done, next.left)
        }
    work.spend(pass(all.length)).flatMap(from(all.length - 1, Nil, _))
  }

  /**
   * The steps of going over `n` coefficients once, whatever is done to them. Most of the coefficients of a
   * closed form over a field of high degree are zero, and then this is all its operations cost.
   */
  def pass(n: Int): Long = Call * n

  /** The result of an operation nobody limits: at `2^61` steps it would have run for years. */
  def unlimited[A](operation: Allowance => Counted[A]): A =
    operation(Allowance(1L << 61)) match {
      case Right(done) => done.value
      case Left(steps) => throw new ArithmeticException(s"an operation of $steps steps")
    }

  /** The machine words of thirty-two bits an integer takes. */
  def words(n: BigInt): Long = n.bitLength.toLong / 32 + 1

  /** What any operation on two integers costs before their size matters: the objects it makes. */
  private val Call = 100L

  /** The steps of a visit to one node of an expression, whatever it holds. */
  val Visit: Long = 5 * Call

  /** The steps of a product of integers of `a` and `b` words, and of adding it to another of its length. */
  def product(a: Long, b: Long): Long = {
    val (short, long) = (math.min(a, b), math.max(a, b))
    Call + 8 * long + multiplied(short, long)
  }

  /** `long` a block of `short` at a time. */
  private def blocks(short: Long, long: Long): Long = if (short < Karatsuba) short * long else square(short) / short * long

  /**
   * What `BigInteger` does with a short factor and a long one, which is not a block of the long one at a time: it cuts
   * both in three by the length of the long one, and where the short one ends in the first third that is four products.
   */
  private def multiplied(short: Long, long: Long): Long =
    if (short < Karatsuba || long < 3 * Karatsuba) blocks(short, long)
    else {
      val third = (long + 2) / 3
      if (short > 2 * third) 5 * multiplied(third, third) + 120 * long
      else 4 * multiplied(math.min(short, third), third) + (if (short > third) 120 else 40) * long
    }

  /** From this many words up, `BigInteger` no longer multiplies every word by every word. */
  private val Karatsuba = 80L

  /** A product of two integers of `n` words each: three of half the length, and later five of a third. */
  private def square(n: Long): Long =
    if (n < Karatsuba) n * n
    else if (n < 3 * Karatsuba) 3 * square((n + 1) / 2) + 40 * n
    else 5 * square((n + 2) / 3) + 120 * n

  /** The steps of dividing an integer of `a` words by one of `b`. */
  def quotient(a: Long, b: Long): Long = {
    val q = a - b + 1
    if (q < 1) Call
    else if (math.min(q, b) < Karatsuba) Call + 30 * q + 9 * q * b
    // Each block of the quotient is added to all of it that is there.
    else Call + 30 * q + 4 * (Call + 8 * math.max(q, b) + blocks(math.min(q, b), math.max(q, b))) + 5 * (q / b) * a
  }

  /** The steps of `BigInteger.gcd` on integers of `n` words: a pass over both for every bit or two. */
  private def subtractions(n: Long): Long = 1400 * n + 52 * n * n

  /** `n / g`, for a positive `g` that divides it. The powers of two are shifted out and not divided by. */
  def exact(n: BigInt, g: BigInt, work: Allowance): Counted[BigInt] =
    if (g == 1) Right(Done(n, work))
    else if (small(n)) work.buy(Call)(n / g)
    else {
      val (twos, divisor) = (g.lowestSetBit, odd(g))
      val length = words(n) - twos / 32
      if (divisor == 1) work.buy(Call + words(n))(n >> twos)
      else work.buy(10 * words(n) + quotient(length, words(divisor)))((n >> twos) / divisor)
    }

  /**
   * The greatest common divisor of two integers, not both zero.
   *
   * What it costs is not in the sizes of the two. `BigInteger` divides when one is longer than the
   * other and then subtracts and shifts, a pass over both for every bit or two, unless what they have
   * in common ends it early: for `3^k` and `3^(k-1)` that is a division, and for `3^k` and `3^k + 2` it
   * is everything. So this is Euclid's algorithm for as long as the divisions cost little beside the
   * subtractions, each counted by itself, and only what is left after them is charged as if it had
   * nothing in common.
   *
   * The powers of two go first. `BigInteger` divides before it drops them, and `3^k` by `2^k` then has a
   * remainder as long as `2^k`, from which it subtracts one until nothing is left.
   */
  def commonDivisor(a: BigInt, b: BigInt, work: Allowance): Counted[BigInt] =
    if (a.signum == 0 || b.signum == 0) Right(Done((a + b).abs, work))
    else if (small(a) && small(b)) work.buy(2 * Call)(a.gcd(b))
    else {
      val twos = math.min(a.lowestSetBit, b.lowestSetBit)
      work.spend(10 * (words(a) + words(b))).flatMap { left =>
        val (x, y) = (odd(a), odd(b))
        val (long, short) = if (x < y) (y, x) else (x, y)
        val (m, n) = (words(long), words(short))
        dividing(long, short, quotient(m, n) + subtractions(n) / 8, left).map(_.map(_ << twos))
      }
    }

  /** The common divisor of two odd integers, the first at least the second, by divisions up to `most` steps of them. */
  @annotation.tailrec
  private def dividing(x: BigInt, y: BigInt, most: Long, work: Allowance): Counted[BigInt] = {
    val (m, n) = (words(x), words(y))
    val division = quotient(m, n)
    if (y == 1) Right(Done(y, work))
    else if (small(x)) work.buy(2 * Call)(x.gcd(y))
    else if (division > most) work.buy((if (m - n >= 2) division else 0L) + subtractions(n + 1))(x.gcd(y))
    else
      work.spend(division) match {
        case Left(steps) => Left(steps)
        case Right(left) =>
          val rest = x % y
          if (rest.signum == 0) Right(Done(y, left)) else dividing(y, odd(rest), most - division, left)
      }
  }

  /** An integer that `BigInt` holds in one `Long`. */
  private def small(n: BigInt): Boolean = n.bitLength < 63

  /** An integer that is not zero, positive and without the zero bits it ends in. */
  private def odd(n: BigInt): BigInt = n.abs >> n.lowestSetBit
}
