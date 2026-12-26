package garden.xeno.symbolum

import java.nio.file.Files
import scala.jdk.CollectionConverters.*

import org.scalacheck.{Gen, Prop, Test}
import org.scalacheck.rng.Seed
import org.scalatest.{BeforeAndAfterAllConfigMap, ConfigMap}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import org.scalatestplus.scalacheck.Checkers

import garden.xeno.symbolum.Dsl.*
import garden.xeno.symbolum.Exact.{Limit, Number, Refusal}

/**
 * The exact evaluator: what it answers, that its two arithmetics agree, and what it refuses.
 *
 * Three kinds of claim and each has its own instrument. A value that is a theorem, `cos(pi/5)`
 * being a root of `4c^2 - 2c - 1`, is asserted as that theorem. Agreement with the double evaluator
 * and between the field and the residues is a property over generated expressions, because the
 * defect it guards against is a wrong case in a traversal and a handful of examples would not
 * reach most of them. The refusals are one example each, since each names one reason.
 */
class ExactSpec extends AnyFlatSpec with Matchers with Checkers with BeforeAndAfterAllConfigMap {

  private val x = Var("x")
  private val y = Var("y")

  private def q(n: BigInt, d: BigInt = 1): BigRational = BigRational(n, d)
  private def at(e: Expr, point: (String, BigRational)*): Either[Refusal, Number] = Exact.value(e, point.toMap)
  private def rational(v: BigRational): Either[Refusal, Number] = Right(Number.Rational(v))

  /* ------------------------------------------------------------------------ values */

  "Rational arithmetic" should "be exact where doubles are not" in {
    // `2^60 + 1` is not a double; the sum below is one more than a power of two at every size.
    at(x * x + Num(1), "x" -> q(BigInt(2).pow(30))) shouldBe rational(q(BigInt(2).pow(60) + 1))
    at(Num(1, 3) + Num(1, 6)) shouldBe rational(q(1, 2))
    at(Pow(x, Num(-2)), "x" -> q(2, 3)) shouldBe rational(q(9, 4))
    at(x / y, "x" -> q(1), "y" -> q(3)) shouldBe rational(q(1, 3))
  }

  "A cosine at a rational multiple of pi" should "take Niven's rational values without a field" in {
    at(cos(pi)) shouldBe rational(q(-1))
    at(cos(pi / 2)) shouldBe rational(q(0))
    at(cos(pi / 3)) shouldBe rational(q(1, 2))
    at(cos(pi * Num(2, 3))) shouldBe rational(q(-1, 2))
    at(sin(pi / 6)) shouldBe rational(q(1, 2))
    at(cos(x * pi), "x" -> q(BigInt(2).pow(90) + 1)) shouldBe rational(q(-1))
  }

  it should "be irrational where it is, and exact in what it satisfies" in {
    // `cos(pi/4)` is `sqrt(2)/2`: irrational, and its square is one half exactly.
    at(cos(pi / 4)) match {
      case Right(Number.Irrational(_)) => succeed
      case other => fail(s"expected an irrational value, got $other")
    }
    at(Pow(cos(pi / 4), Num(2))) shouldBe rational(q(1, 2))

    // `cos(pi/5)` is the golden ratio over two, the root of `4c^2 - 2c - 1`.
    val c = cos(pi / 5)
    at(Num(4) * c * c - Num(2) * c - Num(1)) shouldBe rational(q(0))

    // `tan(pi/8) = sqrt(2) - 1`, so `tan^2 + 2 tan` is one: a quotient of field elements.
    val t = tan(pi / 8)
    at(t * t + Num(2) * t) shouldBe rational(q(1))
  }

  "An inverse in a large field" should "come back on the samples the properties below used to hang on" in {
    // Three samples these generators drew, from `Seed(14)`, `Seed(2)` and `Seed(0)` at 105, 239 and 180:
    // an inverse at order 176, 560 and 840, of a divisor of 14, 13 and 7 bits. On the evaluator as it was
    // until 2026-12-25 they took 240, 319 and 118 seconds of CPU on a CI runner, at f30553a3, inside
    // `Cyclotomic.inverse`, whose remainders reach 29 314, 10 141 and 6 935 bits there.
    //
    // They are not the dearest these generators draw. Six CI runs of this suite of seventy-five had cost
    // from 50 to 113 minutes or been cancelled by then, none had printed a seed, and that they hung in a
    // sample of this kind is an inference: the cost of that evaluator grows with the size its remainders
    // reach, which can be computed without it, and over three million samples it puts 292 runs of 3 000
    // above 50 minutes. One computed at 3 021 seconds, `Seed(340)` at 316, was run and took 2 644.
    //
    // What is asserted is the equation that defines an inverse, and a field has only one.
    val first = cos(pi * Num(-8, 11)) * Num(-1) - (x - cos(pi * Num(9, 8)))
    at(Pow(first, Num(-2)) * Pow(first, Num(2)), "x" -> q(-50)) shouldBe rational(q(1))

    val second = cos(pi * Num(-11, 10)) * y / (cos(pi * Num(11, 8)) - cos(pi * Num(-1, 7)))
    val over = (y + Num(-1)) - (y + x)
    at(over / second * second - over, "x" -> q(-13, 3), "y" -> q(-25, 3)) shouldBe rational(q(0))

    val third = cos(pi * Num(10, 7)) - (cos(pi * Num(5, 12)) + cos(pi * Num(1, 5)))
    val upper = Num(-2) / Num(-1) - (x - cos(pi * Num(-3, 5)))
    at(upper / third * third - upper, "x" -> q(-9)) shouldBe rational(q(0))
  }

  it should "come back when it is cheap, whatever its field and its numbers look like" in {
    // Orders 514, 1024 and 254, about a millisecond each. On 2026-12-25 an estimate of the work, made from
    // the degree of the field and the size of the operand, was asked before an inverse, and it refused the
    // three of them, the first at three hundred times the steps it takes: the first assertion failed at
    // bbe9afd7 on `Left(TooLarge("1/cos(pi/257)", 2215116800)) was not equal to Right(Rational(1))`.
    val (c, t) = (cos(pi / 257), cos(pi / 512))
    at(Num(1) / c * c) shouldBe rational(q(1))
    at(tan(pi / 512) * t - sin(pi / 512)) shouldBe rational(q(0))
    at(Num(1) / (Num(1e9) * cos(pi / 127)) * cos(pi / 127)) shouldBe rational(q(1, 1000000000))
  }

  "A product and a sum" should "come back when they are cheap, however long one number in them is" in {
    // The estimates of that day took the longest number for every coefficient, and every denominator for
    // as long as its numerator. The first assertion failed at bbe9afd7 on `TooLarge("x * cos(pi/5)",
    // 7502400192)`. `4c^2 - 2c = 1` for `c = cos(pi/5)`.
    val long = q(BigInt(2).pow(200000) + 5)
    val c = cos(pi / 5)
    at(x * c * (Num(4) * c - Num(2)), "x" -> long) shouldBe rational(long)
    at(x + y, "x" -> q(1, BigInt(2).pow(600000)), "y" -> q(1, BigInt(2).pow(599999))) shouldBe
      rational(q(3, BigInt(2).pow(600000)))
  }

  /* ------------------------------------------------------------------------ properties */

  /**
   * Expressions over `x` and `y` in the fragment: the four operations, small whole powers, and
   * cosines at multiples of pi with denominators up to twelve, so that both Niven's values and
   * fields of several orders are reached.
   */
  private def expressions(depth: Int): Gen[Expr] =
    if (depth == 0)
      Gen.oneOf(
        Gen.oneOf(x, y),
        Gen.choose(-5, 5).map(n => Num(n.toDouble)),
        for { a <- Gen.choose(-12, 12); b <- Gen.choose(1, 12) } yield cos(pi * Num(a.toDouble, b.toDouble))
      )
    else
      Gen.frequency(
        1 -> expressions(0),
        2 -> Gen.zip(expressions(depth - 1), expressions(depth - 1)).map { case (a, b) => a + b },
        2 -> Gen.zip(expressions(depth - 1), expressions(depth - 1)).map { case (a, b) => a - b },
        3 -> Gen.zip(expressions(depth - 1), expressions(depth - 1)).map { case (a, b) => a * b },
        1 -> Gen.zip(expressions(depth - 1), expressions(depth - 1)).map { case (a, b) => a / b },
        1 -> Gen.zip(expressions(depth - 1), Gen.choose(-2, 3)).map { case (a, k) => Pow(a, Num(k.toDouble)) }
      )

  private val points: Gen[Map[String, BigRational]] =
    for {
      a <- Gen.choose(-50, 50)
      b <- Gen.choose(1, 7)
      c <- Gen.choose(-50, 50)
      d <- Gen.choose(1, 7)
    } yield Map("x" -> q(a, b), "y" -> q(c, d))

  /**
   * Five hundred, and the measurement behind it is the run time: on 2026-12-08 the two properties
   * below took 6.6 and 1.3 seconds at this count on a laptop running a load average near twenty.
   * The counts each property asserts at its end are what say the samples exercised both kinds of
   * value; more samples buy depth of combination rather than coverage of cases.
   */
  private val Samples = 500

  /** The seed every property starts from when a run is asked to repeat another's, or nothing. */
  private var repeated: Option[Seed] = None

  override def beforeAll(arguments: ConfigMap): Unit =
    repeated = arguments.getOptional[String]("seed").map(Seed.fromBase64(_).get)

  /**
   * A property over [[Samples]] generated expressions and points, its seed printed before the first.
   *
   * Before and not after, and to the standard output and not through the reporter, because the run a
   * seed is wanted from is one that was killed inside a sample: six of the seventy-five CI runs this
   * suite had by 2026-12-22 cost from 50 to 113 minutes or were cancelled, and none could be repeated,
   * since nothing had said what it was drawing. The line printed is the command that draws the same
   * samples in the same order.
   */
  private def sampled(property: String)(holds: (Expr, Map[String, BigRational]) => Unit): Unit = {
    val seed = repeated.getOrElse(Seed.random())
    println(
      s"ExactSpec draws '$property' from seed ${seed.toBase64}; to draw it again: " +
        s"""tools/sbt "core/testOnly garden.xeno.symbolum.ExactSpec -- -Dseed=${seed.toBase64}""""
    )
    check(
      Prop.forAllNoShrink(expressions(3), points) { (e, point) =>
        holds(e, point)
        true
      },
      Test.Parameters.default.withMinSuccessfulTests(Samples).withInitialSeed(seed)
    )
  }

  "The exact value" should "agree with the double evaluator wherever both answer" in {
    var compared = 0
    sampled("the exact value") { (e, point) =>
      Exact.value(e, point) match {
        case Right(Number.Rational(v)) =>
          compared += 1
          val double =
            try Some(e.eval(point.view.mapValues(r => r.numerator.toDouble / r.denominator.toDouble).toMap + ("pi" -> math.Pi)))
            catch { case _: ArithmeticException | _: ExpressionError => None }
          double.filter(_.isFinite).foreach { d =>
            val exact = v.numerator.toDouble / v.denominator.toDouble
            // A relative bound loose enough for a depth-three double computation and tight enough
            // that a wrong case in the traversal, a sign or a missing factor, cannot pass it.
            math.abs(d - exact) should be <= 1e-6 * math.max(1.0, math.abs(exact))
          }
        case _ => ()
      }
    }
    // What would make this empty is a generator whose expressions all refuse, and then every
    // sample passes by comparing nothing. So the comparisons are counted.
    compared should be >= Samples / 4
  }

  "The residue" should "be the exact value reduced modulo the prime" in {
    // The homomorphism the modular arithmetic claims to be. A disagreement here means the two
    // arithmetics answer different questions, and then neither residue nor field can stand in for
    // the other on a graphics card or anywhere else.
    val p = Exact.Modular.standard
    var rationals = 0
    var irrationals = 0
    sampled("the residue") { (e, point) =>
      (Exact.value(e, point), Exact.residue(e, point, p)) match {
        case (Right(Number.Rational(v)), Right(r)) =>
          rationals += 1
          p.rational(v, e) shouldBe Right(r)
        case (Right(Number.Irrational(c)), Right(r)) =>
          irrationals += 1
          p.image(c) shouldBe Right(r)
        case (Left(Refusal.DivisionByZero(_)), Right(_)) =>
          fail(s"the residue answered where the exact value is a division by zero: $e at $point")
        case _ => ()
      }
    }
    // Both halves of the claim have to be exercised: a run in which no value came out irrational
    // would say nothing about the roots of unity, which is the half that is not plain arithmetic.
    rationals should be >= Samples / 10
    irrationals should be >= Samples / 10
    info(s"rational $rationals, irrational $irrationals")
  }

  /* ------------------------------------------------------------------------ the work counted */

  private def steps(e: Expr, point: (String, BigRational)*): Long =
    Exact.counting(e, point.toMap).fold(why => fail(s"no value for $e: $why"), _.left.spent)

  "A value" should "be written one way, so that equality is of the numbers" in {
    // The counted operations build their fractions without the constructor that puts them in lowest terms.
    // While they were being written `1/cos(pi/257)` came out over a negative denominator: the right number,
    // equal to nothing else.
    def written(c: BigRational): Unit = {
      c.denominator.signum shouldBe 1
      c.numerator.gcd(c.denominator) shouldBe BigInt(1)
    }
    def all(v: Number): Unit = v match {
      case Number.Rational(c) => written(c)
      case Number.Irrational(a) => a.coefficients.foreach(written)
    }
    at(Num(1) / cos(pi / 257)).foreach(all)
    sampled("the representation")((e, point) => Exact.value(e, point).foreach(all))
  }

  "The work an evaluation is allowed" should "be what it takes, and a step less is a refusal" in {
    // What a limit on counted work promises and one on an estimate cannot: at the count there is the
    // value, one step below there is none, and the refusal says both numbers.
    var refused = 0
    sampled("the allowance") { (e, point) =>
      Exact.counting(e, point).foreach { done =>
        val taken = done.left.spent
        Exact.value(e, point, work = taken) shouldBe Right(done.value)
        refused += 1
        Exact.value(e, point, work = taken - 1) match {
          case Left(Refusal.TooLarge(_, reached, limit)) => (reached, limit) shouldBe (taken, Limit.Work(taken - 1))
          case other => fail(s"a value past its allowance: $e at $point gave $other")
        }
      }
    }
    // A run where nothing had a value would have refused nothing.
    refused should be >= Samples / 2
  }

  it should "be the same on every machine" in {
    // Pinned, because the limit is only as fair as the count is: a value refused on one machine and given
    // on another would be worse than a slow one. The count is made of the sizes of integers, so these move
    // when the arithmetic or its prices do, and then what `MaxWork` says it measured is to be measured
    // again.
    steps(Num(1) / cos(pi / 257)) shouldBe 6178088L
    steps(Num(1) / (cos(pi * Num(10, 7)) - cos(pi * Num(5, 12)) - cos(pi / 5))) shouldBe 44672439L
    steps(x * cos(pi / 5), "x" -> q(BigInt(2).pow(200000) + 5)) shouldBe 368737L
    steps(x + y, "x" -> q(1, BigInt(3).pow(1000)), "y" -> q(1, BigInt(5).pow(1000))) shouldBe 232347L
  }

  it should "be charged for a visit that finds nothing to do" in {
    // Doubled twenty-four times these are twenty-four nodes in memory and sixteen million visits, of which the
    // work allowed pays for thirty thousand. Adding zero to zero was free until this was asked, and the first
    // of these was then a value after sixteen million.
    def doubled(e: Expr): Expr = (0 until 24).foldLeft(e)((sum, _) => sum + sum)
    val allowed = 1L << 24
    Vector(Num(0), x, cos(pi), Num(0) * cos(pi / 5)).foreach { e =>
      val (sum, point) = (doubled(e), Map("x" -> q(0)))
      Exact.value(sum, point, work = allowed).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
      Exact.residue(sum, point, Exact.Modular.standard, work = allowed).left.map(_.getClass.getSimpleName) shouldBe
        Left("TooLarge")
    }
  }

  it should "not be exceeded by saying so" in {
    // Sixteen doublings are sixty-five thousand parts to write out, and forty are more than there is memory for.
    val shared = (0 until 16).foldLeft[Expr](Num(0))((sum, _) => Add(Vector(sum, sum)))
    Exact.value(shared, Map.empty, work = 1L) shouldBe
      Left(Refusal.TooLarge("an expression of more than 1000 parts, Add at its head", Allowance.Visit, Limit.Work(1L)))
  }

  it should "be one allowance for the whole expression" in {
    // Thirty inverses, none of which takes a tenth of it. Before 2026-12-25 a limit was on one operation
    // and an expression could spend it as many times as it had terms.
    def dear(i: Int): Expr = Num(1) / (Num(i.toDouble) + x * cos(pi / 11) + cos(pi / 4))
    val each = (0 until 30).map(i => steps(dear(i), "x" -> q(-50, 7)))
    val allowed = each.max * 10
    (0 until 30).foreach(i => Exact.value(dear(i), Map("x" -> q(-50, 7)), work = allowed).isRight shouldBe true)
    Exact.value((0 until 30).map(dear).reduce(_ + _), Map("x" -> q(-50, 7)), work = allowed) match {
      case Left(Refusal.TooLarge(_, reached, Limit.Work(`allowed`))) => reached should be > allowed
      case other => fail(s"thirty inverses were given for the work of ten: $other")
    }
  }

  /* ------------------------------------------------------------------------ refusals */

  "The evaluator" should "refuse by name what is outside the fragment" in {
    at(cos(Num(1))) shouldBe Left(Refusal.Transcendental("cos(1)"))
    at(exp(x), "x" -> q(1)).left.map(_.getClass.getSimpleName) shouldBe Left("Transcendental")
    at(exp(x), "x" -> q(0)) shouldBe rational(q(1))
    at(Pow(x, Num(1, 2)), "x" -> q(4)).left.map(_.getClass.getSimpleName) shouldBe Left("NonIntegerExponent")
    at(Num(0.1)).left.map(_.getClass.getSimpleName) shouldBe Left("InexactLiteral")
    at(x / (x - x), "x" -> q(3)).left.map(_.getClass.getSimpleName) shouldBe Left("DivisionByZero")
    at(pi).left.map(_.getClass.getSimpleName) shouldBe Left("UnsupportedPi")
    at(cos(pi * pi)).left.map(_.getClass.getSimpleName) shouldBe Left("UnsupportedPi")
    at(x) shouldBe Left(Refusal.Unbound("x"))
    at(Derivative(x * x, "x"), "x" -> q(1)) shouldBe Left(Refusal.Declined("Derivative"))
  }

  /** Two rationals over denominators of a million bits, a prime apart from each other. */
  private val Coprime: (Expr, Expr) = (Pow(Num(1, 31), Num(209000)), Pow(Num(1, 127), Num(149000)))

  it should "refuse a size it cannot afford before attempting it" in {
    // Two to the billion would be a hundred and twenty-five megabytes; refused in no time.
    at(Pow(Num(2), Num(1e9))).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
    at(cos(pi / Num(1e6))).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
    // Each of these two fits. Their sum is over the product of the denominators, which have nothing in
    // common, and finding that out is more than 5e10 steps.
    at(Coprime._1).isRight && at(Coprime._2).isRight shouldBe true
    at(Coprime._1 + Coprime._2).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
  }

  it should "say which limit was reached, and what it allows" in {
    // Less work than by default, which the sum would take a second to go through.
    val allowed = 1L << 28
    def limit(e: Expr): Limit = Exact.value(e, Map.empty, work = allowed) match {
      case Left(Refusal.TooLarge(_, reached, limit)) => reached should be > limit.allowed; limit
      case other => fail(s"expected a limit, got $other")
    }
    limit(Pow(Num(2), Num(1e9))) shouldBe Limit.Size(Exact.Budget)
    limit(cos(pi / Num(1e6))) shouldBe Limit.Order(Exact.MaxOrder.toLong)
    limit(cos(pi / 7) * cos(pi / 11) * cos(pi / 13)) shouldBe Limit.Order(Exact.MaxOrder.toLong)
    limit(Coprime._1 + Coprime._2) shouldBe Limit.Work(allowed)
  }

  it should "not take a power that cannot grow for one that does" in {
    // `(-1)^n` is how a closed form writes a parity, and at `n = 2^80 + 5` it was refused as a number of
    // `2^80` bits until 2026-12-25.
    val n = q(BigInt(2).pow(80) + 5)
    at(Pow(Num(-1), x), "x" -> n) shouldBe rational(q(-1))
    at(Pow(Num(-1), -x), "x" -> (n + q(1))) shouldBe rational(q(1))
    at(Pow(Num(1), x), "x" -> n) shouldBe rational(q(1))
    at(Pow(y, x), "x" -> n, "y" -> q(0)) shouldBe rational(q(0))
    at(Pow(y, -x), "x" -> n, "y" -> q(0)).left.map(_.getClass.getSimpleName) shouldBe Left("DivisionByZero")
  }

  it should "stop an inverse at its work, which no operand shows" in {
    // Fifty-two bits in the operand and order 770 for the field, so `Budget` and `MaxOrder` have nothing
    // to say; the inverse has twenty-five times those bits and takes 4.9e10 steps, five to nine seconds on a CI
    // runner.
    val divisor = x * cos(pi / Num(7)) + y * cos(pi / Num(11)) + cos(pi / Num(5))
    val at770 = Map("x" -> q(BigInt(2).pow(43) + 1, 3), "y" -> q(BigInt(2).pow(44) + 1, 5))
    Exact.value(divisor, at770, work = 1L << 28).isRight shouldBe true
    Exact.value(Num(1) / divisor, at770, work = 1L << 28).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
  }

  "The residue" should "refuse what the prime cannot represent, rather than answer it" in {
    val p = Exact.Modular.standard
    // `p - 1 = 15 * 2^27` has no factor seven, so `cos(pi/7)`, of order fourteen, has no image.
    Exact.residue(cos(pi / 7), Map.empty, p) shouldBe Left(Refusal.NoRootOfUnity(14, p.modulus))
    // A divisor that is a multiple of `p` vanishes there and is not a division by zero.
    Exact.residue(Num(1) / x, Map("x" -> BigRational(p.modulus)), p).left.map(_.getClass.getSimpleName) shouldBe
      Left("VanishesModulo")
  }

  /* ------------------------------------------------------------------------ the census */

  /** The node types there are, read off the module's own sources. */
  private def declared: Vector[String] =
    Files
      .list(PreciseSpec.sources)
      .iterator
      .asScala
      .toVector
      .filter(path => path.getFileName.toString.endsWith(".scala"))
      .filter(path => PreciseSpec.extendsExpr(Files.readString(path)))
      .map(path => path.getFileName.toString.stripSuffix(".scala"))
      .sorted

  "Every node type this module defines" should "be evaluated or be named as declined" in {
    // The same guard `PreciseSpec` keeps over that evaluator: the catch-all refuses with
    // `Declined`, which is safe and silent, so a node added later fails here until it is placed.
    declared should not be empty
    declared shouldBe (Exact.Handled ++ Exact.Declined).sorted
  }

  it should "take from the allowance, and more for longer operands" in {
    // Work nobody paid for was found by reading four times on 2026-12-25 and the day after, each time in one
    // more node, so this asks all of them. A node type added later fails here until it has an example.
    //
    // It says that work is charged and not that the charge is right. That was measured, by spending a whole
    // allowance on one shape after another, and `Exact.MaxWork` has the figures.
    val (c, d) = (cos(pi / 5), cos(pi / 512))
    val (u, v, n, w) = (Var("u"), Var("v"), Var("n"), Var("w"))
    val short = Map("x" -> q(1, 3), "y" -> q(1, 5), "n" -> q(3))
    val (threes, fives, twos) = (BigInt(3).pow(1000), BigInt(5).pow(1000), BigInt(2).pow(4000))
    val point = short ++ Map("u" -> q(1, threes), "v" -> q(1, fives), "w" -> q(twos + 1))

    /** A node over short operands and the same node over long ones: rationals, field elements, one of each. */
    def binary(node: (Expr, Expr) => Expr): Vector[(Expr, Expr)] =
      Vector(node(x, y) -> node(u, v), node(c, c) -> node(d, d), node(x, c) -> node(u, c))
    val computing: Map[String, Vector[(Expr, Expr)]] = Map(
      "Add" -> binary((a, b) => Add(Vector(a, b))),
      "Sub" -> binary((a, b) => Sub(Vector(a, b))),
      "Mul" -> binary((a, b) => Mul(Vector(a, b))),
      "Div" -> binary((a, b) => Div(Vector(a, b))),
      "Pow" -> Vector(x -> u, c -> d).flatMap((a, b) => Vector(3, -1).map(k => Pow(a, Num(k)) -> Pow(b, Num(k)))),
      // A rational is negated by its sign alone, whatever its length.
      "Neg" -> Vector(Neg(c) -> Neg(d)),
      "Cos" -> Vector(c -> d, Cos(n * pi) -> Cos(w * pi)),
      "Sin" -> Vector(Sin(pi / 5) -> Sin(pi / 512)),
      "Tan" -> Vector(Tan(pi / 5) -> Tan(pi / 512))
    )
    // These find their value or their refusal in the visit.
    val visited: Map[String, Expr] = Map(
      "Num" -> Num(3),
      "Var" -> x,
      "Exp" -> Exp(Num(0)),
      "Log" -> Log(Num(1)),
      "Derivative" -> Derivative(x, "x"),
      "Integral" -> Integral(x, "x")
    )
    (computing.keySet ++ visited.keySet).toVector.sorted shouldBe declared

    val prime = Exact.Modular.standard
    val refused = Left(Refusal.TooLarge("", Allowance.Visit, Limit.Work(0L)))
    def unnamed(answer: Either[Refusal, Any]): Either[Refusal, Any] = answer.left.map {
      case large: Refusal.TooLarge => large.copy(expression = "")
      case other => other
    }
    (visited.values ++ computing.values.flatten.map(_._1)).foreach { e =>
      withClue(s"$e with no work allowed: ") {
        unnamed(Exact.value(e, point, work = 0L)) shouldBe refused
        unnamed(Exact.residue(e, point, prime, work = 0L)) shouldBe refused
      }
    }
    // What a node takes beside what its operands do.
    def own[A](in: Exact.Arithmetic[A])(e: Expr): Long = {
      def all(e: Expr): Long = Exact.steps(in, e, point).fold(why => fail(s"$e: $why"), identity)
      all(e) - Symbols.children(e).map(all).sum
    }
    for ((few, many) <- computing.values.flatten) withClue(s"$few and $many: ") {
      own(Exact.Field)(few) should be >= Allowance.Visit + Allowance.product(1, 1)
      own(Exact.Field)(many) should be > own(Exact.Field)(few)
      // Residues are all of one length, whatever they are residues of.
      own(prime)(few) should be >= Allowance.Visit + Allowance.product(1, 1)
      own(prime)(many) should be >= own(prime)(few)
    }
  }
}
