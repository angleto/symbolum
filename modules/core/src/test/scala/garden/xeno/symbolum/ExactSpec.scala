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
import garden.xeno.symbolum.Exact.{Number, Refusal}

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

  "The estimated size of an operation" should "bound the size its result has" in {
    // A limit asked before the work is worth what the estimate behind it is, so the estimate is
    // compared with the size reached, for the three operations of the field. The two operands are one
    // expression at two points. An estimate can be far above the size, and an inverse's often is; it
    // must never be below.
    var bounded = 0
    sampled("the estimates") { (e, point) =>
      val mirrored = Map("x" -> point("y"), "y" -> point("x"))
      (Exact.value(e, point), Exact.value(e, mirrored)) match {
        case (Right(Number.Irrational(a)), Right(Number.Irrational(b))) =>
          val (sum, product, inverse) =
            (Cyclotomic.sumCost(a, b), Cyclotomic.productCost(a, b), Cyclotomic.inverseCost(a))
          (a + b).bits should be <= sum.bits
          if (product.work <= Exact.MaxWork) (a * b).bits should be <= product.bits
          if (inverse.work <= Exact.MaxWork) {
            bounded += 1
            a.inverse.map(_.bits).get should be <= inverse.bits
          }
        case _ => ()
      }
    }
    bounded should be >= Samples / 10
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

  it should "refuse a size it cannot afford before attempting it" in {
    // Two to the billion would be a hundred and twenty-five megabytes; refused in no time.
    at(Pow(Num(2), Num(1e9))).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
    at(cos(pi / Num(1e6))).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
    // Each of these two fits; their sum is over the product of the denominators and does not.
    val (third, fifth) = (Pow(Num(1, 3), Num(500000)), Pow(Num(1, 5), Num(340000)))
    at(third).isRight && at(fifth).isRight shouldBe true
    at(third + fifth).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
  }

  it should "refuse an inverse by the size it would have, which no operand shows" in {
    // Fifty-two bits in the operand and order 770 for the field, so `Budget` and `MaxOrder` have nothing
    // to say; the inverse can have two hundred and forty times those bits. With the degree left out of
    // the estimate this inverse was computed, in eight seconds, and the assertion failed on its value.
    val divisor = x * cos(pi / Num(7)) + y * cos(pi / Num(11)) + cos(pi / Num(5))
    val (p, r) = (q(BigInt(2).pow(43) + 1, 3), q(BigInt(2).pow(44) + 1, 5))
    at(divisor, "x" -> p, "y" -> r).isRight shouldBe true
    at(Num(1) / divisor, "x" -> p, "y" -> r).left.map(_.getClass.getSimpleName) shouldBe Left("TooLarge")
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

  "Every node type this module defines" should "be evaluated or be named as declined" in {
    // The same guard `PreciseSpec` keeps over that evaluator: the catch-all refuses with
    // `Declined`, which is safe and silent, so a node added later fails here until it is placed.
    val declared = Files
      .list(PreciseSpec.sources)
      .iterator
      .asScala
      .toVector
      .filter(path => path.getFileName.toString.endsWith(".scala"))
      .filter(path => PreciseSpec.extendsExpr(Files.readString(path)))
      .map(path => path.getFileName.toString.stripSuffix(".scala"))
      .sorted

    declared should not be empty
    declared shouldBe (Exact.Handled ++ Exact.Declined).sorted
  }
}
