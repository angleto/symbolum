package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.Logic
import garden.xeno.symbolum.theories.{Chain, Rational, Real}

/**
 * What a term denotes in a model, and the two places that could quietly be wrong.
 *
 * The first is the arithmetic, and it is checked against the theory rather than against a second
 * opinion: `sub`, `div`, `le` and the numerals are evaluated by unfolding the equations the kernel
 * proved when they were introduced, so a test that they come out right is a test that the unfolding
 * works, not that somebody transcribed those definitions correctly.
 *
 * The second is the logical constants `Evaluate.LogicDefinitions` lists, which [[Evaluate]] does
 * interpret directly, and that is the one duplication in the design. It is closed here exhaustively
 * rather than by sampling: over `bool` there are four assignments to a binary connective and all
 * four are tried, so the agreement between the built-in and the definition is settled rather than
 * made likely.
 */
class EvaluateSpec extends AnyFlatSpec with Matchers {


  /**
   * Abstraction, forced.
   *
   * `Term.abs` refuses a body that is not locally closed, since 2026-09-10, so it returns a
   * refusal like `app` and `eq` do. Every body below is built out of variables and constants a
   * line or two above and none of them can be open, so forcing here is reading the signature and
   * not ignoring it. A test that meant to hand it an open body says so by calling `Term.abs`
   * directly and looking at the `Left`.
   */
  private def lam(variable: FVar, body: Term): Term =
    Term.abs(variable, body).fold(error => fail(s"unexpected refusal: $error"), identity)

  import Model.*

  private val reals = Real.standard
  private val evaluate = Evaluate.standard

  private def proposition(text: String): Term =
    reals.proposition(text).fold(error => fail(s"could not read $text: ${error.message}"), identity)

  private def at(text: String, assignment: Map[String, Value]): Option[Boolean] =
    evaluate.proposition(proposition(text), assignment)

  private val bools: Vector[Value] = Vector(Truth(false), Truth(true))

  /** A real written in a test, finite by inspection; `Quantity.of` says why it could fail. */
  private def real(value: Double): Value =
    quantity(value)

  /** The rational a `Double` is, exactly. */
  private def rational(value: Double): Rational = {
    val decimal = new java.math.BigDecimal(value)
    Rational.of(BigInt(decimal.unscaledValue), BigInt(10).pow(decimal.scale max 0))
  }

  private def quantity(value: Double): Quantity =
    Quantity.of(value).getOrElse(fail(s"$value is not a real"))

  /* ------------------------------------------------------------------- the naturals */

  private lazy val chain = Chain.standard
  private lazy val numbers = Evaluate.over(chain.reals, Model.Numbers)

  private def onNumbers(text: String, assignment: Map[String, Value]): Option[Boolean] = {
    val claim = chain.widest
      .proposition(text)
      .fold(error => fail(s"could not read $text: ${error.message}"), identity)
    numbers.proposition(claim, assignment)
  }

  "The naturals" should "be computed exactly, which is the difference from the reals here" in {
    // Two reals a millionth of an ulp apart are the same number to this evaluator, on purpose. Two
    // naturals one apart are two numbers, and a model that blurred them would make the successor
    // its own fixed point somewhere.
    val point = Map("x" -> Whole(BigInt(3)), "y" -> Whole(BigInt(5)))

    onNumbers("NUM_ADD (x:num) (y:num) = NUM_MUL (x:num) (y:num)", point) shouldBe Some(false)
    onNumbers("NUM_ADD (x:num) (y:num) = SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC ZERO)))))))", point) shouldBe
      Some(true)
    onNumbers("NUM_LE (x:num) (y:num)", point) shouldBe Some(true)
    onNumbers("NUM_LT (y:num) (x:num)", point) shouldBe Some(false)
    onNumbers("real_of_num (NUM_ADD (x:num) (y:num)) = 8", point) shouldBe Some(true)
  }

  it should "be read at the opened variable and not at the caller's own of the same name" in {
    // The caller's `n` is nowhere in the statement, so opening `j` cannot know of it and calls it
    // `n` too. One name holds one value, and the statement about `j = 1` is answered at 5: false,
    // where it is true. The second assertion is that defect, measured on 2026-12-21 and kept
    // because it is what `avoid` is for.
    val statement = chain.widest
      .proposition("!j:num. j < 2")
      .fold(error => fail(s"could not read the statement: ${error.message}"), identity)
    val own = Term.variable("n", TyApp("num", Nil))

    def answer(opening: Either[?, (Vector[FVar], Term)]): Option[Boolean] = {
      val (opened, body) = opening.fold(error => fail(s"could not open: $error"), identity)
      numbers.proposition(body, Map(opened.head.name -> Whole(BigInt(1)), own.name -> Whole(BigInt(5))))
    }

    answer(Logic.stripForall(statement, Set(own))) shouldBe Some(true)
    answer(Logic.stripForall(statement)) shouldBe Some(false)
  }

  it should "be reached through the model, since their definitions cannot be unfolded" in {
    // Every constant above is **defined** rather than declared, so in principle the unfolding would
    // serve and no model would be needed. It cannot: they are defined through the recursion theorem,
    // whose body is a choice over a predicate, and choice is not something a model of this shape
    // computes. This is the measurement that says so, and it is why `Model.Numbers` is consulted
    // rather than shadowed.
    //
    // The reals' seven primitives joined the list with `docs/adr/0053`: each is defined as an
    // operation on cuts, carved by a type definition and reached by `mk_cut`, and a model of this
    // shape computes a cut no more than it computes a choice. So they are read from the model too.
    chain.reals.definitions.keySet shouldBe Set(
      "BIT0", "BIT1", "div", Real.NonStrictOrder, "sub",
      Real.Zero, Real.One, Real.Addition, Real.Multiplication, Real.Negation, Real.Inverse, Real.Order
    )
    Model.Numbers.constants.keySet should contain("NUM_ADD")
  }

  /**
   * Both sides of each edge, read as values and not through a claim about them: a wrong value whose
   * error is wide enough leaves a claim undecided, and would pass for no value.
   *
   * Outside, any value would let the model refute a statement the chain does not refute. Inside,
   * the value is what says that a term outside is silent for being outside, and not unread. The
   * valuation at `p = 0` and `0 < n` is the one the definition does determine, and it is left out
   * with the others. A root is taken in one way of an exact number and in another of a rounded one,
   * so a point outside is read as each.
   *
   * Seen failing with nought planted at each edge, `tools/verify/perturb-model-interpretation.sh`:
   * "sqrt (neg 4): Some(Quantity(0.0)) was not equal to None", and the like at the other five.
   */
  "The edge of a domain" should "be where the value ends, with none outside it and the right one inside" in {
    def denoted(text: String, ty: Type): Option[Value] =
      chain.widest
        .term(text, ty)
        .fold(error => fail(s"could not read $text: ${error.message}"), numbers.value(_, Map.empty))

    Vector("sqrt (neg 4)", "sqrt (neg (inv 4))", "sqrt (neg pi)", "ln 0", "ln (neg 1)", "ln (neg pi)").foreach(text =>
      withClue(s"$text: ")(denoted(text, Real.realType) shouldBe None)
    )
    Vector("NUM_GCD 0 0", "NUM_VALUATION 0 0", "NUM_VALUATION 0 5", "NUM_VALUATION 1 5", "NUM_VALUATION 2 0").foreach(text =>
      withClue(s"$text: ")(denoted(text, Refutation.naturalType) shouldBe None)
    )

    Vector("sqrt 0" -> 0.0, "sqrt 4" -> 2.0, "ln 1" -> 0.0).foreach { case (text, expected) =>
      withClue(s"$text: ")(denoted(text, Real.realType).collect { case Quantity(value) => value } shouldBe Some(expected))
    }
    Vector("NUM_GCD 0 5" -> 5, "NUM_GCD 5 0" -> 5, "NUM_VALUATION 2 1" -> 0, "NUM_VALUATION 2 8" -> 3).foreach {
      case (text, expected) => withClue(s"$text: ")(denoted(text, Refutation.naturalType) shouldBe Some(Whole(BigInt(expected))))
    }
  }

  "The finite operators" should "be computed from their recurrences and stop where asked" in {
    // `Sum f n` runs from nought up to but not including `n`, which is the off-by-one to check
    // first, and this checks it against a summand whose values are known by hand.
    val squares = Mapping(
      TyApp("num", Nil),
      {
        case Whole(index) => Quantity.of((index * index).toDouble)
        case _ => None
      }
    )
    val point = Map("f" -> squares, "n" -> Whole(BigInt(4)))

    onNumbers("Sum (f:num->real) (n:num) = 14", point) shouldBe Some(true)
    onNumbers("Prod (f:num->real) (n:num) = 0", point) shouldBe Some(true)
    onNumbers("Power 2 (n:num) = 16", Map("n" -> Whole(BigInt(4)))) shouldBe Some(true)
    onNumbers("Power 2 (n:num) = 1", Map("n" -> Whole(BigInt(0)))) shouldBe Some(true)
  }

  it should "decline past the bound rather than compute a million terms" in {
    // Not a limit of the arithmetic: a screening loop that asked for a sum of a million terms per
    // candidate would have stopped being a screen. A point past the bound is a point where the
    // question was not asked, which every caller here already knows how to skip.
    val constant = Mapping(TyApp("num", Nil), _ => Some(Quantity.One))

    onNumbers("Sum (f:num->real) (n:num) = 1", Map("f" -> constant, "n" -> Whole(BigInt(Model.Terms)))) should
      not be empty
    onNumbers("Sum (f:num->real) (n:num) = 1", Map("f" -> constant, "n" -> Whole(BigInt(Model.Terms) + 1))) shouldBe
      None
    onNumbers("Power 2 (n:num) = 1", Map("n" -> Whole(BigInt(Model.Terms) + 1))) shouldBe None
  }

  it should "have nothing to say where the answer is not a number" in {
    // Two to the two thousandth overflows a `Double` and comes back as an infinity, which is not a
    // value: a caller reading one as a number would have a witness made of nothing.
    onNumbers("Power 2 (n:num) = 1", Map("n" -> Whole(BigInt(1500)))) shouldBe None
  }

  it should "decline a value of the wrong shape rather than answer about it" in {
    // The guard that makes a mistyped assignment produce no answer instead of a wrong one. Two free
    // variables called `x` at different types are distinct to the kernel and collide here, and what
    // happens then is that every operation over the value declines. The same rule now has to hold
    // for the naturals, whose operations would otherwise meet a `Quantity` where they expect a
    // `Whole`.
    def applied(name: String, argument: Value): Option[Value] =
      Model.Numbers.constants(name) match {
        case Mapping(_, apply) => apply(argument)
        case other => fail(s"$name is $other")
      }

    applied("SUC", real(1.0)) shouldBe None
    applied("NUM_ADD", real(1.0)) shouldBe None
    applied("real_of_num", Truth(true)) shouldBe None
    applied("Power", Whole(BigInt(2))) shouldBe None
    applied("Sum", real(1.0)) shouldBe None

    // And one step in: the outer application succeeds because the first argument is right, and the
    // inner one declines.
    applied("NUM_ADD", Whole(BigInt(1))) match {
      case Some(Mapping(_, apply)) => apply(real(2.0)) shouldBe None
      case other => fail(s"NUM_ADD at one is $other")
    }
  }

  "A witness" should "print as something a reader can check" in {
    // The last place a constructor name belongs. A sampled summand is a closure, and a witness
    // printed as `Mapping(num,Lambda$0x78000150e898@13cd7ea5)` is a rumour rather than a
    // counterexample.
    Model.show(Whole(BigInt(7))) shouldBe "7"
    Model.show(real(1.5)) shouldBe "1.5"
    Model.show(Truth(true)) shouldBe "true"
    Model.show(Element("agent", 2)) shouldBe "agent#2"

    val summand = Mapping(
      TyApp("num", Nil),
      {
        case Whole(index) => Quantity.of(index.toDouble)
        case _ => None
      }
    )
    Model.show(summand) shouldBe "<0.0, 1.0, 2.0, 3.0, ...>"
    Model.show(Mapping(TyApp("real", Nil), _ => None)) shouldBe "a function of real"
  }

  /* ------------------------------------------------------------------ arithmetic */

  "The intended model" should "compute with the numerals the theory defines" in {
    // Nothing here is written into the model: `12` is `BIT0 (BIT0 (BIT1 1))` and every one of those
    // bits is unfolded from its own defining equation on the way through.
    at("2 + 2 = 4", Map.empty) shouldBe Some(true)
    at("2 + 2 = 5", Map.empty) shouldBe Some(false)
    at("12 * 12 = 144", Map.empty) shouldBe Some(true)
  }

  it should "unfold the abbreviations rather than restate them" in {
    val point = Map("x" -> real(2.0), "y" -> real(5.0))

    at("x - y = neg 3", point) shouldBe Some(true)
    at("x / y = x * inv y", point) shouldBe Some(true)
    at("x <= y", point) shouldBe Some(true)
    at("x <= x", point) shouldBe Some(true)
    at("y <= x", point) shouldBe Some(false)
  }

  it should "say at zero what the chain proves there" in {
    // Until 2026-11-10 this asserted `None` at zero, on the argument that `MUL_INVERSE` holds only
    // under `~(x = 0)` and the theory said nothing more. Since `docs/adr/0053` the chain proves
    // `inv 0 = 0` (`theories.InverseAtZeroSpec`), so the premise of that assertion is false and the
    // model says what the chain says (card `354256d9`). Three directions, because each alone is
    // satisfiable by a wrong model: the value itself, a claim false only at zero coming back false,
    // and claims true at zero coming back true, which is what an `Infinity` would break.
    val zero = Map("x" -> real(0.0))

    at("inv x * x = 1", Map("x" -> real(2.0))) shouldBe Some(true)
    at("inv x = 0", zero) shouldBe Some(true)
    at("inv x * x = 1", zero) shouldBe Some(false)
    at("x * inv x * x = x", zero) shouldBe Some(true)
    at("x / x = 0", zero) shouldBe Some(true)
    at("inv (x - x) = 0", Map("x" -> real(1.7))) shouldBe Some(true)
  }

  it should "have no answer where the arithmetic leaves the reals, not an accidental one" in {
    // Card `2dc227a8`. A `Double` past its range is an infinity, and an infinity reaching a
    // comparison is wrong in both directions, which is why both are asserted. The tolerance scales
    // by the larger magnitude, so an infinite operand admits any difference and `x * x = 0` came
    // back true; and `x * x + neg (x * x)` is `Inf - Inf`, a NaN, which every comparison answers
    // false, so a claim true by reflexivity came back false: the model refuting a theorem. `inv` at
    // a subnormal is a third road to the same place, and the order a fourth.
    val huge = Map("x" -> real(1e200))
    val tiny = Map("x" -> real(Double.MinPositiveValue))

    at("x * x = 0", huge) shouldBe None
    at("x * x + neg (x * x) = 0", huge) shouldBe None
    at("inv x = 0", tiny) shouldBe None
    at("0 < x * x", huge) shouldBe None

    // The control, so that each `None` above is the overflow and not a point the model never reads:
    // the same claims short of the overflow are answered, and answered right.
    val large = Map("x" -> real(1e150))
    at("x * x = 0", large) shouldBe Some(false)
    at("x * x + neg (x * x) = 0", large) shouldBe Some(true)
    at("0 < x * x", large) shouldBe Some(true)
    at("inv x * x = 1", Map("x" -> real(1e-300))) shouldBe Some(true)
  }

  it should "construct no quantity that is not a real" in {
    // The guarantee above is the constructor's rather than each operation's, so that a constant
    // added later cannot hand an infinity to a comparison by forgetting to check for one. Until
    // 2026-11-12 `Power`, `Sum`, `Prod` and `real_of_num` checked and addition, multiplication and
    // `inv` did not.
    Quantity.of(Double.PositiveInfinity) shouldBe None
    Quantity.of(Double.NegativeInfinity) shouldBe None
    Quantity.of(Double.NaN) shouldBe None
    Quantity.of(Double.MaxValue).map(_.value) shouldBe Some(Double.MaxValue)
    Quantity.of(Double.MinPositiveValue).map(_.value) shouldBe Some(Double.MinPositiveValue)

    // `fromProduct` is public whatever the constructor is, so it is the other door, and it refuses.
    an[IllegalArgumentException] should be thrownBy Quantity.fromProduct(Tuple1(Double.NaN))
    Quantity.fromProduct(Tuple1(2.5)).value shouldBe 2.5
  }

  it should "keep the order and the equality from contradicting each other" in {
    // Two values within the tolerance are equal, and neither is below the other. Without this the
    // model would report `x < y` and `x = y` together for values a rounding apart, and trichotomy,
    // which is `LT_TOTAL`, would be false of the very model the axioms are supposed to describe.
    val apart = Discovery.Tolerance / 10.0

    Evaluate.indistinguishable(1.0, 1.0 + apart) shouldBe true
    Evaluate.strictlyLess(quantity(1.0), quantity(1.0 + apart)) shouldBe Some(false)
    Evaluate.strictlyLess(quantity(1.0), quantity(2.0)) shouldBe Some(true)
  }

  it should "carry an error that contains the exact value" in {
    // Four thousand random terms, each computed three ways from the same doubles: by the model, by
    // the model's own account of how far off it is, and exactly, a `Double` being a rational. Seeded,
    // so a failure can be read again. The leaves run over twelve decades, which is where a sum loses
    // everything the result no longer shows.
    val random = new scala.util.Random(20261222L)
    val names = Vector("x", "y", "z")

    def term(depth: Int, exact: Map[String, Rational]): (String, Rational) =
      if (depth == 0) {
        val name = names(random.nextInt(names.length))
        name -> exact(name)
      } else {
        val (left, first) = term(depth - 1, exact)
        val (right, second) = term(depth - 1, exact)
        random.nextInt(4) match {
          case 0 => s"($left + $right)" -> (first + second)
          case 1 => s"($left - $right)" -> (first - second)
          case 2 => s"($left * $right)" -> (first * second)
          case _ => s"(inv $left)" -> (if (first.isZero) first else Rational.one / first)
        }
      }

    val readings = Vector.fill(4000) {
      val values = names.map(_ -> (random.nextDouble() * 2 - 1) * math.pow(10, random.nextInt(13) - 6.0)).toMap
      val (text, exact) = term(1 + random.nextInt(4), values.view.mapValues(rational).toMap)
      val lhs = Term.destEq(proposition(s"$text = 0")).map(_._1).getOrElse(fail(s"no equation in $text"))
      evaluate.value(lhs, values.view.mapValues(real).toMap).collect { case found: Quantity =>
        val signed = rational(found.value) - exact
        val distance = if (signed.isNegative) -signed else signed
        // Twice, which is the margin `Evaluate.compared` takes, the bound being itself a `Double`.
        withClue(s"$text at $values gave ${found.value} within ${found.error}: ") {
          (found.error.isInfinite || distance.compare(rational(2 * found.error)) <= 0) shouldBe true
        }
        found.error -> !distance.isZero
      }
    }.flatten

    // The two ways this could be empty. A model that answered nothing would pass, and so would one
    // whose bound were infinite everywhere, so most terms are answered, most of the bounds are
    // small beside one, and some term did lose digits.
    readings.length should be > 3500
    readings.count(_._2) should be > 1000
    readings.count { case (error, _) => error < 1.0 } should be > 2000
  }

  it should "have no answer past the work it is allowed, and count the work and not the terms" in {
    // A sum of a thousand terms is within what `Model.Terms` allows, and so is each of the thousand
    // sums under this one, which come to a million between them.
    val claim = "Sum (\\i:num. Sum (\\j:num. real_of_num j) n) n = 0"
    onNumbers(claim, Map("n" -> Whole(1000))) shouldBe None
    onNumbers("Sum (\\j:num. real_of_num j) n = 0", Map("n" -> Whole(1000))) shouldBe Some(false)
    onNumbers(claim, Map("n" -> Whole(20))) shouldBe Some(false)
    // The allowance is each evaluation's own, so one that ran out does not leave the next without.
    onNumbers(claim, Map("n" -> Whole(20))) shouldBe Some(false)
  }

  it should "not call an equation false where the arithmetic lost what would decide it" in {
    // The two points that refuted two theorems on 2026-12-22, before a quantity carried its error.
    val whole = Evaluate.over(chain)
    def asked(text: String, point: Map[String, Value]): Option[Boolean] =
      whole.proposition(chain.widest.proposition(text).fold(error => fail(error.message), identity), point)

    val far = Map("x" -> real(93.44643733817885))
    asked("cosh x * cosh x - sinh x * sinh x = 1", far) shouldBe None
    // The controls: near nought the same identity is answered and true, and a false one is answered
    // false at the very point the other lost.
    asked("cosh x * cosh x - sinh x * sinh x = 1", Map("x" -> real(0.5))) shouldBe Some(true)
    asked("cosh x * cosh x + sinh x * sinh x = 1", far) shouldBe Some(false)
  }

  it should "not read two reals of one value as equal unless both are exact, when it confirms a refutation" in {
    val whole = Evaluate.over(chain)
    def asked(text: String, point: Double): (Option[Boolean], Option[Boolean]) = {
      val claim = chain.widest.proposition(text).fold(error => fail(error.message), identity)
      val at = Map("x" -> real(point))
      whole.proposition(claim, at) -> whole.unbanded.proposition(claim, at)
    }

    // The reading a claim survives by calls them equal; the one that confirms has no answer, which
    // is neither of the other two.
    val far = 93.44643733817885
    asked("sinh x = cosh x", far) shouldBe (Some(true) -> None)
    asked("sinh x < cosh x", far) shouldBe (Some(false) -> None)

    // Exact on both sides, so both readings answer, and at a point no wider than a `Double`.
    asked("x:real = x", far) shouldBe (Some(true) -> Some(true))
    asked("x:real < x", far) shouldBe (Some(false) -> Some(false))
    asked("x:real + 1 = 1 + x", 0.375) shouldBe (Some(true) -> Some(true))
    // The same sum where it rounds: the control that exactness is measured and not assumed.
    asked("x:real + 1 = 1 + x", 0.1 / 3) shouldBe (Some(true) -> None)
    // Told apart by more than the errors, inexact on both sides.
    asked("sinh x = cosh x", 0.5) shouldBe (Some(false) -> Some(false))
  }

  it should "tell two pairs apart by one component, whatever the other says" in {
    val whole = Evaluate.over(chain).unbanded
    def asked(text: String): Option[Boolean] =
      whole.proposition(
        chain.widest.proposition(text).fold(error => fail(error.message), identity),
        Map("x" -> real(0.5))
      )

    asked("PAIR (sin x) (0:real) = PAIR (sin x) 1") shouldBe Some(false)
    asked("PAIR (0:real) (sin x) = PAIR 1 (sin x)") shouldBe Some(false)
    asked("PAIR (sin x) (0:real) = PAIR (sin x) 0") shouldBe None
    asked("PAIR (x:real) (0:real) = PAIR x 0") shouldBe Some(true)
  }

  it should "call an error nought only where the value is the real" in {
    // The leaves of the property above have fifty-three digits, so an operation on them is almost
    // never exact and a bound of nought is almost never put to the test. Half of these are eighths
    // of small whole numbers, where one often is; the other half are full `Double`s near `2^-520`,
    // whose product is so small that the remainder it lost is no `Double` and reads as nought.
    val random = new scala.util.Random(20261224L)
    def eighth(): Double = (random.nextInt(65) - 32) / 8.0
    def tiny(): Double = (1 + random.nextDouble()) * math.pow(2.0, -520)

    val readings = Vector.tabulate(4000) { at =>
      val (left, right) = if (at % 2 == 0) (eighth(), eighth()) else (tiny(), tiny())
      val (first, second) = (rational(left), rational(right))
      val (text, exact) = random.nextInt(4) match {
        case 0 => "x + y" -> (first + second)
        case 1 => "x - y" -> (first - second)
        case 2 => "x * y" -> (first * second)
        case _ => "inv x" -> (if (first.isZero) first else Rational.one / first)
      }
      val lhs = Term.destEq(proposition(s"$text = 0")).map(_._1).getOrElse(fail(s"no equation in $text"))
      evaluate.value(lhs, Map("x" -> real(left), "y" -> real(right))).collect { case found: Quantity =>
        val same = rational(found.value).compare(exact) == 0
        withClue(s"$text at $left, $right gave ${found.value} within ${found.error}: ") {
          if (found.error == 0.0) same shouldBe true
        }
        found.error == 0.0
      }
    }.flatten

    // Neither half empty: many bounds are nought, and many are not.
    readings.count(identity) should be > 1000
    readings.count(!_) should be > 1000
  }

  it should "keep an error off nought where the error itself is too small for a `Double`" in {
    // Each is a real that is not nought, or not the power of two beside it, by less than `1e-308`.
    // `x + exp (-x) - x` is computed as nought here within `8e-15`, and to a high power, multiplied
    // many times or divided by the square of `2^600`, that bound leaves the range of a `Double`.
    val whole = Evaluate.over(chain)
    val lost = "(x + exp (neg x) - x)"
    def read(text: String): Quantity = {
      val equation = chain.widest.proposition(s"$text = 0").fold(error => fail(error.message), identity)
      Term.destEq(equation).map(_._1).flatMap(whole.value(_, Map("x" -> real(93.44643733817885)))) match {
        case Some(found: Quantity) => found
        case other => fail(s"$text gave $other")
      }
    }

    Vector(s"Power $lost 30", s"Prod (\\k:num. $lost) 40", s"inv (Power 2 600 + $lost)").foreach { text =>
      withClue(s"$text: ") { read(text).error should be > 0.0 }
    }
    // The control: with nothing lost under them, the same operations say they are exact.
    Vector("Power 2 30", "Prod (\\k:num. 2) 40", "inv (Power 2 600)", "Power (neg 3) 5", "Power 0 30").foreach { text =>
      withClue(s"$text: ") { read(text).error shouldBe 0.0 }
    }
    withClue("Power 3 40, which has more digits than a `Double`: ") { read("Power 3 40").error should be > 0.0 }
  }

  /* ------------------------------------------------ the connectives, exhaustively */

  "Each built-in connective" should "agree with the definition the kernel holds for it" in {
    val binary = Type.fun(Type.Bool, Type.fun(Type.Bool, Type.Bool))

    for (name <- Vector(Logic.Conjunction, Logic.Disjunction, Logic.Implication)) {
      val builtIn = value(reals.logic.theory.constant(name, binary))
      val defined = value(Right(body(name)))

      for (left <- bools; right <- bools) {
        val fromBuiltIn = applyTwice(builtIn, left, right)
        val fromDefinition = applyTwice(defined, left, right)

        withClue(s"$name at $left and $right: ") {
          fromBuiltIn shouldBe fromDefinition
          fromBuiltIn should not be None
        }
      }
    }
  }

  it should "agree with it for negation too, which takes one argument" in {
    val builtIn = value(reals.logic.theory.constant(Logic.Negation, Type.fun(Type.Bool, Type.Bool)))
    val defined = value(Right(body(Logic.Negation)))

    for (argument <- bools) {
      withClue(s"negation at $argument: ") {
        evaluate.applyTo(builtIn, argument) shouldBe evaluate.applyTo(defined, argument)
      }
    }
  }

  it should "agree with it for the two constants" in {
    evaluate.value(body(Logic.Truth), Map.empty) shouldBe Some(Truth(true))
    evaluate.value(body(Logic.Falsity), Map.empty) shouldBe Some(Truth(false))
  }

  /* ------------------------------------------------------------------ quantifiers */

  "A quantifier" should "be decided over a finite type" in {
    at("!p:bool. p", Map.empty) shouldBe Some(false)
    at("!p:bool. p ==> p", Map.empty) shouldBe Some(true)
    at("?p:bool. p", Map.empty) shouldBe Some(true)
    at("?p:bool. p /\\ ~ p", Map.empty) shouldBe Some(false)
  }

  it should "not be decided over the reals, at any number of points" in {
    // The refusal that keeps this honest. `!x:real. p x` is not made true by a hundred points or by
    // a million, so the evaluator declines and whoever wants sampling strips the quantifier and
    // samples the variable, which is what `Refutation` does and says it does.
    at("!x:real. x + 0 = x", Map.empty) shouldBe None
    at("?x:real. x < 0", Map.empty) shouldBe None
  }

  /* ------------------------------------------------------------- a declared domain */

  "A declared type and an uninterpreted constant over it" should "evaluate under a model" in {
    // The case the whole file was built for, and the first thing in this repository to reason about
    // something that is not a number. Three agents in a cycle: each threatens the next.
    val agents = TyApp("agent", Nil)
    val relation = Type.fun(agents, Type.fun(agents, Type.Bool))

    val extended = for {
      withType <- reals.theory.declareTypeOperator("agent", 0)
      withConstant <- withType.declareConstant("threatens", relation)
      threatens <- withConstant.constant("threatens", relation)
      universal <- withConstant.constant(Logic.Universal, Logic.quantifierType(agents))
    } yield (threatens, universal)

    val (threatens, universal) =
      extended.fold(error => fail(s"could not extend the theory: ${error.message}"), identity)

    val cycle: Value = Mapping(
      agents,
      {
        case Element(_, from) =>
          Some(Mapping(agents, {
            case Element(_, to) => Some(Truth((from + 1) % 3 == to))
            case _ => None
          }))
        case _ => None
      }
    )

    val model = Model.Reals.sizing("agent", 3).interpreting("threatens", cycle)
    val over = Evaluate.over(reals, model)

    val a = Term.variable("a", agents)
    val selfThreat = for {
      body <- Term.appAll(threatens, List(a, a))
      quantified <- Term.app(universal, lam(a, body))
    } yield quantified

    val claim = selfThreat.fold(error => fail(s"could not build the term: ${error.message}"), identity)

    // Decided, not sampled: three agents is a carrier, so the quantifier is a conjunction over it.
    over.proposition(claim, Map.empty) shouldBe Some(false)

    // And the model is what decides it. Declaring the type costs nothing and says nothing, which is
    // why declaring one is conservative; every answer here came from the model, not the theory.
    val everyone = Model.Reals.sizing("agent", 3).interpreting(
      "threatens",
      Mapping(agents, _ => Some(Mapping(agents, _ => Some(Truth(true)))))
    )
    Evaluate.over(reals, everyone).proposition(claim, Map.empty) shouldBe Some(true)
  }

  it should "decide equality between two of its inhabitants" in {
    // An uninterpreted type still has an identity on it, and it is the kernel's `=` at that type
    // rather than anything a model supplies. With three inhabitants both of these are decided by
    // enumeration, which is what having a carrier buys.
    val agents = TyApp("agent", Nil)
    val model = Model.Reals.sizing("agent", 3)
    val over = Evaluate.over(reals, model)

    val extended = for {
      withType <- reals.theory.declareTypeOperator("agent", 0)
      universal <- withType.constant(Logic.Universal, Logic.quantifierType(agents))
      existential <- withType.constant(Logic.Existential, Logic.quantifierType(agents))
    } yield (universal, existential)

    val (universal, existential) =
      extended.fold(error => fail(s"could not extend the theory: ${error.message}"), identity)

    val a = Term.variable("a", agents)
    val b = Term.variable("b", agents)

    val reflexive = for {
      body <- Term.eq(a, a)
      quantified <- Term.app(universal, lam(a, body))
    } yield quantified

    // Three inhabitants, so two of them differ, and the model is what makes that true: a carrier of
    // one would make the same statement false.
    val distinct = for {
      same <- Term.eq(a, b)
      different <- reals.logic.mkNot(same)
      inner <- Term.app(existential, lam(b, different))
      outer <- Term.app(universal, lam(a, inner))
    } yield outer

    over.proposition(force(reflexive), Map.empty) shouldBe Some(true)
    over.proposition(force(distinct), Map.empty) shouldBe Some(true)
    Evaluate.over(reals, Model.Reals.sizing("agent", 1))
      .proposition(force(distinct), Map.empty) shouldBe Some(false)
  }

  it should "give nothing rather than something wrong on an assignment of the wrong type" in {
    // Nothing type-checks an assignment, so this is the guard that keeps a mistake from becoming an
    // answer. `x` is a real and the value offered is a truth value: every operation over it declines
    // rather than treating the bits as a number.
    val wrong = Map("x" -> Truth(true))

    at("x + 1 = 1 + x", wrong) shouldBe None
    at("0 < x", wrong) shouldBe None
    at("neg x = x", wrong) shouldBe None
    at("x - 1 = x", wrong) shouldBe None

    // And the other way: a truth value asked to be a number.
    at("p:bool /\\ p:bool", Map("p" -> real(1.0))) shouldBe None
  }

  it should "have nothing to say when the model does not size the type" in {
    val agents = TyApp("agent", Nil)
    val unsized = Term.variable("a", agents)

    Evaluate.over(reals, Model.Reals).value(unsized, Map.empty) shouldBe None
    Evaluate.over(reals, Model.Reals).inhabitants(agents) shouldBe None
    Evaluate.over(reals, Model.Reals.sizing("agent", 2)).inhabitants(agents).map(_.length) shouldBe
      Some(2)
  }

  /* ----------------------------------------------------------------------- reading */

  /** The right-hand side of the equation the kernel proved when the constant was introduced. */
  private def body(name: String): Term = {
    val theorem = reals.logic
      .definitionOf(name)
      .fold(error => fail(s"no definition for $name: ${error.message}"), identity)

    Term
      .destEq(theorem.conclusion)
      .map(_._2)
      .getOrElse(fail(s"the definition of $name is not an equation"))
  }

  private def force[E, T](result: Either[E, T]): T =
    result.fold(error => fail(s"expected success, got $error"), identity)

  private def value(term: Either[KernelError, Term]): Value = {
    val built = term.fold(error => fail(s"could not build: ${error.message}"), identity)
    evaluate.value(built, Map.empty).getOrElse(fail(s"no value for ${reals.show(built)}"))
  }

  private def applyTwice(function: Value, left: Value, right: Value): Option[Value] =
    evaluate.applyTo(function, left).flatMap(partial => evaluate.applyTo(partial, right))
}
