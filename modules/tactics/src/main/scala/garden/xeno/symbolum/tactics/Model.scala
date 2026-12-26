package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.{Type, TyApp}
import garden.xeno.symbolum.logic.Classical
import garden.xeno.symbolum.theories.{Circle, Coding, Complex, Inclusion, Integer, Magnitude, Modular, Natural, Numbering, Peano, Product as Pairs, Real, Root, Series, Transcendental}

/**
 * What a theory's undefined constants denote, and how many things each declared type holds.
 *
 * A theory says nothing about what its constants mean. That is the whole reason declaring one is
 * conservative, and it is why `+` proves nothing until an axiom says something about it. A model is
 * the other half: a choice of what those names stand for, made outside the logic, where a wrong
 * choice costs nothing because nothing here produces a theorem.
 *
 * == Why this is on the untrusted side ==
 *
 * Everything in this file is a claim about arithmetic on `Double`, and `Double` is not the reals:
 * addition is not associative on it, and the sixteen axioms the theory holds are therefore not all
 * true of this model. That is not a defect to be fixed by a better model. It is what an evaluator
 * is for. It answers "is this false at a point I can compute", which is a cheap question, and it
 * never answers "is this true", which is the kernel's.
 *
 * The arrangement is the one `docs/adr/0003` already describes for the algebra system: the fast,
 * approximate half proposes and refutes, and nothing it says is believed.
 *
 * == What a model does not carry ==
 *
 * No carrier for `real`. There is not a finite one, and pretending otherwise would let a universal
 * over the reals come back "true" after a few hundred points, which is exactly the mistake
 * [[Discovery]] documents itself against. A quantifier over `real` is not evaluated; it is sampled,
 * by whoever is doing the sampling, and the sample is evidence and not a verdict.
 */
final case class Model(
  carriers: Map[String, Int],
  constants: Map[String, Model.Value],
  /**
   * The constants this model computes with no `Double` anywhere in the answer.
   *
   * Empty for [[Model.Reals]], because every one of its constants is arithmetic on `Double` and
   * the file says so in its first paragraph. Not empty for [[Model.Numbers]], where the operations
   * on `num` are `BigInt` and a point found among them is a **refutation** rather than evidence
   * about a model. `Evaluate.exact` is what reads this and `Abduce.Gap.decisive` is what a caller
   * gets from it.
   */
  exact: Set[String] = Set.empty,
  /** The types whose values this model holds exactly, for the same reading. */
  exactTypes: Set[Type] = Set.empty,
  /**
   * The constants whose value depends on the type they are used at, as a function of that type.
   *
   * `COND`, `PAIR`, `FST` and `SND` are each one constant at every type, and a [[Model.Mapping]]
   * carries the type of its argument, so none of the four is a value until the type is known.
   * Nothing where the type is not one the constant has.
   */
  families: Map[String, Type => Option[Model.Value]] = Map.empty
) {

  /** Whether every value of the type is held exactly: a type listed, or a pair of such types. */
  def holdsExactly(ty: Type): Boolean = ty match {
    case TyApp(Pairs.TypeName, components) => components.forall(holdsExactly)
    case other => exactTypes.contains(other)
  }

  /** The elements of a declared type, or `None` when the model does not bound it. */
  def carrierOf(name: String): Option[Vector[Model.Value]] =
    carriers.get(name).filter(_ > 0).map(size => Vector.tabulate(size)(Model.Element(name, _)))

  /** The same model with one more constant interpreted. */
  def interpreting(name: String, value: Model.Value): Model =
    copy(constants = constants.updated(name, value))

  /** The same model with a declared type given a size. */
  def sizing(typeName: String, size: Int): Model =
    copy(carriers = carriers.updated(typeName, size))
}

object Model {

  /**
   * What a term can denote.
   *
   * `Mapping` holds a function rather than a table because the domain may be `real`, where there is
   * no table to hold. Two of them are compared by [[Evaluate]] at every point of their domain when
   * that domain is finite, and not at all when it is not: `==` on a `Mapping` compares two closures
   * and is never the question anybody meant to ask.
   */
  sealed trait Value

  /** A proposition's value. */
  final case class Truth(value: Boolean) extends Value

  /**
   * A real, as far as a `Double` is one. See the note above.
   *
   * **Finite by construction**, and the constructor is private so that this is a property of the
   * type rather than of every operation that produces one. A `Double` past its range is an infinity
   * and an undefined operation is a NaN, and neither is a real: what one of them does to a
   * comparison is erratic rather than merely wrong, measured on 2026-11-12 (card `2dc227a8`). The
   * tolerance of [[Evaluate.indistinguishable]] scales by the larger magnitude, so an infinite
   * operand admits any difference and `x * x = 0` at `x = 1e200` came back true; while
   * `x * x + neg (x * x)` there is `Inf - Inf`, a NaN that every comparison answers false, so a
   * claim that is a theorem came back false, which is the model refuting a theorem. Where the
   * arithmetic leaves the reals the model has no value, and every caller already skips such a
   * point. `EvaluateSpec` holds both directions and the control beside them.
   *
   * Until then `Power`, `Sum`, `Prod` and `real_of_num` checked for this one by one and addition,
   * multiplication and `inv` did not, which is how a guard written per operation ends.
   *
   * == How far it may be from the real it stands for ==
   *
   * `error` bounds the distance between `value` and the real the term denotes at the sampled
   * point. A sample is the real it is, so its error is nought; every operation of [[Model.Reals]]
   * and [[Model.Numbers]] adds what it inherits from its arguments to its own rounding. Two reals
   * nearer than their errors allow are not told apart, whatever their magnitude, and
   * `Evaluate.compared` has no answer about them.
   *
   * It exists since 2026-12-22, and a tolerance does not replace it. On that day the definitions of
   * the chain began to be unfolded here, and the library guard came back with two theorems refuted:
   * `cosh x * cosh x - sinh x * sinh x = 1` at `x = 93.4`, where two numbers near `1e80` are
   * subtracted, and `EXP_CONVOLUTION` at `x = 39.1, y = -5.7`, an alternating sum of large terms.
   * What is lost there is proportional to the size of what was subtracted, which the result no
   * longer shows, so no tolerance read off the result can cover it.
   *
   * It is a second parameter list so that it is no part of what a quantity **is**: two of one value
   * are equal, and a pattern reads the value alone.
   */
  final case class Quantity private (value: Double)(val error: Double) extends Value {

    /** Exact: a `Double` holds the negation of every value it holds. */
    def unary_- : Quantity = new Quantity(-value)(error)
  }

  object Quantity {

    /** The real `value` is, exactly, or `None` when it is an infinity or a NaN. */
    def of(value: Double): Option[Quantity] = within(value, 0.0)

    /** A real no farther than `error` from `value`; an error that is not a number bounds nothing. */
    def within(value: Double, error: Double): Option[Quantity] =
      if (value.isNaN || value.isInfinite) None
      else Some(new Quantity(value)(if (error.isNaN) Double.PositiveInfinity else error))

    /** The nearest `Double` to a real that need not be one. */
    def rounded(value: Double): Option[Quantity] = within(value, rounding(value))

    val Zero: Quantity = new Quantity(0.0)(0.0)
    val One: Quantity = new Quantity(1.0)(0.0)

    /** Public whatever the constructor is, as `kernel.TyApp` says, so it checks as well. */
    def fromProduct(product: Product): Quantity = product.productIterator.toList match {
      case List(value: Double) =>
        of(value).getOrElse(throw new IllegalArgumentException(s"not a real: $value"))
      case _ => throw new IllegalArgumentException(s"not the fields of a quantity: $product")
    }
  }

  /** The `index`-th inhabitant of a declared type, and nothing else is known about it. */
  final case class Element(carrier: String, index: Int) extends Value

  /**
   * A natural number, exactly, and not an [[Element]] of a carrier called `num`.
   *
   * The distinction is the one [[Element]]'s own line makes: an element of a declared type is
   * opaque, two of them are compared by index and nothing else is known, and that is what makes a
   * carrier safe to enumerate. A natural number is the opposite: `NUM_ADD` has to be able to add
   * two of them, and reusing `Element` for that would quietly make one of the two sentences false.
   *
   * `BigInt` rather than `Int` because nothing here bounds it. What **is** bounded is what the
   * functions over it will compute: see [[Model.Terms]].
   */
  final case class Whole(value: BigInt) extends Value

  /**
   * An integer, exactly, and not the pair of naturals that stands for it.
   *
   * `int` is a quotient: an integer **is** the class of the pairs `(a, b)` with one difference
   * `a - b`, and `INT_OF_PAIR_repr` is a choice among the pairs of a class. Holding a pair here
   * would give that choice a value, and `FST (INT_OF_PAIR_repr 0) = 0` would come back true or false
   * where the chain proves neither. So the class is held, as its difference, and the
   * representative has no value.
   */
  final case class Signed(value: BigInt) extends Value

  /**
   * A pair, by its two components, which `PAIR_INJECTIVE` and `PAIR_SURJECTIVE` say is all it is.
   *
   * A complex number is held as the pair of reals it is carved from: `mk_complex` and
   * `dest_complex` are inverse bijections on **every** pair, the predicate the type is carved by
   * being `\p. T`. A two by two matrix is a pair of pairs by its own definition.
   */
  final case class Couple(first: Value, second: Value) extends Value

  /** A function, with the type of its argument, which is what makes it comparable. */
  final case class Mapping(domain: Type, apply: Value => Option[Value]) extends Value

  private val real: Type = TyApp(Real.TypeName, Nil)
  private val natural: Type = TyApp(Natural.TypeName, Nil)
  private val integer: Type = TyApp(Integer.TypeName, Nil)
  private val complex: Type = TyApp(Complex.TypeName, Nil)

  /**
   * How many terms of a sum, a product or a power this model will compute before declining.
   *
   * A bound and not a limit of the arithmetic. `Sum f n` at an `n` of a million is a million
   * evaluations of the summand, and a screening loop asking for one has stopped being a screen. A
   * point past this is a point where the question was not asked, which every caller here already
   * knows how to skip.
   */
  val Terms: Int = 2000

  /** A one-argument function on reals, undefined where `operation` says so. */
  private def unary(operation: Quantity => Option[Value]): Value =
    Mapping(real, {
      case argument: Quantity => operation(argument)
      case _ => None
    })

  /** A two-argument function on reals, curried as the logic curries it. */
  def binary(operation: (Quantity, Quantity) => Option[Value]): Value =
    unary(left => Some(unary(right => operation(left, right))))

  /**
   * The rounding of one correctly rounded operation, half a unit in the last place. A whole unit is
   * charged for the functions of `math`, which promise no better than that. Never nought, which
   * half the least `Double` would round to, so that a product near `1e-313` is not called exact.
   */
  private def rounding(value: Double): Double = math.max(math.ulp(value) / 2, Double.MinPositiveValue)

  /**
   * The rounding of an operation whose remainder is at hand, which is nought where the remainder is.
   *
   * An error of nought is a statement that the value is the real, and it is what
   * `Evaluate.compared` needs before it lets two reals of one value refute a claim, so `4 + 1` and
   * `1 * 1` have to be able to say it. Charging every operation half a unit was harmless while a
   * coincidence was taken for equality whatever the errors were, and stopped being so then.
   */
  private def rounding(value: Double, remainder: Double): Double =
    if (remainder == 0.0) 0.0 else rounding(value)

  /**
   * What an operation inherits from its arguments, never nought where one of them has an error.
   *
   * Two errors multiply, and one is divided by the square of a size, so a bound that is not nought
   * can leave the range of a `Double`: `x + exp (-x) - x` is nought to within `8e-15` at `x = 93.4`,
   * and to the thirtieth power that is `1e-424`, which reads as an error of nought and calls the
   * power exactly nought. The least `Double` is a bound there, being more than what was lost.
   */
  private def inherited(moved: Double, arguments: Quantity*): Double =
    if (moved == 0.0 && arguments.exists(_.error > 0.0)) Double.MinPositiveValue else moved

  /**
   * The magnitude above which the remainder of a product is itself a `Double`. The remainder is a
   * multiple of the product's last place squared, some 106 binary places under it, and the least
   * `Double` is `2^-1074`; under this a remainder of nought may be one that underflowed.
   */
  private val Remaindered: Double = math.pow(2.0, -960)

  /** `left * right - product`, or not a number where a `Double` could not hold it. */
  private def remainder(left: Double, right: Double, product: Double): Double =
    if (left == 0.0 || right == 0.0) -product
    else if (product.abs < Remaindered) Double.NaN
    else java.lang.Math.fma(left, right, -product)

  /**
   * A sum, whose remainder Knuth's two-sum gives exactly in `Double` whatever the two magnitudes
   * are. A sum that is nought was not rounded, which is what keeps `x - x` exact.
   */
  private def added(left: Quantity, right: Quantity): Option[Quantity] = {
    val sum = left.value + right.value
    val taken = sum - left.value
    val lost = (left.value - (sum - taken)) + (right.value - taken)
    Quantity.within(sum, left.error + right.error + rounding(sum, lost))
  }

  /** `1 / x`, with no value where the argument is not told apart from nought. */
  private def inverted(argument: Quantity): Option[Quantity] = {
    val size = argument.value.abs
    if (size == 0.0 && argument.error == 0.0) Some(Quantity.Zero)
    else if (size <= argument.error) None
    else {
      val inverse = 1.0 / argument.value
      Quantity.within(
        inverse,
        // Divided twice and not by the product of the two sizes, which is infinite from `1e155` up
        // and would leave the error at nought.
        inherited(argument.error / size / (size - argument.error), argument) +
          rounding(inverse, remainder(inverse, argument.value, 1.0))
      )
    }
  }

  /** A function of `math` of a real, whose value moves by at most `moved` over the argument's error. */
  private def computed(value: Double, moved: Double): Option[Quantity] =
    Quantity.within(value, moved + math.ulp(value))

  /**
   * The same, except at the one argument where the function takes a value a `Double` holds.
   *
   * A claim that is false only where a bound is attained is false exactly there: `1 - x * x / 2 <
   * cos x` fails at nought and nowhere else, and a unit charged to `cos 0` hides it.
   */
  private def attaining(argument: Quantity, at: Double, value: Quantity)(
    elsewhere: => Option[Quantity]
  ): Option[Quantity] =
    if (argument.value == at && argument.error == 0.0) Some(value) else elsewhere

  /**
   * A value as a reader checks it, which is the last place a constructor name belongs.
   *
   * `Quantity(1.97)` is what the model carries and `1.97` is what somebody verifies by hand. The
   * case that makes this worth a method rather than a `toString` is [[Mapping]]: a sampled summand
   * is a closure, and a witness printed as `Mapping(num,Lambda$0x78000150e898@13cd7ea5)` is a
   * rumour rather than a counterexample. A function of the naturals is shown by its first few
   * values, which is what a reader would ask it for anyway.
   */
  def show(value: Value): String = value match {
    case Quantity(quantity) => quantity.toString
    case Whole(whole) => whole.toString
    case Truth(truth) => truth.toString
    case Signed(integer) => integer.toString
    case Couple(first, second) => s"(${show(first)}, ${show(second)})"
    case Element(carrier, index) => s"$carrier#$index"
    case Mapping(domain, apply) if domain == natural =>
      (0 until Shown)
        .map(index => apply(Whole(index)).map(show).getOrElse("?"))
        .mkString("<", ", ", ", ...>")
    case Mapping(domain, _) => s"a function of $domain"
  }

  /** How many values of a sampled function [[show]] prints before giving up on the reader. */
  private val Shown: Int = 4

  /** A one-argument function on the naturals, undefined where `operation` says so. */
  def onWhole(operation: BigInt => Option[Value]): Value =
    Mapping(natural, {
      case Whole(argument) => operation(argument)
      case _ => None
    })

  /** A two-argument function on the naturals, curried as the logic curries it. */
  def onWholePair(operation: (BigInt, BigInt) => Option[Value]): Value =
    Mapping(natural, {
      case Whole(left) =>
        Some(Mapping(natural, {
          case Whole(right) => operation(left, right)
          case _ => None
        }))
      case _ => None
    })

  /** A one-argument function on the integers, undefined where `operation` says so. */
  private def onSigned(operation: BigInt => Option[Value]): Value =
    Mapping(integer, {
      case Signed(argument) => operation(argument)
      case _ => None
    })

  /** A two-argument function on the integers, curried as the logic curries it. */
  private def onSignedPair(operation: (BigInt, BigInt) => Option[Value]): Value =
    onSigned(left => Some(onSigned(right => operation(left, right))))

  /** A one-argument function on the complex numbers, given the two parts. */
  private def onComplex(operation: (Quantity, Quantity) => Option[Value]): Value =
    Mapping(complex, {
      case Couple(re: Quantity, im: Quantity) => operation(re, im)
      case _ => None
    })

  /**
   * The intended model of the reals: the seven constants every other constant of the reals is
   * defined from.
   *
   * `sub`, `div`, `le` and the two numeral bits are absent on purpose. They are definitional
   * extensions, so the theory already says what they mean, and [[Evaluate]] unfolds them. Writing
   * them here as well would be a second statement of the same thing, free to disagree with the
   * first.
   *
   * == `inv 0` is zero, because the chain proves it is ==
   *
   * Since `docs/adr/0053` the reals are the cuts, `inv` is the inverse on cuts, and `inv 0 = 0` is a
   * theorem of the chain resting on its three axioms and on none of the sixteen
   * (`theories.InverseAtZeroSpec`). The model answers what the chain proves, so a point that
   * falsifies a claim here falsifies it in the chain's own reals, and no theorem can be refuted at
   * zero. The reals publish it as `REAL_INV_ZERO`, beside the sixteen (`docs/adr/0095`), and
   * nothing here depends on where it is published.
   *
   * The two alternatives, and why each is wrong rather than weaker:
   *
   *  - `Infinity`, which is what `1.0 / 0.0` gives if nothing intervenes. It is not a real, and
   *    what it does to answers is worse than wrong because it is erratic, measured on 2026-11-10:
   *    `inv 0 = 0` comes back **true**, by accident, since [[Evaluate.indistinguishable]] scales
   *    its tolerance by the larger magnitude and an infinite scale admits any difference; while
   *    `x * inv x * x = x` at zero is `NaN`, which every comparison answers false, so a theorem
   *    comes back false there. `tools/verify/perturb-inverse-at-zero.sh` reproduced both that day.
   *    Since 2026-11-12 neither can happen, here or anywhere: [[Model.Quantity.of]] refuses an
   *    infinity, so this alternative would now be the next one, a point without a value (card
   *    `2dc227a8`).
   *  - Undefined, which is what this was until 2026-11-10 (card `354256d9`). It matched the theory
   *    while `MUL_INVERSE`, true only under `~(x = 0)`, was all the theory said; afterwards it said
   *    nothing where the chain says something, so every point reaching `inv 0` was skipped and a
   *    claim false only there was never asked.
   *
   * **What it does not cover is the arithmetic, and the limit is the one `Double` always had.** The
   * test is on the computed argument, so a value that is exactly `0.0` by underflow while the exact
   * one is not gets zero here, and a value that should be zero and is a rounding residue gets its
   * huge reciprocal. The second was already true before this changed, and ended on 2026-12-22: such
   * a residue is no larger than its own [[Quantity.error]], and a reciprocal of what is not told
   * apart from nought has no value. The first is new: before, it was a skipped point. Neither arises from the samples [[Discovery.coordinate]] draws, which lie
   * in `[-3, 3]` and are never exactly zero, so a point reaches `inv 0` only through a term that
   * computes zero exactly, such as `x - x`, or a written `0`. The refutation search draws farther
   * since 2026-12-11, and a product, a power or an exponential that underflows has no value rather
   * than a nought, which keeps the first case from arising there either.
   */
  val Reals: Model = Model(
    carriers = Map.empty,
    constants = Map(
      Real.Zero -> Quantity.Zero,
      Real.One -> Quantity.One,
      Real.Addition -> binary(added),
      Real.Multiplication -> binary(multiplied),
      Real.Negation -> unary(argument => Some(-argument)),
      // The test for nought is on the computed argument and is exact, so a value a rounding away
      // from nought has its large reciprocal or, where its error reaches nought, none.
      Real.Inverse -> unary(inverted),
      // Strict below the tolerance the screening uses everywhere else, so that `<` and `=` cannot
      // both be true of one pair: within the tolerance the two are equal and neither is less.
      Real.Order -> binary((left, right) => Evaluate.strictlyLess(left, right).map(Truth.apply))
    )
  )

  /**
   * The reals as [[Reals]] has them, and the naturals beside them.
   *
   * Until 2026-09-11 there was only the first, and the consequence was measured rather than
   * suspected: of the 116 proposals `Propose.standard.audit` produces, **nineteen name a constant of
   * the `num` side and not one of them was decided either way**. Fifteen came back `Open` and four
   * `Unreadable`, and reading the fifteen by hand, every one of them was false at a small point.
   * `Evaluate` was doing the right thing and `Refutation` was doing the right thing; half the
   * library was simply outside what either could ask about.
   *
   * == There is no carrier for `num`, and that is the decision ==
   *
   * A finite carrier would make a universal over `num` enumerable, and it would make this model
   * **lie**: with a successor that saturates at the top element, `!n. ~(SUC n = n)` comes back
   * false, and a refutation of a theorem is the one output this repository must never produce. With
   * a successor that is undefined at the top, no universal that mentions it has a value at all,
   * which is honest and useless.
   *
   * So `num` is treated the way `real` already is: not enumerated, **sampled** by whoever is doing
   * the sampling, and a point that is found is a genuine natural number and therefore a genuine
   * witness. `Refutation.grid` is where the points come from and `Refutation.whole` is the sequence.
   *
   * == What each constant is, and where it declines ==
   *
   * `ZERO`, `SUC`, `NUM_ADD`, `NUM_MUL`, `NUM_LE` and `NUM_LT` are exact on `BigInt` and total,
   * and so are `NUM_ONE`, `NUM_BIT0` and `NUM_BIT1`, which are what a numeral at `num` is made of.
   * Those three were missing until 2026-11-12 (card `3c9417ce`): `Peano` gained them on 2026-09-12
   * and nothing here followed, so `1:num` had no value, every claim writing a digit at `num` was
   * skipped at every point, and `!n:num. n + 1 = n` came back `NeverAsked` from 100 points while
   * `!n:num. SUC n = n` came back refuted at 4. `real_of_num` crosses into the reals and is therefore as good as a `Double`, which is the same
   * bargain the rest of this file makes. `Sum`, `Power` and `Prod` are computed from their
   * recurrences and decline past [[Terms]], and `Power` also declines where the answer overflows a
   * `Double`: an infinity is not a value, and a caller that read one as a number would have a
   * witness made of nothing.
   *
   * == Why not unfold the definitions instead ==
   *
   * Every constant here is **defined** rather than declared, so in principle `Evaluate` could unfold
   * each one and never need a model. In practice it cannot: they are defined through the recursion
   * theorem, whose body is a choice over a predicate, and choice is not something a model of this
   * shape computes. Measured before this was written: `Evaluate.over(chain.reals, ...)` holds five
   * definitions, `BIT0`, `BIT1`, `div`, `le` and `sub`, so every name below falls through to the
   * model rather than being shadowed by an unfolding that cannot finish.
   *
   * **The definitions that do compute are unfolded, since 2026-12-22, and none of them is written
   * here.** `MAT_MUL` is written with `FST` and `SND`, `complex_mul` with `Re` and `Im`, `NUM_CODE`
   * with `NUM_TRI`: given the few constants under them that are choices, the chain's own equations
   * are the interpretation, and `Evaluate.over(chain)` reads them where this model has no value.
   */
  val Numbers: Model = Model(
    // The operations on `num` and the numeral encoding, and nothing else: `real_of_num`, `Sum`,
    // `Power` and `Prod` all produce a `Double`, so a claim that mentions one of them is evidence
    // rather than a decision, however exact its naturals were on the way in.
    exact = Set(
      Natural.NumberZero,
      Natural.NumberSuccessor,
      Peano.NumeralOne,
      Peano.NumeralBit0,
      Peano.NumeralBit1,
      Peano.Addition,
      Peano.Multiplication,
      Peano.Predecessor,
      Peano.Subtraction,
      Peano.NonStrictOrder,
      Peano.StrictOrder,
      Peano.Exponentiation,
      Modular.DivName,
      Modular.ModName,
      Modular.DividesName,
      Modular.GcdName,
      Modular.PrimeName,
      Modular.ValuationName,
      Modular.CongruenceName,
      Coding.FactorialName,
      Numbering.TriangleName,
      Numbering.FirstName,
      Numbering.SecondName,
      Numbering.TagName,
      Numbering.PayloadName,
      Integer.Projection,
      Integer.Addition,
      Integer.Negation,
      Integer.Multiplication,
      Integer.AtMost,
      Integer.Divides,
      Classical.Conditional,
      Pairs.Pairing,
      Pairs.First,
      Pairs.Second
    ),
    exactTypes = Set(natural, integer, Type.Bool),
    families = Map(
      // `COND p a b` is chosen by a predicate exactly one value satisfies, whichever `p` is, so it
      // is total at every type. Both branches are evaluated before this is asked, as every
      // argument is, so a condition or a branch without a value leaves the whole without one.
      Classical.Conditional -> (ty =>
        Type.destFun(ty).flatMap { case (_, branches) => Type.destFun(branches) }.map { case (branch, _) =>
          Mapping(Type.Bool, {
            case Truth(holds) =>
              Some(Mapping(branch, first => Some(Mapping(branch, second => Some(if (holds) first else second)))))
            case _ => None
          })
        }
      ),
      Pairs.Pairing -> (ty =>
        for {
          (first, rest) <- Type.destFun(ty)
          (second, _) <- Type.destFun(rest)
        } yield Mapping(first, left => Some(Mapping(second, right => Some(Couple(left, right)))))
      ),
      // Each a choice whose predicate one value satisfies, since every pair is a `PAIR` of its two
      // components and of nothing else: total on every pair.
      Pairs.First -> projected(_.first),
      Pairs.Second -> projected(_.second)
    ),
    carriers = Reals.carriers,
    constants = Reals.constants ++ Map(
      Natural.NumberZero -> Whole(0),
      Natural.NumberSuccessor -> onWhole(n => Some(Whole(n + 1))),
      // `NUM_ONE_SUC`, `NUM_BIT0_ADD` and `NUM_BIT1_SUC` are the three definitions, read as they are
      // stated: one, doubling, and the successor of doubling.
      Peano.NumeralOne -> Whole(1),
      Peano.NumeralBit0 -> onWhole(n => Some(Whole(n + n))),
      Peano.NumeralBit1 -> onWhole(n => Some(Whole(n + n + 1))),
      Peano.Addition -> onWholePair((left, right) => Some(Whole(left + right))),
      Peano.Multiplication -> onWholePair((left, right) => Some(Whole(left * right))),
      // Truncated at zero, exactly as `Peano` defines them, and the word "exactly" is the whole of
      // this line. `PRE` is defined by recursion with `PRE ZERO = ZERO` and `NUM_SUB` by iterating
      // it, so `NUM_SUB 0 1` is `0` and `NUM_ZERO_SUB` is a theorem. A plain `BigInt` subtraction
      // here would answer `-1`, and the model would then hand back a counterexample to a theorem,
      // which is the one thing an untrusted model must never be able to do.
      //
      // They are in `exact` for the reason the six above are: both are total on `BigInt` at these
      // definitions, so a point found among them is a refutation and not evidence. Before this they
      // were absent, and `Propose` reported two demonstrably false proposals about them as
      // `Unreadable` — "I could not ask" where the honest answer was a witness.
      Peano.Predecessor -> onWhole(n => Some(Whole(if (n <= 0) BigInt(0) else n - 1))),
      Peano.Subtraction ->
        onWholePair((left, right) => Some(Whole(if (left <= right) BigInt(0) else left - right))),
      Peano.NonStrictOrder -> onWholePair((left, right) => Some(Truth(left <= right))),
      Peano.StrictOrder -> onWholePair((left, right) => Some(Truth(left < right))),
      // The arithmetic of `Modular`, each read off the definition it is introduced by, and each
      // **total exactly where the definition is**. Quotient and remainder at a zero modulus are
      // `0` and `m`, which `DivAtZero` and `ModAtZero` prove. The greatest common divisor of `0`
      // and `0`, and the valuation at `p = 1` or at `n = 0`, are a choice over an empty set,
      // about which nothing is provable, so they have **no value** here: any number would let
      // this model refute a statement the chain cannot refute, which is the one output an
      // untrusted model must never produce.
      //
      // The valuation at `p = 0` and `0 < n` has no value here either, and there the definition
      // does determine one, `0`: `0^0` is one and divides `n`, and `0^1` does not. Leaving it out is
      // safe, since a point without a value is skipped and refutes nothing.
      Peano.Exponentiation -> onWholePair((base, exponent) =>
        Option.when(exponent <= Terms && base.bitLength.toLong * exponent.toLong <= Bits)(
          Whole(base.pow(exponent.toInt))
        )
      ),
      Modular.DivName ->
        onWholePair((m, n) => Some(Whole(if (n == 0) BigInt(0) else m / n))),
      Modular.ModName ->
        onWholePair((m, n) => Some(Whole(if (n == 0) m else m % n))),
      Modular.DividesName ->
        onWholePair((a, b) => Some(Truth(if (a == 0) b == 0 else b % a == 0))),
      Modular.GcdName ->
        onWholePair((a, b) => Option.when(a != 0 || b != 0)(Whole(a.gcd(b)))),
      Modular.PrimeName -> onWhole(n => Option.when(n < Trial * Trial)(Truth(prime(n)))),
      Modular.ValuationName -> onWholePair((p, n) =>
        Option.when(p > 1 && n > 0)(Whole(Iterator.iterate(n)(_ / p).takeWhile(_ % p == 0).size))
      ),
      // `m` and `k` are congruent when `m + n i = k + n j` for some naturals `i` and `j`, which at
      // a zero modulus says `m = k`. Total.
      Modular.CongruenceName -> Mapping(natural, {
        case Whole(n) => Some(onWholePair((m, k) => Some(Truth(if (n == 0) m == k else (m - k) % n == 0))))
        case _ => None
      }),
      // A recurrence with one solution, `0! = 1` and `(n+1)! = n! (n+1)`, declining past [[Terms]].
      Coding.FactorialName ->
        onWhole(n => Option.when(n <= Terms)(Whole(Factorials(n.toInt)))),
      // The pairing `T(a + b) + a` and its inverses. `NUM_PAIR` and `NUM_CODE` are unfolded and
      // only the triangle under them is computed here, declining past the size a power declines
      // at: a code nested ten deep has a thousand times the bits of its leaves. Every natural is a
      // pair (`NUM_PAIR_ONTO`), so its two projections are total; nought is **not** a code, so its
      // tag and its payload are a choice over an empty set and have no value.
      Numbering.TriangleName ->
        onWhole(n => Option.when(n.bitLength.toLong * 2 <= Bits)(Whole(n * (n + 1) / 2))),
      Numbering.FirstName -> onWhole(n => Some(Whole(unpaired(n)._1))),
      Numbering.SecondName -> onWhole(n => Some(Whole(unpaired(n)._2))),
      Numbering.TagName -> onWhole(n => Option.when(n > 0)(Whole(unpaired(n - 1)._1))),
      Numbering.PayloadName -> onWhole(n => Option.when(n > 0)(Whole(unpaired(n - 1)._2))),
      // The integers as differences: `INT_OF_PAIR` sends a pair to its class, and each operation
      // below is defined through a chosen representative of each argument and does not depend on
      // the choice, which is what `INT_ADD_PAIRS`, `INT_NEG_PAIR`, `INT_MUL_PAIRS`, `INT_LE_PAIRS`
      // and `INT_REAL_PAIR` prove. The choice itself, `INT_OF_PAIR_repr`, is absent on purpose:
      // see [[Signed]]. `INT_ZERO`, `INT_ONE` and `INT_OF_NUM` unfold.
      Integer.Projection -> Mapping(TyApp(Pairs.TypeName, List(natural, natural)), {
        case Couple(Whole(left), Whole(right)) => Some(Signed(left - right))
        case _ => None
      }),
      Integer.Addition -> onSignedPair((left, right) => Some(Signed(left + right))),
      Integer.Negation -> onSigned(argument => Some(Signed(-argument))),
      Integer.Multiplication -> onSignedPair((left, right) => Some(Signed(left * right))),
      Integer.AtMost -> onSignedPair((left, right) => Some(Truth(left <= right))),
      Integer.Divides ->
        onSignedPair((left, right) => Some(Truth(if (left == 0) right == 0 else right % left == 0))),
      Inclusion.Name -> onSigned(embedded),
      // The complex numbers: the bijection with the pairs of reals, and the two constants whose
      // definitions do not compute. Everything else about them, `COMPLEX`, `Re`, `Im` and the
      // arithmetic, unfolds to these. The argument of nought is **any** angle, since nought is
      // `0 * cis y` whatever `y` is, so it is a choice the chain does not pin down and has no value
      // here; and an angle a rounding away from a whole turn has none either, `2 * pi` being
      // outside the interval the definition chooses from.
      Complex.Abstraction -> Mapping(TyApp(Pairs.TypeName, List(real, real)), Some(_)),
      Complex.Representation -> Mapping(complex, Some(_)),
      Complex.Power -> onComplex((re, im) => Some(onWhole(exponent => raised(re, im, exponent)))),
      Complex.Argument -> onComplex { (re, im) =>
        val angle = math.atan2(im.value, re.value)
        val turned = if (angle < 0) angle + 2 * math.Pi else angle
        val size = math.hypot(re.value, im.value)
        val slack = re.error + im.error
        // The angle jumps by a whole turn across the positive axis, so a point not told apart from
        // it has no value unless it is exactly on it.
        val jump = re.value > 0 && im.value.abs <= im.error && im.error > 0
        // On the positive axis exactly, the angle is nought exactly.
        if (re.value > re.error && im.value == 0.0 && im.error == 0.0) Some(Quantity.Zero)
        else
          Option.when(size > slack && !jump && turned < 2 * math.Pi)(turned)
            .flatMap(computed(_, 2 * slack / (size - slack) + math.ulp(2 * math.Pi)))
      },
      // The root that is not negative, where there is one; `complex_norm` unfolds to it.
      Root.SquareRoot -> unary { argument =>
        val root = math.sqrt(argument.value)
        if (argument.error == 0.0)
          Option.when(argument.value >= 0)(root)
            .flatMap(value => Quantity.within(value, rounding(value, remainder(value, value, argument.value))))
        else Option.when(argument.value > argument.error)(root).flatMap(computed(_, argument.error / root))
      },
      // The magnitudes and the transcendental functions, as good as a `Double` and no better,
      // which is the bargain every other real here makes. `max` is a choice in its definition and
      // `min` and `abs` are written through it, so none of the three unfolds; `pi`, `sin`, `cos`
      // and `exp` are limits. `ln` is the real whose exponential is its argument **where there is
      // one**, and at a non-positive argument there is none and nothing is provable, so it has no
      // value there.
      Magnitude.MaxName -> binary((left, right) =>
        Quantity.within(left.value max right.value, left.error max right.error)),
      Magnitude.MinName -> binary((left, right) =>
        Quantity.within(left.value min right.value, left.error max right.error)),
      Magnitude.AbsName -> unary(argument => Quantity.within(argument.value.abs, argument.error)),
      Circle.PiName -> Quantity.rounded(math.Pi).get,
      Transcendental.Sine -> unary(argument =>
        attaining(argument, 0.0, Quantity.Zero)(computed(math.sin(argument.value), argument.error))),
      Transcendental.Cosine -> unary(argument =>
        attaining(argument, 0.0, Quantity.One)(computed(math.cos(argument.value), argument.error))),
      // Never nought, so a nought is an underflow and not the exponential: `exp (-845)` is `0.0`
      // in a `Double`, and a model answering with it refuted `EXP_POSITIVE` on 2026-12-11.
      Transcendental.Exponential -> unary { argument =>
        val power = math.exp(argument.value)
        attaining(argument, 0.0, Quantity.One)(
          Option.when(power != 0.0)(power).flatMap(computed(_, power * math.expm1(argument.error)))
        )
      },
      Transcendental.Logarithm -> unary(argument =>
        attaining(argument, 1.0, Quantity.Zero)(
          Option.when(argument.value > argument.error)(math.log(argument.value))
            .flatMap(computed(_, argument.error / (argument.value - argument.error)))
        )
      ),
      Peano.EmbeddingName -> onWhole(embedded),
      Series.PowerName -> Mapping(real, {
        case base: Quantity => Some(onWhole(exponent => raised(base, exponent)))
        case _ => None
      }),
      Series.SumName -> folded(Quantity.Zero, added),
      Series.ProdName -> folded(Quantity.One, multiplied)
    )
  )

  /**
   * How large a natural power this model computes, in bits, before declining. A bound for the
   * reason [[Terms]] is one: a screen that computes a number of a million digits has stopped being
   * a screen.
   */
  private val Bits: Long = 1L << 16

  /**
   * Below what square this model decides primality, by trial division and therefore exactly. Past
   * it there is no value rather than a probable one, since a wrong "composite" would refute a
   * theorem, and the sampled naturals are small anyway.
   */
  private val Trial: BigInt = BigInt(1) << 20

  /** The factorials up to [[Terms]], once: a series at `n` asks for each of them at every point. */
  private lazy val Factorials: Vector[BigInt] =
    (1 to Terms).scanLeft(BigInt(1))(_ * _).toVector

  /** A whole number as a real, rounded only where a `Double` does not hold it. */
  private def embedded(n: BigInt): Option[Quantity] =
    if (n.isValidLong && n.toLong.abs <= (1L << 53)) Quantity.of(n.toDouble) else Quantity.rounded(n.toDouble)

  /** The `a` and the `b` with `T(a + b) + a = n`, where `T` is the triangular number. */
  private def unpaired(n: BigInt): (BigInt, BigInt) = {
    val sum = (BigInt((n * 8 + 1).bigInteger.sqrt) - 1) / 2
    val first = n - sum * (sum + 1) / 2
    (first, sum - first)
  }

  /** A projection of a pair, at whatever type of pair it is used. */
  private def projected(component: Couple => Value): Type => Option[Value] = ty =>
    Type.destFun(ty).map { case (pair, _) =>
      Mapping(pair, {
        case couple: Couple => Some(component(couple))
        case _ => None
      })
    }

  private def prime(n: BigInt): Boolean =
    n > 1 && Iterator.iterate(BigInt(2))(_ + 1).takeWhile(d => d * d <= n).forall(n % _ != 0)

  /**
   * A product, or nothing where it underflowed: two factors neither of which is nought whose
   * `Double` product is.
   *
   * The other edge of the one `Quantity.of` guards. An infinity is a `Double` that is not a real,
   * and a nought from factors that are not nought is a real that is not the product: past about
   * `1e-308` the arithmetic rounds a magnitude away, and what is left is a value the exact product
   * cannot have. It could not arise while every sample lay in `[-3, 3]`; since 2026-12-11 the
   * refutation search draws magnitudes up to a thousand, and a power or an exponential of those
   * reaches it. The same reading is applied by `exp` and by [[raised]], which are the other two
   * operations here whose exact result is never nought from arguments that are not.
   */
  private def multiplied(left: Quantity, right: Quantity): Option[Quantity] = {
    val product = left.value * right.value
    // A nought known exactly makes the product exactly nought, whatever the other factor's error.
    if ((left.value == 0.0 && left.error == 0.0) || (right.value == 0.0 && right.error == 0.0)) Some(Quantity.Zero)
    else if (product == 0.0 && left.value != 0.0 && right.value != 0.0) None
    else
      Quantity.within(
        product,
        inherited(
          left.value.abs * right.error + right.value.abs * left.error + left.error * right.error,
          left,
          right
        ) + rounding(product, remainder(left.value, right.value, product))
      )
  }

  /** `base ^ exponent`, declining where the exponent is unreasonable or the answer is not a number. */
  private def raised(base: Quantity, exponent: BigInt): Option[Value] =
    if (exponent < 0 || exponent > Terms) None
    else if (exponent == 0) Some(Quantity.One)
    else if (base.value == 0.0) Quantity.within(0.0, inherited(math.pow(base.error, exponent.toDouble), base))
    else
      squared(base, exponent.toInt).orElse {
        val power = math.pow(base.value, exponent.toDouble)
        Option.when(power != 0.0)(power)
          .flatMap(computed(_, power.abs * math.expm1(exponent.toDouble * math.log1p(base.error / base.value.abs))))
      }

  /**
   * `base ^ exponent` where a `Double` holds it, by squaring, and nothing as soon as a step rounds.
   *
   * `math.pow` does not say when it was exact, and a claim false only where a power is attained,
   * `x < 0 ==> ~(Power x 2 = 1)` at minus one, wants to know. Every step here has fewer digits than
   * the power it is a factor of, so none rounds where the power is held; and a sample has fifty-three
   * digits, so off the ties the first square ends it.
   */
  private def squared(base: Quantity, exponent: Int): Option[Quantity] = {
    def exact(product: Option[Quantity]): Option[Quantity] = product.filter(_.error == 0.0)

    @annotation.tailrec
    def go(running: Quantity, square: Quantity, left: Int): Option[Quantity] = {
      val taken = if (left % 2 == 1) exact(multiplied(running, square)) else Some(running)
      if (left == 1) taken
      else (taken, exact(multiplied(square, square))) match {
        case (Some(next), Some(twice)) => go(next, twice, left / 2)
        case _ => None
      }
    }

    exact(Some(base)).flatMap(go(Quantity.One, _, exponent))
  }

  /**
   * `z ^ exponent` by its recurrence, `z ^ 0 = 1` and `z ^ (n + 1) = z z ^ n`, declining past
   * [[Terms]] and where a product under- or overflows.
   */
  private def raised(re: Quantity, im: Quantity, exponent: BigInt): Option[Value] =
    if (exponent > Terms) None
    else
      (BigInt(0) until exponent)
        .foldLeft(Option((Quantity.One, Quantity.Zero))) { (running, _) =>
          for {
            (x, y) <- running
            direct <- multiplied(re, x)
            turned <- multiplied(im, y)
            crossed <- multiplied(re, y)
            swapped <- multiplied(im, x)
            real <- added(direct, -turned)
            imaginary <- added(crossed, swapped)
          } yield (real, imaginary)
        }
        .map { case (x, y) => Couple(x, y) }

  /**
   * `Sum` and `Prod`, which are the same fold over the same recurrence with a different unit.
   *
   * Both run from `0` up to but not including `n`, which is what the definitions in `Series` say and
   * is the off-by-one a reader should check first. A summand with no value at any index loses the
   * whole answer rather than being skipped, for the reason the quantifier gives in `Evaluate`:
   * passing over the one point where something fails is how a model comes back true about a claim
   * that is false.
   */
  private def folded(unit: Quantity, combine: (Quantity, Quantity) => Option[Quantity]): Value =
    Mapping(Type.fun(natural, real), {
      case Mapping(_, summand) =>
        Some(onWhole { length =>
          if (length < 0 || length > Terms) None
          else
            (BigInt(0) until length)
              .foldLeft(Option(unit)) { (running, index) =>
                for {
                  total <- running
                  value <- summand(Whole(index))
                  quantity <- value match {
                    case number: Quantity => Some(number)
                    case _ => None
                  }
                  combined <- combine(total, quantity)
                } yield combined
              }
        })
      case _ => None
    })
}
