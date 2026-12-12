package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.{Type, TyApp}
import garden.xeno.symbolum.theories.{Circle, Magnitude, Modular, Natural, Peano, Real, Series, Transcendental}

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
  exactTypes: Set[Type] = Set.empty
) {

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
   */
  final case class Quantity private (value: Double) extends Value

  object Quantity {

    /** The real `value` is, or `None` when it is an infinity or a NaN. */
    def of(value: Double): Option[Quantity] =
      if (value.isNaN || value.isInfinite) None else Some(new Quantity(value))

    val Zero: Quantity = new Quantity(0.0)
    val One: Quantity = new Quantity(1.0)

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

  /** A function, with the type of its argument, which is what makes it comparable. */
  final case class Mapping(domain: Type, apply: Value => Option[Value]) extends Value

  private val real: Type = TyApp(Real.TypeName, Nil)
  private val natural: Type = TyApp(Natural.TypeName, Nil)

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
  def unary(operation: Double => Option[Double]): Value =
    Mapping(real, {
      case Quantity(argument) => operation(argument).flatMap(Quantity.of)
      case _ => None
    })

  /** A two-argument function on reals, curried as the logic curries it. */
  def binary(operation: (Double, Double) => Option[Value]): Value =
    Mapping(real, {
      case Quantity(left) =>
        Some(Mapping(real, {
          case Quantity(right) => operation(left, right)
          case _ => None
        }))
      case _ => None
    })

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
   * zero. Whether that fact is also published under a name of the reals is a separate question
   * about the interface, and nothing here depends on how it is answered.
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
   * huge reciprocal. The second was already true before this changed. The first is new: before, it
   * was a skipped point. Neither arises from the samples [[Discovery.coordinate]] draws, which lie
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
      Real.Addition -> binary((left, right) => Quantity.of(left + right)),
      Real.Multiplication -> binary((left, right) => multiplied(left, right).flatMap(Quantity.of)),
      Real.Negation -> unary(argument => Some(-argument)),
      // Exact comparison on purpose: within the tolerance and away from zero the reciprocal is the
      // answer, and the tolerance belongs to equality between values, not to which branch runs.
      Real.Inverse -> unary(argument => Some(if (argument == 0.0) 0.0 else 1.0 / argument)),
      // Strict below the tolerance the screening uses everywhere else, so that `<` and `=` cannot
      // both be true of one pair: within the tolerance the two are equal and neither is less.
      Real.Order -> binary((left, right) => Some(Truth(Evaluate.strictlyLess(left, right))))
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
      Modular.ValuationName
    ),
    exactTypes = Set(natural, Type.Bool),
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
      // and `0` and the valuation outside `1 < p` and `0 < n` are a choice over an empty set,
      // about which nothing is provable, so they have **no value** here: any number would let
      // this model refute a statement the chain cannot refute, which is the one output an
      // untrusted model must never produce.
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
      // The magnitudes and the transcendental functions, as good as a `Double` and no better,
      // which is the bargain every other real here makes. `max` is a choice in its definition and
      // `min` and `abs` are written through it, so none of the three unfolds; `pi`, `sin`, `cos`
      // and `exp` are limits. `ln` is the real whose exponential is its argument **where there is
      // one**, and at a non-positive argument there is none and nothing is provable, so it has no
      // value there.
      Magnitude.MaxName -> binary((left, right) => Quantity.of(left max right)),
      Magnitude.MinName -> binary((left, right) => Quantity.of(left min right)),
      Magnitude.AbsName -> unary(argument => Some(argument.abs)),
      Circle.PiName -> Quantity.of(math.Pi).get,
      Transcendental.Sine -> unary(argument => Some(math.sin(argument))),
      Transcendental.Cosine -> unary(argument => Some(math.cos(argument))),
      // Never nought, so a nought is an underflow and not the exponential: `exp (-845)` is `0.0`
      // in a `Double`, and a model answering with it refuted `EXP_POSITIVE` on 2026-12-11.
      Transcendental.Exponential -> unary(argument => Some(math.exp(argument)).filter(_ != 0.0)),
      Transcendental.Logarithm -> unary(argument => Option.when(argument > 0)(math.log(argument))),
      Peano.EmbeddingName -> onWhole(n => Quantity.of(n.toDouble)),
      Series.PowerName -> Mapping(real, {
        case Quantity(base) => Some(onWhole(exponent => raised(base, exponent)))
        case _ => None
      }),
      Series.SumName -> folded(0.0, (left, right) => Some(left + right)),
      Series.ProdName -> folded(1.0, multiplied)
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
  private def multiplied(left: Double, right: Double): Option[Double] =
    Some(left * right).filter(product => product != 0.0 || left == 0.0 || right == 0.0)

  /** `base ^ exponent`, declining where the exponent is unreasonable or the answer is not a number. */
  private def raised(base: Double, exponent: BigInt): Option[Value] =
    if (exponent < 0 || exponent > Terms) None
    else Quantity.of(math.pow(base, exponent.toDouble)).filter(power => power.value != 0.0 || base == 0.0)

  /**
   * `Sum` and `Prod`, which are the same fold over the same recurrence with a different unit.
   *
   * Both run from `0` up to but not including `n`, which is what the definitions in `Series` say and
   * is the off-by-one a reader should check first. A summand with no value at any index loses the
   * whole answer rather than being skipped, for the reason the quantifier gives in `Evaluate`:
   * passing over the one point where something fails is how a model comes back true about a claim
   * that is false.
   */
  private def folded(unit: Double, combine: (Double, Double) => Option[Double]): Value =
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
                    case Quantity(number) => Some(number)
                    case _ => None
                  }
                  combined <- combine(total, quantity)
                } yield combined
              }
              .flatMap(Quantity.of)
        })
      case _ => None
    })
}
