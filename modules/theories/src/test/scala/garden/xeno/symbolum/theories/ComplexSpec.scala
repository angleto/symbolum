package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * The complex numbers, checked as published and then spent the way a consumer spends them.
 *
 * A statement matching its text says the right thing was proved; it does not say the hypotheses
 * can ever be met. So every published implication whose antecedent is not trivially true is
 * discharged here at a value somebody can name: the inverse at `ii`, `cis` away from one at `pi`,
 * a root of unity of order one, both sums of the square roots of unity, a square root of `ii`, the
 * fundamental theorem of algebra and its two halves at `1 + z + z^2`, and both Fourier inversions at
 * modulus two. The Collatz theorems are implications from four equations, and what is checked for
 * them is that `COLLATZ_SHORTCUT_EXISTS` exhibits exactly those. And the driver every identity is proved with is shown refusing two false ones beside a true one
 * that nothing published states.
 */
class ComplexSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private val chain = Chain.standard
  private lazy val complex = chain.complex
  private lazy val rules = complex.logic.rules
  private lazy val linarith = force(Linarith.construct(chain.magnitude.order))
  private val Reals = TyApp(Real.TypeName, Nil)
  private val Numbers = TyApp(Natural.TypeName, Nil)

  private def fact(name: String): Kernel.Thm = force(complex.fact(name))
  private def lemma(name: String): Kernel.Thm =
    force(Library.of(chain).named(name).headOption.map(_.theorem).toRight(MissingDefinition(name)))
  private def term(text: String, ty: Type): Term = force(complex.term(text, ty))
  private def proposition(text: String): Term = force(complex.proposition(text))

  /** `goal` from `facts`, as one implication `Linarith` settles and the facts detach. */
  private def conclude(facts: Seq[Kernel.Thm], goal: Term): Kernel.Thm = {
    val implication = facts.reverse.foldLeft(goal)((g, f) => force(complex.logic.mkImp(f.conclusion, g)))
    facts.foldLeft(force(linarith.prove(implication)))((thm, f) => force(rules.mp(thm, f)))
  }

  /**
   * What the driver says of a goal it refuses, the premises taken as assumptions. `driver` is the
   * `Linarith` it asks.
   */
  private def refused(premises: Seq[String], goal: String, driver: Linarith = linarith): String = {
    val facts = premises.map(text => force(LogicError.lift(Kernel.assume(proposition(text)))))
    Complex.conclude(complex.logic, driver, facts, proposition(goal)) match {
      case Left(refusal) => refusal.render(chain.widest.show)
      case Right(theorem) => fail(s"$goal was proved: ${chain.widest.show(theorem.conclusion)}")
    }
  }

  /**
   * The driver gives `Linarith` a variable in place of each quotient, and answers about the quotient.
   * One claim for each kind of refusal that can carry the variable, or have it written into a sentence.
   *
   * Seen failing on 2026-12-25 at `60c180c8`, where six of the eight named `q`: every one but the first
   * and the last. Those two, and the second, were seen called decided with the repair in place and
   * `Linarith.atomsBeyondVariables` reading a variable that stands for a term as a variable.
   */
  "The driver of the arithmetic" should "refuse about the quotients it was given, and call none of them read" in {
    val narrow = force(Linarith.at(chain.magnitude.order, 1, 1))
    val said = Vector(
      // the search finished, and the quotient is in a premise, in the conclusion, or in both
      (refused(Seq("1 / (a:real) < 0", "0 < (a:real)"), "(1:real) < 0"), List("gives 1 < 0", "It read 1 / a as unknowns")),
      (refused(Seq("0 < (a:real)"), "0 < 1 / (a:real)"), List("gives 0 < 1 / a", "It read 1 / a as unknowns")),
      // a product past the degree the premises multiplied reach, with premises and without
      (refused(Seq("0 < 1 / (a:real)", "0 < (b:real)"), "0 < 1 / (a:real) * b * c * d"), List("is a product of 4 unknowns", "found 0 < 1 / a * b * c * d")),
      (refused(Nil, "0 <= 1 / (a:real) * b"), List("is a product of 2 unknowns", "found 0 <= 1 / a * b")),
      // squares, and what is asked beyond them
      (refused(Nil, "1 / (b:real) <= 1 / (a:real) * (1 / a)"), List("what it asks beyond them is", "found 1 / b <= 1 / a * (1 / a)")),
      // a premise that is no relation between reals
      (refused(Seq("(r:real -> bool) (1 / a)"), "1 < (a:real)"), List("r (1 / a) is not one")),
      // a search that stopped
      (refused(Seq("0 < 1 / (a:real)", "0 < (b:real)"), "0 < 1 / (a:real) * b", narrow), List("Linarith.Facts", "about 0 < 1 / a * b")),
      // a quotient by a numeral is replaced like any other, so half of a number is not known to be half
      (refused(Seq("(a:real) / 2 < 0", "0 < (a:real)"), "(1:real) < 0"), List("It read a / 2 as unknowns"))
    )
    // The whole list at once in each, so that a run that fails names every message that is wrong.
    val letter = "\\bq[0-9]*\\b".r
    val messages = said.map(_._1)
    messages.filter(letter.findFirstIn(_).isDefined) shouldBe empty
    messages.filter(_.contains("decided rather than")) shouldBe empty
    said.foreach { case (message, parts) => withClue(s"$message: ")(parts.foreach(part => message should include(part))) }
  }

  it should "go on calling a false goal decided where it was given no quotient" in {
    refused(Seq("(a:real) < b"), "b < (a:real)") should include("decided rather than merely unproved")
  }

  it should "prove a goal about the quotients as they are written" in {
    val held = force(LogicError.lift(Kernel.assume(proposition("0 < 1 / (a:real)"))))
    val goal = proposition("0 < 1 / (a:real) + 1 / a")
    val theorem = force(Complex.conclude(complex.logic, linarith, Seq(held), goal))
    theorem.conclusion shouldBe goal
    theorem.hypotheses shouldBe held.hypotheses
  }

  "Every fact of the development" should "prove the statement it is published as" in {
    Complex.Statements.foreach { case (name, text) =>
      withClue(s"$name: ") {
        fact(name).conclusion shouldBe proposition(text)
        fact(name).hypotheses shouldBe empty
      }
    }
  }

  it should "be listed, so that a fact nobody published cannot hide in the map" in {
    complex.facts.keySet shouldBe Complex.Statements.map(_._1).toSet
  }

  /**
   * Choice, eta and infinity, measured on 2026-10-05 over every fact, and the theory asserts nothing
   * the circle's did not: the type is defined, and so is every operation on it.
   */
  it should "rest on choice, eta and infinity, and add no axiom" in {
    val expected = Set(
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    complex.facts.values.map(Derivation.axiomsOf).reduce(_ ++ _) shouldBe expected
    complex.theory.axioms shouldBe chain.circle.theory.axioms
  }

  "The chain" should "carry the complex numbers to its end, so that every constant they declare can be stated" in {
    // It said `chain.widest shouldBe complex` until 2026-10-22, when `Decision` became a link above
    // it; which link is last is `ChainSpec`'s to pin.
    Complex.Bodies.map(_._1).foreach { name =>
      withClue(s"$name: ")(chain.widest.theory.constants.contains(name) shouldBe true)
    }
  }

  /**
   * The three operators read at all three types in one signature, picked by what the operands are.
   * The constant each one lands on is read off the term rather than off the printed form, because
   * the printer gives `complex_add` and `real_add` the same symbol.
   */
  "The overloaded operators" should "read at complex, at real and at num, by their operands" in {
    def operator(text: String): String = force(chain.widest.proposition(text).flatMap(Logic.stripForall))._2 match {
      case App(App(Const(_, _), App(App(Const(name, _), _), _)), _) => name
      case other => fail(s"not an equation between applications: $other")
    }
    operator("!z:complex. !w:complex. z + w = w") shouldBe Complex.Add
    operator("!z:complex. !w:complex. z * w = w") shouldBe Complex.Multiplication
    operator("!z:complex. !w:complex. z - w = w") shouldBe Complex.Subtraction
    operator("!x:real. !y:real. x + y = y") shouldBe Real.Addition
    operator("!x:real. !y:real. x - y = y") shouldBe Real.Subtraction
    operator("!n:num. !m:num. n * m = m") shouldBe Peano.Multiplication
  }

  /**
   * What the overload costs, pinned: `-` had one candidate before this link, so a text whose only
   * typing was that candidate read at `real`, and now it has two and is refused for saying nothing
   * about which. The same text with a typed operand reads at both signatures.
   */
  it should "refuse a subtraction nothing types, which the circle's signature read at real" in {
    chain.circle.proposition("0 - 1 < 0").isRight shouldBe true
    chain.widest.proposition("0 - 1 < 0").isLeft shouldBe true
    chain.widest.proposition("(0:real) - 1 < 0").isRight shouldBe true
  }

  /**
   * A false identity is refused and a true one nothing publishes is proved. The first false one
   * differs from a true one by a constant and the second by a sign, the two ways a slip in a
   * component would show.
   */
  "The driver" should "prove an identity of the field it was not written for, and refuse two false ones" in {
    val proved = force(complex.prove("!z:complex. !w:complex. (z + w) * (z - w) = z * z - w * w"))
    proved.hypotheses shouldBe empty
    complex.prove("!z:complex. !w:complex. z * w = w * z + complex_of_real 1").isLeft shouldBe true
    complex.prove("!z:complex. cnj (z * ii) = cnj z * ii").isLeft shouldBe true
  }

  /** `~(ii = 0)`, from its imaginary part, and then the inverse law at it. */
  "The inverse" should "be one at ii, whose hypothesis holds" in {
    val ii = term("ii", Complex.Complexes)
    val zero = term("complex_of_real 0", Complex.Complexes)
    val same = proposition("ii = complex_of_real 0")
    val assumed = force(LogicError.lift(Kernel.assume(same)))
    val parts = force(rules.specAll(fact(Complex.Extensional), List(ii, zero)).flatMap(e => LogicError.lift(Kernel.eqMp(e, assumed))))
    val imaginary = force(rules.conjElim2(parts))
    val imaginaryOfZero = force(rules.spec(term("0", Reals), fact("IM_OF_REAL")))
    val absurd = conclude(Seq(imaginary, fact("IM_II"), imaginaryOfZero), proposition("F"))
    val notZero = force(rules.notIntro(same, absurd))
    val inverse = force(rules.spec(ii, fact("COMPLEX_MUL_INVERSE")).flatMap(rules.mp(_, notZero)))
    inverse.hypotheses shouldBe empty
    inverse.conclusion shouldBe proposition("ii * complex_inv ii = complex_of_real 1")
  }

  "cis" should "not be one at pi, where the hypothesis holds" in {
    val pi = term("pi", Reals)
    val range = conclude(Seq(lemma("PI_BOUNDS")), proposition("0 < pi /\\ pi < 2 * pi"))
    val notOne = force(rules.spec(pi, fact("CIS_NOT_ONE")).flatMap(rules.mp(_, range)))
    notOne.conclusion shouldBe proposition("~(cis pi = complex_of_real 1)")
  }

  private val one = "SUC 0"
  private val two = "SUC (SUC 0)"
  private def number(text: String): Term = term(text, Numbers)
  private def positive(text: String): Kernel.Thm = text match {
    case "SUC 0" => force(rules.spec(number("0"), lemma("NUM_ZERO_LT_SUC")))
    case _ => force(rules.spec(number("SUC 0"), lemma("NUM_ZERO_LT_SUC")))
  }

  "A root of unity" should "be one at its order, for an order that is positive" in {
    val unity = force(rules.spec(number(one), fact("ROOT_OF_UNITY")).flatMap(rules.mp(_, positive(one))))
    unity.conclusion shouldBe proposition(s"complex_pow (cis (2 * pi / real_of_num ($one))) ($one) = complex_of_real 1")
  }

  /** `0` is a multiple of two, so the two square roots of unity sum to two at it. */
  "The sum of the powers of a root of unity" should "be its order at a multiple of it" in {
    val divides = force(rules.spec(number(two), lemma("NUM_DIVIDES_ZERO")))
    val both = force(rules.conjIntro(positive(two), divides))
    val sum = force(rules.specAll(fact("ROOTS_OF_UNITY_SUM_DIVIDES"), List(number(two), number("0"))).flatMap(rules.mp(_, both)))
    sum.hypotheses shouldBe empty
  }

  /**
   * `1` is not a multiple of two, which is `NUM_DIVIDES_LE` and two facts of the order, so the
   * square roots of unity, `1` and `-1`, sum to zero. This is the hypothesis that would be empty if
   * the not-dividing case were stated wrongly, and it is met.
   */
  it should "be zero away from a multiple of it" in {
    val dividesT = proposition(s"NUM_DIVIDES ($two) ($one)")
    val dividing = force(LogicError.lift(Kernel.assume(dividesT)))
    val bounded = force(rules.specAll(lemma("NUM_DIVIDES_LE"), List(number(two), number(one))).flatMap(rules.mp(_, dividing)))
    val (tooLarge, vanishes) = force(complex.logic.destDisj(bounded.conclusion).toRight(NotOfForm("a disjunction", bounded.conclusion)))
    val f = proposition("F")
    val less = force(rules.spec(number(one), lemma("NUM_LT_SUC")))
    val notLarger = force(rules.specAll(lemma("NUM_LT_NOT_LE"), List(number(one), number(two))).flatMap(rules.mp(_, less)))
    val firstCase = force(LogicError.lift(Kernel.assume(tooLarge)).flatMap(rules.notElim(notLarger, _)))
    val secondCase = force(for {
      e <- LogicError.lift(Kernel.assume(vanishes))
      lt <- rules.spec(number("0"), lemma("NUM_ZERO_LT_SUC"))
      moved <- Limit.rewriteInProposition(e, lt)
      out <- rules.spec(number("0"), lemma("NUM_LT_IRREFL")).flatMap(rules.notElim(_, moved))
    } yield out)
    val absurd = force(rules.disjElim(bounded, firstCase, secondCase))
    absurd.conclusion shouldBe f
    val notDividing = force(rules.notIntro(dividesT, absurd))
    val both = force(rules.conjIntro(positive(two), notDividing))
    val sum = force(rules.specAll(fact("ROOTS_OF_UNITY_SUM_NOT_DIVIDES"), List(number(two), number(one))).flatMap(rules.mp(_, both)))
    sum.hypotheses shouldBe empty
    sum.conclusion shouldBe proposition(
      s"complex_sum (\\r:num. complex_pow (cis (2 * pi / real_of_num ($two))) (($one) * r)) ($two) = complex_of_real 0")
  }

  "A square root" should "exist for ii" in {
    val root = force(rules.specAll(fact("COMPLEX_ROOT"), List(term("ii", Complex.Complexes), number(two))).flatMap(rules.mp(_, positive(two))))
    root.hypotheses shouldBe empty
    root.conclusion shouldBe proposition(s"?w:complex. complex_pow w ($two) = ii")
  }

  /** `1 + z + z^2`, whose coefficients are all one: a polynomial of degree two with no real root. */
  private val ones = "\\k:num. complex_of_real 1"
  private def polynomial(z: String, degree: String): String =
    s"complex_sum (\\k:num. complex_of_real 1 * complex_pow ($z) k) (SUC ($degree))"
  private def leading: Kernel.Thm = fact("COMPLEX_ONE_NOT_ZERO")
  private def coefficients: Term = term(ones, Type.fun(Numbers, Complex.Complexes))

  /** The driver, opening sums and powers term by term: what evaluating a polynomial written out is. */
  private lazy val expanding: Complex.Driver = {
    val components = Complex.Components.map(c => fact(c._1)) :+ force(complex.definition(Complex.NormSquared))
    Complex.Driver(complex.logic, chain.ring, linarith, complex.theory, complex.notation, fact(Complex.Extensional), components)
      .using(fact("COMPLEX_SUM_SUC"), fact("COMPLEX_SUM_ZERO"), fact("COMPLEX_POW_SUC"), fact("COMPLEX_POW_ZERO"))
  }

  /** `thm` with the coefficient function applied where the statement applies it. */
  private def reduced(thm: Kernel.Thm): Kernel.Thm =
    force(Conv.betaNormalise(thm.conclusion).flatMap(e => LogicError.lift(Kernel.eqMp(e, thm))))

  /** The degree and the leading coefficient of `1 + z + z^2`, which every theorem below asks for. */
  private def hypotheses: Kernel.Thm = force(rules.conjIntro(positive(two), leading))

  "The fundamental theorem of algebra" should "give a root of 1 + z + z^2, whose hypotheses hold" in {
    val root = reduced(force(rules.specAll(fact("FUNDAMENTAL_THEOREM_OF_ALGEBRA"), List(coefficients, number(two))).flatMap(rules.mp(_, hypotheses))))
    root.hypotheses shouldBe empty
    root.conclusion shouldBe proposition(s"?z:complex. ${polynomial("z", two)} = complex_of_real 0")
  }

  /**
   * The root above is not real, and that is what makes the theorem about the complex numbers rather
   * than an existence any field would have: `1 + x + x^2` is `((2x + 1)^2 + 3) / 4` at a real `x`.
   */
  it should "have found a root no real number is, since 1 + x + x^2 vanishes at none" in {
    val x = Term.variable("x", Reals)
    val atX = force(expanding.identity(proposition(s"${polynomial("complex_of_real x", two)} = complex_of_real ((1:real) + x + x * x)")))
    val vanishes = proposition(s"${polynomial("complex_of_real x", two)} = complex_of_real 0")
    val assumed = force(LogicError.lift(Kernel.assume(vanishes)))
    val real = force(for {
      joined <- Conv.sym(atX).flatMap(Conv.trans(_, assumed))
      re <- LogicError.lift(complex.theory.constant(Complex.RealPart, Type.fun(Complex.Complexes, Reals)))
      parts <- Conv.apTerm(re, joined)
      set <- Rewrite.Rule.all(complex.logic, Vector(fact("RE_OF_REAL")))
      out <- Rewrite.inTheorem(set, parts)
    } yield out)
    real.conclusion shouldBe proposition("(1:real) + x + x * x = 0")
    val square = force(rules.spec(term("2 * x + 1", Reals), lemma("SQUARE_NONNEG")))
    val absurd = conclude(Seq(real, square), proposition("F"))
    val never = force(rules.notIntro(vanishes, absurd).flatMap(rules.gen(x, _)))
    never.hypotheses shouldBe empty
    never.conclusion shouldBe proposition(s"!x:real. ~(${polynomial("complex_of_real x", two)} = complex_of_real 0)")
  }

  /**
   * At degree zero the claim would be false, and this is the proof: the polynomial is the constant
   * one, which no point sends to zero. So `0 < n` in the statement is a hypothesis the theorem needs.
   */
  it should "need its degree to be positive, since the constant polynomial one has no root" in {
    val constant = force(expanding.identity(proposition(s"!z:complex. ${polynomial("z", "0")} = complex_of_real 1")))
    val z = Term.variable("z", Complex.Complexes)
    val rooted = proposition(s"${polynomial("z", "0")} = complex_of_real 0")
    val existsT = proposition(s"?z:complex. ${polynomial("z", "0")} = complex_of_real 0")
    val noRoot = force(for {
      ex <- LogicError.lift(Kernel.assume(existsT))
      assumed <- LogicError.lift(Kernel.assume(rooted))
      one <- rules.spec(z, constant)
      oneIsZero <- Conv.sym(one).flatMap(Conv.trans(_, assumed))
      absurd <- rules.notElim(leading, oneIsZero)
      out <- rules.existsElim(ex, z, absurd)
      result <- rules.notIntro(existsT, out)
    } yield result)
    noRoot.hypotheses shouldBe empty
    noRoot.conclusion shouldBe proposition(s"~(?z:complex. ${polynomial("z", "0")} = complex_of_real 0)")
  }

  "The least modulus" should "exist for 1 + z + z^2" in {
    val least = force(rules.specAll(fact("COMPLEX_POLY_MINIMUM"), List(coefficients, number(two))).flatMap(rules.mp(_, hypotheses)))
    least.hypotheses shouldBe empty
  }

  /** At zero the polynomial is one, which is not zero, so d'Alembert's lemma applies there. */
  "d'Alembert's lemma" should "lower the modulus of 1 + z + z^2 at zero, where it is one" in {
    val zero = term("complex_of_real 0", Complex.Complexes)
    val atZero = force(expanding.identity(proposition(s"${polynomial("complex_of_real 0", two)} = complex_of_real 1")))
    val notZero = force(for {
      t <- complex.proposition(s"${polynomial("complex_of_real 0", two)} = complex_of_real 0")
      assumed <- LogicError.lift(Kernel.assume(t))
      oneIsZero <- Conv.sym(atZero).flatMap(Conv.trans(_, assumed))
      absurd <- rules.notElim(leading, oneIsZero)
      out <- rules.notIntro(t, absurd)
    } yield out)
    val all = force(rules.conjIntro(leading, notZero).flatMap(rules.conjIntro(positive(two), _)))
    val lower = reduced(force(rules.specAll(fact("DALEMBERT"), List(coefficients, number(two), zero)).flatMap(rules.mp(_, all))))
    lower.hypotheses shouldBe empty
    lower.conclusion shouldBe proposition(
      s"?w:complex. complex_norm (${polynomial("w", two)}) < complex_norm (${polynomial("complex_of_real 0", two)})")
  }

  /** `1`, the constant every transform below is taken of: a function that is never zero. */
  private val unit = "\\r:num. complex_of_real 1"
  private def synthesis(modulus: String): String =
    s"complex_of_real (inv (real_of_num ($modulus))) * complex_sum (\\h:num. complex_sum (\\r:num. complex_of_real 1 * " +
      s"complex_pow (cnj (cis (2 * pi / real_of_num ($modulus)))) (h * r)) ($modulus) * " +
      s"complex_pow (cis (2 * pi / real_of_num ($modulus))) (h * n)) ($modulus)"

  "The finite Fourier inversion" should "be met at modulus two, at the complex and at the real reading" in {
    val n = Term.variable("n", Numbers)
    val f = Term.variable("f", Type.fun(Numbers, Complex.Complexes))
    val g = Term.variable("g", Type.fun(Numbers, Reals))
    val atTwo = force(rules.specAll(fact("COMPLEX_DFT_INVERSION"), List(f, number(two), n)).flatMap(rules.mp(_, positive(two))))
    atTwo.hypotheses shouldBe empty
    val realAtTwo = force(rules.specAll(fact("REAL_DFT_INVERSION"), List(g, number(two), n)).flatMap(rules.mp(_, positive(two))))
    realAtTwo.hypotheses shouldBe empty
  }

  /**
   * At modulus zero the claim would be false, and this is the proof: the synthesis is `inv 0` times a
   * sum of no terms, which is zero whatever `inv 0` is, and the constant one is not. So `0 < m` is a
   * hypothesis the inversion needs.
   */
  it should "need its modulus to be positive, since at zero the synthesis of one is zero" in {
    val synthesisIsZero = force(expanding.identity(proposition(s"!n:num. ${synthesis("0")} = complex_of_real 0")))
    val n = Term.variable("n", Numbers)
    val claimed = proposition(s"complex_of_real 1 = ${synthesis("0")}")
    val refuted = force(for {
      assumed <- LogicError.lift(Kernel.assume(claimed))
      zero <- rules.spec(n, synthesisIsZero)
      oneIsZero <- Conv.trans(assumed, zero)
      absurd <- rules.notElim(leading, oneIsZero)
      out <- rules.notIntro(claimed, absurd)
    } yield out)
    refuted.hypotheses shouldBe empty
    refuted.conclusion shouldBe proposition(s"~(complex_of_real 1 = ${synthesis("0")})")
  }

  /**
   * The three Collatz theorems are implications from the four equations of the shortcut map, and an
   * implication from something nothing satisfies says nothing. `COLLATZ_SHORTCUT_EXISTS` is the
   * witness; what is checked here is that what it exhibits is exactly what all three assume.
   */
  "The Collatz iterate" should "assume exactly the equations a published map and iterate satisfy" in {
    val step = Term.variable("step", Type.fun(Numbers, Numbers))
    val iterate = Term.variable("iterate", Type.fun(Numbers, Type.fun(Numbers, Numbers)))
    def opened(existential: Term, witness: Term): Term = force(for {
      predicate <- complex.logic.destExistsPredicate(existential).toRight(NotOfForm("an existential", existential))
      applied <- LogicError.lift(Term.app(predicate, witness))
      root <- Conv.betaRoot(applied)
      body <- Term.destEq(root.conclusion).map(_._2).toRight(NotOfForm("an equation", root.conclusion))
    } yield body)
    val exhibited = opened(opened(fact("COLLATZ_SHORTCUT_EXISTS").conclusion, step), iterate)
    Seq("COLLATZ_ITERATE_FIRST", "COLLATZ_AFFINE_ON_CLASSES", "COLLATZ_DFT_FORM").foreach { name =>
      withClue(s"$name: ") {
        val assumed = force(rules.specAll(fact(name), List(step, iterate)))
        complex.logic.destImp(assumed.conclusion).map(_._1) shouldBe Some(exhibited)
      }
    }
  }

  /**
   * The equations are the source's map and not another one: `T n` is `n / 2` on an even `n` and
   * `(3 n + 1) / 2` on an odd one, in `collatz@8b991e5` `documents/02-closed-form-formula.md` section
   * 0, and the two clauses are that map at `2 k` and at `2 k + 1`. Read in `Long` over a range,
   * because what is being compared is a transcription and not a theorem.
   */
  it should "be the source's shortcut map, read off both clauses" in {
    def shortcut(n: Long): Long = if (n % 2 == 0) n / 2 else (3 * n + 1) / 2
    (0L until 5000L).foreach { k =>
      shortcut(2 * k) shouldBe k
      shortcut(2 * k + 1) shouldBe 3 * k + 2
    }
  }
}
