package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Polynomials over GF(2), and that `x^p - 1` is squarefree over GF(2) when `p` is odd.
 *
 * `docs/adr/0102` is the decision, with the representations compared and what each was measured to
 * cost. An element of GF(2) is a `bool`, one being true: its sum is `~(a = b)` and its product
 * `a /\ b`. A polynomial is a sequence of coefficients `num -> bool` that is false from some index
 * on, and `gf2poly` is the type carved out of those, so a variable of it is a polynomial with no
 * premise saying so. `GF2_COEFF p n` is the coefficient of `x^n` and `GF2_POLY f` the polynomial with
 * the coefficients `f`.
 *
 * == What the statements say ==
 *
 * {{{
 *   GF2_X_POW_SQUAREFREE      !n. NUM_MOD n 2 = 1 ==>
 *                                 GF2_SQUAREFREE (GF2_ADD (GF2_POW GF2_X n) GF2_ONE)
 *   GF2_X_POW_NOT_SQUAREFREE  !n. ~(NUM_MOD n 2 = 1) ==>
 *                                 ~GF2_SQUAREFREE (GF2_ADD (GF2_POW GF2_X n) GF2_ONE)
 *   GF2_SQUAREFREE_ONE        !p. GF2_SQUAREFREE p =
 *                                 (!q r. p = GF2_MUL (GF2_MUL q q) r ==> q = GF2_ONE)
 * }}}
 *
 * `x^n + 1` is `x^n - 1`: `GF2_ADD_SELF` says every polynomial is its own opposite, so there is no
 * second operation for the difference. `GF2_SQUAREFREE p` says that whatever divides `p` twice has an
 * inverse, which is the definition over any commutative ring, and `GF2_SQUAREFREE_ONE` reads it over
 * this one, where `1` is the only polynomial with an inverse (`GF2_UNIT`).
 *
 * The second is what says the first is not vacuous: `x^(2 k) + 1` is `(x^k + 1)^2`, so the oddness is
 * needed at every even `n`, `0` included, where the polynomial is `0` and everything divides it twice.
 *
 * == The route, which has no division in it ==
 *
 * The usual proof takes the derivative: a square factor of `f` divides `f'` too, and `x f' + f = 1` for
 * `f = x^n + 1` with `n` odd. Over GF(2) the map `f -> x f' + f` multiplies the coefficient of `x^k` by
 * `k + 1`, so it keeps the even coefficients and drops the odd ones, and that is all this file uses of
 * it. The square `q q` has even coefficients only, since the products `q_i q_j` with `i + j` odd pair
 * off, so dropping the odd coefficients of `q q r` is dropping those of `r`. At `x^n + 1` with `n` odd
 * what is left is `1`. So `1 = q q r'`, where `r'` is the even part of `r`, and `q` has an inverse.
 *
 * == What they do not say ==
 *
 * The field is GF(2) and no other: the pairing off above is `1 + 1 = 0`. Evaluation is at the two
 * elements of GF(2), so a root in an extension field is not expressible here. There is no division
 * with remainder, no greatest common divisor and no factorisation into irreducibles.
 *
 * == What it spends ==
 *
 * Choice, eta and infinity. One type, the two maps its definition gives, and nine constants defined
 * by an equation.
 */
final class BinaryPolynomial private (
  val theory: Theory,
  val notation: Notation,
  val logic: Logic,
  val definitions: Map[String, Kernel.Thm],
  published: Map[String, Kernel.Thm]
) extends Signature {

  /** The facts this development proved, each cited under its name: what a consumer reads. */
  val facts: Map[String, Kernel.Thm] = Published.cite(published)

  /** A fact of this development, by name. */
  def fact(name: String): Either[LogicError, Kernel.Thm] = facts.get(name).toRight(MissingDefinition(name))

  /** The equation defining `name`, as proved when the constant was introduced. */
  def definition(name: String): Either[LogicError, Kernel.Thm] =
    definitions.get(name).toRight(MissingDefinition(name))
}

object BinaryPolynomial {

  type R[A] = Either[LogicError, A]

  /** The type of the polynomials, and the two maps between it and the sequences it is carved from. */
  val TypeName: String = "gf2poly"
  val Abstraction: String = "GF2_POLY"
  val Coefficient: String = "GF2_COEFF"

  /** `GF2_SUM f n` is `f 0 + ... + f (n - 1)` in GF(2). */
  val Summation: String = "GF2_SUM"
  val Zero: String = "GF2_ZERO"
  val One: String = "GF2_ONE"
  val Variable: String = "GF2_X"
  val Add: String = "GF2_ADD"
  val Mul: String = "GF2_MUL"
  val Power: String = "GF2_POW"
  /** `GF2_EVAL p a` is the value of `p` at `a`, an element of GF(2). */
  val Evaluation: String = "GF2_EVAL"
  val Squarefree: String = "GF2_SQUAREFREE"

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)
  private val Bits: Type = Type.fun(Numbers, Type.Bool)
  private val Polynomials: Type = TyApp(TypeName, Nil)

  /** The sequence `f` is false from some index on. `n` and `k` are bound here. */
  private def ends(f: String => String): String = s"?n:num. !k:num. n <= k ==> ~(${f("k")})"

  /** The subset of the sequences the type is carved from. */
  val RepresentationBody: String = s"\\f:num->bool. ${ends(k => s"f $k")}"

  /** The sum of two elements of GF(2). */
  private def xor(a: String, b: String): String = s"~(($a) = ($b))"

  private def coeff(p: String, n: String): String = s"GF2_COEFF ($p) ($n)"

  private def odd(n: String): String = s"NUM_MOD ($n) 2 = 1"

  /**
   * The sum of `body(k)` over `k < n`, with `k` the name bound. The proofs bind `l` and nothing else is
   * called that, so a bound that mentions one of their variables is not captured.
   */
  private def sum(k: String, body: String => String, n: String): String = s"(GF2_SUM (\\$k:num. ${body(k)}) ($n))"

  /** The coefficient of `x^n` in `p q`. */
  private def product(p: String, q: String, n: String): String =
    sum("l", k => s"${coeff(p, k)} /\\ ${coeff(q, s"NUM_SUB ($n) $k")}", s"SUC ($n)")

  /** `x^n + 1`. */
  private def cyclic(n: String): String = s"GF2_ADD (GF2_POW GF2_X ($n)) GF2_ONE"

  /** The definitions that need no recursion, in order, each as the term it stands for. */
  val Bodies: Vector[(String, String)] = Vector(
    Zero -> "GF2_POLY (\\n:num. F)",
    One -> "GF2_POLY (\\n:num. n = 0)",
    Variable -> "GF2_POLY (\\n:num. n = 1)",
    Add -> s"\\p:gf2poly. \\q:gf2poly. GF2_POLY (\\n:num. ${xor(coeff("p", "n"), coeff("q", "n"))})",
    Mul -> s"\\p:gf2poly. \\q:gf2poly. GF2_POLY (\\n:num. ${product("p", "q", "n")})",
    Evaluation -> (s"\\p:gf2poly. \\a:bool. GF2_SUM (\\k:num. ${coeff("p", "k")} /\\ (k = 0 \\/ a)) " +
      s"(select (\\n:num. !k:num. n <= k ==> ~(${coeff("p", "k")})))"),
    Squarefree -> "\\p:gf2poly. !q:gf2poly. !r:gf2poly. p = GF2_MUL (GF2_MUL q q) r ==> ?s:gf2poly. GF2_MUL q s = GF2_ONE"
  )

  /** What is published, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "GF2_SUM_ZERO" -> "!f:num->bool. GF2_SUM f 0 = F",
    "GF2_SUM_SUC" -> s"!f:num->bool. !n:num. GF2_SUM f (SUC n) = ${xor("GF2_SUM f n", "f n")}",
    "GF2_POW_ZERO" -> "!p:gf2poly. GF2_POW p 0 = GF2_ONE",
    "GF2_POW_SUC" -> "!p:gf2poly. !n:num. GF2_POW p (SUC n) = GF2_MUL p (GF2_POW p n)",
    "GF2_COEFF_BOUND" -> s"!p:gf2poly. ${ends(k => coeff("p", k))}",
    "GF2_COEFF_POLY" -> s"!f:num->bool. (${ends(k => s"f $k")}) ==> !n:num. GF2_COEFF (GF2_POLY f) n = f n",
    "GF2_EQ" -> s"!p:gf2poly. !q:gf2poly. (!n:num. ${coeff("p", "n")} = ${coeff("q", "n")}) ==> p = q",
    "GF2_COEFF_ZERO" -> "!n:num. ~GF2_COEFF GF2_ZERO n",
    "GF2_COEFF_ONE" -> "!n:num. GF2_COEFF GF2_ONE n = (n = 0)",
    "GF2_COEFF_X" -> "!n:num. GF2_COEFF GF2_X n = (n = 1)",
    "GF2_COEFF_ADD" -> s"!p:gf2poly. !q:gf2poly. !n:num. GF2_COEFF (GF2_ADD p q) n = ${xor(coeff("p", "n"), coeff("q", "n"))}",
    "GF2_COEFF_MUL" -> s"!p:gf2poly. !q:gf2poly. !n:num. GF2_COEFF (GF2_MUL p q) n = ${product("p", "q", "n")}",
    "GF2_COEFF_POW_X" -> "!n:num. !k:num. GF2_COEFF (GF2_POW GF2_X n) k = (k = n)",
    "GF2_ADD_SYM" -> "!p:gf2poly. !q:gf2poly. GF2_ADD p q = GF2_ADD q p",
    "GF2_ADD_ASSOC" -> "!p:gf2poly. !q:gf2poly. !r:gf2poly. GF2_ADD (GF2_ADD p q) r = GF2_ADD p (GF2_ADD q r)",
    "GF2_ADD_ZERO" -> "!p:gf2poly. GF2_ADD p GF2_ZERO = p",
    "GF2_ADD_SELF" -> "!p:gf2poly. GF2_ADD p p = GF2_ZERO",
    "GF2_MUL_SYM" -> "!p:gf2poly. !q:gf2poly. GF2_MUL p q = GF2_MUL q p",
    "GF2_MUL_ASSOC" -> "!p:gf2poly. !q:gf2poly. !r:gf2poly. GF2_MUL (GF2_MUL p q) r = GF2_MUL p (GF2_MUL q r)",
    "GF2_MUL_ONE" -> "!p:gf2poly. GF2_MUL p GF2_ONE = p",
    "GF2_MUL_ZERO" -> "!p:gf2poly. GF2_MUL p GF2_ZERO = GF2_ZERO",
    "GF2_MUL_DISTRIBUTE" -> "!p:gf2poly. !q:gf2poly. !r:gf2poly. GF2_MUL p (GF2_ADD q r) = GF2_ADD (GF2_MUL p q) (GF2_MUL p r)",
    "GF2_MUL_EQ_ZERO" -> "!p:gf2poly. !q:gf2poly. GF2_MUL p q = GF2_ZERO ==> p = GF2_ZERO \\/ q = GF2_ZERO",
    "GF2_UNIT" -> "!p:gf2poly. !q:gf2poly. GF2_MUL p q = GF2_ONE ==> p = GF2_ONE",
    "GF2_SQUARE_ADD" -> "!p:gf2poly. !q:gf2poly. GF2_MUL (GF2_ADD p q) (GF2_ADD p q) = GF2_ADD (GF2_MUL p p) (GF2_MUL q q)",
    "GF2_POW_ADD" -> "!p:gf2poly. !m:num. !n:num. GF2_POW p (m + n) = GF2_MUL (GF2_POW p m) (GF2_POW p n)",
    "GF2_EVAL_ZERO" -> "!a:bool. ~GF2_EVAL GF2_ZERO a",
    "GF2_EVAL_ONE" -> "!a:bool. GF2_EVAL GF2_ONE a",
    "GF2_EVAL_X" -> "!a:bool. GF2_EVAL GF2_X a = a",
    "GF2_EVAL_ADD" -> s"!p:gf2poly. !q:gf2poly. !a:bool. GF2_EVAL (GF2_ADD p q) a = ${xor("GF2_EVAL p a", "GF2_EVAL q a")}",
    "GF2_EVAL_MUL" -> "!p:gf2poly. !q:gf2poly. !a:bool. GF2_EVAL (GF2_MUL p q) a = (GF2_EVAL p a /\\ GF2_EVAL q a)",
    "GF2_SQUAREFREE_ONE" -> "!p:gf2poly. GF2_SQUAREFREE p = (!q:gf2poly. !r:gf2poly. p = GF2_MUL (GF2_MUL q q) r ==> q = GF2_ONE)",
    "GF2_X_POW_SQUAREFREE" -> s"!n:num. ${odd("n")} ==> GF2_SQUAREFREE (${cyclic("n")})",
    "GF2_X_POW_NOT_SQUAREFREE" -> s"!n:num. ~(${odd("n")}) ==> ~GF2_SQUAREFREE (${cyclic("n")})"
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "SUM_CONGRUENCE" -> (_.sumCongruence),
    "SUM_ADD" -> (_.sumAdd),
    "SUM_SCALE" -> (_.sumScale),
    "SUM_FRONT" -> (_.sumFront),
    "SUM_REVERSE" -> (_.sumReverse),
    "SUM_EXTEND" -> (_.sumExtend),
    "SUM_TRIANGLE" -> (_.sumTriangle),
    "SUM_POINT" -> (_.sumPoint),
    "SUM_SYMMETRIC" -> (_.sumSymmetric),
    "GF2_COEFF_BOUND" -> (_.coefficientBound),
    "GF2_COEFF_POLY" -> (_.coefficientOfPoly),
    "GF2_EQ" -> (_.extensional),
    "GF2_COEFF_ZERO" -> (_.coefficientZero),
    "GF2_COEFF_ONE" -> (_.coefficientAt(One, "0")),
    "GF2_COEFF_X" -> (_.coefficientAt(Variable, "1")),
    "GF2_COEFF_ADD" -> (_.coefficientAdd),
    "GF2_COEFF_MUL" -> (_.coefficientMul),
    "GF2_ADD_SYM" -> (_.addSym),
    "GF2_ADD_ASSOC" -> (_.addAssoc),
    "GF2_ADD_ZERO" -> (_.addZero),
    "GF2_ADD_SELF" -> (_.addSelf),
    "GF2_MUL_SYM" -> (_.mulSym),
    "GF2_MUL_ASSOC" -> (_.mulAssoc),
    "GF2_MUL_ONE" -> (_.mulOne),
    "GF2_MUL_ZERO" -> (_.mulZero),
    "GF2_MUL_DISTRIBUTE" -> (_.mulDistribute),
    "COEFF_X_MUL" -> (_.coefficientXMul),
    "GF2_COEFF_POW_X" -> (_.coefficientPowX),
    "DEGREE" -> (_.degree),
    "LEADING" -> (_.leading),
    "GF2_MUL_EQ_ZERO" -> (_.mulEqZero),
    "GF2_UNIT" -> (_.unit),
    "GF2_SQUARE_ADD" -> (_.squareAdd),
    "GF2_POW_ADD" -> (_.powAdd),
    "EVAL_BOUND" -> (_.evalBound),
    "GF2_EVAL_ZERO" -> (_.evalZero),
    "GF2_EVAL_ONE" -> (_.evalOne),
    "GF2_EVAL_X" -> (_.evalX),
    "GF2_EVAL_ADD" -> (_.evalAdd),
    "GF2_EVAL_MUL" -> (_.evalMul),
    "SQUARE_ODD" -> (_.squareOdd),
    "EVEN_PART" -> (_.evenPart),
    "GF2_SQUAREFREE_ONE" -> (_.squarefreeOne),
    "GF2_X_POW_SQUAREFREE" -> (_.oddSquarefree),
    "GF2_X_POW_NOT_SQUAREFREE" -> (_.evenNotSquarefree)
  )

  /**
   * Carve the type, define the operations over it, and prove what [[Statements]] names.
   *
   * `below` is taken whole, for its theory, its notation and its [[ComplexKit]]: a chain that handed the
   * kit over by itself would mention that helper, and `tools/warm.sh` would then run every development
   * again whenever the kit is edited.
   */
  def construct(
    classical: Classical,
    naturals: Natural,
    peano: Peano,
    below: Decision
  ): R[BinaryPolynomial] = {
    val notation = below.notation

    def define(theory: Theory, name: String, text: String): R[(Theory, Kernel.Thm)] =
      for {
        body <- Parser.term(theory, notation, text)
        defined <- LogicError.lift(Kernel.defineConstant(theory, name, body))
      } yield defined

    for {
      narrow <- classical.logic.over(below.theory)
      recursion <- naturals.recursion
      witness <- nonEmpty(below.kit)
      typed <- LogicError.lift(Kernel.defineType(below.theory, TypeName, Abstraction, Coefficient, witness))
      (withType, (absOfRep, repOfAbs)) = typed
      afterType <- classical.logic.over(withType)
      summed <- Recursion.define(
        afterType, naturals, withType, notation, recursion, Summation, Type.Bool,
        "F", "\\v:bool. \\i:num. ~(v = (f:num->bool) i)", Some(Term.variable("f", Bits))
      )
      (withSum, sumDefinition, sumZero, sumSuc) = summed
      introduced <- Bodies.foldLeft[R[(Theory, Map[String, Kernel.Thm])]](Right((withSum, Map.empty))) {
        case (acc, (name, text)) =>
          for {
            state <- acc
            made <- define(state._1, name, text)
          } yield (made._1, state._2 + (name -> made._2))
      }
      (withBodies, bodies) = introduced
      afterBodies <- classical.logic.over(withBodies)
      powered <- Recursion.define(
        afterBodies, naturals, withBodies, notation, recursion, Power, Polynomials,
        "GF2_ONE", "\\v:gf2poly. \\i:num. GF2_MUL (p:gf2poly) v", Some(Term.variable("p", Polynomials))
      )
      (theory, powerDefinition, powZero, powSuc) = powered
      logic <- classical.logic.over(theory)
      definitions = bodies + (Summation -> sumDefinition) + (Power -> powerDefinition)
      held = Map("GF2_SUM_ZERO" -> sumZero, "GF2_SUM_SUC" -> sumSuc, "GF2_POW_ZERO" -> powZero, "GF2_POW_SUC" -> powSuc)
      kit = below.kit.copy(logic = logic, theory = theory, notation = notation, definitions = definitions)
      semiring <- Located.theory(Semiring)(Semiring.construct(peano))
      steps = new NumberSteps(kit, semiring)
      facts <- ComplexKit.derive(Order, Statements, held)(known => new Proofs(kit, steps, absOfRep, repOfAbs, known))
      _ <- Statements.foldLeft[R[Unit]](Right(())) { case (acc, (name, text)) =>
        for {
          _ <- acc
          expected <- Parser.proposition(theory, notation, text)
          proved <- facts.get(name).toRight(MissingDefinition(name))
          _ <-
            if (proved.conclusion == expected && proved.hypotheses.isEmpty) Right(())
            else Left(NotOfForm(s"$name as it is written", proved.conclusion))
        } yield ()
      }
    } yield new BinaryPolynomial(theory, notation, logic, definitions, facts)
  }

  /** The sequence that is false everywhere ends, which is what lets the type be carved. */
  private def nonEmpty(kit: ComplexKit): R[Kernel.Thm] = {
    import kit.*
    val k = Term.variable("k", Numbers)
    for {
      predicate <- Parser.term(theory, notation, RepresentationBody)
      never <- term("\\n:num. F", Bits)
      absurd <- prop("F")
      none <- LogicError.lift(Kernel.assume(absurd)).flatMap(rules.notIntro(absurd, _))
      range <- prop("(0:num) <= (k:num)")
      all <- rules.disch(range, none).flatMap(gen(_, k))
      zero <- nm("0")
      ending <- predicateOf(ends(_ => "F"))
      some <- introduce(ending, zero, all)
      applied <- LogicError.lift(Term.app(predicate, never))
      toNormal <- Conv.betaNormalise(applied)
      fromSome <- Conv.betaNormalise(some.conclusion)
      back <- Conv.sym(toNormal)
      bridge <- Conv.trans(fromSome, back)
      out <- LogicError.lift(Kernel.eqMp(bridge, some))
    } yield out
  }

  private final class Proofs(
    val kit: ComplexKit, val steps: NumberSteps, absOfRep: Kernel.Thm, repOfAbs: Kernel.Thm, known: Map[String, Kernel.Thm]
  ) {
    import kit.*
    import steps.*

    private val (nv, mv, kv, iv) = (number("n"), number("m"), number("k"), number("i"))
    private val (fv, gv) = (Term.variable("f", Bits), Term.variable("g", Bits))
    private val (pv, qv, rv, sv) = (polynomial("p"), polynomial("q"), polynomial("r"), polynomial("s"))
    private val av = Term.variable("a", Type.Bool)

    private val (n, m, k, i) = (v("n"), v("m"), v("k"), v("i"))
    private val (p, q, r, s) = ("(p:gf2poly)", "(q:gf2poly)", "(r:gf2poly)", "(s:gf2poly)")
    private val a = "(a:bool)"
    private val f: String => String = x => s"(f:num->bool) ($x)"
    private val g: String => String = x => s"(g:num->bool) ($x)"

    private def number(name: String): FVar = Term.variable(name, Numbers)
    private def polynomial(name: String): FVar = Term.variable(name, Polynomials)

    /* ------------------------------------------------------------ how the steps are written */

    /**
     * `thm` at the terms `arguments` read, in the order of its quantifiers, each read at the type of
     * the quantifier it fills, and beta-reduced. The functions here are lambdas a matcher would have
     * to guess, so they are given.
     */
    private def of(thm: Kernel.Thm, arguments: String*): R[Kernel.Thm] =
      for {
        quantified <- Logic.stripForall(thm.conclusion)
        terms <- arguments.zip(quantified._1).foldLeft[R[List[Term]]](Right(Nil)) { case (acc, (text, variable)) =>
          for { done <- acc; read <- term(text, Term.typeOf(variable)) } yield done :+ read
        }
        out <- rules.specPrefix(thm, terms).flatMap(beta)
      } yield out

    private def lemma(name: String, arguments: String*): R[Kernel.Thm] =
      known.get(name).toRight(MissingDefinition(name)).flatMap(of(_, arguments*))

    private def sequence(body: String => String): String = s"\\l:num. ${body("l")}"

    /** The sum up to `0` is false. */
    private def emptySum(body: String => String): R[Kernel.Thm] = lemma("GF2_SUM_ZERO", sequence(body))

    /** The sum up to `SUC n` is the sum up to `n` and one term more. */
    private def lastTerm(body: String => String, n: String): R[Kernel.Thm] = lemma("GF2_SUM_SUC", sequence(body), n)

    /** `goal` from the premises by propositional logic, everything else in them being an atom. */
    private def close(goal: String)(premises: R[Kernel.Thm]*): R[Kernel.Thm] =
      for {
        given_ <- premises.foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, x) => acc.flatMap(done => x.map(done :+ _)))
        target <- prop(goal)
        out <- tauto(given_, target)
      } yield out

    /** `antecedent ==> C`, with `C` what `body` proves from it. */
    private def given_(antecedent: String)(body: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      assumed(antecedent).flatMap(held => body(held._2).flatMap(rules.disch(held._1, _)))

    /** A linear claim of the naturals that follows from linear facts under one more premise. */
    private def implies(antecedent: String, conclusion: String, facts: Kernel.Thm*): R[Kernel.Thm] =
      given_(antecedent)(held => numLinText(held +: facts, conclusion))

    /** `f x = f y`, for `f` a function of one number written as text with a hole, from `x = y`. */
    private def under(function: String => String, result: Type, equation: Kernel.Thm): R[Kernel.Thm] =
      term(s"\\z:num. ${function("z")}", Type.fun(Numbers, result)).flatMap(Conv.apTerm(_, equation)).flatMap(beta)

    private def underBit(function: String => String, equation: Kernel.Thm): R[Kernel.Thm] = under(function, Type.Bool, equation)

    /** `NUM_SUB n k + k = n`, from facts that give `k <= n`. */
    private def subtracted(n: String, k: String, facts: Kernel.Thm*): R[Kernel.Thm] =
      numLinText(facts, s"$k <= $n").flatMap(le => at(fact("NUM_SUB_ADD"), s"$k <= $n ==> NUM_SUB ($n) ($k) + $k = $n").flatMap(mp(_, le)))

    /** Two sums up to `n` are equal when their terms are, `each` proving it at an `i < n` it is given. */
    private def termwise(left: String => String, right: String => String, n: String)(each: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        all <- given_(s"$i < $n")(each).flatMap(gen(_, iv))
        out <- lemma("SUM_CONGRUENCE", sequence(left), sequence(right), n).flatMap(mp(_, all))
      } yield out

    /** `p = q` from the equality of the coefficients at `n`. */
    private def fromCoefficients(p: String, q: String)(atN: R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        each <- atN.flatMap(gen(_, nv))
        out <- lemma("GF2_EQ", p, q).flatMap(mp(_, each))
      } yield out

    /** The equality of the coefficients at `n` from `p = q`. */
    private def atCoefficient(equation: Kernel.Thm, n: String): R[Kernel.Thm] =
      for {
        coefficient <- LogicError.lift(theory.constant(Coefficient, Type.fun(Polynomials, Bits)))
        index <- nm(n)
        out <- Conv.apTerm(coefficient, equation).flatMap(Conv.apThm(_, index))
      } yield out

    /** `x = y` for two polynomials, put through `function`. */
    private def underPolynomial(function: String => String, equation: Kernel.Thm): R[Kernel.Thm] =
      term(s"\\z:gf2poly. ${function("z")}", Type.fun(Polynomials, Polynomials)).flatMap(Conv.apTerm(_, equation)).flatMap(beta)

    private def definition(name: String): R[Kernel.Thm] = definitions.get(name).toRight(MissingDefinition(name))

    /* ------------------------------------------------------------ sums in GF(2) */

    def sumCongruence: R[Kernel.Thm] = {
      def below(n: String): String = s"!i:num. i < $n ==> (${f("i")} = ${g("i")})"
      def same(n: String): String = s"${sum("l", f, n)} = ${sum("l", g, n)}"
      for {
        body <- prop(s"(${below(n)}) ==> (${same(n)})")
        proved <- induct(nv, body)(
          base => given_(below("0"))(_ => close(same("0"))(emptySum(f), emptySum(g))).flatMap(landsOn(_)(base)),
          (nn, hyp, _) => {
            val N = v(nn.name)
            given_(below(s"SUC $N")) { held =>
              for {
                lower <- given_(s"$i < $N")(lt =>
                  numLinText(Seq(lt), s"$i < SUC $N").flatMap(up => of(held, i).flatMap(mp(_, up)))).flatMap(gen(_, iv))
                before <- mp(hyp, lower)
                last <- numLinText(Seq.empty, s"$N < SUC $N").flatMap(up => of(held, N).flatMap(mp(_, up)))
                out <- close(same(s"SUC $N"))(Right(before), Right(last), lastTerm(f, N), lastTerm(g, N))
              } yield out
            }
          }
        )
        out <- rules.spec(nv, proved).flatMap(gen(_, fv, gv, nv))
      } yield out
    }

    def sumAdd: R[Kernel.Thm] = {
      val both: String => String = x => xor(f(x), g(x))
      def claim(n: String): String = s"${sum("l", both, n)} = ${xor(sum("l", f, n), sum("l", g, n))}"
      byIndex(claim)(close(claim("0"))(emptySum(both), emptySum(f), emptySum(g))) { (N, hyp) =>
        close(claim(s"SUC $N"))(Right(hyp), lastTerm(both, N), lastTerm(f, N), lastTerm(g, N))
      }.flatMap(gen(_, fv, gv, nv))
    }

    def sumScale: R[Kernel.Thm] = {
      val scaled: String => String = x => s"$a /\\ ${f(x)}"
      def claim(n: String): String = s"${sum("l", scaled, n)} = ($a /\\ ${sum("l", f, n)})"
      byIndex(claim)(close(claim("0"))(emptySum(scaled), emptySum(f))) { (N, hyp) =>
        close(claim(s"SUC $N"))(Right(hyp), lastTerm(scaled, N), lastTerm(f, N))
      }.flatMap(gen(_, av, fv, nv))
    }

    /** `claim(n)` at the variable `n`, by induction. */
    private def byIndex(claim: String => String)(base: R[Kernel.Thm])(step: (String, Kernel.Thm) => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        body <- prop(claim(n))
        proved <- induct(nv, body)(goal => base.flatMap(landsOn(_)(goal)), (nn, hyp, goal) => step(v(nn.name), hyp).flatMap(landsOn(_)(goal)))
        out <- rules.spec(nv, proved)
      } yield out

    /** The first term taken off instead of the last. */
    def sumFront: R[Kernel.Thm] = {
      val shifted: String => String = x => f(s"SUC ($x)")
      def claim(n: String): String = s"${sum("l", f, s"SUC $n")} = ${xor(f("0"), sum("l", shifted, n))}"
      byIndex(claim)(close(claim("0"))(emptySum(f), lastTerm(f, "0"), emptySum(shifted))) { (N, hyp) =>
        close(claim(s"(SUC $N)"))(Right(hyp), lastTerm(f, s"SUC $N"), lastTerm(shifted, N))
      }.flatMap(gen(_, fv, nv))
    }

    /** `f 0 + ... + f n` read from its other end. */
    def sumReverse: R[Kernel.Thm] = {
      def back(n: String): String => String = x => f(s"NUM_SUB ($n) ($x)")
      def claim(n: String): String = s"${sum("l", back(n), s"SUC $n")} = ${sum("l", f, s"SUC $n")}"
      byIndex(claim)(
        for {
          same <- at(fact("NUM_SUB_REFL"), "NUM_SUB 0 0 = 0").flatMap(underBit(f, _))
          out <- close(claim("0"))(Right(same), emptySum(back("0")), emptySum(f), lastTerm(back("0"), "0"), lastTerm(f, "0"))
        } yield out
      ) { (N, hyp) =>
        val up = s"SUC $N"
        for {
          first <- at(fact("NUM_SUB_ZERO"), s"NUM_SUB ($up) 0 = $up").flatMap(underBit(f, _))
          rest <- termwise(x => f(s"NUM_SUB ($up) (SUC ($x))"), back(N), up)(_ =>
            at(fact("NUM_SUB_SUC_SUC"), s"NUM_SUB ($up) (SUC $i) = NUM_SUB $N $i").flatMap(underBit(f, _)))
          out <- close(claim(s"($up)"))(Right(hyp), Right(first), Right(rest), lemma("SUM_FRONT", sequence(back(up)), up), lastTerm(f, up))
        } yield out
      }.flatMap(gen(_, fv, nv))
    }

    /** A sum does not change past the point where its terms stop. */
    def sumExtend: R[Kernel.Thm] = {
      val stops = s"!i:num. $m <= i ==> ~${f("i")}"
      def claim(n: String): String = s"${sum("l", f, s"$m + $n")} = ${sum("l", f, m)}"
      val upTo: String => String = z => sum("l", f, z)
      for {
        held <- assumed(stops)
        proved <- byIndex(claim)(num(s"$m + 0 = $m").flatMap(underBit(upTo, _))) { (N, hyp) =>
          for {
            up <- numLinText(Seq.empty, s"$m + SUC $N = SUC ($m + $N)").flatMap(underBit(upTo, _))
            past <- numLinText(Seq.empty, s"$m <= $m + $N").flatMap(le => of(held._2, s"$m + $N").flatMap(mp(_, le)))
            out <- close(claim(s"SUC $N"))(Right(hyp), Right(up), Right(past), lastTerm(f, s"$m + $N"))
          } yield out
        }
        out <- rules.disch(held._1, proved).flatMap(gen(_, fv, mv, nv))
      } yield out
    }

    /** The pairs `(i, j)` with `i + j < n`, summed by diagonals and by rows. */
    def sumTriangle: R[Kernel.Thm] = {
      val t: (String, String) => String = (x, y) => s"(t:num->num->bool) ($x) ($y)"
      val tv = Term.variable("t", Type.fun(Numbers, Bits))
      val diagonal: String => String = x => sum("j", j => t(j, s"NUM_SUB ($x) $j"), s"SUC ($x)")
      def row(n: String): String => String = x => sum("j", j => t(x, j), s"NUM_SUB ($n) ($x)")
      def claim(n: String): String = s"${sum("l", diagonal, n)} = ${sum("l", row(n), n)}"
      byIndex(claim)(close(claim("0"))(emptySum(diagonal), emptySum(row("0")))) { (N, hyp) =>
        val up = s"SUC $N"
        val end: String => String = x => t(x, s"NUM_SUB $N ($x)")
        for {
          longer <- termwise(row(up), x => xor(row(N)(x), end(x)), up) { lt =>
            for {
              whole <- subtracted(up, i, lt)
              part <- subtracted(N, i, lt)
              length <- numLinText(Seq(whole, part), s"NUM_SUB ($up) $i = SUC (NUM_SUB $N $i)")
              moved <- underBit(z => sum("j", j => t(i, j), z), length)
              last <- lemma("GF2_SUM_SUC", s"\\j:num. ${t(i, "j")}", s"NUM_SUB $N $i")
              out <- trans(moved, last)
            } yield out
          }
          apart <- lemma("SUM_ADD", sequence(row(N)), sequence(end), up)
          empty <- at(fact("NUM_SUB_REFL"), s"NUM_SUB $N $N = 0").flatMap(underBit(z => sum("j", j => t(N, j), z), _))
          nothing <- lemma("GF2_SUM_ZERO", s"\\j:num. ${t(N, "j")}")
          out <- close(claim(up))(Right(hyp), Right(longer), Right(apart), Right(empty), Right(nothing), lastTerm(diagonal, N), lastTerm(row(N), N))
        } yield out
      }.flatMap(gen(_, tv, nv))
    }

    /** A sum with one term that can be on. */
    def sumPoint: R[Kernel.Thm] = {
      def below(n: String): String = s"!i:num. i < $n ==> ~(i = $m) ==> ~${f("i")}"
      def value(n: String): String = s"${sum("l", f, n)} = ($m < $n /\\ ${f(m)})"
      for {
        body <- prop(s"(${below(n)}) ==> (${value(n)})")
        proved <- induct(nv, body)(
          base => given_(below("0"))(_ =>
            at(fact("NUM_NOT_LT_ZERO"), s"~($m < 0)").flatMap(none => close(value("0"))(Right(none), emptySum(f)))).flatMap(landsOn(_)(base)),
          (nn, hyp, _) => {
            val N = v(nn.name); val up = s"SUC $N"
            given_(below(up)) { held =>
              for {
                lower <- given_(s"$i < $N")(lt =>
                  numLinText(Seq(lt), s"$i < $up").flatMap(w => of(held, i).flatMap(mp(_, w)))).flatMap(gen(_, iv))
                before <- mp(hyp, lower)
                last <- numLinText(Seq.empty, s"$N < $up").flatMap(w => of(held, N).flatMap(mp(_, w)))
                out <- cases(s"$N = $m")(
                  same =>
                    for {
                      out_ <- numLinText(Seq(same), s"~($m < $N)")
                      in <- numLinText(Seq(same), s"$m < $up")
                      term <- underBit(f, same)
                      out <- close(value(up))(Right(before), Right(out_), Right(in), Right(term), lastTerm(f, N))
                    } yield out,
                  other =>
                    for {
                      wider <- implies(s"$m < $N", s"$m < $up")
                      narrower <- implies(s"$m < $up", s"$m < $N", other)
                      out <- close(value(up))(Right(before), Right(last), Right(other), Right(wider), Right(narrower), lastTerm(f, N))
                    } yield out
                )
              } yield out
            }
          }
        )
        out <- rules.spec(nv, proved).flatMap(gen(_, fv, mv, nv))
      } yield out
    }

    /** An even number of terms that read the same from both ends sums to nothing: they pair off. */
    def sumSymmetric: R[Kernel.Thm] = {
      def mirrored(n: String): String = s"!i:num. i < 2 * $n ==> (${f("i")} = ${f(s"NUM_SUB (2 * $n) (SUC i)")})"
      def none(n: String): String = s"~${sum("l", f, s"2 * $n")}"
      val upTo: String => String = z => sum("l", f, z)
      for {
        body <- prop(s"!f:num->bool. (${mirrored(n)}) ==> ${none(n)}")
        proved <- induct(nv, body)(
          base =>
            given_(mirrored("0")) { _ =>
              numLinText(Seq.empty, "2 * 0 = (0:num)").flatMap(underBit(upTo, _)).flatMap(e => close(none("0"))(Right(e), emptySum(f)))
            }.flatMap(gen(_, fv)).flatMap(landsOn(_)(base)),
          (nn, hyp, goal) => {
            val N = v(nn.name); val up = s"SUC $N"; val inner = s"2 * $N"
            val shifted: String => String = x => f(s"SUC ($x)")
            given_(mirrored(up)) { held =>
              for {
                length <- numLinText(Seq.empty, s"2 * $up = SUC (SUC ($inner))").flatMap(underBit(upTo, _))
                ends <- for {
                  lt <- numLinText(Seq.empty, s"0 < 2 * $up")
                  le <- numLinText(Seq.empty, s"SUC 0 <= 2 * $up")
                  gap <- subtracted(s"2 * $up", "SUC 0", le)
                  index <- numLinText(Seq(gap), s"NUM_SUB (2 * $up) (SUC 0) = SUC ($inner)").flatMap(underBit(f, _))
                  pair <- of(held, "0").flatMap(mp(_, lt))
                  out <- trans(pair, index)
                } yield out
                middle <- given_(s"$i < $inner") { lt =>
                  for {
                    in <- numLinText(Seq(lt), s"SUC $i < 2 * $up")
                    pair <- of(held, s"SUC $i").flatMap(mp(_, in))
                    outer <- subtracted(s"2 * $up", s"SUC (SUC $i)", in)
                    within <- subtracted(inner, s"SUC $i", lt)
                    index <- numLinText(Seq(outer, within), s"NUM_SUB (2 * $up) (SUC (SUC $i)) = SUC (NUM_SUB ($inner) (SUC $i))").flatMap(underBit(f, _))
                    out <- trans(pair, index)
                  } yield out
                }.flatMap(gen(_, iv))
                rest <- of(hyp, sequence(shifted)).flatMap(mp(_, middle))
                out <- close(none(up))(Right(length), Right(ends), Right(rest), lastTerm(f, s"SUC ($inner)"), lemma("SUM_FRONT", sequence(f), inner))
              } yield out
            }.flatMap(gen(_, fv)).flatMap(landsOn(_)(goal))
          }
        )
        out <- rules.spec(nv, proved).flatMap(rules.spec(fv, _)).flatMap(gen(_, fv, nv))
      } yield out
    }

    /* ------------------------------------------------------------ the type and its coefficients */

    /** `|- (?n. !k. n <= k ==> ~f k) = (GF2_COEFF (GF2_POLY f) = f)`, the carving read at `f`. */
    private def carved(sequence: Term): R[Kernel.Thm] =
      for {
        free <- Term.destEq(repOfAbs.conclusion).map(_._2).flatMap(e => Term.destEq(e).map(_._2))
          .collect { case x: FVar => x }.toRight(NotOfForm("the carving at a variable", repOfAbs.conclusion))
        inst <- LogicError.lift(Kernel.inst(Map(free -> sequence), repOfAbs))
        out <- beta(inst)
      } yield out

    /** `|- GF2_POLY (GF2_COEFF p) = p`. */
    private def rebuilt(polynomial: Term): R[Kernel.Thm] =
      for {
        free <- Term.destEq(absOfRep.conclusion).map(_._2).collect { case x: FVar => x }
          .toRight(NotOfForm("the carving at a variable", absOfRep.conclusion))
        out <- LogicError.lift(Kernel.inst(Map(free -> polynomial), absOfRep))
      } yield out

    def coefficientBound: R[Kernel.Thm] =
      for {
        coefficient <- LogicError.lift(theory.constant(Coefficient, Type.fun(Polynomials, Bits)))
        sequence <- LogicError.lift(Term.app(coefficient, pv))
        same <- rebuilt(pv).flatMap(Conv.apTerm(coefficient, _))
        reading <- carved(sequence).flatMap(Conv.sym)
        out <- LogicError.lift(Kernel.eqMp(reading, same)).flatMap(gen(_, pv))
      } yield out

    def coefficientOfPoly: R[Kernel.Thm] =
      given_(ends(f)) { held =>
        for {
          reading <- carved(fv)
          same <- LogicError.lift(Kernel.eqMp(reading, held))
          out <- Conv.apThm(same, nv).flatMap(gen(_, nv))
        } yield out
      }.flatMap(gen(_, fv))

    def extensional: R[Kernel.Thm] =
      given_(s"!n:num. ${coeff(p, "n")} = ${coeff(q, "n")}") { held =>
        for {
          abstraction <- LogicError.lift(theory.constant(Abstraction, Type.fun(Bits, Polynomials)))
          same <- kit.classical.ext(logic, held).flatMap(Conv.apTerm(abstraction, _))
          left <- rebuilt(pv).flatMap(Conv.sym)
          right <- rebuilt(qv)
          out <- trans(left, same, right)
        } yield out
      }.flatMap(gen(_, pv, qv))

    /**
     * The coefficients of a constant defined as `GF2_POLY` of `body`, at `arguments`: `|- GF2_COEFF
     * (c args) n = body(n)`, given that `body` ends.
     */
    private def coefficients(name: String, arguments: List[Term], body: String => String, ending: R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        written <- definition(name).flatMap(Conv.unfold(_, arguments))
        here <- atCoefficient(written, n)
        known <- lemma("GF2_COEFF_POLY", s"\\n:num. ${body("n")}")
        value <- ending.flatMap(mp(known, _)).flatMap(of(_, n))
        out <- beta(here).flatMap(trans(_, value))
      } yield out

    /** `body` ends at `bound`, `each` proving that a `k` from `bound` on is off. */
    private def endsAt(body: String => String, bound: String)(each: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        predicate <- predicateOf(ends(body))
        all <- given_(s"$bound <= $k")(each).flatMap(gen(_, kv))
        witness <- nm(bound)
        out <- introduce(predicate, witness, all)
      } yield out

    private def neverOn: R[Kernel.Thm] = prop("F").flatMap(e => LogicError.lift(Kernel.assume(e)).flatMap(rules.notIntro(e, _)))

    def coefficientZero: R[Kernel.Thm] =
      for {
        value <- coefficients(Zero, Nil, _ => "F", endsAt(_ => "F", "0")(_ => neverOn))
        out <- close(s"~${coeff(Zero, n)}")(Right(value)).flatMap(gen(_, nv))
      } yield out

    /** The two constants whose one coefficient is at `index`. */
    def coefficientAt(name: String, index: String): R[Kernel.Thm] =
      coefficients(name, Nil, x => s"$x = $index", endsAt(x => s"$x = $index", s"SUC $index")(held =>
        numLinText(Seq(held), s"~($k = $index)"))).flatMap(gen(_, nv))

    /** `goal` from the bounds of `p` and of `q`, each handed over as a fact about every index from it on. */
    private def withBounds(use: (String, Kernel.Thm, String, Kernel.Thm) => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        first <- lemma("GF2_COEFF_BOUND", p)
        second <- lemma("GF2_COEFF_BOUND", q)
        out <- choose(first, "u")((_, atP) => choose(second, "w")((_, atQ) => use("(u:num)", atP, "(w:num)", atQ)))
      } yield out

    /** `~GF2_COEFF p x`, from the bound `held` and facts that put `x` past it. */
    private def past(held: Kernel.Thm, bound: String, x: String, facts: Kernel.Thm*): R[Kernel.Thm] =
      numLinText(facts, s"$bound <= $x").flatMap(le => of(held, x).flatMap(mp(_, le)))

    def coefficientAdd: R[Kernel.Thm] = {
      val body: String => String = x => xor(coeff(p, x), coeff(q, x))
      coefficients(Add, List(pv, qv), body, withBounds((bp, atP, bq, atQ) =>
        endsAt(body, s"$bp + $bq")(held => close(s"~(${body(k)})")(past(atP, bp, k, held), past(atQ, bq, k, held)))
      )).flatMap(gen(_, pv, qv, nv))
    }

    def coefficientMul: R[Kernel.Thm] = {
      val body: String => String = x => product(p, q, x)
      coefficients(Mul, List(pv, qv), body, withBounds((bp, atP, bq, atQ) =>
        endsAt(body, s"$bp + $bq") { held =>
          val term: String => String = x => s"${coeff(p, x)} /\\ ${coeff(q, s"NUM_SUB $k ($x)")}"
          for {
            off <- termwise(term, x => s"F /\\ (${term(x)})", s"SUC $k") { lt =>
              for {
                rest <- subtracted(k, i, lt)
                either <- numLinText(Seq(held, rest), s"$bp <= $i \\/ $bq <= NUM_SUB $k $i")
                out <- close(s"(${term(i)}) = (F /\\ (${term(i)}))")(Right(either), of(atP, i), of(atQ, s"NUM_SUB $k $i"))
              } yield out
            }
            scaled <- lemma("SUM_SCALE", "F", sequence(term), s"SUC $k")
            out <- close(s"~(${body(k)})")(Right(off), Right(scaled))
          } yield out
        }
      )).flatMap(gen(_, pv, qv, nv))
    }

    /* ------------------------------------------------------------ the ring laws */

    private def sumOf(x: String, y: String, n: String = n): R[Kernel.Thm] = lemma("GF2_COEFF_ADD", x, y, n)
    private def productOf(x: String, y: String, n: String = n): R[Kernel.Thm] = lemma("GF2_COEFF_MUL", x, y, n)

    /** An equation whose two sides have the same coefficients by propositional logic from `premises`. */
    private def sameCoefficients(x: String, y: String)(premises: R[Kernel.Thm]*): R[Kernel.Thm] =
      fromCoefficients(x, y)(close(s"${coeff(x, n)} = ${coeff(y, n)}")(premises*))

    def addSym: R[Kernel.Thm] = sameCoefficients(s"GF2_ADD $p $q", s"GF2_ADD $q $p")(sumOf(p, q), sumOf(q, p)).flatMap(gen(_, pv, qv))

    def addAssoc: R[Kernel.Thm] =
      sameCoefficients(s"GF2_ADD (GF2_ADD $p $q) $r", s"GF2_ADD $p (GF2_ADD $q $r)")(
        sumOf(s"GF2_ADD $p $q", r), sumOf(p, q), sumOf(p, s"GF2_ADD $q $r"), sumOf(q, r)).flatMap(gen(_, pv, qv, rv))

    def addZero: R[Kernel.Thm] =
      sameCoefficients(s"GF2_ADD $p $Zero", p)(sumOf(p, Zero), lemma("GF2_COEFF_ZERO", n)).flatMap(gen(_, pv))

    def addSelf: R[Kernel.Thm] =
      sameCoefficients(s"GF2_ADD $p $p", Zero)(sumOf(p, p), lemma("GF2_COEFF_ZERO", n)).flatMap(gen(_, pv))

    /** The terms of the coefficient of `x^n` in `x y`. */
    private def terms(x: String, y: String, n: String): String => String = j => s"${coeff(x, j)} /\\ ${coeff(y, s"NUM_SUB ($n) ($j)")}"

    /** The sum over `k <= n` read from its other end. */
    def mulSym: R[Kernel.Thm] = {
      val own = terms(p, q, n)
      for {
        reversed <- lemma("SUM_REVERSE", sequence(own), n)
        crossed <- termwise(x => own(s"NUM_SUB $n ($x)"), terms(q, p, n), s"SUC $n") { lt =>
          for {
            gap <- subtracted(n, i, lt)
            back <- numLinText(Seq(gap), s"NUM_SUB $n $i <= $n").flatMap(le => subtracted(n, s"NUM_SUB $n $i", le))
            index <- numLinText(Seq(gap, back), s"NUM_SUB $n (NUM_SUB $n $i) = $i").flatMap(underBit(z => coeff(q, z), _))
            out <- close(s"(${own(s"NUM_SUB $n $i")}) = (${terms(q, p, n)(i)})")(Right(index))
          } yield out
        }
        out <- sameCoefficients(s"GF2_MUL $p $q", s"GF2_MUL $q $p")(productOf(p, q), productOf(q, p), Right(reversed), Right(crossed))
          .flatMap(gen(_, pv, qv))
      } yield out
    }

    /** Both sides are the sum of `p_i q_j r_l` over `i + j + l = n`, by diagonals and by rows. */
    def mulAssoc: R[Kernel.Thm] = {
      val up = s"SUC $n"
      val t: (String, String) => String = (x, y) => s"${coeff(p, x)} /\\ (${coeff(q, y)} /\\ ${coeff(r, s"NUM_SUB $n (($x) + ($y))")})"
      val left = terms(s"GF2_MUL $p $q", r, n)
      val right = terms(p, s"GF2_MUL $q $r", n)
      val diagonal: String => String = x => sum("j", j => t(j, s"NUM_SUB ($x) $j"), s"SUC ($x)")
      val row: String => String = x => sum("j", j => t(x, j), s"NUM_SUB ($up) ($x)")
      for {
        triangle <- lemma("SUM_TRIANGLE", s"\\x:num. \\y:num. ${t("x", "y")}", up)
        diagonals <- termwise(left, diagonal, up) { _ =>
          val last = coeff(r, s"NUM_SUB $n $i")
          val within = terms(p, q, i)
          val j = v("j")
          for {
            inner <- given_(s"$j < SUC $i") { below =>
              for {
                index <- subtracted(i, j, below).flatMap(gap => numLinText(Seq(gap), s"$i = $j + NUM_SUB $i $j"))
                  .flatMap(underBit(z => coeff(r, s"NUM_SUB $n ($z)"), _))
                out <- close(s"($last /\\ (${within(j)})) = (${t(j, s"NUM_SUB $i $j")})")(Right(index))
              } yield out
            }.flatMap(gen(_, number("j")))
            same <- lemma("SUM_CONGRUENCE", s"\\j:num. $last /\\ (${within("j")})", s"\\j:num. ${t("j", s"NUM_SUB $i j")}", s"SUC $i").flatMap(mp(_, inner))
            scaled <- lemma("SUM_SCALE", last, sequence(within), s"SUC $i")
            out <- close(s"(${left(i)}) = (${diagonal(i)})")(productOf(p, q, i), Right(same), Right(scaled))
          } yield out
        }
        rows <- termwise(right, row, up) { lt =>
          val j = v("j")
          val gap = s"NUM_SUB $n $i"
          val within = terms(q, r, gap)
          for {
            inner <- given_(s"$j < SUC ($gap)") { _ =>
              for {
                index <- at(fact("NUM_SUB_SUB"), s"NUM_SUB ($gap) $j = NUM_SUB $n ($i + $j)").flatMap(underBit(z => coeff(r, z), _))
                out <- close(s"(${coeff(p, i)} /\\ (${within(j)})) = (${t(i, j)})")(Right(index))
              } yield out
            }.flatMap(gen(_, number("j")))
            same <- lemma("SUM_CONGRUENCE", s"\\j:num. ${coeff(p, i)} /\\ (${within("j")})", s"\\j:num. ${t(i, "j")}", s"SUC ($gap)").flatMap(mp(_, inner))
            scaled <- lemma("SUM_SCALE", coeff(p, i), sequence(within), s"SUC ($gap)")
            whole <- subtracted(up, i, lt)
            part <- subtracted(n, i, lt)
            length <- numLinText(Seq(whole, part), s"NUM_SUB ($up) $i = SUC ($gap)").flatMap(underBit(z => sum("j", x => t(i, x), z), _))
            out <- close(s"(${right(i)}) = (${row(i)})")(productOf(q, r, gap), Right(same), Right(scaled), Right(length))
          } yield out
        }
        out <- sameCoefficients(s"GF2_MUL (GF2_MUL $p $q) $r", s"GF2_MUL $p (GF2_MUL $q $r)")(
          productOf(s"GF2_MUL $p $q", r), productOf(p, s"GF2_MUL $q $r"), Right(triangle), Right(diagonals), Right(rows)).flatMap(gen(_, pv, qv, rv))
      } yield out
    }

    /** Only the last term of the coefficient of `p 1` can be on. */
    def mulOne: R[Kernel.Thm] = {
      val own = terms(One, p, n)
      for {
        others <- given_(s"$i < SUC $n")(_ =>
          given_(s"~($i = 0)")(apart => close(s"~(${own(i)})")(Right(apart), lemma("GF2_COEFF_ONE", i)))).flatMap(gen(_, iv))
        point <- lemma("SUM_POINT", sequence(own), "0", s"SUC $n").flatMap(mp(_, others))
        in <- numLinText(Seq.empty, s"0 < SUC $n")
        whole <- at(fact("NUM_SUB_ZERO"), s"NUM_SUB $n 0 = $n").flatMap(underBit(z => coeff(p, z), _))
        zero <- nm("0").map(Kernel.refl)
        flipped <- sameCoefficients(s"GF2_MUL $One $p", p)(productOf(One, p), Right(point), Right(in), Right(whole), lemma("GF2_COEFF_ONE", "0"), Right(zero))
        out <- lemma("GF2_MUL_SYM", p, One).flatMap(trans(_, flipped)).flatMap(gen(_, pv))
      } yield out
    }

    def mulZero: R[Kernel.Thm] = {
      val own = terms(p, Zero, n)
      for {
        off <- termwise(own, x => s"F /\\ (${own(x)})", s"SUC $n")(_ =>
          close(s"(${own(i)}) = (F /\\ (${own(i)}))")(lemma("GF2_COEFF_ZERO", s"NUM_SUB $n $i")))
        scaled <- lemma("SUM_SCALE", "F", sequence(own), s"SUC $n")
        out <- sameCoefficients(s"GF2_MUL $p $Zero", Zero)(productOf(p, Zero), Right(off), Right(scaled), lemma("GF2_COEFF_ZERO", n)).flatMap(gen(_, pv))
      } yield out
    }

    def mulDistribute: R[Kernel.Thm] = {
      val both = terms(p, s"GF2_ADD $q $r", n)
      val (first, second) = (terms(p, q, n), terms(p, r, n))
      for {
        each <- termwise(both, x => xor(first(x), second(x)), s"SUC $n")(_ =>
          close(s"(${both(i)}) = ${xor(first(i), second(i))}")(sumOf(q, r, s"NUM_SUB $n $i")))
        apart <- lemma("SUM_ADD", sequence(first), sequence(second), s"SUC $n")
        out <- sameCoefficients(s"GF2_MUL $p (GF2_ADD $q $r)", s"GF2_ADD (GF2_MUL $p $q) (GF2_MUL $p $r)")(
          productOf(p, s"GF2_ADD $q $r"), sumOf(s"GF2_MUL $p $q", s"GF2_MUL $p $r"), productOf(p, q), productOf(p, r), Right(each), Right(apart))
          .flatMap(gen(_, pv, qv, rv))
      } yield out
    }

    /* ------------------------------------------------------------ powers of x */

    /** Multiplying by `x` moves every coefficient up by one. */
    def coefficientXMul: R[Kernel.Thm] = {
      def own(n: String) = terms(Variable, p, n)
      def point(n: String): R[Kernel.Thm] =
        given_(s"$i < SUC ($n)")(_ =>
          given_(s"~($i = 1)")(apart => close(s"~(${own(n)(i)})")(Right(apart), lemma("GF2_COEFF_X", i)))).flatMap(gen(_, iv))
          .flatMap(others => lemma("SUM_POINT", sequence(own(n)), "1", s"SUC ($n)").flatMap(mp(_, others)))
      for {
        outside <- numLinText(Seq.empty, "~((1:num) < SUC 0)")
        low <- close(s"~${coeff(s"GF2_MUL $Variable $p", "0")}")(productOf(Variable, p, "0"), point("0"), Right(outside))
        inside <- numLinText(Seq.empty, s"1 < SUC (SUC $n)")
        unit <- nm("1").map(Kernel.refl)
        gap <- numLinText(Seq.empty, s"1 <= SUC $n").flatMap(le => subtracted(s"SUC $n", "1", le))
        index <- numLinText(Seq(gap), s"NUM_SUB (SUC $n) 1 = $n").flatMap(underBit(z => coeff(p, z), _))
        high <- close(s"${coeff(s"GF2_MUL $Variable $p", s"SUC $n")} = ${coeff(p, n)}")(
          productOf(Variable, p, s"SUC $n"), point(s"SUC $n"), Right(inside), lemma("GF2_COEFF_X", "1"), Right(unit), Right(index)).flatMap(gen(_, nv))
        out <- conj(low, high).flatMap(gen(_, pv))
      } yield out
    }

    def coefficientPowX: R[Kernel.Thm] = {
      def power(n: String): String = s"GF2_POW $Variable ($n)"
      def claim(n: String, k: String): String = s"${coeff(power(n), k)} = ($k = $n)"
      byIndex(n => s"!k:num. ${claim(n, "k")}")(
        for {
          one <- lemma("GF2_POW_ZERO", Variable).flatMap(atCoefficient(_, k))
          out <- close(claim("0", k))(Right(one), lemma("GF2_COEFF_ONE", k)).flatMap(gen(_, kv))
        } yield out
      ) { (N, hyp) =>
        val up = s"SUC $N"
        for {
          written <- lemma("GF2_POW_SUC", Variable, N)
          moved <- lemma("COEFF_X_MUL", power(N)).flatMap(split)
          body <- prop(claim(up, k))
          out <- induct(kv, body)(
            base =>
              for {
                apart <- numLinText(Seq.empty, s"~(0 = $up)")
                here <- atCoefficient(written, "0")
                out <- close(claim(up, "0"))(Right(here), Right(moved(0)), Right(apart)).flatMap(landsOn(_)(base))
              } yield out,
            (kk, _, goal) => {
              val K = v(kk.name)
              for {
                here <- atCoefficient(written, s"SUC $K")
                before <- of(moved(1), K)
                down <- implies(s"SUC $K = $up", s"$K = $N")
                above <- implies(s"$K = $N", s"SUC $K = $up")
                out <- close(claim(up, s"SUC $K"))(Right(here), Right(before), of(hyp, K), Right(down), Right(above)).flatMap(landsOn(_)(goal))
              } yield out
            }
          )
        } yield out
      }.flatMap(gen(_, nv))
    }

    /* ------------------------------------------------------------ the leading coefficient */

    /** The coefficient of `p` at `d` is on and none above it is. */
    private def leads(p: String, d: String): String = s"${coeff(p, d)} /\\ (!k:num. $d < k ==> ~${coeff(p, "k")})"

    /** `!k. n <= k ==> ~GF2_COEFF p k`. */
    private def bounds(n: String): String = s"!k:num. $n <= k ==> ~${coeff(p, "k")}"

    /** A polynomial that is not zero has a last coefficient that is on: one below the least bound. */
    def degree: R[Kernel.Thm] = {
      val some = s"?d:num. ${leads(p, "d")}"
      def least(n: String): String = s"(${bounds(n)}) /\\ (!m:num. m < $n ==> ~(${bounds("m")}))"
      given_(s"~($p = $Zero)") { nonzero =>
        for {
          predicate <- predicateOf(s"?n:num. ${bounds("n")}")
          found <- fact("NUM_LEAST").flatMap(rules.spec(predicate, _)).flatMap(beta)
          exists <- lemma("GF2_COEFF_BOUND", p).flatMap(mp(found, _))
          wanted <- predicateOf(some)
          body <- prop(s"(${least(n)}) ==> ($some)")
          each <- induct(nv, body)(
            base =>
              given_(least("0")) { held =>
                for {
                  all <- rules.conjElim1(held)
                  zero <- sameCoefficients(p, Zero)(
                    numLinText(Seq.empty, s"0 <= $n").flatMap(le => of(all, n).flatMap(mp(_, le))), lemma("GF2_COEFF_ZERO", n))
                  absurd <- rules.notElim(nonzero, zero)
                  goal <- prop(some)
                  out <- rules.falsityElim(goal, absurd)
                } yield out
              }.flatMap(landsOn(_)(base)),
            (dd, _, goal) => {
              val D = v(dd.name)
              given_(least(s"SUC $D")) { held =>
                for {
                  all <- rules.conjElim1(held)
                  none <- rules.conjElim2(held)
                  refused <- numLinText(Seq.empty, s"$D < SUC $D").flatMap(lt => of(none, D).flatMap(mp(_, lt)))
                  above <- given_(s"$D < $k")(lt =>
                    numLinText(Seq(lt), s"SUC $D <= $k").flatMap(le => of(all, k).flatMap(mp(_, le)))).flatMap(gen(_, kv))
                  on <- for {
                    off <- assumed(s"~${coeff(p, D)}")
                    lower <- given_(s"$D <= $k") { le =>
                      for {
                        either <- numLinText(Seq(le), s"$k = $D \\/ $D < $k")
                        here <- assumed(s"$k = $D")
                        same <- underBit(z => coeff(p, z), here._2)
                        first <- close(s"~${coeff(p, k)}")(Right(same), Right(off._2))
                        beyond <- assumed(s"$D < $k").flatMap(lt => of(above, k).flatMap(mp(_, lt._2)))
                        out <- rules.disjElim(either, first, beyond)
                      } yield out
                    }.flatMap(gen(_, kv))
                    contra <- rules.notElim(refused, lower).flatMap(rules.notIntro(off._1, _))
                    out <- close(coeff(p, D))(Right(contra))
                  } yield out
                  both <- conj(on, above)
                  out <- introduce(wanted, dd, both)
                } yield out
              }.flatMap(landsOn(_)(goal))
            }
          )
          out <- choose(exists, "n")((least, held) => rules.spec(least, each).flatMap(beta).flatMap(mp(_, held)))
        } yield out
      }.flatMap(gen(_, pv))
    }

    /** The leading coefficients multiply: at `d + e` the one pair that is on is `(d, e)`. */
    def leading: R[Kernel.Thm] = {
      val (d, e) = (v("d"), v("e"))
      val own = terms(p, q, s"$d + $e")
      val (hypP, hypQ) = (leads(p, d), leads(q, e))
      given_(s"(${hypP}) /\\ (${hypQ})") { held =>
        for {
          leftParts <- rules.conjElim1(held)
          rightParts <- rules.conjElim2(held)
          onP <- rules.conjElim1(leftParts); aboveP <- rules.conjElim2(leftParts)
          onQ <- rules.conjElim1(rightParts); aboveQ <- rules.conjElim2(rightParts)
          others <- given_(s"$i < SUC ($d + $e)")(lt =>
            given_(s"~($i = $d)") { apart =>
              for {
                gap <- subtracted(s"$d + $e", i, lt)
                either <- numLinText(Seq(apart, gap), s"$d < $i \\/ $e < NUM_SUB ($d + $e) $i")
                out <- close(s"~(${own(i)})")(Right(either), of(aboveP, i), of(aboveQ, s"NUM_SUB ($d + $e) $i"))
              } yield out
            }).flatMap(gen(_, iv))
          point <- lemma("SUM_POINT", sequence(own), d, s"SUC ($d + $e)").flatMap(mp(_, others))
          in <- numLinText(Seq.empty, s"$d < SUC ($d + $e)")
          gap <- numLinText(Seq.empty, s"$d <= $d + $e").flatMap(le => subtracted(s"$d + $e", d, le))
          index <- numLinText(Seq(gap), s"NUM_SUB ($d + $e) $d = $e").flatMap(underBit(z => coeff(q, z), _))
          out <- close(coeff(s"GF2_MUL $p $q", s"$d + $e"))(productOf(p, q, s"$d + $e"), Right(point), Right(in), Right(index), Right(onP), Right(onQ))
        } yield out
      }.flatMap(gen(_, pv, qv, number("d"), number("e")))
    }

    /** `use` at the leading indices `d` of `p` and `e` of `q`, neither of which is zero, with `GF2_COEFF (p q) (d + e)`. */
    private def leadingOf(nonzeroP: Kernel.Thm, nonzeroQ: Kernel.Thm)(use: (Kernel.Thm, Kernel.Thm) => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        first <- lemma("DEGREE", p).flatMap(mp(_, nonzeroP))
        second <- lemma("DEGREE", q).flatMap(mp(_, nonzeroQ))
        out <- choose(first, "d")((_, atD) => choose(second, "e")((_, atE) =>
          conj(atD, atE).flatMap(both => lemma("LEADING", p, q, v("d"), v("e")).flatMap(mp(_, both))).flatMap(use(atD, _))))
      } yield out

    def mulEqZero: R[Kernel.Thm] =
      given_(s"GF2_MUL $p $q = $Zero") { equation =>
        val goal = s"$p = $Zero \\/ $q = $Zero"
        cases(s"$p = $Zero")(
          yes => close(goal)(Right(yes)),
          notP => cases(s"$q = $Zero")(
            yes => close(goal)(Right(yes)),
            notQ => leadingOf(notP, notQ)((_, on) =>
              close(goal)(Right(on), atCoefficient(equation, s"${v("d")} + ${v("e")}"), lemma("GF2_COEFF_ZERO", s"${v("d")} + ${v("e")}")))
          )
        )
      }.flatMap(gen(_, pv, qv))

    /** `1` is not `0`: they differ at `x^0`. */
    private def oneNotZero(equation: Kernel.Thm): R[Kernel.Thm] =
      nm("0").map(Kernel.refl).flatMap(same =>
        close("F")(atCoefficient(equation, "0"), lemma("GF2_COEFF_ONE", "0"), lemma("GF2_COEFF_ZERO", "0"), Right(same)))

    /** `d + e` is `0` where `p q` is `1`, so `p` has one coefficient that is on, at `0`. */
    def unit: R[Kernel.Thm] =
      given_(s"GF2_MUL $p $q = $One") { equation =>
        /** `~(x = 0)` when `x = 0` makes the product `0`. */
        def nonzero(x: String, vanishes: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
          assumed(s"$x = $Zero").flatMap(held =>
            vanishes(held._2).flatMap(product => Conv.sym(equation).flatMap(trans(_, product))).flatMap(oneNotZero).flatMap(rules.notIntro(held._1, _)))
        for {
          notQ <- nonzero(q, zero => underPolynomial(z => s"GF2_MUL $p $z", zero).flatMap(e => lemma("GF2_MUL_ZERO", p).flatMap(trans(e, _))))
          notP <- nonzero(p, zero =>
            for {
              turned <- lemma("GF2_MUL_SYM", p, q)
              e <- underPolynomial(z => s"GF2_MUL $q $z", zero)
              none <- lemma("GF2_MUL_ZERO", q)
              out <- trans(turned, e, none)
            } yield out)
          out <- leadingOf(notP, notQ) { (atD, on) =>
            val (d, e) = (v("d"), v("e"))
            for {
              total <- close(s"$d + $e = 0")(Right(on), atCoefficient(equation, s"$d + $e"), lemma("GF2_COEFF_ONE", s"$d + $e"))
              zero <- numLinText(Seq(total), s"$d = 0")
              onD <- rules.conjElim1(atD)
              above <- rules.conjElim2(atD)
              first <- underBit(z => coeff(p, z), zero)
              same <- fromCoefficients(p, One)(
                cases(s"$n = 0")(
                  yes => underBit(z => coeff(p, z), yes).flatMap(there =>
                    close(s"${coeff(p, n)} = ${coeff(One, n)}")(Right(yes), Right(there), Right(first), Right(onD), lemma("GF2_COEFF_ONE", n))),
                  no => numLinText(Seq(no, zero), s"$d < $n").flatMap(lt => of(above, n).flatMap(mp(_, lt))).flatMap(off =>
                    close(s"${coeff(p, n)} = ${coeff(One, n)}")(Right(no), Right(off), lemma("GF2_COEFF_ONE", n)))
                ))
            } yield same
          }
        } yield out
      }.flatMap(gen(_, pv, qv))

    /** The two cross terms are one polynomial twice. */
    def squareAdd: R[Kernel.Thm] = {
      val both = s"GF2_ADD $p $q"
      def spread(x: String): R[Vector[Kernel.Thm]] =
        for {
          turned <- lemma("GF2_MUL_SYM", both, x).flatMap(atCoefficient(_, n))
          apart <- lemma("GF2_MUL_DISTRIBUTE", x, p, q).flatMap(atCoefficient(_, n))
          sum <- sumOf(s"GF2_MUL $x $p", s"GF2_MUL $x $q")
        } yield Vector(turned, apart, sum)
      for {
        whole <- lemma("GF2_MUL_DISTRIBUTE", both, p, q).flatMap(atCoefficient(_, n))
        whole_ <- sumOf(s"GF2_MUL ($both) $p", s"GF2_MUL ($both) $q")
        first <- spread(p)
        second <- spread(q)
        crossed <- lemma("GF2_MUL_SYM", p, q).flatMap(atCoefficient(_, n))
        premises = Vector(whole, whole_, crossed) ++ first ++ second
        out <- sameCoefficients(s"GF2_MUL ($both) ($both)", s"GF2_ADD (GF2_MUL $p $p) (GF2_MUL $q $q)")(
          (premises.map(Right(_)) :+ sumOf(s"GF2_MUL $p $p", s"GF2_MUL $q $q"))*).flatMap(gen(_, pv, qv))
      } yield out
    }

    def powAdd: R[Kernel.Thm] = {
      def power(n: String): String = s"GF2_POW $p ($n)"
      val index: String => String = z => power(z)
      def claim(m: String): String = s"${power(s"$m + $n")} = GF2_MUL (${power(m)}) (${power(n)})"
      for {
        body <- prop(claim(m))
        proved <- induct(mv, body)(
          base =>
            for {
              left <- num(s"0 + $n = $n").flatMap(under(index, Polynomials, _))
              one <- lemma("GF2_MUL_ONE", power(n)).flatMap(Conv.sym)
              turned <- lemma("GF2_MUL_SYM", power(n), One)
              first <- lemma("GF2_POW_ZERO", p).flatMap(Conv.sym).flatMap(underPolynomial(z => s"GF2_MUL $z (${power(n)})", _))
              out <- trans(left, one, turned, first).flatMap(landsOn(_)(base))
            } yield out,
          (mm, hyp, goal) => {
            val M = v(mm.name)
            for {
              left <- numLinText(Seq.empty, s"SUC $M + $n = SUC ($M + $n)").flatMap(under(index, Polynomials, _))
              opened <- lemma("GF2_POW_SUC", p, s"$M + $n")
              inside <- underPolynomial(z => s"GF2_MUL $p $z", hyp)
              grouped <- lemma("GF2_MUL_ASSOC", p, power(M), power(n)).flatMap(Conv.sym)
              closed <- lemma("GF2_POW_SUC", p, M).flatMap(Conv.sym).flatMap(underPolynomial(z => s"GF2_MUL $z (${power(n)})", _))
              out <- trans(left, opened, inside, grouped, closed).flatMap(landsOn(_)(goal))
            } yield out
          }
        )
        out <- rules.spec(mv, proved).flatMap(gen(_, pv, mv, nv))
      } yield out
    }

    /* ------------------------------------------------------------ evaluation */

    /** The term of the value of `x` at `a`: its coefficient times the power of `a`, which is `1` at `0` and `a` above. */
    private def weighed(x: String): String => String = j => s"${coeff(x, j)} /\\ (($j) = 0 \\/ $a)"

    /** The value is the sum up to any bound: the chosen bound and that one are both extended to their sum. */
    def evalBound: R[Kernel.Thm] =
      given_(bounds(n)) { held =>
        val body = weighed(p)
        for {
          chosen <- lemma("GF2_COEFF_BOUND", p).flatMap(kit.classical.witness).flatMap(beta)
          own = s"(select (\\n:num. ${bounds("n")}))"
          written <- term(p, Polynomials).flatMap(x => definition(Evaluation).flatMap(Conv.unfold(_, List(x, av)))).flatMap(beta)
          stops = (bound: String, off: Kernel.Thm) =>
            given_(s"$bound <= $i")(le => of(off, i).flatMap(mp(_, le)).flatMap(o => close(s"~(${body(i)})")(Right(o)))).flatMap(gen(_, iv))
          first <- stops(own, chosen).flatMap(off => lemma("SUM_EXTEND", sequence(body), own, n).flatMap(mp(_, off)))
          second <- stops(n, held).flatMap(off => lemma("SUM_EXTEND", sequence(body), n, own).flatMap(mp(_, off)))
          same <- num(s"$own + $n = $n + $own").flatMap(underBit(z => sum("l", body, z), _))
          out <- close(s"GF2_EVAL $p $a = ${sum("l", body, n)}")(Right(written), Right(first), Right(second), Right(same))
        } yield out
      }.flatMap(gen(_, pv, av, nv))

    /** The value of `x` as the sum up to `bound`, `each` proving that a coefficient from it on is off. */
    private def valueUpTo(x: String, bound: String)(each: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      given_(s"$bound <= $k")(each).flatMap(gen(_, kv)).flatMap(off => lemma("EVAL_BOUND", x, a, bound).flatMap(mp(_, off)))

    def evalZero: R[Kernel.Thm] =
      valueUpTo(Zero, "0")(_ => lemma("GF2_COEFF_ZERO", k)).flatMap(value =>
        close(s"~GF2_EVAL $Zero $a")(Right(value), emptySum(weighed(Zero)))).flatMap(gen(_, av))

    def evalOne: R[Kernel.Thm] =
      for {
        value <- valueUpTo(One, "SUC 0")(le =>
          numLinText(Seq(le), s"~($k = 0)").flatMap(apart => close(s"~${coeff(One, k)}")(Right(apart), lemma("GF2_COEFF_ONE", k))))
        zero <- nm("0").map(Kernel.refl)
        out <- close(s"GF2_EVAL $One $a")(Right(value), lastTerm(weighed(One), "0"), emptySum(weighed(One)), lemma("GF2_COEFF_ONE", "0"), Right(zero))
          .flatMap(gen(_, av))
      } yield out

    def evalX: R[Kernel.Thm] = {
      val body = weighed(Variable)
      for {
        value <- valueUpTo(Variable, "SUC 1")(le =>
          numLinText(Seq(le), s"~($k = 1)").flatMap(apart => close(s"~${coeff(Variable, k)}")(Right(apart), lemma("GF2_COEFF_X", k))))
        others <- given_(s"$i < SUC 1")(_ =>
          given_(s"~($i = 1)")(apart => close(s"~(${body(i)})")(Right(apart), lemma("GF2_COEFF_X", i)))).flatMap(gen(_, iv))
        point <- lemma("SUM_POINT", sequence(body), "1", "SUC 1").flatMap(mp(_, others))
        in <- numLinText(Seq.empty, "(1:num) < SUC 1")
        unit <- nm("1").map(Kernel.refl)
        apart <- numLinText(Seq.empty, "~((1:num) = 0)")
        out <- close(s"GF2_EVAL $Variable $a = $a")(Right(value), Right(point), Right(in), Right(unit), Right(apart), lemma("GF2_COEFF_X", "1"))
          .flatMap(gen(_, av))
      } yield out
    }

    def evalAdd: R[Kernel.Thm] = {
      val both = s"GF2_ADD $p $q"
      withBounds { (bp, atP, bq, atQ) =>
        val bound = s"$bp + $bq"
        for {
          ofP <- valueUpTo(p, bound)(le => past(atP, bp, k, le))
          ofQ <- valueUpTo(q, bound)(le => past(atQ, bq, k, le))
          ofBoth <- valueUpTo(both, bound)(le => close(s"~${coeff(both, k)}")(past(atP, bp, k, le), past(atQ, bq, k, le), sumOf(p, q, k)))
          each <- termwise(weighed(both), x => xor(weighed(p)(x), weighed(q)(x)), bound)(_ =>
            close(s"(${weighed(both)(i)}) = ${xor(weighed(p)(i), weighed(q)(i))}")(sumOf(p, q, i)))
          apart <- lemma("SUM_ADD", sequence(weighed(p)), sequence(weighed(q)), bound)
          out <- close(s"GF2_EVAL ($both) $a = ${xor(s"GF2_EVAL $p $a", s"GF2_EVAL $q $a")}")(
            Right(ofP), Right(ofQ), Right(ofBoth), Right(each), Right(apart))
        } yield out
      }.flatMap(gen(_, pv, qv, av))
    }

    /** The value of the product is the sum of `p_i a^i q_j a^j` by diagonals, and by rows it is one value times the other. */
    def evalMul: R[Kernel.Thm] = {
      val both = s"GF2_MUL $p $q"
      val (wp, wq) = (weighed(p), weighed(q))
      withBounds { (bp, atP, bq, atQ) =>
        val bound = s"$bp + $bq"
        val t: (String, String) => String = (x, y) => s"(${wp(x)}) /\\ (${wq(y)})"
        val diagonal: String => String = x => sum("j", j => t(j, s"NUM_SUB ($x) $j"), s"SUC ($x)")
        val row: String => String = x => sum("j", j => t(x, j), s"NUM_SUB ($bound) ($x)")
        val valueQ = sum("l", wq, bq)
        val j = v("j")
        for {
          ofP <- valueUpTo(p, bound)(le => past(atP, bp, k, le))
          ofQ <- valueUpTo(q, bq)(le => past(atQ, bq, k, le))
          ofBoth <- valueUpTo(both, bound) { le =>
            val term = terms(p, q, k)
            for {
              off <- termwise(term, x => s"F /\\ (${term(x)})", s"SUC $k") { lt =>
                for {
                  rest <- subtracted(k, i, lt)
                  either <- numLinText(Seq(le, rest), s"$bp <= $i \\/ $bq <= NUM_SUB $k $i")
                  out <- close(s"(${term(i)}) = (F /\\ (${term(i)}))")(Right(either), of(atP, i), of(atQ, s"NUM_SUB $k $i"))
                } yield out
              }
              scaled <- lemma("SUM_SCALE", "F", sequence(term), s"SUC $k")
              out <- close(s"~${coeff(both, k)}")(productOf(p, q, k), Right(off), Right(scaled))
            } yield out
          }
          triangle <- lemma("SUM_TRIANGLE", s"\\x:num. \\y:num. ${t("x", "y")}", bound)
          diagonals <- termwise(weighed(both), diagonal, bound) { _ =>
            val scale = s"$i = 0 \\/ $a"
            val own = terms(p, q, i)
            for {
              inner <- given_(s"$j < SUC $i") { below =>
                for {
                  gap <- subtracted(i, j, below)
                  zero <- implies(s"$i = 0", s"$j = 0 /\\ NUM_SUB $i $j = 0", gap)
                  back <- implies(s"$j = 0 /\\ NUM_SUB $i $j = 0", s"$i = 0", gap)
                  out <- close(s"(($scale) /\\ (${own(j)})) = (${t(j, s"NUM_SUB $i $j")})")(Right(zero), Right(back))
                } yield out
              }.flatMap(gen(_, number("j")))
              same <- lemma("SUM_CONGRUENCE", s"\\j:num. ($scale) /\\ (${own("j")})", s"\\j:num. ${t("j", s"NUM_SUB $i j")}", s"SUC $i").flatMap(mp(_, inner))
              scaled <- lemma("SUM_SCALE", scale, sequence(own), s"SUC $i")
              out <- close(s"(${weighed(both)(i)}) = (${diagonal(i)})")(productOf(p, q, i), Right(same), Right(scaled))
            } yield out
          }
          rows <- termwise(row, x => s"$valueQ /\\ (${wp(x)})", bound) { lt =>
            val gap = s"NUM_SUB ($bound) $i"
            for {
              scaled <- lemma("SUM_SCALE", wp(i), sequence(wq), gap)
              out <- cases(s"$bp <= $i")(
                high => close(s"(${row(i)}) = ($valueQ /\\ (${wp(i)}))")(Right(scaled), of(atP, i).flatMap(mp(_, high))),
                low =>
                  for {
                    rest <- subtracted(bound, i, lt)
                    enough <- numLinText(Seq(rest, low), s"$bq <= $gap")
                    more <- subtracted(gap, bq, enough)
                    split <- numLinText(Seq(more), s"$gap = $bq + NUM_SUB ($gap) $bq").flatMap(underBit(z => sum("l", wq, z), _))
                    off <- given_(s"$bq <= $i")(le => of(atQ, i).flatMap(mp(_, le)).flatMap(o => close(s"~(${wq(i)})")(Right(o)))).flatMap(gen(_, iv))
                    short <- lemma("SUM_EXTEND", sequence(wq), bq, s"NUM_SUB ($gap) $bq").flatMap(mp(_, off))
                    out <- close(s"(${row(i)}) = ($valueQ /\\ (${wp(i)}))")(Right(scaled), Right(split), Right(short))
                  } yield out
              )
            } yield out
          }
          out_ <- lemma("SUM_SCALE", valueQ, sequence(wp), bound)
          out <- close(s"GF2_EVAL ($both) $a = (GF2_EVAL $p $a /\\ GF2_EVAL $q $a)")(
            Right(ofP), Right(ofQ), Right(ofBoth), Right(triangle), Right(diagonals), Right(rows), Right(out_))
        } yield out
      }.flatMap(gen(_, pv, qv, av))
    }

    /* ------------------------------------------------------------ squarefreeness */

    /** `n = 2 h + 1` for an odd `n`, with `h` its half. */
    private def halfOf(n: String, isOdd: Kernel.Thm): R[Kernel.Thm] =
      at(fact("NUM_DIV_MOD"), s"2 * NUM_DIV $n 2 + NUM_MOD $n 2 = $n").flatMap(whole => numLinText(Seq(whole, isOdd), s"SUC $n = 2 * SUC (NUM_DIV $n 2)"))

    /** A square has no odd coefficient: `q_i q_(n - i)` and `q_(n - i) q_i` are two terms of it. */
    def squareOdd: R[Kernel.Thm] =
      given_(odd(n)) { isOdd =>
        val own = terms(q, q, n)
        val half = s"SUC (NUM_DIV $n 2)"
        for {
          length <- halfOf(n, isOdd)
          mirrored <- given_(s"$i < 2 * $half") { lt =>
            val other = s"NUM_SUB (2 * $half) (SUC $i)"
            for {
              far <- subtracted(s"2 * $half", s"SUC $i", lt)
              le <- numLinText(Seq(lt, length), s"$i <= $n")
              near <- subtracted(n, i, le)
              same <- numLinText(Seq(far, near, length), s"$other = NUM_SUB $n $i")
              back <- numLinText(Seq(same, near), s"$other <= $n").flatMap(subtracted(n, other, _))
              here <- numLinText(Seq(back, same, near), s"NUM_SUB $n ($other) = $i").flatMap(underBit(z => coeff(q, z), _))
              there <- underBit(z => coeff(q, z), same)
              out <- close(s"(${own(i)}) = (${own(other)})")(Right(here), Right(there))
            } yield out
          }.flatMap(gen(_, iv))
          none <- lemma("SUM_SYMMETRIC", sequence(own), half).flatMap(mp(_, mirrored))
          upTo <- underBit(z => sum("l", own, z), length)
          out <- close(s"~${coeff(s"GF2_MUL $q $q", n)}")(productOf(q, q), Right(none), Right(upTo))
        } yield out
      }.flatMap(gen(_, qv, nv))

    /** Dropping the odd coefficients of `s r`, where `s` has none, is dropping those of `r`: `t` is what that leaves of `r`. */
    def evenPart: R[Kernel.Thm] = {
      val t = "(t:gf2poly)"
      given_(s"(!n:num. ${odd("n")} ==> ~${coeff(s, "n")}) /\\ (!n:num. ${coeff(t, "n")} = (${coeff(r, "n")} /\\ ~(${odd("n")})))") { held =>
        val (own, kept) = (terms(s, r, n), terms(s, t, n))
        val even = s"~(${odd(n)})"
        for {
          parts <- split(held)
          each <- termwise(x => s"$even /\\ (${own(x)})", kept, s"SUC $n") { lt =>
            val rest = s"NUM_SUB $n $i"
            for {
              gap <- subtracted(n, i, lt)
              parity <- at(fact("NUM_PARITY_XOR"), s"(${odd(s"$rest + $i")}) = ~((${odd(rest)}) = (${odd(i)}))")
              whole <- underBit(z => odd(z), gap)
              out <- close(s"($even /\\ (${own(i)})) = (${kept(i)})")(Right(parity), Right(whole), of(parts(0), i), of(parts(1), rest))
            } yield out
          }
          scaled <- lemma("SUM_SCALE", even, sequence(own), s"SUC $n")
          out <- close(s"${coeff(s"GF2_MUL $s $t", n)} = (${coeff(s"GF2_MUL $s $r", n)} /\\ $even)")(
            productOf(s, t), productOf(s, r), Right(each), Right(scaled)).flatMap(gen(_, nv))
        } yield out
      }.flatMap(gen(_, sv, rv, polynomial("t")))
    }

    private def squarefree(x: String): R[Kernel.Thm] =
      term(x, Polynomials).flatMap(at_ => definition(Squarefree).flatMap(Conv.unfold(_, List(at_)))).flatMap(beta)

    private def twice(x: String): String = s"$x = GF2_MUL (GF2_MUL $q $q) $r"

    def squarefreeOne: R[Kernel.Thm] =
      for {
        written <- squarefree(p)
        inverse = "?s:gf2poly. GF2_MUL q s = GF2_ONE"
        general = s"!q:gf2poly. !r:gf2poly. $p = GF2_MUL (GF2_MUL q q) r ==> $inverse"
        only = s"!q:gf2poly. !r:gf2poly. $p = GF2_MUL (GF2_MUL q q) r ==> q = GF2_ONE"
        forward <- given_(general)(held =>
          given_(twice(p))(factor =>
            of(held, q, r).flatMap(mp(_, factor)).flatMap(choose(_, "s")((_, one) => lemma("GF2_UNIT", q, s).flatMap(mp(_, one)))))
            .flatMap(gen(_, qv, rv)))
        backward <- given_(only)(held =>
          given_(twice(p))(factor =>
            for {
              one <- of(held, q, r).flatMap(mp(_, factor))
              predicate <- predicateOf(s"?s:gf2poly. GF2_MUL $q s = GF2_ONE")
              witness <- term(One, Polynomials)
              product <- lemma("GF2_MUL_ONE", q).flatMap(trans(_, one))
              out <- introduce(predicate, witness, product)
            } yield out).flatMap(gen(_, qv, rv)))
        out <- close(s"GF2_SQUAREFREE $p = ($only)")(Right(written), Right(forward), Right(backward)).flatMap(gen(_, pv))
      } yield out

    /** The coefficients of `x^m + 1`. */
    private def cyclicAt(m: String, n: String): R[Kernel.Thm] =
      close(s"${coeff(cyclic(m), n)} = ${xor(s"$n = $m", s"$n = 0")}")(
        sumOf(s"GF2_POW $Variable ($m)", One, n), lemma("GF2_COEFF_POW_X", m, n), lemma("GF2_COEFF_ONE", n))

    /** `~odd 0`. */
    private def zeroEven: R[Kernel.Thm] =
      for {
        whole <- at(fact("NUM_DIV_MOD"), "2 * NUM_DIV 0 2 + NUM_MOD 0 2 = 0")
        out <- numLinText(Seq(whole), "~(NUM_MOD 0 2 = 1)")
      } yield out

    /** Of `x^m + 1 = q q r` the even part is `1 = q q r'`, so `q r'` is the inverse of `q`. */
    def oddSquarefree: R[Kernel.Thm] =
      given_(odd(m)) { isOdd =>
        val f = cyclic(m)
        val square = s"GF2_MUL $q $q"
        val kept: String => String = x => s"${coeff(r, x)} /\\ ~(${odd(x)})"
        val t = s"GF2_POLY (\\n:num. ${kept("n")})"
        for {
          inverse <- given_(twice(f)) { factor =>
            for {
              ending <- lemma("GF2_COEFF_BOUND", r).flatMap(choose(_, "u")((_, off) =>
                endsAt(kept, "(u:num)")(le => of(off, k).flatMap(mp(_, le)).flatMap(o => close(s"~(${kept(k)})")(Right(o))))))
              ofT <- lemma("GF2_COEFF_POLY", s"\\n:num. ${kept("n")}").flatMap(mp(_, ending))
              noOdd <- lemma("SQUARE_ODD", q)
              dropped <- conj(noOdd, ofT).flatMap(both => lemma("EVEN_PART", square, r, t).flatMap(mp(_, both)))
              one <- fromCoefficients(s"GF2_MUL ($square) ($t)", One)(
                for {
                  atM <- given_(s"$n = $m")(same => underBit(z => odd(z), same).flatMap(e => close(odd(n))(Right(e), Right(isOdd))))
                  atZero <- given_(s"$n = 0")(same => underBit(z => odd(z), same).flatMap(e => close(s"~(${odd(n)})")(Right(e), zeroEven)))
                  out <- close(s"${coeff(s"GF2_MUL ($square) ($t)", n)} = ${coeff(One, n)}")(
                    of(dropped, n), atCoefficient(factor, n), cyclicAt(m, n), Right(atM), Right(atZero), lemma("GF2_COEFF_ONE", n))
                } yield out)
              grouped <- lemma("GF2_MUL_ASSOC", q, q, t).flatMap(Conv.sym).flatMap(trans(_, one))
              predicate <- predicateOf(s"?s:gf2poly. GF2_MUL $q s = GF2_ONE")
              witness <- term(s"GF2_MUL $q ($t)", Polynomials)
              out <- introduce(predicate, witness, grouped)
            } yield out
          }.flatMap(gen(_, qv, rv))
          written <- squarefree(f)
          back <- Conv.sym(written)
          out <- LogicError.lift(Kernel.eqMp(back, inverse))
        } yield out
      }.flatMap(gen(_, mv))

    /** `x^(2 h) + 1 = (x^h + 1)^2`, and `x^h + 1` is not `1`. */
    def evenNotSquarefree: R[Kernel.Thm] =
      given_(s"~(${odd(m)})") { isEven =>
        val h = s"(NUM_DIV $m 2)"
        val (whole, root) = (cyclic(m), cyclic(h))
        val power = s"GF2_POW $Variable $h"
        for {
          below <- two.flatMap(t => at(fact("NUM_MOD_LT"), s"(0:num) < 2 ==> NUM_MOD $m 2 < 2").flatMap(mp(_, t)))
          parts <- at(fact("NUM_DIV_MOD"), s"2 * $h + NUM_MOD $m 2 = $m")
          half <- numLinText(Seq(below, parts, isEven), s"$m = $h + $h")
          doubled <- under(z => s"GF2_POW $Variable $z", Polynomials, half)
          powers <- lemma("GF2_POW_ADD", Variable, h, h)
          split <- trans(doubled, powers).flatMap(underPolynomial(z => s"GF2_ADD $z $One", _))
          ones <- lemma("GF2_MUL_ONE", One).flatMap(Conv.sym).flatMap(underPolynomial(z => s"GF2_ADD (GF2_MUL ($power) ($power)) $z", _))
          square <- lemma("GF2_SQUARE_ADD", power, One).flatMap(Conv.sym)
          times <- lemma("GF2_MUL_ONE", s"GF2_MUL ($root) ($root)").flatMap(Conv.sym)
          factor <- trans(split, ones, square, times)
          held <- assumed(s"GF2_SQUAREFREE ($whole)")
          only <- lemma("GF2_SQUAREFREE_ONE", whole).flatMap(e => LogicError.lift(Kernel.eqMp(e, held._2)))
          one <- of(only, root, One).flatMap(mp(_, factor))
          same <- nm(h).map(Kernel.refl)
          absurd <- close("F")(atCoefficient(one, h), cyclicAt(h, h), lemma("GF2_COEFF_ONE", h), Right(same))
          out <- rules.notIntro(held._1, absurd)
        } yield out
      }.flatMap(gen(_, mv))
  }
}
