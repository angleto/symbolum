package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Terras' theorem as `Complex` publishes it, checked where `ComplexSpec` does not reach.
 *
 * `ComplexSpec` compares every published fact with its text and counts the axioms. What it cannot
 * say is that the theorems are about the Collatz parity vector: each is an implication from
 * equations, and it says nothing if the equations are not the parity vector's, or if nothing
 * satisfies them. So the equations are read off `TERRAS_EXISTS` and evaluated in `Long` over the
 * shortcut map `T`, where they must give `Q_t(n) + 2^t T^t(n)` with `Q_t` the truncated parity
 * vector computed independently; the theorems are checked to assume exactly those and the map's
 * equations as `COLLATZ_SHORTCUT_EXISTS` exhibits them; and the published conclusions are evaluated
 * on that map and on three controls that must come out false: the same recursion over Collatz's
 * unshortened map `3 n + 1`, the parity vector without the orbit above it, and the balance read
 * over `2^j` residues instead of `2^(j + 1)`. The evaluations are over the ranges named, which is
 * a reading and not a theorem.
 */
class TerrasSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val complex = Chain.standard.complex
  private lazy val logic = complex.logic
  private lazy val rules = logic.rules
  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val Maps = Type.fun(Numbers, Numbers)
  private val Iterates = Type.fun(Numbers, Type.fun(Numbers, Numbers))

  private val step = Term.variable("step", Maps)
  private val iterate = Term.variable("iterate", Iterates)
  private val parity = Term.variable("parity", Iterates)

  private def fact(name: String): Kernel.Thm = force(complex.fact(name))

  /** The body of `?v. P v` at `witness`. */
  private def opened(existential: Term, witness: Term): Term = force(for {
    predicate <- logic.destExistsPredicate(existential).toRight(NotOfForm("an existential", existential))
    applied <- LogicError.lift(Term.app(predicate, witness))
    root <- Conv.betaRoot(applied)
    body <- Term.destEq(root.conclusion).map(_._2).toRight(NotOfForm("an equation", root.conclusion))
  } yield body)

  private val Published = Vector("TERRAS_EXISTS", "TERRAS_TRIANGULAR", "TERRAS_BITS", "TERRAS_BALANCED", "TERRAS_PARITIES", "COLLATZ_ITERATE_FIRST")

  /**
   * Choice, eta and infinity, measured on 2026-12-15, with two exceptions that spend less, and
   * fewer axioms is a stronger theorem. `TERRAS_EXISTS` spends choice and infinity only: the
   * recursion theorem and an existential introduction reach no extensional step.
   * `COLLATZ_ITERATE_FIRST` spends none: it is an induction on `t` that only rewrites with the
   * iterate's two equations, which it assumes, and `NUM_INDUCTION` comes from the type definition
   * of `num` without an axiom. The chain's own list is the third comparison: Terras adds nothing.
   */
  "Terras' theorem" should "rest on choice, eta and infinity, and add no axiom" in {
    val chain = Chain.standard
    val (choice, eta, infinity) = (
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    val expected = Published.map {
      case "TERRAS_EXISTS" => "TERRAS_EXISTS" -> Set(choice, infinity)
      case "COLLATZ_ITERATE_FIRST" => "COLLATZ_ITERATE_FIRST" -> Set.empty[Term]
      case name => name -> Set(choice, eta, infinity)
    }.toMap
    val measured = Published.map { name =>
      val theorem = fact(name)
      withClue(s"$name: ")(theorem.hypotheses shouldBe empty)
      info(s"$name: ${Derivation.size(theorem)} inferences")
      name -> Derivation.axiomsOf(theorem)
    }.toMap
    measured shouldBe expected
    complex.theory.axioms.toSet shouldBe Set(choice, eta, infinity)
  }

  /** The parity vector's two equations, as `TERRAS_EXISTS` exhibits them at `step` and `parity`. */
  private lazy val exhibited: Term = opened(force(rules.specAll(fact("TERRAS_EXISTS"), List(step))).conclusion, parity)

  /** The shortcut map and its iterate, as `COLLATZ_SHORTCUT_EXISTS` exhibits them. */
  private lazy val shortcut: Term = opened(opened(fact("COLLATZ_SHORTCUT_EXISTS").conclusion, step), iterate)

  private def antecedent(name: String, args: Term*): Term =
    logic.destImp(force(rules.specAll(fact(name), args.toList)).conclusion).map(_._1).getOrElse(fail(s"$name is not an implication"))

  "The theorems over the parity vector" should "assume exactly the equations of a map and a vector that exist" in {
    // The statements write the hypotheses as one conjunction nested to the right, so the shortcut's
    // equations and the vector's two are its conjuncts in that order.
    def conjuncts(t: Term): List[Term] = logic.destConj(t).map { case (a, b) => a :: conjuncts(b) }.getOrElse(List(t))
    def nested(parts: List[Term], last: Term): Term = parts.foldRight(last)((a, b) => force(logic.mkConj(a, b)))
    val equations = conjuncts(shortcut)
    equations.size shouldBe 4
    antecedent("TERRAS_TRIANGULAR", step, parity) shouldBe nested(equations.take(2), exhibited)
    antecedent("TERRAS_BITS", step, iterate, parity) shouldBe nested(equations, exhibited)
    antecedent("TERRAS_BALANCED", step, iterate) shouldBe shortcut
    antecedent("TERRAS_PARITIES", step, iterate) shouldBe shortcut
    antecedent("COLLATZ_ITERATE_FIRST", step, iterate) shouldBe shortcut
  }

  /** An arithmetic term's value, with `step`, `parity` and `iterate` read as the functions given. */
  private final case class Model(step: Long => Long, parity: (Long, Long) => Long, iterate: (Long, Long) => Long)

  private def value(t: Term, env: Map[FVar, Long], model: Model): Long = t match {
    case v: FVar => env.getOrElse(v, fail(s"unbound $v"))
    case Const(Natural.NumberZero, _) => 0L
    case Const(Peano.NumeralOne, _) => 1L
    case App(Const("SUC", _), x) => value(x, env, model) + 1
    case App(Const(Peano.NumeralBit0, _), x) => 2 * value(x, env, model)
    case App(Const(Peano.NumeralBit1, _), x) => 2 * value(x, env, model) + 1
    case App(App(Const(Peano.Addition, _), x), y) => value(x, env, model) + value(y, env, model)
    case App(App(Const(Peano.Multiplication, _), x), y) => value(x, env, model) * value(y, env, model)
    case App(App(Const(Peano.Exponentiation, _), x), y) =>
      if (value(x, env, model) == 2) 1L << value(y, env, model) else fail("only powers of 2")
    case App(App(Const(Modular.ModName, _), x), y) => value(x, env, model) % value(y, env, model)
    case App(App(Const(Modular.DivName, _), x), y) => value(x, env, model) / value(y, env, model)
    case App(f, x) if f == step => model.step(value(x, env, model))
    case App(App(f, x), y) if f == parity => model.parity(value(x, env, model), value(y, env, model))
    case App(App(f, x), y) if f == iterate => model.iterate(value(x, env, model), value(y, env, model))
    case other => fail(s"not arithmetic the test reads: $other")
  }

  private def holds(t: Term, env: Map[FVar, Long], model: Model): Boolean =
    logic.destConj(t).map { case (a, b) => holds(a, env, model) && holds(b, env, model) }
      .orElse(logic.destImp(t).map { case (a, b) => !holds(a, env, model) || holds(b, env, model) })
      .orElse(logic.destNot(t).map(a => !holds(a, env, model)))
      .orElse(Term.destEq(t).map { case (a, b) =>
        if (Term.typeOf(a) == Type.Bool) holds(a, env, model) == holds(b, env, model) else value(a, env, model) == value(b, env, model)
      })
      .orElse(t match {
        case App(App(Const(Peano.StrictOrder, _), a), b) => Some(value(a, env, model) < value(b, env, model))
        case _ => None
      })
      .getOrElse(fail(s"not a proposition the test reads: $t"))

  private val shortcutMap: Long => Long = n => if (n % 2 == 0) n / 2 else (3 * n + 1) / 2
  private val unshortened: Long => Long = n => if (n % 2 == 0) n / 2 else 3 * n + 1

  private def orbit(map: Long => Long)(n: Long, t: Long): Long = (0L until t).foldLeft(n)((x, _) => map(x))

  /** The map the published recursion defines over `map`, read off the right side of its second equation. */
  private def recursion(map: Long => Long, base: Long => Long = identity): (Long, Long) => Long = {
    val (zeroClause, sucClause) = logic.destConj(exhibited).getOrElse(fail("not two equations"))
    val (Vector(k, n), sucBody) = force(Logic.stripForall(sucClause)): @unchecked
    val (Vector(x), zeroBody) = force(Logic.stripForall(zeroClause)): @unchecked
    withClue("parity 0 n = n: ")(Term.destEq(zeroBody).map(_._2) shouldBe Some(x))
    val rhs = Term.destEq(sucBody).map(_._2).getOrElse(fail("not an equation"))
    lazy val self: (Long, Long) => Long = (t, x) =>
      if (t == 0) base(x) else value(rhs, Map(k -> (t - 1), n -> x), Model(map, self, orbit(map)))
    self
  }

  "The parity vector's equations" should "give the truncated parity vector with the orbit's position above it" in {
    val read = recursion(shortcutMap)
    for (t <- 0L to 10L; n <- 0L until 600L) {
      val expected = (0L until t).map(j => (orbit(shortcutMap)(n, j) % 2) << j).sum + (orbit(shortcutMap)(n, t) << t)
      withClue(s"parity $t $n: ")(read(t, n) shouldBe expected)
    }
  }

  /** The conclusion of `TERRAS_TRIANGULAR` at `t`, its two clauses checked for `k <= 4`, `m, n < 2^(k + 2)`. */
  private def triangularAt(model: Model, t: Long): (Boolean, Boolean) = {
    val claim = logic.destImp(force(rules.specAll(fact("TERRAS_TRIANGULAR"), List(step, parity))).conclusion).map(_._2).getOrElse(fail("not an implication"))
    val (Vector(tVar), clauses) = force(Logic.stripForall(claim)): @unchecked
    val (first, second) = logic.destConj(clauses).getOrElse(fail("not two clauses"))
    def clause(c: Term): Boolean = {
      val (Vector(k, m, n), body) = force(Logic.stripForall(c)): @unchecked
      (0 to 4).forall { kk =>
        val below = 1L << (kk + 2)
        (0L until below).forall(mm => (0L until below).forall(nn => holds(body, Map(tVar -> t, k -> kk.toLong, m -> mm, n -> nn), model)))
      }
    }
    (clause(first), clause(second))
  }

  "TERRAS_TRIANGULAR" should "hold of the shortcut map's parity vector, and fail of the two controls" in {
    val good = Model(shortcutMap, recursion(shortcutMap), orbit(shortcutMap))
    (0L to 4L).foreach(t => withClue(s"t = $t: ")(triangularAt(good, t) shouldBe ((true, true))))
    val unshortenedModel = Model(unshortened, recursion(unshortened), orbit(unshortened))
    val withoutOrbit = Model(shortcutMap, recursion(shortcutMap, _ => 0L), orbit(shortcutMap))
    (1L to 3L).foreach { t =>
      withClue(s"3n + 1 at t = $t: ")(triangularAt(unshortenedModel, t)._2 shouldBe false)
      withClue(s"the parity vector alone at t = $t: ")(triangularAt(withoutOrbit, t)._2 shouldBe false)
    }
  }

  "TERRAS_BITS" should "read bit j of the vector as the parity of the j-th step" in {
    val claim = logic.destImp(force(rules.specAll(fact("TERRAS_BITS"), List(step, iterate, parity))).conclusion).map(_._2).getOrElse(fail("not an implication"))
    val (Vector(j, t, n), body) = force(Logic.stripForall(claim)): @unchecked
    def all(model: Model) = (0L to 8L).forall(tt => (0L to 9L).forall(jj => (0L until 300L).forall(nn => holds(body, Map(j -> jj, t -> tt, n -> nn), model))))
    all(Model(shortcutMap, recursion(shortcutMap), orbit(shortcutMap))) shouldBe true
    all(Model(shortcutMap, recursion(shortcutMap), orbit(unshortened))) shouldBe false
  }

  /**
   * `TERRAS_BALANCED`'s summand read off the statement and summed over its own bound, with the
   * real `+1` and `-1` read by their sign: zero for every `j` up to 14. Over `2^j` residues instead
   * the same sum is not zero for any `j` from 1 to 9, measured on 2026-12-15, so the bound is what
   * the statement needs.
   */
  "TERRAS_BALANCED" should "sum to zero over 2^(j + 1) residues and not over 2^j" in {
    val claim = logic.destImp(force(rules.specAll(fact("TERRAS_BALANCED"), List(step, iterate))).conclusion).map(_._2).getOrElse(fail("not an implication"))
    val n = Term.variable("n", Numbers)
    val (Vector(j), equation) = force(Logic.stripForall(claim, Set(n))): @unchecked
    val (sum, _) = Term.destEq(equation).getOrElse(fail("not an equation"))
    val (summand, bound) = sum match {
      case App(App(Const(Series.SumName, _), f), b) => (f, b)
      case other => fail(s"not a sum: $other")
    }
    val (nv, conditional) = summand match {
      case _: Abs =>
        (n, force(Conv.betaRoot(force(LogicError.lift(Term.app(summand, n))))).conclusion)
      case other => fail(s"not a summand: $other")
    }
    val body = Term.destEq(conditional).map(_._2).getOrElse(fail("not an equation"))
    val (test, minusOne, plusOne) = body match {
      case App(App(App(Const(Classical.Conditional, _), b), x), y) => (b, x, y)
      case other => fail(s"not a conditional: $other")
    }
    withClue("the odd case counts -1 and the even +1: ")((minusOne, plusOne) shouldBe ((force(complex.term("0 - 1", TyApp(Real.TypeName, Nil))), force(complex.term("1", TyApp(Real.TypeName, Nil))))))
    val model = Model(shortcutMap, (_, _) => fail("no parity vector here"), orbit(shortcutMap))
    def signed(jj: Long, residues: Long): Long = (0L until residues).map(nn => if (holds(test, Map(j -> jj, nv -> nn), model)) -1L else 1L).sum
    (0L to 14L).foreach(jj => withClue(s"j = $jj: ")(signed(jj, value(bound, Map(j -> jj), model)) shouldBe 0L))
    (1L to 9L).foreach(jj => withClue(s"j = $jj over 2^j: ")(signed(jj, 1L << jj) should not be 0L))
  }

  /**
   * `TERRAS_PARITIES`'s two sides read apart and compared at every `t <= 6` and `m, n < 80`. The
   * controls are the same statement on Collatz's unshortened map, where an odd step is always
   * followed by an even one and the parities say less than the residue, and the residue taken one bit
   * wider than the parities compared.
   */
  "TERRAS_PARITIES" should "say that the first t parities and the residue modulo 2^t are the same information" in {
    val claim = logic.destImp(force(rules.specAll(fact("TERRAS_PARITIES"), List(step, iterate))).conclusion).map(_._2).getOrElse(fail("not an implication"))
    val (Vector(t, m, n), equivalence) = force(Logic.stripForall(claim)): @unchecked
    val (agreement, everyParity) = Term.destEq(equivalence).getOrElse(fail("not an equation"))
    val (Vector(j), parityAt) = force(Logic.stripForall(everyParity)): @unchecked
    def all(map: Long => Long, wider: Long): Boolean = {
      val model = Model(map, (_, _) => fail("no parity vector here"), orbit(map))
      (0L to 6L).forall(tt => (0L until 80L).forall(mm => (0L until 80L).forall { nn =>
        val at = Map(m -> mm, n -> nn)
        // `j` past `t` asks for nothing, so 0 to 7 is every index the quantifier constrains.
        holds(agreement, at + (t -> (tt + wider)), model) == (0L to 7L).forall(jj => holds(parityAt, at + (t -> tt) + (j -> jj), model))
      }))
    }
    all(shortcutMap, 0) shouldBe true
    withClue("3n + 1: ")(all(unshortened, 0) shouldBe false)
    withClue("one bit wider: ")(all(shortcutMap, 1) shouldBe false)
  }
}
