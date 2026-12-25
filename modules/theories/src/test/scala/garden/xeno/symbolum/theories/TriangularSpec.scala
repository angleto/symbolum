package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Triangular maps as `Complex` publishes them, checked where `ComplexSpec` does not reach.
 *
 * `ComplexSpec` compares every published fact with its text and counts the axioms. What it cannot
 * say is that the hypothesis the theorems assume is a property some maps have and others lack: a
 * hypothesis that held of nothing would make every theorem here vacuous, and one that held of
 * everything would make the instances say nothing. So the hypothesis is read off the published
 * `TRIANGULAR_INJECTIVE` and evaluated, as the term it is, on maps computed in `Long`: it has to
 * hold of `3 n + 1`, `n + 1`, Rule 30's map and `n XOR 2 n`, the last of which the kernel proves
 * triangular as `PASCAL_MAP_TRIANGULAR`, and fail of `n * n`, `n / 2` and `2 n`. The evaluation is
 * over the ranges named, which is a reading and not a theorem.
 */
class TriangularSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val complex = Chain.standard.complex
  private lazy val logic = complex.logic

  private def fact(name: String): Kernel.Thm = force(complex.fact(name))

  /** The value of a closed arithmetic term under `env`, with `map` the value of the one function variable. */
  private def value(t: Term, env: Map[FVar, Long], map: Long => Long): Long = t match {
    case v: FVar => env.getOrElse(v, fail(s"unbound $v"))
    case Const(Natural.NumberZero, _) => 0L
    case Const(Peano.NumeralOne, _) => 1L
    case App(Const("SUC", _), x) => value(x, env, map) + 1
    case App(Const(Peano.NumeralBit0, _), x) => 2 * value(x, env, map)
    case App(Const(Peano.NumeralBit1, _), x) => 2 * value(x, env, map) + 1
    case App(App(Const(Peano.Addition, _), x), y) => value(x, env, map) + value(y, env, map)
    case App(App(Const(Peano.Multiplication, _), x), y) => value(x, env, map) * value(y, env, map)
    case App(App(Const(Peano.Exponentiation, _), x), y) => math.pow(value(x, env, map).toDouble, value(y, env, map).toDouble).toLong
    case App(App(Const(Modular.ModName, _), x), y) => value(x, env, map) % value(y, env, map)
    case App(_: FVar, x) => map(value(x, env, map))
    case other => fail(s"not arithmetic the test reads: $other")
  }

  /** The truth of a proposition without quantifiers under `env`. */
  private def holds(t: Term, env: Map[FVar, Long], map: Long => Long): Boolean =
    logic.destConj(t).map { case (a, b) => holds(a, env, map) && holds(b, env, map) }
      .orElse(logic.destImp(t).map { case (a, b) => !holds(a, env, map) || holds(b, env, map) })
      .orElse(logic.destNot(t).map(a => !holds(a, env, map)))
      .orElse(Term.destEq(t).map { case (a, b) => value(a, env, map) == value(b, env, map) })
      .getOrElse(fail(s"not a proposition the test reads: $t"))

  /** A clause `!k m n. body`, checked for `k` up to `bound` and `m`, `n` below `2^(k + 2)`. */
  private def clauseHolds(clause: Term, map: Long => Long, env: Map[FVar, Long], bound: Int): Boolean = {
    val (vars, body) = force(Logic.stripForall(clause))
    vars.size shouldBe 3
    val Vector(k, m, n) = vars: @unchecked
    (0 to bound).forall { kk =>
      val below = 1L << (kk + 2)
      (0L until below).forall(mm => (0L until below).forall(nn => holds(body, env ++ Map(k -> kk.toLong, m -> mm, n -> nn), map)))
    }
  }

  /** The hypothesis `TRIANGULAR_INJECTIVE` assumes, as its two clauses. */
  private lazy val hypothesis: (FVar, Term, Term) = {
    val (vars, body) = force(Logic.stripForall(fact("TRIANGULAR_INJECTIVE").conclusion))
    val assumed = logic.destImp(body).map(_._1).getOrElse(fail("not an implication"))
    val (first, second) = logic.destConj(assumed).getOrElse(fail("not two clauses"))
    (vars.head, first, second)
  }

  private def triangular(map: Long => Long): (Boolean, Boolean) = {
    val (_, first, second) = hypothesis
    (clauseHolds(first, map, Map.empty, 4), clauseHolds(second, map, Map.empty, 4))
  }

  private val ruleThirty: Long => Long = n => n ^ ((2 * n) | (4 * n))

  "The hypothesis the theorems assume" should "hold of 3n + 1, n + 1, Rule 30's map and n XOR 2n" in {
    Seq[(String, Long => Long)]("3n + 1" -> (n => 3 * n + 1), "n + 1" -> (n => n + 1), "Rule 30" -> ruleThirty, "n XOR 2n" -> (n => n ^ (2 * n)))
      .foreach { case (name, map) => withClue(s"$name: ")(triangular(map) shouldBe ((true, true))) }
  }

  /**
   * The controls, one failing each clause and one failing the second only: halving reads bit `k + 1`
   * into bit `k`, which is where Collatz's own map leaves the class; doubling keeps agreement but
   * moves the flipped bit up; squaring keeps agreement and never flips bit 1.
   */
  it should "fail of n / 2, of 2n and of n * n, each at the clause it breaks" in {
    triangular(n => n / 2)._1 shouldBe false
    triangular(n => 2 * n) shouldBe ((true, false))
    triangular(n => n * n) shouldBe ((true, false))
  }

  /** `TRIANGULAR_AFFINE` at `a = 3, b = 1` is the hypothesis at `3 n + 1`, and at `a = 2` its premise fails and so does the map. */
  "TRIANGULAR_AFFINE" should "be about a n + b, and need a odd" in {
    val (vars, body) = force(Logic.stripForall(fact("TRIANGULAR_AFFINE").conclusion))
    val Vector(a, b) = vars: @unchecked
    val (odd, claim) = logic.destImp(body).getOrElse(fail("not an implication"))
    val (first, second) = logic.destConj(claim).getOrElse(fail("not two clauses"))
    val none: Long => Long = _ => fail("no function variable here")
    holds(odd, Map(a -> 3L, b -> 1L), none) shouldBe true
    clauseHolds(first, none, Map(a -> 3L, b -> 1L), 5) shouldBe true
    clauseHolds(second, none, Map(a -> 3L, b -> 1L), 5) shouldBe true
    holds(odd, Map(a -> 2L, b -> 1L), none) shouldBe false
    clauseHolds(second, none, Map(a -> 2L, b -> 1L), 5) shouldBe false
  }

  /**
   * `TRIANGULAR_PERIOD` read over the maps the hypothesis was evaluated on: the period of the orbit
   * of 1 modulo `2^k` is, from one `k` to the next, the same or twice. Over these ranges `3 n + 1`
   * doubles from `k = 2` on and the two others stall for long stretches, so both cases occur.
   */
  "The period of an orbit" should "stay or double from one power of two to the next" in {
    def period(map: Long => Long, k: Int): Int = {
      val m = 1L << k
      Iterator.iterate(map(1) % m)(x => map(x) % m).indexWhere(_ == 1 % m) + 1
    }
    Seq[(String, Long => Long)]("3n + 1" -> (n => 3 * n + 1), "Rule 30" -> ruleThirty, "n XOR 2n" -> (n => n ^ (2 * n))).foreach { case (name, map) =>
      val periods = (1 to 16).map(period(map, _))
      withClue(s"$name, $periods: ") {
        periods.zip(periods.tail).foreach { case (p, q) => Set(p, 2 * p) should contain(q) }
      }
    }
  }

  /* ------------------------------------------------------------ least periods */

  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val fv = Term.variable("f", Type.fun(Numbers, Numbers))
  private val itv = Term.variable("iterate", Type.fun(Numbers, Type.fun(Numbers, Numbers)))
  private val (kv, nv, ev, jv) = (Term.variable("k", Numbers), Term.variable("n", Numbers), Term.variable("e", Numbers), Term.variable("j", Numbers))

  /** The body of `?v. P v` at `witness`. */
  private def opened(existential: Term, witness: Term): Term = force(for {
    predicate <- logic.destExistsPredicate(existential).toRight(NotOfForm("an existential", existential))
    applied <- LogicError.lift(Term.app(predicate, witness))
    root <- Conv.betaRoot(applied)
    body <- Term.destEq(root.conclusion).map(_._2).toRight(NotOfForm("an equation", root.conclusion))
  } yield body)

  /** What a published fact claims after its hypothesis, at the function variables and the numbers named. */
  private def claim(name: String, functions: List[Term], numbers: List[Term]): Term = {
    val afterHypothesis = logic.destImp(force(logic.rules.specAll(fact(name), functions)).conclusion).map(_._2).getOrElse(fail("no hypothesis"))
    if (numbers.isEmpty) afterHypothesis
    else force(logic.rules.specAll(force(LogicError.lift(Kernel.assume(afterHypothesis))), numbers)).conclusion
  }

  /** The orbits of `map`, computed once each and in `Long`, whose wrap-around is arithmetic modulo `2^64`. */
  private final class Orbits(map: Long => Long) {
    private val cache = scala.collection.mutable.Map.empty[Long, scala.collection.mutable.ArrayBuffer[Long]]
    def apply(n: Long, t: Long): Long = {
      val orbit = cache.getOrElseUpdate(n, scala.collection.mutable.ArrayBuffer(n))
      while (orbit.length <= t) orbit += map(orbit.last)
      orbit(t.toInt)
    }
  }

  /**
   * A statement about an orbit read by an evaluator: the numerals, `SUC`, `+`, `NUM_POW`, `NUM_DIV`
   * and `NUM_MOD`, the map at `f` and the orbit at `iterate`, comparisons and the connectives. A
   * quantifier whose range is `... /\ x < e` runs over `0 .. e`; any other runs over
   * `0 .. horizon`, which reads a finite piece of the statement. Quotients and remainders are
   * unsigned, so a value the 64-bit word wrapped round is read correctly modulo any power of two
   * below `2^64`, which is the only divisor these statements take. Anything else is refused.
   */
  private final case class Reading(map: Long => Long, orbits: Orbits, numbers: Map[FVar, Long], horizon: Long, depth: Int = 0) {

    def value(t: Term): Long = t match {
      case v: FVar if numbers.contains(v) => numbers(v)
      case Const(Natural.NumberZero, _) => 0L
      case Const(Peano.NumeralOne, _) => 1L
      case App(Const(Peano.NumeralBit0, _), x) => 2 * value(x)
      case App(Const(Peano.NumeralBit1, _), x) => 2 * value(x) + 1
      case App(Const(Natural.NumberSuccessor, _), x) => value(x) + 1
      case App(App(Const(Peano.Addition, _), x), y) => value(x) + value(y)
      case App(App(Const(Peano.Exponentiation, _), x), y) => (1L to value(y)).foldLeft(1L)((acc, _) => acc * value(x))
      case App(App(Const(Modular.DivName, _), x), y) => java.lang.Long.divideUnsigned(value(x), value(y))
      case App(App(Const(Modular.ModName, _), x), y) => java.lang.Long.remainderUnsigned(value(x), value(y))
      case App(App(it, n), s) if it == itv => orbits(value(n), value(s))
      case App(function, x) if function == fv => map(value(x))
      case other => fail(s"not a number the reading knows: $other")
    }

    def holds(t: Term): Boolean =
      logic.destConj(t).map { case (a, b) => holds(a) && holds(b) }
        .orElse(logic.destImp(t).map { case (a, b) => !holds(a) || holds(b) })
        .orElse(logic.destNot(t).map(a => !holds(a)))
        .orElse(logic.destForallPredicate(t).map(forall))
        .getOrElse(t match {
          case App(App(Const(Peano.NonStrictOrder, _), x), y) => value(x) <= value(y)
          case App(App(Const(Peano.StrictOrder, _), x), y) => value(x) < value(y)
          case _ if Term.destEq(t).isDefined =>
            val (x, y) = Term.destEq(t).get
            if (Term.typeOf(x) == Type.Bool) holds(x) == holds(y) else value(x) == value(y)
          case other => fail(s"not a proposition the reading knows: $other")
        })

    private def upper(range: Term, x: FVar): Option[Long] = range match {
      case App(App(Const(Peano.StrictOrder, _), l), e) if l == x && !Term.freeVariables(e).contains(x) => Some(value(e) - 1)
      case _ => logic.destConj(range).flatMap { case (_, last) => upper(last, x) }
    }

    private def forall(predicate: Term): Boolean = {
      val x = Term.variable(s"x$depth", Numbers)
      val body = force(LogicError.lift(Term.app(predicate, x)).flatMap(a => Term.betaReduce(a).toRight(NotOfForm("a redex", a))))
      val inner = (v: Long) => copy(numbers = numbers + (x -> v), depth = depth + 1)
      logic.destImp(body).flatMap { case (range, rest) => upper(range, x).map((range, rest, _)) } match {
        case Some((range, rest, top)) => (0L to top).forall(v => !inner(v).holds(range) || inner(v).holds(rest))
        case None => (0L to horizon).forall(v => inner(v).holds(body))
      }
    }
  }

  /** The least `q > 0` with `seq (t + q) = seq t` for every `t` up to `horizon`, by search, written without the statements. */
  private def leastPeriodOf(seq: Long => Long, horizon: Int): Option[Int] =
    (1 to horizon).find(q => (0 until horizon).forall(t => seq(t.toLong + q) == seq(t.toLong)))

  private def exponentOf(p: Int): Option[Int] = (0 to 30).find(e => (1 << e) == p)

  private val triangularMaps: Seq[(String, Long => Long)] =
    Seq("3n + 1" -> (n => 3 * n + 1), "n + 1" -> (n => n + 1), "Rule 30" -> ruleThirty, "n XOR 2n" -> (n => n ^ (2 * n)))

  private val Periods = Vector("TRIANGULAR_RETURN_DIFFERENCE", "TRIANGULAR_LEAST_RETURN", "TRIANGULAR_LEAST_PERIOD")

  /**
   * Choice, eta and infinity, measured on 2026-12-15 for each of the three, as for every fact
   * `Complex` publishes: the comparisons go through `Linarith` over the reals, and nothing is asserted.
   */
  "The least period of an orbit" should "rest on choice, eta and infinity, and add no axiom" in {
    val chain = Chain.standard
    val expected = Set(
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    Periods.foreach(name => withClue(s"$name: ")(Derivation.axiomsOf(fact(name)) shouldBe expected))
    complex.theory.axioms.toSet shouldBe expected
  }

  it should "assume of f exactly what TRIANGULAR_PERIOD assumes" in {
    def hypothesisOf(name: String): Option[Term] = logic.destImp(force(logic.rules.specAll(fact(name), List(fv, itv))).conclusion).map(_._1)
    Periods.foreach(name => withClue(s"$name: ")(hypothesisOf(name) shouldBe hypothesisOf("TRIANGULAR_PERIOD")))
  }

  /**
   * `TRIANGULAR_LEAST_PERIOD` read against the informal claim, computed without it: the least
   * period of `t -> f^t(n) mod 2^k`, found by search, is a power of two `2^d` with `d <= k`, and
   * the published body holds at `e = d`. Two controls must come out false wherever they apply, or
   * the reading is not reading the clause they break: `e = d + 1`, a period that is not the least,
   * fails the minimality clause (counted where `d + 1 <= k`, so that the bound on `e` is not what fails), and `e = d - 1` fails periodicity. A third map, `n -> (n + 1) mod 3`,
   * which is not triangular, has least period 3 modulo 4 from 0, and the body is false there at
   * every `e`.
   *
   * Four maps, `k` from 0 to 7 and `n` from 0 to 15, with the unbounded `!t` read up to
   * `2^(k + 1) + 2`, above every period the search can find: 512 cases, measured on 2026-12-15 in
   * well under a second. The kernel's proof is what settles the claim; this checks that the
   * statement is the claim.
   */
  "TRIANGULAR_LEAST_PERIOD" should "say that the least period of the orbit modulo 2^k is 2^e with e <= k" in {
    val body = opened(claim("TRIANGULAR_LEAST_PERIOD", List(fv, itv), List(kv, nv)), ev)
    var cases = 0; var stricter = 0; var shorter = 0
    triangularMaps.foreach { case (name, map) =>
      val orbits = new Orbits(map)
      for (k <- 0 to 7; n <- 0L to 15L) {
        val horizon = (1 << (k + 1)) + 2
        val modulus = 1L << k
        val period = leastPeriodOf(t => java.lang.Long.remainderUnsigned(orbits(n, t), modulus), horizon).getOrElse(fail(s"$name: no period"))
        val d = exponentOf(period).getOrElse(fail(s"$name, k = $k, n = $n: least period $period is not a power of two"))
        withClue(s"$name, k = $k, n = $n, period $period: ") {
          d should be <= k
          def at(e: Int) = Reading(map, orbits, Map(kv -> k.toLong, nv -> n, ev -> e.toLong), horizon).holds(body)
          at(d) shouldBe true
          at(d + 1) shouldBe false
          if (d + 1 <= k) stricter += 1
          if (d > 0) { at(d - 1) shouldBe false; shorter += 1 }
          cases += 1
        }
      }
    }
    info(s"$cases cases, $stricter controls at d + 1 false by minimality alone, $shorter at d - 1 false")
    stricter should be > 0
    shorter should be > 0
    val three: Long => Long = n => (n + 1) % 3
    val orbits = new Orbits(three)
    leastPeriodOf(t => orbits(0, t) % 4, 10) shouldBe Some(3)
    (0 to 2).foreach(e => Reading(three, orbits, Map(kv -> 2L, nv -> 0L, ev -> e.toLong), 10).holds(body) shouldBe false)
  }

  /**
   * `TRIANGULAR_LEAST_RETURN` at the same maps and ranges: the body holds at the `e` of the least
   * period, which is the first return, and fails at `e + 1`; and `TRIANGULAR_RETURN_DIFFERENCE`,
   * whose four quantifiers have no bound and are read up to 15 each, holds, and fails of halving, which keeps no agreement:
   * from 4 modulo 2 the orbit 4, 2, 1, 0 is back after one step and after three, and not after two.
   */
  "TRIANGULAR_LEAST_RETURN" should "say that the first return is the least period, and RETURN_DIFFERENCE need the map triangular" in {
    val first = opened(claim("TRIANGULAR_LEAST_RETURN", List(fv, itv), List(kv, nv)), ev)
    triangularMaps.foreach { case (name, map) =>
      val orbits = new Orbits(map)
      for (k <- 0 to 7; n <- 0L to 15L) {
        val period = leastPeriodOf(t => java.lang.Long.remainderUnsigned(orbits(n, t), 1L << k), (1 << (k + 1)) + 2).get
        val d = exponentOf(period).get
        withClue(s"$name, k = $k, n = $n: ") {
          Reading(map, orbits, Map(kv -> k.toLong, nv -> n, ev -> d.toLong), 0).holds(first) shouldBe true
          Reading(map, orbits, Map(kv -> k.toLong, nv -> n, ev -> (d + 1).toLong), 0).holds(first) shouldBe false
        }
      }
    }
    val difference = claim("TRIANGULAR_RETURN_DIFFERENCE", List(fv, itv), Nil)
    triangularMaps.foreach { case (name, map) =>
      withClue(s"$name: ")(Reading(map, new Orbits(map), Map.empty, 15).holds(difference) shouldBe true)
    }
    val halving: Long => Long = n => n / 2
    Reading(halving, new Orbits(halving), Map.empty, 15).holds(difference) shouldBe false
  }

  /* ------------------------------------------------------------ Rule 30's bits */

  /**
   * `RULE_THIRTY_MAP_BIT_PERIOD` read against the informal claim on Rule 30's map: for `j` from 0
   * to 7 and every start below 32, 1 among them, the least period of bit `j` of `F^t(n)`, found by
   * search, is a power of two `2^d` with `d <= j + 1`, and the body holds at `e = d`. The control is
   * `e = d - 1`, which must come out false wherever `d > 0`, or the reading is not reading the bit.
   * That the least period is itself a power of two is the stronger claim, which this statement does
   * not make and `RULE_THIRTY_MAP_BIT_LEAST_PERIOD` does.
   */
  "RULE_THIRTY_MAP_BIT_PERIOD" should "say that bit j of the orbit of n has a power of two at most 2^(j + 1) for period" in {
    val g = Term.variable("g", Type.fun(Type.Bool, Type.fun(Type.Bool, Type.fun(Numbers, Numbers))))
    val body = opened(claim("RULE_THIRTY_MAP_BIT_PERIOD", List(g, itv), List(jv, nv)), ev)
    val orbits = new Orbits(ruleThirty)
    var cases = 0; var controls = 0
    for (j <- 0 to 7; n <- 0L to 31L) {
      val horizon = (1 << (j + 2)) + 2
      val period = leastPeriodOf(t => (orbits(n, t) >>> j) & 1L, horizon).getOrElse(fail(s"j = $j, n = $n: no period"))
      val d = exponentOf(period).getOrElse(fail(s"j = $j, n = $n: least period $period is not a power of two"))
      withClue(s"j = $j, n = $n, period $period: ") {
        d should be <= j + 1
        def at(e: Int) = Reading(ruleThirty, orbits, Map(jv -> j.toLong, nv -> n, ev -> e.toLong), horizon).holds(body)
        at(d) shouldBe true
        if (d > 0) { at(d - 1) shouldBe false; controls += 1 }
        cases += 1
      }
    }
    info(s"$cases cases, $controls controls false")
    controls should be > 0
  }

  /**
   * `RULE_THIRTY_MAP_BIT_LEAST_PERIOD` over the same bits and starts, against the least period a
   * search finds: the body holds at the exponent of that period and at no other up to `j + 2`. So
   * two controls are read, a shorter power, which is no period, and a longer one, which is a period
   * and not the least, counted where `d + 1 <= j + 1` so that the bound is not what fails. The
   * second is what `RULE_THIRTY_MAP_BIT_PERIOD` accepts and this refuses. A bit that never changes
   * is among the cases, at `d = 0`: every bit of the orbit of 0, and bit 0 of every orbit.
   */
  "RULE_THIRTY_MAP_BIT_LEAST_PERIOD" should "say that the least period of bit j of the orbit of n is 2^e with e <= j + 1" in {
    val g = Term.variable("g", Type.fun(Type.Bool, Type.fun(Type.Bool, Type.fun(Numbers, Numbers))))
    val least = opened(claim("RULE_THIRTY_MAP_BIT_LEAST_PERIOD", List(g, itv), List(jv, nv)), ev)
    val some = opened(claim("RULE_THIRTY_MAP_BIT_PERIOD", List(g, itv), List(jv, nv)), ev)
    val orbits = new Orbits(ruleThirty)
    var constant = 0; var shorter = 0; var longer = 0
    for (j <- 0 to 7; n <- 0L to 31L) {
      val horizon = (1 << (j + 2)) + 2
      val period = leastPeriodOf(t => (orbits(n, t) >>> j) & 1L, horizon).getOrElse(fail(s"j = $j, n = $n: no period"))
      val d = exponentOf(period).getOrElse(fail(s"j = $j, n = $n: least period $period is not a power of two"))
      withClue(s"j = $j, n = $n, period $period: ") {
        def at(body: Term, e: Int) = Reading(ruleThirty, orbits, Map(jv -> j.toLong, nv -> n, ev -> e.toLong), horizon).holds(body)
        at(least, d) shouldBe true
        if (d == 0) constant += 1
        if (d > 0) { at(least, d - 1) shouldBe false; shorter += 1 }
        if (d <= j) { at(some, d + 1) shouldBe true; at(least, d + 1) shouldBe false; longer += 1 }
      }
    }
    info(s"$constant constant bits, $shorter shorter and $longer longer powers refused")
    Derivation.axiomsOf(fact("RULE_THIRTY_MAP_BIT_LEAST_PERIOD")) shouldBe Derivation.axiomsOf(fact("RULE_THIRTY_MAP_BIT_PERIOD"))
    constant should be > 0
    shorter should be > 0
    longer should be > 0
  }

  /**
   * The bound `e <= j + 1`, which no orbit of Rule 30's map can test: none has a longer least period,
   * so the statement with `j + 2` in its place is true as well, and the test above reads it so.
   *
   * The body is therefore read on an orbit the hypothesis does not allow, a counter that adds one
   * and keeps its lowest bit out of sight, at bit 40: bit `j` of what is left is bit `j + 1` of the
   * number of steps, whose least period is `2^(j + 2)`. The two other clauses hold there at
   * `e = j + 2`, and are read apart to say so, which leaves the bound as what refuses. Read from four
   * starts, because a bound that grows with the start is the right one at nought. Seen failing with
   * `j + 2` proved in its place, `tools/verify/perturb-least-periods.sh`, at `j = 0, n = 0`, and with
   * `j + 1 + n`, at `j = 0, n = 1`: "true was not equal to false".
   */
  it should "refuse a bit whose least period is the next power of two, by the bound on e alone" in {
    val g = Term.variable("g", Type.fun(Type.Bool, Type.fun(Type.Bool, Type.fun(Numbers, Numbers))))
    val least = opened(claim("RULE_THIRTY_MAP_BIT_LEAST_PERIOD", List(g, itv), List(jv, nv)), ev)
    val (_, clauses) = logic.destConj(least).getOrElse(fail("not a bound and two clauses"))
    val hidden = 1L << 40
    val halved: Long => Long = n => if (n < hidden) n + hidden else n - hidden + 1
    val orbits = new Orbits(halved)
    for (j <- 0 to 7; n <- 0L to 3L) {
      val horizon = (1 << (j + 3)) + 2
      withClue(s"j = $j, n = $n: ") {
        leastPeriodOf(t => (orbits(n, t) >>> j) & 1L, horizon) shouldBe Some(1 << (j + 2))
        val reading = Reading(halved, orbits, Map(jv -> j.toLong, nv -> n, ev -> (j + 2).toLong), horizon)
        reading.holds(clauses) shouldBe true
        reading.holds(least) shouldBe false
      }
    }
  }
}
