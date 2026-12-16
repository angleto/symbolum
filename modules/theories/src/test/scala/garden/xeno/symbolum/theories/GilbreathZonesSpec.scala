package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

import scala.collection.mutable

/**
 * The zones of 0s and 2s of Gilbreath's table as `Complex` publishes them from `GilbreathZones`,
 * checked where `ComplexSpec` does not reach.
 *
 * `ComplexSpec` compares each published fact with its text. What it cannot say is that the
 * statements are about the rule and the table they name, or that their hypotheses are the informal
 * ones. So the existence theorems are checked to exhibit exactly the equations the others assume,
 * and the statements are read by an evaluator, over tables computed here from a first row, against
 * the informal claims written without them: a row of period `2^m` dies out after `2^m` rows, and
 * one of odd period that is not constant never does. Each reading has a control that must come out
 * false, so that a hypothesis or a row index that does no work is seen.
 */
class GilbreathZonesSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val complex = Chain.standard.complex
  private lazy val logic = complex.logic
  private lazy val rules = logic.rules
  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val Tables = Type.fun(Numbers, Type.fun(Numbers, Numbers))
  private val BoolTables = Type.fun(Numbers, Type.fun(Numbers, Type.Bool))

  private def fact(name: String): Kernel.Thm = force(complex.fact(name))

  private val d = Term.variable("d", Tables)
  private val z = Term.variable("z", BoolTables)

  private val OverTheRule = Vector("GILBREATH_XOR_ITERATE", "GILBREATH_XOR_PERIODIC", "GILBREATH_XOR_ODD")
  private val OverTheTable = Vector("GILBREATH_ZONE_XOR", "GILBREATH_ZONE_PERIODIC", "GILBREATH_ZONE_ODD")

  /** The body of `?v. P v` at `witness`. */
  private def opened(existential: Term, witness: Term): Term = force(for {
    predicate <- logic.destExistsPredicate(existential).toRight(NotOfForm("an existential", existential))
    applied <- LogicError.lift(Term.app(predicate, witness))
    root <- Conv.betaRoot(applied)
    body <- Term.destEq(root.conclusion).map(_._2).toRight(NotOfForm("an equation", root.conclusion))
  } yield body)

  /** The equation an existence theorem exhibits, at the table `table` and the first row `first`. */
  private def exhibited(name: String, first: FVar, table: FVar): Term = {
    val atRow = force(rules.specAll(fact(name), List(first))).conclusion
    logic.destConj(opened(atRow, table)).map(_._2).getOrElse(fail("not two clauses"))
  }

  private lazy val xorEquation = exhibited("GILBREATH_XOR_EXISTS", Term.variable("r", Type.fun(Numbers, Type.Bool)), z)
  private lazy val tableEquation = exhibited("GILBREATH_EXISTS", Term.variable("r", Type.fun(Numbers, Numbers)), d)

  "The zone statements" should "assume exactly the equation a table that exists satisfies" in {
    GilbreathZones.Statements.map(_._1).toSet shouldBe (OverTheRule ++ OverTheTable :+ "GILBREATH_XOR_EXISTS").toSet
    OverTheRule.foreach { name =>
      withClue(s"$name: ")(logic.destImp(force(rules.specAll(fact(name), List(z))).conclusion).map(_._1) shouldBe Some(xorEquation))
    }
    OverTheTable.foreach { name =>
      withClue(s"$name: ")(logic.destImp(force(rules.specAll(fact(name), List(d))).conclusion).map(_._1) shouldBe Some(tableEquation))
    }
  }

  /**
   * Measured on 2026-12-15 for each of the seven: the naturals are built on infinity, and every
   * comparison goes through `Linarith` over the reals, which rest on choice and eta. The existence of
   * a table of the rule settles no comparison and rests on choice and infinity alone, as the list of
   * the primes does in `GilbreathSpec`; the assertion is that set, read off the run, and the six
   * others rest on the three. Nothing is asserted on the way, so the chain's own list of axioms is
   * the comparison too.
   */
  it should "rest on choice, eta and infinity, the existence of a table on choice and infinity alone" in {
    val chain = Chain.standard
    val (choice, eta, infinity) = (
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    GilbreathZones.Statements.map(_._1).foreach { name =>
      val theorem = fact(name)
      val expected = if (name == "GILBREATH_XOR_EXISTS") Set(choice, infinity) else Set(choice, eta, infinity)
      withClue(s"$name: ")(Derivation.axiomsOf(theorem) shouldBe expected)
      info(s"$name: ${Derivation.size(theorem)} inferences")
    }
    complex.theory.axioms.toSet shouldBe Set(choice, eta, infinity)
  }

  /**
   * A table computed from a first row given as a function, row `k + 1` from row `k` by `next`,
   * memoised: the rows are infinite, so nothing is precomputed and an entry is computed when read.
   */
  private final class Computed[A](first: Long => A, next: (A, A) => A) {
    private val memo = mutable.Map.empty[(Long, Long), A]
    def apply(k: Long, i: Long): A =
      if (k == 0) first(i) else memo.getOrElseUpdate((k, i), next(apply(k - 1, i), apply(k - 1, i + 1)))
  }

  /**
   * A statement read by an evaluator rather than by its text: `+`, `*`, the truncated subtraction,
   * the quotient, the remainder, `NUM_POW`, `SUC`, the numerals, the two tables `d` and `z`, the
   * connectives, and equality of numbers and of propositions. A quantifier, universal or
   * existential, is read over `0 .. horizon`, so a reading is of a finite piece of the statement;
   * the horizon is chosen by each test past the periods it uses. Anything else is refused, so a
   * statement that grew a shape the reading does not know comes out red rather than read wrongly.
   */
  private final case class Reading(
    numbers: Computed[Long],
    truths: Computed[Boolean],
    values: Map[Term, Long],
    horizon: Long,
    depth: Int = 0
  ) {

    def value(t: Term): Long = t match {
      case _ if values.contains(t) => values(t)
      case Const(Natural.NumberZero, _) => 0L
      case Const(Peano.NumeralOne, _) => 1L
      case App(Const(Peano.NumeralBit0, _), x) => 2 * value(x)
      case App(Const(Peano.NumeralBit1, _), x) => 2 * value(x) + 1
      case App(Const(Natural.NumberSuccessor, _), x) => value(x) + 1
      case App(App(Const(Peano.Addition, _), x), y) => value(x) + value(y)
      case App(App(Const(Peano.Multiplication, _), x), y) => value(x) * value(y)
      case App(App(Const(Peano.Subtraction, _), x), y) => math.max(0L, value(x) - value(y))
      case App(App(Const(Peano.Exponentiation, _), x), y) => BigInt(value(x)).pow(value(y).toInt).toLong
      case App(App(Const(Modular.DivName, _), x), y) if value(y) > 0 => value(x) / value(y)
      case App(App(Const(Modular.ModName, _), x), y) if value(y) > 0 => value(x) % value(y)
      case App(App(f, row), position) if f == d => numbers(value(row), value(position))
      case other => fail(s"not a number the reading knows: $other")
    }

    def holds(t: Term): Boolean =
      logic.destConj(t).map { case (a, b) => holds(a) && holds(b) }
        .orElse(logic.destDisj(t).map { case (a, b) => holds(a) || holds(b) })
        .orElse(logic.destImp(t).map { case (a, b) => !holds(a) || holds(b) })
        .orElse(logic.destNot(t).map(a => !holds(a)))
        .orElse(logic.destForallPredicate(t).map(p => range(p).forall(identity)))
        .orElse(logic.destExistsPredicate(t).map(p => range(p).exists(identity)))
        .getOrElse(t match {
          case App(App(f, row), position) if f == z => truths(value(row), value(position))
          case _ if Term.destEq(t).isDefined =>
            val (x, y) = Term.destEq(t).get
            if (Term.typeOf(x) == Type.Bool) holds(x) == holds(y) else value(x) == value(y)
          case other => fail(s"not a proposition the reading knows: $other")
        })

    private def range(predicate: Term): Iterator[Boolean] = {
      // one name per depth, so a quantifier inside another never reuses the name of the one outside
      val x = Term.variable(s"x$depth", Numbers)
      val body = force(LogicError.lift(Term.app(predicate, x)).flatMap(a => Term.betaReduce(a).toRight(NotOfForm("a redex", a))))
      (0L to horizon).iterator.map(v => copy(values = values + (x -> v), depth = depth + 1).holds(body))
    }
  }

  /** The body of a published fact after its table's equation, opened at the variables named. */
  private def openedFact(name: String, table: FVar, variables: FVar*): (Term, Term) = {
    val afterTable = logic.destImp(force(rules.specAll(fact(name), List(table))).conclusion).map(_._2).getOrElse(fail("no equation"))
    val body = force(rules.specAll(force(LogicError.lift(Kernel.assume(afterTable))), variables.toList)).conclusion
    logic.destImp(body).getOrElse(fail(s"$name is not an implication"))
  }

  private val (mv, kv, pv) = (Term.variable("m", Numbers), Term.variable("k", Numbers), Term.variable("p", Numbers))

  private def xorTable(pattern: Vector[Boolean]): Computed[Boolean] =
    new Computed[Boolean](i => pattern((i % pattern.length).toInt), (a, b) => a != b)

  private def gilbreathTable(pattern: Vector[Long]): Computed[Long] =
    new Computed[Long](i => pattern((i % pattern.length).toInt), (a, b) => math.abs(a - b))

  private val noNumbers = new Computed[Long](_ => fail("the reading asked the number table"), (_, _) => 0L)
  private val noTruths = new Computed[Boolean](_ => fail("the reading asked the rule's table"), (_, _) => false)

  /** The smallest period of a row given by one period of it. */
  private def smallestPeriod[A](pattern: Vector[A]): Int =
    (1 to pattern.length).find(q => pattern.length % q == 0 && pattern.indices.forall(i => pattern(i) == pattern(i % q))).get

  "The rule's equation" should "be the XOR of the entry above and the one to its right" in {
    val (k, i) = (Term.variable("k", Numbers), Term.variable("i", Numbers))
    val atStep = force(rules.specAll(force(LogicError.lift(Kernel.assume(xorEquation))), List(k, i))).conclusion
    for (a <- Seq(false, true); b <- Seq(false, true)) {
      // the published rule read at row 0, position 0, over a first row starting `a, b` and the XOR written here
      val reading = Reading(noNumbers, xorTable(Vector(a, b)), Map(k -> 0L, i -> 0L), 0)
      withClue(s"($a, $b): ")(reading.holds(atStep) shouldBe true)
    }
    // the control: a table whose second row is the AND of the two above fails the published rule
    val and = Reading(noNumbers, new Computed[Boolean](j => j % 2 == 0, (x, y) => x && y), Map(k -> 0L, i -> 0L), 0)
    and.holds(atStep) shouldBe false
  }

  /**
   * `GILBREATH_ZONE_XOR` against `|a - b|` over every pair `a, b` in `0 .. 4`: its hypothesis holds
   * exactly on `{0, 2}`, its conclusion there, and at `(1, 3)` the conclusion is false, since the
   * entry below is 2 and neither above is: so the zone hypothesis is not idle.
   */
  "The bridge" should "read GILBREATH_ZONE_XOR as the XOR of 'is 2' on 0s and 2s and nowhere else" in {
    val (hypothesis, conclusion) = openedFact("GILBREATH_ZONE_XOR", d, kv, Term.variable("i", Numbers))
    var outside = 0
    for (a <- 0L to 4L; b <- 0L to 4L) {
      val reading = Reading(gilbreathTable(Vector(a, b)), noTruths, Map(kv -> 0L, Term.variable("i", Numbers) -> 0L), 0)
      withClue(s"($a, $b): ") {
        reading.holds(hypothesis) shouldBe (Set(0L, 2L)(a) && Set(0L, 2L)(b))
        if (reading.holds(hypothesis)) reading.holds(conclusion) shouldBe true
        else if (!reading.holds(conclusion)) outside += 1
      }
    }
    outside should be > 0
  }

  /** Random periodic first rows, one period each: `count` of them of length `period`. */
  private def patterns[A](random: scala.util.Random, period: Int, count: Int, draw: => A): Vector[Vector[A]] =
    Vector.fill(count)(Vector.fill(period)(draw))

  /**
   * `GILBREATH_XOR_PERIODIC` and `GILBREATH_ZONE_PERIODIC` at rows of period 1, 2, 4 and 8, against
   * the informal claim: the hypothesis holds exactly when the row has a period dividing `2^m`, and
   * then row `2^m` is all false, or all 0. Two controls. One row too few, row `2^m - 1`, is not all
   * zero for some row whose smallest period is `2^m`; and a row of period 3, which does not die out,
   * fails the hypothesis at every `m`, and its row `2^m` is not all zero.
   *
   * 4 periods by 40 rows by `m` in 0 .. 3, at a horizon of 24 positions, in both readings: measured
   * on 2026-12-15 at 434 rows dead where the statement says, 67 of them alive one row earlier, and
   * 30 rows of smallest period 3 alive, in under a second.
   */
  "A zone of period a power of two" should "read as dying out after that many rows, and not one row earlier" in {
    val random = new scala.util.Random(2)
    val (xorHypothesis, xorConclusion) = openedFact("GILBREATH_XOR_PERIODIC", z, mv, kv)
    val (zoneHypothesis, zoneConclusion) = openedFact("GILBREATH_ZONE_PERIODIC", d, mv, kv)
    val horizon = 24L
    var died = 0
    var earlyAlive = 0
    for (period <- Seq(1, 2, 4, 8); row <- patterns(random, period, 40, random.nextBoolean()); m <- 0 to 3) {
      val truths = xorTable(row)
      val numbers = gilbreathTable(row.map(b => if (b) 2L else 0L))
      val reading = Reading(numbers, truths, Map(mv -> m.toLong, kv -> 0L), horizon)
      val informal = (1 << m) % smallestPeriod(row) == 0
      withClue(s"$row, m = $m: ") {
        reading.holds(xorHypothesis) shouldBe informal
        reading.holds(zoneHypothesis) shouldBe informal
        if (informal) {
          died += 1
          reading.holds(xorConclusion) shouldBe true
          reading.holds(zoneConclusion) shouldBe true
          (0L to horizon).forall(i => numbers(1L << m, i) == 0L) shouldBe true
          if (smallestPeriod(row) == (1 << m) && m > 0 && (0L to horizon).exists(i => numbers((1L << m) - 1, i) != 0L)) earlyAlive += 1
        }
      }
    }
    val three = patterns(random, 3, 40, random.nextBoolean()).filter(r => smallestPeriod(r) == 3)
    three.foreach { row =>
      (0 to 3).foreach { m =>
        val reading = Reading(gilbreathTable(row.map(b => if (b) 2L else 0L)), xorTable(row), Map(mv -> m.toLong, kv -> 0L), horizon)
        withClue(s"period 3, $row, m = $m: ") {
          reading.holds(xorHypothesis) shouldBe false
          reading.holds(zoneHypothesis) shouldBe false
          reading.holds(xorConclusion) shouldBe false
          reading.holds(zoneConclusion) shouldBe false
        }
      }
    }
    info(s"$died rows died where the statement says, $earlyAlive alive one row earlier, ${three.size} of period 3 alive")
    earlyAlive should be > 0
    three.size should be > 0
  }

  /**
   * `GILBREATH_XOR_ODD` and `GILBREATH_ZONE_ODD` at rows of period 1, 3, 5 and 7: the hypothesis
   * holds exactly when the row is not constant, and then every row down to 40 holds a true and a
   * false entry, or a 2. The controls are rows of period 4 and 6, the first a power of two and the
   * second even but not one: the oddness hypothesis fails for both, and among the period-4 rows that
   * are not constant every one dies at row 4, so the hypothesis is not idle. The period-6 rows do not
   * die, which no statement here says.
   *
   * A horizon of 48 for rows and positions, 30 first rows per period: measured on 2026-12-15 at
   * 80 odd rows that are not constant alive to row 48 and 27 non-constant rows of period 4 dead.
   */
  "A zone of odd period" should "read as never dying out when it is not constant, and the oddness as doing work" in {
    val random = new scala.util.Random(3)
    val (xorHypothesis, xorConclusion) = openedFact("GILBREATH_XOR_ODD", z, pv)
    val (zoneHypothesis, zoneConclusion) = openedFact("GILBREATH_ZONE_ODD", d, pv, kv)
    val horizon = 48L
    var lived = 0
    for (period <- Seq(1, 3, 5, 7); row <- patterns(random, period, 30, random.nextBoolean())) {
      val truths = xorTable(row)
      val numbers = gilbreathTable(row.map(b => if (b) 2L else 0L))
      val reading = Reading(numbers, truths, Map(pv -> period.toLong, kv -> 0L), horizon)
      val informal = row.distinct.size > 1
      withClue(s"$row: ") {
        reading.holds(xorHypothesis) shouldBe informal
        reading.holds(zoneHypothesis) shouldBe informal
        if (informal) {
          lived += 1
          reading.holds(xorConclusion) shouldBe true
          reading.holds(zoneConclusion) shouldBe true
        }
      }
    }
    var killed = 0
    for (period <- Seq(4, 6); row <- patterns(random, period, 30, random.nextBoolean()) if row.distinct.size > 1) {
      val truths = xorTable(row)
      val numbers = gilbreathTable(row.map(b => if (b) 2L else 0L))
      val reading = Reading(numbers, truths, Map(pv -> period.toLong, kv -> 0L), horizon)
      withClue(s"period $period, $row: ") {
        reading.holds(xorHypothesis) shouldBe false
        reading.holds(zoneHypothesis) shouldBe false
        if (period == 4) {
          reading.holds(xorConclusion) shouldBe false
          reading.holds(zoneConclusion) shouldBe false
          killed += 1
        }
      }
    }
    info(s"$lived odd rows that are not constant alive to row $horizon, $killed of period 4 dead")
    lived should be > 0
    killed should be > 0
  }
}
