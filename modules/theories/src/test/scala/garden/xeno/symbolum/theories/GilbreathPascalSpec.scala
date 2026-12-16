package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Gilbreath's table modulo 2 as `Complex` publishes it from `GilbreathPascal`, checked where
 * `ComplexSpec` does not reach.
 *
 * `ComplexSpec` compares each published fact with its text. What it cannot say is that the text
 * means what `docs/adr/0065` says it means. So each of the three is checked to assume exactly the
 * equation `GILBREATH_EXISTS` exhibits, to rest on the axioms measured, and then read by an
 * evaluator over tables built here: `GILBREATH_XOR` and `GILBREATH_PASCAL` against the parity and
 * the binomial sum computed without the statement, and `GILBREATH_PASCAL_MAP` at the iterates of
 * `n XOR 2 n`, which `RuleFamilySpec` reads `PASCAL_MAP_EXISTS`'s equations as. Each reading has a
 * control that must come out false: a table that is not Gilbreath's, and the bridge read one step
 * outside the triangle its window determines. The readings are over the ranges named, which is a
 * reading and not a theorem.
 *
 * The evaluator is not `GilbreathSpec`'s: that one is private to its suite and reads none of
 * `NUM_SUM`, `NUM_CHOOSE`, `NUM_POW`, a lambda, an equation between propositions, or a function of
 * two arguments other than the table, which are what these three statements are written in.
 */
class GilbreathPascalSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val complex = Chain.standard.complex
  private lazy val logic = complex.logic
  private lazy val rules = logic.rules
  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val Rows = Type.fun(Numbers, Numbers)
  private val Tables = Type.fun(Numbers, Rows)
  private val Steps = Type.fun(Type.Bool, Type.fun(Type.Bool, Rows))

  private def fact(name: String): Kernel.Thm = force(complex.fact(name))
  private def term(text: String, ty: Type): Term = force(complex.term(text, ty))

  private val d = Term.variable("d", Tables)
  private val g = Term.variable("g", Steps)
  private val iterate = Term.variable("iterate", Tables)
  private val Published = GilbreathPascal.Statements.map(_._1)
  private lazy val falsity: Term = term("F", Type.Bool)

  /** The body of `?v. P v` at `witness`. */
  private def opened(existential: Term, witness: Term): Term = force(for {
    predicate <- logic.destExistsPredicate(existential).toRight(NotOfForm("an existential", existential))
    applied <- LogicError.lift(Term.app(predicate, witness))
    root <- Conv.betaRoot(applied)
    body <- Term.destEq(root.conclusion).map(_._2).toRight(NotOfForm("an equation", root.conclusion))
  } yield body)

  /** The table's equation `GILBREATH_EXISTS` exhibits. */
  private lazy val exhibited: Term = {
    val atRow = force(rules.specAll(fact("GILBREATH_EXISTS"), List(Term.variable("r", Rows)))).conclusion
    logic.destConj(opened(atRow, d)).map(_._2).getOrElse(fail("not two clauses"))
  }

  /** What a published fact says after the table's equation, at the variables named. */
  private def after(name: String, variables: Term*): Term = {
    val (assumed, rest) = logic.destImp(force(rules.specAll(fact(name), List(d))).conclusion).getOrElse(fail("no equation"))
    assumed shouldBe exhibited
    force(rules.specAll(force(LogicError.lift(Kernel.assume(rest))), variables.toList)).conclusion
  }

  "The table modulo 2" should "assume exactly the equation a table that exists satisfies" in {
    Published shouldBe Vector("GILBREATH_XOR", "GILBREATH_PASCAL", "GILBREATH_PASCAL_MAP")
    Published.foreach { name =>
      withClue(s"$name: ")(logic.destImp(force(rules.specAll(fact(name), List(d))).conclusion).map(_._1) shouldBe Some(exhibited))
    }
  }

  /**
   * Choice, eta and infinity, measured on 2026-12-15 for each of the three, the same three as the
   * ladder's: nothing is asserted, and the comparisons go through `Linarith` over the reals.
   */
  it should "rest on choice, eta and infinity, and add no axiom" in {
    val chain = Chain.standard
    val expected = Set(
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    Published.foreach { name =>
      val theorem = fact(name)
      withClue(s"$name: ")(Derivation.axiomsOf(theorem) shouldBe expected)
      info(s"$name: ${Derivation.size(theorem)} inferences")
    }
    complex.theory.axioms.toSet shouldBe expected
  }

  /**
   * The bridge assumes the Pascal map's own equations, exactly the ones `PASCAL_MAP_EXISTS` exhibits
   * and `RuleFamilySpec` reads as `n XOR 2 n`, so its hypothesis on `g` is not vacuous and not some
   * other map's.
   */
  it should "assume of g exactly the equations of the Pascal map" in {
    val hypothesis = logic.destImp(after("GILBREATH_PASCAL_MAP", g, iterate)).map(_._1).getOrElse(fail("no hypothesis"))
    val (first, rest) = logic.destConj(hypothesis).getOrElse(fail("not the Pascal map's two equations"))
    val (second, _) = logic.destConj(rest).getOrElse(fail("not the Pascal map's two equations"))
    force(logic.mkConj(first, second)) shouldBe opened(fact("PASCAL_MAP_EXISTS").conclusion, g)
  }

  /* ------------------------------------------------------------ the evaluator */

  /**
   * The statements read in `Long` and `Boolean`. Every quantifier over a number is bounded by a
   * horizon, so a reading is of a finite piece of the statement; the table, `iterate` and `g F F`
   * are the functions given, and anything else is refused, so a statement that grew a shape the
   * reading does not know comes out red rather than read wrongly.
   */
  private final case class Reading(
    table: Vector[Vector[Long]],
    numbers: Map[Term, Long],
    horizon: Long,
    iterated: (Long, Long) => Long = (_, _) => fail("no iterate given"),
    depth: Int = 0
  ) {
    def value(t: Term): Long = t match {
      case _ if numbers.contains(t) => numbers(t)
      case Const(Natural.NumberZero, _) => 0L
      case Const(Peano.NumeralOne, _) => 1L
      case App(Const(Peano.NumeralBit0, _), x) => 2 * value(x)
      case App(Const(Peano.NumeralBit1, _), x) => 2 * value(x) + 1
      case App(Const(Natural.NumberSuccessor, _), x) => value(x) + 1
      case App(App(Const(Peano.Addition, _), x), y) => value(x) + value(y)
      case App(App(Const(Peano.Multiplication, _), x), y) => value(x) * value(y)
      case App(App(Const(Peano.Subtraction, _), x), y) => math.max(0L, value(x) - value(y))
      case App(App(Const(Modular.DivName, _), x), y) if value(y) > 0 => value(x) / value(y)
      case App(App(Const(Modular.ModName, _), x), y) if value(y) > 0 => value(x) % value(y)
      case App(App(Const(Peano.Exponentiation, _), x), y) => BigInt(value(x)).pow(value(y).toInt).toLong
      case App(App(Const(Peano.Choose, _), n), k) => choose(value(n), value(k))
      case App(App(Const(Peano.PartialSum, _), f), n) => (0L until value(n)).map(m => applied(f, m)).sum
      case App(App(f, row), position) if f == d =>
        val (k, i) = (value(row).toInt, value(position).toInt)
        if (k < table.length && i < table(k).length) table(k)(i) else fail(s"outside the table: row $k, position $i")
      case App(App(f, x), k) if f == iterate => iterated(value(x), value(k))
      case App(App(App(f, p), q), y) if f == g && p == falsity && q == falsity => pascalMap(value(y))
      case other => fail(s"not a number the reading knows: $other")
    }

    private def applied(f: Term, m: Long): Long = f match {
      case Abs(_, _) =>
        val x = Term.variable(s"s$depth", Numbers)
        val body = force(LogicError.lift(Term.app(f, x)).flatMap(a => Term.betaReduce(a).toRight(NotOfForm("a redex", a))))
        copy(numbers = numbers + (x -> m), depth = depth + 1).value(body)
      case other => fail(s"not a summand the reading knows: $other")
    }

    def holds(t: Term): Boolean =
      logic.destConj(t).map { case (a, b) => holds(a) && holds(b) }
        .orElse(logic.destImp(t).map { case (a, b) => !holds(a) || holds(b) })
        .orElse(logic.destNot(t).map(a => !holds(a)))
        .orElse(logic.destForallPredicate(t).map(forall))
        .getOrElse(Term.destEq(t) match {
          case Some((x, y)) if Term.typeOf(x) == Type.Bool => holds(x) == holds(y)
          case Some((x, y)) => value(x) == value(y)
          case None => t match {
            case App(App(Const(Peano.NonStrictOrder, _), x), y) => value(x) <= value(y)
            case App(App(Const(Peano.StrictOrder, _), x), y) => value(x) < value(y)
            case other => fail(s"not a proposition the reading knows: $other")
          }
        })

    private def forall(predicate: Term): Boolean = {
      val x = Term.variable(s"x$depth", Numbers)
      val body = force(LogicError.lift(Term.app(predicate, x)).flatMap(a => Term.betaReduce(a).toRight(NotOfForm("a redex", a))))
      (0L to horizon).forall(v => copy(numbers = numbers + (x -> v), depth = depth + 1).holds(body))
    }
  }

  private def choose(n: Long, k: Long): Long =
    if (k < 0 || k > n) 0L else (0L until k).foldLeft(BigInt(1))((acc, i) => acc * (n - i) / (i + 1)).toLong

  /** The table of absolute differences, written here from the informal account and not read off the statement. */
  private def table(first: Vector[Long]): Vector[Vector[Long]] =
    Iterator.iterate(first)(row => Vector.tabulate(row.length - 1)(i => math.abs(row(i + 1) - row(i)))).take(first.length).toVector

  /** The control: each row the products of neighbours, which is not Gilbreath's table. */
  private def products(first: Vector[Long]): Vector[Vector[Long]] =
    Iterator.iterate(first)(row => Vector.tabulate(row.length - 1)(i => row(i + 1) * row(i))).take(first.length).toVector

  private def first(random: scala.util.Random): Vector[Long] =
    Vector.fill(3 + random.nextInt(8))(random.nextInt(4) match { case 0 => 0L; case 1 => 1L; case _ => random.nextInt(100).toLong })

  private val (kv, iv, jv, xv, wv) =
    (Term.variable("k", Numbers), Term.variable("i", Numbers), Term.variable("j", Numbers), Term.variable("x", Numbers), Term.variable("w", Numbers))

  /**
   * `GILBREATH_XOR` and `GILBREATH_PASCAL` at every entry of 400 tables of 3 to 10 entries: the
   * published claim holds, and agrees with the parity of the entry and of the binomial sum computed
   * here. On the products of neighbours the published claim must fail at some entry, and does.
   */
  "GILBREATH_XOR and GILBREATH_PASCAL" should "read as the table modulo 2 being Pascal's triangle, and fail on another table" in {
    val (xor, pascal) = (after("GILBREATH_XOR", kv, iv), after("GILBREATH_PASCAL", kv, iv))
    val random = new scala.util.Random(917)
    var entries = 0
    var xorControls = 0
    var pascalControls = 0
    (1 to 400).foreach { _ =>
      val row = first(random)
      val (rows, other) = (table(row), products(row))
      for (k <- rows.indices; i <- rows(k).indices) {
        val at = Map[Term, Long](kv -> k.toLong, iv -> i.toLong)
        withClue(s"row $row, entry ($k, $i): ") {
          val sum = (0 to k).map(m => choose(k.toLong, m.toLong) * row(i + m)).sum
          Reading(rows, at, 0L).holds(pascal) shouldBe true
          (rows(k)(i) % 2) shouldBe (sum % 2)
          if (!Reading(other, at, 0L).holds(pascal)) pascalControls += 1
          if (i + 1 < rows(k).length) {
            Reading(rows, at, 0L).holds(xor) shouldBe true
            (rows(k + 1)(i) % 2 == 1) shouldBe ((rows(k)(i) % 2 == 1) != (rows(k)(i + 1) % 2 == 1))
            if (!Reading(other, at, 0L).holds(xor)) xorControls += 1
          }
          entries += 1
        }
      }
    }
    info(s"$entries entries; on the products of neighbours XOR false at $xorControls, PASCAL at $pascalControls")
    xorControls should be > 0
    pascalControls should be > 0
  }

  /** `n XOR 2 n`, the map `RuleFamilySpec` reads the Pascal map's equations as, and its `k`-th iterate. */
  private def pascalMap(y: Long): Long = y ^ (y << 1)
  private def iterated(x: Long, k: Long): Long = (0L until k).foldLeft(x)((y, _) => pascalMap(y))

  /**
   * `GILBREATH_PASCAL_MAP` past its hypothesis on `g`, with `iterate` the iterates of `n XOR 2 n`,
   * over 400 tables: the iteration's equations hold of them, and with `x` holding row 0 backwards in
   * bits `0 .. w` and random bits above, the window holds and the conclusion holds. The controls: the
   * conclusion read at `k = j + 1`, one step outside the triangle the window determines, fails
   * somewhere; and a window with one bit flipped is refused by the window hypothesis.
   */
  "GILBREATH_PASCAL_MAP" should "read row 0 backwards into the Pascal map, exactly on the triangle the window determines" in {
    val statement = after("GILBREATH_PASCAL_MAP", g, iterate)
    val (setting, rest) = logic.destImp(statement).getOrElse(fail("no hypothesis"))
    val iteration = logic.destConj(setting).flatMap(c => logic.destConj(c._2)).map(_._2).getOrElse(fail("no iteration"))
    val opened = force(rules.specAll(force(LogicError.lift(Kernel.assume(rest))), List(xv, wv))).conclusion
    val (window, conclusion) = logic.destImp(opened).getOrElse(fail("no window"))
    val conclusionAt = force(rules.specAll(force(LogicError.lift(Kernel.assume(conclusion))), List(kv, iv, jv))).conclusion
    val claim = logic.destImp(conclusionAt).map(_._2).getOrElse(fail("no range"))

    // the iteration's two equations hold of `iterated`, with `g F F` read as `n XOR 2 n`
    Reading(Vector.empty, Map.empty, 12L, iterated).holds(iteration) shouldBe true

    val random = new scala.util.Random(65)
    var held = 0
    var outside = 0
    var flipped = 0
    (1 to 400).foreach { _ =>
      val row = first(random)
      val rows = table(row)
      val w = random.nextInt(row.length)
      val low = (0 to w).foldLeft(0L)((acc, j) => acc | ((row(w - j) % 2) << j))
      val x = low | (random.nextInt(256).toLong << (w + 1))
      val reading = Reading(rows, Map(xv -> x, wv -> w.toLong), w.toLong, iterated)
      withClue(s"row $row, w = $w, x = $x: ") {
        reading.holds(window) shouldBe true
        reading.holds(conclusion) shouldBe true
        held += 1
        for (j <- 0 to w if j + 1 < rows.length && w - j < rows(j + 1).length) {
          val at = reading.copy(numbers = reading.numbers ++ Map(kv -> (j + 1).toLong, iv -> (w - j).toLong, jv -> j.toLong))
          if (!at.holds(claim)) outside += 1
        }
        val wrong = x ^ (1L << random.nextInt(w + 1))
        if (!reading.copy(numbers = reading.numbers + (xv -> wrong)).holds(window)) flipped += 1
      }
    }
    info(s"$held windows read; one step outside the triangle false at $outside; a flipped bit refused in $flipped of 400")
    held shouldBe 400
    outside should be > 0
    flipped shouldBe 400
  }
}
