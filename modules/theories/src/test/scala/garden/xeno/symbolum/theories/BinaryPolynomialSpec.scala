package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * The polynomials over GF(2), and what [[BinaryPolynomial]] publishes about them.
 *
 * `BinaryPolynomial.construct` compares every fact with its text. This reads each text, as the term
 * it is, on polynomials held as the bits of a `BigInt` and multiplied without a carry, by an
 * evaluator that shares nothing with the proofs; and beside each it reads a text with one thing
 * changed, which has to come out false. A reader that could not say false would say nothing when it
 * says true.
 *
 * A quantifier runs over every polynomial below a degree, every index up to a horizon and both bits,
 * so a reading that comes out true is one of a finite piece and never a proof.
 */
class BinaryPolynomialSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val chain = Chain.standard
  private lazy val polynomials = chain.binaryPolynomial
  private lazy val logic = polynomials.logic

  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val Polynomials = TyApp(BinaryPolynomial.TypeName, Nil)
  private val Bits = Type.fun(Numbers, Type.Bool)

  /* ------------------------------------------------------------ the arithmetic, written again */

  private def degree(p: BigInt): Int = p.bitLength - 1

  private def times(p: BigInt, q: BigInt): BigInt =
    (0 until q.bitLength).filter(q.testBit).foldLeft(BigInt(0))((sum, k) => sum ^ (p << k))

  private def power(p: BigInt, n: Long): BigInt = (1L to n).foldLeft(BigInt(1))((product, _) => times(product, p))

  /** Whether `d` divides `p`, by long division, which nothing in the proofs has. */
  private def divides(d: BigInt, p: BigInt): Boolean =
    if (d == 0) p == 0
    else Iterator.iterate(p)(rest => if (degree(rest) >= degree(d)) rest ^ (d << (degree(rest) - degree(d))) else rest)
      .dropWhile(rest => rest != 0 && degree(rest) >= degree(d)).next() == 0

  /** No `q` but `1` has its square dividing `p`. A square factor of a `p` that is not `0` has at most half its degree. */
  private def squarefree(p: BigInt): Boolean =
    p != 0 && (BigInt(2) until (BigInt(1) << (degree(p) / 2 + 1))).forall(q => !divides(times(q, q), p))

  /* ------------------------------------------------------------ the reader */

  /** Reads a term at the values its variables have. A constant it has no meaning for throws, and is never counted either way. */
  private final class Reader(degrees: Int, horizon: Long) {
    private def unread(t: Term): Nothing = throw new IllegalArgumentException(s"the reading has no meaning for $t")

    private def domain(ty: Type): Seq[Any] =
      if (ty == Numbers) 0L to horizon
      else if (ty == Type.Bool) Seq(false, true)
      else if (ty == Polynomials) (0 until (1 << degrees)).map(BigInt(_))
      else if (ty == Bits) (0 until (1 << degrees)).map(bits => (n: Any) => BigInt(bits).testBit(n.asInstanceOf[Long].toInt))
      else throw new IllegalArgumentException(s"no domain for $ty")

    private def body(predicate: Term, values: Map[FVar, Any])(value: Any): Boolean = {
      val ty = Type.destFun(Term.typeOf(predicate)).map(_._1).getOrElse(unread(predicate))
      val x = Term.variable(s"reading${values.size}", ty)
      holds(Term.app(predicate, x).toOption.flatMap(Term.betaReduce).getOrElse(unread(predicate)), values + (x -> value))
    }

    private def over(predicate: Term): Seq[Any] = domain(Type.destFun(Term.typeOf(predicate)).map(_._1).getOrElse(unread(predicate)))

    private def function(t: Term, values: Map[FVar, Any]): Any => Any = t match {
      case v: FVar if values.contains(v) => values(v).asInstanceOf[Any => Any]
      case lambda =>
        val ty = Type.destFun(Term.typeOf(lambda)).map(_._1).getOrElse(unread(lambda))
        val x = Term.variable(s"reading${values.size}", ty)
        val opened = Term.app(lambda, x).toOption.flatMap(Term.betaReduce).getOrElse(unread(lambda))
        value => read(opened, values + (x -> value))
    }

    private def number(t: Term, values: Map[FVar, Any]): Long = read(t, values).asInstanceOf[Long]
    private def polynomial(t: Term, values: Map[FVar, Any]): BigInt = read(t, values).asInstanceOf[BigInt]

    def read(t: Term, values: Map[FVar, Any]): Any =
      if (Term.typeOf(t) == Type.Bool) holds(t, values)
      else t match {
        case v: FVar if values.contains(v) => values(v)
        case Const(Natural.NumberZero, _) => 0L
        case Const(Peano.NumeralOne, _) => 1L
        case App(Const(Peano.NumeralBit0, _), x) => 2 * number(x, values)
        case App(Const(Peano.NumeralBit1, _), x) => 2 * number(x, values) + 1
        case App(Const(Natural.NumberSuccessor, _), x) => number(x, values) + 1
        case App(App(Const(Peano.Addition, _), x), y) => number(x, values) + number(y, values)
        case App(App(Const("NUM_SUB", _), x), y) => Math.max(0L, number(x, values) - number(y, values))
        case App(App(Const("NUM_MOD", _), x), y) if number(y, values) > 0 => number(x, values) % number(y, values)
        case Const(BinaryPolynomial.Zero, _) => BigInt(0)
        case Const(BinaryPolynomial.One, _) => BigInt(1)
        case Const(BinaryPolynomial.Variable, _) => BigInt(2)
        case App(App(Const(BinaryPolynomial.Add, _), x), y) => polynomial(x, values) ^ polynomial(y, values)
        case App(App(Const(BinaryPolynomial.Mul, _), x), y) => times(polynomial(x, values), polynomial(y, values))
        case App(App(Const(BinaryPolynomial.Power, _), x), y) => power(polynomial(x, values), number(y, values))
        case App(Const(BinaryPolynomial.Abstraction, _), f) =>
          val on = function(f, values)
          (0 until degrees).filter(k => on(k.toLong).asInstanceOf[Boolean]).foldLeft(BigInt(0))((p, k) => p.setBit(k))
        case other => unread(other)
      }

    def holds(t: Term, values: Map[FVar, Any] = Map.empty): Boolean =
      logic.destConj(t).map { case (a, b) => holds(a, values) && holds(b, values) }
        .orElse(logic.destDisj(t).map { case (a, b) => holds(a, values) || holds(b, values) })
        .orElse(logic.destNot(t).map(a => !holds(a, values)))
        .orElse(logic.destImp(t).map { case (a, b) => !holds(a, values) || holds(b, values) })
        .orElse(logic.destForallPredicate(t).map(p => over(p).forall(body(p, values))))
        .orElse(logic.destExistsPredicate(t).map(p => over(p).exists(body(p, values))))
        .getOrElse(t match {
          case v: FVar if values.contains(v) => values(v).asInstanceOf[Boolean]
          case falsity if falsity == logic.falsity => false
          case App(App(Const(Peano.NonStrictOrder, _), x), y) => number(x, values) <= number(y, values)
          case App(App(Const(Peano.StrictOrder, _), x), y) => number(x, values) < number(y, values)
          case App(App(Const(BinaryPolynomial.Coefficient, _), p), n) => polynomial(p, values).testBit(number(n, values).toInt)
          case App(App(Const(BinaryPolynomial.Summation, _), f), n) =>
            val on = function(f, values)
            (0L until number(n, values)).count(k => on(k).asInstanceOf[Boolean]) % 2 == 1
          case App(App(Const(BinaryPolynomial.Evaluation, _), p), a) =>
            val at = polynomial(p, values)
            if (holds(a, values)) at.bitCount % 2 == 1 else at.testBit(0)
          case App(Const(BinaryPolynomial.Squarefree, _), p) => squarefree(polynomial(p, values))
          case App(f: FVar, x) if values.contains(f) => function(f, values)(read(x, values)).asInstanceOf[Boolean]
          case _ => Term.destEq(t).fold(unread(t)) { case (x, y) => read(x, values) == read(y, values) }
        })
  }

  /** Degree below three where a statement has three polynomials, and more where it has fewer. */
  private def reader(name: String): Reader = name match {
    case "GF2_ADD_ASSOC" | "GF2_MUL_ASSOC" | "GF2_MUL_DISTRIBUTE" => new Reader(3, 6)
    case "GF2_X_POW_SQUAREFREE" | "GF2_X_POW_NOT_SQUAREFREE" => new Reader(4, 16)
    case _ => new Reader(4, 7)
  }

  private def statement(text: String): Term = force(polynomials.proposition(text))

  /**
   * Each statement with one thing changed so that it is false: a premise dropped, a unit exchanged, the
   * carry of integer arithmetic, or an index off by one.
   */
  private val Altered: Vector[(String, String)] = Vector(
    "GF2_SUM_ZERO" -> "!f:num->bool. GF2_SUM f 1 = F",
    "GF2_SUM_SUC" -> "!f:num->bool. !n:num. GF2_SUM f (SUC n) = (GF2_SUM f n \\/ f n)",
    "GF2_POW_ZERO" -> "!p:gf2poly. GF2_POW p 0 = p",
    "GF2_POW_SUC" -> "!p:gf2poly. !n:num. GF2_POW p (SUC n) = GF2_ADD p (GF2_POW p n)",
    "GF2_COEFF_BOUND" -> "?n:num. n < 3 /\\ (!p:gf2poly. !k:num. n <= k ==> ~GF2_COEFF p k)",
    "GF2_COEFF_POLY" -> "!f:num->bool. (?n:num. !k:num. n <= k ==> ~f k) ==> !n:num. GF2_COEFF (GF2_POLY f) n = f (SUC n)",
    "GF2_EQ" -> "!p:gf2poly. !q:gf2poly. (!n:num. 0 < n ==> GF2_COEFF p n = GF2_COEFF q n) ==> p = q",
    "GF2_COEFF_ZERO" -> "!n:num. GF2_COEFF GF2_ZERO n",
    "GF2_COEFF_ONE" -> "!n:num. GF2_COEFF GF2_ONE n = (n = 1)",
    "GF2_COEFF_X" -> "!n:num. GF2_COEFF GF2_X n = (n = 0)",
    "GF2_COEFF_ADD" -> "!p:gf2poly. !q:gf2poly. !n:num. GF2_COEFF (GF2_ADD p q) n = (GF2_COEFF p n \\/ GF2_COEFF q n)",
    "GF2_COEFF_MUL" -> ("!p:gf2poly. !q:gf2poly. !n:num. GF2_COEFF (GF2_MUL p q) n = " +
      "GF2_SUM (\\k:num. GF2_COEFF p k /\\ GF2_COEFF q (NUM_SUB n k)) n"),
    "GF2_COEFF_POW_X" -> "!n:num. !k:num. GF2_COEFF (GF2_POW GF2_X n) k = (k = SUC n)",
    "GF2_ADD_SYM" -> "!p:gf2poly. !q:gf2poly. GF2_ADD p q = GF2_ADD q q",
    "GF2_ADD_ASSOC" -> "!p:gf2poly. !q:gf2poly. !r:gf2poly. GF2_ADD (GF2_ADD p q) r = GF2_ADD p (GF2_MUL q r)",
    "GF2_ADD_ZERO" -> "!p:gf2poly. GF2_ADD p GF2_ONE = p",
    "GF2_ADD_SELF" -> "!p:gf2poly. GF2_ADD p p = p",
    "GF2_MUL_SYM" -> "!p:gf2poly. !q:gf2poly. GF2_MUL p q = GF2_MUL q q",
    "GF2_MUL_ASSOC" -> "!p:gf2poly. !q:gf2poly. !r:gf2poly. GF2_MUL (GF2_MUL p q) r = GF2_MUL p (GF2_ADD q r)",
    "GF2_MUL_ONE" -> "!p:gf2poly. GF2_MUL p GF2_X = p",
    "GF2_MUL_ZERO" -> "!p:gf2poly. GF2_MUL p GF2_ONE = GF2_ZERO",
    "GF2_MUL_DISTRIBUTE" -> "!p:gf2poly. !q:gf2poly. !r:gf2poly. GF2_ADD p (GF2_MUL q r) = GF2_MUL (GF2_ADD p q) (GF2_ADD p r)",
    "GF2_MUL_EQ_ZERO" -> "!p:gf2poly. !q:gf2poly. GF2_MUL p q = GF2_ZERO ==> p = GF2_ZERO",
    "GF2_UNIT" -> "!p:gf2poly. !q:gf2poly. GF2_MUL p q = GF2_X ==> p = GF2_ONE",
    "GF2_SQUARE_ADD" -> ("!p:gf2poly. !q:gf2poly. GF2_MUL (GF2_ADD p q) (GF2_ADD p q) = " +
      "GF2_ADD (GF2_ADD (GF2_MUL p p) (GF2_MUL p q)) (GF2_MUL q q)"),
    "GF2_POW_ADD" -> "!p:gf2poly. !m:num. !n:num. GF2_POW p (m + n) = GF2_ADD (GF2_POW p m) (GF2_POW p n)",
    "GF2_EVAL_ZERO" -> "!a:bool. GF2_EVAL GF2_ZERO a",
    "GF2_EVAL_ONE" -> "!a:bool. GF2_EVAL GF2_ONE a = a",
    "GF2_EVAL_X" -> "!a:bool. GF2_EVAL GF2_X a",
    "GF2_EVAL_ADD" -> "!p:gf2poly. !q:gf2poly. !a:bool. GF2_EVAL (GF2_ADD p q) a = (GF2_EVAL p a \\/ GF2_EVAL q a)",
    "GF2_EVAL_MUL" -> "!p:gf2poly. !q:gf2poly. !a:bool. GF2_EVAL (GF2_MUL p q) a = (GF2_EVAL p a \\/ GF2_EVAL q a)",
    "GF2_SQUAREFREE_ONE" -> ("!p:gf2poly. GF2_SQUAREFREE p = " +
      "(!q:gf2poly. !r:gf2poly. p = GF2_MUL q r ==> q = GF2_ONE)"),
    "GF2_X_POW_SQUAREFREE" -> "!n:num. GF2_SQUAREFREE (GF2_ADD (GF2_POW GF2_X n) GF2_ONE)",
    "GF2_X_POW_NOT_SQUAREFREE" -> "!n:num. ~GF2_SQUAREFREE (GF2_ADD (GF2_POW GF2_X n) GF2_ONE)"
  )

  "Every statement" should "be true of the polynomials read, and false with one thing changed" in {
    Altered.map(_._1) shouldBe BinaryPolynomial.Statements.map(_._1)
    BinaryPolynomial.Statements.zip(Altered).foreach { case ((name, text), (_, altered)) =>
      withClue(s"$name: ")(reader(name).holds(statement(text)) shouldBe true)
      withClue(s"$name as $altered: ")(reader(name).holds(statement(altered)) shouldBe false)
    }
  }

  "The reader" should "refuse a constant it has no meaning for, and not count it either way" in {
    an[IllegalArgumentException] should be thrownBy new Reader(3, 3).holds(statement("!n:num. NUM_FACT n = n"))
  }

  /** `x^n + 1` by trial division up to degree sixteen: squarefree at the odd `n` and at no even one, `0` included. */
  "x^n - 1" should "be squarefree at exactly the odd n that trial division finds" in {
    (0 to 16).filter(n => squarefree((BigInt(1) << n) ^ 1)) shouldBe (1 to 15 by 2)
    /* and the reader's product is over GF(2): (x + 1)^2 is x^2 + 1, where the integers would carry */
    times(3, 3) shouldBe BigInt(5)
  }

  /* ------------------------------------------------------------ what the kernel holds */

  private lazy val steps = new NumberSteps(chain.decision.kit, force(Semiring.construct(chain.peano)))

  /** `|- NUM_MOD n 2 = r`, by the uniqueness of quotient and remainder. */
  private def remainder(n: Int): Kernel.Thm = {
    val (q, r, m) = (s"(${n / 2}:num)", s"(${n % 2}:num)", s"($n:num)")
    val written = force(steps.numLinText(Seq.empty, s"$m = 2 * $q + $r /\\ $r < 2"))
    val unique = force(chain.decision.kit.at(chain.decision.kit.fact("NUM_DIV_MOD_UNIQUE"),
      s"$m = 2 * $q + $r /\\ $r < 2 ==> $q = NUM_DIV $m 2 /\\ $r = NUM_MOD $m 2"))
    force(logic.rules.mp(unique, written).flatMap(logic.rules.conjElim2).flatMap(Conv.sym))
  }

  private def at(name: String, n: Int): Kernel.Thm =
    force(polynomials.fact(name).flatMap(logic.rules.spec(force(polynomials.term(s"$n:num")), _)))

  "The theorem" should "say of x - 1, x^3 - 1 and x^15 - 1 that they are squarefree, with nothing assumed" in {
    Vector(1, 3, 15).foreach { n =>
      val thm = force(logic.rules.mp(at("GF2_X_POW_SQUAREFREE", n), remainder(n)))
      thm.hypotheses shouldBe empty
      thm.conclusion shouldBe statement(s"GF2_SQUAREFREE (GF2_ADD (GF2_POW GF2_X $n) GF2_ONE)")
    }
  }

  /** The false control the oddness is there for: `x^2 - 1 = (x - 1)^2`, and at `0` the polynomial is `0`. */
  it should "be refused at x^2 - 1 and x^0 - 1, which are proved not to be squarefree" in {
    Vector(0, 2, 6).foreach { n =>
      logic.rules.mp(at("GF2_X_POW_SQUAREFREE", n), remainder(n)).isLeft shouldBe true
      val even = force(steps.numLinText(Seq(remainder(n)), s"~(NUM_MOD $n 2 = 1)"))
      val thm = force(logic.rules.mp(at("GF2_X_POW_NOT_SQUAREFREE", n), even))
      thm.hypotheses shouldBe empty
      thm.conclusion shouldBe statement(s"~GF2_SQUAREFREE (GF2_ADD (GF2_POW GF2_X $n) GF2_ONE)")
    }
  }

  "The development" should "rest on choice, eta and infinity, and assert nothing" in {
    val three = Set(
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    polynomials.facts.keySet shouldBe BinaryPolynomial.Statements.map(_._1).toSet
    polynomials.facts.foreach { case (name, thm) =>
      withClue(s"$name: ")((Derivation.axiomsOf(thm) -- three) shouldBe empty)
    }
    polynomials.theory.axioms shouldBe chain.decision.theory.axioms
  }

  it should "declare one type and the eleven constants it documents, and nothing else" in {
    import BinaryPolynomial.*
    polynomials.theory.typeOperators.keySet -- chain.decision.theory.typeOperators.keySet shouldBe Set(TypeName)
    polynomials.theory.constants.keySet -- chain.decision.theory.constants.keySet shouldBe
      Set(Abstraction, Coefficient, Summation, Zero, One, Variable, Add, Mul, Power, Evaluation, Squarefree)
  }
}
