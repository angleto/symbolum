package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * The facts `Complex` publishes from `Parity`, and `Peano`'s `NUM_SUM_FRONT`, read by an
 * evaluator.
 *
 * `ComplexSpec` compares each published fact with its text, and the kernel is what says it is
 * proved. What neither says is that the text means what its name does, so each statement is
 * evaluated in `BigInt` over the ranges named, and beside it a neighbour that must come out false:
 * a reading that calls everything true would pass the first half alone. The ranges are a reading and
 * not a theorem.
 */
class ParitySpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val complex = Chain.standard.complex
  private lazy val logic = complex.logic
  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val Rows = Type.fun(Numbers, Numbers)

  private lazy val published: Map[String, Kernel.Thm] = complex.facts ++ Chain.standard.peano.facts
  private def fact(name: String): Kernel.Thm = published.getOrElse(name, fail(s"$name is not published"))
  private def proposition(text: String): Term = force(complex.term(text, Type.Bool))

  /* ------------------------------------------------------------ the evaluator */

  /**
   * A closed statement over `num`, each of its quantifiers over numbers read as running below
   * `bound` and each over functions as running over `rows`.
   */
  private final class Reading(bound: Int, rows: Vector[BigInt => BigInt] = Vector.empty) {

    private final case class At(numbers: Map[FVar, BigInt], functions: Map[FVar, BigInt => BigInt])

    def apply(statement: Term): Boolean = holds(statement, At(Map.empty, Map.empty))

    private def value(t: Term, at: At): BigInt = t match {
      case v: FVar => at.numbers.getOrElse(v, fail(s"unbound $v"))
      case Const(Natural.NumberZero, _) => 0
      case Const(Peano.NumeralOne, _) => 1
      case App(Const(Peano.NumeralBit0, _), x) => value(x, at) * 2
      case App(Const(Peano.NumeralBit1, _), x) => value(x, at) * 2 + 1
      case App(Const(Natural.NumberSuccessor, _), x) => value(x, at) + 1
      case App(App(Const(Peano.Addition, _), x), y) => value(x, at) + value(y, at)
      case App(App(Const(Peano.Multiplication, _), x), y) => value(x, at) * value(y, at)
      case App(App(Const(Peano.Subtraction, _), x), y) => (value(x, at) - value(y, at)).max(0)
      case App(App(Const(Peano.Exponentiation, _), x), y) => value(x, at).pow(value(y, at).toInt)
      case App(App(Const(Modular.DivName, _), x), y) => value(x, at) / value(y, at)
      case App(App(Const(Modular.ModName, _), x), y) => value(x, at) % value(y, at)
      case App(App(Const(Peano.Choose, _), n), k) => choose(value(n, at).toInt, value(k, at).toInt)
      case App(App(Const(Peano.PartialSum, _), f), n) => (BigInt(0) until value(n, at)).map(function(f, at)).sum
      case App(f, x) if Term.typeOf(f) == Rows => function(f, at)(value(x, at))
      case other => fail(s"not a number the reading knows: $other")
    }

    private def function(f: Term, at: At): BigInt => BigInt = f match {
      case v: FVar => at.functions.getOrElse(v, fail(s"unbound $v"))
      case Abs(_, _) =>
        val x = Term.variable("reading", Numbers)
        val body = force(for {
          applied <- LogicError.lift(Term.app(f, x))
          reduced <- Conv.betaNormalise(applied)
          sides <- Term.destEq(reduced.conclusion).toRight(NotOfForm("an equation", reduced.conclusion))
        } yield sides._2)
        // The name is reused by a lambda inside this one, whose own binding then shadows it here.
        m => value(body, at.copy(numbers = at.numbers + (x -> m)))
      case other => fail(s"not a function the reading knows: $other")
    }

    private def holds(t: Term, at: At): Boolean = {
      val (variables, body) = force(Logic.stripForall(t))
      if (variables.nonEmpty) every(variables.toList, body, at)
      else
        logic.destConj(t).map { case (a, b) => holds(a, at) && holds(b, at) }
          .orElse(logic.destImp(t).map { case (a, b) => !holds(a, at) || holds(b, at) })
          .orElse(logic.destNot(t).map(!holds(_, at)))
          .orElse(Term.destEq(t).map { case (a, b) =>
            if (Term.typeOf(a) == Type.Bool) holds(a, at) == holds(b, at) else value(a, at) == value(b, at)
          })
          .getOrElse(t match {
            case App(App(Const(Peano.StrictOrder, _), x), y) => value(x, at) < value(y, at)
            case App(App(Const(Peano.NonStrictOrder, _), x), y) => value(x, at) <= value(y, at)
            case other => fail(s"not a proposition the reading knows: $other")
          })
    }

    /**
     * `body` at every value of `variables`. A name bound further out is bound again here only when
     * `body` does not mention the outer one, `Logic.stripForall` choosing names `body` leaves free.
     */
    private def every(variables: List[FVar], body: Term, at: At): Boolean = variables match {
      case Nil => holds(body, at)
      case x :: rest =>
        if (x.ty == Numbers) (0 until bound).forall(n => every(rest, body, at.copy(numbers = at.numbers + (x -> BigInt(n)))))
        else if (x.ty == Rows) rows.nonEmpty && rows.forall(f => every(rest, body, at.copy(functions = at.functions + (x -> f))))
        else fail(s"a quantifier over ${x.ty}")
    }
  }

  private def choose(n: Int, k: Int): BigInt =
    if (k > n) 0 else (1 to k).foldLeft(BigInt(1))((acc, i) => acc * (n - k + i) / i)

  /** The published statement read true and each of `controls`, a neighbour of it, read false. */
  private def reads(name: String, reading: Reading)(controls: String*): Unit = {
    withClue(s"$name: ")(reading(fact(name).conclusion) shouldBe true)
    controls.foreach(text => withClue(s"control for $name, $text: ")(reading(proposition(text)) shouldBe false))
  }

  /* ------------------------------------------------------------ parity and sums */

  "The parity lemmas" should "rest on choice, eta and infinity at most, and carry no hypothesis" in {
    Parity.Statements.map(_._1).foreach { name =>
      withClue(s"$name: ") {
        fact(name).hypotheses shouldBe empty
        complex.theory.axioms.toSet should contain allElementsOf Derivation.axiomsOf(fact(name))
        info(s"$name: ${Derivation.size(fact(name))} inferences")
      }
    }
  }

  they should "read true below 40, equal arguments among them, and their neighbours false" in {
    val reading = new Reading(40)
    reads("NUM_PARITY_ABS", reading)(
      // one of the two truncated differences alone, which is 0 for half the pairs
      "!a:num. !b:num. NUM_MOD (NUM_SUB a b) 2 = NUM_MOD (a + b) 2")
    reads("NUM_PARITY_ADD", reading)(
      // the sum of the parities is 2 for two odd numbers and is not a parity
      "!a:num. !b:num. NUM_MOD (a + b) 2 = NUM_MOD a 2 + NUM_MOD b 2")
    reads("NUM_PARITY_XOR", reading)(
      "!a:num. !b:num. (NUM_MOD (a + b) 2 = 1) = ((NUM_MOD a 2 = 1) = (NUM_MOD b 2 = 1))")
  }

  "The front peel of a sum" should "read true on four rows, the empty tail included, and its neighbours false" in {
    val rows = Vector[BigInt => BigInt](n => n, n => n * n + 3, _ => 1, n => if (n == 0) 7 else 0)
    val reading = new Reading(12, rows)
    reads("NUM_SUM_FRONT", reading)(
      // the last term in the place of the first
      "!f:num->num. !n:num. NUM_SUM f (SUC n) = f n + NUM_SUM (\\i:num. f (SUC i)) n",
      // the tail not moved
      "!f:num->num. !n:num. NUM_SUM f (SUC n) = f 0 + NUM_SUM f n")
    fact("NUM_SUM_FRONT").hypotheses shouldBe empty
    Derivation.axiomsOf(fact("NUM_SUM_FRONT")) shouldBe Derivation.axiomsOf(fact("NUM_SUM_SPLIT"))
  }

  "Agreement modulo a power of two" should "read as agreement of the bits below it, and as nothing one bit off" in {
    def bit(j: String, y: String): String = s"NUM_MOD (NUM_DIV $y (NUM_POW 2 $j)) 2 = 1"
    // Past `t = 5` the residue is the number itself, every number read being below 20.
    reads("NUM_MOD_POW_BITS", new Reading(20))(
      // one bit too many, which agreement modulo `2^t` does not give
      s"!t:num. !m:num. !n:num. (NUM_MOD m (NUM_POW 2 t) = NUM_MOD n (NUM_POW 2 t)) = (!j:num. j <= t ==> ((${bit("j", "m")}) = (${bit("j", "n")})))",
      // one bit too few to give agreement modulo `2^(t + 1)`
      s"!t:num. !m:num. !n:num. (NUM_MOD m (NUM_POW 2 (SUC t)) = NUM_MOD n (NUM_POW 2 (SUC t))) = (!j:num. j < t ==> ((${bit("j", "m")}) = (${bit("j", "n")})))")
  }

  "Lucas' theorem modulo 2" should "read true on the first 34 rows, and its neighbours false" in {
    def bit(j: String, y: String): String = s"NUM_MOD (NUM_DIV $y (NUM_POW 2 $j)) 2 = 1"
    val odd = "NUM_MOD (NUM_CHOOSE k m) 2 = 1"
    reads("LUCAS_TWO", new Reading(34))(
      // the inclusion the other way round
      s"!k:num. !m:num. ($odd) = (!j:num. (${bit("j", "k")}) ==> (${bit("j", "m")}))",
      // the low bit alone
      s"!k:num. !m:num. ($odd) = ((${bit("0", "m")}) ==> (${bit("0", "k")}))",
      // the binomial with its arguments exchanged
      s"!k:num. !m:num. (NUM_MOD (NUM_CHOOSE m k) 2 = 1) = (!j:num. (${bit("j", "m")}) ==> (${bit("j", "k")}))")
  }
}
