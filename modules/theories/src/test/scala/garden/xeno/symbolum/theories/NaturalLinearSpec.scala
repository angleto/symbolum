package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * What the linear procedure over the naturals does with a denied equation, asked of it directly.
 *
 * `~(a = b)` is no single comparison, and until 2026-12-22 the procedure read none: among the facts
 * it was refused as not being "a comparison of naturals", and `x < 2 ==> x = 0 \/ x = 1` was refused
 * because the case split on `x = 0` dropped the denial it had just made. It is now read as
 * `a < b \/ b < a`, one order at a time, and only where the procedure refused without it.
 *
 * Every claim in [[Refused]] is false, with the point that refutes it beside it, and each is a
 * neighbour of a proved one, so a procedure that closed the case split without spending the denial
 * correctly would prove it.
 *
 * `NaturalLinearCorpusSpec`, in the tactics module, is the other half: what the tactic surface
 * proves through this procedure, on claims nobody chose.
 */
class NaturalLinearSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val chain = Chain.standard
  private lazy val procedure = force(NaturalLinear.of(chain))
  private def claim(text: String): Term = force(chain.decision.kit.prop(text))

  private val Proved: Vector[String] = Vector(
    // the two that asked for it, the second at the bound the library publishes
    "!x:num. x < 2 ==> x = 0 \\/ x = 1",
    "!x:num. NUM_MOD x 2 < 2 ==> NUM_MOD x 2 = 0 \\/ NUM_MOD x 2 = 1",
    // more points, in an order that is not the numbers'
    "!x:num. x < 5 ==> x = 0 \\/ x = 1 \\/ x = 2 \\/ x = 3 \\/ x = 4",
    "!x:num. x < 4 ==> x = 2 \\/ x = 0 \\/ x = 3 \\/ x = 1",
    // an equation between two unknowns, where neither order is contradictory
    "!x:num. !y:num. x = y \\/ x < y \\/ y < x",
    // a denied equation that is a hypothesis, alone, twice, and inside a conjunction
    "!x:num. ~(x = 0) ==> 0 < x",
    "!x:num. ~(x = 0) ==> ~(x = 1) ==> 2 <= x",
    "!x:num. !y:num. x <= y /\\ ~(x = y) ==> x < y",
    "!x:num. !y:num. ~(x = y) /\\ x < 2 /\\ y < 2 ==> x + y = 1",
    // the conclusion a conjunction, one half of which needs the split
    "!x:num. x < 2 ==> x <= 1 /\\ (x = 0 \\/ x = 1)",
    // a denied equation beside a denied conclusion, and a hypothesis that is contradictory
    "!x:num. ~(x = 0) ==> ~(x < 1)",
    "!x:num. ~(x = x) ==> (1:num) < 0"
  )

  /** (a false claim, the values of its variables that refute it). */
  private val Refused: Vector[(String, List[Int])] = Vector(
    "!x:num. x < 3 ==> x = 0 \\/ x = 1" -> List(2),
    "!x:num. x < 5 ==> x = 0 \\/ x = 1 \\/ x = 3 \\/ x = 4" -> List(2),
    "!x:num. x < 2 ==> x = 1 \\/ x = 2" -> List(0),
    "!x:num. ~(x = 1) ==> 0 < x" -> List(0),
    "!x:num. !y:num. ~(x = y) ==> x < y" -> List(1, 0),
    "!x:num. !y:num. ~(x = y) /\\ x < 3 /\\ y < 3 ==> x + y = 1" -> List(2, 0)
  )

  "The linear procedure over the naturals" should "spend a denied equation one order at a time" in {
    val outcomes = Proved.map(text => (text, procedure.prove(claim(text))))
    // The whole list at once, so that a run with the split taken out names every claim that needed it.
    outcomes.collect { case (text, Left(_)) => text } shouldBe empty
    outcomes.foreach { case (text, outcome) =>
      withClue(s"$text: ") {
        val theorem = force(outcome)
        theorem.conclusion shouldBe claim(text)
        theorem.hypotheses shouldBe empty
        // Choice, eta and infinity, which every development over the reals is charged.
        chain.complex.theory.axioms.toSet should contain allElementsOf Derivation.axiomsOf(theorem)
      }
    }
  }

  it should "refuse the false neighbours of what it proves, by name" in {
    Refused.foreach { case (text, _) =>
      withClue(s"$text: ") {
        procedure.prove(claim(text)) match {
          case Right(theorem) => fail(s"proved a false claim: ${theorem.conclusion}")
          case Left(refusal) => refusal.message should not be empty
        }
      }
    }
  }

  it should "be right to refuse them: at the point beside each, the premises are theorems and every alternative is denied" in {
    val logic = chain.decision.kit.logic
    def antecedents(t: Term): (List[Term], Term) =
      logic.destImp(t).map { case (a, rest) => val (more, end) = antecedents(rest); (a :: more, end) }.getOrElse((Nil, t))
    def alternatives(t: Term): List[Term] = logic.destDisj(t).map { case (l, r) => l :: alternatives(r) }.getOrElse(List(t))
    Refused.foreach { case (text, point) =>
      withClue(s"$text at ${point.mkString(", ")}: ") {
        val values = point.map(n => force(chain.decision.kit.nm(n.toString)))
        val instance = force(logic.rules.specAll(force(LogicError.lift(Kernel.assume(claim(text)))), values)).conclusion
        val (premises, conclusion) = antecedents(instance)
        premises.foreach(p => force(procedure.prove(p)).hypotheses shouldBe empty)
        alternatives(conclusion).foreach(a => force(procedure.prove(force(logic.mkNot(a)))).hypotheses shouldBe empty)
      }
    }
  }

  it should "keep a hypothesis it was given and add none" in {
    val apart = force(LogicError.lift(Kernel.assume(claim("~((x:num) = 0)"))))
    val theorem = force(procedure(Seq(apart), claim("0 < (x:num)")))
    theorem.hypotheses.toSet shouldBe Set(apart.conclusion)
  }

  it should "stop at its bound and say which, where the orders to try are more than it allows" in {
    // Six numbers below five, pairwise distinct: contradictory by the pigeonhole principle, which
    // linear arithmetic reaches only by ordering all six, and that is far past the bound.
    val names = Vector("a", "b", "c", "d", "e", "f")
    val bounds = names.map(n => s"$n < 5")
    val apart = names.combinations(2).map(p => s"~(${p(0)} = ${p(1)})")
    val text = names.map(n => s"!$n:num. ").mkString + (bounds ++ apart).mkString(" /\\ ") + " ==> (1:num) < 0"
    procedure.prove(claim(text)) match {
      case Left(BoundReached(limit, reached, allowed, _)) =>
        limit shouldBe NumberSteps.BudgetName
        reached should be > allowed
        allowed shouldBe NumberSteps.Budget
      case other => fail(s"expected the bound to be named, got $other")
    }
  }
}
