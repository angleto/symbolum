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

  /** What a refusal says, in the notation of the chain. */
  private def refusal(goal: String): String =
    procedure.prove(claim(goal)) match {
      case Right(theorem) => fail(s"$goal was proved, and is here because it is refused: ${theorem.conclusion}")
      case Left(error) => error.render(chain.widest.show)
    }

  /** The sentence only a goal the fragment decides as it is written may be refused with. */
  private val Decided = "decided rather than merely unproved"

  /**
   * True claims it refuses, each out of its reach for a reason of its own, and what the refusal has
   * to say. The variables are free, so that they print under the names written here.
   *
   * Seen failing on 2026-12-24 at `f30553a3`, all five with the sentence in [[Decided]].
   */
  private val TrueAndRefused: Vector[(String, List[String])] = Vector(
    // a power is a term nothing here interprets, and the premise is a denied equation
    "~(x = 0) ==> ~(NUM_POW x n = 0)" -> List("~(NUM_POW x n = 0)", "NUM_POW x n as unknowns", "left out ~(x = 0)"),
    // true by congruence: the unknowns are the premise's, and the conclusion holds none
    "(f:num -> num) x < f y ==> ~(x = y)" -> List("~(x = y)", "f x, f y as unknowns"),
    // true by parity: nothing is left out and nothing is uninterpreted, and over the reals it is false
    "~(2 * (x:num) = 2 * y + 1)" -> List("~(2 * x = 2 * y + 1)", "real numbers"),
    // the same with the equation a premise, so that the conclusion alone is closed
    "2 * (x:num) = 2 * y + 1 ==> (1:num) < 0" -> List("1 < 0", "real numbers"),
    // no variable at all: the first half holds, and its denial is not one the search is given
    "((0:num) = 0 /\\ (1:num) = 1) \\/ (1:num) < 0" -> List("left out ~(0 = 0 /\\ 1 = 1)")
  )

  /**
   * True claims about numerals or naturals whose premises, or whose terms, hold a quotient of the reals.
   * `Complex.conclude` hands `Linarith` a variable in place of each, and the refusal has to say the
   * quotient was an unknown and to name it as it is written here.
   *
   * Seen failing on 2026-12-25 at `60c180c8`: every one but the ninth was called decided, and the
   * ninth was told of a `q` it does not hold.
   */
  private val TrueWithQuotients: Vector[(String, List[String])] = Vector(
    // the reciprocal of a positive number is positive, and of a negative one negative
    "1 / (a:real) < 0 ==> 0 < a ==> (1:num) = 2" -> List("gives 1 = 2", "1 / a as unknowns"),
    "0 < 1 / (a:real) ==> a < 0 ==> (1:num) = 2" -> List("gives 1 = 2", "1 / a as unknowns"),
    "(a:real) / 2 < 0 ==> 0 < a ==> (1:num) = 2" -> List("gives 1 = 2", "a / 2 as unknowns"),
    // the inverse of zero is zero
    "(a:real) = a / 0 ==> 0 < a ==> (1:num) < 0" -> List("gives 1 < 0", "a / 0 as unknowns"),
    "(a:real) = a / b ==> b = 0 ==> 0 < a ==> (1:num) < 0" -> List("gives 1 < 0", "a / b as unknowns"),
    "(a:real) / 0 = 1 ==> (1:num) < 0" -> List("gives 1 < 0", "a / 0 as unknowns"),
    "0 < (a:real) / 0 ==> (1:num) < 0" -> List("gives 1 < 0", "a / 0 as unknowns"),
    "(a:real) = inv 0 ==> 0 < a ==> (1:num) < 0" -> List("gives 1 < 0", "inv 0 as unknowns"),
    // a product holding a quotient, past the degree the premises multiplied reach
    "0 < (a:real) / b ==> a / b * c * c * c < 0 ==> 0 < c ==> (x:num) < y" -> List("gives x < y", "a / b", "as unknowns"),
    // congruence, with the quotient inside a natural: the image of a natural can hold one
    "1 / (a:real) = 1 / b ==> (f:real -> num) (1 / a) = f (1 / b)" ->
      List("gives f (1 / a) = f (1 / b)", "f (1 / a)", "f (1 / b)", "1 / a", "1 / b", "real numbers"),
    // a variable of the claim's own under the name the replacement would take
    "1 / (q:real) < 0 ==> 0 < q ==> (1:num) = 2" -> List("gives 1 = 2", "1 / q as unknowns")
  )

  it should "count a quotient it was given as a variable among what it did not read, and name it as written" in {
    val said = TrueWithQuotients.map { case (text, parts) => (text, parts, refusal(text)) }
    said.collect { case (text, _, message) if message.contains(Decided) => text } shouldBe empty
    // The variable put in its place is called `q`, or `q1` where the claim has one of its own.
    val letters = "\\bq[0-9]*\\b".r
    said.collect { case (text, _, message) if letters.findAllIn(message).toSet.exists(q => !letters.findAllIn(text).contains(q)) =>
      text
    } shouldBe empty
    said.foreach { case (text, parts, message) =>
      withClue(s"$text: $message: ") {
        parts.foreach(part => message should include(part))
        message should include("decides nothing about the claim")
        message should not include "real_of_num"
      }
    }
  }

  it should "never call a claim decided that it did not read as it was written" in {
    val said = TrueAndRefused.map { case (text, parts) => (text, parts, refusal(text)) }
    // The whole list at once, for the reason the first test gives.
    said.collect { case (text, _, message) if message.contains(Decided) => text } shouldBe empty
    said.foreach { case (text, parts, message) =>
      withClue(s"$text: $message: ") {
        parts.foreach(part => message should include(part))
        message should include("decides nothing about the claim")
        // the image of the goal over the reals is the procedure's and not the reader's
        message should not include "real_of_num"
      }
    }
  }

  it should "say what it left out whatever the search ended in, and not only where it finished" in {
    // A product past the degree the premises multiplied reach: another refusal, the same premise unread.
    val message = refusal("~((x:num) = 0) ==> 0 < x * x * x * x")
    message should include("left out ~(x = 0)")
    message should not include "real_of_num"
  }

  it should "speak of the whole disjunction where the half it stopped at is itself a conjunction" in {
    // `y < x` alone is not what was asked for: it is owed only where `x < y` fails. Seen failing on
    // 2026-12-24, when the refusal named `y < x`.
    refusal("(x:num) < y \\/ (y < x /\\ x < 5)") should include("gives x < y \\/ y < x /\\ x < 5")
  }

  it should "still call a claim with no number unknown decided, since over numerals nothing is lost" in {
    refusal("(1:num) < 0") should include(Decided)
    refusal("(0:num) < 1 ==> (3:num) <= 2") should include(Decided)
    // Premises over the reals, linear over their variables: the search read them whole, so a claim that
    // is false has to go on being called decided, or never saying it would pass the two tests above.
    refusal("(a:real) < b ==> b < c ==> (1:num) < 0") should include(Decided)
    refusal("(a:real) = 2 * b + 1 ==> (1:num) = 2") should include(Decided)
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
