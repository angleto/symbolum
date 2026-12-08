package garden.xeno.symbolum.logic

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*

/**
 * `Congruence` asked directly, with the propositional procedure as its skeleton, so each case
 * reaches the completion it is about rather than whichever route `auto` takes first.
 *
 * The terms are functions on `bool` because the classical theory has no other type, and an
 * equation between propositions is one `Congruence` leaves to the skeleton by design. What each
 * case is for is the shape of its equations: one whose smaller side was written on the left, so
 * completion has to turn it; one said twice, so completion has to drop it once it reads `s = s`;
 * and two that chain, so a pass that changes the system is followed by another.
 */
class CongruenceSpec extends AnyFlatSpec with Matchers {
  private val classical = Classical.standard
  private val propositional = Propositional(classical)
  private val congruence = Congruence(classical.logic, propositional.prove)

  private def read(text: String): Term =
    Parser.proposition(classical.theory, classical.notation, text).fold(error => fail(s"unread: $error"), identity)

  private def proves(text: String): Unit = {
    val goal = read(text)
    val theorem = congruence.prove(goal).fold(error => fail(s"refused: $error"), identity)
    theorem.conclusion shouldBe goal
    theorem.hypotheses shouldBe empty
  }

  "Completion" should "turn an equation whose smaller side was written on the left, and rewrite toward it" in {
    proves("!a:bool->bool. !f:(bool->bool)->(bool->bool). a = f (f a) ==> f (f (f (f a))) = a")
  }

  it should "drop an equation the others make trivial, and still prove with what is left" in {
    proves("!a:bool->bool. !b:bool->bool. !p:(bool->bool)->bool. a = b ==> b = a ==> p a ==> p b")
  }

  it should "rewrite equations with each other until the system settles" in {
    proves("!a:bool->bool. !b:bool->bool. !c:bool->bool. !f:(bool->bool)->bool. a = b /\\ b = c ==> f c = f a")
  }

  "Congruence" should "refuse a goal with no equation between terms among its premises" in {
    congruence.prove(read("!p:bool. p ==> p")).isLeft shouldBe true
  }

  it should "refuse where the equations do not give the conclusion, which is the skeleton's refusal" in {
    congruence.prove(read("!a:bool->bool. !b:bool->bool. !f:(bool->bool)->bool. f a = f b ==> a = b")).isLeft shouldBe true
  }
}
