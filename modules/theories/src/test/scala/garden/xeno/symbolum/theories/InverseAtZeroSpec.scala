package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * What the constructed reals say about `inv 0`, which the sixteen never did, and where it is
 * published.
 *
 * While the sixteen were asserted, `inv 0` was a real nothing constrained: `MUL_INVERSE` holds
 * only away from zero and no other statement mentions `inv`. Since `docs/adr/0053` `inv` is
 * defined as `CUT_INV`, which is zero at zero by its definition, and `Cut` proves
 * `CUT_INV_ZERO`. Since `docs/adr/0095` the reals publish it as `REAL_INV_ZERO`, a fact beside the
 * sixteen and not one of them, so what a report reads as the interface does not move.
 *
 * Written first by the verification of the card that constructed the reals, when the fact was
 * derived here because nothing published it; the derivation now lives in `Real.construct`, and
 * what this file measures is what the published fact rests on and where the library files it.
 */
class InverseAtZeroSpec extends AnyFlatSpec with Matchers {

  private def force[E, T](result: Either[E, T]): T =
    result.fold(error => fail(error.toString), identity)

  private val reals = Real.standard

  private def inverseAtZero: Kernel.Thm = force(reals.fact(Real.InverseAtZero))

  "The constructed reals" should "prove inv 0 = 0 with nothing assumed" in {
    inverseAtZero.hypotheses shouldBe empty
    reals.show(inverseAtZero.conclusion) shouldBe "inv 0 = 0"
  }

  it should "rest that on the foundation's three and on none of the sixteen" in {
    val foundation = reals.theory.axioms.toSet
    Derivation.axiomsOf(inverseAtZero).diff(foundation) shouldBe empty
    // The positive control: an instrument that saw no axiom anywhere would pass the line above.
    Derivation.axiomsOf(inverseAtZero) should not be empty
    Real.spent(inverseAtZero).intersect(Real.sixteen) shouldBe empty
  }

  it should "be a theorem the sixteen do not publish, which is what the ADR records" in {
    val sixteen = Real.Laws.map { case (name, _) => force(reals.law(name)).conclusion }
    sixteen should not contain inverseAtZero.conclusion
  }

  "The library" should "file REAL_INV_ZERO beside the sixteen and keep the interface the sixteen" in {
    val library = Library.of(Chain.standard)
    val filed = library.entries.filter(_.name == Real.InverseAtZero)
    filed.map(_.development) shouldBe Vector(Library.RealsConstructed)
    filed.map(_.theorem.conclusion) shouldBe Vector(inverseAtZero.conclusion)
    // The interface is the sixteen and nothing else, so an empty one, which would also not
    // contain the fact, fails here first.
    library.interface shouldBe Real.sixteen
    library.interface should not contain inverseAtZero.conclusion
  }

  "RING on a zero denominator" should "be recorded with the standing it answers, now that the value is fixed" in {
    // Measured rather than asserted: `FieldSpec` pins that `x / 0 = 0` is refused, and the refusal's
    // standing says whether a caller is told the question is settled. The claim is a theorem of the
    // chain since the reals were constructed, so a `Decided` standing here reads as a decision
    // against a true statement unless it is read as being about the ring fragment only.
    Ring.standard.prove("!x:real. x / 0 = 0") match {
      case Right(theorem) => info(s"proved: ${reals.show(theorem.conclusion)}")
      case Left(error)    => info(s"refused, ${error.standing}: ${error.message}")
    }
    Ring.standard.prove("inv (0:real) = 0") match {
      case Right(theorem) => info(s"proved: ${reals.show(theorem.conclusion)}")
      case Left(error)    => info(s"refused, ${error.standing}: ${error.message}")
    }
    succeed
  }
}
