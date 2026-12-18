package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * What `ComplexKit.derive` does with a table of lemmas, asked without building the chain: the
 * table is a vector of names and steps and nothing in it needs a theory.
 */
class ComplexKitSpec extends AnyFlatSpec with Matchers {

  private val fact = Kernel.refl(Term.variable("x", Type.Bool))

  "Deriving a table of lemmas" should "say which lemma failed, and only that one" in {
    // Seen failing on 2026-12-18 against `derive` before `Located`, which returned the step's
    // refusal bare: a failure in Terras' theorem reached its author as "the type of the operator +
    // is not determined" with six lemmas to choose from. `tools/verify/perturb-located-failure.sh`
    // takes the place off again and watches this go red.
    val refused = TypeError("the type of the operator + is not determined")
    val order: Vector[(String, Unit => Either[LogicError, Kernel.Thm])] = Vector(
      "FIRST" -> (_ => Right(fact)),
      "SECOND" -> (_ => Left(refused)),
      "THIRD" -> (_ => Right(fact))
    )
    ComplexKit.derive(order, Vector("FIRST" -> "", "THIRD" -> ""), Map.empty)(_ => ()) shouldBe
      Left(Located(Located.Place.Lemma("SECOND"), refused))
  }

  it should "publish what it proved when nothing failed" in {
    // The control for the case above: a table whose steps all succeed comes back whole, so the
    // refusal there is the failing step's and not something `derive` does to every table.
    val order: Vector[(String, Unit => Either[LogicError, Kernel.Thm])] =
      Vector("FIRST" -> (_ => Right(fact)), "SECOND" -> (_ => Right(fact)))
    ComplexKit.derive(order, Vector("SECOND" -> ""), Map.empty)(_ => ()) shouldBe Right(Map("SECOND" -> fact))
  }
}
