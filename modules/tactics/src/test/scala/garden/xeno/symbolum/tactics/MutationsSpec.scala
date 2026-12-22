package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.theories.{Chain, Library}

/**
 * The library's operator mutations, and what the model in front of the prover makes of them.
 *
 * The population is what `docs/adr/0088` was measured on and what it is measured on again: how many
 * of the claims a generator makes the screen cannot read at all.
 */
class MutationsSpec extends AnyFlatSpec with Matchers {

  private lazy val chain = Chain.standard
  private lazy val library = Library.of(chain)
  private lazy val mutants = Mutations.of(library, chain.widest.theory)

  private def claim(text: String): Term =
    chain.widest.proposition(text).fold(error => fail(s"could not read $text: ${error.message}"), identity)

  "The mutations of a lemma" should "be one per site and one for all of them, at every operator of the row" in {
    // Every one `ADD_SYM` makes, whichever lemma it is kept under: `x * y = y + x` is a mutation of
    // the law of multiplication as well, and each claim is kept once.
    val from = mutants.map(_.claim).toSet
    from should contain(claim("!x:real. !y:real. x * y = y * x"))
    from should contain(claim("!x:real. !y:real. x * y = y + x"))
    from should contain(claim("!x:real. !y:real. x + y = y * x"))
    mutants.filter(_.from == "ADD_SYM").map(_.claim) should not contain claim("!x:real. !y:real. x + y = y + x")
  }

  it should "reach under a binder, which the four swaps of `Propose` do not" in {
    val sums = mutants.filter(_.from == "SUM_ADD").map(_.claim)
    sums should contain(claim("!f:num -> real. !g:num -> real. !n:num. Sum (\\i:num. f i * g i) n = Sum f n + Sum g n"))
  }

  "The screen" should "refute no mutation that restates a lemma, and read its share of the rest" in {
    val refutation = Refutation.over(chain)
    def asked(of: Vector[Mutations.Mutant]) =
      Parallel.map(of)(mutant => mutant -> refutation.counterexample(Vector.empty, mutant.claim))

    // A mutation that states another lemma is a theorem, so all of them are a second guard over the
    // model, on statements nobody chose for it.
    val held = library.entries.map(_.theorem.conclusion).toSet
    val restated = mutants.filter(mutant => held.contains(mutant.claim))
    restated should not be empty
    asked(restated)
      .collect { case (mutant, _: Refutation.Found | _: Refutation.Solved) => mutant.from } shouldBe empty

    // Evenly spaced over the library's order rather than all of them, which take minutes: the share
    // is what is asserted, and a share does not need the whole. `docs/adr/0100` has the whole.
    val outcomes = asked(Mutations.spaced(mutants, Sample))
    val read = outcomes.count { case (_, outcome) => !outcome.isInstanceOf[Refutation.NeverAsked] }
    info(s"$Sample of ${mutants.size} mutations: " +
      outcomes.groupBy(_._2.getClass.getSimpleName).view.mapValues(_.size).toVector.sorted.mkString(" "))
    read.toDouble / outcomes.size should be >= ReadFloor
  }

  private val Sample: Int = 1000

  /** The share of the sample the model has to answer, a little under what `docs/adr/0100` measured. */
  private val ReadFloor: Double = 0.30
}
