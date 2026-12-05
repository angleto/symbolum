package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * Whether the readings a generator takes in parallel are the readings it would take one at a time.
 *
 * `Propose.readings` puts the claims it has not read yet to the novelty scale on several threads,
 * and every corpus pass reads through it, so a reading that depended on which thread took it, or
 * on what another thread was proving at the same moment, would change what those passes report
 * and nothing else would notice. The argument that it cannot is `Parallel`'s: the scale holds no
 * state between questions, every term is interned in a concurrent table, the solver is built per
 * call, no procedure reads a clock. This file is the measurement of that argument rather than the
 * argument; until it existed, the measurement was a probe that was not kept.
 *
 * == The sample, and what chose its size ==
 *
 * `Sample` distinct claims taken at even steps across every proposal the standard generator yields,
 * so that they come from lemmas all over the library rather than from the first development. Each
 * is read twice, by two generators that share nothing but the chain: one at one thread, one at
 * eight. Measured on 2026-12-04 on an 8-core machine under a load average of 50 to 60, other
 * sessions' work: 76 s for the sequential pass and 35 s for the parallel one, so the sample is
 * what keeps this file under two minutes beside a chain the fork builds anyway. The probe it
 * replaces read 120 claims and found no difference among them.
 *
 * == What would make it vacuous ==
 *
 * Two passes that both refused every claim agree perfectly and say nothing, so the readings are
 * asserted to be there and to differ among themselves before they are compared. That the pass at
 * eight threads did leave the caller's thread is `ParallelSpec`'s first test, which is about the
 * map this pass goes through.
 */
class ReadingsSpec extends AnyFlatSpec with Matchers {

  private val Sample = 32

  // The standard generator's scale, library and logic, and a memory of readings of its own: the
  // memory is per generator, so neither pass can read the other's answers or those of a suite that
  // ran before this one in the fork.
  private def fresh: Propose = {
    val standard = Propose.standard
    Propose(standard.novelty, standard.library, standard.logic)
  }

  private lazy val sample: Vector[Propose.Proposal] = {
    val distinct = Propose.standard.proposals.distinctBy(_.claim)
    val step = distinct.size / Sample
    Vector.tabulate(Sample)(i => distinct(i * step))
  }

  private lazy val sequential = fresh.readings(sample, threads = 1).map(_.reading)
  private lazy val parallel = fresh.readings(sample, threads = 8).map(_.reading)

  "A sample of the standard generator's claims" should "be as large as it says and all distinct" in {
    sample.map(_.claim).distinct should have size Sample.toLong
  }

  it should "be read, mostly, and read as more than one standing" in {
    sequential.count(_.isDefined) should be > Sample / 2
    sequential.flatten.map(_.standing).distinct.size should be > 1
  }

  "Its readings at eight threads" should "be its readings at one, claim by claim" in {
    val differing = sample.indices.filter(i => sequential(i) != parallel(i))
    withClue(differing.map(i => sample(i).claim).mkString("differ on: ", "; ", "")) {
      differing shouldBe empty
    }
  }
}
