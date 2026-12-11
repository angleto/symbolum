package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*
import garden.xeno.symbolum.theories.Chain

/**
 * True claims about the order of the naturals, put to the tactic surface.
 *
 * == Where the claims come from ==
 *
 * Each is a **mutation of a library lemma**: the lemma named in the first column, with the operator
 * substitution in the second applied at the site it names (`@0` the first occurrence, `@all`
 * every one). A generator produced them at volume on 2026-12-09 by substituting one arithmetic or
 * order operator for another of the same type, a sampled screen discarded the ones it refuted, and
 * the survivors were sorted by the constants they mention. These are the ones that mention nothing
 * on `num` but `+`, `*`, `<`, `<=`, `SUC` and numerals. A survivor of a screen is a candidate and
 * not a truth, so every one here is **proved** below rather than assumed true; what the screen
 * contributed is that none of them is a claim somebody chose to make the procedure look good.
 *
 * Twelve more survivors were sorted into the same family and are not here. They mention
 * `f:num -> real` and `Sum`, and the sort put them on `num` because it read the binder's type for
 * the text `:real`, which `num -> real` does not contain. They are claims about the reals, and six
 * of them are false: evaluated on 2026-12-11 at closed instances, `f` constantly zero refutes the
 * one with a strict conclusion, and three other pairs of small functions refute five more. They
 * are not this procedure's question and some are not true, which is why they are absent rather than
 * pending.
 *
 * == What it measures, and what was seen failing ==
 *
 * Every claim but one is expected proved. At `0f903571`, before goals over `num` had an address,
 * **all of them** came back `Unsettled` from `Ask`, the conjunctive ones with "restate it as a goal
 * that holds; its propositional skeleton fails", which is advice to rewrite a true claim. With the
 * address and the disjunction, and before the denial of a comparison was read with its integrality
 * (`NumberSteps.refuted`), `NUM_ADD_LT_CANCEL` with `*` for `+` was the one still refused: its
 * denial over the reals leaves room between `m` and `m + 1`, and over the naturals it does not.
 * Both observations were made with this list through `Ask` on 2026-12-11.
 *
 * The one refused is named in [[Refused]] with why. It is a claim that is false over the
 * non-negative reals with the strict bound read as a gap of one, `k = 2, n = m = 1/2`, so no linear
 * argument over the images reaches it, and what it needs is that `n * k = 1` forces `n` to be a
 * whole number at least one, which is a case split on `n` this procedure does not make. When the
 * procedure learns it, this goes red and the entry moves.
 */
class NaturalLinearCorpusSpec extends AnyFlatSpec with Matchers {

  private def force[A](result: Either[?, A]): A =
    result.fold(error => fail(s"expected success, got $error"), identity)

  /** (lemma mutated, the substitution and its site, the claim). */
  private val Corpus: Vector[(String, String, String)] = Vector(
    ("NUM_MUL_POSITIVE", "NUM_MUL->NUM_ADD@0", "!n:num. !m:num. 0 < n ==> 0 < m ==> 0 < n + m"),
    ("NUM_LE_TOTAL", "NUM_LE->NUM_LT@0", "!n:num. !m:num. n < m \\/ m <= n"),
    ("NUM_LE_TOTAL", "NUM_LE->NUM_LT@1", "!n:num. !m:num. n <= m \\/ m < n"),
    ("NUM_ADD_LE_BOTH", "NUM_LE->NUM_LT@all", "!n:num. !m:num. !k:num. !i:num. n < m /\\ k < i ==> n + k < m + i"),
    ("NUM_ADD_LE_BOTH", "NUM_LE->NUM_LT@0", "!n:num. !m:num. !k:num. !i:num. n < m /\\ k <= i ==> n + k <= m + i"),
    ("NUM_ADD_LE_BOTH", "NUM_LE->NUM_LT@1", "!n:num. !m:num. !k:num. !i:num. n <= m /\\ k < i ==> n + k <= m + i"),
    ("NUM_ADD_LE_BOTH", "NUM_ADD->NUM_MUL@all", "!n:num. !m:num. !k:num. !i:num. n <= m /\\ k <= i ==> n * k <= m * i"),
    ("NUM_ADD_LE_CANCEL", "NUM_LE->NUM_LT@0", "!n:num. !m:num. !k:num. n + m < n + k ==> m <= k"),
    ("NUM_LT_SUC_CASES", "NUM_LT->NUM_LE@1", "!n:num. !m:num. m < SUC n ==> m <= n \\/ m = n"),
    ("NUM_POW_POSITIVE", "NUM_POW->NUM_ADD@0", "!n:num. !m:num. 0 < n ==> 0 < n + m"),
    ("NUM_LE_LT_TRANS", "NUM_LT->NUM_LE@1", "!n:num. !m:num. !k:num. n <= m /\\ m < k ==> n <= k"),
    ("NUM_LT_TRANS", "NUM_LT->NUM_LE@2", "!n:num. !m:num. !k:num. n < m /\\ m < k ==> n <= k"),
    ("NUM_MUL_CANCEL_LEFT", "NUM_MUL->NUM_ADD@all", "!n:num. !m:num. !k:num. 0 < n ==> n + m = n + k ==> m = k"),
    ("NUM_LT_LE_TRANS", "NUM_LT->NUM_LE@1", "!n:num. !m:num. !k:num. n < m /\\ m <= k ==> n <= k"),
    ("NUM_LE_DOUBLE_SUB", "NUM_SUB->NUM_ADD@0", "!n:num. !m:num. m <= n ==> n <= n + n + m"),
    ("NUM_LT_TOTAL", "NUM_LT->NUM_LE@all", "!n:num. !m:num. n <= m \\/ n = m \\/ m <= n"),
    ("NUM_LT_TOTAL", "NUM_LT->NUM_LE@0", "!n:num. !m:num. n <= m \\/ n = m \\/ m < n"),
    ("NUM_LT_TOTAL", "NUM_LT->NUM_LE@1", "!n:num. !m:num. n < m \\/ n = m \\/ m <= n"),
    ("NUM_ADD_LT_CANCEL", "NUM_ADD->NUM_MUL@all", "!n:num. !m:num. !k:num. n * m < n * k ==> m < k"),
    ("NUM_DIVIDES_TRANS", "NUM_DIVIDES->NUM_LE@all", "!n:num. !m:num. !k:num. n <= m ==> m <= k ==> n <= k"),
    ("NUM_DIVIDES_TRANS", "NUM_DIVIDES->NUM_LT@all", "!n:num. !m:num. !k:num. n < m ==> m < k ==> n < k"),
    ("NUM_DIVIDES_LE", "NUM_DIVIDES->NUM_LT@0", "!n:num. !m:num. n < m ==> n <= m \\/ m = 0"),
    ("NUM_DIVIDES_ADD", "NUM_DIVIDES->NUM_LE@all", "!n:num. !m:num. !k:num. n <= m /\\ n <= k ==> n <= m + k"),
    ("NUM_DIVIDES_ADD", "NUM_DIVIDES->NUM_LT@all", "!n:num. !m:num. !k:num. n < m /\\ n < k ==> n < m + k"),
    ("NUM_GCD_MUL", "NUM_GCD->NUM_ADD@all", "!n:num. !m:num. !k:num. 0 < k ==> n + k = SUC 0 ==> m + k = SUC 0 ==> n * m + k = SUC 0"),
    ("NUM_GCD_MUL", "NUM_GCD->NUM_MUL@all", "!n:num. !m:num. !k:num. 0 < k ==> n * k = SUC 0 ==> m * k = SUC 0 ==> n * m * k = SUC 0"),
    ("NUM_LT_POW", "NUM_POW->NUM_ADD@0", "!n:num. !m:num. SUC 0 < n ==> m < n + m")
  )

  /** The entries expected refused, by (lemma, substitution), with the reason in the class comment. */
  private val Refused: Set[(String, String)] = Set(("NUM_GCD_MUL", "NUM_GCD->NUM_MUL@all"))

  private lazy val prover: Prove = force(Prove.construct(Chain.standard))

  "Every lemma a claim is a mutation of" should "be in the library, so the source column resolves" in {
    val held = garden.xeno.symbolum.theories.Library.of(Chain.standard).entries.map(_.name).toSet
    Corpus.map(_._1).distinct.filterNot(held) shouldBe empty
  }

  "The linear claims over the naturals" should "be addressed to the arithmetic over the naturals" in {
    Corpus.foreach { case (lemma, mutation, claim) =>
      withClue(s"$lemma $mutation: ") {
        prover.addressOf(force(prover.reals.proposition(claim))) shouldBe Prove.Address.Naturals
      }
    }
  }

  it should "be proved by the tactic surface, every one but the one named refused" in {
    val outcomes = Corpus.map { case (lemma, mutation, claim) =>
      val goal = force(prover.reals.proposition(claim))
      ((lemma, mutation), goal, prover(goal))
    }

    outcomes.foreach { case (key, goal, outcome) =>
      if (!Refused(key))
        withClue(s"${key._1} ${key._2}: ") {
          val theorem = force(outcome).theorem
          theorem.conclusion shouldBe goal
          theorem.hypotheses shouldBe empty
        }
    }

    // Both directions, so that a claim this procedure learns goes red here rather than staying in a
    // list of refusals it no longer earns.
    outcomes.collect { case (key, _, Left(_)) => key }.toSet shouldBe Refused
    info(s"${outcomes.count(_._3.isRight)} of ${outcomes.size} proved")
  }

  it should "cost the three axioms the reals are built on, and no statement about a number" in {
    // The route is the reals', so the price is the reals': choice, eta and infinity, which every
    // development over the reals is already charged. A claim here that came back at more would be
    // resting on something asserted about its subject.
    val (_, _, claim) = Corpus.head
    val theorem = force(prover(force(prover.reals.proposition(claim)))).theorem
    Derivation.axiomsOf(theorem).size shouldBe 3
  }
}
