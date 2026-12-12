package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.Logic
import garden.xeno.symbolum.theories.{Chain, Library}

/**
 * False claims put to the refutation search at its default count, which is what the screen spends.
 *
 * == Where the claims come from ==
 *
 * Each is a **mutation of a library lemma**: the lemma named in the first column, with the operator
 * substitution in the second applied at the site it names (`@0` the first occurrence, `@all`
 * every one). A generator produced them at volume on 2026-12-09, a classification put each survivor
 * of the screen to a search twenty times as long and to a grid out to a thousand, and these are the
 * ones it found false, each with a witness a reader can check by hand. Being found false by a
 * longer search is what makes them a measurement of the shorter one: every claim here is false, so
 * every one the default search lets through is a claim the screen hands the prover for nothing.
 *
 * == What it measures, and what was seen failing ==
 *
 * At `9485f502`, **none** of them came back refuted at the default hundred points. Thirty-one
 * came back `PremisesNeverHeld`, since their premises carry an equation between naturals that
 * independent points almost never satisfy, and most of the rest `Survived` at two to nineteen
 * points, which is how many of the hundred their premises held at. Six are false only outside
 * `[-3, 3]`, the box the near points are drawn from: the two periodic ones past `2 * pi` and the
 * four Taylor bounds with a capped power past `5.06` at the nearest. What changed is in
 * `Refutation.Draws` and in the wide scale, and the measurement is recorded there.
 *
 * The ones still not refuted are named in [[NotReached]], and all six quantify over two functions
 * `num -> real`: their witnesses sit on sets no sampled function lands on, the zero function or a
 * function that drops by a factor of a thousand in one step, and reaching them needs a solver over
 * the applications rather than more points. When the search learns it, this goes red and the entries
 * move.
 *
 * One claim the classification called false is **true**, and is kept apart as a guard rather than
 * dropped: `0 < x ==> 1 - x * x / 2 < cos x` holds at every positive `x`, since the difference
 * vanishes at nought with derivative `x - sin x`, positive past it. It was "refuted" at
 * `x = 0.00995`, where the difference is about 4e-10 and inside the tolerance the model compares
 * reals within, so `<` came out false. A search that reported that point would be reporting its
 * own rounding. `Evaluate.unbanded` is what keeps it from doing so, and this test is **not** what
 * guards that: the default search never draws `0.00995`, and with the check removed this stays
 * green, measured by `tools/verify/perturb-refutation-scale.sh`. The library guard in
 * `RefutationSpec` is what goes red.
 */
class RefutationCorpusSpec extends AnyFlatSpec with Matchers {

  private lazy val chain = Chain.standard
  private lazy val refutation = Refutation(Evaluate.over(chain.reals, Model.Numbers))

  /** (lemma mutated, the substitution and its site, the claim). */
  private val Corpus: Vector[(String, String, String)] = Vector(
    ("ADD_LE", "real_add->min@0", "!x:real. !y:real. !z:real. !u:real. x <= y ==> z <= u ==> min x z <= y + u"),
    ("LT_MUL_BOTH", "real_mul->sub@0", "!x:real. !y:real. !z:real. 0 < x ==> y < z ==> y - x < z * x"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_DIV@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_DIV (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_GCD@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_GCD (n * m) k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_GCD@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_GCD (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_MOD@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_MOD (n * m) k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_MOD@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_MOD (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_MUL@all", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m * k = n * i * j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_MUL@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = n * i * j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_POW@all", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_POW (n * m) k = NUM_POW (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_POW@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_POW (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_SUB@all", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_SUB (n * m) k = NUM_SUB (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_SUB@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_SUB (n * m) k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_ADD->NUM_SUB@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_SUB (n * i) j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_ADD@all", "!n:num. !m:num. !k:num. !i:num. !j:num. n + m + k = n + i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_ADD@0", "!n:num. !m:num. !k:num. !i:num. !j:num. n + m + k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_ADD@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = n + i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_DIV@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_DIV n m + k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_DIV@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_DIV n i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_GCD@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_GCD n m + k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_MOD@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_MOD n m + k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_MOD@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_MOD n i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_POW@all", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_POW n m + k = NUM_POW n i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_POW@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_POW n m + k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_POW@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_POW n i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_SUB@0", "!n:num. !m:num. !k:num. !i:num. !j:num. NUM_SUB n m + k = n * i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_MUL->NUM_SUB@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = NUM_SUB n i + j /\\ k < n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_LT->NUM_DIVIDES@0", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = n * i + j /\\ NUM_DIVIDES k n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_LT->NUM_DIVIDES@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = n * i + j /\\ k < n /\\ NUM_DIVIDES j n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_LT->NUM_LE@0", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = n * i + j /\\ k <= n /\\ j < n ==> m = i /\\ k = j"),
    ("NUM_DIVISION_UNIQUE", "NUM_LT->NUM_LE@1", "!n:num. !m:num. !k:num. !i:num. !j:num. n * m + k = n * i + j /\\ k < n /\\ j <= n ==> m = i /\\ k = j"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_MUL->NUM_ADD@0", "!n:num. !m:num. !k:num. !i:num. n = m + k + i /\\ i < m ==> k = NUM_DIV n m /\\ i = NUM_MOD n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_MUL->NUM_POW@0", "!n:num. !m:num. !k:num. !i:num. n = NUM_POW m k + i /\\ i < m ==> k = NUM_DIV n m /\\ i = NUM_MOD n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_DIV->NUM_MOD@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_MOD n m /\\ i = NUM_MOD n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_DIV->NUM_MUL@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = n * m /\\ i = NUM_MOD n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_DIV->NUM_POW@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_POW n m /\\ i = NUM_MOD n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_DIV->NUM_SUB@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_SUB n m /\\ i = NUM_MOD n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_MOD->NUM_DIV@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_DIV n m /\\ i = NUM_DIV n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_MOD->NUM_MUL@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_DIV n m /\\ i = n * m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_MOD->NUM_POW@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_DIV n m /\\ i = NUM_POW n m"),
    ("NUM_DIV_MOD_UNIQUE", "NUM_MOD->NUM_SUB@0", "!n:num. !m:num. !k:num. !i:num. n = m * k + i /\\ i < m ==> k = NUM_DIV n m /\\ i = NUM_SUB n m"),
    ("NUM_GCD_SHIFTED_MULTIPLES", "NUM_SUB->NUM_ADD@0", "!n:num. !m:num. !k:num. m < k /\\ NUM_DIVIDES (k + m) n ==> NUM_GCD (SUC (SUC m * n)) (SUC (SUC k * n)) = SUC 0"),
    ("NUM_GCD_SHIFTED_MULTIPLES", "NUM_SUB->NUM_MOD@0", "!n:num. !m:num. !k:num. m < k /\\ NUM_DIVIDES (NUM_MOD k m) n ==> NUM_GCD (SUC (SUC m * n)) (SUC (SUC k * n)) = SUC 0"),
    ("NUM_GCD_SHIFTED_MULTIPLES", "NUM_SUB->NUM_MUL@0", "!n:num. !m:num. !k:num. m < k /\\ NUM_DIVIDES (k * m) n ==> NUM_GCD (SUC (SUC m * n)) (SUC (SUC k * n)) = SUC 0"),
    ("NUM_GCD_SHIFTED_MULTIPLES", "NUM_MUL->NUM_DIV@0", "!n:num. !m:num. !k:num. m < k /\\ NUM_DIVIDES (NUM_SUB k m) n ==> NUM_GCD (SUC (NUM_DIV (SUC m) n)) (SUC (SUC k * n)) = SUC 0"),
    ("NUM_VALUATION_DIV", "NUM_MUL->NUM_DIV@all", "!n:num. !m:num. !k:num. !i:num. NUM_PRIME n ==> 0 < m ==> 0 < k ==> 0 < i ==> NUM_DIVIDES i (NUM_DIV m k) ==> NUM_VALUATION n (NUM_DIV (NUM_DIV m k) i) + NUM_VALUATION n i = NUM_VALUATION n m + NUM_VALUATION n k"),
    ("NUM_VALUATION_DIV", "NUM_MUL->NUM_DIV@1", "!n:num. !m:num. !k:num. !i:num. NUM_PRIME n ==> 0 < m ==> 0 < k ==> 0 < i ==> NUM_DIVIDES i (m * k) ==> NUM_VALUATION n (NUM_DIV (NUM_DIV m k) i) + NUM_VALUATION n i = NUM_VALUATION n m + NUM_VALUATION n k"),
    ("NUM_VALUATION_DIV", "NUM_MUL->NUM_POW@0", "!n:num. !m:num. !k:num. !i:num. NUM_PRIME n ==> 0 < m ==> 0 < k ==> 0 < i ==> NUM_DIVIDES i (NUM_POW m k) ==> NUM_VALUATION n (NUM_DIV (m * k) i) + NUM_VALUATION n i = NUM_VALUATION n m + NUM_VALUATION n k"),
    ("COS_PERIODIC", "real_add->min@0", "!x:real. cos (min x (2 * pi)) = cos x"),
    ("COS_GE_SEXTIC", "div->min@2", "!x:real. 0 <= x ==> 1 - x * x / 2 + x * x * x * x / 24 - min (x * x * x * x * x * x) 720 <= cos x"),
    ("SIN_GE_CUBIC", "div->min@0", "!x:real. 0 <= x ==> x - min (x * x * x) 6 <= sin x"),
    ("COS_LE_QUARTIC", "div->min@1", "!x:real. 0 <= x ==> cos x <= 1 - x * x / 2 + min (x * x * x * x) 24"),
    ("SIN_PERIODIC", "real_add->min@0", "!x:real. sin (min x (2 * pi)) = sin x"),
    ("SIN_LE_QUINTIC", "div->min@1", "!x:real. 0 <= x ==> sin x <= x - x * x * x / 6 + min (x * x * x * x * x) 120"),
    ("RECALL_PERSIST", "real_mul->div@0", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) / g n <= Sum f (SUC n) ==> f (SUC (SUC n)) * g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->max@0", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> max (f (SUC n)) (g n) <= Sum f (SUC n) ==> f (SUC (SUC n)) * g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->max@1", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) * g n <= Sum f (SUC n) ==> max (f (SUC (SUC n))) (g (SUC n)) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->min@0", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> min (f (SUC n)) (g n) <= Sum f (SUC n) ==> f (SUC (SUC n)) * g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->real_add@1", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) * g n <= Sum f (SUC n) ==> f (SUC (SUC n)) + g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->sub@0", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) - g n <= Sum f (SUC n) ==> f (SUC (SUC n)) * g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->sub@1", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) * g n <= Sum f (SUC n) ==> f (SUC (SUC n)) - g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_le->real_lt@4", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) * g n <= Sum f (SUC n) ==> f (SUC (SUC n)) * g (SUC n) < Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->div@all", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) / g n <= Sum f (SUC n) ==> f (SUC (SUC n)) / g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->div@1", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) * g n <= Sum f (SUC n) ==> f (SUC (SUC n)) / g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->max@all", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> max (f (SUC n)) (g n) <= Sum f (SUC n) ==> max (f (SUC (SUC n))) (g (SUC n)) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->real_add@all", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) + g n <= Sum f (SUC n) ==> f (SUC (SUC n)) + g (SUC n) <= Sum f (SUC (SUC n))"),
    ("RECALL_PERSIST", "real_mul->real_add@0", "!f:num -> real. !g:num -> real. !n:num. 0 <= f (SUC (SUC n)) ==> f (SUC (SUC n)) <= f (SUC n) ==> 0 < g n ==> g (SUC n) <= g n + 1 ==> f (SUC n) + g n <= Sum f (SUC n) ==> f (SUC (SUC n)) * g (SUC n) <= Sum f (SUC (SUC n))")  )

  /** The entries the default search does not refute, by (lemma, substitution); the class comment says why. */
  private val NotReached: Set[(String, String)] = Set(
    ("RECALL_PERSIST", "real_le->real_lt@4"),
    ("RECALL_PERSIST", "real_mul->div@all"),
    ("RECALL_PERSIST", "real_mul->div@1"),
    ("RECALL_PERSIST", "real_mul->max@all"),
    ("RECALL_PERSIST", "real_mul->real_add@all"),
    ("RECALL_PERSIST", "real_mul->real_add@0")
  )

  /** The claim as the screen poses it: quantifiers opened, antecedents split into premises. */
  private def posed(claim: String): (Vector[Term], Term) = {
    val logic = chain.logic
    def conjuncts(term: Term): Vector[Term] = logic.destConj(term) match {
      case Some((left, right)) => conjuncts(left) ++ conjuncts(right)
      case None => Vector(term)
    }
    def peel(term: Term, premises: Vector[Term]): (Vector[Term], Term) = logic.destImp(term) match {
      case Some((antecedent, consequent)) => peel(consequent, premises ++ conjuncts(antecedent))
      case None => (premises, term)
    }
    val term = chain.widest.proposition(claim).fold(error => fail(s"could not read $claim: ${error.message}"), identity)
    val body = Logic.stripForall(term).fold(error => fail(error.message), _._2)
    peel(body, Vector.empty)
  }

  private def refuted(outcome: Refutation.Outcome): Boolean = outcome match {
    case _: Refutation.Found | _: Refutation.Solved => true
    case _ => false
  }

  "Every lemma a claim is a mutation of" should "be in the library, so the source column resolves" in {
    val held = Library.of(chain).entries.map(_.name).toSet
    Corpus.map(_._1).distinct.filterNot(held) shouldBe empty
  }

  "The false mutations" should "be refuted at the default count, every one but those named not reached" in {
    val outcomes = Corpus.map { case (lemma, mutation, claim) =>
      val (premises, conclusion) = posed(claim)
      ((lemma, mutation), refutation.counterexample(premises, conclusion))
    }

    // Both directions, so that a claim the search learns to refute goes red here rather than
    // staying in a list it no longer earns.
    outcomes.collect { case (key, outcome) if !refuted(outcome) => key }.toSet shouldBe NotReached
    info(s"${outcomes.count(entry => refuted(entry._2))} of ${outcomes.size} refuted")
  }

  "The one the classification got wrong" should "not be refuted, because it is true" in {
    val (premises, conclusion) = posed("!x:real. 0 < x ==> 1 - x * x / 2 < cos x")
    val outcome = refutation.counterexample(premises, conclusion)
    withClue(s"$outcome: ") { refuted(outcome) shouldBe false }
  }
}
