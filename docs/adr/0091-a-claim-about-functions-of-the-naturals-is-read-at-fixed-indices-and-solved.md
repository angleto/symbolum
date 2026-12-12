# 0091. A claim about functions of the naturals is read at fixed indices and solved

- **Status:** accepted, extends 0090
- **Date:** 2026-12-12

## Context

`docs/adr/0090` left six of the 67 false claims in `RefutationCorpusSpec` unrefuted, and named why.
All six are mutations of `RECALL_PERSIST` and quantify over two functions `f g : num -> real` and a
natural `n`, with premises and a conclusion that read `f`, `g` and `Sum f` at `n`, `SUC n` and
`SUC (SUC n)`. Their witnesses, written by the classification and checked by evaluation, sit on thin
sets of functions: `f` identically nought with `g` one, `g` dropping by a factor of a thousand in
one step, `f = (6, 3, 3)` with `g = (3, 4)`.

The search samples a function `num -> real` as a function whose every value is drawn on its own, so
two of its values never tie, it is never the zero function, and no two functions are tied by a
linear relation. Measured on 2026-12-11 with two thousand draws per family, three families of
sampled functions (independent noise per index, affine plus a step, geometric) refuted the six
between nought and five times each, and four of them never.

## Decision

1. **After the walk and only where it found nothing**, a claim with a function variable of type
   `num -> real` is read at fixed indices and solved, by `Tabulation`. Every claim the walk answered
   is answered as before, and a claim with no such variable never reaches it.
2. **Frames.** Every natural variable is fixed at nought, one or two, in every combination, nine at
   most. A natural past two is the sampler's.
3. **Unfolding.** The recurrences of `Sum` and `Prod`, at nought and at a successor, are applied by
   rewriting with the theorems the chain proves, `SUM_ZERO`, `SUM_SUC`, `PROD_ZERO` and `PROD_SUC`,
   not with a second statement of what the operators mean. That is why the search over the
   naturals is built from the chain, `Refutation.over(chain)`, and why `Refutation(evaluate)`,
   which has no chain, tabulates only what a claim applies directly.
4. **Tabulation.** Every application `f k` at a closed index becomes a real unknown. A frame where a
   function variable survives, under a binder or at an index that is not closed, is not read.
5. **Cases.** `max a b` is `a` with `b <= a` or `b` with `a < b`, and `min` likewise, up to
   `Refutation.Branches` systems.
6. **Fixing.** What is not linear is made linear by fixing unknowns at values: of a product of two
   parts that both carry unknowns, the part with fewer, the right one on a tie; every unknown of a
   divisor; every unknown under anything that is not arithmetic. The values are the ties first,
   nought, one and minus one in every combination, then near coordinates read to the hundredth
   alternating with magnitudes from a thousandth to a thousand, log-uniform, with a sign of their
   own. Every value is a rational, so the system stays exact.
7. **Budget.** At most the search's count of systems, `points`, each distinct, and a case with
   nothing to fix is put once.
8. **Confirmation.** A point the system finds is read back as a whole number per natural and a
   table per function, nought at every index the claim never read, and it is reported only if the
   claim **as written** has its premises true and its conclusion false there, under the model and
   under the same model without its tolerance, which is the test the walk applies. It is reported
   as `Found` and not as `Solved`: what was checked against the claim is the model's evaluation, as
   for a sampled point, while `Solved` promises a point satisfying the premises exactly.
9. A claim handed over whole, with its hypotheses inside an implication, has the antecedents moved
   to the premises before the consequent is denied; it fails exactly where they hold and it does
   not.

## Consequences

- **Every one of the 67 false claims of `RefutationCorpusSpec` is refuted at the default count**,
  and the spec asserts that none is left rather than listing the ones that are not. All six are
  found at `n = 0`, within the first fifty systems: three within ten, `real_mul->real_add@0` within
  forty, and the two that divide by a fixed unknown within fifty. The witness of
  `real_mul->div@all` is `f = (0.032, 0.00093, 0.00093)`, `g = (0.029, 0.015)`, and a reader can
  check it: the premises hold, the last with equality, and the conclusion reads `0.062 <= 0.033`.
- **Nothing true is refuted.** The library guard in `RefutationSpec` reads 0 of 1233 lemmas
  refuted, as before; 97 of those lemmas have a variable of type `num -> real`, and a probe put
  each of them to the search with the antecedents as premises, with none refuted.
- **Two claims of the screen move, and nothing else does.** Each of the 1302 distinct claims of
  `Propose.standard` was put to `Refutation.over(chain).counterexample` whole, with the route and
  with it taken out by the first perturbation of the harness below, on 2026-12-12. Every outcome is
  the same per claim except two `Survived` that are `Found`, both made from `RECALL_PERSIST`: the
  corpus's `real_mul->real_add@all`, and the weakening that drops `g (SUC n) <= g n + 1`, which is
  false without it, so that hypothesis is one the lemma needs.
- **The cost, in thread CPU time** over those 1302 claims, three passes after a warm-up in one JVM
  each: 3096 to 3258 ms without the route and 3905 to 4002 ms with it, about 0.6 ms more per claim
  and a quarter more in all, at a load average between 12 and 18. The audit in `ProposeSpec`, which
  puts every proposal to the prover and to this search, read 10m09s without the route and 9m33s
  with it in wall clock, before the antecedents of a whole claim were moved to the premises; on
  that machine the two are the same number.
- `RefutationSpec` gains two cases: a claim false only where two values of one function tie, which
  the sampler never meets, and a false claim whose solved point the model cannot confirm, at
  `f 0 = 1000000` with `f 1` less than a trillionth above it, which must not be reported.
  `tools/verify/perturb-function-refutation.sh` takes back each part of the decision and names what
  goes red.

## Alternatives

- **A family of test sequences** containing the witnesses, rejected in `docs/adr/0090` because it is
  chosen from the answers.
- **More sampled functions.** Two thousand draws per family reached at most five refutations per
  claim and none for four of the six.
- **Reading the linear structure off the model**, by evaluating each sum at unit tables and fitting
  coefficients. It needs no theorem, and it is a guess about which indices a term reads and whether
  it is affine in them, where the recurrences are proved equations.
- **Writing the recurrence of `Sum` into the search.** A second statement of a definition the chain
  already proves, and a place for the two to disagree.
- **A budget of twenty times the count**, as the walk has. With the near scale alone the two claims
  that divide needed 150 and 300 systems, and twenty times reached them; it cost the audit 11m29s
  against 10m09s. The magnitudes in the fixed values reach both within fifty at the count, so the
  larger budget buys nothing measured.
- **Frames past the ties.** With six near draws of `n` beside its three ties, the budget was spread
  over nine frames and the two that divide were found at the hundredth system and not at the
  seventy-fifth, every witness at `n = 0`.

## What it does not reach

A function of any type other than `num -> real`, a function read under a binder or at an index that
stays open, an operator over a function other than the sum and the product, a natural past two, and
a fixed value past the ones drawn. Each of those leaves the claim where the sampler left it, and a
claim that only the route could refute comes back `Survived` or `PremisesNeverHeld`, which say what
was tried.
