# 0089. A goal over the naturals has an address, and the integrality crosses in both directions

- **Status:** accepted
- **Date:** 2026-12-11

## Context

Asked of `Ask` on 2026-12-09 at `0f903571`, `!n:num. !m:num. 0 < n ==> 0 < m ==> 0 < n + m` came
back `Unsettled`, with "restate it as a goal that holds; its propositional skeleton fails", and the
same claim over the reals was proved in 85 inferences. `!n:num. !m:num. n < m \/ m <= n` came back
the same way. Neither is hard. What happened is that no address of `Prove` read a comparison of
naturals: `Order.destOrder` reads the reals' order only, so such a goal was `Nobody`'s, and from
there the propositional address took it because `Minimal` reads its shape.

The procedure existed. `NumberSteps.numLin` carries a comparison of naturals to the reals through
`real_of_num`, with every image known to be non-negative and a strict bound crossing as a gap of
one, `a < b` as `real_of_num a + 1 <= real_of_num b`, which is `NUM_REAL_LT`'s shape and is where
the integrality reaches the reals. It was written for the derivations beside `Complex`, and since
2026-12-07 the proof language reaches it as `arith` through `NaturalLinear`. The tactic surface
never did.

The population that asked for this is a corpus of mutations of library lemmas, generated on
2026-12-09 and screened by sampling. Among the survivors, 27 mention nothing on `num` but `+`,
`*`, `<`, `<=`, `SUC` and numerals; `NaturalLinearCorpusSpec` holds them, with the lemma and the
substitution each one comes from. All 27 were refused at `0f903571`. Twelve more survivors had
been sorted into the same family and are not about `num`: they mention `f:num -> real` and `Sum`,
the sort having looked for the text `:real` in the binder, and six of them are false, refuted on
2026-12-11 at closed instances (`f` constantly zero is one). The decision below is not about them.

## Decision

1. **`Prove.Address.Naturals`.** A conclusion that is a comparison of naturals, an equation between
   naturals, the denial of one, or a conjunction or disjunction of such, is this address's, decided
   by `NaturalLinear.reads`. It is assigned **only where the address would otherwise have been
   `Nobody`**, so no goal changes address: `NUM_DIV 17 5 = 3` is still `Evaluation`'s.
2. **The propositional procedures are asked first at this address, on the terms they were asked
   before it existed**, and `NaturalLinear` after. `n < m ==> n < m` was settled at no axiom on the
   intuitionistic route; asked the other way round it comes back at three. So every goal proved
   before is proved by the same route at the same price, and the refusal kept when both fail is the
   arithmetic's, because a true claim about the order of naturals should not be told to restate
   itself as a goal that holds.
3. **`numLin` reads a disjunction**, by cases on the first disjunct, with its denial among the facts
   of the second where it is a denied comparison. A denied comparison among the facts is read the
   other way round, `~(a < b)` as `b <= a` by `NUM_LE_OF_NOT_LT` and `~(a <= b)` as `b < a`.
   A denied equation is neither, and was dropped or refused until `docs/adr/0099`.
4. **A comparison the direct route refuses is tried by contradiction.** The direct route proves the
   image of the goal over the reals, and what `Linarith` then denies is the image's denial over the
   reals: for `m < k` that is `real_of_num k < real_of_num m + 1`, which leaves room between `m` and
   `m + 1`. Over the naturals the denial is `k <= m`, a whole unit stronger. So where the direct
   route refuses, the denial is assumed, read the other way round, and shown to make `0 < 0`. That
   is what proves `n * m < n * k ==> m < k`. It is second and not instead, so every theorem the
   direct route produced keeps its derivation.
5. **The wrapper that takes a goal's quantifiers off and assumes its antecedents moved from
   `Elaborate` into `NaturalLinear`**, so `arith` and the tactic surface cannot come to disagree
   about what a goal with a premise means.

## Consequences

- 26 of the 27 are proved, each at the three axioms every development over the reals is charged.
  The one refused is `NUM_GCD_MUL` with `*` for `NUM_GCD`, `0 < k ==> n * k = 1 ==> m * k = 1 ==>
  n * m * k = 1`. With the strict bound read as a gap of one it is still false over the
  non-negative reals, at `k = 2, n = m = 1/2`, so no argument over the images reaches it: it needs
  `n * k = 1` to make `n` a whole number, a case split on `n` this procedure does not make.
- The price of a proof is high against the reals' own: 3286 inferences for the first claim above,
  against 85 for the claim over the reals, because each comparison crosses through the embedding
  lemmas and comes back through `NUM_REAL_LE_BACK`.
- What it adds to the tactic surface's time is small and was measured rather than assumed, because
  the first full suite after the change ran 47 minutes against 34 and `SweepSpec` 1062 seconds
  against 691. On a machine at a load average of 10 to 13 that wall clock says little: `ExactSpec`,
  which never asks `Prove`, went from 2 to 55 seconds in the same run. Measured instead in thread CPU
  time on 2026-12-11, over the 708 distinct proposals of `Propose.standard` that mention `num`, each
  put to `Prove` with the procedure and without it, alternated per claim so that the load drifts
  over both alike: 977 seconds against 952, **2.6% more**, and no claim proved or refused by one and
  not the other. The procedure on its own, over the 116 of those whose address is this one, is 3.2
  seconds: the rest is the chaining search asking it about its obligations.
- Two pinned figures moved with it: `ProposeSpec`'s `open` from 902 to 924 and `unreadable` from
  276 to 254, the same twenty-two claims comparing naturals that no address read and that are now
  addressed and not settled. `NoveltySpec`'s unreadable example, `!x:num. NUM_LE x (NUM_MUL x x)`,
  is proved, and since no comparison of naturals is unaddressed any more it was replaced by a
  divisibility.
- The procedure decides over the chain's own `Linarith`, built with the default bounds, and not
  over the one a caller passes to `Prove.construct`. A measurement that moves those bounds does not
  move these, which `Prove.naturals` says where it is declared.
- The refusal on the one left is `Linarith`'s, "Linarith.Facts was reached ...: raise it, or accept
  the wait". It is true about what happened and misleading about what to do, since raising the bound
  cannot settle a claim false over the reals. That is the class of a refusal that sends its reader
  after the wrong thing, and it is recorded where that class is tracked rather than repaired here.

## Alternatives

- **A procedure native to the naturals**, Presburger arithmetic by Cooper's method or the omega
  test. It is complete for linear arithmetic over the integers, which the route here is not: a
  goal whose proof needs a case split on a variable's value, or a divisibility, is out of reach of
  any relaxation to the reals with a gap of one. It was not taken because nothing in the population
  asked for it: of the 27, the 26 proved need only the gap of one on a fact or on a denied goal, and
  the one refused is not linear, so Presburger arithmetic would not reach it either. It stays the
  answer if a linear claim turns up that the relaxation cannot settle.
- **Translating the goal to the reals and handing it to the reals' address**, which is what
  `Translate` does for miniF2F's statements over `ℕ`. A goal stated over `num` would then be proved
  as a different statement, and coming back to `num` is exactly the work `numLin` already does.
- **The arithmetic first and the propositional procedures after.** Simpler, and it moves the price
  of every goal over `num` whose skeleton is valid from zero axioms to three.
