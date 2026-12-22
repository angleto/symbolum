# 0088. The model interprets the library's arithmetic, and a counterexample search visits the ties

- **Status:** accepted, extended by [0100](0100-the-model-reads-every-definition-that-computes-and-carries-its-own-error.md)
- **Date:** 2026-12-08

## Context

A generator that mutates the library's lemmas at volume is only worth running if the screen in
front of the prover can read what it produces. Measured on 2026-12-08 with a probe that put every
substitution among the arithmetic binary operators of one type, at one site or at all of them, to
`Refutation.counterexample`: 4145 distinct claims, and **3390 of them, 82%, came back `NeverAsked`**,
at 0.7 ms a claim. The screen was cheap and blind. Two causes, read off the same run:

- `Model.Numbers` interpreted none of `Modular`'s arithmetic (`NUM_DIV`, `NUM_MOD`, `NUM_DIVIDES`,
  `NUM_GCD`, `NUM_PRIME`, `NUM_VALUATION`), nor `NUM_POW`, nor `max`, `min`, `abs`, `pi`, `sin`,
  `cos`, `exp`, `ln`. None of them unfolds: they are choices or limits, and `Evaluate` unfolds only
  the reals' own definitions.
- A sampled real is never zero and two of them are never equal, so a claim false only on a diagonal
  survived every point: `x <= y ==> x + z < y + z` survived a hundred.

## Decision

`Model.Numbers` interprets those constants. The naturals' ones are exact on `BigInt` and listed in
`exact`, each **total exactly where its definition is**: quotient and remainder at a zero modulus
are `0` and `m`, as `DivAtZero` and `ModAtZero` prove; `NUM_GCD 0 0` and the valuation outside
`1 < p`, `0 < n` are a choice over an empty set and have no value; primality is decided by trial
division below `2^40` and has no value above, rather than a probable one; a power declines past a
size in bits. The reals' ones are `Double`, the bargain every real in the model already makes, and
`ln` has no value at a non-positive argument.

`Refutation.counterexample` spends the last third of its points on ties: every real variable
takes `0`, `1` or `-1` and every natural `0`, `1` or `2`, enumerated mixed-radix. The number of
points does not change. The first version left the naturals out on the argument that twelve values
tie by themselves; past two variables they do not, and `NUM_DIVIDES n m ==> NUM_DIVIDES m k ==>
n < k`, false wherever `n = m = k`, survived a hundred points the same day.
`satisfying` is untouched, because there a coordinate landing on `x = 1` would turn an honest
refusal over an equality into a lucky answer.

## Alternatives

- **Unfold the definitions.** They are choices and limits; a model of this shape does not compute
  `select`, which `Model.Numbers` already says for the recursion theorem.
- **Exact reals through `Exact`, `docs/adr/0087`.** It reads `Expr`, not kernel terms, and a sign
  test on `sin` of a real is not in its fragment. It is the right instrument for the screen whose
  candidates are exact, and not this one.
- **Ties throughout the grid.** `grid` also enumerates finite carriers for `satisfying`, which the
  argument above excludes.

## Consequences

Measured the same day. Over the library's 1233 lemmas the model **answers 298 against 178** and
refutes none; `RefutationSpec` asserts both, the second against a floor, since an empty list of
refutations is also what a model answering nothing returns. Over the probe's 4145 mutations,
`NeverAsked` falls from 3390 to 1303 and points found false rise from 445 to 2084; every mutation
that restates another lemma is still never called false. `Propose.audit` moves: 36 more proposals
decided false, 20 fewer open, 16 fewer unreadable, which sum to the same total, and `ProposeSpec`
carries each row.

What it does not settle: the 1303 still unasked are mostly about constants of other developments
(matrices, pairs, integers, complex numbers, `NUM_FACT`, `COND`), and a `Double` near a tie is still
a `Double`.
