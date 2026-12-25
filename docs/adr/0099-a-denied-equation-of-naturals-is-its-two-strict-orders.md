# 0099. A denied equation of naturals is spent as its two strict orders, and parity is published once

- **Status:** proposed
- **Date:** 2026-12-22

## Context

`x < 2 ==> x = 0 \/ x = 1` was refused by the linear procedure over the naturals, `NumberSteps.numLin`,
and so was the instance every parity argument needs, `NUM_MOD x 2 = 0 \/ NUM_MOD x 2 = 1` from
`NUM_MOD x 2 < 2`. Since `docs/adr/0089` the procedure proves a disjunction by cases on its first
disjunct, with the denial of that disjunct among the facts of the second. It put the denial there
only when it was a denied **comparison**: `~(x = 0)` is not one comparison but two,
`x < 0 \/ 0 < x`, and it was dropped. A denied equation that was a hypothesis was refused outright,
`~(x = 0) ==> 0 < x` among them.

`GilbreathPascal` met it on 2026-12-15 and went round it, splitting by hand on `r <= 0 \/ 1 <= r`. The
same proof carried two more things the library lacked and derived for itself: the parity of a sum and
of an absolute difference, and the first term taken off a `NUM_SUM`.

## Decision

1. **A denied equation is spent as its two strict orders, one at a time, and only where the procedure
   refused without it.** `numLin` first asks what it always asked, over the facts that are not denied
   equations. Where that is refused and there is a denied equation to spend, a hypothesis or the
   denial of a disjunct of the goal, the goal is proved under `a < b` and under `b < a`, `NUM_LT_TOTAL`
   closing the case `a = b` against the denial. A strict order crosses to the reals as a gap of one,
   which is what makes `0 < x` and `x < 2` give `x = 1`.
2. **Second in the procedure and last on the tactic surface**, for the reason `docs/adr/0089` gives for
   its proof by contradiction: what was proved before keeps its derivation, and its price. Inside
   `numLin` the split comes after the attempt without it. That covers what the procedure proved and not
   what it refused and another route proved, so `Prove` asks `NaturalLinear.withoutCases` where the
   shape sends the goal, and `byCases` only when the chaining search, the premises and the skeleton have
   all refused. `arith` in the proof language asks for this procedure by name and gets all of it.
3. **The search is bounded by the facts it hands to `Linarith`**, `NumberSteps.Budget`, and a goal
   that reaches the bound is refused naming it. Facts and not attempts, because an attempt
   costs more the more it is handed: 0.2 s with a few facts and 1.5 s with twenty-four, measured on a
   busy machine. A goal refused for any other reason is refused with the reason the procedure gave
   before the split.
4. **The parity lemmas are published once, from `Parity.scala`**: `NUM_PARITY_ABS`, `NUM_PARITY_ADD`
   and `NUM_PARITY_XOR`, the three `GilbreathPascal` held privately. `NUM_SUM_FRONT` is `Peano`'s,
   beside `NUM_SUM_SPLIT`, which it is an instance of.

## Consequences

- **No proof the library held changes route, and three change price because they were rewritten.** Measured by building the chain at `467c5451`
  and with this change and comparing every entry: the 1253 statements are the same, and the only prices
  that differ are those of the `GilbreathPascal` facts, which now read the published lemmas.
  `GILBREATH_XOR` went from 41746 inferences to 41497, `GILBREATH_PASCAL` from 31559 to 26293 and
  `GILBREATH_PASCAL_MAP` from 85452 to 85202.
- **A goal another route proves is not charged for the split.** Until 2026-12-24 `Prove` asked the whole
  procedure where the shape sends the goal. Ten of fourteen goals with a denied equation for a premise
  were already proved at `467c5451`, by routes that spend the premise without reading it, and the split
  answered before them: `~(x = y) ==> ~(x = y)` went from 142 inferences and no axiom to 6501 and three.
  `ProveSpec` holds the ten to the price they have with no arithmetic over the naturals at all.
- **The split is not asked of a subgoal.** A goal that needs a lemma or a premise first and the split
  after it is refused; written with `have` and `arith` it is two steps.
- `x < n ==> x = 0 \/ ... \/ x = n - 1` is charged about `n * n + 2 * n`, which the budget should admit up
  to `n = 21`; `n = 5` is the largest put to it. A claim whose orders multiply is stopped: six numbers
  below five, pairwise distinct, is refused naming the bound.
- **A refusal can take longer.** A goal refused before is now also asked with its first denied equation
  in hand, so it costs the attempts up to the first case that does not close, half a second for
  `x < 3 ==> x = 0 \/ x = 1`. Only a goal whose cases mostly close comes near the bound.
- **A goal the split does not close is refused with the reason of the attempt made without it**, and
  since 2026-12-24 that refusal names the denied equations it was not given, a `LeftOut`. Before, it
  came back bare: `~(x = 0) ==> ~(NUM_POW x n = 0)`, which is true, was told that `0 + 1 <= 0` had been
  searched to the end and was decided. "Decided" is now said only of a goal that is linear over
  variables of the reals from end to end, or that holds no unknown at all. A natural read as a real,
  a term nothing interprets, in a premise as much as in the goal, and a product are each named
  instead, and so is what was left out. Where the conclusion is about naturals, a quotient of the
  reals counts as such a term, `a / 2` included, because this procedure gives the search a variable in
  its place: until 2026-12-25 that variable was taken for one of the claim's, and
  `1 / a < 0 ==> 0 < a ==> (1:num) = 2`, which is true, was called decided. Over the reals a denial
  counts as read only where it denies one relation: `0 < x ==> ~(x = 0 /\ y = 1)`, which is true, was
  called decided too, and is refused as a shape that was not read.
- What the relaxation to the reals cannot see it still cannot see. A disjunction is split on its
  disjuncts and on denied equations and never on a variable's value, so a goal that needs `n` to be
  one of the numbers below its bound without a disjunct saying which is refused as it was.

## Alternatives

- **Turning `~(a = b)` into a single strict order when the facts already give `a <= b`.** It needs no
  case split and closes `x mod 2`, where `0 <= x` is always known. It does nothing for two unknowns,
  `~(x = y) /\ x < 2 /\ y < 2 ==> x + y = 1`, and the split closes both: the order that cannot hold is
  contradictory and closes at once.
- **Asking the whole procedure where the shape sends the goal.** What was done first, and withdrawn for
  the prices above.
- **Splitting before the direct attempt.** Fewer calls on the goals that need the split, and a new
  derivation and a new price for every goal that does not.
- **Publishing `x mod 2 = 0 \/ x mod 2 = 1` as a lemma and leaving the procedure alone.** It repairs
  the instance that was met. The next one is `x mod 3`.

## 2026-12-22: the bits below a power of two

`NUM_MOD_POW_BITS`, published by `Complex` from `Parity.Statements`: `m` and `n` agree modulo `2^t`
exactly when bit `j` of `m` is bit `j` of `n` for every `j < t`. Bit `j` is written as it is everywhere
here, `NUM_MOD (NUM_DIV y (NUM_POW 2 j)) 2 = 1`, and no constant is declared for it. By induction on
`t`: modulo 1 every number agrees and there is no bit below 0, and one bit more is
`NumberSteps.modEqSplitTheorem` on the left and the last index of the quantifier on the right.

`TERRAS_PARITIES` is what asked for it, `docs/adr/0066` having listed it as missing: under the
shortcut map's equations, `m` and `n` agree modulo `2^t` exactly when the first `t` parities of their
orbits agree. `TERRAS_TRIANGULAR` gives the agreement of the two parity vectors one way and
`TRIANGULAR_INJECTIVE` the other, `NUM_MOD_POW_BITS` reads it on their bits, and `TERRAS_BITS` reads
those as parities. The statement names no vector: it is taken from `TERRAS_EXISTS` inside the proof.

`tools/verify/perturb-the-bits-below-a-power.sh` puts `j <= t` for `j < t` in each; the proof stops
both times, and the file has where.

## 2026-12-22: Lucas' theorem modulo 2

`LUCAS_TWO`, published the same way: `C(k, m)` is odd exactly when every bit of `m` is a bit of `k`.

**The route is halving, and it uses no polynomial.** With `k = 2 a + r` and `m = 2 b + s`, Pascal's rule
modulo 2, an entry being odd exactly when one of the two above it is, gives the four cases by one
induction on `a`: `C(2 a, 2 b)`, `C(2 a + 1, 2 b)` and `C(2 a + 1, 2 b + 1)` have the parity of
`C(a, b)`, and `C(2 a, 2 b + 1)` is even. That is one step of a recursion on halving both arguments,
and "every bit of `m` is a bit of `k`" satisfies the same one, bit 0 apart from the bits of the halves.
Two things that satisfy one recursion agree, by induction on a bound for `k + m`.

**Rejected: the coefficients of `(1 + x)^k` modulo 2**, which is the textbook proof and the one that
generalises. `Coefficient` and `Freshman` hold what it would start from, and it would carry the whole
statement through polynomials over a residue ring to reach four facts Pascal's rule gives directly.
It is the route to take for a general prime, where the cases are `p^2` and not four; that form,
`C(k, m) = C(k div p, m div p) C(k mod p, m mod p)` modulo `p`, is not proved.

Nor is what the theorem makes of `GILBREATH_PASCAL` written as a statement: the parity of entry
`(k, i)` is that of the sum of `d(0, i + m)` over the `m` whose bits are bits of `k`.

`tools/verify/perturb-lucas-two.sh` turns the inclusion round, leaves the low bit out of it, and
claims the even entries odd; the proof stops each time, and the file has where.
