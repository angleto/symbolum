# 0090. A counterexample search counts the points that test the claim, looks at two scales, and decides the naturals' linear contradictions

- **Status:** accepted, revises 0077 and 0088
- **Date:** 2026-12-11

## Context

A generator put the library's lemmas through operator substitutions on 2026-12-09, and a
classification put each survivor of the screen to a search twenty times as long and to a grid out
to a thousand. The claims it found false, each with the lemma and the substitution it was made
from and a witness a reader can check, are what `RefutationCorpusSpec` holds: 67 of them, and one
more the classification called false that is true, below.

Put to `Refutation.counterexample` at its default count on 2026-12-11, at `9485f502`, **none of
the 67 came back refuted**. Three things were in the way, each measured:

- **The budget was points offered, and the claim is tested only where its premises hold**, which
  `docs/adr/0077` established and the walk did not follow through. Thirty-one came back
  `PremisesNeverHeld(100)`, their premises carrying an equation between naturals that independent
  points almost never satisfy; most of the rest `Survived` at two to nineteen points, how many of a
  hundred their premises held at. Offered two thousand, 55 were found, every witness within the
  first 84 points that held and half of them at the first.
- **The points were drawn from a box**, reals in `[-3, 3]` and naturals in `0..11`. Six claims are
  false only outside it: `cos (min x (2 * pi)) = cos x` and its twin for `sin` past `2 * pi`, and
  four Taylor bounds with a capped power past `5.06`, `6.96`, `9.18` and `11.73`. No count of points
  inside the box reaches them.
- **The ties were cut short.** The search spends a third of its points on combinations of `0`, `1`
  and `-1` (or `0`, `1`, `2` for a natural), `docs/adr/0088`, which with five variables is 33 of
  243. One claim is false at a combination past the 33rd.

Separately, and named in the same task: a contradiction between linear comparisons of naturals,
`n < m /\ m < n`, came back from the sampler as "the premises held at none of the points", because
the linear system took only atoms of type `real`; and so did `n + m < NUM_SUB n k`, where the
subtraction truncates.

And one claim the classification called false is **true**: `0 < x ==> 1 - x * x / 2 < cos x`. It was
"refuted" at `x = 0.00995`, where the difference is about `4e-10`, inside the band within which the
model calls two reals equal. That turned out to be the same defect the wide scale exposed at once,
below.

## Decision

1. **A counterexample search draws on until the premises have held at its count**, from the same
   sequence, or until it has been offered `Refutation.Draws` times as many points, twenty. The first
   hundred points are the hundred every search walked before, ties included, so a witness found
   before is found at the same point. It draws on only if some point answered: a set the model
   cannot evaluate at any of the first points stops there as `NeverAsked`, since the next points
   are drawn the same way over the same terms. `satisfying` is unchanged in this respect, because
   there every point answers.
2. **The ties carry on past the first points**, each combination overlaid on the next near point,
   until every combination has been met or the cap is reached.
3. **A wide scale beside the near one**, a third of the count: the same quasi-random coordinate `v`
   in `[-3, 3]` read as a decimal exponent, `sign(v) * 10^|v|` for a real and `floor(10^|v|)` for a
   natural, so magnitudes from one to a thousand. Beside rather than instead, so that every count
   pinned against the near points reads the same near points.
4. **A point is reported only if it is still a witness when reals are compared with no tolerance**,
   `Evaluate.unbanded`. The model's comparison has a band, relative above a magnitude of one and
   absolute below it, which is what makes it usable for identities and what makes it unable to
   tell `6e-16` from nought. The first run with the wide scale refuted `EXP_POSITIVE` at `x = -35`,
   `EXP_INJECTIVE` and `EXP_LT_MONOTONE`, every one a comparison decided by the band, and the
   library guard in `RefutationSpec` caught it. A point whose answer changes without the band is
   skipped as one the model had nothing to say about.
5. **An underflow has no value**, as an overflow already did not: a product of factors that are not
   nought, a power of a base that is not, and an exponential, coming out as `0.0`. `exp (-845)` is
   `0.0` in a `Double`, and with that value `EXP_POSITIVE` was refuted even without the band.
6. **A linear comparison or equation between naturals is a constraint of the system**, read over
   the non-negative reals with `a < b` as `a + 1 <= b`. That decides contradictions, soundly in that
   direction: a set with no real point has no whole one. It does not decide points: a relaxation's
   point that gives a natural a fraction, `n + n = 1` at `n = 1/2`, is not a witness and the
   question goes back to the sampler. The denial of a comparison between naturals is formed as the
   reals' is, so a false linear entailment over the naturals is solved with its witness.
7. **A truncated difference is read as its two cases**: `a - b` is `a - b` with `b <= a`, or nought
   with `a + 1 <= b`. A premise set carrying truncations is one system per choice of cases, and has
   a point exactly where one of them does, since the cases cover every natural. Past
   `Refutation.Branches` systems, sixty-four, the set goes to the sampler as before.

## Consequences

- **61 of the 67 false claims are refuted** at the default count, against none. The six not reached
  quantify over two functions `num -> real`, and their witnesses sit on sets no sampled function
  lands on, the zero function or one that drops by a factor of a thousand in one step; measured with
  three families of sampled functions they are reached at most a few times in two thousand. They
  need a solver over the applications `f k`, which is a design of its own and a task of its own.
  `RefutationCorpusSpec` names them, in both directions.
- The true claim is not refuted, and is kept in the same spec as the guard against the band.
- The library guard reads 0 of 1233 lemmas refuted, as before.
- Four linear contradictions between naturals, `n < m /\ m < n` and its kind, come back
  `Contradictory`, and so does `n + m < NUM_SUB n k`, which the sampler had reported as premises
  that held at none of 2660 points.
- **Four true claims the screen had reported refuted are not any more**, and they are the band's:
  the strict Taylor bounds `x - x * x * x / 6 < sin x` and `cos x < 1 - x * x / 2 + x^4 / 24` for
  `0 < x`, and their two of order six, which `Propose` makes from the library's Taylor bounds. At `9485f502` each came back `Found`, at `x = 0.058`, `0.161` and `0.338`, where the
  true gap is between `5e-11` and `5.5e-9`, below the band of `1e-8`. Over the reals a point is
  never decisive, so no `Cost` said `Fails` of them; what they were is evidence shown to a reader
  that pointed the wrong way.
- **The cost, in thread CPU time.** Over the 1302 distinct claims of `Propose.standard`, each put to
  `counterexample` over `Model.Numbers` three times after a warm-up pass, on 2026-12-11: 744 to 835
  ms at `9485f502` and 1595 to 2228 ms with this change, about 0.7 ms more per claim and about twice
  the time. Every outcome is the same per claim
  except nineteen: fifteen `Found` are `Solved`, with the same claims, and four `Found` are
  `Survived`, the four above. A full `tools/sbt test` ran 52 minutes on a machine at a load
  average of 13 to 15, which says nothing about this change either way.
- **Pins that moved, each for the reason it names.** `RefutationSpec`'s counts of points offered
  are the near count and a third, since the wide points are drawn beside it, and twenty times that
  where the premises never held. `!x:num. NUM_LE x (SUC x)` is `NoCounterexample` rather than
  `Survived`, and `x:num = y:num` is `Solved` rather than `Found`: the linear system decides both.
  In `ProposeSpec`, the row counting proposals about the naturals refuted at a point counts a point
  found by solving as well as one found by sampling, so it stays at 107, and the reals' model,
  which reached none of them, reaches fourteen: the system asks the model nothing about a
  comparison between variables, and one of the fourteen is a truncation, `x <= (x + x) - y`.

## Alternatives

- **More points by default.** Two thousand finds the 55 and costs twenty times as much on every
  claim the screen does not refute, which is most of them; drawing on only where the premises hold
  rarely costs that only where it buys something. It would not find the six outside the box either.
- **Solving the equations between naturals** rather than drawing past them. The equations in the
  31 are nonlinear, `n * m + k = n * i + j`, so the linear system does not take them, and drawing
  on found every one.
- **A family of test sequences** for the six with functions, `0`, `1`, an impulse at nought,
  `1 + i`, `1000^-i`. It reaches five of them, and it was chosen by reading their witnesses, which
  makes it a fit to this corpus rather than a sampler.
- **Dropping the band** from the model. Identities would then fail at rounding, which is what the
  band is for; the decision keeps it and asks only that a reported point not rest on it.
