# 0100. The model reads every definition that computes, and carries its own error

- **Status:** proposed
- **Date:** 2026-12-22

Extends 0088, which left the constants of the other developments without a value.

## Context

A counterexample search answers only about constants its model gives a value to. After 0088 what was
still never asked was mostly about matrices, pairs, integers, complex numbers, `NUM_FACT`,
`NUM_CONG`, the pairing codes and `COND`. The danger in giving them a value is on one side only: a
missing value leaves a question unasked, and a wrong one refutes a theorem.

## Decision

**The chain's definitions are read, and only the choices under them are interpreted.**
`Evaluate.over(chain)` unfolds any definition of the chain the model has no value for, so `MAT_MUL`,
`MAT_DET`, `complex_mul`, `complex_norm`, `INT_ZERO`, `NUM_PAIR` and `cosh` are evaluated by the
chain's own equations and are stated nowhere else. `Model.Numbers` gives a value only to what is
defined by a choice or a recursion, each exactly where the definition pins one down:

| Family | What is interpreted | Where there is no value, and why |
|---|---|---|
| Pairs, and matrices as pairs of pairs | `PAIR`, `FST`, `SND`, at every type | nowhere: each choice has one witness |
| `COND` | the branch the condition picks, at every type | where the condition or either branch has none |
| Integers | the class of `(a, b)` as the difference `a - b`, and the operations on it | `INT_OF_PAIR_repr`, a choice among the infinitely many pairs of one class |
| Complex numbers | the bijection with the pairs of reals, `complex_pow`, `complex_arg`, `sqrt` | the argument of nought, which is any angle; the root of a negative number |
| Codes | the triangular number and its inverses, `NUM_TAG`, `NUM_PAYLOAD` | the tag and the payload of nought, which is no code |
| `NUM_FACT`, `NUM_CONG` | the recurrence; the congruence, which at modulus nought is equality | a factorial past `Model.Terms` |

An integer is not held as the pair that stands for it. `(1, 3)` and `(0, 2)` are two pairs and one
integer, and a model holding either would answer about a representative the chain does not choose.

**A real carries a bound on its own error, and two reals closer than their errors allow are not told
apart.** Each operation adds its rounding to what it inherits, and `Evaluate.compared` has no
answer about a difference within twice the sum of the two bounds. This was forced: with the
definitions read, the library guard named two theorems as false, `cosh x * cosh x - sinh x * sinh x
= 1` at `x = 93.4` and `EXP_CONVOLUTION` at `x = 39.1`, `y = -5.7`. The values given were right and
the subtraction had lost every digit that decides.

**Two reals of one value are equal to the reading a claim survives by, and not to the one a
refutation rests on.** Decided on 2026-12-24, when `sinh x < cosh x`, `~(sinh x = cosh x)` and
`x < x + exp (-x)`, all three true, had each come back with a counterexample at `x = 93.4`: the two
sides round to one `Double` there, and one value was read as equality whatever the errors were.
Every point is already read twice, within the tolerance and then without it to confirm what it
refutes. The first still counts a coincidence as equality, so an identity survives. The second
counts it only where both errors are nought, and otherwise has no answer, which is not `false`: the
point refutes nothing, and the walk goes on.

That puts weight on an error of nought and on what is told apart without one, so three things changed
with it:

- An operation charges no rounding where it made none. The remainder of a sum, a product, a
  reciprocal and a root is computed and is nought or not, and a power is exact where squaring reaches
  it without rounding. `sin`, `cos` and `exp` at nought, `ln` at one, and the angle of a positive
  real are exact, because a bound that is attained is attained there.
- An error is nought only where nothing was lost. Half the least `Double` is nought, so a product
  near `1e-313` had been called exact; and an error raised to a high power leaves the range of a
  `Double`, so `0 < Power (x + exp (-x) - x) 30`, which is true, was called false at the same point.
- Two pairs told apart by one component are apart, whatever the other component says.

**A claim about functions is asked off the corner too, where the corner is not confirmed**, which
extends 0091. The point the simplex gives is a corner of the region, where some `<=` holds as an
equality, and read back into `Double` that is an equality of two rounded numbers. The same system is
then solved with every `<=` made strict, and its point is confirmed as any other is.

**An evaluation has an allowance of steps.** `Model.Terms` bounds one sum and not a sum of sums, and
the guard over the library took 1485 s against 38 s once the definitions were read. Past
`Evaluate.Steps` nodes there is no answer. The guard takes 54 s and answers as many lemmas as it
did without the allowance.

**A claim with type variables is asked with every one of them at `num`.** A theorem holds at every
type, so a false instance refutes it. Only a sampled point is taken from the instance: that the
premises cannot hold together at `num` says nothing about another type.

## Alternatives

- **Interpret each constant by hand**, as 0088 did. A second statement of what the chain already
  states, free to disagree with it, and one more for every definition added.
- **A wider tolerance**, or leaving the two theorems out of the guard. What a cancellation loses is
  proportional to what was subtracted, which the result no longer shows, so no tolerance read off
  the result covers it; and an exclusion hides the next theorem with the same shape.
- **Interval or exact arithmetic throughout.** `Exact` (0087) decides signs of real expressions and
  does not read kernel terms. An interval says what the
  value and its bound say, and every operation would have to round its two ends outwards, which
  the JVM has no instruction for.
- **Declining a coincidence in both readings.** Measured on 2026-12-24 with the rest as decided: 516
  lemmas answered against 528, and no claim refuted that is not refuted as it is. A survival cannot
  make a claim false, so what it reads as equal needs no such care.
- **Only the confirming reading, with every operation charged as before.** It answers the three
  claims, and 67 mutations that were refuted no longer are. Thirty of them are pairs that differ in
  one component and coincide in another, and thirty more are false at a point the model computes
  exactly, as `1 + x < exp x` is at nought and nowhere else.
- **A deadline in seconds instead of steps.** A point would be answered on one machine and not on
  another, and the guard's count of answered lemmas would depend on the load.

## Consequences

Measured on 2026-12-22 over the library's 1253 lemmas, each put to `Refutation.counterexample`: the
model **answers 525 against 299** and refutes none. `RefutationSpec` holds both, the second against
a floor of 517. Over the library's operator mutations, at `a379a4b9`, with the model as 0088 left it and as it is:

| Population | Mutations | Never asked before | Never asked now |
|---|---|---|---|
| every mutation | 17011 | 13195 | 11773 |
| no quantifier or function below the leading ones | 4410 | 1568 | 386 |
| of those, integers, complex numbers and matrices | 271 | 271 | 9 |

0088 counted 1303 of 4145 over a library twenty lemmas smaller, with a probe that was not kept. The
second row is the population of `Mutations` nearest to it, and the 1303 compares with its 1568 and
not with either figure of the first. Of the 73 mutations that state another lemma, 24 were never
asked and 6 are now, and none is called false. Of the audit's 1380 proposals, 366 are refuted at a
point against 263, none that had a point lost it, and the 103 new ones were read with theirs: each is
false there. The 386 left are mostly about rationals, words, `NUM_CHOOSE`, `Divides` and the
arithmetised proofs, which have no value here.

`tools/verify/perturb-model-interpretation.sh` plants wrong values and names the
guard that has to go red under each, and `tools/verify/perturb-two-rounded-reals.sh` does it for how
two reals of one value are read.

Reading a coincidence that way was measured on 2026-12-24 at `f30553a3`, before and after, over a
library of 1302 lemmas and its 17815 operator mutations:

| | Before | After |
|---|---|---|
| lemmas answered, and refuted | 528, 0 | 528, 0 |
| mutations never asked | 12445 | 12445 |
| of the 4560 with no quantifier or function below the leading ones | 404 | 404 |
| mutations refuted at a point | 4235 | 4240 |

Three false mutations are no longer refuted, all of `ARG_SPEC`, and survive. Eight that survived are
refuted, and each of the eight was computed again outside the model at sixty digits and is false.

Over those mutations 13 corners were asked: eight were confirmed there and five off it, at 0.12 s for
the five. Asked at the corner alone, 39 of 48 were not confirmed, and four mutations of
`RECALL_PERSIST` and three claims of `RefutationCorpusSpec` survived.

The strongest objection is that the guard sees an interpretation only through the lemmas that
mention it. `RefutationSpec` therefore also asserts which interpreted constants no answered lemma
mentions: two, the bijection between the complex numbers and the pairs, which is reached only under
`Re`, `Im` and `COMPLEX`.

What it does not settle. A claim that quantifies over the naturals or the reals below its first
connective is still not asked, and that is most of what is left. The error bounds rest on
`java.lang.Math` keeping its documented accuracy. A false claim whose only counterexamples are
equalities between inexact reals is no longer refuted: `0 < x ==> ~(sin x = sin x)` survives, since
the model compares two values and does not see that they were one computation. The three mutations of
`ARG_SPEC` are lost beside it: another conjunct is false at the point, but a conjunction has no answer
where one of its halves has none.
