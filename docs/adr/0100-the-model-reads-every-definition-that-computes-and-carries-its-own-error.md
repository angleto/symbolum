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

**Two reals of one value are equal to the reading a claim survives by, and not to the second
reading, which a refutation has to pass as well.** Decided on 2026-12-24, when `sinh x < cosh x`,
`~(sinh x = cosh x)` and `x < x + exp (-x)`, all three true, had each come back with a
counterexample at `x = 93.4`: the two sides round to one `Double` there, and one value was read as
equality whatever the errors were. The first reading, within the tolerance, still counts a
coincidence as equality, so an identity survives. The second, without it, counts one only where both
errors are nought, and otherwise has no answer, which is not `false`.

**What is reported as false, as satisfied or as decided is what both readings say.**
`Refutation.agreed` is the one place that is written, since 2026-12-25. Until then only the point a
walk stopped at was read twice. A claim between closed numbers has no point to walk to, nor has a
premise at a type the model has sized: each is evaluated at every assignment there is, and that was
the first reading alone. So `sinh 94 < cosh 94` was called false by a decision, and as a premise it
was `Contradictory`, which says that every conclusion follows. Three answers ask both readings now
that asked one:

- the decision, where an assignment on which they differ is one without a value. A count that has to
  reach every assignment then does not, so nothing is decided;
- the value of a closed natural, which a comparison of reals can choose: `COND (sinh 94 < cosh 94)
  1 2` is one, was read as two, and stood in the linear system as exact;
- that a premise fails at a sampled point, without which `PremisesNeverHeld` said of `sinh 94 <
  cosh 94` that it was false at 2660 points.

The count a claim survived rests on the first reading alone, and refutes nothing.

Reading a coincidence as no answer puts weight on an error of nought and on what is told apart
without one, so three things changed on 2026-12-24 with it:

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

**A search goes on past the points only the tolerance has answered**, which extends the first point of
0090. Where the two readings differ, about a premise or about the claim, the point says nothing of
either and enters no count that is reported. A search whose first points are all of that kind had
then answered at none, and stopped at 133 as one whose model has no value for the claim does. That
is a different case: past `x = 682` the premise `0 < exp (x - 700)` is told from nought, and `x < 0`
is false there. Those points are counted apart, and a search draws on where any point was answered,
in both readings or in one. What it reports is what it was, so a claim no point tells apart is still
one that was never asked, after 2660 points and not after 133.

A claim with no variable, whose premises have none either, is not drawn on whatever the first points
said, since they are one point. Where one of its premises is false the report gave that point as
2660 at which a premise failed, and gives it as 133.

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
- **Deciding by the second reading alone**, since where it answers it is right about the reals the
  model computed. It decides more: of the ten true claims between closed numbers that were called
  false in a list of thirty, it settles eight and this none. But an error is what the model's
  operations lost and says nothing of a value the model was handed. With a `risk` of `102.4`, `risk a
  - 102 = 2 / 5` fails there by more than every error, and the premise its caller wrote comes back
  `Contradictory`. The tolerance is what covers that.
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

Asking both readings of what is decided was measured on 2026-12-25 on the code without it and with
it. The claims were generated for the purpose: true ones whose two sides come close, each true by the
way it was built, and false ones whose two sides are equal at one point:

| | Before | After |
|---|---|---|
| of 10140 true claims, called false | 48 | 0 |
| of the same 10140 with their antecedents as premises, called false | 51 | 0 |
| of 54 more whose conclusion or one premise is between closed numbers, called false | 6 | 0 |
| of 7884 false claims, refuted | 7722 | 7722 |
| of the same 7884 with their antecedents as premises, refuted | 6970 | 6970 |
| the 1302 lemmas and 17815 mutations, answers that moved | | 0 |

What it costs was read off thirty true claims between closed numbers and twenty-one sets of
premises, written by hand. Of the thirty, ten were called false and four had a premise called
impossible, and none is now. Eight were called true by a decision and three are: `sin pi <= 0`,
`0 <= sin pi`, `2 <= sqrt 2 * sqrt 2` and `sqrt 2 * sqrt 2 <= 2` survive instead, and the last has a
premise the model cannot tell from false. Of the sets, thirteen were called impossible and six are,
all six rightly. Five of the other seven can hold, and two cannot and are no longer known not to:
`~(sin pi = 0)`, and `0 < exp (-40)` beside its own denial, where each reading fails a different one
of the two. Seven were reported as holding and two are: three of the other five cannot hold, and
`sqrt 2 * sqrt 2 = 2` and `2 <= sqrt 2 * sqrt 2` do.

Drawing on past what only the tolerance answers was measured on 2026-12-25 on one CI runner, over
claims generated for the purpose: 5682 with a premise or a conclusion that only the tolerance
answers at some of its points, and 30000 of every form, most of them between numbers that nearly
coincide, asked in four rounds whose order changed. The times are of the processor, and the last
column is what it would be with a claim of no variable drawn on like any other:

| | Before | After | And with no variable |
|---|---|---|---|
| of the 5682, refuted | 2549 | 3251 | 3251 |
| the 5682 | 11 s | 82 s | 86 s |
| of the 30000, refuted | 6291 | 6291 | 6291 |
| the 30000, mean of four rounds | 290 s | 430 s | 770 s |
| the slowest claim | 1.67 s | 1.68 s | 3.30 s |
| the claim that slows the most | 0.16 s | 1.62 s | |
| the 1302 lemmas and 17815 mutations, answers that moved | | 0 | |
| the same, mean of two rounds | 22.8 s | 23.7 s | |

Each of the 702 claims refuted since was judged apart from the model, by ball arithmetic at the
point given, and is false there; none that was refuted is lost. Of the 30000, 2248 are still never
asked after twenty times the points, and that is where the time goes: no point looked at tells them
apart, and the search has no way to know it before it has looked. The bound counts points and not
work, so what a claim costs is up to twenty times what its first points did. The claim that slows
the most compares two sums of forty terms.

The strongest objection is that the guard sees an interpretation only through the lemmas that
mention it. `RefutationSpec` therefore also asserts which interpreted constants no answered lemma
mentions: two, the bijection between the complex numbers and the pairs, which is reached only under
`Re`, `Im` and `COMPLEX`.

What it does not settle. A claim that quantifies over the naturals or the reals below its first
connective is still not asked, and that is most of what is left. The error bounds rest on
`java.lang.Math` keeping its documented accuracy.

Two reals nearer than the tolerance and not both exact have no order here, even where their errors
would tell them apart. `exp (-31) < exp (-30)` is never asked, its denial survives, and as a premise
it is neither satisfied nor impossible. Under the premise `0 < x` the answer is `PremisesNeverHeld`:
0077 counts the points that answered, those where the premise holds did not, and what that answer
says to ask next, whether the premises can hold, is not the question there. A value the model was
handed is held to the same: with a `risk` of `0.1`, which is the `Double` and not the tenth, `risk a =
1 / 10` is not reported as satisfied.

A false claim whose only counterexamples are equalities between inexact reals is no longer refuted.
`0 < x ==> ~(sin x = sin x)` survives, since the model compares two values and does not see that they
were one computation. So does a claim that fails only where a third, a seventh or a tenth is reached,
since none of them is a `Double`: `3 * f 0 <= 1 ==> 3 * f 0 < 1` and `~(real_of_num n / 3 = 2 / 3)`
were refuted until 2026-12-24 and survive, and with a half or a quarter they are refuted still. Of the
7884 false claims above, 162 were lost that way on that day. With the premise `3 * x <= 1` over a
free real the conclusion `3 * x < 1` is linear, and it is still refuted at `x = 1 / 3`, a rational.
The three mutations of `ARG_SPEC` are lost beside them: another conjunct is false at the point, but a
conjunction has no answer where one of its halves has none.
