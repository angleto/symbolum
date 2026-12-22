# 0098. A least period is written out as its clauses, and not named by a constant

- **Status:** accepted
- **Date:** 2026-12-22

## Context

`docs/adr/0066` publishes that the orbit of a triangular map modulo `2^k` has least period `2^e`, as
an existential over `e` with two clauses: `2^e` is a period, and no positive number below it is. It
left the least period of one bit of Rule 30's orbit unproved, because the library did not say that a
least period divides every period. Saying that raises the question first: should the library define
`PERIOD f p` and `LEAST_PERIOD f p`, as Mathlib has `Function.IsPeriodicPt` and
`Function.minimalPeriod`, or prove the lemmas over the clauses written out?

**The count, taken before choosing**, over the 1253 statements of `docs/lemmas.md` at `467c5451`. The
criterion is a statement holding a clause `!t:num. A (t + P) = A t`, found by a script that compares
the two sides of the equation. A sequence with a formula for its value has to be written as a lambda
under a definition, and the lengths below, in characters of the printed statement, count that.

| Statement | written out | with the definitions | shorter by |
|---|---|---|---|
| `TRIANGULAR_LEAST_PERIOD` | 715 | 573 | 142 |
| `RULE_THIRTY_MAP_BIT_PERIOD` | 449 | 404 | 45 |
| `GILBREATH_XOR_ODD` | 230 | 215 | 15 |
| `GILBREATH_ZONE_ODD` | 296 | 281 | 15 |
| `GILBREATH_XOR_PERIODIC` | 180 | 167 | 13 |
| `GILBREATH_ZONE_PERIODIC` | 253 | 240 | 13 |

So six published statements would read shorter with the definitions, one of them by more than a
tenth of its length, and none reads shorter with the clauses written out, which is how they are
written. One of the six says *least*. `TRIANGULAR_LEAST_RETURN` is not among them: its clause is a
return to `n` modulo `2^k`, which is not `f^p(n) = n`, so neither a period of a sequence nor a
periodic point says it. The three over the reals, `COS_PERIODIC`, `SIN_PERIODIC` and
`CIS_PERIODIC`, are not either, since a period on `num` is not one on `real`.

## Decision

**Nothing is defined.** `p` is a period of `f` when `!t. f (t + p) = f t`, and the least one when
also `0 < p` and `!r. 0 < r /\ r < p ==> ~(!t. f (t + r) = f t)`. The lemmas are stated over those
clauses, for `f : num -> 'a` at any type, in `Periods.scala`, and `Complex` publishes them beside
the triangular maps:

- `PERIOD_DIFFERENCE`: if `p` and `p + q` are periods, `q` is. Written as a sum, since `NUM_SUB` is
  truncated;
- `PERIOD_MULTIPLE`: every multiple of a period is one;
- `PERIOD_GCD`: the greatest common divisor of two periods, not both zero, is one. `NUM_BEZOUT` is
  already in the form this needs, `p x = q y + g` or `q x = p y + g`, with no subtraction in it;
- `LEAST_PERIOD_EXISTS`: a sequence with a positive period has a least one;
- `LEAST_PERIOD_DIVIDES`: the least period divides every period;
- `LEAST_PERIOD_PRIME_POW`: if a power of a prime is a period, the least period is a power of that
  prime, with no larger exponent.

The last rests on `NUM_DIVIDES_PRIME_POW`, in `Modular`: a divisor of `p^e` is `p^i` with `i <= e`.
`RULE_THIRTY_MAP_BIT_LEAST_PERIOD` is its instance at two and at one bit of Rule 30's orbit: the
least period of bit `j` from any start is `2^e`, `e <= j + 1`. `RULE_THIRTY_MAP_BIT_PERIOD`, which
says *a* period, keeps its statement.

**The bound `j + 1` is not the best one.** Over `j <= 7` and 32 starts no bit has a least period above
`2^j`, and there is a short argument by hand that none does: bit 0 of the orbit never changes, and
each further bit at most doubles the period of the residue. That sharper bound is not published. It
is stated here so that nobody reads `j + 1` as attained.

**Why, with six statements on the other side.** The gain is concentrated in one statement, and that
one is an instance of a theorem most readers meet through the text above it. What a definition costs
falls on everything else: two rows of `docs/reading-register.md` that somebody has to read, a fold or
an unfold at each of the six proofs and at each use of them, and a constant no search or evaluator
here has a reading of, where all of them read a quantifier and an equation. And the clauses are
already the interface: the period and minimality clauses of `TRIANGULAR_LEAST_PERIOD` are, term for
term, premises of `LEAST_PERIOD_DIVIDES`, which `PeriodsSpec` asserts.

## Alternatives rejected

- **`PERIOD` and `LEAST_PERIOD` as defined relations**, for the reasons above. The strongest thing to
  say for them is that the lemmas of this record would read shorter too, and they would. It is the
  choice to come back to if a development about periodic sequences arrives, and the count above is
  what to take again: it was six statements in 1253, one of them about a least period.
- **A function `minimal_period f`**, Mathlib's form. It needs a value where there is no period, `0`
  there by convention, so every statement about a least period would owe a premise or a reader the
  convention, on top of the cost of the relation.

## Consequences

No constant and no axiom is added; every fact here rests on choice, eta and infinity at most.
A statement that a sequence has some least period stays an existential, and a caller opens it.

These are periods from the start of the sequence. Nothing here is about a sequence that repeats only
from some point on, and nothing is about the centre column of Rule 30, which reads a bit that moves
with the time.

`PeriodsSpec` reads the six statements on every word of length one to six over two values, repeated,
and on `t -> t`, and reads each again without each premise that can be dropped, where it is false.
`TriangularSpec` reads the bit statement against a searched least period at 256 bits and starts.
Those are readings over finite ranges; what settles the statements is the kernel.
