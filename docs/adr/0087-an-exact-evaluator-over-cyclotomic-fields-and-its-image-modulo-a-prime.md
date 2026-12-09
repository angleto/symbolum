# 0087. An exact evaluator over cyclotomic fields, and its image modulo a prime

- **Status:** accepted
- **Date:** 2026-12-08

## Context

The repository had two evaluators for an `Expr`, and both approximate: `Expr.eval` over doubles,
and `Precise` at a chosen number of digits (`docs/adr/0011`). For a screen that compares a
candidate with an integer, an approximation means deciding how close is equal, and the one screen
that does that, `CollatzScreen`, decided it by rounding to the nearest integer. Two consequences,
both measured on 2026-12-08 at `7.0`:

- **Past `2^53` the screen refused outright**, by name, because a double no longer holds
  consecutive integers apart. Its own header said removing the bound needed an exact evaluator and
  that the repository had none.
- **Below `2^53` it rounded a wrong candidate onto the truth.** `T(n) + 3/10`, the one-step closed
  form plus three tenths, came back `Agreed(4)` on every class mod two. `CollatzScreenSpec` now
  holds that candidate, and the test was run against the rounding screen first and failed with
  exactly that message.

The candidates this screen exists for are not rational expressions. `CollatzSeries.symbolic(k)` is
written with parity projectors `(1 ± cos(pi x)) / 2`, and at an integer `n` it takes
`cos(pi n / 2^j)` for `j` up to `k`: irrational one at a time from `j = 2`, and the sum a whole
number. A rational evaluator would refuse the closed forms the screen was written for.

There was a second reason to want exactness, which is the graphics cards measured the same day
(a prototype outside the repository, on a GTX 1050): a screen over many candidates ran fifty-one
times faster there than on eight cores, with the cores shared with a load average near twenty so
that the figure is an upper bound, and two times faster when each thread ran a different
candidate. It pays only in integer arithmetic of one machine word and only
when every thread of a group runs the same candidate. The proof search itself is symbolic and
branching, and is not that shape; screening many candidates at many points is.

## Decision

A third evaluator, `Exact`, in `modules/core`, over one fragment and two arithmetics.

**The fragment** is sums, differences, products, quotients and whole powers of rationals, and
`sin`, `cos` and `tan` of rational multiples of pi. Everything in it is an element of a cyclotomic
field, `cos(pi a / b) = (w^a + w^-a) / 2` with `w` a root of unity of order `2b`, so every answer is
a rational number or a proof of irrationality. Outside it the evaluator refuses with a closed set of
reasons, `Exact.Refusal`, and each is a fact about the fragment: a transcendental value, a power
that is not whole, a literal held inexactly, pi anywhere but inside a trigonometric argument.

**The field arithmetic**, `Cyclotomic`, holds an element in the power basis of its field, reduced
by the cyclotomic polynomial after every product. The reduction is what makes the representation
unique, so zero and rationality are read off the coefficients, and inverses come from the extended
Euclidean algorithm against the irreducible modulus. `CollatzScreen` uses this one, and its
comparison with iteration is an equality of numbers.

**The modular arithmetic**, `Exact.Modular`, computes the same value modulo a prime `p`, sending
roots of unity to a compatible family of roots in `F_p` taken from one element of the largest
smooth order dividing `p - 1`. That is a ring homomorphism, so the residue is the exact value
reduced, and `ExactSpec` checks exactly that over generated expressions, rational and irrational.
The standard prime is `15 * 2^27 + 1`: below `2^31`, so a product of two residues fits in sixty-four
bits, with roots of every order `2^(j+1)` the projectors need.

Two bounds, both stated in the resource they protect. `Exact.Budget` is a size in bits, estimated
before a power or a product is attempted. `Exact.MaxOrder` is the order of the largest field the
arithmetic enters, **including the field two elements meet in**, which is the least common multiple
of their orders: the first version bounded only the roots it was asked for, and a generated
expression mixing cosines with denominators up to twelve reached order 27 720 and held a property
test for two minutes. Measured that day, one dense product cost 45 ms at order 512, 205 ms at 1024
and 1.6 s at 4096, so the bound is 1024, which admits the projectors up to nine steps.

## The alternatives, and why not

**Rationals only.** Simpler, and it refuses `CollatzSeries.symbolic(3)`: the screen's own shipped
form would have become a refusal. Niven's theorem gives the five rational values of `cos(pi q)` and
the evaluator uses them first, but they cover two steps and not three.

**Arbitrary precision with a rounding rule.** `Precise` at a thousand digits would pass every
example above. It would still be deciding equality by closeness, and a candidate off by
`10^-1001` would agree. The cost of exactness here is small because the fragment is algebraic.

**Residues alone.** Fast, and the form a GPU runs. But two residues that agree are an indication,
not an equality, and the screen reports `Disagrees` and `Agreed` as facts about the candidate. The
residues are the second arithmetic, checked against the first, not a replacement for it.

**A computer algebra library.** The repository takes no dependency for what is a few hundred lines,
the same choice `Arbitrary` made, and the fragment is narrow enough that the whole of it is checked
here.

## Consequences

- `CollatzScreen.Disagrees` carries the candidate's exact value, rational or irrational, never a
  rounded integer, and `CollatzScreen.NotExact` carries the evaluator's refusal. The bound
  `CollatzScreen.Exact`, `2^53`, is gone: the spec compares at `2^80 + 5`.
- A variable the screen does not substitute is `NotEvaluable`, as a division by zero is: the
  candidate has no value there, which is not a refusal of the fragment.
- `Discovery` is unchanged and keeps its two stages. Whether a third, exact stage belongs there is
  a question about the candidates a generator will produce, which is open work rather than this
  decision.
- Nothing in the repository runs the modular arithmetic on a GPU, and nothing should depend on one.
  What the modular arithmetic gives a GPU port is a specification it can be checked against, the
  same evaluator on the same expressions.
- `Exact.Handled` and `Exact.Declined` are held to the module's node types by `ExactSpec`, as
  `Precise`'s lists are by `PreciseSpec`, so a node added later fails there until it is placed.
