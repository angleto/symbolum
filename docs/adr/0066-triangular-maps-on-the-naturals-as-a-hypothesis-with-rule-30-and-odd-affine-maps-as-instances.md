# 0066. Triangular maps on the naturals as a hypothesis, with Rule 30 and the odd affine maps as instances

- **Status:** accepted
- **Date:** 2026-10-24

## Context

Mycelium card `09bca345` takes strategy 1 of note 917b3939, part 4. Rule 30's map `F`, the
linear map `n XOR 2n` and `n -> 3n + 1` share one structure: bit `j` of the value is bit `j` of
the argument XOR something that depends only on the bits below `j`. Theorems 9, 10 and 12 of
`docs/adr/0064` (the residues of `F^t(n)` depend on those of `n`, `F^t` is injective on them, and
bit `j` is balanced over them) were proved for `F` alone, by inductions that used nothing but
that structure. The card asks for the structure as a hypothesis, the theorems proved once over it,
and the maps as instances.

Two facts about the library decide the form. It has no bitwise operations, so the structure has to
be said with remainders modulo powers of two. And `Modular` already publishes congruences and
`NUM_PRIME_POW_CANCEL`, which is what an odd multiplier needs.

## Decision

**Nothing is declared, as in `0062`, `0064` and `0065`.** A map `f : num -> num` is triangular
when, for every `k`, agreement modulo `2^k` is kept (`m` and `n` agreeing there makes `f m` and
`f n` agree there), and a disagreement first appearing at bit `k` is kept (`m` and `n` agreeing
modulo `2^k` and not modulo `2^(k + 1)` makes `f m` and `f n` do the same). The two clauses are
written out in every statement that assumes them. The second is the bit-level definition said
with remainders: the diagonal of the triangle is full.

**What is published, seven facts in `Triangular` and one in `RuleThirty`**, each compared with its
written statement in `Complex.construct`, with no hypotheses and resting on no axiom beyond the
three of the chain:

- `TRIANGULAR_INJECTIVE` and `TRIANGULAR_OF_INJECTIVE`: triangular is the same as keeping
  agreement modulo every `2^k` and being injective on the residues modulo every `2^k`;
- `TRIANGULAR_COMPOSE` and `TRIANGULAR_ITERATE`: the class is closed under composition and
  iteration;
- `TRIANGULAR_BALANCED`: over the residues modulo `2^(j + 1)`, bit `j` of the value is on as
  often as off;
- `TRIANGULAR_PERIOD`: an orbit back modulo `2^k` after `p` steps is back modulo `2^(k + 1)`
  after `2p`;
- `TRIANGULAR_AFFINE`: `n -> a n + b` is triangular for every odd `a`;
- `RULE_THIRTY_MAP_TRIANGULAR`: Rule 30's map is triangular, from `G_RESIDUES` and `G_INJECTIVE`.

**`RULE_THIRTY_MAP_RESIDUES`, `_INJECTIVE` and `_BALANCED` keep their statements and lose their
proofs**: each is now read off the iterate being triangular. `Triangular` is proved before
`RuleThirty`, which receives its facts. Six lemmas about remainders modulo a power of two that
`RuleThirty` had proved for itself (`MOD_SPLIT`, `MOD_EQ_SPLIT`, `BIT_ABOVE`, `BIT_TOP`, `MOD_ONE`,
`MOD_MOD`) move to `NumberSteps`, which both files instantiate.

## Alternatives rejected

**Bit `j` of the value as an explicit XOR with a function of the lower bits.** It is the
definition the note gives, and it would need a quantifier over functions of `j` bits and an XOR
the library lacks. The remainder form says the same and every instance proves it with the facts
it already has.

**Injectivity as the second clause.** `TRIANGULAR_OF_INJECTIVE` shows it is equivalent, and it is
what the instances prove; but the local form is the one the composition, the balance and the
period are proved from in a line, and it is the property the name describes.

**The linear map `n XOR 2n` as a third instance now.** It needs a construction like Rule 30's
`g`, and the right way to get it is to generalise `g` to the family `l XOR h(c, r)`, which also
serves strategy 2 of the note. That is its own card.

## Consequences

`Complex` publishes eight more facts and declares nothing. `TriangularSpec` reads the hypothesis
off `TRIANGULAR_INJECTIVE` and evaluates it, as the term it is, on maps computed in `Long`: it holds
of `3n + 1`, `n + 1`, Rule 30's map and `n XOR 2n`, and fails of `n / 2`, `2n` and `n * n`, so it
is neither vacuous nor trivial. That each period of an orbit is a power of two follows from
`TRIANGULAR_PERIOD` by an induction on `k` that is not written in the kernel.

## 2026-12-15: Terras' theorem as an instance

**The parity vector of the shortcut
Collatz map is triangular**, which is Terras' theorem, and `TRIANGULAR_BALANCED` read through it
says that the `j`-th step is odd for exactly half of the residues modulo `2^(j + 1)`. Four facts in
`Terras`, over the same two equations of `T` that `CollatzFourier` assumes and read from there:

- `TERRAS_EXISTS`: for every `step`, a `parity : num -> num -> num` with `parity 0 n = n` and
  `parity (SUC k) n = NUM_MOD n 2 + 2 * parity k (step n)`;
- `TERRAS_TRIANGULAR`: under the map's two equations and those two, `parity t` is triangular for
  every `t`;
- `TERRAS_BITS`: with the iterate's equations as well, bit `j` of `parity t n` is `T^j(n) mod 2`
  for `j < t`;
- `TERRAS_BALANCED`: under the shortcut's four equations alone,
  `Sum (\n. COND (NUM_MOD (iterate n j) 2 = 1) (0 - 1) 1) (2^(j + 1)) = 0`.

**Which map, and why not the parity vector itself.** The truncated vector
`Q_t(n) = sum[j < t] 2^j (T^j(n) mod 2)` takes `2^t` values, so it is not injective modulo
`2^(t + 1)` and is not triangular; and a single `Q` with `Q(n) mod 2^t = Q_t(n)` for every `t`
does not exist over `num`, because every orbit from `n > 0` takes infinitely many odd steps, so
`Q(n)` would be a 2-adic integer. `parity t n` is `Q_t(n) + 2^t T^t(n)`: the vector with the
orbit's position written above it, triangular at every level, the vector below bit `t`. That
closed form is not a theorem here; `TerrasSpec` checks it against the published equations for
`t <= 10` and `n < 600`.

**What is reused rather than proved again.** `COMMUTED`, the step `iterate x (SUC t) =
iterate (step x) t` that `CollatzFourier` proved for its shift, is published as
`COLLATZ_ITERATE_FIRST` and is what `TERRAS_BITS` reads; the map's two equations are one text,
`CollatzFourier.ShortcutMap`, which `Shortcut` extends. The odd step is `TRIANGULAR_AFFINE` at
`3 n + 2` with `TRIANGULAR_INJECTIVE`, the induction closes through `TRIANGULAR_OF_INJECTIVE`, and
the balance is `TRIANGULAR_BALANCED` at `parity (j + 1)`. Nothing in `Collatz.scala` says that the
first parities depend on the residue: the rewriting system there is about words, and
`COLLATZ_AFFINE_ON_CLASSES` is about the value over the reals, from the shift and not from the
parities, measured by reading both files' statements on 2026-12-15.

**What the statements were attacked with before they were proved.** In Python, in `scratch/` and so
not kept: the two clauses of triangularity for `k <= 6` over `m, n < 2^(k + 2)`, holding for
`parity t` at `t <= 5`, and failing at the second clause for `t` from 1 to 4 under three controls,
the same recursion over the unshortened map `3 n + 1`, the vector without the orbit above it
(`parity 0 n = 0`), and the recursion without the low bit; bit `j` against `T^j(n) mod 2` and the
closed form, for `t < 8`, `n < 600`; the balance at `j <= 9`, and over `2^j` residues instead, where
the sums for `j` from 1 to 9 are -2, -2, -6, -6, -14, -18, -34, -34, -30, none of them zero.
`TerrasSpec` repeats the readings on the published terms. One control was dropped there: bit `j`
of `parity t n` is `T^j(n) mod 2` at `j = t` as well, so widening `TERRAS_BITS` to `j <= t` is not
a false statement and would not show the bound used.

**What the kernel measured, 2026-12-15.** Inferences: `TERRAS_EXISTS` 3737, `TERRAS_TRIANGULAR`
75452, `TERRAS_BITS` 13634, `TERRAS_BALANCED` 95401, `COLLATZ_ITERATE_FIRST` 605. The three over
the vector rest on choice, eta and infinity; `TERRAS_EXISTS` on choice and infinity only, and
`COLLATZ_ITERATE_FIRST` on no axiom at all. `tools/verify/perturb-terras-triangular.sh`, control
green (6 of 6), then each perturbation red at the step that needed what it took away:

1. `parity 0 n = 0`, with `TERRAS_EXISTS` built from the zero map so that it still proves: the
   base case of `TERRAS_TRIANGULAR` stops at "expected the fact the rewriting was to reach", the
   identity's triangularity rewritten into the zero map's, which is not the goal.
2. The unshortened odd step `step (2 k + 1) = 6 k + 4`: `TRIANGULAR_AFFINE` at `6 n + 4` stops at
   "expected a proof of the implication's antecedent, found NUM_MOD 3 2 = 1", the premise it needs
   being `NUM_MOD 6 2 = 1`, which is false.
3. `TERRAS_BALANCED` over `2^j` residues: the landing on the statement stops at "expected the fact
   the rewriting was to reach", `TRIANGULAR_BALANCED` having given the sum over `2^(j + 1)`.

The log is `scratch/verify/out/terras-triangular.log` of the run, not kept.

**What is still not here**: the stopping-time density Terras derives from it, and anything about a
single orbit. The equivalence as one statement, `m` and `n` agree modulo `2^t` exactly when their
first `t` parities agree, was listed here too until 2026-12-22, for want of a lemma reading agreement
modulo `2^t` bit by bit. That lemma is `NUM_MOD_POW_BITS` now, and the equivalence is
`TERRAS_PARITIES`: these two theorems, that lemma, and no parity vector in the statement.

## 2026-12-15: the least period of an orbit, and Rule 30's bits

Both statements had been proved by hand only. Four facts more, published the same way and resting on choice, eta and
infinity:

- `TRIANGULAR_RETURN_DIFFERENCE`: back modulo `2^k` after `p` steps and after `p + q` is back
  after `q`, since `f^q` keeps the agreement of `f^p(n)` with `n`;
- `TRIANGULAR_LEAST_RETURN`: for every `k` and `n` there is `e <= k` such that the orbit is back
  modulo `2^k` after `2^e` steps and after no positive `q < 2^e`. By induction on `k` from
  `TRIANGULAR_PERIOD`: the first return modulo `2^(k + 1)` is `2^e` when the orbit is already back
  there after `2^e`, and `2^(e + 1)` otherwise, because a return at `q` strictly between `2^e` and
  `2^(e + 1)` would leave `q - 2^e`, positive and below `2^e`, as a return modulo `2^k`;
- `TRIANGULAR_LEAST_PERIOD`: the same `e` as the period of the whole sequence `t -> f^t(n)` modulo
  `2^k`: `2^e` is a period from `t = 0`, and no positive `q < 2^e` is a period;
- `RULE_THIRTY_MAP_BIT_PERIOD`: for every `j` and every start `n`, there is `e <= j + 1` with
  bit `j` of `F^(t + 2^e)(n)` equal to bit `j` of `F^t(n)` for every `t`; at `n = 1` this is the
  column `j` of the rows read as numbers.

**How "the least period is a power of two" is stated.** As an existential over the exponent with
two clauses, `2^e` is a period and nothing positive below it is, rather than through a constant
naming the least period. The library has no least-element operator over a predicate on `num`
(`NUM_LEAST` gives existence of a least witness, not a term for it), and a defined constant would
be a row in `docs/reading-register.md` and a definition to read, for a statement the two clauses
already make exact: a sequence whose least period is `L` is one with `L` a period and no smaller
positive period, so "for some `e`, `2^e` is the least period" is what the existential says. The
weaker statement first asked for, `f^(2^k)(n) = n` modulo `2^k`, follows from it (`2^k` is a
multiple of `2^e`) and was not published, because it is weaker: it names a period and not the
least one, and getting from it to "the least period is a power of two" needs the least period to
divide every period and a divisor of `2^k` to be a power of two, the two steps the next paragraph
finds missing.
`TRIANGULAR_LEAST_RETURN` is published beside the sequence form because its minimality clause is
the pointwise one, a return to `n` itself, from which the sequence form follows in a few lines.

**What Rule 30's corollary does not say.** That bit `j` has *a* period `2^e`, `e <= j + 1`, which
is the corollary as it was first stated by hand. That its **least** period is a power of two is stronger and
true (a least period divides every period, and every divisor of `2^e` is a power of two), and
`TriangularSpec` reads it over `j <= 7` and 32 starts without proving it. It needs two things the
library does not have in that form: that the periods of a sequence periodic from its start are
closed under difference, which with `NUM_BEZOUT` puts the greatest common divisor of two periods
among them; and that a divisor of `2^e` is `2^i` for some `i <= e`, which is absent (no lemma of
the shape `NUM_DIVIDES d (NUM_POW p e) ==> ?i. ...` in `docs/lemmas.md` on 2026-12-15, the grep
seeing the five lemmas of the converse shape `NUM_DIVIDES (NUM_POW ...)` as its control). The
orbit's own least period needs neither, because triangularity gives the halving argument above.

**How the statements were attacked.** `TriangularSpec` reads the published bodies with an
evaluator in `Long`, whose wrap-around is arithmetic modulo `2^64` and so exact on residues
modulo `2^k`, against least periods found by search without the statements: four triangular maps,
`k <= 7`, 16 starts, 512 cases, with the body true at the searched `e` and false at `e + 1`
(minimality, counted where `e + 1 <= k` so the bound on `e` is not what fails) and at `e - 1`
(periodicity); and false at every `e` for `n -> (n + 1) mod 3`, whose least period modulo 4 is 3.
`TRIANGULAR_RETURN_DIFFERENCE` reads true on the four maps and false on halving. Rule 30's bits:
256 cases, the body false at `e - 1` in 191 of them.
`tools/verify/perturb-triangular-least-period.sh` weakens three hypotheses, and on 2026-12-15 each
proof stopped at the step that needed what was taken away: `TRIANGULAR_RETURN_DIFFERENCE` without
the return at `p`, `TRIANGULAR_LEAST_PERIOD`'s minimality without `0 < q`, and Rule 30's bit read
through the orbit modulo `2^j` rather than `2^(j + 1)`; the control was green.

## 2026-12-22: the least period of a bit is proved

Both steps the section above finds missing are in the library: `LEAST_PERIOD_DIVIDES` and
`NUM_DIVIDES_PRIME_POW`. `RULE_THIRTY_MAP_BIT_LEAST_PERIOD` says that the least period of bit `j` of
the orbit, from every start, is `2^e` with `e <= j + 1`. `docs/adr/0098` is the record, and it keeps
the form chosen here, the clauses written out and no constant, after counting what a definition
would shorten.
