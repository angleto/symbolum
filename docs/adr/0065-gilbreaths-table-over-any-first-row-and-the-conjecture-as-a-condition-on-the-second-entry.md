# 0065. Gilbreath's table over any first row, and the conjecture as a condition on the second entry

- **Status:** accepted
- **Date:** 2026-10-24

## Context

Mycelium card `ddd1ba96` follows note 917b3939, whose section 5.2 measures why Gilbreath's
conjecture holds as far as anyone has computed: the table of absolute differences of the primes
starts every row after the first with 1, and the note locates the reason in a head of 0s and 2s
behind that 1, which a large value arriving from the right is absorbed into when the head keeps
producing 2s. The card asks for the part of that account that is a theorem, in the kernel, so that
what is proved and what is measured are separated where a reader can see the line.

Two facts about the library decide the form. It has no enumeration of the primes, so nothing here
can be about the primes' own table. And it has no absolute value on the naturals, while the
truncated subtraction `NUM_SUB` is in `Peano` with the lemmas a proof needs.

## Decision

**Nothing is declared, as in `0062` and `0064`.** Every statement is over a table
`d : num -> num -> num` satisfying one equation,

    d (SUC k) i = NUM_SUB (d k (i + 1)) (d k i) + NUM_SUB (d k i) (d k (i + 1))

which is `|d k (i + 1) - d k i|` written with the truncated subtraction, one of the two terms being
0. `GILBREATH_EXISTS` gives such a table for every first row, by the recursion theorem at the type
of a row, so no statement is vacuous.

**What is published, six facts**, each compared with its written statement in `Complex.construct`,
with no hypotheses and resting on no axiom beyond the three of the chain:

- `GILBREATH_EXISTS`: a table exists for every first row;
- `GILBREATH_FRONT`: a row starting with 1 passes a 1 on exactly when its entry at position 1 is 0
  or 2;
- `GILBREATH_EQUIVALENT`: when the second row starts with 1, every row after the first starts with
  1 exactly when position 1 holds 0 or 2 in every row after the first;
- `GILBREATH_EVEN`: if every entry from position 1 on is even in a row, so it is in the next. Over
  the primes every gap after the first is even, so from the second row on the condition of
  `GILBREATH_EQUIVALENT` is "position 1 is at most 2";
- `GILBREATH_HEAD`: a row starting with 1 and followed by `n + 1` entries in `{0, 2}` gives a next
  row starting with 1 and followed by `n` such entries. On `{0, 2}` the absolute difference is the
  sum modulo 4, which is why the head is closed under the step;
- `GILBREATH_WINDOW`: a head of `n` guarantees the 1 for the next `n` rows.

**The conjecture is not among them, and the line between the two is stated.** What is proved is
that the 1 survives exactly as long as a head survives; whether a head survives forever over the
primes is the conjecture, and the measurements of note 917b3939 section 5.2 are about that question
and remain measurements. They are not copied here: the note holds them with the scripts that
reproduce them.

## Alternatives rejected

**An absolute value on the naturals as a constant.** It would be a declaration, a row in
`docs/reading-register.md`, and lemmas reducing it to `NUM_SUB` anyway; the sum of the two
truncated subtractions is the definition written out where it is used.

**The table over the integers.** The entries are naturals and the step never leaves them, and the
integers would put an embedding between every statement and the table it is about.

**A head stated as a list or a finite set.** "Positions `1 .. n` hold 0 or 2" is a bounded
quantifier over the naturals and needs nothing the library lacks.

## Consequences

`Complex` publishes six more facts and declares nothing. `Gilbreath` sits beside `RuleThirty` for
that file's reason, and the steps over the naturals the two share, which `RuleThirty` had written
for itself, are now `NumberSteps`, which both instantiate. `GilbreathSpec` checks that the
existence theorem exhibits exactly the equation the other five assume, and reads the equation off
the published statement to compare it with the table of the first 400 primes.

## 2026-11-11: the bound, Chase's Lemma 3.2 and the counted ladder

Card `538f5094`. Six facts more, over the same tables and published the same way, with no
hypotheses beyond the table's equation and resting on choice, eta and infinity like the rest. Two
abbreviations are written out in every statement rather than declared, for the reason the first
alternative above gives: `M k n D` is "positions 0 to `n` of row `k` are at most `D`",
`!i. i <= n ==> d k i <= D`; and `B k n D m` is "every run of `m` consecutive entries in `{0, D}`
inside those positions is all zeros", the statement in which Chase's "the longest block of entries
in `{0, D}` containing a `D` has length `L`" is the case `m = L + 1`:

- `GILBREATH_BELOW`: `M k (SUC n) D ==> M (SUC k) n D`, since `|x - y| <= D` when `x, y <= D`;
- `GILBREATH_BELOW_ROWS`: `M k (n + j) D ==> M (k + j) n D`, the same over `j` rows;
- `GILBREATH_SHRINK`: `M k (SUC n) D /\ B k (SUC n) D (SUC m) ==> B (SUC k) n D m`, Chase's
  inductive step: along a run of row `k + 1` in `{0, D}`, the entries above all share the
  membership of `{0, D}` of the first one, so either they are all in it and all zero, or no
  difference can be `D`;
- `GILBREATH_DROP`: `M k n D /\ B k n D 1 ==> M k n (NUM_SUB D 1)`;
- `GILBREATH_RUNG`: `M k (n + L) D /\ B k (n + L) D (SUC L) ==> M (k + L) n (NUM_SUB D 1)`, which is
  Lemma 3.2 of Chase, *A random analogue of Gilbreath's conjecture*, in this window form;
- `GILBREATH_LADDER`: `c` rungs, the bound lowered by one per rung, row `r (SUC s) = r s + l s`,
  window `w s = w (SUC s) + l s` and the runs of stage `s` bounded at `NUM_SUB D s` by
  `SUC (l s)`; when the bound left after `c` rungs is at most 1, the entry at row `r c + w c`,
  position 0, is at most 1.

**What this replaces.** The paper proof in Mycelium note 917b3939, section 5.2, leaned on two
published lemmas, and both are now theorems here. Lemma 3.2 of Chase, *A random analogue of
Gilbreath's conjecture* (arXiv 2005.00530 v3), is `GILBREATH_RUNG`: its statement, read in the TeX
source on 2026-11-11, is that for non-negative integers with maximum `d` whose longest
`{0, d}`-block containing a `d` has length `L` at most one less than their number, `L` rows of
differences bring the maximum to at most `d - 1`; its proof is the induction `GILBREATH_SHRINK`
makes precise, and the step it calls easy to see is the membership argument above. The
inheritance lemma of Chase, Hunter and Tao, *Gilbreath's conjecture: a Cramér random model and a
deterministic analysis* (arXiv 2607.08712 v1), part (ii), that a block valued in `{0, ..., d}`
passes that to every block below it, is `GILBREATH_BELOW_ROWS`; at `d = 1` it is the heredity of
`{0, 1}` the ladder ends on. The note numbers that lemma 3.7; the TeX labels it `succ-lemma`,
and the number was not checked against a compiled copy.

**What the statements were attacked with before they were proved.** A random check in Python, run
in `scratch/` with seed 538 and so not kept here, over tables of absolute differences of 2 to 30
entries and bounds 0 to 6. These figures are that run's, a photograph: no failure in
271 901 cases of `GILBREATH_RUNG`, 331 901 of `GILBREATH_SHRINK` and 16 406 ladders, and three
controls that must fail and did: the rung read one row too early, `M (k + L - 1) (n + 1)`, false in
20 734 of 256 566; `GILBREATH_SHRINK` without the window bound, false in 17 669 of 299 334; the
ladder stopped at a bound of 2, false in 1279 of 18 356. A rung with `L` runs in place of
`SUC L` is not a control: it is a stronger hypothesis and a weaker true statement.
`GilbreathSpec` reads the published `GILBREATH_RUNG` and `GILBREATH_LADDER` with an evaluator and
compares their hypotheses with the informal ones written without the statements, and
`tools/verify/perturb-gilbreath-ladder.sh` weakens three hypotheses and shows each proof stop.

**Two choices a reader meets.** The ladder's functions are `r`, `l` and `w` rather than the card's
`t`, `L` and `n`, because `B` binds `t` and `j` and a row written `t s` inside it would be
captured. And `ComplexKit.induct` takes the step's variable when a caller names it: left to
`Logic.stripForall` it is named by type, `n` for a number whenever the body leaves `n` free, which
handed `GILBREATH_BELOW_ROWS` its own window as the induction variable and was refused when the
window was generalised.

**What is still not here** is unchanged by this: the primes, and the conjecture. The ladder says
that a first row whose blocks shrink as its hypothesis asks gives a 1 or a 0 where it lands; that
the primes' table satisfies such a hypothesis at every depth is not proved here.

## 2026-11-11: the table over the primes

Card `c30eae79`. Nine facts more, published the same way, which carry the ladder above to the primes. Nothing
here declares a constant: the primes enter as a hypothesis on a function `p`, and the normalised
table as a hypothesis on a function `f`, so a statement says in its own text which list and which
table it is about. Writing `E(p)` for `p 0 = 2 /\ (!n. NUM_PRIME (p (SUC n)) /\ p n < p (SUC n) /\
(!m. p n < m /\ m < p (SUC n) ==> ~NUM_PRIME m))`, each entry the least prime above the one before:

- `GILBREATH_PRIMES_EXIST`: `?p. E(p)`, by the recursion theorem with each entry chosen by `select`
  among the primes above the last, which Euclid's theorem (`NUM_PRIME_UNBOUNDED`) and the least
  number principle make inhabited;
- `GILBREATH_PRIMES_ALL`: `E(p) ==> NUM_PRIME q ==> ?n. p n = q`, so `E` lists every prime and
  nothing else, in order;
- `GILBREATH_PRIMES_START`: `E(p) ==> p 1 = 3 /\ p 2 = 5`, 3 and 5 being prime and 4 not;
- `GILBREATH_PRIMES_GAPS`: every gap after the first, `NUM_SUB (p (SUC (SUC n))) (p (SUC n))`, is
  even and at least 2, a prime above 2 being odd;
- `GILBREATH_NORMALISED`: over any table whose second row is even and at least 2 from position 1
  on, every `f` with `f 0 i = NUM_SUB (NUM_DIV (d 1 (SUC i)) 2) 1` and
  `f (SUC k) i = NUM_DIV (d (SUC (SUC k)) (SUC i)) 2` satisfies the table's equation. That is the
  informal `f(k, i) = b_k(i + 1)`, with `b_0(j) = (p_(j+2) - p_(j+1))/2 - 1` and
  `b_r(j) = d_(r+1)(j)/2`, primes 1-indexed there and 0-indexed here;
- `GILBREATH_NORMALISED_EXISTS`: every table has such an `f`, the witness being
  `\k i. NUM_SUB (NUM_DIV (d (SUC k) (SUC i)) 2) (NUM_SUB 1 k)`, which takes 1 at row 0 and nothing
  after; with `GILBREATH_EXISTS` and `GILBREATH_PRIMES_EXIST` it makes every hypothesis of the
  three below satisfiable except the ladder's, so none of them is vacuous by its setting;
- `GILBREATH_PRIMES_CONE`: over the table whose first row is `p`, with `E(p)` and `f` as above, a
  ladder for `f` from row 0 with window `n`, `1 <= n`, gives `d (SUC n) 1 = 0 \/ d (SUC n) 1 = 2`;
- `GILBREATH_PRIMES_FRONT`: in the same setting, ladders for every window from 1 to `R` give
  `d k 0 = 1` for every `k` from 1 to `R + 2`;
- `GILBREATH_PRIMES_CONJECTURE`: ladders for every window from 1 on give `!k. 0 < k ==> d k 0 = 1`,
  the left side of `GILBREATH_EQUIVALENT`, which is the conjecture.

**Why the shift.** The table over the primes does not halve at position 0: its first gap, 3 - 2, is
odd, and `b_k(i)` read from position 0 fails the table's equation wherever position 1 of the row
above holds 2. Read from position 1 every entry it touches is even, and halving commutes with the
absolute difference of two even numbers. The cost is the first row: `f 0` is the halved second row
less one, and the 1 taken from both sides of a difference leaves it as it was only because every
gap after the first is at least 2.

**Two shapes the kernel forced.** The ladder's hypothesis is written by the same `staged` as
`GILBREATH_LADDER`, now taking the table's name, and inside the statements it is not parenthesised,
so its three conjuncts sit at the same level as the rest of the hypothesis; read as a formula that
changes nothing. And `GILBREATH_PRIMES_EXIST` rests on choice and infinity and not on eta: it
settles no comparison over the reals, and `GilbreathSpec` asserts that set rather than the three
the other eight rest on.

**Two lemmas proved on the way and not published**, in `Gilbreath.Lemmas` and checked against their
text before each use: every entry of the list is at least its index plus 2, and every row after the
first of a table whose second row is even from position 1 is even from there too, which is
`GILBREATH_EVEN` by induction on the row.

**What the statements were attacked with before they were proved.** A check in Python, in
`scratch/` and not kept, over the first 400 primes and 200 rows of their table: the shifted table
satisfied the equation at all 10 000 entries of rows and positions 0 to 99 and the unshifted one
failed at 46, every one at position 0; and a ladder built from Chase's `L` at each stage fitted
every window from 1 to 119, its entry at most 1 each time. These are a photograph. `GilbreathSpec`
reads the published `GILBREATH_NORMALISED` and `GILBREATH_PRIMES_CONE` with its evaluator against
the table written from the account, with the unshifted table, a first row with an odd gap and the
ladders one row short as controls that come out false, and
`tools/verify/perturb-gilbreath-primes.sh` weakens three hypotheses and shows each proof stop.

**What is still not here** is the one thing the nine leave open by construction: that the ladder
certifies every window over the primes. `GILBREATH_PRIMES_CONJECTURE` assumes it, so what the
kernel now holds is the reduction of the conjecture to that hypothesis, and nothing about whether it
holds.

## 2026-12-15: the table modulo 2 is Pascal's triangle, and the factor map onto the Pascal map

Three facts more, over the same tables, derived in `GilbreathPascal.scala` and published by
`Complex` beside the others; a file of its own because what it reads is `RuleFamily`'s Pascal map as
well as this table, and so that it is read in one place. Writing `odd e` for `NUM_MOD e 2 = 1` and
`bit j y` for `NUM_MOD (NUM_DIV y (NUM_POW 2 j)) 2 = 1`, the text `PASCAL_MAP_BITS` uses:

- `GILBREATH_XOR`: `odd (d (SUC k) i) = ~(odd (d k i) = odd (d k (i + 1)))`, row `k + 1` modulo 2
  the XOR of neighbours in row `k`;
- `GILBREATH_PASCAL`: `NUM_MOD (d k i) 2 = NUM_MOD (NUM_SUM (\m. NUM_CHOOSE k m * d 0 (i + m))
  (SUC k)) 2`, the whole table modulo 2 read off row 0 through Pascal's triangle, which is
  `GILBREATH_EVEN` generalised from "even stays even";
- `GILBREATH_PASCAL_MAP`: for every `g` satisfying the Pascal map's equations and every `iterate`
  of `g F F`, if `bit j x = odd (d 0 i)` whenever `i + j = w`, then
  `bit j (iterate x k) = odd (d k i)` whenever `i + j = w /\ k <= j`.

**Why the bridge is to `PASCAL_MAP_BITS` on a window, and not rows as functions `num -> bool`.**
Measured first, what the library had: binomial coefficients on `num` with Pascal's rule and the zero
above the diagonal (`Peano`), sums on `num` with splitting and congruence below a bound (`Peano`),
the sum of two families (`Primes`), and the Pascal map only as a map on the naturals, through its
bits. A row-level statement over functions `num -> bool` would have needed nothing of `RuleFamily`
and would not have been a factor map onto anything the library holds; the binomial form is that
statement already, and it is `GILBREATH_PASCAL`. The bridge reads the map the library has. The
orientation is the one thing it has to settle: an entry of the table reads its right neighbour,
`i + 1`, and a bit of the map reads the bit below, `j - 1`, so the window of row 0 is written
backwards, position `w - j` into bit `j`. And the map reads nothing below bit 0, where the table
reads position `w + 1`, outside the window: each iterate is exact on one bit fewer, and `k <= j` is
exactly the triangle of entries `(k, i)` with `i + k <= w` that the window determines. The bits of
`x` above `w` are left free, which is what makes the statement a factor map rather than a coding.

**Proved on the way and not published**, in `GilbreathPascal.Lemmas`, each checked against its text
before use: `|a - b|` and `a + b` have one parity; the parity of a sum is that of the sum of the
remainders; a sum is odd exactly when one summand is; and Pascal's rule summed against a row,
`NUM_SUM (\m. C (SUC k) m * r (i + m)) (SUC (SUC k))` being exactly the sum of row `k` from `i` and
from `i + 1`, over the naturals and not only modulo 2. Two private copies of `eitherOrder`, in
`Gilbreath` and `Triangular`, became one in `NumberSteps` when this was the third reader; the
derivations that used them are unchanged.

**What the statements were attacked with before they were proved.** A check in Python, in
`scratch/` and not kept, over 3000 random first rows of 2 to 30 entries: the XOR at 462 023 entries,
the binomial sum at 509 810, and the bridge at 189 034 bits inside the triangle, none false; the
bridge read at `k = j + 1` was false at 9862. `GilbreathPascalSpec` reads the three published
statements with an evaluator over 400 tables each: PASCAL holds at all 10 867 entries and XOR at
every one with a right neighbour, both agree with the parity and the binomial sum computed without
them, and on a table of products of neighbours they are false at 2868 and 5131; the bridge holds at all 400 windows with
`iterate` the iterates of `n XOR 2 n`, read one step outside the triangle it is false at 564 bits,
and a window with one bit flipped is refused all 400 times. Each of the three rests on choice, eta
and infinity, and nothing is asserted or declared. `tools/verify/perturb-gilbreath-pascal.sh`
weakens three, and on 2026-12-15 each stopped the proof with a definite refusal: the bridge one step
outside the triangle at the step writing `j` as `k + (j - k)` ("expected a proof of the
implication's antecedent, found `k <= SUC j`"); the window without its lowest bit at the base of the
induction, `LINARITH` having searched to the end for `1 <= j`; and `GILBREATH_PASCAL`'s sum one
term short at the base, which then claims every entry of row 0 even, as a refused transitivity. A
first version of the third shortened every sum, Pascal's rule against a row included, and stopped on
`Linarith`'s search budget, which that procedure says is no evidence; it was replaced.

**What is still not here.** Lucas' theorem modulo 2 was, until 2026-12-22: it is `LUCAS_TWO` now,
`C(k, m)` is odd exactly when every bit of `m` is a bit of `k`, proved in `Parity.scala` by halving
both arguments (`docs/adr/0099`). What it makes of `GILBREATH_PASCAL`, the sum of the entries
`d(0, i + m)` over the `m` whose bits are bits of `k`, follows from the two and is not written as a
statement; and Lucas' theorem modulo any other prime is not proved. And nothing about the primes beyond
`GILBREATH_EVEN`: their table is even from position 1 on in every row after the first, so modulo 2
the factor map sees only the first column, and the conjecture is not a statement about parity.

## 2026-12-15: which zones of 0s and 2s die out

Seven facts more, published by `Complex`
from `GilbreathZones.Statements`, a file of its own beside `Gilbreath.scala` that reads that file's
equation and its "0 or 2" rather than writing them again. Halved, a zone of 0s and 2s follows the XOR
of right neighbours, and the two claims are about that rule: a zone of period `2^m` is all 0
after `2^m` rows, and one of odd period that is not constant never is.

**The decision is two layers rather than one statement on `d`.** The rule is stated over a table
`z : num -> num -> bool`, `z (SUC k) i = ~(z k i = z k (i + 1))`, "is 2" read as true, and the two
claims are proved there; then a bridge carries them to `d`. The alternative, the whole argument on
`d` with `{0, 2}` hypotheses at every entry, was rejected because the iterate identity is a
tautology in four atoms over `bool` and a case split over four pairs of numerals at every step over
`num`, and because the rule over `bool` is the object the next questions are about (a period
`2^a b`, and a zone of finite width), which a statement on `d` would hide behind the table's
equation. `num` taken modulo 2 was rejected for the same reason as an absolute value was: it would
put `NUM_MOD` between every statement and the rule.

- `GILBREATH_XOR_EXISTS`: a table of the rule exists for every first row;
- `GILBREATH_XOR_ITERATE`: `z (k + 2^m) i = ~(z k i = z k (i + 2^m))`, the iterate identity, which
  is `(1 + x)^(2^m) = 1 + x^(2^m)` over GF(2) read on rows; by induction on `m`, the claim at `m`
  read three times and the middle pair cancelling;
- `GILBREATH_XOR_PERIODIC`: a row with `z k (i + 2^m) = z k i` for every `i` has row `k + 2^m` all
  false;
- `GILBREATH_XOR_ODD`: `NUM_MOD p 2 = 1`, row 0 with period `p`, and some `i` with
  `~(z 0 (i + 1) = z 0 i)` give every row a true and a false entry;
- `GILBREATH_ZONE_XOR`, the bridge: over `d`, two neighbours in `{0, 2}` give the entry below in
  `{0, 2}`, and 2 exactly when they differ;
- `GILBREATH_ZONE_PERIODIC`: a row `k` of `d` in `{0, 2}` with period `2^m` has row `k + 2^m` all 0;
- `GILBREATH_ZONE_ODD`: a row `k` of `d` in `{0, 2}` with odd period `p` that is not constant has a
  2 in every row `k + j`.

**The odd case needs no polynomials.** The task expected `x^p - 1` squarefree over GF(2), and the
library has no polynomial ring over GF(2) to say it in. It is not needed: the rule keeps a period;
a constant false row has a row above it whose neighbours agree, a constant true row an alternating
one; and an alternating row has no odd period, since with `p = 2 q + 1` the period puts `f 0` at
`2 q + 1` and alternation puts `~f 0`. So a constant row at any depth makes row 0 constant, by
induction on the depth. Five lemmas on the way, in `GilbreathZones.Lemmas` and checked against
their text before each use, carry those steps and the heredity of `{0, 2}` down a zone.

Nothing is asserted and nothing is declared. Six of the seven rest on choice, eta and infinity;
`GILBREATH_XOR_EXISTS` settles no comparison and rests on choice and infinity alone, as
`GILBREATH_PRIMES_EXIST` does, and `GilbreathZonesSpec` asserts the measured sets.

**What the statements were attacked with before they were proved.** A check in Python, in
`scratch/` and not kept, over every row of period dividing `2^m` for `m` up to 4, 65 814 rows: none
alive at row `2^m`, and 32 906 of those whose smallest period is `2^m` alive one row earlier; every
non-constant row of odd period up to 15, 43 674 rows, with no constant row in 200; of the rows of
period 6, 10 and 12, only those of smallest period 1 or 2 dead after 200 rows (4, 4 and 16), which
is the `2^a b` case and not stated here; and of the 625 rows over `0 .. 4` with period 4, 88 not
all 0 at row 4, so the hypothesis that a zone is 0s and 2s is not idle. These are a photograph.
`GilbreathZonesSpec` reads the published statements with an evaluator over tables computed in the
test, against the informal hypotheses written without them, with controls that must come out false:
period 3 never dies at any `2^m`, the row one too early is alive, a non-constant row of period 4
fails the oddness and dies, and `(1, 3)` breaks the bridge. `tools/verify/perturb-gilbreath-zones.sh`
weakens three hypotheses and shows each proof stop.

**What is still not here.** A zone of finite width, which is what a zone of the primes' table is:
every statement asks the whole row to be 0s and 2s and periodic, and the cone version, a window of
`n + 2^m` entries giving `n` entries `2^m` rows down, is the next statement and is not made. Nor
the period `2^a b` with `b > 1` odd, which the attack above shows behaving like `b` after `2^a`
rows. Both are open, and neither needs more than the rule and the bridge published here.
