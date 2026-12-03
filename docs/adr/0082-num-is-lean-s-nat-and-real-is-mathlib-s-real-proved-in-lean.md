# 0082. `num` is Lean's `Nat` and `real` is Mathlib's `ℝ`, proved in Lean

- **Status:** accepted on 2026-12-03 by the owner, who had not read it; a reading is still owed
- **Date:** 2026-12-03
- **Extends:** `docs/adr/0081`

## Context

An export that two kernels accept says that Symbolum's constants satisfy what Symbolum proved of
them, under Symbolum's names. It does not say that `Sym.NUM_ADD` is the addition a Lean user means
by `+`, or that `Sym.real_lt` is the order of `ℝ`. A reader who wants to cite a theorem of this
repository from Lean needs that, and `docs/adr/0081` left it as "a later step that will need these
exports first".

It also left a gap it named: neither checker prints a statement faithfully, so a reader of what was
proved had the record and Symbolum's own printing rather than a Lean one.

## Decision

**An alignment is a Lean file proving that a Symbolum type, with its operations, is the Lean one.**
Two of them, as resources of `modules/lean`:

- `AlignNat.lean`, in core Lean: `ofNat : Nat → SymT.num` by recursion through `SUC`, injective by
  `NUM_SUC_INJECTIVE` and `NUM_SUC_NOT_ZERO`, surjective by `NUM_INDUCTION`; `+`, `*` and `<`
  carried across it by the recurrences Symbolum proved. Then `NUM_LT_TOTAL`, `NUM_ADD_SYM` and
  `NUM_MUL_DISTRIBUTE` are read as theorems about `Nat`.
- `AlignReal.lean`, over Mathlib: `SymT.real` made a `Field`, a `LinearOrder`, an
  `IsStrictOrderedRing` and a `ConditionallyCompleteLinearOrder` out of the sixteen laws, and
  `ConditionallyCompleteLinearOrderedField.inducedOrderRingIso` taken to `ℝ`, which is unique. Then
  `ADD_LE` and `LE_BELOW_EVERY_POSITIVE` are read as theorems about `ℝ`.

**Neither reasons about how the type was built.** What is used is what Symbolum proved, as the
export carries it: Peano's facts determine the naturals up to isomorphism, and the sixteen laws
determine the reals up to a unique ordered-field isomorphism. So an alignment rests on the export,
which both kernels checked, and on Lean's library, and on nothing this repository says about itself.

**The lemmas exported are the ones the Lean files name**, read from their text as `Symbolum.<lemma>`
by `Align.lemmas`, so the files and the export cannot disagree about what is used.

**The export becomes a module through `Import.lean`.** No tool of the toolchain turns an export into
something a Lean file can `import`. `symbolum_import` reads the export with the toolchain's own
reader, `LeanExport.parseStream`, and adds each declaration with `addDecl`, which is Lean's kernel
checking it a third time; compiling the file that calls it writes the `.olean`.

**One choice is made rather than copied: `inv 0`.** Symbolum leaves it unspecified, and a Mathlib
`Field` needs `0⁻¹ = 0`, so the instance's inverse is Symbolum's away from zero and zero at zero.
The isomorphism is of ordered rings, so this choice touches nothing it carries; a theorem about
`inv` would be transported through the guarded inverse and would say so in its statement.

**Accepted means every file compiles and every `#print axioms` it ends with names
`propext`, `Classical.choice` and `Quot.sound` and nothing else.** `sorryAx` is refused by name, an
error is refused, and an output with no such line is refused, since then nothing was asked.

`tools/sbt "lean/runMain garden.xeno.symbolum.lean.Align DIRECTORY [MATHLIB]"` with `SYMBOLUM_LEAN`
naming a binary runs it: the natural numbers always, the reals when `MATHLIB` names a Lake project
holding a built Mathlib for the same toolchain. `tools/mathlib` is that project, pinned; in it,
`lake update && lake exe cache get` fetches Mathlib and its built files, about 7.4 GB.

## Measured

On 2026-12-03, Lean 4.36.0, Mathlib `v4.36.0` (`fc4f59e5`), this machine:

| alignment | lemmas exported | export | declarations imported | from the record to the last file |
|---|---|---|---|---|
| `num` | 14 | 8.8 MB | 10 373, in 12 s | about a minute |
| `real` and `num` | 32 | 115 MB | 148 971, in 10.7 min | 13 min |

The reals cost what they cost because the sixteen laws rest on the construction of the cuts on the
rationals, and every step of it is imported. The same import took 16.5 minutes earlier that day on a
busier machine, which is the spread to expect. These are the figures of that day.

## The printing gap, narrowed

Once the export is a module, Lean's own printer reads it: `#check @Symbolum.COMPLETENESS` prints the
statement from the declaration the kernel added, and on 2026-12-03 it printed `COMPLETENESS`,
`MUL_INVERSE` and the definition of `real_le` as `Real.scala` states them. More to the point, a
transported theorem is stated by a person in Lean's vocabulary, `x ≤ y → z ≤ u → x + z ≤ y + u` over
`ℝ`, and the elaborator reads that statement, not this repository. What a Lean reader is asked to
compare with the informal claim is then written in Lean.

What is still not printed faithfully is a statement nobody transported, which is every lemma of the
library but five.

## What a green run does not say

It says nothing about a lemma the files do not name. It transports theorems one at a time, by hand,
and a lemma about `inv`, `exp` or a sum needs its own lines. It runs the reals only where Mathlib is
built, which is not CI: `AlignSpec` runs the natural numbers end to end whenever `SYMBOLUM_LEAN` is
set, which CI does, and holds that every lemma both files name is one lemma of the library.

## Alternatives rejected

**Defining Symbolum's constants as Lean's in the head**, `Sym.NUM_ADD := Nat.add` and so on. The
kernels would then check Symbolum's proofs against Lean's definitions rather than Symbolum's, which
is a different claim, and the head would need Mathlib for every export.

**Proving the isomorphism from the construction**, cuts against Mathlib's Cauchy sequences. It is a
much longer proof of something the laws already give: categoricity is the reason the sixteen laws
were the specification in the first place.

**Running the reals in CI.** It costs a Mathlib of 7.4 GB per runner and a quarter of an hour of
import, to check two files that change when somebody edits them. Measured on demand instead, as the
library's export is.
