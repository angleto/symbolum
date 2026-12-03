# 0081. A proof is exported to Lean, and Lean checks every step

- **Status:** accepted on 2026-12-03 by the owner, who had not read it; a reading is still owed
- **Date:** 2026-12-01, rewritten 2026-12-02 before acceptance, when the export moved from Lean
  source to Lean's export format (the section "Why not Lean source" is that change)

## Context

A theorem here is believed because of a kernel of under 1300 lines and three axioms. The second
reading in `modules/checker` takes the proof as text and shares no type and no algorithm with the
kernel, which removes the kernel's own extractors from what a reader has to trust. It does not
remove the authors: both readings were written in this repository, by the same people, against
the same understanding of higher-order logic.

Lean 4 is a proof assistant with a small kernel of its own, an independent implementation, and a
community that reads it. Its toolchain also ships a second kernel for the same logic, nanoda,
written in Rust by other people, and both read one interchange format, the NDJSON that
`lean4export` writes. A proof of this repository that both check is believed by a reader who has
never opened this repository's source. The record `Proof.write` produces already has what such a
translation needs: every step, every term written once, and since `docs/adr/0008` the definition
of every defined constant inside the constant itself.

## Decision

**`modules/lean` writes a proof in Lean's export format and has it checked by
`leanchecker --from-export`, Lean's kernel, and by `nanoda_bin`, nanoda's.** It reads the text
`Proof.write` produces, through `checker.Parse`, so it depends on `checker` and on `theories` for
the chain, and nothing depends on it. The entry point is `garden.xeno.symbolum.lean.Lean`, which
takes a lemma of the library and a directory, and runs only tools of the toolchain the `lean` named
by `SYMBOLUM_LEAN` belongs to.

**An export is a head and a body.** The head is Lean source and the only part Lean elaborates: the
prelude, the connectives the axioms are written with, a bridge for each, and each axiom the proof
spends, proved. It is compiled, and `leanexport` writes it out with the part of Lean's library the
body refers to. The body is appended by `Export`: each defined constant, each defined type, and one
theorem per step, as records of the same format. The body reuses the head's index for every name,
level and expression the head already wrote, because nanoda refuses one written twice.

**The translation is a shallow embedding.** A Symbolum type is a Lean `Type`: `bool` is `Prop`, a
function type is an arrow, a type variable is a binder of type `Type` followed by its `Nonempty`,
since every type of higher-order logic is inhabited. Equality is `Eq`. Three primitives are given a
meaning rather than copied: `select` is `Classical.epsilon`, `ind` is `Nat`, and a defined type is
the `Subtype` of its predicate, with `rep` the projection and `abs` the identity on the subset and a
fixed element elsewhere. Every defined constant is a definition of the body Symbolum gave it.

**Every step is a theorem whose type is the step's sequent.** Its type variables, free variables
and hypotheses are its binders, and its proof applies the premises' theorems:

| rule | Lean |
|---|---|
| reflexivity, beta, definition | `rfl` |
| transitivity, congruence, elimination | `Eq.trans`, `congr`, `Eq.mp` |
| abstraction | `funext` |
| deduction | `propext` of an `Iff.intro` |
| instantiation, of terms or of types | the premise applied to the instance |
| citation | the cited step |
| type definition | `SymP.tyAbs_rep`, `SymP.tyChar` |

So a kernel checks each intermediate sequent and not only the last one, and a step the record got
wrong fails at that step. Nothing elaborates the body, so what an elaborator would infer is written
out: every implicit argument, each `Nonempty` as a term built from three the prelude proves and from
the instance each type variable arrives with, and each argument in the position the callee's own
telescope puts it. A type variable or a free variable a premise has and the caller does not bind,
like the middle term of a transitivity, is instantiated at `Prop` or at `Classical.ofNonempty`,
since a premise holds at every instance. Every universe is 0 or 1.

**The three axioms are proved, and nothing in the export is an axiom of ours.** The prelude proves
`SELECT` from `Classical.epsilon_spec`, `ETA` by `rfl` and `INFINITY` from `Nat.succ`. Each
connective the axioms are written with gets a bridge, a Lean theorem that Symbolum's definition of
it is Lean's connective, proved by unfolding the definition; an axiom is then proved in the head by
the bridges followed by the prelude, and an axiom step of the body applies that theorem. nanoda is
told that `propext`, `Classical.choice` and `Quot.sound` are the axioms it may meet and to refuse
any other, and `ExportSpec` reads the export's axiom records and asserts they are those three.

**What the translation cannot give a meaning to, it refuses, saying what.** A constant declared
and not defined, a type operator the proof does not define, an axiom the caller does not vouch
for, two names that would mean two things, a definition that is not closed, a dangling index, and
in the head a name Lean's quoting cannot write. A translation that guessed would hand the kernels a
statement about something else.

**The test runs both kernels where a binary is named.** `ExportSpec` asserts what the translation
writes and refuses everywhere; with `SYMBOLUM_LEAN` naming a binary it also builds three lemmas,
has both kernels check each and reads both verdicts, and it swaps the last step's statement for
another step's and asserts both kernels refuse, so the verdict that matters is seen failing. With
`SYMBOLUM_LEAN_REQUIRED=1` a missing binary is a failure rather than a skip. The three lemmas are
chosen for what they cross: `EXCLUDED_MIDDLE` spends `SELECT`, `NUM_SUC_INJECTIVE` spends
`INFINITY` and the definition of `num`, `PAIR_INJECTIVE` a type definition with two parameters.

## The library, as one export

The library's proofs share subproofs by identity rather than by citation: on 2026-12-02 its 1 233
entries were 4 325 441 distinct steps, only 1 258 of them citations, and exporting each lemma up to
the next would have written 26 958 285 steps, because 3 025 839 sit under more than one lemma
without being lemmas. So the unit is the library's whole graph, each step written once, and
`Lean --library` writes it: every entry published as `Symbolum.<development>.<name>`.

It goes through the same text as a single lemma. `Proof.write` takes several named theorems and
writes one record, whose format became `proof 3` for the `n` record that names a step, and
`Parse` reads it a line at a time, since as one string it is not something to hold. The body's
expressions are held in `Arena`, four integers apiece: written as a map of objects, the first run
held 5.0 GB of heap after a mixed collection, and with the arena the same export held 2.5 GB and
ran under a 5 GB cap with no full collection.

Measured on 2026-12-02 on this machine, the second run:

| | |
|---|---|
| proof record | 242 MB |
| export | 2 558 770 881 bytes, 4 327 155 declarations |
| writing it, chain included | 1 264 s, under `-Xmx5g` |
| `leanchecker --from-export` | 1 407 s, 3 995 MB, accepts |
| `nanoda_bin` | 332 s, 3 122 MB, accepts |

The two kernels' figures are of the first run's export, which differs from the second only in how
a step's name is spelled. The writing was slower in the second run than in the first, 1 264 s
against 853 s, on a machine whose load was not the same, so nothing here says the arena costs time.
These are the figures of that day and are not kept current.

## Why not Lean source

The first form of this decision, on 2026-12-01, wrote each step as a Lean `theorem` in source and
had `lean` elaborate the file. It was correct, and on 2026-12-02 it was measured against the library
it was meant to reach, at `caad02c5`, with Lean 4.36.0:

| lemma | steps | source, `lean` | export, build and both kernels |
|---|---|---|---|
| `DE_MORGAN_DISJUNCTION` | 496 | 5.7 s | 4.2 s |
| `NUM_LT_TOTAL` | 8 048 | 134 s | 12.2 s |
| `RAT_LE_PAIRS` | 30 320 | 611 s | 23.8 s |

Lean's profiler on the source of `NUM_LT_TOTAL` put elaboration at 187 s, parsing at 62 s and
linting at 33 s, and the kernel's own checking at 5.7 s: the check was about two percent of what the
file cost. The source route was 16.7 ms a step at eight thousand steps and 20 ms at thirty thousand,
and the library holds 4 325 441 distinct steps, so it would have been a day of elaboration. The
export goes to the kernels without the elaborator, and on `RAT_LE_PAIRS` Lean's kernel took 8.0 s
and 140 MB and nanoda 2.6 s and 31 MB. The "build" column includes compiling the head, about three
seconds whatever the lemma. These are the figures of that day and are not kept current.

## What a green run does not say

**The kernels check the statement the export states, and the export states what `Export` wrote.**
If the translation of a term were wrong in a way that is still well typed and still provable, the
kernels would check a different theorem. Two things narrow that: every defined constant arrives as
its definition and every axiom has to be proved, so a wrong connective fails at a bridge, at an
axiom or at a definition step rather than passing.

**What is left is reading the last statement, and neither checker prints it faithfully.** Asked to
print `PAIR_INJECTIVE` on 2026-12-02, nanoda grouped an instance binder under `Type 0`, where the
export binds it to `Nonempty` of the type before it, which a reading of the records shows and both
kernels checked. So it is not asked to print, and a reader of the statement has the record and
Symbolum's own printing of the lemma rather than a Lean one. That is the gap this decision leaves.

**The library is checked whole, and that is a run measured here rather than a test.** Nothing in
CI exports it: on this machine it takes about 45 minutes and three processes of 2.5 to 4 GB each,
which is the record of the run below and not a gate.

## Alternatives rejected

**Lean source for every step.** Measured above: correct, and a day of elaboration for the library,
of which the check is two percent.

**A program of our own, in Lean, reading Symbolum's record and adding each step to Lean's
environment.** It would skip the elaborator too, and it would be a second translator, in a second
language, that only this repository reads. The export format is read by two kernels written by
other people, and writing it is what `leanexport` does for Lean's own library.

**Asserting the three axioms as Lean `axiom`s.** It is shorter and it makes a mistranslated axiom
believed: a false one would let the export prove anything, and the kernels would accept it. Proving
them makes the same mistake a failure.

**Taking the axioms as hypotheses of every theorem.** It keeps the axiom list free of anything of
ours, and it does not survive the type definitions: the witness that a defined type is inhabited is
itself a proof resting on the axioms, and a type cannot be declared under a hypothesis.

**A deep embedding, a checker for this logic written and proved in Lean.** It would check the
record rather than translate it, and it is a project of its own. The shallow embedding makes each
theorem an ordinary Lean theorem, which is what a Lean user would cite.

**Mathlib.** It would give `num` and `real` their Lean counterparts, and it costs a `lake` project
of several gigabytes for every check. Core Lean has everything the translation of the foundation
needs, and the alignment with Mathlib's `Nat` and `Real` is a later step that will need these
exports first.

## Consequences

CI installs Lean and runs `ExportSpec` with the binary named and required, in the test job and in
the coverage job, since without it the half of the module that builds an export and reads the
verdicts is never executed and the coverage of a change to it is read off the other half; the
toolchain carries `leanexport`, `leanchecker` and `nanoda_bin`, so nothing else is installed. The module is outside
the trusted base and outside the proof side's graph: nothing here believes what either kernel says,
and neither kernel believes anything this repository says except what it checks.
