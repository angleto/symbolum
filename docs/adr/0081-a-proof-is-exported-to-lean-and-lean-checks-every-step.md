# 0081. A proof is exported to Lean, and Lean checks every step

- **Status:** proposed
- **Date:** 2026-12-01

## Context

A theorem here is believed because of a kernel of under 1300 lines and three axioms. The second
reading in `modules/checker` takes the proof as text and shares no type and no algorithm with the
kernel, which removes the kernel's own extractors from what a reader has to trust. It does not
remove the authors: both readings were written in this repository, by the same people, against
the same understanding of higher-order logic.

Lean 4 is a proof assistant with a small kernel of its own, an independent implementation, and a
community that reads it. A proof of this repository that Lean also checks is believed by a reader
who has never opened this repository's source. The record `Proof.write` produces already has what
such a translation needs: every step, every term written once, and since `docs/adr/0008` the
definition of every defined constant inside the constant itself.

## Decision

**`modules/lean` writes a proof as one Lean 4 file that uses Lean's core library and nothing
else.** It reads the text `Proof.write` produces, through `checker.Parse`, so it depends on
`checker` and on `theories` for the chain, and nothing depends on it. The entry point is
`garden.xeno.symbolum.lean.Lean`, which takes a lemma of the library and a path.

**The translation is a shallow embedding.** A Symbolum type is a Lean `Type`: `bool` is `Prop`,
a function type is an arrow, a type variable is a binder with `[Nonempty _]`, since every type of
higher-order logic is inhabited. Equality is `Eq`. Three primitives are given a meaning rather than
copied: `select` is `Classical.epsilon`, `ind` is `Nat`, and a defined type is the `Subtype` of its
predicate, with `rep` the projection and `abs` the identity on the subset and a fixed element
elsewhere. Every defined constant is a Lean definition of the body Symbolum gave it.

**Every step is a Lean theorem whose statement is the step's sequent, written out.** Its
hypotheses and free variables are its binders, and its proof applies the premises by name:

| rule | Lean |
|---|---|
| reflexivity, beta, definition | `rfl` |
| transitivity, congruence, elimination | `Eq.trans`, `congr`, `Eq.mp`, with the implicit arguments the conclusion fixes |
| abstraction | `funext` |
| deduction | `propext` of an `Iff.intro` |
| instantiation, of terms or of types | the premise applied to the instance |
| citation | the cited step |
| type definition | `SymP.tyAbs_rep`, `SymP.tyChar` |

So Lean checks each intermediate sequent and not only the last one, and a step the record got
wrong fails at that step. The implicit arguments are named because Lean beta-reduces a statement
before unifying against it, and a congruence whose right side is a redex was split at the wrong
application, which failed correct steps of the first lemma tried. The middle of a transitivity and
the antecedent of an elimination are left to Lean, since they may mention what the step does not
bind, and the premise's type fixes them.

**The three axioms are proved in Lean, and the file declares no `axiom`.** The prelude proves
`SELECT` from `Classical.epsilon_spec`, `ETA` by `rfl` and `INFINITY` from `Nat.succ`. Each
connective the axioms are written with gets a bridge, a Lean theorem that Symbolum's definition of
it is Lean's connective, proved by unfolding the definition; an axiom step is then the bridges
followed by the prelude. `#print axioms` on the last step must name `propext`, `Classical.choice`
and `Quot.sound` and nothing else, and the test asserts it.

**What the translation cannot give a meaning to, it refuses, saying what.** A constant declared
and not defined, a type operator the proof does not define, an axiom the caller does not vouch
for, two names that would print alike, a definition that is not closed. A translation that guessed
would hand Lean a statement about something else.

**The test runs Lean where a binary is named.** `ExportSpec` asserts what the translation writes
and refuses everywhere; with `SYMBOLUM_LEAN` naming a binary it also runs Lean on three lemmas and
reads its verdict, and with `SYMBOLUM_LEAN_REQUIRED=1` a missing binary is a failure rather than a
skip. The three are chosen for what they cross: `EXCLUDED_MIDDLE` spends `SELECT`,
`NUM_SUC_INJECTIVE` spends `INFINITY` and the definition of `num`, `PAIR_INJECTIVE` a type
definition with two parameters.

## Measured on the day

Lean 4.36.0, the three lemmas at `48a7d8b3` plus this change:

| lemma | file | Lean |
|---|---|---|
| `EXCLUDED_MIDDLE` | 470 075 characters | 7 s |
| `NUM_SUC_INJECTIVE` | 894 341 characters | 11 s |
| `PAIR_INJECTIVE` | 565 436 characters | 9 s |

All three check with no error and no warning, each resting on Lean's three axioms. Three edits to
the first file were each refused at the place they were made: the last step claiming `p \/ p`
instead of `p \/ ~p`, conjunction defined as ignoring its second argument (refused at the
definition steps and at the bridge), and one intermediate equation stated the other way round.

## What a green run does not say

**Lean checks the statement the file states, and the file states what `Export` wrote.** If the
translation of a term were wrong in a way that is still well typed and still provable, Lean would
check a different theorem. Two things narrow that: every defined constant arrives as its
definition and every axiom has to be proved, so a wrong connective fails at a bridge or a
definition step rather than passing. What is left is the reading of the last statement, which is
printed in the file and short enough to read.

**It says nothing yet about the library as a whole.** The library is about 4.3 million distinct
steps and one lemma reaches up to 1.6 million. One file per lemma written out in full does not
scale to that, and the obvious boundary is the citation, which already marks where a proof stops
and a published fact begins.

## Alternatives rejected

**Asserting the three axioms as Lean `axiom`s.** It is shorter and it makes a mistranslated axiom
believed: a false one would let the file prove anything, and Lean would report it in `#print
axioms` only to a reader who looked. Proving them makes the same mistake a failure.

**Taking the axioms as hypotheses of every theorem.** It keeps Lean's axiom list empty of anything
of ours, and it does not survive the type definitions: the witness that a defined type is inhabited
is itself a proof resting on the axioms, and a type cannot be declared under a hypothesis.

**A deep embedding, a checker for this logic written and proved in Lean.** It would check the
record rather than translate it, and it is a project of its own, with a slower result for every
proof. The shallow embedding makes each theorem an ordinary Lean theorem, which is what a Lean user
would cite.

**Mathlib.** It would give `num` and `real` their Lean counterparts, and it costs a `lake` project
of several gigabytes for every check. Core Lean has everything the translation of the foundation
needs, and the alignment with Mathlib's `Nat` and `Real` is a later step that will need these
files first.

## Consequences

CI gains a job that installs Lean and runs `ExportSpec` with the binary named and required. The
module is outside the trusted base and outside the proof side's graph: nothing here believes what
Lean says, and Lean believes nothing this repository says except what it checks.
