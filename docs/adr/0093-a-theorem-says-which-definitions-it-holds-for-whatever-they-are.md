# 0093. A theorem says which definitions it holds for whatever they are

- **Status:** proposed
- **Date:** 2026-12-14

## Context

A document that models a system states theorems about it, and a theorem stands for the system only
if it says something about the model. One that is true of every model says nothing of this one, and
it is still proved: a count of proved theorems cannot see it, and neither can the kernel, which has
nothing to object to. A specification written in this language met exactly that. A theorem stated
over a step relation was proved by a correction that, read afterwards, was "a tautology in which the
run played no part", and a decision record elsewhere had already cited it as the proof of a property.
The checker of that specification names the gap in its own header: a theorem weakened to something
trivial under the same name is caught in review or not at all.

Model checking calls this vacuity: a property holds vacuously in a part of the model when changing
that part does not change the verdict (Beer, Ben-David, Eisner and Rodeh, 1997; Kupferman and Vardi,
1999, cited from memory). The usual instrument is mutation: change the part, check again, and see
whether the property still passes. Here the proof is an object, and the question has a cheaper and
exact answer in one direction.

## Decision

**A theorem's price carries `holdsForAny`: the constants the document and its imports define that
the statement names and the proof never opens the definition of.** `symbolum-check` prints it as
`holds for any: …`, `--json` as `"holdsForAny"`, and every other surface that renders a price
carries it, the notebook and the editor's hover included.

**It is a value and not a verdict.** Symbolum does not refuse, warn or fail on it. In a document
where every theorem stands for a model, a name in it says the theorem is true of every model, and the
caller that knows this, a specification's own checker, can make it an error. In a library it says a
lemma is more general than it is written, which is worth knowing and is not a defect. Only the
caller knows which it is.

**It is computed on every price**, by `Derivation.definitionsOpened`, beside `Derivation.axiomsOf`
and outside the trusted base. A check that ran only when somebody asked for it would stop existing on
the day nobody asked.

**The walk enters every citation but the library's, and it tells the library's apart by what they
state and not by the name alone.** A document holds its definitions as facts (`Kernel.cite`), so every path from
a proof to one of its definitions goes through a citation; the library was proved before any document
and cannot reach a definition a document made, so its citations are where the walk stops, and the
library is not walked at all. A citation is the library's when it carries a library fact's name and
states that fact's sequent, which is how `Derivation.Citation` compares; a citation stopped at on
that test states something the library proves without any document's definition, so the argument
below holds with the library's proof put in its place.

Both halves of that sentence replaced a first reading that was wrong in the direction that matters,
where the price says "holds for any" of a theorem that used the definition. The first draft entered
only the document's own facts and its direct imports', so a fact an import proved from an import of
its own was not entered. The version committed as `16ebeb47` stopped at every citation whose **name**
the pricing library held, and a verification on 2026-12-15 found two ways a citation of something
else carries such a name: a document theorem called `SELECT`, `ETA` or `INFINITY`, which the name
check let through because it read the searchable library and the chain's axioms are not in it; and a
notebook session's fact, whose name nothing checks against the library. The first is now refused
like any library name, since the pricing library is the one both read; the second is why the walk
compares what a citation states, since no check on names reaches it.

## Why a name in the list is true

The claim is one-directional and derived. Let `T` be the theory a proof was checked in, let `c` be
a constant `T` defines by the theorem `|- c = t`, and let `D` be a derivation of `G |- p` whose nodes,
citations entered, include no `Definition` node for `c`.

1. `Kernel.defineConstant` is the only place a `Definition` node is built, and it builds one per
   constant, so a derivation that uses `|- c = t` in any form, directly or through a theorem proved
   from it, contains that node. The walk reaches every node: `premises` gives every rule's premises,
   a type definition's witness among them, and a citation's fact wherever the walk enters it.
2. Let `T'` be `T` with `c` declared and not defined: the same constants, types, axioms and other
   definitions, without `|- c = t`. Every node of `D` is a valid step in `T'`. A primitive rule
   checks the shape of its premises and the types of its terms, which do not depend on whether `c`
   is defined; every leaf of `D` other than `c`'s definition is a leaf `T'` has; and a definition of
   another constant whose body names `c` is a definition in `T'` too, since a body needs only to be
   a closed term of the theory. So `D` is a derivation in `T'`, and `T' |- G ==> p`.
3. In `T'`, `c` is uninterpreted, so every value `v` of its type that satisfies `T'`'s axioms gives
   a model of `T'`, the constants defined from `c` following it. By the soundness of the logic, `p`
   holds under `G` in each of them. In a document with no axioms about `c`, which is every
   specification so far, that is every value of its type.

What the other direction does not give, and the field does not claim: a constant **absent** from the
list is one the proof opened, not one the theorem needs. A proof can open a definition another proof
of the same statement would not. That question, whether a definition is necessary, is mutation's, and
it costs a check per mutant; it is not part of this decision.

## Measured

On 2026-12-14, over the specification that met the defect: seven documents modelling the state
machine of a task tracker, one importing two of the others, 153 theorems proved. Sixteen carry the
line, and what they name splits them in two:

- **Eleven name only accessors**, constants defined as one field of a record (`WT (ESC f w t) = w`),
  fourteen of them. The steps of the model are written through those accessors, so a theorem such as
  "an agent's move needs a task that does not wait" unfolds the step and never the accessor, and it
  holds whatever the field is read as. That is expected and says little: an accessor's definition
  states only which component it is.
- **Five name a computation.** Five budget theorems say a grant never exceeds the budget plus what
  the rows already held, with "already held" computed by two defined sums they never open. The bound
  holds for any accounting, so it does not say the accounting is right, which is the reading a
  reviewer most needs and the one nothing else in the report gives.

The proportion is why the field is a value and the judgement the caller's: a specification wanting
an error would ignore accessors and refuse computations, and the distinction is about its model,
not about the logic.

The second derivation step above was tested rather than only argued. Over a copy of the documents,
the function computing what a row held was redefined as `0` and a boolean accessor as its own
negation, and the two documents were checked again. All ten theorems carrying either name still
proved; seventeen theorems not carrying them stopped proving, which is what says the mutation
reached the proofs at all; none of the seventeen was among the ten.

## What it does not cover

- **The granularity is the constant.** A recursive `define` is one constant, so a theorem that uses
  one equation of it and is vacuous in another is not reported.
- **A constant the chain defines** is outside the list, `/\` and `real_add` among them: the
  reading is about the vocabulary a document introduced, which is what its theorems are about.
- **Nested imports** are reached by the rule above and no test builds a document importing a
  document that imports another; the rule is argued here and the first draft's failure was read from
  the code, not observed. The measurement above crosses one import level and no more.

## Alternatives rejected

**Mutation as the instrument.** It answers the stronger question, whether a part is needed, and it
answers it only as "the prover found no other proof", at the price of a full check per mutant. The
derivation answers the weaker question exactly and at the cost of a walk the price already takes.

**A warning on the report.** A warning is judged by whoever happens to receive it, and here the same
fact is a defect in one document and information in another.

**A separate command.** It would be a check that exists only when somebody remembers to ask.

## Consequences

`Price` gains a field and each surface a line. The walk enters the citations of a document, its
imports and, in a notebook, the session's facts, and stops at the library's citations, so its cost is
the proofs written above the library. The specification that
met the defect can make a non-empty `holdsForAny` an error in its own checker; nothing here does it
for them.
