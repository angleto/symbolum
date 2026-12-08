# 0085. A document declares a domain, and a model is what shows it coherent

- **Status:** accepted
- **Date:** 2026-12-07

## Context

The proof language of `docs/adr/0070` holds `import`, `define`, `datatype` and `theorem`. Every
one of them is conservative: nothing written in a document can add to what has to be believed.
That was the point of the language, and it is also why a theory of something that is not
mathematics could not be written in it. The rules of a system, a release gate or the sharing of a
project between workspaces, are not definitions of anything: they are claims about undefined
things, and stating them is asserting them.

The engine has had that for a long time. `Domain` declares types and constants, asserts axioms,
decides a claim with `Domain.Built.settle` and reports what a conclusion spends, and
`DomainTheorySpec` is the one example, written in Scala. A document could not reach any of it.

What a document asserting axioms needs beyond the assertion is two things the engine did not give
a document either. Its reader must be told, for each theorem, which of the axioms it rests on,
and which axioms nothing rests on. And the document must be able to show that its axioms can hold
together, because nothing here could: `Derivation.foreignTo` reports which foreign axioms a
conclusion spends and does not look for a contradiction, `Domain.compose` guards names and not
axioms, and `tactics.Consistency` decides the satisfiability of a set of propositions and produces
no theorem. A checker that said "consistent" because it found no contradiction would be saying
"I could not ask" as "I asked and it was fine", which is the one way `docs/adr/0005` says this
machinery can mislead.

## Decision

1. **Three declarations: `type NAME`, `constant NAME : TYPE`, `axiom NAME : CLAIM`.** The first two
   cost nothing, and an axiom is the kernel's `assertAxiom` and is then a fact under its name. They
   are kept as the document's domain, beside the theory, because the theory also holds the
   foundation and what a price is about is the document's own vocabulary.
2. **A price names the domain axioms apart from the foundation's.** `domain axioms` beside
   `axioms`, in the text and as `domain` in `--json`, and after the declarations the report lists the
   axioms no proved theorem spends. They are listed rather than dropped because whoever believes
   the document believes them, spent or not.
3. **`settle [from F, G]` is `Domain.Built.settle`**, over a `Domain` built from the document's
   vocabulary on the theory the document already holds. The facts named are its bridges, by
   `docs/adr/0024`. Its cost is what that method's is: `Intuitionistic` first, so a claim it settles
   that way spends no foundational axiom, and `Propositional` after it, at the choice axiom, which
   the price then names.
4. **Coherence is a model exhibited, and nothing else earns the word.** A block

   ```
   model
     type T := TYPE
     constant C := TERM
     axiom A by METHOD      -- or `axiom A` and a proof
   end
   ```

   interprets every type and constant of the domain by a type and a closed term that mention
   nothing of the domain, reads every axiom through the interpretation, and proves each reading.
   The reading is built with the kernel's term constructors, and the proof is asked for its beta
   normal form and converted back. **No proof may rest on an axiom of the domain**, which is
   walked through citations too, and this is the condition the rest stands on: the readings
   mention no constant of the domain, and still an inconsistent set of axioms proves every
   statement, its readings included, so without the condition a contradiction would certify
   itself. With it, the readings are theorems of the foundation and the document's conservative
   definitions, and the domain can only prove a falsity if the foundation can.

   The report then says `coherent: a model is exhibited on line N`, and only when the last model
   that checked covers every axiom asserted; an axiom declared after it is named as uncovered. A
   document with no model is given no judgement of coherence at all.
5. **Imports carry the domain, and a shared name is said so.** An importer declares the imported
   types, constants and axioms again, and its prices name imported axioms it spends. Two imports
   declaring one name are composed as `Domain.composeSharing` composes two domains: a clash,
   unless the document writes `import NAME sharing A, B`, and then the two must agree on the type.
6. **A published document declares no domain.** It is a library every reader inherits, and its
   axioms would be a belief nobody chose. `Published` refuses each such declaration by name.

## What it does not do

- `settle` decides the propositional skeleton after specialising the axioms at the claim's own
  subjects. A claim needing an axiom at a subject it does not name, or an induction, is a
  derivation written by hand in the language: what a first-order rule set reaches is that and no
  more, and the refusal names the assignment the skeleton fails at.
- A model shows coherence relative to the foundation, which is the most any proof inside one
  system can show. It does not show the axioms are the right ones.
- A model interprets a type of arity zero only, because `type NAME` declares no other.

## Measured

`DomainDocumentSpec` writes `DomainTheorySpec`'s release gate as a document, and the claim that a
change meeting none of the three grounds does not ship costs what the Scala version costs: the one
domain axiom `OnThoseGroundsOnly`, and no foundational axiom, by `auto` and by `settle` alike. A
model of the gate in which nothing ships earns the judgement; the same model with everything
shipping is refused at the axiom it breaks; and a domain asserting `P c` and `~(P c)`, whose model
proves its second axiom from the two, is refused naming them. With the condition of decision 4
removed, that model is accepted and the test fails, which is the perturbation it was seen red
under.
