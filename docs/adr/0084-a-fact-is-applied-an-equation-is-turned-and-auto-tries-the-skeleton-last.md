# 0084. A fact is applied, an equation is turned, and `auto` tries the skeleton last

- **Status:** accepted
- **Date:** 2026-12-07

## Context

A theory of a transition system was written in the proof language: the state a datatype, each
operation a relation between the state before and after, and each property an invariant proved
for one step of every operation and then, by induction, for every reachable state. Nothing in it
is asserted. It checked, and the measure of what the language lacked is what its proofs had to
do instead. Each of the following is a true claim the checker refused, with what was written in
its place:

1. `~d t ==> ~e t ==> ~d t /\ ~e t` and `(u = x \/ m) ==> ~(u = x) ==> m` by `auto`, refused with
   "expected an inequality, an equation between reals, a denial of one, or a conjunction".
   `Prove.addressOf` sends a goal to one procedure by its shape, and the propositional address is
   taken only where every atom is a bare proposition, so a tautology whose atoms are applications
   or equations of numbers reached `LINARITH` or nobody. Written instead as `lra`, which happens
   to take it, 29 times.
2. `~((1:num) = 0)` by `arith`, refused with "expected a comparison of naturals". Written instead
   with `rewrite NUM_ONE_SUC then simp`.
3. `rewrite <- h`, refused as not a name. Written instead as a `have` of the implication, proved
   by rewriting, then `auto from` it: four or five lines, four times.
4. `rewrite h at k`, refused the same way. Written instead by rewriting the goal before `assume`.
5. `exact L 3` and `auto from L h1 h2`, refused the same way. Written instead as `have hk :
   <the instance, in full> by apply L` before every use: 62 of those, many three or four lines
   long, and the main reason the proofs were long.
6. `assume hp` on a goal `~p`, refused as not an implication. Written instead as `cases` on `p`
   with one branch closed by `exact` and the other brought to a contradiction.
7. `(a = b) ==> a ==> b` and `a = b ==> f b = f a` by `auto`, both refused: the propositional
   procedure read `a = b` as an atom, and nothing read `f b = f a` as following from `a = b`.
   Written instead by stating the rewritten fact with `have` and rewriting with it.
8. `obtain x y h from F`, refused: one variable per `obtain`. Written as one `obtain` per
   variable.

## Decision

1. **A fact is an expression, `L a (t) h`**, wherever a method or a step names one: `from`,
   `exact`, `apply`, `rewrite`, `simp [...]`, `obtain ... from` and `cases ... from`. The last was
   missing from the first commit of this decision and was found rewriting the theory with it,
   where a split on `NLIST_CASES m` still needed the instance written out by hand.
   `Document.Fact` is the name and its arguments, each a word (a name or a numeral) or a term in parentheses. The arguments
   are taken left to right by the shape of the theorem at that point. Where it is a universal, a
   term specialises it; where it is an implication, or a universal and the word names a fact of
   the proof rather than a fixed variable, the word is a fact and `Rules.matchMp` discharges the
   first premise with it, instantiating the quantifiers in front by matching the premise against
   the fact and putting the ones the premise did not determine back in front. So `L1 h` and
   `L2 x y z hx k` are both written, and a fixed variable named like a fact is always the term.
   An operator outside parentheses is refused, so `L x + 1` cannot read as either of its two
   meanings.
2. **`rewrite <- F` turns an equation**, under its quantifiers, before rewriting with it, as a
   step and as a method. **`rewrite F at h` is a step** that rewrites the fact `h` of the proof
   and replaces it under the same name; the new fact rests on the old one and on the equations.
3. **`assume h` on `~A` assumes `A` and leaves `F` to prove**, closed by `Rules.notIntro`. The
   definition of `~` makes it `A ==> F`, and a reader writes it that way.
4. **`obtain x y h from F` opens one existential per variable named**, the last name the
   hypothesis, and refuses naming what is left of `F` where it runs out of existentials.
5. **`arith` proves the denial of a comparison or an equation of naturals**: the denied
   proposition beside the facts proves `0 < 0`, which `NUM_LT_IRREFL` denies. Only the goal is
   read this way; a denied fact is still refused, because using one needs a case split and that
   is `lra`'s.
6. **`Propositional` reads an equation between propositions as their equivalence**, with four
   clauses proved by `Kernel.eqMp` and `Kernel.deductAntisym`, rather than as an atom.
7. **`auto` asks two more routes on a goal everything else refused, last**: the propositional
   address on the whole goal, whatever its atoms, and then `Congruence`, which completes the
   equations among the goal's premises into a ground rewrite system, rewrites the conclusion and
   the other premises with it, and hands what is left to the propositional address. They come
   after the chaining search and the hypotheses, and their failure changes no refusal.

## Consequences

- Nothing is added to the trusted base and no axiom moves. Every new route ends in kernel
  theorems, and the elaborator still compares what a method proved with the goal and refuses a
  hypothesis the proof does not hold.
- **No goal proved before changes route or price**, because decision 7 is reached only on a goal
  every earlier route refused. What it costs is time on those goals: each refused goal is now also
  put to the propositional procedures, and where its premises hold an equation between terms, to
  the completion.
- A tautology that reaches `auto` through decision 7 is priced like any classical one: the choice
  axiom, where the free calculus did not settle it.
- **Decision 4 of `docs/adr/0083` is withdrawn by decision 6.** `lra` put three lemmas in front of
  every goal holding `p <=> q` because `Propositional` read it as an atom; the procedure reads it
  now, so the lemmas, and the reading of a Boolean equation as an atom of a faithful assignment,
  are gone from `Lra`. A layer compensating for a component that has been repaired is a second
  answer to one question, and the two would drift.
- `NumberSteps.tauto` still opens an equation between propositions into two implications before
  the propositional procedure sees it, for the same reason and now without one. It is left for
  now because the derivations beside `Complex` that call it are measured in inferences, and
  removing the opening moves those figures; it is the next change to that file and not a part of
  this one.
- The AST of methods and steps carries `Document.Fact` and `Document.Rewriting` where it carried
  names, so a consumer matching on it changes; the only one in this repository was the
  elaborator.

## Alternatives rejected

- **A wider propositional address in `Prove.addressOf`**, taking every goal whose skeleton is a
  tautology before the arithmetic procedures. That moves goals away from the procedures written
  for them and changes the refusal of every goal it takes and fails, which is the reason the
  address is narrow.
- **`lra` inside `auto`.** `docs/adr/0083` rejected it for its cost on every goal, and it would
  not have taken decision 7's second half, which needs an uninterpreted function.
- **Congruence closure by union-find with proof forests.** It answers the same question with a
  smaller worst case; the completion reuses `Rewrite` for every step of the proof and is small
  enough to read, and the premises of a goal written by a person hold a handful of equations.
- **A fact argument chosen by trying both readings**, term and fact, and keeping the one that
  works. A reader could not tell from the text which was meant, and a typo would change meaning
  rather than be refused.
- **`at` as a method.** A method closes a goal, and rewriting a hypothesis closes nothing.
