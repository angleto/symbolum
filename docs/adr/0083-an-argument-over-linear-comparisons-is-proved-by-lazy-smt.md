# 0083. An argument over linear comparisons is proved by lazy SMT

- **Status:** accepted
- **Date:** 2026-12-01

## Context

A consumer that checks arguments with an SMT solver wants each one certified here: premises
`H1 ... Hn` and a conclusion `C` over propositional atoms joined by `/\`, `\/`, `==>`, `~` and
`<=>`, and comparisons `<`, `<=`, `=` (and their negations) of linear terms with rational
coefficients over the reals. `chunks = 2200000`, `gpu_gb <= 4`,
`(1000000 < chunks /\ gpu_gb <= 4) ==> ~fast`, concluding `~fast`, is one; so is a premise set
that implies `F`.

Two procedures each hold half of that. `Propositional` decides classical tautologies and reads a
comparison as an atom with no meaning, so it answers the example above with an assignment where
`1000000 < chunks` is false. `Linarith` decides linear arithmetic over the reals and reads a
hypothesis that is not a relation as an atom it cannot weigh, so the implication and the negation
are invisible to it. `auto` sends a goal to one of them by the shape of its conclusion and never
combines them, so the example is refused by every method the language had.

## Decision

1. **A method of its own, `lra [from F, G]`, in `modules/tactics`**, the lowest module that sees
   both procedures; nothing in `kernel`, `logic` or `theories` changes. It is not a step of
   `auto`: `auto`'s order is measured and its routes are priced, and a procedure that runs a
   solver and `Linarith` several times per goal would change the route and the price of goals
   nobody asked about, with `ReachSpec` and the corpora as the place that cost would land. Named,
   it costs exactly the goals that ask for it, and a caller generating arguments knows which goals
   those are.
2. **The loop is lazy SMT.** The goal's comparisons are atoms of the propositional abstraction.
   `Propositional.decide` either proves the goal with the lemmas learned so far in front of it,
   and the lemmas are detached by modus ponens, or returns an assignment of the atoms falsifying
   it. The comparisons of that assignment, each with its sign, are handed to `Linarith` as
   hypotheses of `F`; `~(a < b)` becomes `b <= a` by `LE_OF_NOT_LT`, `~(a <= b)` becomes `b < a` by
   `LT_OF_NOT_LE`, and `~(a = b)` is split by `LT_TOTAL` into `a < b` and `b < a`, each branch
   refuted and the two joined by disjunction elimination. A split is made only where the facts
   without it are not already contradictory. The refutation is discharged into a theory lemma
   `|- l1 ==> ... ==> lk ==> F` over the literals as they appear in the goal, and the lemma goes in
   front of the goal for the next round.
3. **A lemma rests on the literals the certificate weighed.** `Linarith.support` names them and
   the refutation is rebuilt over those alone, falling back to all of them where the smaller
   problem is refused. A smaller lemma rules out every assignment that agrees on its literals, not
   only the one that produced it, which is what keeps the number of rounds near the number of
   distinct reasons the goal holds rather than the number of assignments.
4. **An equation between propositions is given its meaning up front.** `p <=> q` is equality at
   `bool`, an atom to `Propositional`. For each one the connectives reach, three closed lemmas,
   `(p = q) ==> p ==> q`, `(p = q) ==> q ==> p` and `(p ==> q) ==> (q ==> p) ==> (p = q)`, proved
   with `Kernel.eqMp` and `Kernel.deductAntisym`, go in front of the goal from the first round.
5. **A surviving assignment is the refusal, and it says how much it knows.** The refusal is
   `SurvivingAssignment`, carrying the assignment, `Linarith`'s refusal of its comparisons, the
   number of lemmas learned, and whether every atom's reading is its meaning: a Boolean variable,
   a truth value, a Boolean equation, or a comparison of linear forms over variables. Only then,
   and only where `Linarith` decided rather than stopped, is the standing `Decided`: the goal is
   false at that assignment. An atom such as `f x` is an unknown of its own here, so
   `f x < 1 ==> 2 < f y ==> x = y ==> F` survives although it is true, and its standing is
   `Unread`.
6. **The loop is bounded by a count of lemmas, `Lra.Rounds`, named in the refusal.** Termination
   does not need it, since each lemma rules out the assignment that produced it and there are
   finitely many; it bounds the time a caller waits. A count and not a deadline, because a checker
   that answers differently on a busy machine is not a checker. What a round costs is not a
   constant, one solver call and up to `2^d` calls of `Linarith` for `d` disequalities, and that is
   the price of the choice.

## Consequences

- Every step ends in a kernel theorem: the lemmas, the propositional replay, the final modus
  ponens. The elaborator compares the conclusion with the goal and refuses a theorem resting on a
  hypothesis the proof does not hold, as for every method.
- The theorem rests on the choice axiom, through `Propositional`'s one classical step and the
  library facts of the order.
- Disequalities cost exponentially in the worst case, in the number of them a single conflict
  needs.
- `auto` is unchanged, so no goal already proved changes route or price.

## Alternatives rejected

- **A step of `auto`.** Reachable without naming it, and the reason against is decision 1.
- **Eager encoding**: every pair of comparisons related by a lemma before the solver is asked.
  Quadratic in the comparisons whatever the goal needs, and each lemma a `Linarith` call.
- **Lemmas over the whole assignment, unminimised.** Each rules out one assignment, so the
  rounds grow with the assignments rather than with the reasons.
- **A wall-clock deadline for the loop.** Decision 6.
