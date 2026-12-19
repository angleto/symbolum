# 0086. Parallelism goes where the answers are independent and the order is kept

- **Status:** proposed
- **Date:** 2026-12-08

## Context

Parallelism on the CPU was asked for as something that could set this system apart from Lean. The
GPU was set aside: the work is symbolic, pointer-heavy and exact. This record measures before
proposing. The probe is miniF2F's statements put to `Cost`, as `ReachSpec` puts them, first in
sequence and then on a fixed pool of threads, with every answer compared with the sequential one.

**The measurements were taken on a loaded machine**, and that bounds what they say. The load
average was between 12 and 27 on 8 cores, from processes outside this repository, and the
sequential pass itself moved by 20 percent between two runs. So every speedup below is a lower
bound, the ratios are more reliable than the times, and a quiet-machine run is still owed before
any of this is accepted.

### What the corpus costs, and where

- 39 statements are attempted, for 103 to 115 s in sequence. The 16 slowest take 94 percent of
  that, and the slowest alone takes 24 to 26 s.
- On threads, in two runs, with no answer differing from the sequential one at any count: 1.74x
  at 2 threads; 2.02x and 2.55x at 4; 2.29x and 3.04x at 8. Submitting the slowest first did not
  help (2.85x at 8). The ceiling at 8 threads is 4.28x, which is the whole pass divided by its
  slowest statement. Nothing that parallelises **between** statements can pass it.
- **The slowest statements are slow after the prover has refused them.** On the five slowest,
  `Prove` itself takes 3.5 to 5.5 s, of which `underHypotheses` is the largest stage. `Cost.of`
  takes 7 to 26 s, and the difference is `Abduce.missing`, the search for the premise that would
  repair a refused claim: 22.6 s of 26.4 on the slowest, 13.4 of 18.1 on the next. `Field` and
  `Quantified` take under 5 ms.
- `Abduce` judges each candidate premise on its own, `candidates.map(judge)` over 38 to 140
  candidates. Judged on the common fork-join pool in a prototype that was measured and then
  reverted, the judging ran 1.5x to 2.3x faster, and the answers were identical in four runs
  alternating sequential and parallel. The slowest statement gains least (22 to 15 s), which
  says that one candidate dominates it.
- The chain builds in 77 to 137 s. That is a sequence of theory extensions, each over the last,
  so there is nothing independent in it to run side by side.

### How independent the library's lemmas are

The work that runs over the library once the chain is built (the Lean export, a second reading of
every proof, a walk asking what each lemma rests on) is per lemma in the obvious split, and that
split is only independent if the lemmas' proofs are. They are not, and by how much is a count
rather than a time, so it does not carry the load caveat above. Measured on 2026-12-16 at
`073f00cc`, over the derivation graph of `Library.of(Chain.standard)`, theorems taken by identity
and premises as `Derivation.premises` gives them:

- 1 234 entries, 1 231 distinct theorems, **4 307 192 distinct steps** under them, 581 of them
  citations.
- **Cut only at citations**, which is what a per-lemma pass sharing nothing but named facts does,
  the lemmas' closures sum to 26 131 384 steps, six times the distinct ones, and 3 013 200 steps
  (70 percent) fall under two lemmas or more. The library's proofs share by identity and not by
  citation, which `Lean.library` says and measured first on 2026-12-02 (26 958 285 and 3 025 839
  on a library of 1 233 entries and 4 325 441 steps); the two readings differ by the library's own
  drift, and they are the check that the count reads what it says it reads.
- **Cut at every other lemma's theorem by identity**, the closures sum to 6 944 783 steps, 1.61
  times the distinct ones, and 453 951 steps (10.5 percent) still fall under two lemmas or more:
  they are shared intermediate steps that no lemma names, one of them under 1 214 lemmas. The
  largest closure is 2.09 percent of the sum and the ten largest 15.41, so there is no single tail
  of the kind the corpus has.
- Cut that way the lemmas form a graph of 15 176 edges in **56 levels**, the widest holding 80
  lemmas and 66 lemmas citing none. Its longest path, weighted by closure size, is 867 962 steps.
  So if every lemma redoes the steps it shares, per-lemma parallelism over the library is bounded,
  with any number of threads, **at 8.0x** against a sequential pass that redoes them too, and **at
  5.0x** against the sequential pass that does each step once, which is the one there is to beat.
  Both are ceilings of the graph, not speedups. Neither bounds a scheme that does each shared step
  once: that path counts a shared step in every lemma on it that reaches it, 867 962 against
  706 135 distinct steps, and no ceiling was measured for such a scheme.
- The finest split, one step at a time, has a longest premise chain of 3 686 steps, so its width
  is about 1 170 on average. Whether a step is enough work to be worth a thread is not measured
  here, and a step is a single inference.

What follows is derived from those counts and is not a measurement of time: a per-lemma pass over
the library cannot be parallelised by handing each lemma to a thread, because it multiplies the
work by six; parallelising it pays only if lemmas are cut at each other's identity, and then, as
long as each lemma redoes its shared steps, the dependency chain keeps it under five times the
sequential pass whatever the number of cores. It is therefore not a candidate ahead of `Abduce`'s
candidates. The times of the passes this would apply to are
measured on a quiet machine or not at all, and are not in this record.

### What is safe to share between threads

A census of the mutable state in `kernel`, `logic`, `theories` and `tactics` found the following:
- The interning tables of `Term` and `Type` are `ConcurrentHashMap`s used through `putIfAbsent`.
- `Derivation.Citation.readings` is a `TrieMap`.
- The lazy values are Scala 3's, which are thread-safe.
- The mutable maps that remain belong to one call: the encoding inside `Propositional`, and the
  builder inside `Integrability`.

So a theorem built on another thread is built by the same checking constructors, and the trust
argument does not change. The probe confirms it in the only way a probe can, by identical answers.
It is not a proof of freedom from races.

### Lean

Since 4.19.0 (2025-05-01, lean4 #7084), Lean elaborates the bodies of theorems in parallel with
each other and with other elaboration, and `lake` builds modules in parallel. Parallelism **per
declaration** is therefore not something this system can offer that Lean does not.

What the measurements point at is different: parallelism **inside one question**, where an answer
is assembled from independent sub-answers whose order decides the message. `Abduce`'s candidates
are one such place, and the stages of `Prove` are another.

## Decision (proposed)

1. **Inside a question, where the sub-answers are independent and the order is kept.** First
   `Abduce`'s judging of candidates: it is where the tail of the corpus is, and it preserves the
   order by construction, because each result goes back to its candidate's position. Then the
   corpus suites, whose statements are independent.
2. **Never in a way that can change a message.** The rule that the procedure recognising the
   goal's shape owns the refusal, and that a search may add a theorem and never take a refusal
   away, is about order. A portfolio of `Prove`'s stages is therefore allowed only if it picks its
   answer in the sequential priority. Even then, by the stage times above, it would save at most a
   quarter of `Prove`'s time, against stages that compete for the same cores. It is not proposed
   now.
3. **One pool, sized by the machine's cap and not by its cores.** The builds on this machine are
   already capped (`tools/sbt`). Threads inside a test JVM multiply against that cap, so the pool
   is configurable and a single thread is the default under `test`.
4. **Each step is accepted on a quiet-machine measurement**, with the same probe: the same answers
   at every thread count, and the speedup at 8 threads.

## Not decided here

Whether the corpus suites go parallel at all is a question of the machine's build cap and not of
the prover. And the one candidate that dominates the slowest statement is a question for `Abduce`,
not for a pool.
