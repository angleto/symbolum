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
