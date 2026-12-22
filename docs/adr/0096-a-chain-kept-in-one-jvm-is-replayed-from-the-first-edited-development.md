# 0096. A chain kept in one JVM is replayed from the first edited development

- **Status:** proposed
- **Date:** 2026-12-19

## Context

To learn whether one new derivation goes through, its author runs the development's suite, and that
builds the whole standard chain first. A proof is written by many such rounds. The chain is one
comprehension in which each development extends the theory of the one before, so there is no way to
build a late one without the early ones; what there is, is not to build the early ones again.

Measured at `3f0ad3c0` on 2026-12-19, on a machine with 8 cores and a load average between 28 and 48
throughout, so the ratios are worth more than the times:

- The chain took 265 s in a fresh JVM, over 57 steps, the longest 26 s, the provers inside `Complex`
  counted apart from it.
- One line added on top of `Terras`, then `tools/sbt "theories/testOnly ...TerrasSpec"`: **339 s** from
  the command to the verdict, of which 228 are the first test, the one that builds the chain.

**The proof language already has this**, through the language server, which keeps a chain and checks a
document in seconds. It does not reach a development, which is Scala: what changes is the code that
builds the chain, and a JVM does not take a class twice under one name.

## Decision

**One process keeps the chain, and a check replays the chain's own comprehension.** `tools/warm.sh
serve` builds it once; `tools/warm.sh check` compiles the files of `modules/theories` that differ from
the ones it was built from, with the compiler kept loaded, and runs `Chain.construct` again. Each step
before the first whose code changed answers what it answered before. From that one on every step runs,
to the last development edited, or to the end with `--all`.

- **The seam is `Arrows`, in `logic`**, a context parameter of `Located.theory`, which every step of the
  chain already goes through. The instance everybody gets runs the step. No step was rewritten.
- **The edited classes are loaded by a loader of their own, with every class that mentions them.** The
  kernel and the logic are loaded once for the life of the process, so a kept theorem and a new one are
  of one type. An edit to either is refused with the reason, and the server started again.
- **What changed is read off the class files**, by what mentions what, and not declared anywhere: an
  edit to a helper makes every development that reaches it run.
- **It is a module of its own, `warm`**, because it holds the compiler, and nothing depends on it.

### What it buys

One line added on top of a development, the same machine and load, the server warm; time from the
command to the verdict:

| Edited | Steps kept | Steps run | Compiling | Building | Wall |
|---|---|---|---|---|---|
| `Terras` | 49 | 1 | 5 to 16 s | 5 to 6 s | 12 to 25 s |
| `Circle` | 43 | 1 | 43 s, the server's first | 9 s | 54 s |
| `Derivative` | 41 | 1 | 32 s | 12 s | 46 s |
| `Gilbreath` | 52 | 1 | 31 s | 20 s | 53 s |
| `ComplexKit`, a helper | 44 | 13 | 7 s | 46 s | 55 s |
| `Limit` | 21 | 7 | 20 s | 19 s | 39 s |

Compiling is now the larger half for most of them. `Limit` runs seven because `Primes`, before it,
mentions it. The price is the process: 2.5 to 2.9 GB resident under a 2 GB heap.

## What a pass does not say

**A check is for writing a proof, and the suite is what says the proof is in.** The strongest objection
to this is that a tool answering from memory can answer for code it did not run. It did, once, while it
was written: sbt hands a module over as a jar, the classes were read as a directory, the reading was
empty, and a step made unreadable came back as built. Two things answer it now. A process whose
classes do not hold the chain refuses to start, and a pass is given only where the edited step is seen
to have run. What is left is this:

- **A file that uses an edited one is not compiled again.** A signature changed under it shows as a
  linkage error, which is reported as such. A constant it had inlined keeps its old value, and nothing
  shows it.
- **A constant of an inner development that the outer one reads before building it** does not make the
  steps between them run. The outer is `Complex` and the inner ones are its provers.
- **The steps after the last one edited are listed as not run.** For a prover inside `Complex` that
  includes the comparison of each published statement with its text, which `Complex` makes at its end.
- The classes have to be the ones the sources compile to when the process starts. `serve` compiles
  first, and an edit made while it does is not seen as one.

None of this can make a false theorem: every theorem in the process came out of the one kernel.

## Alternatives rejected

- **A worker that keeps the theory loaded**, `docs/adr/0094`. It answers questions about a chain and
  would meet the same obstacle, that the chain's own code is what changes.
- **Replacing the body of a loaded class**, as a debugger does. The JVM refuses a new method, and a new
  helper lemma is a new method.
- **Saving the chain to disk and reading it back.** The developments hold functions and drivers beside
  their theorems, so it would be a second representation of each of them, to be kept in step.
- **A prefix named by hand in each development's suite.** It is a second copy of the chain's order, and
  the chain is the one place that order is written.
- **Running only the steps that depend on the edit**, rather than every one after it. A step's
  arguments are what the steps before it answered and nothing declares which it reads, so skipping one
  would be a guess. Stopping at the development edited buys most of it without one.
- **Compiling through sbt.** It knows what depends on what, which is the first limit above, and each
  check would wait for a place in the machine's build queue and start a second JVM.
