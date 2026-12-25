# 0106. A document is checked again by a process that keeps the chain

- **Status:** proposed
- **Date:** 2026-12-25

## Context

`symbolum-check FILE...` builds the standard chain, checks the files and ends. The chain is the cost: on
the released 7.0.17 it takes 104 s of processor time in a process that has just started, and a
document takes between 0.1 and 45. Somebody writing a proof pays for the chain at every edit, and one
consumer of the language had written a program of its own to avoid it, over the checker's classes.

`symbolum-check` is not to be made faster by knowing less. What it prints is read by programs and by
people as the answer, so whatever is quicker has to print the same bytes and exit the same way.

A native image would start at once and is `docs/adr/0092`, which is proposed and not built: an attempt
on 2026-12-22 ran out of 8 GB after 45 minutes.

## Decision

**One process keeps the chain, and the command asks it.** `bin/symbolum-recheck --serve` builds the
chain once and answers at a socket; `bin/symbolum-recheck [--json] FILE...` prints what
`symbolum-check` prints and exits as it exits. Both call the same function, `Check.run`, one in the
process that keeps the chain and one in its own, so there is no second checker and no second report.

**Only a process of the same build is asked.** The address is a digest of every byte on the classpath
and of the version of Java. Every entry, and not this repository's jars alone, because a development an
import names is looked for on the whole classpath.

**With nobody to ask, the command checks by itself** and says so on the error stream. The verdict is the
same one, later. That covers a process that is ending, one with too many waiting, and one that does not
answer.

**Several checks run at once**, two unless `--serve` is told otherwise and never fewer. A search that does
not end keeps its thread, since no search looks at a clock (`docs/adr/0094`, sixth decision), so one
slot would be lost to the first of them.

**A process that can no longer be trusted ends.** It takes nothing new, finishes what it has and exits
with 1, so that whatever supervises it starts another. Three things bring that about:

- a check past fifteen minutes of processor time. That is twenty times the heaviest document measured,
  45 s, and is processor time because the same document took 17 minutes on the wall of a busy machine.
  How long a caller waits is the caller's `--wait`, two hours when it does not say: the slowest chain
  seen took 50 minutes and the slowest document 18;
- an `Error` out of a check. One thrown while an object initialises leaves its class dead, and every
  later check that needs it would fail for a reason that is not in its document;
- a file of the classpath that is not the one it started from, by size, time and identity, looked at
  before and after each check. A process loads its classes as it needs them, so one whose jars are
  replaced where they stand could go on as a mixture of two builds. A check that was running at that
  moment gets no verdict.

**Two statuses are added, and neither is about the document.** 3 is `--wait` run out, and 4 is no
verdict. `symbolum-check` exits with 1 on a fault, which is also what it exits with for a document that
does not check; that is the one place where the two commands answer differently, and it is on purpose.

**They meet in a directory only its user can enter**, under the runtime directory the environment names
where that belongs to the user, and otherwise under the one for temporary files. Whose it is has to be
asked: a session opened for a second user, as `sudo` opens one, can be handed the first one's. Both
sides refuse a directory somebody else owns or can enter, and a link to one, and both name the place
they looked in. A lock on a file that is never deleted makes the process the only one for its build.
Every message carries the length of each of its parts, so half an answer is not taken for a whole one.

## What was measured

On 2026-12-25, on the released 7.0.17 and a machine of 8 cores with a load average between 80 and 125,
so the processor times are worth something and the times on the wall are not:

- **A report does not depend on what the process does beside it or did before.** Four documents of
  seven theorems, checked four at once and one by one, twice each: the same bytes. Five documents
  of a consumer, 31 theorems, checked twice in one process and a third time after it had met more than
  8192 atoms: the same bytes. `symbolum-check` itself did not hold this on 7.0.17: a claim proved by
  rewriting cost 80 inferences alone, and 81 in the same command after a document with more names than
  the 8192 it shared the leaves of. That is repaired where it was, in the leaves `Conv.refl` shares,
  and the same two commands now print the same report.
- **Memory.** After a full collection the heap held 578 MB with the chain built, 594 after five documents
  and 594 after ten, checked one at a time. The two heaviest of them checked at once, in the two
  gigabytes the launcher gives, never left more than 651 MB behind a collection in 376 of them, and 594
  after a full one. On a quiet runner, with a full collection forced every half second while two
  documents of 1200 claims were checked, the most found live was 664, and the same two were checked in
  one gigabyte with no full collection. So the two gigabytes are three times what was seen live. They
  are not a bound: a search can make a term of any size, and an exhausted heap ends the process.
- **What a second check costs.** The same five documents took 90 s of processor together the first time and
  87 the second, with the chain already there: what is saved is the chain, 104 s, and not the
  document.

And on the same day through the two launchers, on a runner of GitHub's with nothing else running, from
the command to its verdict, each document alone:

| Document | `symbolum-check` | `symbolum-recheck` |
| --- | --- | --- |
| two claims | 32.9 s | 0.7 to 0.8 s |
| `Reproduced`, published here | 33.3 s | 1.2 to 1.7 s |
| 1200 claims by rewriting | 35.4 s | 2.7 to 3.3 s |

The process was ready 38 s after it was started. About 0.7 s of each answer is the command's own Java.

## What this does not do

- **Nothing on a machine that starts empty.** `symbolum-check FILE...` builds the chain once for all the
  files it is given, so in a CI job, where the process would have to build it first, there is nothing to
  gain and `symbolum-check` is the command to use.
- **It is not the language server**, which keeps a chain for one editor, over its standard streams, and
  answers with diagnostics. An editor should go on starting that.
- **It is not the notebook**, which holds a session that is written into. Here every question starts from
  the files on the disk and leaves nothing behind.
- **It is not the Temporal worker** (`docs/adr/0094`), which answers a workflow with documents sent as
  texts, over a network and with a queue somebody runs. This one reads the files of its own user, on
  one machine, and needs nothing installed.
- **It was not tried on macOS.** The limit on a socket's path there is respected by the name it is given,
  and a test holds the length; the rest is only expected to work. On Windows there is no owner to ask a
  directory for, so `--serve` refuses and the command always checks by itself.

## Rejected

- **The address as the version.** Every build of a checkout has the same version, so an edited
  checker would be answered by the one before it.
- **One check at a time, with a queue.** It was the first design, for fear that two at once would disturb
  each other's prices. The measurement above took the reason away.
- **Sharing the socket with `warm`** (`docs/adr/0096`). The two have the same shape, a chain kept by one
  process and asked by another, and are on opposite sides of `theories`: `warm` depends on `theories` alone and is
  not published, and this depends on the documents this repository publishes. What they could share is
  the opening of a socket, and it would take a module below both to hold it.
- **Starting the process from the command**, when it is not there. A process of two gigabytes that nobody
  asked for would then be what a person finds when they look for what is using their memory.

## Consequences

`published` gains a command and `bin/` a launcher. A change to how `Check` answers needs no change here,
and a change that makes a report depend on what a process did before is now a defect with a test against
it. If the native image of `docs/adr/0092` comes and starts in a second, this can go.
