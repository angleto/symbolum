# 0106. A document is checked again by a process that keeps the chain

- **Status:** proposed
- **Date:** 2026-12-25, revised 2026-12-26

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
import names is looked for on the whole classpath. The entries are those of the class loaders as well as
the JVM's own: through sbt the JVM is launched with sbt's jar whatever the checkout, and two checkouts
answered each other. Where they do not hold the file this command itself was loaded from, the build
cannot be told: nobody is asked, and `--serve` refuses.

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
does not check, and here the two are told apart. `--wait` covers all the caller waits for, the check the
command makes by itself included. `--serve` exits with 0 where it was meant to end, 1 where it can no
longer be trusted, 2 where it never started, and 3, which is the JVM's own, where the heap ran out.

**They meet in a directory only its user can enter**, under the runtime directory the environment names
where that belongs to the user, and otherwise under the one for temporary files. Whose it is has to be
asked: a session opened for a second user, as `sudo` opens one, can be handed the first one's. Both
sides refuse a directory somebody else owns or can enter, and a link to one, and both name the place
they looked in. A lock on a file that is never deleted makes the process the only one for its build.
Every message carries the length of each of its parts, so half an answer is not taken for a whole one.

**How deep a text may go is counted.** The verdict on a deep document was the stack's to give, and what
a stack holds depends on what the JVM has compiled by then: 1500 parentheses ended a process that had
just started and were proved by one that had checked sixty documents. So the reader counts, and refuses
past 10000 levels with the line, for everything that reads a text here and not for this command alone;
and all of it runs on threads with 512 MB of stack, eight times what the dearest text of that depth
takes with the interpreter alone. Catching the overflow was rejected, because where it falls is what moves.

## Where the two commands differ

Where both check a document to its end, they print the same bytes and exit the same way. What was found
to differ, asked of both on 2026-12-26:

| | `symbolum-check` | `symbolum-recheck`, answered by a process |
| --- | --- | --- |
| a file that is there and cannot be read | 1, and a trace of Java's | 4, and one line |
| a check past fifteen minutes of processor time | goes on | 4 |
| a wait that runs out | has no such option | 3 |
| memory | a quarter of the machine's, for itself | two gigabytes, for every check at once; 4 where they run out |
| the line a minute that says what a long check is doing | on its error stream | on the process's |

The files are read by the process, with its rights and its view of the disk. That was not tried with a
process whose rights are not its caller's, and what follows from it is that such a process should not be
kept.

Three more were found and are gone, each because the command now checks by itself and says so: a name
under `/dev` or `/proc`, which is another file in another process; a name outside ASCII, where the
process was started in a locale that cannot write it; and a file of the classpath replaced before the
question.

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

**The stack, and the limit it carries.** On 2026-12-26, on runners of GitHub's, 42 shapes of document were
each checked at 250 levels and at twice as many until 16000, on a stack large enough for all, reading how
much of it had been touched; and again until 2000 with nothing compiled:

| Shape | KB per level, compiled as it runs | KB per level, interpreter alone |
| --- | --- | --- |
| `(0 + (0 + ... x)) = x`, five methods | 1.4 under 1000 levels, 0.5 at 16000 | 1.4 |
| `x + 0 + ... + 0 = x`, for each operator | 0.4 at 1000, 0.3 at 16000 | 1.5 |
| `have` inside `have` | 3.4 at 1000, 1.8 at 16000 | still being measured |
| `cases` inside `cases` | 5.9 at 500, 4.3 at 2000 | still being measured |

So a step of a proof takes about four times what a level of a term does, and the stack is chosen from the
step. The limit is one number for both, and it refuses nothing that `symbolum-check` could check before: on
the megabyte its stack was by default, the cheapest shape found, 107 bytes for each level it is counted at, reached
9800. A definition can make a term deeper than the text that uses it, at 0.8 KB a level: the stack
carries more than 600000 of those, and 16000 were not checked in two minutes, so what ends such a
document is the limit on processor time.

**The depth is not a limit on memory.** Three gigabytes ran out on 32 negations, `~~...~p ==> p` by `auto`,
and on a proof of 8000 steps, whose report holds at each step the text of all that is known there. Both
are the checker's own and are to be repaired there. Until then such a document gets 4 here, and the process
ends and has to be started again.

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
