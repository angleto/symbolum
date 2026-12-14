# 0092. A native image carries the theory, and names the toolchain it now trusts

- **Status:** proposed
- **Date:** 2026-12-14

## Context

A program that wants one claim certified pays for the theory before it can ask. On the JVM the
chain is built by running the kernel, every time a process starts: about 30 s of CPU for
`Linarith.standard` in a spike of 2026-11-18, and 179 s of CPU, 110 s of wall clock, for
`Chain.standard` measured on 2026-12-14 at `8373183d` on Temurin 21, on a machine whose load average
was under 3.5. A caller that creates a process for one call, a task in a distributed job or an
activity in a workflow engine, cannot pay that. Running Symbolum as a server that keeps one theory
for many callers was considered and rejected by the owner on 2026-11-18: the caller uses it as a
library, inside its own process.

GraalVM's `native-image` can run a program's static initialisers while it builds the binary and
write the objects they created into the binary, as an image heap the runtime maps at start. The
spike did that with the chain: the theory was built at build time and took no measurable time at
start, four claims cost 0.35 to 0.45 s of CPU for the whole process against 34 s on the JVM, and
the resident set was 80 MB against 281 MB. The build took 21 minutes and 1.6 GB; the binary was
35 MB, 28 MB of it image heap.

**It changes what a theorem in that process rests on, and this record is the accounting.** A
theorem here is believed because `Kernel` built it, and `Kernel.Thm` has a private constructor so
that nothing else can. A theorem in the image heap was built by `Kernel`, in another process, on
another JVM, and arrives in the process that uses it as bytes the runtime maps. No Symbolum
deserialiser runs, and a deserialisation takes place all the same.

## Decision

**1. The native image is a second way of running the same kernel, and a certificate it issues
rests on more than one issued on the JVM.** Nothing in `modules/kernel` changes, and a certificate
issued on the JVM rests on exactly what it rested on before. A certificate issued by the image
also rests on four parts of the toolchain, which the section "The trusted base, exactly" in
`AGENTS.md` will name for the image once this record is accepted:

| part | what it does here | what a defect in it could do |
|---|---|---|
| the builder's JVM, GraalVM's HotSpot | runs the kernel at build time | the same as any JVM, and it is not the JVM the suite runs on |
| the heap snapshot and its mapping | writes the theory's objects, and SubstrateVM maps them at start | hand the process a theorem whose statement is not the one built |
| the AOT compiler and its closed-world analysis | compiles every rule the process runs at run time | remove or miscompile a check, as a JIT compiler could on the JVM |
| the SubstrateVM runtime | collects garbage, raises errors, holds threads | the same class of exposure as a JVM's runtime |

The first, third and fourth have counterparts on the JVM, a runtime and a compiler that a reader
already believes, and what changes is which ones. The second has no counterpart there, and it is
the one decision 3 is about.

**2. The toolchain is identified by the digest of its installed tree, per platform, and the build
refuses another.** The digest is SHA-256 over the sorted list of every regular file's path, relative
to the root, with its SHA-256, and of every symbolic link's path with its target. It is written
once per platform in the repository, and the native build computes it before anything else and
stops naming both values when they differ. Neither the name a package manager gives a release nor
the hash of an archive identifies it, and that was measured: GraalVM CE 25.6.5.1 for Linux on x86
arrives through SDKMAN as a zip of 321 136 761 bytes and from the project's GitHub release as a
tar.gz of 316 288 933 bytes, with different hashes, and the two extracted trees are the same 736
files with the same contents and the same links. The digest of the sorted per-file hashes was
`1a31442c5faf639c8fe6aed761eba28cb305f651123f2f6fc6eb5a98a9c55a9a` for both, on 2026-12-14; it did
not cover the links, which were compared separately and are covered by the definition above.

**3. What the image heap holds is checked at start, not believed, wherever a check can reach it.**
At build time, after the theory is built, every `Kernel.Thm` the image heap will hold is
enumerated and held in one array the binary keeps, and the builder computes a digest over the
theory's signature, definitions and axioms and over each of those theorems: its hypotheses, its
conclusion and the axioms and facts it rests on. The binary recomputes the same digest over the
same array when it starts and refuses to start when the two differ, naming both. The enumeration
has to be every theorem and not the theory's, because a class initialised at build time can hold
theorems beside it: `Conv` keeps a reflexivity theorem per atom in a static table, 473 of them after
building `Chain.standard` by the count in its own comment, and any static a later change adds that
holds a theorem when the image is written is in the same position. A digest of the theory alone
would leave those in the process with nothing having read them.

What that check establishes: every theorem the process starts with states what the builder's
kernel proved, so a defect in the snapshot or in the mapping that changes a statement stops the
process rather than reaching a caller. What it does not establish, each named so it is not assumed:

- **That the builder's JVM ran the kernel correctly.** Decision 4 compares the theory's digest from
  the binary with the one the suite's JVM computes at the same commit, which covers the statements
  and nothing about how they were reached.
- **That the code compiled ahead of time runs the rules correctly** when a claim arrives. A
  miscompilation, or an analysis that judged a reachable check unreachable, is believed as a JIT
  compiler's would be on the JVM. Decision 4 samples it and cannot exclude it.
- **That the enumeration missed nothing.** The builder's API for visiting the objects of a class as
  the analysis reaches them, `registerObjectReachabilityHandler`, is in the builder's internal
  `svm.jar` of the pinned toolchain and not in the public `Feature` interface, read from the jars on
  2026-12-14 and not yet seen working. Pinning the toolchain is what makes an internal interface
  usable here: a release that changes it breaks the build at the toolchain update rather than in
  use. Until it has been seen enumerating theorems known to be present, the check is unbuilt, and
  this record does not count it as held.

**4. The binary and the JVM are compared on the same claims, and a binary is published only from a
run where they agreed.** A corpus of claims across the procedures, the arithmetic decision
procedures, the quantified fragment and the cost report included, is put to the JVM and to the
binary, and the two must agree on the outcome, the statement proved and what it rests on. The
theory's digest must be the same from both. The reflection configuration is traced over that
corpus; the spike traced four shapes of linear claim and covered none of the other procedures. The
build costs about 21 minutes per platform, so this runs where a binary is built and is not part of
`tools/sbt test`; it is a gate on publishing a binary rather than on a push.

**5. An error is not a refusal.** A missing reflection entry, a stack overflow or an exhausted heap
in the binary reaches the caller as an error, never as a claim refused or not provable, and no
adapter over the library may translate one into the other. The arithmetic procedures return
`Either` and do not catch, which is right, and it means the adapter is where this is kept. A
library entry point called on a thread the caller made runs on that thread's stack and not on the
4 MB the suite's forks are given, so the entry points run the work on a thread of their own with
that stack.

**6. A certificate from the binary names the binary.** Beside the commit `Build` reads from the
classes, it carries the binary's SHA-256 and the toolchain's digest, so a reader can tell a
certificate whose trusted base includes this toolchain from one that does not.

## Alternatives rejected

**The image carries the proof record, and the kernel replays it at start.** It is the alternative
that takes the snapshot out of the trusted base entirely: the image would hold text, and a corrupt
text would be refused by the kernel rather than believed. It was measured before being rejected.
`Chain.standard` was built under the JVM's flight recorder at `8373183d`, and of 3 639 execution
samples, 1 910, or 52.5%, had a rule of `Kernel` on the stack and 2 715, or 74.6%, a frame of the
`kernel` package. A replay performs every one of those inferences and skips only the search that
chose them, so it costs at least about half of building the chain, tens of seconds at start against
none. The figure is a lower bound, since the recorder kept the 200 frames nearest the leaf and a
rule called deeper than that is not counted; it was taken on `Chain.standard` and on HotSpot rather
than on `Linarith.standard` and on the binary. An error of a factor of three in either direction
still leaves seconds per process, which is the cost this record exists to remove. No replay of a
record into theorems exists today: `Proof` writes one and `modules/checker` reads it without
producing a `Kernel.Thm`.

**A server holding one theory.** It shares the cost across calls and needs no new toolchain, and it
makes Symbolum a service to deploy and keep running beside every caller. The owner rejected it on
2026-11-18.

**Checkpointing a JVM process and restoring it.** A restored process image is the same class of
trust as an image heap, a whole heap written by one program and mapped by another, with the JIT's
state in it, and it adds the checkpointing tool to the trusted base. It was not measured.

**The JDK's own ahead-of-time cache.** As of JDK 25 it stores loaded and linked classes and
profiles, to our reading of the JEPs that introduced it, and not an application's heap, so it
shortens class loading and leaves the theory to be built at start. Not measured.

**Identifying the toolchain by its package manager's name, or by the hash of an archive.**
Decision 2 has the measurement: the same tree arrives in two archives with two hashes.

**A container image for the toolchain.** Its digest would pin the toolchain as well and adds a
container runtime to every build. The owner chose an installed toolchain on 2026-12-14.

## Prior art

Isabelle keeps its theories as heap images saved by Poly/ML and loaded at start, so a theorem there
already rests on the saving and loading of a heap; this is that arrangement for the JVM, with the
check of decision 3 that a heap image of that kind does not carry. This is written from general
knowledge of Isabelle, not from a measurement taken here.

## Consequences

Each platform gets one build per kernel change, about 21 minutes and 1.6 GB on Linux in the spike,
and its binary is a separate artefact with its own identity. A change to the kernel, to the chain
or to the toolchain invalidates every binary built before it, and decision 3 is what makes a stale
one refuse to start rather than run. When this record is accepted, `AGENTS.md` names the image's
additional trusted parts in its section on the trusted base, in the same change. The shared library
with exported entry points, callable from Python and from another JVM, is built on this decision
and is not part of it.

The figures above are photographs of the days named and are not kept current.
