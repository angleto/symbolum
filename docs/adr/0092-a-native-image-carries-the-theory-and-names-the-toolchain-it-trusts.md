# 0092. A native image carries the theory, and names the toolchain it now trusts

- **Status:** proposed
- **Date:** 2026-12-14, revised the same day before acceptance, when the owner made the native image one of three packagings beside the libraries and a JVM service in Docker; revised on 2026-12-21, still before acceptance, when the enumeration of decision 3 was built on a probe and measured, and the builder's interface it rests on turned out to be public where this record had said internal; revised on 2026-12-22, still before acceptance, when the standard chain was measured and the check of decision 3 moved from every start to once per binary

## Context

A program that wants one claim certified pays for the theory before it can ask. On the JVM the
chain is built by running the kernel, every time a process starts: about 30 s of CPU for
`Linarith.standard` in a spike of 2026-11-18, and 179 s of CPU, 110 s of wall clock, for
`Chain.standard` measured on 2026-12-14 at `8373183d` on Temurin 21, on a machine whose load average
was under 3.5. A long-lived JVM pays it once and a caller that creates a process for one call
pays it every time, which makes Symbolum unusable from such a process.

**This is one of three ways Symbolum is packaged, decided by the owner on 2026-12-14, and the
other two are not affected by it.** The libraries reach a JVM as Maven coordinates, and a long-lived
JVM process holding them pays the theory once. A Docker image runs Symbolum as a service on a JVM,
for a caller that wants it over the network, and pays it once per container. The native image is
installed directly, not shipped in a container, and is for the caller that neither of those
serves: a process created for one call, or a program in another language that wants the prover
inside its own process. This record is about the third, and only a certificate the third issues
rests on what it adds.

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

**3. What the image heap holds is checked, not believed, once for each binary and by that binary,
and a binary that fails the check is not published.** At build time, after the theory is built,
every `Kernel.Thm` the image heap will hold is enumerated and held in one array the binary keeps,
and the builder computes a digest over the theory's signature, definitions and axioms and over
each of those theorems: its hypotheses, its conclusion and the axioms and facts it rests on. The
step of `dist` that builds the binary then runs that binary in a mode that recomputes the same
digest over the same array, and publishes the binary only when both digests are present and equal,
naming both when they are not. It records the binary's SHA-256 beside the digest. The enumeration
has to be every theorem and not the theory's, because a class initialised at build time can hold
theorems beside it: `Conv` keeps a reflexivity theorem per atom in a static table, 473 of them after
building `Chain.standard` by the count in its own comment, and any static a later change adds that
holds a theorem when the image is written is in the same position. A digest of the theory alone
would leave those in the process with nothing having read them.

**The image carries the whole closure of the theory's proofs, as the JVM process does.** A
theorem holds its derivation and a derivation holds its premises, so the heap holds every proof
the chain ran and not only its lemmas: on 2026-12-22, at `0d255437`, the 1253 entries of the
library of `Chain.standard` reached 4 476 535 theorems through `Derivation.premises`, against
4 491 833 `Kernel.Thm` live in a JVM holding the chain and the cost report, 18.3 million objects
and 552 MB in all. Carrying less is not available without changing what the process answers:
`Derivation.axiomsOf` under an interface enters every citation outside it, which is the line of
every page `Ask` prints naming the laws of the reals a proof used; `Derivation.restingOn` walks
through citations by construction; `Check` replays everything, which `docs/adr/0047` keeps; and
the export to Lean writes every step.

**Once per binary and not at every start, because the answer is the same at every start.** The
digest is a function of the binary's bytes: structural hashes of terms and types, no identity hash,
no clock, nothing the process reads from outside itself. A binary that passed answers the same each
time it starts, and a binary whose bytes changed after it passed is a different binary, with a
different SHA-256, which every certificate it issues names by decision 6. What a check at every
start adds is its cost, and over the whole closure that cost is the one this record exists to
remove: the same digest over those 4 476 535 theorems took 2.5 to 2.8 s on a warm HotSpot on
2026-12-22, and by the cost per theorem the binary showed on 2026-12-21 it would take 5 to 7 s in
the binary, which is an extrapolation and not a measurement. It also reads the whole image heap,
where a process that does not walk the closure maps only the pages it touches; that is how the
runtime maps an image heap, and it was not measured here. Until 2026-12-22 this decision had the
binary recompute the digest at every start, written after a probe whose heap was 28 times smaller.

What that check establishes: every theorem a published binary holds states what the builder's
kernel proved, so a defect in the snapshot or in the mapping that changes a statement stops the
binary at `dist` rather than reaching a caller. What it does not establish, each named so it is not
assumed:

- **That the binary a caller runs is one that passed.** Nothing checks that at start. A certificate
  from a binary that did not pass names a SHA-256 that no run of `dist` recorded, and the reader of
  the certificate refuses it there. A caller running such a binary locally gets answers and no
  warning, and a check at start would not repair that, since whoever changed the binary can remove
  the check with it.

- **That the builder's JVM ran the kernel correctly.** Decision 4 compares the theory's digest from
  the binary with the one the suite's JVM computes at the same commit, which covers the statements
  and nothing about how they were reached.
- **That the code compiled ahead of time runs the rules correctly** when a claim arrives. A
  miscompilation, or an analysis that judged a reachable check unreachable, is believed as a JIT
  compiler's would be on the JVM. Decision 4 samples it and cannot exclude it.
- **That the enumeration missed nothing.** The builder reports every object of a class as its
  analysis reaches it through `registerObjectReachabilityHandler`, which is public API: in the
  pinned toolchain it is declared on `Feature.DuringSetupAccess`, the interface a feature is handed
  while the builder is set up. Putting the enumerated theorems and the digest into the image heap
  after the analysis has scanned them is not public: it takes `rescanObject` on the builder's
  internal `FeatureImpl.DuringAnalysisAccessImpl`, and pinning the toolchain is what makes that
  usable, since a release that changes it breaks the build at the toolchain update rather than in
  use. That the analysis reports every theorem the heap will hold is believed of the builder and
  sampled by the controls below; it is not proved.

**Measured on 2026-12-21, on a probe outside the repository**, at `9635a816` with GraalVM CE
25.6.5.1, building `Linarith.standard` and one theorem at build time, load average between 15 and
48 on 8 cores. The probe's digest covered each theorem's hypotheses and conclusion, through a
memoised 64-bit structural hash of each term fed into SHA-256. It did not cover the theory's
signature, definitions and axioms or what each theorem rests on, so it is narrower than decision 3.

| question | answer |
|---|---|
| theorems the analysis reported | 157 658, in two iterations of the analysis: every `Thm` holds its derivation, and the derivation holds its premises, so the heap carries the closure of every proof and not only the lemmas |
| the theorem proved at build time among them | yes |
| `Conv`'s reflexivity theorems among them | 279 of 279 |
| a premise of an enumerated theorem not enumerated | none |
| builder's digest against the one recomputed at start | equal |
| cost of recomputing it at start | 199 to 240 ms of wall clock over four runs, against 0.31 to 0.37 s for the whole process proving one to three claims |
| one byte of the image heap changed, `real_lt` to `real_lu` | the digests differed; the same binary without the check proved `x < y ==> x < y + 1` with the statement reading `real_lu` |

The last row is the reason for this decision, observed rather than argued: a heap the snapshot
got wrong hands the caller a theorem the kernel never built, and nothing else in the process
notices.

One finding the probe also produced, and it constrains the design: an `int` array the feature
wrote after the analysis had first scanned it reached the binary holding its initial `0`, with no
error from the builder, while a `String` array written and rescanned in the same step arrived
correct. So a value written into the image heap late can be lost silently. The step of `dist`
therefore refuses a binary whose builder's digest is absent as well as one whose digest differs, and
the digest is carried by a path that has been seen to arrive, which a test asserts on every build.

**Measured on 2026-12-22 on the standard chain**, at `0d255437` with the same toolchain: a build of
the binary with `Chain.standard` built at build time and 8 GB given to the builder ran out of
memory in the analysis after 45 minutes, at a load average between 13 and 16, so the builder needs
more than 8 GB for the standard chain and how much more is not measured. The same build had to set
`symbolum.heartbeat` to `0` on the builder: `Activity` starts a thread and keys a map by threads
while it records, and neither can be written into an image heap. The setting is read when the chain
is built, so the binary has no heartbeat whatever its own setting says.

**4. The binary and the JVM are compared on the same claims, and a binary is published only from a
run where they agreed.** A corpus of claims across the procedures, the arithmetic decision
procedures, the quantified fragment and the cost report included, is put to the JVM and to the
binary, and the two must agree on the outcome, the statement proved and what it rests on. The
theory's digest must be the same from both. The reflection configuration is traced over that
corpus; the spike traced four shapes of linear claim and covered none of the other procedures. The
build cost 21 minutes for `Linarith.standard` in the spike and more than 45 for `Chain.standard`,
so this runs where a binary is built and is not part of `tools/sbt test`; it is a gate on
publishing a binary rather than on a push.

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

**The image carries the theory's lemmas and not the proofs under them.** A citation that kept the
sequent and a summary of what the fact rests on, without the fact, would bring the heap down to the
library's 1253 entries. It is rejected because the process reads past citations, as decision 3
lists, and because a theorem whose derivation cannot be walked is an axiom the builder vouched for:
it would change the kernel's record to package the kernel.

**Proofs of equal statements shared, so the closure holds each statement once.** `Derivation.walk`
counts by identity on purpose, so that a proof using a fact three times is priced at three, and
sharing would change the prices `Cost` reports. A packaging concern does not reach that far.

**The digest recomputed at every start.** This record decided it until 2026-12-22. Decision 3 has
the measurement and the argument: the answer cannot change between two starts of one binary, and
the cost grows with the closure.

**A service holding one theory, as the only answer.** It shares the cost across calls, needs no new
toolchain and leaves the trusted base where it is, and it is one of the three packagings for that
reason. It is not an answer for a caller that wants the prover inside its own process, because
every claim then crosses a network and the service is a component the caller has to size and keep
running. So it stands beside the native image and does not replace it.

**Checkpointing a JVM process and restoring it.** A restored process image is the same class of
trust as an image heap, a whole heap written by one program and mapped by another, with the JIT's
state in it, and it adds the checkpointing tool to the trusted base. It was not measured.

**The JDK's own ahead-of-time cache.** As of JDK 25 it stores loaded and linked classes and
profiles, to our reading of the JEPs that introduced it, and not an application's heap, so it
shortens class loading and leaves the theory to be built at start. Not measured.

**Identifying the toolchain by its package manager's name, or by the hash of an archive.**
Decision 2 has the measurement: the same tree arrives in two archives with two hashes.

**A container image for the toolchain, or for the binary.** For the toolchain, its digest would pin
it as well and adds a container runtime to every build; the owner chose an installed toolchain on
2026-12-14. For the binary, a container adds nothing a direct installation lacks, since the binary
needs no runtime beside it; the container Symbolum ships is the JVM service's.

## Prior art

Isabelle keeps its theories as heap images saved by Poly/ML and loaded at start, so a theorem there
already rests on the saving and loading of a heap; this is that arrangement for the JVM, with the
check of decision 3 that a heap image of that kind does not carry. This is written from general
knowledge of Isabelle, not from a measurement taken here.

## Consequences

The native image is built by `dist`, beside the tarball, as a step of packaging, and `dist` runs
the check of decision 3 on the binary it built. Each platform gets one build per kernel change: 21
minutes and 1.6 GB on Linux for `Linarith.standard` in the spike, and more than 8 GB of builder
heap for `Chain.standard`, a figure `dist` will state as its limit once it is measured. The binary is
a separate artefact with its own identity. A change to the kernel, to the chain or to the toolchain
invalidates every binary built before it. A stale binary still passes decision 3, since its heap is
the one its own builder wrote; what tells it apart is the commit and the SHA-256 that decision 6
writes into every certificate it issues. When this record is accepted, `AGENTS.md` names the image's
additional trusted parts in its section on the trusted base, in the same change. The shared library
with exported entry points, callable from Python and from another JVM, is built on this decision
and is not part of it.

The figures above are photographs of the days named and are not kept current.
