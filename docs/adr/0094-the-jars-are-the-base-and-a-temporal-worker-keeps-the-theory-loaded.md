# 0094. The jars are the base, and a Temporal worker keeps the theory loaded for everybody else

- **Status:** proposed
- **Date:** 2026-12-15, rewritten on 2026-12-22 before acceptance, after the owner's decision of
  2026-12-17: the first version proposed a gRPC service in a Docker image, which is now the first of
  the alternatives rejected below

## Context

A program that wants a claim certified has to reach a process that holds the theory. Three facts
decide how:

- **The theory is expensive and immutable.** Building `Chain.standard` took 77 to 137 s in the runs of
  `docs/adr/0086` and 179 s of CPU at `8373183d`. Once built it is never written, so one theory serves
  every thread of its process, and a process pays for it once.
- **A claim is cheap next to that and a document is not.** A linear claim costs about 0.1 s of CPU,
  measured in the spike of `docs/adr/0092`; a document takes seconds to minutes.
- **The callers already run tasks, and already scale them.** The first caller is a data system whose
  work is distributed tasks and durable workflows in several languages. It asks that a prover be used
  inside a task and not as a server beside it, because a server would be one more component to size
  and scale. Its workflows are Temporal's, where a workflow in one language calls an activity
  written in another through a task queue.

## Decision

**1. The base mode is the libraries, inside the caller's own JVM.** A long-lived JVM process, an
executor of a distributed job or a service that is already there, depends on
`garden.xeno %% symbolum`, builds the chain once and asks it from any thread. This needs nothing that
does not exist: the coordinates are on Maven Central.

**2. For a caller that is not a JVM, or that asks from a workflow, there is a Temporal activity on a JVM
worker that keeps the theory loaded.** The worker opens no port and defines no protocol. It polls one
task queue of a Temporal server the caller already runs, and it is scaled as every other activity
worker of that caller is: by the queue's backlog. Two activities, stateless:

| activity | what it answers | the domain it adapts |
|---|---|---|
| `SymbolumAskClaims` | a list of claims, each with its outcome, statement, conditions, what it rests on and the page `Ask` prints | `Ask.answer` |
| `SymbolumCheckDocument` | a document given as text, with the texts it imports: the report `Check --json` prints | `Check.document` |

A **list** of claims and not one, because a workflow step costs several writes to the server's history
and a claim costs a tenth of a second: a caller with a thousand claims makes a few steps of them.
There is no session and no `assume`: a session's safety rests on holding one theory for one user,
which is the notebook.

**3. The module is an adapter and holds no logic of the domain.** `modules/temporal` depends on
`published` and turns answers into messages. What it needed and the domain did not give as data was
given by the domain: `Ask` prints a page, and `Ask.answer` is now what the page is made from;
`Check` read files, and `Check.document` is now what it does to each. Both commands go through them,
so there is one path to an answer.

**4. A refusal is an answer and a fault is a failed activity.** A claim refused, unsettled, false or
unreadable, and a document that does not check, are results. The activity fails for a request that
does not read (`SymbolumInvalidRequest`), a stack overflow or any exception of the prover
(`SymbolumFault`), an exhausted heap (`SymbolumOutOfMemory`) and a worker that is stopping with claims
left (`SymbolumWorkerStopping`). The type is what a caller branches on. The last two are retried, and
the first two are not, since they do the same at every attempt. For that the request arrives as JSON
and the activity reads it: read by the SDK, one with a misspelt field failed with an error of the
SDK's own that Temporal retries, without limit by default. A fault says nothing
about the claim, and nothing here turns one into an outcome. The failure names the activity and
carries no stack trace; the worker's log has the trace under the same activity, workflow and run.

**5. The worker does not exist until the chain is built.** `Serving.start` builds the prover and then
makes the worker, so while the chain is being built no poller is on the queue, a task that arrives
waits on the server, and another worker can take it. A build that fails ends the process with a
failure and never polls. There is one chain per process, shared by its threads.

**6. A search cannot be cancelled, and the worker says so instead of pretending.** No search in
`logic`, `theories` or `tactics` looks at an interruption or a deadline: on 2026-12-22 a search of
their sources, and of `kernel`, `sat` and `published`, for the interruption calls, the clock and the
deadline words found the clock read only to print a duration, and one `InterruptedException`, in the
thread that prints `Activity`'s status. So, when an activity outlives its limit:

- the caller gets its timeout when the limit passes;
- the thread runs on until the search returns, and the slot stays taken until then;
- the late answer is dropped by the server;
- the remaining claims of the same request are not asked.

The search runs **on the activity's own thread** so that a slot is a running search and never less:
handing it to another thread and freeing the slot would let abandoned searches pile up past the bound
the operator set. The slots are `Parallel.threads`, every processor unless `symbolum.threads` says
otherwise, and work beyond them stays on the server.

**Heartbeats are sent, from other threads.** They buy two things and not a third. A worker that dies is
noticed within the heartbeat timeout rather than the whole limit, and an activity that was cancelled
or timed out is noticed by the worker, which is how the remaining claims are not asked. They do not
stop a search.

`WorkerSpec` measures the first two consequences and the last against Temporal's test server, with a prover
that holds its thread as a search does, and `AnswersSpec` runs a real search on an interrupted thread to
its answer. How long a real search runs past its limit was not measured: it is as long as that search.

**What would stop one is a cooperative check in the searches**, read at the top of each loop, which
ends a search early and never changes what a finished one returns. It is a change below this module,
in the procedures, and it is not made here. Until it exists a claim that never ends takes a slot until
the worker is restarted, and a caller must bound its attempts, because Temporal's default is to retry
without limit and each retry would take another.

**7. Every answer names the build that gave it**, read from the classes by `Build`: the version, the
commit, every reason the classes cannot be rebuilt from it (a dirty tree, instrumentation, modules of
two commits), and the JVM. The digest of a container image is not among them, since a process cannot
read the digest of the image it runs in; the deployment names it.

**8. The destination is explicit and the credentials are not on the command line.** `--target`,
`--namespace` and `--task-queue` have no default and are not read from the environment or from the
profile file Temporal's tools share, and the worker prints them before it connects. The API key and the
certificates are read from the environment, under the names Temporal's own tools use, by Temporal's
own reader. A server that is not this machine is reached encrypted, or with `--plaintext` said aloud;
an API key is never sent unencrypted, nor to a server whose certificate is not verified. Every fault
in the configuration is reported at once.

**Who may ask is the server's to decide.** The worker answers whatever the queue gives it. Whoever may
start work in that namespace can spend the worker's processors up to its slots, and can read
nothing, since the theory is public. The claims and the answers are in the workflow's history as the
caller's client wrote them.

**9. It ships in the distribution, as `bin/symbolum-worker`, and no published module depends on
Temporal.** The launcher is one more line of the allowlist `dist` ships by. The price is size: on
2026-12-22 the SDK and what it brings were 41 MB of a tarball of 92. Two of the libraries it brings,
Jackson and Micrometer, had published advisories at the versions it asks for, and `build.sbt` raises them
with the reason beside the versions. The module is not published, and `PublishedDependenciesSpec` reads what sbt resolves for every project, transitive
dependencies included, and fails when a published one reaches `io.temporal`.

## What it does not cover

- **What a certificate is worth to its reader.** The worker reports what the kernel built in its
  process. A reader who wants that checked independently needs the export to Lean (`docs/adr/0081`).
- **A caller that is not a JVM and asks about one claim at a time inside its own process.** A task queue
  costs more than the claim there. That is the native image's case, `docs/adr/0092`.
- **A container image.** The tarball and a JVM are what an image would hold, and none is built here. An
  image that packages the worker is not the service rejected below: it opens no port either.
- **Encryption of the claims in the workflow's history.** A caller that encrypts its payloads with a
  codec needs a worker given the same one, and this one uses the SDK's default converter.
- **The size of an answer.** Temporal bounds one, 2 MB by default, and a list of claims long enough to
  pass it fails after it was computed. The caller chooses the length of the list.

## Alternatives rejected

**A gRPC service in a Docker image**, which was this record's first version: a `.proto` of its own, a
stream for batching, the gRPC health protocol, mutual TLS off loopback, and a bounded pool that
refuses when full. Rejected because it is the server the first caller excludes, and the reason holds
for any caller: it is a component with its own replicas, its own load balancing, its own
authentication and its own backpressure, all of which a task queue already has. Two of its parts show
the difference. Its full queue answered `RESOURCE_EXHAUSTED` and left every caller to write the retry,
where a task waits on the server until a slot is free. And its readiness needed a protocol so that
nothing was sent to a container still building its chain, where a worker that is not ready is one that
does not ask. What it had right is kept, in decisions 4, 5, 6 and 7.

**The searches on a pool of the worker's own, with the activity answered when the caller stops
waiting.** The slot comes back at once, and that is what is wrong with it: the search is still running,
and the bound on running searches is then no bound.

**Asynchronous completion**, where the activity returns and its result is sent later. The SDK then no
longer counts the activity against the worker's limit, which is the same loss.

**One activity per claim only.** Simpler, and it makes a workflow's history the most expensive part of
certifying a claim. A list of one claim is the same thing.

**The answer as text only, the page `Ask` prints.** The caller would parse a page written for a person to
learn whether its claim was proved.

**Protocol Buffers for the messages.** The first caller has schemas of its own for claims, and two
messages of a few fields do not need a second one here. Every Temporal SDK reads JSON objects without
a converter.

**A module of the distribution that is a second tarball**, to spare a person at a terminal the SDK's
jars. It would be a second classpath, a second launcher script and a second release asset to keep in
step, to save the size decision 9 gives.

## Consequences

A new module, `temporal`, unpublished, and the Temporal SDK with its gRPC, Protobuf and Jackson in the
distribution and nowhere else. `Ask` and `Check` gain a form that returns data, in a published module,
and print what they printed. `docs/temporal-worker.md` is the reference for whoever starts the worker
or calls it.

The strongest objection is that a worker whose slots are all held by searches nobody wants looks alive
and does nothing. It is conceded: decision 6 bounds the damage to the slots and does not remove it, and
the check that would is named there.
