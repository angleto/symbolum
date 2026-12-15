# 0094. A JVM service answers over gRPC, builds the theory once, and says what it is

- **Status:** proposed
- **Date:** 2026-12-15

## Context

Symbolum is packaged three ways, by the owner's decision of 2026-12-14: the libraries on Maven
Central for a long-lived JVM process, a native image installed directly (`docs/adr/0092`), and a
**Docker image running Symbolum as a service on a JVM**, for a caller that wants it over the
network. This record is the third. Nothing of it is built yet.

Today nothing here is a network service. `Notebook` listens on loopback with no authentication and
holds one `Session`, which is a single user's transcript; `LanguageServer` speaks over standard
streams to one editor. Both are adapters over the same domain, `Cost`, `Elaborate` and `Find`, and
the service is a third adapter over it. It adds no procedure.

Three facts decide most of what follows:

- **The theory is expensive and immutable.** Building `Chain.standard` took between 77 and 137 s
  in the runs of `docs/adr/0086` and 179 s at `8373183d` on a loaded machine, and
  `Linarith.standard` about 30 s of CPU. Once built it is never written: `docs/adr/0086` counts the
  mutable state in `kernel`, `logic`, `theories` and `tactics` and finds interning tables used
  through `putIfAbsent`, a `TrieMap`, Scala 3's thread-safe lazy values, and maps local to one call.
  So one theory can serve concurrent requests, and a container that builds it once amortises the
  cost over every request it answers.
- **A claim is cheap next to a network call, and a document is not.** A linear claim costs about
  0.1 s of CPU (the spike of `docs/adr/0092`); checking a document costs seconds to minutes. The
  first caller is Humus, whose service contract is gRPC with Protobuf and whose own rule is that a
  synchronous call across a boundary is worth it only when the work behind it is worth about a
  hundred times the boundary, otherwise it is batched or streamed.
- **The service leaves loopback.** Whatever answers on the network answers whoever reaches it, and
  a certificate read by somebody else has to say which build issued it.

## Decision (proposed)

**1. The protocol is gRPC, and the `.proto` file is the contract.** The service is described by one
`symbolum/v1/service.proto` in the repository. The server routes from the code generated from it,
and a client in any language consumes the code generated from the same file, so nothing is kept in
agreement by hand. The file is versioned by its package, `symbolum.v1`, and changes inside a
version only by adding fields and methods.

**2. The surface is the three stateless questions, and nothing that holds a session.**

| method | what it answers | the domain it adapts |
|---|---|---|
| `Ask` | a claim's outcome, statement, price and refusal, as `Ask` prints them | `Cost` |
| `AskStream` | the same for a stream of claims, each answered in the order sent | `Cost` |
| `Check` | a document's report, every declaration with its status, problems and price | `Elaborate`, as `Check --json` |
| `Find` | the three answers by name, constant and shape, each under its own heading, empty ones included | `Find` |
| `Identity` | the build the service is, and where its source is (decisions 5 and 7) | `Build` |

`AskStream` is the batching Humus's rule asks for: a caller with thousands of claims opens one
stream and pays the boundary once. `Session`, `assume` and `derive` are not offered. A session is a
transcript whose safety rests on holding exactly one theory per user, and a shared server holding
sessions would be the stateful component this record avoids. A caller wanting a session runs the
notebook.

**3. A refusal is an answer and an error is a status.** This carries decision 5 of `docs/adr/0092`
onto the wire. A claim refused, unsettled, failing or not provable comes back with status `OK` and
an outcome saying which, with the refusal's message as `Cost` writes it. A stack overflow, an
exhausted heap, a deadline that expired or a malformed request comes back as a gRPC status
(`INTERNAL`, `RESOURCE_EXHAUSTED`, `DEADLINE_EXCEEDED`, `INVALID_ARGUMENT`) with a stable code and
a detail, and never as an outcome. No layer between the domain and the wire may turn one into the
other: a caller that reads `Unsettled` has learned something about the claim, and a caller that
reads `INTERNAL` has learned something about the service.

**4. One theory per process, built before the service is ready, and requests on a bounded pool.**
The chain is built once at start. Every request runs on a thread of a fixed pool, each thread made
with the 4 MB stack the suite's forks get, which is decision 5 of `docs/adr/0092` for the same
reason: a procedure that recurses deeply overflows a default stack. The pool and the queue in front
of it are bounded, and a request that finds the queue full is refused with `RESOURCE_EXHAUSTED` at
once rather than waiting. Every request has a budget in CPU time, defaulting to one the operator
sets, beside whatever wall-clock deadline the caller's gRPC call carries; a claim that exhausts
either is answered `DEADLINE_EXCEEDED`, never `Unsettled`, because having run out of time is not a
fact about the claim. The order of answers inside a request is the sequential one, as
`docs/adr/0086` requires of any parallelism here.

**The budget needs something that does not exist yet, and this is the part of the decision with the
most work in it.** No procedure in `logic`, `theories` or `tactics` checks for an interruption or a
deadline: a grep on 2026-12-15 found one `InterruptedException`, in `Activity`, and none in a
search. So a service can stop waiting for a claim and cannot stop the claim, whose thread runs on
and holds its place in the pool until the procedure returns. A pool slot held by a claim nobody is
waiting for is the failure this would produce under load. The procedures therefore gain one
cooperative check, read at the top of each search loop, of a budget carried by the call; it is a
check that ends a search early and never one that changes what a finished search returns, which is
the property the suite pins. Until it exists the service does not offer a budget it cannot keep.

**5. Every answer names the build that gave it.** The response carries what `Build` reads from the
classes: the commit, whether the tree was dirty and which inputs differed, and whether the classes
were instrumented. It also carries the JVM's vendor and version. **It does not carry the image's
digest**, which the task that asked for this record expected. A process cannot read the digest of
the image it runs in: the digest is computed after the image is written, and anything the process
is told about it at run time is a claim by whoever started it. The digest is named by the
deployment, beside the response, and this record does not pretend the service can vouch for it.

**6. Readiness is the chain, liveness is the process.** The service implements gRPC's standard
health protocol. It answers `NOT_SERVING` until the chain is built and then `SERVING`, and nothing
afterwards makes it not ready except shutdown. Liveness is whether the process answers at all, and
no application fault is reported through it, so an orchestrator never restarts a container for
refusing a claim. On shutdown the service stops accepting requests, lets the ones running finish
within their deadlines, and exits as soon as none is left.

**7. The source is offered to every caller.** Symbolum is under the AGPL 3.0 or later. Its section
13 binds whoever runs a **modified** version for users over a network to offer those users the
corresponding source; an unmodified copy is not bound by that section. The service makes the offer
anyway, so that a deployment that patches it inherits a place where the offer already is:
`Identity` answers with the repository's address and the commit, and every response carries the
commit and whether the tree was dirty, which is how a modified build tells its caller that it is
one.

**8. Authentication is required off loopback, and the service refuses to start without it.** Bound
to loopback, the service needs no credentials, as the notebook does not. Bound to any other address
it requires mutual TLS: the operator gives it a server certificate and the authority whose client
certificates it accepts, and a call without a valid client certificate is refused before any work.
Started on a non-loopback address without both, the service exits naming every missing piece rather
than the first. There is no permission catalogue: every method is a read over a public theory, so
a caller is either admitted or not. The exposure this leaves is cost, not data: an admitted caller
can spend the service's CPU up to the bounds of decision 4, and nothing here limits one admitted
caller against another.

**9. The image is built by `dist`, beside the tarball, from one command.** `dist` gains
sbt-native-packager's `DockerPlugin`. The image runs as a non-root user, on a JVM base image pinned
by digest, with the same launcher and classpath the tarball ships, so there is one way the program
is assembled. The service itself lives in a new module, `service`, which depends on `published` and
is not published to Maven Central: like `lsp`, it is an adapter that ships as a program.

## What it does not cover

- **What a certificate is worth to its reader.** The service reports what the kernel built in its
  process. A reader who wants that independently checked still needs the export to Lean
  (`docs/adr/0081`), which the service does not run.
- **Fairness between admitted callers.** Decision 4 bounds the whole service and not each caller.
- **The digest of the image**, for the reason in decision 5.
- **Horizontal scaling.** Each container builds its own theory. A second container is a second
  build of 179 s, and nothing is shared between them; that is by design, since there is no state to
  share, and it is a cost a deployment that scales by request rate pays at every new container.

## Alternatives rejected

**HTTP with JSON, on the JDK's server the notebook already uses.** No new dependency, and `Check`
already writes JSON. Rejected because there would be no description of the interface that routes
traffic: the JSON is written by hand in `Elaborate` and read by hand by any client, which is two
sides kept in agreement by reading. It also has no streaming of the kind `AskStream` needs without
inventing one, and Humus would need an adapter of its own to reach it.

**MCP, which Humus uses for tools a model calls.** Right for a model choosing a tool, wrong for a
program putting thousands of claims: it is JSON-RPC over a session, with a schema per tool rather
than generated types, and built around one call at a time. An MCP server can be written over this service later, as an adapter over an adapter, and
nothing here prevents it.

**Sessions on the server.** Rejected in decision 2. The notebook's safety argument is that a session
holds one theory; a server holding many sessions for many callers would have to keep that argument
per caller, and it would become the only stateful component in the system.

**No authentication, relying on the network around the container.** It moves the decision to
whoever deploys the image and makes the image unsafe by default. Refusing to start is what makes the
safe configuration the only one that runs.

**The native image inside the container.** The owner's decision of 2026-12-14: a container adds
nothing to the native binary that installing it directly does not, and the native image changes
what a certificate rests on (`docs/adr/0092`). The service is the JVM's.

## Consequences

A new module and a new contract file, the gRPC and Protobuf libraries in the build, a Docker image
in `dist`, and the cooperative budget check of decision 4 in the procedures, which is the one change
below the adapter. The acceptance the task sets is what implementing this must show: the image builds
from one command, a corpus of claims across the procedures put to the running container comes back
with the same outcome, statement and price as `Ask` on the JVM, and readiness is seen to fail before
the chain is built and pass after it.
