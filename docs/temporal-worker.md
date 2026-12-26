# The Temporal worker

**EXCERPT — for anyone scanning the index:**
How a workflow in any language asks this system for a proof: starting the worker, the two activities
and their messages, what a failure means, and what happens to a search that outlives its limit. The
decision is `docs/adr/0094`. A program on the JVM does not need any of this: it depends on the
libraries and asks in its own process.

*If you modify this file and this excerpt no longer accurately describes its content, you must
update it.*

## Starting it

```sh
bin/symbolum-worker --target HOST:PORT --namespace NAME --task-queue NAME
```

The three flags have no default. The worker prints them, connects, builds the standard chain, and only
then polls the queue, so whether it is ready is whether the queue has a poller. It opens no port.

| what | where it is read from |
|---|---|
| the server, the namespace, the queue | the flags, and nowhere else |
| an API key | `TEMPORAL_API_KEY`, which turns encryption on |
| encryption and certificates | `TEMPORAL_TLS`, and the `TEMPORAL_TLS_` variables Temporal's own tools read |
| how many questions run at once | the system property `symbolum.threads`; every processor when it is not set |

A server that is not this machine has to be reached encrypted, or with `--plaintext` when something else
protects the connection. The launcher takes the JVM's options with `-J`, as in `-J-Xmx4g`, and the
property as `-Dsymbolum.threads=4`. Each search runs on a thread with a stack of its own size, which no
option sets, and a claim too deep for it is refused as one that does not read.

Asked to stop, the worker takes no more work, waits up to twenty seconds for the claims and documents in
hand and exits, at once when there are none. A list of claims stops at the one it is at. A question
still running is lost with the process, and Temporal gives the activity to another worker if the caller
allows a second attempt, from its first claim.

## `SymbolumAskClaims`

The request holds the claims, in the notation of [notation.md](notation.md):

```json
{"claims": ["!x:real. x + 0 = x", "!x:real. x * x = x"]}
```

The result holds `answers`, one per claim and in the same order, and `build`. An answer has these
fields:

| field | what it holds |
|---|---|
| `claim` | the text as it was sent |
| `outcome` | `proved`, `conditional`, `holds`, `fails`, `unsettled`, `refused` or `unreadable` |
| `statement` | the claim as the prover read it, which is what to compare with the intention; `null` when it was not read |
| `conditions` | what the theorem assumes, when the outcome is `conditional` |
| `inferences` | the length of the proof |
| `restsOn` | the named facts the proof went through |
| `assumed` | the named axioms assumed about the subject |
| `foundational` | the named axioms asked of the formalism |
| `page` | what `bin/symbolum-ask` prints for the claim |

Only `proved` and `conditional` have a theorem behind them. `holds` and `fails` are decided and not
certified, and `unsettled` says nothing about the claim.

## `SymbolumCheckDocument`

The request is a document of [the proof language](language.md) as text, with the text of each document
it imports from beside it. A published document or a development beside the chain needs no text:

```json
{"name": "Mine", "text": "import Other\n...", "beside": {"Other": "..."}}
```

The result holds `ok`, `report`, which is the object `bin/symbolum-check --json` prints, `page`, which is
the report as text, `hidden`, the documents of `beside` that were not read because a published one has
their name, and `build`.

## `build`

`version` and `commit` of the kernel that answered, `obstacles`, every reason its classes cannot be
rebuilt from that commit, and `jvm`. An empty `obstacles` is what a certificate that is kept should
require.

## When the activity fails

A refusal is a result. An activity that fails says something about the request or the worker, and
never about the claim. The failure's type says which:

| type | what happened | retried |
|---|---|---|
| `SymbolumInvalidRequest` | a field is missing, of another type, or not one of those above | no |
| `SymbolumFault` | the prover overflowed the stack or met a defect | no |
| `SymbolumOutOfMemory` | the heap was exhausted | yes |
| `SymbolumWorkerStopping` | the worker was stopping and claims were left | yes |

The failure of a fault names the activity, and the worker's log has the stack trace under that name.

## The limits a caller sets

**No search can be cancelled.** When the time limit of the activity passes, or the workflow cancels it,
the caller stops waiting and the search goes on: it holds its thread and its slot until it ends, and its
answer is dropped. The claims after it in the same request are not asked. So:

- **Set a maximum number of attempts.** Temporal retries without limit unless told otherwise, and each
  retry of a claim that does not end takes another slot.
- **Set a heartbeat timeout**, ten seconds for instance. The worker sends heartbeats beside the search, so a
  worker that dies is noticed then and not at the end of the time limit. A heartbeat's detail is the
  number of claims answered.
- **Choose the time limit for the whole list**, since the claims of one request are answered one after
  another, and keep the list short enough for its answers to fit in one Temporal payload, 2 MB by
  default.
- **Split a long list between activities** to have it answered in parallel: that is what the slots are.
