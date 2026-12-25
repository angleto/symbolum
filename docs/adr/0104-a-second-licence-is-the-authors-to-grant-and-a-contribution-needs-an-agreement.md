# 0104. A second licence beside the AGPL is the author's to grant, and an outside contribution needs an agreement first

- **Status:** accepted, extends [0068](0068-the-licence-is-agplv3.md)
- **Date:** 2026-12-25

## Context

`docs/adr/0068` chose the AGPL and left one point open, in these words: a commercial licence offered
beside it "is open to the author while the author is the only copyright holder. It is not decided
here; an outside contribution accepted without an agreement granting relicensing rights would close
it."

Two things made it a decision. The author wants to use this code in closed products of their own,
and a closed service built on it is the case 0068 chose the AGPL to catch. And `CONTRIBUTING.md`
invited pull requests and asked for no agreement, so the first one merged would have settled the
point without anybody deciding it.

What was measured on 2026-12-25, at `f30553a3`:

- **Who committed.** `git log f30553a3 --format='%an <%ae>' | sort | uniq -c` names the author on all
  1124 commits. One of them, `073f00cc`, carries the `noreply` address GitHub gives the same account:
  it is a merge made from GitHub's web page.
- **What that does not show.** The history begins on 2026-09-14 with a single commit holding the whole
  tree (`docs/adr/0015`), so it does not say who wrote what was already there. And a commit names who
  committed, not where a text came from.
- **Whose notices are in the tree.** Outside `third-party/` and `LICENSE`, no tracked file carries a
  copyright line of anybody else's; the same search, `git grep -n -i -E 'copyright|all rights
  reserved'`, finds the ones under `third-party/`.

## Decision

Decided by Angelo on 2026-12-24. This record writes the decision down; it is not a legal opinion on it.

**The public licence does not change.** It is `AGPL-3.0-or-later`, for everybody, and `LICENSE` stays
the canonical text.

**A commercial licence is available beside it**, for whoever cannot or does not want to accept the
AGPL's obligations. It is offered at the copyright holder's discretion, and `NOTICE` gives the address
to write to.

**The author licenses this code for use in the author's own closed products, separately and outside the
AGPL.**

**Only the copyright holder can grant either one.** 0068 takes the author, Angelo Leto, to be the only
one, and so does this record, within the limits the context states. Nobody receives such a licence by
reading this record or `NOTICE`.

**No outside contribution is merged before its author has accepted `CLA.md`**, and `CONTRIBUTING.md`
says so. The agreement leaves the contributor's copyright with the contributor and gives the
maintainer the right to license the contribution under other terms too.

What a second licence covers is what the author holds the copyright in. It does not cover the files
under `third-party/`, which stay under the Apache License 2.0, nor the libraries this code depends
on, each of which stays under its own licence. And it takes nothing back: as 0068 says of the GPL, a
grant already made cannot be withdrawn.

What would end it is code here that the author has no right to license: an outside contribution
merged without the agreement, or a part of the tree that turns out to be somebody else's.

## Consequences

**The author can do what a recipient under the AGPL cannot, and that is the strongest objection to
this.** 0068 wanted whoever runs a modified copy as a service to owe its source, and the author's own
closed products will not. The objection is conceded rather than answered: the obligation still holds
for everybody who receives the code under the AGPL, and dual licensing is this asymmetry.

**Contributing costs more.** A contributor signs off each commit and accepts an agreement that lets
their work be sold under terms they will not see. Some may decline, and `CLA.md` names the author's
closed products so that nobody finds out afterwards.

**Neither second licence has a text yet.** This record says that one can be had and from whom, not on
what terms.

**Nothing mechanical checks the agreement.** A person has to look for the acceptance before merging a
first pull request. The missing check is one that refuses a pull request whose author has not
accepted, and the mistake it would prevent is the one that ends the second licence.

**The dependencies added since 0068 was checked are permissive, or are taken under a permissive
alternative.** Read on 2026-12-25 from the POM, or the parent POM, of each artifact sbt resolves for
the modules and Coursier for the test libraries:

| What arrived after 2026-11-06 | Licence |
|---|---|
| The language server: lsp4j | EPL 2.0 **or** EDL 1.0, taken under the EDL (`docs/adr/0076`). Its POM names the EPL alone; the `LICENSE` at its tag `v1.0.0` gives both |
| What lsp4j brings: gson, error_prone_annotations | Apache 2.0 |
| The Temporal worker: the Temporal SDK, gRPC, Guava, Jackson, Micrometer and the annotation libraries they bring | Apache 2.0, and MIT for animal-sniffer-annotations |
| Protobuf | BSD 3-Clause |
| tally, the Nexus SDK, slf4j | MIT |
| HdrHistogram, LatencyUtils | CC0, with BSD 2-Clause as HdrHistogram's alternative |
| Tests only: Temporal's test server and what it brings | Apache 2.0, and BSD 3-Clause for asm |
| Build only: sbt-pgp itself | BSD 3-Clause |
| Fetched by whoever runs the alignment with Lean: Mathlib and its packages | Apache 2.0, and MIT for lean4-cli |

**`NOTICE` carries HOL Light's copyright notice, and whether it is owed stays unsettled.** Three places
say in their own comments that they are transcribed from it: the type definition rule in
`Kernel.defineType` (`docs/adr/0006`), the two axioms in `Classical.Axioms`, and the construction of
pairs in `Product`. Others, `Rules` and `Datatype` among them, say that they follow its arrangement.
All of it is Scala, or statements in this system's syntax, and none of HOL Light's OCaml text is here.
Its licence, read on 2026-12-25 at `2363e228` of its repository, asks a redistribution of its source
"with or without modification" to keep its copyright notice. Whether a transcription into another
language is such a redistribution is a question this record does not answer. Carrying the notice costs
nothing and answers for the case in which it is, under every licence this code is given under.

## Alternatives rejected

**Leaving the point open, as 0068 did.** It would have been closed by accident, by the first outside
contribution merged under a `CONTRIBUTING.md` that asked for nothing.

**Publishing the author's own products under the AGPL too.** It removes the need for the separate
licence to them. Not chosen for now: it is put off rather than ruled out.

**The sign-off of the Developer Certificate of Origin alone.** It certifies that a contributor may
submit the work under the project's licence, and gives no right to license it under another one. So
every commercial licence would need the agreement of every contributor.

**Saying it in `LICENSE`.** 0068 keeps that file as the canonical text because GitHub's detection
recognises it. On 2026-12-25 GitHub's API reports `AGPL-3.0` for this repository, and `NOASSERTION`
for another of the author's whose `LICENSE` opens with a header of its own. So the second licence is
in `NOTICE` and in the README.
