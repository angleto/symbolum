# 0097. A document imports a development beside the chain by name

- **Status:** proposed
- **Date:** 2026-12-21

## Context

`Collatz`, `Fractran` and `EuclidAlgorithm` are developments written in Scala that sit beside the
chain. Their theorems are checked by the kernel, and until now only their own specs could reach
them: a proof document cites the library, which is the chain's, and other documents. `by exact
S2_FAMILY_BOUNDED` was refused, at release 7.0.14, with "the library has no lemma of that name".

The `collatz` repository holds its kernel results as proof documents checked at a pinned release, and
one of its statements rests on that theorem. It could name it in prose and not cite it.

## Decision

**`import Collatz` in a document names the development when no document answers the name.** The
development is built over the chain at the first import that reaches it. Its definitions are made
again in the importer's theory and its facts are cited, exactly as an imported document's are
(`docs/adr/0073`), and a price names them as `Collatz.NAME`. A constant made again from the same body
is the same constant (`docs/adr/0008`), so nothing is asserted on the way.

- **The seam is `Importable`, in `theories`**, and an implementation is found by its registration
  under `META-INF/services`, beside its code. One that does not load is named where an import
  resolves to nothing; one that does not build is a problem on the line importing it. Neither
  stops the others.
- **What is handed over is read off the theory the development built**, not off a list: every
  constant it defines beyond the chain. A development that adds a type, an undefined constant or an
  axiom is refused, because a document could not make it again.
- **The elaborator holds what was built** (`Developments`), since a `Workspace` lives for one file on
  the command line and for one edit in the language server. The first version kept it in the
  workspace, and would have built `Collatz` again at every edit.
- **A document wins over a development of its name**, so registering one changes no document that
  already checks.
- **A published document cannot import one.** Publication makes everything it checks part of the
  library, so the development would enter it without being published.

## Consequences

- `docs/published.md` lists what each development hands over, generated and pinned as the documents'
  listing is, and `CollatzSpec` pins that what is handed over are the development's own theorems and
  all of them.
- The cost falls on the documents that import, and on the specs that build the three developments.
- The names a development publishes are now read by documents elsewhere, at a pinned release: renaming
  one breaks them when they move to the release that renames it.
- `Ask`, `Find` and the library still do not reach these developments. `EuclidAlgorithm` says its
  place beside the chain is a debt, and this does not pay it.

## Alternatives rejected

- **Make them links of the chain.** It moves `Chain.widest`, the reading register and the guide's map,
  and every build of the chain, in every process, pays for constants nothing below needs.
- **Write the results again as published documents.** A second derivation of each theorem beside the
  first, and `Collatz.scala` is thousands of lines of them.
- **Cite by name and release, without checking.** That is the prose citation this replaces: a renamed
  or weakened theorem is noticed by nobody.
