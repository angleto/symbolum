# 0107. A document goes into an environment whole, by one function, or it is refused

- **Status:** proposed
- **Date:** 2026-12-25
- **Revises:** 0085, in point 5 of its decision: two imports are no longer composed as
  `Domain.composeSharing` composes two domains, and what an importer has to say of a shared name is
  said here. The rest of it stands.

## Context

**From 7.0.10 to 7.0.17 the checker reported `ok`, with exit status 0, on documents that prove `F`,
each document they import being coherent alone.** The kernel is not at fault: every theorem it made
was a theorem of the theory it was made in. The code that puts the declarations of several documents
into one theory dropped one of them and said nothing, and what was proved of the one that was
dropped was then read about whatever else had its name.

There were three ways to it, and they are three causes.

1. **One set for all names.** `Workspace.composed` compared a declaration with the names imported
   before it, types and constants together. A document declares `colour` as a constant. A second has
   `datatype colour = RED | BLUE`, a third `type colour` with an axiom that all its members are
   equal. The type of the third was taken for a repetition of the constant and dropped, its axiom
   was kept, and in the theory that axiom is about the datatype. Since 7.0.10, the first release in
   which a document can declare a type.
2. **A definition dropped for a fact of its name.** The next line dropped every definition whose name
   an earlier import held as a fact, or as a declaration that had failed. A document with a theorem
   called `colour` in front of the other two gave the same `F`. The line is in 7.0.6 already.
   There it could only drop a `datatype`, and two datatypes of one name also prove facts of one
   name, which was told: 7.0.6 and 7.0.9 print `RED = BLUE /\ ~(RED = BLUE)` as proved, naming no
   axiom but the foundation's, in a report that has three import problems and exits with 1. 7.0.7 and
   7.0.8 were read by nobody.
3. **One `sharing` for every import.** `import B sharing p` was read as leave to share `p` among all
   the documents imported. With `import C` beside it, whose `p` is something else and which says
   `~p`, the three were one constant, `F` followed, and nobody had said a word about C.

The first two were found by hand. The third was found by the test written for this record, which
generates its cases, **after the smallest repair of the first two had been written**: two kinds of
name told apart by a prefix, and one condition on the filter. That repair closes the first two and
leaves the third, six orders of the imports out of six.

A session of the notebook ran the same comparison. A theorem of the chain, of the published library
or of a document with no import could not be reached by any of this.

## Decision

**`Environment.join` is the one place where a document goes in, and it has two answers: an
environment with everything the document declares, or a refusal that names what stopped it.** The
checker folds it over the documents imported, and a session over those a cell brings. What a reader
holds, `Environment.Imported`, is made by the join and by nothing else, since its constructor is
private.

- **A name is held in its space**: type, constant or fact. A name in one says nothing in another.
- **Two declarations are one in two cases.** They are the same declaration of the same document,
  reached by two roads. Or both are a `type` or a `constant`, they are declared alike, and the
  importer says they are one.
- **The importer says it of each document.** Where two documents declare the name, one of the two
  lines says it, on either, as before: there is nothing else it could be shared with. Where three or
  more do, every one of their imports says it. One line was enough for any number.
- **What is counted is documents that declare the name, and not lines**, among all that the importer
  takes and not only those that are in when one is asked about. Otherwise, with a third still to come,
  the first two go in on a line that may be about the third. An import brings a
  declaration when it imports the document that has it, or one that reaches that document through
  its own imports. A declaration that two imports bring is one, and either of them can say it is
  shared. An import that brings two says it of both. What a document said of its own imports counts
  inside that document alone: whoever imports it has the same declarations before them, and says it
  again. A session answers each line as a document with the lines so far would: it cannot know of an
  import that is not written yet.
- **`sharing` that shares nothing is refused** in a document, since a misspelt name read as consent.
- **A document refused is left out whole**, with every document built on it. What such a document
  proved is about what it was read with.
- **`sharing type n` and `sharing constant n`** say which, where the documents declare `n` twice as
  both. It is new syntax, and small. Without it two correct documents, each with a type and a
  constant of one name, could be imported together only after renaming, which is not the importer's
  to do.

**Two checks stand behind it, and each looks at the kernel's objects and not at the names.**

- After a join, the theory is asked whether it has every declaration as it was made: a type
  declared is not one that is defined, and a definition has the body it had. It would have caught the
  first two causes where they happen, and not the third, whose declarations are all there.
- Before a theorem is reported proved, the axioms it rests on must be axioms of the theory it is
  reported in, and so must the definitions of the types it was proved with, which the proof record
  carries. It would have caught the first two causes where both of the two are datatypes, and a
  document whose axioms were left out. It cannot catch a declared type taken for another: a
  declaration leaves nothing in a proof to compare.

So the comparison in the join is what the soundness of an import rests on, and the checks are there
for a defect in it and not in place of it.

`Domain.composeSharing`, which composes two domains in Scala and which the import no longer calls,
had two losses of the same kind. A name said to be shared that only the second domain declares was
dropped, and two axioms under one name were composed into a domain that could name only one. Both are
repaired.

## Evidence

`JoinSpec` generates every way to declare one name, alone and in pairs, in one, two and three
documents, in every order, imported directly and through another document, with and without `sharing`,
by a document and by a session. What it expects is computed from a table written by hand and from
nothing in `Environment`. It runs always, in under three minutes on a CI runner, the chain included.
Measured on 2026-12-26 on three trees: the code as it was, the same with the two small repairs, and
this decision.

| cases | ran | to be refused | wrong as it was | wrong with the small repairs | wrong now |
|---|---:|---:|---:|---:|---:|
| two documents | 1089 | 908 | 178 | 0 | 0 |
| two documents, one line or both with `sharing` | 768 | 585 | 210 | 66 | 0 |
| two documents through a third | 260 | 166 | 78 | 30 | 0 |
| three documents | 1000 | 892 | 494 | 294 | 0 |
| one document by three roads | 33 | 0 | 0 | 0 | 0 |
| a name the importer declares itself | 220 | 150 | 0 | 0 | 0 |
| a name a datatype makes | 90 | 46 | 0 | 0 | 0 |
| a session, a cell before the import | 50 | 26 | 0 | 0 | 0 |
| a session, two documents | 127 | 62 | 19 | 3 | 0 |

Wrong is more than unsound: it counts a correct set of documents that was refused, a declaration
missed with no problem naming it, and a `sharing` that shares nothing. 339 of the 393 wrong with the
small repairs are of that last kind. What is unsound is counted apart, by documents each coherent
alone that say opposite things and are followed by a proof of `F`. It was reported `ok` in 38 cases of
520 as the code was, in 18 with the small repairs, in none now. In 34 of the 520 the proof is also
looked for in a report that has other problems: 30 had `F` as a proved theorem, on both the older
trees, and none does now.

**A table that has the program's rule cannot see that the rule is wrong, and once it did not**: the
rule was then all of the lines but one, which is among the alternatives below. So the same spec asks
a second question that knows no rule. It takes the documents that declare a name and the lines that
import them, and goes through every way the importer can have meant the lines: which of the
documents have the thing the importer calls by that name. A line that says `sharing` puts what it
brings among them, and says there is another. Two documents were taken for one if they are among
them in every one of those ways, and a proof of `F` out of two that were not is a failure in any
report, whatever else the report refuses. It is asked of two, three and four documents, a line each,
and of two and three by every two lines and every three, where a line can bring several of them
already joined and a document can come by several roads.

| in 1318 such cases | reported `ok` with such an `F` | such an `F` beside an import problem |
|---|---:|---:|
| as it was, and with the small repairs | 506 | 170 |
| this decision with all of the lines but one | 264 | 139 |
| this decision with only the documents that are in counted | 0 | 205 |
| this decision | 0 | 0 |

Every document text in the suites of the language, the session, the editor, the published library
and the worker was checked before and after, 109 with their reports. 104 reports are the same to the
letter, prices included, and 5 say the same refusal in other words.

## What is refused now and was accepted

Of the cases of the table, 228 were accepted and are refused. In 106 of them two different things had
one name, and the answer is to rename one. The other 122 are correct where the importer means what the
line says, and each has a line to write:

| what the documents are | what to write |
|---|---|
| three or more that declare one `type` or `constant` alike, and `sharing` on some of their imports | `sharing` on every import that brings one |
| two that declare it alike, and `sharing` on an import of something else | `sharing` on the import of one of the two |
| two that each declare a type and a constant of one name, and `sharing n` | `sharing type n, constant n` |
| `sharing n` on an import that shares it with nothing: no document it brings declares `n`, or no other does | the import without it |

The four are 18, 12, 6 and 86 cases. A session refuses the last as well, where the document it imports
does not declare the name.

## Consequences

Documents that import two others which declare one name are to be checked again with a release that
has this. A document reported `ok` by 7.0.10 to 7.0.17 that has no such pair among its imports,
direct or through another, is not touched.

207 of the cases were refused and are accepted now, and all are correct: 174 with a type and a
constant of one name, and 33 where a document with a theorem or an axiom called `n` comes before one
that declares `n` as a type or a constant.

Nothing here checks that a name said to be shared does mean one thing. That is the importer's claim,
and the axioms it is spent through are named in the price.

**It is worse in one case for the refutation of a claim, and that is not repaired here.** The name
of a document left out is told as missing, as before, and a claim that writes it is not called
false. Its axioms are not told. Where two imports clashed on a name the older code still asserted the
axioms of the second, so a claim was not asked under an axiom with no value; now the axiom is not
there and the claim is asked. Measured with two documents that both declare `p`, the second with an
axiom that every number is below 10: `(12:num) < 10`, which follows from it, was not asked and is now
called false. With a second document whose axioms can hold, two claims that were not asked are now
called false, and both are.

A cell of a session can still give a fact of its own the name of an imported one, and it is then the
one a proof finds. Both are theorems of one theory, so nothing false follows, and it is not a join.

## Alternatives rejected

**The two small repairs.** They are two lines and they leave the third cause. The rule they belong to
would still be in three places, a filter of names, a comparison and a union of the shared names,
which is how each of the three causes came in with nobody seeing it.

**All of the lines but one, for any number of documents.** It was the first form of this decision,
and it reads well, since for two documents it is the rule that was there. It leaves the third cause:
`import A sharing p` and `import B sharing p` may be about each other, and beside them `import C`
says nothing, is the one line allowed to, and makes C's `p` theirs. The test did not see it, because
the table it computes from had the same rule, and the case with a proof of `F` had one line and not
two. It was found by reading, and the question that knows no rule was written after it.

**A check at the end instead of a join.** Neither check catches every cause, as said above.

**An origin on types and on declared constants, in the kernel.** A type would carry the document that
declared it, and two types of one name would be two types for the kernel. It is the stronger answer:
all three causes would be refused there. It changes what a type is in the trusted base, for every
theory and every proof, against `docs/adr/0019`. A smaller form is a map in `Theory` from a type to
the predicate it is carved by; the proof record already has what such a map would hold, and it says
nothing of a type that is only declared. Both are open to whoever reads this record and judges
otherwise.
