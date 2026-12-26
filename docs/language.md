# The proof language

**EXCERPT — for anyone scanning the index:**
How to write a proof without Scala: a document of definitions and theorems with structured proofs,
checked by the kernel through `published/runMain garden.xeno.symbolum.published.Check FILE`. Every
step, every method, what a report says, how one document imports another, how a document is
published into the repository's library, and what the language does not do yet. The decision is
`docs/adr/0070`; every example in this file is checked by `LanguageSpec`.

*If you modify this file and this excerpt no longer accurately describes its content, you must
update it.*

## What it is

A document is a sequence of `define` and `theorem` declarations, after the `import` lines naming
the documents it builds on. A theorem is a claim in the term
language, the one `docs/lemmas.md` is written in, and a proof made of steps, one per line. The
checker turns each step into calls to the kernel's rules and to the decision procedures. The
theorem at the end is the kernel's, so the checker can refuse a proof but it cannot accept a false
one.

```sym
-- The left identity of addition on the naturals, by induction.
theorem ADD_ZERO_LEFT : !n:num. 0 + n = n
proof
  fix n
  induction n
  case zero:
    by rewrite NUM_ADD_ZERO
  case succ m ih:
    calc 0 + SUC m = SUC (0 + m) by rewrite NUM_ADD_SUC
         _ = SUC m by rewrite ih
  end
qed
```

## Checking a document

```
tools/sbt "published/runMain garden.xeno.symbolum.published.Check path/to/file.sym"
tools/sbt "published/runMain garden.xeno.symbolum.published.Check --json path/to/file.sym"
```

An import naming a published document ([published.md](published.md)) reads that one, wherever the file is.
Any other import is read from the file's own directory: `import Geometry` is `Geometry.sym` beside
it. A file beside it with a published name is not read, and the checker says so on the error
stream. A name neither answers may be a development beside the chain, as in `import Collatz`:
[published.md](published.md) lists them. An imported document is checked too, and is not printed; a problem in it is reported on the import
line, and that line names the file to check next.

For every declaration the report gives its line and its status, which is one of `proved`,
`defined`, `incomplete` or `refused`. A declaration that did not check lists its problems. Each
problem has the line it is on, the refusal, a `try:` line with the next thing to do, and the goal
as it stood at that step:

```
line 22: theorem BROKEN: incomplete
  line 25: x is not equal to 1 + x
    try: nothing mechanical follows: x and 1 + x both reached a normal form and the forms differ
    false: settled: a point where the claim fails: x=-0.5147186257614291
    x : real
    |- x = x + 1
```

### Whether a goal that did not close is false

When a method refuses, the checker asks `Refutation` about the goal, with the facts of the proof and
the axioms of the document and its imports as premises. The answer goes on the `false:` or
`refutation:` line, and in the JSON report it is a `kind`, one value per answer `Refutation` gives.
They are kept apart, because only the first two say the goal is false:

| kind | what it means |
|---|---|
| `found` | a sampled point where the facts and the axioms hold and the goal fails: the goal is false |
| `solved` | an exact point where the facts and the axioms hold, found by solving the linear facts with the goal denied: the goal is false |
| `contradictory` | the facts and the axioms cannot all hold, so every goal follows from them |
| `no-counterexample` | the linear question was decided, and nothing refutes the goal |
| `survived` | no sampled point where the facts held refuted it, which is evidence and not a decision |
| `never-asked` | the goal was put to no point: it mentions a constant the model does not interpret or a quantifier over the reals, an axiom it was to follow from has no value, or it names a declaration that was refused |
| `premises-never-held` | the facts were false at every point that answered, so the goal was tested at none; whether the facts can hold together is the question sampling did not settle |
| `undecided` | sampling cannot settle a question of this shape |

A goal that `survived` may be true and out of reach of the method named, or false somewhere the
sampling did not look. The report says which of these it is and claims nothing more.

### What a claim is called false relative to

`false:` means there is a point where everything the claim was to follow from holds and the claim
does not. What it was to follow from is the facts of the proof at that step, the axioms written above
it in the document and the axioms of every document it imports; in a notebook, what the session
assumed and the axioms of every document it imported.

The axioms count because a contradictory set of them proves every claim, `F` included. A point where
the axioms do not hold says nothing about a claim made under them, so all of them are asked, and not
only the ones that seem to bear on the claim. An axiom that was refused is not one of them: nothing
follows from it until it is repaired, and `false:` is said under the ones that were accepted.

**A theorem named in the step is not a premise.** It holds wherever the axioms do, so it rules out no
point they allow. `!x:real. x + 1 = x by auto from ADD_SYM` is called false although the step names
a true lemma.

**An axiom the model gives no value leaves the question unasked.** The line is then `refutation:`,
never `false:`, and it names the axiom and the constants in it with no value:

```
constant budget : real
axiom B1 : budget = 100
theorem BESIDE_BUDGET : !x:real. x = x + 1 by auto
```

```
refutation: the model says nothing about axiom B1 (no value for budget), and a point where an axiom may fail refutes nothing that was to follow from it: interpret it, or more points will not help
```

The model gives no value to any constant a document declares, not even a `real` an axiom fixes, as
`budget = 100` does. So **in a document with an axiom that names a declared constant, no claim below
the axiom is called false**, a false claim of plain arithmetic included, and in a document that
imports such an axiom no claim is. A claim above the axiom was not to follow from it, and is still
called false where it fails. To ask whether a claim below it is false, put the claim in a document
without the axioms. Neither is a decision taken away: `no-counterexample` and `contradictory` stand
beside any axiom, since one more premise can neither make a counterexample nor make premises hold
that cannot.

An axiom about numbers alone can have no value as well. The two sides of
`abs ((9007199254740992:real) + 1) = 9007199254740992` round to one `Double`, and only a linear
relation is read exactly, so the model does not say that it is false. The line names the axiom and
no constant.

**Under an axiom that is false, a claim is `contradictory`.** Everything follows from
`(2:real) + 2 = 5`, so no point is looked for, and the line names the axiom. An axiom that is true,
`(2:real) + 2 = 4`, has a value as well and takes nothing away.

**A proof in a `model` block is the exception: no axiom, the document's or an import's, is a premise
of it**, since it may rest on none of them ("A domain theory" below). Where the interpretation makes
an axiom false, as `constant budget := (3:real)` makes `B1`, the proof that fails there is called false.

**A claim naming a declaration that was refused is not asked about either.** The name is then read as
a variable, and what a point would refute is a claim nobody wrote. The line names what is missing
and the line that was refused, or in a notebook the cell. Two cases are not that one. A definition
refused because its name is the library's still reads, so the claim is about the library's constant,
and it is called false, or proved, of that one. And the name of a theorem or of an axiom is one no
claim can write: below a theorem `x` that failed, a claim about `x` is about a variable, as it would
be had the theorem been proved, and it is asked about.

### The price of a proved theorem

A proved theorem is printed with what it asks a reader to believe and what it was built from:

```
line 38: theorem ZERO_LEFT: proved
  |- !n:num. 0 + n = n
  axioms: INFINITY, SELECT
  library facts: NUM_ADD_SUC, NUM_ADD_ZERO, NUM_INDUCTION, NUM_ZERO_ADD
  inferences: 406
```

- `axioms` is every axiom of the foundation the derivation reaches, all the way down, by name.
- `domain axioms` names the axioms the document declared, or imported, that the derivation reaches.
  It appears only when there is one (see "A domain theory" below).
- `holds for any` names the constants the document, or an import, defines that the statement names
  and the proof never opens the definition of. The theorem is then true whatever they denote: of a
  `twice` that triples as much as of one that doubles. It appears only when there is one, and it is
  `"holdsForAny"` in `--json`. The checker does not judge it. In a specification, where a theorem
  stands for the system, it means the theorem says nothing about that part of the model; in a
  library, that the lemma is more general than it is written. A constant missing from it is one the
  proof opened, not necessarily one the theorem needs. `docs/adr/0093` has the argument.
- `library facts` is the lemmas of the library the proof cites. The walk stops at each named fact,
  so the construction of `num` under `NUM_ADD_ZERO` is not listed again.
- `from this document` names the document's own theorems the proof cites, when there are any.
- `imported` names the theorems of imported documents the proof cites, as `DOCUMENT.NAME`.
- `inferences` is the size of the derivation in kernel inferences.
- `note` appears when a bound, not the claim, decided part of the price. This is the case
  `Prove` reports as cut short.

`--json` prints the same report as one JSON object per file, for a program driving the checker.
Each theorem there also carries `goals`, the goal each line of its proof was given, which is what an
editor shows (see "In an editor" below).
The exit status is 0 when everything is proved or defined, nothing failed to read and every
import resolved to a document that checks, and 1 otherwise.

**One failure does not stop the checking.** A syntax error ends the declaration it is in, and the
next declaration is read. A step that fails is reported, and the rest of the proof is still
checked. A failed `have` stays in the context as an assumption, so the steps after it are checked
against the fact they were written to use. A declaration with any problem is not a fact of the
document. A later proof that cites it is told that its proof failed, not that the name does not
exist.

## Lines, blocks and comments

- One step is one line. Indentation is free and is there for the reader.
- A proof is `proof` on its own line, then the steps, then `qed`. A claim settled by one method
  can be written on one line instead: `theorem NAME : CLAIM by METHOD`.
- A step that splits the goal is followed by its branches. Each branch is `case LABEL names:`
  followed by its steps, and the group ends with `end`.
- `--` starts a comment that runs to the end of the line, when it opens the line or follows a
  space.

Blocks are closed by keywords and never by indentation. An indentation slip that reparses as a
different proof is a mistake the reader cannot see, and `docs/adr/0070` records why that decided
it.

## Declarations

| declaration | what it does |
|---|---|
| `import NAME` | The definitions and theorems of the document `NAME` can be used here. Imports come before every other declaration. `import NAME sharing A, B` takes the domain names listed as one with another import's; see "One name in two documents". |
| `define NAME := TERM` | A conservative definition. It costs a name and no belief, and `NAME` is then a fact: the defining equation. |
| `datatype NAME = C1 \| C2 T1 T2` | An inductive type and its constructors, with its induction principle, case analysis, recursion theorem and the freeness of its constructors, all proved. |
| `define NAME : TYPE`, equations, `end` | A function defined by structural recursion over a datatype, one equation per constructor. `NAME` is then a fact: the equations. |
| `theorem NAME : CLAIM` | A claim and its proof. Once proved, `NAME` is a fact for every later declaration. |
| `theorem NAME [simp] : CLAIM` | The same, and from here on the theorem is in the simp set. |
| `type NAME` | A type of the document's domain that nothing defines. It costs no belief. |
| `constant NAME : TYPE` | A constant of the domain that nothing defines: every procedure reads it as an atom. It costs no belief. |
| `axiom NAME : CLAIM` | A claim asserted and not proved. It is what the document asks to be believed, and `NAME` is then a fact. |
| `model`, interpretations and proofs, `end` | A model of the domain: see "A domain theory". |

A name is a fact once declared, so a declaration may not take the name of a lemma of the library,
of an axiom of the foundation, or of a theorem of an imported document: a later proof citing the
name would reach the declaration and not the lemma its reader knows, and a price naming the axiom
would name the declaration as well. The checker refuses it and says which one it would hide. An
axiom of the foundation (`SELECT`, `ETA`, `INFINITY`) is not something a proof cites: a proof
reaches it through the lemmas proved from it, and the price names it under `axioms`.

```sym
define twice := \x:real. x + x

theorem TWICE : !x:real. twice x = 2 * x
proof
  fix x
  rewrite twice
  by ring
qed
```

### A domain theory

The last three declarations write the theory of a domain that is not mathematics: the types and
constants it talks about, and the rules it states about them. `docs/adr/0085` is the decision.

```sym Gate
type change
constant Ships : change -> bool
constant IsRevert : change -> bool
axiom ARevertShips : !r:change. IsRevert r ==> Ships r

theorem SHIPS_IF_REVERT : !r:change. IsRevert r ==> Ships r by auto from ARevertShips
```

An axiom is the only declaration that adds to what has to be believed, so the report keeps it
apart. The price of a theorem names the domain axioms it rests on on a line of their own, `domain
axioms`, and `axioms` keeps naming the foundation's alone. After the declarations, the report lists
the axioms no proved theorem spends: whoever believes the document believes them too.

`settle` decides a claim about the domain as `Domain.Built.settle` does: the axioms specialised at
the subjects the claim names, and the propositional skeleton decided, intuitionistically first, so
a claim settled that way spends no foundational axiom. `settle from F, G` hands the facts named over
as bridges into the foundation's vocabulary (`docs/adr/0024`). A claim that needs an axiom at a
subject it does not name, or an induction, is refused with the assignment its skeleton fails at,
and is a derivation to write by hand.

```sym HeldBack
import Gate
theorem HELD_BACK : !r:change. ~(Ships r) ==> ~(IsRevert r) by settle
```

**Whether the axioms can hold together is shown by a model, and by nothing else.** A `model`
block interprets every type and constant of the domain and proves every axiom read through the
interpretation:

```sym GateModel
import Gate
model
  type change := bool
  constant Ships := \r:bool. F
  constant IsRevert := \r:bool. F
  axiom ARevertShips by auto
end
```

The interpretation may not mention the domain, and no proof inside the model may rest on an axiom
of the domain: a contradictory set of axioms proves everything, its own model included. When the
last model that checked covers every axiom, the report says `coherent: a model is exhibited on line
N`, and `--json` carries it as `coherent`. A document without one is given no judgement of
coherence at all: not finding a contradiction is not a finding.

An importing document declares the imported domain again, axioms included, and its prices name the
imported axioms it spends. Two imported documents that declare one name are refused, unless the
importer says that the two are one, with `import Right sharing agent, Cost`; "One name in two
documents" below has the whole rule. A published document cannot declare a domain: it is a library
every reader inherits, and its axioms would be a belief nobody chose.

## Datatypes and recursion

A datatype is declared by its constructors, each followed by the types of its arguments. A
compound type is put in parentheses, and the type itself is written by its name, with its
parameters when it has them. The constructors can go on the lines after the first, each starting
with `|`.

```
datatype tree = LEAF
  | NODE tree num tree

datatype opt('a) = NONE | SOME 'a
```

Nothing is asserted. The type is carved out of a universe of labelled trees the chain already has,
so a datatype costs choice, eta and infinity, which every type of the chain already costs, and
`docs/adr/0042` is how. Declaring `tree` makes these facts, named after it and its constructors:

| fact | what it says |
|---|---|
| `TREE_INDUCT` | the induction principle, one case per constructor |
| `TREE_CASES` | every value is one constructor applied to something |
| `TREE_RECURSION` | a function exists with any given value at each constructor |
| `NODE_INJECTIVE` | `NODE l x r = NODE l' x' r' ==> l = l' /\ x = x' /\ r = r'` |
| `LEAF_NOT_NODE` | `~(LEAF = NODE l x r)` |

A type recurses at its own parameters only: `datatype t('a) = A | B t(num)` is refused, as is a
recursion under another type (`num -> t`) or between two types. Those are what nested and mutual
datatypes are, and nothing here builds them.

A function over a datatype is defined by one equation per constructor, between the line that
names it with its type and `end`:

```sym
datatype tree = LEAF
  | NODE tree num tree

define SIZE : tree -> num
  SIZE LEAF = 0
  SIZE (NODE l x r) = SIZE l + 1 + SIZE r
end

define MIRROR : tree -> tree
  MIRROR LEAF = LEAF
  MIRROR (NODE l x r) = NODE (MIRROR r) x (MIRROR l)
end

theorem MIRROR_MIRROR : !t. MIRROR (MIRROR t) = t
proof
  fix t
  induction t
  case LEAF:
    simp
  case NODE l x r ihl ihr:
    simp [ihl, ihr]
  end
qed
```

The recursion is structural, and what that allows is exactly this. One argument is matched against
a constructor applied to variables, the same argument in every equation. The arguments before it
are parameters, the same in every equation, and a recursive call passes them unchanged. The
arguments after it are variables, and a recursive call may pass anything there. A recursive call
is on an argument the constructor takes of the type itself. So `APPEND (CONS x xs) ys = CONS x
(APPEND xs ys)` is a definition, and so is `MAPN f (CONS x xs) = CONS (f x) (MAPN f xs)` with `f`
a parameter. A call on anything else, a nested pattern, or a constructor with no equation is
refused on the line that shows it.

The equations are proved from the recursion theorem, and they are compared with the equations as
written: the definition is what was written or it is refused.

## Steps

| step | the goal it wants | what follows |
|---|---|---|
| `fix x y` | `!x y. P` | `P`, about fixed `x` and `y` |
| `assume h k` | `A ==> B ==> C` | `C`, with `h : A` and `k : B` |
| `assume h` | `~A` | `F`, with `h : A` |
| `have h : P by M` | any | the same goal, with `h : P` |
| `have h : P` and a `proof ... qed` block | any | the same, with `P` proved by the block |
| `show P by M` | `P` | closed |
| `by M` | any | closed |
| `obtain x y h from F` | any, with `F : ?x y. P x y` | the same goal, with fixed `x` and `y` and `h : P x y` |
| `cases h : P` | any | branches `pos` with `h : P` and `neg` with `h : ~P` |
| `cases h from F` | any, with `F : A \/ B` | branches `left` with `h : A` and `right` with `h : B`; `F` may be applied, `cases h from L x` |
| `induction x` | any, with `x` fixed | one branch per case of the principle |
| `induction x using L` | the same | the cases of `L`, numbered from 1 |
| `split` | `A /\ B` | branches `left` and `right` |
| `left`, `right` | `A \/ B` | `A`, or `B` |
| `witness t` | `?x. P x` | `P t` |
| `rewrite F, <- G` | any | the goal rewritten with the equations named, `G` from right to left |
| `rewrite F at h` | any | the same goal, with the fact `h` rewritten in place |
| `simp`, `simp [F, G]` | any | the goal rewritten with the simp set, and the facts named |
| `apply L` | an instance of what `L` concludes | what `L` assumes: one goal, or branches numbered from 1 |
| `calc a = b by M`, then `_ = c by M` lines | `a = c`, or an order | closed |

The names in a branch header are introduced in order: a universal is fixed under the name, and an
implication is assumed under it. `case succ m ih:` fixes `m` and assumes the induction hypothesis
as `ih`. A header with more names than its case binds is refused.

**Induction** is over a variable the proof has fixed. Over `num` the principle is `NUM_INDUCTION`
and its cases are `zero` and `succ` (or `1` and `2`). Over a datatype it is the datatype's own,
and its cases are named by the constructors, in the order declared: `case NODE l x r ihl ihr:`
fixes the arguments and assumes one hypothesis per argument of the type itself. Any other
principle is named with `using`, and its cases are numbered. A fact of the proof that mentions the variable is refused, because the
induction would leave it behind; state it as a hypothesis of the claim before `fix`, so the
induction carries it.

```sym
theorem STRONG : !n:num. 0 <= n
proof
  fix n
  induction n using NUM_STRONG_INDUCTION
  case 1 k hk:
    by arith
  end
qed
```

**`calc`** chains relations. Equations compose by transitivity. A chain with an order in it is
composed by the procedure for its type, `LINARITH` over the reals and `arith` over the naturals,
and the stricter relation wins.

```sym
theorem CHAIN : !x:real. !y:real. 0 <= x /\ x <= y ==> x <= y + y
proof
  fix x y
  assume h
  calc x <= y by linarith from h
       _ <= y + y by linarith from h
qed
```

Existentials go in with `witness` and come out with `obtain`:

```sym
theorem OBTAIN : (?n:num. n + 1 = 1) ==> (?m:num. m = 0)
proof
  assume e
  obtain k hk from e
  witness k
  by arith from hk
qed
```

A classical case split, and `left` and `right`:

```sym
theorem EXCLUDED : !p:bool. p \/ ~p
proof
  fix p
  cases h : p
  case pos:
    left
    by exact h
  case neg:
    right
    by exact h
  end
qed
```

## Methods

| method | what settles the goal |
|---|---|
| `auto` | the tactic surface, `Prove`: the library lookup, `RING`, `LINARITH`, `Field`'s price, the propositional procedures, linear arithmetic over the naturals and the chaining search; then, on a goal all of those refused, its propositional skeleton and the equations among its premises used everywhere; and last, on a goal about naturals, the case split on a denied equation, `a < b` or `b < a` |
| `auto from F, G` | the same, with the facts named as hypotheses |
| `ring` | `RING`, for equations of commutative rings |
| `linarith`, `linarith from F, G` | `LINARITH` over the reals, with the facts named |
| `arith`, `arith from F, G` | linear arithmetic over the naturals: a comparison or an equation, the denial of one, or a conjunction or a disjunction of them, with the facts named |
| `lra`, `lra from F, G` | the connectives over propositional atoms and linear comparisons of the reals, with the facts named: `Lra`, below |
| `rewrite F, G` | the equations named, until the goal is `T` or `t = t`. A rewrite whose walk ran out of steps, or grew the term past the ceiling, is refused naming which, and is never read as a normal form |
| `rewrite F then M` | the equations, then `M` on what is left |
| `simp`, `simp [F, G]` | the simp set, with the facts named added to it, until the goal is `T` or `t = t` |
| `settle`, `settle from F, G` | a claim about the document's domain, from its axioms at the claim's subjects, with the facts named as bridges: "A domain theory", above |
| `simp then M` | the simp set, then `M` on what is left |
| `exact F` | the fact, or an instance of it |
| `apply L` | `L`, when it owes nothing more at this goal |
| `first M \| N` | the first of them that settles the goal, and every refusal if none does |

`rewrite F` takes each equation `F` states, and a conjunction of equations is several. A definition
by recursion is the conjunction of its equations, so `rewrite SIZE` rewrites with all of them.

**`simp`** rewrites with a set nobody names at the step. It holds:

- the clauses of the connectives: `(x = x) = T`, `(T /\ p) = p`, `(F ==> p) = T` and the like;
- `COND T a b = a` and `COND F a b = b`, so a guard `simp [h]` has decided takes its branch;
- the equations defining `+` and `*` over `num`, and the freeness of `0` and `SUC`;
- `(n <= n) = T` and `(n < n) = F` over `num`;
- for each datatype declared here or in an imported document, the injectivity and the
  distinctness of its constructors, and for each function defined by recursion, its equations;
- each theorem marked `[simp]`, here or in an imported document, from its declaration on.

`simp [F, G]` adds the facts named, which may be the proof's own, as an induction hypothesis is
above. A fact is taken apart into rules: an equation is itself, a conjunction is each conjunct, a
negation `~P` is `P = F`, a constructor's injectivity is the equation between its two sides, and
any other proposition `P` is `P = T`. An implication of another shape is a conditional equation,
which the rewriter does not apply, so it is refused: by `[simp]` on the declaration, and by
`simp [F]` at the step. When the set does not close the goal, `simp` says what it left, and `simp
then M` hands that to `M`:

```sym
datatype nlist = NIL | CONS num nlist

define APPEND : nlist -> nlist -> nlist
  APPEND NIL ys = ys
  APPEND (CONS x xs) ys = CONS x (APPEND xs ys)
end

define LENGTH : nlist -> num
  LENGTH NIL = 0
  LENGTH (CONS x xs) = LENGTH xs + 1
end

theorem LENGTH_APPEND [simp] : !l m. LENGTH (APPEND l m) = LENGTH l + LENGTH m
proof
  fix l m
  induction l
  case NIL:
    by simp then arith
  case CONS x xs ih:
    by simp [ih] then arith
  end
qed

theorem LENGTH_TWICE : !l. LENGTH (APPEND l l) = LENGTH l + LENGTH l by simp
```

**`lra`** is for an argument: premises and a conclusion joined by `/\`, `\/`, `==>`, `~` and
`<=>`, over propositional atoms and comparisons `<`, `<=` and `=` of linear terms over the reals.
`auto` sends such a goal to one procedure by the shape of its conclusion, and neither one takes it
alone: the propositional procedure reads `1000000 < chunks` as an atom with no meaning, and
`LINARITH` cannot see through `==>` or `~`. `lra` asks the propositional procedure for an
assignment of the atoms that makes the goal false, has `LINARITH` refute the comparisons of that
assignment, `~(a < b)` read as `b <= a`, `~(a <= b)` as `b < a` and `~(a = b)` split into `a < b`
and `b < a`, and puts the refutation in front of the goal as a lemma; then it asks again. The proof
ends when the propositional procedure proves the goal with the lemmas in front, and every lemma and
the last step are kernel theorems.

```sym
theorem SLOW : chunks:real = 2200000 ==> gpu_gb:real <= 4 ==> ((1000000 < chunks /\ gpu_gb <= 4) ==> ~fast) ==> ~fast by lra

theorem INCONSISTENT : !chunks:real. chunks = 2200000 ==> chunks < 1000000 ==> F by lra

theorem APART : !x:real. ~(x = 2) ==> 2 <= x ==> 2 < x by lra
```

A goal it does not prove is refused with an assignment of its atoms that makes it false and that no
lemma rules out. When every atom is a variable, `T` or `F`, an equation between propositions or a
comparison between linear terms over variables, the goal is false at that assignment and the refusal
says so. Where an atom is an application such as `f x`, the assignment reads it as an unknown of its
own, so `f x < 1 ==> 2 < f y ==> x = y ==> F` is refused although it is true, and the refusal says
the assignment is about that reading and not about the goal. The quantities of an argument are best
written as free variables with their type at the first mention, as in `SLOW`, rather than under `!`:
a bound variable has no name in a term, so a refusal would print `fast` as the printer names a
binder. The loop learns at most `Lra.Rounds`
lemmas for one goal and a refusal at that bound names it. `docs/adr/0083` is the decision.

A name in `from`, `rewrite`, `simp`, `exact`, `apply`, `obtain` or `cases ... from` is looked up in
the proof first, then among the document's own theorems and definitions, then in the library
(`docs/lemmas.md`).
`find` in the notebook searches the library by name and by shape.

**A fact can be applied where it is named**: `L a (t) h` is `L` with its arguments taken left to
right. Where `L` is a universal at that point the argument is the term it is specialised at, a
name or a numeral as it stands and anything else in parentheses; where `L` is an implication, or
a universal and the word names a fact of the proof rather than a fixed variable, the argument is
a fact discharging the first premise, and the quantifiers in front are instantiated by matching
the premise against it. `docs/adr/0084` is the decision.

```sym
theorem LE_SUC : !n:num. n <= n + 1 by arith

theorem LT_LE : !a:num. !b:num. a < b ==> a <= b by arith

theorem APPLIED : !x:num. !y:num. x < y ==> x <= y + 1
proof
  fix x y
  assume h
  have hx : x <= y by exact LT_LE h
  by arith from hx, LE_SUC y
qed
```

An equation is used from right to left after `<-`, and a fact of the proof is rewritten in place
with `at`:

```sym
theorem TURNED : !f:num -> num. !g:num -> bool. !x:num. !y:num. f x = y ==> g (f x) ==> g y
proof
  fix f g x y
  assume h k
  rewrite h at k
  by exact k
qed
```

What a method returns is checked and never trusted: its conclusion must be the goal as written, and
it may rest only on hypotheses the proof holds.

## Importing another document

`docs/adr/0073` is the decision this section and the next describe. A document sees exactly what
it imports, directly or through another import: their definitions,
made again in the theory it is read in, and their theorems, which it cites by name. A document it
does not import is invisible to it, even one checked earlier, so what a document rests on is what
its imports say.

```sym Doubling
define DOUBLE := \n:num. n + n

theorem DOUBLE_ZERO : DOUBLE 0 = 0
proof
  rewrite DOUBLE
  by arith
qed

theorem DOUBLE_SUC : !n:num. DOUBLE (SUC n) = SUC (SUC (DOUBLE n))
proof
  fix n
  rewrite DOUBLE
  by arith
qed
```

```sym Parity
import Doubling

theorem EVEN_OR_ODD : !n:num. ?k:num. n = DOUBLE k \/ n = SUC (DOUBLE k)
proof
  fix n
  induction n
  case zero:
    witness 0
    left
    by rewrite DOUBLE_ZERO
  case succ m ih:
    obtain k hk from ih
    cases h from hk
    case left:
      witness k
      right
      by rewrite h
    case right:
      witness SUC k
      left
      calc SUC m = SUC (SUC (DOUBLE k)) by rewrite h
           _ = DOUBLE (SUC k) by rewrite DOUBLE_SUC
    end
  end
qed
```

The price of `EVEN_OR_ODD` lists `imported: Doubling.DOUBLE, Doubling.DOUBLE_SUC, Doubling.DOUBLE_ZERO`.

An import that cannot be used is a problem of the importing document, on the import line: a name
with no document, a document importing itself, two documents importing each other, or two imported
documents declaring one name. An imported document that does not check is reported the same way,
and what it did prove is still imported, so the importer's proofs are checked against the facts
they were written to use. A proof citing one of its failed declarations is told the proof failed,
with the document and the line.

### One name in two documents

A document goes in whole, with everything it declares, or it is refused with the name that stops
it, and then nothing of it goes in and nothing of what is built on it. No declaration is left out in
silence.

A type, a constant and a fact are three kinds of name, and a name of one kind never meets a name of
another. A document may have a type `owner` and another a constant `owner`, or a theorem of that
name, and one document may import both.

| two imported documents have, under one name | the import |
|---|---|
| a type and a type, or a constant and a constant, both only declared, with `type` or `constant` | refused, unless the importer says that they are one; then they must be declared alike |
| the same, one of the two made by a `define` or a `datatype` | refused, and one has to rename it |
| two facts: theorems, axioms, defining equations, or what a `datatype` proves | refused, and one has to rename it |
| a type and a constant, a type and a fact, or a constant and a fact | both are held |

A `datatype` makes more names than the one written: its constructors and `mk_NAME` and `dest_NAME`
are constants, and `NAME_INDUCT`, `NAME_CASES`, `NAME_RECURSION` and the facts about its
constructors are facts. A document reached by two roads is one document, and is not compared with
itself.

**`sharing` says that a name means one thing in the documents that declare it.** Nothing can check
that: a declared name says nothing of what it stands for, and if one document meant something else,
the axioms of both are now about one thing and may contradict each other. So nobody's name is taken
to be shared unless that is said of it. Where two documents declare the name, one of the two lines
says it, whichever it is, since there is nothing else to share the name with. Where three or more
do, every one of their imports says it: two that say it may be sharing the name with each other, and
a third line that says nothing is then a document nobody spoke of.

```
import Orders sharing owner
import Billing sharing owner
import Audit sharing owner
```

The word stands for what that import brings, itself or through its own imports. If `Books` imports
both `Orders` and `Billing`, `import Books sharing owner` says it for both, and it has to be said:
what `Books` said of its own imports is not said here. What is counted is documents and not lines, so
one that two imports bring is one, and either line speaks of it. A name that is declared
twice as a type and twice as a constant has to be said apart: `sharing type owner`, `sharing constant
owner`, or both. A `sharing` that shares nothing, because no two of the documents imported declare
the name or because it is misspelt, is refused.

## Publishing a document

A document under `modules/published/src/main/resources/garden/xeno/symbolum/published/`, named in
`Published.Names`, is published. Every run of the suite checks it, its theorems are a library
(`Published.standard.library`) beside the chain's, and [published.md](published.md) lists them and
is regenerated with

```
tools/sbt "published/runMain garden.xeno.symbolum.published.Published"
```

Publishing refuses three things a single check cannot see:

- a published document that does not check, in any declaration or import;
- a name two published documents both declare, even when neither imports the other: every
  published document is made again in one theory, where the kernel refuses a name defined twice;
- a domain: a `type`, a `constant` or an `axiom` declared by a published document. The published
  theory is also compared with the chain's, so an axiom reached any other way is refused too.

## In the notebook

The notebook (`tools/sbt "published/runMain garden.xeno.symbolum.published.Notebook"`) takes the
language a declaration at a time. A cell that starts with `theorem` is that theorem, and with
`proof` on the line after it, the cell runs to the `qed` that closes the proof. The checker's
elaborator checks it against the session as it stands: the constants the session declared and
defined read in the claim, and a proof may cite what the session holds by name, an assumption
included. A proved theorem joins the session with its price, where `from this session` names the
facts of the session it cited. A proof that does not check is shown as the checker shows it, every
problem with the goal at that point, and the session gains nothing from it.

```
declare p : bool
assume P : p
theorem Q : p by exact P
theorem ZERO_RIGHT : !n:num. n + 0 = n
proof
  fix n
  show n + 0 = n by arith
qed
```

Pasted whole, that is four cells. `show` inside the proof is the proof's step, because the cell
ends at `qed` and not at the next line that looks like a command. In the box, Enter runs a cell and
Shift+Enter starts a new line.

`import NAME` takes a published document into the session: its definitions are made in the
session's theory, its theorems become facts, and the same happens for every document it imports.
It is all of that or nothing. A document that does not check, a definition the session already
made differently, or a theorem whose name the session already holds leaves the session as it was.
`import` is a cell of its own, and inside a `theorem` cell it is refused. `docs/adr/0074` is the
decision.

A document that declares a domain brings it whole as well: its types and constants are declared in
the session's theory and its axioms asserted there, as in a document that imports it. The cell says
which axioms the session now assumes, a price names the ones a theorem spends under `domain axioms`,
`settle` decides from them, and a claim is asked about under them before it is called false. A name
declared by two documents is refused, or is one where `sharing` says so, by the rule under "One name
in two documents". What a cell declares, defines or proves cannot be shared, and a document that has
the name in the same kind is refused. A session takes its imports one at a time, so `sharing` may be
said of a name that only a later import declares again, and importing a document again with `sharing`
says it of a document the session holds already.
A document the session holds is not read again: a later import that reaches it is checked against
what the session took. No published document declares a domain, so in the notebook as it is shipped
none of this arises; it does in a session given documents of another source.

## In an editor

`bin/symbolum-language-server` in the distribution is a language server: an editor starts it and
speaks the Language Server Protocol to it on its standard streams. From a checkout it is
`tools/sbt "lsp/runMain garden.xeno.symbolum.lsp.LanguageServer"`. It checks the text the editor
holds with the checker's elaborator, and gives back three things:

- every problem as a diagnostic on its line, in the checker's words, with what to try and the goal
  at that point;
- on hover, the goal at the line under the cursor, for a proof that checks as much as for one that
  does not, and on a declaration's first line its status and, once proved, its price;
- the declarations as an outline, each over the lines it spans.

The goal at a line is the one that line's step was given, before the step acts: on `fix n` the goal
does not have `n` yet, and on the line after it, it does. A link of a `calc` shows the relation that
link proves. A line with no step on it, `qed` or a blank line, shows the goal of the step above it.

An import reads the published document of that name first, then the document of that name beside
this one as the editor holds it, saved or not, and then the file on disk. A change to a document
checks again every open document in its directory, so an importer sees an unsaved change to what it
imports. A file beside the document with a published name is not read, and a warning on the import
line says so.

Neovim needs the file type and the command, here in `init.lua`, with the path to the distribution
written in:

```lua
vim.filetype.add({ extension = { sym = "symbolum" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = "symbolum",
  callback = function(args)
    vim.lsp.start({
      name = "symbolum",
      cmd = { "/path/to/symbolum/bin/symbolum-language-server" },
      root_dir = vim.fs.dirname(vim.api.nvim_buf_get_name(args.buf)),
    })
  end,
})
```

The first document opened waits for the chain to be built, which is the slow part and happens once
per editor session. Zed starts a language server only for a language an extension declares, and no
extension for this one exists yet. `docs/adr/0076` is the decision.

## What it does not do yet

`docs/adr/0070` plans the work in six increments, and this file describes all six. What is not
there:

- a published theorem is reached by importing its document; `auto`, `find` and `Ask` search the
  chain's library and not the published one, and `simp`'s set does not hold it unless the document
  marked it;
- a datatype is one type recursing at its own parameters: no mutual or nested datatypes, and a
  function over one is defined by structural recursion only, not by well-founded recursion;
- `simp` applies no conditional equation, and the notebook declares no datatype in a cell: it
  reads the ones of the documents it imports;
- the editor has no extension for Zed, and no completion or go-to-definition in any editor;
- a document sees a constant of the chain only through the library's lemmas about it, never
  through its definition, so an equation of a chain definition by recursion (`NUM_NUMERAL_SUC`,
  `NUM_REAL_SUC`) can be cited, and proved again only from lemmas that were themselves proved from
  it. `docs/adr/0070` has the sample this was found by and the measurement.
