# 0095. `inv 0 = 0` is a fact of the reals, and not a seventeenth law

- **Status:** accepted
- **Date:** 2026-12-15

## Context

Since `docs/adr/0053` the reals are the cuts on the rationals, `inv` is defined as `CUT_INV`, and
`Cut` proves `CUT_INV_ZERO`. Read through the aliases that is `inv 0 = 0`, a theorem of the chain
resting on choice, eta and infinity and on none of the sixteen. That record called it "a theorem of
the construction and not yet of the reals": nothing published it under a name of the reals, so a
search could not find it, and a proof that wanted it re-derived it by unfolding two definitions.
Tests did exactly that, twice: a helper used by two specs, and a third spec with its own copy.

What made publishing it a decision and not a chore is that the reports read the sixteen as the
reals' **interface**: `Library.interface`, `Real.spent` and `Derivation.axiomsOf` with an interface
stop at them, and a proof is said to rest on the construction beyond them when it reaches past.
The owner decided on 2026-12-07 to publish the fact as a derived fact, outside the interface.

## Decision

`Real.construct` proves `REAL_INV_ZERO`, `inv (0:real) = 0`, the way it proves the eleven laws that
are facts of `Cut`: the statement and `CUT_INV_ZERO` are put in the same normal form under the
aliases and compared as terms. It is cited under its name and held in `RealTheory.facts`, apart
from `laws`, and asked for with `fact` rather than `law`.

The libraries file it under a label of its own, `Library.RealsConstructed`, `Real, constructed`.
`Library.interface` is computed from `Library.RealsDerived` alone, so it stays the sixteen, which
`InverseAtZeroSpec` asserts as an equality. It enters `Library.of(chain)`, so `Find` and the reach
report see it, and the prover's own library in `Prove`, so a goal that is the fact or an instance of
it is closed by lookup.

**RING and the other normal forms do not spend it.** `Polynomial` keeps `inv 0` as an atom and a
refusal over that atom is not a decision, as it was. A normal form that rewrote `inv 0` to `0` would
make every RING proof through a zero denominator rest on the construction beyond the sixteen, which
is a change to what a RING proof costs; and the three rows of the ring corpus it would close are
already proved by `Field` with a hypothesis that the denominator is not zero. Spending it inside a
procedure would need its own record.

## Alternatives rejected

**A seventeenth law.** The interface would hold a statement a complete ordered field does not make,
so it would stop being exactly a complete ordered field, checkable against a textbook in one
sitting; `docs/adr/0007` rejected the asserted seventeenth axiom on that ground, and a seventeenth
proved law loses the same property. And a report would read a proof that spends the fact as resting
on the interface alone, hiding that it holds of these reals and not of every model of the sixteen.

**Leave it unpublished.** A fact the chain proves and the search cannot find is a fact each caller
re-derives, and the tests had, twice.

## Consequences

`docs/lemmas.md` gains a section `Real, constructed` of one line. The two derivations in tests are
gone, and the three specs that used them read the published fact. Live sentences that said nothing
published it are rewritten in the same change. Decision records that said so are left as they were,
being records of what held when they were written.
