# 0102. A polynomial over GF(2) is a sequence of bits that ends, carved as a type

- **Status:** proposed
- **Date:** 2026-12-22

## Context

The library had no polynomial ring as an object. `Polynomial` is a procedure over real terms, and
`Ideal` works on the same. So nothing could say that `x^p - 1` is squarefree over GF(2) for odd `p`,
which is where the period of a cyclic XOR rule usually starts from.

Four representations were candidates, and the representation decides the cost of everything over it:

1. **sequences `num -> bool`** that are false from some index on, the condition a premise;
2. **the same sequences, carved as a type**, the condition a fact about the type;
3. **sequences `num -> num`**, each coefficient read modulo 2;
4. **a natural read through its bits**, or a finite word of bits.

**The measurement.** Each figure is `Derivation.size`, the primitive inferences of a proof with a cited
fact counted as one, on the tree that added this record over `eefa45f0`.

| What | a `bool` | a `num` modulo 2 |
|---|---|---|
| associativity of the sum of two coefficients | 2402 | 12107 |
| distribution of the product over the sum | 1352 | not measured |
| that a coefficient is 0 or 1 | nothing, by the type | 3186 at each |

| What the type costs | inferences |
|---|---|
| `GF2_COEFF_BOUND`, every polynomial ends | 426 |
| `GF2_COEFF_POLY`, the coefficients of a sequence that ends | 522 |
| `GF2_EQ`, equal coefficients are equal polynomials | 557 |

| The nearest thing to a coefficient over each | inferences |
|---|---|
| `GF2_COEFF_ADD`, the coefficients of a sum, with the proof that it ends | 6287 |
| `RULE_FAMILY_BIT_RULE`, the bits of a map on naturals given by its bit rule | 27466 |

The last row is not the same theorem as the one above it: it is what the library already paid to read
one bitwise map on `num` by its bits, and a sum of naturals without carry would be another such map
with two arguments. It is evidence of the order of the cost and not a price for this development.

## Decision

**The second.** `gf2poly` is carved out of `num -> bool` by `?n. !k. n <= k ==> ~f k`, in
`BinaryPolynomial`, a link at the end of the chain. An element of GF(2) is a `bool`, its sum
`~(a = b)` and its product `a /\ b`, so every law of the field is a tautology and the glue of each
proof is the propositional procedure. Nine constants are defined by an equation, two more are the
maps the type definition gives, and no axiom is asserted.

**Why a type and not a premise.** The laws of addition and multiplication hold of every sequence,
which are the power series, so the premise would be idle in them. It is not idle where it matters:
over the power series every `x^n + 1` with `n > 0` has an inverse, so everything that divides it does,
and "squarefree" would hold at every exponent but `0` and say nothing, `x^2 + 1 = (x + 1)^2` included. With premises, a statement that
forgot one would be a different claim that reads the same. With the type it cannot be written. The
premises saved are two in each of `GF2_UNIT`, `GF2_EVAL_ADD` and `GF2_EVAL_MUL` and three in the
definition of squarefree, and the price is the 1505 inferences of the second table, paid once.

**Squarefree is Mathlib's definition**, whatever divides twice is a unit:
`GF2_SQUAREFREE p = (!q r. p = q q r ==> ?s. q s = 1)`. `GF2_SQUAREFREE_ONE` reads it with `q = 1` in
the conclusion, `GF2_UNIT` being what makes the two agree. Both parities are published:
`GF2_X_POW_SQUAREFREE` at odd `n`, `GF2_X_POW_NOT_SQUAREFREE` at even `n`, `0` included.

**`x^n - 1` is written `x^n + 1`.** `GF2_ADD_SELF` is why, and a subtraction would be a second name for
the sum.

**No division.** A square factor `q q` of `f` has only even coefficients, so the even part of `q q r` is
`q q` times the even part of `r`; the even part of `x^n + 1` at odd `n` is `1`. This is the derivative
argument, `x f' + f = 1`, with the operator read on coefficients and no derivative defined.

## Consequences

- Nine definitions more in `docs/reading-register.md`, and the two maps of the carving among the names
  it lists as having no equation. Nobody has read any of them yet.
- `Chain.widest` is `BinaryPolynomial`. The development is a link and not an import beside the chain,
  `docs/adr/0097`, because the statements it exists for join these polynomials to the XOR tables that
  `Complex` publishes. The strongest objection is that nothing does so yet, and until something does
  every build of the chain pays for it: 3.7 seconds, read once off `tools/warm.sh check`.
- The operations keep a prefix spelling, as the integers' do. Reading `+` and `*` at this type is a row
  in the notation and is not taken here.
- The field is GF(2) and the pairing `1 + 1 = 0` is used in the squarefree proof, so nothing here
  extends to another prime by changing a number. Evaluation is at the two elements of the field.
- No tactic decides an identity over `gf2poly`. `CommutativeRing` takes its constants and laws as
  parameters and the laws it asks for are published here, so that is open and not blocked.

## Alternatives rejected

- **Sequences with a premise**, above. It is one type and two constants cheaper.
- **`num` modulo 2**, for the first table: five times the cost at one law, and two sequences that agree
  modulo 2 are different functions, so equality of polynomials would need a quotient or a premise.
- **A natural read through its bits.** Its strongest point is that every natural is a polynomial, so it
  needs neither a type nor a premise, and `2^p + 1` is the polynomial. It has no operation: the
  sum is not `+`, and each operation would be a recursion on halves with its own bit lemma, the last
  table's second row.
- **A finite word of bits.** `[1]` and `[1, 0]` are two words and one polynomial, so every law would
  hold only up to trailing zeros.
- **Polynomials over any field.** The question asked is about GF(2), and a carrier that is a variable
  would need the ring's operations and laws as premises of every statement.
