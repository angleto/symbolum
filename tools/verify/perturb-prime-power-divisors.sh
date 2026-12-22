#!/bin/sh
# Fire the proof at a weakened hypothesis: `NUM_DIVIDES_PRIME_POW` in `Modular`, a divisor of a prime power is a power of that prime, with primality taken away.
#
# The perturbation weakens the hypothesis and edits the proof only as far as it must to assume the
# weaker statement, so what goes red is the first step that needed what was taken away. The control
# is the same test in the same tree, and it must be green. One test and not the suite, because every
# test builds the chain that failed again.
#
# WHAT WAS SEEN, 2026-12-22, on the tree that landed this. Control green, 1 of 1; the perturbation
# red, 1 of 1, with "the standard chain does not build: in theory Modular"; the restore verified.
#
#   1. `1 < p` instead of `NUM_PRIME p`, so that what is lost is primality and not `0 < p`, which
#      the proof also spends. False: 2 divides 4^1 and 2, 3, 4 and 6 divide 12^1, and none is a
#      power of its base, which `ModularSpec` reads. Refused at `NUM_PRIME_POW_CANCEL`, where p
#      not dividing d is what puts the whole power into the cofactor: "expected a proof of the
#      implication's antecedent, found" `NUM_LT (SUC ZERO) p`.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

M=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Modular.scala
TEST='theories/testOnly garden.xeno.symbolum.theories.ModularSpec -- -z "a power of that prime"'
LOG="$OUT/prime-power-divisors.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-above-one-instead-of-prime" >> "$LOG"
"$P" "$M" '"!p:num e:num d:num. NUM_PRIME p /\\ NUM_DIVIDES d (NUM_POW p e) ==>' \
  '"!p:num e:num d:num. NUM_LT (SUC ZERO) p /\\ NUM_DIVIDES d (NUM_POW p e) ==>' -- \
  "$P" "$M" 'prime <- assume("NUM_PRIME p")' 'prime <- assume("NUM_LT (SUC ZERO) p")' -- \
  "$P" "$M" 'above <- at(primeAbove, "NUM_PRIME p ==> NUM_LT (SUC ZERO) p", prime)' \
  'above <- at(primeAbove, "NUM_PRIME p ==> NUM_LT (SUC ZERO) p").map(_ => prime)' -- \
  "$P" "$M" 'both <- assume(s"NUM_PRIME p /\\ NUM_DIVIDES d' 'both <- assume(s"NUM_LT (SUC ZERO) p /\\ NUM_DIVIDES d' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 1-above-one-instead-of-prime" >> "$LOG"

git status --porcelain >> "$LOG"
