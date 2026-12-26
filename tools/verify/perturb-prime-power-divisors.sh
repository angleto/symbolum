#!/bin/sh
# Fire the proof at a weakened hypothesis and the test at a loosened bound: `NUM_DIVIDES_PRIME_POW` in `Modular`, a divisor of a prime power is a power of that prime.
#
# The first perturbation weakens the hypothesis and edits the proof only as far as it must to assume
# the weaker statement, so what goes red is the first step that needed what was taken away. The
# second loosens the bound, which leaves a theorem, so the proof is edited until it builds and what
# goes red is the test. The control is the same test in the same tree, and it must be green. One test
# and not the suite, because every test builds the chain that failed again.
#
#   1. `1 < p` instead of `NUM_PRIME p`, so that what is lost is primality and not `0 < p`, which
#      the proof also spends. False: 2 divides 4^1 and 2, 3, 4 and 6 divide 12^1, and none is a
#      power of its base, which `ModularSpec` reads.
#   2. `i <= e + 1` instead of `i <= e`. True of every divisor, so only a number that divides nothing
#      here can tell: the test reads the conclusion at `p^(e + 1)` and must find it false.
#
# WHAT WAS SEEN, 2026-12-25, on a GitHub runner, run 51823285200. Control green, 1 of 1, both
# perturbations exit 1, and every restore verified.
#
#   1. No test failed, because none ran: `ModularSpec` builds the chain in its constructor and aborted
#      there, 0 tests run and 1 suite aborted, with "the standard chain does not build: in theory
#      Modular: expected a proof of the implication's antecedent, found ((NUM_LT (SUC ZERO)) p)". The
#      message names the theory and not the lemma. That the step is the one at
#      `NUM_PRIME_POW_CANCEL`, where p not dividing d puts the whole power into the cofactor, is read
#      in the proof: it is the only one left that asks the assumption for `NUM_PRIME p`.
#   2. The chain built and the test failed, 1 of 1: "2, the power after 2^0: true was not equal to
#      false".
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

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

# The theorem read by the test and the two that spend it are loosened together, or the chain would
# not build and the test would not be the one to answer.
E=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Periods.scala
R=modules/theories/src/main/scala/garden/xeno/symbolum/theories/RuleThirty.scala
echo "################ 2-bound-one-higher" >> "$LOG"
"$P" "$M" '"(?i:num. NUM_LE i e /\\ d = NUM_POW p i)"' '"(?i:num. NUM_LE i (SUC e) /\\ d = NUM_POW p i)"' -- \
  "$P" "$M" '      out <- rules.mp(underPrime, primeHalf).flatMap(rules.mp(_, dividesHalf)).flatMap(rules.disch(both.conclusion, _))
' '      tight <- rules.mp(underPrime, primeHalf).flatMap(rules.mp(_, dividesHalf))
      found <- assume(s"NUM_LE i e /\\ d = ${power("i")}")
      onward <- fact(Peano.AtMostSuccessor, "NUM_LE e (SUC e)")
      steps <- rules.conjElim1(found).flatMap(rules.conjIntro(_, onward))
      within <- fact(Peano.Transitive, "NUM_LE i e /\\ NUM_LE e (SUC e) ==> NUM_LE i (SUC e)", steps)
      equal <- rules.conjElim2(found)
      looser <- exhibited("d", "SUC e", i, within, equal)
      out <- rules.existsElim(tight, i, looser).flatMap(rules.disch(both.conclusion, _))
' -- \
  "$P" "$E" '${leastIsPower(F, "p", "e")}' '${leastIsPower(F, "p", "SUC e")}' -- \
  "$P" "$E" 'predicateOf(leastIsPower(F, P, E))' 'predicateOf(leastIsPower(F, P, s"SUC $E"))' -- \
  "$P" "$E" '?i:num. i <= $E /\\ $Q = NUM_POW $P i' '?i:num. i <= SUC $E /\\ $Q = NUM_POW $P i' -- \
  "$P" "$R" '${Periods.leastIsPower(cell, "2", E)}' '${Periods.leastIsPower(cell, "2", s"SUC $E")}' -- \
  "$P" "$R" 'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC $j")' \
  'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC (SUC $j)")' -- \
  "$P" "$R" 's"(i:num) <= SUC $J"' 's"(i:num) <= SUC (SUC $J)"' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 2-bound-one-higher" >> "$LOG"

git status --porcelain >> "$LOG"
