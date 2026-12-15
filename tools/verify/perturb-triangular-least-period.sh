#!/bin/sh
# Fire the proofs of task e961a362 at weakened hypotheses: the least period of a triangular orbit modulo 2^k, `TRIANGULAR_RETURN_DIFFERENCE` to `TRIANGULAR_LEAST_PERIOD` in `Triangular`, and Rule 30's bit corollary `RULE_THIRTY_MAP_BIT_PERIOD` in `RuleThirty`.
#
# Each perturbation weakens one hypothesis of one published statement, and edits the proof only as
# far as it must to assume the weaker statement, so what goes red is the first step that needed
# what was taken away. The theorems are checked by the kernel; what this shows is that each
# hypothesis is used, which a green suite does not. The control is the run before them, in the same
# tree, and it must be green. Each perturbation is a run of its own, and each weakened statement is
# false, which `TriangularSpec`'s readings say for the same shapes.
#
# WHAT WAS SEEN, 2026-12-15, on the tree that landed this. Control green (TriangularSpec 9); every
# perturbation red, 1 of 9 (the suite's one test that builds no chain), each with "the standard
# chain does not build" naming the step below; restores verified, and the tree held only the
# uncommitted work after. Each red run took 15 to 25 minutes, because every test of the suite
# rebuilds the chain that failed and waits minutes for the same refusal.
#
#   1. TRIANGULAR_RETURN_DIFFERENCE without the return at p: the hypothesis is the return at p + q
#      twice. False of halving and of n + 1 (back after p + q = 2^k, not after q = 2^k - 1). Refused
#      where `f^q` is asked to keep the agreement of `f^p(n)` with `n`: "expected a proof of the
#      implication's antecedent, found" the return at `p + q`.
#   2. TRIANGULAR_LEAST_PERIOD's minimality without `0 < q`: q = 0 is always a period, so the
#      clause is false; refused where the first return is asked for `0 < q`: "expected a proof of
#      the implication's antecedent, found" `q < NUM_POW 2 e` alone.
#   3. RULE_THIRTY_MAP_BIT_PERIOD read through the orbit modulo 2^j instead of 2^(j + 1): bit j is
#      not a function of the residue modulo 2^j, and `BIT_OF_MOD` wants `j < j`: "LINARITH searched
#      to the end: no non-negative combination of the hypotheses gives" `jb + 1 <= jb`.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

T=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Triangular.scala
R=modules/theories/src/main/scala/garden/xeno/symbolum/theories/RuleThirty.scala
SPEC='theories/testOnly garden.xeno.symbolum.theories.TriangularSpec'
LOG="$OUT/triangular-least-period.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-difference-without-the-return-at-p" >> "$LOG"
"$P" "$T" '!n:num. ${agree(s"$It n p", "n", "k")} /\\ ${agree(s"$It n (p + q)", "n", "k")} ==>' \
  '!n:num. ${agree(s"$It n (p + q)", "n", "k")} /\\ ${agree(s"$It n (p + q)", "n", "k")} ==>' -- \
  "$P" "$T" 'backs <- assumed(s"${agree(s"$It $N $P", N, K)} /\\ ${agree(s"$It $N ($P + $Q)", N, K)}")' \
  'backs <- assumed(s"${agree(s"$It $N ($P + $Q)", N, K)} /\\ ${agree(s"$It $N ($P + $Q)", N, K)}")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-difference-without-the-return-at-p" >> "$LOG"

echo "################ 2-least-period-minimality-from-zero" >> "$LOG"
"$P" "$T" '(!q:num. 0 < q /\\ q < NUM_POW 2 e ==> ~(!t:num.' '(!q:num. q < NUM_POW 2 e ==> ~(!t:num.' -- \
  "$P" "$T" 'range <- assumed(s"0 < $Q /\\ $Q < $P")
              every <- assumed' 'range <- assumed(s"$Q < $P")
              every <- assumed' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-least-period-minimality-from-zero" >> "$LOG"

echo "################ 3-bit-period-one-bit-too-narrow" >> "$LOG"
"$P" "$R" 's"?e:num. e <= SUC $j /\\ (!t:num.' 's"?e:num. e <= $j /\\ (!t:num.' -- \
  "$P" "$R" 'val J = "(jb:num)"; val N = "(nb:num)"; val T = "(t:num)"; val K = s"SUC $J"' \
  'val J = "(jb:num)"; val N = "(nb:num)"; val T = "(t:num)"; val K = J' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-bit-period-one-bit-too-narrow" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
