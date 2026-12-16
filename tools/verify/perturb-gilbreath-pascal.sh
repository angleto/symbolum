#!/bin/sh
# Fire the proofs of card f68a7934 at weakened hypotheses: Gilbreath's table modulo 2 as Pascal's
# triangle, and its bridge to the Pascal map, `GILBREATH_XOR` to `GILBREATH_PASCAL_MAP` in
# `GilbreathPascal`.
#
# Each perturbation weakens one hypothesis or one claim of one published statement, and edits the
# proof only as far as it must to assume the weaker statement, so what goes red is the first step
# that needed what was taken away. The theorems are checked by the kernel; what this shows is that
# each hypothesis is used, which a green suite does not. The control is the run before them, in
# the same tree, and it must be green. Each perturbation is a run of its own.
#
# WHAT WAS SEEN, 2026-12-15, on the tree that landed this. Control green (GilbreathPascalSpec 5);
# every perturbation red, each with "the standard chain does not build" naming the refusal below;
# restores verified by checksum. The machine's build queue turned two runs away unstarted (exit 75)
# before 2 got a slot, and 1 was first run against a string that had moved; both were rerun.
#
#   1. GILBREATH_PASCAL_MAP read one step outside the triangle the window determines, k <= SUC j
#      for k <= j: the step that writes j as k + (j - k) is refused, "expected a proof of the
#      implication's antecedent, found k <= SUC j". GilbreathPascalSpec reads this variant false at
#      the k = j + 1 cases, so the refusal is the right one.
#   2. GILBREATH_PASCAL_MAP with the window read only at 0 < j, the bit holding position w of row 0
#      dropped: the base of the induction asks for that bit, and LINARITH searches to the end of its
#      fragment without 1 <= j.
#   3. GILBREATH_PASCAL with its binomial sum one term short, to k for SUC k, in the statement and
#      in the induction it is proved by: the base, row 0, now claims that every entry is even, the
#      empty sum being 0, and the closing step of the base is refused as an equation that does not
#      hold. A first version shortened every sum, Pascal's rule against a row included, and stopped
#      on `Linarith`'s search budget, which that procedure says is no evidence; it was replaced.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

FILE=modules/theories/src/main/scala/garden/xeno/symbolum/theories/GilbreathPascal.scala
SPEC='theories/testOnly garden.xeno.symbolum.theories.GilbreathPascalSpec'
LOG="$OUT/gilbreath-pascal.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-bridge-one-step-outside-the-triangle" >> "$LOG"
"$P" "$FILE" 'i + j = w /\\ k <= j ==>' 'i + j = w /\\ k <= SUC j ==>' -- \
  "$P" "$FILE" 'range <- assumed(s"$I + $J = $W /\\ $Kk <= $J")' 'range <- assumed(s"$I + $J = $W /\\ $Kk <= SUC $J")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-bridge-one-step-outside-the-triangle" >> "$LOG"

echo "################ 2-window-without-its-lowest-bit" >> "$LOG"
"$P" "$FILE" '(!i:num. !j:num. i + j = w ==> ((${RuleFamily.bit("j", "x")})' \
  '(!i:num. !j:num. i + j = w /\\ 0 < j ==> ((${RuleFamily.bit("j", "x")})' -- \
  "$P" "$FILE" 'window <- assumed(s"!i:num. !j:num. i + j = $W ==> ((' 'window <- assumed(s"!i:num. !j:num. i + j = $W /\\ 0 < j ==> ((' -- \
  "$P" "$FILE" 'read <- at(wh, s"$I + $J = $W ==> ((' 'read <- at(wh, s"$I + $J = $W /\\ 0 < $J ==> ((' -- \
  "$P" "$FILE" 'inWindow <- numLinText(Seq(held._2), s"$I + $J = $W")' 'inWindow <- numLinText(Seq(held._2), s"$I + $J = $W /\\ 0 < $J")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-window-without-its-lowest-bit" >> "$LOG"

echo "################ 3-binomial-sum-one-term-short" >> "$LOG"
"$P" "$FILE" 'NUM_MOD ($D k i) 2 = NUM_MOD (${binomial("k", "i")}) 2"' \
  'NUM_MOD ($D k i) 2 = NUM_MOD (NUM_SUM (\\m:num. NUM_CHOOSE k m * $D 0 (i + m)) k) 2"' -- \
  "$P" "$FILE" 'NUM_MOD ($D (k:num) i) 2 = NUM_MOD (${binomial("(k:num)", "i")}) 2"' \
  'NUM_MOD ($D (k:num) i) 2 = NUM_MOD (NUM_SUM (\\m:num. NUM_CHOOSE (k:num) m * $D 0 (i + m)) (k:num)) 2"' -- \
  "$P" "$FILE" 'goal <- prop(s"NUM_MOD ($D 0 $I) 2 = NUM_MOD (${binomial("0", I)}) 2")' \
  'goal <- prop(s"NUM_MOD ($D 0 $I) 2 = NUM_MOD (NUM_SUM (\\m:num. NUM_CHOOSE 0 m * $D 0 ($I + m)) 0) 2")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-binomial-sum-one-term-short" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
