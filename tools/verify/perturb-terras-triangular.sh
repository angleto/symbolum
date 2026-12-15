#!/bin/sh
# Fire the proofs of card cf941bad at weakened hypotheses: Terras' theorem as an instance of the
# triangular maps, `TERRAS_TRIANGULAR` and `TERRAS_BALANCED` in `Terras`.
#
# Each perturbation weakens one hypothesis or one bound of a published statement, and edits the
# proof only as far as it must to assume the weaker statement, so what goes red is the first step
# that needed what was taken away. The theorems are checked by the kernel; what this shows is that
# each hypothesis is used, which a green suite does not. The control is the run before them, in
# the same tree, and it must be green. Each perturbation is a run of its own.
#
# WHAT WAS SEEN, 2026-12-15: control green, 6 of 6; each perturbation red, 0 of 6, every test
# failing on the chain build at the step named below, and the source restored after each. The
# messages are in docs/adr/0066, section of 2026-12-15.
#
#   1. The parity vector without the orbit above it, `parity 0 n = 0` for `parity 0 n = n`, and
#      `TERRAS_EXISTS` built from the zero map so that it still proves: the induction no longer
#      starts at the identity, and the base case of `TERRAS_TRIANGULAR` is refused: "expected the
#      fact the rewriting was to reach", the zero map's triangularity where the goal wanted another.
#   2. The odd step of Collatz's unshortened map, `step (2 k + 1) = 6 k + 4` for `3 k + 2`, in the
#      lemma that reads the map: `n -> 6 n + 4` is not an odd affine map, and `TRIANGULAR_AFFINE`
#      cannot be applied, its premise `NUM_MOD 6 2 = 1` being false; the run stops at "expected a
#      proof of the implication's antecedent, found NUM_MOD 3 2 = 1".
#   3. TERRAS_BALANCED over `2^j` residues for `2^(j + 1)`: `TRIANGULAR_BALANCED` lands on the sum
#      over `2^(j + 1)` and the statement asks for another, and the run stops at "expected the fact
#      the rewriting was to reach". TerrasSpec reads this variant false.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

FILE=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Terras.scala
SPEC='theories/testOnly garden.xeno.symbolum.theories.TerrasSpec'
LOG="$OUT/terras-triangular.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-without-the-orbit-above" >> "$LOG"
"$P" "$FILE" '"(!n:num. (parity:num->num->num) 0 n = n) /\\ " +' '"(!n:num. (parity:num->num->num) 0 n = 0) /\\ " +' -- \
  "$P" "$FILE" 'identityMap <- term("\\x:num. x", Maps)' 'identityMap <- term("\\x:num. 0", Maps)' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-without-the-orbit-above" >> "$LOG"

echo "################ 2-unshortened-odd-step" >> "$LOG"
"$P" "$FILE" 'held <- assumed(CollatzFourier.ShortcutMap)' \
  'held <- assumed("(!k:num. step (2 * k) = k) /\\ (!k:num. step (2 * k + 1) = 6 * k + 4)")' -- \
  "$P" "$FILE" 'inst <- at(eqs(1), s"$Step (2 * ${half(z)} + 1) = 3 * ${half(z)} + 2")' \
  'inst <- at(eqs(1), s"$Step (2 * ${half(z)} + 1) = 6 * ${half(z)} + 4")' -- \
  "$P" "$FILE" 'affine <- at(known("TRIANGULAR_AFFINE"), s"NUM_MOD 3 2 = 1 ==> ${triangular(x => s"3 * $x + 2")}")' \
  'affine <- at(known("TRIANGULAR_AFFINE"), s"NUM_MOD 6 2 = 1 ==> ${triangular(x => s"6 * $x + 4")}")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-unshortened-odd-step" >> "$LOG"

echo "################ 3-balanced-over-2-to-the-j" >> "$LOG"
"$P" "$FILE" 'NUM_MOD ($It n j) 2 = 1")}) (NUM_POW 2 (SUC j)) = 0")' 'NUM_MOD ($It n j) 2 = 1")}) (NUM_POW 2 j) = 0")' -- \
  "$P" "$FILE" 'NUM_MOD ($It n $J) 2 = 1")}) (NUM_POW 2 (SUC $J)) = 0")' 'NUM_MOD ($It n $J) 2 = 1")}) (NUM_POW 2 $J) = 0")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-balanced-over-2-to-the-j" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
