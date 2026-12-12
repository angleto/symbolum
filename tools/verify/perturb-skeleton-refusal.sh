#!/bin/sh
# Fire the guards of the propositional skeleton's refusal over atoms with a meaning of their own.
#
# Two perturbations, one per direction of the split `Remedy` makes on `SkeletonFailsAt.interpreted`:
#
#   1-every-skeleton-restates  every skeleton refusal says "restate it as a goal that holds", as
#                              before 2026-12-12. `RemedySpec` must fail on the claims over
#                              arithmetic atoms and on the atom's fragment, `AskSpec` on the true
#                              claim the skeleton cannot settle.
#   2-no-skeleton-restates     a skeleton over bare propositions is told the skeleton says nothing
#                              about it. `RemedySpec` must fail on the countermodel over bare
#                              propositions.
#
# WHAT WAS SEEN, 2026-12-12, on the change that introduced it: the control green at 59 tests; 1 red
# on exactly the three named above and nothing else; 2 red on the bare countermodel alone. The tree
# read as the change left it after each.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/skeleton-refusal.log"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

R=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Remedy.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.RemedySpec garden.xeno.symbolum.tactics.AskSpec'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-every-skeleton-restates" >> "$LOG"
"$P" "$R" \
  'if (refusal.interpreted.isEmpty)' \
  'if (true)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-every-skeleton-restates" >> "$LOG"

echo "################ 2-no-skeleton-restates" >> "$LOG"
"$P" "$R" \
  'if (refusal.interpreted.isEmpty)' \
  'if (false)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-no-skeleton-restates" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
