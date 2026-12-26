#!/bin/sh
# Fire the test over the row `Volume` prints, whose columns are the table of `docs/evaluation.md`.
#
# The perturbation counts the column "Not `Immediate`" from the claims the library already holds and
# not from the immediate ones. Both are standings, both leave a share of the claims read, and the
# table is a photograph no test takes again, so the figures in it cannot say which was counted.
# `VolumeSpec` "from its own standing" gives every standing a number of its own and must go red.
#
# WHAT WAS SEEN, 2026-12-25, on a GitHub runner, run 51823285200. Control green, 1 of 1; the
# perturbation red, 1 of 1, the row holding `33 of 36, 91.7%` where the test has `32 of 36, 88.9%`;
# the restore verified.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/volume-row.log"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

V=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Volume.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.VolumeSpec -- -z "from its own standing"'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-not-immediate-counted-from-known" >> "$LOG"
"$P" "$V" 'read.length - standing(Novelty.Standing.Immediate)' \
  'read.length - standing(Novelty.Standing.Known)' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-not-immediate-counted-from-known" >> "$LOG"

git status --porcelain >> "$LOG"
