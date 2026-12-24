#!/bin/sh
# A denied equation of naturals is spent as its two strict orders: take the split out of the linear
# procedure over the naturals, and expect `NaturalLinearSpec` RED on every claim that needed it.
#
# The split is taken out where a caller outside the chain asks, `NaturalLinear`, and not inside
# `numLin`: `Parity` needs it to build, so taken out there the run would stop on the chain and say
# nothing about the claims.
#
# WHAT WAS SEEN, 2026-12-22, at `eefa45f0`: the control green, 5 of 5. Without the split, exit 1 and
# 3 of 5 red: "spend a denied equation one order at a time", "keep a hypothesis it was given and add
# none" and "stop at its bound and say which", the last two on the refusal of `~(x = y)` as no
# comparison. The tree was restored after it.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

SRC=modules/theories/src/main/scala/garden/xeno/symbolum/theories
SPEC='theories/testOnly garden.xeno.symbolum.theories.NaturalLinearSpec'
LOG="$OUT/denied-equation.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-without-the-split" >> "$LOG"
"$P" "$SRC/NaturalLinear.scala" 'opened(facts, goal).flatMap(claim => claim.closing(steps.numLin(' \
  'opened(facts, goal).flatMap(claim => claim.closing(steps.unsplit(' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-without-the-split" >> "$LOG"

echo "################ 2-the-split-asked-first" >> "$LOG"
"$P" modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Prove.scala \
  'procedure.withoutCases(goal)' 'procedure.prove(goal)' -- \
  ./tools/sbt -batch 'tactics/testOnly garden.xeno.symbolum.tactics.ProveSpec' >> "$LOG" 2>&1
echo "### exit $? for 2-the-split-asked-first" >> "$LOG"

git status --porcelain >> "$LOG"
