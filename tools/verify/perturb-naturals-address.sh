#!/bin/sh
# Fire the guards of linear arithmetic over the naturals on the tactic surface, `docs/adr/0089`.
#
# Three perturbations, each putting back one defect the change removed, and the suites that must go
# red under each:
#
#   1-skeleton-not-first   `Prove` asks the arithmetic before the propositional procedures, so a goal
#                          whose skeleton is valid is proved at the reals' three axioms instead of
#                          free. `ProveSpec`'s "keep a valid skeleton" must fail; the corpus stays green.
#   2-no-refutation        `NumberSteps.numLin` has no route by contradiction, so a comparison whose
#                          denial needs its integrality is refused. `NaturalLinearCorpusSpec` must
#                          fail naming `NUM_ADD_LT_CANCEL`.
#   3-no-disjunction       `numLin` reads no disjunction. The corpus must fail on the totality
#                          claims and `NUM_LT_SUC_CASES`.
#
# WHAT WAS SEEN, 2026-12-11, through sbt on the working tree that introduced the three guards: the
# control 33 of 33 green; each perturbation 32 of 33, the one red test the one named above.
# 1 reported an axiom set naming choice and infinity, among others, where it wanted none; 2 failed on
# `NUM_ADD_LT_CANCEL NUM_ADD->NUM_MUL@all` with LINARITH's `DoesNotFollow` on `real_of_num m + 1 <=
# real_of_num k`; 3 failed on `NUM_LE_TOTAL NUM_LE->NUM_LT@0` with "a comparison of naturals". Every
# restore was verified byte for byte and the tree was left as found.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/naturals-address.log"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

PROVE=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Prove.scala
STEPS=modules/theories/src/main/scala/garden/xeno/symbolum/theories/NumberSteps.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.ProveSpec garden.xeno.symbolum.tactics.NaturalLinearCorpusSpec'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-skeleton-not-first" >> "$LOG"
"$P" "$PROVE" \
  'if (fragment.reads(goal) || fragment.declines(goal).isDefined) propositionally(goal).toOption' \
  'if (false) propositionally(goal).toOption' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-skeleton-not-first" >> "$LOG"

echo "################ 2-no-refutation" >> "$LOG"
"$P" "$STEPS" \
  'case Left(refusal) => refuted(facts, goal).left.map(_ => refusal)' \
  'case Left(refusal) => Left(refusal)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-no-refutation" >> "$LOG"

echo "################ 3-no-disjunction" >> "$LOG"
"$P" "$STEPS" \
  'case None if logic.destDisj(goal).isDefined =>' \
  'case None if false && logic.destDisj(goal).isDefined =>' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-no-disjunction" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
