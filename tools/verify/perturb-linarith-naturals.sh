#!/bin/sh
# Fire LinarithCorpusSpec at the two ways reading track L's declarations over the naturals can lie.
#
# The declarations whose every variable is a natural are read over `num` and put to the tactic
# surface, and only when no ascription in them names another type. Each perturbation removes one:
#   1-over-the-reals: the claims are bound at `real` instead of `num`. `n ≤ 3 ∧ n > 2 ⇒ n = 3` is
#      false over the reals, so it is refused, and "refused only by name" must fail naming it.
#   2-ascriptions-ignored: the check on ascriptions is dropped, so `(2 : ℤ) ^ i` over a natural
#      `i` and `(1 / 2 : ℚ)` are read over `num`; the buckets move and the evaluation document's
#      table must fail.
#
# WHAT WAS SEEN, 2026-12-13, on branch linarith-naturals before its first commit: the control 6 of
# 6. 1-over-the-reals red on "refused only by name", naming lines 228 and 246 (both false over the
# reals), and on the document's table, 4 of 6. 2-ascriptions-ignored red on the document's table
# alone, 5 of 6: line 202 moved to outside the fragment, refused only because it also subtracts,
# and line 595 to unreadable. Each failure an assertion, none a compile error.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

SOURCE=modules/tactics/src/test/scala/garden/xeno/symbolum/tactics/LinarithCorpusSpec.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.LinarithCorpusSpec'
LOG="$OUT/linarith-naturals.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-over-the-reals" >> "$LOG"
"$P" "$SOURCE" \
  'variables.map(name => s"!${names(name)}:num. ").mkString' \
  'variables.map(name => s"!${names(name)}:real. ").mkString' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-over-the-reals" >> "$LOG"

echo "################ 2-ascriptions-ignored" >> "$LOG"
"$P" "$SOURCE" \
  '(groups.map(relationText) :+ goalText).flatMap(ascriptions).filterNot(Naturals.contains)' \
  'Vector.empty[String]' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-ascriptions-ignored" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
