#!/bin/sh
# Fire ActivitySpec at the two defects a register of long-running work can have.
#
# `Activity.Register` prints a status only for a unit open longer than the period, and forgets a
# unit when it ends. Each perturbation removes one of the two and the spec must go red:
#   1-prints-everything: the age test compares with zero, so every open unit is printed at once;
#      "nothing a nanosecond before" and "not render a detail it does not print" must fail.
#   2-never-forgets: a unit that ends leaves its frame behind; "forget a unit once it ends" and
#      "restore the outer unit" must fail.
#
# WHAT WAS SEEN, 2026-12-13, on branch long-run-activity before its first commit: the control 13
# of 13; 1-prints-everything red on exactly the two tests named above, 11 of 13; 2-never-forgets red
# on the two named above and on the heartbeat's end-to-end test, 10 of 13, because the short unit it
# expects silence from never leaves the register. Each failure an assertion, none a compile error.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

SOURCE=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Activity.scala
SPEC='theories/testOnly garden.xeno.symbolum.theories.ActivitySpec'
LOG="$OUT/activity.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-prints-everything" >> "$LOG"
"$P" "$SOURCE" \
  'case Some(started) if now - started >= period =>' \
  'case Some(started) if now - started >= 0L =>' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-prints-everything" >> "$LOG"

echo "################ 2-never-forgets" >> "$LOG"
"$P" "$SOURCE" \
  'if (outer.isEmpty) stacks.remove(thread) else stacks.put(thread, outer)' \
  'if (outer.isEmpty) stacks.putIfAbsent(thread, outer) else stacks.putIfAbsent(thread, outer)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-never-forgets" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
