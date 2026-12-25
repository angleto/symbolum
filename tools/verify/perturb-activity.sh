#!/bin/sh
# Fire ActivitySpec at the two defects a register of long-running work can have.
#
# `Activity.Register` prints a status only for a unit open longer than the period, and forgets a
# unit when it ends. Each perturbation removes one of the two and the spec must go red:
#   1-prints-everything: the age test compares with zero, so every open unit is printed at once;
#      "nothing a nanosecond before" and "not render a detail it does not print" must fail.
#   2-never-forgets: a unit that ends leaves its frame behind; "forget a unit once it ends" and
#      "restore the outer unit" must fail.
#   3-runs-never-continue: every outermost unit starts a run of its own, so a loop of short units
#      is never older than its current unit; "name a run of short units" and "carry a run across a
#      pause of the gap" must fail.
#
# WHAT WAS SEEN, 2026-12-13. Before the runs: the control 13 of 13; 1-prints-everything red on
# the two tests named above; 2-never-forgets red on those two and the heartbeat's end-to-end test.
# With the runs, on branch activity-runs before its commit: the control 15 of 15;
# 1-prints-everything red on 4 (its two, and both run tests); 3-runs-never-continue red on exactly
# its two; 2-never-forgets red on 5 (its two, the end-to-end test, both run tests). Each failure an
# assertion, none a compile error.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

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

echo "################ 3-runs-never-continue" >> "$LOG"
"$P" "$SOURCE" \
  '.filter(last => last.frames.nonEmpty || frame.started - last.run.lastEnded <= Gap)' \
  '.filter(last => last.frames.nonEmpty)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-runs-never-continue" >> "$LOG"

echo "################ 2-never-forgets" >> "$LOG"
"$P" "$SOURCE" \
  'copy(tracks = tracks.updated(thread, Track(run, outer)))' \
  'copy(tracks = tracks.updated(thread, Track(run, track.frames)))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-never-forgets" >> "$LOG"

echo "################ 4-never-let-go" >> "$LOG"
"$P" "$SOURCE" \
  'if (!register.letGo()) looked(if (printedNow) now else printed)' \
  'looked(if (printedNow) now else printed)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 4-never-let-go" >> "$LOG"

echo "################ 5-check-then-end" >> "$LOG"
"$P" "$SOURCE" \
  '!held.updateAndGet(_.rested(now)).looking' \
  '{ val end = !held.get.rested(now).looking; if (end) unwatched(); end }' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 5-check-then-end" >> "$LOG"

echo "################ 6-look-then-record" >> "$LOG"
"$P" "$SOURCE" \
  'val before = held.getAndUpdate(_.opened(thread, frame))' \
  'val before = held.get; held.updateAndGet(_.opened(thread, frame))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 6-look-then-record" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
