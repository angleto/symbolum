#!/bin/sh
# A leaf `a = a` that stops being shared makes a proof dearer by what the process met before it: put
# back the bound of 8192 atoms under `Conv.refl`, and expect `ConvSpec` RED on the price of one claim
# over names met before the bound and after it, 465 inferences against 463.
#
# Then the three ways the table of weak references could fail at what replaced the bound, and expect
# `LeavesSpec` RED on each: an old entry whose late removal takes the new one, an entry emptied and
# never removed, and two threads each keeping a leaf of its own.
#
# The last is a race and not a certainty: the test has two threads meet at 4000 atoms, and red says
# they met inside the window at least once.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

LEAVES=modules/logic/src/main/scala/garden/xeno/symbolum/logic/Leaves.scala
SPEC='logic/testOnly garden.xeno.symbolum.logic.ConvSpec garden.xeno.symbolum.logic.LeavesSpec'
LOG="$OUT/leaf-sharing.log"

run() { # name, find, replace
  echo "################ $1" >> "$LOG"
  "$P" "$LEAVES" "$2" "$3" -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
  echo "### exit $? for $1" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run "1-the-bound-put-back" \
  'if (Option(table.putIfAbsent' 'if (table.size >= 8192 || Option(table.putIfAbsent'

run "2-a-late-removal-takes-the-new-entry" \
  'table.remove(leaf.atom, leaf)' 'table.remove(leaf.atom)'

run "3-an-emptied-entry-stays" \
  'case Some(leaf: Leaf) => table.remove(leaf.atom, leaf); dropCollected()' 'case Some(_: Leaf) => dropCollected()'

run "4-each-thread-keeps-its-own" \
  '.isEmpty) built else apply(atom)' '.isEmpty) built else built'

git status --porcelain >> "$LOG"
