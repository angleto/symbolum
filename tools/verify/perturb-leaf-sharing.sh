#!/bin/sh
# A leaf `a = a` that stops being shared makes a proof dearer by what the process met before it: put
# back the table as it was, 8192 atoms under `Conv.refl` and each held for good, and expect `ConvSpec`
# RED on the price of one claim over names met before the bound and after it, 465 inferences against
# 463. Both edits are needed: with the bound alone a collection makes room in the table again, and the
# price moves or does not by when it ran.
#
# Then the three ways the table of weak references could fail at what replaced the bound, and expect
# `LeavesSpec` RED on each: an old entry whose late removal takes the new one, an entry emptied and
# never removed, and two threads each keeping a leaf of its own.
#
# WHAT WAS SEEN, 2026-12-25: at `ff04ab26` the control green, 17 of 17, and the first three red as said.
# The fourth was GREEN: the test left two threads to meet by chance at 4000 atoms, and they did not.
# It holds each of them between the lookup and the insertion now, until the other is there, and at
# `2ae732cd` the control was green and all four were red, each on its own assertion.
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

echo "################ 1-the-bound-put-back" >> "$LOG"
"$P" "$LEAVES" 'final class Leaf(val atom: Term, theorem: Kernel.Thm,' 'final class Leaf(val atom: Term, val theorem: Kernel.Thm,' -- \
  "$P" "$LEAVES" 'if (Option(table.putIfAbsent' 'if (table.size >= 8192 || Option(table.putIfAbsent' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-the-bound-put-back" >> "$LOG"

run "2-a-late-removal-takes-the-new-entry" \
  'table.remove(leaf.atom, leaf)' 'table.remove(leaf.atom)'

run "3-an-emptied-entry-stays" \
  'case Some(leaf: Leaf) => table.remove(leaf.atom, leaf); dropCollected()' 'case Some(_: Leaf) => dropCollected()'

run "4-each-thread-keeps-its-own" \
  '.isEmpty) built else apply(atom)' '.isEmpty) built else built'

git status --porcelain >> "$LOG"
