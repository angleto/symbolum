#!/bin/sh
# Fire the proof at weakened statements: Lucas' theorem modulo 2, `LUCAS_TWO` in `Parity`.
#
# The kernel checks the theorem; what this shows is that the direction of the inclusion, every index
# of the quantifier and the even entries of the even rows are used, which a green run does not. Each
# perturbation is a run of its own and the control before them must build.
#
# RUN 2026-12-22 against a kept chain, on the tree that introduces the theorem. The control builds,
# Parity to Decision, ten steps. Then, each stopping the chain and each restored:
#
#   1. and 2. at `BITS_HALVES`, which splits the inclusion into bit 0 and the bits of the halves.
#   3. at `CHOOSE_ODD_ROW`, whose cases no longer follow from Pascal's rule modulo 2.
#
# Cases 1 and 2 stop on the form of a fact rather than on the falsity of the theorem. That the first
# is false, and that no single bit is enough, is `ParitySpec`'s, which evaluates the neighbours.
#
# Run against `tools/warm.sh check` where a server is up, which is what was done and takes a minute a
# case: CHECK='tools/warm.sh check' PERTURB=... sh tools/verify/perturb-lucas-two.sh
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

FILE=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Parity.scala
CHECK=${CHECK:-"./tools/sbt -batch 'theories/testOnly garden.xeno.symbolum.theories.ParitySpec'"}
LOG="$OUT/lucas-two.log"

run() { # name, then the edit: find, replace
  name=$1; shift
  echo "################ $name" >> "$LOG"
  "$P" "$FILE" "$@" -- sh -c "$CHECK" >> "$LOG" 2>&1
  echo "### exit $? for $name" >> "$LOG"
}

# The control edits the file too, by a value nobody reads: a kept chain runs only what changed, and a
# control over an untouched tree would run nothing.
run 0-control 'object Parity {' \
  'object Parity { private[theories] val Touched: Int = 0'
run 1-the-inclusion-the-other-way \
  's"!j:num. (${bit("j", m)}) ==> (${bit("j", k)})"' \
  's"!j:num. (${bit("j", k)}) ==> (${bit("j", m)})"'
run 2-the-low-bit-not-asked \
  's"!j:num. (${bit("j", m)}) ==> (${bit("j", k)})"' \
  's"!j:num. 0 < j /\\ (${bit("j", m)}) ==> (${bit("j", k)})"'
run 3-no-even-entries \
  '/\\ ~(${oddChoose(s"2 * $a", s"SUC (2 * $b)")})"' \
  '/\\ (${oddChoose(s"2 * $a", s"SUC (2 * $b)")})"'

git status --porcelain >> "$LOG"
