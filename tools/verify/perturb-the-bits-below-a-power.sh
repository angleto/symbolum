#!/bin/sh
# Fire the proofs at weakened statements: agreement modulo `2^t` read as agreement of the bits below
# `t`, `NUM_MOD_POW_BITS` in `Parity`, and Terras' theorem read through it, `TERRAS_PARITIES`.
#
# The kernel checks the two; what this shows is that the bound `j < t` is used, which a green run does
# not. Each perturbation is a run of its own and the control before them must build.
#
# RUN 2026-12-22 against a kept chain, on the tree that introduces the two. The control builds, Parity to
# Decision, ten steps. Then, each stopping the chain at the lemma it is about, and each restored:
#
#   1. `j <= t` in `NUM_MOD_POW_BITS`: the base case, where bit 0 is asked for and agreement modulo 1
#      gives nothing.
#   2. `j <= t` in `TERRAS_PARITIES`: the step that reads `NUM_MOD_POW_BITS` with `j < t` in it.
#
# Case 2 stops on the form of the fact rather than on its falsity. That both statements are false is
# measured elsewhere: `ParitySpec` and `TerrasSpec` evaluate them one bit off and find where.
#
# Run against `tools/warm.sh check` where a server is up, which is what was done and takes a minute a
# case: CHECK='tools/warm.sh check --all' PERTURB=... sh tools/verify/perturb-the-bits-below-a-power.sh
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

SRC=modules/theories/src/main/scala/garden/xeno/symbolum/theories
CHECK=${CHECK:-"./tools/sbt -batch 'theories/testOnly garden.xeno.symbolum.theories.ParitySpec garden.xeno.symbolum.theories.TerrasSpec'"}
LOG="$OUT/the-bits-below-a-power.log"

run() { # name, then the edit: file, find, replace
  name=$1; shift
  echo "################ $name" >> "$LOG"
  "$P" "$@" -- sh -c "$CHECK" >> "$LOG" 2>&1
  echo "### exit $? for $name" >> "$LOG"
}

# The control edits the file too, by a value nobody reads: a kept chain runs only what changed, and a
# control over an untouched tree would run nothing.
run 0-control "$SRC/Parity.scala" 'object Parity {' \
  'object Parity { private[theories] val Touched: Int = 0'
run 1-one-bit-too-many "$SRC/Parity.scala" \
  's"!j:num. j < $t ==> ((${bit("j", x)}) = (${bit("j", y)}))"' \
  's"!j:num. j <= $t ==> ((${bit("j", x)}) = (${bit("j", y)}))"'
run 2-one-parity-too-many "$SRC/Terras.scala" \
  's"!j:num. j < $t ==> ((NUM_MOD ($It $x j) 2 = 1) = (NUM_MOD ($It $y j) 2 = 1))"' \
  's"!j:num. j <= $t ==> ((NUM_MOD ($It $x j) 2 = 1) = (NUM_MOD ($It $y j) 2 = 1))"'

git status --porcelain >> "$LOG"
