#!/bin/sh
# Fire the guards over the values the counterexample search gives to constants, `docs/adr/0100`.
#
# A wrong value here refutes a theorem, so the guard is the library itself: `RefutationSpec` puts
# every lemma to the model. Each perturbation is one wrong value, or one value where the chain
# proves none, and what must go red:
#
#   1-swapped-branches   `COND p a b` is `b` where `p` holds. The library guard names `COND_TRUE`.
#   2-integer-as-pair    the class of `(a, b)` is `a` and not `a - b`, the mistake a quotient
#                        invites. The library guard names a lemma of the integers.
#   3-tag-of-nought      nought is given a tag, which it has none of. The library guard stays
#                        green, no lemma being about it, and "no value where the definition chooses"
#                        fails.
#   4-factorial-early    `n!` stops at `n - 1`. The library guard names `NUM_FACT_SUC`.
#   5-no-error           two reals are told apart whatever the arithmetic lost. The library guard
#                        names `COSH_SQUARED`, and `EvaluateSpec` "what would decide it".
#
# Not run when it was written, on 2026-12-22: what is said above is what is expected.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/model-interpretation.log"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

M=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Model.scala
E=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Evaluate.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.RefutationSpec garden.xeno.symbolum.tactics.EvaluateSpec'

run() { n="$1"; shift
  echo "################ $n" >> "$LOG"
  "$P" "$@" -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
  echo "### exit $? for $n" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run 1-swapped-branches "$M" \
  'Some(if (holds) first else second)' \
  'Some(if (holds) second else first)'

run 2-integer-as-pair "$M" \
  'case Couple(Whole(left), Whole(right)) => Some(Signed(left - right))' \
  'case Couple(Whole(left), Whole(_)) => Some(Signed(left))'

run 3-tag-of-nought "$M" \
  'onWhole(n => Option.when(n > 0)(Whole(unpaired(n - 1)._1)))' \
  'onWhole(n => Some(Whole(if (n == 0) n else unpaired(n - 1)._1)))'

run 4-factorial-early "$M" \
  'Option.when(n <= Terms)(Whole(Factorials(n.toInt)))' \
  'Option.when(n <= Terms)(Whole(Factorials((n - 1).max(0).toInt)))'

run 5-no-error "$E" \
  'Option.when(difference.abs > 2 * (left.error + right.error))(difference.sign.toInt)' \
  'Some(difference.sign.toInt)'

git status --porcelain >> "$LOG"
