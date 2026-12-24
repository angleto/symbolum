#!/bin/sh
# Two rounded reals that share one `Double` were read as equal, and refuted a true strict inequality.
#
# `!x:real. sinh x < cosh x` came back with a counterexample at `x = 93.4`, `docs/adr/0100`. Each
# perturbation puts back one part of that, and what must go red:
#
#   1-coincidence-is-equality  the comparison as it was, equal wherever the difference is nought.
#                              "refute nothing" in `RefutationSpec`, on the claims named above, and
#                              the two readings side by side in `EvaluateSpec`.
#   2-every-sum-rounds         no operation can say it was exact. "still refute where both are known
#                              exactly", since `m + 1 < n` is false only where `m + 1` is `n`.
#   3-remainder-underflows     the remainder of a product is believed at any magnitude, so a tiny
#                              product that rounded says it did not. "call an error nought only
#                              where the value is the real".
#   4-pair-needs-both          two pairs apart in one component have no answer where the other is a
#                              coincidence. "tell two pairs apart by one component".
#   5-bound-never-attained     `cos 0`, `exp 0`, `sin 0` and `ln 1` are charged a rounding. "still
#                              refute where both are known exactly", on `1 - x * x / 2 < cos x`.
#   6-inherited-underflows     an error too small for a `Double` reads as nought, so a coincidence to
#                              a high power is exactly nought. "refute nothing", on `0 < Power (...)
#                              30`, and "keep an error off nought".
#   7-corner-only              the solver's point is asked only at the corner, where a `<=` holds as
#                              an equality of two rounded numbers. "be refuted at the default count,
#                              every one of them" in `RefutationCorpusSpec`.
#   8-power-never-exact        `Power` never says it was exact. "still refute where both are known
#                              exactly", on `x < 0 ==> ~(Power x 2 = 1)`, and "keep an error off
#                              nought", on its control.
#
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/two-rounded-reals.log"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

M=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Model.scala
E=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Evaluate.scala
R=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Refutation.scala
T=garden.xeno.symbolum.tactics
SPEC="tactics/testOnly $T.RefutationSpec $T.EvaluateSpec $T.RefutationCorpusSpec"

run() { n="$1"; shift
  echo "################ $n" >> "$LOG"
  "$P" "$@" -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
  echo "### exit $? for $n" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run 1-coincidence-is-equality "$E" \
  '(difference == 0.0 && exact)' \
  '(difference == 0.0 && (exact || !banded))'

run 2-every-sum-rounds "$M" \
  'if (remainder == 0.0) 0.0 else rounding(value)' \
  'if (remainder == 0.0 && value == 0.0) 0.0 else rounding(value)'

run 3-remainder-underflows "$M" \
  'math.pow(2.0, -960)' \
  '0.0'

run 4-pair-needs-both "$E" \
  'case (Some(false), _) | (_, Some(false)) => Some(false)' \
  'case (Some(false), Some(_)) | (Some(_), Some(false)) => Some(false)'

run 5-bound-never-attained "$M" \
  'if (argument.value == at && argument.error == 0.0) Some(value) else elsewhere' \
  'if (argument.value == at && argument.error < 0.0) Some(value) else elsewhere'

run 6-inherited-underflows "$M" \
  'if (moved == 0.0 && arguments.exists(_.error > 0.0)) Double.MinPositiveValue else moved' \
  'if (moved == 0.0 && arguments.exists(_.error < 0.0)) Double.MinPositiveValue else moved'

run 7-corner-only "$R" \
  'Iterator(corner) ++ tabulation.inside(reading).flatMap(point)' \
  'Iterator(corner) ++ tabulation.inside(reading).flatMap(point).filter(_.isEmpty)'

run 8-power-never-exact "$M" \
  'exact(Some(base)).flatMap(go(Quantity.One, _, exponent))' \
  'exact(Some(base)).flatMap(go(Quantity.One, _, exponent)).filter(_.error > 0.0)'

git status --porcelain >> "$LOG"
