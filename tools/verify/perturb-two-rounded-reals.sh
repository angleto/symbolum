#!/bin/sh
# Two rounded reals that share one `Double` were read as equal, and refuted a true strict inequality.
#
# `!x:real. sinh x < cosh x` came back with a counterexample at `x = 93.4`, `docs/adr/0100`. Each
# perturbation puts back one part of that. What went red is what was seen on 2026-12-25 at `a2c754ea`,
# the first fourteen in one run on a CI runner, with the control green over the four suites below, 98
# tests. Where a case is said to turn red more tests than it names, the count is of the others. All
# seventeen were seen in one run at `0c3529a3` later that day, the control green, 105 tests: what the
# lines below say, and beside it the tests written since, which join 1, 9, 11 and 14 and no other.
#
#   1-coincidence-is-equality  the comparison as it was, equal wherever the difference is nought.
#                              "refute nothing" in `RefutationSpec`, on `sinh x < cosh x`, and in
#                              `EvaluateSpec` "not read two reals of one value as equal unless both
#                              are exact" and "tell two pairs apart by one component". Three more, on
#                              what is decided: the first three the ninth names.
#   2-every-sum-rounds         no operation can say it was exact. "still refute where both are known
#                              exactly", on `0 < x /\ x <= y ==> inv y < inv x`, and seven more, one
#                              of them the count of exact answers in "call an error nought only where
#                              the value is the real", 27 where it wants 1000.
#   3-remainder-underflows     the remainder of a product is believed at any magnitude, so a tiny
#                              product that rounded says it did not. "call an error nought only
#                              where the value is the real", at a product near `2e-313`.
#   4-pair-needs-both          two pairs apart in one component have no answer where the other is a
#                              coincidence. "tell two pairs apart by one component".
#   5-bound-never-attained     `cos 0`, `exp 0`, `sin 0` and `ln 1` are charged a rounding. "still
#                              refute where both are known exactly", on `1 - x * x / 2 < cos x`. Two
#                              more, on `exp 0 < 1`, which is then not decided and not impossible.
#   6-inherited-underflows     an error too small for a `Double` reads as nought, so a coincidence to
#                              a high power is exactly nought. "refute nothing", on `0 < Power (x +
#                              exp (neg x) - x) 30`, and "keep an error off nought".
#   7-corner-only              the solver's point is asked only at the corner, where a `<=` holds as
#                              an equality of two rounded numbers. "be refuted at the default count,
#                              every one of them" in `RefutationCorpusSpec`, which names three claims
#                              made from `RECALL_PERSIST`.
#   8-power-never-exact        `Power` never says it was exact. "still refute where both are known
#                              exactly", on `1 <= x ==> x < Power x 2`, and "keep an error off
#                              nought", on its control `Power 2 30`. One more, on `Power 2 10 < 1024`,
#                              which is then not decided.
#
# The rest are about what is decided by evaluating it and not sampled, `sinh 94 < cosh 94`:
#
#   9-decided-by-one-reading   the decision as it was, by the reading with the tolerance alone. "not be
#                              called false by a coincidence of two rounded reals", "not be called
#                              impossible, or false at any point", "decide nothing where the two
#                              readings of an assignment differ" and "not call a premise false where
#                              only the reading without the tolerance does" in `RefutationSpec`, and
#                              in `AskSpec` "not be called impossible where the model cannot tell".
#   10-natural-by-one-reading  a closed natural as it was, `COND (sinh 94 < cosh 94) 1 2` read as two.
#                              The first two of those, each on its claims with a `COND` and no other.
#   11-no-answer-is-a-failure  an assignment with no answer is counted as one where a premise failed,
#                              so a count that did not reach every assignment is a decision. The last
#                              four of those five, each on a set called `Contradictory`, and two older
#                              tests: "decide nothing where an assignment could not be evaluated" and
#                              "say when it never got an answer".
#   12-strict-reading-alone    the decision by the reading without the tolerance alone. "not call a
#                              premise false where only the reading without the tolerance does", which
#                              is why both are asked. The other two it turns red are what that costs:
#                              `0 < exp (neg 40)` is then called satisfied, which it is, and the tests
#                              hold that both readings have to say so.
#   13-set-judged-whole        the two readings compared on the set and not on each premise. The same
#                              test, on its second set, where each fails a different premise.
#   14-failed-by-one-reading   a premise false at a point by the tolerance alone is counted there. "not
#                              be called impossible, or false at any point", where a true premise is
#                              said to be false at 2660 points.
#
# And three are about how far a search goes where the tolerance alone has answered:
#
#   15-disputed-premise-uncounted  a point where the readings differ on a premise is counted nowhere.
#                              "draw on, where it answered about a premise", under `0 < exp (x - 700)`,
#                              which is then never asked after 133 points.
#   16-disputed-claim-uncounted  the same for the claim. "draw on, where it answered about the claim",
#                              and "still have asked nothing, where no point is told apart", at 133
#                              points where it wants 2660.
#   17-one-point-drawn-again   a claim with no variable is drawn on like any other. "not be drawn on,
#                              since its first point is every point", at 2660 where it wants 133.
#
# It ends with status 0 whatever was seen: what is read is the log, which says `verdict: red` and the
# tests that failed for each case, and must say `### exit 0` for the control.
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
SPEC="tactics/testOnly $T.RefutationSpec $T.EvaluateSpec $T.RefutationCorpusSpec $T.AskSpec"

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

run 9-decided-by-one-reading "$R" \
  'together(rest, assignment) match {' \
  'evaluate.all(rest, assignment) match {'

run 10-natural-by-one-reading "$R" \
  'agreed(_.value(number, Map.empty).collect { case Model.Whole(value) => value })' \
  'evaluate.value(number, Map.empty).collect { case Model.Whole(value) => value }'

run 11-no-answer-is-a-failure "$R" \
  'case None => search(tail, answered)' \
  'case None => search(tail, answered + 1)'

run 12-strict-reading-alone "$R" \
  'together(rest, assignment) match {' \
  'unbanded.all(rest, assignment) match {'

run 13-set-judged-whole "$R" \
  'together(rest, assignment) match {' \
  'agreed(_.all(rest, assignment)) match {'

run 14-failed-by-one-reading "$R" \
  'val failed = premises.exists(premise => agreed(_.proposition(premise, assignment)).contains(false))' \
  'val failed = premises.exists(premise => evaluate.proposition(premise, assignment).contains(false))'

run 15-disputed-premise-uncounted "$R" \
  'else counted.copy(disputed = walked.disputed + 1)' \
  'else counted'

run 16-disputed-claim-uncounted "$R" \
  'walk(remaining, quota, cap, counted.copy(disputed = walked.disputed + 1), offered + 1, held)' \
  'walk(remaining, quota, cap, counted, offered + 1, held)'

run 17-one-point-drawn-again "$R" \
  'sampled.exists(term => Term.freeVariables(term).nonEmpty)' \
  'sampled.nonEmpty'

git status --porcelain >> "$LOG"
