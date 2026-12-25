#!/bin/sh
# Fire the guards of the refutation search's budget, scales and naturals, `docs/adr/0090`.
#
# Eight perturbations, each putting back one defect the change removed, and what must go red:
#
#   1-offered-budget     the search stops after the points it was offered, as before 2026-12-11.
#                        `RefutationCorpusSpec` must fail on the mutations whose premises hold
#                        rarely, the `NUM_DIVISION_UNIQUE` family first.
#   2-no-wide            no wide point is ever drawn. `RefutationCorpusSpec` must fail on the six
#                        false only past seven, and `RefutationSpec` on "the wide scale".
#   3-banded-witness     a found point is not checked without the tolerance. `RefutationSpec`'s
#                        library guard must name `EXP_POSITIVE` among the theorems refuted.
#   4-no-naturals        no comparison between naturals is read into the system. `RefutationSpec`
#                        must fail on "decided contradictory".
#   5-fraction-accepted  a relaxation's point that gives a natural a fraction is reported.
#                        `RefutationSpec` must fail on "a fraction".
#   6-ties-stop          the ties stop with the first points. `RefutationCorpusSpec` must fail on
#                        `NUM_DIVISION_UNIQUE NUM_MUL->NUM_POW@0`.
#   7-underflow-is-zero  an exponential that underflows is nought. `RefutationSpec` must fail on
#                        "have no value where its argument is not known to a unit".
#   8-no-truncation      a truncated difference is not read into the system. `RefutationSpec` must
#                        fail on "a truncated difference".
#
# WHAT WAS SEEN, 2026-12-11, on the change that introduced it: the control green, and each of the
# seven red, naming what its line above says; 8 was added the same night, below. 1 also fails `RefutationSpec`'s count of 2660 points
# offered where the premises never held (760), and 2 the counts of points offered, which include
# the wide third. With 3 alone, `EXP_INJECTIVE` and `EXP_POSITIVE` at `x = -35`; `RefutationCorpusSpec`'s
# true claim about `cos` stays green under 3, since the default search never draws its point. 4
# fails four tests in `RefutationSpec` and none in the corpus. 7 ran on its own, the first six
# together, and 8 on its own after it was added, red on "a truncated difference" alone. The tree
# read as the change left it after each.
#
# 2026-12-12: 5 had stopped applying, and the perturbation tool refused it with exit 2 rather than
# run unperturbed. The truncation change of the same night moved the fraction test out of a guard
# on a `case` and into `integral`, which `points.find` asks of every branch's point, so 5 now
# makes `integral` true of every point. Rerun on its own with 8 beside it as a control: 5 red on
# "a fraction" alone, `RefutationSpec` 40 of 41, the corpus green; 8 red on "a truncated
# difference" alone, as before; the tree read as the change left it after each.
#
# WHAT WAS SEEN, 2026-12-23, at `98be28e0`, after the model gained the other developments' constants:
# the control green, 47 of 47, and each of the eight exit 1 on what its line above says. 1 and 2 fail
# the counts of points too, as before. 3 names `EXP_INJECTIVE` beside `EXP_POSITIVE`, 4 fails five
# tests of `RefutationSpec` and none of the corpus, 5 and 8 one each, 7 names `EXP_POSITIVE` alone.
#
# 2026-12-25: 7 was found green. Two reals that round to one `Double` refute nothing since the day
# before, and the nought it answers with carries the least `Double` as its error, so `0 < exp x` is
# not called false there and the library guard has nothing to name. What still rests on the line is an
# argument whose own error is large, where that least `Double` is no bound, and the claim now in
# `RefutationSpec` is one. Seen at `0c3529a3` on a CI runner: the control green, 62 of 62, 7 red on
# that claim alone, and the other seven red on what their lines above say; 6 is red as well on "draw
# on, where it answered about a premise", whose point is a tie past the thirty-third.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/refutation-scale.log"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

R=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Refutation.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.RefutationSpec garden.xeno.symbolum.tactics.RefutationCorpusSpec'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-offered-budget" >> "$LOG"
"$P" "$R" \
  'if (!answered(first)) first' \
  'if (true) first' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-offered-budget" >> "$LOG"

echo "################ 2-no-wide" >> "$LOG"
"$P" "$R" \
  'walk(wide, share, share * (if (answered(close)) Refutation.Draws else 1), close)' \
  'close' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-no-wide" >> "$LOG"

echo "################ 3-banded-witness" >> "$LOG"
"$P" "$R" \
  'case Some(true) if !confirmed(assignment) =>' \
  'case Some(true) if false =>' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-banded-witness" >> "$LOG"

echo "################ 4-no-naturals" >> "$LOG"
"$P" "$R" \
  '      .orElse(natural(premise))' \
  '      .orElse(None)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 4-no-naturals" >> "$LOG"

echo "################ 5-fraction-accepted" >> "$LOG"
"$P" "$R" \
  'naturals.forall(atom => point.get(atom).forall(_.denominator == 1))' \
  'naturals.forall(atom => true || point.get(atom).forall(_.denominator == 1))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 5-fraction-accepted" >> "$LOG"

echo "################ 6-ties-stop" >> "$LOG"
"$P" "$R" \
  'if (tying.nonEmpty && step < combinations(tying)) point ++ tie(tying, step) else point' \
  'point' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 6-ties-stop" >> "$LOG"

M=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Model.scala

echo "################ 7-underflow-is-zero" >> "$LOG"
"$P" "$M" \
  'Option.when(power != 0.0)(power).flatMap(computed(_, power * math.expm1(argument.error)))' \
  'Some(power).flatMap(computed(_, power * math.expm1(argument.error)))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 7-underflow-is-zero" >> "$LOG"

echo "################ 8-no-truncation" >> "$LOG"
"$P" "$R" \
  'case truncated @ App(App(Const(Peano.Subtraction, _), left), right) =>' \
  'case truncated @ App(App(Const("no truncation", _), left), right) =>' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 8-no-truncation" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
