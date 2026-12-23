#!/bin/sh
# Fire the guards of the counterexample search over functions of the naturals, `docs/adr/0091`.
#
# Five perturbations, each taking back one part of the change, and what must go red:
#
#   1-no-tabulation      the tabulated route is never asked. `RefutationCorpusSpec` must fail on
#                        all six `RECALL_PERSIST` mutations over two functions `num -> real`, and
#                        `RefutationSpec` on "a function false only where two of its values tie".
#   2-no-unfolding       the chain's recurrences are not handed over, so `Sum f k` keeps its
#                        function variable and no frame can be read. `RefutationCorpusSpec` must
#                        fail on the six, every one of which reads a sum.
#   3-no-cases           `max` and `min` are not split into their two cases. `RefutationCorpusSpec`
#                        must fail on `real_mul->max@all`, the one of the six with a `max`.
#   4-divisor-free       a divisor is left free rather than fixed, so a quotient by an unknown is
#                        not linear and its system is declined. `RefutationCorpusSpec` must fail on
#                        `real_mul->div@all` and `real_mul->div@1`.
#   5-unchecked          a solved point is reported without being put to the claim as written.
#                        `RefutationSpec` must fail on "a solved point that the model cannot confirm".
#
# WHAT WAS SEEN, 2026-12-12, on the change that introduced it: the control green, 67 of 67 refuted
# and the library guard at 0 of 1233; each of the five exit 1 and red on what its line above says
# and on nothing else. 1 and 2 left all six `Survived`, at 87 to 118 points; 3 left `max@all`
# alone, 4 the two `div`; 5 failed only the case whose point the model cannot confirm, which is
# also the measurement that the case is not green by accident, since without the route it passes
# too. The tree was restored after each.
#
# WHAT WAS SEEN, 2026-12-23, at `98be28e0`, after the model gained the other developments' constants:
# the control green, 47 of 47, and each of the five exit 1 on what its line above says. 1 left the
# six `Survived` and failed "solved at fixed indices" in `RefutationSpec`; 2 the six; 3 `max@all`
# alone; 4 the two `div`; 5 the unconfirmed point alone.

set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/function-refutation.log"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

R=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Refutation.scala
T=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Tabulation.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.RefutationSpec garden.xeno.symbolum.tactics.RefutationCorpusSpec'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-no-tabulation" >> "$LOG"
"$P" "$R" \
  'walked.found.map(_ -> walked.held).orElse(tabulated(premises, opened, points, walked.held))' \
  'walked.found.map(_ -> walked.held)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-no-tabulation" >> "$LOG"

echo "################ 2-no-unfolding" >> "$LOG"
"$P" "$R" \
  'new Refutation(Evaluate.over(chain), Tabulation.unfoldings(chain))' \
  'new Refutation(Evaluate.over(chain), Vector.empty)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-no-unfolding" >> "$LOG"

echo "################ 3-no-cases" >> "$LOG"
"$P" "$T" \
  '    } yield split(Case(tabulated, Vector.empty), Refutation.Branches)' \
  '    } yield Vector(Case(tabulated, Vector.empty))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-no-cases" >> "$LOG"

echo "################ 4-divisor-free" >> "$LOG"
"$P" "$T" \
  '        walk(left, all(right, fixed))' \
  '        walk(right, walk(left, fixed))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 4-divisor-free" >> "$LOG"

echo "################ 5-unchecked" >> "$LOG"
"$P" "$R" \
  '          evaluate.all(premises, assignment).contains(true) &&' \
  '          true || evaluate.all(premises, assignment).contains(true) &&' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 5-unchecked" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
