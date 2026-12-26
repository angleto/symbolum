#!/bin/sh
# Fire the proofs at weakened hypotheses: the periods of a sequence, `PERIOD_DIFFERENCE` to `LEAST_PERIOD_PRIME_POW` in `Periods`, and the least period of a bit of Rule 30's orbit, `RULE_THIRTY_MAP_BIT_LEAST_PERIOD` in `RuleThirty`.
#
# Each of the first five weakens one published statement's hypothesis, or strengthens its bound, and
# edits the proof only as far as it must to assume the weaker statement, so what goes red is the first
# step that needed what was taken away. The control is the same test in the same tree, and it must be
# green. One test and not the suite, because every test builds the chain that failed again.
#
# The sixth loosens a bound, `e <= j + 2` for `e <= j + 1`. What is left is a theorem and the chain
# builds, so what goes red is `TriangularSpec`, which reads the statement at an orbit that reaches the
# looser bound. It has a control of its own. The seventh loosens the same bound by the start of the
# orbit, `e <= j + 1 + n`, which at `n = 0` is the right one.
#
# WHAT WAS SEEN, 2026-12-25, on a GitHub runner, run 51823285200: both controls green, 1 of 1, each
# of the six exit 1, and the tree restored after each. The first five stop on a chain that does not
# build, 1 in `PERIOD_DIFFERENCE`, 2 in `LEAST_PERIOD_EXISTS`, 3 in `LEAST_PERIOD_DIVIDES`, 4 in
# `LEAST_PERIOD_PRIME_POW`, 5 in `RULE_THIRTY_MAP_BIT_LEAST_PERIOD`, whose bound `LINARITH` no longer
# reaches. 6 built the chain and failed the test, 1 of 1, at `j = 0`. Run 51846367868, the same day,
# with all seven: the same, and 7 built the chain and failed the same test at `j = 0, n = 1`, one
# start past the only one it had read before.
#
# 3 says a second time that `p` is a period where the premise said that no smaller number is, so the
# premise keeps its four parts, and it stops where the minimality is spent: at the instance `0 < g /\
# g < p ==> ~(g is a period)` for `g` the greatest common divisor, with the clause of a period where
# that one was. Until that day the edit put the first three parts in parentheses, which made them
# one, and the run stopped on an index out of bounds before any step had asked. That the statement
# is false without the minimality, and not only this proof stopped, is `PeriodsSpec`'s to show.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

S=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Periods.scala
R=modules/theories/src/main/scala/garden/xeno/symbolum/theories/RuleThirty.scala
TEST='theories/testOnly garden.xeno.symbolum.theories.PeriodsSpec -- -z "no axiom beyond"'
LOG="$OUT/least-periods.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-difference-without-the-period-p" >> "$LOG"
"$P" "$S" '${period(F, "p")} /\\ ${period(F, "(p + q)")} ==>' \
  '${period(F, "(p + q)")} /\\ ${period(F, "(p + q)")} ==>' -- \
  "$P" "$S" 'held <- assumed(s"${period(F, P)} /\\ ${period(F, s"($P + $Q)")}")' \
  'held <- assumed(s"${period(F, s"($P + $Q)")} /\\ ${period(F, s"($P + $Q)")}")' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 1-difference-without-the-period-p" >> "$LOG"

echo "################ 2-no-period-below-zero-included" >> "$LOG"
"$P" "$S" '(!r:num. 0 < r /\\ r < $p ==> ~' '(!r:num. r < $p ==> ~' -- \
  "$P" "$S" 'range <- assumed(s"0 < $R /\\ $R < $Q")
              bounds <- split(range._2)' 'range <- assumed(s"$R < $Q")
              bounds <- split(range._2).map(b => Vector(b(0), b(0)))' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 2-no-period-below-zero-included" >> "$LOG"

echo "################ 3-divides-without-minimality" >> "$LOG"
"$P" "$S" '${least("p")} /\\ ${period(F, "q")} ==> NUM_DIVIDES p q' \
  '0 < p /\\ ${period(F, "p")} /\\ ${period(F, "p")} /\\ ${period(F, "q")} ==> NUM_DIVIDES p q' -- \
  "$P" "$S" 'held <- assumed(s"${least(P)} /\\ ${period(F, Q)}")' \
  'held <- assumed(s"0 < $P /\\ ${period(F, P)} /\\ ${period(F, P)} /\\ ${period(F, Q)}")' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 3-divides-without-minimality" >> "$LOG"

echo "################ 4-prime-power-without-primality" >> "$LOG"
"$P" "$S" 'NUM_PRIME p /\\ ${period(F, "NUM_POW p e")} ==>' 'SUC 0 < p /\\ ${period(F, "NUM_POW p e")} ==>' -- \
  "$P" "$S" 'held <- assumed(s"NUM_PRIME $P /\\ ${period(F, Pow)}")' 'held <- assumed(s"SUC 0 < $P /\\ ${period(F, Pow)}")' -- \
  "$P" "$S" 'above <- at(fact("NUM_PRIME_ABOVE_ONE"), s"NUM_PRIME $P ==> SUC 0 < $P").flatMap(mp(_, parts(0)))' \
  'above <- at(fact("NUM_PRIME_ABOVE_ONE"), s"NUM_PRIME $P ==> SUC 0 < $P").map(_ => parts(0))' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 4-prime-power-without-primality" >> "$LOG"

echo "################ 5-bit-bound-one-lower" >> "$LOG"
"$P" "$R" 'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC $j")' \
  'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", j)' -- \
  "$P" "$R" 's"(i:num) <= SUC $J"' 's"(i:num) <= $J"' -- \
  ./tools/sbt -batch "$TEST" >> "$LOG" 2>&1
echo "### exit $? for 5-bit-bound-one-lower" >> "$LOG"

BOUND='theories/testOnly garden.xeno.symbolum.theories.TriangularSpec -- -z "by the bound on e alone"'

echo "################ 0-control-of-the-bound" >> "$LOG"
./tools/sbt -batch "$BOUND" >> "$LOG" 2>&1
echo "### exit $? for 0-control-of-the-bound" >> "$LOG"

echo "################ 6-bit-bound-one-higher" >> "$LOG"
"$P" "$R" 'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC $j")' \
  'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC (SUC $j)")' -- \
  "$P" "$R" 's"(i:num) <= SUC $J"' 's"(i:num) <= SUC (SUC $J)"' -- \
  ./tools/sbt -batch "$BOUND" >> "$LOG" 2>&1
echo "### exit $? for 6-bit-bound-one-higher" >> "$LOG"

echo "################ 7-bit-bound-growing-with-the-start" >> "$LOG"
"$P" "$R" 'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC $j")' \
  'Periods.leastIsPower(t => bit(j, s"$It $n ($t)"), "2", s"SUC $j + $n")' -- \
  "$P" "$R" 's"(i:num) <= SUC $J"' 's"(i:num) <= SUC $J + $N"' -- \
  ./tools/sbt -batch "$BOUND" >> "$LOG" 2>&1
echo "### exit $? for 7-bit-bound-growing-with-the-start" >> "$LOG"

git status --porcelain >> "$LOG"
