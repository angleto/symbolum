#!/bin/sh
# Fire the proofs at weakened hypotheses: that `x^n - 1` is squarefree over GF(2) for odd `n` and not for even `n`, `GF2_X_POW_SQUAREFREE` and `GF2_X_POW_NOT_SQUAREFREE` in `BinaryPolynomial`, and the sum of GF(2) both rest on.
#
# The first two perturbations drop one hypothesis of one published statement, and edit the proof only
# as far as it must to assume the weaker statement, so what goes red is the first step that needed
# what was taken away. The third changes a definition, the sum in the field, from `1 + 1 = 0` to
# `1 + 1 = 1`. The theorems are checked by the kernel; what this shows is that each hypothesis is
# used, which a green suite does not. The control is the run before them, in the same tree, and it
# must be green. Each weakened statement is false, which `BinaryPolynomialSpec` reads for the first
# two on the same shapes.
#
# One test of the suite is run and not the whole of it, because every test rebuilds a chain that
# does not build and says the same refusal again.
#
# WHAT WAS SEEN, 2026-12-22, over 03d6811c. Control green (1 of 1); every perturbation red (0 of 1),
# each with "the standard chain does not build" naming the step below; the sources were unchanged
# after. A red run spent four to six minutes in the test.
#
#   1. GF2_X_POW_SQUAREFREE at every n: refused in GF2_X_POW_SQUAREFREE where the coefficient of x^n
#      is asked to be an odd one, "the propositional skeleton ... fails at" n even.
#   2. GF2_X_POW_NOT_SQUAREFREE at every n: refused in GF2_X_POW_NOT_SQUAREFREE where n is asked to be
#      twice its half, "no non-negative combination of the hypotheses gives" n <= n / 2 + n / 2. The
#      premise left in is `0 <= n` and not `T`: with `T` the run was red too, but because the linear
#      step cannot read `T` as a comparison, which would be red whether or not the evenness is used.
#      This one was run apart from the other three, after that repair.
#   3. The sum of GF(2) with 1 + 1 = 1: refused in SUM_ADD, that the sum of f + g is the sum of the
#      sums, where both sums below are true and the skeleton fails.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

T=modules/theories/src/main/scala/garden/xeno/symbolum/theories/BinaryPolynomial.scala
SPEC='theories/testOnly garden.xeno.symbolum.theories.BinaryPolynomialSpec -- -z assumed'
LOG="$OUT/odd-exponent.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-squarefree-at-every-exponent" >> "$LOG"
"$P" "$T" '"GF2_X_POW_SQUAREFREE" -> s"!n:num. ${odd("n")} ==>' '"GF2_X_POW_SQUAREFREE" -> s"!n:num. T ==>' -- \
  "$P" "$T" 'given_(odd(m)) { isOdd =>
        val f = cyclic(m)' 'given_("T") { isOdd =>
        val f = cyclic(m)' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-squarefree-at-every-exponent" >> "$LOG"

echo "################ 2-not-squarefree-at-every-exponent" >> "$LOG"
"$P" "$T" '"GF2_X_POW_NOT_SQUAREFREE" -> s"!n:num. ~(${odd("n")}) ==>' '"GF2_X_POW_NOT_SQUAREFREE" -> s"!n:num. (0:num) <= n ==>' -- \
  "$P" "$T" 'given_(s"~(${odd(m)})") { isEven =>' 'given_(s"(0:num) <= $m") { isEven =>' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-not-squarefree-at-every-exponent" >> "$LOG"

echo "################ 3-one-and-one-is-one" >> "$LOG"
"$P" "$T" '"GF2_SUM_SUC" -> s"!f:num->bool. !n:num. GF2_SUM f (SUC n) = ${xor("GF2_SUM f n", "f n")}"' \
  '"GF2_SUM_SUC" -> s"!f:num->bool. !n:num. GF2_SUM f (SUC n) = (GF2_SUM f n \\/ f n)"' -- \
  "$P" "$T" '~(v = (f:num->bool) i)' 'v \\/ (f:num->bool) i' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-one-and-one-is-one" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
