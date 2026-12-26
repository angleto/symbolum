#!/bin/sh
# Fire the guards of the exact evaluator, docs/adr/0087.
#
# `ExactSpec` asserts three kinds of claim: values that are theorems, agreement with the double
# evaluator, and agreement between the cyclotomic field and its image modulo a prime. The last two
# are properties over generated expressions, and a property over generated input can pass because
# the generator never reaches the case. Each perturbation below breaks one piece of arithmetic in a
# way that type-checks, and the spec must go red on every one.
#
# The first four are of 2026-12-08, with the evaluator. The others came on 2026-12-25 and the day after,
# with the integer remainder sequence and the count of the work. Four of them, 5, 7, 9 and 10, ask about the
# count, which can be wrong while every value is right.
#
# WHAT WAS SEEN, 2026-12-26, on a CI runner, twenty-two tests each. The control was green and the ten red:
#
#   1. reduction sign: 6 failed, the theorem values, the captured and the cheap inverses, the products and
#      sums, the residue property and the pinned counts.
#   2. cosine conjugate: 4 failed, the theorem values, the products and sums, the double-evaluator property
#      and the pinned counts.
#   3. modular root: 1 failed, the residue property and nothing else, which is right: the field is
#      untouched and only the image moved.
#   4. rational sum: 7 failed, each on its own assertion, both properties over generated expressions among
#      them. The command then ended with exit code 255, no summary and the tests after them not run: ScalaTest
#      gave up after "3 failing attempts to read event from server socket". It is not the memory. One of the
#      seven compares numbers of 200 000 bits and its message is 361 323 characters, where a forked run is
#      known to fail past about 64 KB (`perturb-forked-verdict.sh`). A process that dies is red for any
#      reason, so what counts here is the seven failed tests and not the exit code.
#   5. uncounted multiplications: 1 failed, the pinned counts, which are there for this.
#   6. content of the remainder only: 3 failed, the captured inverses, the residue property and the pinned
#      counts.
#   7. an allowance for each term: 5 failed, all of them about the count.
#   8. sign of the constant: 2 failed, the cheap inverses and the residue property.
#   9. a free visit: 5 failed, all of them about the count.
#  10. a free negation: 2 failed, the pinned counts and the test that asks every node type.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

CORE=modules/core/src/main/scala/garden/xeno/symbolum
SPEC='core/testOnly garden.xeno.symbolum.ExactSpec'
LOG="$OUT/exact.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

# 1. The reduction by the cyclotomic polynomial adds where it subtracts, so products of field
# elements land on the wrong element and nothing about the representation looks different.
echo "################ 1-reduction-sign" >> "$LOG"
"$P" "$CORE/Cyclotomic.scala" \
  'rest(i - d + k) -= c * modulus(k)' \
  'rest(i - d + k) += c * modulus(k)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-reduction-sign" >> "$LOG"

# 2. The cosine takes a root and the wrong partner, `w^a + w^(1-a)` for `w^a + w^-a`: still an
# element of the right field, and the wrong one.
echo "################ 2-cosine-conjugate" >> "$LOG"
"$P" "$CORE/Exact.scala" \
  'down <- ar.unityWithin(order, -a, e, up.left)' \
  'down <- ar.unityWithin(order, 1 - a, e, up.left)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-cosine-conjugate" >> "$LOG"

# 3. The modular root of unity is cubed, which is still a root of that order when three is prime
# to it: a different embedding, consistent within the residues and not with the field.
echo "################ 3-modular-root" >> "$LOG"
"$P" "$CORE/Exact.scala" \
  'modPow(BigInt(Math.floorMod(power, order)), modulus)' \
  'modPow(BigInt(Math.floorMod(power * 3, order)), modulus)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-modular-root" >> "$LOG"

# 4. A rational sum off by one when a denominator exceeds three: plain arithmetic, reached only
# by the generated expressions, so it is the double-evaluator property that has to catch it.
echo "################ 4-rational-sum" >> "$LOG"
"$P" "$CORE/BigRational.scala" \
  'p.numerator * d.value + q.numerator * b.value' \
  'p.numerator * d.value + q.numerator * b.value + (if (p.denominator > 3) 1 else 0)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 4-rational-sum" >> "$LOG"

# 5. The remainder sequence multiplies without saying so: no value changes, and an inverse of any cost
# passes for a cheap one. Only what the count itself is asserted to be can see it.
echo "################ 5-uncounted-multiplications" >> "$LOG"
"$P" "$CORE/Cyclotomic.scala" \
  'products(l.value, r) + products(l.value, s) + products(k.value, by) + products(k.value, cofactor)' \
  '0L' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 5-uncounted-multiplications" >> "$LOG"

# 6. One step of the remainder sequence takes the common factor out of the remainder and leaves it in
# the cofactor. Every division still ends in a constant; the inverse is of another element.
echo "################ 6-content-of-the-remainder-only" >> "$LOG"
"$P" "$CORE/Cyclotomic.scala" \
  's <- over(common.value, rest.value._2, r.left)' \
  's <- over(1, rest.value._2, r.left)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 6-content-of-the-remainder-only" >> "$LOG"

# 7. Every term of a sum and every factor of a product is given what the whole expression was given, so
# the limit is back on one operation at a time and thirty dear terms cost thirty times it.
echo "################ 7-an-allowance-for-each-term" >> "$LOG"
"$P" "$CORE/Exact.scala" \
  'b <- at(part, a.left)' \
  'b <- at(part, work)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 7-an-allowance-for-each-term" >> "$LOG"

# 8. The sign of the constant a remainder sequence ends in is dropped: where it is negative the inverse
# comes out negated.
echo "################ 8-sign-of-the-constant" >> "$LOG"
"$P" "$CORE/Cyclotomic.scala" \
  'factor = denominator * constant.signum' \
  'factor = denominator' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 8-sign-of-the-constant" >> "$LOG"

# 9. Going to a node of the expression is free, as it was: a node that finds nothing to compute then
# costs nothing, and an expression that shares its parts has more of them than anything can visit.
echo "################ 9-a-free-visit" >> "$LOG"
"$P" "$CORE/Exact.scala" \
  'counted(e, work)(_.buy(Allowance.Visit)(e)).flatMap(seen => valueOf(e, seen.left))' \
  'valueOf(e, work)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 9-a-free-visit" >> "$LOG"

# 10. One operation, the negation of a field element, is done and not said. Every value is right and the
# count is short by one pass, which is how each charge that was missing here had looked.
echo "################ 10-a-free-negation" >> "$LOG"
"$P" "$CORE/Exact.scala" \
  '_.buy(Allowance.pass(a.coefficients.length))(-a)' \
  '_.buy(0L)(-a)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 10-a-free-negation" >> "$LOG"
