#!/bin/sh
# Fire the guards of the exact evaluator, docs/adr/0087.
#
# `ExactSpec` asserts three kinds of claim: values that are theorems, agreement with the double
# evaluator, and agreement between the cyclotomic field and its image modulo a prime. The last two
# are properties over generated expressions, and a property over generated input can pass because
# the generator never reaches the case. Each perturbation below breaks one piece of arithmetic in a
# way that type-checks, and the spec must go red on every one.
#
# WHAT WAS SEEN, 2026-12-08, on the tree that landed this, of the first four. All red, nine tests each:
#
#   1. reduction sign: 2 failed, the theorem values and the residue property.
#   2. cosine conjugate: 2 failed, the theorem values and the double-evaluator property.
#   3. modular root: 1 failed, the residue property and nothing else, which is right: the field
#      is untouched and only the image moved.
#   4. rational sum: 1 failed, the double-evaluator property.
#
# The last two came on 2026-12-25, with the integer remainder sequence and the estimate of an
# inverse. All six were fired that day at 15cd50a9 on a CI runner, twelve tests each, the control
# green and the six red:
#
#   1. reduction sign: 4 failed, the theorem values, the captured inverses, the residue property and
#      the estimates' property.
#   2. cosine conjugate: 3 failed, the theorem values, the captured inverses and the double-evaluator
#      property.
#   3. modular root: 1 failed, the residue property.
#   4. rational sum: 1 failed, the double-evaluator property.
#   5. inverse estimate: 2 failed, the estimates' property and the refusal of an inverse, which took
#      eight seconds to fail because the inverse was computed.
#   6. content of the remainder only: 3 failed, the captured inverses, the residue property and the
#      estimates' property.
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
  'work(i - d + k) = work(i - d + k) - c * BigRational(modulus(k))' \
  'work(i - d + k) = work(i - d + k) + c * BigRational(modulus(k))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-reduction-sign" >> "$LOG"

# 2. The cosine takes a root and the wrong partner, `w^a + w^(1-a)` for `w^a + w^-a`: still an
# element of the right field, and the wrong one.
echo "################ 2-cosine-conjugate" >> "$LOG"
"$P" "$CORE/Exact.scala" \
  'down <- ar.unity(order.toInt, -a, e)' \
  'down <- ar.unity(order.toInt, 1 - a, e)' \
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
"$P" "$CORE/Exact.scala" \
  'sized(Known(p + q), Cyclotomic.sumBits' \
  'sized(Known(p + q + (if (p.denominator > 3) BigRational.One else BigRational.Zero)), Cyclotomic.sumBits' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 4-rational-sum" >> "$LOG"

# 5. The estimate of an inverse forgets the degree, so it reads as a product of the operand with
# itself: nothing about any value changes, and what no longer holds is that the limit is asked about
# the size the inverse will have. Only the estimates' own property and the refusals can see it.
echo "################ 5-inverse-estimate" >> "$LOG"
"$P" "$CORE/Cyclotomic.scala" \
  'a.denominator.bitLength + d * a.weight.bitLength' \
  'a.denominator.bitLength + 2 * a.weight.bitLength' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 5-inverse-estimate" >> "$LOG"

# 6. One step of the remainder sequence takes the common factor out of the remainder and leaves it in
# the cofactor. Every division still ends in a constant; the inverse is of another element.
echo "################ 6-content-of-the-remainder-only" >> "$LOG"
"$P" "$CORE/Cyclotomic.scala" \
  'step(r1, s1, r.map(_ / content), s.map(_ / content))' \
  'step(r1, s1, r.map(_ / content), s)' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 6-content-of-the-remainder-only" >> "$LOG"
