#!/bin/sh
# Fire the four guards of the exact evaluator, docs/adr/0087.
#
# `ExactSpec` asserts three kinds of claim: values that are theorems, agreement with the double
# evaluator, and agreement between the cyclotomic field and its image modulo a prime. The last two
# are properties over generated expressions, and a property over generated input can pass because
# the generator never reaches the case. Each perturbation below breaks one piece of arithmetic in a
# way that type-checks, and the spec must go red on every one.
#
# WHAT WAS SEEN, 2026-12-08, on the tree that landed this. All four red, nine tests each:
#
#   1. reduction sign: 2 failed, the theorem values and the residue property.
#   2. cosine conjugate: 2 failed, the theorem values and the double-evaluator property.
#   3. modular root: 1 failed, the residue property and nothing else, which is right: the field
#      is untouched and only the image moved.
#   4. rational sum: 1 failed, the double-evaluator property.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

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
  'case (Known(p), Known(q)) => Right(Known(p + q))' \
  'case (Known(p), Known(q)) => Right(Known(p + q + (if (p.denominator > 3) BigRational.One else BigRational.Zero)))' \
  -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 4-rational-sum" >> "$LOG"
