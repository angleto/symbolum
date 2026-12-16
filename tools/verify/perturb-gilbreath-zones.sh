#!/bin/sh
# Fire the proofs of task ec98bc4d at weakened hypotheses: which zones of 0s and 2s of Gilbreath's
# table die out, `GILBREATH_XOR_*` and `GILBREATH_ZONE_*` in `GilbreathZones`.
#
# Each perturbation drops or weakens one hypothesis of one statement, published or a lemma, and
# edits the proof only as far as it must to assume the weaker statement, so what goes red is the
# first step that needed what was taken away. The theorems are checked by the kernel; what this
# shows is that each hypothesis is used, which a green suite does not. The control is the run before
# them, in the same tree, and it must be green. Each perturbation is a run of its own.
#
# WHAT WAS SEEN, 2026-12-15, on the tree that landed this. Control green (GilbreathZonesSpec 6);
# every perturbation red, 0 of 6, each with "the standard chain does not build" naming the step
# below; restores verified, and the tree held only the uncommitted work after.
#
#   1. "expected a proof of the implication's antecedent, found" the period of row k: the zone's
#      place in the hypothesis is taken by the period, and GILBREATH_ZONE_ROWS refuses it.
#   2. "expected an instance of" the period at NUM_POW 2 (SUC m), "found" the entry 2^m along.
#   3. Linarith "searched to the end of its fragment" for 2 * NUM_DIV p 2 + 1 <= 0 + p.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

FILE=modules/theories/src/main/scala/garden/xeno/symbolum/theories/GilbreathZones.scala
SPEC='theories/testOnly garden.xeno.symbolum.theories.GilbreathZonesSpec'
LOG="$OUT/gilbreath-zones.log"

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

# 1. GILBREATH_ZONE_PERIODIC without the zone, the row's entries in {0, 2}: the proof assumes only
#    the period, and the first step that needs the zone, GILBREATH_ZONE_ROWS at row k, is refused.
echo "################ 1-zone-periodic-without-the-zone" >> "$LOG"
"$P" "$FILE" '!k:num. ${zone("k")} /\\ ${periodic(D, "k", power("m"))} ==>' \
  '!k:num. ${periodic(D, "k", power("m"))} ==>' -- \
  "$P" "$FILE" 'held <- assumed(s"${zone(K)} /\\ ${periodic(D, K, Q)}")' 'held <- assumed(periodic(D, K, Q))' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 1-zone-periodic-without-the-zone" >> "$LOG"

# 2. GILBREATH_XOR_PERIODIC at period 2^(m + 1) for 2^m, which GilbreathZonesSpec's reading finds
#    false (a row of smallest period 2^m is alive one row early): the entry 2^m along is no longer
#    the entry, and the specialisation that asks for it is refused.
echo "################ 2-xor-periodic-at-twice-the-period" >> "$LOG"
"$P" "$FILE" '!k:num. ${periodic(Z, "k", power("m"))} ==>' '!k:num. ${periodic(Z, "k", power("(SUC m)"))} ==>' -- \
  "$P" "$FILE" 'held <- assumed(periodic(Z, K, Q))' 'held <- assumed(periodic(Z, K, power(s"(SUC $M)")))' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 2-xor-periodic-at-twice-the-period" >> "$LOG"

# 3. GILBREATH_ROW_ODD at an even period, NUM_MOD p 2 = 0 for = 1: an alternating row has every
#    even period, and the step that writes p as 2 q + 1 is refused by Linarith.
echo "################ 3-row-odd-at-an-even-period" >> "$LOG"
"$P" "$FILE" '"GILBREATH_ROW_ODD" -> s"!f:num->bool. !p:num. NUM_MOD p 2 = 1' '"GILBREATH_ROW_ODD" -> s"!f:num->bool. !p:num. NUM_MOD p 2 = 0' -- \
  "$P" "$FILE" 'held <- assumed(s"NUM_MOD $P 2 = 1 /\\ (!i:num. $F (i + $P) = $F i)")' \
  'held <- assumed(s"NUM_MOD $P 2 = 0 /\\ (!i:num. $F (i + $P) = $F i)")' -- \
  ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 3-row-odd-at-an-even-period" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
