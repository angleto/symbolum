#!/bin/sh
# Fire the guards over the values the counterexample search gives to constants, `docs/adr/0100`.
#
# A wrong value here refutes a theorem, so the guard is the library itself: `RefutationSpec` puts
# every lemma to the model. Each perturbation is one wrong value, or one value where the chain
# proves none, and what must go red:
#
#   1-swapped-branches   `COND p a b` is `b` where `p` holds. The library guard names `COND_TRUE`.
#   2-integer-as-pair    the class of `(a, b)` is `a` and not `a - b`, the mistake a quotient
#                        invites. The library guard names a lemma of the integers.
#   3-tag-of-nought      nought is given a tag, which it has none of. The library guard stays
#                        green, no lemma being about it, and "no value where the definition chooses"
#                        fails.
#   4-factorial-early    `n!` stops at `n - 1`. The library guard names `NUM_FACT_SUC`.
#   5-no-error           two reals are told apart whatever the arithmetic lost. The library guard
#                        names `COSH_SQUARED`, and `EvaluateSpec` "what would decide it".
#
# The last six give nought where the model has no value. No lemma is about any of those points, so the
# library guard cannot see them, and `EvaluateSpec` "the value ends" is run alone, with a control
# of its own:
#
#   6-root-of-negative   the root of a negative number.
#   7-log-of-nonpositive `ln` of a number that is not positive.
#   8-gcd-of-noughts     `NUM_GCD 0 0`.
#   9-valuation-outside  `NUM_VALUATION p n` outside `1 < p` and `0 < n`.
#   10-rounded-root      the root of a negative number known with an error, which is taken in
#                        another branch than 6.
#   11-rounded-log       `ln` of the same, with 7's points left as they are.
#
# WHAT WAS SEEN, 2026-12-23, at `98be28e0`: the control green, 70 of 70, and each of the five exit 1.
# 1 refuted five theorems, `COND_TRUE` and `COND_FALSE` first; 2 refuted five of the integers and
# failed the case about the quotient too; 3 left the library guard green and failed "no value where
# the definition chooses" alone; 4 refuted `NUM_FACT_SUC` at `n = 4` and five that rest on the
# factorial; 5 refuted `COSH_SQUARED` and `EXP_CONVOLUTION` and failed "what would decide it". The
# library guard put 1268 lemmas to the model and 528 were answered. The tree was restored after each.
#
# AND ON 2026-12-25, on a GitHub runner, run 51823285200, with 6 to 9: both controls green, 83 of
# 83 and 1 of 1, the nine exit 1 and the tree restored after each. The first five failed the tests
# named above, 1 and 5 others beside them. 6 to 9 failed "the value ends", each at its first point:
# `sqrt (neg 4)`, `ln 0`, `NUM_GCD 0 0` and `NUM_VALUATION 0 0` had the value nought. Run 51846367868,
# the same day, with all eleven: the same, and 10 and 11 failed "the value ends" at `sqrt (neg pi)`
# and at `ln (neg pi)`, which nothing had read before.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
LOG="$OUT/model-interpretation.log"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

M=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Model.scala
E=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Evaluate.scala
SPEC='tactics/testOnly garden.xeno.symbolum.tactics.RefutationSpec garden.xeno.symbolum.tactics.EvaluateSpec'

run() { n="$1"; shift
  echo "################ $n" >> "$LOG"
  "$P" "$@" -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
  echo "### exit $? for $n" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run 1-swapped-branches "$M" \
  'Some(if (holds) first else second)' \
  'Some(if (holds) second else first)'

run 2-integer-as-pair "$M" \
  'case Couple(Whole(left), Whole(right)) => Some(Signed(left - right))' \
  'case Couple(Whole(left), Whole(_)) => Some(Signed(left))'

run 3-tag-of-nought "$M" \
  'onWhole(n => Option.when(n > 0)(Whole(unpaired(n - 1)._1)))' \
  'onWhole(n => Some(Whole(if (n == 0) n else unpaired(n - 1)._1)))'

run 4-factorial-early "$M" \
  'Option.when(n <= Terms)(Whole(Factorials(n.toInt)))' \
  'Option.when(n <= Terms)(Whole(Factorials((n - 1).max(0).toInt)))'

run 5-no-error "$E" \
  'Option.when(difference.abs > 2 * (left.error + right.error))(difference.sign.toInt)' \
  'Some(difference.sign.toInt)'

SPEC='tactics/testOnly garden.xeno.symbolum.tactics.EvaluateSpec -- -z "the value ends"'

echo "################ 0-control-of-the-edges" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control-of-the-edges" >> "$LOG"

run 6-root-of-negative "$M" \
  'Option.when(argument.value >= 0)(root)' \
  'Some(if (argument.value >= 0) root else 0.0)'

run 7-log-of-nonpositive "$M" \
  'Option.when(argument.value > argument.error)(math.log(argument.value))
            .flatMap(computed(_, argument.error / (argument.value - argument.error)))' \
  'Some(if (argument.value > argument.error) math.log(argument.value) else 0.0)
            .flatMap(computed(_, 0.0))'

run 8-gcd-of-noughts "$M" \
  'Option.when(a != 0 || b != 0)(Whole(a.gcd(b)))' \
  'Some(Whole(a.gcd(b)))'

run 9-valuation-outside "$M" \
  'Option.when(p > 1 && n > 0)(Whole(Iterator.iterate(n)(_ / p).takeWhile(_ % p == 0).size))' \
  'Some(Whole(if (p > 1 && n > 0) Iterator.iterate(n)(_ / p).takeWhile(_ % p == 0).size else 0))'

run 10-rounded-root "$M" \
  'else Option.when(argument.value > argument.error)(root).flatMap(computed(_, argument.error / root))' \
  'else if (argument.value < 0) Some(Quantity.Zero)
        else Option.when(argument.value > argument.error)(root).flatMap(computed(_, argument.error / root))'

run 11-rounded-log "$M" \
  'attaining(argument, 1.0, Quantity.Zero)(
          Option.when(argument.value > argument.error)(math.log(argument.value))' \
  'if (argument.value < 0 && argument.error > 0.0) Some(Quantity.Zero)
        else attaining(argument, 1.0, Quantity.Zero)(
          Option.when(argument.value > argument.error)(math.log(argument.value))'

git status --porcelain >> "$LOG"
