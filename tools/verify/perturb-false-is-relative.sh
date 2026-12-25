#!/bin/sh
# Put back a claim called false at a point where the axioms it was to follow from do not hold, or at an
# invented value of a name whose declaration was refused.
#
# The control is the unperturbed suite. The first perturbation asks no axiom, which is the defect as it
# stood; the second asks this document's and forgets the imported ones; the third reads a refused name
# as the variable the parser made of it; the fourth lets an axiom with no value pass as one that holds,
# which is the defect in the form a later change would bring it back. The fifth takes the value of an
# axiom of arithmetic from its `Double`s alone, which do not tell 10^20 + 1 from 10^20; the sixth
# leaves out what a cell of a session was refused. The seventh hands an axiom known to be false back
# to the sampler, which does not say that the claim follows from it; the eighth has a proof in a
# `model` block answered under the axioms it may not rest on. The ninth reads two reals as equal
# wherever they round to one `Double`, so that a false axiom that is not linear holds and a true one
# fails.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
# Absolute before the `cd` below, so that a relative OUT is read from where the caller stands.
OUT=$(CDPATH= cd -- "$OUT" && pwd)
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

ELABORATE=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Elaborate.scala
REFUTATION=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Refutation.scala
EVALUATE=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Evaluate.scala
SUITE='tactics/testOnly garden.xeno.symbolum.tactics.RelativeFalsitySpec'

run() { # name, then perturb.sh args
  n="$1"; shift
  echo "################ $n" >> "$OUT/perturb.log"
  "$P" "$@" >> "$OUT/perturb.log" 2>&1
  echo "### exit $? for $n" >> "$OUT/perturb.log"
}

# 0. THE CONTROL. A red under a perturbation proves nothing unless the same command is green
# without it.
echo "################ 0-control" >> "$OUT/perturb.log"
./tools/sbt -batch "$SUITE" >> "$OUT/perturb.log" 2>&1
# On a line of its own whatever the build left: with its colours on, as on a CI runner, sbt ends on an
# escape and no newline, and a reader looking for `### exit 0` at the start of a line missed it.
printf '\n### exit %s for 0-control\n' "$?" >> "$OUT/perturb.log"

# 1. no axiom is a premise
run "1-no-axiom" "$ELABORATE" \
  'scope.theory.axioms.toVector.filterNot(chain.widest.theory.axioms.contains)' \
  'scope.theory.axioms.toVector.filterNot(_ => true)' \
  -- ./tools/sbt -batch "$SUITE"

# 2. the axioms of an imported document are not premises
run "2-no-imported-axiom" "$ELABORATE" \
  'scope.theory.axioms.toVector.filterNot(chain.widest.theory.axioms.contains)' \
  'scope.theory.axioms.toVector.filterNot(a => chain.widest.theory.axioms.contains(a) || imported.facts.values.exists(_.theorem.conclusion == a))' \
  -- ./tools/sbt -batch "$SUITE"

# 3. a refused name is a variable, and is refuted at a value of it
run "3-refused-name-is-a-variable" "$ELABORATE" \
  'if (misread.nonEmpty) Refuted' 'if (misread.size > 1000) Refuted' \
  -- ./tools/sbt -batch "$SUITE"

# 4. an axiom with no value does not hold the answer back
run "4-no-value-is-true" "$ELABORATE" \
  'case _ if unvalued.nonEmpty => Refuted' 'case _ if unvalued.size > 1000 => Refuted' \
  -- ./tools/sbt -batch "$SUITE"

# 5. an axiom of arithmetic has the value its Doubles give it
run "5-value-of-the-doubles" "$REFUTATION" \
  '      constraint(closed)' '      Option.empty[Vector[Vector[LinearFact]]]' \
  -- ./tools/sbt -batch "$SUITE"

# 6. a session does not say what its cells were refused
run "6-session-forgets-a-refusal" "$ELABORATE" \
  '.importing(imported).misses(missing)' '.importing(imported)' \
  -- ./tools/sbt -batch "$SUITE"

# 7. an axiom known to be false is a premise of the search again, and the search answers
run "7-false-axiom-is-sampled" "$ELABORATE" \
  'case _ if failing.nonEmpty => Refuted(Refuted.Contradictory, Remedy.failing(failing))' \
  'case _ if failing.nonEmpty =>
            val sampled = refutation.counterexample(facts ++ believed.collect { case (axiom, Some(false)) => axiom }, goal)
            Refuted(Refuted.kind(sampled), Remedy.of(sampled))' \
  -- ./tools/sbt -batch "$SUITE"

# 8. the axioms of the domain are premises of a model of it
run "8-model-under-the-axioms" "$ELABORATE" \
  '.filterNot(barred.contains)' '' \
  -- ./tools/sbt -batch "$SUITE"

# 9. two reals that round to one Double are equal, with the tolerance and without it
run "9-one-double-is-equality" "$EVALUATE" \
  '(difference == 0.0 && exact)' '(difference == 0.0 && (exact || !banded))' \
  -- ./tools/sbt -batch "$SUITE"

echo "### all fired" >> "$OUT/perturb.log"
git status --porcelain >> "$OUT/perturb.log"
