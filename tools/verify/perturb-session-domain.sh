#!/bin/sh
# Put back a session that holds the axioms of a document it imported as facts and not in its theory, so
# that a claim that follows from them is called false and two documents declaring one name prove F.
#
# The control is the unperturbed suites. The first perturbation makes only an import's definitions and
# compares what it declares with nothing, which is the defect as it stood; the second declares its types and constants and forgets its axioms, which is
# the defect in the form a partial repair would leave; the third has the axioms in the theory and not in
# the vocabulary a price and `settle` read, so that a session prices them unlike a document. The fourth
# reads and checks again a document the session holds, so that one edited in between brings an axiom the
# theory does not hold. The fifth ignores what an import says is shared; the sixth leaves the first
# document of a refused import in the session.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
# Absolute before the `cd` below, so that a relative OUT is read from where the caller stands.
OUT=$(CDPATH= cd -- "$OUT" && pwd)
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

SESSION=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Session.scala
SUITE='tactics/testOnly garden.xeno.symbolum.tactics.SessionDomainSpec garden.xeno.symbolum.tactics.RelativeFalsitySpec'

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

# 1. an import makes its definitions and nothing of its domain, and no clash of the domain is looked for
run "1-definitions-alone" "$SESSION" \
  'definitions <- Workspace.composed(state.imported.definitions, done, 1, shared).left.map(clash =>
          refused(clash.problem.reason, clash.problem.next.getOrElse("rename it in one of them")))' \
  'definitions <- Right(Workspace.offered(done, 1).filter(_.made.participle == "defined"))' \
  -- ./tools/sbt -batch "$SUITE"

# 2. the axioms are the only part left out
run "2-axioms-not-asserted" "$SESSION" \
  'made <- definitions.foldLeft[Either[Outcome, State]]' \
  'made <- definitions.filter(_.made.participle != "asserted").foldLeft[Either[Outcome, State]]' \
  -- ./tools/sbt -batch "$SUITE"

# 3. the theory holds the domain and the session does not say that it is one
run "3-domain-not-kept" "$SESSION" \
  'datatypes = scope.datatypes, domain = scope.domain)' 'datatypes = scope.datatypes)' \
  -- ./tools/sbt -batch "$SUITE"

# 4. a document the session holds is read and checked again
run "4-read-again" "$SESSION" \
  '.check(Vector(name), state.taken)' '.check(Vector(name))' \
  -- ./tools/sbt -batch "$SUITE"

# 5. `sharing` is read and not used
run "5-sharing-ignored" "$SESSION" \
  'case Command.Import(name, sharing) => importing(state, name, sharing)' \
  'case Command.Import(name, _) => importing(state, name, Vector.empty)' \
  -- ./tools/sbt -batch "$SUITE"

# 6. a refused import leaves its first document behind
run "6-half-an-import" "$SESSION" \
  'case Left(refused) => (refused, state)' \
  'case Left(refused) => (refused, taking(state, fresh.head, Set.empty).getOrElse(state))' \
  -- ./tools/sbt -batch "$SUITE"

echo "### all fired" >> "$OUT/perturb.log"
git status --porcelain >> "$OUT/perturb.log"
