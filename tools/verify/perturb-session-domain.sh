#!/bin/sh
# Put back a session that holds the axioms of a document it imported as facts and not in its theory, so
# that a claim that follows from them is called false and two documents declaring one name prove F.
#
# What went red is what was seen on 2026-12-25, all ten in one run on a CI runner, with the control
# green over the two suites below, 54 tests. The two sessions of `RelativeFalsitySpec` are "not be
# called false where they contradict each other" and "be told which axiom it follows from where one is
# false", over the axioms of a document the session imported. Its documents are red too in 1 and 2,
# since a document and a session take an import by one function, `Environment.join`.
#
#   1-definitions-alone     an import makes its definitions and nothing of its domain, and what it
#                           declares is compared with nothing. Sixteen, the two sessions among them and
#                           "not both enter a session, where their axioms would prove F". F itself is not
#                           proved: a theorem is asked at the end whether its axioms are the theory's.
#   2-axioms-not-asserted   the types and constants are declared and the axioms forgotten, which is
#                           where a partial repair would leave it. Thirteen, the two sessions among them
#                           and "price a theorem as a document that imports it does".
#   3-domain-not-kept       the theory holds the axioms, and the vocabulary a price and `settle` read
#                           does not. Seven, the two sessions among them, red here for the axiom's name,
#                           which the reason then does not give, and not for a `false:`.
#   4-read-again            a document the session holds is read and checked again. "not bring other
#                           axioms in through a later import", on a document edited in between.
#   5-sharing-ignored       `sharing` is read and not used. "enter it where the import says the name is
#                           one" and "be shared again by a session that imports a document sharing it".
#   6-half-an-import        a refused import leaves its first document in the session. The second of
#                           those two, which is the one whose refusal comes after a document was taken.
#   7 to 10                 a session taken back keeps the theory, the domain, the facts or the documents
#                           of what it is taken back from. "be gone from a session taken back to before
#                           it", each of the four.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
# Absolute before the `cd` below, so that a relative OUT is read from where the caller stands.
OUT=$(CDPATH= cd -- "$OUT" && pwd)
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

T=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics
SESSION=$T/Session.scala
JOIN=$T/Environment.scala
SUITE='tactics/testOnly garden.xeno.symbolum.tactics.SessionDomainSpec garden.xeno.symbolum.tactics.RelativeFalsitySpec'

# The perturbations to run, by their numbers, so that they can be divided: all of them unless given.
ONLY=${ONLY:-}

run() { # name, then perturb.sh args
  n="$1"; shift
  case " ${ONLY:-${n%%-*}} " in *" ${n%%-*} "*) ;; *) return 0 ;; esac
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
run "1-definitions-alone" "$JOIN" \
  'entry.made.map(made => (entry.name, made, meet(done.name, entry.name, made, sharing)))' \
  'entry.made.filter(_.participle == "defined").map(made => (entry.name, made, meet(done.name, entry.name, made, sharing)))' \
  -- ./tools/sbt -batch "$SUITE"

# 2. the axioms are the only part left out, and the check that would say so with them
run "2-axioms-not-asserted" "$JOIN" \
  'entry.made.map(made => (entry.name, made, meet(done.name, entry.name, made, sharing)))' \
  'entry.made.filter(_.participle != "asserted").map(made => (entry.name, made, meet(done.name, entry.name, made, sharing)))' \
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
  'case Left(refused) => (refused, state.environment.join(elaborate, fresh.head, Environment.Sharing.nothing).fold(_ => state, one => state.widened(one.scope).extended(imported = one.imported)))' \
  -- ./tools/sbt -batch "$SUITE"

# 7 to 10. a session taken back keeps one thing of what it is taken back from
back() { # name, the argument of `extended` that is kept
  run "$1" "$SESSION" \
    'new Session(base, entries.take(count.max(0)), surface)' \
    "new Session(base, entries.take(count.max(0)).map(entry => entry.copy(state = entry.state.extended($2))), surface)" \
    -- ./tools/sbt -batch "$SUITE"
}
back "7-back-with-the-theory" 'theory = state.theory'
back "8-back-with-the-domain" 'domain = state.domain'
back "9-back-with-the-facts" 'named = state.named, imported = state.imported'
back "10-back-with-the-documents" 'taken = state.taken'

echo "### all fired" >> "$OUT/perturb.log"
git status --porcelain >> "$OUT/perturb.log"
