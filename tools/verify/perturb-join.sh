#!/bin/sh
# Put back, one at a time, the ways in which a document could be joined to others and one of the two
# declarations of a name be lost, or two things under one name be taken for one.
#
# What went red is what was seen on 2026-12-26 on CI runners, all fifteen, with the control green over
# the three suites below, 44 tests. `JoinSpec` counts its cases, and the counts here are its own.
#
#   1-held-is-the-same       a declaration whose name is held is passed over, which is the defect. Six,
#                            380 cases of 1089 for two documents. No `F` with it: the check after the
#                            join refuses them all, and blames the program for it.
#   2-one-space              a type is compared with a constant of its name. Nine, and every case that is
#                            wrong is a correct set of documents refused.
#   3-one-sharing-for-all    one `sharing` stands for every import. Five, the third document nobody
#                            spoke for among them, and in 429 of 1318 cases an accepted `F` that the
#                            lines did not ask for.
#   4-shared-and-unlike      two that are shared are not compared, so one constant has two types. Four,
#                            each refused by the check after the join, as in 1.
#   5-fact-replaced          a fact is replaced by a later one of its name. Seven tests, 13 to 140 cases
#                            wrong in each table.
#   6-nothing-asked-after    the check after the join says nothing. One, which gives it an environment
#                            no join makes: while the comparison is right nothing else can reach it.
#   7-built-on-what-is-out   a document built on one left out goes in. One, "be left out whole, and what
#                            is built on it with it".
#   8-idle-sharing           a `sharing` that shares nothing is accepted. Four: 60, 30 and 249 cases,
#                            and the misspelt name.
#   9-foreign-not-asked      a theorem is reported proved whatever axioms and types it rests on. Two.
#   10-types-not-compared    the same with the types alone not asked. The one of those two about a type.
#   11 to 13                 two domains composed in Scala: a shared name only the second declares is
#                            dropped, two axioms of one name go in, one domain has two. One test each,
#                            of `DomainCompositionSpec`.
#   14-all-but-one           of three documents one line may be missing, as of two. Five: 9 cases of the
#                            table, and in 264 of the 1318 such an `F`.
#   15-count-as-they-come    the documents that are in are counted and not all that are imported. Two:
#                            no table sees it, and 205 of the 1318 have that `F` beside a refusal.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
# Absolute before the `cd` below, so that a relative OUT is read from where the caller stands.
OUT=$(CDPATH= cd -- "$OUT" && pwd)
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

T=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics
JOIN=$T/Environment.scala
CHECKER=$T/Workspace.scala
ELABORATE=$T/Elaborate.scala
DOMAIN=modules/theories/src/main/scala/garden/xeno/symbolum/theories/Domain.scala
N=garden.xeno.symbolum
SUITE="tactics/testOnly $N.tactics.JoinSpec $N.tactics.EnvironmentSpec"
COMPOSED="theories/testOnly $N.theories.DomainCompositionSpec"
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
./tools/sbt -batch "$SUITE" "$COMPOSED" >> "$OUT/perturb.log" 2>&1
# On a line of its own whatever the build left: with its colours on, sbt ends on an escape and no newline.
printf '\n### exit %s for 0-control\n' "$?" >> "$OUT/perturb.log"

# 1. a declaration whose name is held is passed over
run "1-held-is-the-same" "$JOIN" \
  '      case _ =>
        Left(Conflict.Taken(name, made,' \
  '      case _ if met.nonEmpty => Right(Meeting.Same)
      case _ =>
        Left(Conflict.Taken(name, made,' \
  -- ./tools/sbt -batch "$SUITE"

# 2. a name is compared with the names of every space
run "2-one-space" "$JOIN" \
  'made.takes.map(taken => taken -> imported.holders.getOrElse(taken, Vector.empty))' \
  'made.takes.map(taken => taken -> imported.holders.toVector.filter(_._1._2 == taken._2).flatMap(_._2))' \
  -- ./tools/sbt -batch "$SUITE"

# 3. one `sharing` stands for every import
run "3-one-sharing-for-all" "$JOIN" \
  'val unsaid = if (several) silent.nonEmpty else silent.size > 1' \
  'val unsaid = !sharing.says(taken) && !holders.exists(_.said)' \
  -- ./tools/sbt -batch "$SUITE"

# 4. a name shared is not compared
run "4-shared-and-unlike" "$JOIN" \
  'else if (holders.exists(_.made != made)) Left(Conflict.Unlike(taken, holders.map(_.document)))' \
  '' \
  -- ./tools/sbt -batch "$SUITE"

# 5. a fact held already is replaced
run "5-fact-replaced" "$JOIN" \
  'holding(fact).map(Conflict.Fact(fact, _))' 'holding(fact).filter(_ => false).map(Conflict.Fact(fact, _))' \
  -- ./tools/sbt -batch "$SUITE"

# 6. what comes out of the join is not asked whether it has everything
run "6-nothing-asked-after" "$JOIN" \
  'if !holds(wider.theory, made) => Conflict.Lost' 'if false && !holds(wider.theory, made) => Conflict.Lost' \
  -- ./tools/sbt -batch "$SUITE"

# 7. a document built on one left out goes in
run "7-built-on-what-is-out" "$CHECKER" \
  '.map(_.name).filter(out.contains) match' '.map(_.name).filter(_ => false) match' \
  -- ./tools/sbt -batch "$SUITE"

# 8. `sharing` of a name nobody declares twice says nothing
run "8-idle-sharing" "$CHECKER" \
  'if (problems.nonEmpty || clashes.nonEmpty) Vector.empty' 'if (clashes.isEmpty || problems.nonEmpty) Vector.empty' \
  -- ./tools/sbt -batch "$SUITE"

# 9. a theorem is reported proved whatever it rests on
run "9-foreign-not-asked" "$ELABORATE" \
  '(axioms.toVector ++ types).reduceOption' '(axioms.toVector ++ types).take(0).reduceOption' \
  -- ./tools/sbt -batch "$SUITE"

# 10. the types a proof was made with are not compared
run "10-types-not-compared" "$ELABORATE" \
  '(axioms.toVector ++ types).reduceOption' '(axioms.toVector ++ types.filter(_ => false)).reduceOption' \
  -- ./tools/sbt -batch "$SUITE"

# 11. two domains composed lose a name that is said to be shared and is not
run "11-shared-by-one" "$DOMAIN" \
  'right.constants.filterNot(entry => leftConstants.contains(entry._1))' \
  'right.constants.filterNot(entry => shared.contains(entry._1))' \
  -- ./tools/sbt -batch "$COMPOSED"

# 12. two axioms of one name are composed, and one of them is not said
run "12-axioms-of-one-name" "$DOMAIN" \
  'else if (collidingAxioms.nonEmpty)' 'else if (false && collidingAxioms.nonEmpty)' \
  -- ./tools/sbt -batch "$COMPOSED"

# 13. one domain has two axioms of one name, and the theory keeps both and the map one
run "13-one-domain-two-axioms" "$DOMAIN" \
  'if (twice.nonEmpty)' 'if (false && twice.nonEmpty)' \
  -- ./tools/sbt -batch "$COMPOSED"

# 14. three documents need all of the lines but one, as two do
run "14-all-but-one" "$JOIN" \
  'val unsaid = if (several) silent.nonEmpty else silent.size > 1' \
  'val unsaid = silent.size > 1' \
  -- ./tools/sbt -batch "$SUITE"

# 15. the documents that are in are counted, and not those still to come
run "15-count-as-they-come" "$JOIN" \
  'val several = holders.size > 1 || sharing.several(taken)' \
  'val several = holders.size > 1' \
  -- ./tools/sbt -batch "$SUITE"

echo "### all fired" >> "$OUT/perturb.log"
git status --porcelain >> "$OUT/perturb.log"
