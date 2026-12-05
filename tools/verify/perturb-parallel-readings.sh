#!/bin/sh
# Measure that the two guards over the corpus's parallel readings go red at the defects they name:
# a reading that depends on the thread that took it, and a thread count that is not refused.
#
# 0. The control: `ParallelSpec` and `ReadingsSpec` green.
# 1. A reading that depends on its thread: `Propose.readings` drops every reading taken on a pool
#    thread, which is what a reading sharing state across threads looks like at its worst. The
#    sequential pass is untouched, so `ReadingsSpec`'s comparison should go red naming the claims,
#    and its check that the sample was read should stay green, since that one reads the
#    sequential pass.
# 2. A thread count read as a default: `Parallel.threadsFrom` takes one thread where it should
#    refuse. `ParallelSpec`'s refusal test should go red on the first value it tries.
# 3. The control for the next one: the build evaluated once with `SYMBOLUM_THREADS` unset, then
#    `ParallelSpec` run with it set to 5. Green, the property reaching the fork as 5.
# 4. The variable served from sbt's cache: the build's option written back as the plain append it
#    was until 2026-12-04, evaluated unset and then run set to 5, as in 3. `ParallelSpec`'s test
#    that the fork received the variable should go red, the property missing.
#
# Read by its log and not by its `### exit` lines: under sbt 2.0.9 `testOnly` can report success
# over a failed suite, and the summaries ScalaTest prints are what say which test went red.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

PROPOSE=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Propose.scala
PARALLEL=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Parallel.scala
LOG="$OUT/parallel-readings.log"
SUITES='tactics/testOnly garden.xeno.symbolum.tactics.ParallelSpec garden.xeno.symbolum.tactics.ReadingsSpec'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SUITES" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-a-reading-that-depends-on-its-thread" >> "$LOG"
"$P" "$PROPOSE" '      val reading = novelty.of(claim).toOption' \
  '      val reading = novelty.of(claim).toOption.filterNot(_ => Thread.currentThread.getName.startsWith("symbolum-parallel"))' -- \
  ./tools/sbt -batch "$SUITES" >> "$LOG" 2>&1
echo "### exit $? for 1-a-reading-that-depends-on-its-thread" >> "$LOG"

echo "################ 2-a-thread-count-read-as-a-default" >> "$LOG"
"$P" "$PARALLEL" 'text.trim.toIntOption.filter(_ > 0).getOrElse(' \
  'text.trim.toIntOption.filter(_ > 0).orElse(Some(1)).getOrElse(' -- \
  ./tools/sbt -batch "$SUITES" >> "$LOG" 2>&1
echo "### exit $? for 2-a-thread-count-read-as-a-default" >> "$LOG"

BUILD=build.sbt
PARALLEL_ONLY='tactics/testOnly garden.xeno.symbolum.tactics.ParallelSpec'
UNSET_THEN_SET="env -u SYMBOLUM_THREADS ./tools/sbt -batch 'show tactics/Test/javaOptions' && SYMBOLUM_THREADS=5 ./tools/sbt -batch '$PARALLEL_ONLY'"

echo "################ 3-control-the-variable-reaches-the-fork" >> "$LOG"
sh -c "$UNSET_THEN_SET" >> "$LOG" 2>&1
echo "### exit $? for 3-control-the-variable-reaches-the-fork" >> "$LOG"

echo "################ 4-the-variable-served-from-the-cache" >> "$LOG"
"$P" "$BUILD" '  Test / javaOptions := Def.uncached(
    (Test / javaOptions).value ++
      sys.env.get("SYMBOLUM_THREADS").map(value => s"-Dsymbolum.threads=$value").toSeq
  ),' \
  '  Test / javaOptions ++= sys.env.get("SYMBOLUM_THREADS").map(value => s"-Dsymbolum.threads=$value").toSeq,' -- \
  sh -c "$UNSET_THEN_SET" >> "$LOG" 2>&1
echo "### exit $? for 4-the-variable-served-from-the-cache" >> "$LOG"
