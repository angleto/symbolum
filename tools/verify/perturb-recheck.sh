#!/bin/sh
# The command that asks a kept process for a check has to print what the checker prints, and to know
# when it was not answered. Each case below breaks one of the two and expects `RecheckSpec` RED:
#
# 1. the process leaves the prices out of what the check printed: the comparison with `Check` sees it;
# 2. the process answers a caller of another build;
# 3. a check past the limit is left running and its caller waiting;
# 4. an `Error` out of a check does not end the process;
# 5. a file replaced while a check runs does not void its answer;
# 6. a check whose caller went away is started all the same;
# 7. what is left of an answer cut short is read as an answer;
# 8. one thread serves every caller, so one that stops reading its answer holds the next.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

SRC=modules/published/src/main/scala/garden/xeno/symbolum/published
SPEC='published/testOnly garden.xeno.symbolum.published.RecheckSpec'
LOG="$OUT/recheck.log"

run() { # name, file, find, replace
  echo "################ $1" >> "$LOG"
  "$P" "$SRC/$2" "$3" "$4" -- ./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
  echo "### exit $? for $1" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run 1-no-prices Resident.scala 'if (intact()) Answered(outcome)' \
  'if (intact()) Answered(outcome.copy(out = outcome.out.map(_.replaceAll("inferences\"?: ?[0-9]+", ""))))'

run 2-another-build-answered Resident.scala \
  'case build +: _ if build != address.build' 'case build +: _ if build.isEmpty'

run 3-no-limit Resident.scala \
  '> settings.limit.toNanos }.keySet' '> Long.MaxValue - 1 }.keySet'

run 4-an-error-is-forgotten Resident.scala \
  'case fault: Error => close(s"a check ended in $fault"); NoVerdict' 'case fault: Error => NoVerdict'

run 5-a-replaced-file-is-not-seen Resident.scala \
  'if (intact()) Answered(outcome)' 'if (true) Answered(outcome)'

run 6-checked-for-nobody Resident.scala \
  'if (!state.get.running.contains(question)) question.answer.complete(NoVerdict("nobody was waiting for it"))' '()'

run 7-half-an-answer Wire.scala \
  'if (bytes.length < size) throw new EOFException(s"${bytes.length} bytes of $size") else new String(bytes, UTF_8)' \
  'new String(bytes, UTF_8)'

run 8-one-thread-for-all Resident.scala \
  'Thread.ofVirtual().start(() => converse(caller))' 'converse(caller)'

git status --porcelain >> "$LOG"
