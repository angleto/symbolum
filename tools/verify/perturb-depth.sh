#!/bin/sh
# How deep a text may go has to be counted, and the stack has to hold what is counted. Each case below
# breaks one of the two and expects the spec it names RED:
#
# 1. the reader goes into parentheses without counting them, as until 2026-12-26;
# 2. the reader does not look at how far down the term goes that a chain of operators writes;
# 3. the reader goes into a type without counting;
# 4. the document reader does not count the steps of a proof;
# 5. the stack is the JVM's default, 1 MB, under the same limit;
# 6. a front end reads on its caller's stack;
# 7. the thread that says what a long unit is doing prints the claim on the JVM's stack, as until then.
#
# The control runs the three specs. 5 and 6 end in a `StackOverflowError`, which is the defect they put
# back, and the test says so rather than the JVM.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

LOGIC=modules/logic/src/main/scala/garden/xeno/symbolum/logic
TACTICS=modules/tactics/src/main/scala/garden/xeno/symbolum/tactics
READER='logic/testOnly garden.xeno.symbolum.logic.DepthSpec'
FRONTS='tactics/testOnly garden.xeno.symbolum.tactics.TooDeepSpec'
HEARTBEAT='theories/testOnly garden.xeno.symbolum.theories.ActivitySpec'
LOG=$OUT/depth.log
: > "$LOG"

run() { # name, spec, file, find, replace
  echo "################ $1" >> "$LOG"
  "$P" "$3" "$4" "$5" -- ./tools/sbt -batch "$2" >> "$LOG" 2>&1
  echo "### exit $? for $1" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$READER" "$HEARTBEAT" "$FRONTS" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run 1-parentheses "$READER" "$LOGIC/Parser.scala" 'if (level > Depth.Limit) Left(TooDeep(cursor.peek.position))
      else readOperand' 'if (level < 0) Left(TooDeep(cursor.peek.position))
      else readOperand'

run 2-operators "$READER" "$LOGIC/Parser.scala" 'if (term.depth > Depth.Limit)' 'if (term.depth < 0)'

run 3-types "$READER" "$LOGIC/Parser.scala" 'if (level > Depth.Limit) Left(TooDeep(cursor.peek.position))
      else readAtomType' 'if (level < 0) Left(TooDeep(cursor.peek.position))
      else readAtomType'

run 4-steps "$FRONTS -- -z \"at the step that too many lead to\"" "$TACTICS/Document.scala" 'check(level <= Depth.Limit, line.number,' 'check(level > 0, line.number,'

run 5-the-default-stack "$FRONTS -- -z \"as deep as is read\"" "$LOGIC/Depth.scala" 'val Stack: Long = 512L * 1024 * 1024' 'val Stack: Long = 1024L * 1024'

run 6-on-the-caller "$FRONTS -- -z \"a cell of a notebook\"" "$TACTICS/Ask.scala" 'claim: String): Answer = Depth.within {' 'claim: String): Answer = identity {'

run 7-the-progress-thread "$HEARTBEAT -- -z \"as deep as one may be\"" \
  modules/theories/src/main/scala/garden/xeno/symbolum/theories/Activity.scala '"symbolum-heartbeat", Depth.Stack)' '"symbolum-heartbeat", 0L)'

git status --porcelain >> "$LOG"
grep -E '^###|verdict' "$LOG"
