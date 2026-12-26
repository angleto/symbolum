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
# 8. one thread serves every caller, so one check that runs holds every other question;
# 9. the leaves of a proof are held for good and stop being shared past 8192 atoms, as it was until
#    2026-12-25, so the price a process prints depends on what it met before. Two edits, because the
#    bound alone is not that defect: over entries that are let go, a collection makes room again, and
#    the case was red in one run and green in the next;
# 10. a process counts as idle while it is still building its chain;
# 11. the chain is built on the thread that waits for the end, so `--stop` during the build is answered
#     and the process goes on;
# 12. a runtime directory is taken because the environment names it, whoever it belongs to;
# 13. `--wait` bounds the answer of a process and not the check the command makes by itself, as until
#     2026-12-26;
# 14. a check asked for while the chain was being built is made for a caller that left, as until then;
# 15. another process is asked about `/dev/stdin`, which is its own there;
# 16. the build is told from what the JVM was launched with alone, which through sbt is sbt's jar;
# 17. and 18. the command as `main` wires it looks at nothing to see whether a file was replaced, and
#     reads the paths it is given from its own directory and not from the caller's;
# 19. a process that cannot write the name of a file is asked about it all the same;
# 20. every build has the address of one with no files, so any process answers any checkout.
#
# The control runs every test. A case runs the one test that is about it and no other: a broken
# process makes the others wait their limits out, and case 8, which stops almost everything, turned
# seven red, so its exit code did not say which of them guards the property.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

SRC=modules/published/src/main/scala/garden/xeno/symbolum/published
SPEC='published/testOnly garden.xeno.symbolum.published.RecheckSpec'
LOG="$OUT/recheck.log"

run() { # name, part of the test's name, file, find, replace
  echo "################ $1" >> "$LOG"
  "$P" "$3" "$4" "$5" -- ./tools/sbt -batch "$SPEC -- -z \"$2\"" >> "$LOG" 2>&1
  echo "### exit $? for $1" >> "$LOG"
}

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch "$SPEC" >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run 1-no-prices "print the bytes the checker prints" "$SRC/Resident.scala" 'if (intact()) Answered(outcome)' \
  'if (intact()) Answered(outcome.copy(out = outcome.out.map(_.replaceAll("inferences\"?: ?[0-9]+", ""))))'

run 2-another-build-answered "where no process keeps its build" "$SRC/Resident.scala" \
  'case build +: _ if build != address.build' 'case build +: _ if build.isEmpty'

run 3-no-limit "after a check past its limit" "$SRC/Resident.scala" \
  '> settings.limit.toNanos }.keySet' '> Long.MaxValue - 1 }.keySet'

run 4-an-error-is-forgotten "after one that ended in an error" "$SRC/Resident.scala" \
  'case fault: Error => close(s"a check ended in $fault"); NoVerdict' 'case fault: Error => NoVerdict'

run 5-a-replaced-file-is-not-seen "started from is replaced" "$SRC/Resident.scala" \
  'if (intact()) Answered(outcome)' 'if (true) Answered(outcome)'

run 6-checked-for-nobody "whose caller went away" "$SRC/Resident.scala" \
  'if (!state.get.running.contains(question)) question.answer.complete(Gone)' '()'

run 7-half-an-answer "take half an answer for none" "$SRC/Wire.scala" \
  'if (bytes.length < size) throw new EOFException(s"${bytes.length} bytes of $size") else new String(bytes, UTF_8)' \
  'new String(bytes, UTF_8)'

run 8-one-thread-for-all "not wait for another check that is running" "$SRC/Resident.scala" \
  'Thread.ofVirtual().start(() => converse(caller))' 'converse(caller)'

LEAVES=modules/logic/src/main/scala/garden/xeno/symbolum/logic/Leaves.scala
echo "################ 9-a-price-with-a-memory" >> "$LOG"
"$P" "$LEAVES" 'final class Leaf(val atom: Term, theorem: Kernel.Thm,' 'final class Leaf(val atom: Term, val theorem: Kernel.Thm,' -- \
  "$P" "$LEAVES" 'if (Option(table.putIfAbsent' 'if (table.size >= 8192 || Option(table.putIfAbsent' -- \
  ./tools/sbt -batch "$SPEC -- -z \"print the bytes the checker prints\"" >> "$LOG" 2>&1
echo "### exit $? for 9-a-price-with-a-memory" >> "$LOG"

run 10-idle-while-it-builds "neither while it builds" "$SRC/Resident.scala" \
  'if (chain.isDone && now.idle' 'if (now.idle'

run 11-a-stop-waits-for-the-chain "told to stop, the process ends" "$SRC/Resident.scala" \
  '    }.start()
    val why = ended.get()' '    }.run()
    val why = ended.get()'

run 12-a-place-of-somebody-else "only where it is there and is the user's" "$SRC/Address.scala" \
  'Files.isDirectory(path) && belongs(path, user)' 'Files.isDirectory(path)'

run 13-its-own-check-is-not-bounded "stop waiting for the check it makes itself" "$SRC/Recheck.scala" \
  '    within(wait) {' '    Option {'

run 14-made-for-one-that-left "asked for while the chain was being built" "$SRC/Resident.scala" \
  'if (question.answer.isDone) Gone' 'if (false) Gone'

run 15-a-name-of-its-own "about a file that is this one's alone" "$SRC/Recheck.scala" \
  'Vector("/dev", "/proc")' 'Vector("/nowhere")'

run 16-the-launch-alone "be found where its classes are" "$SRC/Address.scala" \
  '(named.toVector ++ launched' '(named.toVector.take(0) ++ launched'

run 17-no-stamps "serve this build from its own files" "$SRC/Recheck.scala" \
  '() => setting.stamps == stamps' '() => setting.stamps.size == stamps.size'

run 18-no-directory "serve this build from its own files" "$SRC/Recheck.scala" \
  '(files, from) => Check.run(files, from)' '(files, _) => Check.run(files)'

run 19-a-name-it-cannot-write "cannot write a file's name" "$SRC/Resident.scala" \
  'if !names.forall(Address.shared(_, settings.names))' 'if names.isEmpty'

run 20-a-build-of-nothing "serve this build from its own files" "$SRC/Address.scala" \
  'build(classpath, java)))' 'build(classpath.take(0), java)))'

git status --porcelain >> "$LOG"
