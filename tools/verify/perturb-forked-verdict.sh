#!/bin/sh
# Measure, for Mycelium card f0016ec8, which of two ways a forked test run can read green over a
# failure sbt still has, and that `ForkedVerdict` refuses the one it keeps.
#
# The first way was a test failing with a message longer than about 64 KB, which sbt 2.0.9 read as
# a pass and `ForkedVerdict` refused from ScalaTest's reports; sbt 2.1.2 refuses it itself, under
# every command, and the verdict no longer reads failures. The second is a suite that ends its fork
# and writes no report, which sbt 2.1.2 still reads as a pass and the verdict refuses.
#
# 0. The control: `scan/test` green, and the verdict line naming one suite read.
# 1. One assertion of `CommentsSpec` turned into a throw whose message is 100 001 characters long.
#    The run should exit 1 on sbt's own result, with no refusal from the verdict in the log.
# 2. The report directory emptied by the verdict itself before it reads, so a passing run has no
#    report from a discovered suite. The run should refuse with "no report from
#    [garden.xeno.symbolum.scan.CommentsSpec]".
# 3. A suite that ends the fork: the same assertion turned into `sys.exit(0)`. The run should
#    refuse with "no report from".
# 4. Case 3 with the completeness check blinded. The run should exit 0: this is sbt's own verdict on
#    a fork that died mid-suite, and the reason the verdict exists.
# 5. `testOnly` over a long message, which the verdict does not reach. It should exit 1 on sbt's
#    own result.
#
# Every case perturbs into a source of its own, so that no case is answered from the result sbt 2
# cached for another: a test result is cached by its inputs. A case can still be served from the
# cache of an earlier run of this harness over the same tree, and then sbt prints `cache 100%` and
# no onsite task; it is the same verdict on the same input, so it counts only if that earlier run
# ran it. Each log carries its own message length, which is how to tell the long cases apart.
#
# Unlike the other harnesses here, this one is read by its `### exit` lines AND its log, because
# the exit code is the thing it measures.
#
# WHAT WAS SEEN, 2026-11-24, sbt 2.0.9, with the verdict refusing failures too: the control green;
# the long message exit 1 on the verdict's refusal "ScalaTest's own reports say these suites did not
# pass"; with that refusal blinded, exit 0 over reports reading "1 failed", which is the defect; the
# emptied directory refused with "no report from".
#
# WHAT WAS SEEN, 2026-12-06, sbt 2.1.2, before the refusal of failures was taken out, in two runs
# with every case fresh in at least one: the control green; the long message exit 1, and exit 1
# again with the refusal of failures blinded, neither log carrying that refusal, so sbt's own; the
# emptied directory and the exiting suite both refused with "no report from"; the exiting suite with
# the completeness check blinded exit 0 over `[success]` and `succeeded 0, failed 0`; `testOnly`
# over a long message exit 1. The tree restored after each.
#
# WHAT WAS SEEN, 2026-12-06, sbt 2.1.2, on the shape above, every case fresh, all as predicted and
# the tree restored after each:
# 0. exit 0, `Suites: completed 1`.
# 1. exit 1, no refusal from the verdict in the log, the message 100 011 characters long.
# 2. exit 1, "no report from [garden.xeno.symbolum.scan.CommentsSpec]".
# 3. exit 1, `Suites: completed 0` and "no report from".
# 4. exit 0, `[success]` over `Suites: completed 0`.
# 5. exit 1, the message 100 015 characters long.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

SPEC_FILE=modules/scan/src/test/scala/garden/xeno/symbolum/scan/CommentsSpec.scala
VERDICT=project/ForkedVerdict.scala
LOG="$OUT/forked-verdict.log"
ASSERTION='line.code shouldBe "foo(); "'
LONG1='throw new IllegalStateException("x" * 100011)'
LONG5='throw new IllegalStateException("x" * 100015)'
EXIT3='sys.exit(0)'
EXIT4='{ sys.exit(0) }'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-a-long-message" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$LONG1" -- \
  ./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 1-a-long-message" >> "$LOG"

echo "################ 2-no-report" >> "$LOG"
"$P" "$VERDICT" '    val read = reports(reportDirectory)' \
  '    IO.delete(reportDirectory); val read = reports(reportDirectory)' -- \
  ./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 2-no-report" >> "$LOG"

echo "################ 3-the-fork-exits" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$EXIT3" -- \
  ./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 3-the-fork-exits" >> "$LOG"

echo "################ 4-the-fork-exits-completeness-blind" >> "$LOG"
"$P" "$VERDICT" 'if (missing.nonEmpty || unexpected.nonEmpty)' \
  'if (missing.isEmpty && missing.nonEmpty)' -- \
  "$P" "$SPEC_FILE" "$ASSERTION" "$EXIT4" -- \
  ./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 4-the-fork-exits-completeness-blind" >> "$LOG"

echo "################ 5-testOnly-a-long-message" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$LONG5" -- \
  ./tools/sbt -batch "scan/testOnly garden.xeno.symbolum.scan.CommentsSpec" >> "$LOG" 2>&1
echo "### exit $? for 5-testOnly-a-long-message" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
