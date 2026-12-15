#!/bin/sh
# Measure that sbt itself refuses the two ways a forked test run used to
# read green over a failure, under `test` and `testOnly` and `testQuick`.
#
# The first way was a test failing with a message longer than about 64 KB, which sbt 2.0.9 read as
# a pass; sbt 2.1.1 repaired it. The second is a suite that ends its fork with exit code 0 and
# writes no report, which sbt 2.1.2 still read as a pass under every command (sbt/sbt#10173), and
# which `project/ForkedVerdict.scala` refused under `test` from 2026-11-24. sbt 2.1.3 closed the
# issue, this harness measured it on 2026-12-15, and the verdict was taken out the same day: with
# sbt's own result failing, `Test / testFull` threw before the verdict was called, so it refused
# nothing sbt did not. What is kept is this harness, so that the next bump of sbt reruns the claim
# the removal rests on rather than trusting it.
#
# 0. The control: `scan/test` green.
# 1. One assertion of `CommentsSpec` turned into a throw whose message is 100 011 characters long.
#    `test` should exit 1 on sbt's own result.
# 3. The same assertion turned into `sys.exit(0)`. `test` should exit 1 on sbt's own "Forked test
#    process exited with code 0 before the test run completed".
# 5. `testOnly` over a long message. It should exit 1.
# 6. `testOnly` over a suite that ends its fork. It should exit 1, as case 3.
# 7. `testQuick` over a suite that ends its fork. It should exit 1, as case 3.
#
# The numbers are the ones the cases had while the verdict existed, so that the logs below still
# read against them; 2 and 4 perturbed the verdict and went with it.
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
#
# WHAT WAS SEEN, 2026-12-15, sbt 2.1.3, with the verdict still in place and a case 6 added for
# `testOnly` over a suite that ends its fork, every case fresh and the tree restored after each:
# 0. exit 0. 1. exit 1. 2. exit 1, the verdict's "no report from", the only refusal of its own.
# 3. exit 1 on sbt's "Forked test process exited with code 0 before the test run completed
#    (unfinished: garden.xeno.symbolum.scan.CommentsSpec)", raised by `scan / Test / executeTests`
#    before the verdict ran.
# 4. exit 1 on the same message of sbt's, with the completeness check blinded: the case that read
#    `[success]` under 2.1.2 and was the reason the verdict existed.
# 5. exit 1, `sbt.TestsFailedException`. 6. exit 1 on sbt's message of case 3, under `testOnly`.
#
# WHAT WAS SEEN, 2026-12-15, sbt 2.1.3, on the shape above and with the verdict removed, every case
# fresh and the tree restored after each: 0. exit 0. 1, 3, 5, 6 and 7 exit 1, each on sbt's own
# refusal, case 7 being `scan / Test / testQuick` with the message of case 3. Cases 6 and 7 also
# printed a `ConcurrentModificationException` from sbt's `WorkerProxy` (`WorkerExchange.scala:297`)
# as the forked worker died; it did not change the verdict, and it is sbt's rather than this build's.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}

cd "$WT" || exit 2

SPEC_FILE=modules/scan/src/test/scala/garden/xeno/symbolum/scan/CommentsSpec.scala
LOG="$OUT/forked-verdict.log"
ASSERTION='line.code shouldBe "foo(); "'
LONG1='throw new IllegalStateException("x" * 100011)'
LONG5='throw new IllegalStateException("x" * 100015)'
EXIT3='sys.exit(0)'
EXIT6='{ { sys.exit(0) } }'
EXIT7='{ { { sys.exit(0) } } }'

echo "################ 0-control" >> "$LOG"
./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

echo "################ 1-a-long-message" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$LONG1" -- \
  ./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 1-a-long-message" >> "$LOG"

echo "################ 3-the-fork-exits" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$EXIT3" -- \
  ./tools/sbt -batch scan/test >> "$LOG" 2>&1
echo "### exit $? for 3-the-fork-exits" >> "$LOG"

echo "################ 5-testOnly-a-long-message" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$LONG5" -- \
  ./tools/sbt -batch "scan/testOnly garden.xeno.symbolum.scan.CommentsSpec" >> "$LOG" 2>&1
echo "### exit $? for 5-testOnly-a-long-message" >> "$LOG"

echo "################ 6-testOnly-the-fork-exits" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$EXIT6" -- \
  ./tools/sbt -batch "scan/testOnly garden.xeno.symbolum.scan.CommentsSpec" >> "$LOG" 2>&1
echo "### exit $? for 6-testOnly-the-fork-exits" >> "$LOG"

echo "################ 7-testQuick-the-fork-exits" >> "$LOG"
"$P" "$SPEC_FILE" "$ASSERTION" "$EXIT7" -- \
  ./tools/sbt -batch "scan/testQuick garden.xeno.symbolum.scan.CommentsSpec" >> "$LOG" 2>&1
echo "### exit $? for 7-testQuick-the-fork-exits" >> "$LOG"

cd "$WT" && git status --porcelain >> "$LOG"
