#!/bin/sh
# A chain kept and replayed after an edit must run what the edit changed: take each rule that decides
# what runs away, and expect the spec guarding it RED.
#
# The defect this is about is a pass given to code that was not run. It happened on 2026-12-19 while
# the module was written: sbt hands a module over as a jar, the classes were read as a directory, the
# reading was empty, and a step of Terras made unreadable came back BUILDS with no step run. Case 2 is
# that reading put back, and it must now stop the server from starting.
#
# RUN 2026-12-19 in symbolum-wt/warm-chain, on the tree that introduces `warm`, by the session
# delivering it. Control green, 13 tests. Then, each red as expected and each restored:
#
#   1. RED, three tests of `ReplaySpec`, "run every step from the first changed one on" first.
#   2. RED, every test of `WarmSpec` that starts a server: "the classes the chain is to be built from
#      do not hold garden.xeno.symbolum.theories.Chain".
#   3. RED, an edit to Terras runs from `Peano` on instead of Terras alone.
#   4. RED, the same edit runs Complex's provers from `Fundamental` on.
#
# Cases 5 to 7 were added on 2026-12-20 with `ServerSpec`, the server having had no test until the
# coverage of the change was asked for. They put back a server that a killed one's socket keeps from
# starting, one that takes the socket of a server still answering, and one whose directory anybody enters.
#
# Run it with the machine's build wrapper as well; cases 3 and 4 build the chain:
# SYMBOLUM_BUILD_WRAPPER=... PERTURB=... sh tools/verify/perturb-warm-chain.sh
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/warm}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}
cd "$WT" || exit 2

WARM=modules/warm/src/main/scala/garden/xeno/symbolum/warm
REPLAY='warm/testOnly garden.xeno.symbolum.warm.ReplaySpec'
KEPT='warm/testOnly garden.xeno.symbolum.warm.WarmSpec'
SERVER='warm/testOnly garden.xeno.symbolum.warm.ServerSpec'

./tools/sbt -batch warm/test > "$OUT/0-control.log" 2>&1
echo "0 control: exit $? (0 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED" "$OUT/0-control.log"

"$P" "$WARM/Replay.scala" 'if (changed(step.owner)) progress' 'if (false) progress' \
  -- ./tools/sbt -batch "$REPLAY" > "$OUT/1-never-stale.log" 2>&1
echo "1 a changed step answers from memory: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|perturb:" "$OUT/1-never-stale.log"

"$P" "$WARM/Classes.scala" 'else Using.resource(FileSystems.newFileSystem(home))(jar => under(jar.getPath("/")))' \
  'else under(home)' \
  -- ./tools/sbt -batch "$KEPT" > "$OUT/2-jar-read-as-directory.log" 2>&1
echo "2 a jar read as a directory: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|do not hold|perturb:" "$OUT/2-jar-read-as-directory.log" | head -8

"$P" "$WARM/Classes.scala" 'closure(changed + chain, _ == chain)' 'closure(changed + chain, _ => false)' \
  -- ./tools/sbt -batch "$KEPT" > "$OUT/3-through-the-chain.log" 2>&1
echo "3 reloading followed through the chain: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|was not equal|perturb:" "$OUT/3-through-the-chain.log" | cut -c1-300

"$P" "$WARM/Classes.scala" '.exists(unit => changed(unit) && !inside(unit))' '.exists(changed)' \
  -- ./tools/sbt -batch "$KEPT" > "$OUT/4-inside-counted.log" 2>&1
echo "4 a step called changed for what is inside it: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|was not equal|perturb:" "$OUT/4-inside-counted.log" | cut -c1-300

"$P" "$WARM/Server.scala" '      Files.deleteIfExists(address(directory).getPath)
      scala.util' '      scala.util' \
  -- ./tools/sbt -batch "$SERVER" > "$OUT/5-socket-left.log" 2>&1
echo "5 a killed server's socket left in place: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|perturb:" "$OUT/5-socket-left.log" | cut -c1-300

"$P" "$WARM/Server.scala" 'val free = ask(directory, "ping") == NoServer' 'val free = true' \
  -- ./tools/sbt -batch "$SERVER" > "$OUT/6-second-server.log" 2>&1
echo "6 a second server takes the socket: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|perturb:" "$OUT/6-second-server.log" | cut -c1-300

"$P" "$WARM/Server.scala" 'Files.setPosixFilePermissions(directory, PosixFilePermissions.fromString("rwx------"))' \
  'Files.setPosixFilePermissions(directory, PosixFilePermissions.fromString("rwxr-xr-x"))' \
  -- ./tools/sbt -batch "$SERVER" > "$OUT/7-open-directory.log" 2>&1
echo "7 the directory left as it was found: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|perturb:" "$OUT/7-open-directory.log" | cut -c1-300
