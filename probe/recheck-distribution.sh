#!/bin/bash
# The command on a staged distribution, from the root of a checkout, against symbolum-check run cold.
#   recheck-distribution.sh NEW_ROOT OLD_ROOT
# NEW_ROOT and OLD_ROOT are checkouts where `tools/sbt -batch dist/Universal/stage` has run.
set -u
STAGE=target/out/jvm/scala-3.3.5/symbolum-dist/universal/stage/bin
NEW=$(cd "$1" && pwd)/$STAGE; OLD=$(cd "$2" && pwd)/$STAGE
SRC=$(cd "$1" && pwd)/modules/published/src/main/resources/garden/xeno/symbolum/published
export XDG_RUNTIME_DIR=$(mktemp -d /tmp/run-XXXX)
D=$(mktemp -d /tmp/docs-XXXX); O=$(mktemp -d /tmp/out-XXXX); cd "$D" || exit 2
bad=0
ok() { if [ "$1" = 0 ]; then echo "PASS $2"; else echo "FAIL $2"; bad=1; fi; }
now() { date +%s.%N; }
timed() { # label, command...: seconds on the wall, of the processor of this command, and its status
  local label=$1; shift
  /usr/bin/time -o "$O/time" -f "%e wall %U user %S sys" "$@"; local rc=$?
  echo "TIME $label: $(tail -1 "$O/time"), exit $rc" >> "$O/times.txt"; return $rc
}

cp "$SRC/Reproduced.sym" Copied.sym
cat > Last.sym <<'S'
theorem LAST_REWRITTEN : !lu:num. !lv:num. !lw:num. (lu + 0) * lw + (lv + 0) * lw = lu * lw + lv * lw
proof
  fix lu lv lw
  by rewrite NUM_ADD_ZERO
qed
theorem LAST_RING : !lx:real. !ly:real. !lz:real. lx * (ly + lz) = lz * lx + lx * ly by ring
S
cat > Refused.sym <<'S'
import Last
theorem CITED : !lx:real. !ly:real. !lz:real. lx * (ly + lz) = lz * lx + lx * ly
proof
  fix lx ly lz
  by exact LAST_RING
qed
theorem WRONG : !x:real. x = x + 1
proof
  fix x
  by ring
qed
theorem HALF : !x:real. x * x * x = x
proof
  fix x
  have step : x * x = x by ring
  by auto from step
qed
S
# 1200 claims of eight names each, 9600 names no other document has, each walked over by a rewrite.
many() { # prefix
  for i in $(seq 1 1200); do
    a=$1a$i b=$1b$i c=$1c$i d=$1d$i e=$1e$i f=$1f$i g=$1g$i h=$1h$i
    echo "theorem $1MANY_$i : !$a:num. !$b:num. !$c:num. !$d:num. !$e:num. !$f:num. !$g:num. !$h:num. ($a + 0) * $b + ($c + 0) * $d + ($e + 0) * $f + ($g + 0) * $h = $a * $b + $c * $d + $e * $f + $g * $h"
    echo "proof"; echo "  fix $a $b $c $d $e $f $g $h"; echo "  by rewrite NUM_ADD_ZERO"; echo "qed"
  done
}
many m > Many.sym; many o > Other.sym

echo "== the atoms the old table holds, counted in it"
cat > "$O/Count.java" <<'J'
import java.util.*;
public class Count {
  public static void main(String[] docs) throws Exception {
    Class<?> conv = Class.forName("garden.xeno.symbolum.logic.Conv$");
    Map<?, ?> atoms = null;
    for (var field : conv.getDeclaredFields()) if (Map.class.isAssignableFrom(field.getType())) {
      field.setAccessible(true); atoms = (Map<?, ?>) field.get(conv.getField("MODULE$").get(null)); }
    Object elaborate = Class.forName("garden.xeno.symbolum.tactics.Elaborate$").getField("MODULE$").get(null);
    elaborate.getClass().getMethod("standard").invoke(elaborate);
    System.out.println("the chain: " + atoms.size());
    Object check = Class.forName("garden.xeno.symbolum.published.Check$").getField("MODULE$").get(null);
    for (String doc : docs) {
      Object arguments = scala.jdk.javaapi.CollectionConverters.asScala(List.of(doc)).toVector();
      Object outcome = check.getClass().getMethod("run", scala.collection.immutable.Vector.class).invoke(check, arguments);
      System.out.println("after " + doc + ": " + atoms.size() + ", status " + outcome.getClass().getMethod("status").invoke(outcome));
    }
  }
}
J
java -cp "$OLD/../lib/*" "$O/Count.java" Last.sym Copied.sym Many.sym 2>&1 | grep -v '^\[symbolum' | tail -8

echo "== the old distribution: the price of Last alone, and after Many in the same process"
"$OLD/symbolum-check" Last.sym > "$O/old-alone"; ok $? "old: every claim of Last is proved"; cat "$O/old-alone"
"$OLD/symbolum-check" Many.sym Last.sym > "$O/old-both"; ok $? "old: every claim of Many is proved"
sed -n '/^== Last.sym/,$p' "$O/old-both" > "$O/old-after"
if cmp -s "$O/old-alone" "$O/old-after"; then echo "FAIL old: Many did not move the price of Last, so it shows nothing about the table"; bad=1
else echo "PASS old: the price of Last moves after Many"; diff "$O/old-alone" "$O/old-after"; fi
echo "== the new one: the same pair"
"$NEW/symbolum-check" Last.sym > "$O/new-alone"; "$NEW/symbolum-check" Many.sym Last.sym > "$O/new-both"
sed -n '/^== Last.sym/,$p' "$O/new-both" | cmp -s "$O/new-alone" -; ok $? "new: the price of Last does not move after Many"

echo "== cold answers of the new checker"
for f in Last Copied Refused Many Other; do timed "cold $f" "$NEW/symbolum-check" $f.sym > "$O/cold-$f" 2> "$O/cold-$f.err"; echo $? > "$O/cold-$f.rc"; done
timed "cold all --json" "$NEW/symbolum-check" --json Last.sym Copied.sym Refused.sym Many.sym > "$O/cold-json" 2> "$O/cold-json.err"; echo $? > "$O/cold-json.rc"

echo "== nobody keeps the build"
"$NEW/symbolum-recheck" --status; [ $? = 1 ]; ok $? "--status says there is none, with 1"
"$NEW/symbolum-recheck" Last.sym > "$O/alone" 2> "$O/alone.err"; cat "$O/alone.err"
cmp -s "$O/alone" "$O/cold-Last" && grep -q 'checking here' "$O/alone.err"; ok $? "it checks by itself, says so, and prints the same bytes"

echo "== the process"
start=$(now); "$NEW/symbolum-recheck" --serve "-J-Xlog:gc:file=$O/gc.log" 2> "$O/serve.err" & serve=$!
until "$NEW/symbolum-recheck" --status 2>/dev/null | tee "$O/status" | grep -q ': ready'; do kill -0 $serve || break; sleep 1; done
echo "ready after $(echo "$(now) - $start" | bc) s"; cat "$O/status"
java_pid=$(pgrep -f 'published.Recheck --serve' | tail -1); tr '\0' '\n' < /proc/$java_pid/cmdline | grep -E '^-X' | tr '\n' ' '; echo
tr '\0' '\n' < /proc/$java_pid/cmdline | grep -qx -- '-Xmx2g' && tr '\0' '\n' < /proc/$java_pid/cmdline | grep -qx -- '-XX:+ExitOnOutOfMemoryError'
ok $? "the launcher gives the process its heap and its end on an exhausted one"
"$NEW/symbolum-recheck" --serve 2>&1; [ $? = 2 ]; ok $? "a second one is refused with 2"

ask() { # round, name
  timed "$1 $2" "$NEW/symbolum-recheck" $2.sym > "$O/warm" 2> "$O/warm.err"; local rc=$?
  cmp -s "$O/warm" "$O/cold-$2" && cmp -s "$O/warm.err" "$O/cold-$2.err" && [ $rc = "$(cat "$O/cold-$2.rc")" ]
  ok $? "$1 $2: the bytes, the error stream and the status of symbolum-check"
}
# Last after Many is first met past 8192 atoms, against an answer given by a process that met only it.
for f in Many Last Copied Refused; do ask first $f; done
for f in Last Copied Refused Many; do ask second $f; done
"$NEW/symbolum-recheck" --json Last.sym Copied.sym Refused.sym Many.sym > "$O/warm" 2> "$O/warm.err"; rc=$?
cmp -s "$O/warm" "$O/cold-json" && [ $rc = "$(cat "$O/cold-json.rc")" ]; ok $? "--json, four files in one question"
full() { jcmd $java_pid GC.run > /dev/null; grep -E 'Pause Full' "$O/gc.log" | tail -1 | grep -oE '[0-9]+M->[0-9]+M\([0-9]+M\)'; }
echo "live after a full collection, every document checked: $(full)"
echo "== two at once, three times, a full collection every half second beside them"
mark=$(grep -c '' "$O/gc.log")
( while kill -0 $java_pid 2>/dev/null && [ ! -e "$O/enough" ]; do jcmd $java_pid GC.run > /dev/null 2>&1; sleep 0.5; done ) & beside=$!
for i in 1 2 3; do
  "$NEW/symbolum-recheck" Many.sym > "$O/two-Many" & a=$!; "$NEW/symbolum-recheck" Other.sym > "$O/two-Other" & b=$!
  wait $a; wait $b; cmp -s "$O/two-Many" "$O/cold-Many" && cmp -s "$O/two-Other" "$O/cold-Other"; ok $? "Many and Other at once, round $i"
done
touch "$O/enough"; wait $beside
echo "live while two were checked, after each full collection, highest: $(tail -n +$mark "$O/gc.log" | grep 'Pause Full' | sed -E 's/.*->([0-9]+)M.*/\1/' | sort -n | tail -1) MB of $(tail -n +$mark "$O/gc.log" | grep -c 'Pause Full') collections"
"$NEW/symbolum-recheck" --status
echo "== an import edited on the disk"
sed -i 's/lz \* lx + lx \* ly by ring/lz * lx + lx * lz by ring/' Last.sym; grep -c 'lx \* lz by ring' Last.sym
"$NEW/symbolum-recheck" Refused.sym > "$O/edited"; diff "$O/cold-Refused" "$O/edited" | head -20; ! cmp -s "$O/edited" "$O/cold-Refused"; ok $? "the edit is seen"
"$NEW/symbolum-check" Refused.sym | cmp -s - "$O/edited"; ok $? "and the answer is the cold one"
echo "== why the first run said the edit was not seen: its sample, and its importer before and after the same edit"
mkdir first
cat > first/Last.sym <<'S'
theorem LAST_RING : !lu:real lv:real lw:real. lu * (lv + lw) = lw * lu + lu * lv by ring
theorem LAST_ORDER : !lm:real ln:real. lm < ln ==> lm <= ln
proof
  fix lm ln
  assume h
  by linarith
qed
theorem LAST_BOOL : !lp:bool lq:bool. ((lp ==> lq) ==> lp) ==> lp by auto
S
printf 'import Last\ntheorem WRONG : !x:real. x = x + 1\nproof\n  fix x\n  by ring\nqed\n' > first/Refused.sym
"$NEW/symbolum-recheck" first/Last.sym
"$NEW/symbolum-recheck" first/Refused.sym > "$O/first-before"; cat "$O/first-before"
sed -i 's/lw \* lu + lu \* lv by ring/lw * lu + lu * lw by ring/' first/Last.sym; grep -c 'lu \* lw by ring' first/Last.sym
"$NEW/symbolum-recheck" first/Refused.sym | diff "$O/first-before" - && echo "the importer's report is the same before and after"
echo "== killed while it checks"
"$NEW/symbolum-recheck" Many.sym > "$O/killed" 2> "$O/killed.err" & a=$!
until "$NEW/symbolum-recheck" --status | grep -q '1 of 2 slots'; do kill -0 $a 2>/dev/null || break; done
kill -9 $java_pid; wait $a; rc=$?; cat "$O/killed.err"; [ $rc = 4 ] && [ ! -s "$O/killed" ]; ok $? "its caller gets 4 and no half report (got $rc)"
echo "== another in its place, with half the heap"
"$NEW/symbolum-recheck" --serve -J-Xmx1g "-J-Xlog:gc:file=$O/tight.log" 2>> "$O/serve.err" & serve=$!
until "$NEW/symbolum-recheck" --status 2>/dev/null | grep -q ': ready'; do kill -0 $serve || break; sleep 1; done
"$NEW/symbolum-recheck" --status | tee "$O/status"; grep -q 'of 1024;' "$O/status"; ok $? "an -Xmx of the caller's wins over the launcher's"
"$NEW/symbolum-recheck" Many.sym > "$O/two-Many" & a=$!; timed "half the heap, beside Many: Other" "$NEW/symbolum-recheck" Other.sym > "$O/two-Other"
wait $a; cmp -s "$O/two-Many" "$O/cold-Many" && cmp -s "$O/two-Other" "$O/cold-Other"; ok $? "two at once in one gigabyte"
echo "pauses with one gigabyte: $(grep Pause "$O/tight.log" | grep -oE '[0-9.]+ms$' | tr -d ms | paste -sd+ | bc) ms in all, full collections $(grep -c 'Pause Full' "$O/tight.log")"
"$NEW/symbolum-recheck" --stop; wait $serve; ok $? "--stop ends it with 0"
echo "== times"; cat "$O/times.txt"
echo "== what the process said"; cat "$O/serve.err"
echo "verdict: $([ $bad = 0 ] && echo PASS || echo FAIL)"; exit $bad
