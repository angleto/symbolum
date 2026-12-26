#!/bin/bash
# steps.sh STAGE OUT: what a proof of many plain steps keeps in memory, and how long its report is
B=$(cd "$1/bin" && pwd); O=$2; mkdir -p "$O"; O=$(cd "$O" && pwd); D=$(mktemp -d); cd "$D"
python3 - <<'P'
for n in (500, 1000, 2000, 4000, 8000):
    open(f"S{n}.sym", "w").write("theorem DEEP : !x:real. x = x\nproof\n  fix x\n" + "".join(f"  have h{i} : x = x by ring\n" for i in range(1, n + 1)) + "  by ring\nqed\n")
P
for n in 500 1000 2000; do "$B/symbolum-check" --json S$n.sym > "$O/S$n.json"; echo "SEEN $n steps: status $?, the report with --json is $(wc -c < "$O/S$n.json") bytes, without it $("$B/symbolum-check" S$n.sym | wc -c)"; rm "$O/S$n.json"; done
JAVA_OPTS="-Xmx3g -XX:+UseSerialGC -XX:+ExitOnOutOfMemoryError" "$B/symbolum-check" S8000.sym > "$O/S8000" 2> "$O/S8000.err" & p=$!
while kill -0 $p 2>/dev/null; do sleep 4; j=$(jps -l | awk '/published.Check/{print $1}'); [ -n "$j" ] && { date +%T; jcmd "$j" GC.class_histogram | sed -n 3,9p; } >> "$O/histogram.txt" 2>&1; done; wait $p; echo "SEEN 8000 steps in 3 GB, without --json: status $?"; tail -9 "$O/histogram.txt"
