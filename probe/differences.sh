#!/bin/bash
# differences.sh STAGE OUT PART: the places where the command that asks a process and the checker may differ, asked of both.
# PART is names | wait | heap | limit | deep. The user must not be root, who reads every file.
set -u
B=$(cd "$1/bin" && pwd); O=$2; mkdir -p "$O"; O=$(cd "$O" && pwd); PART=$3
bad=0; passed=0; ok() { if [ "$1" = 0 ]; then echo "PASS $2"; passed=$((passed+1)); else echo "FAIL $2"; bad=$((bad+1)); fi; }
export XDG_RUNTIME_DIR=$(mktemp -d /tmp/run-XXXX) LANG=C.UTF-8 LC_ALL=C.UTF-8; D=$(mktemp -d /tmp/docs-XXXX); cd "$D"
serve() { ( cd / && exec env "$@" "$B/symbolum-recheck" --serve ) 2>> "$O/serve.err" & kept=$!
  until "$B/symbolum-recheck" --status 2>/dev/null | grep -q ': ready'; do kill -0 $kept 2>/dev/null || { tail -5 "$O/serve.err"; exit 1; }; sleep 1; done; }
stop() { "$B/symbolum-recheck" --stop > /dev/null 2>&1; wait $kept; echo "SEEN the process ended with $?"; }
cold() { "$B/symbolum-check" "$@" > "$O/cold" 2> "$O/cold.err"; c=$?; }
warm() { "$B/symbolum-recheck" "$@" > "$O/warm" 2> "$O/warm.err"; w=$?; }
both() { echo "SEEN $1: cold $c ($(head -1 "$O/cold.err" | cut -c1-140)), here $w ($(head -1 "$O/warm.err" | cut -c1-160)), $(cmp -s "$O/cold" "$O/warm" && echo same output || echo other output)"; }
here() { grep -q 'checking here' "$O/warm.err"; }
endless() { python3 - "$1" <<'P'
import sys
n = int(sys.argv[1]); v = lambda p, h: f"p{p}h{h}"
names = " ".join(f"!{v(p, h)}:bool." for p in range(n + 1) for h in range(n))
each = [" \\/ ".join(v(p, h) for h in range(n)) for p in range(n + 1)]
two = [f"({v(p, h)} /\\ {v(q, h)})" for h in range(n) for p in range(n + 1) for q in range(p + 1, n + 1)]
print(f"theorem HOLES{n} : {names} {' ==> '.join('(' + e + ')' for e in each)} ==> {' \\/ '.join(two)}\nproof\n  fix {' '.join(v(p, h) for p in range(n + 1) for h in range(n))}\n  by auto\nqed")
P
}
printf 'theorem GOOD : !x:real. x + 0 = x by ring\n' > Good.sym
case $PART in
names)
  serve
  cp Good.sym Shut.sym; chmod 000 Shut.sym; cold Shut.sym; warm Shut.sym; both "a file that cannot be read"; [ "$c$w" = 14 ]; ok $? "1 cold and 4 here"
  "$B/symbolum-check" /dev/stdin < Good.sym > "$O/cold" 2> "$O/cold.err"; c=$?; "$B/symbolum-recheck" /dev/stdin < Good.sym > "$O/warm" 2> "$O/warm.err"; w=$?; both "/dev/stdin"; [ "$c$w" = 00 ] && here && cmp -s "$O/cold" "$O/warm"; ok $? "checked here, the same"
  cp Good.sym Perché.sym; cold Perché.sym; warm Perché.sym; both "a name outside ASCII"; [ "$c$w" = 00 ] && ! here && cmp -s "$O/cold" "$O/warm"; ok $? "answered by a process in the same locale"
  stop; serve LANG=C LC_ALL=C
  warm Perché.sym; both "the same, asked of a process started with LC_ALL=C"; [ "$c$w" = 00 ] && here && cmp -s "$O/cold" "$O/warm"; ok $? "checked here, the same"
  warm Good.sym; cold Good.sym; both "a plain name, the same process"; [ "$c$w" = 00 ] && ! here && cmp -s "$O/cold" "$O/warm"; ok $? "answered there"
  stop; serve JAVA_OPTS=-Dsymbolum.heartbeat=1; endless 8 > Long.sym
  JAVA_OPTS=-Dsymbolum.heartbeat=1 timeout 100 "$B/symbolum-check" Long.sym > /dev/null 2> "$O/cold.err"; JAVA_OPTS=-Dsymbolum.heartbeat=1 "$B/symbolum-recheck" --wait 20 Long.sym > /dev/null 2> "$O/warm.err"
  a=$(grep -c '^\[symbolum' "$O/cold.err"); b=$(grep -c '^\[symbolum' "$O/warm.err"); s=$(grep -c '^\[symbolum' "$O/serve.err"); echo "SEEN lines on what a long check is doing: $a on the checker's error stream, $b on the command's, $s on the process's"; [ "$a" -gt 0 ] && [ "$b" = 0 ] && [ "$s" -gt 0 ]; ok $? "they are the process's"
  kill $kept;;
wait)
  endless 12 > Endless.sym
  t=$(date +%s); timeout 300 "$B/symbolum-recheck" --wait 20 Endless.sym > "$O/warm" 2> "$O/warm.err"; w=$?; s=$(($(date +%s)-t)); cat "$O/warm.err"; echo "SEEN --wait 20 with nobody there: $w after $s s"; [ $w = 3 ] && [ $s -lt 40 ]; ok $? "it covers the check made here"
  serve; t=$(date +%s); timeout 300 "$B/symbolum-recheck" --wait 20 Endless.sym > "$O/warm" 2> "$O/warm.err"; w=$?; s=$(($(date +%s)-t)); cat "$O/warm.err"; echo "SEEN --wait 20 asked of a process: $w after $s s"; [ $w = 3 ] && [ $s -lt 40 ]; ok $? "and the one asked for"
  stop;;
heap)
  python3 -c 'print("theorem DEEP : !p. " + "~" * 250 + "p ==> p by auto")' > Not.sym
  timeout 1500 "$B/symbolum-check" Not.sym > "$O/cold" 2> "$O/cold.err"; c=$?; serve; t=$(date +%s); timeout 1500 "$B/symbolum-recheck" Not.sym > "$O/warm" 2> "$O/warm.err"; w=$?; both "250 negations ($(($(date +%s)-t)) s here)"; wait $kept; k=$?; echo "SEEN the process ended with $k"; tail -3 "$O/serve.err"; [ "$w$k" = 43 ]; ok $? "4 to the caller, 3 from the process";;
limit)
  endless 12 > Endless.sym; serve; t=$(date +%s); warm Endless.sym; s=$(($(date +%s)-t)); wait $kept; k=$?; cat "$O/warm.err"; tail -2 "$O/serve.err"; echo "SEEN a check that does not end: $w after $s s, and the process ended with $k"; [ "$w$k" = 41 ]; ok $? "4 to the caller, 1 from the process";;
deep) # LIMIT is the number of levels a text may have
  python3 - "$LIMIT" <<'P'
import sys
L = int(sys.argv[1])
def w(name, text): open(name + ".sym", "w").write(text)
sums = lambda n: "theorem DEEP : !x:real. " + "(0 + " * n + "x" + ")" * n + " = x by ring\n"
w("AtSum", sums(L - 6)); w("PastSum", "\n" + sums(L + 1))
w("AtParens", "theorem DEEP : !x:real. " + "(" * (L - 6) + "x" + ")" * (L - 6) + " = x by ring\n"); w("PastParens", "\n" + "theorem DEEP : !x:real. " + "(" * (L + 1) + "x" + ")" * (L + 1) + " = x by ring\n")
w("AtSteps", "theorem DEEP : T\nproof\n" + "  have h : T\n  proof\n" * (L - 3) + "  by auto\n" + "  qed\n  by auto\n" * (L - 3) + "qed\n"); w("PastSteps", "theorem DEEP : T\nproof\n" + "  have h : T by auto\n" * (L + 1) + "  by auto\nqed\n")
w("AtImplies", "theorem DEEP : !p. " + "p ==> " * ((L - 6) // 2) + "p by auto\n")
w("Shallow", "theorem DEEP : !x:real. " + "(0 + " * 300 + "x" + ")" * 300 + " = x by ring\n")
P
  for n in AtSum PastSum AtParens PastParens AtSteps PastSteps AtImplies; do
    cold $n.sym; serve; warm $n.sym; both "$n, the first question of a process"; [ $c = $w ] && ! here && cmp -s "$O/cold" "$O/warm"; ok $? "$n: the same as cold"
    for i in $(seq 1 60); do "$B/symbolum-recheck" Shallow.sym > /dev/null 2>&1; done; warm $n.sym; [ $c = $w ] && ! here && cmp -s "$O/cold" "$O/warm"; ok $? "$n: and after sixty others"
    case $n in At*) [ $c = 0 ];; *) [ $c = 1 ] && grep -q 'too deep' "$O/cold" && grep -q 'line [2-9]' "$O/cold";; esac; ok $? "$n: $( [ $c = 0 ] && echo proved || grep -m1 -o 'line [0-9]*: this is too deep.*' "$O/cold" | cut -c1-120)"
    stop
  done
  # The chain is built by the interpreter too, once for all of them: 25 to 45 minutes.
  A=(AtSum.sym PastSum.sym AtParens.sym PastParens.sym AtSteps.sym PastSteps.sym AtImplies.sym)
  cold "${A[@]}"; t=$(date +%s); JAVA_OPTS=-Xint "$B/symbolum-check" "${A[@]}" > "$O/warm" 2> "$O/warm.err"; w=$?; both "all of them, with the interpreter alone ($(($(date +%s)-t)) s)"; [ $c = $w ] && [ -s "$O/cold" ] && cmp -s "$O/cold" "$O/warm"; ok $? "the same with nothing compiled";;
esac
echo "verdict: $passed passed, $bad failed"; [ $bad = 0 ]
