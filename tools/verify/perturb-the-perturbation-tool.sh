#!/bin/sh
# The perturbation tool itself, broken one property at a time: expect `tools/perturb-test.sh` RED.
#
# The tool is both what is perturbed and what perturbs. That holds because it is one function
# called on its last line, so the instance doing the perturbing was read whole before it wrote
# anything, and the test starts an instance of its own that reads the perturbed file.
#
# RUN 2026-12-22 on copies of `tools/`, one copy a case, by the session delivering the tool. Control
# green, and every case red on the checks its name announces and on none that has nothing to do with
# it. Cases 6, 8 and 16 had each come back green against an earlier state of the test, which waited
# for what it was about to count, or used a stub that ended by itself within the tool's grace.
#
# Nothing here builds, so it needs no place in a queue: about a minute a case on a quiet machine.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/out}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

TOOL=tools/verify/perturb.sh
LOG="$OUT/the-perturbation-tool.log"

# The tool starts its command as a shell starts anything it puts behind, with INT ignored, and what
# inherits that cannot trap INT: the test's own INT case would then be red in every case below, for
# a reason that is not the perturbation. `nohup` does the same to HUP. A shell cannot undo either, so
# the test is started by what can.
HEARING='import os, signal, sys
for heard in (signal.SIGHUP, signal.SIGINT, signal.SIGTERM): signal.signal(heard, signal.SIG_DFL)
os.execvp(sys.argv[1], sys.argv[1:])'

echo "################ 0-control" >> "$LOG"
python3 -c "$HEARING" sh tools/perturb-test.sh >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"

run() { # name, find, replace
  echo "################ $1" >> "$LOG"
  "$P" "$TOOL" "$2" "$3" -- \
    python3 -c "$HEARING" sh tools/perturb-test.sh >> "$LOG" 2>&1
  echo "### exit $? for $1" >> "$LOG"
}

run "1-no-match-is-accepted" 'if (count == 0) exit 7' 'if (count == 0) { print text "\n"; exit 0 }'
run "2-the-first-of-two-is-taken" 'if (count > 1) { print' 'if (count > 99) { print'
run "3-hup-not-trapped" "    trap 'interrupted HUP 129' HUP
" ''
run "4-int-not-trapped" "    trap 'interrupted INT 130' INT
" ''
run "5-term-not-trapped" "    trap 'interrupted TERM 143' TERM
" ''
run "6-only-the-command-is-stopped" 'stopping=$(tree "$child" | sort -n)' 'stopping=$child'
run "7-the-command-is-left-running" 'kill -TERM $stopping 2>/dev/null
' 'return 0
'
run "8-no-kill-after-the-grace" 'kill -KILL $left 2>/dev/null' ':'
run "9-the-budget-is-reported-as-red" \
  'settle budget 124 "budget stop, the command had not ended after ${budget}s, not evidence"' \
  'settle red 1 "red, the command exited 1"'
run "10-the-budget-is-not-kept" '-ge "$budget" ]' '-ge 999999 ]'
run "11-the-callers-death-is-not-seen" 'if [ "$(parent)" != "$caller" ]' 'if false'
run "12-the-restore-is-not-verified" '2>/dev/null || ! cmp -s "$dir/found" "$file"; then' \
  '2>/dev/null; then'
run "13-the-kept-bytes-are-not-verified" '!= "$sum" ]; then' '= none ]; then'
run "14-a-refusal-inside-is-a-red" 'if [ -s "$dir/inner" ]; then' 'if false; then'
run "15-a-killed-build-is-a-red" '[ "$status" -gt 128 ]' '[ "$status" -gt 999 ]'
# Unfrozen and one after another, the build first. The pause makes certain what is otherwise a race.
run "16-the-tree-is-signalled-while-it-runs" 'kill -STOP $stopping 2>/dev/null
    done
    kill -TERM $stopping 2>/dev/null' ':
    done
    for p in $(echo "$stopping" | sort -rn); do kill -TERM "$p" 2>/dev/null; sleep 1; done'

cd "$WT" && git status --porcelain >> "$LOG"
