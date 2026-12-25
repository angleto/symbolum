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
# RUN AGAIN 2026-12-25 on a GitHub runner, run 51823285200, with case 17 and the sweep below: control
# green, 128 checks, the seventeen cases red, nothing left behind, exit 0. Case 17 failed two checks,
# both of the signal that lands before the command's id is noted.
#
# WHAT A BROKEN TOOL LEAVES BEHIND. A tool that does not stop its command leaves it. In that run cases
# 3, 4, 5, 8, 11 and 17 left 22 processes that were running and would have ended by themselves. Case 7
# left 18 that would not: it takes away the TERM and with it the CONT after it, so what the tool had
# stopped to signal stays stopped. Nine of those were found after a run before this file looked for
# them. So each case ends with a sweep: what the test started and is still there is named in the log,
# killed, and looked for again, and this exits 1 if anything outlives that. A harness that is itself
# killed does not get to its sweep.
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
#
# It is also started in a session of its own, whose id it writes down. No shell without a terminal
# moves what it starts to another process group, so that group is the list of what the test started,
# whoever its parent is by then, and of nothing else.
GROUP="$OUT/the-perturbation-tool.group"
export GROUP
HEARING='import os, signal, sys
os.setsid()
open(os.environ["GROUP"], "w").write(str(os.getpid()))
for heard in (signal.SIGHUP, signal.SIGINT, signal.SIGTERM): signal.signal(heard, signal.SIG_DFL)
os.execvp(sys.argv[1], sys.argv[1:])'

# The processes of a group that have not ended, a zombie having ended.
remaining() {
  ps -A -o pid= -o pgid= -o stat= -o args= | awk -v group="$1" '$2 == group && $3 !~ /^Z/'
}

behind=0
sweep() { # name
  if [ ! -s "$GROUP" ]; then
    echo "### the test did not start for $1" >> "$LOG"
    return
  fi
  group=$(cat "$GROUP")
  rm -f "$GROUP"
  found=$(remaining "$group")
  if [ -z "$found" ]; then
    echo "### nothing left behind by $1" >> "$LOG"
    return
  fi
  printf '### left behind by %s, now killed:\n%s\n' "$1" "$found" >> "$LOG"
  for tries in 1 2 3 4 5 6 7 8 9 10; do
    # One at a time: one that ended since the listing must not keep the others from the signal.
    echo "$found" | while read -r pid rest; do kill -KILL "$pid" 2>/dev/null; done
    sleep 1
    found=$(remaining "$group")
    [ -n "$found" ] || return
  done
  printf '### STILL THERE after %s:\n%s\n' "$1" "$found" >> "$LOG"
  behind=1
}

rm -f "$GROUP"
echo "################ 0-control" >> "$LOG"
python3 -c "$HEARING" sh tools/perturb-test.sh >> "$LOG" 2>&1
echo "### exit $? for 0-control" >> "$LOG"
sweep 0-control

run() { # name, find, replace
  echo "################ $1" >> "$LOG"
  "$P" "$TOOL" "$2" "$3" -- \
    python3 -c "$HEARING" sh tools/perturb-test.sh >> "$LOG" 2>&1
  echo "### exit $? for $1" >> "$LOG"
  sweep "$1"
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
run "17-a-command-whose-id-is-not-noted-is-left" \
  '[ -n "$child" ] || [ "$launched" -eq 0 ] || child="${!:-}"' ':'

cd "$WT" && git status --porcelain >> "$LOG"
exit "$behind"
