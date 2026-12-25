#!/bin/sh
# What `tools/verify/perturb.sh` promises, each promise against a file built for the purpose: it
# refuses what would run against unperturbed code, the bytes come back on every way out of a run,
# and a run that proved nothing is never reported in the words of one that did.
#
# The commands it is given here are small scripts, because the states that matter are a build
# killed while it waits and a build that will not end, and a real build reaches neither on request.
#
# `tools/verify/perturb-the-perturbation-tool.sh` breaks the tool one property at a time and runs
# this file; its header has the record of each case seen red. CI runs this file.
set -u

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
tool="$root/tools/verify/perturb.sh"
harness_name=perturb-test
failures=0
. "$root/tools/test-harness.sh"

# This may itself run under the tool, which exports these to its command.
unset PERTURB_BUDGET PERTURB_GRACE PERTURB_VERDICT

work=$(mktemp -d "${TMPDIR:-/tmp}/perturb-test.XXXXXX") || exit 2
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM HUP

# A directory per case, so nothing has to be cleared between two of them. The tool keeps the bytes
# under TMPDIR, which is the case's own, so what a run leaves behind can be counted.
cases=0
fresh() {
    cases=$((cases + 1))
    mkdir -p "$work/$cases/tmp"
    cd "$work/$cases" || exit 2
    TMPDIR="$work/$cases/tmp"
    export TMPDIR
    printf 'one\ntwo $K &\\ [x]* caf\303\251\nthree\none\nlast, with no newline' > original
    cp original file
}
# Through a file and not a pipe: what a broken tool leaves running holds a pipe open, so the test
# would wait for it to end and then find that nothing is running.
perturb() { sh "$tool" "$@" > said 2>&1; status=$?; report=$(cat said); }
intact() { if cmp -s file original; then echo identical; else echo different; fi; }
kept() { find "$TMPDIR" -name found | wc -l | tr -d ' '; }
verdict() { printf '%s\n' "$report" | sed -n 's/^perturb: verdict: //p'; }

# How many of the processes the command wrote down, itself and what it started, are still running.
survivors() {
    alive=0
    for p in $(cat pids); do
        case "$(ps -o stat= -p "$p" 2>/dev/null)" in '' | Z*) ;; *) alive=$((alive + 1)) ;; esac
    done
    echo "$alive"
}

echo "a run"
fresh
perturb file 'three' 'THREE' -- sh -c 'cat file > seen'
sed 's/three/THREE/' original > expected
check "the command reads the perturbed text" "$(cmp seen expected && echo same)" same
check "a command that passes is green, status 0" "$status" 0
check "and the verdict says so" "$(verdict)" "green, the command passed with the perturbation in place"
check "the file is back" "$(intact)" identical
check "nothing is left outside the tree" "$(kept)" 0

for pair in 1:1 7:7 255:255 2:1 3:1; do
    fresh
    perturb file 'three' 'THREE' -- sh -c "exit ${pair%:*}"
    check "a command that exits ${pair%:*} is red, status ${pair#*:}" "$status" "${pair#*:}"
    check "and the verdict has the command's own status" "$(verdict)" "red, the command exited ${pair%:*}"
done

fresh
chmod 640 file
perturb file 'three' 'THREE' -- true
check "the mode of the file is as it was" "$(ls -l file | cut -c1-10)" "-rw-r-----"

echo "the strings are literal"
fresh
perturb file '$K &\ [x]*' '\n&\1$K' -- sh -c 'sed -n 2p file > seen'
printf 'two \\n&\\1$K caf\303\251\n' > expected
check "nothing in either is a pattern or an escape" "$(cmp seen expected && echo same)" same
fresh
perturb file 'three
one' 'joined' -- sh -c 'cat file > seen'
printf 'one\ntwo $K &\\ [x]* caf\303\251\njoined\nlast, with no newline' > expected
check "a string may span lines, and a missing last newline stays missing" \
    "$(cmp seen expected && echo same)" same

echo "what it refuses"
refused() { # name, then the arguments: the command they end in must not run
    name="$1"
    shift
    perturb "$@" -- sh -c 'echo ran > ran'
    check "$name: status 2" "$status" 2
    check "$name: the command did not run" "$([ -f ran ] && echo ran)" ""
    check "$name: the file is untouched" "$(intact)" identical
    holds "$name: the verdict names the refusal" '^perturb: verdict: refused at .* nothing ran$'
}
fresh
refused "0 matches" file 'four' 'FOUR'
holds "and what it looked for" 'looked for: four'
check "and nothing is left outside the tree" "$(kept)" 0
fresh
refused "2 matches" file 'one' 'ONE'
holds "and the lines they are on" '2 occurrences, at lines 1, 4$'
fresh
printf 'aaa' > original
cp original file
refused "2 matches that overlap" file 'aa' 'b'
fresh
refused "an empty string to find" file '' 'x'
fresh
refused "a replacement that changes nothing" file 'three' 'three'
fresh
refused "a file that is not there" absent 'three' 'THREE'
fresh
printf 'three\001more' > original
cp original file
refused "a file holding the separator" file 'three' 'THREE'
fresh
printf 'three\001' > original
cp original file
refused "a file ending in the separator" file 'three' 'THREE'
fresh
PERTURB_BUDGET=soon
export PERTURB_BUDGET
refused "a budget that is not a number" file 'three' 'THREE'
unset PERTURB_BUDGET
fresh
TMPDIR="$work/absent"
refused "nowhere to keep the bytes" file 'three' 'THREE'
fresh
perturb file 'three' 'THREE' sh -c 'echo ran > ran'
check "no -- before the command: status 2" "$status" 2
check "no -- before the command: it did not run" "$([ -f ran ] && echo ran)" ""

# A build as the tool meets it: a wrapper with its own trap, waiting in the foreground on a process
# that takes its time. The wrapper takes a second to leave and then records what the file holds,
# which is how a restore made under a build still running is caught. It has a list of things to run
# and not one, since a wrapper that gets to its next command before its TERM does not leave. Both
# last longer than the tool's grace: one that ended within it would hide that it was not stopped.
cat > "$work/build" <<'STUB'
trap 'sleep 1; cksum < file > seen; exit 143' TERM
echo $$ >> pids
sh -c 'echo $$ >> pids; echo up > ran; exec sleep 60'
sleep 60
STUB
cat > "$work/stubborn" <<'STUB'
trap '' TERM
echo $$ >> pids
sh -c 'echo $$ >> pids; echo up > ran; exec sleep 20'
STUB

until_true() { # seconds, then a command: whether it came true in that time
    left="$1"
    shift
    until "$@"; do
        [ "$left" -gt 0 ] || return 1
        left=$((left - 1))
        sleep 1
    done
}

# The tool runs in the foreground and the signal comes from behind, because a shell starts what it
# puts behind with INT ignored, and an ignored signal cannot be trapped by what inherits it.
signalled() { # signal, then the arguments
    signal="$1"
    shift
    (until_true 30 test -f ran && kill -"$signal" "$(cat pid)") &
    sh -c 'echo $$ > pid; exec sh "$@"' sh "$tool" "$@" > said 2>&1
    status=$?
    report=$(cat said)
    wait $!
}

echo "a signal while the command runs"
for pair in HUP:129 INT:130 TERM:143; do
    name=${pair%:*}
    # Under `nohup`, or behind a script, the signal would be ignored all the way down and the case
    # would report on the caller. That is a run to repeat elsewhere and not one to pass over.
    check "SIG$name reaches what this test starts" "$(sh -c "trap 'echo caught' $name; kill -$name \$\$")" caught
    fresh
    signalled "$name" file 'three' 'THREE' -- sh "$work/build"
    check "SIG$name: the file is identical, by cmp" "$(intact)" identical
    check "SIG$name: status ${pair#*:}" "$status" "${pair#*:}"
    check "SIG$name: the verdict" "$(verdict)" "interrupted by SIG$name, not evidence"
    check "SIG$name: the command and what it started have ended" "$(survivors)" 0
    check "SIG$name: and they ended before the bytes went back" \
        "$(cat seen)" "$(sed 's/three/THREE/' original | cksum)"
    check "SIG$name: nothing is left outside the tree" "$(kept)" 0
done
fresh
PERTURB_GRACE=1
export PERTURB_GRACE
signalled TERM file 'three' 'THREE' -- sh "$work/stubborn"
unset PERTURB_GRACE
check "a command that ignores TERM is killed after the grace" "$(survivors)" 0
check "and the file is identical" "$(intact)" identical

# The tool starts the command and then notes its id, and a signal between the two finds none noted.
# That is a moment nobody can aim at, so what runs here is a copy that stays in it until the signal
# comes. The first check is that there is such a copy: a tool whose line moved would be run as it is,
# and pass.
echo "a signal before the id of the command is noted"
fresh
own="$tool"
tool="$work/held-open"
sed 's/^    child=\$!$/    for held in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do sleep 3; done\
&/' "$own" > "$tool"
check "the copy waits before it notes the id" "$(diff "$own" "$tool" | grep -c '^>     for held in')" 1
signalled TERM file 'three' 'THREE' -- sh "$work/build"
tool="$own"
check "the file is identical" "$(intact)" identical
check "the verdict" "$(verdict)" "interrupted by SIGTERM, not evidence"
check "the command and what it started have ended" "$(survivors)" 0
check "and they ended before the bytes went back" "$(cat seen)" "$(sed 's/three/THREE/' original | cksum)"

echo "a caller that is killed"
fresh
cat > caller <<STUB
sh "$tool" file 'three' 'THREE' -- sh "$work/build" > log 2>&1
echo "a second case" > second
STUB
sh caller &
until_true 30 test -f ran
check "the tree is wrong while it runs" "$(intact)" different
kill -KILL $!
wait $! 2>/dev/null
until_true 30 grep -q verdict log
report=$(cat log)
check "the file is identical" "$(intact)" identical
check "the command has ended" "$(survivors)" 0
check "the verdict" "$(verdict)" "interrupted, the process that called this is gone, not evidence"

echo "a run that proves nothing is not red"
fresh
PERTURB_BUDGET=2
export PERTURB_BUDGET
perturb file 'three' 'THREE' -- sh "$work/build"
unset PERTURB_BUDGET
check "past the budget: status 124" "$status" 124
check "past the budget: the verdict" "$(verdict)" \
    "budget stop, the command had not ended after 2s, not evidence"
check "past the budget: the file is identical" "$(intact)" identical
check "past the budget: the command has ended" "$(survivors)" 0
for pair in "124:budget stop" "75:did not run" "127:did not run" "137:ended by signal 9"; do
    fresh
    perturb file 'three' 'THREE' -- sh -c "exit ${pair%%:*}"
    check "a command that exits ${pair%%:*}: status" "$status" "${pair%%:*}"
    holds "a command that exits ${pair%%:*}: the verdict" "verdict: .*${pair#*:}.*not evidence"
    lacks "a command that exits ${pair%%:*}: not red" 'verdict: red'
done

echo "a restore that does not restore"
fresh
perturb file 'three' 'THREE' -- sh -c 'mv file moved; mkdir file'
check "a file that cannot be put back: status 3" "$status" 3
holds "the verdict" 'verdict: NOT RESTORED'
check "the bytes are kept" "$(cmp "$TMPDIR"/perturb.*/found original && echo same)" same
holds "and the message says where" "the bytes it had are in $TMPDIR/perturb"
fresh
perturb file 'three' 'THREE' -- sh -c 'for kept in "$TMPDIR"/perturb.*/found; do echo spoilt > "$kept"; done'
check "kept bytes that changed: status 3" "$status" 3
check "kept bytes that changed: not written over the file" "$(grep -c spoilt file)" 0
fresh
perturb file 'three' 'THREE' -- sh -c 'echo mine > file'
check "a file written during the run: the bytes found go back" "$(intact)" identical
check "a file written during the run: what was written is kept" \
    "$(cat "$TMPDIR"/perturb.*/written-meanwhile)" mine

echo "one perturbation inside another"
fresh
perturb file 'three' 'THREE' -- sh "$tool" file 'last' 'LAST' -- sh -c 'cat file > seen; exit 1'
sed 's/three/THREE/; s/last/LAST/' original > expected
check "both are in place" "$(cmp seen expected && echo same)" same
check "both come back" "$(intact)" identical
check "red is red" "$status" 1
fresh
perturb file 'three' 'THREE' -- sh "$tool" file 'four' 'FOUR' -- true
check "a refusal inside is a refusal: status 2" "$status" 2
holds "and not a red" 'verdict: refused, by the perturbation this one ran, not evidence'
fresh
signalled TERM file 'three' 'THREE' -- sh "$tool" file 'last' 'LAST' -- sh "$work/build"
check "SIGTERM: both come back" "$(intact)" identical
check "SIGTERM: everything has ended" "$(survivors)" 0

# The harnesses are written on branches that do not see each other, so the old form, which took a
# tool from outside the repository through a variable, comes back with a merge and not with an edit.
echo "the harnesses"
harnesses=0
strays=""
for harness in "$root"/tools/verify/perturb-*.sh; do
    harnesses=$((harnesses + 1))
    if ! grep -qxF 'P=$ROOT/tools/verify/perturb.sh' "$harness" ||
        grep -qE '\$\{?PERTURB([^_]|$)' "$harness"; then
        strays="$strays ${harness##*/}"
    fi
done
check "there are harnesses to read" "$([ "$harnesses" -gt 1 ] && echo some)" some
check "every one calls the tool by its path here" "$strays" ""

cd "$root" || exit 2
summarise
