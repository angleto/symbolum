#!/bin/sh
# Perturb a file, run a command against the perturbation, put back the bytes that were there, and
# say what the run is worth. Every `perturb-*.sh` beside this file calls it.
#
#   tools/verify/perturb.sh <file> <find> <replace> -- <command...>
#
# `find` and `replace` are literal strings, newlines included, never patterns: a pattern is the
# second way a perturbation fails to apply without saying so.
#
# WHAT COMES BACK. The last line is `perturb: verdict: ...`, and the exit status separates:
#
#   0        green: the command passed with the perturbation in place
#   other    red: the command's own status, or 1 where that status is one of the two below
#   2        refused: no run happened, and the line names the step that refused
#   3        not restored: the file is NOT as it was found, and the line says where its bytes are
#   124      budget stop, from this tool's budget or from a `timeout` inside the command
#   75, 126, 127, 129 to 192
#            the command never ran, or a signal ended it: a build killed for its memory is not a
#            guard that fired. The same range is this tool's own when a signal interrupts it
#
# Only green and red are evidence. Every other verdict says `not evidence` in the line itself.
# Which test went red, and whether it is the right one, is in the command's output above it.
#
# THE ENVIRONMENT IT READS.
#
#   PERTURB_BUDGET   seconds one run may take, wall clock, a wait in a build queue included, since
#                    from here a queue looks like a build. Six hours unless set: longer than any
#                    wait and suite here, and there so that no run waits for ever.
#   PERTURB_GRACE    seconds a stopped command has to end by itself before SIGKILL, 20 unless set.
#                    It is what lets a build wrapper give its place in the queue back.
#   PERTURB_VERDICT  is not for a caller: it is how a perturbation run by another one tells it that
#                    it was refused or stopped, which an exit status alone would report as red.
#
# HOW THE BYTES COME BACK. They are copied outside the tree before anything is written, never taken
# from version control: `git checkout` restores HEAD, which on a file with uncommitted work is not
# what was found. They are put back on every way out: the command ending, HUP, INT, TERM, the
# budget, and the caller's death, since a harness that is killed leaves this running with the tree
# still wrong. The command and everything it started are stopped BEFORE the bytes go back, so that
# no build is left reading a source that changes under it, and the restore is verified by `cmp`.
#
# WHAT IT DOES NOT COVER. SIGKILL to this process: the first line it prints says where the bytes
# are, for that case. A process that detached itself from the command's tree, since the tree is
# read from parent links; a process group would hold some of those, and POSIX sh cannot make one
# without a terminal. INT, where the caller had it ignored, which is every `&` of a script, and HUP
# under `nohup`; TERM is seen in both. And the caller's death also stops a run started detached from
# a shell that then exits, so detach the harness and not this.

# The whole of it is one function called on the last line, so the shell has read all of it before
# it runs any: a harness may perturb this very file.
main() {
    set -u

    file='' dir='' child='' launched=0 applied=0 sum=''
    inherited="${PERTURB_VERDICT:-}"
    budget="${PERTURB_BUDGET:-21600}"
    grace="${PERTURB_GRACE:-20}"

    trap 'restore' EXIT
    trap 'interrupted HUP 129' HUP
    trap 'interrupted INT 130' INT
    trap 'interrupted TERM 143' TERM
    # Caught and not ignored, because an ignored signal is inherited by the command. Without it a
    # reader that closes the log early would kill this before the restore.
    trap ':' PIPE

    if [ "$#" -lt 5 ] || [ "$4" != "--" ]; then
        echo "usage: $0 <file> <find> <replace> -- <command...>" >&2
        settle refused 2 "refused at the arguments, so nothing ran"
    fi
    seconds PERTURB_BUDGET "$budget"
    seconds PERTURB_GRACE "$grace"
    target="$1" find="$2" replace="$3"
    shift 4

    if [ ! -f "$target" ]; then
        echo "perturb: no such file: $target" >&2
        settle refused 2 "refused at the file, so nothing ran"
    fi

    caller=$(parent)
    if [ -z "$caller" ]; then
        echo "perturb: ps does not answer, so a stopped command could not be found" >&2
        settle refused 2 "refused at the process table, so nothing ran"
    fi

    file="$target"
    if ! dir=$(mktemp -d "${TMPDIR:-/tmp}/perturb.XXXXXX") ||
        ! cp -p "$file" "$dir/found" || ! cmp -s "$file" "$dir/found"; then
        echo "perturb: could not capture $file" >&2
        settle refused 2 "refused at the capture, so nothing ran"
    fi
    sum=$(cksum < "$dir/found")

    substitute
    if cmp -s "$dir/perturbed" "$dir/found"; then
        echo "perturb: the replacement is the text it replaces, in $file" >&2
        settle refused 2 "refused at the substitution, which changes nothing, so nothing ran"
    fi

    applied=1
    if ! cp "$dir/perturbed" "$file" || ! cmp -s "$dir/perturbed" "$file"; then
        echo "perturb: could not write the perturbation to $file" >&2
        settle refused 2 "refused at the write, so nothing ran"
    fi

    echo "perturb: $file perturbed, its bytes kept in $dir/found, running: $*"
    started=$(date +%s)
    # A trap may run between the next two lines, when the command has started and nothing has noted
    # its id. `launched` is what tells `stop` that there is one to ask the shell for.
    launched=1
    PERTURB_VERDICT="$dir/inner" PERTURB_GRACE=$((grace / 2 + 1)) "$@" &
    child=$!

    # A poll and not a bare `wait`, because two of the things that end a run send no signal: the
    # budget, and the caller's death. Short naps first, so that a command of a moment costs one.
    naps=0
    while kill -0 "$child" 2>/dev/null; do
        naps=$((naps + 1))
        if [ "$naps" -le 20 ]; then
            sleep 0.1 2>/dev/null || sleep 1
        else
            sleep 1
        fi
        if [ $(($(date +%s) - started)) -ge "$budget" ] && kill -0 "$child" 2>/dev/null; then
            stop
            settle budget 124 "budget stop, the command had not ended after ${budget}s, not evidence"
        fi
        if [ "$(parent)" != "$caller" ]; then
            stop
            settle interrupted 129 "interrupted, the process that called this is gone, not evidence"
        fi
    done
    wait "$child"
    status=$?
    child='' launched=0
    echo "perturb: the command exited $status"

    # A perturbation inside this one that measured nothing leaves nothing for this one to report.
    if [ -s "$dir/inner" ]; then
        read -r kind code < "$dir/inner"
        settle "$kind" "$code" "$kind, by the perturbation this one ran, not evidence"
    fi
    case "$status" in
        0) settle green 0 "green, the command passed with the perturbation in place" ;;
        2 | 3) settle red 1 "red, the command exited $status" ;;
        124) settle budget 124 "budget stop, by a timeout inside the command, not evidence" ;;
        75 | 126 | 127)
            settle unrun "$status" "the command did not run, it exited $status, not evidence" ;;
    esac
    if [ "$status" -gt 128 ] && [ "$status" -le 192 ]; then
        settle killed "$status" "the command was ended by signal $((status - 128)), not evidence"
    fi
    settle red "$status" "red, the command exited $status"
}

seconds() {
    case "$2" in
        '' | *[!0-9]* | 0*)
            echo "perturb: $1 is '$2', which is not a positive number of seconds" >&2
            settle refused 2 "refused at $1, so nothing ran"
            ;;
    esac
}

parent() { ps -o ppid= -p $$ 2>/dev/null | tr -d ' '; }

# The substitution, in awk over the whole file as one record. The strings go in through the
# environment, where nothing in them is read as an escape. The separator is a byte no source holds,
# and the length is compared with the file's, so a file that does hold it, or a NUL an awk stops
# at, is refused rather than written back short.
substitute() {
    PERTURB_FIND="$find" PERTURB_REPLACE="$replace" LC_ALL=C awk \
        -v size="$(wc -c < "$file" | tr -d ' ')" -v where="$dir/where" '
        BEGIN { RS = "\001"; ORS = "" }
        NR == 1 { text = $0 }
        END {
            if (length(text) != size + 0) exit 9
            find = ENVIRON["PERTURB_FIND"]
            if (find == "") exit 7
            from = 1
            while ((at = index(substr(text, from), find)) > 0) {
                here = from + at - 1
                if (++count == 1) first = here
                before = substr(text, 1, here - 1)
                lines = lines (count > 1 ? ", " : "") (gsub(/\n/, "", before) + 1)
                from = here + 1
            }
            if (count == 0) exit 7
            if (count > 1) { print count " occurrences, at lines " lines > where; exit 8 }
            print substr(text, 1, first - 1)
            print ENVIRON["PERTURB_REPLACE"]
            print substr(text, first + length(find))
        }' < "$file" > "$dir/perturbed"
    case $? in
        0) return 0 ;;
        7) echo "perturb: the text to replace is not in $file" >&2 ;;
        8) echo "perturb: the text to replace is ambiguous in $file: $(cat "$dir/where")" >&2 ;;
        9) echo "perturb: $file is not text this can substitute in" >&2 ;;
        *) echo "perturb: awk could not substitute in $file" >&2 ;;
    esac
    echo "  looked for: $find" >&2
    settle refused 2 "refused at the substitution, which did not apply, so nothing ran"
}

# The command and all it started, by parent links, before any of them is signalled: once a process
# in the middle is gone, what it started is no longer below the command.
tree() {
    ps -A -o pid= -o ppid= | awk -v root="$1" '
        { above[$1] = $2 }
        END {
            for (p in above) {
                q = p
                for (n = 0; q != root && (q in above) && n < 1000; n++) q = above[q]
                if (q == root) print p
            }
        }'
}

# Those of its arguments still running. A zombie has ended and is only waiting to be collected.
running() {
    for p in "$@"; do
        kill -0 "$p" 2>/dev/null || continue
        case "$(ps -o stat= -p "$p" 2>/dev/null)" in
            '' | Z*) ;;
            *) echo "$p" ;;
        esac
    done
}

# TERM to the whole tree and not to the command alone: a shell waiting on a build runs its own trap
# only once the build has ended. And to a tree that is not moving: signalled one after another, a
# wrapper whose build died first went on to its next command, which had no signal coming, and was
# killed after the grace without giving its place back. So each is stopped, the tree is read again
# until nothing new is in it, and all of them have their TERM before any of them runs. KILL goes to
# what is left after the grace.
stop() {
    trap '' HUP INT TERM
    [ -n "$child" ] || [ "$launched" -eq 0 ] || child="${!:-}"
    # Nothing was started, which some shells say with a 0 in `$!`: the tree of 0 is the machine.
    [ "${child:-0}" -gt 0 ] || return 0
    # Unquoted on purpose, here and below: each is a list of process ids.
    stopping='' seen=none
    while [ "$stopping" != "$seen" ]; do
        seen="$stopping"
        stopping=$(tree "$child" | sort -n)
        kill -STOP $stopping 2>/dev/null
    done
    kill -TERM $stopping 2>/dev/null
    kill -CONT $stopping 2>/dev/null
    until=$(($(date +%s) + grace))
    while left=$(running $stopping) && [ -n "$left" ] && [ "$(date +%s)" -lt "$until" ]; do
        sleep 1
    done
    if [ -n "$left" ]; then
        for p in $left; do left="$left $(tree "$p")"; done
        kill -KILL $left 2>/dev/null
        sleep 1
        left=$(running $left)
        [ -z "$left" ] || echo "perturb: still running after SIGKILL: "$left >&2
    fi
    child=''
}

interrupted() {
    stop
    settle interrupted "$2" "interrupted by SIG$1, not evidence"
}

# Returns 1, with the file as it is and the bytes kept, where it could not put them back.
restore() {
    trap '' HUP INT TERM
    [ "$applied" -eq 1 ] || return 0
    applied=0
    if [ "$(cksum < "$dir/found" 2>/dev/null)" != "$sum" ]; then
        echo "perturb: RESTORE REFUSED for $file: the kept bytes, $dir/found, changed or are gone" >&2
        return 1
    fi
    # The command, or somebody else, wrote the file during the run. The bytes found still go back;
    # what was written is kept beside them, since it is in no other place.
    if [ -f "$file" ] && ! cmp -s "$file" "$dir/perturbed" && ! cmp -s "$file" "$dir/found"; then
        cp "$file" "$dir/written-meanwhile" && keep=1 &&
            echo "perturb: $file was written during the run; that text is in $dir/written-meanwhile" >&2
    fi
    if ! cp "$dir/found" "$file" 2>/dev/null || ! cmp -s "$dir/found" "$file"; then
        echo "perturb: RESTORE FAILED for $file: the bytes it had are in $dir/found" >&2
        return 1
    fi
    echo "perturb: restored $file from the captured bytes"
}

# The one way out: the kind, the exit status, the sentence.
settle() {
    keep=0
    settled="$1" code="$2" sentence="$3"
    if ! restore; then
        settled=unrestored code=3 keep=1
        sentence="NOT RESTORED, $file is not as it was found, not evidence"
    fi
    trap - EXIT
    case "$settled" in
        green | red) ;;
        *) [ -z "$inherited" ] || echo "$settled $code" > "$inherited" ;;
    esac
    [ -z "$dir" ] || [ "$keep" -eq 1 ] || rm -rf "$dir"
    echo "perturb: verdict: $sentence"
    exit "$code"
}

main "$@"
