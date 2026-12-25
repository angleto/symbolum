#!/bin/sh
# Run `tools/first-rung.sh` against a stub build tool, in every state its last lines distinguish.
#
# WHY STUBS. The states worth checking are a guard that fell, a build that broke before any test and
# a check that said nothing, and producing them for real means breaking the tree three times. What
# stubs do not cover is that the guards go red on a real defect and that the prover is not built on
# the way: `tools/verify/perturb-first-rung.sh` puts the recorded failures back one at a time.

set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
subject="$here/first-rung.sh"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT INT TERM

harness_name=first-rung-test
. "$here/test-harness.sh"

failures=0

# The stub answers by command: what it is asked first is the guards and what holds `runMain` is the
# count. The guards' lines are sbt's own, colours included, copied from a red run of `scan/test`.
cat > "$work/sbt" <<'STUB'
#!/bin/sh
printf '%s\n' "$*" >> "$STUB_CALLS"
esc=$(printf '\033')
case "$1" in
    scan/test)
        case "$STUB_GUARDS" in
            green) echo "[${esc}[0minfo${esc}[0m] ${esc}[36mTests: succeeded 78, failed 0, canceled 0, ignored 0, pending 0${esc}[0m" ;;
            red)
                echo "[${esc}[0minfo${esc}[0m] ${esc}[36mTests: succeeded 77, failed 1, canceled 0, ignored 0, pending 0${esc}[0m"
                echo "[${esc}[31merror${esc}[0m] Failed tests:"
                echo "[${esc}[31merror${esc}[0m] 	garden.xeno.symbolum.scan.StyleSpec"
                exit 1
                ;;
            broken)
                echo "[error] -- [E006] Not Found Error: modules/scan/src/test/scala/X.scala:3:4"
                exit 1
                ;;
            silent) ;;
        esac
        ;;
    *runMain*)
        case "$STUB_COUNTS" in
            green) echo "stale-count: no enumeration changed its number of cases since \`x\`, across 0 changed sources." ;;
            red)
                echo "docs/x.md:3: \`Refutation.Outcome\` went from 7 cases to 8 in this change, and this still says 7: y"
                echo "stale-count: 1 sentence(s) still say the old count, across 9 files of prose read."
                exit 1
                ;;
            silent) exit 1 ;;
        esac
        ;;
esac
STUB
chmod +x "$work/sbt"

run_case() {
    _guards=$1
    _counts=$2
    shift 2
    : > "$work/calls"
    status=0
    report=$(STUB_CALLS="$work/calls" STUB_GUARDS="$_guards" STUB_COUNTS="$_counts" \
        FIRST_RUNG_SBT="$work/sbt" sh "$subject" "$@" 2>&1) || status=$?
}

echo "$harness_name: each check, in each state"

run_case green green
holds "green guards say how many tests passed" "guards over the text are green, 78 tests"
holds "and the counts are green beside them" "written in prose are green"
lacks "and nothing is red" "RED"
check "and the exit status is 0" "$status" "0"
report=$(cat "$work/calls")
holds "with no argument the change is read from the commit before" "StaleCount HEAD~1$"
lacks "and nothing it runs names a module the prover is in" "theories\|tactics\|kernel\|logic"

run_case red green
holds "a fallen guard is named" "first-rung: RED: StyleSpec\."
holds "and the other check is asked all the same" "written in prose are green"
check "and the exit status is 1" "$status" "1"

run_case green red
holds "a stale count is red under its own name" "first-rung: RED: StaleCount"
holds "beside guards that are green" "guards over the text are green"
check "and the exit status is 1 here too" "$status" "1"

run_case broken green
holds "a source that does not compile is a guard nobody asked" "THE GUARDS WERE NOT ASKED"
lacks "and not a guard that fell" "RED"
check "and is not a pass" "$status" "1"

# The one a reader would believe: the build ends well and ran nothing.
run_case silent green
holds "a build that ends well with no test in its log is not a pass" "THE GUARDS WERE NOT ASKED"
check "whatever it exited with" "$status" "1"

run_case green silent
holds "a count that said nothing was not asked" "THE COUNTS WERE NOT ASKED"
check "and is not a pass either" "$status" "1"

run_case green green --event push before=abc base=
report=$(cat "$work/calls")
holds "what CI passes reaches the count as it was written" "StaleCount --event push before=abc base=$"

summarise
