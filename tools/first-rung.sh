#!/bin/sh
# The guards that read the repository's own text, before anything that needs the prover.
#
#     sh tools/first-rung.sh                 before a commit; a count is compared with HEAD~1
#     sh tools/first-rung.sh <revision>      the same, compared with the revision a branch left from
#     sh tools/first-rung.sh --event NAME before=SHA base=SHA       what the first job of CI runs
#
# WHY THIS EXISTS. Of the ten failures of CI between 2026-11-01 and 2026-12-22 that were a defect of
# the change, every one was a guard over the repository's text or a figure written down, and seven
# were guards this runs: a comment in another language, red on four pushes in a row over 39 hours, a
# refusal nobody had classified, a `var`, a sentence counting an enumeration's old cases. Each takes
# seconds and each was reported after the chain had been built and the modules under it tested.
#
# WHAT IT RUNS, and it holds no rule of its own:
#
#   - the tests of `scan`, the module that depends on nothing, where those guards live. They are the
#     same classes `tools/sbt test` runs, so passing here is a part of passing there.
#   - `StaleCount`, which compares a change rather than a tree and so is a command and not a test.
#
# WHAT IT CANNOT SEE, because each needs what this is quick for not building: a figure the prover
# computes, which is `LibrarySpec` and the specs beside it and wants `theories`; a documentation
# link nothing resolves, which scaladoc finds; and the coverage of a change, which wants reports. It
# is a way to hear sooner and `tools/sbt test` keeps the last word.
#
# BOTH ARE ASKED whichever way the first went, since they are different findings, and the last lines
# say which of three things each was: green, red with the suites that fell, or not asked. A run whose
# log holds no test that passed is the third and not the first, whatever it exited with.
#
# `tools/first-rung-test.sh` holds every branch of this against stubs, and CI runs it.

set -u

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

# Overridable for the test beside this and read nowhere else.
SBT="${FIRST_RUNG_SBT:-$here/sbt}"

work=$(mktemp -d) || { echo "first-rung: cannot create a working directory" >&2; exit 2; }
trap 'rm -rf "$work"' EXIT
trap 'exit 143' INT TERM

# why: the exit status goes through a file because `sh` gives a pipeline the status of its last
# command, which here is `tee`.
ask() {
    _log="$work/$1"
    shift
    { "$SBT" "$@" 2>&1; echo $? > "$_log.status"; } | tee "$_log"
    status=$(cat "$_log.status")
}

ask guards scan/test
guards=$status
esc=$(printf '\033')
plain() { sed "s/${esc}\[[0-9;]*m//g" "$work/$1"; }
passed=$(plain guards | sed -n 's/.*Tests: succeeded \([0-9][0-9]*\), failed.*/\1/p' | tail -1)
fell=$(plain guards | sed -n 's/^\[error\][[:space:]]*garden\.xeno\.symbolum\.scan\.\([A-Za-z]*\)[[:space:]]*$/\1/p' | sort -u | tr '\n' ' ')

ask counts "scan/Test/runMain garden.xeno.symbolum.scan.StaleCount ${*:-HEAD~1}"
counts=$status
asked=$(plain counts | grep -c 'stale-count: ')

red=0
echo
echo "first-rung: ------------------------------------------------------------"
if [ "$guards" -eq 0 ] && [ "${passed:-0}" -gt 0 ]; then
    echo "first-rung: the guards over the text are green, $passed tests."
elif [ -n "$fell" ]; then
    red=1
    echo "first-rung: RED: ${fell% }. The failure above names the file."
else
    red=1
    echo "first-rung: THE GUARDS WERE NOT ASKED. The build exited $guards and no test of theirs"
    echo "first-rung: reported, so this is not a pass and names no guard: look above for a source"
    echo "first-rung: that does not compile, or for a build that did not start."
fi
if [ "$counts" -eq 0 ] && [ "$asked" -gt 0 ]; then
    echo "first-rung: the counts of enumerations written in prose are green."
elif [ "$counts" -ne 0 ] && [ "$asked" -gt 0 ]; then
    red=1
    echo "first-rung: RED: StaleCount. The line above names the file and the sentence, or says why"
    echo "first-rung: the change could not be read."
else
    red=1
    echo "first-rung: THE COUNTS WERE NOT ASKED. StaleCount said nothing and the build exited $counts."
fi
echo "first-rung: ------------------------------------------------------------"
exit "$red"
