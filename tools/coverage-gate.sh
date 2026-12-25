#!/bin/sh
# Run the coverage gate, and say which of three things happened rather than leaving one of them
# silent.
#
# WHY THIS EXISTS. The gate is `clean coverage testFull coverageReport`, a SEQUENCE, and sbt stops at
# the first command that fails. So `coverageReport` does not run when `test` is red, and the log
# says nothing about the floors having gone unasked: sixteen minutes and forty-six seconds of a
# run that did not measure the thing it was launched for, reading as a test failure. Measured
# again on 2026-09-19 in a second shape, a run killed at `sbt-exit = 143` after nine of ten
# modules had reported: `grep -icE "coveragereport|coverage minimum|scoverage"` over its 4068
# lines of log returned **0**, against 11 for the run that finished twenty minutes later.
#
# **The absence of `Coverage is below` is not a pass, it is an instrument that did not read.** A
# reader who greps for that line and does not find it concludes the floors held, and in both
# shapes above the floors neither held nor fell: they were never asked. That is the distinction
# `Refutation` keeps between its answers one floor down, and this file is it at the build.
#
# THE THREE ANSWERS, which is the whole of what this adds:
#
#   - the floors were asked and they held
#   - the floors were asked and one fell            (sbt says which; the reports are on disk)
#   - THE FLOORS WERE NEVER ASKED                   (a red suite, or a run that did not finish)
#
# WHAT DECIDES WHICH, and it is not the exit code. A report is written per module by
# `coverageReport`, so a report of this run's own vintage is the evidence that the command ran at
# all. The exit code then separates the first two. Read the other way round the exit code says
# nothing: a run killed before `coverageReport` and a run whose floor fell are both non-zero.
#
# WHAT IT DOES NOT DO. It does not rerun anything, it does not lower a floor, and it does not
# recover a lost measurement. `tools/sbt coverage coverageReport` without `clean` and without
# `test` builds the report from whatever instrumented data is on disk, which is how a run that
# died in `tactics` is salvaged; that is a thing to do by hand, with the checks card f18d03d2
# lists, and not something a gate should do behind a reader's back.
#
# WHAT IT DOES NOT ASK, which is the other half of the coverage question and has had a gate of its
# own since 2026-09-19. Every floor this enforces is on a module's AVERAGE, so it answers "is this
# module covered" and says nothing about whether the twenty statements a change just added are
# among the fourteen hundred the floor permits to be uncovered. `tools/coverage-delta.sh` is the
# one that asks that, at a floor of 90, and `docs/adr/0035` is the decision and the measurement.
# It reads the reports THIS script's run leaves on disk and starts no build of its own, so it
# costs nothing extra and has nothing to read when this one did not finish.
#
# Neither is the other's replacement and that record refuses the trade in both directions: a
# module can drift down while every individual change is well covered, which only a floor on the
# average sees, and a change can add badly covered code inside a module that is comfortably above
# its floor, which only the delta sees. CI runs the two in the same job, one after the other.
#
# TWO WAYS TO CALL IT.
#
#     sh tools/coverage-gate.sh             runs the gate and ends on the verdict
#     sh tools/coverage-gate.sh --verdict   runs nothing, and says what a gate that is over left
#
# The second is for a caller that outlives the first, which on the CI runner is a step of its own.
# The trap below covers a supervisor that signals this script and waits for it. A cancelled job is
# not that: of the sixteen coverage jobs the time limit took between 2026-11-06 and 2026-12-22 not
# one log carries a line of the verdict, while the step after the gate, which always runs, ran in
# all sixteen. So the verdict that has to survive the run is asked from outside it, and the rule
# that chooses the sentence stays here, in one function that both ways call.
#
# What the two share is a directory named by `COVERAGE_GATE_STATE`: the gate leaves there the file
# its reports have to be newer than, and the build's exit status once there is one. Without the
# variable the gate keeps its marker in a temporary file and removes it, and nothing is left to ask.
#
# `tools/coverage-gate-test.sh` holds every branch of this against stubs, and CI runs it.

set -u

# why: anything unknown is refused rather than ignored, because what an ignored word starts is the
# gate, a build of most of an hour.
mode=${1:-gate}
case "$mode" in
    gate | --verdict) ;;
    *)
        echo "coverage-gate: $1 is not a thing this does. No argument runs the gate, and" >&2
        echo "coverage-gate: --verdict says what a gate that is over left." >&2
        exit 2
        ;;
esac

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$here/.." && pwd)

# The build tool is asked for through `tools/sbt`, which is where the decision about the machine's
# cap lives. Overridable so the test beside this can hand it a stub; the variable is read nowhere
# else and is not a thing a person uses.
SBT="${COVERAGE_GATE_SBT:-$here/sbt}"

# A marker file rather than a timestamp in a variable, because `find -newer` compares against a
# file and every shell's `stat` spells the other comparison differently. It is created before the
# build and is what "of this run's own vintage" means.
state=${COVERAGE_GATE_STATE:-}
if [ "$mode" = --verdict ]; then
    if [ -z "$state" ]; then
        echo "coverage-gate: --verdict reads what a gate left in the directory COVERAGE_GATE_STATE" >&2
        echo "coverage-gate: names, and it names none, so there is no run to speak about." >&2
        exit 2
    fi
    marker="$state/started"
elif [ -n "$state" ]; then
    marker="$state/started"
    # The status of an earlier gate goes first, so that a run cut short cannot inherit it.
    { mkdir -p "$state" && rm -f "$state/exit-status" && : > "$marker"; } ||
        { echo "coverage-gate: cannot write under $state" >&2; exit 2; }
else
    marker=$(mktemp) || { echo "coverage-gate: cannot create a marker file" >&2; exit 2; }
fi
cleanup() { [ -n "$state" ] || rm -f "$marker"; }

# WHICH MODULES ARE EXPECTED, asked of the disk rather than read from a list, for the reason
# `fatalWarnings` gives about the same question: a module added without an entry in a list is
# exactly the module nobody notices is unmeasured. Every directory under `modules/` with a
# `src/main` produces a report; `aggregate` has no sources and produces none.
expected() {
    _n=0
    for _d in "$root"/modules/*/; do
        [ -d "$_d/src/main" ] || continue
        _n=$((_n + 1))
    done
    echo "$_n"
}

fresh() {
    # why: `find` prints nothing and exits non-zero when `modules/` does not exist, which is a
    # checkout this script has no business running in; the count of zero is the right answer and
    # is reported as "never asked" below, which names the situation better than a stack of errors.
    # A marker that does not exist is the same answer for the same reason: no gate started here.
    #
    # sbt 2 writes every project's output under the build's own `target/out`, in a directory named
    # after the project (`modules/core` is `symbolum-core`), where sbt 1 wrote under each module.
    find "$root"/target/out/jvm/scala-*/symbolum-*/scoverage-report/scoverage.xml \
        -newer "$marker" 2>/dev/null | grep -c . || :
}

# THE VERDICT IS PRINTED ON EVERY PATH, including the signal paths, which is the half that covers
# a run the supervising harness takes away. Without the trap, the one shape where the answer is
# most needed -- the run that did not finish -- is the one shape that prints nothing.
#
# It returns 0 for the one answer that is a pass and 1 for the rest, which `--verdict` exits with.
verdict() {
    _held=1
    _got=$(fresh)
    _want=$(expected)
    echo
    echo "coverage-gate: ------------------------------------------------------------"
    if [ "$_got" -eq 0 ]; then
        echo "coverage-gate: THE FLOORS WERE NEVER ASKED. No module wrote a coverage report in"
        echo "coverage-gate: this run, so \`coverageReport\` did not run: the sequence stopped"
        echo "coverage-gate: before it. This is NOT a pass and is not a floor falling; nothing"
        echo "coverage-gate: about coverage was measured. Look above for a red suite, or for a"
        echo "coverage-gate: log that ends mid-sentence because the run was killed."
        echo "coverage-gate: To build the report from the data already on disk, without paying"
        echo "coverage-gate: for the suite again: tools/sbt coverage coverageReport"
    elif [ "$_got" -lt "$_want" ]; then
        echo "coverage-gate: THE FLOORS WERE ASKED OF $_got MODULE(S) OF $_want. The run did not"
        echo "coverage-gate: reach the end, so the modules with no report of this vintage were"
        echo "coverage-gate: not measured and are not passing. Whatever verdict appears above is"
        echo "coverage-gate: about the $_got that reported."
    elif [ -z "$status" ]; then
        echo "coverage-gate: every one of the $_want modules wrote its report and the run was cut"
        echo "coverage-gate: before the build gave its exit status, so whether every floor was"
        echo "coverage-gate: asked is not known. This is NOT a pass. Look above for a rate below"
        echo "coverage-gate: its floor."
    elif [ "$status" -eq 0 ]; then
        _held=0
        echo "coverage-gate: the floors were asked of all $_want modules and they held."
    else
        echo "coverage-gate: the floors were asked of all $_want modules and the build exited"
        echo "coverage-gate: $status. A floor fell: the line above names the rate and the floor,"
        echo "coverage-gate: and target/out/jvm/scala-*/symbolum-*/scoverage-report/ says which module."
    fi
    echo "coverage-gate: ------------------------------------------------------------"
    return "$_held"
}

# ASKED FROM OUTSIDE. On a GitHub runner the answer also goes where a reader meets the run before
# its log: an annotation when it is not a pass, and the job's summary either way. Both are made out
# of the verdict's own lines, so there is no second wording of it to keep in step.
if [ "$mode" = --verdict ]; then
    status=$(cat "$state/exit-status" 2>/dev/null) || status=
    said=$(verdict)
    held=$?
    printf '%s\n' "$said"
    words=$(printf '%s\n' "$said" | sed -n 's/^coverage-gate: \([^-]\)/\1/p' | tr '\n' ' ')
    if [ "${GITHUB_ACTIONS:-}" = true ] && [ "$held" -ne 0 ]; then
        echo "::error title=coverage-gate::$words"
    fi
    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
        printf '### The coverage floors\n\n%s\n' "$words" >> "$GITHUB_STEP_SUMMARY"
    fi
    exit "$held"
fi

# `status` is set before the traps can fire so that a signal arriving during the build finds it
# defined under `set -u`. 143 is what a SIGTERM leaves, which is the code the run measured on
# 2026-09-19 came back with.
status=143
on_signal() {
    echo "coverage-gate: interrupted" >&2
    verdict
    cleanup
    exit 143
}
trap on_signal INT TERM

# `testFull` and not `test`: under sbt 2 `test` runs what a change touched, and a floor is a
# property of the whole suite's coverage, so the gate asks for the whole suite whatever `test`
# means at the prompt.
"$SBT" clean coverage testFull coverageReport
status=$?
[ -z "$state" ] || echo "$status" > "$state/exit-status"

verdict
cleanup
exit "$status"
