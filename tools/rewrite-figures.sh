#!/bin/sh
# Put every figure and generated page the code can compute back in step with the code.
#
#     sh tools/rewrite-figures.sh
#
# WHY THIS EXISTS. A lemma added to the library moves a generated page, two counts in a spec and
# seven numbers in two documents, and the suites that hold them each fail naming one. On 2026-12-15
# that was four red tests on a pull request whose mathematics was right.
#
# WHAT IT REWRITES, in one build:
#
#   - the generated pages, by the commands their own failures name;
#   - the figures inside sentences, by running the suites that hold them with a variable set. The
#     sentence, the document and the number stay where the suite states them: `Figures` in
#     `modules/scan` says how, and what it refuses.
#
# WHAT IT LEAVES, and the difference is the one `AGENTS.md` draws between three kinds of figure:
#
#   - a photograph: a decision record, a release note, a measurement with its date. A live figure
#     quoted in a record is reported and stays red, because there it is the decision's;
#   - a figure nobody can compute again, which has one declaration in the code and is typed there;
#   - what the prover reaches: `ProposeSpec`, `RediscoverySpec` and `ReachSpec` count verdicts over a
#     corpus, and there a number that moved is the finding. Somebody has to read it.
#
# IT PROVES NOTHING. The suites it runs are told to write instead of to refuse, so their green is not
# one: read the diff, then run them again without this.
#
# `tools/rewrite-figures-test.sh` holds the verdict against stubs, and holds the two lists below
# against the tree, so that a generator or a suite added later cannot be missing from them unseen.

set -u

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)

# Overridable for the test beside this and read nowhere else.
SBT="${REWRITE_FIGURES_SBT:-$here/sbt}"
root="${REWRITE_FIGURES_ROOT:-$(dirname -- "$here")}"

p=garden.xeno.symbolum

work=$(mktemp -d) || { echo "rewrite-figures: cannot create a working directory" >&2; exit 2; }
trap 'rm -rf "$work"' EXIT
trap 'exit 143' INT TERM

contents() { (cd "$root" && git ls-files -z | xargs -0 cksum 2>/dev/null) | sort; }

contents > "$work/before"
[ -s "$work/before" ] || { echo "rewrite-figures: $root holds no file git tracks" >&2; exit 2; }

# The pages first: a sentence that quotes one is measured, never read off it, so nothing depends on
# the order, and a suite that stops the build then stops it with the pages already written.
{
    SYMBOLUM_REWRITE_FIGURES=1 "$SBT" -batch \
        "mark/runMain $p.mark.Mark" \
        "theories/runMain $p.theories.Lemmas" \
        "theories/runMain $p.theories.Register" \
        "theories/runMain $p.theories.Theorems" \
        "theories/runMain $p.theories.Examples" \
        "theories/runMain $p.theories.Guide" \
        "theories/runMain $p.theories.Foundation" \
        "tactics/Test/runMain $p.tactics.Evaluation" \
        "published/runMain $p.published.Published" \
        "logic/testOnly $p.logic.ClassicalSpec" \
        "theories/testOnly $p.theories.LibrarySpec $p.theories.RingCostSpec" \
        "tactics/testOnly $p.tactics.FiguresSpec $p.tactics.VolumeSpec $p.tactics.PropositionalRouteSpec" 2>&1
    echo $? > "$work/status"
} | tee "$work/log"
status=$(cat "$work/status")

contents > "$work/after"
comm -13 "$work/before" "$work/after" | cut -d' ' -f3- > "$work/touched"

echo
echo "rewrite-figures: -------------------------------------------------------"
if [ -s "$work/touched" ]; then
    echo "rewrite-figures: rewritten, and to be read in the diff before they are believed:"
    sed 's/^/rewrite-figures:   /' "$work/touched"
    sed -n 's/^.*figures: \(.* -> .*\)$/rewrite-figures:     \1/p' "$work/log"
else
    echo "rewrite-figures: no file changed."
fi
if [ "$status" -ne 0 ]; then
    echo "rewrite-figures: STOPPED: the build exited $status, and what it had not reached is as it was."
    echo "rewrite-figures: The failure above says why. A figure in a dated record ends here too, and"
    echo "rewrite-figures: is a person's to change."
    echo "rewrite-figures: -------------------------------------------------------"
    exit 1
fi
[ -s "$work/touched" ] || echo "rewrite-figures: Every figure it knows already says what the code says."
echo "rewrite-figures: -------------------------------------------------------"
