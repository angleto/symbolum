#!/bin/sh
# A figure the code computes, moved by hand in a document, that the repair leaves where it is.
#
# `tools/rewrite-figures.sh` promises three things and each has a case. On a tree in step it changes
# nothing. On a tree where figures were moved it puts back the committed bytes, and the suites that
# were red are green when they are run again without it; three files are moved at once, a document, a
# spec's own literal and a document two modules further up, so that no one suite repairs them all.
# And a figure in a decision record stays as somebody left it, with the command red.
#
# Run it on a tree with nothing to commit: what is compared is the committed bytes. It builds the
# chain once and then runs nine builds. Where the machine queues its builds, put the queue in front of
# this file and `SYMBOLUM_BUILD_WRAPPER=env` in the environment, and it waits once.
set -u
ROOT=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/rewrite-figures}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

S=garden.xeno.symbolum
LIBRARY=modules/theories/src/test/scala/garden/xeno/symbolum/theories/LibrarySpec.scala
RECORD=docs/adr/0031-a-price-a-bound-chose-is-not-a-price-the-claim-asked-for.md
wrong=0

expect() { # what, what was got, what was wanted
    if [ "$2" = "$3" ]; then echo "  as written: $1"; else
        echo "  NOT AS WRITTEN: $1: got $2, wanted $3"
        wrong=$((wrong + 1))
    fi
}

suites() { # a log's name
    ./tools/sbt -batch "theories/testOnly $S.theories.LibrarySpec" > "$OUT/$1-library.log" 2>&1
    library=$?
    ./tools/sbt -batch "tactics/testOnly $S.tactics.FiguresSpec" > "$OUT/$1-figures.log" 2>&1
    figures=$?
    grep -h 'Tests: succeeded' "$OUT/$1-library.log" "$OUT/$1-figures.log" | sed 's/^/    /'
}

# Called by the nested perturbations below, with the three files moved.
if [ "${1:-}" = moved ]; then
    suites 1-before
    echo "$library $figures" > "$OUT/before"
    sh tools/rewrite-figures.sh > "$OUT/1-command.log" 2>&1
    echo $? > "$OUT/command"
    git diff --stat HEAD > "$OUT/diff"
    suites 1-after
    echo "$library $figures" > "$OUT/after"
    exit 0
fi

git diff --quiet HEAD || { echo "there are changes here that are not committed"; exit 2; }

echo "0. a tree in step"
sh tools/rewrite-figures.sh > "$OUT/0-command.log" 2>&1
expect "the command ends well" "$?" 0
expect "and changes nothing" "$(git diff --stat HEAD)" ""
suites 0-control
expect "and the suites are green" "$library $figures" "0 0"

echo "1. three figures moved by hand"
rm -f "$OUT/before" "$OUT/command" "$OUT/diff" "$OUT/after"
"$P" AGENTS.md "caller meant: of the library's " "caller meant: of the library's 1" -- \
    "$P" "$LIBRARY" "library.names.distinct.size shouldBe 1" "library.names.distinct.size shouldBe 2" -- \
    "$P" docs/evaluation.md " and it measured 625 then" "7 and it measured 625 then" -- \
    sh "$0" moved > "$OUT/1-perturb.log" 2>&1
expect "both suites are red before" "$(cat "$OUT/before")" "1 1"
expect "the command ends well" "$(cat "$OUT/command")" 0
expect "and leaves the committed bytes" "$(cat "$OUT/diff")" ""
expect "and both suites are green after" "$(cat "$OUT/after")" "0 0"

echo "2. a figure in a decision record"
"$P" "$RECORD" "the answer is that it stays at " "the answer is that it stays at 1" -- \
    sh -c 'before=$(cksum "$1"); sh tools/rewrite-figures.sh; code=$?; [ "$before" = "$(cksum "$1")" ] && echo "record: untouched"; exit $code' \
    sh "$RECORD" > "$OUT/2-record.log" 2>&1
expect "the command is red" "$?" 1
expect "the record is as it was left" "$(grep -c '^record: untouched' "$OUT/2-record.log")" 1
expect "and the failure says why" "$(grep -c 'is a dated record and is not rewritten' "$OUT/2-record.log" | sed 's/^[1-9][0-9]*$/some/')" some

expect "nothing is left of the perturbations" "$(git diff --stat HEAD)" ""
echo "expectations not met: $wrong"
[ "$wrong" -eq 0 ]
