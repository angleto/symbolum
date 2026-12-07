#!/bin/sh
# Run `commit-intent.sh` against a repository built for the purpose, one push per answer.
#
# The case that decided the shape of the subject is the merge: a branch whose commits lack the
# trailer and sit under the floor, merged into a line and pushed, must pass, and the same push
# carrying one more commit without the trailer must fail. A floor written as the lower end of the
# range passes the first only by also missing the second, or fails the first; so both are here.

set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
subject="$here/commit-intent.sh"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT INT TERM

harness_name=commit-intent-test
. "$here/test-harness.sh"

failures=0
zeros=0000000000000000000000000000000000000000

# The line: one commit without the trailer, before the agreement, tagged.
cd "$work"
git_q init -q
git_q commit -q --allow-empty -m "an old commit, before the agreement"
git_q tag 1.0.0
line_old=$(git rev-parse HEAD)

# The branch carrying the commits under the floor: two without the trailer, the last the floor.
git_q checkout -q -b undeclared
git_q commit -q --allow-empty -m "undeclared one"
git_q commit -q --allow-empty -m "undeclared two"
floor=$(git rev-parse HEAD)
export COMMIT_INTENT_FLOOR="$floor"

# A commit on top of the floor that states its intent, and the merge into the line.
git_q commit -q --allow-empty -m "declared on the branch

Change: feature"
git_q checkout -q 7.0
git_q merge -q --no-ff undeclared -m "merge the branch"
merged=$(git rev-parse HEAD)

run() {
    status=0
    report=$(sh "$subject" "$1" "$2" 2>&1) || status=$?
}

echo "a merge carrying the commits under the floor"
run "$line_old" "$merged"
check "it passes" "$status" 0
holds "it read the one commit above the floor" "1 commit(s)"
lacks "it read none under it" "undeclared"

echo "the same push with one more commit without the trailer"
git_q commit -q --allow-empty -m "new and undeclared"
run "$line_old" "$(git rev-parse HEAD)"
check "it fails" "$status" 1
holds "it says how many of how many" "1 of 2 commit(s)"

echo "a push of nothing but a merge of commits under the floor"
git_q reset -q --hard "$merged"
git_q checkout -q -b only-floor "$line_old"
git_q merge -q --no-ff "$floor" -m "merge the floor alone"
run "$line_old" "$(git rev-parse HEAD)"
check "it passes" "$status" 0
holds "and says nothing was read, by name" "nothing to read"
git_q checkout -q 7.0

echo "a new ref, BEFORE forty zeros, with a tag behind it"
git_q checkout -q -b fresh
git_q commit -q --allow-empty -m "declared on a new ref

Change: feature"
run "$zeros" "$(git rev-parse HEAD)"
check "it passes" "$status" 0
holds "it names the tag it read from" "since 1.0.0"
git_q commit -q --allow-empty -m "undeclared on a new ref"
run "$zeros" "$(git rev-parse HEAD)"
check "an undeclared commit on it fails" "$status" 1

echo "a floor this clone does not hold"
COMMIT_INTENT_FLOOR=1111111111111111111111111111111111111111
run "$line_old" "$merged"
check "it refuses rather than reading all history" "$status" 2
holds "and says why" "not in this clone"

summarise
