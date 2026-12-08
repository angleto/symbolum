#!/bin/sh
# Every commit a push added states its intent: `tools/commit_intent.py` over each of them.
#
#     sh tools/commit-intent.sh BEFORE AFTER
#
# BEFORE and AFTER are the push's `github.event.before` and the commit pushed. Every commit here is
# asked for a `Change:` trailer, and the commit-msg hook installed where commits are written refuses
# one without it; but a local hook is bypassed by `git -c core.hooksPath=...`, and on 2026-12-07 seven commits reached a branch
# that way, through an old copy of the hooks that ran another check only. This run is the one that
# cannot be bypassed.
#
# WHAT IS NOT READ. Every commit reachable from the floor, `7d5f8b0c`. It is the last commit written
# without the trailer: every one before the agreement existed, and seven after it. A floor that is
# a range's lower end does not do this. When the branch carrying those seven is merged into a line
# and the line pushed, BEFORE is the line's old tip and `BEFORE..AFTER` holds all seven; their
# merge base with the floor is an ancestor of every one of them, so it excludes none. So the
# commits are listed with `^floor` beside the range, and each is checked on its own, since the
# check takes one range and the exclusion cannot be written inside it.
#
# A NEW REF has forty zeros for BEFORE, or a BEFORE this clone does not hold. The range is then the
# work since the last tag reachable from AFTER's parent, and everything AFTER has when there is no
# such tag, always without what the floor reaches.
#
# THREE ANSWERS, and the third is not the first. Every commit read states its intent: 0. One does
# not: 1. Nothing was left to read, every new commit being a merge or under the floor: 0, said by
# name, because the check itself exits 2 when it examines nothing and that 2 must never pass for
# an answer. A floor this clone does not hold is a refusal (2), since without it every old commit
# would be read and the run would go red on history rather than on the push.
#
# `COMMIT_INTENT_FLOOR` replaces the floor, for `tools/commit-intent-test.sh` and nothing else.

set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: sh tools/commit-intent.sh BEFORE AFTER" >&2
    exit 2
fi

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
floor=${COMMIT_INTENT_FLOOR:-7d5f8b0c5033cee07264b4cc44f73367a178970e}
before=$1
after=$2

if ! git cat-file -e "$floor^{commit}" 2>/dev/null; then
    echo "commit-intent: cannot check: the floor $floor is not in this clone, so every commit written before the trailer existed would be read; fetch the whole history (fetch-depth: 0)" >&2
    exit 2
fi
if ! git cat-file -e "$after^{commit}" 2>/dev/null; then
    echo "commit-intent: cannot check: $after is not a commit of this clone" >&2
    exit 2
fi

if git cat-file -e "$before^{commit}" 2>/dev/null; then
    from="^$before"
    said="what the push added after $before"
elif tag=$(git describe --tags --abbrev=0 "$after^" 2>/dev/null); then
    from="^$tag"
    said="a new ref: the work since $tag"
else
    from=""
    said="a new ref with no tag behind it: everything $after has"
fi

# shellcheck disable=SC2086
commits=$(git rev-list --no-merges "$after" $from "^$floor")

if [ -z "$commits" ]; then
    echo "commit-intent: nothing to read in $said: every commit is a merge or reachable from the floor $floor"
    exit 0
fi

failed=0
read=0
for commit in $commits; do
    read=$((read + 1))
    status=0
    python3 "$here/commit_intent.py" --range "$commit^..$commit" || status=$?
    if [ "$status" -ne 0 ]; then
        failed=$((failed + 1))
    fi
done

if [ "$failed" -ne 0 ]; then
    echo "commit-intent: $failed of $read commit(s) in $said do not state their intent" >&2
    exit 1
fi
echo "commit-intent: $read commit(s) in $said, every one stating its intent"
