#!/bin/sh
# Run `tools/rewrite-figures.sh` against a stub build tool, and hold its lists against the tree.
#
# The stub answers for the three ends the last lines distinguish. The second half is the one that
# ages: a generator or a suite the command does not run is a figure it leaves stale while saying that
# every figure it knows is right, so what the tree holds is looked for in the command.

set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repository=$(dirname -- "$here")
subject="$here/rewrite-figures.sh"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT INT TERM

harness_name=rewrite-figures-test
. "$here/test-harness.sh"

failures=0

tree="$work/tree"
mkdir -p "$tree"
git_q -C "$tree" init
echo "the library holds 1302 entries" > "$tree/naming.md"
echo "a photograph" > "$tree/record.md"
git_q -C "$tree" add .

cat > "$work/sbt" <<'STUB'
#!/bin/sh
printf '%s\n' "$SYMBOLUM_REWRITE_FIGURES" > "$STUB_SEEN"
case "$STUB_DOES" in
    nothing) ;;
    moves)
        echo "the library holds 1303 entries" > "$STUB_TREE/naming.md"
        echo "[info] figures: naming.md: 1302 -> 1303, in: the library holds 1303 entries"
        ;;
    stops)
        echo "the library holds 1303 entries" > "$STUB_TREE/naming.md"
        exit 1
        ;;
esac
STUB
chmod +x "$work/sbt"

run_case() {
    echo "the library holds 1302 entries" > "$tree/naming.md"
    status=0
    report=$(STUB_DOES="$1" STUB_TREE="$tree" STUB_SEEN="$work/seen" REWRITE_FIGURES_SBT="$work/sbt" \
        REWRITE_FIGURES_ROOT="$tree" sh "$subject" 2>&1) || status=$?
}

echo "$harness_name: the verdict, in each state"

run_case nothing
holds "a tree in step changes nothing and says so" "rewrite-figures: no file changed"
holds "and says what that means" "already says what the code says"
check "and the exit status is 0" "$status" "0"
check "the suites are told to write" "$(cat "$work/seen")" "1"

run_case moves
holds "a file that changed is named" "rewrite-figures:   naming.md$"
holds "with the figure that moved in it" "rewrite-figures:     naming.md: 1302 -> 1303, in"
lacks "and one that did not is not" "record.md"
check "and the exit status is 0 there too" "$status" "0"

run_case stops
holds "a build that stopped is said to have stopped" "rewrite-figures: STOPPED: the build exited 1"
holds "and what it had already written is still named" "rewrite-figures:   naming.md$"
lacks "and nothing says that every figure is right" "already says"
check "and the exit status is 1" "$status" "1"

echo "$harness_name: the lists, against the tree"

# Everything that writes a page: through the shared mechanism, or by a splice of its own.
# A page of `theories` is written through the one program that shares its chain, read here as a line of
# the command for each generator that program calls.
pages=modules/theories/src/test/scala/garden/xeno/symbolum/theories/Pages.scala
report=$(cat "$subject"
    sed -n 's|^ *\([A-Za-z]*\)\.main(Array\.empty)$|"through Pages: runMain $p.theories.\1"|p' "$repository/$pages")
holds "the program that writes the pages of theories is run" 'runMain \$p\.theories\.Pages"'
generators=$(cd "$repository" && git grep -lE 'Generated\.run\(|Files\.write\(.*(Document|path)\)?, ' -- 'modules/*.scala' |
    sed 's|.*/||; s|\.scala$||' | grep -v '^Generated$\|Spec$' | sort -u)
for generator in $generators; do
    holds "the page $generator writes is rewritten" "runMain \$p\.[a-z]*\.$generator\""
done
# The control for that search: two that write in two ways, and enough of them.
check "the search finds the one with a splice of its own" "$(echo "$generators" | grep -cx Register)" "1"
check "and the one with the shared mechanism" "$(echo "$generators" | grep -cx Lemmas)" "1"

suites=$(cd "$repository" && git grep -lE 'figures"' -- 'modules/*Spec.scala' |
    sed 's|.*/||; s|\.scala$||' | grep -v '^HeldFiguresSpec$' | sort -u)
for suite in $suites; do
    holds "the figures $suite holds are rewritten" "\$p\.[a-z]*\.${suite}[ \"]"
done
check "the search finds the suite the command was asked for by" "$(echo "$suites" | grep -cx LibrarySpec)" "1"

summarise
