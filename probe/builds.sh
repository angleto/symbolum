#!/bin/bash
# Two builds on one machine. The second is the first with one line of the checker changed, so that whose answer
# a caller got can be read in it. From the root of a checkout: builds.sh ONE OTHER PROBE OUT, two source trees, OTHER changed.
set -u
ONE=$(cd "$1" && pwd); OTHER=$(cd "$2" && pwd); PROBE=$(cd "$3" && pwd); O=$4; mkdir -p "$O"; . "$PROBE/lib.sh"
ST=target/out/jvm/scala-3.3.5/symbolum-dist/universal/stage
rm -rf /tmp/inst; mkdir -p /tmp/inst; cp -r "$ONE/$ST" /tmp/inst/one; cp -r "$OTHER/$ST" /tmp/inst/other; cp -r /tmp/inst/other /tmp/inst/other-again
export XDG_RUNTIME_DIR=$(mktemp -d /tmp/run-XXXX); D=$(mktemp -d /tmp/docs-XXXX); cd "$D"
printf 'theorem WRONG : !x:real. x = x + 1\nproof\n  fix x\n  by ring\nqed\n' > Wrong.sym
q() { local who=$1; shift; /tmp/inst/$who/bin/symbolum-recheck "$@"; }
up() { ( cd / && exec /tmp/inst/$1/bin/symbolum-recheck --serve ) 2> "$O/$1.err" & pid=$!; until q $1 --status 2>/dev/null | grep -q ': ready'; do kill -0 $pid 2>/dev/null || { cat "$O/$1.err"; return 1; }; sleep 1; done; }
whose() { grep -q 'ANOTHER BUILD' "$1" && echo other || echo one; }
echo "== the jars that differ"; diff <(cd /tmp/inst/one/lib && sha256sum * ) <(cd /tmp/inst/other/lib && sha256sum *)
echo "== the cold answers"; for w in one other; do /tmp/inst/$w/bin/symbolum-check Wrong.sym > "$O/cold-$w"; echo "$w: status $?, $(head -1 "$O/cold-$w")"; done; [ "$(whose "$O/cold-one")$(whose "$O/cold-other")" = oneother ]; ok $? "whose answer it is can be read in it"
echo "== only the other is up, and one asks"; up other; other=$pid; ls "$XDG_RUNTIME_DIR/symbolum"
q one Wrong.sym > "$O/a" 2> "$O/a.err"; rc=$?; cat "$O/a.err"; [ $rc = 1 ] && cmp -s "$O/a" "$O/cold-one"; ok $? "one is not answered by the other"
q one --stop; [ $? = 1 ]; ok $? "nor can it stop it"
q other Wrong.sym > "$O/b" 2> "$O/b.err"; rc=$?; cmp -s "$O/b" "$O/cold-other" && [ ! -s "$O/b.err" ]; ok $? "the other is, by its own"
echo "== the socket of one laid over by the other's: the first message has to tell them apart"
q one --status 2>&1 | tail -1
echo "== both up"; up one; one=$pid; for i in 1 2 3; do q one Wrong.sym > "$O/a$i" 2>&1 & a=$!; q other Wrong.sym > "$O/b$i" 2>&1 & b=$!; wait $a; wait $b; cmp -s "$O/a$i" "$O/cold-one" && cmp -s "$O/b$i" "$O/cold-other"; ok $? "each its own, round $i"; done
S1=$(q one --status | sed -E 's/.*build ([0-9a-f]+):.*/\1/'); S2=$(q other --status | sed -E 's/.*build ([0-9a-f]+):.*/\1/'); fact "builds $S1 and $S2"
kill -9 $one; wait $one 2>/dev/null; rm -f "$XDG_RUNTIME_DIR/symbolum/$S1.sock"; ln "$XDG_RUNTIME_DIR/symbolum/$S2.sock" "$XDG_RUNTIME_DIR/symbolum/$S1.sock" 2>/dev/null || ln -s "$S2.sock" "$XDG_RUNTIME_DIR/symbolum/$S1.sock"
q one Wrong.sym > "$O/c" 2> "$O/c.err"; cat "$O/c.err"; cmp -s "$O/c" "$O/cold-one" && grep -q 'keeps another build' "$O/c.err"; ok $? "led to the other's socket under its own name, one is refused there and checks by itself"
rm -f "$XDG_RUNTIME_DIR/symbolum/$S1.sock"
echo "== the same bytes installed twice are one build"; q other-again Wrong.sym > "$O/d" 2> "$O/d.err"; cmp -s "$O/d" "$O/cold-other" && [ ! -s "$O/d.err" ]; ok $? "a second installation of the same bytes is answered by the process of the first"
echo "== a jar replaced under the process, where it stands"; J=$(cd /tmp/inst/one/lib && ls | grep -E 'symbolum-tactics' | head -1); K=$(cd /tmp/inst/other/lib && ls | grep -E 'symbolum-tactics' | head -1); echo "$J over $K"
cp /tmp/inst/one/lib/$J /tmp/inst/other/lib/$K
q other-again Wrong.sym > "$O/e" 2> "$O/e.err"; rc=$?; echo "status $rc"; cat "$O/e.err"; { cmp -s "$O/e" "$O/cold-other" && grep -q 'checking here' "$O/e.err"; } || { [ $rc = 4 ] && [ ! -s "$O/e" ]; }; ok $? "the process does not answer after it"
wait $other; rc=$?; tail -2 "$O/other.err"; [ $rc = 1 ]; ok $? "and it has ended with 1 (it was $rc)"

echo "== the same from two checkouts, through sbt and not through an installation"
runs() { ( cd "$1" && tools/sbt -batch "published/runMain garden.xeno.symbolum.published.Recheck $2" ) 2>&1; }
( cd "$OTHER" && exec tools/sbt -batch "published/runMain garden.xeno.symbolum.published.Recheck --serve" ) > "$O/sbt-serve.log" 2>&1 & s=$!
for _ in $(seq 1 600); do grep -q 'ready, 2 checks' "$O/sbt-serve.log" && break; kill -0 $s 2>/dev/null || break; sleep 1; done; tail -4 "$O/sbt-serve.log"; ls "$XDG_RUNTIME_DIR/symbolum"
runs "$ONE" "$D/Wrong.sym" > "$O/sbt-one.log"; grep -vE '^\[info\] (load|set|resol|comp|Set|wel)' "$O/sbt-one.log" | tail -25 | cut -c1-200
fact "asked from the checkout of one, through sbt, the answer is of: $(whose "$O/sbt-one.log")"; [ "$(whose "$O/sbt-one.log")" = one ]; ok $? "a checkout is not answered by the process of another checkout"
runs "$ONE" --status | grep -a 'process'; runs "$OTHER" --status | grep -a 'process'
runs "$ONE" --stop | grep -a 'process'; sleep 3; kill $s 2>/dev/null
finish
