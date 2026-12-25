#!/bin/sh
# A guard over the repository's text that is red only after the prover is built, half an hour late.
#
# Ten runs of CI between 2026-11-01 and 2026-12-22 were red for a defect of their change, and the ten
# are seven guards. Each case below puts one of those defects back where it was, in the words it had,
# and runs `tools/first-rung.sh` on it. Four of the seven are its to see, and each must be red under
# its own name with no module but `scan` compiled. The other three need what the command is quick for
# not building, and the last case says so of the one that can be put back here:
#
#   - the counts of the library `LibrarySpec` holds want the library, which is the whole chain;
#   - a documentation link nothing resolves is found by scaladoc, run over every module;
#   - the coverage of a change is read off the reports of a coverage run.
#
# The control is the first run and must be green. The counts are compared from the commit the
# recorded push started at, so that the change that moved them is in view; the control is asked from
# there too.
#
# The sixth case is not a recorded failure. It gives `scan` a dependency, which is the one line that
# would put the prover back in front of all of these with nothing else going red. It comes after the
# others so that the tree is already built when it is asked: on 2026-12-25 `IsolationSpec` was red after
# `scan/clean` and green from here, because it put its question to the compiler. The seventh is the
# sixth with no module writing the record of itself, which is where a reading of those records would
# find nothing.
#
# One run is two builds, so all of it is sixteen. Where the machine queues its builds, put the queue in
# front of this file and `SYMBOLUM_BUILD_WRAPPER=env` in the environment, and it waits once.
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/first-rung}; mkdir -p "$OUT"
P=$ROOT/tools/verify/perturb.sh

cd "$WT" || exit 2

THEORIES=modules/theories/src/main/scala/garden/xeno/symbolum/theories
PUSHED_ONTO=60340094
wrong=0

# What a run said, and which modules it compiled. The build names the module in front of the line, and
# writes no line for a module it takes from its disk cache, so a zero here is the smaller half of the
# evidence. The other is `IsolationSpec`, green in the control: it reads the classpath.
report() { # name, exit status, the line that must be there, and `any` where other modules may compile
    other=$(grep '\] compiling ' "$OUT/$1.log" | grep -vc '\[scan\]')
    said=$(grep -c "first-rung: $3" "$OUT/$1.log")
    echo "$1: exit $2, \`$3\` said $said time(s), compiled outside scan: $other"
    grep 'first-rung: [A-Z]' "$OUT/$1.log" | sed 's/^/    /'
    if [ "$said" -ne 1 ] || { [ "$other" -ne 0 ] && [ "${4:-none}" != any ]; }; then
        echo "    NOT AS WRITTEN"
        wrong=$((wrong + 1))
    fi
}

sh tools/first-rung.sh "$PUSHED_ONTO" > "$OUT/0-control.log" 2>&1
code=$?
report 0-control "$code" "the guards over the text are green"
[ "$code" -eq 0 ] || { echo "the control is red, so no red below would say anything"; exit 1; }
echo "    compile lines of scan in the control: $(grep -c '\[scan\] compiling ' "$OUT/0-control.log")"

replay() { # name, the line that must be there, then perturb.sh's file, find and replace
    name=$1 line=$2
    shift 2
    "$P" "$@" -- sh tools/first-rung.sh "$PUSHED_ONTO" > "$OUT/$name.log" 2>&1
    report "$name" "$?" "$line"
}

# 1. 2026-11-21 to 11-23, four pushes: an updated environment written in a comment as an e and a prime,
#    which reads as an accent somebody truncated. Not quoted here, because this comment is read too:
#    the first run of this file on a runner had a red control for it.
replay 1-language "RED: SourceLanguageSpec\." "$THEORIES/Truth.scala" \
    'val update = updated(environment, x, k) // e[x := k]' "val update = updated(environment, x, k) // e'"

# 2. 2026-11-18: a refusal writing a goal into its own sentence, which nobody had classified.
replay 2-refusal "RED: NotationBoundarySpec\." "$THEORIES/Deduction.scala" \
    'NotOfForm("a claim about one free number beside the induction variable", step.goal))
          }
          val sumOfNumerals' \
    'NotOfForm(s"the goal ${step.goal}", step.goal))
          }
          val sumOfNumerals'

# 3. 2026-12-01: a null under `src/main`, from the reader of the same resource.
replay 3-style "RED: StyleSpec\." modules/lean/src/main/scala/garden/xeno/symbolum/lean/Export.scala \
    'val stream = Option(getClass.getResourceAsStream("Prelude.lean"))' \
    'if (getClass.getResourceAsStream("Prelude.lean") == null) sys.error("no Prelude.lean")
    val stream = Option(getClass.getResourceAsStream("Prelude.lean"))'

# 4. 2026-12-08: the release note that still gave `Document.Declaration` the number it had before.
replay 4-count "RED: StaleCount\." docs/releases/7.0.10.md \
    '**`Document.Declaration` gains `Opaque`, `Constant`, `Axiom` and `Model`**, and' \
    '**`Document.Declaration` has four new cases**: `Opaque`, `Constant`, `Axiom` and `Model`. And'

# 5. 2026-12-15, and the command cannot see it: a count of the library written in a document. Green
#    here is the limit stated above, measured; `theories/testOnly *LibrarySpec` is what sees it.
replay 5-library-unseen "the guards over the text are green" AGENTS.md \
    "caller meant: of the library's " "caller meant: of the library's 1"

# 6 and 7. The property all of this is quick for, taken away.
SCAN='lazy val scan = (project in file("modules/scan"))'
"$P" build.sbt "$SCAN" "$SCAN.dependsOn(kernel)" \
    -- sh tools/first-rung.sh "$PUSHED_ONTO" > "$OUT/6-dependency.log" 2>&1
report 6-dependency "$?" "RED: IsolationSpec\." any

"$P" build.sbt "$SCAN" "$SCAN.dependsOn(kernel)" -- "$P" build.sbt ') ++ identitySettings' ')' \
    -- sh tools/first-rung.sh "$PUSHED_ONTO" > "$OUT/7-no-record.log" 2>&1
report 7-no-record "$?" "RED: IsolationSpec\." any

git status --porcelain -- modules docs/releases AGENTS.md build.sbt
echo "cases that did not go as written: $wrong"
[ "$wrong" -eq 0 ]
