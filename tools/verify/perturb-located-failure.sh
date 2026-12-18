#!/bin/sh
# A refusal raised while the chain builds names the theory, the lemma and the text it was raised in:
# fire each guard of that at the bare refusal it replaced, and break one step of one theory to read
# the whole message.
#
# The defect: a derivation failing while the standard chain built reached its test as the bare
# refusal, "the type of the operator + is not determined", with no theory, lemma or text in it, so
# the author bisected by editing and rebuilding the chain. `Located` (in `LogicError.scala`) is the
# repair, put on at three kinds of site: `Parser.parse` adds the text, `ComplexKit.derive` and the
# identities of `Complex` add the lemma, and the comprehensions of `Chain`, `Real` and `Complex` add
# the theory.
#
# Cases 1 to 4 and 6 each take one placement away, misname one, or answer the place instead of the
# refusal, and expect the spec guarding it RED.
# Case 5 is the acceptance: one step of `Terras` made unreadable, the chain built, and the message
# expected to name `Complex`, `Terras`, `TERRAS_BALANCED` and the text, in that order.
#
# RUN 2026-12-18 in symbolum-wt/chain-failure-place, on the tree that introduces `Located`, by the
# session delivering it. Control green: 43 tests in the two logic specs, 2 in `ComplexKitSpec`, 1 for
# the guard. Then, each red as expected and each restored:
#
#   1. RED, and the failure prints the bare refusal this replaces: "expected a refusal placed at
#      x = y, got Left(TypeError(the type of this term is not determined. ...))".
#   2. RED, `ComplexKitSpec` "say which lemma failed".
#   3. RED, "Chain.scala builds developments with no place, so their failures name none: Modular".
#   4. RED, "Real.scala places a development under another's name: Fraction around Cut.construct".
#   5. The chain refuses to build, and the suite aborts with "the standard chain does not build: in
#      theory Complex: in theory Terras: in lemma TERRAS_BALANCED: reading "x + y = y + x /\ Sum
#      ...": the type of the operator + is not determined; annotate one of its arguments, ...".
#      ScalaTest counts the aborted suite as zero tests, so the exit code and that line are the
#      verdict and the `Tests:` line is not.
#   6. Added after the whole suite ran, which found `RemedySpec`'s census missing `Located` and
#      `WorkspaceSpec` pinning the document checker's message without its text: RED, the
#      pass-through assertion, with `Remedy` answering the place instead of the refusal.
#
# The whole suite at that tree, before 6 and the two repairs: 2 failed of about 3500, those two.
#
# Run it with the machine's build wrapper as well, since it runs sbt six times and case 5 builds the
# chain: SYMBOLUM_BUILD_WRAPPER=... PERTURB=... sh tools/verify/perturb-located-failure.sh
set -u
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
WT=${WT:-$ROOT}
OUT=${OUT:-$WT/scratch/verify/located}; mkdir -p "$OUT"
P=${PERTURB:?set PERTURB to a perturbation tool that captures bytes, substitutes,
restores and verifies the restore; see tools/verify/README.md}
cd "$WT" || exit 2

THEORIES=modules/theories/src/main/scala/garden/xeno/symbolum/theories
PARSER=modules/logic/src/main/scala/garden/xeno/symbolum/logic/Parser.scala
LOGIC='logic/testOnly garden.xeno.symbolum.logic.ParserSpec garden.xeno.symbolum.logic.LogicErrorSpec'
KIT='theories/testOnly garden.xeno.symbolum.theories.ComplexKitSpec'
GUARD='theories/testOnly garden.xeno.symbolum.theories.ChainCoverageSpec -- -z "under that development'"'"'s own name"'
CHAIN='theories/testOnly garden.xeno.symbolum.theories.ChainSpec -- -z "put the naturals under the reals"'

./tools/sbt -batch "$LOGIC" "$KIT" "$GUARD" > "$OUT/0-control.log" 2>&1
echo "0 control: exit $? (0 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED" "$OUT/0-control.log"

"$P" "$PARSER" \
  'Located.at(Located.Place.Reading(text)) {
      Lexer.tokenise(notation.symbols, text).flatMap { tokens =>
        reader.readTerm(' \
  'locally {
      Lexer.tokenise(notation.symbols, text).flatMap { tokens =>
        reader.readTerm(' \
  -- ./tools/sbt -batch "$LOGIC" \
  > "$OUT/1-parser-bare.log" 2>&1
echo "1 the parser returns the bare refusal: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|expected a refusal placed|perturb:" "$OUT/1-parser-bare.log"

"$P" "$THEORIES/ComplexKit.scala" \
  'made <- Located.lemma(name)(step(proofs(known)))' \
  'made <- step(proofs(known))' \
  -- ./tools/sbt -batch "$KIT" \
  > "$OUT/2-derive-bare.log" 2>&1
echo "2 derive returns the step's refusal bare: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|did not equal|perturb:" "$OUT/2-derive-bare.log"

"$P" "$THEORIES/Chain.scala" \
  'modular <- Located.theory(Modular)(Modular.construct(peano, divisibility.theory))' \
  'modular <- Modular.construct(peano, divisibility.theory)' \
  -- ./tools/sbt -batch "$GUARD" \
  > "$OUT/3-arrow-bare.log" 2>&1
echo "3 an arrow of the chain with no place: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|with no place|perturb:" "$OUT/3-arrow-bare.log"

"$P" "$THEORIES/Real.scala" \
  'cuts <- Located.theory(Cut)(Cut.construct(fractions, pure))' \
  'cuts <- Located.theory(Fraction)(Cut.construct(fractions, pure))' \
  -- ./tools/sbt -batch "$GUARD" \
  > "$OUT/4-arrow-misnamed.log" 2>&1
echo "4 an arrow placing a development under another's name: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|under another's name|perturb:" "$OUT/4-arrow-misnamed.log"

"$P" "$THEORIES/Terras.scala" \
  'goal <- prop(s"Sum (\\n:num. ${sign(s"NUM_MOD ($It n $J) 2 = 1")}) (NUM_POW 2 (SUC $J)) = 0")' \
  'goal <- prop(s"x + y = y + x /\\ Sum (\\n:num. ${sign(s"NUM_MOD ($It n $J) 2 = 1")}) (NUM_POW 2 (SUC $J)) = 0")' \
  -- ./tools/sbt -batch "$CHAIN" \
  > "$OUT/5-terras-step.log" 2>&1
echo "5 one step of Terras unreadable, the chain built: exit $? (1 is the expected outcome, and the line below names all four)"
grep -oE "in theory Complex: in theory Terras: in lemma TERRAS_BALANCED: reading \"x \+ y = y \+ x[^\"]*\": the type of the operator \+ is not determined" "$OUT/5-terras-step.log" | head -1
grep -E "Tests: |perturb:" "$OUT/5-terras-step.log"

REMEDY='tactics/testOnly garden.xeno.symbolum.tactics.RemedySpec -- -z "be remedied exactly as the refusal it places"'
"$P" modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Remedy.scala \
  'case Located(_, reason) => of(reason, reals)' \
  'case Located(place, _) => RepairTheText(place.described, None)' \
  -- ./tools/sbt -batch "$REMEDY" \
  > "$OUT/6-remedy-reads-the-place.log" 2>&1
echo "6 Remedy answers the place rather than the refusal: exit $? (1 is the expected outcome)"
grep -E "Tests: |\*\*\* FAILED|did not equal|perturb:" "$OUT/6-remedy-reads-the-place.log" | head -6
