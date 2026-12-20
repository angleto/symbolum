package garden.xeno.symbolum.warm

import garden.xeno.symbolum.warm.Warm.{Times, Verdict}

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/** What a check prints and the exit code it ends with, which `tools/warm.sh` promises by number. */
class VerdictSpec extends AnyFlatSpec with Matchers {

  private val terras = Step(Vector("theories.Complex", "theories.Terras"), 0)
  private val again = Step(Vector("theories.Decision"), 1)
  private val times = Times(1500, 2000, 49, Vector(terras -> 700L))

  "A pass" should "name what it ran and what it left out, and exit 0" in {
    val verdict = Verdict.Builds(times, Vector(again))
    verdict.exit shouldBe 0
    verdict.shown.linesIterator.toVector should contain inOrderOnly (
      "BUILDS", f"compiled in ${1.5}%.1f s, built in ${2.0}%.1f s: 49 steps kept, 1 run",
      f"  Complex > Terras ${0.7}%.1f s", "not run, 1 steps that finish after it: Decision (2)")
  }

  it should "say nothing of steps left out when there are none" in {
    Verdict.Builds(times, Vector.empty).shown should not include "not run"
  }

  "A failure" should "open with its reason, whether proving or compiling, and exit 1" in {
    val failed = Verdict.Fails(times, "in lemma A: no")
    val uncompiled = Verdict.DoesNotCompile(Vector("A.scala:1: no", "B.scala:2: no"))
    Vector(failed, uncompiled).map(_.exit) shouldBe Vector(1, 1)
    failed.shown should startWith("FAILS\nin lemma A: no\n")
    uncompiled.shown shouldBe "DOES NOT COMPILE\nA.scala:1: no\nB.scala:2: no"
  }

  "A check that ran nothing" should "say so and not exit as a pass or a failure" in {
    val refused = Verdict.Refused("nothing differs")
    refused.exit shouldBe 2
    refused.shown shouldBe "NOT RUN\nnothing differs"
  }
}
