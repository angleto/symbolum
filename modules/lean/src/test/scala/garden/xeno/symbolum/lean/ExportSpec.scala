package garden.xeno.symbolum.lean

import garden.xeno.symbolum.kernel.*
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import java.nio.file.Files
import java.util.concurrent.TimeUnit

/**
 * Lemmas of the standard chain, written as Lean files, and Lean's verdict on them.
 *
 * Two halves, and only the second is evidence about the proofs. The first asserts what the
 * translation writes and what it refuses, and runs everywhere. The second hands the file to Lean,
 * which is the point of the module: it needs a Lean binary, named by `SYMBOLUM_LEAN`, and CI names
 * one and sets `SYMBOLUM_LEAN_REQUIRED`, which the last test reads so that a pipeline that lost the
 * binary goes red rather than skipping quietly.
 *
 * The three lemmas are chosen for what they cross rather than for their size: `EXCLUDED_MIDDLE`
 * spends `SELECT` and no type definition; `NUM_SUC_INJECTIVE` spends `INFINITY` and the definition
 * of `num`, whose witness is itself a proof; `PAIR_INJECTIVE` is about a type definition with two
 * type parameters.
 */
class ExportSpec extends AnyFlatSpec with Matchers {

  private val Lemmas: Vector[String] = Vector("EXCLUDED_MIDDLE", "NUM_SUC_INJECTIVE", "PAIR_INJECTIVE")

  private def exported(name: String): String =
    Lean.of(name) match {
      case Right(text) => text
      case Left(why) => fail(s"$name was refused: $why")
    }

  /** A Lean axiom declaration, which a comment that begins a line with the word is not. */
  private val Declaration = "^\\s*(private\\s+|protected\\s+)?axiom\\s+\\S+.*:.*".r

  "The translation" should "write each of the lemmas without asserting anything" in {
    // The guard is seen finding what it is for, so that an empty answer from it means something.
    Declaration.matches("axiom select_spec : False") shouldBe true
    Lemmas.foreach { name =>
      val text = exported(name)
      withClue(name) {
        text.linesIterator.filter(Declaration.matches).toVector shouldBe empty
        text should not include "sorry"
        text should include("#print axioms")
      }
    }
  }

  it should "refuse a proof resting on an axiom nobody vouched for, rather than assert it" in {
    val chain = garden.xeno.symbolum.theories.Chain.standard
    val entry = garden.xeno.symbolum.theories.Library.of(chain).named("EXCLUDED_MIDDLE").head
    Lean.theorem(entry.theorem, Set.empty, "unvouched") match {
      case Left(why) => why should include("axiom")
      case Right(_) => fail("an axiom nobody vouched for was translated")
    }
  }

  it should "refuse a constant that is declared and not defined, naming it" in {
    val theory = Theory.primitive.declareConstant("mystery", Type.Bool).toOption.get
    val mystery = theory.constant("mystery", Type.Bool).toOption.get
    Lean.theorem(Kernel.refl(mystery), Set.empty, "declared") match {
      case Left(why) => why should include("`mystery` is declared")
      case Right(_) => fail("a declared constant was given a meaning")
    }
  }

  private val binary: Option[String] = sys.env.get("SYMBOLUM_LEAN").filter(_.nonEmpty)

  /** The axioms Lean's own `#print axioms` may name, and nothing else. */
  private val LeanAxioms: Set[String] = Set("propext", "Classical.choice", "Quot.sound")

  "Lean" should "check each exported lemma, resting on its own three axioms and nothing else" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    Lemmas.foreach { name =>
      val file = Files.createTempFile(s"symbolum-$name-", ".lean")
      try {
        Files.writeString(file, exported(name))
        val process = new ProcessBuilder(binary.get, file.toString).redirectErrorStream(true).start()
        val output = new String(process.getInputStream.readAllBytes(), "UTF-8")
        process.waitFor(30, TimeUnit.MINUTES) shouldBe true
        withClue(s"$name:\n${output.take(4000)}") {
          process.exitValue() shouldBe 0
          output should not include "error"
          val named = "depends on axioms: \\[([^\\]]*)\\]".r.findFirstMatchIn(output).map(_.group(1))
          named.isDefined shouldBe true
          named.get.split(",").map(_.trim).filter(_.nonEmpty).toSet.subsetOf(LeanAxioms) shouldBe true
        }
      } finally Files.deleteIfExists(file)
    }
  }

  "The pipeline" should "name a Lean binary wherever it requires one" in {
    if (sys.env.get("SYMBOLUM_LEAN_REQUIRED").contains("1")) binary.isDefined shouldBe true
  }
}
