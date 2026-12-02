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

  /**
   * A record written by hand, which the kernel would never write and the checker reads anyway.
   *
   * The text format is read from wherever it comes from, so what the translation refuses is not
   * bounded by what `Proof.write` produces. These two are records no theory could hold, and the
   * point is that they are refused by name rather than translated into something.
   */
  private def handwritten(lines: String*): String =
    garden.xeno.symbolum.checker.Parse.proof(lines.mkString("proof 2\n", "\n", "\n")) match {
      case Right(proof) =>
        Export.text(proof, Set.empty, "handwritten") match {
          case Left(why) => why
          case Right(_) => fail("a record no theory could hold was translated")
        }
      case Left(why) => fail(s"the handwritten record does not parse: $why")
    }

  it should "refuse two constants of one name with different definitions" in {
    // `k` is `\x. x` once and `\x. (\y. y) x` once: equal as functions, different as definitions.
    handwritten(
      "y 0 o bool",
      "y 1 o fun 0 0",
      "t 0 b 0",
      "t 1 l 0 0",
      "t 2 c k 1 1",
      "t 3 a 1 0",
      "t 4 l 0 3",
      "t 5 c k 1 4",
      "s 0 refl 2 ; ; ; 5",
      "end 0"
    ) should include("two constants are both called `k`")
  }

  it should "refuse a type whose witness is stated about the type itself" in {
    // `T` is carved out by `\x:T. x = x`, so declaring `T` needs its witness, and the witness
    // mentions a value of `T`: no order of declarations puts both first.
    handwritten(
      "y 0 o bool",
      "y 1 o T",
      "y 2 o fun 1 0",
      "y 3 o fun 1 2",
      "t 0 c %3D 3 -",
      "t 1 b 0",
      "t 2 a 0 1",
      "t 3 a 2 1",
      "t 4 l 1 3",
      "t 5 f w 1",
      "t 6 a 4 5",
      "s 0 axiom 6 ; ; ; 6",
      "s 1 tydef T absT repT abs ; 0 ; ; 6",
      "end 1"
    ) should include("cycle")
  }

  /** Malformed records, each with the refusal it must be met with. One line of `proof 2` each. */
  private val Malformed: Vector[(String, Vector[String], String)] = Vector(
    ("a name Lean cannot quote",
      Vector("y 0 o bool", "y 1 o fun 0 0", "t 0 b 0", "t 1 l 0 0", "t 2 c %C2%ABk%C2%BB 1 1", "s 0 refl 2 ; ; ; 2", "end 0"),
      "guillemet"),
    ("a type nothing defines",
      Vector("y 0 o foo", "t 0 f x 0", "s 0 refl 0 ; ; ; 0", "end 0"),
      "the type `foo` is used"),
    ("a bound index with no binder",
      Vector("y 0 o bool", "t 0 b 0", "s 0 refl 0 ; ; ; 0", "end 0"),
      "dangling bound variable"),
    ("a witness that is not a predicate applied to a term",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 axiom 0 ; ; ; 0", "s 1 tydef T absT repT abs ; 0 ; ; 0", "end 1"),
      "not a predicate applied to a term"),
    ("one type name carved out by two predicates",
      Vector("y 0 o bool", "y 1 o fun 0 0", "t 0 b 0", "t 1 l 0 0", "t 2 f p 0", "t 3 a 1 2", "t 4 l 0 2",
        "t 5 a 4 2", "s 0 axiom 3 ; ; ; 3", "s 1 axiom 5 ; ; ; 5", "s 2 tydef T absT repT abs ; 0 ; ; 3",
        "s 3 tydef T absT repT abs ; 1 ; ; 5", "end 3"),
      "two types are both called `T`"),
    ("equality at a type that is not a function",
      Vector("y 0 o bool", "t 0 c %3D 0 -", "s 0 refl 0 ; ; ; 0", "end 0"),
      "`=` is used at a type that is not a function type"),
    ("select at a type that is not a choice",
      Vector("y 0 o bool", "t 0 c select 0 -", "s 0 refl 0 ; ; ; 0", "end 0"),
      "`select` is used at a type"),
    ("a definition with a free variable in it",
      Vector("y 0 o bool", "t 0 f p 0", "t 1 c k 0 0", "s 0 refl 1 ; ; ; 1", "end 0"),
      "the definition of `k` is not closed"),
    ("a definition mentioning a type variable its type does not",
      Vector("y 0 o bool", "y 1 v a", "y 2 o fun 1 1", "y 3 o fun 2 0", "y 4 o fun 2 3", "t 0 b 0", "t 1 l 1 0",
        "t 2 c %3D 4 -", "t 3 a 2 1", "t 4 a 3 1", "t 5 c k 0 4", "s 0 refl 5 ; ; ; 5", "end 0"),
      "the definition of `k` mentions a type variable"),
    ("a transitivity concluding something that is not an equation",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 assume 0 ; ; 0 ; 0", "s 1 trans ; 0 0 ; 0 ; 0", "end 1"),
      "step 1 is not an equation"),
    ("a deduction concluding something that is not an equation",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 assume 0 ; ; 0 ; 0", "s 1 deduct ; 0 0 ; 0 ; 0", "end 1"),
      "step 1 is not an equation"),
    ("a congruence between two sides that are not applications",
      Vector("y 0 o bool", "y 1 o fun 0 0", "y 2 o fun 0 1", "t 0 f p 0", "t 1 c %3D 2 -", "t 2 a 1 0", "t 3 a 2 0",
        "s 0 refl 0 ; ; ; 3", "s 1 comb ; 0 0 ; ; 3", "end 1"),
      "congruence whose side is not an application")
  )

  it should "refuse every malformed record by what is wrong with it" in {
    Malformed.foreach { case (what, lines, refusal) =>
      withClue(s"$what: ") {
        handwritten(lines*) should include(refusal)
      }
    }
  }

  it should "refuse a lemma the chain does not hold, naming it" in {
    Lean.of("NO_SUCH_LEMMA") match {
      case Left(why) => why should include("no lemma called `NO_SUCH_LEMMA`")
      case Right(_) => fail("a lemma nobody proved was written")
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
