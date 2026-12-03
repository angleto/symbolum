package garden.xeno.symbolum.lean

import garden.xeno.symbolum.theories.{Chain, Library}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import java.nio.file.Files

/**
 * The alignments of `num` with `Nat` and of `real` with Mathlib's `ℝ`.
 *
 * The first half runs everywhere and holds the two things a Lean run would otherwise discover late:
 * that every lemma the Lean files name is one lemma of the library, and that the reading of
 * `#print axioms` accepts what it should and refuses the rest, `sorryAx` first. The second half
 * builds the natural numbers' alignment end to end when `SYMBOLUM_LEAN` names a binary, which CI
 * does. The reals' alignment needs a built Mathlib, several gigabytes and a toolchain to match, so
 * nothing here runs it; `docs/adr/0082` says how it is run and what it was measured at.
 */
class AlignSpec extends AnyFlatSpec with Matchers {

  private val library = Library.of(Chain.standard)

  /** The sixteen statements of a complete ordered field, under their library names. */
  private val Laws: Vector[String] = Vector(
    "ADD_SYM", "ADD_ASSOC", "ADD_ZERO", "ADD_INVERSE", "MUL_SYM", "MUL_ASSOC", "MUL_ONE", "MUL_INVERSE",
    "DISTRIBUTE", "ONE_NOT_ZERO", "LT_IRREFLEXIVE", "LT_TRANSITIVE", "LT_TOTAL", "LT_ADD", "LT_MUL", "COMPLETENESS"
  )

  "The lemmas an alignment names" should "each be exactly one lemma of the library" in {
    Vector(Align.Natural, Align.Real).foreach { source =>
      val named = Align.lemmas(Align.resource(s"$source.lean"))
      // Empty would pass the loop below, and a reading that found nothing is the likeliest failure.
      named should not be empty
      named.foreach(name => withClue(s"$source names $name: ")(library.named(name).size shouldBe 1))
    }
  }

  they should "include induction for the naturals and the sixteen laws for the reals" in {
    Align.lemmas(Align.resource(s"${Align.Natural}.lean")) should contain allOf ("NUM_INDUCTION", "NUM_SUC_INJECTIVE", "NUM_SUC_NOT_ZERO")
    Align.lemmas(Align.resource(s"${Align.Real}.lean")) should contain allElementsOf Laws
  }

  they should "be read from `Symbolum.<lemma>` only, not from the alignment's own namespaces" in {
    Align.lemmas("Symbolum.Nat.add_comm Symbolum.Real.iso Symbolum.ADD_SYM `Symbolum.<lemma>`") shouldBe Vector("ADD_SYM")
  }

  private val Three = "'T' depends on axioms: [propext, Classical.choice, Quot.sound]"

  "The reading of `#print axioms`" should "accept Lean's three axioms and a theorem resting on none" in {
    Align.axioms(s"$Three\n'U' does not depend on any axioms\n") shouldBe Right(
      Vector("T" -> Vector("propext", "Classical.choice", "Quot.sound"), "U" -> Vector.empty)
    )
  }

  it should "refuse a theorem resting on `sorryAx`, naming it" in {
    Align.axioms(s"$Three\n'V' depends on axioms: [propext, sorryAx]\n") match {
      case Left(why) => why should include("`V` rests on `sorryAx`")
      case Right(read) => fail(s"accepted $read")
    }
  }

  it should "refuse an output with no such line, since then nothing was asked" in {
    Align.axioms("added 10878 declarations\n").isLeft shouldBe true
  }

  it should "refuse an output reporting an error, whatever else it prints" in {
    Align.axioms(s"$Three\nAlignNat.lean:3:4: error: unknown identifier\n").isLeft shouldBe true
  }

  "Resolving the lemmas" should "refuse a name the library does not hold, and one it holds twice" in {
    Align.theorems(Vector("Symbolum.NO_SUCH_LEMMA"), library) shouldBe Left(
      "the alignment names `NO_SUCH_LEMMA`, which the library does not hold"
    )
    // Held by two developments, so `Symbolum.ZERO_LT_ONE` would not say which one is meant.
    Align.theorems(Vector("Symbolum.ZERO_LT_ONE"), library).left.map(_.contains("which is 2 lemmas")) shouldBe Left(true)
  }

  "A resource" should "be refused by name when it is not on the classpath" in {
    the[IllegalStateException] thrownBy Align.resource("Nowhere.lean") should have message "Nowhere.lean is not on the classpath"
  }

  "The command" should "say how it is used, and refuse to run without a binary" in {
    Align.command(Nil, Some("lean")).left.map(_.startsWith("usage:")) shouldBe Left(true)
    Align.command(List("a", "b", "c"), Some("lean")).left.map(_.startsWith("usage:")) shouldBe Left(true)
    Align.command(List("out"), None) shouldBe Left("SYMBOLUM_LEAN names no `lean` binary")
    Align.command(List("out"), Some("")) shouldBe Left("SYMBOLUM_LEAN names no `lean` binary")
  }

  private val binary: Option[String] = sys.env.get("SYMBOLUM_LEAN").filter(_.nonEmpty)

  private lazy val toolchain: Lean.Toolchain = Lean.Toolchain.of(binary.get).fold(why => fail(why), identity)

  /** The natural numbers' alignment, run once through the command for every test below. */
  private lazy val aligned: (java.nio.file.Path, Vector[String]) = {
    val directory = Files.createTempDirectory("symbolum-align-")
    directory.toFile.deleteOnExit()
    (directory, Align.command(List(directory.toString), binary).fold(why => fail(why), identity))
  }

  "The natural numbers' alignment" should "compile, every theorem it transports resting on Lean's three axioms" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    aligned._2 shouldBe Vector("Symbolum.Nat.lt_total", "Symbolum.Nat.add_comm", "Symbolum.Nat.mul_add").map(name =>
      s"${Align.Natural}: $name rests on ${Lean.LeanAxioms.mkString(", ")}"
    )
  }

  it should "be refused when a file over the same export proves something by `sorry`" in {
    // The guard above, seen failing on the input that would make it worthless: a file that
    // compiles, with a warning, and proves its theorem by nothing.
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    val (directory, _) = aligned
    val text = "import Exported\n\ntheorem nothing : Sym.SUC Sym.ZERO = Sym.ZERO := sorry\n\n#print axioms nothing\n"
    Align.compile(toolchain, directory, "Sorry", text, Align.searchPath(directory, toolchain)) match {
      case Left(why) => why should include("`nothing` rests on `sorryAx`")
      case Right(read) => fail(s"accepted $read")
    }
  }

  it should "be refused when a file over it does not compile, with Lean's own words" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    val (directory, _) = aligned
    val text = "import Exported\n\ntheorem wrong : Sym.SUC Sym.ZERO = Sym.ZERO := rfl\n"
    Align.compile(toolchain, directory, "Wrong", text, Align.searchPath(directory, toolchain)) match {
      case Left(why) => why should (include("Wrong: Lean refused Wrong.lean") and include("error"))
      case Right(read) => fail(s"accepted $read")
    }
  }

  "A Mathlib project" should "be refused when the directory named holds no built Mathlib" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    val empty = Files.createTempDirectory("symbolum-no-lake-")
    empty.toFile.deleteOnExit()
    // Lake answers there too, with the toolchain's library alone, which is why the answer is read.
    Align.lakePath(empty, toolchain).left.map(_.contains("gives no directory holding Mathlib.olean")) shouldBe Left(true)
  }

  it should "be refused by the command before anything is exported" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    val empty = Files.createTempDirectory("symbolum-no-lake-")
    val into = Files.createTempDirectory("symbolum-align-refused-")
    Seq(empty, into).foreach(_.toFile.deleteOnExit())
    Align.command(List(into.toString, empty.toString), binary).left.map(_.contains("Mathlib.olean")) shouldBe Left(true)
    // Nothing was written, which is what refusing first is for.
    Files.list(into).count() shouldBe 0
  }
}
