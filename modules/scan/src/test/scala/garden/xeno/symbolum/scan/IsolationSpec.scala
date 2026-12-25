package garden.xeno.symbolum.scan

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * The guards in this directory run without the prover, asserted rather than described.
 *
 * `StyleSpec`, `SourceLanguageSpec`, `NotationBoundarySpec`, `StaleCount` and `DocumentationMapSpec`
 * read the repository's own text. Until 2026-12-25 they sat in the tests of `tactics`, the module at
 * the top of the graph, so a wrong word in a comment was reported after the whole chain had been
 * compiled and every module under it tested, half an hour later on the runner and longer here. They
 * are in this module because it depends on nothing, and `tools/first-rung.sh` is quick for that
 * reason alone.
 *
 * One line in `build.sbt` would undo it without turning anything else red: a dependency of `scan`,
 * added for a good reason at the time, puts the prover back in front of every one of them. These are
 * compile-time assertions because the property is that certain code does not build.
 *
 * What it does not say is that every guard able to run here is here. One that compares a document
 * with what the prover computes needs the prover, and stays in the module that has it.
 */
class IsolationSpec extends AnyFlatSpec with Matchers {

  "The guards over the repository's text" should "not be able to see the kernel" in {
    assertDoesNotCompile("""garden.xeno.symbolum.kernel.Kernel.refl(null)""")
  }

  it should "not be able to see the chain or the tactics" in {
    assertDoesNotCompile("""garden.xeno.symbolum.theories.Chain.standard""")
    assertDoesNotCompile("""garden.xeno.symbolum.tactics.Ask""")
  }

  it should "not be able to see the computer algebra system either" in {
    assertDoesNotCompile("""garden.xeno.symbolum.Num(1)""")
  }

  it should "see its own entry point, so the assertions above are about the boundary" in {
    assertCompiles("""Comments.codeLines("val x = 1")""")
  }
}
