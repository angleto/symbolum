package garden.xeno.symbolum.scan

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import scala.jdk.CollectionConverters.*

/**
 * The guards in this directory run without the prover, asserted rather than described.
 *
 * `StyleSpec`, `SourceLanguageSpec`, `NotationBoundarySpec`, `StaleCount` and `DocumentationMapSpec`
 * read the repository's own text. Until 2026-12-25 they sat in the tests of `tactics`, the module at
 * the top of the graph, so a wrong word in a comment was reported after the whole chain had been
 * compiled and every module under it tested, half an hour later on the runner and longer here. They
 * are in this module because it depends on nothing, and `tools/first-rung.sh` is quick for that
 * reason alone. One line in `build.sbt` would undo it with nothing else going red: a dependency of
 * `scan`, added for a good reason at the time.
 *
 * == Why it asks the classpath and not the compiler ==
 *
 * A module `scan` came to depend on is on the classpath these tests run with, whichever it is and
 * however far down, and its classes are under the package every module here shares. So the question is
 * where that package is found, it is put when the test runs, and the answer has to be the two places
 * this module compiles into. No other module is named, and finding its own classes is what shows that
 * the reading reads: a jar that stopped listing its directories would hide a dependency and hide
 * `scan` with it.
 *
 * The first version asked with `assertDoesNotCompile`, as the kernel's does, and was seen green on
 * 2026-12-25 with `scan` made to depend on the kernel and the kernel's jar on the classpath. The
 * assertion was sound, and red at its first line after `scan/clean`; but its verdict is settled when
 * the spec is compiled, and a dependency added to a tree already built does not compile the spec
 * again. It answered for the build before.
 *
 * The record every module carries, `META-INF/symbolum/build.properties`, would name the modules and
 * was not taken: a task of the build writes it, so a module that stopped writing one would be a
 * dependency nobody sees.
 *
 * == What it does not see ==
 *
 *   - A task of the build that makes another module's run before these tests: it puts nothing here.
 *   - A module with no class under `garden.xeno.symbolum`. There is none.
 *   - A guard able to run here that is somewhere else. One that compares a document with what the
 *     prover computes needs the prover, and stays in the module that has it.
 */
class IsolationSpec extends AnyFlatSpec with Matchers {

  private val Shared = "garden/xeno/symbolum/"

  "The guards over the repository's text" should "run with no other module of this repository there" in {
    val found = getClass.getClassLoader.getResources(Shared).asScala
      .map(_.toString.stripSuffix(Shared).stripPrefix("jar:").stripSuffix("!/"))
      .toSet
    val own = Set[Class[?]](Comments.getClass, getClass)
      .map(_.getProtectionDomain.getCodeSource.getLocation.toString)

    withClue("`build.sbt` gives `scan` a dependency, compiled before any guard over the text is asked: ") {
      found shouldBe own
    }
  }
}
