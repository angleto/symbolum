package garden.xeno.symbolum.temporal

import java.util.Optional

import scala.jdk.CollectionConverters.*

import garden.xeno.symbolum.kernel.Build
import garden.xeno.symbolum.published
import garden.xeno.symbolum.tactics.{Ask, Check, Elaborate}

/**
 * The two questions the activities put to the system, and the build that answers them.
 *
 * A trait because it is the seam a test replaces: what a worker does while a search runs, when one
 * overflows the stack or before the chain exists is tested with a prover whose answers the test
 * holds, and what the answers are is tested with [[Prover.standard]].
 */
trait Prover {

  /** What `Ask` answers about one claim. */
  def ask(claim: String): Ask.Answer

  /** What `Check` answers about one document, given the texts it may import by name. */
  def check(name: String, text: String, beside: Map[String, String]): Check.Read

  /** The build whose classes answer. */
  def build: BuildAnswer
}

object Prover {

  /**
   * The system over the standard chain, built whole before this returns.
   *
   * The two surfaces are read here so that the first question does not pay for them: until this
   * returns there is no worker, and once it has, nothing is left to build but what a document
   * imports from beside the chain.
   */
  def standard(): Prover = {
    val identity = running()
    Ask.standard
    Elaborate.standard
    new Prover {
      def ask(claim: String): Ask.Answer = Ask.answer(claim)
      def check(name: String, text: String, beside: Map[String, String]): Check.Read =
        published.Check.document(name, text, beside)
      val build: BuildAnswer = identity
    }
  }

  /** The build on this classpath, or a refusal naming every record that could not be read. */
  private def running(): BuildAnswer = {
    val present = Build.modules().fold(faults => throw new IllegalStateException(faults.mkString("; ")), identity)
    val kernel = present.find(_.module == "kernel")
      .getOrElse(throw new IllegalStateException("no kernel record on this classpath"))
    BuildAnswer(
      kernel.version,
      kernel.commit.fold(Optional.empty[String])(Optional.of),
      Build.reproducibleCommit().left.getOrElse(Vector.empty).asJava,
      s"${System.getProperty("java.vendor")} ${System.getProperty("java.runtime.version")}"
    )
  }
}
