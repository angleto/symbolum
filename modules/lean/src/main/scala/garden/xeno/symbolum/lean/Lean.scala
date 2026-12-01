package garden.xeno.symbolum.lean

import garden.xeno.symbolum.checker.{Parse, Read}
import garden.xeno.symbolum.kernel.{Kernel, Proof}
import garden.xeno.symbolum.theories.{Chain, Library}

import java.nio.file.{Files, Path}

/**
 * A lemma of the standard chain, written as a Lean file.
 *
 * `tools/sbt "lean/runMain garden.xeno.symbolum.lean.Lean EXCLUDED_MIDDLE out.lean"`, and then
 * `lean out.lean`, which needs Lean's core library and nothing else. The axioms vouched for are the
 * chain's own three, read from the theory rather than listed here, so a fourth axiom added to the
 * chain is one this command proves or refuses rather than one it forgets.
 */
object Lean {

  /** The lemma `name` of the standard chain as a Lean file, or why it cannot be one. */
  def of(name: String): Either[String, String] = {
    val chain = Chain.standard
    Library.of(chain).named(name) match {
      case Vector(entry) => theorem(entry.theorem, chain.naturals.theory.axioms.map(Read.expr).toSet, name)
      case Vector() => Left(s"the standard chain has no lemma called `$name`")
      case several => Left(s"`$name` names ${several.size} lemmas of the standard chain")
    }
  }

  /** A theorem as a Lean file, through the same text the independent checker reads. */
  def theorem(
    theorem: Kernel.Thm,
    axioms: Set[garden.xeno.symbolum.checker.Expr],
    title: String
  ): Either[String, String] =
    Parse.proof(Proof.write(theorem)).flatMap(parsed => Export.text(parsed, axioms, title))

  def main(arguments: Array[String]): Unit = arguments.toList match {
    case List(name, output) =>
      of(name) match {
        case Right(text) =>
          Files.writeString(Path.of(output), text)
          System.err.println(s"wrote $output: ${text.length} characters")
        case Left(why) =>
          System.err.println(s"refused: $why")
          sys.exit(1)
      }
    case _ =>
      System.err.println("usage: Lean LEMMA OUTPUT.lean")
      sys.exit(2)
  }
}
