package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.logic.Once
import garden.xeno.symbolum.theories.{Chain, Importable}
import scala.util.control.NonFatal

/**
 * The developments beside `chain` a document may import (`docs/adr/0097`), each as the report of a
 * document that defines its constants and proves its facts, so an importer receives it through the
 * one path every import takes.
 *
 * Each is built at the first import that reaches it and kept. It is held by the elaborator and not
 * by a [[Workspace]] because a workspace lives for one file on the command line and for one edit in
 * the language server, and building `Collatz` takes tens of seconds.
 */
final class Developments private (chain: Chain, found: Importable.Found) {
  import Elaborate.{Entry, Kind, Made, Problem, Report, Status}

  private val built: Map[String, Once[Report]] =
    found.byName.map { case (name, one) => name -> Once[Nothing, Report](Right(report(one)))(identity) }

  /** Whether a development of this name can be imported, without building it. */
  def contains(name: String): Boolean = built.contains(name)

  /** The report of the development of this name, built on first use. */
  def get(name: String): Option[Report] = built.get(name).map(_.get)

  /** The registrations that could not be loaded, one line each. */
  def broken: Vector[String] = found.broken

  /** A development that does not build is one refused entry, so the others are still importable. */
  private def report(development: Importable): Report = {
    val exported =
      try development.exported(chain).left.map(_.render(chain.widest.show))
      catch { case NonFatal(error) => Left(error.toString) }
    exported match {
      case Right(handed) =>
        val equations = handed.facts.toMap
        val defined = handed.definitions.map(_._1).toSet
        val definitions = handed.definitions.map { case (name, body) =>
          Entry(name, 0, Kind.Definition, Status.Defined, body.toString, Vector.empty, equations.get(name),
            made = Some(Made.Constant(name, body)))
        }
        val facts = handed.facts.filterNot(fact => defined(fact._1)).map { case (name, theorem) =>
          Entry(name, 0, Kind.Theorem, Status.Proved, theorem.conclusion.toString, Vector.empty, Some(theorem))
        }
        Report(definitions ++ facts, Vector.empty)
      case Left(why) =>
        Report(Vector.empty, Vector.empty, Vector(Problem(0, s"the development ${development.name} does not build: $why", None, None)))
    }
  }
}

object Developments {

  /** Those `found` names, over `chain`. */
  def of(chain: Chain, found: Importable.Found): Developments = new Developments(chain, found)

  /** Those registered on the classpath, over `chain`. */
  def over(chain: Chain): Developments = of(chain, Importable.discovered)
}
