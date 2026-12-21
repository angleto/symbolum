package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

import java.util.ServiceLoader
import scala.jdk.CollectionConverters.*
import scala.util.control.NonFatal

/**
 * A development beside the chain that a proof document may `import` by name.
 *
 * `Collatz`, `Fractran` and `EuclidAlgorithm` sit beside the chain: nothing below needs their
 * constants, and making one a link moves `Chain.widest`, the reading register and the guide's map,
 * and charges its construction to every build of the chain. An import charges it to the documents
 * that name it, and only to them, which is the principle `docs/adr/0073` gives a document's imports:
 * what a document rests on is what its imports say. `docs/adr/0097` is the decision.
 *
 * What an importer sees is what an imported document gives it: the definitions, made again in its
 * own theory by `Elaborate.make` from the same bodies, so they are the same constants
 * (`docs/adr/0008`), and the facts, cited under their names, so a price stops at them and names them
 * as `NAME.FACT`. Nothing is asserted on the way: every fact is a theorem the development proved.
 *
 * Discovery is by presence: an implementation names itself in
 * `META-INF/services/garden.xeno.symbolum.theories.Importable` beside its own code, and
 * [[Importable.discovered]] finds it there. One that cannot be loaded is reported by name and the
 * others are still found.
 */
trait Importable {

  /** The name an `import` line uses. */
  def name: String

  /** The development built over `chain`, as an importer sees it. */
  def exported(chain: Chain): Either[LogicError, Importable.Exported]
}

object Importable {

  /**
   * What an importer sees: the constants with the bodies that define them, in an order where each
   * comes after the constants its body names, and the facts by name, the defining equations among
   * them under the constant's own name.
   */
  final case class Exported(
    definitions: Vector[(String, Term)],
    facts: Vector[(String, Kernel.Thm)]
  )

  /** The developments found on the classpath by name, and what could not be loaded, each said once. */
  final case class Found(byName: Map[String, Importable], broken: Vector[String])

  /**
   * Every implementation registered on the classpath. A registration that fails to load is a line
   * of [[Found.broken]], so one broken development does not hide the rest.
   */
  def discovered: Found = {
    val iterator = ServiceLoader.load(classOf[Importable], getClass.getClassLoader).iterator()
    @annotation.tailrec
    def go(found: Map[String, Importable], broken: Vector[String]): Found = {
      val next =
        try { if (iterator.hasNext) Some(Right(iterator.next())) else None }
        catch { case NonFatal(error) => Some(Left(s"${error.getClass.getSimpleName}: ${error.getMessage}")) }
      next match {
        case None => Found(found, broken)
        case Some(Right(one)) if found.contains(one.name) =>
          go(found, broken :+ s"${one.name} is registered twice; the first registration is kept")
        case Some(Right(one)) => go(found + (one.name -> one), broken)
        case Some(Left(why)) => go(found, broken :+ why)
      }
    }
    go(Map.empty, Vector.empty)
  }

  /**
   * What a development whose theory is `theory` hands an importer: every constant it defined beyond
   * the chain, read off the theory rather than off a list, with `equations` as their defining
   * equations, and `facts`.
   *
   * Refused when an import could not make the development again: a type, an undefined constant or an
   * axiom the chain does not have, or a definition with no equation among `equations`.
   */
  def handed(
    chain: Chain,
    theory: Theory,
    equations: Map[String, Kernel.Thm],
    facts: Map[String, Kernel.Thm]
  ): Either[LogicError, Exported] = {
    val base = chain.widest.theory
    val added = theory.definitions -- base.definitions.keySet
    val undefinable = (theory.typeOperators.keySet -- base.typeOperators.keySet) ++
      (theory.undefinedConstants -- base.undefinedConstants) ++ (added.keySet -- equations.keySet)
    for {
      _ <- undefinable.toVector.sorted.headOption.map(MissingDefinition(_)).toLeft(())
      _ <- theory.axioms.find(axiom => !base.axioms.contains(axiom))
        .map(NotOfForm("an axiom the chain asserts", _)).toLeft(())
      definitions <- ordered(added)
    } yield Exported(definitions, (equations.toVector ++ facts.toVector).sortBy(_._1))
  }

  /** `bodies`, each after the others its own body names. */
  private def ordered(bodies: Map[String, Term]): Either[LogicError, Vector[(String, Term)]] = {
    @annotation.tailrec
    def go(done: Vector[(String, Term)], left: Vector[(String, Term)]): Either[LogicError, Vector[(String, Term)]] = {
      val waiting = left.map(_._1).toSet
      left.partition { case (_, body) => constantsOf(body).intersect(waiting).isEmpty } match {
        case (Vector(), Vector()) => Right(done)
        case (Vector(), (_, body) +: _) => Left(NotOfForm("a body naming no constant defined through it", body))
        case (ready, rest) => go(done ++ ready, rest)
      }
    }
    go(Vector.empty, bodies.toVector.sortBy(_._1))
  }

  /** The names of the constants a term mentions. */
  private def constantsOf(term: Term): Set[String] = term match {
    case Const(name, _) => Set(name)
    case App(fn, arg) => constantsOf(fn) ++ constantsOf(arg)
    case Abs(_, body) => constantsOf(body)
    case _ => Set.empty
  }
}
