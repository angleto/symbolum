package garden.xeno.symbolum.tactics

import scala.annotation.tailrec

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.theories.*

/**
 * Every lemma of a library with one arithmetic operator put in place of another of the same type,
 * at one site or at all of them.
 *
 * `Propose.substitutions` is the same idea held to four swaps and to statements without a lambda,
 * chosen so that a person can read what comes out. This is the population that idea has when nothing
 * is chosen, and it is here to measure a source rather than to be read: how many claims it makes,
 * how many the model refutes, and what the prover makes of the rest. `Volume` is what asks.
 *
 * **What is substituted is a list of constants and not every constant of the type.** [[Operators]]
 * holds the arithmetic of each type and the orders on it. An operator swapped for a constant that is
 * not an operation, `NUM_CODE` for `NUM_ADD`, would type-check and would be a claim nobody would
 * make.
 */
object Mutations {

  /** A claim, the lemma it was made from, and what became what. */
  final case class Mutant(from: String, change: String, claim: Term)

  /**
   * The operators that stand in for each other, each row at one type.
   *
   * The orders are rows of their own, since a relation and an operation never share a type. Equality
   * is not in one: it is the kernel's, at every type at once, and what replacing it says is not a
   * mutation of the arithmetic.
   */
  val Operators: Vector[Vector[String]] = Vector(
    Vector(
      Real.Addition,
      Real.Subtraction,
      Real.Multiplication,
      Real.Division,
      Magnitude.MaxName,
      Magnitude.MinName
    ),
    Vector(Real.Order, Real.NonStrictOrder),
    Vector(
      Peano.Addition,
      Peano.Subtraction,
      Peano.Multiplication,
      Peano.Exponentiation,
      Modular.DivName,
      Modular.ModName,
      Modular.GcdName
    ),
    Vector(Peano.StrictOrder, Peano.NonStrictOrder, Modular.DividesName),
    Vector(Integer.Addition, Integer.Multiplication),
    Vector(Integer.AtMost, Integer.Divides),
    Vector(Complex.Add, Complex.Subtraction, Complex.Multiplication),
    Vector(Matrix.Add, Matrix.Mul)
  )

  /**
   * Every mutant of every entry, each claim once, in the order of the library.
   *
   * A claim two lemmas reach is kept under the first of them, and a mutant equal to the lemma it
   * was made from is not one. A mutant that states another lemma is kept: it is what says the
   * screen in front of the prover does not refute a theorem.
   */
  def of(library: Library, theory: Theory): Vector[Mutant] =
    library.entries
      .flatMap { entry =>
        val statement = entry.theorem.conclusion
        for {
          row <- Operators
          from <- row
          sites = occurrences(statement, from)
          if sites > 0
          to <- row
          if to != from
          // A single site is the same claim as every site, so it is made once.
          chosen <- (if (sites > 1) (0 until sites).toVector.map(Some(_)) else Vector.empty) :+ None
          claim <- substituted(statement, from, to, chosen, theory)
          if claim != statement
        } yield Mutant(entry.name, s"$from became $to at ${chosen.fold("every site")(at => s"site ${at + 1}")}", claim)
      }
      .distinctBy(_.claim)

  /** How many times the constant occurs. */
  private def occurrences(term: Term, name: String): Int = term match {
    case Const(found, _) => if (found == name) 1 else 0
    case App(function, argument) => occurrences(function, name) + occurrences(argument, name)
    case Abs(_, body) => occurrences(body, name)
    case _ => 0
  }

  /** The statement with `to` at the chosen occurrence of `from`, or at every one, where that is a term. */
  private def substituted(
    statement: Term,
    from: String,
    to: String,
    chosen: Option[Int],
    theory: Theory
  ): Option[Term] = {
    // The occurrences are counted as they are met, so each step hands on how many it has seen. An
    // abstraction is opened at a variable no parsed or printed name can be, and closed again.
    def go(term: Term, seen: Int, depth: Int): Option[(Term, Int)] = term match {
      case Const(`from`, ty) =>
        val here = if (chosen.forall(_ == seen)) theory.constant(to, ty).toOption else Some(term)
        here.map(_ -> (seen + 1))
      case App(function, argument) =>
        for {
          (left, passed) <- go(function, seen, depth)
          (right, met) <- go(argument, passed, depth)
          applied <- Term.app(left, right).toOption
        } yield applied -> met
      case Abs(binder, _) =>
        val variable = Term.variable(s"($depth)", binder)
        for {
          applied <- Term.app(term, variable).toOption
          opened <- Term.betaReduce(applied)
          (body, met) <- go(opened, seen, depth + 1)
          closed <- Term.abs(variable, body).toOption
        } yield closed -> met
      case other => Some(other -> seen)
    }
    go(statement, 0, 0).map(_._1)
  }

  /**
   * `size` of the items, evenly spaced from the first on, or all of them where there are no more.
   *
   * Evenly spaced and not drawn at random: the library is in the order of its developments, so an
   * even stride takes from each in proportion to what it holds, and two runs take the same items.
   */
  def spaced[A](items: Vector[A], size: Int): Vector[A] =
    if (items.length <= size) items
    else Vector.tabulate(size)(at => items((at.toLong * items.length / size).toInt))

  /** The constants of a claim, by name. */
  def constants(term: Term): Set[String] = {
    @tailrec
    def go(pending: List[Term], found: Set[String]): Set[String] = pending match {
      case Nil => found
      case Const(name, _) :: rest => go(rest, found + name)
      case App(function, argument) :: rest => go(function :: argument :: rest, found)
      case Abs(_, body) :: rest => go(body :: rest, found)
      case _ :: rest => go(rest, found)
    }
    go(List(term), Set.empty)
  }
}
