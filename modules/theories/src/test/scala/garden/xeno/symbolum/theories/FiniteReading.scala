package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * A statement about naturals and sequences of naturals read by an evaluator written apart from the
 * proofs: what `PeriodsSpec` and `ModularSpec` check a published statement against the informal
 * claim with.
 *
 * Every quantifier over `num` runs over `0 .. horizon`, so what comes back is a reading of a finite
 * piece of the statement and never a proof of it. `/\` and `==>` stop at the side that decides them,
 * which is what lets a caller's own guard keep a large power or `NUM_GCD 0 0` from being asked for.
 * Anything the reader has no meaning for throws, `NUM_GCD 0 0` among it, because an unread term
 * counted as true or as false would be an answer nobody computed.
 */
private[theories] final case class FiniteReading(
  logic: Logic,
  horizon: Long,
  numbers: Map[FVar, Long] = Map.empty,
  sequences: Map[FVar, Long => Long] = Map.empty,
  depth: Int = 0
) {

  private val Numbers = TyApp(Natural.TypeName, Nil)

  private def unread(t: Term): Nothing = throw new IllegalArgumentException(s"the reading has no meaning for $t")

  def value(t: Term): Long = t match {
    case v: FVar if numbers.contains(v) => numbers(v)
    case Const(Natural.NumberZero, _) => 0L
    case Const(Peano.NumeralOne, _) => 1L
    case App(Const(Peano.NumeralBit0, _), x) => 2 * value(x)
    case App(Const(Peano.NumeralBit1, _), x) => 2 * value(x) + 1
    case App(Const(Natural.NumberSuccessor, _), x) => value(x) + 1
    case App(App(Const(Peano.Addition, _), x), y) => Math.addExact(value(x), value(y))
    case App(App(Const(Peano.Multiplication, _), x), y) => Math.multiplyExact(value(x), value(y))
    case App(App(Const(Peano.Exponentiation, _), x), y) =>
      val base = value(x)
      (1L to value(y)).foldLeft(1L)((acc, _) => Math.multiplyExact(acc, base))
    case App(App(Const(Modular.GcdName, _), x), y) =>
      val (a, b) = (value(x), value(y))
      if (a == 0 && b == 0) unread(t) else BigInt(a).gcd(BigInt(b)).toLong
    case App(f: FVar, x) if sequences.contains(f) => sequences(f)(value(x))
    case other => unread(other)
  }

  def holds(t: Term): Boolean =
    logic.destConj(t).map { case (a, b) => holds(a) && holds(b) }
      .orElse(logic.destDisj(t).map { case (a, b) => holds(a) || holds(b) })
      .orElse(logic.destNot(t).map(a => !holds(a)))
      .orElse(logic.destImp(t).map { case (a, b) => !holds(a) || holds(b) })
      .orElse(logic.destForallPredicate(t).map(p => (0L to horizon).forall(at(p, _))))
      .orElse(logic.destExistsPredicate(t).map(p => (0L to horizon).exists(at(p, _))))
      .getOrElse(t match {
        case App(App(Const(Peano.NonStrictOrder, _), x), y) => value(x) <= value(y)
        case App(App(Const(Peano.StrictOrder, _), x), y) => value(x) < value(y)
        case App(App(Const(Modular.DividesName, _), x), y) =>
          val (a, b) = (value(x), value(y))
          if (a == 0) b == 0 else b % a == 0
        case App(Const(Modular.PrimeName, _), x) =>
          val n = value(x)
          n > 1 && (2L until n).forall(n % _ != 0)
        case _ =>
          Term.destEq(t) match {
            case Some((x, y)) => value(x) == value(y)
            case None => unread(t)
          }
      })

  /** The body of a predicate on `num` at one number. */
  private def at(predicate: Term, number: Long): Boolean = {
    val x = Term.variable(s"reading$depth", Numbers)
    val body = Term.app(predicate, x).toOption.flatMap(Term.betaReduce).getOrElse(unread(predicate))
    copy(numbers = numbers + (x -> number), depth = depth + 1).holds(body)
  }
}
