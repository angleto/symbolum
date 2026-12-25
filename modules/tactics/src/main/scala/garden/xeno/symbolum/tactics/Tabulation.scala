package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.{Logic, Rewrite}
import garden.xeno.symbolum.theories.{Chain, Magnitude, Natural, Numeral, Rational, Real, RealTheory, Series}

/**
 * A claim about functions of the naturals, read at fixed indices as a claim about finitely many
 * reals, so that a counterexample to it can be solved for rather than sampled.
 *
 * == Why sampling does not reach these ==
 *
 * A function `f : num -> real` is sampled as a function whose every value is drawn on its own, so
 * the functions a sampler meets are noise. The false claims that survive it fail on thin sets of
 * functions: `f` identically nought, `g` dropping by a factor of a thousand in one step, `f` and
 * `g` tied by one linear relation. Measured on 2026-12-11 over the six such claims in
 * `RefutationCorpusSpec`, two thousand draws of each of three families of functions refuted none
 * of four of them, and a family chosen to contain their witnesses was rejected because it is
 * chosen from the answers.
 *
 * == What this does instead ==
 *
 * Every natural variable is given a value, a frame, and the recurrences of the sum and the product
 * are unfolded at it, as the chain proves them: `Sum f (SUC (SUC 0))` becomes `f 0 + f 1`. Every application of a
 * function variable at a closed index is then a real unknown of its own, and the claim is a claim
 * about those. Where an unknown is multiplied by another, divides, or sits under anything that is
 * not arithmetic, it is **fixed** at a value, and the rest is linear: one factor of each product is
 * chosen, the factor with fewer unknowns, the right one on a tie. A `max` or a `min` is two cases,
 * as a truncated difference is in [[Refutation]]. What comes out is a premise set over real
 * variables that `Refutation` decides by the simplex, and a point it finds is read back into
 * values for the original variables: a whole number for each natural and, for each function, the
 * table of the values it was given, nought elsewhere.
 *
 * **Nothing here has to be right for the answer to be.** The point read back is evaluated against
 * the claim as written, by the model, before `Refutation` reports it; an unfolding that read a
 * recurrence wrongly, or a case split that dropped a case, costs a counterexample that is not
 * found, never one that is not a counterexample. That is also why the unfoldings are the chain's
 * own theorems rather than a second copy of what `Sum` means: a rewrite with a theorem is an
 * equation, so the reduced claim says what the claim said at that frame.
 *
 * == What it does not reach ==
 *
 * A claim with a variable of any type other than `num`, `real` and `num -> real`; a function
 * applied at an index that is not closed once the naturals are fixed, as under a binder; an
 * operator over a function other than the sum and the product, or a chain that does not hold
 * their recurrences; and a witness that needs a natural past two or a fixed value past the ones
 * drawn. Each of those leaves the claim where the sampler left it.
 */
private[tactics] final class Tabulation(
  reals: RealTheory,
  evaluate: Evaluate,
  unfoldings: Vector[Rewrite.Rule]
) {
  import Tabulation.*

  /**
   * The reduced premise sets, at most `attempts` of them, in the order they should be tried.
   *
   * Rounds are the outer loop and frames the inner one: the `r`-th round puts the `r`-th choice of
   * values for the fixed unknowns at every frame and every case, so the first round is every frame
   * with every fixed unknown at nought, and a claim false at a tie of its naturals and a tie of its
   * unknowns is met in the first few systems.
   */
  def systems(premises: Vector[Term], negation: Term, attempts: Int): Iterator[Reading] = {
    val terms = premises :+ negation
    val variables = terms.flatMap(Term.freeVariables).distinct.sortBy(_.name)
    val functions = variables.filter(_.ty == summand)
    val naturals = variables.filter(_.ty == Refutation.naturalType)
    val others = variables.filterNot(variable => functions.contains(variable) || naturals.contains(variable))

    if (functions.isEmpty || others.exists(_.ty != Real.realType)) Iterator.empty
    else {
      // Each frame is read once and its cases kept, since unfolding is the expensive half and the
      // fixings vary only the values put into what it produced.
      val read = frames(naturals).map(frame => frame -> reduced(terms, functions, naturals, frame)).toVector
      val usable = for {
        case (frame, Some(cases)) <- read
        current <- cases
      } yield (frame, current, fixings(current))

      // A case with nothing to fix is one system whatever the round, so it is put once; and two
      // frames or two rounds that come to the same system are one attempt rather than two. Without
      // either, a true claim that is linear once tabulated spends its whole budget putting one
      // infeasible system to the simplex again and again, which buys nothing.
      Iterator
        .range(0, attempts)
        .flatMap(round => usable.iterator.flatMap { case (frame, current, fixing) =>
          if (fixing.isEmpty && round > 0) None else fixed(current, fixing, frame, round)
        })
        .distinctBy(_.premises)
        .take(attempts)
    }
  }

  /**
   * The same system with every `a <= b` in it made `a < b`, or nothing where it holds none.
   *
   * The point a simplex gives is a corner of the region, where some `<=` holds as an equality. Read
   * back into `Double` the two sides of that one are two rounded numbers of one value, which
   * `Evaluate.compared` does not call equal when it confirms a refutation, so a claim false on a
   * whole region would be lost at the one place where it is not told. Off the corner every premise
   * holds by a margin. Where the claim is false on the boundary alone this system has no point.
   * `docs/adr/0100` has the count of corners that were not confirmed and what asking again costs.
   */
  def inside(reading: Reading): Option[Reading] = {
    val strict = reading.premises.map {
      case App(App(Const(Real.NonStrictOrder, _), left), right) => ordered(left, right, strict = true)
      case premise => Some(premise)
    }
    traverse(strict)(identity).filter(_ != reading.premises).map(premises => reading.copy(premises = premises))
  }

  /**
   * The terms at one frame, unfolded and with every application of a function variable at a closed
   * index made a real unknown, split into the cases `max` and `min` make; or nothing where some
   * function variable survives, which is a frame this cannot read.
   */
  private def reduced(
    terms: Vector[Term],
    functions: Vector[FVar],
    naturals: Vector[FVar],
    frame: Map[FVar, BigInt]
  ): Option[Vector[Case]] =
    for {
      substitution <- traverse(naturals)(variable => spelled(frame(variable)).map(variable -> _)).map(_.toMap)
      placed <- traverse(terms)(term => Term.substitute(substitution, term).toOption)
      unfolded <- traverse(placed)(unfold)
      tabulated <- traverse(unfolded)(tabulate(_, functions.toSet))
      if !tabulated.exists(term => Term.freeVariables(term).exists(functions.contains))
    } yield split(Case(tabulated, Vector.empty), Refutation.Branches)

  /** The unfoldings applied until none applies, or nothing where they did not settle. */
  private def unfold(term: Term): Option[Term] =
    if (unfoldings.isEmpty) Some(term)
    else
      Rewrite.rewriteReporting(unfoldings, term).toOption.collect {
        case (equation, Rewrite.Stop.Settled) => Term.destEq(equation.conclusion).map(_._2)
      }.flatten

  /** `n` as `SUC (SUC ... ZERO)`, the form every recurrence over `num` is stated at. */
  private def spelled(value: BigInt): Option[Term] =
    for {
      zero <- reals.theory.constant(Natural.NumberZero, Refutation.naturalType).toOption
      successor <- reals.theory
        .constant(Natural.NumberSuccessor, Type.fun(Refutation.naturalType, Refutation.naturalType))
        .toOption
      spelled <- (BigInt(0) until value).foldLeft(Option(zero: Term))((inner, _) =>
        inner.flatMap(term => Term.app(successor, term).toOption)
      )
    } yield spelled

  /**
   * Every application `f k` with `k` closed replaced by an unknown named after both, or nothing
   * where a function variable sits under a binder, which a value per index cannot stand for.
   */
  private def tabulate(term: Term, functions: Set[FVar]): Option[Term] = term match {
    case App(function: FVar, index) if functions.contains(function) =>
      closed(index).map(at => Term.variable(unknown(function.name, at), Real.realType))
    case App(function, argument) =>
      for {
        left <- tabulate(function, functions)
        right <- tabulate(argument, functions)
        applied <- Term.app(left, right).toOption
      } yield applied
    case abstraction: Abs =>
      Option.unless(Term.freeVariables(abstraction).exists(functions.contains))(abstraction)
    case other => Some(other)
  }

  /** The value of a closed term of type `num`, where the model has one. */
  private def closed(term: Term): Option[BigInt] =
    Option
      .when(Term.freeVariables(term).isEmpty)(term)
      .flatMap(evaluate.value(_, Map.empty))
      .collect { case Model.Whole(value) => value }

  /**
   * Each `max a b` and `min a b` made its two cases, up to `limit` of them.
   *
   * `max a b` is `a` where `b <= a` and `b` where `a < b`, and the two conditions cover every pair,
   * so the terms have a point exactly where one case does. Past `limit` the remaining choices are
   * left in place and the system that reads them will decline them, which is the same answer
   * `Refutation.Branches` gives a truncation past it.
   */
  private def split(current: Case, limit: Int): Vector[Case] =
    (current.terms ++ current.conditions).iterator.flatMap(choice).nextOption() match {
      case None => Vector(current)
      case Some((whole, upper, left, right)) =>
        val alternatives = for {
          (taken, condition) <- Vector(
            if (upper) left -> ordered(right, left, strict = false) else left -> ordered(left, right, strict = false),
            if (upper) right -> ordered(left, right, strict = true) else right -> ordered(right, left, strict = true)
          )
          relation <- condition
          replaced <- traverse(current.terms)(replace(_, whole, taken))
          conditions <- traverse(current.conditions)(replace(_, whole, taken))
        } yield Case(replaced, conditions :+ relation)
        if (alternatives.length != 2 || limit < 2) Vector(current)
        else alternatives.flatMap(split(_, limit / 2))
    }

  /** The first `max` or `min` in a term with no bound variable inside it, and which it is. */
  private def choice(term: Term): Option[(Term, Boolean, Term, Term)] = term match {
    case App(App(Const(name, _), left), right)
        if (name == Magnitude.MaxName || name == Magnitude.MinName) && Term.isLocallyClosed(term) =>
      choice(left).orElse(choice(right)).orElse(Some((term, name == Magnitude.MaxName, left, right)))
    case App(function, argument) => choice(function).orElse(choice(argument))
    case _ => None
  }

  /** `left < right` or `left <= right` between reals. */
  private def ordered(left: Term, right: Term, strict: Boolean): Option[Term] =
    reals.theory
      .constant(if (strict) Real.Order else Real.NonStrictOrder, Type.fun(Real.realType, Type.fun(Real.realType, Type.Bool)))
      .toOption
      .flatMap(order => Term.appAll(order, List(left, right)).toOption)

  /** Every occurrence of `target` in `term` replaced by `by`. */
  private def replace(term: Term, target: Term, by: Term): Option[Term] =
    if (term == target) Some(by)
    else
      term match {
        case App(function, argument) =>
          for {
            left <- replace(function, target, by)
            right <- replace(argument, target, by)
            applied <- Term.app(left, right).toOption
          } yield applied
        case other => Some(other)
      }

  /**
   * One case at the `round`-th choice of values for the unknowns it has to fix, or nothing where
   * the values could not be written as terms.
   *
   * The first rounds are the ties [[Refutation]] already spends a third of its points on, nought,
   * one and minus one in every combination, and the rest are the near coordinates read to the
   * hundredth, so every value fixed is a rational and the system stays exact.
   */
  private def fixed(current: Case, fixing: Vector[FVar], frame: Map[FVar, BigInt], round: Int): Option[Reading] = {
    val all = current.terms ++ current.conditions
    val values = fixing.zipWithIndex.map { case (variable, position) => variable -> value(position, round, fixing.length) }

    for {
      substitution <- traverse(values) { case (variable, number) => numeral(number).map(variable -> _) }
      premises <- traverse(all)(term => Term.substitute(substitution.toMap, term).toOption)
    } yield Reading(
      premises,
      solution => assignment(frame, values.map { case (variable, number) => variable.name -> number }.toMap ++ solution)
    )
  }

  /** The unknowns a case has to fix to be linear, in the order their values are drawn. */
  private def fixings(current: Case): Vector[FVar] =
    (current.terms ++ current.conditions)
      .foldLeft(Vector.empty[FVar])((chosen, term) => nonlinear(term, chosen))
      .sortBy(_.name)

  /**
   * The unknowns that have to be fixed for this term to be linear, added to those already chosen.
   *
   * Walked through the arithmetic a linear form reads, with the unknowns already fixed counted as
   * numbers. A product of two parts that both still carry unknowns fixes the part with fewer, the
   * right one on a tie; a divisor fixes all of its own; and anything that is not arithmetic, a
   * comparison, a connective or a numeral fixes every unknown under it.
   */
  private def nonlinear(term: Term, chosen: Vector[FVar]): Vector[FVar] = {
    def open(current: Term, fixed: Vector[FVar]): Vector[FVar] =
      unknowns(current).filterNot(fixed.contains)

    def all(current: Term, fixed: Vector[FVar]): Vector[FVar] = fixed ++ open(current, fixed)

    def walk(current: Term, fixed: Vector[FVar]): Vector[FVar] = current match {
      case App(App(Const(name, _), left), right) if Linear.contains(name) =>
        walk(right, walk(left, fixed))
      case App(Const(name, _), argument) if name == Real.Negation || name == Logic.Negation =>
        walk(argument, fixed)
      case App(App(Const(name, _), left), right) if name == Real.Multiplication =>
        val (leftOpen, rightOpen) = (open(left, fixed), open(right, fixed))
        if (leftOpen.isEmpty || rightOpen.isEmpty) walk(right, walk(left, fixed))
        else if (leftOpen.length < rightOpen.length) walk(right, all(left, fixed))
        else walk(left, all(right, fixed))
      case App(App(Const(name, _), left), right) if name == Real.Division =>
        walk(left, all(right, fixed))
      case App(App(Const(Term.EqualityName, _), left), right) => walk(right, walk(left, fixed))
      case _: FVar => fixed
      case other if open(other, fixed).isEmpty => fixed
      case other => all(other, fixed)
    }

    walk(term, chosen)
  }

  /** The unknowns of a term: its free real variables, which after tabulation are all there are. */
  private def unknowns(term: Term): Vector[FVar] =
    Term.freeVariables(term).toVector.filter(_.ty == Real.realType).sortBy(_.name)

  /**
   * The value the `position`-th of `count` fixed unknowns takes in the `round`-th round.
   *
   * The ties first, every combination of nought, one and minus one. Then two scales in turn: the
   * near coordinate `Refutation` draws a real from, `[-3, 3]` read to the hundredth, and a
   * **magnitude** from a thousandth to a thousand, log-uniform, with a sign of its own. The second
   * is there because a fixed unknown is a factor, and what a factor does depends on its size before
   * its sign: measured on 2026-12-12, the two claims of the corpus that divide by a fixed unknown
   * want one in `(0, 1/2)` beside another that is positive, which the near scale meets at about one
   * round in twenty-four, and the witness the classification wrote for one of them divides by a
   * thousandth. Read to the thousandth, so every value fixed is a rational and the system stays
   * exact.
   */
  private def value(position: Int, round: Int, count: Int): Rational = {
    val ties = BigInt(Ties.length).pow(count)
    if (round < ties) Ties(((BigInt(round) / BigInt(Ties.length).pow(position)) % Ties.length).toInt)
    else {
      val drawn = round - ties.toInt
      val step = drawn / 2 + 1
      val coordinate = Discovery.coordinate(position, step)
      if (drawn % 2 == 0) Rational.of(BigInt(math.round(coordinate * Hundredths)), BigInt(Hundredths))
      else {
        val sign = if (Discovery.coordinate(position + count, step) < 0) -1 else 1
        Rational.of(BigInt(math.round(sign * math.pow(10.0, coordinate) * Thousandths)), BigInt(Thousandths))
      }
    }
  }

  /** A rational as a term over the reals: a numeral, a quotient of two, or the negation of one. */
  private def numeral(number: Rational): Option[Term] = {
    def constant(name: String, ty: Type): Option[Term] = reals.theory.constant(name, ty).toOption
    val binary = Type.fun(Real.realType, Type.fun(Real.realType, Real.realType))
    for {
      top <- Numeral.of(reals, number.numerator.abs).toOption
      quotient <-
        if (number.denominator == 1) Some(top)
        else
          for {
            division <- constant(Real.Division, binary)
            bottom <- Numeral.of(reals, number.denominator).toOption
            applied <- Term.appAll(division, List(top, bottom)).toOption
          } yield applied
      signed <-
        if (number.numerator >= 0) Some(quotient)
        else constant(Real.Negation, Type.fun(Real.realType, Real.realType)).flatMap(Term.app(_, quotient).toOption)
    } yield signed
  }

  /**
   * The values a solution gives, read back into the claim's own variables.
   *
   * A function is its table and nought at every index the claim never read, which is a choice and
   * a harmless one: an index the claim never read is one its truth does not depend on, and the
   * model checks the claim at the whole function anyway.
   */
  private def assignment(frame: Map[FVar, BigInt], values: Map[String, Rational]): Map[String, Model.Value] = {
    def real(number: Rational): Option[Model.Value] =
      Model.Quantity.of(number.numerator.toDouble / number.denominator.toDouble)

    val tables = values.toVector
      .flatMap { case (name, number) => indexed(name).map { case (function, index) => function -> (index -> number) } }
      .groupMap(_._1)(_._2)
      .map { case (function, entries) => function -> entries.toMap }

    val wholes = frame.map { case (variable, number) => variable.name -> (Model.Whole(number): Model.Value) }
    val plain = values.collect { case (name, number) if indexed(name).isEmpty => name -> real(number) }.collect {
      case (name, Some(number)) => name -> number
    }
    val functions = tables.map { case (function, table) =>
      function -> (Model.Mapping(Refutation.naturalType, {
        case Model.Whole(index) => real(table.getOrElse(index, Rational.zero))
        case _ => None
      }): Model.Value)
    }
    wholes ++ plain ++ functions
  }
}

object Tabulation {

  /**
   * A premise set over real variables, and how a point satisfying it is read back into the
   * variables of the claim it came from.
   */
  final case class Reading(premises: Vector[Term], back: Map[String, Rational] => Map[String, Model.Value])

  /** The terms of one case, and the conditions under which the case is the one that holds. */
  private final case class Case(terms: Vector[Term], conditions: Vector[Term])

  /**
   * The recurrences this unfolds, from the chain that proves them: the sum's and the product's,
   * at nought and at a successor. Nothing where the chain does not reach the series.
   */
  def unfoldings(chain: Chain): Vector[Rewrite.Rule] =
    Vector(Series.AtZero, Series.AtSuccessor, Series.ProdAtZero, Series.ProdAtSuccessor)
      .flatMap(name => chain.series.fact(name).flatMap(Rewrite.Rule.of(chain.logic, _)).toOption)

  /** The type of a function of the naturals into the reals, which is what is tabulated. */
  private val summand: Type = Type.fun(Refutation.naturalType, Real.realType)

  /** How many frames are read at most: every tie of up to two naturals, and nine of three or more. */
  private val Frames: Int = 9

  /** The values every fixed unknown takes first, the ties `Refutation` uses for a real. */
  private val Ties: Vector[Rational] = Vector(Rational.zero, Rational.one, -Rational.one)

  /** The resolution a near fixed value is read at. */
  private val Hundredths: Int = 100

  /** The resolution a fixed magnitude is read at, which is its smallest. */
  private val Thousandths: Int = 1000

  /** The comparisons and connectives a linear reading walks through. */
  private val Linear: Set[String] = Set(
    Real.Addition,
    Real.Subtraction,
    Real.Order,
    Real.NonStrictOrder,
    Logic.Conjunction,
    Logic.Disjunction,
    Logic.Implication
  )

  /**
   * The frames: every natural at nought, one or two, in every combination, and nothing past them.
   *
   * The ties `Refutation` already spends a third of its points on, and for the reason it gives: a
   * claim about the naturals that is false is nearly always false at nought, one or two. Frames past
   * them were tried and measured on 2026-12-12: with six near draws of `n` beside its three ties, the
   * budget was spread over nine frames, and the two claims of the corpus that divide by a fixed
   * unknown were found at the hundredth attempt and not at the seventy-fifth, every witness at
   * `n = 0`. A natural past two is the sampler's, which draws them.
   */
  private def frames(naturals: Vector[FVar]): Iterator[Map[FVar, BigInt]] =
    Iterator.range(0, 3.pow(naturals.length).min(Frames)).map { step =>
      naturals.zipWithIndex.map { case (variable, position) =>
        variable -> BigInt((step / 3.pow(position)) % 3)
      }.toMap
    }

  extension (base: Int) private def pow(exponent: Int): Int =
    (1 to exponent).foldLeft(1)((product, _) => (product.toLong * base).min(Int.MaxValue / 3L).toInt)

  /** The unknown standing for `function` at `index`, named so that no parsed variable can be it. */
  private def unknown(function: String, index: BigInt): String = s"$function($index)"

  /** The function and the index an unknown stands for, where the name is one of those. */
  private def indexed(name: String): Option[(String, BigInt)] = {
    val open = name.lastIndexOf('(')
    Option
      .when(open > 0 && name.endsWith(")"))((name.take(open), name.substring(open + 1, name.length - 1)))
      .flatMap { case (function, digits) => digits.toIntOption.map(index => function -> BigInt(index)) }
  }

  /** Every element mapped, or nothing as soon as one is not. */
  private def traverse[A, B](items: Vector[A])(f: A => Option[B]): Option[Vector[B]] =
    items.foldLeft(Option(Vector.empty[B]))((acc, item) => acc.flatMap(done => f(item).map(done :+ _)))
}
