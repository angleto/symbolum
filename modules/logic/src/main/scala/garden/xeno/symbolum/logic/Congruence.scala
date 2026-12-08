package garden.xeno.symbolum.logic

import garden.xeno.symbolum.kernel.*

/**
 * A goal whose premises include equations between terms, proved by using those equations
 * everywhere: in the conclusion, in the other premises, and under any function.
 *
 * `a = b ==> f b = f a` and `a = b ==> p a ==> p b` are the shape. Each is true for every `f` and
 * `p`, and each was refused by every procedure the tactic surface had until 2026-12-06: the
 * propositional ones read `a = b` and `f b = f a` as two unrelated atoms, and the arithmetic ones
 * do not read an uninterpreted function at all. `docs/adr/0084` is the decision.
 *
 * == How ==
 *
 * The premises are assumed, and the equations among them, between terms that are not propositions,
 * are completed into a ground rewrite system: each equation is oriented from the larger side to the
 * smaller in an order that compares by size and then by `Term.ordering`, and every equation is
 * rewritten with all the others until none changes. Over ground terms, which these are once the
 * leading quantifiers are opened at fixed variables, that procedure stops, and what it stops at
 * rewrites two terms to one normal form exactly when the equations and congruence make them equal:
 * an overlap between two ground left sides is one occurring inside the other, and the rewriting
 * that ends the loop removes it. Then the conclusion and every premise are rewritten with the
 * system, an equation whose sides became one term reads as `T`, and what is left is handed to the
 * propositional procedure the caller supplied, with the rewritten premises in front.
 *
 * Every step is a theorem: the system is built from the assumed premises with `Conv.sym` and
 * `Conv.trans`, the rewriting is `Rewrite`'s, and the premises are discharged again at the end.
 *
 * == What it does not do ==
 *
 * An equation under a quantifier in a premise is not used, because it is not ground: `!x. f x = g
 * x` among the premises is passed to the propositional procedure as the atom it is. An equation
 * between propositions is not used either, because the propositional procedure reads it as an
 * equivalence and a rewrite would only rename an atom. And the conclusion is only rewritten, never
 * searched: a goal that needs an equation chosen, rather than every equation applied, is out of
 * reach here and is the chaining search's business.
 */
final class Congruence private (logic: Logic, skeleton: Term => Either[LogicError, Kernel.Thm]) {

  private val rules: Rules = logic.rules

  /** The goal, proved, or the refusal of whichever step could not continue. */
  def prove(goal: Term): Either[LogicError, Kernel.Thm] =
    for {
      stripped <- Logic.stripForall(goal)
      (variables, body) = stripped
      (antecedents, conclusion) = premisesOf(body)
      assumed <- Congruence.sequence(antecedents.map(a => LogicError.lift(Kernel.assume(a))))
      parts <- Congruence.sequence(assumed.map(conjuncts)).map(_.flatten)
      equations = parts.filter(t => Term.destEq(t.conclusion).exists { case (l, _) => Term.typeOf(l) != Type.Bool })
      _ <- if (equations.isEmpty) Left(NotOfForm("an implication with an equation between terms among its premises", goal)) else Right(())
      system <- complete(equations.toVector)
      ruled <- Rewrite.Rule.all(logic, system)
      premises <- Congruence.sequence(parts.map(p => normalise(ruled, p.conclusion).flatMap(e => LogicError.lift(Kernel.eqMp(e, p)))))
      target <- normalise(ruled, conclusion)
      after <- Term.destEq(target.conclusion).map(_._2).toRight(NotOfForm("an equation", target.conclusion))
      implication <- premises.foldRight[Either[LogicError, Term]](Right(after))((p, acc) => acc.flatMap(logic.mkImp(p.conclusion, _)))
      proved <- skeleton(implication)
      detached <- premises.foldLeft[Either[LogicError, Kernel.Thm]](Right(proved))((acc, p) => acc.flatMap(rules.mp(_, p)))
      reversed <- Conv.sym(target)
      back <- LogicError.lift(Kernel.eqMp(reversed, detached))
      discharged <- antecedents.reverse.foldLeft[Either[LogicError, Kernel.Thm]](Right(back))((acc, a) => acc.flatMap(rules.disch(a, _)))
      closed <- rules.genAll(discharged, variables.toList)
    } yield closed

  /** `A1 ==> ... ==> An ==> C` as the premises and `C`. */
  private def premisesOf(body: Term): (List[Term], Term) =
    logic.destImp(body) match {
      case Some((antecedent, rest)) =>
        val (more, conclusion) = premisesOf(rest)
        (antecedent :: more, conclusion)
      case None => (Nil, body)
    }

  /** A theorem with its conjunctions taken apart, the whole kept beside the halves. */
  private def conjuncts(theorem: Kernel.Thm): Either[LogicError, Vector[Kernel.Thm]] =
    logic.destConj(theorem.conclusion) match {
      case None => Right(Vector(theorem))
      case Some(_) =>
        for {
          left <- rules.conjElim1(theorem).flatMap(conjuncts)
          right <- rules.conjElim2(theorem).flatMap(conjuncts)
        } yield (theorem +: left) ++ right
    }

  /** `|- t = t'`, `t'` the normal form under the system with every `s = s` in it read as `T`. */
  private def normalise(system: Vector[Rewrite.Rule], term: Term): Either[LogicError, Kernel.Thm] =
    for {
      rewritten <- settled(system, term)
      after <- Term.destEq(rewritten.conclusion).map(_._2).toRight(NotOfForm("an equation", rewritten.conclusion))
      truths <- Rewrite.depthConv(reflexive)(after)
      both <- Conv.trans(rewritten, truths)
    } yield both

  /** `|- (s = s) = T` at a reflexive equation, and nothing anywhere else. */
  private val reflexive: Rewrite.Conversion = term =>
    Term.destEq(term) match {
      case Some((l, r)) if l == r => rules.eqTruthIntro(Kernel.refl(l))
      case _ => Right(Conv.refl(term))
    }

  /**
   * The rewriting of `term` to its normal form, or the refusal that says which limit stopped it.
   *
   * The two refusals are the ones `Induct` raises for the same two stops, and they are kept apart
   * for the reason `GrewPastCeiling` gives: running out of steps is settled by a higher limit and
   * running out of room is made worse by one. Each carries the term reached, which is a true
   * equation's right side, so a surface renders it in the reader's notation.
   */
  private def settled(system: Vector[Rewrite.Rule], term: Term): Either[LogicError, Kernel.Thm] =
    Rewrite.rewriteReporting(system, term).flatMap { case (equation, stop) =>
      stop match {
        case Rewrite.Stop.Settled => Right(equation)
        case Rewrite.Stop.Steps => Left(NotNormalised(reached(equation, term)))
        case Rewrite.Stop.Size(nodes) => Left(GrewPastCeiling(reached(equation, term), nodes, Rewrite.DefaultCeiling))
      }
    }

  /** The right side of the rewriting's equation, or the term handed in when it is not one. */
  private def reached(equation: Kernel.Thm, term: Term): Term =
    Term.destEq(equation.conclusion).map(_._2).getOrElse(term)

  /**
   * The equations, oriented and rewritten with each other until none changes.
   *
   * Bounded by a number of passes proportional to the number of equations, because each pass that
   * changes something makes one side strictly smaller in a well-founded order and the bound is
   * reached only by a defect here; reaching it is a refusal and never a system handed on.
   */
  private def complete(equations: Vector[Kernel.Thm]): Either[LogicError, Vector[Kernel.Thm]] = {
    def pass(current: Vector[Kernel.Thm]): Either[LogicError, Vector[Kernel.Thm]] =
      current.indices.foldLeft[Either[LogicError, Vector[Kernel.Thm]]](Right(current)) { (acc, index) =>
        acc.flatMap { system =>
          if (index >= system.size) Right(system)
          else {
            val others = system.patch(index, Nil, 1)
            for {
              ruled <- Rewrite.Rule.all(logic, others)
              reduced <- reduce(ruled, system(index))
            } yield reduced match {
              case Some(equation) => system.updated(index, equation)
              case None => others
            }
          }
        }
      }

    def loop(current: Vector[Kernel.Thm], remaining: Int): Either[LogicError, Vector[Kernel.Thm]] =
      if (remaining == 0) Left(NotOfForm("a set of equations whose completion settles", logic.truth))
      else
        pass(current).flatMap { next =>
          if (next.map(_.conclusion) == current.map(_.conclusion)) Right(next) else loop(next, remaining - 1)
        }

    Congruence.sequence(equations.map(orient)).map(_.flatten).flatMap(oriented => loop(oriented, 4 * oriented.size + 8))
  }

  /** One equation with both sides rewritten by the others, oriented again; `None` when it became `s = s`. */
  private def reduce(others: Vector[Rewrite.Rule], equation: Kernel.Thm): Either[LogicError, Option[Kernel.Thm]] =
    for {
      sides <- Term.destEq(equation.conclusion).toRight(NotOfForm("an equation", equation.conclusion))
      left <- settled(others, sides._1)
      right <- settled(others, sides._2)
      backwards <- Conv.sym(left)
      through <- Conv.trans(backwards, equation)
      joined <- Conv.trans(through, right)
      oriented <- orient(joined)
    } yield oriented

  /** `|- l = r` with `l` the larger side, or `None` where the two sides are one term. */
  private def orient(equation: Kernel.Thm): Either[LogicError, Option[Kernel.Thm]] =
    Term.destEq(equation.conclusion) match {
      case None => Left(NotOfForm("an equation", equation.conclusion))
      case Some((l, r)) if l == r => Right(None)
      case Some((l, r)) if Congruence.order.lt(l, r) => Conv.sym(equation).map(Some(_))
      case Some(_) => Right(Some(equation))
    }
}

object Congruence {

  /**
   * The order equations are oriented by: size first, then `Term.ordering`.
   *
   * Size first is what makes it a reduction order on ground terms. A term rewritten inside a
   * context changes the size of the whole by the same amount as the part, and where sizes tie the
   * structural order meets its first difference inside the part, so replacing a larger part by a
   * smaller one always makes the whole smaller; and there are finitely many terms of a size over the
   * symbols of one goal, so no rewriting goes down forever.
   */
  val order: Ordering[Term] = new Ordering[Term] {
    def compare(a: Term, b: Term): Int = {
      val bySize = Rewrite.nodesOf(a).compare(Rewrite.nodesOf(b))
      if (bySize != 0) bySize else Term.ordering.compare(a, b)
    }
  }

  /** The procedure over `logic`, handing what is left after rewriting to `skeleton`. */
  def apply(logic: Logic, skeleton: Term => Either[LogicError, Kernel.Thm]): Congruence = new Congruence(logic, skeleton)

  private def sequence[A](results: Seq[Either[LogicError, A]]): Either[LogicError, Vector[A]] =
    results.foldLeft[Either[LogicError, Vector[A]]](Right(Vector.empty))((acc, r) => acc.flatMap(done => r.map(done :+ _)))
}
