package garden.xeno.symbolum.tactics

import scala.annotation.tailrec

import garden.xeno.symbolum.kernel.{FVar, Kernel, Term, Type}
import garden.xeno.symbolum.logic.{BoundReached, Classical, Conv, Logic, LogicError, NotOfForm, Propositional}
import garden.xeno.symbolum.theories.{Linarith, LinearFact, LinearForm, Numeral, Order, Positivity}

/**
 * Propositional structure over linear comparisons of the reals, decided by lazy SMT and certified
 * by the kernel.
 *
 * The goal it is for is the one a checker of arguments produces: premises and a conclusion built
 * with the five connectives over propositional atoms and comparisons `<`, `<=`, `=` of linear terms
 * with rational coefficients. `chunks = 2200000 ==> gpu_gb <= 4 ==> (1000000 < chunks /\ gpu_gb <= 4
 * ==> ~fast) ==> ~fast` is one. Neither procedure below takes it alone: `Propositional` reads each
 * comparison as an atom nobody interpreted, so it finds an assignment with `1000000 < chunks` false,
 * and `Linarith` reads a hypothesis that is not a relation as an atom it cannot weigh, so the
 * implication and the negation are invisible to it.
 *
 * == The loop ==
 *
 * The comparisons are abstracted as atoms, which is what `Propositional` does anyway: an atom there
 * is any subterm of type `bool` not built by a connective. Asked about the goal, it either proves it,
 * and then the goal is a propositional tautology over those atoms, or it returns an assignment of
 * the atoms under which the goal is false. The comparisons of that assignment, each read with its
 * sign, are a conjunction of literals; `Linarith` is asked to refute it, and when it does, the
 * refutation is a **theory lemma**, `|- l1 ==> ... ==> lk ==> F`, a kernel theorem over exactly the
 * literals it used. The lemma goes in front of the goal as one more antecedent and the question is
 * put again. Each lemma is false under the assignment that produced it, so no assignment is
 * returned twice, and the loop ends when the propositional procedure proves the goal with the
 * lemmas in front, or when an assignment survives `Linarith`, which is then reported.
 *
 * A negated comparison is put in the form `Linarith` weighs before it is asked: `~(a < b)` is
 * `b <= a` by `LE_OF_NOT_LT`, `~(a <= b)` is `b < a` by `LT_OF_NOT_LE`, and `~(a = b)` is the case
 * split `a < b \/ b < a` out of `LT_TOTAL`, each branch refuted on its own and the two joined by
 * disjunction elimination. A split is made only where the literals without it are not already
 * contradictory, so a lemma that does not need a disequality never pays for one.
 *
 * Every step ends in a theorem. The lemma is assembled from what `Linarith` proved and the library
 * facts above, the final theorem from what `Propositional` replayed and modus ponens with each
 * lemma, and nothing either search says is believed: the conclusion is compared with the goal by
 * the elaborator that called this, as for every method.
 *
 * == A Boolean equation is a connective here ==
 *
 * `p <=> q` is equality at `bool`, which `Propositional` reads as an atom. For each one in the goal
 * three lemmas say what it means, `(p = q) ==> p ==> q`, `(p = q) ==> q ==> p` and `(p ==> q) ==>
 * (q ==> p) ==> (p = q)`, proved by `Kernel.eqMp` and `Kernel.deductAntisym`, and they go in front
 * of the goal from the first round. Without them an argument stated with `<=>` would come back with
 * an assignment that gives the equation and its two sides values no reading allows.
 *
 * == What a surviving assignment says ==
 *
 * It is a countermodel of the goal **read in this fragment**: the atoms that are not comparisons as
 * independent truth values, and the comparisons as `Linarith` reads them, where a product of two
 * unknowns, an application `f x` and a quotient by an unknown are atoms of their own. When every
 * atom is a Boolean variable, a truth value, a Boolean equation or a comparison between linear
 * forms over variables, and `Linarith` decided that the comparisons can hold together, the goal is
 * false and the refusal says so with `LogicError.Standing.Decided`. Anywhere else the same
 * assignment is reported with the standing `Unread`, because `f x < 1` and `f y > 2` with `x = y`
 * survive here and are contradictory.
 */
final class Lra private (
  val linarith: Linarith,
  private val propositional: Propositional,
  private val logic: Logic,
  /**
   * The most theory lemmas one goal may learn before the loop stops and says so.
   *
   * A count rather than a measure of the work, which is the choice to be argued. A round is one
   * call of the solver and between one and `2^d` calls of `Linarith` for `d` disequalities, so
   * rounds do not cost the same. The alternative was a deadline in wall-clock time, and it was
   * rejected because a checker of proofs answers the same on every machine or it is not a checker:
   * a document proved on a quiet machine and refused on a busy one is a document nobody can cite.
   * Termination does not depend on it: every lemma rules out the assignment that produced it and
   * there are finitely many, so the bound protects the time a caller waits and nothing else.
   * [[Lra.Rounds]] carries the value and the measurement that chose it.
   */
  val rounds: Int
) {

  import Lra.*

  private val rules = logic.rules
  private val reals = linarith.reals

  /**
   * The goal, proved, or the refusal that says why not.
   *
   * Leading universal quantifiers come off before the loop and go back on after it, so the
   * comparisons are about the variables the goal quantified rather than about bound indices.
   */
  def prove(goal: Term): Either[TacticError, Kernel.Thm] =
    for {
      stripped <- TacticError.lift(Logic.stripForall(goal))
      (variables, body) = stripped
      _ <- if (Term.typeOf(body) == Type.Bool) Right(()) else Left(FromLogic(NotOfForm("a proposition", goal)))
      definitions <- TacticError.lift(traverse(equivalences(body))(meaning).map(_.flatten))
      proved <- search(goal, body, definitions, Vector.empty)
      closed <- TacticError.lift(rules.genAll(proved, variables.toList))
    } yield closed

  /* ------------------------------------------------------------------ the loop */

  /**
   * One round, and the next while a lemma was learned.
   *
   * `fixed` are the lemmas giving each Boolean equation its meaning, `learned` the theory lemmas so
   * far, in the order they were learned, which is the order they are put in front of the goal.
   */
  @tailrec
  private def search(
    goal: Term,
    body: Term,
    fixed: Vector[Kernel.Thm],
    learned: Vector[Kernel.Thm]
  ): Either[TacticError, Kernel.Thm] = {
    val premises = fixed ++ learned
    val asked = premises.foldRight(Right(body): Either[LogicError, Term])((premise, acc) =>
      acc.flatMap(logic.mkImp(premise.conclusion, _)))

    asked.map(propositional.decide) match {
      case Left(error) => Left(FromLogic(error))

      case Right(Propositional.Verdict.Proved(theorem)) =>
        // The query is `p1 ==> ... ==> pn ==> body`, `p1` outermost, so the premises are detached
        // in the order they were put in front.
        TacticError.lift(premises.foldLeft(Right(theorem): Either[LogicError, Kernel.Thm])((acc, premise) =>
          acc.flatMap(rules.mp(_, premise))))

      case Right(Propositional.Verdict.Countermodel(assignment)) =>
        val literals = assignment.filter { case (atom, _) => comparison(atom) }
        if (literals.isEmpty) Left(SurvivingAssignment(goal, assignment, None, learned.size, faithful(assignment)))
        else if (learned.size >= rounds) Left(FromLogic(BoundReached(Lra.Limit, learned.size, rounds, goal)))
        else
          conflict(literals) match {
            case Left(theory) => Left(SurvivingAssignment(goal, assignment, Some(theory), learned.size, faithful(assignment)))
            case Right(lemma) =>
              // A lemma already held would mean the solver returned an assignment it falsifies,
              // and the loop would never end on its own; it is a defect and said so, not repeated.
              if (premises.exists(_.conclusion == lemma.conclusion))
                Left(FromLogic(NotOfForm(s"an assignment the theory lemmas allow; the solver returned one ${Lra.Limit} already rules out, which is a defect here", goal)))
              else search(goal, body, fixed, learned :+ lemma)
          }

      case Right(Propositional.Verdict.Undecided(why)) => Left(FromLogic(NotOfForm(why, goal)))
      case Right(Propositional.Verdict.Refused(why)) => Left(FromLogic(NotOfForm(why, goal)))
    }
  }

  /** Whether an atom is a comparison of two reals that `Linarith` reads as a relation. */
  private def comparison(atom: Term): Boolean =
    LinearFact.relation(reals, atom).isRight

  /**
   * Whether an assignment over these atoms is an assignment over the goal itself: every atom a
   * Boolean variable, a truth value, a Boolean equation whose meaning the lemmas fixed, or a
   * comparison whose two sides are linear forms over variables.
   */
  private def faithful(assignment: Vector[(Term, Boolean)]): Boolean =
    assignment.forall { case (atom, _) =>
      atom match {
        case FVar(_, ty) if ty == Type.Bool => true
        case _ if atom == logic.truth || atom == logic.falsity => true
        case _ if booleanEquation(atom).isDefined => true
        case _ =>
          sides(atom).exists { case (left, right) =>
            Vector(left, right).forall(side => LinearForm.of(reals, side).exists(_.atoms.forall(variable)))
          }
      }
    }

  /* ------------------------------------------------------------- theory lemmas */

  /**
   * `|- l1 ==> ... ==> lk ==> F` over the literals the refutation used, or `Linarith`'s refusal.
   *
   * A literal is the atom when the assignment made it true and its negation when it made it false,
   * so the lemma's antecedents are subformulas the solver already numbered.
   */
  private def conflict(literals: Vector[(Term, Boolean)]): Either[LogicError, Kernel.Thm] =
    for {
      read <- traverse(literals) { case (atom, value) => literal(atom, value) }
      facts = read.collect { case Literal.Fact(theorem) => theorem }
      disequalities = read.collect { case Literal.Disequality(theorem) => theorem }
      absurd <- refute(facts, disequalities.toList)
      written <- traverse(literals) { case (atom, value) => if (value) Right(atom) else logic.mkNot(atom) }
      used = written.filter(absurd.hypotheses.contains)
      _ <-
        if (absurd.hypotheses.forall(used.contains)) Right(())
        else Left(NotOfForm("a refutation resting on the literals only; it rests on more, which is a defect here", absurd.conclusion))
      lemma <- used.foldRight(Right(absurd): Either[LogicError, Kernel.Thm])((antecedent, acc) =>
        acc.flatMap(rules.disch(antecedent, _)))
    } yield lemma

  /**
   * One literal as `Linarith` weighs it, carrying the literal as its hypothesis.
   *
   * The positive comparisons are themselves, assumed. The two negated orders become the opposite
   * order through a library fact specialised by the instance wanted rather than by position, and
   * a negated equation is kept whole for [[refute]] to split.
   */
  private def literal(atom: Term, value: Boolean): Either[LogicError, Literal] =
    if (value) assume(atom).map(Literal.Fact.apply)
    else
      for {
        negated <- logic.mkNot(atom)
        held <- assume(negated)
        read <- Order.destOrder(reals, atom) match {
          case Some((left, right, true)) =>
            opposite(Order.LeOfNotLt, negated, Order.lessEqualConstant(reals), right, left, held).map(Literal.Fact.apply)
          case Some((left, right, false)) =>
            opposite(Order.LtOfNotLe, negated, lessThan, right, left, held).map(Literal.Fact.apply)
          case None => Right(Literal.Disequality(held))
        }
      } yield read

  /** `held : ~(a R b)` as `b R' a`, by the library fact `name : !x y. ~(x R y) ==> y R' x`. */
  private def opposite(
    name: String,
    negated: Term,
    relation: Either[LogicError, Term],
    left: Term,
    right: Term,
    held: Kernel.Thm
  ): Either[LogicError, Kernel.Thm] =
    for {
      fact <- linarith.order.fact(name)
      constant <- relation
      flipped <- LogicError.lift(Term.appAll(constant, List(left, right)))
      wanted <- logic.mkImp(negated, flipped)
      instance <- rules.specTo(fact, wanted)
      result <- rules.mp(instance, held)
    } yield result

  private def lessThan: Either[LogicError, Term] = Positivity.lessThanConstant(reals)

  /**
   * `F` from the facts, splitting on a disequality only where the facts alone do not give it.
   *
   * The result carries as hypotheses the literals it used, and only those: `Linarith.support` names
   * which facts the certificate weighed and the refutation is rebuilt over them. Where the rebuilt
   * one is refused, which can happen when a completed square drawn from a dropped fact was what
   * the certificate weighed, the refutation over every fact is kept, which is sound and only
   * larger.
   */
  private def refute(facts: Vector[Kernel.Thm], disequalities: List[Kernel.Thm]): Either[LogicError, Kernel.Thm] =
    linear(facts) match {
      case Right(absurd) => Right(absurd)
      case Left(refusal) =>
        disequalities match {
          case Nil => Left(refusal)
          case disequality :: rest =>
            for {
              equation <- logic.destNot(disequality.conclusion).toRight(NotOfForm("a negation", disequality.conclusion))
              sides <- Term.destEq(equation).toRight(NotOfForm("an equation between reals", equation))
              (left, right) = sides
              total <- reals.law("LT_TOTAL")
              less <- lessThan
              below <- LogicError.lift(Term.appAll(less, List(left, right)))
              above <- LogicError.lift(Term.appAll(less, List(right, left)))
              tail <- logic.mkDisj(equation, above)
              whole <- logic.mkDisj(below, tail)
              cases <- rules.specTo(total, whole)
              belowCase <- assume(below).flatMap(held => refute(facts :+ held, rest))
              equalCase <- assume(equation).flatMap(rules.notElim(disequality, _))
              aboveCase <- assume(above).flatMap(held => refute(facts :+ held, rest))
              joined <- assume(tail).flatMap(rules.disjElim(_, equalCase, aboveCase))
              absurd <- rules.disjElim(cases, belowCase, joined)
            } yield absurd
        }
    }

  /** `F` from the facts by `Linarith`, resting on the facts its certificate weighed. */
  private def linear(facts: Vector[Kernel.Thm]): Either[LogicError, Kernel.Thm] = {
    def over(chosen: Vector[Kernel.Thm]): Either[LogicError, Kernel.Thm] =
      for {
        claim <- chosen.foldRight(Right(logic.falsity): Either[LogicError, Term])((fact, acc) =>
          acc.flatMap(logic.mkImp(fact.conclusion, _)))
        proved <- linarith.prove(claim)
        detached <- chosen.foldLeft(Right(proved): Either[LogicError, Kernel.Thm])((acc, fact) => acc.flatMap(rules.mp(_, fact)))
      } yield detached

    def implying(conclusion: Term): Either[LogicError, Term] =
      facts.foldRight(Right(conclusion): Either[LogicError, Term])((fact, acc) => acc.flatMap(logic.mkImp(fact.conclusion, _)))

    implying(logic.falsity).flatMap(linarith.support) match {
      case Right(support) =>
        val weighed = support.hypotheses.map(_._1).toSet
        val chosen = facts.filter(fact => weighed.contains(fact.conclusion))
        if (chosen.size < facts.size) over(chosen).orElse(over(facts)) else over(facts)

      // `Linarith` refuses a conclusion `F` it cannot reach as a goal of the wrong shape, which says
      // nothing about the facts: measured on `x <= 4 /\ ~(3 < x)`, the refusal was `NotOfForm` and
      // its standing `Unread`. The same facts are asked for `0 < 0`, a relation it decides, which is
      // valid exactly when the facts cannot all hold; that refusal says whether it decided, and it
      // is the one reported.
      case Left(shape) =>
        val decided = for {
          zero <- Numeral.of(reals, BigInt(0))
          less <- lessThan
          never <- LogicError.lift(Term.appAll(less, List(zero, zero)))
          claim <- implying(never)
        } yield linarith.prove(claim)
        decided match {
          case Right(Left(refusal)) => Left(refusal)
          case _ => Left(shape)
        }
    }
  }

  /* ---------------------------------------------------------- Boolean equations */

  /** Every equation at `bool` the connectives of `body` reach, once each, innermost first. */
  private def equivalences(body: Term): Vector[(Term, Term, Term)] = {
    def walk(term: Term): Vector[(Term, Term, Term)] =
      logic.destConj(term).orElse(logic.destDisj(term)).orElse(logic.destImp(term)) match {
        case Some((left, right)) => walk(left) ++ walk(right)
        case None =>
          logic.destNot(term) match {
            case Some(inner) => walk(inner)
            case None =>
              booleanEquation(term) match {
                case Some((left, right)) => walk(left) ++ walk(right) :+ ((term, left, right))
                case None => Vector.empty
              }
          }
      }
    walk(body).distinct
  }

  private def booleanEquation(term: Term): Option[(Term, Term)] =
    Term.destEq(term).filter { case (left, _) => Term.typeOf(left) == Type.Bool }

  /** The two sides of a comparison: an order of either kind, or an equation. */
  private def sides(atom: Term): Option[(Term, Term)] =
    Order.destOrder(reals, atom).map { case (left, right, _) => (left, right) }.orElse(Term.destEq(atom))

  /**
   * The three lemmas fixing what `p = q` at `bool` means, closed.
   *
   * `(p = q) ==> p ==> q` and `(p = q) ==> q ==> p` by `Kernel.eqMp`, the second after turning the
   * equation round, and `(p ==> q) ==> (q ==> p) ==> (p = q)` by `Kernel.deductAntisym`.
   */
  private def meaning(equivalence: (Term, Term, Term)): Either[LogicError, Vector[Kernel.Thm]] = {
    val (whole, p, q) = equivalence
    for {
      held <- assume(whole)
      forward <- assume(p).flatMap(a => LogicError.lift(Kernel.eqMp(held, a)))
        .flatMap(rules.disch(p, _)).flatMap(rules.disch(whole, _))
      turned <- Conv.sym(held)
      backward <- assume(q).flatMap(b => LogicError.lift(Kernel.eqMp(turned, b)))
        .flatMap(rules.disch(q, _)).flatMap(rules.disch(whole, _))
      pq <- logic.mkImp(p, q)
      qp <- logic.mkImp(q, p)
      fromP <- assume(pq).flatMap(i => assume(p).flatMap(rules.mp(i, _)))
      fromQ <- assume(qp).flatMap(i => assume(q).flatMap(rules.mp(i, _)))
      both = Kernel.deductAntisym(fromQ, fromP)
      introduced <- rules.disch(qp, both).flatMap(rules.disch(pq, _))
    } yield Vector(forward, backward, introduced)
  }

  /* ---------------------------------------------------------------- utilities */

  private def variable(term: Term): Boolean = term match {
    case FVar(_, _) => true
    case _ => false
  }

  private def assume(term: Term): Either[LogicError, Kernel.Thm] = LogicError.lift(Kernel.assume(term))

  private def traverse[A, B](items: Vector[A])(f: A => Either[LogicError, B]): Either[LogicError, Vector[B]] =
    items.foldLeft(Right(Vector.empty): Either[LogicError, Vector[B]])((acc, item) => acc.flatMap(done => f(item).map(done :+ _)))
}

object Lra {

  /** How a limit is named in a refusal, which is how a reader finds it here. */
  val Limit: String = "Lra.Rounds"

  /**
   * The most theory lemmas one goal learns, the bound [[Lra.rounds]] argues for as a count.
   *
   * What decided it, measured on 2026-12-01 with `LraSpec` on the laptop of that day: every goal
   * there proves within two lemmas, and the goal needing two takes about 135 milliseconds, the
   * propositional replay and three or four `Linarith` calls included. Sixty-four is thirty-two
   * times what any goal measured needed, at a cost in the order of seconds for goals of that size
   * before a refusal. What it does not cover: no corpus of real arguments was measured, and a goal
   * with many independent comparisons, or a lemma needing several disequalities split, costs more
   * per round; `LraSpec` holds the bound's refusal at one, and raising this line can only add
   * proofs.
   */
  val Rounds: Int = 64

  /** A literal as the theory reads it: a relation it weighs, or a disequality to split on. */
  private enum Literal {
    case Fact(theorem: Kernel.Thm)
    case Disequality(theorem: Kernel.Thm)
  }

  /**
   * Over the chain's classical logic and its `Linarith`, reading goals in `logic`, which is the
   * widest signature the caller elaborates in.
   */
  def apply(linarith: Linarith, classical: Classical, logic: Logic, rounds: Int = Rounds): Lra =
    new Lra(linarith, Propositional.over(classical, logic), logic, rounds)
}
