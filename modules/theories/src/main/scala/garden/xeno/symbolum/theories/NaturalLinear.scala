package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Linear arithmetic over the naturals, as a procedure a caller outside this module can ask.
 *
 * The procedure is `NumberSteps.numLin`, which settles a comparison or an equation of naturals, the
 * denial of one, or a conjunction or a disjunction of them, from facts that are comparisons of
 * naturals or denials of one, by carrying everything to the reals through `real_of_num` and handing
 * it to `Linarith` with every image known to be non-negative. A strict comparison crosses as a gap
 * of one, `a < b` as `real_of_num a + 1 <= real_of_num b`, which is where the integrality of the
 * naturals reaches the reals and the only place it does: `m < SUC n ==> m <= n` is proved, and a
 * claim that needs more of it than that, `0 < k ==> n * k = 1 ==> k = 1` for one, is refused.
 *
 * A denied equation, a hypothesis or the denial of one disjunct of the goal, is read as the two
 * strict orders it leaves, each tried in turn, so `x < 2 ==> x = 0 \/ x = 1` is proved;
 * `docs/adr/0099` is the decision, and `NumberSteps.Budget` bounds how many facts one goal may hand
 * to `Linarith` that way.
 *
 * It was written for the derivations beside `Complex` and stayed private to this module. The proof
 * language's `arith` was its first caller outside it and the tactic surface, `Prove`, is the
 * second: until 2026-12-11 `!n:num. !m:num. 0 < n ==> 0 < m ==> 0 < n + m` was refused there while
 * the same claim over the reals was proved, because no address sent a goal over `num` anywhere but
 * the propositional skeleton. `docs/adr/0089` is the decision.
 *
 * Built over the widest link's kit, because that kit's lookup reaches every fact the procedure
 * cites (`NUM_LE_ANTISYM`, `NUM_REAL_LE_BACK`, `NUM_REAL_NONNEG`, `NUM_LE_OF_NOT_LT` and the
 * embedding equations) from whichever link holds it.
 */
final class NaturalLinear private (steps: NumberSteps) {

  private val logic: Logic = steps.kit.logic

  /**
   * `goal` from `facts`, or the refusal.
   *
   * The goal's leading quantifiers come off and its antecedents are assumed beside `facts`, the
   * conclusion is put to the procedure, and the antecedents and the quantifiers go back on, so what
   * comes back is `goal` resting on exactly what `facts` rest on. The quantified variables are
   * renamed away from everything free in `facts`, because a fact about a variable that happens to
   * share a bound name is about a different number.
   *
   * This was the proof language's own wrapper around the procedure, `Elaborate.underQuantifiers`,
   * until the tactic surface needed the same thing: `!n:num. n <= n + 1 by arith` and
   * `!a:num. !b:num. a < b ==> a <= b by arith` were refused there as "expected a comparison of
   * naturals" until 2026-12-07, although each is the same question as the goal after `fix` and
   * `assume`. It moved here rather than being copied, so the two callers cannot come to disagree
   * about what a goal with a premise means.
   */
  def apply(facts: Seq[Kernel.Thm], goal: Term): Either[LogicError, Kernel.Thm] =
    opened(facts, goal).flatMap(claim => claim.closing(steps.numLin(claim.facts, claim.conclusion)))

  /** `goal` from nothing, by everything the procedure has. */
  def prove(goal: Term): Either[LogicError, Kernel.Thm] = apply(Vector.empty, goal)

  /**
   * `goal` from nothing with no denied equation spent, so that a goal with one among its premises is
   * refused.
   *
   * What the tactic surface asks first. Its other routes prove some of those goals for a fraction of
   * what the case split costs, and asked first the split would answer before them.
   */
  def withoutCases(goal: Term): Either[LogicError, Kernel.Thm] =
    opened(Vector.empty, goal).flatMap(claim => claim.closing(steps.unsplit(claim.facts, claim.conclusion)))

  /** [[prove]] where it has a denied equation to spend, and `None` where it would repeat [[withoutCases]]. */
  def byCases(goal: Term): Option[Either[LogicError, Kernel.Thm]] =
    opened(Vector.empty, goal).toOption
      .filter(claim => steps.deniesAnEquation(claim.facts, claim.conclusion))
      .map(claim => claim.closing(steps.numLin(claim.facts, claim.conclusion)))

  /** A goal with its quantifiers opened and its antecedents among the facts. */
  private final case class Opened(variables: List[FVar], antecedents: List[Term], facts: Seq[Kernel.Thm], conclusion: Term) {

    /** The goal, from a proof of its conclusion. */
    def closing(proof: Either[LogicError, Kernel.Thm]): Either[LogicError, Kernel.Thm] =
      antecedents.reverse
        .foldLeft(proof)((acc, a) => acc.flatMap(logic.rules.disch(a, _)))
        .flatMap(logic.rules.genAll(_, variables))
  }

  private def opened(facts: Seq[Kernel.Thm], goal: Term): Either[LogicError, Opened] = {
    def premisesOf(body: Term): (List[Term], Term) =
      logic.destImp(body) match {
        case Some((antecedent, rest)) =>
          val (more, conclusion) = premisesOf(rest)
          (antecedent :: more, conclusion)
        case None => (Nil, body)
      }
    val avoid = (goal +: facts.flatMap(f => f.conclusion +: f.hypotheses)).flatMap(Term.freeVariables).toSet
    for {
      stripped <- Logic.stripForall(goal)
      fresh = stripped._1.foldLeft(Vector.empty[FVar])((chosen, v) => chosen :+ Conv.freshVariable(v.name, v.ty, avoid ++ chosen))
      held <- LogicError.lift(Kernel.assume(goal))
      body <- logic.rules.specPrefix(held, fresh.toList)
      (antecedents, conclusion) = premisesOf(body.conclusion)
      assumed <- antecedents.foldLeft[Either[LogicError, Vector[Kernel.Thm]]](Right(Vector.empty))((acc, a) =>
        for { done <- acc; h <- LogicError.lift(Kernel.assume(a)) } yield done :+ h)
    } yield Opened(fresh.toList, antecedents, facts ++ assumed, conclusion)
  }
}

object NaturalLinear {

  /** The procedure over `chain`. */
  def of(chain: Chain): Either[LogicError, NaturalLinear] =
    Semiring.construct(chain.peano).map(semiring => new NaturalLinear(new NumberSteps(chain.decision.kit, semiring)))

  /**
   * Whether `term` is of the shape the procedure reads as a goal: a comparison of naturals, an
   * equation between naturals, the denial of one, or a conjunction or a disjunction of such.
   *
   * A shape test and not a promise: what passes it can still be refused, for a product the
   * procedure cannot bound or a fact it cannot read. It is what `Prove` asks to decide whether a
   * goal's conclusion belongs here, so it reads the conclusion only; the antecedents are the
   * procedure's to accept or refuse.
   */
  def reads(logic: Logic, term: Term): Boolean = {
    val numbers = TyApp(Natural.TypeName, Nil)
    def comparison(t: Term): Boolean = t match {
      case App(App(Const(name, _), _), _) if name == Peano.StrictOrder || name == Peano.NonStrictOrder => true
      case _ => Term.destEq(t).exists(sides => Term.typeOf(sides._1) == numbers)
    }
    def shape(t: Term): Boolean =
      logic.destConj(t).map(p => shape(p._1) && shape(p._2))
        .orElse(logic.destDisj(t).map(p => shape(p._1) && shape(p._2)))
        .orElse(logic.destNot(t).map(comparison))
        .getOrElse(comparison(t))
    shape(term)
  }
}
