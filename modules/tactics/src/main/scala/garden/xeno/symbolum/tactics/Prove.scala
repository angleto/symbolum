package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*
import garden.xeno.symbolum.theories.{Activity, Chain, Convergence, Field, Ideal, Library, Linarith, LinearForm, NaturalLinear, Order, Real, RealTheory, Ring, Signature, Value}

/**
 * One entry point for "prove this goal", and one rule for which refusal survives.
 *
 * Until this existed every caller wrote its own two lines — try LINARITH, then RING — and kept
 * whichever refusal came last. That is how a goal whose real obstacle is division came back saying
 * "restate it as an equation": LINARITH refused for the right reason, RING refused because a
 * strict inequality is not an equation, and the caller reported the second.
 *
 * Measured on the frozen corpus of 2026-09-07, five goals were refused and **none** of the five
 * messages named the actual obstacle. The taxonomy was right — every refusal arrived as a
 * `RestateTheProblem`, which looks well formed — and the content came from whoever spoke last.
 *
 * == The rule ==
 *
 * The procedure whose fragment recognises the goal's shape is the one whose refusal is reported.
 * LINARITH decides goals about the order, equalities between reals, and conjunctions of those;
 * RING decides equations. A goal of neither shape is nobody's, and that is said as itself rather
 * than borrowed from a procedure that was never the right address.
 *
 * The rule is shape-directed rather than confidence-directed on purpose. "Which procedure got
 * furthest" would need a measure of progress that neither procedure reports, and inventing one
 * would put a guess in the one place this repository is careful not to guess.
 *
 * == The one thing asked after everything else ==
 *
 * Since 2026-09-15 a goal none of the procedures settle and no single lemma states is put to
 * `Chaining`, which is backward chaining over the library with the obligations of a match becoming
 * subgoals and each subgoal offered back to everything above. It can only add a theorem: its failure
 * leaves the refusal the shape rule chose, because it recognises no shape and so has no claim on the
 * message.
 *
 * == What it does not do ==
 *
 * It does not try harder than the procedures do. A goal both could take is offered to both, and if
 * both refuse both refusals are carried, because a caller that can read only one of them is better
 * served by the one for its shape and a caller that can read both learns more than either.
 *
 * And it does not route to `Field`. `Field` is asked, on an equation the other two have refused,
 * but only for what it would charge: it settles such a goal by cancelling a denominator, which
 * costs `~(d = 0)` for each one and takes the quantifier off the variable that condition names.
 * Returning that theorem from here would hand a conditional result to callers who read this
 * method's `Right` as "proved", which is the misleading thing this repository exists not to do. So
 * the theorem is discarded and the price is reported as [[ProvableOnlyUnder]]: a caller that wants
 * it asks `Field` itself, where the sequent shows what the theorem rests on. Naming the condition
 * is also what a caller can act on, where "the two normal forms differ" is not.
 */
final class Prove private (
  val order: Order,
  val ring: Ring,
  val linarith: Linarith,
  val field: Field,
  val reals: Signature,
  /**
   * The lemmas this development already holds, and the connectives to apply one with.
   *
   * Asked before the decision procedures, and the reason is a measurement rather than an ordering
   * principle. `!x. 0 <= x * x` is `SQUARE_NONNEG`, a lemma sitting four lines from the prover, and
   * until 2026-09-11 asking for it got a refusal: LINARITH is the right address for an inequality
   * and then took no goal whose atom is a product of unknowns without hypotheses to multiply, so
   * the answer was "nobody here can do this" from a system that had it written down. Reading
   * somebody else's benchmark is what turned that from a suspicion into a row. LINARITH takes this
   * goal as well since 2026-09-18, by completing the square, and the lookup is still asked first.
   *
   * A lookup rather than a search: `Apply` decides what the lemma's variables must be for its
   * conclusion to *be* the goal, and only a candidate that then owes **nothing** is used. A lemma
   * that would settle the goal at the cost of an obligation is not a proof of the goal, and taking
   * one would put a hypothesis on the left of a theorem this method's `Right` says is unconditional.
   *
   * `None` is a development with no library, and it is a real configuration rather than a degraded
   * one: `Prove.construct` over somebody's own order has no facts to look in until they pass some.
   */
  val library: Option[(Library, Logic)],
  /**
   * The classical extension, where the caller holds one, and what it buys is completeness.
   *
   * `Option` for the same reason [[library]] is one: an `Order` has never heard of the classical
   * axioms, so a prover built over somebody's own order has none and says so by doing less. Only
   * [[Prove.construct]] over a `Chain` can supply it, because only a chain carries one.
   *
   * **A second `Classical` must never be built here to fill the gap.** `Classical.construct`
   * asserts the choice axiom into a theory, so building one over a logic that already has it is
   * two theories declaring one name, which is the case `docs/adr/0008` leaves open and
   * `SoundnessAttackSpec` derives `|- F` from. The capability is absent or it is passed in.
   */
  val classical: Option[Classical],
  /**
   * The table of defined constants this can evaluate at concrete arguments, where there is one.
   *
   * `Option` for the reason [[classical]] is one, and the reason is the same both times: what
   * `Value` stands on — `Digits`, `Modular` and `Linarith` — are pieces a chain has assembled and
   * an `Order` has not, so a prover built over somebody's own order has no table and says so by
   * doing less. Only [[Prove.construct]] over a `Chain` can supply it.
   *
   * It cannot be missing on a goal that needs it, which is worth saying because the type does not:
   * a term naming `NUM_DIV` cannot be stated against a signature that has never heard of `num`, so
   * a prover with no table is a prover no such goal reaches.
   */
  val value: Option[Value],
  /**
   * The procedure that decides a series over its fragment, where the prover was built over a chain.
   *
   * `Option` for the reason [[value]] is one: `converges` and `Sum` are constants a chain has
   * assembled and an `Order` has never heard of, so a prover over somebody's own order has no
   * such procedure and no goal of its shape can even be stated against it.
   */
  val convergence: Option[Convergence],
  /**
   * Linear arithmetic over the naturals, where the prover was built over a chain.
   *
   * `Option` for the reason [[convergence]] is one: `num` and `real_of_num` are a chain's, and a
   * prover over somebody's own order has never heard of either, so no goal of this shape can be
   * stated against it. It is its own procedure and not this prover's [[linarith]]: it decides over
   * the chain's own `Linarith`, which is built with the default bounds, so a caller that moved the
   * bounds of the one passed in has not moved these.
   */
  val naturals: Option[NaturalLinear]
) {

  /**
   * What it READS a goal in, which need not be what it DECIDES over.
   *
   * The two were one object until 2026-09-10 and the reason was that a `RealTheory` was the only
   * development there was. It stopped being true when the naturals landed: `Chain.standard`
   * assembles a signature holding `num` beside `real`, and until this parameter existed no entry
   * point a caller drives could so much as **parse** a goal mentioning a natural number, so
   * everything that work bought was reachable only from inside `modules/theories`.
   *
   * Reading wider than deciding is the honest arrangement and not a compromise. The procedures
   * below are decision procedures for fragments of the reals and they refuse everything else by
   * name, which is this repository's rule for a tactic. A goal about `num` now gets read and then
   * refused for what it is, where before it could not be stated; "I cannot parse that" and "that is
   * outside my fragment" are different answers and only the second is true.
   */

  /**
   * A goal in the theory's notation, proved or refused with the refusal that fits its shape.
   *
   * The text is read first, so a goal that does not parse is a [[RepairTheText]] and never a
   * complaint from a procedure that was handed nothing.
   */
  def apply(text: String): Either[TacticError, Prove.Outcome] =
    TacticError.lift(reals.proposition(text)).flatMap(apply)

  /**
   * The same, for a goal already read.
   *
   * **What comes back is an [[Prove.Outcome]] and not a theorem, and the case is the point.** A
   * goal can be settled at the price its own logic asks, or settled after the free route was cut
   * short by `Intuitionistic.Fuel` and the classical procedure charged the choice axiom instead.
   * The two are the same theorem at two prices, and until 2026-09-18 they were the same answer:
   * `docs/adr/0031` is the decision and `docs/adr/0023` is where the defect was written down and
   * left. A case rather than a field, for the reason `docs/adr/0026` gives at the twin site in
   * `Domain.close`: a caller that reads only the settled case stops compiling instead of believing
   * a price.
   */
  def apply(goal: Term): Either[TacticError, Prove.Outcome] =
    Activity.within("Prove", reals.show(goal)) { routed(goal) }

  /** [[apply]], under the unit it is recorded as. */
  private def routed(goal: Term): Either[TacticError, Prove.Outcome] =
    held(goal) match {
      case Some(theorem) => Right(Prove.Outcome.Settled(theorem))
      case None =>
        decided(goal) match {
          case Right(outcome) => Right(outcome)
          // Asked last, and its failure changes no refusal. The rule this class is about is that the
          // procedure whose fragment recognises the goal's shape is the one whose refusal is
          // reported, and chaining recognises no fragment: it either reaches the goal or does not,
          // so it can add a theorem and must not take a message away from the procedure that had
          // something to say. `Chaining.prove` names its own bound to a caller that asks it
          // directly, which `chained` deliberately does not turn into a refusal here.
          //
          // [[underHypotheses]] is asked after it and on the same terms, for the same reason: it
          // reads no shape either, and it is asked **after** the whole goal has been tried so that
          // nothing already proved changes route or price. What it can do is exactly what neither
          // of the two above can, which is spend the goal's own premises.
          case Left(refusal) =>
            chained(goal)
              .orElse(underHypotheses(goal))
              .map(Prove.Outcome.Settled.apply)
              .orElse(lastResort(goal))
              .map(Right(_))
              .orElse(byCases(goal))
              .getOrElse(Left(refusal))
        }
    }

  /**
   * The goal as an instance of a lemma already held, owing nothing.
   *
   * Every entry is tried rather than the first that matches, because two developments can hold a
   * name each and because a lemma that matches and owes an obligation must not stop the search: the
   * next one may match and owe none. The order among those that owe nothing does not matter, since
   * each is a proof of the same goal.
   */
  /**
   * What this prover settles **without** chaining: the scan, then the decision procedures.
   *
   * The two steps [[apply]] takes before it reaches `Chaining`, published because two callers need
   * them and neither can get at them otherwise.
   *
   * A caller that wants the cheap answer is one: chaining is bounded but not free, and a consumer
   * asking many goals it expects to be refused pays for a search every time.
   *
   * The other is a test of `Chaining` itself, and it is the one that forced this method to exist.
   * `Chaining` takes its leaf as an argument, and the obvious leaf to hand it in a test is this
   * prover — which now **contains** a `Chaining`, so what is measured is two searches nested, at
   * twice the depth asked for. Two assertions about the depth bound passed for the wrong reason that
   * way and two others failed for it; what they were reading was the leaf's own search, not the
   * bound under test.
   */
  def directly(goal: Term): Either[TacticError, Kernel.Thm] =
    held(goal).map(Right(_)).getOrElse(decided(goal).map(_.theorem))

  /**
   * The library searched rather than scanned: a lemma that owes an obligation, and the obligation
   * proved by everything above.
   *
   * [[held]] is the scan and takes only what owes nothing, for the reason its own comment gives.
   * This is what makes the ones it turns away usable, and it is the first thing here that puts two
   * lemmas together. `Chaining` carries the loop, the index and the bounds; what is passed in is the
   * leaf, which is this class's own two steps, so a subgoal of a chained proof is offered to RING,
   * to LINARITH, to the propositional fragment and to the scan before anything recurses.
   *
   * `None` where there is no library, which is the same real configuration [[library]] describes.
   */
  private def chained(goal: Term): Option[Kernel.Thm] =
    Activity.within("chaining")(searchFor(goal)) match {
      case Some(Chaining.Outcome.Proved(theorem, _)) => Some(theorem)
      case _ => None
    }

  /**
   * The chaining search over this prover's own leaf, with what it found or the bound it reached.
   *
   * Public because two callers cannot get at it otherwise and both are ones this repository cares
   * about. A measurement wants to know **which** lemmas were chained, and the theorem does not say:
   * `Derivation.restingOn` answers a coarser question and a search that used one lemma and a search
   * that used two are the claim being made and its negation. And a session that wants to know
   * whether it was the bound that stopped it, rather than the absence of a route, has nowhere else
   * to ask: [[apply]] deliberately reports the procedure's refusal and not this one, for the reason
   * its own comment gives.
   *
   * `None` where there is no library, which is the configuration [[library]] describes rather than a
   * degraded one.
   */
  def searchFor(goal: Term): Option[Chaining.Outcome] =
    chaining.map(search => search.prove(goal, target => held(target).orElse(decided(target).toOption.map(_.theorem))))

  /**
   * The goal with its own hypotheses assumed, proved, and the assumptions discharged again.
   *
   * The absence this closes is one the front page names: `H ==> C` was matched whole, so `H` was
   * syntax on the way to `C` and never a fact. Here it becomes one. The premises are assumed, the
   * conclusion alone is put to the scan, to the decision procedures and to the chaining search with
   * those facts in hand, and `Context.discharge` puts the antecedents back so that what comes out
   * is the goal as asked, resting on nothing. The final test is the same one `Chaining` applies to
   * its own answer and for the same reason: a fold that dropped an antecedent would produce a
   * theorem that is true and is not this goal.
   *
   * **It can only add a theorem.** It is asked after everything else, its failure is not turned
   * into a refusal, and the decision procedures still see the whole implication first, which is
   * where `Linarith.split` already assumes and discharges the linear fragment. So a goal proved
   * before this existed is proved by the same route at the same price.
   *
   * `None` where there is no library, which is the configuration [[library]] describes, and where
   * the goal has no antecedent to assume, which `Context.of` answers.
   */
  def underHypotheses(goal: Term): Option[Kernel.Thm] =
    Activity.within("hypotheses")(assumingHypotheses(goal))

  /** [[underHypotheses]], under the unit it is recorded as. */
  private def assumingHypotheses(goal: Term): Option[Kernel.Thm] =
    for {
      logic <- library.map(_._2)
      context <- Context.of(logic, goal)
      leaf = (target: Term) =>
        heldUnder(target, Some(context))
          .orElse(decided(target).toOption.map(_.theorem))
          // Asked of a subgoal and not of the conclusion this route started from: rebuilding the
          // implication there produces the goal the procedures were already handed one step above,
          // so it would be the same question asked twice per goal, which on a corpus is the same
          // refusal paid for twice.
          .orElse(if (target == context.conclusion) None else decidedUnder(target, context, logic))

      proof <- leaf(context.conclusion).orElse(chainedUnder(context, leaf))
      closed <- context.discharge(logic, proof).toOption
      if closed.conclusion == goal && closed.hypotheses.isEmpty
    } yield closed

  /** The chaining search over the conclusion, with the goal's own hypotheses among the candidates. */
  private def chainedUnder(context: Context, leaf: Term => Option[Kernel.Thm]): Option[Kernel.Thm] =
    chaining.flatMap(search =>
      search.prove(context.conclusion, leaf, Some(context)) match {
        case Chaining.Outcome.Proved(theorem, _) => Some(theorem)
        case _ => None
      }
    )

  /**
   * A subgoal put to the decision procedures **with the goal's premises in front of it**.
   *
   * The procedures take a whole implication and assume its antecedents themselves, which is what
   * `Linarith.split` is; what they cannot do is take a bare subgoal and remember what a search two
   * levels up assumed. So the premises are written back on, the implication is decided, and the
   * assumptions are detached again with `mp`, leaving a theorem that rests on exactly them.
   *
   * This is the half that reaches arithmetic. A chained step whose obligation is an inequality
   * following from a premise is invisible to the scan, since no lemma states it, and invisible to
   * LINARITH, since the premise is not in the question.
   *
   * **It is the expensive half and what it buys was measured rather than assumed.** Removed, the
   * showcase settles eleven claims instead of twelve, and `NUM_FACTORISATION_UNIQUE` is the one
   * that goes; `ReachSpec`'s corpus pass falls from 4 min 47 s to 3 min 36 s against 2 min 22 s
   * with no route at all, on 2026-09-18 against `248a4c4`. So roughly seventy seconds of the most
   * expensive suite in the repository buys that one theorem. `docs/adr/0025` keeps it and says
   * why, and says that this is the first line to reconsider if the wall clock becomes what binds.
   */
  private def decidedUnder(goal: Term, context: Context, logic: Logic): Option[Kernel.Thm] =
    for {
      statement <- context.assumed
        .foldRight(Right(goal): Either[LogicError, Term]) { (antecedent, carried) =>
          carried.flatMap(inner => logic.mkImp(antecedent, inner))
        }
        .toOption
      theorem <- decided(statement).toOption.map(_.theorem)
      detached <- context.assumed.foldLeft(Option(theorem)) { (carried, antecedent) =>
        for {
          implication <- carried
          fact <- Kernel.assume(antecedent).toOption
          step <- logic.rules.mp(implication, fact).toOption
        } yield step
      }
    } yield detached

  /** Built once, because the index over the library is what makes a question milliseconds. */
  private val chaining: Option[Chaining] =
    library.map { case (lemmas, logic) => Chaining(logic, lemmas, refutation = Some(Refutation.standard)) }

  /**
   * The searches this prover reaches, which is not the same as the searches that exist.
   *
   * Only `Intuitionistic` is certain. `Propositional` needs the classical extension and `Chaining`
   * needs a library, and a prover built over somebody's own order has neither, so this answers
   * `Intuitionistic` alone there and the whole set over a chain. That is the same real
   * configuration [[library]] and [[classical]] describe rather than a degraded prover.
   *
   * **No count of them appears in this comment**, deliberately, and it is the defect this method
   * exists to remove written one floor down: a docstring that said "two of the three" would be a
   * figure beside the thing it counts, going stale on the case after next, in a file arguing
   * against exactly that. `docs/naming.md` carries the instance this repository found first.
   *
   * **It exists because the front page carried the number by hand and the number drifted.** The
   * row about proof search answered *two* from the day it was written while naming three of them,
   * and nothing went red, because a count in prose is a fact written twice and the second copy is
   * the one nobody recounts. The row no longer carries a count: it names them, and
   * `DocumentationSpec` asserts that what it names is exactly what this returns, so the guard fails
   * both on a search this reaches that the row has never heard of and on one the row still
   * describes after it went.
   *
   * **What it does not cover, and it is the direction a reader should not assume.** Adding a case
   * to [[Prove.Search]] without wiring it here is a compile error, because the match below is
   * exhaustive over a closed set under `-Xfatal-warnings`. Building a fourth search in this class
   * and declaring no case for it is not caught anywhere: nothing here knows what a search is except
   * that enumeration, and a test that tried to learn it from the source would be asking the same
   * question it is answering.
   */
  def searches: Vector[Prove.Search] =
    Prove.Search.values.toVector.filter {
      case Prove.Search.Intuitionistic => true
      case Prove.Search.Propositional => propositional.isDefined
      case Prove.Search.Chaining => chaining.isDefined
    }

  private def held(goal: Term): Option[Kernel.Thm] = Activity.within("library scan")(heldUnder(goal, None))

  /**
   * The same scan, over the goal's own hypotheses as well, where a caller assumed them.
   *
   * The facts come first because they are few and they are about this goal; the library is
   * unchanged behind them. What changes is the hypothesis test: a candidate may rest on what was
   * assumed and on nothing else, and with no context that is the emptiness test [[held]] has
   * always applied. `Context.discharge` is what pays for the relaxation.
   */
  private def heldUnder(goal: Term, under: Option[Context]): Option[Kernel.Thm] =
    library.flatMap { case (lemmas, logic) =>
      val allowed = under.map(_.allowed).getOrElse(Set.empty[Term])

      (under.toVector.flatMap(_.facts).view ++ lemmas.entries.view.map(_.theorem))
        .flatMap(theorem => Apply.to(logic, theorem, goal).toOption)
        .filter(application =>
          application.obligations.isEmpty && application.theorem.hypotheses.forall(allowed)
        )
        // The goal's own quantifiers went off before matching and go back on here, which is the one
        // step `Apply` deliberately leaves to its caller: it cannot know whether the obligations
        // are going to be discharged first.
        .flatMap(application =>
          logic.rules.genAll(application.theorem, application.generalising.toList).toOption
        )
        .find(theorem => theorem.conclusion == goal)
    }

  /**
   * The procedure the goal's shape chooses, and what its answer cost beyond the theorem.
   *
   * Only the propositional address can answer [[Prove.Outcome.CutShort]] today, because it is the
   * only one with a free route and a paid one for the same goal. **What that leaves uncovered is
   * named rather than left to be found**: a cut-short leaf inside a chained proof is not reported,
   * since `chained` takes the theorem alone through `Chaining`'s own contract, so a chain whose
   * obligation was settled after the net bit reads as settled. Repairing that is a change to what
   * `Chaining` hands back and is not this one.
   */
  private def decided(goal: Term): Either[TacticError, Prove.Outcome] =
    Prove.addressOf(reals, goal) match {
      case Prove.Address.Order =>
        TacticError.lift(Activity.within("LINARITH")(linarith.prove(goal))).map(Prove.Outcome.Settled.apply)

      case Prove.Address.Equation =>
        // Both are the right address for an equation between reals: RING decides it by
        // normalising, LINARITH by bounding it on both sides. RING is asked first because it is
        // the one that decides the shape outright, and its refusal is the one kept when both fail.
        Activity.within("RING")(ring.prove(goal)) match {
          case Right(theorem) => Right(Prove.Outcome.Settled(theorem))
          case Left(fromRing) =>
            Activity.within("LINARITH")(linarith.prove(goal)) match {
              case Right(theorem) => Right(Prove.Outcome.Settled(theorem))

              // Neither reads the hypotheses as anything but linear facts, and a conclusion that is a
              // member of the ideal their equations generate is out of reach of both: `aime_1990_p15`
              // is the witness. IDEAL is asked third, and asked for a theorem only: its refusal is
              // never the one reported, because "not in the ideal" is unread rather than decided and
              // the refusals kept below say more about a goal that fails here.
              case Left(_) =>
                Activity.within("IDEAL")(ideal.prove(goal)) match {
                  case Right(theorem) => Right(Prove.Outcome.Settled(theorem))

                  // All three refused, and there are three things the refusal can be, in
                  // decreasing order of what it tells a caller. `Field` proves it at a price, and
                  // the price is named. Or a side carries something neither procedure reads, and
                  // that is named. Or RING's "the two normal forms differ" is the whole of what is
                  // known, which is the honest answer when the identity is simply false. The
                  // example this comment used to carry, `2 * ((3 * n + 1) / 2) = 3 * n + 1`, is
                  // proved since 2026-09-09; the witness for the first case is `(2 * y) / y = 2`,
                  // which holds wherever `y` is not zero.
                  case Left(_) =>
                    Left(priceOf(goal).getOrElse(FromLogic(named(goal).getOrElse(fromRing))))
                }
            }
        }

      case Prove.Address.Propositional => propositionally(goal)

      case Prove.Address.Evaluation =>
        Activity.within("evaluation")(evaluated(goal)).map(Prove.Outcome.Settled.apply)

      case Prove.Address.Series =>
        convergence match {
          case None =>
            Left(FromLogic(NotOfForm("a prover built over a chain; this one has no series in it", goal)))
          case Some(procedure) =>
            TacticError.lift(Activity.within("series")(procedure.prove(goal))).map(Prove.Outcome.Settled.apply)
        }

      case Prove.Address.Naturals =>
        // Before this address existed these goals reached the propositional procedures, and one
        // whose skeleton is valid, `n < m ==> n < m` or `n < m \/ ~(n < m)`, was settled there,
        // the first at no axiom. They are asked first and on the same terms as before, so that every
        // goal proved then is proved by the same route at the same price; the arithmetic is asked
        // after, and its refusal is the one kept, because a goal about the order of naturals is
        // better told what the arithmetic could not do than that its skeleton fails.
        val fragment = Minimal(reals.logic)
        val skeleton =
          if (fragment.reads(goal) || fragment.declines(goal).isDefined) propositionally(goal).toOption
          else None
        skeleton match {
          case Some(outcome) => Right(outcome)
          case None =>
            naturals match {
              case None =>
                Left(FromLogic(NotOfForm("a prover built over a chain; this one has no naturals in it", goal)))
              case Some(procedure) =>
                TacticError.lift(Activity.within("naturals")(procedure.withoutCases(goal))).map(Prove.Outcome.Settled.apply)
            }
        }

      case Prove.Address.Nobody(why) =>
        Left(FromLogic(NotOfForm(why, goal)))
    }

  /** The propositional address: the free calculus first, then the classical procedure where there is one. */
  private def propositionally(goal: Term): Either[TacticError, Prove.Outcome] =
    Activity.within("intuitionistic")(intuitionistic.prove(goal)) match {
      case Right(theorem) => Right(Prove.Outcome.Settled(theorem))
      // The refusal that survives is the second one where there is a second procedure, which is
      // the opposite of this class's usual rule and is right here for the reason that rule is:
      // the first procedure's refusal is about a fragment, and once a wider procedure has run
      // that message is about the wrong one. `Propositional` refuses by exhibiting an
      // assignment, which is what a caller can act on.
      case Left(fromIntuitionistic) =>
        propositional match {
          // No classical extension to ask, so the intuitionistic answer is the whole of what is
          // known, and what a caller has to be told is which of two things stopped it. The
          // calculus says "not a goal this calculus reaches", which names a fragment; what it
          // does not say is that the goal may be classically valid and that this prover was
          // built without the axioms for that, which is the configuration and not the
          // mathematics. A refusal that stopped short is kept verbatim: `Standing.Exhausted`
          // and `Standing.Unread` are the distinction `LogicError` exists to keep, and
          // rewriting a bound that was reached into a statement about the goal would collapse
          // them.
          case None =>
            Left(FromLogic(
              if (fromIntuitionistic.standing.stoppedShort) fromIntuitionistic
              else withoutTheClassicalAxioms(goal)
            ))
          // The case this whole type exists for. The classical procedure settles it and charges
          // the choice axiom; whether the free route below had DECIDED against the goal or had
          // simply stopped is the difference between a price the claim asks for and a price an
          // arbitrary constant chose, and the two were the same answer until 2026-09-18.
          //
          // The depth is read off the refusal rather than written here as `Intuitionistic.Fuel`:
          // `Intuitionistic.atDepth` rewrites the bound with the depth the run was actually
          // given, so the refusal is the only thing that knows it, and a figure copied from the
          // constant would be a second way of saying it and the one that goes stale.
          case Some(classicalFragment) =>
            TacticError.lift(Activity.within("classical")(classicalFragment.prove(goal))).map { theorem =>
              fromIntuitionistic match {
                case BoundReached(limit, _, allowed, _) if limit == Intuitionistic.SearchName =>
                  Prove.Outcome.CutShort(theorem, limit, allowed)
                case _ => Prove.Outcome.Settled(theorem)
              }
            }
        }
    }

  /**
   * What is left to try on a goal every route above refused: its propositional skeleton, and then the
   * equations among its premises used everywhere, by `Congruence`.
   *
   * The address a goal's shape chooses is narrow on purpose (`Prove.addressOf` says why), so a
   * tautology whose atoms are applications, `~d t ==> ~e t ==> ~d t /\ ~e t`, or that holds an
   * equation of numbers, `(u = x \/ m) ==> ~(u = x) ==> m`, went to `LINARITH` or to nobody and was
   * refused, although the propositional procedures read any proposition as an atom. Asked here,
   * after the chaining search and the hypotheses, on the terms [[apply]] gives those two: it can
   * only add a theorem, the refusal reported is still the one the shape chose, and no goal proved
   * before this existed changes route or price. `docs/adr/0084` is the decision; `docs/adr/0083`
   * kept `lra` out of `auto` for the reason this is asked last.
   */
  private def lastResort(goal: Term): Option[Prove.Outcome] =
    propositionally(goal).toOption
      .orElse(Activity.within("congruence")(congruence.prove(goal)).toOption.map(Prove.Outcome.Settled.apply))

  /**
   * A goal of the naturals' address by cases on its denied equations, `~(a = b)` read as `a < b` and
   * as `b < a`, after every route above has refused.
   *
   * Asked where the address is chosen, it answered before the routes that spend a premise without
   * reading it: `~(x = y) ==> ~(x = y)` went from no axiom to three. Last, it can only add a theorem,
   * on the terms [[lastResort]] has, and `ProveSpec` compares the prices. Its refusal is the one
   * reported, and it has **not** read the denied equations: when a case does not close, what comes
   * back is the refusal of the attempt the procedure made without them, a `LeftOut` naming them. It is
   * still the better of the two, since the one the shape chose stopped at the premise it could not
   * read and says nothing of the rest of the goal. `None` where the goal has no denied equation to spend.
   *
   * **Not asked of a subgoal**: a chain or a premise route whose leaf needs the split is refused.
   */
  private def byCases(goal: Term): Option[Either[TacticError, Prove.Outcome]] =
    naturals
      .filter(_ => addressOf(goal) == Prove.Address.Naturals)
      .flatMap(procedure => Activity.within("naturals")(procedure.byCases(goal)))
      .map(answer => TacticError.lift(answer).map(Prove.Outcome.Settled.apply))

  /**
   * Ground equational reasoning over the premises of a goal, with the propositional address on what
   * the rewriting leaves. Lazy because most provers are never asked a goal that reaches it.
   */
  private lazy val congruence: Congruence =
    Congruence(reals.logic, goal =>
      propositionally(goal).map(_.theorem).left.map {
        case FromLogic(error) => error
        case _ => NotOfForm("a tautology once the equations among its premises are used", goal)
      })

  /**
   * An equation between a defined constant at numerals and a numeral, settled by computing it.
   *
   * The theorem `Value` hands back is `f a b = v` for whatever `v` the constant denotes there, and
   * the goal is `f a b = c` for whatever the caller wrote. Those are the same theorem exactly when
   * the caller was right, so the comparison is the answer and the mismatch is worth more than a
   * refusal usually is: it carries the value. An author who wrote `NUM_DIV 17 5 = 4` is told the
   * quotient is 3, which is a fact about their claim rather than about this procedure's fragment.
   *
   * `None` where there is no table to ask, which is a prover built over somebody's own order rather
   * than over a chain, and is the same real configuration [[classical]] and [[library]] describe.
   * It cannot arise on a goal of this shape in practice: a term naming `NUM_DIV` cannot be stated
   * against a signature that has never heard of `num`, so a prover with no table is a prover no
   * such goal reaches. It is written rather than assumed because the type does not say so.
   */
  private def evaluated(goal: Term): Either[TacticError, Kernel.Thm] =
    value match {
      case None =>
        Left(
          FromLogic(
            NotOfForm("a goal this prover has a table for; it was built over an order alone", goal)
          )
        )

      case Some(table) =>
        Term.destEq(goal).map(_._1) match {
          case None => Left(FromLogic(NotOfForm("an equation", goal)))
          case Some(left) =>
            TacticError.lift(table.at(left)).flatMap { computed =>
              if (computed.conclusion == goal) Right(computed)
              else
                Left(EvaluatesOtherwise(goal, computed))
            }
        }
    }

  /**
   * The table of defined constants this can evaluate at concrete arguments, where there is one.
   *
   * Built from the chain for the same reason [[classical]] is passed in rather than constructed:
   * what it stands on — `Digits`, `Modular` and `Linarith` — are pieces a chain has assembled and
   * an `Order` has not.
   */

  /**
   * A propositional goal the free calculus refused, where there is no classical procedure to ask.
   *
   * The message names the caller's configuration rather than the goal's shape, and that is the
   * whole of why it exists. The calculus refuses with "a goal this calculus reaches", which names a
   * fragment and reads as a fact about the statement; what it does not say is that the statement
   * may be perfectly valid and that this prover holds none of the axioms that would settle it. An
   * author told the first rewrites the statement for ever, and an author told the second builds the
   * prover over a chain and asks again.
   *
   * **One literal and not a concatenation**, which is not a style preference:
   * `NotationBoundarySpec` classifies every expression a refusal writes into its own prose, and a
   * description that is neither a literal nor an interpolation is one the scan cannot decide about
   * and has to be listed by hand. A sentence with nothing in it from a term has no business being
   * on that list.
   */
  private def withoutTheClassicalAxioms(goal: Term): LogicError =
    NotOfForm("a goal intuitionistic logic decides; this one may be classically valid, and this prover has no classical axioms", goal)

  /**
   * The whole intuitionistic propositional fragment, negation included, over whatever theory this
   * reads in.
   *
   * Built here rather than passed in because it needs nothing a caller could choose: the
   * connectives are the signature's and the rules come with them.
   *
   * **It is asked here and `Minimal` is not, and until 2026-09-18 it was the other way round.**
   * `docs/adr/0022` made `Minimal` a fragment gate whose search *is* this calculus: `Minimal.prove`
   * is this method behind a test for a negation. So asking `Minimal` here decided nothing extra and
   * turned away the goals with a negation in them, which went on to the classical procedure and
   * came back at the choice axiom where this reaches them at none. The front page had already been
   * rewritten to call `Minimal` "a fragment gate rather than a search of its own" while this class
   * still asked it as a search, which is a fact written twice and disagreeing.
   *
   * `Minimal` did not go anywhere: [[Prove.addressOf]] is where it is spent now, and its `reads`
   * and `declines` are what put a goal at this address in the first place. What it stopped being is
   * the thing that answers once the goal is here. `docs/adr/0023` is the decision, and what it
   * rejects is the three-step insertion this came from: gate, then calculus, then classical, which
   * runs one search twice.
   *
   * **What it buys, measured on two populations that answer different questions**, on 2026-09-18
   * when the routing moved. Over the library of `Chain.standard`, then 505 statements, 184 took
   * this address and **two** carried a negation, both of them `Classical`'s own, the excluded
   * middle and double negation, which are classical by construction and refused here. Over the
   * Mathlib ring corpus and the statable slice of miniF2F, **none** takes this address at all. So
   * nothing this repository already proves or measures changes price, and that is a fact about
   * those populations rather than about the change: they are arithmetic, and a goal reaches this
   * address with a negation in it only where every atom is a bare proposition.
   *
   * The population the change is actually about is the propositional formulas themselves, and over
   * every one of at most six nodes on two atoms — 1116 of them, 1114 at this address — 152 carry a
   * negation and are classically provable, and **58 of those are provable here**, at no axiom where
   * the classical procedure charges one. The other 98 stay classical-only, `p \/ ~p` among them, so
   * the procedure below keeps a real job. And the cell that decides the order: of the 32 goals
   * `Minimal` proves, this calculus proves **all 32**, because `Minimal.prove` *is* this method
   * behind a test for a negation — which is why asking `Minimal` first added nothing and cost the
   * 58.
   */
  private val intuitionistic: Intuitionistic = Intuitionistic(reals.logic)

  /**
   * The equations among a goal's hypotheses, with the conclusion as a member of their ideal or of
   * its radical, the denominators the hypotheses say are not zero cleared, and a root the ideal
   * leaves open picked by a sign `Linarith` proves.
   *
   * Built from [[order]] and not passed in, because it holds nothing of its own: a certificate is
   * searched for and `Ring` checks it, with `NON_ZERO` and `SQUARE_ZERO` from the order and a
   * `Linarith` it builds over that same order, so the procedure is the order plus a search, and a
   * second parameter would be a second place for the two to disagree about which order that is.
   */
  private val ideal: Ideal = Ideal.construct(order)

  /**
   * The whole classical propositional fragment, decided by a solver and certified, where there is
   * one to build.
   *
   * Asked **after** [[intuitionistic]] and never instead of it, and the order is a measurement
   * rather than a preference: on the goal both take, `(p /\ q) ==> (q /\ p)`, the free calculus
   * costs 182 primitive inferences and **no axiom** while this costs 1236 and the choice axiom,
   * re-measured on 2026-09-18 when the routing moved. The pair read 216 and 1242 here until then,
   * which was `Minimal`'s own search against this one before `docs/adr/0022` replaced it; both
   * halves of a pair go stale together when what produced them is replaced. A theorem resting on
   * nothing is worth more than the same theorem resting on something, so the cheaper address keeps
   * the goals it can reach.
   *
   * **That is the whole answer to "what does a caller get when two procedures reach one theorem at
   * two prices", and it is written here rather than left implicit in the order.** The theorem is
   * the same term either way; what differs is `Derivation.axiomsOf`, and the rule is that the
   * cheapest procedure that settles the goal is the one whose theorem is returned. `Cost` reports
   * the price of what it was given and names no procedure, which stays true because the order here
   * is by price: naming the procedure would be a second way of saying the same thing and the one
   * that goes stale.
   *
   * What it adds is the rest of the fragment, which is the classical part and no more. Peirce's law
   * and the excluded middle are the witnesses: neither is intuitionistically provable, both are
   * proved here, and `IntuitionisticSpec` holds that boundary from the other side.
   */
  private val propositional: Option[Propositional] = classical.map(Propositional(_))

  /**
   * What `Field` would charge for this goal, as a refusal, when it can settle it at all.
   *
   * The theorem is dropped on purpose and the class comment argues why. What is kept is its
   * hypothesis list, which is the whole of what a caller has to decide about.
   *
   * **An empty list is not this case and falls through.** A cancellation rule that never fires
   * contributes no hypothesis, so `Field` proving something with nothing assumed means it did no
   * more than the ring normalisation did, and RING has already refused this goal. Reporting a price
   * of zero would announce a charge where there was none and would bury the refusal that says what
   * the obstacle actually is.
   */
  private def priceOf(goal: Term): Option[TacticError] =
    field
      .prove(goal)
      .toOption
      .map(theorem => field.conditions(theorem).toVector)
      .filter(_.nonEmpty)
      .map(ProvableOnlyUnder(goal, _))

  /**
   * The obstacle a procedure can name in this goal, as a refusal, when there is one.
   *
   * Shared between the two addresses because the constructions neither procedure reads are the
   * same constructions: a quotient, an inverse, a product of two unknowns.
   */
  private def named(goal: Term): Option[LogicError] = {
    val body = Logic.stripForall(goal).map(_._2).getOrElse(goal)
    val conclusion = reals.logic.destImp(body).map(_._2).getOrElse(body)

    LinearForm.obstacleIn(reals, conclusion)
      .map(obstacle => NotOfForm(s"a goal these procedures can read: $obstacle", conclusion))
  }

  /**
   * Which procedure the goal belongs to, without attempting it.
   *
   * Public because a caller deciding whether to spend anything at all wants the answer before the
   * cost, and because a session shown a refusal wants to know whether rephrasing could ever reach
   * a procedure or whether nothing here is the right address.
   */
  def addressOf(goal: Term): Prove.Address = Prove.addressOf(reals, goal)

  /** The same prover, with the series procedure a chain supplies. */
  private[tactics] def withConvergence(procedure: Option[Convergence]): Prove =
    new Prove(order, ring, linarith, field, reals, library, classical, value, procedure, naturals)

  private[tactics] def withNaturals(procedure: Option[NaturalLinear]): Prove =
    new Prove(order, ring, linarith, field, reals, library, classical, value, convergence, procedure)
}

object Prove {

  /** Which procedure a goal's shape belongs to. */
  /**
   * What came back, and what it cost beyond the theorem.
   *
   * **Two cases and not a theorem with a flag**, which is the shape `docs/adr/0026` chose at the
   * twin site in `Domain.close` and the reason is the same: a caller that matches only on
   * [[Outcome.Settled]] stops compiling rather than reading a price that is not the one the claim
   * asked for. A field with a default would have let every existing caller keep believing the old
   * answer, which is the defect this type exists to end.
   *
   * The theorem is the same object in both cases. What differs is `Derivation.axiomsOf` of it, and
   * **why**: under [[Outcome.CutShort]] the choice axiom is there because a net stopped the free
   * route, not because the claim needs it.
   *
   * `theorem` is a parameter of the enum rather than a method over the cases, so a caller that has
   * already read the case can reach the theorem without matching twice, and a case added later
   * cannot forget to carry one.
   */
  enum Outcome(val theorem: Kernel.Thm):

    /** The goal, at the price its own logic asks. */
    case Settled(proved: Kernel.Thm) extends Outcome(proved)

    /**
     * The goal, at a price a bound chose: the free route was cut short and the paid one answered.
     *
     * `search` and `depth` name **which** bound and **at what**, because the thing a reader has to
     * know is that an arbitrary constant and not the mathematics decided this price. Measured on
     * 2026-09-18: a chain of implications of 127 links comes out of here at no axiom and one of
     * 128 links at one, and the two are the same theorem written one link apart.
     */
    case CutShort(proved: Kernel.Thm, search: String, depth: Int) extends Outcome(proved)

  enum Address:

    /** An inequality, or a conjunction of goals that are themselves LINARITH's. */
    case Order

    /** An equation between reals: RING normalises it, LINARITH bounds it. */
    case Equation

    /**
     * A statement built from propositions with `/\`, `\/`, `==>` and `~`.
     *
     * Reached only where the arithmetic addresses are not, which is deliberate and is what keeps
     * this from changing any answer that already existed: a goal about the order is the order's
     * whatever else it also is. What arrives here is what used to arrive at [[Nobody]].
     *
     * **The negation is in the shape and was never out of the address**: `Minimal.declines` is half
     * of what puts a goal here, and it fires precisely on a statement of bare propositions that has
     * a negation in it. What was out of the address was nothing; what was out of the free procedure
     * serving it was the negation, and since 2026-09-18 the procedure serving it is the one that
     * takes them.
     */
    case Propositional

    /**
     * An equation whose left side is a defined constant applied to numerals.
     *
     * `NUM_DIV 17 5 = 3` is the shape, and until 2026-09-18 it was [[Nobody]]'s with the message
     * "an equation between reals; this one is between something else" — a true sentence that told
     * the author to restate a claim with nothing wrong with it. The theorem existed the whole time:
     * `Value` proves it at two axioms and nothing routed a goal there.
     *
     * The address is the **left** side's: what decides it is that the side is an application this
     * table reads, which `Value.reads` answers. A general claim like `!m n. NUM_DIV (m * n) n = m`
     * is not this address, because its arguments are variables and there is nothing to evaluate.
     */
    case Evaluation

    /**
     * A question about a series: `?l. converges (Sum f) l`, `converges (Sum f) v`, or
     * `diverges (Sum f)`.
     *
     * `Convergence` is what it is sent to, and until 2026-09-25 such a goal was [[Nobody]]'s with a
     * message listing four shapes it could be restated as, none of which a convergence is. The
     * library scan still runs first, so a series some lemma states outright is still settled there;
     * what arrives here is the question the scan cannot answer, which for this predicate is nearly
     * all of them, because a lemma that would settle one takes its dominating series or its ratio
     * as a hypothesis and matching the goal determines neither. `docs/adr/0041` is the decision.
     */
    case Series

    /**
     * A comparison of naturals, an equation between them, the denial of one, or a conjunction or a
     * disjunction of such: `NaturalLinear`'s, which carries the goal to the reals through
     * `real_of_num` and hands it to LINARITH.
     *
     * Until 2026-12-11 every such goal was [[Nobody]]'s, and from there the propositional
     * address took it and refused it by its skeleton: `!n:num. !m:num. 0 < n ==> 0 < m ==> 0 < n + m`
     * was told to restate itself as a goal that holds, while the same claim over the reals was
     * proved. The procedure had existed since the derivations beside `Complex` were written and the
     * proof language had reached it as `arith`; nothing routed a goal of the tactic surface there.
     * `docs/adr/0089` is the decision.
     *
     * **Only what would otherwise have been [[Nobody]]'s arrives here**, so no goal changes address:
     * `NUM_DIV 17 5 = 3` is an equation between naturals and stays [[Evaluation]]'s, and a goal
     * over the reals never reads as this shape.
     */
    case Naturals

    /** Neither shape, and `why` names what a goal would have to be. */
    case Nobody(why: String)

  /**
   * A search this prover reaches, named as the front page names it.
   *
   * The closed set behind [[Prove.searches]], and it is a type rather than a set of strings because
   * a spelling that resolves to nothing is exactly what this is here to stop: the count it replaces
   * on the front page went stale in prose, where nothing resolves.
   *
   * **A search is not a decision procedure, and the distinction is the row's subject rather than
   * this file's taxonomy.** RING, LINARITH and `Field` decide a fragment: handed a goal of their
   * shape they answer, and handed anything else they refuse by name, with no alternative explored
   * on the way. Each case below explores alternatives it may abandon, which is what makes "no
   * given-clause loop, no saturation" a sentence worth writing about these and not about those.
   * [[Prove.held]] is not one either: it is a scan of the library that takes a lemma owing nothing,
   * and a scan that never backtracks is a lookup.
   *
   * **[[Search.Propositional]] and [[Address.Propositional]] are different things with one name.**
   * The address is a property of the goal, which shape decides where it is sent; this is the
   * procedure that is sent it. They are separate enumerations because a goal can have the address
   * and reach no procedure, which is what happens over an order carrying no classical extension.
   */
  enum Search(val spelling: String):

    /**
     * The intuitionistic propositional fragment, negation included, asked first because it costs
     * no axiom.
     *
     * Always reached: it is built from the signature's own connectives, so there is no
     * configuration in which a prover has no copy of it.
     *
     * **This case was `Minimal` until 2026-09-18**, and the rename is the enumeration catching up
     * with `docs/adr/0022`: `Minimal` became a gate over this calculus, so a list of the searches a
     * prover reaches that named `Minimal` was naming the gate and not the search. `Minimal` is
     * still reached, by [[Prove.addressOf]], and what it decides there is the **address** rather
     * than the goal.
     */
    case Intuitionistic extends Search("Intuitionistic")

    /** The whole classical propositional fragment, where the caller supplied a `Classical`. */
    case Propositional extends Search("Propositional")

    /** Backward chaining over the library, where there is a library to chain over. */
    case Chaining extends Search("Chaining")

  /** Over the standard theory. */
  lazy val standard: Prove =
    new Prove(
      Order.standard,
      Ring.standard,
      Linarith.standard,
      Field.standard,
      Order.standard.reals,
      libraryOf(Order.standard),
      None,
      None,
      None,
      None
    )

  /**
   * The facts of the developments a prover was built over, as something it can look in.
   *
   * The connectives have to be widened first, and that is not a detail: `Rules.spec` asks the
   * theory for the quantifier constant **at the type the universal ranges over**, and
   * `Real.standard` deliberately stays over a logic that has never heard of `real`. Without the
   * widening every application of every lemma would refuse with "no type operator named real", and
   * the library would look empty rather than unreachable. `Divisibility` documents the same
   * widening for the same reason.
   *
   * A failure to widen gives `None`, which is a prover with no library rather than a prover that
   * does not build: a lookup that cannot be performed is a capability that is absent, and absent is
   * something this system says rather than something it crashes over.
   */
  private def libraryOf(order: Order): Option[(Library, Logic)] =
    order.reals.logic
      .over(order.reals.theory)
      .toOption
      .map(logic =>
        (
          Library.of(
            Vector(
              Library.RealsDerived -> order.reals.laws,
              "Real, defined" -> order.reals.definitions,
              Library.RealsConstructed -> order.reals.facts,
              "Positivity" -> order.ring.positivity.facts,
              "Order" -> order.facts
            )
          ),
          logic
        )
      )

  /**
   * Over a theory of one's own, which is what `RealTheory.extended` produces.
   *
   * A failure here is a failure to build LINARITH or `Field` over that order, which is a defect in
   * the theories rather than something a caller chose, so it is returned rather than raised.
   */
  def construct(order: Order): Either[LogicError, Prove] = construct(order, order.reals)

  /**
   * The same, reading in a signature wider than the one it decides over.
   *
   * `Prove.construct(chain.order, chain.series)` is the call that lets a goal mentioning `num` be
   * stated. What comes back still decides only the fragments of the reals its procedures decide,
   * and says so by name on everything else.
   */
  def construct(order: Order, reals: Signature): Either[LogicError, Prove] =
    for {
      linarith <- Linarith.construct(order)
      field <- Field.construct(order.ring.arithmetic)
    } yield new Prove(order, order.ring, linarith, field, reals, libraryOf(order), None, None, None, None)

  /**
   * The prover a chain deserves: its widest signature, and everything it holds.
   *
   * [[standard]] is over `Order.standard`, which is the reals and nothing else, and that is right
   * for a caller who has only those. A chain has more — `num` with its arithmetic, finite sums and
   * products, the embedding — and until this existed a caller holding one had to assemble the
   * three pieces themselves and would get the library wrong, because the obvious call takes the
   * library an `Order` can reach and an `Order` has never heard of `num`.
   *
   * What comes back reads in `Chain.widest`, decides the same fragments of the reals it always did,
   * looks in the whole chain's library before any of them, and reaches the propositional fragment
   * for a goal none of them address.
   */
  def construct(chain: Chain): Either[LogicError, Prove] =
    for {
      linarith <- Linarith.construct(chain.order)
      // A table that will not build is a capability absent rather than a prover that does not
      // build, which is the same shape `libraryOf` uses for a library that will not widen.
      table = Value.construct(chain).toOption
      prover <- construct(chain.order, chain.widest, Library.of(chain), linarith, Some(chain.classical), table)
      // A procedure that will not build is a capability absent, as the table's is.
    } yield prover
      .withConvergence(Convergence.construct(chain).toOption)
      .withNaturals(NaturalLinear.of(chain).toOption)

  /**
   * The same, with a library the caller assembled rather than the one the order can reach.
   *
   * [[libraryOf]] collects the facts of the developments an `Order` is built over, which is the
   * reals and nothing else, because that is all an `Order` knows about. A chain that has the
   * naturals and finite sums on top holds a great deal more, and until this existed the prover
   * could not use any of it: `!n:num. ZERO <= n` is `NUM_ZERO_LE`, a lemma standing in the same
   * development, and asking for it got a refusal. Found by the trap corpus for the naturals, which
   * reported the pair as separated by nothing but the way the two print.
   *
   * The connectives are widened against the signature the caller is reading in rather than against
   * the reals, because a lemma about `num` is specialised at `num`.
   */
  def construct(order: Order, reals: Signature, held: Library): Either[LogicError, Prove] =
    Linarith.construct(order).flatMap(construct(order, reals, held, _, None, None))

  /**
   * The same, with the linear procedure supplied rather than built from the order.
   *
   * The one thing a caller can choose about it is where its two bounds sit, and those became
   * parameters on 2026-09-11 so that what they cut could be measured. A measurement that cannot
   * reach through this entry point measures half the surface: `Cost` asks `Prove`, `Prove` builds
   * its own, and the bound a caller moved would have been ignored.
   */
  def construct(
    order: Order,
    reals: Signature,
    held: Library,
    linarith: Linarith,
    classical: Option[Classical],
    value: Option[Value]
  ): Either[LogicError, Prove] =
    for {
      field <- Field.construct(order.ring.arithmetic)
      logic <- reals.logic.over(reals.theory)
    } yield new Prove(
      order, order.ring, linarith, field, reals, Some((held, logic)), classical, value, None, None)

  /**
   * The shape test, applied under any leading quantifiers and through any antecedent.
   *
   * A goal is addressed by its conclusion, because that is what a procedure has to produce; the
   * hypotheses only ever help. Quantifiers come off first for the same reason they come off inside
   * the procedures.
   */
  def addressOf(reals: Signature, goal: Term): Address = {
    val body = Logic.stripForall(goal).map(_._2).getOrElse(goal)

    // Every antecedent, not one. `!x y. 0 < x ==> 0 < y ==> 0 < x + y` is the shape this repository
    // writes its own lemmas in, and until 2026-09-10 it was addressed by its second antecedent
    // rather than by its conclusion, so it went to `Nobody` while the same claim written with `/\`
    // was decided at once.
    def conclusionOf(current: Term): Term =
      reals.logic.destImp(current).map(pair => conclusionOf(pair._2)).getOrElse(current)

    conclusionAddress(reals, conclusionOf(body)) match {
      // Asked last and only where nothing else answered. A propositional reading of an arithmetic
      // goal is a real reading and would sometimes even succeed, and taking it would move goals
      // away from the procedures written for them for no gain. What this picks up is the set that
      // was refused before it existed.
      case Address.Nobody(_) if NaturalLinear.reads(reals.logic, conclusionOf(body)) => Address.Naturals

      case Address.Nobody(why) =>
        val fragment = Minimal(reals.logic)

        // Either half of the propositional address: what the free fragment reads, and what it
        // recognises and turns away. The second used to be a refusal naming the negation, and it was
        // the right answer while the free fragment was the only propositional procedure there was.
        // It is not any more, and a goal like `p \/ ~p` was being told to remove a negation by a
        // system that can now settle it.
        //
        // **Narrow on purpose, and the narrowness is `Minimal.declines`'s.** It fires only where
        // every atom is a bare proposition, so nothing arithmetic is taken away from the procedure
        // whose message is worth more: `~(x = 0)` has an arithmetic atom, is not this address, and
        // keeps the refusal LINARITH would give it.
        if (fragment.reads(goal) || fragment.declines(goal).isDefined) Address.Propositional
        else Address.Nobody(why)
      case other => other
    }
  }

  private def conclusionAddress(reals: Signature, conclusion: Term): Address =
    // Asked first because none of the arithmetic addresses reads it: a convergence is an application
    // of a predicate, an existential over one or a divergence, and each would fall through to
    // [[Address.Nobody]] with a list of shapes it is not.
    if (Convergence.goalOf(reals.logic, conclusion).isDefined) Address.Series
    else reals.logic.destConj(conclusion) match {
      // A conjunction is LINARITH's exactly when both sides are, which is what its own route does:
      // it proves each conjunct and introduces. A conjunction with one side outside the fragment
      // is outside it, and saying so names the side that is.
      case Some((left, right)) =>
        (conclusionAddress(reals, left), conclusionAddress(reals, right)) match {
          case (Address.Nobody(why), _) => Address.Nobody(why)
          case (_, Address.Nobody(why)) => Address.Nobody(why)
          case _ => Address.Order
        }

      case None =>
        if (Order.destOrder(reals, conclusion).isDefined) Address.Order
        else
          Term.destEq(conclusion) match {
            case Some((left, _)) if Term.typeOf(left) == Real.realType => Address.Equation

            // Asked before the refusal below and not instead of the reals' address above: an
            // equation between reals is RING's and LINARITH's whatever else it also is, and what
            // arrives here is what those two have no reading of. `Value.reads` is the table's own
            // question rather than a shape test written here, so a row added to it reaches this
            // address without this file changing.
            case Some((left, _)) if Value.reads(reals.notation, left) => Address.Evaluation

            case Some(_) =>
              Address.Nobody("an equation between reals; this one is between something else")

            // A denial is LINARITH's exactly when what it denies is, which is what its own route
            // does: assume the denied thing, find the facts impossible with it, discharge. Without
            // this line `!x. 0 < x ==> ~(x = 0)` was refused here before the procedure that decides
            // it was ever asked.
            case None =>
              reals.logic.destNot(conclusion) match {
                // Always LINARITH's, whatever is denied, because LINARITH is the only one of the
                // two with the route: it assumes the denied thing and finds the facts impossible
                // with it. Sending a denied equation to RING would spend a normalisation on a goal
                // RING has no reading of.
                case Some(denied) =>
                  conclusionAddress(reals, denied) match {
                    case Address.Nobody(why) => Address.Nobody(why)
                    case _ => Address.Order
                  }
                case None =>
                  Address.Nobody(
                    "an inequality, an equation between reals, a denial of one, or a conjunction"
                  )
              }
          }
    }
}
