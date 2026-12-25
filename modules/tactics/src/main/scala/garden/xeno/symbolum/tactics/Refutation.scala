package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.{Conv, Logic, Rewrite}
import garden.xeno.symbolum.theories.{Chain, Complex, Integer, Linarith, LinearFact, LinearForm, Natural, Order, Peano, Product, Rational, Real, Region}

/**
 * Searching a model for the assignment that shows an entailment false, or a hypothesis set
 * satisfiable.
 *
 * One search, two questions, and the second is the one nothing in this repository could ask before.
 * A sequent `h1..hn |- c` carries its undischarged premises, which is what makes it an audit of what
 * a claim rests on, and it is **vacuously true when those premises contradict each other**. The
 * kernel will print `H |- c` and `H |- ~c` with equal cheer, because both are correct. Over a domain
 * of uninterpreted constants an inconsistent premise set is easy to write and invisible to read, so
 * a premise set with no satisfying assignment is worth more attention than most proofs.
 *
 * Nothing here produces a theorem: this is the untrusted side, where `docs/adr/0003` puts everything
 * that guesses. What it produces is of two kinds, and keeping them apart is what the file is for. A
 * **decision** is about every assignment there is: [[Refutation.Solved]] carries a point that
 * satisfies the premises exactly, and [[Refutation.Contradictory]] and
 * [[Refutation.NoCounterexample]] say that no point does. A **sample** is about the points that were
 * tried: [[Refutation.Found]] is a fact about one of them, [[Refutation.Survived]] is a count of the
 * ones that answered and is not a proof of anything, [[Refutation.NeverAsked]] says that none of
 * them answered at all, and [[Refutation.PremisesNeverHeld]] that the ones that answered all had a
 * premise false, so the claim was put to none of them.
 *
 * == What is solved, what is sampled, and what is still refused ==
 *
 * A premise set that reads as a linear system over the reals is decided rather than sampled, since
 * 2026-09-05. `{x = 1}`, which a sampler lands on with probability zero, comes back with the point;
 * `{x < y, y < z, z < x}` comes back as a decision rather than as a hundred failures to find
 * anything. `Linarith` holds the machine, since the simplex that weighs hypotheses for a proof also
 * finds a point satisfying them. Refuting an entailment is the same question with one more premise,
 * the conclusion denied, so that search is solved too wherever the denial is one relation.
 *
 * **The decision was all-or-nothing until 2026-09-11, and a premise set about entities is made the
 * other way.** One premise the linear reader could not take sent every other premise to the grid,
 * so `{0 < cost, threatens a b}` was sampled entire while half of it is a system and the other half
 * is three agents. It is partitioned now: the premises whose every atom is a free variable of type
 * `real` are one system, the rest are evaluated at each assignment of their own variables over the
 * carriers the model sized, and the two halves share no variable, because an atom admitted to the
 * system is of type `real` and `real` has no carrier. `solved` is the partition and says why each
 * half is what it is.
 *
 * **A linear comparison between naturals joined the system on 2026-12-11**, read over the
 * non-negative reals with a strict comparison as a gap of one: that decides `n < m /\ m < n` where
 * the sampler could only report that the premises held at none of its points. It decides the
 * contradiction and not the point, since a relaxation's point may be a fraction, and a point
 * giving a natural a fraction is handed back to the sampler. A truncated difference `n - k` is
 * read as its two cases, each linear, so a premise carrying one is two systems rather than a
 * sampled question.
 *
 * **A claim about functions of the naturals is solved at fixed indices since 2026-12-12**, after the
 * sampler and only where it found nothing. A sampled function draws each value on its own, so a
 * claim false at the zero function, or where two values of a function tie, survives every point;
 * `Tabulation` fixes the naturals at their ties, unfolds the chain's recurrences for the sum and
 * the product, reads each `f k` as a real unknown, fixes one factor of each product, and hands the
 * rest to the system below. A point found that way is reported as [[Refutation.Found]] and only
 * once the claim as written holds against it, `docs/adr/0091`.
 *
 * What is still sampled is the half that cannot be either: a product of two unknowns, a premise at a
 * type the model has not sized, an operation on the naturals that is not linear in cases, and more
 * truncations than [[Refutation.Branches]] allows.
 * The solver would have to give such an atom a value of its own, and a point that assigns `x * y`
 * freely does not satisfy the premise it was found for. The proof side has no such limit, and
 * `solved` says why.
 *
 * **A decision over a declared type is a decision about this model**, which is what every answer
 * here already is. `Contradictory` over the reals is close to absolute because the intended model of
 * the reals is the reals; over a carrier the model sized at three it says that none of the nine
 * assignments satisfies the premises, and another model may size the type differently. The
 * distinction the outcomes keep is a decision against a sample, not an absolute against a
 * model-relative one, and enumerating a carrier exhaustively is deciding.
 *
 * A premise that has to make an equality between reals true, in a set the solver could not read as a
 * system, is refused by name rather than sampled. It holds on a set of measure zero, so no number of
 * points is evidence either way, and answering `Survived` there would say the same thing about
 * `{x = 1 /\ 0 < x}` as about `{0 < x, x < 0}` while one of the two is satisfiable. Refusing is what
 * `Linarith` does with a multiplier and `Translate` with a quotient.
 *
 * == Why the conclusion is stripped and the premises are not ==
 *
 * A universal conclusion is refuted by one point, so `!x. Q x` is turned into `Q` at a fresh
 * variable and that variable is sampled: finding an `x` where `Q` fails refutes the whole thing, and
 * the premises cannot object because they do not mention that `x`, which was bound.
 *
 * A universal premise is the other way round. It has to hold at every point for the entailment to
 * be in question at all, and checking the one point sampled would let this report a counterexample
 * standing on a premise that is false elsewhere. So a premise is evaluated as written, and a premise
 * that cannot be evaluated, which over the reals is every universal one, makes the point unusable.
 * The search says so rather than counting it: [[Refutation.NeverAsked]] is not the same answer as
 * [[Refutation.Survived]], and reading one as the other is the mistake this distinction exists to
 * prevent.
 */
final class Refutation private (val evaluate: Evaluate, unfoldings: Vector[Rewrite.Rule]) {

  /** The same model with no tolerance: the second of the two readings [[agreed]] asks. */
  private lazy val unbanded: Evaluate = evaluate.unbanded

  /**
   * What the model answers where its two readings answer the same, and nothing where they differ.
   *
   * **The rule is written here and nowhere else, and whatever is reported as false, as satisfied or
   * as decided asks it**: that a point refutes a claim, that it satisfies a premise set, that a
   * premise fails at it, what [[solved]] evaluates because it is not linear, and whether an axiom
   * holds where [[truth]] cannot say so exactly. Until 2026-12-25 the sampled points asked it and
   * `solved` did not, so `sinh 94 < cosh 94`, whose sides are one `Double`, came back false by a
   * decision, and as a premise it was `Contradictory`. The one count that rests on the tolerance
   * alone is of the points a claim survived, which refutes nothing.
   *
   * Both readings, and not the one without the tolerance alone, which decides more: that
   * `exp (-31) < exp (-30)` holds, which has no answer here. An error is what the model's own
   * operations lost, and says nothing of a value the model was handed. Where a caller gives `risk`
   * the value `102.4`, `risk a - 102 = 2 / 5` fails by more than every error there is and holds
   * within the tolerance, and the stricter reading alone would call that premise impossible.
   */
  private def agreed[A](reading: Evaluate => Option[A]): Option[A] =
    reading(evaluate).filter(answer => reading(unbanded).contains(answer))

  /**
   * Whether every premise holds at the assignment, each by [[agreed]] on its own.
   *
   * Premise by premise, because the two readings can call one set false for two different premises,
   * and that is not one answer given twice.
   */
  private def together(premises: Vector[Term], assignment: Map[String, Model.Value]): Option[Boolean] =
    premises.foldLeft(Option(true)) { (answer, premise) =>
      for {
        running <- answer
        here <- agreed(_.proposition(premise, assignment))
      } yield running && here
    }

  /** Whether the entailment fails at the assignment: every premise true there and the conclusion false. */
  private def refutes(premises: Vector[Term], conclusion: Term)(assignment: Map[String, Model.Value]): Boolean =
    together(premises, assignment).contains(true) &&
      agreed(_.proposition(conclusion, assignment)).contains(false)

  import Model.*

  /**
   * An assignment where every premise holds and the conclusion does not.
   *
   * The witness is what makes this worth running: a counterexample nobody can inspect is a rumour.
   *
   * **A claim with type variables is asked at one instance, every one of them at `num`**, since
   * 2026-12-22. A theorem holds at every type, so an instance that is false refutes it; until then
   * a variable of type `'a` had no value and `!x:'a. !y:'b. FST (PAIR x y) = y` was never asked.
   * Only a point is taken from the instance. The deciding routes are not run on it, because what
   * they say, that no point refutes the claim or that the premises cannot hold, would be said of
   * `num` and read as said of every type.
   */
  def counterexample(
    premises: Vector[Term],
    conclusion: Term,
    points: Int = Refutation.Points
  ): Refutation.Outcome = {
    val schematic = (premises :+ conclusion).flatMap(Term.typeVariables).toSet
    if (schematic.isEmpty) entailed(premises, conclusion, points, decide = true)
    else {
      val instance = schematic.map(_ -> Refutation.naturalType).toMap
      entailed(
        premises.map(Term.substituteTypes(instance, _)),
        Term.substituteTypes(instance, conclusion),
        points,
        decide = false
      )
    }
  }

  private def entailed(
    premises: Vector[Term],
    conclusion: Term,
    points: Int,
    decide: Boolean
  ): Refutation.Outcome = {
    val opened = open(conclusion, premises)

    Option
      .when(decide)(())
      .flatMap(_ =>
        denied(opened)
          .flatMap(negation => solved(premises :+ negation, refuting = true))
          .orElse(impossible(premises))
      )
      .getOrElse(
        pinned(premises) match {
          case Some(reason) => Refutation.Undecided(reason)
          case None =>
            val walked = search(
              premises,
              premises :+ opened,
              points,
              assignment => evaluate.proposition(opened, assignment).map(!_),
              refutes(premises, opened),
              refuting = true
            )

            // Only a point where every premise held put the entailment to the test, so only those
            // are counted. Until 2026-11-12 a point where a premise was false counted as one that
            // answered, and `{x * x < 0}` with the conclusion `x = 7` came back `Survived(100)`
            // with the claim tested at none of them; the linear case had been caught a day
            // earlier by `impossible`, and this is the case no solver reaches.
            walked.found.map(_ -> walked.held).orElse(tabulated(premises, opened, points, walked.held)) match {
              case Some((assignment, asked)) => Refutation.Found(assignment, asked)
              case None if walked.held > 0 => Refutation.Survived(walked.held)
              case None if walked.unheld > 0 => Refutation.PremisesNeverHeld(walked.unheld)
              case None => Refutation.NeverAsked(walked.offered)
            }
        }
      )
  }

  /**
   * A counterexample over functions of the naturals, solved for at fixed indices where sampling
   * found none, and the count of points the walk had tested before it.
   *
   * Asked only after the walk, so that it adds a witness and takes nothing away: every claim the
   * sampler answered is answered as it was, and a claim with no function variable never reaches
   * [[Tabulation]] at all. Each point read back is put to the claim **as written** by [[refutes]],
   * which is the test the walk applies to a sampled point; so the reduction is a way of proposing a
   * point and never the reason one is reported. The count is the walk's tested points and this one.
   */
  private def tabulated(
    premises: Vector[Term],
    opened: Term,
    points: Int,
    tested: Int
  ): Option[(Map[String, Model.Value], Int)] = {
    // A claim handed over whole carries its hypotheses inside the conclusion, `h ==> c`, and that
    // is not one relation `denied` can deny. It fails exactly where `h` holds and `c` does not, so
    // the antecedents join the premises, a conjunction as its halves, and `c` is what is denied.
    val logic = evaluate.reals.logic
    def conjuncts(term: Term): Vector[Term] =
      logic.destConj(term).fold(Vector(term)) { case (left, right) => conjuncts(left) ++ conjuncts(right) }
    @annotation.tailrec
    def peeled(term: Term, antecedents: Vector[Term]): (Vector[Term], Term) =
      logic.destImp(term) match {
        case Some((antecedent, consequent)) => peeled(consequent, antecedents ++ conjuncts(antecedent))
        case None => (antecedents, term)
      }
    val (antecedents, consequent) = peeled(opened, Vector.empty)

    denied(consequent).flatMap { negation =>
      val tabulation = new Tabulation(evaluate.reals, evaluate, unfoldings)
      def point(reading: Tabulation.Reading): Option[Map[String, Model.Value]] =
        solved(reading.premises, refuting = true).collect { case Refutation.Solved(witness, _) =>
          reading.back(witness)
        }

      // The corner first, and a point off it only where the corner was not confirmed: `++` takes
      // its right side by name, so a claim whose corner is a counterexample never asks for it.
      tabulation
        .systems(premises ++ antecedents, negation, points)
        .flatMap(reading =>
          point(reading).iterator.flatMap(corner => Iterator(corner) ++ tabulation.inside(reading).flatMap(point))
        )
        .find(refutes(premises, opened))
        .map(_ -> (tested + 1))
    }
  }

  /**
   * The premises decided unable to hold together, where that can be decided, before any sampling.
   *
   * A conclusion that cannot be denied as one linear relation, an equation above all, used to go
   * straight to the sampler, and the sampler counts a point at which a premise is false as a point
   * that answered: `{x < 0, 0 < x}` with the conclusion `x = 7` came back `Survived(100)`, a hundred
   * points of which none was a point where the premises held. Found by the proof language, whose
   * report printed that a goal under contradictory hypotheses had survived a hundred points. The
   * order conclusions never had the defect, because their denial goes to the solver with the
   * premises and the solver sees the contradiction.
   *
   * Only `Contradictory` is taken from here. Every other answer `satisfying` gives is about the
   * premises alone, and the question asked of this method is about the conclusion too.
   */
  private def impossible(premises: Vector[Term]): Option[Refutation.Outcome] =
    if (premises.isEmpty) None
    else satisfying(premises) match {
      case contradictory: Refutation.Contradictory => Some(contradictory)
      case _ => None
    }

  /**
   * The conclusion denied, as a premise, when denying it is one linear relation.
   *
   * An entailment fails exactly where its premises hold and its conclusion does not, so refuting
   * one is asking whether a premise set is satisfiable, which is the question next door. Over a
   * total order the denial of `a < b` is `b <= a` and of `a <= b` is `b < a`; the step is sound and
   * is taken here rather than in the kernel, where it would need trichotomy and a derivation.
   *
   * An equality is not denied, because its denial is a disjunction and that is two systems rather
   * than one. Such a conclusion goes back to the sampler, which is where it already was.
   */
  private def denied(conclusion: Term): Option[Term] = {
    val reals = evaluate.reals

    def flipped(name: String, carrier: Type, left: Term, right: Term): Option[Term] =
      (for {
        constant <- reals.theory.constant(name, Type.fun(carrier, Type.fun(carrier, Type.Bool)))
        applied <- Term.appAll(constant, List(right, left))
      } yield applied).toOption

    Order.destOrder(reals, conclusion) match {
      case Some((left, right, strict)) =>
        flipped(if (strict) Real.NonStrictOrder else Real.Order, Real.realType, left, right)
      // The same step over the naturals, which are as totally ordered: `m < n` denied is `n <= m`.
      // Where the theory holds no `NUM_LE` the denial is not formed and the sampler answers.
      case None =>
        conclusion match {
          case App(App(Const(Peano.StrictOrder, _), left), right) =>
            flipped(Peano.NonStrictOrder, Refutation.naturalType, left, right)
          case App(App(Const(Peano.NonStrictOrder, _), left), right) =>
            flipped(Peano.StrictOrder, Refutation.naturalType, left, right)
          case _ => None
        }
    }
  }

  /**
   * What the model says of a proposition with no free variable, or nothing where it says nothing.
   *
   * Where the model answers and the proposition is a linear relation, the answer is the exact one,
   * read as [[counterexample]] reads a premise before it samples. `agreed` alone has none for
   * `10^20 + 1 = 10^20`, whose sides are one `Double`, and a claim beside an axiom saying so is to
   * be told that it follows from that axiom, as every claim does. Any other answer is the one
   * `agreed` gives, so an equation that holds only within the tolerance is not one the model vouches
   * for.
   */
  def truth(closed: Term): Option[Boolean] =
    evaluate.proposition(closed, Map.empty).flatMap { _ =>
      constraint(closed)
        .map(_.exists(facts => Region.satisfying(facts).isDefined))
        .orElse(agreed(_.proposition(closed, Map.empty)))
    }

  /**
   * Whether a point found among these terms would be a refutation rather than a sample.
   *
   * `Evaluate.exact` is the question; this is the door onto it, because a caller holding a search
   * has no other way to ask. See `Abduce.Gap.decisive` for what is done with the answer.
   */
  def exactly(terms: Vector[Term]): Boolean = terms.forall(evaluate.exact)

  /**
   * An assignment satisfying every premise, which is what says the set is not contradictory.
   *
   * The premises are taken as written here too. A universal premise over the reals therefore makes
   * every point unusable and the answer is `NeverAsked`, which is the truth: this cannot tell you
   * whether such a set is consistent, and saying so is better than a reassuring number.
   */
  def satisfying(premises: Vector[Term], points: Int = Refutation.Points): Refutation.Outcome =
    solved(premises, refuting = false).getOrElse(
      pinned(premises) match {
        case Some(reason) => Refutation.Undecided(reason)
        case None =>
          // Here a point where a premise is false did answer the question, which is about the
          // premises alone: it is one more place they were seen not to hold together.
          val walked =
            search(premises, premises, points, _ => Some(true), together(premises, _).contains(true))
          val answered = walked.held + walked.unheld
          walked.found match {
            case Some(assignment) => Refutation.Found(assignment, answered)
            case None if answered > 0 => Refutation.Survived(answered)
            case None => Refutation.NeverAsked(walked.offered)
          }
      }
    )

  /**
   * The same question decided rather than sampled, over the half of the premises that is a system
   * and the half that is a finite enumeration.
   *
   * This is where the answer stops being a number of points. A set of linear premises over the
   * reals is a system, its satisfiability has a finite certificate either way, and `Linarith`
   * already holds the machine that finds one. So `{x = 1}`, which a sampler misses with
   * probability one, comes back with the point; and `{x < y, y < z, z < x}` comes back as a
   * decision rather than as a count of failures to find anything.
   *
   * **The premises are partitioned rather than judged together, since 2026-09-11.** Before that one
   * premise the linear reader could not take sent every other premise to the sampler, and a premise
   * set about entities is written exactly the other way round: some constraints over the reals and
   * some over a type the model has sized. `{0 < cost, threatens a b}` was a hundred sampled points;
   * it is now one system and nine assignments.
   *
   * The split is sound because the two halves **share no variable**, and that is a consequence of
   * the admission test rather than an assumption about the caller. An atom of the system is a free
   * variable of type `real` or `num`; a variable of the other half is required below to have a
   * finite carrier; and neither type has one. So the region is the same region at every finite
   * assignment, and the simplex is run once rather than once per assignment.
   *
   * `None` here means the question is not one this can decide, so the sampler is still the answer.
   * That happens when a premise outside the system mentions a variable with no carrier: a real, a
   * natural, a product of two unknowns, a type nobody sized. It also happens when the enumeration
   * would be larger than [[Refutation.Assignments]], when some assignment could not be evaluated
   * and no witness was found anywhere, because `Contradictory` is a decision over every assignment
   * and never a count of the ones that failed, and when the system's point gives a natural a
   * fraction. An assignment whose two readings differ is one that could not be evaluated,
   * [[agreed]], so a claim between closed reals nearer than the tolerance is not decided here, and
   * goes to a sampler with nothing to sample.
   *
   * **The proof side is not held to the same rule, and the asymmetry is not an oversight.** Since
   * 2026-09-10 `LinearForm.of` multiplies a product of two unknowns out and keys the result
   * through `productAtom`, so a certificate may range over product atoms: it weighs the hypotheses
   * and adds them, `Ring` checks the sum against the goal, and nothing is proved about an atom, so
   * the step is sound whatever it denotes. A witness has to denote. A point that gives `x * y` a
   * value of its own, unrelated to the ones it gives `x` and `y`, does not satisfy the premises it
   * was found for, and reporting it as one would be a wrong answer wearing the form a reader is
   * invited to check. `docs/adr/0005` records this as the reason the solving route stops here.
   */
  private def solved(premises: Vector[Term], refuting: Boolean): Option[Refutation.Outcome] = {
    val read = premises.map(premise => premise -> constraint(premise))
    val admitted = read.collect { case (_, Some(alternatives)) => alternatives }
    val rest = read.collect { case (premise, None) => premise }

    // One system per choice of an alternative in every admitted premise, which is one system unless
    // a premise truncates. Past `Refutation.Branches` nothing is decided and the sampler has it.
    val count = admitted.foldLeft(BigInt(1))((product, alternatives) => product * alternatives.length)
    val branches =
      if (count > Refutation.Branches) Vector.empty
      else
        admitted.foldLeft(Vector(Vector.empty[LinearFact])) { (systems, alternatives) =>
          for {
            system <- systems
            alternative <- alternatives
          } yield system ++ alternative
        }

    // A natural is a real that is not negative and is whole. The first half is a fact of the
    // system, one per atom; the second is checked on the point, below, because a simplex knows
    // nothing of it.
    val atoms = branches.flatten.flatMap(_.form.atoms).distinct.collect { case atom: FVar => atom }
    val naturals = atoms.filter(_.ty == Refutation.naturalType)
    val nonNegative = naturals.map(atom => LinearFact(LinearFact.Kind.NonStrict, LinearForm.atom(atom)))

    // The witness is keyed by name, so two atoms of one name at the two types would be one entry.
    // Nothing is decided for such a set rather than one of them being reported at the other's value.
    val collide = atoms.map(_.name).distinct.length != atoms.length

    def decision: Refutation.Outcome =
      if (refuting) Refutation.NoCounterexample(premises.length)
      else Refutation.Contradictory(premises.length)

    // Every branch's point, where it has one. The branches are the cases of a truncation and they
    // cover every natural, so the premises have a point exactly where some branch does.
    lazy val points = branches.flatMap(system => Region.satisfying(system ++ nonNegative))
    def integral(point: Map[Term, Rational]): Boolean =
      naturals.forall(atom => point.get(atom).forall(_.denominator == 1))

    if (collide || branches.isEmpty) None
    else enumerated(rest).flatMap { assignments =>
      points.find(integral) match {
        // No branch has a point, so no assignment of the other half can rescue it: a conjunction
        // is unsatisfiable as soon as one of its parts is. This is the one case that decides
        // without every assignment having answered, and it decides for that reason rather than by
        // counting anything. Over the naturals it decides over a relaxation, the system read over
        // the non-negative reals, and that is sound in this direction: a set with no real point has
        // no whole one.
        case None if points.isEmpty => Some(decision)

        // The converse is not: the relaxation has a point and no natural may sit there, `2 * n = 1`
        // being the smallest case. A point that gives a natural a fraction is not a witness, and
        // nothing is decided; the sampler, which draws whole numbers, has the question back.
        case None => None

        case Some(point) =>
          // The count and the witness are carried together because they have to stop together:
          // the count only says what it means when the walk reached the end, and a walk that
          // stopped early at a witness is one whose count nobody may read.
          @annotation.tailrec
          def search(
            remaining: List[Map[String, Model.Value]],
            answered: Int
          ): (Int, Option[Refutation.Outcome]) =
            remaining match {
              case Nil => (answered, None)
              case assignment :: tail =>
                together(rest, assignment) match {
                  // A place the model has nothing to say about is not a place the premises failed,
                  // which is the rule `search` already follows and the reason for the count.
                  case None => search(tail, answered)
                  case Some(false) => search(tail, answered + 1)
                  case Some(true) =>
                    (
                      answered + 1,
                      Some(
                        Refutation.Solved(
                          point.collect { case (FVar(name, _), value) => name -> value },
                          assignment
                        )
                      )
                    )
                }
            }

          val (answered, witness) = search(assignments.toList, 0)

          // One assignment this model could not evaluate withdraws the claim to have decided
          // anything, so the question goes back to the sampler with nothing asserted about it.
          // Answering `Contradictory` on a count of the assignments that happened to answer is the
          // conflation the rest of this file exists to prevent.
          witness.orElse(Option.when(answered == assignments.length)(decision))
      }
    }
  }

  /**
   * A premise as a constraint of the system, and only where a point could realise it.
   *
   * `LinearFact.relation` rather than `LinearFact.of`, because the fallthrough is right for a
   * procedure that proves and wrong for one that answers: it reads a bare `p:bool` as the fact
   * `0 < p`, which is a reading of the proposition that nobody checked. A premise it declines is
   * not lost, it goes to the other half of the partition and is evaluated there.
   *
   * A free variable, and of type `real`. The type test is what keeps this from answering a question
   * nobody asked: without it an atom at another type would come back `Solved` with a rational for
   * something that is not a number. It also settles the keying of the witness, which keeps the name
   * and drops the type: two atoms of one name at different types cannot both be admitted, so they
   * cannot collide into one entry.
   */
  private def constraint(premise: Term): Option[Vector[Vector[LinearFact]]] =
    LinearFact
      .relation(evaluate.reals, premise)
      .toOption
      .filter(_.form.atoms.forall {
        case FVar(_, ty) => ty == Real.realType
        case _ => false
      })
      .map(fact => Vector(Vector(fact)))
      .orElse(natural(premise))

  /**
   * A comparison or an equation between naturals as a constraint, where both sides are linear.
   *
   * Since 2026-12-11, and the reason is the one `solved` gives for the reals: `n < m /\ m < n` is
   * not a question for a sampler, which answered it "the premises held at none of a hundred
   * points" where the answer is that they hold nowhere. The naturals enter the system as the reals
   * they are, with two facts a real does not have: each atom is at least nought, which `solved`
   * adds, and a strict comparison between whole numbers is a gap of one, so `a < b` is read as
   * `a + 1 <= b`. That second reading is what lets the relaxation decide `n < m /\ m < n + 1`,
   * which over the reals has every point with `n < m < n + 1`.
   *
   * Linear means what [[whole]] reads, and what it reads may come in cases: a premise is read as
   * the alternatives its truncations make, each a set of facts, and the premise holds where one of
   * them does. Anything else leaves the premise to the other half, as a product of two unknowns
   * does over the reals.
   */
  private def natural(premise: Term): Option[Vector[Vector[LinearFact]]] = {
    def difference(
      left: Term,
      right: Term,
      kind: LinearFact.Kind,
      gap: Rational
    ): Option[Vector[Vector[LinearFact]]] =
      for {
        lows <- whole(left)
        highs <- whole(right)
      } yield for {
        (low, below) <- lows
        (high, above) <- highs
      } yield (below ++ above) :+ LinearFact(kind, high + (-low) + LinearForm.number(-gap))

    premise match {
      case App(App(Const(Peano.StrictOrder, _), left), right) =>
        difference(left, right, LinearFact.Kind.NonStrict, Rational.one)
      case App(App(Const(Peano.NonStrictOrder, _), left), right) =>
        difference(left, right, LinearFact.Kind.NonStrict, Rational.zero)
      case _ =>
        Term.destEq(premise) match {
          case Some((left, right)) if Term.typeOf(left) == Refutation.naturalType =>
            difference(left, right, LinearFact.Kind.Equal, Rational.zero)
          case _ => None
        }
    }
  }

  /**
   * A term of type `num` as a linear form over its variables, in cases, or nothing.
   *
   * A variable, a successor, a sum, a product with one side closed, a truncated difference, and a
   * closed term, whose value is the model's and exact, since `Model.Numbers` computes the naturals
   * on `BigInt`. Each alternative is a form and the facts under which the term is that form, and
   * the alternatives cover every natural; only the truncation makes more than one. `a - b` over the
   * naturals is `a - b` where `b <= a` and nought where `a + 1 <= b`, so `n + m < n - k` is two
   * systems, each linear, and has no point because neither has one. It was a sampled question until
   * 2026-12-11, and the sampler said its premises held at none of 2660 points.
   */
  private def whole(term: Term): Option[Vector[(LinearForm, Vector[LinearFact])]] = term match {
    case variable @ FVar(_, ty) if ty == Refutation.naturalType => Some(Vector(LinearForm.atom(variable) -> Vector.empty))
    case App(Const(Natural.NumberSuccessor, _), inner) =>
      whole(inner).map(_.map { case (form, facts) => (form + LinearForm.number(Rational.one)) -> facts })
    case App(App(Const(Peano.Addition, _), left), right) =>
      for {
        firsts <- whole(left)
        seconds <- whole(right)
      } yield for {
        (first, before) <- firsts
        (second, after) <- seconds
      } yield (first + second) -> (before ++ after)
    case App(App(Const(Peano.Multiplication, _), left), right) =>
      def by(factor: Rational, other: Term) = whole(other).map(_.map { case (form, facts) => form.scaled(factor) -> facts })
      closed(left).flatMap(by(_, right)).orElse(closed(right).flatMap(by(_, left)))
    case truncated @ App(App(Const(Peano.Subtraction, _), left), right) =>
      closed(truncated).map(value => Vector(LinearForm.number(value) -> Vector.empty)).orElse {
        for {
          minuends <- whole(left)
          subtrahends <- whole(right)
        } yield minuends.flatMap { case (minuend, before) =>
          subtrahends.flatMap { case (subtrahend, after) =>
            val difference = minuend + (-subtrahend)
            Vector(
              difference -> ((before ++ after) :+ LinearFact(LinearFact.Kind.NonStrict, difference)),
              LinearForm.number(Rational.zero) ->
                ((before ++ after) :+ LinearFact(
                  LinearFact.Kind.NonStrict,
                  subtrahend + (-minuend) + LinearForm.number(-Rational.one)
                ))
            )
          }
        }
      }
    case other => closed(other).map(value => Vector(LinearForm.number(value) -> Vector.empty))
  }

  /**
   * The value of a term of type `num` with no free variable, where the model has one.
   *
   * By [[agreed]] though a natural is exact, because a comparison of reals can choose it:
   * `COND (sinh 94 < cosh 94) 1 2` is one, and within the tolerance it is two.
   */
  private def closed(term: Term): Option[Rational] =
    Option
      .when(Term.freeVariables(term).isEmpty && Term.typeOf(term) == Refutation.naturalType)(term)
      .flatMap(number => agreed(_.value(number, Map.empty).collect { case Model.Whole(value) => value }))
      .map(Rational.of(_))

  /**
   * Every assignment of these terms' free variables, or nothing where there is no finite every.
   *
   * The enumeration is [[Refutation.grid]]'s and not a second one: its strides are a mixed-radix
   * counter over the carriers, so asking it for exactly as many points as the product has members
   * yields each member once and none twice. What is added here is the precondition it does not
   * check, that **every** variable has a carrier: grid samples the ones that do not, and a sampled
   * coordinate would turn this enumeration back into the thing it exists not to be.
   *
   * `None` is therefore the honest answer for a real, a natural, or a declared type the model never
   * sized, and it sends the premises back to the sampler where they already were.
   */
  private def enumerated(terms: Vector[Term]): Option[Vector[Map[String, Model.Value]]] = {
    val carriers =
      terms.flatMap(Term.freeVariables).distinct.map(variable => evaluate.inhabitants(variable.ty))

    Option.unless(carriers.exists(_.isEmpty)) {
      // Capped one past the bound at every step rather than multiplied out and then tested. A model
      // may size a type at anything an `Int` holds, so thirty booleans, or four types of two
      // billion, would overflow an accumulator on the way to a number that was going to be refused
      // anyway; capped, the largest product this ever forms is the cap times one carrier.
      val span = carriers.flatten.foldLeft(1L)((total, inhabitants) =>
        (total * inhabitants.length).min(Refutation.Assignments + 1L)
      )

      Option.when(span <= Refutation.Assignments)(
        Refutation.grid(evaluate, terms, span.toInt)
      )
    }.flatten
  }

  /**
   * Why sampling cannot settle anything about these premises, if it cannot.
   *
   * A premise that has to make an equality between reals true is satisfied on a set of measure
   * zero, and a sampler will miss it every time however many points it tries. Without this check
   * that came back as `Survived`, which is the same answer a genuinely contradictory set gives:
   * `{x = 1}` and `{0 < x, x < 0}` were indistinguishable, and one of them is satisfiable.
   *
   * `solved` runs first and now answers `{x = 1}` with the point, so what reaches here is the
   * equalities it could not read as a system: a compound premise, a disjunction, anything whose
   * atoms it will not admit. Those are refused by name, which is what `Linarith` and `Translate` do
   * with the goals they do not decide, and `{x = 1 /\ 0 < x}` is the shape that arrives.
   *
   * Only a **positive** occurrence counts, so `~(x = 0)`, which is `MUL_INVERSE`'s side condition
   * and one of the most common premises there is, does not trip it: an equality that has to be
   * false is false almost everywhere, which is exactly where a sampler looks.
   */
  private def pinned(premises: Vector[Term]): Option[String] =
    premises.zipWithIndex.collectFirst {
      case (premise, index) if pins(premise, positive = true) =>
        s"premise ${index + 1} of ${premises.length} holds only where an equality between reals " +
          "does, which is a set this search samples with probability zero; deciding it needs " +
          "solving rather than sampling"
    }

  /**
   * Whether the term forces an equality at a type with no finite carrier.
   *
   * Polarity is tracked because it decides the answer. A conjunction in positive position is pinned
   * when either side is; a disjunction when both are, since either one may be the side that holds;
   * an implication is `~p \/ q`; and a negation flips. In negative position an equality has to be
   * false, and that is the generic case, so nothing there is pinned.
   */
  private def pins(term: Term, positive: Boolean): Boolean = term match {
    case App(App(Const(Logic.Conjunction, _), left), right) =>
      if (positive) pins(left, positive) || pins(right, positive)
      else pins(left, positive) && pins(right, positive)

    case App(App(Const(Logic.Disjunction, _), left), right) =>
      if (positive) pins(left, positive) && pins(right, positive)
      else pins(left, positive) || pins(right, positive)

    case App(App(Const(Logic.Implication, _), antecedent), consequent) =>
      if (positive) pins(antecedent, !positive) && pins(consequent, positive)
      else pins(antecedent, !positive) || pins(consequent, positive)

    case App(Const(Logic.Negation, _), proposition) => pins(proposition, !positive)

    // The variables, not the type. An equality at `real` whose every free variable is drawn from a
    // small range is determined at each point of the grid and is settled there: `real_of_num n = 3`
    // is an equality between reals and is true at one of the twelve naturals the grid draws. What
    // makes an equality unreachable is a **coordinate** the search draws from a continuum.
    case equality @ App(App(Const(Term.EqualityName, _), _), _) =>
      positive && Term.freeVariables(equality).exists(variable => continuous(variable.ty))

    case _ => false
  }

  /**
   * Whether the sampler draws this type from a continuum, which is what makes an equality at it a
   * set the search misses every time.
   *
   * The test used to be "no finite carrier", and that was the same test while the reals were the
   * only thing sampled. It stopped being the same test on 2026-09-11, when `num` began to be
   * sampled as a small range of whole numbers: `x:num = y:num` has no finite carrier and is hit by
   * the grid about one point in twelve, so refusing it as measure-zero refused a question the
   * search could answer, and did so in a message that said "an equality between reals" about an
   * equality between naturals.
   *
   * The other two cases are not pinned either and for different reasons. A declared type with a
   * carrier is enumerated, so an equality at it is decided by trying every pair. A declared type
   * **without** one is not sampled at all: the variable is left out of the point, nothing has a
   * value, and the answer is `NeverAsked`, which says what happened. Calling any of those
   * measure-zero would be saying something false about a question that was asked or never put.
   *
   * Asked of the equality's **free variables** and not of its type, which is the second half of the
   * same repair: `real_of_num n = 3` is an equality between reals, and it is true at one of the
   * twelve naturals the grid draws. A reader that looked at the type alone refused it.
   */
  private def continuous(ty: Type): Boolean = ty match {
    case Refutation.complexType => true
    case TyApp(Product.TypeName, components) => components.exists(continuous)
    case other => other == Real.realType
  }

  /**
   * Try every point, and stop at the first where the premises hold and so does `holds`.
   *
   * A point where any premise, or the question itself, has no value in this model is skipped
   * entirely rather than counted as a failure to find anything: a place where the question was not
   * asked is not evidence, which is the rule `Discovery` already follows for an undefined
   * logarithm.
   *
   * A point where a premise is false is counted, but apart from the points where they all held,
   * because the two callers read it in opposite ways. To `satisfying` it is an answer: one more
   * place the premises were seen not to hold together. To `counterexample` it is not: an
   * entailment is put to the test only where its premises hold, and a point where one fails says
   * nothing about the conclusion. One count for both was what made `{x * x < 0}` survive a hundred
   * points at which no premise held. It is false there only where [[agreed]] says so of one of the
   * premises. A point where the tolerance alone decided, a premise or the question, answers neither
   * caller and has a count of its own, which says only that the search is worth drawing on.
   *
   * **Two scales and, for a counterexample, a quota rather than a count**, since 2026-12-11. The
   * near points come first and the first `points` of them are the points every search here has
   * always walked, ties included, so a witness found before that day is found at the same point. A
   * counterexample search then keeps drawing near points until the premises have held at `points`
   * of them or [[Refutation.Draws]] times as many were offered, and then walks `Scale.Wide` under
   * the same rule with a third of the quota. `satisfying` walks the same two scales without the
   * quota, `points` near and a third as many wide, because there every point answers.
   */
  private def search(
    premises: Vector[Term],
    sampled: Vector[Term],
    points: Int,
    holds: Map[String, Value] => Option[Boolean],
    confirmed: Map[String, Value] => Boolean,
    refuting: Boolean = false
  ): Refutation.Walk = {
    // Over `sampled` and not over `premises`: a variable the conclusion alone mentions, which is
    // every variable a universal conclusion was opened into, would otherwise have no value and
    // every point would come back unanswered.
    val first = Refutation.grid(evaluate, sampled, points)
    val near = (if (refuting) Refutation.tied(sampled, first) else first).iterator
    val wide = Refutation.sequence(evaluate, sampled, 1, Refutation.Scale.Wide)
    val share = points / Refutation.WideShare

    // The counts travel with the search rather than beside it: `Found` reports how many points
    // had answered when the witness turned up, so a count kept outside a lazy walk would be
    // reporting the state of an iterator instead of the state of the search. `offered` and `held`
    // are this phase's own counts, which are what its cap and its quota are about; `walked` carries
    // the totals across phases.
    @annotation.tailrec
    def walk(
      remaining: Iterator[Map[String, Value]],
      quota: Int,
      cap: Int,
      walked: Refutation.Walk,
      offered: Int = 0,
      held: Int = 0
    ): Refutation.Walk =
      if (walked.found.isDefined || held >= quota || offered >= cap || !remaining.hasNext) walked
      else {
        val assignment = remaining.next()
        val counted = walked.copy(offered = walked.offered + 1)
        evaluate.all(premises, assignment) match {
          case None => walk(remaining, quota, cap, counted, offered + 1, held)
          case Some(false) =>
            val failed = premises.exists(premise => agreed(_.proposition(premise, assignment)).contains(false))
            val seen =
              if (failed) counted.copy(unheld = walked.unheld + 1)
              else counted.copy(disputed = walked.disputed + 1)
            walk(remaining, quota, cap, seen, offered + 1, held)
          case Some(true) =>
            holds(assignment) match {
              case None => walk(remaining, quota, cap, counted, offered + 1, held)
              case Some(false) =>
                walk(remaining, quota, cap, counted.copy(held = walked.held + 1), offered + 1, held + 1)
              // A point whose answer changes when the reals are compared without the tolerance is
              // one the tolerance answered, `Evaluate.unbanded` has the measurement. It refutes
              // nothing and tests nothing, as a point without a value does, and unlike one it is
              // counted: the model had a value there, so another point may be told apart.
              case Some(true) if !confirmed(assignment) =>
                walk(remaining, quota, cap, counted.copy(disputed = walked.disputed + 1), offered + 1, held)
              case Some(true) => counted.copy(held = walked.held + 1, found = Some(assignment))
            }
        }
      }

    // Drawing on is for a model that gave an answer more points can get past: a premise that was
    // false, or a comparison only the tolerance decided. The second is not a missing value. At each
    // of the first points `0 < exp (x - 700)` is nought within the tolerance, and at 788 it holds
    // by both readings; until 2026-12-25 it was counted nowhere, the search stopped, and what is
    // false under that premise was never asked. A set the model could not evaluate at any of the
    // first points is not one the next points will evaluate, since they are drawn from the same
    // sequence over the same terms, so it stops where it always did and says `NeverAsked`.
    //
    // So does a claim with no variable, whatever was answered: its first point is every point it
    // has, and `sinh 94 < cosh 94` would only be put again to the readings that differ on it.
    val varies = sampled.exists(term => Term.freeVariables(term).nonEmpty)
    def answered(walked: Refutation.Walk): Boolean =
      varies && walked.held + walked.unheld + walked.disputed > 0

    val empty = Refutation.Walk(0, 0, 0, 0, None)
    if (refuting) {
      val first = walk(near, points, points, empty)
      val close =
        if (!answered(first)) first
        else
          walk(Refutation.beyond(evaluate, sampled, points), points, points * Refutation.Draws, first, points, first.held)
      walk(wide, share, share * (if (answered(close)) Refutation.Draws else 1), close)
    } else walk(wide, Int.MaxValue, share, walk(near, Int.MaxValue, points, empty))
  }

  /**
   * The body of a goal, with its leading universal quantifiers replaced by free variables.
   *
   * `Logic.stripForall` is the move and the reason is there: a quantified statement is a constant
   * applied to a lambda, and there is nothing in that to evaluate. A statement that cannot be
   * opened is returned as it stands, since the caller's next step refuses it either way.
   *
   * No variable opened here has the name of one the premises are about. A premise `x = 5` says
   * nothing of the variable of `!y:real. y <= 5`, and until 2026-12-25 that variable was opened as
   * `x` as well, the first name offered to a real: the claim was asked at 5 alone, and came back as
   * one no counterexample exists to.
   */
  private def open(term: Term, premises: Vector[Term]): Term =
    Logic.stripForall(term, premises.flatMap(Term.freeVariables).toSet).map(_._2).getOrElse(term)
}

object Refutation {

  /**
   * How many assignments a search tries by default.
   *
   * A hundred, which is what `DocumentationSpec` already hands `Discovery.grid`, and for the same
   * reason: enough that agreement means something, few enough that the search is cheaper than the
   * certification it feeds. It is an argument on every method here because the right number depends
   * on how many variables there are, and nothing can pick it for the caller.
   */
  val Points: Int = 100

  /**
   * How many points a search for a counterexample may be offered for each one it is asked to test.
   *
   * **The budget of a counterexample search is points at which the claim was put to the test**, and
   * a point where a premise is false is not one: it says nothing about the conclusion, which is why
   * [[Survived]] has counted only the others since 2026-11-12. Until 2026-12-11 the walk still
   * stopped after a fixed number of points **offered**, so a claim whose premises hold rarely was
   * tested at almost none of them. Measured that day on a corpus of 67 false mutations of the
   * library's lemmas: at the default hundred, **none** was found, and the premises had held at two
   * to nineteen points in most of them and at none in thirty-one, whose premises contain an equation
   * between naturals. Offered two thousand points, 55 of them were found, every witness within the
   * first 84 points that held and half of them at the first.
   *
   * So the walk keeps drawing from the same sequence until the premises have held at [[Points]]
   * points or it has been offered this many times as many, whichever comes first. Twenty because it
   * is the two thousand of that measurement, and because a claim whose premises hold at fewer than
   * one point in twenty is one this sampler has little to say about anyway. A claim whose premises
   * always hold costs what it did, a claim whose premises never hold costs twenty times more and
   * still says so, as [[PremisesNeverHeld]], and a claim the model cannot evaluate at any of the
   * first points stops there, as [[NeverAsked]], because the points after them are drawn the same
   * way over the same terms and would not answer either.
   *
   * A claim whose first points were decided by the tolerance alone is not such a claim, and since
   * 2026-12-25 it is drawn on: the model tells `exp (x - 700)` from nought from `x = 682` on, and one
   * wide point in thirty-six is past that. Where no point is told apart, as for `x < x + exp (-40)`,
   * the claim costs twenty times more and is [[NeverAsked]] all the same; `docs/adr/0100` has the
   * measurement. A claim with no variable has one point, and is not drawn on.
   *
   * `satisfying` does not use it: there every point is an answer, a point where a premise fails
   * included, so its budget was already the points it was offered. `docs/adr/0090` is the decision,
   * with the wide scale, the band and the naturals' system that came with it.
   */
  val Draws: Int = 20

  /**
   * One point in this many is drawn at `Scale.Wide`, beside the near points rather than instead of
   * them.
   *
   * Beside, because the near box is where most false claims fail and every count already pinned
   * against it reads the same near points it read before. A third, so that a claim in one variable
   * false past seven meets about a dozen wide points that clear it.
   */
  val WideShare: Int = 3

  /**
   * How many finite assignments the partition will enumerate before handing the question back.
   *
   * Four thousand and ninety-six, and both halves of the number are counted rather than timed: the
   * wall clock on the machine this was measured on gave the same enumeration 39 ms and 145 ms in
   * two consecutive runs, so it decides nothing.
   *
   * **What it buys**, counted. The enumeration is the one cost here a caller does not choose: a
   * model may size a declared type at anything, and the work is the product over the variables, so
   * two variables of a type sized at sixty-four is already this number and three of them is
   * sixty-four times past it. A set whose every assignment is infeasible puts all of them, so at
   * the bound the search evaluates each premise outside the system 4096 times, against the 100 of
   * [[Points]] that the sampler would have spent on the same question: forty-one times the budget
   * of the thing it replaces, and that is the ceiling rather than the usual case.
   *
   * **What it cuts**, counted. Twelve propositional variables; four variables of a type sized at
   * eight; three of a type sized at sixteen; two of a type sized at sixty-four; one of a type sized
   * at 4096. Each of those is decided and one more variable is not: it goes back to the sampler for
   * the answer the sampler has, which is a count of a hundred points. Nothing this was written for
   * comes near it, and that is the other half of the measurement: a premise set about entities has
   * two or three variables over three or four inhabitants, which is nine to sixty-four.
   */
  val Assignments: Int = 4096

  /**
   * How many systems a set of premises may split into before the linear reading declines it.
   *
   * A truncated difference between naturals is two cases and each one doubles the systems, so a
   * premise set with `k` of them is `2^k` runs of the simplex. Sixty-four is six truncations, and
   * the premise sets this was written for carry one or two; past it the sampler has the question,
   * which is what it had before 2026-12-11 for every one of them.
   */
  val Branches: Int = 64

  sealed trait Outcome {

    /** How many assignments actually produced an answer. */
    def asked: Int
  }

  /**
   * The assignment, and how many points answered up to and including it.
   *
   * Since 2026-12-11 the assignment is also one under `Evaluate.unbanded`, the same model comparing
   * reals with no tolerance, so a point is reported only where its answer does not rest on the
   * tolerance. It is still a sample over the reals and not a verdict; `Evaluate.exact` is what
   * says when it is one.
   */
  final case class Found(witness: Map[String, Model.Value], asked: Int) extends Outcome

  /**
   * Every point answered and none of them was the one wanted.
   *
   * Carries the count for the reason `Discovery.Unsettled` does: agreement at three points is
   * nothing and agreement at three hundred is a lead, and a reader cannot tell them apart from a
   * bare "no".
   */
  final case class Survived(asked: Int) extends Outcome

  /**
   * No point could be evaluated at all, so nothing was learned.
   *
   * A different answer from [[Survived]] and never to be read as it. It means the model had nothing
   * to say here: a constant nobody interpreted, or a universally quantified premise over the reals,
   * which cannot be checked at a point at all.
   */
  final case class NeverAsked(offered: Int) extends Outcome {
    def asked: Int = 0
  }

  /**
   * The model answered, and at every point that answered some premise was false, so the
   * entailment was never put to the test.
   *
   * Told apart from three answers it would otherwise be read as. Not [[Survived]], which counts
   * points where the premises held and the conclusion did too: here there are none, and "survived a
   * hundred points" was what `{x * x < 0}` with the conclusion `x = 7` printed until 2026-11-12. Not
   * [[NeverAsked]], whose message says no point could be evaluated, which here is false: `answered`
   * points were evaluated and every one said a premise fails. And not [[Contradictory]], which is a
   * decision over every point there is: a premise set that holds on a thin set, `x * x < 1 / 10^9`,
   * is missed by a sampler as reliably as one that holds nowhere, so sampling cannot say which of
   * the two this is. Whether the premises can hold together is the next question, and it is a
   * question about them rather than about the claim.
   *
   * Only `counterexample` gives it. To `satisfying` a point where a premise fails is an answer, the
   * one it was asking for, and its count goes into [[Survived]] there.
   */
  final case class PremisesNeverHeld(answered: Int) extends Outcome {
    def asked: Int = 0
  }

  /**
   * What a walk over the grid saw: how many points it was offered, at how many every premise held
   * and the question answered, at how many some premise was false, at how many the answer was the
   * tolerance's alone, and the point it stopped at.
   *
   * Each caller turns this into the outcome its own question asks for, because the two questions
   * read a point where a premise fails in opposite ways. Neither reads `disputed`, the points where
   * a premise was called false, or the question answered yes, by one of the model's two readings
   * and not by both: it is in no outcome, and decides only whether the search draws on.
   */
  private final case class Walk(
    offered: Int,
    held: Int,
    unheld: Int,
    disputed: Int,
    found: Option[Map[String, Model.Value]]
  )

  /**
   * A point where every premise holds, found by solving rather than by sampling.
   *
   * Exact, and told apart from [[Found]] on purpose: this one satisfies the premises and can be
   * checked against them by hand, including the equalities, where a sampled point can only ever
   * come close. The values are rationals for the same reason, and turning one into a double may
   * stop it satisfying the premise it was found for.
   *
   * `finite` is the other half of the point, and it is empty exactly when the premises were a
   * system and nothing else. It names the inhabitant each variable of a sized type was given, and
   * those values are exact in the same sense the rationals are: an inhabitant is the inhabitant it
   * is, not something near it.
   *
   * **What was checked at the finite half is the model's arithmetic and not a solution.** The
   * system half is solved; the premises that mention a sized type, or a closed real that is not
   * linear, are evaluated there by [[Evaluate]] with the tolerance and without it, and a premise the
   * two disagree about is not reported as holding. `asked` stays zero for the same reason it does on
   * every other decision: assignments were enumerated rather than sampled, and a count of them is not
   * evidence anybody should weigh.
   */
  final case class Solved(
    witness: Map[String, Rational],
    finite: Map[String, Model.Value] = Map.empty
  ) extends Outcome {
    def asked: Int = 0
  }

  /**
   * No point satisfies the premises, and this is a decision rather than a count of failures.
   *
   * Distinct from [[Survived]], which says only that a number of sampled points were not it. This
   * says there is no such point at all, which for a linear premise set is something the same
   * machinery can also hand to the kernel: `Linarith` proves `h1 /\ ... /\ hn ==> F` from the
   * certificate that shows it.
   *
   * **Over a declared type it is a decision about this model**, and that is not a weaker kind of
   * answer, it is the only kind anything in this file gives. A carrier the model sized at three has
   * nine pairs and all nine were tried; a model that sized it differently is a different question.
   * What separates this from [[Survived]] is that every assignment there is was put, not that the
   * answer is true of every model there is.
   */
  final case class Contradictory(premises: Int) extends Outcome {
    def asked: Int = 0
  }

  /**
   * Nothing satisfies the premises together with the denied conclusion, so the entailment holds.
   *
   * The same decision as [[Contradictory]] about a different set, and named apart from it because
   * the two are read in opposite directions: one says the premises are worthless, the other says
   * the claim is good. Reporting `Contradictory` for both would be exactly the conflation the rest
   * of this file exists to prevent.
   *
   * It is a decision over the linear fragment and not a theorem. `Linarith` is what turns it into
   * one, from the same certificate.
   */
  final case class NoCounterexample(constraints: Int) extends Outcome {
    def asked: Int = 0
  }

  /**
   * The search declined, because sampling cannot settle a question of this shape.
   *
   * Not a result about the premises and not to be read as either of the others. It means a premise
   * has to make an equality between reals true, in a set the solver could not read as a system, and
   * that happens on a set of measure zero, so no number of sampled points is evidence either way.
   * The alternative was to return [[Survived]], which made `{x = 1 /\ 0 < x}` and `{0 < x, x < 0}`
   * the same answer while one of them is satisfiable.
   *
   * `reason` names the shape rather than describing the failure, because what a caller does about
   * this is ask a procedure that solves instead of sampling, and it has to know which shape sent it
   * there. `Remedy` reports it as [[AskDifferently]] for that reason.
   */
  final case class Undecided(reason: String) extends Outcome {
    def asked: Int = 0
  }

  /** Over the standard theory of the reals under its intended model. */
  lazy val standard: Refutation = new Refutation(Evaluate.standard, Vector.empty)

  /**
   * Over a model and no recurrence: a function of the naturals is still tabulated where the claim
   * applies it directly, and a sum over one is left as the sampler left it.
   */
  def apply(evaluate: Evaluate): Refutation = new Refutation(evaluate, Vector.empty)

  /**
   * Over the chain's reals with the naturals computed, and with the chain's recurrences for the sum
   * and the product, which is what lets a claim about `Sum f n` be solved at a fixed `n`.
   */
  def over(chain: Chain): Refutation =
    new Refutation(Evaluate.over(chain), Tabulation.unfoldings(chain))

  /**
   * Assignments over the free variables of the terms, one per point.
   *
   * A variable of a finite type is enumerated, one of type `num` gets a small natural number, and
   * everything else is sampled as a real: the finite ones cycle through their inhabitants at
   * different rates, so a hundred points cover the whole product whenever the product is small,
   * while the reals get the quasi-random sequence `Discovery` uses and explains. Mixing them matters
   * for the case this was built for, where a claim is about some agents and some quantities at once.
   *
   * **The naturals arrived on 2026-09-11 and they are the third case rather than a special real.**
   * Before that a variable of type `num` was handed a `Model.Quantity`, which is of the wrong shape
   * for every operation on `num`, so every such point had no value and every claim about the
   * naturals came back "nobody could ask". `Model.Numbers` is the other half of that repair.
   */
  def grid(evaluate: Evaluate, terms: Vector[Term], points: Int): Vector[Map[String, Model.Value]] = {
    val drawn = layout(evaluate, terms)

    // A variable with nothing to put in it is **left out** rather than given a real, which is the
    // repair of 2026-09-11. Handing a `Quantity` to a variable of function type made `!f g. f = g`
    // come back refuted "at f = -0.51, g = 1.39", and those are not values of `f` and `g`: the
    // claim happens to be false and the witness was not a witness to it. An omitted variable has no
    // value, so the point has no value and the answer is `NeverAsked`, which is what "this search
    // cannot ask about that" has always meant here.
    (1 to points).toVector.map(step => point(drawn, step, Scale.Near))
  }

  /**
   * The same assignments as [[grid]], without end, from the `from`-th on and at the given scale.
   *
   * [[grid]] is the first `points` of this at [[Scale.Near]], and the two are one sequence on
   * purpose: a search that walks past its first hundred points meets the hundred-and-first point the
   * sequence has, not a second sequence started over, so every point a shorter search saw is a
   * point a longer one sees in the same place.
   */
  private def sequence(
    evaluate: Evaluate,
    terms: Vector[Term],
    from: Int,
    scale: Scale
  ): Iterator[Map[String, Model.Value]] = {
    val drawn = layout(evaluate, terms)
    Iterator.from(from).map(step => point(drawn, step, scale))
  }

  /**
   * One variable and where its values come from: its inhabitants and the stride they turn at, where
   * there are finitely many, and otherwise the first of the coordinates it is sampled from.
   */
  private final case class Drawn(variable: FVar, finite: Option[Vector[Model.Value]], stride: Int, place: Int)

  /** Every free variable of the terms, in the order the sequence gives them coordinates. */
  private def layout(evaluate: Evaluate, terms: Vector[Term]): Vector[Drawn] = {
    val variables = terms.flatMap(term => Term.freeVariables(term)).distinct.sortBy(_.name)
    val finite = variables.map(variable => evaluate.inhabitants(variable.ty))

    // A variable's stride is the product of the carrier sizes before it, which is a running
    // product read one step behind. `scanLeft` yields exactly that, since zipping a scan of
    // length n + 1 against the n carriers drops its last element. A variable with no carrier is
    // never indexed into and its stride is never read.
    val strides = finite.scanLeft(1)((stride, carrier) => stride * carrier.fold(1)(_.length))
    val starts = variables.scanLeft(0)((place, variable) => place + places(variable.ty))

    variables.zip(finite).zip(strides.zip(starts)).map { case ((variable, carrier), (stride, place)) =>
      Drawn(variable, carrier, stride, place)
    }
  }

  /**
   * How many coordinates of the sequence a value of the type is drawn from.
   *
   * One for everything but a pair and a complex number, whose components each take their own, so
   * that the four entries of a matrix are four numbers and not one. A variable of any other type
   * therefore keeps the coordinate it always had, its place among the variables.
   */
  private def places(ty: Type): Int = ty match {
    case `complexType` => 2
    case TyApp(Product.TypeName, components) => components.map(places).sum
    case _ => Type.destFun(ty).fold(1) { case (_, codomain) => places(codomain) }
  }

  /** The `step`-th assignment: the finite variables enumerated, the rest sampled at `scale`. */
  private def point(drawn: Vector[Drawn], step: Int, scale: Scale): Map[String, Model.Value] =
    drawn.flatMap { case Drawn(variable, finite, stride, place) =>
      finite
        .map(inhabitants => inhabitants(((step - 1) / stride) % inhabitants.length))
        .orElse(sampled(variable.ty, place, step, scale))
        .map(variable.name -> _)
    }.toMap

  /**
   * The value the `step`-th sample gives a variable of this type, where there is one to give.
   *
   * A few shapes and then a refusal. A natural gets a small whole number, an integer one of either
   * sign, a real gets the quasi-random coordinate, a truth value gets the sign of one, a pair and a
   * complex number get their components from consecutive coordinates, and **a function of the naturals gets a function**,
   * which is the case worth the recursion: six of the proposals this was written for quantify over a
   * summand rather than over a number, and `!f n. 0 <= Sum f n` cannot be refuted by any assignment
   * that has nothing to put in `f`.
   *
   * A sampled function is a real function and not a table: it answers the same way every time it is
   * asked about the same index, because the index is what perturbs the step. A function that answered
   * differently on two applications would let a claim come back refuted by a witness that is not one.
   *
   * `None` for everything else, which today means a function of a real or of a declared type. Those
   * are sampleable by the same trick and are not sampled, because nothing has asked: the refusal is
   * one line away from being an answer and building it now would be building it blind.
   */
  private def sampled(ty: Type, position: Int, step: Int, scale: Scale): Option[Model.Value] =
    if (ty == naturalType) Some(Model.Whole(scale match {
      case Scale.Near => whole(position, step)
      case Scale.Wide => wideWhole(position, step)
    }))
    else if (ty == Real.realType) Model.Quantity.of(scale match {
      case Scale.Near => Discovery.coordinate(position, step)
      case Scale.Wide => wide(position, step)
    })
    else if (ty == Type.Bool) Some(Model.Truth(Discovery.coordinate(position, step) > 0))
    else if (ty == integerType) Some(Model.Signed(scale match {
      case Scale.Near => whole(position, step) - Span / 2
      case Scale.Wide => BigInt(wide(position, step).toLong)
    }))
    else if (ty == complexType) sampled(Pair(Real.realType, Real.realType), position, step, scale)
    else
      ty match {
        case Pair(first, second) =>
          for {
            left <- sampled(first, position, step, scale)
            right <- sampled(second, position + places(first), step, scale)
          } yield Model.Couple(left, right)
        case TyApp("fun", List(domain, codomain)) if domain == naturalType =>
          Some(Model.Mapping(domain, {
            case Model.Whole(index) => sampled(codomain, position, step + Stride * within(index), scale)
            case _ => None
          }))
        case _ => None
      }

  /**
   * The same points with the last third of them moved onto the coordinates where variables **tie**.
   *
   * A quasi-random coordinate is never zero and two of them are never equal, so a claim false only
   * on a diagonal or at zero survives every sampled point: `x <= y ==> x + z < y + z` is false at
   * `x = y` and survived a hundred points on 2026-12-08, when a generator first put the library's
   * mutations to this search at volume. The repair is to spend part of the budget on the places
   * such claims fail: every real variable takes `0`, `1` or `-1` and every natural `0`, `1` or `2`,
   * enumerated mixed-radix, so a claim in three variables meets all twenty-seven combinations,
   * every tie and every zero among them. The ties replace near points rather than adding to them, so
   * the first `points` a search walks are still `points`.
   *
   * **The naturals are in it because they do not tie by themselves**, which is what the first
   * version of this said and is false past two variables: drawn from twelve values, three of them
   * coincide at about one point in 144, and `NUM_DIVIDES n m ==> NUM_DIVIDES m k ==> n < k`, false
   * wherever `n = m = k`, survived a hundred points the same day.
   *
   * Only for a counterexample. Asking whether premises can hold together is a question about a
   * set, where a coordinate landing exactly on `x = 1` would turn a sampler's honest refusal over
   * an equality into a lucky answer, and `RefutationSpec` holds that refusal.
   *
   * An integer ties at `0`, `1` and `-1`, as a real does, and a pair at its components' ties, each
   * component a coordinate of the enumeration in its own right.
   */
  def tied(terms: Vector[Term], grid: Vector[Map[String, Model.Value]]): Vector[Map[String, Model.Value]] = {
    val tying = ties(terms)
    val count = combinations(tying).min(grid.length / 3L).toInt

    if (tying.isEmpty || count == 0) grid
    else
      grid.zipWithIndex.map { case (point, index) =>
        val step = index - (grid.length - count)
        if (step < 0) point else point ++ tie(tying, step)
      }
  }

  /**
   * The near points past the first `points`, carrying on the enumeration of ties where [[tied]]
   * stopped it.
   *
   * [[tied]] spends a third of the first points on ties, so a claim in three variables meets all
   * twenty-seven combinations and a claim in five meets 33 of its 243. A search that walks on
   * meets the rest here, each overlaid on the next near point as [[tied]] overlays them, and then
   * plain near points. Measured on 2026-12-11: `NUM_POW n m + k = n * i + j /\ k < n /\ j < n ==>
   * m = i /\ k = j` is false at `n = i = 1` and every other variable nought, a combination of
   * ties, and it was the one mutation of its family that the longer walk alone did not find.
   */
  private def beyond(
    evaluate: Evaluate,
    terms: Vector[Term],
    points: Int
  ): Iterator[Map[String, Model.Value]] = {
    val tying = ties(terms)
    val done = combinations(tying).min(points / 3L)
    sequence(evaluate, terms, points + 1, Scale.Near).zipWithIndex.map { case (point, index) =>
      val step = done + index
      if (tying.nonEmpty && step < combinations(tying)) point ++ tie(tying, step) else point
    }
  }

  /** The variables that take ties, each with the first of the digits it reads. */
  private def ties(terms: Vector[Term]): Vector[(FVar, Int)] = {
    val variables = terms.flatMap(term => Term.freeVariables(term)).distinct.sortBy(_.name).filter(v => ties(v.ty))
    variables.zip(variables.scanLeft(0)((digit, variable) => digit + places(variable.ty)))
  }

  /** Whether every component of a value of this type has a nought and a one to tie at. */
  private def ties(ty: Type): Boolean = ty match {
    case Pair(first, second) => ties(first) && ties(second)
    case other => other == Real.realType || other == naturalType || other == integerType || other == complexType
  }

  /** How many combinations of ties there are, capped where an `Int` stops. */
  private def combinations(tying: Vector[(FVar, Int)]): Long =
    (0 until tying.map { case (variable, _) => places(variable.ty) }.sum)
      .foldLeft(1L)((product, _) => (product * Radix).min(Int.MaxValue))

  /** The `step`-th combination of ties, mixed-radix with the first variable turning fastest. */
  private def tie(tying: Vector[(FVar, Int)], step: Long): Map[String, Model.Value] = {
    def at(ty: Type, digit: Int): Model.Value = ty match {
      case Pair(first, second) => Model.Couple(at(first, digit), at(second, digit + places(first)))
      case `complexType` => at(Pair(Real.realType, Real.realType), digit)
      case other =>
        val values =
          if (other == naturalType) WholeTies else if (other == integerType) SignedTies else RealTies
        values((step / math.pow(Radix.toDouble, digit.toDouble).toLong % Radix).toInt)
    }
    tying.map { case (variable, digit) => variable.name -> at(variable.ty, digit) }.toMap
  }

  /** How many values a variable takes in [[tied]]. */
  private val Radix: Int = 3

  /** A real's coordinates in [[tied]]: zero, and one on either side of it. */
  private val RealTies: Vector[Model.Value] = Vector(0.0, 1.0, -1.0).map(Model.Quantity.of(_).get)

  /** A natural's coordinates in [[tied]]: zero, where a base case lives, and the next two. */
  private val WholeTies: Vector[Model.Value] = Vector(0, 1, 2).map(n => Model.Whole(BigInt(n)))

  /** An integer's coordinates in [[tied]], which are a real's. */
  private val SignedTies: Vector[Model.Value] = Vector(0, 1, -1).map(n => Model.Signed(BigInt(n)))

  /** How far apart two indices of a sampled function sit in the sequence. */
  private val Stride: Int = 7

  /** An index, kept inside what an `Int` holds, since the sequence only needs it to differ. */
  private def within(index: BigInt): Int = (index % 1000).toInt

  /**
   * The natural number the `step`-th sample gives the variable in the `position`-th place.
   *
   * The same Kronecker sequence `Discovery.coordinate` uses, pushed into a small range of whole
   * numbers. Small on purpose: a claim about the naturals that is false is nearly always false at
   * nought, one or two, and what the sequence buys over counting up from nought is that two
   * variables in one claim do not walk in step. Counting would test `NUM_ADD m n = NUM_ADD n m` at
   * `m = n` a hundred times.
   *
   * Nought is in the range and is the first thing a reader should check for, because it is where the
   * base case of an induction lives and where half of the false claims about `num` fail.
   */
  def whole(position: Int, step: Int): BigInt = {
    val spread = (Discovery.coordinate(position, step) - Low) / (High - Low)
    BigInt((spread * Span).toInt.max(0).min(Span - 1))
  }

  /**
   * Where a search draws its numbers: the box every search began with, or three decades past it.
   *
   * [[Scale.Near]] is `[-3, 3]` for a real and `0..11` for a natural, and it is where most false
   * claims fail, at nought, one, a tie or a sign. It is also a box, and a claim false only outside
   * it survives any number of points drawn inside: `cos (min x (2 * pi)) = cos x` holds at every
   * real up to `2 * pi` and fails at seven. Measured on 2026-12-11 over a corpus of 67 false
   * mutations of the library's lemmas, six were of that kind, false at seven, ten or a hundred and
   * nowhere in the box, and no count of near points found them.
   *
   * [[Scale.Wide]] keeps the same quasi-random sequence and reads each coordinate as a decimal
   * exponent: a coordinate `v` in `[-3, 3]` becomes `sign(v) * 10^|v|` for a real, so magnitudes
   * from one to a thousand are equally likely per decade, and `floor(10^|v|)` for a natural. A
   * thousand because that is where the classification that found the six stopped looking, and
   * every one of them fails well inside it.
   *
   * **A point found far out is no more of a verdict than one found near.** Over the reals the model
   * computes in `Double` and compares within a tolerance relative to the larger magnitude, so a
   * witness at a thousand is evidence exactly as a witness at two is, and `Evaluate.exact` is still
   * the only thing that promotes a point to a refutation. The naturals are computed on `BigInt`, so
   * there a wide witness is as exact as a near one; a claim mixing them, `Power x n` with a real
   * base, is not exact and is not promoted, which is what keeps a power underflowing to zero at
   * `n = 1000` from being reported as a counterexample.
   */
  private enum Scale {
    case Near, Wide
  }

  /** The real the `step`-th wide sample gives the `position`-th variable. */
  private def wide(position: Int, step: Int): Double = {
    val coordinate = Discovery.coordinate(position, step)
    math.signum(coordinate) * math.pow(10.0, math.abs(coordinate))
  }

  /** The natural the `step`-th wide sample gives the `position`-th variable, from one to a thousand. */
  private def wideWhole(position: Int, step: Int): BigInt =
    BigInt(math.pow(10.0, math.abs(Discovery.coordinate(position, step))).toLong)

  /** How many different naturals [[whole]] draws from. */
  private val Span: Int = 12

  private val Low: Double = -3.0
  private val High: Double = 3.0

  /** The type the naturals are sampled at, which is a type of `theories` and not of this module. */
  private[tactics] val naturalType: Type = TyApp(Natural.TypeName, Nil)

  private val integerType: Type = TyApp(Integer.TypeName, Nil)
  private val complexType: Type = TyApp(Complex.TypeName, Nil)

  /** The type of a pair, by the types of its two components. */
  private object Pair {
    def apply(first: Type, second: Type): Type = TyApp(Product.TypeName, List(first, second))
    def unapply(ty: Type): Option[(Type, Type)] = ty match {
      case TyApp(Product.TypeName, List(first, second)) => Some((first, second))
      case _ => None
    }
  }
}
