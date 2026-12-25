package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.Expr
import garden.xeno.symbolum.kernel.{Kernel, Term}
import garden.xeno.symbolum.logic.{DoesNotFollow, LogicError}

/**
 * Why a tactic refused, and why the surface above them could not show something.
 *
 * A third error type, above the kernel's and the logic's, for the same reason there were two: each
 * layer fails in its own way and a caller wants to know which layer spoke. What is new here is
 * [[OutsideFragment]], which is not a failure of anything: it is the honest answer when an
 * expression mentions something the theory has no constant for.
 *
 * [[Remedy]] maps every case below to what a caller can do about it, as a total match, so a case
 * added here without a next step named stops compiling rather than reaching a session unusable.
 */
sealed trait TacticError {

  /**
   * The refusal as a sentence, with every term in it written by `show`, as `LogicError.render` is
   * and for its reason: the caller holding a theory knows the reader's notation and this does not.
   */
  def render(show: Term => String): String

  /** The same sentence for a caller with no theory to hand, in the kernel's own printing. */
  final def message: String = render(_.toString)
}

/**
 * The expression cannot be stated in the theory of the reals as it stands.
 *
 * Not a defect and not a refusal to try: the theory has `+`, `*`, `-`, the order and the numerals,
 * and nothing else. A cosine, a logarithm or a division is outside what any of these tactics can
 * say anything about, and saying so is more useful than failing later for an obscure reason.
 */
final case class OutsideFragment(expression: Expr, reason: String) extends TacticError {
  def render(show: Term => String): String = s"$expression is outside the fragment: $reason"
}

/**
 * The computer algebra system proposed an answer and the kernel would not certify it.
 *
 * This is the case the whole arrangement exists for. It means one of two things, and the message
 * cannot tell them apart: either the oracle is wrong, or the certifying tactic is not strong enough
 * to see that it is right. Both are honest outcomes and neither produces a theorem.
 */
final case class NotCertified(claim: String, reason: LogicError) extends TacticError {
  def render(show: Term => String): String = s"could not certify $claim: ${reason.render(show)}"
}

/**
 * Sayable, inside the fragment, and too expensive to attempt.
 *
 * Not a refusal by the theory and not a defect. The cost of a certification tracks the numerals in
 * it, and since 2026-09-04 it tracks how many digits they have rather than how large they are: RING
 * collects coefficients instead of expanding them, so what is paid for is the binary arithmetic on
 * the coefficient. Measured warm that day, a product of two numerals costs 7 ms at three digits and
 * 688 ms at twelve.
 *
 * So a caller with a deadline declines rather than starting. [[Oracle.NumeralBudget]] is where the
 * line is and why it is there; the certification itself has no budget, because deciding what is
 * worth waiting for belongs to whoever is waiting.
 */
final case class BeyondBudget(claim: String, largest: BigInt) extends TacticError {
  def render(show: Term => String): String =
    s"$claim carries the numeral $largest, whose arithmetic costs more than a caller should wait for"
}

/**
 * A term cannot be shown to a person as text that reads back as the same term.
 *
 * The odd one out in this file, because it is not a refusal to prove anything: the mathematics was
 * settled and the printing is what failed. It is here rather than in the logic because the round
 * trip is a property of a theory's notation against that theory's reader, and [[Readback]], which
 * is what raises it, is the surface a session drives.
 *
 * `readBack` is the term the text came back as, or nothing when the text did not read at all. Both
 * are defects in this repository rather than in what the caller asked, and `Remedy` says so.
 */
final case class NotLegible(term: Term, readBack: Option[Term]) extends TacticError {
  def render(show: Term => String): String = readBack match {
    case Some(other) => s"${show(term)} prints as text that reads back as ${show(other)}"
    case None => s"${show(term)} prints as text that does not read back at all"
  }
}

/**
 * The goal is provable, and only at a price no procedure here will pay on a caller's behalf.
 *
 * Raised by [[Prove]] when RING and LINARITH have both refused an equation and `Field` proves it by
 * cancelling a denominator, which costs `~(d = 0)` for each one. The theorem `Field` produced is
 * deliberately thrown away and only its hypotheses are kept: a dispatcher whose callers read a
 * `Right` as "proved" would be handing them a conditional theorem under an unconditional name, and
 * a hypothesis nobody looks at is a hypothesis that is not there. What a caller can act on is the
 * price, so the price is what comes back and the theorem is fetched from `Field` by whoever wants
 * it, where the sequent shows what it rests on.
 *
 * `conditions` is `Field.conditions` of that theorem, in the order the kernel keeps them, and they
 * are carried as terms because an error carries values and the surface renders them.
 */
final case class ProvableOnlyUnder(goal: Term, conditions: Vector[Term]) extends TacticError {
  def render(show: Term => String): String =
    s"${show(goal)} is not a theorem as written; it holds where " +
      conditions.map(show).mkString(" and ")
}

/**
 * A defined constant, evaluated at the goal's arguments, has another value than the goal says:
 * `evaluated` is the theorem the table proved, `NUM_DIV 17 5 = 3`, against the goal
 * `NUM_DIV 17 5 = 4`.
 *
 * Carried as the theorem rather than as a sentence. Until 2026-11-12 `Prove` wrote the evaluated
 * equation into a `NotOfForm` description with its own signature's `show`, which was the right
 * notation and still the wrong place: the value was then text, so a caller could not read it as a
 * term, and the surface could not render it at all. The message and the remedy are unchanged word
 * for word.
 *
 * Its standing stays `Unread`, which is what the `NotOfForm` it replaces reported. That the goal
 * is false is a fact about the claim, but nothing here proves `3` differs from `4`, and reporting
 * it decided would move what `Prove` answers, which is a decision of its own and not this repair.
 */
final case class EvaluatesOtherwise(goal: Term, evaluated: Kernel.Thm) extends TacticError {
  def render(show: Term => String): String =
    s"expected ${show(evaluated.conclusion)}, which is what this evaluates to, found ${show(goal)}"
}

/**
 * An assignment of the goal's atoms that falsifies it and that no theory lemma rules out: what
 * `Lra` reports when its loop ends without a proof.
 *
 * `theory` is `Linarith`'s refusal of the assignment's comparisons, and `None` where the assignment
 * has no comparison in it and the goal fails as a propositional formula. `lemmas` is how many theory
 * lemmas were learned before this assignment came back. `faithful` says whether every atom is one
 * whose reading here is its meaning: a Boolean variable, a truth value, or a comparison of reals
 * between linear forms over variables. Only then, and only where `Linarith` decided, is the
 * goal false, and [[TacticError.standing]] answers `Decided` for exactly that case. Everywhere else
 * the assignment is about the atoms as this procedure reads them, `f x` and `f y` as two unknowns,
 * and it says nothing about the goal; the message says which of the two it is.
 *
 * **`Linarith`'s refusal is quoted only where it stopped.** Where it finished, what it finished is the
 * search for a contradiction among the comparisons, and its own sentence says that this was decided.
 * Until 2026-12-25 the message quoted it, so a true claim such as `a < b ==> x <= y ==> y <= x ==>
 * x = y`, the last three over the naturals, was refused with "this is decided rather than merely
 * unproved" and "not about the goal" in one sentence. The message says what the search read as unknowns
 * instead, which is the part a reader can use.
 */
final case class SurvivingAssignment(
  goal: Term,
  assignment: Vector[(Term, Boolean)],
  theory: Option[LogicError],
  lemmas: Int,
  faithful: Boolean
) extends TacticError {
  def render(show: Term => String): String = {
    val values = assignment.map { case (atom, value) => s"${show(atom)} := $value" }.mkString(", ")
    val learned = s"after $lemmas theory ${if (lemmas == 1) "lemma" else "lemmas"}"
    val reading =
      if (faithful && decided) "so the goal is false there"
      else "with its atoms read as independent unknowns, so this is about that reading and not about the goal"
    theory match {
      case None => s"the goal fails at $values, $learned, and no comparison of reals is among its atoms: $reading"
      case Some(reason) =>
        val why = reason match {
          case finished: DoesNotFollow => finished.misread(show).map(read => s"it read $read")
          case stopped                 => Vector(stopped.render(show))
        }
        val said = if (why.isEmpty) "" else why.mkString(" (", ", and ", ")")
        s"the goal fails at $values, $learned, and LINARITH does not refute its comparisons$said: $reading"
    }
  }

  /** Whether `Linarith`, where it was asked, decided rather than stopped. */
  def decided: Boolean = theory.forall(_.standing == LogicError.Standing.Decided)
}

/** A failure from the layer below. */
final case class FromLogic(error: LogicError) extends TacticError {
  def render(show: Term => String): String = error.render(show)
}

object TacticError {

  /** A result from the logic layer as a result of this one. */
  def lift[T](result: Either[LogicError, T]): Either[TacticError, T] =
    result.left.map(FromLogic.apply)

  /**
   * What a refusal from below is about, when this refusal is one.
   *
   * `LogicError.Standing` partitions the refusals of a decision procedure into three, and it stops
   * at that layer on purpose. [[ProvableOnlyUnder]] is a goal that IS provable, at a price;
   * [[NotLegible]] is about printing and about no claim at all. Neither is a decision, a search that
   * stopped, or a question never put, and a total classification here would mean filing them under
   * one of the three and being wrong about them for ever.
   *
   * So the answer is an `Option`, and `None` means the question did not arise rather than that the
   * answer was no, which is the discipline `Evaluate` and `Refutation` keep. The two cases that do
   * carry a `LogicError` report its standing, so a caller asking `Prove` whether something was
   * decided gets the answer it would get from `Linarith`, and cannot get it by reading one of the
   * two and forgetting the other.
   */
  def standing(error: TacticError): Option[LogicError.Standing] = error match {
    case FromLogic(reason) => Some(reason.standing)
    case NotCertified(_, reason) => Some(reason.standing)
    case EvaluatesOtherwise(_, _) => Some(LogicError.Standing.Unread)
    case refusal @ SurvivingAssignment(_, _, theory, _, faithful) =>
      if (!refusal.decided) theory.map(_.standing)
      else if (faithful) Some(LogicError.Standing.Decided)
      else Some(LogicError.Standing.Unread)
    case OutsideFragment(_, _) | BeyondBudget(_, _) | NotLegible(_, _) | ProvableOnlyUnder(_, _) =>
      None
  }

  /**
   * Whether a result decided the claim against its caller.
   *
   * `LogicError.decided` one layer out, and the predicate a negative check driven through `Prove`
   * is meant to be written with. Everything that is not a decision is false, `None` included.
   */
  def decided[T](result: Either[TacticError, T]): Boolean =
    result.left.toOption.flatMap(standing).exists(_.answersTheGoal)
}
