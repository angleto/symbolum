package garden.xeno.symbolum.temporal

import java.util.Optional

import scala.jdk.CollectionConverters.*

import com.fasterxml.jackson.databind.ObjectMapper

import garden.xeno.symbolum.tactics.{Ask, Check, Cost}
import garden.xeno.symbolum.tactics.Ask.Verdict

/** The system's answers as messages. Nothing here decides anything about a claim or a document. */
object Answers {

  /** Every word [[ClaimAnswer.outcome]] can hold. */
  val Outcomes: Vector[String] = Vector("unreadable", "refused") ++ Cost.Outcome.values.toVector.map(word)

  private val json = new ObjectMapper

  /** One claim's answer. */
  def claim(answer: Ask.Answer): ClaimAnswer = answer.verdict match {
    case Verdict.Unreadable => silent(answer, "unreadable")
    case Verdict.Refused => silent(answer, "refused")
    case Verdict.Reported(statement, conditions, report) =>
      def named(which: garden.xeno.symbolum.theories.Reach => Vector[String]) =
        report.reach.fold(Vector.empty)(which).asJava
      ClaimAnswer(
        answer.claim,
        word(report.outcome),
        Optional.of(statement),
        conditions.asJava,
        report.inferences,
        named(_.facts),
        named(_.domain),
        named(_.foundational),
        answer.page
      )
  }

  /** One document's answer. */
  def document(read: Check.Read, build: BuildAnswer): DocumentAnswer =
    DocumentAnswer(read.report.ok, json.readTree(read.report.json), read.report.render, read.hidden.asJava, build)

  private def silent(answer: Ask.Answer, outcome: String): ClaimAnswer = {
    val none = Vector.empty[String].asJava
    ClaimAnswer(answer.claim, outcome, Optional.empty, none, 0, none, none, none, answer.page)
  }

  /** The word an outcome is on the wire, written out so that renaming a case does not rename it. */
  private def word(outcome: Cost.Outcome): String = outcome match {
    case Cost.Outcome.Proved => "proved"
    case Cost.Outcome.Conditional => "conditional"
    case Cost.Outcome.Holds => "holds"
    case Cost.Outcome.Fails => "fails"
    case Cost.Outcome.Unsettled => "unsettled"
  }
}
