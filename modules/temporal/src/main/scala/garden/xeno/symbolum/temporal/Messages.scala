package garden.xeno.symbolum.temporal

import java.util.{List as JList, Map as JMap, Optional}

import com.fasterxml.jackson.annotation.{JsonCreator, JsonProperty}
import com.fasterxml.jackson.databind.JsonNode

/*
 * What crosses the task queue, as Temporal's default converter writes it: one JSON object per
 * argument and per result, whose keys are the names below, so a workflow in any language reads it as
 * the plain object its SDK gives for JSON.
 *
 * Java's collections and `Optional` rather than Scala's, because that converter is Jackson with
 * Java's modules: with these the module needs no converter of its own, and neither does a caller.
 * An `Optional` with nothing in it is `null` on the wire. A field may be added; one is not renamed
 * or removed, because a workflow in flight replays the results it already recorded.
 */

/** Claims in the theory's notation, each answered on its own, in this order. */
final case class ClaimsRequest @JsonCreator() (@JsonProperty("claims") claims: JList[String])

/**
 * What one claim came to, as `Ask` answers it.
 *
 * @param claim
 *   the caller's own text
 * @param outcome
 *   one of [[Answers.Outcomes]]
 * @param statement
 *   the claim as the prover read it; nothing where it was not read or no report could be made
 * @param conditions
 *   what the theorem assumes, for the outcome `conditional`
 * @param inferences
 *   the length of the proof, zero where there is none
 * @param restsOn
 *   the named facts the proof went through
 * @param assumed
 *   the named axioms a development assumed about its own subject
 * @param foundational
 *   the named axioms asked of the formalism
 * @param page
 *   the page `Ask` prints, with everything the fields above leave out
 */
final case class ClaimAnswer @JsonCreator() (
  @JsonProperty("claim") claim: String,
  @JsonProperty("outcome") outcome: String,
  @JsonProperty("statement") statement: Optional[String],
  @JsonProperty("conditions") conditions: JList[String],
  @JsonProperty("inferences") inferences: Int,
  @JsonProperty("restsOn") restsOn: JList[String],
  @JsonProperty("assumed") assumed: JList[String],
  @JsonProperty("foundational") foundational: JList[String],
  @JsonProperty("page") page: String
)

/** One answer per claim, in the order asked, and the build that gave them. */
final case class ClaimsAnswer @JsonCreator() (
  @JsonProperty("answers") answers: JList[ClaimAnswer],
  @JsonProperty("build") build: BuildAnswer
)

/**
 * A proof document: its name, its text, and the texts of the documents it imports, by name.
 *
 * `beside` is what the checker command reads from the directory of the file, and may be left out.
 */
final case class DocumentRequest @JsonCreator() (
  @JsonProperty("name") name: String,
  @JsonProperty("text") text: String,
  @JsonProperty("beside") beside: JMap[String, String]
)

/**
 * A document's report.
 *
 * @param ok
 *   whether every declaration checked, everything was read and every import resolved
 * @param report
 *   the object `Check --json` prints under `report`
 * @param page
 *   the report as `Check` prints it for a person
 * @param hidden
 *   the documents of `beside` that were not read, because a published document has their name
 */
final case class DocumentAnswer @JsonCreator() (
  @JsonProperty("ok") ok: Boolean,
  @JsonProperty("report") report: JsonNode,
  @JsonProperty("page") page: String,
  @JsonProperty("hidden") hidden: JList[String],
  @JsonProperty("build") build: BuildAnswer
)

/**
 * The build that answered, read from the classes that ran.
 *
 * @param commit
 *   the commit the kernel's classes were built from, or nothing where the tree had none to name
 * @param obstacles
 *   why these classes cannot be rebuilt from that commit; empty means they can
 * @param jvm
 *   the virtual machine's vendor and version
 */
final case class BuildAnswer @JsonCreator() (
  @JsonProperty("version") version: String,
  @JsonProperty("commit") commit: Optional[String],
  @JsonProperty("obstacles") obstacles: JList[String],
  @JsonProperty("jvm") jvm: String
)
