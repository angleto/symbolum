package garden.xeno.symbolum.temporal

import java.util.Map as JMap

import scala.jdk.CollectionConverters.*
import scala.util.control.ControlThrowable

import com.fasterxml.jackson.core.JsonProcessingException
import com.fasterxml.jackson.databind.{JsonNode, ObjectMapper}
import io.temporal.activity.{Activity, ActivityInfo, ActivityInterface, ActivityMethod}
import io.temporal.client.ActivityCompletionException
import io.temporal.failure.ApplicationFailure
import org.slf4j.LoggerFactory

/**
 * The activities, by the names a workflow in any language calls them with.
 *
 * A refusal, a claim that does not read and a document that does not check are results. What fails
 * the activity is a request of another shape, a fault of the prover and a worker that is stopping,
 * with the types of [[Fault]].
 *
 * '''A request arrives as JSON and is read here''', and not by the SDK from the method's own
 * parameter type. The SDK reads an argument before the activity runs, and what it does with one it
 * cannot read is a `DataConverterException` that Temporal retries, which with the default options is
 * for ever: measured on 2026-12-22 on `{"claim": "x"}`, a field one letter short.
 */
@ActivityInterface
trait Questions {

  /** Each claim of a [[ClaimsRequest]], answered as `Ask` answers it. */
  @ActivityMethod(name = Questions.AskClaims)
  def askClaims(request: JsonNode): ClaimsAnswer

  /** The document of a [[DocumentRequest]], answered as `Check` answers it. */
  @ActivityMethod(name = Questions.CheckDocument)
  def checkDocument(request: JsonNode): DocumentAnswer
}

object Questions {
  final val AskClaims = "SymbolumAskClaims"
  final val CheckDocument = "SymbolumCheckDocument"
}

/**
 * Why an activity failed, as the failure's `type`: what a caller branches on.
 *
 * A request that does not read is no better at the next attempt, and a search that overflows the
 * stack or meets a defect does the same on the same claim, so neither is retried. Running out of
 * memory depends on what else the process held, and a worker that is stopping leaves the queue to
 * the others, so both are.
 */
enum Fault(val name: String, val retried: Boolean) {
  case InvalidRequest extends Fault("SymbolumInvalidRequest", false)
  case Broken extends Fault("SymbolumFault", false)
  case OutOfMemory extends Fault("SymbolumOutOfMemory", true)
  case Stopping extends Fault("SymbolumWorkerStopping", true)

  /** The failure a caller sees. It carries no stack trace: the worker's log has it, by activity. */
  def failure(message: String): ApplicationFailure = {
    val failure = ApplicationFailure.newBuilder().setMessage(message).setType(name).setNonRetryable(!retried).build()
    failure.setStackTrace(Array.empty)
    failure
  }
}

/** [[Questions]] over a prover, each question run on the thread Temporal gave the activity. */
final class Answering(prover: Prover, pulses: Pulses) extends Questions {

  private val log = LoggerFactory.getLogger(classOf[Answering])

  def askClaims(request: JsonNode): ClaimsAnswer = {
    val claims = read(request, classOf[ClaimsRequest]).flatMap(asked => Option(asked.claims)).map(_.asScala.toVector)
      .filter(_.forall(present))
      .getOrElse(throw Fault.InvalidRequest.failure("the request needs `claims`, a list of texts"))
    pulses.during(Activity.getExecutionContext) { pulse =>
      val answers = claims.zipWithIndex.map { case (claim, index) =>
        // The only point at which a request that is no longer wanted stops: between two claims.
        pulse.reached(index)
        answered(s"claim $index")(Answers.claim(prover.ask(claim)))
      }
      ClaimsAnswer(answers.asJava, prover.build)
    }
  }

  def checkDocument(request: JsonNode): DocumentAnswer = {
    val asked = read(request, classOf[DocumentRequest]).filter(whole)
      .getOrElse(throw Fault.InvalidRequest.failure("the request needs `name` and `text`, and in `beside` a text for each name"))
    val beside = Option(asked.beside).getOrElse(JMap.of[String, String]()).asScala.toMap
    pulses.during(Activity.getExecutionContext) { _ =>
      answered("the document")(Answers.document(prover.check(asked.name, asked.text, beside), prover.build))
    }
  }

  /** The request, `None` for one that is absent, and a fault for one with another shape or a field nobody reads. */
  private def read[A](request: JsonNode, shape: Class[A]): Option[A] =
    try Option(request).flatMap(sent => Option(Answering.Json.treeToValue(sent, shape)))
    catch {
      case wrong: JsonProcessingException =>
        throw Fault.InvalidRequest.failure(s"the request does not read: ${wrong.getOriginalMessage}")
    }

  private def whole(request: DocumentRequest): Boolean =
    present(request.name) && present(request.text) && Option(request.beside).forall(_.asScala.values.forall(present))

  /** Jackson leaves a field that is absent, and an element written `null`, as a null reference. */
  private def present(field: String): Boolean = Option(field).isDefined

  /** `body`, with whatever it throws logged here whole and reported as a [[Fault]]. */
  private def answered[A](what: String)(body: => A): A =
    try body
    catch {
      case ended: ActivityCompletionException => throw ended
      case control: ControlThrowable => throw control
      case thrown: Throwable =>
        val info: ActivityInfo = Activity.getExecutionContext.getInfo
        log.error(
          "{} of activity {} in workflow {}, run {}, attempt {} met a fault",
          what, info.getActivityId, info.getWorkflowId, info.getWorkflowRunId, info.getAttempt, thrown
        )
        val fault = thrown match {
          case _: OutOfMemoryError => Fault.OutOfMemory
          case _ => Fault.Broken
        }
        throw fault.failure(
          s"$what met ${thrown.getClass.getSimpleName}, which says nothing about it; the worker's log has it under activity ${info.getActivityId}"
        )
    }
}

private object Answering {
  /** Refuses a field it does not know, which is Jackson's own default and how a misspelt one is found. */
  val Json: ObjectMapper = new ObjectMapper
}
