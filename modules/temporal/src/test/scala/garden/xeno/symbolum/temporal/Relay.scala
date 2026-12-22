package garden.xeno.symbolum.temporal

import java.time.Duration
import java.util.concurrent.ConcurrentLinkedQueue

import scala.jdk.CollectionConverters.*
import scala.util.Try

import com.fasterxml.jackson.databind.{JsonNode, ObjectMapper}
import io.temporal.activity.ActivityOptions
import io.temporal.client.{WorkflowFailedException, WorkflowOptions}
import io.temporal.common.RetryOptions
import io.temporal.failure.{ActivityFailure, TemporalFailure}
import io.temporal.testing.{TestEnvironmentOptions, TestWorkflowEnvironment}
import io.temporal.workflow.{Workflow, WorkflowInterface, WorkflowMethod}

/** The limits a caller puts on one activity, in milliseconds; `heartbeat` of 0 is none. */
final case class Limits(start: Long = 60000, run: Long = 240000, heartbeat: Long = 0, attempts: Int = 1)

/**
 * A workflow that calls one activity by its name with one JSON object and returns the object that
 * comes back. By name and untyped, because that is how a workflow in another language calls it: what
 * the tests read is the message on the wire and not this module's own classes.
 */
@WorkflowInterface
trait Relay {
  @WorkflowMethod
  def call(queue: String, activity: String, request: JsonNode, start: Long, run: Long, heartbeat: Long, attempts: Int): JsonNode
}

object Relay {
  final class Implementation extends Relay {
    def call(queue: String, activity: String, request: JsonNode, start: Long, run: Long, heartbeat: Long, attempts: Int): JsonNode = {
      val options = ActivityOptions.newBuilder()
        .setTaskQueue(queue)
        .setScheduleToStartTimeout(Duration.ofMillis(start))
        .setStartToCloseTimeout(Duration.ofMillis(run))
        .setRetryOptions(RetryOptions.newBuilder().setMaximumAttempts(attempts).setInitialInterval(Duration.ofMillis(100)).build())
      if (heartbeat > 0) options.setHeartbeatTimeout(Duration.ofMillis(heartbeat))
      Workflow.newUntypedActivityStub(options.build()).execute(activity, classOf[JsonNode], request)
    }
  }
}

/**
 * Temporal's own test server, in this process and over no socket, with real time rather than skipped
 * time because the tests measure what a search does while a limit passes.
 */
final class Bench {

  val queue: String = "symbolum"

  private val json = new ObjectMapper
  private val environment: TestWorkflowEnvironment =
    TestWorkflowEnvironment.newInstance(TestEnvironmentOptions.newBuilder().setUseTimeskipping(false).build())
  environment.newWorker("callers").registerWorkflowImplementationTypes(classOf[Relay.Implementation])
  environment.start()

  private val served = new ConcurrentLinkedQueue[Serving]

  def serve(slots: Int)(build: => Prover): Serving = {
    val serving = Serving.start(environment.getWorkflowClient, queue, slots)(build)
    served.add(serving)
    serving
  }

  /** The activity's result, or the failure Temporal gives the workflow for it. */
  def call(activity: String, request: String, limits: Limits = Limits()): Either[TemporalFailure, JsonNode] = {
    val stub = environment.getWorkflowClient.newWorkflowStub(classOf[Relay], WorkflowOptions.newBuilder().setTaskQueue("callers").build())
    Try(stub.call(queue, activity, json.readTree(request), limits.start, limits.run, limits.heartbeat, limits.attempts)).toEither.left.map {
      case failed: WorkflowFailedException =>
        failed.getCause match {
          case activity: ActivityFailure => activity.getCause.asInstanceOf[TemporalFailure]
          case other => throw other
        }
      case other => throw other
    }
  }

  def ask(claims: Vector[String], limits: Limits = Limits()): Either[TemporalFailure, JsonNode] =
    call(Questions.AskClaims, json.writeValueAsString(java.util.Map.of("claims", claims.toArray)), limits)

  def check(name: String, text: String, beside: Map[String, String]): Either[TemporalFailure, JsonNode] = {
    val others = json.createObjectNode()
    beside.foreach { case (other, body) => others.put(other, body) }
    val request = json.createObjectNode().put("name", name).put("text", text)
    request.set[JsonNode]("beside", others)
    call(Questions.CheckDocument, request.toString)
  }

  /** Every worker first: one left polling a server that is gone logs a failure for each poll. */
  def close(): Unit = {
    served.asScala.foreach(_.drain(Duration.ofSeconds(1)))
    environment.close()
  }
}
