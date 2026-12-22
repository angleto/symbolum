package garden.xeno.symbolum.temporal

import java.time.Duration
import java.util.Optional
import java.util.concurrent.{ConcurrentLinkedQueue, CountDownLatch, TimeUnit}

import scala.annotation.tailrec
import scala.concurrent.{Await, ExecutionContext, Future}
import scala.concurrent.duration.*
import scala.jdk.CollectionConverters.*

import io.temporal.api.enums.v1.TimeoutType
import io.temporal.failure.{ApplicationFailure, TemporalFailure, TimeoutFailure}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import garden.xeno.symbolum.tactics.{Ask, Check, Elaborate}

/**
 * What the worker does around a question: when it takes one, what it does with one that fails, and
 * what is left running when the caller stops waiting. The prover is the test's, so that a question
 * lasts exactly as long as the test holds it; what the real one answers is `AnswersSpec`.
 *
 * Seen red on 2026-12-22: the two tests on readiness with a worker made before its prover, and the one
 * on refusals and faults with a prover's fault turned into a refusal.
 */
class WorkerSpec extends AnyFlatSpec with Matchers {

  private given ExecutionContext = ExecutionContext.global

  /** A prover whose claims do what `asking` says, and that remembers what it was asked. */
  private final class Held(asking: String => Unit) extends Prover {
    val asked = new ConcurrentLinkedQueue[String]
    val answered = new ConcurrentLinkedQueue[String]
    def ask(claim: String): Ask.Answer = {
      asked.add(claim)
      asking(claim)
      answered.add(claim)
      Ask.Answer(claim, Ask.Verdict.Refused, s"refused: $claim")
    }
    def check(name: String, text: String, beside: Map[String, String]): Check.Read = {
      asking(name)
      Check.Read(Elaborate.Report(Vector.empty, Vector.empty), Vector.empty)
    }
    val build: BuildAnswer = BuildAnswer("0", Optional.empty, Vector.empty[String].asJava, "test")
  }

  /** Waits as a search runs: whatever interrupts it, until the latch opens. */
  @tailrec
  private def deaf(latch: CountDownLatch): Unit = {
    val opened = try latch.await(1, TimeUnit.MINUTES) catch { case _: InterruptedException => false }
    if (!opened) deaf(latch)
  }

  private def withBench[A](body: Bench => A): A = {
    val bench = new Bench
    try body(bench) finally bench.close()
  }

  private def timedOut(result: Either[TemporalFailure, ?]): TimeoutType = result match {
    case Left(timeout: TimeoutFailure) => timeout.getTimeoutType
    case other => fail(s"not a timeout: $other")
  }

  private def faulted(result: Either[TemporalFailure, ?]): ApplicationFailure = result match {
    case Left(failure: ApplicationFailure) => failure
    case other => fail(s"not an application failure: $other")
  }

  "A worker whose chain is not built" should "take no work, and take it once the chain is" in withBench { bench =>
    val building = new CountDownLatch(1)
    val prover = new Held(_ => ())
    val starting = Future(bench.serve(1) { deaf(building); prover })
    // Nobody took the task in the time it was given to be taken, which is the server's own word for
    // there being no worker. The same request with the chain built is what shows the wait is long
    // enough for a worker that does poll.
    timedOut(bench.ask(Vector("early"), Limits(start = 3000))) shouldBe TimeoutType.TIMEOUT_TYPE_SCHEDULE_TO_START
    prover.asked.asScala shouldBe empty
    building.countDown()
    val serving = Await.result(starting, 1.minute)
    bench.ask(Vector("later"), Limits(start = 3000)).isRight shouldBe true
    prover.asked.asScala.toVector shouldBe Vector("later")
    serving.drain(Duration.ofSeconds(10)) shouldBe true
  }

  it should "never take any when the build fails" in withBench { bench =>
    val thrown = intercept[IllegalStateException](bench.serve(1)(throw new IllegalStateException("the chain does not build")))
    thrown.getMessage shouldBe "the chain does not build"
    timedOut(bench.ask(Vector("early"), Limits(start = 2000))) shouldBe TimeoutType.TIMEOUT_TYPE_SCHEDULE_TO_START
  }

  "A refusal" should "be a result, where a fault is a failed activity with a type and no detail" in withBench { bench =>
    def deep(n: Int): Int = if (n < 0) n else 1 + deep(n + 1) + deep(n + 2)
    val prover = new Held({
      case "overflow" => deep(0); ()
      case "defect" => throw new MatchError("/a/path of the worker")
      case "memory" => throw new OutOfMemoryError("Java heap space")
      case _ => ()
    })
    val serving = bench.serve(1)(prover)

    val refused = bench.ask(Vector("refused")).fold(failure => fail(failure), identity)
    refused.get("answers").get(0).get("outcome").asText shouldBe "refused"

    val overflow = faulted(bench.ask(Vector("fine", "overflow", "never"), Limits(attempts = 3)))
    overflow.getType shouldBe Fault.Broken.name
    overflow.isNonRetryable shouldBe true
    overflow.getOriginalMessage should include("claim 1 met StackOverflowError")
    overflow.getOriginalMessage should include("activity")

    val defect = faulted(bench.ask(Vector("defect"), Limits(attempts = 3)))
    defect.getOriginalMessage should include("MatchError")
    defect.getOriginalMessage should not include "/a/path"
    // Neither was tried again, and memory was, for as long as the caller allowed.
    prover.asked.asScala.count(_ == "overflow") shouldBe 1
    prover.asked.asScala.count(_ == "defect") shouldBe 1
    prover.asked.asScala should not contain "never"
    faulted(bench.ask(Vector("memory"), Limits(attempts = 3))).getType shouldBe Fault.OutOfMemory.name
    prover.asked.asScala.count(_ == "memory") shouldBe 3

    // And the worker that met them still answers.
    bench.ask(Vector("refused")).isRight shouldBe true
    serving.drain(Duration.ofSeconds(10)) shouldBe true
  }

  "A request of another shape" should "fail the activity once, and name what is wrong" in withBench { bench =>
    val prover = new Held(_ => ())
    val serving = bench.serve(1)(prover)
    Vector("{}", """{"claims":null}""", """{"claims":["x",null]}""", """{"claim":"x"}""", """{"claims":{"a":"x"}}""", """["claims"]""", "null").foreach { request =>
      val failure = faulted(bench.call(Questions.AskClaims, request, Limits(attempts = 3)))
      withClue(request) {
        failure.getType shouldBe Fault.InvalidRequest.name
        failure.isNonRetryable shouldBe true
        failure.getOriginalMessage should include("request")
      }
    }
    Vector("""{"name":"A"}""", """{"text":"x"}""", """{"name":"A","text":"x","beside":{"B":null}}""").foreach { request =>
      faulted(bench.call(Questions.CheckDocument, request)).getType shouldBe Fault.InvalidRequest.name
    }
    bench.call(Questions.CheckDocument, """{"name":"A","text":""}""").isRight shouldBe true
    prover.asked.asScala shouldBe empty
    serving.drain(Duration.ofSeconds(10)) shouldBe true
  }

  "A question that outlives its limit" should "fail for the caller, and keep its thread and its slot until it ends" in withBench { bench =>
    val release = new CountDownLatch(1)
    val prover = new Held(claim => if (claim == "long") deaf(release))
    val serving = bench.serve(1)(prover)

    timedOut(bench.ask(Vector("long", "after"), Limits(run = 2000, heartbeat = 1000))) shouldBe TimeoutType.TIMEOUT_TYPE_START_TO_CLOSE
    // The caller has its timeout and the search has not ended, so the one slot is still taken.
    prover.answered.asScala shouldBe empty
    timedOut(bench.ask(Vector("waiting"), Limits(start = 4000))) shouldBe TimeoutType.TIMEOUT_TYPE_SCHEDULE_TO_START
    prover.asked.asScala.toVector shouldBe Vector("long")

    // When it ends the slot is free again, and the rest of the request nobody wants is not asked:
    // the heartbeats had been told the activity was over.
    release.countDown()
    bench.ask(Vector("next")).isRight shouldBe true
    prover.asked.asScala.toVector shouldBe Vector("long", "next")
    serving.drain(Duration.ofSeconds(10)) shouldBe true
  }

  it should "not be timed out by its heartbeat while it runs, since the heartbeat is sent beside it" in withBench { bench =>
    val prover = new Held(_ => Thread.sleep(6000))
    val serving = bench.serve(1)(prover)
    bench.ask(Vector("quiet"), Limits(heartbeat = 2000)).isRight shouldBe true
    serving.drain(Duration.ofSeconds(10)) shouldBe true
  }

  "Draining" should "wait for the question in hand, up to its bound and no longer" in withBench { bench =>
    val release = new CountDownLatch(1)
    val started = new CountDownLatch(1)
    val prover = new Held(_ => { started.countDown(); deaf(release) })
    val serving = bench.serve(1)(prover)
    // The heartbeat timeout is shorter than the draining: the heartbeats go on, or this would come
    // back as a timeout.
    val asking = Future(bench.ask(Vector("held", "after"), Limits(run = 20000, heartbeat = 1500)))
    started.await(30, TimeUnit.SECONDS) shouldBe true
    serving.drain(Duration.ofSeconds(4)) shouldBe false
    prover.answered.asScala shouldBe empty
    release.countDown()
    // The worker had been told to stop, so the claim after it is left for another one.
    val stopped = faulted(Await.result(asking, 1.minute))
    stopped.getType shouldBe Fault.Stopping.name
    stopped.isNonRetryable shouldBe false
    prover.asked.asScala.toVector shouldBe Vector("held")
    prover.answered.asScala.toVector shouldBe Vector("held")
  }
  it should "give the answer that was in hand, and return as soon as it is given" in withBench { bench =>
    val release = new CountDownLatch(1)
    val started = new CountDownLatch(1)
    val serving = bench.serve(1)(new Held(_ => { started.countDown(); deaf(release) }))
    val asking = Future(bench.ask(Vector("held"), Limits(run = 60000, heartbeat = 1500)))
    started.await(30, TimeUnit.SECONDS) shouldBe true
    val draining = Future(serving.drain(Duration.ofSeconds(60)))
    // Twice the heartbeat timeout, so an activity whose heartbeats had stopped would be gone.
    Thread.sleep(3000)
    release.countDown()
    Await.result(asking, 1.minute).isRight shouldBe true
    Await.result(draining, 30.seconds) shouldBe true
  }
}
