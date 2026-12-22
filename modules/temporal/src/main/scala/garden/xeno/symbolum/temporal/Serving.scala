package garden.xeno.symbolum.temporal

import java.time.Duration
import java.util.concurrent.TimeUnit

import io.temporal.client.WorkflowClient
import io.temporal.worker.{WorkerFactory, WorkerOptions}

/** A worker polling one task queue for [[Questions]], over a prover that is already built. */
final class Serving private (factory: WorkerFactory, pulses: Pulses) {

  /**
   * Take no more work, and let the questions in hand finish for up to `bound`.
   *
   * It returns as soon as none is left, and says whether that happened. What is still running at
   * the bound is not stopped, because nothing can stop it: the process has to exit, and the server
   * gives the activity to another worker when its heartbeats cease.
   */
  def drain(bound: Duration): Boolean = {
    pulses.stop()
    factory.shutdown()
    factory.awaitTermination(bound.toMillis, TimeUnit.MILLISECONDS)
    val finished = factory.isTerminated
    pulses.close()
    finished
  }
}

object Serving {

  // Heartbeats go on while the worker drains, for the reason [[Pulses]] gives. The SDK marks the
  // setting experimental; without it an answer that a stopping worker is about to give is lost to
  // every caller whose heartbeat timeout is shorter than the draining.
  private def options(slots: Int): WorkerOptions =
    WorkerOptions.newBuilder()
      .setMaxConcurrentActivityExecutionSize(slots)
      .setAllowActivityHeartbeatDuringShutdown(true)
      .build()

  /**
   * Build the prover, and only then a worker.
   *
   * The order is the readiness: a worker that does not exist polls nothing, so a task that arrives
   * while the chain is being built waits on the server, where another worker can take it. A build
   * that fails throws from here and no worker is ever made.
   *
   * @param slots
   *   how many questions run at once. Each holds one thread for as long as its search runs, wanted
   *   or not, so this bounds the processors the worker uses, and a task beyond it stays on the
   *   server
   */
  def start(client: WorkflowClient, queue: String, slots: Int)(build: => Prover): Serving = {
    val prover = build
    val pulses = new Pulses(slots)
    val factory = WorkerFactory.newInstance(client)
    factory
      .newWorker(queue, options(slots))
      .registerActivitiesImplementations(new Answering(prover, pulses))
    factory.start()
    new Serving(factory, pulses)
  }
}
