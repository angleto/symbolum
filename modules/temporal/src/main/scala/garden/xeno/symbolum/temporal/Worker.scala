package garden.xeno.symbolum.temporal

import java.time.Duration
import java.util.concurrent.CountDownLatch

import io.temporal.client.{WorkflowClient, WorkflowClientOptions}
import io.temporal.serviceclient.WorkflowServiceStubs

import garden.xeno.symbolum.tactics.Parallel

/**
 * The worker from the command line, `bin/symbolum-worker` in the distribution:
 *
 * {{{
 *   symbolum-worker --target HOST:PORT --namespace NAME --task-queue NAME
 * }}}
 *
 * It opens no port. It connects to the Temporal server named, builds the standard chain, and only
 * then asks for work, so whether it is ready is whether the task queue has a poller. How many
 * questions run at once is `Parallel.threads`: every processor, or the system property
 * `symbolum.threads`. `docs/temporal-worker.md` is the reference and `docs/adr/0094` the decision.
 */
object Worker {

  /** How long the server has to answer at start, before the chain is built for nothing. */
  val Connecting: Duration = Duration.ofSeconds(20)

  /**
   * How long a stopping worker waits for the questions in hand. Under the thirty seconds an
   * orchestrator usually allows between asking a process to stop and killing it, so that the
   * process ends by its own exit. A question can run for longer, and is then done again elsewhere.
   */
  val Draining: Duration = Duration.ofSeconds(20)

  def main(arguments: Array[String]): Unit =
    Settings.read(arguments.toVector, sys.env) match {
      case Left(faults) =>
        (faults :+ Settings.Usage).foreach(System.err.println)
        sys.exit(2)
      case Right(settings) =>
        // The connection's threads outlive an exception of this one, so a start that failed has to
        // end the process itself or an orchestrator sees a worker that is up and polls nothing.
        try serve(settings)
        catch {
          case failed: Throwable =>
            System.err.println(s"the worker did not start: $failed")
            sys.exit(1)
        }
    }

  /** Serve until the process is asked to stop. */
  private def serve(settings: Settings): Unit = {
    val where = s"${settings.target}, namespace ${settings.namespace}, task queue ${settings.queue}"
    System.err.println(s"connecting to $where, ${if (settings.encrypted) "encrypted" else "not encrypted"}")
    val stubs = WorkflowServiceStubs.newConnectedServiceStubs(settings.connection, Connecting)
    val client = WorkflowClient.newInstance(stubs, WorkflowClientOptions.newBuilder().setNamespace(settings.namespace).build())
    System.err.println("building the standard chain; no work is taken until it is built")
    val serving = Serving.start(client, settings.queue, Parallel.threads)(Prover.standard())
    System.err.println(s"polling $where, ${Parallel.threads} questions at once")
    Runtime.getRuntime.addShutdownHook(new Thread(() => {
      val finished = serving.drain(Draining)
      System.err.println(if (finished) "stopped, nothing left running" else s"stopped with questions still running after ${Draining.toSeconds} s")
    }, "symbolum-drain"))
    new CountDownLatch(1).await()
  }
}
