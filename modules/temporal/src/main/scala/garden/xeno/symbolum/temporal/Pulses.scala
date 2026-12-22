package garden.xeno.symbolum.temporal

import java.time.Duration
import java.util.concurrent.{Executors, ScheduledExecutorService, TimeUnit}
import java.util.concurrent.atomic.{AtomicBoolean, AtomicInteger, AtomicReference}

import io.temporal.activity.ActivityExecutionContext
import io.temporal.client.ActivityCompletionException

/**
 * Heartbeats sent beside a search, from threads that are not running it.
 *
 * A search runs for as long as it runs and reports nothing while it does, so the thread that holds
 * it cannot send a heartbeat. These do, which gives the caller two things: a worker that dies is
 * noticed within the heartbeat timeout instead of the whole time limit, and an activity nobody
 * wants any more is noticed here.
 *
 * '''Noticing is not stopping.''' No search in `logic`, `theories` or `tactics` looks at an
 * interruption or a deadline, so an activity that was cancelled or timed out keeps its thread and
 * its slot until the question in hand returns, and the answer is then dropped by the server. What
 * is stopped is the next claim of the same request, through [[Pulse.reached]].
 *
 * A worker that is stopping keeps sending them for the question in hand, or a caller with a short
 * heartbeat timeout would give the activity to another worker while this one is finishing it. The
 * SDK's default is the opposite: it stops them and tells the activity by an exception. So the
 * stopping is told by [[stop]] instead.
 */
final class Pulses(threads: Int) extends AutoCloseable {

  private val clock: ScheduledExecutorService =
    Executors.newScheduledThreadPool(threads, run => {
      val thread = new Thread(run, "symbolum-heartbeat")
      thread.setDaemon(true)
      thread
    })

  private val stopping = new AtomicBoolean

  /** Let each request finish the claim it is at, and start no other. */
  def stop(): Unit = stopping.set(true)

  /** `body`, with a heartbeat sent for `context` until it returns or throws. */
  def during[A](context: ActivityExecutionContext)(body: Pulse => A): A = {
    val pulse = new Pulse(context, stopping)
    val period = Pulses.period(context.getInfo.getHeartbeatTimeout)
    val beating = clock.scheduleWithFixedDelay(() => pulse.beat(), 0, period, TimeUnit.MILLISECONDS)
    try body(pulse)
    finally { beating.cancel(false); () }
  }

  def close(): Unit = { clock.shutdownNow(); () }
}

object Pulses {

  /**
   * How often, in milliseconds, a heartbeat is handed to the SDK for an activity whose heartbeat
   * timeout is `timeout`.
   *
   * The SDK sends one at most every four fifths of that timeout and keeps the latest of the others
   * to send then, so what keeps an activity alive is one handed over in each such stretch. A
   * quarter of the timeout gives three. A fixed second did not, and an activity with a timeout of a
   * second was timed out while it ran, which is how `WorkerSpec` found it. A timeout of zero is
   * none, and the second is then how soon a cancellation can be noticed.
   */
  private[temporal] def period(timeout: Duration): Long =
    if (timeout.isZero) 1000 else (timeout.toMillis / 4).max(1).min(1000)
}

/** One activity's heartbeats: how many claims are answered, and whether the activity is over. */
final class Pulse private[temporal] (context: ActivityExecutionContext, stopping: AtomicBoolean) {

  private val answered = new AtomicInteger
  private val ended = new AtomicReference[Option[ActivityCompletionException]](None)

  /** `count` claims are answered, and another starts unless the activity is over or the worker is stopping. */
  def reached(count: Int): Unit = {
    answered.set(count)
    ended.get.foreach(over => throw over)
    if (stopping.get) throw Fault.Stopping.failure(s"the worker is stopping, with $count of the claims answered")
  }

  /** What the clock calls. The SDK answers a cancelled or expired activity by throwing. */
  private[temporal] def beat(): Unit =
    if (ended.get.isEmpty)
      try context.heartbeat(answered.get)
      catch { case over: ActivityCompletionException => ended.set(Some(over)) }
}
