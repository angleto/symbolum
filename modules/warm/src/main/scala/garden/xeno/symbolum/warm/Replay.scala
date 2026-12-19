package garden.xeno.symbolum.warm

import garden.xeno.symbolum.logic.{Arrows, LogicError}

import java.util.concurrent.atomic.AtomicReference

import scala.util.control.ControlThrowable

/**
 * The steps of one build, named as they are met and answered by `answer`.
 *
 * Where the build has got to is held here and not passed along, because it is the chain's own
 * comprehension that calls `run` and it has nothing to pass.
 */
private abstract class Walk extends Arrows {
  private val place = new AtomicReference(Walk.Place(Vector.empty, Map.empty))

  protected def answer[A](step: Step, built: => Either[LogicError, A]): Either[LogicError, A]

  final def run[A](owner: AnyRef)(built: => Either[LogicError, A]): Either[LogicError, A] = {
    val outside = place.get
    val path = outside.under :+ Classes.unit(owner.getClass.getName)
    val step = Step(path, outside.met.getOrElse(path, 0))
    place.set(Walk.Place(path, outside.met.updated(path, step.occurrence + 1)))
    try answer(step, built)
    finally place.set(place.get.copy(under = outside.under))
  }
}

private object Walk {

  /** The developments a build is inside, and how many steps of each path it has met. */
  final case class Place(under: Vector[String], met: Map[Vector[String], Int])
}

/**
 * One step of the chain: the developments it is inside, its own last, and how many steps of that
 * path came before it. `Peano` and `Integer` each build two, so a name alone would not do.
 */
final case class Step(path: Vector[String], occurrence: Int) {
  def owner: String = path.last
  def shown: String = path.map(_.split('.').last).mkString(" > ") + (if (occurrence == 0) "" else s" (${occurrence + 1})")
}

/** What each step of a build answered, in the order the steps finished. */
final class Recording extends Walk {
  private val finished = new AtomicReference(Vector.empty[(Step, Any)])

  protected def answer[A](step: Step, built: => Either[LogicError, A]): Either[LogicError, A] = {
    val outcome = built
    outcome.foreach(value => finished.set(finished.get :+ (step -> value)))
    outcome
  }

  def kept: Vector[(Step, Any)] = finished.get
}

/**
 * A build run again after an edit: a step whose code did not change answers what it answered, until
 * the first whose code did, and from there every step runs.
 *
 * From there on and not only where the edit is read, because a step's arguments are what the steps
 * before it answered, and nothing here knows which of them it looks at.
 *
 * @param kept    what each step answered in the build replayed
 * @param changed whether the code a development runs is different from that build's
 * @param usable  whether an answer is made of classes this build uses too
 * @param last    the step to stop after, throwing [[Replay.Stopped]]; the whole chain when absent
 */
final class Replay(
  kept: Map[Step, Any],
  changed: String => Boolean,
  usable: Any => Boolean,
  last: Option[Step]
) extends Walk {
  private val progress = new AtomicReference(Replay.Progress(stale = false, 0, Vector.empty))

  /** How many steps were answered from the build replayed. */
  def reused: Int = progress.get.reused

  /** The steps that ran, in the order they finished, with their milliseconds. */
  def ran: Vector[(Step, Long)] = progress.get.ran

  protected def answer[A](step: Step, built: => Either[LogicError, A]): Either[LogicError, A] = {
    if (changed(step.owner)) progress.set(progress.get.copy(stale = true))
    kept.get(step).filter(value => !progress.get.stale && usable(value)) match {
      case Some(value) =>
        progress.set(progress.get.copy(reused = reused + 1))
        // The step is the same and so is its code, so what it answered then has the type it has now.
        Right(value.asInstanceOf[A])
      case None =>
        val started = System.nanoTime()
        val outcome = built
        progress.set(progress.get.copy(ran = ran :+ (step -> (System.nanoTime() - started) / 1000000)))
        if (outcome.isRight && last.contains(step)) throw Replay.Stopped
        outcome
    }
  }
}

object Replay {

  /** Whether a changed step has been met, how many were answered from memory, and which ran. */
  private final case class Progress(stale: Boolean, reused: Int, ran: Vector[(Step, Long)])

  /** Thrown past the rest of the chain when the last step asked for has been built. */
  object Stopped extends ControlThrowable

  /**
   * The step to stop after: the last one `edited` builds, or, when no edited unit builds a step, the
   * last whose code they change. `None` when they change no step at all.
   */
  def last(order: Vector[Step], edited: Set[String], changed: String => Boolean): Option[Step] =
    order.findLast(step => edited(step.owner)).orElse(order.findLast(step => changed(step.owner)))
}
