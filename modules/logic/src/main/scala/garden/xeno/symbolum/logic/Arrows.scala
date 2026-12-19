package garden.xeno.symbolum.logic

/**
 * How the steps that build a chain of developments are run: each one as written, or answered with
 * what it gave before.
 *
 * `Located.theory` is the one site every development of the standard chain is built through, so it
 * is also the one place where somebody holding a chain already built can decide that a step need not
 * run again. This is that seam. [[Arrows.direct]] is the only instance this module has and the one
 * every caller gets without asking; the other lives in the `warm` module, which keeps a chain in one
 * JVM and replays it after an edit.
 *
 * It decides nothing about truth. A step answered from memory answers with theorems the kernel made,
 * and an instance that answered with the wrong step's would give a development facts under names that
 * are not theirs, never a false theorem.
 */
trait Arrows {

  /** The outcome of `built`, the step in which `owner` builds its development. */
  def run[A](owner: AnyRef)(built: => Either[LogicError, A]): Either[LogicError, A]
}

object Arrows {

  /** Every step run as written. */
  given direct: Arrows with {
    def run[A](owner: AnyRef)(built: => Either[LogicError, A]): Either[LogicError, A] = built
  }
}
