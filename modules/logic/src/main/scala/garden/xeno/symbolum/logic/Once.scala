package garden.xeno.symbolum.logic

import scala.util.control.NonFatal

/**
 * A build run at most once per holder, whose outcome is kept whether it succeeded or failed.
 *
 * Every standard development (`Logic.standard`, `Chain.standard`, the theories over it, the tactic
 * surface and the published documents) is built once and, when its build fails, raised rather than
 * returned, because a failure there is a defect of the definitions and not something a caller could
 * handle. They used to be written `lazy val standard = construct(...).fold(error => throw ..., identity)`,
 * and **a lazy val whose initializer throws is not memoized**: the next read runs the initializer
 * again. So a defect that breaks the chain was paid on every read, not once. Measured in
 * `TriangularSpec`, nine tests, on 2026-12-15: the control took 2m24s; a mutant breaking one proof
 * took 23m54s, because eight of the nine tests each rebuilt the whole chain (2m17s to 2m48s each)
 * to fail with the same message.
 *
 * This keeps the outcome instead of the value: the first [[get]] runs the build, and every later one
 * returns the same value or throws the same exception, without building again. A `Left` becomes an
 * `IllegalStateException` carrying `message` of it, which is the text each site used to throw; an
 * exception the build throws itself is kept too, since a derivation that throws a `MatchError` is
 * the same defect as one that returns a `Left`, and is rethrown as the same instance.
 *
 * What it does not cover. A fatal throwable (`VirtualMachineError` such as running out of memory or
 * of stack, `InterruptedException`, a control throwable) is not kept, and the next read builds again:
 * those say something about the JVM or the thread at the time and not about the definitions. Once is
 * per holder: an object pays once per JVM, so each forked test JVM pays once of its own, and a holder
 * that is a field of a class pays once per instance.
 */
final class Once[A] private (build: () => Either[Throwable, A]) {

  // A lazy val whose initializer never throws a non-fatal exception, so it is memoized whatever the
  // build did. The Scala 3 lazy val also makes concurrent first readers wait for the one build.
  private lazy val outcome: Either[Throwable, A] = build()

  /** The value built, or the failure of the one build, thrown. */
  def get: A = outcome.fold(failure => throw failure, identity)
}

object Once {

  /** `build`, run at the first [[Once.get]], failing with `message` of its `Left` from then on. */
  def apply[E, A](build: => Either[E, A])(message: E => String): Once[A] =
    new Once(() =>
      try build.left.map(error => new IllegalStateException(message(error)))
      catch { case NonFatal(thrown) => Left(thrown) }
    )
}
