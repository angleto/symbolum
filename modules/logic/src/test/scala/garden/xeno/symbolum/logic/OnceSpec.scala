package garden.xeno.symbolum.logic

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * A failed standard build is paid once, which is what [[Once]] is for.
 *
 * Each case counts how many times the build ran. The control writes the pattern `Once` replaced,
 * `lazy val ... fold(error => throw ..., identity)`, and asserts that it builds again on the second
 * read: without that, the count of one below could come from a harness that never reads twice, and
 * would prove nothing.
 *
 * Seen failing against the defect, 2026-12-15: with `Once`'s `lazy val outcome` turned into a
 * `def`, which is the rebuild-on-every-read the old pattern had, the three cases that read twice
 * went red at their `theSameInstanceAs` assertions ("was not the same instance as"), and the
 * control and the case that never reads stayed green.
 */
class OnceSpec extends AnyFlatSpec with Matchers {

  /** A build that counts its runs and returns `outcome`. */
  private final class Counting[A](outcome: => Either[String, A]) {
    var runs: Int = 0
    def build(): Either[String, A] = { runs += 1; outcome }
  }

  /** The pattern every standard site used before `Once`. */
  private final class LazyThrowing(counting: Counting[Int]) {
    lazy val standard: Int =
      counting.build().fold(error => throw new IllegalStateException(s"does not build: $error"), identity)
  }

  "The lazy val that throws from its initializer" should "build again on every read, which is the defect" in {
    val counting = new Counting[Int](Left("broken"))
    val holder = new LazyThrowing(counting)
    the[IllegalStateException] thrownBy holder.standard should have message "does not build: broken"
    the[IllegalStateException] thrownBy holder.standard should have message "does not build: broken"
    counting.runs shouldBe 2
  }

  "A build that fails" should "run once across two reads, and both reads throw the same message" in {
    val counting = new Counting[Int](Left("broken"))
    val once = Once(counting.build())(error => s"does not build: $error")
    val first = the[IllegalStateException] thrownBy once.get
    val second = the[IllegalStateException] thrownBy once.get
    first.getMessage shouldBe "does not build: broken"
    second.getMessage shouldBe "does not build: broken"
    (second should be theSameInstanceAs first)
    counting.runs shouldBe 1
  }

  "A build that throws" should "run once, and both reads rethrow what it threw" in {
    val counting = new Counting[Int](throw new ArithmeticException("thrown by the build"))
    val once = Once(counting.build())(error => s"does not build: $error")
    val first = the[ArithmeticException] thrownBy once.get
    val second = the[ArithmeticException] thrownBy once.get
    first.getMessage shouldBe "thrown by the build"
    (second should be theSameInstanceAs first)
    counting.runs shouldBe 1
  }

  "A build that succeeds" should "run once and hand out the same value" in {
    val counting = new Counting[Vector[Int]](Right(Vector(1, 2, 3)))
    val once = Once(counting.build())(error => s"does not build: $error")
    val first = once.get
    (once.get should be theSameInstanceAs first)
    counting.runs shouldBe 1
  }

  "Constructing one" should "not run the build" in {
    val counting = new Counting[Int](Right(1))
    val _ = Once(counting.build())(error => s"does not build: $error")
    counting.runs shouldBe 0
  }
}
