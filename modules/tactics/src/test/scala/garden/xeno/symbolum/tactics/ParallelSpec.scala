package garden.xeno.symbolum.tactics

import java.util.concurrent.ConcurrentHashMap
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * The map the corpus passes run their readings through: what it promises a caller that writes the
 * answers down, and what it does with an error.
 *
 * What would make these vacuous is a map that never left the caller's thread, which keeps every
 * promise below trivially; so the first test asserts that the work did run on more than one
 * thread, and finished out of order, before it asserts the order of what came back.
 */
class ParallelSpec extends AnyFlatSpec with Matchers {

  "A parallel map" should "answer in the order it was asked, whatever order the work finished in" in {
    val items = (1 to 64).toVector
    val threadsSeen = ConcurrentHashMap.newKeySet[String]()
    val finished = new java.util.concurrent.ConcurrentLinkedQueue[Int]()
    val answers = Parallel.map(items, threads = 8) { item =>
      threadsSeen.add(Thread.currentThread.getName)
      // the early items take longest, so they finish after the late ones
      Thread.sleep((65 - item).toLong)
      finished.add(item)
      item * item
    }
    answers shouldBe items.map(item => item * item)
    threadsSeen.size should be > 1
    finished.toArray.toVector should not be items
  }

  it should "rethrow an error as itself, the first in the order asked" in {
    val thrown = intercept[StackOverflowError] {
      Parallel.map((1 to 16).toVector, threads = 4) { item =>
        if (item == 5) throw new StackOverflowError("five")
        if (item == 9) throw new IllegalStateException("nine")
        item
      }
    }
    thrown.getMessage shouldBe "five"
  }

  it should "be the plain map on the caller's thread with one thread" in {
    val caller = Thread.currentThread.getName
    Parallel.map(Vector(1, 2, 3), threads = 1)(_ => Thread.currentThread.getName) shouldBe
      Vector(caller, caller, caller)
  }

  "How many at once" should "be every processor the JVM sees when nothing is set" in {
    Parallel.threadsFrom(None) shouldBe Runtime.getRuntime.availableProcessors
  }

  it should "be the number set, around whatever blanks the shell left" in {
    Parallel.threadsFrom(Some("3")) shouldBe 3
    Parallel.threadsFrom(Some(" 12 ")) shouldBe 12
  }

  it should "reach the fork as the property, exactly as `SYMBOLUM_THREADS` was set" in {
    // The fork inherits the launcher's environment, so the variable and the property the build
    // derives from it can be compared here. Vacuous when the variable is unset, which is every
    // run in CI: `tools/verify/perturb-parallel-readings.sh` sets it, and its third perturbation,
    // the build's option served from sbt's cache, is the defect this was written for.
    sys.env.get("SYMBOLUM_THREADS").foreach { set =>
      Option(System.getProperty(Parallel.ThreadsProperty)) shouldBe Some(set)
    }
  }

  it should "refuse, by the property's name, anything that is not a positive whole number" in {
    // A value read as the default instead would run on every processor and look like a fast
    // machine, or, read as one, like a slow one; so each of these has to stop the run, and say
    // which setting stopped it and what it held.
    for (text <- Vector("abc", "0", "-4", "2.5", "", "8 threads")) {
      val refused = intercept[IllegalArgumentException](Parallel.threadsFrom(Some(text)))
      refused.getMessage should include(Parallel.ThreadsProperty)
      refused.getMessage should include(s"'$text'")
    }
  }
}
