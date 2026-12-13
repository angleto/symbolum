package garden.xeno.symbolum.theories

import java.io.{ByteArrayOutputStream, PrintStream}
import java.nio.charset.StandardCharsets
import java.util.concurrent.{CountDownLatch, TimeUnit}
import java.util.concurrent.atomic.{AtomicInteger, AtomicLong}

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * What a long run says about itself, read off a register over a clock the test moves.
 *
 * Every positive case is paired with the input that would make it vacuous: a status that names a
 * unit is asserted next to the same unit one nanosecond younger than the period, which must print
 * nothing, since a register that printed everything would pass every assertion of the first kind.
 */
class ActivitySpec extends AnyFlatSpec with Matchers {

  private val second = 1000000000L
  private val period = 60 * second

  private def registerAt(start: Long): (Activity.Register, AtomicLong) = {
    val now = new AtomicLong(start)
    (new Activity.Register(() => now.get), now)
  }

  "A register" should "say nothing when nothing is open" in {
    val (register, now) = registerAt(0L)
    now.set(10 * period)
    register.status(period) shouldBe empty
  }

  it should "name a unit open longer than the period, with its age and detail, and nothing a nanosecond before" in {
    val (register, now) = registerAt(0L)
    val (young, old) = register.within("Prove", () => "x + 0 = x") {
      now.set(period - 1)
      val young = register.status(period)
      now.set(period + 14 * second)
      (young, register.status(period))
    }
    young shouldBe empty
    old should have size 1
    old.head should startWith("[symbolum 1m14s]")
    old.head should include("Prove 1m14s: x + 0 = x")
    old.head should include(Thread.currentThread.getName)
  }

  it should "name the unit a thread started with and the innermost one it is in" in {
    val (register, now) = registerAt(0L)
    val lines = register.within("Prove", () => "the goal") {
      now.set(50 * second)
      register.within("chaining", Activity.NoDetail) {
        now.set(55 * second)
        register.within("LINARITH", Activity.NoDetail) {
          now.set(70 * second)
          register.status(period)
        }
      }
    }
    lines should have size 1
    // The innermost has no detail of its own, so the outermost's is shown.
    lines.head should include("Prove 1m10s > LINARITH 15s: the goal")
    lines.head should not include "chaining"
  }

  it should "forget a unit once it ends, also when it ends by throwing" in {
    val (register, now) = registerAt(0L)
    register.within("done", Activity.NoDetail)(())
    an[IllegalStateException] should be thrownBy
      register.within("thrown", Activity.NoDetail)(throw new IllegalStateException("from the body"))
    now.set(10 * period)
    register.status(period) shouldBe empty
  }

  /** `count` outermost units of a second each, back to back. */
  private def shortUnits(register: Activity.Register, now: AtomicLong, count: Int): Unit =
    (0 until count).foreach(_ => register.within("Prove", Activity.NoDetail) { now.addAndGet(second); () })

  it should "name a run of short units by how many and since when, and nothing a nanosecond before" in {
    // What `ReachSpec` is: no unit a minute old, and a minute and a half of them.
    val (register, now) = registerAt(0L)
    shortUnits(register, now, 59)
    val (young, old) = register.within("Prove", () => "the sixtieth") {
      now.addAndGet(second - 1)
      val young = register.status(period)
      now.addAndGet(1 + 10 * second)
      (young, register.status(period))
    }
    young shouldBe empty
    old should have size 1
    old.head should startWith("[symbolum 1m10s]")
    old.head should include("59 done in 1m10s, now Prove 11s: the sixtieth")
  }

  it should "carry a run across a pause of the gap, and start a new one after a longer pause" in {
    val gap = Activity.GapSeconds * second
    def after(pause: Long): Vector[String] = {
      val (register, now) = registerAt(0L)
      shortUnits(register, now, 40)
      now.addAndGet(pause)
      register.within("Prove", Activity.NoDetail) {
        now.addAndGet(30 * second)
        register.status(period)
      }
    }
    // Across the gap the run is 40 + 5 + 30 seconds old and is named; a nanosecond longer, the
    // run began after the pause and is 30 seconds old, so nothing is said.
    after(gap).head should include("40 done in 1m15s, now Prove 30s")
    after(gap + 1) shouldBe empty
  }

  it should "restore the outer unit when an inner one ends" in {
    val (register, now) = registerAt(0L)
    val lines = register.within("outer", () => "kept") {
      register.within("inner", Activity.NoDetail)(())
      now.set(2 * period)
      register.status(period)
    }
    lines.head should include("outer 2m00s: kept")
    lines.head should not include "inner"
  }

  it should "count a batch's items and say for how long it has run" in {
    val (register, now) = registerAt(0L)
    val lines = register.batch("readings of proposals", 1323) { pass =>
      (1 to 412).foreach(_ => pass.advance())
      now.set(6 * 60 * second + 10 * second)
      register.status(period)
    }
    lines shouldBe Vector("[symbolum 6m10s] readings of proposals: 412 of 1323, 6m10s")
    now.set(10 * period)
    register.status(period) shouldBe empty
  }

  it should "not render a detail it does not print" in {
    val (register, now) = registerAt(0L)
    val rendered = new AtomicInteger
    register.within("cheap", () => { rendered.incrementAndGet(); "detail" }) {
      now.set(period - 1)
      register.status(period)
    }
    rendered.get shouldBe 0
  }

  it should "print a line for a unit whose detail throws, and leave the unit's own work alone" in {
    val (register, now) = registerAt(0L)
    val (lines, answer) = register.within("fragile", () => throw new IllegalStateException("no printer")) {
      now.set(2 * period)
      (register.status(period), 42)
    }
    answer shouldBe 42
    lines.head should include("fragile 2m00s: <the detail could not be rendered: IllegalStateException>")
  }

  it should "name the oldest busy threads and count the rest" in {
    val (register, now) = registerAt(0L)
    val busy = 6
    val entered = new CountDownLatch(busy)
    val release = new CountDownLatch(1)
    val workers = (1 to busy).map { index =>
      val worker = new Thread(() =>
        register.within(s"unit-$index", Activity.NoDetail) {
          entered.countDown()
          release.await(30, TimeUnit.SECONDS)
          ()
        }, s"worker-$index")
      worker.setDaemon(true)
      worker
    }
    // Each starts a second after the one before, so the oldest are the first four.
    workers.zipWithIndex.foreach { case (worker, index) =>
      worker.start()
      while (entered.getCount > busy - 1 - index) Thread.sleep(1)
      now.addAndGet(second)
    }
    entered.await(30, TimeUnit.SECONDS) shouldBe true
    now.set(2 * period)
    val lines = register.status(period)
    release.countDown()
    workers.foreach(_.join(30000))

    lines.filter(_.contains(": unit-")).map(_.split(": ")(1).takeWhile(_ != ' ')) shouldBe
      Vector("unit-1", "unit-2", "unit-3", "unit-4")
    lines.last should endWith(s"and ${busy - Activity.ThreadsShown} more thread(s) busy")
  }

  "A detail" should "be one line and be cut at the limit" in {
    Activity.rendered(() => "a\n  b") shouldBe "a b"
    val long = "x" * (Activity.DetailLimit + 50)
    Activity.rendered(() => long) shouldBe ("x" * Activity.DetailLimit + "...")
    Activity.rendered(() => "x" * Activity.DetailLimit) shouldBe "x" * Activity.DetailLimit
  }

  "An age" should "read in seconds, minutes and hours" in {
    Activity.age(42 * second) shouldBe "42s"
    Activity.age(370 * second) shouldBe "6m10s"
    Activity.age(3720 * second) shouldBe "1h02m"
  }

  "The period" should "be a minute unset, none at zero, and refuse what is not a whole number of seconds" in {
    Activity.periodFrom(None) shouldBe Some(Activity.DefaultSeconds * second)
    Activity.periodFrom(Some(" 5 ")) shouldBe Some(5 * second)
    Activity.periodFrom(Some("0")) shouldBe None
    an[IllegalArgumentException] should be thrownBy Activity.periodFrom(Some("-1"))
    an[IllegalArgumentException] should be thrownBy Activity.periodFrom(Some("1m"))
  }

  "The heartbeat" should "print a long unit's status on the stream it is given, and nothing for a short one" in {
    val register = new Activity.Register(() => System.nanoTime())
    val bytes = new ByteArrayOutputStream
    val out = new PrintStream(bytes, true, StandardCharsets.UTF_8)
    val beating = new Activity.Heartbeat(register, second / 5, out)
    beating.start()
    try {
      register.within("instant", Activity.NoDetail)(())
      // The long unit stays open until a line names it, or for ten seconds on a machine too busy
      // to schedule the heartbeat at all, and the assertion below says which.
      register.within("long", () => "the claim") {
        val deadline = System.nanoTime() + 10 * second
        while (!bytes.toString(StandardCharsets.UTF_8).contains("long") && System.nanoTime() < deadline)
          Thread.sleep(20)
      }
    } finally beating.interrupt()
    val printed = bytes.toString(StandardCharsets.UTF_8)
    printed should include("long")
    printed should include("the claim")
    printed should not include "instant"
  }
}
