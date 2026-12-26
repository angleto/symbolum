package garden.xeno.symbolum.theories

import java.io.{ByteArrayOutputStream, PrintStream}
import java.lang.ref.WeakReference
import java.net.URLClassLoader
import java.nio.charset.StandardCharsets
import java.util.concurrent.{ConcurrentLinkedQueue, CountDownLatch, TimeUnit}
import java.util.concurrent.atomic.{AtomicInteger, AtomicLong}

import scala.jdk.CollectionConverters.*

import garden.xeno.symbolum.logic.Depth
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

  /** Whether `condition` came to hold within thirty seconds, which is a machine too busy to run a thread. */
  private def soon(condition: => Boolean): Boolean = {
    val deadline = System.nanoTime() + 30 * second
    while (!condition && System.nanoTime() < deadline) Thread.sleep(5)
    condition
  }

  it should "end when nothing is recorded, and be started again by the next unit, which gets its line" in {
    val now = new AtomicLong(0L)
    val short = second / 50
    val bytes = new ByteArrayOutputStream
    val out = new PrintStream(bytes, true, StandardCharsets.UTF_8)
    val threads = new ConcurrentLinkedQueue[Thread]
    val register = new Activity.Register(() => now.get, Some { looked =>
      val beating = new Activity.Heartbeat(looked, short, out)
      threads.add(beating)
      beating.start()
    })
    /** A unit that grows a period old and stays open until a line names it. */
    def named(what: String): Boolean = register.within(what, Activity.NoDetail) {
      now.addAndGet(short)
      soon(bytes.toString(StandardCharsets.UTF_8).contains(what))
    }

    named("before") shouldBe true
    threads should have size 1
    now.addAndGet(Activity.GapSeconds * second + 1)
    // Seen failing here on 2026-12-26 with a heartbeat that is never let go, which is what it was
    // until then: "false was not equal to true".
    soon(threads.asScala.forall(!_.isAlive)) shouldBe true

    named("after") shouldBe true
    threads should have size 2
    now.addAndGet(Activity.GapSeconds * second + 1)
    soon(threads.asScala.forall(!_.isAlive)) shouldBe true
  }

  /** A register over a clock the test moves, and how many heartbeats it has started. */
  private def counted(): (Activity.Register, AtomicLong, AtomicInteger) = {
    val now = new AtomicLong(0L)
    val started = new AtomicInteger
    (new Activity.Register(() => now.get, Some { _ => started.incrementAndGet(); () }), now, started)
  }

  "A register's heartbeat" should "stay while a unit, a batch or a run is there, and be let go a nanosecond after" in {
    val gap = Activity.GapSeconds * second
    val (register, now, started) = counted()
    register.within("unit", Activity.NoDetail) {
      now.addAndGet(100 * period)
      register.letGo() shouldBe false
    }
    // Between two units of a run: a thread that ended here would be a new one for each pause.
    now.addAndGet(gap)
    register.letGo() shouldBe false
    now.addAndGet(1)
    register.letGo() shouldBe true

    register.batch("pass", 2) { _ =>
      now.addAndGet(100 * period)
      register.letGo() shouldBe false
    }
    register.letGo() shouldBe true
    started.get shouldBe 2
  }

  it should "be started by the first unit recorded after it was let go, and by that one only" in {
    val (register, now, started) = counted()
    register.within("outer", Activity.NoDetail) {
      register.within("inner", Activity.NoDetail)(started.get shouldBe 1)
    }
    now.addAndGet(Activity.GapSeconds * second + 1)
    register.letGo() shouldBe true
    register.batch("pass", 1) { _ =>
      started.get shouldBe 2
      register.within("unit", Activity.NoDetail)(started.get shouldBe 2)
    }
  }

  it should "cost no unit when it cannot be started, and be tried again by the next one" in {
    val tried = new AtomicInteger
    // What `Thread.start` throws where the system is out of threads, twice, and then it starts.
    val register = new Activity.Register(() => 0L, Some { _ =>
      if (tried.incrementAndGet() <= 2) throw new OutOfMemoryError("unable to create native thread")
    })
    register.within("unit", Activity.NoDetail) {
      tried.get shouldBe 1
      register.batch("pass", 1)(_ => tried.get) shouldBe 2
      register.within("inner", Activity.NoDetail)(tried.get) shouldBe 3
      register.within("inner", Activity.NoDetail)(tried.get) shouldBe 3
    }
  }

  it should "print a claim as deep as one may be, which its own thread goes down" in {
    // The detail of a unit is a claim, printed by this thread and not by the one that read it. A frame
    // takes up to about 130 bytes, so this goes down a third of the stack that is stated and many
    // times the one a thread has by itself, where it was seen ending the heartbeat.
    def down(n: Int): Int = if (n == 0) 0 else 1 + down(n - 1)
    val levels = (Depth.Stack / 400).toInt
    val register = new Activity.Register(() => System.nanoTime())
    val bytes = new ByteArrayOutputStream
    val beating = new Activity.Heartbeat(register, second / 50, new PrintStream(bytes, true, StandardCharsets.UTF_8))
    beating.start()
    try register.within("deep", () => s"${down(levels)} levels") {
      soon(bytes.toString(StandardCharsets.UTF_8).contains(s"$levels levels")) shouldBe true
    } finally beating.interrupt()
  }

  it should "be started again after one that died of what it rendered" in {
    val now = new AtomicLong(0L)
    val threads = new ConcurrentLinkedQueue[Thread]
    val register = new Activity.Register(() => now.get, Some { looked =>
      val beating = new Activity.Heartbeat(looked, second / 50, new PrintStream(new ByteArrayOutputStream))
      beating.setUncaughtExceptionHandler((_, _) => ())
      threads.add(beating)
      beating.start()
    })
    register.within("deep", () => throw new StackOverflowError("a term too deep to print")) {
      now.addAndGet(second)
      soon(threads.asScala.forall(!_.isAlive)) shouldBe true
      threads should have size 1
      register.within("next", Activity.NoDetail)(threads should have size 2)
    }
    threads.asScala.foreach(_.interrupt())
  }

  /**
   * The hand-over at which a unit was left without a heartbeat, if one was in the first `handOvers`.
   *
   * One thread plays every heartbeat in turn, asking to be let go as fast as it can while one is
   * alive, and `recorders` threads open and close units over a clock on which every run is over as
   * soon as it is asked about. So each hand-over is a unit falling beside a heartbeat's end.
   *
   * A heartbeat is counted as ended after it was let go, so inside a unit the count of those started
   * is above it. With two recorders it can be equal for a moment, when the other one has found
   * nobody looking and is about to start the next, so a unit that finds it equal waits for that one
   * before it says that there is none.
   */
  private def unitAlone(recorders: Int, handOvers: Int): Option[Int] = {
    val now = new AtomicLong(0L)
    val started, ended = new AtomicInteger
    val alone = new AtomicInteger(-1)
    val step = Activity.GapSeconds * second + 1
    val register = new Activity.Register(() => now.addAndGet(step), Some { _ => started.incrementAndGet(); () })
    val deadline = System.nanoTime() + 120 * second
    def going: Boolean = ended.get < handOvers && alone.get < 0 && System.nanoTime() < deadline
    // The order matters: read the other way round, a hand-over between the two reads looks like none.
    def looked: Boolean = { val ends = ended.get; started.get > ends }

    val heartbeat = new Thread(() =>
      while (going) if (looked && register.letGo()) ended.incrementAndGet(), "every heartbeat")
    val recording = (1 to recorders).map { index =>
      new Thread(() => {
        val pauses = new scala.util.Random(index)
        while (going) {
          register.within("unit", Activity.NoDetail) {
            val seen = ended.get
            if ((1 to 50).exists { _ => Thread.onSpinWait(); !looked } && !soon(looked)) alone.compareAndSet(-1, seen)
          }
          (0 until pauses.nextInt(50)).foreach(_ => Thread.onSpinWait())
        }
      }, s"recorder $index")
    }
    val threads = heartbeat +: recording
    threads.foreach { thread => thread.setDaemon(true); thread.start() }
    threads.foreach(_.join(200000))
    if (alone.get < 0) withClue("hand-overs before the deadline: ")(ended.get should be >= handOvers)
    Some(alone.get).filter(_ >= 0)
  }

  /**
   * How many hand-overs the race is given: three times the most a wrong version was seen to need.
   *
   * Measured on 2026-12-26, on 8 cores at a load above 100, with each of two wrong versions. With the
   * end in two steps, a check that nothing is recorded and then the word that nobody is looking, one
   * recorder had a unit alone in every one of 26 runs, at hand-over 35 on average and at 306 at the
   * latest. With a unit that reads whether somebody is looking and is recorded after that, two
   * recorders had one in every one of 20 runs, at 17 on average and at 80 at the latest. The other
   * pairing of each is slower, and missed once in twenty runs of 2000 hand-overs, which is why the
   * race is run with one recorder and with two.
   */
  private val HandOvers = 1000

  it should "leave no unit without a heartbeat, however the unit falls beside the heartbeat's end" in {
    // Seen failing here on 2026-12-26 with each of the two wrong versions above: "Some(103) was not
    // equal to None" with the first, "Some(3) was not equal to None" with the second.
    unitAlone(recorders = 1, HandOvers) shouldBe None
    unitAlone(recorders = 2, HandOvers) shouldBe None
  }

  /**
   * What sbt does with a main: a loader of its own, which nobody holds once the main has returned.
   * The unit runs through the object's own register, over the JVM's clock, so this waits the gap.
   */
  "A class loader whose code recorded a unit" should "be collected once the heartbeat has ended" in {
    def recorded(): WeakReference[ClassLoader] = {
      val here = classOf[Activity.Register]
      val own = here.getName.takeWhile(_ != '$')
      val classes = here.getProtectionDomain.getCodeSource.getLocation
      val loader = new URLClassLoader(Array(classes), here.getClassLoader) {
        override def loadClass(name: String, resolve: Boolean): Class[?] =
          if (name == own || name.startsWith(own + "$")) Option(findLoadedClass(name)).getOrElse(findClass(name))
          else super.loadClass(name, resolve)
      }
      val activity = loader.loadClass(own)
      activity.getClassLoader shouldBe loader
      val unit = activity.getMethod("within", classOf[String], classOf[() => Any])
      unit.invoke(activity, "a unit of a main", () => "its result") shouldBe "its result"
      new WeakReference(loader)
    }
    val loader = recorded()
    // Seen failing here on 2026-12-26 on the code before the thread could end: "false was not equal
    // to true", after the thirty seconds.
    soon { System.gc(); Option(loader.get).isEmpty } shouldBe true
  }
}
