package garden.xeno.symbolum.logic

import java.lang.ref.WeakReference
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.{ConcurrentHashMap, CyclicBarrier, TimeUnit}

import scala.concurrent.ExecutionContext.Implicits.global
import scala.concurrent.duration.DurationInt
import scala.concurrent.{Await, Future, blocking}

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*

/**
 * The table of leaves alone, on what `Conv.refl` cannot show through one shared table: two threads at
 * one atom, an entry whose theorem is gone, and what is left after a collection.
 *
 * That a proof keeps its price is asked in `ConvSpec`, of the table everybody uses.
 */
class LeavesSpec extends AnyFlatSpec with Matchers {

  private def atom(name: String): Term = Term.variable(name, Type.Bool)

  /**
   * The map under a table, holding the first four insertions two by two: each of two threads has then
   * looked its atom up, found nothing, and has a theorem of its own in hand.
   */
  private final class Meeting extends ConcurrentHashMap[Term, AnyRef] {
    private val inside = new CyclicBarrier(2)
    val arrived = new AtomicInteger

    override def putIfAbsent(atom: Term, leaf: AnyRef): AnyRef = {
      if (arrived.getAndIncrement() < 4) inside.await(1, TimeUnit.MINUTES)
      super.putIfAbsent(atom, leaf)
    }
  }

  "Two threads at one atom" should "be handed one theorem, also where the entry has lost the one it had" in {
    // The first version started two threads together at each of 4000 atoms and left the meeting to
    // chance, and with the losing one told to keep its own theorem it stayed green (2026-12-25): they
    // never met. This one was seen red under that change the same day. The map is put in by
    // reflection, so that the table has no opening made for a test.
    val leaves = new Leaves
    val meeting = new Meeting
    val table = classOf[Leaves].getDeclaredField("table")
    table.setAccessible(true)
    table.set(leaves, meeting)
    def both(one: Term): Vector[Kernel.Thm] =
      Await.result(Future.sequence(Vector.fill(2)(Future(blocking(leaves(one))))), 2.minutes)

    val one = atom("asked by both")
    val fresh = both(one)
    meeting.arrived.get shouldBe 2
    (fresh.head eq fresh.last) shouldBe true
    // It is what the table answers afterwards, so neither was left with a leaf nobody else is given.
    (leaves(one) eq fresh.head) shouldBe true

    // The state between the collector's clearing an entry and a request's finding it on the queue.
    leaves.entry(one).foreach(_.clear())
    val again = both(one)
    meeting.arrived.get shouldBe 4
    (again.head eq again.last) shouldBe true
    (leaves(one) eq again.head) shouldBe true
    (again.head eq fresh.head) shouldBe false
  }

  "An entry dropped late" should "not take with it the one that replaced it" in {
    val leaves = new Leaves
    val one = atom("replaced")
    // Held to the end, so that what clears and queues its entry is this test and not the collector.
    val first = leaves(one)
    val old = leaves.entry(one).getOrElse(fail("the first request left no entry"))
    old.clear()
    val current = leaves(one)
    leaves.entry(one).exists(_ eq old) shouldBe false

    // The queue hands the old entry over only now, after the new one took its place.
    old.enqueue() shouldBe true
    (leaves(one) eq current) shouldBe true
    (current eq first) shouldBe false
  }

  "A leaf nobody holds" should "be collected with its entry and its atom, so the table does not grow with the atoms met" in {
    val leaves = new Leaves
    val kept = atom("held throughout")
    val held = leaves(kept)
    val gone = new WeakReference(atom("let go"))
    Option(gone.get()).foreach(leaves(_))
    (0 until 20000).foreach(i => leaves(atom(s"let go $i")))

    // The collector is asked and not commanded, and it queues what it cleared when it gets to it. Each
    // look is a request, which is what drops entries.
    val left = Iterator.continually {
      System.gc()
      Thread.sleep(50)
      leaves(kept)
      (leaves.size, Option(gone.get()).isDefined)
    }.take(200).find(_ == (1, false))

    left shouldBe Some((1, false))
    (leaves(kept) eq held) shouldBe true
  }
}
