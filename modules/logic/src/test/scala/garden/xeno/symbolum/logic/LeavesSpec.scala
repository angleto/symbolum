package garden.xeno.symbolum.logic

import java.lang.ref.WeakReference
import java.util.concurrent.{CyclicBarrier, TimeUnit}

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

  "Two threads at one atom" should "be handed one theorem, also where the entry has lost the one it had" in {
    // Half the atoms are new to the table. The other half have an entry whose theorem is gone and which
    // nothing has dropped yet, which is the state between the collector's clearing it and a request's
    // finding it on the queue.
    val leaves = new Leaves
    val asked = Vector.tabulate(4000)(i => atom(s"asked by both $i"))
    asked.zipWithIndex.collect { case (one, i) if i % 2 == 0 => one }.foreach { one =>
      leaves(one)
      leaves.entry(one).foreach(_.clear())
    }
    val together = new CyclicBarrier(2)
    def asking: Future[Vector[Kernel.Thm]] = Future(blocking(asked.map { one =>
      together.await(1, TimeUnit.MINUTES)
      leaves(one)
    }))
    val first = asking
    val second = asking

    val (mine, theirs) = Await.result(first.zip(second), 5.minutes)
    mine.zip(theirs).count { case (one, other) => one ne other } shouldBe 0
    // And it is what the table answers afterwards, so neither thread was left with a leaf of its own.
    asked.zip(mine).count { case (one, theorem) => leaves(one) ne theorem } shouldBe 0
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
