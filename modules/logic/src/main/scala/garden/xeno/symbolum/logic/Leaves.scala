package garden.xeno.symbolum.logic

import java.lang.ref.{ReferenceQueue, WeakReference}
import java.util.concurrent.ConcurrentHashMap
import scala.annotation.tailrec
import garden.xeno.symbolum.kernel.*

/**
 * One theorem `|- a = a` per atom `a`, for as long as anybody holds it.
 *
 * [[Conv.refl]] is what everybody calls, and its comment says what sharing the leaves is worth. This
 * is the table under it, a class of its own so that a test can have one that nobody else uses.
 *
 * == Why the sharing is exact ==
 *
 * `Derivation.size` counts a proof's nodes by identity, so a leaf built twice in one proof is two
 * inferences. It never is, whatever the process met before. Take two leaves for one atom in a proof
 * somebody holds, and the one built first. The proof reaches it now, so something has reached it ever
 * since it was built, and a weak reference is not cleared while that is so. It was therefore still in
 * the table when the second was asked for, and is what was answered.
 *
 * Until 2026-12-25 the table held its theorems strongly and stopped at 8192 atoms, and its comment
 * said that past the bound only the saving stopped. The price moved as well, for every proof over an
 * atom first met after that: the excluded middle cost 102 inferences more in a process that had met
 * 8192 other atoms before building it than in one that had not. A process that lives long prints such
 * a price, and a suite that shares its JVM with others may pin one.
 *
 * == What an entry costs, and when it goes ==
 *
 * The key is held strongly and the theorem weakly, which is safe in this direction and not in the
 * other: a theorem mentions its atom, so a strong theorem under a weak key would keep the key for
 * ever. When a theorem is collected its entry is dropped by the next request, whatever that asks for,
 * so the table is as large as the leaves the collector has not taken yet, and not as the atoms met.
 *
 * == Why this is not the kernel's table ==
 *
 * `Interned`, of `docs/adr/0069`, has the same shape and answers a different question. It is keyed by
 * the value it holds, so asking it for a leaf would mean building the theorem in order to look it up;
 * it takes terms only; and it is the kernel's own, so widening it for this would be a change to the
 * trusted base to save lines outside it.
 *
 * What it does not cover: a leaf built by calling `Kernel.refl` rather than `Conv.refl` is not in
 * the table, and is a node of its own wherever it is used. That is a property of the code that wrote
 * the proof and not of the process, so it moves no price from one run to the next.
 */
private[logic] final class Leaves {
  import Leaves.Leaf

  private val collected = new ReferenceQueue[Kernel.Thm]
  private val table = new ConcurrentHashMap[Term, Leaf]

  /** The leaf of `atom`: the one somebody holds, or a new one. */
  @tailrec def apply(atom: Term): Kernel.Thm = {
    dropCollected()
    Option(table.get(atom)) match {
      case Some(held) =>
        Option(held.get()) match {
          case Some(theorem) => theorem
          // Cleared and not yet dropped. This entry and no other: by the time it goes another thread
          // may have put a new one under the atom.
          case None => table.remove(atom, held); apply(atom)
        }
      case None =>
        val built = Kernel.refl(atom)
        if (Option(table.putIfAbsent(atom, new Leaf(atom, built, collected))).isEmpty) built else apply(atom)
    }
  }

  @tailrec private def dropCollected(): Unit = Option(collected.poll()) match {
    case Some(leaf: Leaf) => table.remove(leaf.atom, leaf); dropCollected()
    case Some(_) => dropCollected()
    case None => ()
  }

  /** How many atoms have an entry. */
  private[logic] def size: Int = table.size

  /** The reference an atom's entry is, so that a test can do to it what the collector does. */
  private[logic] def entry(atom: Term): Option[WeakReference[Kernel.Thm]] = Option(table.get(atom))
}

private object Leaves {

  /** An entry: the theorem as long as somebody else holds it, and the atom it is filed under. */
  private final class Leaf(val atom: Term, theorem: Kernel.Thm, collected: ReferenceQueue[Kernel.Thm])
      extends WeakReference[Kernel.Thm](theorem, collected)
}
