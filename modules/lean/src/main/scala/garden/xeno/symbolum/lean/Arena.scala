package garden.xeno.symbolum.lean

import scala.annotation.tailrec
import scala.collection.mutable

/**
 * The expressions a body writes, each once, held as four integers apiece rather than as objects.
 *
 * The export format names every expression by an index and nanoda refuses an expression written
 * under two, so whatever writes the body has to find an expression it has already written. Until
 * 2026-12-02 that was a `HashMap` from a case class to its index, and the whole library is 32.4
 * million expressions: written that way it held 8.1 GB of heap after a collection, measured with a
 * GC log, where the proof record it was translating from held 1.3 GB. Here an expression is four
 * `Int`s in fixed-size chunks, indexed by its number, and the hash index is an `Int` array of those
 * numbers, so the table is 16 bytes an expression plus 4 a slot.
 *
 * An expression is a kind and three fields, whose meaning is the caller's: the four integers are
 * compared and nothing else, so two expressions are one exactly when their four integers are.
 *
 * Numbers are dense from zero in the order of first interning. The index doubles when it is half
 * full, which is the only time an entry moves, and it is rebuilt from the fields rather than
 * copied, since a slot holds nothing but a number.
 */
private[lean] final class Arena {

  private val ChunkBits = 16
  private val ChunkSize = 1 << ChunkBits

  /** Four integers per expression, `ChunkSize` expressions a chunk; a chunk is added when full. */
  private val chunks = mutable.ArrayBuffer.empty[Array[Int]]

  /**
   * The hash index, one cell holding one array: a slot is an expression's number plus one, and
   * zero is empty. Replaced whole when it doubles.
   */
  private val index = mutable.ArrayBuffer(new Array[Int](1 << 16))

  /** How many expressions have been interned, in one cell for the reason `index` is. */
  private val count = new Array[Int](1)

  def size: Int = count(0)

  /** The four integers of expression `id`. */
  def field(id: Int, which: Int): Int = chunks(id >>> ChunkBits)((id & (ChunkSize - 1)) * 4 + which)

  /**
   * The number of the expression `(kind, a, b, c)`, interned if it is new. A new one comes back
   * negative, as `-(number) - 1`, so that a caller learns in one call both the number and whether
   * it has to write the record.
   */
  def intern(kind: Int, a: Int, b: Int, c: Int): Int = {
    val slots = index(0)
    val mask = slots.length - 1

    @tailrec
    def probe(at: Int): Int = {
      val held = slots(at)
      if (held == 0) {
        val id = count(0)
        store(id, kind, a, b, c)
        slots(at) = id + 1
        count(0) = id + 1
        if (count(0) * 2 > slots.length) grow()
        -id - 1
      } else {
        val id = held - 1
        if (field(id, 0) == kind && field(id, 1) == a && field(id, 2) == b && field(id, 3) == c) id
        else probe((at + 1) & mask)
      }
    }

    probe(hash(kind, a, b, c) & mask)
  }

  private def store(id: Int, kind: Int, a: Int, b: Int, c: Int): Unit = {
    if ((id >>> ChunkBits) == chunks.length) chunks += new Array[Int](ChunkSize * 4)
    val chunk = chunks(id >>> ChunkBits)
    val at = (id & (ChunkSize - 1)) * 4
    chunk(at) = kind
    chunk(at + 1) = a
    chunk(at + 2) = b
    chunk(at + 3) = c
  }

  private def grow(): Unit = {
    val slots = new Array[Int](index(0).length * 2)
    val mask = slots.length - 1

    @tailrec
    def place(at: Int, id: Int): Unit =
      if (slots(at) == 0) slots(at) = id + 1 else place((at + 1) & mask, id)

    (0 until count(0)).foreach { id =>
      place(hash(field(id, 0), field(id, 1), field(id, 2), field(id, 3)) & mask, id)
    }
    index(0) = slots
  }

  /** A mix of the four integers whose low bits are usable as a slot. */
  private def hash(kind: Int, a: Int, b: Int, c: Int): Int = {
    val h = scala.util.hashing.MurmurHash3.mix(
      scala.util.hashing.MurmurHash3.mix(scala.util.hashing.MurmurHash3.mix(kind, a), b),
      c
    )
    scala.util.hashing.MurmurHash3.finalizeHash(h, 4)
  }
}
