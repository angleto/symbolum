package garden.xeno.symbolum.lean

import garden.xeno.symbolum.lean.Export.Lx
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * The expression table: one number per distinct four integers, the first time negative.
 *
 * What would make it wrong without any test of the export noticing at small sizes is the index
 * doubling: the three lemmas `ExportSpec` builds stay under the first size the index is given, so
 * a rehash that lost or duplicated an entry would surface only on the library, as nanoda refusing a
 * duplicate after half an hour. The quarter million below crosses the first size three times over.
 */
class ArenaSpec extends AnyFlatSpec with Matchers {

  "An arena" should "number each distinct expression once, densely, across every time its index doubles" in {
    val arena = new Arena
    val count = 1 << 18
    // Keys that differ in one field at a time, so that a comparison ignoring a field merges two.
    def key(i: Int): (Int, Int, Int, Int) = (i % 14, i / 3, i % 7, i)

    (0 until count).foreach { i =>
      val (k, a, b, c) = key(i)
      arena.intern(k, a, b, c) shouldBe -i - 1
    }
    arena.size shouldBe count
    (0 until count).foreach { i =>
      val (k, a, b, c) = key(i)
      arena.intern(k, a, b, c) shouldBe i
      (0 until 4).map(arena.field(i, _)) shouldBe Vector(k, a, b, c)
    }
    arena.size shouldBe count
  }

  it should "tell apart expressions that differ in any one of the four integers" in {
    val arena = new Arena
    arena.intern(5, 1, 2, 0) shouldBe -1
    arena.intern(5, 2, 1, 0) shouldBe -2
    arena.intern(6, 1, 2, 0) shouldBe -3
    arena.intern(5, 1, 2, 1) shouldBe -4
    arena.intern(5, 1, 2, 0) shouldBe 0
  }

  "The key of an expression" should "leave out what the body never writes rather than misnumber it" in {
    Export.key(Lx.Const(3, List(1, 1, 1))) shouldBe None
    Export.key(Lx.Lam(1, 2, 3, "nonsense")) shouldBe None
    Export.key(Lx.Lam(1, 2, 3, "default")) should not be Export.key(Lx.Pi(1, 2, 3, "default"))
    Export.key(Lx.Lam(1, 2, 3, "default")) should not be Export.key(Lx.Lam(1, 2, 3, "instImplicit"))
    Export.key(Lx.Const(3, Nil)) should not be Export.key(Lx.Const(3, List(0)))
  }
}
