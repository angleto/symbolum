package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Parity over the naturals: what `NUM_MOD x 2` does under a sum and under an absolute difference.
 *
 * Not a development: it declares nothing, and `Complex` publishes what it proves before
 * [[GilbreathPascal]], which proved the three for itself until 2026-12-22 and now reads them.
 *
 * == What the statements say ==
 *
 * `NUM_PARITY_ADD`: the parity of a sum is the parity of the sum of the parities, and
 * `NUM_PARITY_XOR` is the same thing read as a proposition, a sum being odd exactly when one summand
 * is and the other is not. `NUM_PARITY_ABS`: `|a - b|`, which over the naturals is written
 * `NUM_SUB a b + NUM_SUB b a`, has the parity of `a + b`.
 */
private[theories] object Parity {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)

  /** `e` is odd. */
  private def odd(e: String): String = s"NUM_MOD ($e) 2 = 1"

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "NUM_PARITY_ABS" -> "!a:num. !b:num. NUM_MOD (NUM_SUB a b + NUM_SUB b a) 2 = NUM_MOD (a + b) 2",
    "NUM_PARITY_ADD" -> "!a:num. !b:num. NUM_MOD (a + b) 2 = NUM_MOD (NUM_MOD a 2 + NUM_MOD b 2) 2",
    "NUM_PARITY_XOR" -> s"!a:num. !b:num. (${odd("a + b")}) = ~((${odd("a")}) = (${odd("b")}))"
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "NUM_PARITY_ABS" -> (_.parityAbs),
    "NUM_PARITY_ADD" -> (_.parityAdd),
    "NUM_PARITY_XOR" -> (_.parityXor)
  )

  /** The facts [[Statements]] names, derived with `kit`. */
  def prove(kit: ComplexKit, semiring: Semiring, held: Map[String, Kernel.Thm]): R[Map[String, Kernel.Thm]] = {
    val steps = new NumberSteps(kit, semiring)
    ComplexKit.derive(Order, Statements, held)(known => new Proofs(kit, steps, known))
  }

  private final class Proofs(val kit: ComplexKit, val steps: NumberSteps, known: Map[String, Kernel.Thm]) {
    import kit.*
    import steps.*

    private val av = Term.variable("a", Numbers)
    private val bv = Term.variable("b", Numbers)

    /**
     * `|a - b|` and `a + b` have the same parity: with `lo <= hi` the first is `hi - lo` and the
     * second is `2 lo + (hi - lo)`.
     */
    def parityAbs: R[Kernel.Thm] = {
      val A = v("a"); val B = v("b")
      val V = s"NUM_SUB $A $B + NUM_SUB $B $A"
      for {
        shift <- modTwoShiftTheorem
        proved <- eitherOrder(A, B) { (lo, hi, le) =>
          val E = s"NUM_SUB $hi $lo"
          for {
            facts <- ordered(le, lo, hi)
            absolute <- numLinText(facts, s"$V = $E")
            sum <- numLinText(facts, s"$A + $B = 2 * $lo + $E")
            moved <- at(shift, s"NUM_MOD (2 * $lo + $E) 2 = NUM_MOD ($E) 2")
            goal <- prop(s"NUM_MOD ($V) 2 = NUM_MOD ($A + $B) 2")
            out <- rewriting(Seq(absolute, sum, moved), goal)(byBeta)
          } yield out
        }
        out <- gen(proved, av, bv)
      } yield out
    }

    /** The parity of a sum is that of the sum of the remainders: each summand is twice its half plus its remainder. */
    def parityAdd: R[Kernel.Thm] = {
      val A = v("a"); val B = v("b")
      val (qa, ra, qb, rb) = (s"NUM_DIV $A 2", s"NUM_MOD $A 2", s"NUM_DIV $B 2", s"NUM_MOD $B 2")
      for {
        shift <- modTwoShiftTheorem
        halfA <- at(fact("NUM_DIV_MOD"), s"2 * $qa + $ra = $A")
        halfB <- at(fact("NUM_DIV_MOD"), s"2 * $qb + $rb = $B")
        regroup <- num(s"2 * ($qa + $qb) + ($ra + $rb) = (2 * $qa + $ra) + (2 * $qb + $rb)")
        whole <- rw(halfA, regroup).flatMap(rw(halfB, _))
        moved <- at(shift, s"NUM_MOD (2 * ($qa + $qb) + ($ra + $rb)) 2 = NUM_MOD ($ra + $rb) 2")
        out <- rw(whole, moved).flatMap(gen(_, av, bv))
      } yield out
    }

    /** `goal` when `close` proves it from `NUM_MOD x 2 = 0` and from `NUM_MOD x 2 = 1`, told which of the two it has. */
    private def residue(x: String)(close: (String, Kernel.Thm) => R[Kernel.Thm]): R[Kernel.Thm] = {
      val Rx = s"NUM_MOD $x 2"
      for {
        below <- two.flatMap(t => at(fact("NUM_MOD_LT"), s"(0:num) < 2 ==> $Rx < 2").flatMap(mp(_, t)))
        split <- numLinText(Seq(below), s"$Rx = 0 \\/ $Rx = 1")
        zero <- assume(s"$Rx = 0").flatMap(close("0", _))
        one <- assume(s"$Rx = 1").flatMap(close("1", _))
        out <- rules.disjElim(split, zero, one)
      } yield out
    }

    /**
     * A sum is odd exactly when one summand is: by `NUM_PARITY_ADD` the sum has the parity of the
     * sum of the two remainders, and each of the four pairs of remainders is read off.
     */
    def parityXor: R[Kernel.Thm] = {
      val A = v("a"); val B = v("b")
      val (ra, rb) = (s"NUM_MOD $A 2", s"NUM_MOD $B 2")
      for {
        added <- at(known("NUM_PARITY_ADD"), s"NUM_MOD ($A + $B) 2 = NUM_MOD ($ra + $rb) 2")
        falseEq <- zeroOneFalse
        trueEq <- oneOneTrue
        goal <- prop(s"(${odd(s"$A + $B")}) = ~((${odd(A)}) = (${odd(B)}))")
        proved <- residue(A) { (x, atA) =>
          residue(B) { (y, atB) =>
            val (q, value) = (x.toInt + y.toInt) match { case 2 => ("1", "0"); case s => ("0", s.toString) }
            for {
              written <- numLinText(Seq(atA, atB), s"$ra + $rb = 2 * $q + $value /\\ ($value:num) < 2")
              unique <- at(fact("NUM_DIV_MOD_UNIQUE"),
                s"$ra + $rb = 2 * $q + $value /\\ ($value:num) < 2 ==> $q = NUM_DIV ($ra + $rb) 2 /\\ $value = NUM_MOD ($ra + $rb) 2")
              remainder <- mp(unique, written).flatMap(rules.conjElim2).flatMap(Conv.sym)
              sumValue <- trans(added, remainder)
              out <- rewriting(Seq(sumValue, atA, atB, falseEq, trueEq), goal)(tauto(Seq.empty, _))
            } yield out
          }
        }
        out <- gen(proved, av, bv)
      } yield out
    }
  }
}
