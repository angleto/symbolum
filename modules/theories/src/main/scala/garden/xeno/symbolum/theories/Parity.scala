package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Parity and bits over the naturals: what `NUM_MOD x 2` does under a sum and under an absolute
 * difference, and what the bits below `t` say about the residue modulo `2^t`.
 *
 * Not a development: it declares nothing, and `Complex` publishes what it proves before
 * [[GilbreathPascal]], which proved the parities for itself until 2026-12-22 and now reads them, and
 * before [[Terras]], which reads the bits.
 *
 * == What the statements say ==
 *
 * `NUM_PARITY_ADD`: the parity of a sum is the parity of the sum of the parities, and
 * `NUM_PARITY_XOR` is the same thing read as a proposition, a sum being odd exactly when one summand
 * is and the other is not. `NUM_PARITY_ABS`: `|a - b|`, which over the naturals is written
 * `NUM_SUB a b + NUM_SUB b a`, has the parity of `a + b`.
 *
 * `NUM_MOD_POW_BITS`: two numbers agree modulo `2^t` exactly when their bits below `t` agree. Bit
 * `j` is the library's, `NUM_MOD (NUM_DIV y (NUM_POW 2 j)) 2 = 1`, and the statement is what lets a
 * theorem about residues modulo a power of two be read on digits and back.
 */
private[theories] object Parity {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)

  import Triangular.{agree, bit}

  /** The bits of `x` and `y` below `t` agree. `j` is bound here. */
  private def sameBits(x: String, y: String, t: String): String =
    s"!j:num. j < $t ==> ((${bit("j", x)}) = (${bit("j", y)}))"

  /** `e` is odd. */
  private def odd(e: String): String = s"NUM_MOD ($e) 2 = 1"

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "NUM_PARITY_ABS" -> "!a:num. !b:num. NUM_MOD (NUM_SUB a b + NUM_SUB b a) 2 = NUM_MOD (a + b) 2",
    "NUM_PARITY_ADD" -> "!a:num. !b:num. NUM_MOD (a + b) 2 = NUM_MOD (NUM_MOD a 2 + NUM_MOD b 2) 2",
    "NUM_PARITY_XOR" -> s"!a:num. !b:num. (${odd("a + b")}) = ~((${odd("a")}) = (${odd("b")}))",
    "NUM_MOD_POW_BITS" -> s"!t:num. !m:num. !n:num. (${agree("m", "n", "t")}) = (${sameBits("m", "n", "t")})"
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "NUM_PARITY_ABS" -> (_.parityAbs),
    "NUM_PARITY_ADD" -> (_.parityAdd),
    "NUM_PARITY_XOR" -> (_.parityXor),
    "NUM_MOD_POW_BITS" -> (_.modPowBits)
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
    private val jv = Term.variable("j", Numbers)
    private val mv = Term.variable("m", Numbers)
    private val nv = Term.variable("n", Numbers)
    private val tv = Term.variable("t", Numbers)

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

    /* ------------------------------------------------------------ bits below a power of two */

    /**
     * By induction on `t`: modulo 1 everything agrees and there is no bit to compare, and one bit
     * more is `modEqSplitTheorem` on the left and the last index of the quantifier on the right.
     */
    def modPowBits: R[Kernel.Thm] = {
      val M = v("m"); val N = v("n"); val J = v("j")
      def atBit(j: String): String = s"(${bit(j, M)}) = (${bit(j, N)})"
      for {
        body <- prop(s"!m:num. !n:num. (${agree("m", "n", "(t:num)")}) = (${sameBits("m", "n", "(t:num)")})")
        out <- induct(tv, body, Some(Term.variable("t0", Numbers)))(
          base =>
            for {
              powZero <- at(fact("NUM_POW_ZERO"), "NUM_POW 2 0 = SUC 0")
              modOne <- modOneTheorem
              residues <- prop(agree(M, N, "0")).flatMap(rewriting(Seq(powZero, modOne), _)(byBeta))
              below <- assumed(s"$J < 0")
              none <- at(fact("NUM_NOT_LT_ZERO"), s"~($J < 0)").flatMap(rules.notElim(_, below._2))
              bits <- prop(atBit(J)).flatMap(rules.falsityElim(_, none)).flatMap(rules.disch(below._1, _)).flatMap(gen(_, jv))
              out <- gen(Kernel.deductAntisym(residues, bits), mv, nv).flatMap(landsOn(_)(base))
            } yield out,
          (tt, ih, goal) => {
            val T = v(tt.name)
            for {
              residues <- at(modEqSplitTheorem, s"(${agree(M, N, s"SUC $T")}) = (${agree(M, N, T)} /\\ (${atBit(T)}))")
              here <- at(ih, s"(${agree(M, N, T)}) = (${sameBits(M, N, T)})")

              all <- assumed(sameBits(M, N, s"SUC $T"))
              below <- assumed(s"$J < $T")
              lower <- numLinText(Seq(below._2), s"$J < SUC $T")
                .flatMap(lt => at(all._2, s"$J < SUC $T ==> (${atBit(J)})").flatMap(mp(_, lt)))
                .flatMap(rules.disch(below._1, _)).flatMap(gen(_, jv))
              top <- numLinText(Seq.empty, s"$T < SUC $T").flatMap(lt => at(all._2, s"$T < SUC $T ==> (${atBit(T)})").flatMap(mp(_, lt)))
              apart <- conj(lower, top)

              both <- assumed(s"(${sameBits(M, N, T)}) /\\ (${atBit(T)})")
              parts <- split(both._2)
              within <- assumed(s"$J < SUC $T")
              either <- numLinText(Seq(within._2), s"$J = $T \\/ $J < $T")
              atTop <- assumed(s"$J = $T").flatMap(e => prop(atBit(J)).flatMap(rewriting(Seq(e._2), _)(landsOn(parts(1)))))
              under <- assumed(s"$J < $T").flatMap(lt => at(parts(0), s"$J < $T ==> (${atBit(J)})").flatMap(mp(_, lt._2)))
              together <- rules.disjElim(either, atTop, under).flatMap(rules.disch(within._1, _)).flatMap(gen(_, jv))

              bits = Kernel.deductAntisym(together, apart)
              target <- prop(s"(${agree(M, N, s"SUC $T")}) = (${sameBits(M, N, s"SUC $T")})")
              out <- tauto(Seq(residues, here, bits), target).flatMap(gen(_, mv, nv)).flatMap(landsOn(_)(goal))
            } yield out
          }
        )
      } yield out
    }
  }
}
