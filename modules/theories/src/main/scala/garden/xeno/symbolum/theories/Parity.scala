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
 *
 * `LUCAS_TWO` is Lucas' theorem modulo 2 in the form that reads bits: `C(k, m)` is odd exactly when
 * every bit of `m` is a bit of `k`. The quantifier over the bits is unbounded and that costs
 * nothing, since a bit past the length of `m` is off and asks for nothing.
 *
 * == What they do not say ==
 *
 * Lucas' theorem modulo a prime other than 2, `C(k, m) = C(k div p, m div p) C(k mod p, m mod p)`
 * modulo `p`, is not here. The route below does not extend to it: the four cases of the parities of
 * `k` and `m` are Pascal's rule used twice, and for `p` they would be `p^2`.
 */
private[theories] object Parity {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)

  import Triangular.{agree, bit}

  /** The bits of `x` and `y` below `t` agree. `j` is bound here. */
  private def sameBits(x: String, y: String, t: String): String =
    s"!j:num. j < $t ==> ((${bit("j", x)}) = (${bit("j", y)}))"

  /** Every bit of `m` is a bit of `k`. `j` is bound here. */
  private def bitsWithin(m: String, k: String): String = s"!j:num. (${bit("j", m)}) ==> (${bit("j", k)})"

  /** `C(k, m)` is odd. */
  private def oddChoose(k: String, m: String): String = odd(s"NUM_CHOOSE ($k) ($m)")

  /** `C(2 a, 2 b)` has the parity of `C(a, b)` and `C(2 a, 2 b + 1)` is even. */
  private def evenRow(a: String, b: String): String =
    s"((${oddChoose(s"2 * $a", s"2 * $b")}) = (${oddChoose(a, b)})) /\\ ~(${oddChoose(s"2 * $a", s"SUC (2 * $b)")})"

  /** `C(2 a + 1, 2 b)` and `C(2 a + 1, 2 b + 1)` have the parity of `C(a, b)`. */
  private def oddRow(a: String, b: String): String =
    s"((${oddChoose(s"SUC (2 * $a)", s"2 * $b")}) = (${oddChoose(a, b)})) /\\ " +
      s"((${oddChoose(s"SUC (2 * $a)", s"SUC (2 * $b)")}) = (${oddChoose(a, b)}))"

  /** `e` is odd. */
  private def odd(e: String): String = s"NUM_MOD ($e) 2 = 1"

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "NUM_PARITY_ABS" -> "!a:num. !b:num. NUM_MOD (NUM_SUB a b + NUM_SUB b a) 2 = NUM_MOD (a + b) 2",
    "NUM_PARITY_ADD" -> "!a:num. !b:num. NUM_MOD (a + b) 2 = NUM_MOD (NUM_MOD a 2 + NUM_MOD b 2) 2",
    "NUM_PARITY_XOR" -> s"!a:num. !b:num. (${odd("a + b")}) = ~((${odd("a")}) = (${odd("b")}))",
    "NUM_MOD_POW_BITS" -> s"!t:num. !m:num. !n:num. (${agree("m", "n", "t")}) = (${sameBits("m", "n", "t")})",
    "LUCAS_TWO" -> s"!k:num. !m:num. (${oddChoose("k", "m")}) = (${bitsWithin("m", "k")})"
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "NUM_PARITY_ABS" -> (_.parityAbs),
    "NUM_PARITY_ADD" -> (_.parityAdd),
    "NUM_PARITY_XOR" -> (_.parityXor),
    "NUM_MOD_POW_BITS" -> (_.modPowBits),
    "CHOOSE_PASCAL_PARITY" -> (_.pascalParity),
    "CHOOSE_ODD_ROW" -> (_.oddRowOfEven),
    "CHOOSE_EVEN_ROW" -> (_.evenRows),
    "CHOOSE_HALVES" -> (_.chooseHalves),
    "BITS_HALVES" -> (_.bitsHalves),
    "LUCAS_TWO" -> (_.lucas)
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
    private val kv = Term.variable("k", Numbers)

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

    /* ------------------------------------------------------------ binomial coefficients modulo 2 */

    /** `NUM_MOD (SUC 0) 2 = 1`, the parity of every `C(n, 0)` and of `C(0, 0)`. */
    private def unitOdd: R[Kernel.Thm] =
      for {
        lt <- numLinText(Seq.empty, "SUC 0 < 2")
        own <- at(fact("NUM_DIV_MOD_BELOW"), "SUC 0 < 2 ==> NUM_DIV (SUC 0) 2 = 0 /\\ NUM_MOD (SUC 0) 2 = SUC 0")
          .flatMap(mp(_, lt)).flatMap(rules.conjElim2)
        one <- fact("NUM_ONE_SUC").flatMap(Conv.sym)
        goal <- prop("NUM_MOD (SUC 0) 2 = 1")
        out <- rewriting(Seq(own), goal)(landsOn(one))
      } yield out

    /** `~(NUM_MOD 0 2 = 1)`. */
    private def zeroEven: R[Kernel.Thm] =
      for {
        lt <- two
        own <- at(fact("NUM_DIV_MOD_BELOW"), "(0:num) < 2 ==> NUM_DIV 0 2 = 0 /\\ NUM_MOD 0 2 = 0").flatMap(mp(_, lt)).flatMap(rules.conjElim2)
        apart <- zeroNotOne
        goal <- prop("~(NUM_MOD 0 2 = 1)")
        out <- rewriting(Seq(own), goal)(landsOn(apart))
      } yield out

    private def oddZero(n: String): R[Kernel.Thm] =
      for {
        choose <- at(fact("NUM_CHOOSE_ZERO"), s"NUM_CHOOSE ($n) 0 = SUC 0")
        unit <- unitOdd
        goal <- prop(oddChoose(n, "0"))
        out <- rewriting(Seq(choose), goal)(landsOn(unit))
      } yield out

    /** `!x. body` for `variable` as `x`, from its cases `0` and `SUC c`: an induction whose hypothesis is not used. */
    private def zeroOrSuccessor(variable: FVar, body: Term)(zero: Term => R[Kernel.Thm], successor: (String, Term) => R[Kernel.Thm]): R[Kernel.Thm] =
      induct(variable, body, Some(Term.variable("c", Numbers)))(zero, (cc, _, goal) => successor(v(cc.name), goal))

    /** `2 * SUC c = SUC (SUC (2 * c))` and `2 * 0 = 0`. */
    private def doubled(c: String): R[Kernel.Thm] = numLinText(Seq.empty, s"2 * SUC $c = SUC (SUC (2 * $c))")
    private def doubledZero: R[Kernel.Thm] = numLinText(Seq.empty, "2 * 0 = (0:num)")

    /** Pascal's rule modulo 2: `C(n + 1, k + 1)` is odd exactly when one of `C(n, k)` and `C(n, k + 1)` is. */
    def pascalParity: R[Kernel.Thm] = {
      val (n, k) = ("(a:num)", "(b:num)")
      for {
        pascal <- at(fact("NUM_CHOOSE_SUC"), s"NUM_CHOOSE (SUC $n) (SUC $k) = NUM_CHOOSE $n $k + NUM_CHOOSE $n (SUC $k)")
        parity <- at(known("NUM_PARITY_XOR"), s"(${odd(s"NUM_CHOOSE $n $k + NUM_CHOOSE $n (SUC $k)")}) = " +
          s"~((${oddChoose(n, k)}) = (${oddChoose(n, s"SUC $k")}))")
        out <- Conv.sym(pascal).flatMap(rw(_, parity)).flatMap(gen(_, av, bv))
      } yield out
    }

    private def pascalAt(n: String, k: String): R[Kernel.Thm] =
      at(known("CHOOSE_PASCAL_PARITY"), s"(${oddChoose(s"SUC ($n)", s"SUC ($k)")}) = ~((${oddChoose(n, k)}) = (${oddChoose(n, s"SUC ($k)")}))")

    /** Row `2 a + 1` from row `2 a`: each entry is the sum of two, one of which is even. */
    def oddRowOfEven: R[Kernel.Thm] = {
      val A = v("a"); val B = v("b")
      for {
        held <- assumed(s"!b:num. ${evenRow(A, "b")}")
        body <- prop(oddRow(A, B))
        out <- zeroOrSuccessor(bv, body)(
          goal =>
            for {
              nothing <- doubledZero
              row <- at(held._2, evenRow(A, "0")).flatMap(rw(nothing, _))
              edge <- oddZero(s"SUC (2 * $A)")
              small <- oddZero(A)
              here <- pascalAt(s"2 * $A", "0")
              corner <- oddZero(s"2 * $A")
              out <- rewriting(Seq(nothing), goal)(tauto(Seq(row, edge, small, here, corner), _))
            } yield out,
          (c, goal) =>
            for {
              next <- doubled(c)
              before <- at(held._2, evenRow(A, c))
              row <- at(held._2, evenRow(A, s"(SUC $c)")).flatMap(rw(next, _))
              left <- pascalAt(s"2 * $A", s"SUC (2 * $c)")
              right <- pascalAt(s"2 * $A", s"SUC (SUC (2 * $c))")
              out <- rewriting(Seq(next), goal)(tauto(Seq(before, row, left, right), _))
            } yield out
        )
        closed <- rules.disch(held._1, out).flatMap(gen(_, av))
      } yield closed
    }

    /** Row `2 a` for every `a`, by induction: row `2 a + 2` is Pascal's rule on row `2 a + 1`. */
    def evenRows: R[Kernel.Thm] = {
      val B = v("b")
      for {
        body <- prop(s"!b:num. ${evenRow("(a:num)", "b")}")
        out <- induct(av, body, Some(Term.variable("a0", Numbers)))(
          base =>
            for {
              nothing <- doubledZero
              even <- zeroEven
              empty <- fact("NUM_CHOOSE_EMPTY")
              inner <- prop(evenRow("0", B))
              proved <- zeroOrSuccessor(bv, inner)(
                goal => rewriting(Seq(nothing, empty), goal)(tauto(Seq(even), _)),
                (c, goal) => doubled(c).flatMap(next => rewriting(Seq(nothing, next, empty), goal)(tauto(Seq(even), _)))
              )
              out <- landsOn(proved)(base)
            } yield out,
          (aa, ih, goal) => {
            val A = v(aa.name)
            for {
              up <- doubled(A)
              nothing <- doubledZero
              odds <- at(known("CHOOSE_ODD_ROW"), s"(!b:num. ${evenRow(A, "b")}) ==> !b:num. ${oddRow(A, "b")}").flatMap(mp(_, ih))
              inner <- prop(evenRow(s"(SUC $A)", B))
              proved <- zeroOrSuccessor(bv, inner)(
                goal =>
                  for {
                    row <- at(odds, oddRow(A, "0")).flatMap(rw(nothing, _))
                    edge <- oddZero(s"SUC (SUC (2 * $A))")
                    small <- oddZero(s"SUC $A")
                    here <- pascalAt(s"SUC (2 * $A)", "0")
                    out <- rewriting(Seq(up, nothing), goal)(tauto(Seq(row, edge, small, here), _))
                  } yield out,
                (c, goal) =>
                  for {
                    next <- doubled(c)
                    before <- at(odds, oddRow(A, c))
                    row <- at(odds, oddRow(A, s"(SUC $c)")).flatMap(rw(next, _))
                    left <- pascalAt(s"SUC (2 * $A)", s"SUC (2 * $c)")
                    right <- pascalAt(s"SUC (2 * $A)", s"SUC (SUC (2 * $c))")
                    small <- pascalAt(A, c)
                    out <- rewriting(Seq(up, next), goal)(tauto(Seq(before, row, left, right, small), _))
                  } yield out
              )
              out <- landsOn(proved)(goal)
            } yield out
          }
        )
      } yield out
    }

    /** `x` as twice its half or one more, as `close` is told: `NUM_MOD x 2` decides which. */
    private def halved(x: String)(close: (String, Kernel.Thm, Kernel.Thm) => R[Kernel.Thm]): R[Kernel.Thm] = {
      val H = s"2 * NUM_DIV $x 2"
      residue(x) { (r, value) =>
        for {
          whole <- at(fact("NUM_DIV_MOD"), s"$H + NUM_MOD $x 2 = $x")
          written = if (r == "0") H else s"SUC ($H)"
          same <- numLinText(Seq(whole, value), s"$written = $x")
          literal <- if (r == "1") Right(value) else numLinText(Seq(value), s"~(NUM_MOD $x 2 = 1)")
          out <- close(written, same, literal)
        } yield out
      }
    }

    /** `C(k, m)` is odd exactly when the low bit of `m` is one of `k` and `C(k div 2, m div 2)` is odd. */
    def chooseHalves: R[Kernel.Thm] = {
      val K = v("k"); val M = v("m")
      val (a, b) = (s"NUM_DIV $K 2", s"NUM_DIV $M 2")
      for {
        evens <- at(known("CHOOSE_EVEN_ROW"), evenRow(s"($a)", s"($b)"))
        rowA <- nm(a).flatMap(half => rules.specPrefix(known("CHOOSE_EVEN_ROW"), List(half)))
        odds <- nm(a).flatMap(spec(known("CHOOSE_ODD_ROW"), _)).flatMap(mp(_, rowA)).flatMap(at(_, oddRow(s"($a)", s"($b)")))
        goal <- prop(s"(${oddChoose(K, M)}) = (((${odd(M)}) ==> (${odd(K)})) /\\ (${oddChoose(a, b)}))")
        proved <- halved(K) { (_, atK, oddK) =>
          halved(M) { (_, atM, oddM) =>
            for {
              rows <- conj(evens, odds).flatMap(rw(atK, _)).flatMap(rw(atM, _))
              out <- tauto(Seq(rows, oddK, oddM), goal)
            } yield out
          }
        }
        out <- gen(proved, kv, mv)
      } yield out
    }

    /** The bits of `m` are bits of `k` exactly when the low one is and those of `m div 2` are bits of `k div 2`. */
    def bitsHalves: R[Kernel.Thm] = {
      val K = v("k"); val M = v("m"); val J = v("j")
      val (a, b) = (s"NUM_DIV $K 2", s"NUM_DIV $M 2")
      def low(x: String): R[(Kernel.Thm, Kernel.Thm)] =
        for {
          both <- bitLowTheorem
          parts <- nm(x).flatMap(spec(both, _)).flatMap(split)
        } yield (parts(0), parts(1))
      for {
        lowK <- low(K); lowM <- low(M)
        upK <- at(lowK._2, s"(${bit(s"SUC $J", K)}) = (${bit(J, a)})")
        upM <- at(lowM._2, s"(${bit(s"SUC $J", M)}) = (${bit(J, b)})")
        whole <- assumed(bitsWithin(M, K))
        halves <- assumed(s"((${odd(M)}) ==> (${odd(K)})) /\\ (${bitsWithin(b, a)})")

        first <- at(whole._2, s"(${bit("0", M)}) ==> (${bit("0", K)})")
          .flatMap(h => prop(s"(${odd(M)}) ==> (${odd(K)})").flatMap(tauto(Seq(h, lowK._1, lowM._1), _)))
        others <- at(whole._2, s"(${bit(s"SUC $J", M)}) ==> (${bit(s"SUC $J", K)})")
          .flatMap(h => prop(s"(${bit(J, b)}) ==> (${bit(J, a)})").flatMap(tauto(Seq(h, upK, upM), _))).flatMap(gen(_, jv))
        apart <- conj(first, others)

        parts <- split(halves._2)
        body <- prop(s"(${bit(J, M)}) ==> (${bit(J, K)})")
        together <- zeroOrSuccessor(jv, body)(
          goal => tauto(Seq(parts(0), lowK._1, lowM._1), goal),
          (c, goal) =>
            for {
              below <- at(parts(1), s"(${bit(c, b)}) ==> (${bit(c, a)})")
              atK <- at(lowK._2, s"(${bit(s"SUC $c", K)}) = (${bit(c, a)})")
              atM <- at(lowM._2, s"(${bit(s"SUC $c", M)}) = (${bit(c, b)})")
              out <- tauto(Seq(below, atK, atM), goal)
            } yield out
        )
        out <- gen(Kernel.deductAntisym(together, apart), kv, mv)
      } yield out
    }

    /**
     * Lucas' theorem modulo 2: `CHOOSE_HALVES` and `BITS_HALVES` are one recursion, on halving both
     * arguments, so the two sides agree by induction on a bound for `k + m`, which halving lowers
     * until both are 0.
     */
    def lucas: R[Kernel.Thm] = {
      val K = v("k"); val M = v("m")
      val (a, b) = (s"NUM_DIV $K 2", s"NUM_DIV $M 2")
      def claim(k: String, m: String): String = s"(${oddChoose(k, m)}) = (${bitsWithin(m, k)})"
      for {
        body <- prop(s"!k:num. !m:num. k + m <= (n:num) ==> (${claim("k", "m")})")
        bounded <- induct(nv, body, Some(Term.variable("n0", Numbers)))(
          base =>
            for {
              held <- assumed(s"$K + $M <= 0")
              noK <- numLinText(Seq(held._2), s"$K = 0")
              noM <- numLinText(Seq(held._2), s"$M = 0")
              corner <- oddZero("0")
              same <- assumed(bit(v("j"), "0")).flatMap(h => rules.disch(h._1, h._2)).flatMap(gen(_, jv))
              goal <- prop(claim(K, M))
              proved <- rewriting(Seq(noK, noM), goal)(landsOn(Kernel.deductAntisym(corner, same)))
              out <- rules.disch(held._1, proved).flatMap(gen(_, kv, mv)).flatMap(landsOn(_)(base))
            } yield out,
          (nn, ih, goal) => {
            val N = v(nn.name)
            for {
              held <- assumed(s"$K + $M <= SUC $N")
              wholeK <- at(fact("NUM_DIV_MOD"), s"2 * ($a) + NUM_MOD $K 2 = $K")
              wholeM <- at(fact("NUM_DIV_MOD"), s"2 * ($b) + NUM_MOD $M 2 = $M")
              smaller <- numLinText(Seq(held._2, wholeK, wholeM), s"$a + $b <= $N")
              halves <- at(ih, s"$a + $b <= $N ==> (${claim(a, b)})").flatMap(mp(_, smaller))
              choose <- nm(K).flatMap(k => nm(M).flatMap(m => spec(known("CHOOSE_HALVES"), k, m)))
              bits <- nm(K).flatMap(k => nm(M).flatMap(m => spec(known("BITS_HALVES"), k, m)))
              target <- prop(claim(K, M))
              out <- tauto(Seq(halves, choose, bits), target).flatMap(rules.disch(held._1, _)).flatMap(gen(_, kv, mv)).flatMap(landsOn(_)(goal))
            } yield out
          }
        )
        all <- nm(s"$K + $M").flatMap(bound => rules.specPrefix(bounded, List(bound)))
        within <- numLinText(Seq.empty, s"$K + $M <= $K + $M")
        out <- at(all, s"$K + $M <= $K + $M ==> (${claim(K, M)})").flatMap(mp(_, within)).flatMap(gen(_, kv, mv))
      } yield out
    }
  }
}
