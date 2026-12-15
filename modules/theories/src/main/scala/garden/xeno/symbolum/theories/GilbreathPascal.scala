package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Gilbreath's table modulo 2 is Pascal's triangle modulo 2 run over the first row, and the map that
 * runs it is the Pascal map `D n = n XOR 2 n` of [[RuleFamily]], read along a window of the first
 * row written backwards.
 *
 * Over the same tables as [[Gilbreath]], the ones whose row `k + 1` holds the absolute differences
 * of neighbours in row `k`, and published by `Complex` beside them; it is a file of its own so that
 * what it adds is read in one place. `docs/adr/0065` has the dated record, and Mycelium note
 * 917b3939, sections 5.2 and 6.3, is the account it comes from.
 *
 * == What the statements say ==
 *
 * `GILBREATH_XOR`: an entry is odd exactly when one of the two entries above it is, because
 * `|a - b|` and `a + b` differ by twice the smaller. `GILBREATH_PASCAL` is that step iterated
 * from row 0: entry `(k, i)` has the parity of `C(k, 0) d(0, i) + ... + C(k, k) d(0, i + k)`,
 * which is `GILBREATH_EVEN` generalised from "even stays even" to the whole table modulo 2.
 * `GILBREATH_PASCAL_MAP` is the bridge to `PASCAL_MAP_BITS`: if bits `0 .. w` of `x` hold the
 * parities of positions `w .. 0` of row 0, the first row backwards, then bit `j` of the `k`-th
 * iterate of the Pascal map holds the parity of position `w - j` of row `k`, for every `k <= j`.
 *
 * == Why backwards, and why `k <= j` ==
 *
 * The two recurrences look in opposite directions: an entry of the table reads its neighbour to
 * the right, `i + 1`, and a bit of the Pascal map reads the bit below it, `j - 1`. Reversing the
 * window turns one into the other. What the reversal cannot do is supply bit `-1`: the map reads
 * nothing below bit 0, where the table reads position `w + 1`, which is outside the window. So each
 * iterate is exact on one bit fewer, and `k <= j` is exactly the triangle the window determines,
 * the entries `(k, i)` with `i + k <= w`. One step outside it the statement is false, and
 * `GilbreathPascalSpec` reads a case where it is.
 *
 * == What they do not say ==
 *
 * Nothing about the primes beyond what `GILBREATH_EVEN` already gave: every gap after the first is
 * even, so the primes' table is even from position 1 on in every row after the first, and modulo 2
 * this map sees only the first column. The factor map is the easy half of note 917b3939 section 6.3,
 * point 1; Lucas' theorem, which would read `C(k, m)` modulo 2 off the bits of `k` and `m`, is not
 * proved here.
 */
private[theories] object GilbreathPascal {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)
  private val Rows: Type = Type.fun(Numbers, Numbers)
  private val Tables: Type = Type.fun(Numbers, Rows)
  private val Steps: Type = Type.fun(Type.Bool, Type.fun(Type.Bool, Type.fun(Numbers, Numbers)))

  private val D = "(d:num->num->num)"
  private val G = "(g:bool->bool->num->num)"
  private val It = "(iterate:num->num->num)"

  /** The entry is odd. */
  private def odd(e: String): String = s"NUM_MOD ($e) 2 = 1"

  /**
   * `C(k, 0) r(i) + ... + C(k, k) r(i + k)`, row `k` of Pascal's triangle against row `r` from
   * position `i`. `k` and `i` must not mention `m`, which is bound here.
   */
  private def binomial(k: String, i: String, r: String = s"$D 0"): String =
    s"NUM_SUM (\\m:num. NUM_CHOOSE $k m * $r ($i + m)) (SUC $k)"

  /** The Pascal map's equations and its iterate, the hypothesis of the bridge. */
  private val Iterated: String = s"${RuleFamily.Pascal} /\\ ${Triangular.iteration(x => s"$G F F ($x)")}"

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "GILBREATH_XOR" -> Gilbreath.over(
      s"!k:num. !i:num. (${odd(s"$D (SUC k) i")}) = ~((${odd(s"$D k i")}) = (${odd(s"$D k (i + 1)")}))"),
    "GILBREATH_PASCAL" -> Gilbreath.over(s"!k:num. !i:num. NUM_MOD ($D k i) 2 = NUM_MOD (${binomial("k", "i")}) 2"),
    "GILBREATH_PASCAL_MAP" -> Gilbreath.over(
      s"!g:bool->bool->num->num. !iterate:num->num->num. $Iterated ==> !x:num. !w:num. " +
        s"(!i:num. !j:num. i + j = w ==> ((${RuleFamily.bit("j", "x")}) = (${odd(s"$D 0 i")}))) ==> " +
        s"(!k:num. !i:num. !j:num. i + j = w /\\ k <= j ==> ((${RuleFamily.bit("j", s"$It x k")}) = (${odd(s"$D k i")})))")
  )

  /**
   * Proved on the way and not published, each named here so that a later step reads it rather than
   * proving it again: the parity of an absolute difference and of a sum, and Pascal's rule summed
   * against a row, which holds over the naturals exactly and not only modulo 2.
   */
  private val Lemmas: Vector[(String, String)] = Vector(
    "GILBREATH_PARITY_ABS" -> "!a:num. !b:num. NUM_MOD (NUM_SUB a b + NUM_SUB b a) 2 = NUM_MOD (a + b) 2",
    "GILBREATH_PARITY_ADD" -> "!a:num. !b:num. NUM_MOD (a + b) 2 = NUM_MOD (NUM_MOD a 2 + NUM_MOD b 2) 2",
    "GILBREATH_PARITY_XOR" -> s"!a:num. !b:num. (${odd("a + b")}) = ~((${odd("a")}) = (${odd("b")}))",
    "GILBREATH_PASCAL_ROWS" -> (s"!r:num->num. !k:num. !i:num. ${binomial("(SUC k)", "i", "r")} = " +
      s"${binomial("k", "i", "r")} + ${binomial("k", "(i + 1)", "r")}")
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "GILBREATH_PARITY_ABS" -> (_.parityAbs),
    "GILBREATH_PARITY_ADD" -> (_.parityAdd),
    "GILBREATH_PARITY_XOR" -> (_.parityXor),
    "GILBREATH_PASCAL_ROWS" -> (_.pascalRows),
    "GILBREATH_XOR" -> (_.xor),
    "GILBREATH_PASCAL" -> (_.pascal),
    "GILBREATH_PASCAL_MAP" -> (_.pascalMap)
  )

  /** The facts [[Statements]] names, derived with `kit`; `held` must carry `PASCAL_MAP_BITS`. */
  def prove(kit: ComplexKit, semiring: Semiring, held: Map[String, Kernel.Thm]): R[Map[String, Kernel.Thm]] = {
    val steps = new NumberSteps(kit, semiring)
    ComplexKit.derive(Order, Statements, held)(known => new Proofs(kit, steps, known))
  }

  private final class Proofs(val kit: ComplexKit, val steps: NumberSteps, known: Map[String, Kernel.Thm]) {
    import kit.*
    import steps.*

    private val dv = Term.variable("d", Tables)
    private val rv = Term.variable("r", Rows)
    private val gv = Term.variable("g", Steps)
    private val itv = Term.variable("iterate", Tables)
    private val av = Term.variable("a", Numbers)
    private val bv = Term.variable("b", Numbers)
    private val kv = Term.variable("k", Numbers)
    private val iv = Term.variable("i", Numbers)
    private val jv = Term.variable("j", Numbers)
    private val uv = Term.variable("u", Numbers)
    private val xv = Term.variable("x", Numbers)
    private val wv = Term.variable("w", Numbers)

    /** A lemma of `Lemmas` proved earlier, checked against its text before it is spent. */
    private def lemma(name: String): R[Kernel.Thm] =
      for {
        thm <- known.get(name).toRight(MissingDefinition(name))
        text <- Lemmas.toMap.get(name).toRight(MissingDefinition(name))
        expected <- prop(text)
        out <- if (thm.conclusion == expected && thm.hypotheses.isEmpty) Right(thm)
          else Left(NotOfForm("the statement GilbreathPascal.Lemmas writes for it, with no hypothesis", thm.conclusion))
      } yield out

    /** The table's equation assumed, and what `body` proves from it discharged. */
    private def table(body: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        hT <- prop(Gilbreath.Step)
        h <- LogicError.lift(Kernel.assume(hT))
        proved <- body(h)
        out <- rules.disch(hT, proved).flatMap(gen(_, dv))
      } yield out

    /** A fact published earlier from here, at the table's equation assumed. */
    private def under(name: String): R[Kernel.Thm] =
      for {
        h <- assume(Gilbreath.Step)
        out <- spec(known(name), dv).flatMap(mp(_, h))
      } yield out

    /* ------------------------------------------------------------ parity */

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

    /** The remainder of `x` by 2 is 0 or 1, and `close` proves the claim at each value. */
    private def residue(x: String)(close: (String, Kernel.Thm) => R[Kernel.Thm]): R[Kernel.Thm] = {
      val Rx = s"NUM_MOD $x 2"
      for {
        below <- two.flatMap(t => at(fact("NUM_MOD_LT"), s"(0:num) < 2 ==> $Rx < 2").flatMap(mp(_, t)))
        split <- numLinText(Seq.empty, s"$Rx <= 0 \\/ 1 <= $Rx")
        zero <- assume(s"$Rx <= 0").flatMap(le => numLinText(Seq(le), s"$Rx = 0")).flatMap(close("0", _))
        one <- assume(s"1 <= $Rx").flatMap(ge => numLinText(Seq(ge, below), s"$Rx = 1")).flatMap(close("1", _))
        out <- rules.disjElim(split, zero, one)
      } yield out
    }

    /**
     * A sum is odd exactly when one summand is: by `GILBREATH_PARITY_ADD` the sum has the parity of
     * the sum of the two remainders, and each of the four pairs of remainders is read off.
     */
    def parityXor: R[Kernel.Thm] = {
      val A = v("a"); val B = v("b")
      val (ra, rb) = (s"NUM_MOD $A 2", s"NUM_MOD $B 2")
      for {
        added <- lemma("GILBREATH_PARITY_ADD").flatMap(at(_, s"NUM_MOD ($A + $B) 2 = NUM_MOD ($ra + $rb) 2"))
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

    /* ------------------------------------------------------------ Pascal's rule against a row */

    /**
     * Row `k + 1` of the triangle against `r` from `i` is row `k` from `i` plus row `k` from `i + 1`.
     * Both sums at `SUC (SUC k)` are split after their first term; the tail of the left one opens by
     * Pascal's rule into the two sums the right side needs, and the tail of row `k` from `i` gains
     * nothing from its last term, `C(k, k + 1)` being 0.
     */
    def pascalRows: R[Kernel.Thm] = {
      val K = v("k"); val I = v("i"); val r = "(r:num->num)"
      def summand(k: String, at: String => String): String = s"\\m:num. NUM_CHOOSE $k m * $r (${at("m")})"
      for {
        next <- term(summand(s"(SUC $K)", m => s"$I + $m"), Rows)
        here <- term(summand(K, m => s"$I + $m"), Rows)
        right <- term(summand(K, m => s"$I + 1 + $m"), Rows)
        shifted <- term(s"\\m:num. NUM_CHOOSE $K (SUC m) * $r ($I + 1 + m)", Rows)
        zero <- nm("0")
        sucZero <- nm("SUC 0")
        sucK <- nm(s"SUC $K")
        // the index moved past the first term: SUC 0 + u = SUC u, and i + SUC u = i + 1 + u
        front <- numLinText(Seq.empty, s"SUC 0 + ${v("u")} = SUC ${v("u")}").flatMap(gen(_, uv))
        along <- numLinText(Seq.empty, s"$I + SUC ${v("u")} = $I + 1 + ${v("u")}").flatMap(gen(_, uv))
        plusZero <- num(s"$I + 0 = $I")
        one <- fact("NUM_ONE_SUC").flatMap(Conv.sym)
        distribute <- num("((x:num) + y) * z = x * z + y * z").flatMap(gen(_, Term.variable("x", Numbers), Term.variable("y", Numbers), Term.variable("z", Numbers)))
        pascal <- nm(K).flatMap(k => fact("NUM_CHOOSE_SUC").flatMap(rules.specPrefix(_, List(k))))
        unit <- num("1 * (x:num) = x").flatMap(gen(_, Term.variable("x", Numbers)))
        nothing <- num("0 * (x:num) = 0").flatMap(gen(_, Term.variable("x", Numbers)))

        // the left side: its first term, then the tail opened by Pascal's rule into two sums
        splitNext <- fact("NUM_SUM_SPLIT").flatMap(spec(_, next, sucZero, sucK)).flatMap(rw(front, _)).flatMap(rw(along, _))
        tailNext <- prop(s"NUM_SUM (\\u:num. NUM_CHOOSE (SUC $K) (SUC u) * $r ($I + 1 + u)) (SUC $K) = " +
          s"NUM_SUM (\\u:num. NUM_CHOOSE $K u * $r ($I + 1 + u) + NUM_CHOOSE $K (SUC u) * $r ($I + 1 + u)) (SUC $K)")
          .flatMap(goal => rewriting(Seq(pascal, distribute), goal)(byBeta))
        added <- fact("NUM_SUM_ADD").flatMap(spec(_, right, shifted, sucK))
        firstNext <- fact("NUM_SUM_SUC").flatMap(spec(_, next, zero))
        emptyNext <- fact("NUM_SUM_ZERO").flatMap(spec(_, next))
        chooseNext <- at(fact("NUM_CHOOSE_ZERO"), s"NUM_CHOOSE (SUC $K) 0 = SUC 0")

        // row k from i: split the same way, and extended by its last term, which is zero
        splitHere <- fact("NUM_SUM_SPLIT").flatMap(spec(_, here, sucZero, sucK)).flatMap(rw(front, _)).flatMap(rw(along, _))
        firstHere <- fact("NUM_SUM_SUC").flatMap(spec(_, here, zero))
        emptyHere <- fact("NUM_SUM_ZERO").flatMap(spec(_, here))
        chooseHere <- at(fact("NUM_CHOOSE_ZERO"), s"NUM_CHOOSE $K 0 = SUC 0")
        lastHere <- fact("NUM_SUM_SUC").flatMap(spec(_, here, sucK))
        beyond <- numLinText(Seq.empty, s"$K < SUC $K")
          .flatMap(lt => at(fact("NUM_CHOOSE_ABOVE"), s"$K < SUC $K ==> NUM_CHOOSE $K (SUC $K) = 0").flatMap(mp(_, lt)))

        // every first term to `1 * r i`, every vanishing last term to `0 * ...`, then linear arithmetic
        opened <- Seq(splitNext, tailNext, added, firstNext, emptyNext, splitHere, firstHere, emptyHere, lastHere)
          .foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty)) { (acc, e) =>
            for {
              done <- acc
              out <- Seq(chooseNext, chooseHere, beyond, plusZero).foldLeft[R[Kernel.Thm]](Right(e))((t, q) => t.flatMap(rw(q, _)))
            } yield done :+ out
          }
        numerals <- opened.foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, e) =>
          for { done <- acc; o <- rw(one, e).flatMap(rw(unit, _)).flatMap(rw(nothing, _)) } yield done :+ o)
        goal <- prop(s"${binomial(s"(SUC $K)", I, r)} = ${binomial(K, I, r)} + ${binomial(K, s"($I + 1)", r)}")
        proved <- rewriting(Seq(one), goal)(g => numLin(numerals, g))
        out <- gen(proved, rv, kv, iv)
      } yield out
    }

    /* ------------------------------------------------------------ the table modulo 2 */

    /** An entry is odd exactly when one of the two above it is: `GILBREATH_PARITY_ABS`, then `GILBREATH_PARITY_XOR`. */
    def xor: R[Kernel.Thm] =
      table { step =>
        val K = v("k"); val I = v("i")
        val A = s"$D $K ($I + 1)"; val B = s"$D $K $I"
        for {
          opened <- spec(step, kv, iv)
          absolute <- lemma("GILBREATH_PARITY_ABS").flatMap(at(_, s"NUM_MOD (NUM_SUB ($A) ($B) + NUM_SUB ($B) ($A)) 2 = NUM_MOD ($A + $B) 2"))
          parity <- lemma("GILBREATH_PARITY_XOR").flatMap(at(_, s"(${odd(s"$A + $B")}) = ~((${odd(A)}) = (${odd(B)}))"))
          goal <- prop(s"(${odd(s"$D (SUC $K) $I")}) = ~((${odd(B)}) = (${odd(A)}))")
          proved <- rewriting(Seq(opened, absolute), goal)(tauto(Seq(parity), _))
          out <- gen(proved, kv, iv)
        } yield out
      }

    /**
     * The table modulo 2 is Pascal's triangle against row 0: by induction on the row, each step the
     * parity of an absolute difference, `GILBREATH_PARITY_ADD` both ways around the hypothesis, and
     * `GILBREATH_PASCAL_ROWS`, which holds exactly.
     */
    def pascal: R[Kernel.Thm] =
      table { step =>
        val I = v("i")
        for {
          body <- prop(s"!i:num. NUM_MOD ($D (k:num) i) 2 = NUM_MOD (${binomial("(k:num)", "i")}) 2")
          proved <- induct(kv, body, Some(Term.variable("k0", Numbers)))(
            base =>
              for {
                row <- term(s"\\m:num. NUM_CHOOSE 0 m * $D 0 ($I + m)", Rows)
                zero <- nm("0")
                first <- fact("NUM_SUM_SUC").flatMap(spec(_, row, zero))
                empty <- fact("NUM_SUM_ZERO").flatMap(spec(_, row))
                choose <- at(fact("NUM_CHOOSE_ZERO"), "NUM_CHOOSE 0 0 = SUC 0")
                plusZero <- num(s"$I + 0 = $I")
                unit <- num(s"0 + 1 * $D 0 $I = $D 0 $I").flatMap(u => fact("NUM_ONE_SUC").flatMap(rw(_, u)))
                value <- rw(empty, first).flatMap(rw(choose, _)).flatMap(rw(plusZero, _)).flatMap(trans(_, unit))
                goal <- prop(s"NUM_MOD ($D 0 $I) 2 = NUM_MOD (${binomial("0", I)}) 2")
                proved <- rewriting(Seq(value), goal)(byBeta)
                out <- gen(proved, iv).flatMap(landsOn(_)(base))
              } yield out,
            (kk, ih, goal) => {
              val K = v(kk.name)
              val A = s"$D $K ($I + 1)"; val B = s"$D $K $I"
              val TA = binomial(K, s"($I + 1)"); val TB = binomial(K, I)
              for {
                opened <- spec(step, kk, iv)
                absolute <- lemma("GILBREATH_PARITY_ABS").flatMap(at(_, s"NUM_MOD (NUM_SUB ($A) ($B) + NUM_SUB ($B) ($A)) 2 = NUM_MOD ($A + $B) 2"))
                above <- lemma("GILBREATH_PARITY_ADD").flatMap(at(_, s"NUM_MOD ($A + $B) 2 = NUM_MOD (NUM_MOD ($A) 2 + NUM_MOD ($B) 2) 2"))
                atA <- at(ih, s"NUM_MOD ($A) 2 = NUM_MOD ($TA) 2")
                atB <- at(ih, s"NUM_MOD ($B) 2 = NUM_MOD ($TB) 2")
                below <- lemma("GILBREATH_PARITY_ADD").flatMap(at(_, s"NUM_MOD ($TA + $TB) 2 = NUM_MOD (NUM_MOD ($TA) 2 + NUM_MOD ($TB) 2) 2"))
                swap <- num(s"($TB) + ($TA) = ($TA) + ($TB)")
                rowsHere <- lemma("GILBREATH_PASCAL_ROWS").flatMap(at(_, s"${binomial(s"(SUC $K)", I)} = $TB + $TA"))
                target <- prop(s"NUM_MOD ($D (SUC $K) $I) 2 = NUM_MOD (${binomial(s"(SUC $K)", I)}) 2")
                proved <- rewriting(Seq(opened, absolute, above, atA, atB, rowsHere, swap, below), target)(byBeta)
                out <- gen(proved, iv).flatMap(landsOn(_)(goal))
              } yield out
            }
          )
        } yield proved
      }

    /**
     * The bridge to `PASCAL_MAP_BITS`: by induction on `k`, bit `k + j` of the `k`-th iterate is the
     * parity of the entry `(k, i)` with `i + k + j = w`. A step reads the two bits below through the
     * hypothesis, at `(i, j + 1)` and at `(i + 1, j)`, and `PASCAL_MAP_BITS` and `GILBREATH_XOR` say
     * the same thing of them. `k <= j` is then `j = k + (j - k)`.
     */
    def pascalMap: R[Kernel.Thm] =
      table { _ =>
        val X = v("x"); val W = v("w"); val I = v("i"); val J = v("j"); val Kk = v("k")
        def bit(j: String, y: String): String = RuleFamily.bit(j, y)
        def claim(k: String, i: String, j: String): String =
          s"(${bit(s"$k + $j", s"$It $X $k")}) = (${odd(s"$D $k $i")})"
        for {
          xorHere <- under("GILBREATH_XOR")
          setting <- assumed(Iterated)
          (sT, s) = setting
          parts <- split(s)
          equations <- conj(parts(0), parts(1))
          bits <- at(known("PASCAL_MAP_BITS"), s"${RuleFamily.Pascal} ==> !x:num. ((${bit("0", s"$G F F x")}) = (${bit("0", "x")})) /\\ " +
            s"(!j:num. (${bit("SUC j", s"$G F F x")}) = ~((${bit("SUC j", "x")}) = (${bit("j", "x")})))").flatMap(mp(_, equations))
          window <- assumed(s"!i:num. !j:num. i + j = $W ==> ((${bit("j", X)}) = (${odd(s"$D 0 i")}))")
          (wT, wh) = window
          body <- prop(s"!i:num. !j:num. i + ((k:num) + j) = $W ==> ${claim("(k:num)", "i", "j")}")
          inducted <- induct(kv, body, Some(Term.variable("k0", Numbers)))(
            base =>
              for {
                held <- assumed(s"$I + (0 + $J) = $W")
                zeroPlus <- num(s"0 + $J = $J")
                start <- at(parts(2), s"$It $X 0 = $X")
                inWindow <- numLinText(Seq(held._2), s"$I + $J = $W")
                read <- at(wh, s"$I + $J = $W ==> ((${bit(J, X)}) = (${odd(s"$D 0 $I")}))").flatMap(mp(_, inWindow))
                goal <- prop(claim("0", I, J))
                proved <- rewriting(Seq(zeroPlus, start), goal)(landsOn(read))
                out <- rules.disch(held._1, proved).flatMap(gen(_, iv, jv)).flatMap(landsOn(_)(base))
              } yield out,
            (kk, ih, goal) => {
              val K = v(kk.name)
              val Y = s"$It $X $K"
              for {
                held <- assumed(s"$I + (SUC $K + $J) = $W")
                sucAdd <- numLinText(Seq.empty, s"SUC $K + $J = SUC ($K + $J)")
                addSuc <- numLinText(Seq.empty, s"$K + SUC $J = SUC ($K + $J)")
                next <- at(parts(3), s"$It $X (SUC $K) = $G F F ($Y)")
                opened <- nm(Y).flatMap(spec(bits, _)).flatMap(rules.conjElim2).flatMap(at(_, s"(${bit(s"SUC ($K + $J)", s"$G F F ($Y)")}) = ~((${bit(s"SUC ($K + $J)", Y)}) = (${bit(s"$K + $J", Y)}))"))
                fitsHere <- numLinText(Seq(held._2), s"$I + ($K + SUC $J) = $W")
                here <- at(ih, s"$I + ($K + SUC $J) = $W ==> ${claim(K, I, s"SUC $J")}").flatMap(mp(_, fitsHere)).flatMap(rw(addSuc, _))
                fitsNext <- numLinText(Seq(held._2), s"$I + 1 + ($K + $J) = $W")
                there <- at(ih, s"$I + 1 + ($K + $J) = $W ==> ${claim(K, s"($I + 1)", J)}").flatMap(mp(_, fitsNext))
                parity <- at(xorHere, s"(${odd(s"$D (SUC $K) $I")}) = ~((${odd(s"$D $K $I")}) = (${odd(s"$D $K ($I + 1)")}))")
                target <- prop(claim(s"(SUC $K)", I, J))
                proved <- rewriting(Seq(sucAdd, next), target)(tauto(Seq(opened, here, there, parity), _))
                out <- rules.disch(held._1, proved).flatMap(gen(_, iv, jv)).flatMap(landsOn(_)(goal))
              } yield out
            }
          )
          // `k <= j` as `j = k + (j - k)`
          range <- assumed(s"$I + $J = $W /\\ $Kk <= $J")
          (rT, rh) = range
          ends <- split(rh)
          back <- at(fact("NUM_SUB_ADD"), s"$Kk <= $J ==> NUM_SUB $J $Kk + $Kk = $J").flatMap(mp(_, ends(1)))
          rest <- numLinText(Seq(back), s"$Kk + NUM_SUB $J $Kk = $J")
          fits <- numLinText(Seq(ends(0), back), s"$I + ($Kk + NUM_SUB $J $Kk) = $W")
          reached <- at(inducted, s"$I + ($Kk + NUM_SUB $J $Kk) = $W ==> ${claim(Kk, I, s"NUM_SUB $J $Kk")}")
            .flatMap(mp(_, fits)).flatMap(rw(rest, _))
          general <- rules.disch(rT, reached).flatMap(gen(_, kv, iv, jv))
          windowed <- rules.disch(wT, general).flatMap(gen(_, xv, wv))
          out <- rules.disch(sT, windowed).flatMap(gen(_, gv, itv))
        } yield out
      }
  }
}
