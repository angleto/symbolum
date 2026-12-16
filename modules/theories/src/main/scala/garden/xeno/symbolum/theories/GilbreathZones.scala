package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Which zones of 0s and 2s of Gilbreath's table die out: a row of 0s and 2s periodic with period
 * `2^m` is all 0 `2^m` rows below, and one with an odd period that is not constant never is.
 *
 * Halved, a zone of 0s and 2s follows the XOR of right neighbours, since `|a - b|` for `a, b` in
 * `{0, 2}` is 2 exactly when the two differ. So the statements come in two layers. The first is
 * about a table `z : num -> num -> bool` with `z (SUC k) i = ~(z k i = z k (i + 1))`, which is that
 * rule with "is 2" read as true, and says nothing about Gilbreath. The second carries it to the table
 * `d` of [[Gilbreath]], over the same equation `Gilbreath.Step` and the same "0 or 2" `Gilbreath.good`
 * that file publishes with, read from there rather than written again. `docs/adr/0065` has the
 * dated decision; Mycelium note 917b3939, section 5.2, is the account.
 *
 * Not a development, and a file of its own rather than more of [[Gilbreath]] only because the
 * statements are a separate question over the same table: `Complex` publishes what it proves beside
 * the rest.
 *
 * == What the statements say ==
 *
 * `GILBREATH_XOR_EXISTS`: a table of the rule exists for every first row. `GILBREATH_XOR_ITERATE`:
 * `2^m` rows down, an entry is the XOR of the two entries `2^m` apart above it, which is
 * `(1 + x)^(2^m) = 1 + x^(2^m)` over GF(2) read on rows, by induction on `m`.
 * `GILBREATH_XOR_PERIODIC`: a row with period `2^m` is all false `2^m` rows below.
 * `GILBREATH_XOR_ODD`: a first row with an odd period that is not constant leaves a true and a
 * false entry in every row. `GILBREATH_ZONE_XOR` is the bridge: where two neighbours of `d` are 0 or
 * 2, the entry below them is 0 or 2, and it is 2 exactly when the two differ.
 * `GILBREATH_ZONE_PERIODIC` and `GILBREATH_ZONE_ODD` are the two zone statements on `d`, for a row
 * of 0s and 2s at any depth.
 *
 * == How the odd case is proved ==
 *
 * Without polynomials over GF(2), which the library does not have. Periodicity passes from a row to
 * the next. If a row below the first were constant, the row above it would be either constant, when
 * the constant is false, or alternating, when it is true; and an alternating row cannot have an odd
 * period, since `f (2 q + 1) = ~f (2 q) = ~f 0` while the period says `f (2 q + 1) = f 0`. So a
 * constant row anywhere makes the first row constant, by induction on the depth.
 *
 * == What they do not say ==
 *
 * Anything about a zone of finite width, which is what a zone of the primes' table is: every
 * statement here asks for the whole row to be 0s and 2s and periodic. Nor anything about a period
 * that is neither a power of two nor odd, `2^a b` with `b > 1` odd, which by the same two arguments
 * should behave like `b` after `2^a` rows and is not stated.
 */
private[theories] object GilbreathZones {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)
  private val Tables: Type = Type.fun(Numbers, Type.fun(Numbers, Numbers))
  private val BoolRows: Type = Type.fun(Numbers, Type.Bool)
  private val BoolTables: Type = Type.fun(Numbers, BoolRows)

  private val D = "(d:num->num->num)"
  private val Z = "(z:num->num->bool)"
  private val F = "(f:num->bool)"

  /** Row `k + 1` of `z` from row `k`: each entry the XOR of the two above it, from the left. */
  private val XorStep: String = s"(!k:num. !i:num. $Z (SUC k) i = ~($Z k i = $Z k (i + 1)))"

  private def overZ(claim: String): String = s"!z:num->num->bool. $XorStep ==> $claim"

  private def good(e: String): String = Gilbreath.good(e)

  /** `2^m`. */
  private def power(m: String): String = s"NUM_POW 2 $m"

  /** Every entry of row `row` of `d` is 0 or 2. The argument must not mention `i`. */
  private def zone(row: String): String = s"(!i:num. ${good(s"$D $row i")})"

  /** Row `row` of `table` repeats with period `period`. The arguments must not mention `i`. */
  private def periodic(table: String, row: String, period: String): String = s"(!i:num. $table $row (i + $period) = $table $row i)"

  /** Two neighbours of `d` in `{0, 2}` give an entry below in `{0, 2}` that is 2 exactly when they differ. */
  private def zoneRule(row: String, pos: String): String = {
    val x = s"$D $row $pos"; val y = s"$D $row ($pos + 1)"; val below = s"$D (SUC $row) $pos"
    s"${good(x)} /\\ ${good(y)} ==> ${good(below)} /\\ (($below = 2) = ~(($x = 2) = ($y = 2)))"
  }

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "GILBREATH_XOR_EXISTS" -> s"!r:num->bool. ?z:num->num->bool. (!i:num. z 0 i = r i) /\\ $XorStep",
    "GILBREATH_XOR_ITERATE" -> overZ(
      s"!m:num. !k:num. !i:num. $Z (k + ${power("m")}) i = ~($Z k i = $Z k (i + ${power("m")}))"),
    "GILBREATH_XOR_PERIODIC" -> overZ(
      s"!m:num. !k:num. ${periodic(Z, "k", power("m"))} ==> (!i:num. ~($Z (k + ${power("m")}) i))"),
    "GILBREATH_XOR_ODD" -> overZ(
      s"!p:num. NUM_MOD p 2 = 1 /\\ ${periodic(Z, "0", "p")} /\\ (?i:num. ~($Z 0 (i + 1) = $Z 0 i)) ==> " +
        s"(!k:num. (?i:num. $Z k i) /\\ (?i:num. ~($Z k i)))"),
    "GILBREATH_ZONE_XOR" -> Gilbreath.over(s"!k:num. !i:num. ${zoneRule("k", "i")}"),
    "GILBREATH_ZONE_PERIODIC" -> Gilbreath.over(
      s"!m:num. !k:num. ${zone("k")} /\\ ${periodic(D, "k", power("m"))} ==> (!i:num. $D (k + ${power("m")}) i = 0)"),
    "GILBREATH_ZONE_ODD" -> Gilbreath.over(
      s"!p:num. !k:num. NUM_MOD p 2 = 1 /\\ ${zone("k")} /\\ ${periodic(D, "k", "p")} /\\ (?i:num. ~($D k (i + 1) = $D k i)) ==> " +
        s"(!j:num. ?i:num. $D (k + j) i = 2)")
  )

  /**
   * Proved on the way and not published, each checked against its text here before it is spent: a
   * row whose neighbours agree is constant; an alternating row has no odd period; the rule keeps a
   * period; a constant row of the rule below a first row with an odd period makes that row constant;
   * and a row of 0s and 2s of `d` keeps every row below it in 0s and 2s.
   */
  private val Lemmas: Vector[(String, String)] = Vector(
    "GILBREATH_ROW_CONSTANT" -> s"!f:num->bool. (!i:num. $F (i + 1) = $F i) ==> (!i:num. $F i = $F 0)",
    "GILBREATH_ROW_ODD" -> s"!f:num->bool. !p:num. NUM_MOD p 2 = 1 /\\ (!i:num. $F (i + p) = $F i) ==> ~(!i:num. $F (i + 1) = ~($F i))",
    "GILBREATH_XOR_PERIOD_ROWS" -> overZ(s"!p:num. ${periodic(Z, "0", "p")} ==> (!k:num. !i:num. $Z k (i + p) = $Z k i)"),
    "GILBREATH_XOR_CONSTANT_BACK" -> overZ(
      s"!p:num. NUM_MOD p 2 = 1 /\\ ${periodic(Z, "0", "p")} ==> (!k:num. ${periodic(Z, "k", "1")} ==> ${periodic(Z, "0", "1")})"),
    "GILBREATH_ZONE_ROWS" -> Gilbreath.over(s"!k:num. ${zone("k")} ==> (!j:num. ${zone("(k + j)")})")
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "GILBREATH_XOR_EXISTS" -> (_.exists),
    "GILBREATH_XOR_ITERATE" -> (_.iterate),
    "GILBREATH_XOR_PERIODIC" -> (_.periodicDies),
    "GILBREATH_ROW_CONSTANT" -> (_.rowConstant),
    "GILBREATH_ROW_ODD" -> (_.rowOdd),
    "GILBREATH_XOR_PERIOD_ROWS" -> (_.periodRows),
    "GILBREATH_XOR_CONSTANT_BACK" -> (_.constantBack),
    "GILBREATH_XOR_ODD" -> (_.odd),
    "GILBREATH_ZONE_XOR" -> (_.zoneXor),
    "GILBREATH_ZONE_ROWS" -> (_.zoneRows),
    "GILBREATH_ZONE_PERIODIC" -> (_.zonePeriodic),
    "GILBREATH_ZONE_ODD" -> (_.zoneOdd)
  )

  /** The facts [[Statements]] names, derived with `kit`. */
  def prove(kit: ComplexKit, semiring: Semiring, recursion: Kernel.Thm, held: Map[String, Kernel.Thm]): R[Map[String, Kernel.Thm]] = {
    val steps = new NumberSteps(kit, semiring)
    ComplexKit.derive(Order, Statements, held)(known => new Proofs(kit, steps, recursion, known))
  }

  private final class Proofs(val kit: ComplexKit, val steps: NumberSteps, recursion: Kernel.Thm, known: Map[String, Kernel.Thm]) {
    import kit.*
    import steps.*

    private val zv = Term.variable("z", BoolTables)
    private val dv = Term.variable("d", Tables)
    private val fv = Term.variable("f", BoolRows)
    private val rv = Term.variable("r", BoolRows)
    private val kv = Term.variable("k", Numbers)
    private val iv = Term.variable("i", Numbers)
    private val jv = Term.variable("j", Numbers)
    private val mv = Term.variable("m", Numbers)
    private val pv = Term.variable("p", Numbers)
    private val qv = Term.variable("q", Numbers)

    /** `induct` with the step's variable named after `variable` with a `0`: see `ComplexKit.induct` for why. */
    private def inductOn(variable: FVar, body: Term)(
      base: Term => R[Kernel.Thm],
      stepCase: (FVar, Kernel.Thm, Term) => R[Kernel.Thm]
    ): R[Kernel.Thm] =
      induct(variable, body, Some(Term.variable(s"${variable.name}0", Numbers)))(base, stepCase)

    /** The rule assumed, and what `body` proves from it discharged. */
    private def xor(body: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        hT <- prop(XorStep)
        h <- LogicError.lift(Kernel.assume(hT))
        proved <- body(h)
        out <- rules.disch(hT, proved).flatMap(gen(_, zv))
      } yield out

    /** Gilbreath's equation assumed, and what `body` proves from it discharged. */
    private def table(body: Kernel.Thm => R[Kernel.Thm]): R[Kernel.Thm] =
      for {
        hT <- prop(Gilbreath.Step)
        h <- LogicError.lift(Kernel.assume(hT))
        proved <- body(h)
        out <- rules.disch(hT, proved).flatMap(gen(_, dv))
      } yield out

    /** A lemma of `Lemmas` proved earlier, checked against its text before it is spent. */
    private def lemma(name: String): R[Kernel.Thm] =
      for {
        thm <- known.get(name).toRight(MissingDefinition(name))
        text <- Lemmas.toMap.get(name).toRight(MissingDefinition(name))
        expected <- prop(text)
        out <- if (thm.conclusion == expected && thm.hypotheses.isEmpty) Right(thm)
          else Left(NotOfForm("the statement GilbreathZones.Lemmas writes for it, with no hypothesis", thm.conclusion))
      } yield out

    /** A published fact or a lemma from here, at its table's equation assumed. */
    private def underRule(name: String, equation: String, table: FVar): R[Kernel.Thm] =
      for {
        h <- assume(equation)
        stated <- known.get(name).toRight(MissingDefinition(name))
        out <- spec(stated, table).flatMap(mp(_, h))
      } yield out

    private def underXor(name: String): R[Kernel.Thm] = underRule(name, XorStep, zv)
    private def underTable(name: String): R[Kernel.Thm] = underRule(name, Gilbreath.Step, dv)

    /** The rule at the row and position written. */
    private def ruleAt(h: Kernel.Thm, row: String, pos: String): R[Kernel.Thm] =
      at(h, s"$Z (SUC $row) $pos = ~($Z $row $pos = $Z $row ($pos + 1))")

    /* ------------------------------------------------------------ the rule on rows */

    /** A table of the rule exists for every first row, by the recursion theorem at the type of a row. */
    def exists: R[Kernel.Thm] =
      for {
        recursive <- Right(Kernel.instType(Map("a" -> BoolRows), recursion))
        stepper <- term("\\f:num->bool. \\k:num. \\i:num. ~(f i = f (i + 1))", Type.fun(BoolRows, Type.fun(Numbers, BoolRows)))
        made <- spec(recursive, rv, stepper)
        out <- choose(made, "fn") { (fn, clauses) =>
          for {
            parts <- split(clauses)
            atZero <- Conv.apThm(parts(0), iv).flatMap(beta).flatMap(gen(_, iv))
            atSuc <- spec(parts(1), kv).flatMap(Conv.apThm(_, iv)).flatMap(beta).flatMap(gen(_, kv, iv))
            both <- conj(atZero, atSuc)
            predicate <- predicateOf(s"?z:num->num->bool. (!i:num. z 0 i = (r:num->bool) i) /\\ $XorStep")
            out <- introduce(predicate, fn, both)
          } yield out
        }
        general <- gen(out, rv)
      } yield general

    /**
     * `2^m` rows down, the XOR of the entries `2^m` apart. At `m = 0` it is the rule. From `m` to
     * `m + 1`, the claim at `m` read three times, at rows `k + 2^m` and `k` and at positions `i` and
     * `i + 2^m`, leaves `z k i XOR z k (i + 2^m) XOR z k (i + 2^m) XOR z k (i + 2^(m+1))`, and the
     * middle pair cancels.
     */
    def iterate: R[Kernel.Thm] =
      xor { h =>
        val K = v("k"); val I = v("i")
        def claim(m: String) = s"!k:num. !i:num. $Z (k + ${power(m)}) i = ~($Z k i = $Z k (i + ${power(m)}))"
        for {
          body <- prop(claim("(m:num)"))
          proved <- inductOn(mv, body)(
            _ =>
              for {
                one <- at(fact("NUM_POW_ZERO"), s"${power("0")} = SUC 0")
                rows <- numLinText(Seq(one), s"$K + ${power("0")} = SUC $K")
                cols <- numLinText(Seq(one), s"$I + ${power("0")} = $I + 1")
                rule <- ruleAt(h, K, I)
                goal <- prop(s"$Z ($K + ${power("0")}) $I = ~($Z $K $I = $Z $K ($I + ${power("0")}))")
                reached <- rewriting(Seq(rows, cols), goal)(landsOn(rule))
                out <- gen(reached, kv, iv)
              } yield out,
            (mm, ih, _) => {
              val M = v(mm.name); val Q = power(M); val Q2 = power(s"(SUC $M)")
              for {
                double <- at(fact("NUM_POW_SUC"), s"$Q2 = $Q * 2")
                rows <- numLinText(Seq(double), s"$K + $Q2 = ($K + $Q) + $Q")
                cols <- numLinText(Seq(double), s"$I + $Q2 = ($I + $Q) + $Q")
                far <- at(ih, s"$Z (($K + $Q) + $Q) $I = ~($Z ($K + $Q) $I = $Z ($K + $Q) ($I + $Q))")
                near <- at(ih, s"$Z ($K + $Q) $I = ~($Z $K $I = $Z $K ($I + $Q))")
                shifted <- at(ih, s"$Z ($K + $Q) ($I + $Q) = ~($Z $K ($I + $Q) = $Z $K (($I + $Q) + $Q))")
                goal <- prop(s"$Z ($K + $Q2) $I = ~($Z $K $I = $Z $K ($I + $Q2))")
                reached <- rewriting(Seq(rows, cols), goal)(tauto(Seq(far, near, shifted), _))
                out <- gen(reached, kv, iv)
              } yield out
            }
          )
        } yield proved
      }

    /** A row with period `2^m` is all false `2^m` rows below: each entry is an entry XOR itself. */
    def periodicDies: R[Kernel.Thm] =
      xor { _ =>
        val M = v("m"); val K = v("k"); val I = v("i"); val Q = power(M)
        for {
          iterated <- underXor("GILBREATH_XOR_ITERATE")
          held <- assumed(periodic(Z, K, Q))
          again <- at(held._2, s"$Z $K ($I + $Q) = $Z $K $I")
          here <- at(iterated, s"$Z ($K + $Q) $I = ~($Z $K $I = $Z $K ($I + $Q))")
          reached <- prop(s"~($Z ($K + $Q) $I)").flatMap(tauto(Seq(here, again), _))
          out <- gen(reached, iv).flatMap(rules.disch(held._1, _)).flatMap(gen(_, mv, kv))
        } yield out
      }

    /** A row whose neighbours agree is constant: by induction on the position. */
    def rowConstant: R[Kernel.Thm] =
      for {
        held <- assumed(s"!i:num. $F (i + 1) = $F i")
        body <- prop(s"$F (i:num) = $F 0")
        proved <- inductOn(iv, body)(
          tauto(Seq.empty, _),
          (ii, ih, goal) => {
            val I = v(ii.name)
            for {
              next <- at(held._2, s"$F ($I + 1) = $F $I")
              suc <- numLinText(Seq.empty, s"SUC $I = $I + 1")
              out <- rewriting(Seq(suc), goal)(tauto(Seq(next, ih), _))
            } yield out
          }
        )
        out <- rules.disch(held._1, proved).flatMap(gen(_, fv))
      } yield out

    /**
     * An alternating row has no odd period: it repeats with period 2, so with `p = 2 q + 1` the
     * period puts `f 0` at `2 q + 1`, where alternation puts `~f 0`.
     */
    def rowOdd: R[Kernel.Thm] = {
      val P = v("p"); val Half = s"NUM_DIV $P 2"
      for {
        held <- assumed(s"NUM_MOD $P 2 = 1 /\\ (!i:num. $F (i + $P) = $F i)")
        (hT, h) = held
        parts <- split(h)
        alternating <- assumed(s"!i:num. $F (i + 1) = ~($F i)")
        (aT, alt) = alternating
        body <- prop(s"$F (2 * (q:num)) = $F 0")
        evens <- inductOn(qv, body)(
          goal => num("(2:num) * 0 = 0").flatMap(zero => rewriting(Seq(zero), goal)(tauto(Seq.empty, _))),
          (qq, ih, goal) => {
            val Q = v(qq.name)
            for {
              first <- at(alt, s"$F (2 * $Q + 1) = ~($F (2 * $Q))")
              second <- at(alt, s"$F ((2 * $Q + 1) + 1) = ~($F (2 * $Q + 1))")
              position <- numLinText(Seq.empty, s"2 * SUC $Q = (2 * $Q + 1) + 1")
              out <- rewriting(Seq(position), goal)(tauto(Seq(first, second, ih), _))
            } yield out
          }
        )
        split <- at(fact("NUM_DIV_MOD"), s"2 * $Half + NUM_MOD $P 2 = $P")
        odd <- numLinText(Seq(split, parts(0)), s"0 + $P = 2 * $Half + 1")
        even <- at(evens, s"$F (2 * $Half) = $F 0")
        repeated <- at(parts(1), s"$F (0 + $P) = $F 0").flatMap(rw(odd, _))
        flipped <- at(alt, s"$F (2 * $Half + 1) = ~($F (2 * $Half))")
        absurd <- tauto(Seq(even, repeated, flipped), logic.falsity)
        refuted <- rules.notIntro(aT, absurd)
        out <- rules.disch(hT, refuted).flatMap(gen(_, fv, pv))
      } yield out
    }

    /** The rule keeps a period: by induction on the row, each entry and the one `p` along being XORs of pairs that agree. */
    def periodRows: R[Kernel.Thm] =
      xor { h =>
        val P = v("p"); val I = v("i")
        for {
          held <- assumed(periodic(Z, "0", P))
          body <- prop(s"!i:num. $Z (k:num) (i + $P) = $Z k i")
          proved <- inductOn(kv, body)(
            landsOn(held._2),
            (kk, ih, _) => {
              val K = v(kk.name)
              for {
                here <- at(ih, s"$Z $K ($I + $P) = $Z $K $I")
                beside <- at(ih, s"$Z $K (($I + 1) + $P) = $Z $K ($I + 1)")
                swap <- numLinText(Seq.empty, s"($I + 1) + $P = ($I + $P) + 1")
                moved <- rw(swap, beside)
                along <- ruleAt(h, K, s"($I + $P)")
                at0 <- ruleAt(h, K, I)
                goal <- prop(s"$Z (SUC $K) ($I + $P) = $Z (SUC $K) $I")
                reached <- tauto(Seq(here, moved, along, at0), goal)
                out <- gen(reached, iv)
              } yield out
            }
          )
          out <- rules.disch(held._1, proved).flatMap(gen(_, pv))
        } yield out
      }

    /**
     * Below a first row with an odd period, a row whose neighbours agree has a row above it whose
     * neighbours agree, down to the first: a constant false row comes from a row whose neighbours
     * agree, and a constant true row from an alternating one, which the period refuses.
     */
    def constantBack: R[Kernel.Thm] =
      xor { h =>
        val P = v("p"); val I = v("i")
        for {
          held <- assumed(s"NUM_MOD $P 2 = 1 /\\ ${periodic(Z, "0", P)}")
          (hT, hh) = held
          parts <- split(hh)
          kept <- lemma("GILBREATH_XOR_PERIOD_ROWS").flatMap(spec(_, zv)).flatMap(mp(_, h))
            .flatMap(at(_, s"${periodic(Z, "0", P)} ==> (!k:num. !i:num. $Z k (i + $P) = $Z k i)")).flatMap(mp(_, parts(1)))
          constant <- lemma("GILBREATH_ROW_CONSTANT")
          noAlternation <- lemma("GILBREATH_ROW_ODD")
          body <- prop(s"${periodic(Z, "(k:num)", "1")} ==> ${periodic(Z, "0", "1")}")
          proved <- inductOn(kv, body)(
            tauto(Seq.empty, _),
            (kk, ih, goal) => {
              val K = v(kk.name)
              for {
                below <- assumed(periodic(Z, s"(SUC $K)", "1"))
                conclusion <- logic.destImp(goal).map(_._2).toRight(NotOfForm("an implication", goal))
                rowBelow <- term(s"$Z (SUC $K)", BoolRows)
                same <- spec(constant, rowBelow).flatMap(mp(_, below._2))
                entry <- at(same, s"$Z (SUC $K) $I = $Z (SUC $K) 0")
                rule <- ruleAt(h, K, I)
                reached <- cases(s"$Z (SUC $K) 0")(
                  on =>
                    for {
                      flips <- prop(s"$Z $K ($I + 1) = ~($Z $K $I)").flatMap(tauto(Seq(entry, on, rule), _)).flatMap(gen(_, iv))
                      row <- term(s"$Z $K", BoolRows)
                      period <- rules.specPrefix(kept, List(kk))
                      refusal <- spec(noAlternation, row, pv).flatMap(r => conj(parts(0), period).flatMap(mp(r, _)))
                      absurd <- rules.notElim(refusal, flips)
                      out <- rules.falsityElim(conclusion, absurd)
                    } yield out,
                  off =>
                    for {
                      agree <- prop(s"$Z $K ($I + 1) = $Z $K $I").flatMap(tauto(Seq(entry, off, rule), _)).flatMap(gen(_, iv))
                      out <- mp(ih, agree)
                    } yield out
                )
                out <- rules.disch(below._1, reached)
              } yield out
            }
          )
          out <- rules.disch(hT, proved).flatMap(gen(_, pv))
        } yield out
      }

    /**
     * A first row with an odd period that is not constant leaves a true and a false entry in every
     * row: a row without one of them is constant, and by `GILBREATH_XOR_CONSTANT_BACK` so would be
     * the first.
     */
    def odd: R[Kernel.Thm] =
      xor { _ =>
        val P = v("p"); val K = v("k"); val I = v("i")
        val some = s"?i:num. $Z $K i"; val someNot = s"?i:num. ~($Z $K i)"
        for {
          held <- assumed(s"NUM_MOD $P 2 = 1 /\\ ${periodic(Z, "0", P)} /\\ (?i:num. ~($Z 0 (i + 1) = $Z 0 i))")
          (hT, hh) = held
          parts <- split(hh)
          back <- underXor("GILBREATH_XOR_CONSTANT_BACK")
            .flatMap(at(_, s"NUM_MOD $P 2 = 1 /\\ ${periodic(Z, "0", P)} ==> (!k:num. ${periodic(Z, "k", "1")} ==> ${periodic(Z, "0", "1")})"))
            .flatMap(b => conj(parts(0), parts(1)).flatMap(mp(b, _)))
            .flatMap(spec(_, kv))
          flat <- assumed(periodic(Z, K, "1"))
          absurd <- choose(parts(2), "x") { (x, differs) =>
            mp(back, flat._2).flatMap(spec(_, x)).flatMap(rules.notElim(differs, _))
          }
          notFlat <- rules.notIntro(flat._1, absurd)
          positions = Seq(I, s"($I + 1)")
          // a row with no true entry, or no false one, has neighbours that agree, which `notFlat` refuses
          constantIf = (entries: Seq[Kernel.Thm], claim: String) =>
            for {
              agree <- prop(s"$Z $K ($I + 1) = $Z $K $I").flatMap(tauto(entries, _)).flatMap(gen(_, iv))
              absurd <- rules.notElim(notFlat, agree)
              out <- prop(claim).flatMap(rules.falsityElim(_, absurd))
            } yield out
          hasTrue <- cases(some)(
            Right(_),
            none =>
              positions.foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, w) =>
                for {
                  done <- acc
                  entry <- prop(s"$Z $K $w")
                  witness <- nm(w)
                  off <- nowhereText(none, some, entry, witness)
                } yield done :+ off
              ).flatMap(constantIf(_, some))
          )
          hasFalse <- cases(someNot)(
            Right(_),
            none =>
              positions.foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, w) =>
                for {
                  done <- acc
                  witness <- nm(w)
                  on <- cases(s"$Z $K $w")(Right(_), no => introduceNot(none, someNot, witness, no))
                } yield done :+ on
              ).flatMap(constantIf(_, someNot))
          )
          both <- conj(hasTrue, hasFalse).flatMap(gen(_, kv))
          out <- rules.disch(hT, both).flatMap(gen(_, pv))
        } yield out
      }

    /** `~e` for the entry `e` at `witness`, from `~(?i. e i)`. */
    private def nowhereText(none: Kernel.Thm, existential: String, entry: Term, witness: Term): R[Kernel.Thm] =
      for {
        predicate <- predicateOf(existential)
        held <- LogicError.lift(Kernel.assume(entry))
        some <- introduce(predicate, witness, held)
        absurd <- rules.notElim(none, some)
        out <- rules.notIntro(entry, absurd)
      } yield out

    /** Anything, from `~e` at `witness` and `~(?i. ~e i)`. */
    private def introduceNot(none: Kernel.Thm, existential: String, witness: Term, not: Kernel.Thm): R[Kernel.Thm] =
      for {
        predicate <- predicateOf(existential)
        some <- introduce(predicate, witness, not)
        absurd <- rules.notElim(none, some)
        entry <- logic.destNot(not.conclusion).toRight(NotOfForm("a negation", not.conclusion))
        out <- rules.falsityElim(entry, absurd)
      } yield out

    /* ------------------------------------------------------------ the zone of Gilbreath's table */

    /** The four pairs of values in `{0, 2}` above an entry, each giving the entry by the equation. */
    def zoneXor: R[Kernel.Thm] =
      table { step =>
        val K = v("k"); val I = v("i")
        val X = s"$D $K $I"; val Y = s"$D $K ($I + 1)"; val S = s"$D (SUC $K) $I"
        for {
          held <- assumed(s"${good(X)} /\\ ${good(Y)}")
          (hT, h) = held
          parts <- split(h)
          // the equation's binders are `k` then `i` in the text `Gilbreath.Step` declares, so the order here is that text's
          opened <- nm(K).flatMap(k => nm(I).flatMap(i => spec(step, k, i)))
          numerals <- Seq(
            at(fact("NUM_ZERO_SUB"), "NUM_SUB 0 0 = 0"),
            at(fact("NUM_ZERO_SUB"), "NUM_SUB 0 2 = 0"),
            at(fact("NUM_SUB_ZERO"), "NUM_SUB 2 0 = 2"),
            at(fact("NUM_SUB_REFL"), "NUM_SUB 2 2 = 0")
          ).foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, e) => for { done <- acc; f <- e } yield done :+ f)
          apart <- Seq("(0:num) = 2", "(2:num) = 0").foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, e) =>
            for { done <- acc; f <- prop(e).flatMap(denied(Seq.empty, _)) } yield done :+ f)
          same <- Seq("0", "2").foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, e) =>
            for { done <- acc; f <- nm(e).map(Kernel.refl) } yield done :+ f)
          goal <- prop(s"${good(S)} /\\ (($S = 2) = ~(($X = 2) = ($Y = 2)))")
          byValues = (right: String, left: String) =>
            for {
              r <- assume(s"$Y = $right")
              l <- assume(s"$X = $left")
              value <- rw(r, opened).flatMap(rw(l, _)).flatMap(o => numerals.foldLeft[R[Kernel.Thm]](Right(o))((acc, e) => acc.flatMap(rw(e, _))))
              below = if (right == left) "0" else "2"
              entry <- numLinText(Seq(value), s"$S = $below")
              out <- rewriting(Seq(entry, r, l), goal)(tauto(apart ++ same, _))
            } yield out
          whenZero <- for { a <- byValues("0", "0"); b <- byValues("0", "2"); out <- rules.disjElim(parts(0), a, b) } yield out
          whenTwo <- for { a <- byValues("2", "0"); b <- byValues("2", "2"); out <- rules.disjElim(parts(0), a, b) } yield out
          entry <- rules.disjElim(parts(1), whenZero, whenTwo)
          out <- rules.disch(hT, entry).flatMap(gen(_, kv, iv))
        } yield out
      }

    /** A row of 0s and 2s keeps every row below in 0s and 2s: by induction on the depth, `GILBREATH_ZONE_XOR` at each entry. */
    def zoneRows: R[Kernel.Thm] =
      table { _ =>
        val K = v("k"); val I = v("i")
        for {
          rule <- underTable("GILBREATH_ZONE_XOR")
          held <- assumed(zone(K))
          body <- prop(zone(s"($K + (j:num))"))
          proved <- inductOn(jv, body)(
            goal => num(s"$K + 0 = $K").flatMap(e => rewriting(Seq(e), goal)(landsOn(held._2))),
            (jj, ih, goal) => {
              val J = v(jj.name); val R = s"($K + $J)"
              for {
                here <- at(ih, good(s"$D $R $I"))
                next <- at(ih, good(s"$D $R ($I + 1)"))
                below <- at(rule, zoneRule(R, I)).flatMap(r => conj(here, next).flatMap(mp(r, _))).flatMap(rules.conjElim1)
                rows <- numLinText(Seq.empty, s"SUC $R = $K + SUC $J")
                entry <- rw(rows, below).flatMap(gen(_, iv))
                out <- landsOn(entry)(goal)
              } yield out
            }
          )
          out <- rules.disch(held._1, proved).flatMap(gen(_, kv))
        } yield out
      }

    /**
     * The rule over the zone below row `k` of `d`: `z j i` is `d (k + j) i = 2`, which follows the
     * rule by `GILBREATH_ZONE_XOR` wherever `GILBREATH_ZONE_ROWS` keeps the rows in `{0, 2}`.
     * `inZone` is that lemma at row `k`.
     */
    private def halvedRule(name: String, inZone: Kernel.Thm, K: String): R[Kernel.Thm] = {
      val I = v("i"); val J = v("j")
      for {
        rule <- underTable("GILBREATH_ZONE_XOR")
        halved <- term(s"\\j:num. \\i:num. $D ($K + j) i = 2", BoolTables)
        stated <- known.get(name).toRight(MissingDefinition(name))
        opened <- spec(stated, halved)
        here <- at(inZone, good(s"$D ($K + $J) $I"))
        next <- at(inZone, good(s"$D ($K + $J) ($I + 1)"))
        below <- at(rule, zoneRule(s"($K + $J)", I)).flatMap(r => conj(here, next).flatMap(mp(r, _))).flatMap(rules.conjElim2)
        rows <- numLinText(Seq.empty, s"SUC ($K + $J) = $K + SUC $J")
        follows <- rw(rows, below).flatMap(gen(_, jv, iv))
        out <- mp(opened, follows)
      } yield out
    }

    /** `(d (k + 0) a = 2) = (d (k + 0) b = 2)` for every `i`, from `d k a = d k b`. */
    private def halvedPeriod(period: Kernel.Thm, K: String, along: String): R[Kernel.Thm] = {
      val I = v("i")
      for {
        again <- at(period, s"$D $K ($I + $along) = $D $K $I")
        zero <- num(s"$K + 0 = $K")
        goal <- prop(s"($D ($K + 0) ($I + $along) = 2) = ($D ($K + 0) $I = 2)")
        out <- rewriting(Seq(zero, again), goal)(tauto(Seq.empty, _)).flatMap(gen(_, iv))
      } yield out
    }

    /** A row of 0s and 2s with period `2^m` is all 0 `2^m` rows below: `GILBREATH_XOR_PERIODIC` over the zone. */
    def zonePeriodic: R[Kernel.Thm] =
      table { _ =>
        val M = v("m"); val K = v("k"); val I = v("i"); val Q = power(M)
        for {
          held <- assumed(s"${zone(K)} /\\ ${periodic(D, K, Q)}")
          (hT, h) = held
          parts <- split(h)
          inZone <- underTable("GILBREATH_ZONE_ROWS").flatMap(at(_, s"${zone(K)} ==> (!j:num. ${zone(s"($K + j)")})")).flatMap(mp(_, parts(0)))
          dies <- halvedRule("GILBREATH_XOR_PERIODIC", inZone, K)
            .flatMap(at(_, s"(!i:num. ($D ($K + 0) (i + $Q) = 2) = ($D ($K + 0) i = 2)) ==> (!i:num. ~($D ($K + (0 + $Q)) i = 2))"))
          period <- halvedPeriod(parts(1), K, Q)
          dead <- mp(dies, period)
          notTwo <- at(dead, s"~($D ($K + (0 + $Q)) $I = 2)")
          inside <- at(inZone, good(s"$D ($K + (0 + $Q)) $I"))
          zero <- prop(s"$D ($K + (0 + $Q)) $I = 0").flatMap(tauto(Seq(notTwo, inside), _))
          shift <- numLinText(Seq.empty, s"0 + $Q = $Q")
          reached <- rw(shift, zero)
          out <- gen(reached, iv).flatMap(rules.disch(hT, _)).flatMap(gen(_, mv, kv))
        } yield out
      }

    /** A row of 0s and 2s with an odd period that is not constant leaves a 2 in every row below: `GILBREATH_XOR_ODD` over the zone. */
    def zoneOdd: R[Kernel.Thm] =
      table { _ =>
        val P = v("p"); val K = v("k"); val J = v("j")
        val X = s"$D $K (x:num)"; val Y = s"$D $K ((x:num) + 1)"
        val moved = s"?i:num. ~(($D ($K + 0) (i + 1) = 2) = ($D ($K + 0) i = 2))"
        for {
          held <- assumed(s"NUM_MOD $P 2 = 1 /\\ ${zone(K)} /\\ ${periodic(D, K, P)} /\\ (?i:num. ~($D $K (i + 1) = $D $K i))")
          (hT, h) = held
          parts <- split(h)
          inZone <- underTable("GILBREATH_ZONE_ROWS").flatMap(at(_, s"${zone(K)} ==> (!j:num. ${zone(s"($K + j)")})")).flatMap(mp(_, parts(1)))
          lives <- halvedRule("GILBREATH_XOR_ODD", inZone, K).flatMap(spec(_, pv))
          period <- halvedPeriod(parts(2), K, P)
          zero <- num(s"$K + 0 = $K")
          differs <- choose(parts(3), "x") { (x, apart) =>
            for {
              gx <- at(parts(1), good(X))
              gy <- at(parts(1), good(Y))
              agreeZero <- for {
                a <- assumed(s"$Y = 0"); b <- assumed(s"$X = 0")
                e <- numLinText(Seq(a._2, b._2), s"$Y = $X")
                out <- rules.disch(b._1, e).flatMap(rules.disch(a._1, _))
              } yield out
              agreeTwo <- for {
                a <- assumed(s"$Y = 2"); b <- assumed(s"$X = 2")
                e <- numLinText(Seq(a._2, b._2), s"$Y = $X")
                out <- rules.disch(b._1, e).flatMap(rules.disch(a._1, _))
              } yield out
              exclusive <- Seq(X, Y).foldLeft[R[Vector[Kernel.Thm]]](Right(Vector.empty))((acc, e) =>
                for {
                  done <- acc
                  a <- assumed(s"$e = 0")
                  n <- prop(s"$e = 2").flatMap(denied(Seq(a._2), _))
                  out <- rules.disch(a._1, n)
                } yield done :+ out)
              goal <- prop(s"~(($D ($K + 0) ((x:num) + 1) = 2) = ($D ($K + 0) (x:num) = 2))")
              holds <- rewriting(Seq(zero), goal)(tauto(Seq(gx, gy, apart, agreeZero, agreeTwo) ++ exclusive, _))
              predicate <- predicateOf(moved)
              out <- introduce(predicate, x, holds)
            } yield out
          }
          every <- conj(period, differs).flatMap(conj(parts(0), _)).flatMap(mp(lives, _))
          some <- spec(every, jv).flatMap(rules.conjElim1).flatMap(gen(_, jv))
          out <- rules.disch(hT, some).flatMap(gen(_, pv, kv))
        } yield out
      }
  }
}
