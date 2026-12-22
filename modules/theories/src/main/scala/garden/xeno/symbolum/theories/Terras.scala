package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Terras' theorem as an instance of [[Triangular]]: the parity vector of the shortcut Collatz map is
 * a triangular map, so the first `t` parities of `n` depend on `n mod 2^t` alone and tell the
 * residues apart, and over the residues modulo `2^(j + 1)` the `j`-th step is odd exactly half the
 * time. `docs/adr/0066` has the decision in its section of 2026-12-15.
 *
 * Not a development: it declares nothing, and `Complex` publishes what it proves beside
 * `Triangular` and `CollatzFourier`, whose shortcut map `T` it reads through the same equations.
 *
 * == Which map is triangular, and why not the parity vector alone ==
 *
 * The truncated parity vector `Q_t(n) = sum[j < t] 2^j (T^j(n) mod 2)` is not triangular: it takes
 * `2^t` values, so it cannot be injective on the residues modulo `2^(t + 1)`. A single map `Q` with
 * `Q(n) mod 2^t = Q_t(n)` for every `t` is not a map on the naturals either: every orbit from
 * `n > 0` has infinitely many odd steps (it never stays even), so `Q(n)` would have infinitely many
 * bits, a 2-adic integer and not a `num`. What is triangular, for every `t`, is `Q_t` with the
 * place the orbit has reached written above it, `parity t n = Q_t(n) + 2^t T^t(n)`. It is given by
 * the two equations of a recursion on `t`, `parity 0 n = n` and
 * `parity (t + 1) n = (n mod 2) + 2 parity t (T n)`, and `TERRAS_EXISTS` builds it for every `T`, so
 * the hypotheses are not vacuous. Below bit `t` it is the parity vector (`TERRAS_BITS`), and that
 * is the half the theorems are about.
 *
 * == What the statements say ==
 *
 * `TERRAS_TRIANGULAR`: `parity t` is triangular for every `t`, by induction on `t` through
 * `TRIANGULAR_OF_INJECTIVE`. The identity is the start; one step more is the low bit of `n` beside
 * the map so far at `T n`, and two numbers of the same parity agree modulo `2^(k + 1)` exactly when
 * their images under `T` agree modulo `2^k`, which on the odd ones is `n -> 3 n + 2` being
 * triangular (`TRIANGULAR_AFFINE`). `TERRAS_BITS`: bit `j < t` of `parity t n` is the parity of
 * `T^j(n)`, through `COLLATZ_ITERATE_FIRST`. `TERRAS_BALANCED` is `TRIANGULAR_BALANCED` read through
 * the two: over `n < 2^(j + 1)`, `T^j(n)` is odd as often as even. It assumes only the shortcut map
 * and its iterate; the parity vector is taken from `TERRAS_EXISTS` inside the proof.
 * `TERRAS_PARITIES` is the theorem as Terras states it and mentions no vector: `m` and `n` agree
 * modulo `2^t` exactly when `T^j(m)` and `T^j(n)` have the same parity for every `j < t`. It is
 * `TERRAS_TRIANGULAR`, `TERRAS_BITS` and [[Parity]]'s `NUM_MOD_POW_BITS` together.
 *
 * == What they do not say ==
 *
 * Nothing about a single orbit, stopping times or the density statement Terras derives from this.
 */
private[theories] object Terras {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)
  private val Maps: Type = Type.fun(Numbers, Numbers)
  private val Iterates: Type = Type.fun(Numbers, Type.fun(Numbers, Numbers))

  import Triangular.{agree, triangular, keepsAndSeparates, bit, sign}

  /** The parity vector with the orbit's position above it, by the two equations of its recursion. */
  private val Parity: String =
    "(!n:num. (parity:num->num->num) 0 n = n) /\\ " +
      "(!k:num. !n:num. parity (SUC k) n = NUM_MOD n 2 + 2 * parity k ((step:num->num) n))"

  /** `parity t`, as the map triangularity is about. */
  private def vector(t: String): String => String = x => s"(parity:num->num->num) ($t) ($x)"

  private val Step = "(step:num->num)"
  private val It = "(iterate:num->num->num)"

  /** `T^j(x)` and `T^j(y)` have the same parity for every `j` below `t`. `j` is bound here. */
  private def sameParities(x: String, y: String, t: String): String =
    s"!j:num. j < $t ==> ((NUM_MOD ($It $x j) 2 = 1) = (NUM_MOD ($It $y j) 2 = 1))"

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "TERRAS_EXISTS" -> s"!step:num->num. ?parity:num->num->num. $Parity",
    "TERRAS_TRIANGULAR" ->
      s"!step:num->num. !parity:num->num->num. ${CollatzFourier.ShortcutMap} /\\ $Parity ==> !t:num. ${triangular(vector("t"))}",
    "TERRAS_BITS" ->
      (s"!step:num->num. !iterate:num->num->num. !parity:num->num->num. ${CollatzFourier.Shortcut} /\\ $Parity ==> " +
        s"!j:num. !t:num. !n:num. j < t ==> (${bit("j", vector("t")("n"))}) = (NUM_MOD ($It n j) 2 = 1)"),
    "TERRAS_BALANCED" ->
      (s"!step:num->num. !iterate:num->num->num. ${CollatzFourier.Shortcut} ==> " +
        s"!j:num. Sum (\\n:num. ${sign(s"NUM_MOD ($It n j) 2 = 1")}) (NUM_POW 2 (SUC j)) = 0"),
    "TERRAS_PARITIES" ->
      (s"!step:num->num. !iterate:num->num->num. ${CollatzFourier.Shortcut} ==> " +
        s"!t:num. !m:num. !n:num. (${agree("m", "n", "t")}) = (${sameParities("m", "n", "t")})")
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "DOUBLE_AGREE" -> (_.doubleAgree),
    "STEP_HALVES" -> (_.stepHalves),
    "TERRAS_EXISTS" -> (_.exists),
    "TERRAS_TRIANGULAR" -> (_.triangularVector),
    "TERRAS_BITS" -> (_.bits),
    "TERRAS_BALANCED" -> (_.balanced),
    "TERRAS_PARITIES" -> (_.parities)
  )

  /**
   * The facts [[Statements]] names, derived with `kit`; `held` must carry `Triangular`'s facts,
   * [[Parity]]'s and `COLLATZ_ITERATE_FIRST`.
   */
  def prove(kit: ComplexKit, semiring: Semiring, recursion: Kernel.Thm, held: Map[String, Kernel.Thm]): R[Map[String, Kernel.Thm]] = {
    val steps = new NumberSteps(kit, semiring)
    ComplexKit.derive(Order, Statements, held)(known => new Proofs(kit, steps, recursion, known))
  }

  private final class Proofs(val kit: ComplexKit, val steps: NumberSteps, recursion: Kernel.Thm, known: Map[String, Kernel.Thm]) {
    import kit.*
    import steps.*

    private val stepV = Term.variable("step", Maps)
    private val iterateV = Term.variable("iterate", Iterates)
    private val parityV = Term.variable("parity", Iterates)
    private val kv = Term.variable("kb", Numbers)
    private val mv = Term.variable("mb", Numbers)
    private val nv = Term.variable("nb", Numbers)
    private val tv = Term.variable("t", Numbers)
    private val jv = Term.variable("j", Numbers)

    private val K = "(kb:num)"; private val M = "(mb:num)"; private val N = "(nb:num)"

    private def low(z: String): String = s"NUM_MOD $z 2"
    private def half(z: String): String = s"NUM_DIV $z 2"

    /** `low z < 2`. */
    private def lowBelow(z: String): R[Kernel.Thm] =
      two.flatMap(t2 => at(fact("NUM_MOD_LT"), s"(0:num) < 2 ==> ${low(z)} < 2").flatMap(mp(_, t2)))

    /** `NUM_MOD r 2 = r` written as the remainder of `2 q + r`, for `r` below 2: `NUM_MOD (2 q + r) 2 = r`. */
    private def lowOf(q: String, r: String, below: Kernel.Thm): R[Kernel.Thm] =
      for {
        whole <- nm(s"2 * $q + $r")
        unique <- at(fact("NUM_DIV_MOD_UNIQUE"), s"(2:num) * $q + $r = 2 * $q + $r /\\ $r < (2:num) ==> $q = NUM_DIV (2 * $q + $r) 2 /\\ $r = NUM_MOD (2 * $q + $r) 2")
        out <- conj(Kernel.refl(whole), below).flatMap(mp(unique, _)).flatMap(rules.conjElim2).flatMap(Conv.sym)
      } yield out

    /** `j < 0 ==> c` for any `c`: nothing is below zero. */
    private def belowZero(j: String)(goal: Term): R[Kernel.Thm] =
      underHyps(goal) { (hs, c) =>
        for {
          not <- at(fact("NUM_NOT_LT_ZERO"), s"~($j < (0:num))")
          contra <- rules.notElim(not, hs.head)
          out <- rules.falsityElim(c, contra)
        } yield out
      }

    /**
     * `e < 2 /\ f < 2 ==> (2 a + e and 2 b + f agree modulo 2^(k + 1)) = (e = f /\ a and b agree modulo 2^k)`:
     * the low bit apart, agreeing one bit up is agreeing on the halves.
     */
    def doubleAgree: R[Kernel.Thm] = {
      val (av, bv, ev, fv) = (Term.variable("a", Numbers), Term.variable("b", Numbers), Term.variable("e", Numbers), Term.variable("f", Numbers))
      val A = "(a:num)"; val B = "(b:num)"; val E = "(e:num)"; val F = "(f:num)"
      val P = s"NUM_POW 2 $K"; val P2 = s"NUM_POW 2 (SUC $K)"
      val ra = s"NUM_MOD $A ($P)"; val rb = s"NUM_MOD $B ($P)"
      for {
        held <- assumed(s"$E < 2 /\\ $F < 2")
        (lT, l) = held
        lts <- split(l)
        dA <- at(modDoubleTheorem, s"$E < 2 ==> NUM_MOD (2 * $A + $E) ($P2) = 2 * $ra + $E").flatMap(mp(_, lts(0)))
        dB <- at(modDoubleTheorem, s"$F < 2 ==> NUM_MOD (2 * $B + $F) ($P2) = 2 * $rb + $F").flatMap(mp(_, lts(1)))
        forward <- for {
          h <- assumed(s"2 * $ra + $E = 2 * $rb + $F")
          unique <- at(fact("NUM_DIVISION_UNIQUE"), s"2 * $ra + $E = 2 * $rb + $F /\\ $E < 2 /\\ $F < 2 ==> $ra = $rb /\\ $E = $F")
          parts <- conjs(h._2, lts(0), lts(1)).flatMap(mp(unique, _)).flatMap(split)
          out <- conj(parts(1), parts(0))
        } yield out
        backward <- for {
          h <- assumed(s"$E = $F /\\ $ra = $rb")
          parts <- split(h._2)
          out <- numLinText(parts, s"2 * $ra + $E = 2 * $rb + $F")
        } yield out
        core = Kernel.deductAntisym(backward, forward)
        goal <- prop(s"(${agree(s"2 * $A + $E", s"2 * $B + $F", s"SUC $K")}) = ($E = $F /\\ ${agree(A, B, K)})")
        proved <- rewriting(Seq(dA, dB), goal)(landsOn(core))
        out <- rules.disch(lT, proved).flatMap(gen(_, kv, av, bv, ev, fv))
      } yield out
    }

    /**
     * Under the map's two equations, for `m` and `n` of the same parity: their halves agree modulo
     * `2^k` exactly when `T m` and `T n` do. On even numbers `T` is the half; on odd ones it is
     * `3 h + 2` of the half `h`, which is triangular (`TRIANGULAR_AFFINE`) and so keeps and reflects
     * agreement (`TRIANGULAR_INJECTIVE`).
     */
    def stepHalves: R[Kernel.Thm] =
      for {
        held <- assumed(CollatzFourier.ShortcutMap)
        (hT, h) = held
        eqs <- split(h)
        same <- assumed(s"${low(M)} = ${low(N)}")
        goal <- prop(s"(${agree(half(M), half(N), K)}) = (${agree(s"$Step $M", s"$Step $N", K)})")
        dm <- at(fact("NUM_DIV_MOD"), s"2 * ${half(M)} + ${low(M)} = $M")
        dn <- at(fact("NUM_DIV_MOD"), s"2 * ${half(N)} + ${low(N)} = $N")
        lt <- lowBelow(M)
        either <- binary(low(M), lt)
        even <- for {
          hm <- assumed(s"${low(M)} = 0")
          hn <- Conv.sym(same._2).flatMap(trans(_, hm._2))
          addZero <- fact("NUM_ADD_ZERO")
          stepAt = (z: String, dz: Kernel.Thm, hz: Kernel.Thm) =>
            for {
              twice <- rw(hz, dz).flatMap(rw(addZero, _))
              inst <- at(eqs(0), s"$Step (2 * ${half(z)}) = ${half(z)}")
              out <- rw(twice, inst)
            } yield out
          sm <- stepAt(M, dm, hm._2)
          sn <- stepAt(N, dn, hn)
          out <- rewriting(Seq(sm, sn), goal)(byBeta)
        } yield out
        odd <- for {
          hm <- assumed(s"${low(M)} = 1")
          hn <- Conv.sym(same._2).flatMap(trans(_, hm._2))
          stepAt = (z: String, dz: Kernel.Thm, hz: Kernel.Thm) =>
            for {
              twice <- rw(hz, dz)
              inst <- at(eqs(1), s"$Step (2 * ${half(z)} + 1) = 3 * ${half(z)} + 2")
              out <- rw(twice, inst)
            } yield out
          sm <- stepAt(M, dm, hm._2)
          sn <- stepAt(N, dn, hn)
          oddThree <- for {
            below <- numLinText(Seq.empty, "(1:num) < 2")
            spelled <- numLinText(Seq.empty, "(3:num) = 2 * 1 + 1")
            unique <- at(fact("NUM_DIV_MOD_UNIQUE"), "(3:num) = 2 * 1 + 1 /\\ (1:num) < 2 ==> 1 = NUM_DIV 3 2 /\\ 1 = NUM_MOD 3 2")
            out <- conj(spelled, below).flatMap(mp(unique, _)).flatMap(rules.conjElim2).flatMap(Conv.sym)
          } yield out
          affine <- at(known("TRIANGULAR_AFFINE"), s"NUM_MOD 3 2 = 1 ==> ${triangular(x => s"3 * $x + 2")}").flatMap(mp(_, oddThree))
          clauses <- split(affine)
          lambda <- term("\\x:num. 3 * x + 2", Maps)
          injective <- spec(known("TRIANGULAR_INJECTIVE"), lambda).flatMap(mp(_, affine))
          threeM = s"3 * ${half(M)} + 2"; threeN = s"3 * ${half(N)} + 2"
          forth <- at(clauses(0), s"${agree(half(M), half(N), K)} ==> ${agree(threeM, threeN, K)}")
          back <- at(injective, s"${agree(threeM, threeN, K)} ==> ${agree(half(M), half(N), K)}")
          out <- rewriting(Seq(sm, sn), goal)(tauto(Seq(forth, back), _))
        } yield out
        cased <- rules.disjElim(either, even, odd)
        out <- rules.disch(same._1, cased).flatMap(gen(_, kv, mv, nv)).flatMap(rules.disch(hT, _)).flatMap(gen(_, stepV))
      } yield out

    /** The parity vector exists for every `step`, by the recursion theorem at `num -> num`. */
    def exists: R[Kernel.Thm] = {
      val recursive = Kernel.instType(Map("a" -> Maps), recursion)
      for {
        identityMap <- term("\\x:num. x", Maps)
        stepper <- term(s"\\g:num->num. \\i:num. \\x:num. NUM_MOD x 2 + 2 * g ($Step x)", Type.fun(Maps, Type.fun(Numbers, Maps)))
        made <- spec(recursive, identityMap, stepper)
        out <- choose(made, "fn") { (fn, clauses) =>
          for {
            parts <- split(clauses)
            atZero <- Conv.apThm(parts(0), nv).flatMap(beta).flatMap(gen(_, nv))
            atSuc <- spec(parts(1), kv).flatMap(Conv.apThm(_, nv)).flatMap(beta).flatMap(gen(_, kv, nv))
            both <- conj(atZero, atSuc)
            predicate <- predicateOf(s"?parity:num->num->num. $Parity")
            out <- introduce(predicate, fn, both)
          } yield out
        }
        general <- gen(out, stepV)
      } yield general
    }

    /** The identity is triangular: both clauses of `TRIANGULAR_OF_INJECTIVE` are their own hypothesis. */
    private def identityTriangular: R[Kernel.Thm] =
      for {
        clause <- assumed(agree(M, N, K)).flatMap(h => rules.disch(h._1, h._2)).flatMap(gen(_, kv, mv, nv))
        both <- conj(clause, clause)
        lambda <- term("\\x:num. x", Maps)
        out <- spec(known("TRIANGULAR_OF_INJECTIVE"), lambda).flatMap(mp(_, both))
      } yield out

    /**
     * `parity (t + 1)` is triangular when `parity t` is. Agreeing modulo `2^(k + 1)` is, for the
     * arguments, the same low bit and halves agreeing modulo `2^k`, and for the values, the same
     * low bit and `parity t (T m)`, `parity t (T n)` agreeing modulo `2^k`; under the same low bit
     * the halves agree when `T m` and `T n` do (`STEP_HALVES`), and those agree when their images
     * under `parity t` do, both ways, since that map is triangular. So the two agreements are one
     * equation at every `k`, which gives both clauses `TRIANGULAR_OF_INJECTIVE` asks for.
     */
    private def prepended(T: String, hyp: Kernel.Thm, atSuc: Kernel.Thm, halves: Kernel.Thm): R[Kernel.Thm] = {
      val inner = vector(T); val outer = vector(s"SUC $T")
      def claim(k: String) = s"(${agree(M, N, k)}) = (${agree(outer(M), outer(N), k)})"
      for {
        clauses <- split(hyp)
        innerMap <- term(s"(parity:num->num->num) $T", Maps)
        injective <- spec(known("TRIANGULAR_INJECTIVE"), innerMap).flatMap(mp(_, hyp))
        body <- prop(s"!mb:num. !nb:num. ${claim(K)}")
        same <- induct(kv, body)(
          _ =>
            for {
              goal <- prop(claim("0"))
              powZero <- at(fact("NUM_POW_ZERO"), "NUM_POW 2 0 = SUC 0")
              modOne <- modOneTheorem
              out <- rewriting(Seq(powZero, modOne), goal)(byBeta).flatMap(gen(_, mv, nv))
            } yield out,
          (kk, _, _) => {
            val Kk = v(kk.name)
            def X(z: String) = inner(s"$Step $z")
            for {
              goal <- prop(claim(s"SUC $Kk"))
              ltm <- lowBelow(M)
              ltn <- lowBelow(N)
              lts <- conj(ltm, ltn)
              dm <- at(fact("NUM_DIV_MOD"), s"2 * ${half(M)} + ${low(M)} = $M")
              dn <- at(fact("NUM_DIV_MOD"), s"2 * ${half(N)} + ${low(N)} = $N")
              arguments <- at(known("DOUBLE_AGREE"),
                s"${low(M)} < 2 /\\ ${low(N)} < 2 ==> (${agree(s"2 * ${half(M)} + ${low(M)}", s"2 * ${half(N)} + ${low(N)}", s"SUC $Kk")}) = " +
                  s"(${low(M)} = ${low(N)} /\\ ${agree(half(M), half(N), Kk)})")
                .flatMap(mp(_, lts)).flatMap(rw(dm, _)).flatMap(rw(dn, _))
              valueOf = (z: String) =>
                for {
                  opened <- at(atSuc, s"${outer(z)} = ${low(z)} + 2 * ${X(z)}")
                  swap <- num(s"${low(z)} + 2 * ${X(z)} = 2 * ${X(z)} + ${low(z)}")
                  out <- trans(opened, swap).flatMap(Conv.sym)
                } yield out
              vm <- valueOf(M)
              vn <- valueOf(N)
              values <- at(known("DOUBLE_AGREE"),
                s"${low(M)} < 2 /\\ ${low(N)} < 2 ==> (${agree(s"2 * ${X(M)} + ${low(M)}", s"2 * ${X(N)} + ${low(N)}", s"SUC $Kk")}) = " +
                  s"(${low(M)} = ${low(N)} /\\ ${agree(X(M), X(N), Kk)})")
                .flatMap(mp(_, lts)).flatMap(rw(vm, _)).flatMap(rw(vn, _))
              halvesAt <- at(halves, s"${low(M)} = ${low(N)} ==> (${agree(half(M), half(N), Kk)}) = (${agree(s"$Step $M", s"$Step $N", Kk)})")
              keepsAt <- at(clauses(0), s"${agree(s"$Step $M", s"$Step $N", Kk)} ==> ${agree(X(M), X(N), Kk)}")
              reflectsAt <- at(injective, s"${agree(X(M), X(N), Kk)} ==> ${agree(s"$Step $M", s"$Step $N", Kk)}")
              out <- tauto(Seq(arguments, values, halvesAt, keepsAt, reflectsAt), goal).flatMap(gen(_, mv, nv))
            } yield out
          }
        )
        keepsClause <- for {
          h <- assumed(agree(M, N, K))
          e <- at(same, claim(K))
          out <- LogicError.lift(Kernel.eqMp(e, h._2)).flatMap(rules.disch(h._1, _)).flatMap(gen(_, kv, mv, nv))
        } yield out
        separatesClause <- for {
          h <- assumed(agree(outer(M), outer(N), K))
          e <- at(same, claim(K)).flatMap(Conv.sym)
          out <- LogicError.lift(Kernel.eqMp(e, h._2)).flatMap(rules.disch(h._1, _)).flatMap(gen(_, kv, mv, nv))
        } yield out
        both <- conj(keepsClause, separatesClause)
        outerMap <- term(s"(parity:num->num->num) (SUC $T)", Maps)
        out <- spec(known("TRIANGULAR_OF_INJECTIVE"), outerMap).flatMap(mp(_, both))
      } yield out
    }

    /** Every `parity t` is triangular, by induction on `t`. */
    def triangularVector: R[Kernel.Thm] =
      for {
        held <- assumed(s"${CollatzFourier.ShortcutMap} /\\ $Parity")
        (hT, h) = held
        parts <- split(h)
        halves <- conj(parts(0), parts(1)).flatMap(e => spec(known("STEP_HALVES"), stepV).flatMap(mp(_, e)))
        body <- prop(triangular(vector("(t:num)")))
        proved <- induct(tv, body)(
          goal => identityTriangular.flatMap(id => rewriting(Seq(parts(2)), goal)(landsOn(id))),
          (tt, hyp, _) => prepended(v(tt.name), hyp, parts(3), halves)
        )
        out <- rules.disch(hT, proved).flatMap(gen(_, stepV, parityV))
      } yield out

    /**
     * Bit `j` of `parity t n` is the parity of `T^j(n)` for `j < t`, by induction on `j` with `t`
     * and `n` free: bit 0 of `(n mod 2) + 2 x` is `n mod 2`, and bit `j + 1` is bit `j` of `x`,
     * which is `parity t' (T n)`, whose bit `j` is the parity of `T^j(T n) = T^(j+1)(n)`.
     */
    def bits: R[Kernel.Thm] = {
      def claim(j: String, t: String) = s"$j < $t ==> (${bit(j, vector(t)(N))}) = (NUM_MOD ($It $N ($j)) 2 = 1)"
      for {
        held <- assumed(s"${CollatzFourier.Shortcut} /\\ $Parity")
        (hT, h) = held
        parts <- split(h)
        shortcut <- conjs(parts(0), parts(1), parts(2), parts(3))
        first <- spec(known("COLLATZ_ITERATE_FIRST"), stepV, iterateV).flatMap(mp(_, shortcut))
        lt <- lowBelow(N)
        /* `parity (SUC t) nb = 2 * parity t (step nb) + NUM_MOD nb 2`, and the bound on the low bit. */
        valueAt = (t: String) =>
          for {
            opened <- at(parts(5), s"${vector(s"SUC $t")(N)} = ${low(N)} + 2 * ${vector(t)(s"$Step $N")}")
            swap <- num(s"${low(N)} + 2 * ${vector(t)(s"$Step $N")} = 2 * ${vector(t)(s"$Step $N")} + ${low(N)}")
            out <- trans(opened, swap)
          } yield out
        body <- prop(s"!t:num. !nb:num. ${claim("(j:num)", "(t:num)")}")
        proved <- induct(jv, body)(
          _ =>
            for {
              inner <- prop(s"!nb:num. ${claim("0", "(t:num)")}")
              out <- induct(tv, inner)(
                _ => prop(claim("0", "(0:num)")).flatMap(belowZero("0")).flatMap(gen(_, nv)),
                (tt, _, _) => {
                  val T = v(tt.name); val X = vector(T)(s"$Step $N")
                  for {
                    goal <- prop(claim("0", s"SUC $T"))
                    value <- valueAt(T)
                    bottom <- bitLowTheorem.flatMap(b => nm(s"2 * $X + ${low(N)}").flatMap(spec(b, _))).flatMap(split).map(_.head)
                    modOf <- lowOf(X, low(N), lt)
                    out <- underHyps(goal)((_, c) => rewriting(Seq(value, bottom, modOf, parts(2)), c)(byBeta)).flatMap(gen(_, nv))
                  } yield out
                }
              )
            } yield out,
          (jj, hyp, _) => {
            val J = v(jj.name)
            for {
              inner <- prop(s"!nb:num. ${claim(s"SUC $J", "(t:num)")}")
              out <- induct(tv, inner)(
                _ => prop(claim(s"SUC $J", "(0:num)")).flatMap(belowZero(s"SUC $J")).flatMap(gen(_, nv)),
                (tt, _, _) => {
                  val T = v(tt.name); val X = vector(T)(s"$Step $N")
                  for {
                    goal <- prop(claim(s"SUC $J", s"SUC $T"))
                    value <- valueAt(T)
                    halved <- at(bitHalveTheorem, s"${low(N)} < 2 ==> (${bit(s"SUC $J", s"2 * $X + ${low(N)}")}) = (${bit(J, X)})").flatMap(mp(_, lt))
                    firstAt <- at(first, s"$It $N (SUC $J) = $It ($Step $N) $J")
                    out <- underHyps(goal) { (hs, c) =>
                      for {
                        below <- numLinText(Seq(hs.head), s"$J < $T")
                        ih <- at(hyp, s"$J < $T ==> (${bit(J, X)}) = (NUM_MOD ($It ($Step $N) $J) 2 = 1)").flatMap(mp(_, below))
                        out <- rewriting(Seq(value, halved, ih, firstAt), c)(byBeta)
                      } yield out
                    }.flatMap(gen(_, nv))
                  } yield out
                }
              )
            } yield out
          }
        )
        out <- rules.disch(hT, proved).flatMap(gen(_, stepV, iterateV, parityV))
      } yield out
    }

    /**
     * `TRIANGULAR_BALANCED` at `parity (j + 1)`, with bit `j` read as the parity of `T^j(n)` by
     * `TERRAS_BITS`; the parity vector is the one `TERRAS_EXISTS` gives, so the statement names none.
     */
    def balanced: R[Kernel.Thm] = {
      val J = "(j:num)"
      for {
        held <- assumed(CollatzFourier.Shortcut)
        (hT, h) = held
        hs <- split(h)
        exists <- spec(known("TERRAS_EXISTS"), stepV)
        goal <- prop(s"Sum (\\n:num. ${sign(s"NUM_MOD ($It n $J) 2 = 1")}) (NUM_POW 2 (SUC $J)) = 0")
        proved <- choose(exists, "parity") { (_, eqs) =>
          for {
            pe <- split(eqs)
            mapEqs <- conjs(hs(0), hs(1), pe(0), pe(1))
            allEqs <- conjs(hs(0), hs(1), hs(2), hs(3), pe(0), pe(1))
            everyT <- spec(known("TERRAS_TRIANGULAR"), stepV, parityV).flatMap(mp(_, mapEqs))
            atJ <- nm(s"SUC $J").flatMap(spec(everyT, _))
            map <- term(s"(parity:num->num->num) (SUC $J)", Maps)
            even <- spec(known("TRIANGULAR_BALANCED"), map).flatMap(mp(_, atJ)).flatMap(spec(_, jv))
            everyBit <- spec(known("TERRAS_BITS"), stepV, iterateV, parityV).flatMap(mp(_, allEqs))
            below <- numLinText(Seq.empty, s"$J < SUC $J")
            pointwise <- at(everyBit, s"$J < SUC $J ==> (${bit(J, vector(s"SUC $J")(N))}) = (NUM_MOD ($It $N $J) 2 = 1)")
              .flatMap(mp(_, below)).flatMap(gen(_, nv))
            read <- rw(pointwise, even)
            out <- landsOn(read)(goal)
          } yield out
        }
        out <- gen(proved, jv).flatMap(rules.disch(hT, _)).flatMap(gen(_, stepV, iterateV))
      } yield out
    }

    /**
     * Agreeing modulo `2^t` is agreeing on the parity vectors modulo `2^t`, one way because the
     * vector is triangular and the other because a triangular map is injective there; that is
     * agreeing on their bits below `t`, which `TERRAS_BITS` reads as the parities.
     */
    def parities: R[Kernel.Thm] = {
      val T = "(t:num)"; val J = "(j:num)"
      def vectorAt(z: String): String = vector(T)(z)
      def odd(z: String): String = s"NUM_MOD ($It $z $J) 2 = 1"
      for {
        held <- assumed(CollatzFourier.Shortcut)
        (hT, h) = held
        hs <- split(h)
        exists <- spec(known("TERRAS_EXISTS"), stepV)
        proved <- choose(exists, "parity") { (_, eqs) =>
          for {
            pe <- split(eqs)
            mapEqs <- conjs(hs(0), hs(1), pe(0), pe(1))
            allEqs <- conjs(hs(0), hs(1), hs(2), hs(3), pe(0), pe(1))
            triangularAt <- spec(known("TERRAS_TRIANGULAR"), stepV, parityV).flatMap(mp(_, mapEqs)).flatMap(spec(_, tv))
            keeps <- rules.conjElim1(triangularAt).flatMap(at(_, s"${agree(M, N, T)} ==> ${agree(vectorAt(M), vectorAt(N), T)}"))
            map <- term(s"(parity:num->num->num) $T", Maps)
            separates <- spec(known("TRIANGULAR_INJECTIVE"), map).flatMap(mp(_, triangularAt))
              .flatMap(at(_, s"${agree(vectorAt(M), vectorAt(N), T)} ==> ${agree(M, N, T)}"))
            onBits <- at(known("NUM_MOD_POW_BITS"), s"(${agree(vectorAt(M), vectorAt(N), T)}) = " +
              s"(!j:num. j < $T ==> ((${bit("j", vectorAt(M))}) = (${bit("j", vectorAt(N))})))")

            // under `j < t`, bit `j` of either vector is the parity of the orbit's `j`-th point
            everyBit <- spec(known("TERRAS_BITS"), stepV, iterateV, parityV).flatMap(mp(_, allEqs))
            below <- assumed(s"$J < $T")
            bitOf = (z: String) => at(everyBit, s"$J < $T ==> (${bit(J, vectorAt(z))}) = (${odd(z)})").flatMap(mp(_, below._2))
            bitM <- bitOf(M); bitN <- bitOf(N)
            sameBit <- prop(s"(${bit(J, vectorAt(M))}) = (${bit(J, vectorAt(N))})")
            sameOdd <- prop(s"(${odd(M)}) = (${odd(N)})")
            onParities <- assumed(s"!j:num. j < $T ==> ((${bit("j", vectorAt(M))}) = (${bit("j", vectorAt(N))}))")
            toParities <- at(onParities._2, s"$J < $T ==> ((${bit(J, vectorAt(M))}) = (${bit(J, vectorAt(N))}))").flatMap(mp(_, below._2))
              .flatMap(e => tauto(Seq(e, bitM, bitN), sameOdd)).flatMap(rules.disch(below._1, _)).flatMap(gen(_, jv))
            onOrbits <- assumed(sameParities(M, N, T))
            toBits <- at(onOrbits._2, s"$J < $T ==> ((${odd(M)}) = (${odd(N)}))").flatMap(mp(_, below._2))
              .flatMap(e => tauto(Seq(e, bitM, bitN), sameBit)).flatMap(rules.disch(below._1, _)).flatMap(gen(_, jv))
            read = Kernel.deductAntisym(toBits, toParities)

            goal <- prop(s"(${agree(M, N, T)}) = (${sameParities(M, N, T)})")
            out <- tauto(Seq(keeps, separates, onBits, read), goal)
          } yield out
        }
        out <- gen(proved, tv, mv, nv).flatMap(rules.disch(hT, _)).flatMap(gen(_, stepV, iterateV))
      } yield out
    }
  }
}
