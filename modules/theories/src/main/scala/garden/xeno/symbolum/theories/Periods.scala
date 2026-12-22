package garden.xeno.symbolum.theories

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Periods of a sequence `f : num -> 'a`, whatever its values are: `p` is a period when
 * `f (t + p) = f t` for every `t`, and the least period is the least positive one.
 *
 * Nothing is declared. A period is written as that clause and a least period `p` as three,
 * `0 < p`, that `p` is one, and that no positive `q` below `p` is, which is the form
 * `TRIANGULAR_LEAST_PERIOD` already had, so its clauses are premises here as they stand.
 * `docs/adr/0098` is the decision, with the count of published statements it was taken on.
 *
 * Not a development: it declares nothing, and `Complex` publishes what it proves, beside
 * [[Triangular]] and before `RuleThirty`, which reads it.
 *
 * == What the statements say ==
 *
 * `PERIOD_DIFFERENCE`: if `p` and `p + q` are periods, `q` is. The difference is written as a sum,
 * because subtraction on `num` is truncated. `PERIOD_MULTIPLE`: every multiple of a period is one.
 * `PERIOD_GCD`: the greatest common divisor of two periods is one. `LEAST_PERIOD_EXISTS`: a
 * sequence with a positive period has a least one. `LEAST_PERIOD_DIVIDES`: the least period
 * divides every period. `LEAST_PERIOD_PRIME_POW`: where a power of a prime is a period, the least
 * period is a power of that prime, with an exponent no larger.
 *
 * == The cases at the edge ==
 *
 * `0` is a period of every sequence, which is why a least period is asked to be positive and why
 * `LEAST_PERIOD_DIVIDES` holds at the period `0`, which everything divides. `PERIOD_GCD` needs one
 * of the two not zero, because `NUM_GCD 0 0` is a choice nothing decides. A sequence with no
 * positive period, `f t = t` for one, satisfies no premise that asks for one, and nothing here
 * says it has a least period.
 *
 * These are periods from the start of the sequence. A sequence that repeats only from some point on
 * has no positive period in this sense, and nothing here is about it.
 */
private[theories] object Periods {

  type R[A] = Either[LogicError, A]

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)
  private val Sequences: Type = Type.fun(Numbers, TyVar(Classical.TypeVariable))

  /** `p` is a period of the sequence whose value at `t` is `value(t)`. */
  private[theories] def period(value: String => String, p: String): String =
    s"(!t:num. (${value(s"t + $p")}) = (${value("t")}))"

  /** No positive number below `p` is a period of the sequence. */
  private[theories] def noneBelow(value: String => String, p: String): String =
    s"(!r:num. 0 < r /\\ r < $p ==> ~${period(value, "r")})"

  /** The least period of the sequence is `base^i`, for some `i <= e`. */
  private[theories] def leastIsPower(value: String => String, base: String, e: String): String =
    s"?i:num. i <= $e /\\ ${period(value, s"NUM_POW $base i")} /\\ ${noneBelow(value, s"NUM_POW $base i")}"

  private val F: String => String = t => s"(f:num->'a) ($t)"

  private def least(p: String): String = s"0 < $p /\\ ${period(F, p)} /\\ ${noneBelow(F, p)}"

  /** What `Complex` publishes from here, as the text a person checks it by. */
  val Statements: Vector[(String, String)] = Vector(
    "PERIOD_DIFFERENCE" -> s"!f:num->'a. !p:num. !q:num. ${period(F, "p")} /\\ ${period(F, "(p + q)")} ==> ${period(F, "q")}",
    "PERIOD_MULTIPLE" -> s"!f:num->'a. !p:num. !k:num. ${period(F, "p")} ==> ${period(F, "p * k")}",
    "PERIOD_GCD" ->
      s"!f:num->'a. !p:num. !q:num. (~(p = 0) \\/ ~(q = 0)) /\\ ${period(F, "p")} /\\ ${period(F, "q")} ==> ${period(F, "NUM_GCD p q")}",
    "LEAST_PERIOD_EXISTS" -> s"!f:num->'a. !p:num. 0 < p /\\ ${period(F, "p")} ==> ?q:num. ${least("q")}",
    "LEAST_PERIOD_DIVIDES" -> s"!f:num->'a. !p:num. !q:num. (0 < p /\\ ${period(F, "p")} /\\ ${period(F, "p")}) /\\ ${period(F, "q")} ==> NUM_DIVIDES p q",
    "LEAST_PERIOD_PRIME_POW" ->
      s"!f:num->'a. !p:num. !e:num. NUM_PRIME p /\\ ${period(F, "NUM_POW p e")} ==> ${leastIsPower(F, "p", "e")}"
  )

  private val Order: Vector[(String, Proofs => R[Kernel.Thm])] = Vector(
    "PERIOD_DIFFERENCE" -> (_.difference),
    "PERIOD_MULTIPLE" -> (_.multiple),
    "PERIOD_GCD" -> (_.gcd),
    "LEAST_PERIOD_EXISTS" -> (_.exists),
    "LEAST_PERIOD_DIVIDES" -> (_.divides),
    "LEAST_PERIOD_PRIME_POW" -> (_.primePower)
  )

  /** The facts [[Statements]] names, derived with `kit`. */
  def prove(kit: ComplexKit, semiring: Semiring): R[Map[String, Kernel.Thm]] = {
    val steps = new NumberSteps(kit, semiring)
    ComplexKit.derive(Order, Statements, Map.empty)(known => new Proofs(kit, steps, known))
  }

  private final class Proofs(val kit: ComplexKit, val steps: NumberSteps, known: Map[String, Kernel.Thm]) {
    import kit.*
    import steps.*

    private val fv = Term.variable("f", Sequences)
    private val pv = Term.variable("p", Numbers)
    private val qv = Term.variable("q", Numbers)
    private val rv = Term.variable("r", Numbers)
    private val tv = Term.variable("t", Numbers)
    private val kv = Term.variable("k", Numbers)
    private val ev = Term.variable("e", Numbers)

    private val P = "(p:num)"; private val Q = "(q:num)"; private val T = "(t:num)"; private val R = "(r:num)"

    /**
     * A fact of this file at `f` itself, before its numbers are found by matching: the matcher does
     * not decide a function variable applied to a sum.
     */
    private def ofF(name: String): R[Kernel.Thm] = rules.spec(fv, known(name))

    /** `f a = f b` from `a = b`. */
    private def under(equation: Kernel.Thm): R[Kernel.Thm] = Conv.apTerm(fv, equation)

    /** `f (t + p + q) = f (t + q) = f t`, read from its middle: the first by the period `p` at `t + q`, the whole by `p + q`. */
    def difference: R[Kernel.Thm] =
      for {
        held <- assumed(s"${period(F, P)} /\\ ${period(F, s"($P + $Q)")}")
        both <- split(held._2)
        shifted <- at(both(0), s"${F(s"$T + $Q + $P")} = ${F(s"$T + $Q")}").flatMap(Conv.sym)
        regrouped <- num(s"$T + $Q + $P = $T + ($P + $Q)").flatMap(under)
        whole <- at(both(1), s"${F(s"$T + ($P + $Q)")} = ${F(T)}")
        out <- trans(shifted, regrouped, whole).flatMap(gen(_, tv)).flatMap(rules.disch(held._1, _)).flatMap(gen(_, fv, pv, qv))
      } yield out

    /** By induction on the multiple: one more period added after the ones already there. */
    def multiple: R[Kernel.Thm] =
      for {
        held <- assumed(period(F, P))
        body <- prop(period(F, s"$P * (k:num)"))
        proved <- induct(kv, body)(
          _ =>
            num(s"$T + $P * 0 = $T").flatMap(under).flatMap(gen(_, tv)),
          (kk, hyp, _) => {
            val K = v(kk.name)
            for {
              regrouped <- num(s"$T + $P * SUC $K = $T + $P * $K + $P").flatMap(under)
              last <- at(held._2, s"${F(s"$T + $P * $K + $P")} = ${F(s"$T + $P * $K")}")
              before <- at(hyp, s"${F(s"$T + $P * $K")} = ${F(T)}")
              out <- trans(regrouped, last, before).flatMap(gen(_, tv))
            } yield out
          }
        )
        out <- rules.spec(kv, proved).flatMap(rules.disch(held._1, _)).flatMap(gen(_, fv, pv, kv))
      } yield out

    /**
     * Bezout over `num` is `p x = q y + g` or `q x = p y + g`, with no subtraction in it. Either way
     * the two products are periods and `g` is their difference.
     */
    def gcd: R[Kernel.Thm] = {
      val G = s"NUM_GCD $P $Q"
      for {
        held <- assumed(s"(~($P = 0) \\/ ~($Q = 0)) /\\ ${period(F, P)} /\\ ${period(F, Q)}")
        parts <- split(held._2)
        bezout <- at(fact("NUM_BEZOUT"), s"~($P = 0) \\/ ~($Q = 0) ==> ?x:num. ?y:num. $P * x = $Q * y + $G \\/ $Q * x = $P * y + $G")
          .flatMap(mp(_, parts(0)))
        times = (own: Kernel.Thm, a: String, x: String) =>
          at(ofF("PERIOD_MULTIPLE"), s"${period(F, a)} ==> ${period(F, s"$a * $x")}").flatMap(mp(_, own))
        side = (a: String, ownA: Kernel.Thm, b: String, ownB: Kernel.Thm) =>
          for {
            equation <- assumed(s"$a * (x:num) = $b * (y:num) + $G")
            larger <- times(ownA, a, "(x:num)").flatMap(rw(equation._2, _))
            smaller <- times(ownB, b, "(y:num)")
            both <- conj(smaller, larger)
            out <- at(ofF("PERIOD_DIFFERENCE"),
              s"${period(F, s"$b * (y:num)")} /\\ ${period(F, s"($b * (y:num) + $G)")} ==> ${period(F, G)}").flatMap(mp(_, both))
          } yield out
        proved <- choose(bezout, "x") { (_, inner) =>
          choose(inner, "y") { (_, either) =>
            for {
              first <- side(P, parts(1), Q, parts(2))
              second <- side(Q, parts(2), P, parts(1))
              out <- rules.disjElim(either, first, second)
            } yield out
          }
        }
        out <- rules.disch(held._1, proved).flatMap(gen(_, fv, pv, qv))
      } yield out
    }

    /** `NUM_LEAST` at the positive periods. */
    def exists: R[Kernel.Thm] = {
      val Positive = (x: String) => s"0 < $x /\\ ${period(F, x)}"
      for {
        held <- assumed(Positive(P))
        predicate <- predicateOf(s"?m:num. ${Positive("m")}")
        some <- introduce(predicate, pv, held._2)
        found <- fact("NUM_LEAST").flatMap(rules.spec(predicate, _)).flatMap(beta).flatMap(mp(_, some))
        wanted <- predicateOf(s"?q:num. ${least("q")}")
        proved <- choose(found, "q") { (q, inst) =>
          for {
            holds <- rules.conjElim1(inst).flatMap(split)
            before <- rules.conjElim2(inst)
            none <- for {
              range <- assumed(s"0 < $R /\\ $R < $Q")
              bounds <- split(range._2)
              also <- assumed(period(F, R))
              refused <- at(before, s"$R < $Q ==> ~(${Positive(R)})").flatMap(mp(_, bounds(1)))
              contra <- conj(bounds(0), also._2).flatMap(rules.notElim(refused, _))
              out <- rules.notIntro(also._1, contra).flatMap(rules.disch(range._1, _)).flatMap(gen(_, rv))
            } yield out
            all <- conjs(holds(0), holds(1), none)
            out <- introduce(wanted, q, all)
          } yield out
        }
        out <- rules.disch(held._1, proved).flatMap(gen(_, fv, pv))
      } yield out
    }

    /**
     * The greatest common divisor of the least period `p` and a period `q` is a period, positive
     * because it divides `p`, and at most `p`. Below `p` it would be one too early, so it is `p`,
     * and it divides `q`.
     */
    def divides: R[Kernel.Thm] = {
      val G = s"NUM_GCD $P $Q"
      for {
        held <- assumed(s"${least(P)} /\\ ${period(F, Q)}")
        parts <- split(held._2)
        (positive, own, none, other) = (parts(0), parts(1), parts(2), parts(3))
        nonzero <- for {
          zero <- assumed(s"$P = 0")
          below <- rw(zero._2, positive)
          contra <- at(fact("NUM_LT_IRREFL"), "~((0:num) < 0)").flatMap(rules.notElim(_, below))
          out <- rules.notIntro(zero._1, contra)
        } yield out
        guard <- prop(s"~($Q = 0)").flatMap(rules.disjIntro1(_, nonzero))
        guarded = (claim: String, name: String) => at(fact(name), s"~($P = 0) \\/ ~($Q = 0) ==> $claim").flatMap(mp(_, guard))
        left <- guarded(s"NUM_DIVIDES ($G) $P", "NUM_GCD_DIVIDES_LEFT")
        right <- guarded(s"NUM_DIVIDES ($G) $Q", "NUM_GCD_DIVIDES_RIGHT")
        common <- conjs(guard, own, other).flatMap(all =>
          at(ofF("PERIOD_GCD"), s"(~($P = 0) \\/ ~($Q = 0)) /\\ ${period(F, P)} /\\ ${period(F, Q)} ==> ${period(F, G)}").flatMap(mp(_, all)))
        atMost <- for {
          either <- at(fact("NUM_DIVIDES_LE"), s"NUM_DIVIDES ($G) $P ==> $G <= $P \\/ $P = 0").flatMap(mp(_, left))
          bound <- assumed(s"$G <= $P")
          zero <- assumed(s"$P = 0")
          absurd <- rules.notElim(nonzero, zero._2).flatMap(rules.falsityElim(bound._1, _))
          out <- rules.disjElim(either, bound._2, absurd)
        } yield out
        gcdPositive <- for {
          zero <- assumed(s"$G = 0")
          byZero <- rw(zero._2, left)
          vanishes <- at(fact("NUM_ZERO_DIVIDES"), s"NUM_DIVIDES 0 $P = ($P = 0)").flatMap(e => LogicError.lift(Kernel.eqMp(e, byZero)))
          contra <- rules.notElim(nonzero, vanishes)
          out <- rules.notIntro(zero._1, contra).flatMap(positiveOf(_, s"($G)"))
        } yield out
        notBelow <- for {
          below <- assumed(s"$G < $P")
          refused <- conj(gcdPositive, below._2).flatMap(range =>
            at(none, s"0 < $G /\\ $G < $P ==> ~${period(F, G)}").flatMap(mp(_, range)))
          contra <- rules.notElim(refused, common)
          out <- rules.notIntro(below._1, contra)
        } yield out
        atLeast <- at(fact("NUM_LE_OF_NOT_LT"), s"~($G < $P) ==> $P <= $G").flatMap(mp(_, notBelow))
        same <- conj(atMost, atLeast).flatMap(both =>
          at(fact("NUM_LE_ANTISYM"), s"$G <= $P /\\ $P <= $G ==> $G = $P").flatMap(mp(_, both)))
        out <- rw(same, right).flatMap(rules.disch(held._1, _)).flatMap(gen(_, fv, pv, qv))
      } yield out
    }

    /** A positive period gives a least one, the least one divides `p^e`, and `NUM_DIVIDES_PRIME_POW` says what divides `p^e`. */
    def primePower: R[Kernel.Thm] = {
      val E = "(e:num)"; val Pow = s"NUM_POW $P $E"
      for {
        held <- assumed(s"NUM_PRIME $P /\\ ${period(F, Pow)}")
        parts <- split(held._2)
        above <- at(fact("NUM_PRIME_ABOVE_ONE"), s"NUM_PRIME $P ==> SUC 0 < $P").flatMap(mp(_, parts(0)))
        positive <- numLinText(Seq(above), s"0 < $P").flatMap(b =>
          at(fact("NUM_POW_POSITIVE"), s"0 < $P ==> 0 < $Pow").flatMap(mp(_, b)))
        found <- conj(positive, parts(1)).flatMap(both =>
          at(ofF("LEAST_PERIOD_EXISTS"), s"0 < $Pow /\\ ${period(F, Pow)} ==> ?q:num. ${least("q")}").flatMap(mp(_, both)))
        wanted <- predicateOf(leastIsPower(F, P, E))
        proved <- choose(found, "q") { (_, inst) =>
          for {
            clauses <- split(inst)
            premises <- conjs(clauses(0), clauses(1), clauses(2), parts(1))
            divides <- at(ofF("LEAST_PERIOD_DIVIDES"), s"${least(Q)} /\\ ${period(F, Pow)} ==> NUM_DIVIDES $Q ($Pow)").flatMap(mp(_, premises))
            power <- conj(parts(0), divides).flatMap(both =>
              at(fact("NUM_DIVIDES_PRIME_POW"), s"NUM_PRIME $P /\\ NUM_DIVIDES $Q ($Pow) ==> ?i:num. i <= $E /\\ $Q = NUM_POW $P i").flatMap(mp(_, both)))
            out <- choose(power, "i") { (i, holds) =>
              for {
                bound <- rules.conjElim1(holds)
                equal <- rules.conjElim2(holds)
                periodic <- rw(equal, clauses(1))
                none <- rw(equal, clauses(2))
                all <- conjs(bound, periodic, none)
                out <- introduce(wanted, i, all)
              } yield out
            }
          } yield out
        }
        out <- rules.disch(held._1, proved).flatMap(gen(_, fv, pv, ev))
      } yield out
    }
  }
}
