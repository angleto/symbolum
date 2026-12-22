package garden.xeno.symbolum.theories

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*

/**
 * Periods of a sequence as `Complex` publishes them, checked where `ComplexSpec` does not reach.
 *
 * `ComplexSpec` compares every published fact with its text. This reads each text, as the term it
 * is, on sequences computed in `Long`, and then reads it again with one premise taken away, where
 * it has to come out false: a premise whose absence changed nothing would be one the statement
 * does not need, and a reader that could not say false would say nothing when it says true.
 *
 * The sequences are every word of length one to six over two values, 126 of them, repeated for ever,
 * and `t -> t`, which has no positive period. Six is the length the controls need: it is the
 * shortest that two different primes divide, so the shortest at which a period that is no power of a
 * prime has a least period that is not a power of it. `!t` and the bounded quantifiers are read up to
 * [[Horizon]], which is above every period asked about and every sum of two of them, so a clause
 * read true on a repeated word is true. On `t -> t` a clause read false is false for the same
 * reason, a counterexample being one.
 */
class PeriodsSpec extends AnyFlatSpec with Matchers {

  private def force[T](result: Either[LogicError, T]): T =
    result.fold(error => fail(s"unexpected refusal: ${error.message}"), identity)

  private lazy val complex = Chain.standard.complex
  private lazy val logic = complex.logic
  private val Numbers = TyApp(Natural.TypeName, Nil)
  private val fv = Term.variable("f", Type.fun(Numbers, Numbers))
  private val (pv, qv, ev) = (Term.variable("p", Numbers), Term.variable("q", Numbers), Term.variable("e", Numbers))

  /** Above twice the largest period read, which is twelve. */
  private val Horizon = 26L
  private val Largest = 12L

  private val words: Vector[Vector[Long]] =
    (1 to 6).toVector.flatMap(n => (0 until (1 << n)).map(bits => Vector.tabulate(n)(i => ((bits >> i) & 1).toLong)))
  private val repeated: Vector[Long => Long] = words.map(w => (t: Long) => w((t % w.length).toInt))
  private val growing: Long => Long = t => t

  /** The published fact at a sequence of naturals and two numbers, as premises and conclusion. */
  private def opened(name: String, a: FVar, b: Option[FVar]): (Vector[Term], Term) = {
    val general = Kernel.instType(Map(Classical.TypeVariable -> Numbers), force(complex.fact(name)))
    val body = force(logic.rules.specAll(general, fv :: a :: b.toList)).conclusion
    val (premises, conclusion) = logic.destImp(body).getOrElse(fail(s"$name is not an implication"))
    def conjuncts(t: Term): Vector[Term] = logic.destConj(t).map { case (l, r) => l +: conjuncts(r) }.getOrElse(Vector(t))
    (conjuncts(premises), conclusion)
  }

  private def reading(f: Long => Long, numbers: (FVar, Long)*): FiniteReading =
    FiniteReading(logic, Horizon, numbers.toMap, Map(fv -> f))

  private val pairs = for (a <- 0L to Largest; b <- 0L to Largest) yield (a, b)

  /**
   * The statement over every sequence and pair, as (cases whose premises hold, how many of those
   * the conclusion fails at), with the premises at `dropped` left out.
   */
  private def survey(name: String, a: FVar, b: FVar, numbers: Seq[(Long, Long)], dropped: Set[Int] = Set.empty): (Int, Int) = {
    val (premises, conclusion) = opened(name, a, Some(b))
    val kept = premises.zipWithIndex.collect { case (t, i) if !dropped(i) => t }
    val met = for {
      f <- repeated :+ growing
      (x, y) <- numbers
      r = reading(f, a -> x, b -> y)
      if kept.forall(r.holds)
    } yield r.holds(conclusion)
    (met.size, met.count(!_))
  }

  "The facts about periods" should "rest on no axiom beyond choice, eta and infinity" in {
    val chain = Chain.standard
    val three = Set(
      force(chain.classical.axiom(Classical.Choice)).conclusion,
      force(chain.classical.axiom(Classical.Eta)).conclusion,
      force(chain.naturals.axiom(Natural.Infinity)).conclusion
    )
    Periods.Statements.foreach { case (name, _) =>
      withClue(s"$name: ")((Derivation.axiomsOf(force(complex.fact(name))) -- three) shouldBe empty)
    }
  }

  "PERIOD_DIFFERENCE" should "be true of every sequence read, and false without either premise" in {
    val (met, failed) = survey("PERIOD_DIFFERENCE", pv, qv, pairs)
    met should be > 0
    failed shouldBe 0
    survey("PERIOD_DIFFERENCE", pv, qv, pairs, Set(0))._2 should be > 0
    survey("PERIOD_DIFFERENCE", pv, qv, pairs, Set(1))._2 should be > 0
  }

  "PERIOD_MULTIPLE" should "be true of every sequence read, and false without its premise" in {
    val kv = Term.variable("k", Numbers)
    val few = for (a <- 0L to 6L; b <- 0L to 4L) yield (a, b)
    val (met, failed) = survey("PERIOD_MULTIPLE", pv, kv, few)
    met should be > 0
    failed shouldBe 0
    survey("PERIOD_MULTIPLE", pv, kv, few, Set(0))._2 should be > 0
  }

  /** The guard on `0` and `0` cannot be dropped here: the reader refuses `NUM_GCD 0 0`, which nothing decides. */
  "PERIOD_GCD" should "be true of every sequence read, and false where one of the two is no period" in {
    val (met, failed) = survey("PERIOD_GCD", pv, qv, pairs)
    met should be > 0
    failed shouldBe 0
    survey("PERIOD_GCD", pv, qv, pairs, Set(1))._2 should be > 0
    survey("PERIOD_GCD", pv, qv, pairs, Set(2))._2 should be > 0
    an[IllegalArgumentException] should be thrownBy survey("PERIOD_GCD", pv, qv, Seq((0L, 0L)), Set(0))
  }

  /** The least period read by search, without the statement: the positive period no smaller one precedes. */
  private def leastPeriod(f: Long => Long): Option[Long] =
    (1L to Largest).find(q => (0L to Horizon).forall(t => f(t + q) == f(t)))

  "LEAST_PERIOD_EXISTS" should "give the period a search finds, and nothing where there is none" in {
    val (premises, conclusion) = opened("LEAST_PERIOD_EXISTS", pv, None)
    val predicate = logic.destExistsPredicate(conclusion).getOrElse(fail("not an existential"))
    val body = force(LogicError.lift(Term.app(predicate, qv)).flatMap(a => Term.betaReduce(a).toRight(NotOfForm("a redex", a))))
    repeated.foreach { f =>
      val least = leastPeriod(f).getOrElse(fail("a repeated word has a period"))
      premises.forall(reading(f, pv -> least).holds) shouldBe true
      (0L to Largest).filter(q => reading(f, qv -> q).holds(body)) shouldBe Vector(least)
    }
    leastPeriod(growing) shouldBe None
    reading(growing).holds(conclusion) shouldBe false
    (0L to Largest).exists(p => premises.forall(reading(growing, pv -> p).holds)) shouldBe false
    /* zero is a period even there, which is what `0 < p` keeps out */
    reading(growing, pv -> 0L).holds(premises(1)) shouldBe true
  }

  /**
   * Without `0 < p`, `p = 0` satisfies the other three clauses and divides nothing but zero;
   * without the clause that nothing below `p` is a period, `p = 4` and `q = 2` at a word of least
   * period two; without `q` being one, any `q`.
   */
  "LEAST_PERIOD_DIVIDES" should "be true of every sequence read, and false without any one premise" in {
    val (met, failed) = survey("LEAST_PERIOD_DIVIDES", pv, qv, pairs)
    met should be > 0
    failed shouldBe 0
    opened("LEAST_PERIOD_DIVIDES", pv, Some(qv))._1.size shouldBe 4
    (0 to 3).foreach(i => withClue(s"without premise $i: ")(survey("LEAST_PERIOD_DIVIDES", pv, qv, pairs, Set(i))._2 should be > 0))
  }

  /** `6^1` is a period of a word of least period two or three, and neither is a power of six: what primality excludes. */
  "LEAST_PERIOD_PRIME_POW" should "be true of every sequence read, and false of a base that is not prime" in {
    val powers = Seq((2L, 0L), (2L, 1L), (2L, 2L), (2L, 3L), (3L, 0L), (3L, 1L), (3L, 2L), (5L, 1L), (7L, 1L), (6L, 1L), (4L, 1L), (12L, 1L))
    val (met, failed) = survey("LEAST_PERIOD_PRIME_POW", pv, ev, powers)
    met should be > 0
    failed shouldBe 0
    survey("LEAST_PERIOD_PRIME_POW", pv, ev, Seq((6L, 1L)), Set(0))._2 should be > 0
    survey("LEAST_PERIOD_PRIME_POW", pv, ev, powers, Set(1))._2 should be > 0
  }

  /**
   * The clauses `TRIANGULAR_LEAST_PERIOD` states are the premises `LEAST_PERIOD_DIVIDES` takes, as
   * they stand: at the orbit modulo `2^k`, a period `q` is a multiple of the `2^e` it names, with no
   * step between the two but `0 < 2^e`.
   */
  "TRIANGULAR_LEAST_PERIOD" should "be in the form the least period lemmas read" in {
    val text = (s: String) => force(Parser.proposition(complex.theory, complex.notation, s))
    val orbit = (t: String) => s"NUM_MOD ((g:num->num->num) n ($t)) (NUM_POW 2 k)"
    val least = logic.destExistsPredicate(text(Triangular.leastPeriod("(k:num)", "(n:num)").replace("(iterate:num->num->num)", "(g:num->num->num)")))
      .getOrElse(fail("not an existential"))
    val at = force(LogicError.lift(Term.app(least, ev)).flatMap(a => Term.betaReduce(a).toRight(NotOfForm("a redex", a))))
    val clauses = logic.destConj(at).map(_._2).getOrElse(fail("no clauses after the bound"))

    val sequence = force(Parser.term(complex.theory, complex.notation, s"\\t:num. ${orbit("t")}", Type.fun(Numbers, Numbers)))
    val general = Kernel.instType(Map(Classical.TypeVariable -> Numbers), force(complex.fact("LEAST_PERIOD_DIVIDES")))
    val power = force(Parser.term(complex.theory, complex.notation, "NUM_POW 2 (e:num)", Numbers))
    val instance = force(logic.rules.specAll(general, List(sequence, power, qv)))
    val normal = force(Conv.betaNormalise(instance.conclusion).flatMap(eq => LogicError.lift(Kernel.eqMp(eq, instance))))
    val premises = logic.destImp(normal.conclusion).map(_._1).getOrElse(fail("not an implication"))
    val afterPositive = logic.destConj(premises).map(_._2).getOrElse(fail("no clauses after 0 < p"))
    val (periodic, rest) = logic.destConj(afterPositive).getOrElse(fail("no period clause"))
    val (none, _) = logic.destConj(rest).getOrElse(fail("no minimality clause"))
    force(logic.mkConj(periodic, none)) shouldBe clauses
  }
}
