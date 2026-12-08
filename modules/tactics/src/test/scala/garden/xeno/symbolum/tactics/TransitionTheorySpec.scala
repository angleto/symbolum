package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * The steps and methods a theory of a transition system asked of the language, each a true claim
 * the checker refused before `docs/adr/0084`, written as the smallest document that shows it.
 *
 * They were found writing one such theory, whose state is a datatype and whose properties are
 * invariants of each operation, and they are the ones whose workaround cost the most lines: a
 * propositional step sent to an arithmetic procedure by its shape, an equation that could be used
 * in one direction only and only on the goal, a lemma that could be cited but not applied to
 * anything, a negation that could not be assumed, an equality the propositional reading saw as an
 * atom, and an existential opened one variable at a time.
 *
 * Every positive case sits beside the input that would make it vacuous: a claim that is false, a
 * step written the old way where the old way does not reach, or an argument of the wrong kind. A
 * checker that accepted everything would pass the first half and fail the second.
 */
class TransitionTheorySpec extends AnyFlatSpec with Matchers {
  import Elaborate.{Report, Status}

  private lazy val elaborate: Elaborate = Elaborate.standard

  private def check(text: String): Report = {
    val report = elaborate.check(text.stripMargin)
    report.syntax shouldBe empty
    report
  }

  private def entry(report: Report, name: String): Elaborate.Entry =
    report.entries.find(_.name == name).getOrElse(fail(s"no declaration $name in ${report.render}"))

  private def proved(report: Report, name: String): Unit = {
    val found = entry(report, name)
    withClue(found.problems.map(p => s"line ${p.line}: ${p.reason}").mkString("\n")) {
      found.status shouldBe Status.Proved
    }
  }

  private def refused(report: Report, name: String): Vector[String] = {
    val found = entry(report, name)
    found.status should not be Status.Proved
    found.problems.map(_.reason)
  }

  /* ------------------------------------------------------------------ auto */

  "`auto`" should "settle a tautology whose atoms are applications or equations, which no procedure's shape claims" in {
    val report = check(
      """theorem A3 : !d:num -> bool. !e:num -> bool. !t:num. ~d t ==> ~e t ==> ~d t /\ ~e t by auto
        |theorem A7 : !u:num. !x:num. !m:bool. (u = x \/ m) ==> ~(u = x) ==> m by auto
        |theorem NOT_A_TAUTOLOGY : !d:num -> bool. !t:num. ~d t ==> d t by auto
        |""")
    proved(report, "A3")
    proved(report, "A7")
    refused(report, "NOT_A_TAUTOLOGY") should not be empty
  }

  it should "read an equation between propositions as their equivalence" in {
    val report = check(
      """theorem G6 : !a:bool. !b:bool. (a = b) ==> a ==> b by auto
        |theorem G6_FROM : !a:bool. !b:bool. (a = b) ==> a ==> b
        |proof
        |  fix a b
        |  assume h ha
        |  by auto from h, ha
        |qed
        |theorem NOT_EQUIVALENT : !a:bool. !b:bool. (a ==> b) ==> a = b by auto
        |""")
    proved(report, "G6")
    proved(report, "G6_FROM")
    refused(report, "NOT_EQUIVALENT") should not be empty
  }

  it should "use an equation it was given on both sides of the goal, under a function" in {
    val report = check(
      """theorem G8 : !a:num. !b:num. !f:num -> num. a = b ==> f b = f a by auto
        |theorem G8_PROP : !a:num. !b:num. !p:num -> bool. a = b ==> p a ==> p b by auto
        |theorem NOT_INJECTIVE : !a:num. !b:num. !f:num -> num. f a = f b ==> a = b by auto
        |""")
    proved(report, "G8")
    proved(report, "G8_PROP")
    refused(report, "NOT_INJECTIVE") should not be empty
  }

  /* ------------------------------------------------------------------ arith */

  "`arith`" should "settle the denial of a comparison of naturals" in {
    val report = check(
      """theorem G2 : ~((1:num) = 0) by arith
        |theorem NOT_BELOW : !x:num. ~(x + 1 <= x) by arith
        |theorem NOT_LESS : !x:num. !y:num. x <= y ==> ~(y < x) by arith
        |theorem FALSE_DENIAL : !x:num. ~(x = x + 0) by arith
        |""")
    proved(report, "G2")
    proved(report, "NOT_BELOW")
    proved(report, "NOT_LESS")
    refused(report, "FALSE_DENIAL") should not be empty
  }

  /* ------------------------------------------------------------------ rewrite */

  // In both theorems below the goal never mentions `f x`, so rewriting the goal from left to right
  // with `h` has nothing to do: the reversal, or the rewrite inside `k`, is what proves it.
  private val equationUnderAFunction =
    "!f:num -> num. !g:num -> bool. !x:num. !y:num. f x = y ==> g (f x) ==> g y"

  "`rewrite`" should "rewrite from right to left with `<-`" in {
    val report = check(
      s"""theorem BACKWARDS : $equationUnderAFunction
         |proof
         |  fix f g x y
         |  assume h k
         |  rewrite <- h
         |  by exact k
         |qed
         |theorem FORWARDS : $equationUnderAFunction
         |proof
         |  fix f g x y
         |  assume h k
         |  rewrite h
         |  by exact k
         |qed
         |theorem AS_METHOD : $equationUnderAFunction
         |proof
         |  fix f g x y
         |  assume h k
         |  by rewrite <- h then exact k
         |qed
         |""")
    proved(report, "BACKWARDS")
    proved(report, "AS_METHOD")
    refused(report, "FORWARDS") should not be empty
  }

  it should "rewrite inside a fact of the proof with `at`" in {
    val report = check(
      s"""theorem INSIDE : $equationUnderAFunction
         |proof
         |  fix f g x y
         |  assume h k
         |  rewrite h at k
         |  by exact k
         |qed
         |theorem NOT_A_FACT : $equationUnderAFunction
         |proof
         |  fix f g x y
         |  assume h k
         |  rewrite h at nothing
         |  by exact k
         |qed
         |""")
    proved(report, "INSIDE")
    refused(report, "NOT_A_FACT").mkString should include("nothing")
  }

  /* ------------------------------------------------------------------ application */

  "A fact" should "be a lemma applied to terms, written after its name" in {
    val report = check(
      """theorem L0 : !n:num. n <= n + 1 by arith
        |theorem AT_THREE : (3:num) <= 4 by arith from L0 3
        |theorem UNAPPLIED : (3:num) <= 4 by arith from L0
        |theorem WRONG_TYPE : (3:num) <= 4 by arith from L0 T
        |theorem PARENTHESISED : !k:num. k + 1 <= k + 2 by arith from L0 (k + 1)
        |""")
    proved(report, "AT_THREE")
    refused(report, "UNAPPLIED") should not be empty
    refused(report, "WRONG_TYPE") should not be empty
    proved(report, "PARENTHESISED")
  }

  it should "be a lemma applied to facts, its premises discharged by them" in {
    val report = check(
      """theorem L1 : !a:num. !b:num. a < b ==> a <= b by arith
        |theorem L2 : !a:num. !b:num. !c:num. a <= b ==> b <= c ==> a <= c by arith
        |theorem FORWARD : !x:num. !y:num. x < y ==> x <= y
        |proof
        |  fix x y
        |  assume h
        |  by exact L1 h
        |qed
        |theorem MIXED : !x:num. !y:num. !z:num. x < y ==> y <= z ==> x <= z
        |proof
        |  fix x y z
        |  assume h k
        |  have hx : x <= y by exact L1 h
        |  by exact L2 x y z hx k
        |qed
        |theorem WRONG_PREMISE : !x:num. !y:num. y < x ==> x <= y
        |proof
        |  fix x y
        |  assume h
        |  by exact L1 h
        |qed
        |""")
    proved(report, "FORWARD")
    proved(report, "MIXED")
    refused(report, "WRONG_PREMISE") should not be empty
  }

  /* ------------------------------------------------------------------ assume, obtain */

  "`assume`" should "introduce the proposition a negation denies, leaving falsity to prove" in {
    val report = check(
      """theorem CONTRAPOSITIVE : !p:bool. !q:bool. (p ==> q) ==> ~q ==> ~p
        |proof
        |  fix p q
        |  assume h k hp
        |  by auto from h, k, hp
        |qed
        |theorem NOT_A_NEGATION : !p:bool. p ==> p
        |proof
        |  fix p
        |  assume h k
        |  by exact h
        |qed
        |""")
    proved(report, "CONTRAPOSITIVE")
    refused(report, "NOT_A_NEGATION").mkString should include("assume k")
  }

  "`obtain`" should "open several existentials at once, the last name the hypothesis" in {
    val report = check(
      """theorem BOTH : (?a:num. ?b:num. a + b = 1) ==> ?c:num. c <= 1
        |proof
        |  assume e
        |  obtain a b h from e
        |  witness a
        |  by arith from h
        |qed
        |theorem TOO_MANY : (?a:num. a = 1) ==> ?c:num. c <= 1
        |proof
        |  assume e
        |  obtain a b h from e
        |  witness a
        |  by arith from h
        |qed
        |""")
    proved(report, "BOTH")
    refused(report, "TOO_MANY") should not be empty
  }

  /* ------------------------------------------------------------------ cases from an applied fact */

  "`cases NAME from FACT`" should "split a disjunction a fact gives once it is applied, as every other step reads a fact" in {
    val report = check(
      """datatype tok = TA | TB num
        |theorem BY_CASES : !x:tok. x = TA \/ (?n:num. x = TB n)
        |proof
        |  fix x
        |  cases h from TOK_CASES x
        |  case left:
        |    left
        |    by exact h
        |  case right:
        |    right
        |    by exact h
        |  end
        |qed
        |theorem AT_A_TERM : TB 0 = TA \/ (?n:num. TB 0 = TB n)
        |proof
        |  cases h from TOK_CASES (TB (0:num))
        |  case left:
        |    left
        |    by exact h
        |  case right:
        |    right
        |    by exact h
        |  end
        |qed
        |theorem NOT_APPLIED : !x:tok. x = TA \/ (?n:num. x = TB n)
        |proof
        |  fix x
        |  cases h from TOK_CASES
        |  case left:
        |    left
        |    by exact h
        |  case right:
        |    right
        |    by exact h
        |  end
        |qed
        |""")
    proved(report, "BY_CASES")
    proved(report, "AT_A_TERM")
    refused(report, "NOT_APPLIED").mkString should include("disjunction")
  }

  /* ------------------------------------------------------------------ simp and COND */

  "`simp`" should "take COND apart at a decided guard, at any type, and leave it at an undecided one" in {
    val report = check(
      """theorem HIDDEN : !a:num. !b:num. COND F a 0 = COND F b 0 by simp
        |theorem SHOWN : !a:real. !b:real. COND T a b = a by simp
        |theorem BY_THE_GUARD : !p:bool. !n:num. p ==> COND p (n + 1) 0 = n + 1
        |proof
        |  fix p n
        |  assume h
        |  by simp [h]
        |qed
        |theorem UNDECIDED : !p:bool. !a:num. !b:num. COND p a b = a by simp
        |""")
    proved(report, "HIDDEN")
    proved(report, "SHOWN")
    proved(report, "BY_THE_GUARD")
    refused(report, "UNDECIDED") should not be empty
  }

  "`simp`" should "close a comparison of naturals whose two sides it has made the same, and only that" in {
    val report = check(
      """theorem SAME : !p:bool. !n:num. p ==> COND p 1 0 + n <= 1 + n
        |proof
        |  fix p n
        |  assume h
        |  by simp [h]
        |qed
        |theorem STRICT : !n:num. ~(n + 0 < n) by simp
        |theorem NOT_THE_SAME : !n:num. n <= n + 1 by simp
        |""")
    proved(report, "SAME")
    proved(report, "STRICT")
    refused(report, "NOT_THE_SAME") should not be empty
  }

  /* ------------------------------------------------------------------ facts as written */

  "A fact" should "be refused by what is wrong with how it is written" in {
    def malformed(method: String): String = {
      val report = elaborate.check(s"theorem X : T\nproof\n  by $method\nqed\n")
      withClue(report.render) { report.syntax should not be empty }
      report.syntax.map(_.reason).mkString("\n")
    }
    malformed("exact L (x") should include("parentheses that do not balance")
    malformed("exact L )") should include("parentheses that do not balance")
    malformed("exact L x+1") should include("`x+1` in `L x+1` is neither a name nor a numeral")
    malformed("exact (x) L") should include("`(x)` is not a name")
    malformed("rewrite h (a) at g") should include("`rewrite ... at h` rewrites a fact of the proof")
  }

  "A rewriting that would not settle" should "be refused before it runs, and a `simp` over a fact nobody holds by name" in {
    val report = check(
      """theorem BY_REWRITE : !f:num -> num. !a:num. (!n:num. f n = f (f n)) ==> f a = a
        |proof
        |  fix f a
        |  assume h
        |  by rewrite h (a)
        |qed
        |theorem BY_SIMP : !a:num. a = a
        |proof
        |  fix a
        |  by simp [NOBODY_HOLDS_THIS]
        |qed
        |""")
    refused(report, "BY_REWRITE").mkString should include("no rule of which puts its own left side back, found f a = f (f a)")
    refused(report, "BY_SIMP").mkString should include("NOBODY_HOLDS_THIS")
  }
}
