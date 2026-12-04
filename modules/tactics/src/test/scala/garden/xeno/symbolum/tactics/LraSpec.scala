package garden.xeno.symbolum.tactics

import java.nio.charset.StandardCharsets
import java.nio.file.Files

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import garden.xeno.symbolum.kernel.{Kernel, Term}
import garden.xeno.symbolum.logic.{BoundReached, LogicError}
import garden.xeno.symbolum.theories.{Chain, Linarith}

/**
 * `lra`: arguments over propositional atoms and linear comparisons of the reals, proved by lazy SMT.
 *
 * Each proof is checked as a kernel theorem with no hypotheses whose conclusion is the goal as
 * written, which is the promise the method makes. Each kind of goal the loop handles differently
 * has its own case: one theory lemma, two, a disequality split, a contradictory premise set, a
 * Boolean equation. The refusals sit beside them, because a procedure refusing everything would pass
 * every assertion that something is refused: a false goal refused with a countermodel that decides
 * it, a true goal outside the fragment refused **without** claiming to decide it, and the bound.
 */
class LraSpec extends AnyFlatSpec with Matchers {

  private val chain: Chain = Chain.standard

  private lazy val linarith: Linarith =
    Linarith.construct(chain.order).fold(error => fail(error.message), identity)

  private def lra(rounds: Int = Lra.Rounds): Lra = Lra(linarith, chain.classical, chain.widest.logic, rounds)

  private def goal(text: String): Term =
    chain.widest.proposition(text).fold(error => fail(s"$text does not read: ${error.message}"), identity)

  /** The goal proved, as a kernel theorem resting on nothing and concluding the goal itself. */
  private def proved(text: String, rounds: Int = Lra.Rounds): Kernel.Thm = {
    val claim = goal(text)
    lra(rounds).prove(claim) match {
      case Left(refusal) => fail(s"$text was refused: ${refusal.render(chain.widest.show)}")
      case Right(theorem) =>
        theorem.hypotheses shouldBe empty
        theorem.conclusion shouldBe claim
        theorem
    }
  }

  private def refused(text: String, rounds: Int = Lra.Rounds): TacticError =
    lra(rounds).prove(goal(text)).fold(identity, theorem => fail(s"$text was proved: ${chain.widest.show(theorem.conclusion)}"))

  /* ------------------------------------------------------------------- proofs */

  private val argument =
    "!chunks:real gpu_gb:real fast:bool. chunks = 2200000 ==> gpu_gb <= 4 ==> " +
      "((1000000 < chunks /\\ gpu_gb <= 4) ==> ~fast) ==> ~fast"

  "lra" should "prove an argument whose conclusion needs one fact of the arithmetic" in {
    proved(argument)
    // The control: neither procedure it combines takes the goal alone, which is why it exists.
    linarith.prove(goal(argument)).isLeft shouldBe true
    garden.xeno.symbolum.logic.Propositional.over(chain.classical, chain.widest.logic).prove(goal(argument)).isLeft shouldBe true
  }

  it should "learn as many theory lemmas as the goal needs, and stop at the bound with the bound named" in {
    // Two comparisons the propositional skeleton leaves free, each settled by its own lemma.
    val two = "!x:real y:real p:bool q:bool. x = 3 ==> y <= x ==> (x < 5 ==> p) ==> (y < 4 ==> q) ==> p /\\ q"
    proved(two)
    proved(two, rounds = 2)
    refused(two, rounds = 1) match {
      case FromLogic(BoundReached(limit, reached, allowed, _)) =>
        limit shouldBe Lra.Limit
        reached shouldBe 1
        allowed shouldBe 1
      case other => fail(s"expected the bound, got ${other.message}")
    }
  }

  it should "split a disequality into its two orders" in {
    proved("!x:real. ~(x = 2) ==> 2 <= x ==> 2 < x")
    proved("!x:real y:real. ~(x = y) ==> x <= y ==> (x < y ==> p) ==> p")
    // The control: without the disequality the strict conclusion does not follow.
    refused("!x:real. 2 <= x ==> 2 < x")
  }

  it should "prove that a contradictory premise set implies falsity" in {
    proved("!chunks:real. chunks = 2200000 ==> chunks < 1000000 ==> F")
    proved("!x:real p:bool. (p ==> x < 0) ==> p ==> 0 < x ==> F")
    proved("!x:real y:real. x < y ==> y < x + 1 ==> ~(x < y) \\/ F ==> F")
  }

  it should "read an equation between propositions by what it means" in {
    proved("!x:real p:bool. (p <=> x < 1) ==> 2 <= x ==> ~p")
    proved("!x:real p:bool. (p <=> x < 1) ==> x = 0 ==> p")
  }

  /* ------------------------------------------------------------------ refusals */

  "A goal that is false" should "be refused with the assignment that falsifies it, as a decision" in {
    // Free variables, because a bound variable has no name in a term and the assignment would
    // print it as the printer names a binder; a free one keeps the name the caller wrote.
    val refusal = refused("x:real <= 4 ==> (3 < x ==> fast) ==> fast")
    refusal match {
      case SurvivingAssignment(_, assignment, theory, _, faithful) =>
        faithful shouldBe true
        theory shouldBe defined
        assignment.map { case (atom, value) => chain.widest.show(atom) -> value }.toMap should contain("fast" -> false)
      case other => fail(s"expected an assignment, got ${other.message}")
    }
    TacticError.standing(refusal) shouldBe Some(LogicError.Standing.Decided)
    refusal.render(chain.widest.show) should include("so the goal is false there")
    Remedy.of(refusal) shouldBe a[Settled]
  }

  it should "be refused as a decision when it fails without any arithmetic" in {
    val refusal = refused("!p:bool q:bool. (p ==> q) ==> q")
    refusal shouldBe a[SurvivingAssignment]
    TacticError.standing(refusal) shouldBe Some(LogicError.Standing.Decided)
  }

  "A true goal outside the fragment" should "be refused without being called false" in {
    // `f x` and `f y` are two unknowns here, so the assignment survives; with `x = y` the goal is
    // true, and the refusal must say it is about the reading rather than about the goal.
    val refusal = refused("!f:real->real x:real y:real. f x < 1 ==> 2 < f y ==> x = y ==> F")
    refusal match {
      case SurvivingAssignment(_, _, _, _, faithful) => faithful shouldBe false
      case other => fail(s"expected an assignment, got ${other.message}")
    }
    TacticError.standing(refusal) shouldBe Some(LogicError.Standing.Unread)
    refusal.render(chain.widest.show) should include("not about the goal")
    TacticError.decided(Left(refusal)) shouldBe false
  }

  /* ---------------------------------------------------------- the proof language */

  "The method lra" should "check in a document, with facts named by from" in {
    val report = Elaborate.standard.check(
      s"""theorem ARGUMENT : $argument by lra
         |theorem FROM : !x:real. x = 2200000 ==> 1000000 < x
         |proof
         |  fix x
         |  assume h
         |  show 1000000 < x by lra from h
         |qed
         |theorem WRONG : !x:real fast:bool. x <= 4 ==> (3 < x ==> fast) ==> fast by lra""".stripMargin)
    withClue(report.render) {
      report.entries.map(entry => entry.name -> entry.status) shouldBe Vector(
        "ARGUMENT" -> Elaborate.Status.Proved,
        "FROM" -> Elaborate.Status.Proved,
        "WRONG" -> Elaborate.Status.Incomplete
      )
      report.entries.last.problems.head.reason should include("so the goal is false there")
    }
  }

  it should "be reported proved by the checker command's JSON" in {
    val directory = Files.createTempDirectory("symbolum-lra-")
    val file = directory.resolve("Argument.sym")
    try {
      Files.write(file, s"theorem ARGUMENT : $argument by lra\n".getBytes(StandardCharsets.UTF_8))
      val checked = Check.run(Vector("--json", file.toString), Elaborate.standard)
      withClue(checked.out.mkString("\n")) {
        checked.status shouldBe 0
        checked.out should have size 1
        checked.out.head should include("\"name\":\"ARGUMENT\"")
        checked.out.head should include("\"status\":\"proved\"")
      }
    } finally {
      Files.deleteIfExists(file)
      Files.deleteIfExists(directory)
      ()
    }
  }
}
