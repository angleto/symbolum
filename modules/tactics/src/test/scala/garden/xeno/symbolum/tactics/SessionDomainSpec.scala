package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.theories.Chain
import java.util.concurrent.atomic.AtomicReference
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * A session that imports a document declaring a domain holds that domain in its one theory: the types
 * and constants declared, the axioms asserted, as a document that imports it does.
 *
 * What is at stake is the argument `Session` rests on, that it holds one theory. A declared constant has
 * no origin, so `p` declared by two documents is one constant to the kernel, and an axiom about it from
 * each proves `F` unless the second declaration is refused. Until 2026-12-25 an import declared nothing,
 * so nothing was there to refuse it.
 *
 * A test of a refusal asserts beside it that the session is what it was, and one of the attack that the
 * two facts it needs are not both held: a refusal that left either behind would read as a refusal.
 */
class SessionDomainSpec extends AnyFlatSpec with Matchers {

  private val Holds: String = "constant p : bool\naxiom HOLDS : p\n"
  private val Fails: String = "constant p : bool\naxiom FAILS : ~p\n"

  private val documents: Map[String, String] = Map(
    "Gate" ->
      """type change
        |constant Ships : change -> bool
        |constant IsRevert : change -> bool
        |define Held := \r:change. ~(Ships r)
        |axiom ARevertShips : !r:change. IsRevert r ==> Ships r
        |""".stripMargin,
    "Left" -> "import Gate\ntheorem LEFT : !r:change. IsRevert r ==> Ships r by exact ARevertShips\n",
    "Right" -> "import Gate\ntheorem RIGHT : !r:change. ~(Ships r) ==> ~(IsRevert r) by settle\n",
    "Holds" -> Holds,
    "Fails" -> Fails,
    "Both" -> "import Holds\nimport Fails sharing p\ntheorem ABSURD : F by auto from HOLDS, FAILS\n",
    "Number" -> "constant p : num\naxiom SMALL : p < 3\n",
    "Defines" -> "define p := (T /\\ T)\n",
    "Plain" -> "define TWICE := \\n:num. n + n\ntheorem TWICE_ZERO : TWICE 0 = 0\nproof\n  rewrite TWICE\n  by arith\nqed\n"
  )

  private lazy val fresh: Session = Session.of(Chain.standard, documents.get)

  private def last(session: Session): Session.Outcome = session.entries.last.outcome

  /** The last cell was refused for a reason naming each of `mentioned`, and left the session as it was. */
  private def refusedWhole(before: Session, line: String, mentioned: String*): Unit = {
    val after = before.run(line)
    last(after) match {
      case Session.Outcome.Refused(reason, _) => mentioned.foreach(word => reason should include(word))
      case other => fail(s"expected `$line` refused, got $other")
    }
    after.state.theory shouldBe before.state.theory
    after.state.imported shouldBe before.state.imported
    after.state.documents shouldBe before.state.documents
    after.state.domain shouldBe before.state.domain
    after.state.named shouldBe before.state.named
    ()
  }

  private def price(outcome: Session.Outcome): Elaborate.Price = outcome match {
    case Session.Outcome.Proved(_, _, _, Some(found)) => found
    case other => fail(s"expected a priced proof, got $other")
  }

  "An import of a domain" should "declare its types and constants and assert its axioms in the session's theory" in {
    val session = fresh.run("import Gate")
    last(session) shouldBe Session.Outcome.Extended("imported Gate: 2 facts, and this session now assumes 1 axiom: ARevertShips")
    val added = session.state.theory
    val chain = fresh.state.theory
    added.typeOperators.keySet -- chain.typeOperators.keySet shouldBe Set("change")
    added.constants.keySet -- chain.constants.keySet shouldBe Set("Ships", "IsRevert", "Held")
    added.axioms.size - chain.axioms.size shouldBe 1
    // The names read in a cell as the document's constants, and not as variables.
    last(session.run("theorem R : !r:change. IsRevert r ==> Ships r by exact ARevertShips")) shouldBe a[Session.Outcome.Proved]
  }

  it should "price a theorem as a document that imports it does" in {
    val claims = Vector(
      "theorem BY_AUTO : !r:change. IsRevert r ==> Ships r by auto from ARevertShips",
      "theorem BY_SETTLE : !r:change. ~(Ships r) ==> ~(IsRevert r) by settle",
      "theorem APART : (2:num) + 2 = 4 by arith")
    val use = new Workspace(Elaborate.standard, (documents + ("Use" -> ("import Gate\n" + claims.mkString("\n")))).get)
      .check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    withClue(use.render)(use.ok shouldBe true)
    val session = fresh.runAll("import Gate" +: claims)
    withClue(session.render) {
      session.entries.tail.map(entry => price(entry.outcome)) shouldBe use.entries.flatMap(_.price)
      session.entries.tail.map(entry => price(entry.outcome).domain) shouldBe Vector(Vector("ARevertShips"), Vector("ARevertShips"), Vector.empty)
    }
    session.render should include("domain axioms: ARevertShips")
  }

  it should "be made once where two documents reach it" in {
    val session = fresh.run("import Left").run("import Right")
    withClue(session.render) {
      session.state.documents shouldBe Vector("Gate", "Left", "Right")
      session.state.domain.axioms.map(_._1) shouldBe Vector("ARevertShips")
      session.state.theory.axioms.size - fresh.state.theory.axioms.size shouldBe 1
      // The second brings its own theorem and says nothing of an axiom the session has already.
      last(session) shouldBe Session.Outcome.Extended("imported Right: 1 facts")
    }
    last(session.run("import Gate")) shouldBe Session.Outcome.Extended("Gate is already imported")
  }

  it should "be gone from a session taken back to before it, and taken again as it was" in {
    val before = fresh.run("ask T")
    val taken = before.run("import Holds").run("theorem P : p by exact HOLDS")
    last(taken) shouldBe a[Session.Outcome.Proved]
    val back = taken.truncate(1)
    back.state.theory shouldBe fresh.state.theory
    back.state.domain shouldBe Elaborate.Vocabulary.empty
    back.state.documents shouldBe empty
    Vector("HOLDS", "P").foreach(name => withClue(name)(back.state.fact(name) shouldBe empty))
    // Taken again it is what it was, and not a document the session has already.
    val again = back.run("import Holds")
    last(again) shouldBe taken.entries(1).outcome
    again.state.theory shouldBe taken.entries(1).state.theory
    // And the name is free, for a document that says the opposite of it.
    val other = back.run("import Fails")
    last(other) shouldBe a[Session.Outcome.Extended]
    last(other.run("theorem ABSURD : F by auto from HOLDS, FAILS")) should not be a[Session.Outcome.Proved]
  }

  "Two documents that declare one name" should "not both enter a session, where their axioms would prove F" in {
    refusedWhole(fresh.run("import Holds"), "import Fails", "p is declared by Fails and by a document imported before it")
    refusedWhole(fresh.run("import Holds"), "import Number", "p is declared by Number")
    // Declared by one and defined by the other, in either order, which are two constants of one name.
    refusedWhole(fresh.run("import Holds"), "import Defines", "p, defined in Defines, cannot be defined in this session")
    refusedWhole(fresh.run("import Defines"), "import Holds", "p, declared in Holds, cannot be declared in this session")
  }

  it should "prove F through no order of the imports, one constant to the kernel though they are" in {
    // The attack itself, on its own so that a red says it was assembled and not that a message moved.
    Vector("Holds" -> "Fails", "Fails" -> "Holds").foreach { case (first, second) =>
      val session = fresh.runAll(Vector(s"import $first", s"import $second", "theorem ABSURD : F by auto from HOLDS, FAILS"))
      withClue(session.render)(last(session) should not be a[Session.Outcome.Proved])
    }
  }

  it should "enter it where the import says the name is one, as in a document, and both declare it alike" in {
    val session = fresh.run("import Holds").run("import Fails sharing p")
    last(session) shouldBe Session.Outcome.Extended("imported Fails: 1 facts, and this session now assumes 1 axiom: FAILS")
    // The two contradict each other, in one theory that holds both: F is proved, and priced at them.
    price(last(session.run("theorem ABSURD : F by auto from HOLDS, FAILS"))).domain shouldBe Vector("FAILS", "HOLDS")
    refusedWhole(fresh.run("import Holds"), "import Number sharing p", "p is shared and declared differently by Number")
    session.commands.last shouldBe Session.Command.Import("Fails", Vector("p"))
    fresh.runAll(session.transcript.linesIterator.toVector).commands shouldBe session.commands
  }

  it should "be shared again by a session that imports a document sharing it, as by a document that does" in {
    val again = new Workspace(Elaborate.standard, (documents + ("Use" -> "import Both\n")).get).check(Vector("Use"))
    again.find("Use").map(_.report.ok) shouldBe Some(false)
    refusedWhole(fresh, "import Both", "p is declared by Fails")
    val session = fresh.run("import Both sharing p")
    withClue(session.render)(session.state.documents shouldBe Vector("Holds", "Fails", "Both"))
  }

  "A name a cell declared" should "refuse an import that declares it, with nothing of the import left" in {
    refusedWhole(fresh.runAll(Vector("declare p : bool", "assume NOT_P : ~p")), "import Holds",
      "p, declared in Holds, cannot be declared in this session")
    refusedWhole(fresh.run("define p := (T /\\ T)"), "import Holds", "p, declared in Holds, cannot be declared in this session")
    // A sharing is with a document imported before and not with a cell, whose name the reader can change.
    refusedWhole(fresh.run("declare p : bool"), "import Holds sharing p", "p, declared in Holds, cannot be declared in this session")
  }

  it should "not meet the axiom of a document about it, which would prove F" in {
    val session = fresh.runAll(Vector("declare p : bool", "assume NOT_P : ~p", "import Holds", "theorem ABSURD : F by auto from HOLDS, NOT_P"))
    withClue(session.render)(last(session) should not be a[Session.Outcome.Proved])
  }

  "A name an import declared" should "not be declared or defined again by a cell" in {
    val session = fresh.run("import Holds")
    refusedWhole(session, "declare p : bool", "p")
    refusedWhole(session, "define p := (T /\\ T)", "p")
    last(session.runAll(Vector("declare p : bool", "assume NOT_P : ~p"))) match {
      // The constant is the document's, so the cell assumes the opposite of an axiom in the open.
      case Session.Outcome.Proved("NOT_P", _, _, _) => session.state.theory.constants.keySet should contain("p")
      case other => fail(s"expected the assumption taken, got $other")
    }
  }

  "A document edited after a session imported it" should "not bring other axioms in through a later import" in {
    // Read again, `Base` would say the opposite of what the session took, and `Use` would bring a
    // theorem resting on an axiom this session's theory does not hold.
    val texts = new AtomicReference(Map("Base" -> "constant p : bool\naxiom BASE : p\n"))
    val before = Session.of(Chain.standard, name => texts.get.get(name)).run("import Base")
    texts.set(Map(
      "Base" -> "constant p : bool\naxiom BASE : ~p\n",
      "Use" -> "import Base\ntheorem OPPOSITE : ~p by exact BASE\n"))
    val session = before.run("import Use")
    last(session) match {
      case Session.Outcome.Refused(reason, _) => reason should startWith("Use does not check")
      case other => fail(s"expected Use refused, got $other")
    }
    session.state.fact("OPPOSITE") shouldBe empty
    session.state.documents shouldBe Vector("Base")
    // Taken back to before the import, the session holds nothing of the text it took, and reads the
    // document as it is now.
    val later = session.truncate(0).run("import Use")
    withClue(later.render)(price(last(later.run("theorem NOT_P : ~p by exact OPPOSITE"))).domain shouldBe Vector("BASE"))
    last(later.run("theorem P : p by exact BASE")) should not be a[Session.Outcome.Proved]
  }

  "An import of a document without a domain" should "answer as it did, and assume nothing" in {
    val session = fresh.run("import Plain")
    last(session) shouldBe Session.Outcome.Extended("imported Plain: 2 facts")
    session.state.theory.axioms shouldBe fresh.state.theory.axioms
    session.state.domain shouldBe Elaborate.Vocabulary.empty
    val cited = price(last(session.run("theorem MINE : TWICE 0 = 0 by exact TWICE_ZERO")))
    cited.imported shouldBe Vector("Plain.TWICE_ZERO")
    cited.domain shouldBe empty
    session.render should not include "axiom"
  }

  "An `import` cell" should "say what it lacks when it is not one import" in {
    def refused(line: String): String = last(fresh.run(line)) match {
      case Session.Outcome.Refused(reason, _) => reason
      case other => fail(s"expected `$line` refused, got $other")
    }
    refused("import") shouldBe "import wants the name of a document"
    refused("import Holds sharing ,") should include("`sharing` wants the names")
    refused("import two words") should include("`two words` is not the name of a document")
    refused("import Holds\ntheorem X : T by auto") should include("import is written `import NAME, or import NAME sharing A, B`")
  }
}
