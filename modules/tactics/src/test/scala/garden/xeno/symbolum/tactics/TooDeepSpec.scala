package garden.xeno.symbolum.tactics

import java.nio.file.{Files, Path}
import java.util.concurrent.atomic.AtomicReference

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import garden.xeno.symbolum.logic.Depth
import garden.xeno.symbolum.theories.Chain

/**
 * A text deeper than one is read, put to everything that reads one for somebody: the same refusal,
 * at its line, whatever stack the caller has; and one as deep as is read, answered.
 *
 * `DepthSpec` in `logic` asks the reader about every shape of text. This asks that nobody goes round
 * it, which is why each front end is here and not one of them.
 */
class TooDeepSpec extends AnyFlatSpec with Matchers {

  private lazy val elaborate: Elaborate = Elaborate.standard
  private lazy val session: Session = Session.of(Chain.standard)

  /** `x` inside `levels - 2` additions of nought, which is a term of that many levels. */
  private def nested(levels: Int): String = "(0 + " * (levels - 2) + "x" + ")" * (levels - 2)
  private def claim(levels: Int): String = s"!x:real. ${nested(levels - 4)} = x"

  /** Asked from a thread with a quarter of a megabyte, where 300 of those additions are too many. */
  private def cramped[A](body: => A): A = {
    val answer = new AtomicReference[Option[Either[Throwable, A]]](None)
    val thread = new Thread(None.orNull, () => answer.set(Some(
      try Right(body)
      catch { case fault: Throwable => Left(fault) }
    )), "cramped", 256 * 1024)
    thread.start()
    thread.join()
    answer.get.getOrElse(fail("no answer")).fold(fault => fail(s"it ended in $fault"), identity)
  }

  private def checked(text: String): Elaborate.Report =
    cramped(Check.document(elaborate, "Deep", text, _ => None, _ => None)).report

  "A document" should "be refused at the line that is too deep, and only there" in {
    val report = checked(s"theorem BEFORE : T by auto\ntheorem DEEP : ${claim(Depth.Limit + 1)} by ring\ntheorem AFTER : T by auto\n")
    report.entries.map(entry => entry.name -> Elaborate.Status.accepted(entry.status)) shouldBe Vector("BEFORE" -> true, "DEEP" -> false, "AFTER" -> true)
    val problem = report.entries(1).problems.head
    problem.line shouldBe 2
    problem.reason should include(s"too deep: at character")
    problem.reason should include(s"more than ${Depth.Limit} levels")
    report.render.length should be < 2000
  }

  it should "be proved where it is as deep as is read" in {
    checked(s"theorem DEEP : ${claim(Depth.Limit)} by ring\n").render should include("theorem DEEP: proved")
  }

  it should "be refused at the step that too many lead to, however they lead to it" in {
    // Each step is proved inside the one before it, so a long proof is as deep as a nested one.
    val over = Depth.Limit + 1
    def proof(steps: String): String = s"theorem DEEP : T\nproof\n${steps}qed\ntheorem AFTER : T by auto\n"
    def refused(text: String): Document.Malformed = {
      val read = cramped(Document.read(text))
      read.declarations.map(_.line).size shouldBe 1
      read.errors.head
    }
    val long = refused(proof("have h : T by auto\n" * over))
    long.line shouldBe 2 + over
    long.reason should include(s"too deep: more than ${Depth.Limit} steps lead to it")
    refused(proof("have h : T\nproof\n" * over + "by auto\n" + "qed\n" * over)).line shouldBe 1 + 2 * over
    refused(proof("cases h : T\ncase pos:\n" * over + "by auto\n" + "end\n" * over)).line shouldBe 1 + 2 * over
    refused(proof("by " + "simp then " * over + "auto\n")).line shouldBe 3

    cramped(Document.read(proof("have h : T by auto\n" * (Depth.Limit - 1) + "by auto\n"))).errors shouldBe empty
  }

  it should "have as many declarations, links of a calculation and meanings of a model as it likes" in {
    // Those are beside each other and not inside: 16000 links took no more stack than one.
    val many = 3 * Depth.Limit
    cramped(Document.read("theorem LONG : T = T\nproof\n  calc T = T by auto\n" + "    _ = T by auto\n" * many + "qed\n")).errors shouldBe empty
    val read = cramped(Document.read(
      "constant C : bool\n" * many + "model\n" + "constant C := T\n" * many + "axiom A by auto\n" * many + "end\n"))
    read.errors shouldBe empty
    read.declarations.size shouldBe many + 1
  }

  "A claim, a query and a cell of a notebook" should "be refused as a document is" in {
    val deep = claim(Depth.Limit + 1)
    val said = s"more than ${Depth.Limit} levels"
    val answer = cramped(Ask.answer(elaborate.chain.widest, Ask.standard, deep))
    answer.verdict shouldBe Ask.Verdict.Unreadable
    answer.page should include(said)
    cramped(Find.of(elaborate.chain.widest, garden.xeno.symbolum.theories.Library.of(elaborate.chain), deep)) should include(said)
    val after = cramped(session.run(s"ask $deep").run(s"theorem DEEP : $deep by ring"))
    after.entries.map(_.outcome.render(after.state)).foreach(_ should include(said))
  }

  "The reference" should "say how deep a document may go" in {
    val page = Files.readString(Path.of("docs/language.md")).replaceAll("\\s+", " ")
    page should include(s"more than ${Depth.Limit} levels deep")
  }
}
