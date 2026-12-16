package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * A theorem's price names the defined constants it holds for whatever they denote: those its
 * statement names and its proof never opens the definition of. `docs/adr/0093`.
 *
 * The defect this reads is a theorem about a model that is true of every model. It reached a
 * decision record elsewhere as "a tautology in which the run played no part", and a count of proved
 * theorems cannot see it, because the theorem is proved.
 *
 * Each case below is chosen for the path by which a definition is or is not reached, since the
 * walk is the whole of the feature: through the definition held as a fact, through another fact of
 * the same document, through a datatype's facts, and not at all. There is no path that does not
 * enter a citation: a document holds its definition as a fact (`Kernel.cite`), so even
 * `rewrite twice` reaches the defining theorem through one, which the third perturbation below
 * showed and which the first draft of this comment had wrong. What would make the reported case
 * pass vacuously is a walk that reports nothing, and what would make the other three pass
 * vacuously is a walk that reports everything; each half is guarded by the other.
 *
 * == Seen failing ==
 *
 * On 2026-12-14, `Elaborate.price` perturbed three ways and this suite run against each, the file
 * restored after every run:
 *
 *  - the walk replaced by an empty set, so nothing is ever opened: the three "say nothing" cases
 *    failed, `Vector("twice") was not empty` for TWICE and QUADRUPLE and `Vector("MIRROR") was not
 *    empty` for MIRROR_MIRROR;
 *  - the field always empty: the first case failed, `Vector() was not equal to Vector("twice")`
 *    for SAME;
 *  - no citation entered: the same three as the first, which is how the paragraph above was
 *    corrected.
 */
class HoldsForAnySpec extends AnyFlatSpec with Matchers {
  import Elaborate.{Report, Status}

  private lazy val elaborate: Elaborate = Elaborate.standard

  private val Twice: String =
    """define twice := \x:real. x + x
      |""".stripMargin

  private def check(text: String): Report = {
    val report = elaborate.check(text)
    report.syntax shouldBe empty
    report
  }

  private def holdsForAny(report: Report, name: String): Vector[String] = {
    val entry = report.entries.find(_.name == name).getOrElse(fail(s"no declaration $name in ${report.render}"))
    withClue(report.render) { entry.status shouldBe Status.Proved }
    entry.price.getOrElse(fail(s"$name has no price")).holdsForAny
  }

  "A theorem whose proof never opens a definition its statement names" should "say it holds for any value of it" in {
    // `ring` reads `twice x` as an atom and closes `t = t`: nothing about doubling was used, so the
    // theorem is as true of a `twice` that triples. That is what the line is for.
    val report = check(Twice +
      """theorem SAME : !x:real. twice x = twice x by ring
        |""".stripMargin)
    holdsForAny(report, "SAME") shouldBe Vector("twice")
    report.render should include("holds for any: twice")
    report.json should include("\"holdsForAny\":[\"twice\"]")
  }

  "A theorem that unfolds the definition" should "say nothing" in {
    val report = check(Twice +
      """theorem TWICE : !x:real. twice x = 2 * x
        |proof
        |  fix x
        |  rewrite twice
        |  by ring
        |qed
        |""".stripMargin)
    holdsForAny(report, "TWICE") shouldBe empty
    report.render should not include "holds for any"
    report.json should not include "holdsForAny"
  }

  "A theorem that reaches the definition only through a fact of the same document" should "say nothing" in {
    // The walk enters this document's facts. Stopping at every citation, as the price's own
    // `facts` reading does, would report `twice` here: the proof cites TWICE and opens nothing.
    val report = check(Twice +
      """theorem TWICE : !x:real. twice x = 2 * x
        |proof
        |  fix x
        |  rewrite twice
        |  by ring
        |qed
        |theorem QUADRUPLE : !x:real. twice x + twice x = 4 * x
        |proof
        |  fix x
        |  rewrite TWICE
        |  by ring
        |qed
        |""".stripMargin)
    holdsForAny(report, "QUADRUPLE") shouldBe empty
  }

  "A theorem over a datatype proved from its equations and its induction" should "say nothing" in {
    val report = check(
      """datatype tree = LEAF
        |  | NODE tree num tree
        |
        |define MIRROR : tree -> tree
        |  MIRROR LEAF = LEAF
        |  MIRROR (NODE l x r) = NODE (MIRROR r) x (MIRROR l)
        |end
        |
        |theorem MIRROR_MIRROR : !t. MIRROR (MIRROR t) = t
        |proof
        |  fix t
        |  induction t
        |  case LEAF:
        |    simp
        |  case NODE l x r ihl ihr:
        |    simp [ihl, ihr]
        |  end
        |qed
        |""".stripMargin)
    holdsForAny(report, "MIRROR_MIRROR") shouldBe empty
  }

  // The two cases below are the counterexample a verification found on 2026-12-15, at `00b23726`.
  // The walk stopped at every citation bearing a name of the pricing library, and the document's
  // name check read the searchable library, which lacks the chain's three axioms: a theorem named
  // `INFINITY` that opened `twice`, cited by `QUADRUPLE`, had `QUADRUPLE` priced `holds for any:
  // twice`, which is false of a `twice` that triples. The same with `ETA` and `SELECT`.
  //
  // Seen failing on 2026-12-15, both cases run against `00b23726` with nothing else changed: the
  // first at the status assertion, `Proved was not equal to Refused`, and the second at its last
  // line, `Vector("twice") was not empty`, after the line before it had held. With only the name
  // check repaired, the first passed and the second still failed at that line: a session names its
  // facts without the document's check, so repairing the namespace does not repair the walk.

  // Until 2026-12-16 the refusal said "INFINITY is a lemma of the library", and a proof citing
  // `INFINITY` in the same report was told "the library has no lemma of that name": the
  // declaration was checked against the pricing library and the citation looked up in the
  // searchable one. Both messages now come from one reading of the name (`Elaborate.ofTheLibrary`).
  // Seen failing on 2026-12-16 against `26828042`'s `Elaborate`, nothing else changed, at the
  // declaration's assertion: `"SELECT is a lemma of the library (Classical)" did not start with
  // substring "SELECT is an axiom of the chain ("`. The citation's assertions were not reached.

  "A document theorem named like one of the chain's axioms" should "be refused as an axiom's name, and a citation of it told the same" in {
    for (axiom <- Vector(garden.xeno.symbolum.logic.Classical.Choice, garden.xeno.symbolum.logic.Classical.Eta,
        garden.xeno.symbolum.theories.Natural.Infinity)) {
      val report = check(Twice +
        s"""theorem $axiom : !x:real. twice x = 2 * x
           |proof
           |  fix x
           |  rewrite twice
           |  by ring
           |qed
           |
           |theorem QUADRUPLE : !x:real. twice x + twice x = 4 * x
           |proof
           |  fix x
           |  rewrite $axiom
           |  by ring
           |qed
           |""".stripMargin)
      val entry = report.entries.find(_.name == axiom).getOrElse(fail(s"no declaration $axiom in ${report.render}"))
      val citing = report.entries.find(_.name == "QUADRUPLE").getOrElse(fail(s"no declaration QUADRUPLE in ${report.render}"))
      withClue(report.render) {
        entry.status shouldBe Status.Refused
        entry.problems.map(_.reason).mkString should startWith(s"$axiom is an axiom of the chain (")
        citing.status should not be Status.Proved
        val cited = citing.problems.map(_.reason).mkString("\n")
        cited should include(s"$axiom is an axiom of the chain (")
        cited should not include "the library has no lemma of that name"
      }
    }
  }

  "A theorem proved through a session fact that carries a library name" should "not be taken to stop at the library" in {
    // A session names its facts freely and resolves its own before the library's, so this is the
    // case the document's name check cannot reach and only a walk by identity can: the fact is
    // the session's, it opened `twice`, and its name is the axiom's.
    val steps = Vector(
      "define twice := \\x:real. x + x",
      s"derive ${garden.xeno.symbolum.theories.Natural.Infinity} : both twice twice",
      """theorem DOUBLE : !x:real. twice x = x + x
        |proof
        |  fix x
        |  rewrite INFINITY
        |qed""".stripMargin
    )
    val session = steps.foldLeft(Session.standard) { (session, step) =>
      val next = session.run(step)
      withClue(s"$step: ${next.entries.last.render(next.state)}\n") {
        next.entries.last.outcome shouldBe a[Session.Outcome.Proved]
      }
      next
    }
    val price = session.entries.last.outcome match {
      case Session.Outcome.Proved(_, _, _, Some(price)) => price
      case other => fail(s"DOUBLE has no price: $other")
    }
    // Not vacuous: the proof went through the session's fact and not through the axiom.
    price.document shouldBe Vector("INFINITY")
    price.holdsForAny shouldBe empty
  }
}
