package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * A domain theory written in the proof language: its types, constants and axioms declared in a
 * document, and every theorem's price naming the axioms of the domain it spends. `docs/adr/0085`.
 *
 * The domain is `DomainTheorySpec`'s release gate, written in `.sym` rather than assembled in
 * Scala, and the measure is that the two agree on what the claim costs: one domain axiom of four,
 * and no foundational one. A document that reported nothing, or reported every axiom it declared,
 * would fail one half or the other.
 */
class DomainDocumentSpec extends AnyFlatSpec with Matchers {
  import Elaborate.{Kind, Report, Status}

  private lazy val elaborate: Elaborate = Elaborate.standard

  private val Gate: String =
    """type change
      |constant TwoReviews : change -> bool
      |constant OneReview : change -> bool
      |constant PipelineGreen : change -> bool
      |constant IsRevert : change -> bool
      |constant Ships : change -> bool
      |axiom TwoReviewsShip : !r:change. TwoReviews r ==> Ships r
      |axiom OneReviewAndGreenShips : !r:change. OneReview r /\ PipelineGreen r ==> Ships r
      |axiom ARevertShips : !r:change. IsRevert r ==> Ships r
      |axiom OnThoseGroundsOnly : !r:change. Ships r ==> TwoReviews r \/ (OneReview r /\ PipelineGreen r) \/ IsRevert r
      |""".stripMargin

  private def check(text: String): Report = {
    val report = elaborate.check(text.stripMargin)
    report.syntax shouldBe empty
    report
  }

  private def entry(report: Report, name: String): Elaborate.Entry =
    report.entries.find(_.name == name).getOrElse(fail(s"no declaration $name in ${report.render}"))

  "A domain document" should "declare its vocabulary and assert its axioms, each reported for what it is" in {
    val report = check(Gate)
    withClue(report.render) {
      report.ok shouldBe true
      entry(report, "change").kind shouldBe Kind.Type
      entry(report, "change").status shouldBe Status.Declared
      entry(report, "Ships").status shouldBe Status.Declared
      entry(report, "OnThoseGroundsOnly").status shouldBe Status.Asserted
      // Nothing proved yet, so every axiom is one no theorem spends, and the report says so: an
      // axiom is believed by whoever believes the document whether or not anything uses it.
      report.unspent should contain theSameElementsAs Vector("TwoReviewsShip", "OneReviewAndGreenShips", "ARevertShips", "OnThoseGroundsOnly")
      report.render should include("4 asserted")
    }
  }

  it should "price a theorem in the domain axioms it spends, by name, apart from the foundation's" in {
    val report = check(Gate +
      """theorem NOT_ADMITTED : !r:change. ~(TwoReviews r) /\ ~(PipelineGreen r) /\ ~(IsRevert r) ==> ~(Ships r)
        |proof
        |  fix r
        |  assume h hs
        |  by auto from h, hs, OnThoseGroundsOnly r
        |qed
        |""")
    withClue(report.render) {
      val proved = entry(report, "NOT_ADMITTED")
      proved.status shouldBe Status.Proved
      val price = proved.price.getOrElse(fail("no price"))
      // What `DomainTheorySpec` measures of the same claim built in Scala: one domain axiom of the
      // four, and no foundational one.
      price.domain shouldBe Vector("OnThoseGroundsOnly")
      price.axioms shouldBe empty
      report.unspent should contain theSameElementsAs Vector("TwoReviewsShip", "OneReviewAndGreenShips", "ARevertShips")
      report.render should include("domain axioms: OnThoseGroundsOnly")
      report.json should include("\"domain\":[\"OnThoseGroundsOnly\"]")
    }
  }

  "settle" should "decide a domain claim against the axioms at its own subjects, at the cost DomainTheorySpec measures" in {
    val report = check(Gate +
      """theorem NOT_ADMITTED : !r:change. ~(TwoReviews r) /\ ~(PipelineGreen r) /\ ~(IsRevert r) ==> ~(Ships r) by settle
        |""")
    withClue(report.render) {
      val proved = entry(report, "NOT_ADMITTED")
      proved.status shouldBe Status.Proved
      // Intuitionistic first, so no SELECT: the hand derivation's cost, and `Domain.Built.settle`'s.
      proved.price.map(_.domain) shouldBe Some(Vector("OnThoseGroundsOnly"))
      proved.price.map(_.axioms) shouldBe Some(Vector.empty)
    }
  }

  it should "refuse a claim the axioms do not give, naming the assignment its skeleton fails at" in {
    val report = check(Gate + "theorem TOO_MUCH : !r:change. Ships r ==> IsRevert r by settle\n")
    withClue(report.render) {
      entry(report, "TOO_MUCH").status shouldBe Status.Incomplete
      entry(report, "TOO_MUCH").problems.map(_.reason).mkString should include("does not follow from the domain's axioms")
    }
  }

  it should "refuse where the document declares no axiom" in {
    val report = check("theorem P : T by settle\n")
    withClue(report.render) {
      entry(report, "P").problems.map(_.reason).mkString should include("declares no axiom")
    }
  }

  /** A model of the gate in which nothing ships and no ground holds, so every axiom is vacuous or trivial. */
  private val Nothing: String =
    """model
      |  type change := bool
      |  constant TwoReviews := \r:bool. F
      |  constant OneReview := \r:bool. F
      |  constant PipelineGreen := \r:bool. F
      |  constant IsRevert := \r:bool. F
      |  constant Ships := \r:bool. F
      |  axiom TwoReviewsShip by auto
      |  axiom OneReviewAndGreenShips by auto
      |  axiom ARevertShips by auto
      |  axiom OnThoseGroundsOnly by auto
      |end
      |""".stripMargin

  "A model" should "be the one thing that earns a judgement of coherence" in {
    val report = check(Gate + Nothing)
    withClue(report.render) {
      report.ok shouldBe true
      entry(report, "model").status shouldBe Status.Proved
      report.coherence shouldBe Some("coherent: a model is exhibited on line 11")
      report.render should include("coherent: a model is exhibited")
      report.json should include("\"coherent\"")
    }
    // The control: the same document without its model is given no judgement at all, and in
    // particular not one read off the absence of a contradiction found.
    val without = check(Gate)
    without.coherence shouldBe None
    without.render should not include "coherent"
  }

  it should "be refused where an axiom read through it is false" in {
    // Everything ships and nothing is a ground for it: OnThoseGroundsOnly fails.
    val report = check(Gate + Nothing.replace("constant Ships := \\r:bool. F", "constant Ships := \\r:bool. T"))
    withClue(report.render) {
      entry(report, "model").status shouldBe Status.Incomplete
      report.coherence shouldBe None
      report.ok shouldBe false
    }
  }

  it should "be refused where its proof spends the domain's own axioms, which is how a contradiction would pass" in {
    val Contradictory =
      """type thing
        |constant P : thing -> bool
        |constant c : thing
        |axiom YES : P c
        |axiom NO : ~(P c)
        |model
        |  type thing := bool
        |  constant P := \x:bool. T
        |  constant c := T
        |  axiom YES by auto
        |  axiom NO by auto from YES, NO
        |end
        |""".stripMargin
    val report = check(Contradictory)
    withClue(report.render) {
      entry(report, "model").status shouldBe Status.Incomplete
      entry(report, "model").problems.map(_.reason).mkString should include("rests on NO, YES, an axiom of the domain")
      report.coherence shouldBe None
    }
  }

  it should "leave out nothing, and say nothing of an axiom declared after it" in {
    val partial = check(Gate + Nothing.replace("  axiom ARevertShips by auto\n", ""))
    withClue(partial.render) {
      entry(partial, "model").problems.map(_.reason).mkString should include("leaves out axiom ARevertShips")
    }
    val later = check(Gate + Nothing + "axiom MORE : !r:change. Ships r ==> IsRevert r\n")
    withClue(later.render) {
      later.coherence shouldBe None
      later.render should include("no model covers MORE")
    }
  }

  it should "refuse a constant over a type nobody declared, and an axiom with a proof" in {
    val report = elaborate.check(
      """constant Ships : change -> bool
        |axiom A : T by auto
        |""".stripMargin)
    withClue(report.render) {
      entry(report, "Ships").status shouldBe Status.Refused
      report.syntax.map(_.reason).mkString should include("asserted, not proved")
    }
  }

  "An import" should "carry the imported domain, its axioms still named in the importer's prices" in {
    val sources = Map(
      "Gate" -> Gate,
      "Use" ->
        """import Gate
          |theorem SHIPS_IF_REVERT : !r:change. IsRevert r ==> Ships r by auto from ARevertShips
          |""".stripMargin
    )
    val checked = new Workspace(elaborate, sources.get).check(Vector("Use"))
    val use = checked.find("Use").getOrElse(fail("Use was not checked")).report
    withClue(use.render) {
      use.ok shouldBe true
      entry(use, "SHIPS_IF_REVERT").price.map(_.domain) shouldBe Some(Vector("ARevertShips"))
    }
  }

  it should "refuse two imported domains that declare one name, which is one constant whatever each meant" in {
    val sources = Map(
      "Left" -> "type agent\nconstant Cost : agent -> bool\n",
      "Right" -> "type task\nconstant Cost : task -> bool\n",
      "Both" -> "import Left\nimport Right\n"
    )
    val both = new Workspace(elaborate, sources.get).check(Vector("Both")).find("Both").getOrElse(fail("not checked")).report
    withClue(both.render) {
      both.ok shouldBe false
      both.imports.map(_.reason).mkString should include("Cost")
    }
  }

  it should "take a name both imports declare as one, where the document says it is shared and both agree" in {
    val sources = Map(
      "Left" -> "type agent\nconstant Cost : agent -> bool\naxiom L : !a:agent. Cost a\n",
      "Right" -> "type agent\nconstant Cost : agent -> bool\naxiom R : !a:agent. Cost a ==> Cost a\n",
      "Both" -> "import Left\nimport Right sharing agent, Cost\ntheorem B : !a:agent. Cost a by auto from L\n",
      "Unshared" -> "import Left\nimport Right\n",
      "Disagree" -> "import Left\nimport Other sharing agent, Cost\n",
      "Other" -> "type agent\nconstant Cost : agent -> num\n"
    )
    val workspace = new Workspace(elaborate, sources.get)
    val both = workspace.check(Vector("Both")).find("Both").getOrElse(fail("not checked")).report
    withClue(both.render) {
      both.ok shouldBe true
      entry(both, "B").price.map(_.domain) shouldBe Some(Vector("L"))
    }
    // The control: without `sharing`, the same two imports clash.
    val unshared = workspace.check(Vector("Unshared")).find("Unshared").getOrElse(fail("not checked")).report
    withClue(unshared.render) {
      unshared.ok shouldBe false
      unshared.imports.map(_.reason).mkString should include("agent")
    }
    // Shared and declared at two types is refused: sharing says one name, not one of two meanings.
    val disagree = workspace.check(Vector("Disagree")).find("Disagree").getOrElse(fail("not checked")).report
    withClue(disagree.render) {
      disagree.ok shouldBe false
      disagree.imports.map(_.reason).mkString should include("declared differently")
    }
  }

  "The reader of a domain document" should "refuse each malformed line by what it lacks" in {
    def malformed(text: String): String = {
      val report = elaborate.check(text.stripMargin)
      withClue(report.render) { report.syntax should not be empty }
      report.syntax.map(_.reason).mkString("\n")
    }
    malformed("import Gate sharing ,\n") should include("`sharing` wants the names")
    malformed("import Gate sharing a-b\n") should include("`a-b` is not a name")
    malformed("type 1x\n") should include("`type` is written `type NAME`")
    malformed("type thing\nmodel\n  type thing := bool\n") should include("has no `end`")
    malformed("type thing\nmodel\n  theorem X : T by auto\nend\n") should include("this line starts with `theorem`")
  }

  "A model's axiom" should "take a proof written out, as a theorem does" in {
    val report = check(
      """type thing
        |constant c : thing
        |axiom SELF : c = c
        |model
        |  type thing := bool
        |  constant c := T
        |  axiom SELF
        |  proof
        |    by auto
        |  qed
        |end
        |""")
    withClue(report.render) {
      entry(report, "model").status shouldBe Status.Proved
      report.coherence shouldBe Some("coherent: a model is exhibited on line 4")
    }
  }
}
