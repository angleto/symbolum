package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.theories.{Chain, Importable}
import java.nio.file.{Files, Path, Paths}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * `false:` is said of a claim only at a point where everything it was to follow from holds: the
 * facts of the proof and the axioms of the document and its imports.
 *
 * Until 2026-12-24 the axioms were not asked, so `F` was called false in a document whose axioms
 * contradict each other, where it is a consequence of them; and a claim naming a definition that
 * was refused was called false at an invented value of the name, which the parser had read as a
 * variable. `tools/verify/perturb-false-is-relative.sh` puts each of those back and sees the tests
 * here fail.
 *
 * Every test reads the refutation that is there and not only that `false:` is absent: a report that
 * dropped the line altogether would satisfy the second.
 */
class RelativeFalsitySpec extends AnyFlatSpec with Matchers {
  import Elaborate.{Entry, Refuted, Report, Status}

  private lazy val elaborate: Elaborate = Elaborate.standard

  private def locate(relative: String): Path =
    Iterator.iterate(Paths.get("").toAbsolutePath)(_.getParent).takeWhile(_ != null).map(_.resolve(relative))
      .find(Files.exists(_)).getOrElse(fail(s"could not find $relative from ${Paths.get("").toAbsolutePath}"))

  /** Contradictory at the one individual the document names. */
  private val AtTheIndividual: String =
    """type svc
      |constant A : svc -> bool
      |constant B : svc -> bool
      |constant s : svc
      |axiom P1 : !x:svc. A x ==> B x
      |axiom P2 : A s
      |axiom P3 : ~(B s)
      |""".stripMargin

  /** Contradictory at `f s`, which no axiom and no claim names as a subject of its own. */
  private val AtAnImage: String =
    """type svc
      |constant A : svc -> bool
      |constant f : svc -> svc
      |constant s : svc
      |axiom Q1 : !x:svc. A x ==> A (f x)
      |axiom Q2 : A s
      |axiom Q3 : !x:svc. ~(A (f (f x)))
      |""".stripMargin

  private val Budget: String = "constant budget : real\naxiom B1 : budget = 100\n"

  /** False by one part in 10^20, which both sides rounded to one `Double` do not show. */
  private val Rounds: String = "axiom ROUNDS : (100000000000000000000:real) + 1 = 100000000000000000000\n"

  /** Each false by less than a `Double` shows, and in a form no exact reading takes. */
  private val FalseBelowADouble: Vector[(String, String)] = Vector(
    "LEDGER" -> "abs ((9007199254740992:real) + 1) = 9007199254740992",
    "ROOT" -> "sqrt ((10000000000:real) * 10000000000 + 1) = 10000000000",
    "DIGITS" -> "pi = (3141592653589793:real) / 1000000000000000",
    "BESIDE_TRUE" -> "(100000000000000000000:real) + 1 = 100000000000000000000 /\\ T",
    "PAIRED" -> "PAIR ((100000000000000000000:real) + 1) T = PAIR 100000000000000000000 T"
  )

  /** Each true by as little, so that reading its two sides as one number makes it fail. */
  private val TrueBelowADouble: Vector[(String, String)] = Vector(
    "APART" -> "~((100000000000000000000:real) + 1 = 100000000000000000000)",
    "ABS_APART" -> "~(abs ((100000000000000000000:real) + 1) = 100000000000000000000)"
  )

  /** A model that gives the budget a value the axiom about it excludes. */
  private val WrongModel: String = "model\n  constant budget := (3:real)\n  axiom B1 by arith\nend\n"

  private val PlainFalse: String = "theorem PLAIN_FALSE : !x:real. x = x + 1 by auto\n"

  /** No exact decision is formed about a claim with a type variable, so it is the sampler's. */
  private val AnyTwo: String = "theorem ANY_TWO : !x:'a. !y:'a. x = y by auto\n"

  private def check(text: String): Report = {
    val report = elaborate.check(text)
    withClue(report.render) { report.syntax shouldBe empty }
    report
  }

  private def entry(report: Report, name: String): Entry =
    report.entries.find(_.name == name).getOrElse(fail(s"no declaration $name in ${report.render}"))

  /** What the report says about whether the claim is false, which a refused method always leaves. */
  private def refuted(report: Report, name: String): Refuted =
    withClue(report.render) {
      val found = entry(report, name)
      found.status shouldBe Status.Incomplete
      found.problems should have size 1
      found.problems.head.refuted.getOrElse(fail("the refusal carries no refutation"))
    }

  /** No line of the whole report calls anything false, and neither does its JSON. */
  private def callsNothingFalse(report: Report): Unit = {
    report.render.linesIterator.map(_.trim).filter(_.startsWith("false:")).toVector shouldBe empty
    report.json should not include "\"refutation\":{\"kind\":\"found\""
    report.json should not include "\"refutation\":{\"kind\":\"solved\""
    ()
  }

  /** The question about `name` was not put, for a reason naming each of `mentioned`, and the report and its JSON say so. */
  private def notAsked(report: Report, name: String, mentioned: String*): Unit = {
    val answer = refuted(report, name)
    withClue(report.render) {
      answer.kind shouldBe "never-asked"
      mentioned.foreach(word => answer.reason should include(word))
      report.render should include(s"    refutation: ${answer.reason}")
      report.json should include("\"refutation\":{\"kind\":\"never-asked\"")
      callsNothingFalse(report)
    }
  }

  /** `name` follows from an axiom that does not hold, which the reason names, and the report and its JSON say so. */
  private def followsFrom(report: Report, name: String, axiom: String): Unit = {
    val answer = refuted(report, name)
    withClue(report.render) {
      answer.kind shouldBe "contradictory"
      answer.reason should include(s"axiom $axiom cannot, so every conclusion follows from it")
      report.render should include(s"    refutation: ${answer.reason}")
      report.json should include("\"refutation\":{\"kind\":\"contradictory\"")
      callsNothingFalse(report)
    }
  }

  /** `name` is called false in the report and its JSON, at a point that gives `x`. */
  private def falseAtAPoint(report: Report, name: String): Unit = {
    val answer = refuted(report, name)
    withClue(report.render) {
      answer.refutes shouldBe true
      report.render.linesIterator.map(_.trim).count(line => line.startsWith("false:") && line.contains("x=")) shouldBe 1
      report.json should include(s"\"refutation\":{\"kind\":\"${answer.kind}\"")
    }
    ()
  }

  "F by settle over axioms the model cannot evaluate" should "not be called false" in {
    notAsked(check(AtTheIndividual + "theorem FALSITY : F by settle\n"), "FALSITY", "P1", "no value for A, B")
    notAsked(check(AtAnImage + "theorem FAR_SETTLE : F by settle\n"), "FAR_SETTLE", "Q1", "no value for A, f")
  }

  "F by auto from the axioms named in the step" should "not be called false" in {
    notAsked(check(AtTheIndividual + "theorem FALSITY_NAMED : F by auto from P1, P2, P3\n"), "FALSITY_NAMED", "P1")
    notAsked(check(AtAnImage + "theorem FAR_NAMED : F by auto from Q1, Q2, Q3\n"), "FAR_NAMED", "Q1")
  }

  "a step whose goal names a refused definition" should "be told which name is missing and where it was refused" in {
    // The body is an equation between a number and a proposition, so it has no type.
    val report = check("define TWIN := \\n:num. n = T\n\ntheorem NAMES_IT : !n:num. TWIN n by auto\n")
    entry(report, "TWIN").status shouldBe Status.Refused
    notAsked(report, "NAMES_IT", "TWIN", "on line 1")
  }

  it should "be told so of a recursion, a constant and a constructor that were refused" in {
    val recursion = check(
      """datatype color = RED | GREEN
        |define SHADE : color -> num
        |  SHADE RED = 1
        |end
        |theorem NAMES_IT : SHADE GREEN = (2:num) by auto
        |""".stripMargin)
    entry(recursion, "SHADE").status shouldBe Status.Refused
    notAsked(recursion, "NAMES_IT", "SHADE", "on line 2")

    val constant = check("constant limit : nowhere\ntheorem NAMES_IT : limit < (3:num) by auto\n")
    entry(constant, "limit").status shouldBe Status.Refused
    notAsked(constant, "NAMES_IT", "limit", "on line 1")

    val constructor = check("datatype color = RED | GREEN nowhere\ntheorem NAMES_IT : RED = (3:num) by auto\n")
    entry(constructor, "color").status shouldBe Status.Refused
    notAsked(constructor, "NAMES_IT", "RED", "on line 1")
  }

  it should "be told so where a premise names it and the goal does not" in {
    val report = check(
      """define TWIN := \n:num. n = T
        |theorem ASSUMES_IT : !n:num. TWIN n ==> n = n + 1
        |proof
        |  fix n
        |  assume h
        |  by arith
        |qed
        |""".stripMargin)
    notAsked(report, "ASSUMES_IT", "TWIN", "on line 1")
  }

  it should "be told so of a definition an imported document was refused" in {
    val sources = Map(
      "Lib" -> "define TWIN := \\n:num. n = T\n",
      "Use" -> "import Lib\ntheorem NAMES_IT : !n:num. TWIN n by auto\n"
    )
    val use = new Workspace(elaborate, sources.get).check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    notAsked(use, "NAMES_IT", "TWIN", "in Lib on line 1")
  }

  it should "still be called false where the name is the proof's own variable" in {
    val report = check(
      """define x := \n:num. n = T
        |theorem OWN_VARIABLE : !y:real. y = y + 1
        |proof
        |  fix x
        |  by auto
        |qed
        |""".stripMargin)
    falseAtAPoint(report, "OWN_VARIABLE")
  }

  it should "be told so where the refused name is the library's, and prove what is a theorem of the library's constant" in {
    // Until 2026-12-26 the first was called false: at x = 1 the library's constant gives 1 and not 2,
    // which says nothing to somebody who wrote about the definition on line 1.
    val report = check(
      """define abs := \x:real. x + 1
        |theorem AS_DEFINED : !x:real. abs x = x + 1 by auto
        |theorem OF_THE_LIBRARY : !x:real. 0 <= abs x by auto
        |""".stripMargin)
    entry(report, "abs").status shouldBe Status.Refused
    notAsked(report, "AS_DEFINED", "abs is declared again on line 1")
    withClue(report.render) { entry(report, "OF_THE_LIBRARY").status shouldBe Status.Proved }
  }

  "a false claim in a document without axioms" should "be called false at its point" in {
    falseAtAPoint(check(PlainFalse), "PLAIN_FALSE")
  }

  it should "be called false where the claim is F and nothing was assumed" in {
    refuted(check("theorem FALSITY : F by auto\n"), "FALSITY").refutes shouldBe true
  }

  "a false arithmetic claim beside axioms the model cannot evaluate" should "not be called false, whatever the axioms are about" in {
    notAsked(check(AtAnImage + PlainFalse), "PLAIN_FALSE", "Q1", "no value for A, f")
    val beside = check(Budget + "theorem BESIDE_BUDGET : !x:real. x = x + 1 by auto\n")
    notAsked(beside, "BESIDE_BUDGET", "axiom B1", "no value for budget")
    // `docs/language.md` prints this document and the line it is answered with.
    val page = Files.readString(locate("docs/language.md"))
    page should include(Budget + "theorem BESIDE_BUDGET : !x:real. x = x + 1 by auto\n")
    page should include(s"refutation: ${refuted(beside, "BESIDE_BUDGET").reason}\n")
  }

  it should "still be called false where the model gives every axiom the value true" in {
    // An equation between reals among the premises, which the sampler declines: the axiom holds, so
    // it constrains nothing and has to leave the answer as it was.
    falseAtAPoint(check("axiom SUM : (2:real) + 2 = 4\n" + PlainFalse), "PLAIN_FALSE")
  }

  it should "be told the axioms cannot hold where one is false in the model" in {
    val report = check("axiom WRONG : 1 = (2:num)\n" + PlainFalse)
    refuted(report, "PLAIN_FALSE").kind shouldBe "contradictory"
    callsNothingFalse(report)
  }

  it should "be answered under the exact value of a linear axiom, which a Double does not hold" in {
    // Both sides of the first round to one `Double`, which was read as equality until 2026-12-24 and
    // the claim beside it called false, where it follows from the axiom as every claim does.
    val rounds = check("axiom ROUNDS : (100000000000000000000:real) + 1 = 100000000000000000000\n" + PlainFalse)
    refuted(rounds, "PLAIN_FALSE").kind shouldBe "contradictory"
    callsNothingFalse(rounds)
    // The two sides of the second are two `Double`s and one number.
    falseAtAPoint(check("axiom TENTHS : (1:real) / 10 + 2 / 10 = 3 / 10\n" + PlainFalse), "PLAIN_FALSE")
  }

  it should "keep a decision that nothing refutes the claim, which a further axiom cannot undo" in {
    refuted(check(Budget + "theorem HOLDS : !x:real. x <= x + 1 by ring\n"), "HOLDS").kind shouldBe "no-counterexample"
  }

  "A claim beside an axiom that is false" should "be told which axiom it follows from where no exact decision is formed" in {
    // Until 2026-12-25 the false axiom was handed to the sampler as a premise, and the sampler reads
    // it as true: both of these were called false. The first has a type variable and the second a
    // fact that is not linear, and either is enough for the question to be sampled.
    followsFrom(check(Rounds + AnyTwo), "ANY_TWO", "ROUNDS")
    followsFrom(check(Rounds +
      """theorem UNDER_A_SQUARE : !x:real. 0 < x * x ==> x = x + 1
        |proof
        |  fix x
        |  assume h
        |  by auto
        |qed
        |""".stripMargin), "UNDER_A_SQUARE", "ROUNDS")
  }

  it should "be told so beside an axiom that has no value" in {
    val beside = check(Budget + "axiom WRONG : 1 = (2:num)\n" + AnyTwo + "theorem FALSITY : F by settle\n")
    followsFrom(beside, "ANY_TWO", "WRONG")
    followsFrom(beside, "FALSITY", "WRONG")
  }

  it should "be told so of a false claim whose denial is linear" in {
    // With the axiom among the premises it was answered that no counterexample exists, which reads
    // as a claim that is good.
    followsFrom(check(Rounds + "theorem DESCENDS : !x:real. x + 1 < x by auto\n"), "DESCENDS", "ROUNDS")
  }

  it should "keep a decision about the claim itself, which the axiom does not make" in {
    refuted(check(Rounds + "theorem HOLDS : !x:real. x <= x + 1 by ring\n"), "HOLDS").kind shouldBe "no-counterexample"
  }

  it should "still be told first that a name in it was refused" in {
    notAsked(check(Rounds + "define TWIN := \\n:num. n = T\ntheorem NAMES_IT : !n:num. TWIN n by auto\n"), "NAMES_IT", "TWIN", "on line 2")
  }

  "A claim beside an axiom whose two sides round to one Double" should "not be called false where the axiom is false" in {
    FalseBelowADouble.foreach { case (name, axiom) =>
      val report = check(s"axiom $name : $axiom\n" + PlainFalse + AnyTwo + "theorem FALSITY : F by auto\n")
      callsNothingFalse(report)
      Vector("PLAIN_FALSE", "ANY_TWO", "FALSITY").foreach { claim =>
        withClue(report.render)(refuted(report, claim).reason should include(s"axiom $name"))
      }
    }
  }

  it should "not be told that everything follows where the axiom is true" in {
    TrueBelowADouble.foreach { case (name, axiom) =>
      val report = check(s"axiom $name : $axiom\n" + PlainFalse + AnyTwo)
      Vector("PLAIN_FALSE", "ANY_TWO").foreach { claim =>
        withClue(report.render)(refuted(report, claim).kind should not be "contradictory")
      }
    }
  }

  "A fact of the proof whose two sides round to one Double" should "not be a premise a claim is called false under" in {
    val report = check(
      """theorem UNDER_A_FACT : (100000000000000000000:real) + 1 = 100000000000000000000 ==> (!x:'a. !y:'a. x = y)
        |proof
        |  assume h
        |  fix x
        |  fix y
        |  by auto
        |qed
        |""".stripMargin)
    refuted(report, "UNDER_A_FACT")
    callsNothingFalse(report)
  }

  "An axiom" should "be a premise of the claims below it and of none above it" in {
    // `docs/language.md` says so where it says that no claim is called false under such an axiom.
    val report = check("theorem ABOVE : !x:real. x = x + 1 by auto\n" + Budget + "theorem BELOW : !x:real. x = x + 1 by auto\n")
    falseAtAPoint(report, "ABOVE")
    val below = refuted(report, "BELOW")
    below.kind shouldBe "never-asked"
    below.reason should include("axiom B1")
  }

  /** The model block of `report` is called false, once, and nothing else in the report is. */
  private def modelCalledFalse(report: Report): Unit = {
    refuted(report, "model").refutes shouldBe true
    withClue(report.render) {
      report.render.linesIterator.count(_.trim.startsWith("false:")) shouldBe 1
    }
    ()
  }

  "A proof in a model block" should "be called false where it fails, since it may not rest on the axioms it interprets" in {
    // A model's proof reaching an axiom of the domain is refused, so none is a premise of it. Until
    // 2026-12-25 all were, and `3 = 100` was not asked about for want of a value for the budget.
    modelCalledFalse(check(Budget + WrongModel))
    // An axiom that is false is no premise of its own proof either.
    modelCalledFalse(check("axiom WRONG : 1 = (2:num)\nmodel\n  axiom WRONG by arith\nend\n"))
  }

  it should "be called false so in a document that imports the axioms" in {
    val sources = Map("Base" -> Budget, "Use" -> ("import Base\n" + WrongModel))
    val use = new Workspace(elaborate, sources.get).check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    use.imports shouldBe empty
    modelCalledFalse(use)
  }

  it should "leave the claims after it under the axioms" in {
    val report = check(Budget + WrongModel + PlainFalse)
    modelCalledFalse(report)
    val claim = refuted(report, "PLAIN_FALSE")
    claim.kind shouldBe "never-asked"
    claim.reason should include("axiom B1")
  }

  "a contradiction that needs a function term" should "leave no claim of the document called false" in {
    val report = check(AtAnImage +
      """theorem FAR_SETTLE : F by settle
        |theorem FAR_NAMED : F by auto from Q1, Q2, Q3
        |theorem FAR_CLAIM : ~(A s) by settle
        |theorem PLAIN_FALSE : !x:real. x = x + 1 by auto
        |""".stripMargin)
    Vector("FAR_SETTLE", "FAR_NAMED", "FAR_CLAIM", "PLAIN_FALSE").foreach(notAsked(report, _, "Q1"))
  }

  "a true lemma named in the step does not silence a false claim" should "hold in a document without axioms" in {
    falseAtAPoint(check("theorem NAMED_LEMMA : !x:real. x + 1 = x by auto from ADD_SYM\n"), "NAMED_LEMMA")
  }

  "F over the axioms of an imported document" should "not be called false" in {
    val sources = Map("Far" -> AtAnImage, "Use" -> "import Far\ntheorem FAR_SETTLE : F by settle\n")
    val use = new Workspace(elaborate, sources.get).check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    use.imports shouldBe empty
    notAsked(use, "FAR_SETTLE", "Q1", "no value for A, f")
  }

  /** The report of `Use`, the document that imports the others. */
  private def use(sources: (String, String)*): Report = {
    val report = new Workspace(elaborate, sources.toMap.get).check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    withClue(report.render) { report.imports shouldBe empty }
    report
  }

  "A claim over the axioms of an imported document" should "not be called false where another document stands between them" in {
    val between = "import Far\ntheorem BETWEEN : (1:num) = 1 by auto\n"
    notAsked(use("Far" -> AtAnImage, "Mid" -> between, "Use" -> ("import Mid\n" + PlainFalse)), "PLAIN_FALSE", "Q1", "no value for A, f")
  }

  it should "be told which of them it follows from where one is false" in {
    followsFrom(use("Far" -> Rounds, "Use" -> ("import Far\n" + AnyTwo)), "ANY_TWO", "ROUNDS")
  }

  /** What the last cell of a session is told about whether its claim is false. */
  private def refutedInSession(cells: String*): Refuted =
    Session.of(Chain.standard, _ => None).runAll(cells.toVector).entries.last.outcome match {
      case Session.Outcome.Incomplete(_, problems) =>
        problems.flatMap(_.refuted).headOption.getOrElse(fail("the refusal carries no refutation"))
      case other => fail(s"expected an incomplete proof, got $other")
    }

  "A theorem in a session" should "not be called false beside what the session assumed" in {
    val answer = refutedInSession("declare p : bool", "assume P : p", "assume Q : ~p", "theorem FALSITY : F by auto")
    answer.kind shouldBe "never-asked"
    answer.reason should include("P (no value for p)")
  }

  it should "be told which assumption is false where the claim is sampled" in {
    val answer = refutedInSession(Rounds.replace("axiom", "assume").trim, AnyTwo.trim)
    answer.kind shouldBe "contradictory"
    answer.reason should include("axiom ROUNDS cannot")
  }

  it should "be told which name a cell before it was refused" in {
    val definition = refutedInSession("define TWIN := \\n:num. n = T", "theorem NAMES_IT : !n:num. TWIN n by auto")
    definition.kind shouldBe "never-asked"
    definition.reason should include("TWIN, whose declaration in cell 1")
    val constant = refutedInSession("ask T", "declare limit : nowhere", "theorem NAMES_IT : limit < (3:num) by auto")
    constant.kind shouldBe "never-asked"
    constant.reason should include("limit, whose declaration in cell 2")
  }

  it should "be told so where a premise names it and the goal does not" in {
    val answer = refutedInSession(
      "define TWIN := \\n:num. n = T",
      "theorem ASSUMES_IT : !n:num. TWIN n ==> n = n + 1\nproof\n  fix n\n  assume h\n  by arith\nqed")
    answer.kind shouldBe "never-asked"
    answer.reason should include("TWIN, whose declaration in cell 1")
  }

  /** What each theorem cell of a session importing `document` is told about whether its claim is false. */
  private def importedInSession(document: String, cells: String*): Map[String, Session.Outcome] = {
    val session = Session.of(Chain.standard, Map("Dom" -> document).get).runAll("import Dom" +: cells.toVector)
    withClue(session.render) {
      session.entries.head.outcome shouldBe a[Session.Outcome.Extended]
      session.render.linesIterator.map(_.trim).filter(_.startsWith("false:")).toVector shouldBe empty
    }
    session.entries.tail.map(entry => entry.outcome match {
      case proved: Session.Outcome.Proved => proved.name -> proved
      case incomplete: Session.Outcome.Incomplete => incomplete.name -> incomplete
      case other => fail(s"expected a theorem or its problems, got $other")
    }).toMap
  }

  private def refutedIn(outcomes: Map[String, Session.Outcome], name: String): Refuted = outcomes(name) match {
    case Session.Outcome.Incomplete(_, problems) =>
      problems.flatMap(_.refuted).headOption.getOrElse(fail("the refusal carries no refutation"))
    case other => fail(s"expected $name not to be proved, got $other")
  }

  "A claim in a session over the axioms of a document it imported" should "not be called false where they contradict each other" in {
    val outcomes = importedInSession(
      "constant p : bool\naxiom W1 : p\naxiom W2 : ~p\n",
      "theorem CITED : F by auto from W1, W2", "theorem UNCITED : F by auto", PlainFalse.trim)
    // The claim follows from them, so a point that refuted it would refute a theorem.
    outcomes("CITED") shouldBe a[Session.Outcome.Proved]
    Vector("UNCITED", "PLAIN_FALSE").foreach { name =>
      val answer = refutedIn(outcomes, name)
      answer.kind shouldBe "never-asked"
      answer.reason should include("axioms W1 (no value for p), W2 (no value for p)")
    }
  }

  it should "be told which axiom it follows from where one is false" in {
    val outcomes = importedInSession(
      "axiom W1 : (1:num) = 2\n", "theorem CITED : (1:num) = 2 by exact W1", "theorem UNCITED : F by auto")
    outcomes("CITED") shouldBe a[Session.Outcome.Proved]
    val answer = refutedIn(outcomes, "UNCITED")
    answer.kind shouldBe "contradictory"
    answer.reason should include("axiom W1 cannot, so every conclusion follows from it")
  }

  /** The report of `Use` as it is, whatever is wrong with it or with what it imports. */
  private def told(sources: (String, String)*): Report =
    new Workspace(elaborate, sources.toMap.get).check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report

  // Every answer quoted beside a case below is the one given by the commit before this section, where
  // the case failed.

  "A claim that follows from an axiom of a document left out" should "not be called false" in {
    // `false: settled: a point where the claim fails`, of a claim the second document proves.
    val plain = "constant p : bool\ndefine LIMIT := (3:num)\n"
    val small = "constant p : bool\naxiom SMALL : !n:num. n < 10\n"
    val claim = "theorem FOLLOWS : (12:num) < 10 by auto\n"
    val report = told("Plain" -> plain, "Small" -> small, "Use" -> ("import Plain\nimport Small\n" + claim))
    withClue(report.render) { report.imports should not be empty }
    notAsked(report, "FOLLOWS", "axiom SMALL in Small on line 2, which is not imported here")
    // The other way round it is in force, and it has no value.
    notAsked(told("Plain" -> plain, "Small" -> small, "Use" -> ("import Small\nimport Plain\n" + claim)), "FOLLOWS", "SMALL")
  }

  it should "not be called false in either order of two documents with one axiom each under one name" in {
    // `false:` in the first order, where the axiom that everything follows from is the second.
    val left = "axiom LIMIT : (2:real) + 2 = 4\n"
    val right = "axiom LIMIT : (2:real) + 2 = 5\n"
    val leftFirst = told("Left" -> left, "Right" -> right, "Use" -> ("import Left\nimport Right\n" + PlainFalse))
    notAsked(leftFirst, "PLAIN_FALSE", "axiom LIMIT in Right on line 1, which is not imported here")
    // The other way round it is the axiom in force, and everything follows from it.
    followsFrom(told("Left" -> left, "Right" -> right, "Use" -> ("import Right\nimport Left\n" + PlainFalse)), "PLAIN_FALSE", "LIMIT")
  }

  it should "still be called false where the document left out has no axiom, or one that is true" in {
    val first = "constant p : bool\n"
    falseAtAPoint(told("A" -> first, "B" -> (first + "define LIMIT := (3:num)\n"), "Use" -> ("import A\nimport B\n" + PlainFalse)), "PLAIN_FALSE")
    falseAtAPoint(
      told("A" -> first, "B" -> (first + "axiom SUM : (2:real) + 2 = 4\n"), "Use" -> ("import A\nimport B\n" + PlainFalse)), "PLAIN_FALSE")
  }

  it should "not be called false where the axiom is about a constant that is another one here" in {
    // `LIMIT = 2` holds of the first document's constant and not of the one it was written about. The
    // model has a value for neither, and this is what goes red the day it reads a document's definition.
    val report = told("Left" -> "define LIMIT := (2:num)\n", "Right" -> "define LIMIT := (3:num)\naxiom ODD : LIMIT = 2\n",
      "Use" -> ("import Left\nimport Right\n" + PlainFalse))
    notAsked(report, "PLAIN_FALSE", "axiom ODD in Right on line 2, which is not imported here")
  }

  "A claim below an import that brought nothing" should "be told which name nobody declares and which import may" in {
    // `false: settled: a point where the claim fails: FOO=4`, each time.
    val uses = "theorem USES : FOO = (3:num) by auto\n"
    notAsked(told("Use" -> ("import NoSuchDocument\n" + uses)), "USES", "FOO reads as a variable", "`import NoSuchDocument` on line 1")
    notAsked(told("Use" -> ("import Back\n" + uses), "Back" -> "import Use\ndefine FOO := (3:num)\n"), "USES",
      "FOO reads as a variable", "`import Back` on line 1")
    notAsked(told("Use" -> ("import Use\n" + uses)), "USES", "FOO reads as a variable", "`import Use` on line 1")
    notAsked(told("Use" -> ("import ../secret\n" + uses)), "USES", "FOO reads as a variable", "the `import` on line 1, which does not read")
    notAsked(told("Use" -> ("import Mid\n" + uses), "Mid" -> "import NoSuchDocument\n"), "USES",
      "FOO reads as a variable", "`import NoSuchDocument` in Mid on line 1")
  }

  it should "not be called false where it names nothing that is missing, since the import may have had an axiom" in {
    notAsked(told("Use" -> ("import NoSuchDocument\n" + PlainFalse)), "PLAIN_FALSE", "may follow from `import NoSuchDocument` on line 1")
    notAsked(told("Use" -> ("import Mid\n" + PlainFalse), "Mid" -> "import NoSuchDocument\n"), "PLAIN_FALSE",
      "`import NoSuchDocument` in Mid on line 1")
  }

  it should "be told so in a document checked on its own, and beside a development that does not build" in {
    // `false:` of both claims, by each door.
    val uses = "theorem USES : FOO = (3:num) by auto\n"
    val alone = elaborate.check("import Lib\n" + uses + PlainFalse)
    notAsked(alone, "USES", "FOO reads as a variable", "`import Lib` on line 1, which brought nothing")
    notAsked(alone, "PLAIN_FALSE", "may follow from `import Lib` on line 1")

    val broken = new Importable {
      def name: String = "Broken"
      def exported(chain: Chain) = throw new IllegalStateException("no development")
    }
    val beside = new Workspace(elaborate, Map("Use" -> ("import Broken\n" + uses + PlainFalse)).get,
      Developments.of(elaborate.chain, Importable.Found(Map("Broken" -> broken), Vector.empty)))
      .check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    notAsked(beside, "USES", "FOO reads as a variable", "what is in Broken, which does not build")
    notAsked(beside, "PLAIN_FALSE", "may follow from what is in Broken, which does not build")
  }

  "A claim below a part that does not read" should "be told which name is missing where the part would have declared it" in {
    def below(part: String, claim: String): Report = told("Use" -> s"$part\ntheorem USES : $claim by auto\n")
    // `false:` each time, at a value of the name.
    notAsked(below("define TWIN = \\n:num. n", "TWIN = (3:num)"), "USES", "TWIN, whose declaration on line 1")
    notAsked(below("define TRI : num -> num\n  TRI 0 = 0\n  TRI (SUC n) = TRI n + SUC n", "TRI (3:num) = (6:num)"), "USES",
      "TRI, whose declaration on line 1")
    notAsked(below("datatype color = RED | | BLUE", "RED = (3:num)"), "USES", "RED, whose declaration on line 1")
    notAsked(below("constant limit real", "limit = (3:real)"), "USES", "limit, whose declaration on line 1")
    notAsked(below("theorem BAD (1:num) = 1 by auto", "BAD = (3:num)"), "USES", "BAD, whose declaration on line 1")
    notAsked(below("defin LIM := (3:num)", "LIM = (3:num)"), "USES", "LIM, whose declaration on line 1")
    // And in a document that imports the one it is in.
    notAsked(told("Lib" -> "define TWIN = \\n:num. n\n", "Use" -> "import Lib\ntheorem USES : TWIN = (3:num) by auto\n"), "USES",
      "TWIN, whose declaration in Lib on line 1")
  }

  it should "not be called false where the part may have been an axiom" in {
    notAsked(told("Use" -> ("axiom SMALL !n:num. n < 10\n" + PlainFalse)), "PLAIN_FALSE", "axiom SMALL on line 1, which does not read")
    notAsked(told("Use" -> ("axoim SMALL : !n:num. n < 10\n" + PlainFalse)), "PLAIN_FALSE", "the `axoim` on line 1, which does not read")
  }

  it should "be told of each line passed over with a declaration above it, which may be a declaration misspelt" in {
    // `false:` each time: the reader goes on at the next line that starts a declaration, and nothing was
    // said of the lines between.
    val small = "SMALL : !n:num. n < 10\n"
    val open = "theorem OPEN : (1:num) = 1\n"
    def below(text: String): Report = told("Use" -> (text + PlainFalse))
    notAsked(below(s"${open}axoim $small"), "PLAIN_FALSE", "the `axoim` on line 2, which does not read")
    notAsked(below(s"${open}proof\n  have h : (1:num) = 1 by auto\naxoim $small"), "PLAIN_FALSE", "the `axoim` on line 4")
    notAsked(below(s"${open}proof\n  by ring\nassume $small"), "PLAIN_FALSE", "the `assume` on line 4")
    notAsked(below(s"${open}proof\n  byy ring\nqed\naxoim $small"), "PLAIN_FALSE", "the `axoim` on line 5")
    notAsked(below(s"define TRI : num -> num\n  TRI 0 = 0\naxoim $small"), "PLAIN_FALSE", "the `axoim` on line 3")
    notAsked(told("Use" -> s"${open}defin LIM := (3:num)\ntheorem USES : LIM = (3:num) by auto\n"), "USES", "LIM, whose declaration on line 2")
    // The controls: what is part of the declaration that does not read is no declaration of its own.
    falseAtAPoint(below(s"${open}proof\n  byy ring\nqed\n"), "PLAIN_FALSE")
    falseAtAPoint(below(s"${open}proof\n  have h : (1:num) = 1\n  proof\n    byy ring\n  qed\n  by ring\nqed\n"), "PLAIN_FALSE")
    falseAtAPoint(below("define TRI : num -> num\n  TRI 0 = 0\n  TRI (SUC n) = TRI n + SUC n\n"), "PLAIN_FALSE")
    falseAtAPoint(below("datatype color = RED | |\n  | BLUE\n"), "PLAIN_FALSE")
    falseAtAPoint(below(s"${open}proof\n  calc (1:num) = 1 by arith\n    _ = 1 by arith\n"), "PLAIN_FALSE")
    // And a comment nobody opened on its second line is text that may be anything.
    notAsked(below("-- a note\nthat goes on\n"), "PLAIN_FALSE", "the `that` on line 2, which does not read")
  }

  it should "be in a report that tells every line nobody read, as `docs/language.md` prints it" in {
    val shown = "theorem OPEN : (1:num) = 1\naxoim SMALL : !n:num. n < 10\ntheorem NEXT : (1:num) = 1 by arith\n"
    val report = told("Use" -> shown)
    val lines = report.render.linesIterator.take(3).toVector
    lines.map(_.takeWhile(_ != ' ')).distinct shouldBe Vector("line")
    lines(1) shouldBe "line 1: not read: lines 1 to 2, none of which was checked"
    lines(2) shouldBe "line 2: not read: `axoim` starts no declaration, and the one above it does not read"
    report.json should include("\"unread\":[{\"line\":1,\"message\":\"lines 1 to 2, none of which was checked\"},{\"line\":2,")
    val page = Files.readString(locate("docs/language.md"))
    page should include(shown)
    page should include(lines.mkString("\n", "\n", "\n"))
    // Where the error is on the only line, it is all there is to say.
    val one = told("Use" -> ("define TWIN = \\n:num. n\n" + PlainFalse))
    one.syntax.map(_.line) shouldBe Vector(1)
    one.render should not include "not read"
    one.json should not include "\"unread\""
    // And a notebook tells it with the errors of the cell.
    Session.of(Chain.standard, _ => None).runAll(Vector("theorem OPEN : (1:num) = 1\nproof\n  by ring\nassume SMALL : !n:num. n < 10"))
      .entries.last.outcome match {
        case Session.Outcome.Refused(reason, _) =>
          reason should include("line 1: not read: lines 1 to 4, none of which was checked")
          reason should include("line 4: not read: `assume` starts no declaration")
        case other => fail(s"expected a refused cell, got $other")
      }
  }

  it should "still be called false where the part is no axiom, or is written below the claim" in {
    Vector("define TWIN = \\n:num. n\n", "datatype color = RED | | BLUE\n", "constant limit real\n", "theorem BAD (1:num) = 1 by auto\n")
      .foreach(part => falseAtAPoint(told("Use" -> (part + PlainFalse)), "PLAIN_FALSE"))
    falseAtAPoint(told("Use" -> (PlainFalse + "axiom SMALL !n:num. n < 10\n")), "PLAIN_FALSE")
    falseAtAPoint(told("Use" -> (PlainFalse + "axiom SMALL : nowhere\n")), "PLAIN_FALSE")
  }

  "A claim below what was refused" should "still be asked, but where what was refused is an axiom" in {
    // An axiom, first for its name and then for its text.
    notAsked(told("Use" -> ("axiom SMALL : (1:num) = 1\naxiom SMALL : !n:num. n < 10\n" + PlainFalse)), "PLAIN_FALSE",
      "axiom SMALL on line 2, which was refused")
    notAsked(told("Use" -> ("axiom SMALL : nowhere\n" + PlainFalse)), "PLAIN_FALSE", "axiom SMALL on line 1, which was refused")
    // A theorem that failed is no premise: it holds where the axioms do, if it holds.
    falseAtAPoint(told("Use" -> ("theorem SMALL : !n:num. n < 10 by auto\n" + PlainFalse)), "PLAIN_FALSE")
    refuted(told("Use" -> "theorem SMALL : !n:num. n < 10 by auto\ntheorem FOLLOWS : (12:num) < 10 by auto\n"), "FOLLOWS").refutes shouldBe true
    // A definition and a datatype say nothing of a claim that does not name them.
    falseAtAPoint(told("Use" -> ("define TWIN := \\n:num. n = T\n" + PlainFalse)), "PLAIN_FALSE")
    falseAtAPoint(told("Use" -> ("datatype color = RED | GREEN nowhere\n" + PlainFalse)), "PLAIN_FALSE")
    falseAtAPoint(told("Use" -> ("constant limit : nowhere\n" + PlainFalse)), "PLAIN_FALSE")
    falseAtAPoint(told("Use" -> ("type num\n" + PlainFalse)), "PLAIN_FALSE")
    // An import that came in without what failed there: a theorem, and an axiom.
    falseAtAPoint(told("Lib" -> "theorem SMALL : !n:num. n < 10 by auto\n", "Use" -> ("import Lib\n" + PlainFalse)), "PLAIN_FALSE")
    notAsked(told("Lib" -> "axiom SMALL : nowhere\n", "Use" -> ("import Lib\n" + PlainFalse)), "PLAIN_FALSE",
      "axiom SMALL in Lib on line 1, which was refused")
  }

  it should "be asked with a `have` that failed as a fact, as the steps after it are checked" in {
    def after(have: String): Refuted = {
      val report = told("Use" -> s"theorem STEPS : (12:num) < 10\nproof\n  have h : $have by exact ADD_SYM\n  by ring\nqed\n")
      withClue(report.render) {
        val problems = entry(report, "STEPS").problems
        problems.map(_.line) shouldBe Vector(3, 4)
        problems.last.refuted.getOrElse(fail("the refusal carries no refutation"))
      }
    }
    // A point where the `have` fails says nothing of a goal written to follow from it.
    after("(1:num) = 2").refutes shouldBe false
    after("(1:num) < 2").refutes shouldBe true
  }

  "A claim naming what is declared twice" should "be told which declaration was refused, and not be called false" in {
    // `false:` of the library's `abs`, at a point where the definition written gives what the claim says.
    val second = "theorem SECOND : !x:real. abs x = x + 1 by auto\n"
    notAsked(told("Lib" -> "define abs := \\x:real. x + 1\n", "Use" -> ("import Lib\n" + second)), "SECOND", "abs is declared again in Lib on line 1")
    // A constant a document defines has no value in the model, so nothing was called false of one, and
    // the answer was that the model says nothing.
    notAsked(told("Use" -> "define LIM := (2:num)\ndefine LIM := (3:num)\ntheorem SECOND : LIM = 3 by auto\n"), "SECOND",
      "LIM is declared again on line 2")
  }

  it should "be told so of a type as of a constant, and the two are two names" in {
    // `false:` of the library's numbers, and it is so of every type with two values.
    val written = "datatype num = LOW | HIGH\n"
    val claim = "!x:num. !y:num. !z:num. x = y \\/ (y = z \\/ x = z)"
    notAsked(told("Use" -> s"${written}theorem SECOND : $claim by auto\n"), "SECOND", "num is declared again on line 1")
    notAsked(told("Lib" -> written, "Use" -> s"import Lib\ntheorem SECOND : $claim by auto\n"), "SECOND", "num is declared again in Lib on line 1")
    notAsked(told("Use" -> s"datatype num\ntheorem SECOND : $claim by auto\n"), "SECOND", "num is declared again on line 1")
    // The controls: a type refused under the name of a constant, and a constant under that of a type.
    falseAtAPoint(told("Use" -> "type abs\ntype abs\ntheorem SECOND : !x:real. abs x = x + 1 by auto\n"), "SECOND")
    refuted(told("Use" -> "constant num : nowhere\ntheorem SECOND : !n:num. n = n + 1 by auto\n"), "SECOND").refutes shouldBe true
  }

  it should "not be called false below an axiom that names it, which is refused since it may be about the other one" in {
    // `false:` of `PLAIN_FALSE`, the axiom being accepted. It holds of the library's `abs`, and of the
    // one written it does not, so there every claim follows from it.
    val written = "define abs := \\x:real. x\n"
    val axiom = "axiom SAME : abs (0 - 1) = 1\n"
    val below = told("Use" -> (written + axiom + PlainFalse))
    entry(below, "SAME").status shouldBe Status.Refused
    entry(below, "SAME").problems.map(_.reason) shouldBe
      Vector("abs is declared again on line 1, which was not accepted, so nothing says which of the two is meant here")
    notAsked(below, "PLAIN_FALSE", "may follow from axiom SAME on line 2, which was refused")
    notAsked(told("Lib" -> (written + axiom), "Use" -> ("import Lib\n" + PlainFalse)), "PLAIN_FALSE", "axiom SAME in Lib on line 2, which was refused")
    // Refused, for its name here, it is not one that is known to be true.
    val refused = "axiom ADD_SYM : abs (0 - 1) = 1\n"
    notAsked(told("Use" -> (written + refused + PlainFalse)), "PLAIN_FALSE", "may follow from axiom ADD_SYM on line 2, which was refused")
    falseAtAPoint(told("Use" -> (refused + PlainFalse)), "PLAIN_FALSE")
    falseAtAPoint(told("Use" -> (axiom + PlainFalse)), "PLAIN_FALSE")
  }

  it should "be called false where what was refused under the name is a fact" in {
    val report = told("Use" -> "theorem abs : (1:num) = 2 by auto\ntheorem SECOND : !x:real. abs x = x + 1 by auto\n")
    entry(report, "abs").status shouldBe Status.Incomplete
    falseAtAPoint(report, "SECOND")
  }

  it should "be answered by a declaration accepted after the refused one, and by none accepted before it" in {
    // Before it: the first import's stands, and the document cannot declare the name again.
    val before = told("A" -> "define LIM := (2:num)\n", "B" -> "define LIM := (3:num)\n",
      "Use" -> "import A\nimport B\ndefine LIM := (4:num)\ntheorem SECOND : LIM = (3:num) by auto\n")
    entry(before, "LIM").status shouldBe Status.Refused
    notAsked(before, "SECOND", "LIM is declared again in B on line 1")
    // After it, which only a constructor's name can be, since a definition takes the name of its fact
    // whether or not it was accepted. A claim between the two is told that the name is missing, and one
    // below the second is asked, and told that the model has no value for a constant of a document.
    val shared = "constant p : bool\n"
    val refused = "datatype color = RED | GREEN nowhere\n"
    val below = "theorem BETWEEN : RED = (3:num) by auto\ndefine RED := (4:num)\ntheorem SECOND : RED = (3:num) by auto\n"
    Vector(
      told("Use" -> (refused + below)) -> "on line 1",
      told("Lib" -> refused, "Use" -> ("import Lib\n" + below)) -> "in Lib on line 1",
      told("A" -> shared, "B" -> (shared + "datatype color = RED | GREEN\n"), "Use" -> ("import A\nimport B\n" + below)) -> "in B on line 2"
    ).foreach { case (report, where) =>
      withClue(report.render) {
        entry(report, "RED").status shouldBe Status.Defined
        notAsked(report, "BETWEEN", s"RED, whose declaration $where was not accepted here")
        notAsked(report, "SECOND", "the model says nothing about what the claim mentions")
      }
    }
  }

  it should "leave every other claim called false as it was, and what is lost is counted" in {
    val twice = "define LIM := (2:num)\ndefine LIM := (3:num)\n"
    val ofLim = "theorem FIRST : LIM = 2 by simp [LIM]\ntheorem SECOND : LIM = 3 by auto\ntheorem NEITHER : LIM = 4 by auto\n" + PlainFalse
    val ofAbs = "theorem FIRST : !x:real. 0 <= abs x by auto\ntheorem SECOND : !x:real. abs x = x + 1 by auto\n" +
      "theorem NEITHER : !x:real. abs x = x + 2 by auto\n" + PlainFalse
    val reports = Vector(
      told("Use" -> (twice + ofLim)),
      told("Lib" -> twice, "Use" -> ("import Lib\n" + ofLim)),
      told("A" -> "define LIM := (2:num)\n", "B" -> "define LIM := (3:num)\n", "Use" -> ("import A\nimport B\n" + ofLim)),
      told("Use" -> ("define abs := \\x:real. x + 1\n" + ofAbs)),
      told("Lib" -> "define abs := \\x:real. x + 1\n", "Use" -> ("import Lib\n" + ofAbs)))
    def calledFalse(name: String): Int = reports.count(refuted(_, name).refutes)
    // Before, of these five: 2, 2 and 5.
    info(s"of ${reports.size} documents: ${calledFalse("SECOND")} call false what the refused declaration says, " +
      s"${calledFalse("NEITHER")} what neither says, ${calledFalse("PLAIN_FALSE")} what names neither")
    reports.foreach(report => withClue(report.render) { entry(report, "FIRST").status shouldBe Status.Proved })
    calledFalse("SECOND") shouldBe 0
    calledFalse("NEITHER") shouldBe 0
    calledFalse("PLAIN_FALSE") shouldBe reports.size
  }

  "A claim in a session" should "be told which name is missing where the cell that would have given it was refused" in {
    // `false: ... BAD=4` and the like, each time.
    Vector(
      "theorem BAD : (1:num) = 2 by auto" -> "BAD, whose declaration in cell 1",
      "theorem BAD (1:num) = 2 by auto" -> "BAD, whose declaration in cell 1",
      "prove BAD : (1:num) = 2" -> "BAD, whose declaration in cell 1",
      "derive BAD : nowhere" -> "BAD, whose declaration in cell 1",
      "assume BAD : nowhere" -> "BAD, whose declaration in cell 1",
      "import NoSuchDocument" -> "BAD reads as a variable here, and may be declared by `import NoSuchDocument` in cell 1",
      "defin BAD := (3:num)" -> "BAD reads as a variable here, and may be declared by `defin BAD := (3:num)` in cell 1"
    ).foreach { case (cell, said) =>
      val answer = refutedInSession(cell, "theorem USES : BAD = (3:num) by auto")
      withClue(cell) { answer.kind shouldBe "never-asked"; answer.reason should include(said) }
    }
  }

  it should "not be called false where a cell that assumed or imported was refused" in {
    val refusedAssumption = refutedInSession("assume SMALL : nowhere", PlainFalse.trim)
    refusedAssumption.kind shouldBe "never-asked"
    refusedAssumption.reason should include("may follow from the assumption SMALL in cell 1, which was refused")
    val refusedImport = refutedInSession("import NoSuchDocument", PlainFalse.trim)
    refusedImport.kind shouldBe "never-asked"
    refusedImport.reason should include("may follow from `import NoSuchDocument` in cell 1, which was refused")
    // A theorem whose proof is not closed takes the lines after it into its cell.
    val taken = refutedInSession("theorem OPEN : (1:num) = 1\nproof\n  by ring\nassume SMALL : !n:num. n < 10", PlainFalse.trim)
    taken.kind shouldBe "never-asked"
    taken.reason should include("may follow from the `assume` in cell 1, which does not read")
  }

  it should "be called false again once the cell was written right, and beside a refused cell that assumes nothing" in {
    refutedInSession("assume SUM : nowhere", "assume SUM : (2:real) + 2 = 4", PlainFalse.trim).refutes shouldBe true
    refutedInSession("define LIM := nowhere", "define LIM := (3:num)", "theorem SECOND : LIM = 4 by auto").reason should
      include("the model says nothing about what the claim mentions")
    Vector("define LIM := nowhere", "theorem BAD : (1:num) = 2 by auto", "help", "ask", "find").foreach { cell =>
      withClue(cell) { refutedInSession(cell, PlainFalse.trim).refutes shouldBe true }
    }
  }

  it should "not be called false of a constant whose second declaration was refused" in {
    // `false:` of the library's `abs`.
    val answer = refutedInSession("define abs := \\x:real. x + 1", "theorem SECOND : !x:real. abs x = x + 1 by auto")
    answer.kind shouldBe "never-asked"
    answer.reason should include("abs is declared again in cell 1")
    // And of any claim below an assumption that names it.
    val below = refutedInSession("define abs := \\x:real. x", "assume SAME : abs (0 - 1) = 1", PlainFalse.trim)
    below.kind shouldBe "never-asked"
    below.reason should include("the assumption SAME in cell 2, which was refused")
    refutedInSession("assume SAME : abs (0 - 1) = 1", PlainFalse.trim).refutes shouldBe true
    // Withdrawn, the definition is meant by nobody: the assumption is about the library's constant, where it holds.
    val told = Session.of(Chain.standard, _ => None).runAll(Vector("define abs := \\x:real. x", "withdraw 1", "assume SAME : abs (0 - 1) = 1", PlainFalse.trim))
    told.entries.map(_.outcome) match {
      case Vector(Session.Outcome.Refused(_, _), Session.Outcome.Report(_), Session.Outcome.Extended(_), Session.Outcome.Incomplete(_, problems)) =>
        problems.flatMap(_.refuted).map(_.refutes) shouldBe Vector(true)
      case other => fail(s"expected the assumption taken and the claim refuted, got $other")
    }
  }

  it should "be called false again once the cell that was refused is withdrawn, whatever it was" in {
    Vector("assum SMALL : !n:num. n < 10", "import Nowhere", "assume SMALL : !n:num. n < T", "define abs := \\x:real. x").foreach { cell =>
      withClue(cell) {
        refutedInSession(cell, "theorem SECOND : !x:real. abs x = x + 1 by auto").kind shouldBe "never-asked"
        refutedInSession(cell, "withdraw 1", "theorem SECOND : !x:real. abs x = x + 1 by auto").refutes shouldBe true
      }
    }
  }

  "`ask` in a session" should "not answer that a claim fails where it names what a cell was refused" in {
    // `Fails: !x:num. x = 3`, of a claim about TWIN.
    def last(cells: String*): Session.Outcome = Session.of(Chain.standard, _ => None).runAll(cells.toVector).entries.last.outcome
    last("define TWIN := nowhere", "ask TWIN = (3:num)") match {
      case Session.Outcome.Refused(reason, Some(next)) =>
        reason should include("TWIN = (3:num) was not asked")
        next should include("TWIN, whose declaration in cell 1")
      case other => fail(s"expected the claim not to be asked, got $other")
    }
    // A theorem about every value of the variable is one still.
    last("define TWIN := nowhere", "ask TWIN + 0 = (TWIN:num)") shouldBe a[Session.Outcome.Report]
    last("ask (12:num) < 10") shouldBe a[Session.Outcome.Report]
  }

  /** An axiom, and whether everything follows from it. None of the claims below follows from the others. */
  private final case class Axiom(name: String, needs: String, says: String, contradictory: Boolean)

  private val Axioms: Vector[Axiom] = Vector(
    Axiom("true", "", "(2:real) + 2 = 4", contradictory = false),
    Axiom("true of every number", "", "!n:num. 0 <= n", contradictory = false),
    Axiom("about a constant", "constant budget : real\n", "budget = 100", contradictory = false),
    Axiom("false", "", "(2:real) + 2 = 5", contradictory = true),
    Axiom("false of some number", "", "!n:num. n < 10", contradictory = true)
  )

  /** Claims that are false, and follow from an axiom where everything does. */
  private val FalseClaims: Vector[(String, String)] =
    Vector("PLAIN" -> "!x:real. x = x + 1", "TWELVE" -> "(12:num) < 10", "SUM" -> "(1:real) + 1 = 3", "FALSITY" -> "F")

  private val claims: String = FalseClaims.map { case (name, says) => s"theorem $name : $says by auto\n" }.mkString

  /** A way for an axiom written above a claim not to be in force, and whether what it says is known then. */
  private val Ways: Vector[(String, Boolean, Axiom => Vector[(String, String)])] = {
    def alone(text: Axiom => String): Axiom => Vector[(String, String)] = axiom => Vector("Use" -> (axiom.needs + text(axiom) + claims))
    Vector(
      ("refused for its name", true, alone(a => s"theorem AX : (1:num) = 1 by auto\naxiom AX : ${a.says}\n")),
      ("refused for a name in it", false, alone(a => s"axiom AX : (${a.says}) /\\ FOO = (1:num)\n")),
      ("with no colon", false, alone(a => s"axiom AX ${a.says}\n")),
      ("misspelt", false, alone(a => s"axoim AX : ${a.says}\n")),
      ("in a document nobody finds", false, _ => Vector("Use" -> ("import Lib\n" + claims))),
      ("in a document nobody finds, behind another", false, _ => Vector("Mid" -> "import Lib\n", "Use" -> ("import Mid\n" + claims))),
      ("in a document that imports this one", false,
        a => Vector("Lib" -> s"import Use\n${a.needs}axiom AX : ${a.says}\n", "Use" -> ("import Lib\n" + claims))),
      ("in a document left out", true,
        a => Vector("First" -> "constant p : bool\n", "Lib" -> s"constant p : bool\n${a.needs}axiom AX : ${a.says}\n",
          "Use" -> ("import First\nimport Lib\n" + claims))),
      ("in a document built on one left out", true,
        a => Vector("First" -> "constant p : bool\n", "Lib" -> "constant p : bool\n", "Built" -> s"import Lib\n${a.needs}axiom AX : ${a.says}\n",
          "Use" -> ("import First\nimport Built\n" + claims))),
      ("refused in the document imported", true,
        a => Vector("Lib" -> s"${a.needs}theorem AX : (1:num) = 1 by auto\naxiom AX : ${a.says}\n", "Use" -> ("import Lib\n" + claims)))
    )
  }

  "No claim that follows from an axiom that is not in force" should "be called false, whatever keeps the axiom out" in {
    def calledFalse(sources: Vector[(String, String)]): Vector[String] = {
      val report = told(sources*)
      withClue(report.render) { FalseClaims.map(_._1).filter(refuted(report, _).refutes) }
    }
    val inForce = Axioms.map(axiom => axiom -> calledFalse(Vector("Use" -> s"${axiom.needs}axiom AX : ${axiom.says}\n$claims"))).toMap
    val below = Axioms.map(axiom => calledFalse(Vector("Use" -> s"${axiom.needs}${claims}axiom AX : nowhere\n")))
    withClue("a claim above the axiom") { below.foreach(_ shouldBe FalseClaims.map(_._1)) }

    val answers = for { (way, known, sources) <- Ways; axiom <- Axioms } yield (way, known, axiom, calledFalse(sources(axiom)))
    val claimed = FalseClaims.size
    val wrong = answers.collect { case (way, _, axiom, said) if axiom.contradictory => s"$way, ${axiom.name}" -> said }
    val right = answers.filterNot(_._3.contradictory)
    val asked = right.map(_._4.size).sum
    info(s"$asked of ${right.size * claimed} false claims are called false, and ${right.map(answer => inForce(answer._3).size).sum} with the axiom in force")
    info(s"${wrong.map(_._2.size).sum} of ${wrong.size * claimed} claims that follow from the axiom are called false")
    Ways.foreach { case (way, _, _) =>
      val here = right.filter(_._1 == way)
      info(s"$way: ${here.map(_._4.size).sum} of ${here.size * claimed} false claims are called false, and " +
        s"${here.map(answer => inForce(answer._3).size).sum} with the axiom in force")
    }
    wrong.size shouldBe Ways.size * 2
    right.size shouldBe Ways.size * 3
    wrong.filter(_._2.nonEmpty) shouldBe empty
    // Where what it says is known the claim is told what it is told under the axiom, and nothing where it is not.
    right.foreach { case (way, known, axiom, said) =>
      withClue(s"$way, ${axiom.name}") { said shouldBe (if (known) inForce(axiom) else Vector.empty) }
    }
    Axioms.filter(_.contradictory).foreach(axiom => withClue(axiom.name) { inForce(axiom) shouldBe empty })
    // The question was asked of something: the axiom that is true takes nothing away.
    inForce(Axioms.head) shouldBe FalseClaims.map(_._1)
  }

  "The reason a question was not put" should "name three axioms and count the rest" in {
    val five = Vector("K1", "K2", "K3", "K4", "K5").map(_ -> Vector("c"))
    val message = Remedy.unvalued(five).message
    message should include("K3 (no value for c) and 2 more")
    message should not include "K4"
    Remedy.unvalued(five.take(3)).message should not include "more,"
  }

  "The reason everything follows" should "name the false axioms the same way" in {
    Remedy.failing(Vector("K1", "K2", "K3", "K4")).message should
      include("axioms K1, K2, K3 and 1 more cannot, so every conclusion follows from them")
  }
}
