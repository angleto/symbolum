package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.theories.Chain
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

  it should "still be called false where the name is a theorem's or an axiom's, which no claim can write" in {
    val report = check(
      """theorem x : (1:real) = 2 by auto
        |theorem ABOUT_X : (x:real) = x + 1 by auto
        |""".stripMargin)
    entry(report, "x").status shouldBe Status.Incomplete
    falseAtAPoint(report, "ABOUT_X")

    val axiom = check("axiom x : (1:real) = T\ntheorem ABOUT_X : (x:real) = x + 1 by auto\n")
    entry(axiom, "x").status shouldBe Status.Refused
    falseAtAPoint(axiom, "ABOUT_X")

    val sources = Map(
      "Lib" -> "theorem x : (1:real) = 2 by auto\n",
      "Use" -> "import Lib\ntheorem ABOUT_X : (x:real) = x + 1 by auto\n"
    )
    val use = new Workspace(elaborate, sources.get).check(Vector("Use")).find("Use").getOrElse(fail("Use was not checked")).report
    falseAtAPoint(use, "ABOUT_X")
  }

  it should "be answered about the library's constant where the refused name is the library's" in {
    // The definition is refused for its name, which still reads, so the claim is one a point can refute.
    val report = check(
      """define abs := \x:real. x + 1
        |theorem AS_DEFINED : !x:real. abs x = x + 1 by auto
        |theorem OF_THE_LIBRARY : !x:real. 0 <= abs x by auto
        |""".stripMargin)
    entry(report, "abs").status shouldBe Status.Refused
    falseAtAPoint(report, "AS_DEFINED")
    withClue(report.render) { entry(report, "OF_THE_LIBRARY").status shouldBe Status.Proved }
  }

  "a false claim in a document without axioms" should "be called false at its point" in {
    falseAtAPoint(check(PlainFalse), "PLAIN_FALSE")
  }

  it should "be called false where it binds a variable, whatever is assumed of a fixed one" in {
    // The bound variable has no name of its own, and the search gave it the fixed one's: the claim
    // was asked at 5 alone, and the report said that no counterexample exists.
    val report = check(
      """theorem ITS_OWN : !x:real. x = 5 ==> !y:real. y <= 5
        |proof
        |  fix x
        |  assume h
        |  by auto
        |qed
        |""".stripMargin)
    falseAtAPoint(report, "ITS_OWN")
    refuted(report, "ITS_OWN").reason should include("y=")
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
