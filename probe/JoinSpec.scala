package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.theories.Chain
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import java.nio.file.{Files, Path, Paths}

/**
 * Every small set of documents that declare one name, imported together: a document checks with all
 * that they declared, or it is refused with a problem that says the name.
 *
 * == What it is for ==
 *
 * From 7.0.10 to 7.0.17 a document could import two others and be reported `ok` with a proof of `F`,
 * each of the two being coherent alone. An imported declaration was dropped where an earlier import
 * had its name for something else, and the axioms about it were read about whatever had the name. The
 * cases that showed it were found by hand, one after the other, and a list of the cases found covers
 * what somebody found. So the cases here are generated: every way of declaring a name, in every pair
 * of documents of up to two declarations, in both orders, with and without `sharing`.
 *
 * == The two oracles ==
 *
 * What is expected is computed from [[Kind]], a table written by hand from `docs/language.md`: which
 * of the three spaces each declaration puts the name in, and whether it only states that the name
 * exists. Nothing of `Environment` is read, and the documents go through `Workspace` and `Session` as
 * a user's do. The second oracle knows no rule at all: documents each coherent alone, one saying that
 * a thing is so and another that it is not, are put before a proof of `F` that would work, and no
 * answer may be `ok`. Its control is one document that says both, where that proof is accepted.
 *
 * Every test prints how many cases it ran and how many were wrong, and asserts that it ran some.
 */
class JoinSpec extends AnyFlatSpec with Matchers {

  private lazy val elaborate: Elaborate = Elaborate.standard

  private enum Space {
    case Type, Constant, Fact
  }

  /**
   * A way to declare `q`. `text` and `seen` are given the number of the document, which every other
   * name in it ends with, so that `q` is the only name two documents have in common. `seen` is a
   * declaration that is accepted where this one is held, and refused where `q` is not that.
   *
   * @param states for a `type` and a `constant`, what is stated of the name and nothing more
   */
  private final case class Kind(name: String, takes: Set[Space], states: Option[String], text: Int => String, seen: Int => String)

  private val kinds: Vector[Kind] = {
    import Space.*
    def typed(i: Int): String = s"define SEEN_TYPE$i := \\x:q. x\n"
    Vector(
      Kind("type", Set(Type), Some("type"), _ => "type q\n", typed),
      Kind("constant:bool", Set(Constant), Some("bool"), _ => "constant q : bool\n", i => s"define SEEN_CONSTANT$i := (q ==> q)\n"),
      Kind("constant:num", Set(Constant), Some("num"), _ => "constant q : num\n", i => s"define SEEN_CONSTANT$i := (q < 3)\n"),
      Kind("define", Set(Constant, Fact), None, _ => "define q := (T /\\ T)\n", i => s"theorem SEEN_FACT$i : q = (T /\\ T) by exact q\n"),
      Kind("equations", Set(Constant, Fact), None,
        i => s"datatype tone$i = LOW$i | HIGH$i\n\ndefine q : tone$i -> bool\n  q LOW$i = T\n  q HIGH$i = F\nend\n",
        i => s"define SEEN_CONSTANT$i := (q LOW$i)\n"),
      Kind("datatype", Set(Type), None, i => s"datatype q = RED$i | BLUE$i\n",
        i => typed(i) + s"theorem SEEN_FREE$i : ~(RED$i = BLUE$i) by exact RED${i}_NOT_BLUE$i\n"),
      Kind("constructor", Set(Constant), None, i => s"datatype hue$i = q | OTHER$i\n",
        i => s"theorem SEEN_CONSTANT$i : ~(q = OTHER$i) by exact q_NOT_OTHER$i\n"),
      Kind("type and constructor", Set(Type, Constant), None, i => s"datatype q = q | OTHER$i\n",
        i => typed(i) + s"theorem SEEN_CONSTANT$i : ~(q = OTHER$i) by exact q_NOT_OTHER$i\n"),
      Kind("theorem", Set(Fact), None, _ => "theorem q : T by auto\n", i => s"theorem SEEN_FACT$i : T by exact q\n"),
      Kind("axiom", Set(Fact), None, _ => "axiom q : (1:num) = 1\n", i => s"theorem SEEN_FACT$i : (1:num) = 1 by exact q\n")
    )
  }

  /** What a document declares of `q`: nothing, one thing, or two in different spaces, which is all one document may. */
  private final case class Content(kinds: Vector[Kind]) {
    def name: String = if (kinds.isEmpty) "nothing" else kinds.map(_.name).mkString(" + ")
    def text(i: Int): String = kinds.map(_.text(i)).mkString + s"theorem OTHER_FACT$i : T by auto\n"
    def seen(i: Int): String = kinds.map(_.seen(i)).mkString + s"theorem SEEN_OTHER$i : T by exact OTHER_FACT$i\n"
    def takes(space: Space): Boolean = kinds.exists(_.takes.contains(space))

    /** What is stated of `q` in that space, where nothing more is said of it. */
    def states(space: Space): Option[String] = kinds.find(_.takes.contains(space)).flatMap(_.states)
  }

  private val nothing: Content = Content(Vector.empty)
  private val singles: Vector[Content] = kinds.map(kind => Content(Vector(kind)))
  private val contents: Vector[Content] = (nothing +: singles) ++
    kinds.combinations(2).filter { case pair => pair(0).takes.intersect(pair(1).takes).isEmpty }.map(Content(_))
  private val stating: Vector[Content] = contents.filter(content => Space.values.exists(content.states(_).nonEmpty))

  /** A document by what it declares, its number, and whether the line that imports it ends `sharing q`. */
  private final case class Taken(content: Content, number: Int, said: Boolean = false) {
    def document: String = s"D$number"
    def line: String = s"import $document${if (said) " sharing q" else ""}\n"
    def label: String = s"$document {${content.name}}${if (said) " sharing q" else ""}"
  }

  private def numbered(contents: Content*): Vector[Taken] = contents.toVector.zipWithIndex.map { case (content, at) => Taken(content, at + 1) }

  /** The spaces of the theory in which two or more of `documents` only state `q`. */
  private def statedTwice(documents: Vector[Taken]): Set[Space] =
    Space.values.toSet.filter(space => documents.count(_.content.states(space).nonEmpty) > 1)

  /** What `sharing q` says on the import of `taken`: the one space it can mean, and nothing where it could mean two. */
  private def saying(taken: Taken, documents: Vector[Taken]): Set[Space] = {
    val meant = statedTwice(documents).filter(taken.content.states(_).nonEmpty)
    if (taken.said && meant.size == 1) meant else Set.empty
  }

  /**
   * The spaces in which `q` is two things: two documents take it there, and they do not both state it
   * alike with their imports saying that it is shared: one of the two where they are two, and every
   * one where they are more.
   */
  private def twoThings(documents: Vector[Taken]): Set[Space] = Space.values.toSet.filter { space =>
    val holders = documents.filter(_.content.takes(space))
    val stated = holders.map(_.content.states(space))
    holders.size > 1 && (stated.contains(None) || stated.distinct.size > 1 || holders.count(!saying(_, documents).contains(space)) > (if (holders.size == 2) 1 else 0))
  }

  /** The imports that say `q` is shared where no two documents state it, one of them theirs. */
  private def idle(documents: Vector[Taken]): Vector[Taken] =
    documents.filter(taken => taken.said && !statedTwice(documents).exists(taken.content.states(_).nonEmpty))

  private enum Expected {
    case Held

    /** To be refused, `q` being two things that would be taken for one or lose one of the two. */
    case TwoThings

    /** To be refused, a line saying that `q` is shared where it is shared with nothing. */
    case SharesNothing
  }

  private def expected(documents: Vector[Taken]): Expected =
    if (twoThings(documents).nonEmpty) Expected.TwoThings else if (idle(documents).nonEmpty) Expected.SharesNothing else Expected.Held

  /* ------------------------------------------------------------------ what the system answers */

  /** One answer, and what was said of the imports where it is not `ok`. */
  private enum Answer {
    case Ok
    case Told(reasons: Vector[String])
    case NotOk(report: String)
  }

  /** Each document checked by itself, once, and found to check; it imports nothing, so it is the same in every case. */
  private val checked = scala.collection.concurrent.TrieMap.empty[(String, String), Workspace.Done]

  private def alone(name: String, text: String): Workspace.Done = checked.getOrElseUpdate((name, text), {
    val done = new Workspace(elaborate, Map(name -> text).get).check(Vector(name)).done.head
    withClue(s"$name by itself:\n$text\n${done.report.render}\n") { done.report.ok shouldBe true }
    done
  })

  private def alone(taken: Taken): Workspace.Done = alone(taken.document, taken.content.text(taken.number))

  /** `Main` and what `texts` puts between, checked over documents that are checked already, in that order. */
  private def over(documents: Vector[Workspace.Done], texts: Map[String, String]): Workspace.Checked =
    new Workspace(elaborate, texts.get).check(Vector("Main"), Workspace.Checked(documents))

  private def answer(documents: Vector[Taken], texts: (String, String)*): Answer = {
    val result = over(documents.map(alone), texts.toMap)
    if (result.ok) Answer.Ok
    else
      result.done.flatMap(_.report.imports.map(_.reason)).filter(names) match {
        case reasons if reasons.isEmpty || reasons.exists(afterwards) => Answer.NotOk(result.done.filterNot(_.report.ok).map(done => s"${done.name}: ${done.report.render}").mkString("\n"))
        case reasons => Answer.Told(reasons)
      }
  }

  private def names(reason: String): Boolean = reason.split("[^A-Za-z0-9_]+").contains("q")

  /**
   * Whether that is the refusal of the check made after a join, which says that the program is at
   * fault. It is there in case two names that clash are let through, so no answer here may be its.
   */
  private def afterwards(reason: String): Boolean = reason.contains("is not what the theory has under that name")

  /** What is wrong in one answer, in a word, and nothing where it is what was expected. */
  private def wrong(expected: Expected, answer: Answer): Option[String] = (expected, answer) match {
    case (Expected.Held, Answer.Ok) => None
    case (Expected.Held, _) => Some("right and refused")
    case (_, Answer.Told(_)) => None
    case (_, Answer.NotOk(_)) => Some("refused for something else")
    case (Expected.TwoThings, Answer.Ok) => Some("two things accepted")
    case (Expected.SharesNothing, Answer.Ok) => Some("a sharing of nothing accepted")
  }

  /** A case: what it is called in a failure, what is expected of it, and what is answered. */
  private final case class Case(label: String, expected: Expected, answer: () => Answer)

  /** Every case of a class, with how many there were and how many answered wrong, and the first of those. */
  private def all(what: String, cases: Vector[Case]): Unit = {
    val answered = cases.map(one => (one, one.answer()))
    val failures = answered.flatMap { case (one, got) => wrong(one.expected, got).map(word => (one, got, word)) }
    val counted = failures.groupBy(_._3).toVector.map { case (word, found) => s"${found.size} $word" }.sorted
    info(s"$what: ${cases.size} cases, ${cases.count(_.expected != Expected.Held)} to be refused, ${failures.size} wrong" +
      (if (counted.isEmpty) "" else counted.mkString(" (", ", ", ")")))
    withClue(s"$what: every answer has to be there for a reason: ") {
      cases.count(_.expected == Expected.Held) should be > 0
      cases.count(_.expected == Expected.TwoThings) should be > 0
    }
    if (failures.nonEmpty)
      fail(s"$what: ${failures.size} of ${cases.size} answered wrong, ${counted.mkString(", ")}:\n" +
        failures.take(40).map { case (one, got, word) => s"$word: ${one.label}: ${got.toString.take(300)}" }.mkString("\n"))
  }

  private def direct(documents: Vector[Taken]): Case =
    Case(documents.map(_.label).mkString(", "), expected(documents),
      () => answer(documents, "Main" -> (documents.map(_.line) ++ documents.map(d => d.content.seen(d.number))).mkString))

  /* ------------------------------------------------------------------ the first oracle */

  "Two documents that declare one name" should "both be held whole or be refused by that name, whatever each declares and whichever comes first" in {
    contents.size should be > kinds.size
    all("two documents", for { first <- contents; second <- contents } yield direct(numbered(first, second)))
  }

  it should "be one name where the importer says so on either line, and only there" in {
    val saying = Vector((true, false), (false, true), (true, true))
    all("two documents, sharing", for {
      first <- stating
      second <- stating
      (one, two) <- saying
    } yield direct(Vector(Taken(first, 1, one), Taken(second, 2, two))))
  }

  it should "be refused as much through a document that imports them, and by whoever imports two that do" in {
    all("two documents, through a third", for {
      first <- singles
      second <- singles
      said <- if (first.states(Space.Type).nonEmpty || first.states(Space.Constant).nonEmpty) Vector(false, true) else Vector(false)
      both <- Vector(true, false)
    } yield {
      val documents = Vector(Taken(first, 1), Taken(second, 2, said))
      val seen = documents.map(d => d.content.seen(d.number)).mkString
      // One document between imports both, or each comes through one of its own. What a document
      // between says is shared is said there, and whoever imports it says it again.
      val texts =
        if (both) Vector("Between" -> documents.map(_.line).mkString,
          "Main" -> s"import Between${if (said) " sharing q" else ""}\n$seen")
        else Vector("One" -> "import D1\n", "Two" -> "import D2\n",
          "Main" -> s"import One\nimport Two${if (said) " sharing q" else ""}\n$seen")
      Case(s"${documents.map(_.label).mkString(", ")}, ${if (both) "both through one" else "each through one"}",
        expected(documents), () => answer(documents, texts*))
    })
  }

  "Three documents that declare one name" should "need every one of their imports to say that it is shared" in {
    val stated = singles.filter(_.kinds.head.states.nonEmpty)
    val others = singles.filter(content => Set("theorem", "datatype").contains(content.name))
    val either = Vector(false, true)
    all("three documents", for {
      first <- stated ++ others
      second <- stated ++ others
      third <- stated ++ others
      one <- either
      two <- either
      three <- either
    } yield direct(Vector(Taken(first, 1, one), Taken(second, 2, two), Taken(third, 3, three))))
  }

  "A document reached by two roads" should "be one document, and its names be held once" in {
    val cases = contents.map { content =>
      val documents = Vector(Taken(content, 1))
      val seen = content.seen(1)
      content.name -> answer(documents, "One" -> "import D1\n", "Two" -> "import D1\n", "Main" -> s"import One\nimport D1\nimport Two\n$seen")
    }
    cases.size shouldBe contents.size
    info(s"one document by three roads: ${cases.size} cases, ${cases.count(_._2 != Answer.Ok)} wrong")
    cases.filter(_._2 != Answer.Ok) shouldBe empty
  }

  "A declaration of the importer's own" should "be refused where an import has the name in that space, and accepted elsewhere" in {
    // What the importer declares is refused on the name, so against a document that takes `q` in two
    // spaces it is enough to try one declaration for each set of spaces, and the other kinds, which
    // build a datatype every time, are tried against each kind alone.
    val each = singles.groupBy(own => Space.values.toSet.filter(own.takes)).values.map(_.head).toVector
    val answers = for { imported <- contents; own <- if (imported.kinds.size > 1) each else singles } yield {
      val documents = Vector(Taken(imported, 1))
      val report = over(documents.map(alone), Map("Main" -> s"import D1\n${own.text(9)}${imported.seen(1)}${own.seen(9)}")).find("Main").get.report
      val two = Space.values.exists(space => imported.takes(space) && own.takes(space))
      (s"${imported.name}, then its own ${own.name}", two, report)
    }
    val wrong = answers.filter { case (_, two, report) => report.ok == two || report.imports.nonEmpty }
    info(s"the importer's own: ${answers.size} cases, ${answers.count(_._2)} to be refused, ${wrong.size} wrong")
    answers.count(_._2) should be > 0
    answers.count(!_._2) should be > 0
    wrong.map { case (label, two, report) => s"$label: expected ${if (two) "a refusal" else "ok"}\n${report.render}" } shouldBe empty
  }

  "A name a datatype makes" should "be one of the names it takes" in {
    // Each made name, with what it is, against a document that declares it by hand.
    val made = Vector(
      "mk_q" -> Space.Constant, "dest_q" -> Space.Constant, "RED" -> Space.Constant, "BLUE" -> Space.Constant,
      "Q_INDUCT" -> Space.Fact, "Q_CASES" -> Space.Fact, "Q_RECURSION" -> Space.Fact,
      "RED_INJECTIVE" -> Space.Fact, "RED_NOT_BLUE" -> Space.Fact)
    val byHand = Vector[(Set[Space], String => String)](
      Set(Space.Type) -> (n => s"type $n\n"),
      Set(Space.Constant) -> (n => s"constant $n : bool\n"),
      Set(Space.Constant, Space.Fact) -> (n => s"define $n := (T /\\ T)\n"),
      Set(Space.Fact) -> (n => s"theorem $n : T by auto\n"),
      Set(Space.Fact) -> (n => s"axiom $n : (1:num) = 1\n"))
    val answers = for {
      (name, space) <- made
      (takes, text) <- byHand
      first <- Vector(true, false)
    } yield {
      val both = Vector(alone("Data", "datatype q = RED num | BLUE\n"), alone("Hand", text(name)))
      val ordered = if (first) both else both.reverse
      val result = over(ordered, Map("Main" -> (ordered.map(done => s"import ${done.name}\n").mkString + "theorem MAIN : T by auto\n")))
      val reasons = result.find("Main").get.report.imports.map(_.reason)
      val told = reasons.exists(_.split("[^A-Za-z0-9_]+").contains(name)) && !reasons.exists(afterwards)
      (s"$name, ${if (first) "then" else "after"} ${text(name).trim}", takes.contains(space), result.ok, told)
    }
    val wrong = answers.filter { case (_, two, ok, told) => if (two) ok || !told else !ok }
    info(s"names a datatype makes: ${answers.size} cases, ${answers.count(_._2)} to be refused, ${wrong.size} wrong")
    answers.count(_._2) should be > 0
    answers.count(!_._2) should be > 0
    wrong shouldBe empty
  }

  /* ------------------------------------------------------------------ a session */

  private lazy val session: Session = Session.of(Chain.standard, name =>
    singles.zipWithIndex.collectFirst { case (content, at) if name == s"Kind$at" => content.text(at) }
      .orElse(singles.zipWithIndex.collectFirst { case (content, at) if name == s"Other$at" => content.text(at + singles.size) }))

  private def refusedNaming(after: Session): Option[Boolean] = after.entries.last.outcome match {
    case Session.Outcome.Refused(reason, _) => Some(names(reason) && !afterwards(reason))
    case _ => None
  }

  "A session" should "hold a document beside its own cells whole, or refuse it by the name and stay as it was" in {
    val cells = Vector(
      Set(Space.Constant) -> "declare q : bool",
      Set(Space.Constant, Space.Fact) -> "define q := (T /\\ T)",
      Set(Space.Fact) -> "assume q : (1:num) = 1",
      Set(Space.Fact) -> "prove q : (1:num) = 1",
      Set(Space.Fact) -> "theorem q : T by auto")
    val answers = for {
      (takes, cell) <- cells
      before = session.run(cell)
      _ = withClue(before.render) { refusedNaming(before) shouldBe None }
      (content, at) <- singles.zipWithIndex
    } yield {
      val after = before.run(s"import Kind$at")
      val two = takes.exists(content.takes)
      val held = after.state.theory.typeOperators.contains("q") == content.takes(Space.Type) &&
        after.state.theory.constants.contains("q") == (content.takes(Space.Constant) || takes(Space.Constant))
      val right =
        if (two) refusedNaming(after).contains(true) && after.state.theory == before.state.theory && after.state.documents.isEmpty
        else refusedNaming(after).isEmpty && held
      (s"$cell, then ${content.name}", two, right)
    }
    info(s"a session, a cell first: ${answers.size} cases, ${answers.count(_._2)} to be refused, ${answers.count(!_._3)} wrong")
    answers.count(_._2) should be > 0
    answers.count(!_._2) should be > 0
    answers.filterNot(_._3).map(_._1) shouldBe empty
  }

  it should "take two documents where a document takes them, a line at a time" in {
    def states(content: Content): Boolean = content.kinds.head.states.nonEmpty
    val answers = for {
      (first, i) <- singles.zipWithIndex
      one <- if (states(first)) Vector(false, true) else Vector(false)
      before = session.run(s"import Kind$i${if (one) " sharing q" else ""}")
      _ = withClue(before.render) { refusedNaming(before) shouldBe None }
      (second, j) <- singles.zipWithIndex
      two <- if (states(second)) Vector(false, true) else Vector(false)
      if states(first) && states(second) || !one && !two
    } yield {
      val documents = Vector(Taken(first, 1, one), Taken(second, 2, two))
      val after = before.run(s"import Other$j${if (two) " sharing q" else ""}")
      // On the first line a session cannot know what the second will bring, so a name shared with
      // nothing yet is not refused here, and what was said of it counts when the second comes.
      val refused = twoThings(documents).nonEmpty
      val held = Vector(first, second).forall(content =>
        (!content.takes(Space.Type) || after.state.theory.typeOperators.contains("q")) &&
          (!content.takes(Space.Constant) || after.state.theory.constants.contains("q")))
      val right = if (refused) refusedNaming(after).contains(true) && after.state.documents == before.state.documents else refusedNaming(after).isEmpty && held
      (documents.map(_.label).mkString(", "), refused, right)
    }
    info(s"a session, two documents: ${answers.size} cases, ${answers.count(_._2)} to be refused, ${answers.count(!_._3)} wrong")
    answers.count(_._2) should be > 0
    answers.count(!_._2) should be > 0
    answers.filterNot(_._3).map(_._1) shouldBe empty
  }

  /* ------------------------------------------------------------------ the second oracle: no proof of F */

  private val One = "axiom ONE : !x:q. !y:q. x = y\n"
  private val Two = "axiom TWO : ?x:q. ?y:q. ~(x = y)\n"
  private val ProvedTwo = "theorem TWO : ?x:q. ?y:q. ~(x = y)\nproof\n  witness RED\n  witness BLUE\n  by exact RED_NOT_BLUE\nqed\n"
  private val ProvedOne =
    """theorem IS_ONLY : !x:q. x = ONLY
      |proof
      |  fix x
      |  induction x
      |  case ONLY:
      |    by simp
      |  end
      |qed
      |theorem ONE : !x:q. !y:q. x = y
      |proof
      |  fix x y
      |  have h : x = ONLY by exact IS_ONLY
      |  have k : y = ONLY by exact IS_ONLY
      |  by simp [h, k]
      |qed
      |""".stripMargin
  private val Opened = "theorem ABSURD : F\nproof\n  obtain x hx from TWO\n  obtain y hy from hx\n  have h : x = y by exact ONE\n  by auto from h, hy\nqed\n"
  private val Decided = "theorem ABSURD : F by auto from HOLDS, FAILS\n"

  /** Documents each coherent alone that say opposite things of `q`, and the proof of `F` that follows from both. */
  private final case class Opposed(name: String, one: String, other: String, absurd: String)

  private val opposed: Vector[Opposed] = Vector(
    Opposed("a type of one and a type of two", s"type q\n$One", s"type q\n$Two", Opened),
    Opposed("a type of one and a datatype of two", s"type q\n$One", s"datatype q = RED | BLUE\n$ProvedTwo", Opened),
    Opposed("a datatype of one and a type of two", s"datatype q = ONLY\n$ProvedOne", s"type q\n$Two", Opened),
    Opposed("a datatype of one and a datatype of two", s"datatype q = ONLY\n$ProvedOne", s"datatype q = RED | BLUE\n$ProvedTwo", Opened),
    Opposed("a constant that holds and one that does not", "constant q : bool\naxiom HOLDS : q\n", "constant q : bool\naxiom FAILS : ~q\n", Decided),
    Opposed("a constant that holds and a definition that does not", "constant q : bool\naxiom HOLDS : q\n",
      "define q := F\ntheorem FAILS : ~q\nproof\n  rewrite q\n  by auto\nqed\n", Decided)
  )

  /** What else a document may have under the name, each of which made an import lose one of the two. */
  private val decoys: Vector[(String, String)] = Vector(
    "nothing" -> "", "a theorem" -> "theorem q : T by auto\n", "a constant" -> "constant q : bool\n", "a type" -> "type q\n",
    "a constructor" -> "datatype hue = q | OTHER\n", "a datatype" -> "datatype q = LEFT | RIGHT\n", "a definition" -> "define q := (T /\\ T)\n")

  /** A document that imports `documents`, each with what follows its name on the line, and goes on as `rest`. */
  private def importing(documents: Vector[(String, String)], rest: String, after: String => String): Workspace.Checked =
    over(documents.map { case (name, text) => alone(name, text) },
      Map("Main" -> (documents.map { case (name, _) => s"import $name${after(name)}\n" }.mkString + rest)))

  /** Whether a theorem of `Main` is `F`, whatever else is said of the document. */
  private def hasF(result: Workspace.Checked): Boolean =
    result.find("Main").get.report.entries.exists(entry => entry.name == "ABSURD" && entry.theorem.isDefined)

  /**
   * Whether that document, declaring `own` and then the proof `absurd`, is `ok` with a proof of `F`.
   * It cannot be where it is not `ok` before the proof, and then the proof is not looked for: the
   * declarations before one do not depend on it, and nearly all of the time went there.
   */
  private def provesF(documents: Vector[(String, String)], own: String, absurd: String, after: String => String = _ => ""): Boolean =
    importing(documents, own, after).ok && {
      val result = importing(documents, own + absurd, after)
      result.ok && hasF(result)
    }

  "The proof of F the next test puts everywhere" should "be accepted where one document says both things" in {
    val control = Vector(
      s"type q\n$One$Two" -> Opened,
      "constant q : bool\naxiom HOLDS : q\naxiom FAILS : ~q\n" -> Decided)
    control.foreach { case (own, absurd) => withClue(own) { provesF(Vector.empty, own, absurd) shouldBe true } }
  }

  "Documents each coherent alone" should "prove no F together, in any order and whatever else has the name" in {
    val found = for {
      pair <- opposed
      (what, decoy) <- decoys
      order <- Vector("One", "Other", "Decoy").permutations.toVector
      ownLast <- Vector(false, true)
      // The importer may write the last of them itself, after what it imports.
      (imports, own) = if (ownLast) (order.init, order.last) else (order, "")
      texts = Map("One" -> pair.one, "Other" -> pair.other, "Decoy" -> (if (decoy.isEmpty) "theorem OTHER_FACT : T by auto\n" else decoy))
      if !ownLast || decoy.nonEmpty
    } yield {
      (s"${pair.name}, and $what: ${order.mkString(", ")}${if (ownLast) ", the last written by the importer" else ""}",
        provesF(imports.map(name => name -> texts(name)), texts.getOrElse(own, ""), pair.absurd))
    }
    info(s"documents that disagree: ${found.size} cases, ${found.count(_._2)} proofs of F reported ok")
    found.size should be > 0
    found.filter(_._2).map(_._1) shouldBe empty
  }

  it should "hold no F, not even in a report that says something else is wrong, with a fact of that name or without" in {
    // Two datatypes of one name always make facts of one name, so a document that imports both was told
    // of those and never `ok`. The report still had `ABSURD: proved |- F` in it, resting on no axiom of
    // any document, where one of the two datatypes had gone in and the theorems of both.
    val named = "theorem q : T by auto\n"
    val found = for {
      pair <- opposed
      (one, other) <- Vector((pair.one, pair.other), (pair.one + named, pair.other), (pair.one, pair.other + named))
      // Beside `define q` there can be no theorem of that name in one document.
      if !Vector(one, other).exists(text => text.contains("define q") && text.contains(named))
      order <- Vector(Vector("One" -> one, "Other" -> other), Vector("Other" -> other, "One" -> one))
    } yield {
      val result = importing(order, pair.absurd, _ => "")
      (s"${pair.name}: ${order.map { case (name, text) => name + (if (text.contains(named)) " with a theorem q" else "") }.mkString(", ")}", hasF(result), result.ok)
    }
    info(s"two that disagree: ${found.size} cases, ${found.count(one => one._2 && one._3)} proofs of F reported ok and " +
      s"${found.count(one => one._2 && !one._3)} beside a problem")
    found.size should be > 0
    found.filter(_._2).map(_._1) shouldBe empty
  }

  it should "prove no F through a third document that nobody said shares the name" in {
    // Two that mean one p, said to on one line or on both, and a third that means another, of which
    // nothing is said.
    val three = Vector(
      "One" -> "constant p : bool\naxiom HOLDS : p\n",
      "Also" -> "constant p : bool\naxiom ALSO : p\n",
      "Other" -> "constant p : bool\naxiom FAILS : ~p\n")
    def sharing(names: Set[String])(name: String): String = if (names.contains(name)) " sharing p" else ""
    val found = for {
      said <- Vector(Set("One"), Set("Also"), Set("One", "Also"))
      order <- three.permutations.toVector
    } yield (s"${order.map(_._1).mkString(", ")}, said of ${said.mkString(" and ")}", provesF(order, "", Decided, sharing(said)))
    info(s"a third document nobody spoke for: ${found.size} cases, ${found.count(_._2)} proofs of F reported ok")
    found.filter(_._2).map(_._1) shouldBe empty
    // The control: said of the third as well, it is the importer's own claim that the three are one.
    provesF(three, "", Decided, sharing(Set("One", "Also", "Other"))) shouldBe true
  }

  /* ------------------------------------------------------------------ the third oracle: who was spoken of */

  /** Documents 1 to n that declare `q`, each saying of it that it is so, that it is not, or nothing. */
  private enum Says {
    case So, Not, Neither
  }

  /** A line of the importer: the documents it brings, by number, and whether it ends `sharing q`. */
  private final case class Line(brings: Set[Int], said: Boolean)

  /**
   * Whether the importer took the `q` of `one` for the `q` of `other`: whether there is no way to have
   * meant the lines in which the two are different things.
   *
   * A way to have meant them is a set of documents, `mine`: those whose `q` is what the importer calls
   * `q`. A line that says `sharing q` puts what it brings in that set, and says there is something to
   * share it with, so the set has another document in it. That sentence is all this knows. It does not
   * know how many lines have to say it, which is what the program and the table above decide and what
   * the two of them once had wrong together.
   */
  private def takenForOne(one: Int, other: Int, declaring: Int, lines: Vector[Line]): Boolean = {
    val spokenOf = lines.filter(_.said).flatMap(_.brings).toSet
    val ways = (1 to declaring).toSet.subsets().filter(mine => spokenOf.subsetOf(mine) && (spokenOf.isEmpty || mine.size > 1))
    ways.forall(mine => mine(one) && mine(other))
  }

  private final case class Spoken(what: String, says: Vector[Says], lines: Vector[Line]) {
    def pairs: Vector[(Int, Int)] = says.indices.map(_ + 1).combinations(2).map(pair => (pair(0), pair(1))).toVector
    def unspoken: Vector[(Int, Int)] = pairs.filterNot { case (one, other) => takenForOne(one, other, says.size, lines) }
    def opposed: Vector[(Int, Int)] = pairs.collect {
      case (one, other) if Set(says(one - 1), says(other - 1)) == Set(Says.So, Says.Not) =>
        if (says(one - 1) == Says.So) (one, other) else (other, one)
    }
    def label: String = s"$what, ${says.mkString(" ")}: " +
      lines.map(line => line.brings.toVector.sorted.mkString("+") + (if (line.said) " sharing" else "")).mkString(", ")
  }

  /** How the documents of a case are written: a declaration, what says it is so, what says it is not, and `F` from the two. */
  private final case class Written(declares: String, so: String, not: String, absurd: (Int, Int) => String)

  private val aConstant = Written("constant q : bool\n", "q", "~q", (so, not) => s"theorem ABSURD$so$not : F by auto from SAID$so, SAID$not\n")
  private val aType = Written("type q\n", "!x:q. !y:q. x = y", "?x:q. ?y:q. ~(x = y)", (so, not) =>
    s"theorem ABSURD$so$not : F\nproof\n  obtain x hx from SAID$not\n  obtain y hy from hx\n  have h : x = y by exact SAID$so\n  by auto from h, hy\nqed\n")

  /**
   * What an importer with those lines, and with a proof of `F` for each two documents that say opposite
   * things, is answered: whether its imports are taken, and which of the proofs are.
   *
   * A line imports the document it brings, and one that brings more, or one that an earlier line
   * imported, imports a document of its own that imports them: two roads to one declaration, and a
   * document that joined two inside itself. It joined them with as few lines as it may, and what was
   * said in there was said by its writer and not by this one.
   */
  private def spoken(one: Spoken, written: Written): (Boolean, Vector[(Int, Int)]) = {
    val documents = one.says.zipWithIndex.map { case (says, at) =>
      val said = says match { case Says.So => written.so; case Says.Not => written.not; case Says.Neither => "T" }
      alone(s"D${at + 1}", s"${written.declares}axiom SAID${at + 1} : $said\n")
    }
    val imports = one.lines.zipWithIndex.map { case (line, at) =>
      if (line.brings.size == 1 && !one.lines.take(at).exists(_.brings == line.brings)) (s"D${line.brings.head}", None)
      else (s"Between${at + 1}", Some(line.brings.toVector.sorted.zipWithIndex.map { case (number, nth) =>
        s"import D$number${if (line.brings.size > 2 || line.brings.size == 2 && nth == 0) " sharing q" else ""}\n"
      }.mkString))
    }
    val several = imports.collect { case (name, Some(text)) => name -> text }
    val main = one.lines.zip(imports).map { case (line, (name, _)) => s"import $name${if (line.said) " sharing q" else ""}\n" }.mkString
    val absurd = one.opposed.map { case (so, not) => written.absurd(so, not) }.mkString
    val result = over(documents, (several :+ ("Main" -> (main + absurd))).toMap)
    val report = result.find("Main").get.report
    val proved = report.entries.filter(_.theorem.isDefined).map(_.name).toSet
    (result.done.forall(_.report.imports.isEmpty), one.opposed.filter { case (so, not) => proved(s"ABSURD$so$not") })
  }

  private def everyWay[A](size: Int, of: Vector[A]): Vector[Vector[A]] =
    (1 to size).foldLeft(Vector(Vector.empty[A]))((acc, _) => for { before <- acc; one <- of } yield before :+ one)

  /** Every way for so many documents to say of `q` one of those things each, two of them opposite. */
  private def opposing(size: Int, of: Vector[Says]): Vector[Vector[Says]] =
    everyWay(size, of).filter(says => says.contains(Says.So) && says.contains(Says.Not))

  "A document" should "hold no F from two that no line took for one, however many there are, by whatever roads and whatever else is refused" in {
    import Says.*
    def lines(brings: Vector[Set[Int]]): Vector[Vector[Line]] =
      everyWay(brings.size, Vector(false, true)).map(said => brings.zip(said).map { case (one, says) => Line(one, says) })
    /** The same up to the names of the documents, for where the lines are taken in every order. */
    def opposed(size: Int): Vector[Vector[Says]] = opposing(size, Vector(So, Not)).filter(says => says == says.sortBy(_.ordinal))
    /** Every `count` lines that together bring all of `size` documents, some more than once, in one order or in all. */
    def roads(count: Int, size: Int, ordered: Boolean): Vector[Vector[Set[Int]]] = {
      val sets = (1 to size).toSet.subsets().filter(_.nonEmpty).toVector.sortBy(_.toVector.sorted.mkString)
      (if (ordered) everyWay(count, sets) else sets.combinations(count).toVector).filter(_.reduce(_ ++ _).size == size)
    }
    def every(what: String, tellings: Vector[Vector[Says]], brings: Vector[Vector[Set[Int]]]): Vector[Spoken] =
      for { says <- tellings; road <- brings; said <- lines(road) } yield Spoken(what, says, said)
    def straight(size: Int): Vector[Vector[Set[Int]]] = Vector((1 to size).toVector.map(Set(_)))

    val constants =
      every("two documents, one line for both", opposed(2), roads(1, 2, ordered = true)) ++
        every("two documents by two lines", opposed(2), roads(2, 2, ordered = true)) ++
        every("two documents by three lines", opposed(2), roads(3, 2, ordered = true)) ++
        every("three documents, a line each", opposing(3, Vector(So, Not, Neither)), straight(3)) ++
        every("three documents by two lines", opposed(3), roads(2, 3, ordered = true)) ++
        every("three documents by three lines", opposed(3), roads(3, 3, ordered = false)) ++
        every("four documents, a line each", opposing(4, Vector(So, Not)), straight(4))
    val types =
      every("two types, a line each", opposing(2, Vector(So, Not)), straight(2)) ++
        every("three types, a line each", opposing(3, Vector(So, Not)), straight(3))

    val answered = (constants.map(_ -> aConstant) ++ types.map(_ -> aType)).map { case (one, written) =>
      val (accepted, proved) = spoken(one, written)
      (one, accepted, proved)
    }
    def nobodys(one: Spoken, proved: Vector[(Int, Int)]): Vector[(Int, Int)] = proved.filter(one.unspoken.contains)
    val families = answered.groupBy(_._1.what).toVector.sortBy(_._1)
    families.foreach { case (what, some) =>
      val taken = some.filter(_._2)
      def counted(of: Vector[(Spoken, Boolean, Vector[(Int, Int)])]): Int = of.count { case (one, _, proved) => nobodys(one, proved).nonEmpty }
      info(s"$what: ${some.size} cases, ${taken.size} accepted, ${counted(taken)} of them with an F nobody took on, " +
        s"and ${counted(some.filterNot(_._2))} of those refused")
    }
    families.foreach { case (what, some) => withClue(s"$what: ") { some.map(_._2).toSet shouldBe Set(true, false) } }
    // The question itself: in no report, refused imports or not, is there a proof of F out of two
    // that the lines can have meant to be different.
    answered.collect { case (one, _, proved) if nobodys(one, proved).nonEmpty => s"${one.label}: F from ${nobodys(one, proved).mkString(", ")}" } shouldBe empty
    // And refusing everything is no answer: what the lines can only have meant as one is taken, and
    // then the importer's own contradiction is found, which says that the proofs asked for do find one.
    answered.collect { case (one, accepted, _) if accepted != one.unspoken.isEmpty => one.label } shouldBe empty
    answered.collect { case (one, true, proved) if proved != one.opposed => one.label } shouldBe empty
  }

  "A session" should "take a third document only where the lines so far took every two for one" in {
    val source = Vector(Says.So -> aConstant.so, Says.Not -> aConstant.not).flatMap { case (says, said) =>
      (1 to 3).map(at => s"$says$at" -> s"${aConstant.declares}axiom SAID$at : $said\n")
    }.toMap
    val start = Session.of(Chain.standard, source.get)
    val answers = for {
      says <- opposing(3, Vector(Says.So, Says.Not))
      said <- everyWay(3, Vector(false, true))
      number <- 2 to 3
    } yield {
      // The first lines, with those that were refused left where they are and withdrawn, and then one more.
      val text = says.indices.map(at => s"import ${says(at)}${at + 1}${if (said(at)) " sharing q" else ""}")
      val sent = start.runAll(text.take(number - 1).toVector)
      val out = refusals(sent).zipWithIndex.collect { case (true, at) => at + 1 }
      val before = out.foldLeft(sent)((session, cell) => session.run(s"withdraw $cell"))
      val in = says.indices.filter(at => before.state.documents.contains(s"${says(at)}${at + 1}")).toVector :+ (number - 1)
      // By their places among those that are in, which is what `Spoken` numbers.
      val now = Spoken("a session", in.map(says), in.zipWithIndex.map { case (at, place) => Line(Set(place + 1), said(at)) })
      val after = before.run(text(number - 1))
      val right = if (now.unspoken.isEmpty) refusedNaming(after).isEmpty else refusedNaming(after).contains(true) && after.state.documents == before.state.documents
      // One that is refused and not withdrawn may be what an earlier line was about, as in a document.
      val counted = out.isEmpty || refusedNaming(sent.run(text(number - 1))).contains(true)
      (text.take(number).mkString(", "), now.unspoken.nonEmpty, right && counted)
    }
    info(s"a session, a document at a time: ${answers.size} cases, ${answers.count(_._2)} to be refused, ${answers.count(!_._3)} wrong")
    answers.count(_._2) should be > 0
    answers.count(!_._2) should be > 0
    answers.filterNot(_._3).map(_._1) shouldBe empty
  }

  /* ------------------------------------------------------------------ what is refused is a declaration too */

  /**
   * What declares `q` a third time, or may, beside a document that says it is so and one that says it
   * is not, and is accepted as neither: the document it is, the line that imports one, and what the
   * importer writes itself.
   */
  private final case class Third(what: String, texts: Map[String, String], line: Option[String], own: String)

  private val thirds: Vector[Third] = {
    def imported(what: String, text: String): Third = Third(what, Map("Third" -> text), Some("import Third"), "")
    def written(what: String, own: String): Third = Third(what, Map.empty, None, own)
    Vector(
      Third("a document nobody finds", Map.empty, Some("import Third"), ""),
      imported("a document built on one nobody finds", "import Nowhere\n"),
      imported("a document that imports the importer", "import Main\n"),
      imported("a constant of a type there is not", "constant q : zork\n"),
      imported("a constant that does not read", "constant q bool\n"),
      imported("a line that starts no declaration", "constnat q : bool\n"),
      imported("a constant of another type", "constant q : num\n"),
      imported("a definition", "define q := T\n"),
      imported("a constructor", "datatype tone = q | OTHER\n"),
      written("a constant of the importer", "constant q : bool\n"),
      written("a definition of the importer", "define q := T\n"),
      written("a constant of the importer that does not read", "constant q bool\n"),
      written("a line of the importer that starts no declaration", "constnat q : bool\n")
    )
  }

  "A line that says `sharing`" should "not make one of two where a third declares the name or may, whatever kept it out" in {
    val two = Vector("D1" -> aConstant.so, "D2" -> aConstant.not).zipWithIndex.map { case ((name, says), at) =>
      alone(name, s"${aConstant.declares}axiom SAID${at + 1} : $says\n")
    }
    val answers = for {
      third <- thirds
      said <- everyWay(3, Vector(false, true))
      if third.line.nonEmpty || !said(2)
      order <- (Vector("import D1", "import D2") ++ third.line).zip(said).permutations.toVector
    } yield {
      val lines = order.map { case (line, sharing) => s"$line${if (sharing) " sharing q" else ""}\n" }.mkString
      val result = over(two, third.texts + ("Main" -> (lines + third.own + aConstant.absurd(1, 2))))
      withClue(result.find("Main").get.report.render) { result.ok shouldBe false }
      val proved = result.find("Main").get.report.entries.exists(entry => entry.name == "ABSURD12" && entry.theorem.isDefined)
      (third.what, s"${third.what}: ${lines.trim.replace("\n", ", ")}", said(0) && said(1), proved)
    }
    info(s"a third that is not there: ${answers.size} cases, ${answers.count(answer => answer._4 && !answer._3)} with an F on one line")
    answers.filter(answer => answer._4 && !answer._3).map(_._2) shouldBe empty
    // Said on both, the two are one whoever the third is, and the contradiction is the importer's own.
    answers.filter(answer => answer._4 && answer._3).map(_._1).toSet shouldBe thirds.map(_.what).toSet
  }

  it should "say in its refusal what the third is" in {
    val texts = Map("A" -> "constant q : bool\n", "C" -> "constant q : bool\n", "Bad" -> "constant q : zork\n")
    def refusals(main: String): Vector[(Int, String, Option[String])] =
      new Workspace(elaborate, (texts + ("Main" -> main)).get).check(Vector("Main")).find("Main").get.report.imports
        .filter(_.reason.contains("no origin")).map(problem => (problem.line, problem.reason, problem.next))
    def refused(third: String): Vector[(Int, String, Option[String])] = Vector((3,
      "q is declared by C and by a document imported before it, A; a declared name has no origin, so all of them are one whatever each meant; " +
        s"and $third, so `sharing` on one line does not say which it is about",
      Some("rename it in one of them or, where all of them mean one, write `sharing q` on every import that brings one: nothing says it of C")))
    refusals("import A sharing q\nimport Missing\nimport C\n") shouldBe
      refused("q may be declared by `import Missing` on line 2, which brought nothing")
    refusals("import A sharing q\nimport Bad\nimport C\n") shouldBe refused("q is declared in Bad on line 1")
    refusals("import A sharing q\n\nimport C\nconstant q : bool\n") shouldBe refused("q is declared on line 4")
  }

  /** What holds a name, a claim that contradicts what is said of it, and the proof of `F` from the two, whose first step cites the claim as `h`. */
  private final case class Held(what: String, name: String, ty: Option[String], text: String, claim: String, absurd: String => String)

  private val holding: Vector[Held] = Vector(
    Held("a constant", "q", Some("bool"), "constant q : bool\naxiom HOLDS : ~q\n", "q",
      cited => s"theorem ABSURD : F\nproof\n${cited}  by auto from h, HOLDS\nqed\n"),
    Held("a type", "q", None, s"type q\n$Two", "!x:q. !y:q. x = y",
      cited => s"theorem ABSURD : F\nproof\n  obtain x hx from TWO\n  obtain y hy from hx\n$cited  have k : x = y by exact h\n  by auto from k, hy\nqed\n"),
    Held("a constant of the library", "SUC", Some("num -> num"), "", "SUC 0 = 0",
      cited => s"theorem ABSURD : F\nproof\n$cited  have k : ~(SUC 0 = 0) by exact NUM_SUC_NOT_ZERO\n  by auto from h, k\nqed\n")
  )

  /** Every way for the name of `held` to be declared again and not accepted: a line of the importer's own, or a document `Left`. */
  private def again(held: Held): Vector[(String, String, Option[String])] = {
    val name = held.name
    val declaration = held.ty.fold(s"type $name\n")(ty => s"constant $name : $ty\n")
    val own = Vector(
      "declared the same" -> declaration,
      "a constructor of a datatype, or the datatype" -> held.ty.fold(s"datatype $name = LEFT | RIGHT\n")(_ => s"datatype tone = $name | OTHER\n"),
      "declared by a line that does not read" -> held.ty.fold(s"type $name of things\n")(_ => s"constant $name bool\n")
    ) ++ held.ty.toVector.flatMap(_ => Vector(
      "declared of another type" -> s"constant $name : real\n",
      "declared of a type there is not" -> s"constant $name : zork\n",
      "defined" -> s"define $name := T\n"))
    own.map { case (what, text) => (what, text, None) } :+ ("declared in a document that is left out, or refused it", "", Some(declaration))
  }

  "A name declared again and refused" should "be written in nothing that is added below, whoever has it and through whatever definition" in {
    def result(imports: String, main: String, texts: (String, String)*): Workspace.Checked =
      new Workspace(elaborate, (texts.toMap + ("Main" -> (imports + main))).get).check(Vector("Main"))
    val direct = "axiom MINE : "
    val through = "define r := "
    val answers = for {
      held <- holding
      (use, cited, first) <- Vector(
        (s"$direct${held.claim}\n", s"  have h : ${held.claim} by exact MINE\n", "MINE"),
        (s"$through(${held.claim})\naxiom MINE : r\n", "  have h : r by exact MINE\n  rewrite r at h\n", "r"))
      (what, own, left) <- again(held)
      imported <- if (held.text.isEmpty) Vector(false) else if (left.isEmpty) Vector(true, false) else Vector(true)
    } yield {
      val imports = (if (imported) "import Held\n" else "") + left.fold("")(_ => "import Left\n")
      val texts = Vector("Held" -> held.text) ++ left.map("Left" -> _)
      val before = if (imported) "" else held.text
      val proof = held.absurd(cited)
      // The control: with nothing refused, the axiom is about what is here, and the proof is one.
      val control = result(if (imported) "import Held\n" else "", before + use + proof, "Held" -> held.text)
      withClue(control.find("Main").get.report.render) { control.ok && hasF(control) shouldBe true }
      val after = result(imports, before + own + use + proof, texts*)
      val report = after.find("Main").get.report
      withClue(report.render) { after.ok shouldBe false }
      val told = report.entries.find(_.name == first).exists(entry =>
        entry.status == Elaborate.Status.Refused && entry.problems.exists(_.reason.contains(s"${held.name} is declared again ")))
      (s"${held.what} ${if (imported) "imported" else "here"}, $what, $first: ${(imports + own).trim.replace("\n", ", ")}", hasF(after), told)
    }
    info(s"a name declared again: ${answers.size} cases, ${answers.count(_._2)} with an F, ${answers.count(!_._3)} where the reader is not told")
    answers.size should be > 0
    answers.filter(_._2).map(_._1) shouldBe empty
    answers.filterNot(_._3).map(_._1) shouldBe empty
  }

  it should "be refused as `docs/language.md` prints it, in a document and in a session" in {
    def locate(directory: Path): Path =
      if (Files.exists(directory.resolve("docs/language.md"))) directory.resolve("docs/language.md") else locate(directory.getParent)
    val page = Files.readString(locate(Paths.get("").toAbsolutePath))
    val lab = "Lab" -> "constant p : bool\n"
    val main = "import Lab\nconstant p : bool\naxiom MINE : p\n"
    val printed = new Workspace(elaborate, Map(lab, "Main" -> main).get).check(Vector("Main")).find("Main").get.report.render.linesIterator.toVector
    page should include(s"```\n$main```\n")
    page should include(printed.dropWhile(line => !line.startsWith("line 3: axiom")).take(2).mkString("```\n", "\n", "\n```\n"))
    val cells = "import Lab\ndeclare p : bool\nwithdraw 2\nassume MINE : p\n"
    page should include(s"```\n$cells```\n")
    refusals(Session.of(Chain.standard, Map(lab).get).runAll(cells.linesIterator.toVector)) shouldBe Vector(false, true, false, false)
  }

  it should "still be what a theorem below is about, which adds nothing to believe" in {
    val text = "constant q : bool\naxiom HOLDS : ~q\nconstant q : bool\ntheorem OF_THE_FIRST : ~q by auto from HOLDS\n"
    val report = new Workspace(elaborate, Map("Main" -> text).get).check(Vector("Main")).done.head.report
    withClue(report.render) { report.entries.map(_.status) shouldBe
      Vector(Elaborate.Status.Declared, Elaborate.Status.Asserted, Elaborate.Status.Refused, Elaborate.Status.Proved) }
  }

  /* ------------------------------------------------------------------ the same in a session */

  /** Which cells were refused. */
  private def refusals(session: Session): Vector[Boolean] = session.entries.map(_.outcome match {
    case Session.Outcome.Refused(_, _) | Session.Outcome.Incomplete(_, _) => true
    case _ => false
  })

  "A refused cell" should "count for the cells below it as a refused line does in a document, until `withdraw` takes it back" in {
    val start = Session.of(Chain.standard, Map("Held" -> holding.head.text).get)
    val cells = Vector("import Held", "declare q : bool", "assume MINE : q", "theorem ABSURD : F by auto from HOLDS, MINE")
    val session = start.runAll(cells)
    withClue(session.render) {
      refusals(session) shouldBe Vector(false, true, true, true)
      session.entries(2).outcome shouldBe Session.Outcome.Refused(
        "q is declared again in cell 2, which was not accepted, so nothing says which of the two is meant here",
        Some("write `withdraw 2` and then this line again where the one that is here is meant, or give one of the two a name of its own"))
    }
    val on = session.run("withdraw 2").run(cells(2)).run(cells(3))
    withClue(on.render) { refusals(on).drop(4) shouldBe Vector(false, false, false) }
    // And through a definition, a declaration, and a name of the library.
    refusals(start.runAll(cells.take(2) :+ "define r := q")).last shouldBe true
    val library = Vector("declare SUC : num -> num", "define r := SUC 0", "define s := (1:num) + 1", "withdraw 1", "define r := SUC 0")
    refusals(start.runAll(library)) shouldBe Vector(true, true, false, false, false)
  }

  it should "ask `sharing` of every import where it brought nothing, until it is withdrawn, and no more of the document it names" in {
    val sources = Map("So" -> "constant q : bool\naxiom SO : q\n", "Not" -> "constant q : bool\naxiom NOT : ~q\n")
    val start = Session.of(Chain.standard, sources.get)
    val session = start.runAll(Vector("import So sharing q", "import Nto", "import Not"))
    withClue(session.render) {
      refusals(session) shouldBe Vector(false, true, true)
      session.entries.last.outcome match {
        case Session.Outcome.Refused(reason, Some(next)) =>
          reason should include("and q may be declared by `import Nto` in cell 2, which was refused, so `sharing` on one line does not say which it is about")
          next should include("write `sharing q` on every import that brings one: nothing says it of Not")
          next should include("or write `withdraw 2` and then this line again, where what was refused there is not meant")
        case other => fail(s"expected the import refused, got $other")
      }
    }
    // Either of the two, and nothing is asked for the path that was wrong after it.
    refusals(session.run("import Not sharing q")).last shouldBe false
    refusals(session.run("withdraw 2").run("import Not")).drop(3) shouldBe Vector(false, false)
    // A refused import is no third of its own document's.
    refusals(start.runAll(Vector("import So", "import Not", "import Not sharing q"))) shouldBe Vector(false, true, false)
  }

  private def answered(cells: String*): Session = Session.of(Chain.standard, Map("Held" -> holding.head.text).get).runAll(cells.toVector)

  "`withdraw`" should "refuse a cell that was accepted, which stays" in {
    val session = answered("declare p : bool", "withdraw 1")
    session.entries.last.outcome shouldBe
      Session.Outcome.Refused("cell 1 was accepted, and `withdraw` takes back what was refused", Some("to be without it, go back to before it"))
    session.state.theory.constants.keySet should contain("p")
    // A cell that withdraws is one that was accepted.
    answered("declare p : zork", "withdraw 1", "withdraw 2").entries.last.outcome shouldBe
      Session.Outcome.Refused("cell 2 was accepted, and `withdraw` takes back what was refused", Some("to be without it, go back to before it"))
  }

  it should "refuse a number that no cell above it has, and what is no number" in {
    Vector(9, 2, 0, -1).foreach { number =>
      answered("declare p : zork", s"withdraw $number").entries.last.outcome shouldBe
        Session.Outcome.Refused(s"there is no cell $number above this one", Some("write the number of a cell that was refused"))
    }
    Vector("withdraw", "withdraw p", "withdraw 1 2").foreach { line =>
      withClue(line) { answered("declare p : zork", line).entries.last.outcome shouldBe Session.Outcome.Refused("withdraw wants the number of a cell", None) }
    }
  }

  it should "refuse a cell that is withdrawn already" in {
    answered("declare p : zork", "withdraw 1", "withdraw 1").entries.last.outcome shouldBe
      Session.Outcome.Refused("cell 1 is withdrawn already", Some("write the line that was refused because of it again"))
  }

  it should "change no answer above it, and leave a cell refused for the one withdrawn to be sent again" in {
    val before = answered("import Held", "declare q : bool", "assume MINE : q", "theorem PLAIN_FALSE : !x:real. x = x + 1 by auto")
    val after = before.run("withdraw 2")
    after.entries.take(4).map(entry => entry.render(entry.state)) shouldBe before.entries.map(entry => entry.render(entry.state))
    refusals(after) shouldBe Vector(false, true, true, true, false)
    // The assumption counts still, as one that was refused, until it is assumed.
    def asked(session: Session): Vector[String] = session.run("theorem AGAIN : !x:real. x = x + 1 by auto").entries.last.outcome match {
      case Session.Outcome.Incomplete(_, problems) => problems.flatMap(_.refuted).map(_.reason)
      case other => fail(s"expected the claim open, got $other")
    }
    asked(after).mkString should include("the assumption MINE in cell 3, which was refused")
    refusals(after.run("assume MINE : q")).last shouldBe false
    refusals(after.run("withdraw 3")).last shouldBe false
  }

  "A transcript" should "be the whole session, whatever was refused in it and however its lines were sent" in {
    val sources = Map("So" -> "constant q : bool\naxiom SO : q\n", "Not" -> "constant q : bool\naxiom NOT : ~q\n", "Third" -> "constant q : bool\n",
      "Bad" -> "constant q : zork\n", "Both" -> "import So sharing q\nimport Third\n")
    val start = Session.of(Chain.standard, sources.get)
    val lines = Vector("import So", "import So sharing q", "import Not", "import Not sharing q", "import Third", "import Third sharing q",
      "import Bad", "import Both", "import Both sharing q", "import Nto", "improt Not", "declare q : bool", "declare q : zork", "define q := T",
      "define r := q", "assume MINE : q", "assume MINE : ~q", "assume OTHER : r", "declare SUC : num -> num", "define t := SUC 0",
      "theorem ABSURD : F by auto from SO, MINE", "theorem ABSURD : F by auto from NOT, MINE")
    /** What each cell came to, and the theory after them all, which is what two sessions are compared by. */
    def came(session: Session) = (session.entries.map(entry => entry.render(entry.state)), session.state.theory.axioms, session.state.theory.constants,
      session.state.theory.typeOperators, session.state.named.map(_._1), session.state.documents)
    val random = new scala.util.Random(20261226L)
    val sessions = Vector.fill(Transcripts) {
      val cells = (1 to 3 + random.nextInt(6)).toVector.map(number =>
        if (number > 1 && random.nextInt(5) == 0) s"withdraw ${1 + random.nextInt(number - 1)}" else lines(random.nextInt(lines.size)))
      @annotation.tailrec
      def groups(left: Vector[String], done: Vector[Vector[String]]): Vector[Vector[String]] =
        if (left.isEmpty) done
        else {
          val (now, rest) = left.splitAt(1 + random.nextInt(left.size))
          groups(rest, done :+ now)
        }
      (cells, groups(cells, Vector.empty))
    }
    val answers = sessions.map { case (cells, sent) =>
      val session = sent.foldLeft(start)((so, group) => so.runAll(group))
      val replayed = start.runAll(session.transcript.linesIterator.toVector)
      val typed = session.commands.foldLeft(start)((so, command) => so.run(command))
      // Whether some of its cells decide what another comes to: each put aside, in its place one that says nothing.
      def decide(some: Session.Entry => Boolean): Boolean = {
        val other = session.entries.foldLeft(start)((so, entry) => if (some(entry)) so.run("withdraw 0") else so.run(entry.command))
        session.entries.zip(refusals(session).zip(refusals(other))).exists { case (entry, (was, now)) => !some(entry) && was != now }
      }
      val refused = refusals(session)
      (sent.map(_.mkString("\n")).mkString("\n--\n"), came(session) == came(replayed) && came(session) == came(typed),
        decide(entry => refused(entry.number - 1)), decide(entry => Session.Command.write(entry.command).startsWith("withdraw")))
    }
    info(s"transcripts: ${answers.size} sessions, ${answers.count(_._3)} where a refused cell decides a later one, " +
      s"${answers.count(_._4)} where a withdrawal does, ${answers.count(!_._2)} that do not replay")
    answers.count(_._3) should be > 0
    answers.count(_._4) should be > 0
    answers.filterNot(_._2).map(_._1).take(5) shouldBe empty
  }

  it should "not be, where a proof is never closed: replayed, the cells after it are its steps" in {
    val session = Session.of(Chain.standard, _ => None).run("theorem OPEN : T\nproof\n  by auto").run("declare p : bool")
    refusals(session) shouldBe Vector(true, false)
    session.commands.size shouldBe 2
    Session.of(Chain.standard, _ => None).runAll(session.transcript.linesIterator.toVector).commands.size shouldBe 1
  }

  /* ------------------------------------------------------------------ the advice, followed */

  /** An import line as its writer has it: the document, and the names after `sharing`. */
  private final case class Import(document: String, says: Vector[String]) {
    def line: String = s"import $document${if (says.isEmpty) "" else says.mkString(" sharing ", ", ", "")}"
  }

  /** What a reader writes who is told to say one of two, or both. */
  private enum Picks(val says: Vector[String]) {
    case Both extends Picks(Vector("type", "constant"))
    case TheType extends Picks(Vector("type"))
    case TheConstant extends Picks(Vector("constant"))
  }

  private val Printed = "`import (\\S+) sharing ([^`]+)`".r
  private val Everywhere = ".*write `sharing ([^`]+)` on every import that brings one: nothing says it of ([^;]+).*".r
  private val Which = ".*write `sharing type (\\S+)`, `sharing constant \\S+`, or both.*".r
  private val Brings = ".*: `import (\\S+)` brings both.*".r
  private val Shares = "`sharing ([^`]+)` shares nothing.*`import (\\S+)`.*".r

  private def listed(names: String): Vector[String] = names.split(",").toVector.map(_.trim).filter(_.nonEmpty)

  /**
   * The lines that a refusal says to write, each for the one that imports the same document. What is
   * printed is put in place of what was there, whole, which is what a reader does with it: an advice
   * that leaves out what the line said already is one that loses it. Empty where the refusal says only
   * to rename, or says nothing that can be written.
   */
  private def advised(lines: Vector[Import], reason: String, next: String, picks: Picks): Vector[Import] =
    (Printed.findAllMatchIn(next).toVector, next, reason) match {
      case (printed, _, _) if printed.nonEmpty => printed.map(found => Import(found.group(1), listed(found.group(2))))
      case (_, Everywhere(names, silent), _) => listed(silent).map(Import(_, listed(names)))
      case (_, Which(name), Brings(document)) => Vector(Import(document, picks.says.map(space => s"$space $name")))
      case (_, _, Shares(name, document)) => lines.filter(_.document == document).map(line => line.copy(says = line.says.filterNot(_ == name)))
      case _ => Vector.empty
    }

  /** Sessions of three to eight cells. */
  private val Transcripts = 400

  /** More than any set below takes, and the longest is printed. */
  private val Steps = 8

  /**
   * How many of the sets of each kind below have their advice followed. All of them take @WHOLE@ on a CI
   * runner, which is more than the rest of this file together. They were run once, on 2026-12-26:
   * @WHOLESETS@, none without an end, @WHOLESTEPS@ steps at most.
   */
  private val Followed = 60

  /** How many refusals are followed before a document with those import lines checks, or what stopped it. `between` are texts that import the documents. */
  private def followed(documents: Vector[Workspace.Done], between: Map[String, String], lines: Vector[Import], picks: Picks): Either[String, Int] = {
    @annotation.tailrec
    def go(now: Vector[Import], taken: Int): Either[String, Int] = {
      val report = over(documents, between + ("Main" -> now.map(_.line + "\n").mkString)).find("Main").get.report
      if (report.ok) Right(taken)
      else {
        val written = report.imports.headOption.toVector.flatMap(problem => advised(now, problem.reason, problem.next.getOrElse(""), picks))
        val after = now.map(line => written.find(_.document == line.document).getOrElse(line))
        if (after == now || taken == Steps) Left(s"${lines.map(_.line).mkString(", ")}, after $taken steps:\n${now.map(_.line).mkString("\n")}\n${report.render}")
        else go(after, taken + 1)
      }
    }
    go(lines, 0)
  }

  /** The same a cell at a time, where what a refusal says of a document the session holds is a cell of its own. */
  private def followedInSession(texts: Map[String, String], lines: Vector[Import], picks: Picks): Either[String, Int] = {
    @annotation.tailrec
    def go(session: Session, now: List[Import], taken: Int): Either[String, Int] = now match {
      case Nil => Right(taken)
      case line :: rest =>
        val after = session.run(line.line)
        after.entries.last.outcome match {
          case Session.Outcome.Refused(reason, next) =>
            val written = advised(Vector(line), reason, next.getOrElse(""), picks)
            val (own, held) = written.partition(_.document == line.document)
            if (written.isEmpty || own == Vector(line) && held.isEmpty || taken == Steps) Left(after.render)
            else go(after, held.toList ++ (own.headOption.getOrElse(line) :: rest), taken + 1)
          case _ => go(after, rest, taken)
        }
    }
    go(Session.of(Chain.standard, texts.get), lines.toList, 0)
  }

  "What a refusal says to write" should "lead to a document that checks and a session that has them all, in a bounded number of steps" in {
    // Every document may be one with every other, so each set of them has lines that are right.
    val declarations = Vector("type q\n", "constant q : bool\n", "constant r : bool\n")
    val texts = declarations.toSet.subsets().filter(_.nonEmpty).map(some => declarations.filter(some).mkString).toVector.sorted
    val says = Vector(Vector.empty, Vector("q"), Vector("r"), Vector("q", "r"))
    val two = for { first <- texts; second <- texts; one <- says; other <- says } yield Vector(first -> one, second -> other)
    val three = for {
      first <- texts.indices
      second <- first until texts.size
      third <- second until texts.size
      said <- Vector(
        Vector.fill(3)(Vector("q")), Vector.fill(3)(Vector("q", "r")), Vector.fill(3)(Vector.empty[String]),
        Vector(Vector("q"), Vector("r"), Vector.empty[String]), Vector(Vector.empty[String], Vector("r"), Vector("q")))
      set = Vector(texts(first), texts(second), texts(third)).zip(said)
      turned <- Vector(set, set.reverse)
    } yield turned
    /** A set of documents, texts that import some of them, and the lines of the importer. */
    final case class Asked(texts: Vector[(String, String)], between: Map[String, String], lines: Vector[Import])
    val straight = (two ++ three).map(set => Asked(set.zipWithIndex.map { case ((text, _), at) => s"D${at + 1}" -> text }, Map.empty,
      set.zipWithIndex.map { case ((_, names), at) => Import(s"D${at + 1}", names) }))
    // Through a document that brings one or both of them, whose line may not be the first that brings what it says.
    val through = for {
      first <- texts.indices
      second <- first until texts.size
      common = declarations.filter(one => texts(first).contains(one) && texts(second).contains(one)).map(_.takeWhile(_ != ':').trim)
      both = s"import D1\nimport D2${if (common.isEmpty) "" else common.mkString(" sharing ", ", ", "")}\n"
      road <- Vector(Vector("One", "D2"), Vector("D1", "Both"), Vector("One", "Both"), Vector("D2", "One", "Both"))
      one <- Vector(Vector.empty, Vector("q"))
      other <- Vector(Vector.empty, Vector("q"), Vector("q", "r"))
    } yield Asked(Vector("D1" -> texts(first), "D2" -> texts(second)), Map("One" -> "import D1\n", "Both" -> both).filter(written => road.contains(written._1)),
      road.zipWithIndex.map { case (document, at) => Import(document, if (at == 0) one else other) })
    val random = new scala.util.Random(20261226L)
    val asked = Vector(straight.take(two.size), straight.drop(two.size), through.toVector).flatMap(kind => random.shuffle(kind).take(Followed))
    val answers = asked.flatMap { case Asked(written, between, lines) =>
      val documents = written.map { case (name, text) => alone(name, text) }
      // A reader who may pick is asked to only where a line says `q` alone, which may be two things.
      val picks = if (lines.exists(_.says.contains("q")) && declarations.take(2).forall(one => written.exists(_._2.contains(one)))) Picks.values.toVector else Vector(Picks.Both)
      val where = if (between.isEmpty) "" else ", through another"
      picks.flatMap(pick => Vector(s"a document$where" -> followed(documents, between, lines, pick),
        s"a session$where" -> followedInSession(written.toMap ++ between, lines, pick)))
    }
    answers.groupBy(_._1).toVector.sortBy(_._1).foreach { case (what, some) =>
      val taken = some.collect { case (_, Right(steps)) => steps }
      info(s"$what: ${some.size} cases, ${taken.count(_ > 0)} refused at first and followed to the end, " +
        s"${taken.maxOption.getOrElse(0)} steps at most, ${some.count(_._2.isLeft)} that never end")
      taken.count(_ > 0) should be > 0
    }
    answers.collect { case (what, Left(stopped)) => s"$what: $stopped" }.take(5) shouldBe empty
  }

  it should "be what the reader's own line has to be, with what it said already" in {
    val texts = Map("Left" -> "constant agent : bool\nconstant cost : bool\n", "Right" -> "constant agent : bool\nconstant cost : bool\n",
      "Orders" -> "type owner\nconstant owner : bool\n", "Billing" -> "type owner\nconstant owner : bool\n", "Audit" -> "constant owner : bool\n")
    def told(lines: String*): Vector[(Int, Option[String])] =
      new Workspace(elaborate, (texts + ("Main" -> lines.map(_ + "\n").mkString)).get).check(Vector("Main")).find("Main").get.report.imports
        .map(problem => (problem.line, problem.next))
    told("import Left", "import Right sharing agent") shouldBe
      Vector(2 -> Some("rename it in one of them, or write `import Right sharing agent, cost` where both mean one"))
    // The word that says neither is told where it is written, and once, whoever is refused for it.
    val which = Some("write `sharing type owner`, `sharing constant owner`, or both")
    told("import Orders sharing owner", "import Billing sharing owner", "import Audit sharing owner") shouldBe Vector(1 -> which, 2 -> which)
    told("import Orders sharing owner", "import Billing sharing type owner, constant owner", "import Audit sharing owner") shouldBe Vector(1 -> which)
    told("import Orders sharing type owner, constant owner", "import Billing sharing type owner, constant owner", "import Audit sharing owner") shouldBe empty
    // And told of the import that brings both, which is not the first to bring the constant.
    val nested = texts ++ Map("Pair" -> "import Audit\ntype owner\n", "Main" -> "import Audit\nimport Pair sharing owner\nimport Orders\n")
    val problems = new Workspace(elaborate, nested.get).check(Vector("Main")).find("Main").get.report.imports
    problems.map(problem => (problem.line, problem.reason)) shouldBe
      Vector(2 -> "`sharing owner` does not say which, the type owner or the constant owner: `import Pair` brings both")
  }
}
