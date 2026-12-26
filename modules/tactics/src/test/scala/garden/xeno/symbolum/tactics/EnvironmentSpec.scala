package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.theories.{Chain, Library}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * What `Environment.join` rests on and what stands behind it, each on its own: that a declaration
 * says every name it takes, that a line says which name is shared, that a document left out is left
 * out whole, and that a theorem is asked at the end whether it is one of the theory it is reported in.
 *
 * Whether two documents may be imported together is `JoinSpec`'s question, asked of every small case.
 */
class EnvironmentSpec extends AnyFlatSpec with Matchers {

  import Document.Space
  import Elaborate.{Made, Status}

  private lazy val elaborate: Elaborate = Elaborate.standard

  private def checked(texts: (String, String)*): Workspace.Checked =
    new Workspace(elaborate, texts.toMap.get).check(Vector(texts.last._1))

  private def report(texts: (String, String)*): Elaborate.Report = checked(texts*).done.last.report

  /** What a document of its own makes, in the order it makes it. */
  private def made(text: String): Vector[Made] = {
    val one = report("One" -> text)
    withClue(one.render) { one.ok shouldBe true }
    one.entries.flatMap(_.made)
  }

  private def over(scope: Elaborate.Scope, declarations: Vector[Made]): Elaborate.Scope =
    declarations.foldLeft(scope)((here, one) =>
      elaborate.make(here, one).fold(error => fail(error.render(here.show)), identity))

  "What a declaration takes" should "be the types and the constants the theory gains by it, for every kind there is" in {
    val declarations = made(
      """type owner
        |constant cost : owner -> num
        |axiom FREE : !o:owner. cost o = 0
        |define twice := \n:num. n + n
        |datatype tree = LEAF | NODE tree num tree
        |
        |define size : tree -> num
        |  size LEAF = 0
        |  size (NODE l n r) = size l + size r + 1
        |end
        |""".stripMargin)
    // Every case of the enum, so a kind added is a kind asked about here.
    declarations.map(_.productPrefix).toSet shouldBe
      Set("Opaque", "Declared", "Asserted", "Constant", "Inductive", "Recursive")
    declarations.foldLeft(elaborate.start.scope) { (before, one) =>
      val after = over(before, Vector(one))
      val gained = (after.theory.typeOperators.keySet -- before.theory.typeOperators.keySet).map(Space.Type -> _) ++
        (after.theory.constants.keySet -- before.theory.constants.keySet).map(Space.Constant -> _)
      withClue(one) {
        one.takes.toSet shouldBe gained
        one.takes.distinct shouldBe one.takes
        // Nothing but a `type` and a `constant` can be shared, since nothing else only says a name exists.
        one.stated shouldBe Set("Opaque", "Declared").contains(one.productPrefix)
      }
      after
    }
  }

  private val Owner = "type owner\nconstant owner : bool\n"

  "`sharing`" should "say whether it is the type or the constant where both are declared twice" in {
    def main(line: String): Elaborate.Report =
      report("A" -> Owner, "B" -> Owner, "Main" -> s"import A\nimport B sharing $line\ntheorem T : T by auto\n")
    val unclear = main("owner")
    unclear.imports.map(_.reason) shouldBe
      Vector("`sharing owner` does not say which, the type owner or the constant owner: `import B` brings both")
    unclear.imports.flatMap(_.next) shouldBe Vector("write `sharing type owner`, `sharing constant owner`, or both")
    // One said leaves the other to be said.
    main("type owner").imports.map(_.reason) shouldBe Vector(
      "owner is declared by B and by a document imported before it, A; a declared name has no origin, so the two are one whatever each meant")
    withClue(main("type owner, constant owner").render) { main("type owner, constant owner").ok shouldBe true }
    withClue(main("constant  owner , type  owner").render) { main("constant  owner , type  owner").ok shouldBe true }
  }

  it should "be taken as it is written where one of the two alone is declared twice" in {
    val main = report("A" -> "type owner\n", "B" -> Owner, "Main" -> "import A\nimport B sharing owner\ndefine D := \\x:owner. owner\n")
    withClue(main.render) { main.ok shouldBe true }
  }

  it should "tell the reader to write which, where two of one name are declared and neither is said" in {
    val main = report("A" -> Owner, "B" -> Owner, "Main" -> "import A\nimport B\ntheorem T : T by auto\n")
    main.imports.flatMap(_.next) shouldBe
      Vector("rename it in one of them, or write `import B sharing type owner, constant owner` where both mean one")
  }

  it should "be refused where nothing is shared by it, which a misspelt name would otherwise read as" in {
    val texts = Vector("A" -> "constant p : bool\n", "B" -> "constant p : bool\nconstant r : bool\n")
    def main(line: String): Elaborate.Report = report(texts :+ ("Main" -> s"import A\nimport B sharing $line\ntheorem T : T by auto\n")*)
    withClue(main("p").render) { main("p").ok shouldBe true }
    main("p, r").imports.map(problem => (problem.line, problem.reason)) shouldBe Vector((2,
      "`sharing r` shares nothing: no two documents imported here declare a type or a constant of that name, one of them brought by `import B`"))
    main("p, type p").imports.map(_.reason.takeWhile(_ != ':')) shouldBe Vector("`sharing type p` shares nothing")
    // A session may yet import the second, so it refuses only what the document does not declare.
    val session = Session.of(Chain.standard, texts.toMap.get)
    session.run("import B sharing r").entries.last.outcome shouldBe a[Session.Outcome.Extended]
    session.run("import B sharing s").entries.last.outcome match {
      case Session.Outcome.Refused(reason, _) =>
        reason shouldBe "`sharing s` shares nothing: no document `import B` brings declares a type or a constant of that name"
      case other => fail(s"expected the name refused, got $other")
    }
  }

  it should "be said for a document already in a session by importing it again" in {
    val texts = Map("A" -> "constant p : bool\n", "B" -> "constant p : bool\n")
    val session = Session.of(Chain.standard, texts.get).run("import A")
    session.run("import B").entries.last.outcome shouldBe a[Session.Outcome.Refused]
    val said = session.run("import A sharing p")
    said.entries.last.outcome shouldBe Session.Outcome.Extended("A is already imported")
    val both = said.run("import B")
    withClue(both.render) { both.state.documents shouldBe Vector("A", "B") }
  }

  it should "be said of every document where three declare the name, and the refusal say of which it is not" in {
    val texts = Vector("A", "B", "C").map(_ -> "constant p : bool\n")
    def main(lines: String): Vector[(String, Option[String])] =
      report((texts :+ ("Main" -> lines))*).imports.map(problem => (problem.reason, problem.next))
    def shared(document: String, before: String): String =
      s"p is declared by $document and by $before; a declared name has no origin, so all of them are one whatever each meant"
    val (one, both) = ("a document imported before it, A", "documents imported before it, A, B")
    def next(silent: String): String =
      s"rename it in one of them or, where all of them mean one, write `sharing p` on every import that brings one: nothing says it of $silent"
    // Two that say it may be sharing it with each other, and C is then a document nobody spoke of.
    main("import A sharing p\nimport B sharing p\nimport C\n") shouldBe Vector(shared("C", both) -> Some(next("C")))
    // C is refused where it comes second as well: the line of A may be about B, which is still to come.
    main("import A sharing p\nimport C\nimport B sharing p\n") shouldBe Vector(shared("C", one) -> Some(next("C")))
    main("import A\nimport B sharing p\nimport C sharing p\n") shouldBe
      Vector(shared("B", one) -> Some(next("A")), shared("C", one) -> Some(next("A")))
    main("import A\nimport B sharing p\nimport C\n") shouldBe
      Vector(shared("B", one) -> Some(next("A")), shared("C", one) -> Some(next("A, C")))
    main("import A sharing p\nimport B sharing p\nimport C sharing p\n") shouldBe empty

    // A session holds two that one line was enough for, and a third asks for the other line too.
    val two = Session.of(Chain.standard, texts.toMap.get).runAll(Vector("import A", "import B sharing p"))
    two.state.documents shouldBe Vector("A", "B")
    two.run("import C sharing p").entries.last.outcome shouldBe
      Session.Outcome.Refused(shared("C", both), Some(s"nothing was imported; ${next("A")}; a document this session holds is imported again to say it"))
    two.runAll(Vector("import A sharing p", "import C sharing p")).state.documents shouldBe Vector("A", "B", "C")
  }

  "What a join gives" should "be asked for every name that was declared, as what it was declared, whatever was compared before" in {
    // The names say that `q` and `c` are held and shared, and the theory under them is another one:
    // no join leaves that, and a join that did would be refused here by the names.
    def here(texts: (String, String)*): Environment =
      checked(texts :+ ("Main" -> texts.map(text => s"import ${text._1}\n").mkString)*).done.filterNot(_.name == "Main")
        .foldLeft(elaborate.start)((acc, done) => acc.join(elaborate, done, Environment.Sharing.nothing).getOrElse(fail(s"${done.name} was refused")))
    val declared = "type q\nconstant c : q\n"
    val two = checked("Two" -> declared).done.head
    val shared = Environment.Sharing(Set(Space.Type -> "q", Space.Constant -> "c"), Set.empty)
    def lost(environment: Environment): Vector[Environment.Conflict] =
      environment.join(elaborate, two, shared).fold(_.conflicts, _ => Vector.empty)
    val one = here("One" -> declared)
    val both = Vector(
      Environment.Conflict.Lost("q", Made.Opaque("q")),
      Environment.Conflict.Lost("c", Made.Declared("c", TyApp("q", Nil))))
    lost(one) shouldBe empty
    lost(one.copy(scope = elaborate.start.scope)) shouldBe both
    // A type of that name is there, and it is one the theory defines, which `type q` does not say.
    lost(one.copy(scope = here("Data" -> "datatype q = RED | BLUE\n").scope)) shouldBe both
  }

  "A document that cannot be imported" should "be left out whole, and what is built on it with it" in {
    val main = report(
      "A" -> "constant p : bool\naxiom ON_A : p\n",
      "B" -> "constant p : num\nconstant r : bool\naxiom ON_B : r\ntheorem PROVED : T by auto\n",
      "C" -> "import B\ntheorem ON_C : r by exact ON_B\n",
      "Main" ->
        """import A
          |import C
          |theorem KEPT : p by exact ON_A
          |theorem LOST : T by exact PROVED
          |theorem ABOVE : T by auto from ON_C
          |define NAMED := (r:bool)
          |""".stripMargin)
    main.imports.map(problem => (problem.line, problem.reason)) shouldBe Vector(
      (2, "p is declared by B and by a document imported before it, A; a declared name has no origin, so the two are one whatever each meant"),
      (2, "C is built on B, which cannot be imported here, so it is left out too"))
    main.entries.map(_.status) shouldBe Vector(Status.Proved, Status.Incomplete, Status.Incomplete, Status.Refused)
    main.entries(1).problems.map(_.reason) shouldBe
      Vector("PROVED is declared in B on line 4, and that document could not be imported here, so it is not a fact")
    main.entries(2).problems.map(_.reason) shouldBe
      Vector("ON_C is declared in C on line 2, and that document could not be imported here, so it is not a fact")
  }

  it should "have no claim called false for a name of it, which reads as a variable here, whether or not it was accepted there" in {
    // `r` was accepted in B and `s` was not. `~r` and `~s` are false at one of the two values of a
    // variable, and neither is a claim about one.
    val main = report(
      "A" -> "constant p : bool\n",
      "B" -> "constant p : num\nconstant r : bool\ndefine s := (u /\\ T)\naxiom ON_B : ~r\n",
      "Main" -> "import A\nimport B\ntheorem ON_R : ~r by auto\ntheorem ON_S : ~s by auto\ntheorem ON_NOTHING : ~t by auto\n")
    val said = main.entries.map(entry => entry.problems.flatMap(_.refuted).map(_.refutes))
    said.take(2).flatten should not be empty
    said.take(2).flatten should not contain true
    // The control: a variable that no document declares, and the claim about it is false.
    said(2) should contain(true)
  }

  /* ------------------------------------------------------------------ asked at the end */

  private val One = "datatype q = ONLY\n"
  private val Two = "datatype q = RED | BLUE\ntheorem TWO : ?x:q. ?y:q. ~(x = y)\nproof\n  witness RED\n  witness BLUE\n  by exact RED_NOT_BLUE\nqed\n"

  /** A theorem about the `q` of two, which is false of the `q` of one, and the theory that has the second. */
  private lazy val (elsewhere: Kernel.Thm, here: Elaborate.Scope) = {
    val theorem = report("Two" -> Two).entries.last.theorem.get
    (theorem, over(elaborate.start.scope, made(One)))
  }

  "A theorem" should "not be reported proved in a theory that defines a type it knows by another definition" in {
    // Its axioms are the foundation's and its type is `q` as far as a term says, so neither shows it.
    val foreign = Derivation.foreignTo(here.theory, elsewhere)
    foreign.axioms shouldBe empty
    foreign.types shouldBe Set("q")
    foreign.clean shouldBe false
    Derivation.foreignTo(over(elaborate.start.scope, made(Two)).theory, elsewhere).clean shouldBe true

    val environment = elaborate.start.copy(scope = here, reader = Environment.Reader.Session(Vector("CITED" -> elsewhere)))
    val cell = elaborate.within(environment, Map.empty, Document.read("theorem T : ?x:q. ?y:q. ~(x = y) by exact CITED"))
    cell.entries.head.status shouldBe Status.Incomplete
    cell.entries.head.problems.map(_.reason) shouldBe Vector("the proof rests on a definition of the type q that is not the one here")
  }

  it should "not be reported proved in a theory that does not have an axiom it rests on" in {
    val axiom = Session.of(Chain.standard).run("assume BELIEVED : ?n:num. n < 0").state.fact("BELIEVED").get
    val environment = elaborate.start.copy(reader = Environment.Reader.Session(Vector("BELIEVED" -> axiom)))
    val cell = elaborate.within(environment, Map.empty, Document.read("theorem T : ?n:num. n < 0 by exact BELIEVED"))
    cell.entries.head.problems.map(_.reason) shouldBe Vector("the proof rests on ?n:num. n < 0, which no axiom here states")
  }

  it should "be one of the chain's theory for every fact of the library, which defines its own types" in {
    val foreign = Library.of(Chain.standard).entries
      .filterNot(entry => Derivation.foreignTo(Chain.standard.widest.theory, entry.theorem).clean)
    foreign.map(_.name) shouldBe empty
    // And the library does rest on types it defines, so the question was asked of something.
    Library.of(Chain.standard).entries.flatMap(entry => Derivation.typesOf(entry.theorem).map(_.typeName)).toSet should contain("num")
  }

  "`show`" should "name the axiom of a document a theorem rests on, under the document" in {
    // Not a theorem that is the axiom again: a page leaves out what has the sequent of its own theorem.
    val session = Session.of(Chain.standard, Map("Rule" -> "constant p : bool\nconstant q : bool\naxiom RULE : p\naxiom STEP : p ==> q\n").get)
      .runAll(Vector("import Rule", "theorem MINE : q by auto from RULE, STEP", "show MINE"))
    session.entries.last.outcome match {
      case Session.Outcome.Page(page) =>
        page should include("| `RULE` | Rule |")
        page should include("| `STEP` | Rule |")
        page should not include "holds no classical axiom"
      case other => fail(s"expected a page, got $other")
    }
  }
}
