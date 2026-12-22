package garden.xeno.symbolum.published

import garden.xeno.symbolum.kernel.Derivation
import garden.xeno.symbolum.tactics.{Elaborate, Session}
import garden.xeno.symbolum.theories.{Importable, Library}
import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import scala.jdk.CollectionConverters.*

/**
 * The published documents check, their page is what the code says, and publishing refuses what it
 * says it refuses.
 *
 * The refusals are asserted on documents written here for the purpose rather than on the published
 * ones, which all pass: a gate seen only passing is a gate nobody has seen work.
 */
class PublishedSpec extends AnyFlatSpec with Matchers {

  private lazy val elaborate: Elaborate = Elaborate.standard

  private def locate(relative: String): Path = {
    def search(directory: Path, remaining: Int): Path =
      if (remaining < 0) fail(s"could not find $relative from ${Paths.get("").toAbsolutePath}")
      else {
        val candidate = directory.resolve(relative)
        if (Files.exists(candidate)) candidate else search(directory.getParent, remaining - 1)
      }
    search(Paths.get("").toAbsolutePath, 5)
  }

  "Every published document" should "check, with every import resolved" in {
    val published = Published.of(elaborate)
    withClue(published.left.getOrElse(Vector.empty).mkString("\n\n")) { published.isRight shouldBe true }
    val documents = published.toOption.get.documents
    documents.map(_.name).toSet shouldBe Published.Names.toSet
    documents.foreach(document => document.report.ok shouldBe true)
    // Something is published, and something imports something: the property below is about these.
    documents.flatMap(_.report.entries) should not be empty
    documents.exists(_.imports.nonEmpty) shouldBe true
  }

  it should "be on disk under the name the list gives, and the list should name every one on disk" in {
    val directory = locate(s"modules/published/src/main/resources/${Published.Resources}")
    val onDisk = Files.list(directory).iterator().asScala.map(_.getFileName.toString).filter(_.endsWith(".sym"))
      .map(_.stripSuffix(".sym")).toSet
    onDisk shouldBe Published.Names.toSet
    Published.Names.distinct shouldBe Published.Names
  }

  it should "be a library: every theorem and definition, under its document, resting on no hypothesis" in {
    val published = Published.standard
    published.documents.foreach { document =>
      val declared = document.report.entries.map(_.name).toSet
      published.library.from(document.name).map(_.name).toSet shouldBe declared
    }
    published.library.entries.foreach(entry => entry.theorem.hypotheses shouldBe empty)
    published.library.entries.map(_.name).distinct.size shouldBe published.library.entries.size
  }

  it should "assert no axiom beyond the chain's" in {
    Published.standard.scope.theory.axioms shouldBe elaborate.chain.widest.theory.axioms
  }

  it should "state every theorem in the one theory, though each was proved in its document's own" in {
    // What makes one theory meaningful: a theorem proved where its document was checked is about
    // the constants the one theory holds, because a defined constant carries its definition
    // (`docs/adr/0008`). A theorem about a constant the one theory does not hold would be foreign.
    val published = Published.standard
    published.library.entries.foreach { entry =>
      withClue(entry.name) { Derivation.foreignTo(published.scope.theory, entry.theorem).clean shouldBe true }
    }
    // The control: the same theorems against the chain alone, where DOUBLE is not a constant.
    published.library.entries.exists(entry => !Derivation.foreignTo(elaborate.chain.widest.theory, entry.theorem).clean) shouldBe true
  }

  "docs/published.md" should "be what the command produces" in {
    val text = new String(Files.readAllBytes(locate(Published.Page)), "UTF-8")
    val generated = Published.Section.partOf(text).fold(why => fail(why), identity)
    withClue(s"${Published.Page} is not what the code says; run:\n  ${Published.Command}\n") {
      generated shouldBe Published.standard.listing.trim
    }
    Published.Names.foreach(name => generated should include(s"## $name"))
  }

  "The command that writes it" should "leave an up-to-date page alone, and put a disturbed region back" in {
    // Run on a copy, twice: the first run takes the branch that writes nothing, so alone it would
    // pass over a command whose write is broken; the second starts from a wrong region and has to
    // write the right one.
    val committed = new String(Files.readAllBytes(locate(Published.Page)), StandardCharsets.UTF_8)
    val copy = Files.createTempFile("symbolum-published-", ".md")
    try {
      Files.write(copy, committed.getBytes(StandardCharsets.UTF_8))
      quietly(Published.main(Array(copy.toString))) should include("already what the code says")
      new String(Files.readAllBytes(copy), StandardCharsets.UTF_8) shouldBe committed

      val disturbed = Published.Section.spliced(committed, "this is not what the code says").fold(why => fail(why), identity)
      Files.write(copy, disturbed.getBytes(StandardCharsets.UTF_8))
      quietly(Published.main(Array(copy.toString))) should include("rewritten")
      new String(Files.readAllBytes(copy), StandardCharsets.UTF_8) shouldBe committed
    } finally { Files.deleteIfExists(copy); () }
  }

  "The sample docs/adr/0070 drew" should "be proved again by induction in Reproduced, to the library's statement, without citing it" in {
    // The rule and the draw are in the ADR, written before the draw and read off 2b2818ab: five
    // lemmas, of which these three are reproduced. The other two, NUM_NUMERAL_SUC and NUM_REAL_SUC,
    // are equations of a definition by recursion, and the ADR says why a document cannot reach them.
    val drawn = Vector("SUM_OF_ZERO", "NUM_PROD_MUL", "TRIANGULAR_INJECTIVE")
    val chain = Library.of(elaborate.chain)
    val published = Published.standard.library
    val text = Published.source("Reproduced").getOrElse(fail("Reproduced.sym could not be read"))
    drawn.foreach { name =>
      val reproduction = s"${name}_BY_INDUCTION"
      withClue(reproduction) {
        val lemma = chain.named(name).headOption.getOrElse(fail(s"the library holds no $name")).theorem
        val proved = published.named(reproduction).headOption.getOrElse(fail(s"Reproduced proves no $reproduction")).theorem
        proved.hypotheses shouldBe empty
        proved.conclusion shouldBe lemma.conclusion
        // By citation and not by sequent: the report's "library facts" names every lemma a proof
        // re-derives, its own statement included, so it names the lemma here whatever the proof did.
        Derivation.cited(proved) should not contain name
        // Not citing the lemma is not enough: citing a fact proved from it is the same proof by
        // another name. NUM_REAL_SUC follows from NUM_REAL_ADD and NUM_REAL_ONE, both proved from
        // it, so this is the half that makes the 'not reachable' of the ADR a claim with a check.
        Derivation.cited(proved).foreach { citedName =>
          val fact = published.named(citedName).headOption.orElse(chain.named(citedName).headOption)
            .getOrElse(fail(s"$reproduction cites $citedName, which neither library holds")).theorem
          withClue(s"$citedName rests on $name: ") { Derivation.restingOn(fact, Set(lemma.conclusion)) shouldBe empty }
        }
        val from = text.indexOf(s"theorem $reproduction ")
        from should be >= 0
        text.substring(from, text.indexOf("\nqed", from)) should include("\n  induction ")
      }
    }
    // The control for the comparison above: a reproduction of another lemma is told apart.
    published.named("NUM_PROD_MUL_BY_INDUCTION").head.theorem.conclusion should not be chain.named("SUM_OF_ZERO").head.theorem.conclusion
    // The control for the circularity check: it finds the case it is there for, the fact a proof of
    // NUM_REAL_SUC would cite in its place.
    val suc = chain.named("NUM_REAL_SUC").head.theorem.conclusion
    Derivation.restingOn(chain.named("NUM_REAL_ADD").head.theorem, Set(suc)) shouldBe Set(suc)
  }

  "The checker command" should "let a document outside the repository import a published one" in {
    // The reason the command lives in this module. The document sits in a directory of its own,
    // with no Parity.sym or Doubling.sym beside it, and cites a theorem Doubling proves, reached
    // through Parity's import of it.
    val directory = Files.createTempDirectory("symbolum-check-")
    val importing = directory.resolve("Mine.sym")
    val alone = directory.resolve("Alone.sym")
    val claim = "theorem MINE : DOUBLE (SUC 0) = SUC (SUC (DOUBLE 0)) by exact DOUBLE_SUC"
    try {
      Files.write(importing, s"import Parity\n$claim".getBytes(StandardCharsets.UTF_8))
      Files.write(alone, claim.getBytes(StandardCharsets.UTF_8))
      val checked = Check.run(Vector(importing.toString))
      withClue(checked.out.mkString("\n")) {
        checked.status shouldBe 0
        checked.out.exists(_.contains("MINE: proved")) shouldBe true
        checked.out.exists(_.contains("imported: Doubling.DOUBLE_SUC")) shouldBe true
      }
      // The control: the same claim without the import does not check, so the import is what did.
      Check.run(Vector(alone.toString)).status shouldBe 1
    } finally {
      Files.deleteIfExists(importing)
      Files.deleteIfExists(alone)
      Files.deleteIfExists(directory)
      ()
    }
  }

  it should "let a document import a development beside the chain and cite a fact it proved" in {
    // `docs/adr/0097`. The statement is S2_FAMILY_BOUNDED's at one instance, so `exact` has to
    // match it rather than echo it; the controls are the same document citing a name the
    // development does not prove, and the same claim with no import.
    val directory = Files.createTempDirectory("symbolum-check-")
    val importing = directory.resolve("Family.sym")
    val alone = directory.resolve("Unimported.sym")
    val word = "WORD_CONCAT (WORD_CONCAT (WORD_CONCAT (WORD_SINGLETON (S2_HEAD:num)) (WORD_SINGLETON (S2_F:num))) (S2_ZEROS 3)) (WORD_SINGLETON (S2_TAIL:num))"
    val statement = s"!q:prod(word(num), num). REACH S2_RUN S2_RUN_COUNTED ($word) q ==> NUM_TRI 3 <= SND q + S2_PHI (FST q)"
    def theorem(name: String, cited: String) = s"theorem $name : $statement\nproof\n  fix q\n  by exact $cited\nqed\n"
    try {
      Files.write(importing, ("import Collatz\n" + theorem("CITED", "S2_FAMILY_BOUNDED") + theorem("CONTROL", "S2_FAMILY_UNBOUNDED"))
        .getBytes(StandardCharsets.UTF_8))
      Files.write(alone, theorem("ALONE", "S2_FAMILY_BOUNDED").getBytes(StandardCharsets.UTF_8))
      val checked = Check.run(Vector(importing.toString))
      withClue(checked.out.mkString("\n")) {
        checked.out.exists(_.contains("CITED: proved")) shouldBe true
        checked.out.exists(_.contains("imported: Collatz.S2_FAMILY_BOUNDED")) shouldBe true
        checked.out.exists(_.contains("CONTROL: incomplete")) shouldBe true
        checked.status shouldBe 1
      }
      Check.run(Vector(alone.toString)).status shouldBe 1
    } finally {
      Files.deleteIfExists(importing)
      Files.deleteIfExists(alone)
      Files.deleteIfExists(directory)
      ()
    }
  }

  "docs/published.md" should "list what `import` reaches beside the chain, as the command writes it" in {
    val text = new String(Files.readAllBytes(locate(Published.Page)), "UTF-8")
    val generated = Importables.Section.partOf(text).fold(why => fail(why), identity)
    withClue(s"${Published.Page} is not what the code says; run:\n  ${Published.Command}\n") {
      generated shouldBe Importables.standard.trim
    }
    generated should include("S2_FAMILY_BOUNDED")
  }

  "A development a document can import" should "take no name of the library, which would leave a citation two readings" in {
    val library = Library.of(elaborate.chain).entries.map(_.name).toSet
    library should contain("NUM_MOD_LT")
    Importable.discovered.byName.keys.toVector.sorted.foreach { name =>
      val report = elaborate.developments.get(name).getOrElse(fail(s"$name is not importable"))
      withClue(report.render) { report.ok shouldBe true }
      withClue(name) { report.entries.map(_.name).filter(library.contains) shouldBe empty }
    }
  }

  it should "not reach the published library through a published document" in {
    val asking = Published.of(elaborate, Vector("Asks"), _ => Some("import Collatz\ntheorem ASKS : T by auto"))
    asking.left.getOrElse(Vector.empty).mkString should include("no document named Collatz")
  }

  "The notebook command's session" should "import a published document and cite what it proves" in {
    // What the command adds to the notebook of `tactics`, asserted on the session it serves. The
    // control is the same theorem without the import, which does not check, so the import did it.
    val claim = "theorem MINE : DOUBLE (SUC 0) = SUC (SUC (DOUBLE 0)) by exact DOUBLE_SUC"
    val imported = Notebook.session.run("import Parity")
    // Every entry carrying a theorem is a fact, the definition of DOUBLE included, as in a document.
    // Counted over what the import reaches, Parity and what it imports, and not over every
    // published document: Reproduced imports nothing and is not reached.
    val reached = Set("Doubling", "Parity")
    val facts = Published.standard.documents.filter(document => reached(document.name))
      .map(_.report.entries.count(_.theorem.isDefined)).sum
    facts should be > 4
    imported.entries.last.outcome shouldBe Session.Outcome.Extended(s"imported Doubling, Parity: $facts facts")
    imported.run(claim).entries.last.outcome match {
      case Session.Outcome.Proved(_, _, _, price) => price.map(_.imported) shouldBe Some(Vector("Doubling.DOUBLE_SUC"))
      case other => fail(s"expected a proof, got $other")
    }
    val alone = Notebook.session.run(claim)
    alone.entries.last.outcome should not be a[Session.Outcome.Proved]
    alone.state.fact("MINE") shouldBe empty
  }

  /** Run something that prints, keeping its output out of the suite's log and returning it. */
  private def quietly(body: => Unit): String = {
    val captured = new ByteArrayOutputStream()
    Console.withOut(captured)(body)
    captured.toString(StandardCharsets.UTF_8)
  }

  /** Publishing documents given here as text. */
  private def publish(documents: (String, String)*): Either[Vector[String], Published] = {
    val texts = documents.toMap
    Published.of(elaborate, documents.map(_._1).toVector, texts.get)
  }

  "Publishing" should "refuse a document that does not check, and say which" in {
    val refused = publish("Good" -> "theorem G : T by auto", "Bad" -> "theorem B : 0 = 1:num by arith")
    refused.isLeft shouldBe true
    refused.left.toOption.get should have size 1
    refused.left.toOption.get.head should startWith("Bad does not check:\nline 1: theorem B: incomplete")
    // The control: the good one alone publishes.
    publish("Good" -> "theorem G : T by auto").isRight shouldBe true
  }

  it should "refuse one name defined in two documents that do not import each other" in {
    val refused = publish("P" -> "define SHARED_C := 1:num", "Q" -> "define SHARED_C := 2:num")
    // Each checks on its own, since neither sees the other.
    refused.left.toOption.get.exists(_.contains("does not check")) shouldBe false
    refused.left.toOption.get.exists(_.startsWith("Q: SHARED_C cannot be defined beside the other published documents")) shouldBe true
  }

  it should "refuse a document that declares a domain, whose axioms every reader of the library would believe" in {
    val refused = publish("D" -> "type agent\nconstant Good : agent -> bool\naxiom ALL_GOOD : !a:agent. Good a")
    // The document checks on its own: what refuses it is publishing, and once per declaration.
    refused.left.toOption.get.exists(_.contains("does not check")) shouldBe false
    refused.left.toOption.get.count(_.contains("declares a domain")) shouldBe 3
    // The control: the same document without its domain publishes.
    publish("D" -> "theorem G : T by auto").isRight shouldBe true
  }

  it should "refuse one theorem name declared in two documents that do not import each other" in {
    val refused = publish("P" -> "theorem SHARED_T : T by auto", "Q" -> "theorem SHARED_T : T by auto")
    refused shouldBe Left(Vector("SHARED_T is declared in P and Q"))
  }

  it should "refuse a name it cannot read, and an import of a document it does not publish" in {
    Published.of(elaborate, Vector("Absent"), _ => None) shouldBe Left(Vector("Absent: no document of that name could be read"))
    // `Other` has a text, and is not among the names published, so the import does not reach it.
    val texts = Map("Main" -> "import Other\ntheorem M : T by auto", "Other" -> "theorem O : T by auto")
    val refused = Published.of(elaborate, Vector("Main"), texts.get)
    refused.left.toOption.get.head should include("line 1: import: no document named Other")
  }

  it should "give a published document to an import from anywhere, and nothing else" in {
    Published.Names.foreach(name => Published.source(name) should not be empty)
    Published.source("NotPublished") shouldBe None
  }
}
