package garden.xeno.symbolum.lean

import garden.xeno.symbolum.kernel.*
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import java.nio.file.{Files, Path}
import scala.jdk.CollectionConverters.*

/**
 * Lemmas of the standard chain, written for Lean's kernel, and two kernels' verdicts on them.
 *
 * Two halves, and only the second is evidence about the proofs. The first asserts what the
 * translation writes and what it refuses, and runs everywhere. The second builds the export and
 * hands it to `leanchecker --from-export`, Lean's own kernel, and to `nanoda_bin`, an independent
 * one, which is the point of the module: it needs a Lean binary, named by `SYMBOLUM_LEAN`, whose
 * toolchain carries both, and CI names one and sets `SYMBOLUM_LEAN_REQUIRED`, which the last test
 * reads so that a pipeline that lost the binary goes red rather than skipping quietly.
 *
 * The three lemmas are chosen for what they cross rather than for their size: `EXCLUDED_MIDDLE`
 * spends `SELECT` and no type definition; `NUM_SUC_INJECTIVE` spends `INFINITY` and the definition
 * of `num`, whose witness is itself a proof; `PAIR_INJECTIVE` is about a type definition with two
 * type parameters.
 */
class ExportSpec extends AnyFlatSpec with Matchers {

  private val Lemmas: Vector[String] = Vector("EXCLUDED_MIDDLE", "NUM_SUC_INJECTIVE", "PAIR_INJECTIVE")

  private def prepared(name: String): Export.Prepared =
    Lean.of(name) match {
      case Right(p) => p
      case Left(why) => fail(s"$name was refused: $why")
    }

  /** The body alone, numbered as though nothing preceded it, which is enough to read its records. */
  private def body(p: Export.Prepared): Either[String, String] = {
    val out = new java.io.StringWriter
    p.body(Export.Seed.Empty, out).map(_ => out.toString)
  }

  /** A Lean axiom declaration, which a comment that begins a line with the word is not. */
  private val Declaration = "^\\s*(private\\s+|protected\\s+)?axiom\\s+\\S+.*:.*".r

  /** The kind of declaration a record of the export format is, if it is one. */
  private def kind(record: Json.Value): Option[String] = record match {
    case Json.Value.Obj(fields) =>
      fields.keySet.intersect(Set("axiom", "def", "thm", "opaque", "quot", "inductive", "ctor", "rec")).headOption
    case _ => None
  }

  "The translation" should "write a head asserting nothing, and a body of definitions and theorems only" in {
    // Both guards are seen finding what they are for, so that an empty answer from them means something.
    Declaration.matches("axiom select_spec : False") shouldBe true
    kind(Json.parse("""{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}""").toOption.get) shouldBe Some("axiom")
    Lemmas.foreach { name =>
      val p = prepared(name)
      withClue(name) {
        p.head.linesIterator.filter(Declaration.matches).toVector shouldBe empty
        p.head should not include "sorry"
        val records = body(p).fold(why => fail(why), identity).linesIterator.map(Json.parse).toVector
        records.collect { case Left(why) => why } shouldBe empty
        val kinds = records.flatMap(_.toOption).flatMap(kind).toSet
        kinds shouldBe Set("def", "thm")
      }
    }
  }

  it should "refuse a proof resting on an axiom nobody vouched for, rather than assert it" in {
    val chain = garden.xeno.symbolum.theories.Chain.standard
    val entry = garden.xeno.symbolum.theories.Library.of(chain).named("EXCLUDED_MIDDLE").head
    Lean.theorem(entry.theorem, Set.empty, "unvouched") match {
      case Left(why) => why should include("axiom")
      case Right(_) => fail("an axiom nobody vouched for was translated")
    }
  }

  it should "refuse a constant that is declared and not defined, naming it" in {
    val theory = Theory.primitive.declareConstant("mystery", Type.Bool).toOption.get
    val mystery = theory.constant("mystery", Type.Bool).toOption.get
    Lean.theorem(Kernel.refl(mystery), Set.empty, "declared") match {
      case Left(why) => why should include("`mystery` is declared")
      case Right(_) => fail("a declared constant was given a meaning")
    }
  }

  /**
   * A record written by hand, which the kernel would never write and the checker reads anyway.
   *
   * The text format is read from wherever it comes from, so what the translation refuses is not
   * bounded by what `Proof.write` produces. These are records no theory could hold, and the point
   * is that they are refused by name rather than translated into something. A refusal can come
   * when the proof is prepared or when its body is written, and either is a refusal.
   */
  private def refusal(vouched: garden.xeno.symbolum.checker.Parse.Proof => Set[garden.xeno.symbolum.checker.Expr], lines: String*): String =
    garden.xeno.symbolum.checker.Parse.proof(lines.mkString(s"${garden.xeno.symbolum.checker.Parse.Version}\n", "\n", "\n")) match {
      case Right(proof) =>
        Export.prepare(proof, vouched(proof), "handwritten").flatMap(body) match {
          case Left(why) => why
          case Right(_) => fail("a record no theory could hold was translated")
        }
      case Left(why) => fail(s"the handwritten record does not parse: $why")
    }

  private def handwritten(lines: String*): String = refusal(_ => Set.empty, lines*)

  it should "refuse two constants of one name with different definitions" in {
    // `k` is `\x. x` once and `\x. (\y. y) x` once: equal as functions, different as definitions.
    handwritten(
      "y 0 o bool",
      "y 1 o fun 0 0",
      "t 0 b 0",
      "t 1 l 0 0",
      "t 2 c k 1 1",
      "t 3 a 1 0",
      "t 4 l 0 3",
      "t 5 c k 1 4",
      "s 0 refl 2 ; ; ; 5",
      "end 0"
    ) should include("two constants are both called `k`")
  }

  it should "refuse a type whose witness is stated about the type itself" in {
    // `T` is carved out by `\x:T. x = x`, so declaring `T` needs its witness, and the witness
    // mentions a value of `T`: no order of declarations puts both first. The axiom is vouched
    // for, so that the cycle is the only thing left to refuse.
    refusal(
      proof => Set(proof.nodes(0).claim.conclusion),
      "y 0 o bool",
      "y 1 o T",
      "y 2 o fun 1 0",
      "y 3 o fun 1 2",
      "t 0 c %3D 3 -",
      "t 1 b 0",
      "t 2 a 0 1",
      "t 3 a 2 1",
      "t 4 l 1 3",
      "t 5 f w 1",
      "t 6 a 4 5",
      "s 0 axiom 6 ; ; ; 6",
      "s 1 tydef T absT repT abs ; 0 ; ; 6",
      "end 1"
    ) should include("cycle")
  }

  it should "refuse to write into Lean's source a name Lean cannot quote" in {
    // Only the head is source, so only a constant the head declares has to be quoted: here an
    // axiom about `«k»`, which puts its definition in the head. In the body a name is a JSON string.
    refusal(
      proof => Set(proof.nodes(0).claim.conclusion),
      "y 0 o bool",
      "y 1 o fun 0 0",
      "y 2 o fun 1 0",
      "y 3 o fun 1 2",
      "t 0 b 0",
      "t 1 l 0 0",
      "t 2 c %C2%ABk%C2%BB 1 1",
      "t 3 c %3D 3 -",
      "t 4 a 3 2",
      "t 5 a 4 2",
      "s 0 axiom 5 ; ; ; 5",
      "end 0"
    ) should include("guillemet")
  }

  /** Malformed records, each with the refusal it must be met with. One line of `proof 2` each. */
  private val Malformed: Vector[(String, Vector[String], String)] = Vector(
    ("a type nothing defines",
      Vector("y 0 o foo", "t 0 f x 0", "s 0 refl 0 ; ; ; 0", "end 0"),
      "the type `foo` is used"),
    ("a bound index with no binder",
      Vector("y 0 o bool", "t 0 b 0", "s 0 refl 0 ; ; ; 0", "end 0"),
      "dangling bound variable"),
    ("a witness that is not a predicate applied to a term",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 axiom 0 ; ; ; 0", "s 1 tydef T absT repT abs ; 0 ; ; 0", "end 1"),
      "not a predicate applied to a term"),
    ("one type name carved out by two predicates",
      Vector("y 0 o bool", "y 1 o fun 0 0", "t 0 b 0", "t 1 l 0 0", "t 2 f p 0", "t 3 a 1 2", "t 4 l 0 2",
        "t 5 a 4 2", "s 0 axiom 3 ; ; ; 3", "s 1 axiom 5 ; ; ; 5", "s 2 tydef T absT repT abs ; 0 ; ; 3",
        "s 3 tydef T absT repT abs ; 1 ; ; 5", "end 3"),
      "two types are both called `T`"),
    ("equality at a type that is not a function",
      Vector("y 0 o bool", "t 0 c %3D 0 -", "s 0 refl 0 ; ; ; 0", "end 0"),
      "`=` is used at a type that is not a function type"),
    ("select at a type that is not a choice",
      Vector("y 0 o bool", "t 0 c select 0 -", "s 0 refl 0 ; ; ; 0", "end 0"),
      "`select` is used at a type"),
    ("a definition with a free variable in it",
      Vector("y 0 o bool", "t 0 f p 0", "t 1 c k 0 0", "s 0 refl 1 ; ; ; 1", "end 0"),
      "the definition of `k` is not closed"),
    ("a definition mentioning a type variable its type does not",
      Vector("y 0 o bool", "y 1 v a", "y 2 o fun 1 1", "y 3 o fun 2 0", "y 4 o fun 2 3", "t 0 b 0", "t 1 l 1 0",
        "t 2 c %3D 4 -", "t 3 a 2 1", "t 4 a 3 1", "t 5 c k 0 4", "s 0 refl 5 ; ; ; 5", "end 0"),
      "the definition of `k` mentions a type variable"),
    ("a transitivity concluding something that is not an equation",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 assume 0 ; ; 0 ; 0", "s 1 trans ; 0 0 ; 0 ; 0", "end 1"),
      "step 1 is not an equation"),
    ("a deduction concluding something that is not an equation",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 assume 0 ; ; 0 ; 0", "s 1 deduct ; 0 0 ; 0 ; 0", "end 1"),
      "step 1 is not an equation"),
    ("a congruence between two sides that are not applications",
      Vector("y 0 o bool", "y 1 o fun 0 0", "y 2 o fun 0 1", "t 0 f p 0", "t 1 c %3D 2 -", "t 2 a 1 0", "t 3 a 2 0",
        "s 0 refl 0 ; ; ; 3", "s 1 comb ; 0 0 ; ; 3", "end 1"),
      "congruence whose side is not an application")
  )

  it should "refuse every malformed record by what is wrong with it" in {
    Malformed.foreach { case (what, lines, refusal) =>
      withClue(s"$what: ") {
        handwritten(lines*) should include(refusal)
      }
    }
  }

  it should "refuse a proof with no steps" in {
    Export.prepare(garden.xeno.symbolum.checker.Parse.Proof(Vector.empty, 0), Set.empty, "empty") match {
      case Left(why) => why should include("no steps")
      case Right(_) => fail("a proof of nothing was translated")
    }
  }

  /** Vouched axioms the head cannot write as Lean source, each with its refusal. */
  private val UnwritableAxioms: Vector[(String, Vector[String], String)] = Vector(
    ("a free variable", Vector("y 0 o bool", "t 0 f p 0", "s 0 axiom 0 ; ; ; 0", "end 0"), "`p` is free in an axiom"),
    ("equality at a type that is not a function",
      Vector("y 0 o bool", "t 0 c %3D 0 -", "s 0 axiom 0 ; ; ; 0", "end 0"),
      "`=` is used at a type that is not a function type"),
    ("select at a type that is not a choice",
      Vector("y 0 o bool", "t 0 c select 0 -", "s 0 axiom 0 ; ; ; 0", "end 0"),
      "`select` is used at a type")
  )

  it should "refuse a vouched axiom it cannot write as Lean source" in {
    UnwritableAxioms.foreach { case (what, lines, why) =>
      withClue(s"$what: ") {
        refusal(proof => Set(proof.nodes(0).claim.conclusion), lines*) should include(why)
      }
    }
  }

  /** Records whose steps do not follow from their premises, refused while the body is written. */
  private val UnwritableSteps: Vector[(String, Vector[String], String)] = Vector(
    ("an assumption that is not among its own hypotheses",
      Vector("y 0 o bool", "t 0 f p 0", "s 0 assume 0 ; ; ; 0", "end 0"),
      "an assumption is not among its own hypotheses"),
    ("an abstraction concluding an equation between values that are not functions",
      Vector("y 0 o bool", "y 1 o fun 0 0", "y 2 o fun 0 1", "t 0 f p 0", "t 1 c %3D 2 -", "t 2 a 1 0", "t 3 a 2 0",
        "s 0 refl 0 ; ; ; 3", "s 1 abs 0 ; 0 ; ; 3", "end 1"),
      "abstracts to something not a function"),
    ("an instance whose premise's hypothesis it does not carry",
      Vector("y 0 o bool", "t 0 f p 0", "t 1 f q 0", "s 0 assume 0 ; ; 0 ; 0", "s 1 inst 0 1 ; 0 ; ; 1", "end 1"),
      "step 0 is used where one of its hypotheses is not available")
  )

  it should "refuse a step that does not follow from its premises, naming it" in {
    UnwritableSteps.foreach { case (what, lines, why) =>
      withClue(s"$what: ") {
        handwritten(lines*) should include(why)
      }
    }
  }

  it should "write a name JSON has to escape, and read it back unchanged" in {
    // `k"\` then a newline, a tab, a carriage return and a control character: every escape the
    // writer has, in one constant's name, which the body writes and the reader has to undo.
    val name = "k\"\\\n\t\r\u0001"
    val text = garden.xeno.symbolum.checker.Parse.proof(
      Vector("y 0 o bool", "y 1 o fun 0 0", "y 2 o fun 1 0", "y 3 o fun 1 2", "t 0 b 0", "t 1 l 0 0",
        "t 2 c k%22%5C%0A%09%0D%01 1 1", "t 3 c %3D 3 -", "t 4 a 3 2", "t 5 a 4 2", "s 0 refl 2 ; ; ; 5", "end 0")
        .mkString(s"${garden.xeno.symbolum.checker.Parse.Version}\n", "\n", "\n")
    ).flatMap(Export.prepare(_, Set.empty, "escaped")).flatMap(body).fold(why => fail(why), identity)
    val parts = text.linesIterator.map(Json.parse).collect {
      case Right(Json.Value.Obj(fields)) => fields.get("str")
    }.collect { case Some(Json.Value.Obj(str)) => str.get("str") }.collect { case Some(Json.Value.Str(part)) => part }.toSet
    parts should contain(name)
  }

  "The export format's reader" should "read what the format writes and refuse what it does not, saying where" in {
    Json.parse(""" {"a": [1, -2, true, false, "x\u0041\n\"\\\/\b\f\r\t"], "b": {}, "c": []} """) shouldBe Right(
      Json.Value.Obj(Map(
        "a" -> Json.Value.Arr(Vector(Json.Value.Num(1), Json.Value.Num(-2), Json.Value.Bool(true), Json.Value.Bool(false),
          Json.Value.Str("xA\n\"\\/\b\f\r\t"))),
        "b" -> Json.Value.Obj(Map.empty),
        "c" -> Json.Value.Arr(Vector.empty)
      ))
    )
    val refused = Vector(
      "" -> "expected a value",
      """{"a":}""" -> "a value of a kind",
      """{"a" 1}""" -> "expected `:`",
      """[1 2]""" -> "expected `]`",
      """{"a":1} x""" -> "text after the record",
      "\"abc" -> "an unterminated string",
      "nul" -> "a value of a kind"
    )
    refused.foreach { case (text, why) =>
      withClue(s"`$text`: ") {
        Json.parse(text) match {
          case Left(said) => said should include(why)
          case Right(read) => fail(s"read as $read")
        }
      }
    }
  }

  it should "continue a head's export, reusing every index it already gave" in {
    // A head that wrote the name `Sym`, the level 1, the sort of that level, a record of a kind the
    // body never writes, and a line that is not an object, which are read past rather than refused.
    val head = Vector(
      """{"meta":{"format":{"version":"3.1.0"}}}""",
      """{"in":5,"str":{"pre":0,"str":"Sym"}}""",
      """{"in":6,"num":{"i":1,"pre":5}}""",
      """{"il":3,"succ":0}""",
      """{"il":4,"max":[3,3]}""",
      """{"ie":7,"sort":3}""",
      """{"ie":8,"natVal":"12"}""",
      "[]"
    )
    val seed = Export.Seed.read(head.iterator).fold(why => fail(why), identity)
    (seed.nextName, seed.levelOne, seed.nextLevel, seed.nextExpression) shouldBe ((7, Some(3), 5, 9))
    val out = new java.io.StringWriter
    prepared("EXCLUDED_MIDDLE").body(seed, out).fold(why => fail(why), identity)
    val written = out.toString.linesIterator.toVector
    written.filter(_.startsWith("{\"il\":")) shouldBe empty
    written.filter(_.contains("\"str\":\"Sym\"}")).filter(_.contains("\"pre\":0,")) shouldBe empty
    written.filter(_.contains("\"sort\":3}")) shouldBe empty
    written.flatMap(line => "\"in\":(\\d+)".r.findFirstMatchIn(line).map(_.group(1).toInt)).min shouldBe 7
    written.flatMap(line => "\"ie\":(\\d+)".r.findFirstMatchIn(line).map(_.group(1).toInt)).min shouldBe 9

    Export.Seed.read(Iterator("""{"in":1,"str":{"pre":0,"str":"a"}}""", "{")) match {
      case Left(why) => why should include("line 2 of the head's export")
      case Right(_) => fail("a malformed record was read")
    }
  }

  it should "refuse a lemma the chain does not hold, naming it" in {
    Lean.of("NO_SUCH_LEMMA") match {
      case Left(why) => why should include("no lemma called `NO_SUCH_LEMMA`")
      case Right(_) => fail("a lemma nobody proved was written")
    }
  }

  private val binary: Option[String] = sys.env.get("SYMBOLUM_LEAN").filter(_.nonEmpty)

  private lazy val toolchain: Lean.Toolchain =
    Lean.Toolchain.of(binary.get).fold(why => fail(why), identity)

  /** Each lemma's export, built once for both tests below and deleted with the JVM's temporary files. */
  private lazy val built: Map[String, Path] = {
    val root = Files.createTempDirectory("symbolum-lean-")
    root.toFile.deleteOnExit()
    Lemmas.map(name => name -> Lean.build(prepared(name), toolchain, root.resolve(name)).fold(why => fail(why), identity)).toMap
  }

  /** The names of an export by index, and its records, read back from the file. */
  private def records(file: Path): (Map[Int, String], Vector[Map[String, Json.Value]]) = {
    val all = Files.readAllLines(file).asScala.toVector.map(line => Json.parse(line).fold(why => fail(why), identity)).collect {
      case Json.Value.Obj(fields) => fields
    }
    def int(v: Option[Json.Value]): Int = v match {
      case Some(Json.Value.Num(n)) => n.toInt
      case other => fail(s"expected an index, found $other")
    }
    val names = all.filter(_.contains("in")).foldLeft(Map(0 -> "")) { (so, r) =>
      r.get("str") match {
        case Some(Json.Value.Obj(s)) =>
          val parent = so(int(s.get("pre")))
          val part = s.get("str") match { case Some(Json.Value.Str(p)) => p; case _ => fail("a name part that is not a string") }
          so.updated(int(r.get("in")), if (parent.isEmpty) part else s"$parent.$part")
        case _ => so.updated(int(r.get("in")), s"${so(int(r.get("num").collect { case Json.Value.Obj(n) => n("pre") }))}.#")
      }
    }
    (names, all)
  }

  "Lean's kernel and nanoda's" should "each accept every exported lemma, resting on Lean's three axioms and nothing else" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    Lemmas.foreach { name =>
      val verdicts = Lean.check(built(name), toolchain).fold(why => fail(why), identity)
      withClue(s"$name:\n${verdicts.map(v => s"${v.kernel}: ${v.output.take(3000)}").mkString("\n")}") {
        verdicts.map(_.kernel) shouldBe Vector("Lean", "nanoda")
        verdicts.forall(_.accepted) shouldBe true
        // nanoda already refuses any other axiom; this reads the file rather than trusting either.
        val (names, all) = records(built(name))
        val axioms = all.flatMap(_.get("axiom")).collect { case Json.Value.Obj(a) => a("name") }.collect {
          case Json.Value.Num(n) => names(n.toInt)
        }
        axioms.toSet shouldBe Lean.LeanAxioms.toSet
      }
    }
  }

  they should "both refuse an export whose root claims what another step proves" in {
    // The guard above, seen failing: the root's statement is swapped for another step's, which is
    // a well-formed theorem of the wrong statement, the one mistake a translation could make that
    // still parses. Both kernels have to refuse it, or a green run of the test above says nothing.
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    val name = "EXCLUDED_MIDDLE"
    val file = built(name)
    val (names, all) = records(file)
    val lines = Files.readAllLines(file).asScala.toVector
    def theorem(r: Map[String, Json.Value]): Option[(String, BigInt)] = r.get("thm").collect {
      case Json.Value.Obj(t) => (t("name"), t("type"))
    }.collect { case (Json.Value.Num(n), Json.Value.Num(ty)) => (names(n.toInt), ty) }
    val theorems = all.zipWithIndex.flatMap((r, i) => theorem(r).map((i, _)))
    val (rootLine, (_, rootType)) = theorems.find(_._2._1 == prepared(name).rootName).getOrElse(fail("no root in the export"))
    val (_, (_, otherType)) = theorems.find(_._2._2 != rootType).getOrElse(fail("no second statement in the export"))
    val perturbed = file.resolveSibling(s"$name-perturbed.ndjson")
    Files.write(perturbed, lines.updated(rootLine, lines(rootLine).replace(s""""type":$rootType""", s""""type":$otherType""")).asJava)
    val verdicts = Lean.check(perturbed, toolchain).fold(why => fail(why), identity)
    withClue(verdicts.map(v => s"${v.kernel}: ${v.output.take(2000)}").mkString("\n")) {
      verdicts.map(_.kernel) shouldBe Vector("Lean", "nanoda")
      verdicts.exists(_.accepted) shouldBe false
    }
  }

  /**
   * Several lemmas as one export, the way the whole library is written, at a size a test can run.
   * `NUM_SUC_INJECTIVE` and `NUM_LT_TOTAL` share the definition of `num`, so the shared steps are
   * where writing each once shows; `EXCLUDED_MIDDLE` is given a second name, which is two published
   * theorems over one step.
   */
  private lazy val several: (Export.Prepared, Vector[(String, Int)]) = {
    val chain = garden.xeno.symbolum.theories.Chain.standard
    val library = garden.xeno.symbolum.theories.Library.of(chain)
    def theorem(name: String) = library.named(name).head.theorem
    val named = Vector(
      "first.EXCLUDED_MIDDLE" -> theorem("EXCLUDED_MIDDLE"),
      "second.EXCLUDED_MIDDLE" -> theorem("EXCLUDED_MIDDLE"),
      "NUM_SUC_INJECTIVE" -> theorem("NUM_SUC_INJECTIVE"),
      "NUM_LT_TOTAL" -> theorem("NUM_LT_TOTAL")
    )
    val scratch = Files.createTempDirectory("symbolum-lean-several-")
    scratch.toFile.deleteOnExit()
    val prepared = Lean
      .named(named, chain.naturals.theory.axioms.map(garden.xeno.symbolum.checker.Read.expr).toSet, "SEVERAL", scratch)
      .fold(why => fail(why), identity)
    (prepared, named.map((n, t) => n -> garden.xeno.symbolum.kernel.Proof.steps(t)))
  }

  "Several lemmas as one export" should "publish each under its name and write a shared step once" in {
    val (prepared, steps) = several
    prepared.published.map(_._1) shouldBe steps.map(p => s"Symbolum.${p._1}")
    prepared.published.map(_._2).distinct.size shouldBe 3
    prepared.rootName shouldBe "Symbolum.NUM_LT_TOTAL"

    val text = body(prepared).fold(why => fail(why), identity)
    val stepTheorems = text.linesIterator.count(line => line.startsWith("{\"thm\"")) - steps.size
    // Fewer than the lemmas' steps added up, since the two over `num` share its definition, and at
    // least the largest of them, since all of its steps are there.
    stepTheorems should be < steps.drop(1).map(_._2).sum
    stepTheorems should be >= steps.map(_._2).max
  }

  they should "be accepted by both kernels, every name included" in {
    assume(binary.isDefined, "SYMBOLUM_LEAN names no Lean binary")
    val (prepared, _) = several
    val directory = Files.createTempDirectory("symbolum-lean-several-built-")
    directory.toFile.deleteOnExit()
    val file = Lean.build(prepared, toolchain, directory).fold(why => fail(why), identity)
    val verdicts = Lean.check(file, toolchain).fold(why => fail(why), identity)
    withClue(verdicts.map(v => s"${v.kernel}: ${v.output.take(3000)}").mkString("\n")) {
      verdicts.forall(_.accepted) shouldBe true
    }
    val (names, all) = records(file)
    val declared = all.flatMap(_.get("thm")).collect { case Json.Value.Obj(t) => t("name") }.collect {
      case Json.Value.Num(n) => names(n.toInt)
    }.toSet
    prepared.published.map(_._1).toSet.subsetOf(declared) shouldBe true
  }

  "The pipeline" should "name a Lean binary wherever it requires one" in {
    if (sys.env.get("SYMBOLUM_LEAN_REQUIRED").contains("1")) binary.isDefined shouldBe true
  }
}
