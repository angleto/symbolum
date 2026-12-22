package garden.xeno.symbolum.temporal

import java.nio.file.Files
import java.util.concurrent.{Callable, Executors}

import scala.jdk.CollectionConverters.*

import com.fasterxml.jackson.databind.{JsonNode, ObjectMapper}
import org.scalatest.BeforeAndAfterAll
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import garden.xeno.symbolum.kernel.Build
import garden.xeno.symbolum.published
import garden.xeno.symbolum.tactics.{Ask, Cost}

/**
 * What comes back over the task queue is what `Ask` and `Check` answer in this JVM.
 *
 * The standard chain, Temporal's own test server in this process, and requests and results read as
 * JSON. The two sides share the chain and nothing after it: the expected page is `Ask.of`, the
 * expected outcome and names are read off a report made here, and the expected document report is
 * what the command prints for a file.
 */
class AnswersSpec extends AnyFlatSpec with Matchers with BeforeAndAfterAll {

  private val json = new ObjectMapper
  private lazy val bench = new Bench
  private lazy val serving = bench.serve(4)(Prover.standard())

  override def beforeAll(): Unit = { serving; () }
  override def afterAll(): Unit = { serving.drain(java.time.Duration.ofSeconds(5)); bench.close() }

  /** A claim for each procedure and each outcome, the last three being the ones with no report. */
  private val corpus: Vector[String] = Vector(
    "!x:real. x + 0 = x",
    "!x:real. (x + 1) * (x + 1) = x * x + 2 * x + 1",
    "!x:real y:real. x < y ==> x + 1 < y + 1",
    "!x:real. !y:real. x * x + y * y >= 2 * (x * y)",
    "!x:real. !y:real. (x * y) / y = x",
    "!x:num. !y:num. NUM_ADD x y = NUM_ADD y x",
    "!x:num. NUM_LE 0 x",
    "!p:bool. !q:bool. ((p ==> q) ==> p) ==> p",
    "!p:bool. !q:bool. p ==> q \\/ p",
    "12 * 12 = (144:real)",
    "!x:real. ?y:real. x < y",
    "?y:real. !x:real. x < y",
    "!x:real. x * x = x",
    "!x:num. x * x = x",
    "!x:real. 0 <= x ==> ?y:real. y * y = x",
    "!budget:real. 0 < budget ==> budget < 2 * budget",
    "!n:num. n - 0 = n",
    "nonsense here",
    ""
  )

  private def texts(node: JsonNode): Vector[String] = node.elements.asScala.map(_.asText).toVector

  /** Compares one answer on the wire with `Ask`'s, and gives back the outcome it held. */
  private def compared(claim: String, answer: JsonNode): String = withClue(s"$claim\n$answer\n") {
    answer.get("claim").asText shouldBe claim
    answer.get("page").asText shouldBe Ask.of(claim)
    val outcome = answer.get("outcome").asText
    Ask.standard.of(claim) match {
      case Left(_) =>
        outcome shouldBe "unreadable"
        answer.get("statement").isNull shouldBe true
        texts(answer.get("restsOn")) shouldBe empty
      case Right(report) =>
        // The first line of Ask's page is the outcome and the statement, and nothing else is.
        Ask.of(claim).linesIterator.next() shouldBe s"${outcome.capitalize}: ${answer.get("statement").asText}"
        outcome shouldBe report.outcome.toString.toLowerCase
        answer.get("inferences").asInt shouldBe report.inferences
        texts(answer.get("restsOn")) shouldBe report.reach.fold(Vector.empty)(_.facts)
        texts(answer.get("assumed")) shouldBe report.reach.fold(Vector.empty)(_.domain)
        texts(answer.get("foundational")) shouldBe report.reach.fold(Vector.empty)(_.foundational)
        texts(answer.get("conditions")).map(condition => s"  charges: $condition") shouldBe
          Ask.of(claim).linesIterator.filter(_.startsWith("  charges: ")).toVector
    }
    outcome
  }

  "Claims put through the task queue" should "come back as `Ask` answers them, in the order asked" in {
    val result = bench.ask(corpus).fold(failure => fail(failure), identity)
    val answers = result.get("answers").elements.asScala.toVector
    answers.size shouldBe corpus.size
    val outcomes = corpus.zip(answers).map(compared(_, _))
    // Every outcome but `refused` is in the corpus, or the comparison above is about fewer
    // procedures than it says. No text was found that reads and is then refused.
    outcomes.toSet shouldBe Answers.Outcomes.toSet - "refused"
    // And the names are not empty lists on both sides.
    texts(answers.head.get("restsOn")) should not be empty
    texts(answers(4).get("conditions")) should not be empty
  }

  it should "answer the same when four requests run at once" in {
    val pool = Executors.newFixedThreadPool(4)
    try {
      val asked = (0 until 4).toVector.map(turn => corpus.drop(turn) ++ corpus.take(turn))
      val results = pool.invokeAll(asked.map(claims => (() => bench.ask(claims)): Callable[Either[Throwable, JsonNode]]).asJava)
        .asScala.toVector.map(_.get.fold(failure => fail(failure), identity))
      asked.zip(results).foreach { case (claims, result) =>
        claims.zip(result.get("answers").elements.asScala.toVector).foreach { case (claim, answer) =>
          answer.get("page").asText shouldBe Ask.of(claim)
        }
      }
    } finally pool.shutdownNow()
  }

  it should "name the build that answered" in {
    val build = bench.ask(Vector("!x:real. x + 0 = x")).fold(failure => fail(failure), identity).get("build")
    val kernel = Build.modules().toOption.get.find(_.module == "kernel").get
    Option(build.get("commit")).filterNot(_.isNull).map(_.asText) shouldBe kernel.commit
    build.get("version").asText shouldBe kernel.version
    texts(build.get("obstacles")) shouldBe Build.reproducibleCommit().left.getOrElse(Vector.empty)
    build.get("jvm").asText should include(System.getProperty("java.runtime.version"))
  }

  /** The report the command prints for a file `name.sym` holding `text`, with `beside` next to it. */
  private def commanded(name: String, text: String, beside: Map[String, String]): (Int, JsonNode, Vector[String]) = {
    val directory = Files.createTempDirectory("symbolum-temporal")
    try {
      (beside + (name -> text)).foreach { case (each, body) => Files.writeString(directory.resolve(s"$each.sym"), body) }
      val outcome = published.Check.run(Vector("--json", directory.resolve(s"$name.sym").toString))
      (outcome.status, json.readTree(outcome.out.head).get("report"), outcome.err)
    } finally {
      Files.list(directory).iterator.asScala.toVector.foreach(Files.delete)
      Files.delete(directory)
    }
  }

  private val document = "import Doubling\nimport Beside\n\ntheorem AGAIN : !x:real. x + 0 = x by ring\n"
  private val beside = "theorem ASIDE : !x:real. x * 1 = x by ring\n"

  "A document put through the task queue" should "come back with the report `Check --json` prints" in {
    val answer = bench.check("Asked", document, Map("Beside" -> beside)).fold(failure => fail(failure), identity)
    val (status, report, _) = commanded("Asked", document, Map("Beside" -> beside))
    withClue(answer.get("page").asText) {
      status shouldBe 0
      answer.get("ok").asBoolean shouldBe true
    }
    answer.get("report") shouldBe report
    report.get("declarations").size shouldBe 1
  }

  it should "come back as a report where a step fails and an import names nothing" in {
    val wrong = "import Nowhere\n\ntheorem WRONG : !x:real. x + 1 = x by ring\n"
    val answer = bench.check("Asked", wrong, Map.empty).fold(failure => fail(failure), identity)
    val (status, report, _) = commanded("Asked", wrong, Map.empty)
    status shouldBe 1
    answer.get("ok").asBoolean shouldBe false
    answer.get("report") shouldBe report
    report.get("imports").size shouldBe 1
    report.get("declarations").get(0).get("problems").size should be > 0
  }

  it should "say which document beside it was not read" in {
    val taken = Map("Doubling" -> beside, "Beside" -> beside)
    val answer = bench.check("Asked", document, taken).fold(failure => fail(failure), identity)
    texts(answer.get("hidden")) shouldBe Vector("Doubling")
    commanded("Asked", document, taken)._3.size shouldBe 1
  }

  "A search" should "run to its answer on a thread that is interrupted, which is why nothing here cancels one" in {
    // The day a procedure starts to look at an interruption this fails, and what `Pulses`, the
    // reference and the decision record say about a search that outlives its limit is then false.
    val claim = "!x:real. !y:real. x * x + y * y >= 2 * (x * y)"
    val expected = Ask.of(claim)
    Thread.currentThread.interrupt()
    val found = Ask.of(claim)
    Thread.interrupted() shouldBe true
    found shouldBe expected
  }
}
