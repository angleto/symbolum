package garden.xeno.symbolum.warm

import garden.xeno.symbolum.kernel.Kernel
import garden.xeno.symbolum.logic.Logic
import garden.xeno.symbolum.sat.Solver
import garden.xeno.symbolum.theories.Chain
import garden.xeno.symbolum.warm.Warm.Verdict

import org.scalatest.BeforeAndAfterAll
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import java.nio.file.{Files, Path, Paths}

import scala.util.Using

/**
 * A chain kept and edited, end to end: real sources copied aside, the real compiler, the real chain.
 *
 * The chain is built once for the suite and that is most of what it costs. The classes are the ones
 * this build made from the sources copied, so an edit is the only difference there is.
 */
class WarmSpec extends AnyFlatSpec with Matchers with BeforeAndAfterAll {

  private val checkout = Paths.get("").toAbsolutePath
  private val root = Files.createTempDirectory("symbolum-warm-spec-")

  /** Where the class of `witness` was loaded from. */
  private def home(witness: Class[?]): Path = Paths.get(witness.getProtectionDomain.getCodeSource.getLocation.toURI)

  private val built = home(Chain.getClass)

  // Where each library is, and not `java.class.path`: a forked test JVM is started on sbt's runner
  // and is handed the rest through a loader, so that property does not name Scala's library.
  private val classpath =
    Vector(classOf[Option[?]], classOf[scala.quoted.Quotes], classOf[Kernel.Thm], classOf[Logic], classOf[Solver], Chain.getClass)
      .map(home).distinct.mkString(java.io.File.pathSeparator)

  Vector("kernel", "sat", "logic", "theories").foreach { module =>
    val from = checkout.resolve(s"modules/$module/src/main")
    Using.resource(Files.walk(from))(_.forEach { path =>
      val to = root.resolve(checkout.relativize(path).toString)
      if (Files.isDirectory(path)) Files.createDirectories(to) else Files.copy(path, to)
    })
  }

  override def afterAll(): Unit = Compiler.delete(root)

  private def start(classes: Path): Warm =
    Warm.start(root, classes, classpath, Vector("-deprecation", "-feature", "-unchecked", "-Xfatal-warnings"))

  private lazy val warm = start(built)

  private def development(name: String): Path =
    root.resolve(s"modules/theories/src/main/scala/garden/xeno/symbolum/theories/$name.scala")

  /** What a check says with `file` edited by `edit`, the file put back afterwards. */
  private def after(file: Path, all: Boolean = false)(edit: String => String): Verdict = {
    // Read before the edit, so the chain is built from the file as it was.
    warm
    val text = Files.readString(file)
    edit(text) should not be text
    Files.writeString(file, edit(text))
    try warm.check(all)
    finally Files.writeString(file, text)
  }

  private def ran(times: Warm.Times): Vector[String] = times.ran.map(_._1.shown)

  "A kept chain" should "say that nothing was run when nothing was edited" in {
    warm.check(all = false) shouldBe a[Verdict.Refused]
  }

  it should "not start on classes that do not hold the chain, where every check would pass unrun" in {
    val empty = Files.createDirectory(root.resolve("no-classes"))
    the[IllegalArgumentException] thrownBy start(empty) should have message
      "requirement failed: the classes the chain is to be built from do not hold garden.xeno.symbolum.theories.Chain"
  }

  it should "run an edited development alone, and keep everything before it" in {
    // A line on top moves every line number, so the classes differ and the proofs do not.
    after(development("Terras"))("// edited\n" + _) match {
      case Verdict.Builds(times, unrun) =>
        ran(times) shouldBe Vector("Complex > Terras")
        times.reused should be > 40
        unrun.map(_.shown) should contain allOf ("Complex > RuleFamily", "Complex", "Decision")
      case other => fail(other.shown)
    }
  }

  it should "run everything after the edited development too when the whole chain is asked for" in {
    after(development("Terras"), all = true)("// edited\n" + _) match {
      case Verdict.Builds(times, unrun) =>
        ran(times) should contain allOf ("Complex > Terras", "Complex", "Decision")
        unrun shouldBe empty
      case other => fail(other.shown)
    }
  }

  private val step = "goal <- prop(s\"Sum (\\\\n:num. ${sign(s\"NUM_MOD ($It n $J) 2 = 1\")})"

  it should "say where a step broken by the edit is, as the suite says it" in {
    after(development("Terras"))(_.replace(step, step.replace("s\"Sum", "s\"x + y = y + x /\\\\ Sum"))) match {
      case Verdict.Fails(_, reason) =>
        reason should startWith("in theory Complex: in theory Terras: in lemma TERRAS_BALANCED: reading \"x + y = y + x")
      case other => fail(other.shown)
    }
  }

  it should "run every development a helper reaches when the helper is what was edited" in {
    after(development("ComplexKit"))("// edited\n" + _) match {
      case Verdict.Builds(times, _) =>
        ran(times) should contain allOf ("Complex > Fundamental", "Complex > Terras", "Complex > GilbreathZones")
        ran(times) should not contain "Circle"
      case other => fail(other.shown)
    }
  }

  it should "fail on an exception thrown while proving, with where it was thrown" in {
    val thrown = step.replace("prop(", "prop((sys.error(\"thrown while proving\"): String) + ")
    after(development("Terras"))(_.replace(step, thrown)) match {
      case Verdict.Fails(_, reason) =>
        reason should include("thrown while proving")
        reason should include("Terras.scala:")
      case other => fail(other.shown)
    }
  }

  it should "fail, and send the reader to the suite, where a file not edited no longer fits the edited one" in {
    // Only the edited file is compiled, so its callers still ask for the name it had.
    after(development("ComplexKit"))(_.replaceAll("\\bfact\\(", "factNamed(")) match {
      case Verdict.Fails(_, reason) =>
        reason should include("NoSuchMethodError")
        reason should include("run the suite")
      case other => fail(other.shown)
    }
  }

  it should "refuse an edit no development runs, rather than pass it" in {
    after(development("Lemmas"))("// edited\n" + _) match {
      case Verdict.Refused(why) => why should include("no development of the chain runs Lemmas")
      case other                => fail(other.shown)
    }
  }

  it should "give the compiler's refusal with its line" in {
    after(development("Circle"))(_ + "\nprivate object Wrong { val x: Int = \"a\" }\n") match {
      case Verdict.DoesNotCompile(problems) => problems.mkString should include regex "Circle.scala:[0-9]+: "
      case other                            => fail(other.shown)
    }
  }

  it should "refuse an edit below the developments rather than answer for classes it did not load" in {
    val parser = root.resolve("modules/logic/src/main/scala/garden/xeno/symbolum/logic/Parser.scala")
    after(parser)("// edited\n" + _) match {
      case Verdict.Refused(why) => why should include("Parser.scala")
      case other                => fail(other.shown)
    }
  }
}
