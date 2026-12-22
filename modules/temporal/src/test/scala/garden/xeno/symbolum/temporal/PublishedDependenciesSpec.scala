package garden.xeno.symbolum.temporal

import scala.io.Source
import scala.util.Using

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * No module a consumer resolves brings Temporal with it.
 *
 * Read from what sbt resolved for each project's runtime classpath, which `build.sbt` writes to a
 * resource of this module's tests, so a dependency that arrives through another one counts.
 *
 * Seen red on 2026-12-22 with an `io.temporal` artifact added to `sat`: it named `symbolum-sat` and
 * the five published modules that reach it.
 */
class PublishedDependenciesSpec extends AnyFlatSpec with Matchers {

  private final case class Resolved(name: String, published: Boolean, modules: Vector[String]) {
    def temporal: Boolean = modules.exists(_.startsWith("io.temporal:"))
  }

  private lazy val projects: Vector[Resolved] =
    Using.resource(Source.fromResource("resolved-dependencies.txt"))(_.getLines().toVector).map { line =>
      val words = line.split(' ').toVector
      Resolved(words(0), words(1) == "published", words.drop(2))
    }

  "The published modules" should "none of them reach Temporal" in {
    projects.filter(project => project.published && project.temporal).map(_.name) shouldBe empty
  }

  it should "be the ones this reads, and Temporal be seen where it is" in {
    // What would make the test above empty: no project read as published, or a reading that sees no
    // dependency. `core` has two of its own, and this module and the distribution do reach Temporal.
    val published = projects.filter(_.published)
    published.map(_.name) should contain allOf ("symbolum", "symbolum-kernel", "symbolum-tactics", "symbolum-published")
    Vector("symbolum-core", "symbolum").foreach { name =>
      published.find(_.name == name).get.modules.exists(_.startsWith("com.github.wendykierp:JTransforms:")) shouldBe true
    }
    projects.filter(_.temporal).map(_.name).toSet shouldBe Set("symbolum-temporal", "symbolum-dist")
  }

  "The worker and the distribution" should "hold every Jackson artifact at one version, the same in both" in {
    // The versions `build.sbt` raises over the SDK's, read where they resolve: an artifact the SDK
    // starts to bring and `build.sbt` does not name would arrive at the SDK's version. Seen red on
    // 2026-12-22 with the declaration of `jackson-dataformat-toml` taken out.
    val versions = Vector("symbolum-temporal", "symbolum-dist").flatMap { name =>
      projects.find(_.name == name).get.modules.filter(_.startsWith("com.fasterxml.jackson")).map(_.split(':').last)
    }
    versions.size should be > 2
    versions.distinct.size shouldBe 1
  }
}
