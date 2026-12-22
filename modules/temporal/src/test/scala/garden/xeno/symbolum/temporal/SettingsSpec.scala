package garden.xeno.symbolum.temporal

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/** The worker's configuration: no destination it was not given, and every fault at once. */
class SettingsSpec extends AnyFlatSpec with Matchers {

  private val local = Vector("--target", "127.0.0.1:7233", "--namespace", "proofs", "--task-queue", "symbolum")
  private val remote = local.updated(1, "temporal.example:7233")

  private def faults(arguments: Vector[String], environment: Map[String, String] = Map.empty): Vector[String] =
    Settings.read(arguments, environment).fold(identity, settings => fail(s"accepted: $settings"))

  "The settings" should "take the destination from the command line" in {
    val settings = Settings.read(local, Map.empty).fold(found => fail(found.mkString("\n")), identity)
    settings.target shouldBe "127.0.0.1:7233"
    settings.namespace shouldBe "proofs"
    settings.queue shouldBe "symbolum"
    settings.encrypted shouldBe false
    settings.connection.getTarget shouldBe "127.0.0.1:7233"
  }

  it should "have no destination of their own, and name every flag that is missing" in {
    faults(Vector.empty).size shouldBe 3
    // Not from the environment either: a shell set up for one server must not decide this one's.
    faults(Vector.empty, Map("TEMPORAL_ADDRESS" -> "prod.example:7233", "TEMPORAL_NAMESPACE" -> "prod")).size shouldBe 3
    val settings = Settings.read(local, Map("TEMPORAL_ADDRESS" -> "prod.example:7233")).toOption.get
    settings.connection.getTarget shouldBe "127.0.0.1:7233"
  }

  it should "refuse what is not an address, a word it does not know, a flag twice and a flag with no value" in {
    Vector("host", "host:", ":7233", "host:port", "host:0", "host:70000").foreach { target =>
      withClue(target) { faults(local.updated(1, target)).mkString should include("HOST:PORT") }
    }
    faults(local :+ "--verbose") shouldBe Vector("unknown argument: --verbose")
    faults(local ++ Vector("--namespace", "other")) shouldBe Vector("--namespace is given twice")
    faults(local.dropRight(1)).mkString("\n") should include("--task-queue has no value")
  }

  it should "leave this machine unencrypted only when told to" in {
    faults(remote).mkString should include(Settings.Plaintext)
    Settings.read(remote :+ Settings.Plaintext, Map.empty).map(_.encrypted) shouldBe Right(false)
    Settings.read(remote, Map("TEMPORAL_TLS" -> "true")).map(_.encrypted) shouldBe Right(true)
    // A key turns encryption on by itself, and nothing beside it turns it off again.
    Settings.read(remote, Map("TEMPORAL_API_KEY" -> "k")).map(_.encrypted) shouldBe Right(true)
    val key = Map("TEMPORAL_API_KEY" -> "not-to-be-printed")
    Settings.read(remote :+ Settings.Plaintext, key + ("TEMPORAL_TLS" -> "false")).map(_.encrypted) shouldBe Right(true)
    faults(remote :+ "--verbose", key).mkString should not include "not-to-be-printed"
  }

  it should "refuse a server nobody verifies and a certificate that is not there, in one answer" in {
    val found = faults(
      remote :+ "--verbose",
      Map("TEMPORAL_TLS_DISABLE_HOST_VERIFICATION" -> "true", "TEMPORAL_TLS_CLIENT_CERT_PATH" -> "/nowhere/client.pem")
    )
    found.exists(_.contains("unknown argument")) shouldBe true
    found.exists(_.contains("any server could answer")) shouldBe true
    found.exists(_.contains("/nowhere/client.pem")) shouldBe true
  }
}
