package garden.xeno.symbolum.temporal

import scala.annotation.tailrec
import scala.jdk.CollectionConverters.*
import scala.util.Try

import io.temporal.envconfig.{ClientConfigProfile, LoadClientConfigProfileOptions}
import io.temporal.serviceclient.WorkflowServiceStubsOptions

/** Where the worker takes its work from, and the connection it is reached over. */
final case class Settings(target: String, namespace: String, queue: String, encrypted: Boolean, connection: WorkflowServiceStubsOptions)

/**
 * The worker's configuration, read once and refused whole.
 *
 * '''The destination comes from the command line and nowhere else.''' The three flags have no
 * default, `TEMPORAL_ADDRESS` and `TEMPORAL_NAMESPACE` are not read, and neither is the profile file
 * Temporal's own tools share, so a worker cannot reach a server nobody named when starting it.
 *
 * '''Credentials come from the environment and nowhere else''', under the names Temporal's tools
 * use: `TEMPORAL_API_KEY`, `TEMPORAL_TLS` and the `TEMPORAL_TLS_*` paths and data. They are read by
 * Temporal's `temporal-envconfig`, so the names and their meaning are not written a second time here.
 *
 * What the checks do not cover: that the server is the intended one, beyond its certificate, and
 * who else may put work on the queue, which is the server's to decide.
 */
object Settings {

  /** The one switch: speak to a server that is not this machine without encryption. */
  val Plaintext: String = "--plaintext"

  private val Valued: Vector[String] = Vector("--target", "--namespace", "--task-queue")

  val Usage: String =
    s"usage: symbolum-worker --target HOST:PORT --namespace NAME --task-queue NAME [$Plaintext]"

  private val Destination: Set[String] = Set("TEMPORAL_ADDRESS", "TEMPORAL_NAMESPACE")
  private val Unverified: String = "TEMPORAL_TLS_DISABLE_HOST_VERIFICATION"
  private val ThisMachine: Set[String] = Set("localhost", "127.0.0.1", "[::1]")

  /** The settings, or every fault found in the arguments and the environment. */
  def read(arguments: Vector[String], environment: Map[String, String]): Either[Vector[String], Settings] = {
    val (values, plaintext, unknown) = parsed(arguments)
    val missing = Valued.filterNot(flag => values.get(flag).exists(_.trim.nonEmpty)).map(flag => s"$flag is required and has no default")
    val target = values.getOrElse("--target", "")
    val host = target.take(target.lastIndexOf(':'))
    val shape = Option.when(target.nonEmpty && !(host.nonEmpty && target.drop(host.length + 1).toIntOption.exists(port => port > 0 && port < 65536)))(
      s"--target is '$target', and it has to be HOST:PORT")
    val connection = Try(connecting(target, values.getOrElse("--namespace", ""), environment)).toEither
      .left.map(error => s"the connection's credentials cannot be used: ${Option(error.getCause).getOrElse(error).toString}")
    // An API key encrypts by itself, and `TEMPORAL_TLS=false` beside one does not undo it: that is the
    // SDK's reading of the pair, which `SettingsSpec` holds, so a key never travels in the clear.
    val encrypted = connection.exists(options => Option(options.getSslContext).isDefined || options.getEnableHttps)
    val away = host.nonEmpty && !ThisMachine.contains(host)
    val exposed = Option.when(away && connection.isRight && !encrypted && !plaintext)(
      s"$host is not this machine and the connection is not encrypted: set TEMPORAL_TLS=true or a certificate, or pass $Plaintext")
    val unverified = Option.when(away && environment.get(Unverified).exists(_.equalsIgnoreCase("true")))(
      s"$Unverified is set, so any server could answer for $host")
    val faults = unknown ++ missing ++ shape ++ connection.left.toOption ++ exposed ++ unverified
    connection match {
      case Right(options) if faults.isEmpty =>
        Right(Settings(target, values("--namespace"), values("--task-queue"), encrypted, options))
      case _ => Left(faults)
    }
  }

  private def connecting(target: String, namespace: String, environment: Map[String, String]): WorkflowServiceStubsOptions =
    ClientConfigProfile
      .load(
        LoadClientConfigProfileOptions.newBuilder()
          .setDisableFile(true)
          .setEnvOverrides(environment.removedAll(Destination).asJava)
          .build()
      )
      .toBuilder.setAddress(target).setNamespace(namespace).build()
      .toWorkflowServiceStubsOptions

  /** The flags with a value, whether [[Plaintext]] was given, and a fault for each word that is neither. */
  private def parsed(arguments: Vector[String]): (Map[String, String], Boolean, Vector[String]) = {
    @tailrec
    def go(left: List[String], values: Map[String, String], plaintext: Boolean, faults: Vector[String]): (Map[String, String], Boolean, Vector[String]) =
      left match {
        case Nil => (values, plaintext, faults)
        case Plaintext :: rest => go(rest, values, true, faults)
        case flag :: rest if Valued.contains(flag) && values.contains(flag) =>
          go(rest.drop(1), values, plaintext, faults :+ s"$flag is given twice")
        case flag :: value :: rest if Valued.contains(flag) && !value.startsWith("--") =>
          go(rest, values + (flag -> value), plaintext, faults)
        case flag :: rest if Valued.contains(flag) => go(rest, values, plaintext, faults :+ s"$flag has no value")
        case other :: rest => go(rest, values, plaintext, faults :+ s"unknown argument: $other")
      }
    go(arguments.toList, Map.empty, false, Vector.empty)
  }
}
