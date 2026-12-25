package garden.xeno.symbolum.published

import java.nio.file.{Files, Path}
import scala.jdk.CollectionConverters.*

/**
 * Documents that between them make the checker print every kind of thing it prints: a price, a
 * refusal with a counterexample, an incomplete proof, a syntax error, a domain with its axioms and
 * its model, imports that resolve, one that does not, and the notice on the error stream about a
 * file a published document hides.
 */
object Samples {

  val Local: String =
    """define TWICE_N := \n:num. n + n
      |theorem TWICE_N_ZERO : TWICE_N 0 = 0
      |proof
      |  rewrite TWICE_N
      |  by arith
      |qed
      |""".stripMargin

  val Texts: Vector[(String, String)] = Vector(
    "Local" -> Local,
    "Proved" ->
      """theorem LEMMA : !x:real. x + 0 = x by ring
        |theorem USES : !x:real. x + 0 = x
        |proof
        |  fix x
        |  by exact LEMMA
        |qed
        |theorem ORDER : !x:real. !y:real. x < y ==> x <= y
        |proof
        |  fix x y
        |  assume h
        |  by linarith
        |qed
        |""".stripMargin,
    "Refused" ->
      """theorem WRONG : !x:real. x = x + 1
        |proof
        |  fix x
        |  by ring
        |qed
        |theorem UNREADABLE : !x:real. NOWHERE x by ring
        |""".stripMargin,
    "Incomplete" ->
      """theorem HALF : !x:real. x * x * x = x
        |proof
        |  fix x
        |  have step : x * x = x by ring
        |  by auto from step
        |qed
        |theorem STILL_CHECKED : !x:real. x + 0 = x by ring
        |nonsense
        |""".stripMargin,
    "Importing" ->
      """import Local
        |import Parity
        |theorem LOCALLY : TWICE_N 0 = 0 by exact TWICE_N_ZERO
        |theorem PUBLISHED : DOUBLE (SUC 0) = SUC (SUC (DOUBLE 0)) by exact DOUBLE_SUC
        |""".stripMargin,
    // Read by nobody: the published document of its name hides it, and the checker says so.
    "Parity" -> "theorem HIDDEN : F by auto\n",
    "Unresolved" -> "import Nowhere\ntheorem ALONE : T by auto\n",
    "Gate" ->
      """type change
        |constant Ships : change -> bool
        |constant IsRevert : change -> bool
        |axiom ARevertShips : !r:change. IsRevert r ==> Ships r
        |axiom NobodySpends : !r:change. Ships r ==> Ships r
        |theorem SHIPS_IF_REVERT : !r:change. IsRevert r ==> Ships r by auto from ARevertShips
        |""".stripMargin
  )

  /** `body` given a directory holding every one of [[Texts]], which is deleted afterwards. */
  def within[A](body: Path => A): A = {
    val directory = Files.createTempDirectory("samples-")
    try {
      Texts.foreach { case (name, text) => write(directory, name, text) }
      body(directory)
    } finally {
      scala.util.Using.resource(Files.list(directory))(_.iterator.asScala.toVector).foreach(Files.delete)
      Files.delete(directory)
    }
  }

  def write(directory: Path, name: String, text: String): Path =
    Files.writeString(directory.resolve(s"$name.sym"), text)
}
