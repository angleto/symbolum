package garden.xeno.symbolum.scan

import java.nio.file.{Files, Path}
import java.util.regex.Pattern
import scala.util.matching.Regex

/**
 * A sentence of a document with the figures the code computed in it: whether the document says it,
 * and, when a person asks, the document made to say it.
 *
 * A table can be generated and a sentence cannot, so a figure inside one is held by a suite that
 * measures it and looks for the sentence with the number already there. That finds a stale figure and
 * leaves the repair to be made by hand, in every document that quotes it: a lemma added to the library
 * moves five numbers in three files. The suite already holds everything the repair needs, which is
 * the sentence, the file and the number, so the repair is made here from the same line that checks.
 * There is no second list of sentences for a command to go out of step with.
 *
 * `tools/rewrite-figures.sh` is that command. It runs the suites with [[Figures.Switch]] set.
 *
 * == What it writes, and what it will not ==
 *
 *   - Only the figures of a sentence some suite measures, and only where the document holds that
 *     sentence, word for word, once. No such sentence, or two, is refused by name, and two are
 *     refused already while the figure is right.
 *   - Nothing under [[Figures.Dated]]. A decision record and a release note say what was so on a day.
 *     A few hold a figure that something live rests on, and there the figure is the decision's: when
 *     it moves the suite stays red, so that a person reads the record.
 *   - A dated measurement quoted beside a live one is text like the rest of the sentence: in
 *     `it measures 2214 and it measured 625 then` the suite computes the first and spells the second.
 *   - Nothing where the variable `CI` is set, so that a pipeline cannot make itself green.
 *
 * What it cannot tell is whether the figure should have moved. The command prints what it changed
 * and the diff is read like any other.
 */
final class Figures private (parts: Vector[String], values: Vector[String]) {

  /** The sentence as the document should hold it. */
  val text: String = parts.zipAll(values, "", "").map((part, value) => part + value).mkString

  private def pattern(figure: String => String): Regex =
    parts.map(Figures.wrapped).zipAll(values.map(figure), "", "").map((part, value) => part + value)
      .mkString.r

  private val saying: Regex = pattern(value => s"(?<![0-9.])${Pattern.quote(value)}(?![0-9])")
  private val shape: Regex = pattern(_ => Figures.Figure)

  /** `None` when the document says it, and otherwise what is wrong and what to do about it. */
  def heldIn(path: Path, rewrite: Boolean): Option[String] = Figures.synchronized {
    val document = Files.readString(path)
    val dated = Figures.Dated.exists(path.toString.replace('\\', '/').contains)
    if (saying.findFirstIn(document).isDefined)
      // Asked while the figure is right, because on the day it moves the repair has to find it.
      Option.when(!dated && shape.findAllMatchIn(document).size > 1)(
        s"$path holds this sentence, and others that differ only in their figures, so say more of it: $text")
    else
      shape.findAllMatchIn(document).toVector match {
        case Vector(found) =>
          val moves = values.indices.toVector
            .map(index => (found.group(index + 1), values(index)))
            .filter((was, is) => was != is)
            .map((was, is) => s"$was -> $is")
            .mkString(", ")
          if (!rewrite) Some(s"$path is behind the code, $moves, in: $text; run: ${Figures.Command}")
          else if (dated)
            Some(s"$path is a dated record and is not rewritten, $moves, in: $text")
          else {
            val said = values.indices.foldRight(found.matched) { (index, sentence) =>
              val start = found.start(index + 1) - found.start
              sentence.patch(start, values(index), found.end(index + 1) - found.start(index + 1))
            }
            Files.writeString(path, document.patch(found.start, said, found.end - found.start))
            println(s"${Figures.Mark}$path: $moves, in: $text")
            None
          }
        case Vector() => Some(s"$path does not hold the sentence, whatever its figures: $text")
        case several =>
          Some(s"$path holds the sentence ${several.size} times with other figures, and which is meant is not guessed: $text")
      }
  }
}

object Figures {

  /** The command that puts every figure back in step, named by every failure it can repair. */
  val Command: String = "tools/rewrite-figures.sh"

  /** The environment variable that command sets for the suites it runs. */
  val Switch: String = "SYMBOLUM_REWRITE_FIGURES"

  /** What a line reporting a figure rewritten begins with, which the command reads. */
  val Mark: String = "figures: "

  /** The directories whose documents say what was so on a day. */
  val Dated: Vector[String] = Vector("docs/adr/", "docs/releases/")

  /** A figure as a document writes one: in digits, or a small one in a word. */
  private val Figure: String =
    """(?<![0-9.])([0-9]+(?:\.[0-9]+)?|\b(?:no|one|two|three|four|five|six|seven|eight|nine|ten)\b)(?![0-9])"""

  /** Where a line may break inside a sentence, the margin of a Scala comment included. */
  private val Gap: String = """(?:\s*\R\s*(?:\*|//)\s+|\s+)"""

  /** Literal text, whose spaces may each be a line break in the document. */
  private def wrapped(part: String): String =
    part.split("""\s+""", -1).map(word => if (word.isEmpty) "" else Pattern.quote(word)).mkString(Gap)

  def rewriting(environment: Map[String, String]): Boolean =
    environment.get(Switch).contains("1") && !environment.contains("CI")

  /** Whether this run is the command's, and so is not evidence that anything was right. */
  val Rewriting: Boolean = rewriting(sys.env)

  /** The question a suite asks, relative to the repository root. */
  def held(path: String, sentence: Figures): Option[String] =
    sentence.heldIn(Path.of(path), Rewriting)

  extension (context: StringContext) {

    /** A sentence with its figures. A value that is not a figure is text like the rest. */
    def figures(values: Any*): Figures = {
      val parts = context.parts.map(StringContext.processEscapes).toVector
      val (last, before, found) =
        values.map(_.toString).zip(parts.tail).foldLeft((parts.head, Vector.empty[String], Vector.empty[String])) {
          case ((open, done, kept), (value, next)) =>
            if (value.matches(Figure)) (next, done :+ open, kept :+ value)
            else (open + value + next, done, kept)
        }
      new Figures(before :+ last, found)
    }
  }
}
