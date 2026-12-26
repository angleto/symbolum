package garden.xeno.symbolum.tactics

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path, Paths}

import garden.xeno.symbolum.logic.Depth

/**
 * What the checker command does: `published/runMain garden.xeno.symbolum.published.Check FILE...`.
 *
 * The command's entry point is in the publication module and not here, because an `import` may name
 * a published document and only a module above that one can read them; this object is everything
 * else, so it is tested where the elaborator is. `run` takes the published documents as a function.
 *
 * Each file is checked against the standard chain, which is built once, and against the documents it
 * imports. An import naming a published document reads that one; any other is read from the file's
 * own directory: `import Doubling` is `Doubling.sym` beside it. A file beside it with a published
 * name is not read, and the command says so on the error stream rather than choosing silently. Its
 * report is printed: every declaration with its status, every problem with its line, the refusal,
 * what to try and the goal at that point. `--json` prints the same report as one JSON object per
 * file, which is the form a program driving the checker reads instead of parsing the prose.
 *
 * An imported document is checked, and is not printed: a problem in it is reported on the import
 * line of the file that was asked about, as an import problem, and the file to check next is the
 * one that line names.
 *
 * The exit status is 0 when every declaration of every file is proved or defined, nothing failed to
 * read and every import resolved to a document that checks, and 1 otherwise, so a script can tell a
 * document that checks from one that does not without reading either form.
 */
object Check {

  /** What one invocation prints on each stream, and the status it exits with. */
  final case class Outcome(status: Int, out: Vector[String], err: Vector[String])

  /**
   * One document checked: its report, and the documents beside it that were not read because a
   * published one has their name.
   */
  final case class Read(report: Elaborate.Report, hidden: Vector[String])

  /**
   * The document `name`, whose text is `text`, checked with its imports: a published document of
   * the name asked for is read first, and otherwise the one `beside` answers. What the command does
   * for each file, without the files, for a caller whose documents are not on a disk.
   */
  def document(
    elaborate: Elaborate,
    name: String,
    text: String,
    published: String => Option[String],
    beside: String => Option[String]
  ): Read = Depth.within {
    val workspace = new Workspace(elaborate, asked =>
      if (asked == name) Some(text) else published(asked).orElse(beside(asked)))
    val done = workspace.check(Vector(name))
    Read(
      done.find(name).map(_.report).getOrElse(Elaborate.Report(Vector.empty, Vector.empty)),
      done.done.map(_.name).filter(other => other != name && published(other).isDefined && beside(other).isDefined)
    )
  }

  /**
   * The invocation without the process around it, so what it prints and the status it chooses are
   * asserted rather than read off a terminal. `elaborate` is by name: a usage error or a missing
   * file is answered without building the chain. `published` answers the text of a published
   * document by name, and nothing for any other name. `from` is the directory a relative path is
   * read from, this process's own unless a caller asks on behalf of a command run somewhere else;
   * what is printed names each file as the arguments do, whatever directory that is.
   *
   * All of it, the chain included, on a thread with the stack [[Depth]] states, so that how deep a
   * document may go is the same whoever asks and whatever was checked before.
   */
  def run(
    arguments: Vector[String],
    elaborate: => Elaborate,
    published: String => Option[String] = _ => None,
    from: Path = Paths.get("")
  ): Outcome = Depth.within {
    val (flags, paths) = arguments.partition(_.startsWith("--"))
    val unknown = flags.filterNot(_ == "--json")
    val missing = paths.filterNot(path => Files.isRegularFile(from.resolve(path)))
    if (unknown.nonEmpty || paths.isEmpty)
      Outcome(2, Vector.empty,
        "usage: Check [--json] FILE..." +: (if (unknown.nonEmpty) Vector(s"unknown flag: ${unknown.mkString(" ")}") else Vector.empty))
    else if (missing.nonEmpty) Outcome(2, Vector.empty, Vector(s"no such file: ${missing.mkString(", ")}"))
    else {
      val json = flags.contains("--json")
      val checker = elaborate
      val checked = paths.map { path =>
        val file = from.resolve(path).toAbsolutePath
        val name = file.getFileName.toString.stripSuffix(".sym")
        val beside = Workspace.directory(checker, file.getParent)
        val read = document(checker, name, new String(Files.readAllBytes(file), StandardCharsets.UTF_8), published, beside.source)
        (path, read.report, read.hidden.map(other =>
          s"$path: $other.sym beside it is not read, because $other is a published document and the import reads that one"))
      }
      val printed = checked.flatMap { case (path, report, _) =>
        if (json) Vector(s"""{"file":"${path.replace("\\", "\\\\").replace("\"", "\\\"")}","report":${report.json}}""")
        else Vector(s"== $path", report.render)
      }
      Outcome(if (checked.forall(_._2.ok)) 0 else 1, printed, checked.flatMap(_._3))
    }
  }
}
