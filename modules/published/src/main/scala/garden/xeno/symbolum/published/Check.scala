package garden.xeno.symbolum.published

import java.nio.file.Path

import garden.xeno.symbolum.tactics.Elaborate

/**
 * Check proof documents from the command line:
 * `tools/sbt "published/runMain garden.xeno.symbolum.published.Check [--json] FILE..."`.
 *
 * Everything it does is `garden.xeno.symbolum.tactics.Check.run`, which says what it prints and
 * which status it exits with. What this adds is the published documents, so a document anywhere may
 * `import Parity` and cite what the repository publishes; that is why the command lives in this
 * module, the lowest one that can read them.
 */
object Check {

  /**
   * What the command prints and the status it exits with, without the process: what `main` does.
   * `from` is the directory a relative path is read from, for a caller that asks on behalf of
   * another process.
   */
  def run(arguments: Vector[String], from: Path = Path.of("")): garden.xeno.symbolum.tactics.Check.Outcome =
    garden.xeno.symbolum.tactics.Check.run(arguments, Elaborate.standard, Published.source, from)

  /**
   * One document checked as the command checks a file, given as texts: its own, and the ones beside
   * it by name.
   */
  def document(name: String, text: String, beside: Map[String, String]): garden.xeno.symbolum.tactics.Check.Read =
    garden.xeno.symbolum.tactics.Check.document(Elaborate.standard, name, text, Published.source, beside.get)

  def main(arguments: Array[String]): Unit = {
    val outcome = run(arguments.toVector)
    outcome.out.foreach(println)
    outcome.err.foreach(System.err.println)
    sys.exit(outcome.status)
  }
}
