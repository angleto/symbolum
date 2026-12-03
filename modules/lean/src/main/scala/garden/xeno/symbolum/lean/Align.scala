package garden.xeno.symbolum.lean

import garden.xeno.symbolum.checker.Read
import garden.xeno.symbolum.kernel.Kernel
import garden.xeno.symbolum.theories.{Chain, Library}

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

/**
 * Symbolum's `num` read as Lean's `Nat`, and with Mathlib its `real` read as `ℝ`.
 *
 * An export checked by two kernels says that Symbolum's constants satisfy what Symbolum proved of
 * them, under Symbolum's names. It does not say that `NUM_ADD` is the addition a Lean user means.
 * The alignments are Lean proofs that it is: `AlignNat.lean` builds a bijection between `Nat` and
 * `SymT.num` out of Symbolum's Peano facts and carries `+`, `*` and `<` across it, and
 * `AlignReal.lean` makes `SymT.real` a conditionally complete linearly ordered field out of the
 * sixteen laws and takes Mathlib's unique isomorphism with `ℝ`. Each then reads a few of Symbolum's
 * theorems as theorems about `Nat` and `ℝ`.
 *
 * Neither file reasons about how Symbolum built the type: what is used is what Symbolum proved, as
 * the export carries it, so an alignment rests on the export and on Lean's library and on nothing
 * Symbolum says about itself. The lemmas exported are the ones the Lean files name, read from them
 * rather than listed here, so the files and the export cannot disagree about which lemmas are used.
 *
 * The export has to be a module before a Lean file can import it, and no tool of the toolchain makes
 * one: `Import.lean` reads it with the toolchain's own reader and adds every declaration through
 * `addDecl`, which is Lean's kernel a third time. That is where the time goes: measured on
 * 2026-12-03, the export the real alignment needs is 148 971 declarations and took 16.5 minutes to
 * import, against 25 seconds for the natural numbers alone.
 *
 * An alignment is accepted when every file compiles and every `#print axioms` it ends with names
 * Lean's three axioms and nothing else, `sorryAx` included; a file printing no such line is refused,
 * since then nothing was asked.
 */
object Align {

  /** The Lean sources, in the order they are compiled. */
  val Natural: String = "AlignNat"
  val Real: String = "AlignReal"

  /** A resource next to this class, as text. */
  def resource(name: String): String = {
    val stream = Option(getClass.getResourceAsStream(name))
      .getOrElse(throw new IllegalStateException(s"$name is not on the classpath"))
    try new String(stream.readAllBytes(), StandardCharsets.UTF_8)
    finally stream.close()
  }

  private val Lemma = """\bSymbolum\.([A-Z][A-Z0-9_]*)\b""".r

  /** The library lemmas a Lean source names, as `Symbolum.<lemma>`, in order of first mention. */
  def lemmas(source: String): Vector[String] =
    Lemma.findAllMatchIn(source).map(_.group(1)).toVector.distinct

  private val Axioms = """'([^']+)' depends on axioms: \[([^\]]*)\]""".r
  private val NoAxioms = """'([^']+)' does not depend on any axioms""".r

  /**
   * What a compilation's `#print axioms` lines say, each theorem with the axioms it rests on, or why
   * the output is not an accepted alignment: an error, an axiom Lean's library does not rest on, or
   * no such line at all.
   */
  def axioms(output: String): Either[String, Vector[(String, Vector[String])]] = {
    val printed =
      Axioms.findAllMatchIn(output).map(m => m.group(1) -> m.group(2).split(",").map(_.trim).filter(_.nonEmpty).toVector) ++
        NoAxioms.findAllMatchIn(output).map(m => m.group(1) -> Vector.empty[String])
    val read = printed.toVector
    val foreign = read.flatMap { case (name, used) => used.filterNot(Lean.LeanAxioms.contains).map(a => s"`$name` rests on `$a`") }
    if (output.linesIterator.exists(_.contains(": error"))) Left(s"Lean reported an error:\n${output.take(8000)}")
    else if (read.isEmpty) Left("no `#print axioms` line was printed, so nothing was asked")
    else if (foreign.nonEmpty) Left(foreign.mkString("; "))
    else Right(read)
  }

  /** What an alignment run produced: each source with the theorems it checked and their axioms. */
  final case class Aligned(directory: Path, sources: Vector[(String, Vector[(String, Vector[String])])])

  /** Each lemma the sources name, with its theorem, or the first name that is not one lemma. */
  def theorems(texts: Vector[String], library: Library): Either[String, Vector[(String, Kernel.Thm)]] =
    texts.flatMap(lemmas).distinct.foldLeft[Either[String, Vector[(String, Kernel.Thm)]]](Right(Vector.empty)) {
      (acc, name) =>
        acc.flatMap { found =>
          library.named(name) match {
            case Vector(entry) => Right(found :+ (name -> entry.theorem))
            case Vector() => Left(s"the alignment names `$name`, which the library does not hold")
            case several => Left(s"the alignment names `$name`, which is ${several.size} lemmas")
          }
        }
    }

  /** The `LEAN_PATH` of a directory holding the export's modules, before the toolchain's library. */
  def searchPath(directory: Path, toolchain: Lean.Toolchain): String =
    s"${directory.toAbsolutePath}${java.io.File.pathSeparator}${toolchain.lib}"

  /**
   * The `LEAN_PATH` a Lake project gives its own files, which is where its Mathlib is found, or why
   * the project holds no built Mathlib.
   */
  def lakePath(project: Path, toolchain: Lean.Toolchain): Either[String, String] =
    Lean
      .run(
        Vector(toolchain.bin.resolve("lake").toString, "env", "printenv", "LEAN_PATH"),
        Some(project.toAbsolutePath),
        Map("PATH" -> (toolchain.bin.toString +: sys.env.get("PATH").toVector).mkString(java.io.File.pathSeparator)),
        5
      )
      .flatMap { case (exit, output) =>
        val path = output.linesIterator.map(_.trim).filter(_.nonEmpty).toVector.lastOption.filter(_ => exit == 0)
        // Outside a Lake project `lake env` still answers, with the toolchain's library alone, so an
        // answer is not evidence of a Mathlib: one of its directories has to hold `Mathlib.olean`.
        path match {
          case Some(p) if p.split(java.io.File.pathSeparator).exists(d => Files.exists(Path.of(d, "Mathlib.olean"))) => Right(p)
          case Some(p) => Left(s"`lake env` in $project gives no directory holding Mathlib.olean: $p")
          case None => Left(s"`lake env` in $project named no LEAN_PATH:\n${output.take(4000)}")
        }
      }

  /** A Lean file, written into `directory` and compiled there under `path`: its output, or why not. */
  def lean(toolchain: Lean.Toolchain, directory: Path, source: String, text: String, path: String): Either[String, String] = {
    Files.writeString(directory.resolve(s"$source.lean"), text)
    Lean
      .run(
        Vector(toolchain.bin.resolve("lean").toString, s"$source.lean", "-o", s"$source.olean"),
        Some(directory.toAbsolutePath),
        Map("LEAN_PATH" -> path),
        120
      )
      .flatMap { case (exit, output) =>
        if (exit == 0) Right(output) else Left(s"Lean refused $source.lean:\n${output.take(8000)}")
      }
  }

  /** An alignment source compiled, and what its `#print axioms` lines say; or why it is not accepted. */
  def compile(
    toolchain: Lean.Toolchain,
    directory: Path,
    source: String,
    text: String,
    path: String
  ): Either[String, Vector[(String, Vector[String])]] =
    lean(toolchain, directory, source, text, path).flatMap(axioms).left.map(why => s"$source: $why")

  /**
   * The export the sources need, built in `directory`, checked by both kernels and made a module:
   * what is left in the directory is `Exported.olean`, which an alignment imports.
   */
  def exported(toolchain: Lean.Toolchain, directory: Path, texts: Vector[String]): Either[String, Path] = {
    val chain = Chain.standard
    for {
      named <- theorems(texts, Library.of(chain))
      prepared <- Lean.named(named, chain.naturals.theory.axioms.map(Read.expr).toSet, "ALIGN", directory)
      exportFile <- Lean.build(prepared, toolchain, directory)
      verdicts <- Lean.check(exportFile, toolchain)
      _ <- verdicts.find(!_.accepted).map(v => s"${v.kernel} refused the export:\n${v.output.take(8000)}").toLeft(())
      local = searchPath(directory, toolchain)
      _ <- lean(toolchain, directory, "Import", resource("Import.lean"), local)
      quoted = exportFile.toString.replace("\\", "\\\\").replace("\"", "\\\"")
      _ <- lean(toolchain, directory, "Exported", s"import Head\nimport Import\n\nsymbolum_import \"$quoted\"\n", local)
    } yield exportFile
  }

  /**
   * The alignments, built in `into`: the natural numbers always, and the reals when `mathlib` names
   * a Lake project holding a built Mathlib for the same toolchain.
   */
  def run(toolchain: Lean.Toolchain, into: Path, mathlib: Option[Path]): Either[String, Aligned] = {
    val directory = into.toAbsolutePath
    Files.createDirectories(directory)
    val sources = (Natural +: mathlib.toVector.map(_ => Real)).map(s => s -> resource(s"$s.lean"))
    val local = searchPath(directory, toolchain)
    for {
      // Asked first: the export the reals need takes a quarter of an hour, and a Mathlib that is not
      // there should be said before that rather than after.
      withMathlib <- mathlib.fold[Either[String, Option[String]]](Right(None))(p => lakePath(p, toolchain).map(Some(_)))
      _ <- exported(toolchain, directory, sources.map(_._2))
      checked <- sources.foldLeft[Either[String, Vector[(String, Vector[(String, Vector[String])])]]](Right(Vector.empty)) {
        case (acc, (source, text)) =>
          val path = if (source == Real) withMathlib.fold(local)(m => s"$m${java.io.File.pathSeparator}$local") else local
          acc.flatMap(done => compile(toolchain, directory, source, text, path).map(read => done :+ (source -> read)))
      }
    } yield Aligned(directory, checked)
  }

  /**
   * What `main` prints for these arguments, with `lean` the binary `SYMBOLUM_LEAN` names: each
   * transported theorem and its axioms, or why nothing was accepted.
   */
  def command(arguments: List[String], lean: Option[String]): Either[String, Vector[String]] = arguments match {
    case output :: mathlib if mathlib.size <= 1 =>
      for {
        binary <- lean.filter(_.nonEmpty).toRight("SYMBOLUM_LEAN names no `lean` binary")
        toolchain <- Lean.Toolchain.of(binary)
        aligned <- run(toolchain, Path.of(output), mathlib.headOption.map(Path.of(_)))
      } yield aligned.sources.flatMap { case (source, read) =>
        read.map { case (name, used) => s"$source: $name rests on ${used.mkString(", ")}" }
      }
    case _ => Left("usage: Align DIRECTORY [MATHLIB]   (SYMBOLUM_LEAN names a lean binary)")
  }

  def main(arguments: Array[String]): Unit =
    command(arguments.toList, sys.env.get("SYMBOLUM_LEAN")) match {
      case Right(lines) => lines.foreach(System.err.println)
      case Left(why) =>
        System.err.println(s"refused: $why")
        sys.exit(1)
    }
}
