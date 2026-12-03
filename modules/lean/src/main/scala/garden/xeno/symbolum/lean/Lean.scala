package garden.xeno.symbolum.lean

import garden.xeno.symbolum.checker.{Parse, Read}
import garden.xeno.symbolum.kernel.{Kernel, Proof}
import garden.xeno.symbolum.theories.{Chain, Library}

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}
import java.util.concurrent.TimeUnit
import scala.jdk.CollectionConverters.*

/**
 * A lemma of the standard chain, written for Lean's kernel and checked by two.
 *
 * `tools/sbt "lean/runMain garden.xeno.symbolum.lean.Lean EXCLUDED_MIDDLE out"` with `SYMBOLUM_LEAN`
 * naming a `lean` binary. It writes `out/Head.lean`, compiles it, exports it with `leanexport`,
 * appends the body `Export` writes and leaves the whole as `out/EXCLUDED_MIDDLE.ndjson`; then it hands
 * that file to `leanchecker --from-export`, which is Lean's own kernel, and to `nanoda_bin`, which is
 * an independent one, and prints both verdicts. Every tool it runs comes with the toolchain the
 * binary belongs to, so nothing beyond `lean` has to be installed. The axioms vouched for are the
 * chain's own three, read from the theory rather than listed here, so a fourth axiom added to the
 * chain is one this command proves or refuses rather than one it forgets.
 */
object Lean {

  /** The axioms Lean's library rests on, the only ones an export may name. */
  val LeanAxioms: Vector[String] = Vector("propext", "Classical.choice", "Quot.sound")

  /** The lemma `name` of the standard chain, ready for Lean, or why it cannot be. */
  def of(name: String): Either[String, Export.Prepared] = {
    val chain = Chain.standard
    Library.of(chain).named(name) match {
      case Vector(entry) => theorem(entry.theorem, chain.naturals.theory.axioms.map(Read.expr).toSet, name)
      case Vector() => Left(s"the standard chain has no lemma called `$name`")
      case several => Left(s"`$name` names ${several.size} lemmas of the standard chain")
    }
  }

  /**
   * Every lemma of the standard chain's library as one export, each published as
   * `Symbolum.<development>.<name>` and every step written once however many lemmas rest on it.
   *
   * One export rather than one per lemma because the library's proofs share by identity and not by
   * citation: measured on 2026-12-02, its 1 233 entries are 4 325 441 distinct steps, and exporting
   * each up to the next lemma would write 26 958 285. The record is written to `scratch` and read
   * back a line at a time, since as one string it is not something to hold.
   */
  def library(scratch: Path): Either[String, Export.Prepared] = {
    val chain = Chain.standard
    named(
      Library.of(chain).entries.map(e => (s"${e.development}.${e.name}", e.theorem)),
      chain.naturals.theory.axioms.map(Read.expr).toSet,
      "LIBRARY",
      scratch
    )
  }

  /**
   * Several theorems as one export, each published as `Symbolum.<name>`, through one proof record
   * written to `scratch` and read back a line at a time. `root` names the files.
   */
  def named(
    theorems: Vector[(String, Kernel.Thm)],
    axioms: Set[garden.xeno.symbolum.checker.Expr],
    root: String,
    scratch: Path
  ): Either[String, Export.Prepared] = {
    Files.createDirectories(scratch)
    val record = scratch.resolve(s"$root.proof")
    val writer = Files.newBufferedWriter(record, StandardCharsets.UTF_8)
    val written =
      try Proof.write(theorems, writer)
      finally writer.close()
    written
      .flatMap { _ =>
        val lines = Files.lines(record, StandardCharsets.UTF_8)
        try Parse.proof(lines.iterator().asScala)
        finally lines.close()
      }
      .flatMap(Export.prepare(_, axioms, root))
  }

  /** A theorem, ready for Lean, through the same text the independent checker reads. */
  def theorem(
    theorem: Kernel.Thm,
    axioms: Set[garden.xeno.symbolum.checker.Expr],
    root: String
  ): Either[String, Export.Prepared] =
    Parse.proof(Proof.write(theorem)).flatMap(parsed => Export.prepare(parsed, axioms, root))

  /**
   * The directory of the toolchain `lean` belongs to, which holds `leanexport`, `leanchecker` and
   * `nanoda_bin` beside it. Asked of `lean` rather than taken from the binary's own directory,
   * because the `lean` elan installs is a proxy and its siblings are not the toolchain's.
   */
  final case class Toolchain(bin: Path, lib: Path)

  object Toolchain {
    def of(lean: String): Either[String, Toolchain] =
      run(Vector(lean, "--print-prefix"), None, Map.empty, 2).flatMap { case (exit, output) =>
        val prefix = output.linesIterator.map(_.trim).filter(_.nonEmpty).toVector.lastOption
        prefix match {
          case Some(p) if exit == 0 && Files.isDirectory(Path.of(p, "bin")) =>
            Right(Toolchain(Path.of(p, "bin"), Path.of(p, "lib", "lean")))
          case _ => Left(s"`$lean --print-prefix` named no toolchain:\n$output")
        }
      }
  }

  /** A command's exit code and its output, standard error included, or why it did not finish. */
  private[lean] def run(
    command: Vector[String],
    directory: Option[Path],
    environment: Map[String, String],
    minutes: Long,
    stdout: Option[Path] = None
  ): Either[String, (Int, String)] = {
    val builder = new ProcessBuilder(command.asJava)
    directory.foreach(d => builder.directory(d.toFile))
    builder.environment().putAll(environment.asJava)
    stdout match {
      case Some(file) =>
        builder.redirectOutput(file.toFile)
        builder.redirectError(ProcessBuilder.Redirect.PIPE)
      case None => builder.redirectErrorStream(true)
    }
    scala.util.Try(builder.start()).toEither.left.map(e => s"`${command.head}` could not be started: ${e.getMessage}").flatMap {
      process =>
        // Read while it runs: a process whose pipe fills waits for a reader that is waiting for it.
        val reader = scala.concurrent.Future(new String(
          (if (stdout.isDefined) process.getErrorStream else process.getInputStream).readAllBytes(),
          StandardCharsets.UTF_8
        ))(scala.concurrent.ExecutionContext.global)
        if (!process.waitFor(minutes, TimeUnit.MINUTES)) {
          process.destroyForcibly()
          Left(s"`${command.mkString(" ")}` did not finish in $minutes minutes")
        } else
          Right((process.exitValue(), scala.concurrent.Await.result(reader, scala.concurrent.duration.Duration(1, TimeUnit.MINUTES))))
    }
  }

  /**
   * The whole export of `prepared`, written into `directory`: the head compiled and exported, the
   * body appended. Returns the file, or what refused.
   */
  def build(prepared: Export.Prepared, toolchain: Toolchain, into: Path): Either[String, Path] = {
    // Absolute, because each tool runs inside it and a relative path would be read from there.
    val directory = into.toAbsolutePath
    Files.createDirectories(directory)
    val head = directory.resolve("Head.lean")
    Files.writeString(head, prepared.head)
    val output = directory.resolve(s"${prepared.root}.ndjson")
    val lean = toolchain.bin.resolve("lean").toString
    for {
      compiled <- run(Vector(lean, "Head.lean", "-o", "Head.olean"), Some(directory), Map.empty, 30)
      _ <- if (compiled._1 == 0) Right(()) else Left(s"Lean refused the head:\n${compiled._2.take(8000)}")
      exported <- run(
        toolchain.bin.resolve("leanexport").toString +: "Head" +: "--" +: prepared.exported,
        Some(directory),
        // `leanexport` starts `lean` by name, so the toolchain's own has to be the first one found.
        Map(
          "LEAN_PATH" -> s"$directory${java.io.File.pathSeparator}${toolchain.lib}",
          "PATH" -> (toolchain.bin.toString +: sys.env.get("PATH").toVector).mkString(java.io.File.pathSeparator)
        ),
        30,
        stdout = Some(output)
      )
      _ <- if (exported._1 == 0) Right(()) else Left(s"leanexport refused the head:\n${exported._2.take(8000)}")
      written <- {
        val out = Files.newBufferedWriter(output, StandardCharsets.UTF_8, java.nio.file.StandardOpenOption.APPEND)
        val lines = Files.lines(output)
        val seed =
          try Export.Seed.read(lines.iterator().asScala)
          finally lines.close()
        try seed.flatMap(prepared.body(_, out))
        finally out.close()
      }
    } yield output
  }

  private val Accepted = "Checked \\d+ declarations with no (typechecker )?errors".r

  /** What one kernel said about an export: whether it accepted it, and its own words. */
  final case class Verdict(kernel: String, accepted: Boolean, output: String)

  /**
   * The export checked by Lean's kernel and by nanoda's. nanoda is told the three axioms Lean's
   * library rests on and to refuse any other.
   *
   * It is not asked to print the statement, although it can. Asked on 2026-12-02, it printed
   * `PAIR_INJECTIVE` as binding `(«ty#a» «inst#a» «ty#b» : Type 0)`, an instance under the type of
   * a type, where the export binds `inst#a : Nonempty ty#a`, which a reading of the records shows
   * and both kernels checked. A printing that misplaces a binder is not one to hand a reader as what
   * was proved.
   */
  def check(exportFile: Path, toolchain: Toolchain): Either[String, Vector[Verdict]] = {
    val config = exportFile.resolveSibling(s"${exportFile.getFileName}.nanoda.json")
    val quoted = (s: String) => "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
    Files.writeString(
      config,
      s"""{"export_file_path": ${quoted(exportFile.toString)}, "use_stdin": false,
         | "permitted_axioms": [${LeanAxioms.map(quoted).mkString(", ")}],
         | "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
         | "print_success_message": true}
         |""".stripMargin
    )
    for {
      lean <- run(Vector(toolchain.bin.resolve("leanchecker").toString, "--from-export", exportFile.toString), None, Map.empty, 120)
      nanoda <- run(Vector(toolchain.bin.resolve("nanoda_bin").toString, config.toString), None, Map.empty, 120)
    } yield Vector(
      // `leanchecker` exits 0 and says it accepts; anything else is a refusal.
      Verdict("Lean", lean._1 == 0 && lean._2.contains("Lean default kernel accepts the solution"), lean._2),
      // nanoda's last line is `Checked N declarations with no errors`, or `with no typechecker
      // errors` followed by the printer's when one of the declarations it was asked to print would
      // not print: the second still accepts, and both were seen on 2026-12-02.
      Verdict("nanoda", nanoda._1 == 0 && Accepted.findFirstIn(nanoda._2).isDefined, nanoda._2)
    )
  }

  def main(arguments: Array[String]): Unit = arguments.toList match {
    case List(name, output) =>
      // `--library` is the whole library, every lemma under its development's name.
      val outcome = for {
        lean <- sys.env.get("SYMBOLUM_LEAN").filter(_.nonEmpty).toRight("SYMBOLUM_LEAN names no `lean` binary")
        toolchain <- Toolchain.of(lean)
        prepared <- if (name == "--library") library(Path.of(output)) else of(name)
        exportFile <- build(prepared, toolchain, Path.of(output))
        verdicts <- check(exportFile, toolchain)
      } yield (exportFile, verdicts)
      outcome match {
        case Right((exportFile, verdicts)) =>
          System.err.println(s"wrote $exportFile: ${Files.size(exportFile)} bytes")
          verdicts.foreach(v => System.err.println(s"${v.kernel}: ${if (v.accepted) "accepts" else "REFUSES"}\n${v.output.trim}"))
          if (!verdicts.forall(_.accepted)) sys.exit(1)
        case Left(why) =>
          System.err.println(s"refused: $why")
          sys.exit(1)
      }
    case _ =>
      System.err.println("usage: Lean LEMMA|--library DIRECTORY   (SYMBOLUM_LEAN names a lean binary)")
      sys.exit(2)
  }
}
