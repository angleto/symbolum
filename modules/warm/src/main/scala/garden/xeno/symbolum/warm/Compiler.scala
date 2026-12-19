package garden.xeno.symbolum.warm

import dotty.tools.dotc.Driver
import dotty.tools.dotc.interfaces.{CompilerCallback, Diagnostic, SimpleReporter}

import java.nio.file.{Files, Path}
import java.util.concurrent.atomic.AtomicReference

import scala.jdk.OptionConverters.*

/**
 * The compiler this build uses, kept loaded, over the files that were edited and nothing else.
 *
 * Nothing else is the point and the limit. A file that uses an edited one is not compiled again, so a
 * signature changed under it shows when the old class is run, as a linkage error, and a constant it
 * had inlined keeps its old value. `tools/sbt test` compiles what depends on what and has the last
 * word.
 */
final class Compiler(classpath: String, options: Vector[String]) {

  /** The classes `sources` compile to, or what the compiler refused. */
  def compile(sources: Vector[Path]): Either[Vector[String], Classes] = {
    val out = Files.createTempDirectory("symbolum-warm-")
    try {
      val problems = new AtomicReference(Vector.empty[String])
      val reporter = new SimpleReporter {
        def report(diagnostic: Diagnostic): Unit = {
          val place = diagnostic.position.toScala.fold("")(at => s"${at.source.path}:${at.line + 1}: ")
          problems.set(problems.get :+ s"$place${diagnostic.message}")
        }
      }
      val arguments = Vector("-classpath", classpath, "-d", out.toString, "-color:never") ++ options ++ sources.map(_.toString)
      val report = new Driver().process(arguments.toArray, reporter, new CompilerCallback {})
      if (report.hasErrors) Left(problems.get) else Right(Classes.read(out))
    } finally Compiler.delete(out)
  }
}

private object Compiler {
  def delete(root: Path): Unit =
    scala.util.Using.resource(Files.walk(root)) { paths =>
      paths.sorted(java.util.Comparator.reverseOrder()).forEach(path => Files.delete(path))
    }
}
