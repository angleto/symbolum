import java.io.File
import javax.xml.parsers.DocumentBuilderFactory

import sbt.*

/**
 * The completeness of a forked test run, read from the reports ScalaTest writes rather than from
 * the events sbt counts: every suite sbt discovered has to have written one.
 *
 * WHY. A suite that ends its fork with exit code 0 writes no report and sends sbt no event, and sbt
 * reads the silence as a pass. Measured on 2026-12-06 with one assertion of `scan`'s
 * `CommentsSpec` turned into `sys.exit(0)`: ScalaTest's summary read `succeeded 0, failed 0`, and
 * sbt printed `[success]` and exited 0, under sbt 2.0.9 and 2.1.2 alike, in this build and in a
 * bare project of one suite. This is the check that refuses it.
 *
 * How narrow that is, measured the same day in the bare project, under 2.0.9 and 2.1.2 alike: a
 * fork that exits with any other code, `sys.exit(1)` or `Runtime.halt(137)`, which is what a crash
 * or a killed JVM looks like, fails the run on sbt's own `Forked test process exited with code`;
 * and `Runtime.halt(0)`, which skips the shutdown hooks `sys.exit` runs, hangs the run instead,
 * still waiting when it was killed at 600 s, which is loud rather than green and out of this
 * check's reach since it never returns. And nothing in the main sources of any module calls
 * `sys.exit` or `halt`, nor does any test call a `main`. So this guards
 * a defect of sbt's that is still open and that no path in this repository reaches today; it costs
 * one directory listing per module, and a library or a future entry point that exits 0 would
 * otherwise read as a whole suite passed.
 *
 * WHAT IT NO LONGER DOES, AND WHY. It was written on 2026-11-24, on sbt 2.0.9, for a second defect:
 * a test failing with a message longer than somewhere between 60 000 and 70 000 characters reached
 * sbt's result as no failure, `[success]` and exit 0 over ScalaTest's `failed 1`, and "the standard
 * chain does not build", which prints whole terms, is that long as a rule. The verdict refused it
 * by reading the reports' `failures` and `errors`. sbt 2.1.1 repaired the channel where the event
 * was lost, and on 2026-12-06 under 2.1.2 the same perturbation exited 1 on sbt's own result, with
 * the refusal of failures blinded, under `test`, `testOnly` and `testQuick`, at 100 001 characters
 * and at 4 000 024. With sbt's result failing, `Test / testFull` throws before this is called, so
 * that refusal could no longer run on any failure sbt saw: it was taken out rather than kept as a
 * second reading of what sbt now reads itself. The counts are still printed.
 *
 * WHAT IT DOES. ScalaTest's JUnit XML reporter, `-u`, writes one file per suite. A `Tests.Setup`
 * empties the directory before the fork starts, so every file read was written by this run. After
 * `Test / testFull` has returned, [[verdict]] reads them, prints what it read, and refuses when the
 * set of reports is not the set of suites sbt discovered.
 *
 * WHY AFTER `testFull` AND NOT IN A `Tests.Cleanup`, which runs for `testOnly` too and was the first
 * version. Measured on 2026-11-24: a cleanup ran before the reports existed, every time, reading 0
 * suites on a passing run, a short failure and a long one, while the report was on disk a fraction
 * of a second later; after `testFull` returns it is there. Why sbt runs the cleanup first was not
 * established, and a cleanup that waited for the file would be guessing at a deadline.
 *
 * WHAT IT DOES NOT COVER. `testOnly` and `testQuick` do not go through `testFull`, so a suite that
 * ends its fork still reads green there: read ScalaTest's summary in their log, where `Suites:
 * completed 0` says so. And it reads what ScalaTest says, so a suite ScalaTest itself mis-reports
 * is out of its reach.
 */
object ForkedVerdict {

  /** Where ScalaTest writes one JUnit XML file per suite, under the module's `target`. */
  def directory(target: File): File = target / "scalatest-verdict"

  def options(target: File): Seq[TestOption] = {
    val reports = directory(target)
    Seq(
      Tests.Setup { () =>
        IO.delete(reports)
        IO.createDirectory(reports)
      },
      Tests.Argument(TestFrameworks.ScalaTest, "-u", reports.getAbsolutePath)
    )
  }

  /** One suite as its report states it. */
  final case class Report(suite: String, tests: Int, failures: Int, errors: Int)

  def reports(reportDirectory: File): Seq[Report] = {
    val files = Option(reportDirectory.listFiles()).toSeq.flatten
      .filter(file => file.getName.startsWith("TEST-") && file.getName.endsWith(".xml"))
      .sortBy(_.getName)
    files.map { file =>
      val root = DocumentBuilderFactory.newInstance().newDocumentBuilder().parse(file).getDocumentElement
      def count(attribute: String): Int =
        Option(root.getAttribute(attribute)).filter(_.nonEmpty).map(_.toInt).getOrElse {
          throw new IllegalStateException(s"$file: a <testsuite> without `$attribute`")
        }
      Report(root.getAttribute("name"), count("tests"), count("failures"), count("errors"))
    }
  }

  /**
   * Refuse a run whose reports are not exactly one per suite sbt discovered, which is what keeps a
   * suite that never reported from reading as a pass.
   */
  def verdict(reportDirectory: File, discovered: Seq[String], log: Logger): Unit = {
    val read = reports(reportDirectory)
    // Printed whatever it finds, so that a run shows the reports were read: a verdict that says
    // nothing when it passes cannot be told apart from one that never ran.
    log.info(
      s"the fork's own reports: ${read.size} suites, ${read.map(_.tests).sum} tests, " +
        s"${read.map(r => r.failures + r.errors).sum} failed or in error, in $reportDirectory")

    val written = read.map(_.suite).toSet
    val expected = discovered.toSet
    val missing = expected -- written
    val unexpected = written -- expected
    if (missing.nonEmpty || unexpected.nonEmpty)
      throw new MessageOnlyException(
        s"the reports in $reportDirectory are not one per suite discovered: " +
          s"no report from [${missing.toSeq.sorted.mkString(", ")}]; " +
          s"a report from no discovered suite: [${unexpected.toSeq.sorted.mkString(", ")}]; " +
          "a suite that ends its fork with exit code 0 writes none, and sbt reads that as a pass"
      )
  }
}
