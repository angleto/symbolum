package garden.xeno.symbolum.theories

/**
 * Every generated page this module feeds, written in one run and over one chain.
 *
 * Each page keeps the command its own failure names, and what is called here is that same `main`, so
 * there is one place where a page is written. What this adds is that they share the chain they are all
 * read off, which as programs of their own they build once each.
 *
 * `tools/rewrite-figures.sh` runs it. The test beside that script looks up here every generator the
 * tree holds, so a page added later and missing from this list is red there.
 *
 * It sits in the test scope because this build gives a main there a JVM of its own, which ends with
 * what it holds. From the main scope they ran inside sbt, and on 2026-12-25 the fourth of them died of
 * `OutOfMemoryError` in the launcher's 2048 MB, in two runs of two: the thread of
 * [[Activity.Heartbeat]] never ended then, and kept each one's chain there. It ends now, and what a
 * JVM of its own still saves the launcher is the one chain, beside what it holds to compile.
 *
 * A generator that cannot write its page ends the run, and the pages after it are as they were.
 */
object Pages {

  def main(arguments: Array[String]): Unit = {
    Lemmas.main(Array.empty)
    Register.main(Array.empty)
    Theorems.main(Array.empty)
    Examples.main(Array.empty)
    Guide.main(Array.empty)
    Foundation.main(Array.empty)
  }
}
