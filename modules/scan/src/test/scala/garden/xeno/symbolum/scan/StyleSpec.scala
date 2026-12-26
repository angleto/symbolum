package garden.xeno.symbolum.scan

import java.nio.file.{Files, Path, Paths}
import scala.jdk.CollectionConverters.*
import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * The imperative constructs this repository has decided not to write, as a scan rather than a habit.
 *
 * Scala is a functional language and the code here is written functionally: no `var`, no `while`,
 * no `return`, no `null`, no `asInstanceOf`. That was 73, 27, 11, 2 and 17 across the tree on
 * 2026-09-12 and reached zero the same night, and the reason it is a test rather than a closed task
 * is that the way back is one hurried line. `scratch/style_count.py` is the same count with a
 * per-module table for reading; this is the floor under it.
 *
 * == What makes a scan like this pass without looking at anything ==
 *
 * Two ways, and both are asserted against below rather than hoped away.
 *
 * The first is **finding nothing to read**: a wrong root, a build that moved the sources, a walk
 * that silently returns an empty stream. A census with no subjects is green. So the scan reports
 * how many files and how many lines of code it looked at, and a floor under both fails before the
 * forbidden-construct assertion can pass vacuously.
 *
 * The second is **a pattern that matches nothing**, which is the failure a regular expression has
 * whenever it is edited. So each pattern is pointed at a line that must match and a line that must
 * not, and the comment-stripper is pointed at a comment it must drop and a line of code it must
 * keep. Those are the cases whose answers are known before the scan is believed, and the scan is
 * not believed without them.
 *
 * == Which modules, and why that is not a list here ==
 *
 * The modules are read from `modules/` on disk. Until 2026-09-16 they were a vector written in this
 * file holding six names, and four of the ten directories were not among them: `sat` and `mark`,
 * which hold code, and `dist` and `examples`, which hold little and happen to be clean. What sat
 * outside the scan that day was 34 `var`, 15 `while` and 2 `return` in `sat`, and 5 `var` and 2
 * `while` in `mark`, none of them decided by anybody: the scan was green over two modules it had
 * never opened.
 *
 * `mark`'s seven were rewritten, because not one of them was anything: an angle wound forward by
 * repeated addition, a flag flipped once per crossing of a polygon edge, three counters standing
 * for a position in reading order, a breadth-first walk and a run-length scan. `sat`'s are a
 * conflict-driven solver and are [[Excused]], on the measurement that entry carries. The two
 * `return`s were neither, being early exits from `Solver.run`, and they are gone: that is the
 * per-construct key doing its work in the first hour it existed.
 *
 * That is the second list `sat` had disappeared from in as many days; the first was `root.aggregate`
 * in `build.sbt`, where the consequence was that its sixteen tests did not run in the gate at all.
 * `DocumentationSpec` reads the directories for that one now, and `ChainCoverageSpec.Accounted` was
 * already reading them for a third. **Every module list written by hand is a place where a new
 * module disappears**, and the difference between a list and a walk is not tidiness: a list is
 * silent about what it omits, which is the one thing a census must not be.
 *
 * What survives as a list is [[Excused]], and that is the right shape for it: an omission from a
 * list of modules is invisible, an omission from a list of exceptions is a failing test.
 *
 * == The exception, and what an entry in it has to carry ==
 *
 * [[Excused]] is the list of sites that may hold a forbidden construct. A hot numeric kernel may be
 * imperative if the mutation is confined to a private function, the function's signature is pure,
 * and it carries where it lives the measurement that decided it, the alternative rejected and what
 * it does not cover. "It seemed faster" is not a measurement, and whoever has not measured the
 * functional version does not have the exception. An entry here is that measurement having been
 * made, not permission to skip making it.
 *
 * An entry names a file **and a construct**, not a file. `Solver.scala` is excused its `var` and its
 * `while` on a measurement and is excused nothing else, so a `null` or a cast arriving in it fails
 * this test the way one arriving anywhere else does. Keyed by file alone, the measurement that
 * bought two constructs would have bought all five, which is not what anybody measured.
 */
class StyleSpec extends AnyFlatSpec with Matchers {

  /**
   * The repository root, which is where this scan is run from and where it says so if it is not.
   *
   * The walk this file replaced resolved `modules/<name>/src/main` and returned nothing where the
   * path did not exist, which is the vacuity the class comment is about: a scan run from the wrong
   * directory found no sources, and the floor beneath it is the only thing that would have caught
   * it. This refuses by name instead, because "no `modules/` here" is a sentence a reader can act
   * on and an empty census is not.
   */
  private def root: Path = {
    val here = Paths.get("").toAbsolutePath
    if (!Files.isDirectory(here.resolve("modules")))
      fail(s"no `modules/` directory under $here; this scan reads the repository root")
    else here
  }

  /** Every module directory that holds Scala sources, read rather than listed. See the class comment. */
  private def modules: Vector[String] = {
    val root = this.root.resolve("modules")
    val stream = Files.list(root)
    try
      stream
        .iterator()
        .asScala
        .toVector
        .filter(Files.isDirectory(_))
        .map(_.getFileName.toString)
        .filter(name => Files.exists(root.resolve(name).resolve("src/main")))
        .sorted
    finally stream.close()
  }

  /**
   * The constructs, by the name a reader would call them.
   *
   * `Array` and `throw new` are deliberately **not** here, and the reason has changed for one of
   * them. Every `throw new` is a refusal at a boundary that cannot return one, and those are argued
   * where they live. `Array` was left out because every one in the tree was the `Array[String]` of
   * a `main`, the JVM's signature rather than a choice. That stopped being true when `sat` came
   * inside the walk on 2026-09-16: a solver's assignment, levels, reasons and watch lists are
   * arrays indexed by variable and by literal. What covers them is not this list. They are mutable
   * state, they are named in [[ReviewedMutableState]], and the `var` beside them is what
   * [[Excused]] pays for.
   */
  private val Forbidden: Vector[(String, scala.util.matching.Regex)] = Vector(
    "var" -> """\bvar\s+[A-Za-z_]""".r,
    "while" -> """\bwhile\s*\(""".r,
    "return" -> """\breturn\b""".r,
    "null" -> """\bnull\b""".r,
    "asInstanceOf" -> """\basInstanceOf\b""".r
  )

  /**
   * What the exception on `Solver.scala` cost to establish, which is the sentence [[Excused]] owes.
   *
   * == The measurement ==
   *
   * The functional version was WRITTEN before it was rejected, which is what the class comment
   * means by not having the exception until you have measured. It is a port of the whole solver on
   * to persistent structures: five `Vector`s where there were five arrays indexed by variable, a
   * `Vector[Vector[Int]]` of watch lists where there was an `Array[ArrayBuffer[Int]]`, the trail,
   * its level marks, the clause database and the derivation all threaded through one immutable
   * record. Same algorithm step for step: two watched literals, first-UIP analysis recording every
   * resolution, geometric restarts, a linear scan for the decision.
   *
   * **It is faithful, which is the premise any timing claim rests on and is the part that does not
   * depend on the machine.** On nine instances -- the pigeonhole principle at three to seven holes,
   * and four Tseitin-shaped instances of ten to eighty variables -- the two return the same answer
   * AND derivations of identical length: 70, 280, 1363, 6364 and 39281 steps. A port that answered
   * the same and derived differently would be a different algorithm being timed.
   *
   * **The instrument is thread CPU time and not a wall clock, and that is the part of this
   * measurement worth arguing with.** This machine carried five other builds while the sweep ran,
   * and a wall clock on it reads how long a thread waited for a core: the first attempt, at load
   * 416, returned 3.8, 1.0, 12.8, 1.4 and 6.2 across a family of problems that only grows, which is
   * a reading of the neighbours. `getCurrentThreadCpuTime` does not count the waiting. What it
   * still counts is the cache and the memory bandwidth they take, so this is not the number a
   * quiet machine would give; it is a number whose ordering survives the machine, which is what the
   * question needs. Least of several interleaved rounds, because contention only ever adds.
   *
   * Milliseconds of CPU, 2026-09-16, JVM 23:
   *
   * {{{
   * instance            variables   imperative   functional   factor
   * tseitin(10)                10         0.48         0.59     1.2x
   * tseitin(20)                20         0.58         0.79     1.4x
   * tseitin(40)                40         1.01         2.28     2.3x
   * tseitin(80)                80         1.59         3.23     2.0x
   * pigeonhole(3)              12         0.77         1.46     1.9x
   * pigeonhole(4)              20         1.56         5.01     3.2x
   * pigeonhole(5)              30         5.82        21.65     3.7x
   * pigeonhole(6)              42        38.09       122.42     3.2x
   * pigeonhole(7)              56       408.14      1631.33     4.0x
   * }}}
   *
   * **The factor is the finding and the absolute numbers are not.** It is about 1.2 where the
   * search does nothing and climbs to 4 at the largest instance measured, going 1.9, 3.2, 3.7, 3.2,
   * 4.0 down a family that only grows, and the shape of that is
   * what a persistent structure costs: every assignment rewrites a path of a `Vector` instead of
   * writing a word, and a conflict-driven search assigns and unassigns far more often than it
   * learns. The alternative rejected is therefore the functional port itself, at three to four
   * times the cost and about two hundred and fifty lines of state threaded through every function,
   * which is not the more readable of the two either.
   *
   * == What this does not cover ==
   *
   * The instances `Propositional` sends today are the small end of that range and are settled in
   * milliseconds either way, so nothing here says the functional version would be felt by a reader
   * of this repository **now**. What it says is about the case the module was written for, which
   * `tactics.Consistency`'s own comment names: the goals an enumeration refuses above
   * `Consistency.Atoms` atoms. An exception argued from today's traffic would have to be re-argued
   * the first time a register of rules reached that size, which is the situation the solver exists
   * for.
   *
   * It also says nothing about memory, which was not measured, and nothing about a third design:
   * a functional shell over arrays confined to one private function, which is the shape the class
   * comment above actually licenses and which nobody has written for a solver.
   */
  private val SolverReason: String =
    "a conflict-driven solver, whose arrays indexed by variable and by literal, trail, clause " +
      "database and watch lists are what the algorithm is rather than a convenience inside it. " +
      "The functional version was written and timed against this one before this entry existed: " +
      "same answers and identical derivations on nine instances, and between three and four times " +
      "the CPU wherever the search does any work, measured 2026-09-16. What it does not cover, " +
      "and the third design nobody has written, are in the docstring above."

  /**
   * Sites allowed to hold one, by file and by construct, each with the measurement that bought it.
   *
   * See the class comment for what an entry costs, and [[SolverReason]] for the one that was paid.
   * The two of `Solver.scala` are that one measurement, under the two constructs it bought.
   *
   * Nothing else in `modules/sat` is here, and the file next to it is the argument for reading this
   * list as narrow rather than as a module's pass. `Resolution` and `Cnf` held a `while` and three
   * mutable collections between them on the morning of 2026-09-16 and hold none by the evening,
   * because neither sits on a path any measurement calls hot: the derivation checker walks its
   * steps once and a clause is normalised at the length of a clause. The way to find out whether a
   * site needs an entry is to write the other version first, and two of the three sites that
   * looked like they would need one did not.
   */
  private val Excused: Map[(String, String), String] = Map(
    ("Solver.scala", "var") -> SolverReason,
    ("Solver.scala", "while") -> SolverReason,
    ("Replay.scala", "asInstanceOf") ->
      ("a step's answer kept in one build and handed back in another: `Arrows.run` is given the " +
        "type by its caller and the answers of every step are kept in one map, so no type ties the " +
        "two. What does is the step, its path and its count, and the class of the answer, which the " +
        "line above has checked is one the caller sees too")
  )

  /**
   * Mutable state that carries none of the words above, by site.
   *
   * This is the half a count cannot do, and the reason it is here is that the count already missed
   * one: the lexer built its tokens through a `Vector.newBuilder` all the while the `var` column
   * read zero for `logic`, so "no `var`" was true and "holds no mutable state" was not, and nothing
   * distinguished the two. Each entry below says what the state is and why it is allowed to be
   * state; a new one fails this test until somebody writes the sentence.
   *
   * `java.util.regex` is not counted: a compiled `Pattern` is immutable and matching it allocates a
   * `Matcher` the caller never shares.
   */
  private val ReviewedMutableState: Map[String, String] = Map(
    "Evaluate.scala" ->
      ("one `AtomicLong` per evaluation, counting down the steps it may still take. It is made by " +
        "`Evaluate.value` and shared with nothing but the functions that call returns, and what it " +
        "decides is only whether there is an answer. The alternative was a count returned beside " +
        "every value of every node"),
    "Activity.scala" ->
      ("what each thread is doing and how far each pass over many items has got, read by a daemon " +
        "that prints a status line when a unit or a run of them is older than the period: one " +
        "`AtomicReference` to an immutable value holding each thread's run and open units, the open " +
        "batches, and whether that daemon is running, and beside it each batch's count. Mutable " +
        "because a second thread reads what the first is in the middle of, which is the whole " +
        "point. One reference and not one per part, because the daemon ends when nothing is " +
        "recorded and is started by the unit that finds it gone, and a unit recorded between a " +
        "check and an end would have none. A thread's entry goes when a look finds it idle longer " +
        "than the gap, so the value is bounded by the threads busy recently, and nothing it holds " +
        "decides a result"),
    "Cyclotomic.scala" ->
      ("the table of cyclotomic polynomials by order, since `docs/adr/0087`: `Phi(n)` is computed " +
        "by dividing `x^n - 1` by every proper divisor's, recursively, so without it a product at " +
        "order 1024 recomputes the polynomials of all its divisors every time. The values are " +
        "immutable vectors, `putIfAbsent` makes the first insertion safe and a race computes the " +
        "same polynomial twice, and the table grows with the orders a process enters, which " +
        "`Exact.MaxOrder` bounds for every caller that goes through the evaluator"),
    "Term.scala" ->
      ("one table per class of term that gives every term one instance, since `docs/adr/0069`: a " +
        "chain held 13.2 million applications spelling 1.68 million, and its copies were about " +
        "345 MB of the 663 the chain held. Keyed by structural equality, which every comparison " +
        "still uses, so the instance a caller holds decides nothing; `putIfAbsent` makes the first " +
        "insertion safe, and the entries are weak, so a term nothing holds is collected and the " +
        "table is bounded by the terms alive rather than by every term the process spelt"),
    "Type.scala" ->
      ("the table that gives every type one instance, since `docs/adr/0058`: a whole chain spelt 808 " +
        "distinct types with 4.4 million objects, about 280 MB of a 700 MB chain, and the fork of " +
        "`theories/test` died of it. Keyed by structural equality, which is also what every " +
        "comparison of two types still uses, so the instance a caller holds decides nothing; " +
        "`putIfAbsent` makes the first insertion safe under concurrent suites, and the table grows " +
        "with the distinct types a process spells and never with their uses"),
    "Derivation.scala" ->
      ("an identity-keyed set, so that two structurally equal theorems built by different " +
        "derivations count as two nodes; a `Set` on equality would fold `trans(refl p, refl p)` " +
        "into `refl p` and a test says so. And since `docs/adr/0053` a `TrieMap` on each citation, " +
        "what the cited fact spends under an interface, kept after the first asking as the " +
        "citation's `axioms` already is: the answer is a function of the fact and the interface"),
    "Read.scala" ->
      ("an identity-keyed map from a constant's origin to its reading, since `docs/adr/0053`: the " +
        "reals' primitives are defined as operations on cuts, whose origins go down through the " +
        "rationals and the integers, and reading them afresh at every occurrence ran the suite out " +
        "of heap. Keyed by identity because the kernel shares an origin by reference, and what it " +
        "holds is immutable, so sharing it changes nothing a comparison concludes"),
    "Proof.scala" ->
      ("the same identity-keyed set and map for the printed proof's node numbering, plus a " +
        "`StringBuilder` for the text itself; the walk is iterative because the numeral " +
        "procedures chain hundreds of steps and a recursive one would meet the stack. Two " +
        "`HashMap`s beside them number the types and the terms, keyed by structural equality and " +
        "not by identity, which is the opposite choice from the theorems above it and is the " +
        "right one: two equal types are one type and the record is meant to name it once"),
    "Propose.scala" ->
      ("a `ConcurrentHashMap` from a claim to its novelty reading and what it cost, since " +
        "2026-11-26: `audit` and `Sweep.run` put the same claims to the prover in one JVM, 38.9 " +
        "minutes each of a whole run, and a reading is a function of the claim alone. Keyed by " +
        "structural equality of terms; filled from a parallel map with `putIfAbsent`, so two " +
        "readings of one claim racing leave one, and what it holds is immutable. It lives as long " +
        "as the generator, `Propose.standard` for the suites"),
    "Parallel.scala" ->
      ("one `AtomicInteger` numbering the pool's threads by name, which is all it does, and the " +
        "pool itself is made and shut down inside each `map`, so nothing it holds outlives a call"),
    "Leaves.scala" ->
      ("one theorem `a = a` per atom, under `Conv.refl`: a concurrent map from the atom to a weak " +
        "reference, so a leaf is shared for as long as a proof holds it and its entry goes with it. " +
        "`putIfAbsent` makes the first insertion safe, and an entry is only ever removed as itself, so " +
        "a late removal cannot take the entry that replaced it. Read through `Option` at the boundary " +
        "because a Java map and a cleared reference both miss with a `null`"),
    "Arbitrary.scala" ->
      ("pi and the two logarithms memoised per precision, because every reduction wants them and " +
        "a screening run asks a few thousand times; the alternative is a few thousand Machin series"),
    "Propositional.scala" ->
      ("the encoding's three collections, which exist for one property: a subformula met twice " +
        "gets the number it got the first time, so a goal that repeats itself is encoded linearly " +
        "rather than exponentially. `LinkedHashMap` and not `Map` because the insertion order IS " +
        "the numbering, a subformula being numbered before anything containing it, which is what " +
        "lets a clause name its children by number. Not reviewed until 2026-09-16, and not because " +
        "anybody decided it was fine: the pattern list above had no entry for a scala mutable " +
        "collection, so three of them sat in a module this scan had been reading since it existed"),
    "Consistency.scala" ->
      ("one `LinkedHashSet` collecting the atoms of the premises, where the order is the variable " +
        "numbering the enumeration then runs over, so it has to be the order they were met in and " +
        "not the order a `Set` would hand back. Bounded by the sixteen atoms that file refuses " +
        "above, which is the same bound its own comment argues"),
    "Solver.scala" ->
      ("the whole state of a conflict-driven search: five arrays indexed by variable, the watch " +
        "lists indexed by literal, the trail, its level marks, the clause database and the " +
        "derivation. It is excused rather than reviewed away, and [[Excused]] carries the " +
        "measurement; what belongs here is that none of it escapes, since `Solver` is a private " +
        "class whose only public method returns an `Answer` built out of immutable values"),
    "Integrability.scala" ->
      ("one map from the text of a closed arithmetic fact to the theorem `Linarith` proved for it, " +
        "so that a fact used dozens of times is one node of the derivation rather than dozens of " +
        "copies of it; it lives as long as one builder, which is one call of `prove`, and never " +
        "leaves it, and what it holds is theorems, which are immutable"),
    "Pulses.scala" ->
      ("three atomics of the Temporal worker's heartbeats, `docs/adr/0094`, each written on one " +
        "thread and read on another: how many claims of a request are answered, which the search's " +
        "thread writes and the heartbeat's sends; how the activity ended, which only the heartbeat " +
        "is told; and whether the worker is stopping, which only goes from false to true. None is " +
        "read by a search, so no answer depends on one"),
    "Questions.scala" ->
      ("the Temporal SDK's own builder for a failure, filled and built in one expression, which is " +
        "the only way the SDK offers to make one"),
    "Serving.scala" ->
      ("the Temporal SDK's own builder for the worker's options, filled and built in one expression"),
    "Settings.scala" ->
      ("the Temporal SDK's own builder for how the connection's configuration is loaded, filled and " +
        "built in one expression"),
    "Worker.scala" ->
      ("the Temporal SDK's own builder for the client's options, filled and built in one expression"),
    "Resident.scala" ->
      ("one `AtomicReference` holding what the process that keeps the chain has in hand, " +
        "`docs/adr/0106`: the questions, the slots they run on, and why it is ending. The value is " +
        "immutable and replaced whole, so whether a question is taken and whether the process is ending " +
        "are read in one look. No check reads it, so no report depends on it"),
    "Notebook.scala" ->
      ("one `AtomicReference` holding the current `Session`, which is the whole mutable state of " +
        "the server and is mutable because a page is a long-lived process and a session is not: " +
        "`Session` itself is immutable and every command returns a new one, so the reference is " +
        "swapped rather than written into. Read and written under its own monitor since " +
        "2026-09-16, in `Notebook.advance` and nowhere else, because the pool runs two exchanges " +
        "at once and the atomic's own `updateAndGet` answers the wrong question here: it makes " +
        "the write safe by RE-APPLYING the command to a state its writer never read, which is " +
        "the reordering that file records rather than a defence against it"),
    "Export.scala" ->
      ("the tables of one body being written into Lean's export format: names to the index the " +
        "file gave them, each step's own name and sequent in arrays indexed by the step, and each " +
        "constant's definitional height. The format refers to everything by index and nanoda " +
        "refuses a record written twice under two indices, so what was written has to be found " +
        "again rather than rewritten. They live as long as one `Body`, which is one call of " +
        "`Prepared.body`, start from what the head's export already holds, and never leave it"),
    "Arena.scala" ->
      ("the expressions of one body as four integers apiece in fixed-size chunks, a hash index of " +
        "their numbers replaced whole when it doubles, and the count, each cell a one-element " +
        "collection. Measured on 2026-12-02: the whole library is 32.4 million expressions, and as " +
        "a `HashMap` from a case class to its index they held 8.1 GB of heap after a collection, " +
        "against 1.3 GB for the proof record being translated. It lives as long as the `Body` that " +
        "owns it and never leaves it"),
    "Server.scala" ->
      ("one `AtomicReference` holding the language server's client, the text of each open document " +
        "and its report, which is the whole state of a process an editor keeps for a session. The " +
        "state is an immutable value replaced whole; what goes inside `updateAndGet` is the " +
        "replacing of a map entry and never a check, since the function may run more than once, " +
        "and a report is stored only when the text it was checked from is still the one held"),
    "Replay.scala" ->
      ("where a build of the chain has got to: the developments it is inside, the steps finished, " +
        "and whether a changed one has been met. The chain's comprehension calls a step and has " +
        "nothing to pass from one to the next, so the caller of `Arrows.run` cannot carry it. Each " +
        "lives as long as one build, on the one thread that runs it, as an immutable value " +
        "replaced whole"),
    "Compiler.scala" ->
      ("what the compiler said during one compilation, which it says through a callback. It lives " +
        "as long as that call and leaves it as an immutable vector")
  )

  /**
   * The shapes mutable state arrives in without any of the words above being written.
   *
   * `scala mutable` was added on 2026-09-16 and found three collections nobody had reviewed, in
   * `Propositional.scala`, in a module this scan had been reading since it was written. That is the
   * same miss the list below was created for, one library along: `\bvar\b` says nothing about
   * `collection.mutable.ArrayBuffer.empty`, and a file can be built entirely out of the second
   * without ever writing the first.
   *
   * `java.util.regex` is not counted, for the reason [[ReviewedMutableState]] gives.
   */
  private val Hidden: Vector[(String, scala.util.matching.Regex)] = Vector(
    "builder" -> """\bnewBuilder\b|\bStringBuilder\b""".r,
    "java map/set" ->
      ("""\bjava\.util\.(concurrent\.)?\w*(HashMap|HashSet)\b""" +
        """|\bjava\.util\.Collections\.newSetFromMap\b""" +
        """|\bConcurrentHashMap\b""").r,
    "atomic" -> """\bAtomic(Integer|Long|Reference|Boolean)\b|@volatile\b""".r,
    "scala mutable" -> """\b(scala\.)?collection\.mutable\b|\bmutable\.[A-Z]|\bArrayBuffer\b""".r
  )

  /**
   * The lines of a source that are code, with the comment taken off each of them.
   *
   * String literals are not stripped, which is a known limit and the reason [[Forbidden]] holds no
   * pattern a docstring would write in prose: a construct named inside a string is counted, and the
   * cheapest defence against a false positive is to name constructs in comments rather than in
   * strings.
   *
   * **The comment comes off the line now, where until 2026-09-16 the line came off the census.**
   * This filtered whole lines, so `foo() // a var here` was scanned in full because it does not
   * *begin* with a comment marker, and a doc comment closed in the middle of a line took the code
   * after it out of the scan entirely. On 2026-09-16 four lines of this tree were the first shape
   * and none was the second, so what the repair buys is the next one somebody writes; the reader
   * that decides it is `scan.Comments`, shared with the five other sites that were asking
   * separately.
   */
  private def codeLines(text: String): Vector[(Int, String)] =
    Comments.codeLines(text).map(line => (line.number, line.code))

  private def sources: Vector[Path] =
    modules.flatMap { module =>
      // No `if exists` here any more: `modules` returns only the names that have a `src/main`, and
      // a guard that silently yields nothing is the hazard rather than the defence.
      val stream = Files.walk(root.resolve(s"modules/$module/src/main"))
      try stream.iterator().asScala.toVector.filter(_.toString.endsWith(".scala"))
      finally stream.close()
    }

  /**
   * Every directory under `modules/` holding test sources, and deliberately not [[modules]].
   *
   * That one selects on `src/main`, which is right for a census of the code and wrong here: a
   * module carrying tests and no main sources would sit outside this walk while looking included,
   * which is the failure the class comment is about read one level along. There is no such module
   * today. The point of reading the directory rather than reusing the other list is that there
   * does not have to be.
   */
  private def testSources: Vector[Path] = {
    val root = this.root.resolve("modules")
    val stream = Files.list(root)
    val directories =
      try stream.iterator().asScala.toVector.filter(Files.isDirectory(_)).map(_.getFileName.toString)
      finally stream.close()

    directories.sorted
      .filter(name => Files.isDirectory(root.resolve(name).resolve("src/test")))
      .flatMap { name =>
        val walk = Files.walk(root.resolve(name).resolve("src/test"))
        try walk.iterator().asScala.toVector.filter(_.toString.endsWith(".scala"))
        finally walk.close()
      }
  }

  /**
   * A top-level class declaration on one line, split into whether it is abstract, its name, and
   * what it extends. Fed by [[declarations]], which puts a wrapped declaration back on one line
   * before this ever sees it.
   *
   * Anchored to a line on purpose, and it is worth saying why, because the obvious repair for the
   * wrapped case was to let this pattern read across newlines instead and that repair is wrong.
   * A cross-line tail has to stop somewhere, `[^{]*` stops at the body, and a declaration with no
   * body does not have one: `class EmptySpec extends AnyFlatSpec` followed by another declaration
   * swallows it, and the second suite disappears from both assertions. Measured, four cases, the
   * cross-line pattern found one declaration where there were two, twice. Joining the
   * continuation lines first and keeping this pattern simple is correct on all four, and is less
   * machinery rather than more.
   *
   * It does admit one parenthesised parameter list, which nested parentheses defeat. That one is
   * survivable and stays: such a class has no public zero-argument constructor, so the framework
   * cannot instantiate it either, and a declaration this misses is not a suite that runs.
   */
  private val TopLevelClass =
    """^(abstract )?(?:final |sealed )*class ([A-Za-z0-9_]+)\s*(?:\([^)]*\))?\s+extends\s+(.*)$""".r

  /**
   * A file's lines of code with a wrapped declaration put back together.
   *
   * A line beginning `extends` or `with` continues the one above it, and nothing else is joined.
   * That narrowness is the property: two declarations can never merge, because the second begins
   * with `class`, so the hazard that a cross-line pattern introduces cannot arise here at all.
   */
  private def declarations(path: Path): Vector[String] =
    joinContinuations(codeLines(Files.readString(path)).map(_._2))

  /** Exposed so the probe below exercises the same joining the scan uses, not a copy of it. */
  private def joined(source: String): Vector[String] =
    joinContinuations(codeLines(source).map(_._2))

  private def joinContinuations(lines: Vector[String]): Vector[String] =
    lines.foldLeft(Vector.empty[String]) { (kept, line) =>
      val trimmed = line.trim
      if (kept.nonEmpty && (trimmed.startsWith("extends ") || trimmed.startsWith("with ")))
        kept.init :+ (kept.last.replaceAll("\\s+$", "") + " " + trimmed)
      else kept :+ line
    }

  /** The suite styles the framework discovers by, including the `Like` forms nothing here uses yet. */
  private val SuiteStyle =
    """\b(?:Any)?(?:FunSuite|FlatSpec|FunSpec|WordSpec|FreeSpec|PropSpec|FeatureSpec)(?:Like)?\b""".r

  /* ---------------------------------------------------- the scan can see something */

  // Floors and not equalities: files and lines are added every day and this is not a size budget.
  // Two readings with their dates, because one of them is not what it looks like. At `c2a2e33` on
  // 2026-09-16 this scan sees 156 files and 44975 lines of code over every module directory; on
  // 2026-09-12 it saw 118 files and 25251 lines, which is what the same scan saw of the same tree
  // while four of the ten directories were outside it. Half of each is a floor that a tree which
  // had genuinely lost its sources could not clear.
  //
  // **Almost none of that difference is the widening**, and the pair is written down to say so.
  // The four directories that came inside hold 10 files and 746 lines between them. The rest is
  // work in modules the scan was already reading: `theories` alone is 33221 lines, having gained
  // about 1700 on the day this was written. A reader who took the jump as the size of what had been
  // unscanned would be wrong by a factor of twenty, which is why a figure like this is quoted with
  // the commit it was taken at rather than as a property of the repository.
  "The scan" should "have found the sources, which is the way a census like this passes for free" in {
    val files = sources
    withClue(s"files found: ${files.size}\n") {
      files.size should be >= 77
    }

    val lines = files.map(path => codeLines(Files.readString(path)).size).sum
    withClue(s"lines of code found: $lines\n") {
      lines should be >= 21000
    }

    info(s"${files.size} files, $lines lines of code")
  }

  /**
   * The walk finds the modules, and it finds the ones a hand-written list had lost.
   *
   * The floor above would be cleared by a walk that had lost `sat` and `mark` between them,
   * because the six large modules carry almost all of the lines: that is exactly the state this
   * scan was in until 2026-09-16 and it was comfortably green. A floor on the size of the corpus
   * cannot see a module missing from it, so the modules are named here and the naming is checked
   * against `build.sbt` rather than against a second list.
   */
  it should "read every module the build aggregates, which a list in this file did not" in {
    val found = modules

    // The first half, and it is about this walk rather than about the build: a directory under
    // `modules/` that this scan does not reach is a module outside the census, which is the whole
    // defect. It reaches one by finding `src/main` under it, so what this catches is a module whose
    // sources are laid out some other way.
    val stream = Files.list(root.resolve("modules"))
    val directories =
      try stream.iterator().asScala.toVector.filter(Files.isDirectory(_)).map(_.getFileName.toString)
      finally stream.close()

    // One directory there legitimately holds no source, and it is invisible until somebody builds:
    // `modules/aggregate` is the project `build.sbt` calls `symbolum`, the pom that names the
    // others, and sbt CREATES that directory for its `target/` the first time the build runs. So
    // this walk sees one directory more in a tree anybody has compiled than in a fresh clone,
    // which is a difference that would have turned this assertion red on exactly the machines it
    // matters on -- and did not turn it red under the scan that first checked it, because that tree
    // had never been built. `DocumentationSpec` subtracts the same name for the same reason, and
    // the subtraction there reads like a no-op on a clean checkout and is not one.
    //
    // So the exemption is "holds no `src` at all", not a name, and it is bounded: a second
    // source-less directory is a question rather than a free pass.
    val sourceless = directories.filterNot(name => Files.isDirectory(root.resolve(s"modules/$name/src")))
    withClue(s"module directories under `modules/` holding no `src` at all: ${sourceless.mkString(", ")}\n") {
      sourceless.toSet.subsetOf(Set("aggregate")) shouldBe true
    }

    val skipped = directories.toSet -- found -- sourceless.toSet
    withClue(s"module directories this scan skips although they hold sources: ${skipped.mkString(", ")}\n") {
      skipped shouldBe empty
    }

    // The second half is the build's end of the same question: a project it aggregates has its
    // tests run, and a directory this scan reads has its sources censused. A name in one and not
    // the other is either a module that escaped the census or a project with no directory, and the
    // second is real: `symbolum` is the aggregating pom and lives in `modules/aggregate`, so it
    // appears here under the name the build gives it and not the name on disk.
    //
    // What this therefore does NOT catch, said because it is the same shape as the defect it
    // guards: a module whose project name differs from its directory name AND which has sources.
    // There is none, and `DocumentationSpec`'s walk over the same line has the same blind spot.
    val aggregated = "\\.aggregate\\(([^)]*)\\)".r
      .findFirstMatchIn(Files.readString(root.resolve("build.sbt")))
      .map(_.group(1).split(",").map(_.trim).toSet)
      .getOrElse(Set.empty)

    val unexplained =
      (aggregated -- found).filter(name => Files.isDirectory(root.resolve(s"modules/$name")))
    withClue(s"aggregated by the build, not censused here, and holding a directory: ${unexplained.mkString(", ")}\n") {
      unexplained shouldBe empty
    }

    // And the half that can go empty in the other direction: a walk returning nothing agrees with
    // every subtraction there is, and a regex matching nothing leaves `aggregated` empty so that
    // every difference above is empty too. The four named first were the ones outside the list this
    // replaced; `sat` is named twice in this repository's guards for that reason.
    found should contain allOf ("sat", "mark", "dist", "examples")
    found should contain allOf ("kernel", "logic", "theories", "checker", "core", "tactics")
    aggregated should contain("symbolum")
    aggregated.size should be > 8
  }

  it should "read a comment as a comment and a line of code as code" in {
    val sample =
      """/** A docstring that says var and while and null.
        |  * A continuation line that says return.
        |  */
        |// A line comment that says asInstanceOf.
        |val kept = 1
        |/* a one-line block that says var */
        |val alsoKept = 2""".stripMargin

    codeLines(sample).map(_._2.trim) shouldBe Vector("val kept = 1", "val alsoKept = 2")
  }

  it should "match each construct where it is written, and not where it is a longer word" in {
    val by = Forbidden.toMap

    by("var").findFirstIn("    private var index: Int = 0") shouldBe defined
    by("var").findFirstIn("  val variance = 1") shouldBe empty

    by("while").findFirstIn("      while (index < end) {") shouldBe defined
    by("while").findFirstIn("  val meanwhile = 1") shouldBe empty

    by("return").findFirstIn("        return Some(value)") shouldBe defined
    by("return").findFirstIn("  val returned = 1") shouldBe empty

    by("null").findFirstIn("  if (found == null) None") shouldBe defined
    by("null").findFirstIn("  val nullable = 1") shouldBe empty

    by("asInstanceOf").findFirstIn("  term.asInstanceOf[FVar]") shouldBe defined
    by("asInstanceOf").findFirstIn("  val asInstanceOfSomething = 1") shouldBe empty
  }

  /* ------------------------------------------------------------------ the census */

  "No source under modules/*/src/main" should "hold a var, a while, a return, a null or a cast" in {
    val found = for {
      path <- sources
      (number, line) <- codeLines(Files.readString(path))
      (name, pattern) <- Forbidden
      if pattern.findFirstIn(line).isDefined
      if !Excused.contains((path.getFileName.toString, name))
    } yield s"$name at $path:$number"

    withClue(s"${found.size} site(s):\n${found.mkString("\n")}\n") {
      found shouldBe empty
    }
  }

  it should "hold no mutable state a reader has not been told about" in {
    val found = for {
      path <- sources
      (_, line) <- codeLines(Files.readString(path))
      (_, pattern) <- Hidden
      if pattern.findFirstIn(line).isDefined
    } yield path.getFileName.toString

    val unreviewed = found.distinct.sorted.filterNot(ReviewedMutableState.contains)
    withClue(s"holding mutable state and not in the list: ${unreviewed.mkString(", ")}\n") {
      unreviewed shouldBe empty
    }

    // And the list is not passing by being a list of nothing: every entry is really there. An entry
    // that stopped matching would mean the state moved or the pattern broke, and either way the
    // sentence beside it has stopped describing the file it names.
    val stale = ReviewedMutableState.keys.toVector.sorted.filterNot(found.contains)
    withClue(s"reviewed and no longer holding any: ${stale.mkString(", ")}\n") {
      stale shouldBe empty
    }
  }

  it should "excuse nothing silently, and excuse nothing that is no longer there" in {
    // Each entry says which measurement bought it, and this reads that the sentence is there rather
    // than that the key is.
    Excused.values.foreach(reason => reason.length should be > 40)

    // The half that would otherwise rot. An excuse outlives what it excuses without failing
    // anything: the construct is rewritten, the entry stays, and the next one to arrive in that file
    // is waved through by a sentence written about something else. So every entry is asserted to be
    // spending itself, by the same argument `ReviewedMutableState` is checked with one test above.
    val sites = for {
      path <- sources
      (_, line) <- codeLines(Files.readString(path))
      (name, pattern) <- Forbidden
      if pattern.findFirstIn(line).isDefined
    } yield (path.getFileName.toString, name)

    val stale = Excused.keys.toVector.sorted.filterNot(sites.contains)
    withClue(s"excused and no longer present: ${stale.mkString(", ")}\n") {
      stale shouldBe empty
    }
  }

  /* ------------------------------------------- the suites, and the name they are counted by */

  /**
   * A suite is found by its class and counted by its file name, and those were different numbers.
   *
   * On 2026-09-16 at `fb3f45a` this tree held 169 classes extending a suite style and 168 files
   * named `*Spec.scala`. The odd one was `NegativeFractionTestSimple.scala` under `core`: a real
   * `AnyFlatSpec` with three tests, there since the first commit, discovered and run by the
   * framework and invisible to every count anybody took on the file name. It is renamed in the
   * change that adds this, so the two numbers agree today and this is what says so tomorrow.
   *
   * **The assertion deliberately holds no number.** A count here would be a pin that has to be
   * moved every time a suite is added, and a pin nobody wants to move is one somebody eventually
   * updates without reading. The invariant the count stood for is structural instead: a class the
   * framework will run lives in a file that carries its own name and ends in `Spec`. Nothing to
   * update, and red on the next exception rather than on the next suite.
   *
   * The other way considered was an excused entry, the way [[Excused]] carries a construct that
   * stays. It was rejected because an excusal records a decision somebody took, and nobody ever
   * took this one: the file was named that way at the first commit and no argument was ever made
   * for it.
   *
   * == What this does not cover ==
   *
   * The obvious answer is wrong and was written here first, so it is worth stating before the real
   * one: **a suite extending a base class of this repository's own does not escape.** The thought
   * is that [[SuiteStyle]] reads style names rather than supertypes, because a test cannot see the
   * classpath the framework scans, so `class FooSpec extends OurBase` matches no style and is not
   * counted. True, and it is caught by the other end of the same test: a class extending something
   * unrecognised is exactly what the second assertion refuses, so that file turns this red and asks
   * the question rather than passing quietly. Checked case by case against the two patterns, not
   * reasoned about: an unrecognised supertype fails, whether or not the class is named `Spec`; an
   * **abstract** class extending a style is excluded from the count and not flagged, which is
   * right, since the framework does not run one.
   *
   * There is no such base class today and, measured 2026-09-16, nowhere for one to come from
   * unseen: no trait and no abstract class in the tree extends a suite style, so there is no
   * intermediary to inherit from until somebody writes one, and writing one is a visible addition
   * that lands in the case above.
   *
   * What genuinely escapes is narrower. A declaration this pattern does not read at all is neither
   * counted nor flagged, and the one that matters is a class with constructor parameters, which
   * [[TopLevelClass]] does not match; that is survivable only because such a class has no public
   * zero-argument constructor and the framework cannot instantiate it either. And this is a regular
   * expression over source text where the framework scans compiled classes, so the two can disagree
   * in principle: what makes that tolerable is that the disagreement shows up as a suite this scan
   * cannot see, which is the direction the floors below point.
   *
   * The floors are the other stated limit. They are half of the readings of 2026-09-16 and they
   * catch a walk that finds nothing; they do not catch a walk that finds half the tree, and a count
   * just over the floor would pass while the tree was broken. Raising them to fit would turn them
   * back into the pin this test exists to avoid, so the gap is named rather than closed.
   */
  "Every suite" should "live in a file that carries its own name and ends in Spec" in {
    val files = testSources

    // The same vacuity guard the census above carries, for the same reason and against a different
    // walk: a wrong root or a build that moved the tests returns nothing, and a scan with no
    // subjects agrees with every assertion under it. 177 files and 169 suites on 2026-09-16 at
    // `fb3f45a`; half of each, because tests are added daily and this is not a size budget.
    withClue(s"test source files found: ${files.size}\n") {
      files.size should be >= 88
    }

    val declared = for {
      path <- files
      line <- declarations(path)
      declaration <- TopLevelClass.findFirstMatchIn(line)
      if Option(declaration.group(1)).isEmpty
      if SuiteStyle.findFirstIn(declaration.group(3)).isDefined
    } yield (path, declaration.group(2))

    withClue(s"suites found: ${declared.size}\n") {
      declared.size should be >= 84
    }

    // The floors above catch a walk that finds nothing. This catches the way it could find
    // everything it looks for and still miss a module, which is the failure the walk was chosen
    // to avoid and does not fully avoid. [[testSources]] has no hand-written list of modules, but
    // it does have a hand-written path: a module that moved its test sources with
    // `Test / scalaSource` would be outside the census while every count above stayed plausible.
    // That is `sat` and `mark` sitting outside the main scan with 34 `var` between them, one
    // level along and one size smaller. There is no such override today and this is what says so,
    // with no list and no number in it; the sibling assertion above does the same job for the
    // main sources by reading `build.sbt`'s own aggregation.
    val overrides = """(?m)^\s*Test\s*/\s*(scalaSource|sourceDirectory|unmanagedSourceDirectories)""".r
      .findAllIn(Files.readString(root.resolve("build.sbt")))
      .toVector
    withClue(s"build.sbt redefines where test sources live: ${overrides.mkString(", ")}\n") {
      overrides shouldBe empty
    }

    val misnamed = declared.flatMap { case (path, name) =>
      val file = path.getFileName.toString
      Vector(
        Option.when(file != s"$name.scala")(s"$path declares `$name`, so the file should be $name.scala"),
        Option.when(!name.endsWith("Spec"))(s"$path declares `$name`, which does not end in Spec")
      ).flatten
    }

    withClue(s"${misnamed.size} suite(s) the file name does not find:\n${misnamed.mkString("\n")}\n") {
      misnamed shouldBe empty
    }

    info(s"${declared.size} suites over ${files.size} test source files")
  }

  it should "be found by a pattern that reads a declaration and not a mention of one" in {
    // The discipline the class comment states: a pattern is pointed at a line it must match and a
    // line it must not, because a regular expression that has quietly stopped matching makes every
    // scan under it green.
    val matched = TopLevelClass.findFirstMatchIn("class ExampleSpec extends AnyFlatSpec with Matchers {")
    matched.map(_.group(2)) shouldBe Some("ExampleSpec")
    matched.flatMap(m => SuiteStyle.findFirstIn(m.group(3))) shouldBe Some("AnyFlatSpec")

    // Abstract, which the framework does not run and this therefore lets through.
    TopLevelClass
      .findFirstMatchIn("abstract class ExampleBase extends AnyFlatSpec")
      .flatMap(m => Option(m.group(1))) shouldBe Some("abstract ")

    // The joining, and the three shapes that decided how narrow it had to be. A wrapped
    // declaration must come back as one; two declarations must stay two whether or not the first
    // has a body. That last one is what refuted the obvious repair: a pattern reading across
    // newlines swallowed the declaration below a bodyless one, and the second suite vanished from
    // both assertions, which is the defect this test exists for arriving by the door marked exit.
    def namesIn(source: String): Vector[(String, String)] =
      joined(source).flatMap(TopLevelClass.findFirstMatchIn).map(m => (m.group(2), m.group(3).trim))

    namesIn("class SomethingVeryLongSpec\n    extends AnyFlatSpec\n    with Matchers {") shouldBe
      Vector(("SomethingVeryLongSpec", "AnyFlatSpec with Matchers {"))

    namesIn("class Alpha extends AnyFlatSpec {\n}\nclass Beta extends Ordering[Int] {") shouldBe
      Vector(("Alpha", "AnyFlatSpec {"), ("Beta", "Ordering[Int] {"))

    namesIn("class EmptySpec extends AnyFlatSpec\nclass OtherSpec extends AnyFlatSpec {") shouldBe
      Vector(("EmptySpec", "AnyFlatSpec"), ("OtherSpec", "AnyFlatSpec {"))

    // A class that is not a suite, and a suite style named in prose rather than declared.
    TopLevelClass
      .findFirstMatchIn("class Helper extends Ordering[Int] {")
      .flatMap(m => SuiteStyle.findFirstIn(m.group(3))) shouldBe empty
    TopLevelClass.findFirstMatchIn("  val note = 1 // every AnyFlatSpec here") shouldBe empty

    // And the property the whole check rests on, asked as a question about the tree rather than as
    // a list of the styles in it. A list would be a pin again: it goes red the day somebody writes
    // a perfectly good `AnyFunSuite`, and a pin that fails on a benign change is one people learn
    // to update without reading. What is actually worth catching is the other direction, a class
    // this pattern does not recognise as a suite, because that is a suite the count cannot see.
    //
    // It is empty today: every top-level class under `src/test` extends a suite style. A helper
    // class arriving here turns this red, which is the intended cost -- it is a question (is that
    // a suite?) rather than a free pass, the way a second source-less module directory is above.
    val unrecognised = for {
      path <- testSources
      line <- declarations(path)
      declaration <- TopLevelClass.findFirstMatchIn(line)
      if SuiteStyle.findFirstIn(declaration.group(3)).isEmpty
    } yield s"$path declares `${declaration.group(2)}` extending ${declaration.group(3).trim}"

    withClue(
      s"top-level classes under src/test this pattern does not read as a suite:\n" +
        s"${unrecognised.mkString("\n")}\n") {
      unrecognised shouldBe empty
    }
  }
}
