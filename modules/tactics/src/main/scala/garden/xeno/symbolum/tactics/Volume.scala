package garden.xeno.symbolum.tactics

import java.lang.management.ManagementFactory

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.theories.*

/**
 * What each source of candidate claims yields when it is run for all it has: how fast, how much
 * passes the exact screen, how much of that a procedure had not already settled, and how much is
 * proved.
 *
 * {{{
 *   sbt "tactics/runMain garden.xeno.symbolum.tactics.Volume collatz 40"
 * }}}
 *
 * prints one row of the table in `docs/evaluation.md`, and what the row was counted from. The
 * argument is the source and the number of its survivors to put to the prover.
 *
 * == Two passes, and what each one is about ==
 *
 * The first makes every candidate the source has and puts it to the screen that source has: the
 * model for a mutation, an ideal membership for a sum of radicals, agreement with exact values past
 * the fit for a finite sum or a count. It is timed, and its rate is claims made **and** screened.
 *
 * The second puts survivors to [[Novelty]], which costs a second or more each, so it takes a sample:
 * evenly spaced over the survivors in the order they were made, so that two runs take the same ones
 * ([[Mutations.spaced]]). Everything said of a sample is printed with its size.
 *
 * == What the columns do not say ==
 *
 * **Not `Immediate` is a low bar.** It says the ring normalisation does not settle the claim by
 * itself. A claim the library already holds is not immediate either, so those are counted apart, and
 * a survivor nobody proved is false, true or unprovable, which the screen cannot tell.
 *
 * **Proved is by the tactic surface or by the source's own certifier**, whichever has it. For a
 * mutation there is only the first.
 */
final class Volume private (chain: Chain, novelty: Novelty, threads: Int) {

  import Volume.*

  /** Everything the source has, made and screened. */
  def screened(source: Source): Screened = source match {
    case Source.Mutations => mutations(Library.of(chain))
    case Source.Algebraic => radicals(Radicals)
    case Source.Family => sums(Mutations.spaced(Summands, SummandSample))
    case Source.Collatz => censuses(Census.Collatz)
  }

  /** The survivors read by the novelty scale, `sample` of them. */
  def read(screened: Screened, sample: Int): Vector[Read] =
    Parallel.map(Mutations.spaced(screened.survivors, sample), threads) { survivor =>
      val reading = novelty.of(survivor.claim).toOption
      Read(
        survivor,
        reading.map(_.standing),
        reading.exists(_.report.outcome == Cost.Outcome.Proved) || survivor.certified()
      )
    }

  /** The mutations of one library's lemmas, put to the model. */
  def mutations(library: Library): Screened = {
    val refutation = Refutation.over(chain)
    timed {
      val made = Mutations.of(library, chain.widest.theory)
      made -> Parallel.map(made, threads)(mutant => mutant -> refutation.counterexample(Vector.empty, mutant.claim))
    } { case (made, outcomes) =>
      Tally(
        made.length,
        outcomes.collect { case (mutant, _: Refutation.Survived | _: Refutation.NoCounterexample) =>
          Survivor(s"${mutant.from}: ${mutant.change}", mutant.claim, () => false)
        },
        outcomes.map { case (_, outcome) => outcome.getClass.getSimpleName }
      )
    }
  }

  /** The polynomials found for these sums of radicals, put to the ideal of the roots. */
  def radicals(sums: Vector[Vector[Algebraic.Root]]): Screened = {
    val algebraic = Algebraic(chain, Algebraic.Digits)
    timed(Parallel.map(sums, threads)(roots => roots -> algebraic.proposed(roots).map(_._1))) { proposed =>
      val screened = proposed.map {
        case (roots, Right(coefficients)) =>
          if (algebraic.reduced(roots, coefficients)._1.nonEmpty) Left("not in the ideal")
          else
            algebraic
              .claiming(roots, coefficients)
              .left
              .map(_ => "not stated")
              .map(claim =>
                Survivor(
                  roots.map(root => s"${root.radicand}^(1/${root.degree})").mkString(" + "),
                  claim,
                  () => algebraic.certifying(roots, coefficients).isInstanceOf[Algebraic.Outcome.Found]
                )
              )
        case (_, Left(stopped)) => Left(stopped.productPrefix)
      }
      Tally(proposed.length, screened.collect { case Right(survivor) => survivor }, screened.map(_.fold(identity, _ => "in the ideal")))
    }
  }

  private lazy val family: Family =
    Family.construct(chain).fold(error => throw new IllegalStateException(error.message), identity)

  /** The closed forms fitted to the sums of these summands, agreeing past the fit. */
  def sums(summands: Vector[String]): Screened =
    timed(Parallel.map(summands, threads)(text => text -> chain.widest.term(text, summandType).toOption.map(family.fitted))) {
      fits =>
        Tally(
          fits.length,
          fits.collect { case (text, Some(Right(fit))) => Survivor(text, fit.claim, () => certifies(fit.claim)) },
          fits.map {
            case (_, None) => "not a term"
            case (_, Some(result)) => result.fold(_.productPrefix, _ => "fitted")
          }
        )
    }

  /** The counts of residue classes along a map, each made a claim about the sum of its differences. */
  def censuses(map: Census.Shortcut): Screened =
    timed(Parallel.map(Census.Questions, threads)(question => question -> fit(question, map))) { fits =>
      Tally(
        fits.length,
        fits.collect { case (question, Right(claim)) => Survivor(question.show, claim, () => certifies(claim)) },
        fits.map { case (_, result) => result.fold(_.productPrefix, _ => "fitted") }
      )
    }

  /**
   * The claim that the partial sums of the count's differences are the count's own closed form.
   *
   * The differences are fitted, the sum of that fit is fitted again by [[Family]], and what comes
   * back is a statement about a finite sum of a polynomial. **That the count is that sum is the
   * step no theorem here takes**: it is what the counting saw at [[Census.Terms]] values of `k`.
   */
  private def fit(question: Census.Question, map: Census.Shortcut): Either[Family.Outcome, Term] = {
    val counts = Census.counts(question, map)
    for {
      summand <- family.through(counts.zip(counts.drop(1)).map { case (before, after) => after - before })
      fitted <- family.fitted(summand)
    } yield fitted.claim
  }

  private def show(claim: Term): String = chain.widest.show(claim)

  private def certifies(claim: Term): Boolean =
    chain.induct.prove(claim, Family.equationsOf(chain)).isRight

  private val summandType: Type = Type.fun(Refutation.naturalType, Real.realType)
}

object Volume {

  /** The sources that exist. A local model proposing statements is a fifth and is not here: it waits for hardware. */
  enum Source {
    case Mutations, Algebraic, Family, Collatz
  }

  /** A claim that passed its source's screen, and the source's own certifier, asked only when called. */
  final case class Survivor(label: String, claim: Term, certified: () => Boolean)

  /** What a first pass made: how many candidates, the survivors, and what became of every one. */
  final case class Tally(candidates: Int, survivors: Vector[Survivor], outcomes: Vector[String])

  /** A first pass with what it cost. Two candidates that come to one claim are one survivor. */
  final case class Screened(tally: Tally, seconds: Double) {
    def candidates: Int = tally.candidates
    def passed: Int = tally.survivors.length
    lazy val survivors: Vector[Survivor] = tally.survivors.distinctBy(_.claim)
    def outcomes: Vector[(String, Int)] = tally.outcomes.groupBy(identity).view.mapValues(_.length).toVector.sorted
  }

  /** What the novelty scale said of one survivor, and whether anything proved it. */
  final case class Read(survivor: Survivor, standing: Option[Novelty.Standing], proved: Boolean)

  private def timed[A](work: => A)(tally: A => Tally): Screened = {
    val started = System.nanoTime()
    val counted = tally(work)
    Screened(counted, (System.nanoTime() - started) / 1e9)
  }

  /**
   * The sums of radicals [[Source.Algebraic]] is asked for: every pair of these roots, one taken
   * twice included, and every three different square roots.
   *
   * `8` and `12` are there beside `2` and `3` on purpose. `2^(1/2) + 8^(1/2)` satisfies a polynomial
   * of degree two that the other choices of sign do not, so its candidate is one the numbers support
   * and the exact screen refuses.
   */
  val Radicals: Vector[Vector[Algebraic.Root]] = {
    val square = Vector(2, 3, 5, 6, 7, 8, 10, 12).map(n => Algebraic.Root(2, BigInt(n)))
    val cube = Vector(2, 3, 4, 5).map(n => Algebraic.Root(3, BigInt(n)))
    val all = square ++ cube
    val pairs = for {
      first <- all.indices.toVector
      second <- first until all.length
    } yield Vector(all(first), all(second))
    pairs ++ square.combinations(3)
  }

  /**
   * The summands [[Source.Family]] is asked for: every expression with up to three leaves over the
   * index, one, two and a power of two, under the four operations.
   */
  val Summands: Vector[String] = {
    val leaves = Vector("real_of_num i", "1", "2", "Power 2 i")
    def joined(left: Vector[String], right: Vector[String]): Vector[String] =
      for { a <- left; operator <- Vector("+", "-", "*", "/"); b <- right } yield s"($a) $operator ($b)"
    val two = joined(leaves, leaves)
    (leaves ++ two ++ joined(two, leaves) ++ joined(leaves, two)).map(body => s"\\i:num. $body")
  }

  /** How many of [[Summands]] a pass takes, evenly spaced: each costs a rewriting of eleven sums. */
  val SummandSample: Int = 300

  /** Over the standard chain. */
  lazy val standard: Volume = new Volume(Chain.standard, Novelty.standard, Parallel.threads)

  /** Over the standard chain with a number of threads of one's own. */
  def apply(threads: Int): Volume = new Volume(Chain.standard, Novelty.standard, threads)

  /** One row of the table, from the two passes. */
  def row(source: Source, screened: Screened, read: Vector[Read]): String = {
    def standing(of: Novelty.Standing): Int = read.count(_.standing.contains(of))
    val news = read.length - standing(Novelty.Standing.Immediate)
    Vector(
      source.toString,
      screened.candidates.toString,
      f"${screened.candidates / screened.seconds}%.1f",
      share(screened.passed, screened.candidates),
      share(news, read.length),
      share(standing(Novelty.Standing.Known), read.length),
      share(read.count(_.proved), read.length)
    ).mkString("| ", " | ", " |")
  }

  /** `3 of 4, 75.0%`, or the count alone where there is nothing to take a share of. */
  def share(part: Int, whole: Int): String =
    if (whole == 0) "none" else f"$part of $whole, ${100.0 * part / whole}%.1f%%"

  /** Under which conditions a run was taken, which is what a rate means nothing without. */
  private def conditions: String = {
    val system = ManagementFactory.getOperatingSystemMXBean
    val commit = Build.reproducibleCommit().fold(_.mkString("no commit: ", "; ", ""), identity)
    f"$commit, ${Parallel.threads} threads, load average ${system.getSystemLoadAverage}%.1f on ${system.getAvailableProcessors} processors"
  }

  /** The source and the number of survivors to read, or nothing where the arguments name neither. */
  def request(arguments: Vector[String]): Option[(Source, Int)] =
    for {
      name <- arguments.headOption
      source <- Source.values.find(_.toString.equalsIgnoreCase(name))
      sample <- arguments.lift(1).fold(Some(40))(_.toIntOption)
    } yield (source, sample)

  /** What a run prints: what the first pass made, the row, and each claim read that is not immediate. */
  def report(volume: Volume, source: Source, screened: Screened, sample: Int): Vector[String] = {
    val read = volume.read(screened, sample)
    val named = (one: Read) => one.standing.fold("Refused")(_.toString)
    val outcomes = screened.outcomes.map((name, count) => s"$name $count").mkString(", ")
    val standings = read.groupBy(named).view.mapValues(_.length).toVector.map((name, count) => s"$name $count").sorted

    Vector(
      conditions,
      s"screened in ${screened.seconds.round} s: $outcomes",
      s"${screened.survivors.length} different claims among the ${screened.passed} that passed"
    ) ++ Option.when(source == Source.Collatz)(control(volume, screened)) ++ Vector(
      s"read ${read.length}: ${standings.mkString(", ")}",
      row(source, screened, read)
    ) ++ read.filter(one => !one.standing.contains(Novelty.Standing.Immediate)).map { one =>
      s"  ${named(one)}${if (one.proved) ", proved" else ""}  " +
        s"${one.survivor.label}  ${volume.show(one.survivor.claim)}"
    }
  }

  def main(arguments: Array[String]): Unit =
    request(arguments.toVector) match {
      case None =>
        System.err.println(s"usage: Volume ${Source.values.mkString("|").toLowerCase} [survivors to read]")
        sys.exit(2)
      case Some((source, sample)) =>
        report(standard, source, standard.screened(source), sample).foreach(println)
    }

  /** The control: which fitted questions count the same along every perturbed map. */
  private def control(volume: Volume, screened: Screened): String = {
    val fitted = screened.tally.survivors.map(_.label).toSet
    val (alike, different) = Census.Questions.partition(question => unchanged(question))
    val about = different.map(_.show).filter(fitted.contains)
    s"${share(alike.map(_.show).count(fitted.contains), fitted.size)} of the fitted questions count the same along " +
      s"${Census.Controls.map(_.show).mkString(", ")}; the fitted ones that do not: ${about.mkString(", ")}\n" +
      s"asked of every question, ${share(alike.length, Census.Questions.length)} count the same; the others: " +
      different.map(_.show).mkString(", ") + "\n" +
      Census.Controls.map(map => s"${map.show}: ${share(volume.censuses(map).passed, Census.Questions.length)} fitted").mkString("; ")
  }

  /** Whether the question has the same counts along the Collatz map and along every control. */
  def unchanged(question: Census.Question): Boolean = {
    val counts = Census.counts(question, Census.Collatz)
    Census.Controls.forall(Census.counts(question, _) == counts)
  }
}
