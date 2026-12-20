package garden.xeno.symbolum.warm

import garden.xeno.symbolum.logic.{Arrows, Classical, LogicError}

import java.lang.reflect.InvocationTargetException
import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*
import scala.util.Using

/**
 * The standard chain built once and kept, answering for the sources as they are now.
 *
 * A check compiles the files of `theories` that differ from the ones the chain was built from, loads
 * what they change in a loader of its own, and runs the chain's own comprehension again over
 * [[Replay]], which answers every step before the first changed one from memory. So what is run is
 * the code the suite runs, in the order the chain gives it, and nothing here knows a development by
 * name. `docs/adr/0096` is the decision.
 *
 * The kernel, the logic and every class of them belong to the JVM and are never loaded twice, which
 * is what makes a theorem of the kept chain and one of the edited code the same type. An edit to them
 * is refused for that reason: the server has to be started again.
 *
 * A pass here is for writing a proof, and the suite is what says the proof is in.
 */
final class Warm(sources: Sources, original: Classes, compiler: Compiler) {
  import Warm.*

  // Without this the chain would come from the JVM's own classes, which no edit replaces, and every
  // check would answer from memory whatever the sources said.
  require(original.units(Chain), s"the classes the chain is to be built from do not hold $Chain")

  private val before = sources.read()
  private val base = new Classes.Loader(original.bytes, getClass.getClassLoader)

  private val (order, kept): (Vector[Step], Map[Step, Any]) = {
    val recording = new Recording
    construct(base, recording).fold(error => throw new IllegalStateException(s"the chain does not build: ${error.message}"), identity)
    (recording.kept.map(_._1), recording.kept.toMap)
  }

  private val owners: Set[String] = order.map(_.owner).toSet

  /** The owners whose steps are inside one of `owner`'s. The chain's own comprehension holds them all. */
  private def inside(owner: String): Set[String] =
    if (owner == Chain) owners else order.filter(_.path.init.contains(owner)).map(_.owner).toSet

  /** Check the sources as they are, to the last development edited or, with `all`, to the end of the chain. */
  def check(all: Boolean): Verdict = {
    val now = sources.read()
    val edited = now.filter((file, text) => !before.get(file).contains(text)).keySet
    val gone = before.keySet -- now.keySet
    val fixed = (edited ++ gone).filterNot(sources.replaceable)
    if (fixed.nonEmpty || gone.nonEmpty)
      Verdict.Refused(s"${(fixed ++ gone).toVector.sorted.mkString(", ")} changed or went, and only an edit to a development can be replayed: start the server again")
    else if (edited.isEmpty) Verdict.Refused("nothing differs from the sources the chain was built from")
    else {
      val started = System.nanoTime()
      compiler.compile(edited.toVector.sorted) match {
        case Left(problems) => Verdict.DoesNotCompile(problems)
        case Right(compiled) => replay(compiled, (System.nanoTime() - started) / 1000000, all)
      }
    }
  }

  private def replay(compiled: Classes, compiling: Long, all: Boolean): Verdict = {
    val changedClasses = compiled.bytes.filterNot((name, code) => original.bytes.get(name).exists(_.sameElements(code)))
    val edited = changedClasses.keySet.map(Classes.unit)
    // The classes an edit no longer produces stay, and so do their mentions: one the edit removed
    // costs a step run for nothing.
    val merged = original.withOver(compiled)
    val reloaded = merged.reloading(edited, Chain)
    // Every development mentions the chain, for its own `standard`, and none reads it while being built.
    val changed = (owner: String) => merged.runs(owner, edited, owners + Chain, inside(owner) + Chain)
    if (edited.isEmpty) Verdict.Refused("the edit changes no class, so there is nothing to run")
    else {
      // The chain's own code, read as a development's: the naturals are built by it and not in a step.
      val fromTheTop = merged.runs(Chain, edited, owners, inside(Chain))
      val last = if (all) None else Replay.last(order, edited, changed)
      if (last.isEmpty && !all && !fromTheTop)
        Verdict.Refused(s"no development of the chain runs ${edited.map(_.split('.').last).toVector.sorted.mkString(", ")}")
      else {
        val replay = new Replay(
          if (fromTheTop) Map.empty else kept, changed, usable(reloaded), if (fromTheTop && !edited.exists(owners)) None else last)
        val fresh = new Classes.Loader(merged.bytes.filter((name, _) => reloaded(Classes.unit(name))), base)
        val started = System.nanoTime()
        val outcome =
          try construct(fresh, replay).fold(error => Some(error.message), _ => None)
          catch {
            case Replay.Stopped => None
            case mismatch: LinkageError =>
              Some(s"$mismatch\nA development not edited was compiled against what this edit changed: run the suite, or start the server again")
            case scala.util.control.NonFatal(thrown) =>
              Some((thrown.toString +: thrown.getStackTrace.take(8).map(at => s"  at $at").toVector).mkString("\n"))
          }
        val times = Times(compiling, (System.nanoTime() - started) / 1000000, replay.reused, replay.ran)
        val unrun = if (outcome.isDefined) Vector.empty else last.fold(Vector.empty)(step => order.drop(order.indexOf(step) + 1))
        // A pass is a claim about the edited step, so it is given only where that step is seen to have run.
        val missed = last.filter(step => outcome.isEmpty && !replay.ran.exists(_._1 == step))
        missed match {
          case Some(step) => Verdict.Refused(s"${step.shown} was edited and did not run, which is a defect of this tool: run the suite")
          case None       => outcome.fold(Verdict.Builds(times, unrun))(Verdict.Fails(times, _))
        }
      }
    }
  }
}

object Warm {

  private val Chain = "garden.xeno.symbolum.theories.Chain"

  final case class Times(compiling: Long, building: Long, reused: Int, ran: Vector[(Step, Long)]) {
    def shown: String =
      f"compiled in ${compiling / 1000.0}%.1f s, built in ${building / 1000.0}%.1f s: $reused steps kept, ${ran.size} run\n" +
        ran.map((step, ms) => f"  ${step.shown} ${ms / 1000.0}%.1f s").mkString("\n")
  }

  /** What a check says. */
  enum Verdict {

    /** Every step run was built; `unrun` are the ones after it that were not asked for. */
    case Builds(times: Times, unrun: Vector[Step])
    case Fails(times: Times, reason: String)
    case DoesNotCompile(problems: Vector[String])

    /** Nothing was run, so nothing was learned about the sources. */
    case Refused(why: String)

    def shown: String = this match {
      case Builds(times, unrun) =>
        s"BUILDS\n${times.shown}" +
          (if (unrun.isEmpty) "" else s"\nnot run, ${unrun.size} steps that finish after it: ${unrun.map(_.shown).mkString(", ")}")
      case Fails(times, reason)     => s"FAILS\n$reason\n${times.shown}"
      case DoesNotCompile(problems) => s"DOES NOT COMPILE\n${problems.mkString("\n")}"
      case Refused(why)             => s"NOT RUN\n$why"
    }

    def exit: Int = this match {
      case _: Builds         => 0
      case _: Fails          => 1
      case _: DoesNotCompile => 1
      case _: Refused        => 2
    }
  }

  /** `Chain.construct` over the standard classical logic, as `loader` sees the chain. */
  private def construct(loader: ClassLoader, arrows: Arrows): Either[LogicError, AnyRef] = {
    val chain = Class.forName(s"$Chain$$", true, loader)
    val construct = chain.getMethod("construct", classOf[Classical], classOf[Arrows])
    try
      // The field is static, so the object it is asked of is not looked at.
      construct.invoke(chain.getField("MODULE$").get(chain), Classical.standard, arrows) match {
        case Right(built: AnyRef)     => Right(built)
        case Left(error: LogicError) => Left(error)
        case other                   => throw new IllegalStateException(s"Chain.construct answered $other")
      }
    catch { case wrapped: InvocationTargetException => throw wrapped.getCause }
  }

  /** Whether `value` holds no object of a class in `reloaded`, looking into collections and tuples. */
  private def usable(reloaded: Set[String])(value: Any): Boolean = value match {
    case map: scala.collection.Map[?, ?] => map.forall((key, held) => usable(reloaded)(key) && usable(reloaded)(held))
    case several: Iterable[?]            => several.forall(usable(reloaded))
    case tuple: Tuple                    => tuple.productIterator.forall(usable(reloaded))
    case other                           => !reloaded(Classes.unit(other.getClass.getName))
  }

  /** The chain of the checkout at `root`, whose `theories` classes are in `classes`. */
  def start(root: Path, classes: Path, classpath: String, options: Vector[String]): Warm =
    new Warm(Sources(root), Classes.read(classes), new Compiler(classpath, options))
}

/** The main sources a chain is built from: the developments, which can be replayed, and what they stand on. */
final case class Sources(root: Path) {
  private val developments = root.resolve("modules/theories/src/main")
  private val below = Vector("kernel", "sat", "logic").map(module => root.resolve(s"modules/$module/src/main"))

  def replaceable(file: Path): Boolean = file.startsWith(developments)

  def read(): Map[Path, String] =
    (developments +: below).flatMap { directory =>
      Using.resource(Files.walk(directory))(_.iterator.asScala.filter(_.toString.endsWith(".scala")).toVector)
    }.map(file => file -> Files.readString(file)).toMap
}
