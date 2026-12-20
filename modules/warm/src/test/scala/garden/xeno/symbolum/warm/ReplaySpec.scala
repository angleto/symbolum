package garden.xeno.symbolum.warm

import garden.xeno.symbolum.logic.{Arrows, LogicError, MissingDefinition}

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/** The rule of a replay, over a chain of four steps that counts what it runs. */
class ReplaySpec extends AnyFlatSpec with Matchers {

  private object First
  private object Outer
  private object Inner
  private object Last

  private def name(owner: AnyRef): String = Classes.unit(owner.getClass.getName)

  /** `First`, then `Outer` with `Inner` and a second `First` inside it, then `Last`. */
  private def chain(broken: Boolean = false)(using arrows: Arrows): Either[LogicError, String] =
    for {
      first <- arrows.run(First)(Right("first"))
      outer <- arrows.run(Outer)(for {
        inner <- arrows.run(Inner)(if (broken) Left(MissingDefinition("inner")) else Right(s"$first inner"))
        again <- arrows.run(First)(Right("again"))
      } yield s"$inner $again")
      last <- arrows.run(Last)(Right(s"$outer last"))
    } yield last

  // Every owner here is nested in this class, so they share a unit and the paths tell them apart.
  private def recorded: Vector[(Step, Any)] = {
    val recording = new Recording
    chain()(using recording) shouldBe Right("first inner again last")
    recording.kept
  }

  "A recording" should "keep every step in the order they finish, two of one name apart" in {
    recorded.map(_._2) shouldBe Vector("first", "first inner", "again", "first inner again", "first inner again last")
    recorded.map(_._1).distinct should have size 5
  }

  private val steps = recorded.map(_._1)

  /** Replays with the steps at `changed` changed. Read by position, since the owners share a unit. */
  private def replaying(changed: Set[Int], usable: Any => Boolean = _ => true, last: Option[Step] = None): Replay = {
    var met = -1
    // The order steps are entered in, which is not the one they finish in: the outer before the inner.
    val entered = Vector(0, 3, 1, 2, 4)
    new Replay(recorded.toMap, _ => { met += 1; changed(entered(met)) }, usable, last)
  }

  "A replay" should "run nothing when no step changed" in {
    val replay = replaying(Set.empty)
    chain(broken = true)(using replay) shouldBe Right("first inner again last")
    replay.ran shouldBe empty
    replay.reused shouldBe 3
  }

  it should "run every step from the first changed one on, and none before it" in {
    // The outer step's answer is not usable, as it is not when a class inside it was loaded again.
    val replay = replaying(Set(1), usable = _ != "first inner again")
    chain()(using replay) shouldBe Right("first inner again last")
    replay.ran.map(_._1) shouldBe Vector(steps(1), steps(2), steps(3), steps(4))
    replay.reused shouldBe 1
  }

  it should "run a step whose answer is made of classes loaded again, without calling the rest changed" in {
    val replay = replaying(Set.empty, usable = _ != "first inner again")
    chain()(using replay) shouldBe Right("first inner again last")
    replay.ran.map(_._1) shouldBe Vector(steps(3))
    replay.reused shouldBe 4
  }

  it should "answer with the refusal of a step that no longer builds, and not stop there as if it had" in {
    val replay = replaying(Set(1), usable = _ != "first inner again", last = Some(steps(1)))
    chain(broken = true)(using replay) shouldBe Left(MissingDefinition("inner"))
  }

  it should "stop once the last step asked for is built" in {
    val replay = replaying(Set(1), usable = _ != "first inner again", last = Some(steps(1)))
    intercept[Replay.Stopped.type](chain()(using replay))
    replay.ran.map(_._1) shouldBe Vector(steps(1))
  }

  "The step to stop after" should "be the last an edited development builds, or else the last the edit reaches" in {
    val order = Vector("a", "b", "a", "c").zipWithIndex.map((owner, at) => Step(Vector(owner), at))
    Replay.last(order, Set("a"), _ => true) shouldBe Some(order(2))
    Replay.last(order, Set("helper"), Set("a", "b")) shouldBe Some(order(2))
    Replay.last(order, Set("helper"), _ => false) shouldBe None
  }
}
