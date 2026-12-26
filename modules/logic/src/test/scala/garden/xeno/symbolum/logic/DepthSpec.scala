package garden.xeno.symbolum.logic

import java.util.concurrent.atomic.AtomicReference

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

import garden.xeno.symbolum.kernel.Term

/**
 * How deep a text may go, asked of every way a text has of going deep.
 *
 * Until 2026-12-26 nothing counted, and what a text could be was what the stack held on the day:
 * the first of these shapes at 1500 ended a process that had just started and was read by one that
 * had read others before.
 */
class DepthSpec extends AnyFlatSpec with Matchers {

  private val theory = Logic.standard.theory

  /** A way of going deep, written so many times over, and how many levels that makes. */
  private final case class Shape(name: String, levels: Int => Int, text: Int => String)

  private val shapes: Vector[Shape] = Vector(
    Shape("parentheses", _ + 1, n => "(" * n + "p" + ")" * n),
    Shape("implications to the right", _ + 2, n => "p ==> " * n + "p"),
    Shape("implications to the left", 2 * _ + 1, n => "(" * n + "p" + " ==> p)" * n),
    Shape("negations", _ + 1, n => "~" * n + "p"),
    Shape("the variables of one binder", 2 * _ + 1, n => "!" + (1 to n).map(i => s"p$i").mkString(" ") + ". q"),
    Shape("binders inside binders", 2 * _ + 1, n => "!p. " * n + "q"),
    Shape("applications inside applications", _ + 2, n => "(\\p. p) (" * n + "q" + ")" * n),
    Shape("the arguments of one function", _ + 1, n => "f" + " p" * n),
    Shape("arrows of a type", _ + 1, n => "!f:" + "bool -> " * n + "bool. q"),
    Shape("parentheses of a type", _ + 1, n => "!f:" + "(" * n + "bool" + ")" * n + ". q"),
    Shape("arguments of a type", _ + 1, n => "!f:" + "fun(bool, " * n + "bool" + ")" * n + ". q")
  )

  private def read(text: String): Either[LogicError, Term] = Depth.within(Parser.proposition(theory, text))

  "The reader" should "take every shape down to the limit and refuse it one further, saying it is too deep" in {
    shapes.foreach { shape =>
      withClue(s"${shape.name}: ") {
        val last = Iterator.from(1).takeWhile(shape.levels(_) <= Depth.Limit).foldLeft(1)((_, n) => n)
        // What follows the term is refused only once the whole of the term is read, and before
        // anything is made of it, which for some of these takes minutes at the limit.
        read(shape.text(last) + " )").left.map(Located.under) should matchPattern {
          case Left(SyntaxError("unexpected text after the term", _)) =>
        }
        val refused = read(shape.text(last + 1))
        refused should matchPattern { case Left(_: TooDeep) => }
        refused.left.map(_.message).left.getOrElse("") should include(s"more than ${Depth.Limit} levels")
        // Pages of text are not said back.
        refused.left.map(_.message.length).left.getOrElse(0) should be < 200
      }
    }
  }

  it should "say where the text goes past the limit" in {
    read("(" * Depth.Limit + "p" + ")" * Depth.Limit) shouldBe Left(TooDeep(Depth.Limit))
    read("p /\\ " + "~" * Depth.Limit + "p") shouldBe Left(TooDeep(5 + Depth.Limit - 1))
  }

  it should "make a term of a text at the limit, and print it" in {
    Vector("parentheses", "implications to the right", "negations").foreach { name =>
      withClue(s"$name: ") {
        val shape = shapes.find(_.name == name).getOrElse(fail("no such shape"))
        val last = Iterator.from(1).takeWhile(shape.levels(_) <= Depth.Limit).foldLeft(1)((_, n) => n)
        Depth.within(read(shape.text(last)).map(_.toString.length)).getOrElse(0) should be >= 1
      }
    }
  }

  "A body put on the stated stack" should "have it whatever the caller has, and stay there when it asks again" in {
    // A frame of an interpreted call is about 130 bytes, so this wants a tenth of the stack or more,
    // and the thread that asks has a two thousandth of it.
    def down(n: Int): Int = if (n == 0) 0 else 1 + down(n - 1)
    val frames = (Depth.Stack / 1300).toInt
    val reached = new AtomicReference[(Int, Boolean)]
    val asking = new Thread(None.orNull, () => reached.set(Depth.within {
      val here = Thread.currentThread
      (down(frames), Depth.within(Thread.currentThread eq here))
    }), "small", Depth.Stack / 2000)
    asking.start()
    asking.join()
    reached.get shouldBe (frames, true)
  }

  it should "fail with its own fault, and leave a caller that is interrupted" in {
    intercept[IllegalStateException](Depth.within(throw new IllegalStateException("mine"))).getMessage shouldBe "mine"
    Thread.currentThread.interrupt()
    intercept[InterruptedException](Depth.within(Thread.sleep(60000)))
  }
}
