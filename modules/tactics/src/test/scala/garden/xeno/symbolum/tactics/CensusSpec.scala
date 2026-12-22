package garden.xeno.symbolum.tactics

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers
import garden.xeno.symbolum.theories.Rational

/**
 * The counts of residue classes along the Collatz map, and the control that says which of them are
 * about that map.
 */
class CensusSpec extends AnyFlatSpec with Matchers {

  import Census.*

  private val maps = Collatz +: Controls

  "Each class modulo a power of two" should "meet its own word of parities, along every map" in {
    // The reason the control decides anything: `2^k` classes and `2^k` words, one each, for any odd
    // multiplier and shift. Checked at every class for `k` up to eight, which is agreement and not
    // the proof; the proof is `TERRAS`.
    for (map <- maps; k <- 0 to 8)
      withClue(s"${map.show} at $k: ") {
        (1 to (1 << k)).map(n => map.parities(BigInt(n), k)).distinct.size shouldBe (1 << k)
      }
  }

  "The classes whose valuations are all one or two" should "number the Fibonacci numbers, along every map" in {
    lazy val fibonacci: LazyList[BigInt] = BigInt(1) #:: BigInt(1) #:: fibonacci.zip(fibonacci.drop(1)).map(_ + _)
    // `Fib(k + 1)` from `k = 1`, with `Fib(1) = Fib(2) = 1`.
    maps.foreach(map =>
      withClue(s"${map.show}: ") {
        counts(Question.Avoiding, map) shouldBe fibonacci.slice(1, Terms + 1).map(Rational.of(_)).toVector
      }
    )
  }

  "The control" should "agree on every count of words and differ on the questions about the value reached" in {
    val words = Questions.filter {
      case _: Question.Odd | _: Question.AtMostOdd | _: Question.Even | _: Question.Changes | _: Question.Apart |
          _: Question.NoOddRun | _: Question.NoEvenRun | Question.Avoiding | _: Question.AvoidingWith => true
      case _ => false
    }
    words should not be empty
    words.filterNot(Volume.unchanged) shouldBe empty

    // And it is a control: some questions do tell the maps apart, so agreement is not a property of
    // the comparison.
    Volume.unchanged(Question.Expanding) shouldBe false
    Volume.unchanged(Question.Landing(3, 1)) shouldBe false
  }

  "The questions" should "be asked up to the largest parameter" in {
    // On 2026-12-22 the list was built before `Parameters` had its value and every family stopped at
    // nought: 27 questions, of which the only sum fitted was `0`.
    Parameters should be > 0
    Questions should contain allOf (Question.Odd(Parameters), Question.Changes(Parameters), Question.Apart(Parameters))
    Questions.distinct.size shouldBe Questions.size
  }

  "A map that does not halve on the odd numbers" should "be refused" in {
    an[IllegalArgumentException] should be thrownBy Shortcut(4, 1)
  }
}
