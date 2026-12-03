package garden.xeno.symbolum.checker

import org.scalatest.flatspec.AnyFlatSpec
import org.scalatest.matchers.should.Matchers

/**
 * What the reader says when a table does not read as a proof.
 *
 * `SerialisedSpec` is the other half of this file's subject and the one that carries the argument:
 * a proof that left this process as text and came back checked. This one is about a text that does
 * **not** read, because a refusal is the only thing a second reader of a proof produces when the
 * writer is wrong, and the words of it are what a person acts on.
 *
 * The proofs here are written by hand rather than produced by `Proof.write`, and that is the point:
 * what is under test is the reader's message on a table no writer would produce.
 */
class ParseSpec extends AnyFlatSpec with Matchers {

  /**
   * The smallest preamble a step record can stand on: the version line, one type, one free
   * variable of it, and one step that reads, so that what the test reaches is the arity check and
   * not the header.
   */
  private val preamble = Vector(Parse.Version, "y 0 v A", "t 0 f x 0", "s 0 refl 0 ; ; ; 0")

  private def refusal(step: String): String =
    Parse.proof((preamble :+ step).mkString("\n")) match {
      case Left(why) => why
      case Right(_) => fail(s"expected `$step` to be refused")
    }

  /**
   * The premise count in the arity refusal, at one and elsewhere.
   *
   * `checker` sees `kernel` and nothing else, which is what makes it a second reading rather than
   * a second opinion, so it cannot reach the counter the rest of the repository uses and carries
   * its own. This is what holds the copy.
   *
   * One premise is not a corner: `Step.arity` gives one to every rule it names in its
   * single-premise case, `Abstraction` and `Instantiation` among them, and until 2026-09-20 a table
   * giving one of them two premises was refused with `1 premises for abs`.
   *
   * Both directions in one test, because a counter stuck in the plural and a counter stuck in the
   * singular are the same defect twice and a test on one of them reports the other as repaired.
   */
  "The refusal about a step's premises" should "take the singular at one and the plural elsewhere" in {
    refusal("s 1 abs 0 ; 0 0 ; ; 0") should include("1 premise for abs, not 2")
    refusal("s 1 trans ; 0 ; ; 0") should include("2 premises for trans, not 1")
  }

  /**
   * A record naming several of its steps, which is how a library is written whole.
   *
   * What each refusal guards is that a reader asking for a name gets exactly one step back: a name
   * on a step not yet read, a name given twice, and a record with no name at all.
   */
  "A named step" should "be read back by name, and refused when the name points nowhere or twice" in {
    val named = (preamble ++ Vector("s 1 refl 0 ; ; ; 0", "n 0 FIRST", "n 1 SECOND%2FTWO", "end 1")).mkString("\n")
    Parse.proof(named).map(_.names) shouldBe Right(Vector("FIRST" -> 0, "SECOND/TWO" -> 1))

    def refused(lines: String*): String =
      Parse.proof((preamble ++ lines).mkString("\n")) match {
        case Left(why) => why
        case Right(_) => fail(s"expected `${lines.mkString(" / ")}` to be refused")
      }
    refused("n 1 LATER", "end 0") should include("the named step exists")
    refused("n 0 TWICE", "n 0 TWICE", "end 0") should include("`TWICE` names one step")
    refused("n 0", "end 0") should include("`n` names one step and gives it one name")
  }

  it should "read the same from lines as from one text" in {
    val text = (preamble ++ Vector("n 0 ONLY", "end 0")).mkString("\n")
    Parse.proof(text.linesIterator) shouldBe Parse.proof(text)
  }
}
