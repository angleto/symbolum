package garden.xeno.symbolum.logic

import java.util.concurrent.{ExecutionException, FutureTask}

/**
 * How deep a text may go before the reader refuses it, and the stack that carries one that deep.
 *
 * The two are one decision. Whatever is done with a term, reading it, giving it types, proving it,
 * printing it, goes down it by calling itself, so what bounds the depth of a text is the stack of the
 * thread it is read on; and how much of a stack a call takes depends on whether the JVM has compiled
 * it yet. So with no limit of its own the reader had one that moved: measured on 2026-12-26 on a
 * stack of 1 MB, `x` inside 1500 parentheses ended a process that had just started and was proved by
 * one that had checked sixty documents before. A limit that is counted does not move, provided the
 * stack holds more than it: hence both here.
 *
 * Catching the overflow instead was rejected, because where it falls is what moves.
 */
object Depth {

  /**
   * How many levels a text may have, one number for the two things that go deep in it: how far its
   * parentheses, binders and operators open inside each other, which is what the reader goes down,
   * and how far down the term it writes goes, which is what everything after the reader does. They
   * differ both ways: `((x))` writes a term of one level, and `x + y + z`, which opens nothing,
   * writes one that goes down twice per operator, as a quantifier does per variable. A numeral goes
   * down once per binary digit. The steps of a proof are counted by the same number, in `Document`.
   *
   * A count and not an amount of stack, though the stack is what it protects and a step takes four
   * times what a level of a term does: what a level takes moves with what is compiled, and a limit
   * that moves is the defect. It refuses nothing that could be read before on the JVM's own stack,
   * where the cheapest shape found ended at 9800.
   */
  val Limit: Int = 10000

  /**
   * The stack, in bytes, of a thread that reads and proves. 42 shapes of document were measured on
   * 2026-12-26, down to 16000 levels: a level of a term takes up to 1.5 KB with the interpreter alone
   * and a step of a proof up to 6, so the dearest text the limit lets in takes about an eighth of
   * this. `docs/adr/0106` has the figures. It is address space, and only what is gone down is memory.
   */
  val Stack: Long = 512L * 1024 * 1024

  /** A thread with that stack, which does not keep the JVM alive. */
  def thread(name: String)(work: Runnable): Thread = {
    val carrier = new Carrier(work, name)
    carrier.setDaemon(true)
    carrier
  }

  /**
   * `body`, on a thread with that stack: this one where it is such a thread already, and otherwise
   * one made for it, whose answer or fault is this call's.
   *
   * What reads a text for somebody goes through here, the checker, the notebook and the rest, so that
   * whoever calls it need not know. Reading a term with [[Parser]] alone does not: a caller that puts
   * a deep text to it brings the stack, by calling it from here.
   */
  def within[A](body: => A): A =
    Thread.currentThread match {
      case _: Carrier => body
      case _ =>
        val answer = new FutureTask[A](() => body)
        thread("symbolum")(answer).start()
        try answer.get()
        catch { case fault: ExecutionException => throw fault.getCause }
    }

  /** A type of its own, so that a thread can be asked whether it has the stack. */
  private final class Carrier(work: Runnable, name: String) extends Thread(None.orNull, work, name, Stack)
}
