package garden.xeno.symbolum.lean

import scala.annotation.tailrec

/**
 * The part of JSON the export format uses, read: objects, arrays, strings, integers and booleans.
 *
 * It exists because the body continues an export `leanexport` wrote and has to know which name,
 * level and expression each index of it stands for, and this module depends on nothing that reads
 * JSON. What it does not read it refuses, naming the position, so a record of a shape nobody
 * expected stops the build rather than being skipped.
 */
private[lean] object Json {

  enum Value {
    case Obj(fields: Map[String, Value])
    case Arr(items: Vector[Value])
    case Str(text: String)
    case Num(value: BigInt)
    case Bool(value: Boolean)
  }

  /** A record that could not be read, thrown inside `parse` and caught at its end. */
  private final class Failed(message: String) extends Exception(message) with scala.util.control.NoStackTrace

  def parse(text: String): Either[String, Value] = {
    def fail(at: Int, what: String): Nothing = throw new Failed(s"$what at character $at of a record")

    @tailrec
    def skip(at: Int): Int = if (at < text.length && text(at).isWhitespace) skip(at + 1) else at

    def expect(at: Int, c: Char): Int =
      if (at < text.length && text(at) == c) at + 1 else fail(at, s"expected `$c`")

    def value(start: Int): (Value, Int) = {
      val at = skip(start)
      if (at >= text.length) fail(at, "expected a value")
      text(at) match {
        case '{' => obj(at + 1)
        case '[' => arr(at + 1)
        case '"' =>
          val (s, next) = string(at + 1)
          (Value.Str(s), next)
        case 't' if text.startsWith("true", at) => (Value.Bool(true), at + 4)
        case 'f' if text.startsWith("false", at) => (Value.Bool(false), at + 5)
        case c if c == '-' || c.isDigit =>
          val end = (at + 1 to text.length).find(i => i == text.length || !text(i).isDigit).get
          (Value.Num(BigInt(text.substring(at, end))), end)
        case _ => fail(at, "a value of a kind the export format does not use")
      }
    }

    def obj(start: Int): (Value, Int) = {
      @tailrec
      def fields(at: Int, so: Map[String, Value]): (Value, Int) = {
        val keyAt = skip(at)
        val (key, afterKey) = string(expect(keyAt, '"'))
        val (v, afterValue) = value(expect(skip(afterKey), ':'))
        val next = skip(afterValue)
        if (next < text.length && text(next) == ',') fields(next + 1, so.updated(key, v))
        else (Value.Obj(so.updated(key, v)), expect(next, '}'))
      }
      val at = skip(start)
      if (at < text.length && text(at) == '}') (Value.Obj(Map.empty), at + 1) else fields(at, Map.empty)
    }

    def arr(start: Int): (Value, Int) = {
      @tailrec
      def items(at: Int, so: Vector[Value]): (Value, Int) = {
        val (v, after) = value(at)
        val next = skip(after)
        if (next < text.length && text(next) == ',') items(next + 1, so :+ v)
        else (Value.Arr(so :+ v), expect(next, ']'))
      }
      val at = skip(start)
      if (at < text.length && text(at) == ']') (Value.Arr(Vector.empty), at + 1) else items(at, Vector.empty)
    }

    def string(start: Int): (String, Int) = {
      // Characters are gathered in reverse and turned round once at the closing quote.
      @tailrec
      def go(at: Int, reversed: List[Char]): (String, Int) =
        if (at >= text.length) fail(at, "an unterminated string")
        else
          text(at) match {
            case '"' => (reversed.reverse.mkString, at + 1)
            case '\\' if at + 1 < text.length =>
              text(at + 1) match {
                case 'u' if at + 6 <= text.length =>
                  go(at + 6, Integer.parseInt(text.substring(at + 2, at + 6), 16).toChar :: reversed)
                case 'n' => go(at + 2, '\n' :: reversed)
                case 't' => go(at + 2, '\t' :: reversed)
                case 'r' => go(at + 2, '\r' :: reversed)
                case 'b' => go(at + 2, '\b' :: reversed)
                case 'f' => go(at + 2, '\f' :: reversed)
                case c => go(at + 2, c :: reversed)
              }
            case c => go(at + 1, c :: reversed)
          }
      go(start, Nil)
    }

    try {
      val (v, end) = value(0)
      if (skip(end) != text.length) Left(s"text after the record at character ${skip(end)}") else Right(v)
    } catch { case failed: Failed => Left(failed.getMessage) }
  }
}
