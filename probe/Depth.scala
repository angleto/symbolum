package garden.xeno.symbolum
/** `Depth WHAT N`: whether one sum of N terms, each added to the sum before it, is answered in a fresh process. */
object Depth {
  def main(args: Array[String]): Unit = {
    val n = args(1).toInt
    val e = (1 until n).foldLeft[Expr](Var("x"))((sum, _) => Add(Vector(sum, Var("x"))))
    val said = try args(0) match {
      case "value" => Exact.value(e, Map("x" -> BigRational(1, 2))) match {
        case Right(Exact.Number.Rational(q)) => if (q == BigRational(n, 2)) "right" else "wrong " + q
        case other => other.toString.take(80)
      }
      case "eval" => if (e.eval(Map("x" -> 0.5)).toString.nonEmpty) "right" else "?"
      case "string" => if (e.toString.nonEmpty) "right" else "?"
    } catch { case _: StackOverflowError => "StackOverflowError" }
    println(s"${args(0)}\t$n\t$said")
  }
}
