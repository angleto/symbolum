package garden.xeno.symbolum

import java.lang.management.ManagementFactory

/** Two questions, asked of whichever Exact is on the class path. */
object Census {
  private val bean = ManagementFactory.getThreadMXBean
  private val pi = Var("pi")
  private def ask(e: Expr, p: Map[String, BigRational]): (String, Double) = {
    val s = bean.getCurrentThreadCpuTime
    val r = Exact.value(e, p)
    val t = (bean.getCurrentThreadCpuTime - s) / 1e9
    (r match {
      case Right(Exact.Number.Rational(v)) => "rational " + v.hashCode
      case Right(Exact.Number.Irrational(c)) => "irrational " + c.order + " " + c.coefficients.hashCode
      case Left(x) if x.getClass.getSimpleName == "TooLarge" => "TooLarge"
      case Left(x) => x.getClass.getSimpleName
    }, t)
  }
  def main(args: Array[String]): Unit = args(0) match {
    case "trig" =>
      // every tangent and secant whose own order the evaluator admits
      for (b <- 4 to 512) {
        val angle = Mul(Vector(pi, Num(1, b)))
        for ((name, e) <- Vector(
            "tan" -> Tan(angle),
            "sec" -> Div(Vector(Num(1), Cos(angle))),
            "csc" -> Div(Vector(Num(1), Sin(angle))),
            "1/(2+cos)" -> Div(Vector(Num(1), Add(Vector(Num(2), Cos(angle)))))
          )) {
          val (r, t) = ask(e, Map.empty)
          println(f"$name $b $t%.4f $r")
        }
        Console.flush()
      }
    case "collatz" =>
      for (k <- 1 to args(1).toInt) {
        val e = CollatzSeries.symbolic(k)
        for (n <- Vector(BigInt(1), BigInt(27), BigInt(2).pow(k) * 3 + 5, BigInt(2).pow(400) + 5)) {
          val (r, t) = ask(e, Map("n" -> BigRational(n)))
          val right = r == "rational " + BigRational(CollatzSeries.iterate(n, k)).hashCode
          println(f"collatz $k ${n.bitLength} bits $t%.3f $right $r")
          Console.flush()
        }
      }
  }
}
