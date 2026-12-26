package garden.xeno.symbolum

/** Lines `point TAB expression`; prints the value written out and the residue modulo the standard prime. */
object Full {
  def main(args: Array[String]): Unit = {
    val p = Exact.Modular.standard
    val work = args.headOption.map(_.toLong).getOrElse(1L << 30)
    for (line <- scala.io.Source.stdin.getLines() if line.nonEmpty) {
      val Array(at, text) = line.split("\t")
      val point = at.split(" ").filter(_.contains("=")).map { s => val Array(k, v) = s.split("=", 2); k -> Probe.q(v) }.toMap
      val e = Probe.parse(text.split(" ").iterator.filter(_.nonEmpty)).head
      val v = Exact.value(e, point, work = work) match {
        case Right(Exact.Number.Rational(q)) => s"1 ${q.numerator}/${q.denominator}"
        case Right(Exact.Number.Irrational(c)) => c.order.toString + c.coefficients.map(q => s" ${q.numerator}/${q.denominator}").mkString
        case Left(why) => "- " + why.getClass.getSimpleName
      }
      val r = Exact.residue(e, point, p, work = work) match {
        case Right(n) => n.toString
        case Left(why) => "- " + why.getClass.getSimpleName
      }
      println(v + "\t" + r)
      Console.flush()
    }
  }
}
