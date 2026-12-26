package garden.xeno.symbolum
object Count {
  def apply(e: Expr, p: Map[String, BigRational], work: Long): (Either[Exact.Refusal, Exact.Number], Long) = (Exact.value(e, p), 0L)
}
