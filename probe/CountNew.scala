package garden.xeno.symbolum
object Count {
  def apply(e: Expr, p: Map[String, BigRational], work: Long): (Either[Exact.Refusal, Exact.Number], Long) = {
    val w = if (work == 0) Exact.MaxWork else work
    Exact.counting(e, p, Set("pi"), w) match {
      case Right(done) => (Right(done.value), done.left.spent)
      case Left(r) => (Left(r), -1L)
    }
  }
}
