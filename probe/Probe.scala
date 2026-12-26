package garden.xeno.symbolum

import java.lang.management.ManagementFactory
import scala.jdk.CollectionConverters.*

/** Lines `name TAB work TAB point TAB expression`; prints name, cpu s, wall s, steps, allocated MB, peak live MB, answer. */
object Probe {
  private val bean = ManagementFactory.getThreadMXBean.asInstanceOf[com.sun.management.ThreadMXBean]
  private val pools = ManagementFactory.getMemoryPoolMXBeans.asScala.filter(_.getType == java.lang.management.MemoryType.HEAP)

  def big(s: String): BigInt = s.split("[+]").map { t =>
    t.split("\\^") match { case Array(a) => BigInt(a); case Array(a, k) => BigInt(a).pow(k.toInt) }
  }.sum
  def q(s: String): BigRational = s.split("/") match {
    case Array(a) => BigRational(big(a))
    case Array(a, b) => BigRational(big(a), big(b))
  }

  /** Prefix form; `( rep N e )` puts N references to one node into the list around it. */
  def parse(t: Iterator[String]): Vector[Expr] = {
    def list(): Vector[Expr] = {
      val b = Vector.newBuilder[Expr]
      var go = true
      while (go) { val w = t.next(); if (w == ")") go = false else b ++= one(w) }
      b.result()
    }
    def one(w: String): Vector[Expr] = w match {
      case "(" =>
        val op = t.next()
        if (op == "rep") { val n = t.next().toInt; val a = list(); Vector.fill(n)(a(0)) }
        else if (op == "nest") { // `( nest N e )` is e + (e + (e + ...))
          val n = t.next().toInt; val a = list()
          Vector((1 until n).foldLeft(a(0))((acc, _) => Add(Vector(a(0), acc))))
        }
        else if (op == "left") { // `( left N e )` is ((e + e) + e) + ..., one node deeper each
          val n = t.next().toInt; val a = list()
          Vector((1 until n).foldLeft(a(0))((acc, _) => Add(Vector(acc, a(0)))))
        }
        else {
          val a = list()
          Vector(op match {
            case "+" => Add(a); case "*" => Mul(a); case "-" => Sub(a); case "/" => Div(a)
            case "^" => Pow(a(0), a(1)); case "neg" => Neg(a(0))
            case "cos" => Cos(a(0)); case "sin" => Sin(a(0)); case "tan" => Tan(a(0))
          })
        }
      case v if v.startsWith("collatz") => Vector(CollatzSeries.symbolic(v.drop(7).toInt))
      case v if v.head.isLetter => Vector(Var(v))
      case r => r.split("/") match { case Array(a) => Vector(Num(a.toDouble)); case Array(a, b) => Vector(Num(a.toDouble, b.toDouble)) }
    }
    one(t.next())
  }

  def answer(r: Either[Exact.Refusal, Exact.Number]): String = r match {
    case Right(Exact.Number.Rational(v)) => s"rational ${v.bits} ${v.hashCode}"
    case Right(Exact.Number.Irrational(c)) => s"irrational ${c.order} ${c.coefficients.map(_.bits).max} ${c.coefficients.hashCode}"
    case Left(x) => val s = x.toString; "refused " + (if (s.length > 300) s.take(60) + " ... " + s.takeRight(120) else s)
  }

  def main(args: Array[String]): Unit =
    for (line <- scala.io.Source.stdin.getLines() if line.nonEmpty && !line.startsWith("#")) {
      val Array(name, work, at, text) = line.split("\t")
      val point = at.split(" ").filter(_.contains("=")).map { s => val Array(k, v) = s.split("=", 2); k -> q(v) }.toMap
      val e = parse(text.split(" ").iterator.filter(_.nonEmpty)).head
      System.gc(); pools.foreach(_.resetPeakUsage())
      val (c0, w0, a0) = (bean.getCurrentThreadCpuTime, System.nanoTime, bean.getCurrentThreadAllocatedBytes)
      val said =
        try { val (r, s) = Count(e, point, work.toLong); s"$s\t${answer(r)}" }
        catch { case t: Throwable => s"-1\tTHROWN ${t.getClass.getName}" }
      val (c1, w1, a1) = (bean.getCurrentThreadCpuTime, System.nanoTime, bean.getCurrentThreadAllocatedBytes)
      val peak = pools.map(_.getPeakUsage.getUsed).sum
      println(f"$name\t${(c1 - c0) / 1e9}%.3f\t${(w1 - w0) / 1e9}%.3f\t${(a1 - a0) >> 20}%d\t${peak >> 20}%d\t$said")
      Console.flush()
    }
}
