package garden.xeno.symbolum.lean

import garden.xeno.symbolum.checker.{Claim, Expr, Node, Parse, Step, Ty}

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.control.NoStackTrace

/**
 * A Symbolum proof, written for Lean's kernel to check.
 *
 * What it reads is the text `Proof.write` puts down, through `Parse`, which is the route that
 * shares no type with the kernel: the same input the second checker reads. What it writes is in two
 * parts, and `docs/adr/0081` is the decision behind both.
 *
 * == The head, in Lean's own language ==
 *
 * The prelude next to this file, the connectives the axioms are written with, a bridge for each of
 * them, and each axiom the proof spends, **proved**: the bridges rewrite Symbolum's connectives into
 * Lean's, and the prelude proves what is left. It is a few hundred lines, the same for every proof
 * of one chain, and Lean elaborates it like any source file. It holds no `axiom`, so a connective
 * translated wrongly makes a bridge or an axiom fail to prove rather than be believed.
 *
 * == The body, in Lean's export format ==
 *
 * Everything else: each defined constant, each defined type, and every step of the proof as a
 * theorem whose type is that step's sequent, written as records of the NDJSON format `lean4export`
 * produces and `leanchecker --from-export` and `nanoda_bin` read. They reach a kernel without
 * passing through a parser or an elaborator, which is the reason for the format: on `NUM_LT_TOTAL`,
 * 8 048 steps, the same steps written as Lean source took Lean 134 s, of which its kernel spent
 * 5.7 s, and the body takes Lean's kernel 2.8 s and nanoda's 0.9 s. A library of four million steps
 * is a day of elaboration and minutes of checking.
 *
 * What the elaborator did for the source, the writer does here. Every implicit argument is passed,
 * every `Nonempty` instance is built from the prelude's three and from the instance each type
 * variable arrives with, and every argument is in the position the callee's own telescope puts it,
 * which the writer knows because it wrote that telescope.
 *
 * == The encoding ==
 *
 * Shallow. A type is a Lean type, `bool` is `Prop`, a function type is an arrow, `ind` is `Nat`, a
 * type variable is a binder of type `Type` followed by its `Nonempty`. Equality is `Eq` and `select`
 * is `Classical.epsilon`. A step's theorem binds its type variables, then its free variables, then
 * its hypotheses, and states its conclusion. The ten rules become `rfl` for reflexivity, beta and a
 * definition, `Eq.trans`, `congr`, `funext` for abstraction, `Eq.mp`, `propext` of `Iff.intro` for
 * the antisymmetry rule, and application for both instantiations. Every universe is 0 or 1, because
 * every type here is a `Type` or `Prop`.
 *
 * == What it refuses, and why refusing is the point ==
 *
 * A translation wrong in a way nobody can see is worse than none, so everything this file does not
 * know the meaning of is a refusal naming it: a declared constant other than `=` and `select`, a
 * type operator other than `bool`, `fun`, `ind` and those the proof itself defines, an axiom not
 * among the ones the caller vouches for, two constants sharing a name with different definitions,
 * and a constant or type whose definition the proof does not carry.
 */
object Export {

  // Not kept in a `logic.Once` like the standard builds, although a throw here is not memoized
  // either: what a failed read repeats is one classpath lookup, cheap, and it fails only when the
  // jar is broken, where no later read could succeed or cost anything worth saving.
  /** The fixed part of every head, read from the resource next to this class. */
  lazy val Prelude: String = {
    val stream = Option(getClass.getResourceAsStream("Prelude.lean"))
      .getOrElse(throw new IllegalStateException("Prelude.lean is not on the classpath"))
    try new String(stream.readAllBytes(), "UTF-8")
    finally stream.close()
  }

  /** The declared constants this translation gives a meaning to, and the meaning. */
  private val Equality: String = Expr.EqualityName
  private val Select: String = "select"

  /** The declared type this translation gives a meaning to. `bool` and `fun` are structural. */
  private val Individuals: String = "ind"

  /**
   * The connectives the axioms are written with, the order their bridges are proved in, and each
   * bridge. A bridge is a Lean theorem that the defined constant is the Lean connective; its proof
   * unfolds the definition Symbolum gave, so a definition that is not the standard one fails here.
   */
  private val Bridges: Vector[(String, String)] = Vector(
    "T" ->
      """theorem SymB.T : Sym.«T» = True :=
        |  propext ⟨fun _ => trivial, fun _ => rfl⟩""".stripMargin,
    "/\\" ->
      """theorem SymB.and (p q : Prop) : Sym.«/\» p q = (p ∧ q) := by
        |  apply propext
        |  constructor
        |  · intro h
        |    have hp : p = Sym.«T» := congrFun h (fun a _ => a)
        |    have hq : q = Sym.«T» := congrFun h (fun _ b => b)
        |    exact ⟨of_eq_true (hp.trans SymB.T), of_eq_true (hq.trans SymB.T)⟩
        |  · intro h
        |    show (fun f : Prop → Prop → Prop => f p q) = (fun f => f Sym.«T» Sym.«T»)
        |    rw [SymB.T, eq_true h.1, eq_true h.2]""".stripMargin,
    "!" ->
      """theorem SymB.all (α : Type) [Nonempty α] (P : α → Prop) : Sym.«!» α P = (∀ x, P x) := by
        |  apply propext
        |  constructor
        |  · intro h x
        |    have hx : P x = Sym.«T» := congrFun h x
        |    exact of_eq_true (hx.trans SymB.T)
        |  · intro h
        |    show P = fun _ => Sym.«T»
        |    funext x
        |    exact (eq_true (h x)).trans SymB.T.symm""".stripMargin,
    "==>" ->
      """theorem SymB.imp (p q : Prop) : Sym.«==>» p q = (p → q) := by
        |  show (Sym.«/\» p q = p) = (p → q)
        |  rw [SymB.and]
        |  apply propext
        |  constructor
        |  · intro h hp
        |    exact (Eq.mpr h hp).2
        |  · intro h
        |    exact propext ⟨fun hpq => hpq.1, fun hp => ⟨hp, h hp⟩⟩""".stripMargin,
    "F" ->
      """theorem SymB.F : Sym.«F» = False := by
        |  show Sym.«!» Prop (fun b => b) = False
        |  rw [SymB.all]
        |  exact propext ⟨fun h => h False, fun h => h.elim⟩""".stripMargin,
    "~" ->
      """theorem SymB.not (p : Prop) : Sym.«~» p = ¬ p := by
        |  show Sym.«==>» p Sym.«F» = ¬ p
        |  rw [SymB.imp, SymB.F]""".stripMargin,
    "?" ->
      """theorem SymB.ex (α : Type) [Nonempty α] (P : α → Prop) : Sym.«?» α P = (∃ x, P x) := by
        |  show Sym.«!» Prop (fun q => Sym.«==>» (Sym.«!» α (fun x => Sym.«==>» (P x) q)) q) = (∃ x, P x)
        |  simp only [SymB.all, SymB.imp]
        |  exact propext ⟨fun h => h _ (fun x hx => ⟨x, hx⟩), fun ⟨x, hx⟩ _ h => h x hx⟩""".stripMargin
  )

  /** The Lean name of each bridge, for the `simp` that proves an axiom. */
  private val BridgeNames: Map[String, String] = Map(
    "T" -> "SymB.T",
    "/\\" -> "SymB.and",
    "==>" -> "SymB.imp",
    "!" -> "SymB.all",
    "F" -> "SymB.F",
    "~" -> "SymB.not",
    "?" -> "SymB.ex"
  )

  /**
   * How an axiom is proved once its connectives are Lean's: by one of the prelude's three, or, for
   * `ETA`, by what `simp` leaves of it, which is `∀ t, True` because Lean holds eta definitionally.
   * It is applied to every goal `simp` left, which is none when `simp` closed the statement itself.
   */
  private val AxiomTactic: String =
    "all_goals first | exact SymP.select_ax _ | exact SymP.eta_ax _ _ | exact SymP.infinity_ax | exact fun _ => trivial"

  /**
   * The constants of Lean's own library the body refers to, which the head's export has to carry.
   * A constant the body uses and this list lacks is one neither checker can find, and both refuse.
   */
  private val CoreConstants: Vector[String] = Vector(
    "Eq", "rfl", "Eq.trans", "congr", "Eq.mp", "funext", "propext", "Iff.intro", "Classical.ofNonempty",
    "Classical.choice", "Nonempty", "Nonempty.intro", "Subtype", "Subtype.mk", "Subtype.val", "Nat"
  )

  /** The constants of the prelude the body refers to. */
  private val PreludeConstants: Vector[String] =
    Vector("SymP.select", "SymP.tyAbs", "SymP.tyAbs_rep", "SymP.tyChar", "SymP.neProp", "SymP.neNat", "SymP.neFun")

  /** An expression of Lean's kernel as the export format writes it: children by index. */
  private[lean] enum Lx {
    case BVar(index: Int)
    case Sort(level: Int)
    case Const(name: Int, levels: List[Int])
    case App(fn: Int, argument: Int)
    case Lam(name: Int, binder: Int, body: Int, info: String)
    case Pi(name: Int, binder: Int, body: Int, info: String)
  }

  /**
   * What the head's export already holds, which the body continues rather than repeats.
   *
   * Two constraints decide this, one from each checker. The format refuses an index bound twice,
   * so the body's numbering starts past the head's. And nanoda refuses a name, a level or an
   * expression written twice under two indices, which `leanexport` never does, so the body reuses
   * the head's index for anything the head already wrote: on the first run without this, nanoda
   * refused the level `1` the body had written again.
   */
  final class Seed private[lean] (
    val names: Map[(Int, String), Int],
    val nextName: Int,
    val levelOne: Option[Int],
    val nextLevel: Int,
    val expressions: Map[Lx, Int],
    val nextExpression: Int
  )

  object Seed {

    /** Nothing written yet: a body that is the whole file. */
    val Empty: Seed = new Seed(Map.empty, 1, None, 1, Map.empty, 0)

    /** The head's export, read record by record, or the first record it could not read. */
    def read(lines: Iterator[String]): Either[String, Seed] = {
      import Json.Value.*
      final case class Acc(
        names: Map[(Int, String), Int] = Map.empty,
        nextName: Int = 1,
        levelOne: Option[Int] = None,
        nextLevel: Int = 1,
        expressions: Map[Lx, Int] = Map.empty,
        nextExpression: Int = 0
      )
      def int(v: Option[Json.Value]): Option[Int] = v.collect { case Num(n) => n.toInt }
      def expression(fields: Map[String, Json.Value]): Option[Lx] = {
        def binder(o: Json.Value, make: (Int, Int, Int, String) => Lx): Option[Lx] = o match {
          case Obj(b) =>
            for {
              n <- int(b.get("name")); t <- int(b.get("type")); body <- int(b.get("body"))
              info <- b.get("binderInfo").collect { case Str(i) => i }
            } yield make(n, t, body, info)
          case _ => None
        }
        fields.collectFirst {
          case ("bvar", Num(i)) => Some(Lx.BVar(i.toInt))
          case ("sort", Num(l)) => Some(Lx.Sort(l.toInt))
          case ("const", Obj(c)) =>
            for {
              n <- int(c.get("name"))
              us <- c.get("us").collect { case Arr(items) => items.collect { case Num(u) => u.toInt }.toList }
            } yield Lx.Const(n, us)
          case ("app", Obj(a)) => for { f <- int(a.get("fn")); x <- int(a.get("arg")) } yield Lx.App(f, x)
          case ("lam", o) => binder(o, Lx.Lam.apply)
          case ("forallE", o) => binder(o, Lx.Pi.apply)
        }.flatten
      }
      lines.zipWithIndex.foldLeft[Either[String, Acc]](Right(Acc())) { case (so, (line, number)) =>
        so.flatMap { acc =>
          Json.parse(line).left.map(why => s"line ${number + 1} of the head's export: $why").map {
            case Obj(fields) =>
              (int(fields.get("in")), int(fields.get("il")), int(fields.get("ie"))) match {
                case (Some(id), _, _) =>
                  val str = fields.get("str").collect { case Obj(f) => (int(f.get("pre")), f.get("str")) }
                  val names = str match {
                    case Some((Some(pre), Some(Str(part)))) => acc.names.updated((pre, part), id)
                    case _ => acc.names
                  }
                  acc.copy(names = names, nextName = acc.nextName max (id + 1))
                case (_, Some(id), _) =>
                  val one = if (int(fields.get("succ")).contains(0)) Some(id) else acc.levelOne
                  acc.copy(levelOne = one, nextLevel = acc.nextLevel max (id + 1))
                case (_, _, Some(id)) =>
                  val known = expression(fields).fold(acc.expressions)(n => acc.expressions.updated(n, id))
                  acc.copy(expressions = known, nextExpression = acc.nextExpression max (id + 1))
                case _ => acc
              }
            case _ => acc
          }
        }
      }.map(a => new Seed(a.names, a.nextName, a.levelOne, a.nextLevel, a.expressions, a.nextExpression))
    }
  }

  /**
   * A proof made ready for Lean: the head as source, the names its export has to include, and the
   * body, which is written once the head's export says where its numbering starts.
   */
  final class Prepared private[Export] (
    val head: String,
    val exported: Vector[String],
    val root: String,
    writer: Writer
  ) {

    /** The Lean name the last step is published under. */
    def rootName: String = writer.rootName

    /** Every Lean name a step is published under, with the step: the record's names, or `root`. */
    def published: Vector[(String, Int)] = writer.published.map((n, at) => (s"Symbolum.$n", at))

    /** The body, appended to `out`, or why it cannot be written. A refusal leaves `out` partial. */
    def body(seed: Seed, out: java.io.Writer): Either[String, Unit] =
      try Right(writer.writeBody(seed, out))
      catch { case refused: Refused => Left(refused.getMessage) }
  }

  /**
   * The proof `proof`, ready for Lean, or why it cannot be.
   *
   * `axioms` is every proposition the caller vouches for as an axiom of the theory the proof was
   * built in; an axiom step asserting anything else is refused rather than translated, since this
   * file has no way of proving it and asserting it is what the design forbids. Each step the record
   * names is published under its name, as `Symbolum.<name>`, which is how a whole library is
   * exported; a record naming none publishes its last step under `root`. `root` also names the
   * files a build writes.
   */
  def prepare(proof: Parse.Proof, axioms: Set[Expr], root: String): Either[String, Prepared] =
    try {
      val writer = new Writer(proof, axioms, root)
      Right(new Prepared(writer.head(), writer.exported, root, writer))
    } catch { case refused: Refused => Left(refused.getMessage) }

  /** A refusal, thrown inside the writer and caught at its entry points. */
  private final class Refused(reason: String) extends Exception(reason) with NoStackTrace

  private def refuse(reason: String): Nothing = throw new Refused(reason)

  /** What a constant is, as far as the translation is concerned. */
  private enum Kind {
    case Primitive
    case Defined(body: Expr)
    case TypeConstant(typeName: String)
  }

  /** A type the proof defines: its predicate, its two constants, and the step proving the witness. */
  private final case class TypeDef(predicate: Expr, absName: String, repName: String, witness: Int)

  /** What has to be emitted before what. */
  private enum Item {
    case StepItem(index: Int)
    case ConstItem(name: String)
    case TypeItem(name: String)
    case BridgeItem
  }

  /** The binder kinds the export format names, in the order `key` numbers them. */
  private val BinderInfos: Vector[String] = Vector("default", "implicit", "strictImplicit", "instImplicit")

  /**
   * An expression as the four integers an `Arena` compares, or nothing for one the body never
   * writes: a constant with more than two universe levels, or a binder kind the format does not
   * name. The head may hold those, and they are left out of the table rather than refused, since
   * nothing the body writes can be one of them.
   */
  private[lean] def key(n: Lx): Option[(Int, Int, Int, Int)] = n match {
    case Lx.BVar(index) => Some((0, index, 0, 0))
    case Lx.Sort(level) => Some((1, level, 0, 0))
    case Lx.Const(c, Nil) => Some((2, c, 0, 0))
    case Lx.Const(c, List(u)) => Some((3, c, u, 0))
    case Lx.Const(c, List(u, v)) => Some((4, c, u, v))
    case Lx.Const(_, _) => None
    case Lx.App(f, a) => Some((5, f, a, 0))
    case Lx.Lam(b, t, body, info) => Some(BinderInfos.indexOf(info)).filter(_ >= 0).map(i => (6 + i, b, t, body))
    case Lx.Pi(b, t, body, info) => Some(BinderInfos.indexOf(info)).filter(_ >= 0).map(i => (10 + i, b, t, body))
  }

  /** A string as a JSON string literal. */
  private def json(raw: String): String =
    raw.map {
      case '"' => "\\\""
      case '\\' => "\\\\"
      case '\n' => "\\n"
      case '\r' => "\\r"
      case '\t' => "\\t"
      case c if c < ' ' => f"\\u${c.toInt}%04x"
      case c => c.toString
    }.mkString("\"", "", "\"")

  private final class Writer(proof: Parse.Proof, vouched: Set[Expr], root: String) {
    import Item.*

    private val nodes: Vector[Node] = proof.nodes
    if (nodes.isEmpty) refuse("the proof has no steps")

    /**
     * The steps published under a name of their own. A step two names point at is published under
     * both, each a theorem whose value is the step's own, so neither costs a second check of it.
     */
    val published: Vector[(String, Int)] = if (proof.names.nonEmpty) proof.names else Vector(root -> proof.theorem)

    private val publishedAt: Map[Int, Vector[String]] = published.groupMap(_._2)(_._1)

    val rootName: String = s"Symbolum.${published.last._1}"

    // ------------------------------------------------------------------ names in the head's source

    private def quoted(raw: String): String = {
      if (raw.contains('«') || raw.contains('»'))
        refuse(s"the name `$raw` contains a guillemet, which a Lean name cannot quote")
      s"«$raw»"
    }

    private def constantName(name: String): String = s"Sym.${quoted(name)}"
    private def typeVariable(name: String): String = quoted(s"ty#$name")
    private def boundName(depth: Int): String = s"«b#$depth»"

    // ------------------------------------------------------------------ what the proof holds

    /** `known` with every constant in `expression` and in the definitions it reaches, with its origin. */
    private def register(known: Map[String, Option[Expr]], expression: Expr): Map[String, Option[Expr]] =
      expression match {
        case Expr.Constant(name, _, origin) =>
          known.get(name) match {
            case Some(seen) if seen != origin =>
              refuse(s"two constants are both called `$name` and were defined differently")
            case Some(_) => known
            case None => origin.foldLeft(known.updated(name, origin))(register)
          }
        case Expr.Apply(fn, argument) => register(register(known, fn), argument)
        case Expr.Lambda(_, body) => register(known, body)
        case _ => known
      }

    private def ownTerms(step: Step): Vector[Expr] = step match {
      case Step.Reflexivity(term) => Vector(term)
      case Step.BetaStep(term) => Vector(term)
      case Step.Assumption(proposition) => Vector(proposition)
      case Step.Abstraction(variable) => Vector(variable)
      case Step.Instantiation(substitution) => substitution.toVector.flatMap((k, v) => Vector(k, v))
      case Step.Definition(_, body) => Vector(body)
      case Step.Axiom(proposition) => Vector(proposition)
      case _ => Vector.empty
    }

    private def claimTerms(claim: Claim): Vector[Expr] = claim.hypotheses :+ claim.conclusion

    private val constants: Map[String, Option[Expr]] =
      nodes.flatMap(node => claimTerms(node.claim) ++ ownTerms(node.step)).foldLeft(Map.empty)(register)

    private val typeDefs: Map[String, TypeDef] = {
      val found = nodes.collect {
        case Node(_, Step.TypeDefinition(name, absName, repName, _), premises) =>
          val witness = premises.headOption.getOrElse(refuse(s"the type definition of `$name` has no witness"))
          val predicate = nodes(witness).claim.conclusion match {
            case Expr.Apply(predicate, _) => predicate
            case _ => refuse(s"the witness of `$name` is not a predicate applied to a term")
          }
          name -> TypeDef(predicate, absName, repName, witness)
      }
      found.groupBy(_._1).map { case (name, all) =>
        if (all.map(_._2.predicate).distinct.size > 1)
          refuse(s"two types are both called `$name` and were defined differently")
        name -> all.head._2
      }
    }

    private val kinds: Map[String, Kind] = constants.map { case (name, origin) =>
      val owner = typeDefs.collectFirst {
        case (typeName, definition)
            if (definition.absName == name || definition.repName == name) && origin.contains(definition.predicate) =>
          typeName
      }
      val kind = (owner, origin) match {
        case (Some(typeName), _) => Kind.TypeConstant(typeName)
        case (None, Some(body)) => Kind.Defined(body)
        case (None, None) if name == Equality || name == Select => Kind.Primitive
        case (None, None) =>
          refuse(
            s"`$name` is declared rather than defined, and the translation gives a meaning only to `=` and `select`"
          )
      }
      name -> kind
    }

    private val axioms: Vector[Expr] = nodes.collect { case Node(_, Step.Axiom(p), _) => p }.distinct
    axioms.foreach { p =>
      if (!vouched.contains(p))
        refuse("the proof rests on an axiom the caller does not vouch for, and an axiom is proved here or refused")
    }
    private val axiomIndex: Map[Expr, Int] = axioms.zipWithIndex.toMap

    // ------------------------------------------------------------------ types

    private def sortedVariables(ty: Ty): List[String] = Ty.variables(ty).toList.sorted

    private def typeOf(expression: Expr): Ty =
      Expr.typeOf(expression).getOrElse(refuse("a term in the proof is not well typed"))

    private def operators(t: Ty): Set[String] = t match {
      case Ty.Variable(_) => Set.empty
      case Ty.Operator(name, arguments) => arguments.foldLeft(Set(name))(_ ++ operators(_))
    }

    /** That every type operator in `t` is one the translation gives a meaning to. */
    private def known(t: Ty): Unit = t match {
      case Ty.Variable(_) => ()
      case Ty.Operator("bool", Nil) | Ty.Operator(Individuals, Nil) => ()
      case Ty.Operator("fun", List(domain, codomain)) => known(domain); known(codomain)
      case Ty.Operator(name, arguments) if typeDefs.contains(name) => arguments.foreach(known)
      case Ty.Operator(name, _) => refuse(s"the type `$name` is used and the proof does not define it")
    }

    private def matchType(generic: Ty, instance: Ty, so: Map[String, Ty]): Map[String, Ty] =
      (generic, instance) match {
        case (Ty.Variable(name), _) =>
          so.get(name) match {
            case Some(bound) if bound != instance => refuse("a constant is used at a type its definition does not have")
            case _ => so.updated(name, instance)
          }
        case (Ty.Operator(g, gs), Ty.Operator(i, is)) if g == i && gs.length == is.length =>
          gs.zip(is).foldLeft(so) { case (acc, (a, b)) => matchType(a, b, acc) }
        case _ => refuse("a constant is used at a type its definition does not have")
      }

    /** A constant's type with its own type variables, which is what its Lean declaration takes. */
    private def genericType(name: String): Ty = kinds(name) match {
      case Kind.Defined(body) => typeOf(body)
      case Kind.TypeConstant(owner) =>
        val definition = typeDefs(owner)
        val (domain, abstractType) = representation(owner, definition)
        if (name == definition.absName) Ty.fun(domain, abstractType) else Ty.fun(abstractType, domain)
      case Kind.Primitive => refuse(s"`$name` has no declaration of its own")
    }

    private def representation(owner: String, definition: TypeDef): (Ty, Ty) = {
      val domain = Ty.destFun(typeOf(definition.predicate)) match {
        case Some((domain, codomain)) if codomain == Ty.Bool => domain
        case _ => refuse(s"the predicate defining `$owner` is not a predicate")
      }
      (domain, Ty.Operator(owner, parameters(definition).map(Ty.Variable.apply)))
    }

    private def parameters(definition: TypeDef): List[String] =
      Expr.typeVariables(definition.predicate).toList.sorted

    /** The type variables a constant is instantiated at, in the order its declaration binds them. */
    private def instantiation(name: String, instanceType: Ty): List[Ty] = {
      val generic = genericType(name)
      val assignment = matchType(generic, instanceType, Map.empty)
      sortedVariables(generic).map(assignment)
    }

    // ------------------------------------------------------------------ dependencies

    private def mentioned(expression: Expr): Vector[Item] = {
      def types(t: Ty): Vector[Item] =
        operators(t).toVector.sorted.filter(typeDefs.contains).map(TypeItem.apply)
      def go(current: Expr): Vector[Item] = current match {
        case Expr.Free(_, t) => types(t)
        case Expr.Constant(name, t, _) =>
          types(t) ++ Option.when(kinds(name) != Kind.Primitive)(ConstItem(name))
        case Expr.Apply(fn, argument) => go(fn) ++ go(argument)
        case Expr.Lambda(binder, body) => types(binder) ++ go(body)
        case Expr.Bound(_) => Vector.empty
      }
      go(expression).distinct
    }

    private def stepTypes(step: Step): Vector[Item] = step match {
      case Step.TypeInstantiation(substitution) =>
        substitution.values.toVector.flatMap(t => operators(t).filter(typeDefs.contains).map(TypeItem.apply))
      case Step.TypeDefinition(name, _, _, _) => Vector(TypeItem(name))
      case Step.Axiom(_) => Vector(BridgeItem)
      case _ => Vector.empty
    }

    private def dependencies(item: Item): Vector[Item] = item match {
      case StepItem(index) =>
        val node = nodes(index)
        node.premises.map(StepItem.apply) ++
          (claimTerms(node.claim) ++ ownTerms(node.step)).flatMap(mentioned) ++
          stepTypes(node.step)
      case ConstItem(name) =>
        kinds(name) match {
          case Kind.Defined(body) => mentioned(body)
          case Kind.TypeConstant(owner) => Vector(TypeItem(owner))
          case Kind.Primitive => Vector.empty
        }
      case TypeItem(name) =>
        val definition = typeDefs(name)
        StepItem(definition.witness) +: mentioned(definition.predicate)
      case BridgeItem =>
        Bridges.map(_._1).filter(kinds.contains).map(ConstItem.apply) ++ axioms.flatMap(mentioned)
    }

    /** Every item `roots` need, each after what it needs. Iterative: a proof is deep. */
    private def order(roots: List[Item]): Vector[Item] = {
      // The flag says which visit this is, as in `Proof.topological`: `false` pushes what the item
      // needs ahead of a second entry for it, `true` is that entry and emits it. `open` holds what
      // is between its two visits, and meeting one of those again is a cycle.
      @tailrec
      def step(pending: List[(Item, Boolean)], done: Set[Item], open: Set[Item], out: Vector[Item]): Vector[Item] =
        pending match {
          case Nil => out
          // A second visit is never to something already done: the only way to expand an item twice
          // is to meet it while it is open, and that is refused below as a cycle.
          case (item, true) :: rest => step(rest, done + item, open - item, out :+ item)
          case (item, false) :: rest =>
            if (done.contains(item)) step(rest, done, open, out)
            else {
              if (open.contains(item)) refuse(s"the proof's definitions depend on each other in a cycle at $item")
              val needed = dependencies(item).filterNot(done.contains).map((_, false)).toList
              step(needed ++ ((item, true) :: rest), done, open + item, out)
            }
        }
      step(roots.map((_, false)), Set.empty, Set.empty, Vector.empty)
    }

    private val items: Vector[Item] = order(published.map(p => StepItem(p._2)).distinct.toList)
    // Every term a step carries has a type the translation knows, which is checked here rather
    // than met halfway through writing the body. A dangling index is named before typing, since
    // typing would only say the term is ill-typed.
    items.foreach {
      case StepItem(index) =>
        (claimTerms(nodes(index).claim) ++ ownTerms(nodes(index).step)).foreach { e =>
          if (!Expr.isClosed(e)) refuse("a term in the proof has a dangling bound variable")
          known(typeOf(e))
        }
      case _ => ()
    }

    /**
     * What the head declares: the bridges' connectives and every constant an axiom mentions, with
     * what those need. An axiom about a defined type would need the type, whose witness is a step,
     * and steps are the body's, so that is refused rather than split across the two.
     */
    private val headDefinitions: Vector[(String, Expr)] =
      if (!items.contains(BridgeItem)) Vector.empty
      else
        order(List(BridgeItem)).filter(_ != BridgeItem).map {
          case ConstItem(name) =>
            kinds(name) match {
              case Kind.Defined(body) => name -> body
              case _ => refuse(s"an axiom or a connective needs `$name`, which the head cannot declare")
            }
          case other => refuse(s"an axiom or a connective needs $other, which the head cannot declare")
        }

    private val headConstants: Set[String] = headDefinitions.map(_._1).toSet

    // ------------------------------------------------------------------ the head, as source

    private def ty(t: Ty): String = t match {
      case Ty.Variable(name) => typeVariable(name)
      case Ty.Operator("bool", Nil) => "Prop"
      case Ty.Operator("fun", List(domain, codomain)) => s"(${ty(domain)} → ${ty(codomain)})"
      case Ty.Operator(Individuals, Nil) => "Nat"
      case Ty.Operator(name, _) => refuse(s"the head cannot write the type `$name`")
    }

    private def typeParameters(variables: List[String]): String =
      variables.map(v => s" (${typeVariable(v)} : Type) [Nonempty ${typeVariable(v)}]").mkString

    private def closedTerm(expression: Expr, depth: Int = 0): String = expression match {
      case Expr.Bound(index) =>
        if (index >= depth) refuse("a term in the proof has a dangling bound variable")
        boundName(depth - 1 - index)
      case variable: Expr.Free => refuse(s"`${variable.name}` is free in an axiom or a definition the head writes")
      case Expr.Constant(name, instanceType, _) =>
        kinds(name) match {
          case Kind.Primitive if name == Equality =>
            Ty.destFun(instanceType) match {
              case Some((domain, _)) => s"(@Eq ${ty(domain)})"
              case None => refuse("`=` is used at a type that is not a function type")
            }
          case Kind.Primitive =>
            Ty.destFun(instanceType).flatMap((predicate, _) => Ty.destFun(predicate)) match {
              case Some((domain, _)) => s"(SymP.select ${ty(domain)})"
              case None => refuse("`select` is used at a type that is not `(a -> bool) -> a`")
            }
          case _ =>
            val arguments = instantiation(name, instanceType).map(a => " " + ty(a)).mkString
            if (arguments.isEmpty) constantName(name) else s"(${constantName(name)}$arguments)"
        }
      case Expr.Apply(fn, argument) => s"(${closedTerm(fn, depth)} ${closedTerm(argument, depth)})"
      case Expr.Lambda(binder, body) =>
        s"(fun (${boundName(depth)} : ${ty(binder)}) => ${closedTerm(body, depth + 1)})"
    }

    private def definitionChecks(name: String, body: Expr): Ty = {
      val generic = typeOf(body)
      if (!Expr.typeVariables(body).subsetOf(Ty.variables(generic)))
        refuse(s"the definition of `$name` mentions a type variable its type does not")
      if (Expr.freeVariables(body).nonEmpty || !Expr.isClosed(body))
        refuse(s"the definition of `$name` is not closed")
      generic
    }

    def head(): String = {
      val definitions = headDefinitions.map { (name, body) =>
        val generic = definitionChecks(name, body)
        s"noncomputable def ${constantName(name)}${typeParameters(sortedVariables(generic))} : ${ty(generic)} :=\n  ${closedTerm(body)}"
      }
      val bridges = if (!items.contains(BridgeItem)) Vector.empty else Bridges.filter((name, _) => kinds.contains(name)).map(_._2)
      val usedBridges = Bridges.map(_._1).filter(kinds.contains).map(BridgeNames)
      val axiomTheorems = axioms.map { p =>
        s"theorem SymA.«${axiomIndex(p)}»${typeParameters(Expr.typeVariables(p).toList.sorted)} :\n    ${closedTerm(p)} := by\n" +
          s"  try simp only [${usedBridges.mkString(", ")}]\n  $AxiomTactic"
      }
      val header =
        s"""-- $root
           |-- Written by garden.xeno.symbolum.lean.Export from Symbolum's proof record. Do not edit:
           |-- regenerate it. The proof's steps are not here: they are in the export file written
           |-- after this one is compiled, which `leanchecker --from-export` and `nanoda_bin` check.
           |
           |-- Every bridge names every connective, so an unused simp lemma is the shape of the head
           |-- rather than a slip.
           |set_option linter.unusedSimpArgs false
           |""".stripMargin
      (Vector(header, Prelude) ++ definitions ++ bridges ++ axiomTheorems).mkString("\n\n") + "\n"
    }

    /** The names the head's export has to carry: what the body refers to, and the body only. */
    val exported: Vector[String] =
      // Quoted as Lean writes a name: `leanexport` reads `Sym./\` as no constant at all, and
      // exports nothing for it without saying so.
      CoreConstants ++ PreludeConstants ++ headConstants.toVector.sorted.map(n => s"Sym.${quoted(n)}") ++
        axioms.indices.map(i => s"SymA.«$i»")

    // ------------------------------------------------------------------ the body, as export records

    def writeBody(seed: Seed, out: java.io.Writer): Unit = new Body(seed, out).write()

    /**
     * One body being written. The tables make every name, level and expression one record however
     * often it is used, which is what the format's indices are for and what keeps a step's sequent,
     * repeated in its own type and in every caller's, written once.
     */
    private final class Body(seed: Seed, out: java.io.Writer) {

      // ---------------------------------------------------------------- records

      // Each table starts as what the head wrote. What the body adds is numbered densely from
      // past the head, so the next index is that start plus how many the body has added.
      private val names = mutable.HashMap.from(seed.names)

      /** How many names the body has written, in one cell: the map's and the steps' together. */
      private val namesWritten = new Array[Int](1)

      private def nextName(): Int = {
        val id = seed.nextName + namesWritten(0)
        namesWritten(0) += 1
        id
      }

      private def name(dotted: List[String]): Int =
        dotted.foldLeft(0) { (parent, part) =>
          names.getOrElseUpdate(
            (parent, part), {
              val id = nextName()
              out.write(s"""{"in":$id,"str":{"pre":$parent,"str":${json(part)}}}""" + "\n")
              id
            }
          )
        }

      private val levelOne: Int = seed.levelOne.getOrElse {
        out.write(s"""{"il":${seed.nextLevel},"succ":0}""" + "\n")
        seed.nextLevel
      }

      // The expressions, in an `Arena`: the whole library is 32.4 million of them, which as a map
      // of objects held 8.1 GB. The head's are interned first and keep the head's indices; what the
      // body adds is numbered densely from past the head.
      private val arena = new Arena

      private val headIndices: Array[Int] =
        seed.expressions.toVector.sortBy(_._2).flatMap((n, id) => key(n).map { k =>
          arena.intern(k._1, k._2, k._3, k._4)
          id
        }).toArray

      private def fileIndex(local: Int): Int =
        if (local < headIndices.length) headIndices(local) else seed.nextExpression + local - headIndices.length

      private def node(n: Lx): Int = {
        val (kind, a, b, c) = key(n).getOrElse(refuse(s"the body cannot write $n"))
        val interned = arena.intern(kind, a, b, c)
        if (interned >= 0) fileIndex(interned)
        else {
          val id = fileIndex(-interned - 1)
          val record = n match {
            case Lx.BVar(index) => s"""{"bvar":$index,"ie":$id}"""
            case Lx.Sort(level) => s"""{"ie":$id,"sort":$level}"""
            case Lx.Const(c, levels) => s"""{"const":{"name":$c,"us":[${levels.mkString(",")}]},"ie":$id}"""
            case Lx.App(f, a) => s"""{"app":{"arg":$a,"fn":$f},"ie":$id}"""
            case Lx.Lam(b, t, body, info) =>
              s"""{"ie":$id,"lam":{"binderInfo":"$info","body":$body,"name":$b,"type":$t}}"""
            case Lx.Pi(b, t, body, info) =>
              s"""{"forallE":{"binderInfo":"$info","body":$body,"name":$b,"type":$t},"ie":$id}"""
          }
          out.write(record + "\n")
          id
        }
      }

      private def bvar(index: Int): Int = node(Lx.BVar(index))
      private def const(dotted: String, levels: List[Int] = Nil): Int = node(Lx.Const(name(dotted.split('.').toList), levels))
      private def constant(prefix: String, raw: String): Int = node(Lx.Const(name(List(prefix, raw)), Nil))
      private def app(fn: Int, arguments: Int*): Int = arguments.foldLeft(fn)((f, a) => node(Lx.App(f, a)))
      private def info(instance: Boolean): String = if (instance) "instImplicit" else "default"
      private def lam(binder: String, ty: Int, body: Int, instance: Boolean = false): Int =
        node(Lx.Lam(name(List(binder)), ty, body, info(instance)))
      private def pi(binder: String, ty: Int, body: Int, instance: Boolean = false): Int =
        node(Lx.Pi(name(List(binder)), ty, body, info(instance)))

      /**
       * Each step's name, `SymS.<index>` with the index as a numeric component, by step rather than
       * in `names`: they are one per step, 4.3 million for the library, and an array indexed by the
       * step holds each in four bytes. Zero is not yet written, since zero is the anonymous name.
       */
      private val stepNames = new Array[Int](nodes.length)

      private def stepName(index: Int): Int =
        if (stepNames(index) != 0) stepNames(index)
        else {
          // The parent first: a record refers only to what is already written.
          val parent = name(List("SymS"))
          val id = nextName()
          out.write(s"""{"in":$id,"num":{"i":$index,"pre":$parent}}""" + "\n")
          stepNames(index) = id
          id
        }

      private def step(index: Int): Int = node(Lx.Const(stepName(index), Nil))

      private lazy val prop: Int = node(Lx.Sort(0))
      private lazy val typ: Int = node(Lx.Sort(levelOne))
      private val one = List(levelOne)

      private def declare(kind: String, declName: String, ty: Int, value: Int, hints: String = ""): Unit =
        declareNamed(kind, name(declName.split('.').toList match {
          case first :: rest if first == "Sym" || first == "SymT" || first == "SymI" || first == "Symbolum" =>
            List(first, rest.mkString("."))
          case parts => parts
        }), ty, value, hints)

      private def declareNamed(kind: String, n: Int, ty: Int, value: Int, hints: String = ""): Unit = {
        val extra = if (kind == "def") s""","hints":$hints,"safety":"safe"""" else ""
        out.write(s"""{"$kind":{"all":[$n]$extra,"levelParams":[],"name":$n,"type":$ty,"value":$value}}""" + "\n")
      }

      // ---------------------------------------------------------------- contexts

      /**
       * Where each thing a term can mention is bound, as a de Bruijn level: the type variables and
       * their instances, the free variables and the hypotheses. A bound variable is the term's own
       * and needs no entry. What has no entry is defaulted, as a premise holds at every instance: a
       * type variable to `Prop`, a free variable to `Classical.ofNonempty` at its type.
       */
      private final case class Context(
        types: Map[String, (Int, Int)],
        frees: Map[Expr.Free, Int],
        hypotheses: Map[Expr, Int],
        depth: Int
      ) {
        def index(level: Int, at: Int): Int = at - 1 - level
      }

      private val Empty = Context(Map.empty, Map.empty, Map.empty, 0)

      /** `t` as a Lean type, at `at` binders deep. */
      private def leanType(t: Ty, c: Context, at: Int): Int = t match {
        case Ty.Variable(v) => c.types.get(v).fold(prop)((level, _) => bvar(c.index(level, at)))
        case Ty.Operator("bool", Nil) => prop
        case Ty.Operator(Individuals, Nil) => const("Nat")
        case Ty.Operator("fun", List(domain, codomain)) =>
          pi("a", leanType(domain, c, at), leanType(codomain, c, at + 1))
        case Ty.Operator(name, arguments) if typeDefs.contains(name) =>
          app(constant("SymT", name), arguments.flatMap(a => List(leanType(a, c, at), instance(a, c, at)))*)
        case Ty.Operator(name, _) => refuse(s"the type `$name` is used and the proof does not define it")
      }

      /** A proof that `t` is inhabited, at `at` binders deep. */
      private def instance(t: Ty, c: Context, at: Int): Int = t match {
        case Ty.Variable(v) => c.types.get(v).fold(const("SymP.neProp"))((_, level) => bvar(c.index(level, at)))
        case Ty.Operator("bool", Nil) => const("SymP.neProp")
        case Ty.Operator(Individuals, Nil) => const("SymP.neNat")
        case Ty.Operator("fun", List(domain, codomain)) =>
          app(const("SymP.neFun"), leanType(domain, c, at), leanType(codomain, c, at), instance(codomain, c, at))
        case Ty.Operator(name, arguments) if typeDefs.contains(name) =>
          app(constant("SymI", name), arguments.flatMap(a => List(leanType(a, c, at), instance(a, c, at)))*)
        case Ty.Operator(name, _) => refuse(s"the type `$name` is used and the proof does not define it")
      }

      /** A type with every variable `c` does not bind defaulted to `bool`, as `leanType` reads it. */
      private def defaulted(t: Ty, c: Context): Ty =
        Ty.substitute(Ty.variables(t).filterNot(c.types.contains).map(_ -> Ty.Bool).toMap, t)

      /** `expression` as a Lean term, at `at` binders deep, `local` of them its own lambdas. */
      private def term(expression: Expr, c: Context, at: Int, local: Int = 0): Int = expression match {
        case Expr.Bound(index) =>
          if (index >= local) refuse("a term in the proof has a dangling bound variable")
          bvar(index)
        case variable: Expr.Free =>
          c.frees.get(variable) match {
            case Some(level) => bvar(c.index(level, at))
            case None =>
              val t = defaulted(variable.ty, c)
              app(const("Classical.ofNonempty", one), leanType(t, c, at), instance(t, c, at))
          }
        case Expr.Constant(name, instanceType, _) =>
          kinds(name) match {
            case Kind.Primitive if name == Equality =>
              Ty.destFun(instanceType) match {
                case Some((domain, _)) => app(const("Eq", one), leanType(domain, c, at))
                case None => refuse("`=` is used at a type that is not a function type")
              }
            case Kind.Primitive =>
              Ty.destFun(instanceType).flatMap((predicate, _) => Ty.destFun(predicate)) match {
                case Some((domain, _)) => app(const("SymP.select"), leanType(domain, c, at), instance(domain, c, at))
                case None => refuse("`select` is used at a type that is not `(a -> bool) -> a`")
              }
            case _ =>
              val arguments = instantiation(name, instanceType).flatMap(a => List(leanType(a, c, at), instance(a, c, at)))
              app(constant("Sym", name), arguments*)
          }
        case Expr.Apply(fn, argument) => app(term(fn, c, at, local), term(argument, c, at, local))
        case Expr.Lambda(binder, body) =>
          lam(s"b#$local", leanType(binder, c, at), term(body, c, at + 1, local + 1))
      }

      // ---------------------------------------------------------------- telescopes

      /** A sequent's parts, in the order its theorem binds them. */
      private final case class Sequent(types: List[String], frees: Vector[Expr.Free], hypotheses: Vector[Expr])

      /** Each step's sequent once computed, by step: a step's own theorem and every caller ask for it. */
      private val sequents = Array.fill(nodes.length)(Option.empty[Sequent])

      private def sequent(index: Int): Sequent =
        sequents(index).getOrElse {
          val claim = nodes(index).claim
          val all = claimTerms(claim)
          val computed =
            Sequent(all.flatMap(Expr.typeVariables).toSet.toList.sorted, all.flatMap(Expr.freeVariables).distinct, claim.hypotheses.distinct)
          sequents(index) = Some(computed)
          computed
        }

      /** A binder of a telescope: its name, its type built in the context before it, its kind. */
      private final case class Binder(name: String, ty: Int, instance: Boolean)

      /** The binders of a sequent, outermost first, and the context inside all of them. */
      private def telescope(s: Sequent): (Vector[Binder], Context) = {
        val typed = s.types.foldLeft((Vector.empty[Binder], Empty)) { case ((binders, c), v) =>
          val at = c.depth
          // One binder in, the type variable is the nearest one.
          val pair = Vector(
            Binder(s"ty#$v", typ, instance = false),
            Binder(s"inst#$v", app(const("Nonempty", one), bvar(0)), instance = true)
          )
          (binders ++ pair, c.copy(types = c.types.updated(v, (at, at + 1)), depth = at + 2))
        }
        val valued = s.frees.foldLeft(typed) { case ((binders, c), v) =>
          (binders :+ Binder(v.name, leanType(v.ty, c, c.depth), instance = false),
            c.copy(frees = c.frees.updated(v, c.depth), depth = c.depth + 1))
        }
        s.hypotheses.foldLeft(valued) { case ((binders, c), h) =>
          (binders :+ Binder("h", term(h, c, c.depth), instance = false),
            c.copy(hypotheses = c.hypotheses.updated(h, c.depth), depth = c.depth + 1))
        }
      }

      /** The binders wrapped around `inner`, as a `∀` or a `fun`. */
      private def wrap(binders: Vector[Binder], inner: Int, quantify: Boolean): Int =
        binders.foldRight(inner) { (binder, body) =>
          if (quantify) pi(binder.name, binder.ty, body, binder.instance)
          else lam(binder.name, binder.ty, body, binder.instance)
        }

      // ---------------------------------------------------------------- calls

      /**
       * Step `index` applied to its arguments, in the order its theorem binds them. A type variable
       * the caller does not assign is `Prop`, a free variable the same is `Classical.ofNonempty`, as
       * in `term`; a hypothesis the caller cannot supply is a defect of the record, and is refused.
       */
      private def call(index: Int, c: Context, at: Int, types: String => Ty, free: Expr.Free => Option[Int], hypothesis: Expr => Option[Int]): Int = {
        val premise = sequent(index)
        val assignment = premise.types.map(v => v -> types(v)).toMap
        val typeArguments = premise.types.flatMap { v =>
          val t = defaulted(assignment(v), c)
          List(leanType(t, c, at), instance(t, c, at))
        }
        val freeArguments = premise.frees.map { v =>
          free(v).getOrElse {
            val t = defaulted(Ty.substitute(assignment, v.ty), c)
            app(const("Classical.ofNonempty", one), leanType(t, c, at), instance(t, c, at))
          }
        }
        val hypothesisArguments = premise.hypotheses.map { h =>
          hypothesis(h).getOrElse(refuse(s"step $index is used where one of its hypotheses is not available"))
        }
        app(step(index), (typeArguments ++ freeArguments ++ hypothesisArguments)*)
      }

      /** The premise called with this context's own binders for everything they share. */
      private def same(index: Int, c: Context, at: Int): Int =
        call(
          index,
          c,
          at,
          types = v => if (c.types.contains(v)) Ty.Variable(v) else Ty.Bool,
          free = v => c.frees.get(v).map(level => bvar(c.index(level, at))),
          hypothesis = h => c.hypotheses.get(h).map(level => bvar(c.index(level, at)))
        )

      private def sides(index: Int): (Expr, Expr) =
        Expr.sidesOf(nodes(index).claim.conclusion).getOrElse(refuse(s"step $index is not an equation"))

      private def application(index: Int, expression: Expr): (Expr, Expr) = expression match {
        case Expr.Apply(fn, argument) => (fn, argument)
        case _ => refuse(s"step $index is a congruence whose side is not an application")
      }

      /** A side of a premise's equation, read in this context with the premise's defaults. */
      private def premiseSide(index: Int, left: Boolean, c: Context, at: Int): Int = {
        val (l, r) = sides(index)
        term(if (left) l else r, c, at)
      }

      // ---------------------------------------------------------------- steps

      private def proofOf(index: Int, c: Context): Int = {
        val node = nodes(index)
        val at = c.depth
        val premises = node.premises
        node.step match {
          case Step.Reflexivity(_) | Step.BetaStep(_) | Step.Definition(_, _) =>
            val (left, _) = sides(index)
            app(const("rfl", one), leanType(typeOf(left), c, at), term(left, c, at))

          case Step.Assumption(proposition) =>
            bvar(c.index(c.hypotheses.getOrElse(proposition, refuse("an assumption is not among its own hypotheses")), at))

          case Step.Transitivity =>
            val (left, right) = sides(index)
            app(
              const("Eq.trans", one),
              leanType(typeOf(left), c, at),
              term(left, c, at),
              premiseSide(premises(0), left = false, c, at),
              term(right, c, at),
              same(premises(0), c, at),
              same(premises(1), c, at)
            )

          case Step.Congruence =>
            val (left, right) = sides(index)
            val (f, a) = application(index, left)
            val (g, b) = application(index, right)
            app(
              const("congr", List(levelOne, levelOne)),
              leanType(typeOf(a), c, at),
              leanType(typeOf(left), c, at),
              term(f, c, at),
              term(g, c, at),
              term(a, c, at),
              term(b, c, at),
              same(premises(0), c, at),
              same(premises(1), c, at)
            )

          case Step.EqualityElimination =>
            app(
              const("Eq.mp", List(0)),
              premiseSide(premises(0), left = true, c, at),
              term(node.claim.conclusion, c, at),
              same(premises(0), c, at),
              same(premises(1), c, at)
            )

          case Step.Citation(_) => same(premises(0), c, at)

          case Step.Abstraction(variable) =>
            val (left, right) = sides(index)
            val (domain, codomain) = Ty.destFun(typeOf(left)).getOrElse(refuse(s"step $index abstracts to something not a function"))
            val inner = c.copy(frees = c.frees.updated(variable, at), depth = at + 1)
            app(
              const("funext", List(levelOne, levelOne)),
              leanType(domain, c, at),
              lam("a", leanType(domain, c, at), leanType(codomain, c, at + 1)),
              term(left, c, at),
              term(right, c, at),
              lam(variable.name, leanType(variable.ty, c, at), same(premises(0), inner, at + 1))
            )

          case Step.Antisymmetry =>
            val (p, q) = sides(index)
            def direction(premise: Int, assumed: Expr): Int = {
              val inner = c.copy(hypotheses = c.hypotheses.updated(assumed, at), depth = at + 1)
              lam("h", term(assumed, c, at), same(premise, inner, at + 1))
            }
            val (lp, lq) = (term(p, c, at), term(q, c, at))
            app(const("propext"), lp, lq, app(const("Iff.intro"), lp, lq, direction(premises(1), p), direction(premises(0), q)))

          case Step.Instantiation(substitution) =>
            call(
              premises(0),
              c,
              at,
              types = v => if (c.types.contains(v)) Ty.Variable(v) else Ty.Bool,
              free = v =>
                substitution.get(v).map(term(_, c, at)).orElse(c.frees.get(v).map(level => bvar(c.index(level, at)))),
              hypothesis = h => c.hypotheses.get(Expr.substitute(substitution, h)).map(level => bvar(c.index(level, at)))
            )

          case Step.TypeInstantiation(substitution) =>
            call(
              premises(0),
              c,
              at,
              types = v => substitution.getOrElse(v, Ty.Variable(v)),
              free = v => c.frees.get(Expr.Free(v.name, Ty.substitute(substitution, v.ty))).map(level => bvar(c.index(level, at))),
              hypothesis = h => c.hypotheses.get(Expr.substituteTypes(substitution, h)).map(level => bvar(c.index(level, at)))
            )

          case Step.Axiom(proposition) =>
            val variables = Expr.typeVariables(proposition).toList.sorted
            app(
              constant("SymA", axiomIndex(proposition).toString),
              variables.flatMap(v => List(leanType(Ty.Variable(v), c, at), instance(Ty.Variable(v), c, at)))*
            )

          case Step.TypeDefinition(name, _, _, half) =>
            val definition = typeDefs(name)
            val (domain, abstractType) = representation(name, definition)
            val variable = sequent(index).frees.headOption.getOrElse(refuse(s"step $index has no variable to state the bijection at"))
            val lemma = half match {
              case Step.Half.AbstractionOfRepresentation => "SymP.tyAbs_rep"
              case Step.Half.Characterisation => "SymP.tyChar"
            }
            app(
              const(lemma),
              leanType(domain, c, at),
              term(definition.predicate, c, at),
              fallback(abstractType, c, at),
              term(variable, c, at)
            )
        }
      }

      /** The element `abs` takes where the predicate fails: any, and `Classical.choice` names one. */
      private def fallback(abstractType: Ty, c: Context, at: Int): Int =
        app(const("Classical.choice", one), leanType(abstractType, c, at), instance(abstractType, c, at))

      private def stepDeclaration(index: Int): Unit = {
        val (binders, c) = telescope(sequent(index))
        val statement = term(nodes(index).claim.conclusion, c, c.depth)
        val ty = wrap(binders, statement, quantify = true)
        val value = wrap(binders, proofOf(index, c), quantify = false)
        declareNamed("thm", stepName(index), ty, value)
        publishedAt.getOrElse(index, Vector.empty).foreach { n =>
          declare("thm", s"Symbolum.$n", ty, step(index))
        }
      }

      // ---------------------------------------------------------------- definitions

      private val heights = mutable.HashMap.empty[String, Int]

      private def height(body: Expr): Int = body match {
        case Expr.Constant(name, _, _) => heights.getOrElse(name, 0)
        case Expr.Apply(f, a) => height(f) max height(a)
        case Expr.Lambda(_, b) => height(b)
        case _ => 0
      }

      /** Type parameters and their instances as binders, and the context they make. */
      private def parameterBinders(variables: List[String]): (Vector[Binder], Context) =
        telescope(Sequent(variables, Vector.empty, Vector.empty))

      private def constantDeclaration(name: String): Unit = kinds(name) match {
        case Kind.Defined(body) =>
          val generic = definitionChecks(name, body)
          val (binders, c) = parameterBinders(sortedVariables(generic))
          val h = height(body) + 1
          heights.update(name, h)
          if (!headConstants.contains(name))
            declare(
              "def",
              s"Sym.$name",
              wrap(binders, leanType(generic, c, c.depth), quantify = true),
              wrap(binders, term(body, c, c.depth), quantify = false),
              s"""{"regular":$h}"""
            )
        case _ => ()
      }

      private def typeDeclaration(name: String): Unit = {
        val definition = typeDefs(name)
        val (domain, abstractType) = representation(name, definition)
        val (binders, c) = parameterBinders(parameters(definition))
        val at = c.depth
        val predicate = term(definition.predicate, c, at)
        val carrier = leanType(domain, c, at)
        declare("def", s"SymT.$name", wrap(binders, typ, quantify = true), wrap(binders, app(const("Subtype", one), carrier, predicate), quantify = false), "\"abbrev\"")
        val witness = nodes(definition.witness)
        if (witness.claim.hypotheses.nonEmpty) refuse(s"the witness of `$name` holds under an assumption")
        val element = witness.claim.conclusion match {
          case Expr.Apply(_, element) => term(element, c, at)
          case _ => refuse(s"the witness of `$name` is not a predicate applied to a term")
        }
        val witnessProof = same(definition.witness, c, at)
        val abstractLean = leanType(abstractType, c, at)
        declare(
          "thm",
          s"SymI.$name",
          wrap(binders, app(const("Nonempty", one), abstractLean), quantify = true),
          wrap(binders, app(const("Nonempty.intro", one), abstractLean, app(const("Subtype.mk", one), carrier, predicate, element, witnessProof)), quantify = false)
        )
        declare(
          "def",
          s"Sym.${definition.absName}",
          wrap(binders, pi("a", carrier, leanType(abstractType, c, at + 1)), quantify = true),
          wrap(binders, app(const("SymP.tyAbs"), carrier, predicate, fallback(abstractType, c, at)), quantify = false),
          "{\"regular\":1}"
        )
        declare(
          "def",
          s"Sym.${definition.repName}",
          wrap(binders, pi("a", abstractLean, leanType(domain, c, at + 1)), quantify = true),
          wrap(binders, app(const("Subtype.val", one), carrier, predicate), quantify = false),
          "{\"regular\":1}"
        )
      }

      def write(): Unit = {
        items.foreach {
          case ConstItem(name) => constantDeclaration(name)
          case TypeItem(name) => typeDeclaration(name)
          case StepItem(index) => stepDeclaration(index)
          // The head declares the bridges and what they need; those constants were met above as
          // items of their own, which is where their heights were recorded.
          case BridgeItem => ()
        }
        out.flush()
      }
    }
  }
}
