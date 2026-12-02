package garden.xeno.symbolum.lean

import garden.xeno.symbolum.checker.{Claim, Expr, Node, Parse, Step, Ty}

import scala.annotation.tailrec
import scala.util.control.NoStackTrace

/**
 * A Symbolum proof, written as a Lean 4 file that Lean checks on its own.
 *
 * What it reads is the text `Proof.write` puts down, through `Parse`, which is the route that
 * shares no type with the kernel: the same input the second checker reads. What it writes is a
 * file that needs Lean's core library and nothing else, so `lean file.lean` is the whole of
 * checking it. `docs/adr/0081` is the decision, and the prelude next to this file is the fixed part
 * of every output.
 *
 * == The encoding ==
 *
 * Shallow. A type is a Lean type, `bool` is `Prop`, and every step of the proof is a Lean theorem
 * whose statement is that step's sequent: its type variables, then its free variables, then its
 * hypotheses as parameters, and its conclusion as the type. A step proves its statement by applying
 * the theorems of its premises, with every argument passed by name, so the order Lean happens to
 * give the parameters is nowhere in the call. Each statement is written out rather than inferred,
 * which is what makes the output a second checker rather than a transcript: Lean confirms that
 * every intermediate sequent is the one Symbolum claims, not only the last.
 *
 * The ten rules map onto five lemmas of Lean's core and two of its terms: `rfl` for reflexivity, for
 * beta and for a definition, `Eq.trans`, `congr`, `funext` for abstraction, `Eq.mp`, and `propext`
 * over an `Iff` for the antisymmetry rule. Instantiation of a term or a type variable is
 * application, which in Lean is substitution in the same capture-free sense.
 *
 * == What it refuses, and why refusing is the point ==
 *
 * A translation wrong in a way nobody can see is worse than none, so everything this file does not
 * know the meaning of is a refusal naming it: a declared constant other than `=` and `select`, a
 * type operator other than `bool`, `fun`, `ind` and those the proof itself defines, an axiom not
 * among the ones the caller vouches for, two constants sharing a name with different definitions,
 * and a constant or type whose definition the proof does not carry.
 *
 * The axioms are not translated as axioms. Each is PROVED in Lean, from the prelude's native
 * statements and the bridge lemmas below, which rewrite the connectives Symbolum defines into
 * Lean's. If a connective were translated wrongly the bridge would fail to prove, and Lean would
 * say so; an axiom asserted instead would have been believed, and a false one would make every
 * exported theorem vacuous.
 */
object Export {

  /** The fixed part of every file, read from the resource next to this class. */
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
   * The proof `proof` as a Lean file, or why it cannot be one.
   *
   * `axioms` is every proposition the caller vouches for as an axiom of the theory the proof was
   * built in; an axiom step asserting anything else is refused rather than translated, since this
   * file has no way of proving it and asserting it is what the design forbids.
   */
  def text(proof: Parse.Proof, axioms: Set[Expr], title: String): Either[String, String] =
    try Right(new Writer(proof, axioms, title).write())
    catch { case refused: Refused => Left(refused.getMessage) }

  /** A refusal, thrown inside the writer and caught at its one entry point. */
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

  private final class Writer(proof: Parse.Proof, vouched: Set[Expr], title: String) {
    import Item.*

    private val nodes: Vector[Node] = proof.nodes

    // ------------------------------------------------------------------ names

    private def quoted(raw: String): String = {
      if (raw.contains('«') || raw.contains('»'))
        refuse(s"the name `$raw` contains a guillemet, which a Lean name cannot quote")
      s"«$raw»"
    }

    private def constantName(name: String): String = s"Sym.${quoted(name)}"
    private def typeName(name: String): String = s"SymT.${quoted(name)}"
    private def stepName(index: Int): String = s"SymS.«$index»"
    private def typeVariable(name: String): String = quoted(s"ty#$name")
    private def boundName(depth: Int): String = s"«b#$depth»"

    // Every free variable and every hypothesis the proof mentions, numbered densely in the order
    // the record first mentions it. Numbered up front rather than on first use, so that a name is a
    // property of the proof and not of the order the declarations happen to be written in.
    private def numbered[A](all: Vector[A]): Map[A, Int] = all.distinct.zipWithIndex.toMap

    private lazy val frees: Map[Expr.Free, Int] =
      numbered(nodes.flatMap(node => (claimTerms(node.claim) ++ ownTerms(node.step)).flatMap(Expr.freeVariables)))

    private lazy val hypotheses: Map[Expr, Int] =
      numbered(nodes.flatMap { node =>
        val own = node.step match {
          case Step.Assumption(proposition) => Vector(proposition)
          case Step.Antisymmetry => Expr.sidesOf(node.claim.conclusion).toVector.flatMap((p, q) => Vector(p, q))
          case _ => Vector.empty
        }
        node.claim.hypotheses ++ own
      })

    private def freeName(free: Expr.Free): String =
      quoted(s"${free.name}#${frees.getOrElse(free, refuse(s"`${free.name}` is a variable the proof does not mention"))}")

    private def hypothesisName(proposition: Expr): String =
      s"«h#${hypotheses.getOrElse(proposition, refuse("a hypothesis is used that the proof does not mention"))}»"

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

    // ------------------------------------------------------------------ types

    private def sortedVariables(ty: Ty): List[String] = Ty.variables(ty).toList.sorted

    private def typeParameters(variables: List[String]): String =
      variables.map(v => s" (${typeVariable(v)} : Type) [Nonempty ${typeVariable(v)}]").mkString

    private def typeOf(expression: Expr): Ty =
      Expr.typeOf(expression).getOrElse(refuse("a term in the proof is not well typed"))

    private def ty(t: Ty): String = t match {
      case Ty.Variable(name) => typeVariable(name)
      case Ty.Operator("bool", Nil) => "Prop"
      case Ty.Operator("fun", List(domain, codomain)) => s"(${ty(domain)} → ${ty(codomain)})"
      case Ty.Operator(Individuals, Nil) => "Nat"
      case Ty.Operator(name, arguments) if typeDefs.contains(name) =>
        if (arguments.isEmpty) typeName(name) else s"(${typeName(name)}${arguments.map(a => " " + ty(a)).mkString})"
      case Ty.Operator(name, _) =>
        refuse(s"the type `$name` is used and the proof does not define it")
    }

    private def operators(t: Ty): Set[String] = t match {
      case Ty.Variable(_) => Set.empty
      case Ty.Operator(name, arguments) => arguments.foldLeft(Set(name))(_ ++ operators(_))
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
      val parameters = Expr.typeVariables(definition.predicate).toList.sorted
      (domain, Ty.Operator(owner, parameters.map(Ty.Variable.apply)))
    }

    // ------------------------------------------------------------------ terms

    private def term(expression: Expr, depth: Int, free: Expr.Free => String): String = expression match {
      case Expr.Bound(index) =>
        if (index >= depth) refuse("a term in the proof has a dangling bound variable")
        boundName(depth - 1 - index)
      case variable: Expr.Free => free(variable)
      case Expr.Constant(name, instanceType, _) => constant(name, instanceType)
      case Expr.Apply(fn, argument) => s"(${term(fn, depth, free)} ${term(argument, depth, free)})"
      case Expr.Lambda(binder, body) =>
        s"(fun (${boundName(depth)} : ${ty(binder)}) => ${term(body, depth + 1, free)})"
    }

    private def constant(name: String, instanceType: Ty): String = kinds(name) match {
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
        val generic = genericType(name)
        val assignment = matchType(generic, instanceType, Map.empty)
        val arguments = sortedVariables(generic).map(v => " " + ty(assignment(v))).mkString
        if (arguments.isEmpty) constantName(name) else s"(${constantName(name)}$arguments)"
    }

    private def closedTerm(expression: Expr): String =
      term(expression, 0, variable => refuse(s"`${variable.name}` is free in a definition"))

    private def contextTerm(expression: Expr): String = term(expression, 0, freeName)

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
        Bridges.map(_._1).filter(kinds.contains).map(ConstItem.apply)
    }

    /** Every item the result needs, each after what it needs. Iterative: a proof is deep. */
    private def order(root: Item): Vector[Item] = {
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
      step(List((root, false)), Set.empty, Set.empty, Vector.empty)
    }

    // ------------------------------------------------------------------ declarations

    private def declaration(item: Item): String = item match {
      case ConstItem(name) =>
        kinds(name) match {
          case Kind.Defined(body) =>
            val generic = typeOf(body)
            if (!Expr.typeVariables(body).subsetOf(Ty.variables(generic)))
              refuse(s"the definition of `$name` mentions a type variable its type does not")
            if (Expr.freeVariables(body).nonEmpty || !Expr.isClosed(body))
              refuse(s"the definition of `$name` is not closed")
            s"noncomputable def ${constantName(name)}${typeParameters(sortedVariables(generic))} : ${ty(generic)} :=\n  ${closedTerm(body)}"
          case _ => ""
        }

      case TypeItem(name) => typeDeclaration(name, typeDefs(name))

      case BridgeItem =>
        Bridges.filter((name, _) => kinds.contains(name)).map(_._2).mkString("\n\n")

      case StepItem(index) => stepDeclaration(index)
    }

    private def typeDeclaration(name: String, definition: TypeDef): String = {
      val (domain, abstractType) = representation(name, definition)
      val parameters = Expr.typeVariables(definition.predicate).toList.sorted
      val binders = typeParameters(parameters)
      val applied = ty(abstractType)
      val predicate = closedTerm(definition.predicate)
      val witness = nodes(definition.witness).claim
      if (witness.hypotheses.nonEmpty) refuse(s"the witness of `$name` holds under an assumption")
      val witnessCall = call(
        definition.witness,
        types = variable => if (parameters.contains(variable)) Some(typeVariable(variable)) else None,
        free = _ => None,
        hypothesis = _ => None
      )
      val default = s"(Classical.choice (inferInstanceAs (Nonempty $applied)))"
      Vector(
        s"abbrev ${typeName(name)}$binders : Type := Subtype $predicate",
        s"noncomputable instance$binders : Nonempty $applied := ⟨⟨_, $witnessCall⟩⟩",
        s"noncomputable def ${constantName(definition.absName)}$binders : ${ty(domain)} → $applied :=\n  SymP.tyAbs $predicate $default",
        s"noncomputable def ${constantName(definition.repName)}$binders : $applied → ${ty(domain)} :=\n  Subtype.val"
      ).mkString("\n\n")
    }

    /** A sequent's parts, in the order its Lean theorem takes them. */
    private final case class Sequent(types: List[String], frees: Vector[Expr.Free], hypotheses: Vector[Expr])

    private def sequentOf(claim: Claim): Sequent = {
      val all = claimTerms(claim)
      val types = all.flatMap(Expr.typeVariables).toSet.toList.sorted
      val variables = all.flatMap(Expr.freeVariables).distinct
      val hyps = claim.hypotheses.distinct
      Sequent(types, variables.sortBy(frees), hyps.sortBy(hypotheses))
    }

    private lazy val sequents: Vector[Sequent] = nodes.map(node => sequentOf(node.claim))
    private def sequent(index: Int): Sequent = sequents(index)

    /**
     * A premise applied to its arguments, every one by name.
     *
     * A type variable the premise has and the caller does not assign is `Prop`, and a free variable
     * the same is `Classical.ofNonempty`: what a rule eliminates, like the middle term of a
     * transitivity, can be anything, and a premise holds at every instance. A hypothesis the caller
     * cannot supply is a defect of the record rather than something to default, and is refused.
     */
    private def call(
      index: Int,
      types: String => Option[String],
      free: Expr.Free => Option[String],
      hypothesis: Expr => Option[String]
    ): String = {
      val premise = sequent(index)
      val typeArguments = premise.types.map(v => s" (${typeVariable(v)} := ${types(v).getOrElse("Prop")})")
      val freeArguments = premise.frees.map(v => s" (${freeName(v)} := ${free(v).getOrElse("(Classical.ofNonempty)")})")
      val hypothesisArguments = premise.hypotheses.map { h =>
        val supplied = hypothesis(h).getOrElse(
          refuse(s"step $index is used where one of its hypotheses is not available")
        )
        s" (${hypothesisName(h)} := $supplied)"
      }
      s"(${stepName(index)}${typeArguments.mkString}${freeArguments.mkString}${hypothesisArguments.mkString})"
    }

    /** The premise called with the conclusion's own names for everything they share. */
    private def same(index: Int, at: Sequent, extraFrees: Set[Expr.Free] = Set.empty, extraHyps: Set[Expr] = Set.empty): String =
      call(
        index,
        types = v => Option.when(at.types.contains(v))(typeVariable(v)),
        free = v => Option.when(at.frees.contains(v) || extraFrees.contains(v))(freeName(v)),
        hypothesis = h => Option.when(at.hypotheses.contains(h) || extraHyps.contains(h))(hypothesisName(h))
      )

    private def sides(index: Int): (Expr, Expr) =
      Expr.sidesOf(nodes(index).claim.conclusion).getOrElse(refuse(s"step $index is not an equation"))

    private def application(index: Int, expression: Expr): (Expr, Expr) = expression match {
      case Expr.Apply(fn, argument) => (fn, argument)
      case _ => refuse(s"step $index is a congruence whose side is not an application")
    }

    private def stepDeclaration(index: Int): String = {
      val node = nodes(index)
      val here = sequent(index)
      val binders =
        typeParameters(here.types) +
          here.frees.map(v => s" (${freeName(v)} : ${ty(v.ty)})").mkString +
          here.hypotheses.map(h => s" (${hypothesisName(h)} : ${contextTerm(h)})").mkString
      val statement = contextTerm(node.claim.conclusion)
      val premises = node.premises

      val body = node.step match {
        case Step.Reflexivity(_) | Step.BetaStep(_) | Step.Definition(_, _) => "rfl"

        case Step.Assumption(proposition) => hypothesisName(proposition)

        // The three below name their implicit arguments, from this step's own conclusion. Left to
        // unification, Lean meets the statement after beta-reducing it, so a conclusion
        // `f a = g b` whose `g b` is a redex is split at the wrong application and the step fails
        // although it is right. The middle of a transitivity and the antecedent of an
        // elimination are the exception: they may mention what this step does not bind, and the
        // premise's own type fixes them.
        case Step.Transitivity =>
          val (left, right) = sides(index)
          s"@Eq.trans ${ty(typeOf(left))} ${contextTerm(left)} _ ${contextTerm(right)} ${same(premises(0), here)} ${same(premises(1), here)}"
        case Step.Congruence =>
          val (left, right) = sides(index)
          val (f, a) = application(index, left)
          val (g, b) = application(index, right)
          s"@congr ${ty(typeOf(a))} ${ty(typeOf(left))} ${contextTerm(f)} ${contextTerm(g)} ${contextTerm(a)} ${contextTerm(b)} ${same(premises(0), here)} ${same(premises(1), here)}"
        case Step.EqualityElimination =>
          s"@Eq.mp _ ${statement} ${same(premises(0), here)} ${same(premises(1), here)}"
        case Step.Citation(_) => same(premises(0), here)

        case Step.Abstraction(variable) =>
          s"funext (fun (${freeName(variable)} : ${ty(variable.ty)}) => ${same(premises(0), here, extraFrees = Set(variable))})"

        case Step.Antisymmetry =>
          val (p, q) = Expr.sidesOf(node.claim.conclusion).getOrElse(refuse(s"step $index is not an equation"))
          val forwards = same(premises(1), here, extraHyps = Set(p))
          val backwards = same(premises(0), here, extraHyps = Set(q))
          s"propext (Iff.intro (fun (${hypothesisName(p)} : ${contextTerm(p)}) => $forwards) (fun (${hypothesisName(q)} : ${contextTerm(q)}) => $backwards))"

        case Step.Instantiation(substitution) =>
          call(
            premises(0),
            types = v => Option.when(here.types.contains(v))(typeVariable(v)),
            free = v =>
              substitution.get(v).map(contextTerm).orElse(Option.when(here.frees.contains(v))(freeName(v))),
            hypothesis = h => {
              val image = Expr.substitute(substitution, h)
              Option.when(here.hypotheses.contains(image))(hypothesisName(image))
            }
          )

        case Step.TypeInstantiation(substitution) =>
          call(
            premises(0),
            types = v => Some(ty(substitution.getOrElse(v, Ty.Variable(v)))),
            free = v => {
              val image = Expr.Free(v.name, Ty.substitute(substitution, v.ty))
              Option.when(here.frees.contains(image))(freeName(image))
            },
            hypothesis = h => {
              val image = Expr.substituteTypes(substitution, h)
              Option.when(here.hypotheses.contains(image))(hypothesisName(image))
            }
          )

        case Step.Axiom(proposition) =>
          if (!vouched.contains(proposition))
            refuse("the proof rests on an axiom the caller does not vouch for, and an axiom is proved here or refused")
          val bridges = Bridges.map(_._1).filter(kinds.contains).map(BridgeNames)
          s"by\n  try simp only [${bridges.mkString(", ")}]\n  $AxiomTactic"

        case Step.TypeDefinition(name, _, _, half) =>
          val definition = typeDefs(name)
          val (_, abstractType) = representation(name, definition)
          val default = s"(Classical.choice (inferInstanceAs (Nonempty ${ty(abstractType)})))"
          val predicate = closedTerm(definition.predicate)
          val variable = here.frees.headOption.getOrElse(refuse(s"step $index has no variable to state the bijection at"))
          half match {
            case Step.Half.AbstractionOfRepresentation =>
              s"SymP.tyAbs_rep $predicate $default ${freeName(variable)}"
            case Step.Half.Characterisation =>
              s"SymP.tyChar $predicate $default ${freeName(variable)}"
          }
      }

      s"theorem ${stepName(index)}$binders :\n    $statement :=\n  $body"
    }

    def write(): String = {
      if (nodes.isEmpty) refuse("the proof has no steps")
      val items = order(StepItem(proof.theorem))
      val declarations = items.map(declaration).filter(_.nonEmpty)
      val header =
        s"""-- $title
           |-- Written by garden.xeno.symbolum.lean.Export from Symbolum's proof record. Do not edit:
           |-- regenerate it. `lean` on this file is the whole of checking it.
           |
           |-- A step binds every variable of its sequent and every bridge names every connective, so
           |-- an unused binder or simp lemma is the shape of the record rather than a slip.
           |set_option linter.unusedVariables false
           |set_option linter.unusedSimpArgs false
           |""".stripMargin
      val footer = s"#print axioms ${stepName(proof.theorem)}"
      (Vector(header, Prelude) ++ declarations :+ footer).mkString("\n\n") + "\n"
    }
  }
}
