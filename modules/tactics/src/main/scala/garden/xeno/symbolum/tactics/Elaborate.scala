package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.*
import garden.xeno.symbolum.theories.{Chain, Datatype, Domain, Library, Natural, NaturalLinear, Peano, Reach, Real, Signature}

/**
 * A proof document checked: each declaration elaborated into kernel calls, and what became of it.
 *
 * The arrangement is LCF's and the trust argument is the one this repository already makes for
 * `tactics`: nothing here constructs a theorem. Every step of a structured proof turns into calls to
 * `Rules`, `Conv`, `Rewrite`, `Apply`, `Classical` and the decision procedures, and the theorem a
 * declaration ends with is the kernel's. An elaborator that is wrong refuses a correct proof or
 * reports a theorem other than the one written, and the second is checked on every declaration: the
 * conclusion must be the claim as read and the hypotheses must be empty, or the declaration is not
 * proved whatever its steps said.
 *
 * == Recovery ==
 *
 * One failed step does not end the checking, which is the property `docs/adr/0070` puts second on
 * the list a proof language has to meet. A failed `have` leaves its claim in the context as an
 * assumption, so the steps after it are still checked against the fact they were written to use,
 * and what they build is then discarded; every branch of a split is checked whether or not another
 * branch failed; a failed declaration leaves every later declaration checked, and a later one that
 * cites it is told the name's proof failed rather than that the name does not exist. Each problem
 * is reported with its line, the refusal, the next step `Remedy` offers, the goal as it stood, and,
 * where a method was asked and refused, what `Refutation` says about whether the goal is false, under
 * the axioms it was to follow from.
 *
 * A declaration with any problem is **incomplete** and contributes nothing: its name is not a fact of
 * the document, and nothing downstream can rest on it. That is the line between this and Lean's
 * `sorry`, which lets a later proof rest on a hole and marks it with a warning. Here a hole is not a
 * theorem, so there is nothing to warn about downstream.
 *
 * == No state ==
 *
 * Every step returns a [[Elaborate.Checked]]: the theorem when there is one, the problems met on the
 * way, and the notes a price depends on. Problems travel in the value rather than into a collection
 * somebody appends to, so a step that is retried, as an alternative of `first` is, contributes
 * exactly what it returned and nothing else.
 */
final class Elaborate private (
  val chain: Chain,
  private val prove: Prove,
  private val library: Library,
  private val arithmetic: NaturalLinear,
  /** Where a claim that did not settle is asked whether it is false. */
  private val refutation: Refutation,
  /**
   * The library labelled for pricing, `Reach.library`, which unlike `Library.of` carries the
   * classical axioms and the naturals' one, so a price can name every axiom it reaches.
   */
  private val priced: Library
) {
  import Elaborate.*
  import Document.{Justification, Method, Step}
  import Environment.Imported

  /** The developments beside the chain a document may import, each built at most once: `docs/adr/0097`. */
  val developments: Developments = Developments.over(chain)

  /** Check a document read from text. */
  def check(text: String): Report = check(Document.read(text))

  /**
   * Check a document already read, on its own.
   *
   * Its imports resolve to nothing here, and each is reported as a problem rather than dropped: a
   * document whose imports were silently ignored would be told that every name it imports does not
   * exist, which sends its writer looking for a typo.
   */
  def check(document: Document.Parsed): Report = {
    val report = check(document, start)
    val unresolved = document.imports.map(taken =>
      Problem(taken.line, s"`import ${taken.name}` resolves to nothing: this document was checked on its own",
        Some("check it with `Check FILE`, which reads an import from beside the file, or through `Workspace`"), None))
    report.copy(imports = unresolved ++ report.imports)
  }

  /** The environment of a document that imports nothing: the chain's widest theory. */
  def start: Environment =
    Environment(Scope(chain.widest.theory, chain.widest.notation, chain.widest.logic, Map.empty), Imported.none, Environment.Reader.Document)

  /**
   * Check a document against what it imports.
   *
   * The theory it is read in is the environment's: the chain's widest with everything the imported
   * documents declare made again in it, and the facts it may cite are the imported theorems beside
   * the library. A definition made again is the same constant, because a defined constant carries
   * its definition (`docs/adr/0008`), so a theorem proved where the import was checked is about the
   * constant this document reads.
   *
   * Which documents those are is not decided here: `Workspace` resolves the names an `import` gives
   * and joins what they answer to, `Environment.join` being the only thing that can.
   */
  def check(document: Document.Parsed, environment: Environment): Report =
    Report(declarations(document, environment.scope, Held.empty.importing(environment.imported), environment.imported), document.errors, Vector.empty)

  /**
   * Check a document in a theory somebody else built, against facts it already holds: a notebook
   * session's, which is the second front end `docs/adr/0070` puts on this elaborator.
   *
   * The theory is the session's as it stands, with whatever it declared, defined and assumed, so a
   * claim about a constant the session introduced reads, and a proof may cite an assumption by
   * name. The facts are the session's named ones, held as this document's own earlier theorems
   * are, which is as citations: a price stops at them and names them, and what they rest on still
   * reaches the theorem through the citation. `missing` is what the session was refused: the names
   * its refused cells would have given, each with where, which a claim writing one is told about as
   * in a document.
   *
   * An `import` inside the text is refused on its line rather than resolved: in a session an
   * import changes the one theory every later cell is read in, which makes it a command of its
   * own and not part of one theorem.
   */
  def within(environment: Environment, missing: Map[String, String], document: Document.Parsed): Report = {
    val own = environment.reader match {
      case Environment.Reader.Session(facts) => facts
      case Environment.Reader.Document => Vector.empty
    }
    val held = own.foldLeft(Held.empty.copy(holder = "this session").importing(environment.imported).misses(missing)) {
      case (acc, (name, theorem)) => acc.proved(name, theorem)
    }
    val refused = document.imports.map(taken =>
      Problem(taken.line, s"`import ${taken.name}` inside a cell: in a session an import is a command of its own",
        Some(s"run `import ${taken.name}` on a line of its own"), None))
    Report(declarations(document, environment.scope, held, environment.imported), document.errors, refused)
  }

  /**
   * `scope` with what a declaration of another document made, made again: a constant from its
   * body, a datatype from its constructors, a function defined by recursion from its clauses.
   *
   * Made again, it is the same constant or type the other document made, because each is made by
   * the same construction from the same description: a defined constant carries its definition
   * (`docs/adr/0008`), and a datatype is a type defined from a predicate its constructors decide.
   * So a theorem the other document proved is about what this scope reads. This is the one place
   * that happens, for the checker's imports, the published library and a notebook's import alike.
   */
  def make(scope: Scope, made: Made): Either[LogicError, Scope] =
    made match {
      case Made.Constant(name, body) =>
        for {
          pair <- LogicError.lift(Kernel.defineConstant(scope.theory, name, body))
          logic <- scope.logic.over(pair._1)
        } yield scope.copy(theory = pair._1, logic = logic)
      case Made.Inductive(specification) =>
        for {
          datatype <- Datatype.define(ground, scope.theory, scope.notation, specification)
          logic <- scope.logic.over(datatype.theory)
        } yield scope.copy(theory = datatype.theory, notation = datatype.notation, logic = logic,
          datatypes = scope.datatypes + (specification.typeName -> datatype))
      case Made.Recursive(typeName, name, parameters, clauses) =>
        for {
          datatype <- scope.datatypes.get(typeName).toRight(MissingDefinition(typeName))
          defined <- Datatype.defineRecursive(datatype, ground, scope.theory, name, parameters, clauses)
          logic <- scope.logic.over(defined._1)
        } yield scope.copy(theory = defined._1, logic = logic)
      case Made.Opaque(name) => opaque(scope, name)
      case Made.Declared(name, ty) => declared(scope, name, ty)
      case Made.Asserted(name, proposition) => asserted(scope, name, proposition).map(_._1)
    }

  /** `scope` with a type of the domain declared. */
  private def opaque(scope: Scope, name: String): Either[LogicError, Scope] =
    for {
      theory <- LogicError.lift(scope.theory.declareTypeOperator(name, 0))
      logic <- scope.logic.over(theory)
    } yield scope.copy(theory = theory, logic = logic, domain = scope.domain.withType(name))

  /** `scope` with a constant of the domain declared. */
  private def declared(scope: Scope, name: String, ty: Type): Either[LogicError, Scope] =
    for {
      theory <- LogicError.lift(scope.theory.declareConstant(name, ty))
      logic <- scope.logic.over(theory)
    } yield scope.copy(theory = theory, logic = logic, domain = scope.domain.withConstant(name, ty))

  /** `scope` with an axiom of the domain asserted, and the axiom. */
  private def asserted(scope: Scope, name: String, proposition: Term): Either[LogicError, (Scope, Kernel.Thm)] =
    for {
      pair <- LogicError.lift(Kernel.assertAxiom(scope.theory, proposition))
      logic <- scope.logic.over(pair._1)
    } yield (scope.copy(theory = pair._1, logic = logic, domain = scope.domain.withAxiom(name, pair._2)), pair._2)

  /**
   * The method `lra`, over the tactic surface's `Linarith` and the chain's classical logic, reading
   * goals in the widest signature as `Prove` does.
   */
  private lazy val lra: Lra = Lra(prove.linarith, chain.classical, chain.widest.logic)

  /** What `Datatype` builds a type and its recursion theorem from, as the chain holds it. */
  private lazy val ground: Datatype.Ground = Datatype.Ground.of(chain)

  /**
   * The connectives' clauses `simp` rewrites with, derived once. A clause that does not derive is a
   * defect of `Simp`, and the elaborator refuses to exist with it.
   */
  private lazy val clauses: Vector[Kernel.Thm] = clausesBuild.get

  private lazy val clausesBuild: Once[Vector[Kernel.Thm]] =
    Once(deriveClauses())(error => s"the simp clauses do not derive: ${error.message}")

  private def deriveClauses(): Either[LogicError, Vector[Kernel.Thm]] =
    Simp.clauses(chain.widest.logic, chain.classical, chain.widest.theory, chain.widest.notation)

  /** The clauses and the base as rules, which every `simp` starts from. */
  private lazy val simpBase: Vector[Kernel.Thm] = simpBaseBuild.get

  private lazy val simpBaseBuild: Once[Vector[Kernel.Thm]] =
    Once(simpRules())(error => s"the simp set holds a fact that is not a rule: ${error.message}")

  private def simpRules(): Either[LogicError, Vector[Kernel.Thm]] =
    sequenceLogic((clauses ++ base).map(theorem => Simp.rules(chain.widest.logic, theorem))).map(_.flatten)

  private def sequenceLogic[A](results: Vector[Either[LogicError, A]]): Either[LogicError, Vector[A]] =
    results.foldLeft[Either[LogicError, Vector[A]]](Right(Vector.empty))((acc, one) => acc.flatMap(done => one.map(done :+ _)))

  /** The library's part of the simp set, `Simp.Base`, by name. */
  private lazy val base: Vector[Kernel.Thm] = baseBuild.get

  private lazy val baseBuild: Once[Vector[Kernel.Thm]] =
    Once(Simp.Base.foldLeft[Either[String, Vector[Kernel.Thm]]](Right(Vector.empty))((acc, name) =>
      acc.flatMap(done => library.named(name).headOption.map(fact => done :+ fact.theorem).toRight(name))))(name =>
      s"the simp set names $name, and the library has no lemma of that name")

  /** Every declaration, in order, each in the scope and with the facts the ones before it left. */
  private def declarations(document: Document.Parsed, start: Scope, held: Held, imported: Imported): Vector[Entry] =
    document.declarations.foldLeft((Vector.empty[Entry], start, held)) {
      case ((done, scope, facts), declaration) =>
        val (entry, nextScope, nextHeld) = declare(scope, facts, imported, declaration)
        val missing = Elaborate.missing(entry, declaration).map(_ -> s"on line ${entry.line}")
        (done :+ entry, nextScope, nextHeld.misses(missing))
    }._1

  /** Every axiom of the pricing library by statement, for printing a price as names. */
  private lazy val axiomNames: Map[Term, String] =
    priced.entries.reverse.filter(_.theorem.hypotheses.isEmpty).map(e => e.theorem.conclusion -> e.name).toMap

  /** The statements of every named fact, where the walk that finds what a proof cites stops. */
  private lazy val named: Set[Term] = priced.entries.map(_.theorem.conclusion).toSet

  /* ------------------------------------------------------------------ declarations */

  /**
   * Why `name` cannot be given to a declaration of this document, if it cannot.
   *
   * A name is a fact once declared, and a fact is looked up in the proof, then the document, then
   * its imports, then the library. A document's theorem named like a library lemma or an imported
   * theorem would therefore hide the other one from every later proof that cites it, and the proof
   * would read as citing the lemma a reader knows while it rested on something else. So the name is
   * refused rather than shadowed.
   */
  private def taken(held: Held, imported: Imported, name: String): Option[(String, String)] =
    if (held.has(name)) Some((s"${held.holder} already declares $name", "give it a name of its own"))
    else
      imported.facts.get(name).map(_.document).orElse(imported.failures.get(name).map(_.document)) match {
        case Some(document) =>
          Some((s"$name is declared in $document, which this document imports", "give it a name of its own"))
        case None =>
          // Every name of the pricing library and not only the searchable one's: a price names the
          // chain's three axioms too. Refusing only `Library.of`'s names let a document call its own
          // theorem `INFINITY`, and a proof citing it was priced `axioms: ... INFINITY ...` beside
          // `from this document: INFINITY`, one name for two facts. The same theorem also made
          // `holdsForAny` false, through a walk that stopped by name; that walk now compares name
          // and sequent (`HoldsForAnySpec`).
          ofTheLibrary(name).map {
            case LibraryName.Lemma(entry) =>
              (s"$name is a lemma of the library (${entry.development})",
                "give it a name of its own: a proof citing the name would otherwise reach this declaration and not the lemma")
            case LibraryName.Axiom(entry) =>
              (s"$name is an axiom of the chain (${entry.development})",
                s"give it a name of its own: every price that rests on the axiom names it $name")
          }
      }

  /**
   * What a name of the library is to a document, read by both refusals that mention one: a
   * declaration taking the name, and a citation that finds nothing under it.
   *
   * One reading and not two, because two readings is the defect this replaced. The declaration was
   * refused against the pricing library and the citation looked up in the searchable one, so a
   * theorem named `INFINITY` was refused as "a lemma of the library" and a proof citing `INFINITY`
   * was then told "the library has no lemma of that name": one report, two contradictory sentences,
   * and an axiom called a lemma.
   *
   * A name the searchable library holds is a lemma, and a proof cites it. A name only the pricing
   * library holds is an axiom: `Reach.library` adds the chain's axioms to `Library.of`'s
   * developments and nothing else, which `RestsOnSpec` asserts by reading every such entry's
   * derivation. A proof does not cite an axiom, since citations resolve in the searchable library;
   * whether they should is a separate decision, and making them citable would also have the price
   * list an axiom among the library facts it cites as well as among its axioms.
   */
  private def ofTheLibrary(name: String): Option[LibraryName] =
    library.named(name).headOption.map(LibraryName.Lemma(_))
      .orElse(priced.named(name).headOption.map(LibraryName.Axiom(_)))

  private def declare(scope: Scope, held: Held, imported: Imported, declaration: Document.Declaration): (Entry, Scope, Held) =
    declaration match {
      case Document.Declaration.Define(line, name, body) if taken(held, imported, name).isDefined =>
        val (reason, next) = taken(held, imported, name).get
        (Entry(name, line, Kind.Definition, Status.Refused, body, Vector(Problem(line, reason, Some(next), None)), None), scope, held)

      case Document.Declaration.Define(line, name, body) =>
        val outcome = for {
          term <- Parser.term(scope.theory, scope.notation, body)
          pair <- LogicError.lift(Kernel.defineConstant(scope.theory, name, term))
          logic <- scope.logic.over(pair._1)
        } yield (pair._2, scope.copy(theory = pair._1, logic = logic))
        outcome match {
          case Right((definition, wider)) =>
            val made = Term.destEq(definition.conclusion).map { case (_, body) => Made.Constant(name, body) }
            (Entry(name, line, Kind.Definition, Status.Defined, wider.show(definition.conclusion), Vector.empty, Some(definition), made = made),
              wider, held.proved(name, definition))
          case Left(error) =>
            (Entry(name, line, Kind.Definition, Status.Refused, body, Vector(problem(scope, line, error, None)), None),
              scope, held.failed(name, line))
        }

      case Document.Declaration.Recursive(line, name, _, _, _) if taken(held, imported, name).isDefined =>
        val (reason, next) = taken(held, imported, name).get
        (Entry(name, line, Kind.Definition, Status.Refused, name, Vector(Problem(line, reason, Some(next), None)), None), scope, held)

      case Document.Declaration.Recursive(line, name, typeText, equations, _) =>
        val written = equations.map(_.text).mkString(" /\\ ")
        Recursive.define(ground, scope.theory, scope.notation, scope.datatypes, name, line, typeText, equations) match {
          case Left(refused) =>
            (Entry(name, line, Kind.Definition, Status.Refused, written, Vector(Problem(refused.line, refused.reason, refused.next, None)), None),
              scope, held.failed(name, line))
          case Right(defined) =>
            val outcome = for {
              logic <- scope.logic.over(defined.theory)
              joined <- defined.equations.tail.foldLeft[Either[LogicError, Kernel.Thm]](Right(defined.equations.head))((acc, e) =>
                acc.flatMap(logic.rules.conjIntro(_, e)))
            } yield (scope.copy(theory = defined.theory, logic = logic), joined)
            outcome match {
              case Left(error) =>
                (Entry(name, line, Kind.Definition, Status.Refused, written, Vector(problem(scope, line, error, None)), None), scope, held.failed(name, line))
              case Right((wider, joined)) =>
                (Entry(name, line, Kind.Definition, Status.Defined, wider.show(joined.conclusion), Vector.empty, Some(joined),
                  simp = Vector(name), made = Some(Made.Recursive(defined.typeName, name, defined.parameters, defined.clauses))),
                  wider, held.proved(name, joined).simplifies(Vector(name)))
            }
        }

      case declared @ Document.Declaration.Datatype(line, name, _, _) =>
        datatype(scope, held, imported, declared) match {
          case Left(problem) =>
            (Entry(name, line, Kind.Datatype, Status.Refused, written(declared), Vector(problem), None), scope, held.failed(name, line))
          case Right(made) =>
            val facts = factOrder(made.specification).flatMap(fact => made.facts.get(fact).map(fact -> _))
            // The freeness of the constructors, which is everything after induction, cases and recursion.
            val simp = facts.map(_._1).drop(3)
            val wider = for (logic <- scope.logic.over(made.theory))
              yield scope.copy(theory = made.theory, notation = made.notation, logic = logic,
                datatypes = scope.datatypes + (made.specification.typeName -> made))
            wider match {
              case Left(error) =>
                (Entry(name, line, Kind.Datatype, Status.Refused, written(declared), Vector(problem(scope, line, error, None)), None),
                  scope, held.failed(name, line))
              case Right(next) =>
                (Entry(name, line, Kind.Datatype, Status.Defined, written(declared), Vector.empty, None, provides = facts, simp = simp,
                  made = Some(Made.Inductive(made.specification))),
                  next, facts.foldLeft(held) { case (acc, (fact, theorem)) => acc.proved(fact, theorem) }.simplifies(simp))
            }
        }

      case Document.Declaration.Opaque(line, name) =>
        if (scope.theory.typeOperators.contains(name))
          (Entry(name, line, Kind.Type, Status.Refused, name,
            Vector(Problem(line, s"$name is already a type of the theory", Some("give the type a name of its own"), None)), None), scope, held)
        else
          opaque(scope, name) match {
            case Right(wider) => (Entry(name, line, Kind.Type, Status.Declared, name, Vector.empty, None, made = Some(Made.Opaque(name))), wider, held)
            case Left(error) => (Entry(name, line, Kind.Type, Status.Refused, name, Vector(problem(scope, line, error, None)), None), scope, held)
          }

      case Document.Declaration.Constant(line, name, typeText) =>
        val outcome = for {
          ty <- Parser.parseType(scope.theory, typeText.trim)
          wider <- declared(scope, name, ty)
        } yield (ty, wider)
        outcome match {
          case Right((ty, wider)) =>
            (Entry(name, line, Kind.Constant, Status.Declared, s"$name : ${Show.show(ty)}", Vector.empty, None, made = Some(Made.Declared(name, ty))), wider, held)
          case Left(error) =>
            (Entry(name, line, Kind.Constant, Status.Refused, s"$name : $typeText", Vector(problem(scope, line, error, None)), None), scope, held)
        }

      case Document.Declaration.Axiom(line, name, claimText) =>
        taken(held, imported, name) match {
          case Some((reason, next)) =>
            (Entry(name, line, Kind.Axiom, Status.Refused, claimText, Vector(Problem(line, reason, Some(next), None)), None), scope, held)
          case None =>
            Parser.proposition(scope.theory, scope.notation, claimText).flatMap(claim => asserted(scope, name, claim)) match {
              case Right((wider, axiom)) =>
                (Entry(name, line, Kind.Axiom, Status.Asserted, wider.show(axiom.conclusion), Vector.empty, Some(axiom),
                  made = Some(Made.Asserted(name, axiom.conclusion))), wider, held.proved(name, axiom))
              case Left(error) =>
                (Entry(name, line, Kind.Axiom, Status.Refused, claimText, Vector(problem(scope, line, error, None)), None), scope, held.failed(name, line))
            }
        }

      case declared @ Document.Declaration.Model(line, _, _, _, _) =>
        val statement = s"a model of ${scope.domain.types.size} types, ${scope.domain.constants.size} constants and ${scope.domain.axioms.size} axioms"
        model(scope, held, imported, declared) match {
          case Left(problems) => (Entry("model", line, Kind.Model, Status.Incomplete, statement, problems, None), scope, held)
          case Right(covered) => (Entry("model", line, Kind.Model, Status.Proved, statement, Vector.empty, None, covers = covered), scope, held)
        }

      case Document.Declaration.Theorem(line, name, claimText, proof, simp) =>
        taken(held, imported, name) match {
          case Some((reason, next)) =>
            (Entry(name, line, Kind.Theorem, Status.Refused, claimText, Vector(Problem(line, reason, Some(next), None)), None),
              scope, held)
          case None =>
          Parser.proposition(scope.theory, scope.notation, claimText) match {
            case Left(error) =>
              (Entry(name, line, Kind.Theorem, Status.Refused, claimText, Vector(problem(scope, line, error, None)), None),
                scope, held.failed(name, line))
            case Right(claim) if simp && simpRefusal(scope, claim).isDefined =>
              (Entry(name, line, Kind.Theorem, Status.Refused, claimText,
                Vector(Problem(line, s"$name cannot be in the simp set: ${simpRefusal(scope, claim).get}",
                  Some("leave `[simp]` off, and name it where it is wanted: `simp [NAME]` is refused for the same reason, and `rewrite` takes an equation"), None)), None),
                scope, held.failed(name, line))
            case Right(claim) =>
              val checked = new Run(scope, held, imported, barred = Set.empty).establish(Context.empty, claim, proof).flatMap { theorem =>
                if (theorem.conclusion != claim)
                  Checked.failed(Problem(line, s"the proof ends with ${scope.show(theorem.conclusion)}, and the claim is ${scope.show(claim)}",
                    None, None))
                else if (theorem.hypotheses.nonEmpty)
                  Checked.failed(Problem(line, s"the proof still rests on ${theorem.hypotheses.map(scope.show).mkString(", ")}",
                    Some("a hypothesis is discharged by the step that assumed it; one left over was never discharged"), None))
                else Elaborate.foreign(scope, theorem).fold(Checked.ok(theorem)) { reason =>
                  Checked.failed(Problem(line, s"the proof $reason", Some(Elaborate.Defect), None))
                }
              }
              checked.value.filter(_ => checked.problems.isEmpty) match {
                case Some(theorem) =>
                  val tagged = if (simp) Vector(name) else Vector.empty
                  (Entry(name, line, Kind.Theorem, Status.Proved, scope.show(claim), Vector.empty, Some(theorem),
                    Some(price(scope, held, imported, theorem, checked.notes)), checked.goals, simp = tagged),
                    scope, held.proved(name, theorem).simplifies(tagged))
                case None =>
                  (Entry(name, line, Kind.Theorem, Status.Incomplete, scope.show(claim), checked.problems, None, None, checked.goals),
                    scope, held.failed(name, line))
              }
          }
        }
    }

  /**
   * A model of the domain checked: every type and constant interpreted by a type and a term that
   * mention nothing of the domain, every axiom read through the interpretation and proved, and no
   * proof resting on an axiom of the domain. The names of the axioms it proved, or every problem.
   *
   * The last condition is the one the rest stands on. An axiom's translation mentions no constant
   * of the domain, and still a proof of it could reach one of the domain's axioms: if those
   * contradict each other, every statement follows from them, the translation included, and a
   * "model" proved that way would certify exactly the inconsistency it exists to exclude. So what
   * each proof rests on is walked, citations included, and a proof reaching an axiom of the domain
   * is refused naming it. What is left is relative consistency: the translations are theorems of
   * the foundation, the chain's definitions and the document's, and the domain's axioms can only
   * prove a falsity if the foundation can.
   */
  private def model(scope: Scope, held: Held, imported: Imported, declared: Document.Declaration.Model): Either[Vector[Problem], Vector[String]] = {
    val domain = scope.domain
    val domainTypes = domain.types.toSet
    val domainConstants = domain.constants.toMap
    val ours = domain.axioms.map(_._2.conclusion).toSet
    def refusal(line: Int, message: String, next: Option[String] = None): Problem = Problem(line, message, next, None)

    def typeNames(ty: Type): Set[String] = ty match {
      case TyApp(name, arguments) => arguments.toSet.flatMap(typeNames) + name
      case _ => Set.empty
    }
    def constantNames(term: Term): Set[String] = term match {
      case Const(name, _) => Set(name)
      case App(fn, argument) => constantNames(fn) ++ constantNames(argument)
      case Abs(_, body) => constantNames(body)
      case _ => Set.empty
    }

    val listed = (declared.types.map(m => ("type", m)) ++ declared.constants.map(m => ("constant", m)))
    val unknown = listed.collect {
      case ("type", m) if !domainTypes.contains(m.name) => refusal(m.line, s"${m.name} is not a type the domain declares", Some("a model interprets the domain's own types"))
      case ("constant", m) if !domainConstants.contains(m.name) => refusal(m.line, s"${m.name} is not a constant the domain declares", Some("a model interprets the domain's own constants"))
    }
    val twice = listed.groupBy(_._2.name).collect { case (name, all) if all.size > 1 => refusal(all(1)._2.line, s"$name is interpreted twice") }
    val missing =
      domain.types.filterNot(t => declared.types.exists(_.name == t)).map(t => s"type $t") ++
        domain.constants.map(_._1).filterNot(c => declared.constants.exists(_.name == c)).map(c => s"constant $c") ++
        domain.axioms.map(_._1).filterNot(a => declared.proofs.exists(_.name == a)).map(a => s"axiom $a")
    val unproved = declared.proofs.filterNot(p => domain.axioms.exists(_._1 == p.name))
      .map(p => refusal(p.line, s"${p.name} is not an axiom of the domain", Some("a model proves the domain's own axioms")))
    val shape = unknown ++ twice ++ unproved ++
      (if (missing.isEmpty) Vector.empty
       else Vector(refusal(declared.at, s"the model leaves out ${missing.mkString(", ")}",
         Some("a model interprets every type and constant of the domain and proves every axiom, or it shows nothing"))))
    // Each stage is asked only when the one before it had nothing to say, in this order: the shape,
    // the types, the constants, the proofs. A stage gathers every problem of its own before failing.
    def gathered[A](items: Vector[Either[Problem, A]]): Either[Vector[Problem], Vector[A]] = {
      val problems = items.collect { case Left(problem) => problem }
      if (problems.nonEmpty) Left(problems) else Right(items.collect { case Right(item) => item })
    }
    val inShape: Either[Vector[Problem], Unit] =
      if (domain.isEmpty)
        Left(Vector(refusal(declared.at, "the document declares no domain, so there is nothing for a model to interpret",
          Some("declare the domain with `type`, `constant` and `axiom` before its model"))))
      else if (shape.nonEmpty) Left(shape)
      else Right(())

    // The types, each a type of the foundation or of the document that is not the domain's.
    def readTypes: Either[Vector[Problem], Map[String, Type]] =
      gathered(declared.types.map { m =>
        Parser.parseType(scope.theory, m.text.trim).left.map(error => refusal(m.line, s"${m.text} is not a type here: ${error.render(scope.show)}"))
          .flatMap(ty =>
            if ((typeNames(ty) & domainTypes).nonEmpty)
              Left(refusal(m.line, s"${m.name} is interpreted by ${Show.show(ty)}, which is a type of the domain itself", Some("interpret it by a type of the foundation or a datatype")))
            else Right(m.name -> ty))
      }).map(_.toMap)

    def interpreted(typeMap: Map[String, Type]): Either[Vector[Problem], Vector[String]] = {
      def through(ty: Type): Type = ty match {
        case TyApp(name, Nil) if typeMap.contains(name) => typeMap(name)
        case TyApp(name, arguments) => TyApp(name, arguments.map(through))
        case other => other
      }

      // The constants, each a term at its declared type read through the types.
      val meanings = gathered(declared.constants.map { m =>
        val wanted = through(domainConstants(m.name))
        Parser.term(scope.theory, scope.notation, m.text, wanted).left.map(error => refusal(m.line, s"${m.name}: ${error.render(scope.show)}"))
          .flatMap(term =>
            val reached = constantNames(term) & domainConstants.keySet
            if (reached.nonEmpty) Left(refusal(m.line, s"${m.name} is interpreted through ${reached.toVector.sorted.mkString(", ")}, which the domain declares", Some("a model says what each constant is without the domain's own vocabulary")))
            else if (Term.freeVariables(term).nonEmpty) Left(refusal(m.line, s"${m.name} is interpreted by a term with free variables: ${Term.freeVariables(term).map(_.name).toVector.sorted.mkString(", ")}"))
            else Right(m.name -> term))
      }).map(_.toMap)

      meanings.flatMap { meaningMap =>
        // A term read through the interpretation, built again by the kernel's own constructors.
        def translate(term: Term, bound: List[FVar]): Either[KernelError, Term] = term match {
          case BVar(index) => Right(bound(index))
          case FVar(name, ty) => Right(Term.variable(name, through(ty)))
          case Const(name, _) if meaningMap.contains(name) => Right(meaningMap(name))
          case Const(name, ty) => scope.theory.constant(name, through(ty))
          case App(fn, argument) => for { f <- translate(fn, bound); a <- translate(argument, bound); applied <- Term.app(f, a) } yield applied
          case Abs(binderType, body) =>
            val variable = Term.variable(s"_model${bound.size}", through(binderType))
            translate(body, variable :: bound).flatMap(Term.abs(variable, _))
        }

        val proved = declared.proofs.map { p =>
          val axiom = domain.axioms.find(_._1 == p.name).get._2.conclusion
          // The translation has a redex wherever a constant interpreted by an abstraction was
          // applied, and the proof is asked for its beta normal form; the theorem handed on is the
          // translation itself, recovered from it by the kernel's own equation.
          val read = for {
            translated <- LogicError.lift(translate(axiom, Nil))
            normal <- Conv.betaNormalise(translated)
            claim <- Term.destEq(normal.conclusion).map(_._2).toRight(NotOfForm("an equation", normal.conclusion))
          } yield (normal, claim)
          read.left.map(error => Vector(refusal(p.line, s"${p.name} cannot be read through the model: ${error.render(scope.show)}")))
            .flatMap { case (normal, claim) =>
              val checked = new Run(scope, held, imported, barred = ours).establish(Context.empty, claim, p.proof)
                .flatMap(theorem => Conv.sym(normal).flatMap(back => LogicError.lift(Kernel.eqMp(back, theorem))).fold(
                  error => Checked.failed(refusal(p.line, s"the proof of ${p.name} cannot be read back as the translation: ${error.render(scope.show)}")),
                  Checked.ok))
              checked.value.filter(_ => checked.problems.isEmpty) match {
                case None => Left(checked.problems)
                case Some(theorem) if theorem.conclusion != Term.destEq(normal.conclusion).get._1 || theorem.hypotheses.nonEmpty =>
                  Left(Vector(refusal(p.line, s"the proof of ${p.name} ends with ${scope.show(theorem.conclusion)}, and the axiom read through the model is ${scope.show(claim)}")))
                case Some(theorem) =>
                  val spent = Derivation.axiomsOf(theorem).filter(ours.contains).toVector.flatMap(domain.axiomNamed).sorted
                  if (spent.nonEmpty)
                    Left(Vector(refusal(p.line, s"the proof of ${p.name} in the model rests on ${spent.mkString(", ")}, an axiom of the domain, and a model proved from the axioms shows nothing about them",
                      Some("prove it from the interpretation alone"))))
                  else Right(p.name)
              }
            }
        }
        val proofProblems = proved.collect { case Left(ps) => ps }.flatten
        if (proofProblems.nonEmpty) Left(proofProblems) else Right(proved.collect { case Right(name) => name })
      }
    }

    inShape.flatMap(_ => readTypes).flatMap(interpreted)
  }

  /** Why a claim cannot be a rule of the simp set, read off its shape before it is proved. */
  private def simpRefusal(scope: Scope, claim: Term): Option[String] =
    LogicError.lift(Kernel.assume(claim)).flatMap(Simp.rules(scope.logic, _)).left.toOption.map(_.render(scope.show))

  /** A datatype as it was written, which is its statement in a report. */
  private def written(declared: Document.Declaration.Datatype): String = {
    val parameters = if (declared.parameters.isEmpty) "" else declared.parameters.mkString("(", ", ", ")")
    s"${declared.name}$parameters = " + declared.constructors.map(c => (c.name +: c.arguments).mkString(" ")).mkString(" | ")
  }

  /**
   * The facts of a datatype in the order a reader looks for them: induction, cases, recursion, then
   * the freeness of the constructors, each one's injectivity and each pair's distinctness. The
   * freeness is what goes in the simp set, and it is everything after the first three.
   */
  private def factOrder(specification: Datatype.Specification): Vector[String] = {
    val constructors = specification.constructors.map(_.name).toVector
    Vector(Datatype.induction(specification.typeName), Datatype.cases(specification.typeName), Datatype.recursion(specification.typeName)) ++
      constructors.map(Datatype.injective) ++
      constructors.combinations(2).map(pair => Datatype.distinct(pair(0), pair(1)))
  }

  /**
   * A datatype declared: its constructors' argument types read, an argument of the type itself
   * recognised by its name, and the type built by `Datatype`, refused naming the name a fact of it
   * would take when another declaration has that name.
   */
  private def datatype(scope: Scope, held: Held, imported: Imported, declared: Document.Declaration.Datatype): Either[Problem, Datatype] = {
    val line = declared.line
    val itself = if (declared.parameters.isEmpty) declared.name else s"${declared.name}(${declared.parameters.mkString(",")})"
    def argument(text: String): Either[Problem, Datatype.Argument] =
      if (text.filterNot(_.isWhitespace) == itself) Right(Datatype.Argument.Recursive)
      else if (text.filterNot(_.isWhitespace).takeWhile(c => c != '(') == declared.name)
        Left(Problem(line, s"$text is the type being declared at other parameters, and a datatype here recurses only at its own: $itself",
          Some("nested and mutual recursion are not built here"), None))
      else {
        val bare = if (text.startsWith("(") && text.endsWith(")")) text.drop(1).dropRight(1) else text
        Parser.parseType(scope.theory, bare).map(Datatype.Argument.Of(_)).left.map(error =>
          Problem(line, s"$text is not a type here: ${error.render(scope.show)}", None, None))
      }
    val specification = for {
      constructors <- declared.constructors.foldLeft[Either[Problem, List[Datatype.Constructor]]](Right(Nil)) { (acc, c) =>
        acc.flatMap(done => c.arguments.foldLeft[Either[Problem, List[Datatype.Argument]]](Right(Nil))((args, text) =>
          args.flatMap(read => argument(text).map(read :+ _))).map(arguments => done :+ Datatype.Constructor(c.name, arguments)))
      }
    } yield Datatype.Specification(declared.name, constructors)
    for {
      spec <- specification
      _ <- factOrder(spec).flatMap(fact => taken(held, imported, fact).map(fact -> _)).headOption match {
        case Some((fact, (reason, next))) => Left(Problem(line, s"the datatype ${declared.name} names a fact $fact, and $reason", Some(next), None))
        case None => Right(())
      }
      _ <- if (scope.theory.typeOperators.contains(declared.name))
          Left(Problem(line, s"${declared.name} is already a type of the theory", Some("give the datatype a name of its own"), None))
        else Right(())
      made <- Datatype.define(ground, scope.theory, scope.notation, spec).left.map(error => problem(scope, line, error, None))
    } yield made
  }

  /**
   * What a proved theorem asks a reader to believe, and what it was built from.
   *
   * Three readings of one derivation, kept apart because they answer different questions.
   * `axioms` is every axiom the derivation reaches, walking all the way down, which is what the
   * theorem is believed on. `facts` is the library lemmas the proof cites, the walk stopping at each
   * named fact, which is what a person checking the proof reads it against: the transitive closure
   * would list the construction of `num` under every lemma about addition. `document` is this
   * document's own theorems it cites, which no library holds, and `imported` is the theorems of
   * the documents it imports that it cites, each written `DOCUMENT.NAME`.
   */
  private def price(scope: Scope, held: Held, imported: Imported, theorem: Kernel.Thm, notes: Vector[String]): Price = {
    // The document's facts and the imported ones are citations, and the walk stops at them: what
    // they were proved from is in their own price, not this one's. They are told apart by the name
    // the citation carries and not by their statement, because two of them can state one thing.
    val boundary = held.facts.values.map(_.conclusion).toSet ++ imported.facts.values.map(_.theorem.conclusion)
    val cited = Derivation.cited(theorem)
    val (ofTheDomain, foundational) = Derivation.axiomsOf(theorem).toVector.partition(a => scope.domain.axiomNamed(a).isDefined)
    // The definitions this document and its imports made: the theory's, less the chain's. Every
    // citation is entered but the library's, which was proved before any document and cannot reach
    // one of their definitions (`docs/adr/0093`). Entering only this document's facts and its direct
    // imports' was the first draft, and it was wrong in the one direction that matters: a fact an
    // import proved from an import of its own would not be entered, the definition it opened would
    // not be seen, and the price would say "holds for any" of a theorem that used it.
    val defined = scope.theory.definitions.keySet -- chainDefinitions
    val stated = (theorem.conclusion :: theorem.hypotheses).iterator.flatMap(Derivation.constantsIn).collect {
      case constant: Const if defined.contains(constant.name) => constant.name
    }.toSet
    val opened =
      if (stated.isEmpty) Set.empty[String]
      else Derivation.definitionsOpened(theorem, citation => !libraryCitations.contains(citation))
    Price(
      axioms = foundational.map(a => axiomNames.getOrElse(a, scope.show(a))).distinct.sorted,
      domain = ofTheDomain.flatMap(scope.domain.axiomNamed).distinct.sorted,
      facts = priced.restingOn(theorem, named ++ boundary).map(_.name).distinct.sorted,
      document = held.facts.keys.filter(cited.contains).toVector.sorted,
      inferences = Derivation.size(theorem),
      notes = notes.distinct,
      imported = imported.facts.collect { case (name, fact) if cited.contains(name) => s"${fact.document}.$name" }.toVector.sorted,
      holdsForAny = (stated -- opened).toVector.sorted
    )
  }

  /**
   * The library's citations, the ones a walk for a document's definitions stops at, compared as a
   * citation is: by name and by sequent (`Kernel.Thm` is equal by sequent). Not by the name alone,
   * since a notebook session's fact may carry a library lemma's name and say something else
   * (`Derivation.definitionsOpened`). A citation equal to one of these states a sequent the library
   * proves without any definition a document made, so stopping there loses nothing the walk is for.
   */
  private lazy val libraryCitations: Set[Derivation.Citation] =
    priced.entries.iterator.map(_.theorem.derivation).collect { case citation: Derivation.Citation => citation }.toSet

  /** The chain's own definitions, which no document made and no price reports as one it could. */
  private lazy val chainDefinitions: Set[String] = chain.widest.theory.definitions.keySet

  /* ------------------------------------------------------------------ one proof */

  /**
   * The checking of one declaration's proof. Every method is a function of its arguments.
   *
   * `barred` is the axioms of the theory the proof may not rest on, so that a goal of it is not
   * answered as though it could: none for a theorem, and in a `model` block the domain's, which
   * [[model]] refuses a proof for reaching.
   */
  private final class Run(scope: Scope, held: Held, imported: Imported, barred: Set[Term]) {

    private def rules: Rules = scope.logic.rules
    private def logic: Logic = scope.logic

    private def at(line: Int, context: Context, goal: Term, message: String, next: Option[String] = None): Problem =
      Problem(line, message, next, Some(context.render(scope, goal)))

    private def refuse(line: Int, context: Context, goal: Term, message: String, next: Option[String] = None): Checked[Nothing] =
      Checked.failed(at(line, context, goal, message, next))

    /** A logic step's result, or its refusal with the goal it was taken at. */
    private def attempt[A](line: Int, context: Context, goal: Term)(result: Either[LogicError, A]): Checked[A] =
      result.fold(error => Checked.failed(problem(scope, line, error, Some(context.render(scope, goal)))), Checked.ok)

    /** A claim read with the proof's fixed variables at the types they were fixed at. */
    private def read(line: Int, context: Context, goal: Term, text: String, expected: Option[Type]): Checked[Term] =
      attempt(line, context, goal)(Parser.term(scope.theory, scope.notation, text, expected, context.types))

    /**
     * Whether a goal that did not settle is false, asked of `Refutation` with the proof's facts as
     * premises and the goal as the conclusion, and answered under the axioms the goal may rest on.
     *
     * **The axioms count because the goal was to follow from them.** Until 2026-12-24 only the
     * proof's facts did, and `F` was called false in a document whose axioms contradict each other,
     * where it is a consequence: the point shown was one the axioms do not hold at. All of them
     * count and none is chosen for bearing on the goal, since a contradictory set proves every goal,
     * the ones it shares no name with included. A theorem the step names is not a premise: it holds
     * wherever the axioms do, and one quantified over the reals has no value in the model, so taking
     * it would silence the answer on every false goal somebody tried to prove from a true lemma.
     *
     * **An axiom is read once, and none is a premise of the search.** It has no free variable, so its
     * value is one and no point changes it. One that holds constrains nothing, and an equation
     * between reals among the premises would make `Refutation` decline a question it could answer.
     * One that is false leaves every goal following from it, so that is the answer and no point is
     * weighed. Until 2026-12-25 a false one was a premise of the search, and where the question was
     * sampled and not decided, for a type variable or a fact that is not linear, the sampler took
     * `10^20 + 1 = 10^20` as true, both sides being one `Double`, and called the goal false under it.
     * One with no value leaves the question unasked: the point found may be one where it fails.
     *
     * A decision about the facts and the goal alone comes before either, that the facts cannot all
     * hold or that no point refutes the goal: no axiom undoes it, and it says more of the goal than an
     * axiom does. A false axiom comes before one with no value, which cannot make it hold.
     *
     * What it costs is said in `docs/language.md`: the model gives no value to a constant a document
     * declares, so no goal below an axiom about one is called false.
     *
     * A goal or a premise naming a declaration that was refused is not asked about, whatever the
     * axioms are. The parser reads the name as a variable, and what a point would refute is a claim
     * nobody wrote.
     *
     * The answer is attached to the refusal and never replaces it: the method refused either way,
     * and what this adds is which situation the refusal is in. Only a found or a solved point says
     * the goal is false; a goal that survived the points where its facts held is evidence and not a
     * decision, and a goal no point could be asked about is neither, nor is one whose facts failed at
     * every point that answered. That is `docs/adr/0005`, with `docs/adr/0077` for the last, and it
     * is the reason the kind is carried as a field rather than folded into a sentence.
     */
    private def refute(context: Context, goal: Term): Refuted = {
      // A conjunction is two facts, and is handed over as two: `Refutation` reads a premise set, and
      // `x < 0 /\ 0 < x` as one premise is an atom it samples rather than two constraints it can
      // see are contradictory.
      def split(term: Term): Vector[Term] = logic.destConj(term) match {
        case Some((left, right)) => split(left) ++ split(right)
        case None => Vector(term)
      }
      val facts = context.facts.map(_._2.conclusion).filter(Term.isProposition).flatMap(split).distinct
      val misread = (goal +: facts).flatMap(Term.freeVariables).distinct.filterNot(context.fixed.contains)
        .map(_.name).distinct.flatMap(name => held.missing.get(name).map(name -> _))
      if (misread.nonEmpty) Refuted(Refuted.NeverAsked, Remedy.misread(misread))
      else {
        val outcome = refutation.counterexample(facts, goal)
        outcome match {
          case _: Refutation.Contradictory | _: Refutation.NoCounterexample => Refuted(Refuted.kind(outcome), Remedy.of(outcome))
          case _ if failing.nonEmpty => Refuted(Refuted.Contradictory, Remedy.failing(failing))
          case _ if unvalued.nonEmpty => Refuted(Refuted.NeverAsked, Remedy.unvalued(unvalued))
          case _ => Refuted(Refuted.kind(outcome), Remedy.of(outcome))
        }
      }
    }

    /**
     * What a goal here may rest on beyond the chain, each with the value the model gives it: the
     * axioms of the document and of its imports, and in a notebook what the session assumed, without
     * the ones this proof is barred from. Read off the theory and not off `scope.domain`, which a
     * session does not fill.
     */
    private lazy val believed: Vector[(Term, Option[Boolean])] =
      scope.theory.axioms.toVector.filterNot(chain.widest.theory.axioms.contains).filterNot(barred.contains)
        .map(axiom => axiom -> refutation.truth(axiom))

    /** An axiom by the name it was declared or assumed under, or as it reads where nothing here names it. */
    private def axiomName(axiom: Term): String =
      scope.domain.axiomNamed(axiom)
        .orElse(held.facts.collectFirst { case (known, theorem) if theorem.conclusion == axiom => known })
        .getOrElse(scope.show(axiom))

    /** The axioms the model says are false, by name: every goal follows from one, so no point refutes any. */
    private lazy val failing: Vector[String] = believed.collect { case (axiom, Some(false)) => axiomName(axiom) }

    /** The axioms the model has no value for, by name, each with the constants in it the chain does not have. */
    private lazy val unvalued: Vector[(String, Vector[String])] =
      believed.collect { case (axiom, None) =>
        val constants = Derivation.constantsIn(axiom).collect {
          case constant: Const if !chain.widest.theory.constants.contains(constant.name) => constant.name
        }
        axiomName(axiom) -> constants.toVector.sorted
      }

    /** A fact by name: the proof's own, the document's, its imports', then the library's. */
    private def lookup(line: Int, context: Context, goal: Term, name: String): Either[Problem, Kernel.Thm] =
      context.facts.reverseIterator.collectFirst { case (known, theorem) if known == name => theorem }
        .orElse(held.facts.get(name))
        .orElse(imported.facts.get(name).map(_.theorem))
        .orElse(library.named(name).headOption.map(_.theorem)) match {
        case Some(theorem) => Right(theorem)
        case None =>
          val failed = imported.failures.get(name)
          held.failures.get(name).map(declared => s"on line $declared")
            .orElse(failed.map(failure => s"in ${failure.document} on line ${failure.line}")) match {
            case Some(where) if !held.failures.contains(name) && failed.exists(_.leftOut) =>
              Left(at(line, context, goal, s"$name is declared $where, and that document could not be imported here, so it is not a fact",
                Some("see what is said of the import: a document goes in whole or not at all")))
            case Some(where) =>
              Left(at(line, context, goal, s"$name is declared $where and its proof did not check, so it is not a fact",
                Some(s"repair $name first; a later proof cannot rest on one that failed")))
            case None =>
              ofTheLibrary(name) match {
                case Some(LibraryName.Axiom(entry)) =>
                  Left(at(line, context, goal,
                    s"$name is an axiom of the chain (${entry.development}), and a proof does not cite an axiom",
                    Some("cite a lemma proved from it: `find` searches the library by name and by shape, and a price names the axioms it rests on")))
                case _ =>
                  val local = context.facts.map(_._1).distinct
                  val here = if (local.isEmpty) "this proof holds no fact of its own" else s"this proof holds ${local.mkString(", ")}"
                  Left(at(line, context, goal,
                    s"no fact named $name: $here, this document declares none of that name" +
                      (if (imported.documents.isEmpty) "" else s", nor does any document it imports (${imported.documents.mkString(", ")})") +
                      ", and the library has no lemma of that name",
                    Some("`find` searches the library by name and by shape")))
              }
          }
      }

    private def fact(line: Int, context: Context, goal: Term, name: String): Checked[Kernel.Thm] =
      lookup(line, context, goal, name).fold(Checked.failed, Checked.ok)

    /**
     * A fact as written: the name looked up, then each argument applied to it in turn.
     *
     * An argument is a term where the theorem is a universal at that point, and a fact discharging
     * its first premise otherwise. A word is read as a fact under a universal only where it names a
     * fact and no fixed variable, so `L x` with `x` fixed is always the instance at `x`; a term in
     * parentheses is always a term. `docs/adr/0084` is the decision.
     */
    private def resolve(line: Int, context: Context, goal: Term, written: Document.Fact): Either[Problem, Kernel.Thm] =
      lookup(line, context, goal, written.name).flatMap { start =>
        written.arguments.foldLeft[Either[Problem, Kernel.Thm]](Right(start)) { (acc, argument) =>
          acc.flatMap(applying(line, context, goal, written, _, argument))
        }
      }

    private def resolved(line: Int, context: Context, goal: Term, written: Document.Fact): Checked[Kernel.Thm] =
      resolve(line, context, goal, written).fold(Checked.failed, Checked.ok)

    private def applying(
      line: Int,
      context: Context,
      goal: Term,
      written: Document.Fact,
      theorem: Kernel.Thm,
      argument: Document.Argument
    ): Either[Problem, Kernel.Thm] = {
      def fromLogic[A](result: Either[LogicError, A]): Either[Problem, A] =
        result.left.map(error =>
          at(line, context, goal, s"in `${written.text}`, at ${argument.text}: ${error.render(scope.show)}", Some(Remedy.of(scope, error).message)))
      val domain = logic.destForallPredicate(theorem.conclusion).flatMap(p => Type.destFun(Term.typeOf(p)).map(_._1))
      def asTerm(text: String): Either[Problem, Kernel.Thm] =
        domain match {
          case None =>
            Left(at(line, context, goal,
              s"in `${written.text}`, ${argument.text} is a term and ${scope.show(theorem.conclusion)} has no quantifier left to take it",
              Some("a fact discharging a premise is named, not written in parentheses")))
          case Some(ty) =>
            for {
              term <- fromLogic(Parser.term(scope.theory, scope.notation, text, Some(ty), context.types))
              specialised <- fromLogic(rules.spec(term, theorem))
            } yield specialised
        }
      def asFact(name: String): Either[Problem, Kernel.Thm] =
        lookup(line, context, goal, name).flatMap(premise => fromLogic(rules.matchMp(theorem, premise)))
      argument match {
        case Document.Argument.Written(text) => asTerm(text)
        case Document.Argument.Word(word) =>
          val variable = context.fixed.exists(_.name == word)
          val named = !variable && lookup(line, context, goal, word).isRight
          if (domain.isDefined && !named) asTerm(word) else asFact(word)
      }
    }

    /** The equations a fact states, turned to be read right to left where `<-` asked for it. */
    private def equationsOf(line: Int, context: Context, goal: Term, written: Document.Rewriting): Either[Problem, Vector[Kernel.Thm]] =
      for {
        theorem <- resolve(line, context, goal, written.fact)
        equations <- Simp.equations(logic, theorem).left.map(error => problem(scope, line, error, Some(context.render(scope, goal))))
        turned <-
          if (!written.reversed) Right(equations)
          else sequenceLogic(equations.map(reverse)).left.map(error =>
            at(line, context, goal, s"`${written.text}`: ${error.render(scope.show)}", Some(Remedy.of(scope, error).message)))
      } yield turned

    /** `|- !x. l = r` as `|- !x. r = l`, the quantifiers opened at fresh variables and put back. */
    private def reverse(equation: Kernel.Thm): Either[LogicError, Kernel.Thm] = {
      val avoid = (equation.conclusion +: equation.hypotheses).flatMap(Term.freeVariables).toSet
      for {
        stripped <- Logic.stripForall(equation.conclusion)
        fresh = stripped._1.foldLeft(Vector.empty[FVar])((chosen, v) => chosen :+ Conv.freshVariable(v.name, v.ty, avoid ++ chosen))
        opened <- rules.specPrefix(equation, fresh.toList)
        turned <- Conv.sym(opened)
        closed <- rules.genAll(turned, fresh.toList)
      } yield closed
    }

    private def allEquations(line: Int, context: Context, goal: Term, written: Vector[Document.Rewriting]): Either[Problem, Vector[Kernel.Thm]] =
      written.foldLeft[Either[Problem, Vector[Kernel.Thm]]](Right(Vector.empty))((acc, w) =>
        acc.flatMap(done => equationsOf(line, context, goal, w).map(done ++ _)))

    /** `goal` by `proof`, in `context`. */
    def establish(context: Context, goal: Term, proof: Justification): Checked[Kernel.Thm] =
      proof match {
        case Justification.By(line, method) => seen(line, context, goal)(settle(line, context, goal, method))
        case Justification.Block(line, steps, closed) => seen(line, context, goal)(run(context, goal, steps.toList, closed))
      }

    /**
     * `body`, with the goal it was given recorded at `line`, before anything `body` records.
     *
     * The goals are what an editor shows at a line of a proof that checked as well as one that did
     * not. A line can be recorded more than once, by `fix m n` opening one name at a time and by a
     * one-line `have` whose `by` is on it, and the first record is the goal the line was given.
     */
    private def seen[A](line: Int, context: Context, goal: Term)(body: => Checked[A]): Checked[A] = {
      val result = body
      result.copy(goals = Goal(line, context.render(scope, goal)) +: result.goals)
    }

    /* -------------------------------------------------------------- steps */

    /** The steps of one block, applied to `goal` in order, ending with one that closes it. */
    private def run(context: Context, goal: Term, steps: List[Step], end: Int): Checked[Kernel.Thm] =
      steps match {
        case Nil => step(context, goal, steps, end)
        case first :: _ => seen(first.line, context, goal)(step(context, goal, steps, end))
      }

    private def step(context: Context, goal: Term, steps: List[Step], end: Int): Checked[Kernel.Thm] =
      steps match {
        case Nil =>
          Checked.failed(at(end, context, goal, "the block ends with the goal still open",
            Some("close it with `by METHOD`, `show CLAIM by METHOD` or a step that splits it"))
            .copy(refuted = Some(refute(context, goal))))

        case Step.Fix(line, names) :: rest =>
          names.toList match {
            case Nil => run(context, goal, rest, end)
            case name :: more =>
              for {
                opened <- open(line, context, goal, name, "fix")
                inner <- run(context.fix(opened._1), opened._2, Step.Fix(line, more.toVector) :: rest, end)
                general <- attempt(line, context, goal)(rules.gen(opened._1, inner))
              } yield general
          }

        case Step.Assume(line, names) :: rest =>
          names.toList match {
            case Nil => run(context, goal, rest, end)
            case name :: more =>
              // A negation `~A` is assumed as `A`, leaving falsity to prove: it is `A ==> F` by the
              // definition of `~`, and `Rules.notIntro` is the step back.
              (logic.destImp(goal), logic.destNot(goal)) match {
                case (Some((antecedent, consequent)), _) =>
                  for {
                    assumed <- attempt(line, context, goal)(LogicError.lift(Kernel.assume(antecedent)))
                    inner <- run(context.know(name, assumed), consequent, Step.Assume(line, more.toVector) :: rest, end)
                    discharged <- attempt(line, context, goal)(rules.disch(antecedent, inner))
                  } yield discharged
                case (None, Some(denied)) =>
                  for {
                    assumed <- attempt(line, context, goal)(LogicError.lift(Kernel.assume(denied)))
                    inner <- run(context.know(name, assumed), logic.falsity, Step.Assume(line, more.toVector) :: rest, end)
                    negated <- attempt(line, context, goal)(rules.notIntro(denied, inner))
                  } yield negated
                case (None, None) => refuse(line, context, goal, s"`assume $name` wants a goal of the form A ==> B, or ~A")
              }
          }

        case Step.Have(line, name, text, proof) :: rest =>
          read(line, context, goal, text, Some(Type.Bool)).flatMap { claim =>
            val proved = establish(context, claim, proof)
            proved.value match {
              case Some(theorem) => proved.andThen(run(context.know(name, theorem), goal, rest, end))
              case None =>
                // A failed `have` still puts its claim in the context, as an assumption, so the steps
                // after it are checked against the fact they were written to use and their own
                // problems are reported. What they build rests on the assumption and is discarded:
                // returned, every step above this one would fail on that hypothesis with a message
                // about the wrong thing, as `gen` did before this was written so.
                Kernel.assume(claim) match {
                  case Right(placeholder) => proved.andThen(run(context.know(name, placeholder), goal, rest, end)).discard
                  case Left(_) => proved
                }
            }
          }

        case Step.Show(line, claim, proof) :: rest =>
          unreachable(line, rest).andThen(claim match {
            case None => establish(context, goal, proof)
            case Some(text) =>
              read(line, context, goal, text, Some(Type.Bool)).flatMap { written =>
                if (written != goal) refuse(line, context, goal, s"`show` names ${scope.show(written)}, and the goal is ${scope.show(goal)}")
                else establish(context, goal, proof)
              }
          })

        case Step.Obtain(line, variables, hypothesis, from) :: rest =>
          resolved(line, context, goal, from).flatMap(existential => obtaining(line, context, goal, existential, from.text, variables.toList, hypothesis, rest, end))

        case Step.Cases(line, name, text, branches) :: rest =>
          unreachable(line, rest).andThen(for {
            claim <- read(line, context, goal, text, Some(Type.Bool))
            negation <- attempt(line, context, goal)(logic.mkNot(claim))
            grouped <- labelled(line, context, goal, branches, Vector("pos", "neg"))
            proved <- Checked.all(Vector(branch(context, goal, grouped(0), Some(name -> claim)), branch(context, goal, grouped(1), Some(name -> negation))))
            split <- attempt(line, context, goal)(chain.classical.cases(claim, proved(0), proved(1)))
          } yield split)

        case Step.CasesFrom(line, name, from, branches) :: rest =>
          unreachable(line, rest).andThen(for {
            disjunction <- resolved(line, context, goal, from)
            sides <- logic.destDisj(disjunction.conclusion) match {
              case Some(found) => Checked.ok(found)
              case None =>
                refuse(line, context, goal, s"`cases $name from ${from.text}` wants ${from.text} to be a disjunction A \\/ B, and it is ${scope.show(disjunction.conclusion)}",
                  Some("a case split on a proposition is `cases NAME : CLAIM`, which needs no fact"))
            }
            grouped <- labelled(line, context, goal, branches, Vector("left", "right"))
            proved <- Checked.all(Vector(branch(context, goal, grouped(0), Some(name -> sides._1)), branch(context, goal, grouped(1), Some(name -> sides._2))))
            split <- attempt(line, context, goal)(rules.disjElim(disjunction, proved(0), proved(1)))
          } yield split)

        case Step.Induction(line, name, using, branches) :: rest =>
          unreachable(line, rest).andThen(induction(line, context, goal, name, using, branches))

        case Step.Split(line, branches) :: rest =>
          unreachable(line, rest).andThen(logic.destConj(goal) match {
            case None => refuse(line, context, goal, "`split` wants a goal of the form A /\\ B")
            case Some((left, right)) =>
              for {
                grouped <- labelled(line, context, goal, branches, Vector("left", "right"))
                proved <- Checked.all(Vector(branch(context, left, grouped(0), None), branch(context, right, grouped(1), None)))
                both <- attempt(line, context, goal)(rules.conjIntro(proved(0), proved(1)))
              } yield both
          })

        case Step.Choose(line, isLeft) :: rest =>
          logic.destDisj(goal) match {
            case None => refuse(line, context, goal, s"`${if (isLeft) "left" else "right"}` wants a goal of the form A \\/ B")
            case Some((left, right)) =>
              if (isLeft) run(context, left, rest, end).flatMap(t => attempt(line, context, goal)(rules.disjIntro1(right, t)))
              else run(context, right, rest, end).flatMap(t => attempt(line, context, goal)(rules.disjIntro2(left, t)))
          }

        case Step.Witness(line, text) :: rest =>
          logic.destExistsPredicate(goal).flatMap(p => Type.destFun(Term.typeOf(p)).map(f => (p, f._1))) match {
            case None => refuse(line, context, goal, "`witness` wants a goal of the form ?x. P x")
            case Some((predicate, domain)) =>
              for {
                witness <- read(line, context, goal, text, Some(domain))
                body <- reduce(line, context, goal, predicate, witness)
                inner <- run(context, body, rest, end)
                introduced <- attempt(line, context, goal)(rules.existsIntro(predicate, witness, inner))
              } yield introduced
          }

        case Step.Rewrite(line, written, None) :: rest =>
          for {
            equations <- allEquations(line, context, goal, written).fold(Checked.failed, Checked.ok)
            moved <- rewritten(line, context, goal, written, equations)
            result <-
              if (closes(moved._2)) unreachable(line, rest).andThen(closeBy(line, context, goal, moved._1, moved._2))
              else run(context, moved._2, rest, end).flatMap(inner => carry(line, context, goal, moved._1, inner))
          } yield result

        // A fact of the proof rewritten in place: the new one replaces it under the same name, and
        // rests on what the old one and the equations rested on.
        case Step.Rewrite(line, written, Some(target)) :: rest =>
          context.facts.reverseIterator.collectFirst { case (known, theorem) if known == target => theorem } match {
            case None =>
              refuse(line, context, goal, s"`rewrite ... at $target` rewrites a fact of this proof, and it holds none named $target",
                Some("a lemma is rewritten by stating its instance with `have`; `at` names a hypothesis or a `have`"))
            case Some(old) =>
              for {
                equations <- allEquations(line, context, goal, written).fold(Checked.failed, Checked.ok)
                moved <- rewriting(written, equations, old.conclusion)
                  .fold({ case (message, next) => refuse(line, context, goal, s"at $target: $message", next) }, Checked.ok)
                replaced <- attempt(line, context, goal)(LogicError.lift(Kernel.eqMp(moved._1, old)))
                result <- run(context.replace(target, replaced), goal, rest, end)
              } yield result
          }

        case Step.Simp(line, written) :: rest =>
          for {
            rules <- simpSet(line, context, goal, written)
            moved <- simplified(line, context, goal, written, rules)
            result <-
              if (closes(moved._2)) unreachable(line, rest).andThen(closeBy(line, context, goal, moved._1, moved._2))
              else run(context, moved._2, rest, end).flatMap(inner => carry(line, context, goal, moved._1, inner))
          } yield result

        case Step.Apply(line, written, branches) :: rest =>
          for {
            lemma <- resolved(line, context, goal, written)
            application <- attempt(line, context, goal)(Apply.to(logic, lemma, goal))
            result <- applied(line, context, goal, written.text, application, branches, rest, end)
          } yield result

        case Step.Calc(line, links) :: rest =>
          unreachable(line, rest).andThen(calc(line, context, goal, links))
      }

    /**
     * `obtain x y h from F`: one existential of `F` opened per variable, outermost first, the last
     * body assumed as `h`, and each eliminated again on the way out.
     */
    private def obtaining(
      line: Int,
      context: Context,
      goal: Term,
      existential: Kernel.Thm,
      written: String,
      variables: List[String],
      hypothesis: String,
      rest: List[Step],
      end: Int
    ): Checked[Kernel.Thm] =
      variables match {
        // What is left is the body opened at every variable, assumed one level up.
        case Nil => run(context.know(hypothesis, existential), goal, rest, end)
        case name :: more =>
          for {
            predicate <- logic.destExistsPredicate(existential.conclusion).fold(
              refuse(line, context, goal,
                s"`obtain` opens one existential per variable named, and what is left of $written at $name is ${scope.show(existential.conclusion)}, which is not an existential",
                Some("name one variable for each `?` in front of the fact")))(Checked.ok)
            opened <- instantiate(line, context, goal, predicate, name)
            assumed <- attempt(line, context, goal)(LogicError.lift(Kernel.assume(opened._2)))
            inner <- obtaining(line, context.fix(opened._1), goal, assumed, written, more, hypothesis, rest, end)
            eliminated <- attempt(line, context, goal)(rules.existsElim(existential, opened._1, inner))
          } yield eliminated
      }

    /** A step that closes the goal followed by more steps: they are reported, never silently dropped. */
    private def unreachable(line: Int, rest: List[Step]): Checked[Unit] =
      rest.headOption match {
        case Some(next) =>
          Checked.warned(Problem(next.line, s"the goal is closed on line $line, so this step and the ones after it have nothing to prove", None, None))
        case None => Checked.ok(())
      }

    /** `!x. P` opened at a fixed variable of the name written. */
    private def open(line: Int, context: Context, goal: Term, name: String, step: String): Checked[(FVar, Term)] =
      logic.destForallPredicate(goal) match {
        case None => refuse(line, context, goal, s"`$step $name` wants a goal of the form !x. P x")
        case Some(predicate) => instantiate(line, context, goal, predicate, name)
      }

    /** A predicate applied to a new variable of the name written, and reduced. */
    private def instantiate(line: Int, context: Context, goal: Term, predicate: Term, name: String): Checked[(FVar, Term)] =
      Type.destFun(Term.typeOf(predicate)) match {
        case None => refuse(line, context, goal, s"${scope.show(predicate)} is not a predicate")
        case Some((domain, _)) =>
          if (scope.theory.constants.contains(name))
            refuse(line, context, goal, s"$name is a constant of the theory, so it cannot also name a variable here")
          else if (context.fixed.exists(_.name == name) || context.mentions(name) || Term.freeVariables(goal).exists(_.name == name))
            refuse(line, context, goal, s"$name already names something in this proof", Some("choose a name the proof has not used"))
          else {
            val variable = Term.variable(name, domain)
            reduce(line, context, goal, predicate, variable).map(body => (variable, body))
          }
      }

    private def reduce(line: Int, context: Context, goal: Term, predicate: Term, argument: Term): Checked[Term] =
      attempt(line, context, goal) {
        for {
          applied <- LogicError.lift(Term.app(predicate, argument))
          reduced <- Term.betaReduce(applied).toRight(NotOfForm("a redex", applied))
        } yield reduced
      }

    /** Branches matched to the labels a step produces, in that order, each exactly once. */
    private def labelled(
      line: Int,
      context: Context,
      goal: Term,
      branches: Vector[Document.Branch],
      labels: Vector[String]
    ): Checked[Vector[Document.Branch]] = {
      val numbered = labels.indices.map(i => (i + 1).toString)
      def index(branch: Document.Branch): Int = {
        val found = labels.indexOf(branch.label)
        if (found >= 0) found else numbered.indexOf(branch.label)
      }
      val unknown = branches.filter(index(_) < 0)
      val positions = branches.map(index)
      val repeated = positions.diff(positions.distinct).distinct
      val missing = labels.indices.filterNot(positions.contains)
      val expected = labels.zip(numbered).map { case (l, n) => if (l == n) l else s"$l (or $n)" }.mkString(", ")
      if (unknown.nonEmpty)
        refuse(unknown.head.line, context, goal, s"no case `${unknown.head.label}` here; the cases are $expected")
      else if (repeated.nonEmpty)
        refuse(line, context, goal, s"the case `${labels(repeated.head)}` is written twice")
      else if (missing.nonEmpty)
        refuse(line, context, goal, s"the case `${labels(missing.head)}` is missing; the cases are $expected")
      else Checked.ok(labels.indices.map(i => branches(positions.indexOf(i))).toVector)
    }

    /**
     * One branch: its header names introduced, an optional hypothesis the step supplies, then its steps.
     *
     * The names in `case succ m ih:` are read against the branch's goal one at a time: a universal is
     * opened at the name, an implication is assumed under it. So the header says what the branch
     * calls the things its case binds, which is what Lean's `| succ m ih =>` says, and a header with
     * more names than the case binds is refused rather than ignored.
     */
    private def branch(context: Context, goal: Term, branch: Document.Branch, hypothesis: Option[(String, Term)]): Checked[Kernel.Thm] =
      hypothesis match {
        case Some((name, claim)) =>
          attempt(branch.line, context, goal)(LogicError.lift(Kernel.assume(claim)))
            .flatMap(assumed => introduce(branch, context.know(name, assumed), goal, branch.names.toList))
        case None => introduce(branch, context, goal, branch.names.toList)
      }

    private def introduce(branch: Document.Branch, context: Context, goal: Term, names: List[String]): Checked[Kernel.Thm] =
      names match {
        case Nil =>
          seen(branch.line, context, goal)(run(context, goal, branch.steps.toList, branch.steps.lastOption.map(_.line).getOrElse(branch.line)))
        case name :: more =>
          if (logic.destForallPredicate(goal).isDefined)
            for {
              opened <- open(branch.line, context, goal, name, s"case ${branch.label}")
              inner <- introduce(branch, context.fix(opened._1), opened._2, more)
              general <- attempt(branch.line, context, goal)(rules.gen(opened._1, inner))
            } yield general
          else
            logic.destImp(goal) match {
              case Some((antecedent, consequent)) =>
                for {
                  assumed <- attempt(branch.line, context, goal)(LogicError.lift(Kernel.assume(antecedent)))
                  inner <- introduce(branch, context.know(name, assumed), consequent, more)
                  discharged <- attempt(branch.line, context, goal)(rules.disch(antecedent, inner))
                } yield discharged
              case None =>
                refuse(branch.line, context, goal, s"`case ${branch.label}` names $name, and its goal binds nothing more")
            }
      }

    /* -------------------------------------------------------------- induction */

    /**
     * Induction over a fixed variable, with the principle the variable's type has or the one named.
     *
     * The goal is generalised over the variable, the principle is specialised at the predicate that
     * generalisation is, and each conjunct of the principle's premise is a branch. Facts of the proof
     * that mention the variable are refused rather than carried into the goal, because carrying them
     * changes the induction hypothesis and the writer should see that in the claim they write.
     */
    private def induction(
      line: Int,
      context: Context,
      goal: Term,
      name: String,
      using: Option[String],
      branches: Vector[Document.Branch]
    ): Checked[Kernel.Thm] =
      context.fixed.find(_.name == name) match {
        case None => refuse(line, context, goal, s"induction is over a fixed variable, and $name is not one", Some(s"`fix $name` first"))
        case Some(variable) =>
          val mentioning = context.facts.filter { case (_, t) => (t.conclusion +: t.hypotheses).exists(Term.occursFree(variable, _)) }
          if (mentioning.nonEmpty)
            refuse(line, context, goal,
              s"the facts ${mentioning.map(_._1).distinct.mkString(", ")} mention $name, and induction over $name would leave them behind",
              Some(s"state them as hypotheses of the goal before `fix $name`, so the induction carries them"))
          else {
            val principle: Checked[(String, Kernel.Thm, Vector[String])] = using match {
              case Some(lemma) => fact(line, context, goal, lemma).map(t => (lemma, t, Vector.empty))
              case None =>
                val declared = variable.ty match {
                  case TyApp(operator, _) =>
                    scope.datatypes.get(operator).map(d =>
                      (Datatype.induction(d.specification.typeName), d.specification.constructors.map(_.name).toVector))
                  case _ => None
                }
                Defaults.get(variable.ty).orElse(declared) match {
                  case Some((lemma, labels)) => fact(line, context, goal, lemma).map(t => (lemma, t, labels))
                  case None =>
                    refuse(line, context, goal, s"no default induction principle for ${Show.show(variable.ty)}",
                      Some(s"name one: `induction $name using LEMMA`, where LEMMA concludes !x. P x"))
                }
            }
            val outer = context.unfix(variable)
            for {
              chosen <- principle
              general <- attempt(line, context, goal)(logic.mkForall(variable, goal))
              predicate <- logic.destForallPredicate(general).fold(refuse(line, context, goal, "the generalised goal is not a universal"))(Checked.ok)
              instance <- specialisePrinciple(line, context, goal, chosen._1, chosen._2, predicate, general)
              labels = if (chosen._3.size == instance._1.size) chosen._3 else instance._1.indices.map(i => (i + 1).toString).toVector
              grouped <- labelled(line, context, goal, branches, labels)
              proved <- Checked.all(instance._1.zip(grouped).map { case (premise, b) => branch(outer, premise, b, None) })
              joined <- attempt(line, context, goal)(conjoin(proved))
              all <- attempt(line, context, goal)(rules.mp(instance._2, joined))
              back <- attempt(line, context, goal)(rules.spec(variable, all))
              result <- if (back.conclusion == goal) Checked.ok(back) else attempt(line, context, goal)(normalised(back, goal))
            } yield result
          }
      }

    /**
     * The principle at the predicate: its premises, one per case, and `premise ==> !x. P x`.
     *
     * How many cases there are is read off the principle before it is instantiated, since a goal that
     * is itself a conjunction would otherwise be split into cases the principle never had.
     */
    private def specialisePrinciple(
      line: Int,
      context: Context,
      goal: Term,
      name: String,
      lemma: Kernel.Thm,
      predicate: Term,
      general: Term
    ): Checked[(Vector[Term], Kernel.Thm)] = {
      val shape = for {
        schematic <- logic.destForallPredicate(lemma.conclusion)
        binder <- Type.destFun(Term.typeOf(schematic)).map(_._1)
        types <- matchType(binder, Term.typeOf(predicate), Map.empty)
      } yield (schematic, binder, types)
      val notPrinciple = s"$name is not an induction principle over this variable's type: it should read !P. ... ==> (!x. P x)"
      shape match {
        case None => refuse(line, context, goal, notPrinciple)
        case Some((schematic, binder, types)) =>
          val atTypes = if (types.isEmpty) lemma else Kernel.instType(types, lemma)
          val cases = Term.app(Term.substituteTypes(types, schematic), Term.variable("P", Type.substitute(types, binder))).toOption
            .flatMap(Term.betaReduce).flatMap(logic.destImp).map { case (premise, _) => conjuncts(premise, Int.MaxValue).size }
          cases match {
            case None => refuse(line, context, goal, notPrinciple)
            case Some(count) =>
              for {
                specialised <- attempt(line, context, goal)(rules.spec(predicate, atTypes))
                equation <- attempt(line, context, goal)(Conv.betaNormalise(specialised.conclusion))
                reduced <- attempt(line, context, goal)(LogicError.lift(Kernel.eqMp(equation, specialised)))
                parts <- logic.destImp(reduced.conclusion).fold(refuse(line, context, goal, s"$name at this predicate is not an implication"))(Checked.ok)
                _ <-
                  if (parts._2 == general) Checked.ok(())
                  else refuse(line, context, goal, s"$name concludes ${scope.show(parts._2)} here, and the goal generalised is ${scope.show(general)}")
              } yield (conjuncts(parts._1, count), reduced)
          }
      }
    }

    /** At most `count` conjuncts of a right-nested conjunction, the last one holding the rest. */
    private def conjuncts(term: Term, count: Int): Vector[Term] =
      if (count <= 1) Vector(term)
      else logic.destConj(term) match {
        case Some((left, right)) => left +: conjuncts(right, count - 1)
        case None => Vector(term)
      }

    private def conjoin(theorems: Vector[Kernel.Thm]): Either[LogicError, Kernel.Thm] =
      theorems.reverse.toList match {
        case Nil => rules.truth
        case last :: before => before.foldLeft(Right(last): Either[LogicError, Kernel.Thm])((acc, t) => acc.flatMap(rules.conjIntro(t, _)))
      }

    /** `theorem` carried to `goal`, which it equals up to beta reduction. */
    private def normalised(theorem: Kernel.Thm, goal: Term): Either[LogicError, Kernel.Thm] =
      for {
        there <- Conv.betaNormalise(theorem.conclusion)
        here <- Conv.betaNormalise(goal)
        back <- Conv.sym(here)
        both <- Conv.trans(there, back)
        result <- LogicError.lift(Kernel.eqMp(both, theorem))
      } yield result

    /* -------------------------------------------------------------- apply, rewrite, calc */

    private def applied(
      line: Int,
      context: Context,
      goal: Term,
      name: String,
      application: Apply.Application,
      branches: Vector[Document.Branch],
      rest: List[Step],
      end: Int
    ): Checked[Kernel.Thm] = {
      val owed = application.obligations
      val inner: Checked[Vector[Kernel.Thm]] =
        if (owed.isEmpty)
          unreachable(line, rest).andThen(
            if (branches.nonEmpty) refuse(line, context, goal, s"$name owes nothing here, so it has no cases") else Checked.ok(Vector.empty))
        else if (owed.size == 1 && branches.isEmpty) run(context, owed.head, rest, end).map(Vector(_))
        else
          unreachable(line, rest).andThen(
            labelled(line, context, goal, branches, owed.indices.map(i => (i + 1).toString).toVector).flatMap { grouped =>
              Checked.all(owed.zip(grouped).map { case (obligation, b) => branch(context, obligation, b, None) })
            })
      inner.flatMap { proofs =>
        attempt(line, context, goal) {
          proofs.foldLeft(Right(application.theorem): Either[LogicError, Kernel.Thm])((acc, p) => acc.flatMap(rules.mp(_, p)))
            .flatMap(rules.genAll(_, application.generalising.toList))
        }
      }
    }

    /** Whether a rewritten goal is closed by what it became: `T`, or `t = t`. */
    private def closes(after: Term): Boolean =
      after == logic.truth || Term.destEq(after).exists { case (l, r) => l == r }

    /**
     * `|- goal = after` by the equations, when the rewriting finished and changed something.
     *
     * Asked through `Rewrite.rewriteReporting` and never `Rewrite.rewrite`, because the second hands
     * back the theorem it had when its step limit ran out and that theorem is true: a goal moved to
     * a waypoint would carry on as though it were a normal form. A walk the limit stopped or the
     * ceiling stopped is a refusal naming which, and a proof never continues from one.
     */
    private def rewriting(written: Vector[Document.Rewriting], equations: Vector[Kernel.Thm], goal: Term): Either[(String, Option[String]), (Kernel.Thm, Term)] =
      normalising(s"rewriting with ${written.map(_.text).mkString(", ")}", equations, goal)

    /** [[rewriting]], for any set of equations, which `what` names in a refusal. */
    private def normalising(what: String, equations: Vector[Kernel.Thm], goal: Term): Either[(String, Option[String]), (Kernel.Thm, Term)] = {
      Rewrite.Rule.all(logic, equations).flatMap(Rewrite.rewriteReporting(_, goal)) match {
        case Left(error) => Left((error.render(scope.show), Some(Remedy.of(scope, error).message)))
        case Right((equation, stop)) =>
          stop match {
            case Rewrite.Stop.Steps =>
              Left((s"$what did not finish: the step limit ran out, so what it reached is a waypoint and not a normal form",
                Some("the equations may undo each other; rewrite with fewer of them, or with one oriented the other way")))
            case Rewrite.Stop.Size(width) =>
              Left((s"$what grew the goal past the ceiling, to $width nodes: the equations multiply the term",
                Some("rewrite with fewer equations")))
            case Rewrite.Stop.Settled =>
              Term.destEq(equation.conclusion).map(_._2) match {
                case None => Left(("the rewriter returned something other than an equation", None))
                case Some(after) if after == goal =>
                  Left((s"$what changes nothing in the goal",
                    Some("an equation rewrites where its left side matches; `find` shows a lemma's statement")))
                case Some(after) => Right((equation, after))
              }
          }
      }
    }

    private def rewritten(line: Int, context: Context, goal: Term, written: Vector[Document.Rewriting], equations: Vector[Kernel.Thm]): Checked[(Kernel.Thm, Term)] =
      rewriting(written, equations, goal).fold({ case (message, next) => refuse(line, context, goal, message, next) }, Checked.ok)

    /**
     * The simp set at this point of the proof, as rules, with `names` added: `Simp`'s clauses and
     * base, the imported facts in the set, this document's, and the facts the step names, which may
     * be the proof's own. A named fact that cannot be a rule is refused naming it.
     */
    private def simpRules(written: Vector[Document.Fact], lookup: Document.Fact => Either[Problem, Kernel.Thm], problemAt: String => Problem): Either[Problem, Vector[Kernel.Thm]] = {
      val inSet = imported.facts.values.filter(_.simp).map(_.theorem).toVector ++ held.simp.flatMap(held.facts.get)
      val fromSet = inSet.foldLeft[Either[Problem, Vector[Kernel.Thm]]](Right(Vector.empty)) { (acc, theorem) =>
        acc.flatMap(done => Simp.rules(logic, theorem).map(done ++ _).left.map(error => problemAt(error.render(scope.show))))
      }
      val added = written.foldLeft[Either[Problem, Vector[Kernel.Thm]]](Right(Vector.empty)) { (acc, fact) =>
        for {
          done <- acc
          theorem <- lookup(fact)
          rules <- Simp.rules(logic, theorem).left.map(error => problemAt(s"${fact.text} cannot be a rule of `simp`: ${error.render(scope.show)}"))
        } yield done ++ rules
      }
      for { set <- fromSet; more <- added } yield simpBase ++ set ++ more
    }

    private def simpSet(line: Int, context: Context, goal: Term, written: Vector[Document.Fact]): Checked[Vector[Kernel.Thm]] =
      simpRules(written, resolve(line, context, goal, _), at(line, context, goal, _)).fold(Checked.failed, Checked.ok)

    private def simpWhat(written: Vector[Document.Fact]): String =
      if (written.isEmpty) "`simp`" else s"`simp [${written.map(_.text).mkString(", ")}]`"

    private def simplified(line: Int, context: Context, goal: Term, written: Vector[Document.Fact], rules: Vector[Kernel.Thm]): Checked[(Kernel.Thm, Term)] =
      normalising(simpWhat(written), rules, goal).fold({ case (message, next) => refuse(line, context, goal, message, next) }, Checked.ok)

    /** `goal` from `|- goal = after`, where `after` is `T` or `t = t`. */
    private def closing(equation: Kernel.Thm, after: Term): Either[LogicError, Kernel.Thm] =
      for {
        proofOfAfter <- if (after == logic.truth) rules.truth else Right(Kernel.refl(Term.destEq(after).map(_._1).getOrElse(after)))
        back <- Conv.sym(equation)
        result <- LogicError.lift(Kernel.eqMp(back, proofOfAfter))
      } yield result

    private def closeBy(line: Int, context: Context, goal: Term, equation: Kernel.Thm, after: Term): Checked[Kernel.Thm] =
      attempt(line, context, goal)(closing(equation, after))

    /** `goal` from `|- goal = after` and a proof of `after`. */
    private def carrying(equation: Kernel.Thm, inner: Kernel.Thm): Either[LogicError, Kernel.Thm] =
      for {
        back <- Conv.sym(equation)
        result <- LogicError.lift(Kernel.eqMp(back, inner))
      } yield result

    private def carry(line: Int, context: Context, goal: Term, equation: Kernel.Thm, inner: Kernel.Thm): Checked[Kernel.Thm] =
      attempt(line, context, goal)(carrying(equation, inner))

    /**
     * A chain of relations whose ends are the goal.
     *
     * Every link is checked whether or not another failed. Equations compose by transitivity. A chain
     * with an order in it composes by the procedure for its type, `LINARITH` over the reals and
     * linear arithmetic over the naturals, asked for the one implication from the two links to their
     * composite, so nothing about orders is decided here.
     */
    private def calc(line: Int, context: Context, goal: Term, links: Vector[Document.Link]): Checked[Kernel.Thm] =
      Checked.all(links.map { link =>
        read(link.line, context, goal, link.claim, Some(Type.Bool)).flatMap(claim => seen(link.line, context, claim)(settle(link.line, context, claim, link.method)))
      }).flatMap { theorems =>
        theorems.tail.foldLeft(Checked.ok(theorems.head): Checked[Kernel.Thm])((acc, next) => acc.flatMap(compose(line, context, goal, _, next)))
      }.flatMap { chained =>
        if (chained.conclusion == goal) Checked.ok(chained)
        else refuse(line, context, goal, s"the chain proves ${scope.show(chained.conclusion)}, and the goal is ${scope.show(goal)}")
      }

    private def compose(line: Int, context: Context, goal: Term, first: Kernel.Thm, second: Kernel.Thm): Checked[Kernel.Thm] =
      (relation(first.conclusion), relation(second.conclusion)) match {
        case (Some((r1, a, b)), Some((r2, b2, c))) if b == b2 =>
          (r1, r2) match {
            case (None, None) => attempt(line, context, goal)(Conv.trans(first, second))
            case _ =>
              // The stricter of the two relations, which is what the composite holds with.
              val composite = (r1, r2) match {
                case (Some(x), Some(y)) => if (strict(x)) x else y
                case (Some(x), None) => x
                case (None, Some(y)) => y
                case (None, None) => logic.truth
              }
              for {
                claim <- attempt(line, context, goal)(LogicError.lift(Term.appAll(composite, List(a, c))))
                joined <- attempt(line, context, goal)(byProcedure(Vector(first, second), claim))
              } yield joined
          }
        case _ =>
          refuse(line, context, goal, s"the links ${scope.show(first.conclusion)} and ${scope.show(second.conclusion)} do not meet")
      }

    /** `(relation, left, right)`, the relation `None` for an equation. */
    private def relation(term: Term): Option[(Option[Term], Term, Term)] =
      Term.destEq(term).map { case (l, r) => (Option.empty[Term], l, r) }.orElse(term match {
        case App(App(c @ Const(_, _), l), r) if Term.typeOf(term) == Type.Bool => Some((Some(c), l, r))
        case _ => None
      })

    private def strict(relation: Term): Boolean = relation match {
      case Const(name, _) => name == Real.Order || name == Peano.StrictOrder
      case _ => false
    }

    /** `claim` from `facts` by the procedure for the type it is about. */
    private def byProcedure(facts: Vector[Kernel.Thm], claim: Term): Either[LogicError, Kernel.Thm] =
      relation(claim).map(_._2).map(Term.typeOf) match {
        case Some(ty) if ty == Numbers => arithmetic(facts, claim)
        case _ => linearly(facts, claim)
      }

    /** `claim` by `LINARITH`, from `facts` conjoined as its hypotheses. */
    private def linearly(facts: Vector[Kernel.Thm], claim: Term): Either[LogicError, Kernel.Thm] =
      if (facts.isEmpty) prove.linarith.prove(claim)
      else
        for {
          joined <- conjoin(facts)
          implication <- logic.mkImp(joined.conclusion, claim)
          proved <- prove.linarith.prove(implication)
          result <- rules.mp(proved, joined)
        } yield result

    /* -------------------------------------------------------------- methods */

    /**
     * `goal` settled by one method, in `context`, with what `Refutation` says when it was not.
     *
     * What comes back is checked here and not trusted from the method: its conclusion must be the goal
     * as written, and its hypotheses must be ones the context holds. A method that proves something
     * else is refused with both statements printed, which is what keeps a procedure that normalised
     * the goal on its way from being read as having proved it.
     */
    private def settle(line: Int, context: Context, goal: Term, method: Method): Checked[Kernel.Thm] =
      outcome(line, context, goal, method) match {
        case Left(problem) => Checked.failed(problem.copy(refuted = Some(refute(context, goal))))
        case Right((theorem, notes)) => Checked(Some(theorem), Vector.empty, notes)
      }

    /** The theorem a method returns and the notes its price depends on, or its refusal. */
    private def outcome(line: Int, context: Context, goal: Term, method: Method): Either[Problem, (Kernel.Thm, Vector[String])] = {
      def here(message: String, next: Option[String] = None): Problem = at(line, context, goal, message, next)
      def fromLogic[A](result: Either[LogicError, A]): Either[Problem, A] =
        result.left.map(error => problem(scope, line, error, Some(context.render(scope, goal))))
      def fromTactic[A](result: Either[TacticError, A]): Either[Problem, A] =
        result.left.map(error => here(error.render(scope.show), Some(Remedy.of(scope, error).message)))
      def named(written: Vector[Document.Fact]): Either[Problem, Vector[Kernel.Thm]] =
        written.foldLeft(Right(Vector.empty): Either[Problem, Vector[Kernel.Thm]]) { (acc, fact) =>
          acc.flatMap(done => resolve(line, context, goal, fact).map(done :+ _))
        }
      def checked(theorem: Kernel.Thm, notes: Vector[String] = Vector.empty): Either[Problem, (Kernel.Thm, Vector[String])] = {
        val extra = theorem.hypotheses.filterNot(context.hypotheses.contains)
        if (theorem.conclusion != goal) Left(here(s"the method proved ${scope.show(theorem.conclusion)}, which is not the goal"))
        else if (extra.nonEmpty)
          Left(here(s"the method's theorem rests on ${extra.map(scope.show).mkString(", ")}, which this proof does not hold"))
        else Right((theorem, notes))
      }

      method match {
        case Method.Auto(from) =>
          for {
            supplied <- named(from)
            implication <- fromLogic(supplied.foldRight(Right(goal): Either[LogicError, Term])((f, acc) => acc.flatMap(logic.mkImp(f.conclusion, _))))
            settled <- fromTactic(prove(implication))
            detached <- fromLogic(supplied.foldLeft(Right(settled.theorem): Either[LogicError, Kernel.Thm])((acc, f) => acc.flatMap(rules.mp(_, f))))
            notes = settled match {
              case Prove.Outcome.CutShort(_, search, depth) => Vector(Cost.cutShortCaveat(search, depth))
              case Prove.Outcome.Settled(_) => Vector.empty
            }
            result <- checked(detached, notes)
          } yield result

        case Method.Ring =>
          fromLogic(prove.ring.prove(goal)).flatMap(checked(_))

        case Method.Linarith(from) =>
          named(from).flatMap(supplied => fromLogic(linearly(supplied, goal))).flatMap(checked(_))

        case Method.Arith(from) =>
          named(from).flatMap(supplied => fromLogic(arithmetic(supplied, goal))).flatMap(checked(_))

        case Method.Lra(from) =>
          for {
            supplied <- named(from)
            implication <- fromLogic(supplied.foldRight(Right(goal): Either[LogicError, Term])((f, acc) => acc.flatMap(logic.mkImp(f.conclusion, _))))
            settled <- fromTactic(lra.prove(implication))
            detached <- fromLogic(supplied.foldLeft(Right(settled): Either[LogicError, Kernel.Thm])((acc, f) => acc.flatMap(rules.mp(_, f))))
            result <- checked(detached)
          } yield result

        case Method.Settle(from) =>
          scope.domain.built(scope) match {
            case None =>
              Left(here("`settle` decides a claim about the document's domain, and this document declares no axiom",
                Some("declare the domain with `type`, `constant` and `axiom`, or use `auto`")))
            case Some(built) =>
              named(from).flatMap { bridges =>
                built.settle(chain.classical, goal, bridges) match {
                  case Domain.Verdict.Settled(theorem, _) => checked(theorem)
                  case Domain.Verdict.CutShort(theorem, _, why) => checked(theorem, Vector(why))
                  case Domain.Verdict.Countermodel(assignment) =>
                    val shown = assignment.map { case (atom, value) => s"${scope.show(atom)} ${if (value) "true" else "false"}" }
                    Left(here(s"the claim does not follow from the domain's axioms at its own subjects: its skeleton fails with ${shown.mkString(", ")}",
                      Some("an atom is free here: a premise the claim needs and no axiom states is missing, or the axiom must be specialised at a subject the claim does not name")))
                  case Domain.Verdict.Refused(why) => Left(here(s"`settle` refused: $why"))
                }
              }
          }

        case Method.Rewrite(written) =>
          for {
            equations <- allEquations(line, context, goal, written)
            moved <- rewriting(written, equations, goal).left.map { case (message, next) => here(message, next) }
            result <-
              if (closes(moved._2)) fromLogic(closing(moved._1, moved._2)).flatMap(checked(_))
              else Left(here(s"rewriting with ${written.map(_.text).mkString(", ")} leaves ${scope.show(moved._2)}",
                Some("`rewrite ... then auto` hands what is left to the tactic surface")))
          } yield result

        case Method.Exact(written) =>
          named(Vector(written)).flatMap { supplied =>
            val theorem = supplied.head
            if (theorem.conclusion == goal) checked(theorem)
            else fromLogic(rules.specTo(theorem, goal)).flatMap(checked(_))
          }

        case Method.Apply(written) =>
          for {
            supplied <- named(Vector(written))
            application <- fromLogic(Apply.to(logic, supplied.head, goal))
            result <-
              if (application.obligations.nonEmpty)
                Left(here(s"${written.text} leaves ${application.obligations.map(scope.show).mkString(", ")} to prove",
                  Some(s"the step `apply ${written.text}` makes each of them a goal")))
              else fromLogic(rules.genAll(application.theorem, application.generalising.toList)).flatMap(checked(_))
          } yield result

        case Method.Simp(written) =>
          for {
            rules <- simpRules(written, resolve(line, context, goal, _), here(_))
            moved <- normalising(simpWhat(written), rules, goal).left.map { case (message, next) => here(message, next) }
            result <-
              if (closes(moved._2)) fromLogic(closing(moved._1, moved._2)).flatMap(checked(_))
              else Left(here(s"${simpWhat(written)} leaves ${scope.show(moved._2)}",
                Some(s"`${simpWhat(written).drop(1).dropRight(1)} then auto` hands what is left to the tactic surface")))
          } yield result

        case Method.Then(Method.Simp(written), second) =>
          for {
            rules <- simpRules(written, resolve(line, context, goal, _), here(_))
            moved <- normalising(simpWhat(written), rules, goal).left.map { case (message, next) => here(message, next) }
            inner <- outcome(line, context, moved._2, second)
            carried <- fromLogic(carrying(moved._1, inner._1))
            result <- checked(carried, inner._2)
          } yield result

        case Method.Then(Method.Rewrite(written), second) =>
          for {
            equations <- allEquations(line, context, goal, written)
            moved <- rewriting(written, equations, goal).left.map { case (message, next) => here(message, next) }
            inner <- outcome(line, context, moved._2, second)
            carried <- fromLogic(carrying(moved._1, inner._1))
            result <- checked(carried, inner._2)
          } yield result

        case Method.Then(_, _) =>
          Left(here("only `rewrite` and `simp` change a goal and leave something for `then`; the method before `then` here closes the goal or refuses"))

        case Method.First(alternatives) =>
          val tried = alternatives.map(outcome(line, context, goal, _))
          tried.collectFirst { case Right(settled) => settled } match {
            case Some(settled) => Right(settled)
            case None =>
              val reasons = tried.collect { case Left(p) => p.reason }
              Left(here(s"none of the alternatives settled the goal: ${reasons.mkString("; ")}"))
          }
      }
    }
  }
}

object Elaborate {
  import Environment.Imported

  /** The elaborator over the standard chain. */
  lazy val standard: Elaborate = of(Chain.standard)

  /** The elaborator over a chain, with the tactic surface, the arithmetic and the refutation built once. */
  def of(chain: Chain): Elaborate = {
    val prove = Prove.construct(chain)
      .fold(error => throw new IllegalStateException(s"the tactic surface does not build: ${error.message}"), identity)
    val arithmetic = NaturalLinear.of(chain)
      .fold(error => throw new IllegalStateException(s"linear arithmetic over the naturals does not build: ${error.message}"), identity)
    new Elaborate(chain, prove, Library.of(chain), arithmetic, Refutation.over(chain), Reach.library(chain))
  }

  private val Numbers: Type = TyApp(Natural.TypeName, Nil)

  /** The default induction principle of a type, and its case labels. */
  private val Defaults: Map[Type, (String, Vector[String])] =
    Map(Numbers -> ("NUM_INDUCTION", Vector("zero", "succ")))

  /**
   * What one step of a proof produced: the theorem when there is one, the problems met on the way,
   * and the notes a price depends on.
   *
   * `flatMap` runs the next step only when this one produced a value, and keeps what both met, so a
   * proof read as a `for` stops at its first failure and reports it. A step whose parts are
   * independent, the branches of a split above all, uses [[Checked.all]] instead, which checks every
   * part and keeps every part's problems: recovery is a choice made where the parts are independent,
   * not a default that would check steps against goals nothing produced.
   */
  final case class Checked[+A](value: Option[A], problems: Vector[Problem], notes: Vector[String], goals: Vector[Goal] = Vector.empty) {
    def map[B](f: A => B): Checked[B] = Checked(value.map(f), problems, notes, goals)

    def flatMap[B](f: A => Checked[B]): Checked[B] = value match {
      case Some(a) =>
        val next = f(a)
        Checked(next.value, problems ++ next.problems, notes ++ next.notes, goals ++ next.goals)
      case None => Checked(None, problems, notes, goals)
    }

    /** What this met, then `other` in full. */
    def andThen[B](other: Checked[B]): Checked[B] =
      Checked(other.value, problems ++ other.problems, notes ++ other.notes, goals ++ other.goals)

    /** What this met, and no value. */
    def discard: Checked[Nothing] = Checked(None, problems, notes, goals)
  }

  object Checked {
    def ok[A](value: A): Checked[A] = Checked(Some(value), Vector.empty, Vector.empty)
    def failed(problem: Problem): Checked[Nothing] = Checked(None, Vector(problem), Vector.empty)

    /** A problem that does not stop the step: the value carries on and the problem is reported. */
    def warned(problem: Problem): Checked[Unit] = Checked(Some(()), Vector(problem), Vector.empty)

    /** Every part checked, every part's problems kept, and a value only when every part has one. */
    def all[A](parts: Vector[Checked[A]]): Checked[Vector[A]] =
      Checked(
        if (parts.forall(_.value.isDefined)) Some(parts.flatMap(_.value)) else None,
        parts.flatMap(_.problems),
        parts.flatMap(_.notes),
        parts.flatMap(_.goals)
      )
  }

  /**
   * The signature a document is read against, which grows with its definitions, and the datatypes
   * declared in it by type name: what a definition by recursion recurses over and what `induction`
   * finds a principle for.
   *
   * `datatypes` has no default, so that every construction says what it carries. It had one until
   * 2026-12-06, and the scope a `define NAME := TERM` built from it dropped every datatype declared
   * before: the theory kept their constants and facts, while `induction` found no principle and a
   * later definition by recursion found no constructor. `InductiveSpec` holds the case.
   */
  final case class Scope(
    theory: Theory,
    notation: Notation,
    logic: Logic,
    datatypes: Map[String, Datatype],
    /** What the document and its imports declared without defining: `docs/adr/0085`. */
    domain: Vocabulary = Vocabulary.empty
  ) extends Signature

  /**
   * A domain's types, constants and axioms as a document declared them, in order, its imports'
   * first. Kept beside the theory rather than read back out of it because the theory holds the
   * chain's own declarations too, and what a price, `settle` and a model are about is this
   * document's domain and not the foundation under it.
   */
  final case class Vocabulary(types: Vector[String], constants: Vector[(String, Type)], axioms: Vector[(String, Kernel.Thm)]) {
    def isEmpty: Boolean = types.isEmpty && constants.isEmpty && axioms.isEmpty
    def withType(name: String): Vocabulary = copy(types = types :+ name)
    def withConstant(name: String, ty: Type): Vocabulary = copy(constants = constants :+ (name -> ty))
    def withAxiom(name: String, axiom: Kernel.Thm): Vocabulary = copy(axioms = axioms :+ (name -> axiom))

    /** The axiom's name, for an axiom of this vocabulary. */
    def axiomNamed(statement: Term): Option[String] = axioms.collectFirst { case (name, a) if a.conclusion == statement => name }

    /**
     * This vocabulary as the `Domain` it is, built over the scope's theory, which already holds its
     * declarations and its axioms: what `settle` decides against. Nothing when there is no axiom,
     * since there is then nothing to decide a claim from.
     */
    def built(scope: Scope): Option[Domain.Built] =
      if (axioms.isEmpty) None
      else {
        val domain = Domain("this document", types.map(_ -> 0), constants, axioms.map { case (name, a) => name -> scope.show(a.conclusion) })
        Some(new Domain.Built(domain, scope.theory, scope.theory, scope.notation, axioms.toMap))
      }
  }

  object Vocabulary {
    val empty: Vocabulary = Vocabulary(Vector.empty, Vector.empty, Vector.empty)
  }

  /** What a name of the library is to a document: a lemma a proof cites, or an axiom of the chain. */
  private enum LibraryName {
    case Lemma(entry: Library.Entry)
    case Axiom(entry: Library.Entry)
  }

  /**
   * What a declaration added to the theory, as a document importing it makes it again: see
   * `Elaborate.make`.
   */
  enum Made {

    /** `define NAME := BODY`. */
    case Constant(name: String, body: Term)

    /** `datatype NAME = ...`. */
    case Inductive(specification: Datatype.Specification)

    /** `define NAME : TYPE` and its equations, as the clauses `Datatype.defineRecursive` takes. */
    case Recursive(typeName: String, name: String, parameters: List[FVar], clauses: List[Term])

    /** `type NAME`. */
    case Opaque(name: String)

    /** `constant NAME : TYPE`. */
    case Declared(name: String, ty: Type)

    /** `axiom NAME : CLAIM`, asserted again: the importer believes what the imported document asked. */
    case Asserted(name: String, proposition: Term)

    /** The names it gives a claim to write: a datatype gives its constructors, and an axiom none. */
    def gives: Vector[String] = this match {
      case Constant(name, _) => Vector(name)
      case Inductive(specification) => specification.constructors.map(_.name).toVector
      case Recursive(_, name, _, _) => Vector(name)
      case Opaque(_) => Vector.empty
      case Declared(name, _) => Vector(name)
      case Asserted(_, _) => Vector.empty
    }

    /**
     * The names it takes of the theory, which nothing else declared beside it may have: a datatype
     * takes its type, its constructors and the two constants between the type and the trees it is
     * carved out of. Its facts are names of a third kind, and an entry says them (`Entry.facts`).
     * `EnvironmentSpec` compares this with what the theory gains, for every case.
     */
    def takes: Vector[(Document.Space, String)] = this match {
      case Constant(name, _) => Vector(Document.Space.Constant -> name)
      case Inductive(specification) =>
        (Document.Space.Type -> specification.typeName) +:
          (Vector(specification.abstraction, specification.representation) ++ specification.constructors.map(_.name)).map(Document.Space.Constant -> _)
      case Recursive(_, name, _, _) => Vector(Document.Space.Constant -> name)
      case Opaque(name) => Vector(Document.Space.Type -> name)
      case Declared(name, _) => Vector(Document.Space.Constant -> name)
      case Asserted(_, _) => Vector.empty
    }

    /** Whether it says that a name exists and nothing of what it is, which is what two documents can share. */
    def stated: Boolean = this match {
      case Opaque(_) | Declared(_, _) => true
      case Constant(_, _) | Inductive(_) | Recursive(_, _, _, _) | Asserted(_, _) => false
    }

    /** What was done to it where it was declared, as a refusal to do it again says it. */
    def participle: String = this match {
      case Constant(_, _) | Inductive(_) | Recursive(_, _, _, _) => "defined"
      case Opaque(_) | Declared(_, _) => "declared"
      case Asserted(_, _) => "asserted"
    }
  }

  /**
   * What the document has proved so far, and the names whose proofs did not check. `holder` is
   * what holds them, as a refusal names it: a document, or the session a cell is checked in.
   */
  private final case class Held(
    facts: Map[String, Kernel.Thm],
    failures: Map[String, Int],
    holder: String = "this document",
    /** The facts of [[facts]] in the simp set, in the order they were declared. */
    simp: Vector[String] = Vector.empty,
    /**
     * The names a declaration that was not accepted would have given, each with where it was
     * declared. A claim that writes one reads it as a variable. Other names than [[failures]], which
     * are those a citation is told about: a claim writes a constant and a constructor, and a proof
     * cites a theorem.
     */
    missing: Map[String, String] = Map.empty
  ) {
    def has(name: String): Boolean = facts.contains(name) || failures.contains(name)
    def simplifies(names: Vector[String]): Held = copy(simp = simp ++ names)
    /**
     * `name` held as a fact, recorded as a citation of it (`Kernel.cite`, `docs/adr/0047`): a later
     * proof that uses it is priced at the name, as a proof citing a library lemma is, rather than
     * at everything its proof used.
     */
    def proved(name: String, theorem: Kernel.Thm): Held = copy(facts = facts + (name -> Kernel.cite(name, theorem)))
    def failed(name: String, line: Int): Held = copy(failures = failures + (name -> line))
    def misses(names: Iterable[(String, String)]): Held = copy(missing = missing ++ names)

    /** What the imported documents failed to declare, missing here too. */
    def importing(imported: Imported): Held =
      misses(imported.missing.map { case (name, failure) => name -> s"in ${failure.document} on line ${failure.line}" })
  }

  /**
   * The names `declaration` would have given a later claim, where its entry says it was not accepted.
   *
   * What `Made.gives` reads off a declaration that was: a constant and a constructor, and no
   * theorem, axiom or type. A claim that writes the name of a theorem reads it as a variable whether
   * or not the theorem was proved, so a point that refutes it refutes the claim that was written.
   * Until 2026-12-25 a theorem that failed was among these, and a false claim about an `x` below a
   * failed theorem `x` was not put to the model.
   */
  private[tactics] def missing(entry: Entry, declaration: Document.Declaration): Vector[String] =
    if (Status.accepted(entry.status)) Vector.empty
    else declaration match {
      case Document.Declaration.Define(_, name, _) => Vector(name)
      case recursive: Document.Declaration.Recursive => Vector(recursive.name)
      case constant: Document.Declaration.Constant => Vector(constant.name)
      case datatype: Document.Declaration.Datatype => datatype.constructors.map(_.name)
      case _: Document.Declaration.Theorem | _: Document.Declaration.Axiom | _: Document.Declaration.Opaque |
          _: Document.Declaration.Model => Vector.empty
    }

  private object Held {
    val empty: Held = Held(Map.empty, Map.empty)
  }

  /** The fixed variables and the named facts of one point of a proof. */
  private final case class Context(fixed: Vector[FVar], facts: Vector[(String, Kernel.Thm)]) {
    def fix(variable: FVar): Context = copy(fixed = fixed :+ variable)
    def unfix(variable: FVar): Context = copy(fixed = fixed.filterNot(_ == variable))
    def know(name: String, theorem: Kernel.Thm): Context = copy(facts = facts :+ (name -> theorem))
    /** The fact of that name replaced where it stands, so a reader is shown one `k` and not two. */
    def replace(name: String, theorem: Kernel.Thm): Context = {
      val last = facts.lastIndexWhere(_._1 == name)
      copy(facts = facts.updated(last, name -> theorem))
    }
    def types: Map[String, Type] = fixed.map(v => v.name -> v.ty).toMap
    def mentions(name: String): Boolean = facts.exists(_._1 == name)
    def hypotheses: Set[Term] = facts.flatMap(_._2.hypotheses).toSet

    /** The goal as a reader is shown it: what is fixed, what is known, and what is to be proved. */
    def render(scope: Scope, goal: Term): String = {
      val variables = fixed.map(v => s"${v.name} : ${Show.show(v.ty)}")
      val known = facts.map { case (name, theorem) => s"$name : ${scope.show(theorem.conclusion)}" }
      (variables ++ known :+ s"|- ${scope.show(goal)}").mkString("\n")
    }
  }

  private object Context {
    val empty: Context = Context(Vector.empty, Vector.empty)
  }

  /** `pattern` against `ty`, binding the pattern's type variables, or nothing if they differ. */
  private def matchType(pattern: Type, ty: Type, bound: Map[String, Type]): Option[Map[String, Type]] =
    pattern match {
      case TyVar(name) =>
        bound.get(name) match {
          case Some(existing) => if (existing == ty) Some(bound) else None
          case None => Some(bound + (name -> ty))
        }
      case TyApp(operator, arguments) =>
        ty match {
          case TyApp(other, values) if other == operator && arguments.size == values.size =>
            arguments.zip(values).foldLeft(Option(bound)) { case (acc, (p, t)) => acc.flatMap(matchType(p, t, _)) }
          case _ => None
        }
    }

  private def problem(scope: Scope, line: Int, error: LogicError, goal: Option[String]): Problem =
    Problem(line, error.render(scope.show), Some(Remedy.of(scope, error).message), goal)

  /* ------------------------------------------------------------------ the report */

  /** The goal a line of a proof was given, as a reader is shown it: fixed, known, to be proved. */
  final case class Goal(line: Int, text: String)

  /** One thing wrong, where it is, what to try, and the goal at that point when there was one. */
  final case class Problem(
    line: Int,
    reason: String,
    next: Option[String],
    goal: Option[String],
    /** Whether the goal that did not settle is false, where a method was asked and refused. */
    refuted: Option[Refuted] = None
  ) {

    /** What follows the reason, a line each: what to try, what refutation said, and the goal. */
    def detail: Vector[String] =
      next.map(step => s"try: $step").toVector ++
        refuted.map(r => s"${if (r.refutes) "false" else "refutation"}: ${r.reason}").toVector ++
        goal.toVector.flatMap(_.linesIterator)
  }

  /**
   * What `Refutation` said about a goal a method did not settle.
   *
   * `kind` is one word per outcome of `Refutation` and is the part a program reads: `found` and
   * `solved` say the goal is false at the point the message names, where the proof's facts and the
   * axioms hold; `contradictory` says the facts and the axioms cannot all hold; `no-counterexample` says the linear question was decided and nothing
   * refutes the goal; `survived` says no sampled point where the facts held refuted it, which is
   * evidence; `never-asked` says no point could be evaluated, or that no
   * point was put to the goal because an axiom has no value in the model or a name in it was
   * refused; `premises-never-held` says the facts
   * failed at every point that answered, so the goal was tested at none; `undecided` says sampling
   * cannot settle a question of this shape.
   */
  final case class Refuted(kind: String, reason: String) {
    def refutes: Boolean = kind == "found" || kind == "solved"
  }

  object Refuted {

    /**
     * A kind with what to do about it, which is the reason a reader is given. A remedy's text is
     * written with the theory it was handed, and the ones `refute` makes itself carry names alone:
     * an axiom by the name it was declared under, or as the signature shows it where it has none.
     */
    private[tactics] def apply(kind: String, remedy: Remedy): Refuted = new Refuted(kind, remedy.message)

    /** The kind of a question that was not put, whether `Refutation` says so or the elaborator does. */
    private[tactics] val NeverAsked: String = "never-asked"

    /** The kind of a question whose premises cannot all hold, whether `Refutation` says so or the elaborator does. */
    private[tactics] val Contradictory: String = "contradictory"

    def kind(outcome: Refutation.Outcome): String = outcome match {
      case _: Refutation.Found => "found"
      case _: Refutation.Solved => "solved"
      case _: Refutation.Contradictory => Contradictory
      case _: Refutation.NoCounterexample => "no-counterexample"
      case _: Refutation.Survived => "survived"
      case _: Refutation.NeverAsked => NeverAsked
      case _: Refutation.PremisesNeverHeld => "premises-never-held"
      case _: Refutation.Undecided => "undecided"
    }
  }

  /** What a proved theorem rests on and what it cost. See `Elaborate.price`. */
  final case class Price(
    axioms: Vector[String],
    facts: Vector[String],
    document: Vector[String],
    inferences: Int,
    notes: Vector[String],
    imported: Vector[String] = Vector.empty,
    /** The domain axioms the theorem rests on, by name: what of the document's own belief it spends. */
    domain: Vector[String] = Vector.empty,
    /**
     * The constants this document and its imports define that the statement names and the proof
     * never opens the definition of, so that the theorem holds whatever they denote:
     * `docs/adr/0093`. A fact and not a verdict. Where every theorem stands for a model, as in a
     * specification, a name here says the theorem is true of every model and says nothing of this
     * one; in a library it says the lemma is more general than it is written.
     */
    holdsForAny: Vector[String] = Vector.empty
  ) {

    /**
     * The price as a reader reads it, one line per reading. `holder` names where the theorems
     * under `document` came from: this document for the checker and an editor, this session for
     * the notebook.
     */
    def lines(holder: String): Vector[String] =
      Vector(
        if (axioms.isEmpty) "axioms: none" else s"axioms: ${axioms.mkString(", ")}"
      ) ++
        (if (domain.nonEmpty) Vector(s"domain axioms: ${domain.mkString(", ")}") else Vector.empty) ++
        (if (holdsForAny.nonEmpty) Vector(s"holds for any: ${holdsForAny.mkString(", ")}") else Vector.empty) ++
        Vector(s"library facts: ${if (facts.isEmpty) "none" else facts.mkString(", ")}") ++
        (if (document.nonEmpty) Vector(s"from $holder: ${document.mkString(", ")}") else Vector.empty) ++
        (if (imported.nonEmpty) Vector(s"imported: ${imported.mkString(", ")}") else Vector.empty) ++
        Vector(s"inferences: $inferences") ++
        notes.map(note => s"note: $note")
  }

  /**
   * Why `theorem` is not one of `scope`'s theory, or nothing where it is: it reaches an axiom the
   * theory does not hold, or knows a type by a definition that is not the theory's.
   *
   * Nothing a proof cites should make this answer. A document's facts and a session's are proved in
   * the theory they are read in, or in one whose every declaration was made again in it by
   * `Environment.join`. It is asked of every theorem before it is reported all the same, because what
   * it would find is a proof of something false reported as `ok`, and until 2026-12-25 a join that
   * dropped a declaration in silence was one (`docs/adr/0107`).
   */
  private[tactics] def foreign(scope: Scope, theorem: Kernel.Thm): Option[String] = {
    val found = Derivation.foreignTo(scope.theory, theorem)
    val axioms = Option.when(found.axioms.nonEmpty)(
      s"rests on ${found.axioms.toVector.map(scope.show).sorted.mkString(", ")}, which no axiom here states")
    val types = Option.when(found.types.nonEmpty)(
      s"rests on a definition of the type ${found.types.toVector.sorted.mkString(", ")} that is not the one here")
    (axioms.toVector ++ types).reduceOption((one, other) => s"$one, and $other")
  }

  /** What to do about a theorem [[foreign]] refuses. */
  private[tactics] val Defect: String =
    "no proof is at fault: this is a defect of the program, to be reported with the documents it was met on"

  enum Kind {
    case Definition, Datatype, Theorem, Type, Constant, Axiom, Model

    /** The word that declares it. */
    def word: String = this match {
      case Definition => "define"
      case Datatype => "datatype"
      case Theorem => "theorem"
      case Type => "type"
      case Constant => "constant"
      case Axiom => "axiom"
      case Model => "model"
    }
  }

  enum Status {

    /** The kernel holds the theorem, its conclusion is the claim, and it rests on no hypothesis. */
    case Proved

    /** A definition the kernel accepted. */
    case Defined

    /** The proof was read and some step of it did not check. */
    case Incomplete

    /** The declaration itself could not be read or taken: its claim, its body, or its name. */
    case Refused

    /** A type or a constant of the domain the kernel accepted, with nothing said about it. */
    case Declared

    /** An axiom of the domain, asserted: believed rather than proved, and named in every price that spends it. */
    case Asserted
  }

  object Status {

    /** What the kernel took: a document whose every declaration is one of these checks. */
    def accepted(status: Status): Boolean =
      status == Proved || status == Defined || status == Declared || status == Asserted
  }

  /** One declaration and what became of it. */
  final case class Entry(
    name: String,
    line: Int,
    kind: Kind,
    status: Status,
    statement: String,
    problems: Vector[Problem],
    theorem: Option[Kernel.Thm],
    /** What a proved theorem rests on and what it cost; nothing for anything else. */
    price: Option[Price] = None,
    /** The goal at each line of the proof, in the order the lines were checked; see [[goalAt]]. */
    goals: Vector[Goal] = Vector.empty,
    /** The facts a declaration provides under names of their own, which a datatype's are. */
    provides: Vector[(String, Kernel.Thm)] = Vector.empty,
    /** The names among [[facts]] in the simp set. */
    simp: Vector[String] = Vector.empty,
    /** What the declaration added to the theory, for a document importing it to make again. */
    made: Option[Made] = None,
    /** The axioms a model proved through its interpretation; nothing for any other declaration. */
    covers: Vector[String] = Vector.empty
  ) {

    /** Every fact the declaration gives later declarations and importers, by name. */
    def facts: Vector[(String, Kernel.Thm)] = theorem.map(name -> _).toVector ++ provides

    /**
     * The goal at `line` of this declaration's proof: the one the last line at or above it was
     * given. So a blank line, a comment or a `qed` shows the goal of the step above it. Nothing
     * above the first recorded line, and nothing for a definition.
     */
    def goalAt(line: Int): Option[Goal] =
      goals.filter(_.line <= line).maxByOption(_.line).flatMap(found => goals.find(_.line == found.line))
  }

  /**
   * A checked document.
   *
   * `imports` holds the problems of the document's imports rather than of any declaration: an
   * import naming no document, a cycle, an imported document that does not check, or two imported
   * definitions of one name.
   */
  final case class Report(entries: Vector[Entry], syntax: Vector[Document.Malformed], imports: Vector[Problem] = Vector.empty) {

    /** Every declaration proved or defined, nothing that failed to read, and every import resolved. */
    def ok: Boolean =
      syntax.isEmpty && imports.isEmpty && entries.forall(e => Status.accepted(e.status))

    /**
     * The document's axioms that no proved theorem spends. They are still believed by whoever
     * believes the document, which is why they are listed rather than dropped.
     */
    def coherence: Option[String] = {
      val asserted = entries.filter(e => e.kind == Kind.Axiom && e.status == Status.Asserted).map(_.name).toSet
      entries.reverse.find(e => e.kind == Kind.Model && e.status == Status.Proved && asserted.subsetOf(e.covers.toSet))
        .map(e => s"coherent: a model is exhibited on line ${e.line}")
    }

    /**
     * The axioms declared after the last model that checked, which it therefore says nothing about.
     * Without this a reader shown a model would take it for one of the whole document.
     */
    def uncovered: Vector[String] =
      entries.reverse.find(e => e.kind == Kind.Model && e.status == Status.Proved) match {
        case None => Vector.empty
        case Some(model) => entries.filter(e => e.kind == Kind.Axiom && e.status == Status.Asserted && !model.covers.contains(e.name)).map(_.name)
      }

    def unspent: Vector[String] = {
      val spent = entries.flatMap(_.price.toVector.flatMap(_.domain)).toSet
      entries.filter(e => e.kind == Kind.Axiom && e.status == Status.Asserted && !spent.contains(e.name)).map(_.name)
    }

    /** The report as a reader reads it. */
    def render: String = {
      def priced(price: Price): Vector[String] = price.lines("this document").map("  " + _)
      def problem(p: Problem): Vector[String] = s"  line ${p.line}: ${p.reason}" +: p.detail.map("    " + _)
      def entry(e: Entry): Vector[String] = {
        val head = s"line ${e.line}: ${e.kind.word} ${e.name}: ${e.status.toString.toLowerCase}"
        val body =
          if (e.kind == Kind.Datatype && e.status == Status.Defined) Vector(s"  ${e.statement}", s"  facts: ${e.provides.map(_._1).mkString(", ")}")
          else if (e.kind == Kind.Type || e.kind == Kind.Constant) Vector(s"  ${e.statement}").filter(_ => e.status == Status.Declared)
          else if (e.kind == Kind.Model) Vector(s"  ${e.statement}").filter(_ => e.status == Status.Proved)
          else if (e.status == Status.Proved || e.status == Status.Defined || e.status == Status.Asserted) s"  |- ${e.statement}" +: e.price.toVector.flatMap(priced)
          else Vector.empty
        (head +: body) ++ e.problems.flatMap(problem)
      }
      val proved = entries.count(_.status == Status.Proved)
      val defined = entries.count(_.status == Status.Defined)
      val failed = entries.count(e => e.status == Status.Incomplete || e.status == Status.Refused)
      val declared = entries.count(_.status == Status.Declared)
      val asserted = entries.count(_.status == Status.Asserted)
      val domain = (if (declared > 0) s", $declared declared" else "") + (if (asserted > 0) s", $asserted asserted" else "")
      val unspentLine = (if (unspent.nonEmpty) Vector(s"axioms no theorem spends: ${unspent.mkString(", ")}") else Vector.empty) ++
        coherence.toVector ++
        (if (uncovered.nonEmpty) Vector(s"no model covers ${uncovered.mkString(", ")}, declared after the last one") else Vector.empty)
      val summary = s"${entries.size} declarations: $proved proved, $defined defined$domain, $failed not proved" +
        (if (syntax.nonEmpty) s", ${syntax.size} syntax errors" else "") +
        (if (imports.nonEmpty) s", ${imports.size} import problems" else "")
      def imported(p: Problem): Vector[String] =
        Vector(s"line ${p.line}: import: ${p.reason}") ++ p.next.map(n => s"  try: $n").toVector
      (syntax.map(e => s"line ${e.line}: syntax: ${e.reason}") ++ imports.flatMap(imported) ++ entries.flatMap(entry) ++ unspentLine :+ summary)
        .mkString("\n")
    }

    /**
     * The report as structured data, for a program reading it rather than a person.
     *
     * A field with nothing in it is left out rather than written empty, so a reader asks whether a
     * key is present, which is the same question for every optional field here.
     */
    def json: String = {
      def string(text: String): String =
        "\"" + text.flatMap {
          case '"' => "\\\""
          case '\\' => "\\\\"
          case '\n' => "\\n"
          case '\r' => "\\r"
          case '\t' => "\\t"
          case c if c < ' ' => f"\\u${c.toInt}%04x"
          case c => c.toString
        } + "\""
      def strings(values: Vector[String]): String = values.map(string).mkString("[", ",", "]")
      def obj(fields: (String, Option[String])*): String =
        fields.collect { case (key, Some(value)) => s"${string(key)}:$value" }.mkString("{", ",", "}")
      def refuted(r: Refuted): String = obj("kind" -> Some(string(r.kind)), "message" -> Some(string(r.reason)))
      def problem(p: Problem): String =
        obj("line" -> Some(p.line.toString), "message" -> Some(string(p.reason)), "next" -> p.next.map(string),
          "goal" -> p.goal.map(string), "refutation" -> p.refuted.map(refuted))
      def price(p: Price): String =
        obj("axioms" -> Some(strings(p.axioms)), "facts" -> Some(strings(p.facts)), "document" -> Some(strings(p.document)),
          "inferences" -> Some(p.inferences.toString), "notes" -> Some(strings(p.notes)),
          "imported" -> Some(p.imported).filter(_.nonEmpty).map(strings),
          "domain" -> Some(p.domain).filter(_.nonEmpty).map(strings),
          "holdsForAny" -> Some(p.holdsForAny).filter(_.nonEmpty).map(strings))
      def entry(e: Entry): String =
        obj("name" -> Some(string(e.name)), "line" -> Some(e.line.toString), "kind" -> Some(string(e.kind.toString.toLowerCase)),
          "status" -> Some(string(e.status.toString.toLowerCase)), "statement" -> Some(string(e.statement)),
          "price" -> e.price.map(price), "problems" -> Some(e.problems.map(problem).mkString("[", ",", "]")),
          "goals" -> Some(e.goals).filter(_.nonEmpty).map(_.map(g => obj("line" -> Some(g.line.toString), "goal" -> Some(string(g.text))))
            .mkString("[", ",", "]")))
      val errors = syntax.map(e => obj("line" -> Some(e.line.toString), "message" -> Some(string(e.reason))))
      obj("ok" -> Some(ok.toString), "declarations" -> Some(entries.map(entry).mkString("[", ",", "]")),
        "syntax" -> Some(errors.mkString("[", ",", "]")),
        "imports" -> Some(imports).filter(_.nonEmpty).map(_.map(problem).mkString("[", ",", "]")),
        "unspent" -> Some(unspent).filter(_.nonEmpty).map(strings),
        "coherent" -> coherence.map(string))
    }
  }
}
