package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*
import garden.xeno.symbolum.logic.LogicError

/**
 * What stands before a document's own declarations, or before a session's next cell: a theory, and
 * what the documents imported put in it.
 *
 * == One function puts a document in, and it has one answer ==
 *
 * [[join]] gives this environment with one more document in it, or a [[Environment.Clash]] saying
 * why there is none. A document goes in whole: everything it declares is made in the theory and all
 * its facts are held, or nothing of it is. There is no third answer, in which it went in without one
 * of its declarations, and that answer is the defect this file replaced. From 7.0.10 to 7.0.17 the
 * checker dropped an imported declaration when an earlier import had used its name for something
 * else, a type after a constant or either after a theorem, and kept the axioms about it. Those were
 * then read about whatever still had the name, so a document that said all its colours were equal
 * and a document with two distinct colours, each coherent, proved `F` and were reported `ok`.
 * `docs/adr/0107` is the record.
 *
 * == A name is held in one of three spaces ==
 *
 * A type, a constant and a fact may have one name and are three things. So a name is compared only
 * with the names of its own space, and what holds it there is recorded with it, since the kernel
 * cannot say: a declared type or constant has no origin (`docs/adr/0008`, `docs/adr/0019`),
 * and neither has a type that is defined.
 *
 * == Two declarations of one name ==
 *
 * They are one when they are the same declaration of the same document, which is a document reached
 * by two roads, and when the importer says that they are. That second way is for `type` and
 * `constant`, which say nothing of what they declare: a definition, a datatype and an axiom do, and
 * two of them under one name are two things. What the importer has to say is in [[join]].
 *
 * == What the reader declares itself ==
 *
 * A document's own declarations come after its imports, and are refused by name against what is held
 * here. A session's cells come before and after, so `Environment.Reader.Session` says what the
 * session holds of its own: its facts by name, and its constants as every name of the theory that no
 * import brought. A cell extends an environment by extending those, and the holders are what
 * [[join]] alone writes.
 *
 * @param reader who reads in this environment, a document or a session, and what a session holds of
 *               its own beside what it imported
 */
final case class Environment private[tactics] (
  scope: Elaborate.Scope,
  imported: Environment.Imported,
  reader: Environment.Reader
) {
  import Document.Space
  import Elaborate.{Made, Status}
  import Environment.*

  /**
   * This environment with `done` in it, or why it cannot be.
   *
   * A name of `done` that is held already in its space is a clash, unless both declarations are a
   * `type` or a `constant`, they are alike, and the importer said that the name is shared. Where two
   * documents declare it, the import of one of them has to say so, whichever it is: there is nothing
   * else it could be shared with. Where three or more do, every one of their imports has to. Two that
   * say it may be sharing it with each other, and then a third that nobody spoke of, and that declares
   * the name for something of its own, would be taken for one of them. They are counted among all the
   * reader takes, which `sharing` knows, and not among those that are in: with the third still to
   * come, the first two would be let in on one line that may be about the third.
   *
   * `sharing` is what the import that brings `done` says is shared, or every such import together. A
   * document that is in already is not made twice: what is new is what is said of it.
   *
   * What comes out is asked, of the kernel's theory and not of the holders, whether it has everything
   * `done` declared, as what `done` declared it as. Nothing above should leave that false, and a
   * `join` in which something did would be the defect this file replaced, told where it happens.
   */
  def join(elaborate: Elaborate, done: Workspace.Done, sharing: Sharing): Either[Clash, Environment] =
    if (imported.documents.contains(done.name)) Right(copy(imported = imported.saying(done.name, sharing)))
    else {
      val entries = done.report.entries.filter(entry => Status.accepted(entry.status))
      val unmade = entries.collect { case entry if entry.status != Status.Proved && entry.made.isEmpty => Conflict.Unmade(entry.name) }
      val met = entries.flatMap(entry => entry.made.map(made => (entry.name, made, meet(done.name, entry.name, made, sharing))))
      val facts = Workspace.facts(done).flatMap { case (fact, _) => holding(fact).map(Conflict.Fact(fact, _)) }
      val conflicts = unmade ++ facts ++ met.flatMap(_._3.left.toOption)
      if (conflicts.nonEmpty) Left(Clash(done.name, conflicts))
      else
        met.collect { case (name, made, Right(Meeting.New)) => name -> made }
          .foldLeft[Either[Clash, Elaborate.Scope]](Right(scope)) { case (acc, (name, made)) =>
            acc.flatMap(here => elaborate.make(here, made).left.map(error =>
              Clash(done.name, Vector(Conflict.Refused(name, made, error, here)))))
          }
          .flatMap { wider =>
            val lost = met.collect { case (name, made, _) if !holds(wider.theory, made) => Conflict.Lost(name, made) }
            if (lost.nonEmpty) Left(Clash(done.name, lost))
            else Right(copy(scope = wider, imported = imported.holding(done, met.map(_._2), sharing)))
          }
    }

  /** This environment without `done`, whose names are missing from it, so a proof using one is told where it is. */
  def without(done: Workspace.Done): Environment = copy(imported = imported.lacking(done))

  /** What a declaration of `document`, which is coming in, finds under the names it takes. */
  private def meet(document: String, name: String, made: Made, sharing: Sharing): Either[Conflict, Meeting] = {
    val found = made.takes.map(taken => taken -> imported.holders.getOrElse(taken, Vector.empty))
    val met = found.filter(_._2.nonEmpty)
    // Names the theory has and no import brought, which are a session's own cells'. A document has
    // none: each document it imports was read over the chain it is read over.
    val own = found.collect { case (taken, Vector()) if has(taken) => taken }
    (made.stated, met) match {
      case (_, Vector()) if own.isEmpty => Right(Meeting.New)
      case (true, Vector((taken, holders))) if holders.forall(_.made.stated) =>
        val silent = holders.filterNot(_.said).map(_.document) ++ Option.unless(sharing.says(taken))(document)
        val several = holders.size > 1 || sharing.several(taken)
        val unsaid = if (several) silent.nonEmpty else silent.size > 1
        if (unsaid && sharing.unclear(taken._2)) Left(Conflict.Unclear(taken._2))
        else if (unsaid) Left(Conflict.Unsaid(taken, holders.map(_.document), silent, several))
        else if (holders.exists(_.made != made)) Left(Conflict.Unlike(taken, holders.map(_.document)))
        else Right(Meeting.Same)
      case _ =>
        Left(Conflict.Taken(name, made,
          met.flatMap { case (taken, holders) => holders.map(holder => Taking(Some(holder.document), holder.made.participle, taken)) } ++
            own.map(Taking(None, "", _))))
    }
  }

  private def has(name: (Space, String)): Boolean = name match {
    case (Space.Type, written) => scope.theory.typeOperators.contains(written)
    case (Space.Constant, written) => scope.theory.constants.contains(written)
  }

  /** Who holds a fact of this name: a document, or nothing named where the session does. */
  private def holding(fact: String): Option[Option[String]] =
    imported.facts.get(fact).map(held => Some(held.document)).orElse(reader match {
      case Reader.Session(facts) if facts.exists(_._1 == fact) => Some(None)
      case _ => None
    })
}

object Environment {
  import Document.Space
  import Elaborate.{Kind, Made, Problem, Status}

  /** Who reads in an environment, which decides how a refusal speaks of it. */
  enum Reader {
    case Document

    /** A session, with the facts its own cells gave it. */
    case Session(facts: Vector[(String, Kernel.Thm)])
  }

  /** Whether `theory` has what `made` declares, and as what it declares: a type declared is not one the theory defines. */
  private def holds(theory: Theory, made: Made): Boolean = made match {
    case Made.Opaque(name) => theory.typeOperators.contains(name) && !carved(theory).contains(name)
    case Made.Declared(name, ty) => theory.constants.get(name).contains(ty) && !theory.origins.contains(name)
    case Made.Constant(name, body) => theory.origins.get(name).contains(body)
    case Made.Recursive(_, name, _, _) => theory.origins.contains(name)
    case Made.Inductive(specification) =>
      carved(theory).contains(specification.typeName) && specification.constructors.forall(one => theory.origins.contains(one.name))
    case Made.Asserted(_, proposition) => theory.axioms.contains(proposition)
  }

  /**
   * The types `theory` defines, out of a predicate on another. The kernel keeps the predicate as the
   * origin of the two constants between the types, which have no definition, and it is on the type the
   * new one is carved out of: the other type of either constant is the one defined.
   */
  private def carved(theory: Theory): Set[String] =
    theory.origins.view.filterKeys(!theory.definitions.contains(_)).flatMap { case (name, predicate) =>
      for {
        between <- theory.constants.get(name)
        (from, to) <- Type.destFun(between)
        (whole, _) <- Type.destFun(Term.typeOf(predicate))
        carved <- (if (from == whole) to else from) match {
          case TyApp(operator, _) => Some(operator)
          case _ => None
        }
      } yield carved
    }.toSet

  /** What a declaration found: names nobody holds, or the same declaration, which is not made again. */
  private enum Meeting {
    case New, Same
  }

  /** What holds a name: the document, the declaration that took it, and whether its import says the name is shared. */
  final case class Holder(document: String, made: Made, said: Boolean)

  /**
   * What the documents imported put before a reader: the names they hold, their theorems, and what
   * of theirs is not here. The constructor is private, so one is made by `Environment.join` and by
   * nothing else.
   *
   * `failures` are the declarations of those documents that did not check, kept so that a proof
   * citing one is told that it failed rather than that the name does not exist, as it is inside one
   * document. A document left out is there too, every fact of it.
   */
  final case class Imported private[Environment] (
    /** The documents in, in the order they went in. */
    documents: Vector[String],
    /** Who holds each type and each constant. A fact's holder is with the fact. */
    holders: Map[(Space, String), Vector[Holder]],
    facts: Map[String, Imported.Fact],
    failures: Map[String, Imported.Failure],
    /** The names a claim may write that a document declared and this environment does not have; see `Elaborate.missing`. */
    missing: Map[String, Imported.Failure]
  ) {

    /** `done` in, with what `Environment.join` made of it or found the same. That is the one caller, and it has compared the names. */
    private[Environment] def holding(done: Workspace.Done, declared: Vector[Made], sharing: Sharing): Imported = {
      val taken = declared.flatMap(made => made.takes.map(name => name -> Holder(done.name, made, sharing.says(name))))
      new Imported(
        documents :+ done.name,
        taken.foldLeft(holders) { case (acc, (name, holder)) => acc.updated(name, acc.getOrElse(name, Vector.empty) :+ holder) },
        facts ++ Workspace.facts(done),
        // Where two failed under one name a proof is told of the first. These are words for a refusal:
        // a declaration that was not accepted holds no name.
        failed(done).toMap ++ failures,
        absent(done).toMap ++ missing
      )
    }

    /** What an import that reaches `document`, in already, says of its names. */
    private[Environment] def saying(document: String, sharing: Sharing): Imported =
      copy(holders = holders.map { case (name, held) =>
        name -> held.map(holder => if (holder.document == document && sharing.says(name)) holder.copy(said = true) else holder)
      })

    /** None of `done`: every name of it told as left out, and what had failed in it told as it is where it goes in. */
    private[Environment] def lacking(done: Workspace.Done): Imported = {
      val left = done.report.entries.map(entry => entry -> Imported.Failure(done.name, entry.line, leftOut = true))
      copy(
        failures = failed(done).toMap ++ left.flatMap { case (entry, where) => entry.facts.map(fact => fact._1 -> where) } ++ failures,
        missing = absent(done).toMap ++ left.flatMap { case (entry, where) => entry.made.toVector.flatMap(_.gives).map(_ -> where) } ++ missing
      )
    }

    /** What a proof could have cited of `done` had it checked there. */
    private def failed(done: Workspace.Done): Vector[(String, Imported.Failure)] =
      done.report.entries.filter(entry => !Status.accepted(entry.status) && citable(entry.kind))
        .map(entry => entry.name -> Imported.Failure(done.name, entry.line))

    /** The names a claim may write that `done` would have given, had their declarations checked there. */
    private def absent(done: Workspace.Done): Vector[(String, Imported.Failure)] =
      done.parsed.declarations.zip(done.report.entries).flatMap { case (declaration, entry) =>
        Elaborate.missing(entry, declaration).map(_ -> Imported.Failure(done.name, entry.line))
      }

    /** The facts under the document that holds each, documents in the order they went in. */
    def byDocument: Vector[(String, Map[String, Kernel.Thm])] =
      documents.map(name => name -> facts.collect { case (fact, held) if held.document == name => fact -> held.theorem })

    /** Whether a proof could have cited it: a type and a constant are not cited. */
    private def citable(kind: Kind): Boolean = kind match {
      case Kind.Definition | Kind.Datatype | Kind.Theorem | Kind.Axiom => true
      case Kind.Type | Kind.Constant | Kind.Model => false
    }
  }

  object Imported {

    /** A theorem or a defining equation of an imported document, and whether it is in the simp set. */
    final case class Fact(document: String, theorem: Kernel.Thm, simp: Boolean = false)

    /** A declaration of an imported document that is not here, on its line there: it did not check, or the document is left out. */
    final case class Failure(document: String, line: Int, leftOut: Boolean = false)

    /** Nothing imported. */
    val none: Imported = new Imported(Vector.empty, Map.empty, Map.empty, Map.empty, Map.empty)
  }

  /**
   * What import lines say is shared. `unclear` are the names written alone that are both a type and a
   * constant there is more than one of: `sharing owner` says one of the two and not which, so it
   * stands for neither, and `sharing type owner` is how to say it. `several` are the names that more
   * than two of the documents a reader takes declare, whether a line says them or not.
   */
  final case class Sharing(names: Set[(Space, String)], unclear: Set[String], several: Set[(Space, String)] = Set.empty) {
    def says(name: (Space, String)): Boolean = names.contains(name)
    def ++(other: Sharing): Sharing = Sharing(names ++ other.names, unclear ++ other.unclear, several ++ other.several)
  }

  object Sharing {
    val nothing: Sharing = Sharing(Set.empty, Set.empty)

    /**
     * The names after one `sharing`, read against the documents its import brings and against `all`
     * that a reader takes. A name alone is the type or the constant of it that two of them declare
     * and, where none is declared twice yet, whichever this import brings.
     */
    def of(written: Vector[String], brought: Vector[Workspace.Done], all: Vector[Workspace.Done]): Sharing =
      written.foldLeft(Sharing(Set.empty, Set.empty, declared(all).filter(_._2 > 2).keySet)) { (acc, one) =>
        val here = stated(one, brought).keySet
        val twice = here.intersect(repeated(one, all))
        val meant = if (twice.nonEmpty) twice else here
        if (meant.size > 1) acc.copy(unclear = acc.unclear ++ meant.map(_._2)) else acc.copy(names = acc.names ++ meant)
      }

    /** Of the names after one `sharing`, those nothing its import brings declares. */
    def absent(written: Vector[String], brought: Vector[Workspace.Done]): Vector[String] = written.filter(stated(_, brought).isEmpty)

    /** Of the names after one `sharing`, those that no two of `all` declare, one of them brought by its import. */
    def alone(written: Vector[String], brought: Vector[Workspace.Done], all: Vector[Workspace.Done]): Vector[String] =
      written.filter(one => stated(one, brought).keySet.intersect(repeated(one, all)).isEmpty)

    /** Every type and constant that `documents` only state, with how many times. */
    private def declared(documents: Vector[Workspace.Done]): Map[(Space, String), Int] =
      documents.flatMap(_.report.entries.flatMap(_.made)).filter(_.stated).flatMap(_.takes).groupMapReduce(identity)(_ => 1)(_ + _)

    /** Those that `written`, one name after a `sharing`, says. */
    private def stated(written: String, documents: Vector[Workspace.Done]): Map[(Space, String), Int] =
      Document.shared(written).fold(Map.empty[(Space, String), Int]) { case (space, name) =>
        declared(documents).filter { case ((one, known), _) => known == name && space.forall(_ == one) }
      }

    private def repeated(written: String, documents: Vector[Workspace.Done]): Set[(Space, String)] =
      stated(written, documents).filter(_._2 > 1).keySet
  }

  /** One name a declaration takes and somebody has: the document, or nothing for the session, what it did to it, and the name. */
  final case class Taking(document: Option[String], participle: String, name: (Space, String))

  /** One reason a document cannot go in. */
  enum Conflict {

    /** A fact held already, by a document or, where none is given, by the session. */
    case Fact(name: String, holder: Option[String])

    /**
     * A `type` or a `constant` that others declare, and the documents among all of them that no import
     * says it is shared for. `several` where more than two of those the reader takes declare it.
     */
    case Unsaid(name: (Space, String), others: Vector[String], silent: Vector[String], several: Boolean)

    /** The same, shared, and declared at another type. */
    case Unlike(name: (Space, String), others: Vector[String])

    /** The same, with a `sharing` that does not say whether it is the type or the constant. */
    case Unclear(name: String)

    /** A declaration one of whose names somebody has, and one of the two says what the name is. */
    case Taken(name: String, made: Made, by: Vector[Taking])

    /** A declaration the kernel does not take, whose names nobody is known to have. */
    case Refused(name: String, made: Made, error: LogicError, scope: Elaborate.Scope)

    /** A declaration that says nothing of what it made, and so cannot be made again. */
    case Unmade(name: String)

    /** A declaration that went in and that the theory does not have: a defect of `Environment.join` and of no document. */
    case Lost(name: String, made: Made)
  }

  /** What to do about a refusal that no document can cause. */
  private val Defect: String = "no document is at fault: this is a defect of the program, to be reported with the documents"

  /** Why a document cannot go in: every reason, in the order it declares them. */
  final case class Clash(document: String, conflicts: Vector[Conflict]) {

    /**
     * The conflicts as problems of the import on `line`, which is `import via`.
     *
     * The names nobody said were shared are one problem, since one line is what puts them right. A
     * declaration is told apart from its facts only where that says more than they do: `define X`
     * clashing with `define X` is one thing to a reader, the fact `X` and the constant `X`. A document
     * is told of the fact, which it cites, and a session of the definition, which is what it ran.
     */
    def problems(line: Int, via: String, reader: Reader): Vector[Problem] = {
      val facts = conflicts.collect { case Conflict.Fact(name, holder) => (holder, name) }.toSet
      val made = conflicts.collect { case Conflict.Taken(name, _, _) => name }.toSet
      val unsaid = conflicts.collect { case one: Conflict.Unsaid => one }
      // `type owner` and not `owner` where the reader would otherwise be told to write what says neither.
      def written(name: (Space, String)): String =
        if (unsaid.count(_.name._2 == name._2) > 1) s"${name._1.word} ${name._2}" else name._2
      // Two documents need one line, and more need one each, so the two are told apart.
      val (more, pairs) = unsaid.partition(_.several)
      val together = Vector(pairs, more).filter(_.nonEmpty).map { some =>
        val names = some.map(one => written(one.name)).mkString(", ")
        val two = !some.head.several
        val silent = some.flatMap(_.silent).distinct
        Problem(line, s"$names ${if (some.size == 1) "is" else "are"} declared by $document and by ${before(some.flatMap(_.others))}; " +
          s"a declared name has no origin, so ${if (two) "the two" else "all of them"} are one whatever each meant",
          Some(
            if (two) s"rename it in one of them, or write `import $via sharing $names` where both mean one"
            else s"rename it in one of them or, where all of them mean one, write `sharing $names` on every import that brings one: " +
              s"nothing says it of ${silent.mkString(", ")}" + (reader match {
                case Reader.Session(_) => "; a document this session holds is imported again to say it"
                case Reader.Document => ""
              })), None)
      }
      def refused(name: String, made: Made, why: String): Problem =
        Problem(line, s"$name, ${made.participle} in $document, cannot be ${made.participle} ${place(reader)}: $why",
          Some("one of them has to rename it"), None)
      val others = conflicts.flatMap {
        case _: Conflict.Unsaid => None
        case Conflict.Fact(name, holder) =>
          reader match {
            case Reader.Session(_) =>
              Option.unless(made.contains(name))(
                Problem(line, s"$name, declared in $document, is a name this session already holds", Some("one of them has to rename it"), None))
            case Reader.Document =>
              Some(Problem(line, s"$name is declared in both ${holder.getOrElse("this document")} and $document, which this document imports",
                Some("one of them has to rename it"), None))
          }
        case Conflict.Unlike(name, holders) =>
          Some(Problem(line, s"${name._2} is shared and declared differently by $document and by ${before(holders)}",
            Some("one of them has to rename it: documents that share a name declare it alike"), None))
        case Conflict.Unclear(name) =>
          Some(Problem(line, s"`sharing $name` does not say which, the type $name or the constant $name: `import $via` brings both",
            Some(s"write `sharing type $name`, `sharing constant $name`, or both"), None))
        case Conflict.Taken(_, _, by) if reader == Reader.Document && by.forall(one => facts.contains(one.document -> one.name._2)) => None
        case Conflict.Taken(name, made, by) => Some(refused(name, made, held(by)))
        case Conflict.Refused(name, made, error, scope) => Some(refused(name, made, error.render(scope.show)))
        case Conflict.Lost(name, made) =>
          Some(Problem(line, s"$name, ${made.participle} in $document, is not what the theory has under that name once it is imported",
            Some(Defect), None))
        case Conflict.Unmade(name) => Some(Problem(line, s"$document: $name is accepted and says nothing of what it made", Some(Defect), None))
      }
      together ++ others.distinct
    }

    /** Who has the names, each once: `Data has defined the type colour and the constants mk_colour, RED`. */
    private def held(by: Vector[Taking]): String =
      by.map(one => (one.document, one.participle)).distinct.map { case (holder, participle) =>
        val names = by.filter(one => one.document == holder && one.participle == participle).map(_.name)
        val spaces = Space.values.toVector.flatMap { space =>
          val here = names.filter(_._1 == space).map(_._2)
          Option.when(here.nonEmpty)(s"the ${space.word}${if (here.size == 1) "" else "s"} ${here.mkString(", ")}")
        }
        s"${holder.fold("this session has")(document => s"$document has $participle")} ${spaces.mkString(" and ")}"
      }.mkString(", and ")
  }

  private def place(reader: Reader): String = reader match {
    case Reader.Document => "here"
    case Reader.Session(_) => "in this session"
  }

  private def before(documents: Vector[String]): String = documents.distinct match {
    case Vector(one) => s"a document imported before it, $one"
    case several => s"documents imported before it, ${several.mkString(", ")}"
  }
}
