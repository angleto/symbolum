package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.kernel.*

/**
 * Documents that import each other, checked in the order their imports put them in.
 *
 * A document names what it builds on with `import NAME`, and this resolves the name through
 * `source`, which answers the text of the document of that name or nothing. The checker reads files
 * from the directory of the document it was given; the publication module reads its own documents.
 * Neither decision is made here, which is why the source is a function.
 *
 * == What a document sees ==
 *
 * Exactly what it imports, directly or through another import: the definitions of those documents,
 * made again in the theory it is read in, and their theorems as facts it may cite. A document it
 * does not import is not visible to it, even when it was checked earlier, so what a document cites
 * is a function of its own imports and never of the order somebody happened to check things in.
 * That is why each document gets a theory of its own rather than one theory growing as documents
 * are checked: one growing theory would let a document use a constant of any document checked
 * before it, and its imports would stop saying what it rests on.
 *
 * What the publication module needs on top of this, one theory holding every published document so
 * that a name defined twice is refused by the kernel, it builds from the same reports.
 *
 * == Recovery ==
 *
 * As inside a document: a problem is reported where it is and everything else is still checked. An
 * import naming no document, or closing a cycle, is a problem of the importing document's imports
 * and is left out of what it sees. An imported document that does not check is a problem too, and
 * what that document did prove is still seen, so the importer's proofs are checked against the facts
 * they were written to use, and a proof citing one of its failed declarations is told it failed.
 *
 * == A development beside the chain ==
 *
 * A name no document answers may be a development beside the chain, `import Collatz`: see
 * [[Developments]] and `docs/adr/0097`. It enters as the report of a document does, so everything
 * below treats it as one, and a document of its name is read instead of it.
 */
final class Workspace(elaborate: Elaborate, val source: String => Option[String], developments: Developments) {
  import Workspace.*
  import Elaborate.{Problem, Report}
  import Environment.Sharing

  /** A workspace whose documents may import every development registered. */
  def this(elaborate: Elaborate, source: String => Option[String]) = this(elaborate, source, elaborate.developments)

  /**
   * Check the documents named, and every document they import, each after what it imports.
   *
   * The result holds every document reached, in the order checked: a document comes after
   * everything it imports, and documents with no order between them come in the order they were
   * first reached, so the result is a function of the names given and the texts.
   *
   * `known` is what was checked before and is held already, by a notebook's session. It comes first in
   * the result, and none of it is read or checked again: a document edited since would otherwise answer
   * a later import with axioms the holder never took.
   */
  def check(names: Vector[String], known: Checked = Checked.nothing): Checked = {
    val (read, seen) = reach(names, known)
    val order = sorted(read, seen).filter(name => known.find(name).isEmpty)
    order.foldLeft(known) { (checked, name) =>
      read(name) match {
        case None => checked
        case Some(Read.Development) =>
          developments.get(name).fold(checked)(report => checked.add(Done(name, Read.Development.parsed, report)))
        case Some(Read.Text(parsed)) =>
          val (environment, problems) = this.environment(name, parsed, read, checked)
          val report = elaborate.check(parsed, environment)
          checked.add(Done(name, parsed, report.copy(imports = problems ++ report.imports)))
      }
    }
  }

  /**
   * Every document reached from `names` through imports, read, or nothing where no text answered,
   * and the order they were first reached in, which is what breaks ties when they are sorted.
   */
  private def reach(names: Vector[String], known: Checked): (Map[String, Option[Read]], Vector[String]) = {
    @annotation.tailrec
    def go(pending: List[String], found: Map[String, Option[Read]], seen: Vector[String]): (Map[String, Option[Read]], Vector[String]) =
      pending match {
        case Nil => (found, seen)
        case name :: rest if found.contains(name) => go(rest, found, seen)
        case name :: rest =>
          val parsed = known.find(name).map(done => Read.Text(done.parsed))
            .orElse(source(name).map(text => Read.Text(Document.read(text))))
            .orElse(Option.when(developments.contains(name))(Read.Development))
          val next = parsed.toList.flatMap(_.parsed.imports.map(_.name))
          go(rest ++ next, found + (name -> parsed), seen :+ name)
      }
    go(names.toList, Map.empty, Vector.empty)
  }

  /**
   * The documents in an order where each comes after what it imports. A document on a cycle is put
   * after the documents outside it, and the cycle is reported by `environment`, which is where the
   * import that closes it is.
   */
  private def sorted(read: Map[String, Option[Read]], seen: Vector[String]): Vector[String] = {
    val imports: Map[String, Vector[String]] =
      read.map { case (name, parsed) => name -> parsed.toVector.flatMap(_.parsed.imports.map(_.name)).filter(read.contains) }
    @annotation.tailrec
    def go(done: Vector[String], left: Vector[String]): Vector[String] =
      if (left.isEmpty) done
      else
        left.find(name => imports(name).forall(done.contains)) match {
          case Some(ready) => go(done :+ ready, left.filterNot(_ == ready))
          case None => done ++ left
        }
    go(Vector.empty, seen)
  }

  /**
   * What `name` sees, and the problems of its imports.
   *
   * Every document its usable imports bring goes in through [[Environment.join]], in the order they
   * were checked. One that cannot go in is left out whole, and so is every document built on it: what
   * a document proved is about what it was read with, and half of it would be about something else.
   */
  private def environment(
    name: String,
    parsed: Document.Parsed,
    read: Map[String, Option[Read]],
    checked: Checked
  ): (Environment, Vector[Problem]) = {
    val problems = parsed.imports.flatMap { taken =>
      if (taken.name == name)
        Some(Problem(taken.line, s"$name imports itself", Some("remove the import"), None))
      else if (read.get(taken.name).forall(_.isEmpty))
        Some(Problem(taken.line, s"no document named ${taken.name}", Some((s"the import looks for ${taken.name}.sym beside this document" +:
          developments.broken.map(why => s"a development registered for import could not be loaded: $why")).mkString("; ")), None))
      else if (closure(taken.name, read).contains(name))
        Some(Problem(taken.line, s"${taken.name} imports $name, directly or through another import, so the two form a cycle",
          Some("a cycle has no order to check its documents in; move what both need into a third document they both import"), None))
      else
        checked.find(taken.name).filterNot(_.report.ok).map(done =>
          if (read(taken.name).contains(Read.Development))
            Problem(taken.line, done.report.imports.map(_.reason).mkString("; "), None, None)
          else
            Problem(taken.line, s"${taken.name} does not check, so only what it did prove is imported",
              Some(s"check ${taken.name} on its own and repair it"), None))
    }
    // The imports that resolved and close no cycle, each with the documents it brings.
    val brought = parsed.imports
      .filter(taken => taken.name != name && read.get(taken.name).exists(_.isDefined) && !closure(taken.name, read).contains(name))
      .map(taken => taken -> checked.reached(taken.name))
    val all = checked.done.filter(done => brought.exists(_._2.contains(done)))
    val (environment, clashes, _) =
      all.foldLeft((elaborate.start, Vector.empty[Problem], Set.empty[String])) { case ((here, clashing, out), done) =>
        // Said of it by every import that brings it, and told on the line of the first.
        val by = brought.filter(_._2.contains(done))
        val (line, via) = (by.head._1.line, by.head._1.name)
        val sharing = by.map { case (taken, documents) => Sharing.of(taken.sharing, documents, all) }.reduce(_ ++ _)
        checked.reached(done.name).map(_.name).filter(out.contains) match {
          case Vector() =>
            here.join(elaborate, done, sharing) match {
              case Right(wider) => (wider, clashing, out)
              case Left(clash) => (here.without(done), clashing ++ clash.problems(line, via, Environment.Reader.Document), out + done.name)
            }
          case missing =>
            (here.without(done), clashing :+ Problem(line,
              s"${done.name} is built on ${missing.mkString(", ")}, which cannot be imported here, so it is left out too", None, None), out + done.name)
        }
      }
    // Consent to nothing, which a misspelt name reads as. Asked once every document is in: a name
    // may be declared twice by documents one of which was left out for another reason.
    val idle =
      if (problems.nonEmpty || clashes.nonEmpty) Vector.empty
      else brought.flatMap { case (taken, documents) =>
        Sharing.alone(taken.sharing, documents, all).map(name =>
          Problem(taken.line, s"`sharing $name` shares nothing: no two documents imported here declare a type or a constant of that name, one of them brought by `import ${taken.name}`",
            Some("take the name out, or write it as they declare it"), None))
      }
    (environment, problems ++ clashes ++ idle)
  }

  /** Every document `name` imports, directly or through another import, among those read. */
  private def closure(name: String, read: Map[String, Option[Read]]): Set[String] = {
    @annotation.tailrec
    def go(pending: List[String], found: Set[String]): Set[String] =
      pending match {
        case Nil => found
        case next :: rest =>
          val more = read.get(next).flatten.toList.flatMap(_.parsed.imports.map(_.name)).filterNot(found.contains)
          go(rest ++ more, found ++ more)
      }
    go(List(name), Set.empty)
  }
}

object Workspace {
  import Elaborate.Status
  import Environment.Imported

  /** What answered a name: a document's text, read, or a development beside the chain, which imports nothing. */
  private enum Read(val parsed: Document.Parsed) {
    case Text(document: Document.Parsed) extends Read(document)
    case Development extends Read(Document.Parsed(Vector.empty, Vector.empty))
  }

  /** One document checked: its name, what was read, and the report. */
  final case class Done(name: String, parsed: Document.Parsed, report: Elaborate.Report)

  /** The facts `done` gives whoever takes it, each by its name and as a citation of it. */
  def facts(done: Done): Vector[(String, Imported.Fact)] =
    done.report.entries.filter(entry => Status.accepted(entry.status)).flatMap(entry =>
      entry.facts.map { case (fact, theorem) => fact -> Imported.Fact(done.name, Kernel.cite(fact, theorem), entry.simp.contains(fact)) })

  /** Every document checked, in the order they were checked. */
  final case class Checked(done: Vector[Done]) {
    def add(one: Done): Checked = copy(done = done :+ one)
    def find(name: String): Option[Done] = done.find(_.name == name)

    /** The document of that name and every one it imports, directly or through another, in the order they were checked. */
    def reached(name: String): Vector[Done] = {
      @annotation.tailrec
      def go(pending: List[String], found: Set[String]): Set[String] = pending match {
        case Nil => found
        case next :: rest if found.contains(next) => go(rest, found)
        case next :: rest => go(find(next).toList.flatMap(_.parsed.imports.map(_.name)) ++ rest, found + next)
      }
      val names = go(List(name), Set.empty)
      done.filter(one => names.contains(one.name))
    }

    /** Every document checks and every import resolved. */
    def ok: Boolean = done.forall(_.report.ok)
  }

  object Checked {

    /** No document checked yet. */
    val nothing: Checked = Checked(Vector.empty)
  }

  /** The documents of a directory, each read from `NAME.sym` there. */
  def directory(elaborate: Elaborate, path: java.nio.file.Path): Workspace =
    new Workspace(elaborate, name => {
      val file = path.resolve(s"$name.sym")
      if (Document.DocumentName.matches(name) && java.nio.file.Files.isRegularFile(file))
        Some(java.nio.file.Files.readString(file))
      else None
    })
}
