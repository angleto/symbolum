package garden.xeno.symbolum.tactics

import garden.xeno.symbolum.logic.Depth

/**
 * A proof document as it is written: declarations, structured proofs, and where each one stands.
 *
 * This is the syntax of `docs/adr/0070` and nothing else. It reads text into a tree whose nodes carry
 * the line they were written on, and it decides nothing about terms, which stay strings here and are
 * read by the term parser at the point the elaborator knows which variables are fixed. Keeping the two
 * apart is what lets a proof write `n + 0 = n` after `fix n` and mean the `n` it fixed.
 *
 * == The shape ==
 *
 * {{{
 * define double := \x:num. x + x
 *
 * theorem ADD_ZERO_LEFT : !n:num. 0 + n = n
 * proof
 *   fix n
 *   induction n
 *   case zero:
 *     by arith
 *   case succ m ih:
 *     calc 0 + SUC m = SUC (0 + m) by rewrite NUM_ADD_SUC
 *          _         = SUC m       by rewrite ih
 *   end
 * qed
 * }}}
 *
 * One step is one line. Blocks are delimited by keywords and never by indentation: `proof ... qed`
 * around a proof, `case LABEL names: ... end` around the branches of a step that splits. Indentation
 * is free and is there for the reader. The reason is in the ADR: a writer, and an LLM in particular,
 * gets indentation wrong more often than a keyword, and an indentation error that reparses as a
 * different proof is a mistake the reader cannot see.
 *
 * `--` starts a comment that runs to the end of the line, where it is at the start of the line or
 * after a space. The term language has no `--`; a subtraction of a negation is written `a - -b`.
 *
 * == Recovery ==
 *
 * A syntax error ends the declaration it is in and nothing else: the reader skips to the next line
 * that starts a declaration at the top level and carries on, and the error is reported with its line.
 * A document with one malformed theorem still has every other theorem read and checked, which is the
 * property a long development needs and the one a line-by-line session did not have.
 */
object Document {

  /**
   * A document: the documents it imports, what was read, and what could not be.
   *
   * The imports are apart from the declarations because they are not checked, they are resolved:
   * what an import means is decided by whoever holds the other documents, which is `Workspace`, and
   * a document read on its own has nothing to resolve them against.
   */
  final case class Parsed(declarations: Vector[Declaration], errors: Vector[Malformed], imports: Vector[Import] = Vector.empty)

  /** `import NAME`: the document of that name, whose definitions and theorems this one may use. */
  final case class Import(
    line: Int,
    name: String,
    /**
     * `import NAME sharing A, B`: the types and constants named are one with the ones of the same
     * name another import declares, rather than a clash. `Domain.composeSharing`, `docs/adr/0085`.
     */
    sharing: Vector[String] = Vector.empty
  )

  /** Text that does not read as the grammar, at a line, with what was expected there. */
  final case class Malformed(line: Int, reason: String)

  /** What can appear at the top level of a document. */
  enum Declaration(val line: Int) {

    /** `define NAME := TERM`, a conservative definition: it costs a name and no belief. */
    case Define(at: Int, name: String, body: String) extends Declaration(at)

    /**
     * `define NAME : TYPE`, then one equation per line, then `end`: a function defined by structural
     * recursion over a datatype, one equation per constructor.
     */
    case Recursive(at: Int, name: String, ty: String, equations: Vector[Equation], closed: Int) extends Declaration(at)

    /**
     * `datatype NAME = C1 | C2 T1 T2 | ...`, or `datatype NAME('a) = ...`, with the constructors on
     * the line or on lines after it that start with `|`. Each constructor is its name and the types
     * of its arguments, as text, a compound type in parentheses.
     */
    case Datatype(at: Int, name: String, parameters: Vector[String], constructors: Vector[Constructor]) extends Declaration(at)

    /** `theorem NAME : CLAIM`, with its proof; `theorem NAME [simp] : CLAIM` puts it in the simp set. */
    case Theorem(at: Int, name: String, claim: String, proof: Justification, simp: Boolean = false) extends Declaration(at)

    /**
     * `type NAME`: a type of the document's domain that nothing defines. It costs no belief, and
     * nothing can be proved about its values beyond what the axioms say. `docs/adr/0085`.
     */
    case Opaque(at: Int, name: String) extends Declaration(at)

    /** `constant NAME : TYPE`: a constant of the domain that nothing defines, an atom to every procedure. */
    case Constant(at: Int, name: String, ty: String) extends Declaration(at)

    /**
     * `axiom NAME : CLAIM`: asserted, not proved. It is what the document asks to be believed, and
     * every theorem that rests on it names it in its price.
     */
    case Axiom(at: Int, name: String, claim: String) extends Declaration(at)

    /**
     * `model`, an interpretation of every type and constant of the domain, a proof of every axiom
     * read through it, and `end`. What it shows is that the axioms can all hold together, which is
     * the one thing about a domain nothing else here can show. `docs/adr/0085`.
     */
    case Model(at: Int, types: Vector[Document.Model.Meaning], constants: Vector[Document.Model.Meaning], proofs: Vector[Document.Model.Proof], closed: Int)
      extends Declaration(at)
  }

  object Model {

    /** `type NAME := TYPE` or `constant NAME := TERM` inside a model. */
    final case class Meaning(line: Int, name: String, text: String)

    /** `axiom NAME by METHOD`, or `axiom NAME` and its proof, inside a model. */
    final case class Proof(line: Int, name: String, proof: Justification)
  }

  /** One equation of a recursive definition, as text, and its line. */
  final case class Equation(line: Int, text: String)

  /** One constructor of a datatype: its name and the types of its arguments, as text. */
  final case class Constructor(line: Int, name: String, arguments: Vector[String])

  /**
   * A fact where a method or a step names one: `F`, or a lemma applied to arguments, `L a (t) h`.
   *
   * The arguments are taken left to right, each by the shape the lemma has at that point: where it
   * is a universal, the argument is the term it is specialised at; where it is an implication, or a
   * universal whose argument is a fact of the proof rather than a variable, the argument is a fact
   * that discharges its first premise, the quantifiers in front instantiated by matching the premise
   * against it. `docs/adr/0084` is the decision.
   */
  final case class Fact(name: String, arguments: Vector[Argument]) {

    /** The fact as it was written, for a message to name it by. */
    def text: String = (name +: arguments.map(_.text)).mkString(" ")
  }

  object Fact {

    /** A fact named and applied to nothing. */
    def named(name: String): Fact = Fact(name, Vector.empty)
  }

  /** One argument of a [[Fact]]. */
  enum Argument {

    /**
     * A word: a name or a numeral. A term where the lemma is a universal, unless it names a fact of
     * the proof and no fixed variable; a fact where the lemma is an implication.
     */
    case Word(word: String)

    /** A term in parentheses, which is always a term. */
    case Written(term: String)

    def text: String = this match {
      case Word(word) => word
      case Written(term) => s"($term)"
    }
  }

  /** An equation `rewrite` uses: the fact, from left to right, or from right to left after `<-`. */
  final case class Rewriting(fact: Fact, reversed: Boolean) {
    def text: String = if (reversed) s"<- ${fact.text}" else fact.text
  }

  /** How a claim is established: one method on the same line, or a block of steps. */
  enum Justification {
    case By(line: Int, method: Method)
    case Block(line: Int, steps: Vector[Step], closed: Int)
  }

  /**
   * One step of a structured proof.
   *
   * The terminal steps are the ones that close the goal they are applied to: `by`, `show`, `calc`, and
   * the splitting steps, whose branches each close one of the goals they produce. The others change
   * the goal or add a fact and leave the rest of the block to finish the proof.
   */
  enum Step(val line: Int) {

    /** `fix x y`: the goal is `!x y. P`, and the proof goes on about fixed `x` and `y`. */
    case Fix(at: Int, names: Vector[String]) extends Step(at)

    /** `assume h k`: the goal is `A ==> B ==> C`, and the proof goes on with `h : A` and `k : B`. */
    case Assume(at: Int, names: Vector[String]) extends Step(at)

    /** `have h : P by M`, or with a block: `P` is proved here and is a fact from here on. */
    case Have(at: Int, name: String, claim: String, proof: Justification) extends Step(at)

    /** `show P by M`, or with a block, or `by M` with no claim: the goal is closed. */
    case Show(at: Int, claim: Option[String], proof: Justification) extends Step(at)

    /**
     * `obtain x y h from F`: `F` is `?x y. P x y`, and the proof goes on with fixed `x` and `y` and
     * `h : P x y`. One existential is opened per variable named.
     */
    case Obtain(at: Int, variables: Vector[String], hypothesis: String, from: Fact) extends Step(at)

    /** `cases h : P`, then `case pos:` with `h : P` and `case neg:` with `h : ~P`. */
    case Cases(at: Int, name: String, claim: String, branches: Vector[Branch]) extends Step(at)

    /** `cases h from F`, with `F : A \/ B`, then `case left:` with `h : A` and `case right:` with `h : B`. */
    case CasesFrom(at: Int, name: String, from: Fact, branches: Vector[Branch]) extends Step(at)

    /** `induction x [using LEMMA]`, then one branch per case of the induction principle. */
    case Induction(at: Int, variable: String, using: Option[String], branches: Vector[Branch]) extends Step(at)

    /** `split`: the goal is `A /\ B`, then `case left:` and `case right:`. */
    case Split(at: Int, branches: Vector[Branch]) extends Step(at)

    /** `left` or `right`: the goal is `A \/ B`, and the proof goes on with the side named. */
    case Choose(at: Int, left: Boolean) extends Step(at)

    /** `witness t`: the goal is `?x. P x`, and the proof goes on with `P t`. */
    case Witness(at: Int, term: String) extends Step(at)

    /**
     * `rewrite F, <- G`: the goal is rewritten with the equations named, and the proof goes on.
     * With `at h`, the fact `h` of the proof is rewritten instead and replaces the old one.
     */
    case Rewrite(at: Int, facts: Vector[Rewriting], inside: Option[String]) extends Step(at)

    /** `simp` or `simp [F, G]`: the goal is rewritten with the simp set, and the facts named, and the proof goes on. */
    case Simp(at: Int, facts: Vector[Fact]) extends Step(at)

    /**
     * `apply L`: the goal is an instance of what `L` concludes, and the proof goes on with what `L`
     * assumes. Branches numbered from 1 when it assumes more than one thing.
     */
    case Apply(at: Int, lemma: Fact, branches: Vector[Branch]) extends Step(at)

    /** `calc a = b by M` and then `_ = c by M` lines: a chain whose ends are the goal. */
    case Calc(at: Int, links: Vector[Link]) extends Step(at)
  }

  /** `case LABEL names:`, and the steps up to the next `case` or the `end` of the group. */
  final case class Branch(line: Int, label: String, names: Vector[String], steps: Vector[Step])

  /** One link of a `calc`: `claim` is written in full, the leading `_` already replaced. */
  final case class Link(line: Int, claim: String, method: Method)

  /** How one claim is settled at one step. */
  enum Method {

    /** `auto [from F, G]`: the tactic surface, `Prove`, over the goal with the facts named as hypotheses. */
    case Auto(from: Vector[Fact])

    /** `ring`: `RING`, which decides equations of commutative rings. */
    case Ring

    /** `linarith [from F, G]`: `LINARITH` over the reals, with the facts named as hypotheses. */
    case Linarith(from: Vector[Fact])

    /** `arith [from F, G]`: linear arithmetic over the naturals, with the facts named. */
    case Arith(from: Vector[Fact])

    /**
     * `lra [from F, G]`: the connectives over comparisons of the reals, by `Lra`, with the facts
     * named as hypotheses.
     */
    case Lra(from: Vector[Fact])

    /**
     * `settle [from F, G]`: a claim about the document's domain, decided as `Domain.Built.settle`
     * decides one: the domain's axioms specialised at the claim's subjects, the propositional
     * skeleton decided intuitionistically first, and the facts named as bridges. `docs/adr/0085`.
     */
    case Settle(from: Vector[Fact])

    /** `rewrite F, <- G`: the goal rewritten with the equations named until it is `T` or `t = t`. */
    case Rewrite(facts: Vector[Rewriting])

    /** `simp [F, G]`: the goal rewritten with the simp set and the facts named until it is `T` or `t = t`. */
    case Simp(facts: Vector[Fact])

    /** `exact F`: the goal is the fact, or an instance of it. */
    case Exact(fact: Fact)

    /** `apply L`: the goal is an instance of what `L` concludes and `L` owes nothing more. */
    case Apply(lemma: Fact)

    /** `A then B`: `A` changes the goal and `B` closes what is left. Only `rewrite` and `simp` change a goal. */
    case Then(first: Method, second: Method)

    /** `first A | B`: the first that settles the goal, and every refusal if none does. */
    case First(alternatives: Vector[Method])
  }

  /** The words a proof step starts with, which are also what `read` recognises. */
  val StepKeywords: Vector[String] =
    Vector("fix", "assume", "have", "show", "by", "obtain", "cases", "induction", "split", "left", "right",
      "witness", "rewrite", "simp", "apply", "calc")

  /**
   * What a document is called: its file name without `.sym`, and what an `import` names.
   *
   * One word, so that a name is a file name on every system and never a path: an import cannot
   * reach outside the directory its documents are in.
   */
  val DocumentName: scala.util.matching.Regex = "[A-Za-z][A-Za-z0-9_]*".r

  /**
   * `cases NAME from FACT`, told apart from `cases NAME : CLAIM` by having no `:` and the word
   * `from` where the colon would be. A claim is a term, and `from` is no word of the term language.
   * What follows `from` is a fact as `obtain` reads one, so a colon there belongs to a parenthesised
   * term, `NLIST_CASES (0:num)`, and not to the claim form.
   */
  private val CasesFromShape: scala.util.matching.Regex = "([^\\s:]+)\\s+from\\s+(.+)".r

  /** The words a method starts with. */
  val MethodKeywords: Vector[String] =
    Vector("auto", "ring", "linarith", "arith", "lra", "settle", "rewrite", "simp", "exact", "apply", "first")

  /* ------------------------------------------------------------------ reading */

  /** Read a document. */
  def read(text: String): Parsed = Depth.within {
    val lines = text.linesIterator.zipWithIndex.map { case (raw, index) => Line(index + 1, stripComment(raw).trim) }
      .filter(_.text.nonEmpty).toVector
    new Reader(lines).document
  }

  /**
   * How many of `lines`, from `from`, the declaration that starts there runs over.
   *
   * For a reader that holds declarations among lines of another language, which is what a notebook
   * session is: its commands are one line each, and a theorem with a proof is many. A theorem
   * whose line ends in `by METHOD` is that line, as it is to the reader, whatever follows it. One
   * whose next line is `proof` runs to the `qed` that closes it, counting the `proof ... qed` of
   * every `have` and `show` inside, and to the end when the proof is never closed. Anything else is
   * one line. That is the reader's own block structure, read by keyword and never by indentation, and it
   * is asked here without reading the steps, so a proof whose steps do not read still has an extent
   * and its errors are reported by [[read]] on exactly those lines. `DocumentSpec` asserts the two
   * agree on every proof of `docs/language.md` and of the published documents.
   *
   * A recursive definition, `define NAME : TYPE` with no `:=`, runs to its `end`, and a datatype
   * over the lines after it that start with `|`.
   *
   * The first word decides nothing inside a proof: `show` and `assume` are steps there and
   * commands of a session outside one, which is why the boundary is `qed` and not the next line
   * that looks like a command.
   */
  def extent(lines: Vector[String], from: Int): Int = {
    val text = lines.map(raw => stripComment(raw).trim)
    val first = text.lift(from).getOrElse("")
    val keyword = first.takeWhile(c => !c.isWhitespace && c != ':')
    val claimed = first.contains(':') && trailingBy(first.drop(first.indexOf(':') + 1).trim)._2.isDefined
    val opened = text.indexWhere(_.nonEmpty, from + 1)
    if (keyword == "define" && !first.contains(":=")) {
      // A recursive definition runs to its `end`, and to the end of the text when it has none.
      val closed = text.indexWhere(_ == "end", from + 1)
      if (closed < 0) text.size - from else closed + 1 - from
    } else if (keyword == "datatype") {
      // A datatype runs over the lines after it that start with `|`, blank lines between them included.
      val continued = text.indexWhere(line => line.nonEmpty && !line.startsWith("|"), from + 1)
      val last = text.lastIndexWhere(_.startsWith("|"), if (continued < 0) text.size - 1 else continued - 1)
      if (last <= from) 1 else last + 1 - from
    } else if (claimed || opened < 0 || text(opened) != "proof") 1
    else {
      @annotation.tailrec
      def close(position: Int, depth: Int): Int =
        if (position >= text.size) text.size - from
        else {
          val deeper = text(position) match {
            case "proof" => depth + 1
            case "qed" => depth - 1
            case _ => depth
          }
          if (deeper == 0) position + 1 - from else close(position + 1, deeper)
        }
      close(opened, 0)
    }
  }

  private final case class Line(number: Int, text: String) {
    def keyword: String = text.takeWhile(c => !c.isWhitespace && c != ':')
    def rest: String = text.drop(keyword.length).trim
  }

  /** The text before `--`, where `--` starts the line or follows whitespace. */
  private def stripComment(raw: String): String =
    raw.indices.find(i => raw.startsWith("--", i) && (i == 0 || raw(i - 1).isWhitespace)) match {
      case Some(at) => raw.take(at)
      case None => raw
    }

  /**
   * The reader, as functions from a position in the lines to what was read there and the position
   * after it, or the syntax error that stopped it.
   *
   * No state: a position is an index into `lines`, every function returns the next one, and a
   * failure is a value that carries its own line. The one place a failure is recovered from is
   * `document`, which skips to the next declaration and carries on.
   *
   * `level` is how many steps the one being read comes after or inside of, up to the claim. Each of
   * them is one more call around it, here and in the elaborator, which proves what follows a step
   * inside that step, so a proof is as deep as it is long and is held to [[Depth.Limit]] as a term is.
   */
  private final class Reader(lines: Vector[Line]) {
    private type Read[A] = Either[Malformed, (A, Int)]

    private val Declarations = Set("import", "define", "datatype", "theorem", "type", "constant", "axiom", "model")

    private def lastLine: Int = lines.lastOption.map(_.number).getOrElse(0)
    private def at(position: Int): Option[Line] = lines.lift(position)
    private def fail(line: Int, message: String): Either[Malformed, Nothing] = Left(Malformed(line, message))
    private def check(ok: Boolean, line: Int, message: => String): Either[Malformed, Unit] =
      if (ok) Right(()) else fail(line, message)

    /**
     * Every import and declaration that reads, and an error for each one that does not.
     *
     * Imports come first. One written after a declaration is refused rather than taken, because
     * what a declaration can cite would otherwise depend on where in the file a line was moved to,
     * and a reader looks for what a document builds on at its top, as in every language with them.
     */
    def document: Parsed = {
      @annotation.tailrec
      def go(position: Int, imports: Vector[Import], declarations: Vector[Declaration], errors: Vector[Malformed]): Parsed =
        if (position >= lines.size) Parsed(declarations, errors, imports)
        else {
          val line = lines(position)
          if (line.keyword == "import") {
            val read = for {
              _ <- check(declarations.isEmpty && !errors.exists(error => error.line < line.number && !isImportError(error)), line.number,
                "`import` comes before every `define` and `theorem`: move it to the top of the document")
              named <- documentName(line)
              _ <- imports.find(_.name == named._1).fold(Right(()): Either[Malformed, Unit])(earlier =>
                fail(line.number, s"${named._1} is already imported on line ${earlier.line}"))
            } yield Import(line.number, named._1, named._2)
            read match {
              case Right(taken) => go(position + 1, imports :+ taken, declarations, errors)
              case Left(error) => go(position + 1, imports, declarations, errors :+ error)
            }
          } else
            declaration(position) match {
              case Right((declaration, next)) => go(next, imports, declarations :+ declaration, errors)
              case Left(error) =>
                // Skip to the next line that starts a declaration at the top level. The line that
                // began this one is always passed over, so the reader always moves.
                val resume = lines.indexWhere(line => Declarations.contains(line.keyword), position + 1)
                go(if (resume < 0) lines.size else resume, imports, declarations, errors :+ error)
            }
        }
      go(0, Vector.empty, Vector.empty, Vector.empty)
    }

    /** Whether an error was met on an import line, which does not end the run of imports. */
    private def isImportError(error: Malformed): Boolean =
      lines.find(_.number == error.line).exists(_.keyword == "import")

    /** The name an import line gives, which is a document's file name without `.sym`, and what it shares. */
    private def documentName(line: Line): Either[Malformed, (String, Vector[String])] = {
      val at = line.rest.indexOf(" sharing ")
      val (document, shared) = if (at < 0) (line.rest, "") else (line.rest.take(at).trim, line.rest.drop(at + " sharing ".length).trim)
      val names = shared.split(",").map(_.trim).filter(_.nonEmpty).toVector
      if (document.isEmpty) fail(line.number, "`import` wants the name of a document")
      else if (!DocumentName.matches(document))
        fail(line.number, s"`$document` is not the name of a document: one word of letters, digits and `_`, starting with a letter")
      else if (at >= 0 && names.isEmpty) fail(line.number, "`sharing` wants the names of the types and constants shared")
      else names.find(n => !isName(n)) match {
        case Some(bad) => fail(line.number, s"`$bad` is not a name")
        case None => Right((document, names))
      }
    }

    private def declaration(position: Int): Read[Declaration] = {
      val line = lines(position)
      line.keyword match {
        case "define" if line.rest.contains(":=") =>
          split(line, line.rest, ":=", "define NAME := TERM").map { case (name, body) =>
            (Declaration.Define(line.number, name, body), position + 1)
          }
        case "define" =>
          for {
            parts <- split(line, line.rest, ":", "define NAME := TERM, or define NAME : TYPE and its equations up to `end`")
            (named, ty) = parts
            _ <- check(isName(named), line.number,
              s"`define` is written `define NAME := TERM`, or `define NAME : TYPE` and its equations up to `end`, and `$named` is not a name")
            read <- equations(line, position + 1)
          } yield (Declaration.Recursive(line.number, named, ty, read._1, read._2), read._3)
        case "datatype" => datatype(line, position)
        case "theorem" =>
          for {
            parts <- split(line, line.rest, ":", "theorem NAME : CLAIM")
            (written, rest) = parts
            simp = written.endsWith("[simp]")
            named = if (simp) written.dropRight("[simp]".length).trim else written
            _ <- name(line, named)
            (claim, by) = trailingBy(rest)
            read <- by match {
              case Some(text) => method(line, text, 1).map(m => (Justification.By(line.number, m), position + 1))
              case None => block(line, position + 1, 1)
            }
          } yield (Declaration.Theorem(line.number, named, claim, read._1, simp), read._2)
        case "type" =>
          for {
            _ <- check(isName(line.rest), line.number, s"`type` is written `type NAME`, and `${line.rest}` is not a name")
          } yield (Declaration.Opaque(line.number, line.rest), position + 1)
        case "constant" =>
          for {
            parts <- split(line, line.rest, ":", "constant NAME : TYPE")
            _ <- name(line, parts._1)
          } yield (Declaration.Constant(line.number, parts._1, parts._2), position + 1)
        case "axiom" =>
          for {
            parts <- split(line, line.rest, ":", "axiom NAME : CLAIM")
            _ <- name(line, parts._1)
            _ <- check(trailingBy(parts._2)._2.isEmpty, line.number, s"an axiom is asserted, not proved: `axiom ${parts._1}` takes no `by`")
          } yield (Declaration.Axiom(line.number, parts._1, parts._2), position + 1)
        case "model" =>
          for {
            _ <- check(line.rest.isEmpty, line.number, "`model` stands on its own line, and its interpretation follows up to `end`")
            read <- model(line, position + 1)
          } yield read
        case other =>
          fail(line.number, s"a document holds `import`, `define`, `datatype`, `theorem`, `type`, `constant`, `axiom` and `model` at its top level, and this line starts with `$other`")
      }
    }

    /** The lines of a model after `model`, up to its `end`. */
    private def model(opener: Line, position: Int): Read[Declaration] = {
      @annotation.tailrec
      def go(current: Int, types: Vector[Model.Meaning], constants: Vector[Model.Meaning], proofs: Vector[Model.Proof]): Read[Declaration] =
        at(current) match {
          case None => fail(lastLine, s"the model opened on line ${opener.number} has no `end`")
          case Some(line) if line.text == "end" =>
            Right((Declaration.Model(opener.number, types, constants, proofs, line.number), current + 1))
          case Some(line) if line.keyword == "type" || line.keyword == "constant" =>
            split(line, line.rest, ":=", s"${line.keyword} NAME := ${if (line.keyword == "type") "TYPE" else "TERM"}").flatMap { case (named, text) =>
              name(line, named).map(_ => Model.Meaning(line.number, named, text))
            } match {
              case Left(error) => Left(error)
              case Right(meaning) if line.keyword == "type" => go(current + 1, types :+ meaning, constants, proofs)
              case Right(meaning) => go(current + 1, types, constants :+ meaning, proofs)
            }
          case Some(line) if line.keyword == "axiom" =>
            val (named, by) = trailingBy(line.rest)
            name(line, named).flatMap(_ =>
              by match {
                case Some(text) => method(line, text, 1).map(m => (Justification.By(line.number, m), current + 1))
                case None => block(line, current + 1, 1)
              }) match {
              case Left(error) => Left(error)
              case Right((proof, after)) => go(after, types, constants, proofs :+ Model.Proof(line.number, named, proof))
            }
          case Some(line) =>
            fail(line.number, s"a model holds `type NAME := TYPE`, `constant NAME := TERM` and `axiom NAME` with its proof, up to `end`, and this line starts with `${line.keyword}`")
        }
      go(position, Vector.empty, Vector.empty, Vector.empty)
    }

    /** The equations of a recursive definition, one per line, up to `end`: the equations, the line of `end`, and the position after it. */
    private def equations(opener: Line, position: Int): Either[Malformed, (Vector[Equation], Int, Int)] = {
      @annotation.tailrec
      def go(current: Int, read: Vector[Equation]): Either[Malformed, (Vector[Equation], Int, Int)] =
        at(current) match {
          case Some(line) if line.text == "end" =>
            if (read.isEmpty) fail(line.number, s"the definition on line ${opener.number} has no equation before its `end`")
            else Right((read, line.number, current + 1))
          case Some(line) if Declarations.contains(line.keyword) =>
            fail(line.number, s"the equations of the definition on line ${opener.number} end with `end`, and this line starts a declaration")
          case Some(line) => go(current + 1, read :+ Equation(line.number, line.text))
          case None => fail(lastLine, s"the definition on line ${opener.number} has no `end`")
        }
      go(position, Vector.empty)
    }

    /**
     * `datatype NAME = ...` and the lines after it that start with `|`.
     *
     * The constructors are split at every `|` outside parentheses, and each constructor's arguments
     * at every space outside them, so `NODE (num -> bool) tree` has two arguments and
     * `PAIR btree('a, 'b)` one. What the argument types mean is the elaborator's to read.
     */
    private def datatype(line: Line, position: Int): Read[Declaration] = {
      val continued = lines.drop(position + 1).takeWhile(_.text.startsWith("|"))
      val text = (line.rest +: continued.map(_.text)).mkString(" ")
      val shape = "datatype NAME = C1 | C2 T1 T2, or datatype NAME('a) = ..."
      for {
        parts <- split(line, text, "=", shape)
        (head, body) = parts
        headed <- head.indexOf('(') match {
          case -1 => Right((head, Vector.empty[String]))
          case open =>
            val inside = head.drop(open + 1).stripSuffix(")")
            val found = inside.split(",").map(_.trim).toVector
            check(head.endsWith(")") && found.forall(_.matches("'[A-Za-z][A-Za-z0-9_]*")), line.number,
              s"the parameters of a datatype are type variables, `NAME('a, 'b)`, and `$head` is not that shape")
              .map(_ => (head.take(open).trim, found))
        }
        (named, parameters) = headed
        _ <- name(line, named)
        written = topLevel(body.trim.stripPrefix("|"), '|').map(_.trim)
        _ <- check(written.forall(_.nonEmpty), line.number, s"a datatype is written `$shape`, and a constructor here is empty")
        constructors <- sequence(written.map { text =>
          val words = topLevel(text, ' ').map(_.trim).filter(_.nonEmpty)
          name(line, words.head).map(c => Constructor(line.number, c, words.tail))
        })
      } yield (Declaration.Datatype(line.number, named, parameters, constructors), position + 1 + continued.size)
    }

    /** `text` split at every `separator` outside parentheses. */
    private def topLevel(text: String, separator: Char): Vector[String] = {
      val (parts, last, _) = text.foldLeft((Vector.empty[String], "", 0)) { case ((done, current, depth), c) =>
        c match {
          case '(' => (done, current + c, depth + 1)
          case ')' => (done, current + c, depth - 1)
          case `separator` if depth == 0 => (done :+ current, "", depth)
          case _ => (done, current + c, depth)
        }
      }
      parts :+ last
    }

    /** `proof`, steps, `qed`, starting at `position`, after the line that asked for it. */
    private def block(opener: Line, position: Int, level: Int): Read[Justification] =
      at(position) match {
        case Some(line) if line.text == "proof" =>
          steps(position + 1, Set("qed"), level).flatMap { case (read, next) =>
            at(next) match {
              case Some(end) if end.text == "qed" => Right((Justification.Block(line.number, read, end.number), next + 1))
              case Some(other) => fail(other.number, s"expected `qed` to close the proof opened on line ${line.number}")
              case None => fail(lastLine, s"the proof opened on line ${line.number} has no `qed`")
            }
          }
        case Some(line) =>
          fail(line.number, s"line ${opener.number} has no `by`, so a proof was expected here: write `proof` on its own line")
        case None =>
          fail(opener.number, "this has no `by`, so a proof was expected after it, and the document ends")
      }

    /** Steps until a line that begins with one of `stops`, which is left for the caller. */
    private def steps(position: Int, stops: Set[String], level: Int): Read[Vector[Step]] = {
      @annotation.tailrec
      def go(current: Int, read: Vector[Step]): Read[Vector[Step]] =
        at(current) match {
          case Some(line) if !stops.contains(line.keyword) && !stops.contains(line.text) =>
            shallow(line, level + read.size).flatMap(_ => step(current, level + read.size + 1)) match {
              case Right((next, after)) => go(after, read :+ next)
              case Left(error) => Left(error)
            }
          case _ => Right((read, current))
        }
      go(position, Vector.empty)
    }

    /** Nothing, unless `line` stands deeper than a proof is read. */
    private def shallow(line: Line, level: Int): Either[Malformed, Unit] =
      check(level <= Depth.Limit, line.number,
        s"this is too deep: more than ${Depth.Limit} steps lead to it, and none is read further. Prove what is inside as a theorem of its own")

    private def isName(text: String): Boolean =
      text.nonEmpty && (text.head.isLetter || text.head == '_') && text.forall(c => c.isLetterOrDigit || c == '_' || c == '\'')

    private def names(line: Line, text: String, what: String): Either[Malformed, Vector[String]] = {
      val found = text.split("\\s+").filter(_.nonEmpty).toVector
      for {
        _ <- check(found.nonEmpty, line.number, s"`${line.keyword}` wants $what")
        _ <- found.find(name => !isName(name)).fold(Right(()): Either[Malformed, Unit])(bad => fail(line.number, s"`$bad` is not a name"))
      } yield found
    }

    private def name(line: Line, text: String): Either[Malformed, String] =
      if (isName(text)) Right(text) else fail(line.number, s"`$text` is not a name")

    /** The step at `position`, what it holds being read at `level`. */
    private def step(position: Int, level: Int): Read[Step] = {
      val line = lines(position)
      val next = position + 1
      def alone[A](result: Either[Malformed, A]): Read[A] = result.map(value => (value, next))
      line.keyword match {
        case "fix" => alone(names(line, line.rest, "the names of the variables it fixes").map(Step.Fix(line.number, _)))
        case "assume" => alone(names(line, line.rest, "a name for each hypothesis it assumes").map(Step.Assume(line.number, _)))
        case "have" =>
          for {
            parts <- split(line, line.rest, ":", "have NAME : CLAIM by METHOD")
            (named, rest) = parts
            _ <- name(line, named)
            (claim, written) = trailingBy(rest)
            proof <- justification(line, written, next, level)
          } yield (Step.Have(line.number, named, claim, proof._1), proof._2)
        case "show" =>
          val (claim, written) = trailingBy(line.rest)
          for {
            _ <- check(claim.nonEmpty, line.number, "`show` wants the claim it closes; `by METHOD` alone closes the goal as it stands")
            proof <- justification(line, written, next, level)
          } yield (Step.Show(line.number, Some(claim), proof._1), proof._2)
        case "by" =>
          for {
            _ <- check(line.rest.nonEmpty, line.number, "`by` wants a method")
            settled <- method(line, line.rest, level)
          } yield (Step.Show(line.number, None, Justification.By(line.number, settled)), next)
        case "obtain" =>
          val split = line.rest.indexOf(" from ")
          for {
            _ <- check(split >= 0, line.number, "`obtain` is written `obtain x h from FACT`")
            bound <- names(line, line.rest.take(split), "the variables it opens and a hypothesis name")
            _ <- check(bound.size >= 2, line.number, "`obtain` names at least one variable and then the hypothesis: `obtain x h from FACT`")
            from <- fact(line, line.rest.drop(split + 6))
          } yield (Step.Obtain(line.number, bound.dropRight(1), bound.last, from), next)
        case "cases" if CasesFromShape.matches(line.rest) =>
          val CasesFromShape(named, from) = line.rest: @unchecked
          for {
            _ <- name(line, named)
            disjunction <- fact(line, from)
            grouped <- branches(line, next, level)
          } yield (Step.CasesFrom(line.number, named, disjunction, grouped._1), grouped._2)
        case "cases" =>
          for {
            parts <- split(line, line.rest, ":", "cases NAME : CLAIM, or cases NAME from FACT")
            (named, claim) = parts
            _ <- name(line, named)
            grouped <- branches(line, next, level)
          } yield (Step.Cases(line.number, named, claim, grouped._1), grouped._2)
        case "induction" =>
          line.rest.split("\\s+").filter(_.nonEmpty).toVector match {
            case Vector(variable) if isName(variable) =>
              branches(line, next, level).map { case (grouped, after) => (Step.Induction(line.number, variable, None, grouped), after) }
            case Vector(variable, "using", lemma) if isName(variable) =>
              branches(line, next, level).map { case (grouped, after) => (Step.Induction(line.number, variable, Some(lemma), grouped), after) }
            case _ => fail(line.number, "`induction` is written `induction x` or `induction x using LEMMA`")
          }
        case "split" =>
          for {
            _ <- check(line.rest.isEmpty, line.number, "`split` takes nothing after it")
            grouped <- branches(line, next, level)
          } yield (Step.Split(line.number, grouped._1), grouped._2)
        case "left" | "right" =>
          for {
            _ <- check(line.rest.isEmpty, line.number, s"`${line.keyword}` takes nothing after it")
          } yield (Step.Choose(line.number, line.keyword == "left"), next)
        case "witness" =>
          for {
            _ <- check(line.rest.nonEmpty, line.number, "`witness` wants the term")
          } yield (Step.Witness(line.number, line.rest), next)
        case "rewrite" =>
          val inside = atDepthZero(line.rest, " at ")
          val (equations, target) =
            if (inside < 0) (line.rest, None) else (line.rest.take(inside), Some(line.rest.drop(inside + 4).trim))
          alone(for {
            read <- rewritings(line, equations)
            _ <- target.fold(Right(()): Either[Malformed, Unit])(name(line, _).map(_ => ()))
          } yield Step.Rewrite(line.number, read, target))
        case "simp" => alone(simpFacts(line, line.rest).map(Step.Simp(line.number, _)))
        case "apply" =>
          for {
            _ <- check(line.rest.trim.nonEmpty, line.number, "`apply` wants the lemma it applies")
            lemma <- fact(line, line.rest)
            grouped <- if (at(next).exists(_.keyword == "case")) branches(line, next, level) else Right((Vector.empty, next))
          } yield (Step.Apply(line.number, lemma, grouped._1), grouped._2)
        case "calc" => links(line, next, level).map { case (read, after) => (Step.Calc(line.number, read), after) }
        case "case" | "end" =>
          fail(line.number, s"`${line.keyword}` belongs to the branches of `cases`, `induction`, `split` or `apply`, and none is open here")
        case "qed" => fail(line.number, "`qed` with no proof open")
        case other => fail(line.number, s"no step `$other`; a step is one of ${StepKeywords.mkString(", ")}")
      }
    }

    /** `by METHOD` on the line, or a block starting at `position`. */
    private def justification(line: Line, written: Option[String], position: Int, level: Int): Read[Justification] =
      written match {
        case Some(text) => method(line, text, level).map(settled => (Justification.By(line.number, settled), position))
        case None => block(line, position, level)
      }

    /** `case ...:` groups starting at `position`, up to `end`. */
    private def branches(opener: Line, position: Int, level: Int): Read[Vector[Branch]] = {
      def branch(head: Line, current: Int): Read[Branch] = {
        val body = head.rest
        val words = body.dropRight(1).trim.split("\\s+").filter(_.nonEmpty).toVector
        for {
          _ <- check(body.endsWith(":"), head.number, "a branch is written `case LABEL names:`, ending with a colon")
          _ <- check(words.nonEmpty, head.number, "a branch wants its label: `case LABEL names:`")
          _ <- words.drop(1).find(word => !isName(word)).fold(Right(()): Either[Malformed, Unit])(bad => fail(head.number, s"`$bad` is not a name"))
          read <- steps(current + 1, Set("case", "end", "qed"), level)
        } yield (Branch(head.number, words.head, words.tail, read._1), read._2)
      }
      @annotation.tailrec
      def go(current: Int, read: Vector[Branch]): Read[Vector[Branch]] =
        at(current) match {
          case Some(head) if head.keyword == "case" =>
            branch(head, current) match {
              case Right((next, after)) => go(after, read :+ next)
              case Left(error) => Left(error)
            }
          case Some(line) if line.text == "end" => Right((read, current + 1))
          case Some(line) => fail(line.number, s"the branches opened on line ${opener.number} end with `end`")
          case None => fail(lastLine, s"the branches opened on line ${opener.number} have no `end`")
        }
      go(position, Vector.empty)
    }

    /** The first link on the `calc` line and every `_` line after it. */
    private def links(opener: Line, position: Int, level: Int): Read[Vector[Link]] = {
      def link(line: Line, text: String, previous: Option[String]): Either[Malformed, (Link, String)] = {
        val (claim, written) = trailingBy(text)
        for {
          body <- written.toRight(Malformed(line.number, "every link of a `calc` ends with `by METHOD`"))
          _ <- check(previous.isEmpty || claim.startsWith("_"), line.number,
            "a link after the first starts with `_`, which stands for where the last one ended")
          settled <- method(line, body, level)
          right <- rightOf(line, claim)
        } yield {
          val full = previous.fold(claim)(last => s"($last)${claim.drop(1)}")
          (Link(line.number, full, settled), right)
        }
      }
      @annotation.tailrec
      def go(current: Int, read: Vector[Link], right: String): Read[Vector[Link]] =
        at(current) match {
          case Some(line) if line.text.startsWith("_") =>
            link(line, line.text, Some(right)) match {
              case Right((next, after)) => go(current + 1, read :+ next, after)
              case Left(error) => Left(error)
            }
          case _ => Right((read, current))
        }
      link(opener, opener.rest, None).flatMap { case (first, right) => go(position, Vector(first), right) }
    }

    /**
     * What a link ends with, as text: everything after its relation.
     *
     * The relation is the first one at the top level, outside parentheses, so `f (a = b) = c` ends
     * with `c`. It is text and not a term because the next link is read with it substituted, by the
     * elaborator, at the point the fixed variables are known.
     */
    private def rightOf(line: Line, claim: String): Either[Malformed, String] = {
      // `==>` is an implication and not a relation of a chain, so it is stepped over whole; `<=`
      // and `>=` are read before `<`, `>` and `=`, so a non-strict order is never taken for its
      // strict half followed by an equation.
      @annotation.tailrec
      def scan(i: Int, depth: Int): Option[(Int, Int)] =
        if (i >= claim.length) None
        else claim(i) match {
          case '(' => scan(i + 1, depth + 1)
          case ')' => scan(i + 1, depth - 1)
          case _ if depth != 0 => scan(i + 1, depth)
          case _ if claim.startsWith("==>", i) => scan(i + 3, depth)
          case _ if claim.startsWith("<=", i) || claim.startsWith(">=", i) => Some((i, 2))
          case '<' | '>' | '=' => Some((i, 1))
          case _ => scan(i + 1, depth)
        }
      scan(0, 0) match {
        case Some((found, size)) => Right(claim.drop(found + size).trim)
        case None => fail(line.number, "a link of a `calc` is a relation, `a = b`, `a <= b` or `a < b`")
      }
    }

    /** One method. `first` binds loosest, then `then`. */
    private def method(line: Line, text: String, level: Int): Either[Malformed, Method] = {
      val trimmed = text.trim
      // `first rewrite A then ring | auto` is two alternatives, the first of them a `then`.
      val chained = trimmed.indexOf(" then ")
      if (trimmed.startsWith("first ")) {
        val alternatives = trimmed.drop(6).split("\\|").map(_.trim).filter(_.nonEmpty).toVector
        for {
          _ <- check(alternatives.size >= 2, line.number, "`first` is written `first A | B`, with at least two methods")
          read <- sequence(alternatives.map(method(line, _, level)))
        } yield Method.First(read)
      } else if (chained >= 0)
        for {
          _ <- shallow(line, level)
          first <- method(line, trimmed.take(chained), level)
          second <- method(line, trimmed.drop(chained + 6), level + 1)
        } yield Method.Then(first, second)
      else {
        val keyword = trimmed.takeWhile(!_.isWhitespace)
        val rest = trimmed.drop(keyword.length).trim
        def from: Either[Malformed, Vector[Fact]] =
          if (rest.isEmpty) Right(Vector.empty)
          else if (rest.startsWith("from ")) facts(line, keyword, rest.drop(5), "the facts it uses")
          else fail(line.number, s"`$keyword` is written `$keyword` or `$keyword from F, G`")
        keyword match {
          case "auto" => from.map(Method.Auto(_))
          case "ring" => check(rest.isEmpty, line.number, "`ring` takes nothing after it").map(_ => Method.Ring)
          case "linarith" => from.map(Method.Linarith(_))
          case "arith" => from.map(Method.Arith(_))
          case "lra" => from.map(Method.Lra(_))
          case "settle" => from.map(Method.Settle(_))
          case "rewrite" =>
            if (atDepthZero(rest, " at ") >= 0)
              fail(line.number, "`rewrite ... at h` rewrites a fact of the proof and is a step on a line of its own, not a method")
            else rewritings(line, rest).map(Method.Rewrite(_))
          case "simp" => simpFacts(line, rest).map(Method.Simp(_))
          case "exact" => check(rest.nonEmpty, line.number, "`exact` wants the fact").flatMap(_ => fact(line, rest)).map(Method.Exact(_))
          case "apply" => check(rest.nonEmpty, line.number, "`apply` wants the lemma").flatMap(_ => fact(line, rest)).map(Method.Apply(_))
          case "first" => fail(line.number, "`first` is written `first A | B`, with at least two methods")
          case other => fail(line.number, s"no method `$other`; a method is one of ${MethodKeywords.mkString(", ")}")
        }
      }
    }

    /** What follows `simp`: nothing, or the facts added to the simp set in brackets, `[F, G]`. */
    private def simpFacts(line: Line, text: String): Either[Malformed, Vector[Fact]] =
      if (text.isEmpty) Right(Vector.empty)
      else if (text.startsWith("[") && text.endsWith("]")) facts(line, "simp", text.drop(1).dropRight(1), "the facts it adds, inside the brackets")
      else fail(line.number, "`simp` is written `simp`, or `simp [F, G]` with the facts it adds to the simp set")

    private def sequence[A](reads: Vector[Either[Malformed, A]]): Either[Malformed, Vector[A]] =
      reads.foldLeft(Right(Vector.empty): Either[Malformed, Vector[A]])((acc, read) => acc.flatMap(done => read.map(done :+ _)))

    /** Facts separated by commas, for `keyword`; a comma inside parentheses belongs to a term. */
    private def facts(line: Line, keyword: String, text: String, what: String): Either[Malformed, Vector[Fact]] = {
      val found = commaSeparated(text)
      for {
        _ <- check(found.nonEmpty, line.number, s"`$keyword` wants $what")
        read <- sequence(found.map(fact(line, _)))
      } yield read
    }

    /** The equations of `rewrite`, each a fact, reversed by a leading `<-`. */
    private def rewritings(line: Line, text: String): Either[Malformed, Vector[Rewriting]] = {
      val found = commaSeparated(text)
      for {
        _ <- check(found.nonEmpty, line.number, "`rewrite` wants the equations it rewrites with")
        read <- sequence(found.map { item =>
          if (item.startsWith("<-")) fact(line, item.drop(2)).map(Rewriting(_, reversed = true))
          else fact(line, item).map(Rewriting(_, reversed = false))
        })
      } yield read
    }

    /**
     * `L a (t) h`: a name, then words and parenthesised terms. A word is a name or a numeral; anything
     * else, an operator above all, belongs inside parentheses, which is what keeps `L x + 1` from
     * reading as either of the two things it could mean.
     */
    private def fact(line: Line, text: String): Either[Malformed, Fact] =
      tokens(text.trim) match {
        case None => fail(line.number, s"`${text.trim}` has parentheses that do not balance")
        case Some(Vector()) => fail(line.number, "a fact is missing")
        case Some(read) =>
          read.head match {
            case Argument.Word(head) if isName(head) =>
              read.tail.collectFirst { case Argument.Word(word) if !isWord(word) => word } match {
                case Some(bad) =>
                  fail(line.number, s"`$bad` in `${text.trim}` is neither a name nor a numeral; a term goes in parentheses: `${head} (TERM)`")
                case None => Right(Fact(head, read.tail))
              }
            case other => fail(line.number, s"`${other.text}` is not a name")
          }
      }

    private def isWord(text: String): Boolean = isName(text) || (text.nonEmpty && text.forall(_.isDigit))


    private def split(line: Line, text: String, separator: String, shape: String): Either[Malformed, (String, String)] = {
      val found = text.indexOf(separator)
      val left = if (found < 0) "" else text.take(found).trim
      val right = if (found < 0) "" else text.drop(found + separator.length).trim
      check(found >= 0 && left.nonEmpty && right.nonEmpty, line.number, s"`${line.keyword}` is written `$shape`").map(_ => (left, right))
    }
  }

  /** The words and parenthesised groups of a fact, or `None` when a parenthesis does not close. */
  private def tokens(text: String): Option[Vector[Argument]] = {
    @annotation.tailrec
    def go(position: Int, done: Vector[Argument]): Option[Vector[Argument]] =
      if (position >= text.length) Some(done)
      else if (text(position).isWhitespace) go(position + 1, done)
      else if (text(position) == '(') {
        val closing = matching(text, position)
        if (closing < 0) None else go(closing + 1, done :+ Argument.Written(text.substring(position + 1, closing).trim))
      } else {
        val end = text.indexWhere(c => c.isWhitespace || c == '(' || c == ')', position)
        val stop = if (end < 0) text.length else end
        if (stop == position) None else go(stop, done :+ Argument.Word(text.substring(position, stop)))
      }
    go(0, Vector.empty)
  }

  /** The index of the parenthesis closing the one at `open`, or -1. */
  private def matching(text: String, open: Int): Int = {
    @annotation.tailrec
    def go(position: Int, depth: Int): Int =
      if (position >= text.length) -1
      else text(position) match {
        case '(' => go(position + 1, depth + 1)
        case ')' => if (depth == 1) position else go(position + 1, depth - 1)
        case _ => go(position + 1, depth)
      }
    go(open, 0)
  }

  /** Where `needle` first occurs outside every parenthesis, or -1. */
  private def atDepthZero(text: String, needle: String): Int = {
    @annotation.tailrec
    def go(position: Int, depth: Int): Int =
      if (position > text.length - needle.length) -1
      else if (depth == 0 && text.startsWith(needle, position)) position
      else text(position) match {
        case '(' => go(position + 1, depth + 1)
        case ')' => go(position + 1, math.max(0, depth - 1))
        case _ => go(position + 1, depth)
      }
    go(0, 0)
  }

  /** `text` split at the commas outside every parenthesis, each part trimmed, the empty ones dropped. */
  private def commaSeparated(text: String): Vector[String] = {
    @annotation.tailrec
    def go(position: Int, depth: Int, start: Int, done: Vector[String]): Vector[String] =
      if (position >= text.length) done :+ text.substring(start)
      else text(position) match {
        case '(' => go(position + 1, depth + 1, start, done)
        case ')' => go(position + 1, math.max(0, depth - 1), start, done)
        case ',' if depth == 0 => go(position + 1, depth, position + 1, done :+ text.substring(start, position))
        case _ => go(position + 1, depth, start, done)
      }
    go(0, 0, 0, Vector.empty).map(_.trim).filter(_.nonEmpty)
  }

  /** `CLAIM by METHOD` split at the last ` by `, or the claim alone. */
  private def trailingBy(text: String): (String, Option[String]) = {
    val found = text.lastIndexOf(" by ")
    if (found >= 0) (text.take(found).trim, Some(text.drop(found + 4).trim))
    else if (text.startsWith("by ")) ("", Some(text.drop(3).trim))
    else (text.trim, None)
  }
}
