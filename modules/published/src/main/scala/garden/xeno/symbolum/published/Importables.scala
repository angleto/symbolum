package garden.xeno.symbolum.published

import garden.xeno.symbolum.logic.Once
import garden.xeno.symbolum.tactics.Elaborate
import garden.xeno.symbolum.theories.{Generated, Importable, Library}

/**
 * The developments beside the chain a document can `import` by name (`docs/adr/0097`), listed with
 * every definition and fact an importer sees, in the second generated region of `docs/published.md`.
 *
 * The listing is built from what the import itself hands over, `Importable.exported`, made again in
 * a scope over the chain by `Elaborate.make` as the import makes it: so the page lists what a
 * document can cite and nothing a second description of it would add.
 */
object Importables {

  /** The region of `docs/published.md` this writes, rewritten by the same command as the documents. */
  val Section: Generated = Generated("importable", Published.Page, Published.Command)

  /** The listing, or why a development registered could not be listed. */
  def listing(elaborate: Elaborate, found: Importable.Found = Importable.discovered): Either[Vector[String], String] = {
    val broken = found.broken.map(why => s"a registered development could not be loaded: $why")
    val chain = elaborate.chain.widest
    val base = Elaborate.Scope(chain.theory, chain.notation, chain.logic, Map.empty)
    val sections = found.byName.toVector.sortBy(_._1).map { case (name, development) =>
      development.exported(elaborate.chain).left.map(error => s"$name does not build: ${error.render(chain.show)}").flatMap { exported =>
        val made = exported.definitions.foldLeft(Right(base): Either[String, Elaborate.Scope]) { case (scope, (constant, body)) =>
          scope.flatMap(inner => elaborate.make(inner, Elaborate.Made.Constant(constant, body)).left
            .map(error => s"$name: $constant cannot be made again over the chain: ${error.render(inner.show)}"))
        }
        made.map { scope =>
          val lines = exported.facts.sortBy(_._1).map { case (fact, theorem) =>
            val statement = scope.legible(theorem.conclusion)
              .getOrElse(s"${Library.NotReadable} ${scope.show(theorem.conclusion)}")
            s"  ${fact.padTo(24, ' ')} $statement"
          }
          s"## $name\n\n`import $name`: ${exported.definitions.size} definitions, ${exported.facts.size} facts, " +
            s"each definition listed under its own name as its defining equation.\n\n```\n${lines.mkString("\n")}\n```"
        }
      }
    }
    val refused = broken ++ sections.collect { case Left(why) => why }
    if (refused.nonEmpty) Left(refused) else Right(sections.collect { case Right(text) => text }.mkString("\n\n"))
  }

  /** The listing of the developments on the classpath over the standard chain, built once. */
  def standard: String = standardBuild.get

  private lazy val standardBuild: Once[String] = Once(listing(Elaborate.standard))(_.mkString("\n"))
}
