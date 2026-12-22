package garden.xeno.symbolum.theories

import garden.xeno.symbolum.logic.*

/** `import Collatz`: the rewriting system `S2` of [[Collatz]], its definitions and its facts. */
final class CollatzImport extends Importable {
  def name: String = "Collatz"
  def exported(chain: Chain): Either[LogicError, Importable.Exported] =
    Collatz.over(chain).flatMap(built => Importable.handed(chain, built.theory, built.definitions, built.facts))
}

/** `import Fractran`: the programs of [[Fractran]], its definitions and its facts. */
final class FractranImport extends Importable {
  def name: String = "Fractran"
  def exported(chain: Chain): Either[LogicError, Importable.Exported] =
    Fractran.construct(chain).flatMap(built => Importable.handed(chain, built.theory, built.definitions, built.facts))
}

/** `import EuclidAlgorithm`: the two computations of [[EuclidAlgorithm]] and what they compute. */
final class EuclidAlgorithmImport extends Importable {
  def name: String = "EuclidAlgorithm"
  def exported(chain: Chain): Either[LogicError, Importable.Exported] =
    EuclidAlgorithm.construct(chain).flatMap(built => Importable.handed(chain, built.theory, built.definitions, built.facts))
}
