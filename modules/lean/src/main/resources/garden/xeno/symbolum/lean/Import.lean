/-
An export of Symbolum's, made a Lean module.

`leanchecker` and nanoda check an export, and neither leaves anything a Lean file can `import`. The
alignments with `Nat` and `ℝ` are Lean proofs about the exported constants, so they need those
constants in an environment the elaborator reads. `symbolum_import` reads the export with the
toolchain's own reader, `LeanExport.parseStream`, and adds every declaration the environment does
not already hold with `addDecl`, which hands each to Lean's kernel again; compiling the file that
calls it writes the module.

Only definitions and theorems are expected: an export names its inductives, its quotient and its
axioms from Lean's own library, which `import Head` already brought in, so meeting one here is
refused rather than added.
-/
import Lean
import LeanExport.Parse

open Lean Elab Command

/-- A declaration to add, from what the export recorded. -/
def Symbolum.toDecl : ConstantInfo → Option Declaration
  | .defnInfo v => some (.defnDecl v)
  | .thmInfo v => some (.thmDecl v)
  | _ => none

/-- Every declaration of the export this environment does not hold, added in the export's order. -/
elab "symbolum_import " path:str : command => do
  let handle ← IO.FS.Handle.mk path.getString .read
  let exported ← LeanExport.parseStream (.ofHandle handle)
  let mut added : Nat := 0
  for name in exported.constOrder do
    unless (← getEnv).contains name do
      let some declaration := exported.constMap[name]? >>= Symbolum.toDecl
        | throwError "the export declares {name}, which is neither a definition nor a theorem"
      liftCoreM (addDecl declaration)
      added := added + 1
  logInfo m!"added {added} declarations"
