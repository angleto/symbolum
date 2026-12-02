/-
The fixed part of every head `Export` writes: what a Symbolum proof is translated INTO. The head is
the only part of an export Lean elaborates; the proof's steps follow it in the export format.

The translation is a shallow embedding. A Symbolum type is a Lean `Type`, `bool` is `Prop`, a
function type is a Lean arrow, and every type variable arrives with `[Nonempty _]`, because every
type of higher-order logic is inhabited and `select` needs it. Equality is `Eq`, `select` is
`Classical.epsilon` and `ind` is `Nat`. Those three are the only places where the translation
chooses a meaning rather than copying one, and each is a model of what Symbolum says about the
primitive: any model of `SELECT`, of `INFINITY` and of the equality rules will do, so a theorem of
Symbolum is true of these. Everything else Symbolum has is a definition and is translated as one.

What is NOT here, on purpose: any `axiom`. The three axioms Symbolum asks for are proved below as
Lean statements, and the exported file proves each Symbolum axiom from them. If the translation of
a connective were wrong, an exported axiom would fail to prove rather than be believed, and a
false one believed would make the whole export prove anything. The only axioms an export carries
are Lean's own three, and nanoda is told to refuse any other.
-/

set_option autoImplicit false

namespace SymP

/-- Symbolum's `select`, which `SELECT` is about. -/
noncomputable def select (α : Type) [Nonempty α] : (α → Prop) → α :=
  fun p => Classical.epsilon p

/-- `SELECT`, natively: whatever satisfies a predicate, `select` of it does too. -/
theorem select_ax (α : Type) [Nonempty α] :
    ∀ (P : α → Prop) (x : α), P x → P (select α P) :=
  fun _ x h => Classical.epsilon_spec ⟨x, h⟩

/-- `ETA`, natively, which in Lean is definitional. -/
theorem eta_ax (α β : Type) : ∀ (t : α → β), (fun x => t x) = t :=
  fun _ => rfl

/-- `INFINITY`, natively, over `Nat`, which is what `ind` is translated as. -/
theorem infinity_ax :
    ∃ (f : Nat → Nat), ∃ (z : Nat), (∀ x y, f x = f y → x = y) ∧ (∀ x, ¬ f x = z) :=
  ⟨Nat.succ, 0, fun _ _ h => Nat.succ.inj h, fun x h => Nat.succ_ne_zero x h⟩

/-
That every type is inhabited, written as three terms rather than left to instance search. The steps
of a proof reach Lean's kernel without passing through the elaborator, so nothing searches for an
instance there: each `Nonempty` a step needs is built from these and from the instance every type
variable arrives with.
-/

theorem neProp : Nonempty Prop := ⟨True⟩

theorem neNat : Nonempty Nat := ⟨0⟩

theorem neFun (α β : Type) (h : Nonempty β) : Nonempty (α → β) :=
  ⟨fun _ => Classical.choice h⟩

/-
A type definition. Symbolum's rule takes a predicate `P` and a theorem that something satisfies it,
and returns `abs (rep a) = a` and `P r = (rep (abs r) = r)`. The new type is the subtype; `rep` is
the projection; `abs` is the identity on what satisfies `P` and a fixed element `d` elsewhere,
which is what makes the second theorem an equation rather than an implication.
-/

open Classical in
/-- The abstraction of a type definition, with `d` where `P` fails. -/
noncomputable def tyAbs {A : Type} (P : A → Prop) (d : Subtype P) (r : A) : Subtype P :=
  if h : P r then ⟨r, h⟩ else d

open Classical in
theorem tyAbs_rep {A : Type} (P : A → Prop) (d : Subtype P) (a : Subtype P) :
    tyAbs P d a.val = a := by
  simp [tyAbs, a.property]

open Classical in
theorem tyChar {A : Type} (P : A → Prop) (d : Subtype P) (r : A) :
    P r = ((tyAbs P d r).val = r) := by
  apply propext
  constructor
  · intro h
    simp [tyAbs, h]
  · intro h
    have k := (tyAbs P d r).property
    rw [h] at k
    exact k

end SymP
