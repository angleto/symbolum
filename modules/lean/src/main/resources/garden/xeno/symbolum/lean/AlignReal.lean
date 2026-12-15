import Mathlib
import Exported

/-!
Symbolum's `real` is Mathlib's `ℝ`.

Nothing here reasons about how Symbolum built `real`, as cuts of the rationals: only the sixteen
laws Symbolum proved of it are used, and a conditionally complete linearly ordered field is unique
up to a unique ordered-ring isomorphism, which Mathlib constructs. Two theorems of Symbolum's are
then read as theorems about `ℝ`. Each `Symbolum.<lemma>` below is a lemma of the library, and the
driver exports exactly the ones this file names.

One choice is made rather than copied: the sixteen laws this file reads say nothing about `inv 0`,
and Mathlib's field needs `0⁻¹ = 0`, so the inverse of the instance is Symbolum's away from zero
and zero at zero. Symbolum's construction makes the same choice and proves it, `REAL_INV_ZERO`,
which this file does not export because the instance needs only the sixteen.
-/

noncomputable instance : Nonempty SymT.real := SymI.real

namespace Symbolum.Real

open Classical

local notation "R" => SymT.real

theorem or_bridge (p q : Prop) : Sym.«\/» p q = (p ∨ q) := by
  simp only [Sym.«\/», SymB.all, SymB.imp]
  apply propext
  constructor
  · intro h
    exact h (p ∨ q) Or.inl Or.inr
  · intro h r hp hq
    exact h.elim hp hq

/-! The sixteen laws, read as Lean statements. -/

theorem add_sym (x y : R) : Sym.real_add x y = Sym.real_add y x := by
  have h := Symbolum.ADD_SYM; simp only [SymB.all] at h; exact h x y
theorem add_assoc' (x y z : R) : Sym.real_add (Sym.real_add x y) z = Sym.real_add x (Sym.real_add y z) := by
  have h := Symbolum.ADD_ASSOC; simp only [SymB.all] at h; exact h x y z
theorem add_zero' (x : R) : Sym.real_add x Sym.real_zero = x := by
  have h := Symbolum.ADD_ZERO; simp only [SymB.all] at h; exact h x
theorem add_inverse (x : R) : Sym.real_add x (Sym.neg x) = Sym.real_zero := by
  have h := Symbolum.ADD_INVERSE; simp only [SymB.all] at h; exact h x
theorem mul_sym (x y : R) : Sym.real_mul x y = Sym.real_mul y x := by
  have h := Symbolum.MUL_SYM; simp only [SymB.all] at h; exact h x y
theorem mul_assoc' (x y z : R) : Sym.real_mul (Sym.real_mul x y) z = Sym.real_mul x (Sym.real_mul y z) := by
  have h := Symbolum.MUL_ASSOC; simp only [SymB.all] at h; exact h x y z
theorem mul_one' (x : R) : Sym.real_mul x Sym.real_one = x := by
  have h := Symbolum.MUL_ONE; simp only [SymB.all] at h; exact h x
theorem mul_inverse (x : R) (hx : x ≠ Sym.real_zero) : Sym.real_mul x (Sym.inv x) = Sym.real_one := by
  have h := Symbolum.MUL_INVERSE; simp only [SymB.all, SymB.imp, SymB.not] at h; exact h x hx
theorem distribute (x y z : R) :
    Sym.real_mul x (Sym.real_add y z) = Sym.real_add (Sym.real_mul x y) (Sym.real_mul x z) := by
  have h := Symbolum.DISTRIBUTE; simp only [SymB.all] at h; exact h x y z
theorem one_ne_zero' : Sym.real_one ≠ Sym.real_zero := by
  have h := Symbolum.ONE_NOT_ZERO; simp only [SymB.not] at h; exact h
theorem lt_irrefl' (x : R) : ¬ Sym.real_lt x x := by
  have h := Symbolum.LT_IRREFLEXIVE; simp only [SymB.all, SymB.not] at h; exact h x
theorem lt_trans' (x y z : R) : Sym.real_lt x y → Sym.real_lt y z → Sym.real_lt x z := by
  have h := Symbolum.LT_TRANSITIVE; simp only [SymB.all, SymB.imp, SymB.and] at h
  exact fun a b => h x y z ⟨a, b⟩
theorem lt_total' (x y : R) : Sym.real_lt x y ∨ x = y ∨ Sym.real_lt y x := by
  have h := Symbolum.LT_TOTAL; simp only [SymB.all, or_bridge] at h; exact h x y
theorem lt_add' (x y z : R) : Sym.real_lt x y → Sym.real_lt (Sym.real_add x z) (Sym.real_add y z) := by
  have h := Symbolum.LT_ADD; simp only [SymB.all, SymB.imp] at h; exact h x y z
theorem lt_mul' (x y : R) :
    Sym.real_lt Sym.real_zero x → Sym.real_lt Sym.real_zero y → Sym.real_lt Sym.real_zero (Sym.real_mul x y) := by
  have h := Symbolum.LT_MUL; simp only [SymB.all, SymB.imp, SymB.and] at h
  exact fun a b => h x y ⟨a, b⟩
theorem le_iff (x y : R) : Sym.real_le x y ↔ Sym.real_lt x y ∨ x = y := by
  simp only [Sym.real_le, or_bridge]
theorem completeness (P : R → Prop) (ne : ∃ x, P x) (bdd : ∃ b, ∀ x, P x → Sym.real_le x b) :
    ∃ s, (∀ x, P x → Sym.real_le x s) ∧ ∀ b, (∀ x, P x → Sym.real_le x b) → Sym.real_le s b := by
  have h := Symbolum.COMPLETENESS
  simp only [SymB.all, SymB.imp, SymB.and, SymB.ex] at h
  exact h P ⟨ne, bdd⟩

/-! The structure, built from those laws only. -/

noncomputable instance : Zero R := ⟨Sym.real_zero⟩
noncomputable instance : One R := ⟨Sym.real_one⟩
noncomputable instance : Add R := ⟨Sym.real_add⟩
noncomputable instance : Mul R := ⟨Sym.real_mul⟩
noncomputable instance : Neg R := ⟨Sym.neg⟩
noncomputable instance : Inv R := ⟨fun x => if x = Sym.real_zero then Sym.real_zero else Sym.inv x⟩

theorem zero_add'' (x : R) : Sym.real_add Sym.real_zero x = x := by
  rw [add_sym]; exact add_zero' x
theorem mul_zero'' (x : R) : Sym.real_mul x Sym.real_zero = Sym.real_zero := by
  -- x * 0 = x * 0 + x * 0, then cancel.
  have e : Sym.real_mul x Sym.real_zero = Sym.real_add (Sym.real_mul x Sym.real_zero) (Sym.real_mul x Sym.real_zero) := by
    rw [← distribute, add_zero']
  have := congrArg (fun t => Sym.real_add t (Sym.neg (Sym.real_mul x Sym.real_zero))) e
  simp only [add_assoc', add_inverse, add_zero'] at this
  exact this.symm

noncomputable instance commRing : CommRing R where
  add_assoc := add_assoc'
  zero_add := zero_add''
  add_zero := add_zero'
  add_comm := add_sym
  neg_add_cancel x := by show Sym.real_add _ _ = _; rw [add_sym]; exact add_inverse x
  mul_assoc := mul_assoc'
  one_mul x := by show Sym.real_mul _ _ = _; rw [mul_sym]; exact mul_one' x
  mul_one := mul_one'
  mul_comm := mul_sym
  left_distrib := distribute
  right_distrib x y z := by
    show Sym.real_mul (Sym.real_add x y) z = Sym.real_add (Sym.real_mul x z) (Sym.real_mul y z)
    rw [mul_sym, distribute, mul_sym z x, mul_sym z y]
  zero_mul x := by show Sym.real_mul _ _ = _; rw [mul_sym]; exact mul_zero'' x
  mul_zero := mul_zero''
  nsmul := nsmulRec
  zsmul := zsmulRec

noncomputable instance field : Field R where
  mul_inv_cancel x hx := by
    show Sym.real_mul x (if x = Sym.real_zero then _ else _) = _
    simp only [show x ≠ Sym.real_zero from hx, ↓reduceIte]
    exact mul_inverse x hx
  inv_zero := by show (if Sym.real_zero = Sym.real_zero then Sym.real_zero else _) = Sym.real_zero; simp
  exists_pair_ne := ⟨0, 1, fun h => one_ne_zero' h.symm⟩
  nnqsmul := _
  qsmul := _

noncomputable instance linearOrder : LinearOrder R where
  le := Sym.real_le
  lt := Sym.real_lt
  le_refl x := (le_iff x x).mpr (Or.inr rfl)
  le_trans x y z a b := by
    have a := (le_iff x y).mp a
    have b := (le_iff y z).mp b
    apply (le_iff x z).mpr
    rcases a with a | rfl <;> rcases b with b | rfl
    · exact Or.inl (lt_trans' _ _ _ a b)
    · exact Or.inl a
    · exact Or.inl b
    · exact Or.inr rfl
  le_antisymm x y a b := by
    have a := (le_iff x y).mp a
    have b := (le_iff y x).mp b
    rcases a with a | e
    · rcases b with b | e
      · exact absurd (lt_trans' _ _ _ a b) (lt_irrefl' x)
      · exact e.symm
    · exact e
  le_total x y := by
    rcases lt_total' x y with l | e | l
    · exact Or.inl ((le_iff x y).mpr (Or.inl l))
    · exact Or.inl ((le_iff x y).mpr (Or.inr e))
    · exact Or.inr ((le_iff y x).mpr (Or.inl l))
  lt_iff_le_not_ge x y := by
    show Sym.real_lt x y ↔ Sym.real_le x y ∧ ¬ Sym.real_le y x
    rw [le_iff x y, le_iff y x]
    constructor
    · intro l
      refine ⟨Or.inl l, fun b => ?_⟩
      rcases b with b | rfl
      · exact lt_irrefl' x (lt_trans' _ _ _ l b)
      · exact lt_irrefl' _ l
    · rintro ⟨a | rfl, b⟩
      · exact a
      · exact absurd (Or.inr rfl) b
  toDecidableLE := Classical.decRel _

theorem add_le_add_left' (a b : R) (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  have h := (le_iff a b).mp h
  apply (le_iff _ _).mpr
  rcases h with h | rfl
  · exact Or.inl (lt_add' _ _ _ h)
  · exact Or.inr rfl

instance : IsOrderedAddMonoid R where
  add_le_add_left a b h c := by
    have := add_le_add_left' a b h c
    simpa [add_comm] using this

theorem zero_lt_one' : (0 : R) < 1 := by
  rcases lt_total' Sym.real_zero Sym.real_one with l | e | l
  · exact l
  · exact absurd e.symm one_ne_zero'
  · -- 1 < 0 gives 0 < -1, and then 0 < (-1) * (-1) = 1, against 1 < 0.
    have n : Sym.real_lt Sym.real_zero (Sym.neg Sym.real_one) := by
      have := lt_add' _ _ (Sym.neg Sym.real_one) l
      rwa [add_inverse, zero_add''] at this
    have p := lt_mul' _ _ n n
    have : Sym.real_mul (Sym.neg Sym.real_one) (Sym.neg Sym.real_one) = Sym.real_one := by
      show (-1 : R) * -1 = 1
      ring
    rw [this] at p
    exact absurd (lt_trans' _ _ _ l p) (lt_irrefl' _)

instance : ZeroLEOneClass R := ⟨le_of_lt zero_lt_one'⟩

instance : IsStrictOrderedRing R :=
  IsStrictOrderedRing.of_mul_pos fun a b => lt_mul' a b

/-! Completeness: the supremum is the one `COMPLETENESS` says exists. -/

noncomputable instance : SupSet R :=
  ⟨fun s => if h : s.Nonempty ∧ BddAbove s then
      Classical.choose (completeness (· ∈ s) h.1 (by obtain ⟨b, hb⟩ := h.2; exact ⟨b, fun x hx => hb hx⟩))
    else 0⟩

noncomputable instance : InfSet R :=
  ⟨fun s => if s.Nonempty ∧ BddBelow s then sSup (lowerBounds s) else 0⟩

theorem sSup_spec (s : Set R) (ne : s.Nonempty) (bdd : BddAbove s) :
    (∀ x ∈ s, x ≤ sSup s) ∧ ∀ b, (∀ x ∈ s, x ≤ b) → sSup s ≤ b := by
  have h : s.Nonempty ∧ BddAbove s := ⟨ne, bdd⟩
  show (∀ x ∈ s, x ≤ dite _ _ _) ∧ ∀ b, (∀ x ∈ s, x ≤ b) → dite _ _ _ ≤ b
  simp only [h]
  exact Classical.choose_spec
    (completeness (· ∈ s) h.1 (by obtain ⟨b, hb⟩ := h.2; exact ⟨b, fun x hx => hb hx⟩))

theorem sInf_spec (s : Set R) (ne : s.Nonempty) (bdd : BddBelow s) :
    (∀ x ∈ s, sInf s ≤ x) ∧ ∀ b, (∀ x ∈ s, b ≤ x) → b ≤ sInf s := by
  show (∀ x ∈ s, ite _ _ _ ≤ x) ∧ ∀ b, (∀ x ∈ s, b ≤ x) → b ≤ ite _ _ _
  simp only [show s.Nonempty ∧ BddBelow s from ⟨ne, bdd⟩]
  obtain ⟨y, hy⟩ := ne
  have spec := sSup_spec (lowerBounds s) bdd ⟨y, fun _ h => h hy⟩
  exact ⟨fun x hx => spec.2 x fun _ h => h hx, fun b hb => spec.1 b hb⟩

noncomputable instance : ConditionallyCompleteLinearOrder R :=
  { linearOrder, LinearOrder.toLattice with
    isLUB_csSup := fun s ne bdd =>
      ⟨fun x hx => (sSup_spec s ne bdd).1 x hx, fun b hb => (sSup_spec s ne bdd).2 b hb⟩
    isGLB_csInf := fun s ne bdd =>
      ⟨fun x hx => (sInf_spec s ne bdd).1 x hx, fun b hb => (sInf_spec s ne bdd).2 b hb⟩
    csSup_of_not_bddAbove := fun s h => by
      show dite _ _ _ = dite _ _ _
      simp only [show ¬ (s.Nonempty ∧ BddAbove s) from fun k => h k.2,
        show ¬ ((∅ : Set R).Nonempty ∧ BddAbove (∅ : Set R)) from fun k => Set.not_nonempty_empty k.1,
        ↓reduceDIte]
    csInf_of_not_bddBelow := fun s h => by
      show ite _ _ _ = ite _ _ _
      simp only [show ¬ (s.Nonempty ∧ BddBelow s) from fun k => h k.2,
        show ¬ ((∅ : Set R).Nonempty ∧ BddBelow (∅ : Set R)) from fun k => Set.not_nonempty_empty k.1,
        ↓reduceIte] }

/-- Symbolum's reals and Mathlib's, as ordered fields: the one isomorphism there is. -/
noncomputable def iso : R ≃+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingIso R ℝ

/-- Symbolum's `LE_BELOW_EVERY_POSITIVE`, read as a theorem about `ℝ`. -/
theorem le_below_every_positive (x : ℝ) (h0 : 0 ≤ x) (h : ∀ y : ℝ, 0 < y → x < y) : x = 0 := by
  have s := Symbolum.LE_BELOW_EVERY_POSITIVE
  simp only [SymB.all, SymB.imp] at s
  have nonneg : (0 : R) ≤ iso.symm x := by simpa using (map_le_map_iff iso.symm).mpr h0
  have below : ∀ y : R, (0 : R) < y → iso.symm x < y := fun y hy => by
    have := (map_lt_map_iff iso.symm).mpr (h (iso y) (by simpa using (map_lt_map_iff iso).mpr hy))
    simpa using this
  have key : iso.symm x = (0 : R) := s (iso.symm x) nonneg below
  simpa using congrArg iso key

/-- Symbolum's `ADD_LE`, read as a theorem about `ℝ`. -/
theorem add_le (x y z u : ℝ) (a : x ≤ y) (b : z ≤ u) : x + z ≤ y + u := by
  have s := Symbolum.ADD_LE
  simp only [SymB.all, SymB.imp] at s
  have h : iso.symm x + iso.symm z ≤ iso.symm y + iso.symm u :=
    s _ _ _ _ ((map_le_map_iff iso.symm).mpr a) ((map_le_map_iff iso.symm).mpr b)
  rwa [← map_add, ← map_add, map_le_map_iff] at h

end Symbolum.Real

#print axioms Symbolum.Real.iso
#print axioms Symbolum.Real.le_below_every_positive
#print axioms Symbolum.Real.add_le
