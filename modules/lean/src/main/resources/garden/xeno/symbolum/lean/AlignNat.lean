import Exported

/-!
Symbolum's `num` is Lean's `Nat`.

Nothing here reasons about how Symbolum built `num`: only its Peano facts are used, as Symbolum
proved them and as the export carries them, and those determine the structure up to isomorphism.
`ofNat` is a bijection, `+`, `*` and `<` are carried across it, and three theorems of Symbolum's are
read as theorems about `Nat`. Each `Symbolum.<lemma>` below is a lemma of the library, and the
driver exports exactly the ones this file names.
-/

noncomputable instance : Nonempty SymT.num := SymI.num

namespace Symbolum.Nat

theorem or_bridge (p q : Prop) : Sym.«\/» p q = (p ∨ q) := by
  simp only [Sym.«\/», SymB.all, SymB.imp]
  apply propext
  constructor
  · intro h
    exact h (p ∨ q) Or.inl Or.inr
  · intro h r hp hq
    exact h.elim hp hq

theorem induction (P : SymT.num → Prop) (zero : P Sym.ZERO) (succ : ∀ n, P n → P (Sym.SUC n)) :
    ∀ n, P n := by
  have h := Symbolum.NUM_INDUCTION
  simp only [SymB.all, SymB.imp, SymB.and] at h
  exact h P ⟨zero, succ⟩

theorem succ_injective (m n : SymT.num) : Sym.SUC m = Sym.SUC n → m = n := by
  have h := Symbolum.NUM_SUC_INJECTIVE
  simp only [SymB.all, SymB.imp] at h
  exact h m n

theorem succ_ne_zero (n : SymT.num) : Sym.SUC n ≠ Sym.ZERO := by
  have h := Symbolum.NUM_SUC_NOT_ZERO
  simp only [SymB.all, SymB.not] at h
  exact h n

/-- The numeral `n` of Symbolum's `num`. -/
noncomputable def ofNat : Nat → SymT.num
  | 0 => Sym.ZERO
  | n + 1 => Sym.SUC (ofNat n)

theorem ofNat_injective : ∀ m n, ofNat m = ofNat n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h.symm (succ_ne_zero _)
  | _ + 1, 0, h => absurd h (succ_ne_zero _)
  | m + 1, n + 1, h => congrArg (· + 1) (ofNat_injective m n (succ_injective _ _ h))

theorem ofNat_surjective : ∀ x, ∃ n, ofNat n = x :=
  induction _ ⟨0, rfl⟩ fun _ ⟨n, h⟩ => ⟨n + 1, by simp [ofNat, h]⟩

theorem add (m : Nat) : ∀ n, ofNat (m + n) = Sym.NUM_ADD (ofNat m) (ofNat n)
  | 0 => by
    have h := Symbolum.NUM_ADD_ZERO
    simp only [SymB.all] at h
    exact (h _).symm
  | n + 1 => by
    have h := Symbolum.NUM_ADD_SUC
    simp only [SymB.all] at h
    show Sym.SUC (ofNat (m + n)) = _
    rw [add m n, ofNat, h]

theorem mul (m : Nat) : ∀ n, ofNat (m * n) = Sym.NUM_MUL (ofNat m) (ofNat n)
  | 0 => by
    have h := Symbolum.NUM_MUL_ZERO
    simp only [SymB.all] at h
    exact (h _).symm
  | n + 1 => by
    have h := Symbolum.NUM_MUL_SUC
    simp only [SymB.all] at h
    rw [Nat.mul_succ, add, mul m n, ofNat, h]

theorem lt (m : Nat) : ∀ n, Sym.NUM_LT (ofNat m) (ofNat n) ↔ m < n
  | 0 => by
    have h := Symbolum.NUM_NOT_LT_ZERO
    simp only [SymB.all, SymB.not] at h
    exact ⟨fun l => absurd l (h _), fun l => absurd l (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have cases := Symbolum.NUM_LT_SUC_CASES
    have below := Symbolum.NUM_LT_SUC
    have trans := Symbolum.NUM_LT_TRANS
    simp only [SymB.all, SymB.imp, SymB.and, or_bridge] at cases below trans
    constructor
    · intro l
      rcases cases _ _ l with l | e
      · exact Nat.lt_succ_of_lt ((lt m n).mp l)
      · rw [ofNat_injective _ _ e]; exact Nat.lt_succ_self n
    · intro l
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | e
      · exact trans _ _ _ ⟨(lt m n).mpr l, below _⟩
      · subst e; exact below _

/-- Symbolum's totality of `<` on `num`, read as a theorem about `Nat`. -/
theorem lt_total (m n : Nat) : m < n ∨ m = n ∨ n < m := by
  have h := Symbolum.NUM_LT_TOTAL
  simp only [SymB.all, or_bridge] at h
  rcases h (ofNat m) (ofNat n) with l | e | l
  · exact Or.inl ((lt m n).mp l)
  · exact Or.inr (Or.inl (ofNat_injective _ _ e))
  · exact Or.inr (Or.inr ((lt n m).mp l))

/-- Symbolum's commutativity of `+` on `num`, read as a theorem about `Nat`. -/
theorem add_comm (m n : Nat) : m + n = n + m := by
  have h := Symbolum.NUM_ADD_SYM
  simp only [SymB.all] at h
  exact ofNat_injective _ _ (by rw [add, add, h])

/-- Symbolum's distributivity on `num`, read as a theorem about `Nat`. -/
theorem mul_add (k m n : Nat) : k * (m + n) = k * m + k * n := by
  have h := Symbolum.NUM_MUL_DISTRIBUTE
  simp only [SymB.all] at h
  exact ofNat_injective _ _ (by rw [mul, add, add, mul, mul, h])

end Symbolum.Nat

#print axioms Symbolum.Nat.lt_total
#print axioms Symbolum.Nat.add_comm
#print axioms Symbolum.Nat.mul_add
