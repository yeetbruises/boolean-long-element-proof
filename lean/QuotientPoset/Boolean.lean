/-
  QuotientPoset/Boolean.lean

  The Boolean algebra `B_n` (subsets of `Fin n`) with the action of an
  involutive permutation `σ` of `Fin n` — in particular the long element
  `w₀ : i ↦ n-1-i` (0-indexed).  We show that the proper part `B̄_n` with
  this action is an `InvPoset` satisfying hypothesis (★) (Section 4 of the
  paper), so the general theorem applies to `B̄_n/σ`.
-/
import QuotientPoset.InvolutionPoset

namespace QuotientPoset

/-- Subsets of `Fin n`, as Boolean functions. -/
abbrev Sub (n : Nat) := Fin n → Bool

namespace Sub

variable {n : Nat}

/-- Inclusion `U ⊆ V`. -/
def le (U V : Sub n) : Prop := ∀ i, U i = true → V i = true

/-- Strict inclusion `U ⊊ V`. -/
def lt (U V : Sub n) : Prop := le U V ∧ ¬ le V U

def inter (U V : Sub n) : Sub n := fun i => U i && V i

def union (U V : Sub n) : Sub n := fun i => U i || V i

/-- `U` is neither empty nor all of `Fin n`. -/
def Proper (U : Sub n) : Prop := (∃ i, U i = true) ∧ (∃ i, U i = false)

theorem le_refl (U : Sub n) : le U U := fun _ h => h

theorem le_trans {U V W : Sub n} (h1 : le U V) (h2 : le V W) : le U W :=
  fun i h => h2 i (h1 i h)

theorem le_antisymm {U V : Sub n} (h1 : le U V) (h2 : le V U) : U = V := by
  funext i
  cases hU : U i <;> cases hV : V i
  · rfl
  · have := h2 i hV
    rw [hU] at this
    exact absurd this (by decide)
  · have := h1 i hU
    rw [hV] at this
    exact absurd this (by decide)
  · rfl

theorem le_inter {U V W : Sub n} : le U (inter V W) ↔ le U V ∧ le U W := by
  constructor
  · intro h
    constructor
    · intro i hi
      have := h i hi
      simp only [inter, Bool.and_eq_true] at this
      exact this.1
    · intro i hi
      have := h i hi
      simp only [inter, Bool.and_eq_true] at this
      exact this.2
  · intro h i hi
    simp only [inter, Bool.and_eq_true]
    exact ⟨h.1 i hi, h.2 i hi⟩

theorem inter_le_left (V W : Sub n) : le (inter V W) V := by
  intro i hi
  simp only [inter, Bool.and_eq_true] at hi
  exact hi.1

theorem inter_le_right (V W : Sub n) : le (inter V W) W := by
  intro i hi
  simp only [inter, Bool.and_eq_true] at hi
  exact hi.2

theorem union_le {U V W : Sub n} : le (union U V) W ↔ le U W ∧ le V W := by
  constructor
  · intro h
    constructor
    · intro i hi
      apply h i
      simp only [union, Bool.or_eq_true]
      exact Or.inl hi
    · intro i hi
      apply h i
      simp only [union, Bool.or_eq_true]
      exact Or.inr hi
  · intro h i hi
    simp only [union, Bool.or_eq_true] at hi
    cases hi with
    | inl hi => exact h.1 i hi
    | inr hi => exact h.2 i hi

theorem le_union_left (U V : Sub n) : le U (union U V) := (union_le.1 (le_refl _)).1

theorem le_union_right (U V : Sub n) : le V (union U V) := (union_le.1 (le_refl _)).2

theorem lt_of_lt_of_le {U V W : Sub n} (h1 : lt U V) (h2 : le V W) : lt U W :=
  ⟨le_trans h1.1 h2, fun h => h1.2 (le_trans h2 h)⟩

theorem lt_of_le_of_lt {U V W : Sub n} (h1 : le U V) (h2 : lt V W) : lt U W :=
  ⟨le_trans h1 h2.1, fun h => h2.2 (le_trans h h1)⟩

end Sub

/-- An involutive permutation of `Fin n`. -/
structure Invol (n : Nat) where
  π : Fin n → Fin n
  π_π : ∀ i, π (π i) = i

namespace Invol

variable {n : Nat} (σ : Invol n)

/-- The induced action on subsets: `i ∈ σ·U ↔ σ(i) ∈ U` (as `σ = σ⁻¹`). -/
def act (U : Sub n) : Sub n := fun i => U (σ.π i)

theorem act_act (U : Sub n) : σ.act (σ.act U) = U := by
  funext i
  show U (σ.π (σ.π i)) = U i
  rw [σ.π_π]

theorem act_le {U V : Sub n} (h : Sub.le U V) : Sub.le (σ.act U) (σ.act V) :=
  fun i hi => h (σ.π i) hi

theorem act_le_iff {U V : Sub n} : Sub.le (σ.act U) (σ.act V) ↔ Sub.le U V := by
  constructor
  · intro h
    have := σ.act_le h
    rw [σ.act_act, σ.act_act] at this
    exact this
  · exact σ.act_le

/-- `σU ⊆ V ↔ U ⊆ σV`. -/
theorem act_le_swap {U V : Sub n} : Sub.le (σ.act U) V ↔ Sub.le U (σ.act V) := by
  constructor
  · intro h
    have := σ.act_le h
    rw [σ.act_act] at this
    exact this
  · intro h
    have := σ.act_le h
    rw [σ.act_act] at this
    exact this

theorem act_lt_iff {U V : Sub n} : Sub.lt (σ.act U) (σ.act V) ↔ Sub.lt U V := by
  unfold Sub.lt
  rw [σ.act_le_iff, σ.act_le_iff]

theorem act_lt_swap {U V : Sub n} : Sub.lt (σ.act U) V ↔ Sub.lt U (σ.act V) := by
  unfold Sub.lt
  rw [σ.act_le_swap (U := U) (V := V), ← σ.act_le_swap (U := V) (V := U)]

theorem act_inter (U V : Sub n) : σ.act (Sub.inter U V) = Sub.inter (σ.act U) (σ.act V) := rfl

theorem act_union (U V : Sub n) : σ.act (Sub.union U V) = Sub.union (σ.act U) (σ.act V) := rfl

theorem act_proper {U : Sub n} (h : Sub.Proper U) : Sub.Proper (σ.act U) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  refine ⟨⟨σ.π i, ?_⟩, ⟨σ.π j, ?_⟩⟩
  · show U (σ.π (σ.π i)) = true
    rw [σ.π_π]
    exact hi
  · show U (σ.π (σ.π j)) = false
    rw [σ.π_π]
    exact hj

end Invol

/-- The long element `w₀ = [n, n-1, …, 1]` of `S_n`, written 0-indexed as
`i ↦ n - 1 - i`. -/
def w0 (n : Nat) : Invol n where
  π i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  π_π i := by
    apply Fin.ext
    show n - 1 - (n - 1 - i.val) = i.val
    have := i.isLt
    omega

/-- The Boolean algebra `B_n` with the action of `σ`. -/
def boolPoset {n : Nat} (σ : Invol n) : InvPoset (Sub n) where
  le := Sub.le
  le_refl := Sub.le_refl
  le_antisymm := fun _ _ h1 h2 => Sub.le_antisymm h1 h2
  le_trans := fun _ _ _ h1 h2 => Sub.le_trans h1 h2
  w := σ.act
  w_w := σ.act_act
  w_le := fun _ _ h => σ.act_le h

/-- The proper part `B̄_n = B_n ∖ {∅, [n]}`. -/
def ProperSub (n : Nat) : Type := {U : Sub n // Sub.Proper U}

/-- The proper part `B̄_n` with the action of `σ`. -/
def properPoset {n : Nat} (σ : Invol n) : InvPoset (ProperSub n) where
  le A B := Sub.le A.1 B.1
  le_refl A := Sub.le_refl A.1
  le_antisymm _ _ h1 h2 := Subtype.ext (Sub.le_antisymm h1 h2)
  le_trans _ _ _ h1 h2 := Sub.le_trans h1 h2
  w A := ⟨σ.act A.1, σ.act_proper A.2⟩
  w_w A := Subtype.ext (σ.act_act A.1)
  w_le _ _ h := σ.act_le h

/-- **Hypothesis (★) holds for `B̄_n` and every involution `σ`** (in
particular for `w₀`): the common lower bounds of `y` and `σy` in `B̄_n` are
either empty or have the greatest element `y ∩ σy`. -/
theorem properPoset_star {n : Nat} (σ : Invol n) : (properPoset σ).Star := by
  intro y
  by_cases h : ∃ x : ProperSub n, Sub.le x.1 y.1 ∧ Sub.le x.1 (σ.act y.1)
  · right
    obtain ⟨x, hx1, hx2⟩ := h
    have hzp : Sub.Proper (Sub.inter y.1 (σ.act y.1)) := by
      obtain ⟨⟨i, hi⟩, _⟩ := x.2
      obtain ⟨_, ⟨j, hj⟩⟩ := y.2
      refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
      · simp only [Sub.inter, Bool.and_eq_true]
        exact ⟨hx1 i hi, hx2 i hi⟩
      · simp only [Sub.inter, hj, Bool.false_and]
    refine ⟨⟨Sub.inter y.1 (σ.act y.1), hzp⟩, Sub.inter_le_left _ _, Sub.inter_le_right _ _, ?_⟩
    intro x' h1 h2
    exact Sub.le_inter.2 ⟨h1, h2⟩
  · left
    intro x hx
    exact h ⟨x, hx⟩

/-- The same statement for `w₀`. -/
theorem w0_star (n : Nat) : (properPoset (w0 n)).Star := properPoset_star (w0 n)

end QuotientPoset
