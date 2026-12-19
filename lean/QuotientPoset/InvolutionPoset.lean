/-
  QuotientPoset/InvolutionPoset.lean

  Order-theoretic lemmas about a partial order `P` with an order-preserving
  involution `w`, i.e. an action of the two-element group `G = {id, w}`.

  These are exactly the combinatorial inputs used in the proof of Theorem A of
  the accompanying paper (`paper/quotient_long_element.pdf`):

  * `fixed_of_comparable`            — Lemma 2.1
  * `qle_*`, `qlt`, `lift_chain`     — Lemma 2.2 (the quotient order; chain lifting)
  * `fixed_of_subset_chain`, `condB` — Lemma 2.3 (regularity / Bredon's condition (B))
  * `phi_mono`                       — the comparison map `[σ] ↦ [max σ]` is well defined
                                       and order preserving (Section 3, Step 1)
  * `fiber_rep`, `ident_subset`      — description of the fibres (Section 3, Step 2)
  * `meet_fixed`, `meet_ideal`,
    `insert_isChain`, `wImg_insert`  — consequences of hypothesis (★) used to contract
                                       the fibres (Section 3, Step 3)

  The topological steps of the proof (geometric realization, orbit spaces,
  Quillen's fiber lemma, collapsing a contractible subcomplex) are *not*
  formalized here; see the README for the precise boundary.
-/

namespace QuotientPoset

/-- A partial order on `α` together with an order-preserving involution `w`. -/
structure InvPoset (α : Type) where
  le : α → α → Prop
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z
  w : α → α
  w_w : ∀ x, w (w x) = x
  w_le : ∀ x y, le x y → le (w x) (w y)

/-- Subsets of `α`, as predicates. -/
abbrev PSet (α : Type) := α → Prop

/-- Inclusion of sets. -/
def Subset {α : Type} (c d : PSet α) : Prop := ∀ a, c a → d a

/-- Adding the point `z` to a set (coning off with apex `z`). -/
def insertPt {α : Type} (z : α) (σ : PSet α) : PSet α := fun a => σ a ∨ a = z

namespace InvPoset

variable {α : Type} (P : InvPoset α)

theorem w_le_iff (x y : α) : P.le (P.w x) (P.w y) ↔ P.le x y := by
  constructor
  · intro h
    have h' := P.w_le _ _ h
    rw [P.w_w, P.w_w] at h'
    exact h'
  · exact P.w_le x y

/-- `w x ≤ y ↔ x ≤ w y`. -/
theorem w_le_swap (x y : α) : P.le (P.w x) y ↔ P.le x (P.w y) := by
  constructor
  · intro h
    have h' := P.w_le _ _ h
    rw [P.w_w] at h'
    exact h'
  · intro h
    have h' := P.w_le _ _ h
    rw [P.w_w] at h'
    exact h'

theorem w_inj {x y : α} (h : P.w x = P.w y) : x = y := by
  have h' := congrArg P.w h
  rw [P.w_w, P.w_w] at h'
  exact h'

/-! ## Lemma 2.1 -/

/-- **Lemma 2.1.** An element that is comparable with its image under `w`
is fixed by `w`. -/
theorem fixed_of_comparable (x : α) (h : P.le x (P.w x) ∨ P.le (P.w x) x) :
    P.w x = x := by
  cases h with
  | inl h =>
    have h2 : P.le (P.w x) x := by
      have h' := P.w_le _ _ h
      rw [P.w_w] at h'
      exact h'
    exact P.le_antisymm _ _ h2 h
  | inr h =>
    have h2 : P.le x (P.w x) := by
      have h' := P.w_le _ _ h
      rw [P.w_w] at h'
      exact h'
    exact P.le_antisymm _ _ h h2

/-! ## Sets, chains and the action of `G = {id, w}` on sets -/

/-- `c` is a chain: any two of its elements are comparable. -/
def IsChain (c : PSet α) : Prop := ∀ a b, c a → c b → P.le a b ∨ P.le b a

/-- The image `w(c)`.  Since `w` is an involution, `b ∈ w(c) ↔ w b ∈ c`. -/
def wImg (c : PSet α) : PSet α := fun b => c (P.w b)

/-- The action of `g ∈ G = {id, w}` on sets; `g = true` stands for `w`. -/
def act (g : Bool) (c : PSet α) : PSet α := if g then P.wImg c else c

/-- The action of `g ∈ G` on elements. -/
def act1 (g : Bool) (x : α) : α := if g then P.w x else x

theorem wImg_wImg (c : PSet α) (a : α) : P.wImg (P.wImg c) a ↔ c a := by
  unfold wImg
  rw [P.w_w]

theorem mem_wImg_w (c : PSet α) (a : α) : P.wImg c (P.w a) ↔ c a := by
  unfold wImg
  rw [P.w_w]

theorem isChain_wImg {c : PSet α} (hc : P.IsChain c) : P.IsChain (P.wImg c) := by
  intro a b ha hb
  cases hc _ _ ha hb with
  | inl h => exact Or.inl ((P.w_le_iff a b).1 h)
  | inr h => exact Or.inr ((P.w_le_iff b a).1 h)

theorem isChain_act {c : PSet α} (hc : P.IsChain c) (g : Bool) : P.IsChain (P.act g c) := by
  cases g
  · exact hc
  · exact P.isChain_wImg hc

theorem subset_wImg {c d : PSet α} (h : Subset c d) : Subset (P.wImg c) (P.wImg d) :=
  fun a ha => h (P.w a) ha

theorem subset_act {c d : PSet α} (h : Subset c d) (g : Bool) :
    Subset (P.act g c) (P.act g d) := by
  cases g
  · exact h
  · exact P.subset_wImg h

/-! ## Lemma 2.3: regularity of the action on chains -/

/-- **Lemma 2.3 (core).** If a set `s` and its image `w(s)` both lie in one
chain `t`, then `w` fixes every element of `s`. -/
theorem fixed_of_subset_chain {s t : PSet α} (ht : P.IsChain t)
    (hs : Subset s t) (hws : Subset (P.wImg s) t) : ∀ a, s a → P.w a = a := by
  intro a ha
  have h1 : t a := hs a ha
  have h2 : t (P.w a) := hws (P.w a) ((P.mem_wImg_w s a).2 ha)
  exact P.fixed_of_comparable a (ht a (P.w a) h1 h2)

/-- ... hence `w(s) = s`. -/
theorem wImg_eq_of_subset_chain {s t : PSet α} (ht : P.IsChain t)
    (hs : Subset s t) (hws : Subset (P.wImg s) t) : ∀ a, P.wImg s a ↔ s a := by
  intro a
  constructor
  · intro h
    -- `h : s (w a)`, and `w` fixes `w a`
    have hfix : P.w (P.w a) = P.w a := P.fixed_of_subset_chain ht hs hws (P.w a) h
    rw [P.w_w] at hfix
    -- `hfix : a = w a`
    have : s (P.w a) := h
    rw [← hfix] at this
    exact this
  · intro h
    have hfix : P.w a = a := P.fixed_of_subset_chain ht hs hws a h
    show s (P.w a)
    rw [hfix]
    exact h

/-- **Lemma 2.3 (Bredon's condition (B) for chains of chains).**
Let `σ ⊆ τ` with `τ` a chain and let `g, h ∈ G`.  If `g·σ ⊆ h·τ`, then
`g·σ = h·σ`.  (Applied with `τ` the largest member of a chain of chains, this
says that a chain of chains `σ₀ ⊆ ⋯ ⊆ σ_k` together with translates
`g₀σ₀ ⊆ ⋯ ⊆ g_kσ_k` is the translate of the original by the single element
`g_k`.) -/
theorem condB {σ τ : PSet α} (hτ : P.IsChain τ) (hστ : Subset σ τ) (g h : Bool)
    (hsub : Subset (P.act g σ) (P.act h τ)) : ∀ a, P.act g σ a ↔ P.act h σ a := by
  cases g <;> cases h
  · intro a; exact Iff.rfl
  · -- g = id, h = w : σ ⊆ w(τ); show σ = w(σ)
    -- put u := w(σ) ⊆ w(τ) (a chain); then w(u) = σ ⊆ w(τ) as well
    have hτ' : P.IsChain (P.wImg τ) := P.isChain_wImg hτ
    have hu : Subset (P.wImg σ) (P.wImg τ) := P.subset_wImg hστ
    have hwu : Subset (P.wImg (P.wImg σ)) (P.wImg τ) := by
      intro a ha
      exact hsub a ((P.wImg_wImg σ a).1 ha)
    have key := P.wImg_eq_of_subset_chain hτ' hu hwu
    intro a
    show σ a ↔ P.wImg σ a
    rw [← P.wImg_wImg σ a]
    exact key a
  · -- g = w, h = id : w(σ) ⊆ τ and σ ⊆ τ; show w(σ) = σ
    intro a
    exact P.wImg_eq_of_subset_chain hτ hστ hsub a
  · intro a; exact Iff.rfl

/-! ## Lemma 2.2: the quotient order and chain lifting -/

/-- The order of the quotient poset `P/G` on representatives:
`[x] ≤ [y]` iff `x ≤ y` or `x ≤ w y`. -/
def qle (x y : α) : Prop := P.le x y ∨ P.le x (P.w y)

/-- The strict order of `P/G` on representatives. -/
def qlt (x y : α) : Prop := P.qle x y ∧ ¬ P.qle y x

theorem qle_refl (x : α) : P.qle x x := Or.inl (P.le_refl x)

theorem qle_w_right (x y : α) : P.qle x (P.w y) ↔ P.qle x y := by
  unfold qle
  rw [P.w_w]
  exact Or.comm

theorem qle_w_left (x y : α) : P.qle (P.w x) y ↔ P.qle x y := by
  unfold qle
  rw [P.w_le_swap x y, P.w_le_iff x y]
  exact Or.comm

theorem qle_trans (x y z : α) : P.qle x y → P.qle y z → P.qle x z := by
  intro h1 h2
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (P.le_trans _ _ _ h1 h2)
    | inr h2 => exact Or.inr (P.le_trans _ _ _ h1 h2)
  | inr h1 =>
    cases h2 with
    | inl h2 => exact Or.inr (P.le_trans _ _ _ h1 (P.w_le _ _ h2))
    | inr h2 =>
      have h2' : P.le (P.w y) z := by
        have := P.w_le _ _ h2
        rw [P.w_w] at this
        exact this
      exact Or.inl (P.le_trans _ _ _ h1 h2')

/-- **Lemma 2.2 (antisymmetry).** If `[x] ≤ [y]` and `[y] ≤ [x]` then `x` and `y`
lie in the same orbit; hence `P/G` is a partial order. -/
theorem qle_antisymm (x y : α) : P.qle x y → P.qle y x → y = x ∨ y = P.w x := by
  intro h1 h2
  cases h1 with
  | inl h1 =>
    cases h2 with
    | inl h2 => exact Or.inl (P.le_antisymm _ _ h2 h1)
    | inr h2 =>
      -- x ≤ y ≤ w x, so x is fixed, hence y = x
      have hx : P.w x = x := P.fixed_of_comparable x (Or.inl (P.le_trans _ _ _ h1 h2))
      rw [hx] at h2
      exact Or.inl (P.le_antisymm _ _ h2 h1)
  | inr h1 =>
    cases h2 with
    | inl h2 =>
      -- y ≤ x ≤ w y, so y is fixed and x ≤ y
      have hy : P.w y = y := P.fixed_of_comparable y (Or.inl (P.le_trans _ _ _ h2 h1))
      rw [hy] at h1
      exact Or.inl (P.le_antisymm _ _ h2 h1)
    | inr h2 =>
      -- x ≤ w y and y ≤ w x give w y ≤ x, so x = w y and y = w x
      have h2' : P.le (P.w y) x := by
        have := P.w_le _ _ h2
        rw [P.w_w] at this
        exact this
      have hxy : x = P.w y := P.le_antisymm _ _ h1 h2'
      right
      rw [hxy, P.w_w]

/-- One step of chain lifting. -/
theorem exists_lift_step (g : Bool) (y z : α) (h : P.qle y z) :
    ∃ b : Bool, P.le (P.act1 g y) (P.act1 b z) := by
  cases g with
  | false =>
    cases h with
    | inl h => exact ⟨false, h⟩
    | inr h => exact ⟨true, h⟩
  | true =>
    cases h with
    | inl h => exact ⟨true, P.w_le _ _ h⟩
    | inr h =>
      refine ⟨false, ?_⟩
      have h' := P.w_le _ _ h
      rw [P.w_w] at h'
      exact h'

/-- **Lemma 2.2 (chain lifting).** A chain `[x₀] ≤ [x₁] ≤ ⋯ ≤ [x_k]` in `P/G`
lifts to a chain of representatives `g₀x₀ ≤ g₁x₁ ≤ ⋯ ≤ g_kx_k` in `P`. -/
theorem lift_chain (x : Nat → α) (k : Nat) (hx : ∀ i, i < k → P.qle (x i) (x (i + 1))) :
    ∃ g : Nat → Bool, ∀ i, i < k → P.le (P.act1 (g i) (x i)) (P.act1 (g (i + 1)) (x (i + 1))) := by
  induction k with
  | zero => exact ⟨fun _ => false, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
    obtain ⟨b, hb⟩ := P.exists_lift_step (g k) (x k) (x (k + 1)) (hx k (Nat.lt_succ_self k))
    refine ⟨fun i => if i = k + 1 then b else g i, ?_⟩
    intro i hi
    show P.le (P.act1 (if i = k + 1 then b else g i) (x i))
      (P.act1 (if i + 1 = k + 1 then b else g (i + 1)) (x (i + 1)))
    by_cases hlt : i < k
    · have hne1 : ¬ (i = k + 1) := by omega
      have hne2 : ¬ (i + 1 = k + 1) := by omega
      rw [ite_eq_right hne1, ite_eq_right hne2]
      exact hg i hlt
    · have hieq : i = k := by omega
      have hne1 : ¬ (i = k + 1) := by omega
      have heq2 : i + 1 = k + 1 := by omega
      rw [ite_eq_right hne1, ite_eq_left heq2, hieq]
      exact hb

/-! ## The comparison map `φ : Ch(P)/G → P/G`, `[σ] ↦ [max σ]` -/

/-- `m` is the greatest element of `c`. -/
def IsGreatest (c : PSet α) (m : α) : Prop := c m ∧ ∀ a, c a → P.le a m

theorem isGreatest_wImg {c : PSet α} {m : α} (h : P.IsGreatest c m) :
    P.IsGreatest (P.wImg c) (P.w m) := by
  refine ⟨(P.mem_wImg_w c m).2 h.1, ?_⟩
  intro a ha
  -- ha : c (w a), so w a ≤ m, hence a ≤ w m
  exact (P.w_le_swap a m).1 (h.2 (P.w a) ha)

/-- **φ is well defined and order preserving.**  If `σ ⊆ g·τ` and `m`, `M` are
the greatest elements of `σ` and `τ`, then `[m] ≤ [M]` in `P/G`.  (Taking
`σ = g·τ` shows that `[max σ]` only depends on the orbit of `σ`.) -/
theorem phi_mono {σ τ : PSet α} {m M : α} (hm : P.IsGreatest σ m)
    (hM : P.IsGreatest τ M) (g : Bool) (hsub : Subset σ (P.act g τ)) : P.qle m M := by
  cases g
  · exact Or.inl (hM.2 m (hsub m hm.1))
  · -- `w m ∈ τ`, so `w m ≤ M`, i.e. `m ≤ w M`
    have h : P.le (P.w m) M := hM.2 (P.w m) (hsub m hm.1)
    exact Or.inr ((P.w_le_swap m M).1 h)

/-! ## The fibres of `φ` -/

/-- The `G`-invariant down-set `P_{≤y} ∪ P_{≤wy}`: the fibre of `φ` over `[y]`
consists of the orbits of chains of this set. -/
def fiberBase (y : α) : PSet α := fun a => P.le a y ∨ P.le a (P.w y)

theorem fiberBase_w (y a : α) : P.fiberBase y (P.w a) ↔ P.fiberBase y a := by
  unfold fiberBase
  rw [P.w_le_swap a y, P.w_le_iff a y]
  exact Or.comm

/-- A chain `σ` with greatest element `m` and `[m] ≤ [y]` lies in `P_{≤y}` or
in `P_{≤wy}`; in particular the fibre of `φ` over `[y]` is the set of orbits
of chains of `fiberBase y`. -/
theorem fiber_cases {σ : PSet α} {m y : α} (hm : P.IsGreatest σ m) (h : P.qle m y) :
    Subset σ (fun a => P.le a y) ∨ Subset σ (fun a => P.le a (P.w y)) := by
  cases h with
  | inl h => exact Or.inl (fun a ha => P.le_trans _ _ _ (hm.2 a ha) h)
  | inr h => exact Or.inr (fun a ha => P.le_trans _ _ _ (hm.2 a ha) h)

/-- Every chain of `fiberBase y` (with a greatest element) has a translate
inside `P_{≤y}`.  Hence the fibre over `[y]` is the image of the chains of the
cone `P_{≤y}`. -/
theorem fiber_rep {σ : PSet α} {m y : α} (hm : P.IsGreatest σ m)
    (hσ : Subset σ (P.fiberBase y)) : ∃ g : Bool, Subset (P.act g σ) (fun a => P.le a y) := by
  cases hσ m hm.1 with
  | inl h => exact ⟨false, fun a ha => P.le_trans _ _ _ (hm.2 a ha) h⟩
  | inr h =>
    refine ⟨true, ?_⟩
    intro a ha
    -- ha : σ (w a), so w a ≤ m ≤ w y, hence a ≤ y
    have h1 : P.le (P.w a) (P.w y) := P.le_trans _ _ _ (hm.2 (P.w a) ha) h
    exact (P.w_le_iff a y).1 h1

/-- Identifications inside the cone: if both `σ` and `w(σ)` lie in `P_{≤y}`,
then `σ ⊆ P_{≤y} ∩ P_{≤wy}`. -/
theorem ident_subset {σ : PSet α} {y : α} (h1 : Subset σ (fun a => P.le a y))
    (h2 : Subset (P.wImg σ) (fun a => P.le a y)) :
    Subset σ (fun a => P.le a y ∧ P.le a (P.w y)) := by
  intro a ha
  refine ⟨h1 a ha, ?_⟩
  have : P.le (P.w a) y := h2 (P.w a) ((P.mem_wImg_w σ a).2 ha)
  exact (P.w_le_swap a y).1 this

/-! ## Hypothesis (★) -/

/-- **Hypothesis (★).** For every `y`, the common lower bounds of `y` and `w y`
either do not exist or have a greatest element. -/
def Star : Prop :=
  ∀ y, (∀ x, ¬ (P.le x y ∧ P.le x (P.w y))) ∨
    ∃ z, P.le z y ∧ P.le z (P.w y) ∧ ∀ x, P.le x y → P.le x (P.w y) → P.le x z

/-- Under (★) the meet `z` of `y` and `w y` is fixed by `w`. -/
theorem meet_fixed {y z : α} (hz1 : P.le z y) (hz2 : P.le z (P.w y))
    (hz3 : ∀ x, P.le x y → P.le x (P.w y) → P.le x z) : P.w z = z := by
  have a1 : P.le (P.w z) y := (P.w_le_swap z y).2 hz2
  have a2 : P.le (P.w z) (P.w y) := P.w_le _ _ hz1
  exact P.fixed_of_comparable z (Or.inr (hz3 (P.w z) a1 a2))

/-- Under (★) the intersection `P_{≤y} ∩ P_{≤wy}` is the principal ideal `P_{≤z}`. -/
theorem meet_ideal {y z : α} (hz1 : P.le z y) (hz2 : P.le z (P.w y))
    (hz3 : ∀ x, P.le x y → P.le x (P.w y) → P.le x z) (x : α) :
    (P.le x y ∧ P.le x (P.w y)) ↔ P.le x z := by
  constructor
  · intro h; exact hz3 x h.1 h.2
  · intro h; exact ⟨P.le_trans _ _ _ h hz1, P.le_trans _ _ _ h hz2⟩

/-- Coning off: a chain below `z` stays a chain after adding `z`. -/
theorem insert_isChain {σ : PSet α} {z : α} (hσ : P.IsChain σ)
    (hz : Subset σ (fun a => P.le a z)) : P.IsChain (insertPt z σ) := by
  intro a b ha hb
  cases ha with
  | inl ha =>
    cases hb with
    | inl hb => exact hσ a b ha hb
    | inr hb => subst hb; exact Or.inl (hz a ha)
  | inr ha =>
    subst ha
    cases hb with
    | inl hb => exact Or.inr (hz b hb)
    | inr hb => subst hb; exact Or.inl (P.le_refl _)

/-- Coning off commutes with the action when the apex is fixed: if `w z = z`
then `w(σ ∪ {z}) = w(σ) ∪ {z}`.  This is the equivariance of the cone
contraction used to show that `|Δ(P_{≤z})|/G` is contractible. -/
theorem wImg_insert {σ : PSet α} {z : α} (hz : P.w z = z) (a : α) :
    P.wImg (insertPt z σ) a ↔ insertPt z (P.wImg σ) a := by
  unfold wImg insertPt
  constructor
  · intro h
    cases h with
    | inl h => exact Or.inl h
    | inr h =>
      right
      have := congrArg P.w h
      rw [P.w_w, hz] at this
      exact this
  · intro h
    cases h with
    | inl h => exact Or.inl h
    | inr h => right; rw [h, hz]

end InvPoset

end QuotientPoset
