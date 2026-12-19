/-
  QuotientPoset/Intervals.lean

  Open intervals of `B_n/σ` (Section 5 of the paper: Cohen–Macaulayness).

  For subsets `S ⊊ T`, the open interval `([S],[T])` of `B_n/σ` is `R/σ`, where
  `R = {U : [S] < [U] < [T]}` (`R_iff_interval`).  We prove:

  * `RPoset_star`  : `R` with the action of `σ` satisfies hypothesis (★), so the
                     general theorem gives `Δ(([S],[T])) ≃ |Δ(R)|/σ`;
  * `R_iff_pieces`, `chain_in_piece` : `Δ(R)` is the union of the order complexes
                     of at most four open Boolean intervals ("pieces")
                     `(L, M)` with `L ∈ {S, σS}`, `M ∈ {T, σT}`;
  * `cases_exhaustive` and the case lemmas `case1`, `case2_*`, `case3_*`,
    `case4a_*`, `case4b_*` : in every case, each nonempty intersection of two or
                     more distinct pieces has a least or a greatest element (so its
                     order complex is a cone), and whenever two pieces are disjoint
                     they are interchanged by `σ`.

  The topological/algebraic conclusions drawn from these facts in the paper
  (pieces are spheres, Mayer–Vietoris, transfer for `|G| = 2`) are not
  formalized here.
-/
import QuotientPoset.Boolean

namespace QuotientPoset

variable {n : Nat} (σ : Invol n)

/-- `[U] < [V]` in `B_n/σ` iff `U ⊊ V` or `σU ⊊ V`. -/
theorem qlt_iff (U V : Sub n) :
    (boolPoset σ).qlt U V ↔ Sub.lt U V ∨ Sub.lt (σ.act U) V := by
  show ((Sub.le U V ∨ Sub.le U (σ.act V)) ∧ ¬ (Sub.le V U ∨ Sub.le V (σ.act U))) ↔ _
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
    · exact Or.inr ⟨σ.act_le_swap.2 h1, fun h => h2 (Or.inr h)⟩
  · rintro (h | h)
    · refine ⟨Or.inl h.1, ?_⟩
      rintro (h' | h')
      · exact h.2 h'
      · -- `U ⊆ V ⊆ σU`, so `σU = U` and then `V ⊆ U`
        have hfix : σ.act U = U :=
          (boolPoset σ).fixed_of_comparable U (Or.inl (Sub.le_trans h.1 h'))
        rw [hfix] at h'
        exact h.2 h'
    · refine ⟨Or.inr (σ.act_le_swap.1 h.1), ?_⟩
      rintro (h' | h')
      · -- `σU ⊆ V ⊆ U`, so `σU = U` and then `V ⊆ σU`
        have hfix : σ.act U = U :=
          (boolPoset σ).fixed_of_comparable U (Or.inr (Sub.le_trans h.1 h'))
        apply h.2
        rw [hfix]
        exact h'
      · exact h.2 h'

/-- Representatives of the open interval `([S],[T])` of `B_n/σ`. -/
def R (S T U : Sub n) : Prop :=
  (Sub.lt S U ∨ Sub.lt (σ.act S) U) ∧ (Sub.lt U T ∨ Sub.lt U (σ.act T))

/-- `R` is exactly the set of representatives of the open interval `([S],[T])`. -/
theorem R_iff_interval (S T U : Sub n) :
    R σ S T U ↔ (boolPoset σ).qlt S U ∧ (boolPoset σ).qlt U T := by
  rw [qlt_iff σ S U, qlt_iff σ U T, σ.act_lt_swap (U := U) (V := T)]
  exact Iff.rfl

/-- `R` is `σ`-invariant. -/
theorem R_act (S T U : Sub n) : R σ S T (σ.act U) ↔ R σ S T U := by
  unfold R
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨Or.inr (σ.act_lt_swap.2 h1), Or.inr (σ.act_lt_swap.1 h2)⟩
    · exact ⟨Or.inr (σ.act_lt_swap.2 h1), Or.inl (σ.act_lt_iff.1 h2)⟩
    · exact ⟨Or.inl (σ.act_lt_iff.1 h1), Or.inr (σ.act_lt_swap.1 h2)⟩
    · exact ⟨Or.inl (σ.act_lt_iff.1 h1), Or.inl (σ.act_lt_iff.1 h2)⟩
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨Or.inr (σ.act_lt_iff.2 h1), Or.inr (σ.act_lt_iff.2 h2)⟩
    · exact ⟨Or.inr (σ.act_lt_iff.2 h1), Or.inl (σ.act_lt_swap.2 h2)⟩
    · exact ⟨Or.inl (σ.act_lt_swap.1 h1), Or.inr (σ.act_lt_iff.2 h2)⟩
    · exact ⟨Or.inl (σ.act_lt_swap.1 h1), Or.inl (σ.act_lt_swap.2 h2)⟩

/-- `R` with the restricted action of `σ`. -/
def RPoset (S T : Sub n) : InvPoset {U : Sub n // R σ S T U} where
  le A B := Sub.le A.1 B.1
  le_refl A := Sub.le_refl A.1
  le_antisymm _ _ h1 h2 := Subtype.ext (Sub.le_antisymm h1 h2)
  le_trans _ _ _ h1 h2 := Sub.le_trans h1 h2
  w A := ⟨σ.act A.1, (R_act σ S T A.1).2 A.2⟩
  w_w A := Subtype.ext (σ.act_act A.1)
  w_le _ _ h := σ.act_le h

/-- **Hypothesis (★) holds for every open interval of `B_n/σ`.** -/
theorem RPoset_star (S T : Sub n) : (RPoset σ S T).Star := by
  intro y
  by_cases h : ∃ x : {U : Sub n // R σ S T U}, Sub.le x.1 y.1 ∧ Sub.le x.1 (σ.act y.1)
  · right
    obtain ⟨x, hx1, hx2⟩ := h
    have hxz : Sub.le x.1 (Sub.inter y.1 (σ.act y.1)) := Sub.le_inter.2 ⟨hx1, hx2⟩
    have hzy : Sub.le (Sub.inter y.1 (σ.act y.1)) y.1 := Sub.inter_le_left _ _
    have hzR : R σ S T (Sub.inter y.1 (σ.act y.1)) := by
      refine ⟨?_, ?_⟩
      · rcases x.2.1 with hl | hl
        · exact Or.inl (Sub.lt_of_lt_of_le hl hxz)
        · exact Or.inr (Sub.lt_of_lt_of_le hl hxz)
      · rcases y.2.2 with hu | hu
        · exact Or.inl (Sub.lt_of_le_of_lt hzy hu)
        · exact Or.inr (Sub.lt_of_le_of_lt hzy hu)
    refine ⟨⟨Sub.inter y.1 (σ.act y.1), hzR⟩, hzy, Sub.inter_le_right _ _, ?_⟩
    intro x' h1 h2
    exact Sub.le_inter.2 ⟨h1, h2⟩
  · left
    intro x hx
    exact h ⟨x, hx⟩

/-! ## Pieces -/

/-- The open Boolean interval `(L, M) = {U : L ⊊ U ⊊ M}`. -/
def piece (L M U : Sub n) : Prop := Sub.lt L U ∧ Sub.lt U M

/-- Lower endpoints `S` (`false`) and `σS` (`true`). -/
def lowB (S : Sub n) (a : Bool) : Sub n := if a then σ.act S else S

/-- Upper endpoints `T` (`false`) and `σT` (`true`). -/
def upB (T : Sub n) (b : Bool) : Sub n := if b then σ.act T else T

/-- `R` is the union of the (at most four) pieces `(L, M)`, `L ∈ {S, σS}`,
`M ∈ {T, σT}`. -/
theorem R_iff_pieces (S T U : Sub n) :
    R σ S T U ↔ ∃ a b, piece (lowB σ S a) (upB σ T b) U := by
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨false, false, h1, h2⟩
    · exact ⟨false, true, h1, h2⟩
    · exact ⟨true, false, h1, h2⟩
    · exact ⟨true, true, h1, h2⟩
  · rintro ⟨a, b, h1, h2⟩
    cases a <;> cases b
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inl h1, Or.inr h2⟩
    · exact ⟨Or.inr h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Every chain of `R` lies in a single piece: if `m ⊆ M` both lie in `R`,
some piece contains every `U` with `m ⊆ U ⊆ M`.  Hence `Δ(R)` is the union of
the order complexes of the pieces. -/
theorem chain_in_piece (S T : Sub n) {m M : Sub n} (hm : R σ S T m) (hM : R σ S T M) :
    ∃ a b, ∀ U, Sub.le m U → Sub.le U M → piece (lowB σ S a) (upB σ T b) U := by
  obtain ⟨hl, -⟩ := hm
  obtain ⟨-, hu⟩ := hM
  have key : ∀ (L Up : Sub n), Sub.lt L m → Sub.lt M Up →
      ∀ U, Sub.le m U → Sub.le U M → piece L Up U :=
    fun _ _ h1 h2 _ hU1 hU2 => ⟨Sub.lt_of_lt_of_le h1 hU1, Sub.lt_of_le_of_lt hU2 h2⟩
  rcases hl with hl | hl <;> rcases hu with hu | hu
  · exact ⟨false, false, key _ _ hl hu⟩
  · exact ⟨false, true, key _ _ hl hu⟩
  · exact ⟨true, false, key _ _ hl hu⟩
  · exact ⟨true, true, key _ _ hl hu⟩

/-- `σ` maps the piece `(L, M)` onto the piece `(σL, σM)`. -/
theorem act_piece (L M U : Sub n) : piece (σ.act L) (σ.act M) (σ.act U) ↔ piece L M U := by
  unfold piece
  rw [σ.act_lt_iff, σ.act_lt_iff]

theorem not_le_act_of_ne {T : Sub n} (hT : σ.act T ≠ T) : ¬ Sub.le T (σ.act T) :=
  fun h => hT ((boolPoset σ).fixed_of_comparable T (Or.inl h))

theorem not_act_le_of_ne {T : Sub n} (hT : σ.act T ≠ T) : ¬ Sub.le (σ.act T) T :=
  fun h => hT ((boolPoset σ).fixed_of_comparable T (Or.inr h))

/-- If `σT ≠ T`: `U ⊊ T` and `U ⊊ σT` iff `U ⊆ T ∩ σT`. -/
theorem lt_both_upper {T U : Sub n} (hT : σ.act T ≠ T) :
    (Sub.lt U T ∧ Sub.lt U (σ.act T)) ↔ Sub.le U (Sub.inter T (σ.act T)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact Sub.le_inter.2 ⟨h1.1, h2.1⟩
  · intro h
    have h1 : Sub.le U T := Sub.le_trans h (Sub.inter_le_left _ _)
    have h2 : Sub.le U (σ.act T) := Sub.le_trans h (Sub.inter_le_right _ _)
    refine ⟨⟨h1, fun h' => ?_⟩, ⟨h2, fun h' => ?_⟩⟩
    · exact not_le_act_of_ne σ hT (Sub.le_trans h' h2)
    · exact not_act_le_of_ne σ hT (Sub.le_trans h' h1)

/-- If `σS ≠ S`: `S ⊊ U` and `σS ⊊ U` iff `S ∪ σS ⊆ U`. -/
theorem lt_both_lower {S U : Sub n} (hS : σ.act S ≠ S) :
    (Sub.lt S U ∧ Sub.lt (σ.act S) U) ↔ Sub.le (Sub.union S (σ.act S)) U := by
  constructor
  · rintro ⟨h1, h2⟩
    exact Sub.union_le.2 ⟨h1.1, h2.1⟩
  · intro h
    have h1 : Sub.le S U := Sub.le_trans (Sub.le_union_left _ _) h
    have h2 : Sub.le (σ.act S) U := Sub.le_trans (Sub.le_union_right _ _) h
    refine ⟨⟨h1, fun h' => ?_⟩, ⟨h2, fun h' => ?_⟩⟩
    · exact not_act_le_of_ne σ hS (Sub.le_trans h2 h')
    · exact not_le_act_of_ne σ hS (Sub.le_trans h1 h')

/-! ## The case analysis of Section 5 -/

/-- The cases 1, 2, 3, 4a, 4b are exhaustive. -/
theorem cases_exhaustive (S T : Sub n) :
    (σ.act S = S ∧ σ.act T = T) ∨ (σ.act S ≠ S ∧ σ.act T = T) ∨
    (σ.act S = S ∧ σ.act T ≠ T) ∨
    (σ.act S ≠ S ∧ σ.act T ≠ T ∧ ¬ Sub.le S (σ.act T)) ∨
    (σ.act S ≠ S ∧ σ.act T ≠ T ∧ Sub.le S (σ.act T)) := by
  by_cases h1 : σ.act S = S
  · by_cases h2 : σ.act T = T
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · by_cases h2 : σ.act T = T
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · by_cases h3 : Sub.le S (σ.act T)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))

/-- **Case 1** (`σS = S`, `σT = T`): `R` is the single piece `(S, T)`. -/
theorem case1 {S T : Sub n} (hS : σ.act S = S) (hT : σ.act T = T) (U : Sub n) :
    R σ S T U ↔ piece S T U := by
  unfold R piece
  rw [hS, hT, or_self, or_self]

/-- **Case 2** (`σT = T`): `R = (S,T) ∪ (σS,T)`. -/
theorem case2_pieces {S T : Sub n} (hT : σ.act T = T) (U : Sub n) :
    R σ S T U ↔ piece S T U ∨ piece (σ.act S) T U := by
  unfold R piece
  rw [hT, or_self]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr h1, h2⟩

/-- Case 2: `σ` interchanges the two pieces. -/
theorem case2_swap {S T : Sub n} (hT : σ.act T = T) (U : Sub n) :
    piece S T (σ.act U) ↔ piece (σ.act S) T U := by
  have h := act_piece σ (σ.act S) T U
  rw [σ.act_act, hT] at h
  exact h

/-- Case 2 (`σS ≠ S`): if the two pieces meet, their intersection has least
element `S ∪ σS` (so its order complex is a cone). -/
theorem case2_cone {S T : Sub n} (hS : σ.act S ≠ S)
    (hne : ∃ U, piece S T U ∧ piece (σ.act S) T U) :
    (piece S T (Sub.union S (σ.act S)) ∧ piece (σ.act S) T (Sub.union S (σ.act S))) ∧
    ∀ U, piece S T U → piece (σ.act S) T U → Sub.le (Sub.union S (σ.act S)) U := by
  obtain ⟨U0, ⟨hS0, hT0⟩, ⟨hσS0, -⟩⟩ := hne
  have hJ0 : Sub.le (Sub.union S (σ.act S)) U0 := (lt_both_lower σ hS).1 ⟨hS0, hσS0⟩
  have hlow := (lt_both_lower σ hS).2 (Sub.le_refl (Sub.union S (σ.act S)))
  have hJT : Sub.lt (Sub.union S (σ.act S)) T := Sub.lt_of_le_of_lt hJ0 hT0
  refine ⟨⟨⟨hlow.1, hJT⟩, ⟨hlow.2, hJT⟩⟩, ?_⟩
  intro U h1 h2
  exact (lt_both_lower σ hS).1 ⟨h1.1, h2.1⟩

/-- **Case 3** (`σS = S`): `R = (S,T) ∪ (S,σT)`. -/
theorem case3_pieces {S T : Sub n} (hS : σ.act S = S) (U : Sub n) :
    R σ S T U ↔ piece S T U ∨ piece S (σ.act T) U := by
  unfold R piece
  rw [hS, or_self]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h2⟩

/-- Case 3: `σ` interchanges the two pieces. -/
theorem case3_swap {S T : Sub n} (hS : σ.act S = S) (U : Sub n) :
    piece S T (σ.act U) ↔ piece S (σ.act T) U := by
  have h := act_piece σ S (σ.act T) U
  rw [σ.act_act, hS] at h
  exact h

/-- Case 3 (`σT ≠ T`): if the two pieces meet, their intersection has greatest
element `T ∩ σT`. -/
theorem case3_cone {S T : Sub n} (hT : σ.act T ≠ T)
    (hne : ∃ U, piece S T U ∧ piece S (σ.act T) U) :
    (piece S T (Sub.inter T (σ.act T)) ∧ piece S (σ.act T) (Sub.inter T (σ.act T))) ∧
    ∀ U, piece S T U → piece S (σ.act T) U → Sub.le U (Sub.inter T (σ.act T)) := by
  obtain ⟨U0, ⟨hS0, hT0⟩, ⟨-, hσT0⟩⟩ := hne
  have hK0 : Sub.le U0 (Sub.inter T (σ.act T)) := (lt_both_upper σ hT).1 ⟨hT0, hσT0⟩
  have hup := (lt_both_upper σ hT).2 (Sub.le_refl (Sub.inter T (σ.act T)))
  have hSK : Sub.lt S (Sub.inter T (σ.act T)) := Sub.lt_of_lt_of_le hS0 hK0
  refine ⟨⟨⟨hSK, hup.1⟩, ⟨hSK, hup.2⟩⟩, ?_⟩
  intro U h1 h2
  exact (lt_both_upper σ hT).1 ⟨h1.2, h2.2⟩

/-- **Case 4a** (`S ⊄ σT`): `R = (S,T) ∪ (σS,σT)`. -/
theorem case4a_pieces {S T : Sub n} (hST : ¬ Sub.le S (σ.act T)) (U : Sub n) :
    R σ S T U ↔ piece S T U ∨ piece (σ.act S) (σ.act T) U := by
  unfold R piece
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd (Sub.le_trans h1.1 h2.1) hST
    · exact absurd (σ.act_le_swap.1 (Sub.le_trans h1.1 h2.1)) hST
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, Or.inl h2⟩
    · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Case 4a: the two pieces are disjoint (and interchanged by `σ`, see `act_piece`). -/
theorem case4a_disjoint {S T : Sub n} (hST : ¬ Sub.le S (σ.act T)) (U : Sub n) :
    ¬ (piece S T U ∧ piece (σ.act S) (σ.act T) U) := by
  rintro ⟨⟨h1, -⟩, ⟨-, h2⟩⟩
  exact hST (Sub.le_trans h1.1 h2.1)

/-- `U` lies in every piece indexed by the family `F`. -/
def InterF (S T : Sub n) (F : Bool → Bool → Prop) (U : Sub n) : Prop :=
  ∀ a b, F a b → piece (lowB σ S a) (upB σ T b) U

/-- **Case 4b** (`σS ≠ S`, `σT ≠ T`, `S ⊆ σT`), families using both lower
endpoints: the intersection has least element `S ∪ σS`. -/
theorem case4b_least {S T : Sub n} (hS : σ.act S ≠ S) (hT : σ.act T ≠ T)
    (hST : Sub.le S (σ.act T)) (hlt : Sub.lt S T) (F : Bool → Bool → Prop)
    (hdiff : ∃ a b a' b', F a b ∧ F a' b' ∧ a ≠ a') :
    InterF σ S T F (Sub.union S (σ.act S)) ∧
      ∀ U, InterF σ S T F U → Sub.le (Sub.union S (σ.act S)) U := by
  have hσST : Sub.le (σ.act S) T := σ.act_le_swap.2 hST
  have hσSσT : Sub.le (σ.act S) (σ.act T) := σ.act_le hlt.1
  have hJT : Sub.le (Sub.union S (σ.act S)) T := Sub.union_le.2 ⟨hlt.1, hσST⟩
  have hJσT : Sub.le (Sub.union S (σ.act S)) (σ.act T) := Sub.union_le.2 ⟨hST, hσSσT⟩
  have hlow := (lt_both_lower σ hS).2 (Sub.le_refl (Sub.union S (σ.act S)))
  have hup : Sub.lt (Sub.union S (σ.act S)) T ∧
      Sub.lt (Sub.union S (σ.act S)) (σ.act T) := by
    refine ⟨⟨hJT, fun h => ?_⟩, ⟨hJσT, fun h => ?_⟩⟩
    · exact not_le_act_of_ne σ hT (Sub.le_trans h hJσT)
    · exact not_act_le_of_ne σ hT (Sub.le_trans h hJT)
  refine ⟨?_, ?_⟩
  · intro a b _
    refine ⟨?_, ?_⟩
    · cases a
      · exact hlow.1
      · exact hlow.2
    · cases b
      · exact hup.1
      · exact hup.2
  · intro U hU
    obtain ⟨a, b, a', b', h1, h2, hne⟩ := hdiff
    have p1 := (hU a b h1).1
    have p2 := (hU a' b' h2).1
    cases a <;> cases a'
    · exact absurd rfl hne
    · exact (lt_both_lower σ hS).1 ⟨p1, p2⟩
    · exact (lt_both_lower σ hS).1 ⟨p2, p1⟩
    · exact absurd rfl hne

/-- **Case 4b**, families using a single lower endpoint (hence two different
upper endpoints): the intersection has greatest element `T ∩ σT`. -/
theorem case4b_greatest {S T : Sub n} (hS : σ.act S ≠ S) (hT : σ.act T ≠ T)
    (hST : Sub.le S (σ.act T)) (hlt : Sub.lt S T) (F : Bool → Bool → Prop)
    (hsame : ∀ a b a' b', F a b → F a' b' → a = a')
    (htwo : ∃ a b a' b', F a b ∧ F a' b' ∧ (a ≠ a' ∨ b ≠ b')) :
    InterF σ S T F (Sub.inter T (σ.act T)) ∧
      ∀ U, InterF σ S T F U → Sub.le U (Sub.inter T (σ.act T)) := by
  have hσST : Sub.le (σ.act S) T := σ.act_le_swap.2 hST
  have hσSσT : Sub.le (σ.act S) (σ.act T) := σ.act_le hlt.1
  have hSK : Sub.le S (Sub.inter T (σ.act T)) := Sub.le_inter.2 ⟨hlt.1, hST⟩
  have hσSK : Sub.le (σ.act S) (Sub.inter T (σ.act T)) := Sub.le_inter.2 ⟨hσST, hσSσT⟩
  have hup := (lt_both_upper σ hT).2 (Sub.le_refl (Sub.inter T (σ.act T)))
  have hlow : Sub.lt S (Sub.inter T (σ.act T)) ∧
      Sub.lt (σ.act S) (Sub.inter T (σ.act T)) := by
    refine ⟨⟨hSK, fun h => ?_⟩, ⟨hσSK, fun h => ?_⟩⟩
    · exact not_act_le_of_ne σ hS (Sub.le_trans hσSK h)
    · exact not_le_act_of_ne σ hS (Sub.le_trans hSK h)
  refine ⟨?_, ?_⟩
  · intro a b _
    refine ⟨?_, ?_⟩
    · cases a
      · exact hlow.1
      · exact hlow.2
    · cases b
      · exact hup.1
      · exact hup.2
  · intro U hU
    obtain ⟨a, b, a', b', h1, h2, hne⟩ := htwo
    have ha : a = a' := hsame a b a' b' h1 h2
    have hb : b ≠ b' := by
      cases hne with
      | inl h => exact absurd ha h
      | inr h => exact h
    have p1 := (hU a b h1).2
    have p2 := (hU a' b' h2).2
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact (lt_both_upper σ hT).1 ⟨p1, p2⟩
    · exact (lt_both_upper σ hT).1 ⟨p2, p1⟩
    · exact absurd rfl hb

end QuotientPoset
