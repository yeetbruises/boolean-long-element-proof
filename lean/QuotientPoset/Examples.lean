/-
  QuotientPoset/Examples.lean

  The hypothesis (★) of Theorem A is not automatic.  For the "bowtie"
  `{a, b} < {c, d}` with `w` swapping `a ↔ b` and `c ↔ d`, the common lower
  bounds of `c` and `w c = d` are `{a, b}`, which has no greatest element.
  (In the paper we note that here `Δ(P/w)` is an edge while `|Δ(P)|/w` is a
  circle, so the conclusion of Theorem A fails as well; that topological
  statement is not formalized.)
-/
import QuotientPoset.InvolutionPoset

namespace QuotientPoset

/-- `0, 1 < 2, 3` on `Fin 4`. -/
abbrev bowtieLe (x y : Fin 4) : Prop := x = y ∨ (x.val ≤ 1 ∧ 2 ≤ y.val)

/-- The involution `0 ↔ 1`, `2 ↔ 3`. -/
def bowtieW (x : Fin 4) : Fin 4 :=
  if x.val = 0 then 1 else if x.val = 1 then 0 else if x.val = 2 then 3 else 2

def bowtie : InvPoset (Fin 4) where
  le := bowtieLe
  le_refl _ := Or.inl rfl
  le_antisymm := by decide
  le_trans := by decide
  w := bowtieW
  w_w := by decide
  w_le := by decide

/-- Hypothesis (★) fails for the bowtie. -/
theorem bowtie_not_star : ¬ bowtie.Star := by
  intro h
  rcases h 2 with h | ⟨z, hz1, hz2, hz3⟩
  · exact h 0 (show bowtieLe 0 2 ∧ bowtieLe 0 (bowtieW 2) by decide)
  · have h0 := hz3 0 (show bowtieLe 0 2 by decide) (show bowtieLe 0 (bowtieW 2) by decide)
    have h1 := hz3 1 (show bowtieLe 1 2 by decide) (show bowtieLe 1 (bowtieW 2) by decide)
    have key : ∀ z : Fin 4, bowtieLe z 2 → bowtieLe z (bowtieW 2) → bowtieLe 0 z →
        bowtieLe 1 z → False := by decide
    exact key z hz1 hz2 h0 h1

end QuotientPoset
