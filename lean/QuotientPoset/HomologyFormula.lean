/-
  QuotientPoset/HomologyFormula.lean

  Index bookkeeping for Corollary B of the paper.  Hallam–Machacek's
  Conjecture 3.5 lists the reduced integral homology of `Δ(P̄_n)` for `n ≥ 6`
  by cases.  Once `Δ(P̄_n) ≃ S^{⌈n/2⌉-2} * ℝP^{⌊n/2⌋-1}` is known, the homology is
  the `(⌈n/2⌉-1)`-fold shift of the reduced homology of `ℝP^{⌊n/2⌋-1}`.
  Here we check, for *all* `n ≥ 2` and all degrees `i`, that the two case lists
  agree.  (The homology of `ℝP^m` and the suspension shift themselves are
  classical facts, encoded in `rpH` and `joinFormula`, not proved here.)
-/

namespace QuotientPoset

/-- The groups that occur: `0`, `ℤ`, `ℤ/2`. -/
inductive Grp where
  | zero
  | Z
  | Z2
  deriving DecidableEq, Repr

/-- Reduced integral homology of `ℝP^m` in degree `j` (classical): `ℤ/2` for odd
`j < m`, `ℤ` for `j = m` odd, and `0` otherwise. -/
def rpH (m j : Nat) : Grp :=
  if j = m ∧ m % 2 = 1 then .Z
  else if j % 2 = 1 ∧ j < m then .Z2
  else .zero

/-- The right-hand side of Hallam–Machacek's Conjecture 3.5 (which is also their
formula for `H̃_i(Δ(B̄_n)/w₀)`), with `⌈n/2⌉ = (n+1)/2`. -/
def hmFormula (n i : Nat) : Grp :=
  if i = n - 2 ∧ (n % 4 = 0 ∨ n % 4 = 1) then .Z
  else if (n + 1) / 2 ≤ i ∧ i < n - 2 ∧ i % 2 = ((n + 1) / 2) % 2 then .Z2
  else .zero

/-- Reduced homology of `S^{⌈n/2⌉-2} * ℝP^{⌊n/2⌋-1} ≅ Σ^{⌈n/2⌉-1} ℝP^{⌊n/2⌋-1}` in
degree `i`: the homology of `ℝP^{⌊n/2⌋-1}` shifted up by `⌈n/2⌉-1`. -/
def joinFormula (n i : Nat) : Grp :=
  if i + 1 < (n + 1) / 2 then .zero else rpH (n / 2 - 1) (i + 1 - (n + 1) / 2)

/-- More generally, for an involution of `[n]` with `k ≥ 1` two-cycles the
quotient is `≃ S^{n-k-2} * ℝP^{k-1}`, with this homology. -/
def involFormula (n k i : Nat) : Grp :=
  if i + 1 < n - k then .zero else rpH (k - 1) (i + 1 - (n - k))

/-- **The case list of Conjecture 3.5 is exactly the shifted homology of
`ℝP^{⌊n/2⌋-1}`**, for every `n ≥ 2` and every degree `i`. -/
theorem hmFormula_eq_joinFormula (n i : Nat) (hn : 2 ≤ n) :
    hmFormula n i = joinFormula n i := by
  unfold hmFormula joinFormula rpH
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- `w₀` has `⌊n/2⌋` two-cycles, and the general formula specializes correctly. -/
theorem joinFormula_eq_involFormula (n i : Nat) :
    joinFormula n i = involFormula n (n / 2) i := by
  unfold joinFormula involFormula
  have h : n - n / 2 = (n + 1) / 2 := by omega
  rw [h]

/-- Spot checks: `n = 6, 8, 10` (cf. the computations in the paper). -/
example : hmFormula 6 3 = .Z2 ∧ hmFormula 6 4 = .zero := by decide
example : hmFormula 8 4 = .Z2 ∧ hmFormula 8 6 = .Z := by decide
example : hmFormula 10 5 = .Z2 ∧ hmFormula 10 6 = .zero ∧ hmFormula 10 7 = .Z2 ∧
    hmFormula 10 8 = .zero := by decide

end QuotientPoset
