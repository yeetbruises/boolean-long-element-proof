import QuotientPoset
open QuotientPoset

-- Every theorem below should depend on no axioms beyond Lean's standard ones
-- (propext, Classical.choice, Quot.sound) and in particular on no `sorryAx`.
#print axioms InvPoset.fixed_of_comparable
#print axioms InvPoset.condB
#print axioms InvPoset.qle_antisymm
#print axioms InvPoset.lift_chain
#print axioms InvPoset.phi_mono
#print axioms InvPoset.fiber_rep
#print axioms InvPoset.ident_subset
#print axioms InvPoset.meet_fixed
#print axioms InvPoset.meet_ideal
#print axioms InvPoset.wImg_insert
#print axioms properPoset_star
#print axioms w0_star
#print axioms R_iff_interval
#print axioms RPoset_star
#print axioms chain_in_piece
#print axioms cases_exhaustive
#print axioms case2_cone
#print axioms case3_cone
#print axioms case4a_disjoint
#print axioms case4b_least
#print axioms case4b_greatest
#print axioms hmFormula_eq_joinFormula
#print axioms bowtie_not_star
