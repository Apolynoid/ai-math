/-
  AllTheorems.lean
  Unified barrel entrypoint importing all 5 pure-`Init` (zero-Mathlib) modules
  for Paper 05 (`paper_f2_critical_reciprocal_energy.tex`):
  - Module 1: `Char2Decoupling` (Section 2, Lemma 2.2)
  - Module 2: `CartierDeterminantAndDerivative` (Section 2, Lemma 2.3 & Theorem 1.3(i))
  - Module 3: `UFDSquareProductCounting` (Section 5, Theorem 1.3(ii))
  - Module 4: `CarlitzMooreRecurrence` (Section 4, Lemma 4.1, Theorem 1.2(i) & Proposition 1.4(i))
  - Module 5: `GabidulinTightness` (Section 1 & Section 6, Theorem 1.5)
-/

import Char2Decoupling
import CartierDeterminantAndDerivative
import UFDSquareProductCounting
import CarlitzMooreRecurrence
import GabidulinTightness

namespace F2CriticalInit.AllTheorems

-- Module 1: Characteristic-2 Reciprocal Decoupling & 7-Branch Classification
#check @F2CriticalInit.add_self_eq_zero
#check @F2CriticalInit.add_sq
#check @F2CriticalInit.char2_decoupled_ring_identity
#check @F2CriticalInit.four_reciprocal_congr_iff_decoupled_sq
#check @F2CriticalInit.offDiagonal_iff_linIndep3

-- Module 2: 3x3 Cartier Determinant, Formal Derivative & Square-Product Criterion
#check @F2CriticalInit.cartier_decomp
#check @F2CriticalInit.cartier_unique
#check @F2CriticalInit.deriv_eq_oddPart_sq
#check @F2CriticalInit.deriv_eq_zero_iff_isPolySquare
#check @F2CriticalInit.cartierMinor2_mul_left
#check @F2CriticalInit.cartierDet3_sq_eq_deriv_prod4
#check @F2CriticalInit.cartier_universal_quotient_identity
#check @F2CriticalInit.cartierDet3_eq_zero_iff_isPolySquare

-- Module 3: Constructive Char-2 UFD 6-Pair Factorization & `< C(2m'+6, 8) 2^{2m'}` Bound
#check @F2CriticalInit.ordP_gcd_deriv
#check @F2CriticalInit.sqfree_sq_decomp
#check @F2CriticalInit.encodeZeroDet_reconstruct_and_deg
#check @F2CriticalInit.zeroDetTriples_length_lt

-- Module 4: Carlitz-Moore 2s-Shift Recurrence, Stratified Padé Sums & Quotient Determinant
#check @F2CriticalInit.carlitzMooreCoeff_structure
#check @F2CriticalInit.carlitzMooreCoeff_frob_recurrence
#check @F2CriticalInit.universal_cartier_t4_collapse
#check @F2CriticalInit.gcd_stratified_pade_sum_bounds
#check @F2CriticalInit.cartierDet3_quotient_decomposition

-- Module 5: Gabidulin Linearized-Graph Tightness of the `7/3 m` Barrier (Theorem 1.5)
#check @F2CriticalInit.f2QuotField_isChar2Field
#check @F2CriticalInit.char2_linearized_quad_root_dichotomy
#check @F2CriticalInit.char2_linearized_quad_roots_le_two
#check @F2CriticalInit.gabidulinSubspace_f2_linear
#check @F2CriticalInit.gabidulin_intersection_card_le_two
#check @F2CriticalInit.gabidulin_unique_subspace_for_pair
#check @F2CriticalInit.disjoint_pairs_tensor_restriction
#check @F2CriticalInit.slice_rank_bound_along_leg2
#check @F2CriticalInit.nonCollinearTriples_card
#check @F2CriticalInit.gabidulin_family_total_triples_and_seven_thirds

end F2CriticalInit.AllTheorems
