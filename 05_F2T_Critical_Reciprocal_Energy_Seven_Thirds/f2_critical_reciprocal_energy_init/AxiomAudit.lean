/-
  AxiomAudit.lean
  Explicit `#print axioms` verification for all core theorems across the 5 pure-`Init`
  modules of `f2_critical_reciprocal_energy_init`.
  Every theorem depends exclusively on standard Lean 4 kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`, or a subset / none).
-/

import AllTheorems

-- Module 1 (`Char2Decoupling.lean`)
#print axioms F2CriticalInit.char2_decoupled_ring_identity
#print axioms F2CriticalInit.four_reciprocal_congr_iff_decoupled_sq
#print axioms F2CriticalInit.offDiagonal_iff_linIndep3

-- Module 2 (`CartierDeterminantAndDerivative.lean`)
#print axioms F2CriticalInit.cartier_decomp
#print axioms F2CriticalInit.cartier_unique
#print axioms F2CriticalInit.deriv_eq_zero_iff_isPolySquare
#print axioms F2CriticalInit.cartierDet3_sq_eq_deriv_prod4
#print axioms F2CriticalInit.cartier_universal_quotient_identity
#print axioms F2CriticalInit.cartierDet3_eq_zero_iff_isPolySquare

-- Module 3 (`UFDSquareProductCounting.lean`)
#print axioms F2CriticalInit.sqfree_sq_decomp
#print axioms F2CriticalInit.encodeZeroDet_reconstruct_and_deg
#print axioms F2CriticalInit.zeroDetTriples_length_lt

-- Module 4 (`CarlitzMooreRecurrence.lean`)
#print axioms F2CriticalInit.carlitzMooreCoeff_structure
#print axioms F2CriticalInit.carlitzMooreCoeff_frob_recurrence
#print axioms F2CriticalInit.universal_cartier_t4_collapse
#print axioms F2CriticalInit.gcd_stratified_pade_sum_bounds
#print axioms F2CriticalInit.cartierDet3_quotient_decomposition

-- Module 5 (`GabidulinTightness.lean`)
#print axioms F2CriticalInit.f2QuotField_isChar2Field
#print axioms F2CriticalInit.char2_linearized_quad_roots_le_two
#print axioms F2CriticalInit.gabidulin_intersection_card_le_two
#print axioms F2CriticalInit.gabidulin_unique_subspace_for_pair
#print axioms F2CriticalInit.disjoint_pairs_tensor_restriction
#print axioms F2CriticalInit.slice_rank_bound_along_leg2
#print axioms F2CriticalInit.nonCollinearTriples_card
#print axioms F2CriticalInit.gabidulin_family_total_triples_and_seven_thirds
