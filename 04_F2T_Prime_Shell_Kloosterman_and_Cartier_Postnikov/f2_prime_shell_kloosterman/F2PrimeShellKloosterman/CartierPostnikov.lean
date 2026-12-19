module

public import F2PrimeShellKloosterman.BonferroniEquivalence
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Cartier–Leibniz Formal Derivatives and High-Order Ramified Moduli

This module formalizes Section 4 (**Theorem 1.3**, `thm:cartier-postnikov`) of
`paper_f2_prime_shell_kloosterman.tex`:

* Characteristic-2 polynomial squaring coefficients (`coeff_sq_even`, `coeff_sq_odd`),
  even/odd Cartier splitting `F = (polyEvenPart F)^2 + T · (polyOddPart F)^2`, and the formal
  derivative identity `(T · G^2)' = G^2` (Equation (4.1)).
* Pure-polynomial proof of Cartier residue adjointness (Equation (4.3), `cartier_resInf_adjoint`):
  `Res_∞(A z^2 / Q₀) = Res_∞(polyOddPart((A mod Q₀) Q₀) z / Q₀)`.
* **Theorem 1.3(i)** (`thm_1_3_i_cartier_leibniz_kernel_congruence`,
  `thm_1_3_i_prime_kernel_card_le`, and `thm_1_3_i_prime_power_kernel_card_le`):
  Exact quartic formal-derivative kernel congruence
  `Q₀ ∣ C^2 h^4 + C Q₀' h + R_h^2` (`deg R_h < d₀ - d_Z`), together with radical bounds for
  irreducible `Q₀` and prime-power `Q₀ = P₀^{e₀}` (`e₀ ≥ 2`).
* **Postnikov Quartic Truncation** (Equation (4.4), `postnikov_quartic_inv_congr`) and
  **Theorem 1.3(ii)** Weyl differencing bounds (`quartic_postnikov_bucket_weyl_sq`,
  `thm_1_3_ii_mixed_quartic_prime_base_sq`, and `cubic_postnikov_u_weyl_phase_identity`).
-/

@[expose] public section

open Polynomial F2ShortKloosterman

set_option linter.longDeclaration false

namespace F2PrimeShellKloosterman

/-! ## Section 1: Characteristic-2 Even/Odd Splitting and Formal Derivatives -/

theorem coeff_sq_even (G : F2Poly) (k : ℕ) : (G ^ 2).coeff (2 * k) = G.coeff k := by
  refine Polynomial.induction_on' G ?_ ?_
  · intro p q hp hq
    rw [poly_add_sq, coeff_add, coeff_add, hp, hq]
  · intro n a
    rw [Polynomial.monomial_pow]
    have ha2 : a ^ 2 = a := by rcases f2_eq_zero_or_one a with rfl | rfl <;> rfl
    rw [ha2, coeff_monomial, coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; rw [mul_comm n 2]; simp
    · have h2 : n * 2 ≠ 2 * k := by omega
      simp [hnk, h2]

theorem coeff_sq_odd (G : F2Poly) (k : ℕ) : (G ^ 2).coeff (2 * k + 1) = 0 := by
  refine Polynomial.induction_on' G ?_ ?_
  · intro p q hp hq
    rw [poly_add_sq, coeff_add, hp, hq, add_zero]
  · intro n a
    rw [Polynomial.monomial_pow, coeff_monomial]
    have hne : n * 2 ≠ 2 * k + 1 := by omega
    simp [hne]

/-- The even Cartier component `E(T)` satisfying `F(T) = E(T)^2 + T · O(T)^2`. -/
noncomputable def polyEvenPart (F : F2Poly) : F2Poly :=
  ∑ k ∈ Finset.range (F.natDegree + 1), Polynomial.monomial k (F.coeff (2 * k))

/-- The odd Cartier component `O(T)` satisfying `F(T) = E(T)^2 + T · O(T)^2`. -/
noncomputable def polyOddPart (F : F2Poly) : F2Poly :=
  ∑ k ∈ Finset.range (F.natDegree + 1), Polynomial.monomial k (F.coeff (2 * k + 1))

private theorem finset_sum_coeff_cartier {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (m : ℕ) :
    (∑ i ∈ S, f i).coeff m = ∑ i ∈ S, (f i).coeff m := by
  classical
  refine Finset.induction_on S (by simp) fun a S hna ih => ?_
  rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]

@[simp]
theorem coeff_polyEvenPart (F : F2Poly) (k : ℕ) :
    (polyEvenPart F).coeff k = F.coeff (2 * k) := by
  unfold polyEvenPart
  rw [finset_sum_coeff_cartier]
  by_cases hk : k < F.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [coeff_monomial]; simp [hjk]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
  · have hzero : ∑ j ∈ Finset.range (F.natDegree + 1),
        (Polynomial.monomial j (F.coeff (2 * j))).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjk : j ≠ k := by omega
      rw [coeff_monomial]; simp [hjk]
    rw [hzero]
    symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

@[simp]
theorem coeff_polyOddPart (F : F2Poly) (k : ℕ) :
    (polyOddPart F).coeff k = F.coeff (2 * k + 1) := by
  unfold polyOddPart
  rw [finset_sum_coeff_cartier]
  by_cases hk : k < F.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [coeff_monomial]; simp [hjk]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
  · have hzero : ∑ j ∈ Finset.range (F.natDegree + 1),
        (Polynomial.monomial j (F.coeff (2 * j + 1))).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hjk : j ≠ k := by omega
      rw [coeff_monomial]; simp [hjk]
    rw [hzero]
    symm
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Exact characteristic-2 even/odd decomposition
`F = (polyEvenPart F)^2 + T · (polyOddPart F)^2`. -/
theorem polyEvenOdd_decomp (F : F2Poly) :
    (polyEvenPart F) ^ 2 + X * (polyOddPart F) ^ 2 = F := by
  ext m
  rw [coeff_add]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [coeff_sq_even, coeff_polyEvenPart]
    rcases k with _ | j
    · simp
    · have hodd_idx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hodd_idx, coeff_X_mul, coeff_sq_odd, add_zero]
  · rw [coeff_sq_odd, zero_add, coeff_X_mul, coeff_sq_even, coeff_polyOddPart]

theorem polyOddPart_add (F G : F2Poly) :
    polyOddPart (F + G) = polyOddPart F + polyOddPart G := by
  ext k
  rw [coeff_polyOddPart, coeff_add, coeff_add, coeff_polyOddPart, coeff_polyOddPart]

theorem polyOddPart_mem_polySpace {d₀ : ℕ} {F : F2Poly} (hF : F ∈ polySpace (2 * d₀)) :
    polyOddPart F ∈ polySpace d₀ := by
  rw [mem_polySpace_iff] at hF ⊢
  by_cases hz : polyOddPart F = 0
  · rw [hz]; exact WithBot.bot_lt_coe d₀
  · refine (Polynomial.degree_lt_iff_coeff_zero _ d₀).mpr fun k hk => ?_
    rw [coeff_polyOddPart]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hF (by exact_mod_cast (by omega : 2 * d₀ ≤ 2 * k + 1)))

/-- In characteristic `2`, `(G^2)' = 0` for all `G ∈ 𝔽₂[T]`. -/
theorem derivative_sq_eq_zero (G : F2Poly) : Polynomial.derivative (G ^ 2) = 0 := by
  rw [sq, Polynomial.derivative_mul, mul_comm G (Polynomial.derivative G), poly_add_self]

/-- **Equation (4.1) (`eq:char2-deriv-magic`):** `(T · G(T)^2)' = G(T)^2` for all `G ∈ 𝔽₂[T]`. -/
theorem derivative_X_mul_sq (G : F2Poly) : Polynomial.derivative (X * G ^ 2) = G ^ 2 := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, derivative_sq_eq_zero,
    mul_zero, add_zero]

/-! ## Section 2: Pure-Polynomial Proof of Cartier Residue Adjointness -/

private theorem sq_mem_polySpace_two_mul {d : ℕ} (hd : 1 ≤ d) {R : F2Poly}
    (hR : R ∈ polySpace d) : R ^ 2 ∈ polySpace (2 * d) := by
  rw [mem_polySpace_iff]
  by_cases hRz : R = 0
  · rw [hRz, zero_pow (by decide : 2 ≠ 0), degree_zero]
    exact WithBot.bot_lt_coe (2 * d)
  · have hdeg := natDegree_lt_of_mem_polySpace hd hR
    rw [degree_eq_natDegree (pow_ne_zero 2 hRz), sq, natDegree_mul hRz hRz]
    exact_mod_cast (by omega : R.natDegree + R.natDegree < 2 * d)

private theorem X_mul_sq_mem_polySpace_two_mul {d : ℕ} (hd : 1 ≤ d) {R : F2Poly}
    (hR : R ∈ polySpace d) : X * R ^ 2 ∈ polySpace (2 * d) := by
  rw [mem_polySpace_iff]
  by_cases hRz : R = 0
  · rw [hRz, zero_pow (by decide : 2 ≠ 0), mul_zero, degree_zero]
    exact WithBot.bot_lt_coe (2 * d)
  · have hdeg := natDegree_lt_of_mem_polySpace hd hR
    have hXR0 : X * R ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero 2 hRz)
    rw [degree_eq_natDegree hXR0, natDegree_mul X_ne_zero (pow_ne_zero 2 hRz),
      natDegree_X, sq, natDegree_mul hRz hRz]
    exact_mod_cast (by omega : 1 + (R.natDegree + R.natDegree) < 2 * d)

/-- **Equation (4.3) (`eq:cartier-adjoint`): Cartier residue adjointness.**
For any monic polynomial `Q₀ ∈ ℳ_{d₀}` (`d₀ ≥ 1`) and any `A, z ∈ 𝔽₂[T]`,
`Res_∞(A z^2 / Q₀) = Res_∞(polyOddPart((A mod Q₀) Q₀) z / Q₀)`. -/
theorem cartier_resInf_adjoint {d₀ : ℕ} {Q₀ : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ monicShell d₀) (A z : F2Poly) :
    resInf (A * z ^ 2) Q₀ = resInf (polyOddPart ((A %ₘ Q₀) * Q₀) * z) Q₀ := by
  obtain ⟨hQ_mon, hQ_deg⟩ := mem_monicShell_iff.mp hQ₀
  have hQ1 : 1 ≤ Q₀.natDegree := hQ_deg ▸ hd₀
  have hQ0 : Q₀ ≠ 0 := hQ_mon.ne_zero
  let A₀ := A %ₘ Q₀
  have hA_congr : resInf (A * z ^ 2) Q₀ = resInf (A₀ * z ^ 2) Q₀ := by
    apply resInf_congr
    have hq := Polynomial.modByMonic_add_div A Q₀
    use (A /ₘ Q₀) * z ^ 2
    calc A * z ^ 2 + A₀ * z ^ 2 = (A + A₀) * z ^ 2 := by ring
      _ = ((A₀ + Q₀ * (A /ₘ Q₀)) + A₀) * z ^ 2 := by dsimp [A₀]; nth_rw 1 [← hq]
      _ = ((A₀ + A₀) + Q₀ * (A /ₘ Q₀)) * z ^ 2 := by ring
      _ = Q₀ * ((A /ₘ Q₀) * z ^ 2) := by rw [poly_add_self, zero_add]; ring
  rw [hA_congr]
  let E := polyEvenPart (A₀ * Q₀)
  let O := polyOddPart (A₀ * Q₀)
  have hEO : E ^ 2 + X * O ^ 2 = A₀ * Q₀ := polyEvenOdd_decomp (A₀ * Q₀)
  let U := (A₀ * z ^ 2) %ₘ Q₀
  let V := (A₀ * z ^ 2) /ₘ Q₀
  let R₂ := (E * z) %ₘ Q₀
  let W₂ := (E * z) /ₘ Q₀
  let R := (O * z) %ₘ Q₀
  let W := (O * z) /ₘ Q₀
  have hU_eq : U + Q₀ * V = A₀ * z ^ 2 := Polynomial.modByMonic_add_div (A₀ * z ^ 2) Q₀
  have hR₂_eq : R₂ + Q₀ * W₂ = E * z := Polynomial.modByMonic_add_div (E * z) Q₀
  have hR_eq : R + Q₀ * W = O * z := Polynomial.modByMonic_add_div (O * z) Q₀
  have hU_mem : U ∈ polySpace d₀ := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
  have hR₂_mem : R₂ ∈ polySpace d₀ := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
  have hR_mem : R ∈ polySpace d₀ := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
  have hdvd_Qsq : Q₀ ^ 2 ∣ U * Q₀ + (R₂ ^ 2 + X * R ^ 2) := by
    have h1 : (A₀ * z ^ 2) * Q₀ = U * Q₀ + Q₀ ^ 2 * V := by rw [← hU_eq]; ring
    have h2 : (A₀ * z ^ 2) * Q₀ = (R₂ ^ 2 + X * R ^ 2) + Q₀ ^ 2 * (W₂ ^ 2 + X * W ^ 2) := by
      calc (A₀ * z ^ 2) * Q₀ = (A₀ * Q₀) * z ^ 2 := by ring
        _ = (E ^ 2 + X * O ^ 2) * z ^ 2 := by rw [← hEO]
        _ = (E * z) ^ 2 + X * (O * z) ^ 2 := by ring
        _ = (R₂ + Q₀ * W₂) ^ 2 + X * (R + Q₀ * W) ^ 2 := by rw [← hR₂_eq, ← hR_eq]
        _ = R₂ ^ 2 + (Q₀ * W₂) ^ 2 + X * (R ^ 2 + (Q₀ * W) ^ 2) := by
            rw [poly_add_sq, poly_add_sq]
        _ = (R₂ ^ 2 + X * R ^ 2) + Q₀ ^ 2 * (W₂ ^ 2 + X * W ^ 2) := by ring
    use V + W₂ ^ 2 + X * W ^ 2
    have hdiff : (U * Q₀ + Q₀ ^ 2 * V) +
        ((R₂ ^ 2 + X * R ^ 2) + Q₀ ^ 2 * (W₂ ^ 2 + X * W ^ 2)) = 0 := by
      rw [← h1, ← h2, poly_add_self]
    have halg : U * Q₀ + (R₂ ^ 2 + X * R ^ 2) =
        ((U * Q₀ + Q₀ ^ 2 * V) + ((R₂ ^ 2 + X * R ^ 2) + Q₀ ^ 2 * (W₂ ^ 2 + X * W ^ 2))) +
        Q₀ ^ 2 * (V + W₂ ^ 2 + X * W ^ 2) := by
      calc U * Q₀ + (R₂ ^ 2 + X * R ^ 2)
          = U * Q₀ + (R₂ ^ 2 + X * R ^ 2) + (Q₀ ^ 2 * V + Q₀ ^ 2 * V) +
              (Q₀ ^ 2 * (W₂ ^ 2 + X * W ^ 2) + Q₀ ^ 2 * (W₂ ^ 2 + X * W ^ 2)) := by
                rw [poly_add_self, poly_add_self, add_zero, add_zero]
        _ = _ := by ring
    rw [halg, hdiff, zero_add]
  have hUQ_mem : U * Q₀ ∈ polySpace (2 * d₀) := by
    rw [mem_polySpace_iff]
    by_cases hUz : U = 0
    · rw [hUz, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe (2 * d₀)
    · have hUd := natDegree_lt_of_mem_polySpace hd₀ hU_mem
      rw [degree_eq_natDegree (mul_ne_zero hUz hQ0), natDegree_mul hUz hQ0, hQ_deg]
      exact_mod_cast (by omega : U.natDegree + d₀ < 2 * d₀)
  have htot_mem : U * Q₀ + (R₂ ^ 2 + X * R ^ 2) ∈ polySpace (Q₀ ^ 2).natDegree := by
    have hQ2_deg : (Q₀ ^ 2).natDegree = 2 * d₀ := by
      rw [sq, natDegree_mul hQ0 hQ0, hQ_deg]; ring
    rw [hQ2_deg]
    exact add_mem_polySpace hUQ_mem
      (add_mem_polySpace (sq_mem_polySpace_two_mul hd₀ hR₂_mem)
        (X_mul_sq_mem_polySpace_two_mul hd₀ hR_mem))
  have hUQ_eq : U * Q₀ = R₂ ^ 2 + X * R ^ 2 := by
    have hQ2_1 : 1 ≤ (Q₀ ^ 2).natDegree := by
      rw [sq, natDegree_mul hQ0 hQ0, hQ_deg]; omega
    have hm0 : (U * Q₀ + (R₂ ^ 2 + X * R ^ 2)) %ₘ Q₀ ^ 2 = 0 :=
      (dvd_iff_modByMonic_eq_zero (pow_ne_zero 2 hQ0)).mp hdvd_Qsq
    rw [modByMonic_eq_self_of_mem_polySpace hQ2_1 htot_mem] at hm0
    exact (poly_add_eq_zero_iff _ _).mp hm0
  have hcoeff := congrArg (fun P : F2Poly => P.coeff (2 * (d₀ - 1) + 1)) hUQ_eq
  have hlhs_c : (U * Q₀).coeff (2 * (d₀ - 1) + 1) = U.coeff (d₀ - 1) := by
    rcases Finset.mem_image.mp hQ₀ with ⟨rQ, hrQ, hQ_split⟩
    rw [← hQ_split, mul_add, coeff_add]
    have hrU0 : (U * rQ).coeff (2 * (d₀ - 1) + 1) = 0 := by
      by_cases hUz : U = 0; · simp [hUz]
      by_cases hrz : rQ = 0; · simp [hrz]
      apply coeff_eq_zero_of_natDegree_lt
      have h1 := natDegree_lt_of_mem_polySpace hd₀ hU_mem
      have h2 := natDegree_lt_of_mem_polySpace hd₀ hrQ
      rw [natDegree_mul hUz hrz]; omega
    have hidx : 2 * (d₀ - 1) + 1 = (d₀ - 1) + d₀ := by omega
    rw [hrU0, add_zero, mul_comm U (X ^ d₀), hidx, coeff_X_pow_mul]
  have hrhs_c : (R₂ ^ 2 + X * R ^ 2).coeff (2 * (d₀ - 1) + 1) = R.coeff (d₀ - 1) := by
    rw [coeff_add, coeff_sq_odd, zero_add, coeff_X_mul, coeff_sq_even]
  rw [hlhs_c, hrhs_c] at hcoeff
  unfold resInf
  rw [hQ_deg]
  exact hcoeff

/-! ## Section 3: Proof of Theorem 1.3(i) (`thm:cartier-postnikov` part (i)) -/

/-- The alternating `𝔽₂`-bilinear form `B_C(h, z) = Res_∞(C(h z^2 + h^2 z) / Q₀)`
(Equation (1.7)). -/
noncomputable def cartierForm (Q₀ C h z : F2Poly) : F2 :=
  resInf (C * (h * z ^ 2 + h ^ 2 * z)) Q₀

open Classical in
/-- The radical `ker B_C = {h ∈ 𝒫_{< d_Z} : ∀ z ∈ 𝒫_{< d_Z}, B_C(h, z) = 0}`. -/
noncomputable def cartierKernel (Q₀ C : F2Poly) (d_Z : ℕ) : Finset F2Poly :=
  (polySpace d_Z).filter (fun h => ∀ z ∈ polySpace d_Z, cartierForm Q₀ C h z = 0)

/-- The Cartier residual polynomial `R_h := (C h^2 + polyOddPart(((C h) mod Q₀) Q₀)) mod Q₀`. -/
noncomputable def cartierResidual (Q₀ C h : F2Poly) : F2Poly :=
  (C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) %ₘ Q₀

open Classical in
theorem mem_cartierKernel_iff_residual_mem {d₀ d_Z : ℕ} {Q₀ C h : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ monicShell d₀) (hh : h ∈ polySpace d_Z) :
    h ∈ cartierKernel Q₀ C d_Z ↔ cartierResidual Q₀ C h ∈ polySpace (d₀ - d_Z) := by
  obtain ⟨hQ_mon, hQ_deg⟩ := mem_monicShell_iff.mp hQ₀
  have hQ1 : 1 ≤ Q₀.natDegree := hQ_deg ▸ hd₀
  let R_h := cartierResidual Q₀ C h
  have hR_mem_d0 : R_h ∈ polySpace d₀ := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
  have hform_eq : ∀ z : F2Poly, cartierForm Q₀ C h z = resInf (R_h * z) Q₀ := by
    intro z
    unfold cartierForm
    have hsplit : C * (h * z ^ 2 + h ^ 2 * z) = (C * h) * z ^ 2 + (C * h ^ 2) * z := by ring
    rw [hsplit, resInf_add, cartier_resInf_adjoint hd₀ hQ₀ (C * h) z]
    have hadd : polyOddPart (((C * h) %ₘ Q₀) * Q₀) * z + C * h ^ 2 * z =
        (C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) * z := by ring
    rw [← resInf_add, hadd]
    apply resInf_congr
    have hq : C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀) =
        R_h + Q₀ * ((C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) /ₘ Q₀) :=
      (Polynomial.modByMonic_add_div (C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) Q₀).symm
    use ((C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) /ₘ Q₀) * z
    calc (C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) * z + R_h * z
        = ((R_h + Q₀ * ((C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) /ₘ Q₀)) + R_h) * z := by
            conv_lhs => arg 1; arg 1; rw [hq]
            rw [← add_mul]
      _ = ((R_h + R_h) + Q₀ * ((C * h ^ 2 + polyOddPart (((C * h) %ₘ Q₀) * Q₀)) /ₘ Q₀)) * z := by
            ring
      _ = _ := by rw [poly_add_self, zero_add]; ring
  rw [cartierKernel, Finset.mem_filter]
  simp only [hh, true_and, hform_eq]
  constructor
  · intro hall
    by_contra hnot_mem
    have hR0 : R_h ≠ 0 := by
      intro hz; apply hnot_mem; change R_h ∈ _; rw [hz]; exact zero_mem_polySpace _
    have hR_deg_lt : R_h.natDegree < d₀ := natDegree_lt_of_mem_polySpace hd₀ hR_mem_d0
    have hR_deg_ge : d₀ - d_Z ≤ R_h.natDegree := by
      by_contra hlt
      apply hnot_mem
      rw [mem_polySpace_iff, degree_eq_natDegree hR0]
      exact_mod_cast (by omega : R_h.natDegree < d₀ - d_Z)
    let j := d₀ - 1 - R_h.natDegree
    have hj_lt : j < d_Z := by omega
    have hXj_mem : (X ^ j : F2Poly) ∈ polySpace d_Z := by
      rw [mem_polySpace_iff, degree_X_pow]; exact_mod_cast hj_lt
    have hprod_mon : (R_h * X ^ j).Monic := (monic_of_ne_zero hR0).mul (monic_X_pow j)
    have hprod_deg : (R_h * X ^ j).natDegree = d₀ - 1 := by
      rw [natDegree_mul hR0 (monic_X_pow j).ne_zero, natDegree_X_pow]; omega
    have hprod_mem : R_h * X ^ j ∈ polySpace Q₀.natDegree := by
      rw [mem_polySpace_iff, degree_eq_natDegree hprod_mon.ne_zero, hprod_deg, hQ_deg]
      exact_mod_cast (by omega : d₀ - 1 < d₀)
    have hres1 : resInf (R_h * X ^ j) Q₀ = 1 := by
      rw [resInf, modByMonic_eq_self_of_mem_polySpace hQ1 hprod_mem, hQ_deg, ← hprod_deg]
      exact hprod_mon
    exact one_ne_zero (hres1.symm.trans (hall (X ^ j) hXj_mem))
  · intro hR_small z hz
    by_cases hRz : R_h = 0
    · rw [hRz, zero_mul]; exact resInf_eq_zero_of_dvd (dvd_zero Q₀)
    by_cases hzz : z = 0
    · rw [hzz, mul_zero]; exact resInf_eq_zero_of_dvd (dvd_zero Q₀)
    have hdZ_pos : 1 ≤ d_Z := by
      by_contra h0
      have hdZ0 : d_Z = 0 := by omega
      rw [hdZ0] at hz
      exact hzz (by simpa [polySpace] using hz)
    have hd_diff_pos : 1 ≤ d₀ - d_Z := by
      by_contra h0
      have hdiff0 : d₀ - d_Z = 0 := by omega
      rw [hdiff0] at hR_small
      exact hRz (by simpa [polySpace] using hR_small)
    have hRd : R_h.natDegree < d₀ - d_Z := natDegree_lt_of_mem_polySpace hd_diff_pos hR_small
    have hzd := natDegree_lt_of_mem_polySpace hdZ_pos hz
    apply resInf_of_degree_lt_pred hQ1
    rw [degree_eq_natDegree (mul_ne_zero hRz hzz), natDegree_mul hRz hzz, hQ_deg]
    exact_mod_cast (by omega : R_h.natDegree + z.natDegree < d₀ - 1)

open Classical in
/-- **Theorem 1.3(i), Equation (1.8) (`eq:cartier-leibniz-cong`): Quartic Cartier–Leibniz
formal-derivative congruence.** -/
theorem thm_1_3_i_cartier_leibniz_kernel_congruence {d₀ d_Z : ℕ} {Q₀ C h : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ monicShell d₀) (hh : h ∈ cartierKernel Q₀ C d_Z) :
    cartierResidual Q₀ C h ∈ polySpace (d₀ - d_Z) ∧
      Q₀ ∣ C ^ 2 * h ^ 4 + C * Polynomial.derivative Q₀ * h + (cartierResidual Q₀ C h) ^ 2 := by
  have hh_mem : h ∈ polySpace d_Z := (Finset.mem_filter.mp hh).1
  refine ⟨(mem_cartierKernel_iff_residual_mem hd₀ hQ₀ hh_mem).mp hh, ?_⟩
  let A_h := (C * h) %ₘ Q₀
  let E_h := polyEvenPart (A_h * Q₀)
  let O_h := polyOddPart (A_h * Q₀)
  let R_h := cartierResidual Q₀ C h
  let V_h := (C * h ^ 2 + O_h) /ₘ Q₀
  have hEO : E_h ^ 2 + X * O_h ^ 2 = A_h * Q₀ := polyEvenOdd_decomp (A_h * Q₀)
  have hRV : R_h + Q₀ * V_h = C * h ^ 2 + O_h :=
    Polynomial.modByMonic_add_div (C * h ^ 2 + O_h) Q₀
  have hpoly_id : X * (C * h ^ 2) ^ 2 + A_h * Q₀ =
      E_h ^ 2 + X * R_h ^ 2 + X * (Q₀ * V_h) ^ 2 := by
    have hsq : (C * h ^ 2) ^ 2 + O_h ^ 2 = R_h ^ 2 + (Q₀ * V_h) ^ 2 := by
      have h1 := congrArg (fun P : F2Poly => P ^ 2) hRV.symm
      rwa [poly_add_sq, poly_add_sq] at h1
    calc X * (C * h ^ 2) ^ 2 + A_h * Q₀
        = X * (C * h ^ 2) ^ 2 + (E_h ^ 2 + X * O_h ^ 2) := by rw [hEO]
      _ = E_h ^ 2 + X * ((C * h ^ 2) ^ 2 + O_h ^ 2) := by ring
      _ = E_h ^ 2 + X * (R_h ^ 2 + (Q₀ * V_h) ^ 2) := by rw [hsq]
      _ = E_h ^ 2 + X * R_h ^ 2 + X * (Q₀ * V_h) ^ 2 := by ring
  have hderiv := congrArg Polynomial.derivative hpoly_id
  rw [map_add, derivative_X_mul_sq, Polynomial.derivative_mul,
    map_add, map_add, derivative_sq_eq_zero, zero_add,
    derivative_X_mul_sq, derivative_X_mul_sq] at hderiv
  have hA_diff : Q₀ ∣ C * h + A_h := by
    use (C * h) /ₘ Q₀
    have hq := Polynomial.modByMonic_add_div (C * h) Q₀
    calc C * h + A_h = (A_h + Q₀ * ((C * h) /ₘ Q₀)) + A_h := by dsimp [A_h]; nth_rw 1 [← hq]
      _ = (A_h + A_h) + Q₀ * ((C * h) /ₘ Q₀) := by ring
      _ = Q₀ * ((C * h) /ₘ Q₀) := by rw [poly_add_self, zero_add]
  rcases hA_diff with ⟨W_A, hWA⟩
  use Polynomial.derivative A_h + Q₀ * V_h ^ 2 + W_A * Polynomial.derivative Q₀
  have hzero_id : ((C * h ^ 2) ^ 2 +
      (Polynomial.derivative A_h * Q₀ + A_h * Polynomial.derivative Q₀)) +
      (R_h ^ 2 + (Q₀ * V_h) ^ 2) = 0 := (poly_add_eq_zero_iff _ _).mpr hderiv
  have hCh_eq : C * h = A_h + Q₀ * W_A := by
    calc C * h = (C * h + A_h) + A_h := (poly_add_cancel_right _ _).symm
      _ = Q₀ * W_A + A_h := by rw [hWA]
      _ = A_h + Q₀ * W_A := add_comm _ _
  calc C ^ 2 * h ^ 4 + C * Polynomial.derivative Q₀ * h + R_h ^ 2
      = C ^ 2 * h ^ 4 + (C * h) * Polynomial.derivative Q₀ + R_h ^ 2 := by ring
    _ = C ^ 2 * h ^ 4 + (A_h + Q₀ * W_A) * Polynomial.derivative Q₀ + R_h ^ 2 := by rw [hCh_eq]
    _ = (((C * h ^ 2) ^ 2 + (Polynomial.derivative A_h * Q₀ + A_h * Polynomial.derivative Q₀)) +
          (R_h ^ 2 + (Q₀ * V_h) ^ 2)) +
        Q₀ * (Polynomial.derivative A_h + Q₀ * V_h ^ 2 + W_A * Polynomial.derivative Q₀) := by
          calc C ^ 2 * h ^ 4 + (A_h + Q₀ * W_A) * Polynomial.derivative Q₀ + R_h ^ 2
              = C ^ 2 * h ^ 4 + (A_h + Q₀ * W_A) * Polynomial.derivative Q₀ + R_h ^ 2 +
                  (Polynomial.derivative A_h * Q₀ + Polynomial.derivative A_h * Q₀) +
                  ((Q₀ * V_h) ^ 2 + (Q₀ * V_h) ^ 2) := by
                    rw [poly_add_self, poly_add_self, add_zero, add_zero]
            _ = _ := by ring
    _ = Q₀ * (Polynomial.derivative A_h + Q₀ * V_h ^ 2 + W_A * Polynomial.derivative Q₀) := by
          rw [hzero_id, zero_add]

/-! ## Section 4: Kernel Cardinality Bounds for Prime and Prime-Power Bases -/

open Classical in
private theorem card_lifts_mod_le {d₀ d_Z : ℕ} {M : F2Poly}
    (hd₀ : 1 ≤ d₀) (hM : M ∈ monicShell d₀) (r₀ : F2Poly) :
    ((polySpace d_Z).filter (fun h => h %ₘ M = r₀)).card ≤ 2 ^ (d_Z - d₀) := by
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM0 : M ≠ 0 := hM_mon.ne_zero
  rw [← card_polySpace (d_Z - d₀)]
  refine Finset.card_le_card_of_injOn (fun h => h /ₘ M) ?_ ?_
  · intro h hh
    rw [Finset.mem_coe, Finset.mem_filter] at hh
    rw [Finset.mem_coe, mem_polySpace_iff]
    dsimp only
    by_cases hqz : h /ₘ M = 0
    · rw [hqz, degree_zero]; exact WithBot.bot_lt_coe (d_Z - d₀)
    · have hhq := Polynomial.modByMonic_add_div h M
      have hr_lt : (h %ₘ M).degree < (M * (h /ₘ M)).degree := by
        calc (h %ₘ M).degree < M.degree := Polynomial.degree_modByMonic_lt h hM_mon
          _ = (d₀ : WithBot ℕ) := by rw [degree_eq_natDegree hM0, hM_deg]
          _ ≤ ((d₀ + (h /ₘ M).natDegree : ℕ) : WithBot ℕ) :=
              by exact_mod_cast Nat.le_add_right _ _
          _ = (M * (h /ₘ M)).degree := by
              rw [degree_eq_natDegree (mul_ne_zero hM0 hqz), natDegree_mul hM0 hqz, hM_deg]
      have hh_deg : h.degree = ((d₀ + (h /ₘ M).natDegree : ℕ) : WithBot ℕ) := by
        conv_lhs => rw [← hhq]
        rw [degree_add_eq_right_of_degree_lt hr_lt,
          degree_eq_natDegree (mul_ne_zero hM0 hqz), natDegree_mul hM0 hqz, hM_deg]
      have hlt_dZ : ((d₀ + (h /ₘ M).natDegree : ℕ) : WithBot ℕ) < (d_Z : WithBot ℕ) :=
        hh_deg ▸ mem_polySpace_iff.mp hh.1
      have hnat_lt : d₀ + (h /ₘ M).natDegree < d_Z := WithBot.coe_lt_coe.mp hlt_dZ
      rw [degree_eq_natDegree hqz]
      have _ := hd₀
      exact_mod_cast (by omega : (h /ₘ M).natDegree < d_Z - d₀)
  · intro h₁ hh₁ h₂ hh₂ hq_eq
    dsimp only at hq_eq
    rw [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
    have h1 := Polynomial.modByMonic_add_div h₁ M
    have h2 := Polynomial.modByMonic_add_div h₂ M
    rw [hh₁.2] at h1
    rw [hh₂.2, ← hq_eq] at h2
    exact h1.symm.trans h2

open Classical in
/-- **Theorem 1.3(i), Equation (1.9) for irreducible `Q₀`:**
If `Q₀ ∈ 𝒫_{d₀}` (`d₀ ≥ 1`) is irreducible and `gcd(C, Q₀) = 1`, then
`|ker B_C| ≤ 4 · 2^{(d₀ - d_Z) + (d_Z - d₀)}`. -/
theorem thm_1_3_i_prime_kernel_card_le {d₀ d_Z : ℕ} {Q₀ C : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ primeShell d₀) (hC : IsCoprime C Q₀) :
    (cartierKernel Q₀ C d_Z).card ≤ 4 * 2 ^ ((d₀ - d_Z) + (d_Z - d₀)) := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ₀
  have hQ_shell : Q₀ ∈ monicShell d₀ := mem_monicShell_iff.mpr ⟨hQ_mon, hQ_deg⟩
  have hQ1 : 1 ≤ Q₀.natDegree := hQ_deg ▸ hd₀
  have hQ0 : Q₀ ≠ 0 := hQ_mon.ne_zero
  have : Fact (Irreducible Q₀) := ⟨hQ_irr⟩
  let K := AdjoinRoot Q₀
  let mkK : F2Poly →+* K := AdjoinRoot.mk Q₀
  let cinv := modInv C Q₀
  have hC_inv : mkK C * mkK cinv = 1 := by
    rcases dvd_mul_modInv_add_one hQ1 hC with ⟨q, hq⟩
    have h0 : mkK (C * cinv + 1) = 0 := by
      rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
    rw [map_add, map_mul, map_one] at h0
    have h2 : mkK C * mkK cinv + 1 + 1 = 0 + 1 := congrArg (· + 1) h0
    have h11 : (1 : K) + 1 = 0 := by
      have : mkK (1 + 1) = 0 := by rw [poly_add_self, map_zero]
      rwa [map_add, map_one] at this
    rwa [add_assoc, h11, add_zero, zero_add] at h2
  let rFiber : F2Poly → Finset F2Poly := fun R =>
    (polySpace d₀).filter (fun r => Q₀ ∣ C ^ 2 * r ^ 4 + C * Polynomial.derivative Q₀ * r + R ^ 2)
  have hR_card : ∀ R ∈ polySpace (d₀ - d_Z), (rFiber R).card ≤ 4 := by
    intro R _
    let P_R : K[X] :=
      X ^ 4 + Polynomial.C (mkK cinv * mkK (Polynomial.derivative Q₀)) * X +
        Polynomial.C ((mkK cinv * mkK R) ^ 2)
    have hPR_deg : P_R.degree = (4 : WithBot ℕ) := by
      dsimp [P_R]
      have hlt1 : (Polynomial.C (mkK cinv * mkK (Polynomial.derivative Q₀)) * X : K[X]).degree <
          (X ^ 4 : K[X]).degree := by
        calc (Polynomial.C _ * X : K[X]).degree ≤ 0 + 1 :=
              le_trans (degree_mul_le _ _) (add_le_add degree_C_le (le_of_eq degree_X))
          _ < (4 : WithBot ℕ) := by decide
          _ = (X ^ 4 : K[X]).degree := (degree_X_pow 4).symm
      have hdeg1 : (X ^ 4 + Polynomial.C (mkK cinv * mkK (Polynomial.derivative Q₀)) * X :
          K[X]).degree = (4 : WithBot ℕ) := by
        rw [degree_add_eq_left_of_degree_lt hlt1, degree_X_pow]; rfl
      have hlt2 : (Polynomial.C ((mkK cinv * mkK R) ^ 2) : K[X]).degree <
          (X ^ 4 + Polynomial.C (mkK cinv * mkK (Polynomial.derivative Q₀)) * X : K[X]).degree := by
        rw [hdeg1]
        exact lt_of_le_of_lt degree_C_le (by decide : (0 : WithBot ℕ) < 4)
      rw [degree_add_eq_left_of_degree_lt hlt2, hdeg1]
    have hPR_nz : P_R ≠ 0 := by
      intro hz; rw [hz, degree_zero] at hPR_deg; exact WithBot.bot_ne_coe hPR_deg
    have hinj_mk : Set.InjOn mkK (polySpace d₀ : Set F2Poly) := by
      intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_coe] at hr₁ hr₂
      have hdvd : Q₀ ∣ r₁ - r₂ := AdjoinRoot.mk_eq_mk.mp heq
      rw [poly_sub_eq_add] at hdvd
      have hm0 : (r₁ + r₂) %ₘ Q₀ = 0 := (dvd_iff_modByMonic_eq_zero hQ0).mp hdvd
      rw [modByMonic_eq_self_of_mem_polySpace hQ1 (hQ_deg ▸ add_mem_polySpace hr₁ hr₂)] at hm0
      exact (poly_add_eq_zero_iff _ _).mp hm0
    have himg_eval : ∀ x ∈ (rFiber R).image mkK, P_R.eval x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      have hdvd := (Finset.mem_filter.mp hr).2
      have hmk0 : mkK (C ^ 2 * r ^ 4 + C * Polynomial.derivative Q₀ * r + R ^ 2) = 0 :=
        AdjoinRoot.mk_eq_zero.mpr hdvd
      simp only [P_R, eval_add, eval_pow, eval_mul, eval_C, eval_X]
      have hmul_cinv := congrArg (fun u : K => mkK cinv ^ 2 * u) hmk0
      simp only [map_add, map_mul, map_pow, mul_zero] at hmul_cinv
      have hc2 : mkK cinv ^ 2 * mkK C ^ 2 = 1 := by
        calc mkK cinv ^ 2 * mkK C ^ 2 = (mkK C * mkK cinv) ^ 2 := by ring
          _ = 1 := by rw [hC_inv, one_pow]
      have halg : (mkK r) ^ 4 + mkK cinv * mkK (Polynomial.derivative Q₀) * mkK r +
          (mkK cinv * mkK R) ^ 2 =
          mkK cinv ^ 2 *
            (mkK C ^ 2 * mkK r ^ 4 + mkK C * mkK (Polynomial.derivative Q₀) * mkK r +
              mkK R ^ 2) := by
        calc (mkK r) ^ 4 + mkK cinv * mkK (Polynomial.derivative Q₀) * mkK r +
              (mkK cinv * mkK R) ^ 2
            = (mkK cinv ^ 2 * mkK C ^ 2) * mkK r ^ 4 +
              mkK cinv * (mkK C * mkK cinv) * mkK (Polynomial.derivative Q₀) * mkK r +
              (mkK cinv * mkK R) ^ 2 := by rw [hc2, hC_inv]; ring
          _ = _ := by ring
      rw [halg, hmul_cinv]
    have hcard_img : ((rFiber R).image mkK).card = (rFiber R).card :=
      Finset.card_image_of_injOn
        (hinj_mk.mono fun r hr => (Finset.mem_filter.mp hr).1)
    by_contra hgt4
    have hlt_deg : P_R.degree < (((rFiber R).image mkK).card : WithBot ℕ) := by
      rw [hPR_deg, hcard_img]
      exact_mod_cast (by omega : 4 < (rFiber R).card)
    exact hPR_nz (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hlt_deg himg_eval)
  let pairs := (polySpace (d₀ - d_Z)).sigma rFiber
  have hker_sub : cartierKernel Q₀ C d_Z ⊆
      pairs.biUnion (fun Rr => (polySpace d_Z).filter (fun h => h %ₘ Q₀ = Rr.2)) := by
    intro h hh
    obtain ⟨hR_mem, hdvd⟩ := thm_1_3_i_cartier_leibniz_kernel_congruence hd₀ hQ_shell hh
    rw [Finset.mem_biUnion]
    refine ⟨⟨cartierResidual Q₀ C h, h %ₘ Q₀⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨hR_mem, Finset.mem_filter.mpr ⟨hQ_deg ▸ modByMonic_mem_polySpace hQ1 h, ?_⟩⟩
      have hr_div : Q₀ ∣ h + h %ₘ Q₀ := by
        use h /ₘ Q₀
        have hq := Polynomial.modByMonic_add_div h Q₀
        calc h + h %ₘ Q₀ = (h %ₘ Q₀ + Q₀ * (h /ₘ Q₀)) + h %ₘ Q₀ := by nth_rw 1 [← hq]
          _ = (h %ₘ Q₀ + h %ₘ Q₀) + Q₀ * (h /ₘ Q₀) := by ring
          _ = Q₀ * (h /ₘ Q₀) := by rw [poly_add_self, zero_add]
      have h4 : (h + (h %ₘ Q₀)) ^ 4 = h ^ 4 + (h %ₘ Q₀) ^ 4 := by
        calc (h + h %ₘ Q₀) ^ 4 = ((h + h %ₘ Q₀) ^ 2) ^ 2 := by ring
          _ = (h ^ 2 + (h %ₘ Q₀) ^ 2) ^ 2 := by rw [poly_add_sq]
          _ = h ^ 4 + (h %ₘ Q₀) ^ 4 := by rw [poly_add_sq]; ring
      have hdiff : Q₀ ∣ (C ^ 2 * h ^ 4 + C * Polynomial.derivative Q₀ * h +
          (cartierResidual Q₀ C h) ^ 2) +
          (C ^ 2 * (h %ₘ Q₀) ^ 4 + C * Polynomial.derivative Q₀ * (h %ₘ Q₀) +
          (cartierResidual Q₀ C h) ^ 2) := by
        have halg : (C ^ 2 * h ^ 4 + C * Polynomial.derivative Q₀ * h +
            (cartierResidual Q₀ C h) ^ 2) +
            (C ^ 2 * (h %ₘ Q₀) ^ 4 + C * Polynomial.derivative Q₀ * (h %ₘ Q₀) +
            (cartierResidual Q₀ C h) ^ 2) =
            C ^ 2 * (h + h %ₘ Q₀) ^ 4 + C * Polynomial.derivative Q₀ * (h + h %ₘ Q₀) +
            ((cartierResidual Q₀ C h) ^ 2 + (cartierResidual Q₀ C h) ^ 2) := by
          rw [h4]; ring
        rw [halg, poly_add_self, add_zero]
        have h4_div : Q₀ ∣ (h + h %ₘ Q₀) ^ 4 :=
          dvd_trans hr_div ⟨(h + h %ₘ Q₀) ^ 3, by ring⟩
        exact dvd_add (dvd_mul_of_dvd_right h4_div _) (dvd_mul_of_dvd_right hr_div _)
      have htot := dvd_add hdvd hdiff
      rwa [poly_add_cancel_left] at htot
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, rfl⟩
  have hpairs_card : pairs.card ≤ 4 * 2 ^ (d₀ - d_Z) := by
    rw [Finset.card_sigma]
    calc ∑ R ∈ polySpace (d₀ - d_Z), (rFiber R).card
        ≤ ∑ _R ∈ polySpace (d₀ - d_Z), 4 := Finset.sum_le_sum hR_card
      _ = 4 * 2 ^ (d₀ - d_Z) := by rw [Finset.sum_const, card_polySpace, smul_eq_mul, mul_comm]
  calc (cartierKernel Q₀ C d_Z).card
      ≤ (pairs.biUnion (fun Rr => (polySpace d_Z).filter (fun h => h %ₘ Q₀ = Rr.2))).card :=
          Finset.card_le_card hker_sub
    _ ≤ ∑ Rr ∈ pairs, ((polySpace d_Z).filter (fun h => h %ₘ Q₀ = Rr.2)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _Rr ∈ pairs, 2 ^ (d_Z - d₀) :=
          Finset.sum_le_sum fun Rr _ => card_lifts_mod_le hd₀ hQ_shell Rr.2
    _ = pairs.card * 2 ^ (d_Z - d₀) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * 2 ^ (d₀ - d_Z)) * 2 ^ (d_Z - d₀) := Nat.mul_le_mul_right _ hpairs_card
    _ = 4 * 2 ^ ((d₀ - d_Z) + (d_Z - d₀)) := by rw [pow_add]; ring

/-- In `𝔽₂[T]`, `P₀^{2 ⌊e₀ / 2⌋}` divides `(P₀^{e₀})'` for every `e₀ ≥ 2`. -/
theorem pow_even_floor_dvd_derivative_pow (P₀ : F2Poly) {e₀ : ℕ} (he₀ : 2 ≤ e₀) :
    P₀ ^ (2 * (e₀ / 2)) ∣ Polynomial.derivative (P₀ ^ e₀) := by
  have hderiv : ∀ n : ℕ, Polynomial.derivative (P₀ ^ n) =
      Polynomial.C (n : F2) * P₀ ^ (n - 1) * Polynomial.derivative P₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.derivative_mul, ih]
      rcases n with _ | m
      · simp
      · have hpow : P₀ ^ (m + 1) = P₀ ^ m * P₀ := pow_succ P₀ m
        have hcast : Polynomial.C ((m + 1 + 1 : ℕ) : F2) =
            Polynomial.C ((m + 1 : ℕ) : F2) + 1 := by
          push_cast; rw [map_add, map_one]
        simp only [Nat.add_sub_cancel] at ih ⊢
        rw [hcast, add_mul, one_mul, add_mul, hpow]
        ring
  rw [hderiv e₀]
  rcases Nat.even_or_odd' e₀ with ⟨k, rfl | rfl⟩
  · have hc0 : ((2 * k : ℕ) : F2) = 0 := by
      push_cast
      have h2 : (2 : F2) = 0 := by decide
      simp [h2]
    rw [hc0, map_zero, zero_mul, zero_mul]
    exact dvd_zero _
  · have hdiv_eq : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
    have hsub_eq : 2 * k + 1 - 1 = 2 * k := by omega
    have _ := he₀
    rw [hdiv_eq, hsub_eq]
    exact ⟨Polynomial.C ((2 * k + 1 : ℕ) : F2) * Polynomial.derivative P₀, by ring⟩

private theorem pow_ceil_quarter_dvd_of_pow_dvd_pow_four {P₀ g : F2Poly}
    (hP_irr : Irreducible P₀) :
    ∀ e₁ : ℕ, P₀ ^ e₁ ∣ g ^ 4 → P₀ ^ ((e₁ + 3) / 4) ∣ g := by
  intro e₁ hdvd
  by_cases hg0 : g = 0
  · subst hg0; exact dvd_zero _
  have hprime : Prime P₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
  suffices ∀ τ e : ℕ, τ ≤ (e + 3) / 4 → ∀ f : F2Poly, P₀ ^ e ∣ f ^ 4 → P₀ ^ τ ∣ f by
    exact this ((e₁ + 3) / 4) e₁ le_rfl g hdvd
  intro τ
  induction τ with
  | zero => intro _ _ _ _; simp
  | succ τ ih =>
    intro e hτ f hf4
    have he1 : 1 ≤ e := by omega
    have hP_dvd_f4 : P₀ ∣ f ^ 4 :=
      dvd_trans ⟨P₀ ^ (e - 1), by rw [← pow_succ', show e - 1 + 1 = e by omega]⟩ hf4
    have hP_dvd_f : P₀ ∣ f := hprime.dvd_of_dvd_pow hP_dvd_f4
    rcases hP_dvd_f with ⟨f₁, rfl⟩
    by_cases hle4 : e ≤ 4
    · have hτ0 : τ = 0 := by omega
      rw [hτ0, zero_add, pow_one]
      exact dvd_mul_right P₀ f₁
    · have hf1_4 : P₀ ^ (e - 4) ∣ f₁ ^ 4 := by
        rcases hf4 with ⟨w, hw⟩
        rw [mul_pow] at hw
        have hPe : P₀ ^ e = P₀ ^ 4 * P₀ ^ (e - 4) := by
          rw [← pow_add, show 4 + (e - 4) = e by omega]
        rw [hPe, mul_assoc] at hw
        have hcancel := mul_left_cancel₀ (pow_ne_zero 4 hP_irr.ne_zero) hw.symm
        exact ⟨w, hcancel.symm⟩
      have hrec := ih (e - 4) (by omega) f₁ hf1_4
      rw [pow_succ']
      exact mul_dvd_mul_left P₀ hrec

open Classical in
/-- **Theorem 1.3(i) Prime-Power Kernel Bound (`thm:cartier-postnikov` part (ii)(c) core):**
For `P₀ ∈ 𝒫_δ` (`δ ≥ 1`), `e₀ ≥ 2`, `Q₀ = P₀^{e₀}` (`d₀ = e₀ δ`), and `gcd(C, P₀) = 1`,
setting `e₁ := 2 ⌊e₀ / 2⌋` and `τ := ⌈e₁ / 4⌉ = (e₁ + 3) / 4 ≥ 1` gives
`|ker B_C| ≤ 2^{(d₀ - d_Z) + (d_Z - τ δ)}`. -/
theorem thm_1_3_i_prime_power_kernel_card_le {δ e₀ d_Z : ℕ} {P₀ C : F2Poly}
    (hδ : 1 ≤ δ) (he₀ : 2 ≤ e₀) (hP₀ : P₀ ∈ primeShell δ) (hC : IsCoprime C P₀) :
    (cartierKernel (P₀ ^ e₀) C d_Z).card ≤
      2 ^ ((e₀ * δ - d_Z) + (d_Z - ((2 * (e₀ / 2) + 3) / 4) * δ)) := by
  obtain ⟨hP_mon, hP_deg, hP_irr⟩ := mem_primeShell_iff.mp hP₀
  let d₀ := e₀ * δ
  let e₁ := 2 * (e₀ / 2)
  let τ := (e₁ + 3) / 4
  have hd₀ : 1 ≤ d₀ := by dsimp [d₀]; nlinarith
  have hτ_pos : 1 ≤ τ := by dsimp [τ, e₁]; omega
  have hQe_deg : ∀ s : ℕ, (P₀ ^ s).Monic ∧ (P₀ ^ s).natDegree = s * δ := by
    intro s
    refine ⟨hP_mon.pow s, ?_⟩
    rw [natDegree_pow, hP_deg]
  have hQ₀_shell : P₀ ^ e₀ ∈ monicShell d₀ :=
    mem_monicShell_iff.mpr ⟨(hQe_deg e₀).1, (hQe_deg e₀).2⟩
  have hPτ_shell : P₀ ^ τ ∈ monicShell (τ * δ) :=
    mem_monicShell_iff.mpr ⟨(hQe_deg τ).1, (hQe_deg τ).2⟩
  have hC2_cop : IsCoprime (C ^ 2) (P₀ ^ e₁) := (hC.pow_left).pow_right
  let solFiber : F2Poly → Finset F2Poly := fun R =>
    (cartierKernel (P₀ ^ e₀) C d_Z).filter (fun h => cartierResidual (P₀ ^ e₀) C h = R)
  have hsol_card : ∀ R ∈ polySpace (d₀ - d_Z), (solFiber R).card ≤ 2 ^ (d_Z - τ * δ) := by
    intro R _
    by_cases hne : (solFiber R).Nonempty
    · rcases hne with ⟨h₀, hh₀⟩
      have hh₀_ker := (Finset.mem_filter.mp hh₀).1
      have hR₀ := (Finset.mem_filter.mp hh₀).2
      have hsub_lift : solFiber R ⊆
          (polySpace d_Z).filter (fun h => h %ₘ P₀ ^ τ = h₀ %ₘ P₀ ^ τ) := by
        intro h hh
        have hh_ker := (Finset.mem_filter.mp hh).1
        have hR_eq := (Finset.mem_filter.mp hh).2
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh_ker).1, ?_⟩
        have hd1 := (thm_1_3_i_cartier_leibniz_kernel_congruence hd₀ hQ₀_shell hh_ker).2
        have hd0 := (thm_1_3_i_cartier_leibniz_kernel_congruence hd₀ hQ₀_shell hh₀_ker).2
        rw [hR_eq] at hd1
        rw [hR₀] at hd0
        have he1_dvd_e0 : P₀ ^ e₁ ∣ P₀ ^ e₀ :=
          ⟨P₀ ^ (e₀ - e₁), by rw [← pow_add, show e₁ + (e₀ - e₁) = e₀ by dsimp [e₁]; omega]⟩
        have hderiv_dvd : P₀ ^ e₁ ∣ Polynomial.derivative (P₀ ^ e₀) :=
          pow_even_floor_dvd_derivative_pow P₀ he₀
        have hsum_e1 : P₀ ^ e₁ ∣
            (C ^ 2 * h ^ 4 + C * Polynomial.derivative (P₀ ^ e₀) * h + R ^ 2) +
            (C ^ 2 * h₀ ^ 4 + C * Polynomial.derivative (P₀ ^ e₀) * h₀ + R ^ 2) :=
          dvd_trans he1_dvd_e0 (dvd_add hd1 hd0)
        have h4 : (h + h₀) ^ 4 = h ^ 4 + h₀ ^ 4 := by
          calc (h + h₀) ^ 4 = ((h + h₀) ^ 2) ^ 2 := by ring
            _ = (h ^ 2 + h₀ ^ 2) ^ 2 := by rw [poly_add_sq]
            _ = h ^ 4 + h₀ ^ 4 := by rw [poly_add_sq]; ring
        have hC2_h4 : P₀ ^ e₁ ∣ C ^ 2 * (h + h₀) ^ 4 := by
          have halg : C ^ 2 * (h + h₀) ^ 4 =
              ((C ^ 2 * h ^ 4 + C * Polynomial.derivative (P₀ ^ e₀) * h + R ^ 2) +
               (C ^ 2 * h₀ ^ 4 + C * Polynomial.derivative (P₀ ^ e₀) * h₀ + R ^ 2)) +
              Polynomial.derivative (P₀ ^ e₀) * (C * (h + h₀)) := by
            rw [h4]
            calc C ^ 2 * (h ^ 4 + h₀ ^ 4)
                = C ^ 2 * (h ^ 4 + h₀ ^ 4) + (R ^ 2 + R ^ 2) +
                    (C * Polynomial.derivative (P₀ ^ e₀) * (h + h₀) +
                     C * Polynomial.derivative (P₀ ^ e₀) * (h + h₀)) := by
                      rw [poly_add_self, poly_add_self, add_zero, add_zero]
              _ = _ := by ring
          rw [halg]
          exact dvd_add hsum_e1 (dvd_mul_of_dvd_left hderiv_dvd _)
        have hP_h4 : P₀ ^ e₁ ∣ (h + h₀) ^ 4 := hC2_cop.symm.dvd_of_dvd_mul_left hC2_h4
        have hPτ_dvd : P₀ ^ τ ∣ h + h₀ :=
          pow_ceil_quarter_dvd_of_pow_dvd_pow_four hP_irr e₁ hP_h4
        have hm0 : (h + h₀) %ₘ P₀ ^ τ = 0 :=
          (dvd_iff_modByMonic_eq_zero (hQe_deg τ).1.ne_zero).mp hPτ_dvd
        rw [add_modByMonic_eq (hQe_deg τ).1.ne_zero] at hm0
        exact (poly_add_eq_zero_iff _ _).mp hm0
      exact le_trans (Finset.card_le_card hsub_lift)
        (card_lifts_mod_le (by nlinarith) hPτ_shell (h₀ %ₘ P₀ ^ τ))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hpart : cartierKernel (P₀ ^ e₀) C d_Z = (polySpace (d₀ - d_Z)).biUnion solFiber := by
    ext h
    simp only [solFiber, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hh
      exact ⟨cartierResidual (P₀ ^ e₀) C h,
        (thm_1_3_i_cartier_leibniz_kernel_congruence hd₀ hQ₀_shell hh).1, hh, rfl⟩
    · rintro ⟨_, _, hh, _⟩; exact hh
  calc (cartierKernel (P₀ ^ e₀) C d_Z).card
      = ((polySpace (d₀ - d_Z)).biUnion solFiber).card := congrArg Finset.card hpart
    _ ≤ ∑ R ∈ polySpace (d₀ - d_Z), (solFiber R).card := Finset.card_biUnion_le
    _ ≤ ∑ _R ∈ polySpace (d₀ - d_Z), 2 ^ (d_Z - τ * δ) := Finset.sum_le_sum hsol_card
    _ = 2 ^ ((d₀ - d_Z) + (d_Z - τ * δ)) := by
        rw [Finset.sum_const, card_polySpace, smul_eq_mul, ← pow_add]

/-! ## Section 5: Postnikov Quartic Truncation and Theorem 1.3(ii) Weyl Bounds -/

/-- **Equation (4.4) (`eq:postnikov-quartic`): Characteristic-2 Postnikov 4-term modular inverse
truncation.** -/
theorem postnikov_quartic_inv_congr {M L y₀ z : F2Poly}
    (hM1 : 1 ≤ M.natDegree) (hML4 : M ∣ L ^ 4)
    (hy₀ : IsCoprime y₀ M) (hyz : IsCoprime (y₀ + L * z) M) :
    M ∣ modInv (y₀ + L * z) M +
      (modInv y₀ M + modInv y₀ M ^ 2 * L * z +
        modInv y₀ M ^ 3 * L ^ 2 * z ^ 2 + modInv y₀ M ^ 4 * L ^ 3 * z ^ 3) := by
  let u := modInv y₀ M
  let P_z := u + u ^ 2 * L * z + u ^ 3 * L ^ 2 * z ^ 2 + u ^ 4 * L ^ 3 * z ^ 3
  have hu_inv : M ∣ y₀ * u + 1 := dvd_mul_modInv_add_one hM1 hy₀
  have hcheck : M ∣ (y₀ + L * z) * P_z + 1 := by
    rcases hu_inv with ⟨k, hk⟩
    have hyu : y₀ * u = 1 + M * k := by
      calc y₀ * u = (y₀ * u + 1) + 1 := (poly_add_cancel_right _ 1).symm
        _ = 1 + M * k := by rw [hk, add_comm]
    have halg : (y₀ + L * z) * P_z + 1 =
        (M * k) * (1 + u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3) +
        L ^ 4 * (u ^ 4 * z ^ 4) := by
      dsimp [P_z]
      calc (y₀ + L * z) * (u + u ^ 2 * L * z + u ^ 3 * L ^ 2 * z ^ 2 + u ^ 4 * L ^ 3 * z ^ 3) + 1
          = (y₀ * u) * (1 + u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3) +
              (u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3 + u ^ 4 * L ^ 4 * z ^ 4) +
              1 := by ring
        _ = (1 + M * k) * (1 + u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3) +
              (u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3 + u ^ 4 * L ^ 4 * z ^ 4) +
              1 := by rw [hyu]
        _ = (M * k) * (1 + u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3) +
              L ^ 4 * (u ^ 4 * z ^ 4) +
              ((1 + 1) + (u * L * z + u * L * z) +
               (u ^ 2 * L ^ 2 * z ^ 2 + u ^ 2 * L ^ 2 * z ^ 2) +
               (u ^ 3 * L ^ 3 * z ^ 3 + u ^ 3 * L ^ 3 * z ^ 3)) := by ring
        _ = _ := by
              rw [poly_add_self, poly_add_self, poly_add_self, poly_add_self]
              simp
    rw [halg]
    exact dvd_add ⟨k * (1 + u * L * z + u ^ 2 * L ^ 2 * z ^ 2 + u ^ 3 * L ^ 3 * z ^ 3), by ring⟩
      (dvd_mul_of_dvd_left hML4 _)
  have h1 := dvd_mul_modInv_add_one hM1 hyz
  have hsum := dvd_add h1 hcheck
  have halg2 : ((y₀ + L * z) * modInv (y₀ + L * z) M + 1) + ((y₀ + L * z) * P_z + 1) =
      (y₀ + L * z) * (modInv (y₀ + L * z) M + P_z) := by
    calc ((y₀ + L * z) * modInv (y₀ + L * z) M + 1) + ((y₀ + L * z) * P_z + 1)
        = (y₀ + L * z) * (modInv (y₀ + L * z) M + P_z) + (1 + 1) := by ring
      _ = _ := by rw [poly_add_self, add_zero]
  rw [halg2] at hsum
  exact hyz.symm.dvd_of_dvd_mul_left hsum

/-- Exact cubic-Postnikov `u`-Weyl Cartier phase collapse identity (Section 4, Case (a)):
For `N_u := (b u^2 + Q₀ · polyOddPart(((b u^3) mod Q₀) Q₀)) mod Q₀^2`,
`Res_∞(w (N_{u + h} + N_u + N_h) / Q₀^2) = Res_∞(b w^2 (h u^2 + h^2 u) / Q₀)`. -/
theorem cubic_postnikov_u_weyl_phase_identity {d₀ : ℕ} {Q₀ : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ monicShell d₀) (b w u h : F2Poly) :
    let N : F2Poly → F2Poly := fun v =>
      (b * v ^ 2 + Q₀ * polyOddPart (((b * v ^ 3) %ₘ Q₀) * Q₀)) %ₘ Q₀ ^ 2
    resInf (w * (N (u + h) + N u + N h)) (Q₀ ^ 2) =
      resInf (b * w ^ 2 * (h * u ^ 2 + h ^ 2 * u)) Q₀ := by
  intro N
  obtain ⟨hQ_mon, hQ_deg⟩ := mem_monicShell_iff.mp hQ₀
  have hQ0 : Q₀ ≠ 0 := hQ_mon.ne_zero
  let F : F2Poly → F2Poly := fun v => b * v ^ 2 + Q₀ * polyOddPart (((b * v ^ 3) %ₘ Q₀) * Q₀)
  have hmod_drop : resInf (w * (N (u + h) + N u + N h)) (Q₀ ^ 2) =
      resInf (w * (F (u + h) + F u + F h)) (Q₀ ^ 2) := by
    apply resInf_congr
    have hd : ∀ v : F2Poly, Q₀ ^ 2 ∣ N v + F v := fun v => by
      use F v /ₘ Q₀ ^ 2
      have hq : F v = N v + Q₀ ^ 2 * (F v /ₘ Q₀ ^ 2) :=
        (Polynomial.modByMonic_add_div (F v) (Q₀ ^ 2)).symm
      calc N v + F v = N v + (N v + Q₀ ^ 2 * (F v /ₘ Q₀ ^ 2)) := by
            conv_lhs => arg 2; rw [hq]
        _ = (N v + N v) + Q₀ ^ 2 * (F v /ₘ Q₀ ^ 2) := by ring
        _ = _ := by rw [poly_add_self, zero_add]
    have hsum3 : Q₀ ^ 2 ∣ (N (u + h) + N u + N h) + (F (u + h) + F u + F h) := by
      have halg : (N (u + h) + N u + N h) + (F (u + h) + F u + F h) =
          (N (u + h) + F (u + h)) + (N u + F u) + (N h + F h) := by ring
      rw [halg]
      exact dvd_add (dvd_add (hd (u + h)) (hd u)) (hd h)
    have hmul_w : w * (N (u + h) + N u + N h) + w * (F (u + h) + F u + F h) =
        w * ((N (u + h) + N u + N h) + (F (u + h) + F u + F h)) := by ring
    rw [hmul_w]
    exact dvd_mul_of_dvd_right hsum3 w
  rw [hmod_drop]
  have hcube_diff : (u + h) ^ 3 + u ^ 3 + h ^ 3 = h * u ^ 2 + h ^ 2 * u := by
    calc (u + h) ^ 3 + u ^ 3 + h ^ 3
        = (u + h) ^ 2 * (u + h) + u ^ 3 + h ^ 3 := by ring
      _ = (u ^ 2 + h ^ 2) * (u + h) + u ^ 3 + h ^ 3 := by rw [poly_add_sq]
      _ = (u ^ 3 + u ^ 3) + (h ^ 3 + h ^ 3) + (h * u ^ 2 + h ^ 2 * u) := by ring
      _ = h * u ^ 2 + h ^ 2 * u := by rw [poly_add_self, poly_add_self, zero_add, zero_add]
  have hF_diff : F (u + h) + F u + F h =
      Q₀ * polyOddPart (((b * (h * u ^ 2 + h ^ 2 * u)) %ₘ Q₀) * Q₀) := by
    dsimp [F]
    have hlin2 : b * (u + h) ^ 2 + b * u ^ 2 + b * h ^ 2 = 0 := by
      rw [poly_add_sq]
      calc b * (u ^ 2 + h ^ 2) + b * u ^ 2 + b * h ^ 2
          = (b * u ^ 2 + b * u ^ 2) + (b * h ^ 2 + b * h ^ 2) := by ring
        _ = 0 := by rw [poly_add_self, poly_add_self, add_zero]
    have hmod3 : (b * (u + h) ^ 3) %ₘ Q₀ + (b * u ^ 3) %ₘ Q₀ + (b * h ^ 3) %ₘ Q₀ =
        (b * (h * u ^ 2 + h ^ 2 * u)) %ₘ Q₀ := by
      rw [← add_modByMonic_eq hQ0, ← add_modByMonic_eq hQ0]
      congr 1
      rw [← hcube_diff]; ring
    have hodd3 : polyOddPart (((b * (u + h) ^ 3) %ₘ Q₀) * Q₀) +
        polyOddPart (((b * u ^ 3) %ₘ Q₀) * Q₀) +
        polyOddPart (((b * h ^ 3) %ₘ Q₀) * Q₀) =
        polyOddPart (((b * (h * u ^ 2 + h ^ 2 * u)) %ₘ Q₀) * Q₀) := by
      rw [← polyOddPart_add, ← polyOddPart_add, ← add_mul, ← add_mul, hmod3]
    calc (b * (u + h) ^ 2 + Q₀ * polyOddPart (((b * (u + h) ^ 3) %ₘ Q₀) * Q₀)) +
          (b * u ^ 2 + Q₀ * polyOddPart (((b * u ^ 3) %ₘ Q₀) * Q₀)) +
          (b * h ^ 2 + Q₀ * polyOddPart (((b * h ^ 3) %ₘ Q₀) * Q₀))
        = (b * (u + h) ^ 2 + b * u ^ 2 + b * h ^ 2) +
          Q₀ * (polyOddPart (((b * (u + h) ^ 3) %ₘ Q₀) * Q₀) +
            polyOddPart (((b * u ^ 3) %ₘ Q₀) * Q₀) +
            polyOddPart (((b * h ^ 3) %ₘ Q₀) * Q₀)) := by ring
      _ = _ := by rw [hlin2, zero_add, hodd3]
  rw [hF_diff]
  have hcancel_Q : ∀ G : F2Poly, resInf (Q₀ * G) (Q₀ ^ 2) = resInf G Q₀ := by
    intro G
    let R_G := G %ₘ Q₀
    have hRG_mem : R_G ∈ polySpace d₀ := hQ_deg ▸ modByMonic_mem_polySpace (hQ_deg ▸ hd₀) G
    have hG_div : Q₀ ^ 2 ∣ Q₀ * G + Q₀ * R_G := by
      use G /ₘ Q₀
      have hq := Polynomial.modByMonic_add_div G Q₀
      calc Q₀ * G + Q₀ * R_G = Q₀ * ((R_G + Q₀ * (G /ₘ Q₀)) + R_G) := by
            dsimp [R_G]; nth_rw 1 [← hq]; ring
        _ = Q₀ * ((R_G + R_G) + Q₀ * (G /ₘ Q₀)) := by ring
        _ = Q₀ ^ 2 * (G /ₘ Q₀) := by rw [poly_add_self, zero_add]; ring
    rw [resInf_congr hG_div]
    have hQR_mem : Q₀ * R_G ∈ polySpace (Q₀ ^ 2).natDegree := by
      rw [mem_polySpace_iff]
      by_cases hRz : R_G = 0
      · rw [hRz, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · have hRd := natDegree_lt_of_mem_polySpace hd₀ hRG_mem
        rw [degree_eq_natDegree (mul_ne_zero hQ0 hRz), natDegree_mul hQ0 hRz,
          sq, natDegree_mul hQ0 hQ0, hQ_deg]
        exact_mod_cast (by omega : d₀ + R_G.natDegree < d₀ + d₀)
    have hQ2_deg : (Q₀ ^ 2).natDegree = 2 * d₀ := by
      rw [sq, natDegree_mul hQ0 hQ0, hQ_deg]; ring
    have hQ2_1 : 1 ≤ (Q₀ ^ 2).natDegree := by omega
    rw [resInf, modByMonic_eq_self_of_mem_polySpace hQ2_1 hQR_mem, hQ2_deg]
    rcases Finset.mem_image.mp hQ₀ with ⟨rQ, hrQ, hQ_split⟩
    conv_lhs => rw [← hQ_split, add_mul, coeff_add]
    have hrR0 : (rQ * R_G).coeff (2 * d₀ - 1) = 0 := by
      by_cases hrz : rQ = 0; · simp [hrz]
      by_cases hRz : R_G = 0; · simp [hRz]
      apply coeff_eq_zero_of_natDegree_lt
      have h1 := natDegree_lt_of_mem_polySpace hd₀ hrQ
      have h2 := natDegree_lt_of_mem_polySpace hd₀ hRG_mem
      rw [natDegree_mul hrz hRz]; omega
    have hidx : 2 * d₀ - 1 = (d₀ - 1) + d₀ := by omega
    rw [hrR0, add_zero, hidx, coeff_X_pow_mul]
    unfold resInf
    rw [hQ_deg]
  have hmul_Q : w * (Q₀ * polyOddPart (((b * (h * u ^ 2 + h ^ 2 * u)) %ₘ Q₀) * Q₀)) =
      Q₀ * (polyOddPart (((b * (h * u ^ 2 + h ^ 2 * u)) %ₘ Q₀) * Q₀) * w) := by ring
  rw [hmul_Q, hcancel_Q, ← cartier_resInf_adjoint hd₀ hQ₀ (b * (h * u ^ 2 + h ^ 2 * u)) w]
  congr 1; ring

open Classical in
/-- Single-bucket Postnikov quartic Weyl differencing bound (`M = M_co * Q₀^4`, `L = M_co * Q₀`):
On `z ∈ polySpace d_Z`, one Weyl step collapses the phase to `cartierForm Q₀ C h z`. -/
theorem quartic_postnikov_bucket_weyl_sq {d₀ d_co d_Z : ℕ} {M_co Q₀ b y₀ : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ monicShell d₀) (hM_co : M_co ∈ monicShell d_co)
    (hy₀ : IsCoprime y₀ (M_co * Q₀)) :
    let M := M_co * Q₀ ^ 4
    let L := M_co * Q₀
    let C := (b * M_co ^ 2 * modInv y₀ M ^ 4) %ₘ Q₀
    (∑ z ∈ polySpace d_Z, psi M (b * modInv (y₀ + L * z) M)) ^ 2 ≤
      (2 : ℝ) ^ d_Z * ((cartierKernel Q₀ C d_Z).card : ℝ) := by
  intro M L C
  obtain ⟨hQ_mon, hQ_deg⟩ := mem_monicShell_iff.mp hQ₀
  obtain ⟨hMc_mon, hMc_deg⟩ := mem_monicShell_iff.mp hM_co
  have hM_deg : M.natDegree = d_co + 4 * d₀ := by
    dsimp [M]
    rw [natDegree_mul hMc_mon.ne_zero (hQ_mon.pow 4).ne_zero, natDegree_pow, hMc_deg, hQ_deg]
  have hM1 : 1 ≤ M.natDegree := by omega
  have hQ1 : 1 ≤ Q₀.natDegree := hQ_deg ▸ hd₀
  have hy₀_M : IsCoprime y₀ M := by
    rcases IsCoprime.mul_right_iff.mp hy₀ with ⟨hc1, hc2⟩
    exact hc1.mul_right hc2.pow_right
  have hyz_M : ∀ z : F2Poly, IsCoprime (y₀ + L * z) M := by
    intro z
    have hyz_L : IsCoprime (y₀ + L * z) L := by
      rcases hy₀ with ⟨u, v, huv⟩
      refine ⟨u, v + u * z, ?_⟩
      calc u * (y₀ + L * z) + (v + u * z) * L
          = (u * y₀ + v * L) + (u * L * z + u * L * z) := by ring
        _ = 1 := by rw [huv, poly_add_self, add_zero]
    rcases IsCoprime.mul_right_iff.mp hyz_L with ⟨hc1, hc2⟩
    exact hc1.mul_right hc2.pow_right
  have hML4 : M ∣ L ^ 4 := ⟨M_co ^ 3, by dsimp [M, L]; ring⟩
  let u := modInv y₀ M
  let P : F2Poly → F2Poly := fun z =>
    b * (u + u ^ 2 * L * z + u ^ 3 * L ^ 2 * z ^ 2 + u ^ 4 * L ^ 3 * z ^ 3)
  have hrew_sum : (∑ z ∈ polySpace d_Z, psi M (b * modInv (y₀ + L * z) M)) =
      ∑ z ∈ polySpace d_Z, psi M (P z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    apply psi_congr
    have hinv := postnikov_quartic_inv_congr hM1 hML4 hy₀_M (hyz_M z)
    have halg : b * modInv (y₀ + L * z) M + P z =
        b * (modInv (y₀ + L * z) M +
          (u + u ^ 2 * L * z + u ^ 3 * L ^ 2 * z ^ 2 + u ^ 4 * L ^ 3 * z ^ 3)) := by
      dsimp [P, u]; ring
    rw [halg]
    exact dvd_mul_of_dvd_right hinv b
  rw [hrew_sum]
  have hweyl : (∑ z ∈ polySpace d_Z, psi M (P z)) ^ 2 =
      ∑ h ∈ polySpace d_Z, psi M (P h + b * u) *
        ∑ z ∈ polySpace d_Z, (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1) := by
    rw [sq, Finset.sum_mul]
    have hshift : ∑ z₁ ∈ polySpace d_Z, (psi M (P z₁) * ∑ z₂ ∈ polySpace d_Z, psi M (P z₂)) =
        ∑ h ∈ polySpace d_Z, ∑ z ∈ polySpace d_Z, psi M (P (z + h) + P z) := by
      simp_rw [Finset.mul_sum, ← psi_add]
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => (p.1 + p.2, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product] at hp ⊢
        exact ⟨add_mem_polySpace hp.1 hp.2, hp.2⟩
      · intro p₁ _ p₂ _ heq
        have h2 : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
        have h1 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := (Prod.mk.inj heq).1
        rw [h2] at h1
        exact Prod.ext (add_right_cancel h1) h2
      · intro q hq
        rw [Finset.mem_product] at hq
        refine ⟨(q.1 + q.2, q.2), Finset.mem_product.mpr ⟨add_mem_polySpace hq.1 hq.2, hq.2⟩, ?_⟩
        ext <;> simp [poly_add_cancel_right]
      · intro p _
        dsimp only
        rw [add_comm p.2 (p.1 + p.2), poly_add_cancel_right]
    rw [hshift]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hP_diff : P (z + h) + P z =
        (P h + b * u) + (M_co * Q₀ ^ 3) * (b * M_co ^ 2 * u ^ 4 * (h * z ^ 2 + h ^ 2 * z)) := by
      dsimp [P, L]
      have hzh3 : (z + h) ^ 3 = (z ^ 2 + h ^ 2) * (z + h) := by
        rw [pow_succ, poly_add_sq]
      have hsq_z : (z + h) ^ 2 = z ^ 2 + h ^ 2 := poly_add_sq z h
      calc b * (u + u ^ 2 * (M_co * Q₀) * (z + h) + u ^ 3 * (M_co * Q₀) ^ 2 * (z + h) ^ 2 +
              u ^ 4 * (M_co * Q₀) ^ 3 * (z + h) ^ 3) +
            b * (u + u ^ 2 * (M_co * Q₀) * z + u ^ 3 * (M_co * Q₀) ^ 2 * z ^ 2 +
              u ^ 4 * (M_co * Q₀) ^ 3 * z ^ 3)
          = (b * (u + u ^ 2 * (M_co * Q₀) * h + u ^ 3 * (M_co * Q₀) ^ 2 * h ^ 2 +
              u ^ 4 * (M_co * Q₀) ^ 3 * h ^ 3) + b * u) +
            (M_co * Q₀ ^ 3) * (b * M_co ^ 2 * u ^ 4 * (h * z ^ 2 + h ^ 2 * z)) +
            ((b * u ^ 2 * (M_co * Q₀) * z + b * u ^ 2 * (M_co * Q₀) * z) +
              (b * u ^ 3 * (M_co * Q₀) ^ 2 * z ^ 2 + b * u ^ 3 * (M_co * Q₀) ^ 2 * z ^ 2) +
              (b * u ^ 4 * (M_co * Q₀) ^ 3 * z ^ 3 + b * u ^ 4 * (M_co * Q₀) ^ 3 * z ^ 3)) := by
            rw [hzh3, hsq_z]; ring
        _ = _ := by
            simp only [poly_add_self, add_zero]
    rw [hP_diff, psi_add]
    congr 1
    let K_f := M_co * Q₀ ^ 3
    have hK_mon : K_f.Monic := hMc_mon.mul (hQ_mon.pow 3)
    have hK_deg : K_f.natDegree = d_co + 3 * d₀ := by
      dsimp [K_f]
      rw [natDegree_mul hMc_mon.ne_zero (hQ_mon.pow 3).ne_zero, natDegree_pow, hMc_deg, hQ_deg]
    have hM_eq : M = K_f * Q₀ := by dsimp [M, K_f]; ring
    have hres_cancel : ∀ G : F2Poly, resInf (K_f * G) M = resInf G Q₀ := by
      intro G
      let R_G := G %ₘ Q₀
      have hRG_mem : R_G ∈ polySpace d₀ := hQ_deg ▸ modByMonic_mem_polySpace hQ1 G
      have hdiv_M : M ∣ K_f * G + K_f * R_G := by
        use G /ₘ Q₀
        have hq := Polynomial.modByMonic_add_div G Q₀
        rw [hM_eq]
        calc K_f * G + K_f * R_G = K_f * ((R_G + Q₀ * (G /ₘ Q₀)) + R_G) := by
              dsimp [R_G]; nth_rw 1 [← hq]; ring
          _ = K_f * ((R_G + R_G) + Q₀ * (G /ₘ Q₀)) := by ring
          _ = K_f * Q₀ * (G /ₘ Q₀) := by rw [poly_add_self, zero_add]; ring
      rw [resInf_congr hdiv_M]
      have hKR_mem : K_f * R_G ∈ polySpace M.natDegree := by
        rw [mem_polySpace_iff]
        by_cases hRz : R_G = 0
        · rw [hRz, mul_zero, degree_zero]
          exact WithBot.bot_lt_coe _
        · have hRd := natDegree_lt_of_mem_polySpace hd₀ hRG_mem
          rw [degree_eq_natDegree (mul_ne_zero hK_mon.ne_zero hRz),
            natDegree_mul hK_mon.ne_zero hRz, hK_deg, hM_deg]
          exact_mod_cast (by omega : d_co + 3 * d₀ + R_G.natDegree < d_co + 4 * d₀)
      rw [resInf, modByMonic_eq_self_of_mem_polySpace hM1 hKR_mem, hM_deg]
      have hK_shell : K_f ∈ monicShell (d_co + 3 * d₀) :=
        mem_monicShell_iff.mpr ⟨hK_mon, hK_deg⟩
      rcases Finset.mem_image.mp hK_shell with ⟨rK, hrK, hK_split⟩
      rw [← hK_split, add_mul, coeff_add]
      have hrR0 : (rK * R_G).coeff (d_co + 4 * d₀ - 1) = 0 := by
        by_cases hrz : rK = 0; · simp [hrz]
        by_cases hRz : R_G = 0; · simp [hRz]
        apply coeff_eq_zero_of_natDegree_lt
        have h1 := natDegree_lt_of_mem_polySpace (by omega) hrK
        have h2 := natDegree_lt_of_mem_polySpace hd₀ hRG_mem
        rw [natDegree_mul hrz hRz]; omega
      have hidx : d_co + 4 * d₀ - 1 = (d₀ - 1) + (d_co + 3 * d₀) := by omega
      rw [hrR0, add_zero, hidx, coeff_X_pow_mul]
      unfold resInf
      rw [hQ_deg]
    unfold psi cartierForm
    rw [hres_cancel]
    have hC_congr : resInf (b * M_co ^ 2 * u ^ 4 * (h * z ^ 2 + h ^ 2 * z)) Q₀ =
        resInf (C * (h * z ^ 2 + h ^ 2 * z)) Q₀ := by
      apply resInf_congr
      use ((b * M_co ^ 2 * u ^ 4) /ₘ Q₀) * (h * z ^ 2 + h ^ 2 * z)
      have hq := Polynomial.modByMonic_add_div (b * M_co ^ 2 * u ^ 4) Q₀
      calc b * M_co ^ 2 * u ^ 4 * (h * z ^ 2 + h ^ 2 * z) + C * (h * z ^ 2 + h ^ 2 * z)
          = ((C + Q₀ * ((b * M_co ^ 2 * u ^ 4) /ₘ Q₀)) + C) * (h * z ^ 2 + h ^ 2 * z) := by
              dsimp [C]; nth_rw 1 [← hq]; ring
        _ = ((C + C) + Q₀ * ((b * M_co ^ 2 * u ^ 4) /ₘ Q₀)) * (h * z ^ 2 + h ^ 2 * z) := by ring
        _ = _ := by rw [poly_add_self, zero_add]; ring
    rw [hC_congr]
  have hchar_z : ∀ h ∈ polySpace d_Z,
      ∑ z ∈ polySpace d_Z, (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1) =
        if h ∈ cartierKernel Q₀ C d_Z then (2 : ℝ) ^ d_Z else 0 := by
    intro h hh
    split_ifs with hker
    · have hall := (Finset.mem_filter.mp hker).2
      have h1 : ∀ z ∈ polySpace d_Z,
          (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1) = 1 :=
        fun z hz => by simp [hall z hz]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, card_polySpace]; simp
    · have hex_z : ∃ z₀ ∈ polySpace d_Z, cartierForm Q₀ C h z₀ = 1 := by
        by_contra hall_not1
        push Not at hall_not1
        apply hker
        refine Finset.mem_filter.mpr ⟨hh, fun z hz => ?_⟩
        rcases f2_eq_zero_or_one (cartierForm Q₀ C h z) with h0 | h1
        · exact h0
        · exact False.elim (hall_not1 z hz h1)
      rcases hex_z with ⟨z₀, hz₀_mem, hz₀_1⟩
      let S_z := ∑ z ∈ polySpace d_Z, (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1)
      have hneg : S_z = -S_z := by
        have hbij : S_z = ∑ z ∈ polySpace d_Z,
            (if cartierForm Q₀ C h (z + z₀) = 0 then (1 : ℝ) else -1) := by
          refine Finset.sum_bij (fun z _ => z + z₀) ?_ ?_ ?_ ?_
          · intro z hz; exact add_mem_polySpace hz hz₀_mem
          · intro z₁ _ z₂ _ heq; exact add_right_cancel heq
          · intro z hz
            exact ⟨z + z₀, add_mem_polySpace hz hz₀_mem, poly_add_cancel_right z z₀⟩
          · intro z _; rw [poly_add_cancel_right]
        have hlin : ∀ z ∈ polySpace d_Z,
            (if cartierForm Q₀ C h (z + z₀) = 0 then (1 : ℝ) else -1) =
              -(if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1) := by
          intro z _
          have hadd_f : cartierForm Q₀ C h (z + z₀) =
              cartierForm Q₀ C h z + cartierForm Q₀ C h z₀ := by
            unfold cartierForm
            rw [poly_add_sq]
            have halg : C * (h * (z ^ 2 + z₀ ^ 2) + h ^ 2 * (z + z₀)) =
                C * (h * z ^ 2 + h ^ 2 * z) + C * (h * z₀ ^ 2 + h ^ 2 * z₀) := by ring
            rw [halg, resInf_add]
          rw [hadd_f, hz₀_1]
          rcases f2_eq_zero_or_one (cartierForm Q₀ C h z) with h0 | h1
          · simp [h0]
          · simp [h1]
        calc S_z = ∑ z ∈ polySpace d_Z,
              (if cartierForm Q₀ C h (z + z₀) = 0 then (1 : ℝ) else -1) := hbij
          _ = ∑ z ∈ polySpace d_Z,
              -(if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1) :=
              Finset.sum_congr rfl hlin
          _ = -S_z := by dsimp [S_z]; exact Finset.sum_neg_distrib _
      linarith
  rw [hweyl]
  calc ∑ h ∈ polySpace d_Z, psi M (P h + b * u) *
        ∑ z ∈ polySpace d_Z, (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1)
      ≤ |∑ h ∈ polySpace d_Z, psi M (P h + b * u) *
          ∑ z ∈ polySpace d_Z, (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1)| :=
          le_abs_self _
    _ ≤ ∑ h ∈ polySpace d_Z,
          |psi M (P h + b * u) *
            (if h ∈ cartierKernel Q₀ C d_Z then (2 : ℝ) ^ d_Z else 0)| := by
          have hc : ∀ h ∈ polySpace d_Z,
              psi M (P h + b * u) *
                ∑ z ∈ polySpace d_Z, (if cartierForm Q₀ C h z = 0 then (1 : ℝ) else -1) =
              psi M (P h + b * u) *
                (if h ∈ cartierKernel Q₀ C d_Z then (2 : ℝ) ^ d_Z else 0) :=
            fun h hh => by rw [hchar_z h hh]
          rw [Finset.sum_congr rfl hc]
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h ∈ polySpace d_Z, (if h ∈ cartierKernel Q₀ C d_Z then (2 : ℝ) ^ d_Z else 0) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [abs_mul, abs_psi, one_mul, abs_of_nonneg (by split_ifs <;> positivity)]
    _ = (2 : ℝ) ^ d_Z * ((cartierKernel Q₀ C d_Z).card : ℝ) := by
          rw [← Finset.sum_filter]
          have hsub : (polySpace d_Z).filter (fun h => h ∈ cartierKernel Q₀ C d_Z) =
              cartierKernel Q₀ C d_Z := by
            ext h; simp [cartierKernel]
          rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- **Theorem 1.3(ii)(b) for prime-base mixed-quartic moduli `M = M_co * Q₀^4` (`Q₀ ∈ 𝒫_{d₀}`):**
`|S^{(m')}(M_co Q₀^4; b)|^2 ≤ 4 · 2^{2 d_L + d_Z + ((d₀ - d_Z) + (d_Z - d₀))}`
where `d_L = d_co + d₀` and `d_Z = m' - d_L`. -/
theorem thm_1_3_ii_mixed_quartic_prime_base_sq {d₀ d_co m' : ℕ} {M_co Q₀ b : F2Poly}
    (hd₀ : 1 ≤ d₀) (hQ₀ : Q₀ ∈ primeShell d₀) (hM_co : M_co ∈ monicShell d_co)
    (hcop_McQ : IsCoprime M_co Q₀) (hm'_lb : d_co + d₀ ≤ m')
    (hb : IsCoprime b (M_co * Q₀ ^ 4)) :
    |kloostermanSumBare m' (M_co * Q₀ ^ 4) b| ^ 2 ≤
      4 * (2 : ℝ) ^ (2 * (d_co + d₀) + (m' - (d_co + d₀)) +
        ((d₀ - (m' - (d_co + d₀))) + ((m' - (d_co + d₀)) - d₀))) := by
  obtain ⟨hQ_mon, hQ_deg, _⟩ := mem_primeShell_iff.mp hQ₀
  obtain ⟨hMc_mon, hMc_deg⟩ := mem_monicShell_iff.mp hM_co
  have hQ_shell : Q₀ ∈ monicShell d₀ := mem_monicShell_iff.mpr ⟨hQ_mon, hQ_deg⟩
  let M := M_co * Q₀ ^ 4
  let L := M_co * Q₀
  let d_L := d_co + d₀
  let d_Z := m' - d_L
  have hL_mon : L.Monic := hMc_mon.mul hQ_mon
  have hL_deg : L.natDegree = d_L := by
    dsimp [L, d_L]; rw [natDegree_mul hMc_mon.ne_zero hQ_mon.ne_zero, hMc_deg, hQ_deg]
  have hM_deg : M.natDegree = d_co + 4 * d₀ := by
    dsimp [M]
    rw [natDegree_mul hMc_mon.ne_zero (hQ_mon.pow 4).ne_zero, natDegree_pow, hMc_deg, hQ_deg]
  have hM1 : 1 ≤ M.natDegree := by omega
  let R_cop := (polySpace d_L).filter (fun r₀ => IsCoprime r₀ L)
  have hbij_shell : kloostermanSumBare m' M b =
      ∑ r₀ ∈ R_cop, ∑ z ∈ polySpace d_Z, psi M (b * modInv ((L * X ^ d_Z + r₀) + L * z) M) := by
    unfold kloostermanSumBare kloostermanSum
    simp only [mul_one]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun rz _ => (L * X ^ d_Z + rz.1) + L * rz.2) ?_ ?_ ?_ ?_
    · intro rz hrz
      rw [Finset.mem_product] at hrz
      have hr_mem := (Finset.mem_filter.mp hrz.1).1
      have hr_cop := (Finset.mem_filter.mp hrz.1).2
      have hLXz_mon : (L * (X ^ d_Z + rz.2)).Monic := by
        have hXz_deg : rz.2.degree < (X ^ d_Z : F2Poly).degree := by
          simpa [degree_X_pow] using mem_polySpace_iff.mp hrz.2
        exact hL_mon.mul ((monic_X_pow d_Z).add_of_left hXz_deg)
      have hLXz_deg : (L * (X ^ d_Z + rz.2)).natDegree = m' := by
        have hXz_deg : rz.2.degree < (X ^ d_Z : F2Poly).degree := by
          simpa [degree_X_pow] using mem_polySpace_iff.mp hrz.2
        have hXz_mon : (X ^ d_Z + rz.2).Monic := (monic_X_pow d_Z).add_of_left hXz_deg
        rw [natDegree_mul hL_mon.ne_zero hXz_mon.ne_zero, hL_deg,
          natDegree_add_eq_left_of_degree_lt hXz_deg, natDegree_X_pow]
        omega
      have hy_eq : (L * X ^ d_Z + rz.1) + L * rz.2 = L * (X ^ d_Z + rz.2) + rz.1 := by ring
      have hr_lt : rz.1.degree < (L * (X ^ d_Z + rz.2)).degree := by
        rw [degree_eq_natDegree hLXz_mon.ne_zero, hLXz_deg]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp hr_mem) (by exact_mod_cast hm'_lb)
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [hy_eq, mem_monicShell_iff]
        exact ⟨hLXz_mon.add_of_left hr_lt,
          (natDegree_add_eq_left_of_degree_lt hr_lt).trans hLXz_deg⟩
      · have hy_cop_L : IsCoprime ((L * X ^ d_Z + rz.1) + L * rz.2) L := by
          rcases hr_cop with ⟨u, v, huv⟩
          refine ⟨u, v + u * (X ^ d_Z + rz.2), ?_⟩
          calc u * ((L * X ^ d_Z + rz.1) + L * rz.2) + (v + u * (X ^ d_Z + rz.2)) * L
              = (u * rz.1 + v * L) +
                  (u * L * (X ^ d_Z + rz.2) + u * L * (X ^ d_Z + rz.2)) := by ring
            _ = 1 := by rw [huv, poly_add_self, add_zero]
        rcases IsCoprime.mul_right_iff.mp hy_cop_L with ⟨hc1, hc2⟩
        exact hc1.mul_right hc2.pow_right
    · intro rz₁ h₁ rz₂ h₂ heq
      rw [Finset.mem_product] at h₁ h₂
      have hr1_mem : rz₁.1 ∈ polySpace L.natDegree :=
        hL_deg.symm ▸ (Finset.mem_filter.mp h₁.1).1
      have hr2_mem : rz₂.1 ∈ polySpace L.natDegree :=
        hL_deg.symm ▸ (Finset.mem_filter.mp h₂.1).1
      have hL1 : 1 ≤ L.natDegree := by omega
      have hmod1 : ((L * X ^ d_Z + rz₁.1) + L * rz₁.2) %ₘ L = rz₁.1 := by
        have halg : (L * X ^ d_Z + rz₁.1) + L * rz₁.2 = rz₁.1 + L * (X ^ d_Z + rz₁.2) := by ring
        rw [halg, add_modByMonic_eq hL_mon.ne_zero, Polynomial.self_mul_modByMonic hL_mon,
          add_zero, modByMonic_eq_self_of_mem_polySpace hL1 hr1_mem]
      have hmod2 : ((L * X ^ d_Z + rz₂.1) + L * rz₂.2) %ₘ L = rz₂.1 := by
        have halg : (L * X ^ d_Z + rz₂.1) + L * rz₂.2 = rz₂.1 + L * (X ^ d_Z + rz₂.2) := by ring
        rw [halg, add_modByMonic_eq hL_mon.ne_zero, Polynomial.self_mul_modByMonic hL_mon,
          add_zero, modByMonic_eq_self_of_mem_polySpace hL1 hr2_mem]
      have hr_eq : rz₁.1 = rz₂.1 := by rw [← hmod1, heq, hmod2]
      have hz_eq : rz₁.2 = rz₂.2 := by
        rw [hr_eq] at heq
        exact mul_left_cancel₀ hL_mon.ne_zero (add_left_cancel heq)
      exact Prod.ext hr_eq hz_eq
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hy_mon, hy_deg⟩ := mem_monicShell_iff.mp hy.1
      let r₀ := y %ₘ L
      let q := y /ₘ L
      have hq_add : r₀ + L * q = y := Polynomial.modByMonic_add_div y L
      have hL1 : 1 ≤ L.natDegree := by omega
      have hr_mem : r₀ ∈ polySpace d_L := hL_deg ▸ modByMonic_mem_polySpace hL1 y
      have hr_lt_y : r₀.degree < y.degree := by
        rw [degree_eq_natDegree hy_mon.ne_zero, hy_deg]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp hr_mem) (by exact_mod_cast hm'_lb)
      have hLq_eq : L * q = y + r₀ := by
        calc L * q = r₀ + (r₀ + L * q) := (poly_add_cancel_left r₀ (L * q)).symm
          _ = y + r₀ := by rw [hq_add, add_comm]
      have hLq_mon : (L * q).Monic := by rw [hLq_eq]; exact hy_mon.add_of_left hr_lt_y
      have hLq_deg : (L * q).natDegree = m' := by
        rw [hLq_eq, natDegree_add_eq_left_of_degree_lt hr_lt_y, hy_deg]
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hLq_mon.ne_zero
      have hq_deg : q.natDegree = d_Z := by
        rw [natDegree_mul hL_mon.ne_zero hq0, hL_deg] at hLq_deg; omega
      have hq_shell : q ∈ monicShell d_Z :=
        mem_monicShell_iff.mpr ⟨monic_of_ne_zero hq0, hq_deg⟩
      rcases Finset.mem_image.mp hq_shell with ⟨z, hz_mem, hq_z⟩
      have hr_cop : IsCoprime r₀ L := by
        have hy_L : IsCoprime y L := by
          rcases IsCoprime.mul_right_iff.mp hy.2 with ⟨hc1, hc4⟩
          have hcQ : IsCoprime y Q₀ := by
            have hpow : Q₀ ^ 4 = Q₀ * Q₀ ^ 3 := by ring
            rw [hpow] at hc4
            exact (IsCoprime.mul_right_iff.mp hc4).1
          exact hc1.mul_right hcQ
        rcases hy_L with ⟨u, v, huv⟩
        refine ⟨u, v + u * q, ?_⟩
        calc u * r₀ + (v + u * q) * L
            = u * (r₀ + L * q) + v * L := by ring
          _ = 1 := by rw [hq_add, huv]
      refine ⟨(r₀, z), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hr_cop⟩, hz_mem⟩, ?_⟩
      dsimp only
      calc (L * X ^ d_Z + r₀) + L * z = r₀ + L * (X ^ d_Z + z) := by ring
        _ = y := by rw [hq_z, hq_add]
    · intro _ _; rfl
  rw [hbij_shell]
  have hbucket : ∀ r₀ ∈ R_cop,
      |∑ z ∈ polySpace d_Z, psi M (b * modInv ((L * X ^ d_Z + r₀) + L * z) M)| ≤
        2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2) := by
    intro r₀ hr₀
    have hr_cop := (Finset.mem_filter.mp hr₀).2
    let y₀ := L * X ^ d_Z + r₀
    have hy₀_L : IsCoprime y₀ L := by
      rcases hr_cop with ⟨u, v, huv⟩
      refine ⟨u, v + u * X ^ d_Z, ?_⟩
      calc u * (L * X ^ d_Z + r₀) + (v + u * X ^ d_Z) * L
          = (u * r₀ + v * L) + (u * L * X ^ d_Z + u * L * X ^ d_Z) := by ring
        _ = 1 := by rw [huv, poly_add_self, add_zero]
    have hy₀_M : IsCoprime y₀ M := by
      rcases IsCoprime.mul_right_iff.mp hy₀_L with ⟨hc1, hc2⟩
      exact hc1.mul_right hc2.pow_right
    have hweyl := quartic_postnikov_bucket_weyl_sq (d_Z := d_Z) hd₀ hQ_shell hM_co hy₀_L (b := b)
    let C := (b * M_co ^ 2 * modInv y₀ M ^ 4) %ₘ Q₀
    have hC_cop : IsCoprime C Q₀ := by
      have hb_Q : IsCoprime b Q₀ := by
        rcases IsCoprime.mul_right_iff.mp hb with ⟨_, hc4⟩
        have hpow : Q₀ ^ 4 = Q₀ * Q₀ ^ 3 := by ring
        rw [hpow] at hc4
        exact (IsCoprime.mul_right_iff.mp hc4).1
      have hu_M : IsCoprime (modInv y₀ M) M := isCoprime_modInv hM1 hy₀_M
      have hu_Q : IsCoprime (modInv y₀ M) Q₀ := by
        rcases IsCoprime.mul_right_iff.mp hu_M with ⟨_, hc4⟩
        have hpow : Q₀ ^ 4 = Q₀ * Q₀ ^ 3 := by ring
        rw [hpow] at hc4
        exact (IsCoprime.mul_right_iff.mp hc4).1
      have hprod_cop : IsCoprime (b * M_co ^ 2 * modInv y₀ M ^ 4) Q₀ :=
        (hb_Q.mul_left hcop_McQ.pow_left).mul_left hu_Q.pow_left
      rcases hprod_cop with ⟨u, v, huv⟩
      have hq := Polynomial.modByMonic_add_div (b * M_co ^ 2 * modInv y₀ M ^ 4) Q₀
      refine ⟨u, v + u * ((b * M_co ^ 2 * modInv y₀ M ^ 4) /ₘ Q₀), ?_⟩
      calc u * C + (v + u * ((b * M_co ^ 2 * modInv y₀ M ^ 4) /ₘ Q₀)) * Q₀
          = u * (C + Q₀ * ((b * M_co ^ 2 * modInv y₀ M ^ 4) /ₘ Q₀)) + v * Q₀ := by ring
        _ = 1 := by dsimp [C] at *; rw [hq, huv]
    have hker := thm_1_3_i_prime_kernel_card_le (d_Z := d_Z) hd₀ hQ₀ hC_cop
    have hsq_le : |∑ z ∈ polySpace d_Z, psi M (b * modInv (y₀ + L * z) M)| ^ 2 ≤
        (2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2)) ^ 2 := by
      rw [sq_abs]
      calc (∑ z ∈ polySpace d_Z, psi M (b * modInv (y₀ + L * z) M)) ^ 2
          ≤ (2 : ℝ) ^ d_Z * ((cartierKernel Q₀ C d_Z).card : ℝ) := hweyl
        _ ≤ (2 : ℝ) ^ d_Z * ((4 * 2 ^ ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) := by
              gcongr
        _ = 4 * (2 : ℝ) ^ (d_Z + ((d₀ - d_Z) + (d_Z - d₀))) := by
              push_cast
              calc (2 : ℝ) ^ d_Z * (4 * (2 : ℝ) ^ ((d₀ - d_Z) + (d_Z - d₀)))
                  = 4 * ((2 : ℝ) ^ d_Z * (2 : ℝ) ^ ((d₀ - d_Z) + (d_Z - d₀))) := by ring
                _ = _ := by rw [← pow_add]
        _ = (2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _),
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              have h2 : (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2) * (2 : ℕ) =
                  ((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) := by push_cast; ring
              rw [h2, Real.rpow_natCast]
              norm_num
    rw [sq, sq] at hsq_le
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq_le
  have hR_card : (R_cop.card : ℝ) ≤ (2 : ℝ) ^ d_L := by
    have h1 : R_cop.card ≤ (polySpace d_L).card := Finset.card_filter_le _ _
    rw [card_polySpace] at h1
    exact_mod_cast h1
  have habs_le : |∑ r₀ ∈ R_cop, ∑ z ∈ polySpace d_Z,
      psi M (b * modInv ((L * X ^ d_Z + r₀) + L * z) M)| ≤
      (2 : ℝ) ^ d_L * (2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2)) := by
    calc |∑ r₀ ∈ R_cop, ∑ z ∈ polySpace d_Z, _|
        ≤ ∑ r₀ ∈ R_cop, |∑ z ∈ polySpace d_Z, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r₀ ∈ R_cop,
            2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2) :=
            Finset.sum_le_sum hbucket
      _ = (R_cop.card : ℝ) *
            (2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hR_card (by positivity)
  calc |∑ r₀ ∈ R_cop, ∑ z ∈ polySpace d_Z, _| ^ 2
      ≤ ((2 : ℝ) ^ d_L *
          (2 * (2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ = 4 * (2 : ℝ) ^ (2 * d_L + d_Z + ((d₀ - d_Z) + (d_Z - d₀))) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm d_L 2,
            ← Real.rpow_natCast ((2 : ℝ) ^ (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2)),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have h2 : (((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) / 2) * (2 : ℕ) =
              ((d_Z + ((d₀ - d_Z) + (d_Z - d₀)) : ℕ) : ℝ) := by push_cast; ring
          rw [h2, Real.rpow_natCast]
          have hexp : (2 : ℝ) ^ (2 * d_L) * (2 : ℝ) ^ (d_Z + ((d₀ - d_Z) + (d_Z - d₀))) =
              (2 : ℝ) ^ (2 * d_L + d_Z + ((d₀ - d_Z) + (d_Z - d₀))) := by
            rw [← pow_add, add_assoc]
          calc (2 : ℝ) ^ (2 * d_L) * (2 ^ 2 * (2 : ℝ) ^ (d_Z + ((d₀ - d_Z) + (d_Z - d₀))))
              = 4 * ((2 : ℝ) ^ (2 * d_L) *
                  (2 : ℝ) ^ (d_Z + ((d₀ - d_Z) + (d_Z - d₀)))) := by ring
            _ = _ := by rw [hexp]

end F2PrimeShellKloosterman
