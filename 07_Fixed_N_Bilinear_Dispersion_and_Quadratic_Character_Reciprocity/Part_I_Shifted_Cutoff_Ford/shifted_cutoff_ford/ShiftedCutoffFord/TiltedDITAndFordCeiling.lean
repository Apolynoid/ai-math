module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Complex-Tilted DIT Scaling, Erdős–Tenenbaum–Ford Constants, and `L¹`–`L²`–`L⁴` Matching Bounds

This module formalizes **Lemma 3.1** and **Theorem 1.3(i)–(ii)** of
`paper_shifted_cutoff_sub_logarithmic_ford.tex`:

* **Lemma 3.1** (`lemma_3_1_complex_dit_euler_boundary_vanishing`, `07U` Theorem 7.21(1)):
  on the complex-tilted circle `w₂ = γ e^{i ψ}`, the two-locus Dress–Iwaniec–Tenenbaum Euler
  factor `E_{p, w}(s; z₁, z₂)` evaluates identically to `1` along both boundary hyperplanes
  `z₁ = 0` (`p^{-z₁} = 1`) and `z₂ = 0` (`p^{-z₂} = 1`).
* **Theorem 1.3(i)** (`thm_1_3_i_ford_exponent_bounds_and_saddle_invariance`, `07O`/`07U`/`07V`):
  strict enclosure `δ_Ford = 1 - (1 + log(log 2)) / log 2 ∈ (0, 1)` (hence `0 < 1 - δ_Ford < 1`),
  stratum-wise Cauchy–Schwarz contraction ratio `√2 log 2 < 1`, universal `2k`-th moment saddle
  invariance `2^k w_{2k}^* - (k + 1) - (log w_{2k}^*) / log 2 = -δ_Ford` for all `k ∈ ℕ`, and
  `L⁴` collision integrability `2 w₄^* - 1 < 0`.
* **Theorem 1.3(ii)** (`thm_1_3_ii_stratum_l1_l2_l4_holder_matching_lower_bound`,
  `07V` Eq. `(7.49)`): weighted `L¹`–`L²`–`L⁴` Hölder interpolation `S₂^3 ≤ S₁^2 S₄` and matching
  `Θ(·)` lower bound certifying complete asymptotic exhaustion of all unsigned `|h_X|` methods.
-/

@[expose] public section

open Finset Real

namespace ShiftedCutoffFord

/-! ## Section 4.1: Lemma 3.1 — Complex-Tilted DIT Boundary Hyperplane Pole Cancellation -/

/-- Two-locus complex-tilted Dress–Iwaniec–Tenenbaum local Euler factor
`E_{p, w}(s; z₁, z₂) = (1 - w p^{-s}(p^{-z₁} + p^{-z₂} - p^{-z₁ - z₂})) / (1 - w p^{-s})`. -/
noncomputable def ditEulerFactor (w p_s p_z1 p_z2 : ℂ) : ℂ :=
  (1 - w * p_s * (p_z1 + p_z2 - p_z1 * p_z2)) / (1 - w * p_s)

/-- **Lemma 3.1** (`07U` Theorem 7.21(1)): Boundary-hyperplane pole elimination — whenever
`1 - w p^{-s} ≠ 0`, setting `p^{-z₁} = 1` (`z₁ = 0`) or `p^{-z₂} = 1` (`z₂ = 0`) makes
`ditEulerFactor` identically `1`. -/
theorem lemma_3_1_complex_dit_euler_boundary_vanishing (w p_s p_z1 p_z2 : ℂ)
    (hden : 1 - w * p_s ≠ 0) :
    ditEulerFactor w p_s 1 p_z2 = 1 ∧ ditEulerFactor w p_s p_z1 1 = 1 := by
  unfold ditEulerFactor
  have h1 : (1 : ℂ) + p_z2 - 1 * p_z2 = 1 := by ring
  have h2 : p_z1 + (1 : ℂ) - p_z1 * 1 = 1 := by ring
  rw [h1, h2, mul_one]
  exact ⟨div_self hden, div_self hden⟩

/-! ## Section 4.2: Theorem 1.3(i) — Erdős–Tenenbaum–Ford Constant and Saddle Invariance -/

/-- The Erdős–Tenenbaum–Ford multiplication-table exponent
`δ_Ford = 1 - (1 + log(log 2)) / log 2 ≈ 0.08607133`. -/
noncomputable def deltaFord : ℝ :=
  1 - (1 + Real.log (Real.log 2)) / Real.log 2

/-- Optimal `2k`-th moment tilt `w_{2k}^* = 1 / (2^k log 2)`. -/
noncomputable def momentTilt (k : ℕ) : ℝ :=
  1 / ((2 : ℝ) ^ k * Real.log 2)

/-- Elementary enclosure `1 / 2 < log 2` and `log 2 < 7 / 10` proved directly from exponential
series bounds without external decimal tables. -/
theorem log_two_enclosure : (1 : ℝ) / 2 < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
  constructor
  · rw [lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
    have hexp_neg : (1 : ℝ) / 2 < Real.exp (-(1 / 2 : ℝ)) := by
      have h := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
      linarith
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    nlinarith
  · rw [log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 2)]
    have hquad : (2269 : ℝ) / 1800 ≤ Real.exp (7 / 30 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 30) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      linarith
    have hcube : (2 : ℝ) < ((2269 : ℝ) / 1800) ^ 3 := by norm_num
    have hexp_cube : ((2269 : ℝ) / 1800) ^ 3 ≤ (Real.exp (7 / 30 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hquad 3
    have hexp_eq : (Real.exp (7 / 30 : ℝ)) ^ 3 = Real.exp (7 / 10 : ℝ) := by
      rw [← Real.exp_natCast_mul]
      norm_num
    linarith

/-- **Theorem 1.3(i)** (`07O`/`07U`/`07V`):
1. `0 < δ_Ford` and `0 < 1 - δ_Ford < 1` (strictly sub-logarithmic Ford exponent).
2. Stratum-wise geometric Cauchy–Schwarz contraction `√2 · log 2 < 1`.
3. Universal `2k`-moment saddle invariance: for every `k ∈ ℕ`,
   `2^k w_{2k}^* - (k + 1) - (log w_{2k}^*) / log 2 = -δ_Ford`.
4. `L⁴` inter-pair collision integrability `2 w₄^* - 1 < 0`. -/
theorem thm_1_3_i_ford_exponent_bounds_and_saddle_invariance :
    (0 < deltaFord ∧ 0 < 1 - deltaFord ∧ 1 - deltaFord < 1) ∧
    (Real.sqrt 2 * Real.log 2 < 1) ∧
    (∀ k : ℕ,
      (2 : ℝ) ^ k * momentTilt k - ((k : ℝ) + 1) -
        Real.log (momentTilt k) / Real.log 2 = -deltaFord) ∧
    (2 * momentTilt 2 - 1 < 0) := by
  rcases log_two_enclosure with ⟨hlo, hhi⟩
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog2_lt1 : Real.log 2 < 1 := by linarith
  have hdelta_pos : 0 < deltaFord := by
    unfold deltaFord
    have hlt_exp : Real.log 2 < Real.exp (Real.log 2 - 1) := by
      have h := Real.add_one_lt_exp (by linarith : Real.log 2 - 1 ≠ 0)
      linarith
    have hloglog : Real.log (Real.log 2) < Real.log 2 - 1 :=
      (Real.log_lt_iff_lt_exp hlog2_pos).mpr hlt_exp
    have hdiv : (1 + Real.log (Real.log 2)) / Real.log 2 < 1 := by
      rw [div_lt_one hlog2_pos]
      linarith
    linarith
  have hone_sub_pos : 0 < 1 - deltaFord := by
    unfold deltaFord
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      have hprod : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hexp_m1_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
      nlinarith
    have hgt_em1 : Real.exp (-1 : ℝ) < Real.log 2 := lt_trans hexp_neg1 hlo
    have hloglog_gt : (-1 : ℝ) < Real.log (Real.log 2) :=
      (Real.lt_log_iff_exp_lt hlog2_pos).mpr hgt_em1
    have hnum_pos : 0 < 1 + Real.log (Real.log 2) := by linarith
    have hsimp : 1 - (1 - (1 + Real.log (Real.log 2)) / Real.log 2) =
        (1 + Real.log (Real.log 2)) / Real.log 2 := by ring
    rw [hsimp]
    exact div_pos hnum_pos hlog2_pos
  refine ⟨⟨hdelta_pos, hone_sub_pos, by linarith⟩, ?_, ?_, ?_⟩
  · have hsq : (Real.sqrt 2 * Real.log 2) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  · intro k
    unfold momentTilt deltaFord
    have h2k_pos : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hlog_tilt :
        Real.log (1 / ((2 : ℝ) ^ k * Real.log 2)) =
          -((k : ℝ) * Real.log 2 + Real.log (Real.log 2)) := by
      rw [one_div, Real.log_inv, Real.log_mul h2k_pos.ne' hlog2_pos.ne', Real.log_pow]
    rw [hlog_tilt]
    field_simp [h2k_pos.ne', hlog2_pos.ne']
    ring
  · unfold momentTilt
    have hden : 0 < (2 : ℝ) ^ 2 * Real.log 2 := by positivity
    rw [sub_lt_zero]
    have h4 : (2 : ℝ) * (1 / ((2 : ℝ) ^ 2 * Real.log 2)) = 1 / (2 * Real.log 2) := by ring
    rw [h4, div_lt_one (by linarith)]
    linarith

/-! ## Section 4.3: Theorem 1.3(ii) — `L¹`–`L²`–`L⁴` Hölder Matching Lower Bound -/

/-- **Theorem 1.3(ii)** (`07V` Eq. `(7.49)`):
1. Weighted `L¹`–`L²`–`L⁴` Hölder interpolation: for any finite set `s`, non-negative weights
   `ω ≥ 0`, and non-negative amplitudes `h ≥ 0`,
   `(∑_{i ∈ s} ω_i h_i^2)^3 ≤ (∑_{i ∈ s} ω_i h_i)^2 (∑_{i ∈ s} ω_i h_i^4)`.
2. Matching `Θ(·)` lower-bound deduction: whenever the critical stratum satisfies
   `c₂ M ≤ ∑ ω_i h_i^2` and `∑ ω_i h_i^4 ≤ C₄ M` (`c₂, C₄ > 0`, `M ≥ 0`), the unsigned `L¹` sum
   is lower-bounded by `√(c₂^3 / C₄) · M ≤ ∑ ω_i h_i`. -/
theorem thm_1_3_ii_stratum_l1_l2_l4_holder_matching_lower_bound {ι : Type*}
    (s : Finset ι) (ω h : ι → ℝ)
    (hω : ∀ i ∈ s, 0 ≤ ω i) (hh : ∀ i ∈ s, 0 ≤ h i) :
    (∑ i ∈ s, ω i * (h i) ^ 2) ^ 3 ≤
      (∑ i ∈ s, ω i * h i) ^ 2 * (∑ i ∈ s, ω i * (h i) ^ 4) ∧
    (∀ c₂ C₄ M : ℝ, 0 < c₂ → 0 < C₄ → 0 ≤ M →
      c₂ * M ≤ ∑ i ∈ s, ω i * (h i) ^ 2 →
      ∑ i ∈ s, ω i * (h i) ^ 4 ≤ C₄ * M →
      Real.sqrt (c₂ ^ 3 / C₄) * M ≤ ∑ i ∈ s, ω i * h i) := by
  set S1 := ∑ i ∈ s, ω i * h i
  set S2 := ∑ i ∈ s, ω i * (h i) ^ 2
  set S3 := ∑ i ∈ s, ω i * (h i) ^ 3
  set S4 := ∑ i ∈ s, ω i * (h i) ^ 4
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun i hi => mul_nonneg (hω i hi) (hh i hi)
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun i hi => mul_nonneg (hω i hi) (sq_nonneg _)
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun i hi => mul_nonneg (hω i hi) (by positivity)
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => Real.sqrt (ω i * h i)) (fun i => Real.sqrt (ω i * (h i) ^ 3))
    have hA : (∑ i ∈ s, Real.sqrt (ω i * h i) ^ 2) = S1 := by
      refine Finset.sum_congr rfl fun i hi =>
        Real.sq_sqrt (mul_nonneg (hω i hi) (hh i hi))
    have hB : (∑ i ∈ s, Real.sqrt (ω i * (h i) ^ 3) ^ 2) = S3 := by
      refine Finset.sum_congr rfl fun i hi =>
        Real.sq_sqrt (mul_nonneg (hω i hi) (pow_nonneg (hh i hi) 3))
    have hAB :
        (∑ i ∈ s, Real.sqrt (ω i * h i) * Real.sqrt (ω i * (h i) ^ 3)) = S2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hω i hi) (hh i hi))]
      have hsq : (ω i * h i) * (ω i * (h i) ^ 3) = (ω i * (h i) ^ 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (hω i hi) (sq_nonneg _))]
    rwa [hA, hB, hAB] at hraw
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i => Real.sqrt (ω i * (h i) ^ 2)) (fun i => Real.sqrt (ω i * (h i) ^ 4))
    have hA : (∑ i ∈ s, Real.sqrt (ω i * (h i) ^ 2) ^ 2) = S2 := by
      refine Finset.sum_congr rfl fun i hi =>
        Real.sq_sqrt (mul_nonneg (hω i hi) (sq_nonneg _))
    have hB : (∑ i ∈ s, Real.sqrt (ω i * (h i) ^ 4) ^ 2) = S4 := by
      refine Finset.sum_congr rfl fun i hi =>
        Real.sq_sqrt (mul_nonneg (hω i hi) (pow_nonneg (hh i hi) 4))
    have hAB :
        (∑ i ∈ s, Real.sqrt (ω i * (h i) ^ 2) * Real.sqrt (ω i * (h i) ^ 4)) = S3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Real.sqrt_mul (mul_nonneg (hω i hi) (sq_nonneg _))]
      have hsq : (ω i * (h i) ^ 2) * (ω i * (h i) ^ 4) = (ω i * (h i) ^ 3) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (mul_nonneg (hω i hi) (pow_nonneg (hh i hi) 3))]
    rwa [hA, hB, hAB] at hraw
  have hholder : S2 ^ 3 ≤ S1 ^ 2 * S4 := by
    by_cases hS20 : S2 = 0
    · rw [hS20]
      nlinarith [hS4_nn, sq_nonneg S1]
    · have hS2_pos : 0 < S2 := lt_of_le_of_ne hS2_nn (Ne.symm hS20)
      have h4 : S2 ^ 4 ≤ (S1 ^ 2 * S4) * S2 := by
        calc
          S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
          _ ≤ (S1 * S3) ^ 2 := pow_le_pow_left₀ (sq_nonneg S2) hcs1 2
          _ = S1 ^ 2 * S3 ^ 2 := by ring
          _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg S1)
          _ = (S1 ^ 2 * S4) * S2 := by ring
      have hpow4 : S2 ^ 4 = S2 ^ 3 * S2 := by ring
      rw [hpow4] at h4
      exact le_of_mul_le_mul_right h4 hS2_pos
  refine ⟨hholder, ?_⟩
  intro c₂ C₄ M hc₂ hC₄ hM hlo hhi
  by_cases hM0 : M = 0
  · subst hM0
    simpa using hS1_nn
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have hcube : (c₂ * M) ^ 3 ≤ S2 ^ 3 := pow_le_pow_left₀ (by positivity) hlo 3
    have hchain : (c₂ ^ 3 * M ^ 3) ≤ S1 ^ 2 * (C₄ * M) := by
      calc
        c₂ ^ 3 * M ^ 3 = (c₂ * M) ^ 3 := by ring
        _ ≤ S2 ^ 3 := hcube
        _ ≤ S1 ^ 2 * S4 := hholder
        _ ≤ S1 ^ 2 * (C₄ * M) := mul_le_mul_of_nonneg_left hhi (sq_nonneg S1)
    have hsq_le : (c₂ ^ 3 / C₄) * M ^ 2 ≤ S1 ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC₄]
      have hmulM : (c₂ ^ 3 * M ^ 2) * M ≤ (S1 ^ 2 * C₄) * M := by
        calc
          (c₂ ^ 3 * M ^ 2) * M = c₂ ^ 3 * M ^ 3 := by ring
          _ ≤ S1 ^ 2 * (C₄ * M) := hchain
          _ = (S1 ^ 2 * C₄) * M := by ring
      exact le_of_mul_le_mul_right hmulM hM_pos
    calc
      Real.sqrt (c₂ ^ 3 / C₄) * M
          = Real.sqrt ((c₂ ^ 3 / C₄) * M ^ 2) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM]
      _ ≤ Real.sqrt (S1 ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = S1 := Real.sqrt_sq hS1_nn

end ShiftedCutoffFord
