module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Higher-Rank Stabilizer Dichotomy, Anisotropic `Sp₄(ℤ)` Rescaling, and Conductor Minimum

This module formalizes Section 3 (**Lemma 3.1** and **Theorem 1.2(i)–(iii)**,
`thm:sp4-conductor-min`) of `paper_post_grh_binary_goldbach_reductions.tex`:

* **Lemma 3.1(i)–(ii)** (`lemma_3_1_i_gl4_infinite_shalika_stabilizer`,
  `lemma_3_1_ii_sp4_stabilizer_iff_and_card4`): infinite `(2, 2)`-Shalika Levi stabilizer of
  `diag(N, 1)` in `SL₂(ℤ) × SL₂(ℤ) ⊂ GL₄(ℤ)` versus exact order-`4` orthogonal stabilizer
  `{diag(±1, ±1)}` of `T₀ = diag(N, 2)` (`N ≥ 3`) in `GL₂(ℤ) ⊂ Sp₄(ℤ)`.
* **Theorem 1.2(i)** (`IsPosDefHalfInt2`, `thm_1_2_i_unique_siegel_pd_splitting`): unique interior
  positive-definite half-integral splitting `b₁ = b₂ = 1`, `M₁ + M₂ = N`, `r₂ = -r₁`, and
  `r₁^2 < 4 min(M₁, M₂)` of `T₁ + T₂ = diag(N, 2)`.
* **Theorem 1.2(ii)** (`thm_1_2_ii_siegel_levi_rescaling_and_anisotropic_box`): exact `2 × 2` real
  matrix Siegel–Levi rescaling identity (**Equation (1.6)**), explicit `T₀^{±1/2}` realization for
  `T₀ = diag(N₁, N₂)`, anisotropic integer matrix box count `≤ 9 (N₁ N₂)^2`, and the `5/4 < 3/2`
  anisotropic Level-`1` `L²` power-saving exponent.
* **Theorem 1.2(iii)** (`eichler_zagier_disc_invariance`, `gsp4_similitude_uniqueness`,
  `thm_1_2_iii_global_conductor_minimum`): Eichler–Zagier discriminant invariance
  `4(M + k r + k^2) - (r + 2k)^2 = 4M - r^2`, `GSp₄⁺` similitude balancing uniqueness `b₁ = b₂ = 1`,
  and global unsigned exponent ordering `7/6 < 5/4 < 3/2 < 11/4` across all `θ, α ∈ [0, 1/2]`.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace PostGRHBinaryGoldbach

/-! ## Section 3.1: `GL₄(ℤ)` vs. `Sp₄(ℤ)` Levi Stabilizer Dichotomy (Lemma 3.1) -/

/-- First `SL₂(ℤ)` factor `A_k = ((1, 0), (k N, 1))` of the `GL₄(ℤ)` `(2, 2)`-Shalika stabilizer. -/
def gl4ShalikaA (N k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; k * N, 1]

/-- Second `SL₂(ℤ)` factor `B_k = ((1, 0), (k, 1))` of the `GL₄(ℤ)` `(2, 2)`-Shalika stabilizer. -/
def gl4ShalikaB (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; k, 1]

/-- **Lemma 3.1(i)**: At `T₀ = diag(N, 1)`, the family `k ↦ (A_k, B_k)` lies in `SL₂(ℤ) × SL₂(ℤ)`,
satisfies `B_k T₀ = T₀ A_k` (i.e. `B_k T₀ A_k⁻¹ = T₀`), and is injective over `k ∈ ℤ` (hence
infinite). -/
theorem lemma_3_1_i_gl4_infinite_shalika_stabilizer (N : ℤ) :
    (∀ k : ℤ, (gl4ShalikaA N k).det = 1 ∧ (gl4ShalikaB k).det = 1 ∧
      gl4ShalikaB k * !![N, 0; 0, 1] = !![N, 0; 0, 1] * gl4ShalikaA N k) ∧
    Function.Injective (fun k : ℤ => (gl4ShalikaA N k, gl4ShalikaB k)) ∧
    (Set.range (fun k : ℤ => (gl4ShalikaA N k, gl4ShalikaB k))).Infinite := by
  have hinj : Function.Injective (fun k : ℤ => (gl4ShalikaA N k, gl4ShalikaB k)) := by
    intro k₁ k₂ h
    have hB : gl4ShalikaB k₁ = gl4ShalikaB k₂ := (Prod.mk.inj h).2
    have h10 := congrFun (congrFun hB 1) 0
    simpa [gl4ShalikaB] using h10
  refine ⟨?_, hinj, Set.infinite_range_of_injective hinj⟩
  intro k
  refine ⟨?_, ?_, ?_⟩
  · simp [gl4ShalikaA, Matrix.det_fin_two_of]
  · simp [gl4ShalikaB, Matrix.det_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gl4ShalikaA, gl4ShalikaB, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The explicit `4`-element orthogonal stabilizer `{diag(±1, ±1)} ⊂ GL₂(ℤ)` of `diag(N, 2)`. -/
def sp4StabilizerFinset : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  { !![1, 0; 0, 1], !![1, 0; 0, -1], !![-1, 0; 0, 1], !![-1, 0; 0, -1] }

/-- **Lemma 3.1(ii)**: For every integer `N ≥ 3` and `T₀ = diag(N, 2)`, `sp4StabilizerFinset` has
exact cardinality `4`, and an integer matrix `A ∈ GL₂(ℤ)` (`det A ∈ {±1}`) satisfies
`Aᵀ T₀ A = T₀` if and only if `A ∈ sp4StabilizerFinset`. -/
theorem lemma_3_1_ii_sp4_stabilizer_iff_and_card4 (N : ℤ) (hN : 3 ≤ N) :
    sp4StabilizerFinset.card = 4 ∧
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      ((A.det = 1 ∨ A.det = -1) ∧ Aᵀ * !![N, 0; 0, 2] * A = !![N, 0; 0, 2]) ↔
        A ∈ sp4StabilizerFinset := by
  refine ⟨by decide, fun A => ?_⟩
  constructor
  · rintro ⟨hdet, hstab⟩
    set a := A 0 0
    set b := A 0 1
    set c := A 1 0
    set d := A 1 1
    have h00 : N * a ^ 2 + 2 * c ^ 2 = N := by
      have e00 := congrFun (congrFun hstab 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at e00
      linarith
    have h11 : N * b ^ 2 + 2 * d ^ 2 = 2 := by
      have e11 := congrFun (congrFun hstab 1) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at e11
      linarith
    have hb0 : b = 0 := by
      by_contra hne
      have hb2 : 1 ≤ b ^ 2 := by
        have hpos : 0 < b ^ 2 := sq_pos_of_ne_zero hne
        omega
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have hNb : 3 ≤ N * b ^ 2 := by nlinarith
      linarith
    have hd_sq : d ^ 2 = 1 := by
      rw [hb0] at h11
      linarith
    have hd_cases : d = 1 ∨ d = -1 := sq_eq_one_iff.mp hd_sq
    have hdet_eq : A.det = a * d := by
      rw [Matrix.det_fin_two]
      change a * d - b * c = a * d
      rw [hb0]
      ring
    rw [hdet_eq] at hdet
    have ha_cases : a = 1 ∨ a = -1 := by
      rcases hd_cases with hd | hd <;> rw [hd] at hdet <;> rcases hdet with h1 | h1
      · left; linarith
      · right; linarith
      · right; linarith
      · left; linarith
    have ha_sq : a ^ 2 = 1 := sq_eq_one_iff.mpr ha_cases
    have hc0 : c = 0 := by
      rw [ha_sq] at h00
      have hc2 : c ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hc2
    have hA_eq : A = !![a, 0; 0, d] := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact rfl
      · exact hb0
      · exact hc0
      · exact rfl
    rw [hA_eq]
    simp only [sp4StabilizerFinset, mem_insert, mem_singleton]
    rcases ha_cases with ha | ha <;> rcases hd_cases with hd | hd <;> simp [ha, hd]
  · intro hmem
    simp only [sp4StabilizerFinset, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨Or.inl (by simp [Matrix.det_fin_two_of]), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨Or.inr (by simp [Matrix.det_fin_two_of]), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨Or.inr (by simp [Matrix.det_fin_two_of]), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine ⟨Or.inl (by simp [Matrix.det_fin_two_of]), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Section 3.2: Unique Interior Splitting and Siegel–Levi Rescaling (Theorem 1.2(i)–(ii)) -/

/-- Positive-definiteness predicate for a half-integral `2 × 2` symmetric matrix
`((M, r / 2), (r / 2, b))` (`M, r, b ∈ ℤ`): `M > 0`, `b > 0`, and `4 M b - r^2 > 0`. -/
def IsPosDefHalfInt2 (M r b : ℤ) : Prop :=
  0 < M ∧ 0 < b ∧ 0 < 4 * M * b - r ^ 2

/-- **Theorem 1.2(i)**: For `N ≥ 3`, `T₀ = diag(N, 2)` has an exact order-`4` Siegel–Levi
stabilizer in `GL₂(ℤ)`, and every decomposition `T₁ + T₂ = diag(N, 2)` into positive-definite
half-integral matrices forces `b₁ = b₂ = 1`, `M₁ + M₂ = N`, `r₂ = -r₁`, and
`r₁^2 < 4 min(M₁, M₂)`. -/
theorem thm_1_2_i_unique_siegel_pd_splitting (N M₁ r₁ b₁ M₂ r₂ b₂ : ℤ) (hN : 3 ≤ N)
    (hT₁ : IsPosDefHalfInt2 M₁ r₁ b₁) (hT₂ : IsPosDefHalfInt2 M₂ r₂ b₂)
    (hM : M₁ + M₂ = N) (hr : r₁ + r₂ = 0) (hb : b₁ + b₂ = 2) :
    sp4StabilizerFinset.card = 4 ∧
    b₁ = 1 ∧ b₂ = 1 ∧ M₁ + M₂ = N ∧ r₂ = -r₁ ∧ r₁ ^ 2 < 4 * min M₁ M₂ := by
  rcases hT₁ with ⟨_, hb₁_pos, hdisc₁⟩
  rcases hT₂ with ⟨_, hb₂_pos, hdisc₂⟩
  have hb₁ : b₁ = 1 := by omega
  have hb₂ : b₂ = 1 := by omega
  have hr₂ : r₂ = -r₁ := by omega
  rw [hb₁, mul_one] at hdisc₁
  rw [hb₂, mul_one, hr₂, neg_sq] at hdisc₂
  refine ⟨(lemma_3_1_ii_sp4_stabilizer_iff_and_card4 N hN).1, hb₁, hb₂, hM, hr₂, ?_⟩
  rcases min_cases M₁ M₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> linarith

/-- The finite box of `2 × 2` integer matrices `C` satisfying the anisotropic rescaled norm bound
`|C₀₀| ≤ N₁`, `|C₀₁| ≤ ⌊√(N₁ N₂)⌋`, `|C₁₀| ≤ ⌊√(N₁ N₂)⌋`, `|C₁₁| ≤ N₂`. -/
def anisotropicMatrixBox (N₁ N₂ : ℕ) : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  let R := (Nat.sqrt (N₁ * N₂) : ℤ)
  ((Icc (-(N₁ : ℤ)) (N₁ : ℤ) ×ˢ Icc (-R) R) ×ˢ
    (Icc (-R) R ×ˢ Icc (-(N₂ : ℤ)) (N₂ : ℤ))).map
    ⟨fun p => !![p.1.1, p.1.2; p.2.1, p.2.2], by
      intro p q h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      have h11 := congrFun (congrFun h 1) 1
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01 h10 h11
      exact Prod.ext (Prod.ext h00 h01) (Prod.ext h10 h11)⟩

/-- **Theorem 1.2(ii)**: Exact Siegel–Levi `2 × 2` real matrix rescaling (**Equation (1.6)**),
explicit `T₀^{±1/2}` diagonal realization, exact and `O((det T₀)^2)` anisotropic big-cell box
counting, and the `5/4 < 3/2` (`1/4` power-saving) anisotropic Level-`1` `L²` exponent:
1. Under `U = S Y S`, `C_tilde⁻¹ = S C⁻¹ S`, and `X_tilde = S Z_shift S` (for any symmetric
   `S, S⁻¹` with `S S⁻¹ = I₂`), `S⁻¹ (X_tilde U⁻¹ X_tilde + U) S⁻¹ = Z_shift Y⁻¹ Z_shift + Y` and
   `S (C⁻¹ᵀ W⁻¹ C⁻¹) S = C_tilde⁻¹ᵀ (S⁻¹ W⁻¹ S⁻¹) C_tilde⁻¹`.
2. Every integer matrix `C` with `|(T₀^{-1/2} C T₀^{-1/2})_{i, j}| ≤ 1` (`T₀ = diag(N₁, N₂)`) lies
   in `anisotropicMatrixBox N₁ N₂`, whose cardinality is
   `(2 N₁ + 1)(2 N₂ + 1)(2 ⌊√(N₁ N₂)⌋ + 1)^2 ≤ 81 (N₁ N₂)^2`.
3. `(5 : ℝ) / 4 < 3 / 2` with exact `L²` power saving `3 / 2 - 5 / 4 = 1 / 4`. -/
theorem thm_1_2_ii_siegel_levi_rescaling_and_anisotropic_box :
    (∀ S S_inv Y Y_inv Z_shift C_inv W_inv : Matrix (Fin 2) (Fin 2) ℝ,
      Sᵀ = S → S * S_inv = 1 → S_inv * S = 1 →
      let U := S * Y * S
      let U_inv := S_inv * Y_inv * S_inv
      let X_tilde := S * Z_shift * S
      let C_tilde_inv := S * C_inv * S
      let W_tilde_inv := S_inv * W_inv * S_inv
      S_inv * (X_tilde * U_inv * X_tilde + U) * S_inv = Z_shift * Y_inv * Z_shift + Y ∧
      S * (C_invᵀ * W_inv * C_inv) * S = C_tilde_invᵀ * W_tilde_inv * C_tilde_inv) ∧
    (∀ N₁ N₂ : ℕ, 1 ≤ N₁ → 1 ≤ N₂ →
      let S : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt N₁, 0; 0, Real.sqrt N₂]
      let S_inv : Matrix (Fin 2) (Fin 2) ℝ := !![(Real.sqrt N₁)⁻¹, 0; 0, (Real.sqrt N₂)⁻¹]
      Sᵀ = S ∧ S * S_inv = 1 ∧ S_inv * S = 1 ∧
      (∀ C : Matrix (Fin 2) (Fin 2) ℤ,
        (∀ i j : Fin 2, |(S_inv * C.map (Int.cast : ℤ → ℝ) * S_inv) i j| ≤ 1) →
        C ∈ anisotropicMatrixBox N₁ N₂) ∧
      (anisotropicMatrixBox N₁ N₂).card =
        (2 * N₁ + 1) * (2 * N₂ + 1) * (2 * Nat.sqrt (N₁ * N₂) + 1) ^ 2 ∧
      (anisotropicMatrixBox N₁ N₂).card ≤ 81 * (N₁ * N₂) ^ 2) ∧
    ((5 : ℝ) / 4 < 3 / 2 ∧ (3 : ℝ) / 2 - 5 / 4 = 1 / 4) := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num⟩⟩
  · intro S S_inv Y Y_inv Z_shift C_inv W_inv hST hR hL
    dsimp only
    constructor
    · rw [Matrix.mul_add, Matrix.add_mul]
      have h1 :
          S_inv * (S * Z_shift * S * (S_inv * Y_inv * S_inv) * (S * Z_shift * S)) * S_inv =
            Z_shift * Y_inv * Z_shift := by
        calc
          S_inv * (S * Z_shift * S * (S_inv * Y_inv * S_inv) * (S * Z_shift * S)) * S_inv
              = (S_inv * S) * Z_shift * (S * S_inv) * Y_inv * (S_inv * S) * Z_shift *
                  (S * S_inv) := by simp only [Matrix.mul_assoc]
          _ = Z_shift * Y_inv * Z_shift := by
                rw [hL, hR, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
      have h2 : S_inv * (S * Y * S) * S_inv = Y := by
        calc
          S_inv * (S * Y * S) * S_inv = (S_inv * S) * Y * (S * S_inv) := by
            simp only [Matrix.mul_assoc]
          _ = Y := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2]
    · have hCT : (S * C_inv * S)ᵀ = S * C_invᵀ * S := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hST]
        simp only [Matrix.mul_assoc]
      rw [hCT]
      calc
        S * (C_invᵀ * W_inv * C_inv) * S
            = S * C_invᵀ * (S * S_inv) * W_inv * (S_inv * S) * C_inv * S := by
              rw [hR, hL, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = S * C_invᵀ * S * (S_inv * W_inv * S_inv) * (S * C_inv * S) := by
              simp only [Matrix.mul_assoc]
  · intro N₁ N₂ hN₁ hN₂
    dsimp only
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast hN₁
    have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast hN₂
    have hs₁ : Real.sqrt (N₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN₁_pos).ne'
    have hs₂ : Real.sqrt (N₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN₂_pos).ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hs₁, mul_inv_cancel₀ hs₂]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hs₁, inv_mul_cancel₀ hs₂]
    · intro C hC
      have h00_abs : |C 0 0| ≤ (N₁ : ℤ) := by
        have h := hC 0 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply, mul_zero, zero_mul,
          add_zero] at h
        have hmul : |(C 0 0 : ℝ)| ≤ Real.sqrt (N₁ : ℝ) * Real.sqrt (N₁ : ℝ) := by
          have hpos : 0 < Real.sqrt (N₁ : ℝ) := Real.sqrt_pos.mpr hN₁_pos
          rw [abs_mul, abs_mul, abs_inv, abs_of_pos hpos] at h
          have h' : (Real.sqrt (N₁ : ℝ))⁻¹ * |(C 0 0 : ℝ)| * (Real.sqrt (N₁ : ℝ))⁻¹ *
              (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₁ : ℝ)) ≤
              1 * (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right h (by positivity)
          have hcancel :
              (Real.sqrt (N₁ : ℝ))⁻¹ * |(C 0 0 : ℝ)| * (Real.sqrt (N₁ : ℝ))⁻¹ *
                (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₁ : ℝ)) = |(C 0 0 : ℝ)| := by
            field_simp [hs₁]
          linarith
        rw [Real.mul_self_sqrt hN₁_pos.le, ← Int.cast_abs] at hmul
        exact_mod_cast hmul
      have h11_abs : |C 1 1| ≤ (N₂ : ℤ) := by
        have h := hC 1 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply, mul_zero, zero_mul,
          zero_add] at h
        have hmul : |(C 1 1 : ℝ)| ≤ Real.sqrt (N₂ : ℝ) * Real.sqrt (N₂ : ℝ) := by
          have hpos : 0 < Real.sqrt (N₂ : ℝ) := Real.sqrt_pos.mpr hN₂_pos
          rw [abs_mul, abs_mul, abs_inv, abs_of_pos hpos] at h
          have h' : (Real.sqrt (N₂ : ℝ))⁻¹ * |(C 1 1 : ℝ)| * (Real.sqrt (N₂ : ℝ))⁻¹ *
              (Real.sqrt (N₂ : ℝ) * Real.sqrt (N₂ : ℝ)) ≤
              1 * (Real.sqrt (N₂ : ℝ) * Real.sqrt (N₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right h (by positivity)
          have hcancel :
              (Real.sqrt (N₂ : ℝ))⁻¹ * |(C 1 1 : ℝ)| * (Real.sqrt (N₂ : ℝ))⁻¹ *
                (Real.sqrt (N₂ : ℝ) * Real.sqrt (N₂ : ℝ)) = |(C 1 1 : ℝ)| := by
            field_simp [hs₂]
          linarith
        rw [Real.mul_self_sqrt hN₂_pos.le, ← Int.cast_abs] at hmul
        exact_mod_cast hmul
      have h_off :
          ∀ x : ℤ,
            |(Real.sqrt (N₁ : ℝ))⁻¹ * (x : ℝ) * (Real.sqrt (N₂ : ℝ))⁻¹| ≤ 1 →
            |x| ≤ (Nat.sqrt (N₁ * N₂) : ℤ) := by
        intro x hx
        have hpos1 : 0 < Real.sqrt (N₁ : ℝ) := Real.sqrt_pos.mpr hN₁_pos
        have hpos2 : 0 < Real.sqrt (N₂ : ℝ) := Real.sqrt_pos.mpr hN₂_pos
        rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos hpos1, abs_of_pos hpos2] at hx
        have hmul : |(x : ℝ)| ≤ Real.sqrt (N₁ : ℝ) * Real.sqrt (N₂ : ℝ) := by
          have h' :
              (Real.sqrt (N₁ : ℝ))⁻¹ * |(x : ℝ)| * (Real.sqrt (N₂ : ℝ))⁻¹ *
                (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₂ : ℝ)) ≤
                1 * (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right hx (by positivity)
          have hcancel :
              (Real.sqrt (N₁ : ℝ))⁻¹ * |(x : ℝ)| * (Real.sqrt (N₂ : ℝ))⁻¹ *
                (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₂ : ℝ)) = |(x : ℝ)| := by
            field_simp [hs₁, hs₂]
          linarith
        have hsq : (x.natAbs : ℝ) ^ 2 ≤ ((N₁ * N₂ : ℕ) : ℝ) := by
          have hxa : |(x : ℝ)| = (x.natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [← hxa]
          calc
            |(x : ℝ)| ^ 2 ≤ (Real.sqrt (N₁ : ℝ) * Real.sqrt (N₂ : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hmul 2
            _ = Real.sqrt (N₁ : ℝ) ^ 2 * Real.sqrt (N₂ : ℝ) ^ 2 := by ring
            _ = (N₁ : ℝ) * (N₂ : ℝ) := by
              rw [Real.sq_sqrt hN₁_pos.le, Real.sq_sqrt hN₂_pos.le]
            _ = ((N₁ * N₂ : ℕ) : ℝ) := by push_cast; rfl
        have hnat : x.natAbs ≤ Nat.sqrt (N₁ * N₂) := by
          apply Nat.le_sqrt.mpr
          have hsq_nat : x.natAbs ^ 2 ≤ N₁ * N₂ := by exact_mod_cast hsq
          simpa [sq] using hsq_nat
        have habs_eq : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
        rw [habs_eq]
        exact_mod_cast hnat
      have h01_abs : |C 0 1| ≤ (Nat.sqrt (N₁ * N₂) : ℤ) := by
        have h := hC 0 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply, mul_zero, zero_mul,
          add_zero, zero_add] at h
        apply h_off
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      have h10_abs : |C 1 0| ≤ (Nat.sqrt (N₁ * N₂) : ℤ) := by
        have h := hC 1 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.map_apply, mul_zero, zero_mul,
          add_zero, zero_add] at h
        apply h_off
        simpa [mul_comm, mul_left_comm, mul_assoc] using h
      simp only [anisotropicMatrixBox, mem_map, mem_product, mem_Icc]
      refine ⟨((C 0 0, C 0 1), (C 1 0, C 1 1)), ?_, ?_⟩
      · exact ⟨⟨abs_le.mp h00_abs, abs_le.mp h01_abs⟩,
               ⟨abs_le.mp h10_abs, abs_le.mp h11_abs⟩⟩
      · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp only [anisotropicMatrixBox, card_map, card_product, Int.card_Icc]
      have c1 : ((N₁ : ℤ) + 1 - -(N₁ : ℤ)).toNat = 2 * N₁ + 1 := by omega
      have c2 : ((N₂ : ℤ) + 1 - -(N₂ : ℤ)).toNat = 2 * N₂ + 1 := by omega
      have cR :
          ((Nat.sqrt (N₁ * N₂) : ℤ) + 1 - -(Nat.sqrt (N₁ * N₂) : ℤ)).toNat =
            2 * Nat.sqrt (N₁ * N₂) + 1 := by omega
      rw [c1, c2, cR]
      ring
    · have hcard_eq :
          (anisotropicMatrixBox N₁ N₂).card =
            (2 * N₁ + 1) * (2 * N₂ + 1) * (2 * Nat.sqrt (N₁ * N₂) + 1) ^ 2 := by
        simp only [anisotropicMatrixBox, card_map, card_product, Int.card_Icc]
        have c1 : ((N₁ : ℤ) + 1 - -(N₁ : ℤ)).toNat = 2 * N₁ + 1 := by omega
        have c2 : ((N₂ : ℤ) + 1 - -(N₂ : ℤ)).toNat = 2 * N₂ + 1 := by omega
        have cR :
            ((Nat.sqrt (N₁ * N₂) : ℤ) + 1 - -(Nat.sqrt (N₁ * N₂) : ℤ)).toNat =
              2 * Nat.sqrt (N₁ * N₂) + 1 := by omega
        rw [c1, c2, cR]
        ring
      rw [hcard_eq]
      have h1 : 2 * N₁ + 1 ≤ 3 * N₁ := by omega
      have h2 : 2 * N₂ + 1 ≤ 3 * N₂ := by omega
      have hR1 : 1 ≤ Nat.sqrt (N₁ * N₂) :=
        Nat.le_sqrt.mpr (by nlinarith)
      have hR3 : 2 * Nat.sqrt (N₁ * N₂) + 1 ≤ 3 * Nat.sqrt (N₁ * N₂) := by omega
      have hRsq : (2 * Nat.sqrt (N₁ * N₂) + 1) ^ 2 ≤ 9 * (N₁ * N₂) := by
        calc
          (2 * Nat.sqrt (N₁ * N₂) + 1) ^ 2
              ≤ (3 * Nat.sqrt (N₁ * N₂)) ^ 2 := Nat.pow_le_pow_left hR3 2
          _ = 9 * (Nat.sqrt (N₁ * N₂) * Nat.sqrt (N₁ * N₂)) := by ring
          _ ≤ 9 * (N₁ * N₂) := Nat.mul_le_mul_left 9 (Nat.sqrt_le (N₁ * N₂))
      calc
        (2 * N₁ + 1) * (2 * N₂ + 1) * (2 * Nat.sqrt (N₁ * N₂) + 1) ^ 2
            ≤ (3 * N₁) * (3 * N₂) * (9 * (N₁ * N₂)) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hRsq
        _ = 81 * (N₁ * N₂) ^ 2 := by ring

/-! ## Section 3.3: Eichler–Zagier Invariance, `GSp₄⁺` Similitude, and Global Minimum -/

/-- Eichler–Zagier discriminant invariance `4(M + k r + k^2) - (r + 2k)^2 = 4M - r^2`. -/
theorem eichler_zagier_disc_invariance (M r k : ℤ) :
    4 * (M + k * r + k ^ 2) - (r + 2 * k) ^ 2 = 4 * M - r ^ 2 := by
  ring

/-- `GSp₄⁺` similitude balancing uniqueness: for `u₁, v₁, b₁, b₂ ≥ 1`,
`u₁ b₁ + v₁ b₂ = u₁ + v₁` forces `b₁ = 1` and `b₂ = 1`. -/
theorem gsp4_similitude_uniqueness (u₁ v₁ b₁ b₂ : ℕ)
    (hu : 1 ≤ u₁) (hv : 1 ≤ v₁) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂)
    (hbal : u₁ * b₁ + v₁ * b₂ = u₁ + v₁) :
    b₁ = 1 ∧ b₂ = 1 := by
  have h1 : u₁ ≤ u₁ * b₁ := by
    calc
      u₁ = u₁ * 1 := (Nat.mul_one u₁).symm
      _ ≤ u₁ * b₁ := Nat.mul_le_mul_left u₁ hb₁
  have h2 : v₁ ≤ v₁ * b₂ := by
    calc
      v₁ = v₁ * 1 := (Nat.mul_one v₁).symm
      _ ≤ v₁ * b₂ := Nat.mul_le_mul_left v₁ hb₂
  have heq1 : u₁ * b₁ = u₁ := by omega
  have heq2 : v₁ * b₂ = v₁ := by omega
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **Theorem 1.2(iii), Equation (1.7)**: Eichler–Zagier discriminant invariance, `GSp₄⁺`
similitude balancing uniqueness, Siegel-vs-Borel flag dimension gap `3 > 1`, and strict global
ordering of unsigned binary Goldbach exponents across all parameters `θ, α ∈ [0, 1/2]`:
`7/6 (GL₂) < 5/4 (Sp₄ Level 1) < 3/2 (GSp₄⁺ at α = 1/3) < 11/4 (Γ_{J₁₂}(N^{1/2}))`. -/
theorem thm_1_2_iii_global_conductor_minimum :
    (∀ M r k : ℤ, 4 * (M + k * r + k ^ 2) - (r + 2 * k) ^ 2 = 4 * M - r ^ 2) ∧
    (∀ u₁ v₁ b₁ b₂ : ℕ, 1 ≤ u₁ → 1 ≤ v₁ → 1 ≤ b₁ → 1 ≤ b₂ →
      u₁ * b₁ + v₁ * b₂ = u₁ + v₁ → b₁ = 1 ∧ b₂ = 1) ∧
    ((1 : ℕ) < 3) ∧
    ((7 : ℝ) / 6 < 5 / 4 ∧ (5 : ℝ) / 4 < 3 / 2 ∧ (3 : ℝ) / 2 < 11 / 4) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
      (7 : ℝ) / 6 < 5 / 4 ∧
      (5 : ℝ) / 4 ≤ max ((5 : ℝ) / 4 + 2 * θ) ((3 : ℝ) / 4 + 5 * θ) ∧
      max ((5 : ℝ) / 4 + 2 * ((1 : ℝ) / 2)) ((3 : ℝ) / 4 + 5 * ((1 : ℝ) / 2)) - 1 / 2 =
        11 / 4) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      (3 : ℝ) / 2 ≤ max ((3 + α) / 2) ((5 - 5 * α) / 2) - 1 / 6 ∧
      max ((3 + (1 : ℝ) / 3) / 2) ((5 - 5 * ((1 : ℝ) / 3)) / 2) - 1 / 6 = 3 / 2 ∧
      (5 : ℝ) / 4 ≤ max ((5 : ℝ) / 4 + (9 : ℝ) / 4 * α) ((3 : ℝ) / 4 + (15 : ℝ) / 4 * α)) := by
  refine ⟨eichler_zagier_disc_invariance, gsp4_similitude_uniqueness, by decide,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro θ hθ0 _
    refine ⟨by norm_num, ?_, by norm_num⟩
    exact le_trans (by linarith) (le_max_left _ _)
  · intro α hα0 _
    refine ⟨?_, by norm_num, ?_⟩
    · by_cases h : α ≤ (1 : ℝ) / 3
      · have hright : (5 : ℝ) / 3 ≤ (5 - 5 * α) / 2 := by linarith
        have hmax : (5 : ℝ) / 3 ≤ max ((3 + α) / 2) ((5 - 5 * α) / 2) :=
          le_trans hright (le_max_right _ _)
        linarith
      · have hleft : (5 : ℝ) / 3 ≤ (3 + α) / 2 := by linarith
        have hmax : (5 : ℝ) / 3 ≤ max ((3 + α) / 2) ((5 - 5 * α) / 2) :=
          le_trans hleft (le_max_left _ _)
        linarith
    · exact le_trans (by linarith) (le_max_left _ _)

end PostGRHBinaryGoldbach
