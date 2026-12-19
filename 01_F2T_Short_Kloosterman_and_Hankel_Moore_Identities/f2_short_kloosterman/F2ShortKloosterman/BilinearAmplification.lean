module

public import F2ShortKloosterman.ReciprocalEnergies
public import F2ShortKloosterman.GaloisMoore
public import Mathlib.Analysis.MeanInequalities

/-!
# Three-Term Hölder Amplification on Ultrametric Boxes and Prime Type-II Power Saving

This module formalizes Section 4.1 (**Lemma 4.1**, `lem:single-box`) and Section 4.4
(**Theorem 1.4**, `thm:prime-typeII`) of
*Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the Quarter-Root Threshold and
Characteristic-2 Structural Identities*, together with the multi-box prime-bilinear bound
reused in Theorems 1.1 and 1.2(i):

* **Lemma 4.1** (`lemma_4_1_single_box_holder_bound`): Single-box prime-bilinear three-term
  Hölder bound on `Y = c + 𝒫_{< m_Y}` with complex weights `‖α(p)‖ ≤ 1`, `‖β(y)‖ ≤ 1`.
* Exact ultrametric box decomposition `ultrametricBox_partition` into `2^{L - m_Y}` disjoint
  sub-boxes of dimension `m_Y`, and the summed multi-box bound `multi_box_prime_bilinear_bound`.
* **Theorem 1.4** (`thm_1_4_prime_typeII_power_saving`): Power-saving bound for `B_II(M; a; k)`
  across `1 ≤ k ≤ ⌊(2m - 1) / 5⌋` in both regimes (`m / 3 ≤ k` and `1 ≤ k < m / 3`), together
  with the endpoint bound `O(m^{-1/4} 2^{(29/30) m})` at `k = ⌊(2m - 1) / 5⌋`.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-! ## Cauchy–Schwarz, Fiber Moments, and Character Orthogonality on `𝒜 / (M)` -/

theorem psi_finset_sum {ι : Type*} (S : Finset ι) (M : F2Poly) (g : ι → F2Poly) :
    psi M (∑ i ∈ S, g i) = ∏ i ∈ S, psi M (g i) := by
  classical
  refine Finset.induction_on S (by simp [psi_zero]) fun a S hna ih => ?_
  rw [Finset.sum_insert hna, Finset.prod_insert hna, psi_add, ih]

/-- Cauchy–Schwarz reduction from a `ℂ`-weighted bilinear sum to a real pair sum on `Y'' ×ˢ Y''`. -/
private theorem bilinear_cs_to_real_pairs (M a : F2Poly) (𝒬 Y'' : Finset F2Poly)
    (α β : F2Poly → ℂ)
    (hα : ∀ p ∈ 𝒬, ‖α p‖ ≤ 1) (hβ : ∀ y ∈ Y'', ‖β y‖ ≤ 1) :
    ‖∑ p ∈ 𝒬, α p * ∑ y ∈ Y'', β y * psiC M (a * modInv p M * modInv y M)‖ ^ 2 ≤
      (𝒬.card : ℝ) *
        ∑ y ∈ Y'' ×ˢ Y'',
          |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| := by
  let Z : F2Poly → ℂ := fun p => ∑ y ∈ Y'', β y * psiC M (a * modInv p M * modInv y M)
  -- First apply triangle inequality + finite `L¹–L²` Cauchy–Schwarz over `p ∈ 𝒬`:
  have htri : ‖∑ p ∈ 𝒬, α p * Z p‖ ≤ ∑ p ∈ 𝒬, ‖Z p‖ := by
    calc ‖∑ p ∈ 𝒬, α p * Z p‖ ≤ ∑ p ∈ 𝒬, ‖α p * Z p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ 𝒬, ‖Z p‖ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul]
          calc ‖α p‖ * ‖Z p‖ ≤ 1 * ‖Z p‖ :=
                mul_le_mul_of_nonneg_right (hα p hp) (norm_nonneg _)
            _ = ‖Z p‖ := one_mul _
  have hcs_p : (∑ p ∈ 𝒬, ‖Z p‖) ^ 2 ≤ (𝒬.card : ℝ) * ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow 𝒬 (fun p => ‖Z p‖) (by norm_num : (1 : ℝ) ≤ 2)
    have hsimp_norm : ∀ p : F2Poly, |‖Z p‖| = ‖Z p‖ := fun p => abs_of_nonneg (norm_nonneg _)
    simp_rw [hsimp_norm, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] at h
    exact h
  have hstep1 : ‖∑ p ∈ 𝒬, α p * Z p‖ ^ 2 ≤ (𝒬.card : ℝ) * ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := by
    calc ‖∑ p ∈ 𝒬, α p * Z p‖ ^ 2 ≤ (∑ p ∈ 𝒬, ‖Z p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (𝒬.card : ℝ) * ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := hcs_p
  -- Express `∑_{p ∈ 𝒬} ‖Z p‖^2` in `ℂ` via `z * conj z` and interchange sums:
  have hcast_eq : (((∑ p ∈ 𝒬, ‖Z p‖ ^ 2 : ℝ)) : ℂ) =
      ∑ y ∈ Y'' ×ˢ Y'',
        β y.1 * starRingEnd ℂ (β y.2) *
          (((∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hzp : ∀ p ∈ 𝒬, ((‖Z p‖ ^ 2 : ℝ) : ℂ) =
        ∑ y₁ ∈ Y'', ∑ y₂ ∈ Y'',
          β y₁ * starRingEnd ℂ (β y₂) *
            ((psi M (a * (modInv y₁ M + modInv y₂ M) * modInv p M) : ℝ) : ℂ) := by
      intro p _
      have hnorm_c : ((‖Z p‖ ^ 2 : ℝ) : ℂ) = Z p * starRingEnd ℂ (Z p) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [hnorm_c]
      dsimp [Z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [map_mul, psiC_conj]
      dsimp [psiC]
      have halg_poly : a * modInv p M * modInv y₁ M + a * modInv p M * modInv y₂ M =
          a * (modInv y₁ M + modInv y₂ M) * modInv p M := by ring
      have hpsi_mul : psi M (a * modInv p M * modInv y₁ M) *
          psi M (a * modInv p M * modInv y₂ M) =
          psi M (a * (modInv y₁ M + modInv y₂ M) * modInv p M) := by
        rw [← psi_add, halg_poly]
      calc (β y₁ * ↑(psi M (a * modInv p M * modInv y₁ M))) *
            ((starRingEnd ℂ) (β y₂) * ↑(psi M (a * modInv p M * modInv y₂ M)))
          = β y₁ * (starRingEnd ℂ) (β y₂) *
              ↑(psi M (a * modInv p M * modInv y₁ M) *
                psi M (a * modInv p M * modInv y₂ M)) := by push_cast; ring
        _ = β y₁ * (starRingEnd ℂ) (β y₂) *
              ↑(psi M (a * (modInv y₁ M + modInv y₂ M) * modInv p M)) := by rw [hpsi_mul]
    rw [Finset.sum_congr rfl hzp, Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
  -- Take `‖·‖` on both sides of `hcast_eq`:
  have hnorm_lhs : ‖(((∑ p ∈ 𝒬, ‖Z p‖ ^ 2 : ℝ)) : ℂ)‖ = ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hsum_z_le : ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 ≤
      ∑ y ∈ Y'' ×ˢ Y'',
        |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| := by
    rw [← hnorm_lhs, hcast_eq]
    calc ‖∑ y ∈ Y'' ×ˢ Y'',
            β y.1 * starRingEnd ℂ (β y.2) *
              (((∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M) : ℝ)) : ℂ)‖
        ≤ ∑ y ∈ Y'' ×ˢ Y'',
            ‖β y.1 * starRingEnd ℂ (β y.2) *
              (((∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M) : ℝ)) : ℂ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ y ∈ Y'' ×ˢ Y'',
            |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| := by
            refine Finset.sum_le_sum fun y hy => ?_
            rw [Finset.mem_product] at hy
            rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
            have hb12 : ‖β y.1‖ * ‖β y.2‖ ≤ 1 := by
              calc ‖β y.1‖ * ‖β y.2‖ ≤ 1 * 1 :=
                    mul_le_mul (hβ y.1 hy.1) (hβ y.2 hy.2) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc ‖β y.1‖ * ‖β y.2‖ * |∑ p ∈ 𝒬, _|
                ≤ 1 * |∑ p ∈ 𝒬, _| := mul_le_mul_of_nonneg_right hb12 (abs_nonneg _)
              _ = |∑ p ∈ 𝒬, _| := one_mul _
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hsum_z_le (Nat.cast_nonneg _))

open Classical in
private noncomputable def nuFiber (M : F2Poly) (Y'' : Finset F2Poly)
    (lam : F2Poly) : Finset (F2Poly × F2Poly) :=
  (Y'' ×ˢ Y'').filter (fun y => (modInv y.1 M + modInv y.2 M) %ₘ M = lam)

open Classical in
private theorem nuFiber_moments_and_grouping {d_M : ℕ} {M : F2Poly}
    (hdM : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (a : F2Poly) (𝒬 Y'' : Finset F2Poly) :
    (∑ y ∈ Y'' ×ˢ Y'',
        |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| =
      ∑ lam ∈ polySpace d_M,
        ((nuFiber M Y'' lam).card : ℝ) * |∑ p ∈ 𝒬, psi M (a * lam * modInv p M)|) ∧
    (∑ lam ∈ polySpace d_M, (nuFiber M Y'' lam).card = Y''.card ^ 2) ∧
    (∑ lam ∈ polySpace d_M, (nuFiber M Y'' lam).card ^ 2 = modReciprocalEnergy M Y'' 4) := by
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hdM
  have hpart : Y'' ×ˢ Y'' = (polySpace d_M).biUnion (nuFiber M Y'') := by
    ext y
    simp only [Finset.mem_biUnion, nuFiber, Finset.mem_filter]
    constructor
    · intro hy
      exact ⟨(modInv y.1 M + modInv y.2 M) %ₘ M,
        hM_deg ▸ modByMonic_mem_polySpace hM1 _, hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩
      exact hy
  have hdisj : (polySpace d_M : Set F2Poly).PairwiseDisjoint (nuFiber M Y'') := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    simp only [nuFiber, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hconst : ∀ y ∈ nuFiber M Y'' lam,
        |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| =
        |∑ p ∈ 𝒬, psi M (a * lam * modInv p M)| := by
      intro y hy
      simp only [nuFiber, Finset.mem_filter] at hy
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      apply psi_congr
      have hdiv : M ∣ (modInv y.1 M + modInv y.2 M) + lam := by
        use (modInv y.1 M + modInv y.2 M) /ₘ M
        have hq := Polynomial.modByMonic_add_div (modInv y.1 M + modInv y.2 M) M
        rw [hy.2] at hq
        calc (modInv y.1 M + modInv y.2 M) + lam
            = (lam + M * ((modInv y.1 M + modInv y.2 M) /ₘ M)) + lam := by nth_rw 1 [← hq]
          _ = (lam + lam) + M * ((modInv y.1 M + modInv y.2 M) /ₘ M) := by ring
          _ = M * ((modInv y.1 M + modInv y.2 M) /ₘ M) := by rw [poly_add_self, zero_add]
      have halg : a * (modInv y.1 M + modInv y.2 M) * modInv p M + a * lam * modInv p M =
          ((modInv y.1 M + modInv y.2 M) + lam) * (a * modInv p M) := by ring
      rw [halg]
      exact dvd_mul_of_dvd_left hdiv _
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  · have hc := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_biUnion hdisj] at hc
    rw [sq, ← hc]
  · -- Bijection from `Σ lam, nuFiber lam ×ˢ nuFiber lam` onto quadruples in `modReciprocalEnergy`:
    have hsq_card : ∀ lam : F2Poly,
        (nuFiber M Y'' lam).card ^ 2 = (nuFiber M Y'' lam ×ˢ nuFiber M Y'' lam).card :=
      fun lam => by rw [Finset.card_product, sq]
    simp_rw [hsq_card, ← Finset.card_sigma]
    unfold modReciprocalEnergy
    refine Finset.card_bij
      (fun s _ => fun i : Fin 4 =>
        match i.val with
        | 0 => s.2.1.1
        | 1 => s.2.1.2
        | 2 => s.2.2.1
        | _ => s.2.2.2) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_product, nuFiber, Finset.mem_filter] at hs
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => by fin_cases i <;> simp [hs.2.1.1.1, hs.2.1.1.2, hs.2.2.1.1, hs.2.2.1.2], ?_⟩
      rw [Fin.sum_univ_four]
      rw [dvd_iff_modByMonic_eq_zero hM_mon.ne_zero]
      change (modInv s.2.1.1 M + modInv s.2.1.2 M + modInv s.2.2.1 M + modInv s.2.2.2 M) %ₘ M = 0
      have h4 : modInv s.2.1.1 M + modInv s.2.1.2 M + modInv s.2.2.1 M + modInv s.2.2.2 M =
          (modInv s.2.1.1 M + modInv s.2.1.2 M) + (modInv s.2.2.1 M + modInv s.2.2.2 M) := by ring
      rw [h4, add_modByMonic_eq hM_mon.ne_zero, hs.2.1.2, hs.2.2.2, poly_add_self]
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [Finset.mem_sigma, Finset.mem_product, nuFiber, Finset.mem_filter] at hs₁ hs₂
      have h0 : s₁.2.1.1 = s₂.2.1.1 := congrFun heq 0
      have h1 : s₁.2.1.2 = s₂.2.1.2 := congrFun heq 1
      have h2 : s₁.2.2.1 = s₂.2.2.1 := congrFun heq 2
      have h3 : s₁.2.2.2 = s₂.2.2.2 := congrFun heq 3
      have hp1 : s₁.2.1 = s₂.2.1 := Prod.ext h0 h1
      have hp2 : s₁.2.2 = s₂.2.2 := Prod.ext h2 h3
      have hlam : s₁.1 = s₂.1 := by rw [← hs₁.2.1.2, ← hs₂.2.1.2, hp1]
      rcases s₁ with ⟨l₁, q₁⟩
      rcases s₂ with ⟨l₂, q₂⟩
      dsimp only at hlam hp1 hp2
      subst hlam
      exact congrArg (Sigma.mk l₁) (Prod.ext hp1 hp2)
    · intro y hy
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      let lam := (modInv (y 0) M + modInv (y 1) M) %ₘ M
      refine ⟨⟨lam, ((y 0, y 1), (y 2, y 3))⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_product, nuFiber, Finset.mem_filter]
        have hlam_mem : lam ∈ polySpace d_M := hM_deg ▸ modByMonic_mem_polySpace hM1 _
        have hdvd0 := (dvd_iff_modByMonic_eq_zero hM_mon.ne_zero).mp hy.2
        rw [Fin.sum_univ_four] at hdvd0
        have h4 : modInv (y 0) M + modInv (y 1) M + modInv (y 2) M + modInv (y 3) M =
            (modInv (y 0) M + modInv (y 1) M) + (modInv (y 2) M + modInv (y 3) M) := by ring
        rw [h4, add_modByMonic_eq hM_mon.ne_zero] at hdvd0
        have h23 : (modInv (y 2) M + modInv (y 3) M) %ₘ M = lam :=
          ((poly_add_eq_zero_iff _ _).mp hdvd0).symm
        exact ⟨hlam_mem, ⟨⟨hy.1 0, hy.1 1⟩, rfl⟩, ⟨⟨hy.1 2, hy.1 3⟩, h23⟩⟩
      · funext i
        fin_cases i <;> rfl

open Classical in
/-- Exact `2 s₀`-th moment identity via character orthogonality (Equation (2.1)):
`∑_{λ ∈ 𝒫_{< d_M}} |∑_{p ∈ 𝒬} ψ_M(a λ p̄_M)|^{2 s₀} = 2^{d_M} · E_{+, 2 s₀}^{mod M}(𝒬̄)`. -/
private theorem char_orthogonality_moment_2s {d_M s₀ : ℕ} {M a : F2Poly}
    (hdM : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M) (𝒬 : Finset F2Poly) :
    ∑ lam ∈ polySpace d_M,
        |∑ p ∈ 𝒬, psi M (a * lam * modInv p M)| ^ (2 * s₀) =
      (2 : ℝ) ^ d_M * (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ) := by
  have heven_abs : ∀ lam : F2Poly,
      |∑ p ∈ 𝒬, psi M (a * lam * modInv p M)| ^ (2 * s₀) =
      (∑ p ∈ 𝒬, psi M (a * lam * modInv p M)) ^ (2 * s₀) := by
    intro lam
    rw [pow_mul, pow_mul, sq_abs]
  simp_rw [heven_abs]
  have hexpand_pow : ∀ lam : F2Poly,
      (∑ p ∈ 𝒬, psi M (a * lam * modInv p M)) ^ (2 * s₀) =
      ∑ z ∈ Fintype.piFinset (fun _ : Fin (2 * s₀) => 𝒬),
        psi M (a * lam * ∑ i : Fin (2 * s₀), modInv (z i) M) := by
    intro lam
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← psi_finset_sum, Finset.mul_sum]
  simp_rw [hexpand_pow]
  rw [Finset.sum_comm]
  have horth : ∀ z ∈ Fintype.piFinset (fun _ : Fin (2 * s₀) => 𝒬),
      ∑ lam ∈ polySpace d_M, psi M (a * lam * ∑ i : Fin (2 * s₀), modInv (z i) M) =
      if M ∣ ∑ i : Fin (2 * s₀), modInv (z i) M then (2 : ℝ) ^ d_M else 0 :=
    fun z _ => char_orthogonality hdM hM ha _
  rw [Finset.sum_congr rfl horth, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- Three-term finite Hölder inequality with weights `((s₀ - 1) / s₀, 1 / (2 s₀), 1 / (2 s₀))`. -/
private theorem three_term_holder_bound {ι : Type*} (S : Finset ι) {s₀ : ℕ} (hs₀ : 2 ≤ s₀)
    (ν F : ι → ℝ) (hν : ∀ i, 0 ≤ ν i) (hF : ∀ i, 0 ≤ F i) :
    ∑ i ∈ S, ν i * F i ≤
      (∑ i ∈ S, ν i) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
      (∑ i ∈ S, ν i ^ 2) ^ (1 / (2 * (s₀ : ℝ))) *
      (∑ i ∈ S, F i ^ (2 * s₀)) ^ (1 / (2 * (s₀ : ℝ))) := by
  have hs1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ s₀)
  have hs_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  -- Step 1: weighted Hölder with exponent `p = s₀`:
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg S hs1 ν F hν hF
  have hexp1 : 1 - (s₀ : ℝ)⁻¹ = ((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s₀), Nat.cast_one]
    field_simp [ne_of_gt hs_pos]
  rw [hexp1] at h1
  have hrpow_nat : ∀ i ∈ S, ν i * F i ^ (s₀ : ℝ) = ν i * (F i ^ s₀) := by
    intro i _
    rw [Real.rpow_natCast]
  rw [Finset.sum_congr rfl hrpow_nat] at h1
  -- Step 2: Cauchy–Schwarz on `∑ i ∈ S, ν i * (F i ^ s₀)`:
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq S ν (fun i => F i ^ s₀)
  have hF2s : ∀ i ∈ S, (F i ^ s₀) ^ 2 = F i ^ (2 * s₀) := by
    intro i _
    rw [← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hF2s] at hcs_sq
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, ν i * F i ^ s₀ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hν i) (pow_nonneg (hF i) _)
  have hrhs_nonneg : 0 ≤ (∑ i ∈ S, ν i ^ 2) * (∑ i ∈ S, F i ^ (2 * s₀)) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun i _ => pow_nonneg (hF i) _)
  have hcs_half : (∑ i ∈ S, ν i * F i ^ s₀) ≤
      ((∑ i ∈ S, ν i ^ 2) * (∑ i ∈ S, F i ^ (2 * s₀))) ^ (1 / 2 : ℝ) := by
    have hr := Real.rpow_le_rpow (sq_nonneg _) hcs_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_two, ← Real.rpow_mul hsum_nonneg,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hcs_s : (∑ i ∈ S, ν i * F i ^ s₀) ^ (s₀ : ℝ)⁻¹ ≤
      (∑ i ∈ S, ν i ^ 2) ^ (1 / (2 * (s₀ : ℝ))) *
      (∑ i ∈ S, F i ^ (2 * s₀)) ^ (1 / (2 * (s₀ : ℝ))) := by
    calc (∑ i ∈ S, ν i * F i ^ s₀) ^ (s₀ : ℝ)⁻¹
        ≤ (((∑ i ∈ S, ν i ^ 2) * (∑ i ∈ S, F i ^ (2 * s₀))) ^ (1 / 2 : ℝ)) ^ (s₀ : ℝ)⁻¹ :=
            Real.rpow_le_rpow hsum_nonneg hcs_half (by positivity)
      _ = ((∑ i ∈ S, ν i ^ 2) * (∑ i ∈ S, F i ^ (2 * s₀))) ^ (1 / (2 * (s₀ : ℝ))) := by
            rw [← Real.rpow_mul hrhs_nonneg]
            congr 1; field_simp [ne_of_gt hs_pos]
      _ = (∑ i ∈ S, ν i ^ 2) ^ (1 / (2 * (s₀ : ℝ))) *
            (∑ i ∈ S, F i ^ (2 * s₀)) ^ (1 / (2 * (s₀ : ℝ))) :=
            Real.mul_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun i _ => pow_nonneg (hF i) _)
  calc ∑ i ∈ S, ν i * F i
      ≤ (∑ i ∈ S, ν i) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
          (∑ i ∈ S, ν i * F i ^ s₀) ^ (s₀ : ℝ)⁻¹ := h1
    _ ≤ (∑ i ∈ S, ν i) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
          ((∑ i ∈ S, ν i ^ 2) ^ (1 / (2 * (s₀ : ℝ))) *
            (∑ i ∈ S, F i ^ (2 * s₀)) ^ (1 / (2 * (s₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left hcs_s
            (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hν i) _)
    _ = _ := by ring

/-! ## Proof of Lemma 4.1 (`lem:single-box`) -/

open Classical in
/-- **Lemma 4.1 (`lem:single-box`): Single-box prime-bilinear Hölder bound.**
For `M ∈ ℳ_{d_M}` (`d_M ≥ 6`), `gcd(a, M) = 1`, `k ≥ 1`, `s₀ ≥ 2`, `1 ≤ m_Y ≤ ⌊d_M / 3⌋`
with `(2 s₀ - 1) k < d_M`, `𝒬 ⊆ {p ∈ 𝒫_k : p ∤ M}`, `Y = c + 𝒫_{< m_Y}`,
`Y'' ⊆ {y ∈ Y : gcd(y, M) = 1}`, and `‖α(p)‖ ≤ 1`, `‖β(y)‖ ≤ 1`:
`‖∑_{p ∈ 𝒬} α(p) ∑_{y ∈ Y''} β(y) ψ_M(a p̄_M ȳ_M)‖ ≤
  (2 s₀)^{1/4} (6 + m_Y^4)^{1/(4 s₀)} |𝒬|^{3/4} |Y| (2^{d_M} / |Y|^2)^{1/(4 s₀)}`. -/
theorem lemma_4_1_single_box_holder_bound {d_M k s₀ m_Y : ℕ} {M a c : F2Poly}
    {𝒬 Y'' : Finset F2Poly} {α β : F2Poly → ℂ}
    (hdM : 6 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M)
    (hk : 1 ≤ k) (hs₀ : 2 ≤ s₀) (hks_lt : (2 * s₀ - 1) * k < d_M)
    (hmY_pos : 1 ≤ m_Y) (hmY_ub : 3 * m_Y ≤ d_M)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M))
    (hY'' : Y'' ⊆ (ultrametricBox c m_Y).filter (fun y => IsCoprime y M))
    (hα : ∀ p ∈ 𝒬, ‖α p‖ ≤ 1) (hβ : ∀ y ∈ Y'', ‖β y‖ ≤ 1) :
    ‖∑ p ∈ 𝒬, α p * ∑ y ∈ Y'', β y * psiC M (a * modInv p M * modInv y M)‖ ≤
      ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
      (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
      ((ultrametricBox c m_Y).card : ℝ) *
      ((2 : ℝ) ^ d_M / ((ultrametricBox c m_Y).card : ℝ) ^ 2) ^ (1 / (4 * (s₀ : ℝ))) := by
  by_cases h𝒬_empty : 𝒬 = ∅
  · subst h𝒬_empty
    simp [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  obtain ⟨p₀, hp₀⟩ := Finset.ne_empty_iff_nonempty.mp h𝒬_empty
  have hQ_pos : (0 : ℝ) < (𝒬.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨p₀, hp₀⟩
  have hdM1 : 1 ≤ d_M := by omega
  have hs_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  let Ycard : ℝ := ((ultrametricBox c m_Y).card : ℝ)
  have hY_pos : 0 < Ycard := by
    dsimp [Ycard]; rw [card_ultrametricBox]; positivity
  -- Combine CS, fiber grouping, 3-term Hölder, character orthogonality, Lemma 3.1, and Lemma 3.2:
  have hcs := bilinear_cs_to_real_pairs M a 𝒬 Y'' α β hα hβ
  obtain ⟨hgroup, hnu1, hnu2⟩ := nuFiber_moments_and_grouping hdM1 hM a 𝒬 Y''
  rw [hgroup] at hcs
  let ν : F2Poly → ℝ := fun lam =>
    if lam ∈ polySpace d_M then ((nuFiber M Y'' lam).card : ℝ) else 0
  let F : F2Poly → ℝ := fun lam => |∑ p ∈ 𝒬, psi M (a * lam * modInv p M)|
  have hsum_eq : ∑ lam ∈ polySpace d_M, ((nuFiber M Y'' lam).card : ℝ) * F lam =
      ∑ lam ∈ polySpace d_M, ν lam * F lam :=
    Finset.sum_congr rfl fun lam hlam => by simp [ν, hlam]
  rw [hsum_eq] at hcs
  have hhold := three_term_holder_bound (polySpace d_M) hs₀ ν F
    (fun lam => by dsimp [ν]; split_ifs <;> positivity) (fun _ => abs_nonneg _)
  have hν_sum : ∑ lam ∈ polySpace d_M, ν lam ≤ Ycard ^ 2 := by
    have heq : ∑ lam ∈ polySpace d_M, ν lam = ((Y''.card ^ 2 : ℕ) : ℝ) := by
      rw [← hnu1, Nat.cast_sum]
      exact Finset.sum_congr rfl fun lam hlam => by simp [ν, hlam]
    rw [heq]
    have hYsub : Y''.card ≤ (ultrametricBox c m_Y).card :=
      le_trans (Finset.card_le_card hY'') (Finset.card_filter_le _ _)
    dsimp only [Ycard]
    exact_mod_cast Nat.pow_le_pow_left hYsub 2
  have hν_sq : ∑ lam ∈ polySpace d_M, ν lam ^ 2 ≤ ((6 + m_Y ^ 4 : ℕ) : ℝ) * Ycard ^ 2 := by
    have heq : ∑ lam ∈ polySpace d_M, ν lam ^ 2 = (modReciprocalEnergy M Y'' 4 : ℝ) := by
      rw [← hnu2, Nat.cast_sum]
      refine Finset.sum_congr rfl fun lam hlam => ?_
      simp [ν, hlam]
    rw [heq]
    dsimp only [Ycard]
    exact_mod_cast lemma_3_1_four_point_reciprocal_energy hdM hM hmY_pos hmY_ub hY''
  have hF_2s : ∑ lam ∈ polySpace d_M, F lam ^ (2 * s₀) ≤
      (2 : ℝ) ^ d_M * (((2 * s₀ : ℕ) : ℝ) ^ s₀ * (𝒬.card : ℝ) ^ s₀) := by
    dsimp [F]
    rw [char_orthogonality_moment_2s hdM1 hM ha 𝒬]
    have hw := lemma_3_2_prime_reciprocal_wick hM hk hs₀ hks_lt h𝒬
    have hwick := le_trans hw.1 hw.2
    have hwick_r : (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ) ≤
        ((2 * s₀ : ℕ) : ℝ) ^ s₀ * (𝒬.card : ℝ) ^ s₀ := by
      have hcast : (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ) ≤
          (((2 * s₀) ^ s₀ * 𝒬.card ^ s₀ : ℕ) : ℝ) := by exact_mod_cast hwick
      simpa using hcast
    exact mul_le_mul_of_nonneg_left hwick_r (by positivity)
  have hhold_ub : ∑ lam ∈ polySpace d_M, ν lam * F lam ≤
      (Ycard ^ 2) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
      (((6 + m_Y ^ 4 : ℕ) : ℝ) * Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ))) *
      ((2 : ℝ) ^ d_M * (((2 * s₀ : ℕ) : ℝ) ^ s₀ * (𝒬.card : ℝ) ^ s₀)) ^
        (1 / (2 * (s₀ : ℝ))) := by
    refine le_trans hhold ?_
    gcongr
  have hsq_bound : ‖∑ p ∈ 𝒬, α p * ∑ y ∈ Y'', β y * psiC M (a * modInv p M * modInv y M)‖ ^ 2 ≤
      (((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
        (𝒬.card : ℝ) ^ (3 / 4 : ℝ) * Ycard *
        ((2 : ℝ) ^ d_M / Ycard ^ 2) ^ (1 / (4 * (s₀ : ℝ)))) ^ 2 := by
    refine le_trans hcs (le_trans (mul_le_mul_of_nonneg_left hhold_ub (le_of_lt hQ_pos)) ?_)
    apply le_of_eq
    have h2s_pos : (0 : ℝ) < ((2 * s₀ : ℕ) : ℝ) := by positivity
    have h6_pos : (0 : ℝ) < ((6 + m_Y ^ 4 : ℕ) : ℝ) := by positivity
    have hs_ne : (s₀ : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hY2_pos : 0 < Ycard ^ 2 := sq_pos_of_pos hY_pos
    have hexp_12 : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
    have hexp_32 : (3 / 4 : ℝ) * 2 = 1 + 1 / 2 := by norm_num
    have hexp_2s : 1 / (4 * (s₀ : ℝ)) * 2 = 1 / (2 * (s₀ : ℝ)) := by field_simp [hs_ne]; ring
    have hY_powers :
        (Ycard ^ 2) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) * (Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ))) =
        (Ycard ^ 2) / (Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ))) := by
      rw [eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hY2_pos _)),
        ← Real.rpow_add hY2_pos, ← Real.rpow_add hY2_pos]
      have hsum1 :
          ((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ) + 1 / (2 * (s₀ : ℝ)) + 1 / (2 * (s₀ : ℝ)) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s₀), Nat.cast_one]
        field_simp [hs_ne]; ring
      rw [hsum1, Real.rpow_one]
    have hlhs_eq :
        (𝒬.card : ℝ) *
          ((Ycard ^ 2) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
            (((6 + m_Y ^ 4 : ℕ) : ℝ) * Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ))) *
            ((2 : ℝ) ^ d_M * (((2 * s₀ : ℕ) : ℝ) ^ s₀ * (𝒬.card : ℝ) ^ s₀)) ^
              (1 / (2 * (s₀ : ℝ)))) =
        ((2 * s₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
          ((𝒬.card : ℝ) * (𝒬.card : ℝ) ^ (1 / 2 : ℝ)) *
          ((Ycard ^ 2) / (Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ)))) *
          ((2 : ℝ) ^ d_M) ^ (1 / (2 * (s₀ : ℝ))) := by
      rw [Real.mul_rpow (le_of_lt h6_pos) (le_of_lt hY2_pos),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((2 * s₀ : ℕ) : ℝ) s₀,
        ← Real.rpow_natCast (𝒬.card : ℝ) s₀,
        ← Real.rpow_mul (le_of_lt h2s_pos),
        ← Real.rpow_mul (le_of_lt hQ_pos),
        show (s₀ : ℝ) * (1 / (2 * (s₀ : ℝ))) = 1 / 2 by field_simp [hs_ne]]
      have hrearr :
          (𝒬.card : ℝ) *
            ((Ycard ^ 2) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
              (((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
                (Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ)))) *
              (((2 : ℝ) ^ d_M) ^ (1 / (2 * (s₀ : ℝ))) *
                (((2 * s₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (𝒬.card : ℝ) ^ (1 / 2 : ℝ)))) =
          ((2 * s₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
            ((𝒬.card : ℝ) * (𝒬.card : ℝ) ^ (1 / 2 : ℝ)) *
            ((Ycard ^ 2) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
              (Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ)))) *
            ((2 : ℝ) ^ d_M) ^ (1 / (2 * (s₀ : ℝ))) := by ring
      rw [hrearr, hY_powers]
    have hrhs_eq :
        (((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
          ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
          (𝒬.card : ℝ) ^ (3 / 4 : ℝ) * Ycard *
          ((2 : ℝ) ^ d_M / Ycard ^ 2) ^ (1 / (4 * (s₀ : ℝ)))) ^ 2 =
        ((2 * s₀ : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
          ((𝒬.card : ℝ) * (𝒬.card : ℝ) ^ (1 / 2 : ℝ)) *
          ((Ycard ^ 2) / (Ycard ^ 2) ^ (1 / (2 * (s₀ : ℝ)))) *
          ((2 : ℝ) ^ d_M) ^ (1 / (2 * (s₀ : ℝ))) := by
      have hsq_rpow : ∀ {x : ℝ} (hx : 0 ≤ x) (e : ℝ), (x ^ e) ^ 2 = x ^ (e * 2) := by
        intro x hx e
        rw [← Real.rpow_two (x ^ e), ← Real.rpow_mul hx]
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        hsq_rpow (le_of_lt h2s_pos), hsq_rpow (le_of_lt h6_pos),
        hsq_rpow (le_of_lt hQ_pos), hsq_rpow (by positivity),
        hexp_12, hexp_32, hexp_2s,
        Real.rpow_add hQ_pos, Real.rpow_one,
        Real.div_rpow (by positivity) (le_of_lt hY2_pos)]
      ring
    rw [hlhs_eq, hrhs_eq]
  have hrhs_nonneg : 0 ≤ ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
      (𝒬.card : ℝ) ^ (3 / 4 : ℝ) * Ycard *
      ((2 : ℝ) ^ d_M / Ycard ^ 2) ^ (1 / (4 * (s₀ : ℝ))) := by positivity
  nlinarith [norm_nonneg (∑ p ∈ 𝒬, α p * ∑ y ∈ Y'', β y * psiC M (a * modInv p M * modInv y M))]

/-! ## Ultrametric Box Partition and Multi-Box Prime-Bilinear Sum Bound -/

open Classical in
/-- Exact partition of any `L`-dimensional ultrametric box `c₀ + 𝒫_{< L}` (`m_Y ≤ L`) into
`2^{L - m_Y}` pairwise disjoint sub-boxes `(c₀ + q T^{m_Y}) + 𝒫_{< m_Y}` (`q ∈ 𝒫_{< L - m_Y}`). -/
theorem ultrametricBox_partition (c₀ : F2Poly) {m_Y L : ℕ} (hle : m_Y ≤ L) :
    ultrametricBox c₀ L =
      (polySpace (L - m_Y)).biUnion (fun q => ultrametricBox (c₀ + q * X ^ m_Y) m_Y) ∧
    (polySpace (L - m_Y) : Set F2Poly).PairwiseDisjoint
      (fun q => ultrametricBox (c₀ + q * X ^ m_Y) m_Y) := by
  have hXm_mon : (X ^ m_Y : F2Poly).Monic := monic_X_pow m_Y
  have hXm_deg : (X ^ m_Y : F2Poly).degree = (m_Y : WithBot ℕ) := degree_X_pow m_Y
  refine ⟨?_, ?_⟩
  · ext y
    simp only [Finset.mem_biUnion, mem_ultrametricBox_iff]
    constructor
    · intro hy
      let u := c₀ + y
      let q := u /ₘ X ^ m_Y
      let r := u %ₘ X ^ m_Y
      have hu_eq : q * X ^ m_Y + r = u := by
        have hdiv := Polynomial.modByMonic_add_div u (X ^ m_Y)
        calc q * X ^ m_Y + r = r + X ^ m_Y * q := by ring
          _ = u := hdiv
      have hr_mem : r ∈ polySpace m_Y := by
        rw [mem_polySpace_iff, ← hXm_deg]
        exact Polynomial.degree_modByMonic_lt u hXm_mon
      have hq_mem : q ∈ polySpace (L - m_Y) := by
        rw [mem_polySpace_iff]
        by_cases hqz : q = 0
        · simp [hqz]
        · have hqX_mem : q * X ^ m_Y ∈ polySpace L := by
            have heq : q * X ^ m_Y = u + r := by rw [← hu_eq, poly_add_cancel_right]
            have hr_L : r ∈ polySpace L := by
              rw [mem_polySpace_iff]
              exact lt_of_lt_of_le (mem_polySpace_iff.mp hr_mem) (WithBot.coe_le_coe.mpr hle)
            rw [heq]
            exact add_mem_polySpace hy hr_L
          have hqX_nz : q * X ^ m_Y ≠ 0 := mul_ne_zero hqz hXm_mon.ne_zero
          have hL1 : 1 ≤ L := by
            by_contra hL0
            have hLz : L = 0 := by omega
            rw [hLz, polySpace, Finset.mem_singleton] at hqX_mem
            exact hqX_nz hqX_mem
          have hdeg_lt := natDegree_lt_of_mem_polySpace hL1 hqX_mem
          rw [natDegree_mul hqz hXm_mon.ne_zero, natDegree_X_pow] at hdeg_lt
          rw [degree_eq_natDegree hqz]
          exact WithBot.coe_lt_coe.mpr (by omega : q.natDegree < L - m_Y)
      refine ⟨q, hq_mem, ?_⟩
      have halg : (c₀ + q * X ^ m_Y) + y = r := by
        calc (c₀ + q * X ^ m_Y) + y = (c₀ + y) + q * X ^ m_Y := by ring
          _ = (q * X ^ m_Y + r) + q * X ^ m_Y := by dsimp [u] at hu_eq; rw [← hu_eq]
          _ = (q * X ^ m_Y + q * X ^ m_Y) + r := by ring
          _ = r := by rw [poly_add_self, zero_add]
      rwa [halg]
    · rintro ⟨q, hq, hr⟩
      have hqX_mem : q * X ^ m_Y ∈ polySpace L := by
        rw [mem_polySpace_iff]
        by_cases hqz : q = 0
        · simp [hqz]
        · have hLm_pos : 1 ≤ L - m_Y := by
            by_contra h0
            have hz : L - m_Y = 0 := by omega
            rw [hz, polySpace, Finset.mem_singleton] at hq
            exact hqz hq
          have hqd := natDegree_lt_of_mem_polySpace hLm_pos hq
          rw [degree_mul, degree_eq_natDegree hqz, degree_X_pow]
          exact WithBot.coe_lt_coe.mpr (by omega : q.natDegree + m_Y < L)
      have hr_L : ((c₀ + q * X ^ m_Y) + y) ∈ polySpace L := by
        rw [mem_polySpace_iff]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp hr) (WithBot.coe_le_coe.mpr hle)
      have hsum := add_mem_polySpace hqX_mem hr_L
      have halg : q * X ^ m_Y + ((c₀ + q * X ^ m_Y) + y) = c₀ + y := by
        calc q * X ^ m_Y + ((c₀ + q * X ^ m_Y) + y)
            = (q * X ^ m_Y + q * X ^ m_Y) + (c₀ + y) := by ring
          _ = c₀ + y := by rw [poly_add_self, zero_add]
      rwa [halg] at hsum
  · intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    rw [mem_ultrametricBox_iff] at h1 h2
    have hdiff_mem : (q₁ + q₂) * X ^ m_Y ∈ polySpace m_Y := by
      have hsum := add_mem_polySpace h1 h2
      have halg : ((c₀ + q₁ * X ^ m_Y) + y) + ((c₀ + q₂ * X ^ m_Y) + y) =
          (q₁ + q₂) * X ^ m_Y := by
        calc ((c₀ + q₁ * X ^ m_Y) + y) + ((c₀ + q₂ * X ^ m_Y) + y)
            = (c₀ + c₀) + (y + y) + (q₁ + q₂) * X ^ m_Y := by ring
          _ = (q₁ + q₂) * X ^ m_Y := by rw [poly_add_self, poly_add_self, add_zero, zero_add]
      rwa [halg] at hsum
    have hq_nz : q₁ + q₂ ≠ 0 := fun h => hne ((poly_add_eq_zero_iff _ _).mp h)
    have hdeg := mem_polySpace_iff.mp hdiff_mem
    rw [degree_mul, degree_eq_natDegree hq_nz, degree_X_pow] at hdeg
    have hnat : (q₁ + q₂).natDegree + m_Y < m_Y := WithBot.coe_lt_coe.mp hdeg
    omega

open Classical in
/-- Summed prime-bilinear bound across `2^{L - m_Y}` sub-boxes of `c₀ + 𝒫_{< L}`,
with multiplicative modular inverse `modInv (p * y) M`. -/
theorem multi_box_prime_bilinear_bound {d_M k s₀ m_Y L : ℕ} {M a c₀ : F2Poly}
    {𝒬 Y_sub : Finset F2Poly} {α β : F2Poly → ℂ}
    (hdM : 6 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M)
    (hk : 1 ≤ k) (hs₀ : 2 ≤ s₀) (hks_lt : (2 * s₀ - 1) * k < d_M)
    (hmY_pos : 1 ≤ m_Y) (hmY_ub : 3 * m_Y ≤ d_M) (hmY_le_L : m_Y ≤ L)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M))
    (hY_sub : Y_sub ⊆ (ultrametricBox c₀ L).filter (fun y => IsCoprime y M))
    (hα : ∀ p ∈ 𝒬, ‖α p‖ ≤ 1) (hβ : ∀ y ∈ Y_sub, ‖β y‖ ≤ 1) :
    ‖∑ p ∈ 𝒬, α p * ∑ y ∈ Y_sub, β y * psiC M (a * modInv (p * y) M)‖ ≤
      (2 : ℝ) ^ L *
      ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
      (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
      ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) := by
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM1 : 1 ≤ M.natDegree := by omega
  -- Replace `modInv (p * y) M` by `modInv p M * modInv y M`:
  have hmul_inv : ∀ p ∈ 𝒬, ∀ y ∈ Y_sub,
      psiC M (a * modInv (p * y) M) = psiC M (a * modInv p M * modInv y M) := by
    intro p hp y hy
    have hp_filt := Finset.mem_filter.mp (h𝒬 hp)
    have hp_cop : IsCoprime p M :=
      irreducible_isCoprime_of_not_dvd (mem_primeShell_iff.mp hp_filt.1).2.2 hp_filt.2
    have hy_cop : IsCoprime y M := (Finset.mem_filter.mp (hY_sub hy)).2
    dsimp [psiC]
    congr 1
    apply psi_congr
    have hdvd := modInv_mul_congr hM1 hp_cop hy_cop
    have halg : a * modInv (p * y) M + a * modInv p M * modInv y M =
        a * (modInv (p * y) M + modInv p M * modInv y M) := by ring
    rw [halg]
    exact dvd_mul_of_dvd_right hdvd a
  have hrewrite : ∑ p ∈ 𝒬, α p * ∑ y ∈ Y_sub, β y * psiC M (a * modInv (p * y) M) =
      ∑ p ∈ 𝒬, α p * ∑ y ∈ Y_sub, β y * psiC M (a * modInv p M * modInv y M) :=
    Finset.sum_congr rfl fun p hp => by
      congr 1
      exact Finset.sum_congr rfl fun y hy => by rw [hmul_inv p hp y hy]
  rw [hrewrite]
  obtain ⟨hbox_part, hbox_disj⟩ := ultrametricBox_partition c₀ hmY_le_L
  let subBox : F2Poly → Finset F2Poly := fun q =>
    Y_sub ∩ ultrametricBox (c₀ + q * X ^ m_Y) m_Y
  have hY_part : Y_sub = (polySpace (L - m_Y)).biUnion subBox := by
    ext y
    simp only [subBox, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hy
      have hy_box : y ∈ ultrametricBox c₀ L := (Finset.mem_filter.mp (hY_sub hy)).1
      rw [hbox_part, Finset.mem_biUnion] at hy_box
      rcases hy_box with ⟨q, hq, hyq⟩
      exact ⟨q, hq, hy, hyq⟩
    · rintro ⟨_, _, hy, _⟩
      exact hy
  have hsub_disj : (polySpace (L - m_Y) : Set F2Poly).PairwiseDisjoint subBox := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (hbox_disj hq₁ hq₂ hne)
  have hsplit_q :
      ∑ p ∈ 𝒬, α p * ∑ y ∈ Y_sub, β y * psiC M (a * modInv p M * modInv y M) =
      ∑ q ∈ polySpace (L - m_Y),
        ∑ p ∈ 𝒬, α p * ∑ y ∈ subBox q, β y * psiC M (a * modInv p M * modInv y M) := by
    conv_lhs =>
      arg 2; ext p; rw [hY_part, Finset.sum_biUnion hsub_disj, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsplit_q]
  let singleBound : ℝ :=
    ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
    ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
    (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
    (2 : ℝ) ^ m_Y *
    ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ)))
  have hq_bound : ∀ q ∈ polySpace (L - m_Y),
      ‖∑ p ∈ 𝒬, α p * ∑ y ∈ subBox q, β y * psiC M (a * modInv p M * modInv y M)‖ ≤
        singleBound := by
    intro q _
    have hsub_q : subBox q ⊆
        (ultrametricBox (c₀ + q * X ^ m_Y) m_Y).filter (fun y => IsCoprime y M) := by
      intro y hy
      simp only [subBox, Finset.mem_inter] at hy
      exact Finset.mem_filter.mpr ⟨hy.2, (Finset.mem_filter.mp (hY_sub hy.1)).2⟩
    have hb := lemma_4_1_single_box_holder_bound hdM hM ha hk hs₀ hks_lt hmY_pos hmY_ub
      h𝒬 hsub_q hα (fun y hy => hβ y (Finset.mem_inter.mp hy).1)
    rw [card_ultrametricBox, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m_Y 2] at hb
    exact hb
  calc ‖∑ q ∈ polySpace (L - m_Y),
          ∑ p ∈ 𝒬, α p * ∑ y ∈ subBox q, β y * psiC M (a * modInv p M * modInv y M)‖
      ≤ ∑ q ∈ polySpace (L - m_Y),
          ‖∑ p ∈ 𝒬, α p * ∑ y ∈ subBox q, β y * psiC M (a * modInv p M * modInv y M)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _q ∈ polySpace (L - m_Y), singleBound := Finset.sum_le_sum hq_bound
    _ = ((polySpace (L - m_Y)).card : ℝ) * singleBound := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 : ℝ) ^ L * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
          ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
          (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
          ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) := by
          rw [card_polySpace, Nat.cast_pow, Nat.cast_ofNat]
          dsimp [singleBound]
          have hpow_L : (2 : ℝ) ^ (L - m_Y) * (2 : ℝ) ^ m_Y = (2 : ℝ) ^ L := by
            rw [← pow_add, Nat.sub_add_cancel hmY_le_L]
          calc (2 : ℝ) ^ (L - m_Y) *
                (((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
                  ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
                  (𝒬.card : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ m_Y *
                  ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))))
              = ((2 : ℝ) ^ (L - m_Y) * (2 : ℝ) ^ m_Y) *
                  ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
                  ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
                  (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
                  ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) := by ring
            _ = _ := by rw [hpow_L]

/-! ## Proof of Theorem 1.4 (`thm:prime-typeII`) -/

/-- Explicit absolute constant `C₂ > 0` for **Theorem 1.4**. -/
noncomputable def typeIIConst : ℝ := 512

theorem typeIIConst_pos : 0 < typeIIConst := by
  unfold typeIIConst; norm_num

/-- Elementary exponential dominance `t ≤ 2 · 2^t` for all `t ≥ 0` (since `e^{1/2} < 5/3 < 2`). -/
theorem linear_le_two_mul_two_rpow {t : ℝ} (ht : 0 ≤ t) :
    t ≤ 2 * (2 : ℝ) ^ t := by
  have hexp_half_lt : Real.exp (1 / 2) < 2 := by
    have h := Real.exp_lt_two_add_div_two_sub (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2)
    linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hexp_half_lt
  calc t = 2 * (t / 2) := by ring
    _ ≤ 2 * (t / 2 + 1) := by linarith
    _ ≤ 2 * Real.exp (t / 2) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t / 2)) (by norm_num)
    _ ≤ 2 * Real.exp (Real.log 2 * t) := by
          gcongr
          nlinarith
    _ = 2 * (2 : ℝ) ^ t := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem typeII_regime2_bound {m k s₀ m_Y : ℕ}
    (hm : 5 ≤ m) (hk_pos : 1 ≤ k) (_h3k_lt : 3 * k < m)
    (hmY_eq : m_Y = (2 * m) / 3) (hs₀_eq : s₀ = (2 * m - 1 + k) / (2 * k))
    (hs₀_ge3 : 3 ≤ s₀) {V : ℝ}
    (hV : V ≤ 4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ))) *
      (2 : ℝ) ^ (-(k : ℝ) / 4 + (2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ))) *
      ((2 : ℝ) ^ m / (k : ℝ))) :
    V ≤ typeIIConst *
      ((m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) * ((2 : ℝ) ^ m / (k : ℝ))) := by
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hs_r_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  have h2m_le_s : 2 * m ≤ (2 * s₀ + 1) * k := by
    have hlt : 2 * m - 1 + k < 2 * k * (s₀ + 1) := by
      rw [hs₀_eq]
      exact Nat.lt_mul_div_succ (2 * m - 1 + k) (by omega : 0 < 2 * k)
    have hrew : 2 * k * (s₀ + 1) = (2 * s₀ + 1) * k + k := by ring
    rw [hrew] at hlt
    omega
  have hexp_r2 : -(k : ℝ) / 4 + (2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤
      -(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6 := by
    have hnum_le : 2 * (m : ℝ) - 2 * (m_Y : ℝ) ≤
        ((2 * (s₀ : ℝ) + 1) / 3) * (k : ℝ) + 2 := by
      have hmY_lb : 2 * (m : ℝ) - 2 ≤ 3 * (m_Y : ℝ) := by
        have hnat : 2 * m - 2 ≤ 3 * m_Y := by rw [hmY_eq]; omega
        have hcast : ((2 * m - 2 : ℕ) : ℝ) ≤ ((3 * m_Y : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)] at hcast
        push_cast at hcast
        linarith
      have h2m_r : 2 * (m : ℝ) ≤ (2 * (s₀ : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h2m_le_s
      linarith
    have hdiv_le : (2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤
        (((2 * (s₀ : ℝ) + 1) / 3) * (k : ℝ) + 2) / (4 * (s₀ : ℝ)) := by
      gcongr
    have hs3 : (3 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge3
    have hrhs_le :
        -(k : ℝ) / 4 + (((2 * (s₀ : ℝ) + 1) / 3) * (k : ℝ) + 2) / (4 * (s₀ : ℝ)) ≤
          -(k : ℝ) / 18 + 1 / 6 := by
      have hrew :
          -(k : ℝ) / 4 + (((2 * (s₀ : ℝ) + 1) / 3) * (k : ℝ) + 2) / (4 * (s₀ : ℝ)) =
            (-((s₀ : ℝ) - 1) * (k : ℝ) + 6) / (12 * (s₀ : ℝ)) := by
        field_simp [ne_of_gt hs_r_pos]; ring
      rw [hrew, div_le_iff₀ (by positivity : (0 : ℝ) < 12 * (s₀ : ℝ))]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    linarith
  by_cases hs4 : 4 ≤ s₀
  · have hm_1s : (m : ℝ) ^ (1 / (s₀ : ℝ)) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_
      have : (4 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs4
      rw [div_le_div_iff₀ hs_r_pos (by norm_num)]
      linarith
    have h2_extra : (2 : ℝ) ^ (-(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6) ≤
        2 * (2 : ℝ) ^ (-(k : ℝ) / 20) := by
      have hle_exp : -(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6 ≤ 1 + (-(k : ℝ) / 20) := by
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      calc (2 : ℝ) ^ (-(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6)
          ≤ (2 : ℝ) ^ (1 + (-(k : ℝ) / 20)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
        _ = 2 * (2 : ℝ) ^ (-(k : ℝ) / 20) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have hm_prod :
        (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_r_pos]; norm_num
    calc V
        ≤ 4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) *
            (2 * (2 : ℝ) ^ (-(k : ℝ) / 20)) * ((2 : ℝ) ^ m / (k : ℝ)) := by
            refine le_trans hV ?_
            have h2_m := le_trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_r2) h2_extra
            gcongr
      _ = 8 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ)) *
            (2 : ℝ) ^ (-(k : ℝ) / 20) * ((2 : ℝ) ^ m / (k : ℝ)) := by ring
      _ ≤ typeIIConst *
            ((m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
              ((2 : ℝ) ^ m / (k : ℝ))) := by
            rw [hm_prod]; unfold typeIIConst
            have h8 : (8 : ℝ) ≤ 512 := by norm_num
            calc 8 * (m : ℝ) ^ (1 / 2 : ℝ) *
                  (2 : ℝ) ^ (-(k : ℝ) / 20) * ((2 : ℝ) ^ m / (k : ℝ))
                ≤ 512 * (m : ℝ) ^ (1 / 2 : ℝ) *
                    (2 : ℝ) ^ (-(k : ℝ) / 20) * ((2 : ℝ) ^ m / (k : ℝ)) := by gcongr
              _ = _ := by ring
  · have hs3_eq : s₀ = 3 := by omega
    have h2m_7k : 2 * (m : ℝ) ≤ 7 * (k : ℝ) := by
      rw [hs3_eq] at h2m_le_s
      exact_mod_cast h2m_le_s
    have hm_absorb : (m : ℝ) ^ (1 / 12 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 180) ≤ 2 := by
      have ht := linear_le_two_mul_two_rpow (t := (k : ℝ) / 15) (by positivity)
      have hm_le_exp : (m : ℝ) ≤ (4096 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 15) := by
        have h1 : (m : ℝ) ≤ (105 / 2 : ℝ) * ((k : ℝ) / 15) := by linarith
        have h2 : (105 / 2 : ℝ) * (2 * (2 : ℝ) ^ ((k : ℝ) / 15)) ≤
            4096 * (2 : ℝ) ^ ((k : ℝ) / 15) := by
          have : (105 : ℝ) ≤ 4096 := by norm_num
          have hp : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 15) := by positivity
          nlinarith
        exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left ht (by norm_num)) h2)
      have hm12 := Real.rpow_le_rpow (le_of_lt hm_r_pos) hm_le_exp
        (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [Real.mul_rpow (by norm_num) (by positivity),
        show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (12 : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one,
        show ((k : ℝ) / 15) * (1 / 12 : ℝ) = (k : ℝ) / 180 by ring] at hm12
      calc (m : ℝ) ^ (1 / 12 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 180)
          ≤ (2 * (2 : ℝ) ^ ((k : ℝ) / 180)) * (2 : ℝ) ^ (-(k : ℝ) / 180) :=
              mul_le_mul_of_nonneg_right hm12 (by positivity)
        _ = 2 * ((2 : ℝ) ^ ((k : ℝ) / 180) * (2 : ℝ) ^ (-(k : ℝ) / 180)) := by ring
        _ = 2 := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                show (k : ℝ) / 180 + -(k : ℝ) / 180 = 0 by ring, Real.rpow_zero, mul_one]
    have hm_split : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ)) =
        (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 12 : ℝ) := by
      rw [hs3_eq, Nat.cast_ofNat, ← Real.rpow_add hm_r_pos, ← Real.rpow_add hm_r_pos]
      norm_num
    have h2_split : (2 : ℝ) ^ (-(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6) ≤
        2 * (2 : ℝ) ^ (-(k : ℝ) / 20) * (2 : ℝ) ^ (-(k : ℝ) / 180) := by
      have hle1 : -(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6 ≤
          1 + (-(k : ℝ) / 20) + (-(k : ℝ) / 180) := by linarith
      calc (2 : ℝ) ^ (-(k : ℝ) / 20 - (k : ℝ) / 180 + 1 / 6)
          ≤ (2 : ℝ) ^ (1 + (-(k : ℝ) / 20) + (-(k : ℝ) / 180)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
        _ = 2 * (2 : ℝ) ^ (-(k : ℝ) / 20) * (2 : ℝ) ^ (-(k : ℝ) / 180) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    calc V
        ≤ 4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ))) *
            (2 * (2 : ℝ) ^ (-(k : ℝ) / 20) * (2 : ℝ) ^ (-(k : ℝ) / 180)) *
            ((2 : ℝ) ^ m / (k : ℝ)) := by
            refine le_trans hV ?_
            have h2_m := le_trans
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_r2) h2_split
            gcongr
      _ = 8 * ((m : ℝ) ^ (1 / 12 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 180)) *
            (m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
            ((2 : ℝ) ^ m / (k : ℝ)) := by rw [hm_split]; ring
      _ ≤ 8 * 2 * (m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
            ((2 : ℝ) ^ m / (k : ℝ)) := by gcongr
      _ ≤ typeIIConst *
            ((m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
              ((2 : ℝ) ^ m / (k : ℝ))) := by
            unfold typeIIConst
            have h16 : (16 : ℝ) ≤ 512 := by norm_num
            calc 8 * 2 * (m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
                  ((2 : ℝ) ^ m / (k : ℝ))
                = 16 * (m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
                    ((2 : ℝ) ^ m / (k : ℝ)) := by ring
              _ ≤ 512 * (m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) *
                    ((2 : ℝ) ^ m / (k : ℝ)) := by gcongr
              _ = _ := by ring

open Classical in
/-- **Theorem 1.4 (`thm:prime-typeII`): Power-saving bound for prime-bilinear Type-II
reciprocal sums.**
For `m ≥ 5`, `M ∈ ℳ_{2m}`, `gcd(a, M) = 1`, `1 ≤ k ≤ ⌊(2m - 1) / 5⌋`, and `‖α(p)‖ ≤ 1`,
`‖β(y)‖ ≤ 1`:
* If `m / 3 ≤ k`, `‖B_II(M; a; k)‖ ≤ C₂ · m^{3/4} · 2^{-k / 12} · (2^m / k)`.
* If `k < m / 3`, `‖B_II(M; a; k)‖ ≤ C₂ · m^{1/2} · 2^{-k / 20} · (2^m / k)`. -/
theorem thm_1_4_prime_typeII_power_saving {m k : ℕ} {M a : F2Poly}
    {α β : F2Poly → ℂ}
    (hm : 5 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha : IsCoprime a M)
    (hk_pos : 1 ≤ k) (hk_ub : k ≤ (2 * m - 1) / 5)
    (hα : ∀ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M), ‖α p‖ ≤ 1)
    (hβ : ∀ y ∈ (monicShell (m - k)).filter (fun y => IsCoprime y M), ‖β y‖ ≤ 1) :
    ‖primeTypeIISum m k M a α β‖ ≤
      typeIIConst *
        (if (m : ℝ) / 3 ≤ (k : ℝ) then
          (m : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 12) * ((2 : ℝ) ^ m / (k : ℝ))
         else
          (m : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 20) * ((2 : ℝ) ^ m / (k : ℝ))) := by
  have h5k : 5 * k ≤ 2 * m - 1 := by omega
  let 𝒬 := (primeShell k).filter (fun p => ¬ p ∣ M)
  let m_Y := min (m - k) ((2 * m) / 3)
  let s₀ := (2 * m - 1 + k) / (2 * k)
  have hs₀_ge3 : 3 ≤ s₀ := by
    dsimp [s₀]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
    omega
  have hks_lt : (2 * s₀ - 1) * k < 2 * m := by
    have hmul : 2 * k * s₀ ≤ 2 * m - 1 + k := Nat.mul_div_le (2 * m - 1 + k) (2 * k)
    rw [Nat.sub_mul, one_mul, show 2 * s₀ * k = 2 * k * s₀ by ring]
    omega
  have hmY_pos : 1 ≤ m_Y := by dsimp [m_Y]; omega
  have hmY_ub : 3 * m_Y ≤ 2 * m := by dsimp [m_Y]; omega
  have hmY_le_L : m_Y ≤ m - k := Nat.min_le_left _ _
  have hmonic_eq_box : monicShell (m - k) = ultrametricBox (X ^ (m - k)) (m - k) := rfl
  have hbase := multi_box_prime_bilinear_bound (d_M := 2 * m) (k := k) (s₀ := s₀)
    (m_Y := m_Y) (L := m - k) (c₀ := X ^ (m - k))
    (by omega : 6 ≤ 2 * m) hM ha hk_pos (by omega : 2 ≤ s₀) hks_lt
    hmY_pos hmY_ub hmY_le_L (Finset.Subset.refl 𝒬)
    (by rw [← hmonic_eq_box]) hα hβ
  change ‖primeTypeIISum m k M a α β‖ ≤ _ at hbase
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hs_r_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  have hQ_ub : (𝒬.card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := by
    rw [le_div_iff₀ hk_r_pos, mul_comm]
    have hle : k * 𝒬.card ≤ k * (primeShell k).card :=
      Nat.mul_le_mul_left k (Finset.card_filter_le _ _)
    exact_mod_cast le_trans hle (mul_card_primeShell_le hk_pos)
  have hQ_34 : (𝒬.card : ℝ) ^ (3 / 4 : ℝ) ≤
      (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) := by
    calc (𝒬.card : ℝ) ^ (3 / 4 : ℝ)
        ≤ ((2 : ℝ) ^ k / (k : ℝ)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_ub (by norm_num)
      _ = ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) / (k : ℝ) ^ (3 / 4 : ℝ) :=
            Real.div_rpow (by positivity) (le_of_lt hk_r_pos) _
      _ = (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) := by
            rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm (k : ℝ) (3 / 4 : ℝ), div_eq_div_iff
                (ne_of_gt (Real.rpow_pos_of_pos hk_r_pos _)) (ne_of_gt hk_r_pos),
              mul_assoc, ← Real.rpow_add hk_r_pos,
              show (1 / 4 : ℝ) + (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h6m_ub : ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) ≤
      2 * (m : ℝ) ^ (1 / (s₀ : ℝ)) := by
    have hmY_le_m : m_Y ≤ m := le_trans hmY_le_L (Nat.sub_le m k)
    have hpoly_le : (6 + m_Y ^ 4 : ℕ) ≤ 2 * m ^ 4 := by
      have hm4 : m_Y ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hmY_le_m 4
      have h54 : 6 ≤ m ^ 4 := le_trans (by norm_num : 6 ≤ 5 ^ 4) (Nat.pow_le_pow_left hm 4)
      omega
    calc ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ)))
        ≤ ((2 * m ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpoly_le) (by positivity)
      _ = (2 : ℝ) ^ (1 / (4 * (s₀ : ℝ))) * ((m : ℝ) ^ (4 : ℝ)) ^ (1 / (4 * (s₀ : ℝ))) := by
            push_cast
            rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_ofNat]
      _ ≤ 2 * (m : ℝ) ^ (1 / (s₀ : ℝ)) := by
            rw [← Real.rpow_mul (le_of_lt hm_r_pos),
              show (4 : ℝ) * (1 / (4 * (s₀ : ℝ))) = 1 / (s₀ : ℝ) by
                field_simp [ne_of_gt hs_r_pos]]
            have h2_le : (2 : ℝ) ^ (1 / (4 * (s₀ : ℝ))) ≤ (2 : ℝ) ^ (1 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have : (3 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge3
              exact div_le_one_of_le₀ (by linarith) (by positivity)
            rw [Real.rpow_one] at h2_le
            exact mul_le_mul_of_nonneg_right h2_le (by positivity)
  have h2pow_ratio : ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) =
      (2 : ℝ) ^ ((2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ))) := by
    rw [← Real.rpow_natCast 2 (2 * m), ← Real.rpow_natCast 2 (2 * m_Y),
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; ring_nf
  have h2L_Q : (2 : ℝ) ^ (m - k) * ((2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ))) =
      (2 : ℝ) ^ m * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
    rw [← Real.rpow_natCast 2 (m - k), ← Real.rpow_natCast 2 m,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Nat.cast_sub (by omega : k ≤ m)]
    congr 1; ring
  have h2sk_14 : ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (le_of_lt hk_r_pos)]
    have h2sk_le : ((2 * s₀ : ℕ) : ℝ) * (k : ℝ) ≤ 3 * (m : ℝ) := by
      have hmul : 2 * k * s₀ ≤ 2 * m - 1 + k := Nat.mul_div_le (2 * m - 1 + k) (2 * k)
      have hcomm : 2 * s₀ * k = 2 * k * s₀ := by ring
      exact_mod_cast (by omega : 2 * s₀ * k ≤ 3 * m)
    calc (((2 * s₀ : ℕ) : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ)
        ≤ (3 * (m : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2sk_le (by norm_num)
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) (le_of_lt hm_r_pos)
      _ ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) := by
            have h16 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            have h16_eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              norm_num
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmaster : ‖primeTypeIISum m k M a α β‖ ≤
      4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ))) *
        (2 : ℝ) ^ (-(k : ℝ) / 4 + (2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ))) *
        ((2 : ℝ) ^ m / (k : ℝ)) := by
    refine le_trans hbase ?_
    rw [h2pow_ratio]
    calc (2 : ℝ) ^ (m - k) * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
          ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
          (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
          (2 : ℝ) ^ ((2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)))
        ≤ (2 : ℝ) ^ (m - k) * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
          (2 * (m : ℝ) ^ (1 / (s₀ : ℝ))) *
          ((2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) * (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ)) *
          (2 : ℝ) ^ ((2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ))) := by gcongr
      _ = 2 * (((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) *
          (m : ℝ) ^ (1 / (s₀ : ℝ)) *
          (((2 : ℝ) ^ (m - k) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ))) *
            (2 : ℝ) ^ ((2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)))) / (k : ℝ) := by ring
      _ ≤ 2 * (2 * (m : ℝ) ^ (1 / 4 : ℝ)) *
          (m : ℝ) ^ (1 / (s₀ : ℝ)) *
          (((2 : ℝ) ^ (m - k) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ))) *
            (2 : ℝ) ^ ((2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)))) / (k : ℝ) := by gcongr
      _ = _ := by
          rw [h2L_Q, mul_assoc ((2 : ℝ) ^ m),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring
  split_ifs with hregime
  · have hm_le_3k : m ≤ 3 * k := by
      have : (m : ℝ) ≤ 3 * (k : ℝ) := by linarith
      exact_mod_cast this
    have hmY_eq : m_Y = m - k := Nat.min_eq_left (by omega : m - k ≤ (2 * m) / 3)
    have hexp_le : -(k : ℝ) / 4 + (2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤
        -(k : ℝ) / 12 := by
      rw [hmY_eq, Nat.cast_sub (by omega : k ≤ m)]
      have hs3 : (3 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge3
      have hdiv_le : (2 * (m : ℝ) - 2 * ((m : ℝ) - (k : ℝ))) / (4 * (s₀ : ℝ)) ≤
          (2 * (k : ℝ)) / 12 := by
        rw [show 2 * (m : ℝ) - 2 * ((m : ℝ) - (k : ℝ)) = 2 * (k : ℝ) by ring]
        gcongr; linarith
      linarith
    have hm_pow_le : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ)) ≤
        (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hm_r_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) ?_
      have hs3 : (3 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge3
      have h1s : 1 / (s₀ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hs_r_pos (by norm_num)]; linarith
      linarith
    calc ‖primeTypeIISum m k M a α β‖
        ≤ 4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ))) *
            (2 : ℝ) ^ (-(k : ℝ) / 12) * ((2 : ℝ) ^ m / (k : ℝ)) := by
            refine le_trans hmaster ?_
            gcongr; norm_num
      _ ≤ typeIIConst *
            ((m : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 12) *
              ((2 : ℝ) ^ m / (k : ℝ))) := by
            unfold typeIIConst
            have h4_le : (4 : ℝ) ≤ 512 := by norm_num
            calc 4 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / (s₀ : ℝ))) *
                  (2 : ℝ) ^ (-(k : ℝ) / 12) * ((2 : ℝ) ^ m / (k : ℝ))
                ≤ 512 * (m : ℝ) ^ (3 / 4 : ℝ) *
                    (2 : ℝ) ^ (-(k : ℝ) / 12) * ((2 : ℝ) ^ m / (k : ℝ)) := by gcongr
              _ = _ := by ring
  · have h3k_lt : 3 * k < m := by
      have : (k : ℝ) < (m : ℝ) / 3 := lt_of_not_ge hregime
      have : 3 * (k : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hmY_eq : m_Y = (2 * m) / 3 := Nat.min_eq_right (by omega : (2 * m) / 3 ≤ m - k)
    exact typeII_regime2_bound hm hk_pos h3k_lt hmY_eq rfl hs₀_ge3 hmaster

open Classical in
/-- Endpoint specialization of **Theorem 1.4** at `k = ⌊(2m - 1) / 5⌋` (`m ≥ 11`):
`‖B_II(M; a; ⌊(2m - 1) / 5⌋)‖ ≤ (8 C₂) · m^{-1/4} · 2^{(29 / 30) m}`. -/
theorem thm_1_4_endpoint_29_30 {m : ℕ} {M a : F2Poly} {α β : F2Poly → ℂ}
    (hm : 11 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha : IsCoprime a M)
    (hα : ∀ p ∈ (primeShell ((2 * m - 1) / 5)).filter (fun p => ¬ p ∣ M), ‖α p‖ ≤ 1)
    (hβ : ∀ y ∈ (monicShell (m - (2 * m - 1) / 5)).filter (fun y => IsCoprime y M), ‖β y‖ ≤ 1) :
    ‖primeTypeIISum m ((2 * m - 1) / 5) M a α β‖ ≤
      (8 * typeIIConst) * (m : ℝ) ^ (-1 / 4 : ℝ) * (2 : ℝ) ^ ((29 / 30 : ℝ) * (m : ℝ)) := by
  let k := (2 * m - 1) / 5
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have h3k_ge : m ≤ 3 * k := by dsimp [k]; omega
  have hreg : (m : ℝ) / 3 ≤ (k : ℝ) := by
    have : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h3k_ge
    linarith
  have hmain := thm_1_4_prime_typeII_power_saving (by omega : 5 ≤ m) hM ha hk_pos le_rfl hα hβ
  change ‖primeTypeIISum m k M a α β‖ ≤ _ at hmain ⊢
  simp only [hreg, ↓reduceIte] at hmain
  have hk_lb2 : (2 * (m : ℝ) - 5) / 5 ≤ (k : ℝ) := by
    have h5k : 2 * m - 5 ≤ 5 * k := by dsimp [k]; omega
    have hcast : ((2 * m - 5 : ℕ) : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast h5k
    rw [Nat.cast_sub (by omega : 5 ≤ 2 * m)] at hcast
    push_cast at hcast
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hdiv_k : (1 : ℝ) / (k : ℝ) ≤ 4 / (m : ℝ) := by
    rw [div_le_div_iff₀ hk_pos_r hm_pos]
    linarith
  have hpow2 : (2 : ℝ) ^ (-(k : ℝ) / 12) * (2 : ℝ) ^ m ≤
      2 * (2 : ℝ) ^ ((29 / 30 : ℝ) * (m : ℝ)) := by
    have hstep1 : (2 : ℝ) ^ (-(k : ℝ) / 12) * (2 : ℝ) ^ m ≤
        (2 : ℝ) ^ (1 + (29 / 30 : ℝ) * (m : ℝ)) := by
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    rwa [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hstep1
  have hm_rpow : (m : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-1 / 4 : ℝ) := by
    have hsub := Real.rpow_sub hm_pos (3 / 4 : ℝ) 1
    rw [show (3 / 4 : ℝ) - 1 = -1 / 4 by norm_num, Real.rpow_one] at hsub
    exact hsub.symm
  have hc_pos : 0 ≤ typeIIConst := le_of_lt typeIIConst_pos
  calc ‖primeTypeIISum m k M a α β‖
      ≤ typeIIConst *
          ((m : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 12) *
            ((2 : ℝ) ^ m / (k : ℝ))) := hmain
    _ = typeIIConst * (m : ℝ) ^ (3 / 4 : ℝ) *
          ((2 : ℝ) ^ (-(k : ℝ) / 12) * (2 : ℝ) ^ m) * (1 / (k : ℝ)) := by ring
    _ ≤ typeIIConst * (m : ℝ) ^ (3 / 4 : ℝ) *
          (2 * (2 : ℝ) ^ ((29 / 30 : ℝ) * (m : ℝ))) * (4 / (m : ℝ)) := by gcongr
    _ = (8 * typeIIConst) * ((m : ℝ) ^ (3 / 4 : ℝ) / (m : ℝ)) *
          (2 : ℝ) ^ ((29 / 30 : ℝ) * (m : ℝ)) := by ring
    _ = (8 * typeIIConst) * (m : ℝ) ^ (-1 / 4 : ℝ) *
          (2 : ℝ) ^ ((29 / 30 : ℝ) * (m : ℝ)) := by rw [hm_rpow]

end F2ShortKloosterman
