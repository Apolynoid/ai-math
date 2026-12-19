module

public import F2ShortKloosterman.SelbergSieve
public import F2ShortKloosterman.BilinearAmplification
public import F2ShortKloosterman.DualFieldAndAffine
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Short Incomplete Kloosterman Sums Down to the Quarter-Root Threshold

This module completes the formalization of Section 4 of
*Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the Quarter-Root Threshold and
Characteristic-2 Structural Identities*:

* **Theorem 1.1** (`thm_1_1_short_kloosterman_quarter_root` and `thm_1_1_critical_shell`):
  Uniform `O_{ε₀}((log₂ m / m) · 2^m)` cancellation for both `S^{(m)}(M; a; G₀)` and
  `S_μ^{(m)}(M; a; G₀)` across `m ≤ d_M ≤ (4 - ε₀) m`, `ε₀ ∈ (0, 2]`.
* **Theorem 1.2** (`thm_1_2_i_affine_sublinear_overhang` and `thm_1_2_affine_shift`):
  Cancellation `O(((Δ₀ + log₂ m) / m) · 2^m)` for affine-shifted critical shells with
  `1 ≤ Δ₀ ≤ m / 24`, combined with the macroscopic quotient-bucket injectivity phase transition
  (`thm_1_2_ii_quotient_bucket_injectivity`).
* **Corollary 1.3** (`cor_1_3_linear_modulus_family_mean_square` and `cor_1_3_monomial_shift`):
  Mean-square cancellation `O_{H, ε₀}(((log₂ m)^2 / m^2) · 2^{3m})` along shifted linear
  families of large-degree moduli without Weyl differencing.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-! ## Section 1: Base-2 Logarithm and Exponential Dominance Helpers -/

private theorem one_le_logb_two {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < (m : ℝ)),
    Real.rpow_one]
  exact_mod_cast hm

private theorem logb_two_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 4 * x ^ (1 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx
  have ht := linear_le_two_mul_two_rpow (t := Real.logb 2 x / 2) (by linarith)
  have hrpow : (2 : ℝ) ^ (Real.logb 2 x / 2) = x ^ (1 / 2 : ℝ) := by
    rw [show Real.logb 2 x / 2 = Real.logb 2 x * (1 / 2 : ℝ) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx_pos]
  rw [hrpow] at ht
  linarith

private theorem two_rpow_neg_mul_logb {m : ℕ} (hm : 2 ≤ m) (c : ℝ) :
    (2 : ℝ) ^ (-c * Real.logb 2 (m : ℝ)) = (m : ℝ) ^ (-c) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [mul_comm (-c), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hm_pos]

private theorem sq_le_sixteen_mul_two_pow (m : ℕ) :
    (m : ℝ) ^ 2 ≤ 16 * (2 : ℝ) ^ m := by
  have ht := linear_le_two_mul_two_rpow (t := (m : ℝ) / 2) (by positivity)
  have hm_le : (m : ℝ) ≤ 4 * (2 : ℝ) ^ ((m : ℝ) / 2) := by linarith
  have hsq : (m : ℝ) ^ 2 ≤ (4 * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm_le 2
  have hrhs : (4 * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ 2 = 16 * (2 : ℝ) ^ m := by
    rw [mul_pow, ← Real.rpow_two ((2 : ℝ) ^ ((m : ℝ) / 2)),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((m : ℝ) / 2) * 2 = (m : ℝ) by ring, Real.rpow_natCast]
    norm_num
  rwa [hrhs] at hsq

private theorem sum_two_pow_sub_Icc_le {m K₀ K₁ : ℕ} (hK₁ : K₁ ≤ m) :
    ∑ k ∈ Finset.Icc K₀ K₁, (2 : ℝ) ^ (m - k) ≤ 2 * (2 : ℝ) ^ (m - K₀) := by
  by_cases hle : K₀ ≤ K₁
  · have hrange_bound : ∀ (n a : ℕ), a + n ≤ m →
        ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ (m - (a + i)) ≤ 2 * (2 : ℝ) ^ (m - a) := by
      intro n
      induction n with
      | zero =>
        intro a _
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, add_zero]
        have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (m - a) := by positivity
        linarith
      | succ n ih =>
        intro a han
        rw [Finset.sum_range_succ']
        have hshift : ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ (m - (a + (i + 1))) =
            ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ (m - ((a + 1) + i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [show a + (i + 1) = (a + 1) + i by omega]
        rw [hshift, add_zero]
        have hstep := ih (a + 1) (by omega)
        have hpow_eq : 2 * (2 : ℝ) ^ (m - (a + 1)) = (2 : ℝ) ^ (m - a) := by
          have hsub : m - a = (m - (a + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        linarith
    have hbij : ∑ k ∈ Finset.Icc K₀ K₁, (2 : ℝ) ^ (m - k) =
        ∑ i ∈ Finset.range ((K₁ - K₀) + 1), (2 : ℝ) ^ (m - (K₀ + i)) := by
      refine Finset.sum_bij (fun k _ => k - K₀) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨K₀ + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Nat.add_sub_of_le hk.1]
    rw [hbij]
    exact hrange_bound (K₁ - K₀) K₀ (by omega)
  · have hemp : Finset.Icc K₀ K₁ = ∅ := Finset.Icc_eq_empty hle
    rw [hemp, Finset.sum_empty]
    positivity

/-! ## Section 2: Unified Shifted Ramaré Extraction on `w₁ + 𝒫_{< m}` -/

open Classical in
/-- Unified shifted Kloosterman / Möbius-Kloosterman sum over `u ∈ 𝒫_{< m}` with
`gcd(w₁ + u, B) = 1`. -/
private noncomputable def shiftedWeightedSum (m : ℕ) (w₁ M a B : F2Poly)
    (wt : F2Poly → ℝ) : ℝ :=
  ∑ u ∈ (polySpace m).filter (fun u => IsCoprime (w₁ + u) B),
    wt (w₁ + u) * psi M (a * modInv (w₁ + u) M)

open Classical in
/-- Ramaré cofactor weight `β(y) := ε_sign · wt(y) / (1 + ω_ℐ(y))` on squarefree-in-`ℐ`
cofactors `y` coprime to `B`. -/
private noncomputable def ramareBeta (K₀ K₁ : ℕ) (B : F2Poly) (wt : F2Poly → ℝ)
    (ε_sign : ℝ) (y : F2Poly) : ℝ :=
  if IsCoprime y B ∧ (∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ y) then
    ε_sign * wt y / (1 + (omegaWindow K₀ K₁ y : ℝ))
  else 0

private theorem abs_ramareBeta_le_one {K₀ K₁ : ℕ} {B : F2Poly} {wt : F2Poly → ℝ}
    {ε_sign : ℝ} (hwt : ∀ x, |wt x| ≤ 1) (hε : |ε_sign| = 1) (y : F2Poly) :
    |ramareBeta K₀ K₁ B wt ε_sign y| ≤ 1 := by
  unfold ramareBeta
  split_ifs
  · rw [abs_div, abs_mul, hε, one_mul]
    have hden : (1 : ℝ) ≤ |1 + (omegaWindow K₀ K₁ y : ℝ)| := by
      rw [abs_of_pos (by positivity)]
      have : (0 : ℝ) ≤ (omegaWindow K₀ K₁ y : ℝ) := Nat.cast_nonneg _
      linarith
    exact div_le_one_of_le₀ (le_trans (hwt y) hden) (abs_nonneg _)
  · norm_num

open Classical in
/-- Bijection `y ↦ w₁ + p * y` between `ultrametricBox (w₁ /ₘ p) (m - k)` and
`{u ∈ polySpace m : p ∣ w₁ + u}` for `p ∈ primeShell k` (`1 ≤ k ≤ m`). -/
private theorem shifted_cofactor_mem_iff {m k : ℕ} (w₁ : F2Poly) {p : F2Poly}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ m) (hp : p ∈ primeShell k) (y : F2Poly) :
    y ∈ ultrametricBox (w₁ /ₘ p) (m - k) ↔ w₁ + p * y ∈ polySpace m := by
  obtain ⟨hp_mon, hp_deg, _⟩ := mem_primeShell_iff.mp hp
  have hp1 : 1 ≤ p.natDegree := hp_deg ▸ hk_pos
  have hr_mem : w₁ %ₘ p ∈ polySpace m := by
    rw [mem_polySpace_iff]
    exact lt_of_lt_of_le (mem_polySpace_iff.mp (modByMonic_mem_polySpace hp1 w₁))
      (WithBot.coe_le_coe.mpr (hp_deg ▸ hk_le))
  have hdecomp : w₁ + p * y = (w₁ %ₘ p) + p * ((w₁ /ₘ p) + y) := by
    have hq := Polynomial.modByMonic_add_div w₁ p
    calc w₁ + p * y = ((w₁ %ₘ p) + p * (w₁ /ₘ p)) + p * y := by nth_rw 1 [← hq]
      _ = (w₁ %ₘ p) + p * ((w₁ /ₘ p) + y) := by ring
  rw [mem_ultrametricBox_iff]
  constructor
  · intro hv
    rw [hdecomp]
    refine add_mem_polySpace hr_mem ?_
    rw [mem_polySpace_iff]
    by_cases hvz : (w₁ /ₘ p) + y = 0
    · simp [hvz]
    · have hmk_pos : 1 ≤ m - k := by
        by_contra h0
        have hz : m - k = 0 := by omega
        rw [hz, polySpace, Finset.mem_singleton] at hv
        exact hvz hv
      have hvd := natDegree_lt_of_mem_polySpace hmk_pos hv
      rw [degree_mul, degree_eq_natDegree hp_mon.ne_zero, degree_eq_natDegree hvz, hp_deg]
      exact WithBot.coe_lt_coe.mpr (by omega : k + ((w₁ /ₘ p) + y).natDegree < m)
  · intro hu
    have hpv_mem : p * ((w₁ /ₘ p) + y) ∈ polySpace m := by
      have hsum := add_mem_polySpace hr_mem hu
      have halg : (w₁ %ₘ p) + (w₁ + p * y) = p * ((w₁ /ₘ p) + y) := by
        rw [hdecomp, poly_add_cancel_left]
      rwa [halg] at hsum
    rw [mem_polySpace_iff]
    by_cases hvz : (w₁ /ₘ p) + y = 0
    · simp [hvz]
    · have hm1 : 1 ≤ m := by omega
      have hpvd := natDegree_lt_of_mem_polySpace hm1 hpv_mem
      rw [natDegree_mul hp_mon.ne_zero hvz, hp_deg] at hpvd
      rw [degree_eq_natDegree hvz]
      exact WithBot.coe_lt_coe.mpr (by omega : ((w₁ /ₘ p) + y).natDegree < m - k)

open Classical in
/-- Additive splitting of `ω_ℐ(p y) = 1 + ω_ℐ(y)` and preservation of squarefreeness in `𝒫_ℐ`
when `p ∈ 𝒫_ℐ` and `p ∤ y`. -/
private theorem omegaWindow_and_sqfree_mul_prime {K₀ K₁ : ℕ} {p y : F2Poly}
    (hp : p ∈ primeWindow K₀ K₁) (hnot : ¬ p ∣ y) :
    omegaWindow K₀ K₁ (p * y) = 1 + omegaWindow K₀ K₁ y ∧
    ((∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ p * y) ↔
      (∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ y)) := by
  obtain ⟨hp_mon, hp_irr, _, _⟩ := mem_primeWindow_props hp
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hfilt_eq : (primeWindow K₀ K₁).filter (fun q => q ∣ p * y) =
      insert p ((primeWindow K₀ K₁).filter (fun q => q ∣ y)) := by
    ext q
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hqW, hqdvd⟩
      obtain ⟨hq_mon, hq_irr, _, _⟩ := mem_primeWindow_props hqW
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      rcases hq_prime.dvd_or_dvd hqdvd with hqp | hqy
      · left
        rcases hqp with ⟨c, hc⟩
        rcases hp_irr.isUnit_or_isUnit hc with hqu | hcu
        · exact False.elim (hq_irr.not_isUnit hqu)
        · rw [(isUnit_iff_eq_one c).mp hcu, mul_one] at hc
          exact hc.symm
      · exact Or.inr ⟨hqW, hqy⟩
    · rintro (hqp | ⟨hqW, hqy⟩)
      · subst hqp
        exact ⟨hp, dvd_mul_right q y⟩
      · exact ⟨hqW, dvd_mul_of_dvd_right hqy p⟩
  have hp_not_in : p ∉ (primeWindow K₀ K₁).filter (fun q => q ∣ y) := by
    rw [Finset.mem_filter]
    exact fun h => hnot h.2
  refine ⟨?_, ?_⟩
  · unfold omegaWindow
    rw [hfilt_eq, Finset.card_insert_of_notMem hp_not_in, add_comm]
  · constructor
    · intro hpy q hq hq2y
      exact hpy q hq (dvd_mul_of_dvd_right hq2y p)
    · intro hy q hq hq2py
      obtain ⟨hq_mon, hq_irr, _, _⟩ := mem_primeWindow_props hq
      by_cases hqp : q = p
      · subst hqp
        rcases hq2py with ⟨c, hc⟩
        rw [sq, mul_assoc] at hc
        exact hnot ⟨c, mul_left_cancel₀ hq_mon.ne_zero hc⟩
      · have hnot_qp : ¬ q ∣ p := by
          rintro ⟨c, hc⟩
          rcases hp_irr.isUnit_or_isUnit hc with hqu | hcu
          · exact hq_irr.not_isUnit hqu
          · rw [(isUnit_iff_eq_one c).mp hcu, mul_one] at hc
            exact hqp hc.symm
        have hcop_qp : IsCoprime q p := irreducible_isCoprime_of_not_dvd hq_irr hnot_qp
        have hcop_q2p : IsCoprime (q ^ 2) p := by
          rw [sq]; exact hcop_qp.mul_left hcop_qp
        exact hy q hq (hcop_q2p.dvd_of_dvd_mul_left hq2py)

open Classical in
/-- Bound on elements `u ∈ 𝒫_{< m}` for which `w₁ + u` has a square prime factor in `𝒫_ℐ`:
`∑_{k = K₀}^{K₁} ∑_{p ∈ 𝒫_k} #{u ∈ 𝒫_{< m} : p^2 ∣ w₁ + u} ≤ 2 · 2^{m - K₀}`. -/
private theorem sum_card_sq_prime_dvd_le {m K₀ K₁ : ℕ} (w₁ : F2Poly)
    (h2K₁ : 2 * K₁ ≤ m) :
    (∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ primeShell k,
      (((polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u)).card : ℝ)) ≤
      2 * (2 : ℝ) ^ (m - K₀) := by
  have hk_bound : ∀ k ∈ Finset.Icc K₀ K₁,
      (∑ p ∈ primeShell k, (((polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u)).card : ℝ)) ≤
        (2 : ℝ) ^ (m - k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h2k_le : 2 * k ≤ m := by omega
    have hp_eq : ∀ p ∈ primeShell k,
        (((polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u)).card : ℝ) =
          (2 : ℝ) ^ (m - 2 * k) := by
      intro p hp
      obtain ⟨hp_mon, hp_deg, _⟩ := mem_primeShell_iff.mp hp
      have hp2_mon : (p ^ 2).Monic := hp_mon.pow 2
      have hp2_deg : (p ^ 2).natDegree = 2 * k := by
        rw [natDegree_pow, hp_deg]
      rw [card_polySpace_dvd_shift w₁ hp2_mon (by omega : (p ^ 2).natDegree ≤ m), hp2_deg,
        Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hp_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((primeShell k).card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hsub : (primeShell k).card ≤ (monicShell k).card := Finset.card_filter_le _ _
      rw [card_monicShell] at hsub
      exact_mod_cast hsub
    calc ((primeShell k).card : ℝ) * (2 : ℝ) ^ (m - 2 * k)
        ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (m - 2 * k) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 : ℝ) ^ (m - k) := by
            rw [← pow_add, show k + (m - 2 * k) = m - k by omega]
  exact le_trans (Finset.sum_le_sum hk_bound) (sum_two_pow_sub_Icc_le (by omega : K₁ ≤ m))

open Classical in
/-- Exact Ramaré identity on the good squarefree-in-`ℐ` subset `𝒢 ⊆ 𝒫_{< m}`. -/
private theorem ramare_good_sum_identity {m K₀ K₁ : ℕ} {w₁ M a B : F2Poly}
    {wt : F2Poly → ℝ} {ε_sign : ℝ}
    (hK₀ : 2 ≤ K₀) (hK₁ : K₁ ≤ m / 4) (hw₁ : m ≤ w₁.natDegree) (hw₁0 : w₁ ≠ 0)
    (_hε : |ε_sign| = 1)
    (hwt_mul : ∀ p ∈ primeWindow K₀ K₁, ∀ y : F2Poly,
      y ≠ 0 → ¬ p ∣ y → wt (p * y) = ε_sign * wt y) :
    let S_all := (polySpace m).filter (fun u => IsCoprime (w₁ + u) B)
    let 𝒢 := S_all.filter (fun u =>
      omegaWindow K₀ K₁ (w₁ + u) ≠ 0 ∧ ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ w₁ + u)
    ∑ u ∈ 𝒢, wt (w₁ + u) * psi M (a * modInv (w₁ + u) M) =
      ∑ k ∈ Finset.Icc K₀ K₁,
        ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => ¬ p ∣ y),
            ramareBeta K₀ K₁ B wt ε_sign y * psi M (a * modInv (p * y) M) := by
  intro S_all 𝒢
  have hwu_nz : ∀ u ∈ polySpace m, w₁ + u ≠ 0 := by
    intro u hu hz
    have heq : w₁ = u := (poly_add_eq_zero_iff w₁ u).mp hz
    have hlt := mem_polySpace_iff.mp hu
    rw [← heq, degree_eq_natDegree hw₁0] at hlt
    have hnat : w₁.natDegree < m := WithBot.coe_lt_coe.mp hlt
    omega
  -- Step 1: Expand `1 = ∑_{p ∈ 𝒫_ℐ, p ∣ w₁ + u} 1 / ω_ℐ(w₁ + u)` for each `u ∈ 𝒢`:
  have hexpand_u : ∀ u ∈ 𝒢,
      wt (w₁ + u) * psi M (a * modInv (w₁ + u) M) =
      ∑ p ∈ (primeWindow K₀ K₁).filter (fun p => p ∣ w₁ + u),
        (wt (w₁ + u) / (omegaWindow K₀ K₁ (w₁ + u) : ℝ)) *
          psi M (a * modInv (w₁ + u) M) := by
    intro u hu
    have hom_ne : omegaWindow K₀ K₁ (w₁ + u) ≠ 0 := (Finset.mem_filter.mp hu).2.1
    have hom_r_ne : (omegaWindow K₀ K₁ (w₁ + u) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hom_ne
    rw [Finset.sum_const, nsmul_eq_mul]
    change wt (w₁ + u) * psi M (a * modInv (w₁ + u) M) =
      (omegaWindow K₀ K₁ (w₁ + u) : ℝ) *
        ((wt (w₁ + u) / (omegaWindow K₀ K₁ (w₁ + u) : ℝ)) * psi M (a * modInv (w₁ + u) M))
    rw [← mul_assoc, mul_div_cancel₀ _ hom_r_ne]
  rw [Finset.sum_congr rfl hexpand_u]
  -- Step 2: Partition `primeWindow K₀ K₁ = biUnion_{k ∈ Icc K₀ K₁} primeShell k` and swap sums:
  have hdisj_k : (Finset.Icc K₀ K₁ : Set ℕ).PairwiseDisjoint primeShell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((mem_primeShell_iff.mp h1).2.1.symm.trans (mem_primeShell_iff.mp h2).2.1)
  have hswap_u :
      (∑ u ∈ 𝒢, ∑ p ∈ (primeWindow K₀ K₁).filter (fun p => p ∣ w₁ + u),
        (wt (w₁ + u) / (omegaWindow K₀ K₁ (w₁ + u) : ℝ)) * psi M (a * modInv (w₁ + u) M)) =
      ∑ k ∈ Finset.Icc K₀ K₁,
        ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ u ∈ 𝒢.filter (fun u => p ∣ w₁ + u),
            (wt (w₁ + u) / (omegaWindow K₀ K₁ (w₁ + u) : ℝ)) *
              psi M (a * modInv (w₁ + u) M) := by
    have hsplit_W : ∀ u ∈ 𝒢,
        ∑ p ∈ (primeWindow K₀ K₁).filter (fun p => p ∣ w₁ + u),
          (wt (w₁ + u) / (omegaWindow K₀ K₁ (w₁ + u) : ℝ)) * psi M (a * modInv (w₁ + u) M) =
        ∑ k ∈ Finset.Icc K₀ K₁,
          ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
            if p ∣ w₁ + u then
              (wt (w₁ + u) / (omegaWindow K₀ K₁ (w₁ + u) : ℝ)) * psi M (a * modInv (w₁ + u) M)
            else 0 := by
      intro u hu
      have hcop_u : IsCoprime (w₁ + u) B :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      unfold primeWindow
      rw [Finset.filter_biUnion,
        Finset.sum_biUnion (fun k₁ hk₁ k₂ hk₂ hne =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (hdisj_k hk₁ hk₂ hne))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdrop_B : ∀ p ∈ primeShell k, p ∣ w₁ + u → ¬ p ∣ B := by
        intro p hp hpu hpB
        have hp_irr := (mem_primeShell_iff.mp hp).2.2
        exact hp_irr.not_isUnit (hcop_u.isUnit_of_dvd' hpu hpB)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hpu⟩ => ⟨⟨hp, hdrop_B p hp hpu⟩, hpu⟩,
        fun ⟨⟨hp, _⟩, hpu⟩ => ⟨hp, hpu⟩⟩
    rw [Finset.sum_congr rfl hsplit_W, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
  rw [hswap_u]
  -- Step 3: For each `k` and `p ∈ 𝒫_k''`, identify `u ∈ 𝒢` (`p ∣ w₁ + u`) with `y` (`¬ p ∣ y`):
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk_pos : 1 ≤ k := by omega
  have hk_le_m : k ≤ m := by omega
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp_shell, hp_ndvdB⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp_mon, _, hp_irr⟩ := mem_primeShell_iff.mp hp_shell
  have hp_in_W : p ∈ primeWindow K₀ K₁ :=
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr hk, hp_shell⟩
  have hp_copB : IsCoprime p B := irreducible_isCoprime_of_not_dvd hp_irr hp_ndvdB
  -- First extend `u`-sum from `𝒢.filter (p ∣ w₁ + ·)` to `{y : ¬ p ∣ y}` via `u = w₁ + p * y`:
  symm
  have hzero_outside :
      ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => ¬ p ∣ y),
        ramareBeta K₀ K₁ B wt ε_sign y * psi M (a * modInv (p * y) M) =
      ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter
          (fun y => ¬ p ∣ y ∧ IsCoprime y B ∧ ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ y),
        ramareBeta K₀ K₁ B wt ε_sign y * psi M (a * modInv (p * y) M) := by
    symm
    refine Finset.sum_subset (fun y hy => ?_) (fun y hy hnot => ?_)
    · rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.1⟩
    · rw [Finset.mem_filter] at hy hnot
      have hnot_cond : ¬ (IsCoprime y B ∧ ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ y) :=
        fun hc => hnot ⟨hy.1, hy.2, hc⟩
      simp [ramareBeta, hnot_cond]
  rw [hzero_outside]
  refine Finset.sum_bij (fun y _ => w₁ + p * y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy_box, hy_np, hy_copB, hy_sqf⟩ := hy
    have hu_mem : w₁ + p * y ∈ polySpace m :=
      (shifted_cofactor_mem_iff w₁ hk_pos hk_le_m hp_shell y).mp hy_box
    have hwu_eq : w₁ + (w₁ + p * y) = p * y := poly_add_cancel_left w₁ (p * y)
    obtain ⟨hom_eq, hsqf_iff⟩ := omegaWindow_and_sqfree_mul_prime hp_in_W hy_np
    simp only [𝒢, S_all, Finset.mem_filter, hwu_eq]
    exact ⟨⟨⟨hu_mem, hp_copB.mul_left hy_copB⟩, by omega, hsqf_iff.mpr hy_sqf⟩,
      dvd_mul_right p y⟩
  · intro y₁ _ y₂ _ heq
    exact mul_left_cancel₀ hp_mon.ne_zero (add_left_cancel heq)
  · intro u hu
    simp only [𝒢, S_all, Finset.mem_filter] at hu
    obtain ⟨⟨⟨hu_mem, hu_copB⟩, _, hu_sqf⟩, c, hcu⟩ := hu
    refine ⟨c, ?_, ?_⟩
    · have hc_eq : w₁ + p * c = u := by
        calc w₁ + p * c = w₁ + (w₁ + u) := by rw [← hcu]
          _ = u := poly_add_cancel_left w₁ u
      have hc_box : c ∈ ultrametricBox (w₁ /ₘ p) (m - k) :=
        (shifted_cofactor_mem_iff w₁ hk_pos hk_le_m hp_shell c).mpr (hc_eq ▸ hu_mem)
      have hc_np : ¬ p ∣ c := by
        rintro ⟨d, rfl⟩
        exact hu_sqf p hp_in_W ⟨d, by rw [hcu, sq, mul_assoc]⟩
      have hc_copB : IsCoprime c B := (IsCoprime.mul_left_iff.mp (hcu ▸ hu_copB)).2
      obtain ⟨_, hsqf_iff⟩ := omegaWindow_and_sqfree_mul_prime hp_in_W hc_np
      rw [Finset.mem_filter]
      exact ⟨hc_box, hc_np, hc_copB, hsqf_iff.mp (hcu ▸ hu_sqf)⟩
    · calc w₁ + p * c = w₁ + (w₁ + u) := by rw [← hcu]
        _ = u := poly_add_cancel_left w₁ u
  · intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy_box, hy_np, hy_copB, hy_sqf⟩ := hy
    have hu_mem : w₁ + p * y ∈ polySpace m :=
      (shifted_cofactor_mem_iff w₁ hk_pos hk_le_m hp_shell y).mp hy_box
    have hwu_eq : w₁ + (w₁ + p * y) = p * y := poly_add_cancel_left w₁ (p * y)
    have hy_nz : y ≠ 0 :=
      right_ne_zero_of_mul (hwu_eq ▸ hwu_nz (w₁ + p * y) hu_mem)
    obtain ⟨hom_eq, _⟩ := omegaWindow_and_sqfree_mul_prime hp_in_W hy_np
    rw [hwu_eq, hom_eq]
    have hbeta : ramareBeta K₀ K₁ B wt ε_sign y =
        wt (p * y) / (1 + (omegaWindow K₀ K₁ y : ℝ)) := by
      unfold ramareBeta
      split_ifs with hc
      · rw [← hwt_mul p hp_in_W y hy_nz hy_np]
      · exact False.elim (hc ⟨hy_copB, hy_sqf⟩)
    rw [hbeta]
    push_cast
    rfl

open Classical in
/-- **Unified Shifted Ramaré Decomposition**: combines Lemma 2.2 (Selberg sieve on `ℰ₀`),
the square-factor bound on `ℰ_sq`, `ramare_good_sum_identity` on `𝒢`, and restoration of the
diagonal `p ∣ y` terms. -/
private theorem ramare_shifted_decomposition {m K₀ K₁ : ℕ} {w₁ M a B : F2Poly}
    {wt : F2Poly → ℝ} {ε_sign : ℝ}
    (hm : 16 ≤ m) (hK₀ : 2 ≤ K₀) (hK₀₁ : K₀ < K₁) (hK₁ : K₁ ≤ m / 4)
    (hw₁ : m ≤ w₁.natDegree) (hw₁0 : w₁ ≠ 0)
    (hBM : ∀ y : F2Poly, IsCoprime y B → IsCoprime y M)
    (hwt_le : ∀ x, |wt x| ≤ 1) (hε : |ε_sign| = 1)
    (hwt_mul : ∀ p ∈ primeWindow K₀ K₁, ∀ y : F2Poly,
      y ≠ 0 → ¬ p ∣ y → wt (p * y) = ε_sign * wt y) :
    |shiftedWeightedSum m w₁ M a B wt| ≤
      sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m +
      4 * (2 : ℝ) ^ (m - K₀) +
      ∑ k ∈ Finset.Icc K₀ K₁,
        |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
            ramareBeta K₀ K₁ B wt ε_sign y * psi M (a * modInv (p * y) M)| := by
  let S_all := (polySpace m).filter (fun u => IsCoprime (w₁ + u) B)
  let f : F2Poly → ℝ := fun u => wt (w₁ + u) * psi M (a * modInv (w₁ + u) M)
  have hf_le : ∀ u : F2Poly, |f u| ≤ 1 := by
    intro u
    dsimp [f]
    rw [abs_mul, abs_psi, mul_one]
    exact hwt_le _
  let ℰ₀ := S_all.filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0)
  let S_pos := S_all.filter (fun u => ¬ omegaWindow K₀ K₁ (w₁ + u) = 0)
  let 𝒢 := S_pos.filter (fun u => ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ w₁ + u)
  -- Split `S_all` cleanly via `Finset.sum_filter_add_sum_filter_not`:
  have hsplit1 : shiftedWeightedSum m w₁ M a B wt =
      (∑ u ∈ ℰ₀, f u) + (∑ u ∈ S_pos, f u) :=
    (Finset.sum_filter_add_sum_filter_not S_all
      (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0) f).symm
  let ℰ_sq' := S_pos.filter (fun u => ¬ ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ w₁ + u)
  have hsplit2 : (∑ u ∈ S_pos, f u) = (∑ u ∈ 𝒢, f u) + (∑ u ∈ ℰ_sq', f u) :=
    (Finset.sum_filter_add_sum_filter_not S_pos
      (fun u => ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ w₁ + u) f).symm
  -- Bound `|∑_{ℰ₀} f|`:
  have hE0_bound : |∑ u ∈ ℰ₀, f u| ≤
      sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m := by
    have h1 : |∑ u ∈ ℰ₀, f u| ≤ (ℰ₀.card : ℝ) := by
      calc |∑ u ∈ ℰ₀, f u| ≤ ∑ u ∈ ℰ₀, |f u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ ℰ₀, (1 : ℝ) := Finset.sum_le_sum fun u _ => hf_le u
        _ = (ℰ₀.card : ℝ) := by simp
    have hsub : ℰ₀ ⊆ (polySpace m).filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0) := by
      intro u hu
      simp only [ℰ₀, S_all, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1.1, hu.2⟩
    have hcard : (ℰ₀.card : ℝ) ≤
        (((polySpace m).filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans h1 (le_trans hcard
      (lemma_2_2_zero_remainder_selberg_sieve w₁ hm hK₀ hK₀₁ hK₁))
  -- Bound `|∑_{ℰ_sq'} f|`:
  have hEsq_bound : |∑ u ∈ ℰ_sq', f u| ≤ 2 * (2 : ℝ) ^ (m - K₀) := by
    have h1 : |∑ u ∈ ℰ_sq', f u| ≤ (ℰ_sq'.card : ℝ) := by
      calc |∑ u ∈ ℰ_sq', f u| ≤ ∑ u ∈ ℰ_sq', |f u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ ℰ_sq', (1 : ℝ) := Finset.sum_le_sum fun u _ => hf_le u
        _ = (ℰ_sq'.card : ℝ) := by simp
    have hsub : ℰ_sq' ⊆ (Finset.Icc K₀ K₁).biUnion (fun k =>
        (primeShell k).biUnion (fun p =>
          (polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u))) := by
      intro u hu
      simp only [ℰ_sq', S_pos, S_all, Finset.mem_filter] at hu
      push Not at hu
      rcases hu.2 with ⟨p, hpW, hp2⟩
      simp only [primeWindow, Finset.mem_biUnion] at hpW
      rcases hpW with ⟨k, hk, hpk⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨k, hk, p, hpk, hu.1.1.1, hp2⟩
    have hcard_nat : ℰ_sq'.card ≤ ∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ primeShell k,
        ((polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u)).card := by
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      exact Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
    have hcard_r : (ℰ_sq'.card : ℝ) ≤ ∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ primeShell k,
        (((polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u)).card : ℝ) := by
      exact_mod_cast hcard_nat
    exact le_trans h1 (le_trans hcard_r (sum_card_sq_prime_dvd_le w₁ (by omega)))
  -- Rewrite `∑_{𝒢} f` via `ramare_good_sum_identity` and restore `p ∣ y`:
  have hG_eq : 𝒢 = S_all.filter (fun u =>
      omegaWindow K₀ K₁ (w₁ + u) ≠ 0 ∧ ∀ q ∈ primeWindow K₀ K₁, ¬ q ^ 2 ∣ w₁ + u) := by
    ext u; simp [𝒢, S_pos, and_assoc]
  have hG_id := ramare_good_sum_identity (M := M) (a := a) (B := B)
    hK₀ hK₁ hw₁ hw₁0 hε hwt_mul
  dsimp only at hG_id
  rw [← hG_eq] at hG_id
  let g_term : F2Poly → F2Poly → ℝ := fun p y =>
    ramareBeta K₀ K₁ B wt ε_sign y * psi M (a * modInv (p * y) M)
  have hg_le : ∀ p y : F2Poly, |g_term p y| ≤ 1 := by
    intro p y
    dsimp [g_term]
    rw [abs_mul, abs_psi, mul_one]
    exact abs_ramareBeta_le_one hwt_le hε y
  -- For each `(k, p)`, `{y ∈ box : ¬ p ∣ y}` + `{y ∈ box : p ∣ y}` = `box`, and restricting
  -- `box` to `IsCoprime y M` does not change the sum since `ramareBeta = 0` when `¬ IsCoprime y B`:
  have hrestore : ∀ k ∈ Finset.Icc K₀ K₁, ∀ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
      (∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => ¬ p ∣ y), g_term p y) =
      (∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M), g_term p y) -
      (∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y), g_term p y) := by
    intro k _ p _
    have hfull := Finset.sum_filter_add_sum_filter_not
      (ultrametricBox (w₁ /ₘ p) (m - k)) (fun y => p ∣ y) (g_term p)
    have hcop_eq : ∑ y ∈ ultrametricBox (w₁ /ₘ p) (m - k), g_term p y =
        ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
          g_term p y := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnotB : ¬ IsCoprime y B := fun hyB => hnot ⟨hy, hBM y hyB⟩
      dsimp [g_term, ramareBeta]
      simp [hnotB]
    rw [hcop_eq] at hfull
    linarith
  have hdiag_bound :
      (∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
        |∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y), g_term p y|) ≤
      2 * (2 : ℝ) ^ (m - K₀) := by
    refine le_trans ?_ (sum_card_sq_prime_dvd_le (K₀ := K₀) (K₁ := K₁) w₁ (by omega))
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)) ?_
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp_mon, _, _⟩ := mem_primeShell_iff.mp hp
    have h1 : |∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y), g_term p y| ≤
        (((ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y)).card : ℝ) := by
      calc |∑ y ∈ _, g_term p y| ≤ ∑ y ∈ _, |g_term p y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ _, (1 : ℝ) := Finset.sum_le_sum fun y _ => hg_le p y
        _ = _ := by simp
    refine le_trans h1 ?_
    have hcard_le : ((ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y)).card ≤
        ((polySpace m).filter (fun u => p ^ 2 ∣ w₁ + u)).card := by
      refine Finset.card_le_card_of_injOn (fun y => w₁ + p * y) ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
        refine ⟨(shifted_cofactor_mem_iff w₁ (by omega) (by omega) hp y).mp hy.1, ?_⟩
        rcases hy.2 with ⟨c, rfl⟩
        rw [poly_add_cancel_left]
        exact ⟨c, by ring⟩
      · intro y₁ _ y₂ _ heq
        exact mul_left_cancel₀ hp_mon.ne_zero (add_left_cancel heq)
    exact_mod_cast hcard_le
  -- Combine triangle inequalities:
  have hG_bound : |∑ u ∈ 𝒢, f u| ≤
      2 * (2 : ℝ) ^ (m - K₀) +
      ∑ k ∈ Finset.Icc K₀ K₁,
        |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
            g_term p y| := by
    rw [hG_id]
    have hsum_k : ∀ k ∈ Finset.Icc K₀ K₁,
        (∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => ¬ p ∣ y), g_term p y) =
        (∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
            g_term p y) -
        (∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y), g_term p y) := by
      intro k hk
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (hrestore k hk)
    rw [Finset.sum_congr rfl hsum_k, Finset.sum_sub_distrib]
    have htri_sub :
        |(∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
            ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
              g_term p y) -
          (∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
            ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y),
              g_term p y)| ≤
        |∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
            ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
              g_term p y| +
        |∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
            ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y),
              g_term p y| := by
      rw [sub_eq_add_neg]
      exact le_trans (abs_add_le _ _) (by rw [abs_neg])
    have htri1 := Finset.abs_sum_le_sum_abs
      (fun k => ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
        ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M), g_term p y)
      (Finset.Icc K₀ K₁)
    have htri2 : |∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
        ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y), g_term p y| ≤
        ∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ B),
          |∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => p ∣ y), g_term p y| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    linarith
  rw [hsplit1, hsplit2]
  have htri_top : |(∑ u ∈ ℰ₀, f u) + ((∑ u ∈ 𝒢, f u) + (∑ u ∈ ℰ_sq', f u))| ≤
      |∑ u ∈ ℰ₀, f u| + |∑ u ∈ 𝒢, f u| + |∑ u ∈ ℰ_sq', f u| := by
    linarith [abs_add_le (∑ u ∈ ℰ₀, f u) ((∑ u ∈ 𝒢, f u) + (∑ u ∈ ℰ_sq', f u)),
      abs_add_le (∑ u ∈ 𝒢, f u) (∑ u ∈ ℰ_sq', f u)]
  linarith

/-! ## Section 3: Proof of Theorem 1.1 (`thm:main-quarter`) -/

private theorem ultrametricBox_X_pow_div_prime {m k : ℕ} {p : F2Poly}
    (hk_le : k ≤ m) (hp : p ∈ primeShell k) :
    ultrametricBox ((X ^ m : F2Poly) /ₘ p) (m - k) = monicShell (m - k) := by
  obtain ⟨hp_mon, hp_deg, _⟩ := mem_primeShell_iff.mp hp
  have hq_deg : ((X ^ m : F2Poly) /ₘ p).natDegree = m - k := by
    rw [Polynomial.natDegree_divByMonic (X ^ m) hp_mon, natDegree_X_pow, hp_deg]
  have hq_mon : ((X ^ m : F2Poly) /ₘ p).Monic := by
    refine monic_of_ne_zero fun hz => ?_
    have hdiv := Polynomial.modByMonic_add_div (X ^ m) p
    rw [hz, mul_zero, add_zero] at hdiv
    have hlt := Polynomial.degree_modByMonic_lt (X ^ m) hp_mon
    rw [hdiv, degree_X_pow, degree_eq_natDegree hp_mon.ne_zero, hp_deg] at hlt
    have hnat : m < k := WithBot.coe_lt_coe.mp hlt
    omega
  have hq_shell : (X ^ m : F2Poly) /ₘ p ∈ monicShell (m - k) :=
    mem_monicShell_iff.mpr ⟨hq_mon, hq_deg⟩
  rcases Finset.mem_image.mp hq_shell with ⟨u, hu, heq⟩
  apply ultrametricBox_eq_of_add_mem
  have halg : (X ^ m : F2Poly) /ₘ p + X ^ (m - k) = u := by
    rw [← heq]
    calc (X ^ (m - k) + u) + X ^ (m - k)
        = (X ^ (m - k) + X ^ (m - k)) + u := by ring
      _ = u := by rw [poly_add_self, zero_add]
  rwa [halg]

/-- Exponent saving `-(k / 4) + (d_M - 2 m_Y) / (4 s₀) ≤ -(ε₀ / 40) k` in both regimes
(`m_Y = ⌊d_M / 3⌋` and `m_Y = m - k`) of **Theorem 1.1**. -/
private theorem quarter_root_single_k_exponent {m d_M k : ℕ} {ε₀ : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2) (hm : 100 ≤ m)
    (hdM_lb : m ≤ d_M) (hdM_ub : (d_M : ℝ) ≤ (4 - ε₀) * (m : ℝ))
    (hk_pos : 1 ≤ k) (hk_ub : (k : ℝ) ≤ (ε₀ / 72) * (m : ℝ)) :
    let m_Y := min (m - k) (d_M / 3)
    let s₀ := (d_M - 1 + k) / (2 * k)
    3 ≤ s₀ ∧ (2 * s₀ - 1) * k < d_M ∧
    -(k : ℝ) / 4 + ((d_M : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤ -(ε₀ / 40) * (k : ℝ) := by
  intro m_Y s₀
  have hk_le_m36 : 36 * k ≤ m := by
    have hr : 36 * (k : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hr
  have hs₀_ge3 : 3 ≤ s₀ := by
    dsimp [s₀]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]
    omega
  have hks_lt : (2 * s₀ - 1) * k < d_M := by
    have hmul : 2 * k * s₀ ≤ d_M - 1 + k := Nat.mul_div_le (d_M - 1 + k) (2 * k)
    rw [Nat.sub_mul, one_mul, show 2 * s₀ * k = 2 * k * s₀ by ring]
    omega
  have hdM_le_2sk : d_M ≤ (2 * s₀ + 1) * k := by
    have hlt : d_M - 1 + k < 2 * k * (s₀ + 1) :=
      Nat.lt_mul_div_succ (d_M - 1 + k) (by omega : 0 < 2 * k)
    have hrew : 2 * k * (s₀ + 1) = (2 * s₀ + 1) * k + k := by ring
    rw [hrew] at hlt
    omega
  have h4s_lb : 2 * ((d_M : ℝ) - (k : ℝ)) ≤ 4 * (s₀ : ℝ) * (k : ℝ) := by
    have hcast : (d_M : ℝ) ≤ (2 * (s₀ : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hdM_le_2sk
    linarith
  have hs_pos : (0 : ℝ) < 4 * (s₀ : ℝ) := by positivity
  have hk_r_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hdM_r_lb : (100 : ℝ) ≤ (d_M : ℝ) := by exact_mod_cast (by omega : 100 ≤ d_M)
  have hm_r_le_dM : (m : ℝ) ≤ (d_M : ℝ) := by exact_mod_cast hdM_lb
  refine ⟨hs₀_ge3, hks_lt, ?_⟩
  rcases le_total (d_M / 3) (m - k) with hcase1 | hcase2
  · -- Case 1: `m_Y = d_M / 3`:
    have hmY_eq : m_Y = d_M / 3 := Nat.min_eq_right hcase1
    have hnum_le : (d_M : ℝ) - 2 * (m_Y : ℝ) ≤ (7 / 20 : ℝ) * (d_M : ℝ) := by
      have h3mY : d_M - 2 ≤ 3 * m_Y := by rw [hmY_eq]; omega
      have hcast : ((d_M - 2 : ℕ) : ℝ) ≤ 3 * (m_Y : ℝ) := by exact_mod_cast h3mY
      rw [Nat.cast_sub (by omega : 2 ≤ d_M)] at hcast
      push_cast at hcast
      linarith
    have h4sk_dM : (7 / 4 : ℝ) * (d_M : ℝ) ≤ 4 * (s₀ : ℝ) * (k : ℝ) := by
      have hk_m : 36 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_m36
      linarith
    have hdiv_le : ((d_M : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤ (1 / 5 : ℝ) * (k : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      calc (d_M : ℝ) - 2 * (m_Y : ℝ)
          ≤ (7 / 20 : ℝ) * (d_M : ℝ) := hnum_le
        _ = (1 / 5 : ℝ) * ((7 / 4 : ℝ) * (d_M : ℝ)) := by ring
        _ ≤ (1 / 5 : ℝ) * (4 * (s₀ : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left h4sk_dM (by norm_num)
        _ = (1 / 5 : ℝ) * (k : ℝ) * (4 * (s₀ : ℝ)) := by ring
    nlinarith
  · -- Case 2: `m_Y = m - k`:
    have hmY_eq : m_Y = m - k := Nat.min_eq_left hcase2
    have hnum_le : (d_M : ℝ) - 2 * (m_Y : ℝ) ≤
        (1 / 2 - ε₀ / 16) * ((d_M : ℝ) - (k : ℝ)) := by
      rw [hmY_eq, Nat.cast_sub (by omega : k ≤ m)]
      have h1 : (0 : ℝ) ≤ (1 / 2 + ε₀ / 16) * ((4 - ε₀) * (m : ℝ) - (d_M : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : (5 / 2 - ε₀ / 16) * (k : ℝ) ≤ (5 / 2) * ((ε₀ / 72) * (m : ℝ)) := by
        calc (5 / 2 - ε₀ / 16) * (k : ℝ)
            ≤ (5 / 2) * (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (5 / 2) * ((ε₀ / 72) * (m : ℝ)) := mul_le_mul_of_nonneg_left hk_ub (by norm_num)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h3 : (0 : ℝ) ≤ ε₀ ^ 2 * (m : ℝ) := by positivity
      nlinarith
    have hdiv_le : ((d_M : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤
        (1 / 4 - ε₀ / 32) * (k : ℝ) := by
      rw [div_le_iff₀ hs_pos]
      calc (d_M : ℝ) - 2 * (m_Y : ℝ)
          ≤ (1 / 2 - ε₀ / 16) * ((d_M : ℝ) - (k : ℝ)) := hnum_le
        _ = (1 / 4 - ε₀ / 32) * (2 * ((d_M : ℝ) - (k : ℝ))) := by ring
        _ ≤ (1 / 4 - ε₀ / 32) * (4 * (s₀ : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left h4s_lb (by linarith)
        _ = (1 / 4 - ε₀ / 32) * (k : ℝ) * (4 * (s₀ : ℝ)) := by ring
    nlinarith

open Classical in
/-- Single-`k` prime-bilinear bound inside the asymptotic proof of **Theorem 1.1**. -/
private theorem quarter_root_single_k_bound {m d_M K₀ K₁ k : ℕ} {ε₀ : ℝ}
    {M a G₀ : F2Poly} {wt : F2Poly → ℝ} {ε_sign : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2) (hm100 : 100 ≤ m)
    (hdM_lb : m ≤ d_M) (hdM_ub : (d_M : ℝ) ≤ (4 - ε₀) * (m : ℝ))
    (hM : M ∈ monicShell d_M) (ha : IsCoprime a M)
    (hwt_le : ∀ x, |wt x| ≤ 1) (hε : |ε_sign| = 1)
    (hK₀_ge2 : 2 ≤ K₀) (hK₁_le_m4 : K₁ ≤ m / 4)
    (hK₀_lb_r : (200 / ε₀) * Real.logb 2 (m : ℝ) ≤ (K₀ : ℝ))
    (hK₁_ub_r : (K₁ : ℝ) ≤ (ε₀ / 72) * (m : ℝ))
    (hk : k ∈ Finset.Icc K₀ K₁) :
    |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M * G₀),
      ∑ y ∈ (ultrametricBox ((X ^ m : F2Poly) /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
        ramareBeta K₀ K₁ (M * G₀) wt ε_sign y * psi M (a * modInv (p * y) M)| ≤
      10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m := by
  rw [Finset.mem_Icc] at hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : 1 ≤ k := by omega
  have hk_le_m : k ≤ m := by omega
  let 𝒬 := (primeShell k).filter (fun p => ¬ p ∣ M * G₀)
  let Y_sub := (monicShell (m - k)).filter (fun y => IsCoprime y M)
  have hbox_indep : ∀ p ∈ 𝒬,
      (ultrametricBox ((X ^ m : F2Poly) /ₘ p) (m - k)).filter (fun y => IsCoprime y M) =
        Y_sub := by
    intro p hp
    rw [ultrametricBox_X_pow_div_prime hk_le_m (Finset.mem_filter.mp hp).1]
  rw [Finset.sum_congr rfl fun p hp => by rw [hbox_indep p hp]]
  let m_Y := min (m - k) (d_M / 3)
  let s₀ := (d_M - 1 + k) / (2 * k)
  have hk_r_ub : (k : ℝ) ≤ (ε₀ / 72) * (m : ℝ) :=
    le_trans (by exact_mod_cast hk.2 : (k : ℝ) ≤ (K₁ : ℝ)) hK₁_ub_r
  obtain ⟨hs₀_ge3, hks_lt, hexp_k⟩ :=
    quarter_root_single_k_exponent hε_pos hε_ub hm100 hdM_lb hdM_ub hk_pos hk_r_ub
  have h𝒬_sub : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M) := by
    intro p hp
    simp only [𝒬, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, fun hpM => hp.2 (dvd_mul_of_dvd_left hpM G₀)⟩
  let βC : F2Poly → ℂ := fun y => ((ramareBeta K₀ K₁ (M * G₀) wt ε_sign y : ℝ) : ℂ)
  have hcast_norm :
      |∑ p ∈ 𝒬, ∑ y ∈ Y_sub,
        ramareBeta K₀ K₁ (M * G₀) wt ε_sign y * psi M (a * modInv (p * y) M)| =
      ‖∑ p ∈ 𝒬, (1 : ℂ) * ∑ y ∈ Y_sub, βC y * psiC M (a * modInv (p * y) M)‖ := by
    have hc : (((∑ p ∈ 𝒬, ∑ y ∈ Y_sub,
        ramareBeta K₀ K₁ (M * G₀) wt ε_sign y * psi M (a * modInv (p * y) M) : ℝ)) : ℂ) =
        ∑ p ∈ 𝒬, (1 : ℂ) * ∑ y ∈ Y_sub, βC y * psiC M (a * modInv (p * y) M) := by
      simp [βC, psiC]
    rw [← hc, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast_norm]
  have hmb := multi_box_prime_bilinear_bound (d_M := d_M) (k := k) (s₀ := s₀)
    (m_Y := m_Y) (L := m - k) (c₀ := X ^ (m - k))
    (α := fun _ => (1 : ℂ)) (β := βC)
    (by omega : 6 ≤ d_M) hM ha hk_pos (by omega : 2 ≤ s₀) hks_lt
    (by dsimp [m_Y]; omega : 1 ≤ m_Y) (by dsimp [m_Y]; omega : 3 * m_Y ≤ d_M)
    (Nat.min_le_left _ _) h𝒬_sub (Finset.Subset.refl Y_sub)
    (fun _ _ => by simp)
    (fun y _ => by
      dsimp only [βC]; rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_ramareBeta_le_one hwt_le hε y)
  refine le_trans hmb ?_
  have h2s_le : ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 5 * (m : ℝ) := by
    have h1 : ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 * s₀ : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * s₀)) (by norm_num)
    rw [Real.rpow_one] at h1
    have h2s_nat : 2 * s₀ ≤ d_M + k := by
      have hmul : 2 * k * s₀ ≤ d_M - 1 + k := Nat.mul_div_le (d_M - 1 + k) (2 * k)
      have : 2 * s₀ ≤ 2 * k * s₀ := by nlinarith
      omega
    have h2s_r : ((2 * s₀ : ℕ) : ℝ) ≤ (d_M : ℝ) + (k : ℝ) := by exact_mod_cast h2s_nat
    linarith
  have h6m_le : ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) ≤ 2 * (m : ℝ) := by
    have hmY_le_m : m_Y ≤ m := le_trans (Nat.min_le_left _ _) (Nat.sub_le m k)
    have hpoly : (6 + m_Y ^ 4 : ℕ) ≤ 2 * m ^ 4 := by
      have : m_Y ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hmY_le_m 4
      have : 6 ≤ m ^ 4 := le_trans (by norm_num : 6 ≤ 100 ^ 4) (Nat.pow_le_pow_left hm100 4)
      omega
    have hs3 : (3 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge3
    have hexp_le : 1 / (4 * (s₀ : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ)))
        ≤ ((2 * m ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpoly) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ 2 * m ^ 4)) hexp_le)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) := by
          push_cast
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (m : ℝ) 4,
            ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ 2 * (m : ℝ) := by
          have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hQ_le : (𝒬.card : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) := by
    have hcard : (𝒬.card : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : 𝒬.card ≤ (monicShell k).card :=
        le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
      rw [card_monicShell] at h1
      exact_mod_cast h1
    calc (𝒬.card : ℝ) ^ (3 / 4 : ℝ)
        ≤ ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by norm_num)
      _ = (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast 2 k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  have h2_prod : (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) *
      ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) ≤
      (m : ℝ) ^ (-5 : ℝ) * (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast 2 (m - k), ← Real.rpow_natCast 2 d_M,
      ← Real.rpow_natCast 2 (2 * m_Y), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Nat.cast_sub hk_le_m]
    push_cast
    have hexp_all : ((m : ℝ) - (k : ℝ) + 3 / 4 * (k : ℝ)) +
        ((d_M : ℝ) - 2 * (m_Y : ℝ)) * (1 / (4 * (s₀ : ℝ))) ≤
        (m : ℝ) + (-5 * Real.logb 2 (m : ℝ)) := by
      have hk_ge_K₀ : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hεk : -(ε₀ / 40) * (k : ℝ) ≤ -5 * Real.logb 2 (m : ℝ) := by
        have h1 : (200 : ℝ) * Real.logb 2 (m : ℝ) ≤ ε₀ * (K₀ : ℝ) := by
          rwa [div_mul_eq_mul_div, div_le_iff₀ hε_pos, mul_comm (K₀ : ℝ)] at hK₀_lb_r
        have h2 : ε₀ * (K₀ : ℝ) ≤ ε₀ * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge_K₀ (le_of_lt hε_pos)
        have h3 : -(ε₀ / 40) * (k : ℝ) = -(ε₀ * (k : ℝ)) / 40 := by ring
        linarith
      have hrew : ((d_M : ℝ) - 2 * (m_Y : ℝ)) * (1 / (4 * (s₀ : ℝ))) =
          ((d_M : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) := by ring
      change -(k : ℝ) / 4 + ((d_M : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) ≤
        -(ε₀ / 40) * (k : ℝ) at hexp_k
      linarith
    calc (2 : ℝ) ^ (((m : ℝ) - (k : ℝ) + 3 / 4 * (k : ℝ)) +
            ((d_M : ℝ) - 2 * (m_Y : ℝ)) * (1 / (4 * (s₀ : ℝ))))
        ≤ (2 : ℝ) ^ ((m : ℝ) + (-5 * Real.logb 2 (m : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_all
      _ = (m : ℝ) ^ (-5 : ℝ) * (2 : ℝ) ^ m := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
            two_rpow_neg_mul_logb (by omega : 2 ≤ m) 5, mul_comm]
  calc (2 : ℝ) ^ (m - k) * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
        (𝒬.card : ℝ) ^ (3 / 4 : ℝ) *
        ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ)))
      ≤ (2 : ℝ) ^ (m - k) * (5 * (m : ℝ)) * (2 * (m : ℝ)) *
        (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) *
        ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) := by gcongr
    _ = 10 * (m : ℝ) ^ 2 *
        ((2 : ℝ) ^ (m - k) * (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ)) *
          ((2 : ℝ) ^ d_M / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ)))) := by ring
    _ ≤ 10 * (m : ℝ) ^ 2 * ((m : ℝ) ^ (-5 : ℝ) * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left h2_prod (by positivity)
    _ ≤ 10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m := by
        have hm_pow : (m : ℝ) ^ 2 * (m : ℝ) ^ (-5 : ℝ) ≤ (m : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_add hm_pos]
          exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]

private theorem quarter_root_window_params {m : ℕ} {ε₀ : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2)
    (hm_lt : Nat.ceil ((200000 / ε₀ ^ 2) ^ 2) + 100 ≤ m) :
    let K₀ : ℕ := Nat.ceil ((200 / ε₀) * Real.logb 2 (m : ℝ))
    let K₁ : ℕ := Nat.floor ((ε₀ / 72) * (m : ℝ))
    2 ≤ K₀ ∧ K₀ < K₁ ∧ K₁ ≤ m / 4 ∧
    (200 / ε₀) * Real.logb 2 (m : ℝ) ≤ (K₀ : ℝ) ∧
    (K₀ : ℝ) ≤ (201 / ε₀) * Real.logb 2 (m : ℝ) ∧
    (ε₀ / 144) * (m : ℝ) ≤ (K₁ : ℝ) ∧
    (K₁ : ℝ) ≤ (ε₀ / 72) * (m : ℝ) := by
  intro K₀ K₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two (by omega)
  have hsqrt_lb : 200000 / ε₀ ^ 2 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hm_ge_sq : (200000 / ε₀ ^ 2) ^ 2 ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _)
        (by exact_mod_cast (by omega : Nat.ceil ((200000 / ε₀ ^ 2) ^ 2) ≤ m))
    have hsq_m : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    rw [← hsq_m] at hm_ge_sq
    nlinarith [show (0 : ℝ) < 200000 / ε₀ ^ 2 by positivity,
      show (0 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) by positivity]
  have hsq_m : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
    rw [← Real.rpow_add hm_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hlog_ub : Real.logb 2 (m : ℝ) ≤ (ε₀ ^ 2 / 50000) * (m : ℝ) := by
    have h1 := logb_two_le_four_sqrt (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ (m : ℝ))
    have h2 : (200000 / ε₀ ^ 2) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
      calc (200000 / ε₀ ^ 2) * (m : ℝ) ^ (1 / 2 : ℝ)
          ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_lb (by positivity)
        _ = (m : ℝ) := hsq_m
    have hε2_pos : 0 < ε₀ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    have h3 : 200000 * (m : ℝ) ^ (1 / 2 : ℝ) ≤ ε₀ ^ 2 * (m : ℝ) := by
      rwa [div_mul_eq_mul_div, div_le_iff₀ hε2_pos, mul_comm (m : ℝ)] at h2
    linarith
  have hK₀_lb_r : (200 / ε₀) * Real.logb 2 (m : ℝ) ≤ (K₀ : ℝ) := Nat.le_ceil _
  have hK₀_ub_r : (K₀ : ℝ) ≤ (201 / ε₀) * Real.logb 2 (m : ℝ) := by
    have hlt1 : (K₀ : ℝ) < (200 / ε₀) * Real.logb 2 (m : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1_le_ε : (1 : ℝ) ≤ (1 / ε₀) * Real.logb 2 (m : ℝ) := by
      rw [one_div_mul_eq_div, one_le_div hε_pos]
      have h2_log : (2 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]
        norm_num; exact_mod_cast (by omega : 4 ≤ m)
      linarith
    have hadd : (200 / ε₀) * Real.logb 2 (m : ℝ) + (1 / ε₀) * Real.logb 2 (m : ℝ) =
        (201 / ε₀) * Real.logb 2 (m : ℝ) := by ring
    linarith
  have hK₁_ub_r : (K₁ : ℝ) ≤ (ε₀ / 72) * (m : ℝ) := Nat.floor_le (by positivity)
  have hK₁_lb_r : (ε₀ / 144) * (m : ℝ) ≤ (K₁ : ℝ) := by
    have hgt : (ε₀ / 72) * (m : ℝ) - 1 < (K₁ : ℝ) := Nat.sub_one_lt_floor _
    have hm_huge : (144 : ℝ) ≤ (m : ℝ) * ε₀ := by
      have h50000 : (50000 : ℝ) ≤ 200000 / ε₀ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hsqrt2 : (50000 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := le_trans h50000 hsqrt_lb
      have hm_prod : (50000 : ℝ) * (200000 / ε₀ ^ 2) ≤ (m : ℝ) := by
        calc (50000 : ℝ) * (200000 / ε₀ ^ 2)
            ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul hsqrt2 hsqrt_lb (by positivity) (by positivity)
          _ = (m : ℝ) := hsq_m
      have hmul_ε : (50000 : ℝ) * (200000 / ε₀) ≤ (m : ℝ) * ε₀ := by
        have := mul_le_mul_of_nonneg_right hm_prod (le_of_lt hε_pos)
        calc (50000 : ℝ) * (200000 / ε₀)
            = (50000 : ℝ) * (200000 / ε₀ ^ 2) * ε₀ := by field_simp [ne_of_gt hε_pos]
          _ ≤ (m : ℝ) * ε₀ := this
      have hdiv2 : 200000 / 2 ≤ 200000 / ε₀ := by
        rw [div_le_div_iff₀ (by norm_num) hε_pos]; linarith
      nlinarith
    have h1_le : (1 : ℝ) ≤ (ε₀ / 144) * (m : ℝ) := by
      have : (ε₀ / 144) * (m : ℝ) = ((m : ℝ) * ε₀) / 144 := by ring
      linarith
    linarith
  have hK₀_ge2 : 2 ≤ K₀ := by
    have hr : (100 : ℝ) ≤ (K₀ : ℝ) := by
      have : (100 : ℝ) ≤ 200 / ε₀ := by rw [le_div_iff₀ hε_pos]; linarith
      nlinarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (K₀ : ℝ))
  have hK₀₁ : K₀ < K₁ := by
    have hr : (K₀ : ℝ) < (K₁ : ℝ) := by
      have h1 : (201 / ε₀) * Real.logb 2 (m : ℝ) ≤ (201 / 50000) * (ε₀ * (m : ℝ)) := by
        calc (201 / ε₀) * Real.logb 2 (m : ℝ)
            ≤ (201 / ε₀) * ((ε₀ ^ 2 / 50000) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_ub (by positivity)
          _ = (201 / 50000) * (ε₀ * (m : ℝ)) := by field_simp [ne_of_gt hε_pos]
      have h2 : (201 / 50000 : ℝ) * (ε₀ * (m : ℝ)) < (1 / 144 : ℝ) * (ε₀ * (m : ℝ)) :=
        mul_lt_mul_of_pos_right (by norm_num) (by positivity : 0 < ε₀ * (m : ℝ))
      have h3 : (1 / 144 : ℝ) * (ε₀ * (m : ℝ)) = (ε₀ / 144) * (m : ℝ) := by ring
      linarith
    exact_mod_cast hr
  have hK₁_le_m4 : K₁ ≤ m / 4 := by
    have hr : 4 * (K₁ : ℝ) ≤ (m : ℝ) := by nlinarith
    have hn : 4 * K₁ ≤ m := by exact_mod_cast hr
    omega
  exact ⟨hK₀_ge2, hK₀₁, hK₁_le_m4, hK₀_lb_r, hK₀_ub_r, hK₁_lb_r, hK₁_ub_r⟩

open Classical in
/-- Master Theorem 1.1 bound on `shiftedWeightedSum m (X ^ m) M a (M * G₀) wt` for any
Ramaré-multiplicative weight `(wt, ε_sign)` (`wt ≡ 1` or `wt = polyMu`). -/
private theorem quarter_root_shifted_wt_bound {ε₀ : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2) :
    let m₀ : ℕ := Nat.ceil ((200000 / ε₀ ^ 2) ^ 2) + 100
    let C : ℝ := (m₀ : ℝ) + sieveConst * (30000 / ε₀ ^ 2) + 14
    ∀ {m d_M : ℕ} {M a G₀ : F2Poly} {wt : F2Poly → ℝ} {ε_sign : ℝ},
      2 ≤ m → m ≤ d_M → (d_M : ℝ) ≤ (4 - ε₀) * (m : ℝ) →
      M ∈ monicShell d_M → IsCoprime a M → G₀ ≠ 0 →
      (∀ x, |wt x| ≤ 1) → |ε_sign| = 1 →
      (∀ p : F2Poly, Irreducible p → ∀ y : F2Poly, y ≠ 0 → ¬ p ∣ y →
        wt (p * y) = ε_sign * wt y) →
      |shiftedWeightedSum m (X ^ m) M a (M * G₀) wt| ≤
        C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
  intro m₀ C m d_M M a G₀ wt ε_sign hm hdM_lb hdM_ub hM ha _hG₀ hwt_le hε hwt_mul
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two hm
  have hC_extra_nn : 0 ≤ sieveConst * (30000 / ε₀ ^ 2) + 14 := by
    have := sieveConst_pos; positivity
  -- Case A: Bounded `m < m₀`:
  by_cases hm_lt : m < m₀
  · have htriv : |shiftedWeightedSum m (X ^ m) M a (M * G₀) wt| ≤ (2 : ℝ) ^ m := by
      unfold shiftedWeightedSum
      calc |∑ u ∈ _, wt (X ^ m + u) * psi M (a * modInv (X ^ m + u) M)|
          ≤ ∑ u ∈ (polySpace m).filter (fun u => IsCoprime (X ^ m + u) (M * G₀)),
              |wt (X ^ m + u) * psi M (a * modInv (X ^ m + u) M)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ (polySpace m).filter (fun u => IsCoprime (X ^ m + u) (M * G₀)), (1 : ℝ) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [abs_mul, abs_psi, mul_one]; exact hwt_le _
        _ ≤ ((polySpace m).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast Finset.card_filter_le _ _
        _ = (2 : ℝ) ^ m := by rw [card_polySpace, Nat.cast_pow, Nat.cast_ofNat]
    have hm_le_m₀ : (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (le_of_lt hm_lt)
    have h1_le : (1 : ℝ) ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hm_pos]
      have : (m : ℝ) ≤ (m₀ : ℝ) * Real.logb 2 (m : ℝ) := by nlinarith
      dsimp [C]; nlinarith
    calc |shiftedWeightedSum m (X ^ m) M a (M * G₀) wt|
        ≤ 1 * (2 : ℝ) ^ m := by linarith
      _ ≤ (C * (Real.logb 2 (m : ℝ) / (m : ℝ))) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
  -- Case B: Asymptotic regime `m ≥ m₀`:
  push Not at hm_lt
  have hm100 : 100 ≤ m := by dsimp [m₀] at hm_lt; omega
  let K₀ : ℕ := Nat.ceil ((200 / ε₀) * Real.logb 2 (m : ℝ))
  let K₁ : ℕ := Nat.floor ((ε₀ / 72) * (m : ℝ))
  obtain ⟨hK₀_ge2, hK₀₁, hK₁_le_m4, hK₀_lb_r, hK₀_ub_r, hK₁_lb_r, hK₁_ub_r⟩ :=
    quarter_root_window_params hε_pos hε_ub hm_lt
  change 2 ≤ K₀ at hK₀_ge2
  change K₀ < K₁ at hK₀₁
  change K₁ ≤ m / 4 at hK₁_le_m4
  change (200 / ε₀) * Real.logb 2 (m : ℝ) ≤ (K₀ : ℝ) at hK₀_lb_r
  change (K₀ : ℝ) ≤ (201 / ε₀) * Real.logb 2 (m : ℝ) at hK₀_ub_r
  change (ε₀ / 144) * (m : ℝ) ≤ (K₁ : ℝ) at hK₁_lb_r
  change (K₁ : ℝ) ≤ (ε₀ / 72) * (m : ℝ) at hK₁_ub_r
  -- Apply `ramare_shifted_decomposition` with `w₁ = X ^ m`, `B = M * G₀`:
  have hdecomp := ramare_shifted_decomposition (M := M) (a := a) (B := M * G₀)
    (w₁ := X ^ m) (wt := wt) (ε_sign := ε_sign)
    (by omega : 16 ≤ m) hK₀_ge2 hK₀₁ hK₁_le_m4
    (by rw [natDegree_X_pow]) (monic_X_pow m).ne_zero
    (fun y hy => (IsCoprime.mul_right_iff.mp hy).1)
    hwt_le hε (fun p hp => hwt_mul p (mem_primeWindow_props hp).2.1)
  -- Bound the sieve term, square-factor term, and each `k ∈ Icc K₀ K₁` bilinear sum:
  have hsieve_term : sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m ≤
      (sieveConst * (30000 / ε₀ ^ 2)) * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
    have hK₁_pos : 0 < (K₁ : ℝ) := lt_of_lt_of_le (by positivity) hK₁_lb_r
    have hrat : (K₀ : ℝ) / (K₁ : ℝ) ≤
        (30000 / ε₀ ^ 2) * (Real.logb 2 (m : ℝ) / (m : ℝ)) := by
      calc (K₀ : ℝ) / (K₁ : ℝ)
          ≤ ((201 / ε₀) * Real.logb 2 (m : ℝ)) / ((ε₀ / 144) * (m : ℝ)) := by
            exact div_le_div₀ (by positivity) hK₀_ub_r (by positivity) hK₁_lb_r
        _ = ((201 * 144) / ε₀ ^ 2) * (Real.logb 2 (m : ℝ) / (m : ℝ)) := by
            field_simp [ne_of_gt hε_pos, ne_of_gt hm_pos]
        _ ≤ (30000 / ε₀ ^ 2) * (Real.logb 2 (m : ℝ) / (m : ℝ)) := by
            gcongr; norm_num
    have hsc := le_of_lt sieveConst_pos
    calc sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m
        ≤ sieveConst * ((30000 / ε₀ ^ 2) * (Real.logb 2 (m : ℝ) / (m : ℝ))) * (2 : ℝ) ^ m := by
          gcongr
      _ = _ := by ring
  have hsq_term : 4 * (2 : ℝ) ^ (m - K₀) ≤
      4 * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
    have h2sub : (2 : ℝ) ^ (m - K₀) ≤ (1 / (m : ℝ)) * (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast 2 (m - K₀), Nat.cast_sub (by omega : K₀ ≤ m),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, div_eq_inv_mul,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hK₀_log : Real.logb 2 (m : ℝ) ≤ (K₀ : ℝ) := by
        have : (1 : ℝ) ≤ 200 / ε₀ := by rw [one_le_div hε_pos]; linarith
        nlinarith
      calc (2 : ℝ) ^ (-(K₀ : ℝ))
          ≤ (2 : ℝ) ^ (-1 * Real.logb 2 (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / (m : ℝ) := by
            rw [two_rpow_neg_mul_logb hm 1, Real.rpow_neg (by positivity), Real.rpow_one, one_div]
    have h1m : 1 / (m : ℝ) ≤ Real.logb 2 (m : ℝ) / (m : ℝ) := by gcongr
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hk_term : ∀ k ∈ Finset.Icc K₀ K₁,
      |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M * G₀),
        ∑ y ∈ (ultrametricBox ((X ^ m : F2Poly) /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
          ramareBeta K₀ K₁ (M * G₀) wt ε_sign y * psi M (a * modInv (p * y) M)| ≤
      10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m :=
    fun _ hk => quarter_root_single_k_bound hε_pos hε_ub hm100 hdM_lb hdM_ub hM ha
      hwt_le hε hK₀_ge2 hK₁_le_m4 hK₀_lb_r hK₁_ub_r hk
  have hsum_k_bound :
      (∑ k ∈ Finset.Icc K₀ K₁,
        |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M * G₀),
          ∑ y ∈ (ultrametricBox ((X ^ m : F2Poly) /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
            ramareBeta K₀ K₁ (M * G₀) wt ε_sign y * psi M (a * modInv (p * y) M)|) ≤
      10 * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
    have hcard_Icc : ((Finset.Icc K₀ K₁).card : ℝ) ≤ (m : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : K₁ + 1 - K₀ ≤ m)
    calc ∑ k ∈ Finset.Icc K₀ K₁, _
        ≤ ∑ _k ∈ Finset.Icc K₀ K₁, (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum hk_term
      _ = ((Finset.Icc K₀ K₁).card : ℝ) * (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = 10 * (1 / (m : ℝ)) * (2 : ℝ) ^ m := by
          have hm_m2 : (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) = 1 / (m : ℝ) := by
            nth_rw 1 [← Real.rpow_one (m : ℝ)]
            rw [← Real.rpow_add hm_pos, show (1 : ℝ) + (-2 : ℝ) = -1 by norm_num,
              Real.rpow_neg_one, one_div]
          calc (m : ℝ) * (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m)
              = 10 * ((m : ℝ) * (m : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ m := by ring
            _ = 10 * (1 / (m : ℝ)) * (2 : ℝ) ^ m := by rw [hm_m2]
      _ ≤ 10 * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
          have h1 : 1 / (m : ℝ) ≤ Real.logb 2 (m : ℝ) / (m : ℝ) := by gcongr
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hm₀_nn : (0 : ℝ) ≤ (m₀ : ℝ) * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
    positivity
  dsimp [C]
  linarith

open Classical in
/-- **Theorem 1.1 (`thm:main-quarter`): Short incomplete Kloosterman sums down to the
quarter-root threshold.**
For every `ε₀ ∈ (0, 2]`, there exists `C(ε₀) > 0` such that for all `m ≥ 2`,
`m ≤ d_M ≤ (4 - ε₀) m`, `M ∈ ℳ_{d_M}`, `gcd(a, M) = 1`, and `0 ≠ G₀` with `deg G₀ ≤ m^2`:
`|S^{(m)}(M; a; G₀)| ≤ C(ε₀) · (log₂ m / m) · 2^m` and
`|S_μ^{(m)}(M; a; G₀)| ≤ C(ε₀) · (log₂ m / m) · 2^m`. -/
theorem thm_1_1_short_kloosterman_quarter_root {ε₀ : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m d_M : ℕ} {M a G₀ : F2Poly},
        2 ≤ m → m ≤ d_M → (d_M : ℝ) ≤ (4 - ε₀) * (m : ℝ) →
        M ∈ monicShell d_M → IsCoprime a M → G₀ ≠ 0 → G₀.natDegree ≤ m ^ 2 →
        |kloostermanSum m M a G₀| ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m ∧
        |mobiusKloostermanSum m M a G₀| ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
  let m₀ : ℕ := Nat.ceil ((200000 / ε₀ ^ 2) ^ 2) + 100
  let C : ℝ := (m₀ : ℝ) + sieveConst * (30000 / ε₀ ^ 2) + 14
  have hC_pos : 0 < C := by
    have := sieveConst_pos
    dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro m d_M M a G₀ hm hdM_lb hdM_ub hM ha hG₀ _hG₀_deg
  have hinj : ∀ u₁ ∈ polySpace m, ∀ u₂ ∈ polySpace m,
      (X ^ m : F2Poly) + u₁ = X ^ m + u₂ → u₁ = u₂ :=
    fun _ _ _ _ h => add_left_cancel h
  have hkloost_eq : kloostermanSum m M a G₀ =
      shiftedWeightedSum m (X ^ m) M a (M * G₀) (fun _ => 1) := by
    unfold kloostermanSum shiftedWeightedSum monicShell
    rw [Finset.filter_image, Finset.sum_image (fun u₁ hu₁ u₂ hu₂ =>
      hinj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1)]
    simp
  have hmob_eq : mobiusKloostermanSum m M a G₀ =
      shiftedWeightedSum m (X ^ m) M a (M * G₀) (fun x => (polyMu x : ℝ)) := by
    unfold mobiusKloostermanSum shiftedWeightedSum monicShell
    rw [Finset.filter_image, Finset.sum_image (fun u₁ hu₁ u₂ hu₂ =>
      hinj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1)]
  refine ⟨?_, ?_⟩
  · rw [hkloost_eq]
    exact quarter_root_shifted_wt_bound hε_pos hε_ub (ε_sign := 1) hm hdM_lb hdM_ub hM ha hG₀
      (fun _ => by norm_num) (by norm_num) (fun _ _ _ _ _ => by ring)
  · rw [hmob_eq]
    exact quarter_root_shifted_wt_bound hε_pos hε_ub (ε_sign := -1) hm hdM_lb hdM_ub hM ha hG₀
      abs_polyMu_le_one (by norm_num) (fun p hp y hy hnp => by
        rw [polyMu_mul_prime_of_not_dvd hp hy hnp]; push_cast; ring)

/-- Half-degree critical shell corollary of **Theorem 1.1** (`d_M ∈ {2m, 2m + 1}`, `ε₀ = 1`). -/
theorem thm_1_1_critical_shell :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m d_M : ℕ} {M a : F2Poly},
        2 ≤ m → (d_M = 2 * m ∨ d_M = 2 * m + 1) →
        M ∈ monicShell d_M → IsCoprime a M →
        |kloostermanSumBare m M a| ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m ∧
        |mobiusKloostermanSumBare m M a| ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
  obtain ⟨C, hC_pos, hmain⟩ := thm_1_1_short_kloosterman_quarter_root
    (ε₀ := 1) (by norm_num) (by norm_num)
  refine ⟨C, hC_pos, ?_⟩
  intro m d_M M a hm hdM hM ha
  have hdM_lb : m ≤ d_M := by omega
  have hdM_ub : (d_M : ℝ) ≤ (4 - 1 : ℝ) * (m : ℝ) := by
    have : d_M ≤ 3 * m := by omega
    have hcast : (d_M : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
    linarith
  exact hmain (G₀ := 1) hm hdM_lb hdM_ub hM ha one_ne_zero (by simp)

/-! ## Section 4: Proof of Theorem 1.2 (`thm:affine-shift`) -/

private theorem bucket_card_three_quarters_sum_le {Δ₀ k : ℕ}
    (bucket : F2Poly → Finset F2Poly)
    (hsum_card : ∑ H ∈ monicShell Δ₀, ((bucket H).card : ℝ) ≤ (2 : ℝ) ^ k) :
    ∑ H ∈ monicShell Δ₀, ((bucket H).card : ℝ) ^ (3 / 4 : ℝ) ≤
      (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ)) := by
  have hh := Real.rpow_sum_le_const_mul_sum_rpow (monicShell Δ₀)
    (fun H => ((bucket H).card : ℝ) ^ (3 / 4 : ℝ)) (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have habs_H : ∀ H : F2Poly,
      |((bucket H).card : ℝ) ^ (3 / 4 : ℝ)| = ((bucket H).card : ℝ) ^ (3 / 4 : ℝ) :=
    fun _ => abs_of_nonneg (by positivity)
  have hsimp_H : ∀ H : F2Poly,
      |((bucket H).card : ℝ) ^ (3 / 4 : ℝ)| ^ (4 / 3 : ℝ) = ((bucket H).card : ℝ) := by
    intro H
    rw [habs_H, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  simp_rw [hsimp_H, habs_H, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num] at hh
  rw [card_monicShell, Nat.cast_pow, Nat.cast_ofNat] at hh
  have hrhs_le : ((2 : ℝ) ^ Δ₀) ^ (1 / 3 : ℝ) * ∑ x ∈ monicShell Δ₀, ((bucket x).card : ℝ) ≤
      ((2 : ℝ) ^ Δ₀) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left hsum_card (by positivity)
  have h34 := Real.rpow_le_rpow (by positivity) (le_trans hh hrhs_le)
    (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hlhs_34 :
      ((∑ i ∈ monicShell Δ₀, ((bucket i).card : ℝ) ^ (3 / 4 : ℝ)) ^
        (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) =
      ∑ i ∈ monicShell Δ₀, ((bucket i).card : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => by positivity),
      show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hlhs_34, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast 2 Δ₀, ← Real.rpow_natCast 2 k,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h34
  convert h34 using 2
  ring

private theorem affine_fac_product_le {m Δ₀ k : ℕ}
    (hm : 100 ≤ m) (hk_pos : 1 ≤ k) (hk_ub : k ≤ m / 4)
    (hk_lb : 5 * (Δ₀ : ℝ) + 100 * Real.logb 2 (m : ℝ) ≤ (k : ℝ)) :
    let m_Y := (2 * m) / 3
    let s₀ := (2 * m - 1 + k) / (2 * k)
    ((2 : ℝ) ^ (m - k) * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
      ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
      ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ)))) *
      (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ)) ≤
    10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m := by
  intro m_Y s₀
  have hs₀_ge3 : 3 ≤ s₀ := by
    dsimp [s₀]; rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]; omega
  have hexp_ratio : ((2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ))) ≤ (1 / 5 : ℝ) * (k : ℝ) := by
    have h2m_le : 2 * m ≤ (2 * s₀ + 1) * k := by
      have hlt := Nat.lt_mul_div_succ (2 * m - 1 + k) (by omega : 0 < 2 * k)
      have hrew : 2 * k * (s₀ + 1) = (2 * s₀ + 1) * k + k := by ring
      dsimp [s₀] at hrew ⊢
      rw [hrew] at hlt; omega
    have h4sk_lb : (7 / 2 : ℝ) * (m : ℝ) ≤ 4 * (s₀ : ℝ) * (k : ℝ) := by
      have hc1 : 2 * (m : ℝ) ≤ (2 * (s₀ : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h2m_le
      have hc2 : 4 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 * k ≤ m)
      linarith
    have hnum : 2 * (m : ℝ) - 2 * (m_Y : ℝ) ≤ (7 / 10 : ℝ) * (m : ℝ) := by
      have h3 : 2 * m - 2 ≤ 3 * m_Y := by dsimp [m_Y]; omega
      have hc3 : ((2 * m - 2 : ℕ) : ℝ) ≤ 3 * (m_Y : ℝ) := by exact_mod_cast h3
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)] at hc3
      push_cast at hc3
      have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s₀ : ℝ))]
    calc 2 * (m : ℝ) - 2 * (m_Y : ℝ)
        ≤ (7 / 10 : ℝ) * (m : ℝ) := hnum
      _ = (1 / 5 : ℝ) * ((7 / 2 : ℝ) * (m : ℝ)) := by ring
      _ ≤ (1 / 5 : ℝ) * (4 * (s₀ : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left h4sk_lb (by norm_num)
      _ = (1 / 5 : ℝ) * (k : ℝ) * (4 * (s₀ : ℝ)) := by ring
  have h2s_le : ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 5 * (m : ℝ) := by
    have h1 : ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 * s₀ : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * s₀)) (by norm_num)
    rw [Real.rpow_one] at h1
    have h2s_nat : 2 * s₀ ≤ 2 * m + k := by
      have hmul : 2 * k * s₀ ≤ 2 * m - 1 + k := Nat.mul_div_le (2 * m - 1 + k) (2 * k)
      have : 2 * s₀ ≤ 2 * k * s₀ := by nlinarith
      omega
    have h2s_r : ((2 * s₀ : ℕ) : ℝ) ≤ 2 * (m : ℝ) + (k : ℝ) := by exact_mod_cast h2s_nat
    have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k ≤ m)
    linarith
  have h6m_le : ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) ≤ 2 * (m : ℝ) := by
    have hmY_le_m : m_Y ≤ m := by dsimp [m_Y]; omega
    have hpoly : (6 + m_Y ^ 4 : ℕ) ≤ 2 * m ^ 4 := by
      have : m_Y ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hmY_le_m 4
      have : 6 ≤ m ^ 4 := le_trans (by norm_num : 6 ≤ 100 ^ 4) (Nat.pow_le_pow_left hm 4)
      omega
    have hs3 : (3 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_ge3
    have hexp_le : 1 / (4 * (s₀ : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ)))
        ≤ ((2 * m ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpoly) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (by omega : 1 ≤ 2 * m ^ 4)) hexp_le)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) := by
          push_cast
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (m : ℝ) 4,
            ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ 2 * (m : ℝ) := by
          have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2_all : (2 : ℝ) ^ (m - k) *
      ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) *
      (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ)) ≤
      (m : ℝ) ^ (-5 : ℝ) * (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast 2 (m - k), ← Real.rpow_natCast 2 (2 * m),
      ← Real.rpow_natCast 2 (2 * m_Y), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Nat.cast_sub (by omega : k ≤ m)]
    push_cast
    have hexp_le : ((m : ℝ) - (k : ℝ) +
        (2 * (m : ℝ) - 2 * (m_Y : ℝ)) * (1 / (4 * (s₀ : ℝ)))) +
        ((Δ₀ : ℝ) / 4 + 3 / 4 * (k : ℝ)) ≤
        (m : ℝ) + (-5 * Real.logb 2 (m : ℝ)) := by
      have hrew : (2 * (m : ℝ) - 2 * (m_Y : ℝ)) * (1 / (4 * (s₀ : ℝ))) =
          (2 * (m : ℝ) - 2 * (m_Y : ℝ)) / (4 * (s₀ : ℝ)) := by ring
      linarith
    calc (2 : ℝ) ^ (((m : ℝ) - (k : ℝ) +
            (2 * (m : ℝ) - 2 * (m_Y : ℝ)) * (1 / (4 * (s₀ : ℝ)))) +
            ((Δ₀ : ℝ) / 4 + 3 / 4 * (k : ℝ)))
        ≤ (2 : ℝ) ^ ((m : ℝ) + (-5 * Real.logb 2 (m : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (m : ℝ) ^ (-5 : ℝ) * (2 : ℝ) ^ m := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
            two_rpow_neg_mul_logb (by omega : 2 ≤ m) 5, mul_comm]
  calc ((2 : ℝ) ^ (m - k) * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
        ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ)))) *
        (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ))
      = ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
        ((2 : ℝ) ^ (m - k) *
          ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ))) *
          (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ))) := by ring
    _ ≤ (5 * (m : ℝ)) * (2 * (m : ℝ)) * ((m : ℝ) ^ (-5 : ℝ) * (2 : ℝ) ^ m) := by gcongr
    _ ≤ 10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hm_pow : (m : ℝ) ^ 2 * (m : ℝ) ^ (-5 : ℝ) ≤ (m : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_add hm_pos]
          exact Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]

open Classical in
/-- Single-`k` quotient-bucketed prime-bilinear bound for **Theorem 1.2(i)**. -/
private theorem affine_single_k_bucketed_bound {m Δ₀ k K₀ K₁ : ℕ}
    {M a w₀ : F2Poly}
    (hm : 100 ≤ m) (hΔ_pos : 1 ≤ Δ₀) (hΔ_ub : Δ₀ ≤ m / 24)
    (hM : M ∈ monicShell (2 * m)) (ha : IsCoprime a M)
    (hw₀_mem : w₀ ∈ polySpace (2 * m)) (hw₀_deg : w₀.natDegree = m + Δ₀)
    (hk_pos : 1 ≤ k) (hk_ub : k ≤ m / 4)
    (hk_lb : 5 * (Δ₀ : ℝ) + 100 * Real.logb 2 (m : ℝ) ≤ (k : ℝ)) :
    let w₁ := w₀ + X ^ m
    |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M),
      ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
        ramareBeta K₀ K₁ M (fun _ => 1) 1 y * psi M (a * modInv (p * y) M)| ≤
      10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m := by
  intro w₁
  obtain ⟨_, hbucket_props, _⟩ := thm_1_2_ii_quotient_bucket_injectivity
    (by omega : 2 ≤ m) hΔ_pos (by omega : Δ₀ ≤ m - 1) hw₀_mem hw₀_deg
    hk_pos (by omega : k ≤ m - 1)
  let 𝒫k' := (primeShell k).filter (fun p => ¬ p ∣ M)
  let bucket : F2Poly → Finset F2Poly := fun H =>
    𝒫k'.filter (fun p => topBitQuotient w₁ p m k = H)
  have hpart : 𝒫k' = (monicShell Δ₀).biUnion bucket := by
    ext p
    simp only [bucket, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨topBitQuotient w₁ p m k,
        (hbucket_props p (Finset.mem_filter.mp hp).1).1, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hdisj : (monicShell Δ₀ : Set F2Poly).PairwiseDisjoint bucket := by
    intro H₁ _ H₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    simp only [bucket, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  -- Partition `p ∈ 𝒫k'` into buckets `H ∈ monicShell Δ₀`:
  let m_Y := (2 * m) / 3
  let s₀ := (2 * m - 1 + k) / (2 * k)
  have hs₀_ge3 : 3 ≤ s₀ := by
    dsimp [s₀]; rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)]; omega
  have hks_lt : (2 * s₀ - 1) * k < 2 * m := by
    have hmul : 2 * k * s₀ ≤ 2 * m - 1 + k := Nat.mul_div_le (2 * m - 1 + k) (2 * k)
    rw [Nat.sub_mul, one_mul, show 2 * s₀ * k = 2 * k * s₀ by ring]; omega
  let fac : ℝ := (2 : ℝ) ^ (m - k) * ((2 * s₀ : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
    ((6 + m_Y ^ 4 : ℕ) : ℝ) ^ (1 / (4 * (s₀ : ℝ))) *
    ((2 : ℝ) ^ (2 * m) / (2 : ℝ) ^ (2 * m_Y)) ^ (1 / (4 * (s₀ : ℝ)))
  have hH_bound : ∀ H ∈ monicShell Δ₀,
      |∑ p ∈ bucket H,
        ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
          ramareBeta K₀ K₁ M (fun _ => 1) 1 y * psi M (a * modInv (p * y) M)| ≤
      fac * ((bucket H).card : ℝ) ^ (3 / 4 : ℝ) := by
    intro H _
    let Y_H := (ultrametricBox (H * X ^ (m - k)) (m - k)).filter (fun y => IsCoprime y M)
    have hbox_H : ∀ p ∈ bucket H,
        (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M) = Y_H := by
      intro p hp
      simp only [bucket, 𝒫k', Finset.mem_filter] at hp
      rw [(hbucket_props p hp.1.1).2.2, hp.2]
    rw [Finset.sum_congr rfl fun p hp => by rw [hbox_H p hp]]
    let βC : F2Poly → ℂ := fun y => ((ramareBeta K₀ K₁ M (fun _ => 1) 1 y : ℝ) : ℂ)
    have hnorm :
        |∑ p ∈ bucket H, ∑ y ∈ Y_H,
          ramareBeta K₀ K₁ M (fun _ => 1) 1 y * psi M (a * modInv (p * y) M)| =
        ‖∑ p ∈ bucket H, (1 : ℂ) * ∑ y ∈ Y_H, βC y * psiC M (a * modInv (p * y) M)‖ := by
      have hc : (((∑ p ∈ bucket H, ∑ y ∈ Y_H,
          ramareBeta K₀ K₁ M (fun _ => 1) 1 y * psi M (a * modInv (p * y) M) : ℝ)) : ℂ) =
          ∑ p ∈ bucket H, (1 : ℂ) * ∑ y ∈ Y_H, βC y * psiC M (a * modInv (p * y) M) := by
        simp [βC, psiC]
      rw [← hc, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hmb := multi_box_prime_bilinear_bound (d_M := 2 * m) (k := k) (s₀ := s₀)
      (m_Y := m_Y) (L := m - k) (c₀ := H * X ^ (m - k))
      (α := fun _ => (1 : ℂ)) (β := βC)
      (by omega : 6 ≤ 2 * m) hM ha hk_pos (by omega : 2 ≤ s₀) hks_lt
      (by dsimp [m_Y]; omega : 1 ≤ m_Y) (by dsimp [m_Y]; omega : 3 * m_Y ≤ 2 * m)
      (by dsimp [m_Y]; omega : m_Y ≤ m - k)
      (Finset.filter_subset (fun p => topBitQuotient w₁ p m k = H) 𝒫k')
      (Finset.Subset.refl Y_H)
      (fun _ _ => by simp)
      (fun y _ => by
        dsimp only [βC]; rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_ramareBeta_le_one (fun _ => by norm_num) (by norm_num) y)
    refine le_trans hmb ?_
    dsimp [fac]; linarith
  -- Hölder over `H ∈ monicShell Δ₀` with exponent `4 / 3`:
  have hholder_H :
      ∑ H ∈ monicShell Δ₀, ((bucket H).card : ℝ) ^ (3 / 4 : ℝ) ≤
        (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ)) := by
    refine bucket_card_three_quarters_sum_le bucket ?_
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj, ← hpart]
    have h1 : 𝒫k'.card ≤ (monicShell k).card :=
      le_trans (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
    rw [card_monicShell] at h1
    exact_mod_cast h1
  -- Bound `fac * 2^{Δ₀ / 4 + (3 / 4) k} ≤ 10 * m^{-2} * 2^m`:
  change |∑ p ∈ 𝒫k', _| ≤ _
  rw [hpart, Finset.sum_biUnion hdisj]
  calc |∑ H ∈ monicShell Δ₀, ∑ p ∈ bucket H, _|
      ≤ ∑ H ∈ monicShell Δ₀, |∑ p ∈ bucket H, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ H ∈ monicShell Δ₀, fac * ((bucket H).card : ℝ) ^ (3 / 4 : ℝ) :=
        Finset.sum_le_sum hH_bound
    _ = fac * ∑ H ∈ monicShell Δ₀, ((bucket H).card : ℝ) ^ (3 / 4 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ fac * (2 : ℝ) ^ ((Δ₀ : ℝ) / 4 + (3 / 4 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hholder_H (by dsimp [fac]; positivity)
    _ ≤ 10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m :=
        affine_fac_product_le hm hk_pos hk_ub hk_lb

open Classical in
/-- **Theorem 1.2(i) (`thm:affine-shift` part (i)): Cancellation for sublinear affine overhang.**
There exists an absolute constant `C₁ > 0` such that for all `m ≥ 2`, `1 ≤ Δ₀ ≤ m / 24`,
`M ∈ ℳ_{2m}`, `gcd(a, M) = 1`, and `w₀ ∈ 𝒫_{< 2m}` with `deg w₀ = m + Δ₀`:
`|S_aff(M; a, w₀)| ≤ C₁ · ((Δ₀ + log₂ m) / m) · 2^m`. -/
theorem thm_1_2_i_affine_sublinear_overhang :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {m Δ₀ : ℕ} {M a w₀ : F2Poly},
        2 ≤ m → 1 ≤ Δ₀ → Δ₀ ≤ m / 24 →
        M ∈ monicShell (2 * m) → IsCoprime a M →
        w₀ ∈ polySpace (2 * m) → w₀.natDegree = m + Δ₀ →
        |affineKloostermanSum m M a w₀| ≤
          C₁ * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ m := by
  let C₁ : ℝ := 400000000 + sieveConst * 600 + 14
  have hC₁_pos : 0 < C₁ := by have := sieveConst_pos; dsimp [C₁]; positivity
  refine ⟨C₁, hC₁_pos, ?_⟩
  intro m Δ₀ M a w₀ hm hΔ_pos hΔ_ub hM ha hw₀_mem hw₀_deg
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := one_le_logb_two hm
  let w₁ := w₀ + X ^ m
  have haff_eq : affineKloostermanSum m M a w₀ =
      shiftedWeightedSum m w₁ M a M (fun _ => 1) := by
    unfold affineKloostermanSum shiftedWeightedSum monicShell
    have hinj : ∀ u₁ ∈ polySpace m, ∀ u₂ ∈ polySpace m,
        (X ^ m : F2Poly) + u₁ = X ^ m + u₂ → u₁ = u₂ :=
      fun _ _ _ _ h => add_left_cancel h
    rw [Finset.filter_image, Finset.sum_image (fun u₁ hu₁ u₂ hu₂ =>
      hinj u₁ (Finset.mem_filter.mp hu₁).1 u₂ (Finset.mem_filter.mp hu₂).1)]
    have hcomm : ∀ u : F2Poly, X ^ m + u + w₀ = w₁ + u := fun u => by dsimp [w₁]; ring
    simp_rw [hcomm, one_mul]
  rw [haff_eq]
  -- Case A: `m < 400000000`:
  by_cases hm_lt : m < 400000000
  · have htriv : |shiftedWeightedSum m w₁ M a M (fun _ => 1)| ≤ (2 : ℝ) ^ m := by
      unfold shiftedWeightedSum
      calc |∑ u ∈ _, 1 * psi M (a * modInv (w₁ + u) M)|
          ≤ ∑ u ∈ (polySpace m).filter (fun u => IsCoprime (w₁ + u) M),
              |1 * psi M (a * modInv (w₁ + u) M)| := Finset.abs_sum_le_sum_abs _ _
        _ = (((polySpace m).filter (fun u => IsCoprime (w₁ + u) M)).card : ℝ) := by
              simp [abs_psi]
        _ ≤ ((polySpace m).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = (2 : ℝ) ^ m := by rw [card_polySpace, Nat.cast_pow, Nat.cast_ofNat]
    have hm_le : (m : ℝ) ≤ 400000000 := by exact_mod_cast (le_of_lt hm_lt)
    have h1_le : (1 : ℝ) ≤ C₁ * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hm_pos]
      have hsc := le_of_lt sieveConst_pos
      have hΔ_nn : (0 : ℝ) ≤ (Δ₀ : ℝ) := Nat.cast_nonneg _
      dsimp [C₁]; nlinarith
    calc |shiftedWeightedSum m w₁ M a M (fun _ => 1)|
        ≤ 1 * (2 : ℝ) ^ m := by linarith
      _ ≤ (C₁ * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ))) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
  -- Case B: `m ≥ 400000000 = 20000 ^ 2`:
  push Not at hm_lt
  have hlog_small : Real.logb 2 (m : ℝ) ≤ (m : ℝ) / 5000 := by
    have h1 := logb_two_le_four_sqrt (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ (m : ℝ))
    have hsqrt_lb : (20000 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq_m : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
      have hm_r : (20000 : ℝ) ^ 2 ≤ (m : ℝ) := by
        norm_num; exact_mod_cast hm_lt
      rw [← hsq_m] at hm_r
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) by positivity]
    have hsq_m : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have h2 : 20000 * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
      calc 20000 * (m : ℝ) ^ (1 / 2 : ℝ)
          ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_lb (by positivity)
        _ = (m : ℝ) := hsq_m
    linarith
  let K₀ : ℕ := 5 * Δ₀ + Nat.ceil (100 * Real.logb 2 (m : ℝ))
  let K₁ : ℕ := m / 4
  have hK₀_ge2 : 2 ≤ K₀ := by dsimp [K₀]; omega
  have hK₀_ub_r : (K₀ : ℝ) ≤ 5 * (Δ₀ : ℝ) + 101 * Real.logb 2 (m : ℝ) := by
    dsimp [K₀]; push_cast
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * Real.logb 2 (m : ℝ))
    linarith
  have hK₁_lb_r : (m : ℝ) / 5 ≤ (K₁ : ℝ) := by
    have h5 : m ≤ 5 * K₁ := by dsimp [K₁]; omega
    have hc : (m : ℝ) ≤ 5 * (K₁ : ℝ) := by exact_mod_cast h5
    linarith
  have hK₀₁ : K₀ < K₁ := by
    have hK₁_r : (m : ℝ) / 4 - 1 ≤ (K₁ : ℝ) := by
      have h4 : m - 3 ≤ 4 * K₁ := by dsimp [K₁]; omega
      have hc : ((m - 3 : ℕ) : ℝ) ≤ 4 * (K₁ : ℝ) := by exact_mod_cast h4
      rw [Nat.cast_sub (by omega : 3 ≤ m)] at hc; push_cast at hc; linarith
    have hΔ_r : 24 * (Δ₀ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : 24 * Δ₀ ≤ m)
    have hm_r : (400000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lt
    have hr : (K₀ : ℝ) < (K₁ : ℝ) := by linarith
    exact_mod_cast hr
  obtain ⟨hw₁_shell, _, _⟩ := thm_1_2_ii_quotient_bucket_injectivity
    (by omega : 2 ≤ m) hΔ_pos (by omega : Δ₀ ≤ m - 1) hw₀_mem hw₀_deg
    (by omega : 1 ≤ 1) (by omega : 1 ≤ m - 1)
  obtain ⟨hw₁_mon, hw₁_deg⟩ := mem_monicShell_iff.mp hw₁_shell
  change w₁.natDegree = m + Δ₀ at hw₁_deg
  have hdecomp := ramare_shifted_decomposition (M := M) (a := a) (B := M)
    (w₁ := w₁) (wt := fun _ => 1) (ε_sign := 1)
    (by omega : 16 ≤ m) hK₀_ge2 hK₀₁ le_rfl
    (by omega : m ≤ w₁.natDegree) hw₁_mon.ne_zero
    (fun _ hy => hy) (fun _ => by norm_num) (by norm_num) (fun _ _ _ _ _ => by ring)
  have hsieve_term : sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m ≤
      (sieveConst * 600) * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ m := by
    have hrat : (K₀ : ℝ) / (K₁ : ℝ) ≤
        600 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) := by
      calc (K₀ : ℝ) / (K₁ : ℝ)
          ≤ (5 * (Δ₀ : ℝ) + 101 * Real.logb 2 (m : ℝ)) / ((m : ℝ) / 5) :=
            div_le_div₀ (by positivity) hK₀_ub_r (by positivity) hK₁_lb_r
        _ ≤ 600 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) := by
            rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hm_pos]
            have : (0 : ℝ) ≤ (Δ₀ : ℝ) := Nat.cast_nonneg _
            linarith
    have hsc := le_of_lt sieveConst_pos
    calc sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m
        ≤ sieveConst * (600 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ))) * (2 : ℝ) ^ m := by
          gcongr
      _ = _ := by ring
  have h1m_le : 1 / (m : ℝ) ≤ ((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ) := by
    gcongr; have : (0 : ℝ) ≤ (Δ₀ : ℝ) := Nat.cast_nonneg _; linarith
  have hsq_term : 4 * (2 : ℝ) ^ (m - K₀) ≤
      4 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ m := by
    have hK₀_log : Real.logb 2 (m : ℝ) ≤ (K₀ : ℝ) := by
      dsimp [K₀]; push_cast
      have := Nat.le_ceil (100 * Real.logb 2 (m : ℝ))
      have : (0 : ℝ) ≤ (Δ₀ : ℝ) := Nat.cast_nonneg _
      linarith
    have h2sub : (2 : ℝ) ^ (m - K₀) ≤ (1 / (m : ℝ)) * (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast 2 (m - K₀), Nat.cast_sub (by omega : K₀ ≤ m),
        Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, div_eq_inv_mul,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ (-(K₀ : ℝ))
          ≤ (2 : ℝ) ^ (-1 * Real.logb 2 (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / (m : ℝ) := by
            rw [two_rpow_neg_mul_logb hm 1, Real.rpow_neg (by positivity), Real.rpow_one, one_div]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hsum_k :
      (∑ k ∈ Finset.Icc K₀ K₁,
        |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
            ramareBeta K₀ K₁ M (fun _ => 1) 1 y * psi M (a * modInv (p * y) M)|) ≤
      10 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ m := by
    have hk_each : ∀ k ∈ Finset.Icc K₀ K₁,
        |∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M),
          ∑ y ∈ (ultrametricBox (w₁ /ₘ p) (m - k)).filter (fun y => IsCoprime y M),
            ramareBeta K₀ K₁ M (fun _ => 1) 1 y * psi M (a * modInv (p * y) M)| ≤
        10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_lb : 5 * (Δ₀ : ℝ) + 100 * Real.logb 2 (m : ℝ) ≤ (k : ℝ) := by
        have hk_K₀ : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        dsimp [K₀] at hk_K₀; push_cast at hk_K₀
        linarith [Nat.le_ceil (100 * Real.logb 2 (m : ℝ))]
      exact affine_single_k_bucketed_bound (by omega : 100 ≤ m) hΔ_pos hΔ_ub hM ha
        hw₀_mem hw₀_deg (by omega : 1 ≤ k) hk.2 hk_lb
    have hcard : ((Finset.Icc K₀ K₁).card : ℝ) ≤ (m : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : K₁ + 1 - K₀ ≤ m)
    calc ∑ k ∈ Finset.Icc K₀ K₁, _
        ≤ ∑ _k ∈ Finset.Icc K₀ K₁, (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m) :=
          Finset.sum_le_sum hk_each
      _ ≤ (m : ℝ) * (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 10 * (1 / (m : ℝ)) * (2 : ℝ) ^ m := by
          have hm_m2 : (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) = 1 / (m : ℝ) := by
            nth_rw 1 [← Real.rpow_one (m : ℝ)]
            rw [← Real.rpow_add hm_pos, show (1 : ℝ) + (-2 : ℝ) = -1 by norm_num,
              Real.rpow_neg_one, one_div]
          calc (m : ℝ) * (10 * (m : ℝ) ^ (-2 : ℝ) * (2 : ℝ) ^ m)
              = 10 * ((m : ℝ) * (m : ℝ) ^ (-2 : ℝ)) * (2 : ℝ) ^ m := by ring
            _ = 10 * (1 / (m : ℝ)) * (2 : ℝ) ^ m := by rw [hm_m2]
      _ ≤ 10 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ m := by
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hextra : (0 : ℝ) ≤ 400000000 * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) *
      (2 : ℝ) ^ m := by positivity
  dsimp [C₁]
  linarith

/-- **Theorem 1.2 (`thm:affine-shift`): Combined statement of sublinear overhang cancellation (i)
and macroscopic quotient-bucket strict injectivity (ii).** -/
theorem thm_1_2_affine_shift :
    (∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {m Δ₀ : ℕ} {M a w₀ : F2Poly},
        2 ≤ m → 1 ≤ Δ₀ → Δ₀ ≤ m / 24 →
        M ∈ monicShell (2 * m) → IsCoprime a M →
        w₀ ∈ polySpace (2 * m) → w₀.natDegree = m + Δ₀ →
        |affineKloostermanSum m M a w₀| ≤
          C₁ * (((Δ₀ : ℝ) + Real.logb 2 (m : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ m) ∧
    (∀ {m Δ₀ k : ℕ} {w₀ : F2Poly},
      2 ≤ m → 1 ≤ Δ₀ → Δ₀ ≤ m - 1 →
      w₀ ∈ polySpace (2 * m) → w₀.natDegree = m + Δ₀ →
      1 ≤ k → k ≤ m - 1 →
      let w₁ := w₀ + X ^ m
      w₁ ∈ monicShell (m + Δ₀) ∧
      (∀ p ∈ primeShell k,
        topBitQuotient w₁ p m k ∈ monicShell Δ₀ ∧
        topBitQuotient w₁ p m k = (w₁ /ₘ p) /ₘ X ^ (m - k) ∧
        ultrametricBox (w₁ /ₘ p) (m - k) =
          ultrametricBox (topBitQuotient w₁ p m k * X ^ (m - k)) (m - k)) ∧
      (k ≤ Δ₀ →
        (∀ p₁ ∈ primeShell k, ∀ p₂ ∈ primeShell k,
          topBitQuotient w₁ p₁ m k = topBitQuotient w₁ p₂ m k → p₁ = p₂) ∧
        (∀ p₁ ∈ primeShell k, ∀ p₂ ∈ primeShell k, p₁ ≠ p₂ →
          Disjoint (ultrametricBox (w₁ /ₘ p₁) (m - k))
                   (ultrametricBox (w₁ /ₘ p₂) (m - k))))) :=
  ⟨thm_1_2_i_affine_sublinear_overhang,
   fun hm hΔ1 hΔ2 hw1 hw2 hk1 hk2 =>
     thm_1_2_ii_quotient_bucket_injectivity hm hΔ1 hΔ2 hw1 hw2 hk1 hk2⟩

/-! ## Section 5: Proof of Corollary 1.3 (`cor:linear-family`) -/

private theorem resInf_mul_monic_cancel {g a₀ f : F2Poly}
    (hg : g.Monic) (ha₀_mon : a₀.Monic) (ha₀_deg : 1 ≤ a₀.natDegree) :
    resInf (g * f) (g * a₀) = resInf f a₀ := by
  have hga_mon : (g * a₀).Monic := hg.mul ha₀_mon
  have hga_deg : (g * a₀).natDegree = g.natDegree + a₀.natDegree :=
    natDegree_mul hg.ne_zero ha₀_mon.ne_zero
  let r := f %ₘ a₀
  have hrem_eq : (g * f) %ₘ (g * a₀) = g * r := by
    have hq := Polynomial.modByMonic_add_div f a₀
    have hcomb : g * r + (g * a₀) * (f /ₘ a₀) = g * f := by
      dsimp [r]
      calc g * (f %ₘ a₀) + (g * a₀) * (f /ₘ a₀)
          = g * (f %ₘ a₀ + a₀ * (f /ₘ a₀)) := by ring
        _ = g * f := by rw [hq]
    have hlt : (g * r).degree < (g * a₀).degree := by
      by_cases hrz : r = 0
      · simp [hrz, degree_eq_natDegree hga_mon.ne_zero]
      · rw [degree_mul, degree_mul, degree_eq_natDegree hg.ne_zero,
          degree_eq_natDegree hrz, degree_eq_natDegree ha₀_mon.ne_zero]
        have hr_lt : r.natDegree < a₀.natDegree :=
          natDegree_lt_of_mem_polySpace ha₀_deg (modByMonic_mem_polySpace ha₀_deg f)
        exact_mod_cast (by omega : g.natDegree + r.natDegree < g.natDegree + a₀.natDegree)
    exact (Polynomial.div_modByMonic_unique (f /ₘ a₀) (g * r) hga_mon ⟨hcomb, hlt⟩).2
  unfold resInf
  change ((g * f) %ₘ (g * a₀)).coeff ((g * a₀).natDegree - 1) = r.coeff (a₀.natDegree - 1)
  rw [hrem_eq, hga_deg]
  let dg := g.natDegree
  change (g * r).coeff (dg + a₀.natDegree - 1) = r.coeff (a₀.natDegree - 1)
  have hg_shell : g ∈ monicShell dg := mem_monicShell_iff.mpr ⟨hg, rfl⟩
  rcases Finset.mem_image.mp hg_shell with ⟨rg, hrg, hg_eq⟩
  rw [← hg_eq, add_mul, coeff_add]
  have hX_coeff : (X ^ dg * r).coeff (dg + a₀.natDegree - 1) =
      r.coeff (a₀.natDegree - 1) := by
    have hidx : dg + a₀.natDegree - 1 = (a₀.natDegree - 1) + dg := by omega
    rw [hidx, Polynomial.coeff_X_pow_mul]
  have hrg_zero : (rg * r).coeff (dg + a₀.natDegree - 1) = 0 := by
    by_cases hrgz : rg = 0; · simp [hrgz]
    by_cases hrz : r = 0; · simp [hrz]
    apply coeff_eq_zero_of_natDegree_lt
    have hg_pos : 1 ≤ dg := by
      by_contra h0
      have hz : dg = 0 := by omega
      rw [hz, polySpace, Finset.mem_singleton] at hrg
      exact hrgz hrg
    have hd1 : rg.natDegree < dg := natDegree_lt_of_mem_polySpace hg_pos hrg
    have hd2 : r.natDegree < a₀.natDegree :=
      natDegree_lt_of_mem_polySpace ha₀_deg (modByMonic_mem_polySpace ha₀_deg f)
    rw [natDegree_mul hrgz hrz]
    omega
  rw [hX_coeff, hrg_zero, add_zero]

open Classical in
/-- Cancellation of common factors `g = gcd(b, a)` between modulus `a = g a°` and numerator
`b = g b°` in `S^{(m)}(a; b)` and `S_μ^{(m)}(a; b)`. -/
private theorem kloostermanSumBare_cancel_gcd (m : ℕ) {g a₀ b₀ : F2Poly}
    (hg : g.Monic) (ha₀_mon : a₀.Monic) (ha₀_deg : 1 ≤ a₀.natDegree) :
    kloostermanSumBare m (g * a₀) (g * b₀) = kloostermanSum m a₀ b₀ g ∧
    mobiusKloostermanSumBare m (g * a₀) (g * b₀) = mobiusKloostermanSum m a₀ b₀ g := by
  have hga_deg : 1 ≤ (g * a₀).natDegree := by
    rw [natDegree_mul hg.ne_zero ha₀_mon.ne_zero]; omega
  have hfilt : (monicShell m).filter (fun x => IsCoprime x ((g * a₀) * 1)) =
      (monicShell m).filter (fun x => IsCoprime x (a₀ * g)) := by
    ext x; simp [mul_comm g a₀]
  have hterm : ∀ x ∈ (monicShell m).filter (fun x => IsCoprime x (a₀ * g)),
      psi (g * a₀) ((g * b₀) * modInv x (g * a₀)) = psi a₀ (b₀ * modInv x a₀) := by
    intro x hx
    have hcop_ag : IsCoprime x (a₀ * g) := (Finset.mem_filter.mp hx).2
    have hcop_a₀ : IsCoprime x a₀ := (IsCoprime.mul_right_iff.mp hcop_ag).1
    have hcop_ga : IsCoprime x (g * a₀) := by rwa [mul_comm]
    have hd1 : a₀ ∣ x * modInv x (g * a₀) + 1 :=
      dvd_trans (dvd_mul_left a₀ g) (dvd_mul_modInv_add_one hga_deg hcop_ga)
    have hd2 : a₀ ∣ x * modInv x a₀ + 1 := dvd_mul_modInv_add_one ha₀_deg hcop_a₀
    have hsum := dvd_add hd1 hd2
    have halg : (x * modInv x (g * a₀) + 1) + (x * modInv x a₀ + 1) =
        x * (modInv x (g * a₀) + modInv x a₀) := by
      calc (x * modInv x (g * a₀) + 1) + (x * modInv x a₀ + 1)
          = x * (modInv x (g * a₀) + modInv x a₀) + (1 + 1) := by ring
        _ = x * (modInv x (g * a₀) + modInv x a₀) := by rw [poly_add_self, add_zero]
    rw [halg] at hsum
    have hdvd_inv : a₀ ∣ modInv x (g * a₀) + modInv x a₀ :=
      hcop_a₀.symm.dvd_of_dvd_mul_left hsum
    have hcongr_ga : g * a₀ ∣ (g * b₀) * modInv x (g * a₀) + g * (b₀ * modInv x a₀) := by
      rcases hdvd_inv with ⟨q, hq⟩
      refine ⟨b₀ * q, ?_⟩
      calc (g * b₀) * modInv x (g * a₀) + g * (b₀ * modInv x a₀)
          = g * b₀ * (modInv x (g * a₀) + modInv x a₀) := by ring
        _ = g * b₀ * (a₀ * q) := by rw [hq]
        _ = (g * a₀) * (b₀ * q) := by ring
    rw [psi_congr hcongr_ga]
    unfold psi
    rw [resInf_mul_monic_cancel hg ha₀_mon ha₀_deg]
  refine ⟨?_, ?_⟩
  · unfold kloostermanSumBare kloostermanSum
    rw [hfilt]
    exact Finset.sum_congr rfl hterm
  · unfold mobiusKloostermanSumBare mobiusKloostermanSum
    rw [hfilt]
    exact Finset.sum_congr rfl fun x hx => by rw [hterm x hx]

open Classical in
private theorem exists_coprime_div_gcd {a : F2Poly} (b : F2Poly) (ha : a ≠ 0) :
    let g := EuclideanDomain.gcd b a
    g.Monic ∧ a = g * (a /ₘ g) ∧ b = g * (b /ₘ g) ∧ IsCoprime (b /ₘ g) (a /ₘ g) := by
  intro g
  have hg_dvd_b : g ∣ b := EuclideanDomain.gcd_dvd_left b a
  have hg_dvd_a : g ∣ a := EuclideanDomain.gcd_dvd_right b a
  have hg0 : g ≠ 0 := fun hz => ha (zero_dvd_iff.mp (hz ▸ hg_dvd_a))
  have hg_mon : g.Monic := monic_of_ne_zero hg0
  have ha_eq : a = g * (a /ₘ g) := by
    have hq := Polynomial.modByMonic_add_div a g
    rw [(dvd_iff_modByMonic_eq_zero hg0).mp hg_dvd_a, zero_add] at hq
    exact hq.symm
  have hb_eq : b = g * (b /ₘ g) := by
    have hq := Polynomial.modByMonic_add_div b g
    rw [(dvd_iff_modByMonic_eq_zero hg0).mp hg_dvd_b, zero_add] at hq
    exact hq.symm
  have hcop : IsCoprime (b /ₘ g) (a /ₘ g) := by
    refine ⟨EuclideanDomain.gcdA b a, EuclideanDomain.gcdB b a, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab b a
    change g = b * EuclideanDomain.gcdA b a + a * EuclideanDomain.gcdB b a at hbez
    have hmul : g * (EuclideanDomain.gcdA b a * (b /ₘ g) +
        EuclideanDomain.gcdB b a * (a /ₘ g)) = g * 1 := by
      calc g * (EuclideanDomain.gcdA b a * (b /ₘ g) + EuclideanDomain.gcdB b a * (a /ₘ g))
          = (g * (b /ₘ g)) * EuclideanDomain.gcdA b a +
              (g * (a /ₘ g)) * EuclideanDomain.gcdB b a := by ring
        _ = b * EuclideanDomain.gcdA b a + a * EuclideanDomain.gcdB b a := by
              rw [← ha_eq, ← hb_eq]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg0 hmul
  exact ⟨hg_mon, ha_eq, hb_eq, hcop⟩

private theorem linear_family_mem_monicShell {m D₁ : ℕ} {ã x₁ u : F2Poly}
    (hã : ã ∈ monicShell m) (hx₁ : x₁ ∈ monicShell D₁) (hu : u ∈ polySpace D₁) :
    ã * x₁ + u ∈ monicShell (m + D₁) := by
  obtain ⟨hã_mon, hã_deg⟩ := mem_monicShell_iff.mp hã
  obtain ⟨hx₁_mon, hx₁_deg⟩ := mem_monicShell_iff.mp hx₁
  have hprod_mon : (ã * x₁).Monic := hã_mon.mul hx₁_mon
  have hprod_deg : (ã * x₁).natDegree = m + D₁ := by
    rw [natDegree_mul hã_mon.ne_zero hx₁_mon.ne_zero, hã_deg, hx₁_deg]
  have hu_lt : u.degree < (ã * x₁).degree := by
    rw [degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
    exact lt_of_lt_of_le (mem_polySpace_iff.mp hu)
      (WithBot.coe_le_coe.mpr (by omega : D₁ ≤ m + D₁))
  exact mem_monicShell_iff.mpr
    ⟨hprod_mon.add_of_left hu_lt,
     by rw [natDegree_add_eq_left_of_degree_lt hu_lt, hprod_deg]⟩

open Classical in
/-- Bound `≤ 2^{2 deg H}` on the number of exceptional parameters `ã ∈ ℳ_m` with
`deg gcd(ξ w_{a(ã)}, a(ã)) > m` in **Corollary 1.3**. -/
private theorem card_exceptional_large_gcd_le {m D₁ : ℕ} {x₁ u v_u q_u H ξ : F2Poly}
    (hm : 1 ≤ m) (hx₁ : x₁ ∈ monicShell D₁) (hu : u ∈ polySpace D₁)
    (hcop_ux : IsCoprime u x₁) (hH_nz : H ≠ 0) (hbez : u * v_u + x₁ * q_u = H)
    (hξ_mem : ξ ∈ polySpace m) (hξ_nz : ξ ≠ 0) :
    (((monicShell m).filter (fun ã =>
      m < (EuclideanDomain.gcd (ξ * (ã * v_u + q_u)) (ã * x₁ + u)).natDegree)).card) ≤
      2 ^ (2 * H.natDegree) := by
  have hξ_deg_lt : ξ.natDegree < m := natDegree_lt_of_mem_polySpace hm hξ_mem
  let S_exc := (monicShell m).filter (fun ã =>
    m < (EuclideanDomain.gcd (ξ * (ã * v_u + q_u)) (ã * x₁ + u)).natDegree)
  let E_set := (polySpace H.natDegree).filter (fun e =>
    e ≠ 0 ∧ e ∣ ξ ∧ m < (ξ /ₘ e).natDegree + H.natDegree)
  let fiber : F2Poly → Finset F2Poly := fun e =>
    (monicShell m).filter (fun ã => (ξ /ₘ e) ∣ (ã * x₁ + u))
  have hsub : S_exc ⊆ E_set.biUnion fiber := by
    intro ã hã
    simp only [S_exc, Finset.mem_filter] at hã
    obtain ⟨hã_shell, hdeg_gt⟩ := hã
    let a := ã * x₁ + u
    let w := ã * v_u + q_u
    have ha_shell : a ∈ monicShell (m + D₁) :=
      linear_family_mem_monicShell hã_shell hx₁ hu
    have ha_nz : a ≠ 0 := (mem_monicShell_iff.mp ha_shell).1.ne_zero
    have hbez_a : a * v_u + x₁ * w = H := by
      dsimp [a, w]
      calc (ã * x₁ + u) * v_u + x₁ * (ã * v_u + q_u)
          = (u * v_u + x₁ * q_u) + (ã * x₁ * v_u + ã * x₁ * v_u) := by ring
        _ = H := by rw [hbez, poly_add_self, add_zero]
    obtain ⟨hdξ_mon, ha_eq, hξ_eq, hcop_ea'⟩ := exists_coprime_div_gcd ξ ha_nz
    let d_ξ := EuclideanDomain.gcd ξ a
    let e := ξ /ₘ d_ξ
    let a' := a /ₘ d_ξ
    change d_ξ.Monic at hdξ_mon
    change a = d_ξ * a' at ha_eq
    change ξ = d_ξ * e at hξ_eq
    change IsCoprime e a' at hcop_ea'
    have he_nz : e ≠ 0 := right_ne_zero_of_mul (hξ_eq ▸ hξ_nz)
    have he_mon : e.Monic := monic_of_ne_zero he_nz
    have hξ_div_e : ξ /ₘ e = d_ξ := by
      refine (Polynomial.div_modByMonic_unique d_ξ 0 he_mon ⟨?_, ?_⟩).1
      · rw [zero_add, mul_comm, ← hξ_eq]
      · rw [degree_zero, degree_eq_natDegree he_nz]
        exact WithBot.bot_lt_coe _
    let g_a := EuclideanDomain.gcd (ξ * w) a
    have hga_nz : g_a ≠ 0 := (exists_coprime_div_gcd (ξ * w) ha_nz).1.ne_zero
    have hdξ_dvd_ga : d_ξ ∣ g_a :=
      EuclideanDomain.dvd_gcd (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left ξ a) w)
        (EuclideanDomain.gcd_dvd_right ξ a)
    rcases hdξ_dvd_ga with ⟨d_H, hga_eq⟩
    have hdH_nz : d_H ≠ 0 := right_ne_zero_of_mul (hga_eq ▸ hga_nz)
    have hdH_dvd_a' : d_H ∣ a' := by
      rcases (EuclideanDomain.gcd_dvd_right (ξ * w) a : g_a ∣ a) with ⟨k, hk⟩
      change a = g_a * k at hk
      rw [hga_eq, ha_eq, mul_assoc] at hk
      exact ⟨k, mul_left_cancel₀ hdξ_mon.ne_zero hk⟩
    have hdH_dvd_ew : d_H ∣ e * w := by
      rcases (EuclideanDomain.gcd_dvd_left (ξ * w) a : g_a ∣ ξ * w) with ⟨k, hk⟩
      change ξ * w = g_a * k at hk
      rw [hga_eq, hξ_eq, mul_assoc, mul_assoc] at hk
      exact ⟨k, mul_left_cancel₀ hdξ_mon.ne_zero hk⟩
    have hcop_edH : IsCoprime e d_H := by
      rcases hdH_dvd_a' with ⟨k, hk⟩
      rw [hk] at hcop_ea'
      exact hcop_ea'.of_mul_right_left
    have hdH_dvd_w : d_H ∣ w := hcop_edH.symm.dvd_of_dvd_mul_left hdH_dvd_ew
    have hdH_dvd_a : d_H ∣ a := by
      rw [ha_eq]; exact dvd_mul_of_dvd_right hdH_dvd_a' d_ξ
    have hdH_dvd_H : d_H ∣ H := by
      rw [← hbez_a]
      exact dvd_add (dvd_mul_of_dvd_left hdH_dvd_a v_u) (dvd_mul_of_dvd_right hdH_dvd_w x₁)
    have hdH_deg : d_H.natDegree ≤ H.natDegree :=
      Polynomial.natDegree_le_of_dvd hdH_dvd_H hH_nz
    have hga_deg : g_a.natDegree = d_ξ.natDegree + d_H.natDegree := by
      rw [hga_eq, natDegree_mul hdξ_mon.ne_zero hdH_nz]
    have hξ_deg_sum : ξ.natDegree = d_ξ.natDegree + e.natDegree := by
      rw [hξ_eq, natDegree_mul hdξ_mon.ne_zero he_nz]
    change m < g_a.natDegree at hdeg_gt
    have he_deg_lt_H : e.natDegree < H.natDegree := by omega
    have he_mem_H : e ∈ polySpace H.natDegree := by
      rw [mem_polySpace_iff, degree_eq_natDegree he_nz]
      exact WithBot.coe_lt_coe.mpr he_deg_lt_H
    simp only [Finset.mem_biUnion, E_set, fiber, Finset.mem_filter]
    refine ⟨e, ⟨he_mem_H, he_nz, ⟨d_ξ, by rw [hξ_eq, mul_comm]⟩, ?_⟩, hã_shell, ?_⟩
    · rw [hξ_div_e]; omega
    · rw [hξ_div_e]; exact EuclideanDomain.gcd_dvd_right ξ a
  have hfiber_card : ∀ e ∈ E_set, (fiber e).card ≤ 2 ^ H.natDegree := by
    intro e he
    by_cases hemp : fiber e = ∅
    · rw [hemp, Finset.card_empty]; positivity
    obtain ⟨ã₀, hã₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    simp only [E_set, Finset.mem_filter] at he
    obtain ⟨_, he_nz, he_dvd_ξ, hm_lt_dH⟩ := he
    simp only [fiber, Finset.mem_filter] at hã₀
    obtain ⟨hã₀_shell, hd_dvd_a₀⟩ := hã₀
    let d := ξ /ₘ e
    have hξ_ed : ξ = e * d := by
      have hq := Polynomial.modByMonic_add_div ξ e
      rw [(dvd_iff_modByMonic_eq_zero he_nz).mp he_dvd_ξ, zero_add] at hq
      exact hq.symm
    have hd_nz : d ≠ 0 := right_ne_zero_of_mul (hξ_ed ▸ hξ_nz)
    have hd_mon : d.Monic := monic_of_ne_zero hd_nz
    have hd_deg_le : d.natDegree ≤ m := by
      have : ξ.natDegree = e.natDegree + d.natDegree := by
        rw [hξ_ed, natDegree_mul he_nz hd_nz]
      omega
    have hcop_dx₁ : IsCoprime d x₁ := by
      rcases hcop_ux with ⟨r, s, hrs⟩
      rcases hd_dvd_a₀ with ⟨q₀, hq₀⟩
      have hu_eq : u = d * q₀ + ã₀ * x₁ := by
        calc u = (ã₀ * x₁ + ã₀ * x₁) + u := by rw [poly_add_self, zero_add]
          _ = (ã₀ * x₁ + u) + ã₀ * x₁ := by ring
          _ = d * q₀ + ã₀ * x₁ := by rw [hq₀]
      refine ⟨r * q₀, r * ã₀ + s, ?_⟩
      calc (r * q₀) * d + (r * ã₀ + s) * x₁
          = r * (d * q₀ + ã₀ * x₁) + s * x₁ := by ring
        _ = r * u + s * x₁ := by rw [← hu_eq]
        _ = 1 := hrs
    have hinj_box : (fiber e).card ≤ ((polySpace m).filter (fun v => d ∣ 0 + v)).card := by
      refine Finset.card_le_card_of_injOn (fun ã => ã₀ + ã) ?_ ?_
      · intro ã hã
        rw [Finset.mem_coe, Finset.mem_filter] at hã ⊢
        rcases Finset.mem_image.mp hã₀_shell with ⟨u₀, hu₀, h0⟩
        rcases Finset.mem_image.mp hã.1 with ⟨u₁, hu₁, h1⟩
        have hdiff_mem : ã₀ + ã ∈ polySpace m := by
          rw [← h0, ← h1]
          have halg : (X ^ m + u₀) + (X ^ m + u₁) = u₀ + u₁ := by
            calc (X ^ m + u₀) + (X ^ m + u₁) = (X ^ m + X ^ m) + (u₀ + u₁) := by ring
              _ = u₀ + u₁ := by rw [poly_add_self, zero_add]
          rw [halg]
          exact add_mem_polySpace hu₀ hu₁
        have hd_sum : d ∣ (ã₀ + ã) * x₁ := by
          have hs := dvd_add hd_dvd_a₀ hã.2
          have halg : (ã₀ * x₁ + u) + (ã * x₁ + u) = (ã₀ + ã) * x₁ := by
            calc (ã₀ * x₁ + u) + (ã * x₁ + u) = (ã₀ + ã) * x₁ + (u + u) := by ring
              _ = (ã₀ + ã) * x₁ := by rw [poly_add_self, add_zero]
          rwa [halg] at hs
        rw [zero_add]
        exact ⟨hdiff_mem, hcop_dx₁.dvd_of_dvd_mul_right hd_sum⟩
      · intro ã₁ _ ã₂ _ heq
        exact add_left_cancel heq
    rw [card_polySpace_dvd_shift 0 hd_mon hd_deg_le] at hinj_box
    change m < d.natDegree + H.natDegree at hm_lt_dH
    exact le_trans hinj_box (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc S_exc.card
      ≤ (E_set.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ E_set, (fiber e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E_set, 2 ^ H.natDegree := Finset.sum_le_sum hfiber_card
    _ = E_set.card * 2 ^ H.natDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (polySpace H.natDegree).card * 2 ^ H.natDegree :=
        Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = 2 ^ (2 * H.natDegree) := by
        rw [card_polySpace, ← pow_add, two_mul]

open Classical in
/-- **Corollary 1.3 (`cor:linear-family`): Mean-square cancellation along shifted linear
modulus families.**
For every `ε₀ ∈ (0, 2]` and nonzero `H ∈ 𝔽₂[T]`, there exists `C_cor(H, ε₀) > 0` such that for all
`m ≥ 2`, `m ≤ D₁ ≤ (3 - ε₀) m`, `x₁ ∈ ℳ_{D₁}`, `u ∈ 𝒫_{< D₁}` with `gcd(u, x₁) = 1`,
Bézout representation `u v_u + x₁ q_u = H` (`v_u ∈ 𝒫_{< D₁}`), and `0 ≠ ξ ∈ 𝒫_{< m}`:
both `∑_{ã ∈ ℳ_m} |S^{(m)}(ã x₁ + u; ξ(ã v_u + q_u))|^2` and
`∑_{ã ∈ ℳ_m} |S_μ^{(m)}(ã x₁ + u; ξ(ã v_u + q_u))|^2` are bounded by
`C_cor(H, ε₀) · ((log₂ m)^2 / m^2) · 2^{3m}`. -/
theorem cor_1_3_linear_modulus_family_mean_square {ε₀ : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2) (H : F2Poly) (hH_nz : H ≠ 0) :
    ∃ C_cor : ℝ, 0 < C_cor ∧
      ∀ {m D₁ : ℕ} {x₁ u v_u q_u ξ : F2Poly},
        2 ≤ m → m ≤ D₁ → (D₁ : ℝ) ≤ (3 - ε₀) * (m : ℝ) →
        x₁ ∈ monicShell D₁ → u ∈ polySpace D₁ → IsCoprime u x₁ →
        v_u ∈ polySpace D₁ → u * v_u + x₁ * q_u = H →
        ξ ∈ polySpace m → ξ ≠ 0 →
        (∑ ã ∈ monicShell m,
            |kloostermanSumBare m (ã * x₁ + u) (ξ * (ã * v_u + q_u))| ^ 2 ≤
          C_cor * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m)) ∧
        (∑ ã ∈ monicShell m,
            |mobiusKloostermanSumBare m (ã * x₁ + u) (ξ * (ã * v_u + q_u))| ^ 2 ≤
          C_cor * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m)) := by
  obtain ⟨C, hC_pos, hthm11⟩ := thm_1_1_short_kloosterman_quarter_root hε_pos hε_ub
  let C_cor : ℝ := C ^ 2 + 16 * (2 : ℝ) ^ (2 * H.natDegree)
  have hCcor_pos : 0 < C_cor := by dsimp [C_cor]; positivity
  refine ⟨C_cor, hCcor_pos, ?_⟩
  intro m D₁ x₁ u v_u q_u ξ hm hD₁_lb hD₁_ub hx₁ hu hcop_ux _hv_u hbez hξ_mem hξ_nz
  let g_fn : F2Poly → F2Poly := fun ã =>
    EuclideanDomain.gcd (ξ * (ã * v_u + q_u)) (ã * x₁ + u)
  let S_good := (monicShell m).filter (fun ã => (g_fn ã).natDegree ≤ m)
  let S_exc := (monicShell m).filter (fun ã => ¬ (g_fn ã).natDegree ≤ m)
  -- Pointwise bounds on `S_good` (by Theorem 1.1) and `S_exc` (trivially `≤ 2^m`):
  have hgood_pt : ∀ ã ∈ S_good,
      |kloostermanSumBare m (ã * x₁ + u) (ξ * (ã * v_u + q_u))| ≤
        C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m ∧
      |mobiusKloostermanSumBare m (ã * x₁ + u) (ξ * (ã * v_u + q_u))| ≤
        C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
    intro ã hã
    obtain ⟨hã_shell, hg_le_m⟩ := Finset.mem_filter.mp hã
    let a := ã * x₁ + u
    let b := ξ * (ã * v_u + q_u)
    have ha_shell : a ∈ monicShell (m + D₁) := linear_family_mem_monicShell hã_shell hx₁ hu
    obtain ⟨ha_mon, ha_deg⟩ := mem_monicShell_iff.mp ha_shell
    obtain ⟨hg_mon, ha_eq, hb_eq, hcop_ba⟩ := exists_coprime_div_gcd b ha_mon.ne_zero
    let g := g_fn ã
    let a₀ := a /ₘ g
    let b₀ := b /ₘ g
    change g.Monic at hg_mon
    change a = g * a₀ at ha_eq
    change b = g * b₀ at hb_eq
    change IsCoprime b₀ a₀ at hcop_ba
    change g.natDegree ≤ m at hg_le_m
    have ha₀_nz : a₀ ≠ 0 := right_ne_zero_of_mul (ha_eq ▸ ha_mon.ne_zero)
    have ha₀_mon : a₀.Monic := monic_of_ne_zero ha₀_nz
    have hmul_deg : m + D₁ = g.natDegree + a₀.natDegree := by
      rw [← ha_deg, ha_eq, natDegree_mul hg_mon.ne_zero ha₀_nz]
    have ha₀_deg_lb : m ≤ a₀.natDegree := by omega
    have ha₀_deg_ub : (a₀.natDegree : ℝ) ≤ (4 - ε₀) * (m : ℝ) := by
      have hle : a₀.natDegree ≤ m + D₁ := by omega
      have hc : (a₀.natDegree : ℝ) ≤ (m : ℝ) + (D₁ : ℝ) := by exact_mod_cast hle
      linarith
    have ha₀_shell : a₀ ∈ monicShell a₀.natDegree := mem_monicShell_iff.mpr ⟨ha₀_mon, rfl⟩
    obtain ⟨hcancel1, hcancel2⟩ :=
      kloostermanSumBare_cancel_gcd m hg_mon ha₀_mon (by omega : 1 ≤ a₀.natDegree) (b₀ := b₀)
    have hbound := hthm11 (M := a₀) (a := b₀) (G₀ := g)
      hm ha₀_deg_lb ha₀_deg_ub ha₀_shell hcop_ba hg_mon.ne_zero
      (le_trans hg_le_m (by nlinarith : m ≤ m ^ 2))
    change |kloostermanSumBare m a b| ≤ _ ∧ |mobiusKloostermanSumBare m a b| ≤ _
    rw [ha_eq, hb_eq, hcancel1, hcancel2]
    exact hbound
  have htriv_pt : ∀ ã : F2Poly,
      |kloostermanSumBare m (ã * x₁ + u) (ξ * (ã * v_u + q_u))| ≤ (2 : ℝ) ^ m ∧
      |mobiusKloostermanSumBare m (ã * x₁ + u) (ξ * (ã * v_u + q_u))| ≤ (2 : ℝ) ^ m := by
    intro ã
    refine ⟨?_, ?_⟩
    · unfold kloostermanSumBare kloostermanSum
      calc |∑ x ∈ _, psi _ _| ≤ ∑ x ∈ _, |psi _ _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((monicShell m).card : ℝ) := by
            simp only [abs_psi, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
        _ = (2 : ℝ) ^ m := by rw [card_monicShell, Nat.cast_pow, Nat.cast_ofNat]
    · unfold mobiusKloostermanSumBare mobiusKloostermanSum
      calc |∑ x ∈ _, (polyMu x : ℝ) * psi _ _|
          ≤ ∑ x ∈ _, |(polyMu x : ℝ) * psi _ _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ (monicShell m).filter
              (fun x => IsCoprime x ((ã * x₁ + u) * 1)), (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_psi, mul_one]; exact abs_polyMu_le_one x
        _ ≤ ((monicShell m).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
        _ = (2 : ℝ) ^ m := by rw [card_monicShell, Nat.cast_pow, Nat.cast_ofNat]
  -- Unified mean-square summation helper for any `F : F2Poly → ℝ` satisfying both bounds:
  have hmean_sq : ∀ F : F2Poly → ℝ,
      (∀ ã ∈ S_good, |F ã| ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) →
      (∀ ã, |F ã| ≤ (2 : ℝ) ^ m) →
      ∑ ã ∈ monicShell m, |F ã| ^ 2 ≤
        C_cor * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m) := by
    intro F hFg hFt
    rw [← Finset.sum_filter_add_sum_filter_not (monicShell m)
      (fun ã => (g_fn ã).natDegree ≤ m) (fun ã => |F ã| ^ 2)]
    change (∑ ã ∈ S_good, |F ã| ^ 2) + (∑ ã ∈ S_exc, |F ã| ^ 2) ≤ _
    have hgood_sum : ∑ ã ∈ S_good, |F ã| ^ 2 ≤
        C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m) := by
      have hcard_g : (S_good.card : ℝ) ≤ (2 : ℝ) ^ m := by
        have h1 : S_good.card ≤ (monicShell m).card := Finset.card_filter_le _ _
        rw [card_monicShell] at h1; exact_mod_cast h1
      calc ∑ ã ∈ S_good, |F ã| ^ 2
          ≤ ∑ _ã ∈ S_good, (C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) ^ 2 :=
            Finset.sum_le_sum fun ã hã => pow_le_pow_left₀ (abs_nonneg _) (hFg ã hã) 2
        _ ≤ (2 : ℝ) ^ m * (C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_g (sq_nonneg _)
        _ = C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m) := by
            have hpow3 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (3 * m) := by
              rw [sq, ← pow_add, ← pow_add, show m + (m + m) = 3 * m by omega]
            calc (2 : ℝ) ^ m * (C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) ^ 2
                = C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) *
                    ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2) := by ring
              _ = _ := by rw [hpow3]
    have hexc_sum : ∑ ã ∈ S_exc, |F ã| ^ 2 ≤
        (16 * (2 : ℝ) ^ (2 * H.natDegree)) *
          ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m) := by
      have hexc_eq : S_exc = (monicShell m).filter
          (fun ã => m < (EuclideanDomain.gcd (ξ * (ã * v_u + q_u)) (ã * x₁ + u)).natDegree) := by
        ext ã; simp [S_exc, g_fn, not_le]
      have hcard_e : (S_exc.card : ℝ) ≤ (2 : ℝ) ^ (2 * H.natDegree) := by
        rw [hexc_eq]
        exact_mod_cast card_exceptional_large_gcd_le (by omega : 1 ≤ m) hx₁ hu
          hcop_ux hH_nz hbez hξ_mem hξ_nz
      have h2m_le : ((2 : ℝ) ^ m) ^ 2 ≤
          16 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m) := by
        have h1 : (1 : ℝ) ≤ (Real.logb 2 (m : ℝ)) ^ 2 := by
          have := one_le_logb_two hm; nlinarith
        have h2 := sq_le_sixteen_mul_two_pow m
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        have hdiv : (1 : ℝ) ≤
            16 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
          have hrw : 16 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ m =
              (16 * (Real.logb 2 (m : ℝ)) ^ 2 * (2 : ℝ) ^ m) / (m : ℝ) ^ 2 := by ring
          rw [hrw, one_le_div hm2_pos]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
        have hpow3 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (3 * m) := by
          rw [sq, ← pow_add, ← pow_add, show m + (m + m) = 3 * m by omega]
        calc ((2 : ℝ) ^ m) ^ 2 = 1 * ((2 : ℝ) ^ m) ^ 2 := (one_mul _).symm
          _ ≤ (16 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ m) *
                ((2 : ℝ) ^ m) ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
          _ = 16 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2) := by ring
          _ = _ := by rw [hpow3]
      calc ∑ ã ∈ S_exc, |F ã| ^ 2
          ≤ ∑ _ã ∈ S_exc, ((2 : ℝ) ^ m) ^ 2 :=
            Finset.sum_le_sum fun ã _ => pow_le_pow_left₀ (abs_nonneg _) (hFt ã) 2
        _ ≤ (2 : ℝ) ^ (2 * H.natDegree) * ((2 : ℝ) ^ m) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_e (sq_nonneg _)
        _ ≤ (2 : ℝ) ^ (2 * H.natDegree) *
              (16 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m)) :=
            mul_le_mul_of_nonneg_left h2m_le (by positivity)
        _ = _ := by ring
    dsimp [C_cor]; linarith
  exact ⟨hmean_sq _ (fun ã hã => (hgood_pt ã hã).1) (fun ã => (htriv_pt ã).1),
         hmean_sq _ (fun ã hã => (hgood_pt ã hã).2) (fun ã => (htriv_pt ã).2)⟩

open Classical in
/-- Explicit `C(ε₀)^2` monomial-shift specialization of **Corollary 1.3** for
`a(ã) = ã T^{D₁} + 1` with numerator `ã`. -/
theorem cor_1_3_monomial_shift {ε₀ : ℝ}
    (hε_pos : 0 < ε₀) (hε_ub : ε₀ ≤ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m D₁ : ℕ},
        2 ≤ m → m ≤ D₁ → (D₁ : ℝ) ≤ (3 - ε₀) * (m : ℝ) →
        (∑ ã ∈ monicShell m, |kloostermanSumBare m (ã * X ^ D₁ + 1) ã| ^ 2 ≤
          C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m)) ∧
        (∑ ã ∈ monicShell m, |mobiusKloostermanSumBare m (ã * X ^ D₁ + 1) ã| ^ 2 ≤
          C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m)) := by
  obtain ⟨C, hC_pos, hthm11⟩ := thm_1_1_short_kloosterman_quarter_root hε_pos hε_ub
  refine ⟨C, hC_pos, ?_⟩
  intro m D₁ hm hD₁_lb hD₁_ub
  have h1_mem : (1 : F2Poly) ∈ polySpace D₁ := by
    rw [mem_polySpace_iff, degree_one]
    exact WithBot.coe_lt_coe.mpr (by omega : 0 < D₁)
  have hX_shell : (X ^ D₁ : F2Poly) ∈ monicShell D₁ :=
    mem_monicShell_iff.mpr ⟨monic_X_pow D₁, natDegree_X_pow D₁⟩
  have hpt : ∀ ã ∈ monicShell m,
      |kloostermanSumBare m (ã * X ^ D₁ + 1) ã| ≤
        C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m ∧
      |mobiusKloostermanSumBare m (ã * X ^ D₁ + 1) ã| ≤
        C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m := by
    intro ã hã
    have ha_shell : ã * X ^ D₁ + 1 ∈ monicShell (m + D₁) :=
      linear_family_mem_monicShell hã hX_shell h1_mem
    have hcop : IsCoprime ã (ã * X ^ D₁ + 1) := by
      refine ⟨X ^ D₁, 1, ?_⟩
      calc X ^ D₁ * ã + 1 * (ã * X ^ D₁ + 1)
          = (ã * X ^ D₁ + ã * X ^ D₁) + 1 := by ring
        _ = 1 := by rw [poly_add_self, zero_add]
    have hdM_ub : ((m + D₁ : ℕ) : ℝ) ≤ (4 - ε₀) * (m : ℝ) := by push_cast; linarith
    exact hthm11 (G₀ := 1) hm (by omega : m ≤ m + D₁) hdM_ub ha_shell hcop one_ne_zero (by simp)
  have hsum_sq : ∀ F : F2Poly → ℝ,
      (∀ ã ∈ monicShell m, |F ã| ≤ C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) →
      ∑ ã ∈ monicShell m, |F ã| ^ 2 ≤
        C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) * (2 : ℝ) ^ (3 * m) := by
    intro F hF
    have hpow3 : (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (3 * m) := by
      rw [sq, ← pow_add, ← pow_add, show m + (m + m) = 3 * m by omega]
    calc ∑ ã ∈ monicShell m, |F ã| ^ 2
        ≤ ∑ _ã ∈ monicShell m, (C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) ^ 2 :=
          Finset.sum_le_sum fun ã hã => pow_le_pow_left₀ (abs_nonneg _) (hF ã hã) 2
      _ = (2 : ℝ) ^ m * (C * (Real.logb 2 (m : ℝ) / (m : ℝ)) * (2 : ℝ) ^ m) ^ 2 := by
          rw [Finset.sum_const, card_monicShell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = C ^ 2 * ((Real.logb 2 (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) *
            ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ 2) := by ring
      _ = _ := by rw [hpow3]
  exact ⟨hsum_sq _ (fun ã hã => (hpt ã hã).1), hsum_sq _ (fun ã hã => (hpt ã hã).2)⟩

end F2ShortKloosterman
