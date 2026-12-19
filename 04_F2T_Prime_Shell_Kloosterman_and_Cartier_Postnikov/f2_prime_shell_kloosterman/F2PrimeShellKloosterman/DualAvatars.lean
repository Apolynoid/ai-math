module

public import F2PrimeShellKloosterman.AsymmetricAndDispersion

/-!
# Dual Avatars of the Critical Shell and Universal Subfield-Line Exclusion

This module formalizes Section 6 (**Theorem 1.5**, `thm:dual-avatars`) of
`paper_f2_prime_shell_kloosterman.tex` with zero `sorry` and zero custom `axiom` declarations:

* **Theorem 1.5(i)** (`thm_1_5_i_dfi_divisor_sign`, `thm_1_5_i_monic_divisor_sign`, and
  `thm_1_5_i_untwisted_voronoi`):
  Exact arithmetic-progression divisor-sign identities for `S_prime(M; a)` and `S(M; a)`
  (Equations (1.14)–(1.15)), together with the untwisted half-degree Voronoi completion identity
  `S(M; a) = 2^{-m} ∑_{η ∈ 𝒫_{< m - 1}} Kl_M(η, a) - 2^{-m} ∑_{η ∈ ℳ_{m - 1}} Kl_M(η, a)`.
* **Theorem 1.5(ii)(a)** (`thm_1_5_ii_a_dual_number_trace`):
  Characteristic-2 Cartier formal-derivative trace formula on `M = Q₀^2` (`Q₀ ∈ 𝒫_m`),
  `Res_∞(a ȳ_{Q₀^2} / Q₀^2) = Tr(a'(α)/(Q₀'(α)^2 y(α)) + a(α) y'(α)/(Q₀'(α)^2 y(α)^2))`
  (Equation (1.16)), proved via `Res_∞(F / Q₀^2) = Res_∞(polyOddPart F / Q₀)` and `F' = O(F)^2`.
* **Theorem 1.5(ii)(b)** (`thm_1_5_ii_b_self_reciprocal_reversal`):
  Self-reciprocal reversal duality `Res_∞(a x̄_M / M) = Res_∞(a^∨ (rev_m x)̄_M / M)` for
  self-reciprocal moduli `rev_{2m}(M) = M` (Equation (1.17)).
* **Theorem 1.5(iii)(a)** (`thm_1_5_iii_a_relative_norm_sum` and
  `thm_1_5_iii_a_artin_schreier_split`):
  Half-degree subfield relative-norm reduction `S(M; a) = ∑_{x ∈ ℳ_m} (-1)^{Tr(L_β(x) / N(x))}`
  (Equation (1.18)) and Cartesian `(u, v)` splitting on Artin–Schreier primes `M(T) = Q(T^2 + T)`.
* **Theorem 1.5(iii)(b)** (`thm_1_5_iii_b_subfield_line_exclusion`):
  Universal geometric exclusion theorem ruling out `1`-dimensional `𝔽_{2^d}`-subspaces (`d ≥ 2`)
  inside the half-degree polynomial image `𝒫_{< m}(θ) ⊂ 𝔽_{2^{2m}}`.
-/

@[expose] public section

open Polynomial F2ShortKloosterman

set_option linter.longDeclaration false

namespace F2PrimeShellKloosterman

/-! ## Section 1: Arithmetic-Progression Divisor-Sign and Untwisted Voronoi Avatars -/

open Classical in
/-- Count `ω_{𝒫_m'}(F)` of coprime degree-`m` prime divisors of `F` (with `ω_{𝒫_m'}(0) = 0`). -/
noncomputable def omegaPrimeShell (m : ℕ) (M F : F2Poly) : ℕ :=
  if F = 0 then 0 else ((primeShell m).filter (fun P => ¬ P ∣ M ∧ P ∣ F)).card

open Classical in
/-- Count `τ_m'(F)` of coprime degree-`m` monic divisors of `F` (with `τ_m'(0) = 0`). -/
noncomputable def tauMonicShell (m : ℕ) (M F : F2Poly) : ℕ :=
  if F = 0 then 0 else ((monicShell m).filter (fun x => IsCoprime x M ∧ x ∣ F)).card

private theorem finset_sum_coeff_dual {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (n : ℕ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n := by
  classical
  refine Finset.induction_on S (by simp) fun a S hna ih => ?_
  rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]

open Classical in
/-- Unified quotient-bijection divisor-sign identity for any subset `S` of coprime degree-`m`
monic denominators (`m ≥ 2`, `M ∈ ℳ_{2m}`, `a ∈ 𝒫_{< 2m}`, `gcd(a, M) = 1`). -/
theorem shell_divisor_sign_sum {m : ℕ} {M a : F2Poly} (S : Finset F2Poly)
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m))
    (ha_cop : IsCoprime a M)
    (hS : ∀ x ∈ S, x ∈ monicShell m ∧ IsCoprime x M) :
    ∑ x ∈ S, psi M (a * modInv x M) =
      ∑ k ∈ polySpace m,
        (if k.coeff (m - 1) = 0 then (1 : ℝ) else -1) *
          ((S.filter (fun x => x ∣ k * M + a)).card : ℝ) := by
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM1 : 1 ≤ M.natDegree := by omega
  have hM0 : M ≠ 0 := hM_mon.ne_zero
  let kMap : F2Poly → F2Poly := fun x => (x * ((a * modInv x M) %ₘ M) + a) /ₘ M
  have hk_props : ∀ x ∈ S,
      kMap x ∈ polySpace m ∧
      (∀ k ∈ polySpace m, x ∣ k * M + a ↔ k = kMap x) ∧
      resInf (a * modInv x M) M = (kMap x).coeff (m - 1) := by
    intro x hxS
    obtain ⟨hx_shell, hx_cop⟩ := hS x hxS
    obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx_shell
    let y := (a * modInv x M) %ₘ M
    have hy_mem : y ∈ polySpace (2 * m) := hM_deg ▸ modByMonic_mem_polySpace hM1 _
    have hM_dvd : M ∣ x * y + a := by
      have h1 : M ∣ a * (x * modInv x M + 1) :=
        dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hM1 hx_cop) a
      have h2 : M ∣ x * ((a * modInv x M) + y) := by
        refine dvd_mul_of_dvd_right ⟨(a * modInv x M) /ₘ M, ?_⟩ x
        have hq : (a * modInv x M) = y + M * ((a * modInv x M) /ₘ M) :=
          (Polynomial.modByMonic_add_div (a * modInv x M) M).symm
        calc (a * modInv x M) + y
            = (y + M * ((a * modInv x M) /ₘ M)) + y := by conv_lhs => arg 1; rw [hq]
          _ = (y + y) + M * ((a * modInv x M) /ₘ M) := by ring
          _ = _ := by rw [poly_add_self, zero_add]
      have hsum := dvd_add h1 h2
      have halg : a * (x * modInv x M + 1) + x * ((a * modInv x M) + y) =
          (x * y + a) + (x * (a * modInv x M) + x * (a * modInv x M)) := by ring
      rwa [halg, poly_add_self, add_zero] at hsum
    have hk_eq : kMap x * M = x * y + a := by
      have hm0 : (x * y + a) %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hM_dvd
      have hq := Polynomial.modByMonic_add_div (x * y + a) M
      dsimp [kMap, y] at hq hm0 ⊢
      rw [hm0, zero_add, mul_comm] at hq
      exact hq
    have hk_add : kMap x * M + a = x * y := by
      calc kMap x * M + a = (x * y + a) + a := by rw [hk_eq]
        _ = x * y := poly_add_cancel_right _ _
    have hxya_mem : x * y + a ∈ polySpace (3 * m) := by
      refine add_mem_polySpace ?_ ?_
      · rw [mem_polySpace_iff]
        by_cases hy0 : y = 0
        · rw [hy0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe (3 * m)
        · have hyd := natDegree_lt_of_mem_polySpace (by omega) hy_mem
          rw [degree_eq_natDegree (mul_ne_zero hx_mon.ne_zero hy0),
            natDegree_mul hx_mon.ne_zero hy0, hx_deg]
          exact_mod_cast (by omega : m + y.natDegree < 3 * m)
      · rw [mem_polySpace_iff]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp ha_mem)
          (by exact_mod_cast (by omega : 2 * m ≤ 3 * m))
    have hk_mem : kMap x ∈ polySpace m := by
      rw [mem_polySpace_iff]
      by_cases hk0 : kMap x = 0
      · rw [hk0, degree_zero]; exact WithBot.bot_lt_coe m
      · have hdeg_prod : (kMap x * M).degree < (3 * m : WithBot ℕ) :=
          hk_eq.symm ▸ mem_polySpace_iff.mp hxya_mem
        rw [degree_eq_natDegree (mul_ne_zero hk0 hM0), natDegree_mul hk0 hM0, hM_deg] at hdeg_prod
        have hnat : (kMap x).natDegree + 2 * m < 3 * m := WithBot.coe_lt_coe.mp hdeg_prod
        rw [degree_eq_natDegree hk0]
        exact_mod_cast (by omega : (kMap x).natDegree < m)
    have hk_unique : ∀ k ∈ polySpace m, x ∣ k * M + a ↔ k = kMap x := by
      intro k hk
      constructor
      · intro hdvd
        have hdvd_k0 : x ∣ kMap x * M + a := ⟨y, hk_add⟩
        have hsum := dvd_add hdvd hdvd_k0
        have halg : (k * M + a) + (kMap x * M + a) = (k + kMap x) * M + (a + a) := by ring
        rw [halg, poly_add_self, add_zero] at hsum
        have hdvd_diff : x ∣ k + kMap x := hx_cop.dvd_of_dvd_mul_right hsum
        have hdiff_mem : k + kMap x ∈ polySpace m := add_mem_polySpace hk hk_mem
        by_contra hne
        have hnz : k + kMap x ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
        have hle := Polynomial.natDegree_le_of_dvd hdvd_diff hnz
        have hlt := natDegree_lt_of_mem_polySpace (by omega) hdiff_mem
        omega
      · rintro rfl
        exact ⟨y, hk_add⟩
    have hres_eq : resInf (a * modInv x M) M = (kMap x).coeff (m - 1) := by
      have hc_eq := congrArg (fun P : F2Poly => P.coeff (3 * m - 1)) hk_add
      have ha_c0 : a.coeff (3 * m - 1) = 0 := by
        apply coeff_eq_zero_of_degree_lt
        exact lt_of_lt_of_le (mem_polySpace_iff.mp ha_mem)
          (by exact_mod_cast (by omega : 2 * m ≤ 3 * m - 1))
      have hlhs_c : (kMap x * M + a).coeff (3 * m - 1) = (kMap x).coeff (m - 1) := by
        rw [coeff_add, ha_c0, add_zero]
        rcases Finset.mem_image.mp hM with ⟨rM, hrM, hM_split⟩
        rw [← hM_split, mul_add, coeff_add]
        have hkr0 : (kMap x * rM).coeff (3 * m - 1) = 0 := by
          by_cases hk0 : kMap x = 0; · simp [hk0]
          by_cases hr0 : rM = 0; · simp [hr0]
          apply coeff_eq_zero_of_natDegree_lt
          have h1 := natDegree_lt_of_mem_polySpace (by omega) hk_mem
          have h2 := natDegree_lt_of_mem_polySpace (by omega) hrM
          rw [natDegree_mul hk0 hr0]; omega
        have hidx : 3 * m - 1 = (m - 1) + 2 * m := by omega
        rw [hkr0, add_zero, mul_comm (kMap x) (X ^ (2 * m)), hidx, coeff_X_pow_mul]
      have hrhs_c : (x * y).coeff (3 * m - 1) = y.coeff (2 * m - 1) := by
        rcases Finset.mem_image.mp hx_shell with ⟨rx, hrx, hx_split⟩
        rw [← hx_split, add_mul, coeff_add]
        have hry0 : (rx * y).coeff (3 * m - 1) = 0 := by
          by_cases hr0 : rx = 0; · simp [hr0]
          by_cases hy0 : y = 0; · simp [hy0]
          apply coeff_eq_zero_of_natDegree_lt
          have h1 := natDegree_lt_of_mem_polySpace (by omega) hrx
          have h2 := natDegree_lt_of_mem_polySpace (by omega) hy_mem
          rw [natDegree_mul hr0 hy0]; omega
        have hidx : 3 * m - 1 = (2 * m - 1) + m := by omega
        rw [hry0, add_zero, hidx, coeff_X_pow_mul]
      rw [hlhs_c, hrhs_c] at hc_eq
      unfold resInf
      rw [hM_deg]
      exact hc_eq.symm
    have _ := ha_cop
    exact ⟨hk_mem, hk_unique, hres_eq⟩
  have hpoint : ∀ x ∈ S, psi M (a * modInv x M) =
      ∑ k ∈ polySpace m,
        if x ∣ k * M + a then (if k.coeff (m - 1) = 0 then (1 : ℝ) else -1) else 0 := by
    intro x hxS
    obtain ⟨hk_mem, hk_uniq, hres⟩ := hk_props x hxS
    have hcongr : ∀ k ∈ polySpace m,
        (if x ∣ k * M + a then (if k.coeff (m - 1) = 0 then (1 : ℝ) else -1) else 0) =
          if k = kMap x then (if k.coeff (m - 1) = 0 then (1 : ℝ) else -1) else 0 := by
      intro k hk
      simp only [hk_uniq k hk]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (polySpace m) (kMap x)]
    simp only [hk_mem, ↓reduceIte, psi, hres]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem k_mul_M_add_a_ne_zero {d : ℕ} {M a : F2Poly}
    (hd : 1 ≤ d) (hM : M ∈ monicShell d) (ha_cop : IsCoprime a M) (k : F2Poly) :
    k * M + a ≠ 0 := by
  intro hz
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hka : a = M * k := by
    calc a = k * M + (k * M + a) := (poly_add_cancel_left _ _).symm
      _ = M * k := by rw [hz, add_zero, mul_comm]
  have hdvd : M ∣ a := ⟨k, hka⟩
  rcases ha_cop with ⟨u, v, huv⟩
  have hM1 : M ∣ 1 := by
    rw [← huv, hka]
    exact ⟨u * k + v, by ring⟩
  have hunit : IsUnit M := isUnit_of_dvd_one hM1
  have hMeq1 : M = 1 := (isUnit_iff_eq_one M).mp hunit
  rw [hMeq1, natDegree_one] at hM_deg
  omega

open Classical in
/-- **Theorem 1.5(i), Equation (1.14) (`eq:dfi-avatar`):**
`S_prime(M; a) = ∑_{k ∈ 𝒫_{< m}} (-1)^{[T^{m - 1}] k} ω_{𝒫_m'}(k M + a)`. -/
theorem thm_1_5_i_dfi_divisor_sign {m : ℕ} {M a : F2Poly}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m))
    (ha_cop : IsCoprime a M) :
    primeKloostermanSum m M a =
      ∑ k ∈ polySpace m,
        (if k.coeff (m - 1) = 0 then (1 : ℝ) else -1) *
          (omegaPrimeShell m M (k * M + a) : ℝ) := by
  let S := (primeShell m).filter (fun P => ¬ P ∣ M)
  have hS : ∀ P ∈ S, P ∈ monicShell m ∧ IsCoprime P M := by
    intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨hP_mon, hP_deg, hP_irr⟩ := mem_primeShell_iff.mp hP.1
    exact ⟨mem_monicShell_iff.mpr ⟨hP_mon, hP_deg⟩,
      irreducible_isCoprime_of_not_dvd hP_irr hP.2⟩
  unfold primeKloostermanSum
  rw [shell_divisor_sign_sum S hm hM ha_mem ha_cop hS]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  have hnz : k * M + a ≠ 0 := k_mul_M_add_a_ne_zero (by omega) hM ha_cop k
  unfold omegaPrimeShell
  simp only [hnz, ↓reduceIte, S, Finset.filter_filter]

open Classical in
/-- **Theorem 1.5(i), Equation (1.15) first equality (`eq:voronoi-avatar`):**
`S(M; a) = ∑_{k ∈ 𝒫_{< m}} (-1)^{[T^{m - 1}] k} τ_m'(k M + a)`. -/
theorem thm_1_5_i_monic_divisor_sign {m : ℕ} {M a : F2Poly}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m))
    (ha_cop : IsCoprime a M) :
    criticalKloostermanSum m M a =
      ∑ k ∈ polySpace m,
        (if k.coeff (m - 1) = 0 then (1 : ℝ) else -1) *
          (tauMonicShell m M (k * M + a) : ℝ) := by
  let S := (monicShell m).filter (fun x => IsCoprime x M)
  have hS : ∀ x ∈ S, x ∈ monicShell m ∧ IsCoprime x M := fun x hx => Finset.mem_filter.mp hx
  unfold criticalKloostermanSum kloostermanSumBare kloostermanSum
  simp only [mul_one]
  rw [shell_divisor_sign_sum S hm hM ha_mem ha_cop hS]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  have hnz : k * M + a ≠ 0 := k_mul_M_add_a_ne_zero (by omega) hM ha_cop k
  unfold tauMonicShell
  simp only [hnz, ↓reduceIte, S, Finset.filter_filter]

open Classical in
/-- **Theorem 1.5(i), Equation (1.15) second equality (`eq:voronoi-avatar`):
Untwisted Voronoi completion identity at the half-degree critical shell.** -/
theorem thm_1_5_i_untwisted_voronoi {m : ℕ} {M a : F2Poly}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) :
    criticalKloostermanSum m M a =
      ((1 : ℝ) / (2 : ℝ) ^ m) *
        ((∑ η ∈ polySpace (m - 1), completeKloosterman M η a) -
          (∑ η ∈ monicShell (m - 1), completeKloosterman M η a)) := by
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM1 : 1 ≤ M.natDegree := by omega
  have hbij : criticalKloostermanSum m M a =
      ∑ u ∈ (polySpace m).filter (fun u => IsCoprime (X ^ m + u) M),
        psi M (a * modInv (X ^ m + u) M) := by
    unfold criticalKloostermanSum kloostermanSumBare kloostermanSum
    simp only [mul_one]
    symm
    refine Finset.sum_bij (fun u _ => X ^ m + u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_image_of_mem _ hu.1, hu.2⟩
    · intro u₁ _ u₂ _ heq; exact add_left_cancel heq
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨u, hu, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hx.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij, short_window_subspace_completion (by omega : 1 ≤ 2 * m) (by omega : m ≤ 2 * m) hM]
  have hsub : 2 * m - m = m := by omega
  have hpow_ratio : (2 : ℝ) ^ m / (2 : ℝ) ^ (2 * m) = (1 : ℝ) / (2 : ℝ) ^ m := by
    have h2m : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
      rw [← pow_add, show m + m = 2 * m by omega]
    rw [h2m]
    have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hne]
  rw [hsub, hpow_ratio]
  congr 1
  have hm_eq : m = (m - 1) + 1 := by omega
  have hunion : polySpace m = polySpace (m - 1) ∪ monicShell (m - 1) := by
    conv_lhs => rw [hm_eq]
    rfl
  have hdisj : Disjoint (polySpace (m - 1)) (monicShell (m - 1)) := by
    rw [Finset.disjoint_left]
    intro η h1 h2
    obtain ⟨hη_mon, hη_deg⟩ := mem_monicShell_iff.mp h2
    have hlt := mem_polySpace_iff.mp h1
    rw [degree_eq_natDegree hη_mon.ne_zero, hη_deg] at hlt
    exact lt_irrefl _ hlt
  rw [hunion, Finset.sum_union hdisj]
  have h1 : ∀ η ∈ polySpace (m - 1),
      psi M (η * X ^ m) * completeKloosterman M η a = completeKloosterman M η a := by
    intro η hη
    have hpsi1 : psi M (η * X ^ m) = 1 := by
      by_cases hη0 : η = 0
      · rw [hη0, zero_mul, psi_zero]
      · have hd := natDegree_lt_of_mem_polySpace (by omega) hη
        have hres0 : resInf (η * X ^ m) M = 0 := by
          apply resInf_of_degree_lt_pred hM1
          rw [degree_eq_natDegree (mul_ne_zero hη0 (monic_X_pow m).ne_zero),
            natDegree_mul hη0 (monic_X_pow m).ne_zero, natDegree_X_pow, hM_deg]
          exact_mod_cast (by omega : η.natDegree + m < 2 * m - 1)
        simp [psi, hres0]
    rw [hpsi1, one_mul]
  have h2 : ∀ η ∈ monicShell (m - 1),
      psi M (η * X ^ m) * completeKloosterman M η a = -completeKloosterman M η a := by
    intro η hη
    obtain ⟨hη_mon, hη_deg⟩ := mem_monicShell_iff.mp hη
    have hmon : (η * X ^ m).Monic := hη_mon.mul (monic_X_pow m)
    have hdeg : (η * X ^ m).natDegree = 2 * m - 1 := by
      rw [natDegree_mul hη_mon.ne_zero (monic_X_pow m).ne_zero, hη_deg, natDegree_X_pow]; omega
    have hmem : η * X ^ m ∈ polySpace M.natDegree := by
      rw [mem_polySpace_iff, degree_eq_natDegree hmon.ne_zero, hdeg, hM_deg]
      exact_mod_cast (by omega : 2 * m - 1 < 2 * m)
    have hres1 : resInf (η * X ^ m) M = 1 := by
      rw [resInf, modByMonic_eq_self_of_mem_polySpace hM1 hmem, hM_deg, ← hdeg]
      exact hmon
    have hpsi_neg : psi M (η * X ^ m) = -1 := by simp [psi, hres1]
    rw [hpsi_neg, neg_one_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ## Section 2: Dual-Number Trace Formula on `Q₀^2` and Self-Reciprocal Reversal Duality -/

/-- Exact characteristic-2 formal derivative identity `F'(T) = (polyOddPart F)^2`. -/
theorem derivative_eq_polyOddPart_sq (F : F2Poly) :
    Polynomial.derivative F = (polyOddPart F) ^ 2 := by
  conv_lhs => rw [← polyEvenOdd_decomp F]
  rw [map_add, derivative_sq_eq_zero, zero_add, derivative_X_mul_sq]

/-- Multiplying by a square shifts the odd Cartier component linearly:
`polyOddPart (W * Q₀^2) = polyOddPart W * Q₀`. -/
theorem polyOddPart_mul_sq (W Q₀ : F2Poly) :
    polyOddPart (W * Q₀ ^ 2) = polyOddPart W * Q₀ := by
  let E := polyEvenPart W * Q₀
  let O := polyOddPart W * Q₀
  have hdecomp : E ^ 2 + X * O ^ 2 = W * Q₀ ^ 2 := by
    calc E ^ 2 + X * O ^ 2
        = ((polyEvenPart W) ^ 2 + X * (polyOddPart W) ^ 2) * Q₀ ^ 2 := by dsimp [E, O]; ring
      _ = W * Q₀ ^ 2 := by rw [polyEvenOdd_decomp]
  ext k
  rw [coeff_polyOddPart, ← hdecomp, coeff_add, coeff_sq_odd, zero_add,
    coeff_X_mul, coeff_sq_even]

/-- Cartier square-denominator residue reduction: for any `Q₀ ∈ ℳ_m` (`m ≥ 1`) and `F ∈ 𝔽₂[T]`,
`Res_∞(F / Q₀^2) = Res_∞(polyOddPart F / Q₀)`. -/
theorem resInf_sq_eq_resInf_polyOddPart {m : ℕ} {Q₀ : F2Poly}
    (hm : 1 ≤ m) (hQ₀ : Q₀ ∈ monicShell m) (F : F2Poly) :
    resInf F (Q₀ ^ 2) = resInf (polyOddPart F) Q₀ := by
  obtain ⟨hQ_mon, hQ_deg⟩ := mem_monicShell_iff.mp hQ₀
  have hQ1 : 1 ≤ Q₀.natDegree := hQ_deg ▸ hm
  have hQ2_deg : (Q₀ ^ 2).natDegree = 2 * m := by rw [natDegree_pow, hQ_deg]
  have hQ2_1 : 1 ≤ (Q₀ ^ 2).natDegree := by omega
  let R := F %ₘ (Q₀ ^ 2)
  let W := F /ₘ (Q₀ ^ 2)
  have hR_mem : R ∈ polySpace (2 * m) := hQ2_deg ▸ modByMonic_mem_polySpace hQ2_1 F
  have hF_eq : F = R + W * Q₀ ^ 2 := by
    have hq := Polynomial.modByMonic_add_div F (Q₀ ^ 2)
    calc F = R + Q₀ ^ 2 * W := hq.symm
      _ = R + W * Q₀ ^ 2 := by ring
  have hodd_F : polyOddPart F = polyOddPart R + polyOddPart W * Q₀ := by
    rw [hF_eq, polyOddPart_add, polyOddPart_mul_sq]
  have hoddR_mem : polyOddPart R ∈ polySpace Q₀.natDegree :=
    hQ_deg.symm ▸ polyOddPart_mem_polySpace hR_mem
  have hmod_eq : (polyOddPart F) %ₘ Q₀ = polyOddPart R := by
    rw [hodd_F, mul_comm (polyOddPart W) Q₀, add_modByMonic_eq hQ_mon.ne_zero,
      Polynomial.self_mul_modByMonic hQ_mon, add_zero,
      modByMonic_eq_self_of_mem_polySpace hQ1 hoddR_mem]
  unfold resInf
  rw [hQ2_deg, hQ_deg, hmod_eq]
  have hidx : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  change R.coeff (2 * m - 1) = (polyOddPart R).coeff (m - 1)
  rw [hidx, coeff_polyOddPart]

open Classical in
/-- Frobenius invariance of the absolute trace on `𝔽_{2^m}`: `Tr(z^2) = Tr(z)`. -/
theorem traceF2m_sq {m : ℕ} (hm : 1 ≤ m) (z : F2m m) :
    traceF2m (z ^ 2) = traceF2m z := by
  apply (algebraMap F2 (F2m m)).injective
  rw [algebraMap_traceF2m hm, algebraMap_traceF2m hm]
  have hpow : ∀ j : ℕ, (z ^ 2) ^ (2 ^ j) = z ^ (2 ^ (j + 1)) := fun j => by
    rw [← pow_mul, ← pow_succ']
  simp_rw [hpow]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, pow_one, f2m_pow_card hm z]

open Classical in
/-- **Theorem 1.5(ii)(a), Equation (1.16) (`eq:dual-number-trace`):
Dual-number formal-derivative trace formula on `M = Q₀^2` (`Q₀ ∈ 𝒫_m`).** -/
theorem thm_1_5_ii_a_dual_number_trace {m : ℕ} {Q₀ : F2Poly} {α : F2m m}
    (hm : 1 ≤ m) (hQ₀ : Q₀ ∈ primeShell m) (hroot : aeval α Q₀ = 0)
    (a y : F2Poly) (hndvd : ¬ Q₀ ∣ y) :
    aeval α Q₀.derivative ≠ 0 ∧
    aeval α y ≠ 0 ∧
    resInf (a * modInv y (Q₀ ^ 2)) (Q₀ ^ 2) =
      traceF2m (aeval α a.derivative / (aeval α Q₀.derivative ^ 2 * aeval α y) +
        (aeval α a * aeval α y.derivative) / (aeval α Q₀.derivative ^ 2 * aeval α y ^ 2)) := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ₀
  have hQ_shell : Q₀ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hQ_mon, hQ_deg⟩
  have hQ1 : 1 ≤ Q₀.natDegree := hQ_deg ▸ hm
  have hQ2_1 : 1 ≤ (Q₀ ^ 2).natDegree := by rw [natDegree_pow, hQ_deg]; omega
  have hy_cop : IsCoprime y Q₀ := (irreducible_isCoprime_of_not_dvd hQ_irr hndvd).symm
  have hy_cop2 : IsCoprime y (Q₀ ^ 2) := hy_cop.pow_right
  let G := modInv y Q₀
  have hG_inv : Q₀ ∣ y * G + 1 := dvd_mul_modInv_add_one hQ1 hy_cop
  have hyG_α : aeval α y * aeval α G = 1 := by
    rcases hG_inv with ⟨q, hq⟩
    have h0 : aeval α (y * G + 1) = 0 := by rw [hq, map_mul, hroot, zero_mul]
    rw [map_add, map_mul, map_one] at h0
    have h1 : aeval α y * aeval α G + 1 + 1 = 0 + 1 := congrArg (· + 1) h0
    rwa [add_assoc, f2m_add_self, add_zero, zero_add] at h1
  have hy_α_ne : aeval α y ≠ 0 := left_ne_zero_of_mul_eq_one hyG_α
  have hlift_inv : Q₀ ^ 2 ∣ modInv y (Q₀ ^ 2) + y * G ^ 2 := by
    have h1 : Q₀ ^ 2 ∣ y * modInv y (Q₀ ^ 2) + 1 := dvd_mul_modInv_add_one hQ2_1 hy_cop2
    have h2 : Q₀ ^ 2 ∣ y * (y * G ^ 2) + 1 := by
      have hsq : Q₀ ^ 2 ∣ (y * G + 1) ^ 2 := pow_dvd_pow_of_dvd hG_inv 2
      have halg : (y * G + 1) ^ 2 = y * (y * G ^ 2) + 1 := by
        rw [poly_add_sq]; ring
      rwa [halg] at hsq
    have hsum := dvd_add h1 h2
    have halg : (y * modInv y (Q₀ ^ 2) + 1) + (y * (y * G ^ 2) + 1) =
        y * (modInv y (Q₀ ^ 2) + y * G ^ 2) + (1 + 1) := by ring
    rw [halg, poly_add_self, add_zero] at hsum
    exact hy_cop2.symm.dvd_of_dvd_mul_left hsum
  let F := a * (y * G ^ 2)
  have hres_F : resInf (a * modInv y (Q₀ ^ 2)) (Q₀ ^ 2) = resInf F (Q₀ ^ 2) := by
    apply resInf_congr
    have halg : a * modInv y (Q₀ ^ 2) + F = a * (modInv y (Q₀ ^ 2) + y * G ^ 2) := by
      dsimp [F]; ring
    rw [halg]
    exact dvd_mul_of_dvd_right hlift_inv a
  obtain ⟨hQ'_eq_D, hD_ne, htrace_odd⟩ :=
    resInf_eq_traceF2m_of_primeShell hm hQ₀ hroot (polyOddPart F)
  have hQ'_ne : aeval α Q₀.derivative ≠ 0 := hQ'_eq_D.symm ▸ hD_ne
  refine ⟨hQ'_ne, hy_α_ne, ?_⟩
  rw [hres_F, resInf_sq_eq_resInf_polyOddPart hm hQ_shell F, htrace_odd, ← hQ'_eq_D]
  have hmod_eval : aeval α ((polyOddPart F) %ₘ Q₀) = aeval α (polyOddPart F) := by
    have hq := (Polynomial.modByMonic_add_div (polyOddPart F) Q₀).symm
    conv_rhs => rw [hq]
    rw [map_add, map_mul, hroot, zero_mul, add_zero]
  rw [hmod_eval, ← traceF2m_sq hm]
  congr 1
  have hF_deriv : F.derivative = (a.derivative * y + a * y.derivative) * G ^ 2 := by
    dsimp [F]
    rw [← mul_assoc, Polynomial.derivative_mul, derivative_sq_eq_zero, mul_zero, add_zero,
      Polynomial.derivative_mul]
  have hodd_sq_eval : (aeval α (polyOddPart F)) ^ 2 =
      (aeval α a.derivative * aeval α y + aeval α a * aeval α y.derivative) * (aeval α G) ^ 2 := by
    rw [← map_pow, ← derivative_eq_polyOddPart_sq, hF_deriv, map_mul, map_add,
      map_mul, map_mul, map_pow]
  rw [div_pow, hodd_sq_eval]
  have hG_eq : aeval α G = (aeval α y)⁻¹ := eq_inv_of_mul_eq_one_right hyG_α
  rw [hG_eq]
  field_simp [hQ'_ne, hy_α_ne]

/-- Degree-`d` polynomial reversal `rev_d(f)(T) := ∑_{j = 0}^d ([T^j] f) T^{d - j}`. -/
noncomputable def polyRev (d : ℕ) (f : F2Poly) : F2Poly :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.monomial (d - j) (f.coeff j)

@[simp]
theorem coeff_polyRev (d : ℕ) (f : F2Poly) (k : ℕ) :
    (polyRev d f).coeff k = if k ≤ d then f.coeff (d - k) else 0 := by
  unfold polyRev
  rw [finset_sum_coeff_dual]
  split_ifs with hk
  · rw [Finset.sum_eq_single (d - k)]
    · rw [coeff_monomial]; simp [show d - (d - k) = k by omega]
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [coeff_monomial]
      have hne2 : d - j ≠ k := by omega
      simp [hne2]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [coeff_monomial]
    have hne2 : d - j ≠ k := by omega
    simp [hne2]

theorem polyRev_mem_polySpace (d : ℕ) (f : F2Poly) :
    polyRev d f ∈ polySpace (d + 1) := by
  rw [mem_polySpace_iff]
  by_cases hz : polyRev d f = 0
  · rw [hz, degree_zero]; exact WithBot.bot_lt_coe (d + 1)
  · refine (Polynomial.degree_lt_iff_coeff_zero _ (d + 1)).mpr fun k hk => ?_
    rw [coeff_polyRev]
    have hnot : ¬ k ≤ d := by omega
    simp [hnot]

theorem polyRev_add (d : ℕ) (f g : F2Poly) :
    polyRev d (f + g) = polyRev d f + polyRev d g := by
  ext k
  rw [coeff_add, coeff_polyRev, coeff_polyRev, coeff_polyRev]
  split_ifs with hk
  · exact coeff_add f g (d - k)
  · simp

theorem polyRev_mul {d₁ d₂ : ℕ} {f g : F2Poly}
    (hf : f ∈ polySpace (d₁ + 1)) (hg : g ∈ polySpace (d₂ + 1)) :
    polyRev (d₁ + d₂) (f * g) = polyRev d₁ f * polyRev d₂ g := by
  have hf_zero : ∀ i : ℕ, d₁ < i → f.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (mem_polySpace_iff.mp hf) (by exact_mod_cast (by omega : d₁ + 1 ≤ i)))
  have hg_zero : ∀ j : ℕ, d₂ < j → g.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (mem_polySpace_iff.mp hg) (by exact_mod_cast (by omega : d₂ + 1 ≤ j)))
  ext k
  rw [coeff_polyRev, Polynomial.coeff_mul]
  split_ifs with hk
  · rw [Polynomial.coeff_mul]
    let A := (Finset.antidiagonal (d₁ + d₂ - k)).filter (fun p => p.1 ≤ d₁ ∧ p.2 ≤ d₂)
    let B := (Finset.antidiagonal k).filter (fun q => q.1 ≤ d₁ ∧ q.2 ≤ d₂)
    have hlhs : ∑ p ∈ Finset.antidiagonal (d₁ + d₂ - k), f.coeff p.1 * g.coeff p.2 =
        ∑ p ∈ A, f.coeff p.1 * g.coeff p.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      rw [Finset.mem_filter] at hnot
      by_cases h1 : p.1 ≤ d₁
      · have h2 : d₂ < p.2 := by
          have : ¬ (p.1 ≤ d₁ ∧ p.2 ≤ d₂) := fun h => hnot ⟨hp, h⟩
          omega
        rw [hg_zero p.2 h2, mul_zero]
      · rw [hf_zero p.1 (by omega), zero_mul]
    have hrhs : ∑ q ∈ Finset.antidiagonal k, (polyRev d₁ f).coeff q.1 * (polyRev d₂ g).coeff q.2 =
        ∑ q ∈ B, (polyRev d₁ f).coeff q.1 * (polyRev d₂ g).coeff q.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
      rw [Finset.mem_filter] at hnot
      by_cases h1 : q.1 ≤ d₁
      · have h2 : ¬ q.2 ≤ d₂ := fun h => hnot ⟨hq, h1, h⟩
        simp only [coeff_polyRev, h2, ↓reduceIte, mul_zero]
      · simp only [coeff_polyRev, h1, ↓reduceIte, zero_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => (d₁ - p.1, d₂ - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      ext <;> omega
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hq
      refine ⟨(d₁ - q.1, d₂ - q.2), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_antidiagonal]; omega
      · dsimp only; ext <;> omega
    · intro p hp
      rw [Finset.mem_filter] at hp
      dsimp only
      have h1 : d₁ - p.1 ≤ d₁ := by omega
      have h2 : d₂ - p.2 ≤ d₂ := by omega
      simp only [coeff_polyRev, h1, h2, ↓reduceIte]
      congr 2 <;> omega
  · symm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    by_cases h1 : q.1 ≤ d₁
    · have h2 : ¬ q.2 ≤ d₂ := by omega
      simp only [coeff_polyRev, h2, ↓reduceIte, mul_zero]
    · simp only [coeff_polyRev, h1, ↓reduceIte, zero_mul]

/-- **Theorem 1.5(ii)(b), Equation (1.17) (`eq:reversal-duality`):
Self-reciprocal reversal duality on the half-degree critical shell.** -/
theorem thm_1_5_ii_b_self_reciprocal_reversal {m : ℕ} {M a x : F2Poly}
    (hm : 1 ≤ m) (hM : M ∈ monicShell (2 * m)) (hM_rev : polyRev (2 * m) M = M)
    (ha : a ∈ polySpace (2 * m)) (hx : x ∈ monicShell m)
    (hx0 : x.coeff 0 = 1) (hx_cop : IsCoprime x M) :
    IsCoprime (polyRev m x) M ∧
    resInf (a * modInv x M) M =
      resInf (((polyRev (3 * m - 2) a) %ₘ M) * modInv (polyRev m x) M) M := by
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
  have hM1 : 1 ≤ M.natDegree := by omega
  have hM0_ne : M ≠ 0 := hM_mon.ne_zero
  have hM_c0 : M.coeff 0 = 1 := by
    have hc := congrArg (fun P : F2Poly => P.coeff (2 * m)) hM_rev
    simp only [coeff_polyRev, le_rfl, ↓reduceIte, Nat.sub_self] at hc
    rw [← hM_deg] at hc
    exact hc.trans hM_mon.leadingCoeff
  have hx_mem_p1 : x ∈ polySpace (m + 1) := by
    rw [mem_polySpace_iff, degree_eq_natDegree hx_mon.ne_zero, hx_deg]
    exact_mod_cast Nat.lt_succ_self m
  have hM_mem_p1 : M ∈ polySpace (2 * m + 1) := by
    rw [mem_polySpace_iff, degree_eq_natDegree hM0_ne, hM_deg]
    exact_mod_cast Nat.lt_succ_self (2 * m)
  -- 1. Prove `IsCoprime (polyRev m x) M` by reversing the Bezout congruence `x u + v M = 1`:
  have hrev_cop : IsCoprime (polyRev m x) M := by
    let u := (modInv x M) %ₘ M
    have hu_mem : u ∈ polySpace ((2 * m - 1) + 1) := by
      have h2m : (2 * m - 1) + 1 = 2 * m := by omega
      rw [h2m]
      exact hM_deg ▸ modByMonic_mem_polySpace hM1 _
    have hxu_dvd : M ∣ x * u + 1 := by
      have h1 := dvd_mul_modInv_add_one hM1 hx_cop
      have h2 : M ∣ x * (modInv x M + u) := by
        refine dvd_mul_of_dvd_right ⟨(modInv x M) /ₘ M, ?_⟩ x
        have hq := (Polynomial.modByMonic_add_div (modInv x M) M).symm
        calc modInv x M + u
            = (u + M * ((modInv x M) /ₘ M)) + u := by conv_lhs => arg 1; rw [hq]
          _ = (u + u) + M * ((modInv x M) /ₘ M) := by ring
          _ = _ := by rw [poly_add_self, zero_add]
      have hsum := dvd_add h1 h2
      have halg : (x * modInv x M + 1) + x * (modInv x M + u) =
          (x * u + 1) + (x * modInv x M + x * modInv x M) := by ring
      rwa [halg, poly_add_self, add_zero] at hsum
    let v := (x * u + 1) /ₘ M
    have hv_eq : x * u + v * M = 1 := by
      have hm0 : (x * u + 1) %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0_ne).mp hxu_dvd
      have hq := Polynomial.modByMonic_add_div (x * u + 1) M
      dsimp [v]; rw [hm0, zero_add] at hq
      calc x * u + ((x * u + 1) /ₘ M) * M
          = x * u + ((x * u + 1)) := by rw [mul_comm _ M, hq]
        _ = (x * u + x * u) + 1 := by ring
        _ = 1 := by rw [poly_add_self, zero_add]
    have hv_mem : v ∈ polySpace ((m - 1) + 1) := by
      have hm1_eq : (m - 1) + 1 = m := by omega
      rw [hm1_eq, mem_polySpace_iff]
      by_cases hv0 : v = 0
      · rw [hv0, degree_zero]; exact WithBot.bot_lt_coe m
      · have hxu1_mem : x * u + 1 ∈ polySpace (3 * m) := by
          refine add_mem_polySpace ?_ ?_
          · rw [mem_polySpace_iff]
            by_cases hu0 : u = 0
            · rw [hu0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe (3 * m)
            · have hud := natDegree_lt_of_mem_polySpace (by omega) hu_mem
              rw [degree_eq_natDegree (mul_ne_zero hx_mon.ne_zero hu0),
                natDegree_mul hx_mon.ne_zero hu0, hx_deg]
              exact_mod_cast (by omega : m + u.natDegree < 3 * m)
          · rw [mem_polySpace_iff, degree_one]
            exact_mod_cast (by omega : 0 < 3 * m)
        have hvM_eq : v * M = x * u + 1 := by
          calc v * M = x * u + (x * u + v * M) := (poly_add_cancel_left _ _).symm
            _ = x * u + 1 := by rw [hv_eq, add_comm]
        have hdeg_lt : (v * M).degree < (3 * m : WithBot ℕ) :=
          hvM_eq.symm ▸ mem_polySpace_iff.mp hxu1_mem
        rw [degree_eq_natDegree (mul_ne_zero hv0 hM0_ne),
          natDegree_mul hv0 hM0_ne, hM_deg] at hdeg_lt
        have hnat : v.natDegree + 2 * m < 3 * m := WithBot.coe_lt_coe.mp hdeg_lt
        rw [degree_eq_natDegree hv0]
        exact_mod_cast (by omega : v.natDegree < m)
    have hrev_bez := congrArg (polyRev (3 * m - 1)) hv_eq
    have hd1 : 3 * m - 1 = m + (2 * m - 1) := by omega
    have hd2 : 3 * m - 1 = (m - 1) + 2 * m := by omega
    have hrev1 : polyRev (3 * m - 1) 1 = X ^ (3 * m - 1) := by
      ext k
      rw [coeff_polyRev, coeff_X_pow, Polynomial.coeff_one]
      by_cases hkeq : k = 3 * m - 1
      · subst hkeq; simp
      · by_cases hk : k ≤ 3 * m - 1
        · have hne0 : 3 * m - 1 - k ≠ 0 := by omega
          simp [hk, hkeq, hne0]
        · simp [hk, hkeq]
    rw [polyRev_add, hrev1] at hrev_bez
    have hterm1 : polyRev (3 * m - 1) (x * u) = polyRev m x * polyRev (2 * m - 1) u := by
      conv_lhs => rw [hd1]
      exact polyRev_mul hx_mem_p1 hu_mem
    have hterm2 : polyRev (3 * m - 1) (v * M) = polyRev (m - 1) v * M := by
      conv_lhs => rw [hd2]
      rw [polyRev_mul hv_mem hM_mem_p1, hM_rev]
    rw [hterm1, hterm2] at hrev_bez
    have hXM_cop : IsCoprime (X ^ (3 * m - 1)) M := by
      have hX1 : IsCoprime (X : F2Poly) M := by
        have hc0 : (M + 1).coeff 0 = 0 := by
          rw [coeff_add, hM_c0, Polynomial.coeff_one]; decide
        rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨qM, hqM⟩
        refine ⟨qM, 1, ?_⟩
        calc qM * X + 1 * M = (X * qM) + M := by ring
          _ = (M + 1) + M := by rw [← hqM]
          _ = (M + M) + 1 := by ring
          _ = 1 := by rw [poly_add_self, zero_add]
      exact hX1.pow_left
    rcases hXM_cop with ⟨w₁, w₂, hw⟩
    refine ⟨w₁ * polyRev (2 * m - 1) u, w₁ * polyRev (m - 1) v + w₂, ?_⟩
    calc (w₁ * polyRev (2 * m - 1) u) * polyRev m x + (w₁ * polyRev (m - 1) v + w₂) * M
        = w₁ * (polyRev m x * polyRev (2 * m - 1) u + polyRev (m - 1) v * M) + w₂ * M := by ring
      _ = 1 := by rw [hrev_bez, hw]
  refine ⟨hrev_cop, ?_⟩
  -- 2. Prove the residue reversal identity via `z = (a x̄_M) mod M` and `z' = (X a x̄_M) mod M`:
  let z := (a * modInv x M) %ₘ M
  let z' := (X * a * modInv x M) %ₘ M
  have hz_mem : z ∈ polySpace (2 * m) := hM_deg ▸ modByMonic_mem_polySpace hM1 _
  have hz'_mem : z' ∈ polySpace ((2 * m - 1) + 1) := by
    have h2m : (2 * m - 1) + 1 = 2 * m := by omega
    rw [h2m]
    exact hM_deg ▸ modByMonic_mem_polySpace hM1 _
  have hz'_eq : z' = X * z + Polynomial.C (z.coeff (2 * m - 1)) * M := by
    let R₀ := X * z + Polynomial.C (z.coeff (2 * m - 1)) * M
    have hR₀_mem : R₀ ∈ polySpace M.natDegree := by
      rw [hM_deg, mem_polySpace_iff]
      by_cases hR0 : R₀ = 0
      · rw [hR0, degree_zero]; exact WithBot.bot_lt_coe (2 * m)
      · refine (Polynomial.degree_lt_iff_coeff_zero _ (2 * m)).mpr fun k hk => ?_
        change (X * z + Polynomial.C (z.coeff (2 * m - 1)) * M).coeff k = 0
        rw [coeff_add, coeff_C_mul]
        by_cases hkeq : k = 2 * m
        · subst hkeq
          have hidx : 2 * m = (2 * m - 1) + 1 := by omega
          conv_lhs => arg 1; rw [hidx]
          rw [coeff_X_mul, ← hM_deg, ← Polynomial.leadingCoeff, hM_mon.leadingCoeff,
            mul_one, hM_deg, f2_add_self]
        · have hgt : 2 * m < k := by omega
          have hXz0 : (X * z).coeff k = 0 := by
            have hk1 : k = (k - 1) + 1 := by omega
            rw [hk1, coeff_X_mul]
            exact coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (mem_polySpace_iff.mp hz_mem)
                (by exact_mod_cast (by omega : 2 * m ≤ k - 1)))
          have hM_k0 : M.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hXz0, hM_k0, mul_zero, add_zero]
    have hdiv : M ∣ (X * a * modInv x M) + R₀ := by
      have hq := (Polynomial.modByMonic_add_div (a * modInv x M) M).symm
      use X * ((a * modInv x M) /ₘ M) + Polynomial.C (z.coeff (2 * m - 1))
      dsimp [R₀]
      calc X * a * modInv x M + (X * z + Polynomial.C (z.coeff (2 * m - 1)) * M)
          = X * (a * modInv x M) + X * z + Polynomial.C (z.coeff (2 * m - 1)) * M := by ring
        _ = X * (z + M * ((a * modInv x M) /ₘ M)) + X * z +
              Polynomial.C (z.coeff (2 * m - 1)) * M := by dsimp [z]; nth_rw 1 [hq]
        _ = (X * z + X * z) +
              M * (X * ((a * modInv x M) /ₘ M) + Polynomial.C (z.coeff (2 * m - 1))) := by ring
        _ = _ := by rw [poly_add_self, zero_add]
    have hm0 : ((X * a * modInv x M) + R₀) %ₘ M = 0 :=
      (dvd_iff_modByMonic_eq_zero hM0_ne).mp hdiv
    rw [add_modByMonic_eq hM0_ne, modByMonic_eq_self_of_mem_polySpace hM1 hR₀_mem] at hm0
    exact (poly_add_eq_zero_iff _ _).mp hm0
  have hz'_c0 : z'.coeff 0 = resInf (a * modInv x M) M := by
    have hc := congrArg (fun P : F2Poly => P.coeff 0) hz'_eq
    rw [coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, hM_c0, mul_one] at hc
    unfold resInf
    rw [hM_deg]
    dsimp [z] at hc
    exact hc
  -- 3. Reverse `x * z' + k * M = X * a`:
  have hM_dvd_xza : M ∣ x * z' + X * a := by
    have h1 : M ∣ (X * a) * (x * modInv x M + 1) :=
      dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hM1 hx_cop) (X * a)
    have h2 : M ∣ x * ((X * a * modInv x M) + z') := by
      refine dvd_mul_of_dvd_right ⟨(X * a * modInv x M) /ₘ M, ?_⟩ x
      have hq := (Polynomial.modByMonic_add_div (X * a * modInv x M) M).symm
      calc X * a * modInv x M + z'
          = (z' + M * ((X * a * modInv x M) /ₘ M)) + z' := by dsimp [z']; nth_rw 1 [hq]
        _ = (z' + z') + M * ((X * a * modInv x M) /ₘ M) := by ring
        _ = _ := by rw [poly_add_self, zero_add]
    have hsum := dvd_add h1 h2
    have halg : (X * a) * (x * modInv x M + 1) + x * ((X * a * modInv x M) + z') =
        (x * z' + X * a) + (x * (X * a * modInv x M) + x * (X * a * modInv x M)) := by ring
    rwa [halg, poly_add_self, add_zero] at hsum
  let k := (x * z' + X * a) /ₘ M
  have hk_eq : x * z' + k * M = X * a := by
    have hm0 : (x * z' + X * a) %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0_ne).mp hM_dvd_xza
    have hq := Polynomial.modByMonic_add_div (x * z' + X * a) M
    dsimp [k]; rw [hm0, zero_add] at hq
    calc x * z' + ((x * z' + X * a) /ₘ M) * M
        = x * z' + (x * z' + X * a) := by rw [mul_comm _ M, hq]
      _ = (x * z' + x * z') + X * a := by ring
      _ = X * a := by rw [poly_add_self, zero_add]
  have hk_mem : k ∈ polySpace ((m - 1) + 1) := by
    have hm1_eq : (m - 1) + 1 = m := by omega
    rw [hm1_eq, mem_polySpace_iff]
    by_cases hk0 : k = 0
    · rw [hk0, degree_zero]; exact WithBot.bot_lt_coe m
    · have htot_mem : x * z' + X * a ∈ polySpace (3 * m) := by
        refine add_mem_polySpace ?_ ?_
        · rw [mem_polySpace_iff]
          by_cases hz0 : z' = 0
          · rw [hz0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe (3 * m)
          · have hzd := natDegree_lt_of_mem_polySpace (by omega) hz'_mem
            rw [degree_eq_natDegree (mul_ne_zero hx_mon.ne_zero hz0),
              natDegree_mul hx_mon.ne_zero hz0, hx_deg]
            exact_mod_cast (by omega : m + z'.natDegree < 3 * m)
        · rw [mem_polySpace_iff]
          by_cases ha0 : a = 0
          · rw [ha0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe (3 * m)
          · have had := natDegree_lt_of_mem_polySpace (by omega) ha
            rw [degree_eq_natDegree (mul_ne_zero X_ne_zero ha0),
              natDegree_mul X_ne_zero ha0, natDegree_X]
            exact_mod_cast (by omega : 1 + a.natDegree < 3 * m)
      have hkM_eq : k * M = x * z' + X * a := by
        calc k * M = x * z' + (x * z' + k * M) := (poly_add_cancel_left _ _).symm
          _ = x * z' + X * a := by rw [hk_eq]
      have hdeg_lt : (k * M).degree < (3 * m : WithBot ℕ) :=
        hkM_eq.symm ▸ mem_polySpace_iff.mp htot_mem
      rw [degree_eq_natDegree (mul_ne_zero hk0 hM0_ne),
        natDegree_mul hk0 hM0_ne, hM_deg] at hdeg_lt
      have hnat : k.natDegree + 2 * m < 3 * m := WithBot.coe_lt_coe.mp hdeg_lt
      rw [degree_eq_natDegree hk0]
      exact_mod_cast (by omega : k.natDegree < m)
  have hrev_id := congrArg (polyRev (3 * m - 1)) hk_eq
  have hd1 : 3 * m - 1 = m + (2 * m - 1) := by omega
  have hd2 : 3 * m - 1 = (m - 1) + 2 * m := by omega
  have hrev_Xa : polyRev (3 * m - 1) (X * a) = polyRev (3 * m - 2) a := by
    ext r
    rw [coeff_polyRev, coeff_polyRev]
    by_cases hr1 : r ≤ 3 * m - 2
    · have hr2 : r ≤ 3 * m - 1 := by omega
      simp only [hr2, hr1, ↓reduceIte]
      have hsub : 3 * m - 1 - r = (3 * m - 2 - r) + 1 := by omega
      rw [hsub, coeff_X_mul]
    · by_cases hr_eq : r = 3 * m - 1
      · subst hr_eq
        simp only [le_rfl, hr1, ↓reduceIte, Nat.sub_self, coeff_X_mul_zero]
      · have hr2 : ¬ r ≤ 3 * m - 1 := by omega
        simp only [hr2, hr1, ↓reduceIte]
  rw [polyRev_add, hrev_Xa] at hrev_id
  have ht1 : polyRev (3 * m - 1) (x * z') = polyRev m x * polyRev (2 * m - 1) z' := by
    conv_lhs => rw [hd1]
    exact polyRev_mul hx_mem_p1 hz'_mem
  have ht2 : polyRev (3 * m - 1) (k * M) = polyRev (m - 1) k * M := by
    conv_lhs => rw [hd2]
    rw [polyRev_mul hk_mem hM_mem_p1, hM_rev]
  rw [ht1, ht2] at hrev_id
  let y_star := polyRev (2 * m - 1) z'
  let a_dual := (polyRev (3 * m - 2) a) %ₘ M
  have hystar_mem : y_star ∈ polySpace M.natDegree := by
    rw [hM_deg]
    have h2m : (2 * m - 1) + 1 = 2 * m := by omega
    exact h2m ▸ polyRev_mem_polySpace (2 * m - 1) z'
  have hdiv_ystar : M ∣ a_dual * modInv (polyRev m x) M + y_star := by
    have h1 : M ∣ polyRev m x * modInv (polyRev m x) M + 1 :=
      dvd_mul_modInv_add_one hM1 hrev_cop
    have h2 : M ∣ polyRev m x * y_star + a_dual := by
      use polyRev (m - 1) k + (polyRev (3 * m - 2) a) /ₘ M
      have hq := (Polynomial.modByMonic_add_div (polyRev (3 * m - 2) a) M).symm
      calc polyRev m x * y_star + a_dual
          = (polyRev m x * y_star + polyRev (m - 1) k * M) +
              polyRev (m - 1) k * M + a_dual := by
              rw [poly_add_cancel_right]
        _ = polyRev (3 * m - 2) a + polyRev (m - 1) k * M + a_dual := by rw [hrev_id]
        _ = (a_dual + M * ((polyRev (3 * m - 2) a) /ₘ M)) +
              polyRev (m - 1) k * M + a_dual := by dsimp [a_dual]; nth_rw 1 [hq]
        _ = (a_dual + a_dual) +
              M * (polyRev (m - 1) k + (polyRev (3 * m - 2) a) /ₘ M) := by ring
        _ = _ := by rw [poly_add_self, zero_add]
    have hprod : M ∣ (polyRev m x * modInv (polyRev m x) M + 1) * y_star +
        modInv (polyRev m x) M * (polyRev m x * y_star + a_dual) :=
      dvd_add (dvd_mul_of_dvd_left h1 y_star) (dvd_mul_of_dvd_right h2 _)
    have halg : (polyRev m x * modInv (polyRev m x) M + 1) * y_star +
        modInv (polyRev m x) M * (polyRev m x * y_star + a_dual) =
        (a_dual * modInv (polyRev m x) M + y_star) +
          (polyRev m x * modInv (polyRev m x) M * y_star +
            polyRev m x * modInv (polyRev m x) M * y_star) := by ring
    rwa [halg, poly_add_self, add_zero] at hprod
  have _ := hx0
  rw [resInf_congr hdiv_ystar]
  have hy_res : resInf y_star M = z'.coeff 0 := by
    rw [resInf, modByMonic_eq_self_of_mem_polySpace hM1 hystar_mem, hM_deg]
    dsimp [y_star]
    simp only [coeff_polyRev, le_rfl, ↓reduceIte, Nat.sub_self]
  rw [hy_res, hz'_c0]

/-! ## Section 3: Subfield Relative-Norm Reduction and Universal Subfield-Line Exclusion -/

open Classical in
/-- The `m`-term half-degree subfield trace `Tr_{𝔽_{2^m}/𝔽_2}(z) := ∑_{j = 0}^{m - 1} z^{2^j}`
evaluated on elements `z ∈ 𝔽_{2^{2m}}` fixed by `z ↦ z^{2^m}`. -/
noncomputable def subfieldTrace (m : ℕ) (z : F2m (2 * m)) : F2 :=
  if (∑ j ∈ Finset.range m, z ^ (2 ^ j)) = 0 then 0 else 1

open Classical in
theorem subfieldTrace_add_frobenius {m : ℕ} (w : F2m (2 * m)) :
    subfieldTrace m (w + w ^ (2 ^ m)) = traceF2m w := by
  unfold subfieldTrace traceF2m
  have hsum : ∑ j ∈ Finset.range m, (w + w ^ (2 ^ m)) ^ (2 ^ j) =
      ∑ j ∈ Finset.range (2 * m), w ^ (2 ^ j) := by
    have hterm : ∀ j : ℕ, (w + w ^ (2 ^ m)) ^ (2 ^ j) = w ^ (2 ^ j) + w ^ (2 ^ (m + j)) := by
      intro j
      rw [f2m_add_pow_two_pow, ← pow_mul, ← pow_add]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    conv_rhs => arg 1; rw [show 2 * m = m + m by omega]
    exact (Finset.sum_range_add (fun j => w ^ (2 ^ j)) m m).symm
  rw [hsum]

open Classical in
/-- **Theorem 1.5(iii)(a), Equation (1.18) (`eq:relative-norm-sum`):
Half-degree subfield relative-norm and relative-trace reduction for prime moduli `M ∈ 𝒫_{2m}`.** -/
theorem thm_1_5_iii_a_relative_norm_sum {m : ℕ} {M a : F2Poly} {θ : F2m (2 * m)}
    (hm : 1 ≤ m) (hM : M ∈ primeShell (2 * m)) (hroot : aeval θ M = 0) :
    let β : F2m (2 * m) := aeval θ a / aeval θ M.derivative
    aeval θ M.derivative ≠ 0 ∧
    (∀ x ∈ monicShell m,
      let xθ := aeval θ x
      let L_x := β * xθ ^ (2 ^ m) + β ^ (2 ^ m) * xθ
      let N_x := xθ ^ (1 + 2 ^ m)
      N_x ≠ 0 ∧ L_x ^ (2 ^ m) = L_x ∧ N_x ^ (2 ^ m) = N_x ∧
      resInf (a * modInv x M) M = subfieldTrace m (L_x / N_x)) ∧
    criticalKloostermanSum m M a =
      ∑ x ∈ monicShell m,
        (if subfieldTrace m
          ((β * (aeval θ x) ^ (2 ^ m) + β ^ (2 ^ m) * aeval θ x) /
            (aeval θ x) ^ (1 + 2 ^ m)) = 0 then (1 : ℝ) else -1) := by
  intro β
  obtain ⟨hM_mon, hM_deg, hM_irr⟩ := mem_primeShell_iff.mp hM
  have h2m1 : 1 ≤ 2 * m := by omega
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ h2m1
  have hM_min : M = minpoly F2 θ := minpoly.eq_of_irreducible_of_monic hM_irr hroot hM_mon
  obtain ⟨hM'_eq_D, hD_ne, _⟩ := resInf_eq_traceF2m_of_primeShell h2m1 hM hroot 0
  have hM'_ne : aeval θ M.derivative ≠ 0 := hM'_eq_D.symm ▸ hD_ne
  have hx_not_dvd : ∀ x ∈ monicShell m, ¬ M ∣ x := by
    intro x hx hdvd
    obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
    have hle := Polynomial.natDegree_le_of_dvd hdvd hx_mon.ne_zero
    omega
  have hx_all : ∀ x ∈ monicShell m,
      let xθ := aeval θ x
      let L_x := β * xθ ^ (2 ^ m) + β ^ (2 ^ m) * xθ
      let N_x := xθ ^ (1 + 2 ^ m)
      N_x ≠ 0 ∧ L_x ^ (2 ^ m) = L_x ∧ N_x ^ (2 ^ m) = N_x ∧
      resInf (a * modInv x M) M = subfieldTrace m (L_x / N_x) := by
    intro x hx
    dsimp only
    have hndvd := hx_not_dvd x hx
    have hx_cop : IsCoprime x M := (irreducible_isCoprime_of_not_dvd hM_irr hndvd).symm
    have hxθ_ne : aeval θ x ≠ 0 := by
      intro h0
      have hdvd : minpoly F2 θ ∣ x := minpoly.dvd F2 θ h0
      rw [← hM_min] at hdvd
      exact hndvd hdvd
    let xθ := aeval θ x
    have hxθ_frob2 : (xθ ^ (2 ^ m)) ^ (2 ^ m) = xθ := by
      rw [← pow_mul, ← pow_add, show m + m = 2 * m by omega]
      exact f2m_pow_card h2m1 xθ
    have hβ_frob2 : (β ^ (2 ^ m)) ^ (2 ^ m) = β := by
      rw [← pow_mul, ← pow_add, show m + m = 2 * m by omega]
      exact f2m_pow_card h2m1 β
    have hN_eq : xθ ^ (1 + 2 ^ m) = xθ * xθ ^ (2 ^ m) := by rw [pow_add, pow_one]
    have hN_ne : xθ ^ (1 + 2 ^ m) ≠ 0 := pow_ne_zero _ hxθ_ne
    have hL_fix : (β * xθ ^ (2 ^ m) + β ^ (2 ^ m) * xθ) ^ (2 ^ m) =
        β * xθ ^ (2 ^ m) + β ^ (2 ^ m) * xθ := by
      rw [f2m_add_pow_two_pow, mul_pow, mul_pow, hxθ_frob2, hβ_frob2, add_comm]
    have hN_fix : (xθ ^ (1 + 2 ^ m)) ^ (2 ^ m) = xθ ^ (1 + 2 ^ m) := by
      rw [hN_eq, mul_pow, hxθ_frob2]; ring
    obtain ⟨_, _, hres_tr⟩ :=
      resInf_eq_traceF2m_of_primeShell h2m1 hM hroot (a * modInv x M)
    have hinv_θ : aeval θ (modInv x M) = xθ⁻¹ := by
      rcases dvd_mul_modInv_add_one hM1 hx_cop with ⟨q, hq⟩
      have h0 : aeval θ (x * modInv x M + 1) = 0 := by rw [hq, map_mul, hroot, zero_mul]
      rw [map_add, map_mul, map_one] at h0
      have h1 : xθ * aeval θ (modInv x M) + 1 + 1 = 0 + 1 := congrArg (· + 1) h0
      rw [add_assoc, f2m_add_self, add_zero, zero_add] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hmod_θ : aeval θ ((a * modInv x M) %ₘ M) = aeval θ a / xθ := by
      have hq := (Polynomial.modByMonic_add_div (a * modInv x M) M).symm
      have hev : aeval θ (a * modInv x M) = aeval θ ((a * modInv x M) %ₘ M) := by
        conv_lhs => rw [hq]
        rw [map_add, map_mul, hroot, zero_mul, add_zero]
      rw [← hev, map_mul, hinv_θ, div_eq_mul_inv]
    have hquo_eq : aeval θ ((a * modInv x M) %ₘ M) / aeval θ (mooreDiscriminant (2 * m)) =
        β / xθ := by
      rw [hmod_θ, ← hM'_eq_D]
      dsimp [β]
      have hx_ne : xθ ≠ 0 := hxθ_ne
      field_simp [hM'_ne, hx_ne]
    have hw_split : (β * xθ ^ (2 ^ m) + β ^ (2 ^ m) * xθ) / xθ ^ (1 + 2 ^ m) =
        (β / xθ) + (β / xθ) ^ (2 ^ m) := by
      have hfield : ∀ (b y : F2m (2 * m)), y ≠ 0 → y ^ (2 ^ m) ≠ 0 →
          (b * y ^ (2 ^ m) + b ^ (2 ^ m) * y) / (y * y ^ (2 ^ m)) =
            b / y + b ^ (2 ^ m) / y ^ (2 ^ m) := fun b y hy1 hy2 => by
        field_simp [hy1, hy2]
      rw [hN_eq]
      conv_rhs => arg 2; rw [div_pow]
      exact hfield β xθ hxθ_ne (pow_ne_zero _ hxθ_ne)
    rw [hres_tr, hquo_eq, hw_split, subfieldTrace_add_frobenius]
    exact ⟨hN_ne, hL_fix, hN_fix, rfl⟩
  refine ⟨hM'_ne, hx_all, ?_⟩
  unfold criticalKloostermanSum kloostermanSumBare kloostermanSum
  simp only [mul_one]
  have hfilt : (monicShell m).filter (fun x => IsCoprime x M) = monicShell m := by
    rw [Finset.filter_eq_self]
    intro x hx
    exact (irreducible_isCoprime_of_not_dvd hM_irr (hx_not_dvd x hx)).symm
  rw [hfilt]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hres := (hx_all x hx).2.2.2
  simp [psi, hres]

/-- **Theorem 1.5(iii)(a), Artin–Schreier Cartesian `(u, v)` decomposition:**
`deg(T^{2k} + (T^2 + T)^k) < 2k`, and for any Artin–Schreier generator `θ ∈ 𝔽_{2^{2m}}`
satisfying `θ^2 + θ = ξ` and `θ^{2^m} = θ + 1`, any `β = β₀ + β₁ θ` and `x(θ) = u + v θ` with
`β₀, β₁, u, v` fixed by `z ↦ z^{2^m}` satisfy `N(x) = u^2 + u v + ξ v^2` and
`L_β(x) = β₁ u + β₀ v`. -/
theorem thm_1_5_iii_a_artin_schreier_split (k m : ℕ)
    {θ ξ β₀ β₁ u v : F2m (2 * m)}
    (hθ_sq : θ ^ 2 + θ = ξ) (hθ_frob : θ ^ (2 ^ m) = θ + 1)
    (hβ₀ : β₀ ^ (2 ^ m) = β₀) (hβ₁ : β₁ ^ (2 ^ m) = β₁)
    (hu : u ^ (2 ^ m) = u) (hv : v ^ (2 ^ m) = v) :
    X ^ (2 * k) + (X ^ 2 + X : F2Poly) ^ k ∈ polySpace (2 * k) ∧
    (u + v * θ) ^ (1 + 2 ^ m) = u ^ 2 + u * v + ξ * v ^ 2 ∧
    (β₀ + β₁ * θ) * (u + v * θ) ^ (2 ^ m) +
      (β₀ + β₁ * θ) ^ (2 ^ m) * (u + v * θ) = β₁ * u + β₀ * v := by
  have hdeg_W : X ^ (2 * k) + (X ^ 2 + X : F2Poly) ^ k ∈ polySpace (2 * k) := by
    rcases k with _ | k'
    · simp only [Nat.mul_zero, pow_zero, poly_add_self]
      exact zero_mem_polySpace 0
    · have hlt_X : (X : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
        rw [degree_X, degree_X_pow]; decide
      have hW_mon : (X ^ 2 + X : F2Poly).Monic := (monic_X_pow 2).add_of_left hlt_X
      have hW_deg : (X ^ 2 + X : F2Poly).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_degree_lt hlt_X, natDegree_X_pow]
      have hWk_mon : ((X ^ 2 + X : F2Poly) ^ (k' + 1)).Monic := hW_mon.pow (k' + 1)
      have hWk_deg : ((X ^ 2 + X : F2Poly) ^ (k' + 1)).natDegree = 2 * (k' + 1) := by
        rw [natDegree_pow, hW_deg, mul_comm]
      rw [mem_polySpace_iff]
      by_cases hz : X ^ (2 * (k' + 1)) + (X ^ 2 + X : F2Poly) ^ (k' + 1) = 0
      · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
      · refine (Polynomial.degree_lt_iff_coeff_zero _ (2 * (k' + 1))).mpr fun n hn => ?_
        rw [coeff_add]
        by_cases hneq : n = 2 * (k' + 1)
        · subst hneq
          rw [coeff_X_pow_self, ← hWk_deg, ← Polynomial.leadingCoeff,
            hWk_mon.leadingCoeff, f2_add_self]
        · have hgt : 2 * (k' + 1) < n := by omega
          have hc1 : (X ^ (2 * (k' + 1)) : F2Poly).coeff n = 0 := by
            rw [coeff_X_pow]; simp [show n ≠ 2 * (k' + 1) by omega]
          have hc2 : ((X ^ 2 + X : F2Poly) ^ (k' + 1)).coeff n = 0 :=
            coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hc1, hc2, add_zero]
  have hθ2 : θ ^ 2 = θ + ξ := by
    calc θ ^ 2 = (θ ^ 2 + θ) + θ := by rw [add_assoc, f2m_add_self, add_zero]
      _ = θ + ξ := by rw [hθ_sq, add_comm]
  have hx_frob : (u + v * θ) ^ (2 ^ m) = u + v * (θ + 1) := by
    rw [f2m_add_pow_two_pow, mul_pow, hu, hv, hθ_frob]
  have hβ_frob : (β₀ + β₁ * θ) ^ (2 ^ m) = β₀ + β₁ * (θ + 1) := by
    rw [f2m_add_pow_two_pow, mul_pow, hβ₀, hβ₁, hθ_frob]
  have hnorm : (u + v * θ) ^ (1 + 2 ^ m) = u ^ 2 + u * v + ξ * v ^ 2 := by
    rw [pow_add, pow_one, hx_frob]
    calc (u + v * θ) * (u + v * (θ + 1))
        = u ^ 2 + u * v + (u * v * θ + u * v * θ) + v ^ 2 * θ ^ 2 + v ^ 2 * θ := by ring
      _ = u ^ 2 + u * v + v ^ 2 * θ ^ 2 + v ^ 2 * θ := by rw [f2m_add_self, add_zero]
      _ = u ^ 2 + u * v + v ^ 2 * (θ + ξ) + v ^ 2 * θ := by rw [hθ2]
      _ = u ^ 2 + u * v + ξ * v ^ 2 + (v ^ 2 * θ + v ^ 2 * θ) := by ring
      _ = u ^ 2 + u * v + ξ * v ^ 2 := by rw [f2m_add_self, add_zero]
  have htrace_num : (β₀ + β₁ * θ) * (u + v * θ) ^ (2 ^ m) +
      (β₀ + β₁ * θ) ^ (2 ^ m) * (u + v * θ) = β₁ * u + β₀ * v := by
    rw [hx_frob, hβ_frob]
    calc (β₀ + β₁ * θ) * (u + v * (θ + 1)) + (β₀ + β₁ * (θ + 1)) * (u + v * θ)
        = (β₁ * u + β₀ * v) + (β₀ * u + β₀ * u) +
            ((β₀ * v * θ + β₁ * u * θ) + (β₀ * v * θ + β₁ * u * θ)) +
            (β₁ * v * θ + β₁ * v * θ) +
            (β₁ * v * θ ^ 2 + β₁ * v * θ ^ 2) := by ring
      _ = β₁ * u + β₀ * v := by
            rw [f2m_add_self, f2m_add_self, f2m_add_self, f2m_add_self]
            ring
  exact ⟨hdeg_W, hnorm, htrace_num⟩

open Classical in
/-- **Theorem 1.5(iii)(b) (`thm:dual-avatars` part (iii)(b)):
Universal subfield-line exclusion on prime moduli `M ∈ 𝒫_{2m}`.**
For every `m ≥ 1`, every irreducible `M ∈ 𝒫_{2m}` with root `θ ∈ 𝔽_{2^{2m}}`, every `α ∈ 𝔽_{2^{2m}}`
generating a subfield `𝔽_2(α)` of degree `d := deg(minpoly_{𝔽_2}(α)) ≥ 2`, and every `γ ≠ 0`,
the `d` powers `γ, γ α, ..., γ α^{d - 1}` cannot all lie in `𝒫_{< m}(θ)`. -/
theorem thm_1_5_iii_b_subfield_line_exclusion {m d : ℕ} {M : F2Poly} {θ α γ : F2m (2 * m)}
    (hm : 1 ≤ m) (hd : 2 ≤ d) (hM : M ∈ primeShell (2 * m)) (hroot : aeval θ M = 0)
    (hα_deg : (minpoly F2 α).natDegree = d) (hγ : γ ≠ 0) :
    ¬ ∃ x : ℕ → F2Poly, ∀ j < d, x j ∈ polySpace m ∧ aeval θ (x j) = γ * α ^ j := by
  rintro ⟨x, hx⟩
  obtain ⟨hM_mon, hM_deg, hM_irr⟩ := mem_primeShell_iff.mp hM
  have h2m1 : 1 ≤ 2 * m := by omega
  have hM_min : M = minpoly F2 θ := minpoly.eq_of_irreducible_of_monic hM_irr hroot hM_mon
  obtain ⟨hPα_mon, hPα_irr, _, _, _⟩ := minpoly_natDegree_dvd_and_pow_eq h2m1 α
  let P_α := minpoly F2 α
  have hvanish : ∀ P : F2Poly, P.degree < (2 * m : WithBot ℕ) → aeval θ P = 0 → P = 0 := by
    intro P hP_lt hP_ev
    by_contra hP0
    have hdvd : M ∣ P := hM_min ▸ minpoly.dvd F2 θ hP_ev
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP0
    rw [degree_eq_natDegree hP0] at hP_lt
    have hnat_lt : P.natDegree < 2 * m := WithBot.coe_lt_coe.mp hP_lt
    omega
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have hev0 : aeval α (X : F2Poly) = 0 := by simp [h0]
    have hdvdX : P_α ∣ X := minpoly.dvd F2 α hev0
    have hle := Polynomial.natDegree_le_of_dvd hdvdX X_ne_zero
    rw [natDegree_X] at hle
    change (minpoly F2 α).natDegree ≤ 1 at hle
    omega
  have hx_ne : ∀ j < d, x j ≠ 0 ∧ (x j).natDegree ≤ m - 1 := by
    intro j hj
    have hxj_ne : x j ≠ 0 := by
      intro hz
      have hev := (hx j hj).2
      rw [hz, map_zero] at hev
      exact mul_ne_zero hγ (pow_ne_zero j hα_ne0) hev.symm
    have hdeg_lt := natDegree_lt_of_mem_polySpace hm (hx j hj).1
    exact ⟨hxj_ne, by omega⟩
  have hx0_ne := (hx_ne 0 (by omega)).1
  have hx1_ne := (hx_ne 1 (by omega)).1
  -- 1. Extract lowest-terms ratio `x 1 / x 0 = u / v` (`gcd(u, v) = 1`):
  let g := EuclideanDomain.gcd (x 1) (x 0)
  have hg_dvd1 : g ∣ x 1 := EuclideanDomain.gcd_dvd_left (x 1) (x 0)
  have hg_dvd0 : g ∣ x 0 := EuclideanDomain.gcd_dvd_right (x 1) (x 0)
  have hg0 : g ≠ 0 := fun hz => hx0_ne (zero_dvd_iff.mp (hz ▸ hg_dvd0))
  have hg_mon : g.Monic := monic_of_ne_zero hg0
  let u := x 1 /ₘ g
  let v := x 0 /ₘ g
  have hgu : g * u = x 1 := by
    have hm0 : x 1 %ₘ g = 0 := (dvd_iff_modByMonic_eq_zero hg0).mp hg_dvd1
    have hq := Polynomial.modByMonic_add_div (x 1) g
    dsimp [u]; rwa [hm0, zero_add] at hq
  have hgv : g * v = x 0 := by
    have hm0 : x 0 %ₘ g = 0 := (dvd_iff_modByMonic_eq_zero hg0).mp hg_dvd0
    have hq := Polynomial.modByMonic_add_div (x 0) g
    dsimp [v]; rwa [hm0, zero_add] at hq
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hgu.symm ▸ hx1_ne)
  have hv0 : v ≠ 0 := right_ne_zero_of_mul (hgv.symm ▸ hx0_ne)
  have hu_deg : u.natDegree ≤ m - 1 := by
    have h1 := (hx_ne 1 (by omega)).2
    rw [← hgu, natDegree_mul hg0 hu0] at h1; omega
  have hv_deg : v.natDegree ≤ m - 1 := by
    have h0 := (hx_ne 0 (by omega)).2
    rw [← hgv, natDegree_mul hg0 hv0] at h0; omega
  have hcop_uv : IsCoprime u v := by
    let a_bez := EuclideanDomain.gcdA (x 1) (x 0)
    let b_bez := EuclideanDomain.gcdB (x 1) (x 0)
    have hab : g = x 1 * a_bez + x 0 * b_bez := EuclideanDomain.gcd_eq_gcd_ab (x 1) (x 0)
    rw [← hgu, ← hgv] at hab
    have hmul : g * 1 = g * (a_bez * u + b_bez * v) := by
      calc g * 1 = g := mul_one g
        _ = (g * u) * a_bez + (g * v) * b_bez := hab
        _ = _ := by ring
    exact ⟨a_bez, b_bez, (mul_left_cancel₀ hg0 hmul).symm⟩
  have huθ_eq : aeval θ u = α * aeval θ v := by
    have hev0 := (hx 0 (by omega)).2
    have hev1 := (hx 1 (by omega)).2
    rw [pow_zero, mul_one] at hev0
    rw [pow_one] at hev1
    have hrel : aeval θ (x 1) = α * aeval θ (x 0) := by
      rw [hev1, hev0]; ring
    rw [← hgu, ← hgv, map_mul, map_mul] at hrel
    have hgθ_ne : aeval θ g ≠ 0 := by
      have hx0_θ : aeval θ g * aeval θ v ≠ 0 := by
        rw [← map_mul, hgv, hev0]; exact hγ
      exact left_ne_zero_of_mul hx0_θ
    have hmul : aeval θ g * aeval θ u = aeval θ g * (α * aeval θ v) := by
      calc aeval θ g * aeval θ u = α * (aeval θ g * aeval θ v) := hrel
        _ = aeval θ g * (α * aeval θ v) := by ring
    exact mul_left_cancel₀ hgθ_ne hmul
  -- 2. Prove `x j * v = x (j - 1) * u` (`1 ≤ j < d`), so `(d - 1) * max(deg u, deg v) ≤ m - 1`:
  have hstep_rel : ∀ j : ℕ, 1 ≤ j → j < d → x j * v = x (j - 1) * u := by
    intro j hj1 hjd
    have hdeg_sum : (x j * v + x (j - 1) * u).degree < (2 * m : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · rw [degree_eq_natDegree (mul_ne_zero (hx_ne j hjd).1 hv0),
          natDegree_mul (hx_ne j hjd).1 hv0]
        have h1 := (hx_ne j hjd).2
        exact_mod_cast (by omega : (x j).natDegree + v.natDegree < 2 * m)
      · rw [degree_eq_natDegree (mul_ne_zero (hx_ne (j - 1) (by omega)).1 hu0),
          natDegree_mul (hx_ne (j - 1) (by omega)).1 hu0]
        have h1 := (hx_ne (j - 1) (by omega)).2
        exact_mod_cast (by omega : (x (j - 1)).natDegree + u.natDegree < 2 * m)
    have hev_sum : aeval θ (x j * v + x (j - 1) * u) = 0 := by
      rw [map_add, map_mul, map_mul, (hx j hjd).2, (hx (j - 1) (by omega)).2, huθ_eq]
      have hpow : α ^ (j - 1) * α = α ^ j := by
        rw [← pow_succ, show j - 1 + 1 = j by omega]
      have halg : γ * α ^ j * aeval θ v + γ * α ^ (j - 1) * (α * aeval θ v) =
          γ * α ^ j * aeval θ v + γ * (α ^ (j - 1) * α) * aeval θ v := by ring
      rw [halg, hpow, f2m_add_self]
    exact (poly_add_eq_zero_iff _ _).mp (hvanish _ hdeg_sum hev_sum)
  have hind_rel : ∀ k : ℕ, k < d → x k * v ^ k = x 0 * u ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkd
      have h1 := hstep_rel (k + 1) (by omega) hkd
      simp only [Nat.add_sub_cancel] at h1
      calc x (k + 1) * v ^ (k + 1)
          = (x (k + 1) * v) * v ^ k := by rw [pow_succ]; ring
        _ = (x k * u) * v ^ k := by rw [h1]
        _ = (x k * v ^ k) * u := by ring
        _ = (x 0 * u ^ k) * u := by rw [ih (by omega)]
        _ = x 0 * u ^ (k + 1) := by rw [pow_succ]; ring
  have htop := hind_rel (d - 1) (by omega)
  have hcop_pow : IsCoprime (u ^ (d - 1)) (v ^ (d - 1)) := hcop_uv.pow
  have hv_pow_dvd : v ^ (d - 1) ∣ x 0 :=
    hcop_pow.symm.dvd_of_dvd_mul_right ⟨x (d - 1), by rw [← htop]; ring⟩
  have hu_pow_dvd : u ^ (d - 1) ∣ x (d - 1) :=
    hcop_pow.dvd_of_dvd_mul_right ⟨x 0, by rw [htop]; ring⟩
  have hv_upper : (d - 1) * v.natDegree ≤ m - 1 := by
    have hle := Polynomial.natDegree_le_of_dvd hv_pow_dvd hx0_ne
    rw [natDegree_pow] at hle
    exact le_trans hle (hx_ne 0 (by omega)).2
  have hu_upper : (d - 1) * u.natDegree ≤ m - 1 := by
    have hle := Polynomial.natDegree_le_of_dvd hu_pow_dvd (hx_ne (d - 1) (by omega)).1
    rw [natDegree_pow] at hle
    exact le_trans hle (hx_ne (d - 1) (by omega)).2
  let r₀ := max u.natDegree v.natDegree
  have hr₀_upper : (d - 1) * r₀ ≤ m - 1 := by
    dsimp [r₀]
    rcases max_cases u.natDegree v.natDegree with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact hu_upper
    · rw [heq]; exact hv_upper
  -- 3. Prove `r₀ ≥ 1` and homogenize `P_α(u(T) / v(T))` in `𝔽₂[T]` to get `2m ≤ d * r₀`:
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hu_d0 : u.natDegree = 0 := by dsimp [r₀] at h0; omega
    have hv_d0 : v.natDegree = 0 := by dsimp [r₀] at h0; omega
    have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_of_ne_zero hu0) hu_d0
    have hv1 : v = 1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_of_ne_zero hv0) hv_d0
    rw [hu1, hv1, map_one, mul_one] at huθ_eq
    have hev1 : aeval α (X + 1 : F2Poly) = 0 := by
      rw [map_add, aeval_X, map_one, ← huθ_eq, f2m_add_self]
    have hdvd1 : P_α ∣ (X + 1 : F2Poly) := minpoly.dvd F2 α hev1
    have hX1_ne : (X + 1 : F2Poly) ≠ 0 := by
      intro hz
      have hc := congrArg (fun P : F2Poly => P.coeff 1) hz
      rw [coeff_add, coeff_X_one, Polynomial.coeff_one, coeff_zero] at hc
      revert hc; decide
    have hle := Polynomial.natDegree_le_of_dvd hdvd1 hX1_ne
    have hX1_deg : (X + 1 : F2Poly).natDegree = 1 := by
      have hlt : (1 : F2Poly).degree < (X : F2Poly).degree := by
        rw [degree_one, degree_X]; decide
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X]
    change (minpoly F2 α).natDegree ≤ (X + 1 : F2Poly).natDegree at hle
    omega
  let H : F2Poly :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.C (P_α.coeff i) * u ^ i * v ^ (d - i)
  have hH_eval : aeval θ H = 0 := by
    dsimp [H]
    rw [map_sum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        aeval θ (Polynomial.C (P_α.coeff i) * u ^ i * v ^ (d - i)) =
          (aeval θ v) ^ d * (algebraMap F2 (F2m (2 * m)) (P_α.coeff i) * α ^ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [map_mul, map_mul, aeval_C, map_pow, map_pow, huθ_eq, mul_pow]
      have hv_pow : (aeval θ v) ^ i * (aeval θ v) ^ (d - i) = (aeval θ v) ^ d := by
        rw [← pow_add, show i + (d - i) = d by omega]
      calc algebraMap F2 (F2m (2 * m)) (P_α.coeff i) * (α ^ i * (aeval θ v) ^ i) *
            (aeval θ v) ^ (d - i)
          = ((aeval θ v) ^ i * (aeval θ v) ^ (d - i)) *
              (algebraMap F2 (F2m (2 * m)) (P_α.coeff i) * α ^ i) := by ring
        _ = _ := by rw [hv_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hPα_sum : ∑ i ∈ Finset.range (d + 1),
        algebraMap F2 (F2m (2 * m)) (P_α.coeff i) * α ^ i = aeval α P_α := by
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P_α]
      change _ = aeval α (∑ i ∈ Finset.range ((minpoly F2 α).natDegree + 1),
        Polynomial.C (P_α.coeff i) * X ^ i)
      rw [hα_deg, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, aeval_C, map_pow, aeval_X]
    rw [hPα_sum, minpoly.aeval F2 α, mul_zero]
  have hH_deg_le : H.natDegree ≤ d * r₀ := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hci : P_α.coeff i = 0
    · rw [hci, map_zero, zero_mul, zero_mul, natDegree_zero]; omega
    · have hci1 : P_α.coeff i = 1 := (f2_ne_zero_iff_eq_one _).mp hci
      rw [hci1, map_one, one_mul,
        natDegree_mul (pow_ne_zero i hu0) (pow_ne_zero (d - i) hv0),
        natDegree_pow, natDegree_pow]
      have hu_le : u.natDegree ≤ r₀ := le_max_left _ _
      have hv_le : v.natDegree ≤ r₀ := le_max_right _ _
      have h1 : i * u.natDegree ≤ i * r₀ := Nat.mul_le_mul_left i hu_le
      have h2 : (d - i) * v.natDegree ≤ (d - i) * r₀ := Nat.mul_le_mul_left (d - i) hv_le
      have hsum_d : i * r₀ + (d - i) * r₀ = d * r₀ := by
        rw [← Nat.add_mul, show i + (d - i) = d by omega]
      omega
  have hH_ne0 : H ≠ 0 := by
    intro hH0
    by_cases hv_pos : 1 ≤ v.natDegree
    · have hsplit : H =
          (∑ i ∈ Finset.range d, Polynomial.C (P_α.coeff i) * u ^ i * v ^ (d - i)) + u ^ d := by
        dsimp [H]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        have hcd : P_α.coeff d = 1 := by
          have hl : P_α.leadingCoeff = 1 := hPα_mon.leadingCoeff
          rw [Polynomial.leadingCoeff] at hl
          change P_α.coeff (minpoly F2 α).natDegree = 1 at hl
          rwa [hα_deg] at hl
        rw [hcd, map_one, one_mul]
      have hv_dvd_sum : v ∣
          ∑ i ∈ Finset.range d, Polynomial.C (P_α.coeff i) * u ^ i * v ^ (d - i) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact dvd_mul_of_dvd_right (dvd_pow_self v (by omega : d - i ≠ 0)) _
      have hud_eq : u ^ d =
          ∑ i ∈ Finset.range d, Polynomial.C (P_α.coeff i) * u ^ i * v ^ (d - i) := by
        rw [hH0] at hsplit
        exact ((poly_add_eq_zero_iff _ _).mp hsplit.symm).symm
      have hv_dvd_ud : v ∣ 1 * u ^ d := by rw [one_mul, hud_eq]; exact hv_dvd_sum
      have hv_dvd_1 : v ∣ 1 := hcop_uv.pow_left.symm.dvd_of_dvd_mul_right hv_dvd_ud
      have hv_eq1 : v = 1 := (isUnit_iff_eq_one v).mp (isUnit_of_dvd_one hv_dvd_1)
      rw [hv_eq1, natDegree_one] at hv_pos
      omega
    · have hu_pos : 1 ≤ u.natDegree := by dsimp [r₀] at hr₀_pos; omega
      have hc0_ne : P_α.coeff 0 ≠ 0 := by
        intro hc0
        rcases Polynomial.X_dvd_iff.mpr hc0 with ⟨q, hq⟩
        rcases hPα_irr.isUnit_or_isUnit hq with hXu | hqu
        · have hX1 : (X : F2Poly) = 1 := (isUnit_iff_eq_one X).mp hXu
          have hc := congrArg (fun P : F2Poly => P.coeff 1) hX1
          rw [coeff_X_one, Polynomial.coeff_one] at hc
          revert hc; decide
        · have hq1 : q = 1 := (isUnit_iff_eq_one q).mp hqu
          rw [hq1, mul_one] at hq
          have hd1 : P_α.natDegree = 1 := by rw [hq, natDegree_X]
          change (minpoly F2 α).natDegree = 1 at hd1
          omega
      have hc0_1 : P_α.coeff 0 = 1 := (f2_ne_zero_iff_eq_one _).mp hc0_ne
      have hsplit : H =
          (∑ i ∈ Finset.range d,
            Polynomial.C (P_α.coeff (i + 1)) * u ^ (i + 1) * v ^ (d - (i + 1))) + v ^ d := by
        dsimp [H]
        rw [Finset.sum_range_succ', hc0_1, map_one, pow_zero, one_mul, one_mul, Nat.sub_zero]
      have hu_dvd_sum : u ∣
          ∑ i ∈ Finset.range d,
            Polynomial.C (P_α.coeff (i + 1)) * u ^ (i + 1) * v ^ (d - (i + 1)) := by
        refine Finset.dvd_sum fun i _ => ?_
        have hd_u : u ∣ Polynomial.C (P_α.coeff (i + 1)) * u ^ (i + 1) :=
          dvd_mul_of_dvd_right (dvd_pow_self u (by omega : i + 1 ≠ 0)) _
        exact dvd_mul_of_dvd_left hd_u _
      have hvd_eq : v ^ d =
          ∑ i ∈ Finset.range d,
            Polynomial.C (P_α.coeff (i + 1)) * u ^ (i + 1) * v ^ (d - (i + 1)) := by
        rw [hH0] at hsplit
        exact ((poly_add_eq_zero_iff _ _).mp hsplit.symm).symm
      have hu_dvd_vd : u ∣ 1 * v ^ d := by rw [one_mul, hvd_eq]; exact hu_dvd_sum
      have hu_dvd_1 : u ∣ 1 := hcop_uv.pow_right.dvd_of_dvd_mul_right hu_dvd_vd
      have hu_eq1 : u = 1 := (isUnit_iff_eq_one u).mp (isUnit_of_dvd_one hu_dvd_1)
      rw [hu_eq1, natDegree_one] at hu_pos
      omega
  have hM_dvd_H : M ∣ H := hM_min ▸ minpoly.dvd F2 θ hH_eval
  have hr₀_lower : 2 * m ≤ d * r₀ := by
    calc 2 * m = M.natDegree := hM_deg.symm
      _ ≤ H.natDegree := Polynomial.natDegree_le_of_dvd hM_dvd_H hH_ne0
      _ ≤ d * r₀ := hH_deg_le
  -- 4. Contradiction `(d - 1) * (2m) ≤ d * (d - 1) * r₀ ≤ d * (m - 1)` for `d ≥ 2, m ≥ 1`:
  have hmul1 : (d - 1) * (2 * m) ≤ (d - 1) * (d * r₀) := Nat.mul_le_mul_left (d - 1) hr₀_lower
  have hmul2 : d * ((d - 1) * r₀) ≤ d * (m - 1) := Nat.mul_le_mul_left d hr₀_upper
  have hcomm : (d - 1) * (d * r₀) = d * ((d - 1) * r₀) := by ring
  have hineq : (d - 1) * (2 * m) ≤ d * (m - 1) := by linarith
  rcases Nat.exists_eq_add_of_le hd with ⟨d', rfl⟩
  rcases Nat.exists_eq_add_of_le hm with ⟨m', rfl⟩
  have hd_sub : 2 + d' - 1 = d' + 1 := by omega
  have hm_sub : 1 + m' - 1 = m' := by omega
  rw [hd_sub, hm_sub] at hineq
  nlinarith

end F2PrimeShellKloosterman
