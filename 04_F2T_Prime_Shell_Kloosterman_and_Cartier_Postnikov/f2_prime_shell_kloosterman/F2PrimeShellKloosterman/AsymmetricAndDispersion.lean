module

public import F2PrimeShellKloosterman.CartierPostnikov

/-!
# Positive-Density Asymmetric Moduli and Microscopic Short-Interval Dispersion

This module formalizes Section 5 (**Theorem 1.4**, `thm:asymmetric-dispersion`) of
`paper_f2_prime_shell_kloosterman.tex` with zero custom `axiom` declarations:

* Exact subspace Fourier orthogonality (`subspace_fourier_orthogonality`):
  `∑_{ξ ∈ 𝒫_{< d₂ - d₁}} ψ_M(ξ x) = 2^{d₂ - d₁} · 1_{x ∈ 𝒫_{< d₁}}` for all `x ∈ 𝒫_{< d₂}`.
* Complete Kloosterman sums `completeKloosterman M η a` (`Kl_M(η, a)`), shifted short-window
  subspace completion (`short_window_subspace_completion`), and Chinese Remainder Theorem
  multiplicativity (`completeKloosterman_mul_coprime`).
* **Theorem 1.4(i)** (`thm_1_4_i_asymmetric_crt_prime_factor_sq`):
  Asymmetric CRT splitting, Cauchy–Schwarz positivity extension, and subspace completion proving
  `|S^{(m')}(M₁ P₂; b)|^2 ≤ 2^{m' + d₁} + 9 · 2^{2 m' - d₁} · 2^{d₂ / 2}` from the 1D two-pole
  Artin–Schreier Weil bound hypothesis (`Lemma 5.1`).
* **Theorem 1.4(ii)** (`tildePrime_sub_prime_abs_le_one` and
  `thm_1_4_ii_short_window_dispersion`):
  Pointwise comparison `|S̃_prime(M; a) - S_prime(M; a)| ≤ 1` and the short-window modulus
  dispersion inequality
  `(1 / 2^{d_W}) ∑_{u ∈ 𝒫_{< d_W}} |S̃_prime(M₀ + u; a)|^2 ≤ 2^m / m + 5 · 2^{3m - d_W} / m^2`
  from the 1D prime Kloosterman Weil bound hypothesis.
-/

@[expose] public section

open Polynomial F2ShortKloosterman

set_option linter.longDeclaration false

namespace F2PrimeShellKloosterman

/-! ## Section 1: Subspace Fourier Orthogonality and Complete Kloosterman Sums -/

open Classical in
/-- Subspace Fourier orthogonality on `𝒜 / (M)` (`M ∈ ℳ_{d₂}`, `d₁ ≤ d₂`):
For every `x ∈ 𝒫_{< d₂}`,
`∑_{ξ ∈ 𝒫_{< d₂ - d₁}} ψ_M(ξ x) = if x ∈ 𝒫_{< d₁} then 2^{d₂ - d₁} else 0`. -/
theorem subspace_fourier_orthogonality {d₁ d₂ : ℕ} {M x : F2Poly}
    (hd₂ : 1 ≤ d₂) (hd₁₂ : d₁ ≤ d₂) (hM : M ∈ monicShell d₂) (hx : x ∈ polySpace d₂) :
    ∑ ξ ∈ polySpace (d₂ - d₁), psi M (ξ * x) =
      if x ∈ polySpace d₁ then (2 : ℝ) ^ (d₂ - d₁) else 0 := by
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hd₂
  split_ifs with hx_small
  · have h1 : ∀ ξ ∈ polySpace (d₂ - d₁), psi M (ξ * x) = 1 := by
      intro ξ hξ
      by_cases hξ0 : ξ = 0
      · rw [hξ0, zero_mul, psi_zero]
      by_cases hx0 : x = 0
      · rw [hx0, mul_zero, psi_zero]
      have hd_diff_pos : 1 ≤ d₂ - d₁ := by
        by_contra h0
        have heq0 : d₂ - d₁ = 0 := by omega
        rw [heq0] at hξ
        exact hξ0 (by simpa [polySpace] using hξ)
      have hd₁_pos : 1 ≤ d₁ := by
        by_contra h0
        have heq0 : d₁ = 0 := by omega
        rw [heq0] at hx_small
        exact hx0 (by simpa [polySpace] using hx_small)
      have hξ_d := natDegree_lt_of_mem_polySpace hd_diff_pos hξ
      have hx_d := natDegree_lt_of_mem_polySpace hd₁_pos hx_small
      have hres0 : resInf (ξ * x) M = 0 := by
        apply resInf_of_degree_lt_pred hM1
        rw [degree_eq_natDegree (mul_ne_zero hξ0 hx0), natDegree_mul hξ0 hx0, hM_deg]
        exact_mod_cast (by omega : ξ.natDegree + x.natDegree < d₂ - 1)
      simp [psi, hres0]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_polySpace]
    simp
  · have hx0 : x ≠ 0 := fun h0 => hx_small (h0 ▸ zero_mem_polySpace d₁)
    have hx_d_lt : x.natDegree < d₂ := natDegree_lt_of_mem_polySpace hd₂ hx
    have hx_d_ge : d₁ ≤ x.natDegree := by
      by_contra hlt
      apply hx_small
      rw [mem_polySpace_iff, degree_eq_natDegree hx0]
      exact_mod_cast (by omega : x.natDegree < d₁)
    let j := d₂ - 1 - x.natDegree
    have hj_lt : j < d₂ - d₁ := by omega
    let ξ₀ : F2Poly := X ^ j
    have hξ₀_mem : ξ₀ ∈ polySpace (d₂ - d₁) := by
      rw [mem_polySpace_iff, degree_X_pow]
      exact_mod_cast hj_lt
    have hpsi_neg1 : psi M (ξ₀ * x) = -1 := by
      have hmon : (ξ₀ * x).Monic := (monic_X_pow j).mul (monic_of_ne_zero hx0)
      have hdeg : (ξ₀ * x).natDegree = d₂ - 1 := by
        rw [natDegree_mul (monic_X_pow j).ne_zero hx0, natDegree_X_pow]; omega
      have hmem : ξ₀ * x ∈ polySpace M.natDegree := by
        rw [mem_polySpace_iff, degree_eq_natDegree hmon.ne_zero, hdeg, hM_deg]
        exact_mod_cast (by omega : d₂ - 1 < d₂)
      have hres1 : resInf (ξ₀ * x) M = 1 := by
        rw [resInf, modByMonic_eq_self_of_mem_polySpace hM1 hmem, hM_deg, ← hdeg]
        exact hmon
      simp [psi, hres1]
    let S := ∑ ξ ∈ polySpace (d₂ - d₁), psi M (ξ * x)
    have hneg : S = -S := by
      have hbij : S = ∑ ξ ∈ polySpace (d₂ - d₁), psi M ((ξ + ξ₀) * x) := by
        refine Finset.sum_bij (fun ξ _ => ξ + ξ₀) ?_ ?_ ?_ ?_
        · intro ξ hξ; exact add_mem_polySpace hξ hξ₀_mem
        · intro a₁ _ a₂ _ heq; exact add_right_cancel heq
        · intro ξ hξ
          exact ⟨ξ + ξ₀, add_mem_polySpace hξ hξ₀_mem, poly_add_cancel_right ξ ξ₀⟩
        · intro ξ _; rw [poly_add_cancel_right]
      have hstep : ∀ ξ ∈ polySpace (d₂ - d₁), psi M ((ξ + ξ₀) * x) = -psi M (ξ * x) := by
        intro ξ _
        rw [add_mul, psi_add, hpsi_neg1]
        ring
      calc S = ∑ ξ ∈ polySpace (d₂ - d₁), psi M ((ξ + ξ₀) * x) := hbij
        _ = ∑ ξ ∈ polySpace (d₂ - d₁), -psi M (ξ * x) := Finset.sum_congr rfl hstep
        _ = -S := Finset.sum_neg_distrib _
    have _ := hd₁₂
    linarith

open Classical in
/-- Complete Kloosterman sum `Kl_M(η, a) := ∑_{y ∈ (𝒜 / (M))ˣ} ψ_M(η y + a ȳ_M)`. -/
noncomputable def completeKloosterman (M η a : F2Poly) : ℝ :=
  ∑ y ∈ (polySpace M.natDegree).filter (fun y => IsCoprime y M),
    psi M (η * y + a * modInv y M)

open Classical in
theorem completeKloosterman_congr (M : F2Poly) {η₁ η₂ a₁ a₂ : F2Poly}
    (hη : M ∣ η₁ + η₂) (ha : M ∣ a₁ + a₂) :
    completeKloosterman M η₁ a₁ = completeKloosterman M η₂ a₂ := by
  unfold completeKloosterman
  refine Finset.sum_congr rfl fun y _ => ?_
  apply psi_congr
  have halg : (η₁ * y + a₁ * modInv y M) + (η₂ * y + a₂ * modInv y M) =
      (η₁ + η₂) * y + (a₁ + a₂) * modInv y M := by ring
  rw [halg]
  exact dvd_add (dvd_mul_of_dvd_left hη y) (dvd_mul_of_dvd_left ha _)

open Classical in
/-- Shifted short-window subspace completion on `𝒜 / (N)`:
For `N ∈ ℳ_{d_N}` (`1 ≤ d_N`), `d_W ≤ d_N`, and any center `M₀ ∈ 𝔽₂[T]` and numerator `B`,
`∑_{u ∈ 𝒫_{< d_W}, gcd(M₀ + u, N) = 1} ψ_N(B (M₀ + u)̄_N) =
  2^{d_W} / 2^{d_N} · ∑_{ξ ∈ 𝒫_{< d_N - d_W}} ψ_N(ξ M₀) · Kl_N(ξ, B)`. -/
theorem short_window_subspace_completion {d_W d_N : ℕ} {N M₀ B : F2Poly}
    (hd_N : 1 ≤ d_N) (hd_WN : d_W ≤ d_N) (hN : N ∈ monicShell d_N) :
    ∑ u ∈ (polySpace d_W).filter (fun u => IsCoprime (M₀ + u) N),
        psi N (B * modInv (M₀ + u) N) =
      ((2 : ℝ) ^ d_W / (2 : ℝ) ^ d_N) *
        ∑ ξ ∈ polySpace (d_N - d_W), psi N (ξ * M₀) * completeKloosterman N ξ B := by
  obtain ⟨_, hN_deg⟩ := mem_monicShell_iff.mp hN
  have hN1 : 1 ≤ N.natDegree := hN_deg ▸ hd_N
  let r₀ := M₀ %ₘ N
  have hr₀_mem : r₀ ∈ polySpace d_N := hN_deg ▸ modByMonic_mem_polySpace hN1 M₀
  have hM₀_div : N ∣ M₀ + r₀ := by
    use M₀ /ₘ N
    have hq := Polynomial.modByMonic_add_div M₀ N
    calc M₀ + r₀ = (r₀ + N * (M₀ /ₘ N)) + r₀ := by dsimp [r₀]; nth_rw 1 [← hq]
      _ = (r₀ + r₀) + N * (M₀ /ₘ N) := by ring
      _ = _ := by rw [poly_add_self, zero_add]
  have hcop_shift : ∀ u : F2Poly, IsCoprime (M₀ + u) N ↔ IsCoprime (r₀ + u) N := by
    intro u
    rcases hM₀_div with ⟨q, hq⟩
    have hMu : M₀ + u = (r₀ + u) + N * q := by
      calc M₀ + u = ((M₀ + r₀) + r₀) + u := by rw [poly_add_cancel_right]
        _ = (r₀ + u) + N * q := by rw [hq]; ring
    rw [hMu]
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b + a * q, ?_⟩
      calc a * (r₀ + u) + (b + a * q) * N
          = a * ((r₀ + u) + N * q) + b * N := by ring
        _ = 1 := by rw [hab]
    · rintro ⟨a, b, hab⟩
      refine ⟨a, b + a * q, ?_⟩
      calc a * ((r₀ + u) + N * q) + (b + a * q) * N
          = (a * (r₀ + u) + b * N) + (a * N * q + a * N * q) := by ring
        _ = 1 := by rw [hab, poly_add_self, add_zero]
  let unitsN := (polySpace d_N).filter (fun y => IsCoprime y N)
  have hbij_y :
      ∑ u ∈ (polySpace d_W).filter (fun u => IsCoprime (M₀ + u) N),
          psi N (B * modInv (M₀ + u) N) =
        ∑ y ∈ unitsN, (if y + r₀ ∈ polySpace d_W then (1 : ℝ) else 0) *
          psi N (B * modInv y N) := by
    simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => r₀ + u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      have hu_dN : u ∈ polySpace d_N := by
        rw [mem_polySpace_iff]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp hu.1) (by exact_mod_cast hd_WN)
      refine ⟨Finset.mem_filter.mpr ⟨add_mem_polySpace hr₀_mem hu_dN, (hcop_shift u).mp hu.2⟩, ?_⟩
      have halg : (r₀ + u) + r₀ = u := by
        calc (r₀ + u) + r₀ = (r₀ + r₀) + u := by ring
          _ = u := by rw [poly_add_self, zero_add]
      rw [halg]; exact hu.1
    · intro u₁ _ u₂ _ heq; exact add_left_cancel heq
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hy_filt := Finset.mem_filter.mp hy.1
      refine ⟨y + r₀, Finset.mem_filter.mpr ⟨hy.2, ?_⟩, ?_⟩
      · rw [hcop_shift]
        have halg : r₀ + (y + r₀) = y := by
          calc r₀ + (y + r₀) = (r₀ + r₀) + y := by ring
            _ = y := by rw [poly_add_self, zero_add]
        rw [halg]; exact hy_filt.2
      · calc r₀ + (y + r₀) = (r₀ + r₀) + y := by ring
          _ = y := by rw [poly_add_self, zero_add]
    · intro u hu
      rw [Finset.mem_filter] at hu
      have hinv_eq : modInv (M₀ + u) N = modInv (r₀ + u) N := by
        refine modInv_congr hN1 hu.2 ?_
        have halg : (M₀ + u) + (r₀ + u) = (M₀ + r₀) + (u + u) := by ring
        rw [halg, poly_add_self, add_zero]
        exact hM₀_div
      rw [hinv_eq]
  rw [hbij_y]
  have hind_eq : ∀ y ∈ unitsN,
      (if y + r₀ ∈ polySpace d_W then (1 : ℝ) else 0) * psi N (B * modInv y N) =
        ((2 : ℝ) ^ d_W / (2 : ℝ) ^ d_N) *
          ∑ ξ ∈ polySpace (d_N - d_W), psi N (ξ * M₀) * psi N (ξ * y + B * modInv y N) := by
    intro y hy
    have hy_mem : y ∈ polySpace d_N := (Finset.mem_filter.mp hy).1
    have hyr_mem : y + r₀ ∈ polySpace d_N := add_mem_polySpace hy_mem hr₀_mem
    have hfour := subspace_fourier_orthogonality hd_N hd_WN hN hyr_mem
    have h2sub : (2 : ℝ) ^ d_N = (2 : ℝ) ^ d_W * (2 : ℝ) ^ (d_N - d_W) := by
      rw [← pow_add, show d_W + (d_N - d_W) = d_N by omega]
    have hfour' : (if y + r₀ ∈ polySpace d_W then (1 : ℝ) else 0) =
        ((2 : ℝ) ^ d_W / (2 : ℝ) ^ d_N) *
          ∑ ξ ∈ polySpace (d_N - d_W), psi N (ξ * (y + r₀)) := by
      rw [hfour]
      split_ifs
      · rw [h2sub]
        have h1 : (2 : ℝ) ^ d_W ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (d_N - d_W) ≠ 0 := by positivity
        field_simp [h1, h2]
      · simp
    rw [hfour', mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hMr : psi N (ξ * r₀) = psi N (ξ * M₀) := by
      apply psi_congr
      have halg : ξ * r₀ + ξ * M₀ = ξ * (M₀ + r₀) := by ring
      rw [halg]
      exact dvd_mul_of_dvd_right hM₀_div ξ
    rw [mul_add, psi_add, hMr, psi_add]
    ring
  rw [Finset.sum_congr rfl hind_eq, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← Finset.mul_sum]
  unfold completeKloosterman
  rw [hN_deg]

open Classical in
/-- CRT multiplicativity of complete Kloosterman sums over coprime monic moduli `M₁, M₂`:
`Kl_{M₁ M₂}(ξ, B) = Kl_{M₁}(ξ M̄₂_{M₁}, B M̄₂_{M₁}) · Kl_{M₂}(ξ M̄₁_{M₂}, B M̄₁_{M₂})`. -/
theorem completeKloosterman_mul_coprime {d₁ d₂ : ℕ} {M₁ M₂ : F2Poly}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hM₁ : M₁ ∈ monicShell d₁) (hM₂ : M₂ ∈ monicShell d₂) (hcop : IsCoprime M₁ M₂)
    (ξ B : F2Poly) :
    completeKloosterman (M₁ * M₂) ξ B =
      completeKloosterman M₁ (ξ * modInv M₂ M₁) (B * modInv M₂ M₁) *
        completeKloosterman M₂ (ξ * modInv M₁ M₂) (B * modInv M₁ M₂) := by
  obtain ⟨hM₁_mon, hM₁_deg⟩ := mem_monicShell_iff.mp hM₁
  obtain ⟨hM₂_mon, hM₂_deg⟩ := mem_monicShell_iff.mp hM₂
  have hM₁_1 : 1 ≤ M₁.natDegree := hM₁_deg ▸ hd₁
  have hM₂_1 : 1 ≤ M₂.natDegree := hM₂_deg ▸ hd₂
  have hM₁₂_deg : (M₁ * M₂).natDegree = d₁ + d₂ := by
    rw [natDegree_mul hM₁_mon.ne_zero hM₂_mon.ne_zero, hM₁_deg, hM₂_deg]
  have hM₁₂_1 : 1 ≤ (M₁ * M₂).natDegree := by omega
  unfold completeKloosterman
  rw [hM₁_deg, hM₂_deg, hM₁₂_deg, Finset.sum_mul_sum, ← Finset.sum_product']
  let crtMap : F2Poly × F2Poly → F2Poly := fun p =>
    (M₂ * modInv M₂ M₁ * p.1 + M₁ * modInv M₁ M₂ * p.2) %ₘ (M₁ * M₂)
  have hcrt_mod1 : ∀ y₁ y₂ : F2Poly, M₁ ∣ crtMap (y₁, y₂) + y₁ := by
    intro y₁ y₂
    let raw := M₂ * modInv M₂ M₁ * y₁ + M₁ * modInv M₁ M₂ * y₂
    have h1 : M₁ ∣ crtMap (y₁, y₂) + raw := by
      use (raw /ₘ (M₁ * M₂)) * M₂
      have hq : raw = crtMap (y₁, y₂) + (M₁ * M₂) * (raw /ₘ (M₁ * M₂)) :=
        (Polynomial.modByMonic_add_div raw (M₁ * M₂)).symm
      calc crtMap (y₁, y₂) + raw
          = crtMap (y₁, y₂) + (crtMap (y₁, y₂) + (M₁ * M₂) * (raw /ₘ (M₁ * M₂))) := by
              conv_lhs => arg 2; rw [hq]
        _ = (crtMap (y₁, y₂) + crtMap (y₁, y₂)) + M₁ * ((raw /ₘ (M₁ * M₂)) * M₂) := by ring
        _ = _ := by rw [poly_add_self, zero_add]
    have h2 : M₁ ∣ raw + y₁ := by
      have hinv := dvd_mul_modInv_add_one hM₁_1 hcop.symm
      have halg : raw + y₁ = (M₂ * modInv M₂ M₁ + 1) * y₁ + M₁ * (modInv M₁ M₂ * y₂) := by
        dsimp [raw]; ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_left hinv y₁) (dvd_mul_right M₁ _)
    have hsum := dvd_add h1 h2
    have halg : (crtMap (y₁, y₂) + raw) + (raw + y₁) =
        (crtMap (y₁, y₂) + y₁) + (raw + raw) := by ring
    rwa [halg, poly_add_self, add_zero] at hsum
  have hcrt_mod2 : ∀ y₁ y₂ : F2Poly, M₂ ∣ crtMap (y₁, y₂) + y₂ := by
    intro y₁ y₂
    let raw := M₂ * modInv M₂ M₁ * y₁ + M₁ * modInv M₁ M₂ * y₂
    have h1 : M₂ ∣ crtMap (y₁, y₂) + raw := by
      use (raw /ₘ (M₁ * M₂)) * M₁
      have hq : raw = crtMap (y₁, y₂) + (M₁ * M₂) * (raw /ₘ (M₁ * M₂)) :=
        (Polynomial.modByMonic_add_div raw (M₁ * M₂)).symm
      calc crtMap (y₁, y₂) + raw
          = crtMap (y₁, y₂) + (crtMap (y₁, y₂) + (M₁ * M₂) * (raw /ₘ (M₁ * M₂))) := by
              conv_lhs => arg 2; rw [hq]
        _ = (crtMap (y₁, y₂) + crtMap (y₁, y₂)) + M₂ * ((raw /ₘ (M₁ * M₂)) * M₁) := by ring
        _ = _ := by rw [poly_add_self, zero_add]
    have h2 : M₂ ∣ raw + y₂ := by
      have hinv := dvd_mul_modInv_add_one hM₂_1 hcop
      have halg : raw + y₂ = (M₁ * modInv M₁ M₂ + 1) * y₂ + M₂ * (modInv M₂ M₁ * y₁) := by
        dsimp [raw]; ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_left hinv y₂) (dvd_mul_right M₂ _)
    have hsum := dvd_add h1 h2
    have halg : (crtMap (y₁, y₂) + raw) + (raw + y₂) =
        (crtMap (y₁, y₂) + y₂) + (raw + raw) := by ring
    rwa [halg, poly_add_self, add_zero] at hsum
  refine Finset.sum_bij (fun y _ => (y %ₘ M₁, y %ₘ M₂)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy
    rcases IsCoprime.mul_right_iff.mp hy.2 with ⟨hc1, hc2⟩
    have hc1' : IsCoprime (y %ₘ M₁) M₁ := by
      rcases hc1 with ⟨u, v, huv⟩
      have hq := Polynomial.modByMonic_add_div y M₁
      refine ⟨u, v + u * (y /ₘ M₁), ?_⟩
      calc u * (y %ₘ M₁) + (v + u * (y /ₘ M₁)) * M₁
          = u * (y %ₘ M₁ + M₁ * (y /ₘ M₁)) + v * M₁ := by ring
        _ = 1 := by rw [hq, huv]
    have hc2' : IsCoprime (y %ₘ M₂) M₂ := by
      rcases hc2 with ⟨u, v, huv⟩
      have hq := Polynomial.modByMonic_add_div y M₂
      refine ⟨u, v + u * (y /ₘ M₂), ?_⟩
      calc u * (y %ₘ M₂) + (v + u * (y /ₘ M₂)) * M₂
          = u * (y %ₘ M₂ + M₂ * (y /ₘ M₂)) + v * M₂ := by ring
        _ = 1 := by rw [hq, huv]
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hM₁_deg ▸ modByMonic_mem_polySpace hM₁_1 y, hc1'⟩,
       Finset.mem_filter.mpr ⟨hM₂_deg ▸ modByMonic_mem_polySpace hM₂_1 y, hc2'⟩⟩
  · intro y_a ha y_b hb heq
    rw [Finset.mem_filter] at ha hb
    have hd1 : M₁ ∣ y_a + y_b := by
      rw [dvd_iff_modByMonic_eq_zero hM₁_mon.ne_zero, add_modByMonic_eq hM₁_mon.ne_zero,
        (Prod.mk.inj heq).1, poly_add_self]
    have hd2 : M₂ ∣ y_a + y_b := by
      rw [dvd_iff_modByMonic_eq_zero hM₂_mon.ne_zero, add_modByMonic_eq hM₂_mon.ne_zero,
        (Prod.mk.inj heq).2, poly_add_self]
    have hd12 : M₁ * M₂ ∣ y_a + y_b := hcop.mul_dvd hd1 hd2
    have hm0 : (y_a + y_b) %ₘ (M₁ * M₂) = 0 :=
      (dvd_iff_modByMonic_eq_zero (hM₁_mon.mul hM₂_mon).ne_zero).mp hd12
    rw [modByMonic_eq_self_of_mem_polySpace hM₁₂_1
      (hM₁₂_deg ▸ add_mem_polySpace ha.1 hb.1)] at hm0
    exact (poly_add_eq_zero_iff _ _).mp hm0
  · intro p hp
    rw [Finset.mem_product] at hp
    have hp1 := Finset.mem_filter.mp hp.1
    have hp2 := Finset.mem_filter.mp hp.2
    let y := crtMap p
    have hy_mem : y ∈ polySpace (d₁ + d₂) := hM₁₂_deg ▸ modByMonic_mem_polySpace hM₁₂_1 _
    have hy_m1 : y %ₘ M₁ = p.1 := by
      have hm0 : (y + p.1) %ₘ M₁ = 0 :=
        (dvd_iff_modByMonic_eq_zero hM₁_mon.ne_zero).mp (hcrt_mod1 p.1 p.2)
      have hp1_mod : p.1 %ₘ M₁ = p.1 :=
        modByMonic_eq_self_of_mem_polySpace hM₁_1 (hM₁_deg.symm ▸ hp1.1)
      rw [add_modByMonic_eq hM₁_mon.ne_zero, hp1_mod] at hm0
      exact (poly_add_eq_zero_iff _ _).mp hm0
    have hy_m2 : y %ₘ M₂ = p.2 := by
      have hm0 : (y + p.2) %ₘ M₂ = 0 :=
        (dvd_iff_modByMonic_eq_zero hM₂_mon.ne_zero).mp (hcrt_mod2 p.1 p.2)
      have hp2_mod : p.2 %ₘ M₂ = p.2 :=
        modByMonic_eq_self_of_mem_polySpace hM₂_1 (hM₂_deg.symm ▸ hp2.1)
      rw [add_modByMonic_eq hM₂_mon.ne_zero, hp2_mod] at hm0
      exact (poly_add_eq_zero_iff _ _).mp hm0
    have hy_cop : IsCoprime y (M₁ * M₂) := by
      refine IsCoprime.mul_right ?_ ?_
      · rcases hp1.2 with ⟨u, v, huv⟩
        rcases hcrt_mod1 p.1 p.2 with ⟨q, hq⟩
        have hy_eq : y = p.1 + M₁ * q := by
          calc y = (y + p.1) + p.1 := (poly_add_cancel_right y p.1).symm
            _ = p.1 + M₁ * q := by rw [hq, add_comm]
        refine ⟨u, v + u * q, ?_⟩
        calc u * y + (v + u * q) * M₁
            = (u * p.1 + v * M₁) + (u * M₁ * q + u * M₁ * q) := by rw [hy_eq]; ring
          _ = 1 := by rw [huv, poly_add_self, add_zero]
      · rcases hp2.2 with ⟨u, v, huv⟩
        rcases hcrt_mod2 p.1 p.2 with ⟨q, hq⟩
        have hy_eq : y = p.2 + M₂ * q := by
          calc y = (y + p.2) + p.2 := (poly_add_cancel_right y p.2).symm
            _ = p.2 + M₂ * q := by rw [hq, add_comm]
        refine ⟨u, v + u * q, ?_⟩
        calc u * y + (v + u * q) * M₂
            = (u * p.2 + v * M₂) + (u * M₂ * q + u * M₂ * q) := by rw [hy_eq]; ring
          _ = 1 := by rw [huv, poly_add_self, add_zero]
    exact ⟨y, Finset.mem_filter.mpr ⟨hy_mem, hy_cop⟩, Prod.ext hy_m1 hy_m2⟩
  · intro y hy
    rw [Finset.mem_filter] at hy
    rcases IsCoprime.mul_right_iff.mp hy.2 with ⟨hc1, hc2⟩
    have hrec := (lemma_2_1_two_modulus_reciprocity hM₁_1 hM₂_1 hcop).2.1
      (ξ * y + B * modInv y (M₁ * M₂))
    rw [hrec]
    congr 1
    · apply psi_congr
      have hy_div1 : M₁ ∣ y + y %ₘ M₁ := by
        use y /ₘ M₁
        have hq := Polynomial.modByMonic_add_div y M₁
        calc y + y %ₘ M₁ = (y %ₘ M₁ + M₁ * (y /ₘ M₁)) + y %ₘ M₁ := by nth_rw 1 [← hq]
          _ = (y %ₘ M₁ + y %ₘ M₁) + M₁ * (y /ₘ M₁) := by ring
          _ = _ := by rw [poly_add_self, zero_add]
      have hinv_eq1 : modInv (y %ₘ M₁) M₁ = modInv y M₁ := (modInv_congr hM₁_1 hc1 hy_div1).symm
      rw [hinv_eq1]
      have hinv_div1 : M₁ ∣ modInv y (M₁ * M₂) + modInv y M₁ := by
        have h1 : M₁ ∣ y * modInv y (M₁ * M₂) + 1 :=
          dvd_trans (dvd_mul_right M₁ M₂) (dvd_mul_modInv_add_one hM₁₂_1 hy.2)
        have h2 := dvd_mul_modInv_add_one hM₁_1 hc1
        have hsum := dvd_add h1 h2
        have halg : (y * modInv y (M₁ * M₂) + 1) + (y * modInv y M₁ + 1) =
            y * (modInv y (M₁ * M₂) + modInv y M₁) := by
          calc (y * modInv y (M₁ * M₂) + 1) + (y * modInv y M₁ + 1)
              = y * (modInv y (M₁ * M₂) + modInv y M₁) + (1 + 1) := by ring
            _ = _ := by rw [poly_add_self, add_zero]
        rw [halg] at hsum
        exact hc1.symm.dvd_of_dvd_mul_left hsum
      have halg : (ξ * y + B * modInv y (M₁ * M₂)) * modInv M₂ M₁ +
          (ξ * modInv M₂ M₁ * (y %ₘ M₁) + B * modInv M₂ M₁ * modInv y M₁) =
          (ξ * modInv M₂ M₁) * (y + y %ₘ M₁) +
          (B * modInv M₂ M₁) * (modInv y (M₁ * M₂) + modInv y M₁) := by ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_right hy_div1 _) (dvd_mul_of_dvd_right hinv_div1 _)
    · apply psi_congr
      have hy_div2 : M₂ ∣ y + y %ₘ M₂ := by
        use y /ₘ M₂
        have hq := Polynomial.modByMonic_add_div y M₂
        calc y + y %ₘ M₂ = (y %ₘ M₂ + M₂ * (y /ₘ M₂)) + y %ₘ M₂ := by nth_rw 1 [← hq]
          _ = (y %ₘ M₂ + y %ₘ M₂) + M₂ * (y /ₘ M₂) := by ring
          _ = _ := by rw [poly_add_self, zero_add]
      have hinv_eq2 : modInv (y %ₘ M₂) M₂ = modInv y M₂ := (modInv_congr hM₂_1 hc2 hy_div2).symm
      rw [hinv_eq2]
      have hinv_div2 : M₂ ∣ modInv y (M₁ * M₂) + modInv y M₂ := by
        have h1 : M₂ ∣ y * modInv y (M₁ * M₂) + 1 :=
          dvd_trans (dvd_mul_left M₂ M₁) (dvd_mul_modInv_add_one hM₁₂_1 hy.2)
        have h2 := dvd_mul_modInv_add_one hM₂_1 hc2
        have hsum := dvd_add h1 h2
        have halg : (y * modInv y (M₁ * M₂) + 1) + (y * modInv y M₂ + 1) =
            y * (modInv y (M₁ * M₂) + modInv y M₂) := by
          calc (y * modInv y (M₁ * M₂) + 1) + (y * modInv y M₂ + 1)
              = y * (modInv y (M₁ * M₂) + modInv y M₂) + (1 + 1) := by ring
            _ = _ := by rw [poly_add_self, add_zero]
        rw [halg] at hsum
        exact hc2.symm.dvd_of_dvd_mul_left hsum
      have halg : (ξ * y + B * modInv y (M₁ * M₂)) * modInv M₁ M₂ +
          (ξ * modInv M₁ M₂ * (y %ₘ M₂) + B * modInv M₁ M₂ * modInv y M₂) =
          (ξ * modInv M₁ M₂) * (y + y %ₘ M₂) +
          (B * modInv M₁ M₂) * (modInv y (M₁ * M₂) + modInv y M₂) := by ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_right hy_div2 _) (dvd_mul_of_dvd_right hinv_div2 _)

/-! ## Section 2: Proof of Theorem 1.4(i) (`thm:asymmetric-dispersion` part (i)) -/

open Classical in
/-- **Theorem 1.4(i) Core (`thm:asymmetric-dispersion` part (i), Equation (5.2)):**
For `M = M₁ P₂` with `M₁ ∈ ℳ_{d₁}` (`1 ≤ d₁ ≤ m'`), `P₂ ∈ 𝒫_{d₂}` (`m' < d₂`), `gcd(M₁, P₂) = 1`,
and `gcd(b, M₁ P₂) = 1`, assuming the 1D two-pole Artin–Schreier Weil bound on `P₂` (`Lemma 5.1`),
`|S^{(m')}(M₁ P₂; b)|^2 ≤ 2^{m' + d₁} + 9 · 2^{2 m' - d₁} · 2^{d₂ / 2}`. -/
theorem thm_1_4_i_asymmetric_crt_prime_factor_sq {d₁ d₂ m' : ℕ} {M₁ P₂ b : F2Poly}
    (hd₁ : 1 ≤ d₁) (hd₁_m : d₁ ≤ m') (hm'_d₂ : m' < d₂)
    (hM₁ : M₁ ∈ monicShell d₁) (hP₂ : P₂ ∈ primeShell d₂)
    (hcop : IsCoprime M₁ P₂) (hb : IsCoprime b (M₁ * P₂))
    (hWeil : ∀ (b₂ ξ c₁ c₂ : F2Poly),
      IsCoprime b₂ P₂ → c₁ ∈ polySpace d₂ → c₂ ∈ polySpace d₂ → c₁ ≠ c₂ →
      |∑ x ∈ (polySpace d₂).filter (fun x => x ≠ c₁ ∧ x ≠ c₂),
        psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)| ≤
      7 * (2 : ℝ) ^ ((d₂ : ℝ) / 2)) :
    |kloostermanSumBare m' (M₁ * P₂) b| ^ 2 ≤
      (2 : ℝ) ^ (m' + d₁) + 9 * (2 : ℝ) ^ (2 * m' - d₁) * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
  obtain ⟨hM₁_mon, hM₁_deg⟩ := mem_monicShell_iff.mp hM₁
  obtain ⟨hP₂_mon, hP₂_deg, hP₂_irr⟩ := mem_primeShell_iff.mp hP₂
  have hP₂_shell : P₂ ∈ monicShell d₂ := mem_monicShell_iff.mpr ⟨hP₂_mon, hP₂_deg⟩
  have hM₁_1 : 1 ≤ M₁.natDegree := hM₁_deg ▸ hd₁
  have hd₂_1 : 1 ≤ d₂ := by omega
  have hd₁₂ : d₁ ≤ d₂ := by omega
  have hP₂_1 : 1 ≤ P₂.natDegree := hP₂_deg ▸ hd₂_1
  have hM_deg : (M₁ * P₂).natDegree = d₁ + d₂ := by
    rw [natDegree_mul hM₁_mon.ne_zero hP₂_mon.ne_zero, hM₁_deg, hP₂_deg]
  have hM_1 : 1 ≤ (M₁ * P₂).natDegree := by omega
  let b₁ := b * modInv P₂ M₁
  let b₂ := b * modInv M₁ P₂
  have hb₂_cop : IsCoprime b₂ P₂ :=
    (IsCoprime.mul_right_iff.mp hb).2.mul_left (isCoprime_modInv hP₂_1 hcop)
  have hcop_P₂_of_shell : ∀ y ∈ monicShell m', IsCoprime y P₂ := by
    intro y hy
    obtain ⟨hy_mon, hy_deg⟩ := mem_monicShell_iff.mp hy
    refine ((Irreducible.coprime_iff_not_dvd hP₂_irr).mpr fun hdvd => ?_).symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd hy_mon.ne_zero
    omega
  let R_cop := (polySpace d₁).filter (fun ρ => IsCoprime ρ M₁)
  let Q_shell := monicShell (m' - d₁)
  have hsplit_crt : kloostermanSumBare m' (M₁ * P₂) b =
      ∑ ρ ∈ R_cop, psi M₁ (b₁ * modInv ρ M₁) *
        ∑ q ∈ Q_shell, psi P₂ (b₂ * modInv (M₁ * q + ρ) P₂) := by
    unfold kloostermanSumBare kloostermanSum
    simp only [mul_one]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun rq _ => M₁ * rq.2 + rq.1) ?_ ?_ ?_ ?_
    · intro rq hrq
      rw [Finset.mem_product] at hrq
      have hρ_mem := (Finset.mem_filter.mp hrq.1).1
      have hρ_cop := (Finset.mem_filter.mp hrq.1).2
      obtain ⟨hq_mon, hq_deg⟩ := mem_monicShell_iff.mp hrq.2
      have hMq_mon : (M₁ * rq.2).Monic := hM₁_mon.mul hq_mon
      have hMq_deg : (M₁ * rq.2).natDegree = m' := by
        rw [natDegree_mul hM₁_mon.ne_zero hq_mon.ne_zero, hM₁_deg, hq_deg]; omega
      have hρ_lt : rq.1.degree < (M₁ * rq.2).degree := by
        rw [degree_eq_natDegree hMq_mon.ne_zero, hMq_deg]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp hρ_mem) (by exact_mod_cast hd₁_m)
      have hy_shell : M₁ * rq.2 + rq.1 ∈ monicShell m' :=
        mem_monicShell_iff.mpr ⟨hMq_mon.add_of_left hρ_lt,
          (natDegree_add_eq_left_of_degree_lt hρ_lt).trans hMq_deg⟩
      refine Finset.mem_filter.mpr ⟨hy_shell, IsCoprime.mul_right ?_ (hcop_P₂_of_shell _ hy_shell)⟩
      rcases hρ_cop with ⟨u, v, huv⟩
      refine ⟨u, v + u * rq.2, ?_⟩
      calc u * (M₁ * rq.2 + rq.1) + (v + u * rq.2) * M₁
          = (u * rq.1 + v * M₁) + (u * M₁ * rq.2 + u * M₁ * rq.2) := by ring
        _ = 1 := by rw [huv, poly_add_self, add_zero]
    · intro rq₁ h₁ rq₂ h₂ heq
      rw [Finset.mem_product] at h₁ h₂
      have hr1 : rq₁.1 ∈ polySpace M₁.natDegree := hM₁_deg.symm ▸ (Finset.mem_filter.mp h₁.1).1
      have hr2 : rq₂.1 ∈ polySpace M₁.natDegree := hM₁_deg.symm ▸ (Finset.mem_filter.mp h₂.1).1
      have hm1 : (M₁ * rq₁.2 + rq₁.1) %ₘ M₁ = rq₁.1 := by
        rw [add_comm, add_modByMonic_eq hM₁_mon.ne_zero, Polynomial.self_mul_modByMonic hM₁_mon,
          add_zero, modByMonic_eq_self_of_mem_polySpace hM₁_1 hr1]
      have hm2 : (M₁ * rq₂.2 + rq₂.1) %ₘ M₁ = rq₂.1 := by
        rw [add_comm, add_modByMonic_eq hM₁_mon.ne_zero, Polynomial.self_mul_modByMonic hM₁_mon,
          add_zero, modByMonic_eq_self_of_mem_polySpace hM₁_1 hr2]
      have hρ_eq : rq₁.1 = rq₂.1 := by rw [← hm1, heq, hm2]
      have hq_eq : rq₁.2 = rq₂.2 := by
        rw [hρ_eq] at heq
        exact mul_left_cancel₀ hM₁_mon.ne_zero (add_right_cancel heq)
      exact Prod.ext hρ_eq hq_eq
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hy_mon, hy_deg⟩ := mem_monicShell_iff.mp hy.1
      let ρ := y %ₘ M₁
      let q := y /ₘ M₁
      have hq_add : ρ + M₁ * q = y := Polynomial.modByMonic_add_div y M₁
      have hρ_mem : ρ ∈ polySpace d₁ := hM₁_deg ▸ modByMonic_mem_polySpace hM₁_1 y
      have hρ_lt : ρ.degree < y.degree := by
        rw [degree_eq_natDegree hy_mon.ne_zero, hy_deg]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp hρ_mem) (by exact_mod_cast hd₁_m)
      have hMq_eq : M₁ * q = y + ρ := by
        calc M₁ * q = ρ + (ρ + M₁ * q) := (poly_add_cancel_left ρ (M₁ * q)).symm
          _ = y + ρ := by rw [hq_add, add_comm]
      have hMq_mon : (M₁ * q).Monic := by rw [hMq_eq]; exact hy_mon.add_of_left hρ_lt
      have hMq_deg : (M₁ * q).natDegree = m' := by
        rw [hMq_eq, natDegree_add_eq_left_of_degree_lt hρ_lt, hy_deg]
      have hq0 : q ≠ 0 := right_ne_zero_of_mul hMq_mon.ne_zero
      have hq_deg : q.natDegree = m' - d₁ := by
        rw [natDegree_mul hM₁_mon.ne_zero hq0, hM₁_deg] at hMq_deg; omega
      have hρ_cop : IsCoprime ρ M₁ := by
        rcases (IsCoprime.mul_right_iff.mp hy.2).1 with ⟨u, v, huv⟩
        refine ⟨u, v + u * q, ?_⟩
        calc u * ρ + (v + u * q) * M₁
            = u * (ρ + M₁ * q) + v * M₁ := by ring
          _ = 1 := by rw [hq_add, huv]
      refine ⟨(ρ, q), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hρ_mem, hρ_cop⟩,
         mem_monicShell_iff.mpr ⟨monic_of_ne_zero hq0, hq_deg⟩⟩, ?_⟩
      dsimp only; rw [add_comm, hq_add]
    · intro rq hrq
      rw [Finset.mem_product] at hrq
      have hρ_mem := (Finset.mem_filter.mp hrq.1).1
      have hρ_cop := (Finset.mem_filter.mp hrq.1).2
      obtain ⟨hq_mon, hq_deg⟩ := mem_monicShell_iff.mp hrq.2
      let y := M₁ * rq.2 + rq.1
      have hy_shell : y ∈ monicShell m' := by
        have hMq_mon : (M₁ * rq.2).Monic := hM₁_mon.mul hq_mon
        have hMq_deg : (M₁ * rq.2).natDegree = m' := by
          rw [natDegree_mul hM₁_mon.ne_zero hq_mon.ne_zero, hM₁_deg, hq_deg]; omega
        have hρ_lt : rq.1.degree < (M₁ * rq.2).degree := by
          rw [degree_eq_natDegree hMq_mon.ne_zero, hMq_deg]
          exact lt_of_lt_of_le (mem_polySpace_iff.mp hρ_mem) (by exact_mod_cast hd₁_m)
        exact mem_monicShell_iff.mpr ⟨hMq_mon.add_of_left hρ_lt,
          (natDegree_add_eq_left_of_degree_lt hρ_lt).trans hMq_deg⟩
      have hy_P₂ : IsCoprime y P₂ := hcop_P₂_of_shell y hy_shell
      have hy_M₁ : IsCoprime y M₁ := by
        rcases hρ_cop with ⟨u, v, huv⟩
        refine ⟨u, v + u * rq.2, ?_⟩
        calc u * (M₁ * rq.2 + rq.1) + (v + u * rq.2) * M₁
            = (u * rq.1 + v * M₁) + (u * M₁ * rq.2 + u * M₁ * rq.2) := by ring
          _ = 1 := by rw [huv, poly_add_self, add_zero]
      have hy_cop : IsCoprime y (M₁ * P₂) := hy_M₁.mul_right hy_P₂
      have hrec := (lemma_2_1_two_modulus_reciprocity hM₁_1 hP₂_1 hcop).2.1
        (b * modInv y (M₁ * P₂))
      symm
      rw [hrec]
      congr 1
      · apply psi_congr
        have hinv1 : modInv y M₁ = modInv rq.1 M₁ :=
          modInv_congr hM₁_1 hy_M₁ ⟨rq.2, by dsimp [y]; rw [poly_add_cancel_right]⟩
        have hdvd1 : M₁ ∣ modInv y (M₁ * P₂) + modInv y M₁ := by
          have h1 : M₁ ∣ y * modInv y (M₁ * P₂) + 1 :=
            dvd_trans (dvd_mul_right M₁ P₂) (dvd_mul_modInv_add_one hM_1 hy_cop)
          have h2 := dvd_mul_modInv_add_one hM₁_1 hy_M₁
          have hsum := dvd_add h1 h2
          have halg : (y * modInv y (M₁ * P₂) + 1) + (y * modInv y M₁ + 1) =
              y * (modInv y (M₁ * P₂) + modInv y M₁) := by
            calc (y * modInv y (M₁ * P₂) + 1) + (y * modInv y M₁ + 1)
                = y * (modInv y (M₁ * P₂) + modInv y M₁) + (1 + 1) := by ring
              _ = _ := by rw [poly_add_self, add_zero]
          rw [halg] at hsum
          exact hy_M₁.symm.dvd_of_dvd_mul_left hsum
        rw [← hinv1]
        have halg : b * modInv y (M₁ * P₂) * modInv P₂ M₁ + b₁ * modInv y M₁ =
            b₁ * (modInv y (M₁ * P₂) + modInv y M₁) := by dsimp [b₁]; ring
        rw [halg]
        exact dvd_mul_of_dvd_right hdvd1 b₁
      · apply psi_congr
        have hdvd2 : P₂ ∣ modInv y (M₁ * P₂) + modInv y P₂ := by
          have h1 : P₂ ∣ y * modInv y (M₁ * P₂) + 1 :=
            dvd_trans (dvd_mul_left P₂ M₁) (dvd_mul_modInv_add_one hM_1 hy_cop)
          have h2 := dvd_mul_modInv_add_one hP₂_1 hy_P₂
          have hsum := dvd_add h1 h2
          have halg : (y * modInv y (M₁ * P₂) + 1) + (y * modInv y P₂ + 1) =
              y * (modInv y (M₁ * P₂) + modInv y P₂) := by
            calc (y * modInv y (M₁ * P₂) + 1) + (y * modInv y P₂ + 1)
                = y * (modInv y (M₁ * P₂) + modInv y P₂) + (1 + 1) := by ring
              _ = _ := by rw [poly_add_self, add_zero]
          rw [halg] at hsum
          exact hy_P₂.symm.dvd_of_dvd_mul_left hsum
        have halg : b * modInv y (M₁ * P₂) * modInv M₁ P₂ + b₂ * modInv y P₂ =
            b₂ * (modInv y (M₁ * P₂) + modInv y P₂) := by dsimp [b₂]; ring
        rw [halg]
        exact dvd_mul_of_dvd_right hdvd2 b₂
  let G : F2Poly → ℝ := fun ρ => ∑ q ∈ Q_shell, psi P₂ (b₂ * modInv (M₁ * q + ρ) P₂)
  have hcs_pos : |kloostermanSumBare m' (M₁ * P₂) b| ^ 2 ≤
      (2 : ℝ) ^ d₁ * ∑ ρ ∈ polySpace d₁, G ρ ^ 2 := by
    rw [hsplit_crt]
    have htri : |∑ ρ ∈ R_cop, psi M₁ (b₁ * modInv ρ M₁) * G ρ| ≤ ∑ ρ ∈ R_cop, |G ρ| := by
      calc |∑ ρ ∈ R_cop, psi M₁ (b₁ * modInv ρ M₁) * G ρ|
          ≤ ∑ ρ ∈ R_cop, |psi M₁ (b₁ * modInv ρ M₁) * G ρ| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ρ ∈ R_cop, |G ρ| := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [abs_mul, abs_psi, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R_cop (fun _ => (1 : ℝ)) (fun ρ => |G ρ|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hcard_R : (R_cop.card : ℝ) ≤ (2 : ℝ) ^ d₁ := by
      have h1 : R_cop.card ≤ (polySpace d₁).card := Finset.card_filter_le _ _
      rw [card_polySpace] at h1
      exact_mod_cast h1
    have hsub_sum : ∑ ρ ∈ R_cop, G ρ ^ 2 ≤ ∑ ρ ∈ polySpace d₁, G ρ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    calc |∑ ρ ∈ R_cop, psi M₁ (b₁ * modInv ρ M₁) * G ρ| ^ 2
        ≤ (∑ ρ ∈ R_cop, |G ρ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
      _ ≤ (R_cop.card : ℝ) * ∑ ρ ∈ R_cop, G ρ ^ 2 := hcs
      _ ≤ (2 : ℝ) ^ d₁ * ∑ ρ ∈ polySpace d₁, G ρ ^ 2 :=
          mul_le_mul hcard_R hsub_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hexpand_q : ∑ ρ ∈ polySpace d₁, G ρ ^ 2 =
      ∑ qq ∈ Q_shell ×ˢ Q_shell,
        ∑ ρ ∈ polySpace d₁,
          psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂)) := by
    have hsq_G : ∀ ρ ∈ polySpace d₁, G ρ ^ 2 =
        ∑ qq ∈ Q_shell ×ˢ Q_shell,
          psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂)) := by
      intro ρ _
      dsimp [G]
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun qq _ => ?_
      rw [← psi_add, add_comm (M₁ * qq.1) ρ, add_comm (M₁ * qq.2) ρ, mul_add]
    rw [Finset.sum_congr rfl hsq_G, Finset.sum_comm]
  have hoff_bound : ∀ qq ∈ (Q_shell ×ˢ Q_shell).filter (fun qq => qq.1 ≠ qq.2),
      |∑ ρ ∈ polySpace d₁,
          psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂))| ≤
        9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
    intro qq hqq
    have hqq_p := Finset.mem_product.mp (Finset.mem_filter.mp hqq).1
    have hne_q := (Finset.mem_filter.mp hqq).2
    let c₁ := M₁ * qq.1
    let c₂ := M₁ * qq.2
    have hc_mem : ∀ q ∈ Q_shell, M₁ * q ∈ polySpace d₂ := by
      intro q hq
      obtain ⟨hq_mon, hq_deg⟩ := mem_monicShell_iff.mp hq
      have hmon : (M₁ * q).Monic := hM₁_mon.mul hq_mon
      rw [mem_polySpace_iff, degree_eq_natDegree hmon.ne_zero,
        natDegree_mul hM₁_mon.ne_zero hq_mon.ne_zero, hM₁_deg, hq_deg]
      exact_mod_cast (by omega : d₁ + (m' - d₁) < d₂)
    have hc₁_d₂ : c₁ ∈ polySpace d₂ := hc_mem qq.1 hqq_p.1
    have hc₂_d₂ : c₂ ∈ polySpace d₂ := hc_mem qq.2 hqq_p.2
    have hc_ne : c₁ ≠ c₂ := fun h => hne_q (mul_left_cancel₀ hM₁_mon.ne_zero h)
    -- Subspace completion from `polySpace d₁` to `polySpace d₂`:
    have hsub_d : polySpace d₁ ⊆ polySpace d₂ := by
      intro ρ hρ
      rw [mem_polySpace_iff] at hρ ⊢
      exact lt_of_lt_of_le hρ (by exact_mod_cast hd₁₂)
    have hfilt_d : (polySpace d₂).filter (fun x => x ∈ polySpace d₁) = polySpace d₁ := by
      ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub_d hx
    have hcomp :
        ∑ ρ ∈ polySpace d₁, psi P₂ (b₂ * (modInv (ρ + c₁) P₂ + modInv (ρ + c₂) P₂)) =
        ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ d₂) *
          ∑ ξ ∈ polySpace (d₂ - d₁),
            ∑ x ∈ polySpace d₂,
              psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x) := by
      conv_lhs => rw [← hfilt_d]
      rw [Finset.sum_filter]
      have hfour : ∀ x ∈ polySpace d₂,
          (if x ∈ polySpace d₁ then
            psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂)) else 0) =
          ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ d₂) *
            ∑ ξ ∈ polySpace (d₂ - d₁),
              psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x) := by
        intro x hx
        have hf := subspace_fourier_orthogonality hd₂_1 hd₁₂ hP₂_shell hx
        have h2sub : (2 : ℝ) ^ d₂ = (2 : ℝ) ^ d₁ * (2 : ℝ) ^ (d₂ - d₁) := by
          rw [← pow_add, show d₁ + (d₂ - d₁) = d₂ by omega]
        have hf' : (if x ∈ polySpace d₁ then (1 : ℝ) else 0) =
            ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ d₂) * ∑ ξ ∈ polySpace (d₂ - d₁), psi P₂ (ξ * x) := by
          rw [hf]
          split_ifs
          · rw [h2sub]
            have h1 : (2 : ℝ) ^ d₁ ≠ 0 := by positivity
            have h2 : (2 : ℝ) ^ (d₂ - d₁) ≠ 0 := by positivity
            field_simp [h1, h2]
          · simp
        have hmul_ite :
            (if x ∈ polySpace d₁ then
              psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂)) else 0) =
            (if x ∈ polySpace d₁ then (1 : ℝ) else 0) *
              psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂)) := by
          split_ifs <;> ring
        rw [hmul_ite, hf', mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [psi_add, mul_comm]
      rw [Finset.sum_congr rfl hfour, ← Finset.mul_sum, Finset.sum_comm]
    rw [hcomp, abs_mul, abs_of_nonneg (by positivity)]
    have hξ_each : ∀ ξ ∈ polySpace (d₂ - d₁),
        |∑ x ∈ polySpace d₂,
            psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)| ≤
          9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
      intro ξ _
      let X_reg := (polySpace d₂).filter (fun x => x ≠ c₁ ∧ x ≠ c₂)
      let X_sing := (polySpace d₂).filter (fun x => ¬ (x ≠ c₁ ∧ x ≠ c₂))
      have hpart_X : polySpace d₂ = X_reg ∪ X_sing := by
        ext x; simp only [X_reg, X_sing, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj_X : Disjoint X_reg X_sing := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsing_sub : X_sing ⊆ ({c₁, c₂} : Finset F2Poly) := by
        intro x hx
        have hnot := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hsing_le : |∑ x ∈ X_sing,
          psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)| ≤
          2 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
        have h1 : |∑ x ∈ X_sing,
            psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)| ≤ 2 := by
          calc |∑ x ∈ X_sing, _| ≤ ∑ x ∈ X_sing, |psi P₂ _| := Finset.abs_sum_le_sum_abs _ _
            _ = (X_sing.card : ℝ) := by
                have hc : ∀ x ∈ X_sing,
                    |psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)| = 1 :=
                  fun _ _ => abs_psi _ _
                rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 := by
                have hcard2 : X_sing.card ≤ 2 :=
                  le_trans (Finset.card_le_card hsing_sub) (Finset.card_le_two)
                exact_mod_cast hcard2
        have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d₂ : ℝ) / 2) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        nlinarith
      rw [hpart_X, Finset.sum_union hdisj_X]
      calc |∑ x ∈ X_reg, _ + ∑ x ∈ X_sing, _|
          ≤ |∑ x ∈ X_reg, _| + |∑ x ∈ X_sing, _| := abs_add_le _ _
        _ ≤ 7 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) + 2 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) :=
            add_le_add (hWeil b₂ ξ c₁ c₂ hb₂_cop hc₁_d₂ hc₂_d₂ hc_ne) hsing_le
        _ = 9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by ring
    have h2sub : (2 : ℝ) ^ d₂ = (2 : ℝ) ^ d₁ * (2 : ℝ) ^ (d₂ - d₁) := by
      rw [← pow_add, show d₁ + (d₂ - d₁) = d₂ by omega]
    calc ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ d₂) *
          |∑ ξ ∈ polySpace (d₂ - d₁),
            ∑ x ∈ polySpace d₂,
              psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)|
        ≤ ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ d₂) *
          ∑ ξ ∈ polySpace (d₂ - d₁),
            |∑ x ∈ polySpace d₂,
              psi P₂ (b₂ * (modInv (x + c₁) P₂ + modInv (x + c₂) P₂) + ξ * x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((2 : ℝ) ^ d₁ / (2 : ℝ) ^ d₂) *
          ∑ _ξ ∈ polySpace (d₂ - d₁), 9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hξ_each) (by positivity)
      _ = 9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
          rw [Finset.sum_const, card_polySpace, nsmul_eq_mul]
          push_cast
          rw [h2sub]
          have h1 : (2 : ℝ) ^ d₁ ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (d₂ - d₁) ≠ 0 := by positivity
          field_simp [h1, h2]
  -- Split `Q_shell ×ˢ Q_shell` into diagonal and off-diagonal pairs:
  let Q_diag := (Q_shell ×ˢ Q_shell).filter (fun qq => qq.1 = qq.2)
  let Q_off := (Q_shell ×ˢ Q_shell).filter (fun qq => qq.1 ≠ qq.2)
  have hQ_part : Q_shell ×ˢ Q_shell = Q_diag ∪ Q_off := by
    ext qq; simp only [Q_diag, Q_off, Finset.mem_union, Finset.mem_filter]; tauto
  have hQ_disj : Disjoint Q_diag Q_off := by
    rw [Finset.disjoint_left]
    intro qq h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiag_card : Q_diag.card = 2 ^ (m' - d₁) := by
    rw [← card_monicShell (m' - d₁)]
    refine Finset.card_bij (fun qq _ => qq.1) ?_ ?_ ?_
    · intro qq hqq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hqq).1).1
    · intro q₁ h₁ q₂ h₂ heq
      have he1 := (Finset.mem_filter.mp h₁).2
      have he2 := (Finset.mem_filter.mp h₂).2
      exact Prod.ext heq (he1.symm.trans (heq.trans he2))
    · intro q hq
      exact ⟨(q, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hq⟩, rfl⟩, rfl⟩
  have hoff_card : (Q_off.card : ℝ) ≤ (2 : ℝ) ^ (2 * (m' - d₁)) := by
    have h1 : Q_off.card ≤ (Q_shell ×ˢ Q_shell).card := Finset.card_filter_le _ _
    rw [Finset.card_product, card_monicShell, ← pow_add, ← two_mul] at h1
    exact_mod_cast h1
  have hdiag_sum : ∑ qq ∈ Q_diag,
      ∑ ρ ∈ polySpace d₁,
        psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂)) =
      (2 : ℝ) ^ m' := by
    have hd1 : ∀ qq ∈ Q_diag,
        ∑ ρ ∈ polySpace d₁,
          psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂)) =
        (2 : ℝ) ^ d₁ := by
      intro qq hqq
      rw [(Finset.mem_filter.mp hqq).2]
      have h1 : ∀ ρ ∈ polySpace d₁,
          psi P₂ (b₂ * (modInv (ρ + M₁ * qq.2) P₂ + modInv (ρ + M₁ * qq.2) P₂)) = 1 :=
        fun _ _ => by rw [poly_add_self, mul_zero, psi_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, card_polySpace]; simp
    rw [Finset.sum_congr rfl hd1, Finset.sum_const, hdiag_card, nsmul_eq_mul]
    push_cast
    rw [← pow_add, show (m' - d₁) + d₁ = m' by omega]
  have hoff_sum : ∑ qq ∈ Q_off,
      ∑ ρ ∈ polySpace d₁,
        psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂)) ≤
      (2 : ℝ) ^ (2 * (m' - d₁)) * (9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2)) := by
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    calc ∑ qq ∈ Q_off,
          |∑ ρ ∈ polySpace d₁,
            psi P₂ (b₂ * (modInv (ρ + M₁ * qq.1) P₂ + modInv (ρ + M₁ * qq.2) P₂))|
        ≤ ∑ _qq ∈ Q_off, 9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := Finset.sum_le_sum hoff_bound
      _ = (Q_off.card : ℝ) * (9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hoff_card (by positivity)
  calc |kloostermanSumBare m' (M₁ * P₂) b| ^ 2
      ≤ (2 : ℝ) ^ d₁ * ∑ ρ ∈ polySpace d₁, G ρ ^ 2 := hcs_pos
    _ = (2 : ℝ) ^ d₁ * ((∑ qq ∈ Q_diag, _) + (∑ qq ∈ Q_off, _)) := by
          rw [hexpand_q, hQ_part, Finset.sum_union hQ_disj]
    _ ≤ (2 : ℝ) ^ d₁ * ((2 : ℝ) ^ m' +
          (2 : ℝ) ^ (2 * (m' - d₁)) * (9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2))) := by
          rw [hdiag_sum]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hoff_sum) (by positivity)
    _ = (2 : ℝ) ^ (m' + d₁) + 9 * (2 : ℝ) ^ (2 * m' - d₁) * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
          have h1 : (2 : ℝ) ^ d₁ * (2 : ℝ) ^ m' = (2 : ℝ) ^ (m' + d₁) := by
            rw [← pow_add, add_comm]
          have h2 : (2 : ℝ) ^ d₁ * (2 : ℝ) ^ (2 * (m' - d₁)) = (2 : ℝ) ^ (2 * m' - d₁) := by
            rw [← pow_add, show d₁ + 2 * (m' - d₁) = 2 * m' - d₁ by omega]
          calc (2 : ℝ) ^ d₁ * ((2 : ℝ) ^ m' +
                (2 : ℝ) ^ (2 * (m' - d₁)) * (9 * (2 : ℝ) ^ ((d₂ : ℝ) / 2)))
              = ((2 : ℝ) ^ d₁ * (2 : ℝ) ^ m') +
                9 * ((2 : ℝ) ^ d₁ * (2 : ℝ) ^ (2 * (m' - d₁))) * (2 : ℝ) ^ ((d₂ : ℝ) / 2) := by
                  ring
            _ = _ := by rw [h1, h2]

/-! ## Section 3: Microscopic Short-Window Prime-Modulus Dispersion (Theorem 1.4(ii)) -/

open Classical in
/-- The modified prime-shell sum `S̃_prime(M; a) := ∑_{P ∈ 𝒫_m, P ∤ a M} ψ_M(a P̄_M)`
(Theorem 1.4(ii)). -/
noncomputable def tildePrimeKloostermanSum (m : ℕ) (M a : F2Poly) : ℝ :=
  ∑ P ∈ (primeShell m).filter (fun P => ¬ P ∣ a ∧ ¬ P ∣ M), psi M (a * modInv P M)

open Classical in
/-- For any nonzero `a ∈ 𝒫_{< 2m} \ {0}`, `S̃_prime(M; a)` and `S_prime(M; a)` differ by at
most `1` (since `deg a < 2m` allows at most one degree-`m` irreducible divisor of `a`). -/
theorem tildePrime_sub_prime_abs_le_one {m : ℕ} (hm : 1 ≤ m) (M : F2Poly) {a : F2Poly}
    (ha_mem : a ∈ polySpace (2 * m)) (ha_nz : a ≠ 0) :
    |tildePrimeKloostermanSum m M a - primeKloostermanSum m M a| ≤ 1 := by
  let S_keep := (primeShell m).filter (fun P => ¬ P ∣ a ∧ ¬ P ∣ M)
  let S_drop := (primeShell m).filter (fun P => P ∣ a ∧ ¬ P ∣ M)
  have hpart : (primeShell m).filter (fun P => ¬ P ∣ M) = S_keep ∪ S_drop := by
    ext P; simp only [S_keep, S_drop, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint S_keep S_drop := by
    rw [Finset.disjoint_left]
    intro P h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hcard_drop : S_drop.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro P₁ hP₁ P₂ hP₂
    by_contra hne
    obtain ⟨hP₁_mon, hP₁_deg, hP₁_irr⟩ := mem_primeShell_iff.mp (Finset.mem_filter.mp hP₁).1
    obtain ⟨hP₂_mon, hP₂_deg, hP₂_irr⟩ := mem_primeShell_iff.mp (Finset.mem_filter.mp hP₂).1
    have hcop12 : IsCoprime P₁ P₂ := by
      refine (Irreducible.coprime_iff_not_dvd hP₁_irr).mpr fun hdvd => hne ?_
      rcases hdvd with ⟨u, hu⟩
      rcases hP₂_irr.isUnit_or_isUnit hu with h1u | huu
      · exact False.elim (hP₁_irr.not_isUnit h1u)
      · have hu1 : u = 1 := (isUnit_iff_eq_one u).mp huu
        rw [hu1, mul_one] at hu; exact hu.symm
    have hd12_a : P₁ * P₂ ∣ a :=
      hcop12.mul_dvd (Finset.mem_filter.mp hP₁).2.1 (Finset.mem_filter.mp hP₂).2.1
    have hdeg_le : (P₁ * P₂).natDegree ≤ a.natDegree :=
      Polynomial.natDegree_le_of_dvd hd12_a ha_nz
    have ha_lt : a.natDegree < 2 * m := natDegree_lt_of_mem_polySpace (by omega) ha_mem
    rw [natDegree_mul hP₁_mon.ne_zero hP₂_mon.ne_zero, hP₁_deg, hP₂_deg] at hdeg_le
    omega
  unfold tildePrimeKloostermanSum primeKloostermanSum
  change |∑ P ∈ S_keep, psi M (a * modInv P M) -
      ∑ P ∈ (primeShell m).filter (fun P => ¬ P ∣ M), psi M (a * modInv P M)| ≤ 1
  rw [hpart, Finset.sum_union hdisj]
  have hsub : ∑ P ∈ S_keep, psi M (a * modInv P M) -
      (∑ P ∈ S_keep, psi M (a * modInv P M) + ∑ P ∈ S_drop, psi M (a * modInv P M)) =
      -(∑ P ∈ S_drop, psi M (a * modInv P M)) := by ring
  rw [hsub, abs_neg]
  calc |∑ P ∈ S_drop, psi M (a * modInv P M)|
      ≤ ∑ P ∈ S_drop, |psi M (a * modInv P M)| := Finset.abs_sum_le_sum_abs _ _
    _ = (S_drop.card : ℝ) := by
          have hc : ∀ P ∈ S_drop, |psi M (a * modInv P M)| = 1 := fun _ _ => abs_psi _ _
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by exact_mod_cast hcard_drop

open Classical in
/-- **Theorem 1.4(ii), Equation (1.13) (`eq:short-window-dispersion`): Microscopic short-interval
prime-modulus dispersion.**
For every center `M₀ ∈ ℳ_{2m}` (`m ≥ 1`), window dimension `m < d_W ≤ 2m`, and nonzero numerator
`a ∈ 𝒫_{< 2m} \ {0}`, assuming the 1D prime-modulus complete Kloosterman Weil bound
`|Kl_P(ξ, b)| ≤ 2 · 2^{m / 2}` for `P ∈ 𝒫_m` and `P ∤ b`,
`(1 / 2^{d_W}) ∑_{u ∈ 𝒫_{< d_W}} |S̃_prime(M₀ + u; a)|^2 ≤ 2^m / m + 5 · 2^{3m - d_W} / m^2`. -/
theorem thm_1_4_ii_short_window_dispersion {m d_W : ℕ} {M₀ a : F2Poly}
    (hm : 1 ≤ m) (hdW_lb : m < d_W) (hdW_ub : d_W ≤ 2 * m)
    (hM₀ : M₀ ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m)) (ha_nz : a ≠ 0)
    (hKlWeil : ∀ P ∈ primeShell m, ∀ ξ b : F2Poly, ¬ P ∣ b →
      |completeKloosterman P ξ b| ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) :
    ((1 : ℝ) / (2 : ℝ) ^ d_W) *
        ∑ u ∈ polySpace d_W, |tildePrimeKloostermanSum m (M₀ + u) a| ^ 2 ≤
      (2 : ℝ) ^ m / (m : ℝ) + 5 * ((2 : ℝ) ^ (3 * m - d_W) / (m : ℝ) ^ 2) := by
  have _ := ha_nz
  have _ := hdW_lb
  let Pa := (primeShell m).filter (fun P => ¬ P ∣ a)
  have hMu_shell : ∀ u ∈ polySpace d_W, M₀ + u ∈ monicShell (2 * m) := by
    intro u hu
    rcases Finset.mem_image.mp hM₀ with ⟨r₀, hr₀, hM₀_eq⟩
    have hu_2m : u ∈ polySpace (2 * m) := by
      rw [mem_polySpace_iff]
      exact lt_of_lt_of_le (mem_polySpace_iff.mp hu) (by exact_mod_cast hdW_ub)
    rw [monicShell, Finset.mem_image]
    exact ⟨r₀ + u, add_mem_polySpace hr₀ hu_2m, by rw [← hM₀_eq]; ring⟩
  -- Step 1: Reciprocity swap `ψ_{M₀ + u}(a P̄) = ψ_P(a (M₀ + u)̄)` for `P ∈ Pa`, `P ∤ M₀ + u`:
  have hswap : ∀ u ∈ polySpace d_W,
      tildePrimeKloostermanSum m (M₀ + u) a =
        ∑ P ∈ Pa.filter (fun P => ¬ P ∣ (M₀ + u)), psi P (a * modInv (M₀ + u) P) := by
    intro u hu
    unfold tildePrimeKloostermanSum
    have hfilt : (primeShell m).filter (fun P => ¬ P ∣ a ∧ ¬ P ∣ (M₀ + u)) =
        Pa.filter (fun P => ¬ P ∣ (M₀ + u)) := by
      ext P; simp only [Pa, Finset.mem_filter]; tauto
    rw [hfilt]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP_pa := (Finset.mem_filter.mp hP).1
    have hP_notM := (Finset.mem_filter.mp hP).2
    obtain ⟨hP_mon, hP_deg, hP_irr⟩ := mem_primeShell_iff.mp (Finset.mem_filter.mp hP_pa).1
    obtain ⟨hMu_mon, hMu_deg⟩ := mem_monicShell_iff.mp (hMu_shell u hu)
    have hcop_Mu_P : IsCoprime (M₀ + u) P :=
      ((Irreducible.coprime_iff_not_dvd hP_irr).mpr hP_notM).symm
    have hMu1 : 1 ≤ (M₀ + u).natDegree := by omega
    have hP1 : 1 ≤ P.natDegree := by omega
    have ha_lt_3m : a.degree < ((((M₀ + u) * P).natDegree - 1 : ℕ) : WithBot ℕ) := by
      rw [natDegree_mul hMu_mon.ne_zero hP_mon.ne_zero, hMu_deg, hP_deg]
      exact lt_of_lt_of_le (mem_polySpace_iff.mp ha_mem)
        (by exact_mod_cast (by omega : 2 * m ≤ 2 * m + m - 1))
    have hres_sum :=
      (lemma_2_1_two_modulus_reciprocity hMu1 hP1 hcop_Mu_P).2.2 a ha_lt_3m
    have hres_eq : resInf (a * modInv P (M₀ + u)) (M₀ + u) =
        resInf (a * modInv (M₀ + u) P) P := (f2m_add_eq_zero_iff _ _).mp hres_sum
    simp only [psi, hres_eq]
  -- Step 2: Expand `∑_{u ∈ 𝒫_{< d_W}} |S̃_prime(M₀ + u; a)|^2` and interchange sums:
  have hexpand :
      ∑ u ∈ polySpace d_W, |tildePrimeKloostermanSum m (M₀ + u) a| ^ 2 =
        ∑ PP ∈ Pa ×ˢ Pa,
          ∑ u ∈ (polySpace d_W).filter (fun u => ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
            psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2) := by
    have hu_sq : ∀ u ∈ polySpace d_W,
        |tildePrimeKloostermanSum m (M₀ + u) a| ^ 2 =
          ∑ PP ∈ Pa ×ˢ Pa,
            if ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u) then
              psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2)
            else 0 := by
      intro u hu
      rw [sq_abs, hswap u hu, sq, Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun PP _ => ?_
      by_cases h1 : ¬ PP.1 ∣ (M₀ + u) <;> by_cases h2 : ¬ PP.2 ∣ (M₀ + u) <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hu_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun PP _ => ?_
    rw [← Finset.sum_filter]
  -- Step 3: Bound off-diagonal pairs `PP.1 ≠ PP.2` by `4 * 2^m`:
  have hoff_PP : ∀ PP ∈ (Pa ×ˢ Pa).filter (fun PP => PP.1 ≠ PP.2),
      |∑ u ∈ (polySpace d_W).filter (fun u => ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
          psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2)| ≤
        4 * (2 : ℝ) ^ m := by
    intro PP hPP
    have hPP_prod := Finset.mem_product.mp (Finset.mem_filter.mp hPP).1
    have hP_ne := (Finset.mem_filter.mp hPP).2
    let P₁ := PP.1
    let P₂ := PP.2
    have hP₁_not_a : ¬ P₁ ∣ a := (Finset.mem_filter.mp hPP_prod.1).2
    have hP₂_not_a : ¬ P₂ ∣ a := (Finset.mem_filter.mp hPP_prod.2).2
    obtain ⟨hP₁_mon, hP₁_deg, hP₁_irr⟩ :=
      mem_primeShell_iff.mp (Finset.mem_filter.mp hPP_prod.1).1
    obtain ⟨hP₂_mon, hP₂_deg, hP₂_irr⟩ :=
      mem_primeShell_iff.mp (Finset.mem_filter.mp hPP_prod.2).1
    have hP₁_shell : P₁ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hP₁_mon, hP₁_deg⟩
    have hP₂_shell : P₂ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hP₂_mon, hP₂_deg⟩
    have hcop12 : IsCoprime P₁ P₂ := by
      refine (Irreducible.coprime_iff_not_dvd hP₁_irr).mpr fun hdvd => hP_ne ?_
      rcases hdvd with ⟨u, hu⟩
      rcases hP₂_irr.isUnit_or_isUnit hu with h1u | huu
      · exact False.elim (hP₁_irr.not_isUnit h1u)
      · have hu1 : u = 1 := (isUnit_iff_eq_one u).mp huu
        rw [hu1, mul_one] at hu; exact hu.symm
    let N := P₁ * P₂
    have hN_shell : N ∈ monicShell (2 * m) := by
      refine mem_monicShell_iff.mpr ⟨hP₁_mon.mul hP₂_mon, ?_⟩
      rw [natDegree_mul hP₁_mon.ne_zero hP₂_mon.ne_zero, hP₁_deg, hP₂_deg]; ring
    have hP₁_1 : 1 ≤ P₁.natDegree := hP₁_deg ▸ hm
    have hP₂_1 : 1 ≤ P₂.natDegree := hP₂_deg ▸ hm
    have hN_1 : 1 ≤ N.natDegree := by
      rw [(mem_monicShell_iff.mp hN_shell).2]; omega
    let B := a * (P₁ + P₂)
    have hB_mod1 : P₁ ∣ B * modInv P₂ P₁ + a := by
      have hinv := dvd_mul_modInv_add_one hP₁_1 hcop12.symm
      have halg : B * modInv P₂ P₁ + a = a * (P₂ * modInv P₂ P₁ + 1) + P₁ * (a * modInv P₂ P₁) := by
        dsimp [B]; ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_right hinv a) (dvd_mul_right P₁ _)
    have hB_mod2 : P₂ ∣ B * modInv P₁ P₂ + a := by
      have hinv := dvd_mul_modInv_add_one hP₂_1 hcop12
      have halg : B * modInv P₁ P₂ + a = a * (P₁ * modInv P₁ P₂ + 1) + P₂ * (a * modInv P₁ P₂) := by
        dsimp [B]; ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_right hinv a) (dvd_mul_right P₂ _)
    -- Fold `ψ_{P₁} · ψ_{P₂} = ψ_{P₁ P₂}(B (M₀ + u)̄_{P₁ P₂})`:
    have hfilt_cop : (polySpace d_W).filter (fun u => ¬ P₁ ∣ (M₀ + u) ∧ ¬ P₂ ∣ (M₀ + u)) =
        (polySpace d_W).filter (fun u => IsCoprime (M₀ + u) N) := by
      ext u
      simp only [Finset.mem_filter, N]
      rw [IsCoprime.mul_right_iff,
        ← Irreducible.coprime_iff_not_dvd hP₁_irr,
        ← Irreducible.coprime_iff_not_dvd hP₂_irr]
      exact and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩,
        fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    have hfold_u :
        ∑ u ∈ (polySpace d_W).filter (fun u => ¬ P₁ ∣ (M₀ + u) ∧ ¬ P₂ ∣ (M₀ + u)),
            psi P₁ (a * modInv (M₀ + u) P₁) * psi P₂ (a * modInv (M₀ + u) P₂) =
          ∑ u ∈ (polySpace d_W).filter (fun u => IsCoprime (M₀ + u) N),
            psi N (B * modInv (M₀ + u) N) := by
      rw [hfilt_cop]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_cop := (Finset.mem_filter.mp hu).2
      rcases IsCoprime.mul_right_iff.mp hu_cop with ⟨hc1, hc2⟩
      have hrec := (lemma_2_1_two_modulus_reciprocity hP₁_1 hP₂_1 hcop12).2.1
        (B * modInv (M₀ + u) N)
      symm
      rw [hrec]
      congr 1
      · apply psi_congr
        have hd_inv : P₁ ∣ modInv (M₀ + u) N + modInv (M₀ + u) P₁ := by
          have h1 : P₁ ∣ (M₀ + u) * modInv (M₀ + u) N + 1 :=
            dvd_trans (dvd_mul_right P₁ P₂) (dvd_mul_modInv_add_one hN_1 hu_cop)
          have h2 := dvd_mul_modInv_add_one hP₁_1 hc1
          have hsum := dvd_add h1 h2
          have halg : ((M₀ + u) * modInv (M₀ + u) N + 1) + ((M₀ + u) * modInv (M₀ + u) P₁ + 1) =
              (M₀ + u) * (modInv (M₀ + u) N + modInv (M₀ + u) P₁) := by
            calc ((M₀ + u) * modInv (M₀ + u) N + 1) + ((M₀ + u) * modInv (M₀ + u) P₁ + 1)
                = (M₀ + u) * (modInv (M₀ + u) N + modInv (M₀ + u) P₁) + (1 + 1) := by ring
              _ = _ := by rw [poly_add_self, add_zero]
          rw [halg] at hsum
          exact hc1.symm.dvd_of_dvd_mul_left hsum
        have halg : B * modInv (M₀ + u) N * modInv P₂ P₁ + a * modInv (M₀ + u) P₁ =
            (B * modInv P₂ P₁) * (modInv (M₀ + u) N + modInv (M₀ + u) P₁) +
            (B * modInv P₂ P₁ + a) * modInv (M₀ + u) P₁ := by
          calc B * modInv (M₀ + u) N * modInv P₂ P₁ + a * modInv (M₀ + u) P₁
              = B * modInv (M₀ + u) N * modInv P₂ P₁ + a * modInv (M₀ + u) P₁ +
                  (B * modInv P₂ P₁ * modInv (M₀ + u) P₁ +
                   B * modInv P₂ P₁ * modInv (M₀ + u) P₁) := by
                    rw [poly_add_self, add_zero]
            _ = _ := by ring
        rw [halg]
        exact dvd_add (dvd_mul_of_dvd_right hd_inv _) (dvd_mul_of_dvd_left hB_mod1 _)
      · apply psi_congr
        have hd_inv : P₂ ∣ modInv (M₀ + u) N + modInv (M₀ + u) P₂ := by
          have h1 : P₂ ∣ (M₀ + u) * modInv (M₀ + u) N + 1 :=
            dvd_trans (dvd_mul_left P₂ P₁) (dvd_mul_modInv_add_one hN_1 hu_cop)
          have h2 := dvd_mul_modInv_add_one hP₂_1 hc2
          have hsum := dvd_add h1 h2
          have halg : ((M₀ + u) * modInv (M₀ + u) N + 1) + ((M₀ + u) * modInv (M₀ + u) P₂ + 1) =
              (M₀ + u) * (modInv (M₀ + u) N + modInv (M₀ + u) P₂) := by
            calc ((M₀ + u) * modInv (M₀ + u) N + 1) + ((M₀ + u) * modInv (M₀ + u) P₂ + 1)
                = (M₀ + u) * (modInv (M₀ + u) N + modInv (M₀ + u) P₂) + (1 + 1) := by ring
              _ = _ := by rw [poly_add_self, add_zero]
          rw [halg] at hsum
          exact hc2.symm.dvd_of_dvd_mul_left hsum
        have halg : B * modInv (M₀ + u) N * modInv P₁ P₂ + a * modInv (M₀ + u) P₂ =
            (B * modInv P₁ P₂) * (modInv (M₀ + u) N + modInv (M₀ + u) P₂) +
            (B * modInv P₁ P₂ + a) * modInv (M₀ + u) P₂ := by
          calc B * modInv (M₀ + u) N * modInv P₁ P₂ + a * modInv (M₀ + u) P₂
              = B * modInv (M₀ + u) N * modInv P₁ P₂ + a * modInv (M₀ + u) P₂ +
                  (B * modInv P₁ P₂ * modInv (M₀ + u) P₂ +
                   B * modInv P₁ P₂ * modInv (M₀ + u) P₂) := by
                    rw [poly_add_self, add_zero]
            _ = _ := by ring
        rw [halg]
        exact dvd_add (dvd_mul_of_dvd_right hd_inv _) (dvd_mul_of_dvd_left hB_mod2 _)
    change |∑ u ∈ (polySpace d_W).filter (fun u => ¬ P₁ ∣ (M₀ + u) ∧ ¬ P₂ ∣ (M₀ + u)),
        psi P₁ (a * modInv (M₀ + u) P₁) * psi P₂ (a * modInv (M₀ + u) P₂)| ≤ 4 * (2 : ℝ) ^ m
    rw [hfold_u, short_window_subspace_completion (by omega : 1 ≤ 2 * m) hdW_ub hN_shell,
      abs_mul, abs_of_nonneg (by positivity)]
    have hkl_bound : ∀ ξ ∈ polySpace (2 * m - d_W),
        |psi N (ξ * M₀) * completeKloosterman N ξ B| ≤ 4 * (2 : ℝ) ^ m := by
      intro ξ _
      rw [abs_mul, abs_psi, one_mul]
      have hcrt_kl : completeKloosterman N ξ B =
          completeKloosterman P₁ (ξ * modInv P₂ P₁) a *
            completeKloosterman P₂ (ξ * modInv P₁ P₂) a := by
        have hmul := completeKloosterman_mul_coprime hm hm hP₁_shell hP₂_shell hcop12 ξ B
        have hc1 := completeKloosterman_congr P₁ (η₁ := ξ * modInv P₂ P₁)
          (η₂ := ξ * modInv P₂ P₁) (by rw [poly_add_self]; exact dvd_zero P₁) hB_mod1
        have hc2 := completeKloosterman_congr P₂ (η₁ := ξ * modInv P₁ P₂)
          (η₂ := ξ * modInv P₁ P₂) (by rw [poly_add_self]; exact dvd_zero P₂) hB_mod2
        dsimp [N]
        rw [hmul, hc1, hc2]
      rw [hcrt_kl, abs_mul]
      have hb1 := hKlWeil P₁ (Finset.mem_filter.mp hPP_prod.1).1 (ξ * modInv P₂ P₁) a hP₁_not_a
      have hb2 := hKlWeil P₂ (Finset.mem_filter.mp hPP_prod.2).1 (ξ * modInv P₁ P₂) a hP₂_not_a
      calc |completeKloosterman P₁ (ξ * modInv P₂ P₁) a| *
            |completeKloosterman P₂ (ξ * modInv P₁ P₂) a|
          ≤ (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) * (2 * (2 : ℝ) ^ ((m : ℝ) / 2)) :=
            mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
        _ = 4 * ((2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2)) := by ring
        _ = 4 * (2 : ℝ) ^ m := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (m : ℝ) / 2 + (m : ℝ) / 2 = (m : ℝ) by ring, Real.rpow_natCast]
    have h2sub : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ d_W * (2 : ℝ) ^ (2 * m - d_W) := by
      rw [← pow_add, show d_W + (2 * m - d_W) = 2 * m by omega]
    calc ((2 : ℝ) ^ d_W / (2 : ℝ) ^ (2 * m)) *
          |∑ ξ ∈ polySpace (2 * m - d_W), psi N (ξ * M₀) * completeKloosterman N ξ B|
        ≤ ((2 : ℝ) ^ d_W / (2 : ℝ) ^ (2 * m)) *
          ∑ ξ ∈ polySpace (2 * m - d_W), |psi N (ξ * M₀) * completeKloosterman N ξ B| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ((2 : ℝ) ^ d_W / (2 : ℝ) ^ (2 * m)) *
          ∑ _ξ ∈ polySpace (2 * m - d_W), 4 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hkl_bound) (by positivity)
      _ = 4 * (2 : ℝ) ^ m := by
          rw [Finset.sum_const, card_polySpace, nsmul_eq_mul]
          push_cast
          rw [h2sub]
          have h1 : (2 : ℝ) ^ d_W ≠ 0 := by positivity
          have h2 : (2 : ℝ) ^ (2 * m - d_W) ≠ 0 := by positivity
          field_simp [h1, h2]
  -- Step 4: Assemble diagonal `PP.1 = PP.2` and off-diagonal `PP.1 ≠ PP.2`:
  let Pa_diag := (Pa ×ˢ Pa).filter (fun PP => PP.1 = PP.2)
  let Pa_off := (Pa ×ˢ Pa).filter (fun PP => PP.1 ≠ PP.2)
  have hPa_part : Pa ×ˢ Pa = Pa_diag ∪ Pa_off := by
    ext PP; simp only [Pa_diag, Pa_off, Finset.mem_union, Finset.mem_filter]; tauto
  have hPa_disj : Disjoint Pa_diag Pa_off := by
    rw [Finset.disjoint_left]
    intro PP h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hPa_card_ub : (Pa.card : ℝ) ≤ (2 : ℝ) ^ m / (m : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), mul_comm]
    have h1 : Pa.card ≤ (primeShell m).card := Finset.card_filter_le _ _
    exact_mod_cast le_trans (Nat.mul_le_mul_left m h1) (mul_card_primeShell_le hm)
  have hdiag_card : Pa_diag.card = Pa.card := by
    refine Finset.card_bij (fun PP _ => PP.1) ?_ ?_ ?_
    · intro PP hPP; exact (Finset.mem_product.mp (Finset.mem_filter.mp hPP).1).1
    · intro p₁ h₁ p₂ h₂ heq
      have he1 := (Finset.mem_filter.mp h₁).2
      have he2 := (Finset.mem_filter.mp h₂).2
      exact Prod.ext heq (he1.symm.trans (heq.trans he2))
    · intro P hP
      exact ⟨(P, P), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP, hP⟩, rfl⟩, rfl⟩
  have hdiag_le : ∑ PP ∈ Pa_diag,
      ∑ u ∈ (polySpace d_W).filter (fun u => ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
        psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2) ≤
      (2 : ℝ) ^ d_W * ((2 : ℝ) ^ m / (m : ℝ)) := by
    have hd_each : ∀ PP ∈ Pa_diag,
        ∑ u ∈ (polySpace d_W).filter (fun u => ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
          psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2) ≤
        (2 : ℝ) ^ d_W := by
      intro PP hPP
      rw [(Finset.mem_filter.mp hPP).2]
      have hsq1 : ∀ u ∈ (polySpace d_W).filter (fun u => ¬ PP.2 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
          psi PP.2 (a * modInv (M₀ + u) PP.2) * psi PP.2 (a * modInv (M₀ + u) PP.2) = 1 :=
        fun _ _ => psi_sq _ _
      rw [Finset.sum_congr rfl hsq1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : ((polySpace d_W).filter (fun u => ¬ PP.2 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u))).card ≤
          2 ^ d_W := by
        rw [← card_polySpace d_W]
        exact Finset.card_filter_le _ _
      exact_mod_cast hc
    calc ∑ PP ∈ Pa_diag, _ ≤ ∑ _PP ∈ Pa_diag, (2 : ℝ) ^ d_W := Finset.sum_le_sum hd_each
      _ = (Pa.card : ℝ) * (2 : ℝ) ^ d_W := by
          rw [Finset.sum_const, hdiag_card, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ m / (m : ℝ)) * (2 : ℝ) ^ d_W :=
          mul_le_mul_of_nonneg_right hPa_card_ub (by positivity)
      _ = _ := by ring
  have hoff_le : ∑ PP ∈ Pa_off,
      ∑ u ∈ (polySpace d_W).filter (fun u => ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
        psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2) ≤
      4 * ((2 : ℝ) ^ (3 * m) / (m : ℝ) ^ 2) := by
    have hoff_card : (Pa_off.card : ℝ) ≤ (2 : ℝ) ^ (2 * m) / (m : ℝ) ^ 2 := by
      have h1 : (Pa_off.card : ℝ) ≤ (Pa.card : ℝ) ^ 2 := by
        have hn : Pa_off.card ≤ (Pa ×ˢ Pa).card := Finset.card_filter_le _ _
        rw [Finset.card_product, ← sq] at hn
        exact_mod_cast hn
      calc (Pa_off.card : ℝ) ≤ (Pa.card : ℝ) ^ 2 := h1
        _ ≤ ((2 : ℝ) ^ m / (m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hPa_card_ub 2
        _ = (2 : ℝ) ^ (2 * m) / (m : ℝ) ^ 2 := by
            rw [div_pow, ← pow_mul, mul_comm m 2]
    refine le_trans (le_abs_self _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    calc ∑ PP ∈ Pa_off,
          |∑ u ∈ (polySpace d_W).filter (fun u => ¬ PP.1 ∣ (M₀ + u) ∧ ¬ PP.2 ∣ (M₀ + u)),
            psi PP.1 (a * modInv (M₀ + u) PP.1) * psi PP.2 (a * modInv (M₀ + u) PP.2)|
        ≤ ∑ _PP ∈ Pa_off, 4 * (2 : ℝ) ^ m := Finset.sum_le_sum hoff_PP
      _ = (Pa_off.card : ℝ) * (4 * (2 : ℝ) ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (2 * m) / (m : ℝ) ^ 2) * (4 * (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hoff_card (by positivity)
      _ = 4 * (((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ m) / (m : ℝ) ^ 2) := by ring
      _ = 4 * ((2 : ℝ) ^ (3 * m) / (m : ℝ) ^ 2) := by
          rw [← pow_add, show 2 * m + m = 3 * m by omega]
  rw [hexpand, hPa_part, Finset.sum_union hPa_disj]
  have h2_split : (2 : ℝ) ^ (3 * m) = (2 : ℝ) ^ d_W * (2 : ℝ) ^ (3 * m - d_W) := by
    rw [← pow_add, show d_W + (3 * m - d_W) = 3 * m by omega]
  have hdiv_step : ((1 : ℝ) / (2 : ℝ) ^ d_W) *
      ((2 : ℝ) ^ d_W * ((2 : ℝ) ^ m / (m : ℝ)) + 4 * ((2 : ℝ) ^ (3 * m) / (m : ℝ) ^ 2)) =
      (2 : ℝ) ^ m / (m : ℝ) + 4 * ((2 : ℝ) ^ (3 * m - d_W) / (m : ℝ) ^ 2) := by
    rw [h2_split]
    have h2W : (2 : ℝ) ^ d_W ≠ 0 := by positivity
    have hm2 : (m : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [h2W, hm2]
  calc ((1 : ℝ) / (2 : ℝ) ^ d_W) * ((∑ PP ∈ Pa_diag, _) + (∑ PP ∈ Pa_off, _))
      ≤ ((1 : ℝ) / (2 : ℝ) ^ d_W) *
          ((2 : ℝ) ^ d_W * ((2 : ℝ) ^ m / (m : ℝ)) + 4 * ((2 : ℝ) ^ (3 * m) / (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiag_le hoff_le) (by positivity)
    _ = (2 : ℝ) ^ m / (m : ℝ) + 4 * ((2 : ℝ) ^ (3 * m - d_W) / (m : ℝ) ^ 2) := hdiv_step
    _ ≤ (2 : ℝ) ^ m / (m : ℝ) + 5 * ((2 : ℝ) ^ (3 * m - d_W) / (m : ℝ) ^ 2) := by
          have hnn : 0 ≤ (2 : ℝ) ^ (3 * m - d_W) / (m : ℝ) ^ 2 := by positivity
          linarith

end F2PrimeShellKloosterman
