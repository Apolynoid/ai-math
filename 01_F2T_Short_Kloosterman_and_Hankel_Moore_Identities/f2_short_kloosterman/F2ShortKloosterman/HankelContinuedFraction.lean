module

public import F2ShortKloosterman.Preliminaries
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Consecutive `𝔽₂`-Hankel Minors and Final Continued-Fraction Partial Quotient

This module formalizes Section 5.1 (**Theorem 1.5**, `thm:hankel`) of
*Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the Quarter-Root Threshold and
Characteristic-2 Structural Identities*:

* Formal Laurent negative-power coefficients `laurentNegCoeff f x s` (`[T^{-s}](f(T) / x(T))`)
  and the exact finite Laurent truncation polynomial identity `laurent_truncation_identity`.
* Symmetric `k × k` `𝔽₂`-Hankel matrix `hankelMatrix M x k` (`𝐇_k(x)`) and right-hand vector
  `laurentVec a x m` (`𝐛_a(x)`).
* Equivalence of the `2m × 2m` Bézout equation `x y + k M = a` (`deg y < 2m, deg k < m`) with
  the `m × m` `𝔽₂`-linear Hankel system `𝐇_m(x) 𝛅 = 𝐛_a(x)`.
* **Theorem 1.5(i)** (`thm_1_5_i_hankel_coprime`): `1_{gcd(x, M) = 1} = det_{𝔽₂} 𝐇_m(x)`.
* **Theorem 1.5(ii)** (`thm_1_5_ii_hankel_cramer_residue`):
  `Res_∞(a x̄_M / M) = det_{𝔽₂}[𝐡₀(x), ..., 𝐡_{m - 2}(x), 𝐛_a(x)]`.
* Simple polynomial Euclidean continued-fraction partial quotients `polyCFQuotients r₀ x` and
  `finalCFPartialQuotientDeg M x`, proving `deg(r̄₀_x) = deg x - deg a_s(r₀ / x)`.
* **Theorem 1.5(iii)** (`thm_1_5_iii_hankel_cf_and_critical_sum`):
  `Res_∞(x̄_M / M) = det_{𝔽₂} 𝐇_{m - 1}(x) = 1_{deg a_s = 1}` and Equation (1.6) expressing
  `S(M; 1)` both via consecutive `𝔽₂`-Hankel determinants and as
  `#{gcd(x, M) = 1, deg a_s ≥ 2} - #{gcd(x, M) = 1, deg a_s = 1}`.
-/

@[expose] public section

open Polynomial Matrix

namespace F2ShortKloosterman

/-! ## Formal Laurent Negative-Power Coefficients and Hankel Matrices -/

/-- The `s`-th negative-power Laurent coefficient `[T^{-s}](f(T) / x(T)) = Res_∞(T^{s - 1} f / x)`
for `s ≥ 1` (and `0` at `s = 0`). -/
noncomputable def laurentNegCoeff (f x : F2Poly) (s : ℕ) : F2 :=
  if s = 0 then 0 else resInf (X ^ (s - 1) * f) x

@[simp]
theorem laurentNegCoeff_succ (f x : F2Poly) (k : ℕ) :
    laurentNegCoeff f x (k + 1) = resInf (X ^ k * f) x := by
  simp [laurentNegCoeff]

/-- Exact polynomial Laurent expansion identity to arbitrary truncation order `N`:
for `x ∈ ℳ_m` (`m ≥ 1`) and `f ∈ 𝔽₂[T]`,
`T^N f = (f /ₘ x) T^N x + (∑_{j < N} h_{j + 1}(f, x) T^{N - 1 - j}) x + ((T^N f) %ₘ x)`,
confirming that `laurentNegCoeff f x s` is the exact coefficient of `T^{-s}` in `f(T)/x(T)`. -/
theorem laurent_truncation_identity {m : ℕ} {x : F2Poly}
    (hm : 1 ≤ m) (hx : x ∈ monicShell m) (f : F2Poly) (N : ℕ) :
    X ^ N * f =
      (f /ₘ x) * X ^ N * x +
      (∑ j ∈ Finset.range N, C (laurentNegCoeff f x (j + 1)) * X ^ (N - 1 - j)) * x +
      ((X ^ N * f) %ₘ x) := by
  obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
  have hx1 : 1 ≤ x.natDegree := hx_deg ▸ hm
  induction N with
  | zero =>
    simp only [pow_zero, one_mul, mul_one, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero]
    have hq := Polynomial.modByMonic_add_div f x
    calc f = f %ₘ x + x * (f /ₘ x) := hq.symm
      _ = (f /ₘ x) * x + f %ₘ x := by ring
  | succ N ih =>
    let rN := (X ^ N * f) %ₘ x
    let cTop := rN.coeff (m - 1)
    have hcTop_eq : laurentNegCoeff f x (N + 1) = cTop := by
      simp [laurentNegCoeff, resInf, rN, hx_deg, cTop]
    -- One Euclidean shift step `X * rN = C cTop * x + ((X^(N+1) * f) %ₘ x)`:
    have hstep_rem : X * rN = C cTop * x + (X ^ (N + 1) * f) %ₘ x := by
      rcases Finset.mem_image.mp hx with ⟨ux, hux, hx_eq⟩
      let rLow := rN + C cTop * X ^ (m - 1)
      have hrN_mem : rN ∈ polySpace m := hx_deg ▸ modByMonic_mem_polySpace hx1 _
      have hrLow_lt : rLow.degree < ((m - 1 : ℕ) : WithBot ℕ) := by
        by_cases hrz : rLow = 0
        · rw [hrz]; exact WithBot.bot_lt_coe _
        · refine (degree_lt_iff_coeff_zero rLow (m - 1)).mpr ?_
          intro d hd
          change (rN + C cTop * X ^ (m - 1)).coeff d = 0
          rw [coeff_add, coeff_C_mul, coeff_X_pow]
          rcases eq_or_lt_of_le hd with rfl | hgt
          · simp [cTop, f2_add_self]
          · have hd_ge_m : m ≤ d := by omega
            have hrN_d : rN.coeff d = 0 :=
              coeff_eq_zero_of_degree_lt
                (lt_of_lt_of_le (mem_polySpace_iff.mp hrN_mem) (by exact_mod_cast hd_ge_m))
            simp [Nat.ne_of_gt hgt, hrN_d]
      have hXrLow_mem : X * rLow ∈ polySpace m := by
        rw [mem_polySpace_iff]
        by_cases hrz : rLow = 0
        · simp [hrz]
        · rw [degree_mul, degree_X, degree_eq_natDegree hrz]
          rw [degree_eq_natDegree hrz] at hrLow_lt
          have hlt_nat : rLow.natDegree < m - 1 := WithBot.coe_lt_coe.mp hrLow_lt
          exact_mod_cast (by omega : 1 + rLow.natDegree < m)
      have hCux_mem : C cTop * ux ∈ polySpace m := by
        rcases f2_eq_zero_or_one cTop with hc0 | hc1
        · simp [hc0, zero_mem_polySpace]
        · simpa [hc1] using hux
      let rNext := C cTop * ux + X * rLow
      have hrNext_mem : rNext ∈ polySpace x.natDegree :=
        hx_deg.symm ▸ add_mem_polySpace hCux_mem hXrLow_mem
      have hrN_split : rN = rLow + C cTop * X ^ (m - 1) := by
        dsimp [rLow]; rw [poly_add_cancel_right]
      have hXm : X * X ^ (m - 1) = (X ^ m : F2Poly) := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hXrN_eq : X * rN = rNext + x * C cTop := by
        dsimp [rNext]
        rw [← hx_eq, hrN_split]
        calc X * (rLow + C cTop * X ^ (m - 1))
            = X * rLow + C cTop * (X * X ^ (m - 1)) := by ring
          _ = X * rLow + C cTop * X ^ m := by rw [hXm]
          _ = X * rLow + C cTop * X ^ m + (C cTop * ux + C cTop * ux) := by
                rw [poly_add_self, add_zero]
          _ = (C cTop * ux + X * rLow) + (X ^ m + ux) * C cTop := by ring
      -- Also `X^(N+1) * f` differs from `X * rN` by a multiple of `x`:
      have hXNf_div := Polynomial.modByMonic_add_div (X ^ N * f) x
      change rN + x * ((X ^ N * f) /ₘ x) = X ^ N * f at hXNf_div
      have hdiv_unique : (X ^ (N + 1) * f) %ₘ x = rNext := by
        refine (Polynomial.div_modByMonic_unique
          (X * ((X ^ N * f) /ₘ x) + C cTop) rNext hx_mon ⟨?_, ?_⟩).2
        · calc rNext + x * (X * ((X ^ N * f) /ₘ x) + C cTop)
              = (rNext + x * C cTop) + X * (x * ((X ^ N * f) /ₘ x)) := by ring
            _ = X * rN + X * (x * ((X ^ N * f) /ₘ x)) := by rw [← hXrN_eq]
            _ = X * (rN + x * ((X ^ N * f) /ₘ x)) := by ring
            _ = X * (X ^ N * f) := by rw [hXNf_div]
            _ = X ^ (N + 1) * f := by rw [pow_succ']; ring
        · rw [degree_eq_natDegree hx_mon.ne_zero]
          exact mem_polySpace_iff.mp hrNext_mem
      rw [hdiv_unique, hXrN_eq]
      ring
    -- Multiply `ih` by `X` and combine with `hstep_rem`:
    have hX_ih : X ^ (N + 1) * f = X * (X ^ N * f) := by rw [pow_succ']; ring
    have hsum_split :
        (∑ j ∈ Finset.range (N + 1), C (laurentNegCoeff f x (j + 1)) * X ^ (N - j)) =
        X * (∑ j ∈ Finset.range N, C (laurentNegCoeff f x (j + 1)) * X ^ (N - 1 - j)) +
          C cTop := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hcTop_eq, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hexp : N - j = (N - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hsub_simp : N + 1 - 1 = N := rfl
    rw [hsub_simp, hsum_split]
    calc X ^ (N + 1) * f = X * (X ^ N * f) := hX_ih
      _ = X * ((f /ₘ x) * X ^ N * x +
          (∑ j ∈ Finset.range N, C (laurentNegCoeff f x (j + 1)) * X ^ (N - 1 - j)) * x + rN) := by
          rw [ih]
      _ = (f /ₘ x) * (X * X ^ N) * x +
            X * (∑ j ∈ Finset.range N, C (laurentNegCoeff f x (j + 1)) * X ^ (N - 1 - j)) * x +
            X * rN := by ring
      _ = (f /ₘ x) * X ^ (N + 1) * x +
            X * (∑ j ∈ Finset.range N, C (laurentNegCoeff f x (j + 1)) * X ^ (N - 1 - j)) * x +
            (C cTop * x + (X ^ (N + 1) * f) %ₘ x) := by
            rw [← pow_succ', hstep_rem]
      _ = (f /ₘ x) * X ^ (N + 1) * x +
            (X * (∑ j ∈ Finset.range N, C (laurentNegCoeff f x (j + 1)) * X ^ (N - 1 - j)) +
              C cTop) * x +
            (X ^ (N + 1) * f) %ₘ x := by ring

/-- The `k × k` symmetric `𝔽₂`-Hankel matrix `𝐇_k(x) = [h_{i + j + 1}(x)]_{0 ≤ i, j < k}`. -/
noncomputable def hankelMatrix (M x : F2Poly) (k : ℕ) : Matrix (Fin k) (Fin k) F2 :=
  fun i j => laurentNegCoeff M x (i.val + j.val + 1)

/-- The column vector `𝐛_a(x) = (b₁(x; a), ..., b_m(x; a))^T ∈ 𝔽₂^m`. -/
noncomputable def laurentVec (a x : F2Poly) (m : ℕ) : Fin m → F2 :=
  fun i => laurentNegCoeff a x (i.val + 1)

theorem hankelMatrix_isSymm (M x : F2Poly) (k : ℕ) : (hankelMatrix M x k).IsSymm := by
  ext i j
  simp [hankelMatrix, Nat.add_comm]

/-! ## Bézout–Hankel Linear System Equivalence and Padé Vanishing Criterion -/

/-- Bijection from `𝔽₂^d` (`Fin d → F2`) onto `𝒫_{< d}` sending `𝛅` to `∑_{j < d} κ_j T^j`. -/
noncomputable def vecToPoly {d : ℕ} (κ : Fin d → F2) : F2Poly :=
  ∑ j : Fin d, C (κ j) * X ^ j.val

private theorem poly_sum_coeff {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (n : ℕ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a S hna ih
    rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]

theorem vecToPoly_mem_polySpace {d : ℕ} (κ : Fin d → F2) :
    vecToPoly κ ∈ polySpace d := by
  rw [mem_polySpace_iff]
  by_cases h0 : vecToPoly κ = 0
  · rw [h0]; exact WithBot.bot_lt_coe d
  · refine (degree_lt_iff_coeff_zero (vecToPoly κ) d).mpr ?_
    intro n hn
    rw [vecToPoly, poly_sum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    have hne : n ≠ j.val := Nat.ne_of_gt (lt_of_lt_of_le j.isLt hn)
    simp [hne]

theorem coeff_vecToPoly {d : ℕ} (κ : Fin d → F2) (j : Fin d) :
    (vecToPoly κ).coeff j.val = κ j := by
  rw [vecToPoly, poly_sum_coeff, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow]
    have hne : j.val ≠ b.val := fun h => hb (Fin.ext h.symm)
    simp [hne]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

theorem vecToPoly_of_mem_polySpace {d : ℕ} {u : F2Poly} (hu : u ∈ polySpace d) :
    vecToPoly (fun j : Fin d => u.coeff j.val) = u := by
  ext n
  by_cases hn : n < d
  · exact coeff_vecToPoly (fun j : Fin d => u.coeff j.val) ⟨n, hn⟩
  · have hge : d ≤ n := le_of_not_gt hn
    have h1 : (vecToPoly (fun j : Fin d => u.coeff j.val)).coeff n = 0 :=
      coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (mem_polySpace_iff.mp (vecToPoly_mem_polySpace _))
          (by exact_mod_cast hge))
    have h2 : u.coeff n = 0 :=
      coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le (mem_polySpace_iff.mp hu) (by exact_mod_cast hge))
    rw [h1, h2]

theorem vecToPoly_eq_zero_iff {d : ℕ} (κ : Fin d → F2) :
    vecToPoly κ = 0 ↔ κ = 0 := by
  constructor
  · intro h
    funext j
    have hc := coeff_vecToPoly κ j
    rw [h, coeff_zero] at hc
    exact hc.symm
  · rintro rfl
    simp [vecToPoly]

private theorem resInf_C_mul (c : F2) (g x : F2Poly) :
    resInf (C c * g) x = c * resInf g x := by
  rcases f2_eq_zero_or_one c with rfl | rfl
  · simp [resInf]
  · simp

private theorem resInf_finset_sum {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (x : F2Poly) :
    resInf (∑ i ∈ S, f i) x = ∑ i ∈ S, resInf (f i) x := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [resInf]
  · intro a S hna ih
    rw [Finset.sum_insert hna, Finset.sum_insert hna, resInf_add, ih]

/-- For `d ≤ m`, `(𝐇_d(x) *ᵥ 𝛅)_i = Res_∞(T^i · k_𝛅 · M / x)` for all `i : Fin d`. -/
theorem hankelMatrix_mulVec_apply {d : ℕ} (M x : F2Poly) (κ : Fin d → F2) (i : Fin d) :
    (hankelMatrix M x d *ᵥ κ) i = resInf (X ^ i.val * vecToPoly κ * M) x := by
  simp only [mulVec, dotProduct, hankelMatrix, laurentNegCoeff_succ, vecToPoly]
  rw [Finset.mul_sum, Finset.sum_mul, resInf_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have halg : X ^ i.val * (C (κ j) * X ^ j.val) * M = C (κ j) * (X ^ (i.val + j.val) * M) := by
    rw [pow_add]; ring
  rw [halg, resInf_C_mul, mul_comm]

/-- **Padé–Laurent Coefficient Vanishing Lemma:**
For `x ∈ ℳ_m` (`m ≥ 1`), `1 ≤ d ≤ m`, and any `g ∈ 𝔽₂[T]`,
`(∀ i < d, Res_∞(T^i g / x) = 0) ↔ (g %ₘ x) ∈ 𝒫_{< m - d}`.
In particular, at `d = m`, `(∀ i < m, Res_∞(T^i g / x) = 0) ↔ x ∣ g`. -/
theorem shifted_resInf_eq_zero_iff_mod_mem_polySpace {m d : ℕ} {x : F2Poly}
    (hm : 1 ≤ m) (hx : x ∈ monicShell m) (hd_le : d ≤ m) (g : F2Poly) :
    (∀ i : Fin d, resInf (X ^ i.val * g) x = 0) ↔ (g %ₘ x) ∈ polySpace (m - d) := by
  obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
  have hx1 : 1 ≤ x.natDegree := hx_deg ▸ hm
  let r := g %ₘ x
  have hr_mem : r ∈ polySpace m := hx_deg ▸ modByMonic_mem_polySpace hx1 g
  -- Note `resInf (X^k * g) x = resInf (X^k * r) x`:
  have hres_r : ∀ k : ℕ, resInf (X ^ k * g) x = resInf (X ^ k * r) x := by
    intro k
    apply resInf_congr
    have hq := Polynomial.modByMonic_add_div g x
    use X ^ k * (g /ₘ x)
    calc X ^ k * g + X ^ k * r
        = X ^ k * ((r + x * (g /ₘ x)) + r) := by dsimp [r]; nth_rw 1 [← hq]; ring
      _ = X ^ k * (x * (g /ₘ x) + (r + r)) := by ring
      _ = x * (X ^ k * (g /ₘ x)) := by rw [poly_add_self, add_zero]; ring
  constructor
  · intro hall
    -- Prove by induction on `t ≤ d` that `r ∈ polySpace (m - t)`:
    suffices hind : ∀ t : ℕ, t ≤ d → r ∈ polySpace (m - t) from hind d le_rfl
    intro t
    induction t with
    | zero => intro _; simpa using hr_mem
    | succ t ih =>
      intro ht_le
      have hr_t : r ∈ polySpace (m - t) := ih (by omega)
      -- Then `X^t * r ∈ polySpace m`:
      have hXtr_mem : X ^ t * r ∈ polySpace x.natDegree := by
        rw [hx_deg, mem_polySpace_iff]
        by_cases hrz : r = 0
        · simp [hrz]
        · rw [degree_mul, degree_X_pow, degree_eq_natDegree hrz]
          have hlt := natDegree_lt_of_mem_polySpace (by omega) hr_t
          exact_mod_cast (by omega : t + r.natDegree < m)
      have hzero_t : resInf (X ^ t * r) x = 0 := by
        rw [← hres_r t]
        exact hall ⟨t, ht_le⟩
      rw [resInf, modByMonic_eq_self_of_mem_polySpace hx1 hXtr_mem, hx_deg] at hzero_t
      have hshift : m - 1 = (m - 1 - t) + t := by omega
      rw [hshift, coeff_X_pow_mul] at hzero_t
      -- Now all coefficients `≥ m - (t + 1)` of `r` vanish!
      rw [mem_polySpace_iff]
      by_cases hrz : r = 0
      · rw [hrz]; exact WithBot.bot_lt_coe _
      · refine (degree_lt_iff_coeff_zero r (m - (t + 1))).mpr ?_
        intro n hn
        have hsub_eq : m - (t + 1) = m - 1 - t := by omega
        rw [hsub_eq] at hn
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact hzero_t
        · have hge_mt : m - t ≤ n := by omega
          exact coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le (mem_polySpace_iff.mp hr_t) (by exact_mod_cast hge_mt))
  · intro hr_md i
    rw [hres_r i.val]
    apply resInf_of_degree_lt_pred hx1
    rw [hx_deg]
    by_cases hrz : r = 0
    · simp [hrz]
    · rw [degree_mul, degree_X_pow, degree_eq_natDegree hrz]
      by_cases hmd : m - d = 0
      · have h0 : r.degree < ((0 : ℕ) : WithBot ℕ) := by
          rw [← hmd]
          exact mem_polySpace_iff.mp hr_md
        rw [degree_eq_natDegree hrz] at h0
        exact False.elim (Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp h0))
      · have hlt : r.natDegree < m - d :=
          natDegree_lt_of_mem_polySpace (Nat.pos_of_ne_zero hmd) hr_md
        have hi_lt : i.val < d := i.isLt
        exact_mod_cast (by omega : i.val + r.natDegree < m - 1)

/-! ## Finite-Dimensional `𝔽₂` Matrix Nonsingularity Helper -/

/-- Over `𝔽₂`, an `n × n` matrix `A` has `A.det = 0` iff `∃ v ≠ 0, A *ᵥ v = 0`. -/
theorem f2_matrix_det_eq_zero_iff_exists_ker {n : ℕ} (A : Matrix (Fin n) (Fin n) F2) :
    A.det = 0 ↔ ∃ v : Fin n → F2, v ≠ 0 ∧ A *ᵥ v = 0 := by
  constructor
  · intro hdet
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun v : Fin n → F2 => A *ᵥ v) := by
      intro v₁ v₂ heq
      dsimp only at heq
      have hsub : A *ᵥ (v₁ - v₂) = 0 := by
        rw [Matrix.mulVec_sub, heq, sub_self]
      by_contra hne
      exact hno (v₁ - v₂) (sub_ne_zero.mpr hne) hsub
    have hsurj : Function.Surjective (fun v : Fin n → F2 => A *ᵥ v) :=
      Finite.surjective_of_injective hinj
    -- Build right inverse `B` column-by-column:
    choose colFn hcolFn using fun j : Fin n => hsurj (fun i : Fin n => if i = j then 1 else 0)
    let B : Matrix (Fin n) (Fin n) F2 := fun i j => colFn j i
    have hAB : A * B = 1 := by
      ext i j
      have hj : (A *ᵥ colFn j) i = (if i = j then (1 : F2) else 0) :=
        congrFun (hcolFn j) i
      have hlhs : (A * B) i j = (A *ᵥ colFn j) i := rfl
      rw [hlhs, hj, Matrix.one_apply]
    have hdet_mul := congrArg Matrix.det hAB
    rw [Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at hdet_mul
    exact zero_ne_one hdet_mul
  · rintro ⟨v, hv_ne, hv_ker⟩
    have hex_i : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv_ne
    rcases hex_i with ⟨i, hvi⟩
    have hadj : (A.adjugate * A) *ᵥ v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv_ker, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_right hvi

/-! ## Proofs of Theorem 1.5(i) and Theorem 1.5(ii) -/

open Classical in
/-- **Theorem 1.5(i) (`thm:hankel` part (i)): Coprimality equals the `m × m` `𝔽₂`-Hankel
determinant.**
For `m ≥ 1`, `M ∈ ℳ_{2m}`, and `x ∈ ℳ_m`,
`det_{𝔽₂} 𝐇_m(x) = 1` if `gcd(x, M) = 1`, and `0` otherwise. -/
theorem thm_1_5_i_hankel_coprime {m : ℕ} {M x : F2Poly}
    (hm : 1 ≤ m) (_hM : M ∈ monicShell (2 * m)) (hx : x ∈ monicShell m) :
    (hankelMatrix M x m).det = if IsCoprime x M then 1 else 0 := by
  obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
  split_ifs with hcop
  · rw [← f2_ne_zero_iff_eq_one]
    intro hdet0
    rcases (f2_matrix_det_eq_zero_iff_exists_ker (hankelMatrix M x m)).mp hdet0 with
      ⟨κ, hκ_ne, hκ_ker⟩
    have hall : ∀ i : Fin m, resInf (X ^ i.val * (vecToPoly κ * M)) x = 0 := by
      intro i
      have hi := congrFun hκ_ker i
      rw [hankelMatrix_mulVec_apply] at hi
      simpa [mul_assoc] using hi
    have hmod_mem :=
      (shifted_resInf_eq_zero_iff_mod_mem_polySpace hm hx le_rfl (vecToPoly κ * M)).mp hall
    rw [Nat.sub_self, polySpace, Finset.mem_singleton] at hmod_mem
    have hdvd : x ∣ vecToPoly κ * M := (dvd_iff_modByMonic_eq_zero hx_mon.ne_zero).mpr hmod_mem
    have hdvd_k : x ∣ vecToPoly κ := hcop.dvd_of_dvd_mul_right hdvd
    have hk_mem : vecToPoly κ ∈ polySpace x.natDegree := hx_deg.symm ▸ vecToPoly_mem_polySpace κ
    have hk_zero : vecToPoly κ = 0 := by
      have h0 := (dvd_iff_modByMonic_eq_zero hx_mon.ne_zero).mp hdvd_k
      rwa [modByMonic_eq_self_of_mem_polySpace (hx_deg ▸ hm) hk_mem] at h0
    exact hκ_ne ((vecToPoly_eq_zero_iff κ).mp hk_zero)
  · apply (f2_matrix_det_eq_zero_iff_exists_ker (hankelMatrix M x m)).mpr
    -- `g = gcd x M` is a non-unit divisor of `x`, so `k := x /ₘ g ∈ 𝒫_{< m} \ {0}` has `x ∣ k M`:
    let g := EuclideanDomain.gcd x M
    have hg0 : g ≠ 0 := by
      intro hz
      exact hx_mon.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
    have hg_not_unit : ¬ IsUnit g := by
      intro hu
      have hg1 : g = 1 := (isUnit_iff_eq_one g).mp hu
      have hab : g = x * EuclideanDomain.gcdA x M + M * EuclideanDomain.gcdB x M :=
        EuclideanDomain.gcd_eq_gcd_ab x M
      rw [hg1] at hab
      exact hcop ⟨EuclideanDomain.gcdA x M, EuclideanDomain.gcdB x M, by linear_combination -hab⟩
    have hg_deg_pos : 1 ≤ g.natDegree := by
      by_contra hle
      have hd0 : g.natDegree = 0 := by omega
      have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero (monic_of_ne_zero hg0) hd0
      exact hg_not_unit (hg1 ▸ isUnit_one)
    have hgx : g ∣ x := EuclideanDomain.gcd_dvd_left x M
    have hgM : g ∣ M := EuclideanDomain.gcd_dvd_right x M
    let kPoly := x /ₘ g
    have hgk_eq : g * kPoly = x := by
      have hmod : x %ₘ g = 0 := (dvd_iff_modByMonic_eq_zero hg0).mp hgx
      have hq := Polynomial.modByMonic_add_div x g
      rwa [hmod, zero_add] at hq
    have hk_nz : kPoly ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hgk_eq; exact hx_mon.ne_zero hgk_eq.symm
    have hk_deg : kPoly.natDegree < m := by
      have h := congrArg Polynomial.natDegree hgk_eq
      rw [natDegree_mul hg0 hk_nz, hx_deg] at h
      omega
    have hk_mem : kPoly ∈ polySpace m := by
      rw [mem_polySpace_iff, degree_eq_natDegree hk_nz]
      exact_mod_cast hk_deg
    let κ : Fin m → F2 := fun j => kPoly.coeff j.val
    have hvec_eq : vecToPoly κ = kPoly := vecToPoly_of_mem_polySpace hk_mem
    refine ⟨κ, ?_, ?_⟩
    · intro hκ0
      apply hk_nz
      rw [← hvec_eq]
      exact (vecToPoly_eq_zero_iff κ).mpr hκ0
    · funext i
      rw [Pi.zero_apply, hankelMatrix_mulVec_apply, hvec_eq]
      rcases hgM with ⟨qM, hqM⟩
      have hdvd_x : x ∣ X ^ i.val * kPoly * M := by
        use X ^ i.val * qM
        calc X ^ i.val * kPoly * M = X ^ i.val * kPoly * (g * qM) := by rw [hqM]
          _ = (g * kPoly) * (X ^ i.val * qM) := by ring
          _ = x * (X ^ i.val * qM) := by rw [hgk_eq]
      exact resInf_eq_zero_of_dvd hdvd_x

/-- **Theorem 1.5(ii) (`thm:hankel` part (ii)): Cramer's rule Hankel determinant formula for the
Kloosterman phase `Res_∞(a x̄_M / M)`.**
Whenever `m ≥ 1`, `M ∈ ℳ_{2m}`, `a ∈ 𝒫_{< 2m}` with `gcd(a, M) = 1`, and `x ∈ ℳ_m` with
`gcd(x, M) = 1`, replacing the last column of `𝐇_m(x)` by `𝐛_a(x)` gives
`Res_∞(a x̄_M / M) = det_{𝔽₂}((𝐇_m(x)).updateCol ⟨m - 1, _⟩ (𝐛_a(x)))`. -/
theorem thm_1_5_ii_hankel_cramer_residue {m : ℕ} {M a x : F2Poly}
    (hm : 1 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m))
    (hx : x ∈ monicShell m) (hcop : IsCoprime x M) :
    resInf (a * modInv x M) M =
      ((hankelMatrix M x m).updateCol ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
        (laurentVec a x m)).det := by
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
  have hM1 : 1 ≤ M.natDegree := by omega
  let y := (a * modInv x M) %ₘ M
  have hy_mem : y ∈ polySpace (2 * m) := hM_deg ▸ modByMonic_mem_polySpace hM1 _
  -- Show `M ∣ x * y + a`:
  have hdvd_xya : M ∣ x * y + a := by
    have hdiv_y : M ∣ y + a * modInv x M := by
      use (a * modInv x M) /ₘ M
      have hq := Polynomial.modByMonic_add_div (a * modInv x M) M
      calc y + a * modInv x M = y + (y + M * ((a * modInv x M) /ₘ M)) := by
            dsimp [y]; nth_rw 2 [← hq]
        _ = M * ((a * modInv x M) /ₘ M) := poly_add_cancel_left _ _
    have hinv := dvd_mul_modInv_add_one hM1 hcop
    have halg : x * y + a = x * (y + a * modInv x M) + a * (x * modInv x M + 1) := by
      calc x * y + a = x * y + a + (a * x * modInv x M + a * x * modInv x M) := by
            rw [poly_add_self, add_zero]
        _ = x * (y + a * modInv x M) + a * (x * modInv x M + 1) := by ring
    rw [halg]
    exact dvd_add (dvd_mul_of_dvd_right hdiv_y x) (dvd_mul_of_dvd_right hinv a)
  rcases hdvd_xya with ⟨kPoly, hk_eq⟩
  -- Bézout identity `x * y + kPoly * M = a`:
  have hbezout : x * y + kPoly * M = a := by
    calc x * y + kPoly * M = x * y + (x * y + a) := by rw [mul_comm kPoly M, ← hk_eq]
      _ = a := poly_add_cancel_left _ _
  -- Show `kPoly ∈ polySpace m`:
  have hk_mem : kPoly ∈ polySpace m := by
    by_cases hkz : kPoly = 0
    · subst hkz; exact zero_mem_polySpace m
    · have hkM_eq : kPoly * M = x * y + a := (mul_comm kPoly M).trans hk_eq.symm
      have hxy_mem : x * y ∈ polySpace (3 * m) := by
        rw [mem_polySpace_iff]
        by_cases hyz : y = 0
        · rw [hyz, mul_zero, degree_zero]
          exact WithBot.bot_lt_coe (3 * m)
        · rw [degree_mul, degree_eq_natDegree hx_mon.ne_zero, hx_deg, degree_eq_natDegree hyz]
          have hylt := natDegree_lt_of_mem_polySpace (by omega) hy_mem
          exact_mod_cast (by omega : m + y.natDegree < 3 * m)
      have ha_3m : a ∈ polySpace (3 * m) := by
        rw [mem_polySpace_iff]
        exact lt_trans (mem_polySpace_iff.mp ha_mem) (by exact_mod_cast (by omega : 2 * m < 3 * m))
      have hkM_mem : kPoly * M ∈ polySpace (3 * m) :=
        hkM_eq.symm ▸ add_mem_polySpace hxy_mem ha_3m
      have hkM_deg := natDegree_lt_of_mem_polySpace (by omega) hkM_mem
      rw [natDegree_mul hkz hM_mon.ne_zero, hM_deg] at hkM_deg
      rw [mem_polySpace_iff, degree_eq_natDegree hkz]
      exact_mod_cast (by omega : kPoly.natDegree < m)
  let κ : Fin m → F2 := fun j => kPoly.coeff j.val
  have hvec_eq : vecToPoly κ = kPoly := vecToPoly_of_mem_polySpace hk_mem
  -- Show `𝐇_m(x) *ᵥ 𝛅 = 𝐛_a(x)`:
  have hsys : hankelMatrix M x m *ᵥ κ = laurentVec a x m := by
    funext i
    rw [hankelMatrix_mulVec_apply, hvec_eq, laurentVec, laurentNegCoeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    apply resInf_congr
    use X ^ i.val * y
    calc X ^ i.val * kPoly * M + X ^ i.val * a
        = X ^ i.val * (kPoly * M + (x * y + kPoly * M)) := by rw [← hbezout]; ring
      _ = X ^ i.val * ((kPoly * M + kPoly * M) + x * y) := by ring
      _ = x * (X ^ i.val * y) := by rw [poly_add_self, zero_add]; ring
  -- Compare `[T^{3m - 1}]` on both sides of `x * y + kPoly * M = a`:
  have htop_prod : ∀ (A B : F2Poly) (dA dB : ℕ),
      1 ≤ dA → 1 ≤ dB → A ∈ monicShell dA → B ∈ polySpace dB →
      (A * B).coeff (dB + dA - 1) = B.coeff (dB - 1) := by
    intro A B dA dB hdA hdB hAshell hBmem
    rcases Finset.mem_image.mp hAshell with ⟨rA, hrA, hArfl⟩
    rw [← hArfl, add_mul, coeff_add]
    have hrB_zero : (rA * B).coeff (dB + dA - 1) = 0 := by
      by_cases hr0 : rA = 0
      · simp [hr0]
      by_cases hB0 : B = 0
      · simp [hB0]
      apply coeff_eq_zero_of_natDegree_lt
      have hrd := natDegree_lt_of_mem_polySpace hdA hrA
      have hBd := natDegree_lt_of_mem_polySpace hdB hBmem
      have hmuld := natDegree_mul hr0 hB0
      omega
    have hshift : dB + dA - 1 = (dB - 1) + dA := by omega
    rw [hrB_zero, add_zero, hshift, coeff_X_pow_mul]
  have hc_a : a.coeff (3 * m - 1) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le (mem_polySpace_iff.mp ha_mem)
      (by exact_mod_cast (by omega : 2 * m ≤ 3 * m - 1))
  have hc_xy : (x * y).coeff (3 * m - 1) = resInf (a * modInv x M) M := by
    have h := htop_prod x y m (2 * m) hm (by omega) hx hy_mem
    have hidx : 2 * m + m - 1 = 3 * m - 1 := by omega
    rw [hidx] at h
    rw [h]
    simp [resInf, y, hM_deg]
  have hc_kM : (kPoly * M).coeff (3 * m - 1) = kPoly.coeff (m - 1) := by
    rw [mul_comm]
    have h := htop_prod M kPoly (2 * m) m (by omega) hm hM hk_mem
    have hidx : m + 2 * m - 1 = 3 * m - 1 := by omega
    rwa [hidx] at h
  have hc_bez := congrArg (fun p => p.coeff (3 * m - 1)) hbezout
  rw [coeff_add, hc_xy, hc_kM, hc_a] at hc_bez
  have hres_eq_κ : resInf (a * modInv x M) M = κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
    dsimp [κ]
    have hsub : resInf (a * modInv x M) M - kPoly.coeff (m - 1) = 0 := by
      rw [f2_sub_eq_add]
      exact hc_bez
    exact sub_eq_zero.mp hsub
  -- Apply Cramer's rule with `det 𝐇_m(x) = 1`:
  let iLast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hdet1 : (hankelMatrix M x m).det = 1 := by
    rw [thm_1_5_i_hankel_coprime hm hM hx]
    simp [hcop]
  have hcramer : (hankelMatrix M x m).cramer (laurentVec a x m) iLast = κ iLast := by
    rw [← hsys, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, hdet1, one_smul, Matrix.one_mulVec]
  rw [hres_eq_κ, ← hcramer, Matrix.cramer_apply]

/-! ## Euclidean Continued Fraction Partial Quotients and Theorem 1.5(iii) -/

/-- Simple polynomial Euclidean continued-fraction partial quotients `[a₁, a₂, ..., a_s]`
of the proper fraction `r₀ / x` (`0 < deg r₀ < deg x` or `r₀ = 1`). -/
noncomputable def polyCFQuotients (r₀ x : F2Poly) : List F2Poly :=
  if r₀ = 0 then []
  else (x /ₘ r₀) :: polyCFQuotients (x %ₘ r₀) r₀
termination_by if r₀ = 0 then 0 else r₀.natDegree + 1
decreasing_by
  rename_i hr0
  simp only [hr0, ↓reduceIte]
  by_cases hrem : x %ₘ r₀ = 0
  · simp [hrem]
  · simp only [hrem, ↓reduceIte]
    have hlt := Polynomial.degree_modByMonic_lt x (monic_of_ne_zero hr0)
    rw [degree_eq_natDegree hrem, degree_eq_natDegree hr0] at hlt
    have hnat : (x %ₘ r₀).natDegree < r₀.natDegree := WithBot.coe_lt_coe.mp hlt
    omega

/-- Degree `deg a_s` of the final continued-fraction partial quotient of `(M mod x) / x`. -/
noncomputable def finalCFPartialQuotientDeg (M x : F2Poly) : ℕ :=
  ((polyCFQuotients (M %ₘ x) x).getLastD 0).natDegree

/-- Exact convergent-denominator degree law: for any `x ∈ ℳ_m` (`m ≥ 1`) and `r₀ ∈ 𝒫_{< m}`
with `gcd(r₀, x) = 1`, the modular inverse `r̄₀_x ∈ 𝒫_{< m}` has exact degree
`deg(r̄₀_x) = m - deg a_s(r₀ / x)` (and `1 ≤ deg a_s(r₀ / x) ≤ m`). -/
theorem natDegree_modInv_eq_sub_finalCFDeg {m : ℕ} {r₀ x : F2Poly}
    (hm : 1 ≤ m) (hx : x ∈ monicShell m) (hr₀_mem : r₀ ∈ polySpace m) (hcop : IsCoprime r₀ x) :
    let dLast := ((polyCFQuotients r₀ x).getLastD 0).natDegree
    polyCFQuotients r₀ x ≠ [] ∧
    1 ≤ dLast ∧ dLast ≤ m ∧
    (modInv r₀ x).natDegree = m - dLast := by
  induction m using Nat.strong_induction_on generalizing r₀ x with
  | ind m ih =>
    obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
    have hx1 : 1 ≤ x.natDegree := hx_deg ▸ hm
    have hr₀_nz : r₀ ≠ 0 := by
      rintro rfl
      rcases hcop with ⟨u, v, huv⟩
      rw [mul_zero, zero_add] at huv
      have hux : IsUnit x := ⟨⟨x, v, by rw [mul_comm, huv], huv⟩, rfl⟩
      have hx_eq1 := (isUnit_iff_eq_one x).mp hux
      rw [hx_eq1, natDegree_one] at hx_deg
      omega
    have hr₀_mon : r₀.Monic := monic_of_ne_zero hr₀_nz
    have hr₀_deg_lt : r₀.natDegree < m := natDegree_lt_of_mem_polySpace hm hr₀_mem
    by_cases hr₀_deg0 : r₀.natDegree = 0
    · -- Base case `r₀ = 1`: `x %ₘ 1 = 0`, `polyCFQuotients 1 x = [x]`, `modInv 1 x = 1`:
      have hr₀_eq1 : r₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr₀_mon hr₀_deg0
      subst hr₀_eq1
      have hcf : polyCFQuotients 1 x = [x] := by
        rw [polyCFQuotients]
        simp only [one_ne_zero, ↓reduceIte, Polynomial.divByMonic_one, Polynomial.modByMonic_one]
        rw [polyCFQuotients]
        simp
      have h1_mem : (1 : F2Poly) ∈ polySpace x.natDegree := by
        rw [mem_polySpace_iff, degree_one]
        exact_mod_cast hx1
      have hinv1 : modInv 1 x = 1 :=
        (modInv_unique hx1 hcop h1_mem (by simp [poly_add_self])).symm
      have hlast_1 : ([x] : List F2Poly).getLastD 0 = x := rfl
      dsimp only
      rw [hcf, hlast_1, hx_deg, hinv1, natDegree_one, Nat.sub_self]
      exact ⟨List.cons_ne_nil _ _, hm, le_rfl, rfl⟩
    · -- Inductive Euclidean step `x = a₁ * r₀ + r₁` with `1 ≤ deg r₀ < m`:
      let m' := r₀.natDegree
      have hm'1 : 1 ≤ m' := Nat.pos_of_ne_zero hr₀_deg0
      have hm'_lt : m' < m := hr₀_deg_lt
      have hr₀_shell : r₀ ∈ monicShell m' := mem_monicShell_iff.mpr ⟨hr₀_mon, rfl⟩
      let a₁ := x /ₘ r₀
      let r₁ := x %ₘ r₀
      have hr₁_mem : r₁ ∈ polySpace m' := modByMonic_mem_polySpace hm'1 x
      have hx_div : r₁ + r₀ * a₁ = x := Polynomial.modByMonic_add_div x r₀
      have hcop' : IsCoprime r₁ r₀ := by
        rcases hcop with ⟨u, v, huv⟩
        refine ⟨v, u + v * a₁, ?_⟩
        calc v * r₁ + (u + v * a₁) * r₀
            = u * r₀ + v * (r₁ + r₀ * a₁) := by ring
          _ = u * r₀ + v * x := by rw [hx_div]
          _ = 1 := huv
      obtain ⟨hcf_ne, hd_pos, hd_le_m', hinv_deg'⟩ :=
        ih m' hm'_lt hm'1 hr₀_shell hr₁_mem hcop'
      have hcf_step : polyCFQuotients r₀ x = a₁ :: polyCFQuotients r₁ r₀ := by
        rw [polyCFQuotients]
        simp [hr₀_nz, a₁, r₁]
      have hlast_eq : (polyCFQuotients r₀ x).getLastD 0 = (polyCFQuotients r₁ r₀).getLastD 0 := by
        rw [hcf_step]
        cases hlist : polyCFQuotients r₁ r₀ with
        | nil => exact False.elim (hcf_ne hlist)
        | cons b bs => simp [List.getLastD]
      let dLast := ((polyCFQuotients r₁ r₀).getLastD 0).natDegree
      -- Lift `u' = modInv r₁ r₀` to `u = a₁ * u' + v'` where `r₁ * u' + 1 = r₀ * v'`:
      let u' := modInv r₁ r₀
      have hu'_mem : u' ∈ polySpace m' := modInv_mem_polySpace hm'1 hcop'
      rcases dvd_mul_modInv_add_one hm'1 hcop' with ⟨v', hv'_eq⟩
      change r₁ * u' + 1 = r₀ * v' at hv'_eq
      have ha₁_deg : a₁.natDegree = m - m' := by
        dsimp [a₁, m']
        rw [Polynomial.natDegree_divByMonic x hr₀_mon, hx_deg]
      have ha₁_nz : a₁ ≠ 0 := by intro hz; simp [hz] at ha₁_deg; omega
      have hu'_nz : u' ≠ 0 := modInv_ne_zero hm'1 hcop'
      -- Bound `v'.degree < (a₁ * u').degree`:
      have hv'_lt_a₁u' : v'.degree < (a₁ * u').degree := by
        have ha₁u'_nz : a₁ * u' ≠ 0 := mul_ne_zero ha₁_nz hu'_nz
        rw [degree_eq_natDegree ha₁u'_nz, natDegree_mul ha₁_nz hu'_nz, ha₁_deg, hinv_deg']
        by_cases hv'0 : v' = 0
        · simp [hv'0]
        · rw [degree_eq_natDegree hv'0]
          have hr₁_nz : r₁ ≠ 0 := by
            intro hz
            rw [hz] at hcop'
            rcases hcop' with ⟨p, q, hpq⟩
            rw [mul_zero, zero_add] at hpq
            have hur₀ : IsUnit r₀ := ⟨⟨r₀, q, by rw [mul_comm, hpq], hpq⟩, rfl⟩
            have hr₀1 := (isUnit_iff_eq_one r₀).mp hur₀
            rw [hr₀1, natDegree_one] at hr₀_deg0
            exact hr₀_deg0 rfl
          have hr₁_deg : r₁.natDegree < m' := natDegree_lt_of_mem_polySpace hm'1 hr₁_mem
          have hru_deg : (r₁ * u' + 1).natDegree ≤ r₁.natDegree + (m' - dLast) := by
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
            rw [natDegree_mul hr₁_nz hu'_nz, hinv_deg']
          have hrv_deg : m' + v'.natDegree = (r₁ * u' + 1).natDegree := by
            have h := congrArg Polynomial.natDegree hv'_eq
            rw [natDegree_mul hr₀_mon.ne_zero hv'0] at h
            exact h.symm
          exact_mod_cast (by omega : v'.natDegree < m - m' + (m' - dLast))
      let u := a₁ * u' + v'
      have hu_deg : u.natDegree = m - dLast := by
        dsimp [u]
        rw [natDegree_add_eq_left_of_degree_lt hv'_lt_a₁u',
          natDegree_mul ha₁_nz hu'_nz, ha₁_deg, hinv_deg']
        omega
      have hu_nz : u ≠ 0 := by
        intro hz
        have ha₁u'_nz : a₁ * u' ≠ 0 := mul_ne_zero ha₁_nz hu'_nz
        have hdeg_pos : (a₁ * u' + v').degree = (a₁ * u').degree :=
          degree_add_eq_left_of_degree_lt hv'_lt_a₁u'
        dsimp [u] at hz
        rw [hz, degree_zero, degree_eq_natDegree ha₁u'_nz] at hdeg_pos
        exact WithBot.bot_ne_coe hdeg_pos
      have hu_mem : u ∈ polySpace x.natDegree := by
        rw [hx_deg, mem_polySpace_iff, degree_eq_natDegree hu_nz, hu_deg]
        exact_mod_cast (by omega : m - dLast < m)
      have hu_dvd : x ∣ r₀ * u + 1 := by
        use u'
        have hv'_eq2 : r₀ * v' + 1 = r₁ * u' := by
          calc r₀ * v' + 1 = (r₁ * u' + 1) + 1 := by rw [hv'_eq]
            _ = r₁ * u' := poly_add_cancel_right _ 1
        dsimp [u]
        calc r₀ * (a₁ * u' + v') + 1
            = (r₀ * a₁) * u' + (r₀ * v' + 1) := by ring
          _ = (r₀ * a₁) * u' + r₁ * u' := by rw [hv'_eq2]
          _ = (r₁ + r₀ * a₁) * u' := by ring
          _ = x * u' := by rw [hx_div]
      have hu_eq_inv : u = modInv r₀ x := modInv_unique hx1 hcop hu_mem hu_dvd
      dsimp only
      rw [hlast_eq, ← hu_eq_inv]
      refine ⟨?_, hd_pos, by omega, hu_deg⟩
      rw [hcf_step]
      exact List.cons_ne_nil _ _

open Classical in
/-- Pointwise consecutive Hankel minor and continued-fraction identity of **Theorem 1.5(iii)**:
for `m ≥ 2`, `M ∈ ℳ_{2m}`, and `x ∈ ℳ_m` with `gcd(x, M) = 1`,
`Res_∞(x̄_M / M) = det_{𝔽₂} 𝐇_{m - 1}(x) = 1_{deg a_s = 1}`. -/
theorem thm_1_5_iii_pointwise {m : ℕ} {M x : F2Poly}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) (hx : x ∈ monicShell m) (hcop : IsCoprime x M) :
    resInf (modInv x M) M = (hankelMatrix M x (m - 1)).det ∧
    (hankelMatrix M x (m - 1)).det =
      (if finalCFPartialQuotientDeg M x = 1 then 1 else 0) := by
  have hm1 : 1 ≤ m := by omega
  have h1_mem_2m : (1 : F2Poly) ∈ polySpace (2 * m) := by
    rw [mem_polySpace_iff, degree_one]
    exact_mod_cast (by omega : 0 < 2 * m)
  obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx
  have hx1 : 1 ≤ x.natDegree := hx_deg ▸ hm1
  have hcram := thm_1_5_ii_hankel_cramer_residue hm1 hM h1_mem_2m hx hcop
  rw [one_mul] at hcram
  have hb1 : ∀ i : Fin m, laurentVec 1 x m i = if i.val = m - 1 then 1 else 0 := by
    intro i
    simp only [laurentVec, laurentNegCoeff_succ, mul_one, resInf]
    have hXi_mem : (X ^ i.val : F2Poly) ∈ polySpace x.natDegree := by
      rw [hx_deg, mem_polySpace_iff, degree_X_pow]
      exact_mod_cast i.isLt
    rw [modByMonic_eq_self_of_mem_polySpace hx1 hXi_mem, hx_deg, coeff_X_pow]
    by_cases hi : i.val = m - 1
    · simp [hi]
    · have hne : m - 1 ≠ i.val := Ne.symm hi
      simp [hi, hne]
  have hdet_collapse :
      ((hankelMatrix M x m).updateCol ⟨m - 1, Nat.sub_lt hm1 Nat.zero_lt_one⟩
        (laurentVec 1 x m)).det = (hankelMatrix M x (m - 1)).det := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
    let B := (hankelMatrix M x (n + 1)).updateCol (Fin.last n) (laurentVec 1 x (n + 1))
    change B.det = (hankelMatrix M x n).det
    rw [Matrix.det_succ_column B (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hB_last : B (Fin.last n) (Fin.last n) = 1 := by
        simp [B, Matrix.updateCol_self, hb1]
      have hneg1 : (-1 : F2) = 1 := by decide
      have hsubmat : B.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          hankelMatrix M x n := by
        ext i j
        rw [Matrix.submatrix_apply, Fin.succAbove_last]
        dsimp [B]
        rw [Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne]
        rfl
      rw [hB_last, hneg1, one_pow, one_mul, one_mul, hsubmat]
    · intro i _ hi_ne
      have hB_zero : B i (Fin.last n) = 0 := by
        dsimp [B]
        rw [Matrix.updateCol_self, hb1]
        have hval_ne : i.val ≠ n := fun hv => hi_ne (Fin.ext hv)
        simp [hval_ne]
      rw [hB_zero, mul_zero, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hres_eq_hm1 : resInf (modInv x M) M = (hankelMatrix M x (m - 1)).det :=
    hcram.trans hdet_collapse
  let r₀ := M %ₘ x
  have hr₀_mem : r₀ ∈ polySpace m := hx_deg ▸ modByMonic_mem_polySpace hx1 M
  have hcop_r₀ : IsCoprime r₀ x := by
    rcases hcop.symm with ⟨u, v, huv⟩
    have hq := Polynomial.modByMonic_add_div M x
    refine ⟨u, v + u * (M /ₘ x), ?_⟩
    calc u * r₀ + (v + u * (M /ₘ x)) * x
        = u * (r₀ + x * (M /ₘ x)) + v * x := by ring
      _ = u * M + v * x := by dsimp [r₀]; rw [hq]
      _ = 1 := huv
  have hhankel_r₀ : hankelMatrix M x (m - 1) = hankelMatrix r₀ x (m - 1) := by
    ext i j
    simp only [hankelMatrix, laurentNegCoeff_succ]
    apply resInf_congr
    have hq := Polynomial.modByMonic_add_div M x
    use X ^ (i.val + j.val) * (M /ₘ x)
    calc X ^ (i.val + j.val) * M + X ^ (i.val + j.val) * r₀
        = X ^ (i.val + j.val) * ((r₀ + x * (M /ₘ x)) + r₀) := by
            dsimp [r₀]; nth_rw 1 [← hq]; ring
      _ = X ^ (i.val + j.val) * (x * (M /ₘ x) + (r₀ + r₀)) := by ring
      _ = x * (X ^ (i.val + j.val) * (M /ₘ x)) := by rw [poly_add_self, add_zero]; ring
  obtain ⟨_, hd_pos, hd_le, hinv_deg⟩ :=
    natDegree_modInv_eq_sub_finalCFDeg hm1 hx hr₀_mem hcop_r₀
  change 1 ≤ finalCFPartialQuotientDeg M x at hd_pos
  change finalCFPartialQuotientDeg M x ≤ m at hd_le
  change (modInv r₀ x).natDegree = m - finalCFPartialQuotientDeg M x at hinv_deg
  have hdet0_iff : (hankelMatrix r₀ x (m - 1)).det = 0 ↔ modInv r₀ x ∈ polySpace (m - 1) := by
    rw [f2_matrix_det_eq_zero_iff_exists_ker]
    constructor
    · rintro ⟨κ, hκ_ne, hκ_ker⟩
      let u := vecToPoly κ
      have hu_mem : u ∈ polySpace (m - 1) := vecToPoly_mem_polySpace κ
      have hu_nz : u ≠ 0 := fun hz => hκ_ne ((vecToPoly_eq_zero_iff κ).mp hz)
      have hall : ∀ i : Fin (m - 1), resInf (X ^ i.val * (u * r₀)) x = 0 := by
        intro i
        have hi := congrFun hκ_ker i
        rw [hankelMatrix_mulVec_apply] at hi
        simpa [u, mul_assoc] using hi
      have hmod_p1 :=
        (shifted_resInf_eq_zero_iff_mod_mem_polySpace hm1 hx (by omega) (u * r₀)).mp hall
      have hsub1 : m - (m - 1) = 1 := by omega
      rw [hsub1] at hmod_p1
      have hnot0 : (u * r₀) %ₘ x ≠ 0 := by
        intro hz
        have hdvd_ur : x ∣ u * r₀ := (dvd_iff_modByMonic_eq_zero hx_mon.ne_zero).mpr hz
        have hdvd_u : x ∣ u := hcop_r₀.symm.dvd_of_dvd_mul_right hdvd_ur
        have hu_m : u ∈ polySpace x.natDegree := by
          rw [hx_deg, mem_polySpace_iff]
          exact lt_trans (mem_polySpace_iff.mp hu_mem) (by exact_mod_cast (by omega : m - 1 < m))
        have hu0 := (dvd_iff_modByMonic_eq_zero hx_mon.ne_zero).mp hdvd_u
        rw [modByMonic_eq_self_of_mem_polySpace hx1 hu_m] at hu0
        exact hu_nz hu0
      have hmod_eq1 : (u * r₀) %ₘ x = 1 := by
        have hdeg_lt1 : ((u * r₀) %ₘ x).degree < ((1 : ℕ) : WithBot ℕ) :=
          mem_polySpace_iff.mp hmod_p1
        rw [degree_eq_natDegree hnot0] at hdeg_lt1
        have hlt : ((u * r₀) %ₘ x).natDegree < 1 := WithBot.coe_lt_coe.mp hdeg_lt1
        have hnd0 : ((u * r₀) %ₘ x).natDegree = 0 := by omega
        exact Polynomial.eq_one_of_monic_natDegree_zero (monic_of_ne_zero hnot0) hnd0
      have hu_m : u ∈ polySpace x.natDegree := by
        rw [hx_deg, mem_polySpace_iff]
        exact lt_trans (mem_polySpace_iff.mp hu_mem) (by exact_mod_cast (by omega : m - 1 < m))
      have hu_dvd1 : x ∣ r₀ * u + 1 := by
        rw [mul_comm, dvd_iff_modByMonic_eq_zero hx_mon.ne_zero,
          add_modByMonic_eq hx_mon.ne_zero, hmod_eq1]
        have h1_mem_x : (1 : F2Poly) ∈ polySpace x.natDegree := by
          rw [mem_polySpace_iff, degree_one]; exact_mod_cast hx1
        rw [modByMonic_eq_self_of_mem_polySpace hx1 h1_mem_x, poly_add_self]
      have hu_eq : u = modInv r₀ x := modInv_unique hx1 hcop_r₀ hu_m hu_dvd1
      rwa [← hu_eq]
    · intro hinv_mem
      let κ : Fin (m - 1) → F2 := fun j => (modInv r₀ x).coeff j.val
      have hvec_eq : vecToPoly κ = modInv r₀ x := vecToPoly_of_mem_polySpace hinv_mem
      have hinv_nz : modInv r₀ x ≠ 0 := modInv_ne_zero hx1 hcop_r₀
      refine ⟨κ, ?_, ?_⟩
      · intro h0
        apply hinv_nz
        rw [← hvec_eq]
        exact (vecToPoly_eq_zero_iff κ).mpr h0
      · funext i
        rw [Pi.zero_apply, hankelMatrix_mulVec_apply, hvec_eq]
        have hall : ∀ l : Fin (m - 1), resInf (X ^ l.val * (modInv r₀ x * r₀)) x = 0 := by
          apply (shifted_resInf_eq_zero_iff_mod_mem_polySpace hm1 hx (by omega) _).mpr
          have hsub1 : m - (m - 1) = 1 := by omega
          rw [hsub1, mul_comm, mul_modInv_modByMonic hx1 hcop_r₀,
            mem_polySpace_iff, degree_one]
          exact_mod_cast Nat.zero_lt_one
        simpa [mul_assoc] using hall i
  have hinv_mem_iff : modInv r₀ x ∈ polySpace (m - 1) ↔ finalCFPartialQuotientDeg M x ≠ 1 := by
    have hinv_nz : modInv r₀ x ≠ 0 := modInv_ne_zero hx1 hcop_r₀
    rw [mem_polySpace_iff, degree_eq_natDegree hinv_nz, hinv_deg]
    constructor
    · intro hlt
      have hnat : m - finalCFPartialQuotientDeg M x < m - 1 := WithBot.coe_lt_coe.mp hlt
      omega
    · intro hne1
      have hnat : m - finalCFPartialQuotientDeg M x < m - 1 := by omega
      exact_mod_cast hnat
  have hdet_cf : (hankelMatrix M x (m - 1)).det =
      (if finalCFPartialQuotientDeg M x = 1 then 1 else 0) := by
    rw [hhankel_r₀]
    split_ifs with hcf1
    · rw [← f2_ne_zero_iff_eq_one]
      intro h0
      exact ((hdet0_iff.trans hinv_mem_iff).mp h0) hcf1
    · exact (hdet0_iff.trans hinv_mem_iff).mpr hcf1
  exact ⟨hres_eq_hm1, hdet_cf⟩

open Classical in
/-- **Theorem 1.5(iii) (`thm:hankel` part (iii)): Consecutive `𝔽₂`-Hankel minor formula,
final continued-fraction partial-quotient degree characterization, and Equation (1.6).** -/
theorem thm_1_5_iii_hankel_cf_and_critical_sum {m : ℕ} {M : F2Poly}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) :
    (∀ x ∈ monicShell m, IsCoprime x M →
      resInf (modInv x M) M = (hankelMatrix M x (m - 1)).det ∧
      (hankelMatrix M x (m - 1)).det =
        (if finalCFPartialQuotientDeg M x = 1 then 1 else 0)) ∧
    criticalKloostermanSum m M 1 =
      ∑ x ∈ monicShell m,
        ((hankelMatrix M x m).det.val : ℝ) *
          (-1 : ℝ) ^ (hankelMatrix M x (m - 1)).det.val ∧
    criticalKloostermanSum m M 1 =
      (((monicShell m).filter
          (fun x => IsCoprime x M ∧ 2 ≤ finalCFPartialQuotientDeg M x)).card : ℝ) -
      (((monicShell m).filter
          (fun x => IsCoprime x M ∧ finalCFPartialQuotientDeg M x = 1)).card : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hpointwise : ∀ x ∈ monicShell m, IsCoprime x M →
      resInf (modInv x M) M = (hankelMatrix M x (m - 1)).det ∧
      (hankelMatrix M x (m - 1)).det =
        (if finalCFPartialQuotientDeg M x = 1 then 1 else 0) :=
    fun _ hx hcop => thm_1_5_iii_pointwise hm hM hx hcop
  have hsum_hankel : criticalKloostermanSum m M 1 =
      ∑ x ∈ monicShell m,
        ((hankelMatrix M x m).det.val : ℝ) *
          (-1 : ℝ) ^ (hankelMatrix M x (m - 1)).det.val := by
    unfold criticalKloostermanSum kloostermanSumBare kloostermanSum
    simp only [mul_one, one_mul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [thm_1_5_i_hankel_coprime hm1 hM hx]
    split_ifs with hcop
    · obtain ⟨hres, _⟩ := hpointwise x hx hcop
      simp only [psi, hres, ZMod.val_one, Nat.cast_one, one_mul]
      rcases f2_eq_zero_or_one (hankelMatrix M x (m - 1)).det with hd0 | hd1
      · rw [hd0, ZMod.val_zero]; norm_num
      · rw [hd1, ZMod.val_one]; norm_num
    · simp
  have hsum_cf : criticalKloostermanSum m M 1 =
      (((monicShell m).filter
          (fun x => IsCoprime x M ∧ 2 ≤ finalCFPartialQuotientDeg M x)).card : ℝ) -
      (((monicShell m).filter
          (fun x => IsCoprime x M ∧ finalCFPartialQuotientDeg M x = 1)).card : ℝ) := by
    unfold criticalKloostermanSum kloostermanSumBare kloostermanSum
    simp only [mul_one, one_mul]
    let S_cop := (monicShell m).filter (fun x => IsCoprime x M)
    let S_ge2 := (monicShell m).filter
      (fun x => IsCoprime x M ∧ 2 ≤ finalCFPartialQuotientDeg M x)
    let S_eq1 := (monicShell m).filter
      (fun x => IsCoprime x M ∧ finalCFPartialQuotientDeg M x = 1)
    have hpart : S_cop = S_ge2 ∪ S_eq1 := by
      ext x
      simp only [S_cop, S_ge2, S_eq1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hcop⟩
        obtain ⟨_, hx_deg⟩ := mem_monicShell_iff.mp hx
        have hx1 : 1 ≤ x.natDegree := hx_deg ▸ hm1
        have hr₀_mem : M %ₘ x ∈ polySpace m := hx_deg ▸ modByMonic_mem_polySpace hx1 M
        have hcop_r₀ : IsCoprime (M %ₘ x) x := by
          rcases hcop.symm with ⟨u, v, huv⟩
          have hq := Polynomial.modByMonic_add_div M x
          refine ⟨u, v + u * (M /ₘ x), ?_⟩
          calc u * (M %ₘ x) + (v + u * (M /ₘ x)) * x
              = u * (M %ₘ x + x * (M /ₘ x)) + v * x := by ring
            _ = 1 := by rw [hq, huv]
        obtain ⟨_, hd_pos, _, _⟩ := natDegree_modInv_eq_sub_finalCFDeg hm1 hx hr₀_mem hcop_r₀
        change 1 ≤ finalCFPartialQuotientDeg M x at hd_pos
        by_cases h1 : finalCFPartialQuotientDeg M x = 1
        · exact Or.inr ⟨hx, hcop, h1⟩
        · exact Or.inl ⟨hx, hcop, by omega⟩
      · rintro (⟨hx, hcop, _⟩ | ⟨hx, hcop, _⟩) <;> exact ⟨hx, hcop⟩
    have hdisj : Disjoint S_ge2 S_eq1 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [S_ge2, S_eq1, Finset.mem_filter] at h1 h2
      omega
    change ∑ x ∈ S_cop, psi M (modInv x M) = (S_ge2.card : ℝ) - (S_eq1.card : ℝ)
    rw [hpart, Finset.sum_union hdisj]
    have hsum_ge2 : ∑ x ∈ S_ge2, psi M (modInv x M) = (S_ge2.card : ℝ) := by
      have h1 : ∀ x ∈ S_ge2, psi M (modInv x M) = 1 := by
        intro x hx
        simp only [S_ge2, Finset.mem_filter] at hx
        obtain ⟨hres, hcf⟩ := hpointwise x hx.1 hx.2.1
        have hne1 : finalCFPartialQuotientDeg M x ≠ 1 := by omega
        simp [psi, hres, hcf, hne1]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_eq1 : ∑ x ∈ S_eq1, psi M (modInv x M) = -(S_eq1.card : ℝ) := by
      have h1 : ∀ x ∈ S_eq1, psi M (modInv x M) = -1 := by
        intro x hx
        simp only [S_eq1, Finset.mem_filter] at hx
        obtain ⟨hres, hcf⟩ := hpointwise x hx.1 hx.2.1
        simp [psi, hres, hcf, hx.2.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_ge2, hsum_eq1]
    ring
  exact ⟨hpointwise, hsum_hankel, hsum_cf⟩

end F2ShortKloosterman

