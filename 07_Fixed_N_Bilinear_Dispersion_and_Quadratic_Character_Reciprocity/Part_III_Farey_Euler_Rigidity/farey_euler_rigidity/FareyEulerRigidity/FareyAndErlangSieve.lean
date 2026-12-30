module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

/-!
# Sub-`√N₀` Survivor Classification, Signed Farey Budgets, and Erlang Resolvent Sieves

This module formalizes **Theorem 1.1(i)–(iii)** of
`paper_sub_sqrt_farey_conductor_euler_rigidity.tex`:

* **Theorem 1.1(i)** (`thm_1_1_i_sub_sqrt_composite_survivor_classification`, `07ZZZW` Law 141):
  for every `N₀ ≥ 9` (in particular every even `N₀ ≥ 14`) and `s = Nat.sqrt N₀`, any composite
  `1 < m < N₀` whose prime divisors all exceed `s - 1` satisfies `m = s^2` and `s.Prime`.
* **Theorem 1.1(ii)** (`thm_1_1_ii_signed_farey_exhaustion_and_gauss_budget`,
  `07ZZZM`/`07ZZZN`/`07ZZZZZZF`): 3D pigeonhole complete signed-Farey exhaustion
  `5 M < H^2 + 3 H + 3 → 5 M H + 1 < (H + 1)^3`, sub-prime collision vanishing
  `|d₁ c₂' - d₂ c₂| ≤ 2 H^2 < p₁ → d₁ c₂' = d₂ c₂`, and the exact Gauss binomial Farey window
  budget `∑_{d ∈ Icc 2 H} φ(d) (H / d) = H.choose 2`.
* **Theorem 1.1(iii)** (`thm_1_1_iii_erlang_kernel_and_liouville_ceiling`, `07ZZZI`/`07ZZZR`):
  Erlang-`r` resolvent kernel `E_r(0) = 1`, `E_r(1) = 0` (zero semiprime loss), exponential floor
  `-1 / (2^r - 1) < E_r(K) < 0` for `K ≥ 2`, strict negative-power convexity, and the
  zero-relaxation Liouville horizon ceiling `∑_{m=1}^M (1 + λ_m) w_m ≤ (1 + λ₁) w₁`.
-/

@[expose] public section

open Finset Nat

namespace FareyEulerRigidity

/-! ## Section 2.1: Theorem 1.1(i) — Universal `{0, 1}` Sub-`√N₀` Composite-Survivor Law -/

/-- **Theorem 1.1(i)** (`07ZZZW` Law 141): Let `N₀ ≥ 9` and `s = Nat.sqrt N₀` (so the strict
sub-`√N₀` single-prime sieve cutoff is `z_max = s - 1 < √N₀`). Every composite integer `1 < m < N₀`
all of whose prime divisors satisfy `p > s - 1` must equal `s^2`, with `s` prime. -/
theorem thm_1_1_i_sub_sqrt_composite_survivor_classification {N₀ m : ℕ}
    (hN₀ : 9 ≤ N₀) (hm1 : 1 < m) (hmN : m < N₀) (hcomp : ¬ m.Prime)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → Nat.sqrt N₀ - 1 < p) :
    m = (Nat.sqrt N₀) ^ 2 ∧ (Nat.sqrt N₀).Prime := by
  set s := Nat.sqrt N₀
  have hs3 : 3 ≤ s := by
    have h9 : Nat.sqrt (3 * 3) ≤ s := Nat.sqrt_le_sqrt hN₀
    rwa [Nat.sqrt_eq 3] at h9
  have hlt_succ : N₀ < (s + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt N₀
    dsimp [s]
    nlinarith
  set p := m.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  have hp_ge_s : s ≤ p := by
    have hgt := hrough p hp_prime hp_dvd
    omega
  obtain ⟨k, hmk⟩ : ∃ k, m = p * k := dvd_iff_exists_eq_mul_right.mp hp_dvd
  have hk_gt1 : 1 < k := by
    by_cases hk0 : k = 0
    · rw [hk0, mul_zero] at hmk; omega
    · by_cases hk1 : k = 1
      · rw [hk1, mul_one] at hmk
        exact False.elim (hcomp (hmk ▸ hp_prime))
      · omega
  set q := k.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
  have hq_dvd_m : q ∣ m := dvd_trans hq_dvd_k ⟨p, by rw [hmk, mul_comm]⟩
  have hq_ge_s : s ≤ q := by
    have hgt := hrough q hq_prime hq_dvd_m
    omega
  have hk_ge_q : q ≤ k := Nat.le_of_dvd (by omega) hq_dvd_k
  have hk_ge_s : s ≤ k := le_trans hq_ge_s hk_ge_q
  have hp_eq_s : p = s := by
    by_contra hne
    have hp_ge_succ : s + 1 ≤ p := by omega
    have hk_ge_succ : s + 1 ≤ k := by
      have hmin : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_m
      exact le_trans hp_ge_succ (le_trans hmin hk_ge_q)
    have hbig : (s + 1) ^ 2 ≤ m := by
      calc
        (s + 1) ^ 2 = (s + 1) * (s + 1) := by ring
        _ ≤ p * k := Nat.mul_le_mul hp_ge_succ hk_ge_succ
        _ = m := hmk.symm
    omega
  have hs_prime : s.Prime := hp_eq_s ▸ hp_prime
  have hk_eq_s : k = s := by
    by_contra hkne
    have hk_gt_s : s + 1 ≤ k := by omega
    have hk_ne_succ : k ≠ s + 1 := by
      intro hk_succ
      have hs_odd : s % 2 = 1 :=
        (hs_prime.eq_two_or_odd).resolve_left (by omega)
      have h2_dvd_k : 2 ∣ k := by omega
      have h2_dvd_m : 2 ∣ m := dvd_trans h2_dvd_k ⟨p, by rw [hmk, mul_comm]⟩
      have h2_gt : s - 1 < 2 := hrough 2 Nat.prime_two h2_dvd_m
      omega
    have hk_ge_s2 : s + 2 ≤ k := by omega
    have hbig : s * (s + 2) ≤ m := by
      rw [hmk, hp_eq_s]
      exact Nat.mul_le_mul_left s hk_ge_s2
    have hsq : (s + 1) ^ 2 = s * (s + 2) + 1 := by ring
    omega
  refine ⟨?_, hs_prime⟩
  rw [hmk, hp_eq_s, hk_eq_s]
  ring

/-! ## Section 2.2: Theorem 1.1(ii) — Signed Farey Exhaustion and Exact Gauss Binomial Budget -/

/-- Auxiliary Gauss totient-floor identity `∑_{d ∈ Icc 1 H} φ(d) (H / d) = H (H + 1) / 2`. -/
theorem sum_totient_mul_div_icc_one (H : ℕ) :
    (∑ d ∈ Icc 1 H, Nat.totient d * (H / d)) = H * (H + 1) / 2 := by
  induction H with
  | zero => simp
  | succ H ih =>
      have hsplit_icc : Icc 1 (H + 1) = insert (H + 1) (Icc 1 H) := by
        ext d
        simp only [mem_Icc, mem_insert]
        omega
      have hnot_mem : H + 1 ∉ Icc 1 H := by simp
      rw [hsplit_icc, Finset.sum_insert hnot_mem, Nat.div_self (Nat.succ_pos H), mul_one]
      have hdiv_step :
          ∀ d ∈ Icc 1 H,
            (H + 1) / d = H / d + if d ∣ H + 1 then 1 else 0 := by
        intro d hd
        have hd_pos : 0 < d := by rw [mem_Icc] at hd; omega
        by_cases hdvd : d ∣ H + 1
        · rw [ite_eq_left hdvd]
          rcases hdvd with ⟨k, hk⟩
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have h0 : k = 0 := by omega
            rw [h0, mul_zero] at hk
            omega
          have hH : H = (d - 1) + d * (k - 1) := by
            have h1 : d * k = d + d * (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk_pos, mul_add, mul_one, add_comm]
            omega
          have hdiv1 : (H + 1) / d = k := by
            rw [hk, Nat.mul_div_right k hd_pos]
          have hdiv2 : H / d = k - 1 := by
            rw [hH, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega), zero_add]
          omega
        · rw [ite_eq_right hdvd, add_zero]
          have hmod_ne : H % d + 1 ≠ d := by
            intro heq
            apply hdvd
            have hdivmod := Nat.div_add_mod H d
            refine ⟨H / d + 1, ?_⟩
            calc
              H + 1 = d * (H / d) + (H % d + 1) := by omega
              _ = d * (H / d) + d := by rw [heq]
              _ = d * (H / d + 1) := by ring
          have hmod_lt : H % d + 1 < d := by
            have hlt := Nat.mod_lt H hd_pos
            omega
          have hH1 : H + 1 = (H % d + 1) + d * (H / d) := by
            have hdivmod := Nat.div_add_mod H d
            omega
          conv_lhs => rw [hH1]
          rw [Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt hmod_lt, zero_add]
      have hsum_step :
          (∑ d ∈ Icc 1 H, Nat.totient d * ((H + 1) / d)) =
            (∑ d ∈ Icc 1 H, Nat.totient d * (H / d)) +
              ∑ d ∈ (Icc 1 H).filter (· ∣ H + 1), Nat.totient d := by
        calc
          (∑ d ∈ Icc 1 H, Nat.totient d * ((H + 1) / d))
              = ∑ d ∈ Icc 1 H,
                  (Nat.totient d * (H / d) +
                    if d ∣ H + 1 then Nat.totient d else 0) := by
                refine Finset.sum_congr rfl fun d hd => ?_
                rw [hdiv_step d hd, mul_add]
                split_ifs <;> simp
          _ = (∑ d ∈ Icc 1 H, Nat.totient d * (H / d)) +
                ∑ d ∈ Icc 1 H, (if d ∣ H + 1 then Nat.totient d else 0) :=
              Finset.sum_add_distrib
          _ = (∑ d ∈ Icc 1 H, Nat.totient d * (H / d)) +
                ∑ d ∈ (Icc 1 H).filter (· ∣ H + 1), Nat.totient d := by
              rw [← Finset.sum_filter]
      rw [hsum_step, ih]
      have hdiv_set :
          insert (H + 1) ((Icc 1 H).filter (· ∣ H + 1)) = (H + 1).divisors := by
        ext d
        simp only [mem_insert, mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro (rfl | ⟨⟨_, _⟩, hdvd⟩)
          · exact ⟨dvd_rfl, by omega⟩
          · exact ⟨hdvd, by omega⟩
        · rintro ⟨hdvd, _⟩
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos H)
          have hd_le : d ≤ H + 1 := Nat.le_of_dvd (Nat.succ_pos H) hdvd
          by_cases heq : d = H + 1
          · exact Or.inl heq
          · exact Or.inr ⟨⟨hd_pos, by omega⟩, hdvd⟩
      have hnot_filt : H + 1 ∉ (Icc 1 H).filter (· ∣ H + 1) := by simp
      have htot_sum :
          Nat.totient (H + 1) + ∑ d ∈ (Icc 1 H).filter (· ∣ H + 1), Nat.totient d = H + 1 := by
        rw [← Finset.sum_insert hnot_filt, hdiv_set, Nat.sum_totient]
      have htri :
          (H + 1) + H * (H + 1) / 2 = (H + 1) * (H + 2) / 2 := by
        have hev : 2 ∣ H * (H + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self H)
        rcases hev with ⟨t, ht⟩
        have h2 : (H + 1) * (H + 2) = 2 * (H + 1 + t) := by
          calc
            (H + 1) * (H + 2) = 2 * (H + 1) + H * (H + 1) := by ring
            _ = 2 * (H + 1) + 2 * t := by rw [ht]
            _ = 2 * (H + 1 + t) := by ring
        rw [ht, h2, Nat.mul_div_right t (by decide), Nat.mul_div_right _ (by decide)]
      calc
        Nat.totient (H + 1) +
            (H * (H + 1) / 2 + ∑ d ∈ (Icc 1 H).filter (· ∣ H + 1), Nat.totient d)
            = (Nat.totient (H + 1) + ∑ d ∈ (Icc 1 H).filter (· ∣ H + 1), Nat.totient d) +
                H * (H + 1) / 2 := by ring
        _ = (H + 1) + H * (H + 1) / 2 := by rw [htot_sum]
        _ = (H + 1) * (H + 1 + 1) / 2 := htri

/-- **Theorem 1.1(ii)** (`07ZZZM` Law 111, `07ZZZN` Law 113, `07ZZZZZZF` Law 323):
1. 3D pigeonhole signed-Farey complete exhaustion:
   `1 ≤ H → 5 M < H^2 + 3 H + 3 → 5 M H + 1 < (H + 1)^3`.
2. Sub-prime determinant collision vanishing: whenever `p₁ ∣ (d₁ c₂' - d₂ c₂)` in `ℤ` with
   `0 ≤ d₁, d₂ ≤ H`, `|c₂|, |c₂'| ≤ H`, and `2 H^2 < p₁`, one has `d₁ c₂' = d₂ * c₂`.
3. Exact Gauss binomial Farey window budget: `∑_{d ∈ Icc 2 H} φ(d) ⌊H / d⌋ = H.choose 2`. -/
theorem thm_1_1_ii_signed_farey_exhaustion_and_gauss_budget :
    (∀ M H : ℕ, 1 ≤ H → 5 * M < H ^ 2 + 3 * H + 3 → 5 * M * H + 1 < (H + 1) ^ 3) ∧
    (∀ (H p₁ d₁ d₂ c₂ c₂' : ℤ),
      0 ≤ d₁ → d₁ ≤ H → 0 ≤ d₂ → d₂ ≤ H → |c₂| ≤ H → |c₂'| ≤ H →
      2 * H ^ 2 < p₁ → p₁ ∣ (d₁ * c₂' - d₂ * c₂) → d₁ * c₂' = d₂ * c₂) ∧
    (∀ H : ℕ, (∑ d ∈ Icc 2 H, Nat.totient d * (H / d)) = H.choose 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M H hH1 h
    have hle : 5 * M + 1 ≤ H ^ 2 + 3 * H + 3 := h
    have hmul : (5 * M + 1) * H ≤ (H ^ 2 + 3 * H + 3) * H := Nat.mul_le_mul_right H hle
    nlinarith
  · intro H p₁ d₁ d₂ c₂ c₂' hd10 hd1H hd20 hd2H hc2 hc2' hp hdvd
    have hH0 : 0 ≤ H := le_trans hd10 hd1H
    rcases hdvd with ⟨k, hk⟩
    have habs_le : |d₁ * c₂' - d₂ * c₂| ≤ 2 * H ^ 2 := by
      have h1 : |d₁ * c₂'| ≤ H * H := by
        rw [abs_mul, abs_of_nonneg hd10]
        exact mul_le_mul hd1H hc2' (abs_nonneg _) hH0
      have h2 : |d₂ * c₂| ≤ H * H := by
        rw [abs_mul, abs_of_nonneg hd20]
        exact mul_le_mul hd2H hc2 (abs_nonneg _) hH0
      have htri := abs_sub (d₁ * c₂') (d₂ * c₂)
      nlinarith
    have hp_pos : 0 < p₁ := by nlinarith
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ |k| := Int.one_le_abs hkne
      have hbig : p₁ ≤ |d₁ * c₂' - d₂ * c₂| := by
        rw [hk, abs_mul, abs_of_pos hp_pos]
        simpa using mul_le_mul_of_nonneg_left hk1 hp_pos.le
      linarith
    rw [hk0, mul_zero] at hk
    linarith
  · intro H
    cases H with
    | zero => simp
    | succ H =>
        have hsplit : Icc 1 (H + 1) = insert 1 (Icc 2 (H + 1)) := by
          ext d
          simp only [mem_Icc, mem_insert]
          omega
        have hnot1 : (1 : ℕ) ∉ Icc 2 (H + 1) := by simp
        have htot := sum_totient_mul_div_icc_one (H + 1)
        rw [hsplit, Finset.sum_insert hnot1, Nat.totient_one, one_mul, Nat.div_one] at htot
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (H + 1) H]
        have hev : 2 ∣ H * (H + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self H)
        rcases hev with ⟨t, ht⟩
        have h2 : (H + 1) * (H + 1 + 1) = 2 * (H + 1 + t) := by
          calc
            (H + 1) * (H + 1 + 1) = 2 * (H + 1) + H * (H + 1) := by ring
            _ = 2 * (H + 1) + 2 * t := by rw [ht]
            _ = 2 * (H + 1 + t) := by ring
        rw [h2, Nat.mul_div_right _ (by decide)] at htot
        rw [ht, Nat.mul_div_right _ (by decide)]
        omega

/-! ## Section 2.3: Theorem 1.1(iii) — Erlang-`r` Resolvent Sieve & Liouville Ceiling -/

/-- Erlang-`r` zero-semiprime-loss resolvent kernel
`E_r(K) = (2^r (1 + K)^{-r} - 1) / (2^r - 1)` (`07ZZZI` Eq. `(7.244)`). -/
noncomputable def erlangKernel (r K : ℕ) : ℝ :=
  ((2 : ℝ) ^ r * ((1 + (K : ℝ)) ^ r)⁻¹ - 1) / ((2 : ℝ) ^ r - 1)

/-- **Theorem 1.1(iii)** (`07ZZZI` Law 98, `07ZZZM` Law 110, `07ZZZR` Law 127):
1. For all `r ≥ 1`, `E_r(0) = 1` (zero prime loss), `E_r(1) = 0` (zero semiprime penalty), and
   `-1 / (2^r - 1) < E_r(K) < 0` for all `K ≥ 2` (exponential negative floor).
2. Strict discrete negative-power convexity:
   `2 (c + 1)^{r + 1} (c + 3)^{r + 1} < (c + 2)^{r + 1} ((c + 1)^{r + 1} + (c + 3)^{r + 1})`.
3. Zero-relaxation Liouville horizon ceiling: whenever `λ_fn : ℕ → ℝ` satisfies `λ_fn m ≥ -1`,
   `λ_fn p = -1` on `S_prime ⊆ Icc 2 M`, and `w m ≤ 0` on `(Icc 2 M) \ S_prime`, one has
   `∑_{m ∈ Icc 1 M} (1 + λ_fn m) w m ≤ (1 + λ_fn 1) w 1`. -/
theorem thm_1_1_iii_erlang_kernel_and_liouville_ceiling :
    (∀ r : ℕ, 1 ≤ r →
      erlangKernel r 0 = 1 ∧
      erlangKernel r 1 = 0 ∧
      (∀ K : ℕ, 2 ≤ K →
        -(1 / ((2 : ℝ) ^ r - 1)) < erlangKernel r K ∧ erlangKernel r K < 0)) ∧
    (∀ c r : ℕ,
      2 * (c + 1) ^ (r + 1) * (c + 3) ^ (r + 1) <
        (c + 2) ^ (r + 1) * ((c + 1) ^ (r + 1) + (c + 3) ^ (r + 1))) ∧
    (∀ (M : ℕ) (S_prime : Finset ℕ) (lamFn w : ℕ → ℝ),
      1 ≤ M →
      (∀ m ∈ Icc 2 M, -1 ≤ lamFn m) →
      (∀ p ∈ S_prime, lamFn p = -1) →
      (∀ m ∈ Icc 2 M, m ∉ S_prime → w m ≤ 0) →
      (∑ m ∈ Icc 1 M, (1 + lamFn m) * w m) ≤ (1 + lamFn 1) * w 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have h2r_gt1 : (1 : ℝ) < (2 : ℝ) ^ r := by
      have h1 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast h1
      linarith
    have hden_pos : 0 < (2 : ℝ) ^ r - 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold erlangKernel
      simp [div_self hden_pos.ne']
    · unfold erlangKernel
      push_cast
      have h11 : ((1 : ℝ) + 1) = 2 := by norm_num
      rw [h11, mul_inv_cancel₀ (by positivity), sub_self, zero_div]
    · intro K hK
      unfold erlangKernel
      have hK_gt2 : (2 : ℝ) < 1 + (K : ℝ) := by
        have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      have hpow_lt : (2 : ℝ) ^ r < (1 + (K : ℝ)) ^ r :=
        pow_lt_pow_left₀ hK_gt2 (by norm_num) (by omega)
      have hKp_pos : 0 < (1 + (K : ℝ)) ^ r := by positivity
      have hprod_lt1 : (2 : ℝ) ^ r * ((1 + (K : ℝ)) ^ r)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hKp_pos]
        exact hpow_lt
      have hprod_pos : 0 < (2 : ℝ) ^ r * ((1 + (K : ℝ)) ^ r)⁻¹ := by positivity
      constructor
      · rw [← neg_div, div_lt_div_iff_of_pos_right hden_pos]
        linarith
      · exact div_neg_of_neg_of_pos (by linarith) hden_pos
  · intro c r
    induction r with
    | zero =>
        simp only [zero_add, pow_one]
        have hdiff :
            (c + 2) * ((c + 1) + (c + 3)) = 2 * (c + 1) * (c + 3) + 2 := by ring
        omega
    | succ r ih =>
        set A := (c + 1) ^ (r + 1)
        set B := (c + 2) ^ (r + 1)
        set C := (c + 3) ^ (r + 1)
        have hB_gt_A : A < B := Nat.pow_lt_pow_left (by omega) (by omega)
        have hC_gt_B : B < C := Nat.pow_lt_pow_left (by omega) (by omega)
        have h1 : 2 * (c + 1) * (c + 3) * (A * C) <
            (c + 1) * (c + 3) * (B * (A + C)) := by
          have hmul_pos : 0 < (c + 1) * (c + 3) := by positivity
          have hl : 2 * (c + 1) * (c + 3) * (A * C) =
              ((c + 1) * (c + 3)) * (2 * A * C) := by ring
          rw [hl]
          exact Nat.mul_lt_mul_of_pos_left (by simpa [A, B, C, mul_assoc] using ih) hmul_pos
        have h2 :
            (c + 1) * (c + 3) * (B * (A + C)) ≤
              (c + 2) * B * ((c + 1) * A + (c + 3) * C) := by
          have hCA : A ≤ C := le_of_lt (lt_trans hB_gt_A hC_gt_B)
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hCA
          rw [hd]
          have hident :
              (c + 2) * B * ((c + 1) * A + (c + 3) * (A + d)) =
                (c + 1) * (c + 3) * (B * (A + (A + d))) +
                B * (2 * A + (c + 3) * d) := by ring
          omega
        have hlhs : 2 * (c + 1) ^ (r + 2) * (c + 3) ^ (r + 2) =
            2 * (c + 1) * (c + 3) * (A * C) := by
          dsimp [A, C]; ring
        have hrhs : (c + 2) ^ (r + 2) * ((c + 1) ^ (r + 2) + (c + 3) ^ (r + 2)) =
            (c + 2) * B * ((c + 1) * A + (c + 3) * C) := by
          dsimp [A, B, C]; ring
        rw [hlhs, hrhs]
        exact lt_of_lt_of_le h1 h2
  · intro M S_prime lamFn w hM1 hlam_ge hlam_p hw_c
    have hsplit : Icc 1 M = insert 1 (Icc 2 M) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Icc 2 M := by simp
    rw [hsplit, Finset.sum_insert hnot1]
    have htail_nonpos : (∑ m ∈ Icc 2 M, (1 + lamFn m) * w m) ≤ 0 := by
      refine Finset.sum_nonpos fun m hm => ?_
      by_cases hmP : m ∈ S_prime
      · rw [hlam_p m hmP]
        linarith
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hlam_ge m hm]) (hw_c m hm hmP)
    linarith

end FareyEulerRigidity
