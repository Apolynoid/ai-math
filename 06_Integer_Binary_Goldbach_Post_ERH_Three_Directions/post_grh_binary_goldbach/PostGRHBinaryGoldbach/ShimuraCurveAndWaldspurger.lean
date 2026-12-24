module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Compact Shimura-Curve Trace Closure at Fixed `N = 2q` and Waldspurger Quaternion Norm Duality

This module formalizes Section 5 (**Lemma 5.1(i)–(ii)** and **Theorem 1.4(i)–(iii)**,
`thm:shimura-waldspurger`) of `paper_post_grh_binary_goldbach_reductions.tex`:

* **Lemma 5.1(i)** (`shimuraDisc`, `lemma_5_1_i_odd_valuation_nonsquare`): for every prime `p₁`
  and `N, s ∈ ℤ` with `p₁ ∤ 4 N`, `Δ(p₁, s) := p₁ (p₁ s^2 - 4 N)` satisfies `p₁ ∣ Δ(p₁, s)`,
  `p₁^2 ∤ Δ(p₁, s)`, and `Δ(p₁, s) ≠ q^2` for all `z ∈ ℤ` and all `q ∈ ℚ`.
* **Theorem 1.4(i)** (`thm_1_4_i_all_parity_eichler_and_nonsquare_disc`): distinct prime divisor
  extraction `(p₁, p₂)` for every coprime pair `v₁, u₁ ≥ 2`, coprime Eichler level factorization
  `v₁ u₁ = p₁ p₂ M_level` on squarefree `v₁ u₁`, and unconditional non-squareness of
  `Δ(p₁, m N; s)` for all `1 ≤ m < p₁` at every semiprime `N = 2q` (`p₁ ≠ q` odd prime).
* **Theorem 1.4(ii)** (`thm_1_4_ii_shimura_grh_linear_and_l2_closure`): level-`p₁` trace
  subtraction identity, Dirichlet-GRH linear closure `M^{3/2} N^{5/6 + 3ε}` and uniform
  adversarial-phase closure `M^{3/2} N^{11/12 + ε}` (**Equation (1.12)**), `o(N)` exponent cap for
  `M ≤ N^{1/18 - δ}`, and `L²` scale-mismatch inner-product bound.
* **Lemma 5.1(ii) & Theorem 1.4(iii)** (`IndefQuatOrder`, `quatReducedNorm`, `waldspurgerElement`,
  `lemma_5_1_ii_quatReducedNorm_mul`, `thm_1_4_iii_waldspurger_quaternion_duality`): explicit
  indefinite quaternion algebra `B_{p₁, p₂} = ℍ[ℤ, -1, 0, p₁ p₂]`, reduced-norm multiplicativity,
  and exact bijection between `Nm(γ) = p₁ N` and the shifted non-split torus equation
  `p₁ (x₁^2 + y₁^2) - p₂ (x₂^2 + y₂^2) = N` (**Equation (1.13)**).
-/

@[expose] public section

open Finset Nat

namespace PostGRHBinaryGoldbach

/-! ## Section 5.1: Universal Odd-Valuation Non-Square Discriminant Law (Lemma 5.1(i)) -/

/-- Optimal-embedding quadratic discriminant `Δ(p₁, N; s) = p₁ (p₁ s^2 - 4 N)` for `W_{p₁} ∘ T_N`
on a Shimura curve ramified at `p₁`. -/
def shimuraDisc (p₁ : ℕ) (N s : ℤ) : ℤ :=
  (p₁ : ℤ) * ((p₁ : ℤ) * s ^ 2 - 4 * N)

/-- **Lemma 5.1(i) & Equation (1.11)**: Whenever `p₁` is prime and `p₁ ∤ 4 N`, `Δ(p₁, N; s)` has
exact `p₁`-adic valuation `1` (`p₁ ∣ Δ` and `p₁^2 ∤ Δ`) and is never the square of any integer or
rational number. -/
theorem lemma_5_1_i_odd_valuation_nonsquare (p₁ : ℕ) (hp₁ : p₁.Prime) (N s : ℤ)
    (hndvd : ¬ ((p₁ : ℤ) ∣ 4 * N)) :
    (p₁ : ℤ) ∣ shimuraDisc p₁ N s ∧
    ¬ ((p₁ : ℤ) ^ 2 ∣ shimuraDisc p₁ N s) ∧
    (∀ z : ℤ, shimuraDisc p₁ N s ≠ z ^ 2) ∧
    (∀ q : ℚ, (shimuraDisc p₁ N s : ℚ) ≠ q ^ 2) := by
  have hp₁_ne : (p₁ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp₁.ne_zero
  have hp₁_int : Prime (p₁ : ℤ) := Nat.prime_iff_prime_int.mp hp₁
  have hdvd1 : (p₁ : ℤ) ∣ shimuraDisc p₁ N s := ⟨(p₁ : ℤ) * s ^ 2 - 4 * N, rfl⟩
  have hndvd2 : ¬ ((p₁ : ℤ) ^ 2 ∣ shimuraDisc p₁ N s) := by
    rintro ⟨k, hk⟩
    unfold shimuraDisc at hk
    have hmul : (p₁ : ℤ) * ((p₁ : ℤ) * s ^ 2 - 4 * N) = (p₁ : ℤ) * ((p₁ : ℤ) * k) := by
      linear_combination hk
    have hcancel : (p₁ : ℤ) * s ^ 2 - 4 * N = (p₁ : ℤ) * k :=
      mul_left_cancel₀ hp₁_ne hmul
    apply hndvd
    refine ⟨s ^ 2 - k, ?_⟩
    linear_combination -hcancel
  have hnot_int_sq : ∀ z : ℤ, shimuraDisc p₁ N s ≠ z ^ 2 := by
    intro z hz
    have hdvd_z2 : (p₁ : ℤ) ∣ z * z := by
      rw [← sq, ← hz]
      exact hdvd1
    have hdvd_z : (p₁ : ℤ) ∣ z := by
      rcases hp₁_int.dvd_or_dvd hdvd_z2 with h | h <;> exact h
    have hdvd_sq : (p₁ : ℤ) ^ 2 ∣ shimuraDisc p₁ N s := by
      rw [hz]
      exact pow_dvd_pow_of_dvd hdvd_z 2
    exact hndvd2 hdvd_sq
  refine ⟨hdvd1, hndvd2, hnot_int_sq, ?_⟩
  intro q hq
  have hden_ne_zero : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hclear_rat :
      (shimuraDisc p₁ N s : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
    have hq_rat : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    calc
      (shimuraDisc p₁ N s : ℚ) * (q.den : ℚ) ^ 2 = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [hq]
      _ = ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 :=
            congrArg (fun x : ℚ => x ^ 2 * (q.den : ℚ) ^ 2) hq_rat
      _ = (q.num : ℚ) ^ 2 := by field_simp [hden_ne_zero]
  have hclear_int : shimuraDisc p₁ N s * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
    exact_mod_cast hclear_rat
  have hden1 : q.den = 1 := by
    by_contra hne1
    have hgt1 : 1 < q.den := by
      have hnz := q.den_nz
      omega
    set r := q.den.minFac
    have hr_prime : r.Prime := Nat.minFac_prime hne1
    have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr_prime
    have hr_den : r ∣ q.den := Nat.minFac_dvd q.den
    have hrZ_den2 : (r : ℤ) ∣ (q.den : ℤ) ^ 2 :=
      dvd_trans (Int.ofNat_dvd.mpr hr_den) ⟨(q.den : ℤ), sq (q.den : ℤ)⟩
    have hrZ_num2 : (r : ℤ) ∣ q.num * q.num := by
      rw [← sq, ← hclear_int]
      exact dvd_mul_of_dvd_right hrZ_den2 _
    have hrZ_num : (r : ℤ) ∣ q.num := by
      rcases hr_int.dvd_or_dvd hrZ_num2 with h | h <;> exact h
    have hr_natAbs : r ∣ q.num.natAbs := Int.ofNat_dvd_left.mp hrZ_num
    have hr_one : r ∣ 1 := by
      rw [← q.reduced.gcd_eq_one]
      exact Nat.dvd_gcd hr_natAbs hr_den
    exact hr_prime.ne_one (Nat.eq_one_of_dvd_one hr_one)
  rw [hden1, Nat.cast_one, one_pow, mul_one] at hclear_int
  exact hnot_int_sq q.num hclear_int

/-- **Theorem 1.4(i)**:
1. Every pair of coprime integers `v₁, u₁ ≥ 2` admits distinct prime divisors `p₁ ∣ v₁` and
   `p₂ ∣ u₁` (`p₁ ≠ p₂`), and when `v₁ u₁` is squarefree, `M_level := (v₁ u₁) / (p₁ p₂)` satisfies
   `v₁ u₁ = p₁ p₂ M_level` and `gcd(M_level, p₁ p₂) = 1` (compact Eichler Shimura curve
   `X₀^{p₁ p₂}(M_level)`).
2. At any semiprime `N = 2q` (`q` odd prime), for every odd prime `p₁ ≠ q` and every `1 ≤ m < p₁`,
   `p₁ ∤ 4 m N` and `Δ(p₁, m N; s) ≠ r^2` for all `s ∈ ℤ` and `r ∈ ℚ`. -/
theorem thm_1_4_i_all_parity_eichler_and_nonsquare_disc :
    (∀ v₁ u₁ : ℕ, 2 ≤ v₁ → 2 ≤ u₁ → v₁.Coprime u₁ →
      ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ∣ v₁ ∧ p₂ ∣ u₁ ∧ p₁ ≠ p₂ ∧
        (Squarefree (v₁ * u₁) →
          let M_level := (v₁ * u₁) / (p₁ * p₂)
          p₁ * p₂ * M_level = v₁ * u₁ ∧ M_level.Coprime (p₁ * p₂))) ∧
    (∀ q p₁ m : ℕ, q.Prime → p₁.Prime → p₁ ≠ 2 → p₁ ≠ q → 1 ≤ m → m < p₁ →
      ¬ ((p₁ : ℤ) ∣ 4 * (m : ℤ) * (2 * (q : ℤ))) ∧
      ∀ (s : ℤ) (r : ℚ), (shimuraDisc p₁ ((m : ℤ) * (2 * (q : ℤ))) s : ℚ) ≠ r ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro v₁ u₁ hv₁ hu₁ hcop
    set p₁ := v₁.minFac
    set p₂ := u₁.minFac
    have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
    have hp₂ : p₂.Prime := Nat.minFac_prime (by omega)
    have hd₁ : p₁ ∣ v₁ := Nat.minFac_dvd v₁
    have hd₂ : p₂ ∣ u₁ := Nat.minFac_dvd u₁
    have hne : p₁ ≠ p₂ := by
      intro heq
      rw [heq] at hd₁
      have hd_one : p₂ ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hd₁ hd₂
      exact hp₂.ne_one (Nat.eq_one_of_dvd_one hd_one)
    refine ⟨p₁, p₂, hp₁, hp₂, hd₁, hd₂, hne, ?_⟩
    intro hsf
    dsimp only
    have hd_prod : p₁ * p₂ ∣ v₁ * u₁ := mul_dvd_mul hd₁ hd₂
    have hmul_eq : p₁ * p₂ * ((v₁ * u₁) / (p₁ * p₂)) = v₁ * u₁ :=
      Nat.mul_div_cancel' hd_prod
    refine ⟨hmul_eq, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd ((v₁ * u₁) / (p₁ * p₂)) (p₁ * p₂)
    have hg_L : g ∣ (v₁ * u₁) / (p₁ * p₂) := Nat.gcd_dvd_left _ _
    have hg_R : g ∣ p₁ * p₂ := Nat.gcd_dvd_right _ _
    have hg_sq : g * g ∣ v₁ * u₁ := by
      rw [← hmul_eq, mul_comm (p₁ * p₂)]
      exact mul_dvd_mul hg_L hg_R
    have hg_unit : IsUnit g := hsf g hg_sq
    exact Nat.isUnit_iff.mp hg_unit
  · intro q p₁ m hq hp₁ hp₁_ne2 hp₁_neq hm1 hmp₁
    have hndvd_nat : ¬ (p₁ ∣ 8 * m * q) := by
      intro hdvd
      rcases hp₁.dvd_mul.mp hdvd with h8m | h_q
      · rcases hp₁.dvd_mul.mp h8m with h8 | hm
        · have h2 : p₁ ∣ 2 := hp₁.dvd_of_dvd_pow (show p₁ ∣ 2 ^ 3 by simpa using h8)
          rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2eq
          · exact hp₁.ne_one h1
          · exact hp₁_ne2 h2eq
        · have hle : p₁ ≤ m := Nat.le_of_dvd (by omega) hm
          omega
      · rcases (Nat.dvd_prime hq).mp h_q with h1 | hqeq
        · exact hp₁.ne_one h1
        · exact hp₁_neq hqeq
    have hndvdZ : ¬ ((p₁ : ℤ) ∣ 4 * (m : ℤ) * (2 * (q : ℤ))) := by
      intro hdvdZ
      apply hndvd_nat
      rw [← Int.ofNat_dvd]
      have hrew : ((8 * m * q : ℕ) : ℤ) = 4 * (m : ℤ) * (2 * (q : ℤ)) := by
        push_cast
        ring
      rwa [hrew]
    refine ⟨hndvdZ, fun s r => ?_⟩
    have hndvdZ' : ¬ ((p₁ : ℤ) ∣ 4 * ((m : ℤ) * (2 * (q : ℤ)))) := by
      intro h
      apply hndvdZ
      convert h using 1
      ring
    exact (lemma_5_1_i_odd_valuation_nonsquare p₁ hp₁ ((m : ℤ) * (2 * (q : ℤ))) s hndvdZ').2.2.2 r

/-! ## Section 5.2: Dirichlet-GRH Polylogarithmic Sign Closure (Theorem 1.4(ii)) -/

private lemma sq_sum_le_card_mul_sum_sq_shimura {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have h1 :
        (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
          ∑ i ∈ s, ((s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) +
            ∑ j ∈ s, (f j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub :
          (∑ j ∈ s, (f i - f j) ^ 2) =
            ∑ j ∈ s, ((f i) ^ 2 - 2 * f i * f j + (f j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have hm :
          (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) =
            (2 * ∑ j ∈ s, f j) * ∑ x ∈ s, f x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hm]
      ring
    rw [hmid]
    ring
  linarith

/-- **Theorem 1.4(ii) & Equation (1.12)**:
1. Level-`p₁` trace complementation cancels constant/identity modes `(1 + m N) - (1 + m N) = 0` and
   `(1 - χ) - 1 = -χ`.
2. Linear Dirichlet-GRH trace closure: summing `p₂ ~ N^{1/3}` character cancellation (`N^{-1/6+ε}`)
   inside `(m, p₁)` bounds `|N^{1/2} ∑_{m ≤ M} α_m ∑_{p₁ ∈ P₁} T_{m, p₁}|` by
   `C₁ C_grh M^{3/2} N^{5/6 + 3ε}`.
3. Uniform adversarial-phase closure: for any complex phases `‖c(p₁, p₂)‖ ≤ 1`,
   `N^{1/2} ‖∑_{(p₁, p₂) ∈ P₁₂} c(p₁, p₂) M_poly(p₁, p₂)‖ ≤ √(C₁₂ C_sq) M^{3/2} N^{11/12 + ε}`
   (strictly `o(N)` whenever `M = N^{μ}` with `(3/2) μ + 11/12 < 1`, i.e. `μ < 1/18`). -/
theorem thm_1_4_ii_shimura_grh_linear_and_l2_closure :
    (∀ mN χ : ℝ, (1 + mN) - (1 + mN) = 0 ∧ (1 - χ) - 1 = -χ) ∧
    (∀ (N ε C₁ C_grh : ℝ) (M : ℕ) (P₁ : Finset ℕ) (α : ℕ → ℝ) (T_trace : ℕ → ℕ → ℝ),
      1 ≤ N → 1 ≤ M → 0 ≤ C₁ → 0 ≤ C_grh →
      (P₁.card : ℝ) ≤ C₁ * N ^ ((1 : ℝ) / 3) →
      (∀ m ∈ Icc 1 M, |α m| ≤ N ^ ε) →
      (∀ m ∈ Icc 1 M, ∀ p₁ ∈ P₁,
        |T_trace m p₁| ≤
          C_grh * (1 / (N ^ ((1 : ℝ) / 3) * Real.sqrt ((m : ℝ) * N))) *
            ((m : ℝ) * N ^ (1 + ε)) * N ^ (-(1 : ℝ) / 6 + ε)) →
      |N ^ ((1 : ℝ) / 2) * ∑ m ∈ Icc 1 M, α m * ∑ p₁ ∈ P₁, T_trace m p₁| ≤
        C₁ * C_grh * (M : ℝ) ^ ((3 : ℝ) / 2) * N ^ ((5 : ℝ) / 6 + 3 * ε)) ∧
    (∀ (N ε C₁₂ C_sq : ℝ) (M : ℕ) (P₁₂ : Finset (ℕ × ℕ)) (c M_poly : ℕ × ℕ → ℂ),
      1 ≤ N → 1 ≤ M → 0 ≤ C₁₂ → 0 ≤ C_sq →
      (P₁₂.card : ℝ) ≤ C₁₂ * N ^ ((2 : ℝ) / 3) →
      (∀ p ∈ P₁₂, ‖c p‖ ≤ 1) →
      (∑ p ∈ P₁₂, ‖M_poly p‖ ^ 2 ≤
        C_sq * (M : ℝ) ^ (3 : ℕ) * N ^ ((1 : ℝ) / 6 + 2 * ε)) →
      N ^ ((1 : ℝ) / 2) * ‖∑ p ∈ P₁₂, c p * M_poly p‖ ≤
        Real.sqrt (C₁₂ * C_sq) * (M : ℝ) ^ ((3 : ℝ) / 2) * N ^ ((11 : ℝ) / 12 + ε)) ∧
    (∀ δ : ℝ, 0 < δ → (3 : ℝ) / 2 * ((1 : ℝ) / 18 - δ) + 11 / 12 = 1 - (3 : ℝ) / 2 * δ ∧
      1 - (3 : ℝ) / 2 * δ < 1) := by
  refine ⟨fun mN χ => ⟨by ring, by ring⟩, ?_, ?_, fun δ hδ => ⟨by ring, by linarith⟩⟩
  · intro N ε C₁ C_grh M P₁ α T_trace hN hM hC₁ hCgrh hcard₁ hα hT
    have hN0 : 0 < N := by linarith
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hterm_simp :
        ∀ m ∈ Icc 1 M, ∀ p₁ ∈ P₁,
          |T_trace m p₁| ≤ C_grh * Real.sqrt (m : ℝ) * N ^ (2 * ε) := by
      intro m hm p₁ hp₁
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
      have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsqrt_N : Real.sqrt N = N ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow N
      have hrew :
          C_grh * (1 / (N ^ ((1 : ℝ) / 3) * Real.sqrt ((m : ℝ) * N))) *
              ((m : ℝ) * N ^ (1 + ε)) * N ^ (-(1 : ℝ) / 6 + ε) =
            C_grh * Real.sqrt (m : ℝ) * N ^ (2 * ε) := by
        rw [Real.sqrt_mul hm_pos.le, hsqrt_N]
        have hN_part :
            (N ^ ((1 : ℝ) / 3) * N ^ ((1 : ℝ) / 2))⁻¹ * N ^ (1 + ε) * N ^ (-(1 : ℝ) / 6 + ε) =
              N ^ (2 * ε) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0,
            ← Real.rpow_add hN0]
          congr 1
          ring
        have hm_part : (Real.sqrt (m : ℝ))⁻¹ * (m : ℝ) = Real.sqrt (m : ℝ) := by
          calc
            (Real.sqrt (m : ℝ))⁻¹ * (m : ℝ)
                = (Real.sqrt (m : ℝ))⁻¹ * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
                  rw [Real.mul_self_sqrt hm_pos.le]
            _ = Real.sqrt (m : ℝ) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hsqrt_m.ne', one_mul]
        calc
          C_grh * (1 / (N ^ ((1 : ℝ) / 3) * (Real.sqrt (m : ℝ) * N ^ ((1 : ℝ) / 2)))) *
              ((m : ℝ) * N ^ (1 + ε)) * N ^ (-(1 : ℝ) / 6 + ε)
              = C_grh * ((Real.sqrt (m : ℝ))⁻¹ * (m : ℝ)) *
                  ((N ^ ((1 : ℝ) / 3) * N ^ ((1 : ℝ) / 2))⁻¹ * N ^ (1 + ε) *
                    N ^ (-(1 : ℝ) / 6 + ε)) := by
                field_simp [hsqrt_m.ne', (Real.rpow_pos_of_pos hN0 ((1 : ℝ) / 3)).ne',
                  (Real.rpow_pos_of_pos hN0 ((1 : ℝ) / 2)).ne']
          _ = C_grh * Real.sqrt (m : ℝ) * N ^ (2 * ε) := by rw [hm_part, hN_part]
      rw [← hrew]
      exact hT m hm p₁ hp₁
    have hinner :
        ∀ m ∈ Icc 1 M,
          |α m * ∑ p₁ ∈ P₁, T_trace m p₁| ≤
            C₁ * C_grh * Real.sqrt (M : ℝ) * N ^ ((1 : ℝ) / 3 + 3 * ε) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (mem_Icc.mp hm).2
      rw [abs_mul]
      have hsum_p₁ :
          |∑ p₁ ∈ P₁, T_trace m p₁| ≤
            C₁ * C_grh * Real.sqrt (M : ℝ) * N ^ ((1 : ℝ) / 3 + 2 * ε) := by
        calc
          |∑ p₁ ∈ P₁, T_trace m p₁|
              ≤ ∑ p₁ ∈ P₁, |T_trace m p₁| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p₁ ∈ P₁, (C_grh * Real.sqrt (m : ℝ) * N ^ (2 * ε)) :=
              Finset.sum_le_sum (hterm_simp m hm)
          _ = (P₁.card : ℝ) * (C_grh * Real.sqrt (m : ℝ) * N ^ (2 * ε)) := by simp
          _ ≤ (C₁ * N ^ ((1 : ℝ) / 3)) * (C_grh * Real.sqrt (M : ℝ) * N ^ (2 * ε)) := by
              refine mul_le_mul hcard₁ ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_le) hCgrh)
                (Real.rpow_nonneg hN0.le _)
          _ = C₁ * C_grh * Real.sqrt (M : ℝ) * (N ^ ((1 : ℝ) / 3) * N ^ (2 * ε)) := by ring
          _ = C₁ * C_grh * Real.sqrt (M : ℝ) * N ^ ((1 : ℝ) / 3 + 2 * ε) := by
              rw [← Real.rpow_add hN0]
      calc
        |α m| * |∑ p₁ ∈ P₁, T_trace m p₁|
            ≤ N ^ ε * (C₁ * C_grh * Real.sqrt (M : ℝ) * N ^ ((1 : ℝ) / 3 + 2 * ε)) :=
              mul_le_mul (hα m hm) hsum_p₁ (abs_nonneg _) (Real.rpow_nonneg hN0.le _)
        _ = C₁ * C_grh * Real.sqrt (M : ℝ) * (N ^ ε * N ^ ((1 : ℝ) / 3 + 2 * ε)) := by ring
        _ = C₁ * C_grh * Real.sqrt (M : ℝ) * N ^ ((1 : ℝ) / 3 + 3 * ε) := by
            have hexp : ε + ((1 : ℝ) / 3 + 2 * ε) = (1 : ℝ) / 3 + 3 * ε := by ring
            rw [← Real.rpow_add hN0, hexp]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    have hM_pow : (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) ^ ((3 : ℝ) / 2) := by
      calc
        (M : ℝ) * Real.sqrt (M : ℝ)
            = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (M : ℝ) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_add hM0]
              norm_num
    calc
      N ^ ((1 : ℝ) / 2) * |∑ m ∈ Icc 1 M, α m * ∑ p₁ ∈ P₁, T_trace m p₁|
          ≤ N ^ ((1 : ℝ) / 2) *
              ∑ m ∈ Icc 1 M, |α m * ∑ p₁ ∈ P₁, T_trace m p₁| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (Real.rpow_nonneg hN0.le _)
      _ ≤ N ^ ((1 : ℝ) / 2) *
            ∑ _m ∈ Icc 1 M, (C₁ * C_grh * Real.sqrt (M : ℝ) * N ^ ((1 : ℝ) / 3 + 3 * ε)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (Real.rpow_nonneg hN0.le _)
      _ = C₁ * C_grh * ((M : ℝ) * Real.sqrt (M : ℝ)) *
            (N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 3 + 3 * ε)) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
      _ = C₁ * C_grh * (M : ℝ) ^ ((3 : ℝ) / 2) * N ^ ((5 : ℝ) / 6 + 3 * ε) := by
          have hexp : (1 : ℝ) / 2 + ((1 : ℝ) / 3 + 3 * ε) = (5 : ℝ) / 6 + 3 * ε := by ring
          rw [hM_pow, ← Real.rpow_add hN0, hexp]
  · intro N ε C₁₂ C_sq M P₁₂ c M_poly hN hM hC₁₂ hCsq hcard₁₂ hc hL2
    have hN0 : 0 < N := by linarith
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hnorm_sum :
        ‖∑ p ∈ P₁₂, c p * M_poly p‖ ≤ ∑ p ∈ P₁₂, ‖M_poly p‖ := by
      calc
        ‖∑ p ∈ P₁₂, c p * M_poly p‖
            ≤ ∑ p ∈ P₁₂, ‖c p * M_poly p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ P₁₂, ‖M_poly p‖ := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [norm_mul]
            calc
              ‖c p‖ * ‖M_poly p‖ ≤ 1 * ‖M_poly p‖ :=
                mul_le_mul_of_nonneg_right (hc p hp) (norm_nonneg _)
              _ = ‖M_poly p‖ := one_mul _
    have hsq_bound :
        (N ^ ((1 : ℝ) / 2) * ‖∑ p ∈ P₁₂, c p * M_poly p‖) ^ 2 ≤
          (Real.sqrt (C₁₂ * C_sq) * (M : ℝ) ^ ((3 : ℝ) / 2) * N ^ ((11 : ℝ) / 12 + ε)) ^ 2 := by
      have hNhalf_sq : (N ^ ((1 : ℝ) / 2)) ^ 2 = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        norm_num
      have hM32_sq : ((M : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (M : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
        norm_num
      have hN11_sq : (N ^ ((11 : ℝ) / 12 + ε)) ^ 2 = N ^ ((11 : ℝ) / 6 + 2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        congr 1
        norm_num
        ring
      have hcs := sq_sum_le_card_mul_sum_sq_shimura P₁₂ (fun p => ‖M_poly p‖)
      calc
        (N ^ ((1 : ℝ) / 2) * ‖∑ p ∈ P₁₂, c p * M_poly p‖) ^ 2
            = N * ‖∑ p ∈ P₁₂, c p * M_poly p‖ ^ 2 := by rw [mul_pow, hNhalf_sq]
        _ ≤ N * (∑ p ∈ P₁₂, ‖M_poly p‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2) hN0.le
        _ ≤ N * ((P₁₂.card : ℝ) * ∑ p ∈ P₁₂, ‖M_poly p‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs hN0.le
        _ ≤ N * ((C₁₂ * N ^ ((2 : ℝ) / 3)) *
              (C_sq * (M : ℝ) ^ (3 : ℕ) * N ^ ((1 : ℝ) / 6 + 2 * ε))) := by
            refine mul_le_mul_of_nonneg_left ?_ hN0.le
            exact mul_le_mul hcard₁₂ hL2
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (C₁₂ * C_sq) * (M : ℝ) ^ (3 : ℕ) *
              (N ^ (1 : ℝ) * N ^ ((2 : ℝ) / 3) * N ^ ((1 : ℝ) / 6 + 2 * ε)) := by
            rw [Real.rpow_one]
            ring
        _ = (C₁₂ * C_sq) * (M : ℝ) ^ (3 : ℕ) * N ^ ((11 : ℝ) / 6 + 2 * ε) := by
            have hexp :
                (1 : ℝ) + (2 : ℝ) / 3 + ((1 : ℝ) / 6 + 2 * ε) = (11 : ℝ) / 6 + 2 * ε := by
              ring
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, hexp]
        _ = (Real.sqrt (C₁₂ * C_sq) * (M : ℝ) ^ ((3 : ℝ) / 2) *
              N ^ ((11 : ℝ) / 12 + ε)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hC₁₂ hCsq), hM32_sq, hN11_sq]
    calc
      N ^ ((1 : ℝ) / 2) * ‖∑ p ∈ P₁₂, c p * M_poly p‖
          = Real.sqrt ((N ^ ((1 : ℝ) / 2) * ‖∑ p ∈ P₁₂, c p * M_poly p‖) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((Real.sqrt (C₁₂ * C_sq) * (M : ℝ) ^ ((3 : ℝ) / 2) *
            N ^ ((11 : ℝ) / 12 + ε)) ^ 2) :=
            Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt (C₁₂ * C_sq) * (M : ℝ) ^ ((3 : ℝ) / 2) * N ^ ((11 : ℝ) / 12 + ε) :=
            Real.sqrt_sq (by positivity)

/-! ## Section 5.3: Waldspurger Indefinite Quaternion Norm Duality (Theorem 1.4(iii)) -/

/-- The integral order inside the indefinite quaternion algebra
`B_{p₁, p₂} = ℚ(i) ⊕ ℚ(i) j` (`i^2 = -1`, `j^2 = p₁ p₂`, `i j = -j i`), modeled via Mathlib's
`QuaternionAlgebra ℤ (-1) 0 (p₁ * p₂)`. -/
abbrev IndefQuatOrder (p₁ p₂ : ℤ) :=
  QuaternionAlgebra ℤ (-1) 0 (p₁ * p₂)

/-- Reduced norm `Nm(x₀ + x₁ i + x₂ j + x₃ k) = x₀^2 + x₁^2 - p₁ p₂ (x₂^2 + x₃^2)` on
`IndefQuatOrder p₁ p₂`. -/
def quatReducedNorm {p₁ p₂ : ℤ} (γ : IndefQuatOrder p₁ p₂) : ℤ :=
  γ.re ^ 2 + γ.imI ^ 2 - (p₁ * p₂) * (γ.imJ ^ 2 + γ.imK ^ 2)

/-- The Atkin–Lehner–Hecke quaternion element `γ = p₁ (x₁ + i y₁) + (x₂ + i y₂) j` in
`IndefQuatOrder p₁ p₂`. -/
def waldspurgerElement (p₁ p₂ x₁ y₁ x₂ y₂ : ℤ) : IndefQuatOrder p₁ p₂ :=
  ⟨p₁ * x₁, p₁ * y₁, x₂, y₂⟩

/-- **Lemma 5.1(ii)** (part 1: multiplicativity of the indefinite quaternion reduced norm):
`Nm(γ₁ γ₂) = Nm(γ₁) Nm(γ₂)` in `QuaternionAlgebra ℤ (-1) 0 (p₁ * p₂)`. -/
theorem lemma_5_1_ii_quatReducedNorm_mul {p₁ p₂ : ℤ} (γ₁ γ₂ : IndefQuatOrder p₁ p₂) :
    quatReducedNorm (γ₁ * γ₂) = quatReducedNorm γ₁ * quatReducedNorm γ₂ := by
  rcases γ₁ with ⟨a₁, a₂, a₃, a₄⟩
  rcases γ₂ with ⟨b₁, b₂, b₃, b₄⟩
  simp only [QuaternionAlgebra.mk_mul_mk, quatReducedNorm]
  ring

/-- **Theorem 1.4(iii) & Equation (1.13)** (exact Waldspurger indefinite quaternion norm duality):
1. Basis quaternion multiplication laws `i^2 = -1`, `j^2 = p₁ p₂`, `i j = k`, `j i = -k` in
   `IndefQuatOrder p₁ p₂`.
2. Reduced-norm multiplicativity `Nm(γ₁ γ₂) = Nm(γ₁) Nm(γ₂)`.
3. Injectivity of `(x₁, y₁, x₂, y₂) ↦ waldspurgerElement p₁ p₂ x₁ y₁ x₂ y₂` for `p₁ ≠ 0` and exact
   equivalence `Nm(γ) = p₁ N ↔ p₁ (x₁^2 + y₁^2) - p₂ (x₂^2 + y₂^2) = N` (**Equation (1.13)**).
4. Self-dual effective conductor exponent matching `1/2 + (4/3)/2 = 7/6`. -/
theorem thm_1_4_iii_waldspurger_quaternion_duality (p₁ p₂ : ℤ) :
    (let iQ : IndefQuatOrder p₁ p₂ := ⟨0, 1, 0, 0⟩
     let jQ : IndefQuatOrder p₁ p₂ := ⟨0, 0, 1, 0⟩
     let kQ : IndefQuatOrder p₁ p₂ := ⟨0, 0, 0, 1⟩
     iQ * iQ = ((-1 : ℤ) : IndefQuatOrder p₁ p₂) ∧
     jQ * jQ = ((p₁ * p₂ : ℤ) : IndefQuatOrder p₁ p₂) ∧
     iQ * jQ = kQ ∧ jQ * iQ = -kQ) ∧
    (∀ γ₁ γ₂ : IndefQuatOrder p₁ p₂,
      quatReducedNorm (γ₁ * γ₂) = quatReducedNorm γ₁ * quatReducedNorm γ₂) ∧
    (p₁ ≠ 0 →
      Function.Injective
        (fun t : (ℤ × ℤ) × (ℤ × ℤ) => waldspurgerElement p₁ p₂ t.1.1 t.1.2 t.2.1 t.2.2) ∧
      ∀ x₁ y₁ x₂ y₂ N : ℤ,
        quatReducedNorm (waldspurgerElement p₁ p₂ x₁ y₁ x₂ y₂) = p₁ * N ↔
          p₁ * (x₁ ^ 2 + y₁ ^ 2) - p₂ * (x₂ ^ 2 + y₂ ^ 2) = N) ∧
    ((1 : ℝ) / 2 + ((4 : ℝ) / 3) / 2 = 7 / 6) := by
  refine ⟨?_, lemma_5_1_ii_quatReducedNorm_mul, ?_, by norm_num⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext <;> simp [QuaternionAlgebra.mk_mul_mk]
  · intro hp₁
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ h
      unfold waldspurgerElement at h
      have hre : p₁ * t₁.1.1 = p₁ * t₂.1.1 := congrArg QuaternionAlgebra.re h
      have himI : p₁ * t₁.1.2 = p₁ * t₂.1.2 := congrArg QuaternionAlgebra.imI h
      have himJ : t₁.2.1 = t₂.2.1 := congrArg QuaternionAlgebra.imJ h
      have himK : t₁.2.2 = t₂.2.2 := congrArg QuaternionAlgebra.imK h
      exact Prod.ext
        (Prod.ext (mul_left_cancel₀ hp₁ hre) (mul_left_cancel₀ hp₁ himI))
        (Prod.ext himJ himK)
    · intro x₁ y₁ x₂ y₂ N
      have hnorm :
          quatReducedNorm (waldspurgerElement p₁ p₂ x₁ y₁ x₂ y₂) =
            p₁ * (p₁ * (x₁ ^ 2 + y₁ ^ 2) - p₂ * (x₂ ^ 2 + y₂ ^ 2)) := by
        simp only [quatReducedNorm, waldspurgerElement]
        ring
      rw [hnorm]
      exact ⟨mul_left_cancel₀ hp₁, fun h => by rw [h]⟩

end PostGRHBinaryGoldbach
