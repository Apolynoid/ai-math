module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Odd-Character `𝔽_{p₀}ˣ` Zero-Aliasing, Fractional-Interval Class-Number Towers, and `{3, 7}`

This module formalizes **Theorem 1.1(i)–(ii)** of
`paper_odd_characters_class_numbers_single_log.tex`:

* **Theorem 1.1(i)** (`thm_1_1_i_zero_aliasing_and_odd_character_energy`, Laws `478`–`486`):
  zero-aliasing equivalences on odd `1 ≤ u, v < 2 p₀` (`p₀` odd: `p₀ ∣ u + v ↔ u + v = 2 p₀`
  and `(p₀ : ℤ) ∣ (u - v) ↔ u = v`), the `p₀`-independent difference-norm cancellation identity
  `(U₂ - U₂^2 / p₀) + 2 (U₂^2 / p₀) + (U₂ / V₁)^2 (V₁ - V₁^2 / p₀) = U₂ (1 + U₂ / V₁)`, the exact
  Gauss–Mellin odd-character second-moment Goldbach positivity criterion
  `0 < R_ord ↔ 2 E_minus < V₁ ↔ E_minus - E_plus < V₁^2 / (p₀ - 1)`, and the Cauchy–Schwarz
  asymmetric variational reflection ceiling.
* **Theorem 1.1(ii)** (`thm_1_1_ii_eisenstein_seventh_interval_and_uniqueness`, Laws `487`–`489`):
  primitive cube root `ω = exp(2π i / 3) ∈ ℂ` (`ω^3 = 1`, `ω ≠ 1`, `1 + ω + ω^2 = 0`), seventh-
  interval twist extinction `ζ - χ₂(1 + ζ⁻¹) = 0` at `χ₂ = -1` iff `ζ^2 + ζ + 1 = 0` (annihilating
  both nontrivial cubic twists `ζ ∈ {ω, ω^2}` simultaneously at `p₀ ≡ 3 (mod 8)`), nonsingular
  `2 × 2` Eisenstein circulant determinant `(ω^2 - ω^4)^2 = -3 ≠ 0` with closed-form linear
  inversion, and the `{3, 7}` prime twist-extinction uniqueness theorem
  `(q ∣ 2^3 - 1 ∨ q ∣ 2^3 + 1) ↔ (q = 3 ∨ q = 7)`.
-/

@[expose] public section

open Finset

namespace OddCharSingleLog

/-! ## Section 2.1: Theorem 1.1(i) — `𝔽_{p₀}ˣ` Zero-Aliasing and Odd-Character Energy Criterion -/

/-- **Theorem 1.1(i)** (`07ZZZZZZO`–`07ZZZZZZV`, Laws `478`–`486`):
1. Exact `𝔽_{p₀}ˣ` zero-aliasing for odd `1 ≤ u, v < 2 p₀` (`p₀` odd):
   `p₀ ∣ u + v ↔ u + v = 2 p₀`, and `(p₀ : ℤ) ∣ ((u : ℤ) - (v : ℤ)) ↔ u = v`.
2. Asymptotic `p₀`-independent difference-norm identity (`Eq. (7.570)`):
   `(U₂ - U₂^2 / p₀) + 2(U₂^2 / p₀) + (U₂ / V₁)^2 (V₁ - V₁^2 / p₀) = U₂ (1 + U₂ / V₁)`.
3. Exact Gauss–Mellin odd-character energy criterion (`Eqs. (7.573)–(7.576)`): whenever
   `1 < p₀`, `2 E_minus = V₁ - R_ord`, and `2 (V₁^2 / (p₀ - 1) + E_plus) = V₁ + R_ord`, one has
   `E_minus + E_plus + V₁^2 / (p₀ - 1) = V₁` and
   `(0 < R_ord ↔ 2 * E_minus < V₁) ∧ (0 < R_ord ↔ E_minus - E_plus < V₁ ^ 2 / (p₀ - 1))`.
4. Asymmetric variational reflection ceiling (`Eq. (7.579)`):
   `(∑ i ∈ s, wA i * wB i)^2 ≤ (∑ i ∈ s, wA i ^ 2) * (∑ i ∈ s, wB i ^ 2)`. -/
theorem thm_1_1_i_zero_aliasing_and_odd_character_energy :
    (∀ p₀ u v : ℕ,
      p₀ % 2 = 1 → u % 2 = 1 → v % 2 = 1 →
      1 ≤ u → u < 2 * p₀ → 1 ≤ v → v < 2 * p₀ →
      ((p₀ ∣ u + v ↔ u + v = 2 * p₀) ∧
       (((p₀ : ℤ) ∣ ((u : ℤ) - (v : ℤ))) ↔ u = v))) ∧
    (∀ p₀ U₂ V₁ : ℝ, p₀ ≠ 0 → V₁ ≠ 0 →
      (U₂ - U₂ ^ 2 / p₀) + 2 * (U₂ ^ 2 / p₀) + (U₂ / V₁) ^ 2 * (V₁ - V₁ ^ 2 / p₀) =
        U₂ * (1 + U₂ / V₁)) ∧
    (∀ p₀ V₁ R_ord E_minus E_plus : ℝ,
      1 < p₀ →
      2 * E_minus = V₁ - R_ord →
      2 * (V₁ ^ 2 / (p₀ - 1) + E_plus) = V₁ + R_ord →
      E_minus + E_plus + V₁ ^ 2 / (p₀ - 1) = V₁ ∧
      (0 < R_ord ↔ 2 * E_minus < V₁) ∧
      (0 < R_ord ↔ E_minus - E_plus < V₁ ^ 2 / (p₀ - 1))) ∧
    (∀ (s : Finset ℕ) (wA wB : ℕ → ℝ),
      (∑ i ∈ s, wA i * wB i) ^ 2 ≤
        (∑ i ∈ s, (wA i) ^ 2) * (∑ i ∈ s, (wB i) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₀ u v hp0 hu hv hu1 hu2 hv1 hv2
    refine ⟨?_, ?_⟩
    · refine ⟨fun hdvd => ?_, fun heq => ⟨2, by rw [heq, mul_comm]⟩⟩
      rcases hdvd with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hk_lt4 : k < 4 := by
        by_contra hge4
        have h4 : 4 * p₀ ≤ p₀ * k := by
          rw [mul_comm p₀ k]
          exact Nat.mul_le_mul_right p₀ (by omega)
        omega
      have hev : (u + v) % 2 = 0 := by omega
      have hkp : (p₀ * k) % 2 = k % 2 := by
        rw [Nat.mul_mod, hp0, one_mul, Nat.mod_mod]
      have hk_ev : k % 2 = 0 := by rw [← hkp, ← hk, hev]
      have hk2 : k = 2 := by omega
      rw [hk, hk2]
      ring
    · refine ⟨fun hdvd => ?_, fun heq => by rw [heq, sub_self]; exact dvd_zero _⟩
      rcases hdvd with ⟨k, hk⟩
      have hpZ_pos : (0 : ℤ) < (p₀ : ℤ) := by omega
      have hk_gt : -2 < k := by
        by_contra hle
        have hbig : (p₀ : ℤ) * k ≤ (p₀ : ℤ) * (-2) :=
          mul_le_mul_of_nonneg_left (by omega) hpZ_pos.le
        omega
      have hk_lt : k < 2 := by
        by_contra hge
        have hbig : (p₀ : ℤ) * 2 ≤ (p₀ : ℤ) * k :=
          mul_le_mul_of_nonneg_left (by omega) hpZ_pos.le
        omega
      have hdiff_ev : (((u : ℤ) - (v : ℤ)) % 2) = 0 := by omega
      rcases (by omega : k = -1 ∨ k = 0 ∨ k = 1) with rfl | rfl | rfl
      · exfalso
        rw [mul_neg_one] at hk
        omega
      · rw [mul_zero] at hk
        omega
      · exfalso
        rw [mul_one] at hk
        omega
  · intro p₀ U₂ V₁ hp0 hV1
    field_simp [hp0, hV1]
    ring
  · intro p₀ V₁ R_ord E_minus E_plus hp0 hodd heven
    refine ⟨by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · intro s wA wB
    exact Finset.sum_mul_sq_le_sq_mul_sq s wA wB

/-! ## Section 2.2: Theorem 1.1(ii) — Eisenstein Seventh-Interval Tower & `{3, 7}` Uniqueness -/

/-- Primitive cube root of unity `ω = exp(2π i / 3) ∈ ℂ`. -/
noncomputable def eisensteinOmega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `ω^3 = 1`. -/
theorem eisensteinOmega_pow_three : eisensteinOmega ^ 3 = 1 := by
  unfold eisensteinOmega
  rw [← Complex.exp_natCast_mul]
  have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
      2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_two_pi_mul_I]

/-- `ω ≠ 1`. -/
theorem eisensteinOmega_ne_one : eisensteinOmega ≠ 1 := by
  unfold eisensteinOmega
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero
  have h3k : ((3 * k : ℤ) : ℂ) = (1 : ℤ) := by
    apply mul_left_cancel₀ hpi
    push_cast
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * (3 * (k : ℂ))
          = 3 * ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by ring
      _ = 3 * (2 * (Real.pi : ℂ) * Complex.I / 3) := by rw [← hk]
      _ = (2 * (Real.pi : ℂ) * Complex.I) * 1 := by ring
  have hint : 3 * k = 1 := Int.cast_injective h3k
  omega

/-- Cyclotomic relation `1 + ω + ω^2 = 0`. -/
theorem eisensteinOmega_cyclotomic :
    1 + eisensteinOmega + eisensteinOmega ^ 2 = 0 := by
  have hfac :
      (eisensteinOmega - 1) * (1 + eisensteinOmega + eisensteinOmega ^ 2) = 0 := by
    calc
      (eisensteinOmega - 1) * (1 + eisensteinOmega + eisensteinOmega ^ 2)
          = eisensteinOmega ^ 3 - 1 := by ring
      _ = 0 := by rw [eisensteinOmega_pow_three, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr eisensteinOmega_ne_one)

/-- Non-vanishing square of the `2 × 2` Eisenstein circulant determinant:
`(ω^2 - ω^4)^2 = -3 ≠ 0`. -/
theorem eisenstein_circulant_det_sq :
    (eisensteinOmega ^ 2 - eisensteinOmega ^ 4) ^ 2 = -3 ∧
    eisensteinOmega ^ 2 - eisensteinOmega ^ 4 ≠ 0 := by
  have h3 : eisensteinOmega ^ 3 = 1 := eisensteinOmega_pow_three
  have hcyc : 1 + eisensteinOmega + eisensteinOmega ^ 2 = 0 := eisensteinOmega_cyclotomic
  have h4 : eisensteinOmega ^ 4 = eisensteinOmega := by
    calc
      eisensteinOmega ^ 4 = eisensteinOmega ^ 3 * eisensteinOmega := by ring
      _ = eisensteinOmega := by rw [h3, one_mul]
  have hsq : (eisensteinOmega ^ 2 - eisensteinOmega ^ 4) ^ 2 = -3 := by
    rw [h4]
    calc
      (eisensteinOmega ^ 2 - eisensteinOmega) ^ 2
          = eisensteinOmega ^ 4 - 2 * eisensteinOmega ^ 3 + eisensteinOmega ^ 2 := by ring
      _ = (1 + eisensteinOmega + eisensteinOmega ^ 2) - 3 := by rw [h4, h3]; ring
      _ = -3 := by rw [hcyc, zero_sub]
  refine ⟨hsq, fun h0 => ?_⟩
  rw [h0, zero_pow (by decide)] at hsq
  norm_num at hsq

/-- **Theorem 1.1(ii)** (`07ZZZZZZW`–`07ZZZZZZY`, Laws `487`–`489`):
1. Primitive cube root cyclotomy: `ω^3 = 1`, `ω ≠ 1`, and `1 + ω + ω^2 = 0`.
2. Seventh-interval twist-extinction equivalence (`Law 487`): for any `ζ ∈ ℂˣ`,
   `ζ - (-1) * (1 + ζ⁻¹) = 0 ↔ ζ^2 + ζ + 1 = 0`, vanishing simultaneously for both nontrivial
   cubic twists `ζ = ω` and `ζ = ω^2` when `χ(2) = -1` (`p₀ ≡ 3 (mod 8)`).
3. Nonsingular `2 × 2` Eisenstein circulant inversion (`Law 488`): `(ω^2 - ω^4)^2 = -3 ≠ 0`, and
   `y₁ = ω x₁ + ω^2 x₂`, `y₂ = ω^2 x₁ + ω x₂` uniquely recovers `x₁, x₂`.
4. `{3, 7}` Prime Twist-Extinction Uniqueness (`Law 489`): for any prime `q : ℕ`,
   `(q ∣ 2^3 - 1 ∨ q ∣ 2^3 + 1) ↔ (q = 3 ∨ q = 7)`. -/
theorem thm_1_1_ii_eisenstein_seventh_interval_and_uniqueness :
    (eisensteinOmega ^ 3 = 1 ∧ eisensteinOmega ≠ 1 ∧
      1 + eisensteinOmega + eisensteinOmega ^ 2 = 0) ∧
    ((∀ ζ : ℂ, ζ ≠ 0 → (ζ - (-1 : ℂ) * (1 + ζ⁻¹) = 0 ↔ ζ ^ 2 + ζ + 1 = 0)) ∧
      eisensteinOmega - (-1 : ℂ) * (1 + eisensteinOmega⁻¹) = 0 ∧
      eisensteinOmega ^ 2 - (-1 : ℂ) * (1 + (eisensteinOmega ^ 2)⁻¹) = 0) ∧
    ((eisensteinOmega ^ 2 - eisensteinOmega ^ 4) ^ 2 = -3 ∧
      ∀ x₁ x₂ y₁ y₂ : ℂ,
        y₁ = eisensteinOmega * x₁ + eisensteinOmega ^ 2 * x₂ →
        y₂ = eisensteinOmega ^ 2 * x₁ + eisensteinOmega * x₂ →
        x₁ = (eisensteinOmega * y₁ - eisensteinOmega ^ 2 * y₂) /
              (eisensteinOmega ^ 2 - eisensteinOmega ^ 4) ∧
        x₂ = (eisensteinOmega * y₂ - eisensteinOmega ^ 2 * y₁) /
              (eisensteinOmega ^ 2 - eisensteinOmega ^ 4)) ∧
    (∀ q : ℕ, q.Prime → ((q ∣ 2 ^ 3 - 1 ∨ q ∣ 2 ^ 3 + 1) ↔ (q = 3 ∨ q = 7))) := by
  have hω0 : eisensteinOmega ≠ 0 := by
    intro h0
    have h3 := eisensteinOmega_pow_three
    rw [h0, zero_pow (by decide)] at h3
    exact zero_ne_one h3
  have hcyc := eisensteinOmega_cyclotomic
  have h3 := eisensteinOmega_pow_three
  have hext : ∀ ζ : ℂ, ζ ≠ 0 → (ζ - (-1 : ℂ) * (1 + ζ⁻¹) = 0 ↔ ζ ^ 2 + ζ + 1 = 0) := by
    intro ζ hζ
    have hmul : ζ * (ζ - (-1 : ℂ) * (1 + ζ⁻¹)) = ζ ^ 2 + ζ + 1 := by
      calc
        ζ * (ζ - (-1 : ℂ) * (1 + ζ⁻¹)) = ζ ^ 2 + ζ + ζ * ζ⁻¹ := by ring
        _ = ζ ^ 2 + ζ + 1 := by rw [mul_inv_cancel₀ hζ]
    rw [← hmul, mul_eq_zero]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left hζ⟩
  refine ⟨⟨h3, eisensteinOmega_ne_one, hcyc⟩, ⟨hext, ?_, ?_⟩, ?_, ?_⟩
  · rw [hext eisensteinOmega hω0]
    linear_combination hcyc
  · rw [hext (eisensteinOmega ^ 2) (pow_ne_zero 2 hω0)]
    calc
      (eisensteinOmega ^ 2) ^ 2 + eisensteinOmega ^ 2 + 1
          = eisensteinOmega ^ 3 * eisensteinOmega + eisensteinOmega ^ 2 + 1 := by ring
      _ = 1 + eisensteinOmega + eisensteinOmega ^ 2 := by rw [h3]; ring
      _ = 0 := hcyc
  · rcases eisenstein_circulant_det_sq with ⟨hdet_sq, hdet_ne⟩
    refine ⟨hdet_sq, fun x₁ x₂ y₁ y₂ hy₁ hy₂ => ⟨?_, ?_⟩⟩
    · rw [hy₁, hy₂, eq_div_iff hdet_ne]
      ring
    · rw [hy₁, hy₂, eq_div_iff hdet_ne]
      ring
  · intro q hq
    constructor
    · rintro (h7 | h9)
      · have hle : q ≤ 7 := Nat.le_of_dvd (by decide) h7
        have hge : 2 ≤ q := hq.two_le
        right
        interval_cases q <;> revert h7 hq <;> decide
      · have hle : q ≤ 9 := Nat.le_of_dvd (by decide) h9
        have hge : 2 ≤ q := hq.two_le
        left
        interval_cases q <;> revert h9 hq <;> decide
    · rintro (rfl | rfl) <;> decide

end OddCharSingleLog
