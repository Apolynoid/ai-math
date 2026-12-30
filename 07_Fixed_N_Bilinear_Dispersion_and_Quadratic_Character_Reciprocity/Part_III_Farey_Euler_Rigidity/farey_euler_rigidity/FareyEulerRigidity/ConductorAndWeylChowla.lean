module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Total `GL₁` Analytic Conductor Conservation, Jet Coherence, and `U³ ↔` Chowla Duality

This module formalizes **Theorem 1.2(i)–(ii)** of
`paper_sub_sqrt_farey_conductor_euler_rigidity.tex`:

* **Theorem 1.2(i)** (`thm_1_2_i_bezout_reciprocity_and_conductor_conservation`, `07ZZZZZZP`
  Eqs. `(7.499)`–`(7.500)`): exact Bézout fractional reciprocity
  `(A u_q) / p = -(A v_p) / q + A / (p q)` in `ℚ` whenever `q u_q + p v_p = 1`, rank-`1`
  constant-`2` Lagrange decoupling `2(x^2 + y^2) - (x + y)^2 = (x - y)^2`, and total `GL₁`
  analytic conductor conservation `C_tot(k, a, b; M) = (k a) · (N₀ b / (k a M)) = N₀ b / M` with
  stationary-phase barrier `M ≤ √(C_tot · M)` for all `M ≤ √N₀` and `b ≥ 1`.
* **Theorem 1.2(ii)** (`thm_1_2_ii_jet_coherence_chirp_barrier_and_weyl_chowla`,
  `07ZZZZZZZH`–`07ZZZZZZZI` Eqs. `(7.553)`–`(7.558)`): arbitrary-`d` geometric jet telescoping
  `(m₀ + h) ∑_{j=0}^d m₀^{d-j}(-h)^j + (-h)^{d+1} = m₀^{d+1}`, quadratic Weyl coherence window
  `M ≤ M^4 / N₀` across `N₀^{1/3} ≤ M`, `U³ → U²` chirp linearization `H`-independent AM–GM floor
  `(1 / √H + √(α₂ H))^2 ≥ 4 √α₂` (evaluating to `4` at `α₂ = 1`), quadratic Weyl difference
  linearization `Δ_b Δ_a(h^2) = 2 a b`, and exact short-window quadratic Weyl mean-square
  decomposition into diagonal `H` plus off-diagonal 2-point binary Chowla correlations.
-/

@[expose] public section

open Finset

namespace FareyEulerRigidity

/-! ## Section 3.1: Theorem 1.2(i) — Bézout Reciprocity & Total `GL₁` Conductor Conservation -/

/-- Finite arithmetic modulus `q_fin(k, a) = k a` produced after Bézout denominator flip. -/
noncomputable def finiteConductor (k a : ℝ) : ℝ :=
  k * a

/-- Archimedean stationary-phase height `T_∞(k, a, b; M) = N₀ b / (k a M)` of `e(N₀ b / (p k a))`
on `p ∈ (M, 2 M]`. -/
noncomputable def archimedeanHeight (N₀ b k a M : ℝ) : ℝ :=
  (N₀ * b) / (k * a * M)

/-- **Theorem 1.2(i)** (`07ZZZZZZP` Eqs. `(7.499)`–`(7.500)`):
1. Exact Bézout fractional reciprocity in `ℚ`: whenever `q * u_q + p * v_p = 1` in `ℤ` with
   `p ≠ 0` and `q ≠ 0`, `(A * u_q : ℚ) / p = -(A * v_p : ℚ) / q + (A : ℚ) / (p * q)`.
2. Rank-`1` constant-`2` Lagrange decoupling: `2 (x^2 + y^2) - (x + y)^2 = (x - y)^2 ≥ 0`.
3. Total `GL₁` analytic conductor conservation: for all `k ≠ 0`, `a ≠ 0`, `M > 0`, `N₀ > 0`, and
   `b ≥ 1`, `finiteConductor k a * archimedeanHeight N₀ b k a M = (N₀ * b) / M` (invariant of
   `(k, a)`), and `M ≤ √N₀ → M ≤ √((finiteConductor k a * archimedeanHeight N₀ b k a M) * M)`. -/
theorem thm_1_2_i_bezout_reciprocity_and_conductor_conservation :
    (∀ p q u_q v_p A : ℤ,
      p ≠ 0 → q ≠ 0 → q * u_q + p * v_p = 1 →
      ((A * u_q : ℤ) : ℚ) / (p : ℚ) =
        -((A * v_p : ℤ) : ℚ) / (q : ℚ) + (A : ℚ) / ((p : ℚ) * (q : ℚ))) ∧
    (∀ x y : ℝ, 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 ∧
      0 ≤ 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2) ∧
    (∀ N₀ b k a M : ℝ,
      0 < N₀ → 1 ≤ b → k ≠ 0 → a ≠ 0 → 0 < M →
      finiteConductor k a * archimedeanHeight N₀ b k a M = (N₀ * b) / M ∧
      (M ≤ Real.sqrt N₀ →
        M ≤ Real.sqrt ((finiteConductor k a * archimedeanHeight N₀ b k a M) * M))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q u_q v_p A hp hq hbez
    have hpQ : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
    have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hbezQ : (q : ℚ) * (u_q : ℚ) + (p : ℚ) * (v_p : ℚ) = 1 := by
      exact_mod_cast hbez
    push_cast
    field_simp [hpQ, hqQ]
    linear_combination (A : ℚ) * hbezQ
  · intro x y
    refine ⟨by ring, ?_⟩
    have h : 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 := by ring
    rw [h]
    exact sq_nonneg _
  · intro N₀ b k a M hN₀ hb hk ha hM
    unfold finiteConductor archimedeanHeight
    have hinv : (k * a) * ((N₀ * b) / (k * a * M)) = (N₀ * b) / M := by
      field_simp [hk, ha, hM.ne']
    refine ⟨hinv, fun hM_le => ?_⟩
    rw [hinv, div_mul_cancel₀ _ hM.ne']
    have hNb : N₀ ≤ N₀ * b := le_mul_of_one_le_right hN₀.le hb
    exact le_trans hM_le (Real.sqrt_le_sqrt hNb)

/-! ## Section 3.2: Theorem 1.2(ii) — Jet Coherence, Chirp Barrier, and `U³ ↔` Chowla Duality -/

/-- Standard unit-circle exponential `e(θ) = exp(2π i θ)`. -/
noncomputable def unitExp (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

private lemma unitExp_sub (α β : ℝ) :
    unitExp α * starRingEnd ℂ (unitExp β) = unitExp (α - β) := by
  unfold unitExp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- **Theorem 1.2(ii)** (`07ZZZZZZZH` Law 407 & `07ZZZZZZZI` Laws 410–412,
Eqs. `(7.553)`–`(7.558)`):
1. Arbitrary-`d` geometric jet telescoping:
   `(m₀ + h) ∑_{j=0}^d m₀^{d - j} (-h)^j + (-h)^{d + 1} = m₀^{d + 1}`.
2. Quadratic Weyl coherence window across Gate B: `0 < N₀ → N₀ ≤ M^3 → M ≤ M^4 / N₀`.
3. `U³ → U²` chirp linearization `H`-independent AM–GM floor: for `H > 0` and `α₂ ≥ 0`,
   `4 √α₂ ≤ (1 / √H + √(α₂ H))^2` (saturating at `4` when `α₂ = 1`).
4. Quadratic Weyl difference linearization: `(h + a)^2 - h^2 = 2 a h + a^2` and
   `(2 a(h + b) + a^2) - (2 a h + a^2) = 2 a b`.
5. Exact short-window quadratic Weyl energy decomposition into diagonal `H` plus off-diagonal
   2-point binary Chowla parity correlations `λ(x + h₁) λ(x + h₂)`. -/
theorem thm_1_2_ii_jet_coherence_chirp_barrier_and_weyl_chowla :
    (∀ (d : ℕ) (m₀ h : ℝ),
      (m₀ + h) * (∑ j ∈ range (d + 1), m₀ ^ (d - j) * (-h) ^ j) + (-h) ^ (d + 1) =
        m₀ ^ (d + 1)) ∧
    (∀ N₀ M : ℝ, 0 < N₀ → 0 ≤ M → N₀ ≤ M ^ 3 → M ≤ M ^ 4 / N₀) ∧
    (∀ H α₂ : ℝ, 0 < H → 0 ≤ α₂ →
      4 * Real.sqrt α₂ ≤ (1 / Real.sqrt H + Real.sqrt (α₂ * H)) ^ 2) ∧
    (∀ h a b : ℝ,
      (h + a) ^ 2 - h ^ 2 = 2 * a * h + a ^ 2 ∧
      (2 * a * (h + b) + a ^ 2) - (2 * a * h + a ^ 2) = 2 * a * b) ∧
    (∀ (H : ℕ) (lamSeq : ℕ → ℝ) (P : ℕ → ℝ),
      (∀ h ∈ range H, lamSeq h ^ 2 = 1) →
      (∑ h ∈ range H, (lamSeq h : ℂ) * unitExp (P h)) *
        starRingEnd ℂ (∑ h ∈ range H, (lamSeq h : ℂ) * unitExp (P h)) =
      (H : ℂ) +
        ∑ h₁ ∈ range H, ∑ h₂ ∈ (range H).erase h₁,
          ((lamSeq h₁ * lamSeq h₂ : ℝ) : ℂ) * unitExp (P h₁ - P h₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d m₀ h
    induction d with
    | zero => simp
    | succ d ih =>
        have hsum :
            (∑ j ∈ range (d + 2), m₀ ^ (d + 1 - j) * (-h) ^ j) =
              m₀ * (∑ j ∈ range (d + 1), m₀ ^ (d - j) * (-h) ^ j) + (-h) ^ (d + 1) := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          have hsub : d + 1 - j = (d - j) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hsum]
        calc
          (m₀ + h) * (m₀ * (∑ j ∈ range (d + 1), m₀ ^ (d - j) * (-h) ^ j) + (-h) ^ (d + 1)) +
              (-h) ^ (d + 2)
              = m₀ * ((m₀ + h) * (∑ j ∈ range (d + 1), m₀ ^ (d - j) * (-h) ^ j) +
                  (-h) ^ (d + 1)) +
                h * (-h) ^ (d + 1) + (-h) ^ (d + 2) := by ring
          _ = m₀ * m₀ ^ (d + 1) + h * (-h) ^ (d + 1) + (-h) ^ (d + 2) := by rw [ih]
          _ = m₀ ^ (d + 2) := by rw [pow_succ (-h) (d + 1), pow_succ m₀ (d + 1)]; ring
  · intro N₀ M hN₀ hM hcube
    rw [le_div_iff₀ hN₀]
    have hmul : M * N₀ ≤ M * M ^ 3 := mul_le_mul_of_nonneg_left hcube hM
    linarith [show M * M ^ 3 = M ^ 4 by ring]
  · intro H α₂ hH hα₂
    have hprod : (1 / Real.sqrt H) * Real.sqrt (α₂ * H) = Real.sqrt α₂ := by
      rw [Real.sqrt_mul hα₂]
      have hsH : Real.sqrt H ≠ 0 := (Real.sqrt_pos.mpr hH).ne'
      field_simp [hsH]
    have hdiff :
        (1 / Real.sqrt H + Real.sqrt (α₂ * H)) ^ 2 - 4 * Real.sqrt α₂ =
          (1 / Real.sqrt H - Real.sqrt (α₂ * H)) ^ 2 := by
      calc
        (1 / Real.sqrt H + Real.sqrt (α₂ * H)) ^ 2 - 4 * Real.sqrt α₂
            = (1 / Real.sqrt H + Real.sqrt (α₂ * H)) ^ 2 -
                4 * ((1 / Real.sqrt H) * Real.sqrt (α₂ * H)) := by rw [hprod]
        _ = (1 / Real.sqrt H - Real.sqrt (α₂ * H)) ^ 2 := by ring
    nlinarith [sq_nonneg (1 / Real.sqrt H - Real.sqrt (α₂ * H))]
  · intro h a b
    exact ⟨by ring, by ring⟩
  · intro H lamSeq P hsq
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hterm :
        ∀ h₁ ∈ range H,
          (∑ h₂ ∈ range H,
            ((lamSeq h₁ : ℂ) * unitExp (P h₁)) *
              ((lamSeq h₂ : ℂ) * (starRingEnd ℂ) (unitExp (P h₂)))) =
          1 + ∑ h₂ ∈ (range H).erase h₁,
            ((lamSeq h₁ * lamSeq h₂ : ℝ) : ℂ) * unitExp (P h₁ - P h₂) := by
      intro h₁ hh₁
      rw [← Finset.add_sum_erase _ _ hh₁]
      congr 1
      · calc
          ((lamSeq h₁ : ℂ) * unitExp (P h₁)) *
              ((lamSeq h₁ : ℂ) * (starRingEnd ℂ) (unitExp (P h₁)))
              = ((lamSeq h₁ ^ 2 : ℝ) : ℂ) *
                  (unitExp (P h₁) * (starRingEnd ℂ) (unitExp (P h₁))) := by
                  push_cast; ring
          _ = 1 * unitExp (P h₁ - P h₁) := by
                rw [hsq h₁ hh₁, unitExp_sub]; simp
          _ = 1 := by simp [unitExp]
      · refine Finset.sum_congr rfl fun h₂ _ => ?_
        calc
          ((lamSeq h₁ : ℂ) * unitExp (P h₁)) *
              ((lamSeq h₂ : ℂ) * (starRingEnd ℂ) (unitExp (P h₂)))
              = ((lamSeq h₁ * lamSeq h₂ : ℝ) : ℂ) *
                  (unitExp (P h₁) * (starRingEnd ℂ) (unitExp (P h₂))) := by
                  push_cast; ring
          _ = ((lamSeq h₁ * lamSeq h₂ : ℝ) : ℂ) * unitExp (P h₁ - P h₂) := by
                rw [unitExp_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp

end FareyEulerRigidity
