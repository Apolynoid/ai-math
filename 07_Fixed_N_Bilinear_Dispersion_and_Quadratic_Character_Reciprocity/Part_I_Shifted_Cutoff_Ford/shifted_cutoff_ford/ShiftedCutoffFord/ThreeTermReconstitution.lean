module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Tactic

/-!
# Universal Shifted-Cutoff Three-Term Identity and Automatic von Mangoldt Reconstitution

This module formalizes Section 2 and **Theorem 1.1(i)–(iii)** of
`paper_shifted_cutoff_sub_logarithmic_ford.tex`:

* `truncMoebius X` (`μ_{≤ X}`), `tailMoebius X` (`μ_{> X}`), and `shiftedDefect X`
  (`h_X = μ_{≤ X} * 1 - δ₁ = -(μ_{> X} * 1)`).
* **Theorem 1.1(i)** (`thm_1_1_i_three_term_shifted_cutoff_identity`): universal 3-term ring
  identity `Λ = (μ_{≤ X} * log) - h_X * (μ_{≤ X} * log) + h_X * h_X * Λ` in `ArithmeticFunction ℝ`
  together with identical vanishing `h_X(d) = 0` for `d ≤ X`.
* **Theorem 1.1(ii)** (`thm_1_1_ii_automatic_vonMangoldt_reconstitution`): automatic reconstitution
  `(μ_{≤ X} * log)(q) = Λ(q)` for all `q ≤ X`, eliminating composite cofactors prior to taking
  absolute values.
* **Theorem 1.1(iii)** (`thm_1_1_iii_double_defect_and_dual_determinant`): polylogarithmic cofactor
  confinement `(X + 1)^2 q ≤ n < N₀` in `(h_X * h_X * Λ)(n)` and exact two-sided dual log-Möbius
  additive Goldbach decomposition.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace ShiftedCutoffFord

/-! ## Section 2.1: Truncated/Tail Möbius Functions and the Shifted Defect `h_X` -/

/-- The truncated Möbius arithmetic function `μ_{≤ X}(n) = μ(n) · 1_{n ≤ X}`. -/
def truncMoebius (X : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ X then (μ n : ℝ) else 0, by simp⟩

/-- The tail Möbius arithmetic function `μ_{> X}(n) = μ(n) · 1_{n > X}`. -/
def tailMoebius (X : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if X < n then (μ n : ℝ) else 0, by simp⟩

/-- The shifted Möbius-divisor defect `h_X := μ_{≤ X} * 1 - δ₁` in `ArithmeticFunction ℝ`. -/
def shiftedDefect (X : ℕ) : ArithmeticFunction ℝ :=
  truncMoebius X * (ζ : ArithmeticFunction ℝ) - 1

@[simp]
theorem truncMoebius_apply (X n : ℕ) :
    truncMoebius X n = if n ≤ X then (μ n : ℝ) else 0 :=
  rfl

@[simp]
theorem tailMoebius_apply (X n : ℕ) :
    tailMoebius X n = if X < n then (μ n : ℝ) else 0 :=
  rfl

/-- Exact split `μ = μ_{≤ X} + μ_{> X}` in `ArithmeticFunction ℝ`. -/
theorem moebius_eq_trunc_add_tail (X : ℕ) :
    (μ : ArithmeticFunction ℝ) = truncMoebius X + tailMoebius X := by
  ext n
  simp only [ArithmeticFunction.intCoe_apply, add_apply, truncMoebius_apply, tailMoebius_apply]
  by_cases h : n ≤ X
  · have hnot : ¬ X < n := not_lt.mpr h
    simp [h, hnot]
  · have hlt : X < n := lt_of_not_ge h
    simp [h, hlt]

/-- Dual tail representation `h_X = -(μ_{> X} * 1)`. -/
theorem shiftedDefect_eq_neg_tailMoebius_mul_zeta (X : ℕ) :
    shiftedDefect X = -(tailMoebius X * (ζ : ArithmeticFunction ℝ)) := by
  unfold shiftedDefect
  have htrunc : truncMoebius X = (μ : ArithmeticFunction ℝ) - tailMoebius X := by
    rw [moebius_eq_trunc_add_tail X]
    abel
  rw [htrunc, sub_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  abel

/-- The shifted defect `h_X(d)` vanishes identically for all `d ≤ X`. -/
theorem shiftedDefect_apply_eq_zero_of_le (X : ℕ) {d : ℕ} (hd : d ≤ X) :
    shiftedDefect X d = 0 := by
  rw [shiftedDefect_eq_neg_tailMoebius_mul_zeta, neg_apply, ArithmeticFunction.mul_apply]
  suffices h0 :
      ∑ x ∈ d.divisorsAntidiagonal, tailMoebius X x.1 * (ζ : ArithmeticFunction ℝ) x.2 = 0 by
    rw [h0, neg_zero]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [mem_divisorsAntidiagonal] at hx
  rcases hx with ⟨hprod, hd0⟩
  have hx2_ne : x.2 ≠ 0 := by
    intro h2
    rw [h2, mul_zero] at hprod
    exact hd0 hprod.symm
  have hx1_le : x.1 ≤ X := by
    calc
      x.1 = x.1 * 1 := (Nat.mul_one x.1).symm
      _ ≤ x.1 * x.2 := Nat.mul_le_mul_left x.1 (Nat.one_le_iff_ne_zero.mpr hx2_ne)
      _ = d := hprod
      _ ≤ X := hd
  have hnot : ¬ X < x.1 := not_lt.mpr hx1_le
  simp [tailMoebius_apply, hnot]

/-- Helper evaluating `(f * ζ)(n) = ∑_{u ∣ n} f(u)` in `ArithmeticFunction ℝ` for `n ≠ 0`. -/
theorem mul_zeta_real_apply (f : ArithmeticFunction ℝ) {n : ℕ} (hn : n ≠ 0) :
    (f * (ζ : ArithmeticFunction ℝ)) n = ∑ u ∈ n.divisors, f u := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun u c => f u * (ζ : ArithmeticFunction ℝ) c)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
  have hu_le : u ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hu)
  have hdiv_ne : n / u ≠ 0 := Nat.ne_of_gt (Nat.div_pos hu_le hu_pos)
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right hdiv_ne]
  simp

/-- Explicit divisor-sum evaluation of `h_X(d)` for `d > X ≥ 1`:
`h_X(d) = ∑_{u ∣ d, u ≤ X} μ(u)`. -/
theorem shiftedDefect_apply_of_gt {X d : ℕ} (hX : 1 ≤ X) (hd : X < d) :
    shiftedDefect X d = ∑ u ∈ d.divisors with u ≤ X, (μ u : ℝ) := by
  unfold shiftedDefect
  rw [sub_apply, mul_zeta_real_apply (truncMoebius X) (by omega)]
  have hd1 : d ≠ 1 := by omega
  have hone : (1 : ArithmeticFunction ℝ) d = 0 := by
    simp [hd1]
  rw [hone, sub_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [truncMoebius_apply]

/-! ## Section 2.2: Theorem 1.1(i)–(ii) — 3-Term Ring Identity and Automatic `Λ` Reconstitution -/

/-- Commutative Dirichlet ring identity `(1 + h) - h * (1 + h) + h * h = 1`. -/
theorem three_term_unit_defect_ring_identity (h : ArithmeticFunction ℝ) :
    (1 + h) - h * (1 + h) + h * h = 1 := by
  ring

/-- Möbius inversion of `Λ * 1 = log` in `ArithmeticFunction ℝ`: `μ * log = Λ`. -/
theorem moebius_mul_log_eq_vonMangoldt :
    (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log = Λ := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    (μ : ArithmeticFunction ℝ) * (Λ * (ζ : ArithmeticFunction ℝ))
        = ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) * Λ := by ring
    _ = 1 * Λ := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
    _ = Λ := one_mul Λ

/-- **Theorem 1.1(i)** (`07O` Eq. `(7.29)`): Universal shifted-cutoff 3-term von Mangoldt ring
identity holding identically for every cutoff `X ∈ ℕ` without pre-sieving:
`Λ = (μ_{≤ X} * log) - h_X * (μ_{≤ X} * log) + h_X * h_X * Λ`, with `h_X(d) = 0` for all `d ≤ X`. -/
theorem thm_1_1_i_three_term_shifted_cutoff_identity (X : ℕ) :
    (∀ d ≤ X, shiftedDefect X d = 0) ∧
      (Λ : ArithmeticFunction ℝ) =
        truncMoebius X * ArithmeticFunction.log -
          shiftedDefect X * (truncMoebius X * ArithmeticFunction.log) +
          shiftedDefect X * shiftedDefect X * Λ := by
  refine ⟨fun _ hd => shiftedDefect_apply_eq_zero_of_le X hd, ?_⟩
  have h1 : truncMoebius X * (ζ : ArithmeticFunction ℝ) = 1 + shiftedDefect X := by
    unfold shiftedDefect
    abel
  have htrunc_log :
      truncMoebius X * ArithmeticFunction.log = (1 + shiftedDefect X) * Λ := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
    calc
      truncMoebius X * (Λ * (ζ : ArithmeticFunction ℝ))
          = (truncMoebius X * (ζ : ArithmeticFunction ℝ)) * Λ := by ring
      _ = (1 + shiftedDefect X) * Λ := by rw [h1]
  rw [htrunc_log]
  ring

/-- **Theorem 1.1(ii)** (`07O` Theorem 7.15(1)): Automatic von Mangoldt reconstitution below the
cutoff — for every `q ≤ X`, `(μ_{≤ X} * log)(q) = Λ(q)`. -/
theorem thm_1_1_ii_automatic_vonMangoldt_reconstitution (X : ℕ) {q : ℕ} (hq : q ≤ X) :
    (truncMoebius X * ArithmeticFunction.log) q = Λ q := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_divisorsAntidiagonal] at hx
  rcases hx with ⟨hprod, hq0⟩
  have hx2_ne : x.2 ≠ 0 := by
    intro h2
    rw [h2, mul_zero] at hprod
    exact hq0 hprod.symm
  have hx1_le : x.1 ≤ X := by
    calc
      x.1 = x.1 * 1 := (Nat.mul_one x.1).symm
      _ ≤ x.1 * x.2 := Nat.mul_le_mul_left x.1 (Nat.one_le_iff_ne_zero.mpr hx2_ne)
      _ = q := hprod
      _ ≤ X := hq
  simp [truncMoebius_apply, hx1_le]

/-! ## Section 2.3: Theorem 1.1(iii) — Double-Defect Confinement and Dual 2D Log-Möbius Core -/

/-- Additive Goldbach convolution `(f ★ g)(N₀) = ∑_{m + n = N₀} f(m) g(n)`. -/
noncomputable def additiveConv (f g : ℕ → ℝ) (N₀ : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal N₀, f p.1 * g p.2

/-- Exact duality between the tail log-Möbius core `B_{> X} := μ_{> X} * log` and the defect
convolution `-(h_X * Λ)`. -/
theorem tailMoebius_mul_log_eq_neg_shiftedDefect_mul_vonMangoldt (X : ℕ) :
    tailMoebius X * ArithmeticFunction.log = -(shiftedDefect X * Λ) := by
  rw [shiftedDefect_eq_neg_tailMoebius_mul_zeta, ← ArithmeticFunction.vonMangoldt_mul_zeta]
  ring

/-- Exact decomposition `Λ = (μ_{≤ X} * log) + (μ_{> X} * log)` in `ArithmeticFunction ℝ`. -/
theorem vonMangoldt_eq_trunc_log_add_tail_log (X : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      truncMoebius X * ArithmeticFunction.log + tailMoebius X * ArithmeticFunction.log := by
  rw [← moebius_mul_log_eq_vonMangoldt, moebius_eq_trunc_add_tail X, add_mul]

/-- **Theorem 1.1(iii)** (`07O` Term-3 confinement & `07R`/`07X` Eq. `(7.55)`):
1. In every nonzero factorization `d₁ * d₂ * q = n < N₀` with `d₁ > X` and `d₂ > X`,
   `(X + 1)^2 * q ≤ n < N₀` (confining `q` to polylogarithmic range at `X asymp √N₀ / (log N₀)^3`).
2. Every even target `N₀` satisfies the exact two-sided dual log-Möbius additive decomposition
   `R(N₀) = 2 (A_X ★ Λ)(N₀) - (A_X ★ A_X)(N₀) + (B_{> X} ★ B_{> X})(N₀)`, where
   `A_X = μ_{≤ X} * log` and `B_{> X} = μ_{> X} * log = -(h_X * Λ)`. -/
theorem thm_1_1_iii_double_defect_and_dual_determinant (X N₀ : ℕ) :
    (∀ d₁ d₂ q n : ℕ, d₁ * d₂ * q = n → n < N₀ → X < d₁ → X < d₂ →
      (X + 1) ^ 2 * q < N₀) ∧
    additiveConv (fun m => Λ m) (fun n => Λ n) N₀ =
      2 * additiveConv (fun m => (truncMoebius X * ArithmeticFunction.log) m)
            (fun n => Λ n) N₀ -
        additiveConv (fun m => (truncMoebius X * ArithmeticFunction.log) m)
          (fun n => (truncMoebius X * ArithmeticFunction.log) n) N₀ +
        additiveConv (fun m => (tailMoebius X * ArithmeticFunction.log) m)
          (fun n => (tailMoebius X * ArithmeticFunction.log) n) N₀ := by
  refine ⟨?_, ?_⟩
  · intro d₁ d₂ q n hprod hn hd₁ hd₂
    have h1 : X + 1 ≤ d₁ := hd₁
    have h2 : X + 1 ≤ d₂ := hd₂
    have hmul : (X + 1) ^ 2 * q ≤ n := by
      calc
        (X + 1) ^ 2 * q = ((X + 1) * (X + 1)) * q := by ring
        _ ≤ (d₁ * d₂) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul h1 h2)
        _ = n := hprod
    exact lt_of_le_of_lt hmul hn
  · unfold additiveConv
    have hpoint :
        ∀ p : ℕ × ℕ,
          Λ p.1 * Λ p.2 =
            (2 * ((truncMoebius X * ArithmeticFunction.log) p.1 * Λ p.2) -
              (truncMoebius X * ArithmeticFunction.log) p.1 *
                (truncMoebius X * ArithmeticFunction.log) p.2 +
              (tailMoebius X * ArithmeticFunction.log) p.1 *
                (tailMoebius X * ArithmeticFunction.log) p.2) +
            ((tailMoebius X * ArithmeticFunction.log) p.1 *
              (truncMoebius X * ArithmeticFunction.log) p.2 -
             (truncMoebius X * ArithmeticFunction.log) p.1 *
              (tailMoebius X * ArithmeticFunction.log) p.2) := by
      intro p
      have h1 : Λ p.1 =
          (truncMoebius X * ArithmeticFunction.log) p.1 +
            (tailMoebius X * ArithmeticFunction.log) p.1 := by
        rw [vonMangoldt_eq_trunc_log_add_tail_log X, add_apply]
      have h2 : Λ p.2 =
          (truncMoebius X * ArithmeticFunction.log) p.2 +
            (tailMoebius X * ArithmeticFunction.log) p.2 := by
        rw [vonMangoldt_eq_trunc_log_add_tail_log X, add_apply]
      rw [h1, h2]
      ring
    have hsymm :
        (∑ p ∈ antidiagonal N₀,
          (tailMoebius X * ArithmeticFunction.log) p.1 *
            (truncMoebius X * ArithmeticFunction.log) p.2) =
        ∑ p ∈ antidiagonal N₀,
          (truncMoebius X * ArithmeticFunction.log) p.1 *
            (tailMoebius X * ArithmeticFunction.log) p.2 := by
      rw [← Nat.sum_antidiagonal_swap]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp
      ring
    rw [Finset.sum_congr rfl fun p _ => hpoint p]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith

end ShiftedCutoffFord
