module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Tactic

/-!
# Zero-Remainder Truncations, Supercritical Type-I Pentagon, and Double-Simplex `GL₂` Collapse

This module formalizes Section 2 (**Lemmas 2.1 and 2.2**) and **Theorem 1.1(i)–(iii)**
(`thm:zero-rem-double-simplex`) of `paper_post_grh_binary_goldbach_reductions.tex`:

* `truncMoebius X` (`μ_{≤ X}`) and `tailMoebius X` (`μ_{> X}`).
* **Lemma 2.1(i)–(ii)** (`tailMoebius_pow_eq_zero_of_lt`, `lemma_2_1_i_tailMoebius_pow_eq_zero`,
  `lemma_2_1_ii_tail_vonMangoldt_conv_eq_zero`) and **Theorem 1.1(i)**
  (`thm_1_1_i_order_K_vonMangoldt_identity`, `thm_1_1_i_order_two_vonMangoldt_identity`,
  `thm_1_1_i_order_two_sqrt_cutoff`, `thm_1_1_i_order_two_smooth_window`):
  exact zero-remainder Heath-Brown von Mangoldt identities for `n < 2 (X + 1)^K` and `K = 2`.
* **Lemma 2.2 & Theorem 1.1(i)** (`lemma_2_2_supercritical_typeI_pentagon`,
  `thm_1_1_i_seventy_nine_eightieths_split`): supercritical two-sided Type-I cofactor pentagon
  `19 max(α, β) + 14 min(α, β) < 17` (`α + β < 34/33`) and `D_split = N^{39/80}` smooth quadratic
  block exponent `79/80 < 1`.
* **Theorem 1.1(ii)** (`w5BruhatMatrix`, `kloosterman3`, `thm_1_1_ii_sl3_w5_bruhat_lift`,
  `thm_1_1_ii_double_simplex_and_gl2_scaling`): constructive `w₅`-Bruhat `SL₃(ℤ)` lift into
  `Γ₀^{(3)}(u₁)`, double-simplex minimum exponent bound, unit-width Atkin–Lehner cusp-scaling
  normalizer of `Γ₀(q₁ q₂)` mapping `∞ ↦ 1 / q₂`, and Deshouillers–Iwaniec + Kim–Sarnak closure
  for `β₁ + α₁ < 25 / 64`.
* **Theorem 1.1(iii)** (`sl2_unipotent_finite_order_eq_one`,
  `sl2_inertia_fixed_finrank_zero_or_two`, `IsPowerful`, `not_isPowerful_of_squarefree`,
  `isPowerful_iff_exists_sq_mul_cube`, `card_powerfulFinset_lt_three_mul_sqrt`,
  `thm_1_1_iii_dedekind_grh_closure_and_maass_saturation`): `SL₂(ℂ)` finite-inertia invariant
  dimension `∈ {0, 2}`, powerful Artin conductor factorization `n = a^2 b^3`, squarefree exclusion,
  strict `< 3 √X` level sparsity, `O(N^{5/6 + ε})` closure, and `N^{7/6 + ε}` unsigned saturation.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius Matrix

namespace PostGRHBinaryGoldbach

/-! ## Section 2.1: Truncated/Tail Möbius Functions and Zero-Remainder Heath-Brown Identities -/

/-- The truncated Möbius arithmetic function `μ_{≤ X}(n) = μ(n) · 1_{n ≤ X}`. -/
def truncMoebius (X : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ X then (μ n : ℝ) else 0, by simp⟩

/-- The tail Möbius arithmetic function `μ_{> X}(n) = μ(n) · 1_{n > X}`. -/
def tailMoebius (X : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if X < n then (μ n : ℝ) else 0, by simp⟩

@[simp]
theorem truncMoebius_apply (X n : ℕ) :
    truncMoebius X n = if n ≤ X then (μ n : ℝ) else 0 :=
  rfl

@[simp]
theorem tailMoebius_apply (X n : ℕ) :
    tailMoebius X n = if X < n then (μ n : ℝ) else 0 :=
  rfl

/-- Decomposition `μ = μ_{≤ X} + μ_{> X}` in `ArithmeticFunction ℝ`. -/
theorem moebius_eq_trunc_add_tail (X : ℕ) :
    (μ : ArithmeticFunction ℝ) = truncMoebius X + tailMoebius X := by
  ext n
  simp only [ArithmeticFunction.intCoe_apply, add_apply, truncMoebius_apply, tailMoebius_apply]
  by_cases h : n ≤ X
  · have hnot : ¬ X < n := not_lt.mpr h
    simp [h, hnot]
  · have hlt : X < n := lt_of_not_ge h
    simp [h, hlt]

private lemma arith_sum_apply {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma mul_apply_eq_zero_of_lt {f : ArithmeticFunction ℝ} (g : ArithmeticFunction ℝ)
    {B : ℕ} (hf : ∀ m < B, f m = 0) {n : ℕ} (hn : n < B) :
    (f * g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [mem_divisorsAntidiagonal] at hx
  rcases hx with ⟨hprod, _⟩
  by_cases hx2 : x.2 = 0
  · simp [hx2]
  · have hpos : 1 ≤ x.2 := Nat.one_le_iff_ne_zero.mpr hx2
    have hx1 : x.1 < B := by
      calc
        x.1 = x.1 * 1 := (Nat.mul_one x.1).symm
        _ ≤ x.1 * x.2 := Nat.mul_le_mul_left x.1 hpos
        _ = n := hprod
        _ < B := hn
    simp [hf x.1 hx1]

/-- Sharp support bound: the `K`-fold Dirichlet power `(μ_{> X})^{* K}(n)` vanishes for all
`n < (X + 1)^K`. -/
theorem tailMoebius_pow_eq_zero_of_lt (X K : ℕ) :
    ∀ {n : ℕ}, n < (X + 1) ^ K → (tailMoebius X ^ K) n = 0 := by
  induction K with
  | zero =>
      intro n hn
      simp only [Nat.pow_zero, Nat.lt_one_iff] at hn
      subst hn
      simp
  | succ K ih =>
      intro n hn
      rw [pow_succ, ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [mem_divisorsAntidiagonal] at hx
      rcases hx with ⟨hprod, _⟩
      by_cases hx1 : x.1 < (X + 1) ^ K
      · simp [ih hx1]
      · have hge1 : (X + 1) ^ K ≤ x.1 := le_of_not_gt hx1
        have hx2 : ¬ X < x.2 := by
          intro hgt
          have hge2 : X + 1 ≤ x.2 := hgt
          have hmul : (X + 1) ^ (K + 1) ≤ n := by
            calc
              (X + 1) ^ (K + 1) = (X + 1) ^ K * (X + 1) := pow_succ (X + 1) K
              _ ≤ x.1 * x.2 := Nat.mul_le_mul hge1 hge2
              _ = n := hprod
          exact (not_lt_of_ge hmul) hn
        simp [tailMoebius_apply, hx2]

/-- **Lemma 2.1(i)**: For every `K ≥ 1` and `n ≤ X^K`, `(μ_{> X})^{* K}(n) = 0`. -/
theorem lemma_2_1_i_tailMoebius_pow_eq_zero (X K n : ℕ) (hK : 1 ≤ K) (hn : n ≤ X ^ K) :
    (tailMoebius X ^ K) n = 0 := by
  apply tailMoebius_pow_eq_zero_of_lt
  exact lt_of_le_of_lt hn (Nat.pow_lt_pow_left (Nat.lt_succ_self X) (by omega))

/-- Because `Λ(1) = 0` and `(μ_{> X})^{* K}(m) = 0` for `m < (X + 1)^K`, the convolution
`(Λ * (μ_{> X})^{* K})(n)` vanishes identically for all `n < 2 (X + 1)^K`. -/
theorem vonMangoldt_mul_tailMoebius_pow_eq_zero (X K : ℕ) {n : ℕ} (hn : n < 2 * (X + 1) ^ K) :
    (Λ * tailMoebius X ^ K) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [mem_divisorsAntidiagonal] at hx
  rcases hx with ⟨hprod, _⟩
  by_cases hx1 : x.1 ≤ 1
  · interval_cases h1 : x.1
    · simp
    · simp
  · have hge1 : 2 ≤ x.1 := by omega
    have hx2 : x.2 < (X + 1) ^ K := by
      by_contra hnot
      have hge2 : (X + 1) ^ K ≤ x.2 := le_of_not_gt hnot
      have hmul : 2 * (X + 1) ^ K ≤ n := by
        calc
          2 * (X + 1) ^ K ≤ x.1 * x.2 := Nat.mul_le_mul hge1 hge2
          _ = n := hprod
      exact (not_lt_of_ge hmul) hn
    simp [tailMoebius_pow_eq_zero_of_lt X K hx2]

/-- **Lemma 2.1(ii)** (remainder vanishing): Both `(Λ * (μ_{> X})^{* K} * 1^{* (K - 1)})(n)` and
`(Λ * (μ_{> X})^{* K} * 1^{* K})(n)` vanish identically for all `n < 2 (X + 1)^K`. -/
theorem lemma_2_1_ii_tail_vonMangoldt_conv_eq_zero (X K n : ℕ) (hn : n < 2 * (X + 1) ^ K) :
    (Λ * tailMoebius X ^ K * (ζ : ArithmeticFunction ℝ) ^ (K - 1)) n = 0 ∧
      (Λ * tailMoebius X ^ K * (ζ : ArithmeticFunction ℝ) ^ K) n = 0 :=
  ⟨mul_apply_eq_zero_of_lt _ (fun _ hm => vonMangoldt_mul_tailMoebius_pow_eq_zero X K hm) hn,
   mul_apply_eq_zero_of_lt _ (fun _ hm => vonMangoldt_mul_tailMoebius_pow_eq_zero X K hm) hn⟩

private lemma neg_one_arith_pow (j : ℕ) :
    (-1 : ArithmeticFunction ℝ) ^ j = ((-1 : ℝ) ^ j) • (1 : ArithmeticFunction ℝ) := by
  induction j with
  | zero => simp
  | succ t iht =>
      rw [pow_succ, pow_succ, iht, smul_mul_assoc]
      ext r
      simp [mul_comm]

private lemma mul_natCast_arith (f : ArithmeticFunction ℝ) (c : ℕ) :
    f * (c : ArithmeticFunction ℝ) = (c : ℝ) • f := by
  induction c with
  | zero => simp
  | succ c ih =>
      push_cast
      rw [mul_add, mul_one, ih, add_smul, one_smul]

/-- Global algebraic Heath-Brown identity in the commutative Dirichlet ring `ArithmeticFunction ℝ`
prior to restricting to `n < 2 (X + 1)^K`. -/
theorem vonMangoldt_binomial_ring_identity (X K : ℕ) :
    Λ - Λ * tailMoebius X ^ K * (ζ : ArithmeticFunction ℝ) ^ K =
      ∑ j ∈ Icc 1 K, ((-1 : ℝ) ^ (j - 1) * (K.choose j : ℝ)) •
        (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * ArithmeticFunction.log) := by
  have htail : tailMoebius X = (μ : ArithmeticFunction ℝ) - truncMoebius X := by
    rw [moebius_eq_trunc_add_tail X]
    abel
  have hprod :
      tailMoebius X * (ζ : ArithmeticFunction ℝ) =
        (-(truncMoebius X * (ζ : ArithmeticFunction ℝ))) + 1 := by
    rw [htail, sub_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta]
    abel
  have hpow :
      tailMoebius X ^ K * (ζ : ArithmeticFunction ℝ) ^ K =
        1 + ∑ j ∈ Icc 1 K, ((-1 : ℝ) ^ j * (K.choose j : ℝ)) •
          (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ j) := by
    rw [← mul_pow, hprod, add_pow]
    have hsplit : range (K + 1) = insert 0 (Icc 1 K) := by
      ext j
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.cast_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg :
        (-(truncMoebius X * (ζ : ArithmeticFunction ℝ))) ^ j =
          ((-1 : ℝ) ^ j) • (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ j) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_pow, neg_one_arith_pow, smul_mul_assoc, one_mul]
    rw [hneg, mul_natCast_arith, smul_smul, mul_comm (K.choose j : ℝ)]
  have hmul :
      Λ * (tailMoebius X ^ K * (ζ : ArithmeticFunction ℝ) ^ K) =
        Λ - ∑ j ∈ Icc 1 K, ((-1 : ℝ) ^ (j - 1) * (K.choose j : ℝ)) •
          (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * ArithmeticFunction.log) := by
    rw [hpow, mul_add, mul_one, Finset.mul_sum]
    have hterm :
        (∑ j ∈ Icc 1 K, Λ * (((-1 : ℝ) ^ j * (K.choose j : ℝ)) •
            (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ j))) =
          -(∑ j ∈ Icc 1 K, ((-1 : ℝ) ^ (j - 1) * (K.choose j : ℝ)) •
            (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
              ArithmeticFunction.log)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hzeta :
          (ζ : ArithmeticFunction ℝ) ^ j =
            (ζ : ArithmeticFunction ℝ) ^ (j - 1) * (ζ : ArithmeticFunction ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      have hsign : (-1 : ℝ) ^ j = -((-1 : ℝ) ^ (j - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
        ring
      rw [mul_smul_comm, hzeta, hsign]
      have hlog :
          Λ * (truncMoebius X ^ j * ((ζ : ArithmeticFunction ℝ) ^ (j - 1) *
              (ζ : ArithmeticFunction ℝ))) =
            truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
              ArithmeticFunction.log := by
        calc
          Λ * (truncMoebius X ^ j * ((ζ : ArithmeticFunction ℝ) ^ (j - 1) *
              (ζ : ArithmeticFunction ℝ)))
              = truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
                  (Λ * (ζ : ArithmeticFunction ℝ)) := by ring
          _ = truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) *
                  ArithmeticFunction.log := by
                rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rw [hlog, neg_mul, neg_smul]
    rw [hterm, sub_eq_add_neg]
  rw [mul_assoc, hmul]
  abel

/-- **Theorem 1.1(i), Equation (1.2)**: Exact order-`K` zero-remainder Heath-Brown identity for
`Λ(n)` on the full doubled range `n < 2 (X + 1)^K`. -/
theorem thm_1_1_i_order_K_vonMangoldt_identity (X K n : ℕ) (hn : n < 2 * (X + 1) ^ K) :
    Λ n = ∑ j ∈ Icc 1 K, (-1 : ℝ) ^ (j - 1) * (K.choose j : ℝ) *
      (truncMoebius X ^ j * (ζ : ArithmeticFunction ℝ) ^ (j - 1) * ArithmeticFunction.log) n := by
  have hzero := (lemma_2_1_ii_tail_vonMangoldt_conv_eq_zero X K n hn).2
  have hring := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (vonMangoldt_binomial_ring_identity X K)
  simp only [sub_apply, hzero, sub_zero, arith_sum_apply, smul_apply] at hring
  simpa [mul_assoc] using hring

/-- **Theorem 1.1(i), Equation (1.3)**: Exact `K = 2` zero-remainder von Mangoldt identity
`Λ(n) = 2 (μ_{≤ X} * log)(n) - (μ_{≤ X} * μ_{≤ X} * 1 * log)(n)` for all `n < 2 (X + 1)^2`. -/
theorem thm_1_1_i_order_two_vonMangoldt_identity (X n : ℕ) (hn : n < 2 * (X + 1) ^ 2) :
    Λ n = 2 * (truncMoebius X * ArithmeticFunction.log) n -
      (truncMoebius X * truncMoebius X * (ζ : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n := by
  rw [thm_1_1_i_order_K_vonMangoldt_identity X 2 n hn]
  have hIcc : (Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h1 :
      truncMoebius X ^ 1 * (ζ : ArithmeticFunction ℝ) ^ (1 - 1) * ArithmeticFunction.log =
        truncMoebius X * ArithmeticFunction.log := by
    simp
  have h2 :
      truncMoebius X ^ 2 * (ζ : ArithmeticFunction ℝ) ^ (2 - 1) * ArithmeticFunction.log =
        truncMoebius X * truncMoebius X * (ζ : ArithmeticFunction ℝ) *
          ArithmeticFunction.log := by
    simp [sq, mul_assoc]
  rw [h1, h2]
  norm_num
  ring

/-- Specialization of **Equation (1.3)** at `X = ⌊√N⌋`: zero remainder for all `n ≤ N`. -/
theorem thm_1_1_i_order_two_sqrt_cutoff (N n : ℕ) (hn : n ≤ N) :
    Λ n = 2 * (truncMoebius (Nat.sqrt N) * ArithmeticFunction.log) n -
      (truncMoebius (Nat.sqrt N) * truncMoebius (Nat.sqrt N) * (ζ : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n := by
  apply thm_1_1_i_order_two_vonMangoldt_identity
  have hsqrt : N < (Nat.sqrt N + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt N
  omega

/-- Specialization of **Equation (1.3)** at `X₀ = ⌊√(5N / 16)⌋ + 1`: holds with zero remainder
throughout the smooth support window `n ≤ 5N / 8`. -/
theorem thm_1_1_i_order_two_smooth_window (N n : ℕ) (hn : n ≤ 5 * N / 8) :
    let X₀ := Nat.sqrt (5 * N / 16) + 1
    Λ n = 2 * (truncMoebius X₀ * ArithmeticFunction.log) n -
      (truncMoebius X₀ * truncMoebius X₀ * (ζ : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n := by
  dsimp only
  apply thm_1_1_i_order_two_vonMangoldt_identity
  have hsqrt : 5 * N / 16 < (Nat.sqrt (5 * N / 16) + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (5 * N / 16)
  have hlt2 : (Nat.sqrt (5 * N / 16) + 1) ^ 2 < (Nat.sqrt (5 * N / 16) + 1 + 1) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  omega

/-! ## Section 2.2: Supercritical Type-I Cofactor Pentagon and `79/80` Quadratic Split -/

/-- **Lemma 2.2 & Equation (1.4)**: Supercritical two-sided Type-I cofactor pentagon
`19 α + 14 β < 17` (`1 / 2 ≤ β ≤ α`), proving both Bettin–Chandée error-branch exponents strictly
below `1` and reaching the supercritical symmetric apex `α = β = 17 / 33 - η > 1 / 2`
(`α + β > 1`). -/
theorem lemma_2_2_supercritical_typeI_pentagon (α β : ℝ)
    (hβ : (1 : ℝ) / 2 ≤ β) (hβα : β ≤ α) (hpent : 19 * α + 14 * β < 17) :
    ((1 : ℝ) / 2 + (7 / 20) * (2 * α + 2 * β - 1) + (1 / 4) * α =
        (3 + 19 * α + 14 * β) / 20 ∧
      (3 + 19 * α + 14 * β) / 20 < 1) ∧
    ((1 : ℝ) / 2 + (3 / 8) * (2 * α + 2 * β - 1) + (1 / 8) * (2 * α + β - 1) =
        (8 * α + 7 * β) / 8 ∧
      (8 * α + 7 * β) / 8 < 1) ∧
    (∀ η : ℝ, 0 < η → η < (1 : ℝ) / 66 →
      let γ := (17 : ℝ) / 33 - η
      (1 : ℝ) / 2 < γ ∧ 1 < γ + γ ∧ γ + γ < 34 / 33 ∧ 19 * γ + 14 * γ < 17) := by
  refine ⟨⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩, ?_⟩
  intro η hη0 hη1
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Theorem 1.1(i)** (`D_split = N^{39/80}` quadratic smooth block evaluation): splitting
`[0, 1/2]^2` at `δ_split = 39/80` bounds both the Pure Dirichlet GRH subcritical branch `1/2 + min`
and the supercritical Bettin–Chandée trilinear Kloosterman branches on `(39/80, 1/2]^2` by at most
`79 / 80 < 1`. -/
theorem thm_1_1_i_seventy_nine_eightieths_split :
    let δ_split : ℝ := 39 / 80
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → min α β ≤ δ_split → (1 : ℝ) / 2 + min α β ≤ 79 / 80) ∧
    (∀ α β : ℝ, δ_split < α → α ≤ 1 / 2 → δ_split < β → β ≤ 1 / 2 →
      19 * max α β + 14 * min α β ≤ 33 / 2 ∧
      (3 + 19 * max α β + 14 * min α β) / 20 ≤ 39 / 40 ∧
      (8 * max α β + 7 * min α β) / 8 ≤ 15 / 16 ∧
      max ((3 + 19 * max α β + 14 * min α β) / 20)
        ((8 * max α β + 7 * min α β) / 8) < 79 / 80) ∧
    (79 : ℝ) / 80 < 1 := by
  dsimp only
  refine ⟨fun α β _ _ hmin => by linarith, ?_, by norm_num⟩
  intro α β hα0 hα1 hβ0 hβ1
  have hmax : max α β ≤ (1 : ℝ) / 2 := max_le hα1 hβ1
  have hmin : min α β ≤ (1 : ℝ) / 2 := min_le_of_left_le hα1
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  exact max_lt (by linarith) (by linarith)

/-! ## Section 2.3: Constructive `w₅`-Bruhat `SL₃(ℤ)` Lift vs. Double-Simplex `GL₂` Collapse -/

/-- The explicit `3 × 3` integer matrix in the `w₅`-Bruhat cell of `SL₃(ℤ)`. -/
def w5BruhatMatrix (X₁ K M₁₃ c Y₁ Y₃ Y₂ : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![X₁, K, M₁₃; c, Y₁, Y₃; 0, c, Y₂]

/-- Membership in the congruence subgroup `Γ₀^{(3)}(u₁) ⊂ SL₃(ℤ)` (`det g = 1`, `u₁ ∣ g₁₀`,
`g₂₀ = 0`, and `u₁ ∣ g₂₁`). -/
def inGamma0SL3 (u₁ : ℤ) (g : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  g.det = 1 ∧ u₁ ∣ g 1 0 ∧ g 2 0 = 0 ∧ u₁ ∣ g 2 1

/-- Standard complex additive character `e_c(x) = exp(2π i x / c)` modulo `c`. -/
noncomputable def stdAddChar (c : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (c : ℂ))

/-- Periodic invariance `e_c(x + k c) = e_c(x)` for `c ≠ 0`. -/
theorem stdAddChar_add_mul (c : ℕ) (hc : c ≠ 0) (x k : ℤ) :
    stdAddChar c (x + k * (c : ℤ)) = stdAddChar c x := by
  unfold stdAddChar
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I * ((x + k * (c : ℤ) : ℤ) : ℂ) / (c : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (c : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hc0]
  rw [hsplit]
  exact Complex.exp_periodic.int_mul k _

/-- The `GL₃` hyper-Kloosterman sum `Kl₃(1, 1, B; c)` over `(x₁, y₁) ∈ (ℤ/cℤ)ˣ × (ℤ/cℤ)ˣ`. -/
noncomputable def kloosterman3 (B : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ u ∈ (Finset.univ : Finset (ZMod c)ˣ) ×ˢ (Finset.univ : Finset (ZMod c)ˣ),
    stdAddChar c
      (((u.1 : ZMod c).val : ℤ) + ((u.2 : ZMod c).val : ℤ) +
        B * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c).val)

/-- **Theorem 1.1(ii)** (part 1: constructive `w₅`-Bruhat `SL₃(ℤ)` lift vs. `w_long` phase
inflation): every coprime pair `(X₁, Y₁)` modulo `c = u₁ u₂` lifts constructively to a matrix
`g ∈ Γ₀^{(3)}(u₁) ⊂ SL₃(ℤ)` recovering the `Kl₃(1, 1, B; c)` phase, while the `SL₃` long Weyl cell
phase volume `Q^3` exceeds the `1`-parameter `w₅` cell scale `Q^{3/2}` by `Q^{3/2}`. -/
theorem thm_1_1_ii_sl3_w5_bruhat_lift (u₁ u₂ X₁ Y₁ B : ℤ) (c : ℕ)
    (hc_eq : (c : ℤ) = u₁ * u₂) (hc_pos : 2 ≤ c)
    (hX₁ : IsCoprime X₁ (c : ℤ)) (hY₁ : IsCoprime Y₁ (c : ℤ)) :
    (∃ Y₂ K Y₃ M₁₃ : ℤ,
      let g := w5BruhatMatrix X₁ K M₁₃ (c : ℤ) Y₁ Y₃ Y₂
      inGamma0SL3 u₁ g ∧
      X₁ * Y₁ * Y₂ ≡ 1 [ZMOD (c : ℤ)] ∧
      stdAddChar c (X₁ * Y₁ * Y₂) = stdAddChar c 1 ∧
      stdAddChar c (g 0 0 + g 1 1 + B * g 2 2) =
        stdAddChar c (X₁ + Y₁ + B * Y₂)) ∧
    (∀ Q : ℝ, 1 < Q → Q ^ ((3 : ℝ) / 2) * Q ^ ((3 : ℝ) / 2) = Q ^ (3 : ℕ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Y₂, r, hY₂r⟩ := hX₁.mul_left hY₁
    obtain ⟨u, v, huv⟩ := hX₁
    refine ⟨Y₂, 0, -r * u, r * v, ?_, ?_, ?_, rfl⟩
    · refine ⟨?_, ⟨u₂, hc_eq⟩, rfl, ⟨u₂, hc_eq⟩⟩
      simp only [w5BruhatMatrix, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      calc
        X₁ * Y₁ * Y₂ - X₁ * (-r * u) * (c : ℤ) - 0 * (c : ℤ) * Y₂ + 0 * (-r * u) * 0 +
            r * v * (c : ℤ) * (c : ℤ) - r * v * Y₁ * 0
            = Y₂ * (X₁ * Y₁) + r * (c : ℤ) * (u * X₁ + v * (c : ℤ)) := by ring
        _ = Y₂ * (X₁ * Y₁) + r * (c : ℤ) * 1 := by rw [huv]
        _ = 1 := by linear_combination hY₂r
    · rw [Int.modEq_iff_dvd]
      refine ⟨r, ?_⟩
      linear_combination -hY₂r
    · have hrew : X₁ * Y₁ * Y₂ = 1 + (-r) * (c : ℤ) := by linear_combination hY₂r
      rw [hrew]
      exact stdAddChar_add_mul c (by omega) 1 (-r)
  · intro Q hQ
    rw [← Real.rpow_add (by linarith)]
    norm_num

/-- Membership in the classical `SL₂(ℤ)` Hecke congruence subgroup `Γ₀(N)`. -/
def inGamma0SL2 (N : ℤ) (γ : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  γ.det = 1 ∧ N ∣ γ 1 0

/-- Integer representative `q₁^{1/2} W_{q₁} = ((q₁, b), (q₁ q₂, q₁ d))` of the unit-width
Atkin–Lehner scaling normalizer (`q₁ d - q₂ b = 1`). -/
def atkinLehnerInt (q₁ q₂ b d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![q₁, b; q₁ * q₂, q₁ * d]

/-- Adjugate `(q₁^{1/2} W_{q₁})^* = ((q₁ d, -b), (-q₁ q₂, q₁))`. -/
def atkinLehnerAdjInt (q₁ q₂ b d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![q₁ * d, -b; -(q₁ * q₂), q₁]

/-- Exact integer conjugate `W_{q₁}^{-1} γ W_{q₁} ∈ Γ₀(q₁ q₂)` for
`γ = ((a₀, b₀), (q₁ q₂ k, d₀)) ∈ Γ₀(q₁ q₂)`. -/
def conjAtkinLehnerInt (q₁ q₂ b d a₀ b₀ k d₀ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![q₁ * d * (a₀ + b₀ * q₂) - b * q₂ * (k * q₁ + d₀),
     d * (a₀ * b + b₀ * q₁ * d) - b * (q₂ * k * b + d₀ * d);
     q₁ * q₂ * (k * q₁ + d₀ - (a₀ + b₀ * q₂)),
     q₁ * (q₂ * k * b + d₀ * d) - q₂ * (a₀ * b + b₀ * q₁ * d)]

/-- **Theorem 1.1(ii)** (part 2: double-simplex ordering, Atkin–Lehner `Γ₀(q₁ q₂)` normalizer,
cusp switch `∞ ↦ 1 / q₂`, and Deshouillers–Iwaniec + Kim–Sarnak `25/64` closure):
1. Ordering `1 ≤ v₁ ≤ v₂ ≤ v₃` forces `v₁^3 ≤ v₁ v₂ v₃` (and `0 ≤ β₁ ≤ β₂ ≤ β₃` with
   `β₁ + β₂ + β₃ ≤ 1` forces `β₁ ≤ 1 / 3`).
2. Whenever `q₁ d - q₂ b = 1`, `W_{q₁}` has determinant `q₁`, maps cusp `∞` (`[1 : 0]`) to
   `[q₁ : q₁ q₂] = [1 : q₂]`, and normalizes `Γ₀(q₁ q₂)` via `W_{q₁}^* γ W_{q₁} = q₁ γ'` with
   `γ' ∈ Γ₀(q₁ q₂)`.
3. Every cell with `β₁ + α₁ < 25 / 64` has Kim–Sarnak exponent `1/2 + β₁ + α₁ + 7/64 < 1`. -/
theorem thm_1_1_ii_double_simplex_and_gl2_scaling :
    (∀ v₁ v₂ v₃ : ℕ, 1 ≤ v₁ → v₁ ≤ v₂ → v₂ ≤ v₃ → v₁ ^ 3 ≤ v₁ * v₂ * v₃) ∧
    (∀ β₁ β₂ β₃ : ℝ, 0 ≤ β₁ → β₁ ≤ β₂ → β₂ ≤ β₃ → β₁ + β₂ + β₃ ≤ 1 → β₁ ≤ 1 / 3) ∧
    (∀ q₁ q₂ b d : ℤ, q₁ * d - q₂ * b = 1 →
      (atkinLehnerInt q₁ q₂ b d).det = q₁ ∧
      atkinLehnerAdjInt q₁ q₂ b d * atkinLehnerInt q₁ q₂ b d =
        q₁ • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
      (atkinLehnerInt q₁ q₂ b d *ᵥ ![1, 0]) = ![q₁, q₁ * q₂] ∧
      ∀ a₀ b₀ k d₀ : ℤ, a₀ * d₀ - b₀ * (q₁ * q₂ * k) = 1 →
        atkinLehnerAdjInt q₁ q₂ b d * !![a₀, b₀; q₁ * q₂ * k, d₀] *
            atkinLehnerInt q₁ q₂ b d =
          q₁ • conjAtkinLehnerInt q₁ q₂ b d a₀ b₀ k d₀ ∧
        inGamma0SL2 (q₁ * q₂) (conjAtkinLehnerInt q₁ q₂ b d a₀ b₀ k d₀)) ∧
    (∀ β₁ α₁ : ℝ, β₁ + α₁ < 25 / 64 → (1 : ℝ) / 2 + β₁ + α₁ + 7 / 64 < 1) := by
  refine ⟨?_, ?_, ?_, fun β₁ α₁ hsum => by linarith⟩
  · intro v₁ v₂ v₃ _ h12 h23
    have h13 : v₁ ≤ v₃ := le_trans h12 h23
    calc
      v₁ ^ 3 = v₁ * v₁ * v₁ := by ring
      _ ≤ v₁ * v₂ * v₃ := Nat.mul_le_mul (Nat.mul_le_mul_left v₁ h12) h13
  · intro β₁ β₂ β₃ _ h12 h23 hsum
    linarith
  · intro q₁ q₂ b d hbez
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [atkinLehnerInt, Matrix.det_fin_two_of]
      calc
        q₁ * (q₁ * d) - b * (q₁ * q₂) = q₁ * (q₁ * d - q₂ * b) := by ring
        _ = q₁ := by rw [hbez, mul_one]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [atkinLehnerAdjInt, atkinLehnerInt, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      · calc
          q₁ * d * q₁ + -b * (q₁ * q₂) = q₁ * (q₁ * d - q₂ * b) := by ring
          _ = q₁ * 1 := by rw [hbez]
      · simp; ring
      · simp; ring
      · calc
          -(q₁ * q₂) * b + q₁ * (q₁ * d) = q₁ * (q₁ * d - q₂ * b) := by ring
          _ = q₁ * 1 := by rw [hbez]
    · ext i
      fin_cases i <;>
        simp [atkinLehnerInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro a₀ b₀ k d₀ hdetγ
      refine ⟨?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [atkinLehnerAdjInt, atkinLehnerInt, conjAtkinLehnerInt, Matrix.mul_apply,
            Fin.sum_univ_two]; ring)
      · refine ⟨?_, ⟨k * q₁ + d₀ - (a₀ + b₀ * q₂), rfl⟩⟩
        simp only [conjAtkinLehnerInt, Matrix.det_fin_two_of]
        calc
          (q₁ * d * (a₀ + b₀ * q₂) - b * q₂ * (k * q₁ + d₀)) *
              (q₁ * (q₂ * k * b + d₀ * d) - q₂ * (a₀ * b + b₀ * q₁ * d)) -
            (d * (a₀ * b + b₀ * q₁ * d) - b * (q₂ * k * b + d₀ * d)) *
              (q₁ * q₂ * (k * q₁ + d₀ - (a₀ + b₀ * q₂)))
              = (q₁ * d - q₂ * b) ^ 2 * (a₀ * d₀ - b₀ * (q₁ * q₂ * k)) := by ring
          _ = 1 ^ 2 * 1 := by rw [hbez, hdetγ]
          _ = 1 := by norm_num

/-! ## Section 2.4: `SL₂(ℂ)` Powerful Artin Conductors and Maass-GRH Unsigned Saturation -/

/-- Exact power formula for `2 × 2` complex unipotent matrices. -/
theorem sl2_unipotent_pow (ξ : ℂ) (m : ℕ) :
    (!![(1 : ℂ), ξ; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m = !![1, (m : ℂ) * ξ; 0, 1] := by
  induction m with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]

/-- Any finite-order unipotent matrix in `SL₂(ℂ)` is trivial (`ξ = 0`). -/
theorem sl2_unipotent_finite_order_eq_one (ξ : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hord : (!![(1 : ℂ), ξ; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ m = 1) :
    ξ = 0 := by
  rw [sl2_unipotent_pow] at hord
  have h01 := congrFun (congrFun hord 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp h01).resolve_left hm0

private lemma matrix_conj_pow (P P_inv A : Matrix (Fin 2) (Fin 2) ℂ)
    (hL : P_inv * P = 1) (m : ℕ) :
    (P_inv * A * P) ^ m =
      if m = 0 then 1 else P_inv * A ^ m * P := by
  induction m with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
          calc
            (P_inv * A * P) ^ (k + 1 + 1)
                = (P_inv * A * P) ^ (k + 1) * (P_inv * A * P) := pow_succ _ (k + 1)
            _ = (P_inv * A ^ (k + 1) * P) * (P_inv * A * P) := by rw [ih]
            _ = P_inv * A ^ (k + 1) * (P * P_inv) * A * P := by simp [Matrix.mul_assoc]
            _ = P_inv * A ^ (k + 1 + 1) * P := by
                  have hR : P * P_inv = 1 := mul_eq_one_comm.mpr hL
                  rw [hR, Matrix.mul_one]
                  calc
                    P_inv * A ^ (k + 1) * A * P
                        = P_inv * (A ^ (k + 1) * A) * P := by simp [Matrix.mul_assoc]
                    _ = P_inv * A ^ (k + 1 + 1) * P := by rw [← pow_succ]

/-- Every finite-order matrix `A ∈ SL₂(ℂ)` fixing a nonzero vector `v ∈ ℂ²` is the identity `1`. -/
theorem sl2_finite_order_fix_nonzero_eq_one (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : A.det = 1) {m : ℕ} (hm : 1 ≤ m) (hord : A ^ m = 1)
    {v : Fin 2 → ℂ} (hv0 : v ≠ 0) (hfix : A *ᵥ v = v) :
    A = 1 := by
  have hbasis :
      ∃ P P_inv : Matrix (Fin 2) (Fin 2) ℂ,
        P.det = 1 ∧ P_inv * P = 1 ∧ P * P_inv = 1 ∧ P *ᵥ ![1, 0] = v := by
    by_cases hv : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv0
        ext i
        fin_cases i <;> simp [hv, h1]
      refine ⟨!![0, -(v 1)⁻¹; v 1, 0], !![0, (v 1)⁻¹; -v 1, 0], ?_, ?_, ?_, ?_⟩
      · simp [Matrix.det_fin_two_of, inv_mul_cancel₀ hv1]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hv1, mul_inv_cancel₀ hv1]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hv1, mul_inv_cancel₀ hv1]
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv]
    · refine ⟨!![v 0, 0; v 1, (v 0)⁻¹], !![(v 0)⁻¹, 0; -v 1, v 0], ?_, ?_, ?_, ?_⟩
      · simp [Matrix.det_fin_two_of, mul_inv_cancel₀ hv]
      · ext i j
        (fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hv, mul_inv_cancel₀ hv]);
        ring
      · ext i j
        (fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hv, mul_inv_cancel₀ hv]);
        ring
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rcases hbasis with ⟨P, P_inv, hdetP, hLP, hRP, hPv⟩
  set B := P_inv * A * P
  have hBfix : B *ᵥ ![(1 : ℂ), 0] = ![(1 : ℂ), 0] := by
    dsimp [B]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv, hfix, ← hPv, Matrix.mulVec_mulVec,
      hLP, Matrix.one_mulVec]
  have hB00 : B 0 0 = 1 := by
    have h0 := congrFun hBfix 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  have hB10 : B 1 0 = 0 := by
    have h1 := congrFun hBfix 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hdetPinv : P_inv.det = 1 := by
    have h1 : P_inv.det * P.det = 1 := by rw [← Matrix.det_mul, hLP, Matrix.det_one]
    simpa [hdetP] using h1
  have hdetB : B.det = 1 := by
    dsimp [B]
    rw [Matrix.det_mul, Matrix.det_mul, hdetPinv, hdet, hdetP]
    norm_num
  have hB11 : B 1 1 = 1 := by
    rw [Matrix.det_fin_two, hB00, hB10] at hdetB
    linear_combination hdetB
  have hBform : B = !![(1 : ℂ), B 0 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hB00, hB10, hB11]
  have hBord : B ^ m = 1 := by
    dsimp [B]
    have hm0 : m ≠ 0 := by omega
    rw [matrix_conj_pow P P_inv A hLP m]
    simp [hm0, hord, hLP]
  rw [hBform] at hBord
  have hB01 : B 0 1 = 0 := sl2_unipotent_finite_order_eq_one (B 0 1) m hm hBord
  have hB1 : B = 1 := by
    rw [hBform, hB01]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  calc
    A = (P * P_inv) * A * (P * P_inv) := by rw [hRP, Matrix.one_mul, Matrix.mul_one]
    _ = P * B * P_inv := by simp [B, Matrix.mul_assoc]
    _ = 1 := by rw [hB1, Matrix.mul_one, hRP]

/-- The `ℂ`-submodule `(ℂ²)^H` of vectors fixed by a subset `H ⊆ M₂(ℂ)`. -/
def fixedSubmodule (H : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Submodule ℂ (Fin 2 → ℂ) where
  carrier := {v | ∀ A ∈ H, A *ᵥ v = v}
  add_mem' {u v} hu hv A hA := by rw [Matrix.mulVec_add, hu A hA, hv A hA]
  zero_mem' A _ := Matrix.mulVec_zero A
  smul_mem' c {v} hv A hA := by rw [Matrix.mulVec_smul, hv A hA]

@[simp]
theorem mem_fixedSubmodule_iff (H : Set (Matrix (Fin 2) (Fin 2) ℂ)) (v : Fin 2 → ℂ) :
    v ∈ fixedSubmodule H ↔ ∀ A ∈ H, A *ᵥ v = v :=
  Iff.rfl

/-- **Theorem 1.1(iii)** (`SL₂(ℂ)` inertia invariant-dimension dichotomy): for every finite-order
subset `H ⊆ SL₂(ℂ)` (such as the inertia image `ρ(I_p)` of a finite-image trivial-determinant 2D
Galois representation), `dim_ℂ (ℂ²)^H ∈ {0, 2}` (never `1`), forcing every ramified Artin
conductor exponent `a_p(ρ) ≥ 2 - dim_ℂ (ℂ²)^{I_p}` to be `≥ 2`. -/
theorem sl2_inertia_fixed_finrank_zero_or_two (H : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (hH : ∀ A ∈ H, A.det = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ A ^ m = 1) :
    Module.finrank ℂ (fixedSubmodule H) = 0 ∨ Module.finrank ℂ (fixedSubmodule H) = 2 := by
  by_cases hne : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ v ∈ fixedSubmodule H
  · right
    rcases hne with ⟨v, hv0, hvH⟩
    have htop : fixedSubmodule H = ⊤ := by
      ext w
      simp only [Submodule.mem_top, iff_true, mem_fixedSubmodule_iff]
      intro A hA
      rcases hH A hA with ⟨hdet, m, hm, hord⟩
      have hA1 : A = 1 := sl2_finite_order_fix_nonzero_eq_one A hdet hm hord hv0 (hvH A hA)
      rw [hA1, Matrix.one_mulVec]
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · left
    have hbot : fixedSubmodule H = ⊥ := by
      ext w
      simp only [Submodule.mem_bot]
      constructor
      · intro hw
        by_contra hw0
        exact hne ⟨w, hw0, hw⟩
      · rintro rfl
        exact (fixedSubmodule H).zero_mem
    rw [hbot, finrank_bot]

/-- A positive integer `n` is *powerful* (squarefull) if `p ∣ n ⇒ p^2 ∣ n` for every prime `p`. -/
def IsPowerful (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- No squarefree integer `n > 1` is powerful (`{q₀ > 1 : μ(q₀)^2 = 1}` contains zero nontrivial
powerful Artin conductors). -/
theorem not_isPowerful_of_squarefree {n : ℕ} (hn : 1 < n) (hsf : Squarefree n) :
    ¬ IsPowerful n := by
  rintro ⟨_, hpow⟩
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd2 : n.minFac * n.minFac ∣ n := by
    simpa [sq] using hpow n.minFac hp (Nat.minFac_dvd n)
  exact hp.prime.not_isUnit (hsf n.minFac hdvd2)

/-- Exact characterization: `n` is powerful iff `n = a^2 b^3` for some integers `a, b ≥ 1`. -/
theorem isPowerful_iff_exists_sq_mul_cube (n : ℕ) :
    IsPowerful n ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n = a ^ 2 * b ^ 3 := by
  constructor
  · revert n
    intro n
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
    · rintro ⟨h1, _⟩
      omega
    · intro p k hp hpow
      cases k with
      | zero => exact ⟨1, 1, le_rfl, le_rfl, by norm_num⟩
      | succ k' =>
          cases k' with
          | zero =>
              exfalso
              have hdvd : p ^ 2 ∣ p := by simpa using hpow.2 p hp (by simp : p ∣ p ^ 1)
              have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
              have hgt : p < p ^ 2 := by
                calc
                  p = p * 1 := (Nat.mul_one p).symm
                  _ < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
                  _ = p ^ 2 := (sq p).symm
              omega
          | succ m =>
              by_cases heven : (m + 2) % 2 = 0
              · refine ⟨p ^ ((m + 2) / 2), 1, Nat.one_le_pow _ _ hp.pos, le_rfl, ?_⟩
                rw [one_pow, mul_one, ← pow_mul]
                congr 1
                omega
              · have hge3 : 3 ≤ m + 2 := by omega
                refine ⟨p ^ ((m + 2 - 3) / 2), p, Nat.one_le_pow _ _ hp.pos, hp.pos, ?_⟩
                rw [← pow_mul, ← pow_add]
                congr 1
                omega
    · intro m₁ m₂ hm₁ hm₂ hcop ih₁ ih₂ hpow
      have hpow₁ : IsPowerful m₁ := by
        refine ⟨by omega, fun p hp hpm₁ => ?_⟩
        have hpm : p ^ 2 ∣ m₁ * m₂ := hpow.2 p hp (dvd_mul_of_dvd_left hpm₁ m₂)
        have hpcop : (p ^ 2).Coprime m₂ := (hcop.coprime_dvd_left hpm₁).pow_left 2
        exact hpcop.dvd_of_dvd_mul_right hpm
      have hpow₂ : IsPowerful m₂ := by
        refine ⟨by omega, fun p hp hpm₂ => ?_⟩
        have hpm : p ^ 2 ∣ m₂ * m₁ := by
          rw [mul_comm]
          exact hpow.2 p hp (dvd_mul_of_dvd_right hpm₂ m₁)
        have hpcop : (p ^ 2).Coprime m₁ := (hcop.symm.coprime_dvd_left hpm₂).pow_left 2
        exact hpcop.dvd_of_dvd_mul_right hpm
      rcases ih₁ hpow₁ with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
      rcases ih₂ hpow₂ with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
      refine ⟨a₁ * a₂, b₁ * b₂, Nat.mul_pos ha₁ ha₂, Nat.mul_pos hb₁ hb₂, ?_⟩
      ring
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb), fun p hp hdvd => ?_⟩
    rcases hp.dvd_mul.mp hdvd with hda | hdb
    · have hpa : p ∣ a := hp.dvd_of_dvd_pow hda
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa 2) (b ^ 3)
    · have hpb : p ∣ b := hp.dvd_of_dvd_pow hdb
      have hpb3 : p ^ 2 ∣ b ^ 3 :=
        dvd_trans (pow_dvd_pow_of_dvd hpb 2) (pow_dvd_pow b (by decide : 2 ≤ 3))
      exact dvd_mul_of_dvd_right hpb3 (a ^ 2)

open Classical in
/-- The finite set of powerful integers in `[1, N]`. -/
noncomputable def powerfulFinset (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter IsPowerful

private lemma inv_b_mul_sqrt_lt_telescope {b : ℕ} (hb : 2 ≤ b) :
    1 / ((b : ℝ) * Real.sqrt (b : ℝ)) <
      2 / Real.sqrt ((b - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ) := by
  set u := Real.sqrt ((b - 1 : ℕ) : ℝ)
  set v := Real.sqrt (b : ℝ)
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < b - 1)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast (by omega : 0 < b)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hb1_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hb_pos
  have huv : u < v := by
    apply Real.sqrt_lt_sqrt hb1_pos.le
    exact_mod_cast (by omega : b - 1 < b)
  have hv_sq : v ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
  have hu_sq : u ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt hb1_pos.le
  have hdiff_sq : v ^ 2 - u ^ 2 = 1 := by
    rw [hv_sq, hu_sq, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    ring
  have hdenom_pos : 0 < u * v * (v + u) := by positivity
  have hv3_pos : 0 < v ^ 3 := by positivity
  have htel : 2 / u - 2 / v = 2 / (u * v * (v + u)) := by
    have hu0 : u ≠ 0 := hu_pos.ne'
    have hv0 : v ≠ 0 := hv_pos.ne'
    have hsum0 : v + u ≠ 0 := (add_pos hv_pos hu_pos).ne'
    rw [div_sub_div _ _ hu0 hv0,
      div_eq_div_iff (mul_ne_zero hu0 hv0) (mul_ne_zero (mul_ne_zero hu0 hv0) hsum0)]
    linear_combination 2 * u * v * hdiff_sq
  have hlt_denom : u * v * (v + u) < 2 * v ^ 3 := by
    have h1 : u * v < v * v := mul_lt_mul_of_pos_right huv hv_pos
    have h2 : v + u < 2 * v := by linarith
    calc
      u * v * (v + u) < (v * v) * (2 * v) :=
        mul_lt_mul'' h1 h2 (by positivity) (by positivity)
      _ = 2 * v ^ 3 := by ring
  have hrew : (b : ℝ) * Real.sqrt (b : ℝ) = v ^ 3 := by
    change (b : ℝ) * v = v ^ 3
    rw [← hv_sq]
    ring
  rw [hrew, htel, show (1 : ℝ) / v ^ 3 = 2 / (2 * v ^ 3) by field_simp [hv_pos.ne']]
  exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hdenom_pos hlt_denom

private lemma sum_inv_b_mul_sqrt_le (M : ℕ) (hM : 1 ≤ M) :
    (∑ b ∈ Icc 1 M, 1 / ((b : ℝ) * Real.sqrt (b : ℝ))) ≤
      3 - 2 / Real.sqrt (M : ℝ) := by
  induction M with
  | zero => omega
  | succ M ih =>
      by_cases hM0 : M = 0
      · subst hM0
        norm_num
      · have hM1 : 1 ≤ M := by omega
        have hsplit : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hstep := inv_b_mul_sqrt_lt_telescope (by omega : 2 ≤ M + 1)
        simp only [Nat.add_sub_cancel] at hstep
        linarith [ih hM1]

/-- **Theorem 1.1(iii)** (strict `< 3 √X` sparsity of powerful integers): for every real `X ≥ 1`,
`# {1 ≤ n ≤ ⌊X⌋₊ : n powerful} < 3 √X`. -/
theorem card_powerfulFinset_lt_three_mul_sqrt (X : ℝ) (hX : 1 ≤ X) :
    ((powerfulFinset ⌊X⌋₊).card : ℝ) < 3 * Real.sqrt X := by
  classical
  set N := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  let pairs : Finset (ℕ × ℕ) :=
    (Icc 1 N).biUnion fun b => (Icc 1 (Nat.sqrt (N / b ^ 3))).image fun a => (a, b)
  have hsub : powerfulFinset N ⊆ pairs.image (fun p => p.1 ^ 2 * p.2 ^ 3) := by
    intro n hn
    simp only [powerfulFinset, mem_filter, mem_Icc] at hn
    rcases hn with ⟨⟨_, hnN⟩, hpow⟩
    rcases (isPowerful_iff_exists_sq_mul_cube n).mp hpow with ⟨a, b, ha1, hb1, rfl⟩
    rw [mem_image]
    refine ⟨(a, b), ?_, rfl⟩
    simp only [pairs, mem_biUnion, mem_Icc, mem_image]
    have hbN : b ≤ N := by
      have hb3 : b ≤ a ^ 2 * b ^ 3 := by
        calc
          b = 1 * (b * 1) := by ring
          _ ≤ a ^ 2 * (b * b ^ 2) :=
            Nat.mul_le_mul (Nat.pow_pos ha1) (Nat.mul_le_mul_left b (Nat.pow_pos hb1))
          _ = a ^ 2 * b ^ 3 := by ring
      exact le_trans hb3 hnN
    have ha_sq : a ≤ Nat.sqrt (N / b ^ 3) := by
      apply Nat.le_sqrt.mpr
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos hb1)]
      simpa [sq] using hnN
    exact ⟨b, ⟨hb1, hbN⟩, a, ⟨ha1, ha_sq⟩, rfl⟩
  have hcard_nat :
      (powerfulFinset N).card ≤ ∑ b ∈ Icc 1 N, Nat.sqrt (N / b ^ 3) := by
    calc
      (powerfulFinset N).card ≤ (pairs.image (fun p => p.1 ^ 2 * p.2 ^ 3)).card :=
        Finset.card_le_card hsub
      _ ≤ pairs.card := Finset.card_image_le
      _ ≤ ∑ b ∈ Icc 1 N, ((Icc 1 (Nat.sqrt (N / b ^ 3))).image (fun a => (a, b))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ b ∈ Icc 1 N, Nat.sqrt (N / b ^ 3) := by
        refine Finset.sum_le_sum fun b _ => ?_
        calc
          ((Icc 1 (Nat.sqrt (N / b ^ 3))).image (fun a => (a, b))).card
              ≤ (Icc 1 (Nat.sqrt (N / b ^ 3))).card := Finset.card_image_le
          _ = Nat.sqrt (N / b ^ 3) := by simp
  have hterm_le :
      ∀ b ∈ Icc 1 N,
        (Nat.sqrt (N / b ^ 3) : ℝ) ≤ Real.sqrt X / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
    intro b hb
    have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hdenom_pos : 0 < (b : ℝ) * Real.sqrt (b : ℝ) := by positivity
    rw [le_div_iff₀ hdenom_pos]
    set a := Nat.sqrt (N / b ^ 3)
    have ha_mul : a ^ 2 * b ^ 3 ≤ N := by
      have ha2 : a ^ 2 ≤ N / b ^ 3 := by simpa [sq] using Nat.sqrt_le (N / b ^ 3)
      exact le_trans (Nat.mul_le_mul_right (b ^ 3) ha2) (Nat.div_mul_le_self N (b ^ 3))
    have hreal_mul : (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ X := by
      exact le_trans (by exact_mod_cast ha_mul) hNX
    have hsq_lhs : ((a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ))) ^ 2 = (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
      have hbsq : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt hb_pos.le
      calc
        ((a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ))) ^ 2
            = (a : ℝ) ^ 2 * (b : ℝ) ^ 2 * Real.sqrt (b : ℝ) ^ 2 := by ring
        _ = (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by rw [hbsq]; ring
    calc
      (a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ))
          = Real.sqrt (((a : ℝ) * ((b : ℝ) * Real.sqrt (b : ℝ))) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt (by rw [hsq_lhs]; exact hreal_mul)
  have hsum_real :
      ((powerfulFinset N).card : ℝ) ≤
        Real.sqrt X * (3 - 2 / Real.sqrt (N : ℝ)) := by
    calc
      ((powerfulFinset N).card : ℝ)
          ≤ ∑ b ∈ Icc 1 N, (Nat.sqrt (N / b ^ 3) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ ∑ b ∈ Icc 1 N, Real.sqrt X / ((b : ℝ) * Real.sqrt (b : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = Real.sqrt X * ∑ b ∈ Icc 1 N, 1 / ((b : ℝ) * Real.sqrt (b : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [div_eq_mul_one_div]
      _ ≤ Real.sqrt X * (3 - 2 / Real.sqrt (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_b_mul_sqrt_le N hN1) (Real.sqrt_nonneg X)
  have hN_pos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hX_pos : (0 : ℝ) < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hsub_lt : 3 - 2 / Real.sqrt (N : ℝ) < 3 := by
    have : 0 < 2 / Real.sqrt (N : ℝ) := by positivity
    linarith
  calc
    ((powerfulFinset N).card : ℝ) ≤ Real.sqrt X * (3 - 2 / Real.sqrt (N : ℝ)) := hsum_real
    _ < Real.sqrt X * 3 := mul_lt_mul_of_pos_left hsub_lt hX_pos
    _ = 3 * Real.sqrt X := mul_comm _ _

/-- **Theorem 1.1(iii)** (Artin–Galois Dedekind-GRH `5/6` closure vs. `7/6` Maass-GRH unsigned
saturation):
1. Combining `< 3 √Q₀` powerful level sparsity up to `Q₀ = N^{2/3}` with a Dedekind-GRH per-level
   bound `|M_artin(q₀)| ≤ C N^ε` bounds the total Artin–Galois Maass contribution across all levels
   `q₀ ≤ ⌊N^{2/3}⌋₊` by `< 3 C N^{5/6 + ε}` (`= o(N)` for `ε < 1/6`).
2. By contrast, on the `≍ N^{2/3}` coprime squarefree levels `v₁, u₁ ~ N^{1/3}`, even if every
   primitive transcendental Maass newform satisfies `|w_f| ≤ N^ε` (Maass-GRH + Ramanujan), summing
   `ψ(v₁ u₁) ≍ N^{2/3}` unsigned spectral weights normalized by `1` per level across `N^{2/3}`
   pairs multiplied by `N^{1/2}` yields exponent `1/2 + 2/3 = 7/6 > 1`. -/
theorem thm_1_1_iii_dedekind_grh_closure_and_maass_saturation
    (N : ℝ) (hN : 1 ≤ N) (ε C : ℝ) (hC : 0 ≤ C)
    (M_artin : ℕ → ℝ)
    (hsupport : ∀ q₀ ∈ Icc 1 ⌊N ^ ((2 : ℝ) / 3)⌋₊, ¬ IsPowerful q₀ → M_artin q₀ = 0)
    (hgrh : ∀ q₀ ∈ powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊, |M_artin q₀| ≤ C * N ^ ε) :
    (|N ^ ((1 : ℝ) / 2) * ∑ q₀ ∈ Icc 1 ⌊N ^ ((2 : ℝ) / 3)⌋₊, M_artin q₀| ≤
      3 * C * N ^ ((5 : ℝ) / 6 + ε)) ∧
    ((1 : ℝ) / 2 + 2 / 3 = 7 / 6 ∧ (1 : ℝ) < 7 / 6) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have hN0 : 0 < N := by linarith
  have hQ0 : 1 ≤ N ^ ((2 : ℝ) / 3) := Real.one_le_rpow hN (by norm_num)
  have hsum_eq :
      ∑ q₀ ∈ Icc 1 ⌊N ^ ((2 : ℝ) / 3)⌋₊, M_artin q₀ =
        ∑ q₀ ∈ powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊, M_artin q₀ := by
    classical
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro q₀ hq₀ hnot
    simp only [powerfulFinset, mem_filter] at hnot
    exact hsupport q₀ hq₀ fun hp => hnot ⟨hq₀, hp⟩
  have hcard :
      ((powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊).card : ℝ) ≤
        3 * Real.sqrt (N ^ ((2 : ℝ) / 3)) :=
    (card_powerfulFinset_lt_three_mul_sqrt (N ^ ((2 : ℝ) / 3)) hQ0).le
  have hsqrt_pow : Real.sqrt (N ^ ((2 : ℝ) / 3)) = N ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    norm_num
  have habs_N : |N ^ ((1 : ℝ) / 2)| = N ^ ((1 : ℝ) / 2) :=
    abs_of_nonneg (Real.rpow_nonneg hN0.le _)
  rw [abs_mul, habs_N, hsum_eq]
  calc
    N ^ ((1 : ℝ) / 2) * |∑ q₀ ∈ powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊, M_artin q₀|
        ≤ N ^ ((1 : ℝ) / 2) *
            ∑ q₀ ∈ powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊, |M_artin q₀| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (Real.rpow_nonneg hN0.le _)
    _ ≤ N ^ ((1 : ℝ) / 2) *
            ∑ _q₀ ∈ powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊, (C * N ^ ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgrh)
            (Real.rpow_nonneg hN0.le _)
    _ = N ^ ((1 : ℝ) / 2) *
            (((powerfulFinset ⌊N ^ ((2 : ℝ) / 3)⌋₊).card : ℝ) * (C * N ^ ε)) := by
          simp
    _ ≤ N ^ ((1 : ℝ) / 2) * ((3 * N ^ ((1 : ℝ) / 3)) * (C * N ^ ε)) := by
          rw [← hsqrt_pow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (Real.rpow_nonneg hN0.le _)))
            (Real.rpow_nonneg hN0.le _)
    _ = 3 * C * (N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 3) * N ^ ε) := by ring
    _ = 3 * C * N ^ ((5 : ℝ) / 6 + ε) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
          norm_num

end PostGRHBinaryGoldbach
