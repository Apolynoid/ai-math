module

public import PostGRHBinaryGoldbach.CramerLevelElimination

/-!
# Optimal-`λ_*` Variance Projection, Short-Divisor LCM Parity Inflation, and Tensor Cut Barriers

This module formalizes Section 6 (**Theorem 1.5(i)–(iii)**, `thm:projection-parity-tensor`) of
`paper_post_grh_binary_goldbach_reductions.tex`:

* **Theorem 1.5(i)** (`thm_1_5_i_optimal_projection_and_cs_squeeze`): exact Pythagorean completion
  of the square `V_λ = V_{λ_*} + W₀ (λ - λ_*)^2` at `λ_* = W₁ / W₀`, unique global optimality of
  `λ_*`, mismatch decomposition `V_1 = V_{λ_*} + (W₁ - W₀)^2 / W₀`, and the Cauchy–Schwarz
  one-sided squeeze inequality `L^2 ≤ W₁^2 ≤ U W₀` and `0 ≤ W₁ - L ≤ (U W₀ - L^2) / (2 L)`
  (**Equation (1.14)**).
* **Theorem 1.5(ii)** (`shortDivisors`, `shortDivisorLcm`, `shortDivisorWeight`,
  `shortDivisors_eq_divisors_lcm`, `thm_1_5_ii_lcm_fiber_and_majorant_inflation`): exact short
  divisor characterization `𝒟_{≤ D₀}(m) = divisors(L_{D₀}(m))` whenever `L_{D₀}(m) ≤ D₀`, LCM-fiber
  invariance of all linear short-divisor weights `W_β(m)`, indistinguishability of `s p_a p_b`
  (`τ₂^{box} ≥ 2`) and `s P` (`τ₂^{box} = 0`), false-positive majorant lower bound
  `∑ W_β(m) ≥ (V + 1)^2 + 2 |ℱ_fp|`, and strict logarithmic inflation constant
  `1 + (3/2) ln(2 / (2 - α₀)) > 1` (**Equation (1.15)**).
* **Theorem 1.5(iii)** (`semiprimeCountermodel`,
  `thm_1_5_iii_countermodel_rough_ceiling_and_atg_lp`): non-negative semiprime countermodel
  `A_model = Λ * Λ` vanishing on all primes (`(Λ * Λ)(p) = 0`) and taking value
  `2 (log p)(log q) > 0` on distinct prime products `p q`, ERH `z`-rough rank ceiling
  `α ≤ 1/(2r) ≤ 1/4` (`r ≥ 2`), `3`-leg equilateral min-cut LP (`min = 1` at `(0, 1/2, 1/2, 0)`),
  and `4`-leg regular tetrahedral pairwise cut lower bound `∑_{i < j} y_{ij} ≥ 3/2 > 1`.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction

namespace PostGRHBinaryGoldbach

/-! ## Section 6.1: Pythagorean Optimal-`λ_*` Projection and Cauchy–Schwarz Squeeze -/

/-- **Theorem 1.5(i) & Equation (1.14)**:
1. Exact Pythagorean orthogonal projection identity `V_λ = V_{λ_*} + W₀ (λ - λ_*)^2` at
   `λ_* = W₁ / W₀` (`W₀ > 0`), unique optimality `V_λ ≥ V_{λ_*}` (with equality iff `λ = λ_*`),
   mismatch identity `V_1 = V_{λ_*} + (W₁ - W₀)^2 / W₀`, and Cauchy–Schwarz `W₁^2 ≤ W₂ W₀`.
2. One-sided Cauchy–Schwarz squeeze: whenever `W₂ ≤ U` and `0 < L ≤ W₁`,
   `L^2 ≤ W₁^2 ≤ U W₀` and `0 ≤ W₁ - L ≤ (U W₀ - L^2) / (2 L)`. -/
theorem thm_1_5_i_optimal_projection_and_cs_squeeze {ι : Type*} (I : Finset ι) (S M : ι → ℝ)
    (hW₀ : 0 < ∑ i ∈ I, (M i) ^ 2) :
    let W₀ := ∑ i ∈ I, (M i) ^ 2
    let W₁ := ∑ i ∈ I, S i * M i
    let W₂ := ∑ i ∈ I, (S i) ^ 2
    let V_var : ℝ → ℝ := fun lam => ∑ i ∈ I, (S i - lam * M i) ^ 2
    let lam_star := W₁ / W₀
    (∀ lam : ℝ, V_var lam = (W₂ - W₁ ^ 2 / W₀) + W₀ * (lam - lam_star) ^ 2) ∧
    (V_var lam_star = W₂ - W₁ ^ 2 / W₀) ∧
    (∀ lam : ℝ, V_var lam_star ≤ V_var lam ∧ (V_var lam = V_var lam_star ↔ lam = lam_star)) ∧
    (V_var 1 = V_var lam_star + (W₁ - W₀) ^ 2 / W₀) ∧
    (0 ≤ V_var lam_star ∧ W₁ ^ 2 ≤ W₂ * W₀) ∧
    (∀ U L : ℝ, W₂ ≤ U → 0 < L → L ≤ W₁ →
      L ^ 2 ≤ W₁ ^ 2 ∧ W₁ ^ 2 ≤ U * W₀ ∧
      0 ≤ W₁ - L ∧ W₁ - L ≤ (U * W₀ - L ^ 2) / (2 * L)) := by
  dsimp only
  set W₀ := ∑ i ∈ I, (M i) ^ 2
  set W₁ := ∑ i ∈ I, S i * M i
  set W₂ := ∑ i ∈ I, (S i) ^ 2
  set V_var : ℝ → ℝ := fun lam => ∑ i ∈ I, (S i - lam * M i) ^ 2
  set lam_star := W₁ / W₀
  have hW₀_ne : W₀ ≠ 0 := hW₀.ne'
  have hquad : ∀ lam : ℝ, V_var lam = W₂ - 2 * lam * W₁ + lam ^ 2 * W₀ := by
    intro lam
    dsimp [V_var, W₀, W₁, W₂]
    have hexp :
        (∑ i ∈ I, (S i - lam * M i) ^ 2) =
          ∑ i ∈ I, ((S i) ^ 2 - 2 * lam * (S i * M i) + lam ^ 2 * (M i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpyth : ∀ lam : ℝ, V_var lam = (W₂ - W₁ ^ 2 / W₀) + W₀ * (lam - lam_star) ^ 2 := by
    intro lam
    rw [hquad lam]
    dsimp [lam_star]
    field_simp [hW₀_ne]
    ring
  have hstar_val : V_var lam_star = W₂ - W₁ ^ 2 / W₀ := by
    rw [hpyth lam_star]
    ring
  have hstar_nonneg : 0 ≤ V_var lam_star :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : W₁ ^ 2 ≤ W₂ * W₀ := by
    have h0 : 0 ≤ W₂ - W₁ ^ 2 / W₀ := by rwa [← hstar_val]
    have hmul : 0 ≤ (W₂ - W₁ ^ 2 / W₀) * W₀ := mul_nonneg h0 hW₀.le
    have hrew : (W₂ - W₁ ^ 2 / W₀) * W₀ = W₂ * W₀ - W₁ ^ 2 := by
      field_simp [hW₀_ne]
    linarith
  refine ⟨hpyth, hstar_val, ?_, ?_, ⟨hstar_nonneg, hcs⟩, ?_⟩
  · intro lam
    change V_var lam_star ≤ V_var lam ∧ (V_var lam = V_var lam_star ↔ lam = lam_star)
    rw [hpyth lam, ← hstar_val]
    constructor
    · have hterm : 0 ≤ W₀ * (lam - lam_star) ^ 2 := mul_nonneg hW₀.le (sq_nonneg _)
      linarith
    · constructor
      · intro heq
        have hzero : W₀ * (lam - lam_star) ^ 2 = 0 := by linarith
        have hsq0 : (lam - lam_star) ^ 2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hW₀_ne
        have hsub0 : lam - lam_star = 0 := sq_eq_zero_iff.mp hsq0
        linarith
      · rintro rfl
        ring
  · change V_var 1 = V_var lam_star + (W₁ - W₀) ^ 2 / W₀
    rw [hpyth 1, ← hstar_val]
    dsimp [lam_star]
    field_simp [hW₀_ne]
    ring
  · intro U L hU hL hLW₁
    have hL2_le : L ^ 2 ≤ W₁ ^ 2 := pow_le_pow_left₀ hL.le hLW₁ 2
    have hW1_UW0 : W₁ ^ 2 ≤ U * W₀ :=
      le_trans hcs (mul_le_mul_of_nonneg_right hU hW₀.le)
    refine ⟨hL2_le, hW1_UW0, by linarith, ?_⟩
    have h2L_pos : 0 < 2 * L := by linarith
    rw [le_div_iff₀ h2L_pos]
    have hprod_le : (W₁ - L) * (2 * L) ≤ (W₁ - L) * (W₁ + L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

/-! ## Section 6.2: Short-Divisor LCM-Fiber Characterization and Parity Inflation -/

/-- The truncated divisor set `𝒟_{≤ D₀}(m) = {d ∈ divisors(m) : d ≤ D₀}`. -/
def shortDivisors (D₀ m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => d ≤ D₀)

/-- The short-divisor least common multiple `L_{D₀}(m) = lcm 𝒟_{≤ D₀}(m)`. -/
def shortDivisorLcm (D₀ m : ℕ) : ℕ :=
  (shortDivisors D₀ m).lcm id

/-- Any linear short-divisor weight `W_β(m) = ∑_{d ∣ m, d ≤ D₀} β_d`. -/
def shortDivisorWeight (D₀ : ℕ) (β : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ shortDivisors D₀ m, β d

/-- Exact short-divisor LCM characterization: whenever `m ≥ 1` and `L_{D₀}(m) ≤ D₀`,
`𝒟_{≤ D₀}(m) = divisors(L_{D₀}(m))` (and `1 ≤ L_{D₀}(m)` with `L_{D₀}(m) ∣ m`). -/
theorem shortDivisors_eq_divisors_lcm {D₀ m : ℕ} (hm : 1 ≤ m)
    (hL : shortDivisorLcm D₀ m ≤ D₀) :
    1 ≤ shortDivisorLcm D₀ m ∧
    shortDivisorLcm D₀ m ∣ m ∧
    shortDivisors D₀ m = (shortDivisorLcm D₀ m).divisors := by
  have hm0 : m ≠ 0 := by omega
  have hL_dvd_m : shortDivisorLcm D₀ m ∣ m := by
    unfold shortDivisorLcm
    exact Finset.lcm_dvd fun d hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hL0 : shortDivisorLcm D₀ m ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hL_dvd_m
  have hL_pos : 1 ≤ shortDivisorLcm D₀ m := Nat.one_le_iff_ne_zero.mpr hL0
  refine ⟨hL_pos, hL_dvd_m, ?_⟩
  ext d
  simp only [shortDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd_m, _⟩, hd_le⟩
    have hd_mem : d ∈ shortDivisors D₀ m := by
      simp [shortDivisors, Nat.mem_divisors, hm0, hd_m, hd_le]
    exact ⟨Finset.dvd_lcm hd_mem, hL0⟩
  · rintro ⟨hd_L, _⟩
    have hd_m : d ∣ m := dvd_trans hd_L hL_dvd_m
    have hd_le : d ≤ D₀ := le_trans (Nat.le_of_dvd hL_pos hd_L) hL
    exact ⟨⟨hd_m, hm0⟩, hd_le⟩

private lemma shortDivisors_mul_prime_gt {D₀ A q : ℕ} (hA : 1 ≤ A) (hq : q.Prime)
    (hgt : D₀ < q) :
    shortDivisors D₀ (A * q) = shortDivisors D₀ A := by
  have hA0 : A ≠ 0 := by omega
  have hAq0 : A * q ≠ 0 := Nat.mul_ne_zero hA0 hq.ne_zero
  ext d
  simp only [shortDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd_Aq, _⟩, hd_le⟩
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hAq0 hd_Aq
    have hq_ndvd : ¬ (q ∣ d) := by
      intro hqd
      have hle : q ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd
      omega
    have hcop : d.Coprime q := (hq.coprime_iff_not_dvd.mpr hq_ndvd).symm
    exact ⟨⟨hcop.dvd_of_dvd_mul_right hd_Aq, hA0⟩, hd_le⟩
  · rintro ⟨⟨hd_A, _⟩, hd_le⟩
    exact ⟨⟨dvd_mul_of_dvd_left hd_A q, hAq0⟩, hd_le⟩

private lemma shortDivisors_self_of_le {D₀ s : ℕ} (hs : 1 ≤ s) (hle : s ≤ D₀) :
    shortDivisors D₀ s = s.divisors := by
  have hs0 : s ≠ 0 := by omega
  ext d
  simp only [shortDivisors, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · rintro ⟨hd_s, _⟩
    exact ⟨⟨hd_s, hs0⟩, le_trans (Nat.le_of_dvd hs hd_s) hle⟩

/-- **Theorem 1.5(ii) & Equation (1.15)**:
1. Exact LCM-fiber set equality `𝒟_{≤ D₀}(m) = divisors(L_{D₀}(m))` and fiber constancy
   `L_{D₀}(m₁) = L_{D₀}(m₂) ≤ D₀ ⇒ W_β(m₁) = W_β(m₂)`.
2. Explicit parity indistinguishability between box semiprime multiples `s p_a p_b ∈ [V^2, 4V^2]`
   (`τ₂^{box} ≥ 2`) and single large-prime multiples `s P ∈ [V^2, 4V^2]` (`τ₂^{box} = 0`,
   `P > max(2V, D₀)` prime), forcing `W_β(s P) = W_β(s p_a p_b) ≥ 2`.
3. False-positive majorant lower bound `∑_{m = V^2}^{4V^2} W_β(m) ≥ (V + 1)^2 + 2 |ℱ_fp|` and
   strict logarithmic inflation constant `1 + (3/2) ln(2 / (2 - min(α, 1 - α))) > 1` for all
   `0 < α < 1` (with `2 / (2 - α₀) = 4/3` at `α = 1/2`). -/
theorem thm_1_5_ii_lcm_fiber_and_majorant_inflation :
    (∀ (D₀ m₁ m₂ : ℕ) (β : ℕ → ℝ),
      1 ≤ m₁ → 1 ≤ m₂ →
      shortDivisorLcm D₀ m₁ = shortDivisorLcm D₀ m₂ →
      shortDivisorLcm D₀ m₁ ≤ D₀ →
      shortDivisorWeight D₀ β m₁ = shortDivisorWeight D₀ β m₂) ∧
    (∀ (V D₀ s p_a p_b P : ℕ) (β : ℕ → ℝ),
      1 ≤ V → 2 ≤ s → s ≤ D₀ →
      p_a.Prime → p_b.Prime → P.Prime →
      D₀ < p_a → D₀ < p_b → D₀ < P → 2 * V < P →
      s * p_a ∈ Icc V (2 * V) → p_b ∈ Icc V (2 * V) →
      s * P ∈ Icc (V ^ 2) (4 * V ^ 2) →
      (∀ m ∈ Icc (V ^ 2) (4 * V ^ 2), (tau2Box V m : ℝ) ≤ shortDivisorWeight D₀ β m) →
      shortDivisors D₀ (s * p_a * p_b) = s.divisors ∧
      shortDivisors D₀ (s * P) = s.divisors ∧
      2 ≤ tau2Box V (s * p_a * p_b) ∧
      tau2Box V (s * P) = 0 ∧
      (2 : ℝ) ≤ shortDivisorWeight D₀ β (s * P)) ∧
    (∀ (V D₀ : ℕ) (β : ℕ → ℝ) (F_fp : Finset ℕ),
      F_fp ⊆ Icc (V ^ 2) (4 * V ^ 2) →
      (∀ m ∈ Icc (V ^ 2) (4 * V ^ 2), (tau2Box V m : ℝ) ≤ shortDivisorWeight D₀ β m) →
      (∀ m ∈ F_fp, tau2Box V m = 0 ∧ (2 : ℝ) ≤ shortDivisorWeight D₀ β m) →
      ((V + 1 : ℕ) : ℝ) ^ 2 + 2 * (F_fp.card : ℝ) ≤
        ∑ m ∈ Icc (V ^ 2) (4 * V ^ 2), shortDivisorWeight D₀ β m) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      let α₀ := min α (1 - α)
      0 < α₀ ∧ α₀ ≤ 1 / 2 ∧
      1 < 1 + ((3 : ℝ) / 2) * Real.log (2 / (2 - α₀)) ∧
      (α = 1 / 2 → 2 / (2 - α₀) = 4 / 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D₀ m₁ m₂ β hm₁ hm₂ heq hle
    unfold shortDivisorWeight
    have h1 := (shortDivisors_eq_divisors_lcm hm₁ hle).2.2
    have h2 := (shortDivisors_eq_divisors_lcm hm₂ (heq ▸ hle)).2.2
    rw [h1, h2, heq]
  · intro V D₀ s p_a p_b P β hV hs2 hsD hp_a hp_b hP hDa hDb hDP h2VP hspa hpb hsP hmaj
    have hs1 : 1 ≤ s := by omega
    have hspa1 : 1 ≤ s * p_a := Nat.mul_pos hs1 hp_a.pos
    have hdiv_semi : shortDivisors D₀ (s * p_a * p_b) = s.divisors := by
      rw [shortDivisors_mul_prime_gt hspa1 hp_b hDb,
        shortDivisors_mul_prime_gt hs1 hp_a hDa,
        shortDivisors_self_of_le hs1 hsD]
    have hdiv_prime : shortDivisors D₀ (s * P) = s.divisors := by
      rw [shortDivisors_mul_prime_gt hs1 hP hDP, shortDivisors_self_of_le hs1 hsD]
    have htau_ge2 : 2 ≤ tau2Box V (s * p_a * p_b) := by
      unfold tau2Box
      have hne_pair : (s * p_a, p_b) ≠ (p_b, s * p_a) := by
        intro hpair
        have heq_val : s * p_a = p_b := (Prod.mk.inj hpair).1
        have hdvd_ab : p_a ∣ p_b := ⟨s, by linarith⟩
        have hab_eq : p_a = p_b :=
          ((Nat.dvd_prime hp_b).mp hdvd_ab).resolve_left hp_a.ne_one
        rw [hab_eq] at heq_val
        have hpb_pos : 1 ≤ p_b := hp_b.pos
        nlinarith
      have hsub :
          ({(s * p_a, p_b), (p_b, s * p_a)} : Finset (ℕ × ℕ)) ⊆
            (Icc V (2 * V) ×ˢ Icc V (2 * V)).filter (fun p => p.1 * p.2 = s * p_a * p_b) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [mem_filter, mem_product]
          exact ⟨⟨hspa, hpb⟩, rfl⟩
        · rw [mem_filter, mem_product]
          exact ⟨⟨hpb, hspa⟩, mul_comm p_b (s * p_a)⟩
      calc
        2 = ({(s * p_a, p_b), (p_b, s * p_a)} : Finset (ℕ × ℕ)).card :=
          (Finset.card_pair hne_pair).symm
        _ ≤ ((Icc V (2 * V) ×ˢ Icc V (2 * V)).filter
              (fun p => p.1 * p.2 = s * p_a * p_b)).card :=
          Finset.card_le_card hsub
    have htau_zero : tau2Box V (s * P) = 0 := by
      unfold tau2Box
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp hprod
      simp only [mem_product, mem_Icc] at hp
      rcases hp with ⟨⟨hp1L, hp1R⟩, ⟨hp2L, hp2R⟩⟩
      have hP_dvd : P ∣ p.1 * p.2 := ⟨s, by linarith⟩
      rcases hP.dvd_mul.mp hP_dvd with hd1 | hd2
      · have hle : P ≤ p.1 := Nat.le_of_dvd (by omega) hd1
        omega
      · have hle : P ≤ p.2 := Nat.le_of_dvd (by omega) hd2
        omega
    have hsemi_box : s * p_a * p_b ∈ Icc (V ^ 2) (4 * V ^ 2) := by
      simp only [mem_Icc] at hspa hpb ⊢
      refine ⟨?_, ?_⟩
      · calc
          V ^ 2 = V * V := sq V
          _ ≤ (s * p_a) * p_b := Nat.mul_le_mul hspa.1 hpb.1
      · calc
          (s * p_a) * p_b ≤ (2 * V) * (2 * V) := Nat.mul_le_mul hspa.2 hpb.2
          _ = 4 * V ^ 2 := by ring
    have hW_eq : shortDivisorWeight D₀ β (s * P) = shortDivisorWeight D₀ β (s * p_a * p_b) := by
      unfold shortDivisorWeight
      rw [hdiv_prime, hdiv_semi]
    have hW_ge2 : (2 : ℝ) ≤ shortDivisorWeight D₀ β (s * P) := by
      rw [hW_eq]
      have h1 : (2 : ℝ) ≤ (tau2Box V (s * p_a * p_b) : ℝ) := by exact_mod_cast htau_ge2
      exact le_trans h1 (hmaj (s * p_a * p_b) hsemi_box)
    exact ⟨hdiv_semi, hdiv_prime, htau_ge2, htau_zero, hW_ge2⟩
  · intro V D₀ β F_fp hsub hmaj hfp
    classical
    set Box := Icc (V ^ 2) (4 * V ^ 2)
    have hpoint :
        ∀ m ∈ Box,
          (tau2Box V m : ℝ) + (if m ∈ F_fp then (2 : ℝ) else 0) ≤
            shortDivisorWeight D₀ β m := by
      intro m hm
      by_cases hmF : m ∈ F_fp
      · rcases hfp m hmF with ⟨ht0, hge2⟩
        simp [hmF, ht0, hge2]
      · simp [hmF, hmaj m hm]
    have hsum_tau : ∑ m ∈ Box, (tau2Box V m : ℝ) = ((V + 1 : ℕ) : ℝ) ^ 2 := by
      have hnat := (lemma_4_1_ii_tau2Box_sum_and_congruence_fiber V).1
      exact_mod_cast hnat
    have hsum_ind : (∑ m ∈ Box, if m ∈ F_fp then (2 : ℝ) else 0) = 2 * (F_fp.card : ℝ) := by
      rw [← Finset.sum_filter]
      have hfil : Box.filter (fun m => m ∈ F_fp) = F_fp := by
        ext m
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hfil, Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc
      ((V + 1 : ℕ) : ℝ) ^ 2 + 2 * (F_fp.card : ℝ)
          = (∑ m ∈ Box, (tau2Box V m : ℝ)) +
              ∑ m ∈ Box, (if m ∈ F_fp then (2 : ℝ) else 0) := by
            rw [hsum_tau, hsum_ind]
      _ = ∑ m ∈ Box, ((tau2Box V m : ℝ) + (if m ∈ F_fp then (2 : ℝ) else 0)) :=
            (Finset.sum_add_distrib).symm
      _ ≤ ∑ m ∈ Box, shortDivisorWeight D₀ β m := Finset.sum_le_sum hpoint
  · intro α hα0 hα1
    dsimp only
    set α₀ := min α (1 - α)
    have hα₀_pos : 0 < α₀ := lt_min hα0 (by linarith)
    have hα₀_le : α₀ ≤ 1 / 2 := by
      rcases min_cases α (1 - α) with ⟨h, hle⟩ | ⟨h, hlt⟩ <;> linarith
    have hratio_gt1 : 1 < 2 / (2 - α₀) := by
      have hden_pos : 0 < 2 - α₀ := by linarith
      rw [lt_div_iff₀ hden_pos]
      linarith
    have hlog_pos : 0 < Real.log (2 / (2 - α₀)) := Real.log_pos hratio_gt1
    refine ⟨hα₀_pos, hα₀_le, by linarith, ?_⟩
    intro hα_half
    have hα₀_half : α₀ = 1 / 2 := by
      dsimp [α₀]
      rw [hα_half]
      norm_num
    rw [hα₀_half]
    norm_num

/-! ## Section 6.3: Semiprime Countermodel `Λ * Λ`, Rough Ceiling, and Tensor Cut LPs -/

/-- Selberg–Bombieri zero-`(1 + 1)` semiprime parity countermodel `A_model = Λ * Λ`. -/
noncomputable def semiprimeCountermodel : ArithmeticFunction ℝ :=
  Λ * Λ

private lemma divisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).divisors = ({1, p, q, p * q} : Finset ℕ) := by
  have hpq0 : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  ext d
  simp only [Nat.mem_divisors, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hd_pq, _⟩
    have hg_p : Nat.gcd d p ∣ p := Nat.gcd_dvd_right d p
    rcases (Nat.dvd_prime hp).mp hg_p with hg1 | hgp
    · have hcop : d.Coprime p := Nat.coprime_iff_gcd_eq_one.mpr hg1
      have hd_q : d ∣ q := hcop.dvd_of_dvd_mul_left hd_pq
      rcases (Nat.dvd_prime hq).mp hd_q with hd1 | hdq
      · left; exact hd1
      · right; right; left; exact hdq
    · have hp_d : p ∣ d := by
        rw [← hgp]
        exact Nat.gcd_dvd_left d p
      rcases hp_d with ⟨k, rfl⟩
      have hk_q : k ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd_pq
      rcases (Nat.dvd_prime hq).mp hk_q with hk1 | hkq
      · right; left; rw [hk1, Nat.mul_one]
      · right; right; right; rw [hkq]
  · intro hmem
    refine ⟨?_, hpq0⟩
    rcases hmem with hd | hd | hd | hd <;> rw [hd]
    · exact one_dvd _
    · exact dvd_mul_right p q
    · exact dvd_mul_left q p

/-- **Theorem 1.5(iii)**:
1. Non-negativity `(Λ * Λ)(n) ≥ 0`, identical vanishing on all primes `(Λ * Λ)(p) = 0`, and exact
   strictly positive semiprime weight `(Λ * Λ)(p q) = 2 (log p)(log q) > 0` for distinct primes
   `p ≠ q`.
2. ERH `z`-rough prime-complement rank ceiling: `r ≥ 2` and `r α ≤ 1/2` force
   `α ≤ 1 / (2 r) ≤ 1/4`.
3. `3`-leg equilateral ATG min-cut LP has exact minimum `1` attained at `(0, 1/2, 1/2, 0)` (zero
   geometric excess), while `4`-leg regular tetrahedral pairwise wiring satisfies
   `∑_{1 ≤ i < j ≤ 4} y_{ij} ≥ 3/2 > 1` (attained at `y_{ij} = 1/4`). -/
theorem thm_1_5_iii_countermodel_rough_ceiling_and_atg_lp :
    (∀ n : ℕ, 0 ≤ semiprimeCountermodel n) ∧
    (∀ p : ℕ, p.Prime → semiprimeCountermodel p = 0) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      semiprimeCountermodel (p * q) = 2 * Real.log (p : ℝ) * Real.log (q : ℝ) ∧
      0 < semiprimeCountermodel (p * q)) ∧
    (∀ (r : ℕ) (α : ℝ), 2 ≤ r → (r : ℝ) * α ≤ 1 / 2 →
      α ≤ 1 / (2 * (r : ℝ)) ∧ 1 / (2 * (r : ℝ)) ≤ 1 / 4 ∧ α ≤ 1 / 4) ∧
    ((∀ x₁₂ x₁₃ x₂₃ x₁₂₃ : ℝ,
        0 ≤ x₁₂ → 0 ≤ x₁₃ → 0 ≤ x₂₃ → 0 ≤ x₁₂₃ → 1 ≤ x₁₃ + x₂₃ + x₁₂₃ →
        1 ≤ x₁₂ + x₁₃ + x₂₃ + ((3 : ℝ) / 2) * x₁₂₃) ∧
      ((0 : ℝ) + 1 / 2 + 1 / 2 + ((3 : ℝ) / 2) * 0 = 1)) ∧
    ((∀ y₁₂ y₁₃ y₁₄ y₂₃ y₂₄ y₃₄ : ℝ,
        1 ≤ y₁₃ + y₁₄ + y₂₃ + y₂₄ →
        1 ≤ y₁₂ + y₁₄ + y₂₃ + y₃₄ →
        1 ≤ y₁₂ + y₁₃ + y₂₄ + y₃₄ →
        (3 : ℝ) / 2 ≤ y₁₂ + y₁₃ + y₁₄ + y₂₃ + y₂₄ + y₃₄ ∧ (1 : ℝ) < 3 / 2) ∧
      ((1 : ℝ) / 4 + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 + 1 / 4 = 3 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold semiprimeCountermodel
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  · intro p hp
    unfold semiprimeCountermodel
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [mem_divisorsAntidiagonal] at hx
    rcases hx with ⟨hprod, _⟩
    have hx1_p : x.1 ∣ p := ⟨x.2, hprod.symm⟩
    rcases (Nat.dvd_prime hp).mp hx1_p with hx1 | hx1
    · simp [hx1]
    · have hx2 : x.2 = 1 := by
        have hmul : p * x.2 = p * 1 := by
          calc
            p * x.2 = x.1 * x.2 := by rw [hx1]
            _ = p * 1 := by rw [hprod, Nat.mul_one]
        exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
      simp [hx2]
  · intro p q hp hq hne
    have hval : semiprimeCountermodel (p * q) = 2 * Real.log (p : ℝ) * Real.log (q : ℝ) := by
      unfold semiprimeCountermodel
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun a b => Λ a * Λ b),
        divisors_mul_primes hp hq]
      have h1_not : (1 : ℕ) ∉ ({p, q, p * q} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨hp.ne_one.symm, hq.ne_one.symm, ?_⟩
        have hgt : 1 < p * q := Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩
        omega
      have hp_not : p ∉ ({q, p * q} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨hne, ?_⟩
        have hlt : p < p * q := by
          calc
            p = p * 1 := (Nat.mul_one p).symm
            _ < p * q := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
        omega
      have hq_not : q ∉ ({p * q} : Finset ℕ) := by
        simp only [mem_singleton]
        have hlt : q < p * q := by
          calc
            q = 1 * q := (Nat.one_mul q).symm
            _ < p * q := Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
        omega
      rw [Finset.sum_insert h1_not, Finset.sum_insert hp_not, Finset.sum_insert hq_not,
        Finset.sum_singleton]
      have hdiv_p : p * q / p = q := Nat.mul_div_right q hp.pos
      have hdiv_q : p * q / q = p := Nat.mul_div_left p hq.pos
      have hdiv_pq : p * q / (p * q) = 1 := Nat.div_self (Nat.mul_pos hp.pos hq.pos)
      rw [hdiv_p, hdiv_q, hdiv_pq, ArithmeticFunction.vonMangoldt_apply_one,
        ArithmeticFunction.vonMangoldt_apply_prime hp,
        ArithmeticFunction.vonMangoldt_apply_prime hq]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    have hlog_p : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlog_q : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    positivity
  · intro r α hr2 hrα
    have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by linarith
    have hα_le : α ≤ 1 / (2 * (r : ℝ)) := by
      rw [le_div_iff₀ h2r_pos]
      linarith
    have hinv_le : 1 / (2 * (r : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h2r_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    exact ⟨hα_le, hinv_le, le_trans hα_le hinv_le⟩
  · refine ⟨fun x₁₂ x₁₃ x₂₃ x₁₂₃ hx₁₂ _ _ hx₁₂₃ hcut => by linarith, by norm_num⟩
  · refine ⟨fun y₁₂ y₁₃ y₁₄ y₂₃ y₂₄ y₃₄ hc₁ hc₂ hc₃ => ⟨by linarith, by norm_num⟩, by norm_num⟩

end PostGRHBinaryGoldbach
