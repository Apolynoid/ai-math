module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QuadraticPolytopes.InverseFreeKloosterman

/-!
# Boolean Multiplicity Capping, 5-Tier Countermodel Collapse, Partial Matrix Poisson, and `Kl₃`

This module formalizes **Theorem 1.3(i)–(ii)** of
`paper_quadratic_duality_polytopes_countermodels.tex`:

* **Theorem 1.3(i)** (`thm_1_3_i_boolean_cap_sub_sqrt_countermodel_collapse`, `07ZZM`
  Eq. `(7.178)`): sub-`√N₀` single-prime Eratosthenes `Ω ≥ 3` quartet/trio extinction, critical
  Buchstab–Boolean threshold `log((1 - α) / α) < 1 ↔ 1 / (e + 1) < α`, clamped Box-LP dual-ramp
  zero-overshoot, and universal Boolean `[0, 1]` pigeonhole Goldbach positivity
  `∑_{n ∈ P, N₀ - n ∈ P} w_n w_{N₀ - n} ≥ 2 ∑_{n ∈ S} w_n - |S| - 2 |C|` destroying the 5-tier
  fake-weight countermodel hierarchy.
* **Theorem 1.3(ii)** (`thm_1_3_ii_partial_matrix_poisson_and_kl3_isolation`, `07ZZM`
  Eqs. `(7.179)`–`(7.180)`): exact complex `ZMod q` partial 2D smooth-entry matrix Poisson
  transform `∑_{a, d ∈ ZMod q} e_q(h a d + ξ_a a + ξ_d d) = q e_q(-ξ_a ξ_d h⁻¹)`, splitting the
  `ξ_a ξ_d = 0` Ramanujan hyperbola shell from the `ξ_a ξ_d ≠ 0` Kloosterman spectrum
  (`47 / 64 < 3 / 4 ⟹ 127 / 128 < 1`), together with prime-modulus zero-mode collapse
  `∑_{b ∈ (ZMod p)ˣ} S(n₀ b⁻¹, c^*; p) = -c_p(c^*)` and arbitrary-modulus non-zero mode reduction
  `∑_{b ∈ (ZMod m)ˣ} S(n₀ b⁻¹, c^*; m) e_m(β b) = Kl₃(n₀ β c^*; m)`.
-/

@[expose] public section

open Finset

namespace QuadraticPolytopes

/-! ## Section 4.1: Theorem 1.3(i) — Boolean `[0, 1]` Capping and 5-Tier Countermodel Collapse -/

/-- **Theorem 1.3(i)** (`07ZZJ`/`07ZZM` Eq. `(7.178)`):
1. Sub-`√N₀` single-prime `Ω ≥ 3` extinction: if `N₀ ≤ (z + 1)^3` and `q₁, q₂, q₃ > z`, then
   `N₀ ≤ q₁ * q₂ * q₃` (zero `Ω ≥ 3` quartets or trios survive in `[1, N₀)`).
2. Critical Buchstab–Boolean threshold `α_* = 1 / (e + 1)`: for `0 < α < 1`,
   `log((1 - α) / α) < 1 ↔ 1 / (exp 1 + 1) < α`.
3. Clamped Box-LP dual-ramp zero-overshoot: `max 0 (log_n - c_n - log_N0 * ω_z) = 0` whenever
   `log_n ≤ log_N0`, `0 ≤ log_N0`, `0 ≤ c_n`, and `1 ≤ ω_z`.
4. Universal Boolean `[0, 1]` pigeonhole Goldbach positivity: on any `N₀`-symmetric set `S = P ∪ C`
   (`Disjoint P C`, `n ∈ S → N₀ - n ∈ S`) and Boolean-capped weight `0 ≤ w_n ≤ 1`,
   `2 ∑_{n ∈ S} w_n - |S| - 2 |C| ≤ ∑_{n ∈ P, N₀ - n ∈ P} w_n w_{N₀ - n}`. -/
theorem thm_1_3_i_boolean_cap_sub_sqrt_countermodel_collapse :
    (∀ N₀ z q₁ q₂ q₃ : ℕ,
      N₀ ≤ (z + 1) ^ 3 → z < q₁ → z < q₂ → z < q₃ → N₀ ≤ q₁ * q₂ * q₃) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      (Real.log ((1 - α) / α) < 1 ↔ 1 / (Real.exp 1 + 1) < α)) ∧
    (∀ (log_n c_n log_N0 : ℝ) (ω_z : ℕ),
      0 ≤ c_n → 0 ≤ log_N0 → log_n ≤ log_N0 → 1 ≤ ω_z →
      max (0 : ℝ) (log_n - c_n - log_N0 * (ω_z : ℝ)) = 0) ∧
    (∀ (N₀ : ℕ) (S P C : Finset ℕ) (w : ℕ → ℝ),
      S = P ∪ C → Disjoint P C →
      (∀ n ∈ S, N₀ - n ∈ S ∧ N₀ - (N₀ - n) = n) →
      (∀ n ∈ S, 0 ≤ w n ∧ w n ≤ 1) →
      2 * (∑ n ∈ S, w n) - (S.card : ℝ) - 2 * (C.card : ℝ) ≤
        ∑ n ∈ P.filter (fun n => N₀ - n ∈ P), w n * w (N₀ - n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N₀ z q₁ q₂ q₃ hN h1 h2 h3
    have h1' : z + 1 ≤ q₁ := h1
    have h2' : z + 1 ≤ q₂ := h2
    have h3' : z + 1 ≤ q₃ := h3
    calc
      N₀ ≤ (z + 1) ^ 3 := hN
      _ = (z + 1) * (z + 1) * (z + 1) := by ring
      _ ≤ (q₁ * q₂) * q₃ := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
      _ = q₁ * q₂ * q₃ := by ring
  · intro α hα0 _hα1
    have hpos : 0 < (1 - α) / α := div_pos (by linarith) hα0
    have hexp_pos : 0 < Real.exp 1 + 1 := by linarith [Real.exp_pos 1]
    rw [Real.log_lt_iff_lt_exp hpos, div_lt_iff₀ hα0, div_lt_iff₀ hexp_pos]
    constructor <;> intro h <;> linarith
  · intro log_n c_n log_N0 ω_z hc hM hlog hom
    have homR : (1 : ℝ) ≤ (ω_z : ℝ) := by exact_mod_cast hom
    have hpen : log_N0 * 1 ≤ log_N0 * (ω_z : ℝ) := mul_le_mul_of_nonneg_left homR hM
    exact max_eq_left (by linarith)
  · intro N₀ S P C w hS hdisj hinv hw
    have hrefl_sum : (∑ n ∈ S, w (N₀ - n)) = ∑ n ∈ S, w n := by
      refine Finset.sum_bij (fun n _ => N₀ - n) ?_ ?_ ?_ ?_
      · intro n hn; exact (hinv n hn).1
      · intro a ha b hb hab
        calc
          a = N₀ - (N₀ - a) := (hinv a ha).2.symm
          _ = N₀ - (N₀ - b) := by rw [hab]
          _ = b := (hinv b hb).2
      · intro b hb
        exact ⟨N₀ - b, (hinv b hb).1, (hinv b hb).2⟩
      · intros; rfl
    have htot_lb :
        2 * (∑ n ∈ S, w n) - (S.card : ℝ) ≤ ∑ n ∈ S, w n * w (N₀ - n) := by
      have hpt :
          ∀ n ∈ S, w n + w (N₀ - n) - 1 ≤ w n * w (N₀ - n) := by
        intro n hn
        have h1 := hw n hn
        have h2 := hw (N₀ - n) (hinv n hn).1
        nlinarith
      calc
        2 * (∑ n ∈ S, w n) - (S.card : ℝ)
            = (∑ n ∈ S, w n) + (∑ n ∈ S, w (N₀ - n)) - ∑ _n ∈ S, (1 : ℝ) := by
                rw [hrefl_sum, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        _ = ∑ n ∈ S, (w n + w (N₀ - n) - 1) := by
              simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ ≤ ∑ n ∈ S, w n * w (N₀ - n) := Finset.sum_le_sum hpt
    set G := P.filter (fun n => N₀ - n ∈ P)
    have hG_sub : G ⊆ S := by
      intro n hn
      rw [hS]
      exact Finset.mem_union_left C (Finset.mem_filter.mp hn).1
    have hsplit :
        (∑ n ∈ S, w n * w (N₀ - n)) =
          (∑ n ∈ G, w n * w (N₀ - n)) + ∑ n ∈ S \ G, w n * w (N₀ - n) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hG_sub]
    have hbad_sub :
        S \ G ⊆ C ∪ C.image (fun c => N₀ - c) := by
      intro n hn
      rw [Finset.mem_sdiff] at hn
      rcases hn with ⟨hnS, hnG⟩
      rw [hS, Finset.mem_union] at hnS
      rcases hnS with hnP | hnC
      · have hnotP : N₀ - n ∉ P := fun h =>
          hnG (Finset.mem_filter.mpr ⟨hnP, h⟩)
        have hpartnerS : N₀ - n ∈ S := (hinv n (by rw [hS]; exact Finset.mem_union_left C hnP)).1
        rw [hS, Finset.mem_union] at hpartnerS
        have hpartnerC : N₀ - n ∈ C := hpartnerS.resolve_left hnotP
        refine Finset.mem_union_right C (Finset.mem_image.mpr ⟨N₀ - n, hpartnerC, ?_⟩)
        exact (hinv n (by rw [hS]; exact Finset.mem_union_left C hnP)).2
      · exact Finset.mem_union_left _ hnC
    have hbad_card : ((S \ G).card : ℝ) ≤ 2 * (C.card : ℝ) := by
      have h1 : (S \ G).card ≤ (C ∪ C.image (fun c => N₀ - c)).card :=
        Finset.card_le_card hbad_sub
      have h2 : (C ∪ C.image (fun c => N₀ - c)).card ≤ C.card + C.card :=
        le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
      have hnat : (S \ G).card ≤ 2 * C.card := by omega
      exact_mod_cast hnat
    have hbad_ub :
        (∑ n ∈ S \ G, w n * w (N₀ - n)) ≤ 2 * (C.card : ℝ) := by
      calc
        (∑ n ∈ S \ G, w n * w (N₀ - n))
            ≤ ∑ _n ∈ S \ G, (1 : ℝ) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnS : n ∈ S := (Finset.mem_sdiff.mp hn).1
                have h1 := hw n hnS
                have h2 := hw (N₀ - n) (hinv n hnS).1
                nlinarith
        _ = ((S \ G).card : ℝ) := by simp
        _ ≤ 2 * (C.card : ℝ) := hbad_card
    linarith

/-! ## Section 4.2: Theorem 1.3(ii) — Partial Matrix Poisson and Rank-3 `Kl₃` -/

/-- Ramanujan sum `c_m(k) = ∑_{x ∈ (ℤ/mℤ)ˣ} e_m(k x)` on `ZMod m`. -/
noncomputable def ramanujanZMod (m : ℕ) [NeZero m] (k : ZMod m) : ℂ :=
  ∑ x : (ZMod m)ˣ, zmodAddChar m (k * (x : ZMod m))

/-- Deligne's rank-3 hyper-Kloosterman sum
`Kl₃(A; m) = ∑_{u, v ∈ (ℤ/mℤ)ˣ} e_m(u + v + A u⁻¹ v⁻¹)`. -/
noncomputable def hyperKloosterman3 (m : ℕ) [NeZero m] (A : ZMod m) : ℂ :=
  ∑ u : (ZMod m)ˣ, ∑ v : (ZMod m)ˣ,
    zmodAddChar m ((u : ZMod m) + (v : ZMod m) +
      A * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((v⁻¹ : (ZMod m)ˣ) : ZMod m))

/-- Partial 2D smooth-entry matrix Poisson transform on `ZMod q`:
`P₂(h, ξ_a, ξ_d; q) = ∑_{a, d ∈ ZMod q} e_q(h a d + ξ_a a + ξ_d d)`. -/
noncomputable def partialMatrixPoisson (q : ℕ) [NeZero q] (h : (ZMod q)ˣ)
    (ξ_a ξ_d : ZMod q) : ℂ :=
  ∑ a : ZMod q, ∑ d : ZMod q,
    zmodAddChar q ((h : ZMod q) * a * d + ξ_a * a + ξ_d * d)

/-- Exact closed-form evaluation `P₂(h, ξ_a, ξ_d; q) = q · e_q(-ξ_a ξ_d h⁻¹)` for every modulus
`q ≥ 1`. -/
theorem partialMatrixPoisson_eval (q : ℕ) [NeZero q] (h : (ZMod q)ˣ) (ξ_a ξ_d : ZMod q) :
    partialMatrixPoisson q h ξ_a ξ_d =
      (q : ℂ) * zmodAddChar q (-(ξ_a * ξ_d) * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
  unfold partialMatrixPoisson
  rw [Finset.sum_comm]
  have hinner :
      ∀ d : ZMod q,
        (∑ a : ZMod q, zmodAddChar q ((h : ZMod q) * a * d + ξ_a * a + ξ_d * d)) =
          zmodAddChar q (ξ_d * d) *
            ∑ a : ZMod q, zmodAddChar q (((h : ZMod q) * d + ξ_a) * a) := by
    intro d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← zmodAddChar_add]
    congr 1
    ring
  simp_rw [hinner, sum_zmodAddChar_mul]
  set d₀ : ZMod q := -ξ_a * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
  have hd₀ : (h : ZMod q) * d₀ + ξ_a = 0 := by
    dsimp [d₀]
    calc
      (h : ZMod q) * (-ξ_a * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)) + ξ_a
          = -ξ_a * ((h : ZMod q) * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)) + ξ_a := by ring
      _ = 0 := by rw [Units.mul_inv]; ring
  have herase :
      (∑ d ∈ (Finset.univ : Finset (ZMod q)).erase d₀,
        zmodAddChar q (ξ_d * d) *
          (if (h : ZMod q) * d + ξ_a = 0 then (q : ℂ) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    have hne : d ≠ d₀ := (Finset.mem_erase.mp hd).1
    have hnz : (h : ZMod q) * d + ξ_a ≠ 0 := by
      intro hz
      apply hne
      calc
        d = ((h⁻¹ : (ZMod q)ˣ) : ZMod q) * ((h : ZMod q) * d) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ((h⁻¹ : (ZMod q)ˣ) : ZMod q) * (-ξ_a) := by
              have h1 : (h : ZMod q) * d = -ξ_a := eq_neg_of_add_eq_zero_left hz
              rw [h1]
        _ = d₀ := by dsimp [d₀]; ring
    rw [ite_eq_right hnz, mul_zero]
  rw [herase, add_zero, ite_eq_left hd₀]
  dsimp [d₀]
  have harg : ξ_d * (-ξ_a * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)) =
      -(ξ_a * ξ_d) * ((h⁻¹ : (ZMod q)ˣ) : ZMod q) := by ring
  rw [harg, mul_comm]

/-- **Theorem 1.3(ii)** (`07ZZM` Eqs. `(7.179)`–`(7.180)`):
1. Partial 2D smooth-entry matrix Poisson transform splits identically into the Ramanujan hyperbola
   shell `q · c_q(m')` when `ξ_a ξ_d = 0` and `q · S(m', ξ_a ξ_d; q)` in general, while the
   Level-1 off-diagonal quartet cuspidal exponent closes at `(96 + 2 * 32 + (64 + 14 + 16)) / 256
   = 127 / 128 < 1`.
2. Prime-modulus zero-mode collapse: for any prime `p`, `n₀ ∈ (ZMod p)ˣ`, and `c_star ∈ ZMod p`,
   `∑_{b ∈ (ZMod p)ˣ} S(n₀ b⁻¹, c_star; p) = -c_p(c_star)`.
3. Arbitrary-modulus non-zero mode Deligne `Kl₃` identity: for any modulus `m ≥ 1`,
   `n₀, β ∈ (ZMod m)ˣ`, and `c_star ∈ ZMod m`,
   `∑_{b ∈ (ZMod m)ˣ} S(n₀ b⁻¹, c_star; m) e_m(β b) = Kl₃(n₀ β c_star; m)`. -/
theorem thm_1_3_ii_partial_matrix_poisson_and_kl3_isolation :
    (∀ (q : ℕ) [NeZero q] (m' ξ_a ξ_d : ZMod q),
      (∑ h : (ZMod q)ˣ, zmodAddChar q (-m' * (h : ZMod q)) *
        partialMatrixPoisson q h ξ_a ξ_d) =
      (q : ℂ) * kloostermanZMod q m' (ξ_a * ξ_d) ∧
      (ξ_a * ξ_d = 0 →
        (∑ h : (ZMod q)ˣ, zmodAddChar q (-m' * (h : ZMod q)) *
          partialMatrixPoisson q h ξ_a ξ_d) =
        (q : ℂ) * ramanujanZMod q m')) ∧
    (((96 : ℝ) + 2 * 32 + (64 + 14 + 16)) / 256 = 127 / 128 ∧ (127 : ℝ) / 128 < 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n₀ : (ZMod p)ˣ) (c_star : ZMod p),
      (∑ b : (ZMod p)ˣ,
        kloostermanZMod p ((n₀ : ZMod p) * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) c_star) =
      -ramanujanZMod p c_star) ∧
    (∀ (m : ℕ) [NeZero m] (n₀ β : (ZMod m)ˣ) (c_star : ZMod m),
      (∑ b : (ZMod m)ˣ,
        kloostermanZMod m ((n₀ : ZMod m) * ((b⁻¹ : (ZMod m)ˣ) : ZMod m)) c_star *
          zmodAddChar m ((β : ZMod m) * (b : ZMod m))) =
      hyperKloosterman3 m ((n₀ : ZMod m) * (β : ZMod m) * c_star)) := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro q _ m' ξ_a ξ_d
    have hkloos :
        (∑ h : (ZMod q)ˣ, zmodAddChar q (-m' * (h : ZMod q)) *
          partialMatrixPoisson q h ξ_a ξ_d) =
        (q : ℂ) * kloostermanZMod q m' (ξ_a * ξ_d) := by
      simp_rw [partialMatrixPoisson_eval]
      have hpull :
          (∑ h : (ZMod q)ˣ,
            zmodAddChar q (-m' * (h : ZMod q)) *
              ((q : ℂ) * zmodAddChar q (-(ξ_a * ξ_d) * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)))) =
          (q : ℂ) * ∑ h : (ZMod q)ˣ,
            zmodAddChar q (-m' * (h : ZMod q) +
              -(ξ_a * ξ_d) * ((h⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [zmodAddChar_add]
        ring
      rw [hpull]
      congr 1
      unfold kloostermanZMod
      rw [← Equiv.sum_comp (Equiv.neg (ZMod q)ˣ)]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hneg_inv : (-h)⁻¹ = -(h⁻¹) := by
        have hu : (-h) * (-(h⁻¹)) = 1 := by
          apply Units.ext
          push_cast
          calc
            -(h : ZMod q) * -((h⁻¹ : (ZMod q)ˣ) : ZMod q)
                = (h : ZMod q) * ((h⁻¹ : (ZMod q)ˣ) : ZMod q) := by ring
            _ = 1 := Units.mul_inv h
        calc
          (-h)⁻¹ = (-h)⁻¹ * ((-h) * -(h⁻¹)) := by rw [hu, mul_one]
          _ = ((-h)⁻¹ * (-h)) * -(h⁻¹) := by rw [mul_assoc]
          _ = -(h⁻¹) := by rw [inv_mul_cancel, one_mul]
      change zmodAddChar q (-m' * ↑(-h) + -(ξ_a * ξ_d) * ↑(-h)⁻¹) =
        zmodAddChar q (m' * ↑h + ξ_a * ξ_d * ↑h⁻¹)
      rw [hneg_inv]
      push_cast
      congr 1
      ring
    refine ⟨hkloos, fun hzero => ?_⟩
    rw [hkloos, hzero]
    congr 1
    unfold kloostermanZMod ramanujanZMod
    refine Finset.sum_congr rfl fun x _ => by simp
  · intro p _ n₀ c_star
    unfold kloostermanZMod ramanujanZMod
    rw [Finset.sum_comm]
    have hfact :
        (∑ h : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
          zmodAddChar p
            ((n₀ : ZMod p) * ((b⁻¹ : (ZMod p)ˣ) : ZMod p) * (h : ZMod p) +
              c_star * ((h⁻¹ : (ZMod p)ˣ) : ZMod p))) =
        ∑ h : (ZMod p)ˣ,
          zmodAddChar p (c_star * ((h⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          ∑ b : (ZMod p)ˣ,
            zmodAddChar p
              (((n₀ : ZMod p) * (h : ZMod p)) * ((b⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← zmodAddChar_add]
      congr 1
      ring
    rw [hfact]
    have hb_sum :
        ∀ h : (ZMod p)ˣ,
          (∑ b : (ZMod p)ˣ,
            zmodAddChar p (((n₀ : ZMod p) * (h : ZMod p)) * ((b⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          -1 := by
      intro h
      have hinv :
          (∑ b : (ZMod p)ˣ,
            zmodAddChar p (((n₀ : ZMod p) * (h : ZMod p)) * ((b⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          ∑ u : (ZMod p)ˣ, zmodAddChar p (((n₀ : ZMod p) * (h : ZMod p)) * (u : ZMod p)) :=
        Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)
          (fun u => zmodAddChar p (((n₀ : ZMod p) * (h : ZMod p)) * (u : ZMod p)))
      rw [hinv, sum_units_zmodAddChar_mul,
        ite_eq_right (mul_ne_zero (Units.ne_zero n₀) (Units.ne_zero h)), zero_sub]
    simp_rw [hb_sum, mul_neg_one, Finset.sum_neg_distrib]
    congr 1
    exact Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)
      (fun u => zmodAddChar p (c_star * (u : ZMod p)))
  · intro m _ n₀ β c_star
    unfold kloostermanZMod hyperKloosterman3
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (bh : (ZMod m)ˣ × (ZMod m)ˣ) _ => (β * bh.1, n₀ * bh.1⁻¹ * bh.2))
      (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      ?_ ?_ ?_
    · intro ⟨b₁, h₁⟩ _ ⟨b₂, h₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      have hb_eq : b₁ = b₂ := mul_left_cancel hu
      subst hb_eq
      exact Prod.ext rfl (mul_left_cancel hv)
    · intro ⟨u, v⟩ _
      refine ⟨(β⁻¹ * u, (β⁻¹ * u) * n₀⁻¹ * v),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · dsimp; group
      · dsimp; group
    · intro ⟨b, h⟩ _
      dsimp
      rw [← zmodAddChar_add]
      congr 1
      have hinv1 : (((β * b)⁻¹ : (ZMod m)ˣ) : ZMod m) =
          ((b⁻¹ : (ZMod m)ˣ) : ZMod m) * ((β⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        rw [mul_inv_rev]; rfl
      have hinv2 : (((n₀ * b⁻¹ * h)⁻¹ : (ZMod m)ˣ) : ZMod m) =
          ((h⁻¹ : (ZMod m)ˣ) : ZMod m) * (b : ZMod m) * ((n₀⁻¹ : (ZMod m)ˣ) : ZMod m) := by
        have hg : (n₀ * b⁻¹ * h)⁻¹ = h⁻¹ * b * n₀⁻¹ := by group
        rw [hg]; rfl
      rw [hinv1, hinv2]
      have hbb : (b : ZMod m) * ((b⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv b
      have hββ : (β : ZMod m) * ((β⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv β
      have hnn : (n₀ : ZMod m) * ((n₀⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv n₀
      calc
        (n₀ : ZMod m) * ((b⁻¹ : (ZMod m)ˣ) : ZMod m) * (h : ZMod m) +
            c_star * ((h⁻¹ : (ZMod m)ˣ) : ZMod m) + (β : ZMod m) * (b : ZMod m)
            = (β : ZMod m) * (b : ZMod m) +
                (n₀ : ZMod m) * ((b⁻¹ : (ZMod m)ˣ) : ZMod m) * (h : ZMod m) +
                c_star * ((h⁻¹ : (ZMod m)ˣ) : ZMod m) *
                  ((n₀ : ZMod m) * ((n₀⁻¹ : (ZMod m)ˣ) : ZMod m)) *
                  ((β : ZMod m) * ((β⁻¹ : (ZMod m)ˣ) : ZMod m)) *
                  ((b : ZMod m) * ((b⁻¹ : (ZMod m)ˣ) : ZMod m)) := by
                    rw [hnn, hββ, hbb]; ring
        _ = (β : ZMod m) * (b : ZMod m) +
              (n₀ : ZMod m) * ((b⁻¹ : (ZMod m)ˣ) : ZMod m) * (h : ZMod m) +
              (n₀ : ZMod m) * (β : ZMod m) * c_star *
                (((b⁻¹ : (ZMod m)ˣ) : ZMod m) * ((β⁻¹ : (ZMod m)ˣ) : ZMod m)) *
                (((h⁻¹ : (ZMod m)ˣ) : ZMod m) * (b : ZMod m) * ((n₀⁻¹ : (ZMod m)ˣ) : ZMod m)) := by
                  ring

end QuadraticPolytopes
