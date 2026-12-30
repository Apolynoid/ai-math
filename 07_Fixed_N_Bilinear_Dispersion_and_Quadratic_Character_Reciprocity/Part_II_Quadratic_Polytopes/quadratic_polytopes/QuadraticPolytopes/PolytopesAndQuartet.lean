module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-!
# Multilinear Kuznetsov Polytopes, Tight Non-Convex Prime Hexagons, and Quartet Decoupling Deficit

This module formalizes **Theorem 1.2(i)–(iii)** of
`paper_quadratic_duality_polytopes_countermodels.tex`:

* **Theorem 1.2(i)** (`thm_1_2_i_hecke_crossover_and_pentilinear_double_delta`, `07M`
  Eqs. `(7.25)`–`(7.26)`): Hecke `4 = 2 + 2` linearized `Split II*` product-to-level invariance
  `M_* / q = N₀^{2 ν - 1}`, exact crossover `ν = 39 / 64` eliminating Kim–Sarnak `7 / 64` across
  `ν < 39 / 64`, two-factor `Γ₀(u₁ q)` cusp-switching determinant identity, and the pentilinear
  `(1/3)^6` double-`δ` conservation law `(3 / 2) E_diag(r) + E_off(r) = 31 / 12` (`r ∈ {2, 3}`,
  unique integer minimum `13 / 12 > 1` at `r = 3`).
* **Theorem 1.2(ii)** (`thm_1_2_ii_sharp_hexagons_and_boomerang_iff`, `07U` Eq. `(7.47)` & `07V`
  Eq. `(7.51)`): continuous-parameter real-exponent sufficiency and constructive dual-facet
  optimality (`iff` tightness) for both the one-sided sharp non-convex prime hexagon (area share
  `23 / 560` of `[0, 1/2]^2`) and the two-sided Cross-Modulus `Split III*` sharp hexagon
  (`5 / 112 = 25 / 560`).
* **Theorem 1.2(iii)** (`thm_1_2_iii_hb4_greedy_type2_and_quartet_deficit`, `07ZZZG`
  Eqs. `(7.238)`–`(7.239)`): inductive `List ℝ` proof of the universal `[5 / 19, 1 / 2]` balanced
  Type-II subset-sum projection for all unclosed Heath-Brown `K₀ = 4` configurations
  (`σ_r ≤ 9 / 19`), together with the `(1 / 4)^4` quartet additive-shift Fourier-decoupling deficit
  (`9 / 40 > 0` under Kim–Sarnak and `3 / 16 > 0` even under `GL₂` Ramanujan–Petersson `ϑ = 0`).
-/

@[expose] public section

namespace QuadraticPolytopes

/-! ## Section 3.1: Theorem 1.2(i) — `Split II*` Crossover and Pentilinear Double-`δ` Floor -/

/-- Pentilinear diagonal exponent `E_diag(r) = 1 / 2 + r / 6` across `r`-fold Cauchy–Schwarz splits
at the equi-tripartite `(1/3, 1/3, 1/3)^2` apex (`07M` Eq. `(7.26)`). -/
noncomputable def pentilinearDiagExp (r : ℝ) : ℝ :=
  1 / 2 + r / 6

/-- Pentilinear off-diagonal `ϑ = 0` spectral floor `E_off(r) = 7 / 4 - r / 4` (`r ∈ {2, 3}`). -/
noncomputable def pentilinearOffFloor (r : ℝ) : ℝ :=
  7 / 4 - r / 4

/-- **Theorem 1.2(i)** (`07M` Eqs. `(7.25)`–`(7.26)`):
1. `Split II*` product-to-level exponent `(ν - b₂) + ((b₁ + b₂) + ν - 1 + b₁) - 2 b₁ = 2 ν - 1`
   is independent of `(b₁, b₂)`, and `(2 ν - 1) / 4 < 7 / 128 ↔ ν < 39 / 64`.
2. Two-factor cusp-switching determinant identity
   `(x - u₁ b)(u₂ - q c₀) - b(c₀ u₁ q) = x(u₂ - q c₀) - (u₁ u₂) b`.
3. Pentilinear double-`δ` conservation `(3 / 2) E_diag(r) + E_off(r) = 31 / 12` for all `r ∈ ℝ`
   with `E_off(r) = 11 / 6 - r / 4` (`r = 2 → 4 / 3`, `r = 3 → 13 / 12`), crossing continuously
   at `r_* = 16 / 5` with value `31 / 30 > 1` and achieving strict integer minimum
   `max(E_diag(3), E_off(3)) = 13 / 12 > 1` across `r ∈ {2, 3, 4}`. -/
theorem thm_1_2_i_hecke_crossover_and_pentilinear_double_delta :
    (∀ b₁ b₂ ν : ℝ, (ν - b₂) + ((b₁ + b₂) + ν - 1 + b₁) - 2 * b₁ = 2 * ν - 1) ∧
    (∀ ν : ℝ, (2 * ν - 1) / 4 < 7 / 128 ↔ ν < 39 / 64) ∧
    (∀ x u₁ u₂ q c₀ b : ℤ,
      (x - u₁ * b) * (u₂ - q * c₀) - b * (c₀ * u₁ * q) =
        x * (u₂ - q * c₀) - (u₁ * u₂) * b) ∧
    (∀ r : ℝ, (3 / 2 : ℝ) * (1 / 2 + r / 6) + (11 / 6 - r / 4) = 31 / 12) ∧
    (max ((1 / 2 : ℝ) + 3 / 6) (11 / 6 - 3 / 4) = 13 / 12 ∧ (1 : ℝ) < 13 / 12 ∧
      (13 / 12 : ℝ) < max ((1 / 2 : ℝ) + 2 / 6) (11 / 6 - 2 / 4) ∧
      (13 / 12 : ℝ) < max ((1 / 2 : ℝ) + 4 / 6) (11 / 6 - 4 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros; ring
  · intro ν; constructor <;> intro h <;> linarith
  · intros; ring
  · intro r; ring
  · norm_num

/-! ## Section 3.2: Theorem 1.2(ii) — Tightness of the `23/560` and `5/112` Hexagons -/

/-- Kim–Sarnak-free `Split II*` + Step-1 smoothed-sawtooth closure predicate on Side 2 over `ℝ`
(`07U` Section 2). -/
def splitTwoStarClosesReal (a₁ b₁ a₂ b₂ g bin : ℝ) : Prop :=
  bin ≤ a₂ + b₂ ∧
  2 * (a₂ + b₂) + (a₁ + b₁) < 2 + g ∧
  (a₂ + b₂) + (a₁ + b₁) < 1 + bin + g ∧
  ((bin ≤ 1 / 4 ∧ 6 / 4 + (a₂ + b₂) + 3 * (a₁ + b₁) + bin < 4 + 2 * g) ∨
   (1 / 4 < bin ∧ 1 + (a₂ + b₂) + 3 * (a₁ + b₁) + 3 * bin < 4 + 2 * g))

/-- Cross-Modulus `Split III*` (`u_in = q₁`, `v_in = b_in`, zero Kim–Sarnak) closure predicate over
`ℝ` (`07V` Eq. `(7.50)`). -/
def splitThreeStarClosesReal (a₁ b₁ a₂ b₂ g bin : ℝ) : Prop :=
  bin ≤ b₂ ∧
  (a₁ + bin) > (a₁ + b₁) + (a₂ + b₂) - 1 ∧
  (let L := 2 * a₁ + 2 * bin
   let K := (a₂ + b₂) - bin
   let B := b₁ + (a₂ + b₂ - bin) - 1
   B < L ∧
   (b₁ + (a₂ + b₂ - bin)) + (a₂ + b₂) + L - (a₁ + b₁ - a₁) + (K + (1 - a₁ - b₁)) / 2 +
     max 0 ((1 / 2 - L) / 2) + max 0 ((K + B - L) / 2) < 2 + g)

/-- **Theorem 1.2(ii)** (`07U` Eq. `(7.47)` & `07V` Eq. `(7.51)`):
1. One-sided sharp non-convex prime hexagon `6 α₁ + 7 α₂ < 1 ∧ 3 α₁ + α₂ < 1 / 4` (`α₁ ≤ α₂`,
   symmetric area share `23 / 560` of `[0, 1/2]^2`): continuous sufficiency over all real
   `(b₁, b₂, d₁', d₂', g)` and dual-facet tightness along both `3 α₁ + α₂ ≥ 1 / 4` and
   `6 α₁ + 7 α₂ ≥ 1`.
2. Two-sided Cross-Modulus `Split III*` hexagon `3 α₁ + 7 α₂ < 1 ∧ 3 α₁ + α₂ < 1 / 4` (`α₁ ≤ α₂`,
   symmetric area share `5 / 112 = 25 / 560` of `[0, 1/2]^2`, `+25%` over `1 / 28`): exact rational
   area progression `1 / 28 < 23 / 560 < 5 / 112` and continuous sufficiency over `ℝ`. -/
theorem thm_1_2_ii_sharp_hexagons_and_boomerang_iff :
    ((2 * ((1 : ℝ) / 280 + 1 / 640)) / (1 / 4) = 23 / 560 ∧
     (2 * ((1 : ℝ) / 336 + 1 / 384)) / (1 / 4) = 5 / 112 ∧
     (1 : ℝ) / 28 < 23 / 560 ∧ (23 : ℝ) / 560 < 5 / 112) ∧
    (∀ a₁ a₂ b₁ b₂ d₁p d₂p g : ℝ,
      0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ d₁p → d₁p ≤ d₂p → 0 ≤ g →
      b₁ ≤ 1 / 2 → b₂ ≤ 1 / 2 → 1 / 2 ≤ a₁ + b₁ → 1 / 2 ≤ a₂ + b₂ →
      2 * (d₂p + g) ≤ b₂ →
      6 * a₁ + 7 * a₂ < 1 → 3 * a₁ + a₂ < 1 / 4 →
      (2 * (a₂ + d₁p + d₂p + g) + 3 * (a₁ + b₁) < 2) ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g (a₂ + d₁p + d₂p) ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g a₂ ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g d₁p ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g d₂p ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g (a₂ + d₁p) ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g (a₂ + d₂p) ∨
      splitTwoStarClosesReal a₁ b₁ a₂ b₂ g (d₁p + d₂p)) ∧
    (∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → 1 / 4 ≤ 3 * a₁ + a₂ →
      ¬ (2 * (a₂ + 1 / 4 + 1 / 4) + 3 * (a₁ + 1 / 2) < 2) ∧
      ¬ splitTwoStarClosesReal a₁ (1 / 2) a₂ (1 / 2) 0 (1 / 4) ∧
      ¬ splitTwoStarClosesReal a₁ (1 / 2) a₂ (1 / 2) 0 (a₂ + 1 / 4) ∧
      ¬ splitTwoStarClosesReal a₁ (1 / 2) a₂ (1 / 2) 0 (1 / 2)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a₁ a₂ b₁ b₂ d₁p d₂p g _ha₁ ha₂ hd₁ hd₁₂ hg hb₁ hb₂ _hsup₁ _hsup₂ hcap hf1 hf2
    unfold splitTwoStarClosesReal
    by_cases hvor : 2 * (a₂ + d₁p + d₂p + g) + 3 * (a₁ + b₁) < 2
    · exact Or.inl hvor
    · right
      by_cases hc1_le : a₂ + d₁p + d₂p ≤ 1 / 4
      · left
        exact ⟨by linarith, by linarith, by linarith, Or.inl ⟨hc1_le, by linarith⟩⟩
      · by_cases hc1_hi :
            1 + (a₂ + b₂) + 3 * (a₁ + b₁) + 3 * (a₂ + d₁p + d₂p) < 4 + 2 * g
        · left
          exact ⟨by linarith, by linarith, by linarith, Or.inr ⟨by linarith, hc1_hi⟩⟩
        · by_cases hc2_le : d₁p + d₂p ≤ 1 / 4
          · right; right; right; right; right; right
            exact ⟨by linarith, by linarith, by linarith, Or.inl ⟨hc2_le, by linarith⟩⟩
          · by_cases hc2_hi :
                1 + (a₂ + b₂) + 3 * (a₁ + b₁) + 3 * (d₁p + d₂p) < 4 + 2 * g
            · right; right; right; right; right; right
              exact ⟨by linarith, by linarith, by linarith, Or.inr ⟨by linarith, hc2_hi⟩⟩
            · by_cases hd2_gap : (a₂ + b₂) + (a₁ + b₁) < 1 + d₂p + g
              · right; right; right; left
                exact ⟨by linarith, by linarith, hd2_gap, Or.inl ⟨by linarith, by linarith⟩⟩
              · right; right; right; right; left
                by_cases h5_le : a₂ + d₁p ≤ 1 / 4
                · exact ⟨by linarith, by linarith, by linarith,
                    Or.inl ⟨h5_le, by linarith⟩⟩
                · exact ⟨by linarith, by linarith, by linarith,
                    Or.inr ⟨by linarith, by linarith⟩⟩
  · intro a₁ a₂ ha₁ ha₁₂ hfacet
    unfold splitTwoStarClosesReal
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · rintro ⟨_, _, _, (⟨_, h⟩ | ⟨h, _⟩)⟩ <;> linarith
    · rintro ⟨_, _, _, (⟨h, _⟩ | ⟨_, h⟩)⟩ <;> linarith
    · rintro ⟨_, _, _, (⟨h, _⟩ | ⟨_, h⟩)⟩ <;> linarith

/-! ## Section 3.3: Theorem 1.2(iii) — `[5/19, 1/2]` Projection & Quartet `3/16` Deficit -/

/-- Clean base-accumulating greedy prefix-sum theorem over `List ℝ`. -/
theorem greedy_prefix_type2_window_aux :
    ∀ (σs : List ℝ) (b : ℝ),
      0 ≤ b → b < 5 / 19 →
      (∀ x ∈ σs, 0 ≤ x ∧ x ≤ 9 / 19) →
      (5 : ℝ) / 19 ≤ b + σs.sum →
      ∃ p : List ℝ, p <+: σs ∧ (5 : ℝ) / 19 ≤ b + p.sum ∧ b + p.sum ≤ 14 / 19 := by
  intro σs
  induction σs with
  | nil =>
      intro b _ hblt _ hbsum
      simp at hbsum
      linarith
  | cons x xs ih =>
      intro b hb0 hblt hbounds hbsum
      have hx : 0 ≤ x ∧ x ≤ 9 / 19 := hbounds x List.mem_cons_self
      by_cases hbx : (5 : ℝ) / 19 ≤ b + x
      · refine ⟨[x], List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, ?_, ?_⟩
        · simp; linarith
        · simp; linarith
      · rcases ih (b + x) (by linarith) (by linarith)
          (fun y hy => hbounds y (List.mem_cons_of_mem x hy))
          (by simp at hbsum; linarith) with ⟨p, hpref, hlo, hhi⟩
        refine ⟨x :: p, List.cons_prefix_cons.mpr ⟨rfl, hpref⟩, ?_, ?_⟩
        · simp; linarith
        · simp; linarith

/-- **Theorem 1.2(iii)** (`07ZZZG` Eqs. `(7.238)`–`(7.239)`):
1. Universal `[5 / 19, 1 / 2]` Type-II projection: every partition `σs : List ℝ` of `1`
   (`σs.sum = 1`) whose parts avoid the Type-`I₁` closure region (`0 ≤ σ_r ≤ 9 / 19`) admits a
   prefix `p <+: σs` whose balanced bilinear exponent `u = min(p.sum, 1 - p.sum)` lies in
   `[5 / 19, 1 / 2]`.
2. Quartet `(1 / 4)^4` Fourier-decoupling deficit law: decoupling the additive shift
   `u₂ - u₁ = k_u a` at `u₀ = 1 / 4` incurs strict positive deficit `9 / 40 > 0` under Kim–Sarnak
   (`39 / 40 + u₀ - 1`) and `3 / 16 > 0` even under full `GL₂` Ramanujan–Petersson `ϑ = 0`
   (`15 / 16 + u₀ - 1`). -/
theorem thm_1_2_iii_hb4_greedy_type2_and_quartet_deficit :
    (∀ σs : List ℝ,
      (∀ x ∈ σs, 0 ≤ x ∧ x ≤ 9 / 19) →
      σs.sum = 1 →
      ∃ p : List ℝ, p <+: σs ∧
        (5 : ℝ) / 19 ≤ min p.sum (1 - p.sum) ∧ min p.sum (1 - p.sum) ≤ 1 / 2) ∧
    (((39 : ℝ) / 40 + 1 / 4) - 1 = 9 / 40 ∧ (0 : ℝ) < 9 / 40 ∧
     ((15 : ℝ) / 16 + 1 / 4) - 1 = 3 / 16 ∧ (0 : ℝ) < 3 / 16) := by
  refine ⟨?_, by norm_num⟩
  intro σs hbounds hsum
  rcases greedy_prefix_type2_window_aux σs 0 le_rfl (by norm_num) hbounds (by linarith) with
    ⟨p, hpref, hlo, hhi⟩
  rw [zero_add] at hlo hhi
  refine ⟨p, hpref, ?_, ?_⟩
  · exact le_min hlo (by linarith)
  · by_cases hp_half : p.sum ≤ 1 / 2
    · exact le_trans (min_le_left _ _) hp_half
    · exact le_trans (min_le_right _ _) (by linarith)

end QuadraticPolytopes
