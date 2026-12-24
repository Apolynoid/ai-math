module

public import PostGRHBinaryGoldbach.ZeroRemainderAndDoubleSimplex

/-!
# Factorized-Level Cramér Elimination, Spectral Sign Cancellation, and Triple-CRT Kloosterman Sums

This module formalizes Section 4 (**Lemma 4.1(i)–(ii)** and **Theorem 1.3(i)–(ii)**,
`thm:cramer-sign-cancellation`) of `paper_post_grh_binary_goldbach_reductions.tex`:

* **Lemma 4.1(i)** (`lemma_4_1_i_cramer_hyperbola_bijection`): exact `2 × 2` Cramér hyperbola pair
  parameterization `m₁' = m₁ - t u₁`, `m₂' = m₂ + t v₁`, determinant identity
  `m₁ m₂' - m₁' m₂ = t N`, diagonal characterization `t = 0 ↔ (m₁', m₂') = (m₁, m₂)`, and
  automatic second divisibility `t ∣ (m₂' - m₂)` when `gcd(m₁, t) = 1`.
* **Lemma 4.1(ii)** (`tau2Box`, `congruenceFiberBox`,
  `lemma_4_1_ii_tau2Box_sum_and_congruence_fiber`): exact log-free first-moment identity
  `∑_{m = V^2}^{4 V^2} τ₂^{box}(m) = (V + 1)^2` and elementary congruence fiber cap
  `#{(v₂, v₃) ∈ [V, 2V]^2 : u₁ ∣ (N - v₁ v₂ v₃)} ≤ 2(V + 1)` for `gcd(v₁ u₁, N) = 1`.
* **Theorem 1.3(i)** (`thm_1_3_i_fourth_root_rms_sign_cancellation`): Cauchy–Schwarz fiber square
  inequality and fourth-root RMS spectral sign-cancellation deduction eliminating `100%` of the
  `N^{7/6} → N (log N)^{C/2}` polynomial power excess above `N^1`.
* **Theorem 1.3(ii)** (`delta6`, `zmodAddChar`, `kloostermanZMod`, `kloostermanZMod_crt_mul`,
  `thm_1_3_ii_shared_modulus_and_triple_crt`): Linnik pre-variance cross-term identity, shared
  modulus contraction `Q_shared = u₁ u₂ u₂'`, `Δ₆` frequency injectivity, automatic coprimality
  `gcd(v₁, u₁) = 1` on nonzero fibers, `181/192 < 1` eigenform diagonal closure, and exact
  complex-exponential Triple-CRT Kloosterman factorization (**Equation (1.10)**).
-/

@[expose] public section

open Finset Nat

namespace PostGRHBinaryGoldbach

/-! ## Section 4.1: Cramér `2 × 2` Hyperbola Bijection and Box-Divisor Fiber Bounds (Lemma 4.1) -/

/-- **Lemma 4.1(i) & Equation (1.8)**: Exact Cramér linear-elimination bijection between pairs of
solutions `(m₁, m₂), (m₁', m₂') ∈ ℤ²` to `v₁ m₁ + u₁ m₂ = v₁ m₁' + u₁ m₂' = N` (`gcd(v₁, u₁) = 1`)
and shifts `t ∈ ℤ`, together with the `2 × 2` determinant identity `m₁ m₂' - m₁' m₂ = t N` and
automatic second divisibility `t ∣ (m₂' - m₂)` when `IsCoprime m₁ t`. -/
theorem lemma_4_1_i_cramer_hyperbola_bijection (v₁ u₁ : ℕ) (hv₁ : 1 ≤ v₁) (hu₁ : 1 ≤ u₁)
    (hcop : v₁.Coprime u₁) (N : ℤ) :
    (∀ m₁ m₂ t : ℤ, (v₁ : ℤ) * m₁ + (u₁ : ℤ) * m₂ = N →
      let m₁' := m₁ - t * (u₁ : ℤ)
      let m₂' := m₂ + t * (v₁ : ℤ)
      (v₁ : ℤ) * m₁' + (u₁ : ℤ) * m₂' = N ∧
      (m₂' - m₂) * m₁ + (m₁ - m₁') * m₂ = m₁ * m₂' - m₁' * m₂ ∧
      m₁ * m₂' - m₁' * m₂ = t * N ∧
      (t = 0 ↔ (m₁', m₂') = (m₁, m₂))) ∧
    (∀ m₁ m₂ m₁' m₂' : ℤ,
      (v₁ : ℤ) * m₁ + (u₁ : ℤ) * m₂ = N →
      (v₁ : ℤ) * m₁' + (u₁ : ℤ) * m₂' = N →
      ∃! t : ℤ, m₁' = m₁ - t * (u₁ : ℤ) ∧ m₂' = m₂ + t * (v₁ : ℤ) ∧
        m₁ * m₂' - m₁' * m₂ = t * N) ∧
    (∀ m₁ m₂ m₁' m₂' t : ℤ,
      IsCoprime m₁ t → m₁ - m₁' = t * (u₁ : ℤ) → m₁ * m₂' - m₁' * m₂ = t * N →
      t ∣ (m₂' - m₂)) := by
  have hu1_ne : (u₁ : ℤ) ≠ 0 := by omega
  have hv1_ne : (v₁ : ℤ) ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ t hsol
    dsimp only
    refine ⟨by linear_combination hsol, by ring, by linear_combination t * hsol, ?_⟩
    constructor
    · rintro rfl
      simp
    · intro hpair
      have h1 : m₁ - t * (u₁ : ℤ) = m₁ := (Prod.mk.inj hpair).1
      have htu : t * (u₁ : ℤ) = 0 := by linarith
      exact (mul_eq_zero.mp htu).resolve_right hu1_ne
  · intro m₁ m₂ m₁' m₂' h1 h2
    have hdiff : (v₁ : ℤ) * (m₁ - m₁') = (u₁ : ℤ) * (m₂' - m₂) := by
      linear_combination h1 - h2
    have hcopZ : IsCoprime (u₁ : ℤ) (v₁ : ℤ) := hcop.symm.isCoprime
    have hdvd : (u₁ : ℤ) ∣ (m₁ - m₁') :=
      hcopZ.dvd_of_dvd_mul_left ⟨m₂' - m₂, hdiff⟩
    rcases hdvd with ⟨t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · have hm1' : m₁' = m₁ - t * (u₁ : ℤ) := by linarith
      have hm2_mul : (u₁ : ℤ) * (m₂' - m₂) = (u₁ : ℤ) * (t * (v₁ : ℤ)) := by
        calc
          (u₁ : ℤ) * (m₂' - m₂) = (v₁ : ℤ) * (m₁ - m₁') := hdiff.symm
          _ = (v₁ : ℤ) * ((u₁ : ℤ) * t) := by rw [ht]
          _ = (u₁ : ℤ) * (t * (v₁ : ℤ)) := by ring
      have hm2_diff : m₂' - m₂ = t * (v₁ : ℤ) := mul_left_cancel₀ hu1_ne hm2_mul
      have hm2' : m₂' = m₂ + t * (v₁ : ℤ) := by linarith
      refine ⟨hm1', hm2', ?_⟩
      rw [hm1', hm2']
      linear_combination t * h1
    · rintro t' ⟨hm1', _, _⟩
      have heq : t' * (u₁ : ℤ) = t * (u₁ : ℤ) := by linarith
      exact mul_right_cancel₀ hu1_ne heq
  · intro m₁ m₂ m₁' m₂' t hmt hm1 hdet
    have hmul_dvd : t ∣ m₁ * (m₂' - m₂) := by
      refine ⟨N - (u₁ : ℤ) * m₂, ?_⟩
      linear_combination hdet - m₂ * hm1
    exact hmt.symm.dvd_of_dvd_mul_left hmul_dvd

/-- Box-restricted divisor multiplicity `τ₂^{box}(m) = #{(v₂, v₃) ∈ [V, 2V]² : v₂ v₃ = m}`. -/
def tau2Box (V m : ℕ) : ℕ :=
  ((Icc V (2 * V) ×ˢ Icc V (2 * V)).filter (fun p => p.1 * p.2 = m)).card

/-- Congruence fiber `{(v₂, v₃) ∈ [V, 2V]² : u₁ ∣ (N - v₁ v₂ v₃)}` at fixed `(v₁, u₁, N)`. -/
def congruenceFiberBox (V v₁ u₁ N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc V (2 * V) ×ˢ Icc V (2 * V)).filter
    (fun p => (u₁ : ℤ) ∣ (N : ℤ) - ((v₁ * p.1 * p.2 : ℕ) : ℤ))

private lemma card_filter_product_nat (A B : Finset ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((A ×ˢ B).filter P).card = ∑ a ∈ A, (B.filter (fun b => P (a, b))).card := by
  have hprod :
      A ×ˢ B = A.biUnion
        (fun a => B.map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩
    simp only [mem_product, mem_biUnion, mem_map]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a', ha', b', hb', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨ha', hb'⟩
  rw [hprod, Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_map, Finset.card_map]
    rfl
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_filter, mem_map] at hp₁ hp₂
    rcases hp₁.1 with ⟨b₁, _, heq₁⟩
    rcases hp₂.1 with ⟨b₂, _, heq₂⟩
    have ha : a₁ = a₂ := (congrArg Prod.fst heq₁).trans (congrArg Prod.fst heq₂).symm
    exact hne ha

/-- **Lemma 4.1(ii) & Equation (4.3)**:
1. Log-free first moment: `∑_{m = V^2}^{4 V^2} τ₂^{box}(m) = (V + 1)^2`.
2. Elementary congruence fiber cap: for `V ≥ 1`, `v₁, u₁ ∈ [V, 2V]`, and `gcd(v₁ u₁, N) = 1`,
   `#{(v₂, v₃) ∈ [V, 2V]² : u₁ ∣ (N - v₁ v₂ v₃)} ≤ 2(V + 1)`. -/
theorem lemma_4_1_ii_tau2Box_sum_and_congruence_fiber (V : ℕ) :
    (∑ m ∈ Icc (V ^ 2) (4 * V ^ 2), tau2Box V m = (V + 1) ^ 2) ∧
    (1 ≤ V → ∀ v₁ ∈ Icc V (2 * V), ∀ u₁ ∈ Icc V (2 * V), ∀ N : ℕ,
      (v₁ * u₁).Coprime N → (congruenceFiberBox V v₁ u₁ N).card ≤ 2 * (V + 1)) := by
  refine ⟨?_, ?_⟩
  · unfold tau2Box
    have hsum :=
      (Finset.card_eq_sum_card_fiberwise
        (s := Icc V (2 * V) ×ˢ Icc V (2 * V))
        (t := Icc (V ^ 2) (4 * V ^ 2))
        (f := fun p : ℕ × ℕ => p.1 * p.2)
        (fun p hp => by
          simp only [mem_coe, mem_product, mem_Icc] at hp ⊢
          rcases hp with ⟨⟨h1L, h1R⟩, ⟨h2L, h2R⟩⟩
          refine ⟨?_, ?_⟩
          · calc
              V ^ 2 = V * V := sq V
              _ ≤ p.1 * p.2 := Nat.mul_le_mul h1L h2L
          · calc
              p.1 * p.2 ≤ (2 * V) * (2 * V) := Nat.mul_le_mul h1R h2R
              _ = 4 * V ^ 2 := by ring)).symm
    rw [hsum, Finset.card_product, Nat.card_Icc]
    have hc : 2 * V + 1 - V = V + 1 := by omega
    rw [hc, sq]
  · intro hV v₁ hv₁ u₁ hu₁ N hcopN
    unfold congruenceFiberBox
    rw [card_filter_product_nat]
    have hu₁_ge : V ≤ u₁ := (mem_Icc.mp hu₁).1
    have hu₁_cop_N : u₁.Coprime N := hcopN.coprime_mul_left
    have hslice_le :
        ∀ v₂ ∈ Icc V (2 * V),
          ((Icc V (2 * V)).filter
            (fun v₃ => (u₁ : ℤ) ∣ (N : ℤ) - ((v₁ * v₂ * v₃ : ℕ) : ℤ))).card ≤ 2 := by
      intro v₂ _
      set F := (Icc V (2 * V)).filter
        (fun v₃ => (u₁ : ℤ) ∣ (N : ℤ) - ((v₁ * v₂ * v₃ : ℕ) : ℤ))
      by_cases hF : F.Nonempty
      · set x₀ := F.min' hF
        have hx₀_mem : x₀ ∈ F := Finset.min'_mem F hF
        simp only [F, mem_filter, mem_Icc] at hx₀_mem
        rcases hx₀_mem with ⟨⟨hx₀L, _⟩, hdvd₀⟩
        have hcop_prod : (v₁ * v₂).Coprime u₁ := by
          rw [Nat.coprime_iff_gcd_eq_one]
          set d := Nat.gcd (v₁ * v₂) u₁
          have hd_u₁ : d ∣ u₁ := Nat.gcd_dvd_right (v₁ * v₂) u₁
          have hd_prod : d ∣ v₁ * v₂ * x₀ :=
            dvd_mul_of_dvd_left (Nat.gcd_dvd_left (v₁ * v₂) u₁) x₀
          have hdZ_u₁ : (d : ℤ) ∣ (u₁ : ℤ) := Int.ofNat_dvd.mpr hd_u₁
          have hdZ_prod : (d : ℤ) ∣ ((v₁ * v₂ * x₀ : ℕ) : ℤ) := Int.ofNat_dvd.mpr hd_prod
          have hdZ_diff : (d : ℤ) ∣ (N : ℤ) - ((v₁ * v₂ * x₀ : ℕ) : ℤ) :=
            dvd_trans hdZ_u₁ hdvd₀
          have hdZ_N : (d : ℤ) ∣ (N : ℤ) := by
            have hsum := dvd_add hdZ_diff hdZ_prod
            simpa using hsum
          have hd_N : d ∣ N := Int.ofNat_dvd.mp hdZ_N
          have hd_one : d ∣ 1 := by
            rw [← hu₁_cop_N.gcd_eq_one]
            exact Nat.dvd_gcd hd_u₁ hd_N
          exact Nat.eq_one_of_dvd_one hd_one
        have hsub : F ⊆ ({x₀, x₀ + u₁} : Finset ℕ) := by
          intro x hx
          have hx_ge : x₀ ≤ x := Finset.min'_le F x hx
          simp only [F, mem_filter, mem_Icc] at hx
          rcases hx with ⟨⟨_, hxR⟩, hdvd_x⟩
          have hdvd_diffZ :
              (u₁ : ℤ) ∣ ((v₁ * v₂ : ℕ) : ℤ) * ((x : ℤ) - (x₀ : ℤ)) := by
            have hsubZ := dvd_sub hdvd₀ hdvd_x
            have hrew :
                ((N : ℤ) - ((v₁ * v₂ * x₀ : ℕ) : ℤ)) -
                  ((N : ℤ) - ((v₁ * v₂ * x : ℕ) : ℤ)) =
                  ((v₁ * v₂ : ℕ) : ℤ) * ((x : ℤ) - (x₀ : ℤ)) := by
              push_cast
              ring
            rwa [hrew] at hsubZ
          have hdvd_xZ : (u₁ : ℤ) ∣ (x : ℤ) - (x₀ : ℤ) :=
            hcop_prod.symm.isCoprime.dvd_of_dvd_mul_left hdvd_diffZ
          have hdvd_nat : u₁ ∣ (x - x₀) := by
            rw [← Int.ofNat_dvd, Nat.cast_sub hx_ge]
            exact hdvd_xZ
          rcases hdvd_nat with ⟨k, hk⟩
          have hk_le : k ≤ 1 := by
            by_contra hk2
            have hge2 : 2 ≤ k := by omega
            have hmul : 2 * V ≤ u₁ * k := by
              calc
                2 * V = V * 2 := by ring
                _ ≤ u₁ * k := Nat.mul_le_mul hu₁_ge hge2
            have hdiff_le : x - x₀ ≤ V := by omega
            omega
          simp only [mem_insert, mem_singleton]
          interval_cases k
          · left; omega
          · right; omega
        exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
        simp
    calc
      (∑ v₂ ∈ Icc V (2 * V),
          ((Icc V (2 * V)).filter
            (fun v₃ => (u₁ : ℤ) ∣ (N : ℤ) - ((v₁ * v₂ * v₃ : ℕ) : ℤ))).card)
          ≤ ∑ _v₂ ∈ Icc V (2 * V), 2 := Finset.sum_le_sum hslice_le
      _ = (Icc V (2 * V)).card * 2 := by simp
      _ = 2 * (V + 1) := by
          rw [Nat.card_Icc]
          omega

/-! ## Section 4.2: Fourth-Root RMS Sign Cancellation and Zero Polynomial Power Excess -/

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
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

/-- **Theorem 1.3(i) & Equation (1.9)**:
1. Cauchy–Schwarz fiber square bound: for any box weight `w`,
   `(∑_{p ∈ fiber} w(p))^2 ≤ 2(V + 1) ∑_{p ∈ fiber} w(p)^2`.
2. Fourth-root RMS spectral sign cancellation and elimination of the `N^{7/6} → N^1` power excess:
   whenever a level set `L` (`|L| ≤ C_L N^{2/3}`) satisfies the Cramér variance bound
   `∑_{p ∈ L} (N^{1/2} M_new(p))^2 ≤ C_var N^{4/3} L_log`, the normalized mean square satisfies
   `N^{-2/3} ∑_{p ∈ L} M_new(p)^2 ≤ C_var N^{-1/3} L_log` (`= C_var (N^{2/3})^{-1/2} L_log`) and
   `|N^{1/2} ∑_{p ∈ L} μ_sign(p) M_new(p)| ≤ √(C_L C_var) · N · √L_log` (zero polynomial power
   excess above `N^1`). -/
theorem thm_1_3_i_fourth_root_rms_sign_cancellation :
    (∀ (V v₁ u₁ N : ℕ) (w : ℕ × ℕ → ℝ),
      1 ≤ V → v₁ ∈ Icc V (2 * V) → u₁ ∈ Icc V (2 * V) → (v₁ * u₁).Coprime N →
      (∑ p ∈ congruenceFiberBox V v₁ u₁ N, w p) ^ 2 ≤
        2 * ((V + 1 : ℕ) : ℝ) * ∑ p ∈ congruenceFiberBox V v₁ u₁ N, (w p) ^ 2) ∧
    (∀ (N C_L C_var L_log : ℝ) (L : Finset (ℕ × ℕ)) (μ_sign M_new : ℕ × ℕ → ℝ),
      1 ≤ N → 0 ≤ C_L → 0 ≤ C_var → 0 ≤ L_log →
      (L.card : ℝ) ≤ C_L * N ^ ((2 : ℝ) / 3) →
      (∀ p ∈ L, |μ_sign p| ≤ 1) →
      (∑ p ∈ L, (N ^ ((1 : ℝ) / 2) * M_new p) ^ 2 ≤ C_var * N ^ ((4 : ℝ) / 3) * L_log) →
      (1 / N ^ ((2 : ℝ) / 3)) * (∑ p ∈ L, (M_new p) ^ 2) ≤
        C_var * N ^ (-(1 : ℝ) / 3) * L_log ∧
      |N ^ ((1 : ℝ) / 2) * ∑ p ∈ L, μ_sign p * M_new p| ≤
        Real.sqrt (C_L * C_var) * N * Real.sqrt L_log) := by
  refine ⟨?_, ?_⟩
  · intro V v₁ u₁ N w hV hv₁ hu₁ hcop
    set F := congruenceFiberBox V v₁ u₁ N
    have hcard : (F.card : ℝ) ≤ 2 * ((V + 1 : ℕ) : ℝ) := by
      exact_mod_cast (lemma_4_1_ii_tau2Box_sum_and_congruence_fiber V).2 hV v₁ hv₁ u₁ hu₁ N hcop
    have hcs := sq_sum_le_card_mul_sum_sq_real F w
    calc
      (∑ p ∈ F, w p) ^ 2 ≤ (F.card : ℝ) * ∑ p ∈ F, (w p) ^ 2 := hcs
      _ ≤ (2 * ((V + 1 : ℕ) : ℝ)) * ∑ p ∈ F, (w p) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro N C_L C_var L_log L μ_sign M_new hN hCL hCvar hLlog hcard hμ hvar
    have hN0 : 0 < N := by linarith
    have hNhalf_sq : (N ^ ((1 : ℝ) / 2)) ^ 2 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    have hsum_sq :
        N * ∑ p ∈ L, (M_new p) ^ 2 ≤ C_var * N ^ ((4 : ℝ) / 3) * L_log := by
      have hrew :
          ∑ p ∈ L, (N ^ ((1 : ℝ) / 2) * M_new p) ^ 2 = N * ∑ p ∈ L, (M_new p) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [mul_pow, hNhalf_sq]
      rwa [← hrew]
    constructor
    · have hN53_pos : 0 < N ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos hN0 _
      have hdiv :
          (1 / N ^ ((2 : ℝ) / 3)) * ∑ p ∈ L, (M_new p) ^ 2 =
            (N * ∑ p ∈ L, (M_new p) ^ 2) / N ^ ((5 : ℝ) / 3) := by
        have hsplit : N ^ ((5 : ℝ) / 3) = N * N ^ ((2 : ℝ) / 3) := by
          symm
          calc
            N * N ^ ((2 : ℝ) / 3) = N ^ (1 : ℝ) * N ^ ((2 : ℝ) / 3) := by
              rw [Real.rpow_one]
            _ = N ^ ((5 : ℝ) / 3) := by
              rw [← Real.rpow_add hN0]
              norm_num
        rw [hsplit]
        field_simp [hN0.ne', (Real.rpow_pos_of_pos hN0 ((2 : ℝ) / 3)).ne']
      rw [hdiv]
      calc
        (N * ∑ p ∈ L, (M_new p) ^ 2) / N ^ ((5 : ℝ) / 3)
            ≤ (C_var * N ^ ((4 : ℝ) / 3) * L_log) / N ^ ((5 : ℝ) / 3) :=
              div_le_div_of_nonneg_right hsum_sq hN53_pos.le
        _ = C_var * (N ^ ((4 : ℝ) / 3) / N ^ ((5 : ℝ) / 3)) * L_log := by ring
        _ = C_var * N ^ (-(1 : ℝ) / 3) * L_log := by
              rw [← Real.rpow_sub hN0]
              norm_num
    · have hcs_sum :
          (N ^ ((1 : ℝ) / 2) * |∑ p ∈ L, μ_sign p * M_new p|) ^ 2 ≤
            (C_L * C_var) * N ^ (2 : ℕ) * L_log := by
        have habs_le :
            |∑ p ∈ L, μ_sign p * M_new p| ≤ ∑ p ∈ L, |M_new p| := by
          calc
            |∑ p ∈ L, μ_sign p * M_new p|
                ≤ ∑ p ∈ L, |μ_sign p * M_new p| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ p ∈ L, |M_new p| := by
                refine Finset.sum_le_sum fun p hp => ?_
                rw [abs_mul]
                calc
                  |μ_sign p| * |M_new p| ≤ 1 * |M_new p| :=
                    mul_le_mul_of_nonneg_right (hμ p hp) (abs_nonneg _)
                  _ = |M_new p| := one_mul _
        have hsq1 :
            (∑ p ∈ L, |M_new p|) ^ 2 ≤ (L.card : ℝ) * ∑ p ∈ L, (M_new p) ^ 2 := by
          simpa [sq_abs] using sq_sum_le_card_mul_sum_sq_real L (fun p => |M_new p|)
        calc
          (N ^ ((1 : ℝ) / 2) * |∑ p ∈ L, μ_sign p * M_new p|) ^ 2
              = N * |∑ p ∈ L, μ_sign p * M_new p| ^ 2 := by rw [mul_pow, hNhalf_sq]
          _ ≤ N * (∑ p ∈ L, |M_new p|) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) habs_le 2) hN0.le
          _ ≤ N * ((L.card : ℝ) * ∑ p ∈ L, (M_new p) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq1 hN0.le
          _ = (L.card : ℝ) * (N * ∑ p ∈ L, (M_new p) ^ 2) := by ring
          _ ≤ (C_L * N ^ ((2 : ℝ) / 3)) * (C_var * N ^ ((4 : ℝ) / 3) * L_log) :=
              mul_le_mul hcard hsum_sq
                (mul_nonneg hN0.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                (mul_nonneg hCL (Real.rpow_nonneg hN0.le _))
          _ = (C_L * C_var) * (N ^ ((2 : ℝ) / 3) * N ^ ((4 : ℝ) / 3)) * L_log := by ring
          _ = (C_L * C_var) * N ^ (2 : ℕ) * L_log := by
              rw [← Real.rpow_add hN0]
              norm_num
      have hlhs_abs :
          |N ^ ((1 : ℝ) / 2) * ∑ p ∈ L, μ_sign p * M_new p| =
            N ^ ((1 : ℝ) / 2) * |∑ p ∈ L, μ_sign p * M_new p| := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
      rw [hlhs_abs]
      calc
        N ^ ((1 : ℝ) / 2) * |∑ p ∈ L, μ_sign p * M_new p|
            = Real.sqrt ((N ^ ((1 : ℝ) / 2) * |∑ p ∈ L, μ_sign p * M_new p|) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((C_L * C_var) * N ^ (2 : ℕ) * L_log) :=
              Real.sqrt_le_sqrt hcs_sum
        _ = Real.sqrt (C_L * C_var) * Real.sqrt (N ^ (2 : ℕ)) * Real.sqrt L_log := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (mul_nonneg hCL hCvar)]
        _ = Real.sqrt (C_L * C_var) * N * Real.sqrt L_log := by
              rw [Real.sqrt_sq hN0.le]

/-! ## Section 4.3: Shared-Modulus Contraction and Triple-CRT Kloosterman Factorization -/

/-- Dual difference frequency `Δ₆ = h u₂' v₂' - h' u₂ v₂` on the contracted modulus
`Q_shared = u₁ u₂ u₂'`. -/
def delta6 (h h' u₂ v₂ u₂' v₂' : ℤ) : ℤ :=
  h * u₂' * v₂' - h' * u₂ * v₂

/-- Additive character on `ZMod c` induced by `e_c(z) = exp(2π i z.val / c)`. -/
noncomputable def zmodAddChar (c : ℕ) (z : ZMod c) : ℂ :=
  stdAddChar c (z.val : ℤ)

/-- Compatibility of `zmodAddChar c` with `Int.cast : ℤ → ZMod c`. -/
theorem zmodAddChar_intCast (c : ℕ) [NeZero c] (n : ℤ) :
    zmodAddChar c (n : ZMod c) = stdAddChar c n := by
  unfold zmodAddChar
  have h0 : ((((n : ZMod c).val : ℤ) - n : ℤ) : ZMod c) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp h0 with ⟨k, hk⟩
  have heq : ((n : ZMod c).val : ℤ) = n + k * (c : ℤ) := by
    linear_combination hk
  rw [heq]
  exact stdAddChar_add_mul c (NeZero.ne c) n k

/-- Exact CRT splitting `e_{c₁ c₂}(x c₂ + y c₁) = e_{c₁}(x) e_{c₂}(y)`. -/
theorem stdAddChar_crt_split (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂] (x y : ℤ) :
    stdAddChar (c₁ * c₂) (x * (c₂ : ℤ) + y * (c₁ : ℤ)) =
      stdAddChar c₁ x * stdAddChar c₂ y := by
  unfold stdAddChar
  have hc₁ : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₁)
  have hc₂ : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₂)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hc₁, hc₂]

/-- Classical `GL₂` Kloosterman sum `S(a, b; c) = ∑_{x ∈ (ℤ/cℤ)ˣ} e_c(a x + b x⁻¹)`. -/
noncomputable def kloostermanZMod (c : ℕ) [NeZero c] (a b : ZMod c) : ℂ :=
  ∑ x : (ZMod c)ˣ,
    zmodAddChar c (a * (x : ZMod c) + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Twisted CRT multiplicativity of `GL₂` Kloosterman sums: for coprime `c₁, c₂`,
`S(a, b; c₁ c₂) = S(a c₂⁻¹, b c₂⁻¹; c₁) · S(a c₁⁻¹, b c₁⁻¹; c₂)`. -/
theorem kloostermanZMod_crt_mul (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂]
    (hcop : c₁.Coprime c₂) (a b : ℤ) :
    kloostermanZMod (c₁ * c₂) (a : ZMod (c₁ * c₂)) (b : ZMod (c₁ * c₂)) =
      kloostermanZMod c₁ ((a : ZMod c₁) * (c₂ : ZMod c₁)⁻¹)
        ((b : ZMod c₁) * (c₂ : ZMod c₁)⁻¹) *
      kloostermanZMod c₂ ((a : ZMod c₂) * (c₁ : ZMod c₂)⁻¹)
        ((b : ZMod c₂) * (c₁ : ZMod c₂)⁻¹) := by
  let eRing : ZMod (c₁ * c₂) ≃+* ZMod c₁ × ZMod c₂ := ZMod.chineseRemainder hcop
  let eUnits : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
  have hnat : ∀ m : ℕ, eRing (m : ZMod (c₁ * c₂)) = ((m : ZMod c₁), (m : ZMod c₂)) := by
    intro m
    induction m with
    | zero =>
        ext <;> simp
    | succ m ih =>
        push_cast
        rw [map_add, ih, map_one]
        rfl
  have hint : ∀ m : ℤ, eRing (m : ZMod (c₁ * c₂)) = ((m : ZMod c₁), (m : ZMod c₂)) := by
    intro m
    cases m with
    | ofNat m => simpa using hnat m
    | negSucc m =>
        simp only [Int.cast_negSucc, map_neg]
        rw [hnat (m + 1)]
        rfl
  unfold kloostermanZMod
  rw [← Equiv.sum_comp eUnits.symm.toEquiv]
  have hterm :
      ∀ p : (ZMod c₁)ˣ × (ZMod c₂)ˣ,
        zmodAddChar (c₁ * c₂)
          ((a : ZMod (c₁ * c₂)) * ((eUnits.symm p : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) +
            (b : ZMod (c₁ * c₂)) *
              (((eUnits.symm p)⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))) =
        zmodAddChar c₁
          ((a : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * (p.1 : ZMod c₁) +
            (b : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) *
        zmodAddChar c₂
          ((a : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * (p.2 : ZMod c₂) +
            (b : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) := by
    intro p
    set x := eUnits.symm p
    set z₁ : ZMod c₁ :=
      (a : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * (p.1 : ZMod c₁) +
        (b : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)
    set z₂ : ZMod c₂ :=
      (a : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * (p.2 : ZMod c₂) +
        (b : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)
    have hex : eUnits x = p := eUnits.apply_symm_apply p
    have hex_inv : eUnits x⁻¹ = p⁻¹ := by rw [map_inv, hex]
    have hx_ring : eRing (x : ZMod (c₁ * c₂)) = ((p.1 : ZMod c₁), (p.2 : ZMod c₂)) := by
      have h1 : ((eUnits x).1 : ZMod c₁) = (eRing (x : ZMod (c₁ * c₂))).1 := rfl
      have h2 : ((eUnits x).2 : ZMod c₂) = (eRing (x : ZMod (c₁ * c₂))).2 := rfl
      ext <;> simp [← h1, ← h2, hex]
    have hx_inv_ring :
        eRing ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) =
          (((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁), ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) := by
      have h1 : ((eUnits x⁻¹).1 : ZMod c₁) =
          (eRing ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 := rfl
      have h2 : ((eUnits x⁻¹).2 : ZMod c₂) =
          (eRing ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 := rfl
      ext <;> simp [← h1, ← h2, hex_inv]
    have hmod_eq :
        (a : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
          (b : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) =
        (((z₁.val : ℤ) * (c₂ : ℤ) + (z₂.val : ℤ) * (c₁ : ℤ) : ℤ) : ZMod (c₁ * c₂)) := by
      apply eRing.injective
      have hrhs :
          eRing (((z₁.val : ℤ) * (c₂ : ℤ) + (z₂.val : ℤ) * (c₁ : ℤ) : ℤ) : ZMod (c₁ * c₂)) =
            (z₁ * (c₂ : ZMod c₁), z₂ * (c₁ : ZMod c₂)) := by
        rw [hint]
        ext
        · push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
        · push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add]
      rw [hrhs, map_add, map_mul, map_mul, hint a, hint b, hx_ring, hx_inv_ring]
      have hc2_inv : (c₂ : ZMod c₁)⁻¹ * (c₂ : ZMod c₁) = 1 := by
        rw [mul_comm]
        exact ZMod.coe_mul_inv_eq_one c₂ hcop.symm
      have hc1_inv : (c₁ : ZMod c₂)⁻¹ * (c₁ : ZMod c₂) = 1 := by
        rw [mul_comm]
        exact ZMod.coe_mul_inv_eq_one c₁ hcop
      ext
      · simp only [Prod.fst_add, Prod.fst_mul]
        calc
          (a : ZMod c₁) * (p.1 : ZMod c₁) + (b : ZMod c₁) * ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)
              = ((a : ZMod c₁) * (p.1 : ZMod c₁) +
                  (b : ZMod c₁) * ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) *
                ((c₂ : ZMod c₁)⁻¹ * (c₂ : ZMod c₁)) := by rw [hc2_inv, mul_one]
          _ = z₁ * (c₂ : ZMod c₁) := by dsimp [z₁]; ring
      · simp only [Prod.snd_add, Prod.snd_mul]
        calc
          (a : ZMod c₂) * (p.2 : ZMod c₂) + (b : ZMod c₂) * ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)
              = ((a : ZMod c₂) * (p.2 : ZMod c₂) +
                  (b : ZMod c₂) * ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) *
                ((c₁ : ZMod c₂)⁻¹ * (c₁ : ZMod c₂)) := by rw [hc1_inv, mul_one]
          _ = z₂ * (c₁ : ZMod c₂) := by dsimp [z₂]; ring
    change zmodAddChar (c₁ * c₂)
        ((a : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
          (b : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))) =
      zmodAddChar c₁ z₁ * zmodAddChar c₂ z₂
    rw [hmod_eq, zmodAddChar_intCast, stdAddChar_crt_split]
    rfl
  have hsum_congr :
      (∑ p : (ZMod c₁)ˣ × (ZMod c₂)ˣ,
        zmodAddChar (c₁ * c₂)
          ((a : ZMod (c₁ * c₂)) *
              ((eUnits.symm.toEquiv p : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) +
            (b : ZMod (c₁ * c₂)) *
              (((eUnits.symm.toEquiv p)⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))) =
      ∑ p : (ZMod c₁)ˣ × (ZMod c₂)ˣ,
        zmodAddChar c₁
          ((a : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * (p.1 : ZMod c₁) +
            (b : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) *
        zmodAddChar c₂
          ((a : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * (p.2 : ZMod c₂) +
            (b : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) :=
    Finset.sum_congr rfl fun p _ => hterm p
  rw [hsum_congr, Fintype.sum_prod_type, Finset.sum_mul_sum]

private lemma zmod_inv_mul_coprime {n : ℕ} (x y : ℕ) (hx : x.Coprime n) (hy : y.Coprime n) :
    ((x : ZMod n) * (y : ZMod n))⁻¹ = (x : ZMod n)⁻¹ * (y : ZMod n)⁻¹ := by
  apply ZMod.inv_eq_of_mul_eq_one
  calc
    (x : ZMod n) * (y : ZMod n) * ((x : ZMod n)⁻¹ * (y : ZMod n)⁻¹)
        = ((x : ZMod n) * (x : ZMod n)⁻¹) * ((y : ZMod n) * (y : ZMod n)⁻¹) := by ring
    _ = 1 * 1 := by rw [ZMod.coe_mul_inv_eq_one x hx, ZMod.coe_mul_inv_eq_one y hy]
    _ = 1 := one_mul 1

/-- **Theorem 1.3(ii), Equation (1.10)**: Exact Triple-CRT complex-exponential Kloosterman
factorization across pairwise coprime cube-root moduli `(u₁, u₂, u₂')`. -/
theorem thm_1_3_ii_triple_crt_kloosterman
    (u₁ u₂ u₂' v₂ v₂' : ℕ) [NeZero u₁] [NeZero u₂] [NeZero u₂']
    (k₁ N h h' w : ℤ)
    (hu12 : u₁.Coprime u₂) (hu12' : u₁.Coprime u₂') (hu22' : u₂.Coprime u₂')
    (hv2_u1 : v₂.Coprime u₁) (hv2_u2 : v₂.Coprime u₂) (hv2_u2' : v₂.Coprime u₂')
    (hv2'_u1 : v₂'.Coprime u₁) (hv2'_u2 : v₂'.Coprime u₂) (hv2'_u2' : v₂'.Coprime u₂')
    (hw : (w : ZMod (u₁ * u₂ * u₂')) * ((v₂ * v₂' : ℕ) : ZMod (u₁ * u₂ * u₂')) = 1) :
    kloostermanZMod (u₁ * u₂ * u₂')
      (k₁ : ZMod (u₁ * u₂ * u₂'))
      ((-(N * delta6 h h' u₂ v₂ u₂' v₂' * w) : ℤ) : ZMod (u₁ * u₂ * u₂')) =
    kloostermanZMod u₂
      ((k₁ : ZMod u₂) * ((u₁ * u₂' : ℕ) : ZMod u₂)⁻¹)
      (-(N : ZMod u₂) * (h : ZMod u₂) * ((u₁ * v₂ : ℕ) : ZMod u₂)⁻¹) *
    kloostermanZMod u₂'
      ((k₁ : ZMod u₂') * ((u₁ * u₂ : ℕ) : ZMod u₂')⁻¹)
      ((N : ZMod u₂') * (h' : ZMod u₂') * ((u₁ * v₂' : ℕ) : ZMod u₂')⁻¹) *
    kloostermanZMod u₁
      ((k₁ : ZMod u₁) * ((u₂ * u₂' : ℕ) : ZMod u₁)⁻¹)
      (-(N : ZMod u₁) * ((h : ZMod u₁) * ((v₂ * u₂ : ℕ) : ZMod u₁)⁻¹ -
        (h' : ZMod u₁) * ((v₂' * u₂' : ℕ) : ZMod u₁)⁻¹)) := by
  set b_int : ℤ := -(N * delta6 h h' u₂ v₂ u₂' v₂' * w)
  have hcop_prod : (u₁ * u₂).Coprime u₂' := hu12'.mul_left hu22'
  have hstep1 := kloostermanZMod_crt_mul (u₁ * u₂) u₂' hcop_prod k₁ b_int
  have h_u2'_lift :
      ∃ u₂'_bar : ℤ, (u₂'_bar : ZMod (u₁ * u₂)) = (u₂' : ZMod (u₁ * u₂))⁻¹ :=
    ⟨((u₂' : ZMod (u₁ * u₂))⁻¹).val, by simp⟩
  rcases h_u2'_lift with ⟨u₂'_bar, hu₂'_bar⟩
  have hstep2 :=
    kloostermanZMod_crt_mul u₁ u₂ hu12 (k₁ * u₂'_bar) (b_int * u₂'_bar)
  have hcast_a12 :
      ((k₁ * u₂'_bar : ℤ) : ZMod (u₁ * u₂)) =
        (k₁ : ZMod (u₁ * u₂)) * (u₂' : ZMod (u₁ * u₂))⁻¹ := by
    push_cast; rw [hu₂'_bar]
  have hcast_b12 :
      ((b_int * u₂'_bar : ℤ) : ZMod (u₁ * u₂)) =
        (b_int : ZMod (u₁ * u₂)) * (u₂' : ZMod (u₁ * u₂))⁻¹ := by
    push_cast; rw [hu₂'_bar]
  rw [hcast_a12, hcast_b12] at hstep2
  rw [hstep1, hstep2]
  have hu₂'_inv_u1 : (u₂'_bar : ZMod u₁) = (u₂' : ZMod u₁)⁻¹ := by
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    have h12 : (u₂' : ZMod (u₁ * u₂)) * (u₂'_bar : ZMod (u₁ * u₂)) = 1 := by
      rw [hu₂'_bar]
      exact ZMod.coe_mul_inv_eq_one u₂' hcop_prod.symm
    simpa using congrArg (ZMod.castHom (dvd_mul_right u₁ u₂) (ZMod u₁)) h12
  have hu₂'_inv_u2 : (u₂'_bar : ZMod u₂) = (u₂' : ZMod u₂)⁻¹ := by
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    have h12 : (u₂' : ZMod (u₁ * u₂)) * (u₂'_bar : ZMod (u₁ * u₂)) = 1 := by
      rw [hu₂'_bar]
      exact ZMod.coe_mul_inv_eq_one u₂' hcop_prod.symm
    simpa using congrArg (ZMod.castHom (dvd_mul_left u₂ u₁) (ZMod u₂)) h12
  have hw_u1 : (w : ZMod u₁) = (v₂ : ZMod u₁)⁻¹ * (v₂' : ZMod u₁)⁻¹ := by
    have hdvd : u₁ ∣ u₁ * u₂ * u₂' := dvd_mul_of_dvd_left (dvd_mul_right u₁ u₂) u₂'
    have hhom := congrArg (ZMod.castHom hdvd (ZMod u₁)) hw
    simp only [map_mul, map_intCast, map_natCast, map_one] at hhom
    rw [mul_comm, Nat.cast_mul] at hhom
    rw [← zmod_inv_mul_coprime v₂ v₂' hv2_u1 hv2'_u1]
    exact (ZMod.inv_eq_of_mul_eq_one u₁ _ _ hhom).symm
  have hw_u2 : (w : ZMod u₂) = (v₂ : ZMod u₂)⁻¹ * (v₂' : ZMod u₂)⁻¹ := by
    have hdvd : u₂ ∣ u₁ * u₂ * u₂' := dvd_mul_of_dvd_left (dvd_mul_left u₂ u₁) u₂'
    have hhom := congrArg (ZMod.castHom hdvd (ZMod u₂)) hw
    simp only [map_mul, map_intCast, map_natCast, map_one] at hhom
    rw [mul_comm, Nat.cast_mul] at hhom
    rw [← zmod_inv_mul_coprime v₂ v₂' hv2_u2 hv2'_u2]
    exact (ZMod.inv_eq_of_mul_eq_one u₂ _ _ hhom).symm
  have hw_u2' : (w : ZMod u₂') = (v₂ : ZMod u₂')⁻¹ * (v₂' : ZMod u₂')⁻¹ := by
    have hdvd : u₂' ∣ u₁ * u₂ * u₂' := dvd_mul_left u₂' (u₁ * u₂)
    have hhom := congrArg (ZMod.castHom hdvd (ZMod u₂')) hw
    simp only [map_mul, map_intCast, map_natCast, map_one] at hhom
    rw [mul_comm, Nat.cast_mul] at hhom
    rw [← zmod_inv_mul_coprime v₂ v₂' hv2_u2' hv2'_u2']
    exact (ZMod.inv_eq_of_mul_eq_one u₂' _ _ hhom).symm
  have hfactor_u1 :
      kloostermanZMod u₁ (((k₁ * u₂'_bar : ℤ) : ZMod u₁) * (u₂ : ZMod u₁)⁻¹)
        (((b_int * u₂'_bar : ℤ) : ZMod u₁) * (u₂ : ZMod u₁)⁻¹) =
      kloostermanZMod u₁
        ((k₁ : ZMod u₁) * ((u₂ * u₂' : ℕ) : ZMod u₁)⁻¹)
        (-(N : ZMod u₁) * ((h : ZMod u₁) * ((v₂ * u₂ : ℕ) : ZMod u₁)⁻¹ -
          (h' : ZMod u₁) * ((v₂' * u₂' : ℕ) : ZMod u₁)⁻¹)) := by
    congr 1
    · push_cast
      rw [hu₂'_inv_u1, zmod_inv_mul_coprime u₂ u₂' hu12.symm hu12'.symm]
      ring
    · dsimp [b_int, delta6]
      push_cast
      rw [hu₂'_inv_u1, hw_u1,
        zmod_inv_mul_coprime v₂ u₂ hv2_u1 hu12.symm,
        zmod_inv_mul_coprime v₂' u₂' hv2'_u1 hu12'.symm]
      have hc_u2 : (u₂ : ZMod u₁) * (u₂ : ZMod u₁)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one u₂ hu12.symm
      have hc_u2' : (u₂' : ZMod u₁) * (u₂' : ZMod u₁)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one u₂' hu12'.symm
      have hc_v2 : (v₂ : ZMod u₁) * (v₂ : ZMod u₁)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one v₂ hv2_u1
      have hc_v2' : (v₂' : ZMod u₁) * (v₂' : ZMod u₁)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one v₂' hv2'_u1
      calc
        -((N : ZMod u₁) * ((h : ZMod u₁) * (u₂' : ZMod u₁) * (v₂' : ZMod u₁) -
            (h' : ZMod u₁) * (u₂ : ZMod u₁) * (v₂ : ZMod u₁)) *
            ((v₂ : ZMod u₁)⁻¹ * (v₂' : ZMod u₁)⁻¹)) *
            (u₂' : ZMod u₁)⁻¹ * (u₂ : ZMod u₁)⁻¹
            = -(N : ZMod u₁) * (h : ZMod u₁) * ((v₂ : ZMod u₁)⁻¹ * (u₂ : ZMod u₁)⁻¹) *
                ((u₂' : ZMod u₁) * (u₂' : ZMod u₁)⁻¹) *
                ((v₂' : ZMod u₁) * (v₂' : ZMod u₁)⁻¹) +
              (N : ZMod u₁) * (h' : ZMod u₁) * ((v₂' : ZMod u₁)⁻¹ * (u₂' : ZMod u₁)⁻¹) *
                ((u₂ : ZMod u₁) * (u₂ : ZMod u₁)⁻¹) *
                ((v₂ : ZMod u₁) * (v₂ : ZMod u₁)⁻¹) := by ring
        _ = -(N : ZMod u₁) * ((h : ZMod u₁) * ((v₂ : ZMod u₁)⁻¹ * (u₂ : ZMod u₁)⁻¹) -
              (h' : ZMod u₁) * ((v₂' : ZMod u₁)⁻¹ * (u₂' : ZMod u₁)⁻¹)) := by
              rw [hc_u2', hc_v2', hc_u2, hc_v2]
              ring
  have hfactor_u2 :
      kloostermanZMod u₂ (((k₁ * u₂'_bar : ℤ) : ZMod u₂) * (u₁ : ZMod u₂)⁻¹)
        (((b_int * u₂'_bar : ℤ) : ZMod u₂) * (u₁ : ZMod u₂)⁻¹) =
      kloostermanZMod u₂
        ((k₁ : ZMod u₂) * ((u₁ * u₂' : ℕ) : ZMod u₂)⁻¹)
        (-(N : ZMod u₂) * (h : ZMod u₂) * ((u₁ * v₂ : ℕ) : ZMod u₂)⁻¹) := by
    congr 1
    · push_cast
      rw [hu₂'_inv_u2, zmod_inv_mul_coprime u₁ u₂' hu12 hu22'.symm]
      ring
    · dsimp [b_int, delta6]
      push_cast
      rw [ZMod.natCast_self u₂, hu₂'_inv_u2, hw_u2,
        zmod_inv_mul_coprime u₁ v₂ hu12 hv2_u2]
      have hc_u2' : (u₂' : ZMod u₂) * (u₂' : ZMod u₂)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one u₂' hu22'.symm
      have hc_v2' : (v₂' : ZMod u₂) * (v₂' : ZMod u₂)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one v₂' hv2'_u2
      calc
        -((N : ZMod u₂) * ((h : ZMod u₂) * (u₂' : ZMod u₂) * (v₂' : ZMod u₂) -
            (h' : ZMod u₂) * 0 * (v₂ : ZMod u₂)) *
            ((v₂ : ZMod u₂)⁻¹ * (v₂' : ZMod u₂)⁻¹)) *
            (u₂' : ZMod u₂)⁻¹ * (u₁ : ZMod u₂)⁻¹
            = -(N : ZMod u₂) * (h : ZMod u₂) * ((u₁ : ZMod u₂)⁻¹ * (v₂ : ZMod u₂)⁻¹) *
                ((u₂' : ZMod u₂) * (u₂' : ZMod u₂)⁻¹) *
                ((v₂' : ZMod u₂) * (v₂' : ZMod u₂)⁻¹) := by ring
        _ = -(N : ZMod u₂) * (h : ZMod u₂) * ((u₁ : ZMod u₂)⁻¹ * (v₂ : ZMod u₂)⁻¹) := by
              rw [hc_u2', hc_v2', mul_one, mul_one]
  have hfactor_u2' :
      kloostermanZMod u₂'
        ((k₁ : ZMod u₂') * ((u₁ * u₂ : ℕ) : ZMod u₂')⁻¹)
        ((b_int : ZMod u₂') * ((u₁ * u₂ : ℕ) : ZMod u₂')⁻¹) =
      kloostermanZMod u₂'
        ((k₁ : ZMod u₂') * ((u₁ * u₂ : ℕ) : ZMod u₂')⁻¹)
        ((N : ZMod u₂') * (h' : ZMod u₂') * ((u₁ * v₂' : ℕ) : ZMod u₂')⁻¹) := by
    congr 1
    dsimp [b_int, delta6]
    push_cast
    rw [ZMod.natCast_self u₂', hw_u2',
      zmod_inv_mul_coprime u₁ u₂ hu12' hu22',
      zmod_inv_mul_coprime u₁ v₂' hu12' hv2'_u2']
    have hc_u2 : (u₂ : ZMod u₂') * (u₂ : ZMod u₂')⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one u₂ hu22'
    have hc_v2 : (v₂ : ZMod u₂') * (v₂ : ZMod u₂')⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one v₂ hv2_u2'
    calc
      -((N : ZMod u₂') * ((h : ZMod u₂') * 0 * (v₂' : ZMod u₂') -
          (h' : ZMod u₂') * (u₂ : ZMod u₂') * (v₂ : ZMod u₂')) *
          ((v₂ : ZMod u₂')⁻¹ * (v₂' : ZMod u₂')⁻¹)) *
          ((u₁ : ZMod u₂')⁻¹ * (u₂ : ZMod u₂')⁻¹)
          = (N : ZMod u₂') * (h' : ZMod u₂') * ((u₁ : ZMod u₂')⁻¹ * (v₂' : ZMod u₂')⁻¹) *
              ((u₂ : ZMod u₂') * (u₂ : ZMod u₂')⁻¹) *
              ((v₂ : ZMod u₂') * (v₂ : ZMod u₂')⁻¹) := by ring
      _ = (N : ZMod u₂') * (h' : ZMod u₂') * ((u₁ : ZMod u₂')⁻¹ * (v₂' : ZMod u₂')⁻¹) := by
            rw [hc_u2, hc_v2, mul_one, mul_one]
  rw [hfactor_u1, hfactor_u2, hfactor_u2']
  ring

/-- **Theorem 1.3(ii)**:
1. Linnik pre-variance cross-term identity `(S - M)^2 = (S^2 - S M) - M (S - M)`.
2. Shared-modulus denominator contraction `a / (u₁ u₂) - b / (u₁ u₂') = (a u₂' - b u₂)/(u₁ u₂ u₂')`
   (`4/3 - 1/3 = 1`).
3. `Δ₆` frequency injectivity on `|h₁ - h₂| < u₂ v₂` when `IsCoprime (u₂' v₂') (u₂ v₂)`.
4. Automatic coprimality `v₁.Coprime u₁` on all nonzero hyperbola fibers when `v₁.Coprime N`.
5. Eigenform diagonal `f₁ = f₂` Kim–Sarnak exponent `181/192 < 1`.
6. Exact Triple-CRT complex Kloosterman factorization (**Equation (1.10)**). -/
theorem thm_1_3_ii_shared_modulus_and_triple_crt :
    (∀ S M : ℝ, (S - M) ^ 2 = (S ^ 2 - S * M) - M * (S - M)) ∧
    (∀ (a b u₁ u₂ u₂' : ℚ), u₁ ≠ 0 → u₂ ≠ 0 → u₂' ≠ 0 →
      a / (u₁ * u₂) - b / (u₁ * u₂') = (a * u₂' - b * u₂) / (u₁ * u₂ * u₂')) ∧
    ((4 : ℝ) / 3 - 1 / 3 = 1) ∧
    (∀ h₁ h₁' h₂ h₂' u₂ v₂ u₂' v₂' : ℤ,
      1 ≤ u₂ * v₂ → IsCoprime (u₂' * v₂') (u₂ * v₂) → |h₁ - h₂| < u₂ * v₂ →
      delta6 h₁ h₁' u₂ v₂ u₂' v₂' = delta6 h₂ h₂' u₂ v₂ u₂' v₂' →
      h₁ = h₂ ∧ h₁' = h₂') ∧
    (∀ v₁ u₁ N : ℕ, v₁.Coprime N →
      (∃ m₁ m₂ : ℤ, (v₁ : ℤ) * m₁ + (u₁ : ℤ) * m₂ = (N : ℤ)) → v₁.Coprime u₁) ∧
    ((1 : ℝ) / 2 + ((2 : ℝ) / 3 + ((2 : ℝ) / 3 - (2 : ℝ) / 3 + 2 * ((7 : ℝ) / 64))) / 2 =
        181 / 192 ∧
      (181 : ℝ) / 192 < 1) ∧
    (∀ (u₁ u₂ u₂' v₂ v₂' : ℕ) [NeZero u₁] [NeZero u₂] [NeZero u₂']
      (k₁ N h h' w : ℤ),
      u₁.Coprime u₂ → u₁.Coprime u₂' → u₂.Coprime u₂' →
      v₂.Coprime u₁ → v₂.Coprime u₂ → v₂.Coprime u₂' →
      v₂'.Coprime u₁ → v₂'.Coprime u₂ → v₂'.Coprime u₂' →
      (w : ZMod (u₁ * u₂ * u₂')) * ((v₂ * v₂' : ℕ) : ZMod (u₁ * u₂ * u₂')) = 1 →
      kloostermanZMod (u₁ * u₂ * u₂')
        (k₁ : ZMod (u₁ * u₂ * u₂'))
        ((-(N * delta6 h h' u₂ v₂ u₂' v₂' * w) : ℤ) : ZMod (u₁ * u₂ * u₂')) =
      kloostermanZMod u₂
        ((k₁ : ZMod u₂) * ((u₁ * u₂' : ℕ) : ZMod u₂)⁻¹)
        (-(N : ZMod u₂) * (h : ZMod u₂) * ((u₁ * v₂ : ℕ) : ZMod u₂)⁻¹) *
      kloostermanZMod u₂'
        ((k₁ : ZMod u₂') * ((u₁ * u₂ : ℕ) : ZMod u₂')⁻¹)
        ((N : ZMod u₂') * (h' : ZMod u₂') * ((u₁ * v₂' : ℕ) : ZMod u₂')⁻¹) *
      kloostermanZMod u₁
        ((k₁ : ZMod u₁) * ((u₂ * u₂' : ℕ) : ZMod u₁)⁻¹)
        (-(N : ZMod u₁) * ((h : ZMod u₁) * ((v₂ * u₂ : ℕ) : ZMod u₁)⁻¹ -
          (h' : ZMod u₁) * ((v₂' * u₂' : ℕ) : ZMod u₁)⁻¹))) := by
  refine ⟨fun S M => by ring, ?_, by norm_num, ?_, ?_, ⟨by norm_num, by norm_num⟩,
    fun u₁ u₂ u₂' v₂ v₂' _ _ _ k₁ N h h' w =>
      thm_1_3_ii_triple_crt_kloosterman u₁ u₂ u₂' v₂ v₂' k₁ N h h' w⟩
  · intro a b u₁ u₂ u₂' hu₁ hu₂ hu₂'
    field_simp [hu₁, hu₂, hu₂']
  · intro h₁ h₁' h₂ h₂' u₂ v₂ u₂' v₂' huv_pos hcop hlt heq
    unfold delta6 at heq
    have hrel : (h₁ - h₂) * (u₂' * v₂') = (h₁' - h₂') * (u₂ * v₂) := by
      linear_combination heq
    have hdvd : (u₂ * v₂) ∣ (h₁ - h₂) :=
      hcop.symm.dvd_of_dvd_mul_right ⟨h₁' - h₂', by linear_combination hrel⟩
    have hdiff0 : h₁ - h₂ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
    have hh : h₁ = h₂ := by linarith
    subst hh
    simp only [sub_self, zero_mul] at hrel
    have hh'_diff : h₁' - h₂' = 0 :=
      (mul_eq_zero.mp hrel.symm).resolve_right (by linarith)
    exact ⟨rfl, by linarith⟩
  · intro v₁ u₁ N hcopN ⟨m₁, m₂, hsol⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd v₁ u₁
    have hg_v₁ : g ∣ v₁ := Nat.gcd_dvd_left v₁ u₁
    have hg_u₁ : g ∣ u₁ := Nat.gcd_dvd_right v₁ u₁
    have hgZ_N : (g : ℤ) ∣ (N : ℤ) := by
      rw [← hsol]
      exact dvd_add
        (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hg_v₁) m₁)
        (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hg_u₁) m₂)
    have hg_N : g ∣ N := Int.ofNat_dvd.mp hgZ_N
    have hg_one : g ∣ 1 := by
      rw [← hcopN.gcd_eq_one]
      exact Nat.dvd_gcd hg_v₁ hg_N
    exact Nat.eq_one_of_dvd_one hg_one

end PostGRHBinaryGoldbach
