module

public import F2ShortKloosterman.GaloisMoore
public import Mathlib.Analysis.Complex.Exponential

/-!
# Zero-Remainder Selberg Sieve on Shifted Degree-`m` Boxes

This module formalizes Section 2.2 (**Lemma 2.2**, `lem:selberg`) of
*Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the Quarter-Root Threshold and
Characteristic-2 Structural Identities*:

* Exact zero-remainder divisibility in any ultrametric box `w₁ + 𝒫_{< m}`:
  `card_polySpace_dvd_shift` proves `#{u ∈ 𝒫_{< m} : ℓ ∣ (w₁ + u)} = 2^{m - deg ℓ}` for every
  monic `ℓ ∈ 𝔽₂[T]` of degree `≤ m`.
* Prime window `primeWindow K₀ K₁ := ⋃_{k = K₀}^{K₁} 𝒫_k` and prime-factor counting function
  `omegaWindow K₀ K₁ z := #{p ∈ 𝒫_ℐ : p ∣ z}`.
* Exact quadratic-form diagonalization of Selberg's upper-bound sieve (`selberg_sieve_le_div_G`),
  Markov degree concentration (`selberg_markov_half_P_lt_G`), Euler product lower bound
  (`selberg_euler_product_ge`), and **Lemma 2.2** (`lemma_2_2_zero_remainder_selberg_sieve`)
  with explicit absolute constant `C_sieve = 2 e^2`.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-! ## Exact Zero-Remainder Divisibility in Shifted Degree-`m` Boxes -/

open Classical in
/-- Exact zero-remainder box congruence count over `𝔽₂[T]`: for any `w₁ ∈ 𝔽₂[T]` and any monic
`ℓ ∈ 𝔽₂[T]` with `deg ℓ ≤ m`, `# {u ∈ 𝒫_{< m} : ℓ ∣ (w₁ + u)} = 2^{m - deg ℓ}`. -/
theorem card_polySpace_dvd_shift {m : ℕ} (w₁ : F2Poly) {ℓ : F2Poly}
    (hℓ_mon : ℓ.Monic) (hℓ_le : ℓ.natDegree ≤ m) :
    ((polySpace m).filter (fun u => ℓ ∣ w₁ + u)).card = 2 ^ (m - ℓ.natDegree) := by
  by_cases hℓ_deg0 : ℓ.natDegree = 0
  · have hℓ1 : ℓ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hℓ_mon hℓ_deg0
    subst hℓ1
    simp [natDegree_one, card_polySpace]
  · have hℓ1 : 1 ≤ ℓ.natDegree := Nat.pos_of_ne_zero hℓ_deg0
    let r := w₁ %ₘ ℓ
    have hr_mem : r ∈ polySpace m := by
      rw [mem_polySpace_iff]
      exact lt_of_lt_of_le (mem_polySpace_iff.mp (modByMonic_mem_polySpace hℓ1 w₁))
        (WithBot.coe_le_coe.mpr hℓ_le)
    rw [← card_polySpace (m - ℓ.natDegree)]
    symm
    refine Finset.card_bij (fun v _ => v * ℓ + r) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter]
      have hvℓ_mem : v * ℓ ∈ polySpace m := by
        rw [mem_polySpace_iff]
        by_cases hv0 : v = 0
        · simp [hv0]
        · have hm_gt : 1 ≤ m - ℓ.natDegree := by
            by_contra h0
            have heq0 : m - ℓ.natDegree = 0 := by omega
            rw [heq0, polySpace, Finset.mem_singleton] at hv
            exact hv0 hv
          have hv_deg := natDegree_lt_of_mem_polySpace hm_gt hv
          rw [degree_mul, degree_eq_natDegree hv0, degree_eq_natDegree hℓ_mon.ne_zero]
          exact WithBot.coe_lt_coe.mpr (by omega : v.natDegree + ℓ.natDegree < m)
      refine ⟨add_mem_polySpace hvℓ_mem hr_mem, ?_⟩
      use v + (w₁ /ₘ ℓ)
      have hq := Polynomial.modByMonic_add_div w₁ ℓ
      calc w₁ + (v * ℓ + r)
          = (r + ℓ * (w₁ /ₘ ℓ)) + (v * ℓ + r) := by dsimp [r]; nth_rw 1 [← hq]
        _ = ℓ * (v + (w₁ /ₘ ℓ)) + (r + r) := by ring
        _ = ℓ * (v + (w₁ /ₘ ℓ)) := by rw [poly_add_self, add_zero]
    · intro v₁ _ v₂ _ heq
      have hmul : v₁ * ℓ = v₂ * ℓ := add_right_cancel heq
      exact mul_right_cancel₀ hℓ_mon.ne_zero hmul
    · intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨hu_mem, k, hku⟩ := hu
      -- `w₁ + u = ℓ * k`, while `w₁ = r + ℓ * (w₁ /ₘ ℓ)`, so `u = (k + w₁ /ₘ ℓ) * ℓ + r`:
      let v := k + (w₁ /ₘ ℓ)
      have hu_eq : v * ℓ + r = u := by
        have hq := Polynomial.modByMonic_add_div w₁ ℓ
        have hru : r + u = v * ℓ := by
          dsimp [v]
          calc r + u = (r + w₁) + (w₁ + u) := by
                calc r + u = (w₁ + w₁) + (r + u) := by rw [poly_add_self, zero_add]
                  _ = (r + w₁) + (w₁ + u) := by ring
            _ = (r + (r + ℓ * (w₁ /ₘ ℓ))) + ℓ * k := by
                dsimp [r] at *; nth_rw 2 [← hq]; rw [hku]
            _ = (r + r) + (k + (w₁ /ₘ ℓ)) * ℓ := by ring
            _ = (k + (w₁ /ₘ ℓ)) * ℓ := by rw [poly_add_self, zero_add]
        calc v * ℓ + r = (r + u) + r := by rw [← hru]
          _ = (r + r) + u := by ring
          _ = u := by rw [poly_add_self, zero_add]
      refine ⟨v, ?_, hu_eq⟩
      have hvℓ_mem : v * ℓ ∈ polySpace m := by
        have hvℓ_eq : v * ℓ = u + r := by
          rw [← hu_eq, poly_add_cancel_right]
        rw [hvℓ_eq]
        exact add_mem_polySpace hu_mem hr_mem
      rw [mem_polySpace_iff]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hm1 : 1 ≤ m := by
          by_contra hm0
          have hmz : m = 0 := by omega
          rw [hmz, polySpace, Finset.mem_singleton] at hvℓ_mem
          exact mul_ne_zero hv0 hℓ_mon.ne_zero hvℓ_mem
        have hvℓ_deg := natDegree_lt_of_mem_polySpace hm1 hvℓ_mem
        rw [natDegree_mul hv0 hℓ_mon.ne_zero] at hvℓ_deg
        rw [degree_eq_natDegree hv0]
        exact WithBot.coe_lt_coe.mpr (by omega : v.natDegree < m - ℓ.natDegree)

/-! ## Prime Window, Subset Product Arithmetic, and Finite Möbius Inversion -/

open Classical in
/-- The prime polynomial window `𝒫_ℐ := ⋃_{k = K₀}^{K₁} 𝒫_k`. -/
noncomputable def primeWindow (K₀ K₁ : ℕ) : Finset F2Poly :=
  (Finset.Icc K₀ K₁).biUnion primeShell

open Classical in
/-- Number of distinct prime factors `ω_ℐ(z) := #{p ∈ 𝒫_ℐ : p ∣ z}` of `z` in `𝒫_ℐ`. -/
noncomputable def omegaWindow (K₀ K₁ : ℕ) (z : F2Poly) : ℕ :=
  ((primeWindow K₀ K₁).filter (fun p => p ∣ z)).card

/-- Explicit sieve constant `C_sieve := 2 e^2 > 0` in **Lemma 2.2**. -/
noncomputable def sieveConst : ℝ := 2 * Real.exp 2

theorem sieveConst_pos : 0 < sieveConst := by
  unfold sieveConst
  positivity

open Classical in
theorem mem_primeWindow_props {K₀ K₁ : ℕ} {p : F2Poly} (hp : p ∈ primeWindow K₀ K₁) :
    p.Monic ∧ Irreducible p ∧ K₀ ≤ p.natDegree ∧ p.natDegree ≤ K₁ := by
  simp only [primeWindow, Finset.mem_biUnion, Finset.mem_Icc, mem_primeShell_iff] at hp
  rcases hp with ⟨k, ⟨hk0, hk1⟩, hmon, hdeg, hirr⟩
  subst hdeg
  exact ⟨hmon, hirr, hk0, hk1⟩

private theorem prod_one_add_eq_sum_powerset {α : Type*}
    (S : Finset α) (f : α → ℝ) :
    ∏ x ∈ S, (1 + f x) = ∑ A ∈ S.powerset, ∏ x ∈ A, f x := by
  classical
  refine Finset.induction_on S (by simp) fun a S hna ih => ?_
  rw [Finset.prod_insert hna, ih, Finset.powerset_insert, Finset.sum_union]
  · have himg : ∑ A ∈ S.powerset.image (insert a), ∏ x ∈ A, f x =
        f a * ∑ B ∈ S.powerset, ∏ x ∈ B, f x := by
      rw [Finset.sum_image]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hnaB : a ∉ B := fun h => hna (Finset.mem_powerset.mp hB h)
        rw [Finset.prod_insert hnaB]
      · intro B₁ hB₁ B₂ hB₂ heq
        have hna₁ : a ∉ B₁ := fun h => hna (Finset.mem_powerset.mp hB₁ h)
        have hna₂ : a ∉ B₂ := fun h => hna (Finset.mem_powerset.mp hB₂ h)
        have her := congrArg (fun T : Finset α => T.erase a) heq
        rwa [Finset.erase_insert hna₁, Finset.erase_insert hna₂] at her
    rw [himg]
    ring
  · rw [Finset.disjoint_left]
    intro A hA1 hA2
    rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
    exact hna (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))

open Classical in
private theorem sum_alternating_powerset_eq_ite {α : Type*} (S : Finset α) :
    ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S.card - B.card) = if S = ∅ then 1 else 0 := by
  have hmul : (-1 : ℝ) ^ S.card * ∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card =
      ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S.card - B.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hle : B.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
    have hsplit : S.card = (S.card - B.card) + B.card := (Nat.sub_add_cancel hle).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, mul_one]
  rw [← hmul]
  have hprod := prod_one_add_eq_sum_powerset S (fun _ => (-1 : ℝ))
  have hpow : ∑ B ∈ S.powerset, ∏ _x ∈ B, (-1 : ℝ) = ∑ B ∈ S.powerset, (-1 : ℝ) ^ B.card :=
    Finset.sum_congr rfl fun B _ => by simp
  rw [← hpow, ← hprod]
  by_cases hS : S = ∅
  · subst hS; simp
  · obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hS
    have h0 : ∏ _x ∈ S, (1 + (-1 : ℝ)) = 0 :=
      Finset.prod_eq_zero ha (by norm_num)
    simp only [hS, ↓reduceIte]
    rw [h0, mul_zero]

open Classical in
/-- For subsets `A₁, A₂ ⊆ 𝒫_ℐ`, the squarefree products `d_{A₁}` and `d_{A₂}` have exact least
common multiple `d_{A₁ ∪ A₂}`:
`(∏_{p ∈ A₁} p) ∣ z ∧ (∏_{p ∈ A₂} p) ∣ z ↔ (∏_{p ∈ A₁ ∪ A₂} p) ∣ z`. -/
private theorem dvd_prod_union_iff {K₀ K₁ : ℕ} {A₁ A₂ : Finset F2Poly} {z : F2Poly}
    (hA₁ : A₁ ⊆ primeWindow K₀ K₁) (hA₂ : A₂ ⊆ primeWindow K₀ K₁) :
    ((∏ p ∈ A₁, p) ∣ z ∧ (∏ p ∈ A₂, p) ∣ z) ↔ (∏ p ∈ A₁ ∪ A₂, p) ∣ z := by
  constructor
  · revert hA₁
    refine Finset.induction_on A₁ ?_ ?_
    · intro _ ⟨_, hd2⟩
      simpa using hd2
    · intro q A₁' hnq ih hsub ⟨hd1, hd2⟩
      rw [Finset.prod_insert hnq] at hd1
      have hq_mem : q ∈ primeWindow K₀ K₁ := hsub (Finset.mem_insert_self q A₁')
      have hA₁'_sub : A₁' ⊆ primeWindow K₀ K₁ :=
        fun p hp => hsub (Finset.mem_insert_of_mem hp)
      have hih : (∏ p ∈ A₁' ∪ A₂, p) ∣ z :=
        ih hA₁'_sub ⟨dvd_of_mul_left_dvd hd1, hd2⟩
      have hqdvd : q ∣ z := dvd_of_mul_right_dvd hd1
      by_cases hqA₂ : q ∈ A₂
      · have hunion : insert q A₁' ∪ A₂ = A₁' ∪ A₂ := by
          ext p
          simp only [Finset.mem_union, Finset.mem_insert]
          rcases eq_or_ne p q with rfl | hne
          · simp [hqA₂]
          · simp [hne]
        rwa [hunion]
      · have hq_not_u : q ∉ A₁' ∪ A₂ := by
          simp [hnq, hqA₂]
        rw [Finset.insert_union, Finset.prod_insert hq_not_u]
        obtain ⟨_, hq_irr, _, _⟩ := mem_primeWindow_props hq_mem
        have hcop_all : ∀ p ∈ A₁' ∪ A₂, IsCoprime q p := by
          intro p hp
          have hp_mem : p ∈ primeWindow K₀ K₁ := by
            rcases Finset.mem_union.mp hp with hp1 | hp2
            · exact hA₁'_sub hp1
            · exact hA₂ hp2
          obtain ⟨_, hp_irr, _, _⟩ := mem_primeWindow_props hp_mem
          refine irreducible_isCoprime_of_not_dvd hq_irr ?_
          rintro ⟨c, hpc⟩
          rcases hp_irr.isUnit_or_isUnit hpc with huq | huc
          · exact hq_irr.not_isUnit huq
          · have hc1 : c = 1 := (isUnit_iff_eq_one c).mp huc
            rw [hc1, mul_one] at hpc
            exact hq_not_u (hpc ▸ hp)
        exact (IsCoprime.prod_right hcop_all).mul_dvd hqdvd hih
  · intro hdvd
    exact ⟨dvd_trans (Finset.prod_dvd_prod_of_subset A₁ (A₁ ∪ A₂) id Finset.subset_union_left)
             hdvd,
           dvd_trans (Finset.prod_dvd_prod_of_subset A₂ (A₁ ∪ A₂) id Finset.subset_union_right)
             hdvd⟩

/-! ## Step 1: Quadratic-Form Diagonalization and Selberg's `2^m / G(D)` Bound -/

open Classical in
private noncomputable def selbergSets (K₀ K₁ D : ℕ) : Finset (Finset F2Poly) :=
  (primeWindow K₀ K₁).powerset.filter (fun A => ∑ p ∈ A, p.natDegree ≤ D)

open Classical in
private noncomputable def phiSet (G : Finset F2Poly) : ℝ :=
  ∏ p ∈ G, ((2 : ℝ) ^ p.natDegree - 1)

private theorem phiSet_pos {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) {G : Finset F2Poly}
    (hG : G ⊆ primeWindow K₀ K₁) : 0 < phiSet G := by
  unfold phiSet
  refine Finset.prod_pos fun p hp => ?_
  obtain ⟨_, _, hk0, _⟩ := mem_primeWindow_props (hG hp)
  have hge2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p.natDegree := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_trans hK₀ hk0)
  linarith

private theorem sum_powerset_phiSet_eq_two_pow {B : Finset F2Poly} :
    ∑ G ∈ B.powerset, phiSet G = (2 : ℝ) ^ (∑ p ∈ B, p.natDegree) := by
  unfold phiSet
  rw [← prod_one_add_eq_sum_powerset B (fun p => (2 : ℝ) ^ p.natDegree - 1)]
  have hsimp : ∏ p ∈ B, (1 + ((2 : ℝ) ^ p.natDegree - 1)) = ∏ p ∈ B, (2 : ℝ) ^ p.natDegree :=
    Finset.prod_congr rfl fun p _ => by ring
  rw [hsimp]
  refine Finset.induction_on B (by simp) fun a B hna ih => ?_
  rw [Finset.prod_insert hna, Finset.sum_insert hna, pow_add, ih]

open Classical in
private theorem selberg_mobius_inversion {K₀ K₁ D : ℕ} (xi : Finset F2Poly → ℝ)
    {G : Finset F2Poly} (hG : G ∈ selbergSets K₀ K₁ D) :
    (∑ A ∈ (selbergSets K₀ K₁ D).filter (fun A => G ⊆ A),
      ∑ E ∈ (selbergSets K₀ K₁ D).filter (fun E => A ⊆ E),
        (-1 : ℝ) ^ (E.card - A.card) * xi E) = xi G := by
  let 𝒟 := selbergSets K₀ K₁ D
  have hdown : ∀ {X Y : Finset F2Poly}, X ⊆ Y → Y ∈ 𝒟 → X ∈ 𝒟 := by
    intro X Y hXY hY
    simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hY ⊢
    exact ⟨le_trans hXY hY.1, le_trans (Finset.sum_le_sum_of_subset hXY) hY.2⟩
  have hswap : (∑ A ∈ 𝒟.filter (fun A => G ⊆ A),
      ∑ E ∈ 𝒟.filter (fun E => A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) * xi E) =
      ∑ E ∈ 𝒟.filter (fun E => G ⊆ E),
        (∑ A ∈ 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ E), (-1 : ℝ) ^ (E.card - A.card)) * xi E := by
    have h1 : (∑ A ∈ 𝒟.filter (fun A => G ⊆ A),
        ∑ E ∈ 𝒟.filter (fun E => A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) * xi E) =
        ∑ p ∈ (𝒟.filter (fun A => G ⊆ A)).sigma (fun A => 𝒟.filter (fun E => A ⊆ E)),
          (-1 : ℝ) ^ (p.2.card - p.1.card) * xi p.2 :=
      (Finset.sum_sigma _ _
        (fun p : (Σ _ : Finset F2Poly, Finset F2Poly) =>
          (-1 : ℝ) ^ (p.2.card - p.1.card) * xi p.2)).symm
    have h2 : (∑ E ∈ 𝒟.filter (fun E => G ⊆ E),
        (∑ A ∈ 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ E), (-1 : ℝ) ^ (E.card - A.card)) * xi E) =
        ∑ q ∈ (𝒟.filter (fun E => G ⊆ E)).sigma (fun E => 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ E)),
          (-1 : ℝ) ^ (q.1.card - q.2.card) * xi q.1 := by
      have hinner : ∀ E ∈ 𝒟.filter (fun E => G ⊆ E),
          (∑ A ∈ 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ E), (-1 : ℝ) ^ (E.card - A.card)) * xi E =
          ∑ A ∈ 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) * xi E :=
        fun _ _ => Finset.sum_mul _ _ _
      rw [Finset.sum_congr rfl hinner]
      exact (Finset.sum_sigma _ _
        (fun q : (Σ _ : Finset F2Poly, Finset F2Poly) =>
          (-1 : ℝ) ^ (q.1.card - q.2.card) * xi q.1)).symm
    rw [h1, h2]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
      exact ⟨⟨hp.2.1, le_trans hp.1.2 hp.2.2⟩, ⟨hp.1.1, hp.1.2, hp.2.2⟩⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
      cases heq; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨⟨hq.2.1, hq.2.2.1⟩, ⟨hq.1.1, hq.2.2.2⟩⟩
    · intro _ _; rfl
  rw [hswap, Finset.sum_eq_single G]
  · have hsingle : 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ G) = {G} := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => Finset.Subset.antisymm h.2.2 h.2.1
      · rintro rfl
        exact ⟨hG, Finset.Subset.refl A, Finset.Subset.refl A⟩
    rw [hsingle, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · intro E hE hEG
    rw [Finset.mem_filter] at hE
    have hbij : ∑ A ∈ 𝒟.filter (fun A => G ⊆ A ∧ A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) =
        ∑ B ∈ (E \ G).powerset, (-1 : ℝ) ^ ((E \ G).card - B.card) := by
      symm
      refine Finset.sum_bij (fun B _ => G ∪ B) ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_powerset] at hB
        have hsubE : G ∪ B ⊆ E := Finset.union_subset hE.2 (le_trans hB Finset.sdiff_subset)
        exact Finset.mem_filter.mpr ⟨hdown hsubE hE.1, Finset.subset_union_left, hsubE⟩
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [Finset.mem_powerset] at hB₁ hB₂
        have hd₁ : Disjoint G B₁ := Disjoint.mono_right hB₁ disjoint_sdiff_self_right
        have hd₂ : Disjoint G B₂ := Disjoint.mono_right hB₂ disjoint_sdiff_self_right
        have hs := congrArg (fun T => T \ G) heq
        rwa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] at hs
      · intro A hA
        rw [Finset.mem_filter] at hA
        refine ⟨A \ G, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.2.2 (le_refl G)), ?_⟩
        exact Finset.union_sdiff_of_subset hA.2.1
      · intro B hB
        rw [Finset.mem_powerset] at hB
        have hd : Disjoint G B := Disjoint.mono_right hB disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hE.2]
        have hleG : G.card ≤ E.card := Finset.card_le_card hE.2
        congr 1
        omega
    have hsdiff_ne : E \ G ≠ ∅ := by
      intro hemp
      have hsub : E ⊆ G := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact hEG (Finset.Subset.antisymm hsub hE.2)
    rw [hbij, sum_alternating_powerset_eq_ite]
    simp [hsdiff_ne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨hG, Finset.Subset.refl G⟩))

open Classical in
private theorem selberg_quadratic_form_diag {K₀ : ℕ} (K₁ D : ℕ) (hK₀ : 1 ≤ K₀) :
    let 𝒟 := selbergSets K₀ K₁ D
    let G_sum : ℝ := ∑ G ∈ 𝒟, 1 / phiSet G
    let N : Finset F2Poly → ℝ := fun A => (2 : ℝ) ^ (∑ p ∈ A, p.natDegree)
    let xi : Finset F2Poly → ℝ := fun G => (-1 : ℝ) ^ G.card / (phiSet G * G_sum)
    let lam : Finset F2Poly → ℝ := fun A =>
      N A * ∑ E ∈ 𝒟.filter (fun E => A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) * xi E
    (∑ A₁ ∈ 𝒟, ∑ A₂ ∈ 𝒟, lam A₁ * lam A₂ / N (A₁ ∪ A₂)) = 1 / G_sum := by
  intro 𝒟 G_sum N xi lam
  have hempty_mem : (∅ : Finset F2Poly) ∈ 𝒟 := by simp [𝒟, selbergSets]
  have hphi_pos : ∀ G ∈ 𝒟, 0 < phiSet G := by
    intro G hG
    simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hG
    exact phiSet_pos hK₀ hG.1
  have hG_pos : 0 < G_sum := by
    refine Finset.sum_pos' (fun G hG => le_of_lt (one_div_pos.mpr (hphi_pos G hG))) ?_
    exact ⟨∅, hempty_mem, by simp [phiSet]⟩
  have hterm : ∀ A₁ ∈ 𝒟, ∀ A₂ ∈ 𝒟,
      lam A₁ * lam A₂ / N (A₁ ∪ A₂) =
      ∑ G ∈ 𝒟, if G ⊆ A₁ ∧ G ⊆ A₂ then phiSet G * (lam A₁ / N A₁) * (lam A₂ / N A₂) else 0 := by
    intro A₁ hA₁ A₂ _
    have hui := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := Polynomial.natDegree)
    have hN_rel : N A₁ * N A₂ = N (A₁ ∪ A₂) * N (A₁ ∩ A₂) := by
      dsimp [N]; rw [← pow_add, ← pow_add, hui]
    have hN1_ne : N A₁ ≠ 0 := by dsimp [N]; positivity
    have hN2_ne : N A₂ ≠ 0 := by dsimp [N]; positivity
    have hNu_ne : N (A₁ ∪ A₂) ≠ 0 := by dsimp [N]; positivity
    have hfrac : lam A₁ * lam A₂ / N (A₁ ∪ A₂) =
        N (A₁ ∩ A₂) * (lam A₁ / N A₁) * (lam A₂ / N A₂) := by
      rw [div_eq_iff hNu_ne]
      calc lam A₁ * lam A₂
          = (lam A₁ / N A₁) * (lam A₂ / N A₂) * (N A₁ * N A₂) := by field_simp [hN1_ne, hN2_ne]
        _ = N (A₁ ∩ A₂) * (lam A₁ / N A₁) * (lam A₂ / N A₂) * N (A₁ ∪ A₂) := by
              rw [hN_rel]; ring
    rw [hfrac]
    have hdown_inter : (A₁ ∩ A₂).powerset = 𝒟.filter (fun G => G ⊆ A₁ ∧ G ⊆ A₂) := by
      ext G
      simp only [Finset.mem_powerset, Finset.subset_inter_iff, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hA₁ ⊢
        exact ⟨⟨le_trans h1 hA₁.1, le_trans (Finset.sum_le_sum_of_subset h1) hA₁.2⟩, h1, h2⟩
      · exact fun h => h.2
    have hN_inter : N (A₁ ∩ A₂) = ∑ G ∈ (A₁ ∩ A₂).powerset, phiSet G :=
      sum_powerset_phiSet_eq_two_pow.symm
    rw [hN_inter, hdown_inter, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
  have hsum1 : ∀ A₁ ∈ 𝒟,
      ∑ A₂ ∈ 𝒟, lam A₁ * lam A₂ / N (A₁ ∪ A₂) =
      ∑ A₂ ∈ 𝒟, ∑ G ∈ 𝒟,
        if G ⊆ A₁ ∧ G ⊆ A₂ then phiSet G * (lam A₁ / N A₁) * (lam A₂ / N A₂) else 0 :=
    fun A₁ hA₁ => Finset.sum_congr rfl (hterm A₁ hA₁)
  rw [Finset.sum_congr rfl hsum1,
    Finset.sum_congr rfl (fun A₁ _ => Finset.sum_comm), Finset.sum_comm]
  have hG_collapse : ∀ G ∈ 𝒟,
      (∑ A₁ ∈ 𝒟, ∑ A₂ ∈ 𝒟,
        if G ⊆ A₁ ∧ G ⊆ A₂ then phiSet G * (lam A₁ / N A₁) * (lam A₂ / N A₂) else 0) =
      (1 / phiSet G) / G_sum ^ 2 := by
    intro G hG
    have hfactor :
        (∑ A₁ ∈ 𝒟, ∑ A₂ ∈ 𝒟,
          if G ⊆ A₁ ∧ G ⊆ A₂ then phiSet G * (lam A₁ / N A₁) * (lam A₂ / N A₂) else 0) =
        phiSet G * (∑ A ∈ 𝒟.filter (fun A => G ⊆ A), lam A / N A) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A₁ _ => ?_
      by_cases h1 : G ⊆ A₁
      · simp only [h1, true_and, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₂ _ => ?_
        by_cases h2 : G ⊆ A₂
        · simp only [h2, ↓reduceIte]; ring
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hlam_div : ∀ A ∈ 𝒟.filter (fun A => G ⊆ A),
        lam A / N A = ∑ E ∈ 𝒟.filter (fun E => A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) * xi E := by
      intro A _
      dsimp [lam]
      have hNA_ne : N A ≠ 0 := by dsimp [N]; positivity
      exact mul_div_cancel_left₀ _ hNA_ne
    rw [hfactor, Finset.sum_congr rfl hlam_div, selberg_mobius_inversion xi hG]
    dsimp [xi]
    have hphi_ne : phiSet G ≠ 0 := ne_of_gt (hphi_pos G hG)
    have hGsum_ne : G_sum ≠ 0 := ne_of_gt hG_pos
    have hpow1 : ((-1 : ℝ) ^ G.card) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; simp
    calc phiSet G * ((-1 : ℝ) ^ G.card / (phiSet G * G_sum)) ^ 2
        = phiSet G * (((-1 : ℝ) ^ G.card) ^ 2 / (phiSet G ^ 2 * G_sum ^ 2)) := by ring
      _ = phiSet G * (1 / (phiSet G ^ 2 * G_sum ^ 2)) := by rw [hpow1]
      _ = (1 / phiSet G) / G_sum ^ 2 := by field_simp [hphi_ne, hGsum_ne]
  rw [Finset.sum_congr rfl hG_collapse, ← Finset.sum_div]
  change G_sum / G_sum ^ 2 = 1 / G_sum
  have hGsum_ne : G_sum ≠ 0 := ne_of_gt hG_pos
  field_simp [hGsum_ne]

open Classical in
/-- **Selberg Upper-Bound Sieve Diagonalization:**
For `2 * D ≤ m` and `1 ≤ K₀`,
`#{u ∈ 𝒫_{< m} : ω_ℐ(w₁ + u) = 0} ≤ 2^m / (∑_{G ∈ 𝒟} 1 / φ(G))`. -/
private theorem selberg_sieve_le_div_G {m K₀ : ℕ} (K₁ D : ℕ) (w₁ : F2Poly)
    (hK₀ : 1 ≤ K₀) (h2D : 2 * D ≤ m) :
    (((polySpace m).filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0)).card : ℝ) ≤
      (2 : ℝ) ^ m / (∑ G ∈ selbergSets K₀ K₁ D, 1 / phiSet G) := by
  let 𝒟 := selbergSets K₀ K₁ D
  let G_sum : ℝ := ∑ G ∈ 𝒟, 1 / phiSet G
  have hempty_mem : (∅ : Finset F2Poly) ∈ 𝒟 := by simp [𝒟, selbergSets]
  have hphi_pos : ∀ G ∈ 𝒟, 0 < phiSet G := by
    intro G hG
    simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hG
    exact phiSet_pos hK₀ hG.1
  have hG_pos : 0 < G_sum := by
    refine Finset.sum_pos' (fun G hG => le_of_lt (one_div_pos.mpr (hphi_pos G hG))) ?_
    exact ⟨∅, hempty_mem, by simp [phiSet]⟩
  let N : Finset F2Poly → ℝ := fun A => (2 : ℝ) ^ (∑ p ∈ A, p.natDegree)
  let xi : Finset F2Poly → ℝ := fun G => (-1 : ℝ) ^ G.card / (phiSet G * G_sum)
  let lam : Finset F2Poly → ℝ := fun A =>
    N A * ∑ E ∈ 𝒟.filter (fun E => A ⊆ E), (-1 : ℝ) ^ (E.card - A.card) * xi E
  have hlam_empty : lam ∅ = 1 := by
    dsimp [lam, N, xi]
    have hfilt : 𝒟.filter (fun E => ∅ ⊆ E) = 𝒟 := by ext E; simp
    rw [pow_zero, one_mul, hfilt]
    have hsq : ∀ E ∈ 𝒟,
        (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (phiSet E * G_sum)) =
        (1 / phiSet E) / G_sum := by
      intro E _
      have h1 : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by
        rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow]
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (phiSet E * G_sum))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (phiSet E * G_sum) := by ring
        _ = (1 / phiSet E) / G_sum := by rw [h1, div_div]
    rw [Finset.sum_congr rfl hsq, ← Finset.sum_div]
    exact div_self (ne_of_gt hG_pos)
  let prodP : Finset F2Poly → F2Poly := fun A => ∏ p ∈ A, p
  let S_zero := (polySpace m).filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0)
  have hpointwise : (S_zero.card : ℝ) ≤
      ∑ u ∈ polySpace m, (∑ A ∈ 𝒟.filter (fun A => prodP A ∣ w₁ + u), lam A) ^ 2 := by
    have h1 : (S_zero.card : ℝ) = ∑ u ∈ S_zero, (1 : ℝ) := by simp
    rw [h1]
    calc ∑ u ∈ S_zero, (1 : ℝ)
        ≤ ∑ u ∈ S_zero, (∑ A ∈ 𝒟.filter (fun A => prodP A ∣ w₁ + u), lam A) ^ 2 := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [S_zero, Finset.mem_filter] at hu
            have honly_empty : 𝒟.filter (fun A => prodP A ∣ w₁ + u) = {∅} := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hA, hdvd⟩
                by_contra hne
                obtain ⟨p, hpA⟩ := Finset.ne_empty_iff_nonempty.mp hne
                simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hA
                have hp_win : p ∈ primeWindow K₀ K₁ := hA.1 hpA
                have hp_dvd : p ∣ w₁ + u := dvd_trans (Finset.dvd_prod_of_mem _ hpA) hdvd
                have hmem_om : p ∈ (primeWindow K₀ K₁).filter (fun q => q ∣ w₁ + u) :=
                  Finset.mem_filter.mpr ⟨hp_win, hp_dvd⟩
                have hpos : 0 < omegaWindow K₀ K₁ (w₁ + u) := Finset.card_pos.mpr ⟨p, hmem_om⟩
                omega
              · rintro rfl
                exact ⟨hempty_mem, by simp [prodP]⟩
            rw [honly_empty, Finset.sum_singleton, hlam_empty, one_pow]
      _ ≤ ∑ u ∈ polySpace m, (∑ A ∈ 𝒟.filter (fun A => prodP A ∣ w₁ + u), lam A) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
  have hexpand_u :
      (∑ u ∈ polySpace m, (∑ A ∈ 𝒟.filter (fun A => prodP A ∣ w₁ + u), lam A) ^ 2) =
      (2 : ℝ) ^ m * ∑ A₁ ∈ 𝒟, ∑ A₂ ∈ 𝒟, lam A₁ * lam A₂ / N (A₁ ∪ A₂) := by
    have hsq_u : ∀ u ∈ polySpace m,
        (∑ A ∈ 𝒟.filter (fun A => prodP A ∣ w₁ + u), lam A) ^ 2 =
        ∑ A₁ ∈ 𝒟, ∑ A₂ ∈ 𝒟,
          if prodP (A₁ ∪ A₂) ∣ w₁ + u then lam A₁ * lam A₂ else 0 := by
      intro u _
      rw [sq, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A₁ hA₁ => ?_
      simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hA₁
      by_cases h1 : prodP A₁ ∣ w₁ + u
      · simp only [h1, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun A₂ hA₂ => ?_
        simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hA₂
        have hlcm := dvd_prod_union_iff (z := w₁ + u) hA₁.1 hA₂.1
        by_cases h2 : prodP A₂ ∣ w₁ + u
        · have hu12 : prodP (A₁ ∪ A₂) ∣ w₁ + u := hlcm.mp ⟨h1, h2⟩
          simp [h2, hu12]
        · have hnu : ¬ prodP (A₁ ∪ A₂) ∣ w₁ + u := fun h => h2 (hlcm.mpr h).2
          simp [h2, hnu]
      · simp only [h1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun A₂ hA₂ => ?_
        simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hA₂
        have hlcm := dvd_prod_union_iff (z := w₁ + u) hA₁.1 hA₂.1
        have hnu : ¬ prodP (A₁ ∪ A₂) ∣ w₁ + u := fun h => h1 (hlcm.mpr h).1
        simp [hnu]
    rw [Finset.sum_congr rfl hsq_u, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := polySpace m)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₁ hA₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A₂ hA₂ => ?_
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [𝒟, selbergSets, Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
    have hunion_sub : A₁ ∪ A₂ ⊆ primeWindow K₀ K₁ := Finset.union_subset hA₁.1 hA₂.1
    have hmon_u : (prodP (A₁ ∪ A₂)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun p hp => (mem_primeWindow_props (hunion_sub hp)).1
    have hdeg_u : (prodP (A₁ ∪ A₂)).natDegree = ∑ p ∈ A₁ ∪ A₂, p.natDegree :=
      Polynomial.natDegree_prod_of_monic _ _ fun p hp => (mem_primeWindow_props (hunion_sub hp)).1
    have hdeg_le_m : (prodP (A₁ ∪ A₂)).natDegree ≤ m := by
      rw [hdeg_u]
      have hui := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := Polynomial.natDegree)
      omega
    rw [card_polySpace_dvd_shift w₁ hmon_u hdeg_le_m, hdeg_u]
    push_cast; dsimp [N]
    have hsplit_m : m = (m - ∑ p ∈ A₁ ∪ A₂, p.natDegree) + ∑ p ∈ A₁ ∪ A₂, p.natDegree := by
      rw [← hdeg_u]; omega
    conv_rhs => rw [hsplit_m, pow_add]
    have hpow_ne : (2 : ℝ) ^ (∑ p ∈ A₁ ∪ A₂, p.natDegree) ≠ 0 := by positivity
    field_simp [hpow_ne]
  have hdiag : (∑ A₁ ∈ 𝒟, ∑ A₂ ∈ 𝒟, lam A₁ * lam A₂ / N (A₁ ∪ A₂)) = 1 / G_sum :=
    selberg_quadratic_form_diag K₁ D hK₀
  rw [hexpand_u, hdiag, mul_one_div] at hpointwise
  exact hpointwise

/-! ## Step 2: Markov Inequality `G(2 K₁) > (1 / 2) P(ℐ)` -/

open Classical in
private noncomputable def eulerProdWindow (K₀ K₁ : ℕ) : ℝ :=
  ∏ p ∈ primeWindow K₀ K₁, (1 + 1 / ((2 : ℝ) ^ p.natDegree - 1))

open Classical in
private theorem eulerProdWindow_eq_sum_inv_phiSet (K₀ K₁ : ℕ) :
    eulerProdWindow K₀ K₁ = ∑ G ∈ (primeWindow K₀ K₁).powerset, 1 / phiSet G := by
  unfold eulerProdWindow phiSet
  rw [prod_one_add_eq_sum_powerset]
  refine Finset.sum_congr rfl fun G _ => ?_
  simp [Finset.prod_inv_distrib]

open Classical in
private theorem selberg_markov_half_P_lt_G {K₀ K₁ : ℕ}
    (hK₀ : 2 ≤ K₀) (hK₀₁ : K₀ < K₁) :
    (1 / 2 : ℝ) * eulerProdWindow K₀ K₁ <
      ∑ G ∈ selbergSets K₀ K₁ (2 * K₁), 1 / phiSet G := by
  let W := primeWindow K₀ K₁
  let 𝒟 := selbergSets K₀ K₁ (2 * K₁)
  let P_prod := eulerProdWindow K₀ K₁
  have hK₀1 : 1 ≤ K₀ := by omega
  have hP_pos : 0 < P_prod := by
    unfold P_prod eulerProdWindow
    refine Finset.prod_pos fun p hp => ?_
    obtain ⟨_, _, hk0, _⟩ := mem_primeWindow_props hp
    have hge2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p.natDegree := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_trans hK₀1 hk0)
    have hden_pos : 0 < (2 : ℝ) ^ p.natDegree - 1 := by linarith
    positivity
  -- Partition `W.powerset = 𝒟 ∪ 𝒟_compl`:
  let 𝒟_compl := W.powerset.filter (fun G => 2 * K₁ + 1 ≤ ∑ p ∈ G, p.natDegree)
  have hpart_P : P_prod = (∑ G ∈ 𝒟, 1 / phiSet G) + (∑ G ∈ 𝒟_compl, 1 / phiSet G) := by
    dsimp [P_prod]
    rw [eulerProdWindow_eq_sum_inv_phiSet, ← Finset.sum_union]
    · congr 1
      ext G
      simp only [W, 𝒟, 𝒟_compl, selbergSets, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hG
        by_cases hle : ∑ p ∈ G, p.natDegree ≤ 2 * K₁
        · exact Or.inl ⟨hG, hle⟩
        · exact Or.inr ⟨hG, by omega⟩
      · rintro (⟨hG, _⟩ | ⟨hG, _⟩) <;> exact hG
    · rw [Finset.disjoint_left]
      intro G h1 h2
      simp only [𝒟, 𝒟_compl, selbergSets, Finset.mem_filter] at h1 h2
      omega
  -- Exact first-moment expectation identity over `W.powerset`:
  have hexp_deg :
      ∑ G ∈ W.powerset, ((∑ p ∈ G, p.natDegree : ℕ) : ℝ) * (1 / phiSet G) =
      P_prod * ∑ p ∈ W, (p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree := by
    have hlhs_swap :
        ∑ G ∈ W.powerset, ((∑ p ∈ G, p.natDegree : ℕ) : ℝ) * (1 / phiSet G) =
        ∑ p ∈ W, (p.natDegree : ℝ) * ∑ G ∈ W.powerset.filter (fun G => p ∈ G), 1 / phiSet G := by
      have hpush : ∀ G ∈ W.powerset,
          ((∑ p ∈ G, p.natDegree : ℕ) : ℝ) * (1 / phiSet G) =
          ∑ p ∈ W, if p ∈ G then (p.natDegree : ℝ) * (1 / phiSet G) else 0 := by
        intro G hG
        rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_filter]
        have hGW : W.filter (fun p => p ∈ G) = G :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hG))
        rw [hGW]
      rw [Finset.sum_congr rfl hpush, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hlhs_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    -- Bijection `H ∈ (W.erase p).powerset ↦ insert p H ∈ W.powerset.filter (p ∈ ·)`:
    have hbij_p :
        ∑ G ∈ W.powerset.filter (fun G => p ∈ G), 1 / phiSet G =
        (1 / ((2 : ℝ) ^ p.natDegree - 1)) *
          ∏ q ∈ W.erase p, (1 + 1 / ((2 : ℝ) ^ q.natDegree - 1)) := by
      rw [prod_one_add_eq_sum_powerset, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun H _ => insert p H) ?_ ?_ ?_ ?_
      · intro H hH
        rw [Finset.mem_powerset] at hH
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
            ⟨hp, le_trans hH (Finset.erase_subset p W)⟩),
           Finset.mem_insert_self p H⟩
      · intro H₁ hH₁ H₂ hH₂ heq
        have hnp₁ : p ∉ H₁ := fun h => (Finset.notMem_erase p W) (Finset.mem_powerset.mp hH₁ h)
        have hnp₂ : p ∉ H₂ := fun h => (Finset.notMem_erase p W) (Finset.mem_powerset.mp hH₂ h)
        have her := congrArg (fun T => T.erase p) heq
        rwa [Finset.erase_insert hnp₁, Finset.erase_insert hnp₂] at her
      · intro G hG
        simp only [Finset.mem_filter, Finset.mem_powerset] at hG
        refine ⟨G.erase p, Finset.mem_powerset.mpr (Finset.erase_subset_erase p hG.1), ?_⟩
        exact Finset.insert_erase hG.2
      · intro H hH
        have hnp : p ∉ H := fun h => (Finset.notMem_erase p W) (Finset.mem_powerset.mp hH h)
        simp only [phiSet, Finset.prod_insert hnp, Finset.prod_inv_distrib, one_div]
        rw [mul_inv]
    rw [hbij_p]
    have hP_split : P_prod = (1 + 1 / ((2 : ℝ) ^ p.natDegree - 1)) *
        ∏ q ∈ W.erase p, (1 + 1 / ((2 : ℝ) ^ q.natDegree - 1)) := by
      change (∏ q ∈ W, (1 + 1 / ((2 : ℝ) ^ q.natDegree - 1))) = _
      conv_lhs => rw [← Finset.insert_erase hp]
      rw [Finset.prod_insert (Finset.notMem_erase p _)]
    obtain ⟨_, _, hk0, _⟩ := mem_primeWindow_props hp
    have hge2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p.natDegree := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (le_trans hK₀1 hk0)
    have hden_ne : (2 : ℝ) ^ p.natDegree - 1 ≠ 0 := by linarith
    have h2_ne : (2 : ℝ) ^ p.natDegree ≠ 0 := by positivity
    have hrat : 1 / ((2 : ℝ) ^ p.natDegree - 1) =
        (1 + 1 / ((2 : ℝ) ^ p.natDegree - 1)) * (1 / (2 : ℝ) ^ p.natDegree) := by
      field_simp [hden_ne, h2_ne]
      ring
    calc (p.natDegree : ℝ) *
          (1 / ((2 : ℝ) ^ p.natDegree - 1) *
            ∏ q ∈ W.erase p, (1 + 1 / ((2 : ℝ) ^ q.natDegree - 1)))
        = (1 / ((2 : ℝ) ^ p.natDegree - 1)) *
            (∏ q ∈ W.erase p, (1 + 1 / ((2 : ℝ) ^ q.natDegree - 1))) * (p.natDegree : ℝ) := by ring
      _ = ((1 + 1 / ((2 : ℝ) ^ p.natDegree - 1)) *
            ∏ q ∈ W.erase p, (1 + 1 / ((2 : ℝ) ^ q.natDegree - 1))) *
            ((p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree) := by nth_rw 1 [hrat]; ring
      _ = P_prod * ((p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree) := by rw [← hP_split]
  -- Bound `∑_{p ∈ W} deg p / 2^{deg p} ≤ K₁`:
  have hmean_le : ∑ p ∈ W, (p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree ≤ (K₁ : ℝ) := by
    have hdisj : (Finset.Icc K₀ K₁ : Set ℕ).PairwiseDisjoint primeShell := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((mem_primeShell_iff.mp hp1).2.1.symm.trans (mem_primeShell_iff.mp hp2).2.1)
    dsimp [W, primeWindow]
    rw [Finset.sum_biUnion hdisj]
    have hshell_le : ∀ k ∈ Finset.Icc K₀ K₁,
        ∑ p ∈ primeShell k, (p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree ≤ (1 : ℝ) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hconst : ∀ p ∈ primeShell k,
          (p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree = (k : ℝ) / (2 : ℝ) ^ k := by
        intro p hp
        rw [(mem_primeShell_iff.mp hp).2.1]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hmul_k : ((primeShell k).card : ℝ) * ((k : ℝ) / (2 : ℝ) ^ k) =
          ((k * (primeShell k).card : ℕ) : ℝ) / (2 : ℝ) ^ k := by push_cast; ring
      rw [hmul_k, div_le_one (by positivity)]
      exact_mod_cast mul_card_primeShell_le (by omega : 1 ≤ k)
    calc ∑ k ∈ Finset.Icc K₀ K₁, ∑ p ∈ primeShell k, (p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree
        ≤ ∑ _k ∈ Finset.Icc K₀ K₁, (1 : ℝ) := Finset.sum_le_sum hshell_le
      _ = ((K₁ + 1 - K₀ : ℕ) : ℝ) := by simp [Nat.card_Icc]
      _ ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : K₁ + 1 - K₀ ≤ K₁)
  -- Markov's inequality on `𝒟_compl`:
  have hmarkov :
      ((2 * K₁ + 1 : ℕ) : ℝ) * ∑ G ∈ 𝒟_compl, 1 / phiSet G ≤ (K₁ : ℝ) * P_prod := by
    calc ((2 * K₁ + 1 : ℕ) : ℝ) * ∑ G ∈ 𝒟_compl, 1 / phiSet G
        = ∑ G ∈ 𝒟_compl, ((2 * K₁ + 1 : ℕ) : ℝ) * (1 / phiSet G) := Finset.mul_sum _ _ _
      _ ≤ ∑ G ∈ 𝒟_compl, ((∑ p ∈ G, p.natDegree : ℕ) : ℝ) * (1 / phiSet G) := by
            refine Finset.sum_le_sum fun G hG => ?_
            simp only [𝒟_compl, Finset.mem_filter, Finset.mem_powerset] at hG
            have hpos : 0 ≤ 1 / phiSet G := le_of_lt (one_div_pos.mpr (phiSet_pos hK₀1 hG.1))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG.2) hpos
      _ ≤ ∑ G ∈ W.powerset, ((∑ p ∈ G, p.natDegree : ℕ) : ℝ) * (1 / phiSet G) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro G hG _
            have hpos : 0 ≤ 1 / phiSet G :=
              le_of_lt (one_div_pos.mpr (phiSet_pos hK₀1 (Finset.mem_powerset.mp hG)))
            positivity
      _ = P_prod * ∑ p ∈ W, (p.natDegree : ℝ) / (2 : ℝ) ^ p.natDegree := hexp_deg
      _ ≤ P_prod * (K₁ : ℝ) := mul_le_mul_of_nonneg_left hmean_le (le_of_lt hP_pos)
      _ = (K₁ : ℝ) * P_prod := mul_comm _ _
  have hcompl_lt : ∑ G ∈ 𝒟_compl, 1 / phiSet G < (1 / 2 : ℝ) * P_prod := by
    have h2K1_pos : (0 : ℝ) < ((2 * K₁ + 1 : ℕ) : ℝ) := by positivity
    have hle_div : ∑ G ∈ 𝒟_compl, 1 / phiSet G ≤ ((K₁ : ℝ) / ((2 * K₁ + 1 : ℕ) : ℝ)) * P_prod := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2K1_pos, mul_comm]
      exact hmarkov
    have hlt_half : (K₁ : ℝ) / ((2 * K₁ + 1 : ℕ) : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ h2K1_pos (by norm_num)]
      push_cast
      linarith
    exact lt_of_le_of_lt hle_div (mul_lt_mul_of_pos_right hlt_half hP_pos)
  linarith

/-! ## Step 3: Euler Product Lower Bound `P(ℐ) ≥ e^{-2} (K₁ / K₀)` and Proof of Lemma 2.2 -/

private noncomputable def tailMaj (k : ℕ) : ℝ :=
  (if k % 2 = 0 then (4 : ℝ) else 3) / (2 : ℝ) ^ (k / 2)

private theorem tailMaj_step (k : ℕ) :
    tailMaj k - tailMaj (k + 1) = 1 / (2 : ℝ) ^ (k / 2) := by
  unfold tailMaj
  by_cases hev : k % 2 = 0
  · have hodd : (k + 1) % 2 ≠ 0 := by omega
    have hdiv : (k + 1) / 2 = k / 2 := by omega
    simp only [hev, ↓reduceIte, hodd, hdiv]
    ring
  · have hev1 : (k + 1) % 2 = 0 := by omega
    have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
    simp only [hev, ↓reduceIte, hev1, hdiv, pow_succ]
    have h2ne : (2 : ℝ) ^ (k / 2) ≠ 0 := by positivity
    field_simp [h2ne]
    norm_num

private theorem sum_tail_le_two {K₀ K₁ : ℕ} (hK₀ : 2 ≤ K₀) (hle : K₀ ≤ K₁) :
    ∑ k ∈ Finset.Icc K₀ K₁, (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) ≤ 2 := by
  have hterm_le : ∀ k ∈ Finset.Icc K₀ K₁,
      (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) ≤ tailMaj k - tailMaj (k + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [tailMaj_step]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_trans hK₀ hk.1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k / 2) := by positivity
    rw [div_le_div_iff₀ (by positivity) hpow_pos]
    nlinarith
  have htele : ∀ n : ℕ, K₀ ≤ n →
      ∑ k ∈ Finset.Icc K₀ n, (tailMaj k - tailMaj (k + 1)) = tailMaj K₀ - tailMaj (n + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : K₀ ≤ m
      · have hicc : Finset.Icc K₀ (m + 1) = insert (m + 1) (Finset.Icc K₀ m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc K₀ m := by simp
        rw [hicc, Finset.sum_insert hnot, ih hm]
        ring
      · have heq : K₀ = m + 1 := by omega
        subst heq
        simp
  have hmaj_mono : ∀ n : ℕ, 2 ≤ n → tailMaj n ≤ 2 := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : 2 ≤ m
      · have hstep := tailMaj_step m
        have hpos : 0 ≤ 1 / (2 : ℝ) ^ (m / 2) := by positivity
        linarith [ih hm2]
      · have hm1 : m = 1 := by omega
        subst hm1
        unfold tailMaj
        norm_num
  have hnonneg : 0 ≤ tailMaj (K₁ + 1) := by
    unfold tailMaj
    split_ifs <;> positivity
  calc ∑ k ∈ Finset.Icc K₀ K₁, (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2))
      ≤ ∑ k ∈ Finset.Icc K₀ K₁, (tailMaj k - tailMaj (k + 1)) := Finset.sum_le_sum hterm_le
    _ = tailMaj K₀ - tailMaj (K₁ + 1) := htele K₁ hle
    _ ≤ tailMaj K₀ := by linarith
    _ ≤ 2 := hmaj_mono K₀ hK₀

private theorem exp_harmonic_Icc_ge {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) (hle : K₀ ≤ K₁) :
    ((K₁ + 1 : ℕ) : ℝ) / (K₀ : ℝ) ≤
      Real.exp (∑ k ∈ Finset.Icc K₀ K₁, 1 / (k : ℝ)) := by
  rw [Real.exp_sum]
  have htele : ∀ n : ℕ, K₀ ≤ n →
      ((n + 1 : ℕ) : ℝ) / (K₀ : ℝ) ≤ ∏ k ∈ Finset.Icc K₀ n, Real.exp (1 / (k : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : K₀ ≤ m
      · have hicc : Finset.Icc K₀ (m + 1) = insert (m + 1) (Finset.Icc K₀ m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc K₀ m := by simp
        rw [hicc, Finset.prod_insert hnot]
        have hexp_step : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
            Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := by
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have halg : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) + 1 := by
            push_cast
            field_simp [hm1_ne]
            ring
          rw [halg]
          exact Real.add_one_le_exp _
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        calc ((m + 1 + 1 : ℕ) : ℝ) / (K₀ : ℝ)
            = (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / (K₀ : ℝ)) := by
                push_cast; field_simp [hm1_ne]; ring
          _ ≤ Real.exp (1 / ((m + 1 : ℕ) : ℝ)) * ∏ k ∈ Finset.Icc K₀ m, Real.exp (1 / (k : ℝ)) :=
                mul_le_mul hexp_step (ih hm) (by positivity) (by positivity)
      · have heq : K₀ = m + 1 := by omega
        subst heq
        simp only [Finset.Icc_self, Finset.prod_singleton]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have halg : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
            1 / ((m + 1 : ℕ) : ℝ) + 1 := by
          push_cast; field_simp [hm1_ne]; ring
        rw [halg]
        exact Real.add_one_le_exp _
  exact htele K₁ hle

open Classical in
private theorem selberg_euler_product_ge {K₀ K₁ : ℕ}
    (hK₀ : 2 ≤ K₀) (hK₀₁ : K₀ < K₁) :
    Real.exp (-2) * ((K₁ : ℝ) / (K₀ : ℝ)) ≤ eulerProdWindow K₀ K₁ := by
  let W := primeWindow K₀ K₁
  have hle : K₀ ≤ K₁ := le_of_lt hK₀₁
  -- Bound `P_prod⁻¹ = ∏_{p ∈ W} (1 - 2^{-deg p}) ≤ exp(- ∑_{p ∈ W} 2^{-deg p})`:
  have hfactor_inv : ∀ p ∈ W,
      (1 + 1 / ((2 : ℝ) ^ p.natDegree - 1))⁻¹ = 1 - 1 / (2 : ℝ) ^ p.natDegree := by
    intro p hp
    obtain ⟨_, _, hk0, _⟩ := mem_primeWindow_props hp
    have hge2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p.natDegree := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ p.natDegree)
    have hden_ne : (2 : ℝ) ^ p.natDegree - 1 ≠ 0 := by linarith
    have h2_ne : (2 : ℝ) ^ p.natDegree ≠ 0 := by positivity
    have h1 : 1 + 1 / ((2 : ℝ) ^ p.natDegree - 1) =
        (2 : ℝ) ^ p.natDegree / ((2 : ℝ) ^ p.natDegree - 1) := by
      field_simp [hden_ne]; ring
    rw [h1, inv_div]
    field_simp [h2_ne]
  have hinv_le : (eulerProdWindow K₀ K₁)⁻¹ ≤
      Real.exp (- ∑ p ∈ W, 1 / (2 : ℝ) ^ p.natDegree) := by
    unfold eulerProdWindow
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl hfactor_inv,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun _ _ => Real.one_sub_le_exp_neg _)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ p.natDegree := by
      exact_mod_cast Nat.one_le_pow p.natDegree 2 (by norm_num)
    have hle1 : 1 / (2 : ℝ) ^ p.natDegree ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    linarith
  have hP_pos : 0 < eulerProdWindow K₀ K₁ := by
    unfold eulerProdWindow
    refine Finset.prod_pos fun p hp => ?_
    obtain ⟨_, _, hk0, _⟩ := mem_primeWindow_props hp
    have hge2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p.natDegree := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ p.natDegree)
    have hden_pos : 0 < (2 : ℝ) ^ p.natDegree - 1 := by linarith
    positivity
  have hP_ge_exp : Real.exp (∑ p ∈ W, 1 / (2 : ℝ) ^ p.natDegree) ≤ eulerProdWindow K₀ K₁ := by
    have h := inv_anti₀ (inv_pos.mpr hP_pos) hinv_le
    rwa [inv_inv, ← Real.exp_neg, neg_neg] at h
  -- Lower bound `∑_{p ∈ W} 2^{-deg p} ≥ (∑_{k = K₀}^{K₁} 1 / k) - 2`:
  have hdisj : (Finset.Icc K₀ K₁ : Set ℕ).PairwiseDisjoint primeShell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((mem_primeShell_iff.mp hp1).2.1.symm.trans (mem_primeShell_iff.mp hp2).2.1)
  have hsum_ge :
      (∑ k ∈ Finset.Icc K₀ K₁, 1 / (k : ℝ)) - 2 ≤ ∑ p ∈ W, 1 / (2 : ℝ) ^ p.natDegree := by
    have hW_eq : ∑ p ∈ W, 1 / (2 : ℝ) ^ p.natDegree =
        ∑ k ∈ Finset.Icc K₀ K₁, ((primeShell k).card : ℝ) / (2 : ℝ) ^ k := by
      dsimp [W, primeWindow]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : ∀ p ∈ primeShell k, 1 / (2 : ℝ) ^ p.natDegree = 1 / (2 : ℝ) ^ k :=
        fun p hp => by rw [(mem_primeShell_iff.mp hp).2.1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hW_eq]
    have hk_ge : ∀ k ∈ Finset.Icc K₀ K₁,
        1 / (k : ℝ) - (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) ≤
          ((primeShell k).card : ℝ) / (2 : ℝ) ^ k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : 2 ≤ k := le_trans hK₀ hk.1
      have hsub := two_pow_sub_le_mul_card_primeShell hk2
      have hsub_real :
          (2 : ℝ) ^ k - 2 * (2 : ℝ) ^ (k / 2) ≤ (k : ℝ) * ((primeShell k).card : ℝ) := by
        by_cases hcmp : 2 * 2 ^ (k / 2) ≤ 2 ^ k
        · have hcast : ((2 ^ k - 2 * 2 ^ (k / 2) : ℕ) : ℝ) ≤
              ((k * (primeShell k).card : ℕ) : ℝ) := by exact_mod_cast hsub
          rw [Nat.cast_sub hcmp] at hcast
          simpa using hcast
        · have hneg : (2 : ℝ) ^ k - 2 * (2 : ℝ) ^ (k / 2) ≤ 0 := by
            have hlt : (2 : ℝ) ^ k < 2 * (2 : ℝ) ^ (k / 2) := by
              exact_mod_cast (by omega : 2 ^ k < 2 * 2 ^ (k / 2))
            linarith
          exact le_trans hneg (by positivity)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hdiv_step : ((2 : ℝ) ^ k - 2 * (2 : ℝ) ^ (k / 2)) / ((k : ℝ) * (2 : ℝ) ^ k) ≤
          ((primeShell k).card : ℝ) / (2 : ℝ) ^ k := by
        rw [div_le_div_iff₀ (mul_pos hk_pos h2k_pos) h2k_pos]
        nlinarith
      have halg_le : 1 / (k : ℝ) - (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) ≤
          ((2 : ℝ) ^ k - 2 * (2 : ℝ) ^ (k / 2)) / ((k : ℝ) * (2 : ℝ) ^ k) := by
        have hpow_sq : ((2 : ℝ) ^ (k / 2)) ^ 2 ≤ (2 : ℝ) ^ k := by
          rw [← pow_mul]
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k / 2 * 2 ≤ k)
        have hp1_pos : (0 : ℝ) < (2 : ℝ) ^ (k / 2) := by positivity
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hlhs_eq : 1 / (k : ℝ) - (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) =
            ((2 : ℝ) ^ (k / 2) - 2) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) := by
          have hp1_ne : (2 : ℝ) ^ (k / 2) ≠ 0 := ne_of_gt hp1_pos
          field_simp [hk_ne, hp1_ne]
        rw [hlhs_eq, div_le_div_iff₀ (mul_pos hk_pos hp1_pos) (mul_pos hk_pos h2k_pos)]
        nlinarith
      exact le_trans halg_le hdiv_step
    calc (∑ k ∈ Finset.Icc K₀ K₁, 1 / (k : ℝ)) - 2
        ≤ (∑ k ∈ Finset.Icc K₀ K₁, 1 / (k : ℝ)) -
            ∑ k ∈ Finset.Icc K₀ K₁, (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2)) := by
              linarith [sum_tail_le_two hK₀ hle]
      _ = ∑ k ∈ Finset.Icc K₀ K₁, (1 / (k : ℝ) - (2 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ (k / 2))) :=
            (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ k ∈ Finset.Icc K₀ K₁, ((primeShell k).card : ℝ) / (2 : ℝ) ^ k :=
            Finset.sum_le_sum hk_ge
  have hexp_mono := Real.exp_le_exp.mpr hsum_ge
  rw [sub_eq_add_neg, add_comm, Real.exp_add] at hexp_mono
  have hK1_le : (K₁ : ℝ) / (K₀ : ℝ) ≤ ((K₁ + 1 : ℕ) : ℝ) / (K₀ : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_succ K₁
  calc Real.exp (-2) * ((K₁ : ℝ) / (K₀ : ℝ))
      ≤ Real.exp (-2) * (((K₁ + 1 : ℕ) : ℝ) / (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hK1_le (by positivity)
    _ ≤ Real.exp (-2) * Real.exp (∑ k ∈ Finset.Icc K₀ K₁, 1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_harmonic_Icc_ge (by omega) hle) (by positivity)
    _ ≤ Real.exp (∑ p ∈ W, 1 / (2 : ℝ) ^ p.natDegree) := hexp_mono
    _ ≤ eulerProdWindow K₀ K₁ := hP_ge_exp

open Classical in
/-- **Lemma 2.2 (`lem:selberg`): Self-contained zero-remainder Selberg sieve on shifted
degree-`m` boxes.**
For `m ≥ 16`, `2 ≤ K₀ < K₁ ≤ m / 4`, and any shift `w₁ ∈ 𝔽₂[T]`,
`#{u ∈ 𝒫_{< m} : ω_ℐ(w₁ + u) = 0} ≤ (2 e^2) · (K₀ / K₁) · 2^m`. -/
theorem lemma_2_2_zero_remainder_selberg_sieve {m K₀ K₁ : ℕ} (w₁ : F2Poly)
    (_hm : 16 ≤ m) (hK₀ : 2 ≤ K₀) (hK₀₁ : K₀ < K₁) (hK₁ : K₁ ≤ m / 4) :
    (((polySpace m).filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0)).card : ℝ) ≤
      sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m := by
  have h2D : 2 * (2 * K₁) ≤ m := by omega
  have hsieve := selberg_sieve_le_div_G K₁ (2 * K₁) w₁ (by omega : 1 ≤ K₀) h2D
  have hmarkov := selberg_markov_half_P_lt_G hK₀ hK₀₁
  have heuler := selberg_euler_product_ge hK₀ hK₀₁
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (by omega : 0 < K₁)
  have hG_lb : (1 / 2 : ℝ) * (Real.exp (-2) * ((K₁ : ℝ) / (K₀ : ℝ))) <
      ∑ G ∈ selbergSets K₀ K₁ (2 * K₁), 1 / phiSet G :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left heuler (by norm_num)) hmarkov
  have hlow_pos : 0 < (1 / 2 : ℝ) * (Real.exp (-2) * ((K₁ : ℝ) / (K₀ : ℝ))) := by positivity
  have hinv_le : 1 / (∑ G ∈ selbergSets K₀ K₁ (2 * K₁), 1 / phiSet G) ≤
      1 / ((1 / 2 : ℝ) * (Real.exp (-2) * ((K₁ : ℝ) / (K₀ : ℝ)))) :=
    one_div_le_one_div_of_le hlow_pos (le_of_lt hG_lb)
  calc (((polySpace m).filter (fun u => omegaWindow K₀ K₁ (w₁ + u) = 0)).card : ℝ)
      ≤ (2 : ℝ) ^ m * (1 / (∑ G ∈ selbergSets K₀ K₁ (2 * K₁), 1 / phiSet G)) := by
          rwa [div_eq_mul_one_div] at hsieve
    _ ≤ (2 : ℝ) ^ m * (1 / ((1 / 2 : ℝ) * (Real.exp (-2) * ((K₁ : ℝ) / (K₀ : ℝ))))) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = sieveConst * ((K₀ : ℝ) / (K₁ : ℝ)) * (2 : ℝ) ^ m := by
          unfold sieveConst
          have hexp_inv : (Real.exp (-2))⁻¹ = Real.exp 2 := by
            rw [Real.exp_neg, inv_inv]
          have hexp_ne : Real.exp (-2) ≠ 0 := ne_of_gt (Real.exp_pos (-2))
          have hK₀_ne : (K₀ : ℝ) ≠ 0 := ne_of_gt hK₀_pos
          have hK₁_ne : (K₁ : ℝ) ≠ 0 := ne_of_gt hK₁_pos
          rw [← hexp_inv]
          field_simp [hexp_ne, hK₀_ne, hK₁_ne]

end F2ShortKloosterman
