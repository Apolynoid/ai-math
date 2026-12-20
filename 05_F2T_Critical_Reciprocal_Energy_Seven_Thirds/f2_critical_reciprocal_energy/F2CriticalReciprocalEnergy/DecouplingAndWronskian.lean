module

public import F2PrimeShellKloosterman

/-!
# Characteristic-2 Decoupling, Fourth-Moment Parseval Identity, and Cartier–Wronskian Lemmas

This module formalizes Section 2 (**Lemmas 2.1, 2.2, and 2.3**) of
`paper_f2_critical_reciprocal_energy.tex`:

* `coprimeMonicShell m' M` (`ℳ_{m'}'`) and `subsetReciprocalSum M S b` (`S_M(S; b)`).
* **Lemma 2.1** (`lemma_2_1_fourth_moment_parseval` and `fourth_moment_kloosterman_eq_energy`):
  exact fourth-moment Parseval identity `(1 / 2^{d_M}) ∑_{b ∈ 𝒫_{< d_M}} |S_M(S; b)|^4 = E_{+, 4}`
  and upper bound on the coprime-restricted fourth moment.
* **Equation (2.2)** (`IsDiagonal4`, `diagonalQuadruples`, `card_diagonalQuadruples`):
  exact count `3 |S|^2 - 2 |S|` of diagonal quadruples in `S^4`.
* **Lemma 2.2(i)–(ii)** (`lemma_2_2_i_decoupled_ring_identity` and
  `lemma_2_2_ii_decoupled_congr_and_offDiagonal`): characteristic-2 cross-term annihilation
  `(x₁ + x₂) y₁ y₂ + (y₁ + y₂) x₁ x₂ = δ x₁^2 + u h (u + δ + h)`, equivalence with four-point
  modular reciprocal collision, and complete 7-branch linear-dependence collapse to diagonal
  quadruples across all moduli whose prime factors have degree `≥ m`.
* **Cartier Minors and `3 × 3` Cartier Determinant** (`cartierMinor2`, `cartierMinor0`,
  `cartierMinor1`, `cartierDet3`, `cartierDet3_eq_matrix_det`).
* **Lemma 2.3(i)–(iii)** (`lemma_2_3_i_deriv_zero_iff_sq`, `lemma_2_3_ii_monic_sq_mod_criterion`,
  `cartierMinor2_mul_left`, `lemma_2_3_iii_cartier_wronskian`, `cartierDet3_natDegree_le`, and
  `lemma_2_3_iii_universal_quotient_id`).
-/

@[expose] public section

open Polynomial F2ShortKloosterman F2PrimeShellKloosterman

namespace F2CriticalReciprocalEnergy

/-! ## Section 2.1: Coprime Monic Shells and Fourth-Moment Parseval Identity (Lemma 2.1) -/

open Classical in
/-- The coprime degree-`m'` monic shell `ℳ_{m'}' = {x ∈ ℳ_{m'} : gcd(x, M) = 1}`. -/
noncomputable def coprimeMonicShell (m' : ℕ) (M : F2Poly) : Finset F2Poly :=
  (monicShell m').filter (fun x => IsCoprime x M)

open Classical in
theorem mem_coprimeMonicShell_iff {m' : ℕ} {M x : F2Poly} :
    x ∈ coprimeMonicShell m' M ↔ x ∈ monicShell m' ∧ IsCoprime x M := by
  simp [coprimeMonicShell]

open Classical in
/-- Short reciprocal exponential sum `S_M(S; b) := ∑_{x ∈ S} ψ_M(b x̄_M)` over `S ⊆ 𝒜`. -/
noncomputable def subsetReciprocalSum (M : F2Poly) (S : Finset F2Poly) (b : F2Poly) : ℝ :=
  ∑ x ∈ S, psi M (b * modInv x M)

open Classical in
theorem subsetReciprocalSum_coprimeMonicShell_eq (m' : ℕ) (M b : F2Poly) :
    subsetReciprocalSum M (coprimeMonicShell m' M) b = kloostermanSumBare m' M b := by
  unfold subsetReciprocalSum coprimeMonicShell kloostermanSumBare kloostermanSum
  simp only [mul_one]

open Classical in
/-- **Lemma 2.1 (`lem:parseval`, Equation (2.1)):**
For any `M ∈ ℳ_{d_M}` (`d_M ≥ 1`) and any finite subset `S ⊆ 𝒜`,
`2^{-d_M} ∑_{b ∈ 𝒫_{< d_M}} |S_M(S; b)|^4 = E_{+, 4}^{mod M}(S̄)`, and restricting `b` to
`gcd(b, M) = 1` does not exceed `E_{+, 4}^{mod M}(S̄)`. -/
theorem lemma_2_1_fourth_moment_parseval {d_M : ℕ} {M : F2Poly}
    (hd : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (S : Finset F2Poly) :
    ((1 : ℝ) / (2 : ℝ) ^ d_M) *
        ∑ b ∈ polySpace d_M, |subsetReciprocalSum M S b| ^ 4 =
      (modReciprocalEnergy M S 4 : ℝ) ∧
    ((1 : ℝ) / (2 : ℝ) ^ d_M) *
        ∑ b ∈ (polySpace d_M).filter (fun b => IsCoprime b M),
          |subsetReciprocalSum M S b| ^ 4 ≤
      (modReciprocalEnergy M S 4 : ℝ) := by
  let U := Fintype.piFinset (fun _ : Fin 4 => S)
  have hfourth : ∀ b : F2Poly, |subsetReciprocalSum M S b| ^ 4 =
      ∑ z ∈ U, psi M (1 * b * (∑ i : Fin 4, modInv (z i) M)) := by
    intro b
    have habs : |subsetReciprocalSum M S b| ^ 4 = (subsetReciprocalSum M S b) ^ 4 := by
      have hsq : |subsetReciprocalSum M S b| ^ 2 = (subsetReciprocalSum M S b) ^ 2 :=
        sq_abs _
      calc |subsetReciprocalSum M S b| ^ 4
          = (|subsetReciprocalSum M S b| ^ 2) ^ 2 := by ring
        _ = ((subsetReciprocalSum M S b) ^ 2) ^ 2 := by rw [hsq]
        _ = (subsetReciprocalSum M S b) ^ 4 := by ring
    rw [habs]
    unfold subsetReciprocalSum
    rw [Finset.sum_pow' S (fun x => psi M (b * modInv x M)) 4]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [one_mul, Fin.prod_univ_four, Fin.sum_univ_four]
    simp only [mul_add, psi_add]
  have hsum_eq : ∑ b ∈ polySpace d_M, |subsetReciprocalSum M S b| ^ 4 =
      ((2 : ℝ) ^ d_M) * (modReciprocalEnergy M S 4 : ℝ) := by
    simp_rw [hfourth]
    rw [Finset.sum_comm]
    have hinner : ∀ z ∈ U,
        ∑ b ∈ polySpace d_M, psi M (1 * b * (∑ i : Fin 4, modInv (z i) M)) =
          if M ∣ ∑ i : Fin 4, modInv (z i) M then (2 : ℝ) ^ d_M else 0 := by
      intro z _
      exact char_orthogonality hd hM isCoprime_one_left _
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have heq : ((1 : ℝ) / (2 : ℝ) ^ d_M) *
      ∑ b ∈ polySpace d_M, |subsetReciprocalSum M S b| ^ 4 =
      (modReciprocalEnergy M S 4 : ℝ) := by
    rw [hsum_eq]
    have h2ne : ((2 : ℝ) ^ d_M) ≠ 0 := by positivity
    field_simp [h2ne]
  refine ⟨heq, ?_⟩
  rw [← heq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => by positivity)

open Classical in
/-- **Equation (1.3) (`eq:parseval-intro`):** Fourth-moment Parseval identity for `S^{(m')}(M; b)`
on `ℳ_{m'}'` modulo `M ∈ ℳ_{2m}`. -/
theorem fourth_moment_kloosterman_eq_energy {m m' : ℕ} {M : F2Poly}
    (hm : 1 ≤ m) (hM : M ∈ monicShell (2 * m)) :
    ((1 : ℝ) / (2 : ℝ) ^ (2 * m)) *
        ∑ b ∈ polySpace (2 * m), |kloostermanSumBare m' M b| ^ 4 =
      (modReciprocalEnergy M (coprimeMonicShell m' M) 4 : ℝ) := by
  have h1 := (lemma_2_1_fourth_moment_parseval (by omega) hM
    (coprimeMonicShell m' M)).1
  simpa only [subsetReciprocalSum_coprimeMonicShell_eq] using h1

/-! ## Section 2.2: Diagonal Quadruple Classification and Counting (Equation (2.2)) -/

/-- Predicate that `(x₁, x₂, y₁, y₂)` is one of the three trivial pairings where two pairs
coincide. -/
def IsDiagonal4 (x₁ x₂ y₁ y₂ : F2Poly) : Prop :=
  (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁)

open Classical in
/-- The finite set of diagonal quadruples `z : Fin 4 → F2Poly` in `S^4`. -/
noncomputable def diagonalQuadruples (S : Finset F2Poly) : Finset (Fin 4 → F2Poly) :=
  (Fintype.piFinset (fun _ : Fin 4 => S)).filter
    (fun z => IsDiagonal4 (z 0) (z 1) (z 2) (z 3))

open Classical in
theorem mem_diagonalQuadruples_iff {S : Finset F2Poly} {z : Fin 4 → F2Poly} :
    z ∈ diagonalQuadruples S ↔
      z ∈ Fintype.piFinset (fun _ : Fin 4 => S) ∧ IsDiagonal4 (z 0) (z 1) (z 2) (z 3) := by
  simp [diagonalQuadruples]

open Classical in
theorem diagonalQuadruples_subset_energy (M : F2Poly) (S : Finset F2Poly) :
    diagonalQuadruples S ⊆
      (Fintype.piFinset (fun _ : Fin 4 => S)).filter
        (fun z => M ∣ ∑ i : Fin 4, modInv (z i) M) := by
  intro z hz
  rw [diagonalQuadruples, Finset.mem_filter] at hz
  rw [Finset.mem_filter]
  refine ⟨hz.1, ?_⟩
  rw [Fin.sum_univ_four]
  rcases hz.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, poly_add_self, zero_add, poly_add_self]
    exact dvd_zero M
  · rw [h1, h2]
    have hsum : modInv (z 2) M + modInv (z 3) M + modInv (z 2) M + modInv (z 3) M =
        (modInv (z 2) M + modInv (z 2) M) + (modInv (z 3) M + modInv (z 3) M) := by ring
    rw [hsum, poly_add_self, poly_add_self, add_zero]
    exact dvd_zero M
  · rw [h1, h2]
    have hsum : modInv (z 3) M + modInv (z 2) M + modInv (z 2) M + modInv (z 3) M =
        (modInv (z 3) M + modInv (z 3) M) + (modInv (z 2) M + modInv (z 2) M) := by ring
    rw [hsum, poly_add_self, poly_add_self, add_zero]
    exact dvd_zero M

open Classical in
private theorem card_offDiagPairs (S : Finset F2Poly) :
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = S.card * (S.card - 1) := by
  have hpart : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card +
      ((S ×ˢ S).filter (fun p => ¬ p.1 = p.2)).card = (S ×ˢ S).card :=
    Finset.card_filter_add_card_filter_not (fun p : F2Poly × F2Poly => p.1 = p.2)
  have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
    have heq : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun x => (x, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [hdiag, Finset.card_product] at hpart
  let k := S.card
  change k + ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = k * k at hpart
  change ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = k * (k - 1)
  rcases k with _ | n
  · omega
  · simp only [Nat.add_sub_cancel]
    have hmul : (n + 1) * (n + 1) = (n + 1) + (n + 1) * n := by ring
    omega

open Classical in
/-- **Equation (2.2) (`eq:diag-count`):**
The number of diagonal quadruples in `S^4` is exactly `3 |S|^2 - 2 |S|`. -/
theorem card_diagonalQuadruples (S : Finset F2Poly) :
    (diagonalQuadruples S).card = 3 * S.card ^ 2 - 2 * S.card := by
  let U := Fintype.piFinset (fun _ : Fin 4 => S)
  let D1 := U.filter (fun z => z 0 = z 1 ∧ z 2 = z 3)
  let D2 := U.filter (fun z => z 0 ≠ z 1 ∧ z 0 = z 2 ∧ z 1 = z 3)
  let D3 := U.filter (fun z => z 0 ≠ z 1 ∧ z 0 = z 3 ∧ z 1 = z 2)
  have hunion : diagonalQuadruples S = (D1 ∪ D2) ∪ D3 := by
    apply Finset.ext
    intro z
    rw [mem_diagonalQuadruples_iff, Finset.mem_union, Finset.mem_union]
    simp only [D1, D2, D3, Finset.mem_filter, IsDiagonal4]
    constructor
    · rintro ⟨hzU, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl (Or.inl ⟨hzU, h1⟩)
      · by_cases h01 : z 0 = z 1
        · exact Or.inl (Or.inl ⟨hzU, h01, h1.symm.trans (h01.trans h2)⟩)
        · exact Or.inl (Or.inr ⟨hzU, h01, h1, h2⟩)
      · by_cases h01 : z 0 = z 1
        · exact Or.inl (Or.inl ⟨hzU, h01, h2.symm.trans (h01.symm.trans h1)⟩)
        · exact Or.inr ⟨hzU, h01, h1, h2⟩
    · rintro ((⟨hzU, h1⟩ | ⟨hzU, _, h1, h2⟩) | ⟨hzU, _, h1, h2⟩)
      · exact ⟨hzU, Or.inl h1⟩
      · exact ⟨hzU, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨hzU, Or.inr (Or.inr ⟨h1, h2⟩)⟩
  have hdisj12 : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    dsimp only [D1, D2] at hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    exact hz2.2.1 hz1.2.1
  have hdisj12_3 : Disjoint (D1 ∪ D2) D3 := by
    rw [Finset.disjoint_left]
    intro z hz12 hz3
    dsimp only [D1, D2, D3] at hz12 hz3
    simp only [Finset.mem_union, Finset.mem_filter] at hz12 hz3
    rcases hz12 with hz1 | hz2
    · exact hz3.2.1 hz1.2.1
    · exact hz3.2.1 (hz3.2.2.1.trans hz2.2.2.2.symm)
  have hcard1 : D1.card = S.card ^ 2 := by
    have hbij : D1.card = (S ×ˢ S).card := by
      refine Finset.card_bij (fun z _ => (z 0, z 2)) ?_ ?_ ?_
      · intro z hz
        dsimp only [D1, U] at hz
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz
        exact Finset.mem_product.mpr ⟨hz.1 0, hz.1 2⟩
      · intro z1 hz1 z2 hz2 heq
        dsimp only [D1] at hz1 hz2
        rw [Finset.mem_filter] at hz1 hz2
        obtain ⟨h0, h2⟩ := Prod.mk.inj heq
        funext i; fin_cases i
        · exact h0
        · exact hz1.2.1.symm.trans (h0.trans hz2.2.1)
        · exact h2
        · exact hz1.2.2.symm.trans (h2.trans hz2.2.2)
      · intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        let z : Fin 4 → F2Poly := ![a, a, b, b]
        refine ⟨z, ?_, rfl⟩
        dsimp only [D1, U]
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => by fin_cases i <;> assumption, rfl, rfl⟩
    rw [hbij, Finset.card_product, sq]
  have hcard2 : D2.card = S.card * (S.card - 1) := by
    rw [← card_offDiagPairs S]
    refine Finset.card_bij (fun z _ => (z 0, z 1)) ?_ ?_ ?_
    · intro z hz
      dsimp only [D2, U] at hz
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz.1 0, hz.1 1⟩, hz.2.1⟩
    · intro z1 hz1 z2 hz2 heq
      dsimp only [D2] at hz1 hz2
      rw [Finset.mem_filter] at hz1 hz2
      obtain ⟨h0, h1⟩ := Prod.mk.inj heq
      funext i; fin_cases i
      · exact h0
      · exact h1
      · exact hz1.2.2.1.symm.trans (h0.trans hz2.2.2.1)
      · exact hz1.2.2.2.symm.trans (h1.trans hz2.2.2.2)
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      let z : Fin 4 → F2Poly := ![a, b, a, b]
      refine ⟨z, ?_, rfl⟩
      dsimp only [D2, U]
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => by fin_cases i <;> simp [z, hab.1.1, hab.1.2], hab.2, rfl, rfl⟩
  have hcard3 : D3.card = S.card * (S.card - 1) := by
    rw [← card_offDiagPairs S]
    refine Finset.card_bij (fun z _ => (z 0, z 1)) ?_ ?_ ?_
    · intro z hz
      dsimp only [D3, U] at hz
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz.1 0, hz.1 1⟩, hz.2.1⟩
    · intro z1 hz1 z2 hz2 heq
      dsimp only [D3] at hz1 hz2
      rw [Finset.mem_filter] at hz1 hz2
      obtain ⟨h0, h1⟩ := Prod.mk.inj heq
      funext i; fin_cases i
      · exact h0
      · exact h1
      · exact hz1.2.2.2.symm.trans (h1.trans hz2.2.2.2)
      · exact hz1.2.2.1.symm.trans (h0.trans hz2.2.2.1)
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_product] at hab
      let z : Fin 4 → F2Poly := ![a, b, b, a]
      refine ⟨z, ?_, rfl⟩
      dsimp only [D3, U]
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => by fin_cases i <;> simp [z, hab.1.1, hab.1.2], hab.2, rfl, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
    hcard1, hcard2, hcard3]
  rcases S.card with _ | n
  · simp
  · simp only [Nat.add_sub_cancel]
    have hcalc : (n + 1) ^ 2 + (n + 1) * n + (n + 1) * n + 2 * (n + 1) = 3 * (n + 1) ^ 2 := by
      ring
    omega

/-! ## Section 2.3: Decoupled-Square Congruence and Degenerate-Branch Classification (Lemma 2.2) -/

/-- Predicate that every irreducible factor of `M` has degree at least `m`
(satisfied uniformly by `Q₀^2` with `Q₀ ∈ 𝒫_m`, `q₁ q₂` with `q₁, q₂ ∈ 𝒫_m`, and `M ∈ 𝒫_{2m}`). -/
def HasMinPrimeFactorDeg (m : ℕ) (M : F2Poly) : Prop :=
  ∀ P : F2Poly, Irreducible P → P ∣ M → m ≤ P.natDegree

/-- All 7 nonzero `𝔽₂`-linear combinations of `(u, δ, h)` are nonzero, i.e., `{u, δ, h}` is
`𝔽₂`-linearly independent in `𝒜`. -/
def F2LinIndep3 (u d h : F2Poly) : Prop :=
  u ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ u + d ≠ 0 ∧ u + h ≠ 0 ∧ d + h ≠ 0 ∧ u + d + h ≠ 0

theorem hasMinPrimeFactorDeg_prime_sq {m : ℕ} {Q₀ : F2Poly} (hQ : Q₀ ∈ primeShell m) :
    HasMinPrimeFactorDeg m (Q₀ ^ 2) := by
  obtain ⟨_, hdeg, hirr⟩ := mem_primeShell_iff.mp hQ
  intro P hP hdvd
  have hdvdQ : P ∣ Q₀ := hP.prime.dvd_of_dvd_pow hdvd
  rcases hirr.dvd_iff.mp hdvdQ with hu | hassoc
  · exact False.elim (hP.not_isUnit hu)
  · rw [← F2ShortKloosterman.associated_iff_eq.mp hassoc, hdeg]

theorem hasMinPrimeFactorDeg_semiprime {m : ℕ} {q₁ q₂ : F2Poly}
    (hq₁ : q₁ ∈ primeShell m) (hq₂ : q₂ ∈ primeShell m) :
    HasMinPrimeFactorDeg m (q₁ * q₂) := by
  obtain ⟨_, hdeg₁, hirr₁⟩ := mem_primeShell_iff.mp hq₁
  obtain ⟨_, hdeg₂, hirr₂⟩ := mem_primeShell_iff.mp hq₂
  intro P hP hdvd
  rcases hP.prime.dvd_mul.mp hdvd with h1 | h2
  · rcases hirr₁.dvd_iff.mp h1 with hu | hassoc
    · exact False.elim (hP.not_isUnit hu)
    · rw [← F2ShortKloosterman.associated_iff_eq.mp hassoc, hdeg₁]
  · rcases hirr₂.dvd_iff.mp h2 with hu | hassoc
    · exact False.elim (hP.not_isUnit hu)
    · rw [← F2ShortKloosterman.associated_iff_eq.mp hassoc, hdeg₂]

theorem hasMinPrimeFactorDeg_inert_prime {m : ℕ} {M : F2Poly} (hM : M ∈ primeShell (2 * m)) :
    HasMinPrimeFactorDeg m M := by
  obtain ⟨_, hdeg, hirr⟩ := mem_primeShell_iff.mp hM
  intro P hP hdvd
  rcases hirr.dvd_iff.mp hdvd with hu | hassoc
  · exact False.elim (hP.not_isUnit hu)
  · rw [← F2ShortKloosterman.associated_iff_eq.mp hassoc, hdeg]; omega

/-- Property (P1): Whenever `M ≠ 0` has all prime factors of degree `≥ m`, every nonzero
polynomial `f ∈ 𝒫_{< m}` is automatically coprime to `M`. -/
theorem isCoprime_of_mem_polySpace_ne_zero {m : ℕ} {M f : F2Poly}
    (hm : 1 ≤ m) (hM_min : HasMinPrimeFactorDeg m M)
    (hf_mem : f ∈ polySpace m) (hf_nz : f ≠ 0) :
    IsCoprime f M := by
  classical
  let g := EuclideanDomain.gcd f M
  have hg_nz : g ≠ 0 := by
    intro h
    exact hf_nz (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  by_cases hgu : IsUnit g
  · have hg1 : g = 1 := (isUnit_iff_eq_one g).mp hgu
    have hab : g = f * EuclideanDomain.gcdA f M + M * EuclideanDomain.gcdB f M :=
      EuclideanDomain.gcd_eq_gcd_ab f M
    rw [hg1] at hab
    exact ⟨EuclideanDomain.gcdA f M, EuclideanDomain.gcdB f M,
      by rw [mul_comm _ f, mul_comm _ M, ← hab]⟩
  · obtain ⟨P, hP_irr, hP_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg_nz
    have hP_f : P ∣ f := dvd_trans hP_dvd_g (EuclideanDomain.gcd_dvd_left f M)
    have hP_M : P ∣ M := dvd_trans hP_dvd_g (EuclideanDomain.gcd_dvd_right f M)
    have hdeg_ge : m ≤ P.natDegree := hM_min P hP_irr hP_M
    have hdeg_le : P.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hP_f hf_nz
    have hdeg_lt : f.natDegree < m := natDegree_lt_of_mem_polySpace hm hf_mem
    omega

theorem add_mem_polySpace_of_mem_monicShell {m' : ℕ} {x y : F2Poly}
    (hx : x ∈ monicShell m') (hy : y ∈ monicShell m') :
    x + y ∈ polySpace m' := by
  rcases Finset.mem_image.mp hx with ⟨rx, hrx, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨ry, hry, rfl⟩
  have hsum : (X ^ m' + rx) + (X ^ m' + ry) = (X ^ m' + X ^ m') + (rx + ry) := by ring
  rw [hsum, poly_add_self, zero_add]
  rw [mem_polySpace_iff] at hrx hry ⊢
  exact lt_of_le_of_lt (degree_add_le rx ry) (max_lt hrx hry)

/-- Universal characteristic-2 ring identity `(x₁ + x₂) y₁ y₂ + (y₁ + y₂) x₁ x₂ = δ x₁^2 + R`. -/
theorem char2_clearing_ring_identity (x₁ x₂ y₁ y₂ : F2Poly) :
    let u := x₁ + x₂
    let d := x₁ + x₂ + y₁ + y₂
    let h := x₁ + y₁
    (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ = d * x₁ ^ 2 + u * h * (u + d + h) := by
  intro u d h
  have hx2 : x₂ = x₁ + u := by dsimp [u]; rw [poly_add_cancel_left]
  have hy1 : y₁ = x₁ + h := by dsimp [h]; rw [poly_add_cancel_left]
  have hy2 : y₂ = x₁ + u + d + h := by
    dsimp [u, d, h]
    have hcalc : x₁ + (x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁) =
        (x₁ + x₁) + (x₁ + x₁) + (x₂ + x₂) + (y₁ + y₁) + y₂ := by ring
    rw [hcalc, poly_add_self, poly_add_self, poly_add_self]; simp
  have hu_eq : x₁ + x₂ = u := rfl
  have hyv_eq : y₁ + y₂ = u + d := by
    dsimp [u, d]
    have hcalc : (x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) =
        (x₁ + x₁) + (x₂ + x₂) + (y₁ + y₂) := by ring
    rw [hcalc, poly_add_self, poly_add_self]; simp
  rw [hu_eq, hyv_eq]
  nth_rw 1 [hy1, hy2, hx2]
  have hexp : u * (x₁ + h) * (x₁ + u + d + h) + (u + d) * x₁ * (x₁ + u) =
      ((u + u) + d) * x₁ ^ 2 + (u * (u + d) + u * (u + d)) * x₁ +
        u * ((h + h) * x₁ + h * (u + d + h)) := by ring
  rw [hexp, poly_add_self, poly_add_self, poly_add_self]
  ring

/-- **Lemma 2.2(i) (`lem:decoupled-sq`, Equations (2.3)–(2.4)):**
For any quadruple `(x₁, x₂, y₁, y₂) ∈ (ℳ_{m'})^4`, `u := x₁ + x₂`, `δ := x₁ + x₂ + y₁ + y₂`,
and `h := x₁ + y₁` lie in `𝒫_{< m'}` and satisfy the exact polynomial identity
`(x₁ + x₂) y₁ y₂ + (y₁ + y₂) x₁ x₂ = δ x₁^2 + u h (u + δ + h)`. -/
theorem lemma_2_2_i_decoupled_ring_identity {m' : ℕ} {x₁ x₂ y₁ y₂ : F2Poly}
    (hx₁ : x₁ ∈ monicShell m') (hx₂ : x₂ ∈ monicShell m')
    (hy₁ : y₁ ∈ monicShell m') (hy₂ : y₂ ∈ monicShell m') :
    let u := x₁ + x₂
    let d := x₁ + x₂ + y₁ + y₂
    let h := x₁ + y₁
    u ∈ polySpace m' ∧ d ∈ polySpace m' ∧ h ∈ polySpace m' ∧
      (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ = d * x₁ ^ 2 + u * h * (u + d + h) := by
  intro u d h
  have hu : u ∈ polySpace m' := add_mem_polySpace_of_mem_monicShell hx₁ hx₂
  have hv : y₁ + y₂ ∈ polySpace m' := add_mem_polySpace_of_mem_monicShell hy₁ hy₂
  have hd : d ∈ polySpace m' := by
    have heq : d = u + (y₁ + y₂) := by dsimp [d, u]; ring
    rw [heq, mem_polySpace_iff]
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (mem_polySpace_iff.mp hu) (mem_polySpace_iff.mp hv))
  have hh : h ∈ polySpace m' := add_mem_polySpace_of_mem_monicShell hx₁ hy₁
  exact ⟨hu, hd, hh, char2_clearing_ring_identity x₁ x₂ y₁ y₂⟩

/-- Equivalence between 4-point modular reciprocal collision and the decoupled-square congruence
for arbitrary coprime quadruples modulo `M` (`deg M ≥ 1`). -/
theorem four_reciprocal_congr_iff_decoupled_sq {M x₁ x₂ y₁ y₂ : F2Poly}
    (hM : 1 ≤ M.natDegree)
    (hx₁ : IsCoprime x₁ M) (hx₂ : IsCoprime x₂ M)
    (hy₁ : IsCoprime y₁ M) (hy₂ : IsCoprime y₂ M) :
    M ∣ (modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M) ↔
      M ∣ ((x₁ + x₂ + y₁ + y₂) * x₁ ^ 2 +
        (x₁ + x₂) * (x₁ + y₁) * ((x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁))) := by
  let u₁ := modInv x₁ M
  let u₂ := modInv x₂ M
  let v₁ := modInv y₁ M
  let v₂ := modInv y₂ M
  let A := (x₁ * x₂ * y₁ * y₂) * (u₁ + u₂ + v₁ + v₂)
  let B := (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂
  have hd1 : M ∣ (x₁ * u₁ + 1) * (x₂ * y₁ * y₂) :=
    dvd_mul_of_dvd_left (dvd_mul_modInv_add_one hM hx₁) _
  have hd2 : M ∣ (x₂ * u₂ + 1) * (x₁ * y₁ * y₂) :=
    dvd_mul_of_dvd_left (dvd_mul_modInv_add_one hM hx₂) _
  have hd3 : M ∣ (y₁ * v₁ + 1) * (x₁ * x₂ * y₂) :=
    dvd_mul_of_dvd_left (dvd_mul_modInv_add_one hM hy₁) _
  have hd4 : M ∣ (y₂ * v₂ + 1) * (x₁ * x₂ * y₁) :=
    dvd_mul_of_dvd_left (dvd_mul_modInv_add_one hM hy₂) _
  have hbridge : M ∣ A + B := by
    have heq : A + B =
        (x₁ * u₁ + 1) * (x₂ * y₁ * y₂) + (x₂ * u₂ + 1) * (x₁ * y₁ * y₂) +
        (y₁ * v₁ + 1) * (x₁ * x₂ * y₂) + (y₂ * v₂ + 1) * (x₁ * x₂ * y₁) := by
      dsimp [A, B]; ring
    rw [heq]
    exact dvd_add (dvd_add (dvd_add hd1 hd2) hd3) hd4
  rw [← char2_clearing_ring_identity x₁ x₂ y₁ y₂]
  change M ∣ (u₁ + u₂ + v₁ + v₂) ↔ M ∣ B
  have hcop4 : IsCoprime (x₁ * x₂ * y₁ * y₂) M :=
    ((hx₁.mul_left hx₂).mul_left hy₁).mul_left hy₂
  constructor
  · intro hcoll
    have hmul : M ∣ A := dvd_mul_of_dvd_right hcoll _
    have hadd := dvd_add hmul hbridge
    rwa [poly_add_cancel_left] at hadd
  · intro hdec
    have hadd := dvd_add hbridge hdec
    rw [poly_add_cancel_right] at hadd
    exact hcop4.symm.dvd_of_dvd_mul_left hadd

open Classical in
theorem finset_sum_coeff {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  refine Finset.induction_on S (by simp) fun a s hna ih => ?_
  rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]

open Classical in
theorem eq_of_modInv_congr_monicShell {m m' : ℕ} {M a b : F2Poly}
    (hm : 1 ≤ m) (hmm' : m' ≤ m) (hM : M ∈ monicShell (2 * m))
    (ha : a ∈ coprimeMonicShell m' M) (hb : b ∈ coprimeMonicShell m' M)
    (hdiv : M ∣ modInv a M + modInv b M) : a = b := by
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM1 : 1 ≤ M.natDegree := by omega
  obtain ⟨ha_sh, ha_cop⟩ := mem_coprimeMonicShell_iff.mp ha
  obtain ⟨hb_sh, hb_cop⟩ := mem_coprimeMonicShell_iff.mp hb
  have hd1 : M ∣ (a * modInv a M + 1) * b :=
    dvd_mul_of_dvd_left (dvd_mul_modInv_add_one hM1 ha_cop) b
  have hd2 : M ∣ (b * modInv b M + 1) * a :=
    dvd_mul_of_dvd_left (dvd_mul_modInv_add_one hM1 hb_cop) a
  have hd3 : M ∣ (a * b) * (modInv a M + modInv b M) := dvd_mul_of_dvd_right hdiv (a * b)
  have hdab : M ∣ a + b := by
    have heq : a + b = (a * modInv a M + 1) * b + (b * modInv b M + 1) * a +
        (a * b) * (modInv a M + modInv b M) := by
      have hcalc : (a * modInv a M + 1) * b + (b * modInv b M + 1) * a +
          (a * b) * (modInv a M + modInv b M) =
          (a * b * modInv a M + a * b * modInv a M) +
          (a * b * modInv b M + a * b * modInv b M) + (a + b) := by ring
      rw [hcalc, poly_add_self, poly_add_self]; simp
    rw [heq]
    exact dvd_add (dvd_add hd1 hd2) hd3
  have hab_mem : a + b ∈ polySpace m' := add_mem_polySpace_of_mem_monicShell ha_sh hb_sh
  by_contra hne
  have hnz : a + b ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff a b).mp hz)
  have hm'1 : 1 ≤ m' := by
    by_contra hm0
    have hm0' : m' = 0 := by omega
    rw [hm0'] at hab_mem
    simp only [polySpace, Finset.mem_singleton] at hab_mem
    exact hnz hab_mem
  have hdeg_le : M.natDegree ≤ (a + b).natDegree := Polynomial.natDegree_le_of_dvd hdab hnz
  have hdeg_lt : (a + b).natDegree < m' := natDegree_lt_of_mem_polySpace hm'1 hab_mem
  omega

open Classical in
/-- **Lemma 2.2(ii) (`lem:decoupled-sq`, Equation (2.5) and Degenerate-Branch Classification):**
If `(x₁, x₂, y₁, y₂) ∈ (ℳ_{m'}')^4` collides modulo `M ∈ ℳ_{2m}` (where every prime divisor of
`M` has degree `≥ m`), then `M ∣ δ x₁^2 + u h (u + δ + h)` and `(x₁, x₂, y₁, y₂)` is
off-diagonal if and only if `(u, δ, h)` is `𝔽₂`-linearly independent in `𝒫_{< m'}`. -/
theorem lemma_2_2_ii_decoupled_congr_and_offDiagonal {m m' : ℕ} {M x₁ x₂ y₁ y₂ : F2Poly}
    (hm : 2 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m)
    (hM : M ∈ monicShell (2 * m)) (hM_min : HasMinPrimeFactorDeg m M)
    (hx₁ : x₁ ∈ coprimeMonicShell m' M) (hx₂ : x₂ ∈ coprimeMonicShell m' M)
    (hy₁ : y₁ ∈ coprimeMonicShell m' M) (hy₂ : y₂ ∈ coprimeMonicShell m' M)
    (hcoll : M ∣ modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M) :
    let u := x₁ + x₂
    let d := x₁ + x₂ + y₁ + y₂
    let h := x₁ + y₁
    M ∣ d * x₁ ^ 2 + u * h * (u + d + h) ∧
      (¬ IsDiagonal4 x₁ x₂ y₁ y₂ ↔ F2LinIndep3 u d h) := by
  intro u d h
  obtain ⟨hx₁_sh, hx₁_cop⟩ := mem_coprimeMonicShell_iff.mp hx₁
  obtain ⟨hx₂_sh, hx₂_cop⟩ := mem_coprimeMonicShell_iff.mp hx₂
  obtain ⟨hy₁_sh, hy₁_cop⟩ := mem_coprimeMonicShell_iff.mp hy₁
  obtain ⟨hy₂_sh, hy₂_cop⟩ := mem_coprimeMonicShell_iff.mp hy₂
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hM1 : 1 ≤ M.natDegree := by omega
  have _ := hm'1
  have hdec : M ∣ d * x₁ ^ 2 + u * h * (u + d + h) :=
    (four_reciprocal_congr_iff_decoupled_sq hM1 hx₁_cop hx₂_cop hy₁_cop hy₂_cop).mp hcoll
  refine ⟨hdec, ?_⟩
  constructor
  · intro hnot
    have hu0 : u ≠ 0 := by
      intro hz
      have hx12 : x₁ = x₂ := (poly_add_eq_zero_iff x₁ x₂).mp hz
      have hdiv_y : M ∣ modInv y₁ M + modInv y₂ M := by
        simpa [hx12, poly_add_self, add_assoc] using hcoll
      exact hnot (Or.inl ⟨hx12, eq_of_modInv_congr_monicShell (by omega) hmm' hM hy₁ hy₂ hdiv_y⟩)
    have hh0 : h ≠ 0 := by
      intro hz
      have hxy : x₁ = y₁ := (poly_add_eq_zero_iff x₁ y₁).mp hz
      have hdiv2 : M ∣ modInv x₂ M + modInv y₂ M := by
        have hperm : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M =
            (modInv x₁ M + modInv y₁ M) + (modInv x₂ M + modInv y₂ M) := by ring
        rw [hperm, hxy, poly_add_self, zero_add] at hcoll
        exact hcoll
      exact hnot (Or.inr (Or.inl ⟨hxy,
        eq_of_modInv_congr_monicShell (by omega) hmm' hM hx₂ hy₂ hdiv2⟩))
    have hudh0 : u + d + h ≠ 0 := by
      intro hz
      have heq_xy : u + d + h = x₁ + y₂ := by
        dsimp [u, d, h]
        have hcalc : (x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁) =
            (x₁ + x₁) + (x₂ + x₂) + (y₁ + y₁) + (x₁ + y₂) := by ring
        rw [hcalc, poly_add_self, poly_add_self, poly_add_self]; simp
      rw [heq_xy] at hz
      have hxy : x₁ = y₂ := (poly_add_eq_zero_iff x₁ y₂).mp hz
      have hdiv2 : M ∣ modInv x₂ M + modInv y₁ M := by
        have hperm : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M =
            (modInv x₁ M + modInv y₂ M) + (modInv x₂ M + modInv y₁ M) := by ring
        rw [hperm, hxy, poly_add_self, zero_add] at hcoll
        exact hcoll
      exact hnot (Or.inr (Or.inr ⟨hxy,
        eq_of_modInv_congr_monicShell (by omega) hmm' hM hx₂ hy₁ hdiv2⟩))
    have hud0 : u + d ≠ 0 := by
      intro hz
      have heq_yy : u + d = y₁ + y₂ := by
        dsimp [u, d]
        have hcalc : (x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) =
            (x₁ + x₁) + (x₂ + x₂) + (y₁ + y₂) := by ring
        rw [hcalc, poly_add_self, poly_add_self]; simp
      rw [heq_yy] at hz
      have hy12 : y₁ = y₂ := (poly_add_eq_zero_iff y₁ y₂).mp hz
      have hdiv_x : M ∣ modInv x₁ M + modInv x₂ M := by
        have hperm : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M =
            (modInv x₁ M + modInv x₂ M) + (modInv y₁ M + modInv y₂ M) := by ring
        rw [hperm, hy12, poly_add_self, add_zero] at hcoll
        exact hcoll
      exact hnot (Or.inl ⟨eq_of_modInv_congr_monicShell (by omega) hmm' hM hx₁ hx₂ hdiv_x, hy12⟩)
    have huh0 : u + h ≠ 0 := by
      intro hz
      have heq_x2y1 : u + h = x₂ + y₁ := by
        dsimp [u, h]
        have hcalc : (x₁ + x₂) + (x₁ + y₁) = (x₁ + x₁) + (x₂ + y₁) := by ring
        rw [hcalc, poly_add_self, zero_add]
      rw [heq_x2y1] at hz
      have hx2y1 : x₂ = y₁ := (poly_add_eq_zero_iff x₂ y₁).mp hz
      have hdiv2 : M ∣ modInv x₁ M + modInv y₂ M := by
        have hperm : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M =
            (modInv x₂ M + modInv y₁ M) + (modInv x₁ M + modInv y₂ M) := by ring
        rw [hperm, hx2y1, poly_add_self, zero_add] at hcoll
        exact hcoll
      exact hnot (Or.inr (Or.inr
        ⟨eq_of_modInv_congr_monicShell (by omega) hmm' hM hx₁ hy₂ hdiv2, hx2y1⟩))
    have hdh0 : d + h ≠ 0 := by
      intro hz
      have heq_x2y2 : d + h = x₂ + y₂ := by
        dsimp [d, h]
        have hcalc : (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁) =
            (x₁ + x₁) + (y₁ + y₁) + (x₂ + y₂) := by ring
        rw [hcalc, poly_add_self, poly_add_self]; simp
      rw [heq_x2y2] at hz
      have hx2y2 : x₂ = y₂ := (poly_add_eq_zero_iff x₂ y₂).mp hz
      have hdiv2 : M ∣ modInv x₁ M + modInv y₁ M := by
        have hperm : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M =
            (modInv x₂ M + modInv y₂ M) + (modInv x₁ M + modInv y₁ M) := by ring
        rw [hperm, hx2y2, poly_add_self, zero_add] at hcoll
        exact hcoll
      exact hnot (Or.inr (Or.inl
        ⟨eq_of_modInv_congr_monicShell (by omega) hmm' hM hx₁ hy₁ hdiv2, hx2y2⟩))
    have hd0 : d ≠ 0 := by
      intro hz
      have hdvd_prod : M ∣ u * h * (u + h) := by simpa [hz] using hdec
      obtain ⟨hu_m, _, hh_m, _⟩ := lemma_2_2_i_decoupled_ring_identity hx₁_sh hx₂_sh hy₁_sh hy₂_sh
      have huh_m : u + h ∈ polySpace m' := by
        rw [mem_polySpace_iff]
        exact lt_of_le_of_lt (degree_add_le u h)
          (max_lt (mem_polySpace_iff.mp hu_m) (mem_polySpace_iff.mp hh_m))
      have hsub : polySpace m' ⊆ polySpace m := by
        intro f hf
        rw [mem_polySpace_iff] at hf ⊢
        exact lt_of_lt_of_le hf (by exact_mod_cast hmm')
      have hcop_u : IsCoprime u M :=
        isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min (hsub hu_m) hu0
      have hcop_h : IsCoprime h M :=
        isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min (hsub hh_m) hh0
      have hcop_uh : IsCoprime (u + h) M :=
        isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min (hsub huh_m) huh0
      have hcop_all : IsCoprime (u * h * (u + h)) M := (hcop_u.mul_left hcop_h).mul_left hcop_uh
      rcases hcop_all with ⟨a, b, hab⟩
      have hM1_dvd : M ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right hdvd_prod a) (dvd_mul_left M b)
      have hMeq1 : M = 1 := (isUnit_iff_eq_one M).mp (isUnit_of_dvd_one hM1_dvd)
      rw [hMeq1, natDegree_one] at hM_deg
      omega
    exact ⟨hu0, hd0, hh0, hud0, huh0, hdh0, hudh0⟩
  · rintro ⟨hu0, _, hh0, _, _, _, hudh0⟩ hdiag
    rcases hdiag with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu0 (by dsimp [u]; rw [h1, poly_add_self])
    · exact hh0 (by dsimp [h]; rw [h1, poly_add_self])
    · apply hudh0
      dsimp [u, d, h]
      rw [h1]
      have hcalc : (y₂ + x₂) + (y₂ + x₂ + y₁ + y₂) + (y₂ + y₁) =
          (y₂ + y₂) + (y₂ + y₂) + (x₂ + x₂) + (y₁ + y₁) := by ring
      rw [hcalc, poly_add_self, poly_add_self, poly_add_self]; simp

/-! ## Section 2.4: Cartier Minors, `3 × 3` Cartier Determinant, and Wronskian Identities -/

/-- Uniqueness of the Cartier even-odd decomposition `A₀^2 + T A₁^2 = B₀^2 + T B₁^2`. -/
theorem polyEvenOdd_unique {a₀ a₁ b₀ b₁ : F2Poly}
    (h : a₀ ^ 2 + X * a₁ ^ 2 = b₀ ^ 2 + X * b₁ ^ 2) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  constructor
  · ext k
    have hc := congrArg (fun p : F2Poly => p.coeff (2 * k)) h
    rw [coeff_add, coeff_add, coeff_sq_even, coeff_sq_even] at hc
    rcases k with _ | j
    · simpa using hc
    · have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hidx, coeff_X_mul, coeff_X_mul, coeff_sq_odd, coeff_sq_odd, add_zero, add_zero] at hc
      exact hc
  · ext k
    have hc := congrArg (fun p : F2Poly => p.coeff (2 * k + 1)) h
    simpa [coeff_add, coeff_sq_odd, coeff_X_mul, coeff_sq_even] using hc

theorem polyEvenPart_add (F G : F2Poly) :
    polyEvenPart (F + G) = polyEvenPart F + polyEvenPart G := by
  ext k
  rw [coeff_polyEvenPart, coeff_add, coeff_add, coeff_polyEvenPart, coeff_polyEvenPart]

theorem polyEvenOdd_mul (c f : F2Poly) :
    polyEvenPart (c * f) = polyEvenPart c * polyEvenPart f + X * polyOddPart c * polyOddPart f ∧
    polyOddPart (c * f) = polyEvenPart c * polyOddPart f + polyOddPart c * polyEvenPart f := by
  apply polyEvenOdd_unique
  rw [polyEvenOdd_decomp (c * f)]
  calc c * f
      = (polyEvenPart c ^ 2 + X * polyOddPart c ^ 2) *
          (polyEvenPart f ^ 2 + X * polyOddPart f ^ 2) := by
            rw [polyEvenOdd_decomp c, polyEvenOdd_decomp f]
    _ = (polyEvenPart c ^ 2 * polyEvenPart f ^ 2 +
          X ^ 2 * polyOddPart c ^ 2 * polyOddPart f ^ 2) +
        X * (polyEvenPart c ^ 2 * polyOddPart f ^ 2 +
          polyOddPart c ^ 2 * polyEvenPart f ^ 2) := by ring
    _ = (polyEvenPart c * polyEvenPart f + X * polyOddPart c * polyOddPart f) ^ 2 +
        X * (polyEvenPart c * polyOddPart f + polyOddPart c * polyEvenPart f) ^ 2 := by
          rw [poly_add_sq, poly_add_sq]; ring

/-- **Lemma 2.3(i) (`lem:cartier-wronskian`):**
For every `F ∈ 𝔽₂[T]`, `F' = (polyOddPart F)^2`, and `F' = 0 ↔ ∃ G ∈ 𝔽₂[T], F = G^2`. -/
theorem lemma_2_3_i_deriv_zero_iff_sq (F : F2Poly) :
    Polynomial.derivative F = (polyOddPart F) ^ 2 ∧
      (Polynomial.derivative F = 0 ↔ ∃ G : F2Poly, F = G ^ 2) := by
  have hderiv : Polynomial.derivative F = (polyOddPart F) ^ 2 := by
    nth_rw 1 [← polyEvenOdd_decomp F]
    rw [Polynomial.derivative_add, derivative_sq_eq_zero, zero_add, derivative_X_mul_sq]
  refine ⟨hderiv, ?_⟩
  constructor
  · intro hz
    rw [hderiv, sq_eq_zero_iff] at hz
    refine ⟨polyEvenPart F, ?_⟩
    nth_rw 1 [← polyEvenOdd_decomp F]
    simp [hz]
  · rintro ⟨G, rfl⟩
    exact derivative_sq_eq_zero G

theorem polyEvenPart_mem_polySpace {d : ℕ} {F : F2Poly}
    (hF : F ∈ polySpace (2 * d)) : polyEvenPart F ∈ polySpace d := by
  rw [mem_polySpace_iff] at hF ⊢
  by_cases hz : polyEvenPart F = 0
  · rw [hz]; exact WithBot.bot_lt_coe d
  · refine (Polynomial.degree_lt_iff_coeff_zero _ d).mpr fun k hk => ?_
    rw [coeff_polyEvenPart]
    exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hF (by exact_mod_cast (by omega : 2 * d ≤ 2 * k)))

/-- **Lemma 2.3(ii) (`lem:cartier-wronskian`):**
For `M ∈ ℳ_{2m}` (`m ≥ 1`) and `Y ∈ 𝒫_{< 2m}`, there exists `x₁ ∈ ℳ_m` (in fact unique in `ℳ_m`)
with `M ∣ x₁^2 + Y` if and only if `Y' = M'` identically in `𝔽₂[T]`. -/
theorem lemma_2_3_ii_monic_sq_mod_criterion {m : ℕ} {M Y : F2Poly}
    (hm : 1 ≤ m) (hM : M ∈ monicShell (2 * m)) (hY : Y ∈ polySpace (2 * m)) :
    ((∃ x₁ ∈ monicShell m, M ∣ x₁ ^ 2 + Y) ↔
      Polynomial.derivative Y = Polynomial.derivative M) ∧
    (Polynomial.derivative Y = Polynomial.derivative M →
      ∃! x₁ : F2Poly, x₁ ∈ monicShell m ∧ M ∣ x₁ ^ 2 + Y) := by
  rcases Finset.mem_image.mp hM with ⟨rM, hrM, hxM_eq⟩
  have hrM_deriv : Polynomial.derivative M = (polyOddPart rM) ^ 2 := by
    rw [← hxM_eq, Polynomial.derivative_add]
    have hX2m : Polynomial.derivative (X ^ (2 * m) : F2Poly) = 0 := by
      have hpow : (X ^ (2 * m) : F2Poly) = (X ^ m) ^ 2 := by ring
      rw [hpow, derivative_sq_eq_zero]
    rw [hX2m, zero_add, (lemma_2_3_i_deriv_zero_iff_sq rM).1]
  have hforward : ∀ x₁ ∈ monicShell m, M ∣ x₁ ^ 2 + Y →
      Polynomial.derivative Y = Polynomial.derivative M ∧
      x₁ = X ^ m + (polyEvenPart rM + polyEvenPart Y) := by
    intro x₁ hx₁ hdvd
    rcases Finset.mem_image.mp hx₁ with ⟨z₁, hz₁, rfl⟩
    have hdiff_eq : (X ^ m + z₁) ^ 2 + M =
        (polyEvenPart rM + z₁) ^ 2 + X * (polyOddPart rM) ^ 2 := by
      rw [← hxM_eq, poly_add_sq, poly_add_sq]
      nth_rw 1 [← polyEvenOdd_decomp rM]
      have hX2 : (X ^ m : F2Poly) ^ 2 = X ^ (2 * m) := by ring
      rw [hX2]
      have hcalc : (X ^ (2 * m) + z₁ ^ 2) +
          (X ^ (2 * m) + (polyEvenPart rM ^ 2 + X * polyOddPart rM ^ 2)) =
          (X ^ (2 * m) + X ^ (2 * m)) +
            (polyEvenPart rM ^ 2 + z₁ ^ 2 + X * polyOddPart rM ^ 2) := by
        ring
      rw [hcalc, poly_add_self, zero_add]
    have hsum_mem : ((X ^ m + z₁) ^ 2 + M) + Y ∈ polySpace (2 * m) := by
      rw [hdiff_eq]
      have hev : polyEvenPart rM + z₁ ∈ polySpace m := by
        rw [mem_polySpace_iff]
        exact lt_of_le_of_lt (degree_add_le _ _)
          (max_lt (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hrM))
            (mem_polySpace_iff.mp hz₁))
      have hod : polyOddPart rM ∈ polySpace m := polyOddPart_mem_polySpace hrM
      have h1 : (polyEvenPart rM + z₁) ^ 2 ∈ polySpace (2 * m) := by
        rw [mem_polySpace_iff]
        by_cases h0 : polyEvenPart rM + z₁ = 0
        · rw [h0, zero_pow (by decide : 2 ≠ 0), degree_zero]
          exact WithBot.bot_lt_coe (2 * m)
        · have hlt := natDegree_lt_of_mem_polySpace hm hev
          rw [degree_eq_natDegree (pow_ne_zero 2 h0), sq, natDegree_mul h0 h0]
          exact_mod_cast (by omega : _ < 2 * m)
      have h2 : X * (polyOddPart rM) ^ 2 ∈ polySpace (2 * m) := by
        rw [mem_polySpace_iff]
        by_cases h0 : polyOddPart rM = 0
        · rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, degree_zero]
          exact WithBot.bot_lt_coe (2 * m)
        · have hlt := natDegree_lt_of_mem_polySpace hm hod
          have hne : X * polyOddPart rM ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero 2 h0)
          rw [degree_eq_natDegree hne, natDegree_mul X_ne_zero (pow_ne_zero 2 h0),
            natDegree_X, sq, natDegree_mul h0 h0]
          exact_mod_cast (by omega : _ < 2 * m)
      rw [mem_polySpace_iff]
      exact lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt (degree_add_le _ _)
          (max_lt (mem_polySpace_iff.mp h1) (mem_polySpace_iff.mp h2)))
          (mem_polySpace_iff.mp hY))
    have hdvd2 : M ∣ ((X ^ m + z₁) ^ 2 + M) + Y := by
      have heq2 : ((X ^ m + z₁) ^ 2 + M) + Y = ((X ^ m + z₁) ^ 2 + Y) + M := by ring
      rw [heq2]; exact dvd_add hdvd (dvd_refl M)
    have hzero : ((X ^ m + z₁) ^ 2 + M) + Y = 0 := by
      by_contra hnz
      have hle := Polynomial.natDegree_le_of_dvd hdvd2 hnz
      have hlt := natDegree_lt_of_mem_polySpace (by omega) hsum_mem
      have hMdeg := (mem_monicShell_iff.mp hM).2
      omega
    have heqY : (polyEvenPart rM + z₁) ^ 2 + X * (polyOddPart rM) ^ 2 = Y := by
      rw [← hdiff_eq]
      exact (poly_add_eq_zero_iff _ _).mp hzero
    rw [← polyEvenOdd_decomp Y] at heqY
    obtain ⟨hev_eq, hod_eq⟩ := polyEvenOdd_unique heqY
    refine ⟨?_, ?_⟩
    · rw [(lemma_2_3_i_deriv_zero_iff_sq Y).1, hrM_deriv, hod_eq]
    · have hz_eq : z₁ = polyEvenPart rM + polyEvenPart Y := by
        calc z₁ = polyEvenPart rM + (polyEvenPart rM + z₁) := (poly_add_cancel_left _ _).symm
          _ = polyEvenPart rM + polyEvenPart Y := by rw [hev_eq]
      rw [hz_eq]
  have hexists : Polynomial.derivative Y = Polynomial.derivative M →
      let x₁ := X ^ m + (polyEvenPart rM + polyEvenPart Y)
      x₁ ∈ monicShell m ∧ M ∣ x₁ ^ 2 + Y := by
    intro hderiv
    let z₁ := polyEvenPart rM + polyEvenPart Y
    have hz₁_mem : z₁ ∈ polySpace m := by
      rw [mem_polySpace_iff]
      exact lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hrM))
          (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hY)))
    have hx₁_mem : X ^ m + z₁ ∈ monicShell m :=
      Finset.mem_image.mpr ⟨z₁, hz₁_mem, rfl⟩
    refine ⟨hx₁_mem, ⟨1, ?_⟩⟩
    rw [mul_one, ← hxM_eq]
    have hod_sq : (polyOddPart Y) ^ 2 = (polyOddPart rM) ^ 2 := by
      rw [← (lemma_2_3_i_deriv_zero_iff_sq Y).1, hderiv, hrM_deriv]
    calc (X ^ m + z₁) ^ 2 + Y
        = (X ^ m) ^ 2 + (polyEvenPart rM ^ 2 + polyEvenPart Y ^ 2) +
            (polyEvenPart Y ^ 2 + X * polyOddPart Y ^ 2) := by
              dsimp [z₁]; rw [poly_add_sq, poly_add_sq, polyEvenOdd_decomp Y]
      _ = X ^ (2 * m) + (polyEvenPart rM ^ 2 + X * polyOddPart rM ^ 2) +
            (polyEvenPart Y ^ 2 + polyEvenPart Y ^ 2) := by
              rw [hod_sq]; ring
      _ = X ^ (2 * m) + rM := by
            rw [polyEvenOdd_decomp rM, poly_add_self, add_zero]
  refine ⟨⟨fun ⟨x₁, hx₁, hdvd⟩ => (hforward x₁ hx₁ hdvd).1,
    fun hderiv => ⟨_, (hexists hderiv).1, (hexists hderiv).2⟩⟩, ?_⟩
  intro hderiv
  refine ⟨X ^ m + (polyEvenPart rM + polyEvenPart Y), hexists hderiv, ?_⟩
  rintro x₁ ⟨hx₁, hdvd⟩
  exact (hforward x₁ hx₁ hdvd).2

/-- The `2 × 2` Cartier minor `M₂(u, δ) := δ₁ u₀ + δ₀ u₁` (Equation (1.5)). -/
noncomputable def cartierMinor2 (u d : F2Poly) : F2Poly :=
  polyOddPart d * polyEvenPart u + polyEvenPart d * polyOddPart u

/-- The `2 × 2` Cartier minor `M₀(u, δ) := δ₁ u + u₁ δ` (Equation (1.5)). -/
noncomputable def cartierMinor0 (u d : F2Poly) : F2Poly :=
  polyOddPart d * u + polyOddPart u * d

/-- The `2 × 2` Cartier minor `M₁(u, δ) := δ₀ u + u₀ δ` (Equation (1.5)). -/
noncomputable def cartierMinor1 (u d : F2Poly) : F2Poly :=
  polyEvenPart d * u + polyEvenPart u * d

/-- The alternating `3 × 3` Cartier determinant
`D(u, δ, h) := M₂(u, δ) h + M₀(u, δ) h₀ + M₁(u, δ) h₁` (Equation (1.6)). -/
noncomputable def cartierDet3 (u d h : F2Poly) : F2Poly :=
  cartierMinor2 u d * h + cartierMinor0 u d * polyEvenPart h +
    cartierMinor1 u d * polyOddPart h

/-- Equality of `cartierDet3 u δ h` with the `3 × 3` matrix determinant of Equation (1.6). -/
theorem cartierDet3_eq_matrix_det (u d h : F2Poly) :
    Matrix.det ![![u, d, h],
      ![polyEvenPart u, polyEvenPart d, polyEvenPart h],
      ![polyOddPart u, polyOddPart d, polyOddPart h]] = cartierDet3 u d h := by
  let A : Matrix (Fin 3) (Fin 3) F2Poly :=
    ![![u, d, h],
      ![polyEvenPart u, polyEvenPart d, polyEvenPart h],
      ![polyOddPart u, polyOddPart d, polyOddPart h]]
  change A.det = cartierDet3 u d h
  rw [Matrix.det_fin_three]
  simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, poly_sub_eq_add]
  unfold cartierDet3 cartierMinor2 cartierMinor0 cartierMinor1
  ring

/-- **Lemma 2.3(iii), Equation (2.6) (`eq:M2-equivariance`):**
`M₂(c u, c δ) = c M₂(u, δ)` for all `c, u, δ ∈ 𝔽₂[T]`. -/
theorem cartierMinor2_mul_left (c u d : F2Poly) :
    cartierMinor2 (c * u) (c * d) = c * cartierMinor2 u d := by
  unfold cartierMinor2
  rw [(polyEvenOdd_mul c u).1, (polyEvenOdd_mul c u).2,
    (polyEvenOdd_mul c d).1, (polyEvenOdd_mul c d).2]
  have hcalc : (polyEvenPart c * polyOddPart d + polyOddPart c * polyEvenPart d) *
      (polyEvenPart c * polyEvenPart u + X * polyOddPart c * polyOddPart u) +
      (polyEvenPart c * polyEvenPart d + X * polyOddPart c * polyOddPart d) *
      (polyEvenPart c * polyOddPart u + polyOddPart c * polyEvenPart u) =
      (polyEvenPart c ^ 2 + X * polyOddPart c ^ 2) *
        (polyOddPart d * polyEvenPart u + polyEvenPart d * polyOddPart u) +
      (polyEvenPart c * polyOddPart c) *
        ((polyEvenPart d * polyEvenPart u + polyEvenPart d * polyEvenPart u) +
         X * (polyOddPart d * polyOddPart u + polyOddPart d * polyOddPart u)) := by ring
  rw [hcalc, polyEvenOdd_decomp c, poly_add_self, poly_add_self]
  simp

/-- **Lemma 2.3(iii), Equation (2.7) (`eq:D2-wronskian`):**
`D(u, δ, h)^2 = δ' R(u, δ, h) + δ R(u, δ, h)' = (u δ h (u + δ + h))'`. -/
theorem lemma_2_3_iii_cartier_wronskian (u d h : F2Poly) :
    let R := u * h * (u + d + h)
    (cartierDet3 u d h) ^ 2 =
      Polynomial.derivative d * R + d * Polynomial.derivative R ∧
    (cartierDet3 u d h) ^ 2 = Polynomial.derivative (u * d * h * (u + d + h)) := by
  intro R
  have hdR_deriv : Polynomial.derivative (u * d * h * (u + d + h)) =
      Polynomial.derivative d * R + d * Polynomial.derivative R := by
    have hprod : u * d * h * (u + d + h) = d * R := by dsimp [R]; ring
    rw [hprod, Polynomial.derivative_mul, mul_comm d (Polynomial.derivative R), add_comm]
  have hmain : (cartierDet3 u d h) ^ 2 =
      Polynomial.derivative d * R + d * Polynomial.derivative R := by
    have hR_eq : R = u * h ^ 2 + u ^ 2 * h + u * d * h := by
      dsimp [R]; ring
    have hR_deriv : Polynomial.derivative R =
        Polynomial.derivative u * h ^ 2 + u ^ 2 * Polynomial.derivative h +
          Polynomial.derivative u * d * h + u * Polynomial.derivative d * h +
          u * d * Polynomial.derivative h := by
      rw [hR_eq, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, Polynomial.derivative_mul,
        derivative_sq_eq_zero h, derivative_sq_eq_zero u]
      ring
    have hw_group : Polynomial.derivative d * R + d * Polynomial.derivative R =
        (Polynomial.derivative d * u + d * Polynomial.derivative u) * h ^ 2 +
        (Polynomial.derivative d * u ^ 2 + Polynomial.derivative u * d ^ 2) * h +
        d * u * (u + d) * Polynomial.derivative h := by
      rw [hR_deriv, hR_eq]
      have hc : Polynomial.derivative d * (u * h ^ 2 + u ^ 2 * h + u * d * h) +
          d * (Polynomial.derivative u * h ^ 2 + u ^ 2 * Polynomial.derivative h +
            Polynomial.derivative u * d * h + u * Polynomial.derivative d * h +
            u * d * Polynomial.derivative h) =
          (Polynomial.derivative d * u + d * Polynomial.derivative u) * h ^ 2 +
          (Polynomial.derivative d * u ^ 2 + Polynomial.derivative u * d ^ 2) * h +
          d * u * (u + d) * Polynomial.derivative h +
          (Polynomial.derivative d * u * d * h + Polynomial.derivative d * u * d * h) := by ring
      rw [hc, poly_add_self, add_zero]
    have hm2_sq : Polynomial.derivative d * u + d * Polynomial.derivative u =
        (cartierMinor2 u d) ^ 2 := by
      rw [(lemma_2_3_i_deriv_zero_iff_sq d).1, (lemma_2_3_i_deriv_zero_iff_sq u).1]
      calc polyOddPart d ^ 2 * u + d * polyOddPart u ^ 2
          = polyOddPart d ^ 2 * (polyEvenPart u ^ 2 + X * polyOddPart u ^ 2) +
              (polyEvenPart d ^ 2 + X * polyOddPart d ^ 2) * polyOddPart u ^ 2 := by
                nth_rw 1 [← polyEvenOdd_decomp u]; nth_rw 2 [← polyEvenOdd_decomp d]
        _ = (polyOddPart d * polyEvenPart u) ^ 2 + (polyEvenPart d * polyOddPart u) ^ 2 +
              (X * polyOddPart d ^ 2 * polyOddPart u ^ 2 +
                X * polyOddPart d ^ 2 * polyOddPart u ^ 2) := by ring
        _ = (cartierMinor2 u d) ^ 2 := by
              rw [poly_add_self, add_zero]
              unfold cartierMinor2
              rw [poly_add_sq]
    have hm0_sq : Polynomial.derivative d * u ^ 2 + Polynomial.derivative u * d ^ 2 =
        (cartierMinor0 u d) ^ 2 := by
      rw [(lemma_2_3_i_deriv_zero_iff_sq d).1, (lemma_2_3_i_deriv_zero_iff_sq u).1]
      unfold cartierMinor0
      rw [poly_add_sq]
      ring
    have hm1_sq : X * (cartierMinor0 u d) ^ 2 + d * u * (u + d) =
        (cartierMinor1 u d) ^ 2 := by
      unfold cartierMinor0 cartierMinor1
      rw [poly_add_sq, poly_add_sq, mul_pow, mul_pow, mul_pow, mul_pow]
      have hu0 : polyEvenPart u ^ 2 = u + X * polyOddPart u ^ 2 := by
        calc polyEvenPart u ^ 2
            = (polyEvenPart u ^ 2 + X * polyOddPart u ^ 2) + X * polyOddPart u ^ 2 :=
                (poly_add_cancel_right _ _).symm
          _ = u + X * polyOddPart u ^ 2 := by rw [polyEvenOdd_decomp u]
      have hd0 : polyEvenPart d ^ 2 = d + X * polyOddPart d ^ 2 := by
        calc polyEvenPart d ^ 2
            = (polyEvenPart d ^ 2 + X * polyOddPart d ^ 2) + X * polyOddPart d ^ 2 :=
                (poly_add_cancel_right _ _).symm
          _ = d + X * polyOddPart d ^ 2 := by rw [polyEvenOdd_decomp d]
      rw [hu0, hd0]
      have hc : (d + X * polyOddPart d ^ 2) * u ^ 2 + (u + X * polyOddPart u ^ 2) * d ^ 2 =
          X * (polyOddPart d ^ 2 * u ^ 2 + polyOddPart u ^ 2 * d ^ 2) + d * u * (u + d) := by
        ring
      exact hc.symm
    rw [hw_group, hm2_sq, hm0_sq, (lemma_2_3_i_deriv_zero_iff_sq h).1]
    have h_mid : (cartierMinor0 u d) ^ 2 * h =
        (cartierMinor0 u d) ^ 2 * (polyEvenPart h ^ 2 + X * polyOddPart h ^ 2) := by
      nth_rw 1 [← polyEvenOdd_decomp h]
    rw [h_mid]
    have hcomb : (cartierMinor2 u d) ^ 2 * h ^ 2 +
        (cartierMinor0 u d) ^ 2 * (polyEvenPart h ^ 2 + X * polyOddPart h ^ 2) +
        d * u * (u + d) * polyOddPart h ^ 2 =
        (cartierMinor2 u d) ^ 2 * h ^ 2 +
        (cartierMinor0 u d) ^ 2 * polyEvenPart h ^ 2 +
        (X * (cartierMinor0 u d) ^ 2 + d * u * (u + d)) * polyOddPart h ^ 2 := by ring
    rw [hcomb, hm1_sq]
    unfold cartierDet3
    rw [poly_add_sq, poly_add_sq]
    ring
  exact ⟨hmain, hmain.trans hdR_deriv.symm⟩

private theorem natDegree_polyEvenPart_le {m' : ℕ} {f : F2Poly}
    (hm' : 1 ≤ m') (hf : f ∈ polySpace m') :
    (polyEvenPart f).natDegree ≤ (m' - 1) / 2 := by
  by_cases hz : polyEvenPart f = 0
  · simp [hz]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_polyEvenPart]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm' hf) (by omega))

private theorem natDegree_polyOddPart_le {m' : ℕ} {f : F2Poly}
    (hm' : 2 ≤ m') (hf : f ∈ polySpace m') :
    (polyOddPart f).natDegree ≤ (m' - 2) / 2 := by
  by_cases hz : polyOddPart f = 0
  · simp [hz]
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coeff_polyOddPart]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace (by omega) hf) (by omega))

/-- Degree bound `deg D(u, δ, h) ≤ 2 m' - 3` for `u, δ, h ∈ 𝒫_{< m'}` (`m' ≥ 2`). -/
theorem cartierDet3_natDegree_le {m' : ℕ} {u d h : F2Poly}
    (hm' : 2 ≤ m') (hu : u ∈ polySpace m') (hd : d ∈ polySpace m') (hh : h ∈ polySpace m') :
    (cartierDet3 u d h).natDegree ≤ 2 * m' - 3 := by
  have hu_lt : u.natDegree ≤ m' - 1 := by
    have := natDegree_lt_of_mem_polySpace (by omega) hu; omega
  have hd_lt : d.natDegree ≤ m' - 1 := by
    have := natDegree_lt_of_mem_polySpace (by omega) hd; omega
  have hh_lt : h.natDegree ≤ m' - 1 := by
    have := natDegree_lt_of_mem_polySpace (by omega) hh; omega
  have hu0 := natDegree_polyEvenPart_le (by omega) hu
  have hd0 := natDegree_polyEvenPart_le (by omega) hd
  have hh0 := natDegree_polyEvenPart_le (by omega) hh
  have hu1 := natDegree_polyOddPart_le hm' hu
  have hd1 := natDegree_polyOddPart_le hm' hd
  have hh1 := natDegree_polyOddPart_le hm' hh
  have hM2 : (cartierMinor2 u d * h).natDegree ≤ 2 * m' - 3 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hm2 : (cartierMinor2 u d).natDegree ≤ (m' - 1) / 2 + (m' - 2) / 2 := by
      unfold cartierMinor2
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
    omega
  have hM0 : (cartierMinor0 u d * polyEvenPart h).natDegree ≤ 2 * m' - 3 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hm0 : (cartierMinor0 u d).natDegree ≤ (m' - 2) / 2 + (m' - 1) := by
      unfold cartierMinor0
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
    omega
  have hM1 : (cartierMinor1 u d * polyOddPart h).natDegree ≤ 2 * m' - 3 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hm1 : (cartierMinor1 u d).natDegree ≤ (m' - 1) / 2 + (m' - 1) := by
      unfold cartierMinor1
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
    omega
  unfold cartierDet3
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le hM2 hM0)) hM1)

private theorem universal_quotient_id_aux {M x₁ d R k : F2Poly}
    (heqR : d * x₁ ^ 2 + R = k * M) :
    (Polynomial.derivative d * R + d * Polynomial.derivative R) +
      d * k * Polynomial.derivative M =
    (Polynomial.derivative d * k + d * Polynomial.derivative k) * M := by
  have hderiv := congrArg Polynomial.derivative heqR
  rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
    derivative_sq_eq_zero x₁, mul_zero, add_zero] at hderiv
  have hR_eq : R = d * x₁ ^ 2 + k * M := by
    calc R = d * x₁ ^ 2 + (d * x₁ ^ 2 + R) := (poly_add_cancel_left _ _).symm
      _ = d * x₁ ^ 2 + k * M := by rw [heqR]
  have hdR : Polynomial.derivative R =
      Polynomial.derivative d * x₁ ^ 2 +
        (k * Polynomial.derivative M + Polynomial.derivative k * M) := by
    calc Polynomial.derivative R
        = Polynomial.derivative d * x₁ ^ 2 +
            (Polynomial.derivative d * x₁ ^ 2 + Polynomial.derivative R) :=
              (poly_add_cancel_left _ _).symm
      _ = Polynomial.derivative d * x₁ ^ 2 +
            (k * Polynomial.derivative M + Polynomial.derivative k * M) := by rw [hderiv]; ring
  rw [hdR, hR_eq]
  have hcalc : (Polynomial.derivative d * (d * x₁ ^ 2 + k * M) +
      d * (Polynomial.derivative d * x₁ ^ 2 +
        (k * Polynomial.derivative M + Polynomial.derivative k * M))) +
      d * k * Polynomial.derivative M =
      (Polynomial.derivative d * d * x₁ ^ 2 + Polynomial.derivative d * d * x₁ ^ 2) +
      (d * k * Polynomial.derivative M + d * k * Polynomial.derivative M) +
      (Polynomial.derivative d * k + d * Polynomial.derivative k) * M := by ring
  rw [hcalc, poly_add_self, poly_add_self]
  simp

/-- **Lemma 2.3(iii), Equation (2.8) (`eq:universal-quotient-id`):**
If `δ x₁^2 + u h (u + δ + h) = k M` in `𝔽₂[T]`, then
`D(u, δ, h)^2 + δ k M' = (δ' k + δ k') M`. -/
theorem lemma_2_3_iii_universal_quotient_id {M x₁ u d h k : F2Poly}
    (heq : d * x₁ ^ 2 + u * h * (u + d + h) = k * M) :
    (cartierDet3 u d h) ^ 2 + d * k * Polynomial.derivative M =
      (Polynomial.derivative d * k + d * Polynomial.derivative k) * M := by
  rw [(lemma_2_3_iii_cartier_wronskian u d h).1]
  exact universal_quotient_id_aux heq

end F2CriticalReciprocalEnergy
