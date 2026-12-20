module

public import F2CriticalReciprocalEnergy.DecouplingAndWronskian
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ramified Prime-Square Moduli: Cartier Determinant Bijection and Explicit `7/3` Bound

This module formalizes Section 3 (**Lemma 3.1** and **Theorem 1.1**, `thm:ramified-square`) of
`paper_f2_critical_reciprocal_energy.tex`:

* Finite `𝔽₂`-linear kernel counting lemma (`finset_f2_hom_card_le`) providing exact
  rank–nullity cardinality inequalities on finite `𝔽₂`-subspaces.
* `cartierDivisibleLocus Q₀ m'` (`𝒟_{Q₀}(m')`), `cartierDivisibleM2Zero Q₀ m'` (`𝒟_{Q₀}^{(0)}(m')`),
  `cartierSubspace Q₀ m' Λ₀ Λ₁` (`𝒲_{m'}(λ₀, λ₁)`), and its `𝔽₂`-submodule avatar
  `cartierSubmodule Q₀ m' Λ₀ Λ₁` with `(cartierSubspace ...).card = 2 ^ Module.finrank F2 ...`.
* **Lemma 3.1(i)–(ii)** (`lemma_3_1_i_offDiagonal_inj_and_bijection` and
  `lemma_3_1_ii_M2_zero_and_cramer_subspace`): off-diagonal injection into `𝒟_{Q₀}(m')`, exact
  bijection at `m' = m` (yielding **Equation (1.7)**), `|𝒟_{Q₀}^{(0)}(m')| ≤ 2 · 2^{2 m'}`, and
  unique Cramér subspace classification when `M₂ ≠ 0`.
* **Theorem 1.1(i)** (`thm_1_1_i_bijection_and_dim_bound` and `thm_1_1_i_cyclotomic_attainment`):
  even `3`-shift kernel proof of `dim_{𝔽₂} 𝒲_{m'}(λ₀, λ₁) ≤ ⌊(m' + 13) / 3⌋` (**Equation (1.8)**)
  and exact cyclotomic-orbit dimension `1 + #(⟨2⟩ \ (ℤ / (2k - 1)ℤ))` for `𝒲_{2k}(1, α^k)`.
* **Theorem 1.1(ii)** (`thm_1_1_ii_ramified_seven_thirds_bound`): explicit loss-free bound
  `E_{+, 4}^{mod Q₀^2}(S̄) ≤ 24 · 2^{(7/3) m'}` and fourth-moment Parseval bound
  (**Equation (1.9)**).
-/

@[expose] public section

open Polynomial F2ShortKloosterman F2PrimeShellKloosterman

set_option linter.longDeclaration false

namespace F2CriticalReciprocalEnergy

/-! ## Section 3.1: Finite `𝔽₂`-Additive Kernel Counting and Separability Helpers -/

/-- Rank–nullity cardinality inequality for any `𝔽₂`-additive map `Φ : α → β` on a finite set `A`
closed under `0` and `+` in an `𝔽₂`-type (`∀ x : α, x + x = 0`):
`|A| ≤ |Φ(A)| · |{z ∈ A : Φ z = 0}| ≤ |B| · |{z ∈ A : Φ z = 0}|`. -/
theorem finset_f2_hom_card_le {α β : Type*} [AddCommGroup α] [AddCommGroup β] [DecidableEq β]
    (hchar : ∀ x : α, x + x = 0)
    (A : Finset α) (B : Finset β) (Φ : α → β)
    (h0A : (0 : α) ∈ A)
    (haddA : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (hΦadd : ∀ x y : α, Φ (x + y) = Φ x + Φ y)
    (hΦB : ∀ x ∈ A, Φ x ∈ B) :
    A.card ≤ B.card * (A.filter (fun z => Φ z = 0)).card := by
  classical
  have _ := h0A
  let Ker := A.filter (fun z => Φ z = 0)
  have hΦ0 : Φ 0 = 0 := by
    have h1 : Φ 0 + Φ 0 = Φ 0 + 0 := by rw [← hΦadd 0 0, add_zero, add_zero]
    exact add_left_cancel h1
  have hfib : ∀ b ∈ A.image Φ, (A.filter (fun x => Φ x = b)).card ≤ Ker.card := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨x₀, hx₀, rfl⟩
    refine Finset.card_le_card_of_injOn (fun x => x₀ + x) ?_ ?_
    · intro x hx
      simp only [Ker, Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨haddA x₀ hx₀ x hx.1, ?_⟩
      have hx00 : Φ x₀ + Φ x₀ = 0 := by
        rw [← hΦadd x₀ x₀, hchar x₀, hΦ0]
      rw [hΦadd, hx.2, hx00]
    · intro x₁ _ x₂ _ heq
      exact add_left_cancel heq
  have hpart : A.card = ∑ b ∈ A.image Φ, (A.filter (fun x => Φ x = b)).card :=
    Finset.card_eq_sum_card_image Φ A
  calc A.card
      = ∑ b ∈ A.image Φ, (A.filter (fun x => Φ x = b)).card := hpart
    _ ≤ ∑ _b ∈ A.image Φ, Ker.card := Finset.sum_le_sum hfib
    _ = (A.image Φ).card * Ker.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ B.card * Ker.card := Nat.mul_le_mul_right _
        (Finset.card_le_card (Finset.image_subset_iff.mpr hΦB))

/-- Every irreducible polynomial `Q₀ ∈ 𝒫_m` (`m ≥ 1`) over `𝔽₂` is separable (`Q₀' ≠ 0`) and
hence coprime to `Q₀'`. -/
theorem irreducible_derivative_coprime {m : ℕ} {Q₀ : F2Poly}
    (hm : 1 ≤ m) (hQ : Q₀ ∈ primeShell m) :
    Polynomial.derivative Q₀ ≠ 0 ∧ IsCoprime (Polynomial.derivative Q₀) Q₀ := by
  obtain ⟨_, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  have hd_ne : Polynomial.derivative Q₀ ≠ 0 := by
    intro hz
    rcases (lemma_2_3_i_deriv_zero_iff_sq Q₀).2.mp hz with ⟨G, hG⟩
    rw [sq] at hG
    rcases hQ_irr.isUnit_or_isUnit hG with hu | hu
    · have hG1 : G = 1 := (isUnit_iff_eq_one G).mp hu
      rw [hG, hG1, mul_one, natDegree_one] at hQ_deg; omega
    · have hG1 : G = 1 := (isUnit_iff_eq_one G).mp hu
      rw [hG, hG1, mul_one, natDegree_one] at hQ_deg; omega
  refine ⟨hd_ne, ?_⟩
  have hnot_dvd : ¬ Q₀ ∣ Polynomial.derivative Q₀ := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hd_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : Q₀.natDegree ≠ 0)
    omega
  exact (hQ_irr.coprime_iff_not_dvd.mpr hnot_dvd).symm

/-- Frobenius squaring `z ↦ z^2 %ₘ Q₀` is a bijection on `𝒫_{< m}` for every `Q₀ ∈ 𝒫_m`
(`m ≥ 1`). -/
theorem frobenius_mod_prime_surjective {m : ℕ} {Q₀ : F2Poly}
    (hm : 1 ≤ m) (hQ : Q₀ ∈ primeShell m) (t : F2Poly) (ht : t ∈ polySpace m) :
    ∃ z ∈ polySpace m, (z ^ 2) %ₘ Q₀ = t := by
  classical
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  have hQ1 : 1 ≤ Q₀.natDegree := by omega
  let sqMap : F2Poly → F2Poly := fun z => (z ^ 2) %ₘ Q₀
  have hmaps : ∀ z ∈ polySpace m, sqMap z ∈ polySpace m := by
    intro z _
    exact hQ_deg ▸ modByMonic_mem_polySpace hQ1 (z ^ 2)
  have hinj : ∀ z₁ ∈ polySpace m, ∀ z₂ ∈ polySpace m, sqMap z₁ = sqMap z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hdvd_sq : Q₀ ∣ (z₁ + z₂) ^ 2 := by
      rw [poly_add_sq, dvd_iff_modByMonic_eq_zero hQ_mon.ne_zero,
        add_modByMonic_eq hQ_mon.ne_zero]
      dsimp only [sqMap] at heq
      rw [heq, poly_add_self]
    have hdvd : Q₀ ∣ z₁ + z₂ := hQ_irr.prime.dvd_of_dvd_pow hdvd_sq
    by_contra hne
    have hnz : z₁ + z₂ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff z₁ z₂).mp hz)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hsum_mem : z₁ + z₂ ∈ polySpace m := add_mem_polySpace hz₁ hz₂
    have hlt := natDegree_lt_of_mem_polySpace hm hsum_mem
    omega
  have himg_sub : (polySpace m).image sqMap ⊆ polySpace m :=
    Finset.image_subset_iff.mpr hmaps
  have himg_card : ((polySpace m).image sqMap).card = (polySpace m).card :=
    Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h => hinj z₁ hz₁ z₂ hz₂ h
  have himg_eq : (polySpace m).image sqMap = polySpace m :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card])
  rw [← himg_eq, Finset.mem_image] at ht
  exact ht

/-! ## Section 3.2: Cartier Subspaces `𝒲_{m'}(λ₀, λ₁)` and Determinant Loci on `Q₀^2` -/

open Classical in
/-- The `Q₀`-divisible linearly independent Cartier determinant locus `𝒟_{Q₀}(m')`
(Section 3.1, Lemma 3.1(i)). -/
noncomputable def cartierDivisibleLocus (Q₀ : F2Poly) (m' : ℕ) :
    Finset (F2Poly × F2Poly × F2Poly) :=
  (polySpace m' ×ˢ (polySpace m' ×ˢ polySpace m')).filter
    (fun t => F2LinIndep3 t.1 t.2.1 t.2.2 ∧ Q₀ ∣ cartierDet3 t.1 t.2.1 t.2.2)

open Classical in
/-- The degenerate `M₂(u, δ) = 0` subset `𝒟_{Q₀}^{(0)}(m')` of `𝒟_{Q₀}(m')`. -/
noncomputable def cartierDivisibleM2Zero (Q₀ : F2Poly) (m' : ℕ) :
    Finset (F2Poly × F2Poly × F2Poly) :=
  (cartierDivisibleLocus Q₀ m').filter (fun t => cartierMinor2 t.1 t.2.1 = 0)

open Classical in
/-- The `𝔽₂`-linear Cartier subspace `𝒲_{m'}(λ₀, λ₁)` (Equation (1.7a), `eq:def-W-subspace`),
parameterized by canonical representatives `(Λ₀, Λ₁) ∈ (𝒫_{< m})^2` of `(λ₀, λ₁) ∈ (𝔽_{2^m})^2`. -/
noncomputable def cartierSubspace (Q₀ : F2Poly) (m' : ℕ) (Λ₀ Λ₁ : F2Poly) : Finset F2Poly :=
  (polySpace m').filter
    (fun f => Q₀ ∣ f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f)

open Classical in
theorem mem_cartierSubspace_iff {Q₀ : F2Poly} {m' : ℕ} {Λ₀ Λ₁ f : F2Poly} :
    f ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ ↔
      f ∈ polySpace m' ∧ Q₀ ∣ f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f := by
  simp [cartierSubspace]

open Classical in
theorem zero_mem_cartierSubspace (Q₀ : F2Poly) (m' : ℕ) (Λ₀ Λ₁ : F2Poly) :
    (0 : F2Poly) ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ := by
  rw [mem_cartierSubspace_iff]
  refine ⟨zero_mem_polySpace m', ?_⟩
  have he0 : polyEvenPart 0 = 0 := by ext k; simp
  have ho0 : polyOddPart 0 = 0 := by ext k; simp
  simp [he0, ho0]

open Classical in
theorem add_mem_cartierSubspace {Q₀ : F2Poly} {m' : ℕ} {Λ₀ Λ₁ f g : F2Poly}
    (hf : f ∈ cartierSubspace Q₀ m' Λ₀ Λ₁) (hg : g ∈ cartierSubspace Q₀ m' Λ₀ Λ₁) :
    f + g ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ := by
  rw [mem_cartierSubspace_iff] at hf hg ⊢
  refine ⟨add_mem_polySpace hf.1 hg.1, ?_⟩
  rw [polyEvenPart_add, polyOddPart_add]
  have hlin : (f + g) + Λ₀ * (polyEvenPart f + polyEvenPart g) +
      Λ₁ * (polyOddPart f + polyOddPart g) =
      (f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) +
      (g + Λ₀ * polyEvenPart g + Λ₁ * polyOddPart g) := by ring
  rw [hlin]
  exact dvd_add hf.2 hg.2

open Classical in
/-- The `𝔽₂`-submodule avatar of `𝒲_{m'}(λ₀, λ₁)` inside `𝔽₂[T]`, enabling direct
`Module.finrank F2` statements. -/
noncomputable def cartierSubmodule (Q₀ : F2Poly) (m' : ℕ) (Λ₀ Λ₁ : F2Poly) :
    Submodule F2 F2Poly where
  carrier := {f : F2Poly | f ∈ cartierSubspace Q₀ m' Λ₀ Λ₁}
  add_mem' := add_mem_cartierSubspace
  zero_mem' := zero_mem_cartierSubspace Q₀ m' Λ₀ Λ₁
  smul_mem' := by
    intro c f hf
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simpa using zero_mem_cartierSubspace Q₀ m' Λ₀ Λ₁
    · simpa using hf

open Classical in
/-- Exact identity `|𝒲_{m'}(λ₀, λ₁)| = 2 ^ dim_{𝔽₂} 𝒲_{m'}(λ₀, λ₁)`. -/
theorem card_cartierSubspace_eq_two_pow_finrank (Q₀ : F2Poly) (m' : ℕ) (Λ₀ Λ₁ : F2Poly) :
    (cartierSubspace Q₀ m' Λ₀ Λ₁).card =
      2 ^ Module.finrank F2 (cartierSubmodule Q₀ m' Λ₀ Λ₁) := by
  let W := cartierSubspace Q₀ m' Λ₀ Λ₁
  let V := cartierSubmodule Q₀ m' Λ₀ Λ₁
  let e : V ≃ {f // f ∈ W} := Equiv.refl _
  let instFT : Fintype V := Fintype.ofEquiv {f // f ∈ W} e.symm
  have hcardV : @Fintype.card V instFT = W.card := by
    rw [@Fintype.card_congr V {f // f ∈ W} instFT _ e, Fintype.card_coe]
  have hpow := @Module.card_eq_pow_finrank F2 V _ _ _ _ instFT
  have hcardF2 : Fintype.card F2 = 2 := ZMod.card 2
  rw [← hcardV, hpow, hcardF2]

/-! ## Section 3.3: Lemma 3.1 — Cartier Determinant Bijection and `M₂ = 0` Bound on `Q₀^2` -/

open Classical in
theorem card_coprimeMonicShell_prime_sq {m : ℕ} {Q₀ : F2Poly} (hQ : Q₀ ∈ primeShell m) :
    (coprimeMonicShell m (Q₀ ^ 2)).card = 2 ^ m - 1 ∧
    coprimeMonicShell m (Q₀ ^ 2) = (monicShell m).erase Q₀ := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  have hQ_sh : Q₀ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hQ_mon, hQ_deg⟩
  have heq : coprimeMonicShell m (Q₀ ^ 2) = (monicShell m).erase Q₀ := by
    ext x
    rw [mem_coprimeMonicShell_iff, Finset.mem_erase]
    constructor
    · rintro ⟨hx_sh, hx_cop⟩
      refine ⟨?_, hx_sh⟩
      intro hxeq
      rw [hxeq] at hx_cop
      rcases hx_cop with ⟨a, b, hab⟩
      have hdvd1 : Q₀ ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_left Q₀ a) ⟨Q₀ * b, by ring⟩
      exact hQ_irr.not_isUnit (isUnit_of_dvd_one hdvd1)
    · rintro ⟨hne, hx_sh⟩
      refine ⟨hx_sh, ?_⟩
      have hnot_dvd : ¬ Q₀ ∣ x := by
        rintro ⟨c, rfl⟩
        obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx_sh
        have hc0 : c ≠ 0 := right_ne_zero_of_mul hx_mon.ne_zero
        rw [natDegree_mul hQ_mon.ne_zero hc0, hQ_deg] at hx_deg
        have hc_deg : c.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg] at hc0 hne
        rcases f2_eq_zero_or_one (c.coeff 0) with h0 | h1
        · simp [h0] at hc0
        · simp [h1] at hne
      exact ((hQ_irr.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_right
  rw [heq, Finset.card_erase_of_mem hQ_sh, card_monicShell]
  exact ⟨rfl, rfl⟩

open Classical in
/-- **Lemma 3.1(i) (`lem:Q0-bijection-M2`):**
For `Q₀ ∈ 𝒫_m` (`m ≥ 2`) and `1 ≤ m' ≤ m`, the shift map `(x₁, x₂, y₁, y₂) ↦ (u, δ, h)` injects
off-diagonal collisions in `S^4` (`S ⊆ ℳ_{m'}'`) modulo `Q₀^2` into `𝒟_{Q₀}(m')`, and at
`m' = m`, `S = ℳ_m'`, it is a bijection onto `𝒟_{Q₀}(m)`, yielding **Equation (1.7)**. -/
theorem lemma_3_1_i_offDiagonal_inj_and_bijection {m m' : ℕ} {Q₀ : F2Poly}
    (hm : 2 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m) (hQ : Q₀ ∈ primeShell m) :
    (∀ S : Finset F2Poly, S ⊆ coprimeMonicShell m' (Q₀ ^ 2) →
      (((Fintype.piFinset (fun _ : Fin 4 => S)).filter
          (fun z => Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z i) (Q₀ ^ 2))).filter
        (fun z => ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3))).card ≤
        (cartierDivisibleLocus Q₀ m').card) ∧
    modReciprocalEnergy (Q₀ ^ 2) (coprimeMonicShell m (Q₀ ^ 2)) 4 =
      (3 * 2 ^ (2 * m) - 8 * 2 ^ m + 5) + (cartierDivisibleLocus Q₀ m).card := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  have hM_sh : Q₀ ^ 2 ∈ monicShell (2 * m) := by
    rw [mem_monicShell_iff]
    exact ⟨hQ_mon.pow 2, by rw [sq, natDegree_mul hQ_mon.ne_zero hQ_mon.ne_zero, hQ_deg]; omega⟩
  have hM_min : HasMinPrimeFactorDeg m (Q₀ ^ 2) := hasMinPrimeFactorDeg_prime_sq hQ
  let shiftMap : (Fin 4 → F2Poly) → F2Poly × F2Poly × F2Poly :=
    fun z => (z 0 + z 1, z 0 + z 1 + z 2 + z 3, z 0 + z 2)
  have hmaps_gen : ∀ {n' : ℕ} (hn1 : 1 ≤ n') (hnm : n' ≤ m)
      (z : Fin 4 → F2Poly),
      (∀ i, z i ∈ coprimeMonicShell n' (Q₀ ^ 2)) →
      Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z i) (Q₀ ^ 2) →
      ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3) →
      shiftMap z ∈ cartierDivisibleLocus Q₀ n' := by
    intro n' hn1 hnm z hzS hcoll hnot
    have hcoll4 : Q₀ ^ 2 ∣
        modInv (z 0) (Q₀ ^ 2) + modInv (z 1) (Q₀ ^ 2) +
        modInv (z 2) (Q₀ ^ 2) + modInv (z 3) (Q₀ ^ 2) := by
      simpa only [Fin.sum_univ_four] using hcoll
    obtain ⟨hdec, hiff⟩ := lemma_2_2_ii_decoupled_congr_and_offDiagonal hm hn1 hnm
      hM_sh hM_min (hzS 0) (hzS 1) (hzS 2) (hzS 3) hcoll4
    have hlin : F2LinIndep3 (z 0 + z 1) (z 0 + z 1 + z 2 + z 3) (z 0 + z 2) := hiff.mp hnot
    obtain ⟨hu_m, hd_m, hh_m, _⟩ := lemma_2_2_i_decoupled_ring_identity
      (mem_coprimeMonicShell_iff.mp (hzS 0)).1 (mem_coprimeMonicShell_iff.mp (hzS 1)).1
      (mem_coprimeMonicShell_iff.mp (hzS 2)).1 (mem_coprimeMonicShell_iff.mp (hzS 3)).1
    rcases hdec with ⟨k, hk⟩
    rw [mul_comm (Q₀ ^ 2) k] at hk
    have hquot := lemma_2_3_iii_universal_quotient_id hk
    rw [derivative_sq_eq_zero Q₀, mul_zero, add_zero] at hquot
    have hdvd_sq : Q₀ ^ 2 ∣
        (cartierDet3 (z 0 + z 1) (z 0 + z 1 + z 2 + z 3) (z 0 + z 2)) ^ 2 :=
      ⟨Polynomial.derivative (z 0 + z 1 + z 2 + z 3) * k +
        (z 0 + z 1 + z 2 + z 3) * Polynomial.derivative k, by rw [hquot, mul_comm]⟩
    have hdvd_D : Q₀ ∣ cartierDet3 (z 0 + z 1) (z 0 + z 1 + z 2 + z 3) (z 0 + z 2) := by
      have hQ_dvd_D2 : Q₀ ∣ (cartierDet3 (z 0 + z 1) (z 0 + z 1 + z 2 + z 3) (z 0 + z 2)) ^ 2 :=
        dvd_trans ⟨Q₀, by ring⟩ hdvd_sq
      exact hQ_irr.prime.dvd_of_dvd_pow hQ_dvd_D2
    simp only [cartierDivisibleLocus, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hu_m, hd_m, hh_m⟩, hlin, hdvd_D⟩
  have hinj_gen : ∀ {n' : ℕ} (hn1 : 1 ≤ n') (hnm : n' ≤ m)
      (z₁ z₂ : Fin 4 → F2Poly),
      (∀ i, z₁ i ∈ coprimeMonicShell n' (Q₀ ^ 2)) →
      (∀ i, z₂ i ∈ coprimeMonicShell n' (Q₀ ^ 2)) →
      Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z₁ i) (Q₀ ^ 2) →
      Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z₂ i) (Q₀ ^ 2) →
      ¬ IsDiagonal4 (z₁ 0) (z₁ 1) (z₁ 2) (z₁ 3) →
      shiftMap z₁ = shiftMap z₂ → z₁ = z₂ := by
    intro n' hn1 hnm z₁ z₂ hz₁ hz₂ hc₁ hc₂ hnot₁ heq
    have hc₁' : Q₀ ^ 2 ∣
        modInv (z₁ 0) (Q₀ ^ 2) + modInv (z₁ 1) (Q₀ ^ 2) +
        modInv (z₁ 2) (Q₀ ^ 2) + modInv (z₁ 3) (Q₀ ^ 2) := by
      simpa only [Fin.sum_univ_four] using hc₁
    have hc₂' : Q₀ ^ 2 ∣
        modInv (z₂ 0) (Q₀ ^ 2) + modInv (z₂ 1) (Q₀ ^ 2) +
        modInv (z₂ 2) (Q₀ ^ 2) + modInv (z₂ 3) (Q₀ ^ 2) := by
      simpa only [Fin.sum_univ_four] using hc₂
    obtain ⟨hdec₁, hiff₁⟩ := lemma_2_2_ii_decoupled_congr_and_offDiagonal hm hn1 hnm
      hM_sh hM_min (hz₁ 0) (hz₁ 1) (hz₁ 2) (hz₁ 3) hc₁'
    obtain ⟨hdec₂, _⟩ := lemma_2_2_ii_decoupled_congr_and_offDiagonal hm hn1 hnm
      hM_sh hM_min (hz₂ 0) (hz₂ 1) (hz₂ 2) (hz₂ 3) hc₂'
    have hu_eq : z₁ 0 + z₁ 1 = z₂ 0 + z₂ 1 := (Prod.mk.inj heq).1
    have hd_eq : z₁ 0 + z₁ 1 + z₁ 2 + z₁ 3 = z₂ 0 + z₂ 1 + z₂ 2 + z₂ 3 :=
      (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hh_eq : z₁ 0 + z₁ 2 = z₂ 0 + z₂ 2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
    let u := z₁ 0 + z₁ 1
    let d := z₁ 0 + z₁ 1 + z₁ 2 + z₁ 3
    let h := z₁ 0 + z₁ 2
    have hdec₂' : Q₀ ^ 2 ∣ d * (z₂ 0) ^ 2 + u * h * (u + d + h) := by
      simpa only [u, d, h, hu_eq, hd_eq, hh_eq] using hdec₂
    have hdiff_dvd : Q₀ ^ 2 ∣ d * (z₁ 0 + z₂ 0) ^ 2 := by
      have hsum := dvd_add hdec₁ hdec₂'
      have halg : (d * (z₁ 0) ^ 2 + u * h * (u + d + h)) +
          (d * (z₂ 0) ^ 2 + u * h * (u + d + h)) =
          d * ((z₁ 0) ^ 2 + (z₂ 0) ^ 2) +
          (u * h * (u + d + h) + u * h * (u + d + h)) := by ring
      rw [halg, poly_add_self, add_zero, ← poly_add_sq] at hsum
      exact hsum
    have hd0 : d ≠ 0 := (hiff₁.mp hnot₁).2.1
    obtain ⟨_, hd_m, _, _⟩ := lemma_2_2_i_decoupled_ring_identity
      (mem_coprimeMonicShell_iff.mp (hz₁ 0)).1 (mem_coprimeMonicShell_iff.mp (hz₁ 1)).1
      (mem_coprimeMonicShell_iff.mp (hz₁ 2)).1 (mem_coprimeMonicShell_iff.mp (hz₁ 3)).1
    have hd_m_full : d ∈ polySpace m := by
      rw [mem_polySpace_iff]
      exact lt_of_lt_of_le (mem_polySpace_iff.mp hd_m) (by exact_mod_cast hnm)
    have hcop_d : IsCoprime d (Q₀ ^ 2) :=
      isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hd_m_full hd0
    have hdvd_zsq : Q₀ ^ 2 ∣ (z₁ 0 + z₂ 0) ^ 2 := hcop_d.symm.dvd_of_dvd_mul_left hdiff_dvd
    have hdvd_z : Q₀ ∣ z₁ 0 + z₂ 0 :=
      hQ_irr.prime.dvd_of_dvd_pow (dvd_trans ⟨Q₀, by ring⟩ hdvd_zsq)
    have hz0_eq : z₁ 0 = z₂ 0 := by
      by_contra hne
      have hnz : z₁ 0 + z₂ 0 ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
      have hmem := add_mem_polySpace_of_mem_monicShell
        (mem_coprimeMonicShell_iff.mp (hz₁ 0)).1 (mem_coprimeMonicShell_iff.mp (hz₂ 0)).1
      have hle := Polynomial.natDegree_le_of_dvd hdvd_z hnz
      have hlt := natDegree_lt_of_mem_polySpace hn1 hmem
      omega
    funext i; fin_cases i
    · exact hz0_eq
    · dsimp only
      calc z₁ 1 = z₁ 0 + (z₁ 0 + z₁ 1) := (poly_add_cancel_left _ _).symm
        _ = z₂ 0 + (z₂ 0 + z₂ 1) := by rw [hu_eq, hz0_eq]
        _ = z₂ 1 := poly_add_cancel_left _ _
    · dsimp only
      calc z₁ 2 = z₁ 0 + (z₁ 0 + z₁ 2) := (poly_add_cancel_left _ _).symm
        _ = z₂ 0 + (z₂ 0 + z₂ 2) := by rw [hh_eq, hz0_eq]
        _ = z₂ 2 := poly_add_cancel_left _ _
    · dsimp only
      change z₁ 3 = z₂ 3
      have hw1 : z₁ 3 = z₁ 0 + (z₁ 0 + z₁ 1) + (z₁ 0 + z₁ 1 + z₁ 2 + z₁ 3) + (z₁ 0 + z₁ 2) := by
        have hc : z₁ 0 + (z₁ 0 + z₁ 1) + (z₁ 0 + z₁ 1 + z₁ 2 + z₁ 3) + (z₁ 0 + z₁ 2) =
            (z₁ 0 + z₁ 0) + (z₁ 0 + z₁ 0) + (z₁ 1 + z₁ 1) + (z₁ 2 + z₁ 2) + z₁ 3 := by ring
        rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
      have hw2 : z₂ 3 = z₂ 0 + (z₂ 0 + z₂ 1) + (z₂ 0 + z₂ 1 + z₂ 2 + z₂ 3) + (z₂ 0 + z₂ 2) := by
        have hc : z₂ 0 + (z₂ 0 + z₂ 1) + (z₂ 0 + z₂ 1 + z₂ 2 + z₂ 3) + (z₂ 0 + z₂ 2) =
            (z₂ 0 + z₂ 0) + (z₂ 0 + z₂ 0) + (z₂ 1 + z₂ 1) + (z₂ 2 + z₂ 2) + z₂ 3 := by ring
        rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
      rw [hw1, hw2, hd_eq, hu_eq, hh_eq, hz0_eq]
  refine ⟨?_, ?_⟩
  · intro S hS
    refine Finset.card_le_card_of_injOn shiftMap ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hz
      exact hmaps_gen hm'1 hmm' z (fun i => hS (hz.1.1 i)) hz.1.2 hz.2
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hz₁ hz₂
      exact hinj_gen hm'1 hmm' z₁ z₂ (fun i => hS (hz₁.1.1 i)) (fun i => hS (hz₂.1.1 i))
        hz₁.1.2 hz₂.1.2 hz₁.2 heq
  · -- Exact bijection at `m' = m`:
    let Sm := coprimeMonicShell m (Q₀ ^ 2)
    let Coll := (Fintype.piFinset (fun _ : Fin 4 => Sm)).filter
      (fun z => Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z i) (Q₀ ^ 2))
    let OffDiag := Coll.filter (fun z => ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3))
    let Diag := Coll.filter (fun z => IsDiagonal4 (z 0) (z 1) (z 2) (z 3))
    have hDiag_eq : Diag = diagonalQuadruples Sm := by
      ext z
      simp only [Diag, Coll, mem_diagonalQuadruples_iff, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hzU, _⟩, hdiag⟩; exact ⟨hzU, hdiag⟩
      · rintro ⟨hzU, hdiag⟩
        have hsub := diagonalQuadruples_subset_energy (Q₀ ^ 2) Sm
          (mem_diagonalQuadruples_iff.mpr ⟨hzU, hdiag⟩)
        rw [Finset.mem_filter] at hsub
        exact ⟨hsub, hdiag⟩
    have hsplit : Coll.card = Diag.card + OffDiag.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hDiag_card : Diag.card = 3 * 2 ^ (2 * m) - 8 * 2 ^ m + 5 := by
      rw [hDiag_eq, card_diagonalQuadruples, (card_coprimeMonicShell_prime_sq hQ).1]
      have h2m_ge : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      let N := 2 ^ m - 1
      have hN1 : N + 1 = 2 ^ m := Nat.sub_add_cancel (by omega)
      have h22m : 2 ^ (2 * m) = (N + 1) ^ 2 := by rw [hN1]; ring
      change 3 * N ^ 2 - 2 * N = 3 * 2 ^ (2 * m) - 8 * 2 ^ m + 5
      rw [h22m, ← hN1]
      have hN3 : 3 ≤ N := by omega
      rcases Nat.exists_eq_add_of_le hN3 with ⟨t, hNt⟩
      rw [hNt]
      have h1 : 3 * (3 + t) ^ 2 = 2 * (3 + t) + (21 + 16 * t + 3 * t ^ 2) := by ring
      have h2 : 3 * (3 + t + 1) ^ 2 = 8 * (3 + t + 1) + (16 + 16 * t + 3 * t ^ 2) := by ring
      omega
    have hOff_card : OffDiag.card = (cartierDivisibleLocus Q₀ m).card := by
      refine Finset.card_bij (fun z _ => shiftMap z) ?_ ?_ ?_
      · intro z hz
        simp only [OffDiag, Coll, Finset.mem_filter, Fintype.mem_piFinset] at hz
        exact hmaps_gen (by omega) (le_refl m) z hz.1.1 hz.1.2 hz.2
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [OffDiag, Coll, Finset.mem_filter, Fintype.mem_piFinset] at hz₁ hz₂
        exact hinj_gen (by omega) (le_refl m) z₁ z₂ hz₁.1.1 hz₂.1.1 hz₁.1.2 hz₂.1.2 hz₁.2 heq
      · intro ⟨u, d, h⟩ ht
        simp only [cartierDivisibleLocus, Finset.mem_filter, Finset.mem_product] at ht
        obtain ⟨⟨hu_m, hd_m, hh_m⟩, ⟨hu0, hd0, hh0, hud0, huh0, hdh0, hudh0⟩, hdvd_D⟩ := ht
        have hQ1 : 1 ≤ Q₀.natDegree := by omega
        have hd_cop : IsCoprime d Q₀ := by
          have hnd : ¬ Q₀ ∣ d := by
            intro hdvd
            have hle := Polynomial.natDegree_le_of_dvd hdvd hd0
            have hlt := natDegree_lt_of_mem_polySpace (by omega) hd_m
            omega
          exact (hQ_irr.coprime_iff_not_dvd.mpr hnd).symm
        let R := u * h * (u + d + h)
        let target := (R * modInv d Q₀) %ₘ Q₀
        have ht_mem : target ∈ polySpace m := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
        obtain ⟨w, hw_mem, hw_sq⟩ := frobenius_mod_prime_surjective (by omega) hQ target ht_mem
        let r₁ := w + X ^ m %ₘ Q₀
        have hr₁_mem : r₁ ∈ polySpace m :=
          add_mem_polySpace hw_mem (hQ_deg ▸ modByMonic_mem_polySpace hQ1 _)
        let x₁ := X ^ m + r₁
        have hx₁_sh : x₁ ∈ monicShell m := Finset.mem_image.mpr ⟨r₁, hr₁_mem, rfl⟩
        have hx₁_mod : x₁ %ₘ Q₀ = w := by
          have hxm : (X ^ m + r₁) %ₘ Q₀ = X ^ m %ₘ Q₀ + r₁ %ₘ Q₀ :=
            add_modByMonic_eq hQ_mon.ne_zero (X ^ m) r₁
          have hr1_self : r₁ %ₘ Q₀ = r₁ :=
            modByMonic_eq_self_of_mem_polySpace hQ1 (hQ_deg.symm ▸ hr₁_mem)
          dsimp only [x₁]
          rw [hxm, hr1_self]
          dsimp only [r₁]
          have hc : X ^ m %ₘ Q₀ + (w + X ^ m %ₘ Q₀) =
              w + (X ^ m %ₘ Q₀ + X ^ m %ₘ Q₀) := by ring
          rw [hc, poly_add_self, add_zero]
        have hdvd_Q0 : Q₀ ∣ d * x₁ ^ 2 + R := by
          have h1 : Q₀ ∣ x₁ ^ 2 + target := by
            rw [dvd_iff_modByMonic_eq_zero hQ_mon.ne_zero, add_modByMonic_eq hQ_mon.ne_zero]
            have hx2_mod : (x₁ ^ 2) %ₘ Q₀ = (w ^ 2) %ₘ Q₀ := by
              rw [sq, sq, Polynomial.mul_modByMonic, hx₁_mod]
            rw [hx2_mod, hw_sq, modByMonic_eq_self_of_mem_polySpace hQ1 (hQ_deg.symm ▸ ht_mem),
              poly_add_self]
          have h2 : Q₀ ∣ d * target + R := by
            have ha : Q₀ ∣ R * (d * modInv d Q₀ + 1) :=
              dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hQ1 hd_cop) R
            have hb : Q₀ ∣ d * (R * modInv d Q₀ + target) := by
              refine dvd_mul_of_dvd_right ⟨(R * modInv d Q₀) /ₘ Q₀, ?_⟩ d
              have hq := (Polynomial.modByMonic_add_div (R * modInv d Q₀) Q₀).symm
              calc R * modInv d Q₀ + target
                  = (target + Q₀ * ((R * modInv d Q₀) /ₘ Q₀)) + target := by
                      dsimp only [target]; nth_rw 1 [hq]
                _ = (target + target) + Q₀ * ((R * modInv d Q₀) /ₘ Q₀) := by ring
                _ = Q₀ * ((R * modInv d Q₀) /ₘ Q₀) := by rw [poly_add_self, zero_add]
            have hsum := dvd_add ha hb
            have halg : R * (d * modInv d Q₀ + 1) + d * (R * modInv d Q₀ + target) =
                (d * target + R) + (d * R * modInv d Q₀ + d * R * modInv d Q₀) := by ring
            rwa [halg, poly_add_self, add_zero] at hsum
          have hsum := dvd_add (dvd_mul_of_dvd_right h1 d) h2
          have halg : d * (x₁ ^ 2 + target) + (d * target + R) =
              (d * x₁ ^ 2 + R) + (d * target + d * target) := by ring
          rwa [halg, poly_add_self, add_zero] at hsum
        rcases hdvd_Q0 with ⟨C, hC_eq⟩
        rw [mul_comm Q₀ C] at hC_eq
        have hquot := lemma_2_3_iii_universal_quotient_id hC_eq
        have hQ_dvd_dCQ' : Q₀ ∣ d * C * Polynomial.derivative Q₀ := by
          have hQ_D2 : Q₀ ∣ (cartierDet3 u d h) ^ 2 := dvd_trans hdvd_D ⟨_, sq _⟩
          have hQ_rhs : Q₀ ∣ (Polynomial.derivative d * C + d * Polynomial.derivative C) * Q₀ :=
            dvd_mul_left Q₀ _
          have hd_eq : d * C * Polynomial.derivative Q₀ =
              (cartierDet3 u d h) ^ 2 +
              ((cartierDet3 u d h) ^ 2 + d * C * Polynomial.derivative Q₀) :=
            (poly_add_cancel_left _ _).symm
          rw [hd_eq, hquot]
          exact dvd_add hQ_D2 hQ_rhs
        have hQ'_cop : IsCoprime (Polynomial.derivative Q₀) Q₀ :=
          (irreducible_derivative_coprime (by omega) hQ).2
        have hdQ'_cop : IsCoprime (d * Polynomial.derivative Q₀) Q₀ := hd_cop.mul_left hQ'_cop
        have hQ_dvd_C : Q₀ ∣ C := by
          have hmul_c : d * C * Polynomial.derivative Q₀ =
              (d * Polynomial.derivative Q₀) * C := by ring
          rw [hmul_c] at hQ_dvd_dCQ'
          exact hdQ'_cop.symm.dvd_of_dvd_mul_left hQ_dvd_dCQ'
        have hQ2_dvd : Q₀ ^ 2 ∣ d * x₁ ^ 2 + R := by
          rcases hQ_dvd_C with ⟨k, rfl⟩
          exact ⟨k, by rw [hC_eq]; ring⟩
        let x₂ := x₁ + u
        let y₁ := x₁ + h
        let y₂ := x₁ + u + d + h
        have hsh_add : ∀ v ∈ polySpace m, x₁ + v ∈ monicShell m := by
          intro v hv
          refine Finset.mem_image.mpr ⟨r₁ + v, add_mem_polySpace hr₁_mem hv, ?_⟩
          dsimp only [x₁]; ring
        have hx₂_sh : x₂ ∈ monicShell m := hsh_add u hu_m
        have hy₁_sh : y₁ ∈ monicShell m := hsh_add h hh_m
        have hy₂_sh : y₂ ∈ monicShell m := by
          have hv : u + d + h ∈ polySpace m :=
            add_mem_polySpace (add_mem_polySpace hu_m hd_m) hh_m
          have heq : y₂ = x₁ + (u + d + h) := by dsimp only [y₂]; ring
          rw [heq]; exact hsh_add _ hv
        have hnot_Q0 : ∀ z : F2Poly, z ∈ monicShell m →
            ∀ a b c : F2Poly, a ∈ polySpace m → b ∈ polySpace m → c ∈ polySpace m →
            a ≠ 0 → b ≠ 0 → c ≠ 0 → Q₀ ∣ d * z ^ 2 + a * b * c →
            z ∈ coprimeMonicShell m (Q₀ ^ 2) := by
          intro z hz_sh a b c ha hb hc ha0 hb0 hc0 hdvd_z
          rw [(card_coprimeMonicShell_prime_sq hQ).2, Finset.mem_erase]
          refine ⟨?_, hz_sh⟩
          intro hzeq
          rw [hzeq] at hdvd_z
          have hdvd_abc : Q₀ ∣ a * b * c := by
            have h1 : Q₀ ∣ d * Q₀ ^ 2 := ⟨d * Q₀, by ring⟩
            have h2 := dvd_add h1 hdvd_z
            rwa [poly_add_cancel_left] at h2
          have hcop_a : IsCoprime a Q₀ :=
            (hQ_irr.coprime_iff_not_dvd.mpr fun hd => by
              have := Polynomial.natDegree_le_of_dvd hd ha0
              have := natDegree_lt_of_mem_polySpace (by omega) ha; omega).symm
          have hcop_b : IsCoprime b Q₀ :=
            (hQ_irr.coprime_iff_not_dvd.mpr fun hd => by
              have := Polynomial.natDegree_le_of_dvd hd hb0
              have := natDegree_lt_of_mem_polySpace (by omega) hb; omega).symm
          have hcop_c : IsCoprime c Q₀ :=
            (hQ_irr.coprime_iff_not_dvd.mpr fun hd => by
              have := Polynomial.natDegree_le_of_dvd hd hc0
              have := natDegree_lt_of_mem_polySpace (by omega) hc; omega).symm
          rcases ((hcop_a.mul_left hcop_b).mul_left hcop_c) with ⟨u1, v1, huv1⟩
          have hQ1_dvd : Q₀ ∣ 1 := by
            rw [← huv1]
            exact dvd_add (dvd_mul_of_dvd_right hdvd_abc u1) (dvd_mul_left Q₀ v1)
          exact hQ_irr.not_isUnit (isUnit_of_dvd_one hQ1_dvd)
        have hQ_dvd1 : Q₀ ∣ d * x₁ ^ 2 + u * h * (u + d + h) :=
          dvd_trans ⟨Q₀, by ring⟩ hQ2_dvd
        have hx₁_cop_sh : x₁ ∈ coprimeMonicShell m (Q₀ ^ 2) :=
          hnot_Q0 x₁ hx₁_sh u h (u + d + h) hu_m hh_m
            (add_mem_polySpace (add_mem_polySpace hu_m hd_m) hh_m) hu0 hh0 hudh0 hQ_dvd1
        have hx₂_cop_sh : x₂ ∈ coprimeMonicShell m (Q₀ ^ 2) := by
          refine hnot_Q0 x₂ hx₂_sh u (u + h) (d + h) hu_m
            (add_mem_polySpace hu_m hh_m) (add_mem_polySpace hd_m hh_m) hu0 huh0 hdh0 ?_
          have hid : d * x₂ ^ 2 + u * (u + h) * (d + h) = d * x₁ ^ 2 + u * h * (u + d + h) := by
            dsimp only [x₂]; rw [poly_add_sq]
            have hc : d * (x₁ ^ 2 + u ^ 2) + u * (u + h) * (d + h) =
                (d * x₁ ^ 2 + u * h * (u + d + h)) + (d + d) * u ^ 2 := by ring
            rw [hc, poly_add_self]; simp
          rw [hid]; exact hQ_dvd1
        have hy₁_cop_sh : y₁ ∈ coprimeMonicShell m (Q₀ ^ 2) := by
          refine hnot_Q0 y₁ hy₁_sh h (u + d) (u + h) hh_m
            (add_mem_polySpace hu_m hd_m) (add_mem_polySpace hu_m hh_m) hh0 hud0 huh0 ?_
          have hid : d * y₁ ^ 2 + h * (u + d) * (u + h) = d * x₁ ^ 2 + u * h * (u + d + h) := by
            dsimp only [y₁]; rw [poly_add_sq]
            have hc : d * (x₁ ^ 2 + h ^ 2) + h * (u + d) * (u + h) =
                (d * x₁ ^ 2 + u * h * (u + d + h)) + (d + d) * h ^ 2 := by ring
            rw [hc, poly_add_self]; simp
          rw [hid]; exact hQ_dvd1
        have hy₂_cop_sh : y₂ ∈ coprimeMonicShell m (Q₀ ^ 2) := by
          refine hnot_Q0 y₂ hy₂_sh (u + d + h) (u + d) (d + h)
            (add_mem_polySpace (add_mem_polySpace hu_m hd_m) hh_m)
            (add_mem_polySpace hu_m hd_m) (add_mem_polySpace hd_m hh_m) hudh0 hud0 hdh0 ?_
          have hid : d * y₂ ^ 2 + (u + d + h) * (u + d) * (d + h) =
              d * x₁ ^ 2 + u * h * (u + d + h) := by
            dsimp only [y₂]; rw [poly_add_sq, poly_add_sq, poly_add_sq]
            have hc : d * (x₁ ^ 2 + u ^ 2 + d ^ 2 + h ^ 2) +
                (u + d + h) * (u + d) * (d + h) =
                (d * x₁ ^ 2 + u * h * (u + d + h)) +
                ((d + d) * (u ^ 2 + d ^ 2 + h ^ 2 + u * d + d * h) +
                 (u + u) * d * h) := by ring
            rw [hc, poly_add_self, poly_add_self]; simp
          rw [hid]; exact hQ_dvd1
        let z : Fin 4 → F2Poly := ![x₁, x₂, y₁, y₂]
        have hshift_z : shiftMap z = (u, d, h) := by
          dsimp only [shiftMap, z, x₂, y₁, y₂]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          have h1 : x₁ + (x₁ + u) = u := poly_add_cancel_left x₁ u
          have h2 : x₁ + (x₁ + h) = h := poly_add_cancel_left x₁ h
          have h3 : x₁ + (x₁ + u) + (x₁ + h) + (x₁ + u + d + h) = d := by
            have hc : x₁ + (x₁ + u) + (x₁ + h) + (x₁ + u + d + h) =
                (x₁ + x₁) + (x₁ + x₁) + (u + u) + (h + h) + d := by ring
            rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
          exact Prod.ext h1 (Prod.ext h3 h2)
        have hcoll_z : Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z i) (Q₀ ^ 2) := by
          rw [Fin.sum_univ_four]
          have hM2_deg : 1 ≤ (Q₀ ^ 2).natDegree := by
            rw [(mem_monicShell_iff.mp hM_sh).2]; omega
          refine (four_reciprocal_congr_iff_decoupled_sq hM2_deg
            (mem_coprimeMonicShell_iff.mp hx₁_cop_sh).2
            (mem_coprimeMonicShell_iff.mp hx₂_cop_sh).2
            (mem_coprimeMonicShell_iff.mp hy₁_cop_sh).2
            (mem_coprimeMonicShell_iff.mp hy₂_cop_sh).2).mpr ?_
          have h1 : x₁ + x₂ = u := poly_add_cancel_left x₁ u
          have h2 : x₁ + x₂ + y₁ + y₂ = d := by
            dsimp only [x₂, y₁, y₂]
            have hc : x₁ + (x₁ + u) + (x₁ + h) + (x₁ + u + d + h) =
                (x₁ + x₁) + (x₁ + x₁) + (u + u) + (h + h) + d := by ring
            rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
          have h3 : x₁ + y₁ = h := poly_add_cancel_left x₁ h
          rw [h2, h1, h3]
          exact hQ2_dvd
        have hnot_diag : ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3) := by
          rintro (⟨he1, _⟩ | ⟨he1, _⟩ | ⟨he1, _⟩)
          · exact hu0 (by
              have : z 0 + z 1 = u := (Prod.mk.inj hshift_z).1
              rw [← this, he1, poly_add_self])
          · exact hh0 (by
              have : z 0 + z 2 = h := (Prod.mk.inj (Prod.mk.inj hshift_z).2).2
              rw [← this, he1, poly_add_self])
          · apply hudh0
            have h1 : z 0 + z 1 = u := (Prod.mk.inj hshift_z).1
            have h2 : z 0 + z 1 + z 2 + z 3 = d := (Prod.mk.inj (Prod.mk.inj hshift_z).2).1
            have h3 : z 0 + z 2 = h := (Prod.mk.inj (Prod.mk.inj hshift_z).2).2
            rw [← h1, ← h2, ← h3, he1]
            have hc : (z 3 + z 1) + (z 3 + z 1 + z 2 + z 3) + (z 3 + z 2) =
                (z 3 + z 3) + (z 3 + z 3) + (z 1 + z 1) + (z 2 + z 2) := by ring
            rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
        refine ⟨z, ?_, hshift_z⟩
        simp only [OffDiag, Coll, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨⟨fun i => ?_, hcoll_z⟩, hnot_diag⟩
        fin_cases i
        · exact hx₁_cop_sh
        · exact hx₂_cop_sh
        · exact hy₁_cop_sh
        · exact hy₂_cop_sh
    change Coll.card = _
    rw [hsplit, hDiag_card, hOff_card]

private theorem polyEvenPart_mem_half_space {m' : ℕ} {f : F2Poly} (hf : f ∈ polySpace m') :
    polyEvenPart f ∈ polySpace ((m' + 1) / 2) := by
  refine polyEvenPart_mem_polySpace ?_
  rw [mem_polySpace_iff] at hf ⊢
  exact lt_of_lt_of_le hf (by exact_mod_cast (by omega : m' ≤ 2 * ((m' + 1) / 2)))

private theorem polyOddPart_mem_half_space {m' : ℕ} {f : F2Poly} (hf : f ∈ polySpace m') :
    polyOddPart f ∈ polySpace ((m' + 1) / 2) := by
  refine polyOddPart_mem_polySpace ?_
  rw [mem_polySpace_iff] at hf ⊢
  exact lt_of_lt_of_le hf (by exact_mod_cast (by omega : m' ≤ 2 * ((m' + 1) / 2)))

open Classical in
/-- **Lemma 3.1(ii) (`lem:Q0-bijection-M2`):**
For `Q₀ ∈ 𝒫_m` (`m ≥ 2`) and `1 ≤ m' ≤ m`:
1. `|𝒟_{Q₀}^{(0)}(m')| ≤ 2 · 2^{2 m'}`;
2. Every `(u, δ, h) ∈ 𝒟_{Q₀}(m') \ 𝒟_{Q₀}^{(0)}(m')` belongs to `𝒲_{m'}(Λ₀, Λ₁)^3` for a unique
   canonical pair `(Λ₀, Λ₁) ∈ (𝒫_{< m})^2` given by Equation (3.2). -/
theorem lemma_3_1_ii_M2_zero_and_cramer_subspace {m m' : ℕ} {Q₀ : F2Poly}
    (hm : 2 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m) (hQ : Q₀ ∈ primeShell m) :
    (cartierDivisibleM2Zero Q₀ m').card ≤ 2 * 2 ^ (2 * m') ∧
    ∀ t ∈ cartierDivisibleLocus Q₀ m', cartierMinor2 t.1 t.2.1 ≠ 0 →
      let u := t.1; let d := t.2.1; let h := t.2.2
      let invM2 := modInv (cartierMinor2 u d) Q₀
      let Λ₀ := (cartierMinor0 u d * invM2) %ₘ Q₀
      let Λ₁ := (cartierMinor1 u d * invM2) %ₘ Q₀
      Λ₀ ∈ polySpace m ∧ Λ₁ ∈ polySpace m ∧
      u ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ ∧
      d ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ ∧
      h ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ ∧
      ∀ Λ₀' ∈ polySpace m, ∀ Λ₁' ∈ polySpace m,
        u ∈ cartierSubspace Q₀ m' Λ₀' Λ₁' →
        d ∈ cartierSubspace Q₀ m' Λ₀' Λ₁' →
        Λ₀' = Λ₀ ∧ Λ₁' = Λ₁ := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  have hQ1 : 1 ≤ Q₀.natDegree := by omega
  have hmem_locus : ∀ t ∈ cartierDivisibleLocus Q₀ m',
      t.1 ∈ polySpace m' ∧ t.2.1 ∈ polySpace m' ∧ t.2.2 ∈ polySpace m' ∧
      F2LinIndep3 t.1 t.2.1 t.2.2 ∧ Q₀ ∣ cartierDet3 t.1 t.2.1 t.2.2 := by
    intro ⟨u, d, h⟩ ht
    simp only [cartierDivisibleLocus, Finset.mem_filter, Finset.mem_product] at ht
    exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2, ht.2.1, ht.2.2⟩
  refine ⟨?_, ?_⟩
  · -- Part 1: Injection of `𝒟_{Q₀}^{(0)}(m')` into `𝒫_{< m'} × 𝒫_{< ⌈m'/2⌉}^2`:
    let H := polySpace ((m' + 1) / 2)
    let Target := polySpace m' ×ˢ (H ×ˢ H)
    let proj : F2Poly × F2Poly × F2Poly → F2Poly × F2Poly × F2Poly :=
      fun t =>
        if polyEvenPart t.1 ≠ 0 then (t.1, polyEvenPart t.2.1, polyEvenPart t.2.2)
        else (t.1, polyOddPart t.2.1, polyOddPart t.2.2)
    have hcard_le : (cartierDivisibleM2Zero Q₀ m').card ≤ Target.card := by
      refine Finset.card_le_card_of_injOn proj ?_ ?_
      · intro ⟨u, d, h⟩ ht
        simp only [Finset.mem_coe, cartierDivisibleM2Zero, Finset.mem_filter] at ht
        obtain ⟨hu, hd, hh, _, _⟩ := hmem_locus (u, d, h) ht.1
        dsimp only at hu hd hh
        dsimp only [proj, Target, H]
        simp only [Finset.mem_coe]
        split_ifs
        · exact Finset.mem_product.mpr ⟨hu,
            Finset.mem_product.mpr ⟨polyEvenPart_mem_half_space hd, polyEvenPart_mem_half_space hh⟩⟩
        · exact Finset.mem_product.mpr ⟨hu,
            Finset.mem_product.mpr ⟨polyOddPart_mem_half_space hd, polyOddPart_mem_half_space hh⟩⟩
      · intro ⟨u, d, h⟩ ht1 ⟨u', d', h'⟩ ht2 heq
        simp only [Finset.mem_coe, cartierDivisibleM2Zero, Finset.mem_filter] at ht1 ht2
        obtain ⟨hu, hd, hh, hlin1, hdvd1⟩ := hmem_locus (u, d, h) ht1.1
        obtain ⟨_, hd', hh', _, hdvd2⟩ := hmem_locus (u', d', h') ht2.1
        dsimp only at hu hd hh hlin1 hdvd1 hd' hh' hdvd2 ht1 ht2
        have hm2_1 : cartierMinor2 u d = 0 := ht1.2
        have hm2_2 : cartierMinor2 u' d' = 0 := ht2.2
        have hu_eq : u = u' := by
          dsimp only [proj] at heq; split_ifs at heq <;> exact (Prod.mk.inj heq).1
        subst hu_eq
        dsimp only [proj] at heq
        split_ifs at heq with hu0
        · have hd0_eq : polyEvenPart d = polyEvenPart d' := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hh0_eq : polyEvenPart h = polyEvenPart h' := (Prod.mk.inj (Prod.mk.inj heq).2).2
          have hd1_eq : polyOddPart d = polyOddPart d' := by
            have h1 : polyOddPart d * polyEvenPart u = polyEvenPart d * polyOddPart u :=
              (poly_add_eq_zero_iff _ _).mp hm2_1
            have h2 : polyOddPart d' * polyEvenPart u = polyEvenPart d' * polyOddPart u :=
              (poly_add_eq_zero_iff _ _).mp hm2_2
            rw [hd0_eq] at h1
            exact mul_right_cancel₀ hu0 (h1.trans h2.symm)
          have hd_eq : d = d' := by
            rw [← polyEvenOdd_decomp d, ← polyEvenOdd_decomp d', hd0_eq, hd1_eq]
          subst hd_eq
          have huM1 : polyEvenPart u * cartierMinor1 u d =
              polyEvenPart d * (polyEvenPart u + polyEvenPart d) * u := by
            unfold cartierMinor1
            have hrel : polyOddPart d * polyEvenPart u = polyEvenPart d * polyOddPart u :=
              (poly_add_eq_zero_iff _ _).mp hm2_1
            have hd_dec : d = polyEvenPart d ^ 2 + X * polyOddPart d ^ 2 :=
              (polyEvenOdd_decomp d).symm
            calc polyEvenPart u * (polyEvenPart d * u + polyEvenPart u * d)
                = polyEvenPart u * polyEvenPart d * u +
                    polyEvenPart u ^ 2 * (polyEvenPart d ^ 2 + X * polyOddPart d ^ 2) := by
                      conv_lhs => arg 2; arg 2; arg 2; rw [hd_dec]
                      ring
              _ = polyEvenPart u * polyEvenPart d * u +
                    polyEvenPart u ^ 2 * polyEvenPart d ^ 2 +
                    X * (polyOddPart d * polyEvenPart u) ^ 2 := by ring
              _ = polyEvenPart u * polyEvenPart d * u +
                    polyEvenPart u ^ 2 * polyEvenPart d ^ 2 +
                    X * (polyEvenPart d * polyOddPart u) ^ 2 := by rw [hrel]
              _ = polyEvenPart u * polyEvenPart d * u +
                    polyEvenPart d ^ 2 * (polyEvenPart u ^ 2 + X * polyOddPart u ^ 2) := by ring
              _ = polyEvenPart d * (polyEvenPart u + polyEvenPart d) * u := by
                    rw [polyEvenOdd_decomp u]; ring
          have hd0_ne : polyEvenPart d ≠ 0 := by
            intro hz
            have hrel : polyOddPart d * polyEvenPart u = polyEvenPart d * polyOddPart u :=
              (poly_add_eq_zero_iff _ _).mp hm2_1
            rw [hz, zero_mul] at hrel
            have hd1_z : polyOddPart d = 0 := (mul_eq_zero.mp hrel).resolve_right hu0
            apply hlin1.2.1
            rw [← polyEvenOdd_decomp d, hz, hd1_z]; simp
          have hud0_ne : polyEvenPart u + polyEvenPart d ≠ 0 := by
            intro hz
            have heq0 : polyEvenPart d = polyEvenPart u :=
              ((poly_add_eq_zero_iff _ _).mp hz).symm
            have hrel : polyOddPart d * polyEvenPart u = polyEvenPart d * polyOddPart u :=
              (poly_add_eq_zero_iff _ _).mp hm2_1
            rw [heq0, mul_comm (polyEvenPart u)] at hrel
            have heq1 : polyOddPart d = polyOddPart u := mul_right_cancel₀ hu0 hrel
            apply hlin1.2.2.2.1
            have hdeq : d = u := by
              rw [← polyEvenOdd_decomp d, ← polyEvenOdd_decomp u, heq0, heq1]
            rw [hdeq, poly_add_self]
          have hnot_M1 : ¬ Q₀ ∣ cartierMinor1 u d := by
            intro hdvdM1
            have hdvd_prod : Q₀ ∣ polyEvenPart d * (polyEvenPart u + polyEvenPart d) * u := by
              rw [← huM1]; exact dvd_mul_of_dvd_right hdvdM1 _
            have hlt_d0 : (polyEvenPart d).natDegree < m :=
              lt_of_lt_of_le (natDegree_lt_of_mem_polySpace (by omega)
                (polyEvenPart_mem_half_space hd)) (by omega)
            have hlt_ud0 : (polyEvenPart u + polyEvenPart d).natDegree < m :=
              lt_of_lt_of_le (natDegree_lt_of_mem_polySpace (by omega)
                (add_mem_polySpace (polyEvenPart_mem_half_space hu)
                  (polyEvenPart_mem_half_space hd))) (by omega)
            have hlt_u : u.natDegree < m :=
              lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm'1 hu) hmm'
            rcases hQ_irr.prime.dvd_mul.mp hdvd_prod with h12 | h3
            · rcases hQ_irr.prime.dvd_mul.mp h12 with h1 | h2
              · have := Polynomial.natDegree_le_of_dvd h1 hd0_ne; omega
              · have := Polynomial.natDegree_le_of_dvd h2 hud0_ne; omega
            · have := Polynomial.natDegree_le_of_dvd h3 hlin1.1; omega
          have hcop_M1 : IsCoprime (cartierMinor1 u d) Q₀ :=
            (hQ_irr.coprime_iff_not_dvd.mpr hnot_M1).symm
          have hdvd_diff : Q₀ ∣ cartierMinor1 u d * (polyOddPart h + polyOddPart h') := by
            have hsum := dvd_add hdvd1 hdvd2
            unfold cartierDet3 at hsum
            rw [hm2_1] at hsum
            simp only [zero_mul, zero_add] at hsum
            rw [hh0_eq] at hsum
            have halg : (cartierMinor0 u d * polyEvenPart h' + cartierMinor1 u d * polyOddPart h) +
                (cartierMinor0 u d * polyEvenPart h' + cartierMinor1 u d * polyOddPart h') =
                (cartierMinor0 u d * polyEvenPart h' + cartierMinor0 u d * polyEvenPart h') +
                cartierMinor1 u d * (polyOddPart h + polyOddPart h') := by ring
            rwa [halg, poly_add_self, zero_add] at hsum
          have hdvd_h1 : Q₀ ∣ polyOddPart h + polyOddPart h' :=
            hcop_M1.symm.dvd_of_dvd_mul_left hdvd_diff
          have hh1_eq : polyOddPart h = polyOddPart h' := by
            by_contra hne
            have hnz : polyOddPart h + polyOddPart h' ≠ 0 :=
              fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
            have hle := Polynomial.natDegree_le_of_dvd hdvd_h1 hnz
            have hlt := natDegree_lt_of_mem_polySpace (by omega)
              (add_mem_polySpace (polyOddPart_mem_half_space hh) (polyOddPart_mem_half_space hh'))
            omega
          have hh_eq : h = h' := by
            rw [← polyEvenOdd_decomp h, ← polyEvenOdd_decomp h', hh0_eq, hh1_eq]
          rw [hh_eq]
        · have hu0_z : polyEvenPart u = 0 := not_not.mp hu0
          have hd1_eq : polyOddPart d = polyOddPart d' := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have hh1_eq : polyOddPart h = polyOddPart h' := (Prod.mk.inj (Prod.mk.inj heq).2).2
          have hu1_ne : polyOddPart u ≠ 0 := by
            intro hz
            apply hlin1.1
            rw [← polyEvenOdd_decomp u, hu0_z, hz]; simp
          have hd0_z1 : polyEvenPart d = 0 := by
            have hrel := hm2_1; unfold cartierMinor2 at hrel
            rw [hu0_z, mul_zero, zero_add] at hrel
            exact (mul_eq_zero.mp hrel).resolve_right hu1_ne
          have hd0_z2 : polyEvenPart d' = 0 := by
            have hrel := hm2_2; unfold cartierMinor2 at hrel
            rw [hu0_z, mul_zero, zero_add] at hrel
            exact (mul_eq_zero.mp hrel).resolve_right hu1_ne
          have hd_eq : d = d' := by
            rw [← polyEvenOdd_decomp d, ← polyEvenOdd_decomp d', hd0_z1, hd0_z2, hd1_eq]
          subst hd_eq
          have hM0_eq : cartierMinor0 u d =
              X * polyOddPart u * polyOddPart d * (polyOddPart u + polyOddPart d) := by
            unfold cartierMinor0
            nth_rw 1 [← polyEvenOdd_decomp u]; nth_rw 2 [← polyEvenOdd_decomp d]
            rw [hu0_z, hd0_z1]; ring
          have hd1_ne : polyOddPart d ≠ 0 := by
            intro hz; apply hlin1.2.1; rw [← polyEvenOdd_decomp d, hd0_z1, hz]; simp
          have hud1_ne : polyOddPart u + polyOddPart d ≠ 0 := by
            intro hz
            have he1 : polyOddPart d = polyOddPart u :=
              ((poly_add_eq_zero_iff _ _).mp hz).symm
            apply hlin1.2.2.2.1
            have hdeq : d = u := by
              rw [← polyEvenOdd_decomp d, ← polyEvenOdd_decomp u, hd0_z1, hu0_z, he1]
            rw [hdeq, poly_add_self]
          have hnot_M0 : ¬ Q₀ ∣ cartierMinor0 u d := by
            intro hdvdM0
            rw [hM0_eq] at hdvdM0
            have hlt_u1 : (polyOddPart u).natDegree < m :=
              lt_of_lt_of_le (natDegree_lt_of_mem_polySpace (by omega)
                (polyOddPart_mem_half_space hu)) (by omega)
            have hlt_d1 : (polyOddPart d).natDegree < m :=
              lt_of_lt_of_le (natDegree_lt_of_mem_polySpace (by omega)
                (polyOddPart_mem_half_space hd)) (by omega)
            have hlt_ud1 : (polyOddPart u + polyOddPart d).natDegree < m :=
              lt_of_lt_of_le (natDegree_lt_of_mem_polySpace (by omega)
                (add_mem_polySpace (polyOddPart_mem_half_space hu)
                  (polyOddPart_mem_half_space hd))) (by omega)
            rcases hQ_irr.prime.dvd_mul.mp hdvdM0 with h123 | h4
            · rcases hQ_irr.prime.dvd_mul.mp h123 with h12 | h3
              · rcases hQ_irr.prime.dvd_mul.mp h12 with h1 | h2
                · have := Polynomial.natDegree_le_of_dvd h1 X_ne_zero
                  rw [natDegree_X] at this; omega
                · have := Polynomial.natDegree_le_of_dvd h2 hu1_ne; omega
              · have := Polynomial.natDegree_le_of_dvd h3 hd1_ne; omega
            · have := Polynomial.natDegree_le_of_dvd h4 hud1_ne; omega
          have hcop_M0 : IsCoprime (cartierMinor0 u d) Q₀ :=
            (hQ_irr.coprime_iff_not_dvd.mpr hnot_M0).symm
          have hM1_z : cartierMinor1 u d = 0 := by
            unfold cartierMinor1; rw [hu0_z, hd0_z1]; simp
          have hdvd_diff : Q₀ ∣ cartierMinor0 u d * (polyEvenPart h + polyEvenPart h') := by
            have hsum := dvd_add hdvd1 hdvd2
            unfold cartierDet3 at hsum
            rw [hm2_1, hM1_z] at hsum
            simp only [zero_mul, zero_add, add_zero] at hsum
            rwa [← mul_add] at hsum
          have hdvd_h0 : Q₀ ∣ polyEvenPart h + polyEvenPart h' :=
            hcop_M0.symm.dvd_of_dvd_mul_left hdvd_diff
          have hh0_eq : polyEvenPart h = polyEvenPart h' := by
            by_contra hne
            have hnz : polyEvenPart h + polyEvenPart h' ≠ 0 :=
              fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
            have hle := Polynomial.natDegree_le_of_dvd hdvd_h0 hnz
            have hlt := natDegree_lt_of_mem_polySpace (by omega)
              (add_mem_polySpace (polyEvenPart_mem_half_space hh)
                (polyEvenPart_mem_half_space hh'))
            omega
          have hh_eq : h = h' := by
            rw [← polyEvenOdd_decomp h, ← polyEvenOdd_decomp h', hh0_eq, hh1_eq]
          rw [hh_eq]
    have hTarget_card : Target.card ≤ 2 * 2 ^ (2 * m') := by
      dsimp only [Target, H]
      rw [Finset.card_product, Finset.card_product, card_polySpace, card_polySpace]
      have hexp : 2 ^ m' * (2 ^ ((m' + 1) / 2) * 2 ^ ((m' + 1) / 2)) =
          2 ^ (m' + 2 * ((m' + 1) / 2)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h2 : 2 * 2 ^ (2 * m') = 2 ^ (2 * m' + 1) := by rw [pow_succ']
      rw [hexp, h2]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans hcard_le hTarget_card
  · -- Part 2: Unique Cramér subspace `(Λ₀, Λ₁)` when `M₂(u, δ) ≠ 0`:
    intro ⟨u, d, h⟩ ht hm2_ne
    obtain ⟨hu, hd, hh, _, hdvdD⟩ := hmem_locus (u, d, h) ht
    dsimp only at hu hd hh hdvdD hm2_ne ⊢
    let M2 := cartierMinor2 u d
    let M0 := cartierMinor0 u d
    let M1 := cartierMinor1 u d
    let invM2 := modInv M2 Q₀
    let Λ₀ := (M0 * invM2) %ₘ Q₀
    let Λ₁ := (M1 * invM2) %ₘ Q₀
    have hΛ₀_mem : Λ₀ ∈ polySpace m := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
    have hΛ₁_mem : Λ₁ ∈ polySpace m := hQ_deg ▸ modByMonic_mem_polySpace hQ1 _
    have hm2_deg_lt : M2.natDegree < m := by
      have hu0 := natDegree_lt_of_mem_polySpace (by omega) (polyEvenPart_mem_half_space hu)
      have hd0 := natDegree_lt_of_mem_polySpace (by omega) (polyEvenPart_mem_half_space hd)
      by_cases hm'2 : 2 ≤ m'
      · have hu1' : (polyOddPart u).natDegree ≤ (m' - 2) / 2 := by
          by_cases hz : polyOddPart u = 0; · simp [hz]
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
            rw [coeff_polyOddPart]
            exact coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm'1 hu) (by omega))
        have hd1' : (polyOddPart d).natDegree ≤ (m' - 2) / 2 := by
          by_cases hz : polyOddPart d = 0; · simp [hz]
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
            rw [coeff_polyOddPart]
            exact coeff_eq_zero_of_natDegree_lt
              (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm'1 hd) (by omega))
        dsimp only [M2]; unfold cartierMinor2
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
        · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      · have hu10 : polyOddPart u = 0 := by
          ext k; rw [coeff_polyOddPart]
          exact coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm'1 hu) (by omega))
        have hd10 : polyOddPart d = 0 := by
          ext k; rw [coeff_polyOddPart]
          exact coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm'1 hd) (by omega))
        exfalso; apply hm2_ne; unfold cartierMinor2; simp [hu10, hd10]
    have hcop_M2 : IsCoprime M2 Q₀ :=
      (hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => by
        have := Polynomial.natDegree_le_of_dvd hdvd hm2_ne; omega).symm
    have hM2_Λ₀ : Q₀ ∣ M2 * Λ₀ + M0 := by
      have ha : Q₀ ∣ M0 * (M2 * invM2 + 1) :=
        dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hQ1 hcop_M2) M0
      have hb : Q₀ ∣ M2 * (M0 * invM2 + Λ₀) := by
        refine dvd_mul_of_dvd_right ⟨(M0 * invM2) /ₘ Q₀, ?_⟩ M2
        have hq := (Polynomial.modByMonic_add_div (M0 * invM2) Q₀).symm
        calc M0 * invM2 + Λ₀
            = (Λ₀ + Q₀ * ((M0 * invM2) /ₘ Q₀)) + Λ₀ := by dsimp only [Λ₀]; nth_rw 1 [hq]
          _ = Q₀ * ((M0 * invM2) /ₘ Q₀) := by
                have hc : (Λ₀ + Q₀ * ((M0 * invM2) /ₘ Q₀)) + Λ₀ =
                    (Λ₀ + Λ₀) + Q₀ * ((M0 * invM2) /ₘ Q₀) := by ring
                rw [hc, poly_add_self, zero_add]
      have hsum := dvd_add ha hb
      have halg : M0 * (M2 * invM2 + 1) + M2 * (M0 * invM2 + Λ₀) =
          (M2 * Λ₀ + M0) + (M0 * M2 * invM2 + M0 * M2 * invM2) := by ring
      rwa [halg, poly_add_self, add_zero] at hsum
    have hM2_Λ₁ : Q₀ ∣ M2 * Λ₁ + M1 := by
      have ha : Q₀ ∣ M1 * (M2 * invM2 + 1) :=
        dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hQ1 hcop_M2) M1
      have hb : Q₀ ∣ M2 * (M1 * invM2 + Λ₁) := by
        refine dvd_mul_of_dvd_right ⟨(M1 * invM2) /ₘ Q₀, ?_⟩ M2
        have hq := (Polynomial.modByMonic_add_div (M1 * invM2) Q₀).symm
        calc M1 * invM2 + Λ₁
            = (Λ₁ + Q₀ * ((M1 * invM2) /ₘ Q₀)) + Λ₁ := by dsimp only [Λ₁]; nth_rw 1 [hq]
          _ = Q₀ * ((M1 * invM2) /ₘ Q₀) := by
                have hc : (Λ₁ + Q₀ * ((M1 * invM2) /ₘ Q₀)) + Λ₁ =
                    (Λ₁ + Λ₁) + Q₀ * ((M1 * invM2) /ₘ Q₀) := by ring
                rw [hc, poly_add_self, zero_add]
      have hsum := dvd_add ha hb
      have halg : M1 * (M2 * invM2 + 1) + M2 * (M1 * invM2 + Λ₁) =
          (M2 * Λ₁ + M1) + (M1 * M2 * invM2 + M1 * M2 * invM2) := by ring
      rwa [halg, poly_add_self, add_zero] at hsum
    have hdet_bridge : ∀ f : F2Poly,
        Q₀ ∣ M2 * (f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) + cartierDet3 u d f := by
      intro f
      have h1 : Q₀ ∣ (M2 * Λ₀ + M0) * polyEvenPart f := dvd_mul_of_dvd_left hM2_Λ₀ _
      have h2 : Q₀ ∣ (M2 * Λ₁ + M1) * polyOddPart f := dvd_mul_of_dvd_left hM2_Λ₁ _
      have hsum := dvd_add h1 h2
      have hzero_m2f : M2 * f + M2 * f = 0 := poly_add_self _
      have halg : M2 * (f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) + cartierDet3 u d f =
          ((M2 * Λ₀ + M0) * polyEvenPart f + (M2 * Λ₁ + M1) * polyOddPart f) +
          (M2 * f + M2 * f) := by
        dsimp only [M2, M0, M1]; unfold cartierDet3; ring
      rw [halg, hzero_m2f, add_zero]
      exact hsum
    have hdet_uu : cartierDet3 u d u = 0 := by
      unfold cartierDet3 cartierMinor2 cartierMinor0 cartierMinor1
      have hc : (polyOddPart d * polyEvenPart u + polyEvenPart d * polyOddPart u) * u +
          (polyOddPart d * u + polyOddPart u * d) * polyEvenPart u +
          (polyEvenPart d * u + polyEvenPart u * d) * polyOddPart u =
          (polyOddPart d * polyEvenPart u * u + polyOddPart d * polyEvenPart u * u) +
          (polyEvenPart d * polyOddPart u * u + polyEvenPart d * polyOddPart u * u) +
          (polyOddPart u * polyEvenPart u * d + polyOddPart u * polyEvenPart u * d) := by ring
      rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
    have hdet_ud : cartierDet3 u d d = 0 := by
      unfold cartierDet3 cartierMinor2 cartierMinor0 cartierMinor1
      have hc : (polyOddPart d * polyEvenPart u + polyEvenPart d * polyOddPart u) * d +
          (polyOddPart d * u + polyOddPart u * d) * polyEvenPart d +
          (polyEvenPart d * u + polyEvenPart u * d) * polyOddPart d =
          (polyOddPart d * polyEvenPart u * d + polyOddPart d * polyEvenPart u * d) +
          (polyEvenPart d * polyOddPart u * d + polyEvenPart d * polyOddPart u * d) +
          (polyOddPart d * polyEvenPart d * u + polyOddPart d * polyEvenPart d * u) := by ring
      rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
    have hu_in : u ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ := by
      rw [mem_cartierSubspace_iff]
      refine ⟨hu, hcop_M2.symm.dvd_of_dvd_mul_left ?_⟩
      have hb := hdet_bridge u
      rwa [hdet_uu, add_zero] at hb
    have hd_in : d ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ := by
      rw [mem_cartierSubspace_iff]
      refine ⟨hd, hcop_M2.symm.dvd_of_dvd_mul_left ?_⟩
      have hb := hdet_bridge d
      rwa [hdet_ud, add_zero] at hb
    have hh_in : h ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ := by
      rw [mem_cartierSubspace_iff]
      refine ⟨hh, hcop_M2.symm.dvd_of_dvd_mul_left ?_⟩
      have hsum := dvd_add (hdet_bridge h) hdvdD
      rwa [poly_add_cancel_right] at hsum
    refine ⟨hΛ₀_mem, hΛ₁_mem, hu_in, hd_in, hh_in, ?_⟩
    intro Λ₀' hΛ₀'_m Λ₁' hΛ₁'_m hu_in' hd_in'
    rw [mem_cartierSubspace_iff] at hu_in' hd_in'
    have hdu0 : Q₀ ∣ polyOddPart d * (u + Λ₀' * polyEvenPart u + Λ₁' * polyOddPart u) +
        polyOddPart u * (d + Λ₀' * polyEvenPart d + Λ₁' * polyOddPart d) :=
      dvd_add (dvd_mul_of_dvd_right hu_in'.2 _) (dvd_mul_of_dvd_right hd_in'.2 _)
    have halg0 : polyOddPart d * (u + Λ₀' * polyEvenPart u + Λ₁' * polyOddPart u) +
        polyOddPart u * (d + Λ₀' * polyEvenPart d + Λ₁' * polyOddPart d) =
        M2 * Λ₀' + M0 +
        (Λ₁' * polyOddPart d * polyOddPart u + Λ₁' * polyOddPart d * polyOddPart u) := by
      dsimp only [M2, M0]; unfold cartierMinor2 cartierMinor0; ring
    rw [halg0, poly_add_self, add_zero] at hdu0
    have hdiff0 : Q₀ ∣ M2 * (Λ₀' + Λ₀) := by
      have hs := dvd_add hdu0 hM2_Λ₀
      have hc : (M2 * Λ₀' + M0) + (M2 * Λ₀ + M0) = M2 * (Λ₀' + Λ₀) + (M0 + M0) := by ring
      rwa [hc, poly_add_self, add_zero] at hs
    have hdu1 : Q₀ ∣ polyEvenPart d * (u + Λ₀' * polyEvenPart u + Λ₁' * polyOddPart u) +
        polyEvenPart u * (d + Λ₀' * polyEvenPart d + Λ₁' * polyOddPart d) :=
      dvd_add (dvd_mul_of_dvd_right hu_in'.2 _) (dvd_mul_of_dvd_right hd_in'.2 _)
    have halg1 : polyEvenPart d * (u + Λ₀' * polyEvenPart u + Λ₁' * polyOddPart u) +
        polyEvenPart u * (d + Λ₀' * polyEvenPart d + Λ₁' * polyOddPart d) =
        M2 * Λ₁' + M1 +
        (Λ₀' * polyEvenPart d * polyEvenPart u + Λ₀' * polyEvenPart d * polyEvenPart u) := by
      dsimp only [M2, M1]; unfold cartierMinor2 cartierMinor1; ring
    rw [halg1, poly_add_self, add_zero] at hdu1
    have hdiff1 : Q₀ ∣ M2 * (Λ₁' + Λ₁) := by
      have hs := dvd_add hdu1 hM2_Λ₁
      have hc : (M2 * Λ₁' + M1) + (M2 * Λ₁ + M1) = M2 * (Λ₁' + Λ₁) + (M1 + M1) := by ring
      rwa [hc, poly_add_self, add_zero] at hs
    have heq0 : Λ₀' = Λ₀ := by
      have hdvd := hcop_M2.symm.dvd_of_dvd_mul_left hdiff0
      by_contra hne
      have hnz : Λ₀' + Λ₀ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
      have hlt := natDegree_lt_of_mem_polySpace (by omega) (add_mem_polySpace hΛ₀'_m hΛ₀_mem)
      omega
    have heq1 : Λ₁' = Λ₁ := by
      have hdvd := hcop_M2.symm.dvd_of_dvd_mul_left hdiff1
      by_contra hne
      have hnz : Λ₁' + Λ₁ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
      have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
      have hlt := natDegree_lt_of_mem_polySpace (by omega) (add_mem_polySpace hΛ₁'_m hΛ₁_mem)
      omega
    exact ⟨heq0, heq1⟩

/-! ## Section 3.4: Even `3`-Shift Kernel Bound and Cyclotomic Orbits (Theorem 1.1) -/

private theorem card_le_two_of_pairwise_eq {α : Type*} (S : Finset α) (x₀ : α)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ x₀ → y ≠ x₀ → x = y) :
    S.card ≤ 2 := by
  classical
  by_cases hempty : (S.erase x₀).Nonempty
  · rcases hempty with ⟨x₁, hx₁⟩
    rw [Finset.mem_erase] at hx₁
    have hsub : S ⊆ {x₀, x₁} := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hy0 : y = x₀
      · exact Or.inl hy0
      · exact Or.inr (h y hy x₁ hx₁.2 hy0 hx₁.1)
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsub : S ⊆ {x₀} := by
      intro y hy
      rw [Finset.mem_singleton]
      by_contra hne
      have hmem : y ∈ S.erase x₀ := Finset.mem_erase.mpr ⟨hne, hy⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty y hmem
    exact le_trans (Finset.card_le_card hsub) (by simp)

open Classical in
/-- Every solution set in `𝒫_{< m}` (`Q₀ ∈ 𝒫_m`) of a quadratic congruence
`Q₀ ∣ A · z(T)^2 + B · z(T)` where `¬ (Q₀ ∣ A ∧ Q₀ ∣ B)` has cardinality at most `2`
(containing `0` and at most one nonzero root). -/
private theorem card_quad_linear_mod_prime_le_two {m : ℕ} {Q₀ A B : F2Poly}
    (hm : 1 ≤ m) (hQ : Q₀ ∈ primeShell m) (hAB : ¬ (Q₀ ∣ A ∧ Q₀ ∣ B)) :
    ((polySpace m).filter (fun z => Q₀ ∣ A * z ^ 2 + B * z)).card ≤ 2 := by
  obtain ⟨_, _, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  refine card_le_two_of_pairwise_eq _ 0 fun z₁ hz₁ z₂ hz₂ hne₁ hne₂ => ?_
  simp only [Finset.mem_filter] at hz₁ hz₂
  have hcop_z : ∀ {z : F2Poly}, z ∈ polySpace m → z ≠ 0 → IsCoprime z Q₀ := by
    intro z hzm hznz
    refine (hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd hznz
    have hlt := natDegree_lt_of_mem_polySpace hm hzm
    have hQdeg := (mem_primeShell_iff.mp hQ).2.1
    omega
  have hd1 : Q₀ ∣ A * z₁ + B := by
    have hm1 : A * z₁ ^ 2 + B * z₁ = z₁ * (A * z₁ + B) := by ring
    rw [hm1] at hz₁
    exact (hcop_z hz₁.1 hne₁).symm.dvd_of_dvd_mul_left hz₁.2
  have hd2 : Q₀ ∣ A * z₂ + B := by
    have hm2 : A * z₂ ^ 2 + B * z₂ = z₂ * (A * z₂ + B) := by ring
    rw [hm2] at hz₂
    exact (hcop_z hz₂.1 hne₂).symm.dvd_of_dvd_mul_left hz₂.2
  by_cases hQA : Q₀ ∣ A
  · exfalso; apply hAB; refine ⟨hQA, ?_⟩
    have hs := dvd_add hd1 (dvd_mul_of_dvd_left hQA z₁)
    have hc : (A * z₁ + B) + A * z₁ = B + (A * z₁ + A * z₁) := by ring
    rwa [hc, poly_add_self, add_zero] at hs
  · have hcopA : IsCoprime A Q₀ := (hQ_irr.coprime_iff_not_dvd.mpr hQA).symm
    have hdiff : Q₀ ∣ A * (z₁ + z₂) := by
      have hs := dvd_add hd1 hd2
      have hc : (A * z₁ + B) + (A * z₂ + B) = A * (z₁ + z₂) + (B + B) := by ring
      rwa [hc, poly_add_self, add_zero] at hs
    have hdvd_z12 : Q₀ ∣ z₁ + z₂ := hcopA.symm.dvd_of_dvd_mul_left hdiff
    by_contra hne
    have hnz : z₁ + z₂ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_z12 hnz
    have hlt := natDegree_lt_of_mem_polySpace hm (add_mem_polySpace hz₁.1 hz₂.1)
    have hQdeg := (mem_primeShell_iff.mp hQ).2.1
    omega

private theorem X_sq_add_X_ne_zero : (X ^ 2 + X : F2Poly) ≠ 0 := by
  intro hz
  have hc := congrArg (fun p : F2Poly => p.coeff 2) hz
  simp [coeff_X_pow, coeff_X] at hc

private theorem X_cube_add_one_ne_zero : (X ^ 3 + 1 : F2Poly) ≠ 0 := by
  intro hz
  have hc := congrArg (fun p : F2Poly => p.coeff 3) hz
  simp [coeff_X_pow, coeff_one] at hc

open Classical in
/-- Core cardinality bound `|𝒲_{m'}(Λ₀, Λ₁)| ≤ 2 ^ ⌊(m' + 13) / 3⌋` via the even `3`-shift
kernel `Θ₃(f, g, h) = f + T^2 g + T^4 h`. -/
theorem card_cartierSubspace_le {m m' : ℕ} {Q₀ Λ₀ Λ₁ : F2Poly}
    (hm : 3 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m)
    (hQ : Q₀ ∈ primeShell m) :
    (cartierSubspace Q₀ m' Λ₀ Λ₁).card ≤ 2 ^ ((m' + 13) / 3) := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  let W := cartierSubspace Q₀ m' Λ₀ Λ₁
  by_cases hm'3_le : m' ≤ 3
  · have hsub : W ⊆ polySpace m' := Finset.filter_subset _ _
    calc W.card ≤ (polySpace m').card := Finset.card_le_card hsub
      _ = 2 ^ m' := card_polySpace m'
      _ ≤ 2 ^ ((m' + 13) / 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm'3 : 3 < m' := not_le.mp hm'3_le
  -- Now `4 ≤ m' ≤ m`:
  by_cases hΛ00 : Q₀ ∣ Λ₀ ∧ Q₀ ∣ Λ₁
  · have hW0 : W ⊆ {0} := by
      intro f hf
      rw [Finset.mem_singleton]
      obtain ⟨hfm, hdvd⟩ := mem_cartierSubspace_iff.mp hf
      have hdf : Q₀ ∣ f := by
        have h1 : Q₀ ∣ Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f :=
          dvd_add (dvd_mul_of_dvd_left hΛ00.1 _) (dvd_mul_of_dvd_left hΛ00.2 _)
        have hs := dvd_add hdvd h1
        have hc : (f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) +
            (Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) =
            f + ((Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) +
              (Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f)) := by ring
        rwa [hc, poly_add_self, add_zero] at hs
      by_contra hnz
      have hle := Polynomial.natDegree_le_of_dvd hdf hnz
      have hlt := natDegree_lt_of_mem_polySpace hm'1 hfm
      omega
    calc W.card ≤ ({0} : Finset F2Poly).card := Finset.card_le_card hW0
      _ = 1 := by simp
      _ ≤ 2 ^ ((m' + 13) / 3) := Nat.one_le_two_pow
  -- Special root line `Q₀ ∣ Λ₁^2 + X * Λ₀^2`:
  by_cases hspec : Q₀ ∣ Λ₁ ^ 2 + X * Λ₀ ^ 2
  · have hQA0 : ¬ Q₀ ∣ Λ₀ := by
      intro h0
      apply hΛ00
      refine ⟨h0, ?_⟩
      have h1 : Q₀ ∣ X * Λ₀ ^ 2 := dvd_mul_of_dvd_right (dvd_trans h0 ⟨Λ₀, sq _⟩) X
      have hs := dvd_add hspec h1
      rw [poly_add_cancel_right] at hs
      exact hQ_irr.prime.dvd_of_dvd_pow hs
    have hcopΛ₀ : IsCoprime Λ₀ Q₀ := (hQ_irr.coprime_iff_not_dvd.mpr hQA0).symm
    have hQ1 : 1 ≤ Q₀.natDegree := by omega
    let ρ := (Λ₁ * modInv Λ₀ Q₀) %ₘ Q₀
    have hΛ₁_ρ : Q₀ ∣ Λ₀ * ρ + Λ₁ := by
      have ha : Q₀ ∣ Λ₁ * (Λ₀ * modInv Λ₀ Q₀ + 1) :=
        dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hQ1 hcopΛ₀) Λ₁
      have hb : Q₀ ∣ Λ₀ * (Λ₁ * modInv Λ₀ Q₀ + ρ) := by
        refine dvd_mul_of_dvd_right ⟨(Λ₁ * modInv Λ₀ Q₀) /ₘ Q₀, ?_⟩ Λ₀
        have hq := (Polynomial.modByMonic_add_div (Λ₁ * modInv Λ₀ Q₀) Q₀).symm
        calc Λ₁ * modInv Λ₀ Q₀ + ρ
            = (ρ + Q₀ * ((Λ₁ * modInv Λ₀ Q₀) /ₘ Q₀)) + ρ := by dsimp only [ρ]; nth_rw 1 [hq]
          _ = Q₀ * ((Λ₁ * modInv Λ₀ Q₀) /ₘ Q₀) := by
                have hc : (ρ + Q₀ * ((Λ₁ * modInv Λ₀ Q₀) /ₘ Q₀)) + ρ =
                    (ρ + ρ) + Q₀ * ((Λ₁ * modInv Λ₀ Q₀) /ₘ Q₀) := by ring
                rw [hc, poly_add_self, zero_add]
      have hs := dvd_add ha hb
      have halg : Λ₁ * (Λ₀ * modInv Λ₀ Q₀ + 1) + Λ₀ * (Λ₁ * modInv Λ₀ Q₀ + ρ) =
          (Λ₀ * ρ + Λ₁) + (Λ₀ * Λ₁ * modInv Λ₀ Q₀ + Λ₀ * Λ₁ * modInv Λ₀ Q₀) := by ring
      rwa [halg, poly_add_self, add_zero] at hs
    have hρ_sq : Q₀ ∣ ρ ^ 2 + X := by
      have h1 : Q₀ ∣ (Λ₀ * ρ + Λ₁) ^ 2 := dvd_trans hΛ₁_ρ ⟨_, sq _⟩
      rw [poly_add_sq, mul_pow] at h1
      have hs := dvd_add h1 hspec
      have hc : (Λ₀ ^ 2 * ρ ^ 2 + Λ₁ ^ 2) + (Λ₁ ^ 2 + X * Λ₀ ^ 2) =
          Λ₀ ^ 2 * (ρ ^ 2 + X) + (Λ₁ ^ 2 + Λ₁ ^ 2) := by ring
      rw [hc, poly_add_self, add_zero] at hs
      exact (hcopΛ₀.pow_left).symm.dvd_of_dvd_mul_left hs
    have hW_le2 : W.card ≤ 2 := by
      have hsub_m : polySpace m' ⊆ polySpace m := fun f hf => by
        rw [mem_polySpace_iff] at hf ⊢; exact lt_of_lt_of_le hf (by exact_mod_cast hmm')
      refine le_trans (Finset.card_le_card (s := W)
        (t := (polySpace m).filter (fun f => Q₀ ∣ f * (f + Λ₀ ^ 2))) ?_) ?_
      · intro f hf
        obtain ⟨hfm, hdvd⟩ := mem_cartierSubspace_iff.mp hf
        rw [Finset.mem_filter]
        refine ⟨hsub_m hfm, ?_⟩
        let Z := polyEvenPart f + ρ * polyOddPart f
        have hfZ : Q₀ ∣ f + Z ^ 2 := by
          dsimp only [Z]
          rw [poly_add_sq, mul_pow]
          nth_rw 1 [← polyEvenOdd_decomp f]
          have hc : (polyEvenPart f ^ 2 + X * polyOddPart f ^ 2) +
              (polyEvenPart f ^ 2 + ρ ^ 2 * polyOddPart f ^ 2) =
              (polyEvenPart f ^ 2 + polyEvenPart f ^ 2) +
              (ρ ^ 2 + X) * polyOddPart f ^ 2 := by ring
          rw [hc, poly_add_self, zero_add]
          exact dvd_mul_of_dvd_left hρ_sq _
        have hZ_eq : Q₀ ∣ Z ^ 2 + Λ₀ * Z := by
          have h1 := dvd_add hdvd hfZ
          have h2 : Q₀ ∣ (Λ₀ * ρ + Λ₁) * polyOddPart f := dvd_mul_of_dvd_left hΛ₁_ρ _
          have h3 := dvd_add h1 h2
          have hc : ((f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) + (f + Z ^ 2)) +
              (Λ₀ * ρ + Λ₁) * polyOddPart f =
              (Z ^ 2 + Λ₀ * Z) + (f + f) +
              (Λ₁ * polyOddPart f + Λ₁ * polyOddPart f) := by dsimp only [Z]; ring
          rwa [hc, poly_add_self, poly_add_self, add_zero, add_zero] at h3
        have hZ_sq : Q₀ ∣ (Z ^ 2 + Λ₀ * Z) ^ 2 := dvd_trans hZ_eq ⟨_, sq _⟩
        rw [poly_add_sq, mul_pow] at hZ_sq
        have hfZ2 : Q₀ ∣ f ^ 2 + (Z ^ 2) ^ 2 := by
          rw [← poly_add_sq]; exact dvd_trans hfZ ⟨_, sq _⟩
        have hΛZ2 : Q₀ ∣ Λ₀ ^ 2 * (f + Z ^ 2) := dvd_mul_of_dvd_right hfZ _
        have hs := dvd_add (dvd_add hZ_sq hfZ2) hΛZ2
        have hc : ((Z ^ 2) ^ 2 + Λ₀ ^ 2 * Z ^ 2) + (f ^ 2 + (Z ^ 2) ^ 2) +
            Λ₀ ^ 2 * (f + Z ^ 2) =
            f * (f + Λ₀ ^ 2) + ((Z ^ 2) ^ 2 + (Z ^ 2) ^ 2) +
            (Λ₀ ^ 2 * Z ^ 2 + Λ₀ ^ 2 * Z ^ 2) := by ring
        rwa [hc, poly_add_self, poly_add_self, add_zero, add_zero] at hs
      · have heq_f : (polySpace m).filter (fun f => Q₀ ∣ f * (f + Λ₀ ^ 2)) =
            (polySpace m).filter (fun f => Q₀ ∣ (1 : F2Poly) * f ^ 2 + (Λ₀ ^ 2) * f) := by
          refine Finset.filter_congr fun f _ => ?_
          have hc : f * (f + Λ₀ ^ 2) = (1 : F2Poly) * f ^ 2 + Λ₀ ^ 2 * f := by ring
          rw [hc]
        rw [heq_f]
        refine card_quad_linear_mod_prime_le_two (by omega) hQ ?_
        rintro ⟨hQ1_dvd, _⟩
        exact hQ_irr.not_isUnit (isUnit_of_dvd_one hQ1_dvd)
    exact le_trans hW_le2 (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ((m' + 13) / 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
  -- Generic branch:
  let W'' := W.filter (fun f => f ∈ polySpace (m' - 4))
  have hW_trim : W.card ≤ 16 * W''.card := by
    let top4 : F2Poly → F2Poly := fun f =>
      ∑ j ∈ Finset.range 4, Polynomial.monomial j (f.coeff (m' - 4 + j))
    have htop4_add : ∀ a b : F2Poly, top4 (a + b) = top4 a + top4 b := by
      intro a b
      dsimp only [top4]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coeff_add, map_add (Polynomial.monomial j)]
    have htop4_mem : ∀ f ∈ W, top4 f ∈ polySpace 4 := by
      intro f _
      rw [mem_polySpace_iff]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe 4)).mpr fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le j _) (by exact_mod_cast hj)
    have hker_eq : W.filter (fun z => top4 z = 0) = W'' := by
      ext f
      simp only [W'', Finset.mem_filter]
      refine and_congr_right fun hfW => ?_
      have hfm : f ∈ polySpace m' := (mem_cartierSubspace_iff.mp hfW).1
      constructor
      · intro htz
        rw [mem_polySpace_iff]
        by_cases hfz : f = 0
        · rw [hfz]; exact WithBot.bot_lt_coe _
        · refine (Polynomial.degree_lt_iff_coeff_zero f (m' - 4)).mpr fun d hd => ?_
          by_cases hdm : d < m'
          · let j := d - (m' - 4)
            have hj4 : j < 4 := by omega
            have hd_eq : m' - 4 + j = d := by omega
            have hc := congrArg (fun p : F2Poly => p.coeff j) htz
            dsimp only [top4] at hc
            rw [finset_sum_coeff, Finset.sum_eq_single j
              (fun i _ hij => by rw [coeff_monomial]; simp [hij])
              (fun hnot => False.elim (hnot (Finset.mem_range.mpr hj4)))] at hc
            simpa [coeff_monomial, hd_eq] using hc
          · exact coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (mem_polySpace_iff.mp hfm)
                (by exact_mod_cast (by omega : m' ≤ d)))
      · intro hfm4
        ext k
        dsimp only [top4]
        rw [finset_sum_coeff, coeff_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [coeff_monomial]
        have hfc : f.coeff (m' - 4 + j) = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_polySpace_iff.mp hfm4)
            (by exact_mod_cast (by omega : m' - 4 ≤ m' - 4 + j)))
        simp [hfc]
    calc W.card
        ≤ (polySpace 4).card * (W.filter (fun z => top4 z = 0)).card :=
            finset_f2_hom_card_le poly_add_self W (polySpace 4) top4
              (zero_mem_cartierSubspace Q₀ m' Λ₀ Λ₁)
              (fun _ hx _ hy => add_mem_cartierSubspace hx hy)
              htop4_add htop4_mem
      _ = 16 * W''.card := by rw [card_polySpace 4, hker_eq]; norm_num
  let W3 := W'' ×ˢ (W'' ×ˢ W'')
  let Θ₃ : F2Poly × F2Poly × F2Poly → F2Poly := fun t => t.1 + X ^ 2 * t.2.1 + X ^ 4 * t.2.2
  have h0W'' : (0 : F2Poly) ∈ W'' :=
    Finset.mem_filter.mpr ⟨zero_mem_cartierSubspace Q₀ m' Λ₀ Λ₁, zero_mem_polySpace (m' - 4)⟩
  have haddW'' : ∀ a ∈ W'', ∀ b ∈ W'', a + b ∈ W'' := by
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb ⊢
    exact ⟨add_mem_cartierSubspace ha.1 hb.1, add_mem_polySpace ha.2 hb.2⟩
  have hchar3 : ∀ t : F2Poly × F2Poly × F2Poly, t + t = 0 := by
    rintro ⟨a, b, c⟩
    exact Prod.ext (poly_add_self a) (Prod.ext (poly_add_self b) (poly_add_self c))
  have hΘ3_mem : ∀ t ∈ W3, Θ₃ t ∈ polySpace m' := by
    rintro ⟨f, g, h⟩ ht
    simp only [W3, W'', Finset.mem_product, Finset.mem_filter] at ht
    obtain ⟨hf, hg, hh⟩ := ht
    have hf_m : f ∈ polySpace m' := (mem_cartierSubspace_iff.mp hf.1).1
    have hg_m : X ^ 2 * g ∈ polySpace m' := by
      rw [mem_polySpace_iff]
      by_cases hgz : g = 0
      · rw [hgz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe m'
      · have hgm := hg.2
        rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hgz] at hgm
        have hlt : g.natDegree < m' - 4 := WithBot.coe_lt_coe.mp hgm
        have hX2 : (X ^ 2 : F2Poly) ≠ 0 := pow_ne_zero 2 X_ne_zero
        rw [degree_eq_natDegree (mul_ne_zero hX2 hgz), natDegree_mul hX2 hgz, natDegree_X_pow]
        exact WithBot.coe_lt_coe.mpr (by omega : 2 + g.natDegree < m')
    have hh_m : X ^ 4 * h ∈ polySpace m' := by
      rw [mem_polySpace_iff]
      by_cases hhz : h = 0
      · rw [hhz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe m'
      · have hhm := hh.2
        rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hhz] at hhm
        have hlt : h.natDegree < m' - 4 := WithBot.coe_lt_coe.mp hhm
        have hX4 : (X ^ 4 : F2Poly) ≠ 0 := pow_ne_zero 4 X_ne_zero
        rw [degree_eq_natDegree (mul_ne_zero hX4 hhz), natDegree_mul hX4 hhz, natDegree_X_pow]
        exact WithBot.coe_lt_coe.mpr (by omega : 4 + h.natDegree < m')
    exact add_mem_polySpace (add_mem_polySpace hf_m hg_m) hh_m
  let Ker3 := W3.filter (fun z => Θ₃ z = 0)
  have hW3_le : W''.card ^ 3 ≤ 2 ^ m' * Ker3.card := by
    have hcard3 : W3.card = W''.card ^ 3 := by
      dsimp only [W3]; rw [Finset.card_product, Finset.card_product]; ring
    rw [← hcard3, ← card_polySpace m']
    dsimp only [Ker3]
    refine finset_f2_hom_card_le hchar3 W3 (polySpace m') Θ₃ ?_ ?_ ?_ hΘ3_mem
    · dsimp only [W3]; simp [h0W'']
    · rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2
      dsimp only [W3] at h1 h2 ⊢
      simp only [Finset.mem_product] at h1 h2 ⊢
      exact ⟨haddW'' _ h1.1 _ h2.1, haddW'' _ h1.2.1 _ h2.2.1, haddW'' _ h1.2.2 _ h2.2.2⟩
    · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
      dsimp only [Θ₃]
      simp only [Prod.fst_add, Prod.snd_add]
      ring
  have hKer3_le : Ker3.card ≤ 2 := by
    let γ₀ := X ^ 2 * Λ₀ + Λ₁
    let γ₁ := X ^ 2 * Λ₁ + X * Λ₀
    have hQ_not_X2X : IsCoprime (X ^ 2 + X) Q₀ := by
      refine (hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
      have hle := Polynomial.natDegree_le_of_dvd hdvd X_sq_add_X_ne_zero
      have hdeg2 : (X ^ 2 + X : F2Poly).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      omega
    have hQ_not_X : IsCoprime (X : F2Poly) Q₀ := by
      refine (hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
      have hle := Polynomial.natDegree_le_of_dvd hdvd X_ne_zero
      rw [natDegree_X] at hle; omega
    have hKer3_structure : ∀ t ∈ Ker3,
        t.2.1 = (X ^ 2 + X) * t.2.2 ∧
        t.1 = X ^ 3 * t.2.2 ∧
        Q₀ ∣ γ₀ * polyEvenPart t.2.2 + γ₁ * polyOddPart t.2.2 := by
      rintro ⟨f, g, h⟩ ht
      simp only [Ker3, W3, W'', Θ₃, Finset.mem_filter, Finset.mem_product] at ht
      obtain ⟨⟨⟨hfW, _⟩, ⟨hgW, hgm4⟩, ⟨hhW, hhm4⟩⟩, hfgh⟩ := ht
      have hf_eq : f = X ^ 2 * g + X ^ 4 * h := by
        calc f = (f + X ^ 2 * g + X ^ 4 * h) + (X ^ 2 * g + X ^ 4 * h) := by
              have hc : (f + X ^ 2 * g + X ^ 4 * h) + (X ^ 2 * g + X ^ 4 * h) =
                  f + (X ^ 2 * g + X ^ 2 * g) + (X ^ 4 * h + X ^ 4 * h) := by ring
              rw [hc, poly_add_self, poly_add_self]; simp
          _ = X ^ 2 * g + X ^ 4 * h := by rw [hfgh, zero_add]
      have hf_eo : polyEvenPart f = X * polyEvenPart g + X ^ 2 * polyEvenPart h ∧
          polyOddPart f = X * polyOddPart g + X ^ 2 * polyOddPart h := by
        apply polyEvenOdd_unique
        rw [polyEvenOdd_decomp f, hf_eq, poly_add_sq, poly_add_sq]
        nth_rw 1 [← polyEvenOdd_decomp g, ← polyEvenOdd_decomp h]
        ring
      obtain ⟨_, hdvd_f⟩ := mem_cartierSubspace_iff.mp hfW
      obtain ⟨_, hdvd_g⟩ := mem_cartierSubspace_iff.mp hgW
      obtain ⟨_, hdvd_h⟩ := mem_cartierSubspace_iff.mp hhW
      have hdvd_comb : Q₀ ∣ (X ^ 2 + X) * (g + (X ^ 2 + X) * h) := by
        have hs := dvd_add hdvd_f
          (dvd_add (dvd_mul_of_dvd_right hdvd_g X) (dvd_mul_of_dvd_right hdvd_h (X ^ 2)))
        rw [hf_eo.1, hf_eo.2, hf_eq] at hs
        have h2x3 : X ^ 3 * h + X ^ 3 * h = 0 := poly_add_self _
        have halg : (((X ^ 2 * g + X ^ 4 * h) +
            Λ₀ * (X * polyEvenPart g + X ^ 2 * polyEvenPart h) +
            Λ₁ * (X * polyOddPart g + X ^ 2 * polyOddPart h)) +
            (X * (g + Λ₀ * polyEvenPart g + Λ₁ * polyOddPart g) +
             X ^ 2 * (h + Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h))) +
            (X ^ 3 * h + X ^ 3 * h) =
            (X ^ 2 + X) * (g + (X ^ 2 + X) * h) +
            (X * Λ₀ * polyEvenPart g + X * Λ₀ * polyEvenPart g) +
            (X ^ 2 * Λ₀ * polyEvenPart h + X ^ 2 * Λ₀ * polyEvenPart h) +
            (X * Λ₁ * polyOddPart g + X * Λ₁ * polyOddPart g) +
            (X ^ 2 * Λ₁ * polyOddPart h + X ^ 2 * Λ₁ * polyOddPart h) := by ring
        rw [h2x3, add_zero] at halg
        rwa [halg, poly_add_self, poly_add_self, poly_add_self, poly_add_self,
          add_zero, add_zero, add_zero, add_zero] at hs
      have hdvd_gh : Q₀ ∣ g + (X ^ 2 + X) * h :=
        hQ_not_X2X.symm.dvd_of_dvd_mul_left hdvd_comb
      have hg_eq : g = (X ^ 2 + X) * h := by
        by_contra hne
        have hnz : g + (X ^ 2 + X) * h ≠ 0 :=
          fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
        have hle := Polynomial.natDegree_le_of_dvd hdvd_gh hnz
        have hmem_gh : g + (X ^ 2 + X) * h ∈ polySpace m := by
          refine add_mem_polySpace ?_ ?_
          · rw [mem_polySpace_iff]
            exact lt_of_lt_of_le (mem_polySpace_iff.mp hgm4)
              (by exact_mod_cast (by omega : m' - 4 ≤ m))
          · rw [mem_polySpace_iff]
            by_cases hhz : h = 0
            · rw [hhz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe m
            · have hhm := hhm4
              rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hhz] at hhm
              have hlt : h.natDegree < m' - 4 := WithBot.coe_lt_coe.mp hhm
              have hdeg2 : (X ^ 2 + X : F2Poly).natDegree ≤ 2 :=
                le_trans (Polynomial.natDegree_add_le _ _) (by simp)
              rw [degree_eq_natDegree (mul_ne_zero X_sq_add_X_ne_zero hhz),
                natDegree_mul X_sq_add_X_ne_zero hhz]
              exact WithBot.coe_lt_coe.mpr
                (by omega : (X ^ 2 + X : F2Poly).natDegree + h.natDegree < m)
        have hlt := natDegree_lt_of_mem_polySpace (by omega) hmem_gh
        omega
      have hf_X3 : f = X ^ 3 * h := by
        rw [hf_eq, hg_eq]
        have hc : X ^ 2 * ((X ^ 2 + X) * h) + X ^ 4 * h =
            X ^ 3 * h + (X ^ 4 * h + X ^ 4 * h) := by ring
        rw [hc, poly_add_self, add_zero]
      have hf_X3_eo : polyEvenPart f = X ^ 2 * polyOddPart h ∧
          polyOddPart f = X * polyEvenPart h := by
        apply polyEvenOdd_unique
        rw [polyEvenOdd_decomp f, hf_X3]
        nth_rw 1 [← polyEvenOdd_decomp h]
        ring
      have hdvd_Xγ : Q₀ ∣ X * (γ₀ * polyEvenPart h + γ₁ * polyOddPart h) := by
        have hs := dvd_add hdvd_f (dvd_mul_of_dvd_right hdvd_h (X ^ 3))
        rw [hf_X3_eo.1, hf_X3_eo.2, hf_X3] at hs
        have halg : (X ^ 3 * h + Λ₀ * (X ^ 2 * polyOddPart h) + Λ₁ * (X * polyEvenPart h)) +
            X ^ 3 * (h + Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h) =
            X * (γ₀ * polyEvenPart h + γ₁ * polyOddPart h) +
            (X ^ 3 * h + X ^ 3 * h) := by dsimp only [γ₀, γ₁]; ring
        rwa [halg, poly_add_self, add_zero] at hs
      exact ⟨hg_eq, hf_X3, hQ_not_X.symm.dvd_of_dvd_mul_left hdvd_Xγ⟩
    have hγ_not_both : ¬ (Q₀ ∣ γ₀ ∧ Q₀ ∣ γ₁) := by
      rintro ⟨hγ0, hγ1⟩
      have hX3_1 : Q₀ ∣ X * (X ^ 3 + 1) * Λ₀ := by
        have hs := dvd_add (dvd_mul_of_dvd_right hγ0 (X ^ 2)) hγ1
        have hc : X ^ 2 * (X ^ 2 * Λ₀ + Λ₁) + (X ^ 2 * Λ₁ + X * Λ₀) =
            X * (X ^ 3 + 1) * Λ₀ + (X ^ 2 * Λ₁ + X ^ 2 * Λ₁) := by ring
        dsimp only [γ₀, γ₁] at hs
        rwa [hc, poly_add_self, add_zero] at hs
      have hQ_not_X3_1 : IsCoprime (X ^ 3 + 1) Q₀ := by
        refine (hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
        by_cases hm4 : 4 ≤ m
        · have hle := Polynomial.natDegree_le_of_dvd hdvd X_cube_add_one_ne_zero
          have hdeg3 : (X ^ 3 + 1 : F2Poly).natDegree ≤ 3 :=
            le_trans (Polynomial.natDegree_add_le _ _) (by simp)
          omega
        · have hm3_eq : m = 3 := by omega
          rcases hdvd with ⟨c, hc_eq⟩
          have hc0 : c ≠ 0 := by
            rintro rfl; rw [mul_zero] at hc_eq; exact X_cube_add_one_ne_zero hc_eq
          have hdeg3 : (X ^ 3 + 1 : F2Poly).natDegree = 3 := by
            rw [natDegree_add_eq_left_of_degree_lt (by simp), natDegree_X_pow]
          have hc_deg : c.natDegree = 0 := by
            have hd := congrArg Polynomial.natDegree hc_eq
            rw [hdeg3, natDegree_mul hQ_mon.ne_zero hc0, hQ_deg, hm3_eq] at hd; omega
          have hc1 : c = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg] at hc0 ⊢
            rcases f2_eq_zero_or_one (c.coeff 0) with h0 | h1
            · simp [h0] at hc0
            · simp [h1]
          rw [hc1, mul_one] at hc_eq
          have hfac : Q₀ = (X + 1) * (X ^ 2 + X + 1) := by
            rw [← hc_eq]
            have hcalc : (X + 1 : F2Poly) * (X ^ 2 + X + 1) =
                X ^ 3 + (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
            rw [hcalc, poly_add_self, poly_add_self]; simp
          rcases hQ_irr.isUnit_or_isUnit hfac with hu | hu
          · have he1 := (isUnit_iff_eq_one _).mp hu
            have hc2 := congrArg (fun p : F2Poly => p.coeff 1) he1
            simp at hc2
          · have he2 := (isUnit_iff_eq_one _).mp hu
            have hc2 := congrArg (fun p : F2Poly => p.coeff 2) he2
            simp [coeff_X_pow, coeff_X, coeff_one] at hc2
      have hQ_Λ₀ : Q₀ ∣ Λ₀ :=
        (hQ_not_X.mul_left hQ_not_X3_1).symm.dvd_of_dvd_mul_left hX3_1
      have hQ_Λ₁ : Q₀ ∣ Λ₁ := by
        have hs := dvd_add hγ0 (dvd_mul_of_dvd_right hQ_Λ₀ (X ^ 2))
        dsimp only [γ₀] at hs
        have hc : (X ^ 2 * Λ₀ + Λ₁) + X ^ 2 * Λ₀ = Λ₁ + (X ^ 2 * Λ₀ + X ^ 2 * Λ₀) := by ring
        rwa [hc, poly_add_self, add_zero] at hs
      exact hΛ00 ⟨hQ_Λ₀, hQ_Λ₁⟩
    by_cases hQγ0 : Q₀ ∣ γ₀
    · have hnot_γ1 : ¬ Q₀ ∣ γ₁ := fun h1 => hγ_not_both ⟨hQγ0, h1⟩
      have hcop_γ1 : IsCoprime γ₁ Q₀ := (hQ_irr.coprime_iff_not_dvd.mpr hnot_γ1).symm
      let Sol := (polySpace m).filter (fun z => Q₀ ∣ (1 : F2Poly) * z ^ 2 + Λ₀ * z)
      have hSol_le : Sol.card ≤ 2 :=
        card_quad_linear_mod_prime_le_two (by omega) hQ
          (fun ⟨h1, _⟩ => hQ_irr.not_isUnit (isUnit_of_dvd_one h1))
      refine le_trans (Finset.card_le_card_of_injOn (fun t => polyEvenPart t.2.2) ?_ ?_) hSol_le
      · rintro ⟨f, g, h⟩ ht
        simp only [Finset.mem_coe] at ht ⊢
        obtain ⟨_, _, hdvd_γ⟩ := hKer3_structure (f, g, h) ht
        simp only [Ker3, W3, W'', Finset.mem_filter, Finset.mem_product] at ht
        obtain ⟨hh_m, hdvd_h⟩ := mem_cartierSubspace_iff.mp ht.1.2.2.1
        dsimp only at hdvd_γ ⊢
        have hdvd_γ1h1 : Q₀ ∣ γ₁ * polyOddPart h := by
          have hs := dvd_add (dvd_mul_of_dvd_left hQγ0 (polyEvenPart h)) hdvd_γ
          rwa [poly_add_cancel_left] at hs
        have hh1_z : polyOddPart h = 0 := by
          have hdvd_h1 := hcop_γ1.symm.dvd_of_dvd_mul_left hdvd_γ1h1
          by_contra hnz
          have hle := Polynomial.natDegree_le_of_dvd hdvd_h1 hnz
          have hlt := natDegree_lt_of_mem_polySpace (by omega) (polyOddPart_mem_half_space hh_m)
          omega
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_polySpace_iff]
          exact lt_of_lt_of_le (mem_polySpace_iff.mp (polyEvenPart_mem_half_space hh_m))
            (by exact_mod_cast (by omega : (m' + 1) / 2 ≤ m))
        · nth_rw 1 [← polyEvenOdd_decomp h] at hdvd_h
          rw [hh1_z] at hdvd_h
          simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hdvd_h
          rwa [one_mul]
      · rintro ⟨f1, g1, h1⟩ ht1 ⟨f2, g2, h2⟩ ht2 heq
        simp only [Finset.mem_coe] at ht1 ht2
        dsimp only at heq
        obtain ⟨hg1, hf1, hd1⟩ := hKer3_structure (f1, g1, h1) ht1
        obtain ⟨hg2, hf2, hd2⟩ := hKer3_structure (f2, g2, h2) ht2
        dsimp only at hg1 hf1 hd1 hg2 hf2 hd2
        simp only [Ker3, W3, W'', Finset.mem_filter, Finset.mem_product] at ht1 ht2
        have hh1_odd : polyOddPart h1 = 0 := by
          have hs := dvd_add (dvd_mul_of_dvd_left hQγ0 (polyEvenPart h1)) hd1
          rw [poly_add_cancel_left] at hs
          have hd := hcop_γ1.symm.dvd_of_dvd_mul_left hs
          by_contra hnz
          have hle := Polynomial.natDegree_le_of_dvd hd hnz
          have hlt := natDegree_lt_of_mem_polySpace (by omega)
            (polyOddPart_mem_half_space (mem_cartierSubspace_iff.mp ht1.1.2.2.1).1)
          omega
        have hh2_odd : polyOddPart h2 = 0 := by
          have hs := dvd_add (dvd_mul_of_dvd_left hQγ0 (polyEvenPart h2)) hd2
          rw [poly_add_cancel_left] at hs
          have hd := hcop_γ1.symm.dvd_of_dvd_mul_left hs
          by_contra hnz
          have hle := Polynomial.natDegree_le_of_dvd hd hnz
          have hlt := natDegree_lt_of_mem_polySpace (by omega)
            (polyOddPart_mem_half_space (mem_cartierSubspace_iff.mp ht2.1.2.2.1).1)
          omega
        have hh_eq : h1 = h2 := by
          rw [← polyEvenOdd_decomp h1, ← polyEvenOdd_decomp h2, heq, hh1_odd, hh2_odd]
        rw [hh_eq] at hg1 hf1
        exact Prod.ext (hf1.trans hf2.symm) (Prod.ext (hg1.trans hg2.symm) hh_eq)
    · have hcop_γ0 : IsCoprime γ₀ Q₀ := (hQ_irr.coprime_iff_not_dvd.mpr hQγ0).symm
      let A := γ₁ ^ 2 + X * γ₀ ^ 2
      let B := γ₀ * (Λ₀ * γ₁ + Λ₁ * γ₀)
      have hAB_not : ¬ (Q₀ ∣ A ∧ Q₀ ∣ B) := by
        rintro ⟨hQA, hQB⟩
        have hQ_cross : Q₀ ∣ Λ₀ * γ₁ + Λ₁ * γ₀ := hcop_γ0.symm.dvd_of_dvd_mul_left hQB
        have hQ_Λ0 : ¬ Q₀ ∣ Λ₀ := by
          intro h0
          have h1 : Q₀ ∣ Λ₁ := by
            have hs := dvd_add (dvd_mul_of_dvd_left h0 γ₁) hQ_cross
            rw [poly_add_cancel_left, mul_comm] at hs
            exact hcop_γ0.symm.dvd_of_dvd_mul_left hs
          exact hΛ00 ⟨h0, h1⟩
        have hQ_spec_mul : Q₀ ∣ γ₀ ^ 2 * (Λ₁ ^ 2 + X * Λ₀ ^ 2) := by
          have hs := dvd_add (dvd_trans hQ_cross ⟨_, sq _⟩)
            (dvd_mul_of_dvd_left hQA (Λ₀ ^ 2))
          rw [poly_add_sq, mul_pow, mul_pow] at hs
          dsimp only [A] at hs
          have hc : ((Λ₀ ^ 2 * γ₁ ^ 2 + Λ₁ ^ 2 * γ₀ ^ 2) + (γ₁ ^ 2 + X * γ₀ ^ 2) * Λ₀ ^ 2) =
              γ₀ ^ 2 * (Λ₁ ^ 2 + X * Λ₀ ^ 2) +
              (Λ₀ ^ 2 * γ₁ ^ 2 + Λ₀ ^ 2 * γ₁ ^ 2) := by ring
          rwa [hc, poly_add_self, add_zero] at hs
        have _ := hQ_Λ0
        exact hspec ((hcop_γ0.pow_left).symm.dvd_of_dvd_mul_left hQ_spec_mul)
      let Sol := (polySpace m).filter (fun z => Q₀ ∣ A * z ^ 2 + B * z)
      have hSol_le : Sol.card ≤ 2 := card_quad_linear_mod_prime_le_two (by omega) hQ hAB_not
      refine le_trans (Finset.card_le_card_of_injOn (fun t => polyOddPart t.2.2) ?_ ?_) hSol_le
      · rintro ⟨f, g, h⟩ ht
        simp only [Finset.mem_coe] at ht ⊢
        obtain ⟨_, _, hdvd_γ⟩ := hKer3_structure (f, g, h) ht
        dsimp only at hdvd_γ ⊢
        simp only [Ker3, W3, W'', Finset.mem_filter, Finset.mem_product] at ht
        obtain ⟨hh_m, hdvd_h⟩ := mem_cartierSubspace_iff.mp ht.1.2.2.1
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_polySpace_iff]
          exact lt_of_lt_of_le (mem_polySpace_iff.mp (polyOddPart_mem_half_space hh_m))
            (by exact_mod_cast (by omega : (m' + 1) / 2 ≤ m))
        · have h1 : Q₀ ∣ γ₀ ^ 2 * (h + Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h) :=
            dvd_mul_of_dvd_right hdvd_h (γ₀ ^ 2)
          have h2 : Q₀ ∣ γ₀ ^ 2 * polyEvenPart h ^ 2 + γ₁ ^ 2 * polyOddPart h ^ 2 := by
            have hsq := dvd_trans hdvd_γ ⟨_, sq _⟩
            rwa [poly_add_sq, mul_pow, mul_pow] at hsq
          have h3 : Q₀ ∣ (γ₀ * Λ₀) * (γ₀ * polyEvenPart h + γ₁ * polyOddPart h) :=
            dvd_mul_of_dvd_right hdvd_γ _
          have hs := dvd_add (dvd_add h1 h2) h3
          have hdecomp_h : γ₀ ^ 2 * (h + Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h) =
              γ₀ ^ 2 * ((polyEvenPart h ^ 2 + X * polyOddPart h ^ 2) +
                Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h) := by
            nth_rw 1 [← polyEvenOdd_decomp h]
          rw [hdecomp_h] at hs
          have hc : γ₀ ^ 2 * ((polyEvenPart h ^ 2 + X * polyOddPart h ^ 2) +
              Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h) +
              (γ₀ ^ 2 * polyEvenPart h ^ 2 + γ₁ ^ 2 * polyOddPart h ^ 2) +
              (γ₀ * Λ₀) * (γ₀ * polyEvenPart h + γ₁ * polyOddPart h) =
              (A * polyOddPart h ^ 2 + B * polyOddPart h) +
              (γ₀ ^ 2 * polyEvenPart h ^ 2 + γ₀ ^ 2 * polyEvenPart h ^ 2) +
              (γ₀ ^ 2 * Λ₀ * polyEvenPart h + γ₀ ^ 2 * Λ₀ * polyEvenPart h) := by
            dsimp only [A, B]; ring
          rwa [hc, poly_add_self, poly_add_self, add_zero, add_zero] at hs
      · rintro ⟨f1, g1, h1⟩ ht1 ⟨f2, g2, h2⟩ ht2 heq
        simp only [Finset.mem_coe] at ht1 ht2
        dsimp only at heq
        obtain ⟨hg1, hf1, hd1⟩ := hKer3_structure (f1, g1, h1) ht1
        obtain ⟨hg2, hf2, hd2⟩ := hKer3_structure (f2, g2, h2) ht2
        dsimp only at hg1 hf1 hd1 hg2 hf2 hd2
        have hdvd_0 : Q₀ ∣ γ₀ * (polyEvenPart h1 + polyEvenPart h2) := by
          have hs := dvd_add hd1 hd2
          rw [heq] at hs
          have hc : (γ₀ * polyEvenPart h1 + γ₁ * polyOddPart h2) +
              (γ₀ * polyEvenPart h2 + γ₁ * polyOddPart h2) =
              γ₀ * (polyEvenPart h1 + polyEvenPart h2) +
              (γ₁ * polyOddPart h2 + γ₁ * polyOddPart h2) := by ring
          rwa [hc, poly_add_self, add_zero] at hs
        simp only [Ker3, W3, W'', Finset.mem_filter, Finset.mem_product] at ht1 ht2
        have hh0_eq : polyEvenPart h1 = polyEvenPart h2 := by
          have hd := hcop_γ0.symm.dvd_of_dvd_mul_left hdvd_0
          by_contra hne
          have hnz : polyEvenPart h1 + polyEvenPart h2 ≠ 0 :=
            fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
          have hle := Polynomial.natDegree_le_of_dvd hd hnz
          have hlt := natDegree_lt_of_mem_polySpace (by omega)
            (add_mem_polySpace
              (polyEvenPart_mem_half_space (mem_cartierSubspace_iff.mp ht1.1.2.2.1).1)
              (polyEvenPart_mem_half_space (mem_cartierSubspace_iff.mp ht2.1.2.2.1).1))
          omega
        have hh_eq : h1 = h2 := by
          rw [← polyEvenOdd_decomp h1, ← polyEvenOdd_decomp h2, hh0_eq, heq]
        rw [hh_eq] at hg1 hf1
        exact Prod.ext (hf1.trans hf2.symm) (Prod.ext (hg1.trans hg2.symm) hh_eq)
  have hW_cube : W.card ^ 3 ≤ 2 ^ (m' + 13) := by
    calc W.card ^ 3
        ≤ (16 * W''.card) ^ 3 := Nat.pow_le_pow_left hW_trim 3
      _ = 2 ^ 12 * W''.card ^ 3 := by ring
      _ ≤ 2 ^ 12 * (2 ^ m' * Ker3.card) := Nat.mul_le_mul_left _ hW3_le
      _ ≤ 2 ^ 12 * (2 ^ m' * 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKer3_le)
      _ = 2 ^ (m' + 13) := by
          have hmul : 2 ^ 12 * (2 ^ m' * 2) = 2 ^ m' * 2 ^ 13 := by ring
          rw [hmul, ← pow_add]
  rw [card_cartierSubspace_eq_two_pow_finrank] at hW_cube ⊢
  let K := Module.finrank F2 (cartierSubmodule Q₀ m' Λ₀ Λ₁)
  have h3K : 2 ^ (3 * K) ≤ 2 ^ (m' + 13) := by
    have hpow : (2 ^ K) ^ 3 = 2 ^ (3 * K) := by rw [← pow_mul, mul_comm]
    rwa [← hpow]
  have hKle : 3 * K ≤ m' + 13 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3K
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The orbit of `x ∈ {0, ..., n - 1}` under doubling modulo `n`: `{(2^t x) mod n : 0 ≤ t < n}`. -/
def mulTwoOrbit (n x : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun t => (2 ^ t * x) % n)

/-- The finite set of doubling-mod-`n` orbits `⟨2⟩ \ (ℤ / nℤ)` on `{0, ..., n - 1}`. -/
def mulTwoOrbits (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).image (mulTwoOrbit n)

private theorem mem_mulTwoOrbit_self {n x : ℕ} (hn : 1 ≤ n) (hx : x < n) :
    x ∈ mulTwoOrbit n x := by
  unfold mulTwoOrbit
  rw [Finset.mem_image]
  refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
  simp [Nat.mod_eq_of_lt hx]

private theorem mul_mod_right_eq (a b n : ℕ) : (a * (b % n)) % n = (a * b) % n := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem mulTwoOrbit_closed {n x y : ℕ} (hodd : n % 2 = 1)
    (hy : y ∈ mulTwoOrbit n x) : (2 * y) % n ∈ mulTwoOrbit n x := by
  unfold mulTwoOrbit at hy ⊢
  rw [Finset.mem_image] at hy ⊢
  rcases hy with ⟨t, ht, rfl⟩
  rw [Finset.mem_range] at ht
  have hmul : (2 * ((2 ^ t * x) % n)) % n = (2 ^ (t + 1) * x) % n := by
    rw [mul_mod_right_eq, ← mul_assoc, ← pow_succ']
  rw [hmul]
  by_cases hlt : t + 1 < n
  · exact ⟨t + 1, Finset.mem_range.mpr hlt, rfl⟩
  · have htn : t + 1 = n := by omega
    rw [htn]
    let f : ℕ → ℕ := fun s => (2 ^ s * x) % n
    have hmaps : Set.MapsTo f (Finset.range (n + 1)) (Finset.range n) := by
      intro s _
      simp only [Finset.mem_coe, Finset.mem_range, f]
      exact Nat.mod_lt _ (by omega)
    have hex_coll : ∃ a ∈ Finset.range (n + 1), ∃ b ∈ Finset.range (n + 1), a ≠ b ∧ f a = f b := by
      by_contra hno
      have hinj : Set.InjOn f (Finset.range (n + 1)) := by
        intro a ha b hb hab
        by_contra hne
        exact hno ⟨a, ha, b, hb, hne, hab⟩
      have hle := Finset.card_le_card_of_injOn f hmaps hinj
      simp only [Finset.card_range] at hle
      omega
    rcases hex_coll with ⟨a, ha, b, hb, hne_ab, heq_ab⟩
    rw [Finset.mem_range] at ha hb
    have hwlog : ∃ u v : ℕ, u < v ∧ v ≤ n ∧ f u = f v := by
      rcases lt_or_gt_of_ne hne_ab with hlt' | hgt'
      · exact ⟨a, b, hlt', Nat.le_of_lt_succ hb, heq_ab⟩
      · exact ⟨b, a, hgt', Nat.le_of_lt_succ ha, heq_ab.symm⟩
    rcases hwlog with ⟨u, v, huv_lt, hv_le, hfuv⟩
    have hcop2 : Nat.Coprime 2 n :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hcop_pow : Nat.Coprime n (2 ^ u) := (hcop2.pow_left u).symm
    have hmod_eq : (2 ^ u * (2 ^ (v - u) * x)) % n = (2 ^ u * x) % n := by
      have hp : 2 ^ u * (2 ^ (v - u) * x) = 2 ^ v * x := by
        rw [← mul_assoc, ← pow_add, show u + (v - u) = v by omega]
      rw [hp]; exact hfuv.symm
    have hperiod : (2 ^ (v - u) * x) % n = x % n := by
      have hcong : 2 ^ u * (2 ^ (v - u) * x) ≡ 2 ^ u * x [MOD n] := hmod_eq
      exact hcong.cancel_left_of_coprime hcop_pow
    let d := v - u
    refine ⟨n - d, Finset.mem_range.mpr (by dsimp only [d]; omega), ?_⟩
    calc (2 ^ (n - d) * x) % n
        = (2 ^ (n - d) * (x % n)) % n := (mul_mod_right_eq _ _ _).symm
      _ = (2 ^ (n - d) * ((2 ^ d * x) % n)) % n := by rw [hperiod]
      _ = (2 ^ (n - d) * (2 ^ d * x)) % n := mul_mod_right_eq _ _ _
      _ = (2 ^ n * x) % n := by
            rw [← mul_assoc, ← pow_add, show n - d + d = n by dsimp only [d]; omega]

private theorem pow_mul_mem_mulTwoOrbit {n a : ℕ} (hodd : n % 2 = 1) (ha : a < n) (t : ℕ) :
    (2 ^ t * a) % n ∈ mulTwoOrbit n a := by
  have hn1 : 1 ≤ n := by omega
  induction t with
  | zero =>
    rw [pow_zero, one_mul, Nat.mod_eq_of_lt ha]
    exact mem_mulTwoOrbit_self hn1 ha
  | succ t ih =>
    have hstep := mulTwoOrbit_closed hodd ih
    have hm : (2 * ((2 ^ t * a) % n)) % n = (2 ^ (t + 1) * a) % n := by
      rw [mul_mod_right_eq, ← mul_assoc, ← pow_succ']
    rwa [hm] at hstep

private theorem mulTwoOrbit_eq_of_mem {n x y : ℕ} (hodd : n % 2 = 1) (hx : x < n)
    (hy : y ∈ mulTwoOrbit n x) : mulTwoOrbit n y = mulTwoOrbit n x := by
  have hn1 : 1 ≤ n := by omega
  have hsub1 : ∀ {a b : ℕ}, b ∈ mulTwoOrbit n a → mulTwoOrbit n b ⊆ mulTwoOrbit n a := by
    intro a b hba z hz
    have hb_lt : b < n := by
      unfold mulTwoOrbit at hba
      rcases Finset.mem_image.mp hba with ⟨s, _, hseq⟩
      rw [← hseq]; exact Nat.mod_lt _ (by omega)
    unfold mulTwoOrbit at hz
    rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
    clear hz ht
    induction t with
    | zero =>
      rw [pow_zero, one_mul, Nat.mod_eq_of_lt hb_lt]
      exact hba
    | succ t ih =>
      have hstep := mulTwoOrbit_closed hodd ih
      have hmul : (2 * ((2 ^ t * b) % n)) % n = (2 ^ (t + 1) * b) % n := by
        rw [mul_mod_right_eq, ← mul_assoc, ← pow_succ']
      rwa [hmul] at hstep
  apply Finset.Subset.antisymm (hsub1 hy)
  unfold mulTwoOrbit at hy
  rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
  let y0 := (2 ^ s * x) % n
  change mulTwoOrbit n x ⊆ mulTwoOrbit n y0
  refine hsub1 ?_
  by_cases hs0 : s = 0
  · subst hs0
    have hy0_eq : y0 = x := by dsimp only [y0]; simp [Nat.mod_eq_of_lt hx]
    rw [hy0_eq]; exact mem_mulTwoOrbit_self hn1 hx
  · have hex_d : ∃ d : ℕ, 1 ≤ d ∧ (2 ^ d * x) % n = x := by
      have h2x_mem : (2 ^ n * x) % n ∈ mulTwoOrbit n x := pow_mul_mem_mulTwoOrbit hodd hx n
      unfold mulTwoOrbit at h2x_mem
      rcases Finset.mem_image.mp h2x_mem with ⟨r, hr, hreq⟩
      rw [Finset.mem_range] at hr
      have hcop : Nat.Coprime n (2 ^ r) :=
        (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).pow_left r).symm
      have hcong : 2 ^ r * (2 ^ (n - r) * x) ≡ 2 ^ r * x [MOD n] := by
        change (2 ^ r * (2 ^ (n - r) * x)) % n = (2 ^ r * x) % n
        rw [← mul_assoc, ← pow_add, show r + (n - r) = n by omega]
        exact hreq.symm
      refine ⟨n - r, by omega, ?_⟩
      have hcan : 2 ^ (n - r) * x ≡ x [MOD n] := hcong.cancel_left_of_coprime hcop
      change (2 ^ (n - r) * x) % n = x % n at hcan
      rwa [Nat.mod_eq_of_lt hx] at hcan
    rcases hex_d with ⟨d, hd1, hd_eq⟩
    have hpow_ds : ∀ m_iter : ℕ, (2 ^ (d * m_iter) * x) % n = x := by
      intro m_iter
      induction m_iter with
      | zero => simp [Nat.mod_eq_of_lt hx]
      | succ m_iter ih =>
        calc (2 ^ (d * (m_iter + 1)) * x) % n
            = (2 ^ d * (2 ^ (d * m_iter) * x)) % n := by
                rw [← mul_assoc, ← pow_add, show d + d * m_iter = d * (m_iter + 1) by ring]
          _ = (2 ^ d * ((2 ^ (d * m_iter) * x) % n)) % n := (mul_mod_right_eq _ _ _).symm
          _ = x := by rw [ih, hd_eq]
    let t := d * s - s
    have hts : t + s = d * s := by
      have : s ≤ d * s := Nat.le_mul_of_pos_left s hd1
      omega
    have hy0_lt : y0 < n := Nat.mod_lt _ (by omega)
    have hty0 : (2 ^ t * y0) % n = x := by
      dsimp only [y0]
      rw [mul_mod_right_eq, ← mul_assoc, ← pow_add, hts]
      exact hpow_ds s
    rw [← hty0]
    exact pow_mul_mem_mulTwoOrbit hodd hy0_lt t

open Classical in
/-- **Theorem 1.1(i) (`thm:ramified-square`, Equations (1.7)–(1.8)):**
For `Q₀ ∈ 𝒫_m` (`m ≥ 3`), `(1.7)` holds as an exact bijection at `m' = m`, and for every
`1 ≤ m' ≤ m` and `(Λ₀, Λ₁) ∈ (𝒫_{< m})^2`,
`dim_{𝔽₂} 𝒲_{m'}(Λ₀, Λ₁) ≤ ⌊(m' + 13) / 3⌋`. -/
theorem thm_1_1_i_bijection_and_dim_bound {m m' : ℕ} {Q₀ : F2Poly}
    (hm : 3 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m) (hQ : Q₀ ∈ primeShell m) :
    modReciprocalEnergy (Q₀ ^ 2) (coprimeMonicShell m (Q₀ ^ 2)) 4 =
      (3 * 2 ^ (2 * m) - 8 * 2 ^ m + 5) + (cartierDivisibleLocus Q₀ m).card ∧
    ∀ Λ₀ Λ₁ : F2Poly,
      Module.finrank F2 (cartierSubmodule Q₀ m' Λ₀ Λ₁) ≤ (m' + 13) / 3 := by
  refine ⟨(lemma_3_1_i_offDiagonal_inj_and_bijection (by omega) hm'1 hmm' hQ).2, ?_⟩
  intro Λ₀ Λ₁
  have hcard := card_cartierSubspace_le hm hm'1 hmm' hQ (Λ₀ := Λ₀) (Λ₁ := Λ₁)
  rw [card_cartierSubspace_eq_two_pow_finrank] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

open Classical in
/-- **Theorem 1.1(i), Cyclotomic Attainment on `𝒲_{2k}(1, α^k)`:**
When `m = 2k ≥ 4` (`k ≥ 2`) and `Q₀ ∈ 𝒫_{2k}`, the modulus-independent subspace
`𝒲_{2k}(1, α^k)` has exact dimension `1 + #(⟨2⟩ \ (ℤ / (2k - 1)ℤ))`, and when `2k - 1 = 2^r - 1`
(`r ≥ 2`), this dimension is at least `1 + (2^r - 1) / r`. -/
theorem thm_1_1_i_cyclotomic_attainment {k : ℕ} {Q₀ : F2Poly}
    (hk : 2 ≤ k) (hQ : Q₀ ∈ primeShell (2 * k)) :
    Module.finrank F2 (cartierSubmodule Q₀ (2 * k) 1 (X ^ k)) =
      1 + (mulTwoOrbits (2 * k - 1)).card ∧
    (∀ r : ℕ, 2 ≤ r → 2 * k - 1 = 2 ^ r - 1 →
      1 + (2 ^ r - 1) / r ≤
        Module.finrank F2 (cartierSubmodule Q₀ (2 * k) 1 (X ^ k))) := by
  obtain ⟨_, hQ_deg, _⟩ := mem_primeShell_iff.mp hQ
  let n := 2 * k - 1
  have hn_odd : n % 2 = 1 := by dsimp only [n]; omega
  have hmem_iff : ∀ f : F2Poly,
      f ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k) ↔
        f ∈ polySpace (2 * k) ∧ ∀ j < n, f.coeff j = f.coeff ((2 * j) % n) := by
    intro f
    rw [mem_cartierSubspace_iff]
    refine and_congr_right fun hfm => ?_
    have hsum_mem : f + 1 * polyEvenPart f + X ^ k * polyOddPart f ∈ polySpace (2 * k) := by
      refine add_mem_polySpace (add_mem_polySpace hfm ?_) ?_
      · rw [one_mul, mem_polySpace_iff]
        exact lt_of_lt_of_le (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hfm))
          (by exact_mod_cast (by omega : k ≤ 2 * k))
      · rw [mem_polySpace_iff]
        by_cases hz : polyOddPart f = 0
        · rw [hz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe (2 * k)
        · have hlt := natDegree_lt_of_mem_polySpace (by omega) (polyOddPart_mem_polySpace hfm)
          have hXk : (X ^ k : F2Poly) ≠ 0 := pow_ne_zero k X_ne_zero
          rw [degree_eq_natDegree (mul_ne_zero hXk hz), natDegree_mul hXk hz, natDegree_X_pow]
          exact_mod_cast (by omega : k + (polyOddPart f).natDegree < 2 * k)
    have hdvd_iff : Q₀ ∣ f + 1 * polyEvenPart f + X ^ k * polyOddPart f ↔
        f = polyEvenPart f + X ^ k * polyOddPart f := by
      constructor
      · intro hdvd
        have hz : f + 1 * polyEvenPart f + X ^ k * polyOddPart f = 0 := by
          by_contra hnz
          have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
          have hlt := natDegree_lt_of_mem_polySpace (by omega) hsum_mem
          omega
        rw [one_mul, add_assoc] at hz
        exact (poly_add_eq_zero_iff _ _).mp hz
      · intro heq
        rw [one_mul, add_assoc, ← heq, poly_add_self]
        exact dvd_zero Q₀
    rw [hdvd_iff]
    constructor
    · intro heq j hj
      have hc := congrArg (fun p : F2Poly => p.coeff j) heq
      rw [coeff_add] at hc
      by_cases hjk : j < k
      · have hXk0 : (X ^ k * polyOddPart f).coeff j = 0 := by
          rw [coeff_X_pow_mul']
          simp [show ¬ k ≤ j by omega]
        have hmod : (2 * j) % n = 2 * j := Nat.mod_eq_of_lt (by dsimp only [n]; omega)
        rw [hXk0, add_zero, coeff_polyEvenPart, ← hmod] at hc
        exact hc
      · have hev0 : (polyEvenPart f).coeff j = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
            (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hfm))
            (by exact_mod_cast (by omega : k ≤ j)))
        have hXk1 : (X ^ k * polyOddPart f).coeff j = (polyOddPart f).coeff (j - k) := by
          rw [coeff_X_pow_mul']; simp [show k ≤ j by omega]
        have hmod : (2 * j) % n = 2 * (j - k) + 1 := by
          have hdecomp : 2 * j = (2 * (j - k) + 1) + n := by dsimp only [n]; omega
          rw [hdecomp, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by dsimp only [n] at hj ⊢; omega)]
        rw [hev0, zero_add, hXk1, coeff_polyOddPart, ← hmod] at hc
        exact hc
    · intro hcond
      ext j
      rw [coeff_add]
      by_cases hj2k : j < 2 * k
      · by_cases hj_top : j = 2 * k - 1
        · subst hj_top
          have hev0 : (polyEvenPart f).coeff (2 * k - 1) = 0 :=
            coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
              (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hfm))
              (by exact_mod_cast (by omega : k ≤ 2 * k - 1)))
          have hXk1 : (X ^ k * polyOddPart f).coeff (2 * k - 1) =
              (polyOddPart f).coeff (k - 1) := by
            rw [coeff_X_pow_mul']
            have hsub : 2 * k - 1 - k = k - 1 := by omega
            simp [show k ≤ 2 * k - 1 by omega, hsub]
          rw [hev0, zero_add, hXk1, coeff_polyOddPart, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
        · have hjn : j < n := by dsimp only [n]; omega
          rw [hcond j hjn]
          by_cases hjk : j < k
          · have hXk0 : (X ^ k * polyOddPart f).coeff j = 0 := by
              rw [coeff_X_pow_mul']; simp [show ¬ k ≤ j by omega]
            have hmod : (2 * j) % n = 2 * j := Nat.mod_eq_of_lt (by dsimp only [n]; omega)
            rw [hXk0, add_zero, coeff_polyEvenPart, hmod]
          · have hev0 : (polyEvenPart f).coeff j = 0 :=
              coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
                (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hfm))
                (by exact_mod_cast (by omega : k ≤ j)))
            have hXk1 : (X ^ k * polyOddPart f).coeff j = (polyOddPart f).coeff (j - k) := by
              rw [coeff_X_pow_mul']; simp [show k ≤ j by omega]
            have hmod : (2 * j) % n = 2 * (j - k) + 1 := by
              have hdecomp : 2 * j = (2 * (j - k) + 1) + n := by dsimp only [n]; omega
              rw [hdecomp, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by dsimp only [n] at hjn ⊢; omega)]
            rw [hev0, zero_add, hXk1, coeff_polyOddPart, hmod]
      · have hf0 : f.coeff j = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_polySpace_iff.mp hfm)
            (by exact_mod_cast (by omega : 2 * k ≤ j)))
        have hev0 : (polyEvenPart f).coeff j = 0 :=
          coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
            (mem_polySpace_iff.mp (polyEvenPart_mem_polySpace hfm))
            (by exact_mod_cast (by omega : k ≤ j)))
        have hod0 : (X ^ k * polyOddPart f).coeff j = 0 := by
          rw [coeff_X_pow_mul']
          simp only [show k ≤ j by omega, ↓reduceIte]
          exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le
            (mem_polySpace_iff.mp (polyOddPart_mem_polySpace hfm))
            (by exact_mod_cast (by omega : k ≤ j - k)))
        rw [hf0, hev0, hod0, add_zero]
  let Orbs := mulTwoOrbits n
  have hcard_eq : (cartierSubspace Q₀ (2 * k) 1 (X ^ k)).card = 2 ^ (1 + Orbs.card) := by
    let Funs := Fintype.piFinset (fun _ : {O // O ∈ Orbs} => (Finset.univ : Finset F2))
    let Pairs := (Finset.univ : Finset F2) ×ˢ Funs
    have hPairs_card : Pairs.card = 2 ^ (1 + Orbs.card) := by
      dsimp only [Pairs, Funs]
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const]
      simp [ZMod.card 2, pow_add]
    rw [← hPairs_card]
    have horb_mem : ∀ j < n, mulTwoOrbit n j ∈ Orbs := fun j hj =>
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    refine Finset.card_bij
      (fun f _ => (f.coeff (2 * k - 1),
        fun O => if hne : O.val.Nonempty then f.coeff (O.val.min' hne) else 0)) ?_ ?_ ?_
    · intro f _
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _⟩
    · intro f1 hf1 f2 hf2 heq
      obtain ⟨hfm1, hc1⟩ := (hmem_iff f1).mp hf1
      obtain ⟨hfm2, hc2⟩ := (hmem_iff f2).mp hf2
      obtain ⟨htop, hfun⟩ := Prod.mk.inj heq
      have hconst_orb : ∀ {f : F2Poly}, (∀ j < n, f.coeff j = f.coeff ((2 * j) % n)) →
          ∀ x < n, ∀ y ∈ mulTwoOrbit n x, f.coeff y = f.coeff x := by
        intro f hcf x hx y hy
        unfold mulTwoOrbit at hy
        rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
        clear hy ht
        induction t with
        | zero => simp [Nat.mod_eq_of_lt hx]
        | succ t ih =>
          have hlt_t : (2 ^ t * x) % n < n := Nat.mod_lt _ (by dsimp only [n]; omega)
          have hstep := hcf _ hlt_t
          have hm : (2 * ((2 ^ t * x) % n)) % n = (2 ^ (t + 1) * x) % n := by
            rw [mul_mod_right_eq, ← mul_assoc, ← pow_succ']
          rw [← hm, ← hstep, ih]
      ext j
      by_cases hj2k : j < 2 * k
      · by_cases hj_top : j = 2 * k - 1
        · subst hj_top; exact htop
        · have hjn : j < n := by dsimp only [n]; omega
          let Oj : {O // O ∈ Orbs} := ⟨mulTwoOrbit n j, horb_mem j hjn⟩
          have hne : Oj.val.Nonempty := ⟨j, mem_mulTwoOrbit_self (by dsimp only [n]; omega) hjn⟩
          have hmin_mem : Oj.val.min' hne ∈ mulTwoOrbit n j := Finset.min'_mem _ hne
          have hfeq := congrFun hfun Oj
          simp only [hne, ↓reduceDIte] at hfeq
          rw [← hconst_orb hc1 j hjn _ hmin_mem, ← hconst_orb hc2 j hjn _ hmin_mem, hfeq]
      · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_polySpace_iff.mp hfm1)
              (by exact_mod_cast (by omega : 2 * k ≤ j))),
            coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_polySpace_iff.mp hfm2)
              (by exact_mod_cast (by omega : 2 * k ≤ j)))]
    · intro ⟨cTop, g⟩ _
      let f : F2Poly := Polynomial.monomial (2 * k - 1) cTop +
        ∑ j ∈ Finset.range n,
          if hjn : j < n then Polynomial.monomial j (g ⟨mulTwoOrbit n j, horb_mem j hjn⟩) else 0
      have hf_coeff_lt : ∀ (j : ℕ) (hjn : j < n),
          f.coeff j = g ⟨mulTwoOrbit n j, horb_mem j hjn⟩ := by
        intro j hjn
        have hne_top : 2 * k - 1 ≠ j := by
          have hn_def : n = 2 * k - 1 := rfl
          omega
        dsimp only [f]
        rw [Polynomial.coeff_add, finset_sum_coeff, Finset.sum_eq_single j]
        · simp [coeff_monomial, hne_top, hjn]
        · intro i hi hij
          rw [Finset.mem_range] at hi
          simp [hi, coeff_monomial, hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hjn))
      have hf_coeff_top : f.coeff (2 * k - 1) = cTop := by
        dsimp only [f]
        rw [Polynomial.coeff_add, finset_sum_coeff]
        have htop_mono : (Polynomial.monomial (2 * k - 1) cTop).coeff (2 * k - 1) = cTop := by
          simp [coeff_monomial]
        have hz : ∑ i ∈ Finset.range n,
            (if hin : i < n then Polynomial.monomial i (g ⟨mulTwoOrbit n i, horb_mem i hin⟩)
             else 0).coeff (2 * k - 1) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hne_i : i ≠ 2 * k - 1 := by
            have hn_def : n = 2 * k - 1 := rfl
            omega
          simp [hi, coeff_monomial, hne_i]
        rw [htop_mono, hz, add_zero]
      have hf_mem_2k : f ∈ polySpace (2 * k) := by
        rw [mem_polySpace_iff]
        dsimp only [f]
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.degree_monomial_le (2 * k - 1) cTop)
            (WithBot.coe_lt_coe.mpr (by omega : 2 * k - 1 < 2 * k))
        · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * k))).mpr fun i hi => ?_
          rw [Finset.mem_range] at hi
          simp only [hi, ↓reduceDIte]
          have hi2k : i < 2 * k := by
            have hn_def : n = 2 * k - 1 := rfl
            omega
          exact lt_of_le_of_lt (Polynomial.degree_monomial_le i _)
            (WithBot.coe_lt_coe.mpr hi2k)
      have hf_in : f ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k) := by
        rw [hmem_iff]
        refine ⟨hf_mem_2k, fun j hjn => ?_⟩
        have h2j : (2 * j) % n < n := Nat.mod_lt _ (by dsimp only [n]; omega)
        rw [hf_coeff_lt j hjn, hf_coeff_lt _ h2j]
        have horb_eq : mulTwoOrbit n ((2 * j) % n) = mulTwoOrbit n j :=
          mulTwoOrbit_eq_of_mem hn_odd hjn
            (mulTwoOrbit_closed hn_odd (mem_mulTwoOrbit_self (by dsimp only [n]; omega) hjn))
        congr 1
        exact Subtype.ext horb_eq.symm
      refine ⟨f, hf_in, Prod.ext hf_coeff_top (funext fun O => ?_)⟩
      rcases Finset.mem_image.mp O.property with ⟨x, hx, hx_eq⟩
      rw [Finset.mem_range] at hx
      have hne : O.val.Nonempty := by
        rw [← hx_eq]
        exact ⟨x, mem_mulTwoOrbit_self (by dsimp only [n]; omega) hx⟩
      simp only [hne, ↓reduceDIte]
      have hsub_orb : O.val ⊆ mulTwoOrbit n x := by rw [hx_eq]
      have hmin_mem : O.val.min' hne ∈ mulTwoOrbit n x := hsub_orb (Finset.min'_mem _ hne)
      have hmin_lt : O.val.min' hne < n := by
        unfold mulTwoOrbit at hmin_mem
        rcases Finset.mem_image.mp hmin_mem with ⟨t, _, hteq⟩
        rw [← hteq]; exact Nat.mod_lt _ (by dsimp only [n]; omega)
      rw [hf_coeff_lt _ hmin_lt]
      congr 1
      exact Subtype.ext ((mulTwoOrbit_eq_of_mem hn_odd hx hmin_mem).trans hx_eq)
  have hfinrank : Module.finrank F2 (cartierSubmodule Q₀ (2 * k) 1 (X ^ k)) =
      1 + Orbs.card := by
    rw [card_cartierSubspace_eq_two_pow_finrank] at hcard_eq
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard_eq
  refine ⟨hfinrank, ?_⟩
  intro r hr hnr
  rw [hfinrank]
  have hnr' : n = 2 ^ r - 1 := hnr
  have h2r_ge : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hn_gt1 : 1 < n := by rw [hnr']; omega
  have horb_card_le : ∀ O ∈ Orbs, O.card ≤ r := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
    have hsub_r : mulTwoOrbit n x ⊆ (Finset.range r).image (fun t => (2 ^ t * x) % n) := by
      intro y hy
      unfold mulTwoOrbit at hy
      rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      rw [Finset.mem_image]
      refine ⟨t % r, Finset.mem_range.mpr (Nat.mod_lt t (by omega : 0 < r)), ?_⟩
      have h2r_mod : 2 ^ r % n = 1 := by
        have h1 : 2 ^ r = 1 + n := by rw [hnr']; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hn_gt1]
      have hpow_qr : ∀ q : ℕ, (2 ^ (r * q)) % n = 1 := by
        intro q
        induction q with
        | zero =>
          rw [mul_zero, pow_zero, Nat.mod_eq_of_lt hn_gt1]
        | succ q ih =>
          rw [show r * (q + 1) = r * q + r by ring, pow_add, Nat.mul_mod, ih, h2r_mod,
            one_mul, Nat.mod_eq_of_lt hn_gt1]
      have ht_div : t = r * (t / r) + t % r := (Nat.div_add_mod t r).symm
      calc (2 ^ (t % r) * x) % n
          = (1 * (2 ^ (t % r) * x)) % n := by rw [one_mul]
        _ = (((2 ^ (r * (t / r))) % n) * (2 ^ (t % r) * x)) % n := by rw [hpow_qr (t / r)]
        _ = (2 ^ (r * (t / r)) * (2 ^ (t % r) * x)) % n := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (2 ^ t * x) % n := by rw [← mul_assoc, ← pow_add, ← ht_div]
    calc (mulTwoOrbit n x).card
        ≤ ((Finset.range r).image (fun t => (2 ^ t * x) % n)).card := Finset.card_le_card hsub_r
      _ ≤ (Finset.range r).card := Finset.card_image_le
      _ = r := Finset.card_range r
  have hcover : Finset.range n ⊆ Orbs.biUnion id := by
    intro x hx
    rw [Finset.mem_biUnion]
    have hxn : x < n := Finset.mem_range.mp hx
    exact ⟨mulTwoOrbit n x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      mem_mulTwoOrbit_self (by omega) hxn⟩
  have hn_le : n ≤ Orbs.card * r := by
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ ≤ (Orbs.biUnion id).card := Finset.card_le_card hcover
      _ ≤ ∑ O ∈ Orbs, O.card := Finset.card_biUnion_le
      _ ≤ ∑ _O ∈ Orbs, r := Finset.sum_le_sum fun O hO => horb_card_le O hO
      _ = Orbs.card * r := by rw [Finset.sum_const, smul_eq_mul]
  rw [hnr'] at hn_le
  have hdiv : (2 ^ r - 1) / r ≤ Orbs.card := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hn_le)
  omega

open Classical in
/-- **Theorem 1.1(ii) (`thm:ramified-square`, Equation (1.9)):**
For every `m ≥ 3`, every `Q₀ ∈ 𝒫_m`, every `1 ≤ m' ≤ m`, and every `S ⊆ ℳ_{m'}'`,
`E_{+, 4}^{mod Q₀^2}(S̄) ≤ 24 · 2^{(7 / 3) m'}` and
`2^{-2m} ∑_{b ∈ 𝒫_{< 2m}} |S^{(m')}(Q₀^2; b)|^4 = E_{+, 4}^{mod Q₀^2}(ℳ_{m'}'̄) ≤ 24 · 2^{(7/3)m'}`.
-/
theorem thm_1_1_ii_ramified_seven_thirds_bound {m m' : ℕ} {Q₀ : F2Poly}
    (hm : 3 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m) (hQ : Q₀ ∈ primeShell m) :
    (∀ S : Finset F2Poly, S ⊆ coprimeMonicShell m' (Q₀ ^ 2) →
      (modReciprocalEnergy (Q₀ ^ 2) S 4 : ℝ) ≤
        24 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ))) ∧
    ((1 : ℝ) / (2 : ℝ) ^ (2 * m)) *
        ∑ b ∈ polySpace (2 * m), |kloostermanSumBare m' (Q₀ ^ 2) b| ^ 4 =
      (modReciprocalEnergy (Q₀ ^ 2) (coprimeMonicShell m' (Q₀ ^ 2)) 4 : ℝ) ∧
    (modReciprocalEnergy (Q₀ ^ 2) (coprimeMonicShell m' (Q₀ ^ 2)) 4 : ℝ) ≤
      24 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
  obtain ⟨hQ_mon, hQ_deg, _⟩ := mem_primeShell_iff.mp hQ
  have hM_sh : Q₀ ^ 2 ∈ monicShell (2 * m) := by
    rw [mem_monicShell_iff]
    exact ⟨hQ_mon.pow 2, by rw [sq, natDegree_mul hQ_mon.ne_zero hQ_mon.ne_zero, hQ_deg]; omega⟩
  have hmain : ∀ S : Finset F2Poly, S ⊆ coprimeMonicShell m' (Q₀ ^ 2) →
      (modReciprocalEnergy (Q₀ ^ 2) S 4 : ℝ) ≤
        24 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
    intro S hS
    have hS_card : S.card ≤ 2 ^ m' := by
      calc S.card ≤ (coprimeMonicShell m' (Q₀ ^ 2)).card := Finset.card_le_card hS
        _ ≤ (monicShell m').card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m' := card_monicShell m'
    by_cases hm'3_le : m' ≤ 3
    · let Coll := (Fintype.piFinset (fun _ : Fin 4 => S)).filter
        (fun z => Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z i) (Q₀ ^ 2))
      let Tri := Fintype.piFinset (fun _ : Fin 3 => S)
      have hColl_le : Coll.card ≤ S.card ^ 3 := by
        have hTri : Tri.card = S.card ^ 3 := by
          dsimp only [Tri]; rw [Fintype.card_piFinset, Finset.prod_const]; simp
        rw [← hTri]
        refine Finset.card_le_card_of_injOn (fun z (i : Fin 3) => z i.castSucc) ?_ ?_
        · intro z hz
          simp only [Coll, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hz
          simp only [Tri, Finset.mem_coe, Fintype.mem_piFinset]
          exact fun i => hz.1 i.castSucc
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Coll, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hz₁ hz₂
          have h0 : z₁ 0 = z₂ 0 := congrFun heq 0
          have h1 : z₁ 1 = z₂ 1 := congrFun heq 1
          have h2 : z₁ 2 = z₂ 2 := congrFun heq 2
          have hdiv3 : Q₀ ^ 2 ∣ modInv (z₁ 3) (Q₀ ^ 2) + modInv (z₂ 3) (Q₀ ^ 2) := by
            have hs := dvd_add hz₁.2 hz₂.2
            rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2] at hs
            have hc : (modInv (z₂ 0) (Q₀ ^ 2) + modInv (z₂ 1) (Q₀ ^ 2) +
                modInv (z₂ 2) (Q₀ ^ 2) + modInv (z₁ 3) (Q₀ ^ 2)) +
                (modInv (z₂ 0) (Q₀ ^ 2) + modInv (z₂ 1) (Q₀ ^ 2) +
                modInv (z₂ 2) (Q₀ ^ 2) + modInv (z₂ 3) (Q₀ ^ 2)) =
                (modInv (z₁ 3) (Q₀ ^ 2) + modInv (z₂ 3) (Q₀ ^ 2)) +
                (modInv (z₂ 0) (Q₀ ^ 2) + modInv (z₂ 0) (Q₀ ^ 2)) +
                (modInv (z₂ 1) (Q₀ ^ 2) + modInv (z₂ 1) (Q₀ ^ 2)) +
                (modInv (z₂ 2) (Q₀ ^ 2) + modInv (z₂ 2) (Q₀ ^ 2)) := by ring
            rwa [hc, poly_add_self, poly_add_self, poly_add_self, add_zero, add_zero, add_zero]
              at hs
          have h3 : z₁ 3 = z₂ 3 :=
            eq_of_modInv_congr_monicShell (by omega) hmm' hM_sh (hS (hz₁.1 3)) (hS (hz₂.1 3)) hdiv3
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
          · exact h3
      have hEnat : modReciprocalEnergy (Q₀ ^ 2) S 4 ≤ 2 ^ (3 * m') := by
        calc modReciprocalEnergy (Q₀ ^ 2) S 4 = Coll.card := rfl
          _ ≤ S.card ^ 3 := hColl_le
          _ ≤ (2 ^ m') ^ 3 := Nat.pow_le_pow_left hS_card 3
          _ = 2 ^ (3 * m') := by rw [← pow_mul, mul_comm]
      have hreal : ((2 ^ (3 * m') : ℕ) : ℝ) ≤ 24 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        have h1 : (2 : ℝ) ^ ((3 * m' : ℕ) : ℝ) =
            (2 : ℝ) ^ ((2 / 3 : ℝ) * (m' : ℝ)) * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 : (2 : ℝ) ^ ((2 / 3 : ℝ) * (m' : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (m' : ℝ) ≤ 3 := by exact_mod_cast hm'3_le
            linarith)
        norm_num at h2 ⊢
        linarith
      exact le_trans (by exact_mod_cast hEnat) hreal
    · have hm'3 : 3 < m' := not_le.mp hm'3_le
      let Coll := (Fintype.piFinset (fun _ : Fin 4 => S)).filter
        (fun z => Q₀ ^ 2 ∣ ∑ i : Fin 4, modInv (z i) (Q₀ ^ 2))
      let Diag := Coll.filter (fun z => IsDiagonal4 (z 0) (z 1) (z 2) (z 3))
      let OffDiag := Coll.filter (fun z => ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3))
      have hsplit : Coll.card = Diag.card + OffDiag.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hDiag_le : Diag.card ≤ 3 * 2 ^ (2 * m') := by
        have hsub : Diag ⊆ diagonalQuadruples S := by
          intro z hz
          simp only [Diag, Coll, mem_diagonalQuadruples_iff, Finset.mem_filter] at hz ⊢
          exact ⟨hz.1.1, hz.2⟩
        calc Diag.card ≤ (diagonalQuadruples S).card := Finset.card_le_card hsub
          _ = 3 * S.card ^ 2 - 2 * S.card := card_diagonalQuadruples S
          _ ≤ 3 * S.card ^ 2 := Nat.sub_le _ _
          _ ≤ 3 * (2 ^ m') ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hS_card 2)
          _ = 3 * 2 ^ (2 * m') := by rw [← pow_mul, mul_comm m' 2]
      have hOff_le : OffDiag.card ≤ (cartierDivisibleLocus Q₀ m').card :=
        (lemma_3_1_i_offDiagonal_inj_and_bijection (by omega) hm'1 hmm' hQ).1 S hS
      let Loc := cartierDivisibleLocus Q₀ m'
      let Loc0 := cartierDivisibleM2Zero Q₀ m'
      let LocNz := Loc.filter (fun t => cartierMinor2 t.1 t.2.1 ≠ 0)
      have hLoc_split : Loc.card = Loc0.card + LocNz.card :=
        (Finset.card_filter_add_card_filter_not _).symm
      obtain ⟨hLoc0_le, hcramer⟩ :=
        lemma_3_1_ii_M2_zero_and_cramer_subspace (by omega) hm'1 hmm' hQ
      let Pairs := polySpace m' ×ˢ polySpace m'
      have hLocNz_le : LocNz.card ≤ 2 ^ (2 * m') * 2 ^ ((m' + 13) / 3) := by
        have hpart : LocNz.card =
            ∑ p ∈ LocNz.image (fun t => (t.1, t.2.1)),
              (LocNz.filter (fun t => (t.1, t.2.1) = p)).card :=
          Finset.card_eq_sum_card_image _ _
        have hfib_le : ∀ p ∈ LocNz.image (fun t => (t.1, t.2.1)),
            (LocNz.filter (fun t => (t.1, t.2.1) = p)).card ≤ 2 ^ ((m' + 13) / 3) := by
          intro ⟨u, d⟩ hp
          rcases Finset.mem_image.mp hp with ⟨t₀, ht₀, _⟩
          simp only [LocNz, Finset.mem_filter] at ht₀
          let invM2 := modInv (cartierMinor2 u d) Q₀
          let Λ₀ := (cartierMinor0 u d * invM2) %ₘ Q₀
          let Λ₁ := (cartierMinor1 u d * invM2) %ₘ Q₀
          refine le_trans (Finset.card_le_card_of_injOn (fun t => t.2.2) ?_ ?_)
            (card_cartierSubspace_le hm hm'1 hmm' hQ (Λ₀ := Λ₀) (Λ₁ := Λ₁))
          · intro ⟨u', d', h'⟩ ht
            simp only [Finset.mem_coe, LocNz, Finset.mem_filter, Prod.mk.injEq] at ht
            obtain ⟨⟨ht_loc, hm2⟩, rfl, rfl⟩ := ht
            exact (hcramer (u', d', h') ht_loc hm2).2.2.2.2.1
          · intro ⟨u1, d1, h1⟩ ht1 ⟨u2, d2, h2⟩ ht2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at ht1 ht2
            dsimp only at heq
            rw [ht1.2.1, ht2.2.1, ht1.2.2, ht2.2.2, heq]
        have himg_sub : LocNz.image (fun t => (t.1, t.2.1)) ⊆ Pairs := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨⟨u, d, h⟩, ht, rfl⟩
          simp only [LocNz, Loc, cartierDivisibleLocus, Finset.mem_filter,
            Finset.mem_product] at ht
          exact Finset.mem_product.mpr ⟨ht.1.1.1, ht.1.1.2.1⟩
        calc LocNz.card
            = ∑ p ∈ LocNz.image (fun t => (t.1, t.2.1)),
                (LocNz.filter (fun t => (t.1, t.2.1) = p)).card := hpart
          _ ≤ ∑ _p ∈ LocNz.image (fun t => (t.1, t.2.1)), 2 ^ ((m' + 13) / 3) :=
              Finset.sum_le_sum hfib_le
          _ = (LocNz.image (fun t => (t.1, t.2.1))).card * 2 ^ ((m' + 13) / 3) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Pairs.card * 2 ^ ((m' + 13) / 3) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card himg_sub)
          _ = 2 ^ (2 * m') * 2 ^ ((m' + 13) / 3) := by
              dsimp only [Pairs]
              rw [Finset.card_product, card_polySpace, ← pow_add, ← two_mul]
      have hEnat : modReciprocalEnergy (Q₀ ^ 2) S 4 ≤
          5 * 2 ^ (2 * m') + 2 ^ (2 * m') * 2 ^ ((m' + 13) / 3) := by
        calc modReciprocalEnergy (Q₀ ^ 2) S 4
            = Coll.card := rfl
          _ = Diag.card + OffDiag.card := hsplit
          _ ≤ 3 * 2 ^ (2 * m') + Loc.card := Nat.add_le_add hDiag_le hOff_le
          _ = 3 * 2 ^ (2 * m') + (Loc0.card + LocNz.card) := by rw [hLoc_split]
          _ ≤ 3 * 2 ^ (2 * m') + (2 * 2 ^ (2 * m') + 2 ^ (2 * m') * 2 ^ ((m' + 13) / 3)) :=
              Nat.add_le_add_left (Nat.add_le_add hLoc0_le hLocNz_le) _
          _ = 5 * 2 ^ (2 * m') + 2 ^ (2 * m') * 2 ^ ((m' + 13) / 3) := by ring
      have hreal : ((5 * 2 ^ (2 * m') + 2 ^ (2 * m') * 2 ^ ((m' + 13) / 3) : ℕ) : ℝ) ≤
          24 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
        push_cast
        have ht1 : (2 : ℝ) ^ (2 * m') ≤
            (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm4 : (4 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'3
          push_cast; linarith
        have ht2 : (2 : ℝ) ^ (2 * m') * (2 : ℝ) ^ ((m' + 13) / 3) ≤
            (2 : ℝ) ^ (13 / 3 : ℝ) * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hdiv_le : (((m' + 13) / 3 : ℕ) : ℝ) ≤ ((m' : ℝ) + 13) / 3 := by
            have hmul : 3 * ((m' + 13) / 3) ≤ m' + 13 := Nat.mul_div_le (m' + 13) 3
            have hmul_r : (3 : ℝ) * (((m' + 13) / 3 : ℕ) : ℝ) ≤ (m' : ℝ) + 13 := by
              exact_mod_cast hmul
            linarith
          push_cast at hdiv_le ⊢
          linarith
        have hconst : 5 * (2 : ℝ) ^ (-(4 / 3 : ℝ)) + (2 : ℝ) ^ (13 / 3 : ℝ) ≤ 24 := by
          have hc1 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ 2 / 5 := by
            have hpow3 : ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                show -(4 / 3 : ℝ) * (3 : ℕ) = -4 by norm_num]
              have h2m4 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
                rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg (by norm_num),
                  Real.rpow_natCast]; norm_num
              rw [h2m4]; norm_num
            exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp
              hpow3
          have hc2 : (2 : ℝ) ^ (13 / 3 : ℝ) ≤ 22 := by
            have hpow3 : ((2 : ℝ) ^ (13 / 3 : ℝ)) ^ 3 ≤ (22 : ℝ) ^ 3 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                show (13 / 3 : ℝ) * (3 : ℕ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
              norm_num
            exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp
              hpow3
          linarith
        calc 5 * (2 : ℝ) ^ (2 * m') + (2 : ℝ) ^ (2 * m') * (2 : ℝ) ^ ((m' + 13) / 3)
            ≤ 5 * ((2 : ℝ) ^ (-(4 / 3 : ℝ)) * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ))) +
                (2 : ℝ) ^ (13 / 3 : ℝ) * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by
                  linarith
          _ = (5 * (2 : ℝ) ^ (-(4 / 3 : ℝ)) + (2 : ℝ) ^ (13 / 3 : ℝ)) *
                (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) := by ring
          _ ≤ 24 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m' : ℝ)) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
      exact le_trans (by exact_mod_cast hEnat) hreal
  refine ⟨hmain, fourth_moment_kloosterman_eq_energy (by omega) hM_sh,
    hmain (coprimeMonicShell m' (Q₀ ^ 2)) (Finset.Subset.refl _)⟩

end F2CriticalReciprocalEnergy
