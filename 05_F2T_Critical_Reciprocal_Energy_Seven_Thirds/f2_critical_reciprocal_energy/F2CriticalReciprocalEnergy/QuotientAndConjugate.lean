module

public import F2CriticalReciprocalEnergy.RamifiedPrimeSquare

/-!
# Quotient Determinant Structure, Second-Moment Disjointness, and Conjugate Semiprimes

This module formalizes Section 6 (**Proposition 1.4**, `prop:quotient-conjugate`) of
`paper_f2_critical_reciprocal_energy.tex`:

* **Proposition 1.4(i)** (`prop_1_4_i_quotient_det_and_second_moment`):
  - non-degeneracy `M₂(u, δ) = 0 ↔ u = δ` on `𝒲_{m'}(λ₀, λ₁) \ {0}`;
  - pairwise disjointness of distinct nonzero pairs across subspaces `𝒲_{m'}(λ₀, λ₁)` and the
    global second-moment cap (**Equation (1.18)**):
    `∑_{(λ₀, λ₁)} (|𝒲_{m'}(λ₀, λ₁)| - 1)(|𝒲_{m'}(λ₀, λ₁)| - 2)`
    `≤ (2^{m'} - 1)(2^{m'} - 2) < 2^{2 m'}`;
  - quotient degree bound `deg c_f ≤ ⌊(m' - 1) / 2⌋ - 1` (`c_f ∈ 𝒫_{< ⌊(m' - 1) / 2⌋}`) and exact
    quotient determinant decomposition (**Equation (1.19)**):
    `D(u, δ, h) = Q₀ (c_u M₂(δ, h) + c_δ M₂(u, h) + c_h M₂(u, δ))`.
* **Proposition 1.4(ii)** (`asConjFieldBij`, `prop_1_4_ii_odd_deg_ne_comp_X_add_one`, and
  `prop_1_4_ii_artin_schreier_conjugate_semiprime`):
  - automatic non-self-conjugacy `q₁(T + 1) ≠ q₁(T)` for all `q₁ ∈ 𝒫_m` when `m` is odd;
  - single-field trace collapse (**Equation (1.20)**) for `S^{(m)}(q₁ q₂; a)` on Artin–Schreier
    conjugate balanced semiprimes `M = q₁(T) q₁(T + 1)`;
  - existence and uniqueness of the linearized polynomial
    `L_{q₁}(u) = ∑_{j = 0}^{m - 1} c_j u^{2^j}` representing `r(α) ↦ r(α + 1)` on `𝔽_{2^m}`,
    together with the exponential Frobenius degree lower bound
    `deg_u L_{q₁}(u) ≥ 2^{⌈m / 2⌉ - 1}` (**Equation (1.21)**).
-/

@[expose] public section

open Polynomial F2ShortKloosterman F2PrimeShellKloosterman

set_option linter.longDeclaration false

namespace F2CriticalReciprocalEnergy

/-! ## Section 6.1: Quotient Determinant Decomposition and Second-Moment Cap (Proposition 1.4(i)) -/

private theorem natDeg_lt_of_polySpace_nz {k : ℕ} {f : F2Poly}
    (hf : f ∈ polySpace k) (hnz : f ≠ 0) : f.natDegree < k := by
  rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hnz] at hf
  exact Nat.cast_lt.mp hf

private theorem natDeg_polyEvenPart_lt_of_polySpace {m' : ℕ} {f : F2Poly}
    (hm' : 1 ≤ m') (hf : f ∈ polySpace m') :
    polyEvenPart f ∈ polySpace ((m' + 1) / 2) := by
  rw [mem_polySpace_iff]
  by_cases hz : polyEvenPart f = 0
  · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
  · refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_
    rw [coeff_polyEvenPart]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm' hf) (by omega))

private theorem natDeg_polyOddPart_lt_of_polySpace {m' : ℕ} {f : F2Poly}
    (hm' : 1 ≤ m') (hf : f ∈ polySpace m') :
    polyOddPart f ∈ polySpace (m' / 2) := by
  rw [mem_polySpace_iff]
  by_cases hz : polyOddPart f = 0
  · rw [hz, degree_zero]; exact WithBot.bot_lt_coe _
  · refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_
    rw [coeff_polyOddPart]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_lt_of_le (natDegree_lt_of_mem_polySpace hm' hf) (by omega))

private theorem card_ordered_distinct_nonzero_pairs {W : Finset F2Poly}
    (h0 : (0 : F2Poly) ∈ W) :
    ((((W.erase 0) ×ˢ (W.erase 0)).filter (fun q => ¬ q.1 = q.2))).card =
      (W.card - 1) * (W.card - 2) := by
  classical
  let W' := W.erase 0
  let N := W'.card
  have hN_eq : N = W.card - 1 := Finset.card_erase_of_mem h0
  let Diag := (W' ×ˢ W').filter (fun q => q.1 = q.2)
  let Off := (W' ×ˢ W').filter (fun q => ¬ q.1 = q.2)
  have hsplit : Diag.card + Off.card = N * N := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_product]
  have hDiag_eq : Diag = W'.image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [Diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨x, hx, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hx, hx⟩, rfl⟩
  have hDiag_card : Diag.card = N := by
    rw [hDiag_eq]
    exact Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)
  change Off.card = (W.card - 1) * (W.card - 2)
  have hW_ge1 : 1 ≤ W.card := Finset.card_pos.mpr ⟨0, h0⟩
  by_cases hN0 : N = 0
  · have hW1 : W.card = 1 := by omega
    rw [hDiag_card, hN0] at hsplit
    rw [hW1]; omega
  · have hN1 : 1 ≤ N := by omega
    have hsub2 : W.card - 2 = N - 1 := by omega
    rw [← hN_eq, hsub2]
    rw [hDiag_card] at hsplit
    rcases Nat.exists_eq_add_of_le hN1 with ⟨t, hNt⟩
    rw [hNt] at hsplit ⊢
    rw [show 1 + t - 1 = t by omega]
    have hmul : (1 + t) * (1 + t) = (1 + t) + (1 + t) * t := by ring
    omega

open Classical in
/-- **Proposition 1.4(i) (`prop:quotient-conjugate`, Equations (1.18)–(1.19)):**
For `m ≥ 2`, `1 ≤ m' ≤ m`, and `Q₀ ∈ 𝒫_m`:
1. On `cartierSubspace Q₀ m' Λ₀ Λ₁ \ {0}`, `cartierMinor2 u δ = 0 ↔ u = δ`;
2. Any two distinct nonzero polynomials `u ≠ δ ∈ 𝒫_{< m'} \ {0}` lie simultaneously in
   `cartierSubspace Q₀ m' Λ₀ Λ₁` for at most one canonical pair `(Λ₀, Λ₁) ∈ (𝒫_{< m})^2`;
3. Global second-moment cap (**Equation (1.18)**):
   `∑_{(Λ₀, Λ₁) ∈ (𝒫_{< m})^2} (|𝒲_{m'}(Λ₀, Λ₁)| - 1)(|𝒲_{m'}(Λ₀, Λ₁)| - 2)`
   `≤ (2^{m'} - 1)(2^{m'} - 2) < 2^{2 m'}`;
4. For `Λ₀, Λ₁ ∈ 𝒫_{< m}` and `f ∈ cartierSubspace Q₀ m' Λ₀ Λ₁`, the exact quotient
   `c_f := (f + Λ₀ f₀ + Λ₁ f₁) /ₘ Q₀` satisfies `f + Λ₀ f₀ + Λ₁ f₁ = c_f Q₀` and
   `c_f ∈ 𝒫_{< ⌊(m' - 1) / 2⌋}`; moreover, for any `u, δ, h, c_u, c_δ, c_h ∈ 𝔽₂[T]` satisfying
   `u + Λ₀ u₀ + Λ₁ u₁ = c_u Q₀`, `δ + Λ₀ δ₀ + Λ₁ δ₁ = c_δ Q₀`, and `h + Λ₀ h₀ + Λ₁ h₁ = c_h Q₀`,
   one has (**Equation (1.19)**):
   `D(u, δ, h) = Q₀ (c_u M₂(δ, h) + c_δ M₂(u, h) + c_h M₂(u, δ))`. -/
theorem prop_1_4_i_quotient_det_and_second_moment {m m' : ℕ} {Q₀ : F2Poly}
    (hm : 2 ≤ m) (hm'1 : 1 ≤ m') (hm'm : m' ≤ m) (hQ : Q₀ ∈ primeShell m) :
    (∀ Λ₀ Λ₁ : F2Poly,
      ∀ u ∈ (cartierSubspace Q₀ m' Λ₀ Λ₁).erase 0,
      ∀ d ∈ (cartierSubspace Q₀ m' Λ₀ Λ₁).erase 0,
      (cartierMinor2 u d = 0 ↔ u = d)) ∧
    (∀ u ∈ (polySpace m').erase 0, ∀ d ∈ (polySpace m').erase 0, u ≠ d →
      ∀ Λ₀ ∈ polySpace m, ∀ Λ₁ ∈ polySpace m,
      ∀ Λ₀' ∈ polySpace m, ∀ Λ₁' ∈ polySpace m,
      u ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ → d ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ →
      u ∈ cartierSubspace Q₀ m' Λ₀' Λ₁' → d ∈ cartierSubspace Q₀ m' Λ₀' Λ₁' →
      Λ₀ = Λ₀' ∧ Λ₁ = Λ₁') ∧
    (∑ p ∈ polySpace m ×ˢ polySpace m,
        ((cartierSubspace Q₀ m' p.1 p.2).card - 1) *
          ((cartierSubspace Q₀ m' p.1 p.2).card - 2) ≤
      (2 ^ m' - 1) * (2 ^ m' - 2) ∧
      (2 ^ m' - 1) * (2 ^ m' - 2) < 2 ^ (2 * m')) ∧
    (∀ Λ₀ ∈ polySpace m, ∀ Λ₁ ∈ polySpace m,
      ∀ f ∈ cartierSubspace Q₀ m' Λ₀ Λ₁,
      let cf := (f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) /ₘ Q₀
      f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f = cf * Q₀ ∧
      cf ∈ polySpace ((m' - 1) / 2)) ∧
    (∀ Λ₀ Λ₁ u d h cu cd ch : F2Poly,
      u + Λ₀ * polyEvenPart u + Λ₁ * polyOddPart u = cu * Q₀ →
      d + Λ₀ * polyEvenPart d + Λ₁ * polyOddPart d = cd * Q₀ →
      h + Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h = ch * Q₀ →
      cartierDet3 u d h =
        Q₀ * (cu * cartierMinor2 d h + cd * cartierMinor2 u h + ch * cartierMinor2 u d)) := by
  obtain ⟨hQ_mon, hQ_deg, hQ_irr⟩ := mem_primeShell_iff.mp hQ
  have hsub_m : polySpace m' ⊆ polySpace m := by
    intro f hf
    rw [mem_polySpace_iff] at hf ⊢
    exact lt_of_lt_of_le hf (Nat.cast_le.mpr hm'm)
  have hcop_of_m : ∀ {f : F2Poly}, f ∈ polySpace m → f ≠ 0 → IsCoprime f Q₀ := by
    intro f hfm hfnz
    refine (hQ_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd hfnz
    have hlt := natDeg_lt_of_polySpace_nz hfm hfnz
    omega
  -- Part 1: `M₂(u, δ) = 0 ↔ u = δ` on `cartierSubspace Q₀ m' Λ₀ Λ₁ \ {0}`:
  have hm2_iff : ∀ Λ₀ Λ₁ : F2Poly,
      ∀ u ∈ (cartierSubspace Q₀ m' Λ₀ Λ₁).erase 0,
      ∀ d ∈ (cartierSubspace Q₀ m' Λ₀ Λ₁).erase 0,
      (cartierMinor2 u d = 0 ↔ u = d) := by
    intro Λ₀ Λ₁ u hu d hd
    simp only [cartierSubspace, Finset.mem_erase, Finset.mem_filter] at hu hd
    obtain ⟨hu0, hu_sp, hu_dvd⟩ := hu
    obtain ⟨hd0, hd_sp, hd_dvd⟩ := hd
    constructor
    · intro hm2
      let u₀ := polyEvenPart u
      let u₁ := polyOddPart u
      let d₀ := polyEvenPart d
      let d₁ := polyOddPart d
      have hrel : d₁ * u₀ = d₀ * u₁ := (poly_add_eq_zero_iff _ _).mp hm2
      have hsq0 : u * d₀ ^ 2 = d * u₀ ^ 2 := by
        calc u * d₀ ^ 2 = (u₀ ^ 2 + X * u₁ ^ 2) * d₀ ^ 2 := by
              dsimp only [u₀, u₁]; rw [polyEvenOdd_decomp u]
          _ = u₀ ^ 2 * d₀ ^ 2 + X * (d₀ * u₁) ^ 2 := by ring
          _ = u₀ ^ 2 * d₀ ^ 2 + X * (d₁ * u₀) ^ 2 := by rw [hrel]
          _ = (d₀ ^ 2 + X * d₁ ^ 2) * u₀ ^ 2 := by ring
          _ = d * u₀ ^ 2 := by dsimp only [d₀, d₁]; rw [polyEvenOdd_decomp d]
      have hsq1 : u * d₁ ^ 2 = d * u₁ ^ 2 := by
        calc u * d₁ ^ 2 = (u₀ ^ 2 + X * u₁ ^ 2) * d₁ ^ 2 := by
              dsimp only [u₀, u₁]; rw [polyEvenOdd_decomp u]
          _ = (d₁ * u₀) ^ 2 + X * u₁ ^ 2 * d₁ ^ 2 := by ring
          _ = (d₀ * u₁) ^ 2 + X * u₁ ^ 2 * d₁ ^ 2 := by rw [hrel]
          _ = (d₀ ^ 2 + X * d₁ ^ 2) * u₁ ^ 2 := by ring
          _ = d * u₁ ^ 2 := by dsimp only [d₀, d₁]; rw [polyEvenOdd_decomp d]
      have hdvd_lin0 : Q₀ ∣ u * d₀ + d * u₀ := by
        have hs := dvd_add (dvd_mul_of_dvd_right hu_dvd d₀) (dvd_mul_of_dvd_right hd_dvd u₀)
        change Q₀ ∣ d₀ * (u + Λ₀ * u₀ + Λ₁ * u₁) + u₀ * (d + Λ₀ * d₀ + Λ₁ * d₁) at hs
        have hc : d₀ * (u + Λ₀ * u₀ + Λ₁ * u₁) + u₀ * (d + Λ₀ * d₀ + Λ₁ * d₁) =
            (u * d₀ + d * u₀) + Λ₁ * (d₁ * u₀ + d₀ * u₁) +
            (Λ₀ * u₀ * d₀ + Λ₀ * u₀ * d₀) := by ring
        rw [hc, poly_add_self, add_zero] at hs
        change Q₀ ∣ (u * d₀ + d * u₀) + Λ₁ * cartierMinor2 u d at hs
        rwa [hm2, mul_zero, add_zero] at hs
      have hdvd_lin1 : Q₀ ∣ u * d₁ + d * u₁ := by
        have hs := dvd_add (dvd_mul_of_dvd_right hu_dvd d₁) (dvd_mul_of_dvd_right hd_dvd u₁)
        change Q₀ ∣ d₁ * (u + Λ₀ * u₀ + Λ₁ * u₁) + u₁ * (d + Λ₀ * d₀ + Λ₁ * d₁) at hs
        have hc : d₁ * (u + Λ₀ * u₀ + Λ₁ * u₁) + u₁ * (d + Λ₀ * d₀ + Λ₁ * d₁) =
            (u * d₁ + d * u₁) + Λ₀ * (d₁ * u₀ + d₀ * u₁) +
            (Λ₁ * u₁ * d₁ + Λ₁ * u₁ * d₁) := by ring
        rw [hc, poly_add_self, add_zero] at hs
        change Q₀ ∣ (u * d₁ + d * u₁) + Λ₀ * cartierMinor2 u d at hs
        rwa [hm2, mul_zero, add_zero] at hs
      have hcop_u : IsCoprime u Q₀ := hcop_of_m (hsub_m hu_sp) hu0
      have hd₀_m : d₀ ∈ polySpace m := by
        have h1 : d₀ ∈ polySpace ((m' + 1) / 2) := natDeg_polyEvenPart_lt_of_polySpace hm'1 hd_sp
        rw [mem_polySpace_iff] at h1 ⊢
        exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
      have hu₀_m : u₀ ∈ polySpace m := by
        have h1 : u₀ ∈ polySpace ((m' + 1) / 2) := natDeg_polyEvenPart_lt_of_polySpace hm'1 hu_sp
        rw [mem_polySpace_iff] at h1 ⊢
        exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
      have hd₁_m : d₁ ∈ polySpace m := by
        have h1 : d₁ ∈ polySpace (m' / 2) := natDeg_polyOddPart_lt_of_polySpace hm'1 hd_sp
        rw [mem_polySpace_iff] at h1 ⊢
        exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
      have hu₁_m : u₁ ∈ polySpace m := by
        have h1 : u₁ ∈ polySpace (m' / 2) := natDeg_polyOddPart_lt_of_polySpace hm'1 hu_sp
        rw [mem_polySpace_iff] at h1 ⊢
        exact lt_of_lt_of_le h1 (Nat.cast_le.mpr (by omega))
      by_cases hd₀_nz : d₀ ≠ 0
      · have hcop_d₀ : IsCoprime d₀ Q₀ := hcop_of_m hd₀_m hd₀_nz
        have hmul_u₀ := dvd_mul_of_dvd_left hdvd_lin0 u₀
        have hc : (u * d₀ + d * u₀) * u₀ = u * d₀ * u₀ + d * u₀ ^ 2 := by ring
        rw [hc, ← hsq0, show u * d₀ * u₀ + u * d₀ ^ 2 = (u * d₀) * (u₀ + d₀) by ring] at hmul_u₀
        have hdvd_u0d0 : Q₀ ∣ u₀ + d₀ :=
          (hcop_u.mul_left hcop_d₀).symm.dvd_of_dvd_mul_left hmul_u₀
        have hu0_eq_d0 : u₀ = d₀ := by
          by_contra hne
          have hnz : u₀ + d₀ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
          have hle := Polynomial.natDegree_le_of_dvd hdvd_u0d0 hnz
          have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace hu₀_m hd₀_m) hnz
          omega
        rw [hu0_eq_d0, show u * d₀ + d * d₀ = d₀ * (u + d) by ring] at hdvd_lin0
        have hdvd_ud : Q₀ ∣ u + d := hcop_d₀.symm.dvd_of_dvd_mul_left hdvd_lin0
        by_contra hne
        have hnz : u + d ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
        have hle := Polynomial.natDegree_le_of_dvd hdvd_ud hnz
        have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace (hsub_m hu_sp) (hsub_m hd_sp)) hnz
        omega
      · push Not at hd₀_nz
        have hd₁_nz : d₁ ≠ 0 := by
          intro hz
          apply hd0
          rw [← polyEvenOdd_decomp d]
          change d₀ ^ 2 + X * d₁ ^ 2 = 0
          rw [hd₀_nz, hz]; simp
        have hcop_d₁ : IsCoprime d₁ Q₀ := hcop_of_m hd₁_m hd₁_nz
        have hmul_u₁ := dvd_mul_of_dvd_left hdvd_lin1 u₁
        have hc : (u * d₁ + d * u₁) * u₁ = u * d₁ * u₁ + d * u₁ ^ 2 := by ring
        rw [hc, ← hsq1, show u * d₁ * u₁ + u * d₁ ^ 2 = (u * d₁) * (u₁ + d₁) by ring] at hmul_u₁
        have hdvd_u1d1 : Q₀ ∣ u₁ + d₁ :=
          (hcop_u.mul_left hcop_d₁).symm.dvd_of_dvd_mul_left hmul_u₁
        have hu1_eq_d1 : u₁ = d₁ := by
          by_contra hne
          have hnz : u₁ + d₁ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
          have hle := Polynomial.natDegree_le_of_dvd hdvd_u1d1 hnz
          have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace hu₁_m hd₁_m) hnz
          omega
        rw [hu1_eq_d1, show u * d₁ + d * d₁ = d₁ * (u + d) by ring] at hdvd_lin1
        have hdvd_ud : Q₀ ∣ u + d := hcop_d₁.symm.dvd_of_dvd_mul_left hdvd_lin1
        by_contra hne
        have hnz : u + d ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
        have hle := Polynomial.natDegree_le_of_dvd hdvd_ud hnz
        have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace (hsub_m hu_sp) (hsub_m hd_sp)) hnz
        omega
    · rintro rfl
      unfold cartierMinor2
      rw [mul_comm (polyEvenPart u), poly_add_self]
  -- Part 2: Uniqueness of `(Λ₀, Λ₁) ∈ (polySpace m)^2` containing distinct nonzero `u ≠ d`:
  have huniq_param : ∀ u ∈ (polySpace m').erase 0, ∀ d ∈ (polySpace m').erase 0, u ≠ d →
      ∀ Λ₀ ∈ polySpace m, ∀ Λ₁ ∈ polySpace m,
      ∀ Λ₀' ∈ polySpace m, ∀ Λ₁' ∈ polySpace m,
      u ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ → d ∈ cartierSubspace Q₀ m' Λ₀ Λ₁ →
      u ∈ cartierSubspace Q₀ m' Λ₀' Λ₁' → d ∈ cartierSubspace Q₀ m' Λ₀' Λ₁' →
      Λ₀ = Λ₀' ∧ Λ₁ = Λ₁' := by
    intro u hu_er d hd_er hne Λ₀ hΛ₀ Λ₁ hΛ₁ Λ₀' hΛ₀' Λ₁' hΛ₁' huW hdW huW' hdW'
    obtain ⟨hu0, hu_sp⟩ := Finset.mem_erase.mp hu_er
    obtain ⟨hd0, hd_sp⟩ := Finset.mem_erase.mp hd_er
    have hm2_nz : cartierMinor2 u d ≠ 0 := fun hm2 =>
      hne ((hm2_iff Λ₀ Λ₁ u (Finset.mem_erase.mpr ⟨hu0, huW⟩)
        d (Finset.mem_erase.mpr ⟨hd0, hdW⟩)).mp hm2)
    have hm2_m : cartierMinor2 u d ∈ polySpace m := by
      have hu₀ := natDeg_polyEvenPart_lt_of_polySpace hm'1 hu_sp
      have hd₀ := natDeg_polyEvenPart_lt_of_polySpace hm'1 hd_sp
      have hu₁ := natDeg_polyOddPart_lt_of_polySpace hm'1 hu_sp
      have hd₁ := natDeg_polyOddPart_lt_of_polySpace hm'1 hd_sp
      have hprod_m : ∀ {a b : F2Poly}, a ∈ polySpace (m' / 2) →
          b ∈ polySpace ((m' + 1) / 2) → a * b ∈ polySpace m := by
        intro a b ha hb
        rw [mem_polySpace_iff]
        by_cases haz : a = 0
        · rw [haz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        · by_cases hbz : b = 0
          · rw [hbz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
          · have hda := natDeg_lt_of_polySpace_nz ha haz
            have hdb := natDeg_lt_of_polySpace_nz hb hbz
            rw [degree_eq_natDegree (mul_ne_zero haz hbz), natDegree_mul haz hbz]
            exact Nat.cast_lt.mpr (by omega)
      unfold cartierMinor2
      rw [mul_comm (polyEvenPart d) (polyOddPart u)]
      exact add_mem_polySpace (hprod_m hd₁ hu₀) (hprod_m hu₁ hd₀)
    have hcop_m2 : IsCoprime (cartierMinor2 u d) Q₀ := hcop_of_m hm2_m hm2_nz
    simp only [cartierSubspace, Finset.mem_filter] at huW hdW huW' hdW'
    have hdiff_u : Q₀ ∣ (Λ₀ + Λ₀') * polyEvenPart u + (Λ₁ + Λ₁') * polyOddPart u := by
      have hs := dvd_add huW.2 huW'.2
      have hc : (u + Λ₀ * polyEvenPart u + Λ₁ * polyOddPart u) +
          (u + Λ₀' * polyEvenPart u + Λ₁' * polyOddPart u) =
          ((Λ₀ + Λ₀') * polyEvenPart u + (Λ₁ + Λ₁') * polyOddPart u) + (u + u) := by ring
      rwa [hc, poly_add_self, add_zero] at hs
    have hdiff_d : Q₀ ∣ (Λ₀ + Λ₀') * polyEvenPart d + (Λ₁ + Λ₁') * polyOddPart d := by
      have hs := dvd_add hdW.2 hdW'.2
      have hc : (d + Λ₀ * polyEvenPart d + Λ₁ * polyOddPart d) +
          (d + Λ₀' * polyEvenPart d + Λ₁' * polyOddPart d) =
          ((Λ₀ + Λ₀') * polyEvenPart d + (Λ₁ + Λ₁') * polyOddPart d) + (d + d) := by ring
      rwa [hc, poly_add_self, add_zero] at hs
    have hdvd0 : Q₀ ∣ Λ₀ + Λ₀' := by
      have hs := dvd_add (dvd_mul_of_dvd_right hdiff_u (polyOddPart d))
        (dvd_mul_of_dvd_right hdiff_d (polyOddPart u))
      have hc : polyOddPart d * ((Λ₀ + Λ₀') * polyEvenPart u + (Λ₁ + Λ₁') * polyOddPart u) +
          polyOddPart u * ((Λ₀ + Λ₀') * polyEvenPart d + (Λ₁ + Λ₁') * polyOddPart d) =
          cartierMinor2 u d * (Λ₀ + Λ₀') +
          ((Λ₁ + Λ₁') * polyOddPart u * polyOddPart d +
           (Λ₁ + Λ₁') * polyOddPart u * polyOddPart d) := by
        unfold cartierMinor2; ring
      rw [hc, poly_add_self, add_zero] at hs
      exact hcop_m2.symm.dvd_of_dvd_mul_left hs
    have hdvd1 : Q₀ ∣ Λ₁ + Λ₁' := by
      have hs := dvd_add (dvd_mul_of_dvd_right hdiff_u (polyEvenPart d))
        (dvd_mul_of_dvd_right hdiff_d (polyEvenPart u))
      have hc : polyEvenPart d * ((Λ₀ + Λ₀') * polyEvenPart u + (Λ₁ + Λ₁') * polyOddPart u) +
          polyEvenPart u * ((Λ₀ + Λ₀') * polyEvenPart d + (Λ₁ + Λ₁') * polyOddPart d) =
          cartierMinor2 u d * (Λ₁ + Λ₁') +
          ((Λ₀ + Λ₀') * polyEvenPart u * polyEvenPart d +
           (Λ₀ + Λ₀') * polyEvenPart u * polyEvenPart d) := by
        unfold cartierMinor2; ring
      rw [hc, poly_add_self, add_zero] at hs
      exact hcop_m2.symm.dvd_of_dvd_mul_left hs
    have heq0 : Λ₀ = Λ₀' := by
      by_contra hne0
      have hnz : Λ₀ + Λ₀' ≠ 0 := fun hz => hne0 ((poly_add_eq_zero_iff _ _).mp hz)
      have hle := Polynomial.natDegree_le_of_dvd hdvd0 hnz
      have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace hΛ₀ hΛ₀') hnz
      omega
    have heq1 : Λ₁ = Λ₁' := by
      by_contra hne1
      have hnz : Λ₁ + Λ₁' ≠ 0 := fun hz => hne1 ((poly_add_eq_zero_iff _ _).mp hz)
      have hle := Polynomial.natDegree_le_of_dvd hdvd1 hnz
      have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace hΛ₁ hΛ₁') hnz
      omega
    exact ⟨heq0, heq1⟩
  -- Part 3: Global second-moment cap (Equation (1.18)):
  have hsecond_moment :
      ∑ p ∈ polySpace m ×ˢ polySpace m,
        ((cartierSubspace Q₀ m' p.1 p.2).card - 1) *
          ((cartierSubspace Q₀ m' p.1 p.2).card - 2) ≤
        (2 ^ m' - 1) * (2 ^ m' - 2) ∧
      (2 ^ m' - 1) * (2 ^ m' - 2) < 2 ^ (2 * m') := by
    let OrdPairs (W : Finset F2Poly) : Finset (F2Poly × F2Poly) :=
      (((W.erase 0) ×ˢ (W.erase 0)).filter (fun q => ¬ q.1 = q.2))
    let Params := polySpace m ×ˢ polySpace m
    have h0_W : ∀ p : F2Poly × F2Poly, (0 : F2Poly) ∈ cartierSubspace Q₀ m' p.1 p.2 := by
      intro p
      simp only [cartierSubspace, Finset.mem_filter]
      refine ⟨zero_mem_polySpace m', ?_⟩
      have hev0 : polyEvenPart 0 = 0 := by ext k; rw [coeff_polyEvenPart]; simp
      have hod0 : polyOddPart 0 = 0 := by ext k; rw [coeff_polyOddPart]; simp
      rw [hev0, hod0]; simp
    have hdisj : (Params : Set (F2Poly × F2Poly)).PairwiseDisjoint
        (fun p => OrdPairs (cartierSubspace Q₀ m' p.1 p.2)) := by
      intro p₁ hp₁ p₂ hp₂ hne_p
      simp only [Params, Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨u, d⟩ hq₁ hq₂
      simp only [OrdPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hq₁ hq₂
      have hu_er : u ∈ (polySpace m').erase 0 :=
        Finset.mem_erase.mpr ⟨hq₁.1.1.1, (Finset.mem_filter.mp hq₁.1.1.2).1⟩
      have hd_er : d ∈ (polySpace m').erase 0 :=
        Finset.mem_erase.mpr ⟨hq₁.1.2.1, (Finset.mem_filter.mp hq₁.1.2.2).1⟩
      obtain ⟨he0, he1⟩ := huniq_param u hu_er d hd_er hq₁.2
        p₁.1 hp₁.1 p₁.2 hp₁.2 p₂.1 hp₂.1 p₂.2 hp₂.2
        hq₁.1.1.2 hq₁.1.2.2 hq₂.1.1.2 hq₂.1.2.2
      exact hne_p (Prod.ext he0 he1)
    have hsub_all : Params.biUnion (fun p => OrdPairs (cartierSubspace Q₀ m' p.1 p.2)) ⊆
        OrdPairs (polySpace m') := by
      rintro ⟨u, d⟩ hq
      rcases Finset.mem_biUnion.mp hq with ⟨p, _, hqp⟩
      simp only [OrdPairs, cartierSubspace, Finset.mem_filter,
        Finset.mem_product, Finset.mem_erase] at hqp ⊢
      exact ⟨⟨⟨hqp.1.1.1, hqp.1.1.2.1⟩, ⟨hqp.1.2.1, hqp.1.2.2.1⟩⟩, hqp.2⟩
    have hsum_eq : ∑ p ∈ Params,
          ((cartierSubspace Q₀ m' p.1 p.2).card - 1) *
            ((cartierSubspace Q₀ m' p.1 p.2).card - 2) =
        ∑ p ∈ Params, (OrdPairs (cartierSubspace Q₀ m' p.1 p.2)).card :=
      Finset.sum_congr rfl fun p _ =>
        (card_ordered_distinct_nonzero_pairs (h0_W p)).symm
    have hcap_le : ∑ p ∈ Params,
          ((cartierSubspace Q₀ m' p.1 p.2).card - 1) *
            ((cartierSubspace Q₀ m' p.1 p.2).card - 2) ≤
        (2 ^ m' - 1) * (2 ^ m' - 2) := by
      calc ∑ p ∈ Params,
            ((cartierSubspace Q₀ m' p.1 p.2).card - 1) *
              ((cartierSubspace Q₀ m' p.1 p.2).card - 2)
          = ∑ p ∈ Params, (OrdPairs (cartierSubspace Q₀ m' p.1 p.2)).card := hsum_eq
        _ = (Params.biUnion (fun p => OrdPairs (cartierSubspace Q₀ m' p.1 p.2))).card :=
              (Finset.card_biUnion hdisj).symm
        _ ≤ (OrdPairs (polySpace m')).card := Finset.card_le_card hsub_all
        _ = ((polySpace m').card - 1) * ((polySpace m').card - 2) :=
              card_ordered_distinct_nonzero_pairs (zero_mem_polySpace m')
        _ = (2 ^ m' - 1) * (2 ^ m' - 2) := by rw [card_polySpace]
    have hlt_2m' : (2 ^ m' - 1) * (2 ^ m' - 2) < 2 ^ (2 * m') := by
      have hpos : 2 ≤ 2 ^ m' := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m' := Nat.pow_le_pow_right (by norm_num) hm'1
      calc (2 ^ m' - 1) * (2 ^ m' - 2)
          < 2 ^ m' * 2 ^ m' := Nat.mul_lt_mul'' (by omega) (by omega)
        _ = 2 ^ (2 * m') := by rw [← pow_add, show m' + m' = 2 * m' by omega]
    exact ⟨hcap_le, hlt_2m'⟩
  -- Part 4a: Exact quotient `cf` and degree bound `cf ∈ polySpace ((m' - 1) / 2)`:
  have hcf_props : ∀ Λ₀ ∈ polySpace m, ∀ Λ₁ ∈ polySpace m,
      ∀ f ∈ cartierSubspace Q₀ m' Λ₀ Λ₁,
      let cf := (f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f) /ₘ Q₀
      f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f = cf * Q₀ ∧
      cf ∈ polySpace ((m' - 1) / 2) := by
    intro Λ₀ hΛ₀ Λ₁ hΛ₁ f hf
    simp only [cartierSubspace, Finset.mem_filter] at hf
    obtain ⟨hf_sp, hdvd_f⟩ := hf
    let E := f + Λ₀ * polyEvenPart f + Λ₁ * polyOddPart f
    let cf := E /ₘ Q₀
    have hmod0 : E %ₘ Q₀ = 0 := (dvd_iff_modByMonic_eq_zero hQ_mon.ne_zero).mp hdvd_f
    have hE_eq : E = cf * Q₀ := by
      have hq := (Polynomial.modByMonic_add_div E Q₀).symm
      rw [hmod0, zero_add, mul_comm] at hq
      exact hq
    refine ⟨hE_eq, ?_⟩
    change cf ∈ polySpace ((m' - 1) / 2)
    rw [mem_polySpace_iff]
    by_cases hcf0 : cf = 0
    · rw [hcf0, degree_zero]; exact WithBot.bot_lt_coe _
    · have hE_nz : E ≠ 0 := hE_eq ▸ mul_ne_zero hcf0 hQ_mon.ne_zero
      have hE_deg : E.natDegree = cf.natDegree + m := by
        rw [hE_eq, natDegree_mul hcf0 hQ_mon.ne_zero, hQ_deg]
      -- Note `m' ≥ 2` whenever `cf ≠ 0` (if `m' = 1`, `deg E < m`, impossible since `deg E ≥ m`):
      have hf_m : f ∈ polySpace (m + (m' - 1) / 2) := by
        rw [mem_polySpace_iff] at hf_sp ⊢
        exact lt_of_lt_of_le hf_sp (Nat.cast_le.mpr (by omega))
      have hprod_bound : ∀ {A B : F2Poly} {k : ℕ},
          A ∈ polySpace m → B ∈ polySpace k → k ≤ (m' - 1) / 2 + 1 →
          (B ≠ 0 → B.natDegree ≤ (m' - 1) / 2) →
          A * B ∈ polySpace (m + (m' - 1) / 2) := by
        intro A B k hA _ _ hBdeg
        rw [mem_polySpace_iff]
        by_cases hAz : A = 0
        · rw [hAz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
        · by_cases hBz : B = 0
          · rw [hBz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
          · have hdA := natDeg_lt_of_polySpace_nz hA hAz
            have hdB := hBdeg hBz
            rw [degree_eq_natDegree (mul_ne_zero hAz hBz), natDegree_mul hAz hBz]
            exact Nat.cast_lt.mpr (by omega)
      have hev_deg : polyEvenPart f ≠ 0 → (polyEvenPart f).natDegree ≤ (m' - 1) / 2 := by
        intro hnz
        have hsp := natDeg_polyEvenPart_lt_of_polySpace hm'1 hf_sp
        have hlt := natDeg_lt_of_polySpace_nz hsp hnz
        omega
      have hod_deg : polyOddPart f ≠ 0 → (polyOddPart f).natDegree ≤ (m' - 1) / 2 := by
        intro hnz
        have hsp := natDeg_polyOddPart_lt_of_polySpace hm'1 hf_sp
        have hlt := natDeg_lt_of_polySpace_nz hsp hnz
        omega
      have hE_sp : E ∈ polySpace (m + (m' - 1) / 2) :=
        add_mem_polySpace
          (add_mem_polySpace hf_m
            (hprod_bound hΛ₀ (natDeg_polyEvenPart_lt_of_polySpace hm'1 hf_sp) (by omega) hev_deg))
          (hprod_bound hΛ₁ (natDeg_polyOddPart_lt_of_polySpace hm'1 hf_sp) (by omega) hod_deg)
      have hlt_E := natDeg_lt_of_polySpace_nz hE_sp hE_nz
      rw [degree_eq_natDegree hcf0]
      exact Nat.cast_lt.mpr (by omega)
  -- Part 4b: Universal quotient determinant identity (Equation (1.19)):
  have hquot_det : ∀ Λ₀ Λ₁ u d h cu cd ch : F2Poly,
      u + Λ₀ * polyEvenPart u + Λ₁ * polyOddPart u = cu * Q₀ →
      d + Λ₀ * polyEvenPart d + Λ₁ * polyOddPart d = cd * Q₀ →
      h + Λ₀ * polyEvenPart h + Λ₁ * polyOddPart h = ch * Q₀ →
      cartierDet3 u d h =
        Q₀ * (cu * cartierMinor2 d h + cd * cartierMinor2 u h + ch * cartierMinor2 u d) := by
    intro Λ₀ Λ₁ u d h cu cd ch hcu hcd hch
    let u₀ := polyEvenPart u
    let u₁ := polyOddPart u
    let d₀ := polyEvenPart d
    let d₁ := polyOddPart d
    let h₀ := polyEvenPart h
    let h₁ := polyOddPart h
    have hu_eq : u = Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀ := by
      calc u = (u + Λ₀ * u₀ + Λ₁ * u₁) + (Λ₀ * u₀ + Λ₁ * u₁) := by
            have hc : (u + Λ₀ * u₀ + Λ₁ * u₁) + (Λ₀ * u₀ + Λ₁ * u₁) =
                u + (Λ₀ * u₀ + Λ₀ * u₀) + (Λ₁ * u₁ + Λ₁ * u₁) := by ring
            rw [hc, poly_add_self, poly_add_self]; simp
        _ = Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀ := by rw [hcu]; ring
    have hd_eq : d = Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀ := by
      calc d = (d + Λ₀ * d₀ + Λ₁ * d₁) + (Λ₀ * d₀ + Λ₁ * d₁) := by
            have hc : (d + Λ₀ * d₀ + Λ₁ * d₁) + (Λ₀ * d₀ + Λ₁ * d₁) =
                d + (Λ₀ * d₀ + Λ₀ * d₀) + (Λ₁ * d₁ + Λ₁ * d₁) := by ring
            rw [hc, poly_add_self, poly_add_self]; simp
        _ = Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀ := by rw [hcd]; ring
    have hh_eq : h = Λ₀ * h₀ + Λ₁ * h₁ + ch * Q₀ := by
      calc h = (h + Λ₀ * h₀ + Λ₁ * h₁) + (Λ₀ * h₀ + Λ₁ * h₁) := by
            have hc : (h + Λ₀ * h₀ + Λ₁ * h₁) + (Λ₀ * h₀ + Λ₁ * h₁) =
                h + (Λ₀ * h₀ + Λ₀ * h₀) + (Λ₁ * h₁ + Λ₁ * h₁) := by ring
            rw [hc, poly_add_self, poly_add_self]; simp
        _ = Λ₀ * h₀ + Λ₁ * h₁ + ch * Q₀ := by rw [hch]; ring
    have h1_eq : cartierMinor2 u d * h =
        (d₁ * u₀ + d₀ * u₁) * (Λ₀ * h₀ + Λ₁ * h₁ + ch * Q₀) :=
      congrArg (cartierMinor2 u d * ·) hh_eq
    have h2_eq : cartierMinor0 u d * polyEvenPart h =
        (d₁ * (Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀) + u₁ * (Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀)) * h₀ :=
      congrArg (· * h₀) (congrArg₂ (· + ·) (congrArg (d₁ * ·) hu_eq) (congrArg (u₁ * ·) hd_eq))
    have h3_eq : cartierMinor1 u d * polyOddPart h =
        (d₀ * (Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀) + u₀ * (Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀)) * h₁ :=
      congrArg (· * h₁) (congrArg₂ (· + ·) (congrArg (d₀ * ·) hu_eq) (congrArg (u₀ * ·) hd_eq))
    unfold cartierDet3
    rw [h1_eq, h2_eq, h3_eq]
    unfold cartierMinor2
    change (d₁ * u₀ + d₀ * u₁) * (Λ₀ * h₀ + Λ₁ * h₁ + ch * Q₀) +
        (d₁ * (Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀) + u₁ * (Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀)) * h₀ +
        (d₀ * (Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀) + u₀ * (Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀)) * h₁ =
      Q₀ * (cu * (h₁ * d₀ + h₀ * d₁) + cd * (h₁ * u₀ + h₀ * u₁) + ch * (d₁ * u₀ + d₀ * u₁))
    have hc : (d₁ * u₀ + d₀ * u₁) * (Λ₀ * h₀ + Λ₁ * h₁ + ch * Q₀) +
        (d₁ * (Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀) + u₁ * (Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀)) * h₀ +
        (d₀ * (Λ₀ * u₀ + Λ₁ * u₁ + cu * Q₀) + u₀ * (Λ₀ * d₀ + Λ₁ * d₁ + cd * Q₀)) * h₁ =
        Q₀ * (cu * (h₁ * d₀ + h₀ * d₁) + cd * (h₁ * u₀ + h₀ * u₁) +
          ch * (d₁ * u₀ + d₀ * u₁)) +
        ((Λ₀ * d₁ * u₀ * h₀ + Λ₀ * d₁ * u₀ * h₀) +
         (Λ₀ * d₀ * u₁ * h₀ + Λ₀ * d₀ * u₁ * h₀) +
         (Λ₁ * d₁ * u₁ * h₀ + Λ₁ * d₁ * u₁ * h₀) +
         (Λ₀ * d₀ * u₀ * h₁ + Λ₀ * d₀ * u₀ * h₁) +
         (Λ₁ * d₁ * u₀ * h₁ + Λ₁ * d₁ * u₀ * h₁) +
         (Λ₁ * d₀ * u₁ * h₁ + Λ₁ * d₀ * u₁ * h₁)) := by ring
    rw [hc]
    simp only [poly_add_self, add_zero]
  exact ⟨hm2_iff, huniq_param, hsecond_moment, hcf_props, hquot_det⟩

/-! ## Section 6.2: Artin–Schreier Conjugate Balanced Semiprimes (Proposition 1.4(ii)) -/

private theorem comp_X_add_one_invol (f : F2Poly) :
    (f.comp (X + 1)).comp (X + 1) = f := by
  rw [Polynomial.comp_assoc]
  have hX : (X + 1 : F2Poly).comp (X + 1) = X := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, add_assoc,
      poly_add_self, add_zero]
  rw [hX, Polynomial.comp_X]

private theorem comp_X_add_one_mem_polySpace_and_monicShell :
    (∀ k : ℕ, ∀ f ∈ polySpace k, f.comp (X + 1) ∈ polySpace k) ∧
    (∀ k : ℕ, ∀ g ∈ monicShell k, g.comp (X + 1) ∈ monicShell k) := by
  have hmonic : ∀ k : ℕ, ((X + 1 : F2Poly) ^ k) ∈ monicShell k := by
    intro k
    rw [mem_monicShell_iff]
    have hm1 : (X + 1 : F2Poly).Monic := by
      rw [← poly_sub_eq_add X 1, ← C_1]
      exact Polynomial.monic_X_sub_C 1
    have hd1 : (X + 1 : F2Poly).natDegree = 1 := by
      rw [← poly_sub_eq_add X 1, ← C_1]
      exact Polynomial.natDegree_X_sub_C 1
    exact ⟨hm1.pow k, by rw [natDegree_pow, hd1, mul_one]⟩
  have hsp : ∀ k : ℕ, ∀ f ∈ polySpace k, f.comp (X + 1) ∈ polySpace k := by
    intro k
    induction k with
    | zero =>
      intro f hf
      have h0 : polySpace 0 = {0} := rfl
      rw [h0, Finset.mem_singleton] at hf
      rw [hf, Polynomial.zero_comp]
      exact zero_mem_polySpace 0
    | succ k ih =>
      intro f hf
      simp only [polySpace, Finset.mem_union, Finset.mem_image] at hf
      rcases hf with hfk | ⟨u, hu, rfl⟩
      · have h1 := ih f hfk
        rw [mem_polySpace_iff] at h1 ⊢
        exact lt_trans h1 (Nat.cast_lt.mpr (Nat.lt_succ_self k))
      · rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
        have hXk1 : (X + 1 : F2Poly) ^ k ∈ polySpace (k + 1) := by
          obtain ⟨hmk, hdk⟩ := mem_monicShell_iff.mp (hmonic k)
          rw [mem_polySpace_iff, degree_eq_natDegree hmk.ne_zero, hdk]
          exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
        have huk : u.comp (X + 1) ∈ polySpace (k + 1) := by
          have h1 := ih u hu
          rw [mem_polySpace_iff] at h1 ⊢
          exact lt_trans h1 (Nat.cast_lt.mpr (Nat.lt_succ_self k))
        exact add_mem_polySpace hXk1 huk
  refine ⟨hsp, fun k g hg => ?_⟩
  rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
  rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rcases Finset.mem_image.mp (hmonic k) with ⟨v, hv, hv_eq⟩
  rw [← hv_eq, add_assoc]
  exact Finset.mem_image.mpr ⟨v + u.comp (X + 1), add_mem_polySpace hv (hsp k u hu), rfl⟩

private theorem coeff_pred_comp_X_add_one {m : ℕ} (hm : 1 ≤ m) {r : F2Poly}
    (hr : r ∈ polySpace m) :
    (r.comp (X + 1)).coeff (m - 1) = r.coeff (m - 1) := by
  rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
  rw [show 1 + k = k + 1 by omega] at hr
  rw [show 1 + k - 1 = k by omega]
  simp only [polySpace, Finset.mem_union, Finset.mem_image] at hr
  rcases hr with hrk | ⟨u, hu, rfl⟩
  · have h1 := comp_X_add_one_mem_polySpace_and_monicShell.1 k r hrk
    have hc1 : (r.comp (X + 1)).coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (mem_polySpace_iff.mp h1)
    have hc2 : r.coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (mem_polySpace_iff.mp hrk)
    rw [hc1, hc2]
  · rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      coeff_add, coeff_add, coeff_X_pow]
    simp only [↓reduceIte]
    have hsh := comp_X_add_one_mem_polySpace_and_monicShell.2 k (X ^ k)
      (mem_monicShell_iff.mpr ⟨monic_X_pow k, natDegree_X_pow k⟩)
    rw [Polynomial.pow_comp, Polynomial.X_comp] at hsh
    obtain ⟨hmk, hdk⟩ := mem_monicShell_iff.mp hsh
    have hck1 : ((X + 1 : F2Poly) ^ k).coeff k = 1 := by
      have hlc : ((X + 1 : F2Poly) ^ k).coeff (((X + 1 : F2Poly) ^ k).natDegree) = 1 :=
        hmk.leadingCoeff
      rwa [hdk] at hlc
    have hu1 := comp_X_add_one_mem_polySpace_and_monicShell.1 k u hu
    have hcu1 : (u.comp (X + 1)).coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (mem_polySpace_iff.mp hu1)
    have hcu2 : u.coeff k = 0 :=
      coeff_eq_zero_of_degree_lt (mem_polySpace_iff.mp hu)
    rw [hck1, hcu1, hcu2]

/-- **Proposition 1.4(ii) (Odd-`m` Non-Self-Conjugacy):**
Whenever `m ≥ 1` is odd, every polynomial `q₁ ∈ monicShell m` (and in particular every
`q₁ ∈ primeShell m`) satisfies `q₁(T + 1) ≠ q₁(T)`. -/
theorem prop_1_4_ii_odd_deg_ne_comp_X_add_one {m : ℕ} {q₁ : F2Poly}
    (hm : 1 ≤ m) (hodd : m % 2 = 1) (hq₁ : q₁ ∈ monicShell m) :
    q₁.comp (X + 1) ≠ q₁ := by
  have hpow_coeff : ∀ n : ℕ, 1 ≤ n →
      ((X + 1 : F2Poly) ^ n).coeff n = 1 ∧
      ((X + 1 : F2Poly) ^ n).coeff (n - 1) = (n : F2) := by
    intro n hn
    rcases Nat.exists_eq_add_of_le hn with ⟨t, rfl⟩
    induction t with
    | zero =>
      simp [coeff_X, coeff_one]
    | succ t ih =>
      obtain ⟨hcn, hcn1⟩ := ih (by omega)
      have hstep : (X + 1 : F2Poly) ^ (1 + (t + 1)) =
          X * (X + 1) ^ (1 + t) + (X + 1) ^ (1 + t) := by
        rw [show 1 + (t + 1) = (1 + t) + 1 by omega, pow_succ]; ring
      have hsh := comp_X_add_one_mem_polySpace_and_monicShell.2 (1 + t) (X ^ (1 + t))
        (mem_monicShell_iff.mpr ⟨monic_X_pow _, natDegree_X_pow _⟩)
      rw [Polynomial.pow_comp, Polynomial.X_comp] at hsh
      have hdeg := (mem_monicShell_iff.mp hsh).2
      refine ⟨?_, ?_⟩
      · rw [hstep, coeff_add,
          show 1 + (t + 1) = (1 + t) + 1 by omega, coeff_X_mul, hcn,
          coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
      · rw [hstep, show 1 + (t + 1) - 1 = (1 + t - 1) + 1 by omega, coeff_add, coeff_X_mul,
          hcn1, show (1 + t - 1) + 1 = 1 + t by omega, hcn]
        push_cast; ring
  rcases Finset.mem_image.mp hq₁ with ⟨r, hr, rfl⟩
  intro heq
  have hc := congrArg (fun p : F2Poly => p.coeff (m - 1)) heq
  have hXm_c : (X ^ m : F2Poly).coeff (m - 1) = 0 := by
    rw [coeff_X_pow]
    simp [show m - 1 ≠ m by omega]
  rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
    coeff_add, coeff_add, (hpow_coeff m hm).2, coeff_pred_comp_X_add_one hm hr,
    hXm_c, zero_add] at hc
  have hm_f2 : (m : F2) = 1 := by
    rw [← ZMod.natCast_mod m 2, hodd]; rfl
  rw [hm_f2] at hc
  have h10 : (1 : F2) = 0 := by
    have h := congrArg (· + r.coeff (m - 1)) hc
    rw [add_assoc, f2_add_self, add_zero] at h
    exact h
  exact one_ne_zero h10

private theorem traceF2m_add {m : ℕ} (hm : 1 ≤ m) (x y : F2m m) :
    traceF2m (x + y) = traceF2m x + traceF2m y := by
  apply (algebraMap F2 (F2m m)).injective
  rw [map_add, algebraMap_traceF2m hm, algebraMap_traceF2m hm, algebraMap_traceF2m hm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => f2m_add_pow_two_pow j x y

private theorem primeShell_comp_X_add_one {m : ℕ} {q₁ : F2Poly}
    (hq₁ : q₁ ∈ primeShell m) : q₁.comp (X + 1) ∈ primeShell m := by
  obtain ⟨hmon, hdeg, hirr⟩ := mem_primeShell_iff.mp hq₁
  have hsh2 := comp_X_add_one_mem_polySpace_and_monicShell.2 m q₁
    (mem_monicShell_iff.mpr ⟨hmon, hdeg⟩)
  obtain ⟨hmon2, hdeg2⟩ := mem_monicShell_iff.mp hsh2
  refine mem_primeShell_iff.mpr ⟨hmon2, hdeg2, ?_⟩
  refine ⟨fun hu => hirr.not_isUnit ?_, fun a b hab => ?_⟩
  · have h1 := (isUnit_iff_eq_one _).mp hu
    have h2 := congrArg (fun p : F2Poly => p.comp (X + 1)) h1
    rw [comp_X_add_one_invol, Polynomial.one_comp] at h2
    rw [h2]; exact isUnit_one
  · have h2 := congrArg (fun p : F2Poly => p.comp (X + 1)) hab
    rw [comp_X_add_one_invol, Polynomial.mul_comp] at h2
    rcases hirr.isUnit_or_isUnit h2 with hua | hub
    · left
      have h1 := (isUnit_iff_eq_one _).mp hua
      have h3 := congrArg (fun p : F2Poly => p.comp (X + 1)) h1
      rw [comp_X_add_one_invol, Polynomial.one_comp] at h3
      rw [h3]; exact isUnit_one
    · right
      have h1 := (isUnit_iff_eq_one _).mp hub
      have h3 := congrArg (fun p : F2Poly => p.comp (X + 1)) h1
      rw [comp_X_add_one_invol, Polynomial.one_comp] at h3
      rw [h3]; exact isUnit_one

private theorem resInf_comp_X_add_one {m : ℕ} {q₁ : F2Poly}
    (hm : 1 ≤ m) (hq₁ : q₁ ∈ monicShell m) (g : F2Poly) :
    resInf g (q₁.comp (X + 1)) = resInf (g.comp (X + 1)) q₁ := by
  have hq₂ : q₁.comp (X + 1) ∈ monicShell m :=
    comp_X_add_one_mem_polySpace_and_monicShell.2 m q₁ hq₁
  obtain ⟨hmon1, hdeg1⟩ := mem_monicShell_iff.mp hq₁
  obtain ⟨hmon2, hdeg2⟩ := mem_monicShell_iff.mp hq₂
  let r := g %ₘ (q₁.comp (X + 1))
  have hr_sp : r ∈ polySpace m := hdeg2 ▸ modByMonic_mem_polySpace (hdeg2 ▸ hm) g
  have hrc_sp : r.comp (X + 1) ∈ polySpace q₁.natDegree :=
    hdeg1.symm ▸ comp_X_add_one_mem_polySpace_and_monicShell.1 m r hr_sp
  have hq_div := (Polynomial.modByMonic_add_div g (q₁.comp (X + 1))).symm
  have hcomp_eq : g.comp (X + 1) = r.comp (X + 1) +
      q₁ * (g /ₘ (q₁.comp (X + 1))).comp (X + 1) := by
    have hc := congrArg (fun p : F2Poly => p.comp (X + 1)) hq_div
    rw [Polynomial.add_comp, Polynomial.mul_comp, comp_X_add_one_invol] at hc
    exact hc
  have hmod_eq : (g.comp (X + 1)) %ₘ q₁ = r.comp (X + 1) := by
    have hmul_mod0 : (q₁ * (g /ₘ (q₁.comp (X + 1))).comp (X + 1)) %ₘ q₁ = 0 :=
      (dvd_iff_modByMonic_eq_zero hmon1.ne_zero).mp (dvd_mul_right q₁ _)
    rw [hcomp_eq, add_modByMonic_eq hmon1.ne_zero, hmul_mod0, add_zero,
      modByMonic_eq_self_of_mem_polySpace (hdeg1 ▸ hm) hrc_sp]
  unfold resInf
  rw [hdeg2, hdeg1, hmod_eq]
  exact (coeff_pred_comp_X_add_one hm hr_sp).symm

open Classical in
private theorem aeval_bij_on_polySpace {m : ℕ} {q₁ : F2Poly} {α : F2m m}
    (hm : 1 ≤ m) (hq₁ : q₁ ∈ primeShell m) (hroot : aeval α q₁ = 0) :
    Set.InjOn (fun r : F2Poly => aeval α r) (polySpace m) ∧
    (polySpace m).image (fun r : F2Poly => aeval α r) = univF2m m := by
  obtain ⟨hmon, hdeg, hirr⟩ := mem_primeShell_iff.mp hq₁
  have hmin : q₁ = minpoly F2 α := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hinj : Set.InjOn (fun r : F2Poly => aeval α r) (polySpace m) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe] at hr₁ hr₂
    dsimp only at heq
    have h0 : aeval α (r₁ + r₂) = 0 := by
      rw [map_add, heq, f2m_add_self]
    have hdvd : q₁ ∣ r₁ + r₂ := hmin ▸ minpoly.dvd F2 α h0
    by_contra hne
    have hnz : r₁ + r₂ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hlt := natDeg_lt_of_polySpace_nz (add_mem_polySpace hr₁ hr₂) hnz
    omega
  refine ⟨hinj, Finset.eq_of_subset_of_card_le (fun u _ => mem_univF2m m u) ?_⟩
  rw [card_univF2m hm, Finset.card_image_of_injOn hinj, card_polySpace]

open Classical in
/-- The Artin–Schreier conjugate `𝔽₂`-linear map `L_{q₁} : 𝔽_{2^m} → 𝔽_{2^m}` defined with respect
to a root `α ∈ 𝔽_{2^m}` of `q₁ ∈ 𝒫_m` by `L_{q₁}(r(α)) = r(α + 1)` for `r ∈ 𝒫_{< m}`
(Proposition 1.4(ii)). -/
noncomputable def asConjFieldBij {m : ℕ} (α : F2m m) (u : F2m m) : F2m m :=
  if h : ∃ r ∈ polySpace m, aeval α r = u then aeval (α + 1) (Classical.choose h) else 0

private theorem poly_finset_sum_coeff {ι K : Type*} [Semiring K]
    (S : Finset ι) (f : ι → K[X]) (n : ℕ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' hna ih =>
    rw [Finset.sum_insert hna, Finset.sum_insert hna, Polynomial.coeff_add, ih]

private theorem poly_eval_finset_sum {ι K : Type*} [CommSemiring K]
    (S : Finset ι) (f : ι → K[X]) (x : K) :
    (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' hna ih =>
    rw [Finset.sum_insert hna, Finset.sum_insert hna, Polynomial.eval_add, ih]

open Classical in
/-- **Proposition 1.4(ii) (`prop:quotient-conjugate`, Equations (1.20)–(1.21)):**
Let `m ≥ 3`, `q₁ ∈ 𝒫_m` satisfy `q₂ := q₁(T + 1) ≠ q₁(T)`, `M := q₁ q₂`, `Δ := q₁ + q₂`, and let
`α ∈ 𝔽_{2^m}` be any root of `q₁` (whose existence is guaranteed by `exists_root_in_F2m`). Then:
1. `q₂ ∈ 𝒫_m`, `Δ ∈ 𝒫_{< m} \ {0}`, `δ₀ := Δ(α) ≠ 0`, `q₁'(α) ≠ 0`, and `L_{q₁} = asConjFieldBij α`
   is an `𝔽₂`-linear bijection on `𝔽_{2^m}` satisfying `L_{q₁}(r(α)) = r(α + 1)` for all
   `r ∈ 𝒫_{< m}`;
2. **Single-Field Trace Collapse (Equation (1.20)):** For every `a ∈ 𝔽₂[T]` with `IsCoprime a M`,
   setting `β₁ := a(α) δ₀⁻¹ q₁'(α)⁻¹` and `β₂ := a(α + 1) δ₀⁻¹ q₁'(α)⁻¹`,
   `S^{(m)}(M; a) = ∑_{u ∈ 𝔽_{2^m} \ {0, δ₀}}`
   `(-1)^{Tr_{𝔽_{2^m}/𝔽₂}(β₁ u⁻¹ + β₂ (L_{q₁}(u) + δ₀)⁻¹)}`;
3. **Unique Linearized Polynomial and Exponential Frobenius Degree (Equation (1.21)):** There exists
   a unique coefficient tuple `c : Fin m → 𝔽_{2^m}` such that the linearized polynomial
   `L := ∑_{j : Fin m} monomial (2^j) (c j) ∈ 𝔽_{2^m}[X]` satisfies `L(u) = L_{q₁}(u)` for all
   `u ∈ 𝔽_{2^m}`, and its polynomial degree satisfies `2^{⌈m / 2⌉ - 1} ≤ L.natDegree`. -/
theorem prop_1_4_ii_artin_schreier_conjugate_semiprime {m : ℕ} {q₁ : F2Poly} {α : F2m m}
    (hm : 3 ≤ m) (hq₁ : q₁ ∈ primeShell m) (hroot : aeval α q₁ = 0)
    (hne : q₁.comp (X + 1) ≠ q₁) :
    let q₂ := q₁.comp (X + 1)
    let M := q₁ * q₂
    let Δ := q₁ + q₂
    let δ₀ : F2m m := aeval α Δ
    let q1d : F2m m := aeval α (Polynomial.derivative q₁)
    let Lmap := asConjFieldBij α
    (q₂ ∈ primeShell m ∧ Δ ∈ (polySpace m).erase 0 ∧ δ₀ ≠ 0 ∧ q1d ≠ 0 ∧
      Function.Bijective Lmap ∧
      (∀ x y : F2m m, Lmap (x + y) = Lmap x + Lmap y) ∧
      (∀ r ∈ polySpace m, Lmap (aeval α r) = aeval (α + 1) r)) ∧
    (∀ a : F2Poly, IsCoprime a M →
      let β₁ : F2m m := aeval α a * δ₀⁻¹ * q1d⁻¹
      let β₂ : F2m m := aeval (α + 1) a * δ₀⁻¹ * q1d⁻¹
      kloostermanSumBare m M a =
        ∑ u ∈ ((univF2m m).erase 0).erase δ₀,
          (-1 : ℝ) ^ (traceF2m (β₁ * u⁻¹ + β₂ * (Lmap u + δ₀)⁻¹)).val) ∧
    (∃! c : Fin m → F2m m,
      ∀ u : F2m m,
        (∑ j : Fin m, Polynomial.monomial (2 ^ (j : ℕ)) (c j)).eval u = Lmap u) ∧
    (∀ c : Fin m → F2m m,
      (∀ u : F2m m,
        (∑ j : Fin m, Polynomial.monomial (2 ^ (j : ℕ)) (c j)).eval u = Lmap u) →
      2 ^ ((m + 1) / 2 - 1) ≤
        (∑ j : Fin m, Polynomial.monomial (2 ^ (j : ℕ)) (c j)).natDegree) := by
  intro q₂ M Δ δ₀ q1d Lmap
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hq₁_mon, hq₁_deg, hq₁_irr⟩ := mem_primeShell_iff.mp hq₁
  have hq₁_sh : q₁ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hq₁_mon, hq₁_deg⟩
  have hq₂ : q₂ ∈ primeShell m := primeShell_comp_X_add_one hq₁
  obtain ⟨hq₂_mon, hq₂_deg, hq₂_irr⟩ := mem_primeShell_iff.mp hq₂
  have hq₂_sh : q₂ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hq₂_mon, hq₂_deg⟩
  have hΔ_m : Δ ∈ polySpace m := add_mem_polySpace_of_mem_monicShell hq₁_sh hq₂_sh
  have hΔ_nz : Δ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz).symm
  have hΔ_er : Δ ∈ (polySpace m).erase 0 := Finset.mem_erase.mpr ⟨hΔ_nz, hΔ_m⟩
  have hΔ_comp : Δ.comp (X + 1) = Δ := by
    dsimp only [Δ, q₂]
    rw [Polynomial.add_comp, comp_X_add_one_invol, add_comm]
  obtain ⟨hinj_α, himg_α⟩ := aeval_bij_on_polySpace hm1 hq₁ hroot
  have hex_r : ∀ u : F2m m, ∃ r ∈ polySpace m, aeval α r = u := by
    intro u
    have hu : u ∈ (polySpace m).image (fun r => aeval α r) := by
      rw [himg_α]; exact mem_univF2m m u
    exact Finset.mem_image.mp hu
  have hL_spec : ∀ r ∈ polySpace m, Lmap (aeval α r) = aeval (α + 1) r := by
    intro r hr
    have hex : ∃ r' ∈ polySpace m, aeval α r' = aeval α r := ⟨r, hr, rfl⟩
    dsimp only [Lmap, asConjFieldBij]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq_r : Classical.choose hex = r := hinj_α hch.1 hr hch.2
    rw [heq_r]
  have hL_add : ∀ x y : F2m m, Lmap (x + y) = Lmap x + Lmap y := by
    intro x y
    rcases hex_r x with ⟨rx, hrx, rfl⟩
    rcases hex_r y with ⟨ry, hry, rfl⟩
    rw [← map_add, hL_spec _ (add_mem_polySpace hrx hry), hL_spec rx hrx, hL_spec ry hry, map_add]
  have hδ₀_nz : δ₀ ≠ 0 := by
    intro hz
    have h0 : aeval α Δ = aeval α (0 : F2Poly) := by simpa only [map_zero] using hz
    exact hΔ_nz (hinj_α hΔ_m (zero_mem_polySpace m) h0)
  obtain ⟨hq1d_eq_D, hD_nz, _⟩ := resInf_eq_traceF2m_of_primeShell hm1 hq₁ hroot (0 : F2Poly)
  have hq1d_nz : q1d ≠ 0 := by dsimp only [q1d]; rwa [hq1d_eq_D]
  -- Bijectivity of `Lmap`: inverse is `r(α + 1) ↦ r(α)` since
  -- `q₂(α + 1) = q₁(α + 1 + 1) = q₁(α) = 0`:
  have hroot₂ : aeval (α + 1) q₂ = 0 := by
    dsimp only [q₂]
    rw [Polynomial.aeval_comp, map_add, aeval_X, map_one,
      add_assoc, f2m_add_self, add_zero, hroot]
  obtain ⟨hinj_α1, himg_α1⟩ := aeval_bij_on_polySpace hm1 hq₂ hroot₂
  have hL_bij : Function.Bijective Lmap := by
    refine ⟨?_, ?_⟩
    · intro x y heq
      rcases hex_r x with ⟨rx, hrx, rfl⟩
      rcases hex_r y with ⟨ry, hry, rfl⟩
      rw [hL_spec rx hrx, hL_spec ry hry] at heq
      rw [hinj_α1 hrx hry heq]
    · intro v
      have hv : v ∈ (polySpace m).image (fun r => aeval (α + 1) r) := by
        rw [himg_α1]; exact mem_univF2m m v
      rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
      exact ⟨aeval α r, hL_spec r hr⟩
  -- Part 2: Single-field trace collapse (Equation (1.20)):
  have hcop_q12 : IsCoprime q₁ q₂ := by
    refine hq₁_irr.coprime_iff_not_dvd.mpr fun hdvd => hne ?_
    rcases hdvd with ⟨c, hc⟩
    have hc_nz : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hq₂_mon.ne_zero)
    have hcd : c.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hc
      rw [natDegree_mul hq₁_mon.ne_zero hc_nz, hq₁_deg, hq₂_deg] at hd; omega
    have hc_c : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hcd
    rcases f2_eq_zero_or_one (c.coeff 0) with h0 | h1
    · rw [hc_c, h0, map_zero] at hc_nz; exact False.elim (hc_nz rfl)
    · rw [hc_c, h1, C_1, mul_one] at hc; exact hc
  have hM_sh : M ∈ monicShell (2 * m) := by
    rw [mem_monicShell_iff]
    exact ⟨hq₁_mon.mul hq₂_mon,
      by rw [natDegree_mul hq₁_mon.ne_zero hq₂_mon.ne_zero, hq₁_deg, hq₂_deg]; omega⟩
  have hcop_of_q : ∀ {q r : F2Poly}, q ∈ primeShell m → r ∈ polySpace m → r ≠ 0 →
      IsCoprime r q := by
    intro q r hq hr hr0
    obtain ⟨_, hqd, hqi⟩ := mem_primeShell_iff.mp hq
    refine (hqi.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm
    have hle := Polynomial.natDegree_le_of_dvd hdvd hr0
    have hlt := natDeg_lt_of_polySpace_nz hr hr0
    omega
  have hsingle_field : ∀ a : F2Poly, IsCoprime a M →
      let β₁ : F2m m := aeval α a * δ₀⁻¹ * q1d⁻¹
      let β₂ : F2m m := aeval (α + 1) a * δ₀⁻¹ * q1d⁻¹
      kloostermanSumBare m M a =
        ∑ u ∈ ((univF2m m).erase 0).erase δ₀,
          (-1 : ℝ) ^ (traceF2m (β₁ * u⁻¹ + β₂ * (Lmap u + δ₀)⁻¹)).val := by
    intro a ha_cop β₁ β₂
    have _ := ha_cop
    unfold kloostermanSumBare kloostermanSum
    simp only [mul_one]
    let RSet := ((polySpace m).erase 0).erase Δ
    -- Step 2a: Bijection `r ↦ q₁ + r` from `RSet` onto `coprimeMonicShell m M`:
    have hshell_bij : (∑ x ∈ (monicShell m).filter (fun x => IsCoprime x M),
          psi M (a * modInv x M)) =
        ∑ r ∈ RSet, psi M (a * modInv (q₁ + r) M) := by
      symm
      refine Finset.sum_bij (fun r _ => q₁ + r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [RSet, Finset.mem_erase] at hr
        obtain ⟨hrΔ, hr0, hrm⟩ := hr
        have hx_sh : q₁ + r ∈ monicShell m := by
          rcases Finset.mem_image.mp hq₁_sh with ⟨rq, hrq, hrq_eq⟩
          rw [← hrq_eq, add_assoc]
          exact Finset.mem_image.mpr ⟨rq + r, add_mem_polySpace hrq hrm, rfl⟩
        have hcop1 : IsCoprime (q₁ + r) q₁ := by
          rcases hcop_of_q hq₁ hrm hr0 with ⟨u1, v1, huv1⟩
          refine ⟨u1, u1 + v1, ?_⟩
          calc u1 * (q₁ + r) + (u1 + v1) * q₁
              = (u1 * r + v1 * q₁) + (u1 * q₁ + u1 * q₁) := by ring
            _ = 1 := by rw [huv1, f2m_add_self, add_zero]
        have hrΔ_nz : r + Δ ≠ 0 := fun hz => hrΔ ((poly_add_eq_zero_iff _ _).mp hz)
        have hq1r_eq : q₁ + r = q₂ + (r + Δ) := by
          dsimp only [Δ]
          have hc : q₂ + (r + (q₁ + q₂)) = (q₁ + r) + (q₂ + q₂) := by ring
          rw [hc, poly_add_self, add_zero]
        have hcop2 : IsCoprime (q₁ + r) q₂ := by
          rw [hq1r_eq]
          rcases hcop_of_q hq₂ (add_mem_polySpace hrm hΔ_m) hrΔ_nz with ⟨u2, v2, huv2⟩
          refine ⟨u2, u2 + v2, ?_⟩
          calc u2 * (q₂ + (r + Δ)) + (u2 + v2) * q₂
              = (u2 * (r + Δ) + v2 * q₂) + (u2 * q₂ + u2 * q₂) := by ring
            _ = 1 := by rw [huv2, f2m_add_self, add_zero]
        rw [Finset.mem_filter]
        exact ⟨hx_sh, hcop1.mul_right hcop2⟩
      · intro r₁ _ r₂ _ heq
        exact add_left_cancel heq
      · intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hx_sh, hx_cop⟩ := hx
        let r := q₁ + x
        have hrm : r ∈ polySpace m := add_mem_polySpace_of_mem_monicShell hq₁_sh hx_sh
        have hqx : q₁ + r = x := poly_add_cancel_left q₁ x
        have hr0 : r ≠ 0 := by
          intro hz
          rw [hz, add_zero] at hqx
          rw [← hqx] at hx_cop
          rcases hx_cop with ⟨u1, v1, huv1⟩
          have hunit : IsUnit q₁ :=
            isUnit_of_dvd_one ⟨u1 + v1 * q₂, by dsimp only [M] at huv1; rw [← huv1]; ring⟩
          exact hq₁_irr.not_isUnit hunit
        have hrΔ : r ≠ Δ := by
          intro hz
          have hx_q2 : x = q₂ := by
            rw [← hqx, hz]; dsimp only [Δ]
            rw [← add_assoc, poly_add_self, zero_add]
          rw [hx_q2] at hx_cop
          rcases hx_cop with ⟨u2, v2, huv2⟩
          have hunit : IsUnit q₂ :=
            isUnit_of_dvd_one ⟨u2 + v2 * q₁, by dsimp only [M] at huv2; rw [← huv2]; ring⟩
          exact hq₂_irr.not_isUnit hunit
        refine ⟨r, ?_, hqx⟩
        simp only [RSet, Finset.mem_erase]
        exact ⟨hrΔ, hr0, hrm⟩
      · intro _ _; rfl
    rw [hshell_bij]
    -- Step 2b: Bijection `r ↦ aeval α r` from `RSet` onto `((univF2m m).erase 0).erase δ₀`:
    refine Finset.sum_bij (fun r _ => aeval α r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [RSet, Finset.mem_erase] at hr ⊢
      obtain ⟨hrΔ, hr0, hrm⟩ := hr
      refine ⟨?_, ?_, mem_univF2m m _⟩
      · intro heq
        exact hrΔ (hinj_α hrm hΔ_m heq)
      · intro heq
        have h0 : aeval α r = aeval α (0 : F2Poly) := by simpa only [map_zero] using heq
        exact hr0 (hinj_α hrm (zero_mem_polySpace m) h0)
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [RSet, Finset.mem_erase] at hr₁ hr₂
      exact hinj_α hr₁.2.2 hr₂.2.2 heq
    · intro u hu
      simp only [Finset.mem_erase] at hu
      rcases hex_r u with ⟨r, hrm, rfl⟩
      refine ⟨r, ?_, rfl⟩
      simp only [RSet, Finset.mem_erase]
      exact ⟨fun h => hu.1 (congrArg (aeval α) h),
        fun h => hu.2.1 (by rw [h, map_zero]), hrm⟩
    · intro r hr
      simp only [RSet, Finset.mem_erase] at hr
      obtain ⟨hrΔ, hr0, hrm⟩ := hr
      let x := q₁ + r
      have hrΔ_nz : r + Δ ≠ 0 := fun hz => hrΔ ((poly_add_eq_zero_iff _ _).mp hz)
      have hx_q2 : x = q₂ + (r + Δ) := by
        dsimp only [x, Δ]
        have hc : q₂ + (r + (q₁ + q₂)) = (q₁ + r) + (q₂ + q₂) := by ring
        rw [hc, poly_add_self, add_zero]
      have hcop_r1 : IsCoprime r q₁ := hcop_of_q hq₁ hrm hr0
      have hcop_Δ1 : IsCoprime Δ q₁ := hcop_of_q hq₁ hΔ_m hΔ_nz
      have hcop_r2 : IsCoprime (r + Δ) q₂ :=
        hcop_of_q hq₂ (add_mem_polySpace hrm hΔ_m) hrΔ_nz
      have hcop_Δ2 : IsCoprime Δ q₂ := hcop_of_q hq₂ hΔ_m hΔ_nz
      have hcop_x1 : IsCoprime x q₁ := by
        rcases hcop_r1 with ⟨u1, v1, huv1⟩
        exact ⟨u1, u1 + v1, by
          calc u1 * (q₁ + r) + (u1 + v1) * q₁ = (u1 * r + v1 * q₁) + (u1 * q₁ + u1 * q₁) := by ring
            _ = 1 := by rw [huv1, poly_add_self, add_zero]⟩
      have hcop_x2 : IsCoprime x q₂ := by
        rcases hcop_r2 with ⟨u2, v2, huv2⟩
        exact ⟨u2, u2 + v2, by
          rw [hx_q2]
          calc u2 * (q₂ + (r + Δ)) + (u2 + v2) * q₂
              = (u2 * (r + Δ) + v2 * q₂) + (u2 * q₂ + u2 * q₂) := by ring
            _ = 1 := by rw [huv2, poly_add_self, add_zero]⟩
      have hcop_xM : IsCoprime x M := hcop_x1.mul_right hcop_x2
      -- CRT partial-fraction decomposition of `(a * modInv x M) %ₘ M`:
      let g₁ := a * modInv Δ q₁ * modInv r q₁
      let g₂ := a * modInv Δ q₂ * modInv (r + Δ) q₂
      let f₁ := g₁ %ₘ q₁
      let f₂ := g₂ %ₘ q₂
      have hf₁_m : f₁ ∈ polySpace m := hq₁_deg ▸ modByMonic_mem_polySpace (hq₁_deg ▸ hm1) g₁
      have hf₂_m : f₂ ∈ polySpace m := hq₂_deg ▸ modByMonic_mem_polySpace (hq₂_deg ▸ hm1) g₂
      let Fcrt := f₁ * q₂ + f₂ * q₁
      have hprod_2m : ∀ {f q : F2Poly}, f ∈ polySpace m → q ∈ monicShell m →
          f * q ∈ polySpace (2 * m) ∧ (f * q).coeff (2 * m - 1) = f.coeff (m - 1) := by
        intro f q hfm hqsh
        rcases Finset.mem_image.mp hqsh with ⟨rq, hrq, rfl⟩
        have hfr_sp : f * rq ∈ polySpace (2 * m - 1) := by
          rw [mem_polySpace_iff]
          by_cases hfz : f = 0
          · rw [hfz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
          · by_cases hrz : rq = 0
            · rw [hrz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
            · have hdf := natDeg_lt_of_polySpace_nz hfm hfz
              have hdr := natDeg_lt_of_polySpace_nz hrq hrz
              rw [degree_eq_natDegree (mul_ne_zero hfz hrz), natDegree_mul hfz hrz]
              exact Nat.cast_lt.mpr (by omega)
        have hfXm_sp : f * X ^ m ∈ polySpace (2 * m) := by
          rw [mem_polySpace_iff]
          by_cases hfz : f = 0
          · rw [hfz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
          · have hdf := natDeg_lt_of_polySpace_nz hfm hfz
            have hXm0 : (X ^ m : F2Poly) ≠ 0 := pow_ne_zero m X_ne_zero
            rw [degree_eq_natDegree (mul_ne_zero hfz hXm0), natDegree_mul hfz hXm0,
              natDegree_X_pow]
            exact Nat.cast_lt.mpr (by omega)
        have hfr_2m : f * rq ∈ polySpace (2 * m) := by
          rw [mem_polySpace_iff] at hfr_sp ⊢
          exact lt_of_lt_of_le hfr_sp (Nat.cast_le.mpr (by omega))
        refine ⟨by rw [mul_add]; exact add_mem_polySpace hfXm_sp hfr_2m, ?_⟩
        rw [mul_add, coeff_add,
          coeff_eq_zero_of_degree_lt (mem_polySpace_iff.mp hfr_sp), add_zero,
          mul_comm f (X ^ m), show 2 * m - 1 = (m - 1) + m by omega, coeff_X_pow_mul]
      have hFcrt_2m : Fcrt ∈ polySpace M.natDegree := by
        rw [(mem_monicShell_iff.mp hM_sh).2]
        exact add_mem_polySpace (hprod_2m hf₁_m hq₂_sh).1 (hprod_2m hf₂_m hq₁_sh).1
      have hM_dvd : M ∣ a * modInv x M + Fcrt := by
        have hM1 : 1 ≤ M.natDegree := by rw [(mem_monicShell_iff.mp hM_sh).2]; omega
        have hq1_1 : 1 ≤ q₁.natDegree := by rw [hq₁_deg]; omega
        have hq2_1 : 1 ≤ q₂.natDegree := by rw [hq₂_deg]; omega
        have hx_inv : M ∣ x * modInv x M + 1 := dvd_mul_modInv_add_one hM1 hcop_xM
        -- Check divisibility modulo `q₁`:
        have hdvd_q1 : q₁ ∣ a * modInv x M + Fcrt := by
          have h1 : q₁ ∣ r * modInv x M + 1 := by
            have hx1 : q₁ ∣ x * modInv x M + 1 := dvd_trans (dvd_mul_right q₁ q₂) hx_inv
            have hq1_m : q₁ ∣ q₁ * modInv x M := dvd_mul_right q₁ _
            have hs := dvd_add hx1 hq1_m
            have hc : (x * modInv x M + 1) + q₁ * modInv x M =
                (r * modInv x M + 1) + (q₁ * modInv x M + q₁ * modInv x M) := by
              dsimp only [x]; ring
            rwa [hc, poly_add_self, add_zero] at hs
          have h2 : q₁ ∣ Δ * modInv Δ q₁ + 1 := dvd_mul_modInv_add_one hq1_1 hcop_Δ1
          have h3 : q₁ ∣ r * modInv r q₁ + 1 := dvd_mul_modInv_add_one hq1_1 hcop_r1
          have h4 : q₁ ∣ f₁ + g₁ := by
            refine ⟨g₁ /ₘ q₁, ?_⟩
            have hq := (Polynomial.modByMonic_add_div g₁ q₁).symm
            calc f₁ + g₁ = f₁ + (f₁ + q₁ * (g₁ /ₘ q₁)) := by dsimp only [f₁]; nth_rw 2 [hq]
              _ = (f₁ + f₁) + q₁ * (g₁ /ₘ q₁) := by ring
              _ = q₁ * (g₁ /ₘ q₁) := by rw [poly_add_self, zero_add]
          have hFcrt_r : q₁ ∣ r * Fcrt + a := by
            have ha1 : q₁ ∣ r * q₂ * (f₁ + g₁) := dvd_mul_of_dvd_right h4 (r * q₂)
            have ha2 : q₁ ∣ r * f₂ * q₁ := ⟨r * f₂, by ring⟩
            have ha3 : q₁ ∣ r * g₁ * q₁ := ⟨r * g₁, by ring⟩
            have ha4 : q₁ ∣ a * modInv Δ q₁ * Δ * (r * modInv r q₁ + 1) :=
              dvd_mul_of_dvd_right h3 _
            have ha5 : q₁ ∣ a * (Δ * modInv Δ q₁ + 1) := dvd_mul_of_dvd_right h2 a
            have hs := dvd_add (dvd_add (dvd_add (dvd_add ha1 ha2) ha3) ha4) ha5
            have hq2_eq : q₂ = q₁ + Δ := by
              dsimp only [Δ]; rw [← add_assoc, poly_add_self, zero_add]
            have hc : ((r * q₂ * (f₁ + g₁) + r * f₂ * q₁) + r * g₁ * q₁ +
                a * modInv Δ q₁ * Δ * (r * modInv r q₁ + 1)) +
                a * (Δ * modInv Δ q₁ + 1) =
                (r * Fcrt + a) +
                ((r * q₁ * g₁ + r * q₁ * g₁) +
                 (r * Δ * g₁ + r * Δ * g₁) +
                 (a * modInv Δ q₁ * Δ + a * modInv Δ q₁ * Δ)) := by
              dsimp only [Fcrt, g₁]; rw [hq2_eq]; ring
            rw [hc] at hs
            simp only [poly_add_self, add_zero] at hs
            exact hs
          have hmul_r := dvd_add (dvd_mul_of_dvd_right h1 a) hFcrt_r
          have hc : a * (r * modInv x M + 1) + (r * Fcrt + a) =
              r * (a * modInv x M + Fcrt) + (a + a) := by ring
          rw [hc, poly_add_self, add_zero] at hmul_r
          exact hcop_r1.symm.dvd_of_dvd_mul_left hmul_r
        -- Check divisibility modulo `q₂`:
        have hdvd_q2 : q₂ ∣ a * modInv x M + Fcrt := by
          let r' := r + Δ
          have h1 : q₂ ∣ r' * modInv x M + 1 := by
            have hx2 : q₂ ∣ x * modInv x M + 1 := dvd_trans (dvd_mul_left q₂ q₁) hx_inv
            have hq2_m : q₂ ∣ q₂ * modInv x M := dvd_mul_right q₂ _
            have hs := dvd_add hx2 hq2_m
            have hc : (x * modInv x M + 1) + q₂ * modInv x M =
                (r' * modInv x M + 1) + (q₂ * modInv x M + q₂ * modInv x M) := by
              rw [hx_q2]; dsimp only [r']; ring
            rwa [hc, poly_add_self, add_zero] at hs
          have h2 : q₂ ∣ Δ * modInv Δ q₂ + 1 := dvd_mul_modInv_add_one hq2_1 hcop_Δ2
          have h3 : q₂ ∣ r' * modInv r' q₂ + 1 := dvd_mul_modInv_add_one hq2_1 hcop_r2
          have h4 : q₂ ∣ f₂ + g₂ := by
            refine ⟨g₂ /ₘ q₂, ?_⟩
            have hq := (Polynomial.modByMonic_add_div g₂ q₂).symm
            calc f₂ + g₂ = f₂ + (f₂ + q₂ * (g₂ /ₘ q₂)) := by dsimp only [f₂]; nth_rw 2 [hq]
              _ = (f₂ + f₂) + q₂ * (g₂ /ₘ q₂) := by ring
              _ = q₂ * (g₂ /ₘ q₂) := by rw [poly_add_self, zero_add]
          have hFcrt_r : q₂ ∣ r' * Fcrt + a := by
            have ha1 : q₂ ∣ r' * q₁ * (f₂ + g₂) := dvd_mul_of_dvd_right h4 (r' * q₁)
            have ha2 : q₂ ∣ r' * f₁ * q₂ := ⟨r' * f₁, by ring⟩
            have ha3 : q₂ ∣ r' * g₂ * q₂ := ⟨r' * g₂, by ring⟩
            have ha4 : q₂ ∣ a * modInv Δ q₂ * Δ * (r' * modInv r' q₂ + 1) :=
              dvd_mul_of_dvd_right h3 _
            have ha5 : q₂ ∣ a * (Δ * modInv Δ q₂ + 1) := dvd_mul_of_dvd_right h2 a
            have hs := dvd_add (dvd_add (dvd_add (dvd_add ha1 ha2) ha3) ha4) ha5
            have hq1_eq : q₁ = q₂ + Δ := by
              dsimp only [Δ]; rw [add_comm q₁ q₂, ← add_assoc, poly_add_self, zero_add]
            have hc : ((r' * q₁ * (f₂ + g₂) + r' * f₁ * q₂) + r' * g₂ * q₂ +
                a * modInv Δ q₂ * Δ * (r' * modInv r' q₂ + 1)) +
                a * (Δ * modInv Δ q₂ + 1) =
                (r' * Fcrt + a) +
                ((r' * q₂ * g₂ + r' * q₂ * g₂) +
                 (r' * Δ * g₂ + r' * Δ * g₂) +
                 (a * modInv Δ q₂ * Δ + a * modInv Δ q₂ * Δ)) := by
              dsimp only [Fcrt, g₂]; rw [hq1_eq]; ring
            rw [hc] at hs
            simp only [poly_add_self, add_zero] at hs
            exact hs
          have hmul_r := dvd_add (dvd_mul_of_dvd_right h1 a) hFcrt_r
          have hc : a * (r' * modInv x M + 1) + (r' * Fcrt + a) =
              r' * (a * modInv x M + Fcrt) + (a + a) := by ring
          rw [hc, poly_add_self, add_zero] at hmul_r
          exact hcop_r2.symm.dvd_of_dvd_mul_left hmul_r
        exact hcop_q12.mul_dvd hdvd_q1 hdvd_q2
      have hres_split : resInf (a * modInv x M) M = resInf g₁ q₁ + resInf g₂ q₂ := by
        have hM_mon := (mem_monicShell_iff.mp hM_sh).1
        have hM_deg := (mem_monicShell_iff.mp hM_sh).2
        have hM1 : 1 ≤ M.natDegree := by rw [hM_deg]; omega
        have hmod0 : (a * modInv x M + Fcrt) %ₘ M = 0 :=
          (dvd_iff_modByMonic_eq_zero hM_mon.ne_zero).mp hM_dvd
        rw [add_modByMonic_eq hM_mon.ne_zero,
          modByMonic_eq_self_of_mem_polySpace hM1 hFcrt_2m] at hmod0
        have hmod_eq : (a * modInv x M) %ₘ M = Fcrt := (poly_add_eq_zero_iff _ _).mp hmod0
        unfold resInf
        rw [hmod_eq, hM_deg, hq₁_deg, hq₂_deg]
        dsimp only [Fcrt, f₁, f₂]
        rw [coeff_add, (hprod_2m hf₁_m hq₂_sh).2, (hprod_2m hf₂_m hq₁_sh).2]
      -- Evaluate both residues via `resInf_eq_traceF2m_of_primeShell`:
      have haeval_mod1 : ∀ G : F2Poly, aeval α (G %ₘ q₁) = aeval α G := by
        intro G
        have hq := (Polynomial.modByMonic_add_div G q₁).symm
        conv_rhs => rw [hq]
        rw [map_add, map_mul, hroot, zero_mul, add_zero]
      have haeval_inv1 : ∀ {y : F2Poly}, IsCoprime y q₁ →
          aeval α (modInv y q₁) = (aeval α y)⁻¹ := by
        intro y hcy
        have hd := dvd_mul_modInv_add_one (hq₁_deg ▸ hm1) hcy
        rcases hd with ⟨k, hk⟩
        have h0 : aeval α (y * modInv y q₁ + 1) = 0 := by rw [hk, map_mul, hroot, zero_mul]
        rw [map_add, map_mul, map_one] at h0
        have h1 : aeval α y * aeval α (modInv y q₁) = 1 :=
          (f2m_add_eq_zero_iff _ _).mp h0
        have hy_nz : aeval α y ≠ 0 := left_ne_zero_of_mul_eq_one h1
        exact mul_left_cancel₀ hy_nz (h1.trans (mul_inv_cancel₀ hy_nz).symm)
      have haeval_inv2 : ∀ {y : F2Poly}, IsCoprime y q₂ →
          aeval (α + 1) (modInv y q₂) = (aeval (α + 1) y)⁻¹ := by
        intro y hcy
        have hd := dvd_mul_modInv_add_one (hq₂_deg ▸ hm1) hcy
        rcases hd with ⟨k, hk⟩
        have h0 : aeval (α + 1) (y * modInv y q₂ + 1) = 0 := by
          rw [hk, map_mul, hroot₂, zero_mul]
        rw [map_add, map_mul, map_one] at h0
        have h1 : aeval (α + 1) y * aeval (α + 1) (modInv y q₂) = 1 :=
          (f2m_add_eq_zero_iff _ _).mp h0
        have hy_nz : aeval (α + 1) y ≠ 0 := left_ne_zero_of_mul_eq_one h1
        exact mul_left_cancel₀ hy_nz (h1.trans (mul_inv_cancel₀ hy_nz).symm)
      have hres1 : resInf g₁ q₁ = traceF2m (β₁ * (aeval α r)⁻¹) := by
        rw [(resInf_eq_traceF2m_of_primeShell hm1 hq₁ hroot g₁).2.2,
          ← hq1d_eq_D, haeval_mod1]
        congr 1
        dsimp only [g₁, β₁, q1d]
        rw [map_mul, map_mul, haeval_inv1 hcop_Δ1, haeval_inv1 hcop_r1, div_eq_mul_inv]
        ring
      have hαX1 : aeval α (X + 1 : F2Poly) = α + 1 := by
        rw [map_add, aeval_X, map_one]
      have hΔ_α1 : aeval (α + 1) Δ = δ₀ := by
        dsimp only [δ₀]
        conv_rhs => rw [← hΔ_comp]
        rw [Polynomial.aeval_comp, hαX1]
      have hres2 : resInf g₂ q₂ = traceF2m (β₂ * (Lmap (aeval α r) + δ₀)⁻¹) := by
        rw [resInf_comp_X_add_one hm1 hq₁_sh g₂,
          (resInf_eq_traceF2m_of_primeShell hm1 hq₁ hroot (g₂.comp (X + 1))).2.2,
          ← hq1d_eq_D, haeval_mod1]
        congr 1
        have hcomp_eval : aeval α (g₂.comp (X + 1)) = aeval (α + 1) g₂ := by
          rw [Polynomial.aeval_comp, hαX1]
        rw [hcomp_eval]
        have hrΔ_eval : aeval (α + 1) (r + Δ) = Lmap (aeval α r) + δ₀ := by
          rw [map_add (aeval (α + 1)) r Δ, ← hL_spec r hrm, hΔ_α1]
        dsimp only [g₂, β₂, q1d]
        rw [map_mul, map_mul, haeval_inv2 hcop_Δ2, haeval_inv2 hcop_r2,
          hrΔ_eval, hΔ_α1, div_eq_mul_inv]
        ring
      have htr_tot : resInf (a * modInv x M) M =
          traceF2m (β₁ * (aeval α r)⁻¹ + β₂ * (Lmap (aeval α r) + δ₀)⁻¹) := by
        rw [hres_split, hres1, hres2, ← traceF2m_add hm1]
      unfold psi
      rw [htr_tot]
      rcases f2_eq_zero_or_one
          (traceF2m (β₁ * (aeval α r)⁻¹ + β₂ * (Lmap (aeval α r) + δ₀)⁻¹)) with h0 | h1
      · have hv0 : (0 : F2).val = 0 := rfl
        simp [h0, hv0]
      · have hv1 : (1 : F2).val = 1 := rfl
        simp [h1, hv1]
  -- Part 3: Unique linearized polynomial representation and Frobenius degree lower bound:
  let linPoly (c : Fin m → F2m m) : (F2m m)[X] :=
    ∑ j : Fin m, Polynomial.monomial (2 ^ (j : ℕ)) (c j)
  have hlinPoly_coeff : ∀ (c : Fin m → F2m m) (i : Fin m),
      (linPoly c).coeff (2 ^ (i : ℕ)) = c i := by
    intro c i
    dsimp only [linPoly]
    rw [poly_finset_sum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Polynomial.coeff_monomial]
      have hne_pow : 2 ^ (j : ℕ) ≠ 2 ^ (i : ℕ) := fun hp =>
        hji (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hp))
      simp [hne_pow]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hlinPoly_deg_lt : ∀ c : Fin m → F2m m, (linPoly c).degree < (2 ^ m : WithBot ℕ) := by
    intro c
    dsimp only [linPoly]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 ^ m))).mpr fun j _ => ?_
    refine lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_
    exact Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by norm_num) j.isLt)
  have hlinPoly_add : ∀ (c : Fin m → F2m m) (x y : F2m m),
      (linPoly c).eval (x + y) = (linPoly c).eval x + (linPoly c).eval y := by
    intro c x y
    dsimp only [linPoly]
    rw [poly_eval_finset_sum, poly_eval_finset_sum, poly_eval_finset_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_monomial, f2m_add_pow_two_pow, mul_add]
  have hzero_of_add : ∀ {T : F2m m → F2m m},
      (∀ x y : F2m m, T (x + y) = T x + T y) → T 0 = 0 := by
    intro T hT
    have h := congrArg (· + T 0) (hT 0 0)
    rw [add_zero, f2m_add_self, zero_add] at h
    exact h.symm
  have heq_of_basis : ∀ {T₁ T₂ : F2m m → F2m m},
      (∀ x y, T₁ (x + y) = T₁ x + T₁ y) →
      (∀ x y, T₂ (x + y) = T₂ x + T₂ y) →
      (∀ j : Fin m, T₁ (α ^ (j : ℕ)) = T₂ (α ^ (j : ℕ))) →
      ∀ u : F2m m, T₁ u = T₂ u := by
    intro T₁ T₂ hT₁ hT₂ hbas u
    have hpoly : ∀ k : ℕ, k ≤ m → ∀ r ∈ polySpace k, T₁ (aeval α r) = T₂ (aeval α r) := by
      intro k
      induction k with
      | zero =>
        intro _ r hr
        have h0 : polySpace 0 = {0} := rfl
        rw [h0, Finset.mem_singleton] at hr
        rw [hr, map_zero, hzero_of_add hT₁, hzero_of_add hT₂]
      | succ k ih =>
        intro hkm r hr
        simp only [polySpace, Finset.mem_union, Finset.mem_image] at hr
        rcases hr with hrk | ⟨v, hv, rfl⟩
        · exact ih (by omega) r hrk
        · rw [map_add, map_pow, aeval_X, hT₁, hT₂,
            hbas ⟨k, hkm⟩, ih (by omega) v hv]
    rcases hex_r u with ⟨r, hr, rfl⟩
    exact hpoly m (le_refl m) r hr
  let Ψ : (Fin m → F2m m) → (Fin m → F2m m) :=
    fun c i => (linPoly c).eval (α ^ (i : ℕ))
  have hΨ_inj : Function.Injective Ψ := by
    intro c₁ c₂ heq
    have hu_eq : ∀ u : F2m m, (linPoly c₁).eval u = (linPoly c₂).eval u :=
      heq_of_basis (hlinPoly_add c₁) (hlinPoly_add c₂) (congrFun heq)
    have hdiff_eval : ∀ u ∈ univF2m m, (linPoly (c₁ + c₂)).eval u = 0 := by
      intro u _
      have hadd_p : linPoly (c₁ + c₂) = linPoly c₁ + linPoly c₂ := by
        dsimp only [linPoly]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [Pi.add_apply, map_add]
      rw [hadd_p, Polynomial.eval_add, hu_eq u, f2m_add_self]
    have hdeg_lt : (linPoly (c₁ + c₂)).degree < ((univF2m m).card : WithBot ℕ) := by
      rw [card_univF2m hm1]; exact hlinPoly_deg_lt (c₁ + c₂)
    have hzero := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (univF2m m) hdeg_lt hdiff_eval
    funext i
    have hc0 : (linPoly (c₁ + c₂)).coeff (2 ^ (i : ℕ)) = 0 := by rw [hzero]; simp
    rw [hlinPoly_coeff (c₁ + c₂) i, Pi.add_apply] at hc0
    exact (f2m_add_eq_zero_iff _ _).mp hc0
  have hex_uniq_c : ∃! c : Fin m → F2m m,
      ∀ u : F2m m, (linPoly c).eval u = Lmap u := by
    obtain ⟨c, hc_bas⟩ :=
      Finite.surjective_of_injective hΨ_inj (fun i : Fin m => Lmap (α ^ (i : ℕ)))
    have hc_all : ∀ u : F2m m, (linPoly c).eval u = Lmap u :=
      heq_of_basis (hlinPoly_add c) hL_add (congrFun hc_bas)
    refine ⟨c, hc_all, fun c' hc' => hΨ_inj ?_⟩
    funext i
    exact (hc' (α ^ (i : ℕ))).trans (hc_all (α ^ (i : ℕ))).symm
  -- Frobenius degree lower bound `2 ^ ((m + 1) / 2 - 1) ≤ (linPoly c).natDegree`:
  have hdeg_lower : ∀ c : Fin m → F2m m,
      (∀ u : F2m m, (linPoly c).eval u = Lmap u) →
      2 ^ ((m + 1) / 2 - 1) ≤ (linPoly c).natDegree := by
    intro c hc_eval
    by_contra hlt_deg
    push Not at hlt_deg
    let h := (m + 1) / 2
    have hh_lt_m : h - 1 < m - 1 := by dsimp only [h]; omega
    -- First note `linPoly c ≠ 0` since `(linPoly c).eval 1 = Lmap 1 = 1 ≠ 0`:
    have h1_sp : (1 : F2Poly) ∈ polySpace m := by
      rw [mem_polySpace_iff, degree_one]; exact Nat.cast_lt.mpr hm1
    have hL1 : Lmap 1 = 1 := by
      have h := hL_spec 1 h1_sp
      simpa only [map_one] using h
    have hpoly_nz : linPoly c ≠ 0 := by
      intro hz
      have he1 := hc_eval 1
      rw [hz, Polynomial.eval_zero, hL1] at he1
      exact one_ne_zero he1.symm
    -- Every nonzero coefficient `c j ≠ 0` has `(j : ℕ) < h - 1`:
    have hcj_zero_ge : ∀ j : Fin m, h - 1 ≤ (j : ℕ) → c j = 0 := by
      intro j hj
      by_contra hcnz
      have hcoeff_nz : (linPoly c).coeff (2 ^ (j : ℕ)) ≠ 0 := by
        rw [hlinPoly_coeff]; exact hcnz
      have hle_deg : 2 ^ (j : ℕ) ≤ (linPoly c).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hcoeff_nz
      have hpow_ge : 2 ^ (h - 1) ≤ 2 ^ (j : ℕ) :=
        Nat.pow_le_pow_right (by norm_num) hj
      dsimp only [h] at hpow_ge
      omega
    let cNat : ℕ → F2m m := fun j => if hj : j < m then c ⟨j, hj⟩ else 0
    have hlin_trunc : linPoly c =
        ∑ j ∈ Finset.range (h - 1), Polynomial.monomial (2 ^ j) (cNat j) := by
      dsimp only [linPoly]
      have hsplit_m : m = (h - 1) + (m - (h - 1)) := by omega
      trans (∑ j ∈ Finset.range m, Polynomial.monomial (2 ^ j) (cNat j))
      · rw [← Fin.sum_univ_eq_sum_range
          (fun j => Polynomial.monomial (2 ^ j) (cNat j)) m]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [cNat]; simp [j.isLt]
      · have hrange_eq : Finset.range m = Finset.range ((h - 1) + (m - (h - 1))) :=
          congrArg Finset.range hsplit_m
        rw [hrange_eq, Finset.sum_range_add]
        have htail0 : ∑ x ∈ Finset.range (m - (h - 1)),
            Polynomial.monomial (2 ^ (h - 1 + x)) (cNat (h - 1 + x)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [Finset.mem_range] at hx
          have hxm : h - 1 + x < m := by omega
          have hc0 : cNat (h - 1 + x) = 0 := by
            dsimp only [cNat]; simp only [hxm, ↓reduceDIte]
            exact hcj_zero_ge ⟨h - 1 + x, hxm⟩ (Nat.le_add_right (h - 1) x)
          rw [hc0, map_zero]
        rw [htail0, add_zero]
    -- Step 3a: `P_frob(u) := L(u^2) + L(u)^2` vanishes on `(polySpace h).image (aeval α)`
    -- of cardinality `2^h > 2^{h - 1} ≥ deg P_frob`, forcing `cNat k = 1` whenever `cNat k ≠ 0`:
    let Pfrob : (F2m m)[X] :=
      ∑ j ∈ Finset.range (h - 1),
        Polynomial.monomial (2 ^ (j + 1)) (cNat j + (cNat j) ^ 2)
    have hPfrob_eval : ∀ u : F2m m,
        Pfrob.eval u = (linPoly c).eval (u ^ 2) + ((linPoly c).eval u) ^ 2 := by
      intro u
      rw [hlin_trunc]
      dsimp only [Pfrob]
      rw [poly_eval_finset_sum, poly_eval_finset_sum, poly_eval_finset_sum]
      have hsq_sum : ∀ s : Finset ℕ, (∑ j ∈ s, cNat j * u ^ (2 ^ j)) ^ 2 =
          ∑ j ∈ s, (cNat j) ^ 2 * (u ^ (2 ^ j)) ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s' hna ih =>
          rw [Finset.sum_insert hna, Finset.sum_insert hna, f2m_add_sq, mul_pow, ih]
      simp only [Polynomial.eval_monomial]
      rw [hsq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp1 : (u ^ 2) ^ (2 ^ j) = u ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, ← pow_succ']
      have hp2 : (u ^ (2 ^ j)) ^ 2 = u ^ (2 ^ (j + 1)) := by
        rw [← pow_mul, ← pow_succ]
      rw [hp1, hp2, add_mul]
    let Sh := (polySpace h).image (fun r => aeval α r)
    have hsub_hm : polySpace h ⊆ polySpace m := by
      intro r hr
      rw [mem_polySpace_iff] at hr ⊢
      exact lt_of_lt_of_le hr (Nat.cast_le.mpr (by dsimp only [h]; omega))
    have hSh_card : Sh.card = 2 ^ h := by
      dsimp only [Sh]
      rw [Finset.card_image_of_injOn (hinj_α.mono hsub_hm), card_polySpace]
    have hPfrob_zero_on_Sh : ∀ u ∈ Sh, Pfrob.eval u = 0 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hrh, rfl⟩
      have hr2_m : r ^ 2 ∈ polySpace m := by
        rw [mem_polySpace_iff]
        by_cases hrz : r = 0
        · rw [hrz, zero_pow (by decide : 2 ≠ 0), degree_zero]; exact WithBot.bot_lt_coe _
        · have hdr := natDeg_lt_of_polySpace_nz hrh hrz
          have hr2z : r ^ 2 ≠ 0 := pow_ne_zero 2 hrz
          rw [degree_eq_natDegree hr2z, sq, natDegree_mul hrz hrz]
          exact Nat.cast_lt.mpr (by dsimp only [h] at hdr; omega)
      rw [hPfrob_eval, hc_eval, hc_eval, ← map_pow,
        hL_spec (r ^ 2) hr2_m, hL_spec r (hsub_hm hrh), map_pow, f2m_add_self]
    have hPfrob_deg_lt : Pfrob.degree < (Sh.card : WithBot ℕ) := by
      rw [hSh_card]
      dsimp only [Pfrob]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 ^ h))).mpr fun j hj => ?_
      rw [Finset.mem_range] at hj
      refine lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_
      exact Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by norm_num) (by omega : j + 1 < h))
    have hPfrob_eq0 : Pfrob = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Sh hPfrob_deg_lt hPfrob_zero_on_Sh
    -- Step 3b: `Q_shift(u) := L(α u) + (α + 1) L(u)` vanishes on
    -- `(polySpace (m - 1)).image (aeval α)` of cardinality `2^{m - 1} > 2^{h - 1} ≥ deg Q_shift`:
    let Qshift : (F2m m)[X] :=
      ∑ j ∈ Finset.range (h - 1),
        Polynomial.monomial (2 ^ j) (cNat j * (α ^ (2 ^ j) + α + 1))
    have hQshift_eval : ∀ u : F2m m,
        Qshift.eval u = (linPoly c).eval (α * u) + (α + 1) * (linPoly c).eval u := by
      intro u
      rw [hlin_trunc]
      dsimp only [Qshift]
      rw [poly_eval_finset_sum, poly_eval_finset_sum,
        poly_eval_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_monomial, mul_pow]
      ring
    let Sm1 := (polySpace (m - 1)).image (fun r => aeval α r)
    have hsub_m1 : polySpace (m - 1) ⊆ polySpace m := by
      intro r hr
      rw [mem_polySpace_iff] at hr ⊢
      exact lt_of_lt_of_le hr (Nat.cast_le.mpr (by omega))
    have hSm1_card : Sm1.card = 2 ^ (m - 1) := by
      dsimp only [Sm1]
      rw [Finset.card_image_of_injOn (hinj_α.mono hsub_m1), card_polySpace]
    have hQshift_zero_on_Sm1 : ∀ u ∈ Sm1, Qshift.eval u = 0 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r₁, hr₁, rfl⟩
      have hXr₁_m : X * r₁ ∈ polySpace m := by
        rw [mem_polySpace_iff]
        by_cases hrz : r₁ = 0
        · rw [hrz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · have hdr := natDeg_lt_of_polySpace_nz hr₁ hrz
          rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hrz),
            natDegree_mul X_ne_zero hrz, natDegree_X]
          exact Nat.cast_lt.mpr (by omega)
      have haX : α * aeval α r₁ = aeval α (X * r₁) := by rw [map_mul, aeval_X]
      rw [hQshift_eval, haX, hc_eval, hc_eval,
        hL_spec (X * r₁) hXr₁_m, hL_spec r₁ (hsub_m1 hr₁),
        map_mul, aeval_X, f2m_add_self]
    have hQshift_deg_lt : Qshift.degree < (Sm1.card : WithBot ℕ) := by
      rw [hSm1_card]
      dsimp only [Qshift]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 ^ (m - 1)))).mpr fun j hj => ?_
      rw [Finset.mem_range] at hj
      refine lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_
      exact Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by norm_num) (by omega : j < m - 1))
    have hQshift_eq0 : Qshift = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero Sm1 hQshift_deg_lt hQshift_zero_on_Sm1
    -- Extract `k < h - 1` with `cNat k ≠ 0`:
    have hex_k : ∃ k ∈ Finset.range (h - 1), cNat k ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hpoly_nz
      rw [hlin_trunc]
      exact Finset.sum_eq_zero fun k hk => by rw [hnot k hk, map_zero]
    rcases hex_k with ⟨k, hk_range, hck_nz⟩
    have hP_coeff : Pfrob.coeff (2 ^ (k + 1)) = cNat k + (cNat k) ^ 2 := by
      dsimp only [Pfrob]
      rw [poly_finset_sum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [Polynomial.coeff_monomial]
        have hne_pow : 2 ^ (j + 1) ≠ 2 ^ (k + 1) := fun hp =>
          hjk (Nat.succ.inj (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hp))
        simp [hne_pow]
      · intro hk_not; exact False.elim (hk_not hk_range)
    rw [hPfrob_eq0, Polynomial.coeff_zero] at hP_coeff
    have hck_eq1 : cNat k = 1 := by
      have hfac : cNat k * (1 + cNat k) = 0 := by
        calc cNat k * (1 + cNat k) = cNat k + (cNat k) ^ 2 := by ring
          _ = 0 := hP_coeff.symm
      exact ((f2m_add_eq_zero_iff _ _).mp ((mul_eq_zero.mp hfac).resolve_left hck_nz)).symm
    have hQ_coeff : Qshift.coeff (2 ^ k) = cNat k * (α ^ (2 ^ k) + α + 1) := by
      dsimp only [Qshift]
      rw [poly_finset_sum_coeff, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        rw [Polynomial.coeff_monomial]
        have hne_pow : 2 ^ j ≠ 2 ^ k := fun hp =>
          hjk (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hp)
        simp [hne_pow]
      · intro hk_not; exact False.elim (hk_not hk_range)
    rw [hQshift_eq0, Polynomial.coeff_zero, hck_eq1, one_mul] at hQ_coeff
    have hα_rel : α ^ (2 ^ k) + (α + 1) = 0 := by
      rw [← add_assoc]; exact hQ_coeff.symm
    have hα_conj : α + 1 = α ^ (2 ^ k) :=
      ((f2m_add_eq_zero_iff _ _).mp hα_rel).symm
    have hq₂_root_α : aeval α q₂ = 0 := by
      dsimp only [q₂]
      rw [Polynomial.aeval_comp, map_add, aeval_X, map_one, hα_conj,
        aeval_frobeniusPow, hroot, zero_pow (pow_ne_zero k two_ne_zero)]
    have hmin : q₁ = minpoly F2 α := minpoly.eq_of_irreducible_of_monic hq₁_irr hroot hq₁_mon
    have hdvd_q12 : q₁ ∣ q₂ := hmin ▸ minpoly.dvd F2 α hq₂_root_α
    exact (hq₁_irr.coprime_iff_not_dvd.mp hcop_q12) hdvd_q12
  exact ⟨⟨hq₂, hΔ_er, hδ₀_nz, hq1d_nz, hL_bij, hL_add, hL_spec⟩,
    hsingle_field, hex_uniq_c, hdeg_lower⟩

end F2CriticalReciprocalEnergy
