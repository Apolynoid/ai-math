module

public import F2ShortKloosterman
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Wraparound Six-Fold Reciprocal Energies and Balanced-Semiprime Cancellation

This module formalizes Section 2 (**Theorem 1.1**, `thm:wraparound-semiprime`) of
`paper_f2_prime_shell_kloosterman.tex`:

* **Theorem 1.1(i)** (`thm_1_1_i_six_fold_wraparound_energy`):
  Divisor-loss-free six-fold prime reciprocal energy bound past the wraparound threshold
  `5 k = d_M`:
  `E_{+, 6}^{mod M}(𝒬̄) ≤ 15 |𝒬|^3 + 6 |𝒬|^3 · 1_{5 k > d_M} · 2^{5 k - d_M}`
  for all `3 k ≤ d_M` and `𝒬 ⊆ {p ∈ 𝒫_k : p ∤ M}`.
* General-set three-term Hölder amplification (`general_three_term_holder_sq_bound`) on arbitrary
  finite coprime subsets `𝒬, 𝒴 ⊂ 𝔽₂[T]`.
* **Theorem 1.1(ii)** (`thm_1_1_ii_balanced_typeII_monic` and `thm_1_1_ii_balanced_typeII_prime`):
  Power-saving prime-bilinear Type-II estimates across the balanced band
  `⌊(2m - 1) / 5⌋ < k ≤ ⌊m / 2⌋` on both `𝒫_k' × ℳ_{m - k}'` and `𝒫_k' × 𝒫_{m - k}'`.
* **Theorem 1.1(iii)** (`thm_1_1_iii_balanced_semiprime_bound`):
  Unconditional cancellation `|S_semi(M; a)| ≤ C₂ · (log₂ m / m^2) · 2^m` uniformly for all
  `M ∈ ℳ_{2m}`, `gcd(a, M) = 1`, and any degree-refining ordering `≼`.
-/

@[expose] public section

open Polynomial F2ShortKloosterman

set_option linter.longDeclaration false

namespace F2PrimeShellKloosterman

/-! ## Section 1: Characteristic-2 Monic Cancellation and Six-Tuple Rigidity -/

private theorem nsmul_f2Poly' (n : ℕ) (f : F2Poly) :
    n • f = if Odd n then f else 0 := by
  induction n with
  | zero =>
    have h0 : ¬ Odd 0 := by simp
    simp [h0]
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases hn : Odd n
    · have hnot : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hn.add_one
      simp [hn, hnot]
    · have hodd : Odd (n + 1) := (Nat.not_odd_iff_even.mp hn).add_one
      simp [hn, hodd]

/-- In `𝔽₂[T]`, the sum of two monic polynomials of the same degree `d` has degree `< d`
(i.e. lies in `polySpace d`). -/
theorem add_monic_same_deg_mem_polySpace {d : ℕ} {f g : F2Poly}
    (hf_mon : f.Monic) (hf_deg : f.natDegree = d)
    (hg_mon : g.Monic) (hg_deg : g.natDegree = d) :
    f + g ∈ polySpace d := by
  rw [mem_polySpace_iff]
  by_cases hfg : f + g = 0
  · rw [hfg]; exact WithBot.bot_lt_coe d
  · refine (Polynomial.degree_lt_iff_coeff_zero (f + g) d).mpr fun m hm => ?_
    rw [coeff_add]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hfc : f.coeff f.natDegree = 1 := hf_mon
      have hgc : g.coeff g.natDegree = 1 := hg_mon
      rw [hf_deg] at hfc
      rw [hg_deg] at hgc
      rw [hfc, hgc, f2_add_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hgt),
        coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hgt), add_zero]

/-- In `𝔽₂[T]`, the sum of three monic polynomials of the same degree `d` is monic of degree `d`. -/
theorem add_three_monic_same_deg {d : ℕ} {f₁ f₂ f₃ : F2Poly}
    (h₁_mon : f₁.Monic) (h₁_deg : f₁.natDegree = d)
    (h₂_mon : f₂.Monic) (h₂_deg : f₂.natDegree = d)
    (h₃_mon : f₃.Monic) (h₃_deg : f₃.natDegree = d) :
    (f₁ + f₂ + f₃).Monic ∧ (f₁ + f₂ + f₃).natDegree = d := by
  have h12 : f₁ + f₂ ∈ polySpace d :=
    add_monic_same_deg_mem_polySpace h₁_mon h₁_deg h₂_mon h₂_deg
  have hdeg_lt : (f₁ + f₂).degree < f₃.degree := by
    rw [degree_eq_natDegree h₃_mon.ne_zero, h₃_deg]
    exact mem_polySpace_iff.mp h12
  rw [add_comm (f₁ + f₂) f₃]
  exact ⟨h₃_mon.add_of_left hdeg_lt,
    (natDegree_add_eq_left_of_degree_lt hdeg_lt).trans h₃_deg⟩

/-- Coefficient of a finite sum of polynomials. -/
private theorem finset_sum_coeff {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (m : ℕ) :
    (∑ i ∈ S, f i).coeff m = ∑ i ∈ S, (f i).coeff m := by
  classical
  refine Finset.induction_on S (by simp) fun a S hna ih => ?_
  rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]

/-- Two monic irreducibles in `𝔽₂[T]` with `p ∣ q` are equal. -/
private theorem eq_of_irreducible_dvd_monic_irreducible {p q : F2Poly}
    (hp_irr : Irreducible p) (hq_mon : q.Monic) (hq_irr : Irreducible q) (hdvd : p ∣ q) :
    p = q := by
  rcases hdvd with ⟨u, hu⟩
  rcases hq_irr.isUnit_or_isUnit hu with hpu | huu
  · exact False.elim (hp_irr.not_isUnit hpu)
  · have hu1 : u = 1 := (isUnit_iff_eq_one u).mp huu
    rw [hu1, mul_one] at hu
    have _ := hq_mon
    exact hu.symm

/-- In `𝔽₂[T]`, the sum over a 4-element `Finset` of monic polynomials of degree `d` lies in
`polySpace d`. -/
private theorem sum_four_monic_mem_polySpace {d : ℕ} {S : Finset F2Poly}
    (hcard : S.card = 4) (P_hat : F2Poly → F2Poly)
    (hmon : ∀ q ∈ S, (P_hat q).Monic ∧ (P_hat q).natDegree = d) :
    (∑ q ∈ S, P_hat q) ∈ polySpace d := by
  rw [mem_polySpace_iff]
  by_cases hz : (∑ q ∈ S, P_hat q) = 0
  · rw [hz]; exact WithBot.bot_lt_coe d
  · refine (Polynomial.degree_lt_iff_coeff_zero _ d).mpr fun m hm => ?_
    rw [finset_sum_coeff]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hc1 : ∀ q ∈ S, (P_hat q).coeff d = 1 := by
        intro q hq
        obtain ⟨hmq, hdq⟩ := hmon q hq
        rw [← hdq]; exact hmq
      rw [Finset.sum_congr rfl hc1, Finset.sum_const, hcard]
      decide
    · have hc0 : ∀ q ∈ S, (P_hat q).coeff m = 0 := by
        intro q hq
        exact coeff_eq_zero_of_natDegree_lt ((hmon q hq).2 ▸ hgt)
      rw [Finset.sum_congr rfl hc0, Finset.sum_const_zero]

/-- If `q` is irreducible and divides a finite product `∏ r ∈ S, r`, then `q` divides some
`r ∈ S`. -/
private theorem exists_mem_dvd_of_irreducible_dvd_prod {q : F2Poly} (hq : Irreducible q)
    {ι : Type*} (S : Finset ι) (f : ι → F2Poly) (hdvd : q ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, q ∣ f i := by
  classical
  have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  refine Finset.induction_on S ?_ ?_ hdvd
  · intro hd1
    exact False.elim (hprime.2.1 (isUnit_of_dvd_one hd1))
  · intro a S hna ih hd
    rw [Finset.prod_insert hna] at hd
    rcases hprime.2.2 _ _ hd with hda | hdS
    · exact ⟨a, Finset.mem_insert_self a S, hda⟩
    · rcases ih hdS with ⟨i, hiS, hdi⟩
      exact ⟨i, Finset.mem_insert_of_mem hiS, hdi⟩

/-- For three pairwise distinct monic irreducibles `p₀, p₁, p₂` of degree `k`,
`U₁ := p₁ p₂ + p₀ p₂ + p₀ p₁` is coprime to `V₁ := p₀ p₁ p₂`. -/
private theorem isCoprime_half_triple {k : ℕ} {p₀ p₁ p₂ : F2Poly}
    (hp₀ : p₀.Monic ∧ p₀.natDegree = k ∧ Irreducible p₀)
    (hp₁ : p₁.Monic ∧ p₁.natDegree = k ∧ Irreducible p₁)
    (hp₂ : p₂.Monic ∧ p₂.natDegree = k ∧ Irreducible p₂)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂) :
    IsCoprime (p₁ * p₂ + p₀ * p₂ + p₀ * p₁) (p₀ * p₁ * p₂) := by
  let U₁ := p₁ * p₂ + p₀ * p₂ + p₀ * p₁
  have hnot_dvd : ∀ {q r s : F2Poly},
      q.Monic → q.natDegree = k → Irreducible q →
      r.Monic → r.natDegree = k →
      s.Monic → s.natDegree = k →
      q ≠ r → q ≠ s → ¬ q ∣ (r * s + q * (s + r)) := by
    intro q r s hqm hqd hqi hrm hrd hsm hsd hqr hqs hd
    have hrs : q ∣ r * s := by
      have hsub : r * s = (r * s + q * (s + r)) + q * (s + r) :=
        (poly_add_cancel_right (r * s) (q * (s + r))).symm
      rw [hsub]
      exact dvd_add hd (dvd_mul_right q _)
    have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
    rcases hprime.2.2 r s hrs with hdr | hds
    · exact hqr (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hqm hrm hdr (by omega)).symm
    · exact hqs (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hqm hsm hds (by omega)).symm
  have hc0 : IsCoprime U₁ p₀ := by
    refine ((Irreducible.coprime_iff_not_dvd hp₀.2.2).mpr ?_).symm
    have heq : U₁ = p₁ * p₂ + p₀ * (p₂ + p₁) := by dsimp [U₁]; ring
    rw [heq]
    exact hnot_dvd hp₀.1 hp₀.2.1 hp₀.2.2 hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1 h01 h02
  have hc1 : IsCoprime U₁ p₁ := by
    refine ((Irreducible.coprime_iff_not_dvd hp₁.2.2).mpr ?_).symm
    have heq : U₁ = p₀ * p₂ + p₁ * (p₂ + p₀) := by dsimp [U₁]; ring
    rw [heq]
    exact hnot_dvd hp₁.1 hp₁.2.1 hp₁.2.2 hp₀.1 hp₀.2.1 hp₂.1 hp₂.2.1 h01.symm h12
  have hc2 : IsCoprime U₁ p₂ := by
    refine ((Irreducible.coprime_iff_not_dvd hp₂.2.2).mpr ?_).symm
    have heq : U₁ = p₀ * p₁ + p₂ * (p₁ + p₀) := by dsimp [U₁]; ring
    rw [heq]
    exact hnot_dvd hp₂.1 hp₂.2.1 hp₂.2.2 hp₀.1 hp₀.2.1 hp₁.1 hp₁.2.1 h02.symm h12.symm
  exact (hc0.mul_right hc1).mul_right hc2

open Classical in
/-- Step 1 of Theorem 1.1(i): For `3 k ≤ d_M`, every 6-tuple `z ∈ 𝒬^6` with
`M ∣ ∑_{i = 0}^5 z_i⁻¹` either has all even multiplicities (`t = 0`) or is injective (`t = 6`). -/
private theorem six_tuple_even_or_injective {d_M k : ℕ} {M : F2Poly} {𝒬 : Finset F2Poly}
    (hM : M ∈ monicShell d_M) (hk : 1 ≤ k) (h3k : 3 * k ≤ d_M)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M))
    (z : Fin 6 → F2Poly)
    (hz : z ∈ (Fintype.piFinset (fun _ : Fin 6 => 𝒬)).filter
      (fun z => M ∣ ∑ i : Fin 6, modInv (z i) M)) :
    (∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i : Fin 6 => z i = q)).card)) ∨
      Function.Injective z := by
  have hM_mon : M.Monic := (mem_monicShell_iff.mp hM).1
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM0 : M ≠ 0 := hM_mon.ne_zero
  have hdM1 : 1 ≤ d_M := by omega
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hdM1
  have hQ_props : ∀ {q : F2Poly}, q ∈ 𝒬 →
      q.Monic ∧ q.natDegree = k ∧ Irreducible q ∧ IsCoprime q M := by
    intro q hq
    have hq_filt := Finset.mem_filter.mp (h𝒬 hq)
    obtain ⟨hmon, hkd, hirr⟩ := mem_primeShell_iff.mp hq_filt.1
    exact ⟨hmon, hkd, hirr, (Irreducible.coprime_iff_not_dvd hirr).mpr hq_filt.2⟩
  by_cases hall_even : ∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i : Fin 6 => z i = q)).card)
  · exact Or.inl hall_even
  · right
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz
    push Not at hall_even
    rcases hall_even with ⟨q_star, hq_star_Q, hodd_star⟩
    let mult : F2Poly → ℕ := fun q => (Finset.univ.filter (fun i : Fin 6 => z i = q)).card
    let 𝒪 := 𝒬.filter (fun q => Odd (mult q))
    have hq_star_O : q_star ∈ 𝒪 := Finset.mem_filter.mpr ⟨hq_star_Q, hodd_star⟩
    have hsum_mult : ∑ q ∈ 𝒬, mult q = 6 := by
      have hpart : (Finset.univ : Finset (Fin 6)) =
          𝒬.biUnion (fun q => Finset.univ.filter (fun i : Fin 6 => z i = q)) := by
        ext i; simp [hz.1 i]
      have hdisj : (𝒬 : Set F2Poly).PairwiseDisjoint
          (fun q => Finset.univ.filter (fun i : Fin 6 => z i = q)) := by
        intro q₁ _ q₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact hne (hi1.2.symm.trans hi2.2)
      have hc := congrArg Finset.card hpart
      rw [Finset.card_biUnion hdisj] at hc
      simpa [mult] using hc.symm
    have hO_even_f2 : ((𝒪.card : ℕ) : F2) = 0 := by
      have hcast := congrArg (fun n : ℕ => (n : F2)) hsum_mult
      rw [Nat.cast_sum] at hcast
      have hmod2 : ∀ q ∈ 𝒬, ((mult q : ℕ) : F2) = if Odd (mult q) then 1 else 0 := by
        intro q _
        by_cases ho : Odd (mult q)
        · rcases ho with ⟨m, hm⟩
          have ho' : Odd (mult q) := ⟨m, hm⟩
          simp only [ho', ↓reduceIte]
          rw [hm]; push_cast
          have h2 : (2 : F2) = 0 := by decide
          simp [h2]
        · have hev : Even (mult q) := Nat.not_odd_iff_even.mp ho
          rcases hev with ⟨m, hm⟩
          simp only [ho, ↓reduceIte]
          rw [hm]; push_cast; simp
      rw [Finset.sum_congr rfl hmod2, ← Finset.sum_filter] at hcast
      change ∑ _q ∈ 𝒪, (1 : F2) = ((6 : ℕ) : F2) at hcast
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hcast
      have h6 : ((6 : ℕ) : F2) = 0 := by decide
      rwa [h6] at hcast
    have hO_le6 : 𝒪.card ≤ 6 := by
      calc 𝒪.card = ∑ _q ∈ 𝒪, 1 := by simp
        _ ≤ ∑ q ∈ 𝒪, mult q := by
            refine Finset.sum_le_sum fun q hq => ?_
            rcases (Finset.mem_filter.mp hq).2 with ⟨m, hm⟩; omega
        _ ≤ ∑ q ∈ 𝒬, mult q := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 6 := hsum_mult
    have hO_pos : 1 ≤ 𝒪.card := Finset.card_pos.mpr ⟨q_star, hq_star_O⟩
    have hO_cases : 𝒪.card = 2 ∨ 𝒪.card = 4 ∨ 𝒪.card = 6 := by
      have hval : 𝒪.card = 1 ∨ 𝒪.card = 2 ∨ 𝒪.card = 3 ∨
          𝒪.card = 4 ∨ 𝒪.card = 5 ∨ 𝒪.card = 6 := by omega
      rcases hval with h1 | h2 | h3 | h4 | h5 | h6
      · rw [h1] at hO_even_f2; exact False.elim (one_ne_zero hO_even_f2)
      · exact Or.inl h2
      · rw [h3] at hO_even_f2
        have : ((3 : ℕ) : F2) = 1 := by decide
        rw [this] at hO_even_f2; exact False.elim (one_ne_zero hO_even_f2)
      · exact Or.inr (Or.inl h4)
      · rw [h5] at hO_even_f2
        have : ((5 : ℕ) : F2) = 1 := by decide
        rw [this] at hO_even_f2; exact False.elim (one_ne_zero hO_even_f2)
      · exact Or.inr (Or.inr h6)
    have hsum_collapse : (∑ i : Fin 6, modInv (z i) M) = ∑ q ∈ 𝒪, modInv q M := by
      have hpart : (Finset.univ : Finset (Fin 6)) =
          𝒬.biUnion (fun q => Finset.univ.filter (fun i : Fin 6 => z i = q)) := by
        ext i; simp [hz.1 i]
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · calc ∑ q ∈ 𝒬, ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => z i = q), modInv (z i) M
            = ∑ q ∈ 𝒬, ∑ _i ∈ Finset.univ.filter (fun i : Fin 6 => z i = q), modInv q M := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ q ∈ 𝒬, (if Odd (mult q) then modInv q M else 0) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_const, nsmul_f2Poly']
          _ = ∑ q ∈ 𝒪, modInv q M := by rw [← Finset.sum_filter]
      · intro q₁ _ q₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact hne (hi1.2.symm.trans hi2.2)
    have hdvd_O : M ∣ ∑ q ∈ 𝒪, modInv q M := hsum_collapse ▸ hz.2
    have hnot_24 : 𝒪.card ≠ 2 ∧ 𝒪.card ≠ 4 := by
      have hkill : ∀ (hFO_mem : (∑ q ∈ 𝒪, ∏ r ∈ 𝒪.erase q, r) ∈ polySpace M.natDegree),
          False := by
        intro hFO_mem
        let Pi_O : F2Poly := ∏ r ∈ 𝒪, r
        let P_hat : F2Poly → F2Poly := fun q => ∏ r ∈ 𝒪.erase q, r
        let F_O : F2Poly := ∑ q ∈ 𝒪, P_hat q
        have hmul_Pi : M ∣ Pi_O * (∑ q ∈ 𝒪, modInv q M) := dvd_mul_of_dvd_right hdvd_O Pi_O
        have hdvd_FO : M ∣ F_O := by
          have hdiff_dvd : M ∣ Pi_O * (∑ q ∈ 𝒪, modInv q M) + F_O := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.dvd_sum fun q hq => ?_
            have hPi_split : Pi_O = P_hat q * q := (Finset.prod_erase_mul 𝒪 id hq).symm
            rw [hPi_split]
            have halg : P_hat q * q * modInv q M + P_hat q =
                P_hat q * (q * modInv q M + 1) := by ring
            rw [halg]
            exact dvd_mul_of_dvd_right
              (dvd_mul_modInv_add_one hM1 (hQ_props (Finset.mem_filter.mp hq).1).2.2.2) (P_hat q)
          have hsum := dvd_add hmul_Pi hdiff_dvd
          rwa [poly_add_cancel_left] at hsum
        have hFO_zero : F_O = 0 := by
          have hmod0 : F_O %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hdvd_FO
          rwa [modByMonic_eq_self_of_mem_polySpace hM1 hFO_mem] at hmod0
        have hsplit_O : P_hat q_star = ∑ q ∈ 𝒪.erase q_star, P_hat q := by
          have h : P_hat q_star + ∑ q ∈ 𝒪.erase q_star, P_hat q = F_O :=
            Finset.add_sum_erase 𝒪 P_hat hq_star_O
          rw [hFO_zero] at h
          exact (poly_add_eq_zero_iff _ _).mp h
        have hdvd_Phat : q_star ∣ P_hat q_star := by
          rw [hsplit_O]
          refine Finset.dvd_sum fun q hq => ?_
          exact Finset.dvd_prod_of_mem _
            (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hq_star_O⟩)
        rcases exists_mem_dvd_of_irreducible_dvd_prod (hQ_props hq_star_Q).2.2.1
          (𝒪.erase q_star) id hdvd_Phat with ⟨r, hr_er, hqr_dvd⟩
        have hr_Q : r ∈ 𝒬 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr_er)).1
        have heq_rq : r = q_star :=
          (eq_of_irreducible_dvd_monic_irreducible
            (hQ_props hq_star_Q).2.2.1 (hQ_props hr_Q).1 (hQ_props hr_Q).2.2.1 hqr_dvd).symm
        exact (Finset.ne_of_mem_erase hr_er) heq_rq
      have hPhat_mon : ∀ q ∈ 𝒪,
          (∏ r ∈ 𝒪.erase q, r).Monic ∧ (∏ r ∈ 𝒪.erase q, r).natDegree = (𝒪.card - 1) * k := by
        intro q hq
        have hm : (∏ r ∈ 𝒪.erase q, r).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun r hr =>
            (hQ_props (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).1
        refine ⟨hm, ?_⟩
        rw [Polynomial.natDegree_prod_of_monic _ _ fun r hr =>
          (hQ_props (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).1]
        have hconst : ∀ r ∈ 𝒪.erase q, r.natDegree = k := fun r hr =>
          (hQ_props (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1).2.1
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hq,
          smul_eq_mul]
      refine ⟨fun hc2 => hkill ?_, fun hc4 => hkill ?_⟩
      · have hind : ∀ S : Finset F2Poly,
            (∀ q ∈ S, (∏ r ∈ 𝒪.erase q, r) ∈ polySpace M.natDegree) →
            (∑ q ∈ S, ∏ r ∈ 𝒪.erase q, r) ∈ polySpace M.natDegree := by
          intro S
          refine Finset.induction_on S (fun _ => zero_mem_polySpace _) fun a S hna ih hall => ?_
          rw [Finset.sum_insert hna]
          exact add_mem_polySpace (hall a (Finset.mem_insert_self a S))
            (ih fun q hq => hall q (Finset.mem_insert_of_mem hq))
        refine hind 𝒪 fun q hq => ?_
        obtain ⟨hm, hd⟩ := hPhat_mon q hq
        rw [mem_polySpace_iff, degree_eq_natDegree hm.ne_zero, hd, hc2, hM_deg]
        exact_mod_cast (by omega : (2 - 1) * k < d_M)
      · have hmem3k : (∑ q ∈ 𝒪, ∏ r ∈ 𝒪.erase q, r) ∈ polySpace (3 * k) := by
          refine sum_four_monic_mem_polySpace hc4 (fun q => ∏ r ∈ 𝒪.erase q, r) ?_
          intro q hq
          obtain ⟨hm, hd⟩ := hPhat_mon q hq
          rw [hc4] at hd
          exact ⟨hm, hd⟩
        rw [mem_polySpace_iff] at hmem3k ⊢
        exact lt_of_lt_of_le hmem3k (by rw [hM_deg]; exact_mod_cast h3k)
    have hO_eq6 : 𝒪.card = 6 := by
      rcases hO_cases with h2 | h4 | h6
      · exact False.elim (hnot_24.1 h2)
      · exact False.elim (hnot_24.2 h4)
      · exact h6
    have himg_sub : 𝒪 ⊆ Finset.univ.image z := by
      intro q hq
      rcases (Finset.mem_filter.mp hq).2 with ⟨m, hm⟩
      have hpos : 0 < mult q := by omega
      rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
    have hcard_img : (Finset.univ.image z).card = 6 := by
      have hge0 : 𝒪.card ≤ (Finset.univ.image z).card := Finset.card_le_card himg_sub
      have hle : (Finset.univ.image z).card ≤ (Finset.univ : Finset (Fin 6)).card :=
        Finset.card_image_le
      simp at hle
      omega
    intro i₁ i₂ hi_eq
    by_contra hi_ne
    have hsub_er : Finset.univ.image z ⊆ ((Finset.univ : Finset (Fin 6)).erase i₂).image z := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      by_cases hj : j = i₂
      · subst hj
        exact Finset.mem_image.mpr ⟨i₁, Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ _⟩, hi_eq⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
    have hlt6 : (Finset.univ.image z).card ≤ 5 := by
      calc (Finset.univ.image z).card
          ≤ (((Finset.univ : Finset (Fin 6)).erase i₂).image z).card :=
              Finset.card_le_card hsub_er
        _ ≤ ((Finset.univ : Finset (Fin 6)).erase i₂).card := Finset.card_image_le
        _ = 5 := by simp
    omega

open Classical in
/-- Step 2 of Theorem 1.1(i): Half-split Bézout algebraic properties of an injective 6-tuple in
`E_inj`. -/
private theorem six_tuple_einj_props {d_M k : ℕ} {M : F2Poly} {𝒬 : Finset F2Poly}
    (hM : M ∈ monicShell d_M) (hk : 1 ≤ k) (h3k : 3 * k ≤ d_M)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M))
    (z : Fin 6 → F2Poly)
    (hz : z ∈ ((Fintype.piFinset (fun _ : Fin 6 => 𝒬)).filter
      (fun z => M ∣ ∑ i : Fin 6, modInv (z i) M)).filter (fun z => Function.Injective z)) :
    let V₁ := z 0 * z 1 * z 2
    let U₁ := z 1 * z 2 + z 0 * z 2 + z 0 * z 1
    let V₂ := z 3 * z 4 * z 5
    let U₂ := z 4 * z 5 + z 3 * z 5 + z 3 * z 4
    let F₆ := U₁ * V₂ + V₁ * U₂
    V₁.Monic ∧ V₁.natDegree = 3 * k ∧
    V₂.Monic ∧ V₂.natDegree = 3 * k ∧
    IsCoprime U₁ V₁ ∧
    F₆ ∈ polySpace (5 * k) ∧ F₆ ≠ 0 ∧ M ∣ F₆ := by
  intro V₁ U₁ V₂ U₂ F₆
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM1 : 1 ≤ M.natDegree := by omega
  have hQ_props : ∀ {q : F2Poly}, q ∈ 𝒬 →
      q.Monic ∧ q.natDegree = k ∧ Irreducible q ∧ IsCoprime q M := by
    intro q hq
    have hq_filt := Finset.mem_filter.mp (h𝒬 hq)
    obtain ⟨hmon, hkd, hirr⟩ := mem_primeShell_iff.mp hq_filt.1
    exact ⟨hmon, hkd, hirr, (Irreducible.coprime_iff_not_dvd hirr).mpr hq_filt.2⟩
  simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz
  obtain ⟨⟨hzQ, hdvd6⟩, hinj⟩ := hz
  have hp : ∀ i : Fin 6,
      (z i).Monic ∧ (z i).natDegree = k ∧ Irreducible (z i) ∧ IsCoprime (z i) M :=
    fun i => hQ_props (hzQ i)
  have hne : ∀ {i j : Fin 6}, i ≠ j → z i ≠ z j :=
    fun hij heq => hij (hinj heq)
  have hV1_mon : V₁.Monic := ((hp 0).1.mul (hp 1).1).mul (hp 2).1
  have hV1_deg : V₁.natDegree = 3 * k := by
    dsimp [V₁]
    rw [natDegree_mul ((hp 0).1.mul (hp 1).1).ne_zero (hp 2).1.ne_zero,
      natDegree_mul (hp 0).1.ne_zero (hp 1).1.ne_zero,
      (hp 0).2.1, (hp 1).2.1, (hp 2).2.1]
    ring
  have hV2_mon : V₂.Monic := ((hp 3).1.mul (hp 4).1).mul (hp 5).1
  have hV2_deg : V₂.natDegree = 3 * k := by
    dsimp [V₂]
    rw [natDegree_mul ((hp 3).1.mul (hp 4).1).ne_zero (hp 5).1.ne_zero,
      natDegree_mul (hp 3).1.ne_zero (hp 4).1.ne_zero,
      (hp 3).2.1, (hp 4).2.1, (hp 5).2.1]
    ring
  have hU1_md : U₁.Monic ∧ U₁.natDegree = 2 * k := by
    refine add_three_monic_same_deg
      ((hp 1).1.mul (hp 2).1)
      (by rw [natDegree_mul (hp 1).1.ne_zero (hp 2).1.ne_zero, (hp 1).2.1, (hp 2).2.1]; ring)
      ((hp 0).1.mul (hp 2).1)
      (by rw [natDegree_mul (hp 0).1.ne_zero (hp 2).1.ne_zero, (hp 0).2.1, (hp 2).2.1]; ring)
      ((hp 0).1.mul (hp 1).1)
      (by rw [natDegree_mul (hp 0).1.ne_zero (hp 1).1.ne_zero, (hp 0).2.1, (hp 1).2.1]; ring)
  have hU2_md : U₂.Monic ∧ U₂.natDegree = 2 * k := by
    refine add_three_monic_same_deg
      ((hp 4).1.mul (hp 5).1)
      (by rw [natDegree_mul (hp 4).1.ne_zero (hp 5).1.ne_zero, (hp 4).2.1, (hp 5).2.1]; ring)
      ((hp 3).1.mul (hp 5).1)
      (by rw [natDegree_mul (hp 3).1.ne_zero (hp 5).1.ne_zero, (hp 3).2.1, (hp 5).2.1]; ring)
      ((hp 3).1.mul (hp 4).1)
      (by rw [natDegree_mul (hp 3).1.ne_zero (hp 4).1.ne_zero, (hp 3).2.1, (hp 4).2.1]; ring)
  have hcop1 : IsCoprime U₁ V₁ :=
    isCoprime_half_triple
      ⟨(hp 0).1, (hp 0).2.1, (hp 0).2.2.1⟩
      ⟨(hp 1).1, (hp 1).2.1, (hp 1).2.2.1⟩
      ⟨(hp 2).1, (hp 2).2.1, (hp 2).2.2.1⟩
      (hne (by decide)) (hne (by decide)) (hne (by decide))
  have hF6_mem : F₆ ∈ polySpace (5 * k) := by
    refine add_monic_same_deg_mem_polySpace
      (hU1_md.1.mul hV2_mon)
      (by rw [natDegree_mul hU1_md.1.ne_zero hV2_mon.ne_zero, hU1_md.2, hV2_deg]; ring)
      (hV1_mon.mul hU2_md.1)
      (by rw [natDegree_mul hV1_mon.ne_zero hU2_md.1.ne_zero, hV1_deg, hU2_md.2]; ring)
  have hF6_nz : F₆ ≠ 0 := by
    intro h0
    have heq : U₁ * V₂ = V₁ * U₂ := (poly_add_eq_zero_iff _ _).mp h0
    have hdvd_V : V₁ ∣ V₂ := hcop1.symm.dvd_of_dvd_mul_left ⟨U₂, heq⟩
    have hdvd_z0 : z 0 ∣ z 3 * z 4 * z 5 :=
      dvd_trans ⟨z 1 * z 2, by dsimp [V₁]; ring⟩ hdvd_V
    have hp0_prime : Prime (z 0) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (hp 0).2.2.1
    rcases hp0_prime.2.2 (z 3 * z 4) (z 5) hdvd_z0 with hd34 | hd5
    · rcases hp0_prime.2.2 (z 3) (z 4) hd34 with hd3 | hd4
      · exact hne (by decide : (0 : Fin 6) ≠ 3)
          (eq_of_irreducible_dvd_monic_irreducible (hp 0).2.2.1 (hp 3).1 (hp 3).2.2.1 hd3)
      · exact hne (by decide : (0 : Fin 6) ≠ 4)
          (eq_of_irreducible_dvd_monic_irreducible (hp 0).2.2.1 (hp 4).1 (hp 4).2.2.1 hd4)
    · exact hne (by decide : (0 : Fin 6) ≠ 5)
        (eq_of_irreducible_dvd_monic_irreducible (hp 0).2.2.1 (hp 5).1 (hp 5).2.2.1 hd5)
  have hM_dvd_F6 : M ∣ F₆ := by
    have hsum6 : (∑ i : Fin 6, modInv (z i) M) =
        modInv (z 0) M + modInv (z 1) M + modInv (z 2) M +
        modInv (z 3) M + modInv (z 4) M + modInv (z 5) M := by
      rw [Fin.sum_univ_six]
    rw [hsum6] at hdvd6
    have hmul : M ∣ (V₁ * V₂) *
        (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M +
         modInv (z 3) M + modInv (z 4) M + modInv (z 5) M) :=
      dvd_mul_of_dvd_right hdvd6 _
    have hi : ∀ i : Fin 6, M ∣ z i * modInv (z i) M + 1 :=
      fun i => dvd_mul_modInv_add_one hM1 (hp i).2.2.2
    have hdiff : M ∣ (V₁ * V₂) *
        (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M +
         modInv (z 3) M + modInv (z 4) M + modInv (z 5) M) + F₆ := by
      have halg : (V₁ * V₂) *
          (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M +
           modInv (z 3) M + modInv (z 4) M + modInv (z 5) M) + F₆ =
          (z 1 * z 2 * V₂) * (z 0 * modInv (z 0) M + 1) +
          (z 0 * z 2 * V₂) * (z 1 * modInv (z 1) M + 1) +
          (z 0 * z 1 * V₂) * (z 2 * modInv (z 2) M + 1) +
          (V₁ * (z 4 * z 5)) * (z 3 * modInv (z 3) M + 1) +
          (V₁ * (z 3 * z 5)) * (z 4 * modInv (z 4) M + 1) +
          (V₁ * (z 3 * z 4)) * (z 5 * modInv (z 5) M + 1) := by
        dsimp [F₆, U₁, U₂, V₁, V₂]; ring
      rw [halg]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (dvd_mul_of_dvd_right (hi 0) _) (dvd_mul_of_dvd_right (hi 1) _))
        (dvd_mul_of_dvd_right (hi 2) _)) (dvd_mul_of_dvd_right (hi 3) _))
        (dvd_mul_of_dvd_right (hi 4) _)) (dvd_mul_of_dvd_right (hi 5) _)
    have htot := dvd_add hmul hdiff
    rwa [poly_add_cancel_left] at htot
  exact ⟨hV1_mon, hV1_deg, hV2_mon, hV2_deg, hcop1, hF6_mem, hF6_nz, hM_dvd_F6⟩

open Classical in
/-- Step 3 of Theorem 1.1(i): Divisor-loss-free cardinality bound on injective 6-tuples `E_inj`. -/
private theorem six_tuple_einj_card_le {d_M k : ℕ} {M : F2Poly} {𝒬 : Finset F2Poly}
    (hM : M ∈ monicShell d_M) (hk : 1 ≤ k) (h3k : 3 * k ≤ d_M)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M)) :
    (((Fintype.piFinset (fun _ : Fin 6 => 𝒬)).filter
      (fun z => M ∣ ∑ i : Fin 6, modInv (z i) M)).filter
        (fun z => Function.Injective z)).card ≤
      6 * 𝒬.card ^ 3 * (if d_M < 5 * k then 2 ^ (5 * k - d_M) else 0) := by
  have hM_mon : M.Monic := (mem_monicShell_iff.mp hM).1
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM0 : M ≠ 0 := hM_mon.ne_zero
  have hdM1 : 1 ≤ d_M := by omega
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hdM1
  have hQ_props : ∀ {q : F2Poly}, q ∈ 𝒬 →
      q.Monic ∧ q.natDegree = k ∧ Irreducible q ∧ IsCoprime q M := by
    intro q hq
    have hq_filt := Finset.mem_filter.mp (h𝒬 hq)
    obtain ⟨hmon, hkd, hirr⟩ := mem_primeShell_iff.mp hq_filt.1
    exact ⟨hmon, hkd, hirr, (Irreducible.coprime_iff_not_dvd hirr).mpr hq_filt.2⟩
  let Eset := (Fintype.piFinset (fun _ : Fin 6 => 𝒬)).filter
    (fun z => M ∣ ∑ i : Fin 6, modInv (z i) M)
  let E_inj := Eset.filter (fun z => Function.Injective z)
  let V₁ : (Fin 6 → F2Poly) → F2Poly := fun z => z 0 * z 1 * z 2
  let U₁ : (Fin 6 → F2Poly) → F2Poly := fun z => z 1 * z 2 + z 0 * z 2 + z 0 * z 1
  let V₂ : (Fin 6 → F2Poly) → F2Poly := fun z => z 3 * z 4 * z 5
  let U₂ : (Fin 6 → F2Poly) → F2Poly := fun z => z 4 * z 5 + z 3 * z 5 + z 3 * z 4
  let F₆ : (Fin 6 → F2Poly) → F2Poly := fun z => U₁ z * V₂ z + V₁ z * U₂ z
  change E_inj.card ≤ _
  split_ifs with hwrap
  · let IsTriple : F2Poly → (Fin 3 → F2Poly) → Prop := fun V t =>
      (∀ i, t i ∈ 𝒬) ∧ Function.Injective t ∧ t 0 * t 1 * t 2 = V
    let canonTriple : F2Poly → (Fin 3 → F2Poly) := fun V =>
      if h : ∃ t, IsTriple V t then Classical.choose h else fun _ => 0
    have hperm_of_inj : ∀ z ∈ E_inj,
        ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
          z ⟨i.val + 3, by omega⟩ = canonTriple (V₂ z) (σ i) := by
      intro z hz
      simp only [E_inj, Eset, Finset.mem_filter, Fintype.mem_piFinset] at hz
      let tz : Fin 3 → F2Poly := fun i => z ⟨i.val + 3, by omega⟩
      have htz : IsTriple (V₂ z) tz := by
        refine ⟨fun _ => hz.1.1 _, ?_, rfl⟩
        intro i j hij
        have hfin := hz.2 hij
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      have hex : ∃ t, IsTriple (V₂ z) t := ⟨tz, htz⟩
      have hc_spec : IsTriple (V₂ z) (canonTriple (V₂ z)) := by
        dsimp [canonTriple]
        simp only [hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hmem_c : ∀ i : Fin 3, ∃ j : Fin 3, tz i = canonTriple (V₂ z) j := by
        intro i
        have hpi := hQ_props (htz.1 i)
        have hdvd_prod : tz i ∣
            canonTriple (V₂ z) 0 * canonTriple (V₂ z) 1 * canonTriple (V₂ z) 2 := by
          rw [hc_spec.2.2, ← htz.2.2]
          fin_cases i
          · change tz 0 ∣ tz 0 * tz 1 * tz 2; exact ⟨tz 1 * tz 2, by ring⟩
          · change tz 1 ∣ tz 0 * tz 1 * tz 2; exact ⟨tz 0 * tz 2, by ring⟩
          · change tz 2 ∣ tz 0 * tz 1 * tz 2; exact ⟨tz 0 * tz 1, by ring⟩
        have hp_prime : Prime (tz i) :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp hpi.2.2.1
        rcases hp_prime.2.2 _ _ hdvd_prod with hd01 | hd2
        · rcases hp_prime.2.2 _ _ hd01 with hd0 | hd1
          · exact ⟨0, eq_of_irreducible_dvd_monic_irreducible
              hpi.2.2.1 (hQ_props (hc_spec.1 0)).1 (hQ_props (hc_spec.1 0)).2.2.1 hd0⟩
          · exact ⟨1, eq_of_irreducible_dvd_monic_irreducible
              hpi.2.2.1 (hQ_props (hc_spec.1 1)).1 (hQ_props (hc_spec.1 1)).2.2.1 hd1⟩
        · exact ⟨2, eq_of_irreducible_dvd_monic_irreducible
            hpi.2.2.1 (hQ_props (hc_spec.1 2)).1 (hQ_props (hc_spec.1 2)).2.2.1 hd2⟩
      let fn : Fin 3 → Fin 3 := fun i => Classical.choose (hmem_c i)
      have hfn_spec : ∀ i : Fin 3, tz i = canonTriple (V₂ z) (fn i) :=
        fun i => Classical.choose_spec (hmem_c i)
      have hfn_inj : Function.Injective fn := by
        intro i₁ i₂ heq
        apply htz.2.1
        rw [hfn_spec i₁, hfn_spec i₂, heq]
      exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj), fun i => hfn_spec i⟩
    let target := (((𝒬 ×ˢ 𝒬) ×ˢ 𝒬) ×ˢ polySpace (5 * k - d_M)) ×ˢ
      (Finset.univ : Finset (Equiv.Perm (Fin 3)))
    have hle_target : E_inj.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn
        (fun z => if hz : z ∈ E_inj then
            ((((z 0, z 1), z 2), F₆ z /ₘ M), Classical.choose (hperm_of_inj z hz))
          else ((((0, 0), 0), 0), Equiv.refl (Fin 3))) ?_ ?_
      · intro z hz
        rw [Finset.mem_coe] at hz ⊢
        simp only [hz, ↓reduceDIte, target, Finset.mem_product, Finset.mem_univ, and_true]
        have hzQ := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        obtain ⟨_, _, _, _, _, hF6_mem, hF6_nz, hM_dvd⟩ := six_tuple_einj_props hM hk h3k h𝒬 z hz
        refine ⟨⟨⟨hzQ 0, hzQ 1⟩, hzQ 2⟩, ?_⟩
        have hmod0 : F₆ z %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hM_dvd
        have hF6_eq : F₆ z = M * (F₆ z /ₘ M) := by
          have hq := Polynomial.modByMonic_add_div (F₆ z) M
          rw [hmod0, zero_add] at hq
          exact hq.symm
        have hQ0 : F₆ z /ₘ M ≠ 0 := by
          intro h0; apply hF6_nz; change F₆ z = 0; rw [hF6_eq, h0, mul_zero]
        have hF6_deg : (F₆ z).natDegree < 5 * k :=
          natDegree_lt_of_mem_polySpace (by omega) hF6_mem
        rw [hF6_eq, natDegree_mul hM0 hQ0, hM_deg] at hF6_deg
        rw [mem_polySpace_iff, degree_eq_natDegree hQ0]
        exact_mod_cast (by omega : (F₆ z /ₘ M).natDegree < 5 * k - d_M)
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [Finset.mem_coe] at hz₁ hz₂
        simp only [hz₁, hz₂, ↓reduceDIte] at heq
        have hz0 : z₁ 0 = z₂ 0 := congrArg (fun t => t.1.1.1.1) heq
        have hz1 : z₁ 1 = z₂ 1 := congrArg (fun t => t.1.1.1.2) heq
        have hz2 : z₁ 2 = z₂ 2 := congrArg (fun t => t.1.1.2) heq
        have hQeq : F₆ z₁ /ₘ M = F₆ z₂ /ₘ M := congrArg (fun t => t.1.2) heq
        have hσeq : Classical.choose (hperm_of_inj z₁ hz₁) =
            Classical.choose (hperm_of_inj z₂ hz₂) := congrArg Prod.snd heq
        obtain ⟨hV1_mon, hV1_deg, hV2_1_mon, hV2_1_deg, hcop1, _, _, hMd1⟩ :=
          six_tuple_einj_props hM hk h3k h𝒬 z₁ hz₁
        obtain ⟨_, _, hV2_2_mon, hV2_2_deg, _, _, _, hMd2⟩ :=
          six_tuple_einj_props hM hk h3k h𝒬 z₂ hz₂
        have hF6_eq : F₆ z₁ = F₆ z₂ := by
          have h1 := Polynomial.modByMonic_add_div (F₆ z₁) M
          have h2 := Polynomial.modByMonic_add_div (F₆ z₂) M
          rw [(dvd_iff_modByMonic_eq_zero hM0).mp hMd1, zero_add] at h1
          rw [(dvd_iff_modByMonic_eq_zero hM0).mp hMd2, zero_add, ← hQeq] at h2
          exact h1.symm.trans h2
        have hU1_eq : U₁ z₁ = U₁ z₂ := by dsimp [U₁]; rw [hz0, hz1, hz2]
        have hV1_eq : V₁ z₁ = V₁ z₂ := by dsimp [V₁]; rw [hz0, hz1, hz2]
        have hbez : U₁ z₁ * (V₂ z₁ + V₂ z₂) = V₁ z₁ * (U₂ z₁ + U₂ z₂) := by
          have hsum : F₆ z₁ + F₆ z₂ = 0 := (poly_add_eq_zero_iff _ _).mpr hF6_eq
          dsimp [F₆] at hsum
          rw [← hU1_eq, ← hV1_eq] at hsum
          have halg : (U₁ z₁ * V₂ z₁ + V₁ z₁ * U₂ z₁) + (U₁ z₁ * V₂ z₂ + V₁ z₁ * U₂ z₂) =
              U₁ z₁ * (V₂ z₁ + V₂ z₂) + V₁ z₁ * (U₂ z₁ + U₂ z₂) := by ring
          rw [halg] at hsum
          exact (poly_add_eq_zero_iff _ _).mp hsum
        have hdvd_V2 : V₁ z₁ ∣ V₂ z₁ + V₂ z₂ :=
          hcop1.symm.dvd_of_dvd_mul_left ⟨U₂ z₁ + U₂ z₂, hbez⟩
        have hV2_mem : V₂ z₁ + V₂ z₂ ∈ polySpace (3 * k) :=
          add_monic_same_deg_mem_polySpace hV2_1_mon hV2_1_deg hV2_2_mon hV2_2_deg
        have hV2_diff_zero : V₂ z₁ + V₂ z₂ = 0 := by
          have hV1_1 : 1 ≤ (V₁ z₁).natDegree := by rw [hV1_deg]; omega
          have hm0 : (V₂ z₁ + V₂ z₂) %ₘ V₁ z₁ = 0 :=
            (dvd_iff_modByMonic_eq_zero hV1_mon.ne_zero).mp hdvd_V2
          rwa [modByMonic_eq_self_of_mem_polySpace hV1_1 (hV1_deg ▸ hV2_mem)] at hm0
        have hV2_eq : V₂ z₁ = V₂ z₂ := (poly_add_eq_zero_iff _ _).mp hV2_diff_zero
        let σ₁ := Classical.choose (hperm_of_inj z₁ hz₁)
        let σ₂ := Classical.choose (hperm_of_inj z₂ hz₂)
        have hσ1 : ∀ i : Fin 3, z₁ ⟨i.val + 3, by omega⟩ = canonTriple (V₂ z₁) (σ₁ i) :=
          Classical.choose_spec (hperm_of_inj z₁ hz₁)
        have hσ2 : ∀ i : Fin 3, z₂ ⟨i.val + 3, by omega⟩ = canonTriple (V₂ z₂) (σ₂ i) :=
          Classical.choose_spec (hperm_of_inj z₂ hz₂)
        have hσ12 : σ₁ = σ₂ := hσeq
        have htail_eq : ∀ i : Fin 3, z₁ ⟨i.val + 3, by omega⟩ = z₂ ⟨i.val + 3, by omega⟩ := by
          intro i; rw [hσ1 i, hσ2 i, hV2_eq, hσ12]
        funext idx
        fin_cases idx
        · exact hz0
        · exact hz1
        · exact hz2
        · exact htail_eq 0
        · exact htail_eq 1
        · exact htail_eq 2
    have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    calc E_inj.card ≤ target.card := hle_target
      _ = 6 * 𝒬.card ^ 3 * 2 ^ (5 * k - d_M) := by
          simp only [target, Finset.card_product, card_polySpace, hperm_card]; ring
  · have hemp : E_inj = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨_, _, _, _, _, hF6_mem, hF6_nz, hM_dvd⟩ := six_tuple_einj_props hM hk h3k h𝒬 z hz
      have hF6_M : F₆ z ∈ polySpace M.natDegree := by
        rw [mem_polySpace_iff] at hF6_mem ⊢
        exact lt_of_lt_of_le hF6_mem (by rw [hM_deg]; exact_mod_cast (by omega : 5 * k ≤ d_M))
      have hm0 : F₆ z %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hM_dvd
      rw [modByMonic_eq_self_of_mem_polySpace hM1 hF6_M] at hm0
      exact hF6_nz hm0
    simp [hemp]

open Classical in
/-- **Theorem 1.1(i) (`thm:wraparound-semiprime` part (i)): Divisor-loss-free wraparound
six-fold prime reciprocal energy bound.**
For `M ∈ ℳ_{d_M}` (`d_M ≥ 1`), `k ≥ 1` with `3 k ≤ d_M`, and any subset
`𝒬 ⊆ {p ∈ 𝒫_k : p ∤ M}`,
`E_{+, 6}^{mod M}(𝒬̄) ≤ 15 |𝒬|^3 + 6 |𝒬|^3 · 1_{d_M < 5 k} · 2^{5 k - d_M}`. -/
theorem thm_1_1_i_six_fold_wraparound_energy {d_M k : ℕ} {M : F2Poly} {𝒬 : Finset F2Poly}
    (hM : M ∈ monicShell d_M) (hk : 1 ≤ k) (h3k : 3 * k ≤ d_M)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M)) :
    modReciprocalEnergy M 𝒬 6 ≤
      15 * 𝒬.card ^ 3 + 6 * 𝒬.card ^ 3 * (if d_M < 5 * k then 2 ^ (5 * k - d_M) else 0) := by
  let Eset := (Fintype.piFinset (fun _ : Fin 6 => 𝒬)).filter
    (fun z => M ∣ ∑ i : Fin 6, modInv (z i) M)
  let E_even := (Fintype.piFinset (fun _ : Fin (2 * 3) => 𝒬)).filter
    (fun z => ∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i => z i = q)).card))
  let E_inj := Eset.filter (fun z => Function.Injective z)
  have hE_sub : Eset ⊆ E_even ∪ E_inj := by
    intro z hz
    rw [Finset.mem_union]
    rcases six_tuple_even_or_injective hM hk h3k h𝒬 z hz with hev | hinj
    · exact Or.inl (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hev⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hz, hinj⟩)
  have hEven_card : E_even.card ≤ 15 * 𝒬.card ^ 3 := by
    have hw := card_even_multiplicity_tuples_le 𝒬 3
    have hodf : oddDoubleFactorial 3 = 15 := by decide
    rwa [hodf] at hw
  unfold modReciprocalEnergy
  calc Eset.card ≤ (E_even ∪ E_inj).card := Finset.card_le_card hE_sub
    _ ≤ E_even.card + E_inj.card := Finset.card_union_le _ _
    _ ≤ 15 * 𝒬.card ^ 3 + 6 * 𝒬.card ^ 3 * (if d_M < 5 * k then 2 ^ (5 * k - d_M) else 0) :=
        Nat.add_le_add hEven_card (six_tuple_einj_card_le hM hk h3k h𝒬)

/-! ## Section 2: General-Set Three-Term Hölder Amplification and Balanced Type-II Bounds -/

open Classical in
private theorem general_cs_pair_bound (M a : F2Poly) (𝒬 𝒴 : Finset F2Poly)
    (α β : F2Poly → ℂ) (hM1 : 1 ≤ M.natDegree)
    (h𝒬 : ∀ p ∈ 𝒬, IsCoprime p M) (h𝒴 : ∀ y ∈ 𝒴, IsCoprime y M)
    (hα : ∀ p ∈ 𝒬, ‖α p‖ ≤ 1) (hβ : ∀ y ∈ 𝒴, ‖β y‖ ≤ 1) :
    ‖∑ p ∈ 𝒬, α p * ∑ y ∈ 𝒴, β y * psiC M (a * modInv (p * y) M)‖ ^ 2 ≤
      (𝒬.card : ℝ) *
        ∑ y ∈ 𝒴 ×ˢ 𝒴,
          |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| := by
  have hrew : (∑ p ∈ 𝒬, α p * ∑ y ∈ 𝒴, β y * psiC M (a * modInv (p * y) M)) =
      ∑ p ∈ 𝒬, α p * ∑ y ∈ 𝒴, β y * psiC M (a * modInv p M * modInv y M) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1; dsimp [psiC]; congr 1
    apply psi_congr
    have hmul := modInv_mul_congr hM1 (h𝒬 p hp) (h𝒴 y hy)
    have halg : a * modInv (p * y) M + a * modInv p M * modInv y M =
        a * (modInv (p * y) M + modInv p M * modInv y M) := by ring
    rw [halg]
    exact dvd_mul_of_dvd_right hmul a
  rw [hrew]
  let Z : F2Poly → ℂ := fun p => ∑ y ∈ 𝒴, β y * psiC M (a * modInv p M * modInv y M)
  have htri : ‖∑ p ∈ 𝒬, α p * Z p‖ ≤ ∑ p ∈ 𝒬, ‖Z p‖ := by
    calc ‖∑ p ∈ 𝒬, α p * Z p‖ ≤ ∑ p ∈ 𝒬, ‖α p * Z p‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ 𝒬, ‖Z p‖ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul]
          calc ‖α p‖ * ‖Z p‖ ≤ 1 * ‖Z p‖ :=
                mul_le_mul_of_nonneg_right (hα p hp) (norm_nonneg _)
            _ = ‖Z p‖ := one_mul _
  have hcs_p : (∑ p ∈ 𝒬, ‖Z p‖) ^ 2 ≤ (𝒬.card : ℝ) * ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow 𝒬 (fun p => ‖Z p‖) (by norm_num : (1 : ℝ) ≤ 2)
    have hsimp_norm : ∀ p : F2Poly, |‖Z p‖| = ‖Z p‖ := fun p => abs_of_nonneg (norm_nonneg _)
    simp_rw [hsimp_norm, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] at h
    exact h
  have hcast_eq : (((∑ p ∈ 𝒬, ‖Z p‖ ^ 2 : ℝ)) : ℂ) =
      ∑ y ∈ 𝒴 ×ˢ 𝒴,
        β y.1 * starRingEnd ℂ (β y.2) *
          (((∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hzp : ∀ p ∈ 𝒬, ((‖Z p‖ ^ 2 : ℝ) : ℂ) =
        ∑ y₁ ∈ 𝒴, ∑ y₂ ∈ 𝒴,
          β y₁ * starRingEnd ℂ (β y₂) *
            ((psi M (a * (modInv y₁ M + modInv y₂ M) * modInv p M) : ℝ) : ℂ) := by
      intro p _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp [Z]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [map_mul, psiC_conj]
      dsimp [psiC]
      have halg : a * modInv p M * modInv y₁ M + a * modInv p M * modInv y₂ M =
          a * (modInv y₁ M + modInv y₂ M) * modInv p M := by ring
      have hpsi_mul : psi M (a * modInv p M * modInv y₁ M) *
          psi M (a * modInv p M * modInv y₂ M) =
          psi M (a * (modInv y₁ M + modInv y₂ M) * modInv p M) := by
        rw [← psi_add, halg]
      calc (β y₁ * ↑(psi M (a * modInv p M * modInv y₁ M))) *
            ((starRingEnd ℂ) (β y₂) * ↑(psi M (a * modInv p M * modInv y₂ M)))
          = β y₁ * (starRingEnd ℂ) (β y₂) *
              ↑(psi M (a * modInv p M * modInv y₁ M) *
                psi M (a * modInv p M * modInv y₂ M)) := by push_cast; ring
        _ = _ := by rw [hpsi_mul]
    rw [Finset.sum_congr rfl hzp, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
  have hnorm_lhs : ‖(((∑ p ∈ 𝒬, ‖Z p‖ ^ 2 : ℝ)) : ℂ)‖ = ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hsum_z_le : ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 ≤
      ∑ y ∈ 𝒴 ×ˢ 𝒴,
        |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| := by
    rw [← hnorm_lhs, hcast_eq]
    calc ‖∑ y ∈ 𝒴 ×ˢ 𝒴,
            β y.1 * starRingEnd ℂ (β y.2) *
              (((∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M) : ℝ)) : ℂ)‖
        ≤ ∑ y ∈ 𝒴 ×ˢ 𝒴,
            ‖β y.1 * starRingEnd ℂ (β y.2) *
              (((∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M) : ℝ)) : ℂ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ y ∈ 𝒴 ×ˢ 𝒴,
            |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hy12 := Finset.mem_product.mp hy
            rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
            have hb12 : ‖β y.1‖ * ‖β y.2‖ ≤ 1 := by
              calc ‖β y.1‖ * ‖β y.2‖ ≤ 1 * 1 :=
                    mul_le_mul (hβ y.1 hy12.1) (hβ y.2 hy12.2) (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc ‖β y.1‖ * ‖β y.2‖ * |∑ p ∈ 𝒬, _|
                ≤ 1 * |∑ p ∈ 𝒬, _| := mul_le_mul_of_nonneg_right hb12 (abs_nonneg _)
              _ = _ := one_mul _
  calc ‖∑ p ∈ 𝒬, α p * Z p‖ ^ 2
      ≤ (∑ p ∈ 𝒬, ‖Z p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (𝒬.card : ℝ) * ∑ p ∈ 𝒬, ‖Z p‖ ^ 2 := hcs_p
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_z_le (Nat.cast_nonneg _)

open Classical in
/-- General-set three-term Hölder bound (Equation (2.3) of `paper_f2_prime_shell_kloosterman.tex`):
holds for arbitrary finite subsets `𝒬, 𝒴 ⊂ 𝔽₂[T]` of elements coprime to `M ∈ ℳ_{d_M}`. -/
theorem general_three_term_holder_sq_bound {d_M s₀ : ℕ} {M a : F2Poly}
    {𝒬 𝒴 : Finset F2Poly} {α β : F2Poly → ℂ}
    (hdM : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M) (hs₀ : 2 ≤ s₀)
    (h𝒬 : ∀ p ∈ 𝒬, IsCoprime p M) (h𝒴 : ∀ y ∈ 𝒴, IsCoprime y M)
    (hα : ∀ p ∈ 𝒬, ‖α p‖ ≤ 1) (hβ : ∀ y ∈ 𝒴, ‖β y‖ ≤ 1) :
    ‖∑ p ∈ 𝒬, α p * ∑ y ∈ 𝒴, β y * psiC M (a * modInv (p * y) M)‖ ^ 2 ≤
      (𝒬.card : ℝ) *
      (((𝒴.card ^ 2 : ℕ) : ℝ)) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
      (modReciprocalEnergy M 𝒴 4 : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
      ((2 : ℝ) ^ d_M * (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ)) ^ (1 / (2 * (s₀ : ℝ))) := by
  have hM_mon : M.Monic := (mem_monicShell_iff.mp hM).1
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hdM
  have hM0 : M ≠ 0 := hM_mon.ne_zero
  have hcs_pair := general_cs_pair_bound M a 𝒬 𝒴 α β hM1 h𝒬 h𝒴 hα hβ
  -- Step 2: Group pairs `(y₁, y₂) ∈ 𝒴 ×ˢ 𝒴` by `λ = (y₁⁻¹ + y₂⁻¹) mod M ∈ polySpace d_M`:
  let nu : F2Poly → Finset (F2Poly × F2Poly) := fun lam =>
    (𝒴 ×ˢ 𝒴).filter (fun y => (modInv y.1 M + modInv y.2 M) %ₘ M = lam)
  let F_lam : F2Poly → ℝ := fun lam => |∑ p ∈ 𝒬, psi M (a * lam * modInv p M)|
  have hpart : 𝒴 ×ˢ 𝒴 = (polySpace d_M).biUnion nu := by
    ext y
    simp only [nu, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hy
      exact ⟨(modInv y.1 M + modInv y.2 M) %ₘ M,
        hM_deg ▸ modByMonic_mem_polySpace hM1 _, hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  have hdisj : (polySpace d_M : Set F2Poly).PairwiseDisjoint nu := by
    intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y h1 h2
    simp only [nu, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hpair_eq : (∑ y ∈ 𝒴 ×ˢ 𝒴,
      |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)|) =
      ∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hconst : ∀ y ∈ nu lam,
        |∑ p ∈ 𝒬, psi M (a * (modInv y.1 M + modInv y.2 M) * modInv p M)| = F_lam lam := by
      intro y hy
      simp only [nu, Finset.mem_filter] at hy
      dsimp [F_lam]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      apply psi_congr
      have hdiv : M ∣ (modInv y.1 M + modInv y.2 M) + lam := by
        use (modInv y.1 M + modInv y.2 M) /ₘ M
        have hq := Polynomial.modByMonic_add_div (modInv y.1 M + modInv y.2 M) M
        rw [hy.2] at hq
        calc (modInv y.1 M + modInv y.2 M) + lam
            = (lam + M * ((modInv y.1 M + modInv y.2 M) /ₘ M)) + lam := by nth_rw 1 [← hq]
          _ = (lam + lam) + M * ((modInv y.1 M + modInv y.2 M) /ₘ M) := by ring
          _ = M * ((modInv y.1 M + modInv y.2 M) /ₘ M) := by rw [poly_add_self, zero_add]
      have halg : a * (modInv y.1 M + modInv y.2 M) * modInv p M + a * lam * modInv p M =
          ((modInv y.1 M + modInv y.2 M) + lam) * (a * modInv p M) := by ring
      rw [halg]
      exact dvd_mul_of_dvd_left hdiv _
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hnu_sum : ∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) = ((𝒴.card ^ 2 : ℕ) : ℝ) := by
    have hc := congrArg Finset.card hpart
    rw [Finset.card_product, Finset.card_biUnion hdisj] at hc
    exact_mod_cast ((sq 𝒴.card).trans hc).symm
  have hnu_sq : ∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) ^ 2 =
      (modReciprocalEnergy M 𝒴 4 : ℝ) := by
    have hnat : ∑ lam ∈ polySpace d_M, (nu lam).card ^ 2 = modReciprocalEnergy M 𝒴 4 := by
      have hsq_c : ∀ lam, (nu lam).card ^ 2 = (nu lam ×ˢ nu lam).card :=
        fun lam => by rw [Finset.card_product, sq]
      simp_rw [hsq_c, ← Finset.card_sigma]
      unfold modReciprocalEnergy
      refine Finset.card_bij
        (fun s _ => fun i : Fin 4 =>
          match i.val with
          | 0 => s.2.1.1
          | 1 => s.2.1.2
          | 2 => s.2.2.1
          | _ => s.2.2.2) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_product, nu, Finset.mem_filter] at hs
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => by fin_cases i <;> simp [hs.2.1.1.1, hs.2.1.1.2, hs.2.2.1.1, hs.2.2.1.2],
          ?_⟩
        rw [Fin.sum_univ_four, dvd_iff_modByMonic_eq_zero hM0]
        change (modInv s.2.1.1 M + modInv s.2.1.2 M + modInv s.2.2.1 M + modInv s.2.2.2 M) %ₘ M = 0
        have h4 : modInv s.2.1.1 M + modInv s.2.1.2 M + modInv s.2.2.1 M + modInv s.2.2.2 M =
            (modInv s.2.1.1 M + modInv s.2.1.2 M) + (modInv s.2.2.1 M + modInv s.2.2.2 M) := by ring
        rw [h4, add_modByMonic_eq hM0, hs.2.1.2, hs.2.2.2, poly_add_self]
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_sigma, Finset.mem_product, nu, Finset.mem_filter] at hs₁ hs₂
        have hp1 : s₁.2.1 = s₂.2.1 := Prod.ext (congrFun heq 0) (congrFun heq 1)
        have hp2 : s₁.2.2 = s₂.2.2 := Prod.ext (congrFun heq 2) (congrFun heq 3)
        have hlam : s₁.1 = s₂.1 := by rw [← hs₁.2.1.2, ← hs₂.2.1.2, hp1]
        rcases s₁ with ⟨l₁, q₁⟩
        rcases s₂ with ⟨l₂, q₂⟩
        dsimp only at hlam hp1 hp2
        subst hlam
        exact congrArg (Sigma.mk l₁) (Prod.ext hp1 hp2)
      · intro y hy
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
        let lam := (modInv (y 0) M + modInv (y 1) M) %ₘ M
        refine ⟨⟨lam, ((y 0, y 1), (y 2, y 3))⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_product, nu, Finset.mem_filter]
          have hlam_mem : lam ∈ polySpace d_M := hM_deg ▸ modByMonic_mem_polySpace hM1 _
          have hdvd0 := (dvd_iff_modByMonic_eq_zero hM0).mp hy.2
          rw [Fin.sum_univ_four] at hdvd0
          have h4 : modInv (y 0) M + modInv (y 1) M + modInv (y 2) M + modInv (y 3) M =
              (modInv (y 0) M + modInv (y 1) M) + (modInv (y 2) M + modInv (y 3) M) := by ring
          rw [h4, add_modByMonic_eq hM0] at hdvd0
          exact ⟨hlam_mem, ⟨⟨hy.1 0, hy.1 1⟩, rfl⟩,
            ⟨⟨hy.1 2, hy.1 3⟩, ((poly_add_eq_zero_iff _ _).mp hdvd0).symm⟩⟩
        · funext i; fin_cases i <;> rfl
    exact_mod_cast hnat
  have hmoment_2s : ∑ lam ∈ polySpace d_M, F_lam lam ^ (2 * s₀) =
      (2 : ℝ) ^ d_M * (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ) := by
    have heven_abs : ∀ lam : F2Poly, F_lam lam ^ (2 * s₀) =
        (∑ p ∈ 𝒬, psi M (a * lam * modInv p M)) ^ (2 * s₀) := fun lam => by
      dsimp [F_lam]; rw [pow_mul, pow_mul, sq_abs]
    simp_rw [heven_abs]
    have hexp : ∀ lam : F2Poly,
        (∑ p ∈ 𝒬, psi M (a * lam * modInv p M)) ^ (2 * s₀) =
        ∑ z ∈ Fintype.piFinset (fun _ : Fin (2 * s₀) => 𝒬),
          psi M (a * lam * ∑ i : Fin (2 * s₀), modInv (z i) M) := fun lam => by
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← psi_finset_sum, Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have horth : ∀ z ∈ Fintype.piFinset (fun _ : Fin (2 * s₀) => 𝒬),
        ∑ lam ∈ polySpace d_M, psi M (a * lam * ∑ i : Fin (2 * s₀), modInv (z i) M) =
        if M ∣ ∑ i : Fin (2 * s₀), modInv (z i) M then (2 : ℝ) ^ d_M else 0 :=
      fun z _ => char_orthogonality hdM hM ha _
    rw [Finset.sum_congr rfl horth, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  -- Step 3: Apply three-term Hölder with exponents `((s₀ - 1)/s₀, 1/(2 s₀), 1/(2 s₀))`:
  have hs1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ s₀)
  have hs_pos : (0 : ℝ) < (s₀ : ℝ) := by positivity
  have h1 := Real.inner_le_weight_mul_Lp_of_nonneg (polySpace d_M) hs1
    (fun lam => ((nu lam).card : ℝ)) F_lam
    (fun _ => Nat.cast_nonneg _) (fun _ => abs_nonneg _)
  have hexp1 : 1 - (s₀ : ℝ)⁻¹ = ((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s₀), Nat.cast_one]
    field_simp [ne_of_gt hs_pos]
  rw [hexp1] at h1
  have hrpow_nat : ∀ lam ∈ polySpace d_M,
      ((nu lam).card : ℝ) * F_lam lam ^ (s₀ : ℝ) = ((nu lam).card : ℝ) * (F_lam lam ^ s₀) :=
    fun _ _ => by rw [Real.rpow_natCast]
  rw [Finset.sum_congr rfl hrpow_nat] at h1
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (polySpace d_M)
    (fun lam => ((nu lam).card : ℝ)) (fun lam => F_lam lam ^ s₀)
  have hF2s : ∀ lam ∈ polySpace d_M, (F_lam lam ^ s₀) ^ 2 = F_lam lam ^ (2 * s₀) :=
    fun _ _ => by rw [← pow_mul, mul_comm]
  rw [Finset.sum_congr rfl hF2s] at hcs_sq
  have hsum_nn : 0 ≤ ∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam ^ s₀ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)
  have hrhs_nn : 0 ≤ (∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) ^ 2) *
      (∑ lam ∈ polySpace d_M, F_lam lam ^ (2 * s₀)) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _)
  have hcs_half : (∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam ^ s₀) ≤
      ((∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) ^ 2) *
        (∑ lam ∈ polySpace d_M, F_lam lam ^ (2 * s₀))) ^ (1 / 2 : ℝ) := by
    have hr := Real.rpow_le_rpow (sq_nonneg _) hcs_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_two, ← Real.rpow_mul hsum_nn,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hcs_s : (∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam ^ s₀) ^ (s₀ : ℝ)⁻¹ ≤
      (modReciprocalEnergy M 𝒴 4 : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
      ((2 : ℝ) ^ d_M * (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ)) ^ (1 / (2 * (s₀ : ℝ))) := by
    calc (∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam ^ s₀) ^ (s₀ : ℝ)⁻¹
        ≤ (((∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) ^ 2) *
            (∑ lam ∈ polySpace d_M, F_lam lam ^ (2 * s₀))) ^ (1 / 2 : ℝ)) ^ (s₀ : ℝ)⁻¹ :=
            Real.rpow_le_rpow hsum_nn hcs_half (by positivity)
      _ = ((∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) ^ 2) *
            (∑ lam ∈ polySpace d_M, F_lam lam ^ (2 * s₀))) ^ (1 / (2 * (s₀ : ℝ))) := by
            rw [← Real.rpow_mul hrhs_nn]; congr 1; field_simp [ne_of_gt hs_pos]
      _ = _ := by
            rw [Real.mul_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _), hnu_sq, hmoment_2s]
  have hholder : ∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam ≤
      (((𝒴.card ^ 2 : ℕ) : ℝ)) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
      ((modReciprocalEnergy M 𝒴 4 : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
        ((2 : ℝ) ^ d_M * (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ)) ^ (1 / (2 * (s₀ : ℝ)))) := by
    rw [hnu_sum] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hcs_s (by positivity))
  calc ‖∑ p ∈ 𝒬, α p * ∑ y ∈ 𝒴, β y * psiC M (a * modInv (p * y) M)‖ ^ 2
      ≤ (𝒬.card : ℝ) * (∑ lam ∈ polySpace d_M, ((nu lam).card : ℝ) * F_lam lam) := by
          rwa [hpair_eq] at hcs_pair
    _ ≤ (𝒬.card : ℝ) *
        ((((𝒴.card ^ 2 : ℕ) : ℝ)) ^ (((s₀ - 1 : ℕ) : ℝ) / (s₀ : ℝ)) *
          ((modReciprocalEnergy M 𝒴 4 : ℝ) ^ (1 / (2 * (s₀ : ℝ))) *
            ((2 : ℝ) ^ d_M * (modReciprocalEnergy M 𝒬 (2 * s₀) : ℝ)) ^
              (1 / (2 * (s₀ : ℝ))))) :=
          mul_le_mul_of_nonneg_left hholder (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Explicit constant `C₁ = 32` for Theorem 1.1(ii). -/
def balancedTypeIIConst : ℝ := 32

private theorem balanced_prime_card_rpow_bound {m k : ℕ}
    (hm : 10 ≤ m) (hk_lb : (2 * m - 1) / 5 < k) (hk_ub : k ≤ m / 2)
    (Pk Pmk : Finset F2Poly)
    (hPk_sub : Pk ⊆ primeShell k) (hPmk_sub : Pmk ⊆ primeShell (m - k)) :
    (63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
      (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12) ≤
      balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
  have hk1 : 1 ≤ k := by omega
  have hmk1 : 1 ≤ m - k := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by positivity
  have hPk_ub : (Pk.card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos, mul_comm]
    exact_mod_cast le_trans (Nat.mul_le_mul_left k (Finset.card_le_card hPk_sub))
      (mul_card_primeShell_le hk1)
  have hPmk_ub : (Pmk.card : ℝ) ≤ (2 : ℝ) ^ (m - k) / ((m - k : ℕ) : ℝ) := by
    rw [le_div_iff₀ hmk_pos, mul_comm]
    exact_mod_cast le_trans (Nat.mul_le_mul_left (m - k) (Finset.card_le_card hPmk_sub))
      (mul_card_primeShell_le hmk1)
  have hk_ge_m3 : (m : ℝ) / 3 ≤ (k : ℝ) := by
    have : m ≤ 3 * k := by omega
    have hc : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hmk_ge_m2 : (m : ℝ) / 2 ≤ ((m - k : ℕ) : ℝ) := by
    have : m ≤ 2 * (m - k) := by omega
    have hc : (m : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hPk_ub2 : (Pk.card : ℝ) ≤ 3 * (2 : ℝ) ^ (k : ℝ) / (m : ℝ) := by
    rw [Real.rpow_natCast]
    calc (Pk.card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := hPk_ub
      _ ≤ (2 : ℝ) ^ k / ((m : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk_ge_m3
      _ = 3 * (2 : ℝ) ^ k / (m : ℝ) := by ring
  have hPmk_ub2 : (Pmk.card : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) - (k : ℝ)) / (m : ℝ) := by
    have hsub : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega : k ≤ m)
    have h2sub : (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ ((m : ℝ) - (k : ℝ)) := by
      rw [← hsub, Real.rpow_natCast]
    rw [← h2sub]
    calc (Pmk.card : ℝ) ≤ (2 : ℝ) ^ (m - k) / ((m - k : ℕ) : ℝ) := hPmk_ub
      _ ≤ (2 : ℝ) ^ (m - k) / ((m : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmk_ge_m2
      _ = 2 * (2 : ℝ) ^ (m - k) / (m : ℝ) := by ring
  have hc_le : (63 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (5 / 6 : ℝ) ≤
      balancedTypeIIConst := by
    unfold balancedTypeIIConst
    have h63 : (63 : ℝ) ^ (1 / 12 : ℝ) ≤ 2 := by
      have : (63 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
      calc (63 : ℝ) ^ (1 / 12 : ℝ) ≤ ((2 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) this (by norm_num)
        _ = 2 := by
            rw [← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
    have h3 : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have h2 : (2 : ℝ) ^ (5 / 6 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (5 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (63 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (5 / 6 : ℝ)
        ≤ 2 * 3 * 2 := by gcongr
      _ ≤ 32 := by norm_num
  have halg_rhs :
      (63 : ℝ) ^ (1 / 12 : ℝ) *
      (3 * (2 : ℝ) ^ (k : ℝ) / (m : ℝ)) ^ (3 / 4 : ℝ) *
      (2 * (2 : ℝ) ^ ((m : ℝ) - (k : ℝ)) / (m : ℝ)) ^ (5 / 6 : ℝ) *
      (2 : ℝ) ^ (5 * (k : ℝ) / 12) =
      ((63 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (5 / 6 : ℝ)) *
      (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hm_merge : ((m : ℝ) ^ (3 / 4 : ℝ))⁻¹ * ((m : ℝ) ^ (5 / 6 : ℝ))⁻¹ =
        (m : ℝ) ^ (-19 / 12 : ℝ) := by
      rw [← Real.rpow_neg (le_of_lt hm_pos), ← Real.rpow_neg (le_of_lt hm_pos),
        ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have h2_merge : (2 : ℝ) ^ ((k : ℝ) * (3 / 4 : ℝ)) *
        (2 : ℝ) ^ (((m : ℝ) - (k : ℝ)) * (5 / 6 : ℝ)) *
        (2 : ℝ) ^ (5 * (k : ℝ) / 12) =
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc (63 : ℝ) ^ (1 / 12 : ℝ) *
          ((3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (3 / 4 : ℝ)) / (m : ℝ) ^ (3 / 4 : ℝ)) *
          ((2 : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (((m : ℝ) - (k : ℝ)) * (5 / 6 : ℝ)) /
            (m : ℝ) ^ (5 / 6 : ℝ)) *
          (2 : ℝ) ^ (5 * (k : ℝ) / 12)
        = ((63 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (5 / 6 : ℝ)) *
          (((m : ℝ) ^ (3 / 4 : ℝ))⁻¹ * ((m : ℝ) ^ (5 / 6 : ℝ))⁻¹) *
          ((2 : ℝ) ^ ((k : ℝ) * (3 / 4 : ℝ)) *
            (2 : ℝ) ^ (((m : ℝ) - (k : ℝ)) * (5 / 6 : ℝ)) *
            (2 : ℝ) ^ (5 * (k : ℝ) / 12)) := by ring
      _ = _ := by rw [hm_merge, h2_merge]
  calc (63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
        (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12)
      ≤ (63 : ℝ) ^ (1 / 12 : ℝ) *
        (3 * (2 : ℝ) ^ (k : ℝ) / (m : ℝ)) ^ (3 / 4 : ℝ) *
        (2 * (2 : ℝ) ^ ((m : ℝ) - (k : ℝ)) / (m : ℝ)) ^ (5 / 6 : ℝ) *
        (2 : ℝ) ^ (5 * (k : ℝ) / 12) := by gcongr
    _ = ((63 : ℝ) ^ (1 / 12 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (5 / 6 : ℝ)) *
        (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) :=
        halg_rhs
    _ ≤ balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by gcongr

open Classical in
/-- **Theorem 1.1(ii), Equation (1.4) (`eq:typeII-prime-balanced`): Prime-by-prime balanced
Type-II power saving across `⌊(2m - 1) / 5⌋ < k ≤ ⌊m / 2⌋`.** -/
theorem thm_1_1_ii_balanced_typeII_prime {m k : ℕ} {M a : F2Poly}
    {α β : F2Poly → ℂ}
    (hm : 10 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha : IsCoprime a M)
    (hk_lb : (2 * m - 1) / 5 < k) (hk_ub : k ≤ m / 2)
    (hα : ∀ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M), ‖α p‖ ≤ 1)
    (hβ : ∀ q ∈ (primeShell (m - k)).filter (fun q => ¬ q ∣ M), ‖β q‖ ≤ 1) :
    let Pk := (primeShell k).filter (fun p => ¬ p ∣ M)
    let Pmk := (primeShell (m - k)).filter (fun q => ¬ q ∣ M)
    ‖∑ p₁ ∈ Pk, α p₁ * ∑ p₂ ∈ Pmk, β p₂ * psiC M (a * modInv (p₁ * p₂) M)‖ ≤
      (63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
        (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12) ∧
    (63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
        (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12) ≤
      balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
  intro Pk Pmk
  have hk1 : 1 ≤ k := by omega
  have hmk1 : 1 ≤ m - k := by omega
  have h3k : 3 * k ≤ 2 * m := by omega
  have h5k : 2 * m ≤ 5 * k := by omega
  have h3mk_lt : (2 * 2 - 1) * (m - k) < 2 * m := by omega
  have hcop_Pk : ∀ p ∈ Pk, IsCoprime p M := by
    intro p hp
    have hf := Finset.mem_filter.mp hp
    exact (Irreducible.coprime_iff_not_dvd (mem_primeShell_iff.mp hf.1).2.2).mpr hf.2
  have hcop_Pmk : ∀ q ∈ Pmk, IsCoprime q M := by
    intro q hq
    have hf := Finset.mem_filter.mp hq
    exact (Irreducible.coprime_iff_not_dvd (mem_primeShell_iff.mp hf.1).2.2).mpr hf.2
  -- First inequality: `≤ 63^{1/12} |Pk|^{3/4} |Pmk|^{5/6} 2^{5k / 12}`
  have hfirst : ‖∑ p₁ ∈ Pk, α p₁ * ∑ p₂ ∈ Pmk, β p₂ * psiC M (a * modInv (p₁ * p₂) M)‖ ≤
      (63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
        (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12) := by
    by_cases hPk0 : Pk.card = 0
    · rw [Finset.card_eq_zero.mp hPk0, Finset.sum_empty, norm_zero]
      positivity
    by_cases hPmk0 : Pmk.card = 0
    · have h0 : ∀ p₁ ∈ Pk, α p₁ * ∑ p₂ ∈ Pmk, β p₂ * psiC M (a * modInv (p₁ * p₂) M) = 0 := by
        intro p₁ _
        rw [Finset.card_eq_zero.mp hPmk0, Finset.sum_empty, mul_zero]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, norm_zero]
      positivity
    have hPk_pos : (0 : ℝ) < (Pk.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hPk0
    have hPmk_pos : (0 : ℝ) < (Pmk.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hPmk0
    have hsq := general_three_term_holder_sq_bound (s₀ := 3) (by omega) hM ha (by omega)
      hcop_Pk hcop_Pmk hα hβ
    have hE4 : (modReciprocalEnergy M Pmk 4 : ℝ) ≤ 3 * (Pmk.card : ℝ) ^ 2 := by
      have hw := (lemma_3_2_prime_reciprocal_wick hM hmk1 (s₀ := 2) (by omega) h3mk_lt
        (Finset.Subset.refl Pmk)).1
      have hodf2 : oddDoubleFactorial 2 = 3 := by decide
      rw [hodf2] at hw
      exact_mod_cast hw
    have hE6 : (2 : ℝ) ^ (2 * m) * (modReciprocalEnergy M Pk 6 : ℝ) ≤
        21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k) := by
      have hw := thm_1_1_i_six_fold_wraparound_energy hM hk1 h3k (Finset.Subset.refl Pk)
      have hle21 : 15 * Pk.card ^ 3 +
          6 * Pk.card ^ 3 * (if 2 * m < 5 * k then 2 ^ (5 * k - 2 * m) else 0) ≤
          21 * Pk.card ^ 3 * 2 ^ (5 * k - 2 * m) := by
        split_ifs
        · have h15 : 15 * Pk.card ^ 3 * 1 ≤ 15 * Pk.card ^ 3 * 2 ^ (5 * k - 2 * m) :=
            Nat.mul_le_mul_left _ Nat.one_le_two_pow
          linarith
        · have heq : 5 * k - 2 * m = 0 := by omega
          rw [heq, pow_zero, mul_one]; omega
      have hw_r : (modReciprocalEnergy M Pk 6 : ℝ) ≤
          21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k - 2 * m) := by
        exact_mod_cast le_trans hw hle21
      calc (2 : ℝ) ^ (2 * m) * (modReciprocalEnergy M Pk 6 : ℝ)
          ≤ (2 : ℝ) ^ (2 * m) * (21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k - 2 * m)) :=
              mul_le_mul_of_nonneg_left hw_r (by positivity)
        _ = 21 * (Pk.card : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (5 * k - 2 * m)) := by ring
        _ = 21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k) := by
              rw [← pow_add, show 2 * m + (5 * k - 2 * m) = 5 * k by omega]
    have hsq_le : ‖∑ p₁ ∈ Pk, α p₁ * ∑ p₂ ∈ Pmk, β p₂ * psiC M (a * modInv (p₁ * p₂) M)‖ ^ 2 ≤
        ((63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
          (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12)) ^ 2 := by
      have hrhs_eq :
          (Pk.card : ℝ) * (((Pmk.card ^ 2 : ℕ) : ℝ)) ^ (((3 - 1 : ℕ) : ℝ) / (3 : ℝ)) *
          (3 * (Pmk.card : ℝ) ^ 2) ^ (1 / (2 * (3 : ℝ))) *
          (21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k)) ^ (1 / (2 * (3 : ℝ))) =
          ((63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
            (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12)) ^ 2 := by
        push_cast
        rw [show (1 : ℝ) / (2 * 3) = (1 / 6 : ℝ) by norm_num]
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
        rw [← Real.rpow_two ((Pmk.card : ℝ)),
          ← Real.rpow_mul (le_of_lt hPmk_pos),
          ← Real.rpow_mul (le_of_lt hPmk_pos),
          ← Real.rpow_natCast ((Pk.card : ℝ)) 3,
          ← Real.rpow_mul (le_of_lt hPk_pos),
          ← Real.rpow_natCast (2 : ℝ) (5 * k),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast ((63 : ℝ) ^ (1 / 12 : ℝ)) 2,
          ← Real.rpow_natCast ((Pk.card : ℝ) ^ (3 / 4 : ℝ)) 2,
          ← Real.rpow_natCast ((Pmk.card : ℝ) ^ (5 / 6 : ℝ)) 2,
          ← Real.rpow_natCast ((2 : ℝ) ^ (5 * (k : ℝ) / 12)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 63),
          ← Real.rpow_mul (le_of_lt hPk_pos),
          ← Real.rpow_mul (le_of_lt hPmk_pos),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h63 : (3 : ℝ) ^ (1 / 6 : ℝ) * (21 : ℝ) ^ (1 / 6 : ℝ) = (63 : ℝ) ^ (1 / 6 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        have hPk_comb : (Pk.card : ℝ) * (Pk.card : ℝ) ^ ((3 : ℝ) * (1 / 6 : ℝ)) =
            (Pk.card : ℝ) ^ ((3 / 4 : ℝ) * (2 : ℕ)) := by
          nth_rw 1 [← Real.rpow_one (Pk.card : ℝ)]
          rw [← Real.rpow_add hPk_pos]
          congr 1; norm_num
        have hPmk_comb : (Pmk.card : ℝ) ^ ((2 : ℝ) * (2 / 3 : ℝ)) *
            (Pmk.card : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ)) =
            (Pmk.card : ℝ) ^ ((5 / 6 : ℝ) * (2 : ℕ)) := by
          rw [← Real.rpow_add hPmk_pos]
          congr 1; norm_num
        have h2_comb : (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)) =
            (2 : ℝ) ^ ((5 * (k : ℝ) / 12) * (2 : ℕ)) := by
          congr 1; push_cast; ring
        have h63' : (63 : ℝ) ^ (1 / 6 : ℝ) = (63 : ℝ) ^ ((1 / 12 : ℝ) * (2 : ℕ)) := by
          congr 1; norm_num
        calc (Pk.card : ℝ) * (Pmk.card : ℝ) ^ ((2 : ℝ) * (2 / 3 : ℝ)) *
              ((3 : ℝ) ^ (1 / 6 : ℝ) * (Pmk.card : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ))) *
              ((21 : ℝ) ^ (1 / 6 : ℝ) * (Pk.card : ℝ) ^ ((3 : ℕ) * (1 / 6 : ℝ)) *
                (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)))
            = ((3 : ℝ) ^ (1 / 6 : ℝ) * (21 : ℝ) ^ (1 / 6 : ℝ)) *
              ((Pk.card : ℝ) * (Pk.card : ℝ) ^ ((3 : ℝ) * (1 / 6 : ℝ))) *
              ((Pmk.card : ℝ) ^ ((2 : ℝ) * (2 / 3 : ℝ)) *
                (Pmk.card : ℝ) ^ ((2 : ℝ) * (1 / 6 : ℝ))) *
              (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)) := by push_cast; ring
          _ = _ := by rw [h63, h63', hPk_comb, hPmk_comb, h2_comb]
      calc ‖∑ p₁ ∈ Pk, α p₁ * ∑ p₂ ∈ Pmk, β p₂ * psiC M (a * modInv (p₁ * p₂) M)‖ ^ 2
          ≤ (Pk.card : ℝ) * (((Pmk.card ^ 2 : ℕ) : ℝ)) ^ (((3 - 1 : ℕ) : ℝ) / (3 : ℝ)) *
              (modReciprocalEnergy M Pmk 4 : ℝ) ^ (1 / (2 * (3 : ℝ))) *
              ((2 : ℝ) ^ (2 * m) * (modReciprocalEnergy M Pk (2 * 3) : ℝ)) ^
                (1 / (2 * (3 : ℝ))) := hsq
        _ ≤ (Pk.card : ℝ) * (((Pmk.card ^ 2 : ℕ) : ℝ)) ^ (((3 - 1 : ℕ) : ℝ) / (3 : ℝ)) *
              (3 * (Pmk.card : ℝ) ^ 2) ^ (1 / (2 * (3 : ℝ))) *
              (21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k)) ^ (1 / (2 * (3 : ℝ))) := by
              gcongr
        _ = _ := hrhs_eq
    have hrhs_nn : 0 ≤ (63 : ℝ) ^ (1 / 12 : ℝ) * (Pk.card : ℝ) ^ (3 / 4 : ℝ) *
        (Pmk.card : ℝ) ^ (5 / 6 : ℝ) * (2 : ℝ) ^ (5 * (k : ℝ) / 12) := by positivity
    rw [sq, sq] at hsq_le
    exact nonneg_le_nonneg_of_sq_le_sq hrhs_nn hsq_le
  exact ⟨hfirst, balanced_prime_card_rpow_bound hm hk_lb hk_ub Pk Pmk
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩

open Classical in
/-- **Theorem 1.1(ii), Equation (1.3) (`eq:typeII-monic-balanced`): Prime-by-monic balanced
Type-II power saving across `⌊(2m - 1) / 5⌋ < k ≤ ⌊m / 2⌋`.** -/
theorem thm_1_1_ii_balanced_typeII_monic {m k : ℕ} {M a : F2Poly}
    {α β : F2Poly → ℂ}
    (hm : 10 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha : IsCoprime a M)
    (hk_lb : (2 * m - 1) / 5 < k) (hk_ub : k ≤ m / 2)
    (hα : ∀ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M), ‖α p‖ ≤ 1)
    (hβ : ∀ y ∈ (monicShell (m - k)).filter (fun y => IsCoprime y M), ‖β y‖ ≤ 1) :
    ‖primeTypeIISum m k M a α β‖ ≤
      balancedTypeIIConst * (m : ℝ) ^ (-5 / 12 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
  let Pk := (primeShell k).filter (fun p => ¬ p ∣ M)
  let Mmk := (monicShell (m - k)).filter (fun y => IsCoprime y M)
  change ‖∑ p ∈ Pk, α p * ∑ y ∈ Mmk, β y * psiC M (a * modInv (p * y) M)‖ ≤ _
  by_cases hPk0 : Pk.card = 0
  · rw [Finset.card_eq_zero.mp hPk0, Finset.sum_empty, norm_zero]
    unfold balancedTypeIIConst
    positivity
  have hPk_pos : (0 : ℝ) < (Pk.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hPk0
  have hk1 : 1 ≤ k := by omega
  have hmk1 : 1 ≤ m - k := by omega
  have h3k : 3 * k ≤ 2 * m := by omega
  have h3mk : 3 * (m - k) ≤ 2 * m := by omega
  have hcop_Pk : ∀ p ∈ Pk, IsCoprime p M := by
    intro p hp
    have hf := Finset.mem_filter.mp hp
    exact (Irreducible.coprime_iff_not_dvd (mem_primeShell_iff.mp hf.1).2.2).mpr hf.2
  have hcop_Mmk : ∀ y ∈ Mmk, IsCoprime y M := fun _ hy => (Finset.mem_filter.mp hy).2
  have hsq := general_three_term_holder_sq_bound (s₀ := 3) (by omega) hM ha (by omega)
    hcop_Pk hcop_Mmk hα hβ
  have hMmk_card : (Mmk.card : ℝ) ≤ (2 : ℝ) ^ (m - k) := by
    have h1 : Mmk.card ≤ (monicShell (m - k)).card := Finset.card_filter_le _ _
    rw [card_monicShell] at h1
    exact_mod_cast h1
  have hE4 : (modReciprocalEnergy M Mmk 4 : ℝ) ≤ (7 * m ^ 4 : ℕ) * (2 : ℝ) ^ (2 * (m - k)) := by
    have hsub : Mmk ⊆ (ultrametricBox (X ^ (m - k)) (m - k)).filter (fun y => IsCoprime y M) :=
      Finset.Subset.refl Mmk
    have hw := lemma_3_1_four_point_reciprocal_energy (by omega : 6 ≤ 2 * m) hM hmk1 h3mk hsub
    rw [card_ultrametricBox] at hw
    have hm4 : 6 + (m - k) ^ 4 ≤ 7 * m ^ 4 := by
      have hle : (m - k) ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h1 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
      omega
    have hw2 : modReciprocalEnergy M Mmk 4 ≤ (7 * m ^ 4) * (2 ^ (m - k)) ^ 2 :=
      le_trans hw (Nat.mul_le_mul_right _ hm4)
    rw [← pow_mul, mul_comm (m - k) 2] at hw2
    exact_mod_cast hw2
  have hE6 : (2 : ℝ) ^ (2 * m) * (modReciprocalEnergy M Pk 6 : ℝ) ≤
      21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k) := by
    have hw := thm_1_1_i_six_fold_wraparound_energy hM hk1 h3k (Finset.Subset.refl Pk)
    have hle21 : 15 * Pk.card ^ 3 +
        6 * Pk.card ^ 3 * (if 2 * m < 5 * k then 2 ^ (5 * k - 2 * m) else 0) ≤
        21 * Pk.card ^ 3 * 2 ^ (5 * k - 2 * m) := by
      split_ifs
      · have h15 : 15 * Pk.card ^ 3 * 1 ≤ 15 * Pk.card ^ 3 * 2 ^ (5 * k - 2 * m) :=
          Nat.mul_le_mul_left _ Nat.one_le_two_pow
        linarith
      · have heq : 5 * k - 2 * m = 0 := by omega
        rw [heq, pow_zero, mul_one]; omega
    have hw_r : (modReciprocalEnergy M Pk 6 : ℝ) ≤
        21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k - 2 * m) := by
      exact_mod_cast le_trans hw hle21
    calc (2 : ℝ) ^ (2 * m) * (modReciprocalEnergy M Pk 6 : ℝ)
        ≤ (2 : ℝ) ^ (2 * m) * (21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k - 2 * m)) :=
            mul_le_mul_of_nonneg_left hw_r (by positivity)
      _ = 21 * (Pk.card : ℝ) ^ 3 * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (5 * k - 2 * m)) := by ring
      _ = 21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k) := by
            rw [← pow_add, show 2 * m + (5 * k - 2 * m) = 5 * k by omega]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hPk_ub2 : (Pk.card : ℝ) ≤ 3 * (2 : ℝ) ^ (k : ℝ) / (m : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : Pk.card ≤ (primeShell k).card := Finset.card_filter_le _ _
    have hPk_ub : (Pk.card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos, mul_comm]
      exact_mod_cast le_trans (Nat.mul_le_mul_left k h1) (mul_card_primeShell_le hk1)
    have hk_ge_m3 : (m : ℝ) / 3 ≤ (k : ℝ) := by
      have : m ≤ 3 * k := by omega
      have hc : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
      linarith
    calc (Pk.card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := hPk_ub
      _ ≤ (2 : ℝ) ^ k / ((m : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk_ge_m3
      _ = 3 * (2 : ℝ) ^ k / (m : ℝ) := by ring
  have hMmk_sq : ((Mmk.card ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (m - k)) := by
    push_cast
    calc (Mmk.card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (m - k)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hMmk_card 2
      _ = (2 : ℝ) ^ (2 * (m - k)) := by rw [← pow_mul, mul_comm]
  have hsq_final :
      ‖∑ p ∈ Pk, α p * ∑ y ∈ Mmk, β y * psiC M (a * modInv (p * y) M)‖ ^ 2 ≤
      (balancedTypeIIConst * (m : ℝ) ^ (-5 / 12 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) ^ 2 := by
    have hstep1 :
        ‖∑ p ∈ Pk, α p * ∑ y ∈ Mmk, β y * psiC M (a * modInv (p * y) M)‖ ^ 2 ≤
        (Pk.card : ℝ) * ((2 : ℝ) ^ (2 * (m - k))) ^ ((2 / 3 : ℝ)) *
        (((7 * m ^ 4 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m - k))) ^ ((1 / 6 : ℝ)) *
        (21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k)) ^ ((1 / 6 : ℝ)) := by
      have hex1 : ((3 - 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) := by norm_num
      have hex2 : (1 : ℝ) / (2 * ((3 : ℕ) : ℝ)) = (1 / 6 : ℝ) := by norm_num
      rw [hex1, hex2] at hsq
      refine le_trans hsq ?_
      gcongr
    have hsub_r : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega : k ≤ m)
    have hstep2 :
        (Pk.card : ℝ) * ((2 : ℝ) ^ (2 * (m - k))) ^ ((2 / 3 : ℝ)) *
        (((7 * m ^ 4 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (m - k))) ^ ((1 / 6 : ℝ)) *
        (21 * (Pk.card : ℝ) ^ 3 * (2 : ℝ) ^ (5 * k)) ^ ((1 / 6 : ℝ)) ≤
        ((147 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
        (m : ℝ) ^ (-5 / 6 : ℝ) *
        (2 : ℝ) ^ (2 * ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (2 * (m - k)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (m : ℝ) 4,
        ← Real.rpow_mul (le_of_lt hm_pos),
        ← Real.rpow_natCast (Pk.card : ℝ) 3,
        ← Real.rpow_mul (le_of_lt hPk_pos),
        ← Real.rpow_natCast (2 : ℝ) (5 * k),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hPk_merge : (Pk.card : ℝ) * (Pk.card : ℝ) ^ ((3 : ℕ) * (1 / 6 : ℝ)) ≤
          (3 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
            (m : ℝ) ^ (-3 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (Pk.card : ℝ)]
        rw [← Real.rpow_add hPk_pos, show (1 : ℝ) + (3 : ℕ) * (1 / 6 : ℝ) = 3 / 2 by norm_num]
        calc (Pk.card : ℝ) ^ (3 / 2 : ℝ)
            ≤ (3 * (2 : ℝ) ^ (k : ℝ) / (m : ℝ)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (le_of_lt hPk_pos) hPk_ub2 (by norm_num)
          _ = (3 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
                (m : ℝ) ^ (-3 / 2 : ℝ) := by
                rw [Real.div_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by norm_num) (by positivity),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hm_pos)]
                ring_nf
      have h147 : (7 : ℝ) ^ (1 / 6 : ℝ) * (21 : ℝ) ^ (1 / 6 : ℝ) = (147 : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have hm_comb : (m : ℝ) ^ ((4 : ℕ) * (1 / 6 : ℝ)) * (m : ℝ) ^ (-3 / 2 : ℝ) =
          (m : ℝ) ^ (-5 / 6 : ℝ) := by
        rw [← Real.rpow_add hm_pos]
        congr 1; norm_num
      have h2_comb :
          (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (2 / 3 : ℝ)) *
          (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (1 / 6 : ℝ)) *
          (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)) *
          (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) =
          (2 : ℝ) ^ (2 * ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast [hsub_r]
        ring
      calc (Pk.card : ℝ) *
            (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (2 / 3 : ℝ)) *
            ((7 : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ ((4 : ℕ) * (1 / 6 : ℝ)) *
              (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (1 / 6 : ℝ))) *
            ((21 : ℝ) ^ (1 / 6 : ℝ) * (Pk.card : ℝ) ^ ((3 : ℕ) * (1 / 6 : ℝ)) *
              (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)))
          = ((Pk.card : ℝ) * (Pk.card : ℝ) ^ ((3 : ℕ) * (1 / 6 : ℝ))) *
            (((7 : ℝ) ^ (1 / 6 : ℝ) * (21 : ℝ) ^ (1 / 6 : ℝ)) *
              (m : ℝ) ^ ((4 : ℕ) * (1 / 6 : ℝ)) *
              ((2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (2 / 3 : ℝ)) *
                (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (1 / 6 : ℝ)) *
                (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)))) := by ring
        _ ≤ ((3 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
              (m : ℝ) ^ (-3 / 2 : ℝ)) *
            (((7 : ℝ) ^ (1 / 6 : ℝ) * (21 : ℝ) ^ (1 / 6 : ℝ)) *
              (m : ℝ) ^ ((4 : ℕ) * (1 / 6 : ℝ)) *
              ((2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (2 / 3 : ℝ)) *
                (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (1 / 6 : ℝ)) *
                (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)))) :=
            mul_le_mul_of_nonneg_right hPk_merge (by positivity)
        _ = ((147 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
            ((m : ℝ) ^ ((4 : ℕ) * (1 / 6 : ℝ)) * (m : ℝ) ^ (-3 / 2 : ℝ)) *
            ((2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (2 / 3 : ℝ)) *
              (2 : ℝ) ^ (((2 * (m - k) : ℕ) : ℝ) * (1 / 6 : ℝ)) *
              (2 : ℝ) ^ (((5 * k : ℕ) : ℝ) * (1 / 6 : ℝ)) *
              (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))) := by rw [h147]; ring
        _ = _ := by rw [hm_comb, h2_comb]
    have hc_sq : (147 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ) ≤ balancedTypeIIConst ^ 2 := by
      unfold balancedTypeIIConst
      have h147 : (147 : ℝ) ^ (1 / 6 : ℝ) ≤ 3 := by
        have : (147 : ℝ) ≤ (3 : ℝ) ^ (6 : ℕ) := by norm_num
        calc (147 : ℝ) ^ (1 / 6 : ℝ) ≤ ((3 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 3 := by
              rw [← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
              norm_num
      have h3 : (3 : ℝ) ^ (3 / 2 : ℝ) ≤ 9 := by
        calc (3 : ℝ) ^ (3 / 2 : ℝ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 9 := by norm_num
      calc (147 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)
          ≤ 3 * 9 := by gcongr
        _ ≤ 32 ^ 2 := by norm_num
    have hrhs_sq :
        (balancedTypeIIConst * (m : ℝ) ^ (-5 / 12 : ℝ) *
          (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) ^ 2 =
        balancedTypeIIConst ^ 2 * (m : ℝ) ^ (-5 / 6 : ℝ) *
          (2 : ℝ) ^ (2 * ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) := by
      rw [mul_pow, mul_pow,
        ← Real.rpow_natCast ((m : ℝ) ^ (-5 / 12 : ℝ)) 2,
        ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) 2,
        ← Real.rpow_mul (le_of_lt hm_pos),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2 <;> ring_nf
    calc ‖∑ p ∈ Pk, α p * ∑ y ∈ Mmk, β y * psiC M (a * modInv (p * y) M)‖ ^ 2
        ≤ ((147 : ℝ) ^ (1 / 6 : ℝ) * (3 : ℝ) ^ (3 / 2 : ℝ)) *
          (m : ℝ) ^ (-5 / 6 : ℝ) *
          (2 : ℝ) ^ (2 * ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) :=
            le_trans hstep1 hstep2
      _ ≤ balancedTypeIIConst ^ 2 * (m : ℝ) ^ (-5 / 6 : ℝ) *
          (2 : ℝ) ^ (2 * ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3)) := by gcongr
      _ = _ := hrhs_sq.symm
  have hrhs_nn : 0 ≤ balancedTypeIIConst * (m : ℝ) ^ (-5 / 12 : ℝ) *
      (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
    unfold balancedTypeIIConst; positivity
  rw [sq, sq] at hsq_final
  exact nonneg_le_nonneg_of_sq_le_sq hrhs_nn hsq_final

/-! ## Section 3: Unconditional Cancellation of Balanced Semiprimes (Theorem 1.1(iii)) -/

open Classical in
/-- The balanced semiprime Kloosterman sum `S_semi(M; a)` (Equation (1.5) of
`paper_f2_prime_shell_kloosterman.tex`) over `⌊(2m - 1) / 5⌋ < k ≤ ⌊m / 2⌋` with any
degree-refining tie-breaking relation `prec`. -/
noncomputable def balancedSemiprimeSum (m : ℕ) (M a : F2Poly)
    (prec : F2Poly → F2Poly → Prop) : ℝ :=
  ∑ k ∈ Finset.Icc ((2 * m - 1) / 5 + 1) (m / 2),
    ∑ pp ∈ (((primeShell k).filter (fun p => ¬ p ∣ M)) ×ˢ
            ((primeShell (m - k)).filter (fun q => ¬ q ∣ M))).filter
              (fun pp => prec pp.1 pp.2),
      psi M (a * modInv (pp.1 * pp.2) M)

/-- Explicit constant `C₂ = 512` for Theorem 1.1(iii). -/
def balancedSemiprimeConst : ℝ := 512

private theorem sum_rpow_third_Icc_le {a b : ℕ} (M_top : ℝ) (hb : (b : ℝ) ≤ M_top) :
    ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ (-((M_top - (k : ℝ)) / 3)) ≤
      6 * (2 : ℝ) ^ (-((M_top - (b : ℝ)) / 3)) := by
  by_cases hab : a ≤ b
  · have hbij : ∑ k ∈ Finset.Icc a b, (2 : ℝ) ^ (-((M_top - (k : ℝ)) / 3)) =
        (2 : ℝ) ^ (-((M_top - (b : ℝ)) / 3)) *
          ∑ j ∈ Finset.range (b - a + 1), ((2 : ℝ) ^ (-1 / 3 : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => b - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨b - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 3 : ℝ)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        have hsub : ((b - k : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) := Nat.cast_sub hk.2
        rw [hsub]; ring
    rw [hbij]
    have _ := hb
    let r : ℝ := (2 : ℝ) ^ (-1 / 3 : ℝ)
    have hr_pos : 0 ≤ r := by positivity
    have hr_ub : r ≤ 5 / 6 := by
      have h6 : (6 : ℝ) ^ (3 : ℕ) ≤ 2 * (5 : ℝ) ^ (3 : ℕ) := by norm_num
      have hcube : r ^ (3 : ℕ) ≤ (5 / 6 : ℝ) ^ (3 : ℕ) := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      by_contra hgt
      push Not at hgt
      have hlt3 : (5 / 6 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by omega)
      linarith
    have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ j ≤ 6 := by
      intro n
      have h1 : (1 - r) * ∑ j ∈ Finset.range n, r ^ j = 1 - r ^ n := by
        rw [mul_comm, geom_sum_mul_neg]
      have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr_pos n
      have h6_1 : 1 ≤ 6 * (1 - r) := by linarith
      nlinarith
    calc (2 : ℝ) ^ (-((M_top - (b : ℝ)) / 3)) * ∑ j ∈ Finset.range (b - a + 1), r ^ j
        ≤ (2 : ℝ) ^ (-((M_top - (b : ℝ)) / 3)) * 6 :=
          mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
      _ = _ := by ring
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    positivity

open Classical in
private theorem balanced_semiprime_slice_triv {m k : ℕ} (M a : F2Poly)
    (prec : F2Poly → F2Poly → Prop)
    (hm : 10 ≤ m) (hk_lb : (2 * m - 1) / 5 + 1 ≤ k) (hk_ub : k ≤ m / 2) :
    |∑ pp ∈ (((primeShell k).filter (fun p => ¬ p ∣ M)) ×ˢ
             ((primeShell (m - k)).filter (fun q => ¬ q ∣ M))).filter
               (fun pp => prec pp.1 pp.2),
        psi M (a * modInv (pp.1 * pp.2) M)| ≤
      6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2) := by
  let S_k := (((primeShell k).filter (fun p => ¬ p ∣ M)) ×ˢ
    ((primeShell (m - k)).filter (fun q => ¬ q ∣ M))).filter (fun pp => prec pp.1 pp.2)
  have hk1 : 1 ≤ k := by omega
  have hmk1 : 1 ≤ m - k := by omega
  have hcard_le : S_k.card ≤ (primeShell k).card * (primeShell (m - k)).card := by
    calc S_k.card ≤ (((primeShell k).filter _) ×ˢ ((primeShell (m - k)).filter _)).card :=
          Finset.card_filter_le _ _
      _ = ((primeShell k).filter _).card * ((primeShell (m - k)).filter _).card :=
          Finset.card_product _ _
      _ ≤ (primeShell k).card * (primeShell (m - k)).card :=
          Nat.mul_le_mul (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
  have tabs : |∑ pp ∈ S_k, psi M (a * modInv (pp.1 * pp.2) M)| ≤ (S_k.card : ℝ) := by
    calc |∑ pp ∈ S_k, psi M (a * modInv (pp.1 * pp.2) M)|
        ≤ ∑ pp ∈ S_k, |psi M (a * modInv (pp.1 * pp.2) M)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _pp ∈ S_k, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => abs_psi _ _
      _ = _ := by simp
  have hk_r : (m : ℝ) / 3 ≤ (k : ℝ) := by
    have : m ≤ 3 * k := by omega
    have hc : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hmk_r : (m : ℝ) / 2 ≤ ((m - k : ℕ) : ℝ) := by
    have : m ≤ 2 * (m - k) := by omega
    have hc : (m : ℝ) ≤ 2 * ((m - k : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hp1 : ((primeShell k).card : ℝ) ≤ 3 * (2 : ℝ) ^ k / (m : ℝ) := by
    have h1 : (k : ℝ) * ((primeShell k).card : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast mul_card_primeShell_le hk1
    have h2 : ((primeShell k).card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)), mul_comm]; exact h1
    calc ((primeShell k).card : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ) := h2
      _ ≤ (2 : ℝ) ^ k / ((m : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk_r
      _ = _ := by ring
  have hp2 : ((primeShell (m - k)).card : ℝ) ≤ 2 * (2 : ℝ) ^ (m - k) / (m : ℝ) := by
    have h1 : ((m - k : ℕ) : ℝ) * ((primeShell (m - k)).card : ℝ) ≤ (2 : ℝ) ^ (m - k) := by
      exact_mod_cast mul_card_primeShell_le hmk1
    have h2 : ((primeShell (m - k)).card : ℝ) ≤ (2 : ℝ) ^ (m - k) / ((m - k : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m - k : ℕ) : ℝ)), mul_comm]; exact h1
    calc ((primeShell (m - k)).card : ℝ) ≤ (2 : ℝ) ^ (m - k) / ((m - k : ℕ) : ℝ) := h2
      _ ≤ (2 : ℝ) ^ (m - k) / ((m : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmk_r
      _ = _ := by ring
  have hprod_ub : ((primeShell k).card : ℝ) * ((primeShell (m - k)).card : ℝ) ≤
      6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2) := by
    calc ((primeShell k).card : ℝ) * ((primeShell (m - k)).card : ℝ)
        ≤ (3 * (2 : ℝ) ^ k / (m : ℝ)) * (2 * (2 : ℝ) ^ (m - k) / (m : ℝ)) :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
      _ = 6 * (((2 : ℝ) ^ k * (2 : ℝ) ^ (m - k)) / (m : ℝ) ^ 2) := by ring
      _ = 6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2) := by
            rw [← pow_add, show k + (m - k) = m by omega]
  exact le_trans tabs (le_trans (by exact_mod_cast hcard_le) hprod_ub)

open Classical in
/-- **Theorem 1.1(iii), Equation (1.5) (`eq:semiprime-bound`): Unconditional cancellation of the
balanced semiprime shell `S_semi(M; a) = O((log₂ m / m^2) · 2^m) = o(2^m / m)`.** -/
theorem thm_1_1_iii_balanced_semiprime_bound {m : ℕ} {M a : F2Poly}
    (prec : F2Poly → F2Poly → Prop)
    (hprec : ∀ p₁ p₂ : F2Poly, p₁.natDegree < p₂.natDegree → prec p₁ p₂)
    (hm : 10 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha : IsCoprime a M) :
    |balancedSemiprimeSum m M a prec| ≤
      balancedSemiprimeConst * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
  let k₀ := (2 * m - 1) / 5 + 1
  let k₁ := m / 2
  let L := Nat.ceil (2 * Real.logb 2 (m : ℝ))
  let Pk : ℕ → Finset F2Poly := fun k => (primeShell k).filter (fun p => ¬ p ∣ M)
  let innerSum : ℕ → ℝ := fun k =>
    ∑ pp ∈ (Pk k ×ˢ Pk (m - k)).filter (fun pp => prec pp.1 pp.2),
      psi M (a * modInv (pp.1 * pp.2) M)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog_ge3 : (3 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hm_pos]
    have : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [this]
    exact_mod_cast (by omega : 8 ≤ m)
  have htri : |balancedSemiprimeSum m M a prec| ≤ ∑ k ∈ Finset.Icc k₀ k₁, |innerSum k| := by
    unfold balancedSemiprimeSum
    exact Finset.abs_sum_le_sum_abs _ _
  have hslice_triv : ∀ k ∈ Finset.Icc k₀ k₁, |innerSum k| ≤ 6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact balanced_semiprime_slice_triv M a prec hm hk.1 hk.2
  -- Off-diagonal Type-II bound when `k < m - k`:
  have hslice_typeII : ∀ k ∈ Finset.Icc k₀ k₁, k < m - k →
      |innerSum k| ≤ balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) *
        (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) := by
    intro k hk hlt
    rw [Finset.mem_Icc] at hk
    have hfilt_eq : (Pk k ×ˢ Pk (m - k)).filter (fun pp => prec pp.1 pp.2) =
        Pk k ×ˢ Pk (m - k) := by
      rw [Finset.filter_eq_self]
      intro pp hpp
      have h12 := Finset.mem_product.mp hpp
      have hd1 := (mem_primeShell_iff.mp (Finset.mem_filter.mp h12.1).1).2.1
      have hd2 := (mem_primeShell_iff.mp (Finset.mem_filter.mp h12.2).1).2.1
      exact hprec pp.1 pp.2 (by omega)
    have hnorm_eq : |innerSum k| =
        ‖∑ p₁ ∈ Pk k, (1 : ℂ) * ∑ p₂ ∈ Pk (m - k), (1 : ℂ) *
            psiC M (a * modInv (p₁ * p₂) M)‖ := by
      dsimp [innerSum, psiC]
      rw [hfilt_eq, Finset.sum_product]
      simp only [one_mul]
      have hcast : (∑ p₁ ∈ Pk k, ∑ p₂ ∈ Pk (m - k),
          ((psi M (a * modInv (p₁ * p₂) M) : ℝ) : ℂ)) =
          (((∑ p₁ ∈ Pk k, ∑ p₂ ∈ Pk (m - k), psi M (a * modInv (p₁ * p₂) M) : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun _ _ => (Complex.ofReal_sum _ _).symm
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    have hbound := thm_1_1_ii_balanced_typeII_prime (α := fun _ => 1) (β := fun _ => 1)
      hm hM ha hk.1 hk.2 (fun _ _ => by simp) (fun _ _ => by simp)
    exact le_trans hbound.1 hbound.2
  -- Split `Finset.Icc k₀ k₁` at `k_* = k₁ - L`:
  by_cases hL_ge : k₁ - k₀ < L
  · -- All `k ∈ [k₀, k₁]` lie in the near-diagonal window of width `≤ L + 1`
    have hcard_Icc : ((Finset.Icc k₀ k₁).card : ℝ) ≤ 3 * Real.logb 2 (m : ℝ) := by
      rw [Nat.card_Icc]
      have hle_L : k₁ + 1 - k₀ ≤ L + 1 := by omega
      have hL_r : (L : ℝ) < 2 * Real.logb 2 (m : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hc : ((k₁ + 1 - k₀ : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hle_L
      linarith
    calc |balancedSemiprimeSum m M a prec|
        ≤ ∑ k ∈ Finset.Icc k₀ k₁, |innerSum k| := htri
      _ ≤ ∑ _k ∈ Finset.Icc k₀ k₁, 6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk => hslice_triv k hk
      _ = ((Finset.Icc k₀ k₁).card : ℝ) * (6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * Real.logb 2 (m : ℝ)) * (6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = 18 * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by ring
      _ ≤ balancedSemiprimeConst * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
          unfold balancedSemiprimeConst
          have hnn : 0 ≤ (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by positivity
          nlinarith
  · -- Both off-diagonal `[k₀, k₁ - L]` and near-diagonal `[k₁ - L + 1, k₁]` are non-empty
    let k_star := k₁ - L
    have hk0_le_star : k₀ ≤ k_star := by omega
    have hL_pos : 1 ≤ L := by
      have : (0 : ℝ) < 2 * Real.logb 2 (m : ℝ) := by linarith
      exact Nat.ceil_pos.mpr this
    have hsplit : Finset.Icc k₀ k₁ =
        Finset.Icc k₀ k_star ∪ Finset.Icc (k_star + 1) k₁ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc k₀ k_star) (Finset.Icc (k_star + 1) k₁) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have hoff : ∑ k ∈ Finset.Icc k₀ k_star, |innerSum k| ≤
        6 * balancedTypeIIConst * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
      have hterm : ∀ k ∈ Finset.Icc k₀ k_star,
          |innerSum k| ≤ balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k : ℝ)) / 3)) := by
        intro k hk
        have hk_full : k ∈ Finset.Icc k₀ k₁ := by
          rw [Finset.mem_Icc] at hk ⊢; omega
        have hlt_mk : k < m - k := by
          rw [Finset.mem_Icc] at hk; omega
        have hb := hslice_typeII k hk_full hlt_mk
        have hrew : (2 : ℝ) ^ ((m : ℝ) - ((m : ℝ) / 2 - (k : ℝ)) / 3) =
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k : ℝ)) / 3)) := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        rwa [hrew, ← mul_assoc] at hb
      have hk_star_le : (k_star : ℝ) ≤ (m : ℝ) / 2 := by
        have : 2 * k_star ≤ m := by omega
        have hc : 2 * (k_star : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith
      have hgap : 2 * Real.logb 2 (m : ℝ) ≤ (m : ℝ) / 2 - (k_star : ℝ) := by
        have h1 : (L : ℝ) ≤ (k₁ : ℝ) - (k_star : ℝ) := by
          have : k_star + L = k₁ := by omega
          have hc : (k_star : ℝ) + (L : ℝ) = (k₁ : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (k₁ : ℝ) ≤ (m : ℝ) / 2 := by
          have : 2 * k₁ ≤ m := by omega
          have hc : 2 * (k₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        have h3 : 2 * Real.logb 2 (m : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
        linarith
      have htail : (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k_star : ℝ)) / 3)) ≤
          (m : ℝ) ^ (-2 / 3 : ℝ) := by
        have hexp_le : -(((m : ℝ) / 2 - (k_star : ℝ)) / 3) ≤
            (-2 / 3 : ℝ) * Real.logb 2 (m : ℝ) := by linarith
        calc (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k_star : ℝ)) / 3))
            ≤ (2 : ℝ) ^ ((-2 / 3 : ℝ) * Real.logb 2 (m : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = (m : ℝ) ^ (-2 / 3 : ℝ) := by
                rw [mul_comm (-2 / 3 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  Real.rpow_logb (by norm_num) (by norm_num) hm_pos]
      have hm_exp : (m : ℝ) ^ (-19 / 12 : ℝ) * (m : ℝ) ^ (-2 / 3 : ℝ) ≤
          Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2 := by
        rw [← Real.rpow_add hm_pos, show (-19 / 12 : ℝ) + (-2 / 3 : ℝ) = -9 / 4 by norm_num]
        have hle_m2 : (m : ℝ) ^ (-9 / 4 : ℝ) ≤ (m : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
        have hm2_eq : (m : ℝ) ^ (-2 : ℝ) = 1 / (m : ℝ) ^ 2 := by
          rw [Real.rpow_neg (le_of_lt hm_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, one_div]
        rw [hm2_eq] at hle_m2
        calc (m : ℝ) ^ (-9 / 4 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := hle_m2
          _ ≤ Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc ∑ k ∈ Finset.Icc k₀ k_star, |innerSum k|
          ≤ ∑ k ∈ Finset.Icc k₀ k_star,
              (balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ m) *
                (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k : ℝ)) / 3)) :=
              Finset.sum_le_sum hterm
        _ = (balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ m) *
              ∑ k ∈ Finset.Icc k₀ k_star, (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k : ℝ)) / 3)) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ m) *
              (6 * (2 : ℝ) ^ (-(((m : ℝ) / 2 - (k_star : ℝ)) / 3))) :=
              mul_le_mul_of_nonneg_left (sum_rpow_third_Icc_le ((m : ℝ) / 2) hk_star_le)
                (by unfold balancedTypeIIConst; positivity)
        _ ≤ (balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ m) *
              (6 * (m : ℝ) ^ (-2 / 3 : ℝ)) := by
              have : 0 ≤ balancedTypeIIConst * (m : ℝ) ^ (-19 / 12 : ℝ) * (2 : ℝ) ^ m := by
                unfold balancedTypeIIConst; positivity
              gcongr
        _ = 6 * balancedTypeIIConst *
              ((m : ℝ) ^ (-19 / 12 : ℝ) * (m : ℝ) ^ (-2 / 3 : ℝ)) * (2 : ℝ) ^ m := by ring
        _ ≤ 6 * balancedTypeIIConst * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
              have : 0 ≤ 6 * balancedTypeIIConst := by unfold balancedTypeIIConst; norm_num
              gcongr
    have hdiag : ∑ k ∈ Finset.Icc (k_star + 1) k₁, |innerSum k| ≤
        18 * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
      have hcard_d : ((Finset.Icc (k_star + 1) k₁).card : ℝ) ≤ 3 * Real.logb 2 (m : ℝ) := by
        rw [Nat.card_Icc]
        have heq_L : k₁ + 1 - (k_star + 1) = L := by omega
        rw [heq_L]
        have hL_r : (L : ℝ) < 2 * Real.logb 2 (m : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith
      calc ∑ k ∈ Finset.Icc (k_star + 1) k₁, |innerSum k|
          ≤ ∑ _k ∈ Finset.Icc (k_star + 1) k₁, 6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun k hk => hslice_triv k ?_
              rw [Finset.mem_Icc] at hk ⊢; omega
        _ = ((Finset.Icc (k_star + 1) k₁).card : ℝ) * (6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * Real.logb 2 (m : ℝ)) * (6 * ((2 : ℝ) ^ m / (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcard_d (by positivity)
        _ = 18 * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by ring
    calc |balancedSemiprimeSum m M a prec|
        ≤ ∑ k ∈ Finset.Icc k₀ k₁, |innerSum k| := htri
      _ = (∑ k ∈ Finset.Icc k₀ k_star, |innerSum k|) +
          (∑ k ∈ Finset.Icc (k_star + 1) k₁, |innerSum k|) := by
          rw [hsplit, Finset.sum_union hdisj]
      _ ≤ 6 * balancedTypeIIConst * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m +
          18 * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := add_le_add hoff hdiag
      _ ≤ balancedSemiprimeConst * (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by
          unfold balancedTypeIIConst balancedSemiprimeConst
          have hnn : 0 ≤ (Real.logb 2 (m : ℝ) / (m : ℝ) ^ 2) * (2 : ℝ) ^ m := by positivity
          nlinarith

end F2PrimeShellKloosterman
