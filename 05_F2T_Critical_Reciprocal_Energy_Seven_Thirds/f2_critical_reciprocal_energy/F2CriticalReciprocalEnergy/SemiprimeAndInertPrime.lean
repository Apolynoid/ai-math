module

public import F2CriticalReciprocalEnergy.RamifiedPrimeSquare

/-!
# Balanced Semiprime and Inert Prime Moduli: Carlitz–Moore `2s`-Shift Hierarchy and `7/3` Bound

This module formalizes Section 4 (**Lemma 4.1** and **Theorem 1.2**, `thm:semiprime-inert`) of
`paper_f2_critical_reciprocal_energy.tex`:

* `IsSemiprimeOrInertModulus m M` unifying balanced semiprimes `M = q₁ q₂` (`q₁ ≠ q₂ ∈ 𝒫_m`) and
  inert primes `M ∈ 𝒫_{2m}`, together with structural properties **(P1)** (degree-`m` unit
  threshold) and **(P2)** (reducedness `M ∣ Z^2 ↔ M ∣ Z` and Frobenius bijectivity on `𝒫_{< 2m}`).
* The difference subspace `diffSubspace m M u d` (`ℋ_{u, δ}`), unique linear partner `z_w`,
  Equation (4.3) (`E_diag + E_{M₂ = 0} < (3 + 2m) 2^{2m} < 7 · 2^{(7/3)m}`), trimmed subspace
  `trimmedDiffSubspace` (`ℋ''_s`), outer `3`-shift kernel `outerShiftKernel` (`ker Θ₃`), and
  exact polynomial proportionality `P_w Q_{w̃} = P_{w̃} Q_w` (**Equation (4.7)**).
* **Lemma 4.1(i)–(iii)** (`lemma_4_1_i_carlitz_moore_poly`, `lemma_4_1_ii_X4_add_X_no_sq`, and
  `lemma_4_1_iii_inner_kernel_collapse`): Carlitz–Moore polynomials `A_{k, i}(T)` and Frobenius
  difference recurrence (**Equation (4.9)**), `(T^4 + T) Z^2 = W^2 ⟹ Z = W = 0`, `2s`-shift
  injectivity `ker Ψ_{2s} = {0}`, and `dim_{𝔽₂} 𝒦_{0, s} ≤ ⌊m / (2s)⌋ + 1`.
* **Theorem 1.2(i)–(iii)** (`thm_1_2_i_pade_ray_estimate`,
  `thm_1_2_ii_semiprime_inert_power_saving`, `lower_shell_unit_scaling_energy_le`, and
  `thm_1_2_iii_optimal_s_unified_bounds`): GCD-stratified Padé ray estimate (**Equation (1.10)**),
  explicit pure power-saving hierarchy (**Equation (1.11)**), lower-shell unit-scaling invariance,
  and optimal-`s` unified `7/3` bounds (**Equations (1.12)–(1.13)**).
-/

@[expose] public section

open Polynomial F2ShortKloosterman F2PrimeShellKloosterman

set_option linter.longDeclaration false

namespace F2CriticalReciprocalEnergy

/-! ## Section 4.1: Modulus Class `{q₁ q₂} ∪ 𝒫_{2m}` and Structural Properties (P1)–(P2) -/

/-- Every nonzero polynomial over `𝔽₂ = ZMod 2` is monic. -/
theorem monic_of_ne_zero {f : F2Poly} (hf : f ≠ 0) : f.Monic := by
  unfold Polynomial.Monic
  rcases f2_eq_zero_or_one f.leadingCoeff with h0 | h1
  · exact False.elim (hf (Polynomial.leadingCoeff_eq_zero.mp h0))
  · exact h1

/-- If `f ∈ 𝒫_{< k}` and `f ≠ 0`, then `f.natDegree < k`
(valid for all `k : ℕ`, including `k = 0`). -/
theorem natDegree_lt_of_mem_polySpace_ne_zero {k : ℕ} {f : F2Poly}
    (hf : f ∈ polySpace k) (hnz : f ≠ 0) : f.natDegree < k := by
  rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hnz] at hf
  exact Nat.cast_lt.mp hf

/-- Predicate that `M ∈ ℳ_{2m}` is either a balanced semiprime `q₁ q₂` (`q₁ ≠ q₂ ∈ 𝒫_m`)
or an inert prime `M ∈ 𝒫_{2m}` (Section 4, Theorem 1.2). -/
def IsSemiprimeOrInertModulus (m : ℕ) (M : F2Poly) : Prop :=
  (∃ q₁ ∈ primeShell m, ∃ q₂ ∈ primeShell m, q₁ ≠ q₂ ∧ M = q₁ * q₂) ∨
    M ∈ primeShell (2 * m)

/-- Structural properties **(P1)** and **(P2)** for `IsSemiprimeOrInertModulus m M` (`m ≥ 1`):
1. `M ∈ ℳ_{2m}`;
2. **(P1)** `HasMinPrimeFactorDeg m M` (so every nonzero `F ∈ 𝒫_{< m}` satisfies `IsCoprime F M`);
3. **(P2)** `M` is reduced (`∀ Z, M ∣ Z^2 → M ∣ Z`), and Frobenius squaring `z ↦ z^2 %ₘ M` is
   surjective (hence bijective) on `𝒫_{< 2m}`. -/
theorem semiprimeOrInert_properties {m : ℕ} {M : F2Poly}
    (hm : 1 ≤ m) (hM : IsSemiprimeOrInertModulus m M) :
    M ∈ monicShell (2 * m) ∧
    HasMinPrimeFactorDeg m M ∧
    (∀ Z : F2Poly, M ∣ Z ^ 2 → M ∣ Z) ∧
    (∀ Y ∈ polySpace (2 * m), ∃ z ∈ polySpace (2 * m), (z ^ 2) %ₘ M = Y) := by
  have hbasic : M ∈ monicShell (2 * m) ∧ HasMinPrimeFactorDeg m M ∧
      (∀ Z : F2Poly, M ∣ Z ^ 2 → M ∣ Z) := by
    rcases hM with ⟨q₁, hq₁, q₂, hq₂, hne, rfl⟩ | hMp
    · obtain ⟨hm₁, hd₁, hi₁⟩ := mem_primeShell_iff.mp hq₁
      obtain ⟨hm₂, hd₂, hi₂⟩ := mem_primeShell_iff.mp hq₂
      have hsh : q₁ * q₂ ∈ monicShell (2 * m) := by
        rw [mem_monicShell_iff]
        exact ⟨hm₁.mul hm₂, by rw [natDegree_mul hm₁.ne_zero hm₂.ne_zero, hd₁, hd₂]; omega⟩
      have hcop12 : IsCoprime q₁ q₂ := by
        refine hi₁.coprime_iff_not_dvd.mpr ?_
        rintro ⟨c, hc_eq⟩
        have hqc_ne : q₁ * c ≠ 0 := by rw [← hc_eq]; exact hm₂.ne_zero
        have hc0 : c ≠ 0 := right_ne_zero_of_mul hqc_ne
        have hcd : c.natDegree = 0 := by
          have hd := congrArg Polynomial.natDegree hc_eq
          rw [natDegree_mul hm₁.ne_zero hc0, hd₁, hd₂] at hd; omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hcd] at hc0 hc_eq
        rcases f2_eq_zero_or_one (c.coeff 0) with h0 | h1
        · simp [h0] at hc0
        · simp [h1] at hc_eq; exact hne hc_eq.symm
      refine ⟨hsh, hasMinPrimeFactorDeg_semiprime hq₁ hq₂, fun Z hZ2 => ?_⟩
      have h1 : q₁ ∣ Z := hi₁.prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_right q₁ q₂) hZ2)
      have h2 : q₂ ∣ Z := hi₂.prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q₂ q₁) hZ2)
      rcases h1 with ⟨k, rfl⟩
      have hq2k : q₂ ∣ k := hcop12.symm.dvd_of_dvd_mul_left h2
      rcases hq2k with ⟨r, rfl⟩
      exact ⟨r, by ring⟩
    · obtain ⟨hmM, hdM, hiM⟩ := mem_primeShell_iff.mp hMp
      exact ⟨mem_monicShell_iff.mpr ⟨hmM, hdM⟩,
        hasMinPrimeFactorDeg_inert_prime hMp,
        fun Z hZ2 => hiM.prime.dvd_of_dvd_pow hZ2⟩
  obtain ⟨hsh, hmin, hred⟩ := hbasic
  refine ⟨hsh, hmin, hred, ?_⟩
  intro Y hY
  classical
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hsh
  have hM1 : 1 ≤ M.natDegree := by omega
  let sqMap : F2Poly → F2Poly := fun z => (z ^ 2) %ₘ M
  have hmaps : ∀ z ∈ polySpace (2 * m), sqMap z ∈ polySpace (2 * m) := fun z _ =>
    hM_deg ▸ modByMonic_mem_polySpace hM1 (z ^ 2)
  have hinj : ∀ z₁ ∈ polySpace (2 * m), ∀ z₂ ∈ polySpace (2 * m),
      sqMap z₁ = sqMap z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hdvd_sq : M ∣ (z₁ + z₂) ^ 2 := by
      rw [poly_add_sq, dvd_iff_modByMonic_eq_zero hM_mon.ne_zero,
        add_modByMonic_eq hM_mon.ne_zero]
      dsimp only [sqMap] at heq
      rw [heq, poly_add_self]
    have hdvd : M ∣ z₁ + z₂ := hred _ hdvd_sq
    by_contra hne
    have hnz : z₁ + z₂ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hlt := natDegree_lt_of_mem_polySpace_ne_zero (add_mem_polySpace hz₁ hz₂) hnz
    omega
  have himg_sub : (polySpace (2 * m)).image sqMap ⊆ polySpace (2 * m) :=
    Finset.image_subset_iff.mpr hmaps
  have himg_card : ((polySpace (2 * m)).image sqMap).card = (polySpace (2 * m)).card :=
    Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ h => hinj z₁ hz₁ z₂ hz₂ h
  have himg_eq : (polySpace (2 * m)).image sqMap = polySpace (2 * m) :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card])
  rw [← himg_eq, Finset.mem_image] at hY
  exact hY

/-! ## Section 4.2: Difference Subspace `ℋ_{u, δ}`, `M₂ = 0` Bound, and Outer `3`-Shift -/

open Classical in
/-- The `𝔽₂`-linear difference subspace `ℋ_{u, δ} ⊆ 𝒫_{< m}` (Equations (4.1)–(4.2)):
`w ∈ 𝒫_{< m}` admitting `z ∈ 𝒫_{< m}` with `M ∣ δ z^2 + u (w^2 + (u + δ) w)`. -/
noncomputable def diffSubspace (m : ℕ) (M u d : F2Poly) : Finset F2Poly :=
  (polySpace m).filter
    (fun w => ∃ z ∈ polySpace m, M ∣ d * z ^ 2 + u * (w ^ 2 + (u + d) * w))

open Classical in
theorem mem_diffSubspace_iff {m : ℕ} {M u d w : F2Poly} :
    w ∈ diffSubspace m M u d ↔
      w ∈ polySpace m ∧ ∃ z ∈ polySpace m, M ∣ d * z ^ 2 + u * (w ^ 2 + (u + d) * w) := by
  simp [diffSubspace]

open Classical in
/-- The unique partner `z_w ∈ 𝒫_{< m}` satisfying Equation (4.1) for `w ∈ ℋ_{u, δ}`
(or `0` outside `ℋ_{u, δ}`). -/
noncomputable def diffPartner (m : ℕ) (M u d w : F2Poly) : F2Poly :=
  if hw : ∃ z ∈ polySpace m, M ∣ d * z ^ 2 + u * (w ^ 2 + (u + d) * w)
  then Classical.choose hw
  else 0

open Classical in
/-- Uniqueness, congruence (Equation (4.1)), and `𝔽₂`-linearity of `w ↦ z_w` on `ℋ_{u, δ}`. -/
theorem diffSubspace_partner_props {m : ℕ} {M u d : F2Poly}
    (hm : 1 ≤ m) (hM : IsSemiprimeOrInertModulus m M)
    (hd_mem : d ∈ polySpace m) (hd0 : d ≠ 0) :
    (0 : F2Poly) ∈ diffSubspace m M u d ∧
    diffPartner m M u d 0 = 0 ∧
    (∀ w ∈ diffSubspace m M u d,
      diffPartner m M u d w ∈ polySpace m ∧
      M ∣ d * (diffPartner m M u d w) ^ 2 + u * (w ^ 2 + (u + d) * w)) ∧
    (∀ w z : F2Poly, z ∈ polySpace m →
      M ∣ d * z ^ 2 + u * (w ^ 2 + (u + d) * w) → diffPartner m M u d w = z) ∧
    (∀ w₁ ∈ diffSubspace m M u d, ∀ w₂ ∈ diffSubspace m M u d,
      w₁ + w₂ ∈ diffSubspace m M u d ∧
      diffPartner m M u d (w₁ + w₂) = diffPartner m M u d w₁ + diffPartner m M u d w₂) := by
  obtain ⟨hM_sh, hM_min, hM_red, _⟩ := semiprimeOrInert_properties hm hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  have hcop_d : IsCoprime d M := isCoprime_of_mem_polySpace_ne_zero hm hM_min hd_mem hd0
  have hunique : ∀ w z₁ z₂ : F2Poly, z₁ ∈ polySpace m → z₂ ∈ polySpace m →
      M ∣ d * z₁ ^ 2 + u * (w ^ 2 + (u + d) * w) →
      M ∣ d * z₂ ^ 2 + u * (w ^ 2 + (u + d) * w) → z₁ = z₂ := by
    intro w z₁ z₂ hz₁ hz₂ hd1 hd2
    have hsum := dvd_add hd1 hd2
    have hc : (d * z₁ ^ 2 + u * (w ^ 2 + (u + d) * w)) +
        (d * z₂ ^ 2 + u * (w ^ 2 + (u + d) * w)) =
        d * (z₁ + z₂) ^ 2 +
        (u * (w ^ 2 + (u + d) * w) + u * (w ^ 2 + (u + d) * w)) := by
      rw [poly_add_sq]; ring
    rw [hc, poly_add_self, add_zero] at hsum
    have hdz : M ∣ z₁ + z₂ := hM_red _ (hcop_d.symm.dvd_of_dvd_mul_left hsum)
    by_contra hne
    have hnz : z₁ + z₂ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
    have hle := Polynomial.natDegree_le_of_dvd hdz hnz
    have hlt := natDegree_lt_of_mem_polySpace_ne_zero (add_mem_polySpace hz₁ hz₂) hnz
    omega
  have hspec : ∀ w : F2Poly, (∃ z ∈ polySpace m, M ∣ d * z ^ 2 + u * (w ^ 2 + (u + d) * w)) →
      diffPartner m M u d w ∈ polySpace m ∧
      M ∣ d * (diffPartner m M u d w) ^ 2 + u * (w ^ 2 + (u + d) * w) := by
    intro w hex
    unfold diffPartner
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have heq_of : ∀ w z : F2Poly, z ∈ polySpace m →
      M ∣ d * z ^ 2 + u * (w ^ 2 + (u + d) * w) → diffPartner m M u d w = z := by
    intro w z hz hdvd
    have hex : ∃ z' ∈ polySpace m, M ∣ d * z' ^ 2 + u * (w ^ 2 + (u + d) * w) := ⟨z, hz, hdvd⟩
    obtain ⟨hp_m, hp_d⟩ := hspec w hex
    exact hunique w _ z hp_m hz hp_d hdvd
  have h0_dvd : M ∣ d * (0 : F2Poly) ^ 2 + u * ((0 : F2Poly) ^ 2 + (u + d) * 0) := by
    simp
  have h0_mem : (0 : F2Poly) ∈ diffSubspace m M u d :=
    mem_diffSubspace_iff.mpr ⟨zero_mem_polySpace m, 0, zero_mem_polySpace m, h0_dvd⟩
  refine ⟨h0_mem, heq_of 0 0 (zero_mem_polySpace m) h0_dvd,
    fun w hw => hspec w (mem_diffSubspace_iff.mp hw).2, heq_of, ?_⟩
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨hw₁_m, hex₁⟩ := mem_diffSubspace_iff.mp hw₁
  obtain ⟨hw₂_m, hex₂⟩ := mem_diffSubspace_iff.mp hw₂
  obtain ⟨hz₁_m, hz₁_d⟩ := hspec w₁ hex₁
  obtain ⟨hz₂_m, hz₂_d⟩ := hspec w₂ hex₂
  have hsum_d : M ∣ d * (diffPartner m M u d w₁ + diffPartner m M u d w₂) ^ 2 +
      u * ((w₁ + w₂) ^ 2 + (u + d) * (w₁ + w₂)) := by
    have hs := dvd_add hz₁_d hz₂_d
    have hc : (d * (diffPartner m M u d w₁) ^ 2 + u * (w₁ ^ 2 + (u + d) * w₁)) +
        (d * (diffPartner m M u d w₂) ^ 2 + u * (w₂ ^ 2 + (u + d) * w₂)) =
        d * (diffPartner m M u d w₁ + diffPartner m M u d w₂) ^ 2 +
        u * ((w₁ + w₂) ^ 2 + (u + d) * (w₁ + w₂)) := by
      rw [poly_add_sq, poly_add_sq]; ring
    rwa [← hc]
  have hz12_m : diffPartner m M u d w₁ + diffPartner m M u d w₂ ∈ polySpace m :=
    add_mem_polySpace hz₁_m hz₂_m
  exact ⟨mem_diffSubspace_iff.mpr ⟨add_mem_polySpace hw₁_m hw₂_m, _, hz12_m, hsum_d⟩,
    heq_of (w₁ + w₂) _ hz12_m hsum_d⟩

open Classical in
/-- Every off-diagonal fiber over `(u, δ) ∈ (𝒫_{< m} \ {0})^2` (`u ≠ δ`) has cardinality at most
`|ℋ_{u, δ}|`. -/
theorem offDiagonal_fiber_le_diffSubspace {m : ℕ} {M u d : F2Poly}
    (hm : 2 ≤ m) (hM : IsSemiprimeOrInertModulus m M)
    (hd_mem : d ∈ polySpace m) (hd0 : d ≠ 0) :
    let Sm := coprimeMonicShell m M
    let Coll := (Fintype.piFinset (fun _ : Fin 4 => Sm)).filter
      (fun z => M ∣ ∑ i : Fin 4, modInv (z i) M)
    let Fib := (Coll.filter (fun z => ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3))).filter
      (fun z => z 0 + z 1 = u ∧ z 0 + z 1 + z 2 + z 3 = d)
    Fib.card ≤ (diffSubspace m M u d).card := by
  intro Sm Coll Fib
  obtain ⟨hM_sh, hM_min, hM_red, _⟩ := semiprimeOrInert_properties (by omega) hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  have hcop_d : IsCoprime d M :=
    isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hd_mem hd0
  by_cases hne : Fib.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hmem_fib : ∀ z ∈ Fib,
        (∀ i, z i ∈ Sm) ∧ M ∣ d * (z 0) ^ 2 + u * ((z 0 + z 2) ^ 2 + (u + d) * (z 0 + z 2)) ∧
        z 0 + z 1 = u ∧ z 0 + z 1 + z 2 + z 3 = d ∧ z 0 + z 2 ∈ polySpace m := by
      intro z hz
      simp only [Fib, Coll, Finset.mem_filter, Fintype.mem_piFinset] at hz
      obtain ⟨⟨⟨hzS, hcoll⟩, _⟩, hu_eq, hd_eq⟩ := hz
      have hcoll4 : M ∣ modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M := by
        simpa only [Fin.sum_univ_four] using hcoll
      have hdec := (lemma_2_2_ii_decoupled_congr_and_offDiagonal hm (by omega) (le_refl m)
        hM_sh hM_min (hzS 0) (hzS 1) (hzS 2) (hzS 3) hcoll4).1
      rw [hd_eq, hu_eq] at hdec
      have hrw : u * (z 0 + z 2) * (u + d + (z 0 + z 2)) =
          u * ((z 0 + z 2) ^ 2 + (u + d) * (z 0 + z 2)) := by ring
      rw [hrw] at hdec
      have hh_m : z 0 + z 2 ∈ polySpace m :=
        add_mem_polySpace_of_mem_monicShell
          (mem_coprimeMonicShell_iff.mp (hzS 0)).1 (mem_coprimeMonicShell_iff.mp (hzS 2)).1
      exact ⟨hzS, hdec, hu_eq, hd_eq, hh_m⟩
    obtain ⟨hz₀S, hdec₀, _, _, hh₀_m⟩ := hmem_fib z₀ hz₀
    let h₀ := z₀ 0 + z₀ 2
    let x₀ := z₀ 0
    refine Finset.card_le_card_of_injOn (fun z => (z 0 + z 2) + h₀) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe] at hz ⊢
      obtain ⟨hzS, hdec, _, _, hh_m⟩ := hmem_fib z hz
      rw [mem_diffSubspace_iff]
      refine ⟨add_mem_polySpace hh_m hh₀_m, z 0 + x₀,
        add_mem_polySpace_of_mem_monicShell
          (mem_coprimeMonicShell_iff.mp (hzS 0)).1
          (mem_coprimeMonicShell_iff.mp (hz₀S 0)).1, ?_⟩
      have hs := dvd_add hdec hdec₀
      dsimp only [h₀, x₀]
      have hc : (d * (z 0) ^ 2 + u * ((z 0 + z 2) ^ 2 + (u + d) * (z 0 + z 2))) +
          (d * (z₀ 0) ^ 2 + u * ((z₀ 0 + z₀ 2) ^ 2 + (u + d) * (z₀ 0 + z₀ 2))) =
          d * (z 0 + z₀ 0) ^ 2 +
          u * (((z 0 + z 2) + (z₀ 0 + z₀ 2)) ^ 2 +
            (u + d) * ((z 0 + z 2) + (z₀ 0 + z₀ 2))) := by
        simp only [poly_add_sq]; ring
      rwa [← hc]
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_coe] at hz₁ hz₂
      dsimp only at heq
      have hh_eq : z₁ 0 + z₁ 2 = z₂ 0 + z₂ 2 := add_right_cancel heq
      obtain ⟨hz₁S, hdec₁, hu₁, hd₁, _⟩ := hmem_fib z₁ hz₁
      obtain ⟨hz₂S, hdec₂, hu₂, hd₂, _⟩ := hmem_fib z₂ hz₂
      have hdiff : M ∣ d * (z₁ 0 + z₂ 0) ^ 2 := by
        have hs := dvd_add hdec₁ hdec₂
        rw [hh_eq] at hs
        have hc : (d * (z₁ 0) ^ 2 + u * ((z₂ 0 + z₂ 2) ^ 2 + (u + d) * (z₂ 0 + z₂ 2))) +
            (d * (z₂ 0) ^ 2 + u * ((z₂ 0 + z₂ 2) ^ 2 + (u + d) * (z₂ 0 + z₂ 2))) =
            d * (z₁ 0 + z₂ 0) ^ 2 +
            (u * ((z₂ 0 + z₂ 2) ^ 2 + (u + d) * (z₂ 0 + z₂ 2)) +
              u * ((z₂ 0 + z₂ 2) ^ 2 + (u + d) * (z₂ 0 + z₂ 2))) := by
          rw [poly_add_sq (z₁ 0) (z₂ 0)]; ring
        rwa [hc, poly_add_self, add_zero] at hs
      have hdz : M ∣ z₁ 0 + z₂ 0 := hM_red _ (hcop_d.symm.dvd_of_dvd_mul_left hdiff)
      have hz0_eq : z₁ 0 = z₂ 0 := by
        by_contra hne0
        have hnz : z₁ 0 + z₂ 0 ≠ 0 := fun hz => hne0 ((poly_add_eq_zero_iff _ _).mp hz)
        have hle := Polynomial.natDegree_le_of_dvd hdz hnz
        have hlt := natDegree_lt_of_mem_polySpace_ne_zero
          (add_mem_polySpace_of_mem_monicShell
            (mem_coprimeMonicShell_iff.mp (hz₁S 0)).1
            (mem_coprimeMonicShell_iff.mp (hz₂S 0)).1) hnz
        omega
      have hu12 : z₁ 0 + z₁ 1 = z₂ 0 + z₂ 1 := hu₁.trans hu₂.symm
      have hd12 : z₁ 0 + z₁ 1 + z₁ 2 + z₁ 3 = z₂ 0 + z₂ 1 + z₂ 2 + z₂ 3 := hd₁.trans hd₂.symm
      funext i; fin_cases i
      · exact hz0_eq
      · dsimp only
        calc z₁ 1 = z₁ 0 + (z₁ 0 + z₁ 1) := (poly_add_cancel_left _ _).symm
          _ = z₂ 0 + (z₂ 0 + z₂ 1) := by rw [hu12, hz0_eq]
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
        rw [hw1, hw2, hd12, hu12, hh_eq, hz0_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp

private theorem cube_le_eight_mul_two_pow (m : ℕ) : m ^ 3 ≤ 8 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm4 : 4 ≤ m
    · have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
        have h1 : 3 * m ^ 2 + 3 * m + 1 ≤ 4 * m ^ 2 := by nlinarith
        have h2 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := hstep
        _ ≤ 2 * (8 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
        _ = 8 * 2 ^ (m + 1) := by rw [pow_succ']; ring
    · interval_cases m <;> norm_num

open Classical in
/-- Count of nonzero pairs `(u, δ) ∈ (𝒫_{< m} \ {0})^2` with `M₂(u, δ) = 0`:
strictly less than `2 m · 2^m` (Section 4.1, Equation (4.3)). -/
theorem card_M2_zero_pairs_lt {m : ℕ} (hm : 1 ≤ m) :
    (((polySpace m).erase 0 ×ˢ (polySpace m).erase 0).filter
      (fun p => cartierMinor2 p.1 p.2 = 0)).card < 2 * m * 2 ^ m := by
  let S := ((polySpace m).erase 0 ×ˢ (polySpace m).erase 0).filter
    (fun p => cartierMinor2 p.1 p.2 = 0)
  let Block (p : ℕ) : Finset (F2Poly × F2Poly) :=
    (monicShell p ×ˢ (((polySpace ((m + 1 - p) / 2)).erase 0) ×ˢ
      ((polySpace ((m + 1 - p) / 2)).erase 0))).image
      (fun t => (t.2.1 ^ 2 * t.1, t.2.2 ^ 2 * t.1))
  have hsub : S ⊆ (Finset.range m).biUnion Block := by
    rintro ⟨u, d⟩ hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
    obtain ⟨⟨⟨hu0, hu_m⟩, ⟨hd0, hd_m⟩⟩, hm2⟩ := hp
    let g := EuclideanDomain.gcd (polyEvenPart u) (polyOddPart u)
    let ga := EuclideanDomain.gcdA (polyEvenPart u) (polyOddPart u)
    let gb := EuclideanDomain.gcdB (polyEvenPart u) (polyOddPart u)
    have hg0 : g ≠ 0 := by
      intro hz
      obtain ⟨he0, ho0⟩ := EuclideanDomain.gcd_eq_zero_iff.mp hz
      apply hu0
      rw [← polyEvenOdd_decomp u, he0, ho0]; simp
    rcases EuclideanDomain.gcd_dvd_left (polyEvenPart u) (polyOddPart u) with ⟨a₀, ha₀⟩
    rcases EuclideanDomain.gcd_dvd_right (polyEvenPart u) (polyOddPart u) with ⟨a₁, ha₁⟩
    change polyEvenPart u = g * a₀ at ha₀
    change polyOddPart u = g * a₁ at ha₁
    have hab : g = polyEvenPart u * ga + polyOddPart u * gb :=
      EuclideanDomain.gcd_eq_gcd_ab _ _
    have hlin_ab : polyEvenPart u * ga + polyOddPart u * gb = (g * a₀) * ga + (g * a₁) * gb :=
      congrArg₂ (· + ·) (congrArg (· * ga) ha₀) (congrArg (· * gb) ha₁)
    have hcop_a : IsCoprime a₀ a₁ := by
      have hmul : g * 1 = g * (ga * a₀ + gb * a₁) := by
        calc g * 1 = g := mul_one g
          _ = polyEvenPart u * ga + polyOddPart u * gb := hab
          _ = (g * a₀) * ga + (g * a₁) * gb := hlin_ab
          _ = g * (ga * a₀ + gb * a₁) := by ring
      exact ⟨_, _, (mul_left_cancel₀ hg0 hmul).symm⟩
    let P := a₀ ^ 2 + X * a₁ ^ 2
    have hu_eq : u = g ^ 2 * P := by
      have hdec := (polyEvenOdd_decomp u).symm
      have h1 : polyEvenPart u ^ 2 = (g * a₀) ^ 2 := congrArg (· ^ 2) ha₀
      have h2 : polyOddPart u ^ 2 = (g * a₁) ^ 2 := congrArg (· ^ 2) ha₁
      rw [hdec, h1, h2]; dsimp only [P]; ring
    have hP0 : P ≠ 0 := right_ne_zero_of_mul (hu_eq ▸ hu0)
    have hrel_a : polyOddPart d * a₀ = polyEvenPart d * a₁ := by
      have hr : polyOddPart d * polyEvenPart u = polyEvenPart d * polyOddPart u :=
        (poly_add_eq_zero_iff _ _).mp hm2
      have hr' : polyOddPart d * (g * a₀) = polyEvenPart d * (g * a₁) := by
        calc polyOddPart d * (g * a₀) = polyOddPart d * polyEvenPart u :=
              congrArg (polyOddPart d * ·) ha₀.symm
          _ = polyEvenPart d * polyOddPart u := hr
          _ = polyEvenPart d * (g * a₁) := congrArg (polyEvenPart d * ·) ha₁
      have hmul : (polyOddPart d * a₀) * g = (polyEvenPart d * a₁) * g := by
        calc (polyOddPart d * a₀) * g = polyOddPart d * (g * a₀) := by ring
          _ = polyEvenPart d * (g * a₁) := hr'
          _ = (polyEvenPart d * a₁) * g := by ring
      exact mul_right_cancel₀ hg0 hmul
    have hex_c : ∃ c : F2Poly, polyEvenPart d = c * a₀ ∧ polyOddPart d = c * a₁ := by
      have hdvd0 : a₀ ∣ polyEvenPart d := by
        have hdvd_prod : a₀ ∣ polyEvenPart d * a₁ := ⟨polyOddPart d, by rw [← hrel_a, mul_comm]⟩
        exact hcop_a.dvd_of_dvd_mul_right hdvd_prod
      rcases hdvd0 with ⟨c, hc0⟩
      rw [mul_comm] at hc0
      by_cases ha0z : a₀ = 0
      · subst ha0z
        rcases hcop_a with ⟨r1, r2, hr12⟩
        rw [mul_zero, zero_add] at hr12
        have ha1_1 : a₁ = 1 :=
          (isUnit_iff_eq_one a₁).mp ⟨⟨a₁, r2, by rw [mul_comm, hr12], hr12⟩, rfl⟩
        rw [mul_zero] at hc0
        exact ⟨polyOddPart d, by simp [hc0], by simp [ha1_1]⟩
      · refine ⟨c, hc0, ?_⟩
        rw [hc0] at hrel_a
        have hm1 : polyOddPart d * a₀ = (c * a₁) * a₀ := by rw [hrel_a]; ring
        exact mul_right_cancel₀ ha0z hm1
    rcases hex_c with ⟨c, hc0, hc1⟩
    have hd_eq : d = c ^ 2 * P := by
      nth_rw 1 [← polyEvenOdd_decomp d]
      rw [hc0, hc1]; dsimp only [P]; ring
    have hc_nz : c ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide : 2 ≠ 0), zero_mul] at hd_eq
      exact hd0 hd_eq
    let p := P.natDegree
    have hp_lt : p < m := by
      have hud := natDegree_lt_of_mem_polySpace_ne_zero hu_m hu0
      rw [hu_eq, natDegree_mul (pow_ne_zero 2 hg0) hP0] at hud
      omega
    have hg_mem : g ∈ polySpace ((m + 1 - p) / 2) := by
      have hud := natDegree_lt_of_mem_polySpace_ne_zero hu_m hu0
      rw [hu_eq, natDegree_mul (pow_ne_zero 2 hg0) hP0, sq, natDegree_mul hg0 hg0] at hud
      rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hg0]
      exact Nat.cast_lt.mpr (by dsimp only [p] at hud ⊢; omega)
    have hc_mem : c ∈ polySpace ((m + 1 - p) / 2) := by
      have hdd := natDegree_lt_of_mem_polySpace_ne_zero hd_m hd0
      rw [hd_eq, natDegree_mul (pow_ne_zero 2 hc_nz) hP0, sq, natDegree_mul hc_nz hc_nz] at hdd
      rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hc_nz]
      exact Nat.cast_lt.mpr (by dsimp only [p] at hdd ⊢; omega)
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_range.mpr hp_lt, ?_⟩
    dsimp only [Block]
    rw [Finset.mem_image]
    refine ⟨(P, (g, c)), ?_, Prod.ext hu_eq.symm hd_eq.symm⟩
    simp only [Finset.mem_product, Finset.mem_erase]
    exact ⟨mem_monicShell_iff.mpr ⟨monic_of_ne_zero hP0, rfl⟩, ⟨hg0, hg_mem⟩, ⟨hc_nz, hc_mem⟩⟩
  have hBlock_lt : ∀ p ∈ Finset.range m, (Block p).card < 2 * 2 ^ m := by
    intro p hp
    rw [Finset.mem_range] at hp
    let k := (m + 1 - p) / 2
    have h0_mem : (0 : F2Poly) ∈ polySpace k := zero_mem_polySpace k
    calc (Block p).card
        ≤ (monicShell p ×ˢ (((polySpace k).erase 0) ×ˢ ((polySpace k).erase 0))).card :=
            Finset.card_image_le
      _ = 2 ^ p * ((2 ^ k - 1) * (2 ^ k - 1)) := by
            rw [Finset.card_product, Finset.card_product, card_monicShell,
              Finset.card_erase_of_mem h0_mem, card_polySpace]
      _ < 2 ^ p * (2 ^ k * 2 ^ k) := by
            have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.two_pow_pos p)
            exact Nat.mul_lt_mul'' (by omega) (by omega)
      _ = 2 ^ (p + 2 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega)
      _ = 2 * 2 ^ m := by rw [pow_succ']
  have hne_range : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  calc S.card
      ≤ ((Finset.range m).biUnion Block).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.range m, (Block p).card := Finset.card_biUnion_le
    _ < ∑ _p ∈ Finset.range m, 2 * 2 ^ m := Finset.sum_lt_sum_of_nonempty hne_range hBlock_lt
    _ = 2 * m * 2 ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- **Equation (4.3) (`eq:diag-plus-M2zero`):**
For every `m ≥ 2`, `((3 + 2 m) · 2^{2m} : ℝ) < 7 · 2^{(7/3) m}`. -/
theorem diag_plus_M2_zero_real_lt {m : ℕ} (hm : 2 ≤ m) :
    ((3 + 2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) < 7 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ)) := by
  have hm_cube : (2 * (m : ℝ)) ^ 3 < (4 * (2 : ℝ) ^ ((m : ℝ) / 3)) ^ 3 := by
    have hnat : (2 * m) ^ 3 < 64 * 2 ^ m := by
      have hle := cube_le_eight_mul_two_pow m
      by_cases hm5 : 5 ≤ m
      · have hstrict : m ^ 3 < 8 * 2 ^ m := by
          rcases Nat.exists_eq_add_of_le hm5 with ⟨t, rfl⟩
          have hbase := cube_le_eight_mul_two_pow (4 + t)
          have hstep : (5 + t) ^ 3 < 2 * (4 + t) ^ 3 := by
            have ht3 : 0 ≤ t ^ 3 := Nat.zero_le _
            nlinarith
          calc (5 + t) ^ 3 < 2 * (4 + t) ^ 3 := hstep
            _ ≤ 2 * (8 * 2 ^ (4 + t)) := Nat.mul_le_mul_left 2 hbase
            _ = 8 * 2 ^ (5 + t) := by
                rw [show 5 + t = (4 + t) + 1 by omega, pow_succ']; ring
        calc (2 * m) ^ 3 = 8 * m ^ 3 := by ring
          _ < 8 * (8 * 2 ^ m) := Nat.mul_lt_mul_of_pos_left hstrict (by decide)
          _ = 64 * 2 ^ m := by ring
      · interval_cases m <;> norm_num
    have hreal_lt : ((2 * m : ℕ) : ℝ) ^ 3 < 64 * (2 : ℝ) ^ m := by exact_mod_cast hnat
    have hrhs : (4 * (2 : ℝ) ^ ((m : ℝ) / 3)) ^ 3 = 64 * (2 : ℝ) ^ m := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((m : ℝ) / 3) * (3 : ℕ) = (m : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hrhs]
    simpa using hreal_lt
  have h2m_lt : 2 * (m : ℝ) < 4 * (2 : ℝ) ^ ((m : ℝ) / 3) := by
    by_contra hnot
    have hge : 4 * (2 : ℝ) ^ ((m : ℝ) / 3) ≤ 2 * (m : ℝ) := not_lt.mp hnot
    have hpow := pow_le_pow_left₀ (by positivity) hge 3
    linarith
  have h3_le : (3 : ℝ) ≤ 3 * (2 : ℝ) ^ ((m : ℝ) / 3) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 3) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hsplit : (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ)) =
      (2 : ℝ) ^ ((m : ℝ) / 3) * (2 : ℝ) ^ (2 * m) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * m), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; ring
  rw [hsplit]
  push_cast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  nlinarith

/-- Trimming parameter `D_s := 2^{s - 1} + 6` (Section 4.1). -/
def trimParamD (s : ℕ) : ℕ := 2 ^ (s - 1) + 6

open Classical in
/-- Degree-trimmed difference subspace `ℋ''_s := {w ∈ ℋ_{u, δ} : w, z_w ∈ 𝒫_{< m - D_s}}`. -/
noncomputable def trimmedDiffSubspace (m s : ℕ) (M u d : F2Poly) : Finset F2Poly :=
  (diffSubspace m M u d).filter
    (fun w => w ∈ polySpace (m - trimParamD s) ∧
      diffPartner m M u d w ∈ polySpace (m - trimParamD s))

open Classical in
/-- Outer `3`-shift kernel `ker(Θ₃) = {(f, g, h) ∈ (ℋ''_s)^3 : f + T^2 g + T^4 h = 0}`
(Equation (4.4)). -/
noncomputable def outerShiftKernel (m s : ℕ) (M u d : F2Poly) :
    Finset (F2Poly × F2Poly × F2Poly) :=
  (trimmedDiffSubspace m s M u d ×ˢ
    (trimmedDiffSubspace m s M u d ×ˢ trimmedDiffSubspace m s M u d)).filter
    (fun t => t.1 + X ^ 2 * t.2.1 + X ^ 4 * t.2.2 = 0)

open Classical in
/-- Numerator polynomial `P_w(T) := z_f + T z_g + T^2 z_h` (Equation (4.5)). -/
noncomputable def outerShiftP (m : ℕ) (M u d : F2Poly)
    (t : F2Poly × F2Poly × F2Poly) : F2Poly :=
  diffPartner m M u d t.1 + X * diffPartner m M u d t.2.1 + X ^ 2 * diffPartner m M u d t.2.2

/-- Denominator polynomial `Q_w(T) := (T^2 + T) g + (T^4 + T^2) h` (Equation (4.6)). -/
noncomputable def outerShiftQ (t : F2Poly × F2Poly × F2Poly) : F2Poly :=
  (X ^ 2 + X) * t.2.1 + (X ^ 4 + X ^ 2) * t.2.2

open Classical in
/-- Inner degenerate kernel `𝒦_{0, s} := {w ∈ ker(Θ₃) : Q_w = 0}` (Section 4.2). -/
noncomputable def innerDegenerateKernel (m s : ℕ) (M u d : F2Poly) :
    Finset (F2Poly × F2Poly × F2Poly) :=
  (outerShiftKernel m s M u d).filter (fun t => outerShiftQ t = 0)

private theorem mul_X_pow_mem_polySpace {a b : ℕ} {f : F2Poly}
    (hf : f ∈ polySpace b) : X ^ a * f ∈ polySpace (a + b) := by
  rw [mem_polySpace_iff]
  by_cases hfz : f = 0
  · rw [hfz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  · have hlt := natDegree_lt_of_mem_polySpace_ne_zero hf hfz
    have hXa : (X ^ a : F2Poly) ≠ 0 := pow_ne_zero a X_ne_zero
    rw [degree_eq_natDegree (mul_ne_zero hXa hfz), natDegree_mul hXa hfz, natDegree_X_pow]
    exact Nat.cast_lt.mpr (by omega)

private theorem sum_mem_polySpace {ι : Type*} (S : Finset ι) (k : ℕ) (F : ι → F2Poly)
    (hF : ∀ i ∈ S, F i ∈ polySpace k) : ∑ i ∈ S, F i ∈ polySpace k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero_mem_polySpace k
  | insert a S' hna ih =>
    rw [Finset.sum_insert hna]
    exact add_mem_polySpace (hF a (Finset.mem_insert_self a S'))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem finset_sum_sq {ι : Type*} (S : Finset ι) (F : ι → F2Poly) :
    (∑ i ∈ S, F i) ^ 2 = ∑ i ∈ S, (F i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' hna ih =>
    rw [Finset.sum_insert hna, Finset.sum_insert hna, poly_add_sq, ih]

open Classical in
/-- Cardinality rank–nullity chain `(4.4)` and exact polynomial proportionality
`P_{w₁} Q_{w₂} = P_{w₂} Q_{w₁}` (**Equation (4.7)**) on `ker(Θ₃)`. -/
theorem outerShiftKernel_card_and_proportionality {m s : ℕ} {M u d : F2Poly}
    (hs : 1 ≤ s) (hm : trimParamD s + 4 ≤ m)
    (hM : IsSemiprimeOrInertModulus m M)
    (hd_mem : d ∈ polySpace m) (hd0 : d ≠ 0) :
    let D := trimParamD s
    let H := diffSubspace m M u d
    let H'' := trimmedDiffSubspace m s M u d
    let Ker := outerShiftKernel m s M u d
    H.card ≤ 2 ^ (2 * D) * H''.card ∧
    H''.card ^ 3 ≤ 2 ^ (m + 4 - D) * Ker.card ∧
    (∀ w ∈ Ker,
      outerShiftP m M u d w ∈ polySpace (m + 2 - D) ∧
      outerShiftQ w ∈ polySpace (m + 4 - D) ∧
      M ∣ d * (outerShiftP m M u d w) ^ 2 + u * (outerShiftQ w) ^ 2) ∧
    (∀ w₁ ∈ Ker, ∀ w₂ ∈ Ker,
      outerShiftP m M u d w₁ * outerShiftQ w₂ = outerShiftP m M u d w₂ * outerShiftQ w₁) := by
  intro D H H'' Ker
  have _ := hs
  have h2s_pos : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have hD_def : D = 2 ^ (s - 1) + 6 := rfl
  have hD7 : 7 ≤ D := by omega
  obtain ⟨hM_sh, hM_min, hM_red, _⟩ := semiprimeOrInert_properties (by omega) hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  have hcop_d : IsCoprime d M :=
    isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hd_mem hd0
  obtain ⟨h0H, hp0, hp_spec, _, hp_add⟩ :=
    diffSubspace_partner_props (by omega) hM hd_mem hd0 (u := u)
  -- Step 1: Trim `w` and `z_w` by `D` coefficients each:
  let topD : F2Poly → F2Poly := fun f =>
    ∑ j ∈ Finset.range D, Polynomial.monomial j (f.coeff (m - D + j))
  have htopD_add : ∀ a b : F2Poly, topD (a + b) = topD a + topD b := by
    intro a b; dsimp only [topD]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.coeff_add, map_add (Polynomial.monomial j)]
  have htopD_mem : ∀ f : F2Poly, topD f ∈ polySpace D := by
    intro f; rw [mem_polySpace_iff]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe D)).mpr fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact lt_of_le_of_lt (Polynomial.degree_monomial_le j _) (WithBot.coe_lt_coe.mpr hj)
  have htopD_zero_iff : ∀ f ∈ polySpace m, topD f = 0 ↔ f ∈ polySpace (m - D) := by
    intro f hfm
    constructor
    · intro htz
      rw [mem_polySpace_iff]
      by_cases hfz : f = 0
      · rw [hfz]; exact WithBot.bot_lt_coe _
      · refine (Polynomial.degree_lt_iff_coeff_zero f (m - D)).mpr fun k hk => ?_
        by_cases hkm : k < m
        · let j := k - (m - D)
          have hjD : j < D := by omega
          have hk_eq : m - D + j = k := by omega
          have hc := congrArg (fun p : F2Poly => p.coeff j) htz
          dsimp only [topD] at hc
          rw [finset_sum_coeff, Finset.sum_eq_single j
            (fun i _ hij => by rw [coeff_monomial]; simp [hij])
            (fun hnot => False.elim (hnot (Finset.mem_range.mpr hjD)))] at hc
          simpa [coeff_monomial, hk_eq] using hc
        · exact coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le (mem_polySpace_iff.mp hfm) (Nat.cast_le.mpr (by omega)))
    · intro hfmD
      ext k; dsimp only [topD]; rw [finset_sum_coeff, coeff_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfc : f.coeff (m - D + j) = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (mem_polySpace_iff.mp hfmD)
          (Nat.cast_le.mpr (by omega)))
      simp [hfc]
  let H' := H.filter (fun w => w ∈ polySpace (m - D))
  have htrim1 : H.card ≤ 2 ^ D * H'.card := by
    have hker1 : H.filter (fun w => topD w = 0) = H' := by
      ext w; simp only [H', Finset.mem_filter]
      exact and_congr_right fun hw => htopD_zero_iff w (mem_diffSubspace_iff.mp hw).1
    calc H.card
        ≤ (polySpace D).card * (H.filter (fun w => topD w = 0)).card :=
            finset_f2_hom_card_le poly_add_self H (polySpace D) topD h0H
              (fun _ hx _ hy => (hp_add _ hx _ hy).1) htopD_add (fun f _ => htopD_mem f)
      _ = 2 ^ D * H'.card := by rw [card_polySpace D, hker1]
  have h0H' : (0 : F2Poly) ∈ H' := Finset.mem_filter.mpr ⟨h0H, zero_mem_polySpace (m - D)⟩
  have haddH' : ∀ a ∈ H', ∀ b ∈ H', a + b ∈ H' := by
    intro a ha b hb; rw [Finset.mem_filter] at ha hb ⊢
    exact ⟨(hp_add _ ha.1 _ hb.1).1, add_mem_polySpace ha.2 hb.2⟩
  -- For `topD ∘ diffPartner`, note `diffPartner` is only additive ON `H`, so restrict via subtype
  -- or define an additive map on `{w // w ∈ H'}`!
  have htrim2 : H'.card ≤ 2 ^ D * H''.card := by
    let Φz : F2Poly → F2Poly := fun w => topD (diffPartner m M u d w)
    have hΦz0 : Φz 0 = 0 := by
      dsimp only [Φz]; rw [hp0]
      exact (htopD_zero_iff 0 (zero_mem_polySpace m)).mpr (zero_mem_polySpace (m - D))
    have hΦz_add_on : ∀ a ∈ H', ∀ b ∈ H', Φz (a + b) = Φz a + Φz b := by
      intro a ha b hb
      dsimp only [Φz]
      rw [(hp_add a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1).2, htopD_add]
    let KerZ := H'.filter (fun w => Φz w = 0)
    have hfib : ∀ b ∈ H'.image Φz, (H'.filter (fun w => Φz w = b)).card ≤ KerZ.card := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨w₀, hw₀, rfl⟩
      refine Finset.card_le_card_of_injOn (fun w => w₀ + w) ?_ ?_
      · intro w hw
        simp only [KerZ, Finset.mem_coe, Finset.mem_filter] at hw ⊢
        refine ⟨haddH' w₀ hw₀ w hw.1, ?_⟩
        rw [hΦz_add_on w₀ hw₀ w hw.1, hw.2, ← hΦz_add_on w₀ hw₀ w₀ hw₀, poly_add_self, hΦz0]
      · intro x₁ _ x₂ _ heq; exact add_left_cancel heq
    have hker2 : KerZ = H'' := by
      ext w; simp only [KerZ, H', H'', trimmedDiffSubspace, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hwH, hwD⟩, hfz⟩
        exact ⟨hwH, hwD, (htopD_zero_iff _ (hp_spec w hwH).1).mp hfz⟩
      · rintro ⟨hwH, hwD, hzwD⟩
        exact ⟨⟨hwH, hwD⟩, (htopD_zero_iff _ (hp_spec w hwH).1).mpr hzwD⟩
    calc H'.card
        = ∑ b ∈ H'.image Φz, (H'.filter (fun w => Φz w = b)).card :=
            Finset.card_eq_sum_card_image Φz H'
      _ ≤ ∑ _b ∈ H'.image Φz, KerZ.card := Finset.sum_le_sum hfib
      _ = (H'.image Φz).card * KerZ.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (polySpace D).card * KerZ.card := Nat.mul_le_mul_right _
            (Finset.card_le_card (Finset.image_subset_iff.mpr fun w _ => htopD_mem _))
      _ = 2 ^ D * H''.card := by rw [card_polySpace D, hker2]
  have hH_trim : H.card ≤ 2 ^ (2 * D) * H''.card := by
    calc H.card ≤ 2 ^ D * H'.card := htrim1
      _ ≤ 2 ^ D * (2 ^ D * H''.card) := Nat.mul_le_mul_left _ htrim2
      _ = 2 ^ (2 * D) * H''.card := by rw [← mul_assoc, ← pow_add, ← two_mul]
  -- Step 2: Outer `3`-shift rank–nullity `(4.4)`:
  let H3 := H'' ×ˢ (H'' ×ˢ H'')
  let Θ₃ : F2Poly × F2Poly × F2Poly → F2Poly := fun t => t.1 + X ^ 2 * t.2.1 + X ^ 4 * t.2.2
  have h0H'' : (0 : F2Poly) ∈ H'' := by
    simp only [H'', trimmedDiffSubspace, Finset.mem_filter]
    exact ⟨h0H, zero_mem_polySpace (m - D), by rw [hp0]; exact zero_mem_polySpace (m - D)⟩
  have haddH'' : ∀ a ∈ H'', ∀ b ∈ H'', a + b ∈ H'' := by
    intro a ha b hb
    simp only [H'', trimmedDiffSubspace, Finset.mem_filter] at ha hb ⊢
    refine ⟨(hp_add _ ha.1 _ hb.1).1, add_mem_polySpace ha.2.1 hb.2.1, ?_⟩
    rw [(hp_add _ ha.1 _ hb.1).2]
    exact add_mem_polySpace ha.2.2 hb.2.2
  have hchar3 : ∀ t : F2Poly × F2Poly × F2Poly, t + t = 0 := by
    rintro ⟨a, b, c⟩
    exact Prod.ext (poly_add_self a) (Prod.ext (poly_add_self b) (poly_add_self c))
  have hsub_space : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → polySpace k₁ ⊆ polySpace k₂ := by
    intro k₁ k₂ hle f hf
    rw [mem_polySpace_iff] at hf ⊢
    exact lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr hle)
  have hΘ3_mem : ∀ t ∈ H3, Θ₃ t ∈ polySpace (m + 4 - D) := by
    rintro ⟨f, g, h⟩ ht
    simp only [H3, H'', trimmedDiffSubspace, Finset.mem_product, Finset.mem_filter] at ht
    have hf1 : f ∈ polySpace (m + 4 - D) := hsub_space (by omega) ht.1.2.1
    have hg1 : X ^ 2 * g ∈ polySpace (m + 4 - D) :=
      hsub_space (by omega) (mul_X_pow_mem_polySpace ht.2.1.2.1)
    have hh1 : X ^ 4 * h ∈ polySpace (m + 4 - D) :=
      hsub_space (by omega) (mul_X_pow_mem_polySpace ht.2.2.2.1)
    exact add_mem_polySpace (add_mem_polySpace hf1 hg1) hh1
  have hKer_le : H''.card ^ 3 ≤ 2 ^ (m + 4 - D) * Ker.card := by
    have hcard3 : H3.card = H''.card ^ 3 := by
      dsimp only [H3]; rw [Finset.card_product, Finset.card_product]; ring
    rw [← hcard3, ← card_polySpace (m + 4 - D)]
    dsimp only [Ker, outerShiftKernel]
    refine finset_f2_hom_card_le hchar3 H3 (polySpace (m + 4 - D)) Θ₃ ?_ ?_ ?_ hΘ3_mem
    · dsimp only [H3]; simp [h0H'']
    · rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2
      dsimp only [H3] at h1 h2 ⊢
      simp only [Finset.mem_product] at h1 h2 ⊢
      exact ⟨haddH'' _ h1.1 _ h2.1, haddH'' _ h1.2.1 _ h2.2.1, haddH'' _ h1.2.2 _ h2.2.2⟩
    · rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
      dsimp only [Θ₃]; simp only [Prod.fst_add, Prod.snd_add]; ring
  -- Step 3: Degree bounds and `M ∣ δ P_w^2 + u Q_w^2` for `w ∈ Ker`:
  have hPQ_props : ∀ w ∈ Ker,
      outerShiftP m M u d w ∈ polySpace (m + 2 - D) ∧
      outerShiftQ w ∈ polySpace (m + 4 - D) ∧
      M ∣ d * (outerShiftP m M u d w) ^ 2 + u * (outerShiftQ w) ^ 2 := by
    rintro ⟨f, g, h⟩ hw
    simp only [Ker, outerShiftKernel, trimmedDiffSubspace, Finset.mem_filter,
      Finset.mem_product] at hw
    obtain ⟨⟨⟨hfH, _, hzfD⟩, ⟨hgH, hgD, hzgD⟩, ⟨hhH, hhD, hzhD⟩⟩, hfgh⟩ := hw
    have hP_mem : outerShiftP m M u d (f, g, h) ∈ polySpace (m + 2 - D) := by
      unfold outerShiftP; dsimp only
      have h1 : diffPartner m M u d f ∈ polySpace (m + 2 - D) := hsub_space (by omega) hzfD
      have h2 : X * diffPartner m M u d g ∈ polySpace (m + 2 - D) := by
        simpa only [pow_one] using
          hsub_space (by omega : 1 + (m - D) ≤ m + 2 - D) (mul_X_pow_mem_polySpace (a := 1) hzgD)
      have h3 : X ^ 2 * diffPartner m M u d h ∈ polySpace (m + 2 - D) :=
        hsub_space (by omega) (mul_X_pow_mem_polySpace hzhD)
      exact add_mem_polySpace (add_mem_polySpace h1 h2) h3
    have hQ_mem : outerShiftQ (f, g, h) ∈ polySpace (m + 4 - D) := by
      unfold outerShiftQ; dsimp only
      have h1 : (X ^ 2 + X) * g = X ^ 2 * g + X ^ 1 * g := by ring
      have h2 : (X ^ 4 + X ^ 2) * h = X ^ 4 * h + X ^ 2 * h := by ring
      rw [h1, h2]
      exact add_mem_polySpace
        (add_mem_polySpace
          (hsub_space (by omega) (mul_X_pow_mem_polySpace hgD))
          (hsub_space (by omega) (mul_X_pow_mem_polySpace hgD)))
        (add_mem_polySpace
          (hsub_space (by omega) (mul_X_pow_mem_polySpace hhD))
          (hsub_space (by omega) (mul_X_pow_mem_polySpace hhD)))
    have hd_f := (hp_spec f hfH).2
    have hd_g := (hp_spec g hgH).2
    have hd_h := (hp_spec h hhH).2
    have hf_eq : f = X ^ 2 * g + X ^ 4 * h := by
      calc f = (f + X ^ 2 * g + X ^ 4 * h) + (X ^ 2 * g + X ^ 4 * h) := by
            have hc : (f + X ^ 2 * g + X ^ 4 * h) + (X ^ 2 * g + X ^ 4 * h) =
                f + (X ^ 2 * g + X ^ 2 * g) + (X ^ 4 * h + X ^ 4 * h) := by ring
            rw [hc, poly_add_self, poly_add_self]; simp
        _ = X ^ 2 * g + X ^ 4 * h := by rw [hfgh, zero_add]
    have hcomb : M ∣ d * (outerShiftP m M u d (f, g, h)) ^ 2 + u * (outerShiftQ (f, g, h)) ^ 2 := by
      have hs := dvd_add hd_f
        (dvd_add (dvd_mul_of_dvd_right hd_g (X ^ 2)) (dvd_mul_of_dvd_right hd_h (X ^ 4)))
      unfold outerShiftP outerShiftQ; dsimp only
      rw [poly_add_sq, poly_add_sq, mul_pow, mul_pow,
        poly_add_sq ((X ^ 2 + X) * g), mul_pow, mul_pow,
        poly_add_sq (X ^ 2), poly_add_sq (X ^ 4)]
      conv at hs => arg 2; arg 1; arg 2; rw [hf_eq]
      rw [poly_add_sq (X ^ 2 * g) (X ^ 4 * h), mul_pow, mul_pow] at hs
      have halg : (d * (diffPartner m M u d f) ^ 2 +
          u * ((X ^ 2) ^ 2 * g ^ 2 + (X ^ 4) ^ 2 * h ^ 2 + (u + d) * (X ^ 2 * g + X ^ 4 * h))) +
          (X ^ 2 * (d * (diffPartner m M u d g) ^ 2 + u * (g ^ 2 + (u + d) * g)) +
           X ^ 4 * (d * (diffPartner m M u d h) ^ 2 + u * (h ^ 2 + (u + d) * h))) =
          d * ((diffPartner m M u d f) ^ 2 + X ^ 2 * (diffPartner m M u d g) ^ 2 +
            (X ^ 2) ^ 2 * (diffPartner m M u d h) ^ 2) +
          u * (((X ^ 2) ^ 2 + X ^ 2) * g ^ 2 + ((X ^ 4) ^ 2 + (X ^ 2) ^ 2) * h ^ 2) +
          u * (u + d) * ((X ^ 2 * g + X ^ 2 * g) + (X ^ 4 * h + X ^ 4 * h)) := by ring
      rwa [halg, poly_add_self, poly_add_self, add_zero, mul_zero, add_zero] at hs
    exact ⟨hP_mem, hQ_mem, hcomb⟩
  -- Step 4: Proportionality `P_{w₁} Q_{w₂} = P_{w₂} Q_{w₁}` (Equation (4.7)):
  refine ⟨hH_trim, hKer_le, hPQ_props, ?_⟩
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨hP1, hQ1, hd1⟩ := hPQ_props w₁ hw₁
  obtain ⟨hP2, hQ2, hd2⟩ := hPQ_props w₂ hw₂
  let P₁ := outerShiftP m M u d w₁
  let Q₁ := outerShiftQ w₁
  let P₂ := outerShiftP m M u d w₂
  let Q₂ := outerShiftQ w₂
  have hdvd_d_cross : M ∣ d * (P₁ * Q₂ + P₂ * Q₁) ^ 2 := by
    have hs := dvd_add (dvd_mul_of_dvd_left hd1 (Q₂ ^ 2)) (dvd_mul_of_dvd_left hd2 (Q₁ ^ 2))
    have hc : (d * P₁ ^ 2 + u * Q₁ ^ 2) * Q₂ ^ 2 + (d * P₂ ^ 2 + u * Q₂ ^ 2) * Q₁ ^ 2 =
        d * (P₁ ^ 2 * Q₂ ^ 2 + P₂ ^ 2 * Q₁ ^ 2) +
        (u * Q₁ ^ 2 * Q₂ ^ 2 + u * Q₁ ^ 2 * Q₂ ^ 2) := by ring
    rw [hc, poly_add_self, add_zero] at hs
    have hsq : (P₁ * Q₂ + P₂ * Q₁) ^ 2 = P₁ ^ 2 * Q₂ ^ 2 + P₂ ^ 2 * Q₁ ^ 2 := by
      rw [poly_add_sq, mul_pow, mul_pow]
    rwa [hsq]
  have hdvd_cross : M ∣ P₁ * Q₂ + P₂ * Q₁ :=
    hM_red _ (hcop_d.symm.dvd_of_dvd_mul_left hdvd_d_cross)
  have hprod_mem : ∀ {A B : F2Poly},
      A ∈ polySpace (m + 2 - D) → B ∈ polySpace (m + 4 - D) → A * B ∈ polySpace (2 * m) := by
    intro A B hA hB
    rw [mem_polySpace_iff]
    by_cases hAz : A = 0
    · rw [hAz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · by_cases hBz : B = 0
      · rw [hBz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
      · have hdA := natDegree_lt_of_mem_polySpace_ne_zero hA hAz
        have hdB := natDegree_lt_of_mem_polySpace_ne_zero hB hBz
        rw [degree_eq_natDegree (mul_ne_zero hAz hBz), natDegree_mul hAz hBz]
        exact Nat.cast_lt.mpr (by omega)
  have hdiff_mem : P₁ * Q₂ + P₂ * Q₁ ∈ polySpace (2 * m) :=
    add_mem_polySpace (hprod_mem hP1 hQ2) (hprod_mem hP2 hQ1)
  by_contra hne
  have hnz : P₁ * Q₂ + P₂ * Q₁ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff _ _).mp hz)
  have hle := Polynomial.natDegree_le_of_dvd hdvd_cross hnz
  have hlt := natDegree_lt_of_mem_polySpace_ne_zero hdiff_mem hnz
  omega

/-! ## Section 4.3: Lemma 4.1 — Carlitz–Moore `2s`-Shift Recurrence and Inner Kernel Collapse -/

/-- The Carlitz–Moore recurrence polynomials `A_{k, i}(T) ∈ 𝔽₂[T]` (`k, i ≥ 0`, Equation (4.8)),
defined by `(1 + T^{2^{k+1}} U) G_{k+1}(T, U) = U G_k(T, U)` with
`G_0(T, U) = ∑_{i ≥ 0} T^i U^i`. -/
noncomputable def carlitzMooreCoeff : ℕ → ℕ → F2Poly
  | 0, i => X ^ i
  | _ + 1, 0 => 0
  | k + 1, i + 1 => carlitzMooreCoeff k i + X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i

/-- **Lemma 4.1(i) (`lem:carlitz-moore`, Equations (4.8)–(4.9)):**
Properties of `A_{k, i}(T) = carlitzMooreCoeff k i`:
1. `A_{0, i}(T) = T^i`;
2. `A_{k, i}(T) = 0` for `i < k`;
3. `A_{k, k}(T) = 1`;
4. For `i ≥ k`, `A_{k, i}(T) ≠ 0` and `deg_T A_{k, i}(T) = (i - k) · 2^k`;
5. Frobenius difference recurrence
   `A_{k, i}(T)^2 + A_{k, i}(T) = (T^{2^{k+1}} + T) A_{k+1, i}(T)`. -/
theorem lemma_4_1_i_carlitz_moore_poly :
    (∀ i : ℕ, carlitzMooreCoeff 0 i = X ^ i) ∧
    (∀ k i : ℕ, i < k → carlitzMooreCoeff k i = 0) ∧
    (∀ k : ℕ, carlitzMooreCoeff k k = 1) ∧
    (∀ k i : ℕ, k ≤ i →
      carlitzMooreCoeff k i ≠ 0 ∧ (carlitzMooreCoeff k i).natDegree = (i - k) * 2 ^ k) ∧
    (∀ k i : ℕ,
      (carlitzMooreCoeff k i) ^ 2 + carlitzMooreCoeff k i =
        (X ^ (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i) := by
  have h0 : ∀ i : ℕ, carlitzMooreCoeff 0 i = X ^ i := fun i => by simp [carlitzMooreCoeff]
  have hlt : ∀ i k : ℕ, i < k → carlitzMooreCoeff k i = 0 := by
    intro i
    induction i with
    | zero =>
      intro k hk
      rcases k with _ | k
      · omega
      · rfl
    | succ i ih =>
      intro k hk
      rcases k with _ | k
      · omega
      · unfold carlitzMooreCoeff
        rw [ih k (by omega), ih (k + 1) (by omega), mul_zero, add_zero]
  have hdiag : ∀ k : ℕ, carlitzMooreCoeff k k = 1 := by
    intro k
    induction k with
    | zero => simp [carlitzMooreCoeff]
    | succ k ih =>
      unfold carlitzMooreCoeff
      rw [ih, hlt k (k + 1) (by omega), mul_zero, add_zero]
  have hdeg : ∀ k i : ℕ, k ≤ i →
      carlitzMooreCoeff k i ≠ 0 ∧ (carlitzMooreCoeff k i).natDegree = (i - k) * 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro i _
      simp [carlitzMooreCoeff, pow_ne_zero _ X_ne_zero]
    | succ k ihk =>
      intro i hki
      rcases Nat.exists_eq_add_of_le hki with ⟨d, rfl⟩
      induction d with
      | zero =>
        simp [hdiag (k + 1)]
      | succ d ihd =>
        have hstep : carlitzMooreCoeff (k + 1) (k + 1 + (d + 1)) =
            carlitzMooreCoeff k (k + 1 + d) +
            X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) (k + 1 + d) := rfl
        rw [hstep]
        obtain ⟨hnz1, hd1⟩ := ihk (k + 1 + d) (by omega)
        obtain ⟨hnz2, hd2⟩ := ihd (by omega)
        have hX_nz : (X ^ (2 ^ (k + 1)) : F2Poly) ≠ 0 := pow_ne_zero _ X_ne_zero
        have hmul_nz : X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) (k + 1 + d) ≠ 0 :=
          mul_ne_zero hX_nz hnz2
        have hmul_deg :
            (X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) (k + 1 + d)).natDegree =
              (d + 1) * 2 ^ (k + 1) := by
          rw [natDegree_mul hX_nz hnz2, natDegree_X_pow, hd2,
            show k + 1 + d - (k + 1) = d by omega]
          ring
        have hlt_deg :
            (carlitzMooreCoeff k (k + 1 + d)).degree <
              (X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) (k + 1 + d)).degree := by
          rw [degree_eq_natDegree hnz1, degree_eq_natDegree hmul_nz, hd1, hmul_deg,
            show k + 1 + d - k = d + 1 by omega]
          apply WithBot.coe_lt_coe.mpr
          have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
          rw [pow_succ']
          nlinarith
        have hsum_deg :
            (carlitzMooreCoeff k (k + 1 + d) +
              X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) (k + 1 + d)).natDegree =
              (d + 1) * 2 ^ (k + 1) := by
          rw [add_comm, natDegree_add_eq_left_of_degree_lt hlt_deg, hmul_deg]
        refine ⟨?_, ?_⟩
        · intro hz
          rw [hz, natDegree_zero] at hsum_deg
          have h2pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
          nlinarith
        · rw [hsum_deg, show k + 1 + (d + 1) - (k + 1) = d + 1 by omega]
  have hfrob : ∀ k i : ℕ,
      (carlitzMooreCoeff k i) ^ 2 + carlitzMooreCoeff k i =
        (X ^ (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i := by
    intro k
    induction k with
    | zero =>
      intro i
      induction i with
      | zero =>
        simp [carlitzMooreCoeff]
      | succ i ihi =>
        have hstep : carlitzMooreCoeff 1 (i + 1) =
            carlitzMooreCoeff 0 i + X ^ 2 * carlitzMooreCoeff 1 i := rfl
        have hrhs : (X ^ (2 ^ 1) + X) * carlitzMooreCoeff 1 (i + 1) =
            (X ^ 2 + X) * X ^ i + X ^ 2 * ((X ^ (2 ^ 1) + X) * carlitzMooreCoeff 1 i) := by
          rw [hstep, show 2 ^ 1 = 2 by norm_num, h0 i]; ring
        rw [hrhs, ← ihi, h0 (i + 1), h0 i]
        have h1 : (X : F2Poly) ^ (i + 1) = X ^ i * X := by ring
        rw [h1]
        have hc : (X ^ 2 + X : F2Poly) * X ^ i + X ^ 2 * ((X ^ i) ^ 2 + X ^ i) =
            ((X ^ i * X) ^ 2 + X ^ i * X) + (X ^ 2 * X ^ i + X ^ 2 * X ^ i) := by ring
        rw [hc, poly_add_self, add_zero]
    | succ k ihk =>
      intro i
      induction i with
      | zero =>
        simp [carlitzMooreCoeff]
      | succ i ihi =>
        have hstep1 : carlitzMooreCoeff (k + 1) (i + 1) =
            carlitzMooreCoeff k i + X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i := rfl
        have hstep2 : carlitzMooreCoeff (k + 2) (i + 1) =
            carlitzMooreCoeff (k + 1) i + X ^ (2 ^ (k + 2)) * carlitzMooreCoeff (k + 2) i := rfl
        have hrhs : (X ^ (2 ^ (k + 2)) + X) * carlitzMooreCoeff (k + 2) (i + 1) =
            (X ^ (2 ^ (k + 2)) + X) * carlitzMooreCoeff (k + 1) i +
            X ^ (2 ^ (k + 2)) *
              ((X ^ (2 ^ (k + 2)) + X) * carlitzMooreCoeff (k + 2) i) := by
          rw [hstep2]; ring
        rw [hrhs, ← ihi, hstep1, poly_add_sq, mul_pow]
        have hpow_sq : (X ^ (2 ^ (k + 1)) : F2Poly) ^ 2 = X ^ (2 ^ (k + 2)) := by
          rw [← pow_mul, show 2 ^ (k + 1) * 2 = 2 ^ (k + 2) by rw [← pow_succ]]
        rw [hpow_sq]
        have hlhs : ((carlitzMooreCoeff k i) ^ 2 +
            X ^ (2 ^ (k + 2)) * (carlitzMooreCoeff (k + 1) i) ^ 2) +
            (carlitzMooreCoeff k i + X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i) =
            ((carlitzMooreCoeff k i) ^ 2 + carlitzMooreCoeff k i) +
            X ^ (2 ^ (k + 2)) * (carlitzMooreCoeff (k + 1) i) ^ 2 +
            X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i := by ring
        rw [hlhs, ihk i]
        have hcancel : (X ^ (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i +
            X ^ (2 ^ (k + 2)) * (carlitzMooreCoeff (k + 1) i) ^ 2 +
            X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i =
            X * carlitzMooreCoeff (k + 1) i +
            X ^ (2 ^ (k + 2)) * (carlitzMooreCoeff (k + 1) i) ^ 2 +
            (X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i +
              X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i) := by ring
        have hcancel2 : (X ^ (2 ^ (k + 2)) + X) * carlitzMooreCoeff (k + 1) i +
            X ^ (2 ^ (k + 2)) * ((carlitzMooreCoeff (k + 1) i) ^ 2 +
              carlitzMooreCoeff (k + 1) i) =
            X * carlitzMooreCoeff (k + 1) i +
            X ^ (2 ^ (k + 2)) * (carlitzMooreCoeff (k + 1) i) ^ 2 +
            (X ^ (2 ^ (k + 2)) * carlitzMooreCoeff (k + 1) i +
              X ^ (2 ^ (k + 2)) * carlitzMooreCoeff (k + 1) i) := by ring
        rw [hcancel, hcancel2, poly_add_self, poly_add_self]
  exact ⟨h0, fun k i h => hlt i k h, hdiag, hdeg, hfrob⟩

/-- **Lemma 4.1(ii) (`lem:carlitz-moore`):**
For all `Z, W ∈ 𝔽₂[T]`, `(T^4 + T) Z^2 = W^2 ⟹ Z = 0 ∧ W = 0`. -/
theorem lemma_4_1_ii_X4_add_X_no_sq (Z W : F2Poly)
    (h : (X ^ 4 + X) * Z ^ 2 = W ^ 2) : Z = 0 ∧ W = 0 := by
  have hcart : (X ^ 2 * Z) ^ 2 + X * Z ^ 2 = W ^ 2 + X * (0 : F2Poly) ^ 2 := by
    calc (X ^ 2 * Z) ^ 2 + X * Z ^ 2 = (X ^ 4 + X) * Z ^ 2 := by ring
      _ = W ^ 2 := h
      _ = W ^ 2 + X * (0 : F2Poly) ^ 2 := by simp
  obtain ⟨hW, hZ⟩ := polyEvenOdd_unique hcart
  rw [hZ, mul_zero] at hW
  exact ⟨hZ, hW.symm⟩

private theorem mul_two_pow_sub_le (s k : ℕ) (hs : 1 ≤ s) (hks : k ≤ s) :
    (s - k) * 2 ^ k ≤ 2 ^ (s - 1) := by
  by_cases hkeq : k = s
  · subst hkeq; simp
  · let t := s - k
    have ht1 : 1 ≤ t := by dsimp only [t]; omega
    have htle : ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ (n - 1) := by
      intro n hn
      rcases Nat.exists_eq_add_of_le hn with ⟨r, rfl⟩
      induction r with
      | zero => norm_num
      | succ r ihr =>
        have hr1 : 1 ≤ 1 + r := by omega
        have hbase := ihr hr1
        calc 1 + (r + 1) ≤ (1 + r) + (1 + r) := by omega
          _ = 2 * (1 + r) := by ring
          _ ≤ 2 * 2 ^ (1 + r - 1) := Nat.mul_le_mul_left 2 hbase
          _ = 2 ^ (1 + (r + 1) - 1) := by
              rw [show 1 + r - 1 = r by omega, show 1 + (r + 1) - 1 = r + 1 by omega, pow_succ']
    calc t * 2 ^ k
        ≤ 2 ^ (t - 1) * 2 ^ k := Nat.mul_le_mul_right _ (htle t ht1)
      _ = 2 ^ (t - 1 + k) := (pow_add 2 (t - 1) k).symm
      _ = 2 ^ (s - 1) := by congr 1; dsimp only [t]; omega

private theorem X_pow_two_pow_add_X_ne_zero (r : ℕ) (hr : 1 ≤ r) :
    (X ^ (2 ^ r) + X : F2Poly) ≠ 0 := by
  intro hz
  have hc := congrArg (fun p : F2Poly => p.coeff (2 ^ r)) hz
  simp [coeff_X_pow, coeff_X, show r ≠ 0 by omega] at hc

open Classical in
/-- The `𝔽₂`-submodule avatar of `𝒦_{0, s}` inside `𝔽₂[T] × 𝔽₂[T] × 𝔽₂[T]`
for `Module.finrank F2`. -/
noncomputable def innerDegenerateSubmodule (m s : ℕ) (M u d : F2Poly)
    (hm : 1 ≤ m) (hM : IsSemiprimeOrInertModulus m M)
    (hd_mem : d ∈ polySpace m) (hd0 : d ≠ 0) :
    Submodule F2 (F2Poly × F2Poly × F2Poly) where
  carrier := {t | t ∈ innerDegenerateKernel m s M u d}
  zero_mem' := by
    obtain ⟨h0H, hp0, _, _, _⟩ := diffSubspace_partner_props hm hM hd_mem hd0 (u := u)
    have h0H'' : (0 : F2Poly) ∈ trimmedDiffSubspace m s M u d := by
      simp only [trimmedDiffSubspace, Finset.mem_filter]
      exact ⟨h0H, zero_mem_polySpace _, by rw [hp0]; exact zero_mem_polySpace _⟩
    change (0 : F2Poly × F2Poly × F2Poly) ∈ innerDegenerateKernel m s M u d
    simp only [innerDegenerateKernel, outerShiftKernel,
      Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨h0H'', h0H'', h0H''⟩, by simp⟩, by simp [outerShiftQ]⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨_, _, _, _, hp_add⟩ := diffSubspace_partner_props hm hM hd_mem hd0 (u := u)
    have haddH'' : ∀ x ∈ trimmedDiffSubspace m s M u d, ∀ y ∈ trimmedDiffSubspace m s M u d,
        x + y ∈ trimmedDiffSubspace m s M u d := by
      intro x hx y hy
      simp only [trimmedDiffSubspace, Finset.mem_filter] at hx hy ⊢
      refine ⟨(hp_add _ hx.1 _ hy.1).1, add_mem_polySpace hx.2.1 hy.2.1, ?_⟩
      rw [(hp_add _ hx.1 _ hy.1).2]
      exact add_mem_polySpace hx.2.2 hy.2.2
    change a ∈ innerDegenerateKernel m s M u d at ha
    change b ∈ innerDegenerateKernel m s M u d at hb
    change a + b ∈ innerDegenerateKernel m s M u d
    simp only [innerDegenerateKernel, outerShiftKernel,
      Finset.mem_filter, Finset.mem_product] at ha hb ⊢
    dsimp only [outerShiftQ] at ha hb ⊢
    refine ⟨⟨⟨haddH'' _ ha.1.1.1 _ hb.1.1.1,
      haddH'' _ ha.1.1.2.1 _ hb.1.1.2.1,
      haddH'' _ ha.1.1.2.2 _ hb.1.1.2.2⟩, ?_⟩, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add]
      calc (a.1 + b.1) + X ^ 2 * (a.2.1 + b.2.1) + X ^ 4 * (a.2.2 + b.2.2)
          = (a.1 + X ^ 2 * a.2.1 + X ^ 4 * a.2.2) +
            (b.1 + X ^ 2 * b.2.1 + X ^ 4 * b.2.2) := by ring
        _ = 0 := by rw [ha.1.2, hb.1.2, add_zero]
    · simp only [Prod.snd_add]
      calc (X ^ 2 + X) * (a.2.1 + b.2.1) + (X ^ 4 + X ^ 2) * (a.2.2 + b.2.2)
          = ((X ^ 2 + X) * a.2.1 + (X ^ 4 + X ^ 2) * a.2.2) +
            ((X ^ 2 + X) * b.2.1 + (X ^ 4 + X ^ 2) * b.2.2) := by ring
        _ = 0 := by rw [ha.2, hb.2, add_zero]
  smul_mem' := by
    intro c a ha
    rcases f2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]
      obtain ⟨h0H, hp0, _, _, _⟩ := diffSubspace_partner_props hm hM hd_mem hd0 (u := u)
      have h0H'' : (0 : F2Poly) ∈ trimmedDiffSubspace m s M u d := by
        simp only [trimmedDiffSubspace, Finset.mem_filter]
        exact ⟨h0H, zero_mem_polySpace _, by rw [hp0]; exact zero_mem_polySpace _⟩
      change (0 : F2Poly × F2Poly × F2Poly) ∈ innerDegenerateKernel m s M u d
      simp only [innerDegenerateKernel, outerShiftKernel,
        Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨h0H'', h0H'', h0H''⟩, by simp⟩, by simp [outerShiftQ]⟩
    · simpa using ha

open Classical in
/-- **Lemma 4.1(iii) (`lem:carlitz-moore`):**
For `s ≥ 1`, `m ≥ D_s + 4 = 2^{s - 1} + 10`, `M` a balanced semiprime or inert prime modulus,
and `(u, δ) ∈ (𝒫_{< m} \ {0})^2` with `u ≠ δ`:
1. The `2s`-shift map `Ψ_{2s}(h_0, ..., h_{2s - 1}) = ∑_{j = 0}^{2s - 1} T^j h_j` on
   `π_h(𝒦_{0, s})^{2s}` is injective (`ker Ψ_{2s} = {0}`);
2. `|𝒦_{0, s}| ≤ 2 ^ (m / (2 * s) + 1)` and `dim_{𝔽₂} 𝒦_{0, s} ≤ ⌊m / (2s)⌋ + 1`. -/
theorem lemma_4_1_iii_inner_kernel_collapse {m s : ℕ} {M u d : F2Poly}
    (hs : 1 ≤ s) (hm : trimParamD s + 4 ≤ m)
    (hM : IsSemiprimeOrInertModulus m M)
    (hu_mem : u ∈ polySpace m) (hd_mem : d ∈ polySpace m)
    (hu0 : u ≠ 0) (hd0 : d ≠ 0) (hud0 : u + d ≠ 0) :
    let K0 := innerDegenerateKernel m s M u d
    let PiH := K0.image (fun t => t.2.2)
    (∀ h : Fin (2 * s) → F2Poly, (∀ j, h j ∈ PiH) →
      ∑ j : Fin (2 * s), X ^ (j : ℕ) * h j = 0 → ∀ j, h j = 0) ∧
    K0.card ≤ 2 ^ (m / (2 * s) + 1) ∧
    Module.finrank F2 (innerDegenerateSubmodule m s M u d (by omega) hM hd_mem hd0) ≤
      m / (2 * s) + 1 := by
  intro K0 PiH
  let D := trimParamD s
  have h2s_pos : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have hD_def : D = 2 ^ (s - 1) + 6 := rfl
  have hD_def' : trimParamD s = 2 ^ (s - 1) + 6 := rfl
  have hm11 : 11 ≤ m := by omega
  obtain ⟨hM_sh, hM_min, hM_red, _⟩ := semiprimeOrInert_properties (by omega) hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  obtain ⟨_, _, hp_spec, _, _⟩ := diffSubspace_partner_props (by omega) hM hd_mem hd0 (u := u)
  have hsub_space : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → polySpace k₁ ⊆ polySpace k₂ := by
    intro k₁ k₂ hle f hf
    rw [mem_polySpace_iff] at hf ⊢
    exact lt_of_lt_of_le hf (WithBot.coe_le_coe.mpr hle)
  have hX2X_nz : (X ^ 2 + X : F2Poly) ≠ 0 := X_pow_two_pow_add_X_ne_zero 1 (le_refl 1)
  have hX4X_nz : (X ^ 4 + X : F2Poly) ≠ 0 := by
    simpa using X_pow_two_pow_add_X_ne_zero 2 (by decide)
  have hX4X_mem : (X ^ 4 + X : F2Poly) ∈ polySpace m := by
    have h1_mem : (1 : F2Poly) ∈ polySpace 1 := by
      rw [mem_polySpace_iff, degree_one]; exact Nat.cast_lt.mpr (by decide)
    refine add_mem_polySpace ?_ ?_
    · simpa only [mul_one] using
        hsub_space (by omega : 4 + 1 ≤ m) (mul_X_pow_mem_polySpace (a := 4) h1_mem)
    · simpa only [pow_one, mul_one] using
        hsub_space (by omega : 1 + 1 ≤ m) (mul_X_pow_mem_polySpace (a := 1) h1_mem)
  have hcop_d : IsCoprime d M :=
    isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hd_mem hd0
  have hcop_u : IsCoprime u M :=
    isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hu_mem hu0
  have hcop_ud : IsCoprime (u + d) M :=
    isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min (add_mem_polySpace hu_mem hd_mem) hud0
  have hcop_X4X : IsCoprime (X ^ 4 + X) M :=
    isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hX4X_mem hX4X_nz
  have hcop_uvX : IsCoprime ((X ^ 4 + X) * u * (u + d)) M :=
    (hcop_X4X.mul_left hcop_u).mul_left hcop_ud
  -- Structure of `t ∈ K0`: `g = (X^2 + X) h`, `f = X^3 h`, `h ∈ polySpace (m - 3 - D)`,
  -- and Equation (4.10) `M ∣ δ y_h^2 + (X^4 + X) u (u + δ) h`:
  have hK0_struct : ∀ t ∈ K0,
      t.2.1 = (X ^ 2 + X) * t.2.2 ∧
      t.1 = X ^ 3 * t.2.2 ∧
      t.2.2 ∈ polySpace (m - 3 - D) := by
    rintro ⟨f, g, h⟩ ht
    simp only [K0, innerDegenerateKernel, outerShiftKernel, trimmedDiffSubspace,
      Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨⟨⟨_, hfD, _⟩, _, _⟩, hfgh⟩, hQ0⟩ := ht
    dsimp only [outerShiftQ] at hQ0
    have hgh : (X ^ 2 + X) * (g + (X ^ 2 + X) * h) = 0 := by
      have hc : (X ^ 2 + X) * (g + (X ^ 2 + X) * h) =
          (X ^ 2 + X) * g + (X ^ 4 + X ^ 2) * h + (X ^ 3 + X ^ 3) * h := by ring
      rw [hc, poly_add_self, zero_mul, add_zero, hQ0]
    have hg_eq : g = (X ^ 2 + X) * h :=
      (poly_add_eq_zero_iff _ _).mp ((mul_eq_zero.mp hgh).resolve_left hX2X_nz)
    have hf_eq : f = X ^ 3 * h := by
      have h1 : f = X ^ 2 * g + X ^ 4 * h := by
        calc f = (f + X ^ 2 * g + X ^ 4 * h) + (X ^ 2 * g + X ^ 4 * h) := by
              have hc : (f + X ^ 2 * g + X ^ 4 * h) + (X ^ 2 * g + X ^ 4 * h) =
                  f + (X ^ 2 * g + X ^ 2 * g) + (X ^ 4 * h + X ^ 4 * h) := by ring
              rw [hc, poly_add_self, poly_add_self]; simp
          _ = X ^ 2 * g + X ^ 4 * h := by rw [hfgh, zero_add]
      rw [h1, hg_eq]
      have hc : X ^ 2 * ((X ^ 2 + X) * h) + X ^ 4 * h =
          X ^ 3 * h + (X ^ 4 * h + X ^ 4 * h) := by ring
      rw [hc, poly_add_self, add_zero]
    have hh_deg : h ∈ polySpace (m - 3 - D) := by
      rw [mem_polySpace_iff]
      by_cases hhz : h = 0
      · rw [hhz, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [hf_eq] at hfD
        have hX3 : (X ^ 3 : F2Poly) ≠ 0 := pow_ne_zero 3 X_ne_zero
        have hlt := natDegree_lt_of_mem_polySpace_ne_zero hfD (mul_ne_zero hX3 hhz)
        rw [natDegree_mul hX3 hhz, natDegree_X_pow] at hlt
        rw [degree_eq_natDegree hhz]
        exact Nat.cast_lt.mpr (by omega)
    exact ⟨hg_eq, hf_eq, hh_deg⟩
  let yPartner : F2Poly → F2Poly := fun h =>
    diffPartner m M u d ((X ^ 2 + X) * h) + (X ^ 2 + X) * diffPartner m M u d h
  have hy_props : ∀ h ∈ PiH,
      h ∈ polySpace (m - 3 - D) ∧
      diffPartner m M u d h ∈ polySpace (m - D) ∧
      yPartner h ∈ polySpace (m + 2 - D) ∧
      M ∣ d * (diffPartner m M u d h) ^ 2 + u * (h ^ 2 + (u + d) * h) ∧
      M ∣ d * (yPartner h) ^ 2 + (X ^ 4 + X) * u * (u + d) * h := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨⟨f, g, h'⟩, ht, rfl⟩
    obtain ⟨hg_eq, _, hh_deg⟩ := hK0_struct (f, g, h') ht
    dsimp only at hg_eq hh_deg ⊢
    simp only [K0, innerDegenerateKernel, outerShiftKernel, trimmedDiffSubspace,
      Finset.mem_filter, Finset.mem_product] at ht
    obtain ⟨⟨⟨_, ⟨hgH, _, hzgD⟩, ⟨hhH, _, hzhD⟩⟩, _⟩, _⟩ := ht
    rw [hg_eq] at hgH hzgD
    have hy_mem : yPartner h' ∈ polySpace (m + 2 - D) := by
      dsimp only [yPartner]
      have h1 : diffPartner m M u d ((X ^ 2 + X) * h') ∈ polySpace (m + 2 - D) :=
        hsub_space (by omega) hzgD
      have h2 : (X ^ 2 + X) * diffPartner m M u d h' =
          X ^ 2 * diffPartner m M u d h' + X ^ 1 * diffPartner m M u d h' := by ring
      rw [h2]
      exact add_mem_polySpace h1
        (add_mem_polySpace
          (hsub_space (by omega) (mul_X_pow_mem_polySpace hzhD))
          (hsub_space (by omega) (mul_X_pow_mem_polySpace hzhD)))
    have hd_g := (hp_spec ((X ^ 2 + X) * h') hgH).2
    have hd_h := (hp_spec h' hhH).2
    have hy_dvd : M ∣ d * (yPartner h') ^ 2 + (X ^ 4 + X) * u * (u + d) * h' := by
      have hs := dvd_add hd_g (dvd_mul_of_dvd_left hd_h ((X ^ 2 + X) ^ 2))
      dsimp only [yPartner]
      rw [poly_add_sq, mul_pow]
      have halg : (d * (diffPartner m M u d ((X ^ 2 + X) * h')) ^ 2 +
          u * (((X ^ 2 + X) * h') ^ 2 + (u + d) * ((X ^ 2 + X) * h'))) +
          (d * (diffPartner m M u d h') ^ 2 + u * (h' ^ 2 + (u + d) * h')) *
            (X ^ 2 + X) ^ 2 =
          d * ((diffPartner m M u d ((X ^ 2 + X) * h')) ^ 2 +
            (X ^ 2 + X) ^ 2 * (diffPartner m M u d h') ^ 2) +
          u * (u + d) * ((X ^ 2 + X) ^ 2 + (X ^ 2 + X)) * h' +
          (u * (X ^ 2 + X) ^ 2 * h' ^ 2 + u * (X ^ 2 + X) ^ 2 * h' ^ 2) := by ring
      rw [halg, poly_add_self, add_zero] at hs
      have hX4X_eq : (X ^ 2 + X : F2Poly) ^ 2 + (X ^ 2 + X) = X ^ 4 + X := by
        rw [poly_add_sq]
        have hc : ((X ^ 2) ^ 2 + X ^ 2 : F2Poly) + (X ^ 2 + X) =
            (X ^ 4 + X) + (X ^ 2 + X ^ 2) := by ring
        rw [hc, poly_add_self, add_zero]
      rw [hX4X_eq] at hs
      have hrw : u * (u + d) * (X ^ 4 + X) * h' = (X ^ 4 + X) * u * (u + d) * h' := by ring
      rwa [hrw] at hs
    exact ⟨hh_deg, hzhD, hy_mem, hd_h, hy_dvd⟩
  -- Helper: `F ∈ polySpace B → F^2 ∈ polySpace (2 * B)` and `X * F^2 ∈ polySpace (2 * B)`:
  have hsq_mem_2 : ∀ {B : ℕ} {F : F2Poly}, 1 ≤ B → F ∈ polySpace B →
      F ^ 2 ∈ polySpace (2 * B) ∧ X * F ^ 2 ∈ polySpace (2 * B) := by
    intro B F _ hFB
    by_cases hFz : F = 0
    · subst hFz
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mem_polySpace, and_self]
    · have hlt := natDegree_lt_of_mem_polySpace_ne_zero hFB hFz
      have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hFz
      refine ⟨?_, ?_⟩
      · rw [mem_polySpace_iff, degree_eq_natDegree hF2, sq, natDegree_mul hFz hFz]
        exact Nat.cast_lt.mpr (by omega)
      · rw [mem_polySpace_iff, degree_eq_natDegree (mul_ne_zero X_ne_zero hF2),
          natDegree_mul X_ne_zero hF2, natDegree_X, sq, natDegree_mul hFz hFz]
        exact Nat.cast_lt.mpr (by omega)
  -- Helper: `A ∈ polySpace a → B ∈ polySpace b → A * B ∈ polySpace (a + b)`:
  have hmul_mem : ∀ {a b : ℕ} {A B : F2Poly},
      A ∈ polySpace a → B ∈ polySpace b → A * B ∈ polySpace (a + b) := by
    intro a b A B hA hB
    rw [mem_polySpace_iff]
    by_cases hAz : A = 0
    · rw [hAz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · by_cases hBz : B = 0
      · rw [hBz, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
      · have hdA := natDegree_lt_of_mem_polySpace_ne_zero hA hAz
        have hdB := natDegree_lt_of_mem_polySpace_ne_zero hB hBz
        rw [degree_eq_natDegree (mul_ne_zero hAz hBz), natDegree_mul hAz hBz]
        exact Nat.cast_lt.mpr (by omega)
  -- Core Carlitz–Moore induction: `∑_{i < s} X^i y_{e_i} = 0 ⟹ ∀ i < s, e_i = 0`:
  obtain ⟨hCM0, _, hCM_diag, hCM_deg, hCM_frob⟩ := lemma_4_1_i_carlitz_moore_poly
  have hcm_collapse : ∀ e : ℕ → F2Poly, (∀ i < s, e i ∈ PiH) →
      ∑ i ∈ Finset.range s, X ^ i * yPartner (e i) = 0 →
      ∀ i < s, e i = 0 := by
    intro e he hsum0
    -- Step A: `Q(k) ⟹ P(k)` for any `k ≤ s`:
    have hQ_to_P : ∀ k ≤ s,
        ∑ i ∈ Finset.Ico k s, carlitzMooreCoeff k i * yPartner (e i) = 0 →
        ∑ i ∈ Finset.Ico k s, (carlitzMooreCoeff k i) ^ 2 * e i = 0 := by
      intro k _ hQk
      have hsq0 : ∑ i ∈ Finset.Ico k s, (carlitzMooreCoeff k i) ^ 2 * (yPartner (e i)) ^ 2 = 0 := by
        have h1 := congrArg (fun p : F2Poly => p ^ 2) hQk
        rw [finset_sum_sq, zero_pow (by decide : 2 ≠ 0)] at h1
        simpa only [mul_pow] using h1
      have hdvd_sum : M ∣ (X ^ 4 + X) * u * (u + d) *
          ∑ i ∈ Finset.Ico k s, (carlitzMooreCoeff k i) ^ 2 * e i := by
        have hterm : ∀ i ∈ Finset.Ico k s,
            M ∣ (carlitzMooreCoeff k i) ^ 2 * (d * (yPartner (e i)) ^ 2) +
              (X ^ 4 + X) * u * (u + d) * ((carlitzMooreCoeff k i) ^ 2 * e i) := by
          intro i hi
          have his : i < s := (Finset.mem_Ico.mp hi).2
          have hd_i := (hy_props (e i) (he i his)).2.2.2.2
          have hm1 := dvd_mul_of_dvd_left hd_i ((carlitzMooreCoeff k i) ^ 2)
          have hrw : (d * (yPartner (e i)) ^ 2 + (X ^ 4 + X) * u * (u + d) * e i) *
              (carlitzMooreCoeff k i) ^ 2 =
              (carlitzMooreCoeff k i) ^ 2 * (d * (yPartner (e i)) ^ 2) +
              (X ^ 4 + X) * u * (u + d) * ((carlitzMooreCoeff k i) ^ 2 * e i) := by ring
          rwa [hrw] at hm1
        have hfin_dvd : ∀ (S : Finset ℕ), (∀ i ∈ S,
            M ∣ (carlitzMooreCoeff k i) ^ 2 * (d * (yPartner (e i)) ^ 2) +
              (X ^ 4 + X) * u * (u + d) * ((carlitzMooreCoeff k i) ^ 2 * e i)) →
            M ∣ d * (∑ i ∈ S, (carlitzMooreCoeff k i) ^ 2 * (yPartner (e i)) ^ 2) +
              (X ^ 4 + X) * u * (u + d) * (∑ i ∈ S, (carlitzMooreCoeff k i) ^ 2 * e i) := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S' hna ih =>
            rw [Finset.sum_insert hna, Finset.sum_insert hna]
            have hs1 := dvd_add (hS a (Finset.mem_insert_self a S'))
              (ih fun i hi => hS i (Finset.mem_insert_of_mem hi))
            have hc : ((carlitzMooreCoeff k a) ^ 2 * (d * (yPartner (e a)) ^ 2) +
                (X ^ 4 + X) * u * (u + d) * ((carlitzMooreCoeff k a) ^ 2 * e a)) +
                (d * ∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 * (yPartner (e i)) ^ 2 +
                (X ^ 4 + X) * u * (u + d) * ∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 * e i) =
                d * ((carlitzMooreCoeff k a) ^ 2 * (yPartner (e a)) ^ 2 +
                  ∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 * (yPartner (e i)) ^ 2) +
                (X ^ 4 + X) * u * (u + d) *
                  ((carlitzMooreCoeff k a) ^ 2 * e a +
                    ∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 * e i) := by ring
            rwa [← hc]
        have hall := hfin_dvd (Finset.Ico k s) hterm
        rwa [hsq0, mul_zero, zero_add] at hall
      have hdvd_e : M ∣ ∑ i ∈ Finset.Ico k s, (carlitzMooreCoeff k i) ^ 2 * e i :=
        hcop_uvX.symm.dvd_of_dvd_mul_left hdvd_sum
      have hmem_e : ∑ i ∈ Finset.Ico k s, (carlitzMooreCoeff k i) ^ 2 * e i ∈
          polySpace (2 * m) := by
        refine sum_mem_polySpace _ _ _ fun i hi => ?_
        obtain ⟨hki, his⟩ := Finset.mem_Ico.mp hi
        have he_mem := (hy_props (e i) (he i his)).1
        obtain ⟨hA_nz, hA_deg⟩ := hCM_deg k i hki
        have hdeg_le : (i - k) * 2 ^ k ≤ 2 ^ (s - 1) := by
          have h1 : (i - k) * 2 ^ k ≤ (s - k) * 2 ^ k :=
            Nat.mul_le_mul_right _ (by omega)
          exact le_trans h1 (mul_two_pow_sub_le s k hs (by omega))
        have h2s_eq : 2 * 2 ^ (s - 1) = 2 ^ s := by
          rcases Nat.exists_eq_add_of_le hs with ⟨r, rfl⟩
          rw [show 1 + r - 1 = r by omega, show 1 + r = r + 1 by omega, pow_succ']
        have hA2_mem : (carlitzMooreCoeff k i) ^ 2 ∈ polySpace (2 ^ s + 1) := by
          rw [mem_polySpace_iff, degree_eq_natDegree (pow_ne_zero 2 hA_nz),
            sq, natDegree_mul hA_nz hA_nz, hA_deg]
          exact Nat.cast_lt.mpr (by omega)
        exact hsub_space (by omega : (2 ^ s + 1) + (m - 3 - D) ≤ 2 * m)
          (hmul_mem hA2_mem he_mem)
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd_e hne
      have hlt := natDegree_lt_of_mem_polySpace_ne_zero hmem_e hne
      omega
    -- Step B: Prove `Q(k)` and `P(k)` for all `k ≤ s` by induction on `k`:
    have hQP_all : ∀ k ≤ s,
        ∑ i ∈ Finset.Ico k s, carlitzMooreCoeff k i * yPartner (e i) = 0 ∧
        ∑ i ∈ Finset.Ico k s, (carlitzMooreCoeff k i) ^ 2 * e i = 0 := by
      intro k hks
      induction k with
      | zero =>
        have hQ0 : ∑ i ∈ Finset.Ico 0 s, carlitzMooreCoeff 0 i * yPartner (e i) = 0 := by
          rw [Nat.Ico_zero_eq_range]
          simpa only [hCM0] using hsum0
        exact ⟨hQ0, hQ_to_P 0 hks hQ0⟩
      | succ k ih =>
        obtain ⟨_, hPk⟩ := ih (by omega)
        have hQk1 : ∑ i ∈ Finset.Ico (k + 1) s,
            carlitzMooreCoeff (k + 1) i * yPartner (e i) = 0 := by
          by_cases hk1s : k + 1 = s
          · rw [hk1s]; simp
          · have hk_lt : k < s := by omega
            have hsplit_Ico : Finset.Ico k s = insert k (Finset.Ico (k + 1) s) := by
              ext x
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            have hnot_in : k ∉ Finset.Ico (k + 1) s := by simp
            rw [hsplit_Ico, Finset.sum_insert hnot_in, hCM_diag k, one_pow, one_mul] at hPk
            have hek_eq : e k = ∑ i ∈ Finset.Ico (k + 1) s,
                (carlitzMooreCoeff k i) ^ 2 * e i :=
              (poly_add_eq_zero_iff _ _).mp hPk
            let S' := Finset.Ico (k + 1) s
            let Z := diffPartner m M u d (e k) +
              ∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 * diffPartner m M u d (e i)
            let Ysum := ∑ i ∈ S', carlitzMooreCoeff (k + 1) i * yPartner (e i)
            let W := (X ^ (2 ^ (k + 1)) + X) * Ysum
            -- Prove `M ∣ δ Z^2 + u (u + δ) (X^(2^(k+1)) + X)^2 ∑_{i ∈ S'} A_{k+1, i}^2 e_i`:
            have hd_ek := (hy_props (e k) (he k hk_lt)).2.2.2.1
            have hd_Z : M ∣ d * Z ^ 2 +
                u * (u + d) * (X ^ (2 ^ (k + 1)) + X) ^ 2 *
                  ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i := by
              have hfin : ∀ (T : Finset ℕ), T ⊆ S' →
                  M ∣ d * (∑ i ∈ T, (carlitzMooreCoeff k i) ^ 2 *
                      diffPartner m M u d (e i)) ^ 2 +
                    u * ((∑ i ∈ T, (carlitzMooreCoeff k i) ^ 2 * e i) ^ 2 +
                      (u + d) * ∑ i ∈ T, ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i) := by
                intro T hTS
                induction T using Finset.induction_on with
                | empty => simp
                | insert a T' hna ihT =>
                  have haS : a ∈ S' := hTS (Finset.mem_insert_self a T')
                  have has : a < s := (Finset.mem_Ico.mp haS).2
                  have hda := dvd_mul_of_dvd_left
                    (hy_props (e a) (he a has)).2.2.2.1 (((carlitzMooreCoeff k a) ^ 2) ^ 2)
                  have ihT' := ihT (Finset.Subset.trans (Finset.subset_insert a T') hTS)
                  rw [Finset.sum_insert hna, Finset.sum_insert hna, Finset.sum_insert hna]
                  have hs1 := dvd_add hda ihT'
                  have hc : (d * (diffPartner m M u d (e a)) ^ 2 +
                      u * ((e a) ^ 2 + (u + d) * e a)) * ((carlitzMooreCoeff k a) ^ 2) ^ 2 +
                      (d * (∑ i ∈ T', (carlitzMooreCoeff k i) ^ 2 *
                        diffPartner m M u d (e i)) ^ 2 +
                      u * ((∑ i ∈ T', (carlitzMooreCoeff k i) ^ 2 * e i) ^ 2 +
                        (u + d) * ∑ i ∈ T', ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i)) =
                      d * ((carlitzMooreCoeff k a) ^ 2 * diffPartner m M u d (e a) +
                        ∑ i ∈ T', (carlitzMooreCoeff k i) ^ 2 * diffPartner m M u d (e i)) ^ 2 +
                      u * (((carlitzMooreCoeff k a) ^ 2 * e a +
                        ∑ i ∈ T', (carlitzMooreCoeff k i) ^ 2 * e i) ^ 2 +
                        (u + d) * (((carlitzMooreCoeff k a) ^ 2) ^ 2 * e a +
                          ∑ i ∈ T', ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i)) := by
                    rw [poly_add_sq ((carlitzMooreCoeff k a) ^ 2 * diffPartner m M u d (e a)),
                      poly_add_sq ((carlitzMooreCoeff k a) ^ 2 * e a), mul_pow, mul_pow]
                    ring
                  rwa [← hc]
              have hsumZ := dvd_add hd_ek (hfin S' (Finset.Subset.refl _))
              dsimp only [Z]
              rw [poly_add_sq]
              conv at hsumZ => arg 2; arg 1; arg 2; rw [hek_eq]
              have hdiff_frob :
                  ∑ i ∈ S', ((carlitzMooreCoeff k i) ^ 2 * e i +
                    ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i) =
                  (X ^ (2 ^ (k + 1)) + X) ^ 2 *
                    ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hf1 := congrArg (fun p : F2Poly => p ^ 2) (hCM_frob k i)
                rw [poly_add_sq, mul_pow] at hf1
                calc (carlitzMooreCoeff k i) ^ 2 * e i +
                      ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i
                    = (((carlitzMooreCoeff k i) ^ 2) ^ 2 + (carlitzMooreCoeff k i) ^ 2) * e i := by
                        ring
                  _ = (X ^ (2 ^ (k + 1)) + X) ^ 2 * ((carlitzMooreCoeff (k + 1) i) ^ 2 * e i) := by
                        rw [hf1]; ring
              let SumE := ∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 * e i
              change M ∣ (d * (diffPartner m M u d (e k)) ^ 2 +
                  u * (SumE ^ 2 + (u + d) * SumE)) +
                  (d * (∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 *
                      diffPartner m M u d (e i)) ^ 2 +
                  u * (SumE ^ 2 + (u + d) *
                      ∑ i ∈ S', ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i)) at hsumZ
              have hc : (d * (diffPartner m M u d (e k)) ^ 2 +
                  u * (SumE ^ 2 + (u + d) * SumE)) +
                  (d * (∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 *
                      diffPartner m M u d (e i)) ^ 2 +
                  u * (SumE ^ 2 + (u + d) *
                      ∑ i ∈ S', ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i)) =
                  d * ((diffPartner m M u d (e k)) ^ 2 +
                    (∑ i ∈ S', (carlitzMooreCoeff k i) ^ 2 *
                      diffPartner m M u d (e i)) ^ 2) +
                  u * (u + d) * (SumE + ∑ i ∈ S', ((carlitzMooreCoeff k i) ^ 2) ^ 2 * e i) +
                  (u * SumE ^ 2 + u * SumE ^ 2) := by ring
              rw [hc, poly_add_self, add_zero] at hsumZ
              dsimp only [SumE] at hsumZ
              rw [← Finset.sum_add_distrib, hdiff_frob, ← mul_assoc] at hsumZ
              exact hsumZ
            -- Also `M ∣ δ W^2 + (X^4 + X) u (u + δ) (X^(2^(k+1)) + X)^2 ∑ A_{k+1,i}^2 e_i`:
            have hd_W : M ∣ d * W ^ 2 +
                (X ^ 4 + X) * u * (u + d) * (X ^ (2 ^ (k + 1)) + X) ^ 2 *
                  ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i := by
              have hfinW : ∀ (T : Finset ℕ), T ⊆ S' →
                  M ∣ d * (∑ i ∈ T, carlitzMooreCoeff (k + 1) i * yPartner (e i)) ^ 2 +
                    (X ^ 4 + X) * u * (u + d) *
                      ∑ i ∈ T, (carlitzMooreCoeff (k + 1) i) ^ 2 * e i := by
                intro T hTS
                induction T using Finset.induction_on with
                | empty => simp
                | insert a T' hna ihT =>
                  have haS : a ∈ S' := hTS (Finset.mem_insert_self a T')
                  have has : a < s := (Finset.mem_Ico.mp haS).2
                  have hda := dvd_mul_of_dvd_left
                    (hy_props (e a) (he a has)).2.2.2.2 ((carlitzMooreCoeff (k + 1) a) ^ 2)
                  have ihT' := ihT (Finset.Subset.trans (Finset.subset_insert a T') hTS)
                  rw [Finset.sum_insert hna, Finset.sum_insert hna]
                  have hs1 := dvd_add hda ihT'
                  have hc : (d * (yPartner (e a)) ^ 2 + (X ^ 4 + X) * u * (u + d) * e a) *
                      (carlitzMooreCoeff (k + 1) a) ^ 2 +
                      (d * (∑ i ∈ T', carlitzMooreCoeff (k + 1) i * yPartner (e i)) ^ 2 +
                      (X ^ 4 + X) * u * (u + d) *
                        ∑ i ∈ T', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i) =
                      d * (carlitzMooreCoeff (k + 1) a * yPartner (e a) +
                        ∑ i ∈ T', carlitzMooreCoeff (k + 1) i * yPartner (e i)) ^ 2 +
                      (X ^ 4 + X) * u * (u + d) *
                        ((carlitzMooreCoeff (k + 1) a) ^ 2 * e a +
                          ∑ i ∈ T', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i) := by
                    rw [poly_add_sq (carlitzMooreCoeff (k + 1) a * yPartner (e a)), mul_pow]
                    ring
                  rwa [← hc]
              have hmW := dvd_mul_of_dvd_left (hfinW S' (Finset.Subset.refl _))
                ((X ^ (2 ^ (k + 1)) + X) ^ 2)
              dsimp only [W, Ysum]
              rw [mul_pow]
              have hrw : (d * Ysum ^ 2 +
                  (X ^ 4 + X) * u * (u + d) *
                    ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i) *
                  (X ^ (2 ^ (k + 1)) + X) ^ 2 =
                  d * ((X ^ (2 ^ (k + 1)) + X) ^ 2 * Ysum ^ 2) +
                  (X ^ 4 + X) * u * (u + d) * (X ^ (2 ^ (k + 1)) + X) ^ 2 *
                    ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i := by ring
              rwa [hrw] at hmW
            have hd_ZW : M ∣ (X ^ 4 + X) * Z ^ 2 + W ^ 2 := by
              have hs := dvd_add (dvd_mul_of_dvd_right hd_Z (X ^ 4 + X)) hd_W
              let Tail := u * (u + d) * (X ^ (2 ^ (k + 1)) + X) ^ 2 *
                ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i
              have hc : (X ^ 4 + X) * (d * Z ^ 2 + Tail) +
                  (d * W ^ 2 + (X ^ 4 + X) * u * (u + d) * (X ^ (2 ^ (k + 1)) + X) ^ 2 *
                    ∑ i ∈ S', (carlitzMooreCoeff (k + 1) i) ^ 2 * e i) =
                  d * ((X ^ 4 + X) * Z ^ 2 + W ^ 2) +
                  ((X ^ 4 + X) * Tail + (X ^ 4 + X) * Tail) := by
                dsimp only [Tail]; ring
              rw [hc, poly_add_self, add_zero] at hs
              exact hcop_d.symm.dvd_of_dvd_mul_left hs
            -- Degree bounds `deg Z ≤ m - 1 - D + 2^(s - 1)` and `deg W ≤ m + 1 - D + 2^(s - 1)`:
            have hZ_mem : Z ∈ polySpace (2 ^ (s - 1) + 1 + (m - D)) := by
              dsimp only [Z]
              refine add_mem_polySpace
                (hsub_space (by omega) (hy_props (e k) (he k hk_lt)).2.1) ?_
              refine sum_mem_polySpace _ _ _ fun i hi => ?_
              obtain ⟨hki1, his⟩ := Finset.mem_Ico.mp hi
              obtain ⟨hA_nz, hA_deg⟩ := hCM_deg k i (by omega)
              have h2ik : 2 * ((i - k) * 2 ^ k) ≤ 2 ^ (s - 1) := by
                have h1 : 2 * ((i - k) * 2 ^ k) = (i - k) * 2 ^ (k + 1) := by
                  rw [pow_succ']; ring
                have h2 : (i - k) * 2 ^ (k + 1) ≤ (s - (k + 1)) * 2 ^ (k + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [h1]
                exact le_trans h2 (mul_two_pow_sub_le s (k + 1) hs (by omega))
              have hA2 : (carlitzMooreCoeff k i) ^ 2 ∈ polySpace (2 ^ (s - 1) + 1) := by
                rw [mem_polySpace_iff, degree_eq_natDegree (pow_ne_zero 2 hA_nz),
                  sq, natDegree_mul hA_nz hA_nz, hA_deg]
                exact Nat.cast_lt.mpr (by omega)
              exact hmul_mem hA2 (hy_props (e i) (he i his)).2.1
            have hW_mem : W ∈ polySpace (2 ^ (s - 1) + 1 + (m + 2 - D)) := by
              dsimp only [W, Ysum]
              rw [Finset.mul_sum]
              refine sum_mem_polySpace _ _ _ fun i hi => ?_
              obtain ⟨hki1, his⟩ := Finset.mem_Ico.mp hi
              obtain ⟨hA_nz, hA_deg⟩ := hCM_deg (k + 1) i hki1
              have hdeg_sum : 2 ^ (k + 1) + (i - (k + 1)) * 2 ^ (k + 1) ≤ 2 ^ (s - 1) := by
                have h1 : 2 ^ (k + 1) + (i - (k + 1)) * 2 ^ (k + 1) =
                    (i - k) * 2 ^ (k + 1) := by
                  have hsub : 1 + (i - (k + 1)) = i - k := by omega
                  calc 2 ^ (k + 1) + (i - (k + 1)) * 2 ^ (k + 1)
                      = (1 + (i - (k + 1))) * 2 ^ (k + 1) := by ring
                    _ = (i - k) * 2 ^ (k + 1) := by rw [hsub]
                have h2 : (i - k) * 2 ^ (k + 1) ≤ (s - (k + 1)) * 2 ^ (k + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [h1]
                exact le_trans h2 (mul_two_pow_sub_le s (k + 1) hs (by omega))
              have hXA : (X ^ (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i ∈
                  polySpace (2 ^ (s - 1) + 1) := by
                have hrw : (X ^ (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i =
                    X ^ (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i +
                    X ^ 1 * carlitzMooreCoeff (k + 1) i := by ring
                have hA_sp : carlitzMooreCoeff (k + 1) i ∈
                    polySpace ((i - (k + 1)) * 2 ^ (k + 1) + 1) := by
                  rw [mem_polySpace_iff, degree_eq_natDegree hA_nz, hA_deg]
                  exact Nat.cast_lt.mpr (by omega)
                have h2k_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
                rw [hrw]
                exact add_mem_polySpace
                  (hsub_space (by omega) (mul_X_pow_mem_polySpace hA_sp))
                  (hsub_space (by omega) (mul_X_pow_mem_polySpace hA_sp))
              rw [← mul_assoc]
              exact hmul_mem hXA (hy_props (e i) (he i his)).2.2.1
            have hZW_2m : (X ^ 4 + X) * Z ^ 2 + W ^ 2 ∈ polySpace (2 * m) := by
              have h2s_eq : 2 * 2 ^ (s - 1) = 2 ^ s := by
                rcases Nat.exists_eq_add_of_le hs with ⟨r, rfl⟩
                rw [show 1 + r - 1 = r by omega, show 1 + r = r + 1 by omega, pow_succ']
              have hZ2 : Z ^ 2 ∈ polySpace (2 * (2 ^ (s - 1) + 1 + (m - D))) :=
                (hsq_mem_2 (by omega) hZ_mem).1
              have hXZ2 : (X ^ 4 + X) * Z ^ 2 ∈ polySpace (2 * m) := by
                have hrw : (X ^ 4 + X) * Z ^ 2 = X ^ 4 * Z ^ 2 + X ^ 1 * Z ^ 2 := by ring
                rw [hrw]
                exact add_mem_polySpace
                  (hsub_space (by omega) (mul_X_pow_mem_polySpace hZ2))
                  (hsub_space (by omega) (mul_X_pow_mem_polySpace hZ2))
              have hW2 : W ^ 2 ∈ polySpace (2 * m) :=
                hsub_space (by omega) ((hsq_mem_2 (by omega) hW_mem).1)
              exact add_mem_polySpace hXZ2 hW2
            have hZW_eq0 : (X ^ 4 + X) * Z ^ 2 + W ^ 2 = 0 := by
              by_contra hnz
              have hle := Polynomial.natDegree_le_of_dvd hd_ZW hnz
              have hlt := natDegree_lt_of_mem_polySpace_ne_zero hZW_2m hnz
              omega
            have hW0 : W = 0 :=
              (lemma_4_1_ii_X4_add_X_no_sq Z W ((poly_add_eq_zero_iff _ _).mp hZW_eq0)).2
            exact (mul_eq_zero.mp hW0).resolve_left
              (X_pow_two_pow_add_X_ne_zero (k + 1) (by omega))
        exact ⟨hQk1, hQ_to_P (k + 1) hks hQk1⟩
    -- Step C: Downward extraction `e (s - 1 - r) = 0` for all `r < s`:
    have hdown : ∀ r : ℕ, r ≤ s → ∀ i, s - r ≤ i → i < s → e i = 0 := by
      intro r hr
      induction r with
      | zero => intro i h1 h2; omega
      | succ r ihr =>
        intro i h1 h2
        by_cases hi_top : s - r ≤ i
        · exact ihr (by omega) i hi_top h2
        · have hi_eq : i = s - (r + 1) := by omega
          have hPi := (hQP_all i (by omega)).2
          have hsplit_Ico : Finset.Ico i s = insert i (Finset.Ico (i + 1) s) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot_in : i ∉ Finset.Ico (i + 1) s := by simp
          rw [hsplit_Ico, Finset.sum_insert hnot_in, hCM_diag i, one_pow, one_mul] at hPi
          have htail0 : ∑ j ∈ Finset.Ico (i + 1) s, (carlitzMooreCoeff i j) ^ 2 * e j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            obtain ⟨hij, hjs⟩ := Finset.mem_Ico.mp hj
            rw [ihr (by omega) j (by omega) hjs, mul_zero]
          rw [htail0, add_zero] at hPi
          exact hPi
    intro i his
    exact hdown s (le_refl s) i (by omega) his
  -- Part 1: `ker Ψ_{2s} = {0}` via even-odd splitting into `e` and `o`:
  have hPsi_inj : ∀ h : Fin (2 * s) → F2Poly, (∀ j, h j ∈ PiH) →
      ∑ j : Fin (2 * s), X ^ (j : ℕ) * h j = 0 → ∀ j, h j = 0 := by
    intro h hh_mem hsum0
    let hNat : ℕ → F2Poly := fun j => if hj : j < 2 * s then h ⟨j, hj⟩ else 0
    let e : ℕ → F2Poly := fun i => hNat (2 * i)
    let o : ℕ → F2Poly := fun i => hNat (2 * i + 1)
    have he_mem : ∀ i < s, e i ∈ PiH := by
      intro i hi
      dsimp only [e, hNat]
      have h2i : 2 * i < 2 * s := by omega
      simp only [h2i, ↓reduceDIte]
      exact hh_mem ⟨2 * i, h2i⟩
    have ho_mem : ∀ i < s, o i ∈ PiH := by
      intro i hi
      dsimp only [o, hNat]
      have h2i1 : 2 * i + 1 < 2 * s := by omega
      simp only [h2i1, ↓reduceDIte]
      exact hh_mem ⟨2 * i + 1, h2i1⟩
    have hsplit_eo : ∑ j ∈ Finset.range (2 * s), X ^ j * hNat j =
        ∑ i ∈ Finset.range s, X ^ (2 * i) * e i +
        X * ∑ i ∈ Finset.range s, X ^ (2 * i) * o i := by
      have hgen : ∀ n : ℕ, ∑ j ∈ Finset.range (2 * n), X ^ j * hNat j =
          ∑ i ∈ Finset.range n, X ^ (2 * i) * e i +
          X * ∑ i ∈ Finset.range n, X ^ (2 * i) * o i := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ihn,
            Finset.sum_range_succ, Finset.sum_range_succ]
          dsimp only [e, o]
          have hpow1 : (X : F2Poly) ^ (2 * n + 1) = X * X ^ (2 * n) := by
            rw [pow_succ']
          rw [hpow1]; ring
      exact hgen s
    have hsum_nat : ∑ j ∈ Finset.range (2 * s), X ^ j * hNat j = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => X ^ j * hNat j) (2 * s)]
      have heq : (∑ j : Fin (2 * s), X ^ (j : ℕ) * hNat (j : ℕ)) =
          ∑ j : Fin (2 * s), X ^ (j : ℕ) * h j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [hNat]; simp [j.isLt]
      rw [heq, hsum0]
    rw [hsplit_eo] at hsum_nat
    -- Lift `∑ X^(2i) e_i + X ∑ X^(2i) o_i = 0` via Equation (4.10)
    -- to `(∑ X^i y_{e_i})^2 + X (∑ X^i y_{o_i})^2 = 0`:
    let Ye := ∑ i ∈ Finset.range s, X ^ i * yPartner (e i)
    let Yo := ∑ i ∈ Finset.range s, X ^ i * yPartner (o i)
    have hfin_eo : ∀ (g : ℕ → F2Poly), (∀ i < s, g i ∈ PiH) →
        M ∣ d * (∑ i ∈ Finset.range s, X ^ i * yPartner (g i)) ^ 2 +
          (X ^ 4 + X) * u * (u + d) * ∑ i ∈ Finset.range s, X ^ (2 * i) * g i := by
      intro g hg
      have hsub : ∀ n ≤ s,
          M ∣ d * (∑ i ∈ Finset.range n, X ^ i * yPartner (g i)) ^ 2 +
            (X ^ 4 + X) * u * (u + d) * ∑ i ∈ Finset.range n, X ^ (2 * i) * g i := by
        intro n hns
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hdn := dvd_mul_of_dvd_left (hy_props (g n) (hg n (by omega))).2.2.2.2 (X ^ (2 * n))
          have hs1 := dvd_add (ihn (by omega)) hdn
          have hpow2 : (X ^ n : F2Poly) ^ 2 = X ^ (2 * n) := by
            rw [← pow_mul, mul_comm]
          have hc : (d * (∑ i ∈ Finset.range n, X ^ i * yPartner (g i)) ^ 2 +
              (X ^ 4 + X) * u * (u + d) * ∑ i ∈ Finset.range n, X ^ (2 * i) * g i) +
              (d * (yPartner (g n)) ^ 2 + (X ^ 4 + X) * u * (u + d) * g n) * X ^ (2 * n) =
              d * ((∑ i ∈ Finset.range n, X ^ i * yPartner (g i)) +
                X ^ n * yPartner (g n)) ^ 2 +
              (X ^ 4 + X) * u * (u + d) *
                ((∑ i ∈ Finset.range n, X ^ (2 * i) * g i) + X ^ (2 * n) * g n) := by
            rw [poly_add_sq (∑ i ∈ Finset.range n, X ^ i * yPartner (g i))
                (X ^ n * yPartner (g n)), mul_pow, hpow2]
            ring
          rwa [← hc]
      exact hsub s (le_refl s)
    have hdvd_Y : M ∣ Ye ^ 2 + X * Yo ^ 2 := by
      have hs := dvd_add (hfin_eo e he_mem) (dvd_mul_of_dvd_right (hfin_eo o ho_mem) X)
      dsimp only [Ye, Yo]
      let Se := ∑ i ∈ Finset.range s, X ^ (2 * i) * e i
      let So := ∑ i ∈ Finset.range s, X ^ (2 * i) * o i
      change M ∣ (d * Ye ^ 2 + (X ^ 4 + X) * u * (u + d) * Se) +
        X * (d * Yo ^ 2 + (X ^ 4 + X) * u * (u + d) * So) at hs
      have hc : (d * Ye ^ 2 + (X ^ 4 + X) * u * (u + d) * Se) +
          X * (d * Yo ^ 2 + (X ^ 4 + X) * u * (u + d) * So) =
          d * (Ye ^ 2 + X * Yo ^ 2) + (X ^ 4 + X) * u * (u + d) * (Se + X * So) := by ring
      rw [hc] at hs
      dsimp only [Se, So] at hs
      rw [hsum_nat, mul_zero, add_zero] at hs
      exact hcop_d.symm.dvd_of_dvd_mul_left hs
    -- Degree bound `Ye, Yo ∈ polySpace m` (since `m + s + 1 - D ≤ m` as `s + 1 ≤ D`):
    have hs_le_D : s + 1 ≤ D := by
      have h1 := mul_two_pow_sub_le s 0 hs (by omega)
      simp only [Nat.sub_zero, pow_zero, mul_one] at h1
      omega
    have hYe_m : Ye ∈ polySpace m := by
      dsimp only [Ye]
      refine sum_mem_polySpace _ _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact hsub_space (by omega : i + (m + 2 - D) ≤ m)
        (mul_X_pow_mem_polySpace (hy_props (e i) (he_mem i hi)).2.2.1)
    have hYo_m : Yo ∈ polySpace m := by
      dsimp only [Yo]
      refine sum_mem_polySpace _ _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact hsub_space (by omega : i + (m + 2 - D) ≤ m)
        (mul_X_pow_mem_polySpace (hy_props (o i) (ho_mem i hi)).2.2.1)
    have hY2m : Ye ^ 2 + X * Yo ^ 2 ∈ polySpace (2 * m) :=
      add_mem_polySpace (hsq_mem_2 (by omega) hYe_m).1 (hsq_mem_2 (by omega) hYo_m).2
    have hY0 : Ye ^ 2 + X * Yo ^ 2 = 0 := by
      by_contra hnz
      have hle := Polynomial.natDegree_le_of_dvd hdvd_Y hnz
      have hlt := natDegree_lt_of_mem_polySpace_ne_zero hY2m hnz
      omega
    have hYcart : Ye ^ 2 + X * Yo ^ 2 = (0 : F2Poly) ^ 2 + X * (0 : F2Poly) ^ 2 := by
      simpa using hY0
    obtain ⟨hYe0, hYo0⟩ := polyEvenOdd_unique hYcart
    have he_all0 := hcm_collapse e he_mem hYe0
    have ho_all0 := hcm_collapse o ho_mem hYo0
    intro j
    rcases Nat.even_or_odd' (j : ℕ) with ⟨i, h2i | h2i1⟩
    · have his : i < s := by have := j.isLt; omega
      have h0 := he_all0 i his
      dsimp only [e, hNat] at h0
      have hlt2 : 2 * i < 2 * s := by omega
      simp only [hlt2, ↓reduceDIte] at h0
      have hjeq : (⟨2 * i, hlt2⟩ : Fin (2 * s)) = j := Fin.ext h2i.symm
      rwa [hjeq] at h0
    · have his : i < s := by have := j.isLt; omega
      have h0 := ho_all0 i his
      dsimp only [o, hNat] at h0
      have hlt2 : 2 * i + 1 < 2 * s := by omega
      simp only [hlt2, ↓reduceDIte] at h0
      have hjeq : (⟨2 * i + 1, hlt2⟩ : Fin (2 * s)) = j := Fin.ext h2i1.symm
      rwa [hjeq] at h0
  -- Part 2: Injectivity of `π_h : K0 → PiH` and `|K0|^{2s} ≤ 2^{m + 2s - 4 - D}`:
  have hK0_eq_PiH : K0.card = PiH.card := by
    dsimp only [PiH]
    symm
    refine Finset.card_image_of_injOn ?_
    rintro ⟨f1, g1, h1⟩ ht1 ⟨f2, g2, h2⟩ ht2 heq
    simp only [Finset.mem_coe] at ht1 ht2
    dsimp only at heq
    obtain ⟨hg1, hf1, _⟩ := hK0_struct (f1, g1, h1) ht1
    obtain ⟨hg2, hf2, _⟩ := hK0_struct (f2, g2, h2) ht2
    dsimp only at hg1 hf1 hg2 hf2
    subst heq
    exact Prod.ext (hf1.trans hf2.symm) (Prod.ext (hg1.trans hg2.symm) rfl)
  let Vecs := Fintype.piFinset (fun _ : Fin (2 * s) => PiH)
  let Ψ : (Fin (2 * s) → F2Poly) → F2Poly :=
    fun h => ∑ j : Fin (2 * s), X ^ (j : ℕ) * h j
  have hVecs_le : Vecs.card ≤ (polySpace (m + 2 * s - 4 - D)).card := by
    refine Finset.card_le_card_of_injOn Ψ ?_ ?_
    · intro h hh
      simp only [Vecs, Finset.mem_coe, Fintype.mem_piFinset] at hh ⊢
      dsimp only [Ψ]
      refine sum_mem_polySpace _ _ _ fun j _ => ?_
      have hj_lt : (j : ℕ) < 2 * s := j.isLt
      exact hsub_space (by omega : (j : ℕ) + (m - 3 - D) ≤ m + 2 * s - 4 - D)
        (mul_X_pow_mem_polySpace (hy_props (h j) (hh j)).1)
    · intro h1 hh1 h2 hh2 heq
      simp only [Vecs, Finset.mem_coe, Fintype.mem_piFinset] at hh1 hh2
      have hadd_PiH : ∀ j : Fin (2 * s), h1 j + h2 j ∈ PiH := by
        intro j
        rcases Finset.mem_image.mp (hh1 j) with ⟨t1, ht1, ht1_eq⟩
        rcases Finset.mem_image.mp (hh2 j) with ⟨t2, ht2, ht2_eq⟩
        have hsum_t : t1 + t2 ∈ K0 :=
          (innerDegenerateSubmodule m s M u d (by omega) hM hd_mem hd0).add_mem ht1 ht2
        exact Finset.mem_image.mpr ⟨t1 + t2, hsum_t, by simp [Prod.snd_add, ht1_eq, ht2_eq]⟩
      have hsum_diff : ∑ j : Fin (2 * s), X ^ (j : ℕ) * (h1 j + h2 j) = 0 := by
        have h12 : ∑ j : Fin (2 * s), X ^ (j : ℕ) * (h1 j + h2 j) = Ψ h1 + Ψ h2 := by
          dsimp only [Ψ]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h12, heq, poly_add_self]
      have hall0 := hPsi_inj (fun j => h1 j + h2 j) hadd_PiH hsum_diff
      funext j
      exact (poly_add_eq_zero_iff _ _).mp (hall0 j)
  have hK0_pow : K0.card ^ (2 * s) ≤ 2 ^ (m + 2 * s - 4 - D) := by
    have hVecs_card : Vecs.card = K0.card ^ (2 * s) := by
      dsimp only [Vecs]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hK0_eq_PiH]
    rw [← hVecs_card, ← card_polySpace (m + 2 * s - 4 - D)]
    exact hVecs_le
  let V := innerDegenerateSubmodule m s M u d (by omega) hM hd_mem hd0
  have hcard_finrank : K0.card = 2 ^ Module.finrank F2 V := by
    let e : V ≃ {t // t ∈ K0} := Equiv.refl _
    let instFT : Fintype V := Fintype.ofEquiv {t // t ∈ K0} e.symm
    have hcardV : @Fintype.card V instFT = K0.card := by
      rw [@Fintype.card_congr V {t // t ∈ K0} instFT _ e, Fintype.card_coe]
    have hpow := @Module.card_eq_pow_finrank F2 V _ _ _ _ instFT
    rw [← hcardV, hpow, ZMod.card 2]
  have hdim_le : Module.finrank F2 V ≤ m / (2 * s) + 1 := by
    rw [hcard_finrank, ← pow_mul] at hK0_pow
    have hexp_le : Module.finrank F2 V * (2 * s) ≤ m + 2 * s - 4 - D :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hK0_pow
    have hlt_ms : Module.finrank F2 V * (2 * s) < m + 2 * s := by omega
    by_contra hgt
    have hge2 : m / (2 * s) + 2 ≤ Module.finrank F2 V := by omega
    have hmul_ge : (m / (2 * s) + 2) * (2 * s) ≤ Module.finrank F2 V * (2 * s) :=
      Nat.mul_le_mul_right _ hge2
    have hdiv_mod : (2 * s) * (m / (2 * s)) + m % (2 * s) = m := Nat.div_add_mod m (2 * s)
    have hmod_lt : m % (2 * s) < 2 * s := Nat.mod_lt m (by omega)
    nlinarith
  have hcard_le : K0.card ≤ 2 ^ (m / (2 * s) + 1) := by
    rw [hcard_finrank]
    exact Nat.pow_le_pow_right (by decide) hdim_le
  exact ⟨hPsi_inj, hcard_le, hdim_le⟩

/-! ## Section 4.4: GCD-Stratified Padé Bounds and Proof of Theorem 1.2 -/

private theorem sum_two_pow_lt (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ j < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private theorem sum_two_pow_sub_lt (A L : ℕ) (hLA : L ≤ A + 1) :
    ∑ j ∈ Finset.range L, 2 ^ (A - j) < 2 * 2 ^ A := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => A - j) (Finset.range L) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only at heq
    omega
  have hsub : (Finset.range L).image (fun j => A - j) ⊆ Finset.range (A + 1) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    rw [Finset.mem_range]
    omega
  calc ∑ j ∈ Finset.range L, 2 ^ (A - j)
      = ∑ r ∈ (Finset.range L).image (fun j => A - j), 2 ^ r :=
          (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ Finset.range (A + 1), 2 ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ < 2 ^ (A + 1) := sum_two_pow_lt (A + 1)
    _ = 2 * 2 ^ A := by rw [pow_succ']

private theorem gcd_factor_coprime {P Q : F2Poly} (hQ : Q ≠ 0) :
    let g := EuclideanDomain.gcd P Q
    ∃ A₀ B₀ : F2Poly, g ≠ 0 ∧ P = g * A₀ ∧ Q = g * B₀ ∧ IsCoprime A₀ B₀ := by
  intro g
  have hg0 : g ≠ 0 := by
    intro hz
    exact hQ (EuclideanDomain.gcd_eq_zero_iff.mp hz).2
  rcases EuclideanDomain.gcd_dvd_left P Q with ⟨A₀, hA₀⟩
  rcases EuclideanDomain.gcd_dvd_right P Q with ⟨B₀, hB₀⟩
  change P = g * A₀ at hA₀
  change Q = g * B₀ at hB₀
  let ga := EuclideanDomain.gcdA P Q
  let gb := EuclideanDomain.gcdB P Q
  have hab : g = P * ga + Q * gb := EuclideanDomain.gcd_eq_gcd_ab P Q
  have hlin : P * ga + Q * gb = (g * A₀) * ga + (g * B₀) * gb :=
    congrArg₂ (· + ·) (congrArg (· * ga) hA₀) (congrArg (· * gb) hB₀)
  have hmul : g * 1 = g * (ga * A₀ + gb * B₀) := by
    calc g * 1 = g := mul_one g
      _ = P * ga + Q * gb := hab
      _ = (g * A₀) * ga + (g * B₀) * gb := hlin
      _ = g * (ga * A₀ + gb * B₀) := by ring
  exact ⟨A₀, B₀, hg0, hA₀, hB₀, ⟨ga, gb, (mul_left_cancel₀ hg0 hmul).symm⟩⟩

private theorem not_pade_low_deg {m : ℕ} {M u d A₀ B₀ : F2Poly}
    (hM : M ∈ monicShell (2 * m))
    (hm2 : cartierMinor2 u d ≠ 0)
    (hA0 : A₀ ≠ 0)
    (hu_deg : u = 0 ∨ u.natDegree + 2 * B₀.natDegree < 2 * m)
    (hd_deg : d = 0 ∨ d.natDegree + 2 * A₀.natDegree < 2 * m)
    (hdvd : M ∣ d * A₀ ^ 2 + u * B₀ ^ 2) : False := by
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM
  have hdA_mem : d * A₀ ^ 2 ∈ polySpace (2 * m) := by
    rw [mem_polySpace_iff]
    rcases hd_deg with rfl | hlt
    · rw [zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · by_cases hdz : d = 0
      · rw [hdz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      · have hA2 : A₀ ^ 2 ≠ 0 := pow_ne_zero 2 hA0
        rw [degree_eq_natDegree (mul_ne_zero hdz hA2), natDegree_mul hdz hA2,
          sq, natDegree_mul hA0 hA0]
        exact Nat.cast_lt.mpr (by omega)
  have huB_mem : u * B₀ ^ 2 ∈ polySpace (2 * m) := by
    rw [mem_polySpace_iff]
    rcases hu_deg with rfl | hlt
    · rw [zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
    · by_cases huz : u = 0
      · rw [huz, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      · by_cases hBz : B₀ = 0
        · rw [hBz, zero_pow (by decide : 2 ≠ 0), mul_zero, degree_zero]
          exact WithBot.bot_lt_coe _
        · have hB2 : B₀ ^ 2 ≠ 0 := pow_ne_zero 2 hBz
          rw [degree_eq_natDegree (mul_ne_zero huz hB2), natDegree_mul huz hB2,
            sq, natDegree_mul hBz hBz]
          exact Nat.cast_lt.mpr (by omega)
  have hsum_mem : d * A₀ ^ 2 + u * B₀ ^ 2 ∈ polySpace (2 * m) :=
    add_mem_polySpace hdA_mem huB_mem
  have hsum0 : d * A₀ ^ 2 + u * B₀ ^ 2 = 0 := by
    by_contra hnz
    have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hlt := natDegree_lt_of_mem_polySpace_ne_zero hsum_mem hnz
    omega
  have heq : d * A₀ ^ 2 = u * B₀ ^ 2 := (poly_add_eq_zero_iff _ _).mp hsum0
  have hcart : (polyEvenPart d * A₀) ^ 2 + X * (polyOddPart d * A₀) ^ 2 =
      (polyEvenPart u * B₀) ^ 2 + X * (polyOddPart u * B₀) ^ 2 := by
    calc (polyEvenPart d * A₀) ^ 2 + X * (polyOddPart d * A₀) ^ 2
        = (polyEvenPart d ^ 2 + X * polyOddPart d ^ 2) * A₀ ^ 2 := by ring
      _ = d * A₀ ^ 2 := by rw [polyEvenOdd_decomp d]
      _ = u * B₀ ^ 2 := heq
      _ = (polyEvenPart u ^ 2 + X * polyOddPart u ^ 2) * B₀ ^ 2 := by
            nth_rw 1 [← polyEvenOdd_decomp u]
      _ = (polyEvenPart u * B₀) ^ 2 + X * (polyOddPart u * B₀) ^ 2 := by ring
  obtain ⟨hev, hod⟩ := polyEvenOdd_unique hcart
  have hm2A : cartierMinor2 u d * A₀ = 0 := by
    unfold cartierMinor2
    calc (polyOddPart d * polyEvenPart u + polyEvenPart d * polyOddPart u) * A₀
        = (polyOddPart d * A₀) * polyEvenPart u +
            (polyEvenPart d * A₀) * polyOddPart u := by ring
      _ = (polyOddPart u * B₀) * polyEvenPart u +
            (polyEvenPart u * B₀) * polyOddPart u := by rw [hod, hev]
      _ = polyOddPart u * polyEvenPart u * B₀ +
            polyOddPart u * polyEvenPart u * B₀ := by ring
      _ = 0 := poly_add_self _
  exact mul_ne_zero hm2 hA0 hm2A

open Classical in
/-- The degree-`d` Padé ray locus `𝒩_M(d)` of Theorem 1.2(i): ordered pairs
`(u, δ) ∈ (𝒫_{< m} \ {0})^2` with `M₂(u, δ) ≠ 0` admitting coprime `A₀, B₀ ∈ 𝔽₂[T]` with
`max(natDegree A₀, natDegree B₀) = d` and `M ∣ δ A₀^2 + u B₀^2`. -/
noncomputable def padeLocus (m : ℕ) (M : F2Poly) (d : ℕ) : Finset (F2Poly × F2Poly) :=
  (((polySpace m).erase 0) ×ˢ ((polySpace m).erase 0)).filter fun p =>
    cartierMinor2 p.1 p.2 ≠ 0 ∧
    ∃ A₀ B₀ : F2Poly, IsCoprime A₀ B₀ ∧
      max A₀.natDegree B₀.natDegree = d ∧
      M ∣ p.2 * A₀ ^ 2 + p.1 * B₀ ^ 2

open Classical in
/-- **Theorem 1.2(i) (`thm:semiprime-inert`, Equation (1.10)):**
GCD-stratified Padé ray estimate for `N_M(d) = (padeLocus m M d).card` across
`⌊m / 2⌋ + 1 ≤ d ≤ m - 1`. -/
theorem thm_1_2_i_pade_ray_estimate {m d : ℕ} {M : F2Poly}
    (hm : 2 ≤ m) (hM : IsSemiprimeOrInertModulus m M)
    (hd_lo : m / 2 + 1 ≤ d) (hd_hi : d ≤ m - 1) :
    (padeLocus m M d).card ≤
      ∑ γ ∈ Finset.range (2 * d - m), min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) ∧
    (d ≤ (2 * m) / 3 → (padeLocus m M d).card < 4 * 2 ^ (4 * d - m)) ∧
    ((2 * m) / 3 + 1 ≤ d → (padeLocus m M d).card < 6 * 2 ^ (m + d)) := by
  have hd1 : 1 ≤ d := by omega
  have hm3 : 3 ≤ m := by omega
  obtain ⟨hM_sh, hM_min, _, _⟩ := semiprimeOrInert_properties (by omega) hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  let PadeGamma (γ : ℕ) : Finset (F2Poly × F2Poly) :=
    (padeLocus m M d).filter (fun p => (EuclideanDomain.gcd p.1 p.2).natDegree = γ)
  let ABSet : Finset (F2Poly × F2Poly) :=
    (polySpace (d + 1) ×ˢ polySpace (d + 1)).filter fun ab =>
      ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ IsCoprime ab.1 ab.2 ∧ max ab.1.natDegree ab.2.natDegree = d
  -- Every `p ∈ padeLocus m M d` decomposes as `p = (g * uₚ, g * δₚ)` with `deg g = γ < 2 * d - m`
  -- and witness `ab ∈ ABSet`:
  have hp_decomp : ∀ p ∈ padeLocus m M d,
      let g := EuclideanDomain.gcd p.1 p.2
      let γ := g.natDegree
      γ < 2 * d - m ∧
      ∃ uₚ ∈ (polySpace (m - γ)).erase 0,
      ∃ dₚ ∈ (polySpace (m - γ)).erase 0,
      ∃ ab ∈ ABSet,
        g ∈ monicShell γ ∧
        p.1 = g * uₚ ∧ p.2 = g * dₚ ∧
        IsCoprime uₚ dₚ ∧
        M ∣ dₚ * ab.1 ^ 2 + uₚ * ab.2 ^ 2 := by
    rintro ⟨u, δ⟩ hp
    simp only [padeLocus, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
    obtain ⟨⟨⟨hu0, hu_m⟩, ⟨hδ0, hδ_m⟩⟩, hm2, A₀, B₀, hcopAB, hmax, hdvd⟩ := hp
    have hA0_nz : A₀ ≠ 0 := by
      rintro rfl
      rcases hcopAB with ⟨r1, r2, hr⟩
      rw [mul_zero, zero_add] at hr
      have hB1 : B₀ = 1 :=
        (isUnit_iff_eq_one B₀).mp ⟨⟨B₀, r2, by rw [mul_comm, hr], hr⟩, rfl⟩
      rw [hB1, natDegree_zero, natDegree_one, max_self] at hmax
      omega
    have hB0_nz : B₀ ≠ 0 := by
      rintro rfl
      rcases hcopAB with ⟨r1, r2, hr⟩
      rw [mul_zero, add_zero] at hr
      have hA1 : A₀ = 1 :=
        (isUnit_iff_eq_one A₀).mp ⟨⟨A₀, r1, by rw [mul_comm, hr], hr⟩, rfl⟩
      rw [hA1, natDegree_one, natDegree_zero, max_self] at hmax
      omega
    have hA0_mem : A₀ ∈ polySpace (d + 1) := by
      rw [mem_polySpace_iff, degree_eq_natDegree hA0_nz]
      exact Nat.cast_lt.mpr (by omega)
    have hB0_mem : B₀ ∈ polySpace (d + 1) := by
      rw [mem_polySpace_iff, degree_eq_natDegree hB0_nz]
      exact Nat.cast_lt.mpr (by omega)
    have hab_mem : (A₀, B₀) ∈ ABSet := by
      simp only [ABSet, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hA0_mem, hB0_mem⟩, hA0_nz, hB0_nz, hcopAB, hmax⟩
    obtain ⟨uₚ, dₚ, hg0, hu_eq, hδ_eq, hcop_ud⟩ := gcd_factor_coprime hδ0 (P := u)
    let g := EuclideanDomain.gcd u δ
    change g ≠ 0 at hg0
    change u = g * uₚ at hu_eq
    change δ = g * dₚ at hδ_eq
    let γ := g.natDegree
    have huₚ0 : uₚ ≠ 0 := right_ne_zero_of_mul (hu_eq ▸ hu0)
    have hdₚ0 : dₚ ≠ 0 := right_ne_zero_of_mul (hδ_eq ▸ hδ0)
    have hud_lt := natDegree_lt_of_mem_polySpace_ne_zero hu_m hu0
    have hδd_lt := natDegree_lt_of_mem_polySpace_ne_zero hδ_m hδ0
    rw [hu_eq, natDegree_mul hg0 huₚ0] at hud_lt
    rw [hδ_eq, natDegree_mul hg0 hdₚ0] at hδd_lt
    have hg_sh : g ∈ monicShell γ := mem_monicShell_iff.mpr ⟨monic_of_ne_zero hg0, rfl⟩
    have hg_m : g ∈ polySpace m := by
      rw [mem_polySpace_iff, degree_eq_natDegree hg0]
      exact Nat.cast_lt.mpr (by omega)
    have huₚ_mem : uₚ ∈ (polySpace (m - γ)).erase 0 := by
      rw [Finset.mem_erase, mem_polySpace_iff, degree_eq_natDegree huₚ0]
      exact ⟨huₚ0, Nat.cast_lt.mpr (by dsimp only [γ] at hud_lt ⊢; omega)⟩
    have hdₚ_mem : dₚ ∈ (polySpace (m - γ)).erase 0 := by
      rw [Finset.mem_erase, mem_polySpace_iff, degree_eq_natDegree hdₚ0]
      exact ⟨hdₚ0, Nat.cast_lt.mpr (by dsimp only [γ] at hδd_lt ⊢; omega)⟩
    have hcop_g : IsCoprime g M :=
      isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hg_m hg0
    have hdvd_prim : M ∣ dₚ * A₀ ^ 2 + uₚ * B₀ ^ 2 := by
      have hrw : δ * A₀ ^ 2 + u * B₀ ^ 2 = g * (dₚ * A₀ ^ 2 + uₚ * B₀ ^ 2) := by
        rw [hu_eq, hδ_eq]; ring
      rw [hrw] at hdvd
      exact hcop_g.symm.dvd_of_dvd_mul_left hdvd
    have hm2_prim : cartierMinor2 uₚ dₚ ≠ 0 := by
      rw [hu_eq, hδ_eq, cartierMinor2_mul_left] at hm2
      exact right_ne_zero_of_mul hm2
    have hγ_lt : γ < 2 * d - m := by
      by_contra hge
      exact not_pade_low_deg hM_sh hm2_prim hA0_nz
        (Or.inr (by dsimp only [γ] at hge hud_lt; omega))
        (Or.inr (by dsimp only [γ] at hge hδd_lt; omega))
        hdvd_prim
    exact ⟨hγ_lt, uₚ, huₚ_mem, dₚ, hdₚ_mem, (A₀, B₀), hab_mem,
      hg_sh, hu_eq, hδ_eq, hcop_ud, hdvd_prim⟩
  have hsub_range : padeLocus m M d ⊆ (Finset.range (2 * d - m)).biUnion PadeGamma := by
    intro p hp
    rw [Finset.mem_biUnion]
    exact ⟨(EuclideanDomain.gcd p.1 p.2).natDegree,
      Finset.mem_range.mpr (hp_decomp p hp).1,
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hGamma_le : ∀ γ ∈ Finset.range (2 * d - m),
      (PadeGamma γ).card ≤ min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) := by
    intro γ hγ
    rw [Finset.mem_range] at hγ
    have hγ_m : γ < m := by omega
    refine le_min ?_ ?_
    · -- Trivial bound `2 ^ (2 * m - γ)`:
      let Dom1 := monicShell γ ×ˢ (polySpace (m - γ) ×ˢ polySpace (m - γ))
      have hsub1 : PadeGamma γ ⊆ Dom1.image (fun t => (t.1 * t.2.1, t.1 * t.2.2)) := by
        intro p hp
        obtain ⟨hp_loc, hγ_eq⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, uₚ, huₚ, dₚ, hdₚ, _, _, hg_sh, hu_eq, hδ_eq, _, _⟩ := hp_decomp p hp_loc
        rw [hγ_eq] at huₚ hdₚ hg_sh
        rw [Finset.mem_image]
        refine ⟨(EuclideanDomain.gcd p.1 p.2, (uₚ, dₚ)), ?_,
          Prod.ext hu_eq.symm hδ_eq.symm⟩
        simp only [Dom1, Finset.mem_product]
        exact ⟨hg_sh, (Finset.mem_erase.mp huₚ).2, (Finset.mem_erase.mp hdₚ).2⟩
      calc (PadeGamma γ).card
          ≤ (Dom1.image (fun t => (t.1 * t.2.1, t.1 * t.2.2))).card :=
              Finset.card_le_card hsub1
        _ ≤ Dom1.card := Finset.card_image_le
        _ = 2 ^ γ * (2 ^ (m - γ) * 2 ^ (m - γ)) := by
              simp only [Dom1, Finset.card_product, card_monicShell, card_polySpace]
        _ = 2 ^ (2 * m - γ) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
    · -- Primitive Padé ray uniqueness bound `4 * 2 ^ (2 * d + γ)`:
      let Prim := (((polySpace (m - γ)).erase 0) ×ˢ ((polySpace (m - γ)).erase 0)).filter
        (fun q => IsCoprime q.1 q.2)
      let Fib (ab : F2Poly × F2Poly) : Finset (F2Poly × F2Poly) :=
        Prim.filter (fun q => M ∣ q.2 * ab.1 ^ 2 + q.1 * ab.2 ^ 2)
      have hFib_le1 : ∀ ab ∈ ABSet, (Fib ab).card ≤ 1 := by
        rintro ⟨A₀, B₀⟩ hab
        simp only [ABSet, Finset.mem_filter, Finset.mem_product] at hab
        obtain ⟨⟨_, hB0_d1⟩, _, hB0_nz, _, _⟩ := hab
        have hB0_m : B₀ ∈ polySpace m := by
          rw [mem_polySpace_iff] at hB0_d1 ⊢
          exact lt_of_lt_of_le hB0_d1 (Nat.cast_le.mpr (by omega))
        have hcopB2 : IsCoprime (B₀ ^ 2) M :=
          (isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hB0_m hB0_nz).pow_left
        refine Finset.card_le_one.mpr ?_
        rintro ⟨u₁, δ₁⟩ hq₁ ⟨u₂, δ₂⟩ hq₂
        simp only [Fib, Prim, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hq₁ hq₂
        obtain ⟨⟨⟨⟨hu₁0, hu₁m⟩, ⟨hδ₁0, hδ₁m⟩⟩, hcop₁⟩, hdvd₁⟩ := hq₁
        obtain ⟨⟨⟨⟨hu₂0, hu₂m⟩, ⟨hδ₂0, hδ₂m⟩⟩, hcop₂⟩, hdvd₂⟩ := hq₂
        have hdvd_cross : M ∣ (u₁ * δ₂ + u₂ * δ₁) * B₀ ^ 2 := by
          have hs := dvd_add (dvd_mul_of_dvd_right hdvd₁ δ₂) (dvd_mul_of_dvd_right hdvd₂ δ₁)
          have hc : δ₂ * (δ₁ * A₀ ^ 2 + u₁ * B₀ ^ 2) + δ₁ * (δ₂ * A₀ ^ 2 + u₂ * B₀ ^ 2) =
              (u₁ * δ₂ + u₂ * δ₁) * B₀ ^ 2 +
              (δ₁ * δ₂ * A₀ ^ 2 + δ₁ * δ₂ * A₀ ^ 2) := by ring
          rwa [hc, poly_add_self, add_zero] at hs
        have hdvd_ud : M ∣ u₁ * δ₂ + u₂ * δ₁ :=
          hcopB2.symm.dvd_of_dvd_mul_right hdvd_cross
        have hprod_mem : ∀ {x y : F2Poly}, x ∈ polySpace (m - γ) → x ≠ 0 →
            y ∈ polySpace (m - γ) → y ≠ 0 → x * y ∈ polySpace (2 * m) := by
          intro x y hx hx0 hy hy0
          have hdx := natDegree_lt_of_mem_polySpace_ne_zero hx hx0
          have hdy := natDegree_lt_of_mem_polySpace_ne_zero hy hy0
          rw [mem_polySpace_iff, degree_eq_natDegree (mul_ne_zero hx0 hy0),
            natDegree_mul hx0 hy0]
          exact Nat.cast_lt.mpr (by omega)
        have hcross_mem : u₁ * δ₂ + u₂ * δ₁ ∈ polySpace (2 * m) :=
          add_mem_polySpace (hprod_mem hu₁m hu₁0 hδ₂m hδ₂0) (hprod_mem hu₂m hu₂0 hδ₁m hδ₁0)
        have hcross0 : u₁ * δ₂ + u₂ * δ₁ = 0 := by
          by_contra hnz
          have hle := Polynomial.natDegree_le_of_dvd hdvd_ud hnz
          have hlt := natDegree_lt_of_mem_polySpace_ne_zero hcross_mem hnz
          omega
        have hcross_eq : u₁ * δ₂ = u₂ * δ₁ := (poly_add_eq_zero_iff _ _).mp hcross0
        have hu1_dvd : u₁ ∣ u₂ :=
          hcop₁.dvd_of_dvd_mul_right ⟨δ₂, by rw [← hcross_eq]⟩
        have hu2_dvd : u₂ ∣ u₁ :=
          hcop₂.dvd_of_dvd_mul_right ⟨δ₁, hcross_eq⟩
        rcases hu1_dvd with ⟨c₁, hc₁⟩
        rcases hu2_dvd with ⟨c₂, hc₂⟩
        have hmul1 : u₁ * 1 = u₁ * (c₁ * c₂) := by
          calc u₁ * 1 = u₁ := mul_one u₁
            _ = u₂ * c₂ := hc₂
            _ = (u₁ * c₁) * c₂ := by rw [hc₁]
            _ = u₁ * (c₁ * c₂) := by ring
        have hc12 : c₁ * c₂ = 1 := (mul_left_cancel₀ hu₁0 hmul1).symm
        have hc1_eq : c₁ = 1 :=
          (isUnit_iff_eq_one c₁).mp ⟨⟨c₁, c₂, hc12, by rw [mul_comm, hc12]⟩, rfl⟩
        have hu_eq12 : u₁ = u₂ := by rw [hc₁, hc1_eq, mul_one]
        rw [hu_eq12] at hcross_eq
        exact Prod.ext hu_eq12 (mul_left_cancel₀ hu₂0 hcross_eq).symm
      let ActivePrim := ABSet.biUnion Fib
      have hAct_le : ActivePrim.card ≤ 4 * 2 ^ (2 * d) := by
        calc ActivePrim.card
            ≤ ∑ ab ∈ ABSet, (Fib ab).card := Finset.card_biUnion_le
          _ ≤ ∑ _ab ∈ ABSet, 1 := Finset.sum_le_sum hFib_le1
          _ = ABSet.card := by simp
          _ ≤ (polySpace (d + 1) ×ˢ polySpace (d + 1)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ (d + 1) * 2 ^ (d + 1) := by
                rw [Finset.card_product, card_polySpace]
          _ = 4 * 2 ^ (2 * d) := by
                rw [pow_succ', show 2 * 2 ^ d * (2 * 2 ^ d) = 4 * (2 ^ d * 2 ^ d) by ring,
                  ← pow_add, show d + d = 2 * d by omega]
      let Dom2 := monicShell γ ×ˢ ActivePrim
      have hsub2 : PadeGamma γ ⊆ Dom2.image (fun t => (t.1 * t.2.1, t.1 * t.2.2)) := by
        intro p hp
        obtain ⟨hp_loc, hγ_eq⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, uₚ, huₚ, dₚ, hdₚ, ab, hab, hg_sh, hu_eq, hδ_eq, hcop_ud, hdvd_p⟩ :=
          hp_decomp p hp_loc
        rw [hγ_eq] at huₚ hdₚ hg_sh
        rw [Finset.mem_image]
        refine ⟨(EuclideanDomain.gcd p.1 p.2, (uₚ, dₚ)), ?_,
          Prod.ext hu_eq.symm hδ_eq.symm⟩
        simp only [Dom2, ActivePrim, Finset.mem_product, Finset.mem_biUnion]
        refine ⟨hg_sh, ab, hab, ?_⟩
        simp only [Fib, Prim, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨huₚ, hdₚ⟩, hcop_ud⟩, hdvd_p⟩
      calc (PadeGamma γ).card
          ≤ (Dom2.image (fun t => (t.1 * t.2.1, t.1 * t.2.2))).card :=
              Finset.card_le_card hsub2
        _ ≤ Dom2.card := Finset.card_image_le
        _ = 2 ^ γ * ActivePrim.card := by rw [Finset.card_product, card_monicShell]
        _ ≤ 2 ^ γ * (4 * 2 ^ (2 * d)) := Nat.mul_le_mul_left _ hAct_le
        _ = 4 * 2 ^ (2 * d + γ) := by
              rw [show 2 ^ γ * (4 * 2 ^ (2 * d)) = 4 * (2 ^ (2 * d) * 2 ^ γ) by ring, ← pow_add]
  have hmain_sum : (padeLocus m M d).card ≤
      ∑ γ ∈ Finset.range (2 * d - m), min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) := by
    calc (padeLocus m M d).card
        ≤ ((Finset.range (2 * d - m)).biUnion PadeGamma).card :=
            Finset.card_le_card hsub_range
      _ ≤ ∑ γ ∈ Finset.range (2 * d - m), (PadeGamma γ).card := Finset.card_biUnion_le
      _ ≤ ∑ γ ∈ Finset.range (2 * d - m), min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) :=
            Finset.sum_le_sum hGamma_le
  refine ⟨hmain_sum, ?_, ?_⟩
  · intro _
    have h1 : ∑ γ ∈ Finset.range (2 * d - m), min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) ≤
        ∑ γ ∈ Finset.range (2 * d - m), 4 * 2 ^ (2 * d + γ) :=
      Finset.sum_le_sum fun _ _ => min_le_right _ _
    have h2 : ∑ γ ∈ Finset.range (2 * d - m), 4 * 2 ^ (2 * d + γ) =
        4 * 2 ^ (2 * d) * ∑ γ ∈ Finset.range (2 * d - m), 2 ^ γ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [pow_add]; ring
    have h3 : 4 * 2 ^ (2 * d) * ∑ γ ∈ Finset.range (2 * d - m), 2 ^ γ <
        4 * 2 ^ (2 * d) * 2 ^ (2 * d - m) :=
      Nat.mul_lt_mul_of_pos_left (sum_two_pow_lt (2 * d - m)) (by positivity)
    have h4 : 4 * 2 ^ (2 * d) * 2 ^ (2 * d - m) = 4 * 2 ^ (4 * d - m) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    omega
  · intro hd_ge
    let k := m - d
    let L := (2 * d - m) - k
    have hk_lt : k < 2 * d - m := by dsimp only [k]; omega
    have hkL : k + L = 2 * d - m := by dsimp only [k, L]; omega
    have hsplit : ∑ γ ∈ Finset.range (2 * d - m),
          min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) =
        ∑ γ ∈ Finset.range k, min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) +
        ∑ j ∈ Finset.range L,
          min (2 ^ (2 * m - (k + j))) (4 * 2 ^ (2 * d + (k + j))) := by
      rw [← hkL, Finset.sum_range_add]
    have hleft : ∑ γ ∈ Finset.range k, min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ)) <
        4 * 2 ^ (m + d) := by
      calc ∑ γ ∈ Finset.range k, min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ))
          ≤ ∑ γ ∈ Finset.range k, 4 * 2 ^ (2 * d + γ) :=
              Finset.sum_le_sum fun _ _ => min_le_right _ _
        _ = 4 * 2 ^ (2 * d) * ∑ γ ∈ Finset.range k, 2 ^ γ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
              rw [pow_add]; ring
        _ < 4 * 2 ^ (2 * d) * 2 ^ k :=
              Nat.mul_lt_mul_of_pos_left (sum_two_pow_lt k) (by positivity)
        _ = 4 * 2 ^ (m + d) := by
              rw [mul_assoc, ← pow_add]; congr 2; dsimp only [k]; omega
    have hright : ∑ j ∈ Finset.range L,
          min (2 ^ (2 * m - (k + j))) (4 * 2 ^ (2 * d + (k + j))) <
        2 * 2 ^ (m + d) := by
      calc ∑ j ∈ Finset.range L,
            min (2 ^ (2 * m - (k + j))) (4 * 2 ^ (2 * d + (k + j)))
          ≤ ∑ j ∈ Finset.range L, 2 ^ (2 * m - (k + j)) :=
              Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = ∑ j ∈ Finset.range L, 2 ^ ((m + d) - j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1; dsimp only [k]; omega
        _ < 2 * 2 ^ (m + d) := sum_two_pow_sub_lt (m + d) L (by dsimp only [L, k]; omega)
    omega

private theorem sum_union_le_of_nonneg {β : Type*} [DecidableEq β]
    (A B : Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A' hna ih =>
    rw [Finset.insert_union, Finset.sum_insert hna]
    by_cases haB : a ∈ B
    · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ haB)]
      linarith [ih, hf a]
    · have hna_u : a ∉ A' ∪ B := by simp [hna, haB]
      rw [Finset.sum_insert hna_u]
      linarith [ih]

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.biUnion T, f x ≤ ∑ a ∈ S, ∑ x ∈ T a, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' hna ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hna]
    linarith [sum_union_le_of_nonneg (T a) (S'.biUnion T) f hf, ih]

private theorem real_geom_sum_le {r : ℝ} (hr : 1 < r) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 1), r ^ d ≤ (r / (r - 1)) * r ^ N := by
  have htel : ∀ n : ℕ, (r - 1) * ∑ d ∈ Finset.range n, r ^ d = r ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hr1 : 0 < r - 1 := by linarith
  have hle : (r - 1) * ∑ d ∈ Finset.range (N + 1), r ^ d ≤ r * r ^ N := by
    rw [htel (N + 1), pow_succ']
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hle (le_of_lt (inv_pos.mpr hr1))
  have hlhs : (r - 1)⁻¹ * ((r - 1) * ∑ d ∈ Finset.range (N + 1), r ^ d) =
      ∑ d ∈ Finset.range (N + 1), r ^ d := by
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr1), one_mul]
  rw [hlhs] at hdiv
  calc ∑ d ∈ Finset.range (N + 1), r ^ d
      ≤ (r - 1)⁻¹ * (r * r ^ N) := hdiv
    _ = (r / (r - 1)) * r ^ N := by rw [div_eq_mul_inv]; ring

private theorem real_le_of_cube_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hnot
  have hgt : b < a := not_le.mp hnot
  have hsq : 0 < a ^ 2 + a * b + b ^ 2 := by nlinarith
  have hdiff : 0 < a ^ 3 - b ^ 3 := by
    have hf : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [hf]
    exact mul_pos (by linarith) hsq
  linarith

open Classical in
/-- **Theorem 1.2(ii) (`thm:semiprime-inert`, Equation (1.11)):**
Explicit pure power-saving hierarchy on balanced semiprime and inert prime moduli:
for all `m ≥ 2`, `s ≥ 1`, and `S ⊆ coprimeMonicShell m M`,
`E_{+, 4}^{mod M}(S̄) ≤ E_{+, 4}^{mod M}(ℳ_m'̄) = 2^{-2m} ∑ |S^{(m)}(M; b)|^4`
`≤ 2^{15 + (5/6) 2^s} · 2^{(7/3 + 1/(6s)) m}`. -/
theorem thm_1_2_ii_semiprime_inert_power_saving {m s : ℕ} {M : F2Poly}
    (hm : 2 ≤ m) (hs : 1 ≤ s) (hM : IsSemiprimeOrInertModulus m M)
    (S : Finset F2Poly) (hS : S ⊆ coprimeMonicShell m M) :
    modReciprocalEnergy M S 4 ≤ modReciprocalEnergy M (coprimeMonicShell m M) 4 ∧
    (modReciprocalEnergy M (coprimeMonicShell m M) 4 : ℝ) =
      ((1 : ℝ) / (2 : ℝ) ^ (2 * m)) *
        ∑ b ∈ polySpace (2 * m), |kloostermanSumBare m M b| ^ 4 ∧
    (modReciprocalEnergy M (coprimeMonicShell m M) 4 : ℝ) ≤
      (2 : ℝ) ^ ((15 : ℝ) + (5 / 6 : ℝ) * (2 : ℝ) ^ s) *
        (2 : ℝ) ^ (((7 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)) := by
  obtain ⟨hM_sh, hM_min, _, _⟩ := semiprimeOrInert_properties (by omega) hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  let Sm := coprimeMonicShell m M
  have hmono : modReciprocalEnergy M S 4 ≤ modReciprocalEnergy M Sm 4 := by
    unfold modReciprocalEnergy
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro z hz
    rw [Fintype.mem_piFinset] at hz ⊢
    exact fun i => hS (hz i)
  have hparseval := (fourth_moment_kloosterman_eq_energy (by omega) hM_sh (m' := m)).symm
  refine ⟨hmono, hparseval, ?_⟩
  have h2s_real : (2 : ℝ) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s := by
    rcases Nat.exists_eq_add_of_le hs with ⟨r, rfl⟩
    rw [show 1 + r - 1 = r by omega, show 1 + r = r + 1 by omega, pow_succ']
  let D := trimParamD s
  have hD_def : D = 2 ^ (s - 1) + 6 := rfl
  by_cases hm_large : D + 4 ≤ m
  · -- Large-`m` regime `m ≥ D_s + 4 = 2^{s - 1} + 10`:
    let Coll := (Fintype.piFinset (fun _ : Fin 4 => Sm)).filter
      (fun z => M ∣ ∑ i : Fin 4, modInv (z i) M)
    have hE_eq : modReciprocalEnergy M Sm 4 = Coll.card := rfl
    let CollDiag := Coll.filter (fun z => IsDiagonal4 (z 0) (z 1) (z 2) (z 3))
    let CollOff := Coll.filter (fun z => ¬ IsDiagonal4 (z 0) (z 1) (z 2) (z 3))
    have hColl_split : Coll.card = CollDiag.card + CollOff.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hDiag_le : CollDiag.card ≤ 3 * 2 ^ (2 * m) := by
      have hsubD : CollDiag ⊆ diagonalQuadruples Sm := by
        intro z hz
        simp only [CollDiag, Coll, diagonalQuadruples, Finset.mem_filter] at hz ⊢
        exact ⟨hz.1.1, hz.2⟩
      have hSm_le : Sm.card ≤ 2 ^ m := by
        calc Sm.card ≤ (monicShell m).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ m := card_monicShell m
      calc CollDiag.card ≤ (diagonalQuadruples Sm).card := Finset.card_le_card hsubD
        _ = 3 * Sm.card ^ 2 - 2 * Sm.card := card_diagonalQuadruples Sm
        _ ≤ 3 * Sm.card ^ 2 := Nat.sub_le _ _
        _ ≤ 3 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hSm_le 2)
        _ = 3 * 2 ^ (2 * m) := by rw [← pow_mul, mul_comm m 2]
    let PairsAll := (((polySpace m).erase 0) ×ˢ ((polySpace m).erase 0)).filter
      (fun p => p.1 + p.2 ≠ 0)
    let FibOff (p : F2Poly × F2Poly) :=
      CollOff.filter (fun z => z 0 + z 1 = p.1 ∧ z 0 + z 1 + z 2 + z 3 = p.2)
    have hOff_sub : CollOff ⊆ PairsAll.biUnion FibOff := by
      intro z hz
      simp only [CollOff, Coll, Finset.mem_filter, Fintype.mem_piFinset] at hz
      obtain ⟨⟨hzS, hcoll⟩, hnot_diag⟩ := hz
      have hcoll4 : M ∣ modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M := by
        simpa only [Fin.sum_univ_four] using hcoll
      have hli := ((lemma_2_2_ii_decoupled_congr_and_offDiagonal hm (by omega) (le_refl m)
        hM_sh hM_min (hzS 0) (hzS 1) (hzS 2) (hzS 3) hcoll4).2).mp hnot_diag
      let u := z 0 + z 1
      let d := z 0 + z 1 + z 2 + z 3
      have hu_m : u ∈ polySpace m :=
        add_mem_polySpace_of_mem_monicShell
          (mem_coprimeMonicShell_iff.mp (hzS 0)).1 (mem_coprimeMonicShell_iff.mp (hzS 1)).1
      have hd_m : d ∈ polySpace m := by
        have hy_m : z 2 + z 3 ∈ polySpace m :=
          add_mem_polySpace_of_mem_monicShell
            (mem_coprimeMonicShell_iff.mp (hzS 2)).1 (mem_coprimeMonicShell_iff.mp (hzS 3)).1
        have hrw : d = u + (z 2 + z 3) := by dsimp only [d, u]; ring
        rw [hrw]; exact add_mem_polySpace hu_m hy_m
      unfold F2LinIndep3 at hli
      have hu0 : u ≠ 0 := hli.1
      have hd0 : d ≠ 0 := hli.2.1
      have hud0 : u + d ≠ 0 := hli.2.2.2.1
      rw [Finset.mem_biUnion]
      refine ⟨(u, d), ?_, ?_⟩
      · simp only [PairsAll, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
        exact ⟨⟨⟨hu0, hu_m⟩, ⟨hd0, hd_m⟩⟩, hud0⟩
      · simp only [FibOff, CollOff, Coll, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨⟨⟨hzS, hcoll⟩, hnot_diag⟩, rfl, rfl⟩
    have hOff_le_H : CollOff.card ≤
        ∑ p ∈ PairsAll, (diffSubspace m M p.1 p.2).card := by
      calc CollOff.card
          ≤ (PairsAll.biUnion FibOff).card := Finset.card_le_card hOff_sub
        _ ≤ ∑ p ∈ PairsAll, (FibOff p).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ PairsAll, (diffSubspace m M p.1 p.2).card := by
              refine Finset.sum_le_sum fun p hp => ?_
              simp only [PairsAll, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hp
              exact offDiagonal_fiber_le_diffSubspace hm hM hp.1.2.2 hp.1.2.1
    -- Split `PairsAll` into `PairsM2Zero`, `PairsCase1`, and `PairsCase2`:
    let PairsM2Zero := PairsAll.filter (fun p => cartierMinor2 p.1 p.2 = 0)
    let PairsM2Nz := PairsAll.filter (fun p => ¬ cartierMinor2 p.1 p.2 = 0)
    let PairsCase1 := PairsM2Nz.filter
      (fun p => outerShiftKernel m s M p.1 p.2 = innerDegenerateKernel m s M p.1 p.2)
    let PairsCase2 := PairsM2Nz.filter
      (fun p => ¬ outerShiftKernel m s M p.1 p.2 = innerDegenerateKernel m s M p.1 p.2)
    have hsplit_pairs : ∑ p ∈ PairsAll, (diffSubspace m M p.1 p.2).card =
        ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card +
        ∑ p ∈ PairsCase1, (diffSubspace m M p.1 p.2).card +
        ∑ p ∈ PairsCase2, (diffSubspace m M p.1 p.2).card := by
      have h1 := (Finset.sum_filter_add_sum_filter_not PairsAll
        (fun p => cartierMinor2 p.1 p.2 = 0)
        (fun p => (diffSubspace m M p.1 p.2).card)).symm
      have h2 := (Finset.sum_filter_add_sum_filter_not PairsM2Nz
        (fun p => outerShiftKernel m s M p.1 p.2 = innerDegenerateKernel m s M p.1 p.2)
        (fun p => (diffSubspace m M p.1 p.2).card)).symm
      dsimp only [PairsM2Zero, PairsM2Nz, PairsCase1, PairsCase2] at h1 h2 ⊢
      omega
    let BaseExp : ℝ := ((7 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)
    let SExp : ℝ := (5 / 6 : ℝ) * (2 : ℝ) ^ s
    have hBase_ge : (7 / 3 : ℝ) * (m : ℝ) ≤ BaseExp := by
      have heq : BaseExp = (7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * (s : ℝ)) := by
        dsimp only [BaseExp]; ring
      have hpos : (0 : ℝ) ≤ (m : ℝ) / (6 * (s : ℝ)) := by positivity
      linarith
    have hSExp_pos : (0 : ℝ) ≤ SExp := by dsimp only [SExp]; positivity
    -- Bound 0: Diagonal + `M₂ = 0` contribution `< 7 * 2^SExp * 2^BaseExp`:
    have hM2Zero_le : ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card ≤
        2 * m * 2 ^ (2 * m) := by
      have hcard_lt : PairsM2Zero.card ≤ 2 * m * 2 ^ m := by
        refine le_of_lt (lt_of_le_of_lt (Finset.card_le_card ?_)
          (card_M2_zero_pairs_lt (by omega)))
        intro p hp
        simp only [PairsM2Zero, PairsAll, Finset.mem_filter] at hp ⊢
        exact ⟨hp.1.1, hp.2⟩
      have hH_le : ∀ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card ≤ 2 ^ m := by
        intro p _
        calc (diffSubspace m M p.1 p.2).card
            ≤ (polySpace m).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ m := card_polySpace m
      calc ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card
          ≤ ∑ _p ∈ PairsM2Zero, 2 ^ m := Finset.sum_le_sum hH_le
        _ = PairsM2Zero.card * 2 ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * m * 2 ^ m) * 2 ^ m := Nat.mul_le_mul_right _ hcard_lt
        _ = 2 * m * 2 ^ (2 * m) := by rw [mul_assoc, ← pow_add, show m + m = 2 * m by omega]
    have hB0_real : ((CollDiag.card +
          ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) ≤
        7 * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
      have hnat : CollDiag.card + ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card ≤
          (3 + 2 * m) * 2 ^ (2 * m) := by
        have hsum := Nat.add_le_add hDiag_le hM2Zero_le
        have hrhs : 3 * 2 ^ (2 * m) + 2 * m * 2 ^ (2 * m) = (3 + 2 * m) * 2 ^ (2 * m) := by ring
        omega
      have h1 : ((CollDiag.card +
            ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) ≤
          ((3 + 2 * m : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) := by exact_mod_cast hnat
      have h2 := le_of_lt (diag_plus_M2_zero_real_lt hm)
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ SExp := Real.one_le_rpow (by norm_num) hSExp_pos
      have h4 : (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ)) ≤ (2 : ℝ) ^ BaseExp :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hBase_ge
      calc ((CollDiag.card +
            ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ)
          ≤ 7 * (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ)) := le_trans h1 h2
        _ ≤ 7 * (2 : ℝ) ^ BaseExp := by linarith
        _ = 7 * 1 * (2 : ℝ) ^ BaseExp := by ring
        _ ≤ 7 * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
              have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ BaseExp := by positivity
              nlinarith
    -- Helper: `(m / (2 * s) : ℝ) ≤ m / (2 * s)`:
    have hdiv_2s_real : ((m / (2 * s) : ℕ) : ℝ) ≤ (m : ℝ) / (2 * (s : ℝ)) := by
      have hnat : 2 * s * (m / (2 * s)) ≤ m := Nat.mul_div_le m (2 * s)
      have hr : (2 : ℝ) * (s : ℝ) * ((m / (2 * s) : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hnat
      have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
      exact (le_div_iff₀ hs_pos).mpr (by linarith)
    -- Bound 1: Case 1 (`Ker = K0`) contribution `≤ 2^12 * 2^SExp * 2^BaseExp`:
    have hB1_real : ((∑ p ∈ PairsCase1, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
      have hfib1 : ∀ p ∈ PairsCase1,
          ((diffSubspace m M p.1 p.2).card : ℝ) ≤
            (2 : ℝ) ^ ((12 : ℝ) + SExp + ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)) := by
        rintro ⟨u, d⟩ hp
        simp only [PairsCase1, PairsM2Nz, PairsAll, Finset.mem_filter,
          Finset.mem_product, Finset.mem_erase] at hp
        obtain ⟨⟨⟨⟨⟨hu0, hu_m⟩, ⟨hd0, hd_m⟩⟩, hud0⟩, _⟩, hKer_eq⟩ := hp
        obtain ⟨hH_trim, hH_ker, _, _⟩ :=
          outerShiftKernel_card_and_proportionality hs hm_large hM hd_m hd0 (u := u)
        obtain ⟨_, hK0_le, _⟩ :=
          lemma_4_1_iii_inner_kernel_collapse hs hm_large hM hu_m hd_m hu0 hd0 hud0
        have hH3 : (diffSubspace m M u d).card ^ 3 ≤
            2 ^ (m + m / (2 * s) + 5 * D + 5) := by
          calc (diffSubspace m M u d).card ^ 3
              ≤ (2 ^ (2 * D) * (trimmedDiffSubspace m s M u d).card) ^ 3 :=
                  Nat.pow_le_pow_left hH_trim 3
            _ = 2 ^ (6 * D) * (trimmedDiffSubspace m s M u d).card ^ 3 := by
                  rw [mul_pow, ← pow_mul]; ring_nf
            _ ≤ 2 ^ (6 * D) * (2 ^ (m + 4 - D) * (outerShiftKernel m s M u d).card) :=
                  Nat.mul_le_mul_left _ hH_ker
            _ ≤ 2 ^ (6 * D) * (2 ^ (m + 4 - D) * 2 ^ (m / (2 * s) + 1)) := by
                  rw [hKer_eq]
                  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK0_le)
            _ = 2 ^ (m + m / (2 * s) + 5 * D + 5) := by
                  rw [← mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
        have hH3_r : ((diffSubspace m M u d).card : ℝ) ^ 3 ≤
            ((2 : ℝ) ^ ((12 : ℝ) + SExp +
              ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ))) ^ 3 := by
          have h1 : ((diffSubspace m M u d).card : ℝ) ^ 3 ≤
              (2 : ℝ) ^ ((m + m / (2 * s) + 5 * D + 5 : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            exact_mod_cast hH3
          have hrhs : ((2 : ℝ) ^ ((12 : ℝ) + SExp +
                ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ))) ^ 3 =
              (2 : ℝ) ^ (3 * ((12 : ℝ) + SExp +
                ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; push_cast; ring
          rw [hrhs]
          refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          rw [hD_def]
          push_cast
          dsimp only [SExp]
          have hmul3 : 3 * ((12 : ℝ) + (5 / 6 : ℝ) * (2 : ℝ) ^ s +
                ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)) =
              36 + (5 / 2 : ℝ) * (2 : ℝ) ^ s + (m : ℝ) + (m : ℝ) / (2 * (s : ℝ)) := by ring
          linarith [h2s_real, hdiv_2s_real, hmul3]
        exact real_le_of_cube_le (by positivity) hH3_r
      have hcard1 : (PairsCase1.card : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
        have hnat : PairsCase1.card ≤ 2 ^ (2 * m) := by
          calc PairsCase1.card
              ≤ (polySpace m ×ˢ polySpace m).card := by
                  refine Finset.card_le_card fun p hp => ?_
                  simp only [PairsCase1, PairsM2Nz, PairsAll, Finset.mem_filter,
                    Finset.mem_product, Finset.mem_erase] at hp ⊢
                  exact ⟨hp.1.1.1.1.2, hp.1.1.1.2.2⟩
            _ = 2 ^ m * 2 ^ m := by rw [Finset.card_product, card_polySpace]
            _ = 2 ^ (2 * m) := by rw [← pow_add, show m + m = 2 * m by omega]
        exact_mod_cast hnat
      rw [Nat.cast_sum]
      calc ∑ p ∈ PairsCase1, ((diffSubspace m M p.1 p.2).card : ℝ)
          ≤ ∑ _p ∈ PairsCase1,
              (2 : ℝ) ^ ((12 : ℝ) + SExp +
                ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)) :=
              Finset.sum_le_sum hfib1
        _ = (PairsCase1.card : ℝ) *
              (2 : ℝ) ^ ((12 : ℝ) + SExp +
                ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (2 * m) *
              (2 : ℝ) ^ ((12 : ℝ) + SExp +
                ((1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard1 (by positivity)
        _ = (2 : ℝ) ^ (12 : ℕ) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
              rw [← Real.rpow_natCast (2 : ℝ) (2 * m),
                ← Real.rpow_natCast (2 : ℝ) 12,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; dsimp only [BaseExp]; push_cast; ring
    -- Bound 2: Case 2 (`Ker ≠ K0`) contribution `≤ (5 * 2^11 + 17 * 2^9) * 2^SExp * 2^BaseExp`:
    let KExp (d_deg : ℕ) : ℝ :=
      ((2 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ) - (1 / 3 : ℝ) * (d_deg : ℝ) +
        (2 / 3 : ℝ) * (2 : ℝ) ^ s + 11
    let Case2Slice (d_deg : ℕ) : Finset (F2Poly × F2Poly) :=
      (padeLocus m M d_deg).filter
        (fun p => ((diffSubspace m M p.1 p.2).card : ℝ) ≤ (2 : ℝ) ^ KExp d_deg)
    have hCase2_cover : PairsCase2 ⊆
        (Finset.Icc (m / 2 + 1) (m + 3 - D)).biUnion Case2Slice := by
      rintro ⟨u, d⟩ hp
      simp only [PairsCase2, PairsM2Nz, PairsAll, Finset.mem_filter,
        Finset.mem_product, Finset.mem_erase] at hp
      obtain ⟨⟨⟨⟨⟨hu0, hu_m⟩, ⟨hd0, hd_m⟩⟩, hud0⟩, hm2⟩, hKer_ne⟩ := hp
      obtain ⟨hH_trim, hH_ker, hPQ_props, hPQ_prop⟩ :=
        outerShiftKernel_card_and_proportionality hs hm_large hM hd_m hd0 (u := u)
      obtain ⟨_, hK0_le, _⟩ :=
        lemma_4_1_iii_inner_kernel_collapse hs hm_large hM hu_m hd_m hu0 hd0 hud0
      -- Extract `w_* ∈ Ker` with `Q_* := outerShiftQ w_* ≠ 0`:
      have hex_w : ∃ w ∈ outerShiftKernel m s M u d, outerShiftQ w ≠ 0 := by
        by_contra hnot
        push Not at hnot
        apply hKer_ne
        ext w
        simp only [innerDegenerateKernel, Finset.mem_filter]
        exact ⟨fun hw => ⟨hw, hnot w hw⟩, fun hw => hw.1⟩
      rcases hex_w with ⟨w₀, hw₀, hQ₀_nz⟩
      let P₀ := outerShiftP m M u d w₀
      let Q₀ := outerShiftQ w₀
      obtain ⟨hP₀_sp, hQ₀_sp, hdvd₀⟩ := hPQ_props w₀ hw₀
      change P₀ ∈ polySpace (m + 2 - D) at hP₀_sp
      change Q₀ ∈ polySpace (m + 4 - D) at hQ₀_sp
      change Q₀ ≠ 0 at hQ₀_nz
      have hD7 : 7 ≤ D := by rw [hD_def]; have := Nat.one_le_two_pow (n := s - 1); omega
      have hQ₀_m : Q₀ ∈ polySpace m := by
        rw [mem_polySpace_iff] at hQ₀_sp ⊢
        exact lt_of_lt_of_le hQ₀_sp (Nat.cast_le.mpr (by omega))
      have hcop_u : IsCoprime u M :=
        isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hu_m hu0
      have hcop_Q₀ : IsCoprime Q₀ M :=
        isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hQ₀_m hQ₀_nz
      have hP₀_nz : P₀ ≠ 0 := by
        intro hPz
        have hdvd_uQ : M ∣ (u * Q₀ ^ 2) * 1 := by
          rw [mul_one]
          dsimp only [P₀, Q₀] at hPz ⊢
          rw [hPz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hdvd₀
          exact hdvd₀
        have hcop_uQ : IsCoprime (u * Q₀ ^ 2) M := hcop_u.mul_left hcop_Q₀.pow_left
        have hM_unit : IsUnit M :=
          isUnit_of_dvd_one (hcop_uQ.symm.dvd_of_dvd_mul_left hdvd_uQ)
        have hM1 := (isUnit_iff_eq_one M).mp hM_unit
        rw [hM1, natDegree_one] at hM_deg
        omega
      obtain ⟨A₀, B₀, hc₀_nz, hP₀_eq, hQ₀_eq, hcopAB⟩ := gcd_factor_coprime hQ₀_nz (P := P₀)
      let c₀ := EuclideanDomain.gcd P₀ Q₀
      change c₀ ≠ 0 at hc₀_nz
      change P₀ = c₀ * A₀ at hP₀_eq
      change Q₀ = c₀ * B₀ at hQ₀_eq
      have hA₀_nz : A₀ ≠ 0 := right_ne_zero_of_mul (hP₀_eq ▸ hP₀_nz)
      have hB₀_nz : B₀ ≠ 0 := right_ne_zero_of_mul (hQ₀_eq ▸ hQ₀_nz)
      have hP₀_deg := natDegree_lt_of_mem_polySpace_ne_zero hP₀_sp hP₀_nz
      have hQ₀_deg := natDegree_lt_of_mem_polySpace_ne_zero hQ₀_sp hQ₀_nz
      rw [hP₀_eq, natDegree_mul hc₀_nz hA₀_nz] at hP₀_deg
      rw [hQ₀_eq, natDegree_mul hc₀_nz hB₀_nz] at hQ₀_deg
      let d_deg := max A₀.natDegree B₀.natDegree
      have hd_hi : d_deg ≤ m + 3 - D := by dsimp only [d_deg]; omega
      have hc₀_m : c₀ ∈ polySpace m := by
        rw [mem_polySpace_iff, degree_eq_natDegree hc₀_nz]
        exact Nat.cast_lt.mpr (by omega)
      have hcop_c2 : IsCoprime (c₀ ^ 2) M :=
        (isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hc₀_m hc₀_nz).pow_left
      have hdvd_AB : M ∣ d * A₀ ^ 2 + u * B₀ ^ 2 := by
        have hrw : d * P₀ ^ 2 + u * Q₀ ^ 2 = c₀ ^ 2 * (d * A₀ ^ 2 + u * B₀ ^ 2) := by
          rw [hP₀_eq, hQ₀_eq]; ring
        dsimp only [P₀, Q₀] at hrw
        rw [hrw] at hdvd₀
        exact hcop_c2.symm.dvd_of_dvd_mul_left hdvd₀
      have hud_deg := natDegree_lt_of_mem_polySpace_ne_zero hu_m hu0
      have hdd_deg := natDegree_lt_of_mem_polySpace_ne_zero hd_m hd0
      have hd_lo : m / 2 + 1 ≤ d_deg := by
        by_contra hlt
        have hA_le : A₀.natDegree ≤ d_deg := le_max_left _ _
        have hB_le : B₀.natDegree ≤ d_deg := le_max_right _ _
        exact not_pade_low_deg hM_sh hm2 hA₀_nz
          (Or.inr (by omega)) (Or.inr (by omega)) hdvd_AB
      -- Quotient bound `|Ker| ≤ 2 ^ (m + 4 - D - d_deg) * |K0|` via `finset_f2_hom_card_le`:
      obtain ⟨h0H, hp0, _, _, hp_add⟩ :=
        diffSubspace_partner_props (by omega) hM hd_m hd0 (u := u)
      have h0H'' : (0 : F2Poly) ∈ trimmedDiffSubspace m s M u d := by
        simp only [trimmedDiffSubspace, Finset.mem_filter]
        exact ⟨h0H, zero_mem_polySpace _, by rw [hp0]; exact zero_mem_polySpace _⟩
      have h0Ker : (0 : F2Poly × F2Poly × F2Poly) ∈ outerShiftKernel m s M u d := by
        simp only [outerShiftKernel, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨h0H'', h0H'', h0H''⟩, by simp⟩
      have haddKer : ∀ x ∈ outerShiftKernel m s M u d, ∀ y ∈ outerShiftKernel m s M u d,
          x + y ∈ outerShiftKernel m s M u d := by
        intro x hx y hy
        have haddH'' : ∀ a ∈ trimmedDiffSubspace m s M u d,
            ∀ b ∈ trimmedDiffSubspace m s M u d,
            a + b ∈ trimmedDiffSubspace m s M u d := by
          intro a ha b hb
          simp only [trimmedDiffSubspace, Finset.mem_filter] at ha hb ⊢
          refine ⟨(hp_add _ ha.1 _ hb.1).1, add_mem_polySpace ha.2.1 hb.2.1, ?_⟩
          rw [(hp_add _ ha.1 _ hb.1).2]
          exact add_mem_polySpace ha.2.2 hb.2.2
        simp only [outerShiftKernel, Finset.mem_filter, Finset.mem_product] at hx hy ⊢
        refine ⟨⟨haddH'' _ hx.1.1 _ hy.1.1, haddH'' _ hx.1.2.1 _ hy.1.2.1,
          haddH'' _ hx.1.2.2 _ hy.1.2.2⟩, ?_⟩
        simp only [Prod.fst_add, Prod.snd_add]
        calc (x.1 + y.1) + X ^ 2 * (x.2.1 + y.2.1) + X ^ 4 * (x.2.2 + y.2.2)
            = (x.1 + X ^ 2 * x.2.1 + X ^ 4 * x.2.2) +
              (y.1 + X ^ 2 * y.2.1 + X ^ 4 * y.2.2) := by ring
          _ = 0 := by rw [hx.2, hy.2, add_zero]
      let ImB := (polySpace (m + 4 - D - d_deg)).image (fun c => B₀ * c)
      have hQ_in_ImB : ∀ w ∈ outerShiftKernel m s M u d, outerShiftQ w ∈ ImB := by
        intro w hw
        have hprop := hPQ_prop w hw w₀ hw₀
        change outerShiftP m M u d w * Q₀ = P₀ * outerShiftQ w at hprop
        rw [hP₀_eq, hQ₀_eq] at hprop
        have hmul_c : c₀ * (outerShiftP m M u d w * B₀) = c₀ * (A₀ * outerShiftQ w) := by
          calc c₀ * (outerShiftP m M u d w * B₀)
              = outerShiftP m M u d w * (c₀ * B₀) := by ring
            _ = (c₀ * A₀) * outerShiftQ w := hprop
            _ = c₀ * (A₀ * outerShiftQ w) := by ring
        have hrel := mul_left_cancel₀ hc₀_nz hmul_c
        have hB_dvd : B₀ ∣ outerShiftQ w :=
          hcopAB.symm.dvd_of_dvd_mul_left ⟨outerShiftP m M u d w, by rw [← hrel, mul_comm]⟩
        rcases hB_dvd with ⟨cw, hQw_eq⟩
        refine Finset.mem_image.mpr ⟨cw, ?_, hQw_eq.symm⟩
        by_cases hcw0 : cw = 0
        · rw [hcw0]; exact zero_mem_polySpace _
        · have hPw_eq : outerShiftP m M u d w = A₀ * cw := by
            rw [hQw_eq] at hrel
            have hr : outerShiftP m M u d w * B₀ = (A₀ * cw) * B₀ := by rw [hrel]; ring
            exact mul_right_cancel₀ hB₀_nz hr
          have hQw_deg := natDegree_lt_of_mem_polySpace_ne_zero
            (hPQ_props w hw).2.1 (hQw_eq ▸ mul_ne_zero hB₀_nz hcw0)
          have hPw_deg := natDegree_lt_of_mem_polySpace_ne_zero
            (hPQ_props w hw).1 (hPw_eq ▸ mul_ne_zero hA₀_nz hcw0)
          rw [hQw_eq, natDegree_mul hB₀_nz hcw0] at hQw_deg
          rw [hPw_eq, natDegree_mul hA₀_nz hcw0] at hPw_deg
          rw [mem_polySpace_iff, degree_eq_natDegree hcw0]
          have hA_le : A₀.natDegree ≤ d_deg := le_max_left _ _
          have hB_le : B₀.natDegree ≤ d_deg := le_max_right _ _
          exact Nat.cast_lt.mpr (by dsimp only [d_deg] at *; omega)
      have hKer_quot : (outerShiftKernel m s M u d).card ≤
          2 ^ (m + 4 - D - d_deg) * (innerDegenerateKernel m s M u d).card := by
        have hhom := finset_f2_hom_card_le
          (fun t : F2Poly × F2Poly × F2Poly =>
            Prod.ext (poly_add_self _) (Prod.ext (poly_add_self _) (poly_add_self _)))
          (outerShiftKernel m s M u d) ImB outerShiftQ h0Ker haddKer
          (fun x y => by unfold outerShiftQ; simp only [Prod.fst_add, Prod.snd_add]; ring)
          hQ_in_ImB
        have hImB_le : ImB.card ≤ 2 ^ (m + 4 - D - d_deg) := by
          calc ImB.card ≤ (polySpace (m + 4 - D - d_deg)).card := Finset.card_image_le
            _ = 2 ^ (m + 4 - D - d_deg) := card_polySpace _
        exact le_trans hhom (Nat.mul_le_mul_right _ hImB_le)
      have hH3 : (diffSubspace m M u d).card ^ 3 ≤
          2 ^ (2 * m + m / (2 * s) - d_deg + 4 * D + 9) := by
        calc (diffSubspace m M u d).card ^ 3
            ≤ (2 ^ (2 * D) * (trimmedDiffSubspace m s M u d).card) ^ 3 :=
                Nat.pow_le_pow_left hH_trim 3
          _ = 2 ^ (6 * D) * (trimmedDiffSubspace m s M u d).card ^ 3 := by
                rw [mul_pow, ← pow_mul]; ring_nf
          _ ≤ 2 ^ (6 * D) * (2 ^ (m + 4 - D) * (outerShiftKernel m s M u d).card) :=
                Nat.mul_le_mul_left _ hH_ker
          _ ≤ 2 ^ (6 * D) * (2 ^ (m + 4 - D) *
                (2 ^ (m + 4 - D - d_deg) * 2 ^ (m / (2 * s) + 1))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (le_trans hKer_quot (Nat.mul_le_mul_left _ hK0_le)))
          _ = 2 ^ (2 * m + m / (2 * s) - d_deg + 4 * D + 9) := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add]
                congr 1; omega
      have hH_real : ((diffSubspace m M u d).card : ℝ) ≤ (2 : ℝ) ^ KExp d_deg := by
        refine real_le_of_cube_le (by positivity) ?_
        have h1 : ((diffSubspace m M u d).card : ℝ) ^ 3 ≤
            (2 : ℝ) ^ ((2 * m + m / (2 * s) - d_deg + 4 * D + 9 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hH3
        have hrhs : ((2 : ℝ) ^ KExp d_deg) ^ 3 = (2 : ℝ) ^ (3 * KExp d_deg) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; push_cast; ring
        rw [hrhs]
        refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hsub_cast : ((2 * m + m / (2 * s) - d_deg + 4 * D + 9 : ℕ) : ℝ) =
            2 * (m : ℝ) + ((m / (2 * s) : ℕ) : ℝ) - (d_deg : ℝ) + 4 * (D : ℝ) + 9 := by
          have hle_sub : d_deg ≤ 2 * m + m / (2 * s) := by omega
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle_sub]
          push_cast; ring
        rw [hsub_cast, hD_def]
        push_cast
        dsimp only [KExp]
        have hmul3 : 3 * (((2 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ) -
              (1 / 3 : ℝ) * (d_deg : ℝ) + (2 / 3 : ℝ) * (2 : ℝ) ^ s + 11) =
            2 * (m : ℝ) + (m : ℝ) / (2 * (s : ℝ)) - (d_deg : ℝ) +
              2 * (2 : ℝ) ^ s + 33 := by ring
        linarith [h2s_real, hdiv_2s_real, hmul3]
      rw [Finset.mem_biUnion]
      refine ⟨d_deg, Finset.mem_Icc.mpr ⟨hd_lo, hd_hi⟩, ?_⟩
      simp only [Case2Slice, padeLocus, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
      exact ⟨⟨⟨⟨hu0, hu_m⟩, ⟨hd0, hd_m⟩⟩, hm2, A₀, B₀, hcopAB, rfl, hdvd_AB⟩, hH_real⟩
    -- Sum Case 2 over `d_deg ≤ ⌊2m / 3⌋` and `d_deg ≥ ⌊2m / 3⌋ + 1`:
    have hB2_real : ((∑ p ∈ PairsCase2, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) ≤
        ((5 * (2 : ℝ) ^ (11 : ℕ)) + (17 * (2 : ℝ) ^ (9 : ℕ))) *
          (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
      rw [Nat.cast_sum]
      let DomD := Finset.Icc (m / 2 + 1) (m + 3 - D)
      have hcov_sum : ∑ p ∈ PairsCase2, ((diffSubspace m M p.1 p.2).card : ℝ) ≤
          ∑ d ∈ DomD, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d := by
        calc ∑ p ∈ PairsCase2, ((diffSubspace m M p.1 p.2).card : ℝ)
            ≤ ∑ p ∈ DomD.biUnion Case2Slice, ((diffSubspace m M p.1 p.2).card : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hCase2_cover (fun _ _ _ => by positivity)
          _ ≤ ∑ d ∈ DomD, ∑ p ∈ Case2Slice d, ((diffSubspace m M p.1 p.2).card : ℝ) :=
                sum_biUnion_le_of_nonneg DomD Case2Slice _ (fun _ => by positivity)
          _ ≤ ∑ d ∈ DomD, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d := by
                refine Finset.sum_le_sum fun d _ => ?_
                calc ∑ p ∈ Case2Slice d, ((diffSubspace m M p.1 p.2).card : ℝ)
                    ≤ ∑ _p ∈ Case2Slice d, (2 : ℝ) ^ KExp d :=
                        Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
                  _ = ((Case2Slice d).card : ℝ) * (2 : ℝ) ^ KExp d := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d := by
                        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      let DomLo := DomD.filter (fun d => d ≤ (2 * m) / 3)
      let DomHi := DomD.filter (fun d => ¬ d ≤ (2 * m) / 3)
      have hsplit_D : ∑ d ∈ DomD, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d =
          ∑ d ∈ DomLo, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d +
          ∑ d ∈ DomHi, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d :=
        (Finset.sum_filter_add_sum_filter_not DomD (fun d => d ≤ (2 * m) / 3) _).symm
      have hD7 : 7 ≤ D := by rw [hD_def]; have := Nat.one_le_two_pow (n := s - 1); omega
      -- Sub-sum 1 (`d ≤ ⌊2m / 3⌋`):
      have hLo_bound : ∑ d ∈ DomLo, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d ≤
          (5 * (2 : ℝ) ^ (11 : ℕ)) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
        let r₁ : ℝ := (2 : ℝ) ^ (11 / 3 : ℝ)
        have hr₁_gt1 : 1 < r₁ := Real.one_lt_rpow (by norm_num) (by norm_num)
        have h5_le_r₁ : (5 : ℝ) ≤ r₁ := by
          refine real_le_of_cube_le (by positivity) ?_
          have hr3 : r₁ ^ 3 = (2 : ℝ) ^ (11 : ℕ) := by
            dsimp only [r₁]
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show (11 / 3 : ℝ) * (3 : ℕ) = (11 : ℕ) by norm_num, Real.rpow_natCast]
          rw [hr3]; norm_num
        have hratio₁ : 4 * (r₁ / (r₁ - 1)) ≤ 5 := by
          have hr1_pos : 0 < r₁ - 1 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hr1_pos]
          linarith
        let Pref₁ : ℝ := (2 : ℝ) ^ ((11 : ℝ) + (2 / 3 : ℝ) * (2 : ℝ) ^ s +
          ((-1 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ))
        have hterm_lo : ∀ d ∈ DomLo,
            ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d ≤ 4 * Pref₁ * r₁ ^ d := by
          intro d hd
          simp only [DomLo, DomD, Finset.mem_filter, Finset.mem_Icc] at hd
          have hpade := (thm_1_2_i_pade_ray_estimate hm hM hd.1.1 (by omega)).2.1 hd.2
          have hp_r : ((padeLocus m M d).card : ℝ) ≤ 4 * (2 : ℝ) ^ (4 * d - m) := by
            exact_mod_cast le_of_lt hpade
          have hexp_eq : (2 : ℝ) ^ (4 * d - m) * (2 : ℝ) ^ KExp d = Pref₁ * r₁ ^ d := by
            dsimp only [Pref₁, r₁, KExp]
            rw [← Real.rpow_natCast (2 : ℝ) (4 * d - m),
              ← Real.rpow_natCast ((2 : ℝ) ^ (11 / 3 : ℝ)) d,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1
            have hle_4d : m ≤ 4 * d := by omega
            rw [Nat.cast_sub hle_4d]
            push_cast; ring
          calc ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d
              ≤ (4 * (2 : ℝ) ^ (4 * d - m)) * (2 : ℝ) ^ KExp d :=
                  mul_le_mul_of_nonneg_right hp_r (by positivity)
            _ = 4 * ((2 : ℝ) ^ (4 * d - m) * (2 : ℝ) ^ KExp d) := by ring
            _ = 4 * Pref₁ * r₁ ^ d := by rw [hexp_eq]; ring
        have hsub_lo : DomLo ⊆ Finset.range ((2 * m) / 3 + 1) := by
          intro d hd
          simp only [DomLo, Finset.mem_filter, Finset.mem_range] at hd ⊢
          omega
        have hdiv3 : (((2 * m) / 3 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (m : ℝ) := by
          have hn : 3 * ((2 * m) / 3) ≤ 2 * m := Nat.mul_div_le (2 * m) 3
          have hr : (3 : ℝ) * (((2 * m) / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn
          linarith
        calc ∑ d ∈ DomLo, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d
            ≤ ∑ d ∈ DomLo, 4 * Pref₁ * r₁ ^ d := Finset.sum_le_sum hterm_lo
          _ ≤ ∑ d ∈ Finset.range ((2 * m) / 3 + 1), 4 * Pref₁ * r₁ ^ d :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun _ _ _ => by positivity)
          _ = 4 * Pref₁ * ∑ d ∈ Finset.range ((2 * m) / 3 + 1), r₁ ^ d := by
                rw [← Finset.mul_sum]
          _ ≤ 4 * Pref₁ * ((r₁ / (r₁ - 1)) * r₁ ^ ((2 * m) / 3)) :=
                mul_le_mul_of_nonneg_left (real_geom_sum_le hr₁_gt1 _) (by positivity)
          _ = (4 * (r₁ / (r₁ - 1))) * (Pref₁ * r₁ ^ ((2 * m) / 3)) := by ring
          _ ≤ 5 * (Pref₁ * r₁ ^ ((2 * m) / 3)) :=
                mul_le_mul_of_nonneg_right hratio₁ (by positivity)
          _ ≤ (5 * (2 : ℝ) ^ (11 : ℕ)) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
                have hexp_le : Pref₁ * r₁ ^ ((2 * m) / 3) ≤
                    (2 : ℝ) ^ (11 : ℕ) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
                  dsimp only [Pref₁, r₁, SExp, BaseExp]
                  rw [← Real.rpow_natCast ((2 : ℝ) ^ (11 / 3 : ℝ)),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_natCast (2 : ℝ) 11,
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                  have h2s_pos : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
                  have hm_pos : (0 : ℝ) ≤ (m : ℝ) := by positivity
                  push_cast
                  linarith
                nlinarith
      -- Sub-sum 2 (`d ≥ ⌊2m / 3⌋ + 1`):
      have hHi_bound : ∑ d ∈ DomHi, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d ≤
          (17 * (2 : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
        let r₂ : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ)
        have hr₂_gt1 : 1 < r₂ := Real.one_lt_rpow (by norm_num) (by norm_num)
        have h17_le : (17 : ℝ) ≤ 11 * r₂ := by
          refine real_le_of_cube_le (by positivity) ?_
          have hr3 : (11 * r₂) ^ 3 = 11 ^ 3 * (2 : ℝ) ^ (2 : ℕ) := by
            dsimp only [r₂]
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) 3,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          rw [hr3]; norm_num
        have hratio₂ : 6 * (r₂ / (r₂ - 1)) ≤ 17 := by
          have hr2_pos : 0 < r₂ - 1 := by linarith
          rw [mul_div_assoc', div_le_iff₀ hr2_pos]
          linarith
        let Pref₂ : ℝ := (2 : ℝ) ^ ((11 : ℝ) + (2 / 3 : ℝ) * (2 : ℝ) ^ s +
          ((5 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ))
        have hterm_hi : ∀ d ∈ DomHi,
            ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d ≤ 6 * Pref₂ * r₂ ^ d := by
          intro d hd
          simp only [DomHi, DomD, Finset.mem_filter, Finset.mem_Icc] at hd
          have hpade := (thm_1_2_i_pade_ray_estimate hm hM hd.1.1 (by omega)).2.2 (by omega)
          have hp_r : ((padeLocus m M d).card : ℝ) ≤ 6 * (2 : ℝ) ^ (m + d) := by
            exact_mod_cast le_of_lt hpade
          have hexp_eq : (2 : ℝ) ^ (m + d) * (2 : ℝ) ^ KExp d = Pref₂ * r₂ ^ d := by
            dsimp only [Pref₂, r₂, KExp]
            rw [← Real.rpow_natCast (2 : ℝ) (m + d),
              ← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)) d,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
          calc ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d
              ≤ (6 * (2 : ℝ) ^ (m + d)) * (2 : ℝ) ^ KExp d :=
                  mul_le_mul_of_nonneg_right hp_r (by positivity)
            _ = 6 * ((2 : ℝ) ^ (m + d) * (2 : ℝ) ^ KExp d) := by ring
            _ = 6 * Pref₂ * r₂ ^ d := by rw [hexp_eq]; ring
        have hsub_hi : DomHi ⊆ Finset.range ((m + 3 - D) + 1) := by
          intro d hd
          simp only [DomHi, DomD, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hd ⊢
          omega
        calc ∑ d ∈ DomHi, ((padeLocus m M d).card : ℝ) * (2 : ℝ) ^ KExp d
            ≤ ∑ d ∈ DomHi, 6 * Pref₂ * r₂ ^ d := Finset.sum_le_sum hterm_hi
          _ ≤ ∑ d ∈ Finset.range ((m + 3 - D) + 1), 6 * Pref₂ * r₂ ^ d :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun _ _ _ => by positivity)
          _ = 6 * Pref₂ * ∑ d ∈ Finset.range ((m + 3 - D) + 1), r₂ ^ d := by
                rw [← Finset.mul_sum]
          _ ≤ 6 * Pref₂ * ((r₂ / (r₂ - 1)) * r₂ ^ (m + 3 - D)) :=
                mul_le_mul_of_nonneg_left (real_geom_sum_le hr₂_gt1 _) (by positivity)
          _ = (6 * (r₂ / (r₂ - 1))) * (Pref₂ * r₂ ^ (m + 3 - D)) := by ring
          _ ≤ 17 * (Pref₂ * r₂ ^ (m + 3 - D)) :=
                mul_le_mul_of_nonneg_right hratio₂ (by positivity)
          _ ≤ (17 * (2 : ℝ) ^ (9 : ℕ)) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
                have hexp_le : Pref₂ * r₂ ^ (m + 3 - D) ≤
                    (2 : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by
                  dsimp only [Pref₂, r₂, SExp, BaseExp]
                  rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / 3 : ℝ)),
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_natCast (2 : ℝ) 9,
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                  have hsub_cast : ((m + 3 - D : ℕ) : ℝ) = (m : ℝ) + 3 - (D : ℝ) := by
                    rw [Nat.cast_sub (by omega : D ≤ m + 3)]; push_cast; ring
                  rw [hsub_cast, hD_def]
                  have h2s_pos : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
                  push_cast
                  linarith [h2s_real]
                nlinarith
      linarith [hcov_sum, hsplit_D, hLo_bound, hHi_bound]
    -- Combine Bound 0, Bound 1, and Bound 2: `7 + 2^12 + 5 * 2^11 + 17 * 2^9 = 23047 ≤ 2^15`:
    have htotal_nat : modReciprocalEnergy M Sm 4 ≤
        (CollDiag.card + ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card) +
        ∑ p ∈ PairsCase1, (diffSubspace m M p.1 p.2).card +
        ∑ p ∈ PairsCase2, (diffSubspace m M p.1 p.2).card := by
      rw [hE_eq, hColl_split]
      omega
    have htotal_r : (modReciprocalEnergy M Sm 4 : ℝ) ≤
        ((CollDiag.card + ∑ p ∈ PairsM2Zero, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) +
        ((∑ p ∈ PairsCase1, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) +
        ((∑ p ∈ PairsCase2, (diffSubspace m M p.1 p.2).card : ℕ) : ℝ) := by
      exact_mod_cast htotal_nat
    have hpref_sum : (7 : ℝ) + (2 : ℝ) ^ (12 : ℕ) +
        (5 * (2 : ℝ) ^ (11 : ℕ) + 17 * (2 : ℝ) ^ (9 : ℕ)) ≤ (2 : ℝ) ^ (15 : ℝ) := by
      norm_num
    have h2_15 : (2 : ℝ) ^ (15 : ℝ) * (2 : ℝ) ^ SExp = (2 : ℝ) ^ ((15 : ℝ) + SExp) :=
      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 15 SExp).symm
    have hpos_prod : (0 : ℝ) ≤ (2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp := by positivity
    calc (modReciprocalEnergy M Sm 4 : ℝ)
        ≤ (7 + (2 : ℝ) ^ (12 : ℕ) + (5 * (2 : ℝ) ^ (11 : ℕ) + 17 * (2 : ℝ) ^ (9 : ℕ))) *
            ((2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp) := by
              nlinarith [htotal_r, hB0_real, hB1_real, hB2_real]
      _ ≤ (2 : ℝ) ^ (15 : ℝ) * ((2 : ℝ) ^ SExp * (2 : ℝ) ^ BaseExp) :=
            mul_le_mul_of_nonneg_right hpref_sum hpos_prod
      _ = (2 : ℝ) ^ ((15 : ℝ) + SExp) * (2 : ℝ) ^ BaseExp := by
            rw [← mul_assoc, h2_15]
  · -- Small-`m` regime `2 ≤ m ≤ D_s + 3 = 2^{s - 1} + 9`:
    have hm_le : m ≤ D + 3 := by omega
    let Coll := (Fintype.piFinset (fun _ : Fin 4 => Sm)).filter
      (fun z => M ∣ ∑ i : Fin 4, modInv (z i) M)
    have hColl_le : Coll.card ≤ 2 ^ (3 * m) := by
      let Tri := Sm ×ˢ (Sm ×ˢ Sm)
      have hinj : Coll.card ≤ Tri.card := by
        refine Finset.card_le_card_of_injOn (fun z => (z 0, (z 1, z 2))) ?_ ?_
        · intro z hz
          simp only [Coll, Tri, Finset.mem_coe, Finset.mem_filter,
            Fintype.mem_piFinset, Finset.mem_product] at hz ⊢
          exact ⟨hz.1 0, hz.1 1, hz.1 2⟩
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Coll, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hz₁ hz₂
          dsimp only at heq
          have h0 : z₁ 0 = z₂ 0 := (Prod.mk.inj heq).1
          have h1 : z₁ 1 = z₂ 1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have h2 : z₁ 2 = z₂ 2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
          have hc1 : M ∣ modInv (z₁ 0) M + modInv (z₁ 1) M + modInv (z₁ 2) M + modInv (z₁ 3) M := by
            simpa only [Fin.sum_univ_four] using hz₁.2
          have hc2 : M ∣ modInv (z₂ 0) M + modInv (z₂ 1) M + modInv (z₂ 2) M + modInv (z₂ 3) M := by
            simpa only [Fin.sum_univ_four] using hz₂.2
          rw [← h0, ← h1, ← h2] at hc2
          have hdiff := dvd_add hc1 hc2
          have halg : (modInv (z₁ 0) M + modInv (z₁ 1) M + modInv (z₁ 2) M + modInv (z₁ 3) M) +
              (modInv (z₁ 0) M + modInv (z₁ 1) M + modInv (z₁ 2) M + modInv (z₂ 3) M) =
              modInv (z₁ 3) M + modInv (z₂ 3) M +
              (modInv (z₁ 0) M + modInv (z₁ 0) M) +
              (modInv (z₁ 1) M + modInv (z₁ 1) M) +
              (modInv (z₁ 2) M + modInv (z₁ 2) M) := by ring
          rw [halg, poly_add_self, poly_add_self, poly_add_self,
            add_zero, add_zero, add_zero] at hdiff
          have h3 : z₁ 3 = z₂ 3 :=
            eq_of_modInv_congr_monicShell (by omega) (le_refl m) hM_sh
              (hz₁.1 3) (hz₂.1 3) hdiff
          funext i; fin_cases i
          · exact h0
          · exact h1
          · exact h2
          · exact h3
      have hSm_le : Sm.card ≤ 2 ^ m := by
        calc Sm.card ≤ (monicShell m).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ m := card_monicShell m
      calc Coll.card ≤ Tri.card := hinj
        _ = Sm.card * (Sm.card * Sm.card) := by simp only [Tri, Finset.card_product]
        _ ≤ 2 ^ m * (2 ^ m * 2 ^ m) :=
            Nat.mul_le_mul hSm_le (Nat.mul_le_mul hSm_le hSm_le)
        _ = 2 ^ (3 * m) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hE_r : (modReciprocalEnergy M Sm 4 : ℝ) ≤ (2 : ℝ) ^ (3 * (m : ℝ)) := by
      have h1 : (modReciprocalEnergy M Sm 4 : ℝ) ≤ (2 : ℝ) ^ (3 * m) := by
        exact_mod_cast hColl_le
      rw [← Real.rpow_natCast (2 : ℝ) (3 * m), Nat.cast_mul, Nat.cast_ofNat] at h1
      exact h1
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine le_trans hE_r (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hm_r : (m : ℝ) ≤ (2 : ℝ) ^ (s - 1) + 9 := by
      have h1 : (m : ℝ) ≤ ((D + 3 : ℕ) : ℝ) := by exact_mod_cast hm_le
      rw [hD_def] at h1
      push_cast at h1
      linarith
    have hpos_div : (0 : ℝ) ≤ (m : ℝ) / (6 * (s : ℝ)) := by positivity
    have h2s_pos : (0 : ℝ) ≤ (2 : ℝ) ^ s := by positivity
    have hmul_m : ((7 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ) =
        (7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * (s : ℝ)) := by ring
    linarith [h2s_real, hmul_m]

open Classical in
/-- **Lower-Shell Unit-Scaling Invariance (Remark after Theorem 1.2):**
For `m ≥ 2`, `1 ≤ m' ≤ m`, `M` a balanced semiprime or inert prime modulus, and
`S' ⊆ coprimeMonicShell m' M`, multiplying by the unit `T^{m - m'}` embeds `S'` into
`coprimeMonicShell m M` while preserving `modReciprocalEnergy M · 4`. -/
theorem lower_shell_unit_scaling_energy_le {m m' : ℕ} {M : F2Poly}
    (hm : 2 ≤ m) (hm'1 : 1 ≤ m') (hm'm : m' ≤ m)
    (hM : IsSemiprimeOrInertModulus m M)
    (S' : Finset F2Poly) (hS' : S' ⊆ coprimeMonicShell m' M) :
    let c := (X : F2Poly) ^ (m - m')
    S'.image (fun x => c * x) ⊆ coprimeMonicShell m M ∧
    modReciprocalEnergy M S' 4 = modReciprocalEnergy M (S'.image (fun x => c * x)) 4 ∧
    modReciprocalEnergy M S' 4 ≤ modReciprocalEnergy M (coprimeMonicShell m M) 4 := by
  intro c
  have _ := hm'1
  obtain ⟨hM_sh, hM_min, _, _⟩ := semiprimeOrInert_properties (by omega) hM
  obtain ⟨_, hM_deg⟩ := mem_monicShell_iff.mp hM_sh
  have hM1 : 1 ≤ M.natDegree := by omega
  have hX_m : (X : F2Poly) ∈ polySpace m := by
    rw [mem_polySpace_iff, degree_X]
    exact Nat.cast_lt.mpr hm
  have hcop_c : IsCoprime c M :=
    (isCoprime_of_mem_polySpace_ne_zero (by omega) hM_min hX_m X_ne_zero).pow_left
  have hc_nz : c ≠ 0 := pow_ne_zero (m - m') X_ne_zero
  have himg_sub : S'.image (fun x => c * x) ⊆ coprimeMonicShell m M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
    obtain ⟨hx_sh, hx_cop⟩ := mem_coprimeMonicShell_iff.mp (hS' hxS)
    obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx_sh
    rw [mem_coprimeMonicShell_iff, mem_monicShell_iff]
    refine ⟨⟨(monic_X_pow (m - m')).mul hx_mon, ?_⟩, hcop_c.mul_left hx_cop⟩
    rw [natDegree_mul hc_nz hx_mon.ne_zero, natDegree_X_pow, hx_deg]
    omega
  let cinv := modInv c M
  have hcop_cinv : IsCoprime cinv M := isCoprime_modInv hM1 hcop_c
  have hdvd_c : M ∣ c * cinv + 1 := dvd_mul_modInv_add_one hM1 hcop_c
  have hinv_mul : ∀ x ∈ S', M ∣ modInv (c * x) M + cinv * modInv x M := by
    intro x hxS
    have hx_cop : IsCoprime x M := (mem_coprimeMonicShell_iff.mp (hS' hxS)).2
    have hcx_cop : IsCoprime (c * x) M := hcop_c.mul_left hx_cop
    have hdvd_x : M ∣ x * modInv x M + 1 := dvd_mul_modInv_add_one hM1 hx_cop
    have hdvd_cx : M ∣ (c * x) * modInv (c * x) M + 1 := dvd_mul_modInv_add_one hM1 hcx_cop
    have hdvd_prod : M ∣ (c * x) * (cinv * modInv x M) + 1 := by
      have hs := dvd_add (dvd_mul_of_dvd_right hdvd_x (c * cinv)) hdvd_c
      have halg : (c * cinv) * (x * modInv x M + 1) + (c * cinv + 1) =
          (c * x) * (cinv * modInv x M) + 1 + (c * cinv + c * cinv) := by ring
      rwa [halg, poly_add_self, add_zero] at hs
    have hdiff := dvd_add hdvd_cx hdvd_prod
    have halg2 : ((c * x) * modInv (c * x) M + 1) + ((c * x) * (cinv * modInv x M) + 1) =
        (c * x) * (modInv (c * x) M + cinv * modInv x M) + (1 + 1) := by ring
    rw [halg2, poly_add_self, add_zero] at hdiff
    exact hcx_cop.symm.dvd_of_dvd_mul_left hdiff
  have henergy_eq : modReciprocalEnergy M S' 4 =
      modReciprocalEnergy M (S'.image (fun x => c * x)) 4 := by
    unfold modReciprocalEnergy
    refine Finset.card_bij (fun z _ => fun i => c * z i) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz ⊢
      refine ⟨fun i => Finset.mem_image.mpr ⟨z i, hz.1 i, rfl⟩, ?_⟩
      have hd0 := hinv_mul (z 0) (hz.1 0)
      have hd1 := hinv_mul (z 1) (hz.1 1)
      have hd2 := hinv_mul (z 2) (hz.1 2)
      have hd3 := hinv_mul (z 3) (hz.1 3)
      have hs4 := dvd_add (dvd_add (dvd_add hd0 hd1) hd2) hd3
      rw [Fin.sum_univ_four]
      have hz4 : M ∣ modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M := by
        simpa only [Fin.sum_univ_four] using hz.2
      have hcz4 := dvd_mul_of_dvd_right hz4 cinv
      have htot := dvd_add hs4 hcz4
      have halg : (((modInv (c * z 0) M + cinv * modInv (z 0) M) +
            (modInv (c * z 1) M + cinv * modInv (z 1) M)) +
          (modInv (c * z 2) M + cinv * modInv (z 2) M) +
          (modInv (c * z 3) M + cinv * modInv (z 3) M)) +
          cinv * (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M) =
          (modInv (c * z 0) M + modInv (c * z 1) M + modInv (c * z 2) M + modInv (c * z 3) M) +
          (cinv * (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M) +
           cinv * (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M)) := by ring
      rwa [halg, poly_add_self, add_zero] at htot
    · intro z₁ _ z₂ _ heq
      funext i
      exact mul_left_cancel₀ hc_nz (congrFun heq i)
    · intro w hw
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at hw
      have hex_i : ∀ i : Fin 4, ∃ x ∈ S', c * x = w i :=
        fun i => Finset.mem_image.mp (hw.1 i)
      let z : Fin 4 → F2Poly := fun i => Classical.choose (hex_i i)
      have hz_mem : ∀ i, z i ∈ S' := fun i => (Classical.choose_spec (hex_i i)).1
      have hz_eq : ∀ i, c * z i = w i := fun i => (Classical.choose_spec (hex_i i)).2
      refine ⟨z, ?_, funext hz_eq⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨hz_mem, ?_⟩
      have hd0 := hinv_mul (z 0) (hz_mem 0)
      have hd1 := hinv_mul (z 1) (hz_mem 1)
      have hd2 := hinv_mul (z 2) (hz_mem 2)
      have hd3 := hinv_mul (z 3) (hz_mem 3)
      have hs4 := dvd_add (dvd_add (dvd_add hd0 hd1) hd2) hd3
      have hw4 : M ∣ modInv (c * z 0) M + modInv (c * z 1) M +
          modInv (c * z 2) M + modInv (c * z 3) M := by
        have h := hw.2
        rw [Fin.sum_univ_four, ← hz_eq 0, ← hz_eq 1, ← hz_eq 2, ← hz_eq 3] at h
        exact h
      have htot := dvd_add hs4 hw4
      let SumC := modInv (c * z 0) M + modInv (c * z 1) M +
        modInv (c * z 2) M + modInv (c * z 3) M
      have halg : (((modInv (c * z 0) M + cinv * modInv (z 0) M) +
            (modInv (c * z 1) M + cinv * modInv (z 1) M)) +
          (modInv (c * z 2) M + cinv * modInv (z 2) M) +
          (modInv (c * z 3) M + cinv * modInv (z 3) M)) + SumC =
          cinv * (modInv (z 0) M + modInv (z 1) M + modInv (z 2) M + modInv (z 3) M) +
          (SumC + SumC) := by dsimp only [SumC]; ring
      rw [halg, poly_add_self, add_zero] at htot
      rw [Fin.sum_univ_four]
      exact hcop_cinv.symm.dvd_of_dvd_mul_left htot
  have hle := (thm_1_2_ii_semiprime_inert_power_saving hm (le_refl 1) hM _ himg_sub).1
  exact ⟨himg_sub, henergy_eq, henergy_eq.trans_le hle⟩

private theorem logb_two_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h1
    linarith
  have hlog2_hi : Real.log 2 ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let v := x ^ (1 / 4 : ℝ)
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hx _
  have hv_log : Real.log v = (1 / 4 : ℝ) * Real.log x := by
    dsimp only [v]
    rw [Real.log_rpow hx]
  have hsub := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < v / 2)
  rw [Real.log_div (ne_of_gt hv_pos) (by norm_num), hv_log] at hsub
  have hlogx : Real.log x ≤ 2 * v := by linarith
  unfold Real.logb
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  by_cases hlogx_nn : 0 ≤ Real.log x
  · calc Real.log x ≤ 2 * v := hlogx
      _ = (4 * v) * (1 / 2) := by ring
      _ ≤ (4 * v) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_lo (by positivity)
  · have hpos_rhs : 0 ≤ 4 * v * Real.log 2 := by positivity
    linarith

open Classical in
/-- **Theorem 1.2(iii) (`thm:semiprime-inert`, Equations (1.12)–(1.13)):**
Optimal-`s` unified `7/3` bounds on balanced semiprime and inert prime moduli:
1. **Equation (1.12):** For all `m ≥ 2`,
   `E_{+, 4}^{mod M}(ℳ_m'̄) ≤ 2^{15} · 2^{(7/3) m + m / (3 log₂ m) + (5/3) √m}`;
2. **Equation (1.13):** There exists an explicit absolute constant `C > 0` (`C = 1700`) such that
   for all `m ≥ 16`,
   `E_{+, 4}^{mod M}(ℳ_m'̄) ≤ 2^{(7/3) m + m / (6 log₂ m) + C · m log₂(log₂ m) / (log₂ m)^2}`. -/
theorem thm_1_2_iii_optimal_s_unified_bounds :
    (∀ {m : ℕ} {M : F2Poly}, 2 ≤ m → IsSemiprimeOrInertModulus m M →
      (modReciprocalEnergy M (coprimeMonicShell m M) 4 : ℝ) ≤
        (2 : ℝ) ^ (15 : ℝ) *
          (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (3 * Real.logb 2 (m : ℝ)) +
            (5 / 3 : ℝ) * Real.sqrt (m : ℝ))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {M : F2Poly}, 16 ≤ m → IsSemiprimeOrInertModulus m M →
      (modReciprocalEnergy M (coprimeMonicShell m M) 4 : ℝ) ≤
        (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * Real.logb 2 (m : ℝ)) +
          C * ((m : ℝ) * Real.logb 2 (Real.logb 2 (m : ℝ)) / (Real.logb 2 (m : ℝ)) ^ 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_bound : ∀ {m : ℕ} {M : F2Poly}, 2 ≤ m → IsSemiprimeOrInertModulus m M →
      (modReciprocalEnergy M (coprimeMonicShell m M) 4 : ℝ) ≤
        (2 : ℝ) ^ (15 : ℝ) *
          (2 : ℝ) ^ ((7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (3 * Real.logb 2 (m : ℝ)) +
            (5 / 3 : ℝ) * Real.sqrt (m : ℝ)) := by
    intro m M hm hM
    let L := Real.logb 2 (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hL_ge1 : 1 ≤ L := by
      dsimp only [L]; unfold Real.logb
      rw [one_le_div hlog2_pos]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    let s := Nat.ceil (L / 2)
    have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (by linarith)
    have hs_lo : L / 2 ≤ (s : ℝ) := Nat.le_ceil (L / 2)
    have hs_hi : (s : ℝ) ≤ L / 2 + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
    have hdiv_s : (m : ℝ) / (6 * (s : ℝ)) ≤ (m : ℝ) / (3 * L) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h2_L2 : (2 : ℝ) ^ (L / 2) = Real.sqrt (m : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm_pos]
      congr 1
      dsimp only [L]; unfold Real.logb
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      field_simp [hne]
    have h2s_le : (2 : ℝ) ^ s ≤ 2 * Real.sqrt (m : ℝ) := by
      calc (2 : ℝ) ^ s = (2 : ℝ) ^ (s : ℝ) := (Real.rpow_natCast 2 s).symm
        _ ≤ (2 : ℝ) ^ (L / 2 + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_hi
        _ = (2 : ℝ) ^ (L / 2) * (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_add (by norm_num : (0 : ℝ) < 2) (L / 2) 1
        _ = 2 * Real.sqrt (m : ℝ) := by rw [h2_L2, Real.rpow_one]; ring
    have hbase := (thm_1_2_ii_semiprime_inert_power_saving hm hs1 hM
      (coprimeMonicShell m M) (Finset.Subset.refl _)).2.2
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hbase ⊢
    refine le_trans hbase (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hmul_eq : ((7 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ) =
        (7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * (s : ℝ)) := by ring
    linarith
  refine ⟨hsqrt_bound, 1700, by norm_num, ?_⟩
  intro m M hm16 hM
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm16_r : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
  let L := Real.logb 2 (m : ℝ)
  let LL := Real.logb 2 L
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]; unfold Real.logb
    rw [le_div_iff₀ hlog2_pos]
    have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h16, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 16) hm16_r]
  have hLL_ge2 : 2 ≤ LL := by
    dsimp only [LL]; unfold Real.logb
    rw [le_div_iff₀ hlog2_pos]
    have h4_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) hL_ge4]
  have hL2_le_4m : L ^ 2 ≤ 4 * (m : ℝ) := by
    have hL_q := logb_two_le_four_rpow_quarter hm_pos
    let v := (m : ℝ) ^ (1 / 4 : ℝ)
    change L ≤ 4 * v at hL_q
    have hv4 : v ^ 4 = (m : ℝ) := by
      dsimp only [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ)),
        show (1 / 4 : ℝ) * (4 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
    have hv_ge2 : (2 : ℝ) ≤ v := by
      have h2_eq : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h16, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
      rw [h2_eq]
      exact Real.rpow_le_rpow (by norm_num) hm16_r (by norm_num)
    have hL2 : L ^ 2 ≤ (4 * v) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hL_q 2
    have hv2 : 4 ≤ v ^ 2 := by nlinarith
    nlinarith
  by_cases hL_small : L ≤ 4 * LL
  · -- Bounded-`L` regime `4 ≤ L ≤ 4 * LL` (implies `L < 41`):
    have hL_lt41 : L ≤ 41 := by
      have hLL_q := logb_two_le_four_rpow_quarter (by linarith : (0 : ℝ) < L)
      let w := L ^ (1 / 4 : ℝ)
      change LL ≤ 4 * w at hLL_q
      have hw_pos : 0 ≤ w := Real.rpow_nonneg (by linarith) _
      have hw4 : w ^ 4 = L := by
        dsimp only [w]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ L),
          show (1 / 4 : ℝ) * (4 : ℕ) = (1 : ℝ) by norm_num, Real.rpow_one]
      have hL_le16w : L ≤ 16 * w := by linarith
      have hL4 : L ^ 4 ≤ (16 * w) ^ 4 := pow_le_pow_left₀ (by linarith) hL_le16w 4
      have hrw4 : (16 * w) ^ 4 = 65536 * L := by
        rw [mul_pow, hw4]; norm_num
      rw [hrw4] at hL4
      have hL3 : L ^ 3 ≤ 41 ^ 3 := by nlinarith
      exact real_le_of_cube_le (by norm_num) hL3
    have hL2_1681 : L ^ 2 ≤ 1681 := by
      have h := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ L) hL_lt41 2
      linarith
    have hm_le_err : (m : ℝ) ≤ (1681 / 2 : ℝ) * ((m : ℝ) * LL / L ^ 2) := by
      have hL2_pos : 0 < L ^ 2 := by positivity
      rw [mul_div_assoc', le_div_iff₀ hL2_pos]
      nlinarith
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) / 4 := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hge4 : 4 ≤ Real.sqrt (m : ℝ) := by
        have h4 : (4 : ℝ) = Real.sqrt 16 := by norm_num
        rw [h4]; exact Real.sqrt_le_sqrt hm16_r
      nlinarith
    have hdiv_3L : (m : ℝ) / (3 * L) ≤ (m : ℝ) / (6 * L) + (m : ℝ) / 24 := by
      have hhalf : (m : ℝ) / (3 * L) = (m : ℝ) / (6 * L) + (m : ℝ) / (6 * L) := by ring
      have h24 : (m : ℝ) / (6 * L) ≤ (m : ℝ) / 24 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    have h12 := hsqrt_bound hm2 hM
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h12
    refine le_trans h12 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    change (15 : ℝ) + ((7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (3 * L) +
        (5 / 3 : ℝ) * Real.sqrt (m : ℝ)) ≤
      (7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * L) + 1700 * ((m : ℝ) * LL / L ^ 2)
    have hpos_err : 0 ≤ (m : ℝ) * LL / L ^ 2 := by positivity
    linarith
  · -- Large-`L` regime `4 * LL < L`:
    have hL_gt : 4 * LL < L := not_le.mp hL_small
    let s := Nat.ceil (L - 2 * LL)
    have harg_gt4 : 4 < L - 2 * LL := by linarith
    have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (by linarith)
    have hs_lo : L - 2 * LL ≤ (s : ℝ) := Nat.le_ceil (L - 2 * LL)
    have hs_hi : (s : ℝ) ≤ L - 2 * LL + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by linarith))
    have hs_gt_half : L / 2 < (s : ℝ) := by linarith
    have hdiv_diff : (m : ℝ) / (6 * (s : ℝ)) ≤
        (m : ℝ) / (6 * L) + (2 / 3 : ℝ) * ((m : ℝ) * LL / L ^ 2) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
      have hL_pos : (0 : ℝ) < L := by linarith
      have hdiff_eq : (m : ℝ) / (6 * (s : ℝ)) - (m : ℝ) / (6 * L) =
          ((m : ℝ) * (L - (s : ℝ))) / (6 * (s : ℝ) * L) := by
        have hs6 : 6 * (s : ℝ) ≠ 0 := by positivity
        have hL6 : 6 * L ≠ 0 := by positivity
        field_simp [hs6, hL6]
      have hstep : ((m : ℝ) * (L - (s : ℝ))) / (6 * (s : ℝ) * L) ≤
          ((m : ℝ) * (2 * LL)) / (3 * L ^ 2) := by
        by_cases hLs : L - (s : ℝ) ≤ 0
        · have hneg : ((m : ℝ) * (L - (s : ℝ))) / (6 * (s : ℝ) * L) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hLs)
              (by positivity)
          have hpos : 0 ≤ ((m : ℝ) * (2 * LL)) / (3 * L ^ 2) := by positivity
          linarith
        · have hLs_pos : 0 < L - (s : ℝ) := not_le.mp hLs
          have hnum : (m : ℝ) * (L - (s : ℝ)) ≤ (m : ℝ) * (2 * LL) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hden : 3 * L ^ 2 ≤ 6 * (s : ℝ) * L := by nlinarith
          calc ((m : ℝ) * (L - (s : ℝ))) / (6 * (s : ℝ) * L)
              ≤ ((m : ℝ) * (L - (s : ℝ))) / (3 * L ^ 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ ≤ ((m : ℝ) * (2 * LL)) / (3 * L ^ 2) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
      have hrhs_eq : ((m : ℝ) * (2 * LL)) / (3 * L ^ 2) =
          (2 / 3 : ℝ) * ((m : ℝ) * LL / L ^ 2) := by ring
      linarith
    have h2_opt : (2 : ℝ) ^ (L - 2 * LL) = (m : ℝ) / L ^ 2 := by
      have hL_pos : 0 < L := by linarith
      have hmL_pos : 0 < (m : ℝ) / L ^ 2 := by positivity
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hmL_pos]
      congr 1
      rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt (pow_pos hL_pos 2)), Real.log_pow]
      dsimp only [L, LL]; unfold Real.logb
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
      field_simp [hne]
      ring
    have h2s_le : (2 : ℝ) ^ s ≤ 2 * ((m : ℝ) / L ^ 2) := by
      calc (2 : ℝ) ^ s = (2 : ℝ) ^ (s : ℝ) := (Real.rpow_natCast 2 s).symm
        _ ≤ (2 : ℝ) ^ (L - 2 * LL + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_hi
        _ = (2 : ℝ) ^ (L - 2 * LL) * (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_add (by norm_num : (0 : ℝ) < 2) (L - 2 * LL) 1
        _ = 2 * ((m : ℝ) / L ^ 2) := by rw [h2_opt, Real.rpow_one]; ring
    have h1_le_mL2 : (1 : ℝ) ≤ 4 * ((m : ℝ) / L ^ 2) := by
      have hL2_pos : 0 < L ^ 2 := by positivity
      rw [mul_div_assoc', one_le_div hL2_pos]
      exact hL2_le_4m
    have hmL2_le_err : (m : ℝ) / L ^ 2 ≤ (1 / 2 : ℝ) * ((m : ℝ) * LL / L ^ 2) := by
      have hL2_pos : 0 < L ^ 2 := by positivity
      have h1 : (m : ℝ) * 2 ≤ (m : ℝ) * LL :=
        mul_le_mul_of_nonneg_left hLL_ge2 (by positivity)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hL2_pos)
      have h2' : 2 * ((m : ℝ) / L ^ 2) = ((m : ℝ) * 2) / L ^ 2 := by ring
      linarith
    have hbase := (thm_1_2_ii_semiprime_inert_power_saving hm2 hs1 hM
      (coprimeMonicShell m M) (Finset.Subset.refl _)).2.2
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hbase
    refine le_trans hbase (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hmul_eq : ((7 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ) =
        (7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * (s : ℝ)) := by ring
    change (15 : ℝ) + (5 / 6 : ℝ) * (2 : ℝ) ^ s +
        ((7 / 3 : ℝ) + 1 / (6 * (s : ℝ))) * (m : ℝ) ≤
      (7 / 3 : ℝ) * (m : ℝ) + (m : ℝ) / (6 * L) + 1700 * ((m : ℝ) * LL / L ^ 2)
    have hpos_err : 0 ≤ (m : ℝ) * LL / L ^ 2 := by positivity
    linarith

end F2CriticalReciprocalEnergy

