module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic

/-!
# Preliminaries on `𝔽₂[T]`, Residue Characters, and Half-Degree CRT Collapse

This module formalizes Section 1.2 and Section 2.1 of
*Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the Quarter-Root Threshold and
Characteristic-2 Structural Identities*, including:

* Basic characteristic-2 polynomial arithmetic on `F2Poly := (ZMod 2)[X]`:
  `poly_add_self`, `poly_sub_eq_add`, `poly_add_sq`, `monic_iff_ne_zero`, `isUnit_iff_eq_one`.
* Finite degree shells `polySpace d` (`𝒫_{< d}`), `monicShell d` (`ℳ_d`), `primeShell d` (`𝒫_d`),
  and ultrametric boxes `ultrametricBox c d` (`c + 𝒫_{< d}`).
* Polynomial Möbius function `polyMu : F2Poly → ℤ` and its multiplicativity / squarefree properties.
* Residue at infinity `resInf f M` (`Res_∞(f / M)`), canonical additive character `psi M f`,
  modular inverse `modInv x M` (`x̄_M`), and complete character orthogonality (Equation (2.1)).
* Definitions of the incomplete Kloosterman sums `S^{(m)}(M; a; G₀)`, `S_μ^{(m)}(M; a; G₀)`,
  `S_aff(M; a, w₀)`, `S_prime(M; a)`, and `B_II(M; a; k)`.
* **Lemma 2.1** (`lemma_2_1_two_modulus_reciprocity` and `lemma_2_1_crt_dual_field_collapse`):
  two-modulus partial-fraction reciprocity and half-degree CRT dual-field collapse.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-- The binary base field `𝔽₂ = ZMod 2`. -/
abbrev F2 := ZMod 2

/-- The univariate polynomial ring `𝒜 = 𝔽₂[T]`. -/
abbrev F2Poly := Polynomial F2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Basic Characteristic-2 Arithmetic on `𝔽₂` and `𝔽₂[T]` -/

theorem f2_eq_zero_or_one (c : F2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

theorem f2_ne_zero_iff_eq_one (c : F2) : c ≠ 0 ↔ c = 1 := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> simp

theorem f2_add_self (c : F2) : c + c = 0 := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> rfl

theorem f2_neg_eq_self (c : F2) : -c = c := by
  rcases f2_eq_zero_or_one c with rfl | rfl <;> rfl

theorem f2_sub_eq_add (a b : F2) : a - b = a + b := by
  rw [sub_eq_add_neg, f2_neg_eq_self]

theorem poly_add_self (f : F2Poly) : f + f = 0 := by
  ext n
  simp [f2_add_self]

theorem poly_neg_eq_self (f : F2Poly) : -f = f := by
  ext n
  rw [coeff_neg, f2_neg_eq_self]

theorem poly_sub_eq_add (f g : F2Poly) : f - g = f + g := by
  rw [sub_eq_add_neg, poly_neg_eq_self]

theorem poly_add_cancel_left (f g : F2Poly) : f + (f + g) = g := by
  rw [← add_assoc, poly_add_self, zero_add]

theorem poly_add_cancel_right (f g : F2Poly) : (f + g) + g = f := by
  rw [add_assoc, poly_add_self, add_zero]

theorem poly_add_eq_zero_iff (f g : F2Poly) : f + g = 0 ↔ f = g := by
  constructor
  · intro h
    have h1 : (f + g) + g = 0 + g := congrArg (· + g) h
    simpa [poly_add_cancel_right] using h1
  · rintro rfl
    exact poly_add_self f

/-- Characteristic-2 Frobenius linearity `(f + g)^2 = f^2 + g^2` on `𝔽₂[T]`. -/
theorem poly_add_sq (f g : F2Poly) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h, poly_add_self, add_zero]

/-- In `𝔽₂[T]`, every nonzero polynomial is automatically monic because `𝔽₂ˣ = {1}`. -/
theorem monic_iff_ne_zero (f : F2Poly) : f.Monic ↔ f ≠ 0 := by
  constructor
  · exact Monic.ne_zero
  · intro hf
    rw [Monic.def, ← f2_ne_zero_iff_eq_one]
    exact leadingCoeff_ne_zero.mpr hf

theorem monic_of_ne_zero {f : F2Poly} (hf : f ≠ 0) : f.Monic :=
  (monic_iff_ne_zero f).mpr hf

/-- The group of units of `𝔽₂[T]` is trivial: `𝒜ˣ = {1}`. -/
theorem isUnit_iff_eq_one (f : F2Poly) : IsUnit f ↔ f = 1 := by
  rw [Polynomial.isUnit_iff]
  constructor
  · rintro ⟨c, hc, hcf⟩
    have hc1 : c = 1 := (f2_ne_zero_iff_eq_one c).mp hc.ne_zero
    rw [← hcf, hc1, C_1]
  · rintro rfl
    exact ⟨1, isUnit_one, by simp⟩

theorem associated_iff_eq {f g : F2Poly} : Associated f g ↔ f = g := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : F2Poly) = 1 := (isUnit_iff_eq_one (u : F2Poly)).mp u.isUnit
    rw [hu, mul_one]
  · rintro rfl
    exact Associated.refl f

open Classical in
theorem normalize_eq_self (f : F2Poly) : normalize f = f :=
  associated_iff_eq.mp (normalize_associated f)

/-! ## Finite Shells `𝒫_{< d}`, `ℳ_d`, `𝒫_d`, and Ultrametric Boxes -/

open Classical in
/-- The `𝔽₂`-vector space `𝒫_{< d} = {u ∈ 𝔽₂[T] : deg u < d}` of cardinality `2^d`. -/
noncomputable def polySpace : ℕ → Finset F2Poly
  | 0 => {0}
  | d + 1 => polySpace d ∪ (polySpace d).image (fun u => X ^ d + u)

open Classical in
/-- The degree-`d` monic shell `ℳ_d = {T^d + u : deg u < d}` of cardinality `2^d`. -/
noncomputable def monicShell (d : ℕ) : Finset F2Poly :=
  (polySpace d).image (fun u => X ^ d + u)

open Classical in
/-- The set `𝒫_d = {P ∈ ℳ_d : P irreducible}` of monic irreducibles of degree `d`. -/
noncomputable def primeShell (d : ℕ) : Finset F2Poly :=
  (monicShell d).filter Irreducible

open Classical in
/-- The ultrametric box `c + 𝒫_{< d}` centered at `c ∈ 𝔽₂[T]`. -/
noncomputable def ultrametricBox (c : F2Poly) (d : ℕ) : Finset F2Poly :=
  (polySpace d).image (fun u => c + u)

open Classical in
/-- Polynomial norm `|f| = 2^{deg f}` (with `|0| = 0`). -/
noncomputable def polyNorm (f : F2Poly) : ℕ :=
  if f = 0 then 0 else 2 ^ f.natDegree

open Classical in
theorem mem_polySpace_iff {d : ℕ} {f : F2Poly} :
    f ∈ polySpace d ↔ f.degree < (d : WithBot ℕ) := by
  induction d generalizing f with
  | zero =>
    simp only [polySpace, Finset.mem_singleton, Nat.cast_zero]
    constructor
    · rintro rfl; simp
    · intro h
      by_contra hf
      have h0 : (0 : WithBot ℕ) ≤ f.degree := Polynomial.zero_le_degree_iff.mpr hf
      exact not_lt_of_ge h0 h
  | succ d ih =>
    simp only [polySpace, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact lt_trans (ih.mp h) (by exact_mod_cast Nat.lt_succ_self d)
      · have hu' : u.degree < (d : WithBot ℕ) := ih.mp hu
        have hXd : (X ^ d : F2Poly).degree = (d : WithBot ℕ) := degree_X_pow d
        calc (X ^ d + u).degree ≤ max (X ^ d : F2Poly).degree u.degree := degree_add_le _ _
          _ = (d : WithBot ℕ) := by rw [hXd, max_eq_left (le_of_lt hu')]
          _ < ((d + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self d
    · intro hf
      rcases f2_eq_zero_or_one (f.coeff d) with h0 | h1
      · left
        rw [ih]
        by_cases hfz : f = 0
        · subst hfz; exact WithBot.bot_lt_coe d
        · rw [degree_eq_natDegree hfz] at hf ⊢
          have hlt : f.natDegree < d + 1 := WithBot.coe_lt_coe.mp hf
          have hne : f.natDegree ≠ d := by
            intro heq
            have hlc : f.coeff d ≠ 0 := by
              rw [← heq]; exact leadingCoeff_ne_zero.mpr hfz
            exact hlc h0
          exact_mod_cast Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne
      · right
        refine ⟨X ^ d + f, ?_, poly_add_cancel_left (X ^ d) f⟩
        rw [ih]
        by_cases hfz : X ^ d + f = 0
        · rw [hfz]; exact WithBot.bot_lt_coe d
        · refine (degree_lt_iff_coeff_zero (X ^ d + f) d).mpr ?_
          intro m hm
          rw [coeff_add, coeff_X_pow]
          rcases eq_or_lt_of_le hm with rfl | hgt
          · simp [h1, f2_add_self]
          · have hgt' : d + 1 ≤ m := hgt
            have hfc : f.coeff m = 0 :=
              coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hf (by exact_mod_cast hgt'))
            simp [Nat.ne_of_gt hgt, hfc]

theorem zero_mem_polySpace (d : ℕ) : (0 : F2Poly) ∈ polySpace d := by
  rw [mem_polySpace_iff]
  exact WithBot.bot_lt_coe d

theorem natDegree_lt_of_mem_polySpace {d : ℕ} {f : F2Poly}
    (hd : 1 ≤ d) (hf : f ∈ polySpace d) : f.natDegree < d := by
  by_cases hfz : f = 0
  · subst hfz; simp; omega
  · have hdeg := mem_polySpace_iff.mp hf
    rw [degree_eq_natDegree hfz] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

open Classical in
theorem card_polySpace (d : ℕ) : (polySpace d).card = 2 ^ d := by
  induction d with
  | zero => simp [polySpace]
  | succ d ih =>
    simp only [polySpace]
    have hdisj : Disjoint (polySpace d) ((polySpace d).image (fun u => X ^ d + u)) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      rcases Finset.mem_image.mp hf2 with ⟨u, hu, rfl⟩
      have hu_deg : u.degree < (d : WithBot ℕ) := mem_polySpace_iff.mp hu
      have hf_deg : (X ^ d + u).degree < (d : WithBot ℕ) := mem_polySpace_iff.mp hf1
      have hXd : (X ^ d : F2Poly).degree = (d : WithBot ℕ) := degree_X_pow d
      have heq : (X ^ d + u).degree = (d : WithBot ℕ) := by
        rw [add_comm, degree_add_eq_right_of_degree_lt (by simpa [hXd] using hu_deg), hXd]
      exact lt_irrefl (d : WithBot ℕ) (heq ▸ hf_deg)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_right_injective (X ^ d)), ih]
    ring

open Classical in
theorem card_monicShell (d : ℕ) : (monicShell d).card = 2 ^ d := by
  rw [monicShell, Finset.card_image_of_injective _ (add_right_injective (X ^ d)), card_polySpace]

open Classical in
theorem card_ultrametricBox (c : F2Poly) (d : ℕ) : (ultrametricBox c d).card = 2 ^ d := by
  rw [ultrametricBox, Finset.card_image_of_injective _ (add_right_injective c), card_polySpace]

open Classical in
theorem mem_monicShell_iff {d : ℕ} {x : F2Poly} :
    x ∈ monicShell d ↔ x.Monic ∧ x.natDegree = d := by
  simp only [monicShell, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_deg : u.degree < (X ^ d : F2Poly).degree := by
      simpa [degree_X_pow] using mem_polySpace_iff.mp hu
    refine ⟨(monic_X_pow d).add_of_left hu_deg, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt hu_deg, natDegree_X_pow]
  · rintro ⟨hmon, hdeg⟩
    refine ⟨X ^ d + x, ?_, poly_add_cancel_left (X ^ d) x⟩
    rw [mem_polySpace_iff]
    by_cases hxz : X ^ d + x = 0
    · rw [hxz]; exact WithBot.bot_lt_coe d
    · refine (degree_lt_iff_coeff_zero (X ^ d + x) d).mpr ?_
      intro m hm
      rw [coeff_add, coeff_X_pow]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · have hxc : x.coeff d = 1 := by
          rw [← hdeg]; exact hmon
        simp [hxc, f2_add_self]
      · have hxc : x.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)
        simp [Nat.ne_of_gt hgt, hxc]

open Classical in
theorem mem_primeShell_iff {d : ℕ} {p : F2Poly} :
    p ∈ primeShell d ↔ p.Monic ∧ p.natDegree = d ∧ Irreducible p := by
  simp [primeShell, mem_monicShell_iff, and_assoc]

open Classical in
theorem mem_ultrametricBox_iff {c : F2Poly} {d : ℕ} {y : F2Poly} :
    y ∈ ultrametricBox c d ↔ c + y ∈ polySpace d := by
  simp only [ultrametricBox, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [poly_add_cancel_left] using hu
  · intro h
    exact ⟨c + y, h, poly_add_cancel_left c y⟩

theorem add_mem_polySpace {d : ℕ} {u v : F2Poly}
    (hu : u ∈ polySpace d) (hv : v ∈ polySpace d) : u + v ∈ polySpace d := by
  rw [mem_polySpace_iff] at hu hv ⊢
  exact lt_of_le_of_lt (degree_add_le u v) (max_lt hu hv)

theorem ultrametricBox_eq_of_add_mem {c₁ c₂ : F2Poly} {d : ℕ}
    (h : c₁ + c₂ ∈ polySpace d) : ultrametricBox c₁ d = ultrametricBox c₂ d := by
  ext y
  rw [mem_ultrametricBox_iff, mem_ultrametricBox_iff]
  constructor
  · intro hy
    have hsum : (c₁ + c₂) + (c₁ + y) ∈ polySpace d := add_mem_polySpace h hy
    have halg : (c₁ + c₂) + (c₁ + y) = c₂ + y := by
      calc (c₁ + c₂) + (c₁ + y) = (c₁ + c₁) + (c₂ + y) := by ring
        _ = c₂ + y := by rw [poly_add_self, zero_add]
    rwa [halg] at hsum
  · intro hy
    have hsum : (c₁ + c₂) + (c₂ + y) ∈ polySpace d := add_mem_polySpace h hy
    have halg : (c₁ + c₂) + (c₂ + y) = c₁ + y := by
      calc (c₁ + c₂) + (c₂ + y) = (c₂ + c₂) + (c₁ + y) := by ring
        _ = c₁ + y := by rw [poly_add_self, zero_add]
    rwa [halg] at hsum

/-! ## Polynomial Möbius Function `μ : 𝔽₂[T] → {-1, 0, 1}` -/

open Classical in
/-- The polynomial Möbius function `μ(f)` on `𝔽₂[T]`. -/
noncomputable def polyMu (f : F2Poly) : ℤ :=
  if f = 0 then 0
  else if (UniqueFactorizationMonoid.normalizedFactors f).Nodup then
    (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card
  else 0

theorem polyMu_zero : polyMu 0 = 0 := by simp [polyMu]

theorem polyMu_one : polyMu 1 = 1 := by simp [polyMu]

theorem abs_polyMu_le_one (f : F2Poly) : |(polyMu f : ℝ)| ≤ 1 := by
  unfold polyMu
  split_ifs
  · simp
  · push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · simp

open Classical in
theorem polyMu_of_irreducible {p : F2Poly} (hp : Irreducible p) : polyMu p = -1 := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnf : UniqueFactorizationMonoid.normalizedFactors p = {p} := by
    simpa [normalize_eq_self] using UniqueFactorizationMonoid.normalizedFactors_irreducible hp
  simp [polyMu, hp0, hnf]

open Classical in
theorem polyMu_eq_zero_of_sq_dvd {p f : F2Poly} (hp : Irreducible p) (hdvd : p ^ 2 ∣ f) :
    polyMu f = 0 := by
  by_cases hf0 : f = 0
  · simp [hf0, polyMu]
  rcases hdvd with ⟨g, rfl⟩
  have hpg0 : p ^ 2 * g ≠ 0 := hf0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul hpg0
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnf_p : UniqueFactorizationMonoid.normalizedFactors p = {p} := by
    simpa [normalize_eq_self] using UniqueFactorizationMonoid.normalizedFactors_irreducible hp
  have hnf : UniqueFactorizationMonoid.normalizedFactors (p ^ 2 * g) =
      p ::ₘ p ::ₘ UniqueFactorizationMonoid.normalizedFactors g := by
    rw [sq, mul_assoc,
      UniqueFactorizationMonoid.normalizedFactors_mul hp0 (mul_ne_zero hp0 hg0),
      UniqueFactorizationMonoid.normalizedFactors_mul hp0 hg0, hnf_p,
      Multiset.singleton_add, Multiset.singleton_add]
  have hnot : ¬ (UniqueFactorizationMonoid.normalizedFactors (p ^ 2 * g)).Nodup := by
    rw [hnf, Multiset.nodup_cons]
    intro hnd
    exact hnd.1 (Multiset.mem_cons_self p _)
  simp [polyMu, hpg0, hnot]

open Classical in
theorem polyMu_mul_prime_of_not_dvd {p y : F2Poly}
    (hp : Irreducible p) (hy : y ≠ 0) (hnot : ¬ p ∣ y) :
    polyMu (p * y) = - polyMu y := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpy0 : p * y ≠ 0 := mul_ne_zero hp0 hy
  have hnf_p : UniqueFactorizationMonoid.normalizedFactors p = {p} := by
    simpa [normalize_eq_self] using UniqueFactorizationMonoid.normalizedFactors_irreducible hp
  have hnf_mul : UniqueFactorizationMonoid.normalizedFactors (p * y) =
      p ::ₘ UniqueFactorizationMonoid.normalizedFactors y := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hp0 hy, hnf_p, Multiset.singleton_add]
  have hp_not_mem : p ∉ UniqueFactorizationMonoid.normalizedFactors y := by
    intro hmem
    exact hnot (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
  have hnodup_iff : (UniqueFactorizationMonoid.normalizedFactors (p * y)).Nodup ↔
      (UniqueFactorizationMonoid.normalizedFactors y).Nodup := by
    rw [hnf_mul, Multiset.nodup_cons]
    simp [hp_not_mem]
  unfold polyMu
  simp only [hpy0, hy, ↓reduceIte, hnodup_iff]
  split_ifs
  · rw [hnf_mul, Multiset.card_cons, pow_succ]
    ring
  · simp

/-! ## Residue at Infinity `Res_∞(f / M)` and Canonical Additive Character `ψ_M` -/

/-- The infinity residue `Res_∞(f / M) = [T^{deg M - 1}](f mod M) ∈ 𝔽₂`. -/
noncomputable def resInf (f M : F2Poly) : F2 :=
  (f %ₘ M).coeff (M.natDegree - 1)

/-- The canonical additive character `ψ_M(f) = (-1)^{Res_∞(f / M)} ∈ {±1} ⊂ ℝ`. -/
noncomputable def psi (M f : F2Poly) : ℝ :=
  if resInf f M = 0 then 1 else -1

/-- Complex-valued lift of `ψ_M(f)` for complex-weighted bilinear Type-II sums. -/
noncomputable def psiC (M f : F2Poly) : ℂ :=
  (psi M f : ℂ)

theorem modByMonic_mem_polySpace {M : F2Poly} (hM : 1 ≤ M.natDegree) (f : F2Poly) :
    f %ₘ M ∈ polySpace M.natDegree := by
  have hM0 : M ≠ 0 := by intro h; simp [h] at hM
  rw [mem_polySpace_iff]
  have hlt := Polynomial.degree_modByMonic_lt f (monic_of_ne_zero hM0)
  rwa [degree_eq_natDegree hM0] at hlt

theorem modByMonic_eq_self_of_mem_polySpace {M f : F2Poly}
    (hM : 1 ≤ M.natDegree) (hf : f ∈ polySpace M.natDegree) :
    f %ₘ M = f := by
  have hM0 : M ≠ 0 := by intro h; simp [h] at hM
  have hdeg : f.degree < M.degree := by
    rw [degree_eq_natDegree hM0]
    exact mem_polySpace_iff.mp hf
  exact (Polynomial.modByMonic_eq_self_iff (monic_of_ne_zero hM0)).mpr hdeg

theorem dvd_iff_modByMonic_eq_zero {M f : F2Poly} (hM : M ≠ 0) :
    M ∣ f ↔ f %ₘ M = 0 :=
  (Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hM)).symm

theorem add_modByMonic_eq {M : F2Poly} (hM : M ≠ 0) (f g : F2Poly) :
    (f + g) %ₘ M = f %ₘ M + g %ₘ M := by
  have hmon := monic_of_ne_zero hM
  refine (Polynomial.div_modByMonic_unique (f /ₘ M + g /ₘ M) (f %ₘ M + g %ₘ M) hmon ⟨?_, ?_⟩).2
  · linear_combination Polynomial.modByMonic_add_div f M + Polynomial.modByMonic_add_div g M
  · exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (Polynomial.degree_modByMonic_lt f hmon) (Polynomial.degree_modByMonic_lt g hmon))

theorem modByMonic_idem (f M : F2Poly) : (f %ₘ M) %ₘ M = f %ₘ M := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  · have hmon := monic_of_ne_zero hM0
    exact (Polynomial.modByMonic_eq_self_iff hmon).mpr (Polynomial.degree_modByMonic_lt f hmon)

theorem resInf_mod (f M : F2Poly) : resInf (f %ₘ M) M = resInf f M := by
  simp [resInf, modByMonic_idem]

theorem resInf_add (f g M : F2Poly) : resInf (f + g) M = resInf f M + resInf g M := by
  by_cases hM0 : M = 0
  · subst hM0; simp [resInf]
  · simp [resInf, add_modByMonic_eq hM0]

theorem resInf_mul_self (M g : F2Poly) : resInf (M * g) M = 0 := by
  by_cases hM0 : M = 0
  · subst hM0; simp [resInf]
  · simp [resInf, Polynomial.self_mul_modByMonic (monic_of_ne_zero hM0)]

theorem resInf_add_mul_self (f M g : F2Poly) : resInf (f + M * g) M = resInf f M := by
  rw [resInf_add, resInf_mul_self, add_zero]

theorem resInf_eq_zero_of_dvd {f M : F2Poly} (h : M ∣ f) : resInf f M = 0 := by
  rcases h with ⟨g, rfl⟩
  exact resInf_mul_self M g

theorem resInf_congr {f g M : F2Poly} (h : M ∣ f + g) : resInf f M = resInf g M := by
  rcases h with ⟨q, hq⟩
  have hfg : f = g + M * q := by
    calc f = (f + g) + g := (poly_add_cancel_right f g).symm
      _ = M * q + g := by rw [hq]
      _ = g + M * q := add_comm _ _
  rw [hfg, resInf_add_mul_self]

/-- Whenever `deg f ≤ deg M - 2` (encoded via `f.degree < (M.natDegree - 1 : WithBot ℕ)`,
which also covers `f = 0`), `Res_∞(f / M) = 0`. -/
theorem resInf_of_degree_lt_pred {f M : F2Poly}
    (hM : 1 ≤ M.natDegree) (hf : f.degree < ((M.natDegree - 1 : ℕ) : WithBot ℕ)) :
    resInf f M = 0 := by
  have hf_mem : f ∈ polySpace M.natDegree := by
    rw [mem_polySpace_iff]
    exact lt_trans hf (by exact_mod_cast (Nat.sub_lt hM Nat.zero_lt_one))
  rw [resInf, modByMonic_eq_self_of_mem_polySpace hM hf_mem]
  exact coeff_eq_zero_of_degree_lt hf

theorem psi_zero (M : F2Poly) : psi M 0 = 1 := by
  have h : resInf 0 M = 0 := resInf_eq_zero_of_dvd (dvd_zero M)
  simp [psi, h]

theorem psi_mod (M f : F2Poly) : psi M (f %ₘ M) = psi M f := by
  simp [psi, resInf_mod]

theorem psi_congr {M f g : F2Poly} (h : M ∣ f + g) : psi M f = psi M g := by
  simp [psi, resInf_congr h]

theorem psi_add (M f g : F2Poly) : psi M (f + g) = psi M f * psi M g := by
  simp only [psi, resInf_add]
  rcases f2_eq_zero_or_one (resInf f M) with hf | hf <;>
    rcases f2_eq_zero_or_one (resInf g M) with hg | hg <;>
    simp [hf, hg, f2_add_self]

theorem psi_sq (M f : F2Poly) : psi M f * psi M f = 1 := by
  rw [← psi_add, poly_add_self, psi_zero]

theorem abs_psi (M f : F2Poly) : |psi M f| = 1 := by
  unfold psi
  split_ifs <;> simp

theorem norm_psiC (M f : F2Poly) : ‖psiC M f‖ = 1 := by
  rw [psiC, Complex.norm_real, Real.norm_eq_abs, abs_psi]

theorem psiC_add (M f g : F2Poly) : psiC M (f + g) = psiC M f * psiC M g := by
  simp [psiC, psi_add]

theorem psiC_conj (M f : F2Poly) : starRingEnd ℂ (psiC M f) = psiC M f := by
  simp [psiC]

open Classical in
/-- **Equation (2.1): Complete Character Orthogonality on `𝒜 / (M)`.**
For any `M ∈ ℳ_{d_M}` (`d_M ≥ 1`), `gcd(a, M) = 1`, and `f ∈ 𝒜`,
`∑_{λ ∈ 𝒫_{< d_M}} ψ_M(a λ f) = |M| · 1_{M ∣ f}`. -/
theorem char_orthogonality {d_M : ℕ} {M a : F2Poly}
    (hd : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M) (f : F2Poly) :
    ∑ lam ∈ polySpace d_M, psi M (a * lam * f) = if M ∣ f then (2 : ℝ) ^ d_M else 0 := by
  have hMdeg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM1 : 1 ≤ M.natDegree := hMdeg ▸ hd
  have hM0 : M ≠ 0 := (mem_monicShell_iff.mp hM).1.ne_zero
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have h1 : ∀ lam ∈ polySpace d_M, psi M (a * lam * (M * q)) = 1 := by
      intro lam _
      have hm : a * lam * (M * q) = M * (a * lam * q) := by ring
      rw [hm, psi, resInf_mul_self]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_polySpace]
    simp
  · have hnot_af : ¬ M ∣ a * f := by
      intro hdiv
      exact hdvd (ha.symm.dvd_of_dvd_mul_left hdiv)
    let r := (a * f) %ₘ M
    have hr0 : r ≠ 0 := by
      intro hrz
      exact hnot_af ((dvd_iff_modByMonic_eq_zero hM0).mpr hrz)
    have hr_mem : r ∈ polySpace d_M := hMdeg ▸ modByMonic_mem_polySpace hM1 (a * f)
    have hr_deg : r.natDegree < d_M := natDegree_lt_of_mem_polySpace hd hr_mem
    let sh := d_M - 1 - r.natDegree
    let mu0 : F2Poly := X ^ sh
    have hsh_lt : sh < d_M := by omega
    have hmu0_mem : mu0 ∈ polySpace d_M := by
      rw [mem_polySpace_iff, degree_X_pow]
      exact_mod_cast hsh_lt
    have hpsi_mu0 : psi M (a * mu0 * f) = -1 := by
      have hcongr : M ∣ (a * mu0 * f) + (mu0 * r) := by
        have hdiv_r : M ∣ (a * f + r) := by
          use (a * f) /ₘ M
          have hqr := Polynomial.modByMonic_add_div (a * f) M
          calc a * f + r = (r + M * ((a * f) /ₘ M)) + r := by
                dsimp [r]; nth_rw 1 [← hqr]
            _ = M * ((a * f) /ₘ M) + (r + r) := by ring
            _ = M * ((a * f) /ₘ M) := by rw [poly_add_self, add_zero]
        have hmul : (a * mu0 * f) + (mu0 * r) = mu0 * (a * f + r) := by ring
        rw [hmul]
        exact dvd_mul_of_dvd_right hdiv_r mu0
      rw [psi_congr hcongr]
      have hprod_mon : (mu0 * r).Monic := (monic_X_pow sh).mul (monic_of_ne_zero hr0)
      have hprod_deg : (mu0 * r).natDegree = d_M - 1 := by
        rw [natDegree_mul (monic_X_pow sh).ne_zero hr0, natDegree_X_pow]
        omega
      have hprod_mem : mu0 * r ∈ polySpace M.natDegree := by
        rw [mem_polySpace_iff, degree_eq_natDegree hprod_mon.ne_zero, hprod_deg, hMdeg]
        exact_mod_cast (Nat.sub_lt hd Nat.zero_lt_one)
      have hres : resInf (mu0 * r) M = 1 := by
        rw [resInf, modByMonic_eq_self_of_mem_polySpace hM1 hprod_mem, hMdeg, ← hprod_deg]
        exact hprod_mon
      simp [psi, hres]
    let S := ∑ lam ∈ polySpace d_M, psi M (a * lam * f)
    have htrans : S = -S := by
      have hbij : ∑ lam ∈ polySpace d_M, psi M (a * lam * f) =
          ∑ lam ∈ polySpace d_M, psi M (a * (lam + mu0) * f) := by
        refine Finset.sum_bij (fun lam _ => lam + mu0) ?_ ?_ ?_ ?_
        · intro lam hlam
          exact add_mem_polySpace hlam hmu0_mem
        · intro l1 _ l2 _ heq
          calc l1 = (l1 + mu0) + mu0 := (poly_add_cancel_right l1 mu0).symm
            _ = (l2 + mu0) + mu0 := by rw [heq]
            _ = l2 := poly_add_cancel_right l2 mu0
        · intro lam hlam
          exact ⟨lam + mu0, add_mem_polySpace hlam hmu0_mem, poly_add_cancel_right lam mu0⟩
        · intro lam _
          rw [poly_add_cancel_right]
      have hsplit : ∀ lam ∈ polySpace d_M,
          psi M (a * (lam + mu0) * f) = psi M (a * lam * f) * (-1) := by
        intro lam _
        have halg : a * (lam + mu0) * f = (a * lam * f) + (a * mu0 * f) := by ring
        rw [halg, psi_add, hpsi_mu0]
      calc S = ∑ lam ∈ polySpace d_M, psi M (a * (lam + mu0) * f) := hbij
        _ = ∑ lam ∈ polySpace d_M, (psi M (a * lam * f) * (-1)) := Finset.sum_congr rfl hsplit
        _ = S * (-1) := (Finset.sum_mul _ _ _).symm
        _ = -S := by ring
    linarith

/-! ## Modular Inverse `x̄_M` on `𝒜 / (M)` -/

open Classical in
/-- The canonical modular inverse `x̄_M ∈ 𝒫_{< deg M}` satisfying `(x · x̄_M) mod M = 1`
when `gcd(x, M) = 1` and `deg M ≥ 1`, and defaulting to `0` otherwise (in particular `0̄_M = 0`). -/
noncomputable def modInv (x M : F2Poly) : F2Poly :=
  if h : ∃ u ∈ polySpace M.natDegree, (x * u) %ₘ M = 1 then Classical.choose h else 0

private theorem exists_modInv {x M : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M) :
    ∃ u ∈ polySpace M.natDegree, (x * u) %ₘ M = 1 := by
  have hM0 : M ≠ 0 := by intro h; simp [h] at hM
  have hmon := monic_of_ne_zero hM0
  rcases hcop with ⟨u0, v0, huv⟩
  refine ⟨u0 %ₘ M, modByMonic_mem_polySpace hM u0, ?_⟩
  have h1_mem : (1 : F2Poly) ∈ polySpace M.natDegree := by
    rw [mem_polySpace_iff, degree_one]
    exact_mod_cast hM
  have h1_mod : (1 : F2Poly) %ₘ M = 1 := modByMonic_eq_self_of_mem_polySpace hM h1_mem
  have hdiv : M ∣ x * (u0 %ₘ M) + 1 := by
    have hq := Polynomial.modByMonic_add_div u0 M
    have hxu0 : x * u0 + 1 = M * v0 := by
      calc x * u0 + 1 = x * u0 + (u0 * x + v0 * M) := by rw [huv]
        _ = (x * u0 + x * u0) + M * v0 := by ring
        _ = M * v0 := by rw [poly_add_self, zero_add]
    use x * (u0 /ₘ M) + v0
    calc x * (u0 %ₘ M) + 1
        = x * ((u0 %ₘ M + M * (u0 /ₘ M)) + M * (u0 /ₘ M)) + 1 := by
            rw [poly_add_cancel_right]
      _ = (x * u0 + 1) + M * (x * (u0 /ₘ M)) := by rw [hq]; ring
      _ = M * (x * (u0 /ₘ M) + v0) := by rw [hxu0]; ring
  rcases hdiv with ⟨k, hk⟩
  have hxu : x * (u0 %ₘ M) = 1 + M * k := by
    calc x * (u0 %ₘ M) = (x * (u0 %ₘ M) + 1) + 1 := (poly_add_cancel_right _ 1).symm
      _ = M * k + 1 := by rw [hk]
      _ = 1 + M * k := add_comm _ _
  rw [hxu, add_modByMonic_eq hM0, Polynomial.self_mul_modByMonic hmon, add_zero, h1_mod]

open Classical in
theorem modInv_mem_polySpace {x M : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M) :
    modInv x M ∈ polySpace M.natDegree := by
  have hex := exists_modInv hM hcop
  simp only [modInv, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

open Classical in
theorem mul_modInv_modByMonic {x M : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M) :
    (x * modInv x M) %ₘ M = 1 := by
  have hex := exists_modInv hM hcop
  simp only [modInv, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

theorem dvd_mul_modInv_add_one {x M : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M) :
    M ∣ x * modInv x M + 1 := by
  have hM0 : M ≠ 0 := by intro h; simp [h] at hM
  rw [dvd_iff_modByMonic_eq_zero hM0, add_modByMonic_eq hM0,
    mul_modInv_modByMonic hM hcop]
  have h1_mem : (1 : F2Poly) ∈ polySpace M.natDegree := by
    rw [mem_polySpace_iff, degree_one]
    exact_mod_cast hM
  rw [modByMonic_eq_self_of_mem_polySpace hM h1_mem, poly_add_self]

theorem modInv_unique {x M u : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M)
    (hu_mem : u ∈ polySpace M.natDegree) (hu_dvd : M ∣ x * u + 1) :
    u = modInv x M := by
  have hM0 : M ≠ 0 := by intro h; simp [h] at hM
  have hdvd_diff : M ∣ x * (u + modInv x M) := by
    have h1 := dvd_mul_modInv_add_one hM hcop
    have hsum := dvd_add hu_dvd h1
    have halg : (x * u + 1) + (x * modInv x M + 1) = x * (u + modInv x M) := by
      calc (x * u + 1) + (x * modInv x M + 1) = x * (u + modInv x M) + (1 + 1) := by ring
        _ = x * (u + modInv x M) := by rw [poly_add_self, add_zero]
    rwa [halg] at hsum
  have hdvd_u : M ∣ u + modInv x M := hcop.symm.dvd_of_dvd_mul_left hdvd_diff
  have hdiff_mem : u + modInv x M ∈ polySpace M.natDegree :=
    add_mem_polySpace hu_mem (modInv_mem_polySpace hM hcop)
  have hmod0 : (u + modInv x M) %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hdvd_u
  rw [modByMonic_eq_self_of_mem_polySpace hM hdiff_mem] at hmod0
  exact (poly_add_eq_zero_iff u (modInv x M)).mp hmod0

open Classical in
theorem modInv_zero {M : F2Poly} (_hM : 1 ≤ M.natDegree) : modInv 0 M = 0 := by
  simp [modInv]

theorem isCoprime_modInv {x M : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M) :
    IsCoprime (modInv x M) M := by
  rcases dvd_mul_modInv_add_one hM hcop with ⟨k, hk⟩
  refine ⟨x, k, ?_⟩
  calc x * modInv x M + k * M = (x * modInv x M + 1) + 1 + M * k := by
        rw [poly_add_cancel_right]; ring
    _ = M * k + 1 + M * k := by rw [hk]
    _ = (M * k + M * k) + 1 := by ring
    _ = 1 := by rw [poly_add_self, zero_add]

theorem modInv_ne_zero {x M : F2Poly} (hM : 1 ≤ M.natDegree) (hcop : IsCoprime x M) :
    modInv x M ≠ 0 := by
  intro h0
  have h := mul_modInv_modByMonic hM hcop
  rw [h0, mul_zero, Polynomial.zero_modByMonic] at h
  exact zero_ne_one h

theorem modInv_involutive {x M : F2Poly} (hM : 1 ≤ M.natDegree)
    (hx_mem : x ∈ polySpace M.natDegree) (hcop : IsCoprime x M) :
    modInv (modInv x M) M = x := by
  symm
  refine modInv_unique hM (isCoprime_modInv hM hcop) hx_mem ?_
  rw [mul_comm]
  exact dvd_mul_modInv_add_one hM hcop

theorem modInv_congr {x y M : F2Poly} (hM : 1 ≤ M.natDegree)
    (hcop : IsCoprime x M) (hxy : M ∣ x + y) :
    modInv x M = modInv y M := by
  have hcop_y : IsCoprime y M := by
    rcases hcop with ⟨u, v, huv⟩
    rcases hxy with ⟨q, hq⟩
    refine ⟨u, v + u * q, ?_⟩
    have hy : y = x + M * q := by
      calc y = x + (x + y) := (poly_add_cancel_left x y).symm
        _ = x + M * q := by rw [hq]
    calc u * y + (v + u * q) * M
        = (u * x + v * M) + (u * M * q + u * M * q) := by rw [hy]; ring
      _ = 1 := by rw [huv, poly_add_self, add_zero]
  refine modInv_unique hM hcop_y (modInv_mem_polySpace hM hcop) ?_
  rcases hxy with ⟨q, hq⟩
  have hy : y = x + M * q := by
    calc y = x + (x + y) := (poly_add_cancel_left x y).symm
      _ = x + M * q := by rw [hq]
  have halg : y * modInv x M + 1 = (x * modInv x M + 1) + M * (q * modInv x M) := by
    rw [hy]; ring
  rw [halg]
  exact dvd_add (dvd_mul_modInv_add_one hM hcop) (dvd_mul_right M _)

theorem modInv_mul_congr {x y M : F2Poly} (hM : 1 ≤ M.natDegree)
    (hx : IsCoprime x M) (hy : IsCoprime y M) :
    M ∣ modInv (x * y) M + modInv x M * modInv y M := by
  have hxy : IsCoprime (x * y) M := hx.mul_left hy
  have h1 := dvd_mul_modInv_add_one hM hxy
  have h2 : M ∣ (x * y) * (modInv x M * modInv y M) + 1 := by
    rcases dvd_mul_modInv_add_one hM hx with ⟨k1, hk1⟩
    rcases dvd_mul_modInv_add_one hM hy with ⟨k2, hk2⟩
    have hx1 : x * modInv x M = 1 + M * k1 := by
      calc x * modInv x M = (x * modInv x M + 1) + 1 := (poly_add_cancel_right _ 1).symm
        _ = 1 + M * k1 := by rw [hk1, add_comm]
    have hy1 : y * modInv y M = 1 + M * k2 := by
      calc y * modInv y M = (y * modInv y M + 1) + 1 := (poly_add_cancel_right _ 1).symm
        _ = 1 + M * k2 := by rw [hk2, add_comm]
    use k1 + k2 + M * k1 * k2
    calc (x * y) * (modInv x M * modInv y M) + 1
        = (x * modInv x M) * (y * modInv y M) + 1 := by ring
      _ = (1 + M * k1) * (1 + M * k2) + 1 := by rw [hx1, hy1]
      _ = (1 + 1) + M * (k1 + k2 + M * k1 * k2) := by ring
      _ = M * (k1 + k2 + M * k1 * k2) := by rw [poly_add_self, zero_add]
  have hsum := dvd_add h1 h2
  have halg : ((x * y) * modInv (x * y) M + 1) + ((x * y) * (modInv x M * modInv y M) + 1) =
      (x * y) * (modInv (x * y) M + modInv x M * modInv y M) := by
    calc ((x * y) * modInv (x * y) M + 1) + ((x * y) * (modInv x M * modInv y M) + 1)
        = (x * y) * (modInv (x * y) M + modInv x M * modInv y M) + (1 + 1) := by ring
      _ = (x * y) * (modInv (x * y) M + modInv x M * modInv y M) := by rw [poly_add_self, add_zero]
  rw [halg] at hsum
  exact hxy.symm.dvd_of_dvd_mul_left hsum

/-! ## Definitions of Incomplete Kloosterman and Bilinear Reciprocal Sums -/

open Classical in
/-- Equation (1.1a): Short unweighted incomplete Kloosterman sum `S^{(m)}(M; a; G₀)`. -/
noncomputable def kloostermanSum (m : ℕ) (M a G₀ : F2Poly) : ℝ :=
  ∑ x ∈ (monicShell m).filter (fun x => IsCoprime x (M * G₀)), psi M (a * modInv x M)

open Classical in
/-- Equation (1.1b): Short Möbius-weighted incomplete Kloosterman sum `S_μ^{(m)}(M; a; G₀)`. -/
noncomputable def mobiusKloostermanSum (m : ℕ) (M a G₀ : F2Poly) : ℝ :=
  ∑ x ∈ (monicShell m).filter (fun x => IsCoprime x (M * G₀)),
    (polyMu x : ℝ) * psi M (a * modInv x M)

/-- Abbreviation `S^{(m)}(M; a) := S^{(m)}(M; a; 1)`. -/
noncomputable def kloostermanSumBare (m : ℕ) (M a : F2Poly) : ℝ :=
  kloostermanSum m M a 1

/-- Abbreviation `S_μ^{(m)}(M; a) := S_μ^{(m)}(M; a; 1)`. -/
noncomputable def mobiusKloostermanSumBare (m : ℕ) (M a : F2Poly) : ℝ :=
  mobiusKloostermanSum m M a 1

/-- Half-degree critical shell sum `S(M; a)` (where `deg M = 2m`). -/
noncomputable def criticalKloostermanSum (m : ℕ) (M a : F2Poly) : ℝ :=
  kloostermanSumBare m M a

open Classical in
/-- Equation (1.3): Affine-shifted critical-shell Kloosterman sum `S_aff(M; a, w₀)`. -/
noncomputable def affineKloostermanSum (m : ℕ) (M a w₀ : F2Poly) : ℝ :=
  ∑ x ∈ (monicShell m).filter (fun x => IsCoprime (x + w₀) M),
    psi M (a * modInv (x + w₀) M)

open Classical in
/-- Irreducible prime-shell Kloosterman sum `S_prime(M; a)` (Section 1.2, Theorem 1.6). -/
noncomputable def primeKloostermanSum (m : ℕ) (M a : F2Poly) : ℝ :=
  ∑ P ∈ (primeShell m).filter (fun P => ¬ P ∣ M), psi M (a * modInv P M)

open Classical in
/-- Theorem 1.4: Prime-bilinear Type-II reciprocal sum `B_II(M; a; k)` with complex weights. -/
noncomputable def primeTypeIISum (m k : ℕ) (M a : F2Poly)
    (α β : F2Poly → ℂ) : ℂ :=
  ∑ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M),
    α p * ∑ y ∈ (monicShell (m - k)).filter (fun y => IsCoprime y M),
      β y * psiC M (a * modInv (p * y) M)

/-! ## Lemma 2.1: Two-Modulus Partial-Fraction Reciprocity and Half-Degree CRT Collapse -/

open Classical in
/-- **Lemma 2.1(i) (`lem:crt-collapse` part (i)): Two-modulus partial-fraction reciprocity.**
For coprime monic `M₁, M₂ ∈ 𝔽₂[T]` with `deg M_i ≥ 1`:
1. `Res_∞(f / (M₁ M₂)) = Res_∞(f M̄₂_{M₁} / M₁) + Res_∞(f M̄₁_{M₂} / M₂)` for all `f ∈ 𝔽₂[T]`,
   whence `ψ_{M₁ M₂}(f) = ψ_{M₁}(f M̄₂_{M₁}) · ψ_{M₂}(f M̄₁_{M₂})`.
2. Whenever `deg f ≤ deg(M₁ M₂) - 2` (`f.degree < ((M₁ * M₂).natDegree - 1 : WithBot ℕ)`),
   `Res_∞(f M̄₂_{M₁} / M₁) + Res_∞(f M̄₁_{M₂} / M₂) = 0` in `𝔽₂`. -/
theorem lemma_2_1_two_modulus_reciprocity {M₁ M₂ : F2Poly}
    (hM₁ : 1 ≤ M₁.natDegree) (hM₂ : 1 ≤ M₂.natDegree) (hcop : IsCoprime M₁ M₂) :
    (∀ f : F2Poly,
      resInf f (M₁ * M₂) =
        resInf (f * modInv M₂ M₁) M₁ + resInf (f * modInv M₁ M₂) M₂) ∧
    (∀ f : F2Poly,
      psi (M₁ * M₂) f =
        psi M₁ (f * modInv M₂ M₁) * psi M₂ (f * modInv M₁ M₂)) ∧
    (∀ f : F2Poly,
      f.degree < (((M₁ * M₂).natDegree - 1 : ℕ) : WithBot ℕ) →
      resInf (f * modInv M₂ M₁) M₁ + resInf (f * modInv M₁ M₂) M₂ = 0) := by
  have hM₁0 : M₁ ≠ 0 := by intro h; simp [h] at hM₁
  have hM₂0 : M₂ ≠ 0 := by intro h; simp [h] at hM₂
  have hd12 : (M₁ * M₂).natDegree = M₁.natDegree + M₂.natDegree :=
    natDegree_mul hM₁0 hM₂0
  have hM₁₂ : 1 ≤ (M₁ * M₂).natDegree := by omega
  have hcore : ∀ f : F2Poly,
      resInf f (M₁ * M₂) =
        resInf (f * modInv M₂ M₁) M₁ + resInf (f * modInv M₁ M₂) M₂ := by
    intro f
    let u₁ := (f * modInv M₂ M₁) %ₘ M₁
    let u₂ := (f * modInv M₁ M₂) %ₘ M₂
    have hu₁_mem : u₁ ∈ polySpace M₁.natDegree := modByMonic_mem_polySpace hM₁ _
    have hu₂_mem : u₂ ∈ polySpace M₂.natDegree := modByMonic_mem_polySpace hM₂ _
    have hdvd₁ : M₁ ∣ (M₂ * u₁ + M₁ * u₂) + f := by
      have hdiv_mod : M₁ ∣ u₁ + f * modInv M₂ M₁ := by
        use (f * modInv M₂ M₁) /ₘ M₁
        have hq := Polynomial.modByMonic_add_div (f * modInv M₂ M₁) M₁
        calc u₁ + f * modInv M₂ M₁ = u₁ + (u₁ + M₁ * ((f * modInv M₂ M₁) /ₘ M₁)) := by
              dsimp [u₁]; nth_rw 2 [← hq]
          _ = M₁ * ((f * modInv M₂ M₁) /ₘ M₁) := poly_add_cancel_left _ _
      have hinv₁ := dvd_mul_modInv_add_one hM₁ hcop.symm
      have halg : (M₂ * u₁ + M₁ * u₂) + f =
          M₂ * (u₁ + f * modInv M₂ M₁) + f * (M₂ * modInv M₂ M₁ + 1) + M₁ * u₂ := by
        calc (M₂ * u₁ + M₁ * u₂) + f
            = (M₂ * u₁ + M₁ * u₂) + f + (M₂ * f * modInv M₂ M₁ + M₂ * f * modInv M₂ M₁) := by
                rw [poly_add_self, add_zero]
          _ = M₂ * (u₁ + f * modInv M₂ M₁) + f * (M₂ * modInv M₂ M₁ + 1) + M₁ * u₂ := by ring
      rw [halg]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hdiv_mod M₂)
        (dvd_mul_of_dvd_right hinv₁ f)) (dvd_mul_right M₁ u₂)
    have hdvd₂ : M₂ ∣ (M₂ * u₁ + M₁ * u₂) + f := by
      have hdiv_mod : M₂ ∣ u₂ + f * modInv M₁ M₂ := by
        use (f * modInv M₁ M₂) /ₘ M₂
        have hq := Polynomial.modByMonic_add_div (f * modInv M₁ M₂) M₂
        calc u₂ + f * modInv M₁ M₂ = u₂ + (u₂ + M₂ * ((f * modInv M₁ M₂) /ₘ M₂)) := by
              dsimp [u₂]; nth_rw 2 [← hq]
          _ = M₂ * ((f * modInv M₁ M₂) /ₘ M₂) := poly_add_cancel_left _ _
      have hinv₂ := dvd_mul_modInv_add_one hM₂ hcop
      have halg : (M₂ * u₁ + M₁ * u₂) + f =
          M₁ * (u₂ + f * modInv M₁ M₂) + f * (M₁ * modInv M₁ M₂ + 1) + M₂ * u₁ := by
        calc (M₂ * u₁ + M₁ * u₂) + f
            = (M₂ * u₁ + M₁ * u₂) + f + (M₁ * f * modInv M₁ M₂ + M₁ * f * modInv M₁ M₂) := by
                rw [poly_add_self, add_zero]
          _ = M₁ * (u₂ + f * modInv M₁ M₂) + f * (M₁ * modInv M₁ M₂ + 1) + M₂ * u₁ := by ring
      rw [halg]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hdiv_mod M₁)
        (dvd_mul_of_dvd_right hinv₂ f)) (dvd_mul_right M₂ u₁)
    have hdvd₁₂ : M₁ * M₂ ∣ f + (M₂ * u₁ + M₁ * u₂) := by
      rw [add_comm]
      exact hcop.mul_dvd hdvd₁ hdvd₂
    have hsum_mem : M₂ * u₁ + M₁ * u₂ ∈ polySpace (M₁ * M₂).natDegree := by
      have h1 : M₂ * u₁ ∈ polySpace (M₁ * M₂).natDegree := by
        rw [mem_polySpace_iff, hd12]
        by_cases hz : u₁ = 0
        · simp [hz]
        · rw [degree_mul, degree_eq_natDegree hM₂0, degree_eq_natDegree hz]
          have hlt := natDegree_lt_of_mem_polySpace hM₁ hu₁_mem
          exact_mod_cast (by omega : M₂.natDegree + u₁.natDegree < M₁.natDegree + M₂.natDegree)
      have h2 : M₁ * u₂ ∈ polySpace (M₁ * M₂).natDegree := by
        rw [mem_polySpace_iff, hd12]
        by_cases hz : u₂ = 0
        · simp [hz]
        · rw [degree_mul, degree_eq_natDegree hM₁0, degree_eq_natDegree hz]
          have hlt := natDegree_lt_of_mem_polySpace hM₂ hu₂_mem
          exact_mod_cast (by omega : M₁.natDegree + u₂.natDegree < M₁.natDegree + M₂.natDegree)
      exact add_mem_polySpace h1 h2
    rw [resInf_congr hdvd₁₂, resInf, modByMonic_eq_self_of_mem_polySpace hM₁₂ hsum_mem,
      coeff_add, hd12]
    have htop_left : ∀ (A B : F2Poly) (dA dB : ℕ),
        1 ≤ dA → 1 ≤ dB → A.Monic → A.natDegree = dA → B ∈ polySpace dB →
        (A * B).coeff (dB + dA - 1) = B.coeff (dB - 1) := by
      intro A B dA dB hdA hdB hAmon hAdeg hBmem
      have hAmem : A ∈ monicShell dA := mem_monicShell_iff.mpr ⟨hAmon, hAdeg⟩
      rcases Finset.mem_image.mp hAmem with ⟨rA, hrA, hArfl⟩
      rw [← hArfl, add_mul, coeff_add]
      have hrB_zero : (rA * B).coeff (dB + dA - 1) = 0 := by
        by_cases hr0 : rA = 0
        · simp [hr0]
        by_cases hB0 : B = 0
        · simp [hB0]
        apply coeff_eq_zero_of_natDegree_lt
        have hrd := natDegree_lt_of_mem_polySpace hdA hrA
        have hBd := natDegree_lt_of_mem_polySpace hdB hBmem
        have hmuld := natDegree_mul hr0 hB0
        omega
      have hshift : dB + dA - 1 = (dB - 1) + dA := by omega
      rw [hrB_zero, add_zero, hshift, coeff_X_pow_mul]
    have hc1 := htop_left M₂ u₁ M₂.natDegree M₁.natDegree hM₂ hM₁
      (monic_of_ne_zero hM₂0) rfl hu₁_mem
    have hc2 := htop_left M₁ u₂ M₁.natDegree M₂.natDegree hM₁ hM₂
      (monic_of_ne_zero hM₁0) rfl hu₂_mem
    have hcomm : M₂.natDegree + M₁.natDegree - 1 = M₁.natDegree + M₂.natDegree - 1 := by omega
    rw [hc1, ← hcomm, hc2]
    rfl
  refine ⟨hcore, ?_, ?_⟩
  · intro f
    simp only [psi, hcore f]
    rcases f2_eq_zero_or_one (resInf (f * modInv M₂ M₁) M₁) with h1 | h1 <;>
      rcases f2_eq_zero_or_one (resInf (f * modInv M₁ M₂) M₂) with h2 | h2 <;>
      simp [h1, h2, f2_add_self]
  · intro f hf
    rw [← hcore f]
    exact resInf_of_degree_lt_pred hM₁₂ hf

open Classical in
/-- **Lemma 2.1(ii) (`lem:crt-collapse` part (ii)): Half-degree CRT dual-field collapse.**
If `q₁, q₂ ∈ ℳ_m` (`m ≥ 1`) satisfy `gcd(q₁, q₂) = 1` and `Δ := q₁ + q₂`, then for every
`a ∈ 𝔽₂[T]` with `gcd(a, q₁ q₂) = 1`, setting `c_i := (a · Δ̄_{q_i}) mod q_i` yields
`S(q₁ q₂; a) = ∑_{r ∈ 𝒫_{< m}, gcd=1} ψ_{q₁}(c₁ r̄_{q₁}) ψ_{q₂}(c₂ (r+Δ)̄_{q₂})`. -/
theorem lemma_2_1_crt_dual_field_collapse {m : ℕ} {q₁ q₂ a : F2Poly}
    (hm : 1 ≤ m) (hq₁ : q₁ ∈ monicShell m) (hq₂ : q₂ ∈ monicShell m)
    (hcop : IsCoprime q₁ q₂) (ha : IsCoprime a (q₁ * q₂)) :
    let Δ := q₁ + q₂
    let c₁ := (a * modInv Δ q₁) %ₘ q₁
    let c₂ := (a * modInv Δ q₂) %ₘ q₂
    criticalKloostermanSum m (q₁ * q₂) a =
      ∑ r ∈ (polySpace m).filter (fun r => IsCoprime r q₁ ∧ IsCoprime (r + Δ) q₂),
        psi q₁ (c₁ * modInv r q₁) * psi q₂ (c₂ * modInv (r + Δ) q₂) := by
  have _ := ha
  intro Δ c₁ c₂
  have hq₁_deg : q₁.natDegree = m := (mem_monicShell_iff.mp hq₁).2
  have hq₂_deg : q₂.natDegree = m := (mem_monicShell_iff.mp hq₂).2
  have hq₁1 : 1 ≤ q₁.natDegree := hq₁_deg ▸ hm
  have hq₂1 : 1 ≤ q₂.natDegree := hq₂_deg ▸ hm
  have hq₁0 : q₁ ≠ 0 := (mem_monicShell_iff.mp hq₁).1.ne_zero
  have hq₂0 : q₂ ≠ 0 := (mem_monicShell_iff.mp hq₂).1.ne_zero
  have hq12_deg : 1 ≤ (q₁ * q₂).natDegree := by
    rw [natDegree_mul hq₁0 hq₂0, hq₁_deg, hq₂_deg]; omega
  rcases Finset.mem_image.mp hq₁ with ⟨u₁, hu₁, hq₁_eq⟩
  unfold criticalKloostermanSum kloostermanSumBare kloostermanSum
  simp only [mul_one]
  have hcop_iff : ∀ r : F2Poly,
      IsCoprime (q₁ + r) (q₁ * q₂) ↔ IsCoprime r q₁ ∧ IsCoprime (r + Δ) q₂ := by
    intro r
    rw [IsCoprime.mul_right_iff]
    have hleft : IsCoprime (q₁ + r) q₁ ↔ IsCoprime r q₁ := by
      constructor
      · rintro ⟨u, v, huv⟩
        exact ⟨u, u + v, by linear_combination huv⟩
      · rintro ⟨u, v, huv⟩
        refine ⟨u, u + v, ?_⟩
        calc u * (q₁ + r) + (u + v) * q₁
            = (u * r + v * q₁) + (u * q₁ + u * q₁) := by ring
          _ = 1 := by rw [huv, poly_add_self, add_zero]
    have hq1r : q₁ + r = q₂ + (r + Δ) := by
      dsimp [Δ]
      calc q₁ + r = (q₂ + q₂) + (q₁ + r) := by rw [poly_add_self, zero_add]
        _ = q₂ + (r + (q₁ + q₂)) := by ring
    have hright : IsCoprime (q₁ + r) q₂ ↔ IsCoprime (r + Δ) q₂ := by
      rw [hq1r]
      constructor
      · rintro ⟨u, v, huv⟩
        exact ⟨u, u + v, by linear_combination huv⟩
      · rintro ⟨u, v, huv⟩
        refine ⟨u, u + v, ?_⟩
        calc u * (q₂ + (r + Δ)) + (u + v) * q₂
            = (u * (r + Δ) + v * q₂) + (u * q₂ + u * q₂) := by ring
          _ = 1 := by rw [huv, poly_add_self, add_zero]
    rw [hleft, hright]
  refine Finset.sum_bij (fun x _ => q₁ + x) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    rcases Finset.mem_image.mp hx.1 with ⟨ux, hux, rfl⟩
    have hmem : q₁ + (X ^ m + ux) ∈ polySpace m := by
      rw [← hq₁_eq]
      have halg : (X ^ m + u₁) + (X ^ m + ux) = u₁ + ux := by
        calc (X ^ m + u₁) + (X ^ m + ux) = (X ^ m + X ^ m) + (u₁ + ux) := by ring
          _ = u₁ + ux := by rw [poly_add_self, zero_add]
      rw [halg]
      exact add_mem_polySpace hu₁ hux
    refine ⟨hmem, ?_⟩
    rw [← hcop_iff]
    simpa [poly_add_cancel_left] using hx.2
  · intro x₁ _ x₂ _ heq
    calc x₁ = q₁ + (q₁ + x₁) := (poly_add_cancel_left q₁ x₁).symm
      _ = q₁ + (q₁ + x₂) := by rw [heq]
      _ = x₂ := poly_add_cancel_left q₁ x₂
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨q₁ + r, ?_, poly_add_cancel_left q₁ r⟩
    rw [Finset.mem_filter]
    have hxmem : q₁ + r ∈ monicShell m := by
      rw [monicShell, Finset.mem_image]
      refine ⟨u₁ + r, add_mem_polySpace hu₁ hr.1, ?_⟩
      rw [← hq₁_eq]; ring
    exact ⟨hxmem, (hcop_iff r).mpr hr.2⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    let r := q₁ + x
    have hx_eq : x = q₁ + r := (poly_add_cancel_left q₁ x).symm
    have hrcop := (hcop_iff r).mp (hx_eq ▸ hx.2)
    have hrec := (lemma_2_1_two_modulus_reciprocity hq₁1 hq₂1 hcop).2.1 (a * modInv x (q₁ * q₂))
    rw [hrec]
    have hinv_q₂ : modInv q₂ q₁ = modInv Δ q₁ := by
      apply modInv_congr hq₁1 hcop.symm
      dsimp [Δ]
      have halg : q₂ + (q₁ + q₂) = q₁ := by
        calc q₂ + (q₁ + q₂) = (q₂ + q₂) + q₁ := by ring
          _ = q₁ := by rw [poly_add_self, zero_add]
      rw [halg]
    have hinv_q₁ : modInv q₁ q₂ = modInv Δ q₂ := by
      apply modInv_congr hq₂1 hcop
      dsimp [Δ]
      have halg : q₁ + (q₁ + q₂) = q₂ := poly_add_cancel_left q₁ q₂
      rw [halg]
    have hdvd_inv₁ : q₁ ∣ modInv x (q₁ * q₂) + modInv r q₁ := by
      have h1 : q₁ ∣ x * modInv x (q₁ * q₂) + 1 :=
        dvd_trans (dvd_mul_right q₁ q₂) (dvd_mul_modInv_add_one hq12_deg hx.2)
      have h1' : q₁ ∣ r * modInv x (q₁ * q₂) + 1 := by
        have halg : r * modInv x (q₁ * q₂) + 1 =
            (x * modInv x (q₁ * q₂) + 1) + q₁ * modInv x (q₁ * q₂) := by
          calc r * modInv x (q₁ * q₂) + 1
              = r * modInv x (q₁ * q₂) + 1 +
                  (q₁ * modInv x (q₁ * q₂) + q₁ * modInv x (q₁ * q₂)) := by
                    rw [poly_add_self, add_zero]
            _ = ((q₁ + r) * modInv x (q₁ * q₂) + 1) + q₁ * modInv x (q₁ * q₂) := by ring
            _ = (x * modInv x (q₁ * q₂) + 1) + q₁ * modInv x (q₁ * q₂) := by rw [← hx_eq]
        rw [halg]
        exact dvd_add h1 (dvd_mul_right q₁ _)
      have h2 := dvd_mul_modInv_add_one hq₁1 hrcop.1
      have hsum := dvd_add h1' h2
      have halg2 : (r * modInv x (q₁ * q₂) + 1) + (r * modInv r q₁ + 1) =
          r * (modInv x (q₁ * q₂) + modInv r q₁) := by
        calc (r * modInv x (q₁ * q₂) + 1) + (r * modInv r q₁ + 1)
            = r * (modInv x (q₁ * q₂) + modInv r q₁) + (1 + 1) := by ring
          _ = r * (modInv x (q₁ * q₂) + modInv r q₁) := by rw [poly_add_self, add_zero]
      rw [halg2] at hsum
      exact hrcop.1.symm.dvd_of_dvd_mul_left hsum
    have hdvd_inv₂ : q₂ ∣ modInv x (q₁ * q₂) + modInv (r + Δ) q₂ := by
      have h1 : q₂ ∣ x * modInv x (q₁ * q₂) + 1 :=
        dvd_trans (dvd_mul_left q₂ q₁) (dvd_mul_modInv_add_one hq12_deg hx.2)
      have hx_q2 : x = q₂ + (r + Δ) := by
        rw [hx_eq]; dsimp [Δ]
        calc q₁ + r = (q₂ + q₂) + (q₁ + r) := by rw [poly_add_self, zero_add]
          _ = q₂ + (r + (q₁ + q₂)) := by ring
      have h1' : q₂ ∣ (r + Δ) * modInv x (q₁ * q₂) + 1 := by
        have halg : (r + Δ) * modInv x (q₁ * q₂) + 1 =
            (x * modInv x (q₁ * q₂) + 1) + q₂ * modInv x (q₁ * q₂) := by
          calc (r + Δ) * modInv x (q₁ * q₂) + 1
              = (r + Δ) * modInv x (q₁ * q₂) + 1 +
                  (q₂ * modInv x (q₁ * q₂) + q₂ * modInv x (q₁ * q₂)) := by
                    rw [poly_add_self, add_zero]
            _ = ((q₂ + (r + Δ)) * modInv x (q₁ * q₂) + 1) + q₂ * modInv x (q₁ * q₂) := by ring
            _ = (x * modInv x (q₁ * q₂) + 1) + q₂ * modInv x (q₁ * q₂) := by rw [← hx_q2]
        rw [halg]
        exact dvd_add h1 (dvd_mul_right q₂ _)
      have h2 := dvd_mul_modInv_add_one hq₂1 hrcop.2
      have hsum := dvd_add h1' h2
      have halg2 : ((r + Δ) * modInv x (q₁ * q₂) + 1) + ((r + Δ) * modInv (r + Δ) q₂ + 1) =
          (r + Δ) * (modInv x (q₁ * q₂) + modInv (r + Δ) q₂) := by
        calc ((r + Δ) * modInv x (q₁ * q₂) + 1) + ((r + Δ) * modInv (r + Δ) q₂ + 1)
            = (r + Δ) * (modInv x (q₁ * q₂) + modInv (r + Δ) q₂) + (1 + 1) := by ring
          _ = (r + Δ) * (modInv x (q₁ * q₂) + modInv (r + Δ) q₂) := by rw [poly_add_self, add_zero]
      rw [halg2] at hsum
      exact hrcop.2.symm.dvd_of_dvd_mul_left hsum
    have hpsi₁ : psi q₁ (a * modInv x (q₁ * q₂) * modInv q₂ q₁) = psi q₁ (c₁ * modInv r q₁) := by
      rw [hinv_q₂]
      apply psi_congr
      have hc₁_div : q₁ ∣ (a * modInv Δ q₁) + c₁ := by
        use (a * modInv Δ q₁) /ₘ q₁
        have hq := Polynomial.modByMonic_add_div (a * modInv Δ q₁) q₁
        dsimp [c₁]
        calc a * modInv Δ q₁ + (a * modInv Δ q₁) %ₘ q₁
            = ((a * modInv Δ q₁) %ₘ q₁ + q₁ * ((a * modInv Δ q₁) /ₘ q₁)) +
                (a * modInv Δ q₁) %ₘ q₁ := by nth_rw 1 [← hq]
          _ = q₁ * ((a * modInv Δ q₁) /ₘ q₁) +
                ((a * modInv Δ q₁) %ₘ q₁ + (a * modInv Δ q₁) %ₘ q₁) := by ring
          _ = q₁ * ((a * modInv Δ q₁) /ₘ q₁) := by rw [poly_add_self, add_zero]
      have halg : a * modInv x (q₁ * q₂) * modInv Δ q₁ + c₁ * modInv r q₁ =
          (a * modInv Δ q₁) * (modInv x (q₁ * q₂) + modInv r q₁) +
          ((a * modInv Δ q₁) + c₁) * modInv r q₁ := by
        calc a * modInv x (q₁ * q₂) * modInv Δ q₁ + c₁ * modInv r q₁
            = a * modInv x (q₁ * q₂) * modInv Δ q₁ + c₁ * modInv r q₁ +
                (a * modInv Δ q₁ * modInv r q₁ + a * modInv Δ q₁ * modInv r q₁) := by
                  rw [poly_add_self, add_zero]
          _ = (a * modInv Δ q₁) * (modInv x (q₁ * q₂) + modInv r q₁) +
                ((a * modInv Δ q₁) + c₁) * modInv r q₁ := by ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_inv₁ _) (dvd_mul_of_dvd_left hc₁_div _)
    have hpsi₂ : psi q₂ (a * modInv x (q₁ * q₂) * modInv q₁ q₂) =
        psi q₂ (c₂ * modInv (r + Δ) q₂) := by
      rw [hinv_q₁]
      apply psi_congr
      have hc₂_div : q₂ ∣ (a * modInv Δ q₂) + c₂ := by
        use (a * modInv Δ q₂) /ₘ q₂
        have hq := Polynomial.modByMonic_add_div (a * modInv Δ q₂) q₂
        dsimp [c₂]
        calc a * modInv Δ q₂ + (a * modInv Δ q₂) %ₘ q₂
            = ((a * modInv Δ q₂) %ₘ q₂ + q₂ * ((a * modInv Δ q₂) /ₘ q₂)) +
                (a * modInv Δ q₂) %ₘ q₂ := by nth_rw 1 [← hq]
          _ = q₂ * ((a * modInv Δ q₂) /ₘ q₂) +
                ((a * modInv Δ q₂) %ₘ q₂ + (a * modInv Δ q₂) %ₘ q₂) := by ring
          _ = q₂ * ((a * modInv Δ q₂) /ₘ q₂) := by rw [poly_add_self, add_zero]
      have halg : a * modInv x (q₁ * q₂) * modInv Δ q₂ + c₂ * modInv (r + Δ) q₂ =
          (a * modInv Δ q₂) * (modInv x (q₁ * q₂) + modInv (r + Δ) q₂) +
          ((a * modInv Δ q₂) + c₂) * modInv (r + Δ) q₂ := by
        calc a * modInv x (q₁ * q₂) * modInv Δ q₂ + c₂ * modInv (r + Δ) q₂
            = a * modInv x (q₁ * q₂) * modInv Δ q₂ + c₂ * modInv (r + Δ) q₂ +
                (a * modInv Δ q₂ * modInv (r + Δ) q₂ + a * modInv Δ q₂ * modInv (r + Δ) q₂) := by
                  rw [poly_add_self, add_zero]
          _ = (a * modInv Δ q₂) * (modInv x (q₁ * q₂) + modInv (r + Δ) q₂) +
                ((a * modInv Δ q₂) + c₂) * modInv (r + Δ) q₂ := by ring
      rw [halg]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_inv₂ _) (dvd_mul_of_dvd_left hc₂_div _)
    rw [hpsi₁, hpsi₂]

end F2ShortKloosterman
