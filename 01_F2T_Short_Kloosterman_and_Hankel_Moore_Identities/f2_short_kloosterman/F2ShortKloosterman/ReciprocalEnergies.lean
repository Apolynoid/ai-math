module

public import F2ShortKloosterman.Preliminaries
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.EuclideanDomain

/-!
# Characteristic-2 Linearization and Explicit Modular Reciprocal Energies

This module formalizes Section 3 of *Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the
Quarter-Root Threshold and Characteristic-2 Structural Identities*:

* `modReciprocalEnergy M Z n` (`E_{+, n}^{mod M}(Z̄)`): the `n`-fold modular reciprocal energy.
* **Lemma 3.1** (`lemma_3_1_four_point_reciprocal_energy`): explicit `2^{o(m)}`-free four-point
  reciprocal energy bound `E_{+, 4}^{mod M}(Y''̄) ≤ (6 + m_Y^4) |Y|^2` up to `|Y| ≤ |M|^{1/3}`,
  via characteristic-2 cross-term annihilation `(c + x)^2 = c^2 + x^2`, `𝔽₂`-linear operator
  kernel dominance, rectangle divisor factorization `(δ₁(x+z)+x^2)(δ₂(x+z)+z^2) = x^2 z^2`,
  `τ(f g) ≤ τ(f) τ(g)`, `τ(x^2) ≤ τ₃(x)`, and `∑_{0 ≠ x ∈ 𝒫_{< m_Y}} τ₃(x) ≤ m_Y^2 2^{m_Y}`.
* **Lemma 3.2** (`lemma_3_2_prime_reciprocal_wick`): variable-order characteristic-2 prime
  reciprocal Wick bound `E_{+, 2 s₀}^{mod M}(𝒬̄) ≤ (2 s₀ - 1)!! |𝒬|^{s₀} ≤ (2 s₀)^{s₀} |𝒬|^{s₀}`
  whenever `(2 s₀ - 1) k < deg M`.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-! ## Definition of `2s`-Fold Modular Reciprocal Energy -/

open Classical in
/-- The `n`-fold modular reciprocal energy
`E_{+, n}^{mod M}(Z̄) = #{(z₁, ..., z_n) ∈ Z^n : ∑_{i=1}^n z̄_{i, M} ≡ 0 (mod M)}`. -/
noncomputable def modReciprocalEnergy (M : F2Poly) (Z : Finset F2Poly) (n : ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin n => Z)).filter
    (fun z => M ∣ ∑ i : Fin n, modInv (z i) M)).card

/-- Odd double factorial `(2 s - 1)!!` (with `(-1)!! = 1`). -/
def oddDoubleFactorial : ℕ → ℕ
  | 0 => 1
  | s + 1 => (2 * s + 1) * oddDoubleFactorial s

theorem oddDoubleFactorial_le_pow (s : ℕ) : oddDoubleFactorial s ≤ (2 * s) ^ s := by
  induction s with
  | zero => simp [oddDoubleFactorial]
  | succ s ih =>
    simp only [oddDoubleFactorial]
    have h1 : 2 * s + 1 ≤ 2 * (s + 1) := by omega
    have h2 : (2 * s) ^ s ≤ (2 * (s + 1)) ^ s :=
      Nat.pow_le_pow_left (by omega) s
    calc (2 * s + 1) * oddDoubleFactorial s
        ≤ (2 * (s + 1)) * (2 * s) ^ s := Nat.mul_le_mul h1 ih
      _ ≤ (2 * (s + 1)) * (2 * (s + 1)) ^ s := Nat.mul_le_mul_left _ h2
      _ = (2 * (s + 1)) ^ (s + 1) := by rw [pow_succ']

/-! ## Monic Divisor Functions `τ(f)` and `τ₃(f)` on `𝔽₂[T]` -/

open Classical in
/-- The finite set of nonzero (equivalently monic) divisors of `f ∈ 𝔽₂[T]`. -/
noncomputable def monicDivisors (f : F2Poly) : Finset F2Poly :=
  (polySpace (f.natDegree + 1)).filter (fun d => d ≠ 0 ∧ d ∣ f)

open Classical in
/-- Ordered monic triples `((a, b), c)` multiplying to `f`. -/
noncomputable def tau3Triples (f : F2Poly) : Finset ((F2Poly × F2Poly) × F2Poly) :=
  ((monicDivisors f ×ˢ monicDivisors f) ×ˢ monicDivisors f).filter
    (fun t => t.1.1 * t.1.2 * t.2 = f)

open Classical in
theorem mem_monicDivisors_iff {f d : F2Poly} (hf : f ≠ 0) :
    d ∈ monicDivisors f ↔ d ∣ f := by
  simp only [monicDivisors, Finset.mem_filter, mem_polySpace_iff]
  constructor
  · exact fun h => h.2.2
  · intro hdvd
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hf (zero_dvd_iff.mp hdvd)
    have hdeg : d.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hf
    refine ⟨?_, hd0, hdvd⟩
    rw [degree_eq_natDegree hd0]
    exact_mod_cast Nat.lt_succ_of_le hdeg

private theorem mul_divByMonic_of_dvd {g f : F2Poly} (hg : g ≠ 0) (hdvd : g ∣ f) :
    g * (f /ₘ g) = f := by
  have hmod : f %ₘ g = 0 := (dvd_iff_modByMonic_eq_zero hg).mp hdvd
  have hq := Polynomial.modByMonic_add_div f g
  rwa [hmod, zero_add] at hq

open Classical in
private theorem gcd_div_coprime {D f : F2Poly} (hf : f ≠ 0) :
    let g := EuclideanDomain.gcd D f
    g ≠ 0 ∧ g * (D /ₘ g) = D ∧ g * (f /ₘ g) = f ∧ IsCoprime (D /ₘ g) (f /ₘ g) := by
  intro g
  have hg0 : g ≠ 0 := by
    intro h
    exact hf ((EuclideanDomain.gcd_eq_zero_iff.mp h).2)
  have hdD : g ∣ D := EuclideanDomain.gcd_dvd_left D f
  have hdf : g ∣ f := EuclideanDomain.gcd_dvd_right D f
  have hD_eq : g * (D /ₘ g) = D := mul_divByMonic_of_dvd hg0 hdD
  have hf_eq : g * (f /ₘ g) = f := mul_divByMonic_of_dvd hg0 hdf
  refine ⟨hg0, hD_eq, hf_eq, ?_⟩
  let gA := EuclideanDomain.gcdA D f
  let gB := EuclideanDomain.gcdB D f
  have hab : g = D * gA + f * gB := EuclideanDomain.gcd_eq_gcd_ab D f
  have hmul : g * 1 = g * (gA * (D /ₘ g) + gB * (f /ₘ g)) := by
    calc g * 1 = g := mul_one g
      _ = D * gA + f * gB := hab
      _ = (g * (D /ₘ g)) * gA + (g * (f /ₘ g)) * gB := by rw [hD_eq, hf_eq]
      _ = g * (gA * (D /ₘ g) + gB * (f /ₘ g)) := by ring
  exact ⟨gA, gB, (mul_left_cancel₀ hg0 hmul).symm⟩

open Classical in
/-- Sub-multiplicativity `τ(f h) ≤ τ(f) τ(h)` on `𝔽₂[T] \ {0}`. -/
theorem card_monicDivisors_mul_le {f h : F2Poly} (hf : f ≠ 0) (hh : h ≠ 0) :
    (monicDivisors (f * h)).card ≤ (monicDivisors f).card * (monicDivisors h).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun D => (EuclideanDomain.gcd D f, D /ₘ EuclideanDomain.gcd D f)) ?_ ?_
  · intro D hD
    rw [Finset.mem_coe] at hD ⊢
    have hdvd : D ∣ f * h := (mem_monicDivisors_iff (mul_ne_zero hf hh)).mp hD
    obtain ⟨hg0, hD_eq, hf_eq, hcop⟩ := gcd_div_coprime (D := D) hf
    let g := EuclideanDomain.gcd D f
    rw [Finset.mem_product, mem_monicDivisors_iff hf, mem_monicDivisors_iff hh]
    refine ⟨EuclideanDomain.gcd_dvd_right D f, ?_⟩
    rcases hdvd with ⟨q, hq⟩
    have hmul : g * ((D /ₘ g) * q) = g * ((f /ₘ g) * h) := by
      calc g * ((D /ₘ g) * q) = (g * (D /ₘ g)) * q := by ring
        _ = D * q := by rw [hD_eq]
        _ = f * h := hq.symm
        _ = (g * (f /ₘ g)) * h := by nth_rw 1 [← hf_eq]
        _ = g * ((f /ₘ g) * h) := by ring
    have hdvd' : (D /ₘ g) ∣ (f /ₘ g) * h := ⟨q, (mul_left_cancel₀ hg0 hmul).symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd'
  · intro D₁ hD₁ D₂ hD₂ heq
    obtain ⟨_, hD₁_eq, _, _⟩ := gcd_div_coprime (D := D₁) hf
    obtain ⟨_, hD₂_eq, _, _⟩ := gcd_div_coprime (D := D₂) hf
    have h1 : EuclideanDomain.gcd D₁ f = EuclideanDomain.gcd D₂ f := congrArg Prod.fst heq
    have h2 : D₁ /ₘ EuclideanDomain.gcd D₁ f = D₂ /ₘ EuclideanDomain.gcd D₂ f :=
      congrArg Prod.snd heq
    calc D₁ = EuclideanDomain.gcd D₁ f * (D₁ /ₘ EuclideanDomain.gcd D₁ f) := hD₁_eq.symm
      _ = EuclideanDomain.gcd D₂ f * (D₂ /ₘ EuclideanDomain.gcd D₂ f) := by rw [h2, h1]
      _ = D₂ := hD₂_eq

open Classical in
/-- Divisor inequality `τ(x^2) ≤ τ₃(x)` for all `x ∈ 𝔽₂[T] \ {0}`. -/
theorem card_monicDivisors_sq_le_tau3 {x : F2Poly} (hx : x ≠ 0) :
    (monicDivisors (x ^ 2)).card ≤ (tau3Triples x).card := by
  let mapD : F2Poly → (F2Poly × F2Poly) × F2Poly := fun D =>
    let a := EuclideanDomain.gcd D x
    let b := D /ₘ a
    let e := a /ₘ b
    let u := x /ₘ a
    ((b, e), u)
  refine Finset.card_le_card_of_injOn mapD ?_ ?_
  · intro D hD
    rw [Finset.mem_coe] at hD ⊢
    have hdvd : D ∣ x ^ 2 := (mem_monicDivisors_iff (pow_ne_zero 2 hx)).mp hD
    have hD0 : D ≠ 0 := by
      rintro rfl; exact pow_ne_zero 2 hx (zero_dvd_iff.mp hdvd)
    obtain ⟨ha0, hD_eq, hx_eq, hcop⟩ := gcd_div_coprime (D := D) hx
    have hb0 : D /ₘ EuclideanDomain.gcd D x ≠ 0 := by
      intro hb
      rw [hb, mul_zero] at hD_eq
      exact hD0 hD_eq.symm
    rcases hdvd with ⟨q, hq⟩
    have hmul : EuclideanDomain.gcd D x * ((D /ₘ EuclideanDomain.gcd D x) * q) =
        EuclideanDomain.gcd D x * ((x /ₘ EuclideanDomain.gcd D x) ^ 2 *
          EuclideanDomain.gcd D x) := by
      calc EuclideanDomain.gcd D x * ((D /ₘ EuclideanDomain.gcd D x) * q)
          = (EuclideanDomain.gcd D x * (D /ₘ EuclideanDomain.gcd D x)) * q := by ring
        _ = D * q := by rw [hD_eq]
        _ = x ^ 2 := hq.symm
        _ = (EuclideanDomain.gcd D x * (x /ₘ EuclideanDomain.gcd D x)) ^ 2 := by
              nth_rw 1 [← hx_eq]
        _ = EuclideanDomain.gcd D x * ((x /ₘ EuclideanDomain.gcd D x) ^ 2 *
              EuclideanDomain.gcd D x) := by ring
    have hba : (D /ₘ EuclideanDomain.gcd D x) ∣ EuclideanDomain.gcd D x :=
      (hcop.pow_right (n := 2)).dvd_of_dvd_mul_left ⟨q, (mul_left_cancel₀ ha0 hmul).symm⟩
    have hbe : (D /ₘ EuclideanDomain.gcd D x) *
        (EuclideanDomain.gcd D x /ₘ (D /ₘ EuclideanDomain.gcd D x)) =
        EuclideanDomain.gcd D x :=
      mul_divByMonic_of_dvd hb0 hba
    have hprod : (D /ₘ EuclideanDomain.gcd D x) *
        (EuclideanDomain.gcd D x /ₘ (D /ₘ EuclideanDomain.gcd D x)) *
        (x /ₘ EuclideanDomain.gcd D x) = x := by
      rw [hbe, hx_eq]
    let b₀ := D /ₘ EuclideanDomain.gcd D x
    let e₀ := EuclideanDomain.gcd D x /ₘ b₀
    let u₀ := x /ₘ EuclideanDomain.gcd D x
    have hprod' : b₀ * e₀ * u₀ = x := hprod
    simp only [tau3Triples, Finset.mem_filter, Finset.mem_product, mem_monicDivisors_iff hx, mapD]
    exact ⟨⟨⟨⟨e₀ * u₀, by calc x = b₀ * e₀ * u₀ := hprod'.symm
                               _ = b₀ * (e₀ * u₀) := by ring⟩,
             ⟨b₀ * u₀, by calc x = b₀ * e₀ * u₀ := hprod'.symm
                               _ = e₀ * (b₀ * u₀) := by ring⟩⟩,
             ⟨b₀ * e₀, by calc x = b₀ * e₀ * u₀ := hprod'.symm
                               _ = u₀ * (b₀ * e₀) := by ring⟩⟩, hprod'⟩
  · intro D₁ hD₁ D₂ hD₂ heq
    rw [Finset.mem_coe] at hD₁ hD₂
    have hdvd₁ : D₁ ∣ x ^ 2 := (mem_monicDivisors_iff (pow_ne_zero 2 hx)).mp hD₁
    have hdvd₂ : D₂ ∣ x ^ 2 := (mem_monicDivisors_iff (pow_ne_zero 2 hx)).mp hD₂
    have hD₁0 : D₁ ≠ 0 := by rintro rfl; exact pow_ne_zero 2 hx (zero_dvd_iff.mp hdvd₁)
    have hD₂0 : D₂ ≠ 0 := by rintro rfl; exact pow_ne_zero 2 hx (zero_dvd_iff.mp hdvd₂)
    obtain ⟨ha₁0, hD₁_eq, hx₁_eq, hcop₁⟩ := gcd_div_coprime (D := D₁) hx
    obtain ⟨ha₂0, hD₂_eq, hx₂_eq, hcop₂⟩ := gcd_div_coprime (D := D₂) hx
    have hb₁0 : D₁ /ₘ EuclideanDomain.gcd D₁ x ≠ 0 := by
      intro h; rw [h, mul_zero] at hD₁_eq; exact hD₁0 hD₁_eq.symm
    have hb₂0 : D₂ /ₘ EuclideanDomain.gcd D₂ x ≠ 0 := by
      intro h; rw [h, mul_zero] at hD₂_eq; exact hD₂0 hD₂_eq.symm
    rcases hdvd₁ with ⟨q₁, hq₁⟩
    have hba₁ : (D₁ /ₘ EuclideanDomain.gcd D₁ x) ∣ EuclideanDomain.gcd D₁ x := by
      have hm : EuclideanDomain.gcd D₁ x * ((D₁ /ₘ EuclideanDomain.gcd D₁ x) * q₁) =
          EuclideanDomain.gcd D₁ x * ((x /ₘ EuclideanDomain.gcd D₁ x) ^ 2 *
            EuclideanDomain.gcd D₁ x) := by
        calc EuclideanDomain.gcd D₁ x * ((D₁ /ₘ EuclideanDomain.gcd D₁ x) * q₁)
            = D₁ * q₁ := by rw [← mul_assoc, hD₁_eq]
          _ = x ^ 2 := hq₁.symm
          _ = (EuclideanDomain.gcd D₁ x * (x /ₘ EuclideanDomain.gcd D₁ x)) ^ 2 := by
                nth_rw 1 [← hx₁_eq]
          _ = EuclideanDomain.gcd D₁ x * ((x /ₘ EuclideanDomain.gcd D₁ x) ^ 2 *
                EuclideanDomain.gcd D₁ x) := by ring
      exact (hcop₁.pow_right (n := 2)).dvd_of_dvd_mul_left ⟨q₁, (mul_left_cancel₀ ha₁0 hm).symm⟩
    rcases hdvd₂ with ⟨q₂, hq₂⟩
    have hba₂ : (D₂ /ₘ EuclideanDomain.gcd D₂ x) ∣ EuclideanDomain.gcd D₂ x := by
      have hm : EuclideanDomain.gcd D₂ x * ((D₂ /ₘ EuclideanDomain.gcd D₂ x) * q₂) =
          EuclideanDomain.gcd D₂ x * ((x /ₘ EuclideanDomain.gcd D₂ x) ^ 2 *
            EuclideanDomain.gcd D₂ x) := by
        calc EuclideanDomain.gcd D₂ x * ((D₂ /ₘ EuclideanDomain.gcd D₂ x) * q₂)
            = D₂ * q₂ := by rw [← mul_assoc, hD₂_eq]
          _ = x ^ 2 := hq₂.symm
          _ = (EuclideanDomain.gcd D₂ x * (x /ₘ EuclideanDomain.gcd D₂ x)) ^ 2 := by
                nth_rw 1 [← hx₂_eq]
          _ = EuclideanDomain.gcd D₂ x * ((x /ₘ EuclideanDomain.gcd D₂ x) ^ 2 *
                EuclideanDomain.gcd D₂ x) := by ring
      exact (hcop₂.pow_right (n := 2)).dvd_of_dvd_mul_left ⟨q₂, (mul_left_cancel₀ ha₂0 hm).symm⟩
    have hbe₁ := mul_divByMonic_of_dvd hb₁0 hba₁
    have hbe₂ := mul_divByMonic_of_dvd hb₂0 hba₂
    have heq_b : D₁ /ₘ EuclideanDomain.gcd D₁ x = D₂ /ₘ EuclideanDomain.gcd D₂ x :=
      congrArg (fun t => t.1.1) heq
    have heq_e : EuclideanDomain.gcd D₁ x /ₘ (D₁ /ₘ EuclideanDomain.gcd D₁ x) =
        EuclideanDomain.gcd D₂ x /ₘ (D₂ /ₘ EuclideanDomain.gcd D₂ x) :=
      congrArg (fun t => t.1.2) heq
    calc D₁ = EuclideanDomain.gcd D₁ x * (D₁ /ₘ EuclideanDomain.gcd D₁ x) := hD₁_eq.symm
      _ = ((D₁ /ₘ EuclideanDomain.gcd D₁ x) *
            (EuclideanDomain.gcd D₁ x /ₘ (D₁ /ₘ EuclideanDomain.gcd D₁ x))) *
            (D₁ /ₘ EuclideanDomain.gcd D₁ x) := by nth_rw 1 [← hbe₁]
      _ = ((D₂ /ₘ EuclideanDomain.gcd D₂ x) *
            (EuclideanDomain.gcd D₂ x /ₘ (D₂ /ₘ EuclideanDomain.gcd D₂ x))) *
            (D₂ /ₘ EuclideanDomain.gcd D₂ x) := by rw [heq_e, heq_b]
      _ = EuclideanDomain.gcd D₂ x * (D₂ /ₘ EuclideanDomain.gcd D₂ x) := by rw [hbe₂]
      _ = D₂ := hD₂_eq

open Classical in
/-- Sum of `τ₃(x)` across `0 ≠ x ∈ 𝒫_{< m_Y}` satisfies `∑ τ₃(x) ≤ m_Y^2 · 2^{m_Y}`. -/
theorem sum_tau3_polySpace_le (m_Y : ℕ) :
    ∑ x ∈ (polySpace m_Y).erase 0, (tau3Triples x).card ≤ m_Y ^ 2 * 2 ^ m_Y := by
  by_cases hm0 : m_Y = 0
  · subst hm0
    have h0 : (polySpace 0).erase 0 = ∅ := by simp [polySpace]
    simp [h0]
  have hm1 : 1 ≤ m_Y := Nat.pos_of_ne_zero hm0
  rw [← Finset.card_biUnion]
  · let idxSet := (Finset.range m_Y ×ˢ Finset.range m_Y).filter (fun p => p.1 + p.2 < m_Y)
    let fiber : ℕ × ℕ → Finset ((F2Poly × F2Poly) × F2Poly) := fun p =>
      (monicShell p.1 ×ˢ monicShell p.2) ×ˢ polySpace (m_Y - p.1 - p.2)
    let bigSet := idxSet.biUnion fiber
    have hsub : ((polySpace m_Y).erase 0).biUnion tau3Triples ⊆ bigSet := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨x, hx_mem, htx⟩
      rcases Finset.mem_erase.mp hx_mem with ⟨hx0, hx_ps⟩
      simp only [tau3Triples, Finset.mem_filter] at htx
      have hprod : t.1.1 * t.1.2 * t.2 = x := htx.2
      have ha0 : t.1.1 ≠ 0 := by
        intro h; rw [h, zero_mul, zero_mul] at hprod; exact hx0 hprod.symm
      have hb0 : t.1.2 ≠ 0 := by
        intro h; rw [h, mul_zero, zero_mul] at hprod; exact hx0 hprod.symm
      have hc0 : t.2 ≠ 0 := by
        intro h; rw [h, mul_zero] at hprod; exact hx0 hprod.symm
      have hx_deg : x.natDegree < m_Y := natDegree_lt_of_mem_polySpace hm1 hx_ps
      have hdeg_sum : t.1.1.natDegree + t.1.2.natDegree + t.2.natDegree = x.natDegree := by
        rw [← hprod, natDegree_mul (mul_ne_zero ha0 hb0) hc0, natDegree_mul ha0 hb0]
      rw [Finset.mem_biUnion]
      refine ⟨(t.1.1.natDegree, t.1.2.natDegree), ?_, ?_⟩
      · simp only [idxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · simp only [fiber, Finset.mem_product]
        refine ⟨⟨mem_monicShell_iff.mpr ⟨monic_of_ne_zero ha0, rfl⟩,
                 mem_monicShell_iff.mpr ⟨monic_of_ne_zero hb0, rfl⟩⟩, ?_⟩
        rw [mem_polySpace_iff, degree_eq_natDegree hc0]
        exact_mod_cast (by omega : t.2.natDegree < m_Y - t.1.1.natDegree - t.1.2.natDegree)
    have hidx_le : idxSet.card ≤ m_Y ^ 2 := by
      calc idxSet.card ≤ (Finset.range m_Y ×ˢ Finset.range m_Y).card :=
            Finset.card_filter_le _ _
        _ = m_Y ^ 2 := by simp [Finset.card_product, sq]
    calc (((polySpace m_Y).erase 0).biUnion tau3Triples).card
        ≤ bigSet.card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ idxSet, (fiber p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ idxSet, 2 ^ m_Y := by
          apply Finset.sum_le_sum
          intro p hp
          have hp_lt : p.1 + p.2 < m_Y := (Finset.mem_filter.mp hp).2
          dsimp [fiber]
          rw [Finset.card_product, Finset.card_product,
            card_monicShell, card_monicShell, card_polySpace, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = idxSet.card * 2 ^ m_Y := by simp
      _ ≤ m_Y ^ 2 * 2 ^ m_Y := Nat.mul_le_mul_right _ hidx_le
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [tau3Triples, Finset.mem_filter] at ht1 ht2
    exact hne (ht1.2.symm.trans ht2.2)

/-! ## Proof of Lemma 3.1: Explicit Four-Point Reciprocal Energy Bound -/

/-- Exact characteristic-2 rectangle factorization identity (Equation (3.4)):
whenever `δ₁ z (z + δ₂) = δ₂ x (x + δ₁)` in `𝔽₂[T]`,
`(δ₁(x + z) + x^2)(δ₂(x + z) + z^2) = x^2 z^2`. -/
theorem char2_rectangle_factorization {δ₁ δ₂ x z : F2Poly}
    (hker : δ₁ * z * (z + δ₂) = δ₂ * x * (x + δ₁)) :
    (δ₁ * (x + z) + x ^ 2) * (δ₂ * (x + z) + z ^ 2) = x ^ 2 * z ^ 2 := by
  have hzero : δ₁ * z * (z + δ₂) + δ₂ * x * (x + δ₁) = 0 :=
    (poly_add_eq_zero_iff _ _).mpr hker
  calc (δ₁ * (x + z) + x ^ 2) * (δ₂ * (x + z) + z ^ 2)
      = (x + z) * (δ₁ * z * (z + δ₂) + δ₂ * x * (x + δ₁)) + x ^ 2 * z ^ 2 := by ring
    _ = x ^ 2 * z ^ 2 := by rw [hzero, mul_zero, zero_add]

/-- Homogeneous characteristic-2 kernel tuples `((δ₁, δ₂), (x, z))` in
`((𝒫_{< m_Y} \ {0})²) × 𝒫_{< m_Y}²` satisfying `δ₁ z (z + δ₂) = δ₂ x (x + δ₁)`. -/
private noncomputable def homKernelTuples (m_Y : ℕ) :
    Finset ((F2Poly × F2Poly) × (F2Poly × F2Poly)) :=
  let P := polySpace m_Y
  let Pnz := P.erase 0
  (((Pnz ×ˢ Pnz) ×ˢ (P ×ˢ P))).filter
    (fun t => t.1.1 * t.2.2 * (t.2.2 + t.1.2) = t.1.2 * t.2.1 * (t.2.1 + t.1.1))

private def isHomKernelBoundary (t : (F2Poly × F2Poly) × (F2Poly × F2Poly)) : Prop :=
  t.2.1 = 0 ∨ t.2.1 = t.1.1 ∨ t.2.2 = 0 ∨ t.2.2 = t.1.2

open Classical in
private theorem card_homKernel_boundary_diag_le (m_Y : ℕ) :
    ((homKernelTuples m_Y).filter isHomKernelBoundary).card +
      ((homKernelTuples m_Y).filter (fun t => ¬ isHomKernelBoundary t ∧ t.2.1 = t.2.2)).card ≤
    4 * (2 ^ m_Y) ^ 2 + (2 ^ m_Y) ^ 2 := by
  let P := polySpace m_Y
  let Pnz := P.erase 0
  let V := P ×ˢ P
  let Ktot := homKernelTuples m_Y
  let K2a := Ktot.filter isHomKernelBoundary
  let K2b := Ktot.filter (fun t => ¬ isHomKernelBoundary t ∧ t.2.1 = t.2.2)
  have hK2a_le : K2a.card ≤ 4 * (2 ^ m_Y) ^ 2 := by
    let Bset := ((P ×ˢ P) ×ˢ (Finset.range 2 ×ˢ Finset.range 2))
    have hB_card : Bset.card = 4 * (2 ^ m_Y) ^ 2 := by
      simp [Bset, Finset.card_product, P, card_polySpace]
      ring
    rw [← hB_card]
    refine Finset.card_le_card_of_injOn
      (fun t => (t.1, (if t.2.1 = 0 then 0 else 1, if t.2.2 = 0 then 0 else 1))) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      simp only [K2a, Ktot, homKernelTuples, Finset.mem_filter, Finset.mem_product] at ht
      have h1 := (Finset.mem_erase.mp ht.1.1.1.1).2
      have h2 := (Finset.mem_erase.mp ht.1.1.1.2).2
      simp only [Bset, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> split_ifs <;> omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      have hboth : ∀ t ∈ K2a, (t.2.1 = 0 ∨ t.2.1 = t.1.1) ∧ (t.2.2 = 0 ∨ t.2.2 = t.1.2) := by
        intro t ht
        simp only [K2a, Ktot, homKernelTuples, isHomKernelBoundary,
          Finset.mem_filter, Finset.mem_product] at ht
        have hd10 : t.1.1 ≠ 0 := (Finset.mem_erase.mp ht.1.1.1.1).1
        have hd20 : t.1.2 ≠ 0 := (Finset.mem_erase.mp ht.1.1.1.2).1
        have heq_ker := ht.1.2
        rcases ht.2 with hx0 | hxd | hz0 | hzd
        · rw [hx0, mul_zero, zero_mul] at heq_ker
          rcases mul_eq_zero.mp heq_ker with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact False.elim (hd10 h1)
            · exact ⟨Or.inl hx0, Or.inl h2⟩
          · exact ⟨Or.inl hx0, Or.inr ((poly_add_eq_zero_iff _ _).mp h3)⟩
        · rw [hxd, poly_add_self, mul_zero] at heq_ker
          rcases mul_eq_zero.mp heq_ker with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact False.elim (hd10 h1)
            · exact ⟨Or.inr hxd, Or.inl h2⟩
          · exact ⟨Or.inr hxd, Or.inr ((poly_add_eq_zero_iff _ _).mp h3)⟩
        · rw [hz0, mul_zero, zero_mul] at heq_ker
          rcases mul_eq_zero.mp heq_ker.symm with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact False.elim (hd20 h1)
            · exact ⟨Or.inl h2, Or.inl hz0⟩
          · exact ⟨Or.inr ((poly_add_eq_zero_iff _ _).mp h3), Or.inl hz0⟩
        · rw [hzd, poly_add_self, mul_zero] at heq_ker
          rcases mul_eq_zero.mp heq_ker.symm with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact False.elim (hd20 h1)
            · exact ⟨Or.inl h2, Or.inr hzd⟩
          · exact ⟨Or.inr ((poly_add_eq_zero_iff _ _).mp h3), Or.inr hzd⟩
      obtain ⟨hx₁, hz₁⟩ := hboth t₁ ht₁
      obtain ⟨hx₂, hz₂⟩ := hboth t₂ ht₂
      simp only [K2a, Ktot, homKernelTuples, Finset.mem_filter, Finset.mem_product] at ht₁ ht₂
      have hd1_nz : t₁.1.1 ≠ 0 := (Finset.mem_erase.mp ht₁.1.1.1.1).1
      have hd2_nz : t₁.1.2 ≠ 0 := (Finset.mem_erase.mp ht₁.1.1.1.2).1
      dsimp only at heq
      have h1eq : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
      have h11eq : t₁.1.1 = t₂.1.1 := (Prod.mk.inj h1eq).1
      have h12eq : t₁.1.2 = t₂.1.2 := (Prod.mk.inj h1eq).2
      have hb_eq := (Prod.mk.inj heq).2
      have hbx : (if t₁.2.1 = 0 then (0 : ℕ) else 1) = (if t₂.2.1 = 0 then 0 else 1) :=
        (Prod.mk.inj hb_eq).1
      have hbz : (if t₁.2.2 = 0 then (0 : ℕ) else 1) = (if t₂.2.2 = 0 then 0 else 1) :=
        (Prod.mk.inj hb_eq).2
      have hx_eq : t₁.2.1 = t₂.2.1 := by
        rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2, ← h11eq] at hbx; simp [hd1_nz] at hbx
        · rw [h1, h2] at hbx; simp [hd1_nz] at hbx
        · rw [h1, h2, h11eq]
      have hz_eq : t₁.2.2 = t₂.2.2 := by
        rcases hz₁ with h1 | h1 <;> rcases hz₂ with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2, ← h12eq] at hbz; simp [hd2_nz] at hbz
        · rw [h1, h2] at hbz; simp [hd2_nz] at hbz
        · rw [h1, h2, h12eq]
      exact Prod.ext h1eq (Prod.ext hx_eq hz_eq)
  have hK2b_le : K2b.card ≤ (2 ^ m_Y) ^ 2 := by
    have hV_card : V.card = (2 ^ m_Y) ^ 2 := by
      simp [V, P, Finset.card_product, card_polySpace, sq]
    rw [← hV_card]
    refine Finset.card_le_card_of_injOn (fun t => (t.1.1, t.2.1)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      simp only [K2b, Ktot, homKernelTuples, V, P, Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨(Finset.mem_erase.mp ht.1.1.1.1).2, ht.1.1.2.1⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      have hdiag : ∀ t ∈ K2b, t.1.1 = t.1.2 ∧ t.2.1 = t.2.2 := by
        intro t ht
        simp only [K2b, Ktot, homKernelTuples, isHomKernelBoundary, Finset.mem_filter] at ht
        push Not at ht
        have hx_eq_z : t.2.1 = t.2.2 := ht.2.2
        have hx0 : t.2.1 ≠ 0 := ht.2.1.1
        have hker := ht.1.2
        rw [← hx_eq_z] at hker
        have hdiff : (t.1.1 + t.1.2) * t.2.1 ^ 2 = 0 := by
          rw [← poly_sub_eq_add t.1.1 t.1.2]
          linear_combination hker
        rcases mul_eq_zero.mp hdiff with hd12 | hx2
        · exact ⟨(poly_add_eq_zero_iff _ _).mp hd12, hx_eq_z⟩
        · exact False.elim (pow_ne_zero 2 hx0 hx2)
      obtain ⟨hd₁, hxz₁⟩ := hdiag t₁ ht₁
      obtain ⟨hd₂, hxz₂⟩ := hdiag t₂ ht₂
      dsimp only at heq
      have h1 : t₁.1.1 = t₂.1.1 := (Prod.mk.inj heq).1
      have h2 : t₁.2.1 = t₂.2.1 := (Prod.mk.inj heq).2
      have h12 : t₁.1.2 = t₂.1.2 := by rw [← hd₁, ← hd₂, h1]
      have h22 : t₁.2.2 = t₂.2.2 := by rw [← hxz₁, ← hxz₂, h2]
      exact Prod.ext (Prod.ext h1 h12) (Prod.ext h2 h22)
  exact Nat.add_le_add hK2a_le hK2b_le

open Classical in
private theorem card_homKernel_interior_le (m_Y : ℕ) :
    ((homKernelTuples m_Y).filter
      (fun t => ¬ isHomKernelBoundary t ∧ t.2.1 ≠ t.2.2)).card ≤
    m_Y ^ 4 * (2 ^ m_Y) ^ 2 := by
  let Pnz := (polySpace m_Y).erase 0
  let Ktot := homKernelTuples m_Y
  let K2c := Ktot.filter (fun t => ¬ isHomKernelBoundary t ∧ t.2.1 ≠ t.2.2)
  let XZset := (Pnz ×ˢ Pnz).filter (fun xz => xz.1 ≠ xz.2)
  let rectSet := XZset.sigma (fun xz => monicDivisors (xz.1 ^ 2 * xz.2 ^ 2))
  have hK2c_inj : K2c.card ≤ rectSet.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => ⟨t.2, t.1.1 * (t.2.1 + t.2.2) + t.2.1 ^ 2⟩) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      simp only [K2c, Ktot, homKernelTuples, isHomKernelBoundary,
        Finset.mem_filter, Finset.mem_product] at ht
      push Not at ht
      have hx0 : t.2.1 ≠ 0 := ht.2.1.1
      have hz0 : t.2.2 ≠ 0 := ht.2.1.2.2.1
      have hxz_ne : t.2.1 ≠ t.2.2 := ht.2.2
      have hrect := char2_rectangle_factorization ht.1.2
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · simp only [XZset, Finset.mem_filter, Finset.mem_product, Pnz, Finset.mem_erase]
        have hV_mem := ht.1.1.2
        exact ⟨⟨⟨hx0, hV_mem.1⟩, ⟨hz0, hV_mem.2⟩⟩, hxz_ne⟩
      · rw [mem_monicDivisors_iff (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hz0))]
        exact ⟨t.1.2 * (t.2.1 + t.2.2) + t.2.2 ^ 2, hrect.symm⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe] at ht₁ ht₂
      simp only [K2c, Ktot, homKernelTuples, isHomKernelBoundary, Finset.mem_filter] at ht₁ ht₂
      push Not at ht₁ ht₂
      have hpair := Sigma.mk.inj_iff.mp heq
      have hxz_eq : t₁.2 = t₂.2 := hpair.1
      have hD₁_eq : t₁.1.1 * (t₁.2.1 + t₁.2.2) + t₁.2.1 ^ 2 =
          t₂.1.1 * (t₂.2.1 + t₂.2.2) + t₂.2.1 ^ 2 := eq_of_heq hpair.2
      have hxz1 : t₁.2.1 = t₂.2.1 := congrArg Prod.fst hxz_eq
      have hxz2 : t₁.2.2 = t₂.2.2 := congrArg Prod.snd hxz_eq
      rw [← hxz1, ← hxz2] at hD₁_eq
      have hx0 : t₁.2.1 ≠ 0 := ht₁.2.1.1
      have hz0 : t₁.2.2 ≠ 0 := ht₁.2.1.2.2.1
      have hsum_ne : t₁.2.1 + t₁.2.2 ≠ 0 :=
        fun h => ht₁.2.2 ((poly_add_eq_zero_iff _ _).mp h)
      have hd1_mul : t₁.1.1 * (t₁.2.1 + t₁.2.2) = t₂.1.1 * (t₁.2.1 + t₁.2.2) :=
        add_right_cancel hD₁_eq
      have hd1_eq : t₁.1.1 = t₂.1.1 := mul_right_cancel₀ hsum_ne hd1_mul
      have hrect₁ := char2_rectangle_factorization ht₁.1.2
      have hrect₂ := char2_rectangle_factorization ht₂.1.2
      rw [← hxz1, ← hxz2, ← hd1_eq] at hrect₂
      have hD1_nz : t₁.1.1 * (t₁.2.1 + t₁.2.2) + t₁.2.1 ^ 2 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrect₁
        exact mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hz0) hrect₁.symm
      have hD2_eq : t₁.1.2 * (t₁.2.1 + t₁.2.2) + t₁.2.2 ^ 2 =
          t₂.1.2 * (t₁.2.1 + t₁.2.2) + t₁.2.2 ^ 2 :=
        mul_left_cancel₀ hD1_nz (hrect₁.trans hrect₂.symm)
      have hd2_eq : t₁.1.2 = t₂.1.2 :=
        mul_right_cancel₀ hsum_ne (add_right_cancel hD2_eq)
      exact Prod.ext (Prod.ext hd1_eq hd2_eq) hxz_eq
  have hrect_le : rectSet.card ≤ m_Y ^ 4 * (2 ^ m_Y) ^ 2 := by
    rw [Finset.card_sigma]
    calc ∑ xz ∈ XZset, (monicDivisors (xz.1 ^ 2 * xz.2 ^ 2)).card
        ≤ ∑ xz ∈ Pnz ×ˢ Pnz, (monicDivisors (xz.1 ^ 2 * xz.2 ^ 2)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ xz ∈ Pnz ×ˢ Pnz, (tau3Triples xz.1).card * (tau3Triples xz.2).card := by
          apply Finset.sum_le_sum
          intro xz hxz
          simp only [Finset.mem_product, Pnz, Finset.mem_erase] at hxz
          have hx0 := hxz.1.1
          have hz0 := hxz.2.1
          exact le_trans (card_monicDivisors_mul_le (pow_ne_zero 2 hx0) (pow_ne_zero 2 hz0))
            (Nat.mul_le_mul (card_monicDivisors_sq_le_tau3 hx0)
                            (card_monicDivisors_sq_le_tau3 hz0))
      _ = (∑ x ∈ Pnz, (tau3Triples x).card) * (∑ z ∈ Pnz, (tau3Triples z).card) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp
          rw [← Finset.mul_sum]
      _ ≤ (m_Y ^ 2 * 2 ^ m_Y) * (m_Y ^ 2 * 2 ^ m_Y) :=
          Nat.mul_le_mul (sum_tau3_polySpace_le m_Y) (sum_tau3_polySpace_le m_Y)
      _ = m_Y ^ 4 * (2 ^ m_Y) ^ 2 := by ring
  exact le_trans hK2c_inj hrect_le

open Classical in
private theorem card_homKernelTuples_le (m_Y : ℕ) :
    (homKernelTuples m_Y).card ≤ (5 + m_Y ^ 4) * (2 ^ m_Y) ^ 2 := by
  let Ktot := homKernelTuples m_Y
  let K2a := Ktot.filter isHomKernelBoundary
  let K2b := Ktot.filter (fun t => ¬ isHomKernelBoundary t ∧ t.2.1 = t.2.2)
  let K2c := Ktot.filter (fun t => ¬ isHomKernelBoundary t ∧ t.2.1 ≠ t.2.2)
  have hcov : Ktot ⊆ (K2a ∪ K2b) ∪ K2c := by
    intro t ht
    simp only [K2a, K2b, K2c, Finset.mem_union, Finset.mem_filter]
    by_cases hb : isHomKernelBoundary t
    · exact Or.inl (Or.inl ⟨ht, hb⟩)
    · by_cases hd : t.2.1 = t.2.2
      · exact Or.inl (Or.inr ⟨ht, hb, hd⟩)
      · exact Or.inr ⟨ht, hb, hd⟩
  calc Ktot.card ≤ ((K2a ∪ K2b) ∪ K2c).card := Finset.card_le_card hcov
    _ ≤ (K2a ∪ K2b).card + K2c.card := Finset.card_union_le _ _
    _ ≤ (K2a.card + K2b.card) + K2c.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (4 * (2 ^ m_Y) ^ 2 + (2 ^ m_Y) ^ 2) + m_Y ^ 4 * (2 ^ m_Y) ^ 2 :=
        Nat.add_le_add (card_homKernel_boundary_diag_le m_Y) (card_homKernel_interior_le m_Y)
    _ = (5 + m_Y ^ 4) * (2 ^ m_Y) ^ 2 := by ring

private theorem dvd_cleared_modInv_pair {M y₁ y₂ : F2Poly}
    (hM1 : 1 ≤ M.natDegree) (hc1 : IsCoprime y₁ M) (hc2 : IsCoprime y₂ M) :
    M ∣ (y₁ * y₂) * (modInv y₁ M + modInv y₂ M) + (y₁ + y₂) := by
  have hd1 := dvd_mul_modInv_add_one hM1 hc1
  have hd2 := dvd_mul_modInv_add_one hM1 hc2
  have halg : (y₁ * y₂) * (modInv y₁ M + modInv y₂ M) + (y₁ + y₂) =
      y₂ * (y₁ * modInv y₁ M + 1) + y₁ * (y₂ * modInv y₂ M + 1) := by ring
  rw [halg]
  exact dvd_add (dvd_mul_of_dvd_right hd1 y₂) (dvd_mul_of_dvd_right hd2 y₁)

open Classical in
private theorem card_four_energy_diag_le {d_M m_Y : ℕ} {M c : F2Poly} {Y'' : Finset F2Poly}
    (hdM : 6 ≤ d_M) (hM : M ∈ monicShell d_M) (hmY_ub : 3 * m_Y ≤ d_M)
    (hY'' : Y'' ⊆ (ultrametricBox c m_Y).filter (fun y => IsCoprime y M)) :
    (((Fintype.piFinset (fun _ : Fin 4 => Y'')).filter
        (fun y => M ∣ ∑ i : Fin 4, modInv (y i) M)).filter
      (fun y => y 0 = y 2)).card ≤ (2 ^ m_Y) ^ 2 := by
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM0 : M ≠ 0 := (mem_monicShell_iff.mp hM).1.ne_zero
  have hM1 : 1 ≤ M.natDegree := by omega
  have hy_props : ∀ {y : F2Poly}, y ∈ Y'' → c + y ∈ polySpace m_Y ∧ IsCoprime y M := by
    intro y hy
    have hmem := Finset.mem_filter.mp (hY'' hy)
    exact ⟨mem_ultrametricBox_iff.mp hmem.1, hmem.2⟩
  have hcard_prod : (Y'' ×ˢ Y'').card ≤ (2 ^ m_Y) ^ 2 := by
    rw [Finset.card_product]
    have hsub : Y''.card ≤ 2 ^ m_Y := by
      calc Y''.card ≤ ((ultrametricBox c m_Y).filter (fun y => IsCoprime y M)).card :=
            Finset.card_le_card hY''
        _ ≤ (ultrametricBox c m_Y).card := Finset.card_filter_le _ _
        _ = 2 ^ m_Y := card_ultrametricBox c m_Y
    rw [sq]
    exact Nat.mul_le_mul hsub hsub
  refine le_trans (Finset.card_le_card_of_injOn (fun y => (y 0, y 1)) ?_ ?_) hcard_prod
  · intro y hy
    rw [Finset.mem_coe] at hy ⊢
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hy
    exact Finset.mem_product.mpr ⟨hy.1.1 0, hy.1.1 1⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_coe] at hy₁ hy₂
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hy₁ hy₂
    have h0eq : y₁ 0 = y₂ 0 := congrArg Prod.fst heq
    have h1eq : y₁ 1 = y₂ 1 := congrArg Prod.snd heq
    have h13 : ∀ y : Fin 4 → F2Poly,
        (∀ i, y i ∈ Y'') → (M ∣ ∑ i : Fin 4, modInv (y i) M) → y 0 = y 2 → y 1 = y 3 := by
      intro y hall hdvd h02
      have hf4 : (∑ i : Fin 4, modInv (y i) M) =
          (modInv (y 0) M + modInv (y 2) M) + (modInv (y 1) M + modInv (y 3) M) := by
        rw [Fin.sum_univ_four]; ring
      rw [hf4, h02, poly_add_self, zero_add] at hdvd
      have hmul_dvd : M ∣ (y 1 * y 3) * (modInv (y 1) M + modInv (y 3) M) :=
        dvd_mul_of_dvd_right hdvd (y 1 * y 3)
      have hcl := dvd_cleared_modInv_pair hM1 (hy_props (hall 1)).2 (hy_props (hall 3)).2
      have hdvd_diff : M ∣ y 1 + y 3 := by
        have hsum := dvd_add hmul_dvd hcl
        rwa [poly_add_cancel_left] at hsum
      have hdiff_P : y 1 + y 3 ∈ polySpace m_Y := by
        have halg : y 1 + y 3 = (c + y 1) + (c + y 3) := by
          calc y 1 + y 3 = (c + c) + (y 1 + y 3) := by rw [poly_add_self, zero_add]
            _ = (c + y 1) + (c + y 3) := by ring
        rw [halg]
        exact add_mem_polySpace (hy_props (hall 1)).1 (hy_props (hall 3)).1
      have hdiff_M : y 1 + y 3 ∈ polySpace M.natDegree := by
        rw [mem_polySpace_iff]
        exact lt_trans (mem_polySpace_iff.mp hdiff_P)
          (by rw [hM_deg]; exact_mod_cast (by omega : m_Y < d_M))
      have hmod0 : (y 1 + y 3) %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hdvd_diff
      rw [modByMonic_eq_self_of_mem_polySpace hM1 hdiff_M] at hmod0
      exact (poly_add_eq_zero_iff _ _).mp hmod0
    have hy₁_13 := h13 y₁ hy₁.1.1 hy₁.1.2 hy₁.2
    have hy₂_13 := h13 y₂ hy₂.1.1 hy₂.1.2 hy₂.2
    funext i
    fin_cases i
    · exact h0eq
    · exact h1eq
    · change y₁ 2 = y₂ 2
      rw [← hy₁.2, ← hy₂.2, h0eq]
    · change y₁ 3 = y₂ 3
      rw [← hy₁_13, ← hy₂_13, h1eq]

private theorem offdiag_cleared_eq {d_M m_Y : ℕ} {M c : F2Poly} {y : Fin 4 → F2Poly}
    (hdM : 6 ≤ d_M) (hM : M ∈ monicShell d_M)
    (hmY_pos : 1 ≤ m_Y) (hmY_ub : 3 * m_Y ≤ d_M)
    (hyP : ∀ i : Fin 4, c + y i ∈ polySpace m_Y)
    (hyCop : ∀ i : Fin 4, IsCoprime (y i) M)
    (hdvd : M ∣ ∑ i : Fin 4, modInv (y i) M) :
    (y 0 + y 2) * ((c + y 1) ^ 2 + (y 1 + y 3) * (c + y 1)) +
      (y 1 + y 3) * ((c + y 0) ^ 2 + (y 0 + y 2) * (c + y 0)) =
      (((y 0 + y 2) + (y 1 + y 3)) * c ^ 2) %ₘ M := by
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM0 : M ≠ 0 := (mem_monicShell_iff.mp hM).1.ne_zero
  have hM1 : 1 ≤ M.natDegree := by omega
  let δ₁ := y 0 + y 2
  let δ₂ := y 1 + y 3
  let x := c + y 0
  let z := c + y 1
  have hd1_P : δ₁ ∈ polySpace m_Y := by
    have halg : δ₁ = (c + y 0) + (c + y 2) := by
      dsimp [δ₁]
      calc y 0 + y 2 = (c + c) + (y 0 + y 2) := by rw [poly_add_self, zero_add]
        _ = (c + y 0) + (c + y 2) := by ring
    rw [halg]; exact add_mem_polySpace (hyP 0) (hyP 2)
  have hd2_P : δ₂ ∈ polySpace m_Y := by
    have halg : δ₂ = (c + y 1) + (c + y 3) := by
      dsimp [δ₂]
      calc y 1 + y 3 = (c + c) + (y 1 + y 3) := by rw [poly_add_self, zero_add]
        _ = (c + y 1) + (c + y 3) := by ring
    rw [halg]; exact add_mem_polySpace (hyP 1) (hyP 3)
  have hy0_eq : y 0 = c + x := (poly_add_cancel_left c (y 0)).symm
  have hy1_eq : y 1 = c + z := (poly_add_cancel_left c (y 1)).symm
  have hy2_eq : y 2 = c + x + δ₁ := by
    dsimp [x, δ₁]
    calc y 2 = (c + c) + (y 0 + y 0) + y 2 := by
          rw [poly_add_self, poly_add_self, add_zero, zero_add]
      _ = c + (c + y 0) + (y 0 + y 2) := by ring
  have hy3_eq : y 3 = c + z + δ₂ := by
    dsimp [z, δ₂]
    calc y 3 = (c + c) + (y 1 + y 1) + y 3 := by
          rw [poly_add_self, poly_add_self, add_zero, zero_add]
      _ = c + (c + y 1) + (y 1 + y 3) := by ring
  have hcl02 := dvd_cleared_modInv_pair hM1 (hyCop 0) (hyCop 2)
  have hcl13 := dvd_cleared_modInv_pair hM1 (hyCop 1) (hyCop 3)
  have hf4 : (∑ i : Fin 4, modInv (y i) M) =
      (modInv (y 0) M + modInv (y 2) M) + (modInv (y 1) M + modInv (y 3) M) := by
    rw [Fin.sum_univ_four]; ring
  rw [hf4] at hdvd
  have hmul_all : M ∣ (y 0 * y 2 * (y 1 * y 3)) *
      ((modInv (y 0) M + modInv (y 2) M) + (modInv (y 1) M + modInv (y 3) M)) :=
    dvd_mul_of_dvd_right hdvd _
  have hdvd_cleared : M ∣ δ₁ * (y 1 * y 3) + δ₂ * (y 0 * y 2) := by
    have hsum := dvd_add hmul_all
      (dvd_add (dvd_mul_of_dvd_left hcl02 (y 1 * y 3))
               (dvd_mul_of_dvd_left hcl13 (y 0 * y 2)))
    have halg : (y 0 * y 2 * (y 1 * y 3)) *
          ((modInv (y 0) M + modInv (y 2) M) + (modInv (y 1) M + modInv (y 3) M)) +
        (((y 0 * y 2) * (modInv (y 0) M + modInv (y 2) M) + δ₁) * (y 1 * y 3) +
         ((y 1 * y 3) * (modInv (y 1) M + modInv (y 3) M) + δ₂) * (y 0 * y 2)) =
        δ₁ * (y 1 * y 3) + δ₂ * (y 0 * y 2) := by
      let P02 := (y 0 * y 2) * (modInv (y 0) M + modInv (y 2) M) * (y 1 * y 3)
      let P13 := (y 1 * y 3) * (modInv (y 1) M + modInv (y 3) M) * (y 0 * y 2)
      calc (y 0 * y 2 * (y 1 * y 3)) *
            ((modInv (y 0) M + modInv (y 2) M) + (modInv (y 1) M + modInv (y 3) M)) +
          (((y 0 * y 2) * (modInv (y 0) M + modInv (y 2) M) + δ₁) * (y 1 * y 3) +
           ((y 1 * y 3) * (modInv (y 1) M + modInv (y 3) M) + δ₂) * (y 0 * y 2))
          = (P02 + P02) + (P13 + P13) + (δ₁ * (y 1 * y 3) + δ₂ * (y 0 * y 2)) := by
              dsimp [P02, P13]; ring
        _ = δ₁ * (y 1 * y 3) + δ₂ * (y 0 * y 2) := by
              rw [poly_add_self, poly_add_self, add_zero, zero_add]
    rwa [halg] at hsum
  have hexpand : δ₁ * (y 1 * y 3) + δ₂ * (y 0 * y 2) =
      (δ₁ * (z ^ 2 + δ₂ * z) + δ₂ * (x ^ 2 + δ₁ * x)) + (δ₁ + δ₂) * c ^ 2 := by
    rw [hy0_eq, hy1_eq, hy2_eq, hy3_eq]
    have hcz : (c + z) * (c + z + δ₂) = c ^ 2 + δ₂ * c + (z ^ 2 + δ₂ * z) := by
      calc (c + z) * (c + z + δ₂) = (c + z) ^ 2 + δ₂ * (c + z) := by ring
        _ = c ^ 2 + z ^ 2 + δ₂ * (c + z) := by rw [poly_add_sq]
        _ = c ^ 2 + δ₂ * c + (z ^ 2 + δ₂ * z) := by ring
    have hcx : (c + x) * (c + x + δ₁) = c ^ 2 + δ₁ * c + (x ^ 2 + δ₁ * x) := by
      calc (c + x) * (c + x + δ₁) = (c + x) ^ 2 + δ₁ * (c + x) := by ring
        _ = c ^ 2 + x ^ 2 + δ₁ * (c + x) := by rw [poly_add_sq]
        _ = c ^ 2 + δ₁ * c + (x ^ 2 + δ₁ * x) := by ring
    rw [hcz, hcx]
    calc δ₁ * (c ^ 2 + δ₂ * c + (z ^ 2 + δ₂ * z)) +
          δ₂ * (c ^ 2 + δ₁ * c + (x ^ 2 + δ₁ * x))
        = (δ₁ * (z ^ 2 + δ₂ * z) + δ₂ * (x ^ 2 + δ₁ * x)) +
            (δ₁ + δ₂) * c ^ 2 + (δ₁ * δ₂ * c + δ₁ * δ₂ * c) := by ring
      _ = (δ₁ * (z ^ 2 + δ₂ * z) + δ₂ * (x ^ 2 + δ₁ * x)) + (δ₁ + δ₂) * c ^ 2 := by
            rw [poly_add_self, add_zero]
  rw [hexpand] at hdvd_cleared
  have hterm_mem : ∀ u v w : F2Poly, u ∈ polySpace m_Y → v ∈ polySpace m_Y →
      w ∈ polySpace m_Y → u * v * w ∈ polySpace M.natDegree := by
    intro u v w hu hv hw
    rw [mem_polySpace_iff]
    by_cases huz : u = 0; · simp [huz]
    by_cases hvz : v = 0; · simp [hvz]
    by_cases hwz : w = 0; · simp [hwz]
    rw [degree_mul, degree_mul, degree_eq_natDegree huz,
      degree_eq_natDegree hvz, degree_eq_natDegree hwz, hM_deg]
    have du := natDegree_lt_of_mem_polySpace hmY_pos hu
    have dv := natDegree_lt_of_mem_polySpace hmY_pos hv
    have dw := natDegree_lt_of_mem_polySpace hmY_pos hw
    exact_mod_cast (by omega : u.natDegree + v.natDegree + w.natDegree < d_M)
  have hL_mem : δ₁ * (z ^ 2 + δ₂ * z) + δ₂ * (x ^ 2 + δ₁ * x) ∈ polySpace M.natDegree := by
    have h1 : δ₁ * (z ^ 2 + δ₂ * z) = δ₁ * z * z + δ₁ * δ₂ * z := by ring
    have h2 : δ₂ * (x ^ 2 + δ₁ * x) = δ₂ * x * x + δ₂ * δ₁ * x := by ring
    rw [h1, h2]
    exact add_mem_polySpace
      (add_mem_polySpace (hterm_mem δ₁ z z hd1_P (hyP 1) (hyP 1))
                         (hterm_mem δ₁ δ₂ z hd1_P hd2_P (hyP 1)))
      (add_mem_polySpace (hterm_mem δ₂ x x hd2_P (hyP 0) (hyP 0))
                         (hterm_mem δ₂ δ₁ x hd2_P hd1_P (hyP 0)))
  have hmod_eq :
      ((δ₁ * (z ^ 2 + δ₂ * z) + δ₂ * (x ^ 2 + δ₁ * x)) + (δ₁ + δ₂) * c ^ 2) %ₘ M = 0 :=
    (dvd_iff_modByMonic_eq_zero hM0).mp hdvd_cleared
  rw [add_modByMonic_eq hM0, modByMonic_eq_self_of_mem_polySpace hM1 hL_mem] at hmod_eq
  exact (poly_add_eq_zero_iff _ _).mp hmod_eq

open Classical in
/-- **Lemma 3.1 (`lem:four-energy`): Explicit `2^{o(m)}`-free four-point reciprocal energy
up to `|Y| ≤ |M|^{1/3}`.**
For `M ∈ ℳ_{d_M}` with `d_M ≥ 6`, `1 ≤ m_Y ≤ ⌊d_M / 3⌋`, any center `c ∈ 𝔽₂[T]`,
`Y := c + 𝒫_{< m_Y}`, and any subset `Y'' ⊆ {y ∈ Y : gcd(y, M) = 1}`,
`E_{+, 4}^{mod M}(Y''̄) ≤ (6 + m_Y^4) |Y|^2`. -/
theorem lemma_3_1_four_point_reciprocal_energy {d_M m_Y : ℕ} {M c : F2Poly}
    {Y'' : Finset F2Poly}
    (hdM : 6 ≤ d_M) (hM : M ∈ monicShell d_M)
    (hmY_pos : 1 ≤ m_Y) (hmY_ub : 3 * m_Y ≤ d_M)
    (hY'' : Y'' ⊆ (ultrametricBox c m_Y).filter (fun y => IsCoprime y M)) :
    modReciprocalEnergy M Y'' 4 ≤ (6 + m_Y ^ 4) * (ultrametricBox c m_Y).card ^ 2 := by
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM0 : M ≠ 0 := (mem_monicShell_iff.mp hM).1.ne_zero
  have hM1 : 1 ≤ M.natDegree := by omega
  let P := polySpace m_Y
  let Pnz := P.erase 0
  let V := P ×ˢ P
  let L : F2Poly → F2Poly → F2Poly → F2Poly → F2Poly := fun δ₁ δ₂ x z =>
    δ₁ * (z ^ 2 + δ₂ * z) + δ₂ * (x ^ 2 + δ₁ * x)
  have hL_add : ∀ δ₁ δ₂ x₁ x₂ z₁ z₂ : F2Poly,
      L δ₁ δ₂ (x₁ + x₂) (z₁ + z₂) = L δ₁ δ₂ x₁ z₁ + L δ₁ δ₂ x₂ z₂ := by
    intro δ₁ δ₂ x₁ x₂ z₁ z₂
    dsimp [L]
    rw [poly_add_sq x₁ x₂, poly_add_sq z₁ z₂]
    ring
  let Eset := (Fintype.piFinset (fun _ : Fin 4 => Y'')).filter
    (fun y => M ∣ ∑ i : Fin 4, modInv (y i) M)
  let E0 := Eset.filter (fun y => y 0 = y 2)
  let E1 := Eset.filter (fun y => y 0 ≠ y 2)
  have hE_split : Eset.card = E0.card + E1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [E0, E1, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro y hy0 hy1
      simp only [E0, E1, Finset.mem_filter] at hy0 hy1
      exact hy1.2 hy0.2
  have hfin4_sum : ∀ f : Fin 4 → F2Poly,
      (∑ i : Fin 4, f i) = (f 0 + f 2) + (f 1 + f 3) := by
    intro f
    rw [Fin.sum_univ_four]
    ring
  have hy_props : ∀ {y : F2Poly}, y ∈ Y'' → c + y ∈ P ∧ IsCoprime y M := by
    intro y hy
    have hmem := Finset.mem_filter.mp (hY'' hy)
    exact ⟨mem_ultrametricBox_iff.mp hmem.1, hmem.2⟩
  have hE0_le : E0.card ≤ (2 ^ m_Y) ^ 2 := card_four_energy_diag_le hdM hM hmY_ub hY''
  -- Case 2 (`E1`): map `y ∈ E1` to `((δ₁, δ₂), (x, z)) ∈ (Pnz ×ˢ Pnz) ×ˢ V`:
  let R_rhs : F2Poly → F2Poly → F2Poly := fun δ₁ δ₂ => ((δ₁ + δ₂) * c ^ 2) %ₘ M
  let inhomFiber : F2Poly × F2Poly → Finset (F2Poly × F2Poly) := fun d =>
    V.filter (fun xz => L d.1 d.2 xz.1 xz.2 = R_rhs d.1 d.2)
  let homKer : F2Poly × F2Poly → Finset (F2Poly × F2Poly) := fun d =>
    V.filter (fun xz => L d.1 d.2 xz.1 xz.2 = 0)
  have hE1_to_inhom : E1.card ≤ ∑ d ∈ Pnz ×ˢ Pnz, (inhomFiber d).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun y => ⟨(y 0 + y 2, y 1 + y 3), (c + y 0, c + y 1)⟩) ?_ ?_
    · intro y hy
      rw [Finset.mem_coe] at hy ⊢
      simp only [E1, Eset, Finset.mem_filter, Fintype.mem_piFinset] at hy
      obtain ⟨⟨hall, hdvd⟩, hne02⟩ := hy
      have h0P := (hy_props (hall 0)).1
      have h1P := (hy_props (hall 1)).1
      have h2P := (hy_props (hall 2)).1
      have h3P := (hy_props (hall 3)).1
      have hd1_P : y 0 + y 2 ∈ P := by
        have halg : y 0 + y 2 = (c + y 0) + (c + y 2) := by
          calc y 0 + y 2 = (c + c) + (y 0 + y 2) := by rw [poly_add_self, zero_add]
            _ = (c + y 0) + (c + y 2) := by ring
        rw [halg]; exact add_mem_polySpace h0P h2P
      have hd2_P : y 1 + y 3 ∈ P := by
        have halg : y 1 + y 3 = (c + y 1) + (c + y 3) := by
          calc y 1 + y 3 = (c + c) + (y 1 + y 3) := by rw [poly_add_self, zero_add]
            _ = (c + y 1) + (c + y 3) := by ring
        rw [halg]; exact add_mem_polySpace h1P h3P
      have hd1_nz : y 0 + y 2 ≠ 0 := fun h => hne02 ((poly_add_eq_zero_iff _ _).mp h)
      have hd2_nz : y 1 + y 3 ≠ 0 := by
        intro h13z
        have h13eq : y 1 = y 3 := (poly_add_eq_zero_iff _ _).mp h13z
        rw [hfin4_sum, h13eq, poly_add_self, add_zero] at hdvd
        have hmul_dvd : M ∣ (y 0 * y 2) * (modInv (y 0) M + modInv (y 2) M) :=
          dvd_mul_of_dvd_right hdvd (y 0 * y 2)
        have hcl := dvd_cleared_modInv_pair hM1 (hy_props (hall 0)).2 (hy_props (hall 2)).2
        have hdvd02 : M ∣ y 0 + y 2 := by
          have hsum := dvd_add hmul_dvd hcl
          rwa [poly_add_cancel_left] at hsum
        have hd1_M : y 0 + y 2 ∈ polySpace M.natDegree := by
          rw [mem_polySpace_iff]
          exact lt_trans (mem_polySpace_iff.mp hd1_P)
            (by rw [hM_deg]; exact_mod_cast (by omega : m_Y < d_M))
        have hmod0 : (y 0 + y 2) %ₘ M = 0 := (dvd_iff_modByMonic_eq_zero hM0).mp hdvd02
        rw [modByMonic_eq_self_of_mem_polySpace hM1 hd1_M] at hmod0
        exact hd1_nz hmod0
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hd1_nz, hd1_P⟩,
        Finset.mem_erase.mpr ⟨hd2_nz, hd2_P⟩⟩, ?_⟩
      simp only [inhomFiber, V, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h0P, h1P⟩, offdiag_cleared_eq hdM hM hmY_pos hmY_ub
        (fun i => (hy_props (hall i)).1) (fun i => (hy_props (hall i)).2) hdvd⟩
    · intro y₁ _ y₂ _ heq
      have hpair := Sigma.mk.inj_iff.mp heq
      have hfst : (y₁ 0 + y₁ 2, y₁ 1 + y₁ 3) = (y₂ 0 + y₂ 2, y₂ 1 + y₂ 3) := hpair.1
      have hsnd : (c + y₁ 0, c + y₁ 1) = (c + y₂ 0, c + y₂ 1) := eq_of_heq hpair.2
      have hy0 : y₁ 0 = y₂ 0 := add_left_cancel (congrArg Prod.fst hsnd)
      have hy1 : y₁ 1 = y₂ 1 := add_left_cancel (congrArg Prod.snd hsnd)
      have hd1 : y₁ 0 + y₁ 2 = y₂ 0 + y₂ 2 := congrArg Prod.fst hfst
      have hd2 : y₁ 1 + y₁ 3 = y₂ 1 + y₂ 3 := congrArg Prod.snd hfst
      rw [hy0] at hd1
      rw [hy1] at hd2
      funext i
      fin_cases i
      · exact hy0
      · exact hy1
      · exact add_left_cancel hd1
      · exact add_left_cancel hd2
  -- `𝔽₂`-linearity implies `(inhomFiber d).card ≤ (homKer d).card`:
  have hinhom_le_hom : ∀ d ∈ Pnz ×ˢ Pnz, (inhomFiber d).card ≤ (homKer d).card := by
    intro d _
    by_cases hne : (inhomFiber d).Nonempty
    · rcases hne with ⟨xz₀, hxz₀⟩
      simp only [inhomFiber, Finset.mem_filter, V, Finset.mem_product] at hxz₀
      refine Finset.card_le_card_of_injOn (fun xz => (xz.1 + xz₀.1, xz.2 + xz₀.2)) ?_ ?_
      · intro xz hxz
        rw [Finset.mem_coe] at hxz ⊢
        simp only [inhomFiber, homKer, V, Finset.mem_filter, Finset.mem_product] at hxz ⊢
        refine ⟨⟨add_mem_polySpace hxz.1.1 hxz₀.1.1, add_mem_polySpace hxz.1.2 hxz₀.1.2⟩, ?_⟩
        rw [hL_add, hxz.2, hxz₀.2, poly_add_self]
      · intro xz₁ _ xz₂ _ heq
        have h1 : xz₁.1 + xz₀.1 = xz₂.1 + xz₀.1 := congrArg Prod.fst heq
        have h2 : xz₁.2 + xz₀.2 = xz₂.2 + xz₀.2 := congrArg Prod.snd heq
        exact Prod.ext (add_right_cancel h1) (add_right_cancel h2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hsum_hom_eq : (∑ d ∈ Pnz ×ˢ Pnz, (homKer d).card) = (homKernelTuples m_Y).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun s _ => (s.1, s.2)) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, homKer, Finset.mem_filter] at hs
      rw [homKernelTuples, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hs.1, hs.2.1⟩, ?_⟩
      have hL0 := hs.2.2; dsimp [L] at hL0
      have halg : s.1.1 * (s.2.2 ^ 2 + s.1.2 * s.2.2) = s.1.1 * s.2.2 * (s.2.2 + s.1.2) := by ring
      have halg2 : s.1.2 * (s.2.1 ^ 2 + s.1.1 * s.2.1) = s.1.2 * s.2.1 * (s.2.1 + s.1.1) := by ring
      rw [halg, halg2] at hL0; exact (poly_add_eq_zero_iff _ _).mp hL0
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq; cases heq; rfl
    · intro t ht
      rw [homKernelTuples, Finset.mem_filter, Finset.mem_product] at ht
      refine ⟨⟨t.1, t.2⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, homKer, Finset.mem_filter]
      refine ⟨ht.1.1, ht.1.2, ?_⟩; dsimp [L]
      have halg : t.1.1 * (t.2.2 ^ 2 + t.1.2 * t.2.2) = t.1.1 * t.2.2 * (t.2.2 + t.1.2) := by ring
      have halg2 : t.1.2 * (t.2.1 ^ 2 + t.1.1 * t.2.1) = t.1.2 * t.2.1 * (t.2.1 + t.1.1) := by ring
      rw [halg, halg2]
      exact (poly_add_eq_zero_iff _ _).mpr ht.2
  rw [card_ultrametricBox]
  change Eset.card ≤ (6 + m_Y ^ 4) * (2 ^ m_Y) ^ 2
  have hE1_le : E1.card ≤ (5 + m_Y ^ 4) * (2 ^ m_Y) ^ 2 := by
    calc E1.card ≤ ∑ d ∈ Pnz ×ˢ Pnz, (inhomFiber d).card := hE1_to_inhom
      _ ≤ ∑ d ∈ Pnz ×ˢ Pnz, (homKer d).card := Finset.sum_le_sum hinhom_le_hom
      _ = (homKernelTuples m_Y).card := hsum_hom_eq
      _ ≤ (5 + m_Y ^ 4) * (2 ^ m_Y) ^ 2 := card_homKernelTuples_le m_Y
  calc Eset.card = E0.card + E1.card := hE_split
    _ ≤ (2 ^ m_Y) ^ 2 + (5 + m_Y ^ 4) * (2 ^ m_Y) ^ 2 := Nat.add_le_add hE0_le hE1_le
    _ = (6 + m_Y ^ 4) * (2 ^ m_Y) ^ 2 := by ring

/-! ## Proof of Lemma 3.2: Variable-Order Prime Reciprocal Wick Bound -/

private theorem nsmul_f2Poly (n : ℕ) (f : F2Poly) :
    n • f = if Odd n then f else 0 := by
  induction n with
  | zero =>
    have h0 : ¬ Odd 0 := by simp
    simp [h0]
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases hn : Odd n
    · have hnot : ¬ Odd (n + 1) := Nat.not_odd_iff_even.mpr hn.add_one
      simp [hn, hnot, poly_add_self]
    · have hodd : Odd (n + 1) := (Nat.not_odd_iff_even.mp hn).add_one
      simp [hn, hodd]

open Classical in
/-- Inductive Wick bound on tuples `z : Fin (2 s) → F2Poly` in `𝒬^{2 s}` where every element
occurs with even multiplicity: cardinality is at most `(2 s - 1)!! · |𝒬|^s`. -/
theorem card_even_multiplicity_tuples_le (𝒬 : Finset F2Poly) (s : ℕ) :
    ((Fintype.piFinset (fun _ : Fin (2 * s) => 𝒬)).filter
      (fun z => ∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i => z i = q)).card))).card ≤
      oddDoubleFactorial s * 𝒬.card ^ s := by
  induction s with
  | zero =>
    simp only [Nat.mul_zero, oddDoubleFactorial, pow_zero, mul_one]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  | succ s ih =>
    let T_next := (Fintype.piFinset (fun _ : Fin (2 * (s + 1)) => 𝒬)).filter
      (fun z => ∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i => z i = q)).card))
    let T_prev := (Fintype.piFinset (fun _ : Fin (2 * s) => 𝒬)).filter
      (fun z => ∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i => z i = q)).card))
    let target := (𝒬 ×ˢ (Finset.univ : Finset (Fin (2 * s + 1)))) ×ˢ T_prev
    have hpartner_ne : ∀ z ∈ T_next,
        (Finset.univ.filter (fun j : Fin (2 * s + 1) => z j.succ = z 0)).Nonempty := by
      intro z hz
      simp only [T_next, Finset.mem_filter, Fintype.mem_piFinset] at hz
      have hz0 : z 0 ∈ 𝒬 := hz.1 0
      have heven := hz.2 (z 0) hz0
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hsing : (Finset.univ.filter (fun i : Fin (2 * (s + 1)) => z i = z 0)) = {0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine Fin.cases (by simp) (fun j => ?_) i
        constructor
        · intro hj
          have hmem : j ∈ Finset.univ.filter (fun k : Fin (2 * s + 1) => z k.succ = z 0) := by
            simp [hj]
          rw [hnot] at hmem
          exact False.elim (Finset.notMem_empty j hmem)
        · intro hj
          exact False.elim (Fin.succ_ne_zero j hj)
      rw [hsing, Finset.card_singleton] at heven
      exact Nat.not_even_one heven
    let partner : ∀ z, z ∈ T_next → Fin (2 * s + 1) := fun z hz =>
      (Finset.univ.filter (fun j : Fin (2 * s + 1) => z j.succ = z 0)).min' (hpartner_ne z hz)
    let shrink : ∀ z, z ∈ T_next → (Fin (2 * s) → F2Poly) := fun z hz i =>
      z (((partner z hz).succAbove i).succ)
    have hcard_le : T_next.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn
        (fun z => if hz : z ∈ T_next then ((z 0, partner z hz), shrink z hz)
                  else ((0, 0), fun _ => 0)) ?_ ?_
      · intro z hz
        rw [Finset.mem_coe] at hz ⊢
        simp only [hz, ↓reduceDIte, target, Finset.mem_product, Finset.mem_univ, and_true]
        have hz_mem := Finset.mem_filter.mp hz
        have hz_pi := Fintype.mem_piFinset.mp hz_mem.1
        refine ⟨hz_pi 0, ?_⟩
        simp only [T_prev, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => hz_pi _, ?_⟩
        intro q hq
        let j₀ := partner z hz
        have hj₀_spec : z j₀.succ = z 0 :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (hpartner_ne z hz))).2
        let embFn : Fin (2 * s) → Fin (2 * (s + 1)) := fun i => (j₀.succAbove i).succ
        have hemb_inj : Function.Injective embFn :=
          fun _ _ h => j₀.succAbove_right_injective (Fin.succ_injective _ h)
        let S_prev := (Finset.univ.filter (fun i : Fin (2 * s) => shrink z hz i = q)).image embFn
        let S_full := Finset.univ.filter (fun k : Fin (2 * (s + 1)) => z k = q)
        have hcard_prev : (Finset.univ.filter (fun i : Fin (2 * s) => shrink z hz i = q)).card =
            S_prev.card := (Finset.card_image_of_injective _ hemb_inj).symm
        rw [hcard_prev]
        by_cases hqz : z 0 = q
        · have hfull_eq : S_full = insert 0 (insert j₀.succ S_prev) := by
            ext k
            simp only [S_full, S_prev, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_image, embFn]
            refine Fin.cases ?_ (fun m => ?_) k
            · simp [hqz]
            · simp only [Fin.succ_ne_zero, false_or, Fin.succ_inj]
              by_cases hm : m = j₀
              · subst hm; simp [hj₀_spec, hqz]
              · simp only [hm, false_or]
                rcases Fin.exists_succAbove_eq hm with ⟨i, rfl⟩
                constructor
                · intro h; exact ⟨i, h, rfl⟩
                · rintro ⟨i', hi', heq_i⟩
                  have hii : i' = i := j₀.succAbove_right_injective heq_i
                  rwa [← hii]
          have h0_not : (0 : Fin (2 * (s + 1))) ∉ insert j₀.succ S_prev := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact Fin.succ_ne_zero j₀ h1.symm
            · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
              exact Fin.succ_ne_zero _ hi
          have hj_not : j₀.succ ∉ S_prev := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
            exact j₀.succAbove_ne i (Fin.succ_injective _ hi)
          have hcard_full : S_full.card = S_prev.card + 2 := by
            rw [hfull_eq, Finset.card_insert_of_notMem h0_not,
              Finset.card_insert_of_notMem hj_not]
          have hev_full : Even S_full.card := hz_mem.2 q hq
          rw [hcard_full] at hev_full
          rcases hev_full with ⟨m, hm⟩
          exact ⟨m - 1, by omega⟩
        · have hfull_eq : S_full = S_prev := by
            ext k
            simp only [S_full, S_prev, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, embFn]
            refine Fin.cases ?_ (fun m => ?_) k
            · simp only [hqz, false_iff]
              rintro ⟨i, _, hi⟩
              exact Fin.succ_ne_zero _ hi
            · by_cases hm : m = j₀
              · subst hm
                simp only [hj₀_spec, hqz, false_iff]
                rintro ⟨i, _, heq_s⟩
                exact j₀.succAbove_ne i (Fin.succ_injective _ heq_s)
              · rcases Fin.exists_succAbove_eq hm with ⟨i, rfl⟩
                constructor
                · intro h; exact ⟨i, h, rfl⟩
                · rintro ⟨i', hi', heq_s⟩
                  have hii : i' = i := j₀.succAbove_right_injective (Fin.succ_injective _ heq_s)
                  rwa [← hii]
          rw [← hfull_eq]
          exact hz_mem.2 q hq
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [Finset.mem_coe] at hz₁ hz₂
        have heq' : ((z₁ 0, partner z₁ hz₁), shrink z₁ hz₁) =
            ((z₂ 0, partner z₂ hz₂), shrink z₂ hz₂) := by
          simpa only [hz₁, hz₂, ↓reduceDIte] using heq
        have hq0 : z₁ 0 = z₂ 0 := congrArg (fun t => t.1.1) heq'
        have hj0 : partner z₁ hz₁ = partner z₂ hz₂ := congrArg (fun t => t.1.2) heq'
        have hsh : shrink z₁ hz₁ = shrink z₂ hz₂ := congrArg Prod.snd heq'
        let j₀ := partner z₁ hz₁
        have hj₁_eq : z₁ j₀.succ = z₁ 0 :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (hpartner_ne z₁ hz₁))).2
        have hj₂_eq : z₂ j₀.succ = z₂ 0 := by
          have h2 : z₂ (partner z₂ hz₂).succ = z₂ 0 :=
            (Finset.mem_filter.mp (Finset.min'_mem _ (hpartner_ne z₂ hz₂))).2
          rwa [← hj0] at h2
        funext k
        refine Fin.cases hq0 (fun m => ?_) k
        by_cases hm : m = j₀
        · subst hm; rw [hj₁_eq, hj₂_eq, hq0]
        · rcases Fin.exists_succAbove_eq hm with ⟨i, rfl⟩
          have hi := congrFun hsh i
          dsimp [shrink] at hi
          rwa [← hj0] at hi
    calc T_next.card ≤ target.card := hcard_le
      _ = (𝒬.card * (2 * s + 1)) * T_prev.card := by
          simp [target, Finset.card_product]
      _ ≤ (𝒬.card * (2 * s + 1)) * (oddDoubleFactorial s * 𝒬.card ^ s) :=
          Nat.mul_le_mul_left _ ih
      _ = oddDoubleFactorial (s + 1) * 𝒬.card ^ (s + 1) := by
          simp only [oddDoubleFactorial, pow_succ]
          ring

open Classical in
/-- **Lemma 3.2 (`lem:prime-wick`): Variable-order characteristic-2 prime reciprocal Wick bound.**
For `M ∈ ℳ_{d_M}`, integers `k ≥ 1` and `s₀ ≥ 2` satisfying `(2 s₀ - 1) k < d_M`, and any subset
`𝒬 ⊆ {p ∈ 𝒫_k : p ∤ M}`,
`E_{+, 2 s₀}^{mod M}(𝒬̄) ≤ (2 s₀ - 1)!! |𝒬|^{s₀} ≤ (2 s₀)^{s₀} |𝒬|^{s₀}`. -/
theorem lemma_3_2_prime_reciprocal_wick {d_M k s₀ : ℕ} {M : F2Poly} {𝒬 : Finset F2Poly}
    (hM : M ∈ monicShell d_M) (hk : 1 ≤ k) (hs₀ : 2 ≤ s₀)
    (hdeg : (2 * s₀ - 1) * k < d_M)
    (h𝒬 : 𝒬 ⊆ (primeShell k).filter (fun p => ¬ p ∣ M)) :
    modReciprocalEnergy M 𝒬 (2 * s₀) ≤ oddDoubleFactorial s₀ * 𝒬.card ^ s₀ ∧
    oddDoubleFactorial s₀ * 𝒬.card ^ s₀ ≤ (2 * s₀) ^ s₀ * 𝒬.card ^ s₀ := by
  refine ⟨?_, Nat.mul_le_mul_right _ (oddDoubleFactorial_le_pow s₀)⟩
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM0 : M ≠ 0 := (mem_monicShell_iff.mp hM).1.ne_zero
  have hd_pos : 1 ≤ d_M := by
    have h1 : 1 * 1 ≤ (2 * s₀ - 1) * k := Nat.mul_le_mul (by omega) hk
    omega
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hd_pos
  have hsub : (Fintype.piFinset (fun _ : Fin (2 * s₀) => 𝒬)).filter
      (fun z => M ∣ ∑ i : Fin (2 * s₀), modInv (z i) M) ⊆
      (Fintype.piFinset (fun _ : Fin (2 * s₀) => 𝒬)).filter
      (fun z => ∀ q ∈ 𝒬, Even ((Finset.univ.filter (fun i => z i = q)).card)) := by
    intro z hz
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hz ⊢
    refine ⟨hz.1, ?_⟩
    by_contra hnot_all_even
    push Not at hnot_all_even
    rcases hnot_all_even with ⟨q_star, hq_star_Q, hodd_star⟩
    let 𝒪 := 𝒬.filter (fun q => Odd ((Finset.univ.filter (fun i => z i = q)).card))
    have hq_star_O : q_star ∈ 𝒪 := Finset.mem_filter.mpr ⟨hq_star_Q, hodd_star⟩
    have hO_card_le : 𝒪.card ≤ 2 * s₀ := by
      calc 𝒪.card = ∑ _q ∈ 𝒪, 1 := by simp
        _ ≤ ∑ q ∈ 𝒪, (Finset.univ.filter (fun i : Fin (2 * s₀) => z i = q)).card := by
            apply Finset.sum_le_sum
            intro q hq
            rcases (Finset.mem_filter.mp hq).2 with ⟨m, hm⟩
            omega
        _ ≤ ∑ q ∈ 𝒬, (Finset.univ.filter (fun i : Fin (2 * s₀) => z i = q)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (Finset.univ : Finset (Fin (2 * s₀))).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext i
              simp [hz.1 i]
            · intro q₁ _ q₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              simp only [Finset.mem_filter] at hi1 hi2
              exact hne (hi1.2.symm.trans hi2.2)
        _ = 2 * s₀ := by simp
    have hsum_collapse : (∑ i : Fin (2 * s₀), modInv (z i) M) = ∑ q ∈ 𝒪, modInv q M := by
      have hpart : (Finset.univ : Finset (Fin (2 * s₀))) =
          𝒬.biUnion (fun q => Finset.univ.filter (fun i => z i = q)) := by
        ext i; simp [hz.1 i]
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · calc ∑ q ∈ 𝒬, ∑ i ∈ Finset.univ.filter (fun i => z i = q), modInv (z i) M
            = ∑ q ∈ 𝒬, ∑ _i ∈ Finset.univ.filter (fun i => z i = q), modInv q M := by
                refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i hi => ?_
                rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ q ∈ 𝒬, (if Odd ((Finset.univ.filter (fun i => z i = q)).card)
                        then modInv q M else 0) := by
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.sum_const, nsmul_f2Poly]
          _ = ∑ q ∈ 𝒪, modInv q M := by
                rw [← Finset.sum_filter]
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter] at hi1 hi2
        exact hne (hi1.2.symm.trans hi2.2)
    have hdvd_O : M ∣ ∑ q ∈ 𝒪, modInv q M := hsum_collapse ▸ hz.2
    have hO_props : ∀ {q : F2Poly}, q ∈ 𝒪 →
        q.Monic ∧ q.natDegree = k ∧ Irreducible q ∧ IsCoprime q M := by
      intro q hq
      have hq_filt := Finset.mem_filter.mp (h𝒬 (Finset.mem_filter.mp hq).1)
      obtain ⟨hmon, hkd, hirr⟩ := mem_primeShell_iff.mp hq_filt.1
      have hcop_q : IsCoprime q M :=
        (Irreducible.coprime_iff_not_dvd hirr).mpr hq_filt.2
      exact ⟨hmon, hkd, hirr, hcop_q⟩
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
        have halg : P_hat q * q * modInv q M + P_hat q = P_hat q * (q * modInv q M + 1) := by ring
        rw [halg]
        exact dvd_mul_of_dvd_right (dvd_mul_modInv_add_one hM1 (hO_props hq).2.2.2) (P_hat q)
      have hsum := dvd_add hmul_Pi hdiff_dvd
      rwa [poly_add_cancel_left] at hsum
    have hPhat_mem : ∀ q ∈ 𝒪, P_hat q ∈ polySpace M.natDegree := by
      intro q hq
      have hmon_prod : (P_hat q).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun r hr =>
          (hO_props (Finset.mem_of_mem_erase hr)).1
      have hdeg_prod : (P_hat q).natDegree = (𝒪.card - 1) * k := by
        dsimp [P_hat]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun r hr =>
          (hO_props (Finset.mem_of_mem_erase hr)).1]
        have hconst : ∀ r ∈ 𝒪.erase q, r.natDegree = k :=
          fun r hr => (hO_props (Finset.mem_of_mem_erase hr)).2.1
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hq,
          smul_eq_mul]
      rw [mem_polySpace_iff, degree_eq_natDegree hmon_prod.ne_zero, hdeg_prod, hM_deg]
      have hcard_pos : 1 ≤ 𝒪.card := Finset.card_pos.mpr ⟨q_star, hq_star_O⟩
      have hle1 : 𝒪.card - 1 ≤ 2 * s₀ - 1 := by omega
      have hlt_dM : (𝒪.card - 1) * k < d_M :=
        lt_of_le_of_lt (Nat.mul_le_mul_right k hle1) hdeg
      exact_mod_cast hlt_dM
    have hFO_mem : F_O ∈ polySpace M.natDegree := by
      dsimp [F_O]
      have hind : ∀ S : Finset F2Poly, (∀ q ∈ S, P_hat q ∈ polySpace M.natDegree) →
          (∑ q ∈ S, P_hat q) ∈ polySpace M.natDegree := by
        intro S
        refine Finset.induction_on S (fun _ => zero_mem_polySpace _) ?_
        intro a S hna ih hall
        rw [Finset.sum_insert hna]
        exact add_mem_polySpace (hall a (Finset.mem_insert_self a S))
          (ih fun q hq => hall q (Finset.mem_insert_of_mem hq))
      exact hind 𝒪 hPhat_mem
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
      have hmem_er : q_star ∈ 𝒪.erase q :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hq_star_O⟩
      exact Finset.dvd_prod_of_mem _ hmem_er
    have hprime_q : Prime q_star :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (hO_props hq_star_O).2.2.1
    have hex_dvd : ∃ r ∈ 𝒪.erase q_star, q_star ∣ r := by
      have hind_prod : ∀ S : Finset F2Poly, q_star ∣ ∏ r ∈ S, r → ∃ r ∈ S, q_star ∣ r := by
        intro S
        refine Finset.induction_on S ?_ ?_
        · intro hd1
          exact False.elim (hprime_q.2.1 (isUnit_of_dvd_one hd1))
        · intro a S hna ih hd
          rw [Finset.prod_insert hna] at hd
          rcases hprime_q.2.2 _ _ hd with hda | hdS
          · exact ⟨a, Finset.mem_insert_self a S, hda⟩
          · rcases ih hdS with ⟨r, hrS, hdr⟩
            exact ⟨r, Finset.mem_insert_of_mem hrS, hdr⟩
      exact hind_prod (𝒪.erase q_star) hdvd_Phat
    rcases hex_dvd with ⟨r, hr_er, hqr_dvd⟩
    have hr_O : r ∈ 𝒪 := Finset.mem_of_mem_erase hr_er
    have heq_rq : r = q_star :=
      Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (hO_props hq_star_O).1 (hO_props hr_O).1 hqr_dvd
        (by rw [(hO_props hr_O).2.1, (hO_props hq_star_O).2.1])
    exact (Finset.ne_of_mem_erase hr_er) heq_rq
  unfold modReciprocalEnergy
  exact le_trans (Finset.card_le_card hsub) (card_even_multiplicity_tuples_le 𝒬 s₀)

end F2ShortKloosterman
