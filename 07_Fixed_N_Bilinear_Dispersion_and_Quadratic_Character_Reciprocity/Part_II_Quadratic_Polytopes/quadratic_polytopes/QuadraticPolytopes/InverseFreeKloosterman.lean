module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic

/-!
# Modular-Inverse-Free Quadratic-Character Kloosterman Duality on Prime and Composite Moduli

This module formalizes **Lemma 2.1** and **Theorem 1.1(i)–(iii)** of
`paper_quadratic_duality_polytopes_countermodels.tex`:

* `stdAddChar`, `zmodAddChar`, `sum_zmodAddChar_mul` (full additive-character orthogonality on
  `ZMod c`), and `kloostermanZMod`.
* **Theorem 1.1(i)** (`thm_1_1_i_kloosterman_gram_and_unitary_barrier`, `07` Theorem 7.1(2)):
  exact Kloosterman Gram orthogonality `∑_{a ∈ ZMod p} S(a, b₁; p) conj(S(a, b₂; p)) = p(p δ - 1)`
  and the fixed-modulus unitary operator floor `N^{4/3} < N^{5/3}` for `N > 1`.
* **Lemma 2.1** (`lemma_2_1_single_prime_quadratic_kloosterman`, `07ZZ` Eq. `(7.141)`):
  `S(1, b; p) = ∑_{x ∈ ZMod p} χ_p(x^2 - 4 b) e_p(x)` for odd primes `p` and `b ≠ 0`.
* **Theorem 1.1(ii)** (`thm_1_1_ii_inverse_free_kloosterman_product`, `07` Eq. `(7.3)`):
  exact modular-inverse-free quadratic-character representation of `S(a, b₁; p) conj(S(a, b₂; p))`
  for odd primes `p` and `a, b₁, b₂ ≠ 0`.
* **Theorem 1.1(iii)** (`thm_1_1_iii_composite_fourth_power_inverse_free`, `07H` Eq. `(7.17)`):
  fourth-power square-clearing composite-modulus `p₁ p₂` inverse-free Kloosterman product identity.
-/

@[expose] public section

open Finset

namespace QuadraticPolytopes

/-! ## Section 2.1: Standard Additive Characters and Orthogonality on `ZMod c` -/

/-- Standard additive character `e_c(n) = exp(2π i n / c)`. -/
noncomputable def stdAddChar (c : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (c : ℂ))

/-- Periodic invariance `e_c(n + k c) = e_c(n)`. -/
theorem stdAddChar_add_mul (c : ℕ) (hc : c ≠ 0) (n k : ℤ) :
    stdAddChar c (n + k * (c : ℤ)) = stdAddChar c n := by
  unfold stdAddChar
  have hcℂ : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hsplit :
      2 * Real.pi * Complex.I * ((n + k * (c : ℤ) : ℤ) : ℂ) / (c : ℂ) =
        2 * Real.pi * Complex.I * (n : ℂ) / (c : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hcℂ]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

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

@[simp]
theorem zmodAddChar_zero (c : ℕ) [NeZero c] : zmodAddChar c 0 = 1 := by
  simpa using (zmodAddChar_intCast c 0).trans (by simp [stdAddChar])

/-- Homomorphism law `e_c(x + y) = e_c(x) e_c(y)`. -/
theorem zmodAddChar_add (c : ℕ) [NeZero c] (x y : ZMod c) :
    zmodAddChar c (x + y) = zmodAddChar c x * zmodAddChar c y := by
  have hx : x = ((x.val : ℤ) : ZMod c) := by simp
  have hy : y = ((y.val : ℤ) : ZMod c) := by simp
  conv_lhs => rw [hx, hy, ← Int.cast_add]
  rw [zmodAddChar_intCast]
  unfold zmodAddChar stdAddChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Conjugation symmetry `conj(e_c(x)) = e_c(-x)`. -/
theorem star_zmodAddChar (c : ℕ) [NeZero c] (x : ZMod c) :
    starRingEnd ℂ (zmodAddChar c x) = zmodAddChar c (-x) := by
  have hx : -x = ((-(x.val : ℤ) : ℤ) : ZMod c) := by simp
  rw [hx, zmodAddChar_intCast]
  unfold zmodAddChar stdAddChar
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]
  ring

/-- For `z ≠ 0` in `ZMod c`, `e_c(z) ≠ 1`. -/
theorem zmodAddChar_ne_one_of_ne_zero (c : ℕ) [NeZero c] {z : ZMod c} (hz : z ≠ 0) :
    zmodAddChar c z ≠ 1 := by
  intro heq
  unfold zmodAddChar stdAddChar at heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  push_cast at hk
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi0) Complex.I_ne_zero
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hval_eq : ((z.val : ℤ) : ℂ) = (k * (c : ℤ) : ℤ) := by
    apply mul_left_cancel₀ hpi
    push_cast
    have h1 :
        (2 * (Real.pi : ℂ) * Complex.I) * ((z.val : ℂ) / (c : ℂ)) * (c : ℂ) =
          ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (c : ℂ) := by
      have hl :
          (2 * (Real.pi : ℂ) * Complex.I) * ((z.val : ℂ) / (c : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I * (z.val : ℂ) / (c : ℂ) := by ring
      rw [hl, hk]
    have h2 :
        (2 * (Real.pi : ℂ) * Complex.I) * ((z.val : ℂ) / (c : ℂ)) * (c : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * (z.val : ℂ) := by
      field_simp [hc0]
    rw [h2] at h1
    linear_combination h1
  have hint : (z.val : ℤ) = k * (c : ℤ) := Int.cast_injective hval_eq
  have hv_lt : z.val < c := z.val_lt
  have hv_pos : 0 < z.val := Nat.pos_of_ne_zero fun hv0 =>
    hz ((ZMod.val_eq_zero z).mp hv0)
  have hc_pos : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
  by_cases hk0 : k ≤ 0
  · have hle0 : k * (c : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 hc_pos.le
    omega
  · have hk1 : 1 ≤ k := by omega
    have hge : (c : ℤ) ≤ k * (c : ℤ) := by
      simpa using mul_le_mul_of_nonneg_right hk1 hc_pos.le
    omega

/-- Complete orthogonality of additive characters on `ZMod c`:
`∑_{x ∈ ZMod c} e_c(z x) = c` if `z = 0` and `0` otherwise. -/
theorem sum_zmodAddChar_mul (c : ℕ) [NeZero c] (z : ZMod c) :
    (∑ x : ZMod c, zmodAddChar c (z * x)) = if z = 0 then (c : ℂ) else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp [ZMod.card]
  · rw [ite_eq_right hz]
    set S : ℂ := ∑ x : ZMod c, zmodAddChar c (z * x)
    have hshift : zmodAddChar c z * S = S := by
      dsimp [S]
      rw [Finset.mul_sum]
      have hrew :
          (∑ x : ZMod c, zmodAddChar c z * zmodAddChar c (z * x)) =
            ∑ x : ZMod c, zmodAddChar c (z * (x + 1)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← zmodAddChar_add]
        congr 1
        ring
      rw [hrew]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) (fun y => zmodAddChar c (z * y))
    have hzero : (zmodAddChar c z - 1) * S = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr (zmodAddChar_ne_one_of_ne_zero c hz))

/-- Unit-group sum of `e_p(z u)` over `(ZMod p)ˣ` for prime `p`. -/
theorem sum_units_zmodAddChar_mul (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    (∑ u : (ZMod p)ˣ, zmodAddChar p (z * (u : ZMod p))) =
      (if z = 0 then (p : ℂ) else 0) - 1 := by
  have hfull := sum_zmodAddChar_mul p z
  have hsplit :
      (∑ x : ZMod p, zmodAddChar p (z * x)) =
        zmodAddChar p (z * 0) +
          ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, zmodAddChar p (z * x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hunits :
      (∑ u : (ZMod p)ˣ, zmodAddChar p (z * (u : ZMod p))) =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, zmodAddChar p (z * x) := by
    refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext h
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, _⟩
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intros; rfl
  rw [hsplit, mul_zero, zmodAddChar_zero, ← hunits] at hfull
  linear_combination hfull

/-! ## Section 2.2: Classical Kloosterman Sums, Gram Orthogonality, and Unitary Floor -/

/-- Classical `GL₂` Kloosterman sum `S(a, b; c) = ∑_{x ∈ (ℤ/cℤ)ˣ} e_c(a x + b x⁻¹)`. -/
noncomputable def kloostermanZMod (c : ℕ) [NeZero c] (a b : ZMod c) : ℂ :=
  ∑ x : (ZMod c)ˣ,
    zmodAddChar c (a * (x : ZMod c) + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- **Theorem 1.1(i)** (`07` Theorem 7.1(2)):
1. Exact mod-`p` Kloosterman Gram orthogonality
   `∑_{a ∈ ZMod p} S(a, b₁; p) conj(S(a, b₂; p)) = p(p δ_{b₁, b₂} - 1)`.
2. Unitary fixed-modulus operator-norm floor: for every `N > 1`, `N^{4/3} < N^{5/3}`. -/
theorem thm_1_1_i_kloosterman_gram_and_unitary_barrier (p : ℕ) [Fact p.Prime]
    (b₁ b₂ : ZMod p) :
    (∑ a : ZMod p,
      kloostermanZMod p a b₁ * starRingEnd ℂ (kloostermanZMod p a b₂)) =
        (p : ℂ) * ((if b₁ = b₂ then (p : ℂ) else 0) - 1) ∧
    (∀ N : ℝ, 1 < N → N ^ ((4 : ℝ) / 3) < N ^ ((5 : ℝ) / 3)) := by
  refine ⟨?_, fun N hN => Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)⟩
  unfold kloostermanZMod
  simp only [map_sum, star_zmodAddChar]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ x : (ZMod p)ˣ, ∑ a : ZMod p, ∑ y : (ZMod p)ˣ,
        zmodAddChar p (a * (x : ZMod p) + b₁ * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          zmodAddChar p (-(a * (y : ZMod p) + b₂ * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
      ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        zmodAddChar p (b₁ * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) -
          b₂ * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) *
        (∑ a : ZMod p, zmodAddChar p (((x : ZMod p) - (y : ZMod p)) * a)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← zmodAddChar_add, ← zmodAddChar_add]
    congr 1
    ring
  rw [hswap]
  have hdiag :
      (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
        zmodAddChar p (b₁ * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) -
          b₂ * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) *
        (∑ a : ZMod p, zmodAddChar p (((x : ZMod p) - (y : ZMod p)) * a))) =
      (p : ℂ) * ∑ x : (ZMod p)ˣ,
        zmodAddChar p ((b₁ - b₂) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [sum_zmodAddChar_mul, sub_eq_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have herase :
        (∑ y ∈ (Finset.univ : Finset (ZMod p)ˣ).erase x,
          zmodAddChar p (b₁ * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) -
            b₂ * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          (if (x : ZMod p) = (y : ZMod p) then (p : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : (x : ZMod p) ≠ (y : ZMod p) := fun h =>
        (Finset.mem_erase.mp hy).1 (Units.ext h).symm
      rw [ite_eq_right hne, mul_zero]
    rw [herase, add_zero, ite_eq_left rfl]
    have hsub :
        b₁ * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) - b₂ * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) =
          (b₁ - b₂) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
    rw [hsub, mul_comm]
  rw [hdiag]
  have hinv :
      (∑ x : (ZMod p)ˣ, zmodAddChar p ((b₁ - b₂) * ((x⁻¹ : (ZMod p)ˣ) : ZMod p))) =
        ∑ u : (ZMod p)ˣ, zmodAddChar p ((b₁ - b₂) * (u : ZMod p)) :=
    Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)
      (fun u => zmodAddChar p ((b₁ - b₂) * (u : ZMod p)))
  rw [hinv, sum_units_zmodAddChar_mul, if_congr sub_eq_zero rfl rfl]

/-! ## Section 2.3: Quadratic Character Root-Counting and Inverse-Free Kloosterman Duality -/

/-- Quadratic character value on `ZMod p` (`= quadraticCharFun (ZMod p)`). -/
def quadCharZMod (p : ℕ) [NeZero p] (d : ZMod p) : ℤ :=
  quadraticCharFun (ZMod p) d

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

/-- Square-root counting formula in `ZMod p` (`p` odd prime):
`#{y ∈ ZMod p : y^2 = d} = 1 + χ_p(d)`. -/
theorem card_sq_eq_one_add_quadChar (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ZMod p) :
    (((Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = d)).card : ℂ) =
      1 + (quadCharZMod p d : ℂ) := by
  unfold quadCharZMod quadraticCharFun
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  by_cases hd0 : d = 0
  · subst hd0
    have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hset, ite_eq_left rfl]
    simp
  · rw [ite_eq_right hd0]
    by_cases hsq : IsSquare d
    · rw [ite_eq_left hsq]
      rcases hsq with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h
        apply hd0
        rw [hr, h, mul_zero]
      have hne_neg : r ≠ -r := by
        intro heq
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2r).elim h2 hr0
      have hset :
          (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = d) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hy
          have hfac : (y - r) * (y + r) = 0 := by
            calc
              (y - r) * (y + r) = y ^ 2 - r * r := by ring
              _ = d - d := by rw [hy, ← hr]
              _ = 0 := sub_self d
          rcases mul_eq_zero.mp hfac with h1 | h2'
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
        · rintro (rfl | rfl) <;> rw [hr] <;> ring
      rw [hset, Finset.card_pair hne_neg]
      norm_num
    · rw [ite_eq_right hsq]
      have hset : (Finset.univ : Finset (ZMod p)).filter (fun y => y ^ 2 = d) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← hy]; ring⟩
      rw [hset]
      norm_num

/-- Bijection parameterization of `{(w, y) ∈ (ZMod p)^2 : y^2 = w^2 - 4 B}` (`B ≠ 0`, `p ≠ 2`) by
`z ∈ (ZMod p)ˣ` via `w = z + B z⁻¹`, `y = z - B z⁻¹`. -/
theorem sum_quadChar_disc_eq_units (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {B : ZMod p} (hB : B ≠ 0) (F : ZMod p → ℂ) (hsum0 : ∑ w : ZMod p, F w = 0) :
    (∑ w : ZMod p, (quadCharZMod p (w ^ 2 - 4 * B) : ℂ) * F w) =
      ∑ z : (ZMod p)ˣ, F ((z : ZMod p) + B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hadd1 :
      (∑ w : ZMod p, (quadCharZMod p (w ^ 2 - 4 * B) : ℂ) * F w) =
        ∑ w : ZMod p, (1 + (quadCharZMod p (w ^ 2 - 4 * B) : ℂ)) * F w := by
    have h1 :
        (∑ w : ZMod p, (1 + (quadCharZMod p (w ^ 2 - 4 * B) : ℂ)) * F w) =
          (∑ w : ZMod p, F w) +
            ∑ w : ZMod p, (quadCharZMod p (w ^ 2 - 4 * B) : ℂ) * F w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [h1, hsum0, zero_add]
  rw [hadd1]
  have hpair :
      (∑ w : ZMod p, (1 + (quadCharZMod p (w ^ 2 - 4 * B) : ℂ)) * F w) =
        ∑ pxy ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
            (fun q => q.2 ^ 2 = q.1 ^ 2 - 4 * B), F pxy.1 := by
    rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_sq_eq_one_add_quadChar p hp2]
  rw [hpair]
  symm
  refine Finset.sum_bij
    (fun (z : (ZMod p)ˣ) _ =>
      ((z : ZMod p) + B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p),
       (z : ZMod p) - B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p)))
    ?_ ?_ ?_ ?_
  · intro z _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hzz : (z : ZMod p) * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv z
    calc
      ((z : ZMod p) - B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2
          = ((z : ZMod p) + B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 -
              4 * B * ((z : ZMod p) * ((z⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
      _ = ((z : ZMod p) + B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p)) ^ 2 - 4 * B := by
            rw [hzz, mul_one]
  · intro z₁ _ z₂ _ heq
    rcases Prod.mk.inj heq with ⟨hw, hy⟩
    apply Units.ext
    have h2z : (2 : ZMod p) * (z₁ : ZMod p) = (2 : ZMod p) * (z₂ : ZMod p) := by
      linear_combination hw + hy
    exact mul_left_cancel₀ h2 h2z
  · intro ⟨w, y⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hfac : (w + y) * (w - y) = 4 * B := by
      linear_combination -hmem
    have h4B : (4 : ZMod p) * B ≠ 0 := by
      have h4 : (4 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by norm_num
      rw [h4, mul_assoc]
      exact mul_ne_zero h2 (mul_ne_zero h2 hB)
    have hwy_ne : w + y ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hfac
      exact h4B hfac.symm
    let z : (ZMod p)ˣ := Units.mk0 ((w + y) * (2 : ZMod p)⁻¹)
      (mul_ne_zero hwy_ne (inv_ne_zero h2))
    refine ⟨z, Finset.mem_univ z, ?_⟩
    have hz_val : (z : ZMod p) = (w + y) * (2 : ZMod p)⁻¹ := rfl
    have hz_inv : ((z⁻¹ : (ZMod p)ˣ) : ZMod p) = (2 : ZMod p) * (w + y)⁻¹ := by
      apply mul_left_cancel₀ (Units.ne_zero z)
      rw [Units.mul_inv, hz_val]
      field_simp [hwy_ne, h2]
    have hminus : w - y = 4 * B * (w + y)⁻¹ := by
      apply mul_left_cancel₀ hwy_ne
      rw [hfac]
      field_simp [hwy_ne]
    have hBz : B * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) = (w - y) * (2 : ZMod p)⁻¹ := by
      rw [hz_inv, hminus]
      have h4 : (4 : ZMod p) = (2 : ZMod p) * (2 : ZMod p) := by norm_num
      rw [h4]
      field_simp [h2, hwy_ne]
    ext
    · dsimp
      rw [hz_val, hBz]
      calc
        (w + y) * (2 : ZMod p)⁻¹ + (w - y) * (2 : ZMod p)⁻¹
            = w * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
        _ = w := by rw [mul_inv_cancel₀ h2, mul_one]
    · dsimp
      rw [hz_val, hBz]
      calc
        (w + y) * (2 : ZMod p)⁻¹ - (w - y) * (2 : ZMod p)⁻¹
            = y * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
        _ = y := by rw [mul_inv_cancel₀ h2, mul_one]
  · intros; rfl

/-- **Lemma 2.1** (`07ZZ` Eq. `(7.141)`): Single-prime quadratic-discriminant Kloosterman identity
`S(1, b; p) = ∑_{x ∈ ZMod p} χ_p(x^2 - 4 b) e_p(x)` for every odd prime `p` and `b ≠ 0`. -/
theorem lemma_2_1_single_prime_quadratic_kloosterman (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {b : ZMod p} (hb : b ≠ 0) :
    kloostermanZMod p 1 b =
      ∑ x : ZMod p, (quadCharZMod p (x ^ 2 - 4 * b) : ℂ) * zmodAddChar p x := by
  symm
  have h0 : ∑ x : ZMod p, zmodAddChar p x = 0 := by
    simpa [one_ne_zero] using sum_zmodAddChar_mul p 1
  rw [sum_quadChar_disc_eq_units p hp2 hb (zmodAddChar p) h0]
  unfold kloostermanZMod
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [one_mul]

private lemma inverse_free_off_diag_bijection (p : ℕ) [Fact p.Prime]
    (a : ZMod p) {b₁ : ZMod p} (b₂ : ZMod p) (hb₁ : b₁ ≠ 0) :
    let z₀ : (ZMod p)ˣ := Units.mk0 (-b₁) (neg_ne_zero.mpr hb₁)
    (∑ uv ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter (fun q => q.1 ≠ q.2),
      zmodAddChar p
        (a * ((uv.1 : ZMod p) - (uv.2 : ZMod p)) +
          (b₁ * ((uv.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            b₂ * ((uv.2⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
    ∑ t : (ZMod p)ˣ, ∑ z ∈ (Finset.univ : Finset (ZMod p)ˣ).erase z₀,
      zmodAddChar p
        (a * (t : ZMod p) +
          ((z : ZMod p) + b₁ * b₂ * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
            ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
  intro z₀
  rw [← Finset.sum_sigma (Finset.univ : Finset (ZMod p)ˣ)
    (fun _ => (Finset.univ : Finset (ZMod p)ˣ).erase z₀)
    (fun tz => zmodAddChar p
      (a * (tz.1 : ZMod p) +
        ((tz.2 : ZMod p) + b₁ * b₂ * ((tz.2⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
          ((tz.1⁻¹ : (ZMod p)ˣ) : ZMod p)))]
  refine Finset.sum_bij
    (fun uv huv =>
      let u := uv.1
      let v := uv.2
      have huv_ne : (u : ZMod p) - (v : ZMod p) ≠ 0 := by
        rw [Finset.mem_filter] at huv
        exact sub_ne_zero.mpr fun h => huv.2 (Units.ext h)
      ⟨Units.mk0 ((u : ZMod p) - (v : ZMod p)) huv_ne,
       Units.mk0 (-b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
         (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb₁) (Units.ne_zero v))
           (Units.ne_zero u⁻¹))⟩)
    ?_ ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    rw [Finset.mem_filter] at huv
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    intro heq
    have hval : -b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = -b₁ :=
      congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) heq
    have hvu1 : (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hb₁)
      linear_combination hval
    have hvu : (v : ZMod p) = (u : ZMod p) := by
      calc
        (v : ZMod p) = (v : ZMod p) * (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p)) := by
          rw [Units.inv_mul, mul_one]
        _ = ((v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) * (u : ZMod p) := by ring
        _ = (u : ZMod p) := by rw [hvu1, one_mul]
    exact huv.2 (Units.ext hvu.symm)
  · intro ⟨u₁, v₁⟩ huv₁ ⟨u₂, v₂⟩ huv₂ heq
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨ht, hz⟩
    have ht_val : (u₁ : ZMod p) - (v₁ : ZMod p) = (u₂ : ZMod p) - (v₂ : ZMod p) :=
      congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) ht
    have hz_val :
        -b₁ * (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p) =
          -b₁ * (v₂ : ZMod p) * ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p) :=
      congrArg (fun w : (ZMod p)ˣ => (w : ZMod p)) (eq_of_heq hz)
    have hrat :
        (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p) =
          (v₂ : ZMod p) * ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hb₁)
      linear_combination hz_val
    have h1_sub :
        (1 : ZMod p) - (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := by
      rw [Finset.mem_filter] at huv₁
      intro h0
      have h1 : (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 :=
        (sub_eq_zero.mp h0).symm
      have hv1 : (v₁ : ZMod p) = (u₁ : ZMod p) := by
        calc
          (v₁ : ZMod p) = ((v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p)) * (u₁ : ZMod p) := by
            rw [mul_assoc, Units.inv_mul, mul_one]
          _ = (u₁ : ZMod p) := by rw [h1, one_mul]
      exact huv₁.2 (Units.ext hv1.symm)
    have hu_eq : (u₁ : ZMod p) = (u₂ : ZMod p) := by
      apply mul_right_cancel₀ h1_sub
      have hl :
          (u₁ : ZMod p) * (1 - (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p)) =
            (u₁ : ZMod p) - (v₁ : ZMod p) := by
        calc
          (u₁ : ZMod p) * (1 - (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p))
          = (u₁ : ZMod p) -
              (v₁ : ZMod p) * ((u₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
                  ring
          _ = (u₁ : ZMod p) - (v₁ : ZMod p) := by rw [Units.mul_inv, mul_one]
      have hr :
          (u₂ : ZMod p) * (1 - (v₁ : ZMod p) * ((u₁⁻¹ : (ZMod p)ˣ) : ZMod p)) =
            (u₂ : ZMod p) - (v₂ : ZMod p) := by
        rw [hrat]
        calc
          (u₂ : ZMod p) * (1 - (v₂ : ZMod p) * ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p))
          = (u₂ : ZMod p) -
              (v₂ : ZMod p) * ((u₂ : ZMod p) * ((u₂⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
                  ring
          _ = (u₂ : ZMod p) - (v₂ : ZMod p) := by rw [Units.mul_inv, mul_one]
      rw [hl, hr, ht_val]
    have hv_eq : (v₁ : ZMod p) = (v₂ : ZMod p) := by
      linear_combination hu_eq - ht_val
    exact Prod.ext (Units.ext hu_eq) (Units.ext hv_eq)
  · intro ⟨t, z⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hmem
    have hden_ne : (1 : ZMod p) + (z : ZMod p) * b₁⁻¹ ≠ 0 := by
      intro h0
      have hz_eq : (z : ZMod p) = -b₁ := by
        apply mul_right_cancel₀ (inv_ne_zero hb₁)
        rw [neg_mul, mul_inv_cancel₀ hb₁]
        linear_combination h0
      exact hmem (Units.ext hz_eq)
    let u : (ZMod p)ˣ := Units.mk0 ((t : ZMod p) * (1 + (z : ZMod p) * b₁⁻¹)⁻¹)
      (mul_ne_zero (Units.ne_zero t) (inv_ne_zero hden_ne))
    let v : (ZMod p)ˣ := Units.mk0 (-(z : ZMod p) * b₁⁻¹ * (u : ZMod p))
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero z)) (inv_ne_zero hb₁))
        (Units.ne_zero u))
    have huv_diff : (u : ZMod p) - (v : ZMod p) = (t : ZMod p) := by
      have hv_def : (v : ZMod p) = -(z : ZMod p) * b₁⁻¹ * (u : ZMod p) := rfl
      have hu_def : (u : ZMod p) = (t : ZMod p) * (1 + (z : ZMod p) * b₁⁻¹)⁻¹ := rfl
      calc
        (u : ZMod p) - (v : ZMod p)
            = (u : ZMod p) * (1 + (z : ZMod p) * b₁⁻¹) := by
                rw [hv_def]; ring
        _ = (t : ZMod p) * ((1 + (z : ZMod p) * b₁⁻¹)⁻¹ * (1 + (z : ZMod p) * b₁⁻¹)) := by
              rw [hu_def]; ring
        _ = (t : ZMod p) := by rw [inv_mul_cancel₀ hden_ne, mul_one]
    have huv_ne : u ≠ v := fun heq => by
      have h0 : (t : ZMod p) = 0 := by rw [← huv_diff, heq, sub_self]
      exact Units.ne_zero t h0
    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_ne⟩, ?_⟩
    simp only [Sigma.mk.inj_iff]
    refine ⟨Units.ext huv_diff, heq_of_eq (Units.ext ?_)⟩
    have hv_def : (v : ZMod p) = -(z : ZMod p) * b₁⁻¹ * (u : ZMod p) := rfl
    calc
      -b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)
          = (z : ZMod p) * (b₁ * b₁⁻¹) * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
              rw [hv_def]; ring
      _ = (z : ZMod p) := by rw [mul_inv_cancel₀ hb₁, Units.mul_inv, mul_one, mul_one]
  · intro ⟨u, v⟩ huv
    dsimp
    congr 1
    congr 1
    set t_val : ZMod p := (u : ZMod p) - (v : ZMod p)
    have ht_ne : t_val ≠ 0 := by
      rw [Finset.mem_filter] at huv
      exact sub_ne_zero.mpr fun h => huv.2 (Units.ext h)
    let t_u : (ZMod p)ˣ := Units.mk0 t_val ht_ne
    let z_u : (ZMod p)ˣ := Units.mk0 (-b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb₁) (Units.ne_zero v)) (Units.ne_zero u⁻¹))
    have ht_inv : ((t_u⁻¹ : (ZMod p)ˣ) : ZMod p) = t_val⁻¹ := by
      apply mul_left_cancel₀ ht_ne
      change (t_u : ZMod p) * ((t_u⁻¹ : (ZMod p)ˣ) : ZMod p) = t_val * t_val⁻¹
      rw [Units.mul_inv, mul_inv_cancel₀ ht_ne]
    have hz_inv :
        ((z_u⁻¹ : (ZMod p)ˣ) : ZMod p) =
          -(b₁⁻¹ * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      apply mul_left_cancel₀ (Units.ne_zero z_u)
      rw [Units.mul_inv]
      symm
      change (-b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
        (-(b₁⁻¹ * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p))) = 1
      calc
        (-b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
            (-(b₁⁻¹ * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)))
            = (b₁ * b₁⁻¹) * ((v : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hb₁, Units.mul_inv, Units.inv_mul]; ring
    change b₁ * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) - b₂ * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) =
      ((z_u : ZMod p) + b₁ * b₂ * ((z_u⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
        ((t_u⁻¹ : (ZMod p)ˣ) : ZMod p)
    rw [ht_inv, hz_inv]
    change b₁ * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) - b₂ * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) =
      (-b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) +
        b₁ * b₂ * -(b₁⁻¹ * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) + (b₁ + b₂)) *
      t_val⁻¹
    apply mul_right_cancel₀ ht_ne
    rw [mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
    have hbb : b₁ * b₁⁻¹ = 1 := mul_inv_cancel₀ hb₁
    have huu : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv u
    have hvv : (v : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv v
    dsimp [t_val]
    calc
      (b₁ * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) - b₂ * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          ((u : ZMod p) - (v : ZMod p))
          = b₁ * ((u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) +
              b₂ * ((v : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) -
              b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) -
              (b₁ * b₁⁻¹) * b₂ * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p) := by
                rw [hbb]; ring
      _ = -b₁ * (v : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) +
            b₁ * b₂ * -(b₁⁻¹ * (u : ZMod p) * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)) +
            (b₁ + b₂) := by
              rw [huu, hvv]; ring

/-- **Theorem 1.1(ii)** (`07` Eq. `(7.3)`): Exact modular-inverse-free quadratic-character
Kloosterman product identity — for every odd prime `p` and `a, b₁, b₂ ≠ 0` in `ZMod p`,
`S(a, b₁; p) conj(S(a, b₂; p)) = p δ_{b₁, b₂} + ∑_{t ∈ (ZMod p)ˣ} ∑_{s ∈ ZMod p}
  χ_p((s t - (b₁ + b₂))^2 - 4 b₁ b₂) e_p(a t + s)`. -/
theorem thm_1_1_ii_inverse_free_kloosterman_product (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {a b₁ b₂ : ZMod p} (ha : a ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    kloostermanZMod p a b₁ * starRingEnd ℂ (kloostermanZMod p a b₂) =
      (if b₁ = b₂ then (p : ℂ) else 0) +
        ∑ t : (ZMod p)ˣ, ∑ s : ZMod p,
          (quadCharZMod p ((s * (t : ZMod p) - (b₁ + b₂)) ^ 2 - 4 * b₁ * b₂) : ℂ) *
            zmodAddChar p (a * (t : ZMod p) + s) := by
  have hB : b₁ * b₂ ≠ 0 := mul_ne_zero hb₁ hb₂
  have hrhs_t :
      ∀ t : (ZMod p)ˣ,
        (∑ s : ZMod p,
          (quadCharZMod p ((s * (t : ZMod p) - (b₁ + b₂)) ^ 2 - 4 * b₁ * b₂) : ℂ) *
            zmodAddChar p (a * (t : ZMod p) + s)) =
        ∑ z : (ZMod p)ˣ,
          zmodAddChar p
            (a * (t : ZMod p) +
              ((z : ZMod p) + b₁ * b₂ * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
                ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    intro t
    let e_w : ZMod p ≃ ZMod p :=
      { toFun := fun s => s * (t : ZMod p) - (b₁ + b₂)
        invFun := fun w => (w + (b₁ + b₂)) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)
        left_inv := fun s => by
          simp only [sub_add_cancel, mul_assoc, Units.mul_inv, mul_one]
        right_inv := fun w => by
          simp only [mul_assoc, Units.inv_mul, mul_one, add_sub_cancel_right] }
    have hrew :
        (∑ s : ZMod p,
          (quadCharZMod p ((s * (t : ZMod p) - (b₁ + b₂)) ^ 2 - 4 * b₁ * b₂) : ℂ) *
            zmodAddChar p (a * (t : ZMod p) + s)) =
        ∑ w : ZMod p,
          (quadCharZMod p (w ^ 2 - 4 * (b₁ * b₂)) : ℂ) *
            zmodAddChar p
              (a * (t : ZMod p) + (w + (b₁ + b₂)) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      rw [← Equiv.sum_comp e_w.symm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hw : e_w.symm w * (t : ZMod p) - (b₁ + b₂) = w := e_w.apply_symm_apply w
      have h4 : w ^ 2 - 4 * b₁ * b₂ = w ^ 2 - 4 * (b₁ * b₂) := by ring
      rw [hw, h4]
      rfl
    rw [hrew]
    have h0 :
        (∑ w : ZMod p,
          zmodAddChar p
            (a * (t : ZMod p) + (w + (b₁ + b₂)) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p))) = 0 := by
      have hfac :
          (∑ w : ZMod p,
            zmodAddChar p
              (a * (t : ZMod p) + (w + (b₁ + b₂)) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          zmodAddChar p (a * (t : ZMod p) + (b₁ + b₂) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) *
            ∑ w : ZMod p, zmodAddChar p (((t⁻¹ : (ZMod p)ˣ) : ZMod p) * w) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← zmodAddChar_add]
        congr 1
        ring
      rw [hfac, sum_zmodAddChar_mul, ite_eq_right (Units.ne_zero t⁻¹), mul_zero]
    have hquad :=
      sum_quadChar_disc_eq_units p hp2 hB
        (fun w => zmodAddChar p
          (a * (t : ZMod p) + (w + (b₁ + b₂)) * ((t⁻¹ : (ZMod p)ˣ) : ZMod p))) h0
    simpa only [mul_assoc] using hquad
  simp_rw [hrhs_t]
  let z₀ : (ZMod p)ˣ := Units.mk0 (-b₁) (neg_ne_zero.mpr hb₁)
  have hsplit_z :
      (∑ t : (ZMod p)ˣ, ∑ z : (ZMod p)ˣ,
        zmodAddChar p
          (a * (t : ZMod p) +
            ((z : ZMod p) + b₁ * b₂ * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
              ((t⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      (-1 : ℂ) +
        ∑ t : (ZMod p)ˣ, ∑ z ∈ (Finset.univ : Finset (ZMod p)ˣ).erase z₀,
          zmodAddChar p
            (a * (t : ZMod p) +
              ((z : ZMod p) + b₁ * b₂ * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
                ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
    have h1 :
        ∀ t : (ZMod p)ˣ,
          (∑ z : (ZMod p)ˣ,
            zmodAddChar p
              (a * (t : ZMod p) +
                ((z : ZMod p) + b₁ * b₂ * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
                  ((t⁻¹ : (ZMod p)ˣ) : ZMod p))) =
          zmodAddChar p (a * (t : ZMod p)) +
            ∑ z ∈ (Finset.univ : Finset (ZMod p)ˣ).erase z₀,
              zmodAddChar p
                (a * (t : ZMod p) +
                  ((z : ZMod p) + b₁ * b₂ * ((z⁻¹ : (ZMod p)ˣ) : ZMod p) + (b₁ + b₂)) *
                    ((t⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      congr 2
      have hz0_val : (z₀ : ZMod p) = -b₁ := rfl
      have hz0_inv : ((z₀⁻¹ : (ZMod p)ˣ) : ZMod p) = (-b₁)⁻¹ := by
        apply mul_left_cancel₀ (Units.ne_zero z₀)
        rw [Units.mul_inv, hz0_val, mul_inv_cancel₀ (neg_ne_zero.mpr hb₁)]
      rw [hz0_val, hz0_inv]
      have hcancel : -b₁ + b₁ * b₂ * (-b₁)⁻¹ + (b₁ + b₂) = 0 := by
        have hbinv : b₁ * (-b₁)⁻¹ = -1 := by
          apply mul_right_cancel₀ (neg_ne_zero.mpr hb₁)
          rw [mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hb₁), mul_one]
          ring
        calc
          -b₁ + b₁ * b₂ * (-b₁)⁻¹ + (b₁ + b₂)
              = -b₁ + (b₁ * (-b₁)⁻¹) * b₂ + (b₁ + b₂) := by ring
          _ = -b₁ + (-1) * b₂ + (b₁ + b₂) := by rw [hbinv]
          _ = 0 := by ring
      rw [hcancel, zero_mul, add_zero]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    have hsum_t : (∑ t : (ZMod p)ˣ, zmodAddChar p (a * (t : ZMod p))) = -1 := by
      rw [sum_units_zmodAddChar_mul p a, ite_eq_right ha, zero_sub]
    rw [hsum_t]
  rw [hsplit_z]
  unfold kloostermanZMod
  simp only [map_sum, star_zmodAddChar]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hlhs_split :
      (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
        zmodAddChar p (a * (u : ZMod p) + b₁ * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
          zmodAddChar p (-(a * (v : ZMod p) + b₂ * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
      ((if b₁ = b₂ then (p : ℂ) else 0) - 1) +
        ∑ uv ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter (fun q => q.1 ≠ q.2),
          zmodAddChar p
            (a * ((uv.1 : ZMod p) - (uv.2 : ZMod p)) +
              (b₁ * ((uv.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                b₂ * ((uv.2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
    have hprod_univ :
        (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
          zmodAddChar p (a * (u : ZMod p) + b₁ * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) *
            zmodAddChar p (-(a * (v : ZMod p) + b₂ * ((v⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
        ∑ uv : (ZMod p)ˣ × (ZMod p)ˣ,
          zmodAddChar p
            (a * ((uv.1 : ZMod p) - (uv.2 : ZMod p)) +
              (b₁ * ((uv.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                b₂ * ((uv.2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [← zmodAddChar_add]
      congr 1
      ring
    rw [hprod_univ]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ))
      (fun q => q.1 = q.2)]
    congr 1
    · have hdiag_bij :
          (∑ uv ∈ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter (fun q => q.1 = q.2),
            zmodAddChar p
              (a * ((uv.1 : ZMod p) - (uv.2 : ZMod p)) +
                (b₁ * ((uv.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                  b₂ * ((uv.2⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
          ∑ u : (ZMod p)ˣ, zmodAddChar p ((b₁ - b₂) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) := by
        symm
        refine Finset.sum_bij (fun u _ => (u, u)) ?_ ?_ ?_ ?_
        · intro u _; simp
        · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).1
        · intro ⟨u, v⟩ hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          subst hmem
          exact ⟨u, Finset.mem_univ u, rfl⟩
        · intro u _
          dsimp
          congr 1
          ring
      rw [hdiag_bij]
      have hinv :
          (∑ u : (ZMod p)ˣ, zmodAddChar p ((b₁ - b₂) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) =
            ∑ u : (ZMod p)ˣ, zmodAddChar p ((b₁ - b₂) * (u : ZMod p)) :=
        Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)
          (fun u => zmodAddChar p ((b₁ - b₂) * (u : ZMod p)))
      rw [hinv, sum_units_zmodAddChar_mul, if_congr sub_eq_zero rfl rfl]
  rw [hlhs_split, inverse_free_off_diag_bijection p a b₂ hb₁]
  ring

/-! ## Section 2.4: Theorem 1.1(iii) — Composite `p₁ p₂` Fourth-Power Inverse-Free Duality -/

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

/-- Twisted CRT multiplicativity of `GL₂` Kloosterman sums. -/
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
    | zero => ext <;> simp
    | succ m ih => push_cast; rw [map_add, ih, map_one]; rfl
  have hint : ∀ m : ℤ, eRing (m : ZMod (c₁ * c₂)) = ((m : ZMod c₁), (m : ZMod c₂)) := by
    intro m
    cases m with
    | ofNat m => simpa using hnat m
    | negSucc m => simp only [Int.cast_negSucc, map_neg]; rw [hnat (m + 1)]; rfl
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
        · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
        · push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add]
      rw [hrhs, map_add, map_mul, map_mul, hint a, hint b, hx_ring, hx_inv_ring]
      have hc2_inv : (c₂ : ZMod c₁)⁻¹ * (c₂ : ZMod c₁) = 1 := by
        rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one c₂ hcop.symm
      have hc1_inv : (c₁ : ZMod c₂)⁻¹ * (c₁ : ZMod c₂) = 1 := by
        rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one c₁ hcop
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
    rw [hmod_eq, zmodAddChar_intCast, stdAddChar_crt_split]
    rfl
  rw [Fintype.sum_prod_type]
  have hsum_eq :
      (∑ u₁ : (ZMod c₁)ˣ, ∑ u₂ : (ZMod c₂)ˣ,
        zmodAddChar (c₁ * c₂)
          ((a : ZMod (c₁ * c₂)) *
              ((eUnits.symm.toEquiv (u₁, u₂) : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) +
            (b : ZMod (c₁ * c₂)) *
              (((eUnits.symm.toEquiv (u₁, u₂))⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))) =
      ∑ u₁ : (ZMod c₁)ˣ, ∑ u₂ : (ZMod c₂)ˣ,
        zmodAddChar c₁
          ((a : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * (u₁ : ZMod c₁) +
            (b : ZMod c₁) * (c₂ : ZMod c₁)⁻¹ * ((u₁⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) *
        zmodAddChar c₂
          ((a : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * (u₂ : ZMod c₂) +
            (b : ZMod c₂) * (c₁ : ZMod c₂)⁻¹ * ((u₂⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)) :=
    Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => hterm (u₁, u₂)
  rw [hsum_eq]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

/-- Modular-inverse-free quadratic-character local factor `Q_{p, q}(a; b₁, b₂)` of `07H`
Eq. `(7.17)`. -/
noncomputable def inverseFreeQuadFactor (p q : ℕ) [NeZero p] (a b₁ b₂ : ℤ) : ℂ :=
  (if (b₁ : ZMod p) = (b₂ : ZMod p) then (p : ℂ) else 0) +
    ∑ t : (ZMod p)ˣ, ∑ s : ZMod p,
      (quadCharZMod p
        ((((q : ZMod p) ^ 2 * s * (t : ZMod p) - ((b₁ : ZMod p) + (b₂ : ZMod p))) ^ 2 -
          4 * (b₁ : ZMod p) * (b₂ : ZMod p))) : ℂ) *
      zmodAddChar p ((a : ZMod p) * (t : ZMod p) + s)

private lemma quadCharZMod_mul_sq (p : ℕ) [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (d : ZMod p) :
    quadCharZMod p (c ^ 2 * d) = quadCharZMod p d := by
  unfold quadCharZMod quadraticCharFun
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hz_iff : (c ^ 2 * d = 0) ↔ (d = 0) :=
    ⟨fun h => (mul_eq_zero.mp h).resolve_left hc2, fun h => by rw [h, mul_zero]⟩
  have hsq_iff : IsSquare (c ^ 2 * d) ↔ IsSquare d := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨c⁻¹ * y, ?_⟩
      calc
        d = (c⁻¹ ^ 2 * c ^ 2) * d := by
              rw [← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]
        _ = c⁻¹ ^ 2 * (c ^ 2 * d) := by ring
        _ = (c⁻¹ * y) * (c⁻¹ * y) := by rw [hy]; ring
    · rintro ⟨r, hr⟩
      refine ⟨c * r, ?_⟩
      rw [hr]
      ring
  exact if_congr hz_iff rfl (if_congr hsq_iff rfl rfl)

private lemma prime_twisted_product_eq_inverseFreeQuadFactor (p q : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hcop : p.Coprime q) (a b₁ b₂ : ℤ)
    (ha : (a : ZMod p) ≠ 0) (hb₁ : (b₁ : ZMod p) ≠ 0) (hb₂ : (b₂ : ZMod p) ≠ 0) :
    kloostermanZMod p ((a : ZMod p) * (q : ZMod p)⁻¹) ((b₁ : ZMod p) * (q : ZMod p)⁻¹) *
      starRingEnd ℂ
        (kloostermanZMod p ((a : ZMod p) * (q : ZMod p)⁻¹) ((b₂ : ZMod p) * (q : ZMod p)⁻¹)) =
    inverseFreeQuadFactor p q a b₁ b₂ := by
  have hq : (q : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    exact (Fact.out : p.Prime).not_dvd_one
      (by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd dvd_rfl hdvd)
  have hqi : (q : ZMod p)⁻¹ ≠ 0 := inv_ne_zero hq
  rw [thm_1_1_ii_inverse_free_kloosterman_product p hp2
    (mul_ne_zero ha hqi) (mul_ne_zero hb₁ hqi) (mul_ne_zero hb₂ hqi)]
  unfold inverseFreeQuadFactor
  have heq_b :
      ((b₁ : ZMod p) * (q : ZMod p)⁻¹ = (b₂ : ZMod p) * (q : ZMod p)⁻¹) ↔
        ((b₁ : ZMod p) = (b₂ : ZMod p)) :=
    mul_left_inj' hqi
  rw [if_congr heq_b rfl rfl]
  congr 1
  let qU : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq
  rw [← Equiv.sum_comp (Equiv.mulLeft qU)]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  have hqt : ((Equiv.mulLeft qU t : (ZMod p)ˣ) : ZMod p) = (q : ZMod p) * (t : ZMod p) := rfl
  rw [hqt]
  have hphase :
      (a : ZMod p) * (q : ZMod p)⁻¹ * ((q : ZMod p) * (t : ZMod p)) =
        (a : ZMod p) * (t : ZMod p) := by
    calc
      (a : ZMod p) * (q : ZMod p)⁻¹ * ((q : ZMod p) * (t : ZMod p))
          = (a : ZMod p) * ((q : ZMod p)⁻¹ * (q : ZMod p)) * (t : ZMod p) := by ring
      _ = (a : ZMod p) * (t : ZMod p) := by rw [inv_mul_cancel₀ hq, mul_one]
  rw [hphase]
  congr 2
  have hdisc :
      (s * ((q : ZMod p) * (t : ZMod p)) -
          ((b₁ : ZMod p) * (q : ZMod p)⁻¹ + (b₂ : ZMod p) * (q : ZMod p)⁻¹)) ^ 2 -
        4 * ((b₁ : ZMod p) * (q : ZMod p)⁻¹) * ((b₂ : ZMod p) * (q : ZMod p)⁻¹) =
      ((q : ZMod p)⁻¹) ^ 2 *
        (((q : ZMod p) ^ 2 * s * (t : ZMod p) - ((b₁ : ZMod p) + (b₂ : ZMod p))) ^ 2 -
          4 * (b₁ : ZMod p) * (b₂ : ZMod p)) := by
    have hq_inv : (q : ZMod p) * (q : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hq
    calc
      (s * ((q : ZMod p) * (t : ZMod p)) -
          ((b₁ : ZMod p) * (q : ZMod p)⁻¹ + (b₂ : ZMod p) * (q : ZMod p)⁻¹)) ^ 2 -
        4 * ((b₁ : ZMod p) * (q : ZMod p)⁻¹) * ((b₂ : ZMod p) * (q : ZMod p)⁻¹)
          = (((q : ZMod p) * (q : ZMod p)⁻¹) * s * ((q : ZMod p) * (t : ZMod p)) -
              ((b₁ : ZMod p) * (q : ZMod p)⁻¹ + (b₂ : ZMod p) * (q : ZMod p)⁻¹)) ^ 2 -
            4 * ((b₁ : ZMod p) * (q : ZMod p)⁻¹) * ((b₂ : ZMod p) * (q : ZMod p)⁻¹) := by
              rw [hq_inv, one_mul]
      _ = ((q : ZMod p)⁻¹) ^ 2 *
            (((q : ZMod p) ^ 2 * s * (t : ZMod p) - ((b₁ : ZMod p) + (b₂ : ZMod p))) ^ 2 -
              4 * (b₁ : ZMod p) * (b₂ : ZMod p)) := by ring
  rw [hdisc, quadCharZMod_mul_sq p hqi]

/-- **Theorem 1.1(iii)** (`07H` Eq. `(7.17)`): Completely modular-inverse-free composite-modulus
`p₁ p₂` Kloosterman product identity — for distinct odd primes `p₁ ≠ p₂` and integers `a, b₁, b₂`
coprime to `p₁ p₂`, multiplying inside the quadratic characters by the fourth powers `p₂^4` and
`p₁^4` eliminates all CRT and Kloosterman inverses simultaneously:
`S(a, b₁; p₁ p₂) conj(S(a, b₂; p₁ p₂)) = Q_{p₁, p₂}(a; b₁, b₂) · Q_{p₂, p₁}(a; b₁, b₂)`. -/
theorem thm_1_1_iii_composite_fourth_power_inverse_free (p₁ p₂ : ℕ)
    [Fact p₁.Prime] [Fact p₂.Prime] (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hne : p₁ ≠ p₂)
    (a b₁ b₂ : ℤ)
    (ha₁ : (a : ZMod p₁) ≠ 0) (hb₁₁ : (b₁ : ZMod p₁) ≠ 0) (hb₂₁ : (b₂ : ZMod p₁) ≠ 0)
    (ha₂ : (a : ZMod p₂) ≠ 0) (hb₁₂ : (b₁ : ZMod p₂) ≠ 0) (hb₂₂ : (b₂ : ZMod p₂) ≠ 0) :
    kloostermanZMod (p₁ * p₂) (a : ZMod (p₁ * p₂)) (b₁ : ZMod (p₁ * p₂)) *
      starRingEnd ℂ (kloostermanZMod (p₁ * p₂) (a : ZMod (p₁ * p₂)) (b₂ : ZMod (p₁ * p₂))) =
    inverseFreeQuadFactor p₁ p₂ a b₁ b₂ * inverseFreeQuadFactor p₂ p₁ a b₁ b₂ := by
  have hcop : p₁.Coprime p₂ := (Nat.coprime_primes Fact.out Fact.out).mpr hne
  rw [kloostermanZMod_crt_mul p₁ p₂ hcop a b₁, kloostermanZMod_crt_mul p₁ p₂ hcop a b₂,
    map_mul]
  calc
    (kloostermanZMod p₁ ((a : ZMod p₁) * (p₂ : ZMod p₁)⁻¹) ((b₁ : ZMod p₁) * (p₂ : ZMod p₁)⁻¹) *
        kloostermanZMod p₂ ((a : ZMod p₂) * (p₁ : ZMod p₂)⁻¹) ((b₁ : ZMod p₂) * (p₁ : ZMod p₂)⁻¹)) *
      ((starRingEnd ℂ) (kloostermanZMod p₁ ((a : ZMod p₁) * (p₂ : ZMod p₁)⁻¹)
          ((b₂ : ZMod p₁) * (p₂ : ZMod p₁)⁻¹)) *
        (starRingEnd ℂ) (kloostermanZMod p₂ ((a : ZMod p₂) * (p₁ : ZMod p₂)⁻¹)
          ((b₂ : ZMod p₂) * (p₁ : ZMod p₂)⁻¹)))
        = (kloostermanZMod p₁ ((a : ZMod p₁) * (p₂ : ZMod p₁)⁻¹)
              ((b₁ : ZMod p₁) * (p₂ : ZMod p₁)⁻¹) *
            (starRingEnd ℂ) (kloostermanZMod p₁ ((a : ZMod p₁) * (p₂ : ZMod p₁)⁻¹)
              ((b₂ : ZMod p₁) * (p₂ : ZMod p₁)⁻¹))) *
          (kloostermanZMod p₂ ((a : ZMod p₂) * (p₁ : ZMod p₂)⁻¹)
              ((b₁ : ZMod p₂) * (p₁ : ZMod p₂)⁻¹) *
            (starRingEnd ℂ) (kloostermanZMod p₂ ((a : ZMod p₂) * (p₁ : ZMod p₂)⁻¹)
              ((b₂ : ZMod p₂) * (p₁ : ZMod p₂)⁻¹))) := by ring
    _ = inverseFreeQuadFactor p₁ p₂ a b₁ b₂ * inverseFreeQuadFactor p₂ p₁ a b₁ b₂ := by
          rw [prime_twisted_product_eq_inverseFreeQuadFactor p₁ p₂ hp₁2 hcop a b₁ b₂ ha₁ hb₁₁ hb₂₁,
            prime_twisted_product_eq_inverseFreeQuadFactor p₂ p₁ hp₂2 hcop.symm a b₁ b₂
              ha₂ hb₁₂ hb₂₂]

end QuadraticPolytopes
