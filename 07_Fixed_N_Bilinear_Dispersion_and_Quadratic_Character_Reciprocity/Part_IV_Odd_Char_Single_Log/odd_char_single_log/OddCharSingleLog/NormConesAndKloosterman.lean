module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Sub-`√(2 p₀)` Norm Cones, Odd-Split Kloosterman `2 p₀²` Second Moment, and Historic 500th Law

This module formalizes **Theorem 1.2(i)–(iii)** of
`paper_odd_characters_class_numbers_single_log.tex`:

* **Theorem 1.2(i)** (`thm_1_2_i_sub_sqrt_norm_cones_and_auto_primality`, Laws `490`–`495`):
  shifted `ℤ[√2]` positive-definite cone `(u + 2 b)^2 - 2 b^2 = u^2 + 4 u b + 2 b^2`, mod-`8`
  square obstruction `m^2 % 8 ∉ {3, 7}`, universal sub-cube-root automatic primality, and compact
  sub-`√(2 p₀)` Möbius-square truncation.
* **Theorem 1.2(ii)** (`thm_1_2_ii_odd_split_kloosterman_duality`, Laws `496`–`498`):
  genuine complex odd-split Kloosterman kernel
  `K_-(B; p₀) = S(1, B; p₀) - S(1, -B; p₀)` on `ZMod p₀` (`p₀` odd prime): skew-symmetry
  `K_-(-B; p₀) = -K_-(B; p₀)`, exact reality `conj(K_-(B; p₀)) = K_-(B; p₀)`, and exact Parseval
  second moment `∑_{B ∈ ZMod p₀} K_-(B; p₀)^2 = 2 p₀^2`.
* **Theorem 1.2(iii)** (`thm_1_2_iii_historic_500th_law_and_wide_spectrum`, Laws `500`–`504`):
  elementary proof of `2 < e < 3` and `(1 / 4) < 1 / (e + 1)` certifying disjointness
  `(0, 1 / 4) ∩ (1 / (e + 1), 1 / 2) = ∅` (Historic 500th Law), sub-`p₀` critical-line zero
  off-diagonal congruence, and the `(1 mod 4)^2` wide-spectrum `6 p₀` zero-parasite gap
  (`a + b < 6 p₀ ∧ a ≡ b ≡ 1 (mod 4) ∧ p₀ ≡ 3 (mod 4) ⟹ (p₀ ∣ a + b ↔ a + b = 2 p₀)`).
-/

@[expose] public section

open Finset

namespace OddCharSingleLog

/-! ## Section 3.1: Theorem 1.2(i) — Sub-`√(2 p₀)` Norm Cones & Automatic Primality -/

/-- **Theorem 1.2(i)** (`07ZZZZZZZ`–`07ZZZZZZZE`, Laws `490`–`495`):
1. Shifted `ℤ[√2]` positive-definite cone: `(u + 2 b)^2 - 2 b^2 = u^2 + 4 u b + 2 b^2 ≥ 1` for
   `1 ≤ u` and `0 ≤ b`.
2. Mod-`8` square obstruction on `(3 mod 8) ⊔ (7 mod 8)`: `m^2 % 8 ≠ 3 ∧ m^2 % 8 ≠ 7` for all `m`.
3. Universal sub-cube-root automatic primality: if `1 < d < (R + 1)^2` and every prime `p ∣ d`
   satisfies `R < p`, then `d.Prime`.
4. Compact sub-`√(2 p₀)` Möbius-square support: `1 ≤ n₁ → d^2 * n₁ < 2 * p₀ → d^2 < 2 * p₀`. -/
theorem thm_1_2_i_sub_sqrt_norm_cones_and_auto_primality :
    (∀ u b : ℤ, 1 ≤ u → 0 ≤ b →
      (u + 2 * b) ^ 2 - 2 * b ^ 2 = u ^ 2 + 4 * u * b + 2 * b ^ 2 ∧
      1 ≤ (u + 2 * b) ^ 2 - 2 * b ^ 2) ∧
    (∀ m : ℕ, m ^ 2 % 8 ≠ 3 ∧ m ^ 2 % 8 ≠ 7) ∧
    (∀ d R : ℕ, 1 < d → d < (R + 1) ^ 2 →
      (∀ p : ℕ, p.Prime → p ∣ d → R < p) → d.Prime) ∧
    (∀ d n₁ p₀ : ℕ, 1 ≤ n₁ → d ^ 2 * n₁ < 2 * p₀ → d ^ 2 < 2 * p₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u b hu hb
    refine ⟨by ring, ?_⟩
    nlinarith [sq_nonneg b]
  · intro m
    have hlt : m % 8 < 8 := Nat.mod_lt m (by decide)
    rw [Nat.pow_mod]
    interval_cases (m % 8) <;> decide
  · intro d R hd1 hd_lt hrough
    set p := d.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ d := Nat.minFac_dvd d
    have hp_gt : R < p := hrough p hp_prime hp_dvd
    by_cases hpd : p = d
    · exact hpd ▸ hp_prime
    · exfalso
      obtain ⟨k, hdk⟩ : ∃ k, d = p * k := dvd_iff_exists_eq_mul_right.mp hp_dvd
      have hk_gt1 : 1 < k := by
        by_cases hk0 : k = 0
        · rw [hk0, mul_zero] at hdk; omega
        · by_cases hk1 : k = 1
          · rw [hk1, mul_one] at hdk; exact False.elim (hpd hdk.symm)
          · omega
      set q := k.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
      have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_k ⟨p, by rw [hdk, mul_comm]⟩
      have hq_gt : R < q := hrough q hq_prime hq_dvd_d
      have hk_ge_q : q ≤ k := Nat.le_of_dvd (by omega) hq_dvd_k
      have hbig : (R + 1) ^ 2 ≤ d := by
        calc
          (R + 1) ^ 2 = (R + 1) * (R + 1) := by ring
          _ ≤ p * k := Nat.mul_le_mul hp_gt (le_trans hq_gt hk_ge_q)
          _ = d := hdk.symm
      omega
  · intro d n₁ p₀ hn₁ hlt
    exact lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (d ^ 2) hn₁) hlt

/-! ## Section 3.2: Theorem 1.2(ii) — Odd-Split Kloosterman Kernel & Exact `2 p₀²` Second Moment -/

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

/-- Additive character on `ZMod c`. -/
noncomputable def zmodAddChar (c : ℕ) (z : ZMod c) : ℂ :=
  stdAddChar c (z.val : ℤ)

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

/-- Classical `GL₂` Kloosterman sum `S(a, b; c) = ∑_{x ∈ (ℤ/cℤ)ˣ} e_c(a x + b x⁻¹)`. -/
noncomputable def kloostermanZMod (c : ℕ) [NeZero c] (a b : ZMod c) : ℂ :=
  ∑ x : (ZMod c)ˣ,
    zmodAddChar c (a * (x : ZMod c) + b * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Odd-split Kloosterman kernel `K_-(B; p₀) := S(1, B; p₀) - S(1, -B; p₀)` on `ZMod p₀`. -/
noncomputable def oddSplitKloosterman (p₀ : ℕ) [NeZero p₀] (B : ZMod p₀) : ℂ :=
  kloostermanZMod p₀ 1 B - kloostermanZMod p₀ 1 (-B)

private lemma units_neg_inv_coe {c : ℕ} [NeZero c] (x : (ZMod c)ˣ) :
    (((-x)⁻¹ : (ZMod c)ˣ) : ZMod c) = -(((x⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  have hu : (-x) * (-(x⁻¹)) = 1 := by
    apply Units.ext
    push_cast
    calc
      -(x : ZMod c) * -((x⁻¹ : (ZMod c)ˣ) : ZMod c)
          = (x : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) := by ring
      _ = 1 := Units.mul_inv x
  have hinv : (-x)⁻¹ = -(x⁻¹) := by
    calc
      (-x)⁻¹ = (-x)⁻¹ * ((-x) * -(x⁻¹)) := by rw [hu, mul_one]
      _ = ((-x)⁻¹ * (-x)) * -(x⁻¹) := by rw [mul_assoc]
      _ = -(x⁻¹) := by rw [inv_mul_cancel, one_mul]
  rw [hinv]
  push_cast
  rfl

/-- Every Kloosterman sum `S(a, b; c)` is real (`conj S(a, b; c) = S(a, b; c)`). -/
theorem star_kloostermanZMod (c : ℕ) [NeZero c] (a b : ZMod c) :
    starRingEnd ℂ (kloostermanZMod c a b) = kloostermanZMod c a b := by
  unfold kloostermanZMod
  simp only [map_sum, star_zmodAddChar]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod c)ˣ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change zmodAddChar c (-(a * ↑(-x) + b * ↑(-x)⁻¹)) =
    zmodAddChar c (a * ↑x + b * ↑x⁻¹)
  rw [units_neg_inv_coe x]
  push_cast
  congr 1
  ring

private lemma sum_kloosterman_sq (p₀ : ℕ) [Fact p₀.Prime] :
    (∑ B : ZMod p₀, (kloostermanZMod p₀ 1 B) ^ 2) =
      (p₀ : ℂ) * ((p₀ : ℂ) - 1) := by
  unfold kloostermanZMod
  simp_rw [sq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ x : (ZMod p₀)ˣ, ∑ B : ZMod p₀, ∑ y : (ZMod p₀)ˣ,
        zmodAddChar p₀ (1 * (x : ZMod p₀) + B * ((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) *
          zmodAddChar p₀ (1 * (y : ZMod p₀) + B * ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀))) =
      ∑ x : (ZMod p₀)ˣ, ∑ y : (ZMod p₀)ˣ,
        zmodAddChar p₀ ((x : ZMod p₀) + (y : ZMod p₀)) *
          ∑ B : ZMod p₀,
            zmodAddChar p₀ ((((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) +
              ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * B) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← zmodAddChar_add, ← zmodAddChar_add]
    congr 1
    ring
  rw [hswap]
  have hdiag :
      ∀ x : (ZMod p₀)ˣ,
        (∑ y : (ZMod p₀)ˣ,
          zmodAddChar p₀ ((x : ZMod p₀) + (y : ZMod p₀)) *
            ∑ B : ZMod p₀,
              zmodAddChar p₀ ((((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) +
                ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * B)) = (p₀ : ℂ) := by
    intro x
    simp only [sum_zmodAddChar_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-x))]
    have hhit :
        (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) + (((-x)⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) = 0 := by
      rw [units_neg_inv_coe x, add_neg_cancel]
    have herase :
        (∑ y ∈ (Finset.univ : Finset (ZMod p₀)ˣ).erase (-x),
          zmodAddChar p₀ ((x : ZMod p₀) + (y : ZMod p₀)) *
            (if (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) +
              ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) = 0 then (p₀ : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : y ≠ -x := (Finset.mem_erase.mp hy).1
      have hnz : (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) + ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) ≠ 0 := by
        intro h0
        apply hne
        apply Units.ext
        have hinv_eq : ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) = -((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) :=
          eq_neg_of_add_eq_zero_right h0
        have hmul :
            (y : ZMod p₀) * ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) * (x : ZMod p₀) =
              (y : ZMod p₀) * (-((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * (x : ZMod p₀) := by
          rw [hinv_eq]
        have hl : (y : ZMod p₀) * ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) * (x : ZMod p₀) =
            (x : ZMod p₀) := by rw [Units.mul_inv, one_mul]
        have hr : (y : ZMod p₀) * (-((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * (x : ZMod p₀) =
            -(y : ZMod p₀) := by
          calc
            (y : ZMod p₀) * (-((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * (x : ZMod p₀)
                = -(y : ZMod p₀) * (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) * (x : ZMod p₀)) := by ring
            _ = -(y : ZMod p₀) := by rw [Units.inv_mul, mul_one]
        rw [hl, hr] at hmul
        rw [Units.val_neg, hmul, neg_neg]
      rw [ite_eq_right hnz, mul_zero]
    rw [herase, add_zero, ite_eq_left hhit]
    push_cast
    rw [add_neg_cancel, zmodAddChar_zero, one_mul]
  simp_rw [hdiag]
  have hcard : ((Finset.univ : Finset (ZMod p₀)ˣ).card : ℂ) = (p₀ : ℂ) - 1 := by
    have h1 := sum_units_zmodAddChar_mul p₀ 0
    rw [ite_eq_left rfl] at h1
    have h2 :
        (∑ u : (ZMod p₀)ˣ, zmodAddChar p₀ (0 * (u : ZMod p₀))) =
          ((Finset.univ : Finset (ZMod p₀)ˣ).card : ℂ) := by
      trans (∑ _u : (ZMod p₀)ˣ, (1 : ℂ))
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [zero_mul, zmodAddChar_zero]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rwa [h2] at h1
  rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

private lemma sum_kloosterman_mul_neg (p₀ : ℕ) [Fact p₀.Prime] (hp2 : p₀ ≠ 2) :
    (∑ B : ZMod p₀, kloostermanZMod p₀ 1 B * kloostermanZMod p₀ 1 (-B)) =
      -(p₀ : ℂ) := by
  have h2 : (2 : ZMod p₀) ≠ 0 := by
    intro h0
    have hdvd : p₀ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p₀).mp (by simpa using h0)
    have hle : p₀ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p₀ := (Fact.out : p₀.Prime).two_le
    omega
  have hrew_real :
      (∑ B : ZMod p₀, kloostermanZMod p₀ 1 B * kloostermanZMod p₀ 1 (-B)) =
        ∑ B : ZMod p₀,
          kloostermanZMod p₀ 1 B * starRingEnd ℂ (kloostermanZMod p₀ 1 (-B)) :=
    Finset.sum_congr rfl fun B _ => by rw [star_kloostermanZMod p₀ 1 (-B)]
  rw [hrew_real]
  unfold kloostermanZMod
  simp only [map_sum, star_zmodAddChar]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ x : (ZMod p₀)ˣ, ∑ B : ZMod p₀, ∑ y : (ZMod p₀)ˣ,
        zmodAddChar p₀ (1 * (x : ZMod p₀) + B * ((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) *
          zmodAddChar p₀ (-(1 * (y : ZMod p₀) + -B * ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)))) =
      ∑ x : (ZMod p₀)ˣ, ∑ y : (ZMod p₀)ˣ,
        zmodAddChar p₀ ((x : ZMod p₀) - (y : ZMod p₀)) *
          ∑ B : ZMod p₀,
            zmodAddChar p₀ ((((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) +
              ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * B) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← zmodAddChar_add, ← zmodAddChar_add]
    congr 1
    ring
  rw [hswap]
  have hdiag :
      ∀ x : (ZMod p₀)ˣ,
        (∑ y : (ZMod p₀)ˣ,
          zmodAddChar p₀ ((x : ZMod p₀) - (y : ZMod p₀)) *
            ∑ B : ZMod p₀,
              zmodAddChar p₀ ((((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) +
                ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * B)) =
        (p₀ : ℂ) * zmodAddChar p₀ ((2 : ZMod p₀) * (x : ZMod p₀)) := by
    intro x
    simp only [sum_zmodAddChar_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-x))]
    have hhit :
        (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) + (((-x)⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) = 0 := by
      rw [units_neg_inv_coe x, add_neg_cancel]
    have herase :
        (∑ y ∈ (Finset.univ : Finset (ZMod p₀)ˣ).erase (-x),
          zmodAddChar p₀ ((x : ZMod p₀) - (y : ZMod p₀)) *
            (if (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) +
              ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) = 0 then (p₀ : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : y ≠ -x := (Finset.mem_erase.mp hy).1
      have hnz : (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) + ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) ≠ 0 := by
        intro h0
        apply hne
        apply Units.ext
        have hinv_eq : ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) = -((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) :=
          eq_neg_of_add_eq_zero_right h0
        have hmul :
            (y : ZMod p₀) * ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) * (x : ZMod p₀) =
              (y : ZMod p₀) * (-((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * (x : ZMod p₀) := by
          rw [hinv_eq]
        have hl : (y : ZMod p₀) * ((y⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) * (x : ZMod p₀) =
            (x : ZMod p₀) := by rw [Units.mul_inv, one_mul]
        have hr : (y : ZMod p₀) * (-((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * (x : ZMod p₀) =
            -(y : ZMod p₀) := by
          calc
            (y : ZMod p₀) * (-((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀)) * (x : ZMod p₀)
                = -(y : ZMod p₀) * (((x⁻¹ : (ZMod p₀)ˣ) : ZMod p₀) * (x : ZMod p₀)) := by ring
            _ = -(y : ZMod p₀) := by rw [Units.inv_mul, mul_one]
        rw [hl, hr] at hmul
        rw [Units.val_neg, hmul, neg_neg]
      rw [ite_eq_right hnz, mul_zero]
    rw [herase, add_zero, ite_eq_left hhit]
    push_cast
    have h2x : (x : ZMod p₀) - -(x : ZMod p₀) = (2 : ZMod p₀) * (x : ZMod p₀) := by ring
    rw [h2x, mul_comm]
  simp_rw [hdiag, ← Finset.mul_sum]
  rw [sum_units_zmodAddChar_mul p₀ 2, ite_eq_right h2, zero_sub, mul_neg_one]

/-- **Theorem 1.2(ii)** (`07ZZZZZZZF`–`07ZZZZZZZH`, Laws `496`–`498`):
For every odd prime `p₀`:
1. Skew-symmetry: `oddSplitKloosterman p₀ (-B) = -oddSplitKloosterman p₀ B` (and vanishing at `0`).
2. Reality: `starRingEnd ℂ (oddSplitKloosterman p₀ B) = oddSplitKloosterman p₀ B`.
3. Exact Parseval second moment:
   `∑_{B ∈ ZMod p₀} (oddSplitKloosterman p₀ B)^2 = 2 p₀^2`. -/
theorem thm_1_2_ii_odd_split_kloosterman_duality (p₀ : ℕ) [Fact p₀.Prime] (hp2 : p₀ ≠ 2) :
    (∀ B : ZMod p₀, oddSplitKloosterman p₀ (-B) = -oddSplitKloosterman p₀ B) ∧
    (∀ B : ZMod p₀,
      starRingEnd ℂ (oddSplitKloosterman p₀ B) = oddSplitKloosterman p₀ B) ∧
    (∑ B : ZMod p₀, (oddSplitKloosterman p₀ B) ^ 2) = 2 * (p₀ : ℂ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro B
    unfold oddSplitKloosterman
    rw [neg_neg]
    ring
  · intro B
    unfold oddSplitKloosterman
    rw [map_sub, star_kloostermanZMod, star_kloostermanZMod]
  · unfold oddSplitKloosterman
    have hexp :
        (∑ B : ZMod p₀, (kloostermanZMod p₀ 1 B - kloostermanZMod p₀ 1 (-B)) ^ 2) =
          (∑ B : ZMod p₀, (kloostermanZMod p₀ 1 B) ^ 2) +
            (∑ B : ZMod p₀, (kloostermanZMod p₀ 1 (-B)) ^ 2) -
            2 * ∑ B : ZMod p₀, kloostermanZMod p₀ 1 B * kloostermanZMod p₀ 1 (-B) := by
      have hpt :
          ∀ B : ZMod p₀,
            (kloostermanZMod p₀ 1 B - kloostermanZMod p₀ 1 (-B)) ^ 2 =
              (kloostermanZMod p₀ 1 B) ^ 2 + (kloostermanZMod p₀ 1 (-B)) ^ 2 -
                2 * (kloostermanZMod p₀ 1 B * kloostermanZMod p₀ 1 (-B)) := fun _ => by ring
      rw [Finset.sum_congr rfl fun B _ => hpt B]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hneg_sq :
        (∑ B : ZMod p₀, (kloostermanZMod p₀ 1 (-B)) ^ 2) =
          ∑ B : ZMod p₀, (kloostermanZMod p₀ 1 B) ^ 2 :=
      Equiv.sum_comp (Equiv.neg (ZMod p₀)) (fun B => (kloostermanZMod p₀ 1 B) ^ 2)
    rw [hexp, hneg_sq, sum_kloosterman_sq p₀, sum_kloosterman_mul_neg p₀ hp2]
    ring

/-! ## Section 3.3: Theorem 1.2(iii) — Historic 500th Law & Wide-Spectrum `6 p₀` Gap -/

/-- **Theorem 1.2(iii)** (`07ZZZZZZZJ`–`07ZZZZZZZN`, Laws `500`–`504`):
1. Historic 500th Law: `2 < e < 3`, `1 / 4 < 1 / (e + 1)`, and
   `Disjoint (Set.Ioo (0 : ℝ) (1 / 4)) (Set.Ioo (1 / (e + 1)) (1 / 2))`.
2. Sub-`p₀` critical-line zero off-diagonal congruence (`Law 503`): for odd `p₀` and odd
   `1 ≤ u, v < p₀`, `¬ (p₀ ∣ u + v)`.
3. Wide-spectrum `(1 mod 4)^2` `6 p₀` zero-parasite gap (`Law 504`): for `p₀ ≡ 3 (mod 4)` and
   `1 ≤ a, b` with `a ≡ 1 (mod 4)`, `b ≡ 1 (mod 4)`, and `a + b < 6 p₀` (covering the entire
   `3 p₀ × 2 p₀` rectangle), `p₀ ∣ a + b ↔ a + b = 2 p₀`. -/
theorem thm_1_2_iii_historic_500th_law_and_wide_spectrum :
    ((2 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 3 ∧
      (1 : ℝ) / 4 < 1 / (Real.exp 1 + 1) ∧
      Disjoint (Set.Ioo (0 : ℝ) (1 / 4)) (Set.Ioo (1 / (Real.exp 1 + 1)) (1 / 2))) ∧
    (∀ p₀ u v : ℕ,
      p₀ % 2 = 1 → u % 2 = 1 → v % 2 = 1 →
      1 ≤ u → u < p₀ → 1 ≤ v → v < p₀ → ¬ (p₀ ∣ u + v)) ∧
    (∀ p₀ a b : ℕ,
      p₀ % 4 = 3 → a % 4 = 1 → b % 4 = 1 →
      1 ≤ a → 1 ≤ b → a + b < 6 * p₀ →
      (p₀ ∣ a + b ↔ a + b = 2 * p₀)) := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have he_lt3 : Real.exp 1 < 3 := by
    have hstep : (5 : ℝ) / 6 < Real.exp (-1 / 6) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)
      linarith
    have hpow : ((5 : ℝ) / 6) ^ 6 < (Real.exp (-1 / 6)) ^ 6 :=
      pow_lt_pow_left₀ hstep (by norm_num) (by decide)
    have hexp_neg1 : (Real.exp (-1 / 6)) ^ 6 = Real.exp (-1) := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [hexp_neg1] at hpow
    have hthird : (1 : ℝ) / 3 < Real.exp (-1) := by
      have hnum : (1 : ℝ) / 3 < ((5 : ℝ) / 6) ^ 6 := by norm_num
      exact lt_trans hnum hpow
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hquarter : (1 : ℝ) / 4 < 1 / (Real.exp 1 + 1) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  refine ⟨⟨he_gt2, he_lt3, hquarter, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with ⟨_, hx_lt⟩
    rcases hx2 with ⟨hx_gt, _⟩
    linarith
  · intro p₀ u v hp0 hu hv hu1 hup hv1 hvp ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt2 : k < 2 := by
      by_contra hge2
      have h2 : 2 * p₀ ≤ p₀ * k := by
        rw [mul_comm p₀ k]
        exact Nat.mul_le_mul_right p₀ (by omega)
      omega
    have hk_eq1 : k = 1 := by omega
    rw [hk_eq1, mul_one] at hk
    omega
  · intro p₀ a b hp0 ha hb ha1 hb1 hlt6
    refine ⟨fun ⟨k, hk⟩ => ?_, fun heq => ⟨2, by rw [heq, mul_comm]⟩⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt6 : k < 6 := by
      by_contra hge6
      have h6 : 6 * p₀ ≤ p₀ * k := by
        rw [mul_comm p₀ k]
        exact Nat.mul_le_mul_right p₀ (by omega)
      omega
    have hab_mod : (a + b) % 4 = 2 := by omega
    have hpk_mod : (p₀ * k) % 4 = (3 * (k % 4)) % 4 := by
      rw [Nat.mul_mod, hp0]
    have h3k : (3 * (k % 4)) % 4 = 2 := by rw [← hpk_mod, ← hk, hab_mod]
    have hk2 : k = 2 := by
      interval_cases k <;> revert h3k <;> decide
    rw [hk, hk2]
    ring

end OddCharSingleLog
