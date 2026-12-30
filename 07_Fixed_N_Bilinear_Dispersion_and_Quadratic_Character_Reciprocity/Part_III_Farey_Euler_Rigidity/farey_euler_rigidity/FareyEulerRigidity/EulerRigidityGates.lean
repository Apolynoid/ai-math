module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta
public import Mathlib.Tactic

/-!
# Euler-Product Convolution Rigidity Gates: Integral-Domain Uniqueness and Frobenius Divisibility

This module formalizes **Theorem 1.3(i)–(iii)** of
`paper_sub_sqrt_farey_conductor_euler_rigidity.tex`:

* **Theorem 1.3(i)** (`arithmeticFunction_noZeroDivisors` &
  `thm_1_3_i_euler_rigidity_uniqueness_hierarchy`, `07ZZZV`–`07ZZZZZH` `EP₁₂`–`EP₅₀`):
  `ArithmeticFunction R` has no zero divisors whenever `R` is a commutative ring without zero
  divisors; consequently, in `ArithmeticFunction ℤ`,
  `f ^ (2 m) = τ₂ ^ (2 m - 1) * f ↔ f = 0 ∨ f = τ₂` for every `m ≥ 1` (covering `EP₁₂` at `m = 1`
  without any `f(1) ≠ 0` hypothesis!) and
  `f ^ (2 m + 1) = τ₂ ^ (2 m) * f ↔ f = 0 ∨ f = τ₂ ∨ f = -τ₂` (covering `EP₁₃` at `m = 1`).
* **Theorem 1.3(ii)** (`thm_1_3_ii_nicomachus_divisor_cube_ep6`, `07ZZZO` Eq. `(7.264)`):
  Nicomachus divisor-cube gate `∑_{d ∣ p^k} τ₂(d)^3 = τ₃(p^k)^2` on all prime powers `p^k`.
* **Theorem 1.3(iii)** (`thm_1_3_iii_dirichlet_frobenius_divisibility_tower`, `EP₅₁`–`EP₈₂`):
  for ANY (not necessarily multiplicative!) `f : ArithmeticFunction ℤ`, prime `p`, exponent `r ≥ 1`,
  and `n ≥ 1`, if `n` is not a `p^r`-th power (`¬ ∃ m, m ^ (p ^ r) = n`), then
  `(p : ℤ) ∣ (f ^ (p ^ r)) n`; and for distinct primes `p ≠ q`, `(p * q : ℤ) ∣ (f ^ (p * q)) n`
  whenever `n` is neither a `p`-th nor a `q`-th power.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta

namespace FareyEulerRigidity

/-! ## Section 4.1: Theorem 1.3(i) — Integral Domain & Uniqueness Hierarchy (`EP₁₂`–`EP₅₀`) -/

/-- `ArithmeticFunction R` has no zero divisors whenever `R` is a commutative ring with
`NoZeroDivisors`. -/
theorem arithmeticFunction_mul_eq_zero_iff {R : Type*} [CommRing R] [NoZeroDivisors R]
    (g h : ArithmeticFunction R) :
    g * h = 0 ↔ g = 0 ∨ h = 0 := by
  classical
  refine ⟨fun hgh => ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hg0, hh0⟩
    have hex_g : ∃ m : ℕ, g m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hg0
      ext m; simp [hall m]
    have hex_h : ∃ k : ℕ, h k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hh0
      ext k; simp [hall k]
    let m := Nat.find hex_g
    let k := Nat.find hex_h
    have hgm : g m ≠ 0 := Nat.find_spec hex_g
    have hhk : h k ≠ 0 := Nat.find_spec hex_h
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 => hgm (by simp [hm0])
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun hk0 => hhk (by simp [hk0])
    have hval : (g * h) (m * k) = 0 := by rw [hgh]; simp
    rw [ArithmeticFunction.mul_apply] at hval
    have hmem : (m, k) ∈ (m * k).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero (by omega) (by omega)⟩
    rw [← Finset.add_sum_erase _ _ hmem] at hval
    have herase :
        (∑ x ∈ (m * k).divisorsAntidiagonal.erase (m, k), g x.1 * h x.2) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases Finset.mem_erase.mp hx with ⟨hne, hanti⟩
      rcases Nat.mem_divisorsAntidiagonal.mp hanti with ⟨hprod, _⟩
      by_cases hx1 : x.1 < m
      · rw [by_contra fun hgx => Nat.find_min hex_g hx1 hgx, zero_mul]
      · have hx1_ge : m ≤ x.1 := le_of_not_gt hx1
        have hx1_gt : m < x.1 := by
          by_contra hnot_gt
          have hx1_eq : x.1 = m := by omega
          have hx2_eq : x.2 = k := by
            have hprod' : m * x.2 = m * k := hx1_eq ▸ hprod
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hprod'
          exact hne (Prod.ext hx1_eq hx2_eq)
        have hx2_lt : x.2 < k := by
          by_contra hnot_lt
          have hx2_ge : k ≤ x.2 := le_of_not_gt hnot_lt
          have hbig : m * k < x.1 * x.2 :=
            mul_lt_mul hx1_gt hx2_ge (by omega) (by omega)
          omega
        rw [by_contra fun hhx => Nat.find_min hex_h hx2_lt hhx, mul_zero]
    rw [herase, add_zero] at hval
    exact (mul_eq_zero.mp hval).elim hgm hhk
  · rintro (rfl | rfl) <;> simp

/-- Integer divisor function `τ₂ = ζ * ζ` in `ArithmeticFunction ℤ`. -/
def tau2Int : ArithmeticFunction ℤ :=
  (ζ : ArithmeticFunction ℤ) * (ζ : ArithmeticFunction ℤ)

@[simp]
theorem tau2Int_one : tau2Int 1 = 1 := by
  unfold tau2Int
  rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one]
  simp

private lemma pow_apply_one_int (f : ArithmeticFunction ℤ) (k : ℕ) :
    (f ^ k) 1 = (f 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
        Finset.sum_singleton, ih]

private lemma geom_sum_factor (a b : ArithmeticFunction ℤ) (r : ℕ) :
    (a - b) * (∑ j ∈ range r, a ^ j * b ^ (r - 1 - j)) = a ^ r - b ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      cases r with
      | zero => simp
      | succ r =>
          have hsplit :
              (∑ j ∈ range (r + 2), a ^ j * b ^ (r + 1 - j)) =
                b * (∑ j ∈ range (r + 1), a ^ j * b ^ (r - j)) + a ^ (r + 1) := by
            rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [mem_range] at hj
            have hsub : r + 1 - j = (r - j) + 1 := by omega
            rw [hsub, pow_succ]
            ring
          have ih' : (a - b) * (∑ j ∈ range (r + 1), a ^ j * b ^ (r - j)) =
              a ^ (r + 1) - b ^ (r + 1) := by simpa using ih
          simp only [Nat.add_sub_cancel]
          rw [hsplit, mul_add]
          calc
            (a - b) * (b * ∑ j ∈ range (r + 1), a ^ j * b ^ (r - j)) +
                (a - b) * a ^ (r + 1)
                = b * ((a - b) * ∑ j ∈ range (r + 1), a ^ j * b ^ (r - j)) +
                    (a - b) * a ^ (r + 1) := by ring
            _ = b * (a ^ (r + 1) - b ^ (r + 1)) + (a - b) * a ^ (r + 1) := by rw [ih']
            _ = a ^ (r + 2) - b ^ (r + 2) := by
                  rw [pow_succ a (r + 1), pow_succ b (r + 1)]; ring

private lemma arith_sum_apply_int {ι : Type*} (s : Finset ι)
    (F : ι → ArithmeticFunction ℤ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma odd_pow_eq_tau2_pow_iff (f : ArithmeticFunction ℤ) {r : ℕ}
    (hr : 1 ≤ r) (hodd : r % 2 = 1) :
    f ^ r = tau2Int ^ r ↔ f = tau2Int := by
  refine ⟨fun hpow => ?_, fun h => by rw [h]⟩
  have h1 : (f 1) ^ r = 1 := by
    have hval := congrArg (fun g : ArithmeticFunction ℤ => g 1) hpow
    rwa [pow_apply_one_int, pow_apply_one_int, tau2Int_one, one_pow] at hval
  have hf1 : f 1 = 1 := by
    have habs : |f 1| ^ r = 1 := by rw [← abs_pow, h1, abs_one]
    have habs1 : |f 1| = 1 := by
      by_cases ha0 : |f 1| = 0
      · rw [ha0, zero_pow (by omega)] at habs; omega
      · by_cases ha2 : 2 ≤ |f 1|
        · have hbig : (2 : ℤ) ^ 1 ≤ |f 1| ^ r :=
            le_trans (pow_le_pow_right₀ (by decide) hr)
              (pow_le_pow_left₀ (by decide) ha2 r)
          omega
        · have hnn : 0 ≤ |f 1| := abs_nonneg _
          omega
    rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp habs1 with hpos | hneg
    · exact hpos
    · exfalso
      obtain ⟨t, ht⟩ : ∃ t : ℕ, r = 2 * t + 1 := ⟨r / 2, by omega⟩
      rw [hneg, ht, pow_add, pow_mul] at h1
      have hsq : ((-1 : ℤ) ^ 2) = 1 := by decide
      rw [hsq, one_pow] at h1
      norm_num at h1
  have hfac :
      (f - tau2Int) * (∑ j ∈ range r, f ^ j * tau2Int ^ (r - 1 - j)) = 0 := by
    rw [geom_sum_factor, hpow, sub_self]
  rcases (arithmeticFunction_mul_eq_zero_iff _ _).mp hfac with hsub | hgeom
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hval1 : (∑ j ∈ range r, f ^ j * tau2Int ^ (r - 1 - j)) 1 = 0 := by
      rw [hgeom]; simp
    rw [arith_sum_apply_int] at hval1
    have hterm1 :
        ∀ j ∈ range r, (f ^ j * tau2Int ^ (r - 1 - j)) 1 = 1 := by
      intro j _
      rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
        pow_apply_one_int, pow_apply_one_int, hf1, tau2Int_one, one_pow, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hval1
    have hrZ : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hrZ hval1

/-- **Theorem 1.3(i)** (`07ZZZV`–`07ZZZZZH`, `EP₁₂`–`EP₅₀`):
1. Universal even-degree Euler-product uniqueness (`EP₁₂` at `m = 1`): for every `m ≥ 1` and
   `f : ArithmeticFunction ℤ`, `f ^ (2 m) = τ₂ ^ (2 m - 1) * f ↔ f = 0 ∨ f = τ₂`.
2. Universal odd-degree Euler-product uniqueness (`EP₁₃` at `m = 1`): for every `m ≥ 1` and
   `f : ArithmeticFunction ℤ`,
   `f ^ (2 m + 1) = τ₂ ^ (2 m) * f ↔ f = 0 ∨ f = τ₂ ∨ f = -τ₂` (and `f = τ₂` whenever `0 < f 1`). -/
theorem thm_1_3_i_euler_rigidity_uniqueness_hierarchy :
    (∀ (m : ℕ) (f : ArithmeticFunction ℤ), 1 ≤ m →
      (f ^ (2 * m) = tau2Int ^ (2 * m - 1) * f ↔ (f = 0 ∨ f = tau2Int))) ∧
    (∀ (m : ℕ) (f : ArithmeticFunction ℤ), 1 ≤ m →
      (f ^ (2 * m + 1) = tau2Int ^ (2 * m) * f ↔
        (f = 0 ∨ f = tau2Int ∨ f = -tau2Int))) := by
  refine ⟨?_, ?_⟩
  · intro m f hm
    refine ⟨fun heq => ?_, ?_⟩
    · have hprod : (f ^ (2 * m - 1) - tau2Int ^ (2 * m - 1)) * f = 0 := by
        have hpow : f ^ (2 * m - 1) * f = f ^ (2 * m) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [sub_mul, hpow, heq, sub_self]
      rcases (arithmeticFunction_mul_eq_zero_iff _ _).mp hprod with hpow_eq | hf0
      · right
        exact (odd_pow_eq_tau2_pow_iff f (by omega) (by omega)).mp (sub_eq_zero.mp hpow_eq)
      · exact Or.inl hf0
    · rintro (rfl | rfl)
      · rw [zero_pow (by omega), mul_zero]
      · rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  · intro m f hm
    refine ⟨fun heq => ?_, ?_⟩
    · have hprod : (f ^ (2 * m) - tau2Int ^ (2 * m)) * f = 0 := by
        rw [sub_mul, ← pow_succ, heq, sub_self]
      rcases (arithmeticFunction_mul_eq_zero_iff _ _).mp hprod with hpow_eq | hf0
      · right
        have hdiff_sq :
            (f ^ m - tau2Int ^ m) * (f ^ m + tau2Int ^ m) = 0 := by
          have h2m : (f ^ m) ^ 2 - (tau2Int ^ m) ^ 2 = 0 := by
            simpa [← pow_mul, mul_comm 2 m] using hpow_eq
          calc
            (f ^ m - tau2Int ^ m) * (f ^ m + tau2Int ^ m)
                = (f ^ m) ^ 2 - (tau2Int ^ m) ^ 2 := by ring
            _ = 0 := h2m
        rcases (arithmeticFunction_mul_eq_zero_iff _ _).mp hdiff_sq with hminus | hplus
        · by_cases hodd : m % 2 = 1
          · exact Or.inl ((odd_pow_eq_tau2_pow_iff f hm hodd).mp (sub_eq_zero.mp hminus))
          · have hfm : f ^ m = tau2Int ^ m := sub_eq_zero.mp hminus
            have hf1_sq : (f 1) ^ (2 * m) = 1 := by
              have hval := congrArg (fun g : ArithmeticFunction ℤ => g 1) (sub_eq_zero.mp hpow_eq)
              rwa [pow_apply_one_int, pow_apply_one_int, tau2Int_one, one_pow] at hval
            have hf1_pm : f 1 = 1 ∨ f 1 = -1 := by
              have habs : |f 1| ^ (2 * m) = 1 := by rw [← abs_pow, hf1_sq, abs_one]
              have habs1 : |f 1| = 1 := by
                by_cases ha0 : |f 1| = 0
                · rw [ha0, zero_pow (by omega)] at habs; omega
                · by_cases ha2 : 2 ≤ |f 1|
                  · have hbig : (2 : ℤ) ^ 1 ≤ |f 1| ^ (2 * m) :=
                      le_trans (pow_le_pow_right₀ (by decide) (by omega))
                        (pow_le_pow_left₀ (by decide) ha2 (2 * m))
                    omega
                  · have hnn : 0 ≤ |f 1| := abs_nonneg _
                    omega
              exact (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp habs1
            rcases hf1_pm with hf1_pos | hf1_neg
            · left
              have hfac :
                  (f - tau2Int) * (∑ j ∈ range m, f ^ j * tau2Int ^ (m - 1 - j)) = 0 := by
                rw [geom_sum_factor, hfm, sub_self]
              rcases (arithmeticFunction_mul_eq_zero_iff _ _).mp hfac with h1 | h2
              · exact sub_eq_zero.mp h1
              · exfalso
                have hv : (∑ j ∈ range m, f ^ j * tau2Int ^ (m - 1 - j)) 1 = 0 := by
                  rw [h2]; simp
                rw [arith_sum_apply_int] at hv
                have ht1 : ∀ j ∈ range m, (f ^ j * tau2Int ^ (m - 1 - j)) 1 = 1 := fun j _ => by
                  rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
                    Finset.sum_singleton, pow_apply_one_int, pow_apply_one_int, hf1_pos,
                    tau2Int_one, one_pow, one_pow, mul_one]
                rw [Finset.sum_congr rfl ht1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  mul_one] at hv
                exact (Nat.cast_ne_zero.mpr (by omega) : (m : ℤ) ≠ 0) hv
            · right
              have hneg_pow : (-f) ^ m = tau2Int ^ m := by
                obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k := ⟨m / 2, by omega⟩
                rw [hk, pow_mul, neg_sq, ← pow_mul, ← hk, hfm]
              have hfac :
                  ((-f) - tau2Int) * (∑ j ∈ range m, (-f) ^ j * tau2Int ^ (m - 1 - j)) = 0 := by
                rw [geom_sum_factor, hneg_pow, sub_self]
              rcases (arithmeticFunction_mul_eq_zero_iff _ _).mp hfac with h1 | h2
              · have hnf : -f = tau2Int := sub_eq_zero.mp h1
                rw [← hnf, neg_neg]
              · exfalso
                have hv : (∑ j ∈ range m, (-f) ^ j * tau2Int ^ (m - 1 - j)) 1 = 0 := by
                  rw [h2]; simp
                rw [arith_sum_apply_int] at hv
                have hnf1 : (-f) 1 = 1 := by simp [hf1_neg]
                have ht1 :
                    ∀ j ∈ range m, ((-f) ^ j * tau2Int ^ (m - 1 - j)) 1 = 1 := fun j _ => by
                  rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one,
                    Finset.sum_singleton, pow_apply_one_int, pow_apply_one_int, hnf1,
                    tau2Int_one, one_pow, one_pow, mul_one]
                rw [Finset.sum_congr rfl ht1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  mul_one] at hv
                exact (Nat.cast_ne_zero.mpr (by omega) : (m : ℤ) ≠ 0) hv
        · right
          have hfm_neg : f ^ m = -(tau2Int ^ m) := eq_neg_of_add_eq_zero_left hplus
          have hm_odd : m % 2 = 1 := by
            by_contra hnot_odd
            obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k := ⟨m / 2, by omega⟩
            have hval := congrArg (fun g : ArithmeticFunction ℤ => g 1) hfm_neg
            rw [neg_apply, pow_apply_one_int, pow_apply_one_int, tau2Int_one, one_pow, hk,
              pow_mul] at hval
            have hnn : 0 ≤ ((f 1) ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
            omega
          have hneg_pow : (-f) ^ m = tau2Int ^ m := by
            obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
            rw [hk, pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ, ← hk, hfm_neg,
              neg_neg]
          have hnf := (odd_pow_eq_tau2_pow_iff (-f) hm hm_odd).mp hneg_pow
          rw [← hnf, neg_neg]
      · exact Or.inl hf0
    · rintro (rfl | rfl | rfl)
      · rw [zero_pow (by omega), mul_zero]
      · rw [← pow_succ]
      · rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg]

/-! ## Section 4.2: Theorem 1.3(ii) — Nicomachus Divisor-Cube Gate `EP₆` -/

/-- Integer ternary divisor function `τ₃ = ζ^3` in `ArithmeticFunction ℤ`. -/
def tau3Int : ArithmeticFunction ℤ :=
  (ζ : ArithmeticFunction ℤ) ^ 3

/-- Evaluation of `τ₂(p^j) = j + 1` for prime `p`. -/
theorem tau2Int_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    tau2Int (p ^ j) = (j : ℤ) + 1 := by
  unfold tau2Int
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun u c => (ζ : ArithmeticFunction ℤ) u *
      (ζ : ArithmeticFunction ℤ) c),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  have h1 :
      ∀ i ∈ range (j + 1),
        (ζ : ArithmeticFunction ℤ) ((Function.Embedding.mk (fun k => p ^ k)
          (Nat.pow_right_injective hp.two_le)) i) *
          (ζ : ArithmeticFunction ℤ) (p ^ j / (Function.Embedding.mk (fun k => p ^ k)
            (Nat.pow_right_injective hp.two_le)) i) = 1 := by
    intro i hi
    rw [mem_range] at hi
    change (ζ : ArithmeticFunction ℤ) (p ^ i) *
      (ζ : ArithmeticFunction ℤ) (p ^ j / p ^ i) = 1
    have hdiv : p ^ j / p ^ i = p ^ (j - i) := Nat.pow_div (by omega) hp.pos
    rw [hdiv]
    simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- Evaluation of `2 · τ₃(p^k) = (k + 1)(k + 2)` for prime `p`. -/
theorem two_mul_tau3Int_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2 * tau3Int (p ^ k) = ((k : ℤ) + 1) * ((k : ℤ) + 2) := by
  have hlin :
      ∀ m : ℕ, 2 * (∑ i ∈ range (m + 1), ((i : ℤ) + 1)) =
        ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
  have h3 : tau3Int = tau2Int * (ζ : ArithmeticFunction ℤ) := by
    unfold tau3Int tau2Int
    ring
  rw [h3, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun u c => tau2Int u * (ζ : ArithmeticFunction ℤ) c),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  have hterm :
      ∀ i ∈ range (k + 1),
        tau2Int ((Function.Embedding.mk (fun m => p ^ m)
          (Nat.pow_right_injective hp.two_le)) i) *
          (ζ : ArithmeticFunction ℤ) (p ^ k / (Function.Embedding.mk (fun m => p ^ m)
            (Nat.pow_right_injective hp.two_le)) i) = (i : ℤ) + 1 := by
    intro i hi
    rw [mem_range] at hi
    change tau2Int (p ^ i) * (ζ : ArithmeticFunction ℤ) (p ^ k / p ^ i) = (i : ℤ) + 1
    have hdiv : p ^ k / p ^ i = p ^ (k - i) := Nat.pow_div (by omega) hp.pos
    rw [hdiv, tau2Int_prime_pow hp i]
    simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
  rw [Finset.sum_congr rfl hterm]
  exact hlin k

/-- **Theorem 1.3(ii)** (`07ZZZO` Eq. `(7.264)`, `EP₆`): Nicomachus divisor-cube identity
`∑_{d ∣ p^k} τ₂(d)^3 = τ₃(p^k)^2` across all primes `p` and exponents `k ∈ ℕ`. -/
theorem thm_1_3_ii_nicomachus_divisor_cube_ep6 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p ^ k).divisors, (tau2Int d) ^ 3) = (tau3Int (p ^ k)) ^ 2 := by
  have hcubes :
      ∀ m : ℕ, 4 * (∑ i ∈ range (m + 1), ((i : ℤ) + 1) ^ 3) =
        (((m : ℤ) + 1) * ((m : ℤ) + 2)) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
  apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
  have hrhs : 4 * (tau3Int (p ^ k)) ^ 2 = (((k : ℤ) + 1) * ((k : ℤ) + 2)) ^ 2 := by
    calc
      4 * (tau3Int (p ^ k)) ^ 2 = (2 * tau3Int (p ^ k)) ^ 2 := by ring
      _ = (((k : ℤ) + 1) * ((k : ℤ) + 2)) ^ 2 := by rw [two_mul_tau3Int_prime_pow hp k]
  rw [hrhs, Nat.divisors_prime_pow hp, Finset.sum_map]
  dsimp
  simp_rw [tau2Int_prime_pow hp]
  exact hcubes k

/-! ## Section 4.3: Theorem 1.3(iii) — Universal Characteristic-`p` Dirichlet Frobenius Tower -/

/-- Basis element `singleArith m c` supported at `m ≥ 1` in `ArithmeticFunction R`. -/
def singleArith {R : Type*} [Zero R] (m : ℕ) (c : R) : ArithmeticFunction R :=
  ⟨fun n => if n = m ∧ m ≠ 0 then c else 0, by
    split_ifs with h
    · exact False.elim (h.2 h.1.symm)
    · rfl⟩

@[simp]
theorem singleArith_apply {R : Type*} [Zero R] (m : ℕ) (c : R) (n : ℕ) :
    singleArith m c n = if n = m ∧ m ≠ 0 then c else 0 :=
  rfl

private lemma singleArith_mul {R : Type*} [CommSemiring R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : R) :
    singleArith a x * singleArith b y = singleArith (a * b) (x * y) := by
  ext n
  rw [ArithmeticFunction.mul_apply, singleArith_apply]
  by_cases hnab : n = a * b
  · subst hnab
    have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
    rw [ite_eq_left ⟨rfl, hab0⟩]
    have hmem : (a, b) ∈ (a * b).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hab0⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase :
        (∑ p ∈ (a * b).divisorsAntidiagonal.erase (a, b),
          singleArith a x p.1 * singleArith b y p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rcases Finset.mem_erase.mp hp with ⟨hne, hanti⟩
      rcases Nat.mem_divisorsAntidiagonal.mp hanti with ⟨hprod, _⟩
      by_cases hpa : p.1 = a
      · have hpb : p.2 ≠ b := fun h2 => hne (Prod.ext hpa h2)
        simp [singleArith_apply, hpb]
      · simp [singleArith_apply, hpa]
    rw [herase, add_zero]
    simp [singleArith_apply, ha, hb]
  · rw [ite_eq_right (fun h => hnab h.1)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, _⟩
    by_cases hpa : p.1 = a
    · have hpb : p.2 ≠ b := fun h2 => hnab (by rw [← hprod, hpa, h2])
      simp [singleArith_apply, hpb]
    · simp [singleArith_apply, hpa]

private lemma singleArith_pow {R : Type*} [CommSemiring R] {m : ℕ} (hm : m ≠ 0)
    (c : R) (k : ℕ) :
    (singleArith m c) ^ k = singleArith (m ^ k) (c ^ k) := by
  induction k with
  | zero =>
      ext n
      by_cases hn1 : n = 1 <;> simp [singleArith_apply, hn1]
  | succ k ih =>
      rw [pow_succ, ih, singleArith_mul (pow_ne_zero k hm) hm, ← pow_succ, ← pow_succ]

private lemma arith_sum_apply_zmod {ι : Type*} (p : ℕ) (s : Finset ι)
    (F : ι → ArithmeticFunction (ZMod p)) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Equality of Dirichlet convolution powers below a cutoff `N` whenever two arithmetic functions
agree on `[1, N]`. -/
private lemma pow_eq_on_le {R : Type*} [CommSemiring R] (g₁ g₂ : ArithmeticFunction R)
    (N k : ℕ) (h : ∀ m ≤ N, g₁ m = g₂ m) :
    ∀ n ≤ N, (g₁ ^ k) n = (g₂ ^ k) n := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
      intro n hn
      rw [pow_succ, pow_succ, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hn0⟩
      have hx1_pos : 1 ≤ x.1 := Nat.one_le_iff_ne_zero.mpr fun h0 =>
        hn0 (by rw [← hprod, h0, zero_mul])
      have hx2_pos : 1 ≤ x.2 := Nat.one_le_iff_ne_zero.mpr fun h0 =>
        hn0 (by rw [← hprod, h0, mul_zero])
      have hx1_le : x.1 ≤ N := le_trans (by simpa using Nat.mul_le_mul_left x.1 hx2_pos)
        (hprod ▸ hn)
      have hx2_le : x.2 ≤ N := le_trans (by simpa using Nat.mul_le_mul_right x.2 hx1_pos)
        (hprod ▸ hn)
      rw [ih x.1 hx1_le, h x.2 hx2_le]

/-- `CharP (ArithmeticFunction (ZMod p)) p` instance for applying `sum_pow_char`. -/
private lemma charP_arith_zmod (p : ℕ) [NeZero p] :
    CharP (ArithmeticFunction (ZMod p)) p := by
  refine ⟨fun k => ?_⟩
  have hcast : ∀ t : ℕ, (t : ArithmeticFunction (ZMod p)) = singleArith 1 (t : ZMod p) := by
    intro t
    induction t with
    | zero => ext n; simp [singleArith_apply]
    | succ t ih =>
        push_cast
        rw [ih]
        ext n
        rw [add_apply, singleArith_apply, singleArith_apply, ArithmeticFunction.one_apply]
        by_cases hn1 : n = 1
        · subst hn1; simp
        · simp [hn1]
  rw [hcast k]
  constructor
  · intro h0
    have hv : singleArith 1 (k : ZMod p) 1 = 0 := by rw [h0]; simp
    simp only [singleArith_apply, ne_eq, one_ne_zero, not_false_eq_true, and_self, ↓reduceIte] at hv
    exact (ZMod.natCast_eq_zero_iff k p).mp hv
  · intro hdvd
    have hz : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hdvd
    rw [hz]
    ext n; simp [singleArith_apply]

/-- Coefficientwise reduction modulo `p` on `ArithmeticFunction ℤ`. -/
def modpArithFun (p : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction (ZMod p) :=
  ⟨fun n => (f n : ZMod p), by simp⟩

@[simp]
theorem modpArithFun_apply (p : ℕ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    modpArithFun p f n = (f n : ZMod p) :=
  rfl

/-- Projection homomorphism `ArithmeticFunction ℤ →+* ArithmeticFunction (ZMod p)`. -/
def modpArithHom (p : ℕ) : ArithmeticFunction ℤ →+* ArithmeticFunction (ZMod p) where
  toFun := modpArithFun p
  map_one' := by
    ext n
    rw [modpArithFun_apply]
    by_cases hn1 : n = 1 <;> simp [hn1]
  map_mul' f g := by
    ext n
    simp [ArithmeticFunction.mul_apply]
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp

@[simp]
theorem modpArithHom_apply (p : ℕ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    modpArithHom p f n = (f n : ZMod p) :=
  rfl

private lemma finset_sum_pow_char_pow {R ι : Type*} [CommSemiring R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (s : Finset ι) (F : ι → R) (r : ℕ) :
    (∑ i ∈ s, F i) ^ (p ^ r) = ∑ i ∈ s, (F i) ^ (p ^ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char_pow _ _ p r, ih, Finset.sum_insert ha]

/-- Prime-power Frobenius convolution vanishing over `ZMod p`: for any
`g : ArithmeticFunction (ZMod p)`, prime `p`, `r : ℕ`, and `n` not of the form `m ^ (p ^ r)`,
`(g ^ (p ^ r)) n = 0`. -/
theorem zmod_dirichlet_frobenius_prime_pow_vanishing (p : ℕ) [Fact p.Prime]
    (g : ArithmeticFunction (ZMod p)) (r n : ℕ)
    (hnot_pow : ¬ ∃ m : ℕ, m ^ (p ^ r) = n) :
    (g ^ (p ^ r)) n = 0 := by
  have : CharP (ArithmeticFunction (ZMod p)) p := charP_arith_zmod p
  set gN : ArithmeticFunction (ZMod p) := ∑ m ∈ Icc 1 n, singleArith m (g m)
  have heq_le : ∀ m ≤ n, g m = gN m := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; simp
    · dsimp [gN]
      rw [arith_sum_apply_zmod]
      have hmem : m ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, hm⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase :
          (∑ j ∈ (Icc 1 n).erase m, singleArith j (g j) m) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : m ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [singleArith_apply, hne]
      rw [herase, add_zero, singleArith_apply, ite_eq_left ⟨rfl, hm0⟩]
  rw [pow_eq_on_le g gN n (p ^ r) heq_le n le_rfl]
  have hfrob :
      gN ^ (p ^ r) =
        ∑ m ∈ Icc 1 n, singleArith (m ^ (p ^ r)) ((g m) ^ (p ^ r)) := by
    dsimp [gN]
    rw [finset_sum_pow_char_pow p]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by rw [mem_Icc] at hm; omega
    exact singleArith_pow hm0 (g m) (p ^ r)
  rw [hfrob, arith_sum_apply_zmod]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [singleArith_apply]
  have hne : n ≠ m ^ (p ^ r) := fun heq => hnot_pow ⟨m, heq.symm⟩
  simp [hne]

/-- **Theorem 1.3(iii)** (`07ZZZZZI`–`07ZZZZZZN`, `EP₅₁`–`EP₈₂`):
1. Iterated prime-power Dirichlet Frobenius divisibility: for ANY (not necessarily multiplicative!)
   `f : ArithmeticFunction ℤ`, prime `p`, `r : ℕ`, and `n : ℕ` that is not a `p^r`-th power,
   `(p : ℤ) ∣ (f ^ (p ^ r)) n`.
2. Squarefree CRT composite Frobenius divisibility: for distinct primes `p ≠ q`, ANY
   `f : ArithmeticFunction ℤ`, and any `n : ℕ` that is neither a `p`-th power nor a `q`-th power,
   `((p * q : ℕ) : ℤ) ∣ (f ^ (p * q)) n`. -/
theorem thm_1_3_iii_dirichlet_frobenius_divisibility_tower :
    (∀ (p : ℕ) [Fact p.Prime] (f : ArithmeticFunction ℤ) (r n : ℕ),
      (¬ ∃ m : ℕ, m ^ (p ^ r) = n) → ((p : ℤ) ∣ (f ^ (p ^ r)) n)) ∧
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (f : ArithmeticFunction ℤ) (n : ℕ),
      p ≠ q → (¬ ∃ m : ℕ, m ^ p = n) → (¬ ∃ m : ℕ, m ^ q = n) →
      (((p * q : ℕ) : ℤ) ∣ (f ^ (p * q)) n)) := by
  refine ⟨?_, ?_⟩
  · intro p _ f r n hnot
    have hz : ((modpArithHom p (f ^ (p ^ r))) n) = 0 := by
      rw [map_pow]
      exact zmod_dirichlet_frobenius_prime_pow_vanishing p (modpArithHom p f) r n hnot
    change (((f ^ (p ^ r)) n : ℤ) : ZMod p) = 0 at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
  · intro p q _ _ f n hne hnot_p hnot_q
    have hp_dvd : (p : ℤ) ∣ (f ^ (p * q)) n := by
      have hrew : f ^ (p * q) = (f ^ q) ^ (p ^ 1) := by rw [pow_one, mul_comm, pow_mul]
      rw [hrew]
      have hz : ((modpArithHom p ((f ^ q) ^ (p ^ 1))) n) = 0 := by
        rw [map_pow]
        exact zmod_dirichlet_frobenius_prime_pow_vanishing p (modpArithHom p (f ^ q)) 1 n
          (by simpa using hnot_p)
      change ((((f ^ q) ^ (p ^ 1)) n : ℤ) : ZMod p) = 0 at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    have hq_dvd : (q : ℤ) ∣ (f ^ (p * q)) n := by
      have hrew : f ^ (p * q) = (f ^ p) ^ (q ^ 1) := by rw [pow_one, pow_mul]
      rw [hrew]
      have hz : ((modpArithHom q ((f ^ p) ^ (q ^ 1))) n) = 0 := by
        rw [map_pow]
        exact zmod_dirichlet_frobenius_prime_pow_vanishing q (modpArithHom q (f ^ p)) 1 n
          (by simpa using hnot_q)
      change ((((f ^ p) ^ (q ^ 1)) n : ℤ) : ZMod q) = 0 at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
    have hcop_nat : p.Coprime q := (Nat.coprime_primes Fact.out Fact.out).mpr hne
    have hcop_int : IsCoprime (p : ℤ) (q : ℤ) := Nat.Coprime.isCoprime hcop_nat
    simpa [Nat.cast_mul] using hcop_int.mul_dvd hp_dvd hq_dvd

end FareyEulerRigidity
