/-
  Module 3: UFDSquareProductCounting.lean
  Pure-`Init` (zero-Mathlib) formalization of Section 5 (Theorem 1.3(ii)) of
  `paper_f2_critical_reciprocal_energy.tex`:
  1. Constructive characteristic-2 square-root / squarefree-odd-core decomposition
     `gcd y (deriv y) = (sqRootPart y)^2` and `y = sqfreeCore y * (sqRootPart y)^2`
     with `coprime (sqfreeCore y) (deriv (sqfreeCore y))`;
  2. Complete 6-pair UFD square-product factorization
     `y_i = g * (∏_{j ≠ i} g_{ij}) * s_i^2` (covering all 2-, 3-, and 4-way common
     factors via `g = gcd(u, δ, h, u + δ + h)` and `g_{ij} = gcd(F_i, F_j)`),
     eliminating `s₄` via `y₄ = u + δ + h` and proving the 9-degree inequality
     `∑ d_{ij} + σ₁ + σ₂ + σ₃ ≤ 2 (m' - 1 - deg g)`;
  3. Explicit combinatorial bound `|𝒵_{D = 0}(m')| < C(2 m' + 6, 8) · 2^{2 m'}`.
-/

import CartierDeterminantAndDerivative
import CarlitzMooreRecurrence
import GabidulinTightness

/-- Standard Pascal binomial coefficient `Nat.choose` in pure `Init`. -/
def Nat.choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => Nat.choose n k + Nat.choose n (k + 1)

namespace F2CriticalInit

attribute [local instance] Classical.propDecidable

private theorem ite_true {α : Type} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := by
  simp [h]

private theorem ite_false {α : Type} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b := by
  simp [h]

/-! ## 1. Prime Multiplicity `ordP` and UFD Valuation Engine over `𝔽₂[T]` -/

/-- Fuel-bounded multiplicity of `p` in `y`. -/
def ordPAux : Nat → F2Poly → F2Poly → Nat
  | 0, _, _ => 0
  | fuel + 1, p, y =>
    if y = 0 then 0
    else if mod y p = 0 then 1 + ordPAux fuel p (div y p)
    else 0

def ordP (p y : F2Poly) : Nat :=
  ordPAux y.coeffs.length p y

private theorem div_length_lt_of_dvd {p y : F2Poly}
    (hp1 : 1 ≤ natDeg p) (hy : y ≠ 0) (hd : dvd p y) :
    div y p ≠ 0 ∧ (div y p).coeffs.length < y.coeffs.length := by
  have hp0 : p ≠ 0 := by intro hz; rw [hz] at hp1; simp at hp1
  have hmul := div_mul_cancel hp0 hd
  have hq0 : div y p ≠ 0 := by intro hz; rw [hz, mul_zero] at hmul; exact hy hmul.symm
  have hdeg := natDeg_mul hp0 hq0
  rw [hmul] at hdeg
  rw [length_eq_natDeg_succ hq0, length_eq_natDeg_succ hy]
  exact ⟨hq0, by omega⟩

private theorem ordPAux_fuel_irrel : ∀ (f₁ f₂ : Nat) (p y : F2Poly),
    1 ≤ natDeg p → y.coeffs.length ≤ f₁ → y.coeffs.length ≤ f₂ →
    ordPAux f₁ p y = ordPAux f₂ p y
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, _, y, _, h1, _ => by
    have hy0 : y = 0 := (eq_zero_iff_coeffs_nil y).mpr (List.eq_nil_of_length_eq_zero (by omega))
    subst hy0; rfl
  | _ + 1, 0, _, y, _, _, h2 => by
    have hy0 : y = 0 := (eq_zero_iff_coeffs_nil y).mpr (List.eq_nil_of_length_eq_zero (by omega))
    subst hy0; rfl
  | f₁ + 1, f₂ + 1, p, y, hp1, h1, h2 => by
    have hp0 : p ≠ 0 := by intro hz; rw [hz] at hp1; simp at hp1
    simp only [ordPAux]
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      by_cases hm : mod y p = 0
      · simp only [hm, ↓reduceIte]
        have hd : dvd p y := (dvd_iff_mod_eq_zero hp0 y).mpr hm
        have hlt := (div_length_lt_of_dvd hp1 hy hd).2
        rw [ordPAux_fuel_irrel f₁ f₂ p (div y p) hp1 (by omega) (by omega)]
      · simp [hm]

theorem ordP_unfold {p y : F2Poly} (hp1 : 1 ≤ natDeg p) (hy : y ≠ 0) :
    ordP p y = (if dvd p y then 1 + ordP p (div y p) else 0) := by
  have hp0 : p ≠ 0 := by intro hz; rw [hz] at hp1; simp at hp1
  unfold ordP
  cases hlen : y.coeffs.length with
  | zero => exact absurd ((eq_zero_iff_coeffs_nil y).mpr (List.eq_nil_of_length_eq_zero hlen)) hy
  | succ fuel =>
    simp only [ordPAux, hy, ↓reduceIte]
    by_cases hd : dvd p y
    · have hm : mod y p = 0 := (dvd_iff_mod_eq_zero hp0 y).mp hd
      have hlt := (div_length_lt_of_dvd hp1 hy hd).2
      rw [hlen] at hlt
      simp only [hm, ↓reduceIte]
      rw [ite_true hd,
          ordPAux_fuel_irrel fuel (div y p).coeffs.length p (div y p) hp1 (by omega) (Nat.le_refl _)]
    · have hm : mod y p ≠ 0 := fun h => hd ((dvd_iff_mod_eq_zero hp0 y).mpr h)
      simp only [hm, ↓reduceIte]
      rw [ite_false hd]

theorem ordP_pos_iff_dvd {p y : F2Poly} (hp1 : 1 ≤ natDeg p) (hy : y ≠ 0) :
    0 < ordP p y ↔ dvd p y := by
  rw [ordP_unfold hp1 hy]
  by_cases hd : dvd p y
  · rw [ite_true hd]; simp only [hd, iff_true]; omega
  · rw [ite_false hd]; simp [hd]

theorem irreducible_ne_zero {p : F2Poly} (hp : IrreduciblePoly p) : p ≠ 0 := by
  intro hz; rw [hz] at hp; have := hp.1; simp at this

theorem irreducible_dvd_mul {p a b : F2Poly} (hp : IrreduciblePoly p)
    (hd : dvd p (a * b)) : dvd p a ∨ dvd p b := by
  rcases gcd_dvd_right a p with ⟨q, hpq⟩
  cases hp.2 (gcd a p) q hpq with
  | inl hg1 =>
    exact Or.inr (Euclid_dvd_of_coprime hg1 hd)
  | inr hq1 =>
    rw [hq1, mul_one] at hpq
    have hga := gcd_dvd_left a p
    rw [← hpq] at hga
    exact Or.inl hga

theorem irreducible_not_dvd_deriv {p : F2Poly} (hp : IrreduciblePoly p) :
    ¬ dvd p (deriv p) := by
  have hp0 := irreducible_ne_zero hp
  have hdp0 : deriv p ≠ 0 := by
    intro hdz
    rcases (deriv_eq_zero_iff_isPolySquare p).mp hdz with ⟨s, hs⟩
    rw [pow_two] at hs
    cases hp.2 s s hs with
    | inl hs1 =>
      rw [hs1, mul_one] at hs
      have h1 := hp.1; rw [hs] at h1; simp at h1
    | inr hs1 =>
      rw [hs1, mul_one] at hs
      have h1 := hp.1; rw [hs] at h1; simp at h1
  have hdeg_lt : natDeg (deriv p) < natDeg p := by
    have hlen_p := length_eq_natDeg_succ hp0
    have hlen_dp : (deriv p).coeffs.length ≤ natDeg p := by
      apply length_le_of_coeff_false
      intro n hn
      have hdiv : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
      rcases hdiv with hev | hodd
      · rw [hev, coeff_deriv_even]
        exact coeff_eq_false_of_gt_natDeg p (by omega)
      · rw [hodd, coeff_deriv_odd]
    have hlen_dp_eq := length_eq_natDeg_succ hdp0
    omega
  intro hdvd
  have hle := natDeg_le_of_dvd hdp0 hdvd
  omega

private theorem ordP_mul_aux : ∀ (bound : Nat) {p a b : F2Poly},
    IrreduciblePoly p → a ≠ 0 → b ≠ 0 → natDeg a + natDeg b ≤ bound →
    ordP p (a * b) = ordP p a + ordP p b
  | 0, p, a, b, hp, ha, hb, hbd => by
    have ha1 : a = 1 := eq_one_of_ne_zero_natDeg_zero ha (by omega)
    have hb1 : b = 1 := eq_one_of_ne_zero_natDeg_zero hb (by omega)
    subst ha1; subst hb1
    rw [mul_one]
    have hnot : ¬ dvd p 1 := by
      intro hd; have hp1 := eq_one_of_dvd_one hd
      have h := hp.1; rw [hp1] at h; simp at h
    rw [ordP_unfold hp.1 one_ne_zero, ite_false hnot]
  | bound + 1, p, a, b, hp, ha, hb, hbd => by
    have hp0 := irreducible_ne_zero hp
    by_cases hda : dvd p a
    · rcases div_length_lt_of_dvd hp.1 ha hda with ⟨ha', hlt_a⟩
      have ha_eq : p * div a p = a := div_mul_cancel hp0 hda
      have hab_eq : a * b = p * (div a p * b) := by
        conv => lhs; rw [← ha_eq]; rw [mul_assoc]
      have hdab : dvd p (a * b) := ⟨div a p * b, hab_eq⟩
      have hdiv_ab : div (a * b) p = div a p * b := by
        have h1 := div_mul_cancel hp0 hdab
        exact mul_left_cancel hp0 (h1.trans hab_eq)
      have hdeg_lt : natDeg (div a p) < natDeg a := by
        rw [length_eq_natDeg_succ ha', length_eq_natDeg_succ ha] at hlt_a; omega
      rw [ordP_unfold hp.1 (mul_ne_zero ha hb), ite_true hdab, hdiv_ab,
          ordP_unfold hp.1 ha, ite_true hda,
          ordP_mul_aux bound hp ha' hb (by omega), Nat.add_assoc]
    · by_cases hdb : dvd p b
      · rcases div_length_lt_of_dvd hp.1 hb hdb with ⟨hb', hlt_b⟩
        have hb_eq : p * div b p = b := div_mul_cancel hp0 hdb
        have hab_eq : a * b = p * (a * div b p) := by
          conv => lhs; rw [← hb_eq]; rw [← mul_assoc a p, mul_comm a p, mul_assoc]
        have hdab : dvd p (a * b) := ⟨a * div b p, hab_eq⟩
        have hdiv_ab : div (a * b) p = a * div b p := by
          have h1 := div_mul_cancel hp0 hdab
          exact mul_left_cancel hp0 (h1.trans hab_eq)
        have hdeg_lt : natDeg (div b p) < natDeg b := by
          rw [length_eq_natDeg_succ hb', length_eq_natDeg_succ hb] at hlt_b; omega
        rw [ordP_unfold hp.1 (mul_ne_zero ha hb), ite_true hdab, hdiv_ab,
            ordP_unfold hp.1 hb, ite_true hdb,
            ordP_mul_aux bound hp ha hb' (by omega)]
        omega
      · have hnot_ab : ¬ dvd p (a * b) := by
          intro hd; cases irreducible_dvd_mul hp hd with
          | inl h1 => exact hda h1
          | inr h2 => exact hdb h2
        rw [ordP_unfold hp.1 (mul_ne_zero ha hb), ite_false hnot_ab,
            ordP_unfold hp.1 ha, ite_false hda,
            ordP_unfold hp.1 hb, ite_false hdb]

theorem ordP_mul {p a b : F2Poly} (hp : IrreduciblePoly p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ordP p (a * b) = ordP p a + ordP p b :=
  ordP_mul_aux (natDeg a + natDeg b) hp ha hb (Nat.le_refl _)

theorem ordP_pow {p a : F2Poly} (hp : IrreduciblePoly p) (ha : a ≠ 0) :
    ∀ n : Nat, ordP p (pow a n) = n * ordP p a
  | 0 => by
    have hnot : ¬ dvd p 1 := by
      intro hd; have hp1 := eq_one_of_dvd_one hd; have h := hp.1; rw [hp1] at h; simp at h
    simp only [pow_zero, Nat.zero_mul]; rw [ordP_unfold hp.1 one_ne_zero, ite_false hnot]
  | n + 1 => by
    rw [pow_succ, ordP_mul hp ha (pow_ne_zero ha n), ordP_pow hp ha n, Nat.succ_mul, Nat.add_comm]

private theorem exists_irreducible_dvd_aux : ∀ (bound : Nat) {f : F2Poly},
    f ≠ 0 → 1 ≤ natDeg f → natDeg f ≤ bound → ∃ p : F2Poly, IrreduciblePoly p ∧ dvd p f
  | 0, _, _, hf1, hbd => by omega
  | bound + 1, f, hf0, hf1, hbd => by
    by_cases hirr : IrreduciblePoly f
    · exact ⟨f, hirr, dvd_refl f⟩
    · have hred : ∃ a b : F2Poly, f = a * b ∧ a ≠ 1 ∧ b ≠ 1 := by
        apply Classical.byContradiction
        intro hno
        apply hirr
        refine ⟨hf1, fun a b hfab => ?_⟩
        apply Classical.byContradiction
        intro hnot
        have ha1 : a ≠ 1 := fun h => hnot (Or.inl h)
        have hb1 : b ≠ 1 := fun h => hnot (Or.inr h)
        exact hno ⟨a, b, hfab, ha1, hb1⟩
      rcases hred with ⟨a, b, hfab, ha1, hb1⟩
      have ha0 : a ≠ 0 := by intro hz; rw [hz, zero_mul] at hfab; exact hf0 hfab
      have hb0 : b ≠ 0 := by intro hz; rw [hz, mul_zero] at hfab; exact hf0 hfab
      have hdeg := natDeg_mul ha0 hb0
      rw [← hfab] at hdeg
      have hda_pos : 1 ≤ natDeg a := by
        by_cases h0 : natDeg a = 0
        · exact absurd (eq_one_of_ne_zero_natDeg_zero ha0 h0) ha1
        · omega
      have hdb_pos : 1 ≤ natDeg b := by
        by_cases h0 : natDeg b = 0
        · exact absurd (eq_one_of_ne_zero_natDeg_zero hb0 h0) hb1
        · omega
      rcases exists_irreducible_dvd_aux bound ha0 hda_pos (by omega) with ⟨p, hp, hpa⟩
      exact ⟨p, hp, dvd_trans hpa ⟨b, hfab⟩⟩

theorem exists_irreducible_dvd {f : F2Poly} (hf0 : f ≠ 0) (hf1 : 1 ≤ natDeg f) :
    ∃ p : F2Poly, IrreduciblePoly p ∧ dvd p f :=
  exists_irreducible_dvd_aux (natDeg f) hf0 hf1 (Nat.le_refl _)

private theorem dvd_of_ordP_le_aux : ∀ (bound : Nat) {a b : F2Poly},
    a ≠ 0 → b ≠ 0 → natDeg a ≤ bound →
    (∀ p, IrreduciblePoly p → ordP p a ≤ ordP p b) → dvd a b
  | 0, a, b, ha, _, hbd, _ => by
    rw [eq_one_of_ne_zero_natDeg_zero ha (by omega)]
    exact one_dvd b
  | bound + 1, a, b, ha, hb, hbd, hall => by
    by_cases ha_deg : natDeg a = 0
    · rw [eq_one_of_ne_zero_natDeg_zero ha ha_deg]; exact one_dvd b
    · rcases exists_irreducible_dvd ha (by omega) with ⟨p, hp, hpa⟩
      have hp0 := irreducible_ne_zero hp
      have hpos_a : 0 < ordP p a := (ordP_pos_iff_dvd hp.1 ha).mpr hpa
      have hpos_b : 0 < ordP p b := Nat.lt_of_lt_of_le hpos_a (hall p hp)
      have hpb : dvd p b := (ordP_pos_iff_dvd hp.1 hb).mp hpos_b
      rcases div_length_lt_of_dvd hp.1 ha hpa with ⟨ha', hlt_a⟩
      rcases div_length_lt_of_dvd hp.1 hb hpb with ⟨hb', _⟩
      have ha_eq : p * div a p = a := div_mul_cancel hp0 hpa
      have hb_eq : p * div b p = b := div_mul_cancel hp0 hpb
      have hdeg_a' : natDeg (div a p) < natDeg a := by
        rw [length_eq_natDeg_succ ha', length_eq_natDeg_succ ha] at hlt_a; omega
      have hall' : ∀ q, IrreduciblePoly q → ordP q (div a p) ≤ ordP q (div b p) := by
        intro q hq
        have h1 := hall q hq
        rw [← ha_eq, ← hb_eq, ordP_mul hq hp0 ha', ordP_mul hq hp0 hb'] at h1
        omega
      rcases dvd_of_ordP_le_aux bound ha' hb' (by omega) hall' with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hb_eq, hc, ← mul_assoc, ha_eq]

theorem dvd_iff_ordP_le {a b : F2Poly} (ha : a ≠ 0) (hb : b ≠ 0) :
    dvd a b ↔ ∀ p : F2Poly, IrreduciblePoly p → ordP p a ≤ ordP p b := by
  constructor
  · rintro ⟨q, rfl⟩ p hp
    have hq : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hb; exact hb rfl
    rw [ordP_mul hp ha hq]; omega
  · exact dvd_of_ordP_le_aux (natDeg a) ha hb (Nat.le_refl _)

theorem eq_of_ordP_eq {a b : F2Poly} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : F2Poly, IrreduciblePoly p → ordP p a = ordP p b) : a = b := by
  have h1 : dvd a b := (dvd_iff_ordP_le ha hb).mpr (fun p hp => by rw [h p hp]; exact Nat.le_refl _)
  have h2 : dvd b a := (dvd_iff_ordP_le hb ha).mpr (fun p hp => by rw [h p hp]; exact Nat.le_refl _)
  rcases h1 with ⟨q₁, hq1⟩
  rcases h2 with ⟨q₂, hq2⟩
  have hmul : a * 1 = a * (q₁ * q₂) := by rw [mul_one, ← mul_assoc, ← hq1, hq2]
  have hq1_one : q₁ = 1 := eq_one_of_dvd_one ⟨q₂, (mul_left_cancel ha hmul)⟩
  rw [hq1_one, mul_one] at hq1
  exact hq1.symm

theorem ordP_gcd {p a b : F2Poly} (hp : IrreduciblePoly p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ordP p (gcd a b) = Nat.min (ordP p a) (ordP p b) := by
  have hg0 : gcd a b ≠ 0 := gcd_ne_zero (Or.inl ha)
  have hle_a : ordP p (gcd a b) ≤ ordP p a := (dvd_iff_ordP_le hg0 ha).mp (gcd_dvd_left a b) p hp
  have hle_b : ordP p (gcd a b) ≤ ordP p b := (dvd_iff_ordP_le hg0 hb).mp (gcd_dvd_right a b) p hp
  -- Conversely `p ^ min(ordP p a, ordP p b)` divides both `a` and `b`, hence `gcd a b`!
  let m := Nat.min (ordP p a) (ordP p b)
  have hp0 := irreducible_ne_zero hp
  have hpm0 : pow p m ≠ 0 := pow_ne_zero hp0 m
  have hop : ordP p p = 1 := by
    rw [ordP_unfold hp.1 hp0, ite_true (dvd_refl p)]
    have hdiv1 : div p p = 1 := by
      have h1 := div_mul_cancel hp0 (dvd_refl p)
      exact mul_left_cancel hp0 (h1.trans (mul_one p).symm)
    rw [hdiv1, ordP_unfold hp.1 one_ne_zero]
    have hnot : ¬ dvd p 1 := by
      intro hd; have hp1 := eq_one_of_dvd_one hd; have h := hp.1; rw [hp1] at h; simp at h
    rw [ite_false hnot]
  have hpm_dvd : ∀ {z : F2Poly}, z ≠ 0 → m ≤ ordP p z → dvd (pow p m) z := by
    intro z hz hm
    apply (dvd_iff_ordP_le hpm0 hz).mpr
    intro q hq
    rw [ordP_pow hq hp0 m]
    by_cases hqp : q = p
    · subst hqp; rw [hop, Nat.mul_one]; exact hm
    · have hnot : ¬ dvd q p := by
        intro hd; rcases hd with ⟨c, hc⟩
        cases hp.2 q c hc with
        | inl hq1 => have h := hq.1; rw [hq1] at h; simp at h
        | inr hc1 => rw [hc1, mul_one] at hc; exact hqp hc.symm
      rw [ordP_unfold hq.1 hp0, ite_false hnot, Nat.mul_zero]; exact Nat.zero_le _
  have hd_g : dvd (pow p m) (gcd a b) :=
    dvd_gcd (hpm_dvd ha (Nat.min_le_left _ _)) (hpm_dvd hb (Nat.min_le_right _ _))
  have hge : m ≤ ordP p (gcd a b) := by
    have h := (dvd_iff_ordP_le hpm0 hg0).mp hd_g p hp
    rw [ordP_pow hp hp0 m, hop, Nat.mul_one] at h
    exact h
  have hle : ordP p (gcd a b) ≤ m := Nat.le_min.mpr ⟨hle_a, hle_b⟩
  omega

/-! ## 2. Constructive Squarefree-Odd Core & Square-Root Extraction -/

def sqRootPart (y : F2Poly) : F2Poly := evenPart (gcd y (deriv y))
def sqfreeCore (y : F2Poly) : F2Poly := div y (gcd y (deriv y))

private theorem deriv_pow_even {p : F2Poly} : ∀ k : Nat, deriv (pow p (2 * k)) = 0
  | 0 => rfl
  | k + 1 => by
    have h : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h, pow_add, deriv_mul, deriv_pow_even k, deriv_sq, zero_mul, mul_zero, add_zero]

private theorem deriv_pow_odd {p : F2Poly} : ∀ k : Nat,
    deriv (pow p (2 * k + 1)) = pow p (2 * k) * deriv p
  | 0 => by simp [pow_one, pow_zero]
  | k + 1 => by
    have h : 2 * (k + 1) + 1 = 1 + 2 * (k + 1) := by omega
    rw [h, pow_add, pow_one, deriv_mul,
        deriv_pow_even (k + 1), mul_zero, add_zero, mul_comm (deriv p)]

private theorem extract_max_power : ∀ (e : Nat) {p y : F2Poly},
    IrreduciblePoly p → y ≠ 0 → ordP p y = e →
    ∃ h : F2Poly, h ≠ 0 ∧ y = pow p e * h ∧ ¬ dvd p h
  | 0, p, y, hp, hy, he => by
    refine ⟨y, hy, (one_mul y).symm, ?_⟩
    intro hd
    have hpos := (ordP_pos_iff_dvd hp.1 hy).mpr hd
    omega
  | e + 1, p, y, hp, hy, he => by
    have hp0 := irreducible_ne_zero hp
    have hd : dvd p y := (ordP_pos_iff_dvd hp.1 hy).mp (by omega)
    rcases div_length_lt_of_dvd hp.1 hy hd with ⟨hy', _⟩
    have h1 := ordP_unfold hp.1 hy
    rw [ite_true hd] at h1
    rcases extract_max_power e hp hy' (by omega) with ⟨h, hh0, hy'_eq, hnot⟩
    refine ⟨h, hh0, ?_, hnot⟩
    calc y = p * div y p := (div_mul_cancel hp0 hd).symm
      _ = p * (pow p e * h) := by rw [hy'_eq]
      _ = pow p (e + 1) * h := (mul_assoc _ _ _).symm

private theorem isPolySquare_of_all_ordP_even : ∀ (bound : Nat) {g : F2Poly},
    g ≠ 0 → natDeg g ≤ bound →
    (∀ p, IrreduciblePoly p → ordP p g % 2 = 0) → IsPolySquare g
  | 0, g, hg, hbd, _ => by
    rw [eq_one_of_ne_zero_natDeg_zero hg (by omega)]
    exact ⟨1, rfl⟩
  | bound + 1, g, hg, hbd, hev => by
    by_cases hg_deg : natDeg g = 0
    · rw [eq_one_of_ne_zero_natDeg_zero hg hg_deg]; exact ⟨1, rfl⟩
    · rcases exists_irreducible_dvd hg (by omega) with ⟨p, hp, hpg⟩
      have hp0 := irreducible_ne_zero hp
      have hpos : 0 < ordP p g := (ordP_pos_iff_dvd hp.1 hg).mpr hpg
      have hmod := hev p hp
      have hge2 : 2 ≤ ordP p g := by omega
      rcases extract_max_power (ordP p g) hp hg rfl with ⟨h, hh0, hg_eq, _⟩
      have hexp : ordP p g = 2 + (ordP p g - 2) := by omega
      let g' := pow p (ordP p g - 2) * h
      have hg'0 : g' ≠ 0 := mul_ne_zero (pow_ne_zero hp0 _) hh0
      have hg_fac : g = pow p 2 * g' := by
        dsimp [g']; rw [← mul_assoc, ← pow_add, ← hexp, ← hg_eq]
      have hdeg_g : natDeg g = 2 * natDeg p + natDeg g' := by
        rw [hg_fac, natDeg_mul (pow_ne_zero hp0 2) hg'0, natDeg_pow hp0 2]
      have hp1 := hp.1
      have hop : ordP p p = 1 := by
        rw [ordP_unfold hp.1 hp0, ite_true (dvd_refl p)]
        have hdiv1 : div p p = 1 := mul_left_cancel hp0 ((div_mul_cancel hp0 (dvd_refl p)).trans (mul_one p).symm)
        rw [hdiv1, ordP_unfold hp.1 one_ne_zero]
        have hnot : ¬ dvd p 1 := by intro hd; have h1 := eq_one_of_dvd_one hd; rw [h1] at hp1; simp at hp1
        rw [ite_false hnot]
      have hev' : ∀ q, IrreduciblePoly q → ordP q g' % 2 = 0 := by
        intro q hq
        have h1 := hev q hq
        rw [hg_fac, ordP_mul hq (pow_ne_zero hp0 2) hg'0, ordP_pow hq hp0 2] at h1
        omega
      rcases isPolySquare_of_all_ordP_even bound hg'0 (by omega) hev' with ⟨s', hs'⟩
      exact ⟨p * s', by rw [hg_fac, hs', mul_pow]⟩

private theorem nat_min_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a :=
  Nat.le_antisymm (Nat.min_le_left a b) (Nat.le_min.mpr ⟨Nat.le_refl a, h⟩)

private theorem nat_min_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b :=
  Nat.le_antisymm (Nat.min_le_right a b) (Nat.le_min.mpr ⟨h, Nat.le_refl b⟩)

private theorem nat_min_choice (a b : Nat) : Nat.min a b = a ∨ Nat.min a b = b := by
  by_cases h : a ≤ b
  · exact Or.inl (nat_min_eq_left h)
  · exact Or.inr (nat_min_eq_right (by omega))

/-- Characteristic-2 valuation identity: for every `y ≠ 0` and irreducible `p`,
`ordP p (gcd y (deriv y)) = 2 * (ordP p y / 2)`. -/
theorem ordP_gcd_deriv {p y : F2Poly} (hp : IrreduciblePoly p) (hy : y ≠ 0) :
    ordP p (gcd y (deriv y)) = 2 * (ordP p y / 2) := by
  by_cases hdy : deriv y = 0
  · have hg : gcd y (deriv y) = y := by
      rw [hdy]; unfold gcd extGcd; simp [extGcdAux]
    rw [hg]
    rcases (deriv_eq_zero_iff_isPolySquare y).mp hdy with ⟨s, rfl⟩
    have hs0 : s ≠ 0 := by intro hz; rw [hz, pow_two, zero_mul] at hy; exact hy rfl
    rw [ordP_pow hp hs0 2]
    omega
  · rw [ordP_gcd hp hy hdy]
    have hp0 := irreducible_ne_zero hp
    have hop : ordP p p = 1 := by
      rw [ordP_unfold hp.1 hp0, ite_true (dvd_refl p)]
      have hdiv1 : div p p = 1 := mul_left_cancel hp0 ((div_mul_cancel hp0 (dvd_refl p)).trans (mul_one p).symm)
      rw [hdiv1, ordP_unfold hp.1 one_ne_zero]
      have hnot : ¬ dvd p 1 := by intro hd; have h1 := eq_one_of_dvd_one hd; have := hp.1; rw [h1] at this; simp at this
      rw [ite_false hnot]
    let m := ordP p y / 2
    have hdiv2 : ordP p y = 2 * m ∨ ordP p y = 2 * m + 1 := by dsimp [m]; omega
    rcases hdiv2 with hev | hodd
    · rcases extract_max_power (2 * m) hp hy hev with ⟨h, hh0, hy_eq, _⟩
      have hdy_eq : deriv y = pow p (2 * m) * deriv h := by
        rw [hy_eq, deriv_mul, deriv_pow_even m, zero_mul, zero_add]
      have hdh0 : deriv h ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hdy_eq; exact hdy hdy_eq
      have hge : 2 * m ≤ ordP p (deriv y) := by
        rw [hdy_eq, ordP_mul hp (pow_ne_zero hp0 _) hdh0, ordP_pow hp hp0, hop, Nat.mul_one]
        omega
      change Nat.min (ordP p y) (ordP p (deriv y)) = 2 * m
      rw [hev]
      exact nat_min_eq_left hge
    · rcases extract_max_power (2 * m + 1) hp hy hodd with ⟨h, hh0, hy_eq, hnot_ph⟩
      have hdy_eq : deriv y = pow p (2 * m) * (deriv p * h + p * deriv h) := by
        rw [hy_eq, deriv_mul, deriv_pow_odd m,
            mul_assoc (pow p (2 * m)) (deriv p) h]
        have h2 : pow p (2 * m + 1) * deriv h = pow p (2 * m) * (p * deriv h) := by
          rw [pow_add, pow_one, mul_assoc]
        rw [h2, ← left_distrib]
      let rem := deriv p * h + p * deriv h
      have hdy_rem : deriv y = pow p (2 * m) * rem := hdy_eq
      have hrem0 : rem ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hdy_rem; exact hdy hdy_rem
      have hnot_rem : ¬ dvd p rem := by
        intro hd_rem
        have hd_dph : dvd p (deriv p * h) := by
          have : deriv p * h = rem + p * deriv h := by
            dsimp [rem]; rw [add_cancel_right]
          rw [this]
          exact dvd_add hd_rem ⟨deriv h, rfl⟩
        cases irreducible_dvd_mul hp hd_dph with
        | inl h1 => exact irreducible_not_dvd_deriv hp h1
        | inr h2 => exact hnot_ph h2
      have hord_rem : ordP p rem = 0 := by
        rw [ordP_unfold hp.1 hrem0, ite_false hnot_rem]
      have hord_dy : ordP p (deriv y) = 2 * m := by
        rw [hdy_rem, ordP_mul hp (pow_ne_zero hp0 _) hrem0, ordP_pow hp hp0, hop, hord_rem]
        omega
      change Nat.min (ordP p y) (ordP p (deriv y)) = 2 * m
      rw [hodd, hord_dy]
      exact nat_min_eq_right (by omega)

/-- **Constructive Squarefree-Square Decomposition Theorem over `𝔽₂[T]`:** -/
theorem sqfree_sq_decomp {y : F2Poly} (hy : y ≠ 0) :
    gcd y (deriv y) = pow (sqRootPart y) 2 ∧
    y = sqfreeCore y * pow (sqRootPart y) 2 ∧
    coprime (sqfreeCore y) (deriv (sqfreeCore y)) := by
  let G := gcd y (deriv y)
  have hG0 : G ≠ 0 := gcd_ne_zero (Or.inl hy)
  have hG_sq : IsPolySquare G :=
    isPolySquare_of_all_ordP_even (natDeg G) hG0 (Nat.le_refl _) (fun p hp => by
      dsimp [G]; rw [ordP_gcd_deriv hp hy]; omega)
  rcases hG_sq with ⟨s, hs⟩
  have hev_s : sqRootPart y = s := by
    unfold sqRootPart
    change evenPart G = s
    have hc : G = pow s 2 + X * pow 0 2 := by
      have h0 : pow (0 : F2Poly) 2 = 0 := by rw [pow_two, zero_mul]
      rw [h0, mul_zero, add_zero]; exact hs
    exact (cartier_unique ((cartier_decomp G).symm.trans hc)).1
  have hpart1 : G = pow (sqRootPart y) 2 := by rw [hev_s, hs]
  have hdiv_G : G * sqfreeCore y = y := div_mul_cancel hG0 (gcd_dvd_left y (deriv y))
  have hpart2 : y = sqfreeCore y * pow (sqRootPart y) 2 := by
    rw [← hpart1, mul_comm]; exact hdiv_G.symm
  have hF0 : sqfreeCore y ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hpart2; exact hy hpart2
  have hordF : ∀ p, IrreduciblePoly p → ordP p (sqfreeCore y) = ordP p y % 2 := by
    intro p hp
    have hm := ordP_mul hp hF0 hG0
    rw [← hpart1] at hpart2
    rw [← hpart2] at hm
    have hG_ord : ordP p G = 2 * (ordP p y / 2) := ordP_gcd_deriv hp hy
    omega
  have hpart3 : coprime (sqfreeCore y) (deriv (sqfreeCore y)) := by
    unfold coprime
    apply eq_of_ordP_eq (gcd_ne_zero (Or.inl hF0)) one_ne_zero
    intro p hp
    rw [ordP_gcd_deriv hp hF0, hordF p hp]
    have hnot : ¬ dvd p 1 := by
      intro hd; have h1 := eq_one_of_dvd_one hd; have := hp.1; rw [h1] at this; simp at this
    rw [ordP_unfold hp.1 one_ne_zero, ite_false hnot]
    omega
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ## 3. Six-Pair UFD Factorization and Elimination of `s₄` -/

/-- The 10-component monic UFD parameter tuple `(g, g₁₂, g₁₃, g₁₄, g₂₃, g₂₄, g₃₄, s₁, s₂, s₃)`. -/
structure ZeroDetParam where
  g   : F2Poly
  g12 : F2Poly
  g13 : F2Poly
  g14 : F2Poly
  g23 : F2Poly
  g24 : F2Poly
  g34 : F2Poly
  s1  : F2Poly
  s2  : F2Poly
  s3  : F2Poly
  deriving DecidableEq

def encodeZeroDet (u d h : F2Poly) : ZeroDetParam :=
  let w := u + d + h
  let g := gcd (gcd u d) (gcd h w)
  let u' := div u g
  let d' := div d g
  let h' := div h g
  let w' := div w g
  let F1 := sqfreeCore u'
  let F2 := sqfreeCore d'
  let F3 := sqfreeCore h'
  let F4 := sqfreeCore w'
  { g   := g
    g12 := gcd F1 F2
    g13 := gcd F1 F3
    g14 := gcd F1 F4
    g23 := gcd F2 F3
    g24 := gcd F2 F4
    g34 := gcd F3 F4
    s1  := sqRootPart u'
    s2  := sqRootPart d'
    s3  := sqRootPart h' }

private theorem bit4_pair_decomp (e₁ e₂ e₃ e₄ : Nat)
    (hb1 : e₁ ≤ 1) (hb2 : e₂ ≤ 1) (hb3 : e₃ ≤ 1) (hb4 : e₄ ≤ 1)
    (hev : (e₁ + e₂ + e₃ + e₄) % 2 = 0)
    (hnot4 : ¬ (e₁ = 1 ∧ e₂ = 1 ∧ e₃ = 1 ∧ e₄ = 1)) :
    e₁ = Nat.min e₁ e₂ + Nat.min e₁ e₃ + Nat.min e₁ e₄ ∧
    e₂ = Nat.min e₁ e₂ + Nat.min e₂ e₃ + Nat.min e₂ e₄ ∧
    e₃ = Nat.min e₁ e₃ + Nat.min e₂ e₃ + Nat.min e₃ e₄ ∧
    e₄ = Nat.min e₁ e₄ + Nat.min e₂ e₄ + Nat.min e₃ e₄ := by
  have c1 : e₁ = 0 ∨ e₁ = 1 := by omega
  have c2 : e₂ = 0 ∨ e₂ = 1 := by omega
  have c3 : e₃ = 0 ∨ e₃ = 1 := by omega
  have c4 : e₄ = 0 ∨ e₄ = 1 := by omega
  rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;>
    rcases c3 with rfl | rfl <;> rcases c4 with rfl | rfl <;>
    first | decide | omega

/-- **Theorem 1.3(ii-a) (Existence, Reconstruction & Degree Bound of 6-Pair Factorization):** -/
theorem encodeZeroDet_reconstruct_and_deg {m' : Nat} {u d h : F2Poly}
    (hm' : 1 ≤ m')
    (hu : u ≠ 0 ∧ degLt m' u) (hd : d ≠ 0 ∧ degLt m' d) (hh : h ≠ 0 ∧ degLt m' h)
    (hw : u + d + h ≠ 0) (hdet : cartierDet3 u d h = 0) :
    let p := encodeZeroDet u d h
    p.g ≠ 0 ∧ p.g12 ≠ 0 ∧ p.g13 ≠ 0 ∧ p.g14 ≠ 0 ∧
    p.g23 ≠ 0 ∧ p.g24 ≠ 0 ∧ p.g34 ≠ 0 ∧
    p.s1 ≠ 0 ∧ p.s2 ≠ 0 ∧ p.s3 ≠ 0 ∧
    natDeg p.g ≤ m' - 1 ∧
    u = p.g * (p.g12 * p.g13 * p.g14 * pow p.s1 2) ∧
    d = p.g * (p.g12 * p.g23 * p.g24 * pow p.s2 2) ∧
    h = p.g * (p.g13 * p.g23 * p.g34 * pow p.s3 2) ∧
    natDeg p.g12 + natDeg p.g13 + natDeg p.g14 +
      natDeg p.g23 + natDeg p.g24 + natDeg p.g34 +
      natDeg p.s1 + natDeg p.s2 + natDeg p.s3 ≤ 2 * (m' - 1 - natDeg p.g) := by
  dsimp only
  let w := u + d + h
  have hw_nz : w ≠ 0 := hw
  have hw_deg : degLt m' w := degLt_add (degLt_add hu.2 hd.2) hh.2
  let g := gcd (gcd u d) (gcd h w)
  have hg_ud : gcd u d ≠ 0 := gcd_ne_zero (Or.inl hu.1)
  have hg_hw : gcd h w ≠ 0 := gcd_ne_zero (Or.inl hh.1)
  have hg0 : g ≠ 0 := gcd_ne_zero (Or.inl hg_ud)
  have hgu : dvd g u := dvd_trans (gcd_dvd_left _ _) (gcd_dvd_left u d)
  have hgd : dvd g d := dvd_trans (gcd_dvd_left _ _) (gcd_dvd_right u d)
  have hgh : dvd g h := dvd_trans (gcd_dvd_right _ _) (gcd_dvd_left h w)
  have hgw : dvd g w := dvd_trans (gcd_dvd_right _ _) (gcd_dvd_right h w)
  let u' := div u g; let d' := div d g; let h' := div h g; let w' := div w g
  have hu_eq : g * u' = u := div_mul_cancel hg0 hgu
  have hd_eq : g * d' = d := div_mul_cancel hg0 hgd
  have hh_eq : g * h' = h := div_mul_cancel hg0 hgh
  have hw_eq : g * w' = w := div_mul_cancel hg0 hgw
  have hu'0 : u' ≠ 0 := fun hz => hu.1 (by rw [← hu_eq, hz, mul_zero])
  have hd'0 : d' ≠ 0 := fun hz => hd.1 (by rw [← hd_eq, hz, mul_zero])
  have hh'0 : h' ≠ 0 := fun hz => hh.1 (by rw [← hh_eq, hz, mul_zero])
  have hw'0 : w' ≠ 0 := fun hz => hw_nz (by rw [← hw_eq, hz, mul_zero])
  let F1 := sqfreeCore u'; let s1 := sqRootPart u'
  let F2 := sqfreeCore d'; let s2 := sqRootPart d'
  let F3 := sqfreeCore h'; let s3 := sqRootPart h'
  let F4 := sqfreeCore w'; let s4 := sqRootPart w'
  have dec1 := sqfree_sq_decomp hu'0
  have dec2 := sqfree_sq_decomp hd'0
  have dec3 := sqfree_sq_decomp hh'0
  have dec4 := sqfree_sq_decomp hw'0
  have hF1 : F1 ≠ 0 := fun hz => hu'0 (by rw [dec1.2.1]; dsimp [F1] at hz; rw [hz, zero_mul])
  have hF2 : F2 ≠ 0 := fun hz => hd'0 (by rw [dec2.2.1]; dsimp [F2] at hz; rw [hz, zero_mul])
  have hF3 : F3 ≠ 0 := fun hz => hh'0 (by rw [dec3.2.1]; dsimp [F3] at hz; rw [hz, zero_mul])
  have hF4 : F4 ≠ 0 := fun hz => hw'0 (by rw [dec4.2.1]; dsimp [F4] at hz; rw [hz, zero_mul])
  have hs1 : s1 ≠ 0 := fun hz => hu'0 (by rw [dec1.2.1]; dsimp [s1] at hz; rw [hz, pow_two, mul_zero, mul_zero])
  have hs2 : s2 ≠ 0 := fun hz => hd'0 (by rw [dec2.2.1]; dsimp [s2] at hz; rw [hz, pow_two, mul_zero, mul_zero])
  have hs3 : s3 ≠ 0 := fun hz => hh'0 (by rw [dec3.2.1]; dsimp [s3] at hz; rw [hz, pow_two, mul_zero, mul_zero])
  have hs4 : s4 ≠ 0 := fun hz => hw'0 (by rw [dec4.2.1]; dsimp [s4] at hz; rw [hz, pow_two, mul_zero, mul_zero])
  let g12 := gcd F1 F2; let g13 := gcd F1 F3; let g14 := gcd F1 F4
  let g23 := gcd F2 F3; let g24 := gcd F2 F4; let g34 := gcd F3 F4
  have hg12 : g12 ≠ 0 := gcd_ne_zero (Or.inl hF1)
  have hg13 : g13 ≠ 0 := gcd_ne_zero (Or.inl hF1)
  have hg14 : g14 ≠ 0 := gcd_ne_zero (Or.inl hF1)
  have hg23 : g23 ≠ 0 := gcd_ne_zero (Or.inl hF2)
  have hg24 : g24 ≠ 0 := gcd_ne_zero (Or.inl hF2)
  have hg34 : g34 ≠ 0 := gcd_ne_zero (Or.inl hF3)
  rcases (cartierDet3_eq_zero_iff_isPolySquare u d h).mp hdet with ⟨S, hS⟩
  have hS0 : S ≠ 0 := by
    intro hz; rw [hz, pow_two, zero_mul] at hS
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu.1 hd.1) hh.1) hw hS
  -- Verify `F_i = ∏_{j ≠ i} g_{ij}` via `eq_of_ordP_eq`!
  have hF_prod :
      F1 = g12 * g13 * g14 ∧
      F2 = g12 * g23 * g24 ∧
      F3 = g13 * g23 * g34 ∧
      F4 = g14 * g24 * g34 := by
    have hord_core : ∀ {z : F2Poly} (hz : z ≠ 0) (q : F2Poly), IrreduciblePoly q →
        ordP q (sqfreeCore z) = ordP q z % 2 := by
      intro z hz q hq
      have hdz := (sqfree_sq_decomp hz).2.1
      have h1 := (sqfree_sq_decomp hz).1
      have hGz : gcd z (deriv z) ≠ 0 := gcd_ne_zero (Or.inl hz)
      have hFz : sqfreeCore z ≠ 0 := fun h0 => hz (by rw [hdz, h0, zero_mul])
      have hm := ordP_mul hq hFz hGz
      rw [← h1] at hdz; rw [← hdz, ordP_gcd_deriv hq hz] at hm
      omega
    have hkey : ∀ q : F2Poly, IrreduciblePoly q →
        ordP q F1 = ordP q (g12 * g13 * g14) ∧
        ordP q F2 = ordP q (g12 * g23 * g24) ∧
        ordP q F3 = ordP q (g13 * g23 * g34) ∧
        ordP q F4 = ordP q (g14 * g24 * g34) := by
      intro q hq
      have e1_eq := hord_core hu'0 q hq
      have e2_eq := hord_core hd'0 q hq
      have e3_eq := hord_core hh'0 q hq
      have e4_eq := hord_core hw'0 q hq
      let e1 := ordP q F1; let e2 := ordP q F2; let e3 := ordP q F3; let e4 := ordP q F4
      have hb1 : e1 ≤ 1 := by dsimp [e1, F1]; rw [e1_eq]; omega
      have hb2 : e2 ≤ 1 := by dsimp [e2, F2]; rw [e2_eq]; omega
      have hb3 : e3 ≤ 1 := by dsimp [e3, F3]; rw [e3_eq]; omega
      have hb4 : e4 ≤ 1 := by dsimp [e4, F4]; rw [e4_eq]; omega
      -- Evenness of `e1 + e2 + e3 + e4` from `u * d * h * w = S^2`:
      have hprod_ord : ordP q (u * d * h * w) = 2 * ordP q S := by
        dsimp [w]; rw [hS, ordP_pow hq hS0 2]
      rw [ordP_mul hq (mul_ne_zero (mul_ne_zero hu.1 hd.1) hh.1) hw_nz,
          ordP_mul hq (mul_ne_zero hu.1 hd.1) hh.1,
          ordP_mul hq hu.1 hd.1] at hprod_ord
      rw [← hu_eq, ← hd_eq, ← hh_eq, ← hw_eq,
          ordP_mul hq hg0 hu'0, ordP_mul hq hg0 hd'0,
          ordP_mul hq hg0 hh'0, ordP_mul hq hg0 hw'0] at hprod_ord
      have hev : (e1 + e2 + e3 + e4) % 2 = 0 := by
        dsimp [e1, e2, e3, e4, F1, F2, F3, F4]
        rw [e1_eq, e2_eq, e3_eq, e4_eq]; omega
      -- Cannot all be `1` because `ordP q g = min(ordP q u, ordP q d, ordP q h, ordP q w)`:
      have hg_ord : ordP q g =
          Nat.min (Nat.min (ordP q u) (ordP q d)) (Nat.min (ordP q h) (ordP q w)) := by
        dsimp [g]; rw [ordP_gcd hq hg_ud hg_hw, ordP_gcd hq hu.1 hd.1, ordP_gcd hq hh.1 hw_nz]
      have hg_hit : ordP q g = ordP q u ∨ ordP q g = ordP q d ∨ ordP q g = ordP q h ∨ ordP q g = ordP q w := by
        rw [hg_ord]
        rcases nat_min_choice (Nat.min (ordP q u) (ordP q d)) (Nat.min (ordP q h) (ordP q w)) with hL | hR
        · rw [hL]
          rcases nat_min_choice (ordP q u) (ordP q d) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · rw [hR]
          rcases nat_min_choice (ordP q h) (ordP q w) with h3 | h4
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
      have hu_ord : ordP q u = ordP q g + ordP q u' := by rw [← hu_eq, ordP_mul hq hg0 hu'0]
      have hd_ord : ordP q d = ordP q g + ordP q d' := by rw [← hd_eq, ordP_mul hq hg0 hd'0]
      have hh_ord : ordP q h = ordP q g + ordP q h' := by rw [← hh_eq, ordP_mul hq hg0 hh'0]
      have hw_ord : ordP q w = ordP q g + ordP q w' := by rw [← hw_eq, ordP_mul hq hg0 hw'0]
      have hnot4 : ¬ (e1 = 1 ∧ e2 = 1 ∧ e3 = 1 ∧ e4 = 1) := by
        dsimp [e1, e2, e3, e4, F1, F2, F3, F4]
        rw [e1_eq, e2_eq, e3_eq, e4_eq]
        rcases hg_hit with h1 | h2 | h3 | h4 <;> omega
      have hbp := bit4_pair_decomp e1 e2 e3 e4 hb1 hb2 hb3 hb4 hev hnot4
      rw [ordP_mul hq (mul_ne_zero hg12 hg13) hg14, ordP_mul hq hg12 hg13,
          ordP_mul hq (mul_ne_zero hg12 hg23) hg24, ordP_mul hq hg12 hg23,
          ordP_mul hq (mul_ne_zero hg13 hg23) hg34, ordP_mul hq hg13 hg23,
          ordP_mul hq (mul_ne_zero hg14 hg24) hg34, ordP_mul hq hg14 hg24]
      dsimp [g12, g13, g14, g23, g24, g34]
      rw [ordP_gcd hq hF1 hF2, ordP_gcd hq hF1 hF3, ordP_gcd hq hF1 hF4,
          ordP_gcd hq hF2 hF3, ordP_gcd hq hF2 hF4, ordP_gcd hq hF3 hF4]
      exact hbp
    exact ⟨eq_of_ordP_eq hF1 (mul_ne_zero (mul_ne_zero hg12 hg13) hg14) (fun q hq => (hkey q hq).1),
           eq_of_ordP_eq hF2 (mul_ne_zero (mul_ne_zero hg12 hg23) hg24) (fun q hq => (hkey q hq).2.1),
           eq_of_ordP_eq hF3 (mul_ne_zero (mul_ne_zero hg13 hg23) hg34) (fun q hq => (hkey q hq).2.2.1),
           eq_of_ordP_eq hF4 (mul_ne_zero (mul_ne_zero hg14 hg24) hg34) (fun q hq => (hkey q hq).2.2.2)⟩
  have hrec_u : u = g * (g12 * g13 * g14 * pow s1 2) := by
    rw [← hu_eq, dec1.2.1]; change g * (F1 * pow s1 2) = _; rw [hF_prod.1]
  have hrec_d : d = g * (g12 * g23 * g24 * pow s2 2) := by
    rw [← hd_eq, dec2.2.1]; change g * (F2 * pow s2 2) = _; rw [hF_prod.2.1]
  have hrec_h : h = g * (g13 * g23 * g34 * pow s3 2) := by
    rw [← hh_eq, dec3.2.1]; change g * (F3 * pow s3 2) = _; rw [hF_prod.2.2.1]
  have hrec_w : w = g * (g14 * g24 * g34 * pow s4 2) := by
    rw [← hw_eq, dec4.2.1]; change g * (F4 * pow s4 2) = _; rw [hF_prod.2.2.2]
  have hdeg_le : ∀ {z : F2Poly}, z ≠ 0 → degLt m' z → natDeg z ≤ m' - 1 := by
    intro z hz hlt
    have hl := length_eq_natDeg_succ hz
    unfold degLt at hlt; omega
  have hdu := hdeg_le hu.1 hu.2
  have hdd := hdeg_le hd.1 hd.2
  have hdh := hdeg_le hh.1 hh.2
  have hdw : natDeg w ≤ m' - 1 := hdeg_le hw_nz hw_deg
  have hdg : natDeg g ≤ m' - 1 := Nat.le_trans (natDeg_le_of_dvd hu.1 hgu) hdu
  have eq_du : natDeg u = natDeg g + (natDeg g12 + natDeg g13 + natDeg g14 + 2 * natDeg s1) := by
    conv => lhs; rw [hrec_u]
    rw [natDeg_mul hg0 (mul_ne_zero (mul_ne_zero (mul_ne_zero hg12 hg13) hg14) (pow_ne_zero hs1 2)),
        natDeg_mul (mul_ne_zero (mul_ne_zero hg12 hg13) hg14) (pow_ne_zero hs1 2),
        natDeg_mul (mul_ne_zero hg12 hg13) hg14, natDeg_mul hg12 hg13, natDeg_pow hs1 2]
  have eq_dd : natDeg d = natDeg g + (natDeg g12 + natDeg g23 + natDeg g24 + 2 * natDeg s2) := by
    conv => lhs; rw [hrec_d]
    rw [natDeg_mul hg0 (mul_ne_zero (mul_ne_zero (mul_ne_zero hg12 hg23) hg24) (pow_ne_zero hs2 2)),
        natDeg_mul (mul_ne_zero (mul_ne_zero hg12 hg23) hg24) (pow_ne_zero hs2 2),
        natDeg_mul (mul_ne_zero hg12 hg23) hg24, natDeg_mul hg12 hg23, natDeg_pow hs2 2]
  have eq_dh : natDeg h = natDeg g + (natDeg g13 + natDeg g23 + natDeg g34 + 2 * natDeg s3) := by
    conv => lhs; rw [hrec_h]
    rw [natDeg_mul hg0 (mul_ne_zero (mul_ne_zero (mul_ne_zero hg13 hg23) hg34) (pow_ne_zero hs3 2)),
        natDeg_mul (mul_ne_zero (mul_ne_zero hg13 hg23) hg34) (pow_ne_zero hs3 2),
        natDeg_mul (mul_ne_zero hg13 hg23) hg34, natDeg_mul hg13 hg23, natDeg_pow hs3 2]
  have eq_dw : natDeg w = natDeg g + (natDeg g14 + natDeg g24 + natDeg g34 + 2 * natDeg s4) := by
    conv => lhs; rw [hrec_w]
    rw [natDeg_mul hg0 (mul_ne_zero (mul_ne_zero (mul_ne_zero hg14 hg24) hg34) (pow_ne_zero hs4 2)),
        natDeg_mul (mul_ne_zero (mul_ne_zero hg14 hg24) hg34) (pow_ne_zero hs4 2),
        natDeg_mul (mul_ne_zero hg14 hg24) hg34, natDeg_mul hg14 hg24, natDeg_pow hs4 2]
  have hsum4 :
      2 * (natDeg g12 + natDeg g13 + natDeg g14 + natDeg g23 + natDeg g24 + natDeg g34 +
           natDeg s1 + natDeg s2 + natDeg s3 + natDeg s4) + 4 * natDeg g =
      natDeg u + natDeg d + natDeg h + natDeg w := by
    rw [eq_du, eq_dd, eq_dh, eq_dw]
    omega
  refine ⟨hg0, hg12, hg13, hg14, hg23, hg24, hg34, hs1, hs2, hs3, hdg, hrec_u, hrec_d, hrec_h, ?_⟩
  change natDeg g12 + natDeg g13 + natDeg g14 + natDeg g23 + natDeg g24 + natDeg g34 +
    natDeg s1 + natDeg s2 + natDeg s3 ≤ 2 * (m' - 1 - natDeg g)
  omega

/-! ## 4. Constructive Enumeration of `𝒵_{D = 0}(m')` and `< C(2 m' + 6, 8) · 2^{2 m'}` Bound -/

/-- All polynomials in `𝒫_{< d}` (`2^d` elements). -/
def polySpaceList (d : Nat) : List F2Poly :=
  (f2BitSpace d).map ofList

/-- All monic (nonzero) polynomials of exact degree `k` (`2^k` elements). -/
def monicShellList (k : Nat) : List F2Poly :=
  (f2BitSpace k).map (fun l => ofList (l ++ [true]))

private theorem list_eq_of_len_and_listCoeff : ∀ {l₁ l₂ : List Bool},
    l₁.length = l₂.length → (∀ n, listCoeff l₁ n = listCoeff l₂ n) → l₁ = l₂
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: as, b :: bs, hlen, hc => by
    simp only [List.length_cons] at hlen
    have hab : a = b := hc 0
    have htl := list_eq_of_len_and_listCoeff (by omega) (fun n => hc (n + 1))
    rw [hab, htl]

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {L : List α}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => nodup_nil
  | a :: tl, hnd, hinj => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, htl⟩
    simp only [List.map_cons]
    refine nodup_cons_of_not_mem ?_
      (nodup_map_on f htl (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)))
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    have hxa := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hfx
    exact hnot (hxa ▸ hx)

private theorem trimFalse_length_le : ∀ l : List Bool, (trimFalse l).length ≤ l.length
  | [] => Nat.le_refl 0
  | b :: bs => by
    have ih := trimFalse_length_le bs
    cases h : trimFalse bs with
    | nil =>
      simp only [trimFalse, h]
      cases b <;> simp
    | cons t ts =>
      rw [h] at ih
      simp only [trimFalse, h, List.length_cons] at ih ⊢
      omega

private theorem listCoeff_zeroBitVec : ∀ (k n : Nat), listCoeff (zeroBitVec k) n = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, n + 1 => listCoeff_zeroBitVec k n

private theorem listCoeff_append_zeroBitVec : ∀ (xs : List Bool) (k n : Nat),
    listCoeff (xs ++ zeroBitVec k) n = listCoeff xs n
  | [], k, n => by simp [listCoeff, listCoeff_zeroBitVec]
  | _ :: _, _, 0 => rfl
  | _ :: tl, k, n + 1 => listCoeff_append_zeroBitVec tl k n

theorem polySpaceList_spec (d : Nat) :
    (polySpaceList d).Nodup ∧
    (polySpaceList d).length = 2 ^ d ∧
    ∀ f : F2Poly, f ∈ polySpaceList d ↔ degLt d f := by
  refine ⟨?_, ?_, ?_⟩
  · unfold polySpaceList
    refine nodup_map_on ofList (f2BitSpace_nodup d) ?_
    intro l₁ h1 l₂ h2 heq
    have hl1 : l₁.length = d := (mem_f2BitSpace_iff d l₁).mp h1
    have hl2 : l₂.length = d := (mem_f2BitSpace_iff d l₂).mp h2
    refine list_eq_of_len_and_listCoeff (hl1.trans hl2.symm) (fun n => ?_)
    have hc : coeff (ofList l₁) n = coeff (ofList l₂) n := congrArg (fun p => coeff p n) heq
    simpa only [coeff_ofList] using hc
  · unfold polySpaceList
    rw [List.length_map, f2BitSpace_length]
  · intro f
    unfold polySpaceList
    rw [List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hlen : l.length = d := (mem_f2BitSpace_iff d l).mp hl
      unfold degLt ofList
      dsimp only
      exact Nat.le_trans (trimFalse_length_le l) (by omega)
    · intro hdeg
      unfold degLt at hdeg
      let pad := f.coeffs ++ zeroBitVec (d - f.coeffs.length)
      have hpad_len : pad.length = d := by
        dsimp [pad]
        rw [List.length_append, zeroBitVec_length]
        omega
      refine ⟨pad, (mem_f2BitSpace_iff d pad).mpr hpad_len, ?_⟩
      apply ext_coeff; intro n
      rw [coeff_ofList]
      dsimp [pad]
      rw [listCoeff_append_zeroBitVec]
      rfl

private theorem trimFalse_append_true : ∀ l : List Bool, trimFalse (l ++ [true]) = l ++ [true]
  | [] => rfl
  | b :: bs => by
    have ih := trimFalse_append_true bs
    rw [List.cons_append]
    unfold trimFalse
    rw [ih]
    cases h : bs ++ [true] with
    | nil =>
      have hl := congrArg List.length h
      simp at hl
    | cons t ts => rfl

private theorem append_true_inj : ∀ {l₁ l₂ : List Bool},
    l₁ ++ [true] = l₂ ++ [true] → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: bs, h => by
    have hl := congrArg List.length h
    simp at hl
  | _ :: as, [], h => by
    have hl := congrArg List.length h
    simp at hl
  | a :: as, b :: bs, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rw [h.1, append_true_inj h.2]

private theorem split_last_true : ∀ (k : Nat) (cs : List Bool),
    cs.length = k + 1 → listCoeff cs k = true →
    ∃ l : List Bool, l.length = k ∧ cs = l ++ [true]
  | 0, [], hlen, _ => by simp at hlen
  | 0, [b], _, hc => ⟨[], rfl, by simp [listCoeff] at hc; subst hc; rfl⟩
  | 0, _ :: _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, b :: tl, hlen, hc => by
    simp only [List.length_cons] at hlen
    simp only [listCoeff] at hc
    rcases split_last_true k tl (by omega) hc with ⟨l', hl'_len, htl_eq⟩
    exact ⟨b :: l', by simp [hl'_len], by simp [htl_eq]⟩

theorem monicShellList_spec (k : Nat) :
    (monicShellList k).Nodup ∧
    (monicShellList k).length = 2 ^ k ∧
    ∀ f : F2Poly, f ∈ monicShellList k ↔ (f ≠ 0 ∧ natDeg f = k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold monicShellList
    refine nodup_map_of_inj _ ?_ (f2BitSpace_nodup k)
    intro l₁ l₂ heq
    have hc : (ofList (l₁ ++ [true])).coeffs = (ofList (l₂ ++ [true])).coeffs :=
      congrArg F2Poly.coeffs heq
    simp only [ofList, trimFalse_append_true] at hc
    exact append_true_inj hc
  · unfold monicShellList
    rw [List.length_map, f2BitSpace_length]
  · intro f
    unfold monicShellList
    rw [List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      have hl_len : l.length = k := (mem_f2BitSpace_iff k l).mp hl
      have hcs : (ofList (l ++ [true])).coeffs = l ++ [true] := trimFalse_append_true l
      have hlen : (ofList (l ++ [true])).coeffs.length = k + 1 := by
        rw [hcs, List.length_append, hl_len]; rfl
      refine ⟨?_, ?_⟩
      · intro hz
        rw [hz] at hlen; simp at hlen
      · unfold natDeg; omega
    · rintro ⟨hf0, hdeg⟩
      have hlen : f.coeffs.length = k + 1 := by
        rw [length_eq_natDeg_succ hf0, hdeg]
      have hlead : listCoeff f.coeffs k = true := by
        rw [← hdeg]; exact coeff_natDeg_eq_true hf0
      rcases split_last_true k f.coeffs hlen hlead with ⟨l, hl_len, hcs_eq⟩
      refine ⟨l, (mem_f2BitSpace_iff k l).mpr hl_len, ?_⟩
      apply F2Poly.ext
      change trimFalse (l ++ [true]) = f.coeffs
      rw [trimFalse_append_true, hcs_eq]

private theorem flatMap_const_len {α β : Type} (c : Nat) (f : α → List β) :
    ∀ (L : List α), (∀ x ∈ L, (f x).length = c) → (L.flatMap f).length = L.length * c
  | [], _ => by simp
  | a :: tl, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a List.mem_cons_self,
        flatMap_const_len c f tl (fun x hx => h x (List.mem_cons_of_mem a hx)),
        Nat.succ_mul, Nat.add_comm]

private theorem nodup_flatMap {α β : Type} {L : List α} (f : α → List β)
    (hL : L.Nodup)
    (hf : ∀ x ∈ L, (f x).Nodup)
    (hdisj : ∀ x ∈ L, ∀ y ∈ L, ∀ z : β, z ∈ f x → z ∈ f y → x = y) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => exact nodup_nil
  | cons a tl ih =>
    rcases not_mem_and_nodup_of_nodup_cons hL with ⟨hnot, htl⟩
    simp only [List.flatMap_cons]
    refine nodup_append_of_disjoint
      (hf a List.mem_cons_self)
      (ih htl
        (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy z hzx hzy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) z hzx hzy))
      ?_
    intro z hza hztl
    rcases List.mem_flatMap.mp hztl with ⟨y, hy, hzy⟩
    have hay := hdisj a List.mem_cons_self y (List.mem_cons_of_mem a hy) z hza hzy
    exact hnot (hay ▸ hy)

private theorem len_eraseOne_succ {β : Type} [DecidableEq β] {b : β} :
    ∀ {L : List β}, b ∈ L → (eraseOne b L).length + 1 = L.length
  | [], h => by cases h
  | c :: tl, h => by
    by_cases hcb : c = b
    · subst hcb; simp [eraseOne]
    · have htl : b ∈ tl := by
        cases List.mem_cons.mp h with
        | inl heq => exact absurd heq.symm hcb
        | inr hm => exact hm
      simp only [eraseOne, hcb, ↓reduceIte, List.length_cons]
      rw [len_eraseOne_succ htl]

private theorem mem_eraseOne_ne {β : Type} [DecidableEq β] {a b : β} :
    ∀ {L : List β}, a ≠ b → a ∈ L → a ∈ eraseOne b L
  | [], _, h => by cases h
  | c :: tl, hne, hmem => by
    by_cases hcb : c = b
    · subst hcb; simp only [eraseOne, ↓reduceIte]
      cases List.mem_cons.mp hmem with
      | inl hac => exact absurd hac hne
      | inr htl => exact htl
    · simp only [eraseOne, hcb, ↓reduceIte]
      cases List.mem_cons.mp hmem with
      | inl hac => subst hac; exact List.mem_cons_self
      | inr htl => exact List.mem_cons_of_mem c (mem_eraseOne_ne hne htl)

private theorem nodup_inj_length_le {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {L₁ : List α} {L₂ : List β},
      L₁.Nodup →
      (∀ x ∈ L₁, f x ∈ L₂) →
      (∀ x ∈ L₁, ∀ y ∈ L₁, f x = f y → x = y) →
      L₁.length ≤ L₂.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: tl, L₂, hnd, hmem, hinj => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, htl⟩
    have hfa : f a ∈ L₂ := hmem a List.mem_cons_self
    have hlen2 : (eraseOne (f a) L₂).length + 1 = L₂.length := len_eraseOne_succ hfa
    have hih := nodup_inj_length_le f (L₁ := tl) (L₂ := eraseOne (f a) L₂) htl
      (fun x hx => by
        have hne : f x ≠ f a := fun heq =>
          hnot (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq ▸ hx)
        exact mem_eraseOne_ne hne (hmem x (List.mem_cons_of_mem a hx)))
      (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    simp only [List.length_cons]
    omega

/-- Sum of a `List Nat`. -/
def listSum : List Nat → Nat
  | []      => 0
  | d :: ds => d + listSum ds

private theorem listSum_replicate_zero : ∀ k : Nat, listSum (List.replicate k 0) = 0
  | 0     => rfl
  | k + 1 => by simp [List.replicate, listSum, listSum_replicate_zero k]

private theorem eq_replicate_zero_of_listSum_zero : ∀ (ds : List Nat),
    listSum ds = 0 → ds = List.replicate ds.length 0
  | [], _ => rfl
  | d :: tl, h => by
    simp only [listSum] at h
    have hd : d = 0 := by omega
    have htl : listSum tl = 0 := by omega
    subst hd
    simp only [List.length_cons, List.replicate]
    rw [← eq_replicate_zero_of_listSum_zero tl htl]

/-- Pascal-recurrence Stars-and-Bars enumeration of all `k`-tuples in `ℕ^k` summing to `S`. -/
def compositions : Nat → Nat → List (List Nat)
  | 0,     0     => [[]]
  | 0,     _ + 1 => []
  | k + 1, 0     => [List.replicate (k + 1) 0]
  | k + 1, S + 1 =>
    (compositions k (S + 1)).map (0 :: ·) ++
    (compositions (k + 1) S).map (fun l =>
      match l with
      | []      => []
      | d :: ds => (d + 1) :: ds)

private theorem choose_gt_zero : ∀ {n k : Nat}, n < k → Nat.choose n k = 0
  | 0,     0,     h => by omega
  | 0,     _ + 1, _ => rfl
  | n + 1, 0,     h => by omega
  | n + 1, k + 1, h => by
    simp only [Nat.choose]
    rw [choose_gt_zero (by omega), choose_gt_zero (by omega)]

private theorem choose_self_clean : ∀ n : Nat, Nat.choose n n = 1
  | 0     => rfl
  | n + 1 => by simp [Nat.choose, choose_self_clean n, choose_gt_zero (n := n) (k := n + 1) (by omega)]

private theorem choose_pos_of_le : ∀ {n k : Nat}, k ≤ n → 1 ≤ Nat.choose n k
  | _,     0,     _ => by simp [Nat.choose]
  | 0,     _ + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [Nat.choose]
    have h1 := choose_pos_of_le (n := n) (k := k) (by omega)
    omega

private theorem choose_mono_left (k : Nat) : ∀ {a b : Nat}, a ≤ b → Nat.choose a k ≤ Nat.choose b k := by
  have hstep : ∀ n m : Nat, Nat.choose n m ≤ Nat.choose (n + 1) m := by
    intro n m
    cases m with
    | zero => simp [Nat.choose]
    | succ r => simp only [Nat.choose]; omega
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ r ih =>
    by_cases har : a ≤ r
    · exact Nat.le_trans (ih har) (hstep r k)
    · have ha : a = r + 1 := by omega
      subst ha; exact Nat.le_refl _

theorem compositions_length : ∀ (k S : Nat),
    (compositions (k + 1) S).length = Nat.choose (S + k) k
  | 0, 0 => by simp [compositions, Nat.choose]
  | 0, S + 1 => by
    conv => lhs; unfold compositions
    simp only [List.length_append, List.length_map]
    have h0 : (compositions 0 (S + 1)).length = 0 := by simp [compositions]
    rw [h0, compositions_length 0 S]
    simp [Nat.choose]
  | k + 1, 0 => by
    conv => lhs; unfold compositions
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    exact (choose_self_clean (k + 1)).symm
  | k + 1, S + 1 => by
    conv => lhs; unfold compositions
    simp only [List.length_append, List.length_map]
    rw [compositions_length k (S + 1), compositions_length (k + 1) S]
    have h1 : (S + 1) + k = S + k + 1 := by omega
    have h2 : S + (k + 1) = S + k + 1 := by omega
    have h3 : (S + 1) + (k + 1) = (S + k + 1) + 1 := by omega
    rw [h1, h2, h3]
    rfl

theorem compositions_sum_and_len : ∀ (k S : Nat) (ds : List Nat),
    ds ∈ compositions k S → ds.length = k ∧ listSum ds = S
  | 0, 0, ds, h => by
    simp only [compositions, List.mem_singleton] at h
    subst h; exact ⟨rfl, rfl⟩
  | 0, _ + 1, _, h => by simp [compositions] at h
  | k + 1, 0, ds, h => by
    simp only [compositions, List.mem_singleton] at h
    subst h
    exact ⟨List.length_replicate, listSum_replicate_zero (k + 1)⟩
  | k + 1, S + 1, ds, h => by
    simp only [compositions, List.mem_append, List.mem_map] at h
    rcases h with ⟨tl, htl, rfl⟩ | ⟨l, hl, heq⟩
    · rcases compositions_sum_and_len k (S + 1) tl htl with ⟨hlen, hsum⟩
      exact ⟨by simp [hlen], by simp [listSum, hsum]⟩
    · rcases compositions_sum_and_len (k + 1) S l hl with ⟨hlen, hsum⟩
      cases l with
      | nil => simp at hlen
      | cons d tl =>
        dsimp only at heq
        subst heq
        simp only [List.length_cons, listSum] at hlen hsum ⊢
        exact ⟨hlen, by omega⟩

theorem mem_compositions : ∀ (k S : Nat) (ds : List Nat),
    ds.length = k → listSum ds = S → ds ∈ compositions k S
  | 0, 0, [], _, _ => by simp [compositions]
  | 0, 0, _ :: _, hlen, _ => by simp at hlen
  | 0, _ + 1, [], _, hsum => by simp [listSum] at hsum
  | 0, _ + 1, _ :: _, hlen, _ => by simp at hlen
  | k + 1, 0, ds, hlen, hsum => by
    have heq := eq_replicate_zero_of_listSum_zero ds hsum
    rw [hlen] at heq
    simp [compositions, heq]
  | k + 1, S + 1, [], hlen, _ => by simp at hlen
  | k + 1, S + 1, 0 :: tl, hlen, hsum => by
    simp only [List.length_cons, listSum, Nat.zero_add] at hlen hsum
    simp only [compositions, List.mem_append, List.mem_map]
    exact Or.inl ⟨tl, mem_compositions k (S + 1) tl (by omega) hsum, rfl⟩
  | k + 1, S + 1, (d + 1) :: tl, hlen, hsum => by
    simp only [List.length_cons, listSum] at hlen hsum
    simp only [compositions, List.mem_append, List.mem_map]
    refine Or.inr ⟨d :: tl, mem_compositions (k + 1) S (d :: tl) (by simp; omega) (by simp [listSum]; omega), rfl⟩

/-- Cartesian product of monic shells for a degree list `ds`. -/
def monicProdList : List Nat → List (List F2Poly)
  | []      => [[]]
  | d :: ds => (monicShellList d).flatMap (fun p => (monicProdList ds).map (p :: ·))

theorem monicProdList_length : ∀ ds : List Nat,
    (monicProdList ds).length = 2 ^ (listSum ds)
  | [] => rfl
  | d :: ds => by
    simp only [monicProdList, listSum]
    rw [flatMap_const_len (2 ^ listSum ds)]
    · rw [(monicShellList_spec d).2.1, ← Nat.pow_add]
    · intro p _
      rw [List.length_map, monicProdList_length ds]

theorem mem_monicProdList : ∀ (ps : List F2Poly),
    (∀ p ∈ ps, p ≠ 0) → ps ∈ monicProdList (ps.map natDeg)
  | [], _ => by simp [monicProdList]
  | p :: ps, hnz => by
    simp only [List.map_cons, monicProdList, List.mem_flatMap, List.mem_map]
    have hp0 : p ≠ 0 := hnz p List.mem_cons_self
    have hp_mem : p ∈ monicShellList (natDeg p) :=
      (monicShellList_spec (natDeg p)).2.2 p |>.mpr ⟨hp0, rfl⟩
    have hps_mem : ps ∈ monicProdList (ps.map natDeg) :=
      mem_monicProdList ps (fun q hq => hnz q (List.mem_cons_of_mem p hq))
    exact ⟨p, hp_mem, ps, hps_mem, rfl⟩

def toZeroDetParam (g : F2Poly) : List F2Poly → ZeroDetParam
  | [g12, g13, g14, g23, g24, g34, s1, s2, s3] =>
    { g := g, g12 := g12, g13 := g13, g14 := g14,
      g23 := g23, g24 := g24, g34 := g34,
      s1 := s1, s2 := s2, s3 := s3 }
  | _ =>
    { g := g, g12 := 0, g13 := 0, g14 := 0,
      g23 := 0, g24 := 0, g34 := 0,
      s1 := 0, s2 := 0, s3 := 0 }

def paramAtGammaS (γ S : Nat) : List ZeroDetParam :=
  (monicShellList γ).flatMap (fun g =>
    (compositions 9 S).flatMap (fun ds =>
      (monicProdList ds).map (toZeroDetParam g)))

private theorem paramAtGammaS_length (γ S : Nat) :
    (paramAtGammaS γ S).length = Nat.choose (S + 8) 8 * (2 ^ (γ + S)) := by
  unfold paramAtGammaS
  rw [flatMap_const_len (Nat.choose (S + 8) 8 * 2 ^ S)]
  · rw [(monicShellList_spec γ).2.1]
    have h : 2 ^ γ * (Nat.choose (S + 8) 8 * 2 ^ S) = Nat.choose (S + 8) 8 * (2 ^ γ * 2 ^ S) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ γ) (Nat.choose (S + 8) 8), Nat.mul_assoc]
    rw [h, ← Nat.pow_add]
  · intro g _
    rw [flatMap_const_len (2 ^ S)]
    · rw [compositions_length 8 S]
    · intro ds hds
      rcases compositions_sum_and_len 9 S ds hds with ⟨_, hsum⟩
      rw [List.length_map, monicProdList_length, hsum]

def concatUpTo {α : Type} : Nat → (Nat → List α) → List α
  | 0,     F => F 0
  | r + 1, F => concatUpTo r F ++ F (r + 1)

private theorem mem_concatUpTo {α : Type} (F : Nat → List α) :
    ∀ {R i : Nat} {x : α}, i ≤ R → x ∈ F i → x ∈ concatUpTo R F
  | 0, i, x, hi, hx => by
    have hi0 : i = 0 := by omega
    subst hi0; exact hx
  | r + 1, i, x, hi, hx => by
    simp only [concatUpTo, List.mem_append]
    by_cases hir : i ≤ r
    · exact Or.inl (mem_concatUpTo F hir hx)
    · have hieq : i = r + 1 := by omega
      subst hieq; exact Or.inr hx

def paramSuperset (m' : Nat) : List ZeroDetParam :=
  concatUpTo (m' - 1) (fun γ =>
    concatUpTo (2 * (m' - 1 - γ)) (paramAtGammaS γ))

private theorem inner_concat_length_lt (C γ : Nat) (hC : 1 ≤ C) :
    ∀ (R : Nat), (∀ S ≤ R, Nat.choose (S + 8) 8 ≤ C) →
      (concatUpTo R (paramAtGammaS γ)).length < C * (2 ^ (γ + R + 1))
  | 0, hle => by
    simp only [concatUpTo, paramAtGammaS_length, Nat.add_zero, Nat.zero_add]
    have hc0 : Nat.choose 8 8 ≤ C := hle 0 (Nat.le_refl 0)
    have hmul : Nat.choose 8 8 * 2 ^ γ ≤ C * 2 ^ γ := Nat.mul_le_mul_right (2 ^ γ) hc0
    have hpow : 2 ^ (γ + 1) = 2 ^ γ + 2 ^ γ := by rw [Nat.pow_succ]; omega
    have hpos : 0 < C * 2 ^ γ := Nat.mul_pos (by omega) (Nat.two_pow_pos γ)
    rw [hpow, Nat.mul_add]
    omega
  | r + 1, hle => by
    simp only [concatUpTo, List.length_append, paramAtGammaS_length]
    have ih := inner_concat_length_lt C γ hC r (fun S hS => hle S (by omega))
    have hcr : Nat.choose (r + 1 + 8) 8 ≤ C := hle (r + 1) (Nat.le_refl _)
    have hmul : Nat.choose (r + 1 + 8) 8 * 2 ^ (γ + (r + 1)) ≤ C * 2 ^ (γ + r + 1) := by
      have heq : γ + (r + 1) = γ + r + 1 := by omega
      rw [heq]; exact Nat.mul_le_mul_right _ hcr
    have hpow : 2 ^ (γ + (r + 1) + 1) = 2 ^ (γ + r + 1) + 2 ^ (γ + r + 1) := by
      have heq : γ + (r + 1) + 1 = (γ + r + 1) + 1 := by omega
      rw [heq, Nat.pow_succ]; omega
    rw [hpow, Nat.mul_add]
    omega

private theorem outer_desc_geom_le (C A : Nat) (F : Nat → List ZeroDetParam) :
    ∀ (k : Nat), k ≤ A →
      (∀ γ ≤ k, (F γ).length ≤ C * (2 ^ (A - γ))) →
      (concatUpTo k F).length + C * (2 ^ (A - k)) ≤ C * (2 ^ (A + 1))
  | 0, _, hF => by
    simp only [concatUpTo, Nat.sub_zero]
    have h0 := hF 0 (Nat.le_refl 0)
    simp only [Nat.sub_zero] at h0
    have hpow : 2 ^ (A + 1) = 2 ^ A + 2 ^ A := by rw [Nat.pow_succ]; omega
    rw [hpow, Nat.mul_add]
    omega
  | j + 1, hjk, hF => by
    simp only [concatUpTo, List.length_append]
    have ih := outer_desc_geom_le C A F j (by omega) (fun γ hγ => hF γ (by omega))
    have hj1 := hF (j + 1) (Nat.le_refl _)
    have hstep : 2 ^ (A - j) = 2 ^ (A - (j + 1)) + 2 ^ (A - (j + 1)) := by
      have heq : A - j = (A - (j + 1)) + 1 := by omega
      rw [heq, Nat.pow_succ]; omega
    rw [hstep, Nat.mul_add] at ih
    omega

private theorem paramSuperset_length_lt (m' : Nat) (hm' : 1 ≤ m') :
    (paramSuperset m').length < Nat.choose (2 * m' + 6) 8 * (2 ^ (2 * m')) := by
  let C := Nat.choose (2 * m' + 6) 8
  have hC : 1 ≤ C := choose_pos_of_le (by omega)
  let A := 2 * m' - 1
  let F := fun γ : Nat => concatUpTo (2 * (m' - 1 - γ)) (paramAtGammaS γ)
  have hF_le : ∀ γ ≤ m' - 1, (F γ).length ≤ C * (2 ^ (A - γ)) := by
    intro γ hγ
    have hlt := inner_concat_length_lt C γ hC (2 * (m' - 1 - γ)) (fun S hS =>
      choose_mono_left 8 (by omega))
    have hexp : γ + 2 * (m' - 1 - γ) + 1 = A - γ := by omega
    rw [hexp] at hlt
    exact Nat.le_of_lt hlt
  have houter := outer_desc_geom_le C A F (m' - 1) (by omega) hF_le
  have hrem_pos : 0 < C * (2 ^ (A - (m' - 1))) :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hA1 : A + 1 = 2 * m' := by omega
  rw [hA1] at houter
  unfold paramSuperset
  change (concatUpTo (m' - 1) F).length < C * (2 ^ (2 * m'))
  omega

/-- Constructive enumeration of all triples `(u, δ, h) ∈ 𝒵_{D = 0}(m')`. -/
def zeroDetTriples (m' : Nat) : List (F2Poly × F2Poly × F2Poly) :=
  let P := (polySpaceList m').filter (fun f => f != 0)
  let T3 := P.flatMap (fun u => P.flatMap (fun d => P.map (fun h => (u, d, h))))
  T3.filter (fun t =>
    let (u, d, h) := t
    (u + d + h != 0) && (cartierDet3 u d h == 0))

/-- **Theorem 1.3(ii-b) (Explicit Binomial Counting Bound on `𝒵_{D = 0}(m')`):** -/
theorem zeroDetTriples_length_lt (m' : Nat) (hm' : 1 ≤ m') :
    (zeroDetTriples m').Nodup ∧
    (∀ u d h, (u, d, h) ∈ zeroDetTriples m' ↔
      u ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ u + d + h ≠ 0 ∧
      degLt m' u ∧ degLt m' d ∧ degLt m' h ∧ cartierDet3 u d h = 0) ∧
    (zeroDetTriples m').length < Nat.choose (2 * m' + 6) 8 * (2 ^ (2 * m')) := by
  let P := (polySpaceList m').filter (fun f => f != 0)
  have hP_nd : P.Nodup := nodup_filter _ (polySpaceList_spec m').1
  have hP_mem : ∀ f : F2Poly, f ∈ P ↔ (f ≠ 0 ∧ degLt m' f) := by
    intro f
    dsimp [P]
    rw [List.mem_filter, (polySpaceList_spec m').2.2]
    simp only [bne_iff_ne, ne_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  let T3 := P.flatMap (fun u => P.flatMap (fun d => P.map (fun h => (u, d, h))))
  have hT3_nd : T3.Nodup := by
    refine nodup_flatMap _ hP_nd ?_ ?_
    · intro u _
      refine nodup_flatMap _ hP_nd ?_ ?_
      · intro d _
        exact nodup_map_of_inj (fun h => (u, d, h)) (fun _ _ h => by injection h with _ h2; injection h2) hP_nd
      · intro d₁ _ d₂ _ z hz1 hz2
        rcases List.mem_map.mp hz1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hz2 with ⟨_, _, heq⟩
        injection heq with _ h2; injection h2 with hd _
        exact hd.symm
    · intro u₁ _ u₂ _ z hz1 hz2
      rcases List.mem_flatMap.mp hz1 with ⟨_, _, hz1'⟩
      rcases List.mem_map.mp hz1' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hz2 with ⟨_, _, hz2'⟩
      rcases List.mem_map.mp hz2' with ⟨_, _, heq⟩
      injection heq with hu _
      exact hu.symm
  have hZ_nd : (zeroDetTriples m').Nodup := nodup_filter _ hT3_nd
  have hZ_mem : ∀ u d h, (u, d, h) ∈ zeroDetTriples m' ↔
      u ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ u + d + h ≠ 0 ∧
      degLt m' u ∧ degLt m' d ∧ degLt m' h ∧ cartierDet3 u d h = 0 := by
    intro u d h
    unfold zeroDetTriples
    rw [List.mem_filter]
    simp only [List.mem_flatMap, List.mem_map, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨u', hu', d', hd', h', hh', heq⟩, hw, hdet⟩
      injection heq with hu_eq h2
      injection h2 with hd_eq hh_eq
      subst hu_eq; subst hd_eq; subst hh_eq
      rcases (hP_mem u').mp hu' with ⟨hu0, hudeg⟩
      rcases (hP_mem d').mp hd' with ⟨hd0, hddeg⟩
      rcases (hP_mem h').mp hh' with ⟨hh0, hhdeg⟩
      exact ⟨hu0, hd0, hh0, hw, hudeg, hddeg, hhdeg, hdet⟩
    · rintro ⟨hu0, hd0, hh0, hw, hudeg, hddeg, hhdeg, hdet⟩
      refine ⟨⟨u, (hP_mem u).mpr ⟨hu0, hudeg⟩, d, (hP_mem d).mpr ⟨hd0, hddeg⟩,
               h, (hP_mem h).mpr ⟨hh0, hhdeg⟩, rfl⟩, hw, hdet⟩
  refine ⟨hZ_nd, hZ_mem, ?_⟩
  let enc : F2Poly × F2Poly × F2Poly → ZeroDetParam := fun t => encodeZeroDet t.1 t.2.1 t.2.2
  have hle : (zeroDetTriples m').length ≤ (paramSuperset m').length := by
    refine nodup_inj_length_le enc hZ_nd ?_ ?_
    · rintro ⟨u, d, h⟩ hmem
      rcases (hZ_mem u d h).mp hmem with ⟨hu0, hd0, hh0, hw, hudeg, hddeg, hhdeg, hdet⟩
      have hrec := encodeZeroDet_reconstruct_and_deg hm' ⟨hu0, hudeg⟩ ⟨hd0, hddeg⟩ ⟨hh0, hhdeg⟩ hw hdet
      dsimp only at hrec
      rcases hrec with ⟨hg0, hg12, hg13, hg14, hg23, hg24, hg34, hs1, hs2, hs3, hdg, _, _, _, hS9⟩
      let p := encodeZeroDet u d h
      let ps : List F2Poly := [p.g12, p.g13, p.g14, p.g23, p.g24, p.g34, p.s1, p.s2, p.s3]
      let ds : List Nat := ps.map natDeg
      have hps_nz : ∀ q ∈ ps, q ≠ 0 := by
        intro q hq
        simp only [ps, p, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hps_mem : ps ∈ monicProdList ds := mem_monicProdList ps hps_nz
      have hds_len : ds.length = 9 := rfl
      have hds_sum : listSum ds ≤ 2 * (m' - 1 - natDeg p.g) := by
        simp only [ds, ps, p, List.map, listSum]
        omega
      have hds_comp : ds ∈ compositions 9 (listSum ds) :=
        mem_compositions 9 (listSum ds) ds hds_len rfl
      have hg_mem : p.g ∈ monicShellList (natDeg p.g) :=
        (monicShellList_spec (natDeg p.g)).2.2 p.g |>.mpr ⟨hg0, rfl⟩
      have hp_to : toZeroDetParam p.g ps = p := by
        dsimp [ps, p]; cases encodeZeroDet u d h; rfl
      have hp_at : p ∈ paramAtGammaS (natDeg p.g) (listSum ds) := by
        unfold paramAtGammaS
        rw [List.mem_flatMap]
        refine ⟨p.g, hg_mem, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨ds, hds_comp, ?_⟩
        rw [List.mem_map]
        exact ⟨ps, hps_mem, hp_to⟩
      unfold paramSuperset
      exact mem_concatUpTo _ hdg (mem_concatUpTo _ hds_sum hp_at)
    · rintro ⟨u₁, d₁, h₁⟩ hm1 ⟨u₂, d₂, h₂⟩ hm2 heq
      rcases (hZ_mem u₁ d₁ h₁).mp hm1 with ⟨hu10, hd10, hh10, hw1, hu1deg, hd1deg, hh1deg, hdet1⟩
      rcases (hZ_mem u₂ d₂ h₂).mp hm2 with ⟨hu20, hd20, hh20, hw2, hu2deg, hd2deg, hh2deg, hdet2⟩
      have hr1 := encodeZeroDet_reconstruct_and_deg hm' ⟨hu10, hu1deg⟩ ⟨hd10, hd1deg⟩ ⟨hh10, hh1deg⟩ hw1 hdet1
      have hr2 := encodeZeroDet_reconstruct_and_deg hm' ⟨hu20, hu2deg⟩ ⟨hd20, hd2deg⟩ ⟨hh20, hh2deg⟩ hw2 hdet2
      dsimp only at hr1 hr2
      dsimp [enc] at heq
      rcases hr1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hu1_eq, hd1_eq, hh1_eq, _⟩
      rcases hr2 with ⟨_, _, _, _, _, _, _, _, _, _, _, hu2_eq, hd2_eq, hh2_eq, _⟩
      rw [heq] at hu1_eq hd1_eq hh1_eq
      rw [hu1_eq, ← hu2_eq, hd1_eq, ← hd2_eq, hh1_eq, ← hh2_eq]
  exact Nat.lt_of_le_of_lt hle (paramSuperset_length_lt m' hm')

end F2CriticalInit
