/-
  Module 5: GabidulinTightness.lean
  Pure-`Init` (zero-Mathlib) formalization of Theorem 1.5
  (`paper_f2_critical_reciprocal_energy.tex`, Section 1 & Section 6):
  Tightness of the `7/3 m` barrier via the Koetter–Kschischang / Gabidulin
  linearized-graph subspace code `U_{c₀, c₁} = {(x, c₀ x + c₁ x^2) : x ∈ 𝔽_{2^K}}`
  over arbitrary characteristic-2 fields (concretely inhabited by `𝔽₂[T] / (P)`):
  1. At most 2 roots of `(c₀ + c₀') x + (c₁ + c₁') x^2 = 0` for `(c₀, c₁) ≠ (c₀', c₁')`;
  2. Pairwise subspace intersection cardinality `|U_{c₀, c₁} ∩ U_{c₀', c₁'}| ≤ 2`
     (`dim_{𝔽₂} ≤ 1`) and disjoint non-collinear pair fibers;
  3. Exact `𝔽₂` 3-tensor restriction `T_inc ≤ ⟨|V|^2⟩` and slice-rank bound `≤ |V| - 1`;
  4. Exact single-subspace and full-family non-collinear triple counting identity
     `2^{4K} (2^K - 1) (2^K - 2) (2^K - 4)` attaining `Θ(2^{(7/3) m})` at `m = 3 K`.
-/

import Char2Decoupling

namespace F2CriticalInit

/-! ## 0. Pure-`Init` `List.Nodup` (`List.Pairwise (· ≠ ·)`) Helpers -/

theorem nodup_nil {α : Type} : ([] : List α).Nodup :=
  List.Pairwise.nil

theorem nodup_cons_of_not_mem {α : Type} {a : α} {l : List α}
    (hnot : a ∉ l) (hl : l.Nodup) : (a :: l).Nodup :=
  List.Pairwise.cons (fun _ hb hab => hnot (hab ▸ hb)) hl

theorem not_mem_and_nodup_of_nodup_cons {α : Type} {a : α} {l : List α}
    (h : (a :: l).Nodup) : a ∉ l ∧ l.Nodup := by
  cases h with
  | cons hall htl =>
    exact ⟨fun hm => hall a hm rfl, htl⟩

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => nodup_nil
  | a :: tl, hnd => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, htl⟩
    simp only [List.filter]
    cases p a
    · exact nodup_filter p htl
    · refine nodup_cons_of_not_mem ?_ (nodup_filter p htl)
      intro hm
      exact hnot (List.mem_filter.mp hm).1

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => nodup_nil
  | a :: tl, hnd => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, htl⟩
    simp only [List.map_cons]
    refine nodup_cons_of_not_mem ?_ (nodup_map_of_inj f hinj htl)
    intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩
    exact hnot (hinj x a hfx ▸ hx)

theorem nodup_append_of_disjoint {α : Type} : ∀ {l₁ l₂ : List α},
    l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: tl, l₂, h1, h2, hdisj => by
    rcases not_mem_and_nodup_of_nodup_cons h1 with ⟨hnot, htl⟩
    simp only [List.cons_append]
    refine nodup_cons_of_not_mem ?_
      (nodup_append_of_disjoint htl h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx)))
    intro hm
    cases List.mem_append.mp hm with
    | inl h_in1 => exact hnot h_in1
    | inr h_in2 => exact hdisj a List.mem_cons_self h_in2

/-! ## 1. Characteristic-2 Field Structure and Concrete Quotient-Field Inhabitation -/

/-- Pure-`Init` axiomatization of an arbitrary field of characteristic `2`. -/
class Char2Field (F : Type) extends Zero F, One F, Add F, Mul F where
  inv            : F → F
  add_comm       : ∀ a b : F, a + b = b + a
  add_assoc      : ∀ a b c : F, (a + b) + c = a + (b + c)
  zero_add       : ∀ a : F, 0 + a = a
  add_self       : ∀ a : F, a + a = 0
  mul_comm       : ∀ a b : F, a * b = b * a
  mul_assoc      : ∀ a b c : F, (a * b) * c = a * (b * c)
  one_mul        : ∀ a : F, 1 * a = a
  left_distrib   : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one    : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * inv a = 1

namespace Char2Field

theorem add_zero {F : Type} [Char2Field F] (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem mul_one {F : Type} [Char2Field F] (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib {F : Type} [Char2Field F] (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm (a + b) c, left_distrib, mul_comm c a, mul_comm c b]

theorem add_cancel_left {F : Type} [Char2Field F] (a b : F) : a + (a + b) = b := by
  rw [← add_assoc, add_self, zero_add]

theorem add_cancel_right {F : Type} [Char2Field F] (a b : F) : (a + b) + b = a := by
  rw [add_assoc, add_self, add_zero]

theorem eq_iff_add_eq_zero {F : Type} [Char2Field F] (a b : F) : a = b ↔ a + b = 0 := by
  constructor
  · intro h; subst h; exact add_self a
  · intro h
    have h1 : a + (a + b) = a + 0 := congrArg (a + ·) h
    rw [add_cancel_left, add_zero] at h1
    exact h1.symm

theorem mul_zero {F : Type} [Char2Field F] (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  have h2 := congrArg (a * 0 + ·) h
  rw [add_cancel_left, add_cancel_left] at h2
  exact h2

theorem zero_mul {F : Type} [Char2Field F] (a : F) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_eq_zero {F : Type} [DecidableEq F] [inst : Char2Field F] {a b : F}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · refine Or.inr ?_
    have hinv := inst.mul_inv_cancel a ha
    calc b = 1 * b := (one_mul b).symm
      _ = (inst.inv a * a) * b := by rw [mul_comm (inst.inv a) a, hinv]
      _ = inst.inv a * (a * b) := mul_assoc _ _ _
      _ = inst.inv a * 0 := by rw [h]
      _ = 0 := mul_zero _

/-- Frobenius squaring `(x + y)^2 = x^2 + y^2` in any characteristic-2 field. -/
theorem frob_sq_add {F : Type} [Char2Field F] (x y : F) :
    (x + y) * (x + y) = x * x + y * y := by
  rw [left_distrib, right_distrib, right_distrib, mul_comm y x]
  calc (x * x + x * y) + (x * y + y * y)
      = x * x + (x * y + (x * y + y * y)) := add_assoc _ _ _
    _ = x * x + y * y := by rw [add_cancel_left]

end Char2Field

/-- Irreducibility predicate on `𝔽₂[T]` (`deg P ≥ 1` and no nontrivial factorization). -/
def IrreduciblePoly (P : F2Poly) : Prop :=
  1 ≤ natDeg P ∧ ∀ a b : F2Poly, P = a * b → a = 1 ∨ b = 1

/-- Concrete finite field `𝔽_{2^d} = 𝔽₂[T] / (P)` as a subtype of `F2Poly`. -/
structure F2QuotField (P : F2Poly) where
  rep   : F2Poly
  bound : degLt (natDeg P) rep
  deriving DecidableEq

theorem F2QuotField.ext {P : F2Poly} {x y : F2QuotField P} (h : x.rep = y.rep) : x = y := by
  cases x; cases y; simp at h; subst h; rfl

/-- Every irreducible `P ∈ 𝔽₂[T]` endows `F2QuotField P` with a concrete `Char2Field` structure. -/
theorem f2QuotField_isChar2Field (P : F2Poly) (hP : IrreduciblePoly P) :
    Nonempty (Char2Field (F2QuotField P)) := by
  have hP0 : P ≠ 0 := by intro hz; rw [hz] at hP; have := hP.1; simp at this
  have hPlen := length_eq_natDeg_succ hP0
  have hzero_bd : degLt (natDeg P) 0 := Nat.zero_le _
  have hone_bd : degLt (natDeg P) 1 := hP.1
  have hmod_bd : ∀ a : F2Poly, degLt (natDeg P) (mod a P) := by
    intro a
    have hlt := mod_length_lt a hP0
    unfold degLt; omega
  let z0 : F2QuotField P := ⟨0, hzero_bd⟩
  let o1 : F2QuotField P := ⟨1, hone_bd⟩
  let fadd : F2QuotField P → F2QuotField P → F2QuotField P :=
    fun x y => ⟨x.rep + y.rep, degLt_add x.bound y.bound⟩
  let fmul : F2QuotField P → F2QuotField P → F2QuotField P :=
    fun x y => ⟨mod (x.rep * y.rep) P, hmod_bd _⟩
  let finv : F2QuotField P → F2QuotField P :=
    fun x => ⟨modInv x.rep P, hmod_bd _⟩
  refine ⟨
    { zero := z0
      one  := o1
      add  := fadd
      mul  := fmul
      inv  := finv
      add_comm := fun a b => F2QuotField.ext (add_comm a.rep b.rep)
      add_assoc := fun a b c => F2QuotField.ext (add_assoc a.rep b.rep c.rep)
      zero_add := fun a => F2QuotField.ext (zero_add a.rep)
      add_self := fun a => F2QuotField.ext (add_self_eq_zero a.rep)
      mul_comm := fun a b => F2QuotField.ext (by change mod (a.rep * b.rep) P = mod (b.rep * a.rep) P; rw [mul_comm])
      mul_assoc := fun a b c => F2QuotField.ext (by
        change mod (mod (a.rep * b.rep) P * c.rep) P = mod (a.rep * mod (b.rep * c.rep) P) P
        have h1 := div_add_mod (a.rep * b.rep) P hP0
        have h2 := div_add_mod (b.rep * c.rep) P hP0
        have hdvd_diff : dvd P (mod (a.rep * b.rep) P * c.rep + a.rep * mod (b.rep * c.rep) P) := by
          have eq1 : mod (a.rep * b.rep) P = a.rep * b.rep + P * div (a.rep * b.rep) P := by
            calc mod (a.rep * b.rep) P
                = P * div (a.rep * b.rep) P + (P * div (a.rep * b.rep) P + mod (a.rep * b.rep) P) :=
                    (add_cancel_left _ _).symm
              _ = P * div (a.rep * b.rep) P + a.rep * b.rep := by rw [← h1]
              _ = a.rep * b.rep + P * div (a.rep * b.rep) P := add_comm _ _
          have eq2 : mod (b.rep * c.rep) P = b.rep * c.rep + P * div (b.rep * c.rep) P := by
            calc mod (b.rep * c.rep) P
                = P * div (b.rep * c.rep) P + (P * div (b.rep * c.rep) P + mod (b.rep * c.rep) P) :=
                    (add_cancel_left _ _).symm
              _ = P * div (b.rep * c.rep) P + b.rep * c.rep := by rw [← h2]
              _ = b.rep * c.rep + P * div (b.rep * c.rep) P := add_comm _ _
          rw [eq1, eq2, right_distrib, left_distrib, mul_assoc a.rep b.rep c.rep]
          have p1 : (P * div (a.rep * b.rep) P) * c.rep = P * (div (a.rep * b.rep) P * c.rep) :=
            mul_assoc _ _ _
          have p2 : a.rep * (P * div (b.rep * c.rep) P) = P * (a.rep * div (b.rep * c.rep) P) := by
            rw [← mul_assoc a.rep P, mul_comm a.rep P, mul_assoc]
          rw [p1, p2]
          have hcancel :
              (a.rep * (b.rep * c.rep) + P * (div (a.rep * b.rep) P * c.rep)) +
              (a.rep * (b.rep * c.rep) + P * (a.rep * div (b.rep * c.rep) P)) =
              P * (div (a.rep * b.rep) P * c.rep + a.rep * div (b.rep * c.rep) P) := by
            rw [left_distrib]
            generalize a.rep * (b.rep * c.rep) = X₁
            generalize P * (div (a.rep * b.rep) P * c.rep) = X₂
            generalize P * (a.rep * div (b.rep * c.rep) P) = X₃
            apply ext_coeff; intro n; simp only [coeff_add]
            cases coeff X₁ n <;> cases coeff X₂ n <;> cases coeff X₃ n <;> rfl
          rw [hcancel]; exact ⟨_, rfl⟩
        rcases hdvd_diff with ⟨q, hq⟩
        have hl := div_add_mod (mod (a.rep * b.rep) P * c.rep) P hP0
        have hr := div_add_mod (a.rep * mod (b.rep * c.rep) P) P hP0
        have heq : P * (div (mod (a.rep * b.rep) P * c.rep) P + q) + mod (mod (a.rep * b.rep) P * c.rep) P =
            P * div (a.rep * mod (b.rep * c.rep) P) P + mod (a.rep * mod (b.rep * c.rep) P) P := by
          rw [left_distrib]
          calc (P * div (mod (a.rep * b.rep) P * c.rep) P + P * q) + mod (mod (a.rep * b.rep) P * c.rep) P
              = (P * div (mod (a.rep * b.rep) P * c.rep) P + mod (mod (a.rep * b.rep) P * c.rep) P) + P * q := by
                  generalize P * div (mod (a.rep * b.rep) P * c.rep) P = A₁
                  generalize P * q = A₂
                  generalize mod (mod (a.rep * b.rep) P * c.rep) P = A₃
                  apply ext_coeff; intro n; simp only [coeff_add]
                  cases coeff A₁ n <;> cases coeff A₂ n <;> cases coeff A₃ n <;> rfl
            _ = a.rep * mod (b.rep * c.rep) P := by rw [← hl, ← hq, add_cancel_left]
            _ = P * div (a.rep * mod (b.rep * c.rep) P) P + mod (a.rep * mod (b.rep * c.rep) P) P := hr
        exact (divMod_unique hP0 (mod_length_lt _ hP0) (mod_length_lt _ hP0) heq).2)
      one_mul := fun a => F2QuotField.ext (by
        change mod (1 * a.rep) P = a.rep
        rw [one_mul]
        have h1 := div_add_mod a.rep P hP0
        have h2 : a.rep = P * 0 + a.rep := by rw [mul_zero, zero_add]
        have hal : a.rep.coeffs.length < P.coeffs.length := by
          have hb := a.bound; unfold degLt at hb; omega
        exact (divMod_unique hP0 (mod_length_lt a.rep hP0) hal (h1.symm.trans h2)).2)
      left_distrib := fun a b c => F2QuotField.ext (by
        change mod (a.rep * (b.rep + c.rep)) P = mod (a.rep * b.rep) P + mod (a.rep * c.rep) P
        have h1 := div_add_mod (a.rep * (b.rep + c.rep)) P hP0
        have h2 := div_add_mod (a.rep * b.rep) P hP0
        have h3 := div_add_mod (a.rep * c.rep) P hP0
        have hsum : a.rep * (b.rep + c.rep) =
            P * (div (a.rep * b.rep) P + div (a.rep * c.rep) P) +
            (mod (a.rep * b.rep) P + mod (a.rep * c.rep) P) := by
          rw [left_distrib a.rep b.rep c.rep, left_distrib P]
          conv => lhs; rw [h2, h3]
          generalize P * div (a.rep * b.rep) P = A₁
          generalize mod (a.rep * b.rep) P = B₁
          generalize P * div (a.rep * c.rep) P = A₂
          generalize mod (a.rep * c.rep) P = B₂
          apply ext_coeff; intro n; simp only [coeff_add]
          cases coeff A₁ n <;> cases coeff B₁ n <;> cases coeff A₂ n <;> cases coeff B₂ n <;> rfl
        have hrem_lt : (mod (a.rep * b.rep) P + mod (a.rep * c.rep) P).coeffs.length < P.coeffs.length :=
          Nat.lt_of_le_of_lt (length_add_le (mod (a.rep * b.rep) P) (mod (a.rep * c.rep) P))
            (Nat.max_lt.mpr ⟨mod_length_lt (a.rep * b.rep) hP0, mod_length_lt (a.rep * c.rep) hP0⟩)
        exact (divMod_unique hP0 (mod_length_lt _ hP0) hrem_lt (h1.symm.trans hsum)).2)
      zero_ne_one := by intro h; injection h with h'; exact one_ne_zero h'.symm
      mul_inv_cancel := fun a ha => F2QuotField.ext (by
        let ar := a.rep
        have ha_bd : degLt (natDeg P) ar := a.bound
        change mod (ar * modInv ar P) P = 1
        have ha0 : ar ≠ 0 := fun hz => ha (F2QuotField.ext hz)
        have hcop : coprime ar P := by
          unfold coprime
          let g := gcd ar P
          rcases gcd_dvd_right ar P with ⟨q, hPq⟩
          cases hP.2 g q hPq with
          | inl hg1 => exact hg1
          | inr hq1 =>
            rw [hq1, mul_one] at hPq
            have hdvd_ga : dvd (gcd ar P) ar := gcd_dvd_left ar P
            rw [← hPq] at hdvd_ga
            have hdeg_le := natDeg_le_of_dvd ha0 hdvd_ga
            have hal := length_eq_natDeg_succ ha0
            unfold degLt at ha_bd
            omega
        rcases modInv_spec hP0 hcop with ⟨q, hq⟩
        have hprod : ar * modInv ar P = P * q + 1 := by
          calc ar * modInv ar P
              = (ar * modInv ar P + 1) + 1 := (add_cancel_right _ _).symm
            _ = P * q + 1 := by rw [hq]
        have h1 := div_add_mod (ar * modInv ar P) P hP0
        have h1lt : (1 : F2Poly).coeffs.length < P.coeffs.length := by
          have : (1 : F2Poly).coeffs.length = 1 := rfl
          have hpdeg := hP.1
          omega
        exact (divMod_unique hP0 (mod_length_lt _ hP0) h1lt (h1.symm.trans hprod)).2) }⟩

/-! ## 2. Linearized Quadratic Root Bound (`≤ 2` Solutions) & Gabidulin Intersection `≤ 2` -/

/-- **Theorem 1.5 Core Algebraic Engine:**
Over any characteristic-2 field `F`, for `(c₀, c₁) ≠ (c₀', c₁')`, every root `x ∈ F` of
`(c₀ + c₀') x + (c₁ + c₁') x^2 = 0` is either `0` or `(c₀ + c₀') * (c₁ + c₁')⁻¹` (`c₁ ≠ c₁'`). -/
theorem char2_linearized_quad_root_dichotomy {F : Type} [DecidableEq F] [inst : Char2Field F]
    {c₀ c₁ c₀' c₁' : F} (hne : (c₀, c₁) ≠ (c₀', c₁')) :
    ∃ r₁ r₂ : F, ∀ x : F,
      (c₀ + c₀') * x + (c₁ + c₁') * (x * x) = 0 → (x = r₁ ∨ x = r₂) := by
  by_cases hc1 : c₁ = c₁'
  · have hc0 : c₀ ≠ c₀' := fun hc0 => hne (by rw [hc0, hc1])
    have hd0 : c₀ + c₀' ≠ 0 := fun hz => hc0 ((Char2Field.eq_iff_add_eq_zero c₀ c₀').mpr hz)
    have hd1 : c₁ + c₁' = 0 := (Char2Field.eq_iff_add_eq_zero c₁ c₁').mp hc1
    refine ⟨0, 0, fun x hx => ?_⟩
    rw [hd1, Char2Field.zero_mul, Char2Field.add_zero] at hx
    cases Char2Field.mul_eq_zero hx with
    | inl h0 => exact absurd h0 hd0
    | inr hx0 => exact Or.inl hx0
  · have hd1 : c₁ + c₁' ≠ 0 := fun hz => hc1 ((Char2Field.eq_iff_add_eq_zero c₁ c₁').mpr hz)
    let r₂ := (c₀ + c₀') * inst.inv (c₁ + c₁')
    refine ⟨0, r₂, fun x hx => ?_⟩
    have hfac : x * ((c₀ + c₀') + (c₁ + c₁') * x) = 0 := by
      rw [Char2Field.left_distrib, Char2Field.mul_comm x (c₀ + c₀'),
          Char2Field.mul_comm x ((c₁ + c₁') * x), Char2Field.mul_assoc (c₁ + c₁') x x]
      exact hx
    cases Char2Field.mul_eq_zero hfac with
    | inl hx0 => exact Or.inl hx0
    | inr hlin =>
      refine Or.inr ?_
      have hcx : (c₁ + c₁') * x = c₀ + c₀' :=
        ((Char2Field.eq_iff_add_eq_zero _ _).mpr hlin).symm
      calc x = 1 * x := (Char2Field.one_mul x).symm
        _ = (inst.inv (c₁ + c₁') * (c₁ + c₁')) * x := by
              rw [Char2Field.mul_comm (inst.inv (c₁ + c₁')), inst.mul_inv_cancel _ hd1]
        _ = inst.inv (c₁ + c₁') * ((c₁ + c₁') * x) := Char2Field.mul_assoc _ _ _
        _ = inst.inv (c₁ + c₁') * (c₀ + c₀') := by rw [hcx]
        _ = r₂ := Char2Field.mul_comm _ _

private theorem nodup_length_le_one_of_eq {α : Type} (r : α) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, x = r) → l.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: tl, hnd, hall => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, _⟩
    have ha : a = r := hall a List.mem_cons_self
    have hb : b = r := hall b (List.mem_cons_of_mem a List.mem_cons_self)
    have hab : a = b := ha.trans hb.symm
    subst hab
    exact absurd List.mem_cons_self hnot

private theorem nodup_length_le_two_of_two_vals {α : Type} (r₁ r₂ : α) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, x = r₁ ∨ x = r₂) → l.length ≤ 2
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: tl, hnd, hall => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, hnd_tl⟩
    cases hall a List.mem_cons_self with
    | inl ha1 =>
      subst ha1
      have htl : ∀ x ∈ tl, x = r₂ := by
        intro x hx
        cases hall x (List.mem_cons_of_mem a hx) with
        | inl hx1 => subst hx1; exact absurd hx hnot
        | inr hx2 => exact hx2
      have h1 := nodup_length_le_one_of_eq r₂ tl hnd_tl htl
      simp only [List.length_cons]; omega
    | inr ha2 =>
      subst ha2
      have htl : ∀ x ∈ tl, x = r₁ := by
        intro x hx
        cases hall x (List.mem_cons_of_mem a hx) with
        | inl hx1 => exact hx1
        | inr hx2 => subst hx2; exact absurd hx hnot
      have h1 := nodup_length_le_one_of_eq r₁ tl hnd_tl htl
      simp only [List.length_cons]; omega

/-- Over any duplicate-free list `xs : List F`, `(c₀ + c₀') x + (c₁ + c₁') x^2 = 0` has `≤ 2` roots. -/
theorem char2_linearized_quad_roots_le_two {F : Type} [DecidableEq F] [Char2Field F]
    {c₀ c₁ c₀' c₁' : F} (hne : (c₀, c₁) ≠ (c₀', c₁'))
    (xs : List F) (hnd : xs.Nodup) :
    (xs.filter (fun x => decide ((c₀ + c₀') * x + (c₁ + c₁') * (x * x) = 0))).length ≤ 2 := by
  rcases char2_linearized_quad_root_dichotomy hne with ⟨r₁, r₂, hroots⟩
  let filt := xs.filter (fun x => decide ((c₀ + c₀') * x + (c₁ + c₁') * (x * x) = 0))
  have hnd_f : filt.Nodup := nodup_filter _ hnd
  apply nodup_length_le_two_of_two_vals r₁ r₂ filt hnd_f
  intro x hx
  have hmem := List.mem_filter.mp hx
  exact hroots x (of_decide_eq_true hmem.2)

/-- The Koetter–Kschischang / Gabidulin linearized-graph subspace
`U_{c₀, c₁} = {(x, c₀ x + c₁ x^2) : x ∈ E} ⊆ E × F`. -/
def gabidulinSubspace {F : Type} [Char2Field F] (E : List F) (c₀ c₁ : F) : List (F × F) :=
  E.map (fun x => (x, c₀ * x + c₁ * (x * x)))

theorem gabidulinSubspace_length_and_nodup {F : Type} [Char2Field F]
    (E : List F) (hnd : E.Nodup) (c₀ c₁ : F) :
    (gabidulinSubspace E c₀ c₁).length = E.length ∧
    (gabidulinSubspace E c₀ c₁).Nodup := by
  refine ⟨List.length_map _, ?_⟩
  exact nodup_map_of_inj _ (fun x y hxy => by injection hxy) hnd

/-- `𝔽₂`-linear closure of `U_{c₀, c₁}` whenever `E` is closed under `+` and contains `0`. -/
theorem gabidulinSubspace_f2_linear {F : Type} [Char2Field F]
    (E : List F) (h0 : (0 : F) ∈ E) (hadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E)
    (c₀ c₁ : F) :
    ((0 : F), (0 : F)) ∈ gabidulinSubspace E c₀ c₁ ∧
    ∀ u ∈ gabidulinSubspace E c₀ c₁, ∀ v ∈ gabidulinSubspace E c₀ c₁,
      (u.1 + v.1, u.2 + v.2) ∈ gabidulinSubspace E c₀ c₁ := by
  refine ⟨?_, ?_⟩
  · refine List.mem_map.mpr ⟨0, h0, ?_⟩
    simp [Char2Field.mul_zero, Char2Field.add_zero]
  · intro u hu v hv
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    refine List.mem_map.mpr ⟨x + y, hadd x hx y hy, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    rw [Char2Field.left_distrib c₀ x y, Char2Field.frob_sq_add x y,
        Char2Field.left_distrib c₁ (x * x) (y * y)]
    calc (c₀ * x + c₀ * y) + (c₁ * (x * x) + c₁ * (y * y))
        = c₀ * x + (c₀ * y + (c₁ * (x * x) + c₁ * (y * y))) := Char2Field.add_assoc _ _ _
      _ = c₀ * x + ((c₀ * y + c₁ * (x * x)) + c₁ * (y * y)) := by rw [← Char2Field.add_assoc (c₀ * y)]
      _ = c₀ * x + ((c₁ * (x * x) + c₀ * y) + c₁ * (y * y)) := by rw [Char2Field.add_comm (c₀ * y)]
      _ = c₀ * x + (c₁ * (x * x) + (c₀ * y + c₁ * (y * y))) := by rw [Char2Field.add_assoc (c₁ * (x * x))]
      _ = (c₀ * x + c₁ * (x * x)) + (c₀ * y + c₁ * (y * y)) := (Char2Field.add_assoc _ _ _).symm

/-- **Theorem 1.5(i) (Pairwise Intersection Cardinality `|U_{c₀, c₁} ∩ U_{c₀', c₁'}| ≤ 2`, `dim_{𝔽₂} ≤ 1`):** -/
theorem gabidulin_intersection_card_le_two {F : Type} [DecidableEq F] [Char2Field F]
    (E : List F) (hnd : E.Nodup)
    {c₀ c₁ c₀' c₁' : F} (hne : (c₀, c₁) ≠ (c₀', c₁')) :
    ((gabidulinSubspace E c₀ c₁).filter
      (fun v => decide (v ∈ gabidulinSubspace E c₀' c₁'))).length ≤ 2 := by
  let inter := (gabidulinSubspace E c₀ c₁).filter
    (fun v => decide (v ∈ gabidulinSubspace E c₀' c₁'))
  have hnd_u := (gabidulinSubspace_length_and_nodup E hnd c₀ c₁).2
  have hnd_i : inter.Nodup := nodup_filter _ hnd_u
  rcases char2_linearized_quad_root_dichotomy hne with ⟨r₁, r₂, hroots⟩
  let p₁ : F × F := (r₁, c₀ * r₁ + c₁ * (r₁ * r₁))
  let p₂ : F × F := (r₂, c₀ * r₂ + c₁ * (r₂ * r₂))
  apply nodup_length_le_two_of_two_vals p₁ p₂ inter hnd_i
  intro v hv
  rcases List.mem_filter.mp hv with ⟨hv1, hv2_dec⟩
  have hv2 := of_decide_eq_true hv2_dec
  rcases List.mem_map.mp hv1 with ⟨x, _, rfl⟩
  rcases List.mem_map.mp hv2 with ⟨x', _, hx_eq⟩
  injection hx_eq with hxx hyy
  subst x'
  have hquad : (c₀ + c₀') * x + (c₁ + c₁') * (x * x) = 0 := by
    rw [Char2Field.right_distrib, Char2Field.right_distrib]
    have hsum : (c₀' * x + c₁' * (x * x)) + (c₀ * x + c₁ * (x * x)) = 0 :=
      (Char2Field.eq_iff_add_eq_zero _ _).mp hyy
    calc (c₀ * x + c₀' * x) + (c₁ * (x * x) + c₁' * (x * x))
        = c₀ * x + (c₀' * x + (c₁ * (x * x) + c₁' * (x * x))) := Char2Field.add_assoc _ _ _
      _ = c₀ * x + ((c₀' * x + c₁ * (x * x)) + c₁' * (x * x)) := by rw [← Char2Field.add_assoc (c₀' * x)]
      _ = c₀ * x + ((c₁ * (x * x) + c₀' * x) + c₁' * (x * x)) := by rw [Char2Field.add_comm (c₀' * x)]
      _ = c₀ * x + (c₁ * (x * x) + (c₀' * x + c₁' * (x * x))) := by rw [Char2Field.add_assoc (c₁ * (x * x))]
      _ = (c₀ * x + c₁ * (x * x)) + (c₀' * x + c₁' * (x * x)) := (Char2Field.add_assoc _ _ _).symm
      _ = (c₀' * x + c₁' * (x * x)) + (c₀ * x + c₁ * (x * x)) := Char2Field.add_comm _ _
      _ = 0 := hsum
  cases hroots x hquad with
  | inl h1 => subst x; exact Or.inl rfl
  | inr h2 => subst x; exact Or.inr rfl

/-- **Theorem 1.5(i-b) (Disjoint Non-Collinear Pair Fibers):**
Any pair of distinct nonzero vectors `u ≠ d` lies in at most one subspace `U_{c₀, c₁}`. -/
theorem gabidulin_unique_subspace_for_pair {F : Type} [DecidableEq F] [Char2Field F]
    (E : List F)
    {u d : F × F} (hu0 : u ≠ (0, 0)) (hd0 : d ≠ (0, 0)) (hud : u ≠ d)
    {c₀ c₁ c₀' c₁' : F}
    (hu1 : u ∈ gabidulinSubspace E c₀ c₁) (hd1 : d ∈ gabidulinSubspace E c₀ c₁)
    (hu2 : u ∈ gabidulinSubspace E c₀' c₁') (hd2 : d ∈ gabidulinSubspace E c₀' c₁') :
    (c₀, c₁) = (c₀', c₁') := by
  by_cases heq : (c₀, c₁) = (c₀', c₁')
  · exact heq
  · exfalso
    rcases List.mem_map.mp hu1 with ⟨xu, _, rfl⟩
    rcases List.mem_map.mp hd1 with ⟨xd, _, rfl⟩
    rcases List.mem_map.mp hu2 with ⟨xu', _, hxu_eq⟩
    rcases List.mem_map.mp hd2 with ⟨xd', _, hxd_eq⟩
    injection hxu_eq with hxu_x hxu_y
    injection hxd_eq with hxd_x hxd_y
    subst xu'; subst xd'
    have hxu0 : xu ≠ 0 := by
      intro hz; subst hz
      exact hu0 (by simp [Char2Field.mul_zero, Char2Field.add_zero])
    have hxd0 : xd ≠ 0 := by
      intro hz; subst hz
      exact hd0 (by simp [Char2Field.mul_zero, Char2Field.add_zero])
    have hquad : ∀ z : F, c₀' * z + c₁' * (z * z) = c₀ * z + c₁ * (z * z) →
        (c₀ + c₀') * z + (c₁ + c₁') * (z * z) = 0 := by
      intro z hz
      rw [Char2Field.right_distrib, Char2Field.right_distrib]
      have hsum : (c₀' * z + c₁' * (z * z)) + (c₀ * z + c₁ * (z * z)) = 0 :=
        (Char2Field.eq_iff_add_eq_zero _ _).mp hz
      calc (c₀ * z + c₀' * z) + (c₁ * (z * z) + c₁' * (z * z))
          = c₀ * z + (c₀' * z + (c₁ * (z * z) + c₁' * (z * z))) := Char2Field.add_assoc _ _ _
        _ = c₀ * z + ((c₀' * z + c₁ * (z * z)) + c₁' * (z * z)) := by rw [← Char2Field.add_assoc (c₀' * z)]
        _ = c₀ * z + ((c₁ * (z * z) + c₀' * z) + c₁' * (z * z)) := by rw [Char2Field.add_comm (c₀' * z)]
        _ = c₀ * z + (c₁ * (z * z) + (c₀' * z + c₁' * (z * z))) := by rw [Char2Field.add_assoc (c₁ * (z * z))]
        _ = (c₀ * z + c₁ * (z * z)) + (c₀' * z + c₁' * (z * z)) := (Char2Field.add_assoc _ _ _).symm
        _ = (c₀' * z + c₁' * (z * z)) + (c₀ * z + c₁ * (z * z)) := Char2Field.add_comm _ _
        _ = 0 := hsum
    have hqu := hquad xu hxu_y
    have hqd := hquad xd hxd_y
    by_cases hc1 : c₁ = c₁'
    · have hc0 : c₀ ≠ c₀' := fun hc0 => heq (by rw [hc0, hc1])
      have hd0_c : c₀ + c₀' ≠ 0 := fun hz => hc0 ((Char2Field.eq_iff_add_eq_zero c₀ c₀').mpr hz)
      have hd1_c : c₁ + c₁' = 0 := (Char2Field.eq_iff_add_eq_zero c₁ c₁').mp hc1
      rw [hd1_c, Char2Field.zero_mul, Char2Field.add_zero] at hqu
      cases Char2Field.mul_eq_zero hqu with
      | inl h0 => exact hd0_c h0
      | inr h0 => exact hxu0 h0
    · have hd1_c : c₁ + c₁' ≠ 0 := fun hz => hc1 ((Char2Field.eq_iff_add_eq_zero c₁ c₁').mpr hz)
      have hroot : ∀ z : F, z ≠ 0 → (c₀ + c₀') * z + (c₁ + c₁') * (z * z) = 0 →
          (c₁ + c₁') * z = c₀ + c₀' := by
        intro z hz0 hqz
        have hfac : z * ((c₀ + c₀') + (c₁ + c₁') * z) = 0 := by
          rw [Char2Field.left_distrib, Char2Field.mul_comm z (c₀ + c₀'),
              Char2Field.mul_comm z ((c₁ + c₁') * z), Char2Field.mul_assoc (c₁ + c₁') z z]
          exact hqz
        cases Char2Field.mul_eq_zero hfac with
        | inl hz => exact absurd hz hz0
        | inr hlin => exact ((Char2Field.eq_iff_add_eq_zero _ _).mpr hlin).symm
      have heq_u := hroot xu hxu0 hqu
      have heq_d := hroot xd hxd0 hqd
      have hdiff : (c₁ + c₁') * (xu + xd) = 0 := by
        rw [Char2Field.left_distrib, heq_u, heq_d, Char2Field.add_self]
      cases Char2Field.mul_eq_zero hdiff with
      | inl h0 => exact hd1_c h0
      | inr hxud =>
        have hxeq : xu = xd := (Char2Field.eq_iff_add_eq_zero xu xd).mpr hxud
        subst hxeq
        exact hud rfl

/-! ## 3. Exact `𝔽₂` `3`-Tensor Restriction `T_inc ≤ ⟨|V|^2⟩` and Slice Rank `≤ |V| - 1` -/

/-- `3`-way tensor over `𝔽₂` represented by its `Bool`-valued coordinate table. -/
def Tensor3 (I₁ I₂ I₃ : Type) : Type := I₁ → I₂ → I₃ → Bool

/-- XOR sum `⨁_{x ∈ L} f x` in `𝔽₂`. -/
def listXor {α : Type} (L : List α) (f : α → Bool) : Bool :=
  L.foldr (fun x acc => xor (f x) acc) false

theorem listXor_false {α : Type} : ∀ L : List α, listXor L (fun _ => false) = false
  | [] => rfl
  | _ :: tl => by
    change xor false (listXor tl (fun _ => false)) = false
    rw [listXor_false tl]; rfl

private theorem listXor_eq_false_of_not_mem {α : Type} [DecidableEq α] (a : α) (val : α → Bool) :
    ∀ (L : List α), a ∉ L → listXor L (fun x => if x = a then val x else false) = false
  | [], _ => rfl
  | y :: ys, hnot => by
    have hya : y ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_ys : a ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    change xor (if y = a then val y else false)
      (listXor ys (fun x => if x = a then val x else false)) = false
    simp only [hya, ↓reduceIte, listXor_eq_false_of_not_mem a val ys hnot_ys]
    rfl

theorem listXor_unique {α : Type} [DecidableEq α] (a : α) (val : α → Bool) :
    ∀ (L : List α), L.Nodup → a ∈ L →
      listXor L (fun x => if x = a then val x else false) = val a
  | [], _, hmem => by cases hmem
  | x :: tl, hnd, hmem => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, hnd_tl⟩
    by_cases hxa : x = a
    · subst hxa
      change xor (if x = x then val x else false)
        (listXor tl (fun y => if y = x then val y else false)) = val x
      simp only [↓reduceIte, listXor_eq_false_of_not_mem x val tl hnot, Bool.xor_false]
    · cases List.mem_cons.mp hmem with
      | inl h => exact absurd h.symm hxa
      | inr htl =>
        have ih := listXor_unique a val tl hnd_tl htl
        change xor (if x = a then val x else false)
          (listXor tl (fun y => if y = a then val y else false)) = val a
        simp only [hxa, ↓reduceIte, ih, Bool.false_xor]

/-- **Theorem 1.5(ii-a) (Exact `𝔽₂`-Tensor Restriction of Disjoint-Pair Incidence Tensor):** -/
theorem disjoint_pairs_tensor_restriction {P V : Type} [DecidableEq P] [DecidableEq V]
    (pairs : List (V × V)) (hnd : pairs.Nodup)
    (active : V × V → Bool) (owner : V × V → P) :
    let A₁ : (V × V) → P → Bool := fun e p => active e && decide (owner e = p)
    let A₂ : (V × V) → V → Bool := fun e u => decide (e.1 = u)
    let A₃ : (V × V) → V → Bool := fun e d => decide (e.2 = d)
    ∀ (p : P) (u d : V), (u, d) ∈ pairs →
      listXor pairs (fun e => A₁ e p && A₂ e u && A₃ e d) =
        (active (u, d) && decide (owner (u, d) = p)) := by
  intro A₁ A₂ A₃ p u d hmem
  have hrew : (fun e : V × V => A₁ e p && A₂ e u && A₃ e d) =
      (fun e : V × V => if e = (u, d) then (active e && decide (owner e = p)) else false) := by
    funext e
    dsimp [A₁, A₂, A₃]
    by_cases he : e = (u, d)
    · subst he; simp
    · have hnot : ¬ (e.1 = u ∧ e.2 = d) := by
        intro ⟨h1, h2⟩; apply he; cases e; simp at h1 h2; subst h1; subst h2; rfl
      by_cases h1 : e.1 = u
      · have h2 : e.2 ≠ d := fun h => hnot ⟨h1, h⟩
        simp [h1, h2, he]
      · simp [h1, he]
  rw [hrew]
  exact listXor_unique (u, d) (fun e => active e && decide (owner e = p)) pairs hnd hmem

/-- **Theorem 1.5(ii-b) (Explicit Leg-2 Slice-Rank Decomposition of `T_inc` of Rank `|V_nz|`):** -/
theorem slice_rank_bound_along_leg2 {P V : Type} [DecidableEq V]
    (V_nz : List V) (hnd : V_nz.Nodup) (T : Tensor3 P V V)
    (hsupp : ∀ p u d, u ∉ V_nz → T p u d = false) :
    ∀ (p : P) (u d : V),
      listXor V_nz (fun w => decide (u = w) && T p w d) = T p u d := by
  intro p u d
  by_cases hmem : u ∈ V_nz
  · have hrew : (fun w : V => decide (u = w) && T p w d) =
        (fun w : V => if w = u then T p w d else false) := by
      funext w
      by_cases hw : w = u
      · subst hw; simp
      · have hwu : u ≠ w := fun h => hw h.symm
        simp [hw, hwu]
    rw [hrew]
    exact listXor_unique u (fun w => T p w d) V_nz hnd hmem
  · have hrew : (fun w : V => decide (u = w) && T p w d) = (fun _ => false) := by
      funext w
      by_cases hw : u = w
      · subst hw; simp [hsupp p u d hmem]
      · simp [hw]
    rw [hrew, listXor_false, hsupp p u d hmem]

/-! ## 4. Theorem 1.5(iii): Non-Collinear Triple Count `(2^K - 1)(2^K - 2)(2^K - 4)` & `7/3 m` Identity -/

/-- All `K`-bit `𝔽₂`-vectors (`2^K` elements). -/
def f2BitSpace : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (f2BitSpace k).map (false :: ·) ++ (f2BitSpace k).map (true :: ·)

def zeroBitVec : Nat → List Bool
  | 0 => []
  | k + 1 => false :: zeroBitVec k

def xorBitVec : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, b :: bs => xor a b :: xorBitVec as bs
  | as, [] => as
  | [], bs => bs

theorem f2BitSpace_length : ∀ K : Nat, (f2BitSpace K).length = 2 ^ K
  | 0 => rfl
  | k + 1 => by
    simp only [f2BitSpace, List.length_append, List.length_map, f2BitSpace_length k, Nat.pow_succ]
    omega

theorem f2BitSpace_nodup : ∀ K : Nat, (f2BitSpace K).Nodup
  | 0 => nodup_cons_of_not_mem (fun h => by cases h) nodup_nil
  | k + 1 => by
    simp only [f2BitSpace]
    have ih := f2BitSpace_nodup k
    have hnd_f : ((f2BitSpace k).map (false :: ·)).Nodup :=
      nodup_map_of_inj (false :: ·) (fun _ _ h => by injection h) ih
    have hnd_t : ((f2BitSpace k).map (true :: ·)).Nodup :=
      nodup_map_of_inj (true :: ·) (fun _ _ h => by injection h) ih
    refine nodup_append_of_disjoint hnd_f hnd_t ?_
    intro x hx_f hy_t
    rcases List.mem_map.mp hx_f with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy_t with ⟨_, _, heq⟩
    cases heq

theorem mem_f2BitSpace_iff : ∀ (K : Nat) (v : List Bool),
    v ∈ f2BitSpace K ↔ v.length = K
  | 0, [] => by simp [f2BitSpace]
  | 0, _ :: _ => by simp [f2BitSpace]
  | k + 1, [] => by
    simp only [f2BitSpace, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, _, h⟩ | ⟨u, _, h⟩) <;> cases h
    · intro h; cases h
  | k + 1, b :: tl => by
    simp only [f2BitSpace, List.mem_append, List.mem_map, List.length_cons]
    constructor
    · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) <;>
      · injection heq with _ htl; subst htl
        rw [(mem_f2BitSpace_iff k u).mp hu]
    · intro hlen
      have htl : tl ∈ f2BitSpace k := (mem_f2BitSpace_iff k tl).mpr (by omega)
      cases b
      · exact Or.inl ⟨tl, htl, rfl⟩
      · exact Or.inr ⟨tl, htl, rfl⟩

theorem zeroBitVec_length : ∀ K : Nat, (zeroBitVec K).length = K
  | 0 => rfl
  | k + 1 => by simp [zeroBitVec, zeroBitVec_length k]

theorem xorBitVec_length : ∀ {u v : List Bool}, u.length = v.length →
    (xorBitVec u v).length = u.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [List.length_cons] at h
    simp only [xorBitVec, List.length_cons]
    rw [@xorBitVec_length as bs (by omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem xorBitVec_self : ∀ (K : Nat) (u : List Bool), u.length = K →
    xorBitVec u u = zeroBitVec K
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, a :: as, h => by
    simp only [List.length_cons] at h
    simp only [xorBitVec, zeroBitVec, xorBitVec_self k as (by omega)]
    cases a <;> rfl

theorem xorBitVec_eq_zero_iff : ∀ (K : Nat) {u v : List Bool},
    u.length = K → v.length = K → (xorBitVec u v = zeroBitVec K ↔ u = v)
  | 0, [], [], _, _ => by simp [xorBitVec, zeroBitVec]
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, _, _ :: _, _, h => by simp at h
  | k + 1, [], _, h, _ => by simp at h
  | k + 1, _, [], _, h => by simp at h
  | k + 1, a :: as, b :: bs, hu, hv => by
    simp only [List.length_cons] at hu hv
    simp only [xorBitVec, zeroBitVec, List.cons.injEq]
    rw [@xorBitVec_eq_zero_iff k as bs (by omega) (by omega)]
    constructor
    · rintro ⟨hab, rfl⟩
      refine ⟨?_, rfl⟩
      cases a <;> cases b <;> first | rfl | cases hab
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      cases a <;> rfl

theorem xorBitVec_cancel_left : ∀ {u v : List Bool},
    u.length = v.length → (xorBitVec u v = u ↔ v = zeroBitVec u.length)
  | [], [], _ => by simp [xorBitVec, zeroBitVec]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons] at h
    simp only [xorBitVec, zeroBitVec, List.length_cons, List.cons.injEq]
    rw [@xorBitVec_cancel_left as bs (by omega)]
    constructor
    · rintro ⟨hab, hbs⟩
      refine ⟨?_, hbs⟩
      cases a <;> cases b <;> first | rfl | cases hab
    · rintro ⟨rfl, hbs⟩
      refine ⟨?_, hbs⟩
      cases a <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem xorBitVec_comm : ∀ {u v : List Bool},
    u.length = v.length → xorBitVec u v = xorBitVec v u
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [List.length_cons] at h
    simp only [xorBitVec, List.cons.injEq]
    refine ⟨?_, @xorBitVec_comm as bs (by omega)⟩
    cases a <;> cases b <;> rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Remove the first occurrence of `b` using `DecidableEq`. -/
def eraseOne {α : Type} [DecidableEq α] (b : α) : List α → List α
  | [] => []
  | c :: tl => if c = b then tl else c :: eraseOne b tl

/-- Constructive enumeration of all ordered non-collinear (`𝔽₂`-linearly independent)
triples `(u, d, h)` in `(𝔽₂^K)^3`. -/
def nonCollinearTriples (K : Nat) : List (List Bool × List Bool × List Bool) :=
  let V := f2BitSpace K
  let z := zeroBitVec K
  let V1 := eraseOne z V
  V1.flatMap (fun u =>
    let V2 := eraseOne u V1
    V2.flatMap (fun d =>
      let V3 := eraseOne (xorBitVec u d) (eraseOne d V2)
      V3.map (fun h => (u, d, h))))

private theorem flatMap_const_length {α β : Type} (c : Nat) (f : α → List β) :
    ∀ (L : List α), (∀ x ∈ L, (f x).length = c) → (L.flatMap f).length = L.length * c
  | [], _ => by simp
  | a :: tl, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a List.mem_cons_self,
        flatMap_const_length c f tl (fun x hx => h x (List.mem_cons_of_mem a hx)),
        Nat.succ_mul, Nat.add_comm]

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {L : List α}, a ∈ L → (eraseOne a L).length = L.length - 1
  | [], h => by cases h
  | b :: tl, h => by
    by_cases hba : b = a
    · subst hba; simp [eraseOne]
    · have htl : a ∈ tl := by
        cases List.mem_cons.mp h with
        | inl heq => exact absurd heq.symm hba
        | inr hm => exact hm
      simp only [eraseOne, hba, ↓reduceIte]
      have ih := length_eraseOne_of_mem htl
      cases hlen : tl.length with
      | zero => cases List.eq_nil_of_length_eq_zero hlen; cases htl
      | succ m =>
        simp only [List.length_cons, ih, hlen]; omega

private theorem mem_eraseOne_of_ne_of_mem {α : Type} [DecidableEq α] {a b : α} :
    ∀ {L : List α}, a ≠ b → a ∈ L → a ∈ eraseOne b L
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
      | inr htl => exact List.mem_cons_of_mem c (mem_eraseOne_of_ne_of_mem hne htl)

private theorem mem_of_mem_eraseOne {α : Type} [DecidableEq α] {x b : α} :
    ∀ {L : List α}, x ∈ eraseOne b L → x ∈ L
  | [], h => by cases h
  | y :: ys, h => by
    by_cases hyb : y = b
    · subst hyb; simp only [eraseOne, ↓reduceIte] at h; exact List.mem_cons_of_mem y h
    · simp only [eraseOne, hyb, ↓reduceIte] at h
      cases List.mem_cons.mp h with
      | inl h1 => subst h1; exact List.mem_cons_self
      | inr h2 => exact List.mem_cons_of_mem y (mem_of_mem_eraseOne h2)

private theorem ne_of_mem_eraseOne_nodup {α : Type} [DecidableEq α] {a b : α} :
    ∀ {L : List α}, L.Nodup → a ∈ eraseOne b L → a ≠ b
  | [], _, h => by cases h
  | c :: tl, hnd, hmem => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, hnd_tl⟩
    by_cases hcb : c = b
    · subst hcb; simp only [eraseOne, ↓reduceIte] at hmem
      intro hab; subst hab; exact hnot hmem
    · simp only [eraseOne, hcb, ↓reduceIte] at hmem
      cases List.mem_cons.mp hmem with
      | inl hac => subst hac; exact hcb
      | inr htl => exact ne_of_mem_eraseOne_nodup hnd_tl htl

private theorem nodup_eraseOne {α : Type} [DecidableEq α] (b : α) :
    ∀ {L : List α}, L.Nodup → (eraseOne b L).Nodup
  | [], _ => nodup_nil
  | c :: tl, hnd => by
    rcases not_mem_and_nodup_of_nodup_cons hnd with ⟨hnot, hnd_tl⟩
    by_cases hcb : c = b
    · subst hcb; simp only [eraseOne, ↓reduceIte]; exact hnd_tl
    · simp only [eraseOne, hcb, ↓reduceIte]
      exact nodup_cons_of_not_mem (fun hm => hnot (mem_of_mem_eraseOne hm)) (nodup_eraseOne b hnd_tl)

/-- **Theorem 1.5(iii-a) (Exact Single-Subspace Non-Collinear Triple Count):** -/
theorem nonCollinearTriples_card (K : Nat) (hK : 2 ≤ K) :
    (nonCollinearTriples K).length = (2 ^ K - 1) * (2 ^ K - 2) * (2 ^ K - 4) := by
  unfold nonCollinearTriples
  dsimp only
  have h4_le : 4 ≤ 2 ^ K := by
    obtain ⟨r, rfl⟩ : ∃ r, K = 2 + r := ⟨K - 2, by omega⟩
    rw [Nat.pow_add]
    have hp := Nat.two_pow_pos r
    change 4 ≤ 4 * 2 ^ r
    omega
  have hz_mem : zeroBitVec K ∈ f2BitSpace K :=
    (mem_f2BitSpace_iff K (zeroBitVec K)).mpr (zeroBitVec_length K)
  have hV_len : (f2BitSpace K).length = 2 ^ K := f2BitSpace_length K
  have hV_nd : (f2BitSpace K).Nodup := f2BitSpace_nodup K
  have hV1_len : (eraseOne (zeroBitVec K) (f2BitSpace K)).length = 2 ^ K - 1 := by
    rw [length_eraseOne_of_mem hz_mem, hV_len]
  have hV1_nd : (eraseOne (zeroBitVec K) (f2BitSpace K)).Nodup :=
    nodup_eraseOne (zeroBitVec K) hV_nd
  rw [flatMap_const_length ((2 ^ K - 2) * (2 ^ K - 4)) _ (eraseOne (zeroBitVec K) (f2BitSpace K))]
  · rw [hV1_len, Nat.mul_assoc]
  · intro u hu1
    have hu_mem : u ∈ f2BitSpace K := mem_of_mem_eraseOne hu1
    have hu_len : u.length = K := (mem_f2BitSpace_iff K u).mp hu_mem
    have hu_nz : u ≠ zeroBitVec K := ne_of_mem_eraseOne_nodup hV_nd hu1
    have hV2_len : (eraseOne u (eraseOne (zeroBitVec K) (f2BitSpace K))).length = 2 ^ K - 2 := by
      rw [length_eraseOne_of_mem hu1, hV1_len]; omega
    have hV2_nd : (eraseOne u (eraseOne (zeroBitVec K) (f2BitSpace K))).Nodup :=
      nodup_eraseOne u hV1_nd
    rw [flatMap_const_length (2 ^ K - 4) _ (eraseOne u (eraseOne (zeroBitVec K) (f2BitSpace K)))]
    · rw [hV2_len]
    · intro d hd2
      have hd1 : d ∈ eraseOne (zeroBitVec K) (f2BitSpace K) := mem_of_mem_eraseOne hd2
      have hd_mem : d ∈ f2BitSpace K := mem_of_mem_eraseOne hd1
      have hd_len : d.length = K := (mem_f2BitSpace_iff K d).mp hd_mem
      have hd_nz : d ≠ zeroBitVec K := ne_of_mem_eraseOne_nodup hV_nd hd1
      have hdu : d ≠ u := ne_of_mem_eraseOne_nodup hV1_nd hd2
      have hw_len : (xorBitVec u d).length = K := by
        rw [xorBitVec_length (hu_len.trans hd_len.symm), hu_len]
      have hw_mem : xorBitVec u d ∈ f2BitSpace K := (mem_f2BitSpace_iff K _).mpr hw_len
      have hw_nz : xorBitVec u d ≠ zeroBitVec K := by
        intro hwz
        have heq := (xorBitVec_eq_zero_iff K hu_len hd_len).mp hwz
        exact hdu heq.symm
      have hw_ne_u : xorBitVec u d ≠ u := by
        intro hwu
        have hdz := (xorBitVec_cancel_left (hu_len.trans hd_len.symm)).mp hwu
        rw [hu_len] at hdz
        exact hd_nz hdz
      have hw_ne_d : xorBitVec u d ≠ d := by
        intro hwd
        rw [xorBitVec_comm (hu_len.trans hd_len.symm)] at hwd
        have huz := (xorBitVec_cancel_left (hd_len.trans hu_len.symm)).mp hwd
        rw [hd_len] at huz
        exact hu_nz huz
      have hw_in_V1 := mem_eraseOne_of_ne_of_mem hw_nz hw_mem
      have hw_in_V2 := mem_eraseOne_of_ne_of_mem hw_ne_u hw_in_V1
      have hw_in_V2d := mem_eraseOne_of_ne_of_mem hw_ne_d hw_in_V2
      rw [List.length_map, length_eraseOne_of_mem hw_in_V2d, length_eraseOne_of_mem hd2, hV2_len]
      omega

/-- **Theorem 1.5(iii-b) (Full Gabidulin Family `2^{4K}(2^K - 1)(2^K - 2)(2^K - 4)` & `7/3 m` Scaling):** -/
theorem gabidulin_family_total_triples_and_seven_thirds (K m : Nat)
    (hK : 3 ≤ K) (hm : m = 3 * K) :
    let N_sub := (2 ^ (2 * K)) * (2 ^ (2 * K))
    let T_one := (nonCollinearTriples K).length
    let T_tot := N_sub * T_one
    N_sub = 2 ^ (2 * m - 2 * K) ∧
    T_tot = 2 ^ (4 * K) * ((2 ^ K - 1) * (2 ^ K - 2) * (2 ^ K - 4)) ∧
    2 ^ (7 * m - 9) < T_tot ^ 3 ∧ T_tot ^ 3 < 2 ^ (7 * m) := by
  dsimp only
  have hK2 : 2 ≤ K := by omega
  have hcard := nonCollinearTriples_card K hK2
  have hN : 2 ^ (2 * K) * 2 ^ (2 * K) = 2 ^ (4 * K) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hexp_sub : 4 * K = 2 * m - 2 * K := by omega
  have h4_le_half : 4 ≤ 2 ^ (K - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, K - 1 = 2 + r := ⟨K - 3, by omega⟩
    rw [hr, Nat.pow_add]
    have hp := Nat.two_pow_pos r
    change 4 ≤ 4 * 2 ^ r
    omega
  have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
    have hk1 : K = (K - 1) + 1 := by omega
    conv => lhs; rw [hk1, Nat.pow_succ, Nat.mul_comm]
  have hlo1 : 2 ^ (K - 1) < 2 ^ K - 1 := by omega
  have hlo2 : 2 ^ (K - 1) < 2 ^ K - 2 := by omega
  have hlo3 : 2 ^ (K - 1) ≤ 2 ^ K - 4 := by omega
  have hhi1 : 2 ^ K - 1 < 2 ^ K := by omega
  have hhi2 : 2 ^ K - 2 < 2 ^ K := by omega
  have hhi3 : 2 ^ K - 4 < 2 ^ K := by omega
  have hprod_lo : 2 ^ (3 * K - 3) < (2 ^ K - 1) * (2 ^ K - 2) * (2 ^ K - 4) := by
    have hp12 : 2 ^ (K - 1) * 2 ^ (K - 1) < (2 ^ K - 1) * (2 ^ K - 2) :=
      Nat.mul_lt_mul_of_lt_of_le hlo1 (Nat.le_of_lt hlo2) (by omega)
    have hp123 : (2 ^ (K - 1) * 2 ^ (K - 1)) * 2 ^ (K - 1) <
        ((2 ^ K - 1) * (2 ^ K - 2)) * (2 ^ K - 4) :=
      Nat.mul_lt_mul_of_lt_of_le hp12 hlo3 (by omega)
    have hexp3 : (2 ^ (K - 1) * 2 ^ (K - 1)) * 2 ^ (K - 1) = 2 ^ (3 * K - 3) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hexp3] at hp123
    exact hp123
  have hprod_hi : (2 ^ K - 1) * (2 ^ K - 2) * (2 ^ K - 4) < 2 ^ (3 * K) := by
    have hp12 : (2 ^ K - 1) * (2 ^ K - 2) < 2 ^ K * 2 ^ K :=
      Nat.mul_lt_mul_of_lt_of_le hhi1 (Nat.le_of_lt hhi2) (Nat.two_pow_pos K)
    have hp123 : ((2 ^ K - 1) * (2 ^ K - 2)) * (2 ^ K - 4) < (2 ^ K * 2 ^ K) * 2 ^ K :=
      Nat.mul_lt_mul_of_lt_of_le hp12 (Nat.le_of_lt hhi3) (Nat.two_pow_pos K)
    have hexp3 : (2 ^ K * 2 ^ K) * 2 ^ K = 2 ^ (3 * K) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hexp3] at hp123
    exact hp123
  have hT_lo : 2 ^ (7 * K - 3) < (2 ^ (2 * K) * 2 ^ (2 * K)) * (nonCollinearTriples K).length := by
    rw [hN, hcard]
    have hm_lt := Nat.mul_lt_mul_of_pos_left hprod_lo (Nat.two_pow_pos (4 * K))
    have hexp7 : 2 ^ (4 * K) * 2 ^ (3 * K - 3) = 2 ^ (7 * K - 3) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hexp7] at hm_lt
    exact hm_lt
  have hT_hi : (2 ^ (2 * K) * 2 ^ (2 * K)) * (nonCollinearTriples K).length < 2 ^ (7 * K) := by
    rw [hN, hcard]
    have hm_lt := Nat.mul_lt_mul_of_pos_left hprod_hi (Nat.two_pow_pos (4 * K))
    have hexp7 : 2 ^ (4 * K) * 2 ^ (3 * K) = 2 ^ (7 * K) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hexp7] at hm_lt
    exact hm_lt
  have hcube_lt : ∀ {a b : Nat}, 0 < b → a < b → a ^ 3 < b ^ 3 := by
    intro a b hb hab
    have h2 : a * a < b * b := Nat.mul_lt_mul_of_lt_of_le hab (Nat.le_of_lt hab) hb
    have h3 : (a * a) * a < (b * b) * b := Nat.mul_lt_mul_of_lt_of_le h2 (Nat.le_of_lt hab) hb
    have ha3 : a ^ 3 = (a * a) * a := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    have hb3 : b ^ 3 = (b * b) * b := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    rw [ha3, hb3]; exact h3
  refine ⟨by rw [hN, hexp_sub], by rw [hN, hcard], ?_, ?_⟩
  · have hc := hcube_lt (Nat.lt_trans (Nat.two_pow_pos _) hT_lo) hT_lo
    have hp3 : (2 ^ (7 * K - 3)) ^ 3 = 2 ^ (7 * m - 9) := by
      rw [← Nat.pow_mul]; congr 1; omega
    rw [hp3] at hc; exact hc
  · have hc := hcube_lt (Nat.two_pow_pos (7 * K)) hT_hi
    have hp3 : (2 ^ (7 * K)) ^ 3 = 2 ^ (7 * m) := by
      rw [← Nat.pow_mul]; congr 1; omega
    rw [hp3] at hc; exact hc

end F2CriticalInit
