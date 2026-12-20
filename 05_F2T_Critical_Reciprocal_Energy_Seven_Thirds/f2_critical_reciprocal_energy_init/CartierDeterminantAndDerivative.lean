/-
  Module 2: CartierDeterminantAndDerivative.lean
  Pure-`Init` (zero-Mathlib) formalization of Section 2 (Lemma 2.3) and
  Section 5 (Theorem 1.3(i)) of `paper_f2_critical_reciprocal_energy.tex`:
  Cartier even-odd decomposition `f = f₀^2 + T f₁^2`, formal derivative
  `ker(d/dT) = 𝔽₂[T]^2`, multiplier equivariance of `M₂`, the `3 × 3`
  Cartier–Wronskian identity `D(u, δ, h)^2 = (u δ h (u + δ + h))'`, the
  universal quotient identity, and `D(u, δ, h) = 0 ↔ u δ h (u + δ + h) ∈ 𝔽₂[T]^2`.
-/

import Char2Decoupling

namespace F2CriticalInit

/-! ## 1. Cartier Even-Odd Split, Formal Squaring Coefficients, and Formal Derivative -/

def listEven : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b₀ :: _ :: tl => b₀ :: listEven tl

def listOdd : List Bool → List Bool
  | [] => []
  | [_] => []
  | _ :: b₁ :: tl => b₁ :: listOdd tl

def listSq : List Bool → List Bool
  | [] => []
  | b :: tl => b :: false :: listSq tl

def listDeriv : List Bool → List Bool
  | [] => []
  | [_] => []
  | _ :: b₁ :: tl => b₁ :: false :: listDeriv tl

private theorem listCoeff_listEven : ∀ (l : List Bool) (k : Nat),
    listCoeff (listEven l) k = listCoeff l (2 * k)
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: tl, k + 1 => by
    have h : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h]
    exact listCoeff_listEven tl k

private theorem listCoeff_listOdd : ∀ (l : List Bool) (k : Nat),
    listCoeff (listOdd l) k = listCoeff l (2 * k + 1)
  | [], _ => rfl
  | [_], 0 => rfl
  | [_], _ + 1 => rfl
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: tl, k + 1 => by
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h]
    exact listCoeff_listOdd tl k

private theorem listCoeff_listSq_even : ∀ (l : List Bool) (k : Nat),
    listCoeff (listSq l) (2 * k) = listCoeff l k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, k + 1 => by
    have h : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h]
    exact listCoeff_listSq_even tl k

private theorem listCoeff_listSq_odd : ∀ (l : List Bool) (k : Nat),
    listCoeff (listSq l) (2 * k + 1) = false
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, k + 1 => by
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h]
    exact listCoeff_listSq_odd tl k

private theorem listDeriv_eq_listSq_listOdd : ∀ l : List Bool,
    listDeriv l = listSq (listOdd l)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: tl => by
    simp only [listDeriv, listOdd, listSq, listDeriv_eq_listSq_listOdd tl]

def evenPart (f : F2Poly) : F2Poly := ofList (listEven f.coeffs)
def oddPart  (f : F2Poly) : F2Poly := ofList (listOdd f.coeffs)
def deriv    (f : F2Poly) : F2Poly := ofList (listDeriv f.coeffs)
def IsPolySquare (f : F2Poly) : Prop := ∃ s : F2Poly, f = pow s 2

@[simp] theorem coeff_evenPart (f : F2Poly) (k : Nat) :
    coeff (evenPart f) k = coeff f (2 * k) := by
  unfold evenPart; rw [coeff_ofList, listCoeff_listEven]; rfl

@[simp] theorem coeff_oddPart (f : F2Poly) (k : Nat) :
    coeff (oddPart f) k = coeff f (2 * k + 1) := by
  unfold oddPart; rw [coeff_ofList, listCoeff_listOdd]; rfl

private theorem ofList_cons_eq (b : Bool) (tl : List Bool) :
    ofList (b :: tl) = (if b then 1 else 0) + X * ofList tl := by
  apply ext_coeff; intro n
  rw [coeff_ofList, coeff_add, X_mul_eq_shiftX_one]
  cases n with
  | zero =>
    rw [coeff_shiftX_succ_zero]
    cases b <;> rfl
  | succ m =>
    rw [coeff_shiftX_succ_succ, coeff_shiftX_zero, coeff_ofList]
    cases b <;> simp [listCoeff]

private theorem ofList_listSq_eq_pow_two : ∀ (l : List Bool),
    ofList (listSq l) = pow (ofList l) 2
  | [] => rfl
  | b :: tl => by
    simp only [listSq]
    rw [ofList_cons_eq b (false :: listSq tl), ofList_cons_eq false (listSq tl)]
    have hf0 : (if false then (1 : F2Poly) else 0) = 0 := rfl
    rw [hf0, zero_add, ofList_cons_eq b tl, add_sq, mul_pow, ← ofList_listSq_eq_pow_two tl,
        pow_two X, ← mul_assoc X X]
    have hb : pow (if b then (1 : F2Poly) else 0) 2 = (if b then 1 else 0) := by
      cases b <;> rfl
    rw [hb]

theorem pow_two_eq_ofList_listSq (f : F2Poly) :
    pow f 2 = ofList (listSq f.coeffs) := by
  have h := ofList_listSq_eq_pow_two f.coeffs
  have hf : ofList f.coeffs = f := F2Poly.ext f.valid
  rw [hf] at h
  exact h.symm

@[simp] theorem coeff_sq_even (f : F2Poly) (k : Nat) :
    coeff (pow f 2) (2 * k) = coeff f k := by
  rw [pow_two_eq_ofList_listSq, coeff_ofList, listCoeff_listSq_even]; rfl

@[simp] theorem coeff_sq_odd (f : F2Poly) (k : Nat) :
    coeff (pow f 2) (2 * k + 1) = false := by
  rw [pow_two_eq_ofList_listSq, coeff_ofList, listCoeff_listSq_odd]

theorem sq_inj {a b : F2Poly} (h : pow a 2 = pow b 2) : a = b := by
  apply ext_coeff; intro k
  have hc := congrArg (fun p => coeff p (2 * k)) h
  simpa using hc

@[simp] theorem coeff_X_mul_zero (f : F2Poly) : coeff (X * f) 0 = false := by
  rw [X_mul_eq_shiftX_one, coeff_shiftX_succ_zero]

@[simp] theorem coeff_X_mul_succ (f : F2Poly) (m : Nat) :
    coeff (X * f) (m + 1) = coeff f m := by
  rw [X_mul_eq_shiftX_one, coeff_shiftX_succ_succ, coeff_shiftX_zero]

/-- Unique Cartier even-odd decomposition `f = f₀^2 + X * f₁^2`. -/
theorem cartier_decomp (f : F2Poly) :
    f = pow (evenPart f) 2 + X * pow (oddPart f) 2 := by
  apply ext_coeff; intro n
  have hdiv : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hdiv with hev | hodd
  · rw [hev, coeff_add, coeff_sq_even, coeff_evenPart]
    cases n / 2 with
    | zero => simp
    | succ m =>
      have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hm, coeff_X_mul_succ, coeff_sq_odd]
      simp
  · rw [hodd, coeff_add, coeff_sq_odd, coeff_X_mul_succ, coeff_sq_even, coeff_oddPart]
    simp

theorem cartier_unique {a₀ a₁ b₀ b₁ : F2Poly}
    (h : pow a₀ 2 + X * pow a₁ 2 = pow b₀ 2 + X * pow b₁ 2) :
    a₀ = b₀ ∧ a₁ = b₁ := by
  refine ⟨ext_coeff fun k => ?_, ext_coeff fun k => ?_⟩
  · have hc := congrArg (fun p => coeff p (2 * k)) h
    have hx : ∀ g : F2Poly, coeff (X * pow g 2) (2 * k) = false := by
      intro g
      cases k with
      | zero => exact coeff_X_mul_zero _
      | succ m =>
        have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hm, coeff_X_mul_succ, coeff_sq_odd]
    simp only [coeff_add, coeff_sq_even, hx] at hc
    simpa using hc
  · have hc := congrArg (fun p => coeff p (2 * k + 1)) h
    simp only [coeff_add, coeff_sq_odd, coeff_X_mul_succ, coeff_sq_even] at hc
    simpa using hc

@[simp] theorem evenPart_add (f g : F2Poly) :
    evenPart (f + g) = evenPart f + evenPart g := by
  apply ext_coeff; intro k; simp

@[simp] theorem oddPart_add (f g : F2Poly) :
    oddPart (f + g) = oddPart f + oddPart g := by
  apply ext_coeff; intro k; simp

/-- Helper four-term rearrangement in characteristic 2 (`(a + b) + (c + d)` permutations). -/
private theorem mul4_comm_inner (a b c d : F2Poly) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := mul_assoc _ _ _
    _ = a * ((b * c) * d) := by rw [← mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc _ _ _).symm

theorem evenPart_oddPart_mul (f g : F2Poly) :
    evenPart (f * g) = evenPart f * evenPart g + X * (oddPart f * oddPart g) ∧
    oddPart (f * g) = evenPart f * oddPart g + oddPart f * evenPart g := by
  apply cartier_unique
  rw [← cartier_decomp (f * g)]
  let f₀ := evenPart f; let f₁ := oddPart f
  let g₀ := evenPart g; let g₁ := oddPart g
  have hf := cartier_decomp f
  have hg := cartier_decomp g
  change f * g = pow (f₀ * g₀ + X * (f₁ * g₁)) 2 + X * pow (f₀ * g₁ + f₁ * g₀) 2
  calc f * g
      = (pow f₀ 2 + X * pow f₁ 2) * (pow g₀ 2 + X * pow g₁ 2) := by rw [← hf, ← hg]
    _ = (pow f₀ 2 * pow g₀ 2 + (X * pow f₁ 2) * (X * pow g₁ 2)) +
        (pow f₀ 2 * (X * pow g₁ 2) + (X * pow f₁ 2) * pow g₀ 2) := by
          rw [left_distrib, right_distrib, right_distrib]
          generalize pow f₀ 2 * pow g₀ 2 = A
          generalize (X * pow f₁ 2) * pow g₀ 2 = B
          generalize pow f₀ 2 * (X * pow g₁ 2) = C
          generalize (X * pow f₁ 2) * (X * pow g₁ 2) = D
          apply ext_coeff; intro n; simp only [coeff_add]
          cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> cases coeff D n <;> rfl
    _ = pow (f₀ * g₀ + X * (f₁ * g₁)) 2 + X * pow (f₀ * g₁ + f₁ * g₀) 2 := by
          rw [add_sq, add_sq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, left_distrib X]
          have t1 : (X * pow f₁ 2) * (X * pow g₁ 2) = pow X 2 * (pow f₁ 2 * pow g₁ 2) := by
            rw [pow_two X]; exact mul4_comm_inner X (pow f₁ 2) X (pow g₁ 2)
          have t2 : pow f₀ 2 * (X * pow g₁ 2) = X * (pow f₀ 2 * pow g₁ 2) := by
            rw [← mul_assoc, mul_comm (pow f₀ 2) X, mul_assoc]
          have t3 : (X * pow f₁ 2) * pow g₀ 2 = X * (pow f₁ 2 * pow g₀ 2) :=
            mul_assoc _ _ _
          rw [t1, t2, t3]

/-- **Lemma 2.3(i-a) (Formal Derivative Equals Square of Odd Cartier Component):** -/
theorem deriv_eq_oddPart_sq (f : F2Poly) :
    deriv f = pow (oddPart f) 2 := by
  apply ext_coeff; intro n
  have hdiv : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hdiv with hev | hodd
  · rw [hev, coeff_sq_even, coeff_oddPart]
    unfold deriv
    rw [coeff_ofList, listDeriv_eq_listSq_listOdd, listCoeff_listSq_even, listCoeff_listOdd]
    rfl
  · rw [hodd, coeff_sq_odd]
    unfold deriv
    rw [coeff_ofList, listDeriv_eq_listSq_listOdd, listCoeff_listSq_odd]

@[simp] theorem coeff_deriv_even (f : F2Poly) (k : Nat) :
    coeff (deriv f) (2 * k) = coeff f (2 * k + 1) := by
  rw [deriv_eq_oddPart_sq, coeff_sq_even, coeff_oddPart]

@[simp] theorem coeff_deriv_odd (f : F2Poly) (k : Nat) :
    coeff (deriv f) (2 * k + 1) = false := by
  rw [deriv_eq_oddPart_sq, coeff_sq_odd]

@[simp] theorem deriv_zero : deriv 0 = 0 := rfl
@[simp] theorem deriv_one  : deriv 1 = 0 := rfl
@[simp] theorem deriv_X    : deriv X = 1 := rfl

theorem deriv_add (f g : F2Poly) : deriv (f + g) = deriv f + deriv g := by
  rw [deriv_eq_oddPart_sq, deriv_eq_oddPart_sq, deriv_eq_oddPart_sq, oddPart_add, add_sq]

theorem deriv_sq (f : F2Poly) : deriv (pow f 2) = 0 := by
  apply ext_coeff; intro n
  have hdiv : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hdiv with hev | hodd
  · rw [hev, coeff_deriv_even, coeff_sq_odd, coeff_zero]
  · rw [hodd, coeff_deriv_odd, coeff_zero]

/-- **Lemma 2.3(i-b) (Formal Derivative Square Criterion `f' = 0 ↔ f ∈ 𝔽₂[T]^2`):** -/
theorem deriv_eq_zero_iff_isPolySquare (f : F2Poly) :
    deriv f = 0 ↔ IsPolySquare f := by
  constructor
  · intro hd
    refine ⟨evenPart f, ?_⟩
    have hsq : pow (oddPart f) 2 = 0 := by rw [← deriv_eq_oddPart_sq, hd]
    conv => lhs; rw [cartier_decomp f]
    rw [hsq, mul_zero, add_zero]
  · rintro ⟨s, rfl⟩
    exact deriv_sq s

/-- Leibniz product rule for the formal derivative over `𝔽₂[T]`. -/
theorem deriv_mul (f g : F2Poly) :
    deriv (f * g) = deriv f * g + f * deriv g := by
  rw [deriv_eq_oddPart_sq (f * g), (evenPart_oddPart_mul f g).2, add_sq,
      mul_pow, mul_pow, deriv_eq_oddPart_sq f, deriv_eq_oddPart_sq g]
  let f₀ := evenPart f; let f₁ := oddPart f
  let g₀ := evenPart g; let g₁ := oddPart g
  have hf : f = pow f₀ 2 + X * pow f₁ 2 := cartier_decomp f
  have hg : g = pow g₀ 2 + X * pow g₁ 2 := cartier_decomp g
  have rhs_eq : pow f₁ 2 * g + f * pow g₁ 2 = pow f₀ 2 * pow g₁ 2 + pow f₁ 2 * pow g₀ 2 := by
    calc pow f₁ 2 * g + f * pow g₁ 2
        = pow f₁ 2 * (pow g₀ 2 + X * pow g₁ 2) + (pow f₀ 2 + X * pow f₁ 2) * pow g₁ 2 := by
            rw [← hg, ← hf]
      _ = (pow f₁ 2 * pow g₀ 2 + pow f₁ 2 * (X * pow g₁ 2)) +
          (pow f₀ 2 * pow g₁ 2 + (X * pow f₁ 2) * pow g₁ 2) := by
            rw [left_distrib, right_distrib]
      _ = pow f₀ 2 * pow g₁ 2 + pow f₁ 2 * pow g₀ 2 := by
            have hx : pow f₁ 2 * (X * pow g₁ 2) = (X * pow f₁ 2) * pow g₁ 2 := by
              rw [← mul_assoc, mul_comm (pow f₁ 2) X]
            rw [hx]
            generalize pow f₁ 2 * pow g₀ 2 = A
            generalize (X * pow f₁ 2) * pow g₁ 2 = B
            generalize pow f₀ 2 * pow g₁ 2 = C
            apply ext_coeff; intro n; simp only [coeff_add]
            cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> rfl
  exact rhs_eq.symm

/-! ## 2. `2 × 2` Cartier Minors, `3 × 3` Cartier Determinant, and Wronskian Identities -/

def cartierMinor2 (u d : F2Poly) : F2Poly :=
  oddPart d * evenPart u + evenPart d * oddPart u

def cartierMinor0 (u d : F2Poly) : F2Poly :=
  oddPart d * u + oddPart u * d

def cartierMinor1 (u d : F2Poly) : F2Poly :=
  evenPart d * u + evenPart u * d

def cartierDet3 (u d h : F2Poly) : F2Poly :=
  cartierMinor2 u d * h + cartierMinor0 u d * evenPart h + cartierMinor1 u d * oddPart h

@[simp] theorem cartierMinor2_self (u : F2Poly) : cartierMinor2 u u = 0 := by
  unfold cartierMinor2
  rw [mul_comm (oddPart u) (evenPart u), add_self_eq_zero]

theorem cartierMinor2_comm (u d : F2Poly) : cartierMinor2 u d = cartierMinor2 d u := by
  unfold cartierMinor2
  rw [mul_comm (oddPart d) (evenPart u), mul_comm (evenPart d) (oddPart u), add_comm]

/-- **Lemma 2.3(iii-a) (Multiplier Equivariance of `M₂`):** -/
theorem cartierMinor2_mul_left (c u d : F2Poly) :
    cartierMinor2 (c * u) (c * d) = c * cartierMinor2 u d := by
  unfold cartierMinor2
  rw [(evenPart_oddPart_mul c u).1, (evenPart_oddPart_mul c u).2,
      (evenPart_oddPart_mul c d).1, (evenPart_oddPart_mul c d).2]
  let c₀ := evenPart c; let c₁ := oddPart c
  let u₀ := evenPart u; let u₁ := oddPart u
  let d₀ := evenPart d; let d₁ := oddPart d
  have hc : c = pow c₀ 2 + X * pow c₁ 2 := cartier_decomp c
  change (c₀ * d₁ + c₁ * d₀) * (c₀ * u₀ + X * (c₁ * u₁)) +
         (c₀ * d₀ + X * (c₁ * d₁)) * (c₀ * u₁ + c₁ * u₀) =
         c * (d₁ * u₀ + d₀ * u₁)
  rw [left_distrib, left_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
  have a1 : (c₀ * d₁) * (c₀ * u₀) = pow c₀ 2 * (d₁ * u₀) := by
    rw [pow_two]; exact mul4_comm_inner c₀ d₁ c₀ u₀
  have a2 : (c₁ * d₀) * (c₀ * u₀) = (c₀ * c₁) * (d₀ * u₀) := by
    rw [mul4_comm_inner c₁ d₀ c₀ u₀, mul_comm c₁ c₀]
  have a3 : (c₀ * d₁) * (X * (c₁ * u₁)) = X * ((c₀ * c₁) * (d₁ * u₁)) := by
    calc (c₀ * d₁) * (X * (c₁ * u₁))
        = ((c₀ * d₁) * X) * (c₁ * u₁) := (mul_assoc _ _ _).symm
      _ = (X * (c₀ * d₁)) * (c₁ * u₁) := by rw [mul_comm (c₀ * d₁) X]
      _ = X * ((c₀ * d₁) * (c₁ * u₁)) := mul_assoc _ _ _
      _ = X * ((c₀ * c₁) * (d₁ * u₁)) := by rw [mul4_comm_inner c₀ d₁ c₁ u₁]
  have a4 : (c₁ * d₀) * (X * (c₁ * u₁)) = (X * pow c₁ 2) * (d₀ * u₁) := by
    rw [pow_two]
    calc (c₁ * d₀) * (X * (c₁ * u₁))
        = ((c₁ * d₀) * X) * (c₁ * u₁) := (mul_assoc _ _ _).symm
      _ = (X * (c₁ * d₀)) * (c₁ * u₁) := by rw [mul_comm (c₁ * d₀) X]
      _ = X * ((c₁ * d₀) * (c₁ * u₁)) := mul_assoc _ _ _
      _ = X * ((c₁ * c₁) * (d₀ * u₁)) := by rw [mul4_comm_inner c₁ d₀ c₁ u₁]
      _ = (X * (c₁ * c₁)) * (d₀ * u₁) := (mul_assoc _ _ _).symm
  have b1 : (c₀ * d₀) * (c₀ * u₁) = pow c₀ 2 * (d₀ * u₁) := by
    rw [pow_two]; exact mul4_comm_inner c₀ d₀ c₀ u₁
  have b2 : (X * (c₁ * d₁)) * (c₀ * u₁) = X * ((c₀ * c₁) * (d₁ * u₁)) := by
    rw [mul_assoc X (c₁ * d₁) (c₀ * u₁), mul4_comm_inner c₁ d₁ c₀ u₁, mul_comm c₁ c₀]
  have b3 : (c₀ * d₀) * (c₁ * u₀) = (c₀ * c₁) * (d₀ * u₀) :=
    mul4_comm_inner c₀ d₀ c₁ u₀
  have b4 : (X * (c₁ * d₁)) * (c₁ * u₀) = (X * pow c₁ 2) * (d₁ * u₀) := by
    rw [pow_two, mul_assoc X (c₁ * d₁) (c₁ * u₀), mul4_comm_inner c₁ d₁ c₁ u₀, ← mul_assoc X]
  rw [a1, a2, a3, a4, b1, b2, b3, b4]
  have rhs : c * (d₁ * u₀ + d₀ * u₁) =
      (pow c₀ 2 * (d₁ * u₀) + (X * pow c₁ 2) * (d₁ * u₀)) +
      (pow c₀ 2 * (d₀ * u₁) + (X * pow c₁ 2) * (d₀ * u₁)) := by
    calc c * (d₁ * u₀ + d₀ * u₁)
        = (pow c₀ 2 + X * pow c₁ 2) * (d₁ * u₀ + d₀ * u₁) := by rw [← hc]
      _ = (pow c₀ 2 + X * pow c₁ 2) * (d₁ * u₀) +
          (pow c₀ 2 + X * pow c₁ 2) * (d₀ * u₁) := left_distrib _ _ _
      _ = _ := by rw [right_distrib, right_distrib]
  rw [rhs]
  generalize pow c₀ 2 * (d₁ * u₀) = A
  generalize (c₀ * c₁) * (d₀ * u₀) = B
  generalize X * ((c₀ * c₁) * (d₁ * u₁)) = C
  generalize (X * pow c₁ 2) * (d₀ * u₁) = D
  generalize pow c₀ 2 * (d₀ * u₁) = E
  generalize (X * pow c₁ 2) * (d₁ * u₀) = F
  apply ext_coeff; intro n; simp only [coeff_add]
  cases coeff A n <;> cases coeff B n <;> cases coeff C n <;>
    cases coeff D n <;> cases coeff E n <;> cases coeff F n <;> rfl

/-- **Lemma 2.3(iii-b) & Theorem 1.3(i-a) (Cartier–Wronskian Polynomial Identity):** -/
theorem cartierDet3_sq_eq_deriv_prod4 (u d h : F2Poly) :
    pow (cartierDet3 u d h) 2 =
      deriv d * (u * h * (u + d + h)) + d * deriv (u * h * (u + d + h)) ∧
    pow (cartierDet3 u d h) 2 = deriv (u * d * h * (u + d + h)) := by
  have hleib : deriv d * (u * h * (u + d + h)) + d * deriv (u * h * (u + d + h)) =
      deriv (u * d * h * (u + d + h)) := by
    have hp : u * d * h * (u + d + h) = d * (u * h * (u + d + h)) := by
      calc ((u * d) * h) * (u + d + h)
          = ((d * u) * h) * (u + d + h) := by rw [mul_comm u d]
        _ = (d * (u * h)) * (u + d + h) := by rw [mul_assoc d u h]
        _ = d * ((u * h) * (u + d + h)) := mul_assoc _ _ _
    rw [hp, deriv_mul d (u * h * (u + d + h))]
  suffices hmain : pow (cartierDet3 u d h) 2 = deriv (u * d * h * (u + d + h)) by
    exact ⟨hmain.trans hleib.symm, hmain⟩
  have hprod4 : u * d * h * (u + d + h) = (d * pow u 2 + u * pow d 2) * h + (u * d) * pow h 2 := by
    rw [pow_two u, pow_two d, pow_two h]
    have hsplit : u + d + h = (u + d) + h := rfl
    rw [hsplit, left_distrib (u * d * h) (u + d) h]
    have t2 : (u * d * h) * h = (u * d) * (h * h) := mul_assoc (u * d) h h
    have t1 : (u * d * h) * (u + d) = (d * (u * u) + u * (d * d)) * h := by
      calc ((u * d) * h) * (u + d)
          = (u * d) * (h * (u + d)) := mul_assoc _ _ _
        _ = (u * d) * ((u + d) * h) := by rw [mul_comm h (u + d)]
        _ = ((u * d) * (u + d)) * h := (mul_assoc _ _ _).symm
        _ = ((u * d) * u + (u * d) * d) * h := by rw [left_distrib]
        _ = (d * (u * u) + u * (d * d)) * h := by
              rw [mul_comm u d, mul_assoc d u u, mul_comm d u, mul_assoc u d d]
    rw [t1, t2]
  have hm2 : deriv (u * d) = pow (cartierMinor2 u d) 2 := by
    unfold cartierMinor2
    rw [add_sq, mul_pow, mul_pow, deriv_mul, deriv_eq_oddPart_sq u, deriv_eq_oddPart_sq d]
    let u₀ := evenPart u; let u₁ := oddPart u
    let d₀ := evenPart d; let d₁ := oddPart d
    have hu : u = pow u₀ 2 + X * pow u₁ 2 := cartier_decomp u
    have hd : d = pow d₀ 2 + X * pow d₁ 2 := cartier_decomp d
    change pow u₁ 2 * d + u * pow d₁ 2 = pow d₁ 2 * pow u₀ 2 + pow d₀ 2 * pow u₁ 2
    calc pow u₁ 2 * d + u * pow d₁ 2
        = pow u₁ 2 * (pow d₀ 2 + X * pow d₁ 2) + (pow u₀ 2 + X * pow u₁ 2) * pow d₁ 2 := by
            rw [← hd, ← hu]
      _ = (pow d₀ 2 * pow u₁ 2 + pow u₁ 2 * (X * pow d₁ 2)) +
          (pow d₁ 2 * pow u₀ 2 + (X * pow u₁ 2) * pow d₁ 2) := by
            rw [left_distrib, right_distrib, mul_comm (pow u₁ 2) (pow d₀ 2),
                mul_comm (pow u₀ 2) (pow d₁ 2)]
      _ = pow d₁ 2 * pow u₀ 2 + pow d₀ 2 * pow u₁ 2 := by
            have hx : pow u₁ 2 * (X * pow d₁ 2) = (X * pow u₁ 2) * pow d₁ 2 := by
              rw [← mul_assoc, mul_comm (pow u₁ 2) X]
            rw [hx]
            generalize pow d₀ 2 * pow u₁ 2 = A
            generalize (X * pow u₁ 2) * pow d₁ 2 = B
            generalize pow d₁ 2 * pow u₀ 2 = C
            apply ext_coeff; intro n; simp only [coeff_add]
            cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> rfl
  have hm0 : deriv (d * pow u 2 + u * pow d 2) = pow (cartierMinor0 u d) 2 := by
    unfold cartierMinor0
    rw [add_sq, mul_pow, mul_pow, deriv_add, deriv_mul, deriv_mul,
        deriv_sq u, deriv_sq d, mul_zero, mul_zero, add_zero, add_zero,
        deriv_eq_oddPart_sq d, deriv_eq_oddPart_sq u]
  have hm01 : X * pow (cartierMinor0 u d) 2 + pow (cartierMinor1 u d) 2 =
      d * pow u 2 + u * pow d 2 := by
    unfold cartierMinor0 cartierMinor1
    rw [add_sq, add_sq, mul_pow, mul_pow, mul_pow, mul_pow, left_distrib X]
    let u₀ := evenPart u; let u₁ := oddPart u
    let d₀ := evenPart d; let d₁ := oddPart d
    have hu : u = pow u₀ 2 + X * pow u₁ 2 := cartier_decomp u
    have hd : d = pow d₀ 2 + X * pow d₁ 2 := cartier_decomp d
    have t1 : X * (pow d₁ 2 * pow u 2) = (X * pow d₁ 2) * pow u 2 := (mul_assoc _ _ _).symm
    have t2 : X * (pow u₁ 2 * pow d 2) = (X * pow u₁ 2) * pow d 2 := (mul_assoc _ _ _).symm
    rw [t1, t2]
    have s1 : (X * pow d₁ 2) * pow u 2 + pow d₀ 2 * pow u 2 = d * pow u 2 := by
      rw [← right_distrib, add_comm (X * pow d₁ 2) (pow d₀ 2)]
      exact congrArg (· * pow u 2) hd.symm
    have s2 : (X * pow u₁ 2) * pow d 2 + pow u₀ 2 * pow d 2 = u * pow d 2 := by
      rw [← right_distrib, add_comm (X * pow u₁ 2) (pow u₀ 2)]
      exact congrArg (· * pow d 2) hu.symm
    rw [← s1, ← s2]
    generalize (X * pow d₁ 2) * pow u 2 = A
    generalize (X * pow u₁ 2) * pow d 2 = B
    generalize pow d₀ 2 * pow u 2 = C
    generalize pow u₀ 2 * pow d 2 = D
    apply ext_coeff; intro n; simp only [coeff_add]
    cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> cases coeff D n <;> rfl
  rw [hprod4, deriv_add, deriv_mul, deriv_mul, deriv_sq h, mul_zero, add_zero, hm2, hm0]
  unfold cartierDet3
  rw [add_sq, add_sq, mul_pow, mul_pow, mul_pow, deriv_eq_oddPart_sq h]
  let M₂ := pow (cartierMinor2 u d) 2
  let M₀ := pow (cartierMinor0 u d) 2
  let M₁ := pow (cartierMinor1 u d) 2
  let h₀ := pow (evenPart h) 2
  let h₁ := pow (oddPart h) 2
  have hh : M₀ * h = M₀ * h₀ + (X * M₀) * h₁ := by
    calc M₀ * h
        = M₀ * (h₀ + X * h₁) := congrArg (M₀ * ·) (cartier_decomp h)
      _ = M₀ * h₀ + M₀ * (X * h₁) := left_distrib _ _ _
      _ = M₀ * h₀ + (X * M₀) * h₁ := by rw [← mul_assoc M₀ X h₁, mul_comm M₀ X]
  rw [← hm01, hh, right_distrib (X * M₀) M₁ h₁]
  change (M₂ * pow h 2 + M₀ * h₀) + M₁ * h₁ =
         ((M₀ * h₀ + (X * M₀) * h₁) + ((X * M₀) * h₁ + M₁ * h₁)) + M₂ * pow h 2
  generalize M₂ * pow h 2 = A
  generalize M₀ * h₀ = B
  generalize (X * M₀) * h₁ = C
  generalize M₁ * h₁ = D
  apply ext_coeff; intro n; simp only [coeff_add]
  cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> cases coeff D n <;> rfl

/-- **Lemma 2.3(iii-c) (Universal Quotient Identity):** -/
theorem cartier_universal_quotient_identity {M x₁ u d h k : F2Poly}
    (heq : d * pow x₁ 2 + u * h * (u + d + h) = k * M) :
    pow (cartierDet3 u d h) 2 + d * k * deriv M =
      (deriv d * k + d * deriv k) * M := by
  have h1 := (cartierDet3_sq_eq_deriv_prod4 u d h).1
  have hR : u * h * (u + d + h) = d * pow x₁ 2 + k * M := by
    calc u * h * (u + d + h)
        = d * pow x₁ 2 + (d * pow x₁ 2 + u * h * (u + d + h)) := (add_cancel_left _ _).symm
      _ = d * pow x₁ 2 + k * M := by rw [heq]
  have hdR : deriv (u * h * (u + d + h)) = deriv d * pow x₁ 2 + (deriv k * M + k * deriv M) := by
    rw [hR, deriv_add, deriv_mul, deriv_sq x₁, mul_zero, add_zero, deriv_mul]
  rw [h1, hdR, hR, left_distrib (deriv d), left_distrib d, left_distrib d,
      right_distrib (deriv d * k) (d * deriv k) M]
  have t1 : deriv d * (d * pow x₁ 2) = d * (deriv d * pow x₁ 2) := by
    rw [← mul_assoc, mul_comm (deriv d) d, mul_assoc]
  have t2 : deriv d * (k * M) = (deriv d * k) * M := (mul_assoc _ _ _).symm
  have t3 : d * (deriv k * M) = (d * deriv k) * M := (mul_assoc _ _ _).symm
  have t4 : d * (k * deriv M) = (d * k) * deriv M := (mul_assoc _ _ _).symm
  rw [t1, t2, t3, t4]
  generalize d * (deriv d * pow x₁ 2) = A
  generalize (deriv d * k) * M = B
  generalize (d * deriv k) * M = C
  generalize (d * k) * deriv M = D
  apply ext_coeff; intro n; simp only [coeff_add]
  cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> cases coeff D n <;> rfl

/-- **Theorem 1.3(i-b) (Universal Zero-Determinant Square-Product Equivalence):** -/
theorem cartierDet3_eq_zero_iff_isPolySquare (u d h : F2Poly) :
    cartierDet3 u d h = 0 ↔ IsPolySquare (u * d * h * (u + d + h)) := by
  rw [← deriv_eq_zero_iff_isPolySquare, ← (cartierDet3_sq_eq_deriv_prod4 u d h).2]
  constructor
  · intro hz; rw [hz, pow_two, zero_mul]
  · intro hsq
    have : pow (cartierDet3 u d h) 2 = pow 0 2 := by simpa [pow_two] using hsq
    exact sq_inj this

end F2CriticalInit
