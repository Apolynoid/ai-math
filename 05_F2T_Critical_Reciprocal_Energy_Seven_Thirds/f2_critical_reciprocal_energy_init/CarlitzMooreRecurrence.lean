/-
  Module 4: CarlitzMooreRecurrence.lean
  Pure-`Init` (zero-Mathlib) formalization of Section 4 (Lemma 4.1, Theorem 1.2(i))
  and Section 6 (Proposition 1.4(i)) of `paper_f2_critical_reciprocal_energy.tex`:
  Carlitz–Moore `2s`-shift coefficients `A_{k, i}(T)`, triangularity, unit diagonal,
  exact degree `(i - k) 2^k`, Frobenius-difference recurrence
  `A_{k, i}^2 + A_{k, i} = (T^{2^{k+1}} + T) A_{k+1, i}`, universal Cartier
  `T^4 + T` parity collapse, outer `3`-shift proportionality, finite GCD-stratified
  Padé geometric sum inequalities, and the quotient determinant decomposition.
-/

import CartierDeterminantAndDerivative

namespace F2CriticalInit

/-! ## 1. Helper Degree Lemma for Distinct-Degree Sums -/

theorem ne_zero_and_natDeg_add_of_lt {a b : F2Poly}
    (_ha : a ≠ 0) (hb : b ≠ 0) (hlt : natDeg a < natDeg b) :
    a + b ≠ 0 ∧ natDeg (a + b) = natDeg b := by
  have hbl := length_eq_natDeg_succ hb
  have hal : a.coeffs.length ≤ natDeg b := by
    by_cases haz : a = 0
    · rw [haz]; exact Nat.zero_le _
    · rw [length_eq_natDeg_succ haz]; omega
  have hlead : coeff (a + b) (natDeg b) = true := by
    rw [coeff_add, coeff_eq_false_of_gt_natDeg a hal, coeff_natDeg_eq_true hb]
    rfl
  have htop : ∀ n, natDeg b < n → coeff (a + b) n = false := by
    intro n hn
    rw [coeff_add,
        coeff_eq_false_of_gt_natDeg a (by omega),
        coeff_eq_false_of_gt_natDeg b (by omega)]
    rfl
  have hlen := length_eq_succ_of_lead (a + b) (natDeg b) hlead htop
  have hne : a + b ≠ 0 := by intro hz; rw [hz] at hlen; cases hlen
  exact ⟨hne, natDeg_eq_of_length hlen⟩

/-! ## 2. Carlitz–Moore `2s`-Shift Polynomials `A_{k, i}(T)` -/

/-- Carlitz–Moore `2s`-shift coefficient `A_{k, i}(T) ∈ 𝔽₂[T]`. -/
def carlitzMooreCoeff : Nat → Nat → F2Poly
  | 0,     i     => pow X i
  | _ + 1, 0     => 0
  | k + 1, i + 1 => carlitzMooreCoeff k i + shiftX (2 ^ (k + 1)) (carlitzMooreCoeff (k + 1) i)

private theorem cm_eq_zero_of_lt : ∀ (k i : Nat), i < k → carlitzMooreCoeff k i = 0
  | 0, _, h => by omega
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => by
    simp only [carlitzMooreCoeff]
    rw [cm_eq_zero_of_lt k i (by omega),
        cm_eq_zero_of_lt (k + 1) i (by omega),
        shiftX_zero_poly, add_zero]

private theorem cm_diag : ∀ k : Nat, carlitzMooreCoeff k k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [carlitzMooreCoeff]
    rw [cm_diag k, cm_eq_zero_of_lt (k + 1) k (by omega), shiftX_zero_poly, add_zero]

private theorem cm_ne_zero_and_deg : ∀ (k i : Nat), k ≤ i →
    carlitzMooreCoeff k i ≠ 0 ∧ natDeg (carlitzMooreCoeff k i) = (i - k) * (2 ^ k)
  | 0, i, _ => by
    simp only [carlitzMooreCoeff, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
    exact ⟨pow_X_ne_zero i, natDeg_pow_X i⟩
  | k + 1, 0, h => by omega
  | k + 1, i + 1, h => by
    by_cases heq : k = i
    · subst heq
      rw [cm_diag (k + 1), Nat.sub_self, Nat.zero_mul]
      exact ⟨one_ne_zero, natDeg_one⟩
    · have hlt_ki : k < i := by omega
      have hle1 : k ≤ i := by omega
      have hle2 : k + 1 ≤ i := by omega
      rcases cm_ne_zero_and_deg k i hle1 with ⟨hne1, hdeg1⟩
      rcases cm_ne_zero_and_deg (k + 1) i hle2 with ⟨hne2, hdeg2⟩
      let B := shiftX (2 ^ (k + 1)) (carlitzMooreCoeff (k + 1) i)
      have hB_ne : B ≠ 0 := by
        dsimp [B]; rw [shiftX_eq_pow_X_mul]
        exact mul_ne_zero (pow_X_ne_zero _) hne2
      have hB_deg : natDeg B = (i - k) * (2 ^ (k + 1)) := by
        dsimp [B]
        rw [natDeg_shiftX hne2, hdeg2]
        have hsub : 1 + (i - (k + 1)) = i - k := by omega
        calc 2 ^ (k + 1) + (i - (k + 1)) * 2 ^ (k + 1)
            = 1 * 2 ^ (k + 1) + (i - (k + 1)) * 2 ^ (k + 1) := by rw [Nat.one_mul]
          _ = (1 + (i - (k + 1))) * 2 ^ (k + 1) := (Nat.add_mul _ _ _).symm
          _ = (i - k) * 2 ^ (k + 1) := by rw [hsub]
      have hdeg_lt : natDeg (carlitzMooreCoeff k i) < natDeg B := by
        rw [hdeg1, hB_deg, Nat.pow_succ]
        have hpos1 : 0 < i - k := by omega
        have hpos2 : 0 < 2 ^ k := Nat.two_pow_pos k
        have hprod_pos : 0 < (i - k) * 2 ^ k := Nat.mul_pos hpos1 hpos2
        calc (i - k) * 2 ^ k < (i - k) * 2 ^ k + (i - k) * 2 ^ k := by omega
          _ = (i - k) * (2 ^ k * 2) := by rw [← Nat.mul_assoc, ← Nat.mul_two, Nat.mul_assoc]
      rcases ne_zero_and_natDeg_add_of_lt hne1 hB_ne hdeg_lt with ⟨hsum_ne, hsum_deg⟩
      simp only [carlitzMooreCoeff]
      have hsub2 : i + 1 - (k + 1) = i - k := by omega
      rw [hsub2]
      exact ⟨hsum_ne, hsum_deg.trans hB_deg⟩

/-- **Lemma 4.1(i-a) (Triangularity, Unit Diagonal, and Exact Degree):** -/
theorem carlitzMooreCoeff_structure :
    (∀ k i : Nat, i < k → carlitzMooreCoeff k i = 0) ∧
    (∀ k : Nat, carlitzMooreCoeff k k = 1) ∧
    (∀ k i : Nat, k ≤ i → natDeg (carlitzMooreCoeff k i) = (i - k) * (2 ^ k)) :=
  ⟨cm_eq_zero_of_lt, cm_diag, fun k i h => (cm_ne_zero_and_deg k i h).2⟩

/-- Dual top-factor recurrence `A_{k+1, i+1}(T) + T A_{k+1, i}(T) = A_{k, i}(T)^2`. -/
private theorem cm_top_recurrence : ∀ (k i : Nat),
    carlitzMooreCoeff (k + 1) (i + 1) + X * carlitzMooreCoeff (k + 1) i =
      pow (carlitzMooreCoeff k i) 2
  | 0, 0 => by
    simp only [carlitzMooreCoeff, shiftX_zero_poly, add_zero, mul_zero, pow_zero]
    rfl
  | 0, i + 1 => by
    have ih := cm_top_recurrence 0 i
    have hdef1 : carlitzMooreCoeff 1 (i + 2) =
        pow X (i + 1) + pow X 2 * carlitzMooreCoeff 1 (i + 1) := by
      simp only [carlitzMooreCoeff, shiftX_eq_pow_X_mul]
    have hdef2 : carlitzMooreCoeff 1 (i + 1) =
        pow X i + pow X 2 * carlitzMooreCoeff 1 i := by
      simp only [carlitzMooreCoeff, shiftX_eq_pow_X_mul]
    rw [hdef1]
    have hx : X * carlitzMooreCoeff 1 (i + 1) =
        pow X (i + 1) + pow X 2 * (X * carlitzMooreCoeff 1 i) := by
      conv => lhs; rw [hdef2]
      rw [left_distrib, ← mul_assoc X (pow X 2), mul_comm X (pow X 2), mul_assoc]
      rfl
    rw [hx]
    have hsum : (pow X (i + 1) + pow X 2 * carlitzMooreCoeff 1 (i + 1)) +
        (pow X (i + 1) + pow X 2 * (X * carlitzMooreCoeff 1 i)) =
        pow X 2 * (carlitzMooreCoeff 1 (i + 1) + X * carlitzMooreCoeff 1 i) := by
      rw [left_distrib]
      generalize pow X (i + 1) = A
      generalize pow X 2 * carlitzMooreCoeff 1 (i + 1) = B
      generalize pow X 2 * (X * carlitzMooreCoeff 1 i) = C
      apply ext_coeff; intro n; simp only [coeff_add]
      cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> rfl
    rw [hsum, ih]
    simp only [carlitzMooreCoeff]
    rw [pow_succ X i, mul_pow]
  | k + 1, 0 => by
    simp only [carlitzMooreCoeff, shiftX_zero_poly, add_zero, mul_zero]
    rfl
  | k + 1, i + 1 => by
    have ih_k := cm_top_recurrence k i
    have ih_i := cm_top_recurrence (k + 1) i
    have hdef1 : carlitzMooreCoeff (k + 2) (i + 2) =
        carlitzMooreCoeff (k + 1) (i + 1) +
        pow X (2 ^ (k + 2)) * carlitzMooreCoeff (k + 2) (i + 1) := by
      simp only [carlitzMooreCoeff, shiftX_eq_pow_X_mul]
    have hdef2 : carlitzMooreCoeff (k + 2) (i + 1) =
        carlitzMooreCoeff (k + 1) i +
        pow X (2 ^ (k + 2)) * carlitzMooreCoeff (k + 2) i := by
      simp only [carlitzMooreCoeff, shiftX_eq_pow_X_mul]
    rw [hdef1]
    have hx : X * carlitzMooreCoeff (k + 2) (i + 1) =
        X * carlitzMooreCoeff (k + 1) i +
        pow X (2 ^ (k + 2)) * (X * carlitzMooreCoeff (k + 2) i) := by
      conv => lhs; rw [hdef2]
      rw [left_distrib, ← mul_assoc, mul_comm X (pow X (2 ^ (k + 2))), mul_assoc]
    rw [hx]
    have hrearr :
        (carlitzMooreCoeff (k + 1) (i + 1) + pow X (2 ^ (k + 2)) * carlitzMooreCoeff (k + 2) (i + 1)) +
        (X * carlitzMooreCoeff (k + 1) i + pow X (2 ^ (k + 2)) * (X * carlitzMooreCoeff (k + 2) i)) =
        (carlitzMooreCoeff (k + 1) (i + 1) + X * carlitzMooreCoeff (k + 1) i) +
        pow X (2 ^ (k + 2)) * (carlitzMooreCoeff (k + 2) (i + 1) + X * carlitzMooreCoeff (k + 2) i) := by
      rw [left_distrib]
      apply ext_coeff; intro n; simp only [coeff_add]
      cases coeff (carlitzMooreCoeff (k + 1) (i + 1)) n <;>
        cases coeff (pow X (2 ^ (k + 2)) * carlitzMooreCoeff (k + 2) (i + 1)) n <;>
        cases coeff (X * carlitzMooreCoeff (k + 1) i) n <;>
        cases coeff (pow X (2 ^ (k + 2)) * (X * carlitzMooreCoeff (k + 2) i)) n <;> rfl
    rw [hrearr, ih_k, ih_i]
    have hpowX : pow X (2 ^ (k + 2)) = pow (pow X (2 ^ (k + 1))) 2 := by
      have hexp : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      rw [hexp, pow_add, pow_two]
    rw [hpowX, ← mul_pow, ← add_sq]
    simp only [carlitzMooreCoeff, shiftX_eq_pow_X_mul]

/-- **Lemma 4.1(i-b) (Exact Carlitz–Moore Frobenius-Difference Recurrence):** -/
theorem carlitzMooreCoeff_frob_recurrence (k i : Nat) :
    pow (carlitzMooreCoeff k i) 2 + carlitzMooreCoeff k i =
      (pow X (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i := by
  have htop := cm_top_recurrence k i
  have hbot : carlitzMooreCoeff (k + 1) (i + 1) =
      carlitzMooreCoeff k i + pow X (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i := by
    simp only [carlitzMooreCoeff, shiftX_eq_pow_X_mul]
  rw [← htop, hbot, right_distrib]
  apply ext_coeff; intro n; simp only [coeff_add]
  cases coeff (carlitzMooreCoeff k i) n <;>
    cases coeff (pow X (2 ^ (k + 1)) * carlitzMooreCoeff (k + 1) i) n <;>
    cases coeff (X * carlitzMooreCoeff (k + 1) i) n <;> rfl

/-- **Lemma 4.1(ii) (Universal Cartier `T^4 + T` Parity Collapse):** -/
theorem universal_cartier_t4_collapse (Z W : F2Poly)
    (heq : (pow X 4 + X) * pow Z 2 = pow W 2) :
    Z = 0 ∧ W = 0 := by
  have hx4 : pow X 4 * pow Z 2 = pow (pow X 2 * Z) 2 := by
    rw [mul_pow]
    have h4 : pow (pow X 2) 2 = pow X 4 := by
      rw [pow_two, ← pow_add]
    rw [h4]
  have hlhs : (pow X 4 + X) * pow Z 2 = pow (pow X 2 * Z) 2 + X * pow Z 2 := by
    rw [right_distrib, hx4]
  have hrhs : pow W 2 = pow W 2 + X * pow 0 2 := by
    have h0 : pow (0 : F2Poly) 2 = 0 := by rw [pow_two, zero_mul]
    rw [h0, mul_zero, add_zero]
  rw [hlhs] at heq
  have hcart := cartier_unique (heq.trans hrhs)
  have hZ : Z = 0 := hcart.2
  have hW : W = 0 := by
    have hw := hcart.1.symm
    rw [hZ, mul_zero] at hw
    exact hw
  exact ⟨hZ, hW⟩

/-- **Equation (4.8) (Outer `3`-Shift Zero-Wraparound Exact Polynomial Proportionality):**
If `M ∣ (P₁ * Q₂ + P₂ * Q₁)` with `deg P_i + deg Q_j < deg M`, then `P₁ * Q₂ = P₂ * Q₁` in `𝔽₂[T]`. -/
theorem outer_3shift_proportionality {dM : Nat} {M P₁ Q₁ P₂ Q₂ : F2Poly}
    (hM : inMonicShell dM M)
    (hdeg12 : degLt dM (P₁ * Q₂))
    (hdeg21 : degLt dM (P₂ * Q₁))
    (hdvd : dvd M (P₁ * Q₂ + P₂ * Q₁)) :
    P₁ * Q₂ = P₂ * Q₁ := by
  have hM0 : M ≠ 0 := by intro hz; rw [hz] at hM; cases hM
  have hdM : natDeg M = dM := natDeg_eq_of_length hM
  have hdeg_sum : degLt dM (P₁ * Q₂ + P₂ * Q₁) := degLt_add hdeg12 hdeg21
  by_cases hsum0 : P₁ * Q₂ + P₂ * Q₁ = 0
  · exact (eq_iff_add_eq_zero _ _).mpr hsum0
  · have hle : natDeg M ≤ natDeg (P₁ * Q₂ + P₂ * Q₁) := natDeg_le_of_dvd hsum0 hdvd
    have hlen := length_eq_natDeg_succ hsum0
    unfold degLt at hdeg_sum
    omega

/-! ## 3. Theorem 1.2(i): Finite GCD-Stratified Padé Geometric Sum Inequalities -/

/-- Sum `∑_{i = 0}^{n - 1} f i` matching `(List.range n).foldl (fun acc i => acc + f i) 0`. -/
def rangeSum (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + f i) 0

private theorem foldl_add_shift (l : List Nat) (f : Nat → Nat) (init : Nat) :
    l.foldl (fun acc i => acc + f i) init = init + l.foldl (fun acc i => acc + f i) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

@[simp] theorem rangeSum_zero (f : Nat → Nat) : rangeSum 0 f = 0 := rfl

theorem rangeSum_succ (n : Nat) (f : Nat → Nat) :
    rangeSum (n + 1) f = rangeSum n f + f n := by
  unfold rangeSum
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem rangeSum_le_rangeSum {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i ≤ g i) : rangeSum n f ≤ rangeSum n g := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [rangeSum_succ, rangeSum_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

private theorem rangeSum_split (a k : Nat) (f : Nat → Nat) :
    rangeSum (a + k) f = rangeSum a f + rangeSum k (fun j => f (a + j)) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, rangeSum_succ, ih, rangeSum_succ, Nat.add_assoc]

private theorem geom_sum_two_pow : ∀ (k : Nat),
    rangeSum k (fun i => 2 ^ i) + 1 = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    rw [rangeSum_succ]
    have ih := geom_sum_two_pow k
    rw [Nat.pow_succ]
    omega

private theorem rangeSum_const_mul (n c : Nat) (f : Nat → Nat) :
    rangeSum n (fun i => c * f i) = c * rangeSum n f := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [rangeSum_succ, rangeSum_succ, ih, Nat.mul_add]

private theorem geom_sum_desc_lt : ∀ (k A : Nat),
    k ≤ A → rangeSum k (fun j => 2 ^ (A - j)) < 2 * (2 ^ A)
  | 0, A, _ => by
    simp only [rangeSum_zero]
    have hpos : 0 < 2 ^ A := Nat.two_pow_pos A
    omega
  | k + 1, 0, h => by omega
  | k + 1, A + 1, h => by
    -- Split off `j = 0` (`2^(A+1)`) + tail `j = 1..k` (`∑_{j < k} 2^(A - j) < 2 * 2^A = 2^(A+1)`)
    have hsplit := rangeSum_split 1 k (fun j => 2 ^ (A + 1 - j))
    rw [Nat.add_comm 1 k] at hsplit
    rw [hsplit, rangeSum_succ, rangeSum_zero, Nat.zero_add, Nat.sub_zero]
    have htail : rangeSum k (fun j => 2 ^ (A + 1 - (1 + j))) =
        rangeSum k (fun j => 2 ^ (A - j)) := by
      congr 1; funext j
      have : A + 1 - (1 + j) = A - j := by omega
      rw [this]
    rw [htail]
    have ih := geom_sum_desc_lt k A (by omega)
    have hpow : 2 ^ (A + 1) = 2 * 2 ^ A := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- **Theorem 1.2(i) (Finite GCD-Stratified Padé Geometric Sum Inequalities):** -/
theorem gcd_stratified_pade_sum_bounds {m d : Nat}
    (hd_lo : m < 2 * d) (hd_hi : d < m) :
    (rangeSum (2 * d - m) (fun γ => Nat.min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ))) <
      4 * 2 ^ (4 * d - m)) ∧
    (2 * m < 3 * d →
      rangeSum (2 * d - m) (fun γ => Nat.min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ))) <
        6 * 2 ^ (m + d)) := by
  let term := fun γ : Nat => Nat.min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ))
  have hpart1 : rangeSum (2 * d - m) term < 4 * 2 ^ (4 * d - m) := by
    have hle : rangeSum (2 * d - m) term ≤
        rangeSum (2 * d - m) (fun γ => (4 * 2 ^ (2 * d)) * 2 ^ γ) := by
      apply rangeSum_le_rangeSum
      intro γ _
      have hm : term γ ≤ 4 * 2 ^ (2 * d + γ) := Nat.min_le_right _ _
      rw [Nat.pow_add, ← Nat.mul_assoc] at hm
      exact hm
    rw [rangeSum_const_mul] at hle
    have hg := geom_sum_two_pow (2 * d - m)
    have hpos : 0 < 4 * 2 ^ (2 * d) := by
      have := Nat.two_pow_pos (2 * d); omega
    have hpow_eq : 2 ^ (2 * d) * 2 ^ (2 * d - m) = 2 ^ (4 * d - m) := by
      rw [← Nat.pow_add]
      congr 1; omega
    have hstrict : (4 * 2 ^ (2 * d)) * rangeSum (2 * d - m) (fun γ => 2 ^ γ) <
        4 * 2 ^ (4 * d - m) := by
      calc (4 * 2 ^ (2 * d)) * rangeSum (2 * d - m) (fun γ => 2 ^ γ)
          < (4 * 2 ^ (2 * d)) * (rangeSum (2 * d - m) (fun γ => 2 ^ γ) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
        _ = 4 * (2 ^ (2 * d) * 2 ^ (2 * d - m)) := by rw [hg, Nat.mul_assoc]
        _ = 4 * 2 ^ (4 * d - m) := by rw [hpow_eq]
    exact Nat.lt_of_le_of_lt hle hstrict
  refine ⟨hpart1, fun h3d => ?_⟩
  -- Split `2*d - m = (m - d) + (3*d - 2*m)`
  have hlen_eq : 2 * d - m = (m - d) + (3 * d - 2 * m) := by omega
  rw [hlen_eq, rangeSum_split (m - d) (3 * d - 2 * m) term]
  have hleft : rangeSum (m - d) term < 4 * 2 ^ (m + d) := by
    have hle : rangeSum (m - d) term ≤
        rangeSum (m - d) (fun γ => (4 * 2 ^ (2 * d)) * 2 ^ γ) := by
      apply rangeSum_le_rangeSum
      intro γ _
      have hm : term γ ≤ 4 * 2 ^ (2 * d + γ) := Nat.min_le_right _ _
      rw [Nat.pow_add, ← Nat.mul_assoc] at hm
      exact hm
    rw [rangeSum_const_mul] at hle
    have hg := geom_sum_two_pow (m - d)
    have hpos : 0 < 4 * 2 ^ (2 * d) := by
      have := Nat.two_pow_pos (2 * d); omega
    have hpow_eq : 2 ^ (2 * d) * 2 ^ (m - d) = 2 ^ (m + d) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc rangeSum (m - d) term
        ≤ (4 * 2 ^ (2 * d)) * rangeSum (m - d) (fun γ => 2 ^ γ) := hle
      _ < (4 * 2 ^ (2 * d)) * (rangeSum (m - d) (fun γ => 2 ^ γ) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
      _ = 4 * (2 ^ (2 * d) * 2 ^ (m - d)) := by rw [hg, Nat.mul_assoc]
      _ = 4 * 2 ^ (m + d) := by rw [hpow_eq]
  have hright : rangeSum (3 * d - 2 * m) (fun j => term ((m - d) + j)) < 2 * 2 ^ (m + d) := by
    have hle : rangeSum (3 * d - 2 * m) (fun j => term ((m - d) + j)) ≤
        rangeSum (3 * d - 2 * m) (fun j => 2 ^ ((m + d) - j)) := by
      apply rangeSum_le_rangeSum
      intro j _
      have hm : term ((m - d) + j) ≤ 2 ^ (2 * m - ((m - d) + j)) := Nat.min_le_left _ _
      have hsub : 2 * m - ((m - d) + j) = (m + d) - j := by omega
      rw [hsub] at hm
      exact hm
    have hlt := geom_sum_desc_lt (3 * d - 2 * m) (m + d) (by omega)
    exact Nat.lt_of_le_of_lt hle hlt
  omega

/-! ## 4. Proposition 1.4(i): Quotient Determinant Decomposition -/

theorem cartierDet3_column1_expansion (u d h : F2Poly) :
    cartierDet3 u d h =
      u * cartierMinor2 d h + d * cartierMinor2 u h + h * cartierMinor2 u d := by
  unfold cartierDet3 cartierMinor2 cartierMinor0 cartierMinor1
  let u₀ := evenPart u; let u₁ := oddPart u
  let d₀ := evenPart d; let d₁ := oddPart d
  let h₀ := evenPart h; let h₁ := oddPart h
  change (d₁ * u₀ + d₀ * u₁) * h + (d₁ * u + u₁ * d) * h₀ + (d₀ * u + u₀ * d) * h₁ =
         u * (h₁ * d₀ + h₀ * d₁) + d * (h₁ * u₀ + h₀ * u₁) + h * (d₁ * u₀ + d₀ * u₁)
  simp only [left_distrib, right_distrib]
  have a1 : (d₁ * u₀) * h = h * (d₁ * u₀) := mul_comm _ _
  have a2 : (d₀ * u₁) * h = h * (d₀ * u₁) := mul_comm _ _
  have b1 : (d₁ * u) * h₀ = u * (h₀ * d₁) := by
    rw [mul_comm d₁ u, mul_assoc u d₁ h₀, mul_comm d₁ h₀]
  have b2 : (u₁ * d) * h₀ = d * (h₀ * u₁) := by
    rw [mul_comm u₁ d, mul_assoc d u₁ h₀, mul_comm u₁ h₀]
  have c1 : (d₀ * u) * h₁ = u * (h₁ * d₀) := by
    rw [mul_comm d₀ u, mul_assoc u d₀ h₁, mul_comm d₀ h₁]
  have c2 : (u₀ * d) * h₁ = d * (h₁ * u₀) := by
    rw [mul_comm u₀ d, mul_assoc d u₀ h₁, mul_comm u₀ h₁]
  rw [a1, a2, b1, b2, c1, c2]
  generalize h * (d₁ * u₀) = A
  generalize h * (d₀ * u₁) = B
  generalize u * (h₀ * d₁) = C
  generalize d * (h₀ * u₁) = D
  generalize u * (h₁ * d₀) = E
  generalize d * (h₁ * u₀) = F
  apply ext_coeff; intro n; simp only [coeff_add]
  cases coeff A n <;> cases coeff B n <;> cases coeff C n <;>
    cases coeff D n <;> cases coeff E n <;> cases coeff F n <;> rfl

private theorem cartier_even_col_vanish (u d h : F2Poly) :
    evenPart u * cartierMinor2 d h + evenPart d * cartierMinor2 u h +
      evenPart h * cartierMinor2 u d = 0 := by
  unfold cartierMinor2
  let u₀ := evenPart u; let u₁ := oddPart u
  let d₀ := evenPart d; let d₁ := oddPart d
  let h₀ := evenPart h; let h₁ := oddPart h
  change u₀ * (h₁ * d₀ + h₀ * d₁) + d₀ * (h₁ * u₀ + h₀ * u₁) + h₀ * (d₁ * u₀ + d₀ * u₁) = 0
  simp only [left_distrib]
  have t1 : d₀ * (h₁ * u₀) = u₀ * (h₁ * d₀) := by
    rw [← mul_assoc d₀ h₁ u₀, mul_comm (d₀ * h₁) u₀, mul_comm d₀ h₁]
  have t2 : h₀ * (d₁ * u₀) = u₀ * (h₀ * d₁) := by
    rw [← mul_assoc h₀ d₁ u₀, mul_comm (h₀ * d₁) u₀]
  have t3 : h₀ * (d₀ * u₁) = d₀ * (h₀ * u₁) := by
    rw [← mul_assoc h₀ d₀ u₁, mul_comm h₀ d₀, mul_assoc d₀ h₀ u₁]
  rw [t1, t2, t3]
  generalize u₀ * (h₁ * d₀) = A
  generalize u₀ * (h₀ * d₁) = B
  generalize d₀ * (h₀ * u₁) = C
  apply ext_coeff; intro n; simp only [coeff_add, coeff_zero]
  cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> rfl

private theorem cartier_odd_col_vanish (u d h : F2Poly) :
    oddPart u * cartierMinor2 d h + oddPart d * cartierMinor2 u h +
      oddPart h * cartierMinor2 u d = 0 := by
  unfold cartierMinor2
  let u₀ := evenPart u; let u₁ := oddPart u
  let d₀ := evenPart d; let d₁ := oddPart d
  let h₀ := evenPart h; let h₁ := oddPart h
  change u₁ * (h₁ * d₀ + h₀ * d₁) + d₁ * (h₁ * u₀ + h₀ * u₁) + h₁ * (d₁ * u₀ + d₀ * u₁) = 0
  simp only [left_distrib]
  have t1 : d₁ * (h₀ * u₁) = u₁ * (h₀ * d₁) := by
    rw [← mul_assoc d₁ h₀ u₁, mul_comm (d₁ * h₀) u₁, mul_comm d₁ h₀]
  have t2 : h₁ * (d₀ * u₁) = u₁ * (h₁ * d₀) := by
    rw [← mul_assoc h₁ d₀ u₁, mul_comm (h₁ * d₀) u₁]
  have t3 : h₁ * (d₁ * u₀) = d₁ * (h₁ * u₀) := by
    rw [← mul_assoc h₁ d₁ u₀, mul_comm h₁ d₁, mul_assoc d₁ h₁ u₀]
  rw [t1, t2, t3]
  generalize u₁ * (h₁ * d₀) = A
  generalize u₁ * (h₀ * d₁) = B
  generalize d₁ * (h₁ * u₀) = C
  apply ext_coeff; intro n; simp only [coeff_add, coeff_zero]
  cases coeff A n <;> cases coeff B n <;> cases coeff C n <;> rfl

/-- **Proposition 1.4(i) (Exact Quotient Determinant Decomposition):** -/
theorem cartierDet3_quotient_decomposition
    (Q₀ Λ₀ Λ₁ u d h cu cd ch : F2Poly)
    (hu : u = Λ₀ * evenPart u + Λ₁ * oddPart u + cu * Q₀)
    (hd : d = Λ₀ * evenPart d + Λ₁ * oddPart d + cd * Q₀)
    (hh : h = Λ₀ * evenPart h + Λ₁ * oddPart h + ch * Q₀) :
    cartierDet3 u d h =
      Q₀ * (cu * cartierMinor2 d h + cd * cartierMinor2 u h + ch * cartierMinor2 u d) := by
  rw [cartierDet3_column1_expansion u d h]
  let m_dh := cartierMinor2 d h
  let m_uh := cartierMinor2 u h
  let m_ud := cartierMinor2 u d
  change u * m_dh + d * m_uh + h * m_ud = Q₀ * (cu * m_dh + cd * m_uh + ch * m_ud)
  have hlhs_sub : u * m_dh + d * m_uh + h * m_ud =
      ((Λ₀ * evenPart u + Λ₁ * oddPart u + cu * Q₀) * m_dh +
       (Λ₀ * evenPart d + Λ₁ * oddPart d + cd * Q₀) * m_uh) +
       (Λ₀ * evenPart h + Λ₁ * oddPart h + ch * Q₀) * m_ud := by
    rw [← hu, ← hd, ← hh]
  rw [hlhs_sub]
  simp only [right_distrib, mul_assoc]
  have hev : Λ₀ * (evenPart u * m_dh) + Λ₀ * (evenPart d * m_uh) + Λ₀ * (evenPart h * m_ud) = 0 := by
    rw [← left_distrib, ← left_distrib, cartier_even_col_vanish u d h, mul_zero]
  have hodd : Λ₁ * (oddPart u * m_dh) + Λ₁ * (oddPart d * m_uh) + Λ₁ * (oddPart h * m_ud) = 0 := by
    rw [← left_distrib, ← left_distrib, cartier_odd_col_vanish u d h, mul_zero]
  have q1 : cu * (Q₀ * m_dh) = Q₀ * (cu * m_dh) := by
    rw [← mul_assoc, mul_comm cu Q₀, mul_assoc]
  have q2 : cd * (Q₀ * m_uh) = Q₀ * (cd * m_uh) := by
    rw [← mul_assoc, mul_comm cd Q₀, mul_assoc]
  have q3 : ch * (Q₀ * m_ud) = Q₀ * (ch * m_ud) := by
    rw [← mul_assoc, mul_comm ch Q₀, mul_assoc]
  rw [q1, q2, q3, left_distrib Q₀, left_distrib Q₀]
  have hrearr :
      (((Λ₀ * (evenPart u * m_dh) + Λ₁ * (oddPart u * m_dh)) + Q₀ * (cu * m_dh)) +
       ((Λ₀ * (evenPart d * m_uh) + Λ₁ * (oddPart d * m_uh)) + Q₀ * (cd * m_uh))) +
       ((Λ₀ * (evenPart h * m_ud) + Λ₁ * (oddPart h * m_ud)) + Q₀ * (ch * m_ud)) =
      (Λ₀ * (evenPart u * m_dh) + Λ₀ * (evenPart d * m_uh) + Λ₀ * (evenPart h * m_ud)) +
      (Λ₁ * (oddPart u * m_dh) + Λ₁ * (oddPart d * m_uh) + Λ₁ * (oddPart h * m_ud)) +
      ((Q₀ * (cu * m_dh) + Q₀ * (cd * m_uh)) + Q₀ * (ch * m_ud)) := by
    generalize Λ₀ * (evenPart u * m_dh) = A₁
    generalize Λ₁ * (oddPart u * m_dh) = B₁
    generalize Q₀ * (cu * m_dh) = C₁
    generalize Λ₀ * (evenPart d * m_uh) = A₂
    generalize Λ₁ * (oddPart d * m_uh) = B₂
    generalize Q₀ * (cd * m_uh) = C₂
    generalize Λ₀ * (evenPart h * m_ud) = A₃
    generalize Λ₁ * (oddPart h * m_ud) = B₃
    generalize Q₀ * (ch * m_ud) = C₃
    apply ext_coeff; intro n; simp only [coeff_add]
    cases coeff A₁ n <;> cases coeff B₁ n <;> cases coeff C₁ n <;>
      cases coeff A₂ n <;> cases coeff B₂ n <;> cases coeff C₂ n <;>
      cases coeff A₃ n <;> cases coeff B₃ n <;> cases coeff C₃ n <;> rfl
  rw [hrearr, hev, hodd, zero_add, zero_add]

end F2CriticalInit
