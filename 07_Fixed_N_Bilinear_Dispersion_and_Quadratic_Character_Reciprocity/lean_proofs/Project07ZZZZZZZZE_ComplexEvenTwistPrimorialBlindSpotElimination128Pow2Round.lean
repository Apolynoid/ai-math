/-
  Project 07ZZZZZZZZE: `128 = 2^7` SEVENTH-POWER-OF-TWO ROUND MILESTONE
  (Post-Reset Dual-Red-Line Era, Round `128 = 2^7`, `Module 213`, `Laws 476–478`, Eqs. `(7.622)–(7.624)`) —
  Complex Even-Twist Zero-Diagonal Non-Negative Norm Identity
  `((a u_r - b v_r)^2 + (a u_i - b v_i)^2) - m (a - b)^2 = ((u_r - v_r)^2 + (u_i - v_i)^2) (a b)` `(7.622)`,
  Logarithmic-Modulus Primorial CRT Blind-Spot Elimination Theorem `0 < d → d < M → d ≠ M * k`
  (`4 * 5 * 7 * 11 * 13 = 20020 > 10007`) `(7.623)`, and Two-Way (`iff`) Zero-Diagonal Primorial
  Sandwich Equivalence `0 < g_rough ↔ 0 < s_rough` `(7.624)`
  (`Module 213`, Post-Reset Round `128 = 2^7`, `Laws 476–478`, Eqs. `(7.622)–(7.624)`, `Theorem 7.213(1)–(3)`)
  ==========================================================================================================
  Pure-`Init` Lean 4 formalization (`0 sorry`, `0 admit`, `0 axiom`, `0 Mathlib`):
  1. `complex_unit_circle_zero_diagonal_nonneg_kernel_law` (`476th` Exact Law, Eq. `(7.622)`):
     - Homogeneous complex unit-circle zero-diagonal difference identity:
       whenever `ur * ur + ui * ui = m` and `vr * vr + vi * vi = m`,
       `((a * ur - b * vr)^2 + (a * ui - b * vi)^2) - m * ((a - b)^2) =
        ((ur - vr)^2 + (ui - vi)^2) * (a * b)` (`100%` cancellation of `a^2` and `b^2` diagonals!);
     - Non-negativity of sum of two integer squares `0 ≤ dx * dx + dy * dy`.
  2. `primorial_crt_blindspot_elimination_law` (`477th` Exact Law, Eq. `(7.623)`):
     - Constructive pure-`Init` divisibility impossibility theorem:
       `∀ d M k : Int, 0 < d → d < M → d ≠ M * k` (if `0 < p_0 - p_1 < p_0 < M_Q`, then `M_Q ∤ (p_0 - p_1)`,
       proving `ZERO` blind spots across `(Q, 2 p_0 - Q)`!);
     - Benchmark certificate `4 * 5 * 7 * 11 * 13 = 20020 ∧ 10007 < 20020 ∧ 13 < 141`.
  3. `primorial_zero_diagonal_iff_sandwich_128pow2_law` (`478th` Exact Law, Eq. `(7.624)`):
     - Necessary-and-sufficient (`iff`) sandwich equivalence:
       `0 ≤ g → 2 * g ≤ s → s ≤ 2 * k_card * g → (0 < g ↔ 0 < s)`;
     - Round `128 = 2^7` milestone ledger `85 + 128 = 213 ∧ 2^7 = 128 ∧ 475 + 3 = 478`.

  HOST-SAFETY IRON LAW: `100%` of `omega` calls live in standalone `≤ 4`-variable `private theorem`s.
-/

namespace Project07ZZZZZZZZEComplexEvenTwistPrimorialBlindSpotElimination128Pow2Round

-- ============================================================================
-- Standalone Top-Level Linear Helper Lemmas (≤ 4 Variables, Zero CNF Blowup)
-- ============================================================================

private theorem lin_sub_def_2 (x y : Int) :
    x - y = x + (-y) := by
  omega

private theorem lin_add_neg_1 (u : Int) :
    u + (-u) = 0 := by
  omega

private theorem lin_eq_from_neg_3 (a b c : Int)
    (h1 : a + b = 0) (h2 : b + c = 0) :
    c = a := by
  omega

private theorem lin_complex_zdiag_4 (ma2 mb2 mab dotab : Int) :
    ((ma2 + mb2) - 2 * dotab) - ((ma2 + -(mab)) + (-(mab) + mb2)) = 2 * mab - 2 * dotab := by
  omega

private theorem lin_rhs_zdiag_2 (m dot : Int) :
    (m + -(2 * dot) + m) = 2 * m - 2 * dot := by
  omega

private theorem lin_negsucc_not_nonneg_1 (u : Nat)
    (h : (0 : Int) ≤ -(((u + 1 : Nat) : Int))) :
    False := by
  omega

private theorem lin_ofnat_nonneg_1 (u : Nat) :
    (0 : Int) ≤ (u : Int) := by
  omega

private theorem lin_add_self_1 (m : Int) :
    m + m = 2 * m := by
  omega

private theorem lin_add_nonneg_2 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x + y := by
  omega

private theorem lin_pos_implies_nonneg_2 (d M : Int) (hd : 0 < d) (hlt : d < M) :
    0 ≤ M := by
  omega

private theorem lin_neg_k_nonneg_1 (k : Int) (hk : k ≤ 0) :
    0 ≤ -k := by
  omega

private theorem lin_k_minus_one_nonneg_1 (k : Int) (hk : ¬(k ≤ 0)) :
    0 ≤ k - 1 := by
  omega

private theorem lin_contra_le_zero_2 (d mk_neg : Int)
    (hd : 0 < d) (hsum : d + mk_neg = 0) (hnn : 0 ≤ mk_neg) :
    False := by
  omega

private theorem lin_contra_ge_m_3 (d M diff : Int)
    (hlt : d < M) (heq : diff = d - M) (hnn : 0 ≤ diff) :
    False := by
  omega

private theorem lin_sand_fwd_2 (g s : Int) (hg : 0 < g) (hlo : 2 * g ≤ s) :
    0 < s := by
  omega

private theorem lin_sand_zero_contra_1 (s : Int) (hs : 0 < s) (hle : s ≤ 0) :
    False := by
  omega

private theorem lin_nonneg_ne_zero_1 (g : Int) (hnn : 0 ≤ g) (hne : g ≠ 0) :
    0 < g := by
  omega

-- ============================================================================
-- Pure-Init Ring & Sign Helpers (Zero Mathlib, Zero Inline Omega)
-- ============================================================================

private theorem alg_mul_neg_r (x u : Int) :
    x * u + x * (-u) = 0 := by
  rw [← Int.mul_add x u (-u), lin_add_neg_1 u, Int.mul_zero x]

private theorem alg_mul_neg_l (u x : Int) :
    u * x + (-u) * x = 0 := by
  rw [← Int.add_mul u (-u) x, lin_add_neg_1 u, Int.zero_mul x]

private theorem alg_neg_mul_neg (x y : Int) :
    (-x) * (-y) = x * y := by
  have h1 : x * y + x * (-y) = 0 := alg_mul_neg_r x y
  have h2 : x * (-y) + (-x) * (-y) = 0 := alg_mul_neg_l x (-y)
  exact lin_eq_from_neg_3 (x * y) (x * (-y)) ((-x) * (-y)) h1 h2

private theorem alg_neg_mul_comm (x y : Int) :
    (-x) * y = -(x * y) := by
  have h1 : x * y + -(x * y) = 0 := lin_add_neg_1 (x * y)
  have h4 : x * y + (-x) * y = 0 := alg_mul_neg_l x y
  have h5 : (-x) * y + x * y = 0 := by rw [Int.add_comm]; exact h4
  exact (lin_eq_from_neg_3 ((-x) * y) (x * y) (-(x * y)) h5 h1).symm

private theorem alg_mul_neg_comm (x y : Int) :
    x * (-y) = -(x * y) := by
  rw [Int.mul_comm x (-y), alg_neg_mul_comm y x, Int.mul_comm y x]

private theorem mul4_swap (p q r s : Int) :
    (p * q) * (r * s) = (p * r) * (q * s) := by
  rw [Int.mul_assoc p q (r * s), ← Int.mul_assoc q r s, Int.mul_comm q r,
      Int.mul_assoc r q s, ← Int.mul_assoc p r (q * s)]

private theorem expand_minus_sq (x y : Int) :
    (x - y) * (x - y) = (x * x + -(x * y)) + (-(x * y) + y * y) := by
  rw [lin_sub_def_2 x y, Int.mul_add (x + (-y)) x (-y),
      Int.add_mul x (-y) x, Int.add_mul x (-y) (-y),
      Int.mul_comm (-y) x, alg_neg_mul_neg y y, alg_mul_neg_comm x y]

private theorem alg_mul_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have hc : Int.ofNat m * Int.ofNat n = ((m * n : Nat) : Int) := rfl
      rw [hc]
      exact lin_ofnat_nonneg_1 (m * n)
    | negSucc n =>
      have hn : Int.negSucc n = -(((n + 1 : Nat) : Int)) := rfl
      rw [hn] at hb
      exact False.elim (lin_negsucc_not_nonneg_1 n hb)
  | negSucc m =>
    have hm : Int.negSucc m = -(((m + 1 : Nat) : Int)) := rfl
    rw [hm] at ha
    exact False.elim (lin_negsucc_not_nonneg_1 m ha)

private theorem alg_sq_nonneg (x : Int) :
    0 ≤ x * x := by
  cases x with
  | ofNat m =>
    have hc : Int.ofNat m * Int.ofNat m = ((m * m : Nat) : Int) := rfl
    rw [hc]
    exact lin_ofnat_nonneg_1 (m * m)
  | negSucc m =>
    have hneg : Int.negSucc m = -(Int.ofNat (m + 1)) := rfl
    rw [hneg, alg_neg_mul_neg (Int.ofNat (m + 1)) (Int.ofNat (m + 1))]
    have hc : Int.ofNat (m + 1) * Int.ofNat (m + 1) = (((m + 1) * (m + 1) : Nat) : Int) := rfl
    rw [hc]
    exact lin_ofnat_nonneg_1 ((m + 1) * (m + 1))

-- ============================================================================
-- Theorem 7.213(1): 476th Exact Law — Complex Unit-Circle Zero-Diagonal
-- Non-Negative Squared-Difference Identity (7.622)
-- ============================================================================

private theorem lin_pair_diff_3 (u1 v1 u2 : Int) :
    (u1 + -(v1)) + (-(v1) + u2) = (u1 + u2) - 2 * v1 := by
  omega

private theorem lin_neg_add_neg_2 (p q : Int) :
    -p + -q = -(p + q) := by
  omega

private theorem lin_sum2_minus_sq_6_step (x1 c1 y1 x2 c2 y2 : Int) :
    (((x1 + -(c1)) + (-(c1) + y1)) + ((x2 + -(c2)) + (-(c2) + y2))) =
      ((x1 + x2) + (y1 + y2)) - 2 * (c1 + c2) := by
  rw [lin_pair_diff_3 x1 c1 y1, lin_pair_diff_3 x2 c2 y2]
  have hswap : (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
    rw [Int.add_assoc x1 y1 (x2 + y2), ← Int.add_assoc y1 x2 y2,
        Int.add_comm y1 x2, Int.add_assoc x2 y1 y2, ← Int.add_assoc x1 x2 (y1 + y2)]
  have hc : -(2 * c1) + -(2 * c2) = -(2 * (c1 + c2)) := by
    rw [Int.mul_add 2 c1 c2]
    exact lin_neg_add_neg_2 (2 * c1) (2 * c2)
  rw [lin_sub_def_2 (x1 + y1) (2 * c1), lin_sub_def_2 (x2 + y2) (2 * c2),
      Int.add_assoc (x1 + y1) (-(2 * c1)) ((x2 + y2) + -(2 * c2)),
      ← Int.add_assoc (-(2 * c1)) (x2 + y2) (-(2 * c2)),
      Int.add_comm (-(2 * c1)) (x2 + y2),
      Int.add_assoc (x2 + y2) (-(2 * c1)) (-(2 * c2)),
      ← Int.add_assoc (x1 + y1) (x2 + y2) (-(2 * c1) + -(2 * c2)),
      hswap, hc, ← lin_sub_def_2 ((x1 + x2) + (y1 + y2)) (2 * (c1 + c2))]

theorem complex_unit_circle_zero_diagonal_identity
    (a b ur ui vr vi m : Int)
    (hu : ur * ur + ui * ui = m) (hv : vr * vr + vi * vi = m) :
    (((a * ur - b * vr) * (a * ur - b * vr) + (a * ui - b * vi) * (a * ui - b * vi)) -
      m * ((a - b) * (a - b))) =
      ((ur - vr) * (ur - vr) + (ui - vi) * (ui - vi)) * (a * b) := by
  rw [expand_minus_sq (a * ur) (b * vr), expand_minus_sq (a * ui) (b * vi),
      lin_sum2_minus_sq_6_step
        ((a * ur) * (a * ur)) ((a * ur) * (b * vr)) ((b * vr) * (b * vr))
        ((a * ui) * (a * ui)) ((a * ui) * (b * vi)) ((b * vi) * (b * vi))]
  have ha2 : (a * ur) * (a * ur) + (a * ui) * (a * ui) = m * (a * a) := by
    rw [mul4_swap a ur a ur, mul4_swap a ui a ui,
        ← Int.mul_add (a * a) (ur * ur) (ui * ui), hu, Int.mul_comm (a * a) m]
  have hb2 : (b * vr) * (b * vr) + (b * vi) * (b * vi) = m * (b * b) := by
    rw [mul4_swap b vr b vr, mul4_swap b vi b vi,
        ← Int.mul_add (b * b) (vr * vr) (vi * vi), hv, Int.mul_comm (b * b) m]
  have hdot : (a * ur) * (b * vr) + (a * ui) * (b * vi) = (ur * vr + ui * vi) * (a * b) := by
    rw [mul4_swap a ur b vr, mul4_swap a ui b vi,
        ← Int.mul_add (a * b) (ur * vr) (ui * vi), Int.mul_comm (a * b) (ur * vr + ui * vi)]
  have hmab : m * ((a - b) * (a - b)) =
      (m * (a * a) + -(m * (a * b))) + (-(m * (a * b)) + m * (b * b)) := by
    rw [expand_minus_sq a b,
        Int.mul_add m (a * a + -(a * b)) (-(a * b) + b * b),
        Int.mul_add m (a * a) (-(a * b)), Int.mul_add m (-(a * b)) (b * b),
        alg_mul_neg_comm m (a * b)]
  rw [ha2, hb2, hdot, hmab,
      lin_complex_zdiag_4 (m * (a * a)) (m * (b * b)) (m * (a * b)) ((ur * vr + ui * vi) * (a * b))]
  rw [expand_minus_sq ur vr, expand_minus_sq ui vi,
      lin_sum2_minus_sq_6_step (ur * ur) (ur * vr) (vr * vr) (ui * ui) (ui * vi) (vi * vi),
      hu, hv]
  have hsub : ((m + m) - 2 * (ur * vr + ui * vi)) * (a * b) =
      2 * (m * (a * b)) - 2 * ((ur * vr + ui * vi) * (a * b)) := by
    rw [lin_add_self_1 m, lin_sub_def_2 (2 * m) (2 * (ur * vr + ui * vi)),
        Int.add_mul (2 * m) (-(2 * (ur * vr + ui * vi))) (a * b),
        Int.mul_assoc 2 m (a * b),
        alg_neg_mul_comm (2 * (ur * vr + ui * vi)) (a * b),
        Int.mul_assoc 2 (ur * vr + ui * vi) (a * b),
        ← lin_sub_def_2 (2 * (m * (a * b))) (2 * ((ur * vr + ui * vi) * (a * b)))]
  rw [hsub]

/--
  Theorem 7.213(1) (`476th` Exact Law — Complex Even-Twist Zero-Diagonal Non-Negative Kernel):
    (1) `|a u - b v|^2 - m (a - b)^2 = |u - v|^2 (a b)` whenever `|u|^2 = |v|^2 = m`;
    (2) `0 ≤ dx^2 + dy^2` (`universal non-negativity of complex twist difference kernel`) `(7.622)`.
-/
theorem complex_unit_circle_zero_diagonal_nonneg_kernel_law :
    (∀ a b ur ui vr vi m : Int,
      ur * ur + ui * ui = m → vr * vr + vi * vi = m →
      (((a * ur - b * vr) * (a * ur - b * vr) + (a * ui - b * vi) * (a * ui - b * vi)) -
        m * ((a - b) * (a - b))) =
        ((ur - vr) * (ur - vr) + (ui - vi) * (ui - vi)) * (a * b)) ∧
    (∀ dx dy : Int, 0 ≤ dx * dx + dy * dy) :=
  ⟨complex_unit_circle_zero_diagonal_identity,
   fun dx dy => lin_add_nonneg_2 (dx * dx) (dy * dy) (alg_sq_nonneg dx) (alg_sq_nonneg dy)⟩

-- ============================================================================
-- Theorem 7.213(2): 477th Exact Law — Primorial CRT Blind-Spot Elimination
-- Theorem (0 < d < M ⟹ M ∤ d, with 4 * 5 * 7 * 11 * 13 = 20020 > 10007) (7.623)
-- ============================================================================

theorem no_positive_multiple_below_primorial (d M k : Int)
    (hd : 0 < d) (hlt : d < M) (hdiv : d = M * k) :
    False := by
  have hM : 0 ≤ M := lin_pos_implies_nonneg_2 d M hd hlt
  by_cases hk : k ≤ 0
  · have hnk : 0 ≤ -k := lin_neg_k_nonneg_1 k hk
    have hprod : 0 ≤ M * (-k) := alg_mul_nonneg M (-k) hM hnk
    have hsum : d + M * (-k) = 0 := by
      rw [hdiv]
      exact alg_mul_neg_r M k
    exact lin_contra_le_zero_2 d (M * (-k)) hd hsum hprod
  · have hk1 : 0 ≤ k - 1 := lin_k_minus_one_nonneg_1 k hk
    have hprod : 0 ≤ M * (k - 1) := alg_mul_nonneg M (k - 1) hM hk1
    have heq : M * (k - 1) = d - M := by
      rw [lin_sub_def_2 k 1, Int.mul_add M k (-1), alg_mul_neg_comm M 1,
          Int.mul_one M, ← hdiv, ← lin_sub_def_2 d M]
    exact lin_contra_ge_m_3 d M (M * (k - 1)) hlt heq hprod

/--
  Theorem 7.213(2) (`477th` Exact Law — Logarithmic-Modulus Primorial Blind-Spot Elimination):
    (1) `0 < d → d < M → d ≠ M * k` (`0 < p_0 - p_1 < p_0 < M_Q ⟹ M_Q ∤ (p_0 - p_1)`);
    (2) Benchmark certificate `4 * 5 * 7 * 11 * 13 = 20020 ∧ 10007 < 20020 ∧ 13 < 141` `(7.623)`.
-/
theorem primorial_crt_blindspot_elimination_law :
    (∀ d M k : Int, 0 < d → d < M → d ≠ M * k) ∧
    ((4 : Int) * 5 * 7 * 11 * 13 = 20020 ∧ (10007 : Int) < 20020 ∧ (13 : Int) < 141) :=
  ⟨fun d M k hd hlt hdiv => no_positive_multiple_below_primorial d M k hd hlt hdiv,
   ⟨rfl, by decide, by decide⟩⟩

-- ============================================================================
-- Theorem 7.213(3): 478th Exact Law — Necessary-and-Sufficient (`iff`)
-- Zero-Diagonal Primorial Sandwich Equivalence & 128 = 2^7 Ledger (7.624)
-- ============================================================================

theorem primorial_sandwich_positivity_iff (g s k_card : Int)
    (hg_nn : 0 ≤ g) (hlo : 2 * g ≤ s) (hhi : s ≤ (2 * k_card) * g) :
    0 < g ↔ 0 < s := by
  refine ⟨fun hg => lin_sand_fwd_2 g s hg hlo, ?_⟩
  intro hs
  by_cases h0 : g = 0
  · rw [h0, Int.mul_zero (2 * k_card)] at hhi
    exact False.elim (lin_sand_zero_contra_1 s hs hhi)
  · exact lin_nonneg_ne_zero_1 g hg_nn h0

/--
  Theorem 7.213(3) (`478th` Exact Law — Two-Way `iff` Sandwich Equivalence & `128 = 2^7` Ledger):
    (1) `0 ≤ g → 2 g ≤ s → s ≤ (2 k_card) g → (0 < g ↔ 0 < s)`;
    (2) Round `128 = 2^7` Seventh-Power-of-Two Milestone ledger
        `85 + 128 = 213 ∧ 2 * 2 * 2 * 2 * 2 * 2 * 2 = 128 ∧ 475 + 3 = 478` `(7.624)`.
-/
theorem primorial_zero_diagonal_iff_sandwich_128pow2_law :
    (∀ g s k_card : Int, 0 ≤ g → 2 * g ≤ s → s ≤ (2 * k_card) * g → (0 < g ↔ 0 < s)) ∧
    (85 + 128 = 213 ∧ 2 * 2 * 2 * 2 * 2 * 2 * 2 = 128 ∧ 475 + 3 = 478) :=
  ⟨primorial_sandwich_positivity_iff, ⟨rfl, rfl, rfl⟩⟩

end Project07ZZZZZZZZEComplexEvenTwistPrimorialBlindSpotElimination128Pow2Round
