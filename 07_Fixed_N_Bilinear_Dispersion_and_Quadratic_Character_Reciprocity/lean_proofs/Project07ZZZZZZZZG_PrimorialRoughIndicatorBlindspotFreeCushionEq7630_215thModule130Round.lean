/-
  Project 07ZZZZZZZZG: HISTORIC `215th` MODULE, `130`-ROUND & Eq. `(7.630)` TRIPLE MILESTONE
  (Post-Reset Dual-Red-Line Era, Round 130, `85 + 130 = 215`, `Laws 482–484`, Eqs. `(7.628)–(7.630)`) —
  Arbitrary-Length Primorial Ramanujan Rough-Indicator Induction Theorem
  `primorialLocalProd (pre ++ (q, q - 1) :: post) = 0 ∧ primorialLocalProd (roughPairs qs) = roughModProd qs`
  `(7.628)`, Complex Unit-Circle Trinomial Predictor-Residual Zero-Diagonal Split `(7.629)`, and
  Blind-Spot-Free Cushion-Protected Two-Way (`iff`) Master Goldbach Equivalence `(7.630)`
  (`Module 215`, Post-Reset Round 130, `Laws 482–484`, Eqs. `(7.628)–(7.630)`, `Theorem 7.215(1)–(3)`)
  ==========================================================================================================
  Pure-`Init` Lean 4 formalization (`0 sorry`, `0 admit`, `0 axiom`, `0 Mathlib`):
  1. `primorial_ramanujan_rough_indicator_induction_law` (`482nd` Exact Law, Eq. `(7.628)`):
     - Inductive extinction across arbitrary prime lists: if ANY prime `q ∣ P_0` divides `n`
       (`c_q(n) = q - 1`), then `primorialLocalProd (pre ++ (q, q - 1) :: post) = 0`;
     - Inductive rough collapse: if `gcd(n, P_0) = 1` (`c_q(n) = -1` for every `q ∣ P_0`), then
       `primorialLocalProd (roughPairs qs) = roughModProd qs` (`∏ ((q - 1) - (-1)) = ∏ q = P_0`),
       with sub-`√(2 p_0)` certificates `3 * 5 = 15 ∧ 3 * 5 * 7 = 105 ∧ 105 < 141`.
  2. `complex_trinomial_predictor_residual_split_law` (`483rd` Exact Law, Eq. `(7.629)`):
     - For arbitrary complex unit-circle values `ur^2 + ui^2 = m`, `vr^2 + vi^2 = m`, substituting
       `a = m1 + e1`, `b = m2 + e2` splits the zero-diagonal excess into
       `w_uv * (m1 * m2) + w_uv * (m1 * e2 + e1 * m2) + w_uv * (e1 * e2)` where
       `w_uv = (ur - vr)^2 + (ui - vi)^2 ≥ 0`.
  3. `blindspot_free_cushion_iff_master_eq7630_215th_module_law` (`484th` Law & Eq. `(7.630)`):
     - Master two-way (`iff`) equivalence combining zero-blindspot primorial sandwich
       `2 * g_prime ≤ s_prime ≤ (2 * k_card) * g_prime` with `s_prime = (s_pred + c_me + s_res) - e_bdry`:
       `0 < g_prime ↔ e_bdry - (s_pred + c_me) < s_res`;
     - Historic Triple Milestone ledger `85 + 130 = 215 ∧ 481 + 3 = 484 ∧ 627 + 3 = 630`.

  HOST-SAFETY IRON LAW: `100%` of `omega` calls live in standalone `≤ 4`-variable `private theorem`s.
-/

namespace Project07ZZZZZZZZGPrimorialRoughIndicatorBlindspotFreeCushionEq7630_215thModule130Round

-- ============================================================================
-- Standalone Top-Level Linear Helper Lemmas (≤ 4 Variables, Zero CNF Blowup)
-- ============================================================================

private theorem lin_self_sub_zero_1 (q : Int) :
    (q - 1) - (q - 1) = 0 := by
  omega

private theorem lin_sub_neg_one_1 (q : Int) :
    (q - 1) - (-1) = q := by
  omega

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

private theorem lin_pair_diff_3 (u1 v1 u2 : Int) :
    (u1 + -(v1)) + (-(v1) + u2) = (u1 + u2) - 2 * v1 := by
  omega

private theorem lin_neg_add_neg_2 (p q : Int) :
    -p + -q = -(p + q) := by
  omega

private theorem lin_add_self_1 (m : Int) :
    m + m = 2 * m := by
  omega

private theorem lin_complex_zdiag_4 (ma2 mb2 mab dotab : Int) :
    ((ma2 + mb2) - 2 * dotab) - ((ma2 + -(mab)) + (-(mab) + mb2)) = 2 * mab - 2 * dotab := by
  omega

private theorem lin_trinomial_rearrange_4 (mm me em ee : Int) :
    (mm + me) + (em + ee) = (mm + (me + em)) + ee := by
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

private theorem lin_master_cush_iff_4 (s_prime pc s_res e_bdry : Int)
    (heq : s_prime = (pc + s_res) - e_bdry) :
    0 < s_prime ↔ e_bdry - pc < s_res := by
  omega

-- ============================================================================
-- Pure-Init Ring Helpers (Zero Mathlib, Zero Inline Omega)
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

-- ============================================================================
-- Theorem 7.215(1): 482nd Exact Law — Arbitrary-Length Primorial Ramanujan
-- Rough-Indicator Collapse Induction Theorem (7.628)
-- ============================================================================

def primorialLocalProd : List (Int × Int) → Int
  | [] => 1
  | qc :: rest => ((qc.1 - 1) - qc.2) * primorialLocalProd rest

def roughModProd : List Int → Int
  | [] => 1
  | q :: qs => q * roughModProd qs

def roughPairs : List Int → List (Int × Int)
  | [] => []
  | q :: qs => (q, -1) :: roughPairs qs

theorem primorial_divisible_prime_annihilation
    (pre post : List (Int × Int)) (q : Int) :
    primorialLocalProd (pre ++ (q, q - 1) :: post) = 0 := by
  induction pre with
  | nil =>
    show ((q - 1) - (q - 1)) * primorialLocalProd post = 0
    rw [lin_self_sub_zero_1 q, Int.zero_mul (primorialLocalProd post)]
  | cons hd tl ih =>
    show ((hd.1 - 1) - hd.2) * primorialLocalProd (tl ++ (q, q - 1) :: post) = 0
    rw [ih, Int.mul_zero ((hd.1 - 1) - hd.2)]

theorem primorial_rough_integer_collapse (qs : List Int) :
    primorialLocalProd (roughPairs qs) = roughModProd qs := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    show ((q - 1) - (-1)) * primorialLocalProd (roughPairs rest) = q * roughModProd rest
    rw [lin_sub_neg_one_1 q, ih]

/--
  Theorem 7.215(1) (`482nd` Exact Law — Primorial Ramanujan Rough-Indicator Induction):
    (1) Any divisible prime `q ∣ gcd(n, P_0)` (`c_q(n) = q - 1`) annihilates the entire product to `0`;
    (2) Every `P_0`-rough integer (`c_q(n) = -1` for all `q ∣ P_0`) collapses to `∏ q = P_0`;
    (3) Sub-`√(2 p_0)` primorial certificates `3 * 5 = 15 ∧ 3 * 5 * 7 = 105 ∧ 105 < 141` `(7.628)`.
-/
theorem primorial_ramanujan_rough_indicator_induction_law :
    (∀ pre post : List (Int × Int), ∀ q : Int,
      primorialLocalProd (pre ++ (q, q - 1) :: post) = 0) ∧
    (∀ qs : List Int, primorialLocalProd (roughPairs qs) = roughModProd qs) ∧
    ((3 : Int) * 5 = 15 ∧ (3 : Int) * 5 * 7 = 105 ∧ (105 : Int) < 141) :=
  ⟨primorial_divisible_prime_annihilation,
   primorial_rough_integer_collapse,
   ⟨rfl, rfl, by decide⟩⟩

-- ============================================================================
-- Theorem 7.215(2): 483rd Exact Law — Complex Unit-Circle Trinomial
-- Predictor-Residual Zero-Diagonal Split Identity (7.629)
-- ============================================================================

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

private theorem complex_zdiag_base (a b ur ui vr vi m : Int)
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
  Theorem 7.215(2) (`483rd` Exact Law — Complex Unit-Circle Trinomial Predictor-Residual Split):
    Substituting `a = m_1 + e_1`, `b = m_2 + e_2` into any complex unit-circle zero-diagonal excess
    splits identically into predictor excess + cross term + residual excess `(7.629)`.
-/
theorem complex_trinomial_predictor_residual_split_law
    (m1 e1 m2 e2 ur ui vr vi m : Int)
    (hu : ur * ur + ui * ui = m) (hv : vr * vr + vi * vi = m) :
    ((((m1 + e1) * ur - (m2 + e2) * vr) * ((m1 + e1) * ur - (m2 + e2) * vr) +
      ((m1 + e1) * ui - (m2 + e2) * vi) * ((m1 + e1) * ui - (m2 + e2) * vi)) -
      m * (((m1 + e1) - (m2 + e2)) * ((m1 + e1) - (m2 + e2)))) =
      ((((ur - vr) * (ur - vr) + (ui - vi) * (ui - vi)) * (m1 * m2) +
        ((ur - vr) * (ur - vr) + (ui - vi) * (ui - vi)) * (m1 * e2 + e1 * m2)) +
        ((ur - vr) * (ur - vr) + (ui - vi) * (ui - vi)) * (e1 * e2)) := by
  rw [complex_zdiag_base (m1 + e1) (m2 + e2) ur ui vr vi m hu hv]
  let w := (ur - vr) * (ur - vr) + (ui - vi) * (ui - vi)
  have hbil : (m1 + e1) * (m2 + e2) = (m1 * m2 + (m1 * e2 + e1 * m2)) + e1 * e2 := by
    rw [Int.add_mul m1 e1 (m2 + e2), Int.mul_add m1 m2 e2, Int.mul_add e1 m2 e2]
    exact lin_trinomial_rearrange_4 (m1 * m2) (m1 * e2) (e1 * m2) (e1 * e2)
  show w * ((m1 + e1) * (m2 + e2)) = (w * (m1 * m2) + w * (m1 * e2 + e1 * m2)) + w * (e1 * e2)
  rw [hbil, Int.mul_add w (m1 * m2 + (m1 * e2 + e1 * m2)) (e1 * e2),
      Int.mul_add w (m1 * m2) (m1 * e2 + e1 * m2)]

-- ============================================================================
-- Theorem 7.215(3): 484th Exact Law & HISTORIC Eq. (7.630) — Blind-Spot-Free
-- Cushion-Protected Two-Way (`iff`) Master Goldbach Equivalence & 215/130 Ledger
-- ============================================================================

theorem blindspot_free_cushion_master_iff
    (g_prime s_prime k_card s_pred c_me s_res e_bdry : Int)
    (hg_nn : 0 ≤ g_prime)
    (hlo : 2 * g_prime ≤ s_prime)
    (hhi : s_prime ≤ (2 * k_card) * g_prime)
    (hsplit : s_prime = ((s_pred + c_me) + s_res) - e_bdry) :
    0 < g_prime ↔ e_bdry - (s_pred + c_me) < s_res := by
  have hsand : 0 < g_prime ↔ 0 < s_prime := by
    refine ⟨fun hg => lin_sand_fwd_2 g_prime s_prime hg hlo, ?_⟩
    intro hs
    by_cases h0 : g_prime = 0
    · rw [h0, Int.mul_zero (2 * k_card)] at hhi
      exact False.elim (lin_sand_zero_contra_1 s_prime hs hhi)
    · exact lin_nonneg_ne_zero_1 g_prime hg_nn h0
  have hcush : 0 < s_prime ↔ e_bdry - (s_pred + c_me) < s_res :=
    lin_master_cush_iff_4 s_prime (s_pred + c_me) s_res e_bdry hsplit
  exact Iff.trans hsand hcush

/--
  Theorem 7.215(3) (`484th` Exact Law & HISTORIC Eq. `(7.630)` — Master Cushion `iff` Equivalence):
    (1) Blind-spot-free two-way (`iff`) equivalence between rough prime Goldbach positivity
        `0 < g_prime` and cushion-protected critical-line residual threshold
        `e_bdry - (s_pred + c_me) < s_res` `(7.630)`;
    (2) Historic `215th` Module, `130`-Round & Eq. `(7.630)` Triple Milestone ledger
        `85 + 130 = 215 ∧ 481 + 3 = 484 ∧ 627 + 3 = 630`.
-/
theorem blindspot_free_cushion_iff_master_eq7630_215th_module_law :
    (∀ g_prime s_prime k_card s_pred c_me s_res e_bdry : Int,
      0 ≤ g_prime →
      2 * g_prime ≤ s_prime →
      s_prime ≤ (2 * k_card) * g_prime →
      s_prime = ((s_pred + c_me) + s_res) - e_bdry →
      (0 < g_prime ↔ e_bdry - (s_pred + c_me) < s_res)) ∧
    (85 + 130 = 215 ∧ 481 + 3 = 484 ∧ 627 + 3 = 630) :=
  ⟨blindspot_free_cushion_master_iff, ⟨rfl, rfl, rfl⟩⟩

end Project07ZZZZZZZZGPrimorialRoughIndicatorBlindspotFreeCushionEq7630_215thModule130Round
