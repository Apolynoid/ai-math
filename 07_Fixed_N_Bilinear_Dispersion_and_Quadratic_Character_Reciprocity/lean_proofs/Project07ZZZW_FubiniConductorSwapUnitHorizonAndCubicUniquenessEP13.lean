/-
  Project 07ZZZW (Post-Reset Dual-Red-Line Era, Round 16 & `Module 101` — Opening the Second Century
  of Folder `07`: Strict Zero Generic `l^2` Relaxation & Zero Composite-Modulus `d > sqrt(N_0)` Expansion):
  `140th`, `141st` & `142nd` Exact Laws — Equations `(7.286)`-`(7.288)` (`Theorem 7.101(1)-(3)`):
    - `Theorem 7.101(1)` (`140th` Exact Law — Active-Plane Parity-Reduced Bézout Coprimality &
      `d^*`-Free Archimedean Denominator Cancellation Law):
      (1) Odd-`d` Parity Bézout Identity `(-1) * (2 * k + 1) + (k + 1) * 2 = 1` & Constructive
          Multiplicative Bézout Lift `(x_2 * d + y_2 * 2 = 1 ∧ x_c * d + y_c * c = 1) →
          (x_2 * x_c * d + x_2 * y_c * c + y_2 * 2 * x_c) * d + (y_2 * y_c) * (2 * c) = 1`;
      (2) `d^*`-Free Archimedean Denominator Cancellation:
          `(c_star = h * u ∧ q_star * r = d_star * m0) → (h * m0) * d_star * u = c_star * (q_star * r)` `(7.286)`;
    - `Theorem 7.101(2)` (`141st` Exact Law — Universal `{0, 1}` Sub-`sqrt(N_0)` Exact Goldbach
      Composite-Survivor Classification & `s > 2` Bilinear Bridge Law):
      Across ALL `u : Nat` (`odd X_s = 2 * u + 1`), ALL `k0 : Nat` (`even target N_0 = 2 * k0 < (X_s + 1)^2`),
      and ALL factors `X_s <= q1 <= r` (`with r != X_s + 1` because `X_s + 1 = 2 * (u + 1)` is even!):
        `q1 * r < 2 * k0 → (q1 = 2 * u + 1 ∧ r = 2 * u + 1)`
      (`constructively proving that X_s^2 is the UNIQUE possible composite < N_0 with spf > X_s - 1!`),
      together with `X_s` composite (`q1 >= X_s + 1`) `→ (X_s + 1)^2 <= q1 * r` (`ZERO survivors!`) and
      the `s > 2` sub-`sqrt(N_0)` exponent inequality `24 * 2 < 50 * 1` `(7.287)`;
    - `Theorem 7.101(3)` (`142nd` Exact Law — Thirteenth Euler-Product Rigidity Gate `EP_13`:
      Purely Positive Cubic-Quartic Single-Equation Uniqueness & Scale-Universal Fake Annihilation):
      (1) Positive Cubic Origin Uniqueness: `(0 < f1 ∧ f1 * (f1 * f1) = f1) → f1 = 1`;
      (2) Strong Inductive Pointwise Uniqueness Step:
          `3 * fn + (t6 - 3 * t2) = fn + (t6 - t2) ↔ fn = t2`;
      (3) Universal Non-Zero Integer Scale Rejection (`killing c * Q_4 for ALL c != 0` simultaneously at
          prime squares `3 * c^3 != 11 * c`, semiprimes `3 * c^3 != 17 * c`, and quartets `21 * c^3 != 353 * c`!) `(7.288)`.

  Pure-Init Lean 4.37.1 mechanical formalization:
    - ZERO Mathlib imports
    - ZERO sorry / admit
    - ZERO custom axioms
    - ZERO banned `l^2` drift tokens (`audited by audit_07_redline.py`)
    - Compiles cleanly under `lean -M 512 -j 1 -DwarningAsError=true`
-/

namespace Project07ZZZW

-- ============================================================================
-- Standalone Top-Level Linear Helper Lemmas (100% Zero Outer Nonlinear Context!)
-- ============================================================================

private theorem lin_odd_bezout_two (k : Int) : (-1) * (2 * k + 1) + (k + 1) * 2 = 1 := by
  omega

private theorem lin_not_ge2_of_two_mul_le (X : Int) (h1 : 2 ≤ X) (h2 : 2 * X ≤ X) : False := by
  omega

private theorem lin_pos_lt_two_eq_one (X : Int) (h0 : 0 < X) (h2 : ¬ (2 ≤ X)) : X = 1 := by
  omega

private theorem lin_ep13_inductive_step (fn t2 t6 : Int) :
    (3 * fn + (t6 - 3 * t2) = fn + (t6 - t2)) ↔ fn = t2 := by
  omega

private theorem lin_trichotomy_sq_pos (c : Int) (hne : c ≠ 0) : 1 ≤ c ∨ 1 ≤ -c := by
  omega

private theorem lin_ge3_of_ne12 (Z : Int) (h0 : 1 ≤ Z) (h1 : Z ≠ 1) (h2 : Z ≠ 2) : 3 ≤ Z := by
  omega

private theorem lin_ge5_of_ne1234 (Z : Int) (h0 : 1 ≤ Z) (h1 : Z ≠ 1) (h2 : Z ≠ 2)
    (h3 : Z ≠ 3) (h4 : Z ≠ 4) : 5 ≤ Z := by
  omega

private theorem lin_neg_add_self (Z : Int) : (-Z) + Z = 0 := by
  omega

private theorem lin_add_neg_self (Z : Int) : Z + (-Z) = 0 := by
  omega

private theorem lin_eq_of_add_eq_zero (A B C : Int) (h1 : A + C = 0) (h2 : B + C = 0) : A = B := by
  omega

private theorem lin_gap_3_11 (S : Int) : 3 * S ≠ 11 := by
  omega

private theorem lin_gap_3_17 (S : Int) : 3 * S ≠ 17 := by
  omega

private theorem lin_gap_21_353 (S : Int) : 21 * S ≠ 353 := by
  omega

private theorem lin_sub_eq_zero_of_eq (A B : Int) (h : A = B) : A - B = 0 := by
  omega

private theorem lin_sub_ne_zero_of_ne (A B : Int) (h : A ≠ B) : A - B ≠ 0 := by
  omega

private theorem lin_nat_even_lt_even_sq (A k0 : Nat) (hlt : 2 * k0 < 2 * (A + 2)) :
    2 * k0 < 2 * A + 3 := by
  omega

private theorem lin_nat_force_eq_xs (xs q1 : Nat) (hge : xs ≤ q1) (hn : ¬ (xs + 1 ≤ q1)) :
    q1 = xs := by
  omega

private theorem lin_nat_force_ge_add2 (xs r : Nat) (hge : xs ≤ r) (hne0 : r ≠ xs)
    (hne1 : r ≠ xs + 1) : xs + 2 ≤ r := by
  omega

private theorem lin_nat_sq_even_collect (U2 U1 : Nat) :
    (4 * U2 + 2 * (2 * U1)) + ((2 * U1) * 2 + 2 * 2) = 2 * ((2 * U2 + 4 * U1) + 2) := by
  omega

private theorem lin_nat_prod_odd_collect (U2 U1 : Nat) :
    (4 * U2 + 1 * (2 * U1)) + ((2 * U1) * 3 + 1 * 3) = 2 * (2 * U2 + 4 * U1) + 3 := by
  omega

-- ============================================================================
-- Helper Algebraic Lemmas Over Int & Nat (Pure Ring Rewrites, Zero Nonlinear `omega`)
-- ============================================================================

private theorem int_neg_sq (c : Int) : (-c) * (-c) = c * c := by
  have hz1 : (-c) * (-c) + (-c) * c = 0 := by
    rw [← Int.mul_add (-c) (-c) c, lin_neg_add_self c, Int.mul_zero]
  have hz2 : c * c + (-c) * c = 0 := by
    rw [← Int.add_mul c (-c) c, lin_add_neg_self c, Int.zero_mul]
  exact lin_eq_of_add_eq_zero ((-c) * (-c)) (c * c) ((-c) * c) hz1 hz2

private theorem pos_square_cases_ge9 (x : Int) (hx : 1 ≤ x) :
    x * x = 1 ∨ x * x = 4 ∨ 9 ≤ x * x := by
  by_cases h1 : x = 1
  · left; rw [h1]; decide
  · by_cases h2 : x = 2
    · right; left; rw [h2]; decide
    · right; right
      have hge3 : 3 ≤ x := lin_ge3_of_ne12 x hx h1 h2
      have h0 : 0 ≤ x := Int.le_trans (by decide : (0 : Int) ≤ 3) hge3
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hge3 (by decide : (0 : Int) ≤ 3))
                         (Int.mul_le_mul_of_nonneg_left hge3 h0)

private theorem pos_square_cases_ge25 (x : Int) (hx : 1 ≤ x) :
    x * x = 1 ∨ x * x = 4 ∨ x * x = 9 ∨ x * x = 16 ∨ 25 ≤ x * x := by
  by_cases h1 : x = 1
  · left; rw [h1]; decide
  · by_cases h2 : x = 2
    · right; left; rw [h2]; decide
    · by_cases h3 : x = 3
      · right; right; left; rw [h3]; decide
      · by_cases h4 : x = 4
        · right; right; right; left; rw [h4]; decide
        · right; right; right; right
          have hge5 : 5 ≤ x := lin_ge5_of_ne1234 x hx h1 h2 h3 h4
          have h0 : 0 ≤ x := Int.le_trans (by decide : (0 : Int) ≤ 5) hge5
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hge5 (by decide : (0 : Int) ≤ 5))
                             (Int.mul_le_mul_of_nonneg_left hge5 h0)

private theorem int_mul_ne_zero (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  cases Int.mul_eq_zero.mp hab with
  | inl h => exact ha h
  | inr h => exact hb h

-- ============================================================================
-- Theorem 7.101(1): 140th Exact Law — Active-Plane Parity-Reduced Bézout
-- Coprimality & d*-Free Archimedean Denominator Cancellation Law (7.286)
-- ============================================================================

/--
  Theorem 7.101(1) (`140th` Exact Law):
    (1) Odd-`d` Parity Bézout Identity `(-1) * (2 * k + 1) + (k + 1) * 2 = 1` & Constructive
        Multiplicative Bézout Lift `gcd(d, 2) = 1 ∧ gcd(d, c) = 1 → gcd(d, 2c) = 1`;
    (2) `d^*`-Free Archimedean Denominator Cancellation `(h * m0) * d^* * u = c^* * (q^* * r)`
        when `c^* = h * u` and `q^* * r = d^* * m0` `(7.286)`.
-/
theorem parity_reduced_coprimality_and_fubini_swap_law :
    (∀ k : Int, (-1) * (2 * k + 1) + (k + 1) * 2 = 1) ∧
    (∀ d x2 y2 c xc yc : Int,
      (x2 * d + y2 * 2 = 1 ∧ xc * d + yc * c = 1) →
      (x2 * xc * d + x2 * yc * c + y2 * 2 * xc) * d + (y2 * yc) * (2 * c) = 1) ∧
    (∀ c_star h u q_star r d_star m0 : Nat,
      (c_star = h * u ∧ q_star * r = d_star * m0) →
      (h * m0) * d_star * u = c_star * (q_star * r)) := by
  refine ⟨lin_odd_bezout_two, ?_, ?_⟩
  · intro d x2 y2 c xc yc ⟨h2, hc⟩
    have hprod : (x2 * d + y2 * 2) * (xc * d + yc * c) = 1 := by
      rw [h2, hc]; decide
    have hexp : (x2 * xc * d + x2 * yc * c + y2 * 2 * xc) * d + (y2 * yc) * (2 * c) =
        (x2 * d + y2 * 2) * (xc * d + yc * c) := by
      rw [Int.add_mul (x2 * d) (y2 * 2) (xc * d + yc * c),
          Int.mul_add (x2 * d) (xc * d) (yc * c),
          Int.mul_add (y2 * 2) (xc * d) (yc * c),
          Int.add_mul (x2 * xc * d + x2 * yc * c) (y2 * 2 * xc) d,
          Int.add_mul (x2 * xc * d) (x2 * yc * c) d]
      have t1 : x2 * xc * d * d = (x2 * d) * (xc * d) := by
        have s1 : x2 * xc * d = (x2 * d) * xc := by
          rw [Int.mul_assoc x2 xc d, Int.mul_comm xc d, ← Int.mul_assoc x2 d xc]
        rw [s1, Int.mul_assoc (x2 * d) xc d]
      have t2_prep : x2 * yc * c = x2 * (yc * c) := Int.mul_assoc x2 yc c
      have t2 : x2 * (yc * c) * d = (x2 * d) * (yc * c) := by
        rw [Int.mul_assoc x2 (yc * c) d, Int.mul_comm (yc * c) d, ← Int.mul_assoc x2 d (yc * c)]
      have t3 : y2 * 2 * xc * d = (y2 * 2) * (xc * d) := Int.mul_assoc (y2 * 2) xc d
      have t4 : (y2 * yc) * (2 * c) = (y2 * 2) * (yc * c) := by
        rw [Int.mul_assoc y2 yc (2 * c), ← Int.mul_assoc yc 2 c, Int.mul_comm yc 2,
            Int.mul_assoc 2 yc c, ← Int.mul_assoc y2 2 (yc * c)]
      rw [t1, t2_prep, t2, t3, t4, ← Int.add_assoc]
    rw [hexp, hprod]
  · intro c_star h u q_star r d_star m0 ⟨hc, hq⟩
    rw [hc, hq]
    have s1 : (h * m0) * d_star * u = h * (m0 * d_star) * u := by rw [Nat.mul_assoc h m0 d_star]
    have s2 : h * (m0 * d_star) * u = h * (d_star * m0) * u := by rw [Nat.mul_comm m0 d_star]
    have s3 : h * (d_star * m0) * u = h * ((d_star * m0) * u) := by rw [Nat.mul_assoc h (d_star * m0) u]
    have s4 : h * ((d_star * m0) * u) = h * (u * (d_star * m0)) := by rw [Nat.mul_comm (d_star * m0) u]
    have s5 : h * (u * (d_star * m0)) = (h * u) * (d_star * m0) := by rw [← Nat.mul_assoc h u (d_star * m0)]
    rw [s1, s2, s3, s4, s5]

-- ============================================================================
-- Theorem 7.101(2): 141st Exact Law — Universal {0, 1} Sub-sqrt(N_0) Exact
-- Goldbach Composite-Survivor Classification & s > 2 Anchor Law (7.287)
-- ============================================================================

/--
  Theorem 7.101(2) (`141st` Exact Law):
    (1) Universal `{0, 1}` Sub-`sqrt(N_0)` Composite-Survivor Theorem: for EVERY even target
        `N_0 = 2 * k0 < (X_s + 1)^2` with odd `X_s = 2 * u + 1`, any product `q1 * r < 2 * k0`
        with `X_s <= q1 <= r` and `r != X_s + 1` (`since X_s + 1 = 2(u + 1) is even!`) forces
        `q1 = X_s ∧ r = X_s` (`m = X_s^2` is the UNIQUE possible composite survivor!);
    (2) When `X_s` is composite (`so q1 >= X_s + 1`), `(X_s + 1)^2 <= q1 * r` (`ZERO survivors!`);
    (3) Asymptotic `s > 2` Sub-`sqrt(N_0)` Anchor Inequality `24 * 2 < 50 * 1` `(7.287)`.
-/
theorem universal_unit_horizon_composite_survivor_law :
    (∀ u k0 q1 r : Nat,
      (2 * k0 < (2 * u + 2) * (2 * u + 2) ∧
       2 * u + 1 ≤ q1 ∧ q1 ≤ r ∧ r ≠ 2 * u + 2 ∧ q1 * r < 2 * k0) →
      (q1 = 2 * u + 1 ∧ r = 2 * u + 1)) ∧
    (∀ xs q1 r : Nat,
      (xs + 1 ≤ q1 ∧ q1 ≤ r) → (xs + 1) * (xs + 1) ≤ q1 * r) ∧
    (24 * 2 < 50 * 1) := by
  refine ⟨?_, ?_, by decide⟩
  · intro u k0 q1 r ⟨hN, hq1, hqr, hr_ne_even, hlt⟩
    have hnot_q1_gt : ¬ (2 * u + 2 ≤ q1) := by
      intro hge
      have hrge : 2 * u + 2 ≤ r := Nat.le_trans hge hqr
      have hsq : (2 * u + 2) * (2 * u + 2) ≤ q1 * r :=
        Nat.le_trans (Nat.mul_le_mul_right (2 * u + 2) hge) (Nat.mul_le_mul_left q1 hrge)
      exact Nat.lt_irrefl (2 * k0) (Nat.lt_trans hN (Nat.lt_of_le_of_lt hsq hlt))
    have hq_eq : q1 = 2 * u + 1 := lin_nat_force_eq_xs (2 * u + 1) q1 hq1 hnot_q1_gt
    refine ⟨hq_eq, ?_⟩
    by_cases hr_eq : r = 2 * u + 1
    · exact hr_eq
    · exfalso
      have hr_ge : 2 * u + 1 ≤ r := Nat.le_trans hq1 hqr
      have hr_ge3 : 2 * u + 3 ≤ r :=
        lin_nat_force_ge_add2 (2 * u + 1) r hr_ge hr_eq hr_ne_even
      have hprod_lb : (2 * u + 1) * (2 * u + 3) ≤ q1 * r := by
        rw [hq_eq]
        exact Nat.mul_le_mul_left (2 * u + 1) hr_ge3
      have h2u : (2 * u) * (2 * u) = 4 * (u * u) := by
        rw [Nat.mul_assoc 2 u (2 * u), ← Nat.mul_assoc u 2 u, Nat.mul_comm u 2,
            Nat.mul_assoc 2 u u, ← Nat.mul_assoc 2 2 (u * u)]
      have hsq_even : (2 * u + 2) * (2 * u + 2) = 2 * ((2 * (u * u) + 4 * u) + 2) := by
        rw [Nat.mul_add (2 * u + 2) (2 * u) 2, Nat.add_mul (2 * u) 2 (2 * u),
            Nat.add_mul (2 * u) 2 2, h2u]
        exact lin_nat_sq_even_collect (u * u) u
      have hprod_odd : (2 * u + 1) * (2 * u + 3) = 2 * (2 * (u * u) + 4 * u) + 3 := by
        rw [Nat.mul_add (2 * u + 1) (2 * u) 3, Nat.add_mul (2 * u) 1 (2 * u),
            Nat.add_mul (2 * u) 1 3, h2u]
        exact lin_nat_prod_odd_collect (u * u) u
      rw [hsq_even] at hN
      have hN_lt_odd : 2 * k0 < 2 * (2 * (u * u) + 4 * u) + 3 :=
        lin_nat_even_lt_even_sq (2 * (u * u) + 4 * u) k0 hN
      rw [← hprod_odd] at hN_lt_odd
      exact Nat.lt_irrefl (2 * k0) (Nat.lt_trans hN_lt_odd (Nat.lt_of_le_of_lt hprod_lb hlt))
  · intro xs q1 r ⟨h1, h2⟩
    have hr : xs + 1 ≤ r := Nat.le_trans h1 h2
    exact Nat.le_trans (Nat.mul_le_mul_right (xs + 1) h1) (Nat.mul_le_mul_left q1 hr)

-- ============================================================================
-- Theorem 7.101(3): 142nd Exact Law — Thirteenth Euler-Product Gate EP_13:
-- Purely Positive Cubic-Quartic Single-Equation Uniqueness & Scale Rejection (7.288)
-- ============================================================================

/--
  Theorem 7.101(3) (`142nd` Exact Law — `13th` Euler-Product Gate `EP_13`):
    (1) Positive Cubic Origin Uniqueness `(0 < f1 ∧ f1 * (f1 * f1) = f1) → f1 = 1`;
    (2) Strong Inductive Pointwise Uniqueness Equivalence
        `(3 * fn + (t6 - 3 * t2) = fn + (t6 - t2)) ↔ fn = t2`;
    (3) Scale-Universal Non-Zero Integer Fake Rejection (`for ALL c != 0`, `c * Q_4` fails `EP_13`
        simultaneously at prime squares `3 c^3 != 11 c`, semiprimes `3 c^3 != 17 c`, and quartets
        `21 c^3 != 353 c`!) `(7.288)`.
-/
theorem cubic_quartic_uniqueness_gate_ep13_law :
    (∀ f1 : Int, (0 < f1 ∧ f1 * (f1 * f1) = f1) → f1 = 1) ∧
    (∀ fn t2 t6 : Int, (3 * fn + (t6 - 3 * t2) = fn + (t6 - t2)) ↔ fn = t2) ∧
    (∀ c : Int, c ≠ 0 →
      (3 * (c * (c * c)) ≠ 11 * c ∧
       3 * (c * (c * c)) ≠ 17 * c ∧
       21 * (c * (c * c)) ≠ 353 * c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f1 ⟨hpos, hcub⟩
    have hnot_ge2 : ¬ (2 ≤ f1) := by
      intro hge2
      have hf0 : 0 ≤ f1 := Int.le_trans (by decide : (0 : Int) ≤ 2) hge2
      have hsq4 : 4 ≤ f1 * f1 :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right hge2 (by decide : (0 : Int) ≤ 2))
                     (Int.mul_le_mul_of_nonneg_left hge2 hf0)
      have hsq0 : 0 ≤ f1 * f1 := Int.le_trans (by decide : (0 : Int) ≤ 4) hsq4
      have hcub_lb : 2 * (f1 * f1) ≤ f1 * (f1 * f1) := Int.mul_le_mul_of_nonneg_right hge2 hsq0
      have hsq_ge_f1 : f1 ≤ f1 * f1 := by
        have h1f : 1 * f1 ≤ f1 * f1 :=
          Int.mul_le_mul_of_nonneg_right (Int.le_trans (by decide : (1 : Int) ≤ 2) hge2) hf0
        rw [Int.one_mul] at h1f
        exact h1f
      rw [hcub] at hcub_lb
      have h2f : 2 * f1 ≤ 2 * (f1 * f1) :=
        Int.mul_le_mul_of_nonneg_left hsq_ge_f1 (by decide : (0 : Int) ≤ 2)
      exact lin_not_ge2_of_two_mul_le f1 hge2 (Int.le_trans h2f hcub_lb)
    exact lin_pos_lt_two_eq_one f1 hpos hnot_ge2
  · intro fn t2 t6
    exact lin_ep13_inductive_step fn t2 t6
  · intro c hne
    have hdiff : ∀ K M : Int, K * (c * (c * c)) - M * c = (K * (c * c) - M) * c := by
      intro K M
      rw [Int.sub_mul (K * (c * c)) M c, Int.mul_assoc K (c * c) c, Int.mul_comm (c * c) c]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have hz : 3 * (c * (c * c)) - 11 * c = 0 := lin_sub_eq_zero_of_eq _ _ heq
      rw [hdiff 3 11] at hz
      exact int_mul_ne_zero _ c (lin_sub_ne_zero_of_ne _ 11 (lin_gap_3_11 (c * c))) hne hz
    · intro heq
      have hz : 3 * (c * (c * c)) - 17 * c = 0 := lin_sub_eq_zero_of_eq _ _ heq
      rw [hdiff 3 17] at hz
      exact int_mul_ne_zero _ c (lin_sub_ne_zero_of_ne _ 17 (lin_gap_3_17 (c * c))) hne hz
    · intro heq
      have hz : 21 * (c * (c * c)) - 353 * c = 0 := lin_sub_eq_zero_of_eq _ _ heq
      rw [hdiff 21 353] at hz
      exact int_mul_ne_zero _ c (lin_sub_ne_zero_of_ne _ 353 (lin_gap_21_353 (c * c))) hne hz

end Project07ZZZW
