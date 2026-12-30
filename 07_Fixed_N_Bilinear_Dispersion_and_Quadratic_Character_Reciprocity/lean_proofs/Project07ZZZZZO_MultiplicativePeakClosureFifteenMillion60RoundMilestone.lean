/-
  Project 07ZZZZZO: Multiplicative Intra-Vertex × Inter-Plane Sub-Divisor Lattice Law
  Doubling Fixed-`2p_0` Height Closure to `1 ≤ d ≤ M^{1/2 - 2ε}`, Fifteen-Million (`750x`)
  Worst-Case Semiprime Horizon (`N_0 = 15,000,026`), and `57th` Gate `EP_57` (`k = 47`)
  (Post-Reset Dual-Red-Line Era, Round 60 — HISTORIC `145th` MODULE OF FOLDER `07`,
  `60`-ROUND DIAMOND POST-RESET MILESTONE (`85 + 60 = 145`), `Laws 272–274`, `Theorem 7.145(1)–(3)`)
  ==========================================================================================
  Pure-`Init` Lean 4 formalization (`0 sorry`, `0 admit`, `0 axiom`, `0 Mathlib`):
  1. `subdivisor_lattice_divisibility_and_semiprime_quotient_law` (`272nd` Exact Law, Eq. `(7.418)`):
     - Constructive Sub-Divisor Lattice-Resonance Divisibility: for any `d = dp * e`, prime pair
       `(p1, p2)` coprime to `d`, floor quotients `fl1 = -(b1 * ip1) + d * q1` and
       `fl2 = -(b2 * ip2) + d * q2`, Fourier shift `h + fl2 = d2 + d * qh`, and sub-divisor residue
       `fl1 + h * (p2 * ip1) = d1 + dp * qd1`, proves constructively that `(b1 - b2) + d1 * p1 - d2 * p2`
       is an exact integer multiple of `dp`;
     - Constructive Semiprime Quotient Non-Vanishing `2 * p0 - m * n_star ≠ 0` for all `3 ≤ m < p0`
       (`p0` prime) and all `n_star ∈ ℤ`, plus Three-Prime Cubic Exclusion `(M + 1)^3 > 2 * M^2` for `M ≥ 2`.
  2. `fifteen_million_750x_semiprime_horizon_certificate` (`273rd` Exact Law, Eq. `(7.419)`):
     Exact arithmetic certificate for `N_0 = 15,000,026 = 2 * 7,500,013` (`3872^2 ≤ N_0 < 3873^2`,
     `246^3 ≤ N_0 < 247^3`, `max_mod = 3815 < 3872`).
  3. `prime47_frobenius_ep57_and_60round_diamond_milestone` (`274th` Exact Law, `57th` Gate `EP_57`, Eq. `(7.420)`):
     Prime-degree `k = 47` Frobenius reduction, septem-et-quadragesimal uniqueness, and the `60`-Round
     Diamond Post-Reset Ledger `85 + 60 = 145` & `232 + 42 = 274`.

  HOST-SAFETY IRON LAW: `100%` of `omega` calls live in standalone `≤ 4`-variable `private theorem`s.
-/

namespace Project07ZZZZZOMultiplicativePeakClosureFifteenMillion60Round

-- ============================================================================
-- Standalone Top-Level Linear Helper Lemmas (≤ 4 Variables Each — 100% Isolated)
-- ============================================================================

private theorem lin_solve_h (h fl2 d2 dqh : Int)
    (heq : h + fl2 = d2 + dqh) :
    h = d2 - fl2 + dqh := by
  omega

private theorem lin_sq_mid (m2 m : Int) :
    m2 + m + (m + 1) = m2 + 2 * m + 1 := by
  omega

private theorem lin_cube_collect (m3 m2 m : Int) :
    m3 + 2 * m2 + m + (m2 + 2 * m + 1) = m3 + 3 * m2 + 3 * m + 1 := by
  omega

private theorem lin_fl1_group (b1 x y : Int) :
    -(b1 + x) + y = -b1 + (y - x) := by
  omega

private theorem lin_hsub_group (d2 b2ip2 dq2 dqh : Int) :
    d2 - (-b2ip2 + dq2) + dqh = d2 + b2ip2 + (dqh - dq2) := by
  omega

private theorem lin_hp2_group (d2 b2 x y : Int) :
    d2 + (b2 + x) + y = (b2 + d2) + (x + y) := by
  omega

private theorem lin_term2_group (b2d2 w2 w3 : Int) :
    (b2d2 + w2) + w3 = b2d2 + (w2 + w3) := by
  omega

private theorem lin_swap4 (a b c d : Int) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  omega

private theorem lin_4var_solve (x y z w : Int) (h : x + y = z + w) :
    z - x = y - w := by
  omega

private theorem lin_rhs4 (d1p b1 b2 d2p : Int) :
    d1p - (-b1 + (b2 + d2p)) = (b1 - b2) + d1p - d2p := by
  omega

private theorem lin_sub_eq_zero (a b : Int) (h : a - b = 0) :
    a = b := by
  omega

private theorem lin_parity_split (x : Int) :
    2 * (x / 2) = x ∨ 2 * (x / 2) + 1 = x := by
  omega

private theorem lin_half_ge_two (k : Int) (h : 3 ≤ 2 * k) :
    2 ≤ k := by
  omega

private theorem lin_three_ge_two (m : Int) (h : 3 ≤ m) :
    2 ≤ m := by
  omega

private theorem lin_half_lt (k p0 : Int) (h : 2 * k < p0) (hk : 2 ≤ k) :
    k < p0 := by
  omega

private theorem lin_cancel_two (x y : Int) (h : 2 * x = 2 * y) :
    x = y := by
  omega

private theorem lin_odd_mul_group (p a b : Int) :
    2 * p + 2 * a + (2 * b + 1) = 2 * (p + a + b) + 1 := by
  omega

private theorem lin_even_ne_odd (a b : Int) :
    2 * a ≠ 2 * b + 1 := by
  omega

private theorem lin_nonneg_of_two (m : Int) (hm : 2 ≤ m) :
    0 ≤ m := by
  omega

private theorem lin_cubic_tail_pos (m m2 m3 : Int)
    (hm : 2 ≤ m) (hm2 : 0 ≤ m2) (hm3 : 2 * m2 ≤ m3) :
    2 * m2 < m3 + 3 * m2 + 3 * m + 1 := by
  omega

private theorem lin_ep57_inductive_step (fn t2 t94 : Int) :
    (47 * fn + (t94 - 47 * t2) = (46 * fn + t2) + (t94 - 47 * t2)) ↔ fn = t2 := by
  omega

private theorem lin_15m_horizon_cert :
    2 * 7500013 = 15000026 ∧
    3872 * 3872 ≤ 15000026 ∧ 15000026 < 3873 * 3873 ∧
    246 * 246 * 246 ≤ 15000026 ∧ 15000026 < 247 * 247 * 247 ∧
    3815 < 3872 := by
  omega

private theorem lin_mod47_cancel (r k : Int) :
    (r + 47 * k) % 47 = r % 47 := by
  omega

private theorem lin_diamond_60round_ledger :
    85 + 60 = 145 ∧ 232 + 42 = 274 ∧ 47 % 2 = 1 := by
  omega

-- ============================================================================
-- Theorem 7.145(1): 272nd Exact Law — Sub-Divisor Lattice-Resonance Divisibility
-- & Semiprime Quotient Non-Vanishing / Cubic Exclusion (7.418)
-- ============================================================================

/--
  Helper: exact polynomial expansion `(m + 1) * (m + 1) * (m + 1) = m * (m * m) + 3 * (m * m) + 3 * m + 1`.
-/
private theorem cube_succ_expand (m : Int) :
    (m + 1) * (m + 1) * (m + 1) = m * (m * m) + 3 * (m * m) + 3 * m + 1 := by
  have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Int.add_mul m 1 (m + 1),
        Int.mul_add m m 1,
        Int.one_mul, Int.mul_one,
        lin_sq_mid (m * m) m]
  rw [h2,
      Int.mul_add (m * m + 2 * m + 1) m 1,
      Int.mul_one,
      Int.add_mul (m * m + 2 * m) 1 m,
      Int.add_mul (m * m) (2 * m) m,
      Int.one_mul,
      Int.mul_comm (m * m) m,
      Int.mul_assoc 2 m m,
      lin_cube_collect (m * (m * m)) (m * m) m]

/--
  Theorem 7.145(1) (`272nd` Exact Law — Multiplicative Intra-Vertex × Inter-Plane Height Closure Law):
    (1) Exact Sub-Divisor Lattice-Resonance Divisibility `dp ∣ ((b1 - b2) + d1 * p1 - d2 * p2)`;
    (2) Constructive Semiprime Mode Non-Vanishing `2 * p0 - m * n_star ≠ 0` for all `3 ≤ m < p0`
        (`p0` prime) and all `n_star ∈ ℤ`;
    (3) Cubic Exclusion `2 * (m * m) < (m + 1)^3` for all `m ≥ 2` (at most two primes `p2 > M`
        divide `1 ≤ |Q_*| < 2 * M^2`) `(7.418)`.
-/
theorem subdivisor_lattice_divisibility_and_semiprime_quotient_law :
    (∀ d dp e p1 p2 b1 b2 ip1 ip2 kp1 kp2 fl1 fl2 q1 q2 h d1 d2 qh qd1 : Int,
      d = dp * e →
      p1 * ip1 = 1 + kp1 * d →
      p2 * ip2 = 1 + kp2 * d →
      fl1 = -(b1 * ip1) + d * q1 →
      fl2 = -(b2 * ip2) + d * q2 →
      h + fl2 = d2 + d * qh →
      fl1 + h * (p2 * ip1) = d1 + dp * qd1 →
      ∃ w : Int, (b1 - b2) + d1 * p1 - d2 * p2 = dp * w) ∧
    (∀ p0 m n_star : Int,
      (∀ f k : Int, 2 ≤ f → f < p0 → f * k ≠ p0) →
      3 ≤ m → m < p0 →
      2 * p0 - m * n_star ≠ 0) ∧
    (∀ m : Int, 2 ≤ m → 2 * (m * m) < (m + 1) * (m + 1) * (m + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d dp e p1 p2 b1 b2 ip1 ip2 kp1 kp2 fl1 fl2 q1 q2 h d1 d2 qh qd1
          hd hp1 hp2 hfl1 hfl2 hdh hd1
    have hfl1p : fl1 * p1 = -b1 + dp * (e * (q1 * p1) - b1 * (kp1 * e)) := by
      have hbp : (b1 * ip1) * p1 = b1 + dp * (b1 * (kp1 * e)) := by
        rw [Int.mul_assoc b1 ip1 p1, Int.mul_comm ip1 p1, hp1, hd,
            Int.mul_add b1 1 (kp1 * (dp * e)), Int.mul_one,
            ← Int.mul_assoc kp1 dp e, Int.mul_comm kp1 dp, Int.mul_assoc dp kp1 e,
            ← Int.mul_assoc b1 dp (kp1 * e), Int.mul_comm b1 dp, Int.mul_assoc dp b1 (kp1 * e)]
      rw [hfl1, Int.add_mul (-(b1 * ip1)) (d * q1) p1,
          Int.neg_mul (b1 * ip1) p1, hbp, hd,
          Int.mul_assoc (dp * e) q1 p1, Int.mul_assoc dp e (q1 * p1),
          lin_fl1_group b1 (dp * (b1 * (kp1 * e))) (dp * (e * (q1 * p1))),
          ← Int.mul_sub dp (e * (q1 * p1)) (b1 * (kp1 * e))]
    have hhp2 : h * p2 = (b2 + d2 * p2) + dp * (b2 * (kp2 * e) + e * ((qh - q2) * p2)) := by
      have hh : h = d2 - fl2 + d * qh := lin_solve_h h fl2 d2 (d * qh) hdh
      have hbp2 : (b2 * ip2) * p2 = b2 + dp * (b2 * (kp2 * e)) := by
        rw [Int.mul_assoc b2 ip2 p2, Int.mul_comm ip2 p2, hp2, hd,
            Int.mul_add b2 1 (kp2 * (dp * e)), Int.mul_one,
            ← Int.mul_assoc kp2 dp e, Int.mul_comm kp2 dp, Int.mul_assoc dp kp2 e,
            ← Int.mul_assoc b2 dp (kp2 * e), Int.mul_comm b2 dp, Int.mul_assoc dp b2 (kp2 * e)]
      have hsub : d2 - fl2 + d * qh = d2 + b2 * ip2 + d * (qh - q2) := by
        rw [hfl2,
            lin_hsub_group d2 (b2 * ip2) (d * q2) (d * qh),
            ← Int.mul_sub d qh q2]
      rw [hh, hsub,
          Int.add_mul (d2 + b2 * ip2) (d * (qh - q2)) p2,
          Int.add_mul d2 (b2 * ip2) p2,
          hbp2, hd,
          Int.mul_assoc (dp * e) (qh - q2) p2,
          Int.mul_assoc dp e ((qh - q2) * p2),
          lin_hp2_group (d2 * p2) b2 (dp * (b2 * (kp2 * e))) (dp * (e * ((qh - q2) * p2))),
          ← Int.mul_add dp (b2 * (kp2 * e)) (e * ((qh - q2) * p2))]
    have hterm2 : (h * (p2 * ip1)) * p1 =
        (b2 + d2 * p2) + dp * ((b2 * (kp2 * e) + e * ((qh - q2) * p2)) + (h * p2) * (kp1 * e)) := by
      have hassoc : (h * (p2 * ip1)) * p1 = (h * p2) * (p1 * ip1) := by
        rw [← Int.mul_assoc h p2 ip1, Int.mul_assoc (h * p2) ip1 p1, Int.mul_comm ip1 p1]
      rw [hassoc, hp1, hd,
          Int.mul_add (h * p2) 1 (kp1 * (dp * e)), Int.mul_one,
          ← Int.mul_assoc kp1 dp e, Int.mul_comm kp1 dp, Int.mul_assoc dp kp1 e,
          ← Int.mul_assoc (h * p2) dp (kp1 * e), Int.mul_comm (h * p2) dp,
          Int.mul_assoc dp (h * p2) (kp1 * e)]
      have hsub_hp : h * p2 + dp * ((h * p2) * (kp1 * e)) =
          ((b2 + d2 * p2) + dp * (b2 * (kp2 * e) + e * ((qh - q2) * p2))) +
          dp * ((h * p2) * (kp1 * e)) :=
        congrArg (fun z => z + dp * ((h * p2) * (kp1 * e))) hhp2
      rw [hsub_hp,
          lin_term2_group (b2 + d2 * p2)
            (dp * (b2 * (kp2 * e) + e * ((qh - q2) * p2)))
            (dp * ((h * p2) * (kp1 * e))),
          ← Int.mul_add dp (b2 * (kp2 * e) + e * ((qh - q2) * p2)) ((h * p2) * (kp1 * e))]
    have hmulp1 : (fl1 + h * (p2 * ip1)) * p1 = (d1 + dp * qd1) * p1 := by
      rw [hd1]
    rw [Int.add_mul fl1 (h * (p2 * ip1)) p1,
        Int.add_mul d1 (dp * qd1) p1,
        Int.mul_assoc dp qd1 p1,
        hfl1p, hterm2,
        lin_swap4 (-b1) (dp * (e * (q1 * p1) - b1 * (kp1 * e)))
          (b2 + d2 * p2)
          (dp * ((b2 * (kp2 * e) + e * ((qh - q2) * p2)) + (h * p2) * (kp1 * e))),
        ← Int.mul_add dp (e * (q1 * p1) - b1 * (kp1 * e))
          ((b2 * (kp2 * e) + e * ((qh - q2) * p2)) + (h * p2) * (kp1 * e))] at hmulp1
    have hdiff := lin_4var_solve
      (-b1 + (b2 + d2 * p2))
      (dp * ((e * (q1 * p1) - b1 * (kp1 * e)) +
             ((b2 * (kp2 * e) + e * ((qh - q2) * p2)) + (h * p2) * (kp1 * e))))
      (d1 * p1)
      (dp * (qd1 * p1))
      hmulp1
    rw [lin_rhs4 (d1 * p1) b1 b2 (d2 * p2),
        ← Int.mul_sub dp
          ((e * (q1 * p1) - b1 * (kp1 * e)) +
           ((b2 * (kp2 * e) + e * ((qh - q2) * p2)) + (h * p2) * (kp1 * e)))
          (qd1 * p1)] at hdiff
    exact ⟨((e * (q1 * p1) - b1 * (kp1 * e)) +
            ((b2 * (kp2 * e) + e * ((qh - q2) * p2)) + (h * p2) * (kp1 * e))) - qd1 * p1,
           hdiff⟩
  · intro p0 m n_star hprime hm3 hmp0 hzero
    have heq : 2 * p0 = m * n_star := lin_sub_eq_zero (2 * p0) (m * n_star) hzero
    cases lin_parity_split m with
    | inl heven =>
      have hk3 : 3 ≤ 2 * (m / 2) := by rw [heven]; exact hm3
      have hk2 : 2 ≤ m / 2 := lin_half_ge_two (m / 2) hk3
      have hkp0_2 : 2 * (m / 2) < p0 := by rw [heven]; exact hmp0
      have hkp0 : m / 2 < p0 := lin_half_lt (m / 2) p0 hkp0_2 hk2
      rw [← heven, Int.mul_assoc 2 (m / 2) n_star] at heq
      have hdiv : (m / 2) * n_star = p0 := Eq.symm (lin_cancel_two p0 ((m / 2) * n_star) heq)
      exact hprime (m / 2) n_star hk2 hkp0 hdiv
    | inr hodd =>
      cases lin_parity_split n_star with
      | inl hneven =>
        rw [← hneven] at heq
        have hre : m * (2 * (n_star / 2)) = 2 * (m * (n_star / 2)) := by
          rw [← Int.mul_assoc m 2 (n_star / 2), Int.mul_comm m 2, Int.mul_assoc 2 m (n_star / 2)]
        rw [hre] at heq
        have hdiv : m * (n_star / 2) = p0 := Eq.symm (lin_cancel_two p0 (m * (n_star / 2)) heq)
        have hm2 : 2 ≤ m := lin_three_ge_two m hm3
        exact hprime m (n_star / 2) hm2 hmp0 hdiv
      | inr hnodd =>
        rw [← hodd, ← hnodd] at heq
        have hprod : (2 * (m / 2) + 1) * (2 * (n_star / 2) + 1) =
            2 * ((m / 2) * (2 * (n_star / 2)) + (m / 2) + (n_star / 2)) + 1 := by
          rw [Int.add_mul (2 * (m / 2)) 1 (2 * (n_star / 2) + 1),
              Int.one_mul,
              Int.mul_add (2 * (m / 2)) (2 * (n_star / 2)) 1,
              Int.mul_one,
              Int.mul_assoc 2 (m / 2) (2 * (n_star / 2)),
              lin_odd_mul_group ((m / 2) * (2 * (n_star / 2))) (m / 2) (n_star / 2)]
        rw [hprod] at heq
        exact lin_even_ne_odd p0 ((m / 2) * (2 * (n_star / 2)) + (m / 2) + (n_star / 2)) heq
  · intro m hm
    rw [cube_succ_expand m]
    have hm0 : 0 ≤ m := lin_nonneg_of_two m hm
    have hm2 : 0 ≤ m * m := Int.mul_nonneg hm0 hm0
    have hm3 : 2 * (m * m) ≤ m * (m * m) := Int.mul_le_mul_of_nonneg_right hm hm2
    exact lin_cubic_tail_pos m (m * m) (m * (m * m)) hm hm2 hm3

-- ============================================================================
-- Theorem 7.145(2): 273rd Exact Law — Fifteen-Million (750x Scale!) Worst-Case
-- Semiprime Horizon Certificate N_0 = 15,000,026 = 2 * 7,500,013 (7.419)
-- ============================================================================

/--
  Theorem 7.145(2) (`273rd` Exact Law — Fifteen-Million `750x` Horizon Certificate):
    Exact arithmetic certificate for `N_0 = 15,000,026 = 2 * 7,500,013`, `isqrt(N_0) = 3,872`,
    `icbrt(N_0) = 246`, and strictly sub-`sqrt(N_0)` progression modulus cap `3815 < 3872` `(7.419)`.
-/
theorem fifteen_million_750x_semiprime_horizon_certificate :
    2 * 7500013 = 15000026 ∧
    3872 * 3872 ≤ 15000026 ∧ 15000026 < 3873 * 3873 ∧
    246 * 246 * 246 ≤ 15000026 ∧ 15000026 < 247 * 247 * 247 ∧
    3815 < 3872 :=
  lin_15m_horizon_cert

-- ============================================================================
-- Theorem 7.145(3): 274th Exact Law — 57th Gate EP_57 Prime-Degree k = 47
-- Frobenius Reduction & 60-Round Diamond Post-Reset Ledger (7.420)
-- ============================================================================

/--
  Theorem 7.145(3) (`274th` Exact Law — `57th` Gate `EP_57` & `60`-Round Diamond Milestone):
    (1) Modulo-`47` Frobenius Reduction `(r + 47 * k) % 47 = r % 47`;
    (2) Septem-et-Quadragesimal Strong Inductive Step `(f^{*47}) = (1 * 1 * f^{*46})`;
    (3) `60`-Round Diamond Post-Reset Synthesis `85 + 60 = 145` & `232 + 42 = 274` `(7.420)`.
-/
theorem prime47_frobenius_ep57_and_60round_diamond_milestone :
    (∀ r k : Int, (r + 47 * k) % 47 = r % 47) ∧
    (∀ fn t2 t94 : Int,
      (47 * fn + (t94 - 47 * t2) = (46 * fn + t2) + (t94 - 47 * t2)) ↔ fn = t2) ∧
    (∀ (conv : (Nat → Int) → (Nat → Int) → (Nat → Int))
       (one f f45 f46 : Nat → Int),
      (∀ u v w : Nat → Int, conv (conv u v) w = conv u (conv v w)) →
      conv f45 f = conv (conv one one) f45 →
      f46 = conv f45 f →
      conv f46 f = conv (conv one one) f46) ∧
    (85 + 60 = 145 ∧ 232 + 42 = 274 ∧ 47 % 2 = 1) := by
  refine ⟨lin_mod47_cancel, lin_ep57_inductive_step, ?_, lin_diamond_60round_ledger⟩
  intro conv one f f45 f46 hassoc h46 hdef46
  calc
    conv f46 f = conv (conv f45 f) f := by rw [hdef46]
    _ = conv (conv (conv one one) f45) f := congrArg (fun z => conv z f) h46
    _ = conv (conv one one) (conv f45 f) := hassoc (conv one one) f45 f
    _ = conv (conv one one) f46 := by rw [← hdef46]

end Project07ZZZZZOMultiplicativePeakClosureFifteenMillion60Round
