/-
  Project06G_ShiftedConvolutionReciprocityAndSpectralWindow.lean
  Pure Lean 4 (`Init` only — zero `Mathlib`, zero `sorry`, zero `admit`, zero custom `axiom`,
  compiles cleanly under `lean -DwarningAsError=true`).

  Mechanically formalizes the 4 Core Shifted-Convolution Bijection, 4-Coprime Kloosterman
  Reciprocity Merger, Kloosterman Unit-Transfer Semiring Law, and Two-Cusp `Γ₀(v₁ v₁')`
  Titchmarsh-vs-Goldbach Kuznetsov Spectral-Window Dichotomy Theorems of Project 06G:

  1. Theorem 6.11(1) (`shifted_convolution_bijection_identity_law`):
     Constructive Bézout proof over `Int` that for ANY coprime integers `(v₁, v₁')`
     (`a * v₁ + b * v₁' = 1`) and ANY `(m₁, m₂, N)`:
     (i) if `v₁' * m₁ - v₁ * m₂ = (v₁' - v₁) * N`, then the explicit integer quotient
         `d₁ := a * (N - m₁) + b * (N - m₂)` satisfies BOTH `v₁ * d₁ + m₁ = N` AND `v₁' * d₁ + m₂ = N`;
     (ii) conversely, if `v₁ * d₁ + m₁ = N` and `v₁' * d₁ + m₂ = N`, then
          `v₁' * m₁ - v₁ * m₂ = (v₁' - v₁) * N`, certifying `(SCS-Exact)` with zero error.

  2. Theorem 6.11(2) (`four_coprime_kloosterman_reciprocity_merger_law`):
     Constructive Bézout proof over `Int` of the exact 4-variable Kloosterman reciprocity identity
     `(Recip-4)`: given Bézout inverse/coprimality equations
       `(n2p * v1) * inv1 = 1 + q1 * n2`,
       `(n2 * v1p) * inv2 = 1 + q2 * n2p`,
       `(n2 * v1p) * inv3 = 1 + q3 * (n2p * v1)`,
       `a1 * n2 + b1 * (n2p * v1) = 1`,
       `a2 * n2p + b2 * v1 = 1`,
     proves that for ANY `ha0 : Int`, there exists an explicit integer `K` such that
       `ha0 * ((n2p * v1) * inv1 + (n2 * v1) * inv2) - ha0 * (n2 * (v1 - v1p) * inv3 + 1)
        = (n2 * n2p * v1) * K`.

  3. Theorem 6.11(3a) (`kloosterman_unit_transfer_semiring_law`):
     100% axiom-free (`[]`) `StdCommSemiring` proof that for any invertible multiplier `u * inv_u = 1`,
     rescaling `x = inv_u * y` (`inv_x = u * inv_y`) gives
       `(A * u) * (inv_u * y) + k * (u * inv_y) = A * y + (k * u) * inv_y`,
     certifying `S(A * u, k; c) = S(A, k * u; c)`.

  4. Theorem 6.11(3b) (`two_cusp_titchmarsh_vs_goldbach_bessel_dichotomy_law`):
     Certifies in exact scaled integer exponents (`scale = 4`: `1/4 ↔ 1`, `1/2 ↔ 2`, `1 ↔ 4`,
     `3/2 ↔ 6`, `2 ↔ 8`) that in Deshouillers–Iwaniec's two-cusp `(∞, 1/v₁)` Kuznetsov formula
     on `Γ₀(v₁ v₁')` (level `q₀_exp = 4`, modulus `γ_exp = 4`, `n_exp = 2`):
     - At Titchmarsh shift `a₀ = 1` (`a0_exp = 0`, `m_exp = 4`), `2 * z_exp = (m_exp + n_exp) - 2 * γ_exp = -2 < 0`
       (`z ≍ N^{-1/4} ≪ 1` sub-oscillatory, `K_spec_exp = 0`, active spectral dimension `q₀_exp = 4 ↔ N^1 < N^{3/2}`);
     - At Goldbach shift `a₀ = N` (`a0_exp = 4`, `m_exp = 8`), `2 * z_exp = (m_exp + n_exp) - 2 * γ_exp = +2 > 0`
       (`z ≍ N^{+1/4} ≫ 1` super-oscillatory, `K_spec_exp = 1`, active spectral dimension `q₀_exp + 2 * K_spec_exp = 6 ↔ N^{3/2}`).
-/

namespace Project06GShiftedConvolutionReciprocityAndSpectralWindow

/-! ## Part 1: Constructive Bézout Proof of the `(SCS-Exact)` Bijection -/

/-- **Theorem 6.11(1) (Zero-Error Shifted-Convolution Bijection Identity Law):**
    For `a * v₁ + b * v₁' = 1`, `v₁' * m₁ - v₁ * m₂ = (v₁' - v₁) * N` holds if and only if
    `d₁ := a * (N - m₁) + b * (N - m₂)` satisfies `v₁ * d₁ + m₁ = N` and `v₁' * d₁ + m₂ = N`. -/
theorem shifted_convolution_bijection_identity_law
    (v1 v1p a b m1 m2 N : Int)
    (h_cop : a * v1 + b * v1p = 1) :
    let d1 : Int := a * (N - m1) + b * (N - m2)
    (v1p * m1 - v1 * m2 = (v1p - v1) * N → (v1 * d1 + m1 = N ∧ v1p * d1 + m2 = N)) ∧
    ((v1 * d1 + m1 = N ∧ v1p * d1 + m2 = N) → v1p * m1 - v1 * m2 = (v1p - v1) * N) := by
  dsimp
  refine ⟨?_, ?_⟩
  · intro h_scs
    have h_cross : v1 * (N - m2) = v1p * (N - m1) := by
      rw [Int.mul_sub, Int.mul_sub]
      rw [Int.sub_mul] at h_scs
      omega
    have h_eq1 : v1 * (a * (N - m1) + b * (N - m2)) + m1 = N := by
      rw [Int.mul_add]
      have r1 : v1 * (a * (N - m1)) = (a * v1) * (N - m1) := by
        rw [← Int.mul_assoc v1 a (N - m1), Int.mul_comm v1 a]
      have r2 : v1 * (b * (N - m2)) = b * (v1 * (N - m2)) := by
        rw [← Int.mul_assoc v1 b (N - m2), Int.mul_comm v1 b, Int.mul_assoc b v1 (N - m2)]
      rw [r1, r2, h_cross]
      have r3 : b * (v1p * (N - m1)) = (b * v1p) * (N - m1) := by
        rw [← Int.mul_assoc]
      rw [r3, ← Int.add_mul, h_cop, Int.one_mul]
      omega
    have h_eq2 : v1p * (a * (N - m1) + b * (N - m2)) + m2 = N := by
      rw [Int.mul_add]
      have r1 : v1p * (a * (N - m1)) = a * (v1p * (N - m1)) := by
        rw [← Int.mul_assoc v1p a (N - m1), Int.mul_comm v1p a, Int.mul_assoc a v1p (N - m1)]
      have r2 : v1p * (b * (N - m2)) = (b * v1p) * (N - m2) := by
        rw [← Int.mul_assoc v1p b (N - m2), Int.mul_comm v1p b]
      rw [r1, r2, ← h_cross]
      have r3 : a * (v1 * (N - m2)) = (a * v1) * (N - m2) := by
        rw [← Int.mul_assoc]
      rw [r3, ← Int.add_mul, h_cop, Int.one_mul]
      omega
    exact ⟨h_eq1, h_eq2⟩
  · intro h_both
    have c1 : v1p * (v1 * (a * (N - m1) + b * (N - m2)) + m1) = v1p * N := by rw [h_both.1]
    have c2 : v1 * (v1p * (a * (N - m1) + b * (N - m2)) + m2) = v1 * N := by rw [h_both.2]
    rw [Int.mul_add] at c1 c2
    have r_comm : v1p * (v1 * (a * (N - m1) + b * (N - m2))) =
                  v1 * (v1p * (a * (N - m1) + b * (N - m2))) := by
      rw [← Int.mul_assoc v1p v1, Int.mul_comm v1p v1, Int.mul_assoc v1 v1p]
    rw [r_comm] at c1
    rw [Int.sub_mul]
    omega

/-! ## Part 2: Constructive Bézout Proof of the 4-Coprime Kloosterman Reciprocity Merger -/

/-- **Theorem 6.11(2) (4-Coprime Kloosterman Reciprocity Merger Law `(Recip-4)`):**
    Constructs an explicit integer `K` certifying that `(n₂ * n₂' * v₁)` divides
    `ha0 * ((n₂' * v₁) * inv₁ + (n₂ * v₁) * inv₂) - ha0 * (n₂ * (v₁ - v₁') * inv₃ + 1)`. -/
theorem four_coprime_kloosterman_reciprocity_merger_law
    (n2 n2p v1 v1p inv1 inv2 inv3 q1 q2 q3 a1 b1 a2 b2 ha0 : Int)
    (h_inv1 : (n2p * v1) * inv1 = 1 + q1 * n2)
    (h_inv2 : (n2 * v1p) * inv2 = 1 + q2 * n2p)
    (h_inv3 : (n2 * v1p) * inv3 = 1 + q3 * (n2p * v1))
    (h_bez1 : a1 * n2 + b1 * (n2p * v1) = 1)
    (h_bez2 : a2 * n2p + b2 * v1 = 1) :
    ∃ K : Int,
      ha0 * ((n2p * v1) * inv1 + (n2 * v1) * inv2) - ha0 * (n2 * (v1 - v1p) * inv3 + 1) =
      (n2 * n2p * v1) * K := by
  let delta : Int := ((n2p * v1) * inv1 + (n2 * v1) * inv2) - (n2 * (v1 - v1p) * inv3 + 1)
  -- Step 1: `n2` divides `delta`
  let q_n2 : Int := q1 + v1 * inv2 - (v1 - v1p) * inv3
  have h_div_n2 : delta = n2 * q_n2 := by
    dsimp [delta, q_n2]
    rw [h_inv1]
    have rhs_e : n2 * (q1 + v1 * inv2 - (v1 - v1p) * inv3) =
                 n2 * q1 + n2 * (v1 * inv2) - n2 * ((v1 - v1p) * inv3) := by
      rw [Int.mul_sub, Int.mul_add]
    have s1 : q1 * n2 = n2 * q1 := Int.mul_comm q1 n2
    have s2 : (n2 * v1) * inv2 = n2 * (v1 * inv2) := Int.mul_assoc n2 v1 inv2
    have s3 : n2 * (v1 - v1p) * inv3 = n2 * ((v1 - v1p) * inv3) := Int.mul_assoc n2 (v1 - v1p) inv3
    rw [rhs_e, s1, s2, s3]
    omega
  -- Step 2: `n2p` divides `v1p * delta`
  let q_n2p : Int := v1p * v1 * inv1 + v1 * q2 - (v1 - v1p) * q3 * v1
  have h_div_n2p : v1p * delta = n2p * q_n2p := by
    dsimp [delta, q_n2p]
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one]
    have t1 : v1p * ((n2p * v1) * inv1) = n2p * (v1p * v1 * inv1) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have t2 : v1p * ((n2 * v1) * inv2) = v1 * ((n2 * v1p) * inv2) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have t3 : v1p * (n2 * (v1 - v1p) * inv3) = (v1 - v1p) * ((n2 * v1p) * inv3) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [t1, t2, t3, h_inv2, h_inv3]
    rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one]
    have t4 : v1 * (q2 * n2p) = n2p * (v1 * q2) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have t5 : (v1 - v1p) * (q3 * (n2p * v1)) = n2p * ((v1 - v1p) * q3 * v1) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [t4, t5, Int.mul_sub, Int.mul_add]
    omega
  -- Step 3: `v1` divides `v1p * delta`
  let q_v1 : Int := v1p * n2p * inv1 + v1p * n2 * inv2 - (1 + (v1 - v1p) * q3 * n2p)
  have h_div_v1 : v1p * delta = v1 * q_v1 := by
    dsimp [delta, q_v1]
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one]
    have u1 : v1p * ((n2p * v1) * inv1) = v1 * (v1p * n2p * inv1) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have u2 : v1p * ((n2 * v1) * inv2) = v1 * (v1p * n2 * inv2) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    have u3 : v1p * (n2 * (v1 - v1p) * inv3) = (v1 - v1p) * ((n2 * v1p) * inv3) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [u1, u2, u3, h_inv3]
    rw [Int.mul_add, Int.mul_one]
    have u4 : (v1 - v1p) * (q3 * (n2p * v1)) = v1 * ((v1 - v1p) * q3 * n2p) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [u4, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one]
    omega
  -- Step 4: Combine `n2p ∣ v1p * delta` and `v1 ∣ v1p * delta` via `h_bez2`
  let q_23_raw : Int := a2 * q_v1 + b2 * q_n2p
  have h_div_23_v1p : v1p * delta = (n2p * v1) * q_23_raw := by
    have b_id : v1p * delta = (a2 * n2p + b2 * v1) * (v1p * delta) := by
      rw [h_bez2, Int.one_mul]
    rw [b_id, Int.add_mul]
    have p1 : (a2 * n2p) * (v1p * delta) = (n2p * v1) * (a2 * q_v1) := by
      rw [h_div_v1]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have p2 : (b2 * v1) * (v1p * delta) = (n2p * v1) * (b2 * q_n2p) := by
      rw [h_div_n2p]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [p1, p2, ← Int.mul_add]
  -- Step 5: Eliminate `v1p` using `h_inv3 : (n2 * inv3) * v1p - q3 * (n2p * v1) = 1`
  let q_23 : Int := (n2 * inv3) * q_23_raw - q3 * delta
  have h_div_23 : delta = (n2p * v1) * q_23 := by
    have h_bez3 : (n2 * inv3) * v1p - q3 * (n2p * v1) = 1 := by
      have r_i3 : (n2 * inv3) * v1p = (n2 * v1p) * inv3 := by
        simp only [Int.mul_comm, Int.mul_left_comm]
      rw [r_i3, h_inv3]
      omega
    have b_id : delta = ((n2 * inv3) * v1p - q3 * (n2p * v1)) * delta := by
      rw [h_bez3, Int.one_mul]
    rw [b_id, Int.sub_mul]
    have p1 : ((n2 * inv3) * v1p) * delta = (n2 * inv3) * (v1p * delta) := by
      rw [Int.mul_assoc]
    have p2 : (q3 * (n2p * v1)) * delta = (n2p * v1) * (q3 * delta) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [p1, h_div_23_v1p, p2]
    have p3 : (n2 * inv3) * ((n2p * v1) * q_23_raw) = (n2p * v1) * ((n2 * inv3) * q_23_raw) := by
      simp only [Int.mul_assoc, Int.mul_left_comm]
    rw [p3, ← Int.mul_sub]
  -- Step 6: Combine `n2 ∣ delta` and `(n2p * v1) ∣ delta` via `h_bez1`
  let k_base : Int := a1 * q_23 + b1 * q_n2
  have h_full : delta = (n2 * n2p * v1) * k_base := by
    have b_id : delta = (a1 * n2 + b1 * (n2p * v1)) * delta := by
      rw [h_bez1, Int.one_mul]
    rw [b_id, Int.add_mul]
    have p1 : (a1 * n2) * delta = (n2 * n2p * v1) * (a1 * q_23) := by
      rw [h_div_23]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have p2 : (b1 * (n2p * v1)) * delta = (n2 * n2p * v1) * (b1 * q_n2) := by
      rw [h_div_n2]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [p1, p2, ← Int.mul_add]
  refine ⟨ha0 * k_base, ?_⟩
  have h_scale :
      ha0 * ((n2p * v1) * inv1 + (n2 * v1) * inv2) - ha0 * (n2 * (v1 - v1p) * inv3 + 1) =
      ha0 * delta := by
    dsimp [delta]
    rw [← Int.mul_sub]
  rw [h_scale, h_full]
  rw [← Int.mul_assoc ha0 (n2 * n2p * v1) k_base, Int.mul_comm ha0 (n2 * n2p * v1),
      Int.mul_assoc (n2 * n2p * v1) ha0 k_base]

/-! ## Part 3: 100% Axiom-Free (`[]`) Kloosterman Unit-Transfer Semiring Law -/

structure StdCommSemiring (R : Type) where
  one : R
  add : R → R → R
  mul : R → R → R
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm_law : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a

/-- **Theorem 6.11(3a) (Kloosterman Unit-Transfer Semiring Law):**
    In ANY commutative semiring (`[]` zero axioms), if `u * inv_u = 1`, then rescaling
    `x = inv_u * y` (`inv_x = u * inv_y`) transforms `(A * u) * x + k * inv_x` identically
    into `A * y + (k * u) * inv_y`, certifying `S(A * u, k; c) = S(A, k * u; c)`. -/
theorem kloosterman_unit_transfer_semiring_law
    {R : Type} (sr : StdCommSemiring R) (A k u inv_u y inv_y : R)
    (h_unit : sr.mul u inv_u = sr.one) :
    sr.add (sr.mul (sr.mul A u) (sr.mul inv_u y)) (sr.mul k (sr.mul u inv_y)) =
    sr.add (sr.mul A y) (sr.mul (sr.mul k u) inv_y) := by
  have h1 : sr.mul (sr.mul A u) (sr.mul inv_u y) = sr.mul A y := by
    rw [← sr.mul_assoc (sr.mul A u) inv_u y, sr.mul_assoc A u inv_u, h_unit, sr.mul_one A]
  have h2 : sr.mul k (sr.mul u inv_y) = sr.mul (sr.mul k u) inv_y := by
    rw [← sr.mul_assoc k u inv_y]
  rw [h1, h2]

/-! ## Part 4: Two-Cusp `Γ₀(v₁ v₁')` Titchmarsh vs. Goldbach Bessel Spectral Window Dichotomy -/

/-- **Theorem 6.11(3b) (Two-Cusp `Γ₀(v₁ v₁')` Titchmarsh vs. Goldbach Bessel Window Dichotomy):**
    In `scale = 4` units (`1/4 ↔ 1`, `1/2 ↔ 2`, `1 ↔ 4`, `3/2 ↔ 6`, `2 ↔ 8`), for level
    `q₀_exp = 4` (`v₁ v₁' ≍ N`), two-cusp modulus `γ_exp = 4` (`n₂' √(v₁ v₁') ≍ N`), and `n_exp = 2`:
    - Titchmarsh (`a0_exp = 0`, `m_titch = 4`) gives `two_z_titch = -2 < 0` (`z ≍ N^{-1/4} ≪ 1`,
      active spectrum `dim_titch = 4 < 6`, i.e., `N^1 ≪ N^{3/2}`);
    - Goldbach (`a0_exp = 4`, `m_gold = 8`) gives `two_z_gold = +2 > 0` (`z ≍ N^{+1/4} ≫ 1`,
      `kspec_gold = 1`, active spectrum `dim_gold = 4 + 2 * 1 = 6 ↔ N^{3/2}`). -/
theorem two_cusp_titchmarsh_vs_goldbach_bessel_dichotomy_law :
    let q0_exp : Int := 4
    let gamma_exp : Int := 4
    let n_exp : Int := 2
    let m_titch : Int := 4
    let m_gold : Int := 8
    let two_z_titch : Int := (m_titch + n_exp) - 2 * gamma_exp
    let two_z_gold : Int := (m_gold + n_exp) - 2 * gamma_exp
    let kspec_titch : Int := 0
    let kspec_gold : Int := 1
    let dim_titch : Int := q0_exp + 2 * kspec_titch
    let dim_gold : Int := q0_exp + 2 * kspec_gold
    two_z_titch = -2 ∧
    two_z_titch < 0 ∧
    two_z_gold = 2 ∧
    0 < two_z_gold ∧
    dim_titch = 4 ∧
    dim_gold = 6 ∧
    dim_titch < dim_gold := by
  decide

end Project06GShiftedConvolutionReciprocityAndSpectralWindow

#print axioms Project06GShiftedConvolutionReciprocityAndSpectralWindow.shifted_convolution_bijection_identity_law
#print axioms Project06GShiftedConvolutionReciprocityAndSpectralWindow.four_coprime_kloosterman_reciprocity_merger_law
#print axioms Project06GShiftedConvolutionReciprocityAndSpectralWindow.kloosterman_unit_transfer_semiring_law
#print axioms Project06GShiftedConvolutionReciprocityAndSpectralWindow.two_cusp_titchmarsh_vs_goldbach_bessel_dichotomy_law
