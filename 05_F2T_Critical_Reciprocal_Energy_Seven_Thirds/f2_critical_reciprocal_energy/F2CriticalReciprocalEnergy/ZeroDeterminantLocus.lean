module

public import F2CriticalReciprocalEnergy.RamifiedPrimeSquare

/-!
# Square-Product Characterization and Explicit Counting of the Zero-Determinant Locus

This module formalizes Section 5 (**Theorem 1.3**, `thm:zero-det`) of
`paper_f2_critical_reciprocal_energy.tex`:

* **Theorem 1.3(i)** (`thm_1_3_i_square_product_equiv`): universal polynomial Wronskian identity
  `D(u, δ, h)^2 = (u δ h (u + δ + h))'` (**Equation (1.14)**) and square-product equivalence
  `D(u, δ, h) = 0 ↔ u δ h (u + δ + h) ∈ 𝒜^2` (**Equation (1.15)**).
* `zeroDetLocus m'` (`𝒵_{D = 0}(m')`, **Equation (1.16)**).
* **Theorem 1.3(ii)** (`thm_1_3_ii_zero_det_locus_bound`):
  - containment of the shift triple `(x₁ + x₂, x₁ + x₂ + y₁ + y₂, x₁ + y₁)` of every off-diagonal
    zero-wraparound rational collision `(x₁ + x₂) y₁ y₂ + (y₁ + y₂) x₁ x₂ = 0` on `(ℳ_{m'})^4`;
  - containment of every `𝔽₂`-linearly independent triple in `(𝒲_{2k}(1, α^k))^3`;
  - explicit modulus-independent six-pair squarefree factorization and stars-and-bars bound
    `|𝒵_{D = 0}(m')| < C(2 m' + 6, 8) · 2^{2 m'}` (**Equation (1.17)**) for all `m' ≥ 1`.
-/

@[expose] public section

open Polynomial F2ShortKloosterman F2PrimeShellKloosterman

set_option linter.longDeclaration false

namespace F2CriticalReciprocalEnergy

/-! ## Section 5.1: Universal Square-Product Equivalence (Theorem 1.3(i)) -/

/-- **Theorem 1.3(i) (`thm:zero-det`, Equations (1.14)–(1.15)):**
For all polynomials `u, δ, h ∈ 𝔽₂[T]`:
1. `D(u, δ, h)^2 = (u δ h (u + δ + h))'`;
2. `D(u, δ, h) = 0 ↔ ∃ S ∈ 𝔽₂[T], u δ h (u + δ + h) = S^2`. -/
theorem thm_1_3_i_square_product_equiv (u d h : F2Poly) :
    (cartierDet3 u d h) ^ 2 = Polynomial.derivative (u * d * h * (u + d + h)) ∧
    (cartierDet3 u d h = 0 ↔ ∃ S : F2Poly, u * d * h * (u + d + h) = S ^ 2) := by
  have hw := (lemma_2_3_iii_cartier_wronskian u d h).2
  refine ⟨hw, ?_⟩
  calc cartierDet3 u d h = 0
      ↔ (cartierDet3 u d h) ^ 2 = 0 := sq_eq_zero_iff.symm
    _ ↔ Polynomial.derivative (u * d * h * (u + d + h)) = 0 := by rw [hw]
    _ ↔ ∃ S : F2Poly, u * d * h * (u + d + h) = S ^ 2 :=
          (lemma_2_3_i_deriv_zero_iff_sq (u * d * h * (u + d + h))).2

/-! ## Section 5.2: Elementary Squarefree Six-Pair Factorization and Stars-and-Bars Counting -/

open Classical in
/-- The global modulus-independent zero-determinant locus
`𝒵_{D = 0}(m') := {(u, δ, h) ∈ (𝒫_{< m'} \ {0})^3 : u + δ + h ≠ 0 ∧ D(u, δ, h) = 0}`
(Equation (1.16)). -/
noncomputable def zeroDetLocus (m' : ℕ) : Finset (F2Poly × F2Poly × F2Poly) :=
  (((polySpace m').erase 0) ×ˢ (((polySpace m').erase 0) ×ˢ ((polySpace m').erase 0))).filter
    fun t => t.1 + t.2.1 + t.2.2 ≠ 0 ∧ cartierDet3 t.1 t.2.1 t.2.2 = 0

private theorem monic_of_nz {f : F2Poly} (hf : f ≠ 0) : f.Monic := by
  unfold Polynomial.Monic
  rcases f2_eq_zero_or_one f.leadingCoeff with h0 | h1
  · exact False.elim (hf (Polynomial.leadingCoeff_eq_zero.mp h0))
  · exact h1

private theorem natDeg_lt_of_mem_polySpace_nz {k : ℕ} {f : F2Poly}
    (hf : f ∈ polySpace k) (hnz : f ≠ 0) : f.natDegree < k := by
  rw [mem_polySpace_iff, Polynomial.degree_eq_natDegree hnz] at hf
  exact Nat.cast_lt.mp hf

private theorem gcd_decomp_coprime {P Q : F2Poly} (hQ : Q ≠ 0) :
    let g := EuclideanDomain.gcd P Q
    ∃ A₀ B₀ : F2Poly, g ≠ 0 ∧ P = g * A₀ ∧ Q = g * B₀ ∧ IsCoprime A₀ B₀ := by
  intro g
  have hg0 : g ≠ 0 := fun hz => hQ (EuclideanDomain.gcd_eq_zero_iff.mp hz).2
  rcases EuclideanDomain.gcd_dvd_left P Q with ⟨A₀, hA₀⟩
  rcases EuclideanDomain.gcd_dvd_right P Q with ⟨B₀, hB₀⟩
  change P = g * A₀ at hA₀
  change Q = g * B₀ at hB₀
  let ga := EuclideanDomain.gcdA P Q
  let gb := EuclideanDomain.gcdB P Q
  have hab : g = P * ga + Q * gb := EuclideanDomain.gcd_eq_gcd_ab P Q
  have hlin : P * ga + Q * gb = (g * A₀) * ga + (g * B₀) * gb :=
    congrArg₂ (· + ·) (congrArg (· * ga) hA₀) (congrArg (· * gb) hB₀)
  have hmul : g * 1 = g * (ga * A₀ + gb * B₀) := by
    calc g * 1 = g := mul_one g
      _ = P * ga + Q * gb := hab
      _ = (g * A₀) * ga + (g * B₀) * gb := hlin
      _ = g * (ga * A₀ + gb * B₀) := by ring
  exact ⟨A₀, B₀, hg0, hA₀, hB₀, ⟨ga, gb, (mul_left_cancel₀ hg0 hmul).symm⟩⟩

private theorem isUnit_of_coprime_dvd {a b : F2Poly} (hcop : IsCoprime a b) (hdvd : a ∣ b) :
    IsUnit a := by
  have hd1 : a ∣ b * 1 := by rw [mul_one]; exact hdvd
  exact isUnit_of_dvd_one (hcop.dvd_of_dvd_mul_left hd1)

private theorem sq_dvd_sq_imp_dvd {a b : F2Poly} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  by_cases hb0 : b = 0
  · rw [hb0]; exact dvd_zero a
  · obtain ⟨a₀, b₀, hg0, ha_eq, hb_eq, hcop⟩ := gcd_decomp_coprime hb0 (P := a)
    let g := EuclideanDomain.gcd a b
    change g ≠ 0 at hg0
    change a = g * a₀ at ha_eq
    change b = g * b₀ at hb_eq
    rcases h with ⟨k, hk⟩
    have hmul : g ^ 2 * b₀ ^ 2 = g ^ 2 * (a₀ ^ 2 * k) := by
      calc g ^ 2 * b₀ ^ 2 = (g * b₀) ^ 2 := by ring
        _ = b ^ 2 := by rw [← hb_eq]
        _ = a ^ 2 * k := hk
        _ = (g * a₀) ^ 2 * k := by rw [ha_eq]
        _ = g ^ 2 * (a₀ ^ 2 * k) := by ring
    have ha0_dvd : a₀ ^ 2 ∣ b₀ ^ 2 := ⟨k, mul_left_cancel₀ (pow_ne_zero 2 hg0) hmul⟩
    have ha02_unit : IsUnit (a₀ ^ 2) :=
      isUnit_of_coprime_dvd (hcop.pow_left.pow_right) ha0_dvd
    have ha02_1 : a₀ ^ 2 = 1 := (isUnit_iff_eq_one _).mp ha02_unit
    have ha0_1 : a₀ = 1 :=
      (isUnit_iff_eq_one a₀).mp ⟨⟨a₀, a₀, sq a₀ ▸ ha02_1, sq a₀ ▸ ha02_1⟩, rfl⟩
    rw [ha_eq, ha0_1, mul_one, hb_eq]
    exact dvd_mul_right g b₀

private theorem exists_sq_mul_squarefree (y : F2Poly) (hy : y ≠ 0) :
    ∃ F r : F2Poly, F ≠ 0 ∧ r ≠ 0 ∧ Squarefree F ∧ y = F * r ^ 2 := by
  have hstrong : ∀ n : ℕ, ∀ p : F2Poly, p ≠ 0 → p.natDegree ≤ n →
      ∃ F r : F2Poly, F ≠ 0 ∧ r ≠ 0 ∧ Squarefree F ∧ p = F * r ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro p hp0 hdeg0
      have hp_eq : p = C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg0)
      rcases f2_eq_zero_or_one (p.coeff 0) with hc0 | hc1
      · rw [hp_eq, hc0, map_zero] at hp0; exact False.elim (hp0 rfl)
      · rw [hp_eq, hc1, C_1]
        exact ⟨1, 1, one_ne_zero, one_ne_zero, squarefree_one, by simp⟩
    | succ n ih =>
      intro p hp0 hdegn
      by_cases hsf : Squarefree p
      · exact ⟨p, 1, hp0, one_ne_zero, hsf, by simp⟩
      · unfold Squarefree at hsf
        push Not at hsf
        rcases hsf with ⟨x, ⟨q, hp_eq⟩, hnot_u⟩
        have hx0 : x ≠ 0 := by
          rintro rfl; simp [hp0] at hp_eq
        have hq0 : q ≠ 0 := by
          rintro rfl; simp [hp0] at hp_eq
        have hx_deg : 1 ≤ x.natDegree := by
          by_contra hlt
          have hd0 : x.natDegree = 0 := by omega
          have hx_c : x = C (x.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rcases f2_eq_zero_or_one (x.coeff 0) with hc0 | hc1
          · rw [hx_c, hc0, map_zero] at hx0; exact hx0 rfl
          · rw [hx_c, hc1, C_1] at hnot_u; exact hnot_u isUnit_one
        have hp_deg : p.natDegree = x.natDegree + x.natDegree + q.natDegree := by
          rw [hp_eq, natDegree_mul (mul_ne_zero hx0 hx0) hq0, natDegree_mul hx0 hx0]
        obtain ⟨F, r₀, hF0, hr0, hF_sf, hq_eq⟩ := ih q hq0 (by omega)
        exact ⟨F, x * r₀, hF0, mul_ne_zero hx0 hr0, hF_sf, by rw [hp_eq, hq_eq]; ring⟩
  exact hstrong y.natDegree y hy (le_refl _)

private theorem squarefree_of_dvd {a F : F2Poly} (hF : Squarefree F) (hdvd : a ∣ F) :
    Squarefree a := by
  intro x hxx
  exact hF x (dvd_trans hxx hdvd)

private theorem eq_one_of_squarefree_coprime_mul_eq_sq {u B S : F2Poly}
    (hu0 : u ≠ 0) (hsf : Squarefree u) (hcop : IsCoprime u B) (heq : u * B = S ^ 2) :
    u = 1 := by
  by_cases hS0 : S = 0
  · rw [hS0, zero_pow (by decide : 2 ≠ 0)] at heq
    have hB0 : B = 0 := (mul_eq_zero.mp heq).resolve_left hu0
    rw [hB0] at hcop
    exact (isUnit_iff_eq_one u).mp (isUnit_of_coprime_dvd hcop (dvd_zero u))
  · obtain ⟨u₀, S₀, hg0, hu_eq, hS_eq, hcop_uS⟩ := gcd_decomp_coprime hS0 (P := u)
    let g := EuclideanDomain.gcd u S
    change g ≠ 0 at hg0
    change u = g * u₀ at hu_eq
    change S = g * S₀ at hS_eq
    have hmul : g * (u₀ * B) = g * (g * S₀ ^ 2) := by
      calc g * (u₀ * B) = (g * u₀) * B := by ring
        _ = u * B := by rw [← hu_eq]
        _ = S ^ 2 := heq
        _ = (g * S₀) ^ 2 := by rw [hS_eq]
        _ = g * (g * S₀ ^ 2) := by ring
    have hrel : u₀ * B = g * S₀ ^ 2 := mul_left_cancel₀ hg0 hmul
    have hu0_dvd_g : u₀ ∣ g :=
      (hcop_uS.pow_right).dvd_of_dvd_mul_right ⟨B, hrel.symm⟩
    rcases hu0_dvd_g with ⟨k, hk⟩
    have hu0_sq : u₀ * u₀ ∣ u := ⟨k, by rw [hu_eq, hk]; ring⟩
    have hu0_1 : u₀ = 1 := (isUnit_iff_eq_one u₀).mp (hsf u₀ hu0_sq)
    have hug : u = g := by rw [hu_eq, hu0_1, mul_one]
    have hSu : S = u * S₀ := by rw [hS_eq, ← hug]
    have hmul2 : u * B = u * (u * S₀ ^ 2) := by
      calc u * B = S ^ 2 := heq
        _ = (u * S₀) ^ 2 := by rw [hSu]
        _ = u * (u * S₀ ^ 2) := by ring
    have hu_dvd_B : u ∣ B := ⟨S₀ ^ 2, mul_left_cancel₀ hu0 hmul2⟩
    exact (isUnit_iff_eq_one u).mp (isUnit_of_coprime_dvd hcop hu_dvd_B)

private theorem isCoprime_of_gcd_isUnit {a b : F2Poly}
    (hu : IsUnit (EuclideanDomain.gcd a b)) : IsCoprime a b := by
  have hg1 : EuclideanDomain.gcd a b = 1 := (isUnit_iff_eq_one _).mp hu
  have hab := EuclideanDomain.gcd_eq_gcd_ab a b
  rw [hg1] at hab
  exact ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b,
    by rw [mul_comm _ a, mul_comm _ b, ← hab]⟩

/-- Weak compositions of `r` into `k + 1` non-negative integers (`Fin (k + 1) → ℕ`). -/
private def weakComp (k r : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (r + 1))).filter
    (fun d => ∑ i : Fin (k + 1), d i = r)

private theorem mem_weakComp_iff {k r : ℕ} {d : Fin (k + 1) → ℕ} :
    d ∈ weakComp k r ↔ ∑ i : Fin (k + 1), d i = r := by
  simp only [weakComp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun hsum => ⟨fun i => ?_, hsum⟩⟩
  have hle : d i ≤ ∑ j : Fin (k + 1), d j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem hockey_stick_sum (k r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), Nat.choose (r - j + k) k = Nat.choose (r + (k + 1)) (k + 1) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ' (fun j => Nat.choose (r + 1 - j + k) k) (r + 1)]
    have hsum_eq : ∑ j ∈ Finset.range (r + 1), Nat.choose (r + 1 - (j + 1) + k) k =
        ∑ j ∈ Finset.range (r + 1), Nat.choose (r - j + k) k := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hsum_eq, ih, Nat.sub_zero]
    rw [show r + 1 + (k + 1) = (r + k + 1) + 1 by omega,
      show r + (k + 1) = r + k + 1 by omega,
      show r + 1 + k = r + k + 1 by omega,
      Nat.choose_succ_succ (r + k + 1) k, add_comm]

private theorem card_weakComp (k r : ℕ) :
    (weakComp k r).card = Nat.choose (r + k) k := by
  induction k generalizing r with
  | zero =>
    have heq : weakComp 0 r = {fun _ : Fin 1 => r} := by
      ext d
      rw [mem_weakComp_iff, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h => funext fun i => by rw [Fin.eq_zero i, h],
        fun h => by rw [h]⟩
    rw [heq, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | succ k ih =>
    let S := (Finset.range (r + 1)).sigma (fun j => weakComp k (r - j))
    have hbij : (weakComp (k + 1) r).card = S.card := by
      symm
      refine Finset.card_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_sigma, Finset.mem_range, mem_weakComp_iff] at hp
        rw [mem_weakComp_iff, Fin.sum_univ_succ, Fin.cons_zero]
        have htail : (∑ i : Fin (k + 1),
              @Fin.cons (k + 1) (fun _ => ℕ) p.1 p.2 i.succ) =
            ∑ i : Fin (k + 1), p.2 i := rfl
        rw [htail, hp.2]
        omega
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := by
          have h := congrFun heq 0
          simpa using h
        have h2 : p₁.2 = p₂.2 := by
          funext i
          have h := congrFun heq i.succ
          simpa using h
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro d hd
        rw [mem_weakComp_iff] at hd
        have hd0 : d 0 ≤ r := by
          rw [← hd, Fin.sum_univ_succ]; omega
        refine ⟨⟨d 0, fun i => d i.succ⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_range, mem_weakComp_iff]
          refine ⟨by omega, ?_⟩
          rw [Fin.sum_univ_succ] at hd
          omega
        · funext i
          exact Fin.cases rfl (fun _ => rfl) i
    rw [hbij, Finset.card_sigma]
    have hcongr : ∑ j ∈ Finset.range (r + 1), (weakComp k (r - j)).card =
        ∑ j ∈ Finset.range (r + 1), Nat.choose (r - j + k) k :=
      Finset.sum_congr rfl fun j _ => ih (r - j)
    rw [hcongr, hockey_stick_sum k r]

private theorem two_pow_sum_lt (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ j < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private theorem two_pow_sub_sum_lt (A L : ℕ) (hLA : L ≤ A + 1) :
    ∑ j ∈ Finset.range L, 2 ^ (A - j) < 2 * 2 ^ A := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => A - j) (Finset.range L) := by
    intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only at heq
    omega
  have hsub : (Finset.range L).image (fun j => A - j) ⊆ Finset.range (A + 1) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    rw [Finset.mem_range]
    omega
  calc ∑ j ∈ Finset.range L, 2 ^ (A - j)
      = ∑ r ∈ (Finset.range L).image (fun j => A - j), 2 ^ r :=
          (Finset.sum_image hinj).symm
    _ ≤ ∑ r ∈ Finset.range (A + 1), 2 ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ < 2 ^ (A + 1) := two_pow_sum_lt (A + 1)
    _ = 2 * 2 ^ A := by rw [pow_succ']

/-! ## Section 5.3: Proof of Theorem 1.3(ii) -/

open Classical in
/-- **Theorem 1.3(ii) (`thm:zero-det`, Equation (1.17)):**
For every `m' ≥ 1`:
1. Every off-diagonal zero-wraparound rational collision `(x₁, x₂, y₁, y₂) ∈ (ℳ_{m'})^4` solving
   `(x₁ + x₂) y₁ y₂ + (y₁ + y₂) x₁ x₂ = 0` has shift triple
   `(x₁ + x₂, x₁ + x₂ + y₁ + y₂, x₁ + y₁) ∈ zeroDetLocus m'`;
2. When `m' = 2 k` (`k ≥ 1`) and `Q₀ ∈ monicShell (2 * k)`, every `𝔽₂`-linearly independent triple
   `(u, δ, h) ∈ (cartierSubspace Q₀ (2 * k) 1 (X ^ k))^3` belongs to `zeroDetLocus (2 * k)`;
3. Explicit modulus-independent bound:
   `(zeroDetLocus m').card < Nat.choose (2 * m' + 6) 8 * 2 ^ (2 * m')`. -/
theorem thm_1_3_ii_zero_det_locus_bound {m' : ℕ} (hm' : 1 ≤ m') :
    (∀ x₁ ∈ monicShell m', ∀ x₂ ∈ monicShell m',
      ∀ y₁ ∈ monicShell m', ∀ y₂ ∈ monicShell m',
      ¬ IsDiagonal4 x₁ x₂ y₁ y₂ →
      (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ = 0 →
      (x₁ + x₂, (x₁ + x₂ + y₁ + y₂, x₁ + y₁)) ∈ zeroDetLocus m') ∧
    (∀ {k : ℕ} {Q₀ : F2Poly}, 1 ≤ k → Q₀ ∈ monicShell (2 * k) →
      ∀ u ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
      ∀ d ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
      ∀ h ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
      F2LinIndep3 u d h → (u, (d, h)) ∈ zeroDetLocus (2 * k)) ∧
    (zeroDetLocus m').card < Nat.choose (2 * m' + 6) 8 * 2 ^ (2 * m') := by
  -- Part 1: Zero-wraparound off-diagonal rational collisions lie in `zeroDetLocus m'`:
  have hrat_mem : ∀ x₁ ∈ monicShell m', ∀ x₂ ∈ monicShell m',
      ∀ y₁ ∈ monicShell m', ∀ y₂ ∈ monicShell m',
      ¬ IsDiagonal4 x₁ x₂ y₁ y₂ →
      (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ = 0 →
      (x₁ + x₂, (x₁ + x₂ + y₁ + y₂, x₁ + y₁)) ∈ zeroDetLocus m' := by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ hnot_diag hrat
    have hx₁0 : x₁ ≠ 0 := (mem_monicShell_iff.mp hx₁).1.ne_zero
    let u := x₁ + x₂
    let d := x₁ + x₂ + y₁ + y₂
    let h := x₁ + y₁
    have hu_m : u ∈ polySpace m' := add_mem_polySpace_of_mem_monicShell hx₁ hx₂
    have hd_m : d ∈ polySpace m' := by
      have hrw : d = (x₁ + x₂) + (y₁ + y₂) := by dsimp only [d]; ring
      rw [hrw]
      exact add_mem_polySpace hu_m (add_mem_polySpace_of_mem_monicShell hy₁ hy₂)
    have hh_m : h ∈ polySpace m' := add_mem_polySpace_of_mem_monicShell hx₁ hy₁
    have hring := char2_clearing_ring_identity x₁ x₂ y₁ y₂
    change (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ = d * x₁ ^ 2 + u * h * (u + d + h) at hring
    rw [hrat] at hring
    have hdec : d * x₁ ^ 2 = u * h * (u + d + h) :=
      (poly_add_eq_zero_iff _ _).mp hring.symm
    have hu0 : u ≠ 0 := by
      intro hz
      have hx12 : x₁ = x₂ := (poly_add_eq_zero_iff _ _).mp hz
      subst hx12
      rw [poly_add_self, zero_mul, zero_mul, zero_add] at hrat
      have hyx1 : (y₁ + y₂) * x₁ = 0 := (mul_eq_zero.mp hrat).resolve_right hx₁0
      have hy12 : y₁ = y₂ := (poly_add_eq_zero_iff _ _).mp
        ((mul_eq_zero.mp hyx1).resolve_right hx₁0)
      exact hnot_diag (Or.inl ⟨rfl, hy12⟩)
    have hh0 : h ≠ 0 := by
      intro hz
      have hx1y1 : x₁ = y₁ := (poly_add_eq_zero_iff _ _).mp hz
      subst hx1y1
      have hc : (x₁ + x₂) * x₁ * y₂ + (x₁ + y₂) * x₁ * x₂ =
          (x₂ + y₂) * (x₁ * x₁) + (x₁ * x₂ * y₂ + x₁ * x₂ * y₂) := by ring
      rw [hc, poly_add_self, add_zero] at hrat
      have hx2y2 : x₂ = y₂ := (poly_add_eq_zero_iff _ _).mp
        ((mul_eq_zero.mp hrat).resolve_right (mul_ne_zero hx₁0 hx₁0))
      exact hnot_diag (Or.inr (Or.inl ⟨rfl, hx2y2⟩))
    have hudh0 : u + d + h ≠ 0 := by
      intro hz
      have hrw : u + d + h = x₁ + y₂ := by
        dsimp only [u, d, h]
        have hc : (x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁) =
            (x₁ + y₂) + (x₁ + x₁) + (x₂ + x₂) + (y₁ + y₁) := by ring
        rw [hc, poly_add_self, poly_add_self, poly_add_self]; simp
      rw [hrw] at hz
      have hx1y2 : x₁ = y₂ := (poly_add_eq_zero_iff _ _).mp hz
      subst hx1y2
      have hc : (x₁ + x₂) * y₁ * x₁ + (y₁ + x₁) * x₁ * x₂ =
          (x₂ + y₁) * (x₁ * x₁) + (x₁ * x₂ * y₁ + x₁ * x₂ * y₁) := by ring
      rw [hc, poly_add_self, add_zero] at hrat
      have hx2y1 : x₂ = y₁ := (poly_add_eq_zero_iff _ _).mp
        ((mul_eq_zero.mp hrat).resolve_right (mul_ne_zero hx₁0 hx₁0))
      exact hnot_diag (Or.inr (Or.inr ⟨rfl, hx2y1⟩))
    have hd0 : d ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hdec
      rcases mul_eq_zero.mp hdec.symm with huh | hudh
      · rcases mul_eq_zero.mp huh with hu_z | hh_z
        · exact hu0 hu_z
        · exact hh0 hh_z
      · rw [hz] at hudh0
        exact hudh0 hudh
    have hdet0 : cartierDet3 u d h = 0 := by
      refine (thm_1_3_i_square_product_equiv u d h).2.mpr ⟨d * x₁, ?_⟩
      calc u * d * h * (u + d + h) = d * (u * h * (u + d + h)) := by ring
        _ = d * (d * x₁ ^ 2) := by rw [← hdec]
        _ = (d * x₁) ^ 2 := by ring
    simp only [zeroDetLocus, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    exact ⟨⟨⟨hu0, hu_m⟩, ⟨hd0, hd_m⟩, ⟨hh0, hh_m⟩⟩, hudh0, hdet0⟩
  -- Part 2: Linearly independent triples in `cartierSubspace Q₀ (2 * k) 1 (X ^ k)`
  -- lie in `zeroDetLocus (2 * k)`:
  have hcyc_mem : ∀ {k : ℕ} {Q₀ : F2Poly}, 1 ≤ k → Q₀ ∈ monicShell (2 * k) →
      ∀ u ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
      ∀ d ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
      ∀ h ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
      F2LinIndep3 u d h → (u, (d, h)) ∈ zeroDetLocus (2 * k) := by
    intro k Q₀ hk hQ u hu d hd h hh hli
    obtain ⟨_, hQ_deg⟩ := mem_monicShell_iff.mp hQ
    have hrel : ∀ f ∈ cartierSubspace Q₀ (2 * k) 1 (X ^ k),
        f ∈ polySpace (2 * k) ∧ f = polyEvenPart f + X ^ k * polyOddPart f := by
      intro f hf
      simp only [cartierSubspace, Finset.mem_filter] at hf
      obtain ⟨hf_sp, hdvd⟩ := hf
      rw [one_mul] at hdvd
      have hev_2k : polyEvenPart f ∈ polySpace (2 * k) := by
        have hev_k : polyEvenPart f ∈ polySpace k := polyEvenPart_mem_polySpace hf_sp
        rw [mem_polySpace_iff] at hev_k ⊢
        exact lt_of_lt_of_le hev_k (Nat.cast_le.mpr (by omega))
      have hod_2k : X ^ k * polyOddPart f ∈ polySpace (2 * k) := by
        have hod_k : polyOddPart f ∈ polySpace k := polyOddPart_mem_polySpace hf_sp
        rw [mem_polySpace_iff]
        by_cases h0 : polyOddPart f = 0
        · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := natDeg_lt_of_mem_polySpace_nz hod_k h0
          have hXk : (X ^ k : F2Poly) ≠ 0 := pow_ne_zero k X_ne_zero
          rw [degree_eq_natDegree (mul_ne_zero hXk h0), natDegree_mul hXk h0, natDegree_X_pow]
          exact Nat.cast_lt.mpr (by omega)
      have hsum_sp : f + polyEvenPart f + X ^ k * polyOddPart f ∈ polySpace (2 * k) :=
        add_mem_polySpace (add_mem_polySpace hf_sp hev_2k) hod_2k
      have hsum0 : f + polyEvenPart f + X ^ k * polyOddPart f = 0 := by
        by_contra hnz
        have hle := Polynomial.natDegree_le_of_dvd hdvd hnz
        have hlt := natDeg_lt_of_mem_polySpace_nz hsum_sp hnz
        omega
      refine ⟨hf_sp, ?_⟩
      have hrw : f + (polyEvenPart f + X ^ k * polyOddPart f) = 0 := by
        rw [← add_assoc]; exact hsum0
      exact (poly_add_eq_zero_iff _ _).mp hrw
    obtain ⟨hu_sp, hu_eq⟩ := hrel u hu
    obtain ⟨hd_sp, hd_eq⟩ := hrel d hd
    obtain ⟨hh_sp, hh_eq⟩ := hrel h hh
    unfold F2LinIndep3 at hli
    have hu0 : u ≠ 0 := hli.1
    have hd0 : d ≠ 0 := hli.2.1
    have hh0 : h ≠ 0 := hli.2.2.1
    have hudh0 : u + d + h ≠ 0 := by simpa [add_assoc] using hli.2.2.2.2.2.2
    have hdet0 : cartierDet3 u d h = 0 := by
      let u0 := polyEvenPart u
      let u1 := polyOddPart u
      let d0 := polyEvenPart d
      let d1 := polyOddPart d
      let h0 := polyEvenPart h
      let h1 := polyOddPart h
      have h1_eq : cartierMinor2 u d * h = (d1 * u0 + d0 * u1) * (h0 + X ^ k * h1) :=
        congrArg (cartierMinor2 u d * ·) hh_eq
      have h2_eq : cartierMinor0 u d * polyEvenPart h =
          (d1 * (u0 + X ^ k * u1) + u1 * (d0 + X ^ k * d1)) * h0 :=
        congrArg (· * h0) (congrArg₂ (· + ·) (congrArg (d1 * ·) hu_eq) (congrArg (u1 * ·) hd_eq))
      have h3_eq : cartierMinor1 u d * polyOddPart h =
          (d0 * (u0 + X ^ k * u1) + u0 * (d0 + X ^ k * d1)) * h1 :=
        congrArg (· * h1) (congrArg₂ (· + ·) (congrArg (d0 * ·) hu_eq) (congrArg (u0 * ·) hd_eq))
      unfold cartierDet3
      rw [h1_eq, h2_eq, h3_eq]
      have hc : (d1 * u0 + d0 * u1) * (h0 + X ^ k * h1) +
          (d1 * (u0 + X ^ k * u1) + u1 * (d0 + X ^ k * d1)) * h0 +
          (d0 * (u0 + X ^ k * u1) + u0 * (d0 + X ^ k * d1)) * h1 =
          (d1 * u0 * h0 + d1 * u0 * h0) +
          (d0 * u1 * h0 + d0 * u1 * h0) +
          (X ^ k * d1 * u1 * h0 + X ^ k * d1 * u1 * h0) +
          (d0 * u0 * h1 + d0 * u0 * h1) +
          (X ^ k * d1 * u0 * h1 + X ^ k * d1 * u0 * h1) +
          (X ^ k * d0 * u1 * h1 + X ^ k * d0 * u1 * h1) := by ring
      rw [hc]
      simp only [poly_add_self, add_zero]
    simp only [zeroDetLocus, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    exact ⟨⟨⟨hu0, hu_sp⟩, ⟨hd0, hd_sp⟩, ⟨hh0, hh_sp⟩⟩, hudh0, hdet0⟩
  -- Part 3: Six-pair squarefree factorization and stars-and-bars bound:
  refine ⟨hrat_mem, hcyc_mem, ?_⟩
  let PolyTuples (γ : ℕ) (d : Fin 9 → ℕ) : Finset (F2Poly × (Fin 9 → F2Poly)) :=
    monicShell γ ×ˢ Fintype.piFinset (fun t : Fin 9 => monicShell (d t))
  let Reconstruct (p : F2Poly × (Fin 9 → F2Poly)) : F2Poly × F2Poly × F2Poly :=
    (p.1 * (p.2 0 * p.2 1 * p.2 2 * (p.2 6) ^ 2),
      (p.1 * (p.2 0 * p.2 3 * p.2 4 * (p.2 7) ^ 2),
       p.1 * (p.2 1 * p.2 3 * p.2 5 * (p.2 8) ^ 2)))
  let Block (γ r : ℕ) : Finset (F2Poly × F2Poly × F2Poly) :=
    (weakComp 8 r).biUnion (fun d => (PolyTuples γ d).image Reconstruct)
  have hcover : zeroDetLocus m' ⊆
      (Finset.range m').biUnion
        (fun γ => (Finset.range (2 * (m' - 1 - γ) + 1)).biUnion (fun r => Block γ r)) := by
    rintro ⟨x₁, x₂, x₃⟩ ht
    simp only [zeroDetLocus, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at ht
    obtain ⟨⟨⟨hx₁0, hx₁m⟩, ⟨hx₂0, hx₂m⟩, ⟨hx₃0, hx₃m⟩⟩, hx₄0, hdet0⟩ := ht
    let x₄ := x₁ + x₂ + x₃
    change x₄ ≠ 0 at hx₄0
    have hx₄m : x₄ ∈ polySpace m' := add_mem_polySpace (add_mem_polySpace hx₁m hx₂m) hx₃m
    have hsum_x : x₁ + x₂ + x₃ + x₄ = 0 := by
      dsimp only [x₄]
      exact poly_add_self (x₁ + x₂ + x₃)
    rcases (thm_1_3_i_square_product_equiv x₁ x₂ x₃).2.mp hdet0 with ⟨S₀, hS₀_eq⟩
    change x₁ * x₂ * x₃ * x₄ = S₀ ^ 2 at hS₀_eq
    -- Step A: Extract 4-way GCD `g`:
    let G₁₂ := EuclideanDomain.gcd x₁ x₂
    let G₃₄ := EuclideanDomain.gcd x₃ x₄
    let g := EuclideanDomain.gcd G₁₂ G₃₄
    have hG₁₂0 : G₁₂ ≠ 0 := fun hz => hx₁0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg0 : g ≠ 0 := fun hz => hG₁₂0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg_x₁ : g ∣ x₁ := dvd_trans (EuclideanDomain.gcd_dvd_left G₁₂ G₃₄)
      (EuclideanDomain.gcd_dvd_left x₁ x₂)
    have hg_x₂ : g ∣ x₂ := dvd_trans (EuclideanDomain.gcd_dvd_left G₁₂ G₃₄)
      (EuclideanDomain.gcd_dvd_right x₁ x₂)
    have hg_x₃ : g ∣ x₃ := dvd_trans (EuclideanDomain.gcd_dvd_right G₁₂ G₃₄)
      (EuclideanDomain.gcd_dvd_left x₃ x₄)
    have hg_x₄ : g ∣ x₄ := dvd_trans (EuclideanDomain.gcd_dvd_right G₁₂ G₃₄)
      (EuclideanDomain.gcd_dvd_right x₃ x₄)
    rcases hg_x₁ with ⟨y₁, hx₁_eq⟩
    rcases hg_x₂ with ⟨y₂, hx₂_eq⟩
    rcases hg_x₃ with ⟨y₃, hx₃_eq⟩
    rcases hg_x₄ with ⟨y₄, hx₄_eq⟩
    let γ := g.natDegree
    have hy₁0 : y₁ ≠ 0 := right_ne_zero_of_mul (hx₁_eq ▸ hx₁0)
    have hy₂0 : y₂ ≠ 0 := right_ne_zero_of_mul (hx₂_eq ▸ hx₂0)
    have hy₃0 : y₃ ≠ 0 := right_ne_zero_of_mul (hx₃_eq ▸ hx₃0)
    have hy₄0 : y₄ ≠ 0 := right_ne_zero_of_mul (hx₄_eq ▸ hx₄0)
    have hdeg_y₁ : γ + y₁.natDegree < m' := by
      have h := natDeg_lt_of_mem_polySpace_nz hx₁m hx₁0
      rw [hx₁_eq, natDegree_mul hg0 hy₁0] at h; exact h
    have hdeg_y₂ : γ + y₂.natDegree < m' := by
      have h := natDeg_lt_of_mem_polySpace_nz hx₂m hx₂0
      rw [hx₂_eq, natDegree_mul hg0 hy₂0] at h; exact h
    have hdeg_y₃ : γ + y₃.natDegree < m' := by
      have h := natDeg_lt_of_mem_polySpace_nz hx₃m hx₃0
      rw [hx₃_eq, natDegree_mul hg0 hy₃0] at h; exact h
    have hdeg_y₄ : γ + y₄.natDegree < m' := by
      have h := natDeg_lt_of_mem_polySpace_nz hx₄m hx₄0
      rw [hx₄_eq, natDegree_mul hg0 hy₄0] at h; exact h
    have hsum_y : y₁ + y₂ + y₃ + y₄ = 0 := by
      have hm : g * (y₁ + y₂ + y₃ + y₄) = g * 0 := by
        rw [mul_zero, ← hsum_x, hx₁_eq, hx₂_eq, hx₃_eq, hx₄_eq]; ring
      exact mul_left_cancel₀ hg0 hm
    have h4cop_y : ∀ c : F2Poly, c ∣ y₁ → c ∣ y₂ → c ∣ y₃ → c ∣ y₄ → IsUnit c := by
      intro c hc1 hc2 hc3 hc4
      have hgc12 : g * c ∣ G₁₂ := EuclideanDomain.dvd_gcd
        (hx₁_eq ▸ mul_dvd_mul_left g hc1) (hx₂_eq ▸ mul_dvd_mul_left g hc2)
      have hgc34 : g * c ∣ G₃₄ := EuclideanDomain.dvd_gcd
        (hx₃_eq ▸ mul_dvd_mul_left g hc3) (hx₄_eq ▸ mul_dvd_mul_left g hc4)
      have hgc : g * c ∣ g := EuclideanDomain.dvd_gcd hgc12 hgc34
      rcases hgc with ⟨k, hk⟩
      have hmul : g * 1 = g * (c * k) := by
        calc g * 1 = g := mul_one g
          _ = (g * c) * k := hk
          _ = g * (c * k) := by ring
      have hck : c * k = 1 := (mul_left_cancel₀ hg0 hmul).symm
      exact ⟨⟨c, k, hck, by rw [mul_comm, hck]⟩, rfl⟩
    have hex_S₁ : ∃ S₁ : F2Poly, y₁ * y₂ * y₃ * y₄ = S₁ ^ 2 := by
      have hg2_sq : (g ^ 2) ^ 2 ∣ S₀ ^ 2 :=
        ⟨y₁ * y₂ * y₃ * y₄, by rw [← hS₀_eq, hx₁_eq, hx₂_eq, hx₃_eq, hx₄_eq]; ring⟩
      rcases sq_dvd_sq_imp_dvd hg2_sq with ⟨S₁, hS₁⟩
      refine ⟨S₁, ?_⟩
      have hmul : g ^ 4 * (y₁ * y₂ * y₃ * y₄) = g ^ 4 * S₁ ^ 2 := by
        calc g ^ 4 * (y₁ * y₂ * y₃ * y₄) = x₁ * x₂ * x₃ * x₄ := by
              rw [hx₁_eq, hx₂_eq, hx₃_eq, hx₄_eq]; ring
          _ = S₀ ^ 2 := hS₀_eq
          _ = (g ^ 2 * S₁) ^ 2 := by rw [hS₁]
          _ = g ^ 4 * S₁ ^ 2 := by ring
      exact mul_left_cancel₀ (pow_ne_zero 4 hg0) hmul
    rcases hex_S₁ with ⟨S₁, hS₁_eq⟩
    -- Step B: Factor `yᵢ = Fᵢ * rᵢ^2` with `Squarefree Fᵢ`:
    obtain ⟨F₁, r₁, hF₁0, hr₁0, hsf₁, hy₁_eq⟩ := exists_sq_mul_squarefree y₁ hy₁0
    obtain ⟨F₂, r₂, hF₂0, hr₂0, hsf₂, hy₂_eq⟩ := exists_sq_mul_squarefree y₂ hy₂0
    obtain ⟨F₃, r₃, hF₃0, hr₃0, hsf₃, hy₃_eq⟩ := exists_sq_mul_squarefree y₃ hy₃0
    obtain ⟨F₄, r₄, hF₄0, hr₄0, hsf₄, hy₄_eq⟩ := exists_sq_mul_squarefree y₄ hy₄0
    have hex_S₂ : ∃ S₂ : F2Poly, F₁ * F₂ * F₃ * F₄ = S₂ ^ 2 := by
      let R := r₁ * r₂ * r₃ * r₄
      have hR0 : R ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hr₁0 hr₂0) hr₃0) hr₄0
      have hR_sq : R ^ 2 ∣ S₁ ^ 2 :=
        ⟨F₁ * F₂ * F₃ * F₄, by
          rw [← hS₁_eq, hy₁_eq, hy₂_eq, hy₃_eq, hy₄_eq]; dsimp only [R]; ring⟩
      rcases sq_dvd_sq_imp_dvd hR_sq with ⟨S₂, hS₂⟩
      refine ⟨S₂, ?_⟩
      have hmul : R ^ 2 * (F₁ * F₂ * F₃ * F₄) = R ^ 2 * S₂ ^ 2 := by
        calc R ^ 2 * (F₁ * F₂ * F₃ * F₄) = y₁ * y₂ * y₃ * y₄ := by
              rw [hy₁_eq, hy₂_eq, hy₃_eq, hy₄_eq]; dsimp only [R]; ring
          _ = S₁ ^ 2 := hS₁_eq
          _ = (R * S₂) ^ 2 := by rw [hS₂]
          _ = R ^ 2 * S₂ ^ 2 := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hR0) hmul
    rcases hex_S₂ with ⟨S₂, hS₂_eq⟩
    -- 3-way coprimality of `(F₁, F₂, F₃, F₄)`:
    have hF_dvd_y : F₁ ∣ y₁ ∧ F₂ ∣ y₂ ∧ F₃ ∣ y₃ ∧ F₄ ∣ y₄ :=
      ⟨⟨r₁ ^ 2, hy₁_eq⟩, ⟨r₂ ^ 2, hy₂_eq⟩, ⟨r₃ ^ 2, hy₃_eq⟩, ⟨r₄ ^ 2, hy₄_eq⟩⟩
    have h3cop_123 : ∀ c, c ∣ F₁ → c ∣ F₂ → c ∣ F₃ → IsUnit c := by
      intro c h1 h2 h3
      have hy1 := dvd_trans h1 hF_dvd_y.1
      have hy2 := dvd_trans h2 hF_dvd_y.2.1
      have hy3 := dvd_trans h3 hF_dvd_y.2.2.1
      have hy4_eq' : y₄ = y₁ + y₂ + y₃ := (poly_add_eq_zero_iff _ _).mp hsum_y |>.symm
      exact h4cop_y c hy1 hy2 hy3 (hy4_eq' ▸ dvd_add (dvd_add hy1 hy2) hy3)
    have h3cop_124 : ∀ c, c ∣ F₁ → c ∣ F₂ → c ∣ F₄ → IsUnit c := by
      intro c h1 h2 h4
      have hy1 := dvd_trans h1 hF_dvd_y.1
      have hy2 := dvd_trans h2 hF_dvd_y.2.1
      have hy4 := dvd_trans h4 hF_dvd_y.2.2.2
      have hy3_eq' : y₃ = y₁ + y₂ + y₄ := by
        have hc : y₁ + y₂ + y₃ + y₄ = y₃ + (y₁ + y₂ + y₄) := by ring
        rw [hc] at hsum_y; exact (poly_add_eq_zero_iff _ _).mp hsum_y
      exact h4cop_y c hy1 hy2 (hy3_eq' ▸ dvd_add (dvd_add hy1 hy2) hy4) hy4
    have h3cop_134 : ∀ c, c ∣ F₁ → c ∣ F₃ → c ∣ F₄ → IsUnit c := by
      intro c h1 h3 h4
      have hy1 := dvd_trans h1 hF_dvd_y.1
      have hy3 := dvd_trans h3 hF_dvd_y.2.2.1
      have hy4 := dvd_trans h4 hF_dvd_y.2.2.2
      have hy2_eq' : y₂ = y₁ + y₃ + y₄ := by
        have hc : y₁ + y₂ + y₃ + y₄ = y₂ + (y₁ + y₃ + y₄) := by ring
        rw [hc] at hsum_y; exact (poly_add_eq_zero_iff _ _).mp hsum_y
      exact h4cop_y c hy1 (hy2_eq' ▸ dvd_add (dvd_add hy1 hy3) hy4) hy3 hy4
    have h3cop_234 : ∀ c, c ∣ F₂ → c ∣ F₃ → c ∣ F₄ → IsUnit c := by
      intro c h2 h3 h4
      have hy2 := dvd_trans h2 hF_dvd_y.2.1
      have hy3 := dvd_trans h3 hF_dvd_y.2.2.1
      have hy4 := dvd_trans h4 hF_dvd_y.2.2.2
      have hy1_eq' : y₁ = y₂ + y₃ + y₄ := by
        have hc : y₁ + y₂ + y₃ + y₄ = y₁ + (y₂ + y₃ + y₄) := by ring
        rw [hc] at hsum_y; exact (poly_add_eq_zero_iff _ _).mp hsum_y
      exact h4cop_y c (hy1_eq' ▸ dvd_add (dvd_add hy2 hy3) hy4) hy2 hy3 hy4
    -- Step C: Six pairwise GCDs `g_{ij} = gcd F_i F_j`:
    let g₁₂ := EuclideanDomain.gcd F₁ F₂
    let g₁₃ := EuclideanDomain.gcd F₁ F₃
    let g₁₄ := EuclideanDomain.gcd F₁ F₄
    let g₂₃ := EuclideanDomain.gcd F₂ F₃
    let g₂₄ := EuclideanDomain.gcd F₂ F₄
    let g₃₄ := EuclideanDomain.gcd F₃ F₄
    have hg₁₂0 : g₁₂ ≠ 0 := fun hz => hF₁0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg₁₃0 : g₁₃ ≠ 0 := fun hz => hF₁0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg₁₄0 : g₁₄ ≠ 0 := fun hz => hF₁0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg₂₃0 : g₂₃ ≠ 0 := fun hz => hF₂0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg₂₄0 : g₂₄ ≠ 0 := fun hz => hF₂0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have hg₃₄0 : g₃₄ ≠ 0 := fun hz => hF₃0 (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    -- Pairwise coprimality of `(g_{i, j})` at each vertex `i`:
    have hc_12_13 : IsCoprime g₁₂ g₁₃ := isCoprime_of_gcd_isUnit (h3cop_123 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_12_14 : IsCoprime g₁₂ g₁₄ := isCoprime_of_gcd_isUnit (h3cop_124 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_13_14 : IsCoprime g₁₃ g₁₄ := isCoprime_of_gcd_isUnit (h3cop_134 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_12_23 : IsCoprime g₁₂ g₂₃ := isCoprime_of_gcd_isUnit (h3cop_123 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_12_24 : IsCoprime g₁₂ g₂₄ := isCoprime_of_gcd_isUnit (h3cop_124 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_23_24 : IsCoprime g₂₃ g₂₄ := isCoprime_of_gcd_isUnit (h3cop_234 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_13_23 : IsCoprime g₁₃ g₂₃ := isCoprime_of_gcd_isUnit (h3cop_123 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_13_34 : IsCoprime g₁₃ g₃₄ := isCoprime_of_gcd_isUnit (h3cop_134 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_23_34 : IsCoprime g₂₃ g₃₄ := isCoprime_of_gcd_isUnit (h3cop_234 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_14_24 : IsCoprime g₁₄ g₂₄ := isCoprime_of_gcd_isUnit (h3cop_124 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_14_34 : IsCoprime g₁₄ g₃₄ := isCoprime_of_gcd_isUnit (h3cop_134 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hc_24_34 : IsCoprime g₂₄ g₃₄ := isCoprime_of_gcd_isUnit (h3cop_234 _
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
      (dvd_trans (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)))
    have hdvd_F₁ : g₁₂ * g₁₃ * g₁₄ ∣ F₁ :=
      (hc_12_14.mul_left hc_13_14).mul_dvd
        (hc_12_13.mul_dvd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_left _ _))
        (EuclideanDomain.gcd_dvd_left _ _)
    have hdvd_F₂ : g₁₂ * g₂₃ * g₂₄ ∣ F₂ :=
      (hc_12_24.mul_left hc_23_24).mul_dvd
        (hc_12_23.mul_dvd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
        (EuclideanDomain.gcd_dvd_left _ _)
    have hdvd_F₃ : g₁₃ * g₂₃ * g₃₄ ∣ F₃ :=
      (hc_13_34.mul_left hc_23_34).mul_dvd
        (hc_13_23.mul_dvd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
        (EuclideanDomain.gcd_dvd_left _ _)
    have hdvd_F₄ : g₁₄ * g₂₄ * g₃₄ ∣ F₄ :=
      (hc_14_34.mul_left hc_24_34).mul_dvd
        (hc_14_24.mul_dvd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_right _ _))
        (EuclideanDomain.gcd_dvd_right _ _)
    rcases hdvd_F₁ with ⟨u₁, hF₁_eq⟩
    rcases hdvd_F₂ with ⟨u₂, hF₂_eq⟩
    rcases hdvd_F₃ with ⟨u₃, hF₃_eq⟩
    rcases hdvd_F₄ with ⟨u₄, hF₄_eq⟩
    have hu₁0 : u₁ ≠ 0 := right_ne_zero_of_mul (hF₁_eq ▸ hF₁0)
    have hu₂0 : u₂ ≠ 0 := right_ne_zero_of_mul (hF₂_eq ▸ hF₂0)
    have hu₃0 : u₃ ≠ 0 := right_ne_zero_of_mul (hF₃_eq ▸ hF₃0)
    -- Helper: if `F_a = (gcd(F_a, F_b) * Xa) * u_a` and `F_b = (gcd(F_a, F_b) * Xb) * u_b`,
    -- then `IsCoprime u_a u_b`:
    have hcop_pair : ∀ {Fa Fb ua ub : F2Poly} (Xa Xb : F2Poly),
        EuclideanDomain.gcd Fa Fb ≠ 0 →
        Fa = (EuclideanDomain.gcd Fa Fb * Xa) * ua →
        Fb = (EuclideanDomain.gcd Fa Fb * Xb) * ub → IsCoprime ua ub := by
      intro Fa Fb ua ub Xa Xb hgab0 hFa hFb
      let gab := EuclideanDomain.gcd Fa Fb
      change gab ≠ 0 at hgab0
      change Fa = (gab * Xa) * ua at hFa
      change Fb = (gab * Xb) * ub at hFb
      refine isCoprime_of_gcd_isUnit ?_
      let c := EuclideanDomain.gcd ua ub
      have hd1 : gab * c ∣ Fa := by
        rcases EuclideanDomain.gcd_dvd_left ua ub with ⟨k1, hk1⟩
        exact ⟨Xa * k1, by
          rw [hFa]; change (gab * Xa) * ua = (gab * c) * (Xa * k1); rw [hk1]; ring⟩
      have hd2 : gab * c ∣ Fb := by
        rcases EuclideanDomain.gcd_dvd_right ua ub with ⟨k2, hk2⟩
        exact ⟨Xb * k2, by
          rw [hFb]; change (gab * Xb) * ub = (gab * c) * (Xb * k2); rw [hk2]; ring⟩
      have hd_g : gab * c ∣ gab := EuclideanDomain.dvd_gcd hd1 hd2
      rcases hd_g with ⟨k, hk⟩
      have hmul : gab * 1 = gab * (c * k) := by
        calc gab * 1 = gab := mul_one gab
          _ = (gab * c) * k := hk
          _ = gab * (c * k) := by ring
      have hck : c * k = 1 := (mul_left_cancel₀ hgab0 hmul).symm
      exact ⟨⟨c, k, hck, by rw [mul_comm, hck]⟩, rfl⟩
    have hcu_12 : IsCoprime u₁ u₂ := hcop_pair (g₁₃ * g₁₄) (g₂₃ * g₂₄) hg₁₂0
      (by change F₁ = (g₁₂ * (g₁₃ * g₁₄)) * u₁; rw [hF₁_eq]; ring)
      (by change F₂ = (g₁₂ * (g₂₃ * g₂₄)) * u₂; rw [hF₂_eq]; ring)
    have hcu_13 : IsCoprime u₁ u₃ := hcop_pair (g₁₂ * g₁₄) (g₂₃ * g₃₄) hg₁₃0
      (by change F₁ = (g₁₃ * (g₁₂ * g₁₄)) * u₁; rw [hF₁_eq]; ring)
      (by change F₃ = (g₁₃ * (g₂₃ * g₃₄)) * u₃; rw [hF₃_eq]; ring)
    have hcu_14 : IsCoprime u₁ u₄ := hcop_pair (g₁₂ * g₁₃) (g₂₄ * g₃₄) hg₁₄0
      (by change F₁ = (g₁₄ * (g₁₂ * g₁₃)) * u₁; rw [hF₁_eq]; ring)
      (by change F₄ = (g₁₄ * (g₂₄ * g₃₄)) * u₄; rw [hF₄_eq]; ring)
    have hcu_23 : IsCoprime u₂ u₃ := hcop_pair (g₁₂ * g₂₄) (g₁₃ * g₃₄) hg₂₃0
      (by change F₂ = (g₂₃ * (g₁₂ * g₂₄)) * u₂; rw [hF₂_eq]; ring)
      (by change F₃ = (g₂₃ * (g₁₃ * g₃₄)) * u₃; rw [hF₃_eq]; ring)
    have hcu_24 : IsCoprime u₂ u₄ := hcop_pair (g₁₂ * g₂₃) (g₁₄ * g₃₄) hg₂₄0
      (by change F₂ = (g₂₄ * (g₁₂ * g₂₃)) * u₂; rw [hF₂_eq]; ring)
      (by change F₄ = (g₂₄ * (g₁₄ * g₃₄)) * u₄; rw [hF₄_eq]; ring)
    have hcu_34 : IsCoprime u₃ u₄ := hcop_pair (g₁₃ * g₂₃) (g₁₄ * g₂₄) hg₃₄0
      (by change F₃ = (g₃₄ * (g₁₃ * g₂₃)) * u₃; rw [hF₃_eq]; ring)
      (by change F₄ = (g₃₄ * (g₁₄ * g₂₄)) * u₄; rw [hF₄_eq]; ring)
    have hex_S₃ : ∃ S₃ : F2Poly, u₁ * u₂ * u₃ * u₄ = S₃ ^ 2 := by
      let G₆ := g₁₂ * g₁₃ * g₁₄ * g₂₃ * g₂₄ * g₃₄
      have hG₆0 : G₆ ≠ 0 := mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hg₁₂0 hg₁₃0) hg₁₄0) hg₂₃0) hg₂₄0) hg₃₄0
      have hG₆_sq : G₆ ^ 2 ∣ S₂ ^ 2 :=
        ⟨u₁ * u₂ * u₃ * u₄, by
          rw [← hS₂_eq, hF₁_eq, hF₂_eq, hF₃_eq, hF₄_eq]; dsimp only [G₆]; ring⟩
      rcases sq_dvd_sq_imp_dvd hG₆_sq with ⟨S₃, hS₃⟩
      refine ⟨S₃, ?_⟩
      have hmul : G₆ ^ 2 * (u₁ * u₂ * u₃ * u₄) = G₆ ^ 2 * S₃ ^ 2 := by
        calc G₆ ^ 2 * (u₁ * u₂ * u₃ * u₄) = F₁ * F₂ * F₃ * F₄ := by
              rw [hF₁_eq, hF₂_eq, hF₃_eq, hF₄_eq]; dsimp only [G₆]; ring
          _ = S₂ ^ 2 := hS₂_eq
          _ = (G₆ * S₃) ^ 2 := by rw [hS₃]
          _ = G₆ ^ 2 * S₃ ^ 2 := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hG₆0) hmul
    rcases hex_S₃ with ⟨S₃, hS₃_eq⟩
    have hu₁_1 : u₁ = 1 := eq_one_of_squarefree_coprime_mul_eq_sq hu₁0
      (squarefree_of_dvd hsf₁ ⟨g₁₂ * g₁₃ * g₁₄, by rw [hF₁_eq]; ring⟩)
      ((hcu_12.mul_right hcu_13).mul_right hcu_14)
      (by rw [← hS₃_eq]; ring)
    have hu₂_1 : u₂ = 1 := eq_one_of_squarefree_coprime_mul_eq_sq hu₂0
      (squarefree_of_dvd hsf₂ ⟨g₁₂ * g₂₃ * g₂₄, by rw [hF₂_eq]; ring⟩)
      ((hcu_12.symm.mul_right hcu_23).mul_right hcu_24)
      (by rw [← hS₃_eq]; ring)
    have hu₃_1 : u₃ = 1 := eq_one_of_squarefree_coprime_mul_eq_sq hu₃0
      (squarefree_of_dvd hsf₃ ⟨g₁₃ * g₂₃ * g₃₄, by rw [hF₃_eq]; ring⟩)
      ((hcu_13.symm.mul_right hcu_23.symm).mul_right hcu_34)
      (by rw [← hS₃_eq]; ring)
    have hu₄0 : u₄ ≠ 0 := right_ne_zero_of_mul (hF₄_eq ▸ hF₄0)
    have hu₄_1 : u₄ = 1 := eq_one_of_squarefree_coprime_mul_eq_sq hu₄0
      (squarefree_of_dvd hsf₄ ⟨g₁₄ * g₂₄ * g₃₄, by rw [hF₄_eq]; ring⟩)
      ((hcu_14.symm.mul_right hcu_24.symm).mul_right hcu_34.symm)
      (by rw [← hS₃_eq]; ring)
    rw [hu₁_1, mul_one] at hF₁_eq
    rw [hu₂_1, mul_one] at hF₂_eq
    rw [hu₃_1, mul_one] at hF₃_eq
    rw [hu₄_1, mul_one] at hF₄_eq
    -- Step D: Assemble the 9-tuple `P : Fin 9 → F2Poly` and degree sum `r ≤ 2 * (m' - 1 - γ)`:
    let P : Fin 9 → F2Poly := ![g₁₂, g₁₃, g₁₄, g₂₃, g₂₄, g₃₄, r₁, r₂, r₃]
    let d : Fin 9 → ℕ := fun t => (P t).natDegree
    let r := ∑ t : Fin 9, d t
    have hP_nz : ∀ t : Fin 9, P t ≠ 0 := by
      intro t; fin_cases t
      · exact hg₁₂0
      · exact hg₁₃0
      · exact hg₁₄0
      · exact hg₂₃0
      · exact hg₂₄0
      · exact hg₃₄0
      · exact hr₁0
      · exact hr₂0
      · exact hr₃0
    have hy1_deg : g₁₂.natDegree + g₁₃.natDegree + g₁₄.natDegree + 2 * r₁.natDegree =
        y₁.natDegree := by
      rw [hy₁_eq, hF₁_eq,
        natDegree_mul (mul_ne_zero (mul_ne_zero hg₁₂0 hg₁₃0) hg₁₄0) (pow_ne_zero 2 hr₁0),
        natDegree_mul (mul_ne_zero hg₁₂0 hg₁₃0) hg₁₄0,
        natDegree_mul hg₁₂0 hg₁₃0, sq, natDegree_mul hr₁0 hr₁0]
      omega
    have hy2_deg : g₁₂.natDegree + g₂₃.natDegree + g₂₄.natDegree + 2 * r₂.natDegree =
        y₂.natDegree := by
      rw [hy₂_eq, hF₂_eq,
        natDegree_mul (mul_ne_zero (mul_ne_zero hg₁₂0 hg₂₃0) hg₂₄0) (pow_ne_zero 2 hr₂0),
        natDegree_mul (mul_ne_zero hg₁₂0 hg₂₃0) hg₂₄0,
        natDegree_mul hg₁₂0 hg₂₃0, sq, natDegree_mul hr₂0 hr₂0]
      omega
    have hy3_deg : g₁₃.natDegree + g₂₃.natDegree + g₃₄.natDegree + 2 * r₃.natDegree =
        y₃.natDegree := by
      rw [hy₃_eq, hF₃_eq,
        natDegree_mul (mul_ne_zero (mul_ne_zero hg₁₃0 hg₂₃0) hg₃₄0) (pow_ne_zero 2 hr₃0),
        natDegree_mul (mul_ne_zero hg₁₃0 hg₂₃0) hg₃₄0,
        natDegree_mul hg₁₃0 hg₂₃0, sq, natDegree_mul hr₃0 hr₃0]
      omega
    have hy4_deg : g₁₄.natDegree + g₂₄.natDegree + g₃₄.natDegree + 2 * r₄.natDegree =
        y₄.natDegree := by
      rw [hy₄_eq, hF₄_eq,
        natDegree_mul (mul_ne_zero (mul_ne_zero hg₁₄0 hg₂₄0) hg₃₄0) (pow_ne_zero 2 hr₄0),
        natDegree_mul (mul_ne_zero hg₁₄0 hg₂₄0) hg₃₄0,
        natDegree_mul hg₁₄0 hg₂₄0, sq, natDegree_mul hr₄0 hr₄0]
      omega
    have hP0 : P 0 = g₁₂ := rfl
    have hP1 : P 1 = g₁₃ := rfl
    have hP2 : P 2 = g₁₄ := rfl
    have hP3 : P 3 = g₂₃ := rfl
    have hP4 : P 4 = g₂₄ := rfl
    have hP5 : P 5 = g₃₄ := rfl
    have hP6 : P 6 = r₁ := rfl
    have hP7 : P 7 = r₂ := rfl
    have hP8 : P 8 = r₃ := rfl
    have hr_sum_eq : r = g₁₂.natDegree + g₁₃.natDegree + g₁₄.natDegree +
        g₂₃.natDegree + g₂₄.natDegree + g₃₄.natDegree +
        r₁.natDegree + r₂.natDegree + r₃.natDegree := by
      have hr9 : r = g₁₂.natDegree + (g₁₃.natDegree + g₁₄.natDegree + g₂₃.natDegree +
          g₂₄.natDegree + g₃₄.natDegree + r₁.natDegree + r₂.natDegree + r₃.natDegree) := by
        dsimp only [r, d]
        rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
        rfl
      omega
    have hγ_lt : γ < m' := by omega
    have hr_le : r ≤ 2 * (m' - 1 - γ) := by omega
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨γ, hγ_lt, r, by omega, ?_⟩
    simp only [Block, Finset.mem_biUnion]
    refine ⟨d, mem_weakComp_iff.mpr rfl, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(g, P), ?_, ?_⟩
    · simp only [PolyTuples, Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨mem_monicShell_iff.mpr ⟨monic_of_nz hg0, rfl⟩,
        fun t => mem_monicShell_iff.mpr ⟨monic_of_nz (hP_nz t), rfl⟩⟩
    · dsimp only [Reconstruct]
      rw [hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8,
          ← hF₁_eq, ← hy₁_eq, ← hx₁_eq,
          ← hF₂_eq, ← hy₂_eq, ← hx₂_eq,
          ← hF₃_eq, ← hy₃_eq, ← hx₃_eq]
  -- Cardinality bound on `Block γ r`:
  have hBlock_le : ∀ γ r : ℕ, (Block γ r).card ≤ Nat.choose (r + 8) 8 * 2 ^ (γ + r) := by
    intro γ r
    have htuple_card : ∀ d ∈ weakComp 8 r,
        ((PolyTuples γ d).image Reconstruct).card ≤ 2 ^ (γ + r) := by
      intro d hd
      rw [mem_weakComp_iff] at hd
      have hprod_pow : ∏ t : Fin 9, 2 ^ (d t) = 2 ^ (∑ t : Fin 9, d t) := by
        have hgen : ∀ (S : Finset (Fin 9)), ∏ t ∈ S, 2 ^ (d t) = 2 ^ (∑ t ∈ S, d t) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S' hna ih =>
            rw [Finset.prod_insert hna, Finset.sum_insert hna, ih, pow_add]
        exact hgen Finset.univ
      calc ((PolyTuples γ d).image Reconstruct).card
          ≤ (PolyTuples γ d).card := Finset.card_image_le
        _ = 2 ^ γ * ∏ t : Fin 9, 2 ^ (d t) := by
              simp only [PolyTuples, Finset.card_product, Fintype.card_piFinset, card_monicShell]
        _ = 2 ^ (γ + r) := by rw [hprod_pow, hd, ← pow_add]
    calc (Block γ r).card
        ≤ ∑ d ∈ weakComp 8 r, ((PolyTuples γ d).image Reconstruct).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ weakComp 8 r, 2 ^ (γ + r) := Finset.sum_le_sum htuple_card
      _ = Nat.choose (r + 8) 8 * 2 ^ (γ + r) := by
            rw [Finset.sum_const, smul_eq_mul, card_weakComp 8 r]
  have hchoose_pos : 0 < Nat.choose (2 * m' + 6) 8 :=
    Nat.choose_pos (by omega)
  have hinner_lt : ∀ γ ∈ Finset.range m',
      ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1), (Block γ r).card <
        Nat.choose (2 * m' + 6) 8 * 2 ^ ((2 * m' - 1) - γ) := by
    intro γ hγ
    rw [Finset.mem_range] at hγ
    have hle1 : ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1), (Block γ r).card ≤
        ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1),
          Nat.choose (2 * m' + 6) 8 * 2 ^ (γ + r) := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hch : Nat.choose (r + 8) 8 ≤ Nat.choose (2 * m' + 6) 8 :=
        Nat.choose_le_choose 8 (by omega)
      exact le_trans (hBlock_le γ r) (Nat.mul_le_mul_right _ hch)
    have heq2 : ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1),
          Nat.choose (2 * m' + 6) 8 * 2 ^ (γ + r) =
        Nat.choose (2 * m' + 6) 8 * 2 ^ γ *
          ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1), 2 ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_add]; ring
    have hlt3 : Nat.choose (2 * m' + 6) 8 * 2 ^ γ *
          ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1), 2 ^ r <
        Nat.choose (2 * m' + 6) 8 * 2 ^ γ * 2 ^ (2 * (m' - 1 - γ) + 1) :=
      Nat.mul_lt_mul_of_pos_left (two_pow_sum_lt _)
        (Nat.mul_pos hchoose_pos (Nat.two_pow_pos γ))
    have heq4 : Nat.choose (2 * m' + 6) 8 * 2 ^ γ * 2 ^ (2 * (m' - 1 - γ) + 1) =
        Nat.choose (2 * m' + 6) 8 * 2 ^ ((2 * m' - 1) - γ) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    omega
  have hne_m' : (Finset.range m').Nonempty := ⟨0, Finset.mem_range.mpr hm'⟩
  calc (zeroDetLocus m').card
      ≤ ((Finset.range m').biUnion
          (fun γ => (Finset.range (2 * (m' - 1 - γ) + 1)).biUnion (fun r => Block γ r))).card :=
          Finset.card_le_card hcover
    _ ≤ ∑ γ ∈ Finset.range m',
          ((Finset.range (2 * (m' - 1 - γ) + 1)).biUnion (fun r => Block γ r)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ γ ∈ Finset.range m',
          ∑ r ∈ Finset.range (2 * (m' - 1 - γ) + 1), (Block γ r).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ < ∑ γ ∈ Finset.range m',
          Nat.choose (2 * m' + 6) 8 * 2 ^ ((2 * m' - 1) - γ) :=
          Finset.sum_lt_sum_of_nonempty hne_m' hinner_lt
    _ = Nat.choose (2 * m' + 6) 8 *
          ∑ γ ∈ Finset.range m', 2 ^ ((2 * m' - 1) - γ) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ Nat.choose (2 * m' + 6) 8 * (2 * 2 ^ (2 * m' - 1)) :=
          Nat.mul_le_mul_left _ (le_of_lt (two_pow_sub_sum_lt (2 * m' - 1) m' (by omega)))
    _ = Nat.choose (2 * m' + 6) 8 * 2 ^ (2 * m') := by
          rw [← pow_succ', show 2 * m' - 1 + 1 = 2 * m' by omega]

end F2CriticalReciprocalEnergy
