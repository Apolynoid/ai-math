module

public import F2ShortKloosterman.Preliminaries

/-!
# Dual-Field Composite Inversion Derangement and Affine Quotient-Bucket Injectivity

This module formalizes two exact algebraic and arithmetic theorems on `𝔽₂[T]`:

* **Proposition 1.7 (`prop:dual-field`)** (Section 5.3):
  - `(i)` Parity obstruction at `Δ = 1`: for `m ≥ 2` and `q₁ ∈ 𝒫_m`, `(T^2 + T) ∣ (q₁ + 1)` and
    `q₁ + 1` is never irreducible; any nonzero shift `Δ` with `q₁, q₁ + Δ ∈ 𝒫_m` satisfies
    `(T^2 + T) ∣ Δ` (`deg Δ ≥ 2`), uniquely minimized by `Δ_min = T^2 + T` (witnessed at `m = 3`
    by `T^3 + T + 1` and `T^3 + T^2 + 1`).
  - `(ii)` Universal fixed-point-free derangement: for any coprime `q₁, q₂ ∈ ℳ_m` (`m ≥ 1`,
    `Δ = q₁ + q₂`), `Φ_{q₁, Δ}(y) = (ȳ_{q₁} + Δ)̄_{q₂}` maps `𝒰_{q₁, q₂}` bijectively onto
    `𝒰_{q₂, q₁}` with zero fixed points (`Φ_{q₁, Δ}(y) ≠ y`); when `q₁, q₂ ∈ 𝒫_m` are both
    irreducible, `Φ_{q₁, Δ}` (with `0̄_{q_i} = 0`) is a fixed-point-free permutation of `𝒫_{< m}`.
* **Theorem 1.2(ii) (`thm:affine-shift` part (ii))** (Section 4.3):
  - Cofactor ultrametric coset identity `Q_p + 𝒫_{< m - k} = H_p T^{m - k} + 𝒫_{< m - k}` where
    `H_p = ⌊w₁ / (p T^{m - k})⌋ ∈ ℳ_{Δ₀}`, strict injectivity of `p ↦ H_p` on `𝒫_k` whenever
    `Δ₀ ≥ k`, and pairwise disjointness of distinct cofactor boxes.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-! ## Proposition 1.7(i): Twin-Shift Parity Obstruction and Minimal Shift `T^2 + T` -/

/-- Any irreducible polynomial `q ∈ 𝒫_m` of degree `m ≥ 2` evaluates to `1` at both `0` and `1`. -/
theorem eval_zero_one_of_mem_primeShell {m : ℕ} {q : F2Poly}
    (hm : 2 ≤ m) (hq : q ∈ primeShell m) :
    q.eval 0 = 1 ∧ q.eval 1 = 1 := by
  obtain ⟨_, hdeg, hirr⟩ := mem_primeShell_iff.mp hq
  have hnot_root : ∀ c : F2, q.eval c ≠ 0 := by
    intro c hroot
    have hdvd : (X - C c) ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hdvd with ⟨g, hg⟩
    rcases hirr.isUnit_or_isUnit hg with hu | hu
    · have h1 : X - C c = 1 := (isUnit_iff_eq_one _).mp hu
      have hnd := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_X_sub_C, natDegree_one] at hnd
      omega
    · have hg1 : g = 1 := (isUnit_iff_eq_one _).mp hu
      rw [hg1, mul_one] at hg
      rw [hg, Polynomial.natDegree_X_sub_C] at hdeg
      omega
  exact ⟨(f2_ne_zero_iff_eq_one _).mp (hnot_root 0),
         (f2_ne_zero_iff_eq_one _).mp (hnot_root 1)⟩

private theorem isCoprime_X_X_add_one : IsCoprime (X : F2Poly) (X + 1) := by
  refine ⟨1, 1, ?_⟩
  calc (1 : F2Poly) * X + 1 * (X + 1) = (X + X) + 1 := by ring
    _ = 1 := by rw [poly_add_self, zero_add]

private theorem dvd_X_sq_add_X_of_eval_zero {f : F2Poly}
    (h0 : f.eval 0 = 0) (h1 : f.eval 1 = 0) :
    (X ^ 2 + X : F2Poly) ∣ f := by
  have hd0 : (X : F2Poly) ∣ f := by
    have h := Polynomial.dvd_iff_isRoot.mpr h0
    simpa using h
  have hd1 : (X + 1 : F2Poly) ∣ f := by
    have h := Polynomial.dvd_iff_isRoot.mpr h1
    rwa [poly_sub_eq_add, C_1] at h
  have hprod : X * (X + 1) ∣ f := isCoprime_X_X_add_one.mul_dvd hd0 hd1
  have halg : (X : F2Poly) * (X + 1) = X ^ 2 + X := by ring
  rwa [halg] at hprod

/-- Concrete witness at `m = 3`: both `T^3 + T + 1` and `T^3 + T^2 + 1 = (T^3 + T + 1) + (T^2 + T)`
belong to `𝒫_3`. -/
theorem twin_irreducibles_deg3_witness :
    (X ^ 3 + X + 1 : F2Poly) ∈ primeShell 3 ∧
    ((X ^ 3 + X + 1 : F2Poly) + (X ^ 2 + X)) ∈ primeShell 3 := by
  -- Helper: any monic cubic `P ∈ ℳ_3` with `P(0) = 1` and `P(1) = 1` is irreducible:
  have hcubic_irred : ∀ P : F2Poly, P ∈ monicShell 3 → P.eval 0 = 1 → P.eval 1 = 1 →
      Irreducible P := by
    intro P hP h0 h1
    obtain ⟨hmon, hdeg⟩ := mem_monicShell_iff.mp hP
    refine ⟨fun hu => ?_, ?_⟩
    · have hP1 := (isUnit_iff_eq_one P).mp hu
      rw [hP1, natDegree_one] at hdeg
      omega
    · intro a b hab
      by_contra hnot
      push Not at hnot
      obtain ⟨hna, hnb⟩ := hnot
      have ha0 : a ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hab
      have hb0 : b ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hab
      have hadeg_pos : 1 ≤ a.natDegree := by
        by_contra hle
        have hd0 : a.natDegree = 0 := by omega
        have ha_eq : a = C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : a.coeff 0 ≠ 0 := by intro hz; apply ha0; rw [ha_eq, hz, map_zero]
        have hc1 : a.coeff 0 = 1 := (f2_ne_zero_iff_eq_one _).mp hc0
        apply hna
        rw [ha_eq, hc1, C_1]
        exact isUnit_one
      have hbdeg_pos : 1 ≤ b.natDegree := by
        by_contra hle
        have hd0 : b.natDegree = 0 := by omega
        have hb_eq : b = C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : b.coeff 0 ≠ 0 := by intro hz; apply hb0; rw [hb_eq, hz, map_zero]
        have hc1 : b.coeff 0 = 1 := (f2_ne_zero_iff_eq_one _).mp hc0
        apply hnb
        rw [hb_eq, hc1, C_1]
        exact isUnit_one
      have hsum_deg : a.natDegree + b.natDegree = 3 := by
        rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
      have h1deg : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      have hex_lin : ∃ L : F2Poly, L.Monic ∧ L.natDegree = 1 ∧ L ∣ P := by
        rcases h1deg with ha1 | hb1
        · exact ⟨a, monic_of_ne_zero ha0, ha1, ⟨b, hab⟩⟩
        · exact ⟨b, monic_of_ne_zero hb0, hb1, ⟨a, by rw [mul_comm, hab]⟩⟩
      rcases hex_lin with ⟨L, hLmon, hLdeg, hLdvd⟩
      have hLmem : L ∈ monicShell 1 := mem_monicShell_iff.mpr ⟨hLmon, hLdeg⟩
      rcases Finset.mem_image.mp hLmem with ⟨u, hu, hLu⟩
      have hu_deg : u.degree < (1 : WithBot ℕ) := mem_polySpace_iff.mp hu
      have hu_eq : u = C (u.coeff 0) := by
        by_cases huz : u = 0
        · subst huz; simp
        · rw [degree_eq_natDegree huz] at hu_deg
          have hd0 : u.natDegree = 0 := by
            have hlt : u.natDegree < 1 := WithBot.coe_lt_coe.mp hu_deg
            omega
          exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      rcases hLdvd with ⟨Q, hPQ⟩
      rcases f2_eq_zero_or_one (u.coeff 0) with hc | hc
      · rw [hu_eq, hc, map_zero, add_zero] at hLu
        rw [← hLu] at hPQ
        have hev := congrArg (Polynomial.eval 0) hPQ
        simp [h0] at hev
      · rw [hu_eq, hc, C_1] at hLu
        rw [← hLu] at hPQ
        have hev := congrArg (Polynomial.eval 1) hPQ
        simp [h1, f2_add_self] at hev
  have hP1_shell : (X ^ 3 + X + 1 : F2Poly) ∈ monicShell 3 := by
    rw [monicShell, Finset.mem_image]
    refine ⟨X + 1, ?_, by ring⟩
    rw [mem_polySpace_iff]
    have hdeg : (X + 1 : F2Poly).degree = 1 := by
      have h := Polynomial.degree_X_add_C (1 : F2)
      simpa using h
    rw [hdeg]
    decide
  have hP2_eq : (X ^ 3 + X + 1 : F2Poly) + (X ^ 2 + X) = X ^ 3 + X ^ 2 + 1 := by
    calc (X ^ 3 + X + 1 : F2Poly) + (X ^ 2 + X)
        = X ^ 3 + X ^ 2 + (X + X) + 1 := by ring
      _ = X ^ 3 + X ^ 2 + 1 := by rw [poly_add_self, add_zero]
  have hP2_shell : (X ^ 3 + X ^ 2 + 1 : F2Poly) ∈ monicShell 3 := by
    rw [monicShell, Finset.mem_image]
    refine ⟨X ^ 2 + 1, ?_, by ring⟩
    rw [mem_polySpace_iff]
    have hlt : (1 : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
      rw [degree_one, degree_X_pow]
      decide
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    decide
  have hP1_ev0 : (X ^ 3 + X + 1 : F2Poly).eval 0 = 1 := by simp
  have hP1_ev1 : (X ^ 3 + X + 1 : F2Poly).eval 1 = 1 := by
    simp [f2_add_self]
  have hP2_ev0 : (X ^ 3 + X ^ 2 + 1 : F2Poly).eval 0 = 1 := by simp
  have hP2_ev1 : (X ^ 3 + X ^ 2 + 1 : F2Poly).eval 1 = 1 := by
    simp [f2_add_self]
  refine ⟨?_, ?_⟩
  · rw [mem_primeShell_iff]
    exact ⟨(mem_monicShell_iff.mp hP1_shell).1, (mem_monicShell_iff.mp hP1_shell).2,
      hcubic_irred _ hP1_shell hP1_ev0 hP1_ev1⟩
  · rw [hP2_eq, mem_primeShell_iff]
    exact ⟨(mem_monicShell_iff.mp hP2_shell).1, (mem_monicShell_iff.mp hP2_shell).2,
      hcubic_irred _ hP2_shell hP2_ev0 hP2_ev1⟩

/-- **Proposition 1.7(i) (`prop:dual-field` part (i)): Parity obstruction at `Δ = 1` and
uniqueness of minimal twin-irreducible shift `Δ_min(T) = T^2 + T`.** -/
theorem prop_1_7_i_twin_shift_parity :
    (∀ {m : ℕ} {q₁ : F2Poly}, 2 ≤ m → q₁ ∈ primeShell m →
      (X * (X + 1) : F2Poly) ∣ (q₁ + 1) ∧ ¬ Irreducible (q₁ + 1)) ∧
    (∀ {m : ℕ} {q₁ Δ : F2Poly}, 2 ≤ m → Δ ≠ 0 →
      q₁ ∈ primeShell m → q₁ + Δ ∈ primeShell m →
      (X ^ 2 + X : F2Poly) ∣ Δ ∧ 2 ≤ Δ.natDegree ∧
      (Δ.natDegree ≤ 2 → Δ = X ^ 2 + X)) ∧
    ((X ^ 3 + X + 1 : F2Poly) ∈ primeShell 3 ∧
     ((X ^ 3 + X + 1 : F2Poly) + (X ^ 2 + X)) ∈ primeShell 3) := by
  refine ⟨?_, ?_, twin_irreducibles_deg3_witness⟩
  · intro m q₁ hm hq₁
    obtain ⟨he0, he1⟩ := eval_zero_one_of_mem_primeShell hm hq₁
    have hq2_0 : (q₁ + 1).eval 0 = 0 := by simp [he0, f2_add_self]
    have hq2_1 : (q₁ + 1).eval 1 = 0 := by simp [he1, f2_add_self]
    have hdvd : (X ^ 2 + X : F2Poly) ∣ (q₁ + 1) := dvd_X_sq_add_X_of_eval_zero hq2_0 hq2_1
    have hfac : (X : F2Poly) * (X + 1) = X ^ 2 + X := by ring
    rw [← hfac] at hdvd
    refine ⟨hdvd, ?_⟩
    intro hirr
    rcases hdvd with ⟨g, hg⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hg
      have hq1_eq : q₁ = 1 := (poly_add_eq_zero_iff q₁ 1).mp hg
      have hdeg := (mem_primeShell_iff.mp hq₁).2.1
      rw [hq1_eq, natDegree_one] at hdeg
      omega
    have hsplit : q₁ + 1 = X * ((X + 1) * g) := by rw [hg, mul_assoc]
    rcases hirr.isUnit_or_isUnit hsplit with huX | huXg
    · have hX1 : (X : F2Poly) = 1 := (isUnit_iff_eq_one _).mp huX
      have hd := congrArg Polynomial.natDegree hX1
      simp at hd
    · have hXg1 : (X + 1) * g = 1 := (isUnit_iff_eq_one _).mp huXg
      have hX1_ne : (X + 1 : F2Poly) ≠ 0 := by
        intro h
        have hc := congrArg (Polynomial.eval 0) h
        simp at hc
      have hd := congrArg Polynomial.natDegree hXg1
      rw [natDegree_mul hX1_ne hg0, natDegree_one] at hd
      have hdX1 : (X + 1 : F2Poly).natDegree = 1 := by
        simp
      omega
  · intro m q₁ Δ hm hΔ0 hq₁ hq₂
    obtain ⟨hq1_0, hq1_1⟩ := eval_zero_one_of_mem_primeShell hm hq₁
    obtain ⟨hq2_0, hq2_1⟩ := eval_zero_one_of_mem_primeShell hm hq₂
    have hΔ_eq : Δ = q₁ + (q₁ + Δ) := (poly_add_cancel_left q₁ Δ).symm
    have hΔ_0 : Δ.eval 0 = 0 := by
      rw [hΔ_eq, eval_add, hq1_0, hq2_0, f2_add_self]
    have hΔ_1 : Δ.eval 1 = 0 := by
      rw [hΔ_eq, eval_add, hq1_1, hq2_1, f2_add_self]
    have hdvd := dvd_X_sq_add_X_of_eval_zero hΔ_0 hΔ_1
    have hX2_mon : (X ^ 2 + X : F2Poly).Monic := by
      have hlt : (X : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
        rw [degree_X, degree_X_pow]; decide
      exact (monic_X_pow 2).add_of_left hlt
    have hX2_deg : (X ^ 2 + X : F2Poly).natDegree = 2 := by
      have hlt : (X : F2Poly).degree < (X ^ 2 : F2Poly).degree := by
        rw [degree_X, degree_X_pow]; decide
      rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
    have hdeg_ge : 2 ≤ Δ.natDegree := by
      calc 2 = (X ^ 2 + X : F2Poly).natDegree := hX2_deg.symm
        _ ≤ Δ.natDegree := Polynomial.natDegree_le_of_dvd hdvd hΔ0
    refine ⟨hdvd, hdeg_ge, ?_⟩
    intro hle2
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hX2_mon (monic_of_ne_zero hΔ0) hdvd (by omega)

/-! ## Proposition 1.7(ii): Universal Fixed-Point-Free Dual-Field Derangement -/

open Classical in
/-- The doubly-invertible domain
`𝒰_{q₁, q₂} = {y ∈ 𝒫_{< m} : gcd(y, q₁) = 1 ∧ gcd(ȳ_{q₁} + Δ, q₂) = 1}`. -/
noncomputable def dualInvertibleDomain (m : ℕ) (q₁ q₂ : F2Poly) : Finset F2Poly :=
  (polySpace m).filter (fun y => IsCoprime y q₁ ∧ IsCoprime (modInv y q₁ + (q₁ + q₂)) q₂)

/-- The composite dual-modulus inversion map `Φ_{q₁, Δ}(y) := (ȳ_{q₁} + Δ)̄_{q₂}`. -/
noncomputable def dualFieldPhi (q₁ q₂ y : F2Poly) : F2Poly :=
  modInv (modInv y q₁ + (q₁ + q₂)) q₂

open Classical in
/-- **Proposition 1.7(ii), Part A (`prop:dual-field` part (ii)): Universal fixed-point-free
derangement on `𝒰_{q₁, q₂}` for arbitrary coprime monic `q₁, q₂ ∈ ℳ_m` (`m ≥ 1`).** -/
theorem prop_1_7_ii_dual_field_derangement {m : ℕ} {q₁ q₂ : F2Poly}
    (hm : 1 ≤ m) (hq₁ : q₁ ∈ monicShell m) (hq₂ : q₂ ∈ monicShell m)
    (hcop : IsCoprime q₁ q₂) :
    (∀ y ∈ dualInvertibleDomain m q₁ q₂,
      dualFieldPhi q₁ q₂ y ∈ dualInvertibleDomain m q₂ q₁ ∧
      dualFieldPhi q₂ q₁ (dualFieldPhi q₁ q₂ y) = y) ∧
    (∀ y ∈ dualInvertibleDomain m q₁ q₂, dualFieldPhi q₁ q₂ y ≠ y) := by
  have hq₁_mon := (mem_monicShell_iff.mp hq₁).1
  have hq₁_deg := (mem_monicShell_iff.mp hq₁).2
  have hq₂_mon := (mem_monicShell_iff.mp hq₂).1
  have hq₂_deg := (mem_monicShell_iff.mp hq₂).2
  have hq₁1 : 1 ≤ q₁.natDegree := hq₁_deg ▸ hm
  have hq₂1 : 1 ≤ q₂.natDegree := hq₂_deg ▸ hm
  let Δ := q₁ + q₂
  have hΔ_mem : Δ ∈ polySpace m := by
    rcases Finset.mem_image.mp hq₁ with ⟨u₁, hu₁, h1⟩
    rcases Finset.mem_image.mp hq₂ with ⟨u₂, hu₂, h2⟩
    dsimp [Δ]
    rw [← h1, ← h2]
    have halg : (X ^ m + u₁) + (X ^ m + u₂) = u₁ + u₂ := by
      calc (X ^ m + u₁) + (X ^ m + u₂) = (X ^ m + X ^ m) + (u₁ + u₂) := by ring
        _ = u₁ + u₂ := by rw [poly_add_self, zero_add]
    rw [halg]
    exact add_mem_polySpace hu₁ hu₂
  have hΔ0 : Δ ≠ 0 := by
    intro hz
    have heq : q₁ = q₂ := (poly_add_eq_zero_iff q₁ q₂).mp hz
    rw [← heq] at hcop
    have hu : IsUnit q₁ := isCoprime_self.mp hcop
    have h1 : q₁ = 1 := (isUnit_iff_eq_one q₁).mp hu
    rw [h1, natDegree_one] at hq₁_deg
    omega
  have hcop_Δ_q₁ : IsCoprime Δ q₁ := by
    rcases hcop.symm with ⟨u, v, huv⟩
    refine ⟨u, u + v, ?_⟩
    dsimp [Δ]
    calc u * (q₁ + q₂) + (u + v) * q₁ = (u * q₂ + v * q₁) + (u * q₁ + u * q₁) := by ring
      _ = 1 := by rw [huv, poly_add_self, add_zero]
  refine ⟨?_, ?_⟩
  · -- Bijection & two-sided inverse `Φ_{q₂, Δ} ∘ Φ_{q₁, Δ} = id`:
    intro y hy
    simp only [dualInvertibleDomain, Finset.mem_filter] at hy
    obtain ⟨hy_mem, hy_cop1, hy_cop2⟩ := hy
    let r₁ := modInv y q₁
    have hr₁_mem : r₁ ∈ polySpace m := hq₁_deg ▸ modInv_mem_polySpace hq₁1 hy_cop1
    have hr₂_mem : r₁ + Δ ∈ polySpace m := add_mem_polySpace hr₁_mem hΔ_mem
    let z := dualFieldPhi q₁ q₂ y
    have hz_mem : z ∈ polySpace m := hq₂_deg ▸ modInv_mem_polySpace hq₂1 hy_cop2
    have hz_cop2 : IsCoprime z q₂ := isCoprime_modInv hq₂1 hy_cop2
    have hinv_z : modInv z q₂ = r₁ + Δ :=
      modInv_involutive hq₂1 (hq₂_deg.symm ▸ hr₂_mem) hy_cop2
    have hDelta_symm : q₂ + q₁ = Δ := add_comm q₂ q₁
    have hinner : modInv z q₂ + (q₂ + q₁) = r₁ := by
      rw [hinv_z, hDelta_symm, poly_add_cancel_right]
    have hr₁_cop1 : IsCoprime r₁ q₁ := isCoprime_modInv hq₁1 hy_cop1
    refine ⟨?_, ?_⟩
    · simp only [dualInvertibleDomain, Finset.mem_filter]
      rw [hinner]
      exact ⟨hz_mem, hz_cop2, hr₁_cop1⟩
    · unfold dualFieldPhi
      change modInv (modInv z q₂ + (q₂ + q₁)) q₁ = y
      rw [hinner]
      exact modInv_involutive hq₁1 (hq₁_deg.symm ▸ hy_mem) hy_cop1
  · -- Fixed-point-free contradiction:
    intro y hy hfp
    simp only [dualInvertibleDomain, Finset.mem_filter] at hy
    obtain ⟨hy_mem, hy_cop1, hy_cop2⟩ := hy
    let r₁ := modInv y q₁
    have hr₁_mem : r₁ ∈ polySpace m := hq₁_deg ▸ modInv_mem_polySpace hq₁1 hy_cop1
    have hr₂_mem : r₁ + Δ ∈ polySpace m := add_mem_polySpace hr₁_mem hΔ_mem
    -- `hfp : modInv (r₁ + Δ) q₂ = y`, so `IsCoprime y q₂` and `modInv y q₂ = r₁ + Δ`:
    have hy_eq : modInv (r₁ + Δ) q₂ = y := hfp
    have hy_cop_q₂ : IsCoprime y q₂ := hy_eq ▸ isCoprime_modInv hq₂1 hy_cop2
    have hinv_y_q₂ : modInv y q₂ = r₁ + Δ := by
      rw [← hy_eq]
      exact modInv_involutive hq₂1 (hq₂_deg.symm ▸ hr₂_mem) hy_cop2
    rcases dvd_mul_modInv_add_one hq₁1 hy_cop1 with ⟨k₁, hk₁⟩
    rcases dvd_mul_modInv_add_one hq₂1 hy_cop_q₂ with ⟨k₂, hk₂⟩
    rw [hinv_y_q₂] at hk₂
    have hq₂_eq : q₂ = q₁ + Δ := by
      dsimp [Δ]; rw [poly_add_cancel_left]
    -- Show `k₂ ∈ polySpace m`:
    have hk₂_mem : k₂ ∈ polySpace m := by
      by_cases hk₂0 : k₂ = 0
      · subst hk₂0; exact zero_mem_polySpace m
      · have hprod_ne : q₂ * k₂ ≠ 0 := mul_ne_zero hq₂_mon.ne_zero hk₂0
        have hlhs_ne : y * (r₁ + Δ) + 1 ≠ 0 := hk₂ ▸ hprod_ne
        by_cases hm1 : m = 1
        · -- At `m = 1`, `y` and `r₁ + Δ` are nonzero in `polySpace 1 = {0, 1}`, so both `= 1`:
          have hy0 : y ≠ 0 := by
            rintro rfl
            rcases hy_cop1 with ⟨u, v, huv⟩
            rw [mul_zero, zero_add] at huv
            have huq : IsUnit q₁ := ⟨⟨q₁, v, by rw [mul_comm, huv], huv⟩, rfl⟩
            have hq1_1 := (isUnit_iff_eq_one q₁).mp huq
            rw [hq1_1, natDegree_one] at hq₁_deg
            omega
          have hr20 : r₁ + Δ ≠ 0 := by
            intro h0
            rw [h0] at hy_cop2
            rcases hy_cop2 with ⟨u, v, huv⟩
            rw [mul_zero, zero_add] at huv
            have huq : IsUnit q₂ := ⟨⟨q₂, v, by rw [mul_comm, huv], huv⟩, rfl⟩
            have hq2_1 := (isUnit_iff_eq_one q₂).mp huq
            rw [hq2_1, natDegree_one] at hq₂_deg
            omega
          have hy_deg0 : y.natDegree = 0 := by
            have hlt := natDegree_lt_of_mem_polySpace hm hy_mem
            omega
          have hr2_deg0 : (r₁ + Δ).natDegree = 0 := by
            have hlt := natDegree_lt_of_mem_polySpace hm hr₂_mem
            omega
          have hy1 : y = 1 := by
            have hmon := monic_of_ne_zero hy0
            exact Polynomial.eq_one_of_monic_natDegree_zero hmon hy_deg0
          have hr21 : r₁ + Δ = 1 := by
            have hmon := monic_of_ne_zero hr20
            exact Polynomial.eq_one_of_monic_natDegree_zero hmon hr2_deg0
          rw [hy1, hr21, mul_one, poly_add_self] at hlhs_ne
          exact False.elim (hlhs_ne rfl)
        · have hm2 : 2 ≤ m := by omega
          have hyr_deg : (y * (r₁ + Δ) + 1).natDegree ≤ 2 * m - 2 := by
            have h1_le : (1 : F2Poly).natDegree ≤ 2 * m - 2 := by simp
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ h1_le)
            by_cases hy0 : y = 0
            · simp [hy0]
            by_cases hr20 : r₁ + Δ = 0
            · simp [hr20]
            rw [natDegree_mul hy0 hr20]
            have d1 := natDegree_lt_of_mem_polySpace hm hy_mem
            have d2 := natDegree_lt_of_mem_polySpace hm hr₂_mem
            omega
          have hqk_deg : m + k₂.natDegree ≤ 2 * m - 2 := by
            calc m + k₂.natDegree
                = (q₂ * k₂).natDegree := by
                    rw [natDegree_mul hq₂_mon.ne_zero hk₂0, hq₂_deg]
              _ = (y * (r₁ + Δ) + 1).natDegree := by rw [← hk₂]
              _ ≤ 2 * m - 2 := hyr_deg
          rw [mem_polySpace_iff, degree_eq_natDegree hk₂0]
          exact_mod_cast (by omega : k₂.natDegree < m)
    -- Combine `hk₁` and `hk₂` into `(y + k₂) * Δ = q₁ * (k₁ + k₂)`:
    have hkey : (y + k₂) * Δ = q₁ * (k₁ + k₂) := by
      have hsum : (y * r₁ + 1) + (y * (r₁ + Δ) + 1) = q₁ * k₁ + (q₁ + Δ) * k₂ := by
        rw [hk₁, ← hq₂_eq, hk₂]
      have hlhs : (y * r₁ + 1) + (y * (r₁ + Δ) + 1) = y * Δ := by
        calc (y * r₁ + 1) + (y * (r₁ + Δ) + 1)
            = y * Δ + (y * r₁ + y * r₁) + (1 + 1) := by ring
          _ = y * Δ := by rw [poly_add_self, poly_add_self, add_zero, add_zero]
      rw [hlhs] at hsum
      calc (y + k₂) * Δ = y * Δ + Δ * k₂ := by ring
        _ = (q₁ * k₁ + (q₁ + Δ) * k₂) + Δ * k₂ := by rw [hsum]
        _ = q₁ * (k₁ + k₂) + (Δ * k₂ + Δ * k₂) := by ring
        _ = q₁ * (k₁ + k₂) := by rw [poly_add_self, add_zero]
    have hdvd_k : Δ ∣ (k₁ + k₂) :=
      hcop_Δ_q₁.dvd_of_dvd_mul_left ⟨y + k₂, by rw [← hkey, mul_comm]⟩
    have hk12_zero : k₁ + k₂ = 0 := by
      by_contra hk12_ne
      have hΔ_le_k : Δ.natDegree ≤ (k₁ + k₂).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_k hk12_ne
      have hrhs_ne : q₁ * (k₁ + k₂) ≠ 0 := mul_ne_zero hq₁_mon.ne_zero hk12_ne
      have hlhs_ne : (y + k₂) * Δ ≠ 0 := hkey.symm ▸ hrhs_ne
      have hyk2_ne : y + k₂ ≠ 0 := left_ne_zero_of_mul hlhs_ne
      have hyk2_mem : y + k₂ ∈ polySpace m := add_mem_polySpace hy_mem hk₂_mem
      have hyk2_deg : (y + k₂).natDegree < m := natDegree_lt_of_mem_polySpace hm hyk2_mem
      have hdeg_eq : (y + k₂).natDegree + Δ.natDegree = m + (k₁ + k₂).natDegree := by
        have h := congrArg Polynomial.natDegree hkey
        rwa [natDegree_mul hyk2_ne hΔ0, natDegree_mul hq₁_mon.ne_zero hk12_ne, hq₁_deg] at h
      omega
    have hk1_eq_k2 : k₁ = k₂ := (poly_add_eq_zero_iff _ _).mp hk12_zero
    rw [hk12_zero, mul_zero] at hkey
    have hyk2_zero : y + k₂ = 0 :=
      (mul_eq_zero.mp hkey).resolve_right hΔ0
    have hy_eq_k2 : y = k₂ := (poly_add_eq_zero_iff _ _).mp hyk2_zero
    have hy_eq_k1 : k₁ = y := hk1_eq_k2.trans hy_eq_k2.symm
    -- Substitute `k₁ = y` back into `y * r₁ + 1 = q₁ * k₁`:
    rw [hy_eq_k1] at hk₁
    have hunit_eq : y * (q₁ + r₁) = 1 := by
      calc y * (q₁ + r₁) = q₁ * y + y * r₁ := by ring
        _ = (y * r₁ + 1) + y * r₁ := by rw [← hk₁]
        _ = 1 + (y * r₁ + y * r₁) := by ring
        _ = 1 := by rw [poly_add_self, add_zero]
    have hisUnit : IsUnit (q₁ + r₁) :=
      ⟨⟨q₁ + r₁, y, by rw [mul_comm, hunit_eq], hunit_eq⟩, rfl⟩
    have hqr1 : q₁ + r₁ = 1 := (isUnit_iff_eq_one _).mp hisUnit
    have hr1_lt_q1 : r₁.degree < q₁.degree := by
      rw [degree_eq_natDegree hq₁_mon.ne_zero, hq₁_deg]
      exact mem_polySpace_iff.mp hr₁_mem
    have hqr_deg : (q₁ + r₁).natDegree = m := by
      rw [natDegree_add_eq_left_of_degree_lt hr1_lt_q1, hq₁_deg]
    rw [hqr1, natDegree_one] at hqr_deg
    omega

open Classical in
/-- **Proposition 1.7(ii), Part B (`prop:dual-field` part (ii)): Full-space derangement of `𝒫_{< m}`
for distinct irreducibles `q₁, q₂ ∈ 𝒫_m` (`m ≥ 1`).**
With `0̄_{q_i} = 0`, `Φ_{q₁, Δ}` is a fixed-point-free permutation of the entire vector space
`𝒫_{< m} ≅ 𝔽₂^m` (with two-sided inverse `Φ_{q₂, Δ}`). -/
theorem prop_1_7_ii_irreducible_full_derangement {m : ℕ} {q₁ q₂ : F2Poly}
    (hm : 1 ≤ m) (hq₁ : q₁ ∈ primeShell m) (hq₂ : q₂ ∈ primeShell m) (hne : q₁ ≠ q₂) :
    (∀ y ∈ polySpace m,
      dualFieldPhi q₁ q₂ y ∈ polySpace m ∧
      dualFieldPhi q₂ q₁ (dualFieldPhi q₁ q₂ y) = y) ∧
    (∀ y ∈ polySpace m, dualFieldPhi q₁ q₂ y ≠ y) := by
  obtain ⟨hq1_mon, hq1_deg, hq1_irr⟩ := mem_primeShell_iff.mp hq₁
  obtain ⟨hq2_mon, hq2_deg, hq2_irr⟩ := mem_primeShell_iff.mp hq₂
  have hq1_shell : q₁ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hq1_mon, hq1_deg⟩
  have hq2_shell : q₂ ∈ monicShell m := mem_monicShell_iff.mpr ⟨hq2_mon, hq2_deg⟩
  have hq1_1 : 1 ≤ q₁.natDegree := hq1_deg ▸ hm
  have hq2_1 : 1 ≤ q₂.natDegree := hq2_deg ▸ hm
  have hcop : IsCoprime q₁ q₂ := by
    rw [Irreducible.coprime_iff_not_dvd hq1_irr]
    intro hdvd
    exact hne (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      hq1_mon hq2_mon hdvd (by rw [hq1_deg, hq2_deg])).symm
  -- Any nonzero `z ∈ polySpace m` is coprime to any irreducible of degree `m`:
  have hcop_of_nz : ∀ {z P : F2Poly}, z ∈ polySpace m → z ≠ 0 → P ∈ primeShell m →
      IsCoprime z P := by
    intro z P hz hznz hP
    obtain ⟨_, hPdeg, hPirr⟩ := mem_primeShell_iff.mp hP
    exact IsCoprime.symm <| (Irreducible.coprime_iff_not_dvd hPirr).mpr fun hdvd => by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hznz
      have hlt := natDegree_lt_of_mem_polySpace hm hz
      omega
  let Δ := q₁ + q₂
  have hΔ0 : Δ ≠ 0 := fun hz => hne ((poly_add_eq_zero_iff q₁ q₂).mp hz)
  have hΔ_mem : Δ ∈ polySpace m := by
    rcases Finset.mem_image.mp hq1_shell with ⟨u₁, hu₁, h1⟩
    rcases Finset.mem_image.mp hq2_shell with ⟨u₂, hu₂, h2⟩
    dsimp [Δ]; rw [← h1, ← h2]
    have halg : (X ^ m + u₁) + (X ^ m + u₂) = u₁ + u₂ := by
      calc (X ^ m + u₁) + (X ^ m + u₂) = (X ^ m + X ^ m) + (u₁ + u₂) := by ring
        _ = u₁ + u₂ := by rw [poly_add_self, zero_add]
    rw [halg]; exact add_mem_polySpace hu₁ hu₂
  have hΔ_cop1 : IsCoprime Δ q₁ := hcop_of_nz hΔ_mem hΔ0 hq₁
  have hΔ_cop2 : IsCoprime Δ q₂ := hcop_of_nz hΔ_mem hΔ0 hq₂
  have hpartA := prop_1_7_ii_dual_field_derangement hm hq1_shell hq2_shell hcop
  have hDelta_symm : q₂ + q₁ = Δ := add_comm q₂ q₁
  refine ⟨?_, ?_⟩
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      unfold dualFieldPhi
      change modInv (modInv 0 q₁ + Δ) q₂ ∈ polySpace m ∧
        modInv (modInv (modInv (modInv 0 q₁ + Δ) q₂) q₂ + (q₂ + q₁)) q₁ = 0
      rw [modInv_zero hq1_1, zero_add, hDelta_symm]
      have hmem2 : modInv Δ q₂ ∈ polySpace m := hq2_deg ▸ modInv_mem_polySpace hq2_1 hΔ_cop2
      rw [modInv_involutive hq2_1 (hq2_deg.symm ▸ hΔ_mem) hΔ_cop2, poly_add_self,
        modInv_zero hq1_1]
      exact ⟨hmem2, rfl⟩
    · have hy_cop1 : IsCoprime y q₁ := hcop_of_nz hy hy0 hq₁
      by_cases hy_inv : modInv y q₁ = Δ
      · have hy_eq : y = modInv Δ q₁ := by
          rw [← hy_inv, modInv_involutive hq1_1 (hq1_deg.symm ▸ hy) hy_cop1]
        unfold dualFieldPhi
        change modInv (modInv y q₁ + Δ) q₂ ∈ polySpace m ∧
          modInv (modInv (modInv (modInv y q₁ + Δ) q₂) q₂ + (q₂ + q₁)) q₁ = y
        rw [hy_inv, poly_add_self, modInv_zero hq2_1, modInv_zero hq2_1, zero_add,
          hDelta_symm, ← hy_eq]
        exact ⟨zero_mem_polySpace m, rfl⟩
      · have hr2_nz : modInv y q₁ + Δ ≠ 0 :=
          fun hz => hy_inv ((poly_add_eq_zero_iff _ _).mp hz)
        have hr1_mem : modInv y q₁ ∈ polySpace m := hq1_deg ▸ modInv_mem_polySpace hq1_1 hy_cop1
        have hr2_mem : modInv y q₁ + Δ ∈ polySpace m := add_mem_polySpace hr1_mem hΔ_mem
        have hr2_cop2 : IsCoprime (modInv y q₁ + Δ) q₂ := hcop_of_nz hr2_mem hr2_nz hq₂
        have hy_dom : y ∈ dualInvertibleDomain m q₁ q₂ :=
          Finset.mem_filter.mpr ⟨hy, hy_cop1, hr2_cop2⟩
        obtain ⟨hz_dom, hinv⟩ := hpartA.1 y hy_dom
        exact ⟨(Finset.mem_filter.mp hz_dom).1, hinv⟩
  · intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      unfold dualFieldPhi
      change modInv (modInv 0 q₁ + Δ) q₂ ≠ 0
      rw [modInv_zero hq1_1, zero_add]
      exact modInv_ne_zero hq2_1 hΔ_cop2
    · have hy_cop1 : IsCoprime y q₁ := hcop_of_nz hy hy0 hq₁
      by_cases hy_inv : modInv y q₁ = Δ
      · unfold dualFieldPhi
        change modInv (modInv y q₁ + Δ) q₂ ≠ y
        rw [hy_inv, poly_add_self, modInv_zero hq2_1]
        exact Ne.symm hy0
      · have hr2_nz : modInv y q₁ + Δ ≠ 0 :=
          fun hz => hy_inv ((poly_add_eq_zero_iff _ _).mp hz)
        have hr1_mem : modInv y q₁ ∈ polySpace m := hq1_deg ▸ modInv_mem_polySpace hq1_1 hy_cop1
        have hr2_mem : modInv y q₁ + Δ ∈ polySpace m := add_mem_polySpace hr1_mem hΔ_mem
        have hr2_cop2 : IsCoprime (modInv y q₁ + Δ) q₂ := hcop_of_nz hr2_mem hr2_nz hq₂
        have hy_dom : y ∈ dualInvertibleDomain m q₁ q₂ :=
          Finset.mem_filter.mpr ⟨hy, hy_cop1, hr2_cop2⟩
        exact hpartA.2 y hy_dom

/-! ## Theorem 1.2(ii): Affine Quotient-Bucket Coset Identity and Strict Injectivity -/

/-- Top-bit quotient `H_p := ⌊w₁ / (p T^{m - k})⌋` of Theorem 1.2(ii). -/
noncomputable def topBitQuotient (w₁ p : F2Poly) (m k : ℕ) : F2Poly :=
  w₁ /ₘ (p * X ^ (m - k))

open Classical in
/-- **Theorem 1.2(ii) (`thm:affine-shift` part (ii)): Quotient-bucket coset decomposition,
strict injectivity at macroscopic overhang `Δ₀ ≥ k`, and pairwise disjointness of cofactor boxes.**
For `m ≥ 2`, `1 ≤ Δ₀ ≤ m - 1`, `w₀ ∈ 𝒫_{< 2m}` of degree `m + Δ₀`, `w₁ := w₀ + T^m`,
and `1 ≤ k ≤ m - 1`:
1. `w₁ ∈ ℳ_{m + Δ₀}`, and for every `p ∈ 𝒫_k`, `H_p := ⌊w₁ / (p T^{m - k})⌋ ∈ ℳ_{Δ₀}`,
   `H_p = Q_p /ₘ T^{m - k}` (where `Q_p = w₁ /ₘ p`), and
   `Q_p + 𝒫_{< m - k} = H_p T^{m - k} + 𝒫_{< m - k}`.
2. Whenever `Δ₀ ≥ k`, `p ↦ H_p` is strictly injective on `𝒫_k`, and distinct primes
   `p₁ ≠ p₂ ∈ 𝒫_k` produce pairwise disjoint cofactor boxes
   `(Q_{p₁} + 𝒫_{< m - k}) ∩ (Q_{p₂} + 𝒫_{< m - k}) = ∅`. -/
theorem thm_1_2_ii_quotient_bucket_injectivity
    {m Δ₀ k : ℕ} {w₀ : F2Poly}
    (_hm : 2 ≤ m) (hΔ_pos : 1 ≤ Δ₀) (_hΔ_ub : Δ₀ ≤ m - 1)
    (_hw₀_mem : w₀ ∈ polySpace (2 * m)) (hw₀_deg : w₀.natDegree = m + Δ₀)
    (_hk_pos : 1 ≤ k) (hk_ub : k ≤ m - 1) :
    let w₁ := w₀ + X ^ m
    w₁ ∈ monicShell (m + Δ₀) ∧
    (∀ p ∈ primeShell k,
      let Q_p := w₁ /ₘ p
      let H_p := topBitQuotient w₁ p m k
      H_p ∈ monicShell Δ₀ ∧
      H_p = Q_p /ₘ X ^ (m - k) ∧
      ultrametricBox Q_p (m - k) = ultrametricBox (H_p * X ^ (m - k)) (m - k)) ∧
    (k ≤ Δ₀ →
      (∀ p₁ ∈ primeShell k, ∀ p₂ ∈ primeShell k,
        topBitQuotient w₁ p₁ m k = topBitQuotient w₁ p₂ m k → p₁ = p₂) ∧
      (∀ p₁ ∈ primeShell k, ∀ p₂ ∈ primeShell k, p₁ ≠ p₂ →
        Disjoint (ultrametricBox (w₁ /ₘ p₁) (m - k))
                 (ultrametricBox (w₁ /ₘ p₂) (m - k)))) := by
  intro w₁
  have hw₀_nz : w₀ ≠ 0 := by intro h; simp [h] at hw₀_deg; omega
  have hw₀_mon : w₀.Monic := monic_of_ne_zero hw₀_nz
  have hXm_lt : (X ^ m : F2Poly).degree < w₀.degree := by
    rw [degree_X_pow, degree_eq_natDegree hw₀_nz, hw₀_deg]
    exact_mod_cast (by omega : m < m + Δ₀)
  have hw₁_mon : w₁.Monic := hw₀_mon.add_of_left hXm_lt
  have hw₁_deg : w₁.natDegree = m + Δ₀ := by
    dsimp [w₁]
    rw [natDegree_add_eq_left_of_degree_lt hXm_lt, hw₀_deg]
  have hw₁_shell : w₁ ∈ monicShell (m + Δ₀) := mem_monicShell_iff.mpr ⟨hw₁_mon, hw₁_deg⟩
  have hcore : ∀ p ∈ primeShell k,
      let Q_p := w₁ /ₘ p
      let H_p := topBitQuotient w₁ p m k
      H_p ∈ monicShell Δ₀ ∧
      H_p = Q_p /ₘ X ^ (m - k) ∧
      ultrametricBox Q_p (m - k) = ultrametricBox (H_p * X ^ (m - k)) (m - k) := by
    intro p hp
    obtain ⟨hp_mon, hp_deg, _⟩ := mem_primeShell_iff.mp hp
    let Q_p := w₁ /ₘ p
    let H_p := topBitQuotient w₁ p m k
    have hpX_mon : (p * X ^ (m - k)).Monic := hp_mon.mul (monic_X_pow (m - k))
    have hpX_deg : (p * X ^ (m - k)).natDegree = m := by
      rw [natDegree_mul hp_mon.ne_zero (monic_X_pow (m - k)).ne_zero, hp_deg, natDegree_X_pow]
      omega
    -- Show `H_p = Q_p /ₘ X^(m - k)` via `div_modByMonic_unique`:
    have hdiv_eq : H_p = Q_p /ₘ X ^ (m - k) := by
      have hq1 := Polynomial.modByMonic_add_div w₁ p
      have hq2 := Polynomial.modByMonic_add_div Q_p (X ^ (m - k))
      let rem := w₁ %ₘ p + p * (Q_p %ₘ X ^ (m - k))
      have hcomb : rem + (p * X ^ (m - k)) * (Q_p /ₘ X ^ (m - k)) = w₁ := by
        dsimp [rem]
        calc w₁ %ₘ p + p * (Q_p %ₘ X ^ (m - k)) + (p * X ^ (m - k)) * (Q_p /ₘ X ^ (m - k))
            = w₁ %ₘ p + p * (Q_p %ₘ X ^ (m - k) + X ^ (m - k) * (Q_p /ₘ X ^ (m - k))) := by ring
          _ = w₁ %ₘ p + p * Q_p := by rw [hq2]
          _ = w₁ := hq1
      have hrem_lt : rem.degree < (p * X ^ (m - k)).degree := by
        rw [degree_eq_natDegree hpX_mon.ne_zero, hpX_deg]
        have h1 : (w₁ %ₘ p).degree < (m : WithBot ℕ) := by
          calc (w₁ %ₘ p).degree < p.degree := Polynomial.degree_modByMonic_lt w₁ hp_mon
            _ = (k : WithBot ℕ) := by rw [degree_eq_natDegree hp_mon.ne_zero, hp_deg]
            _ < (m : WithBot ℕ) := by exact_mod_cast (by omega : k < m)
        have h2 : (p * (Q_p %ₘ X ^ (m - k))).degree < (m : WithBot ℕ) := by
          by_cases hrz : Q_p %ₘ X ^ (m - k) = 0
          · simp [hrz]
          · rw [degree_mul, degree_eq_natDegree hp_mon.ne_zero, hp_deg,
              degree_eq_natDegree hrz]
            have hlt_mk := Polynomial.degree_modByMonic_lt Q_p (monic_X_pow (m - k))
            rw [degree_X_pow, degree_eq_natDegree hrz] at hlt_mk
            have hlt_nat : (Q_p %ₘ X ^ (m - k)).natDegree < m - k := WithBot.coe_lt_coe.mp hlt_mk
            exact_mod_cast (by omega : k + (Q_p %ₘ X ^ (m - k)).natDegree < m)
        exact lt_of_le_of_lt (degree_add_le _ _) (max_lt h1 h2)
      exact (Polynomial.div_modByMonic_unique (Q_p /ₘ X ^ (m - k)) rem hpX_mon
        ⟨hcomb, hrem_lt⟩).1
    -- Show `H_p ∈ monicShell Δ₀`:
    have hHp_deg : H_p.natDegree = Δ₀ := by
      dsimp [H_p, topBitQuotient]
      rw [Polynomial.natDegree_divByMonic w₁ hpX_mon, hw₁_deg, hpX_deg]
      omega
    have hHp_nz : H_p ≠ 0 := by intro hz; simp [hz] at hHp_deg; omega
    have hHp_shell : H_p ∈ monicShell Δ₀ :=
      mem_monicShell_iff.mpr ⟨monic_of_ne_zero hHp_nz, hHp_deg⟩
    -- Show `ultrametricBox Q_p (m - k) = ultrametricBox (H_p * X^(m - k)) (m - k)`:
    have hbox_eq : ultrametricBox Q_p (m - k) = ultrametricBox (H_p * X ^ (m - k)) (m - k) := by
      apply ultrametricBox_eq_of_add_mem
      have hq2 := Polynomial.modByMonic_add_div Q_p (X ^ (m - k))
      rw [← hdiv_eq] at hq2
      have hdiff_eq : Q_p + H_p * X ^ (m - k) = Q_p %ₘ X ^ (m - k) := by
        calc Q_p + H_p * X ^ (m - k)
            = (Q_p %ₘ X ^ (m - k) + X ^ (m - k) * H_p) + H_p * X ^ (m - k) := by
                nth_rw 1 [← hq2]
          _ = Q_p %ₘ X ^ (m - k) + (H_p * X ^ (m - k) + H_p * X ^ (m - k)) := by ring
          _ = Q_p %ₘ X ^ (m - k) := by rw [poly_add_self, add_zero]
      rw [hdiff_eq, mem_polySpace_iff]
      simpa [degree_X_pow] using Polynomial.degree_modByMonic_lt Q_p (monic_X_pow (m - k))
    exact ⟨hHp_shell, hdiv_eq, hbox_eq⟩
  refine ⟨hw₁_shell, hcore, ?_⟩
  intro hk_le_Δ
  have hinj : ∀ p₁ ∈ primeShell k, ∀ p₂ ∈ primeShell k,
      topBitQuotient w₁ p₁ m k = topBitQuotient w₁ p₂ m k → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hHeq
    by_contra hne
    obtain ⟨hp1_mon, hp1_deg, _⟩ := mem_primeShell_iff.mp hp₁
    obtain ⟨hp2_mon, hp2_deg, _⟩ := mem_primeShell_iff.mp hp₂
    let H := topBitQuotient w₁ p₁ m k
    have hH_shell : H ∈ monicShell Δ₀ := (hcore p₁ hp₁).1
    obtain ⟨hH_mon, hH_deg⟩ := mem_monicShell_iff.mp hH_shell
    have hp1X_mon : (p₁ * X ^ (m - k)).Monic := hp1_mon.mul (monic_X_pow (m - k))
    have hp2X_mon : (p₂ * X ^ (m - k)).Monic := hp2_mon.mul (monic_X_pow (m - k))
    have hp1X_deg : (p₁ * X ^ (m - k)).natDegree = m := by
      rw [natDegree_mul hp1_mon.ne_zero (monic_X_pow (m - k)).ne_zero, hp1_deg, natDegree_X_pow]
      omega
    have hp2X_deg : (p₂ * X ^ (m - k)).natDegree = m := by
      rw [natDegree_mul hp2_mon.ne_zero (monic_X_pow (m - k)).ne_zero, hp2_deg, natDegree_X_pow]
      omega
    let R₁ := w₁ %ₘ (p₁ * X ^ (m - k))
    let R₂ := w₁ %ₘ (p₂ * X ^ (m - k))
    have h1 := Polynomial.modByMonic_add_div w₁ (p₁ * X ^ (m - k))
    have h2 := Polynomial.modByMonic_add_div w₁ (p₂ * X ^ (m - k))
    change R₁ + (p₁ * X ^ (m - k)) * H = w₁ at h1
    change R₂ + (p₂ * X ^ (m - k)) * topBitQuotient w₁ p₂ m k = w₁ at h2
    rw [← hHeq] at h2
    have hR1_mem : R₁ ∈ polySpace m := by
      rw [mem_polySpace_iff]
      have hlt := Polynomial.degree_modByMonic_lt w₁ hp1X_mon
      rwa [degree_eq_natDegree hp1X_mon.ne_zero, hp1X_deg] at hlt
    have hR2_mem : R₂ ∈ polySpace m := by
      rw [mem_polySpace_iff]
      have hlt := Polynomial.degree_modByMonic_lt w₁ hp2X_mon
      rwa [degree_eq_natDegree hp2X_mon.ne_zero, hp2X_deg] at hlt
    have hR12_mem : R₁ + R₂ ∈ polySpace m := add_mem_polySpace hR1_mem hR2_mem
    have hprod_eq : H * (p₁ + p₂) * X ^ (m - k) = R₁ + R₂ := by
      have hsum : (R₁ + (p₁ * X ^ (m - k)) * H) + (R₂ + (p₂ * X ^ (m - k)) * H) = 0 := by
        rw [h1, h2, poly_add_self]
      have halg : (R₁ + (p₁ * X ^ (m - k)) * H) + (R₂ + (p₂ * X ^ (m - k)) * H) =
          (H * (p₁ + p₂) * X ^ (m - k)) + (R₁ + R₂) := by ring
      rw [halg] at hsum
      exact (poly_add_eq_zero_iff _ _).mp hsum
    have hp12_nz : p₁ + p₂ ≠ 0 := fun h => hne ((poly_add_eq_zero_iff _ _).mp h)
    have hlhs_nz : H * (p₁ + p₂) * X ^ (m - k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hH_mon.ne_zero hp12_nz) (monic_X_pow (m - k)).ne_zero
    have hlhs_deg : m ≤ (H * (p₁ + p₂) * X ^ (m - k)).natDegree := by
      rw [natDegree_mul (mul_ne_zero hH_mon.ne_zero hp12_nz) (monic_X_pow (m - k)).ne_zero,
        natDegree_mul hH_mon.ne_zero hp12_nz, hH_deg, natDegree_X_pow]
      omega
    have hrhs_deg : (R₁ + R₂).natDegree < m :=
      natDegree_lt_of_mem_polySpace (by omega) hR12_mem
    rw [hprod_eq] at hlhs_deg
    omega
  refine ⟨hinj, ?_⟩
  intro p₁ hp₁ p₂ hp₂ hne
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [(hcore p₁ hp₁).2.2] at hy₁
  rw [(hcore p₂ hp₂).2.2] at hy₂
  have h1P := mem_ultrametricBox_iff.mp hy₁
  have h2P := mem_ultrametricBox_iff.mp hy₂
  have hsum_P : (topBitQuotient w₁ p₁ m k + topBitQuotient w₁ p₂ m k) * X ^ (m - k) ∈
      polySpace (m - k) := by
    have h := add_mem_polySpace h1P h2P
    have halg : (topBitQuotient w₁ p₁ m k * X ^ (m - k) + y) +
        (topBitQuotient w₁ p₂ m k * X ^ (m - k) + y) =
        (topBitQuotient w₁ p₁ m k + topBitQuotient w₁ p₂ m k) * X ^ (m - k) := by
      calc (topBitQuotient w₁ p₁ m k * X ^ (m - k) + y) +
            (topBitQuotient w₁ p₂ m k * X ^ (m - k) + y)
          = (topBitQuotient w₁ p₁ m k + topBitQuotient w₁ p₂ m k) * X ^ (m - k) + (y + y) := by ring
        _ = (topBitQuotient w₁ p₁ m k + topBitQuotient w₁ p₂ m k) * X ^ (m - k) := by
              rw [poly_add_self, add_zero]
    rwa [halg] at h
  have hH_diff_zero : topBitQuotient w₁ p₁ m k + topBitQuotient w₁ p₂ m k = 0 := by
    by_contra hnz
    have hprod_nz := mul_ne_zero hnz (monic_X_pow (m - k)).ne_zero
    have hlt := natDegree_lt_of_mem_polySpace (by omega) hsum_P
    rw [natDegree_mul hnz (monic_X_pow (m - k)).ne_zero, natDegree_X_pow] at hlt
    omega
  exact hne (hinj p₁ hp₁ p₂ hp₂ ((poly_add_eq_zero_iff _ _).mp hH_diff_zero))

end F2ShortKloosterman
