module

public import F2ShortKloosterman.Preliminaries
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Galois–Moore Discriminant Trace Formula on the Irreducible Shell

This module formalizes Section 5.2 (**Theorem 1.6**, `thm:galois-moore`) of
*Short Incomplete Kloosterman Sums over `𝔽₂[T]` down to the Quarter-Root Threshold and
Characteristic-2 Structural Identities*, together with the exact Galois-orbit prime-counting
identities on `𝒫_k` used in Section 2.2:

* The degree-`m` finite field `F2m m := GaloisField 2 m` (`𝔽_{2^m}`), its Frobenius endomorphisms
  `frobeniusPow m j`, and the absolute field trace `traceF2m : F2m m → F2` (`Tr_{𝔽_{2^m}/𝔽_2}`).
* The Moore–Frobenius difference product `mooreDiscriminant m`
  (`D_m(X) := ∏_{j = 1}^{m - 1} (X + X^{2^j})`, of degree `2^m - 2` for `m ≥ 2`) and the
  primitive locus `primF2m m` (`𝔽_{2^m}^{prim}`), proving
  `{α ∈ 𝔽_{2^m} : deg minpoly_{𝔽_2}(α) = m} = {α ∈ 𝔽_{2^m} : D_m(α) ≠ 0}`.
* **Theorem 1.6(i)** (`thm_1_6_i_galois_moore_pointwise`):
  `P'(α) = D_m(α) ≠ 0` and
  `Res_∞(a P̄_M / M) = Res_∞(a M̄_P / P) = Tr_{𝔽_{2^m}/𝔽_2}(a(α) / (M(α) D_m(α)))`.
* **Theorem 1.6(ii)** (`thm_1_6_ii_galois_moore_prime_sum`):
  `S_{prime}(M; a) = (1 / m) ∑_{α ∈ 𝔽_{2^m}^{prim}, M(α) ≠ 0} (-1)^{Tr(a(α) / (M(α) D_m(α)))}`.
* Exact prime-shell orbit count `(primF2m k).card = k * (primeShell k).card` and the subfield
  bounds `k |𝒫_k| ≤ 2^k` and `2^k - 2 · 2^{⌊k / 2⌋} ≤ k |𝒫_k|`.
-/

@[expose] public section

open Polynomial

namespace F2ShortKloosterman

/-! ## Finite Field `𝔽_{2^m}`, Characteristic-2 Arithmetic, and Frobenius Powers -/

/-- The finite field `𝔽_{2^m}` of cardinality `2^m` over `𝔽_2 = ZMod 2`. -/
abbrev F2m (m : ℕ) : Type := GaloisField 2 m

/-- The ambient finite set of all elements of `𝔽_{2^m}` (constructed via `Set.Finite.toFinset`
without introducing a global `Fintype` diamond). -/
noncomputable def univF2m (m : ℕ) : Finset (F2m m) :=
  Set.Finite.toFinset (Set.finite_univ : (Set.univ : Set (F2m m)).Finite)

@[simp]
theorem mem_univF2m (m : ℕ) (α : F2m m) : α ∈ univF2m m := by
  simp [univF2m]

theorem card_univF2m {m : ℕ} (hm : 1 ≤ m) : (univF2m m).card = 2 ^ m := by
  let _ : Fintype (F2m m) := Fintype.ofFinite (F2m m)
  have huniv : univF2m m = Finset.univ := by
    ext x
    simp [univF2m]
  rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 m (by omega : m ≠ 0)

theorem f2m_two_eq_zero {K : Type*} [CommRing K] [CharP K 2] : (2 : K) = 0 :=
  CharP.cast_eq_zero K 2

@[simp]
theorem f2m_add_self {K : Type*} [CommRing K] [CharP K 2] (x : K) : x + x = 0 := by
  calc x + x = (2 : K) * x := (two_mul x).symm
    _ = 0 := by rw [f2m_two_eq_zero, zero_mul]

theorem f2m_sub_eq_add {K : Type*} [CommRing K] [CharP K 2] (x y : K) : x - y = x + y := by
  calc x - y = x - y + (y + y) := by rw [f2m_add_self, add_zero]
    _ = x + y := by ring

@[simp]
theorem f2m_neg_eq_self {K : Type*} [CommRing K] [CharP K 2] (x : K) : -x = x := by
  calc -x = 0 - x := (zero_sub x).symm
    _ = 0 + x := f2m_sub_eq_add 0 x
    _ = x := zero_add x

theorem f2m_add_eq_zero_iff {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    x + y = 0 ↔ x = y := by
  rw [← f2m_sub_eq_add, sub_eq_zero]

theorem f2m_add_sq {K : Type*} [CommRing K] [CharP K 2] (x y : K) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
    _ = x ^ 2 + y ^ 2 := by rw [f2m_add_self, add_zero]

theorem f2m_add_pow_two_pow {K : Type*} [CommRing K] [CharP K 2] (j : ℕ) (x y : K) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, f2m_add_sq, ← pow_mul, ← pow_mul]

theorem f2m_pow_card {m : ℕ} (hm : 1 ≤ m) (α : F2m m) : α ^ (2 ^ m) = α := by
  let _ : Fintype (F2m m) := Fintype.ofFinite (F2m m)
  have hcard : Fintype.card (F2m m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 m (by omega : m ≠ 0)
  rw [← hcard]
  exact FiniteField.pow_card α

/-- The `j`-th iterate Frobenius `𝔽_2`-algebra endomorphism `α ↦ α^{2^j}` on `𝔽_{2^m}`. -/
noncomputable def frobeniusPow (m j : ℕ) : F2m m →ₐ[F2] F2m m where
  toFun α := α ^ (2 ^ j)
  map_one' := one_pow _
  map_mul' α β := mul_pow α β _
  map_zero' := zero_pow (pow_ne_zero j two_ne_zero)
  map_add' α β := f2m_add_pow_two_pow j α β
  commutes' c := by
    rcases f2_eq_zero_or_one c with rfl | rfl
    · simp [zero_pow (pow_ne_zero j two_ne_zero)]
    · simp

theorem aeval_frobeniusPow {m : ℕ} (j : ℕ) (α : F2m m) (f : F2Poly) :
    aeval (α ^ (2 ^ j)) f = (aeval α f) ^ (2 ^ j) :=
  Polynomial.aeval_algHom_apply (frobeniusPow m j) α f

/-! ## Moore–Frobenius Difference Product and Absolute Field Trace -/

/-- The Moore–Frobenius difference product `D_m(X) := ∏_{j = 1}^{m - 1} (X + X^{2^j}) ∈ 𝔽₂[X]`. -/
noncomputable def mooreDiscriminant (m : ℕ) : F2Poly :=
  ∏ j ∈ Finset.Ico 1 m, (X + X ^ (2 ^ j))

theorem aeval_mooreDiscriminant (m : ℕ) (α : F2m m) :
    aeval α (mooreDiscriminant m) = ∏ j ∈ Finset.Ico 1 m, (α + α ^ (2 ^ j)) := by
  simp [mooreDiscriminant, map_prod]

/-- For `m ≥ 2`, `deg D_m = 2^m - 2`. -/
theorem natDegree_mooreDiscriminant {m : ℕ} (hm : 2 ≤ m) :
    (mooreDiscriminant m).natDegree = 2 ^ m - 2 := by
  have hfactor : ∀ j : ℕ, 1 ≤ j →
      (X + X ^ (2 ^ j) : F2Poly) ≠ 0 ∧ (X + X ^ (2 ^ j) : F2Poly).natDegree = 2 ^ j := by
    intro j hj
    have hgt : 1 < 2 ^ j := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have hdeg_lt : (X : F2Poly).degree < (X ^ (2 ^ j) : F2Poly).degree := by
      rw [degree_X, degree_X_pow]
      exact_mod_cast hgt
    have hnd : (X + X ^ (2 ^ j) : F2Poly).natDegree = 2 ^ j := by
      rw [add_comm, natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow]
    refine ⟨?_, hnd⟩
    intro hz
    rw [hz, natDegree_zero] at hnd
    omega
  have hind : ∀ k : ℕ, 2 ≤ k →
      (∏ j ∈ Finset.Ico 1 k, (X + X ^ (2 ^ j) : F2Poly)) ≠ 0 ∧
      (∏ j ∈ Finset.Ico 1 k, (X + X ^ (2 ^ j) : F2Poly)).natDegree = 2 ^ k - 2 := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn2 : 2 ≤ n
      · obtain ⟨hnz, hdeg⟩ := ih hn2
        obtain ⟨hfnz, hfdeg⟩ := hfactor n (by omega)
        have hico : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : n ∉ Finset.Ico 1 n := by simp
        rw [hico, Finset.prod_insert hnotmem]
        refine ⟨mul_ne_zero hfnz hnz, ?_⟩
        rw [natDegree_mul hfnz hnz, hfdeg, hdeg]
        have hpow_ge : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]
        omega
      · have hn1 : n = 1 := by omega
        subst hn1
        have hico1 : Finset.Ico 1 2 = {1} := by decide
        rw [hico1, Finset.prod_singleton]
        exact hfactor 1 le_rfl
  exact (hind m hm).2

open Classical in
/-- The absolute field trace `Tr_{𝔽_{2^m}/𝔽_2} : 𝔽_{2^m} → 𝔽_2`, defined by the Frobenius sum
`∑_{j = 0}^{m - 1} x^{2^j} ∈ {0, 1} = 𝔽_2`. -/
noncomputable def traceF2m {m : ℕ} (x : F2m m) : F2 :=
  if (∑ j ∈ Finset.range m, x ^ (2 ^ j)) = 0 then 0 else 1

open Classical in
theorem algebraMap_traceF2m {m : ℕ} (hm : 1 ≤ m) (x : F2m m) :
    algebraMap F2 (F2m m) (traceF2m x) = ∑ j ∈ Finset.range m, x ^ (2 ^ j) := by
  let t : F2m m := ∑ j ∈ Finset.range m, x ^ (2 ^ j)
  -- Show `t ^ 2 = t`:
  have ht_sq : t ^ 2 = t := by
    have hmap : t ^ 2 = ∑ j ∈ Finset.range m, x ^ (2 ^ (j + 1)) := by
      change frobeniusPow m 1 t = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (x ^ (2 ^ j)) ^ 2 = x ^ (2 ^ (j + 1))
      rw [← pow_mul, ← pow_succ]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
    rw [hmap, Finset.sum_range_succ]
    dsimp [t]
    rw [Finset.sum_range_succ', pow_zero, pow_one, f2m_pow_card hm x]
  -- Hence `t * (t + 1) = 0`, so `t = 0` or `t = 1`:
  have hmul0 : t * (t + 1) = 0 := by
    calc t * (t + 1) = t ^ 2 + t := by ring
      _ = t + t := by rw [ht_sq]
      _ = 0 := f2m_add_self t
  unfold traceF2m
  change algebraMap F2 (F2m m) (if t = 0 then 0 else 1) = t
  rcases mul_eq_zero.mp hmul0 with ht0 | ht1
  · simp [ht0]
  · have ht_eq1 : t = 1 := by
      calc t = (t + 1) + 1 := by rw [add_assoc, f2m_add_self, add_zero]
        _ = 1 := by rw [ht1, zero_add]
    simp [ht_eq1]

/-! ## Primitive Locus `𝔽_{2^m}^{prim}`, Galois Orbits, and Moore Characterization -/

open Classical in
/-- The primitive degree-`m` locus `𝔽_{2^m}^{prim} := {α ∈ 𝔽_{2^m} : deg minpoly_{𝔽_2}(α) = m}`. -/
noncomputable def primF2m (m : ℕ) : Finset (F2m m) :=
  (univF2m m).filter (fun α => (minpoly F2 α).natDegree = m)

/-- Every `α ∈ 𝔽_{2^m}` (`m ≥ 1`) has `minpoly F2 α` monic irreducible of degree `d ∣ m` (`d ≥ 1`)
and satisfies `α^{2^d} = α`. -/
theorem minpoly_natDegree_dvd_and_pow_eq {m : ℕ} (hm : 1 ≤ m) (α : F2m m) :
    let P := minpoly F2 α
    P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ∣ m ∧ α ^ (2 ^ P.natDegree) = α := by
  have hint : IsIntegral F2 α := Algebra.IsIntegral.isIntegral α
  let P := minpoly F2 α
  have hmon : P.Monic := minpoly.monic hint
  have hirr : Irreducible P := minpoly.irreducible hint
  have hdeg_pos : 1 ≤ P.natDegree := Irreducible.natDegree_pos hirr
  have _ : Fact (Irreducible P) := ⟨hirr⟩
  let φ : AdjoinRoot P →ₐ[F2] F2m m :=
    AdjoinRoot.liftAlgHom P (Algebra.ofId F2 (F2m m)) α (minpoly.aeval F2 α)
  have hφ_root : φ (AdjoinRoot.root P) = α := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfin_P : Module.finrank F2 (AdjoinRoot P) = P.natDegree :=
    (AdjoinRoot.powerBasis hmon.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hmon.ne_zero)
  have hfin_L : Module.finrank F2 (F2m m) = m := GaloisField.finrank 2 (by omega : m ≠ 0)
  have hdvd : P.natDegree ∣ m := by
    rw [← hfin_P, ← hfin_L]
    exact FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨φ⟩
  have _ : Module.Finite F2 (AdjoinRoot P) := hmon.finite_adjoinRoot
  have _ : Finite (AdjoinRoot P) := Module.finite_of_finite F2
  let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
  have hcard_P : Fintype.card (AdjoinRoot P) = 2 ^ P.natDegree := by
    rw [← FiniteField.pow_finrank_eq_card 2 (AdjoinRoot P), hfin_P]
  have hroot_pow : (AdjoinRoot.root P) ^ (2 ^ P.natDegree) = AdjoinRoot.root P := by
    rw [← hcard_P]
    exact FiniteField.pow_card (AdjoinRoot.root P)
  have hα_pow : α ^ (2 ^ P.natDegree) = α := by
    calc α ^ (2 ^ P.natDegree) = (φ (AdjoinRoot.root P)) ^ (2 ^ P.natDegree) := by rw [← hφ_root]
      _ = φ ((AdjoinRoot.root P) ^ (2 ^ P.natDegree)) := (map_pow φ _ _).symm
      _ = α := by rw [hroot_pow, hφ_root]
  exact ⟨hmon, hirr, hdeg_pos, hdvd, hα_pow⟩

/-- If `D_m(α) ≠ 0`, the `m` Frobenius powers `j ↦ α^{2^j}` (`0 ≤ j < m`) are all distinct. -/
theorem frobenius_injOn_of_moore_ne_zero {m : ℕ} (hm : 1 ≤ m) {α : F2m m}
    (hD : aeval α (mooreDiscriminant m) ≠ 0) :
    Set.InjOn (fun j : ℕ => α ^ (2 ^ j)) (Finset.range m) := by
  have hno_fix : ∀ k : ℕ, 1 ≤ k → k < m → α ^ (2 ^ k) ≠ α := by
    intro k hk1 hkm hfix
    apply hD
    rw [aeval_mooreDiscriminant]
    refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hk1, hkm⟩) ?_
    rw [hfix, f2m_add_self]
  have hstep : ∀ {a b : ℕ}, a < b → b < m → α ^ (2 ^ a) = α ^ (2 ^ b) → False := by
    intro a b hlt hbm hab
    have hpow : (α ^ (2 ^ a)) ^ (2 ^ (m - a)) = (α ^ (2 ^ b)) ^ (2 ^ (m - a)) :=
      congrArg (fun x : F2m m => x ^ (2 ^ (m - a))) hab
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at hpow
    have ha_add : a + (m - a) = m := by omega
    have hb_add : b + (m - a) = m + (b - a) := by omega
    rw [ha_add, hb_add, pow_add, pow_mul, f2m_pow_card hm α] at hpow
    exact hno_fix (b - a) (by omega) (by omega) hpow.symm
  intro i hi j hj heq
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  dsimp only at heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hstep hlt hj heq)
  · rfl
  · exact False.elim (hstep hgt hi heq.symm)

/-- Galois descent for a Frobenius-periodic orbit: if `α^{2^j} = α` with `j ≥ 1`, then
`Q(X) = ∏_{i < j} (X + α^{2^i})` descends to a monic polynomial `Q₀ ∈ 𝔽₂[X]` of degree `j`
vanishing at `α`. -/
private theorem frob_invariant_poly_lifts {m j : ℕ} {α : F2m m}
    (hj1 : 1 ≤ j) (hfix : α ^ (2 ^ j) = α) :
    ∃ Q₀ : F2Poly, Q₀.Monic ∧ Q₀.natDegree = j ∧ aeval α Q₀ = 0 := by
  let Q : (F2m m)[X] := ∏ i ∈ Finset.range j, (X + C (α ^ (2 ^ i)))
  have hQ_mon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => by
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ i)))]
      exact Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = j := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => by
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ i)))]
      exact Polynomial.monic_X_sub_C _]
    have h1 : ∀ i ∈ Finset.range j, (X + C (α ^ (2 ^ i)) : (F2m m)[X]).natDegree = 1 := by
      intro i _
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ i)))]
      exact Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  -- `Q` is invariant under coefficient-wise squaring `frobeniusPow m 1`:
  let σ : F2m m →+* F2m m := (frobeniusPow m 1).toRingHom
  have hQ_frob : Q.map σ = Q := by
    dsimp [Q]
    rw [Polynomial.map_prod]
    have hterm : ∀ i : ℕ,
        (X + C (α ^ (2 ^ i)) : (F2m m)[X]).map σ = X + C (α ^ (2 ^ (i + 1))) := by
      intro i
      rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      congr 2
      change (α ^ (2 ^ i)) ^ 2 = α ^ (2 ^ (i + 1))
      rw [← pow_mul, ← pow_succ]
    simp_rw [hterm]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨n, rfl⟩
    rw [Finset.prod_range_succ]
    conv_rhs => rw [Finset.prod_range_succ']
    rw [pow_zero, pow_one, hfix]
  -- Every coefficient `c` of `Q` satisfies `c^2 = c`, hence `c ∈ {0, 1}`:
  have hcoeff_01 : ∀ n : ℕ, Q.coeff n = 0 ∨ Q.coeff n = 1 := by
    intro n
    have hsq : (Q.coeff n) ^ 2 = Q.coeff n := by
      have hc := congrArg (fun p : (F2m m)[X] => p.coeff n) hQ_frob
      rwa [Polynomial.coeff_map] at hc
    have hmul : Q.coeff n * (Q.coeff n + 1) = 0 := by
      calc Q.coeff n * (Q.coeff n + 1) = (Q.coeff n) ^ 2 + Q.coeff n := by ring
        _ = Q.coeff n + Q.coeff n := by rw [hsq]
        _ = 0 := f2m_add_self _
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · right
      calc Q.coeff n = (Q.coeff n + 1) + 1 := by rw [add_assoc, f2m_add_self, add_zero]
        _ = 1 := by rw [h1, zero_add]
  open Classical in
  let Q₀ : F2Poly :=
    ∑ n ∈ Finset.range (j + 1), C (if Q.coeff n = 0 then (0 : F2) else 1) * X ^ n
  have hQ₀_map : Q₀.map (algebraMap F2 (F2m m)) = Q := by
    ext n
    rw [Polynomial.coeff_map]
    -- Compute `Q₀.coeff n`:
    have hQ₀_c : Q₀.coeff n =
        if n < j + 1 then (if Q.coeff n = 0 then (0 : F2) else 1) else 0 := by
      dsimp [Q₀]
      have hsum_c : ∀ S : Finset ℕ, ∀ f : ℕ → F2Poly,
          (∑ k ∈ S, f k).coeff n = ∑ k ∈ S, (f k).coeff n := by
        intro S f
        refine Finset.induction_on S (by simp) fun a S hna ih => ?_
        rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]
      rw [hsum_c]
      by_cases hn : n < j + 1
      · rw [Finset.sum_eq_single n]
        · simp only [hn, ↓reduceIte]
          split_ifs <;> simp
        · intro b _ hb
          rw [coeff_C_mul, coeff_X_pow]
          simp [Ne.symm hb]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr hn))
      · simp only [hn, ↓reduceIte]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbn : n ≠ b := fun h => hn (h ▸ Finset.mem_range.mp hb)
        rw [coeff_C_mul, coeff_X_pow]
        simp [hbn]
    rw [hQ₀_c]
    by_cases hn : n < j + 1
    · simp only [hn, ↓reduceIte]
      rcases hcoeff_01 n with hc0 | hc1
      · simp [hc0]
      · simp [hc1]
    · simp only [hn, ↓reduceIte, map_zero]
      symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
  have hQ₀_deg : Q₀.natDegree = j := by
    have h := congrArg Polynomial.natDegree hQ₀_map
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F2 (F2m m)).injective, hQ_deg] at h
  have hQ₀_nz : Q₀ ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hQ₀_deg
    omega
  have hQ₀_mon : Q₀.Monic := monic_of_ne_zero hQ₀_nz
  have hQ₀_eval : aeval α Q₀ = 0 := by
    rw [aeval_def, ← Polynomial.eval_map, hQ₀_map]
    dsimp [Q]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < j)) ?_
    simp [f2m_add_self]
  exact ⟨Q₀, hQ₀_mon, hQ₀_deg, hQ₀_eval⟩

open Classical in
/-- Exact equivalence of the two definitions of `𝔽_{2^m}^{prim}` in **Theorem 1.6**:
`α ∈ primF2m m ↔ D_m(α) ≠ 0`, and also `α ∈ primF2m m ↔ minpoly F2 α ∈ primeShell m`. -/
theorem mem_primF2m_iff_moore_ne_zero {m : ℕ} (hm : 1 ≤ m) (α : F2m m) :
    (α ∈ primF2m m ↔ aeval α (mooreDiscriminant m) ≠ 0) ∧
    (α ∈ primF2m m ↔ minpoly F2 α ∈ primeShell m) := by
  obtain ⟨hmon, hirr, hdeg_pos, hdvd, _⟩ := minpoly_natDegree_dvd_and_pow_eq hm α
  let P := minpoly F2 α
  have hdeg_le : (minpoly F2 α).natDegree ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hshell_iff : α ∈ primF2m m ↔ P ∈ primeShell m := by
    simp only [primF2m, Finset.mem_filter, mem_univF2m, true_and, mem_primeShell_iff, P]
    exact ⟨fun hd => ⟨hmon, hd, hirr⟩, fun h => h.2.1⟩
  refine ⟨?_, hshell_iff⟩
  simp only [primF2m, Finset.mem_filter, mem_univF2m, true_and]
  constructor
  · intro hdeg_eq hD0
    rw [aeval_mooreDiscriminant, Finset.prod_eq_zero_iff] at hD0
    rcases hD0 with ⟨j, hj, hsum0⟩
    rw [Finset.mem_Ico] at hj
    have hfix : α ^ (2 ^ j) = α := ((f2m_add_eq_zero_iff _ _).mp hsum0).symm
    obtain ⟨Q₀, _, hQ₀_deg, hQ₀_eval⟩ := frob_invariant_poly_lifts hj.1 hfix
    have hdvd_Q₀ : minpoly F2 α ∣ Q₀ := minpoly.dvd F2 α hQ₀_eval
    have hQ₀_nz : Q₀ ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hQ₀_deg; omega
    have hle_j : (minpoly F2 α).natDegree ≤ j :=
      hQ₀_deg ▸ Polynomial.natDegree_le_of_dvd hdvd_Q₀ hQ₀_nz
    omega
  · intro hD_ne
    have hinj := frobenius_injOn_of_moore_ne_zero hm hD_ne
    let S : Finset (F2m m) := (Finset.range m).image (fun j => α ^ (2 ^ j))
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    let PL := P.map (algebraMap F2 (F2m m))
    have hPL_mon : PL.Monic := hmon.map _
    have hPL_deg : PL.natDegree = (minpoly F2 α).natDegree := hmon.natDegree_map _
    have hPL_eval0 : ∀ x ∈ S, PL.eval x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Polynomial.eval_map, ← aeval_def, aeval_frobeniusPow, minpoly.aeval,
        zero_pow (pow_ne_zero j two_ne_zero)]
    by_contra hne_m
    have hlt_m : PL.degree < (S.card : WithBot ℕ) := by
      rw [hS_card, degree_eq_natDegree hPL_mon.ne_zero, hPL_deg]
      exact_mod_cast (by omega : (minpoly F2 α).natDegree < m)
    exact hPL_mon.ne_zero (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero S hlt_m hPL_eval0)

/-- Every `P ∈ primeShell m` (`m ≥ 1`) has at least one root `α ∈ primF2m m` in `𝔽_{2^m}`. -/
theorem exists_root_in_F2m {m : ℕ} (hm : 1 ≤ m) {P : F2Poly} (hP : P ∈ primeShell m) :
    ∃ α ∈ primF2m m, aeval α P = 0 := by
  obtain ⟨hP_mon, hP_deg, hP_irr⟩ := mem_primeShell_iff.mp hP
  have _ : Fact (Irreducible P) := ⟨hP_irr⟩
  have hfin_P : Module.finrank F2 (AdjoinRoot P) = m :=
    (AdjoinRoot.powerBasis hP_mon.ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim hP_mon.ne_zero).trans hP_deg)
  have hfin_L : Module.finrank F2 (F2m m) = m := GaloisField.finrank 2 (by omega : m ≠ 0)
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := F2) (K := AdjoinRoot P) (L := F2m m) (by rw [hfin_P, hfin_L])
  let α : F2m m := φ (AdjoinRoot.root P)
  have hroot : aeval α P = 0 := by
    dsimp [α]
    rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hmin : P = minpoly F2 α := minpoly.eq_of_irreducible_of_monic hP_irr hroot hP_mon
  have hmem : α ∈ primF2m m := by
    rw [(mem_primF2m_iff_moore_ne_zero hm α).2, ← hmin]
    exact hP
  exact ⟨α, hmem, hroot⟩

open Classical in
/-- Complete linear splitting of `P ∈ primeShell m` over `𝔽_{2^m}` around any root `α`:
`P(X) = ∏_{j = 0}^{m - 1} (X + α^{2^j})` in `𝔽_{2^m}[X]`. -/
theorem primeShell_map_eq_prod_frobenius {m : ℕ} (hm : 1 ≤ m) {P : F2Poly}
    (hP : P ∈ primeShell m) {α : F2m m} (hroot : aeval α P = 0) :
    α ∈ primF2m m ∧
    P.map (algebraMap F2 (F2m m)) = ∏ j ∈ Finset.range m, (X + C (α ^ (2 ^ j))) := by
  obtain ⟨hP_mon, hP_deg, hP_irr⟩ := mem_primeShell_iff.mp hP
  have hmin : P = minpoly F2 α := minpoly.eq_of_irreducible_of_monic hP_irr hroot hP_mon
  have hα_prim : α ∈ primF2m m := by
    rw [(mem_primF2m_iff_moore_ne_zero hm α).2, ← hmin]
    exact hP
  have hD_ne : aeval α (mooreDiscriminant m) ≠ 0 :=
    (mem_primF2m_iff_moore_ne_zero hm α).1.mp hα_prim
  have hinj := frobenius_injOn_of_moore_ne_zero hm hD_ne
  let S : Finset (F2m m) := (Finset.range m).image (fun j => α ^ (2 ^ j))
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  let PL := P.map (algebraMap F2 (F2m m))
  let Rhs : (F2m m)[X] := ∏ j ∈ Finset.range m, (X + C (α ^ (2 ^ j)))
  have hPL_mon : PL.Monic := hP_mon.map _
  have hRhs_mon : Rhs.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => by
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ j)))]
      exact Polynomial.monic_X_sub_C _
  have hPL_deg : PL.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hPL_mon.ne_zero, hP_mon.natDegree_map, hP_deg]
  have hRhs_deg : Rhs.degree = (m : WithBot ℕ) := by
    rw [degree_eq_natDegree hRhs_mon.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun j _ => by
        rw [← f2m_sub_eq_add X (C (α ^ (2 ^ j)))]
        exact Polynomial.monic_X_sub_C _]
    have h1 : ∀ j ∈ Finset.range m, (X + C (α ^ (2 ^ j)) : (F2m m)[X]).natDegree = 1 := by
      intro j _
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ j)))]
      exact Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  refine ⟨hα_prim, Polynomial.eq_of_degree_le_of_eval_finset_eq S ?_ ?_ ?_ ?_⟩
  · rw [hPL_deg, hS_card]
  · rw [hPL_deg, hRhs_deg]
  · rw [hPL_mon.leadingCoeff, hRhs_mon.leadingCoeff]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hl : PL.eval (α ^ (2 ^ j)) = 0 := by
      rw [Polynomial.eval_map, ← aeval_def, aeval_frobeniusPow, hroot,
        zero_pow (pow_ne_zero j two_ne_zero)]
    have hr : Rhs.eval (α ^ (2 ^ j)) = 0 := by
      dsimp [Rhs]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero hj ?_
      simp [f2m_add_self]
    rw [hl, hr]

/-! ## Derivative Evaluation, Lagrange Partial Fractions, and Proof of Theorem 1.6(i) -/

private theorem derivative_eval_linear_mul {K : Type*} [Field K] [CharP K 2]
    (r : K) (Q : K[X]) :
    ((X + C r) * Q).derivative.eval r = Q.eval r := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_add_C, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, f2m_add_self, zero_mul, add_zero]

open Classical in
/-- Lagrange partial-fraction residue formula over `𝔽_{2^m}`: for `P ∈ primeShell m` (`m ≥ 1`),
any root `α ∈ 𝔽_{2^m}` of `P`, and any `f ∈ 𝔽₂[X]`,
`P'(α) = D_m(α) ≠ 0` and `Res_∞(f / P) = Tr_{𝔽_{2^m}/𝔽_2}((f %ₘ P)(α) / D_m(α))`. -/
theorem resInf_eq_traceF2m_of_primeShell {m : ℕ} (hm : 1 ≤ m) {P : F2Poly}
    (hP : P ∈ primeShell m) {α : F2m m} (hroot : aeval α P = 0) (f : F2Poly) :
    aeval α P.derivative = aeval α (mooreDiscriminant m) ∧
    aeval α (mooreDiscriminant m) ≠ 0 ∧
    resInf f P = traceF2m (aeval α (f %ₘ P) / aeval α (mooreDiscriminant m)) := by
  obtain ⟨_, hP_deg, _⟩ := mem_primeShell_iff.mp hP
  obtain ⟨hα_prim, hPL_prod⟩ := primeShell_map_eq_prod_frobenius hm hP hroot
  have hD_ne : aeval α (mooreDiscriminant m) ≠ 0 :=
    (mem_primF2m_iff_moore_ne_zero hm α).1.mp hα_prim
  let PL := P.map (algebraMap F2 (F2m m))
  -- 1. Evaluate `P'(α) = D_m(α)` by splitting off the `j = 0` factor `X + C α`:
  have hrange_split : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hP_deriv_α : aeval α P.derivative = aeval α (mooreDiscriminant m) := by
    have heval : aeval α P.derivative = PL.derivative.eval α := by
      rw [aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map]
    rw [heval]
    change (P.map (algebraMap F2 (F2m m))).derivative.eval α = _
    rw [hPL_prod, hrange_split, Finset.prod_insert (by simp), pow_zero, pow_one,
      derivative_eval_linear_mul, Polynomial.eval_prod, aeval_mooreDiscriminant]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  -- Also for every `i ∈ range m`, `PL.derivative.eval (α^{2^i}) = ∏_{k ≠ i} (α^{2^i} + α^{2^k})`:
  have hPL_deriv_conj : ∀ i ∈ Finset.range m,
      (∏ k ∈ (Finset.range m).erase i, (α ^ (2 ^ i) + α ^ (2 ^ k))) =
        (aeval α (mooreDiscriminant m)) ^ (2 ^ i) := by
    intro i hi
    have hsplit_i : PL = (X + C (α ^ (2 ^ i))) *
        ∏ k ∈ (Finset.range m).erase i, (X + C (α ^ (2 ^ k))) := by
      change P.map (algebraMap F2 (F2m m)) = _
      conv_lhs => rw [hPL_prod, ← Finset.insert_erase hi]
      rw [Finset.prod_insert (Finset.notMem_erase i _)]
    have hder_i := congrArg (fun q : (F2m m)[X] => q.derivative.eval (α ^ (2 ^ i))) hsplit_i
    rw [derivative_eval_linear_mul, Polynomial.eval_prod] at hder_i
    have hprod_eq : (∏ k ∈ (Finset.range m).erase i,
        (X + C (α ^ (2 ^ k)) : (F2m m)[X]).eval (α ^ (2 ^ i))) =
        ∏ k ∈ (Finset.range m).erase i, (α ^ (2 ^ i) + α ^ (2 ^ k)) :=
      Finset.prod_congr rfl fun k _ => by simp
    rw [hprod_eq] at hder_i
    rw [← hder_i]
    dsimp [PL]
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← aeval_def,
      aeval_frobeniusPow, hP_deriv_α]
  -- 2. Lagrange interpolation of `g := f %ₘ P ∈ polySpace m` on `S = {α^{2^j} : j < m}`:
  let g := f %ₘ P
  have hg_mem : g ∈ polySpace m := hP_deg ▸ modByMonic_mem_polySpace (hP_deg ▸ hm) f
  let gL := g.map (algebraMap F2 (F2m m))
  let c : ℕ → F2m m := fun j => (aeval α g / aeval α (mooreDiscriminant m)) ^ (2 ^ j)
  let B : ℕ → (F2m m)[X] := fun j =>
    ∏ k ∈ (Finset.range m).erase j, (X + C (α ^ (2 ^ k)))
  let L : (F2m m)[X] := ∑ j ∈ Finset.range m, C (c j) * B j
  have hB_mon : ∀ j ∈ Finset.range m, (B j).Monic ∧ (B j).natDegree = m - 1 := by
    intro j hj
    have hmon_j : (B j).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => by
        rw [← f2m_sub_eq_add X (C (α ^ (2 ^ k)))]
        exact Polynomial.monic_X_sub_C _
    refine ⟨hmon_j, ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => by
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ k)))]
      exact Polynomial.monic_X_sub_C _]
    have h1 : ∀ k ∈ (Finset.range m).erase j,
        (X + C (α ^ (2 ^ k)) : (F2m m)[X]).natDegree = 1 := by
      intro k _
      rw [← f2m_sub_eq_add X (C (α ^ (2 ^ k)))]
      exact Polynomial.natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hj,
      Finset.card_range, smul_eq_mul, mul_one]
  let S : Finset (F2m m) := (Finset.range m).image (fun j => α ^ (2 ^ j))
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injOn (frobenius_injOn_of_moore_ne_zero hm hD_ne), Finset.card_range]
  have hgL_eq_L : gL = L := by
    refine Polynomial.eq_of_degrees_lt_of_eval_finset_eq S ?_ ?_ ?_
    · rw [hS_card]
      exact lt_of_le_of_lt Polynomial.degree_map_le (mem_polySpace_iff.mp hg_mem)
    · rw [hS_card]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_
      intro j hj
      obtain ⟨hBm, hBd⟩ := hB_mon j hj
      by_cases hcj : c j = 0
      · simp [hcj, WithBot.bot_lt_coe m]
      · rw [degree_mul, degree_C hcj, zero_add, degree_eq_natDegree hBm.ne_zero, hBd]
        exact WithBot.coe_lt_coe.mpr (by omega : m - 1 < m)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have hl : gL.eval (α ^ (2 ^ i)) = (aeval α g) ^ (2 ^ i) := by
        rw [Polynomial.eval_map, ← aeval_def, aeval_frobeniusPow]
      rw [hl]
      have heval_sum : ∀ T : Finset ℕ, ∀ h : ℕ → (F2m m)[X],
          (∑ j ∈ T, h j).eval (α ^ (2 ^ i)) = ∑ j ∈ T, (h j).eval (α ^ (2 ^ i)) := by
        intro T h
        refine Finset.induction_on T (by simp) fun a T hna ih => ?_
        rw [Finset.sum_insert hna, Finset.sum_insert hna, Polynomial.eval_add, ih]
      dsimp [L]
      rw [heval_sum, Finset.sum_eq_single i]
      · rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hBi_eval : (B i).eval (α ^ (2 ^ i)) = (aeval α (mooreDiscriminant m)) ^ (2 ^ i) := by
          dsimp [B]
          rw [Polynomial.eval_prod]
          have hpeq : (∏ k ∈ (Finset.range m).erase i,
              (X + C (α ^ (2 ^ k)) : (F2m m)[X]).eval (α ^ (2 ^ i))) =
              ∏ k ∈ (Finset.range m).erase i, (α ^ (2 ^ i) + α ^ (2 ^ k)) :=
            Finset.prod_congr rfl fun k _ => by simp
          rw [hpeq]
          exact hPL_deriv_conj i hi
        rw [hBi_eval]
        dsimp [c]
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hD_ne)]
      · intro j _ hne
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hBj0 : (B j).eval (α ^ (2 ^ i)) = 0 := by
          dsimp [B]
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hi⟩) ?_
          simp [f2m_add_self]
        rw [hBj0, mul_zero]
      · intro hnot
        exact False.elim (hnot hi)
  -- 3. Compare `.coeff (m - 1)` on both sides of `gL = L`:
  have hcoeff_eq := congrArg (fun q : (F2m m)[X] => q.coeff (m - 1)) hgL_eq_L
  have hlhs_c : gL.coeff (m - 1) = algebraMap F2 (F2m m) (resInf f P) := by
    dsimp [gL, g]
    rw [Polynomial.coeff_map, resInf, hP_deg]
  have hrhs_c : L.coeff (m - 1) =
      algebraMap F2 (F2m m) (traceF2m (aeval α g / aeval α (mooreDiscriminant m))) := by
    rw [algebraMap_traceF2m hm]
    dsimp [L]
    have hsum_c : ∀ T : Finset ℕ, ∀ h : ℕ → (F2m m)[X],
        (∑ j ∈ T, h j).coeff (m - 1) = ∑ j ∈ T, (h j).coeff (m - 1) := by
      intro T h
      refine Finset.induction_on T (by simp) fun a T hna ih => ?_
      rw [Finset.sum_insert hna, Finset.sum_insert hna, coeff_add, ih]
    rw [hsum_c]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hBm, hBd⟩ := hB_mon j hj
    rw [coeff_C_mul, ← hBd, ← Polynomial.leadingCoeff, hBm.leadingCoeff, mul_one]
  rw [hlhs_c, hrhs_c] at hcoeff_eq
  exact ⟨hP_deriv_α, hD_ne, (algebraMap F2 (F2m m)).injective hcoeff_eq⟩

theorem irreducible_isCoprime_of_not_dvd {P M : F2Poly}
    (hP_irr : Irreducible P) (hndvd : ¬ P ∣ M) : IsCoprime P M := by
  let g := EuclideanDomain.gcd P M
  have hgp : g ∣ P := EuclideanDomain.gcd_dvd_left P M
  have hgm : g ∣ M := EuclideanDomain.gcd_dvd_right P M
  rcases hgp with ⟨q, hPq⟩
  have hunit_g : IsUnit g := by
    rcases hP_irr.isUnit_or_isUnit hPq with hug | huq
    · exact hug
    · have hq1 : q = 1 := (isUnit_iff_eq_one q).mp huq
      rw [hq1, mul_one] at hPq
      exact False.elim (hndvd (hPq ▸ hgm))
  have hg1 : g = 1 := (isUnit_iff_eq_one g).mp hunit_g
  have hab : g = P * EuclideanDomain.gcdA P M + M * EuclideanDomain.gcdB P M :=
    EuclideanDomain.gcd_eq_gcd_ab P M
  rw [hg1] at hab
  exact ⟨EuclideanDomain.gcdA P M, EuclideanDomain.gcdB P M, by linear_combination -hab⟩

/-- **Theorem 1.6(i) (`thm:galois-moore` part (i)): Pointwise Galois–Moore discriminant trace
formula on the irreducible shell.**
For `m ≥ 2`, `M ∈ ℳ_{2m}`, `a ∈ 𝒫_{< 2m}` with `gcd(a, M) = 1`, `P ∈ 𝒫_m` with `P ∤ M`,
and any root `α ∈ 𝔽_{2^m}` of `P`, one has `α ∈ 𝔽_{2^m}^{prim}`, `M(α) ≠ 0`,
`P'(α) = D_m(α) ≠ 0`, and
`Res_∞(a P̄_M / M) = Res_∞(a M̄_P / P) = Tr_{𝔽_{2^m}/𝔽_2}(a(α) / (M(α) D_m(α)))`. -/
theorem thm_1_6_i_galois_moore_pointwise {m : ℕ} {M a P : F2Poly} {α : F2m m}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m))
    (hP : P ∈ primeShell m) (hndvd : ¬ P ∣ M) (hroot : aeval α P = 0) :
    α ∈ primF2m m ∧
    aeval α M ≠ 0 ∧
    aeval α P.derivative = aeval α (mooreDiscriminant m) ∧
    aeval α (mooreDiscriminant m) ≠ 0 ∧
    resInf (a * modInv P M) M = resInf (a * modInv M P) P ∧
    resInf (a * modInv M P) P =
      traceF2m (aeval α a / (aeval α M * aeval α (mooreDiscriminant m))) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hM_mon, hM_deg⟩ := mem_monicShell_iff.mp hM
  obtain ⟨hP_mon, hP_deg, hP_irr⟩ := mem_primeShell_iff.mp hP
  have hP1 : 1 ≤ P.natDegree := hP_deg ▸ hm1
  have hM1 : 1 ≤ M.natDegree := by omega
  have hcop_PM : IsCoprime P M := irreducible_isCoprime_of_not_dvd hP_irr hndvd
  -- 1. Two-modulus reciprocity `Res_∞(a P̄_M / M) = Res_∞(a M̄_P / P)`:
  have ha_deg_lt : a.degree < (((P * M).natDegree - 1 : ℕ) : WithBot ℕ) := by
    rw [natDegree_mul hP_mon.ne_zero hM_mon.ne_zero, hP_deg, hM_deg]
    exact lt_of_lt_of_le (mem_polySpace_iff.mp ha_mem)
      (by exact_mod_cast (by omega : 2 * m ≤ m + 2 * m - 1))
  have hrecip := (lemma_2_1_two_modulus_reciprocity hP1 hM1 hcop_PM).2.2 a ha_deg_lt
  have hres_swap : resInf (a * modInv P M) M = resInf (a * modInv M P) P :=
    ((f2m_add_eq_zero_iff _ _).mp hrecip).symm
  -- 2. Apply `resInf_eq_traceF2m_of_primeShell` to `f = a * modInv M P`:
  obtain ⟨hα_prim, _⟩ := primeShell_map_eq_prod_frobenius hm1 hP hroot
  obtain ⟨hP_der, hD_ne, hres_tr⟩ :=
    resInf_eq_traceF2m_of_primeShell hm1 hP hroot (a * modInv M P)
  -- 3. Evaluate `((a * modInv M P) %ₘ P)(α) = a(α) / M(α)` and `M(α) ≠ 0`:
  have hmin : P = minpoly F2 α := minpoly.eq_of_irreducible_of_monic hP_irr hroot hP_mon
  have hMα_ne : aeval α M ≠ 0 := by
    intro hM0
    apply hndvd
    rw [hmin]
    exact minpoly.dvd F2 α hM0
  rcases dvd_mul_modInv_add_one hP1 hcop_PM.symm with ⟨q, hq⟩
  have hM_inv_α : aeval α M * aeval α (modInv M P) = 1 := by
    have hev := congrArg (aeval α) hq
    rw [map_add, map_mul, map_one, map_mul, hroot, zero_mul] at hev
    exact (f2m_add_eq_zero_iff _ _).mp hev
  have hmod_eval : aeval α ((a * modInv M P) %ₘ P) = aeval α a / aeval α M := by
    have hdiv := Polynomial.modByMonic_add_div (a * modInv M P) P
    have hev := congrArg (aeval α) hdiv
    rw [map_add, map_mul, hroot, zero_mul, add_zero, map_mul] at hev
    rw [hev, eq_div_iff hMα_ne]
    calc aeval α a * aeval α (modInv M P) * aeval α M
        = aeval α a * (aeval α M * aeval α (modInv M P)) := by ring
      _ = aeval α a := by rw [hM_inv_α, mul_one]
  rw [hmod_eval, div_div] at hres_tr
  exact ⟨hα_prim, hMα_ne, hP_der, hD_ne, hres_swap, hres_tr⟩

/-! ## Orbit Partition, Proof of Theorem 1.6(ii), and Prime-Shell Subfield Bounds -/

open Classical in
/-- Each `P ∈ 𝒫_m` (`m ≥ 1`) has exact root fiber cardinality `m` inside `𝔽_{2^m}^{prim}`. -/
theorem card_primF2m_fiber_of_primeShell {m : ℕ} (hm : 1 ≤ m) {P : F2Poly}
    (hP : P ∈ primeShell m) :
    ((primF2m m).filter (fun α => minpoly F2 α = P)).card = m := by
  obtain ⟨hP_mon, _, hP_irr⟩ := mem_primeShell_iff.mp hP
  obtain ⟨α₀, hα₀_prim, hroot₀⟩ := exists_root_in_F2m hm hP
  obtain ⟨_, hPL_prod⟩ := primeShell_map_eq_prod_frobenius hm hP hroot₀
  have hD_ne : aeval α₀ (mooreDiscriminant m) ≠ 0 :=
    (mem_primF2m_iff_moore_ne_zero hm α₀).1.mp hα₀_prim
  have hinj := frobenius_injOn_of_moore_ne_zero hm hD_ne
  have hfiber_eq : (primF2m m).filter (fun α => minpoly F2 α = P) =
      (Finset.range m).image (fun j => α₀ ^ (2 ^ j)) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, hmin⟩
      have hev0 : (P.map (algebraMap F2 (F2m m))).eval α = 0 := by
        rw [Polynomial.eval_map, ← aeval_def, ← hmin, minpoly.aeval]
      rw [hPL_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev0
      rcases hev0 with ⟨j, hj, hj0⟩
      rw [Finset.mem_range] at hj
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hj0
      exact ⟨j, hj, ((f2m_add_eq_zero_iff _ _).mp hj0).symm⟩
    · rintro ⟨j, _, rfl⟩
      have hroot_j : aeval (α₀ ^ (2 ^ j)) P = 0 := by
        rw [aeval_frobeniusPow, hroot₀, zero_pow (pow_ne_zero j two_ne_zero)]
      have hmin_j : P = minpoly F2 (α₀ ^ (2 ^ j)) :=
        minpoly.eq_of_irreducible_of_monic hP_irr hroot_j hP_mon
      refine ⟨?_, hmin_j.symm⟩
      rw [(mem_primF2m_iff_moore_ne_zero hm _).2, ← hmin_j]
      exact hP
  rw [hfiber_eq, Finset.card_image_of_injOn hinj, Finset.card_range]

open Classical in
/-- **Theorem 1.6(ii) (`thm:galois-moore` part (ii), Equation (1.7)): Exact Galois–Moore rational
Artin–Schreier sum formula for `S_{prime}(M; a)`.** -/
theorem thm_1_6_ii_galois_moore_prime_sum {m : ℕ} {M a : F2Poly}
    (hm : 2 ≤ m) (hM : M ∈ monicShell (2 * m)) (ha_mem : a ∈ polySpace (2 * m)) :
    primeKloostermanSum m M a =
      (1 / (m : ℝ)) *
        ∑ α ∈ (primF2m m).filter (fun α => aeval α M ≠ 0),
          (-1 : ℝ) ^
            (traceF2m (aeval α a / (aeval α M * aeval α (mooreDiscriminant m)))).val := by
  have hm1 : 1 ≤ m := by omega
  let Pset := (primeShell m).filter (fun P => ¬ P ∣ M)
  let Aset := (primF2m m).filter (fun α => aeval α M ≠ 0)
  let fiber : F2Poly → Finset (F2m m) := fun P =>
    (primF2m m).filter (fun α => minpoly F2 α = P)
  have hbiUnion : Aset = Pset.biUnion fiber := by
    ext α
    simp only [Aset, Pset, fiber, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hα_prim, hMα_ne⟩
      have hP_shell : minpoly F2 α ∈ primeShell m :=
        (mem_primF2m_iff_moore_ne_zero hm1 α).2.mp hα_prim
      have hndvd : ¬ (minpoly F2 α ∣ M) := by
        rw [minpoly.dvd_iff]
        exact hMα_ne
      exact ⟨minpoly F2 α, ⟨hP_shell, hndvd⟩, hα_prim, rfl⟩
    · rintro ⟨P, ⟨_, hndvd⟩, hα_prim, hmin⟩
      refine ⟨hα_prim, ?_⟩
      intro hM0
      exact hndvd (hmin ▸ minpoly.dvd F2 α hM0)
  have hdisj : (Pset : Set F2Poly).PairwiseDisjoint fiber := by
    intro P₁ _ P₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    simp only [fiber, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  let term : F2m m → ℝ := fun α =>
    (-1 : ℝ) ^ (traceF2m (aeval α a / (aeval α M * aeval α (mooreDiscriminant m)))).val
  have hsum_biUnion : ∑ α ∈ Aset, term α = (m : ℝ) * primeKloostermanSum m M a := by
    rw [hbiUnion, Finset.sum_biUnion hdisj]
    unfold primeKloostermanSum
    change ∑ P ∈ Pset, ∑ α ∈ fiber P, term α = (m : ℝ) * ∑ P ∈ Pset, psi M (a * modInv P M)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP_mem => ?_
    simp only [Pset, Finset.mem_filter] at hP_mem
    have hconst : ∀ α ∈ fiber P, term α = psi M (a * modInv P M) := by
      intro α hα
      simp only [fiber, Finset.mem_filter] at hα
      have hroot : aeval α P = 0 := by rw [← hα.2]; exact minpoly.aeval F2 α
      obtain ⟨_, _, _, _, hres_swap, hres_tr⟩ :=
        thm_1_6_i_galois_moore_pointwise hm hM ha_mem hP_mem.1 hP_mem.2 hroot
      dsimp [term, psi]
      rw [hres_swap, hres_tr]
      rcases f2_eq_zero_or_one
        (traceF2m (aeval α a / (aeval α M * aeval α (mooreDiscriminant m)))) with hr | hr
      · rw [hr, ZMod.val_zero]; norm_num
      · rw [hr, ZMod.val_one]; norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_primF2m_fiber_of_primeShell hm1 hP_mem.1, nsmul_eq_mul]
  have hm_ne0 : (m : ℝ) ≠ 0 := by positivity
  rw [hsum_biUnion]
  field_simp [hm_ne0]

open Classical in
/-- Gauss orbit identity: `#𝔽_{2^k}^{prim} = k · |𝒫_k|` for every `k ≥ 1`. -/
theorem card_primF2m_eq_mul_card_primeShell {k : ℕ} (hk : 1 ≤ k) :
    (primF2m k).card = k * (primeShell k).card := by
  let fiber : F2Poly → Finset (F2m k) := fun P =>
    (primF2m k).filter (fun α => minpoly F2 α = P)
  have hpart : primF2m k = (primeShell k).biUnion fiber := by
    ext α
    simp only [fiber, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hα
      exact ⟨minpoly F2 α, (mem_primF2m_iff_moore_ne_zero hk α).2.mp hα, hα, rfl⟩
    · rintro ⟨_, _, hα, _⟩
      exact hα
  have hdisj : (primeShell k : Set F2Poly).PairwiseDisjoint fiber := by
    intro P₁ _ P₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    simp only [fiber, Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  have hcard : ∀ P ∈ primeShell k, (fiber P).card = k :=
    fun P hP => card_primF2m_fiber_of_primeShell hk hP
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Upper prime-counting bound over `𝔽₂[T]`: `k |𝒫_k| ≤ 2^k` for `k ≥ 1`. -/
theorem mul_card_primeShell_le {k : ℕ} (hk : 1 ≤ k) :
    k * (primeShell k).card ≤ 2 ^ k := by
  classical
  calc k * (primeShell k).card = (primF2m k).card :=
        (card_primF2m_eq_mul_card_primeShell hk).symm
    _ ≤ (univF2m k).card := Finset.card_filter_le _ _
    _ = 2 ^ k := card_univF2m hk

/-- Lower prime-counting bound over `𝔽₂[T]` (Section 2.2):
`2^k - 2 · 2^{⌊k / 2⌋} ≤ k |𝒫_k|` for `k ≥ 2`. -/
theorem two_pow_sub_le_mul_card_primeShell {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k - 2 * 2 ^ (k / 2) ≤ k * (primeShell k).card := by
  classical
  have hk1 : 1 ≤ k := by omega
  let compSet := (univF2m k).filter (fun α => (minpoly F2 α).natDegree ≠ k)
  have hpart_card : (primF2m k).card + compSet.card = 2 ^ k := by
    rw [← card_univF2m hk1, ← Finset.card_union_of_disjoint]
    · congr 1
      ext α
      simp only [primF2m, compSet, Finset.mem_union, Finset.mem_filter, mem_univF2m, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro α h1 h2
      simp only [primF2m, compSet, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  -- Every `α ∈ compSet` lies in `{α : α^{2^d} = α}` for some `1 ≤ d ≤ k / 2`:
  let subSet : ℕ → Finset (F2m k) := fun d => (univF2m k).filter (fun α => α ^ (2 ^ d) = α)
  have hcomp_sub : compSet ⊆ (Finset.Icc 1 (k / 2)).biUnion subSet := by
    intro α hα
    simp only [compSet, Finset.mem_filter, mem_univF2m, true_and] at hα
    obtain ⟨_, _, hd1, hd_dvd, hpow⟩ := minpoly_natDegree_dvd_and_pow_eq hk1 α
    let d := (minpoly F2 α).natDegree
    have hd_le_half : d ≤ k / 2 := by
      rcases hd_dvd with ⟨q, hkq⟩
      have hq_ge2 : 2 ≤ q := by
        by_contra hlt2
        have hq01 : q = 0 ∨ q = 1 := by omega
        rcases hq01 with rfl | rfl
        · omega
        · rw [mul_one] at hkq
          exact hα hkq.symm
      have h2d : 2 * d ≤ k := by
        calc 2 * d = d * 2 := mul_comm 2 d
          _ ≤ d * q := Nat.mul_le_mul_left d hq_ge2
          _ = k := hkq.symm
      omega
    rw [Finset.mem_biUnion]
    exact ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd_le_half⟩,
      Finset.mem_filter.mpr ⟨mem_univF2m k α, hpow⟩⟩
  -- Each `{α : α^{2^d} = α}` has cardinality `≤ 2^d`:
  have hsub_card : ∀ d ∈ Finset.Icc 1 (k / 2), (subSet d).card ≤ 2 ^ d := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    let Fd : (F2m k)[X] := X ^ (2 ^ d) + X
    have hgt : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd.1
    have hFd_deg : Fd.natDegree = 2 ^ d := by
      dsimp [Fd]
      rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
      rw [degree_X, degree_X_pow]
      exact_mod_cast hgt
    have hFd_nz : Fd ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hFd_deg; omega
    by_contra hgt_card
    have hlt_deg : Fd.degree < ((subSet d).card : WithBot ℕ) := by
      rw [degree_eq_natDegree hFd_nz, hFd_deg]
      exact_mod_cast (by omega : 2 ^ d < (subSet d).card)
    have hev0 : ∀ α ∈ subSet d, Fd.eval α = 0 := by
      intro α hα
      simp only [subSet, Finset.mem_filter] at hα
      dsimp [Fd]
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, hα.2, f2m_add_self]
    exact hFd_nz (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (subSet d) hlt_deg hev0)
  have hgeom_le : ∀ n : ℕ, (∑ d ∈ Finset.Icc 1 n, 2 ^ d) ≤ 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hicc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hicc, Finset.sum_insert hnot, pow_succ]
      omega
  have hcomp_le : compSet.card ≤ 2 * 2 ^ (k / 2) := by
    calc compSet.card ≤ ((Finset.Icc 1 (k / 2)).biUnion subSet).card :=
          Finset.card_le_card hcomp_sub
      _ ≤ ∑ d ∈ Finset.Icc 1 (k / 2), (subSet d).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ Finset.Icc 1 (k / 2), 2 ^ d := Finset.sum_le_sum hsub_card
      _ ≤ 2 * 2 ^ (k / 2) := hgeom_le (k / 2)
  rw [← card_primF2m_eq_mul_card_primeShell hk1]
  omega

end F2ShortKloosterman
