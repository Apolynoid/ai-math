module

public import F2PrimeShellKloosterman.WraparoundSemiprime

/-!
# Pascal–Bonferroni Sieve Transfer and Two-Way Logarithmic Equivalence

This module formalizes Section 3 (**Lemma 3.1**, `lem:bonferroni`, and **Theorem 1.2**,
`thm:bonferroni-equivalence`) of `paper_f2_prime_shell_kloosterman.tex`:

* **Lemma 3.1** (`pascal_alternating_sum_eq` and `lemma_3_1_pascal_bonferroni`):
  Exact alternating binomial telescoping identity and the Bonferroni truncation bound
  `|1_{ω = 0} - ∑_{j = 0}^K (-1)^j C(ω, j)| ≤ C(ω, K + 1)`.
* Zero-distortion coprime sifting equivalence (`rough_cond_iff_no_small_prime_factor`),
  unique squarefree product injectivity on `siftingPrimes`, and the elementary multinomial
  subset-product inequality (`factorial_mul_sum_powersetCard_le`).
* **Theorem 1.2(i)** (`thm_1_2_i_bonferroni_rough_transfer` and
  `thm_1_2_i_bonferroni_prime_shell_transfer`):
  Unconditional Pascal–Bonferroni transfer from unweighted short-shell sums `S^{(m - r)}(M; b)`
  (`0 ≤ r ≤ K z₀`) to the rough sum and `S_prime(M; a)` with zero `gcd(x, M)` sieve remainder.
* **Theorem 1.2(ii)** (`thm_1_2_ii_converse_large_prime_stratum_bound`):
  Exact unique-factorization bijection `(d, P) ↦ d P` on the smooth-by-large-prime stratum `𝒜₃`
  and its converse bound in terms of `ϑ_M(m)`.
-/

@[expose] public section

open Polynomial F2ShortKloosterman

set_option linter.longDeclaration false

namespace F2PrimeShellKloosterman

/-! ## Section 1: Exact Pascal–Bonferroni Truncation (Lemma 3.1) -/

/-- For `ω ≥ 1` and `K ≥ 0`, telescoping via Pascal's identity yields
`∑_{j = 0}^K (-1)^j C(ω, j) = (-1)^K C(ω - 1, K)`. -/
theorem pascal_alternating_sum_eq {ω : ℕ} (hω : 1 ≤ ω) (K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (-1 : ℤ) ^ j * (Nat.choose ω j : ℤ) =
      (-1 : ℤ) ^ K * (Nat.choose (ω - 1) K : ℤ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hω_eq : ω = (ω - 1) + 1 := by omega
    have hchoose : Nat.choose ω (K + 1) =
        Nat.choose (ω - 1) K + Nat.choose (ω - 1) (K + 1) := by
      conv_lhs => rw [hω_eq]
      exact Nat.choose_succ_succ (ω - 1) K
    rw [hchoose]
    push_cast
    rw [pow_succ (-1 : ℤ) K]
    ring

/-- **Lemma 3.1 (`lem:bonferroni`): Exact binomial Bonferroni truncation.**
For all integers `ω ≥ 0` and `K ≥ 0`,
`|1_{ω = 0} - ∑_{j = 0}^K (-1)^j C(ω, j)| ≤ C(ω, K + 1)`. -/
theorem lemma_3_1_pascal_bonferroni (ω K : ℕ) :
    |(if ω = 0 then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose ω j : ℝ)| ≤
      (Nat.choose ω (K + 1) : ℝ) := by
  rcases eq_or_ne ω 0 with rfl | hω0
  · simp only [↓reduceIte]
    rw [Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) * (Nat.choose 0 (k + 1) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Nat.choose_zero_succ]
    rw [hzero, zero_add]
    simp
  · have hω1 : 1 ≤ ω := Nat.pos_of_ne_zero hω0
    simp only [hω0, ↓reduceIte, zero_sub, abs_neg]
    have hcast : ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose ω j : ℝ) =
        (-1 : ℝ) ^ K * (Nat.choose (ω - 1) K : ℝ) := by
      exact_mod_cast pascal_alternating_sum_eq hω1 K
    rw [hcast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hle_nat : Nat.choose (ω - 1) K ≤ Nat.choose ω (K + 1) := by
      have hω_eq : ω = (ω - 1) + 1 := by omega
      conv_rhs => rw [hω_eq]
      rw [Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
    exact_mod_cast hle_nat

/-! ## Section 2: Coprime-Sifted Prime Sets, Subset Products, and Multinomial Bounds -/

open Classical in
/-- The sifting set `𝒫'_{≤ z₀} = ⋃_{1 ≤ k ≤ z₀} {p ∈ 𝒫_k : p ∤ M}` of small monic irreducibles
coprime to `M`. -/
noncomputable def siftingPrimes (z₀ : ℕ) (M : F2Poly) : Finset F2Poly :=
  (Finset.Icc 1 z₀).biUnion (fun k => (primeShell k).filter (fun p => ¬ p ∣ M))

open Classical in
/-- The Buchstab rough Kloosterman sum over
`{x ∈ ℳ_m : gcd(x, M) = 1 ∧ ∀ p ∈ 𝒫'_{≤ z₀}, p ∤ x}`. -/
noncomputable def roughKloostermanSum (m z₀ : ℕ) (M a : F2Poly) : ℝ :=
  ∑ x ∈ (monicShell m).filter (fun x => IsCoprime x M ∧ ∀ p ∈ siftingPrimes z₀ M, ¬ p ∣ x),
    psi M (a * modInv x M)

open Classical in
/-- Zero-distortion sifting lemma: for `x` coprime to `M`, having no prime factor in
`siftingPrimes z₀ M` (`𝒫'_{≤ z₀}`) is equivalent to having *no* prime factor of degree `≤ z₀` at
all (since `gcd(x, M) = 1` automatically excludes prime factors of `M`). -/
theorem rough_cond_iff_no_small_prime_factor {z₀ : ℕ} {M x : F2Poly} (hcop : IsCoprime x M) :
    (∀ p ∈ siftingPrimes z₀ M, ¬ p ∣ x) ↔
      (∀ k ∈ Finset.Icc 1 z₀, ∀ p ∈ primeShell k, ¬ p ∣ x) := by
  constructor
  · intro h k hk p hp hpx
    have hp_not_M : ¬ p ∣ M := by
      intro hpM
      have hirr := (mem_primeShell_iff.mp hp).2.2
      exact hirr.not_isUnit (hcop.isUnit_of_dvd' hpx hpM)
    exact h p (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨hp, hp_not_M⟩⟩) hpx
  · intro h p hp
    rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpf⟩
    exact h k hk p (Finset.mem_filter.mp hpf).1

open Classical in
private theorem mem_siftingPrimes_props {z₀ : ℕ} {M p : F2Poly} (hp : p ∈ siftingPrimes z₀ M) :
    1 ≤ p.natDegree ∧ p.natDegree ≤ z₀ ∧ p.Monic ∧ Irreducible p ∧ IsCoprime p M := by
  rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpf⟩
  rw [Finset.mem_Icc] at hk
  have hf := Finset.mem_filter.mp hpf
  obtain ⟨hmon, hdeg, hirr⟩ := mem_primeShell_iff.mp hf.1
  exact ⟨hdeg ▸ hk.1, hdeg ▸ hk.2, hmon, hirr,
    (Irreducible.coprime_iff_not_dvd hirr).mpr hf.2⟩

open Classical in
private theorem prod_sifting_subset_props {z₀ : ℕ} {M : F2Poly} {S : Finset F2Poly}
    (hS : S ⊆ siftingPrimes z₀ M) :
    (∏ p ∈ S, p).Monic ∧
      (∏ p ∈ S, p).natDegree = (∑ p ∈ S, p.natDegree) ∧
      IsCoprime (∏ p ∈ S, p) M := by
  refine Finset.induction_on S ?_ ?_ hS
  · intro _
    exact ⟨monic_one, natDegree_one, isCoprime_one_left⟩
  · intro q S hq_not ih hqS
    have hq_mem : q ∈ siftingPrimes z₀ M := hqS (Finset.mem_insert_self q S)
    have hS_sub : S ⊆ siftingPrimes z₀ M := fun r hr => hqS (Finset.mem_insert_of_mem hr)
    obtain ⟨_, _, hq_mon, _, hq_cop⟩ := mem_siftingPrimes_props hq_mem
    obtain ⟨hS_mon, hS_deg, hS_cop⟩ := ih hS_sub
    rw [Finset.prod_insert hq_not, Finset.sum_insert hq_not]
    exact ⟨hq_mon.mul hS_mon,
      (natDegree_mul hq_mon.ne_zero hS_mon.ne_zero).trans (by rw [hS_deg]),
      hq_cop.mul_left hS_cop⟩

open Classical in
private theorem prod_sifting_dvd_iff {z₀ : ℕ} {M : F2Poly} {S : Finset F2Poly}
    (hS : S ⊆ siftingPrimes z₀ M) (x : F2Poly) :
    (∏ p ∈ S, p) ∣ x ↔ S ⊆ (siftingPrimes z₀ M).filter (fun p => p ∣ x) := by
  constructor
  · intro hdvd p hp
    exact Finset.mem_filter.mpr ⟨hS hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩
  · refine Finset.induction_on S (fun _ _ => one_dvd x) ?_ hS
    intro q S hq_not ih hqS hsub
    have hq_in : q ∈ (siftingPrimes z₀ M).filter (fun p => p ∣ x) :=
      hsub (Finset.mem_insert_self q S)
    have hS_sub1 : S ⊆ siftingPrimes z₀ M := fun r hr => hqS (Finset.mem_insert_of_mem hr)
    have hS_sub2 : S ⊆ (siftingPrimes z₀ M).filter (fun p => p ∣ x) :=
      fun r hr => hsub (Finset.mem_insert_of_mem hr)
    have hqx : q ∣ x := (Finset.mem_filter.mp hq_in).2
    have hSx : (∏ p ∈ S, p) ∣ x := ih hS_sub1 hS_sub2
    obtain ⟨_, _, _, hq_irr, _⟩ := mem_siftingPrimes_props (Finset.mem_filter.mp hq_in).1
    have hcop_qS : IsCoprime q (∏ p ∈ S, p) := by
      refine Finset.induction_on S (fun _ _ => isCoprime_one_right) ?_ hS_sub1 hq_not
      intro r T hr_not ihT hrT hq_not_rT
      have hqr_ne : q ≠ r := fun heq => hq_not_rT (heq ▸ Finset.mem_insert_self r T)
      have hq_not_T : q ∉ T := fun hm => hq_not_rT (Finset.mem_insert_of_mem hm)
      have hrT_sub : T ⊆ siftingPrimes z₀ M := fun u hu => hrT (Finset.mem_insert_of_mem hu)
      obtain ⟨_, _, _, hr_irr, _⟩ :=
        mem_siftingPrimes_props (hrT (Finset.mem_insert_self r T))
      have hcop_qr : IsCoprime q r := by
        refine (Irreducible.coprime_iff_not_dvd hq_irr).mpr fun hqr_dvd => hqr_ne ?_
        rcases hqr_dvd with ⟨u, hu⟩
        rcases hr_irr.isUnit_or_isUnit hu with hqu | huu
        · exact False.elim (hq_irr.not_isUnit hqu)
        · have hu1 : u = 1 := (isUnit_iff_eq_one u).mp huu
          rw [hu1, mul_one] at hu
          exact hu.symm
      rw [Finset.prod_insert hr_not]
      exact hcop_qr.mul_right (ihT hrT_sub hq_not_T)
    rw [Finset.prod_insert hq_not]
    exact hcop_qS.mul_dvd hqx hSx

open Classical in
private theorem prod_sifting_injOn (z₀ : ℕ) (M : F2Poly) :
    Set.InjOn (fun S : Finset F2Poly => ∏ p ∈ S, p)
      ((siftingPrimes z₀ M).powerset : Set (Finset F2Poly)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  have hsub_of_eq : ∀ {A B : Finset F2Poly},
      A ⊆ siftingPrimes z₀ M → B ⊆ siftingPrimes z₀ M →
      ∏ p ∈ A, p = ∏ p ∈ B, p → A ⊆ B := by
    intro A B hA hB hAB q hqA
    obtain ⟨_, _, _, hq_irr, _⟩ := mem_siftingPrimes_props (hA hqA)
    have hdvdB : q ∣ ∏ p ∈ B, p := hAB ▸ Finset.dvd_prod_of_mem _ hqA
    have hprime_q : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hex : ∀ T : Finset F2Poly, T ⊆ siftingPrimes z₀ M →
        q ∣ ∏ p ∈ T, p → q ∈ T := by
      intro T
      refine Finset.induction_on T ?_ ?_
      · intro _ hd1
        exact False.elim (hprime_q.2.1 (isUnit_of_dvd_one hd1))
      · intro r T hr_not ih hrT hd
        rw [Finset.prod_insert hr_not] at hd
        rcases hprime_q.2.2 _ _ hd with hqr | hqT
        · obtain ⟨_, _, _, hr_irr, _⟩ :=
            mem_siftingPrimes_props (hrT (Finset.mem_insert_self r T))
          rcases hqr with ⟨u, hu⟩
          rcases hr_irr.isUnit_or_isUnit hu with hqu | huu
          · exact False.elim (hq_irr.not_isUnit hqu)
          · have hu1 : u = 1 := (isUnit_iff_eq_one u).mp huu
            rw [hu1, mul_one] at hu
            exact hu ▸ Finset.mem_insert_self r T
        · exact Finset.mem_insert_of_mem (ih (fun u hu => hrT (Finset.mem_insert_of_mem hu)) hqT)
    exact hex B hB hdvdB
  exact Finset.Subset.antisymm (hsub_of_eq hS₁ hS₂ heq) (hsub_of_eq hS₂ hS₁ heq.symm)

open Classical in
private theorem sifted_multiple_sum_eq_kloostermanBare {m r : ℕ} {M a d : F2Poly}
    (hM1 : 1 ≤ M.natDegree) (hr : r ≤ m) (hd_mon : d.Monic) (hd_deg : d.natDegree = r)
    (hd_cop : IsCoprime d M) :
    (∑ x ∈ (monicShell m).filter (fun x => IsCoprime x M ∧ d ∣ x),
        psi M (a * modInv x M)) =
      kloostermanSumBare (m - r) M (a * modInv d M) := by
  unfold kloostermanSumBare kloostermanSum
  simp only [mul_one]
  symm
  refine Finset.sum_bij (fun y _ => d * y) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨hy_mon, hy_deg⟩ := mem_monicShell_iff.mp hy.1
    refine ⟨mem_monicShell_iff.mpr ⟨hd_mon.mul hy_mon, ?_⟩,
      hd_cop.mul_left hy.2, dvd_mul_right d y⟩
    rw [natDegree_mul hd_mon.ne_zero hy_mon.ne_zero, hd_deg, hy_deg]
    omega
  · intro y₁ _ y₂ _ heq
    exact mul_left_cancel₀ hd_mon.ne_zero heq
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx.1
    rcases hx.2.2 with ⟨y, rfl⟩
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hx_mon.ne_zero
    have hy_mon : y.Monic := monic_of_ne_zero hy0
    have hy_deg : y.natDegree = m - r := by
      rw [natDegree_mul hd_mon.ne_zero hy0, hd_deg] at hx_deg
      omega
    have hy_cop : IsCoprime y M := (IsCoprime.mul_left_iff.mp hx.2.1).2
    exact ⟨y, Finset.mem_filter.mpr ⟨mem_monicShell_iff.mpr ⟨hy_mon, hy_deg⟩, hy_cop⟩, rfl⟩
  · intro y hy
    rw [Finset.mem_filter] at hy
    apply psi_congr
    have hmul := modInv_mul_congr hM1 hd_cop hy.2
    have halg : a * modInv d M * modInv y M + a * modInv (d * y) M =
        a * (modInv (d * y) M + modInv d M * modInv y M) := by ring
    rw [halg]
    exact dvd_mul_of_dvd_right hmul a

open Classical in
private theorem card_monicShell_multiples {m r : ℕ} {d : F2Poly}
    (hr : r ≤ m) (hd_mon : d.Monic) (hd_deg : d.natDegree = r) :
    ((monicShell m).filter (fun x => d ∣ x)).card = 2 ^ (m - r) := by
  rw [← card_monicShell (m - r)]
  symm
  refine Finset.card_bij (fun y _ => d * y) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hy_mon, hy_deg⟩ := mem_monicShell_iff.mp hy
    refine Finset.mem_filter.mpr ⟨mem_monicShell_iff.mpr ⟨hd_mon.mul hy_mon, ?_⟩,
      dvd_mul_right d y⟩
    rw [natDegree_mul hd_mon.ne_zero hy_mon.ne_zero, hd_deg, hy_deg]
    omega
  · intro y₁ _ y₂ _ heq
    exact mul_left_cancel₀ hd_mon.ne_zero heq
  · intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hx_mon, hx_deg⟩ := mem_monicShell_iff.mp hx.1
    rcases hx.2 with ⟨y, rfl⟩
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hx_mon.ne_zero
    have hy_deg : y.natDegree = m - r := by
      rw [natDegree_mul hd_mon.ne_zero hy0, hd_deg] at hx_deg
      omega
    exact ⟨y, mem_monicShell_iff.mpr ⟨monic_of_ne_zero hy0, hy_deg⟩, rfl⟩

/-- Elementary multinomial subset-product inequality: for any finite set `P`, non-negative
weights `f p ≥ 0`, and `n : ℕ`,
`n! · ∑_{S ∈ powersetCard n P} ∏_{p ∈ S} f(p) ≤ (∑_{p ∈ P} f(p))^n`. -/
theorem factorial_mul_sum_powersetCard_le {α : Type*}
    (P : Finset α) (f : α → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (n : ℕ) :
    (Nat.factorial n : ℝ) * ∑ S ∈ P.powersetCard n, (∏ p ∈ S, f p) ≤
      (∑ p ∈ P, f p) ^ n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hdouble : ((n + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (n + 1), (∏ q ∈ S, f q) =
        ∑ p ∈ P, f p * ∑ S' ∈ (P.erase p).powersetCard n, (∏ q ∈ S', f q) := by
      have hlhs : ((n + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (n + 1), (∏ q ∈ S, f q) =
          ∑ S ∈ P.powersetCard (n + 1), ∑ p ∈ S, f p * (∏ q ∈ S.erase p, f q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card = n + 1 := (Finset.mem_powersetCard.mp hS).2
        have hprod_eq : ∀ p ∈ S, f p * (∏ q ∈ S.erase p, f q) = ∏ q ∈ S, f q :=
          fun p hp => Finset.mul_prod_erase S f hp
        rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, hScard, nsmul_eq_mul]
      rw [hlhs]
      conv_rhs => arg 2; ext p; rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma] at hx ⊢
        obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hx.1
        refine ⟨hS_sub hx.2, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro q hq
          rw [Finset.mem_erase] at hq ⊢
          exact ⟨hq.1, hS_sub hq.2⟩
        · rw [Finset.card_erase_of_mem hx.2, hS_card]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_sigma] at hx₁ hx₂
        have hp_eq : x₁.2 = x₂.2 := congrArg Sigma.fst heq
        have hS_er : x₁.1.erase x₁.2 = x₂.1.erase x₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hS_eq : x₁.1 = x₂.1 := by
          rw [← Finset.insert_erase hx₁.2, ← Finset.insert_erase hx₂.2, hS_er, hp_eq]
        rcases x₁ with ⟨S₁, p₁⟩
        rcases x₂ with ⟨S₂, p₂⟩
        dsimp only at hp_eq hS_eq
        subst hS_eq hp_eq
        rfl
      · intro y hy
        rw [Finset.mem_sigma] at hy
        obtain ⟨hS'_sub, hS'_card⟩ := Finset.mem_powersetCard.mp hy.2
        have hp_not : y.1 ∉ y.2 := fun hm => (Finset.mem_erase.mp (hS'_sub hm)).1 rfl
        refine ⟨⟨insert y.1 y.2, y.1⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma]
          refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self y.1 y.2⟩
          · intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq2
            · exact hy.1
            · exact (Finset.mem_erase.mp (hS'_sub hq2)).2
          · rw [Finset.card_insert_of_notMem hp_not, hS'_card]
        · dsimp only
          rw [Finset.erase_insert hp_not]
      · intro _ _; rfl
    have hstep : ((n + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (n + 1), (∏ q ∈ S, f q) ≤
        (∑ p ∈ P, f p) * ∑ S' ∈ P.powersetCard n, (∏ q ∈ S', f q) := by
      rw [hdouble, Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf p hp)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S' hS' _ => ?_
      · exact Finset.powersetCard_mono (Finset.erase_subset p P)
      · exact Finset.prod_nonneg fun q hq => hf q ((Finset.mem_powersetCard.mp hS').1 hq)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    calc (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) *
          ∑ S ∈ P.powersetCard (n + 1), (∏ q ∈ S, f q)
        = (Nat.factorial n : ℝ) *
          (((n + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (n + 1), (∏ q ∈ S, f q)) := by ring
      _ ≤ (Nat.factorial n : ℝ) *
          ((∑ p ∈ P, f p) * ∑ S' ∈ P.powersetCard n, (∏ q ∈ S', f q)) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, f p) *
          ((Nat.factorial n : ℝ) * ∑ S' ∈ P.powersetCard n, (∏ q ∈ S', f q)) := by ring
      _ ≤ (∑ p ∈ P, f p) * (∑ p ∈ P, f p) ^ n :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

open Classical in
private theorem sum_siftingPrimes_two_pow_inv_le (z₀ : ℕ) (M : F2Poly) :
    ∑ p ∈ siftingPrimes z₀ M, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree) ≤
      ∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ)) := by
  unfold siftingPrimes
  have hdisj : (Finset.Icc 1 z₀ : Set ℕ).PairwiseDisjoint
      (fun k => (primeShell k).filter (fun p => ¬ p ∣ M)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have hd1 := (mem_primeShell_iff.mp (Finset.mem_filter.mp hp1).1).2.1
    have hd2 := (mem_primeShell_iff.mp (Finset.mem_filter.mp hp2).1).2.1
    exact hne (hd1.symm.trans hd2)
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hconst : ∀ p ∈ (primeShell k).filter (fun p => ¬ p ∣ M),
      (1 : ℝ) / (2 : ℝ) ^ p.natDegree = (1 : ℝ) / (2 : ℝ) ^ k := by
    intro p hp
    rw [(mem_primeShell_iff.mp (Finset.mem_filter.mp hp).1).2.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
  have hcard : (((primeShell k).filter (fun p => ¬ p ∣ M)).card : ℝ) ≤
      (2 : ℝ) ^ k / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos, mul_comm]
    have h1 : ((primeShell k).filter (fun p => ¬ p ∣ M)).card ≤ (primeShell k).card :=
      Finset.card_filter_le _ _
    exact_mod_cast le_trans (Nat.mul_le_mul_left k h1) (mul_card_primeShell_le hk.1)
  calc (((primeShell k).filter (fun p => ¬ p ∣ M)).card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k)
      ≤ ((2 : ℝ) ^ k / (k : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 : ℝ) / (k : ℝ) := by
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2k]

/-! ## Section 3: Pascal–Bonferroni Master Sieve Transfer (Theorem 1.2(i) & (ii)) -/

open Classical in
private theorem bonferroni_pointwise_split (m z₀ K : ℕ) (M a : F2Poly) :
    let P_set := siftingPrimes z₀ M
    let Mm' := (monicShell m).filter (fun x => IsCoprime x M)
    |roughKloostermanSum m z₀ M a -
      ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j *
        ∑ S ∈ P_set.powersetCard j,
          ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)| ≤
      ∑ S ∈ P_set.powersetCard (K + 1),
        (((monicShell m).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ) := by
  intro P_set Mm'
  let Sx : F2Poly → Finset F2Poly := fun x => P_set.filter (fun p => p ∣ x)
  have hrough_eq : roughKloostermanSum m z₀ M a =
      ∑ x ∈ Mm', (if (Sx x).card = 0 then (1 : ℝ) else 0) * psi M (a * modInv x M) := by
    unfold roughKloostermanSum
    have hfilt : (monicShell m).filter
        (fun x => IsCoprime x M ∧ ∀ p ∈ P_set, ¬ p ∣ x) =
        Mm'.filter (fun x => (Sx x).card = 0) := by
      ext x
      simp only [Mm', Sx, Finset.mem_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hsub_card : ∀ (n : ℕ) (x : F2Poly),
      ((P_set.powersetCard n).filter (fun S => (∏ p ∈ S, p) ∣ x)).card =
        Nat.choose (Sx x).card n := by
    intro n x
    have hsub_eq : (P_set.powersetCard n).filter (fun S => (∏ p ∈ S, p) ∣ x) =
        (Sx x).powersetCard n := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hSP, hSc⟩, hdvd⟩
        exact ⟨(prod_sifting_dvd_iff hSP x).mp hdvd, hSc⟩
      · rintro ⟨hSSx, hSc⟩
        have hSP : S ⊆ P_set := le_trans hSSx (Finset.filter_subset _ _)
        exact ⟨⟨hSP, hSc⟩, (prod_sifting_dvd_iff hSP x).mpr hSSx⟩
    rw [hsub_eq, Finset.card_powersetCard]
  have hmain_eq :
      (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j *
        ∑ S ∈ P_set.powersetCard j,
          ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)) =
      ∑ x ∈ Mm',
        (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose (Sx x).card j : ℝ)) *
          psi M (a * modInv x M) := by
    have hj_swap : ∀ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ j * ∑ S ∈ P_set.powersetCard j,
          ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M) =
        ∑ x ∈ Mm', (-1 : ℝ) ^ j * (Nat.choose (Sx x).card j : ℝ) * psi M (a * modInv x M) := by
      intro j _
      have h1 : (∑ S ∈ P_set.powersetCard j,
          ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)) =
          ∑ x ∈ Mm', (Nat.choose (Sx x).card j : ℝ) * psi M (a * modInv x M) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hsub_card j x]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_congr rfl hj_swap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  have herr_ge : ∑ x ∈ Mm', (Nat.choose (Sx x).card (K + 1) : ℝ) ≤
      ∑ S ∈ P_set.powersetCard (K + 1),
        (((monicShell m).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ) := by
    have h1 : ∑ x ∈ Mm', (Nat.choose (Sx x).card (K + 1) : ℝ) =
        ∑ S ∈ P_set.powersetCard (K + 1),
          ((Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ) := by
      have hch : ∀ x ∈ Mm', (Nat.choose (Sx x).card (K + 1) : ℝ) =
          ∑ S ∈ P_set.powersetCard (K + 1), if (∏ p ∈ S, p) ∣ x then (1 : ℝ) else 0 := by
        intro x _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hsub_card (K + 1) x]
      rw [Finset.sum_congr rfl hch, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    refine Finset.sum_le_sum fun S _ => ?_
    have hsub_m : Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x) ⊆
        (monicShell m).filter (fun x => (∏ p ∈ S, p) ∣ x) := by
      intro x hx
      simp only [Mm', Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    exact_mod_cast Finset.card_le_card hsub_m
  rw [hrough_eq, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ x ∈ Mm',
          ((if (Sx x).card = 0 then (1 : ℝ) else 0) * psi M (a * modInv x M) -
            (∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose (Sx x).card j : ℝ)) *
              psi M (a * modInv x M))|
      ≤ ∑ x ∈ Mm',
          |((if (Sx x).card = 0 then (1 : ℝ) else 0) -
            ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose (Sx x).card j : ℝ)) *
              psi M (a * modInv x M)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
        rw [sub_mul]
    _ = ∑ x ∈ Mm',
          |(if (Sx x).card = 0 then (1 : ℝ) else 0) -
            ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * (Nat.choose (Sx x).card j : ℝ)| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_psi, mul_one]
    _ ≤ ∑ x ∈ Mm', (Nat.choose (Sx x).card (K + 1) : ℝ) :=
        Finset.sum_le_sum fun x _ => lemma_3_1_pascal_bonferroni (Sx x).card K
    _ ≤ _ := herr_ge

open Classical in
/-- **Theorem 1.2(i) Core (`thm:bonferroni-equivalence` part (i), Equation (3.2)):
Zero-remainder coprime-sifted Pascal–Bonferroni transfer.**
For any `M ∈ ℳ_{d_M}` (`d_M ≥ 1`), `gcd(a, M) = 1`, parameters `z₀, K` with `(K + 1) z₀ ≤ m`,
and any short-shell bound `η ≥ 0` such that `|S^{(m - r)}(M; b)| ≤ η · 2^{m - r}` for all
`0 ≤ r ≤ K z₀` and `gcd(b, M) = 1`,
`|roughKloostermanSum m z₀ M a| ≤
  (K z₀ + 1) · η · 2^m + (2^m / (K + 1)!) · (∑_{k = 1}^{z₀} 1 / k)^{K + 1}`. -/
theorem thm_1_2_i_bonferroni_rough_transfer {d_M m z₀ K : ℕ} {M a : F2Poly} {η : ℝ}
    (hdM : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M)
    (hm_range : (K + 1) * z₀ ≤ m) (hη_nn : 0 ≤ η)
    (hη_bound : ∀ r ≤ K * z₀, ∀ b : F2Poly, IsCoprime b M →
      |kloostermanSumBare (m - r) M b| ≤ η * (2 : ℝ) ^ (m - r)) :
    |roughKloostermanSum m z₀ M a| ≤
      ((K * z₀ + 1 : ℕ) : ℝ) * η * (2 : ℝ) ^ m +
        ((2 : ℝ) ^ m / (Nat.factorial (K + 1) : ℝ)) *
          (∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) := by
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hdM
  let P_set := siftingPrimes z₀ M
  let Mm' := (monicShell m).filter (fun x => IsCoprime x M)
  let mainSum : ℝ :=
    ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j *
      ∑ S ∈ P_set.powersetCard j,
        ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)
  let errSum : ℝ :=
    ∑ S ∈ P_set.powersetCard (K + 1),
      (((monicShell m).filter (fun x => (∏ p ∈ S, p) ∣ x)).card : ℝ)
  have hsplit : |roughKloostermanSum m z₀ M a - mainSum| ≤ errSum :=
    bonferroni_pointwise_split m z₀ K M a
  have hmain_le : |mainSum| ≤ ((K * z₀ + 1 : ℕ) : ℝ) * η * (2 : ℝ) ^ m := by
    let shortSets := (Finset.range (K + 1)).biUnion (fun j => P_set.powersetCard j)
    have hdisj_j : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint
        (fun j => P_set.powersetCard j) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    have hmain_tri : |mainSum| ≤
        ∑ S ∈ shortSets,
          |∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)| := by
      dsimp [mainSum, shortSets]
      rw [Finset.sum_biUnion hdisj_j]
      calc |∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j *
              ∑ S ∈ P_set.powersetCard j,
                ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)|
          ≤ ∑ j ∈ Finset.range (K + 1),
              |(-1 : ℝ) ^ j * ∑ S ∈ P_set.powersetCard j,
                ∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (K + 1),
              ∑ S ∈ P_set.powersetCard j,
                |∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)| := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact Finset.abs_sum_le_sum_abs _ _
    have hdeg_le_Kz : ∀ S ∈ shortSets, (∑ p ∈ S, p.natDegree) ≤ K * z₀ := by
      intro S hS
      rcases Finset.mem_biUnion.mp hS with ⟨j, hj, hSj⟩
      rw [Finset.mem_range] at hj
      obtain ⟨hSP, hSc⟩ := Finset.mem_powersetCard.mp hSj
      calc ∑ p ∈ S, p.natDegree ≤ ∑ _p ∈ S, z₀ :=
            Finset.sum_le_sum fun p hp => (mem_siftingPrimes_props (hSP hp)).2.1
        _ = j * z₀ := by rw [Finset.sum_const, hSc, smul_eq_mul]
        _ ≤ K * z₀ := Nat.mul_le_mul_right z₀ (by omega)
    have hterm_le : ∀ S ∈ shortSets,
        |∑ x ∈ Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x), psi M (a * modInv x M)| ≤
          η * (2 : ℝ) ^ (m - ∑ p ∈ S, p.natDegree) := by
      intro S hS
      have hSP : S ⊆ P_set := by
        rcases Finset.mem_biUnion.mp hS with ⟨_, _, hSj⟩
        exact (Finset.mem_powersetCard.mp hSj).1
      obtain ⟨hd_mon, hd_deg, hd_cop⟩ := prod_sifting_subset_props hSP
      have hr_Kz : (∑ p ∈ S, p.natDegree) ≤ K * z₀ := hdeg_le_Kz S hS
      have hr_m : (∑ p ∈ S, p.natDegree) ≤ m := le_trans hr_Kz (by nlinarith)
      have hfilt_eq : Mm'.filter (fun x => (∏ p ∈ S, p) ∣ x) =
          (monicShell m).filter (fun x => IsCoprime x M ∧ (∏ p ∈ S, p) ∣ x) := by
        ext x
        simp only [Mm', Finset.mem_filter, and_assoc]
      rw [hfilt_eq, sifted_multiple_sum_eq_kloostermanBare hM1 hr_m hd_mon hd_deg hd_cop]
      exact hη_bound _ hr_Kz _ (ha.mul_left (isCoprime_modInv hM1 hd_cop))
    let degSlice : ℕ → Finset (Finset F2Poly) := fun r =>
      shortSets.filter (fun S => (∑ p ∈ S, p.natDegree) = r)
    have hpart_r : shortSets = (Finset.range (K * z₀ + 1)).biUnion degSlice := by
      ext S
      simp only [degSlice, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hS
        exact ⟨∑ p ∈ S, p.natDegree, Nat.lt_succ_of_le (hdeg_le_Kz S hS), hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    have hdisj_r : (Finset.range (K * z₀ + 1) : Set ℕ).PairwiseDisjoint degSlice := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S h1 h2
      simp only [degSlice, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard_slice : ∀ r ∈ Finset.range (K * z₀ + 1), (degSlice r).card ≤ 2 ^ r := by
      intro r _
      rw [← card_monicShell r]
      refine Finset.card_le_card_of_injOn (fun S => ∏ p ∈ S, p) ?_ ?_
      · intro S hS
        rw [Finset.mem_coe] at hS ⊢
        obtain ⟨hS_short, hr_eq⟩ := Finset.mem_filter.mp hS
        rcases Finset.mem_biUnion.mp hS_short with ⟨_, _, hSj⟩
        obtain ⟨hd_mon, hd_deg, _⟩ := prod_sifting_subset_props (Finset.mem_powersetCard.mp hSj).1
        exact mem_monicShell_iff.mpr ⟨hd_mon, hd_deg.trans hr_eq⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe] at hS₁ hS₂
        have h1 : S₁ ∈ P_set.powerset := by
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hS₁).1 with ⟨_, _, hSj⟩
          exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hSj).1
        have h2 : S₂ ∈ P_set.powerset := by
          rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hS₂).1 with ⟨_, _, hSj⟩
          exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hSj).1
        exact prod_sifting_injOn z₀ M h1 h2 heq
    calc |mainSum|
        ≤ ∑ S ∈ shortSets, η * (2 : ℝ) ^ (m - ∑ p ∈ S, p.natDegree) :=
            le_trans hmain_tri (Finset.sum_le_sum hterm_le)
      _ = ∑ r ∈ Finset.range (K * z₀ + 1),
            ∑ S ∈ degSlice r, η * (2 : ℝ) ^ (m - ∑ p ∈ S, p.natDegree) := by
            conv_lhs => rw [hpart_r]
            exact Finset.sum_biUnion hdisj_r
      _ ≤ ∑ _r ∈ Finset.range (K * z₀ + 1), η * (2 : ℝ) ^ m := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr_lt := Finset.mem_range.mp hr
            have hr_m : r ≤ m := by nlinarith
            have hconst : ∀ S ∈ degSlice r,
                η * (2 : ℝ) ^ (m - ∑ p ∈ S, p.natDegree) = η * (2 : ℝ) ^ (m - r) := by
              intro S hS; rw [(Finset.mem_filter.mp hS).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hc_r : ((degSlice r).card : ℝ) ≤ (2 : ℝ) ^ r := by
              exact_mod_cast hcard_slice r hr
            calc ((degSlice r).card : ℝ) * (η * (2 : ℝ) ^ (m - r))
                ≤ (2 : ℝ) ^ r * (η * (2 : ℝ) ^ (m - r)) :=
                  mul_le_mul_of_nonneg_right hc_r (by positivity)
              _ = η * ((2 : ℝ) ^ r * (2 : ℝ) ^ (m - r)) := by ring
              _ = η * (2 : ℝ) ^ m := by rw [← pow_add, show r + (m - r) = m by omega]
      _ = ((K * z₀ + 1 : ℕ) : ℝ) * η * (2 : ℝ) ^ m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have herr_le : errSum ≤
      ((2 : ℝ) ^ m / (Nat.factorial (K + 1) : ℝ)) *
        (∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) := by
    have herr_eq : errSum = (2 : ℝ) ^ m *
        ∑ S ∈ P_set.powersetCard (K + 1),
          (∏ p ∈ S, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree)) := by
      dsimp [errSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hSP, hSc⟩ := Finset.mem_powersetCard.mp hS
      obtain ⟨hd_mon, hd_deg, _⟩ := prod_sifting_subset_props hSP
      have hr_le : (∑ p ∈ S, p.natDegree) ≤ m := by
        calc ∑ p ∈ S, p.natDegree ≤ ∑ _p ∈ S, z₀ :=
              Finset.sum_le_sum fun p hp => (mem_siftingPrimes_props (hSP hp)).2.1
          _ = (K + 1) * z₀ := by rw [Finset.sum_const, hSc, smul_eq_mul]
          _ ≤ m := hm_range
      rw [card_monicShell_multiples hr_le hd_mon hd_deg]
      push_cast
      have hprod_inv : (∏ p ∈ S, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree)) =
          (1 : ℝ) / (2 : ℝ) ^ (∑ p ∈ S, p.natDegree) := by
        have h1 : (∏ p ∈ S, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree)) =
            (1 : ℝ) / (∏ p ∈ S, (2 : ℝ) ^ p.natDegree) := by
          simp
        rw [h1, Finset.prod_pow_eq_pow_sum]
      rw [hprod_inv]
      have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - ∑ p ∈ S, p.natDegree) *
          (2 : ℝ) ^ (∑ p ∈ S, p.natDegree) := by
        rw [← pow_add, show m - (∑ p ∈ S, p.natDegree) + (∑ p ∈ S, p.natDegree) = m by omega]
      rw [h2m]
      have hnz : (2 : ℝ) ^ (∑ p ∈ S, p.natDegree) ≠ 0 := by positivity
      field_simp [hnz]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (K + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (K + 1)
    have hmulti := factorial_mul_sum_powersetCard_le P_set
      (fun p => (1 : ℝ) / (2 : ℝ) ^ p.natDegree) (fun _ _ => by positivity) (K + 1)
    have hpow_le : (∑ p ∈ P_set, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree)) ^ (K + 1) ≤
        (∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
        (sum_siftingPrimes_two_pow_inv_le z₀ M) (K + 1)
    have hsub_prod_le : ∑ S ∈ P_set.powersetCard (K + 1),
          (∏ p ∈ S, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree)) ≤
        (∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) /
          (Nat.factorial (K + 1) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      exact le_trans hmulti hpow_le
    rw [herr_eq]
    calc (2 : ℝ) ^ m * ∑ S ∈ P_set.powersetCard (K + 1),
            (∏ p ∈ S, ((1 : ℝ) / (2 : ℝ) ^ p.natDegree))
        ≤ (2 : ℝ) ^ m *
            ((∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) /
              (Nat.factorial (K + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub_prod_le (by positivity)
      _ = _ := by ring
  calc |roughKloostermanSum m z₀ M a|
      = |mainSum + (roughKloostermanSum m z₀ M a - mainSum)| := by ring_nf
    _ ≤ |mainSum| + |roughKloostermanSum m z₀ M a - mainSum| := abs_add_le _ _
    _ ≤ ((K * z₀ + 1 : ℕ) : ℝ) * η * (2 : ℝ) ^ m +
        ((2 : ℝ) ^ m / (Nat.factorial (K + 1) : ℝ)) *
          (∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) :=
        add_le_add hmain_le (le_trans hsplit herr_le)

open Classical in
/-- **Theorem 1.2(i) Combined Prime-Shell Transfer (`thm:bonferroni-equivalence` part (i)):**
Combining `thm_1_2_i_bonferroni_rough_transfer` with any Buchstab composite bound
`|primeKloostermanSum m M a - roughKloostermanSum m z₀ M a| ≤ E_comp` bounds `|S_prime(M; a)|`
directly by `(K z₀ + 1) η 2^m + (2^m / (K + 1)!) (∑_{k = 1}^{z₀} 1 / k)^{K + 1} + E_comp`. -/
theorem thm_1_2_i_bonferroni_prime_shell_transfer {d_M m z₀ K : ℕ} {M a : F2Poly}
    {η E_comp : ℝ}
    (hdM : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M)
    (hm_range : (K + 1) * z₀ ≤ m) (hη_nn : 0 ≤ η)
    (hη_bound : ∀ r ≤ K * z₀, ∀ b : F2Poly, IsCoprime b M →
      |kloostermanSumBare (m - r) M b| ≤ η * (2 : ℝ) ^ (m - r))
    (hbuchstab : |primeKloostermanSum m M a - roughKloostermanSum m z₀ M a| ≤ E_comp) :
    |primeKloostermanSum m M a| ≤
      ((K * z₀ + 1 : ℕ) : ℝ) * η * (2 : ℝ) ^ m +
        ((2 : ℝ) ^ m / (Nat.factorial (K + 1) : ℝ)) *
          (∑ k ∈ Finset.Icc 1 z₀, ((1 : ℝ) / (k : ℝ))) ^ (K + 1) +
        E_comp := by
  have hrough := thm_1_2_i_bonferroni_rough_transfer hdM hM ha hm_range hη_nn hη_bound
  calc |primeKloostermanSum m M a|
      = |roughKloostermanSum m z₀ M a +
          (primeKloostermanSum m M a - roughKloostermanSum m z₀ M a)| := by ring_nf
    _ ≤ |roughKloostermanSum m z₀ M a| +
          |primeKloostermanSum m M a - roughKloostermanSum m z₀ M a| := abs_add_le _ _
    _ ≤ _ := add_le_add hrough hbuchstab

/-! ## Section 4: Converse Smooth-by-Large-Prime Stratum Reduction (Theorem 1.2(ii)) -/

open Classical in
/-- Degree-`r` `z₁`-smooth monic cofactors coprime to `M`. -/
noncomputable def smoothCofactors (r z₁ : ℕ) (M : F2Poly) : Finset F2Poly :=
  (monicShell r).filter (fun d =>
    IsCoprime d M ∧ ∀ k ∈ Finset.Icc (z₁ + 1) r, ∀ p ∈ primeShell k, ¬ p ∣ d)

open Classical in
/-- The `𝒜₃` stratum of Theorem 1.2(ii): products `x = d P ∈ ℳ_m'` of a `z₁`-smooth cofactor
`d ∈ ℳ_r'` (`0 ≤ r < ⌈m / 2⌉`) and a unique large irreducible `P ∈ 𝒫_{m - r}'` (`deg P > m / 2`). -/
noncomputable def smoothLargePrimeStratum (m z₁ : ℕ) (M : F2Poly) : Finset F2Poly :=
  (Finset.range ((m + 1) / 2)).biUnion (fun r =>
    (smoothCofactors r z₁ M ×ˢ ((primeShell (m - r)).filter (fun P => ¬ P ∣ M))).image
      (fun dP => dP.1 * dP.2))

open Classical in
/-- **Theorem 1.2(ii) Core (`thm:bonferroni-equivalence` part (ii)): Unique-factorization
bijection and prime-shell bound on the smooth-by-large-prime stratum `𝒜₃`.** -/
theorem thm_1_2_ii_converse_large_prime_stratum_bound {d_M m z₁ : ℕ} {M a : F2Poly} {ϑ : ℝ}
    (hdM : 1 ≤ d_M) (hM : M ∈ monicShell d_M) (ha : IsCoprime a M)
    (hm : 2 ≤ m) (hz₁ : z₁ ≤ m / 2) (hϑ_nn : 0 ≤ ϑ)
    (hϑ_bound : ∀ r < (m + 1) / 2, ∀ b : F2Poly, IsCoprime b M →
      |primeKloostermanSum (m - r) M b| ≤ ϑ * ((2 : ℝ) ^ (m - r) / ((m - r : ℕ) : ℝ))) :
    |∑ x ∈ smoothLargePrimeStratum m z₁ M, psi M (a * modInv x M)| ≤
      (2 * (2 : ℝ) ^ m / (m : ℝ)) * ϑ *
        ∑ r ∈ Finset.range ((m + 1) / 2),
          ((smoothCofactors r z₁ M).card : ℝ) / (2 : ℝ) ^ r := by
  have _ := hz₁
  have hM_deg : M.natDegree = d_M := (mem_monicShell_iff.mp hM).2
  have hM1 : 1 ≤ M.natDegree := hM_deg ▸ hdM
  let Pk' : ℕ → Finset F2Poly := fun d => (primeShell d).filter (fun P => ¬ P ∣ M)
  let slice : ℕ → Finset F2Poly := fun r =>
    (smoothCofactors r z₁ M ×ˢ Pk' (m - r)).image (fun dP => dP.1 * dP.2)
  have hunique : ∀ {r₁ r₂ : ℕ} {d₁ P₁ d₂ P₂ : F2Poly},
      r₁ < (m + 1) / 2 → r₂ < (m + 1) / 2 →
      d₁ ∈ smoothCofactors r₁ z₁ M → P₁ ∈ Pk' (m - r₁) →
      d₂ ∈ smoothCofactors r₂ z₁ M → P₂ ∈ Pk' (m - r₂) →
      d₁ * P₁ = d₂ * P₂ → r₁ = r₂ ∧ d₁ = d₂ ∧ P₁ = P₂ := by
    intro r₁ r₂ d₁ P₁ d₂ P₂ hr₁ _ hd₁ hP₁ hd₂ hP₂ heq
    simp only [smoothCofactors, Finset.mem_filter] at hd₁ hd₂
    obtain ⟨_, _⟩ := mem_monicShell_iff.mp hd₁.1
    obtain ⟨hd₂_mon, hd₂_deg⟩ := mem_monicShell_iff.mp hd₂.1
    obtain ⟨_, hP₁_deg, hP₁_irr⟩ := mem_primeShell_iff.mp (Finset.mem_filter.mp hP₁).1
    obtain ⟨hP₂_mon, hP₂_deg, hP₂_irr⟩ := mem_primeShell_iff.mp (Finset.mem_filter.mp hP₂).1
    have hP₁_prime : Prime P₁ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP₁_irr
    have hdvd : P₁ ∣ d₂ * P₂ := ⟨d₁, by rw [← heq]; ring⟩
    have hnot_d₂ : ¬ P₁ ∣ d₂ := by
      intro hdiv
      have hle_deg : P₁.natDegree ≤ d₂.natDegree :=
        Polynomial.natDegree_le_of_dvd hdiv hd₂_mon.ne_zero
      rw [hP₁_deg, hd₂_deg] at hle_deg
      omega
    rcases hP₁_prime.2.2 d₂ P₂ hdvd with hdiv_d₂ | hdiv_P₂
    · exact False.elim (hnot_d₂ hdiv_d₂)
    · rcases hdiv_P₂ with ⟨u, hu⟩
      rcases hP₂_irr.isUnit_or_isUnit hu with hP1u | huu
      · exact False.elim (hP₁_irr.not_isUnit hP1u)
      · have hu1 : u = 1 := (isUnit_iff_eq_one u).mp huu
        rw [hu1, mul_one] at hu
        have hP_eq : P₁ = P₂ := hu.symm
        have hr_eq : r₁ = r₂ := by
          have hdeg_eq : m - r₁ = m - r₂ := by rw [← hP₁_deg, hP_eq, hP₂_deg]
          omega
        have hd_eq : d₁ = d₂ := by
          rw [hP_eq] at heq
          exact mul_right_cancel₀ hP₂_mon.ne_zero heq
        exact ⟨hr_eq, hd_eq, hP_eq⟩
  have hdisj : (Finset.range ((m + 1) / 2) : Set ℕ).PairwiseDisjoint slice := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨⟨d₁, P₁⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨⟨d₂, P₂⟩, h2, heq⟩
    rw [Finset.mem_product] at h1 h2
    exact hne (hunique hr₁ hr₂ h1.1 h1.2 h2.1 h2.2 heq.symm).1
  unfold smoothLargePrimeStratum
  change |∑ x ∈ (Finset.range ((m + 1) / 2)).biUnion slice, psi M (a * modInv x M)| ≤ _
  rw [Finset.sum_biUnion hdisj]
  have hslice_eq : ∀ r ∈ Finset.range ((m + 1) / 2),
      ∑ x ∈ slice r, psi M (a * modInv x M) =
        ∑ d ∈ smoothCofactors r z₁ M, primeKloostermanSum (m - r) M (a * modInv d M) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hinj : Set.InjOn (fun dP : F2Poly × F2Poly => dP.1 * dP.2)
        (((smoothCofactors r z₁ M ×ˢ Pk' (m - r) : Finset (F2Poly × F2Poly)) :
          Set (F2Poly × F2Poly))) := by
      intro ⟨d₁, P₁⟩ h1 ⟨d₂, P₂⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product] at h1 h2
      obtain ⟨_, hd_eq, hP_eq⟩ := hunique hr hr h1.1 h1.2 h2.1 h2.2 heq
      exact Prod.ext hd_eq hP_eq
    dsimp [slice]
    rw [Finset.sum_image hinj, Finset.sum_product]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_cop : IsCoprime d M := by
      simp only [smoothCofactors, Finset.mem_filter] at hd
      exact hd.2.1
    unfold primeKloostermanSum
    refine Finset.sum_congr rfl fun P hP => ?_
    have hP_filt := Finset.mem_filter.mp hP
    have hP_cop : IsCoprime P M :=
      (Irreducible.coprime_iff_not_dvd (mem_primeShell_iff.mp hP_filt.1).2.2).mpr hP_filt.2
    apply psi_congr
    have hmul := modInv_mul_congr hM1 hd_cop hP_cop
    have halg : a * modInv (d * P) M + a * modInv d M * modInv P M =
        a * (modInv (d * P) M + modInv d M * modInv P M) := by ring
    rw [halg]
    exact dvd_mul_of_dvd_right hmul a
  rw [Finset.sum_congr rfl hslice_eq]
  calc |∑ r ∈ Finset.range ((m + 1) / 2),
          ∑ d ∈ smoothCofactors r z₁ M, primeKloostermanSum (m - r) M (a * modInv d M)|
      ≤ ∑ r ∈ Finset.range ((m + 1) / 2),
          ∑ d ∈ smoothCofactors r z₁ M, |primeKloostermanSum (m - r) M (a * modInv d M)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun r _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range ((m + 1) / 2),
          ((smoothCofactors r z₁ M).card : ℝ) *
            (ϑ * ((2 : ℝ) ^ (m - r) / ((m : ℝ) / 2))) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [Finset.mem_range] at hr
          have hm_sub : (m : ℝ) / 2 ≤ ((m - r : ℕ) : ℝ) := by
            have : m ≤ 2 * (m - r) := by omega
            have hc : (m : ℝ) ≤ 2 * ((m - r : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hd_bound : ∀ d ∈ smoothCofactors r z₁ M,
              |primeKloostermanSum (m - r) M (a * modInv d M)| ≤
                ϑ * ((2 : ℝ) ^ (m - r) / ((m : ℝ) / 2)) := by
            intro d hd
            have hd_cop : IsCoprime d M := by
              simp only [smoothCofactors, Finset.mem_filter] at hd
              exact hd.2.1
            calc |primeKloostermanSum (m - r) M (a * modInv d M)|
                ≤ ϑ * ((2 : ℝ) ^ (m - r) / ((m - r : ℕ) : ℝ)) :=
                  hϑ_bound r hr _ (ha.mul_left (isCoprime_modInv hM1 hd_cop))
              _ ≤ ϑ * ((2 : ℝ) ^ (m - r) / ((m : ℝ) / 2)) := by
                  refine mul_le_mul_of_nonneg_left ?_ hϑ_nn
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm_sub
          calc ∑ d ∈ smoothCofactors r z₁ M, |primeKloostermanSum (m - r) M (a * modInv d M)|
              ≤ ∑ _d ∈ smoothCofactors r z₁ M, ϑ * ((2 : ℝ) ^ (m - r) / ((m : ℝ) / 2)) :=
                  Finset.sum_le_sum hd_bound
            _ = ((smoothCofactors r z₁ M).card : ℝ) *
                  (ϑ * ((2 : ℝ) ^ (m - r) / ((m : ℝ) / 2))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (2 : ℝ) ^ m / (m : ℝ)) * ϑ *
          ∑ r ∈ Finset.range ((m + 1) / 2),
            ((smoothCofactors r z₁ M).card : ℝ) / (2 : ℝ) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [Finset.mem_range] at hr
          have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r := by
            rw [← pow_add, show m - r + r = m by omega]
          rw [h2m]
          have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
          have hm0 : (m : ℝ) ≠ 0 := by positivity
          field_simp [h2r, hm0]

end F2PrimeShellKloosterman
