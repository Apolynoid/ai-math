module

public import ShiftedCutoffFord.ThreeTermReconstitution

/-!
# Unitary Prime-Divisor Annihilation, Macroscopic `-1` Window, and Boolean Hypercube Collapse

This module formalizes **Lemma 2.1** and **Theorem 1.2(i)–(ii)** of
`paper_shifted_cutoff_sub_logarithmic_ford.tex`:

* **Lemma 2.1** (`lemma_2_1_unitary_prime_divisor_annihilation`, `07O` Eq. `(7.31)`): for any prime
  `p` and `m ≥ 1` with `¬ p ∣ m`,
  `h_X(p m) = ∑_{v ∣ m, X / p < v ≤ X} μ(v)`.
* **Theorem 1.2(i)** (`thm_1_2_i_macro_interval_minus_one`, `07V` Theorem 7.22(1)): on the
  macroscopic window `X / w < m ≤ X` (`P^-(m) ≥ w ≥ 2`) and `X / w < p' ≤ X` (`p'` prime,
  `¬ p' ∣ m`), one has `p' m > X` and `h_X(p' m) = -1` identically, together with `h_X(p) = 1` for
  every prime `p > X ≥ 1`.
* **Theorem 1.2(ii)** (`thm_1_2_ii_boolean_hypercube_collapse`, `07ZO` Eq. `(7.106)`): whenever
  coprime `r_small, r_big ≥ 1` satisfy `X < r_big` and every proper divisor `d_b < r_big` of
  `r_big` obeys `r_small * d_b ≤ X`, the tail log-Möbius function collapses identically to
  `B_{> X}(r_small * r_big) = μ(r_big) Λ(r_small)`.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace ShiftedCutoffFord

/-! ## Section 3.1: Lemma 2.1 — Exact Unitary Prime-Divisor Interval Annihilation -/

private lemma moebius_mul_prime_of_not_dvd {p v : ℕ} (hp : p.Prime) (hnot : ¬ p ∣ v) :
    (μ (p * v) : ℝ) = -(μ v : ℝ) := by
  have hcop : p.Coprime v := hp.coprime_iff_not_dvd.mpr hnot
  have hmult : μ (p * v) = μ p * μ v :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hcop
  rw [hmult, ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

private lemma coprime_divisors_mul_bijection {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun q => q.1 * q.2) ∧
      Set.InjOn (fun q : ℕ × ℕ => q.1 * q.2) ↑(a.divisors ×ˢ b.divisors) := by
  refine ⟨?_, ?_⟩
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
      exact ⟨(d₁, d₂), ⟨⟨hd₁, ha.ne'⟩, ⟨hd₂, hb.ne'⟩⟩, rfl⟩
    · rintro ⟨⟨d₁, d₂⟩, ⟨⟨hd₁, _⟩, ⟨hd₂, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul hd₁ hd₂, (Nat.mul_pos ha hb).ne'⟩
  · rintro ⟨d₁, d₂⟩ h₁ ⟨e₁, e₂⟩ h₂ (heq : d₁ * d₂ = e₁ * e₂)
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
    have hcop1 : d₁.Coprime e₂ :=
      (hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1
    have hd1_e1 : d₁ ∣ e₁ := hcop1.dvd_of_dvd_mul_right ⟨d₂, heq.symm⟩
    have hcop2 : e₁.Coprime d₂ :=
      (hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1
    have he1_d1 : e₁ ∣ d₁ := hcop2.dvd_of_dvd_mul_right ⟨e₂, heq⟩
    have h1_eq : d₁ = e₁ := Nat.dvd_antisymm hd1_e1 he1_d1
    subst h1_eq
    have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos h₁.1.1 ha
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd1_pos heq)

/-- **Lemma 2.1** (`07O` Eq. `(7.31)`): Unitary prime-divisor interval annihilation — for every
cutoff `X`, prime `p`, and integer `m ≥ 1` with `¬ p ∣ m`, pairing divisors `v ∣ m` (`v ≤ X / p`)
with `p v ∣ p m` (`p v ≤ X`) cancels all `v ≤ X / p` identically:
`h_X(p m) = ∑_{v ∣ m, X / p < v ≤ X} μ(v)`. -/
theorem lemma_2_1_unitary_prime_divisor_annihilation (X : ℕ) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hnot : ¬ p ∣ m) :
    shiftedDefect X (p * m) =
      ∑ v ∈ m.divisors with (X / p < v ∧ v ≤ X), (μ v : ℝ) := by
  by_cases hX0 : X = 0
  · subst hX0
    have hpm_gt1 : 1 < p * m := by
      calc
        1 < 2 := by decide
        _ = 2 * 1 := by ring
        _ ≤ p * m := Nat.mul_le_mul hp.two_le hm
    unfold shiftedDefect
    rw [sub_apply, mul_zeta_real_apply (truncMoebius 0) (by omega)]
    have hone : (1 : ArithmeticFunction ℝ) (p * m) = 0 := by
      simp [Nat.ne_of_gt hpm_gt1]
    rw [hone, sub_zero]
    have hlhs0 : ∑ x ∈ (p * m).divisors, truncMoebius 0 x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_pos : 0 < x := Nat.pos_of_mem_divisors hx
      have hx_not : ¬ x ≤ 0 := by omega
      simp [truncMoebius_apply, hx_not]
    have hrhs0 : (∑ v ∈ m.divisors with (0 / p < v ∧ v ≤ 0), (μ v : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.mem_filter, Nat.zero_div] at hv
      omega
    rw [hlhs0, hrhs0]
  · have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
    by_cases hle : p * m ≤ X
    · rw [shiftedDefect_apply_eq_zero_of_le X hle]
      symm
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [Finset.mem_filter] at hv
      rcases hv with ⟨hvd, hgt, _⟩
      have hv_le_m : v ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hvd)
      have hpv_le : p * v ≤ X := le_trans (Nat.mul_le_mul_left p hv_le_m) hle
      have hv_le_div : v ≤ X / p :=
        (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      omega
    · have hgt : X < p * m := lt_of_not_ge hle
      rw [shiftedDefect_apply_of_gt hX1 hgt]
      have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnot
      have hdiv_eq :
          (p * m).divisors =
            m.divisors ∪ m.divisors.image (fun v => p * v) := by
        rw [(coprime_divisors_mul_bijection hp.pos (by omega) hcop).1, hp.divisors]
        ext d
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_union]
        constructor
        · rintro ⟨⟨a, b⟩, hab, rfl⟩
          dsimp only at hab ⊢
          rcases hab with ⟨ha | ha, hb⟩
          · subst ha; left; simpa only [one_mul] using hb
          · subst ha; right; exact ⟨b, hb, rfl⟩
        · rintro (hd | ⟨v, hv, rfl⟩)
          · exact ⟨(1, d), ⟨Or.inl rfl, hd⟩, one_mul d⟩
          · exact ⟨(p, v), ⟨Or.inr rfl, hv⟩, rfl⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (fun v => p * v)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rw [Finset.mem_image] at hd2
        rcases hd2 with ⟨v, _, rfl⟩
        exact hnot (dvd_trans (dvd_mul_right p v) (Nat.dvd_of_mem_divisors hd1))
      rw [hdiv_eq, Finset.filter_union,
        Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have himg :
          (∑ d ∈ (m.divisors.image (fun v => p * v)).filter (· ≤ X), (μ d : ℝ)) =
            -(∑ v ∈ m.divisors with v ≤ X / p, (μ v : ℝ)) := by
        rw [Finset.filter_image]
        have hinj : Set.InjOn (fun v => p * v)
            ↑(m.divisors.filter (fun v => p * v ≤ X)) := by
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left hp.pos hab
        rw [Finset.sum_image hinj, ← Finset.sum_neg_distrib]
        have hfilt :
            m.divisors.filter (fun v => p * v ≤ X) =
              m.divisors.filter (fun v => v ≤ X / p) := by
          ext v
          simp only [Finset.mem_filter, mul_comm p v, Nat.le_div_iff_mul_le hp.pos]
        rw [hfilt]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.mem_filter] at hv
        have hnot_v : ¬ p ∣ v := fun hpv =>
          hnot (dvd_trans hpv (Nat.dvd_of_mem_divisors hv.1))
        exact moebius_mul_prime_of_not_dvd hp hnot_v
      rw [himg]
      have hpart :
          m.divisors.filter (· ≤ X) =
            m.divisors.filter (· ≤ X / p) ∪
              m.divisors.filter (fun v => X / p < v ∧ v ≤ X) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union]
        have hdiv_le : X / p ≤ X := Nat.div_le_self X p
        constructor
        · rintro ⟨hvm, hvX⟩
          by_cases hvp : v ≤ X / p
          · exact Or.inl ⟨hvm, hvp⟩
          · exact Or.inr ⟨hvm, lt_of_not_ge hvp, hvX⟩
        · rintro (⟨hvm, hvp⟩ | ⟨hvm, _, hvX⟩)
          · exact ⟨hvm, le_trans hvp hdiv_le⟩
          · exact ⟨hvm, hvX⟩
      have hpart_disj :
          Disjoint (m.divisors.filter (· ≤ X / p))
            (m.divisors.filter (fun v => X / p < v ∧ v ≤ X)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_filter] at hv1 hv2
        omega
      rw [hpart, Finset.sum_union hpart_disj]
      ring

/-! ## Section 3.2: Theorem 1.2(i) — Super-Cutoff Primes and Macroscopic `-1` Window -/

/-- For every cutoff `X ≥ 1` and prime `p > X`, `h_X(p) = 1`, and whenever `m` has no divisor in
`(X / p, X]`, `h_X(p m) = 0`. -/
theorem super_cutoff_prime_and_empty_window_annihilation {X p : ℕ} (hp : p.Prime) :
    (1 ≤ X → X < p → shiftedDefect X p = 1) ∧
    (∀ m : ℕ, 1 ≤ m → ¬ p ∣ m →
      (∀ v ∈ m.divisors, ¬ (X / p < v ∧ v ≤ X)) → shiftedDefect X (p * m) = 0) := by
  refine ⟨?_, ?_⟩
  · intro hX hgt
    have hmul1 : p = p * 1 := (Nat.mul_one p).symm
    rw [hmul1, lemma_2_1_unitary_prime_divisor_annihilation X hp le_rfl hp.not_dvd_one]
    have hdiv0 : X / p = 0 := Nat.div_eq_of_lt hgt
    have hfilt : (Nat.divisors 1).filter (fun v => X / p < v ∧ v ≤ X) = {1} := by
      ext v
      simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton, hdiv0]
      omega
    rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
    norm_num
  · intro m hm hnot hempty
    rw [lemma_2_1_unitary_prime_divisor_annihilation X hp hm hnot]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.mem_filter] at hv
    exact False.elim (hempty v hv.1 hv.2)

/-- **Theorem 1.2(i)** (`07V` Theorem 7.22(1)): Macroscopic window `-1` identity — for every
`2 ≤ w ≤ X`, every `m ∈ (X / w, X]` whose non-unit divisors are all `≥ w` (`P^-(m) ≥ w`), and
every prime `p' ∈ (X / w, X]` with `¬ p' ∣ m`, one has `X < p' * m` and `h_X(p' * m) = -1`
identically (explaining why `h_X` carries secondary exponent `(log log N₀)^{-1/2}` rather than
Ford's narrow-interval `(log log N₀)^{-3/2}`). -/
theorem thm_1_2_i_macro_interval_minus_one {X w m p' : ℕ}
    (hw : 2 ≤ w) (hwX : w ≤ X)
    (hm_lo : X / w < m) (hm_hi : m ≤ X)
    (hrough : ∀ d ∈ m.divisors, d = 1 ∨ w ≤ d)
    (hp' : p'.Prime) (hp'_lo : X / w < p') (hp'_hi : p' ≤ X) (hnot : ¬ p' ∣ m) :
    X < p' * m ∧ shiftedDefect X (p' * m) = -1 := by
  have hm_gt1 : 1 < m := by
    have hdiv_ge1 : 1 ≤ X / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hwX)
    omega
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hwm : w ≤ m := by
    rcases hrough m hm_mem with h1 | hge
    · omega
    · exact hge
  have hX_lt_p'w : X < p' * w := by
    have h1 : X / w + 1 ≤ p' := hp'_lo
    have hdivmod : w * (X / w) + X % w = X := Nat.div_add_mod X w
    have hmod_lt : X % w < w := Nat.mod_lt X (by omega)
    calc
      X = w * (X / w) + X % w := hdivmod.symm
      _ < w * (X / w) + w := Nat.add_lt_add_left hmod_lt _
      _ = (X / w + 1) * w := by ring
      _ ≤ p' * w := Nat.mul_le_mul_right w h1
  have hX_lt_pm : X < p' * m := lt_of_lt_of_le hX_lt_p'w (Nat.mul_le_mul_left p' hwm)
  refine ⟨hX_lt_pm, ?_⟩
  rw [lemma_2_1_unitary_prime_divisor_annihilation X hp' (by omega) hnot]
  have hfilt :
      m.divisors.filter (fun v => X / p' < v ∧ v ≤ X) = m.divisors.erase 1 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hvm, hv_lo, _⟩
      refine ⟨?_, hvm⟩
      intro hv1
      subst hv1
      have h1_le : 1 ≤ X / p' := (Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa using hp'_hi)
      omega
    · rintro ⟨hv1, hvm⟩
      refine ⟨hvm, ?_, ?_⟩
      · have hwv : w ≤ v := (hrough v hvm).resolve_left hv1
        have hdiv_lt : X / p' < w :=
          (Nat.div_lt_iff_lt_mul hp'.pos).mpr (by rwa [mul_comm])
        exact lt_of_lt_of_le hdiv_lt hwv
      · exact le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hvm)) hm_hi
  rw [hfilt]
  have h1_mem : (1 : ℕ) ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hsum_zero : ∑ v ∈ m.divisors, (μ v : ℝ) = 0 := by
    have hmz : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) m = 0 := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta]
      simp [Nat.ne_of_gt hm_gt1]
    rwa [mul_zeta_real_apply (μ : ArithmeticFunction ℝ) (by omega)] at hmz
  have herase := Finset.add_sum_erase m.divisors (fun v => (μ v : ℝ)) h1_mem
  rw [hsum_zero, ArithmeticFunction.moebius_apply_one] at herase
  push_cast at herase
  linarith

/-! ## Section 3.3: Theorem 1.2(ii) — Prefix-Suffix Boolean Hypercube Collapse (`07ZO`) -/

/-- **Theorem 1.2(ii)** (`07ZO` Eq. `(7.106)`): Prefix-suffix Boolean hypercube collapse — whenever
coprime integers `r_small ≥ 1` and `r_big > X` satisfy `r_small * d_b ≤ X` for every proper
divisor `d_b < r_big` of `r_big`, the tail log-Möbius function `B_{> X} = μ_{> X} * log` collapses
identically to `B_{> X}(r_small * r_big) = μ(r_big) · Λ(r_small)`. -/
theorem thm_1_2_ii_boolean_hypercube_collapse (X : ℕ) {r_small r_big : ℕ}
    (hs : 1 ≤ r_small) (hb : X < r_big) (hcop : r_small.Coprime r_big)
    (hprop : ∀ d_b ∈ r_big.properDivisors, r_small * d_b ≤ X) :
    (tailMoebius X * ArithmeticFunction.log) (r_small * r_big) =
      (μ r_big : ℝ) * Λ r_small := by
  have hb_pos : 0 < r_big := by omega
  rcases coprime_divisors_mul_bijection (by omega) hb_pos hcop with ⟨hdiv_mul, hinj_mul⟩
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun u c => tailMoebius X u * ArithmeticFunction.log c),
    Nat.sum_divisorsAntidiagonal
      (fun u c => (μ : ArithmeticFunction ℝ) u * ArithmeticFunction.log c),
    hdiv_mul, Finset.sum_image hinj_mul, Finset.sum_product]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d_s hds => ?_
  have hrb_mem : r_big ∈ r_big.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ hrb_mem]
  have herase_zero :
      ∑ d_b ∈ r_big.divisors.erase r_big,
        tailMoebius X (d_s * d_b) * ArithmeticFunction.log (r_small * r_big / (d_s * d_b)) = 0 := by
    refine Finset.sum_eq_zero fun d_b hdb => ?_
    rw [Finset.mem_erase] at hdb
    rcases hdb with ⟨hne, hdb_div⟩
    have hdb_le : d_b ≤ r_big := Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_divisors hdb_div)
    have hdb_lt : d_b < r_big := lt_of_le_of_ne hdb_le hne
    have hdb_prop : d_b ∈ r_big.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hdb_div, hdb_lt⟩
    have hds_le : d_s ≤ r_small := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hds)
    have hprod_le : d_s * d_b ≤ X :=
      le_trans (Nat.mul_le_mul_right d_b hds_le) (hprop d_b hdb_prop)
    have hnot_gt : ¬ X < d_s * d_b := not_lt.mpr hprod_le
    simp [tailMoebius_apply, hnot_gt]
  rw [herase_zero, add_zero]
  have hds_pos : 1 ≤ d_s := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.pos_of_mem_divisors hds))
  have hgt : X < d_s * r_big :=
    lt_of_lt_of_le hb (by simpa using Nat.mul_le_mul_right r_big hds_pos)
  rw [tailMoebius_apply, ite_eq_left hgt]
  have hcop_sub : d_s.Coprime r_big :=
    hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hds)
  have hmult : μ (d_s * r_big) = μ d_s * μ r_big :=
    ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hcop_sub
  have hdiv : r_small * r_big / (d_s * r_big) = r_small / d_s :=
    Nat.mul_div_mul_right r_small d_s hb_pos
  rw [hmult, hdiv, ArithmeticFunction.intCoe_apply]
  push_cast
  ring

end ShiftedCutoffFord
