module

public import F2ShortKloosterman.Preliminaries
public import F2ShortKloosterman.ReciprocalEnergies
public import F2ShortKloosterman.DualFieldAndAffine
public import F2ShortKloosterman.HankelContinuedFraction
public import F2ShortKloosterman.GaloisMoore
public import F2ShortKloosterman.SelbergSieve
public import F2ShortKloosterman.BilinearAmplification
public import F2ShortKloosterman.MainTheorems

/-!
# Short Incomplete Kloosterman Sums over `𝔽₂[T]` and Characteristic-2 Structural Identities

Root module exporting the complete, `sorry`-free, custom-`axiom`-free Lean 4 + Mathlib4
formalization of `paper_f2_short_kloosterman_sums.tex`:

* `F2ShortKloosterman.Preliminaries`: `𝔽₂[T]` shells, Möbius function `polyMu`, residue at infinity
  `resInf`, additive character `ψ_M`, Equation (2.1) character orthogonality, canonical modular
  inverse `modInv`, Kloosterman sum definitions, and **Lemma 2.1(i)–(ii)**.
* `F2ShortKloosterman.ReciprocalEnergies`: **Lemma 3.1** (four-point reciprocal energy bound
  `E_{+,4}^{mod M}(Y''̄) ≤ (6 + m_Y^4) |Y|^2`) and **Lemma 3.2** (characteristic-2 even-pairing
  bound for `2 s₀`-fold prime reciprocal sums).
* `F2ShortKloosterman.DualFieldAndAffine`: **Proposition 1.7(i)–(ii)** (parity obstruction,
  minimal twin-irreducible shift `T^2 + T`, and universal fixed-point-free dual-field derangement)
  and **Theorem 1.2(ii)** (quotient-bucket coset decomposition and strict injectivity).
* `F2ShortKloosterman.HankelContinuedFraction`: **Theorem 1.5(i)–(iii)** (`𝔽₂`-Hankel principal
  minors, Cramer residue formula, Euclidean continued fraction final partial quotient `deg a_s = 1`,
  and critical-shell minor-counting identity Equation (1.6)).
* `F2ShortKloosterman.GaloisMoore`: **Theorem 1.6(i)–(ii)** (`𝔽_{2^m}` Moore discriminant `D_m(α)`
  and prime-shell trace formula) together with exact prime-counting inequalities on `𝒫_k`.
* `F2ShortKloosterman.SelbergSieve`: **Lemma 2.2** (self-contained zero-remainder Selberg sieve on
  shifted degree-`m` boxes in `𝔽₂[T]`).
* `F2ShortKloosterman.BilinearAmplification`: **Lemma 4.1** (single-box three-term Hölder bound),
  multi-box decomposition, and **Theorem 1.4** (prime-bilinear Type-II power saving up to
  `O(m^{-1/4} 2^{(29/30) m})`).
* `F2ShortKloosterman.MainTheorems`: **Theorem 1.1**, **Theorem 1.2(i)** (and combined
  **Theorem 1.2**), and **Corollary 1.3**.
-/
