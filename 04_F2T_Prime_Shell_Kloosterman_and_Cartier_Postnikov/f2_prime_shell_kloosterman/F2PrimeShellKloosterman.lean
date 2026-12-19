module

public import F2PrimeShellKloosterman.WraparoundSemiprime
public import F2PrimeShellKloosterman.BonferroniEquivalence
public import F2PrimeShellKloosterman.CartierPostnikov
public import F2PrimeShellKloosterman.AsymmetricAndDispersion
public import F2PrimeShellKloosterman.DualAvatars

/-!
# Prime-Denominator Short Kloosterman Sums over `𝔽₂[T]` at the Half-Degree Critical Barrier

Root module exporting the complete, `sorry`-free, custom-`axiom`-free Lean 4 + Mathlib4
formalization of `paper_f2_prime_shell_kloosterman.tex`:

* `F2PrimeShellKloosterman.WraparoundSemiprime`: **Theorem 1.1(i)–(iii)**
  (`thm:wraparound-semiprime`) — characteristic-2 odd-support elimination (`t ∈ {2, 4}`),
  six-fold wraparound prime reciprocal energy bound (`3k ≤ d_M < 5k`), generalized three-term
  Hölder bound, balanced prime Type-II bilinear power saving (`C₁ = 32`), and balanced semiprime
  cancellation (`C₂ = 512`).
* `F2PrimeShellKloosterman.BonferroniEquivalence`: **Theorem 1.2(i)–(ii)**
  (`thm:bonferroni-equivalence`) and **Lemma 3.1** (`lem:smooth-card`) — unique prime-support
  decomposition, Pascal–Bonferroni identity on `ℳ_m'`, rough-part collapse (`s ≥ 2` eliminated for
  `z₁ = ⌊m / 3⌋`), factorial subset-product inequality on smooth cofactors, forward transfer bound
  `|S_prime(M; a)| ≤ (r_* + 1) η_M(m) 2^m + O((log₂ m / m^2) 2^m)`, and converse transfer bound.
* `F2PrimeShellKloosterman.CartierPostnikov`: **Theorem 1.3(i)–(ii)** (`thm:cartier-postnikov`)
  — pure-polynomial Cartier residue adjointness, quartic Cartier–Leibniz formal-derivative kernel
  congruence `C^2 h^4 + C Q₀' h ≡ R_h^2 (mod Q₀)`, radical cardinality bounds for prime and
  prime-power bases, Postnikov quartic truncation, and Weyl differencing power-saving bounds.
* `F2PrimeShellKloosterman.AsymmetricAndDispersion`: **Theorem 1.4(i)–(ii)**
  (`thm:asymmetric-dispersion`) — exact subspace Fourier orthogonality, shifted short-window
  subspace completion, CRT multiplicativity of complete Kloosterman sums, asymmetric CRT splitting
  above `d₁ = (2/3) m`, and microscopic short-interval modulus dispersion.
* `F2PrimeShellKloosterman.DualAvatars`: **Theorem 1.5(i)–(iii)** (`thm:dual-avatars`)
  — arithmetic-progression divisor-sign and untwisted Voronoi identities, Cartier dual-number trace
  formula on `Q₀^2`, self-reciprocal reversal duality, subfield relative-norm reduction and
  Artin–Schreier Cartesian `(u, v)` splitting, and universal subfield-line exclusion.
-/
