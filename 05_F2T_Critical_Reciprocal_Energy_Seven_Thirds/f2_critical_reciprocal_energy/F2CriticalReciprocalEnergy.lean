module

public import F2CriticalReciprocalEnergy.DecouplingAndWronskian
public import F2CriticalReciprocalEnergy.RamifiedPrimeSquare
public import F2CriticalReciprocalEnergy.SemiprimeAndInertPrime
public import F2CriticalReciprocalEnergy.ZeroDeterminantLocus
public import F2CriticalReciprocalEnergy.QuotientAndConjugate

/-!
# Breaking the `5/2` Barrier for Critical-Length Reciprocal Additive Energy over `𝔽₂[T]`

Root module exporting the complete, `sorry`-free, custom-`axiom`-free Lean 4 + Mathlib4
formalization of `paper_f2_critical_reciprocal_energy.tex`:

* `F2CriticalReciprocalEnergy.DecouplingAndWronskian`:
  **Lemmas 2.1, 2.2(i)–(ii), and 2.3(i)–(iii)** — fourth-moment Parseval identity, diagonal
  quadruple count `3 |S|^2 - 2 |S|`, characteristic-2 cross-term annihilation and decoupled-square
  congruence `δ x₁^2 ≡ u h (u + δ + h) (mod M)`, 7-branch degenerate collapse across self-dual
  moduli (`HasMinPrimeFactorDeg m M`), Cartier minors and `3 × 3` Cartier determinant
  `D(u, δ, h)`, and the Cartier–Wronskian identities `D(u, δ, h)^2 = (u δ h (u + δ + h))'` and
  universal quotient identity (**Equation (2.8)**).
* `F2CriticalReciprocalEnergy.RamifiedPrimeSquare`:
  **Lemma 3.1(i)–(ii)** and **Theorem 1.1(i)–(ii)** (`thm:ramified-square`) — exact Cartier
  determinant bijection on `M = Q₀^2`, Cramer reduction to `𝒲_{m'}(λ₀, λ₁)`, even `3`-shift
  kernel dimension cap `dim_{𝔽₂} 𝒲_{m'}(λ₀, λ₁) ≤ ⌊(m' + 13) / 3⌋`, exact cyclotomic-orbit
  dimension `1 + #(⟨2⟩ \ (ℤ / (2k - 1)ℤ))` of `𝒲_{2k}(1, α^k)` attaining `(m / log₂ m)(1 + o(1))`,
  and the sub-exponential-loss-free `24 · 2^{(7/3) m'}` energy bound.
* `F2CriticalReciprocalEnergy.SemiprimeAndInertPrime`:
  **Lemma 4.1(i)–(iii)** and **Theorem 1.2(i)–(iii)** (`thm:semiprime-inert`) — difference
  subspace `ℋ_{u, δ}`, outer `3`-shift exact polynomial proportionality
  `P_{w₁} Q_{w₂} = P_{w₂} Q_{w₁}`, Carlitz–Moore polynomials `A_{k, i}(T)` and `2s`-shift inner
  kernel collapse `dim_{𝔽₂} 𝒦_{0, s} ≤ ⌊m / (2s)⌋ + 1`, GCD-stratified Padé ray estimate `N_M(d)`,
  pure power-saving hierarchy `2^{15 + (5/6) 2^s} · 2^{(7/3 + 1/(6s)) m}`, lower-shell
  unit-scaling invariance, and optimal-`s` unified `7/3` bounds (**Equations (1.12)–(1.13)**).
* `F2CriticalReciprocalEnergy.ZeroDeterminantLocus`:
  **Theorem 1.3(i)–(ii)** (`thm:zero-det`) — universal square-product equivalence
  `D(u, δ, h) = 0 ↔ u δ h (u + δ + h) ∈ 𝒜^2`, containment of zero-wraparound rational collisions
  and linearly independent triples in `𝒲_{2k}(1, α^k)^3`, and the explicit six-pair squarefree
  factorization bound `|𝒵_{D = 0}(m')| < C(2 m' + 6, 8) · 2^{2 m'}`.
* `F2CriticalReciprocalEnergy.QuotientAndConjugate`:
  **Proposition 1.4(i)–(ii)** (`prop:quotient-conjugate`) — non-degeneracy
  `M₂(u, δ) = 0 ↔ u = δ` on `𝒲_{m'}(λ₀, λ₁) \ {0}`, global second-moment cap `< 2^{2 m'}`, exact
  quotient determinant identity `D(u, δ, h) = Q₀ (c_u M₂(δ, h) + c_δ M₂(u, h) + c_h M₂(u, δ))`,
  single-field trace collapse on Artin–Schreier conjugate balanced semiprimes
  `M = q₁(T) q₁(T + 1)`, and exponential Frobenius degree lower bound
  `deg_u L_{q₁}(u) ≥ 2^{⌈m / 2⌉ - 1}`.
-/
