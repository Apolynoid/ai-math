module

public import PostGRHBinaryGoldbach.ZeroRemainderAndDoubleSimplex
public import PostGRHBinaryGoldbach.Sp4SiegelAndConductorMinimum
public import PostGRHBinaryGoldbach.CramerLevelElimination
public import PostGRHBinaryGoldbach.ShimuraCurveAndWaldspurger
public import PostGRHBinaryGoldbach.ProjectionParityAndTensorBarriers

/-!
# Pointwise Binary Goldbach Reductions Under Full Dedekind GRH

Root module exporting the complete, `sorry`-free, custom-`axiom`-free Lean 4 + Mathlib4
formalization of `paper_post_grh_binary_goldbach_reductions.tex`:

* `PostGRHBinaryGoldbach.ZeroRemainderAndDoubleSimplex`:
  **Lemmas 2.1(i)–(ii), 2.2** and **Theorem 1.1(i)–(iii)** (`thm:zero-rem-double-simplex`) —
  exact zero-remainder Heath-Brown von Mangoldt identities, supercritical two-sided Type-I cofactor
  pentagon `19 max(α, β) + 14 min(α, β) < 17`, `D_split = N^{39/80}` quadratic smooth block
  exponent `79/80 < 1`, constructive `w₅`-Bruhat `SL₃(ℤ)` lift vs. double-simplex Atkin–Lehner
  `GL₂` cusp-scaling collapse, `SL₂(ℂ)` inertia invariant dimension `∈ {0, 2}`, powerful Artin
  conductor `< 3 √X` sparsity, `O(N^{5/6+ε})` Dedekind-GRH closure, and `N^{7/6+ε}` unsigned
  Maass-GRH saturation.
* `PostGRHBinaryGoldbach.Sp4SiegelAndConductorMinimum`:
  **Lemma 3.1(i)–(ii)** and **Theorem 1.2(i)–(iii)** (`thm:sp4-conductor-min`) —
  infinite `GL₄(ℤ)` `(2, 2)`-Shalika stabilizer vs. exact order-`4` `Sp₄(ℤ)` stabilizer at
  `T₀ = diag(N, 2)` (`N ≥ 3`), unique positive-definite half-integral splitting, exact `2 × 2` real
  matrix Siegel–Levi rescaling identity, anisotropic big-cell box bound, Eichler–Zagier discriminant
  invariance, `GSp₄⁺` similitude uniqueness, and global ordering `7/6 < 5/4 < 3/2 < 11/4`.
* `PostGRHBinaryGoldbach.CramerLevelElimination`:
  **Lemma 4.1(i)–(ii)** and **Theorem 1.3(i)–(ii)** (`thm:cramer-sign-cancellation`) —
  exact Cramér `2 × 2` hyperbola pair bijection, log-free `τ₂^{box}` first moment `(V + 1)^2`,
  elementary congruence fiber bound `≤ 2(V + 1)`, fourth-root RMS spectral sign cancellation
  slashing `N^{7/6} → N (log N)^{C/2}`, pre-variance cross-term identity, `Δ₆` injectivity,
  `181/192 < 1` diagonal closure, and complex-exponential Triple-CRT Kloosterman factorization.
* `PostGRHBinaryGoldbach.ShimuraCurveAndWaldspurger`:
  **Lemma 5.1(i)–(ii)** and **Theorem 1.4(i)–(iii)** (`thm:shimura-waldspurger`) —
  all-parity compact Eichler Shimura-curve factorizations, universal odd-valuation non-square
  discriminant law `Δ(p₁, s) ≠ q^2` (`q ∈ ℚ`), Dirichlet-GRH linear (`M^{3/2} N^{5/6+3ε}`) and
  adversarial-phase (`M^{3/2} N^{11/12+ε}`) closures at fixed `N = 2q`, and exact Waldspurger
  indefinite quaternion reduced-norm duality on `ℍ[ℤ, -1, 0, p₁ p₂]`.
* `PostGRHBinaryGoldbach.ProjectionParityAndTensorBarriers`:
  **Theorem 1.5(i)–(iii)** (`thm:projection-parity-tensor`) —
  Pythagorean optimal-`λ_*` projection and Cauchy–Schwarz one-sided squeeze, short-divisor LCM-fiber
  characterization `𝒟_{≤ D₀}(m) = divisors(L_{D₀}(m))` and universal majorant inflation
  `> 1 + (3/2) ln(2 / (2 - min(α, 1 - α)))`, zero-`(1 + 1)` semiprime countermodel `Λ * Λ`, ERH
  `z`-rough rank ceiling `α ≤ 1/4`, and `3`-leg vs. `4`-leg tensor min-cut linear programs.
-/
