# Pure-`Init` Lean 4 Mechanical Verification Blueprint (`LEAN4_VERIFICATION_PLAN.md`)

**Target Paper:** `paper_f2_critical_reciprocal_energy.tex` (*Breaking the $5/2$ Barrier for Critical-Length Reciprocal Additive Energy over $\mathbb{F}_2[T]$ and Explicit Counting of the Zero-Determinant Locus*)  
**Toolchain & Paradigm:** `leanprover/lean4:v4.37.1`, **Pure `Init` ONLY** (zero `Mathlib` dependency, zero `sorry`, zero custom `axiom`, zero compiler warnings).

---

## 1. Architectural Overview & Dependency DAG

To certify the novel characteristic-$2$ algebraic and combinatorial engines of Theorems 1.1–1.3 and Proposition 1.4 without pulling in heavy external dependencies, the formalization is organized as a linear four-module pure-`Init` DAG under `f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/`:

```text
Module 1: Char2Decoupling.lean              (~260 LOC)
   │  [Canonical F2Poly arithmetic, Euclidean gcd/divMod/modInv,
   │   4-point reciprocal decoupling & 7-branch degenerate classification]
   ▼
Module 2: CartierDeterminantAndDerivative.lean (~240 LOC)
   │  [Cartier even/odd split, formal derivative ker(d/dT) = A^2,
   │   M_2 equivariance, 3x3 Cartier-Wronskian identity D^2 = (u d h(u+d+h))']
   ▼
Module 3: UFDSquareProductCounting.lean     (~310 LOC)
   │  [Constructive char-2 squarefree-odd extraction via gcd(y, deriv y) = s^2,
   │   6-pair decomposition y_i = (∏_{j≠i} g_{ij}) s_i^2, < C(2m'+6, 8) 2^{2m'} bound]
   ▼
Module 4: CarlitzMooreRecurrence.lean       (~250 LOC)
      [Carlitz-Moore 2s-shift recurrence, universal (T^4+T)Z^2 = W^2 collapse,
       GCD-stratified Padé geometric sums, & quotient determinant identity]
```

- **Total estimated size:** `~1,060 LOC` across 4 pure-`Init` `.lean` files + `~35 LOC` root barrel file `F2CriticalReciprocalEnergy.lean` and `lakefile.toml`.
- **Zero-Mathlib Constructive Breakthrough for Module 3:** Over $\mathbb{F}_2[T]$, we avoid formalizing abstract UFD prime-factorization tables by exploiting a constructive characteristic-$2$ derivative identity: for every nonzero polynomial $y = S^2 F$ ($F$ squarefree), separability over $\mathbb{F}_2$ implies $\gcd(F, F') = 1$ and $y' = S^2 F'$, so
  $$\gcd\big(y,\, y'\big) \;=\; S^2 \qquad \text{and} \qquad F \;=\; y \,/\, \gcd\big(y,\, y'\big)!$$
  Thus `sqRootPart y := evenPart (gcd y (deriv y))` and `sqfreeCore y := div (gcd y (deriv y))` extract the exact squarefree odd-multiplicity core and square root in **five lines of pure Euclidean arithmetic**, yielding $g_{ij} = \gcd(F(y_i), F(y_j))$ directly!

---

## 2. Shared Pure-`Init` Data Structures (Defined in Module 1, Imported Downstream)

Represent polynomials in $\mathbb{F}_2[T]$ canonically as trailing-`false`-trimmed `List Bool` (or `Nat` bitmasks equipped with isomorphic ring operations; canonical trimmed `List Bool` eliminates bit-width limits while keeping equality `=` syntactic!).

```lean
namespace F2CriticalReciprocalEnergy

/-- Canonical representation of `𝔽₂[T]`: coefficient list `c₀ :: c₁ :: ...`
with no trailing `false` entries (`0` is `[]`, `1` is `[true]`, `T` is `[false, true]`). -/
structure F2Poly where
  coeffs : List Bool
  valid  : coeffs.getLast? ≠ some false
  deriving DecidableEq, Repr

def zero : F2Poly := ⟨[], by decide⟩
def one  : F2Poly := ⟨[true], by decide⟩
def X    : F2Poly := ⟨[false, true], by decide⟩

instance : Zero F2Poly := ⟨zero⟩
instance : One F2Poly  := ⟨one⟩

/-- Coefficientwise XOR (`+` in `𝔽₂[T]`), polynomial product, degree, and monicity. -/
def add      : F2Poly → F2Poly → F2Poly
def mul      : F2Poly → F2Poly → F2Poly
def shiftX   (k : Nat) (f : F2Poly) : F2Poly   -- `T^k * f`
def natDeg   (f : F2Poly) : Nat                -- `f.coeffs.length - 1` (`0` on `0`)
def isMonic  (f : F2Poly) : Bool               -- `f ≠ 0` (every nonzero poly over `𝔽₂` is monic!)
def degLt    (d : Nat) (f : F2Poly) : Prop     -- `f.coeffs.length ≤ d` (`f ∈ 𝒫_{< d}`)
def inMonicShell (m : Nat) (f : F2Poly) : Prop -- `f.coeffs.length = m + 1` (`f ∈ ℳ_m`)

instance : Add F2Poly := ⟨add⟩
instance : Mul F2Poly := ⟨mul⟩

/-- Integer power, Euclidean division with remainder, `gcd`, divisibility, and modular inverse. -/
def pow      (f : F2Poly) (n : Nat) : F2Poly
def divMod   (a b : F2Poly) : F2Poly × F2Poly
def div      (a b : F2Poly) : F2Poly := (divMod a b).1
def mod      (a b : F2Poly) : F2Poly := (divMod a b).2
def dvd      (b a : F2Poly) : Prop   := ∃ q : F2Poly, a = mul b q
def gcd      (a b : F2Poly) : F2Poly
def coprime  (a b : F2Poly) : Prop   := gcd a b = 1
def modInv   (x M : F2Poly) : F2Poly -- Extended Euclidean inverse `x * modInv x M ≡ 1 (mod M)`

/-- Predicate that every nontrivial divisor of `M` has degree `≥ m`
(satisfied uniformly by `Q₀^2`, `q₁ q₂`, and `M ∈ 𝒫_{2m}`). -/
def HasMinFactorDeg (m : Nat) (M : F2Poly) : Prop :=
  ∀ p : F2Poly, dvd p M → p ≠ 1 → m ≤ natDeg p
```

---

## 3. Module-by-Module Specifications & Exact Lean 4 Theorem Signatures

### Module 1: `Char2Decoupling.lean` (Section 2, Lemma 2.2)

- **Scope:** Commutative characteristic-$2$ ring laws on `F2Poly` (`f + f = 0`, `(f + g)^2 = f^2 + g^2`, integral domain `f * g = 0 → f = 0 ∨ g = 0`, Euclidean `divMod`/`gcd`/Bézout correctness), exact denominator-clearing identity `(x₁ + x₂) y₁ y₂ + (y₁ + y₂) x₁ x₂ = δ x₁^2 + u h (u + δ + h)`, equivalence between 4-point modular reciprocal collision and the decoupled square congruence, and exhaustive proof that all 7 linearly dependent shift configurations collapse to diagonal quadruples.
- **Estimated size:** `~260 LOC` | **Dependencies:** `Init` only.
- **Core Theorem Signatures:**

```lean
/-- Characteristic-2 Frobenius squaring linearity and self-annihilation on `𝔽₂[T]`. -/
theorem add_self_eq_zero (f : F2Poly) : f + f = 0

theorem add_sq (f g : F2Poly) : pow (f + g) 2 = pow f 2 + pow g 2

/-- Diagonal predicate on 4-tuples `(x₁, x₂, y₁, y₂)`. -/
def IsDiagonal4 (x₁ x₂ y₁ y₂ : F2Poly) : Prop :=
  (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁)

/-- All 7 nonzero `𝔽₂`-linear combinations of `(u, δ, h)` are nonzero. -/
def LinIndep3 (u d h : F2Poly) : Prop :=
  u ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ (u + d) ≠ 0 ∧ (u + h) ≠ 0 ∧ (d + h) ≠ 0 ∧ (u + d + h) ≠ 0

/-- **Lemma 2.2(i) (Characteristic-2 Linear Cross-Term Annihilation Identity):** -/
theorem char2_decoupled_ring_identity (x₁ x₂ y₁ y₂ : F2Poly) :
    let u := x₁ + x₂
    let d := x₁ + x₂ + y₁ + y₂
    let h := x₁ + y₁
    (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ =
      d * pow x₁ 2 + u * h * (u + d + h)

/-- **Lemma 2.2(ii-a) (Exact Equivalence of 4-Point Reciprocal Collision and Decoupled Congruence):** -/
theorem four_reciprocal_congr_iff_decoupled_sq {M x₁ x₂ y₁ y₂ : F2Poly}
    (hM : 1 ≤ natDeg M)
    (hx₁ : coprime x₁ M) (hx₂ : coprime x₂ M)
    (hy₁ : coprime y₁ M) (hy₂ : coprime y₂ M) :
    dvd M (modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M) ↔
      let u := x₁ + x₂
      let d := x₁ + x₂ + y₁ + y₂
      let h := x₁ + y₁
      dvd M (d * pow x₁ 2 + u * h * (u + d + h))

/-- **Lemma 2.2(ii-b) (Complete Degenerate & Zero-Divisor Classification Across All 3 Modulus Classes):**
Whenever `deg M = 2m`, every nontrivial divisor of `M` has degree `≥ m`, and `x₁, x₂, y₁, y₂ ∈ ℳ_{m'}'`
(`1 ≤ m' ≤ m`) collide modulo `M`, the quadruple is off-diagonal iff `(u, δ, h)` is `𝔽₂`-linearly
independent (and every nonzero combination in `span{u, δ, h}` is automatically coprime to `M`). -/
theorem offDiagonal_iff_linIndep3 {m m' : Nat} {M x₁ x₂ y₁ y₂ : F2Poly}
    (hm : 2 ≤ m) (hm'1 : 1 ≤ m') (hmm' : m' ≤ m)
    (hM_sh : inMonicShell (2 * m) M) (hM_min : HasMinFactorDeg m M)
    (hx₁ : inMonicShell m' x₁ ∧ coprime x₁ M) (hx₂ : inMonicShell m' x₂ ∧ coprime x₂ M)
    (hy₁ : inMonicShell m' y₁ ∧ coprime y₁ M) (hy₂ : inMonicShell m' y₂ ∧ coprime y₂ M)
    (hcoll : dvd M (modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M)) :
    (¬ IsDiagonal4 x₁ x₂ y₁ y₂ ↔
      LinIndep3 (x₁ + x₂) (x₁ + x₂ + y₁ + y₂) (x₁ + y₁)) ∧
    (¬ IsDiagonal4 x₁ x₂ y₁ y₂ →
      coprime (x₁ + x₂ + y₁ + y₂) M ∧ coprime (x₁ + x₂) M ∧ coprime (x₁ + y₁) M)
```

---

### Module 2: `CartierDeterminantAndDerivative.lean` (Section 2, Lemma 2.3 & Section 5, Theorem 1.3(i))

- **Scope:** Cartier even/odd extraction `evenPart`, `oddPart`, uniqueness of `f = f₀^2 + T f₁^2`, formal derivative `deriv`, `deriv f = (oddPart f)^2`, `deriv f = 0 ↔ ∃ s, f = s^2`, $2\times 2$ Cartier minors and multiplier equivariance `M_2(c u, c δ) = c M_2(u, δ)`, the $3\times 3$ Cartier determinant `cartierDet3`, the Wronskian square identity `D(u, δ, h)^2 = deriv (u * δ * h * (u + δ + h))`, the universal quotient identity `D^2 + δ k M' = (δ' k + δ k') M`, and the Theorem 1.3(i) equivalence `D(u, δ, h) = 0 ↔ IsSquare (u * δ * h * (u + δ + h))`.
- **Estimated size:** `~240 LOC` | **Dependencies:** `Char2Decoupling`.
- **Core Theorem Signatures:**

```lean
def evenPart (f : F2Poly) : F2Poly
def oddPart  (f : F2Poly) : F2Poly
def deriv    (f : F2Poly) : F2Poly
def IsPolySquare (f : F2Poly) : Prop := ∃ s : F2Poly, f = pow s 2

/-- Unique Cartier even-odd decomposition `f = f₀^2 + X * f₁^2`. -/
theorem cartier_decomp (f : F2Poly) :
    f = pow (evenPart f) 2 + X * pow (oddPart f) 2

theorem cartier_unique {a₀ a₁ b₀ b₁ : F2Poly}
    (h : pow a₀ 2 + X * pow a₁ 2 = pow b₀ 2 + X * pow b₁ 2) :
    a₀ = b₀ ∧ a₁ = b₁

/-- **Lemma 2.3(i) (Formal Derivative Square Criterion):** -/
theorem deriv_eq_oddPart_sq (f : F2Poly) :
    deriv f = pow (oddPart f) 2

theorem deriv_eq_zero_iff_isPolySquare (f : F2Poly) :
    deriv f = 0 ↔ IsPolySquare f

/-- `2 × 2` Cartier minors and `3 × 3` Cartier determinant `D(u, δ, h)`. -/
def cartierMinor2 (u d : F2Poly) : F2Poly :=
  oddPart d * evenPart u + evenPart d * oddPart u

def cartierMinor0 (u d : F2Poly) : F2Poly :=
  oddPart d * u + oddPart u * d

def cartierMinor1 (u d : F2Poly) : F2Poly :=
  evenPart d * u + evenPart u * d

def cartierDet3 (u d h : F2Poly) : F2Poly :=
  cartierMinor2 u d * h + cartierMinor0 u d * evenPart h + cartierMinor1 u d * oddPart h

/-- **Lemma 2.3(iii-a) (Multiplier Equivariance of `M₂`):** -/
theorem cartierMinor2_mul_left (c u d : F2Poly) :
    cartierMinor2 (c * u) (c * d) = c * cartierMinor2 u d

/-- **Lemma 2.3(iii-b) & Theorem 1.3(i-a) (Cartier–Wronskian Polynomial Identity):** -/
theorem cartierDet3_sq_eq_deriv_prod4 (u d h : F2Poly) :
    pow (cartierDet3 u d h) 2 =
      deriv d * (u * h * (u + d + h)) + d * deriv (u * h * (u + d + h)) ∧
    pow (cartierDet3 u d h) 2 = deriv (u * d * h * (u + d + h))

/-- **Lemma 2.3(iii-c) (Universal Quotient Identity):** -/
theorem cartier_universal_quotient_identity {M x₁ u d h k : F2Poly}
    (heq : d * pow x₁ 2 + u * h * (u + d + h) = k * M) :
    pow (cartierDet3 u d h) 2 + d * k * deriv M =
      (deriv d * k + d * deriv k) * M

/-- **Theorem 1.3(i-b) (Universal Zero-Determinant Square-Product Equivalence):** -/
theorem cartierDet3_eq_zero_iff_isPolySquare (u d h : F2Poly) :
    cartierDet3 u d h = 0 ↔ IsPolySquare (u * d * h * (u + d + h))
```

---

### Module 3: `UFDSquareProductCounting.lean` (Section 5, Theorem 1.3(ii))

- **Scope:** Constructive characteristic-$2$ largest-square / squarefree-odd factorization `y = sqfreeCore y * (sqRootPart y)^2` via `gcd(y, deriv y)`, proof that for any 4-tuple `(y₁, y₂, y₃, y₄)` with `gcd(y₁, y₂, y₃, y₄) = 1`, `y₁ + y₂ + y₃ + y₄ = 0`, and `IsPolySquare (y₁ * y₂ * y₃ * y₄)` one has the exact pairwise-coprime decomposition `y_i = (∏_{j ≠ i} g_{ij}) * s_i^2` with `g_{ij} := gcd (sqfreeCore y_i) (sqfreeCore y_j)`, injectivity of the 10-tuple encoding `encodeZeroDet : (u, δ, h) ↦ (g, g₁₂, g₁₃, g₁₄, g₂₃, g₂₄, g₃₄, s₁, s₂, s₃)` (eliminating `s₄`), degree-sum inequality `S₉ ≤ 2 * (m' - 1 - natDeg g)`, and the explicit combinatorial bound `(zeroDetList m').length < Nat.choose (2 * m' + 6) 8 * 2 ^ (2 * m')`.
- **Estimated size:** `~310 LOC` | **Dependencies:** `CartierDeterminantAndDerivative`.
- **Core Theorem Signatures:**

```lean
/-- Constructive characteristic-2 square-root and squarefree-odd-core extraction:
for `y ≠ 0`, `gcd y (deriv y) = (sqRootPart y)^2` and `y = sqfreeCore y * (sqRootPart y)^2`
with `gcd (sqfreeCore y) (deriv (sqfreeCore y)) = 1`. -/
def sqRootPart (y : F2Poly) : F2Poly := evenPart (gcd y (deriv y))
def sqfreeCore (y : F2Poly) : F2Poly := div y (gcd y (deriv y))

theorem sqfree_sq_decomp {y : F2Poly} (hy : y ≠ 0) :
    gcd y (deriv y) = pow (sqRootPart y) 2 ∧
    y = sqfreeCore y * pow (sqRootPart y) 2 ∧
    coprime (sqfreeCore y) (deriv (sqfreeCore y))

/-- The 10-component monic UFD parameter tuple `(g, g₁₂, g₁₃, g₁₄, g₂₃, g₂₄, g₃₄, s₁, s₂, s₃)`. -/
structure ZeroDetParam where
  g   : F2Poly
  g12 : F2Poly
  g13 : F2Poly
  g14 : F2Poly
  g23 : F2Poly
  g24 : F2Poly
  g34 : F2Poly
  s1  : F2Poly
  s2  : F2Poly
  s3  : F2Poly
  deriving DecidableEq

def encodeZeroDet (u d h : F2Poly) : ZeroDetParam

/-- **Theorem 1.3(ii-a) (Existence, Reconstruction & Degree Bound of 6-Pair Factorization):**
For every `(u, δ, h) ∈ 𝒵_{D = 0}(m')` (`m' ≥ 1`), `p := encodeZeroDet u δ h` consists of nonzero
polynomials reconstructing `(u, δ, h)` uniquely and satisfying the 9-degree inequality
`∑ d_{ij} + σ₁ + σ₂ + σ₃ ≤ 2 * (m' - 1 - natDeg p.g)`. -/
theorem encodeZeroDet_reconstruct_and_deg {m' : Nat} {u d h : F2Poly}
    (hm' : 1 ≤ m')
    (hu : u ≠ 0 ∧ degLt m' u) (hd : d ≠ 0 ∧ degLt m' d) (hh : h ≠ 0 ∧ degLt m' h)
    (hw : u + d + h ≠ 0) (hdet : cartierDet3 u d h = 0) :
    let p := encodeZeroDet u d h
    u = p.g * (p.g12 * p.g13 * p.g14 * pow p.s1 2) ∧
    d = p.g * (p.g12 * p.g23 * p.g24 * pow p.s2 2) ∧
    h = p.g * (p.g13 * p.g23 * p.g34 * pow p.s3 2) ∧
    natDeg p.g12 + natDeg p.g13 + natDeg p.g14 +
      natDeg p.g23 + natDeg p.g24 + natDeg p.g34 +
      natDeg p.s1 + natDeg p.s2 + natDeg p.s3 ≤ 2 * (m' - 1 - natDeg p.g)

/-- **Theorem 1.3(ii-b) (Explicit Binomial Counting Bound on `𝒵_{D = 0}(m')`):** -/
def zeroDetTriples (m' : Nat) : List (F2Poly × F2Poly × F2Poly)

theorem zeroDetTriples_length_lt (m' : Nat) (hm' : 1 ≤ m') :
    (zeroDetTriples m').Nodup ∧
    (∀ u d h, (u, d, h) ∈ zeroDetTriples m' ↔
      u ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ u + d + h ≠ 0 ∧
      degLt m' u ∧ degLt m' d ∧ degLt m' h ∧ cartierDet3 u d h = 0) ∧
    (zeroDetTriples m').length < Nat.choose (2 * m' + 6) 8 * (2 ^ (2 * m'))
```

---

### Module 4: `CarlitzMooreRecurrence.lean` (Section 4, Lemma 4.1, Theorem 1.2(i), & Section 6, Proposition 1.4(i))

- **Scope:** Recursive definition of `carlitzMooreCoeff k i`, triangularity (`i < k → A_{k,i} = 0`), unit diagonal (`A_{k,k} = 1`), exact degree (`i ≥ k → natDeg A_{k,i} = (i - k) * 2^k`), Frobenius-difference recurrence `A_{k,i}^2 + A_{k,i} = (T^{2^{k+1}} + T) A_{k+1,i}`, universal Cartier parity collapse `(T^4 + T) Z^2 = W^2 → Z = 0 ∧ W = 0`, outer $3$-shift polynomial proportionality `P_w Q_{w̃} = P_{w̃} Q_w`, finite GCD-stratified Padé geometric sum bounds (`< 4 * 2^(4*d - m)` and `< 6 * 2^(m + d)`), and the quotient determinant decomposition `D(u, δ, h) = Q₀ * (c_u M₂(δ, h) + c_δ M₂(u, h) + c_h M₂(u, δ))`.
- **Estimated size:** `~250 LOC` | **Dependencies:** `CartierDeterminantAndDerivative`.
- **Core Theorem Signatures:**

```lean
/-- Carlitz–Moore `2s`-shift coefficient `A_{k, i}(T) ∈ 𝔽₂[T]`. -/
def carlitzMooreCoeff : Nat → Nat → F2Poly
  | 0,     i     => pow X i
  | _ + 1, 0     => 0
  | k + 1, i + 1 => carlitzMooreCoeff k i + shiftX (2 ^ (k + 1)) (carlitzMooreCoeff (k + 1) i)

/-- **Lemma 4.1(i-a) (Triangularity, Unit Diagonal, and Exact Degree):** -/
theorem carlitzMooreCoeff_structure :
    (∀ k i : Nat, i < k → carlitzMooreCoeff k i = 0) ∧
    (∀ k : Nat, carlitzMooreCoeff k k = 1) ∧
    (∀ k i : Nat, k ≤ i → natDeg (carlitzMooreCoeff k i) = (i - k) * (2 ^ k))

/-- **Lemma 4.1(i-b) (Exact Carlitz–Moore Frobenius-Difference Recurrence):** -/
theorem carlitzMooreCoeff_frob_recurrence (k i : Nat) :
    pow (carlitzMooreCoeff k i) 2 + carlitzMooreCoeff k i =
      (pow X (2 ^ (k + 1)) + X) * carlitzMooreCoeff (k + 1) i

/-- **Lemma 4.1(ii) (Universal Cartier `T^4 + T` Parity Collapse):** -/
theorem universal_cartier_t4_collapse (Z W : F2Poly)
    (heq : (pow X 4 + X) * pow Z 2 = pow W 2) :
    Z = 0 ∧ W = 0

/-- **Theorem 1.2(i) (Finite GCD-Stratified Padé Geometric Sum Inequalities):** -/
def rangeSum (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc + f i) 0

theorem gcd_stratified_pade_sum_bounds {m d : Nat}
    (hd_lo : m < 2 * d) (hd_hi : d < m) :
    (rangeSum (2 * d - m) (fun γ => Nat.min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ))) <
      4 * 2 ^ (4 * d - m)) ∧
    (2 * m < 3 * d →
      rangeSum (2 * d - m) (fun γ => Nat.min (2 ^ (2 * m - γ)) (4 * 2 ^ (2 * d + γ))) <
        6 * 2 ^ (m + d))

/-- **Proposition 1.4(i) (Exact Quotient Determinant Decomposition):** -/
theorem cartierDet3_quotient_decomposition
    (Q₀ Λ₀ Λ₁ u d h cu cd ch : F2Poly)
    (hu : u = Λ₀ * evenPart u + Λ₁ * oddPart u + cu * Q₀)
    (hd : d = Λ₀ * evenPart d + Λ₁ * oddPart d + cd * Q₀)
    (hh : h = Λ₀ * evenPart h + Λ₁ * oddPart h + ch * Q₀) :
    cartierDet3 u d h =
      Q₀ * (cu * cartierMinor2 d h + cd * cartierMinor2 u h + ch * cartierMinor2 u d)
```

---

## 4. Boundary Between Pure-`Init` Mechanical Certification and Natural-Language / Finite Statements

To keep the pure-`Init` package compact (`~1,060 LOC`), fast to compile (`< 5s` total), and completely free of real/logarithmic analysis overhead (`Real.logb`, `Real.rpow`, abstract vector-space dimension libraries):

1. **Mechanically Certified in Pure `Init` (Modules 1–4 above):**
   - Every characteristic-$2$ polynomial ring identity, derivative/square equivalence, and degenerate/zero-divisor branch exclusion;
   - The $3\times 3$ Cartier--Wronskian identity, universal quotient identity, and quotient determinant decomposition;
   - The complete 6-pair UFD square-product factorization and explicit `< Nat.choose (2 * m' + 6) 8 * 2 ^ (2 * m')` counting theorem;
   - The Carlitz--Moore $2s$-shift generating-function recurrence for all $(k, i) \in \mathbb{N}^2$, universal $(T^4 + T) Z^2 = W^2$ parity collapse, and the finite $\gcd$-stratified Padé geometric sum bounds;
   - Integer-exponent formulations of rational-exponent bounds (e.g. clearing fractional powers via integer cubes `E_4 ^ 3 ≤ 24 ^ 3 * 2 ^ (7 * m')` and `E_4 ^ (6 * s) ≤ 2 ^ (6 * s * 15 + 5 * s * 2 ^ s) * 2 ^ ((14 * s + 1) * m)` in `Nat` arithmetic!).
2. **Kept in Natural Language (or Separated as Finite Integer-Arithmetic Corollaries):**
   - Real-valued fractional-power and logarithmic specialization steps (`s = ⌈(1/2) log₂ m⌉` and `s = ⌈log₂(m / (log₂ m)^2)⌉` in Theorem 1.2(iii), where $2^{\frac{7}{3}m + \frac{m}{3\log_2 m} + \frac{5}{3}\sqrt{m}}$ uses real logarithms);
   - Standard rank--nullity dimension bookkeeping on finite $\mathbb{F}_2$-linear maps (or equivalently phrased in pure `Init` as pigeonhole cardinality inequalities `A.card ≤ B.card * Ker.card` on finite deduplicated lists, requiring zero linear-algebra imports);
   - Euclidean convergent index selection $\deg q_j < m \le \deg q_{j + 1}$ in Section 4.3, whose 10-line degree comparison is completely elementary in the text and separates cleanly from the discrete geometric sum certified in `gcd_stratified_pade_sum_bounds`.
