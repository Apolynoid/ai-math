/-
  Module 1: Char2Decoupling.lean
  Pure-`Init` (zero-Mathlib) formalization of `𝔽₂[T]` polynomial arithmetic,
  Euclidean division / Bézout extended GCD / modular inversion, and
  Section 2 (Lemma 2.2) of `paper_f2_critical_reciprocal_energy.tex`:
  characteristic-2 4-point reciprocal cross-term annihilation, decoupled-square
  congruence, and complete 7-branch degenerate/zero-divisor classification.
-/

namespace F2CriticalInit

/-! ## 1. Canonical Trailing-False-Trimmed Representation of `𝔽₂[T]` -/

/-- Trim trailing `false` entries from a coefficient list `c₀ :: c₁ :: ...`. -/
def trimFalse : List Bool → List Bool
  | [] => []
  | b :: bs =>
    match trimFalse bs with
    | [] => if b then [true] else []
    | t :: ts => b :: t :: ts

/-- Extract coefficient of `T^n` from a raw `List Bool`. -/
def listCoeff : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listCoeff bs n

theorem trimFalse_idem : ∀ l : List Bool, trimFalse (trimFalse l) = trimFalse l
  | [] => rfl
  | b :: bs => by
    have ih := trimFalse_idem bs
    cases h : trimFalse bs with
    | nil =>
      simp only [trimFalse, h]
      cases b <;> rfl
    | cons t ts =>
      rw [h] at ih
      have h1 : trimFalse (b :: bs) = b :: t :: ts := by simp [trimFalse, h]
      rw [h1]
      unfold trimFalse
      rw [ih]

theorem listCoeff_trimFalse : ∀ (l : List Bool) (n : Nat),
    listCoeff (trimFalse l) n = listCoeff l n
  | [], _ => rfl
  | b :: bs, 0 => by
    cases h : trimFalse bs with
    | nil =>
      simp only [trimFalse, h]
      cases b <;> rfl
    | cons t ts =>
      simp only [trimFalse, h, listCoeff]
  | b :: bs, n + 1 => by
    have ih := listCoeff_trimFalse bs n
    cases h : trimFalse bs with
    | nil =>
      rw [h] at ih
      simp only [listCoeff] at ih
      simp only [trimFalse, h]
      cases b
      · simp only [listCoeff]; exact ih
      · cases n <;> simp only [listCoeff] <;> exact ih
    | cons t ts =>
      rw [h] at ih
      simp only [trimFalse, h, listCoeff]
      exact ih

theorem trimFalse_eq_nil_iff : ∀ l : List Bool,
    trimFalse l = [] ↔ ∀ n : Nat, listCoeff l n = false
  | [] => ⟨fun _ _ => rfl, fun _ => rfl⟩
  | b :: bs => by
    constructor
    · intro h n
      have hc := listCoeff_trimFalse (b :: bs) n
      rw [h] at hc
      exact hc.symm
    · intro h
      have hb : b = false := h 0
      have hbs : ∀ n, listCoeff bs n = false := fun n => h (n + 1)
      have ih := (trimFalse_eq_nil_iff bs).mpr hbs
      simp only [trimFalse, ih, hb]
      rfl

theorem trimFalse_eq_of_listCoeff_eq : ∀ (l₁ l₂ : List Bool),
    (∀ n : Nat, listCoeff l₁ n = listCoeff l₂ n) → trimFalse l₁ = trimFalse l₂
  | [], l₂, h => by
    have h2 : ∀ n, listCoeff l₂ n = false := fun n => (h n).symm
    exact ((trimFalse_eq_nil_iff l₂).mpr h2).symm
  | b :: bs, [], h => by
    have h1 : ∀ n, listCoeff (b :: bs) n = false := h
    exact (trimFalse_eq_nil_iff (b :: bs)).mpr h1
  | b₁ :: bs₁, b₂ :: bs₂, h => by
    have hb : b₁ = b₂ := h 0
    have ih := trimFalse_eq_of_listCoeff_eq bs₁ bs₂ (fun n => h (n + 1))
    simp only [trimFalse, hb, ih]

theorem trimFalse_last_true : ∀ (l : List Bool),
    trimFalse l ≠ [] → listCoeff l ((trimFalse l).length - 1) = true
  | [], h => absurd rfl h
  | b :: bs, h => by
    cases heq : trimFalse bs with
    | nil =>
      simp only [trimFalse, heq] at h ⊢
      cases b
      · exact absurd rfl h
      · rfl
    | cons t ts =>
      have hne : trimFalse bs ≠ [] := by rw [heq]; intro hc; cases hc
      have ih := trimFalse_last_true bs hne
      rw [heq] at ih
      simp only [trimFalse, heq, List.length_cons, Nat.add_sub_cancel, listCoeff] at ih ⊢
      exact ih

theorem listCoeff_eq_false_of_ge_trimLength : ∀ (l : List Bool) (n : Nat),
    (trimFalse l).length ≤ n → listCoeff l n = false
  | [], _, _ => rfl
  | b :: bs, n, hlen => by
    rw [← listCoeff_trimFalse (b :: bs) n]
    revert hlen
    generalize trimFalse (b :: bs) = tl
    intro hlen
    clear b bs
    induction tl generalizing n with
    | nil => rfl
    | cons _ xs ih =>
      cases n with
      | zero => simp at hlen
      | succ m =>
        simp only [List.length_cons] at hlen
        exact ih m (by omega)

/-- Canonical representation of `𝔽₂[T]`: trimmed `List Bool` with syntactic equality. -/
structure F2Poly where
  coeffs : List Bool
  valid  : trimFalse coeffs = coeffs
  deriving DecidableEq, Repr

/-- Construct an `F2Poly` from any `List Bool` by trimming trailing `false`s. -/
def ofList (l : List Bool) : F2Poly :=
  ⟨trimFalse l, trimFalse_idem l⟩

/-- Coefficient `[T^n] f` of `f ∈ 𝔽₂[T]`. -/
def coeff (f : F2Poly) (n : Nat) : Bool :=
  listCoeff f.coeffs n

@[simp] theorem coeff_ofList (l : List Bool) (n : Nat) :
    coeff (ofList l) n = listCoeff l n :=
  listCoeff_trimFalse l n

theorem F2Poly.ext {f g : F2Poly} (h : f.coeffs = g.coeffs) : f = g := by
  cases f; cases g; simp at h; subst h; rfl

theorem ext_coeff {f g : F2Poly} (h : ∀ n : Nat, coeff f n = coeff g n) : f = g := by
  apply F2Poly.ext
  rw [← f.valid, ← g.valid]
  exact trimFalse_eq_of_listCoeff_eq f.coeffs g.coeffs h

def zero : F2Poly := ⟨[], rfl⟩
def one  : F2Poly := ⟨[true], rfl⟩
def X    : F2Poly := ⟨[false, true], rfl⟩

instance : Zero F2Poly := ⟨zero⟩
instance : One F2Poly  := ⟨one⟩

@[simp] theorem zero_coeffs : (0 : F2Poly).coeffs = [] := rfl
@[simp] theorem one_coeffs  : (1 : F2Poly).coeffs = [true] := rfl
@[simp] theorem X_coeffs    : X.coeffs = [false, true] := rfl

@[simp] theorem coeff_zero (n : Nat) : coeff 0 n = false := rfl

@[simp] theorem coeff_one : ∀ n : Nat, coeff 1 n = (n == 0)
  | 0 => rfl
  | _ + 1 => rfl

@[simp] theorem coeff_X : ∀ n : Nat, coeff X n = (n == 1)
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem eq_zero_iff_coeffs_nil (f : F2Poly) : f = 0 ↔ f.coeffs = [] :=
  ⟨fun h => by rw [h]; rfl, fun h => F2Poly.ext h⟩

theorem ne_zero_iff_coeffs_ne_nil (f : F2Poly) : f ≠ 0 ↔ f.coeffs ≠ [] :=
  not_congr (eq_zero_iff_coeffs_nil f)

theorem X_ne_zero : X ≠ (0 : F2Poly) := by decide
theorem one_ne_zero : (1 : F2Poly) ≠ 0 := by decide

/-! ## 2. Addition, Multiplication, Powers, Shifts, and Characteristic-2 Ring Laws -/

def listAdd : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => xor x y :: listAdd xs ys

theorem listCoeff_listAdd : ∀ (xs ys : List Bool) (n : Nat),
    listCoeff (listAdd xs ys) n = xor (listCoeff xs n) (listCoeff ys n)
  | [], ys, n => by simp [listAdd, listCoeff]
  | x :: xs, [], 0 => by simp [listAdd, listCoeff]
  | x :: xs, [], n + 1 => by simp [listAdd, listCoeff]
  | x :: xs, y :: ys, 0 => rfl
  | x :: xs, y :: ys, n + 1 => listCoeff_listAdd xs ys n

def add (f g : F2Poly) : F2Poly :=
  ofList (listAdd f.coeffs g.coeffs)

instance : Add F2Poly := ⟨add⟩

@[simp] theorem coeff_add (f g : F2Poly) (n : Nat) :
    coeff (f + g) n = xor (coeff f n) (coeff g n) := by
  change coeff (ofList (listAdd f.coeffs g.coeffs)) n = _
  rw [coeff_ofList, listCoeff_listAdd]
  rfl

theorem add_comm (f g : F2Poly) : f + g = g + f := by
  apply ext_coeff; intro n
  simp only [coeff_add]
  cases coeff f n <;> cases coeff g n <;> rfl

theorem add_assoc (f g h : F2Poly) : (f + g) + h = f + (g + h) := by
  apply ext_coeff; intro n
  simp only [coeff_add]
  cases coeff f n <;> cases coeff g n <;> cases coeff h n <;> rfl

@[simp] theorem zero_add (f : F2Poly) : 0 + f = f := by
  apply ext_coeff; intro n
  simp only [coeff_add, coeff_zero]
  cases coeff f n <;> rfl

@[simp] theorem add_zero (f : F2Poly) : f + 0 = f := by
  rw [add_comm, zero_add]

/-- Characteristic-2 self-annihilation `f + f = 0`. -/
@[simp] theorem add_self_eq_zero (f : F2Poly) : f + f = 0 := by
  apply ext_coeff; intro n
  simp only [coeff_add, coeff_zero]
  cases coeff f n <;> rfl

theorem add_cancel_left (a b : F2Poly) : a + (a + b) = b := by
  rw [← add_assoc, add_self_eq_zero, zero_add]

theorem add_cancel_right (a b : F2Poly) : (a + b) + b = a := by
  rw [add_assoc, add_self_eq_zero, add_zero]

theorem eq_iff_add_eq_zero (a b : F2Poly) : a = b ↔ a + b = 0 := by
  constructor
  · intro h; subst h; exact add_self_eq_zero a
  · intro h
    have h1 : a + (a + b) = a + 0 := congrArg (a + ·) h
    rw [add_cancel_left, add_zero] at h1
    exact h1.symm

/-- Raw polynomial multiplication on `List Bool`. -/
def listMul : List Bool → List Bool → List Bool
  | [], _ => []
  | b :: xs, ys => listAdd (if b then ys else []) (false :: listMul xs ys)

def mul (f g : F2Poly) : F2Poly :=
  ofList (listMul f.coeffs g.coeffs)

instance : Mul F2Poly := ⟨mul⟩

/-- Multiply by `T^k` (`shiftX k f = T^k * f`). -/
def shiftX : Nat → F2Poly → F2Poly
  | 0, f => f
  | k + 1, f => ofList (false :: (shiftX k f).coeffs)

@[simp] theorem coeff_shiftX_zero (f : F2Poly) (n : Nat) :
    coeff (shiftX 0 f) n = coeff f n := rfl

theorem coeff_shiftX_succ_zero (k : Nat) (f : F2Poly) :
    coeff (shiftX (k + 1) f) 0 = false := by
  simp [shiftX, listCoeff]

theorem coeff_shiftX_succ_succ (k m : Nat) (f : F2Poly) :
    coeff (shiftX (k + 1) f) (m + 1) = coeff (shiftX k f) m := by
  simp [shiftX, listCoeff]; rfl

theorem coeff_shiftX : ∀ (k n : Nat) (f : F2Poly),
    coeff (shiftX k f) n = (if n < k then false else coeff f (n - k))
  | 0, n, f => by simp
  | k + 1, 0, f => by simp [coeff_shiftX_succ_zero]
  | k + 1, n + 1, f => by
    rw [coeff_shiftX_succ_succ, coeff_shiftX k n f]
    by_cases h : n < k
    · simp [h, Nat.succ_lt_succ h]
    · have h2 : ¬ (n + 1 < k + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
      simp [h, h2, Nat.succ_sub_succ]

theorem shiftX_zero_poly (k : Nat) : shiftX k 0 = 0 := by
  apply ext_coeff; intro n
  rw [coeff_shiftX]; split <;> rfl

theorem shiftX_add (k : Nat) (f g : F2Poly) :
    shiftX k (f + g) = shiftX k f + shiftX k g := by
  apply ext_coeff; intro n
  simp only [coeff_add, coeff_shiftX]
  split <;> rfl

theorem shiftX_add_exp (j k : Nat) (f : F2Poly) :
    shiftX j (shiftX k f) = shiftX (j + k) f := by
  apply ext_coeff; intro n
  simp only [coeff_shiftX]
  by_cases h1 : n < j
  · have h2 : n < j + k := by omega
    simp [h1, h2]
  · by_cases h2 : n - j < k
    · have h3 : n < j + k := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (n < j + k) := by omega
      have hsub : n - j - k = n - (j + k) := by omega
      simp [h1, h2, h3, hsub]

@[simp] private theorem listCoeff_listMul_nil (ys : List Bool) (n : Nat) :
    listCoeff (listMul [] ys) n = false := rfl

private theorem listCoeff_listMul_cons_zero (b : Bool) (tl ys : List Bool) :
    listCoeff (listMul (b :: tl) ys) 0 = (if b then listCoeff ys 0 else false) := by
  cases b <;> simp [listMul, listCoeff_listAdd, listCoeff]

private theorem listCoeff_listMul_cons_succ (b : Bool) (tl ys : List Bool) (m : Nat) :
    listCoeff (listMul (b :: tl) ys) (m + 1) =
      xor (if b then listCoeff ys (m + 1) else false) (listCoeff (listMul tl ys) m) := by
  cases b <;> simp [listMul, listCoeff_listAdd, listCoeff]

private theorem listMul_right_congr : ∀ (xs ys₁ ys₂ : List Bool),
    (∀ n, listCoeff ys₁ n = listCoeff ys₂ n) →
    ∀ n, listCoeff (listMul xs ys₁) n = listCoeff (listMul xs ys₂) n
  | [], _, _, _, _ => rfl
  | b :: tl, ys₁, ys₂, h, 0 => by
    rw [listCoeff_listMul_cons_zero, listCoeff_listMul_cons_zero, h 0]
  | b :: tl, ys₁, ys₂, h, m + 1 => by
    rw [listCoeff_listMul_cons_succ, listCoeff_listMul_cons_succ, h (m + 1),
        listMul_right_congr tl ys₁ ys₂ h m]

private theorem listMul_nil_right : ∀ (xs : List Bool) (n : Nat),
    listCoeff (listMul xs []) n = false
  | [], _ => rfl
  | b :: tl, 0 => by
    rw [listCoeff_listMul_cons_zero]; cases b <;> rfl
  | b :: tl, m + 1 => by
    rw [listCoeff_listMul_cons_succ, listMul_nil_right tl m]; cases b <;> rfl

private theorem listMul_right_distrib : ∀ (xs ys zs : List Bool) (n : Nat),
    listCoeff (listMul xs (listAdd ys zs)) n =
      xor (listCoeff (listMul xs ys) n) (listCoeff (listMul xs zs) n)
  | [], _, _, _ => rfl
  | b :: tl, ys, zs, 0 => by
    rw [listCoeff_listMul_cons_zero, listCoeff_listMul_cons_zero, listCoeff_listMul_cons_zero]
    cases b
    · rfl
    · simp only [↓reduceIte, listCoeff_listAdd]
  | b :: tl, ys, zs, m + 1 => by
    rw [listCoeff_listMul_cons_succ, listCoeff_listMul_cons_succ, listCoeff_listMul_cons_succ,
        listMul_right_distrib tl ys zs m]
    cases b
    · simp
    · simp only [↓reduceIte, listCoeff_listAdd]
      cases listCoeff ys (m + 1) <;> cases listCoeff zs (m + 1) <;>
        cases listCoeff (listMul tl ys) m <;> cases listCoeff (listMul tl zs) m <;> rfl

private theorem listMul_left_distrib : ∀ (xs₁ xs₂ ys : List Bool) (n : Nat),
    listCoeff (listMul (listAdd xs₁ xs₂) ys) n =
      xor (listCoeff (listMul xs₁ ys) n) (listCoeff (listMul xs₂ ys) n)
  | [], xs₂, ys, n => by simp [listAdd]
  | b :: tl, [], ys, n => by simp [listAdd]
  | b₁ :: tl₁, b₂ :: tl₂, ys, 0 => by
    simp only [listAdd, listCoeff_listMul_cons_zero]
    cases b₁ <;> cases b₂ <;> cases listCoeff ys 0 <;> rfl
  | b₁ :: tl₁, b₂ :: tl₂, ys, m + 1 => by
    simp only [listAdd, listCoeff_listMul_cons_succ]
    rw [listMul_left_distrib tl₁ tl₂ ys m]
    cases b₁ <;> cases b₂ <;> cases listCoeff ys (m + 1) <;>
      cases listCoeff (listMul tl₁ ys) m <;> cases listCoeff (listMul tl₂ ys) m <;> rfl

private theorem listMul_left_congr (xs₁ xs₂ ys : List Bool)
    (h : ∀ n, listCoeff xs₁ n = listCoeff xs₂ n) :
    ∀ n, listCoeff (listMul xs₁ ys) n = listCoeff (listMul xs₂ ys) n := by
  intro n
  have hdiff : ∀ k, listCoeff (listAdd xs₁ xs₂) k = false := by
    intro k; rw [listCoeff_listAdd, h k]; cases listCoeff xs₂ k <;> rfl
  have htrim : trimFalse (listAdd xs₁ xs₂) = [] :=
    (trimFalse_eq_nil_iff _).mpr hdiff
  have hzero : ∀ (ws : List Bool), trimFalse ws = [] → ∀ k, listCoeff (listMul ws ys) k = false := by
    intro ws hws
    induction ws with
    | nil => intro _; rfl
    | cons b tl ih =>
      have h0 : b = false := (trimFalse_eq_nil_iff (b :: tl)).mp hws 0
      have htl : trimFalse tl = [] :=
        (trimFalse_eq_nil_iff tl).mpr (fun m => (trimFalse_eq_nil_iff (b :: tl)).mp hws (m + 1))
      intro k
      cases k with
      | zero => rw [listCoeff_listMul_cons_zero, h0]; rfl
      | succ m => rw [listCoeff_listMul_cons_succ, h0, ih htl m]; rfl
  have hz := hzero (listAdd xs₁ xs₂) htrim n
  rw [listMul_left_distrib] at hz
  cases h1 : listCoeff (listMul xs₁ ys) n <;> cases h2 : listCoeff (listMul xs₂ ys) n
  · rfl
  · rw [h1, h2] at hz; cases hz
  · rw [h1, h2] at hz; cases hz
  · rfl

@[simp] theorem zero_mul (f : F2Poly) : 0 * f = 0 := by
  apply ext_coeff; intro n; rfl

@[simp] theorem mul_zero (f : F2Poly) : f * 0 = 0 := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul f.coeffs [])) n = false
  rw [coeff_ofList, listMul_nil_right]

@[simp] theorem one_mul (f : F2Poly) : 1 * f = f := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul [true] f.coeffs)) n = coeff f n
  rw [coeff_ofList]
  cases n with
  | zero => rw [listCoeff_listMul_cons_zero]; rfl
  | succ m => rw [listCoeff_listMul_cons_succ]; simp [coeff]

theorem left_distrib (f g h : F2Poly) : f * (g + h) = f * g + f * h := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul f.coeffs (trimFalse (listAdd g.coeffs h.coeffs)))) n = _
  rw [coeff_ofList, coeff_add]
  change _ = xor (coeff (ofList (listMul f.coeffs g.coeffs)) n)
                 (coeff (ofList (listMul f.coeffs h.coeffs)) n)
  rw [coeff_ofList, coeff_ofList]
  rw [listMul_right_congr f.coeffs _ (listAdd g.coeffs h.coeffs) (listCoeff_trimFalse _)]
  exact listMul_right_distrib f.coeffs g.coeffs h.coeffs n

theorem right_distrib (f g h : F2Poly) : (f + g) * h = f * h + g * h := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul (trimFalse (listAdd f.coeffs g.coeffs)) h.coeffs)) n = _
  rw [coeff_ofList, coeff_add]
  change _ = xor (coeff (ofList (listMul f.coeffs h.coeffs)) n)
                 (coeff (ofList (listMul g.coeffs h.coeffs)) n)
  rw [coeff_ofList, coeff_ofList]
  rw [listMul_left_congr _ (listAdd f.coeffs g.coeffs) h.coeffs (listCoeff_trimFalse _)]
  exact listMul_left_distrib f.coeffs g.coeffs h.coeffs n

theorem mul_assoc (f g h : F2Poly) : (f * g) * h = f * (g * h) := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul (trimFalse (listMul f.coeffs g.coeffs)) h.coeffs)) n =
         coeff (ofList (listMul f.coeffs (trimFalse (listMul g.coeffs h.coeffs)))) n
  rw [coeff_ofList, coeff_ofList]
  rw [listMul_left_congr _ (listMul f.coeffs g.coeffs) h.coeffs (listCoeff_trimFalse _)]
  rw [listMul_right_congr f.coeffs _ (listMul g.coeffs h.coeffs) (listCoeff_trimFalse _)]
  revert n
  generalize f.coeffs = xs
  generalize g.coeffs = ys
  generalize h.coeffs = zs
  induction xs with
  | nil => intro _; rfl
  | cons b tl ih =>
    intro n
    simp only [listMul]
    rw [listMul_left_distrib]
    cases n with
    | zero =>
      rw [listCoeff_listMul_cons_zero false (listMul tl ys) zs, listCoeff_listAdd]
      cases b <;> simp [listCoeff]
    | succ m =>
      rw [listCoeff_listMul_cons_succ false (listMul tl ys) zs m, ih m, listCoeff_listAdd]
      cases b <;> simp [listCoeff]

private theorem listMul_cons_right_zero : ∀ (xs : List Bool) (b : Bool) (ys : List Bool),
    listCoeff (listMul xs (b :: ys)) 0 = (if b then listCoeff xs 0 else false)
  | [], b, _ => by cases b <;> rfl
  | x :: tl, b, ys => by
    rw [listCoeff_listMul_cons_zero]
    cases x <;> cases b <;> rfl

private theorem listMul_cons_right_succ : ∀ (xs : List Bool) (b : Bool) (ys : List Bool) (m : Nat),
    listCoeff (listMul xs (b :: ys)) (m + 1) =
      xor (if b then listCoeff xs (m + 1) else false) (listCoeff (listMul xs ys) m)
  | [], b, _, _ => by cases b <;> rfl
  | x :: tl, b, ys, 0 => by
    rw [listCoeff_listMul_cons_succ, listMul_cons_right_zero tl b ys, listCoeff_listMul_cons_zero]
    cases x <;> cases b <;> simp [listCoeff]
    cases listCoeff ys 0 <;> cases listCoeff tl 0 <;> rfl
  | x :: tl, b, ys, m + 1 => by
    rw [listCoeff_listMul_cons_succ, listMul_cons_right_succ tl b ys m, listCoeff_listMul_cons_succ]
    cases x <;> cases b <;> simp [listCoeff]
    cases listCoeff ys (m + 1) <;> cases listCoeff tl (m + 1) <;>
      cases listCoeff (listMul tl ys) m <;> rfl

theorem mul_comm (f g : F2Poly) : f * g = g * f := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul f.coeffs g.coeffs)) n =
         coeff (ofList (listMul g.coeffs f.coeffs)) n
  rw [coeff_ofList, coeff_ofList]
  revert n
  generalize f.coeffs = xs
  generalize g.coeffs = ys
  induction ys with
  | nil => intro n; exact listMul_nil_right xs n
  | cons b tl ih =>
    intro n
    cases n with
    | zero => rw [listMul_cons_right_zero xs b tl, listCoeff_listMul_cons_zero]
    | succ m => rw [listMul_cons_right_succ xs b tl m, listCoeff_listMul_cons_succ, ih m]

@[simp] theorem mul_one (f : F2Poly) : f * 1 = f := by
  rw [mul_comm, one_mul]

/-- Integer power `f^n` in `𝔽₂[T]`. -/
def pow (f : F2Poly) : Nat → F2Poly
  | 0 => 1
  | n + 1 => f * pow f n

@[simp] theorem pow_zero (f : F2Poly) : pow f 0 = 1 := rfl
@[simp] theorem pow_one (f : F2Poly) : pow f 1 = f := mul_one f
theorem pow_two (f : F2Poly) : pow f 2 = f * f := by simp [pow]
theorem pow_succ (f : F2Poly) (n : Nat) : pow f (n + 1) = f * pow f n := rfl

theorem pow_add (f : F2Poly) : ∀ (a b : Nat), pow f (a + b) = pow f a * pow f b
  | 0, b => by simp [Nat.zero_add]
  | a + 1, b => by
    rw [Nat.succ_add, pow_succ, pow_succ, pow_add f a b, mul_assoc]

theorem mul_pow (f g : F2Poly) : ∀ n : Nat, pow (f * g) n = pow f n * pow g n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ, mul_pow f g n]
    calc (f * g) * (pow f n * pow g n)
        = f * (g * (pow f n * pow g n)) := mul_assoc _ _ _
      _ = f * ((g * pow f n) * pow g n) := by rw [← mul_assoc g]
      _ = f * ((pow f n * g) * pow g n) := by rw [mul_comm g (pow f n)]
      _ = f * (pow f n * (g * pow g n)) := by rw [mul_assoc (pow f n)]
      _ = (f * pow f n) * (g * pow g n) := (mul_assoc _ _ _).symm

/-- Characteristic-2 Frobenius squaring linearity `(f + g)^2 = f^2 + g^2`. -/
theorem add_sq (f g : F2Poly) : pow (f + g) 2 = pow f 2 + pow g 2 := by
  rw [pow_two, pow_two, pow_two, left_distrib, right_distrib, right_distrib]
  rw [mul_comm g f]
  calc (f * f + f * g) + (f * g + g * g)
      = f * f + (f * g + (f * g + g * g)) := add_assoc _ _ _
    _ = f * f + g * g := by rw [add_cancel_left]

theorem X_mul_eq_shiftX_one (f : F2Poly) : X * f = shiftX 1 f := by
  apply ext_coeff; intro n
  change coeff (ofList (listMul [false, true] f.coeffs)) n = coeff (shiftX 1 f) n
  rw [coeff_ofList]
  cases n with
  | zero =>
    rw [listCoeff_listMul_cons_zero, coeff_shiftX_succ_zero]
    rfl
  | succ m =>
    rw [listCoeff_listMul_cons_succ, coeff_shiftX_succ_succ]
    have ho : coeff (1 * f) m = coeff f m := congrArg (fun p => coeff p m) (one_mul f)
    change coeff (ofList (listMul [true] f.coeffs)) m = coeff f m at ho
    rw [coeff_ofList] at ho
    rw [ho]
    simp

theorem shiftX_eq_pow_X_mul : ∀ (k : Nat) (f : F2Poly), shiftX k f = pow X k * f
  | 0, f => by simp [shiftX]
  | k + 1, f => by
    calc shiftX (k + 1) f
        = shiftX 1 (shiftX k f) := by rw [shiftX_add_exp 1 k f, Nat.add_comm]
      _ = X * shiftX k f := (X_mul_eq_shiftX_one _).symm
      _ = X * (pow X k * f) := by rw [shiftX_eq_pow_X_mul k f]
      _ = (X * pow X k) * f := (mul_assoc _ _ _).symm
      _ = pow X (k + 1) * f := rfl

/-! ## 3. Degree, Monicity, Shells, and Integral-Domain Property -/

/-- Natural degree `natDeg f := f.coeffs.length - 1` (`0` on `0`). -/
def natDeg (f : F2Poly) : Nat :=
  f.coeffs.length - 1

/-- Every nonzero polynomial over `𝔽₂` is monic. -/
def isMonic (f : F2Poly) : Bool :=
  f != 0

/-- Membership in `𝒫_{< d}` (`deg f < d`, with `𝒫_{< 0} = {0}`). -/
def degLt (d : Nat) (f : F2Poly) : Prop :=
  f.coeffs.length ≤ d

/-- Membership in the monic shell `ℳ_m` (`deg f = m` and `f ≠ 0`). -/
def inMonicShell (m : Nat) (f : F2Poly) : Prop :=
  f.coeffs.length = m + 1

@[simp] theorem natDeg_zero : natDeg 0 = 0 := rfl
@[simp] theorem natDeg_one  : natDeg 1 = 0 := rfl
@[simp] theorem natDeg_X    : natDeg X = 1 := rfl

theorem coeff_natDeg_eq_true {f : F2Poly} (hf : f ≠ 0) :
    coeff f (natDeg f) = true := by
  have hne : trimFalse f.coeffs ≠ [] := by
    rw [f.valid]; exact (ne_zero_iff_coeffs_ne_nil f).mp hf
  have h := trimFalse_last_true f.coeffs hne
  rw [f.valid] at h
  exact h

theorem coeff_eq_false_of_gt_natDeg (f : F2Poly) {n : Nat}
    (hn : f.coeffs.length ≤ n) : coeff f n = false := by
  have h := listCoeff_eq_false_of_ge_trimLength f.coeffs n
  rw [f.valid] at h
  exact h hn

theorem length_le_of_coeff_false (f : F2Poly) (d : Nat)
    (h : ∀ n : Nat, d ≤ n → coeff f n = false) : f.coeffs.length ≤ d := by
  by_cases hf : f = 0
  · rw [hf]; exact Nat.zero_le d
  · have htrue := coeff_natDeg_eq_true hf
    by_cases hle : f.coeffs.length ≤ d
    · exact hle
    · have hge : d ≤ natDeg f := by unfold natDeg; omega
      rw [h (natDeg f) hge] at htrue
      cases htrue

theorem length_eq_succ_of_lead (f : F2Poly) (d : Nat)
    (hlead : coeff f d = true)
    (htop : ∀ n : Nat, d < n → coeff f n = false) :
    f.coeffs.length = d + 1 := by
  have hle : f.coeffs.length ≤ d + 1 :=
    length_le_of_coeff_false f (d + 1) (fun n hn => htop n (by omega))
  by_cases hlt : f.coeffs.length ≤ d
  · rw [coeff_eq_false_of_gt_natDeg f hlt] at hlead
    cases hlead
  · omega

theorem natDeg_eq_of_length {f : F2Poly} {d : Nat} (h : f.coeffs.length = d + 1) :
    natDeg f = d := by
  unfold natDeg; omega

theorem length_eq_natDeg_succ {f : F2Poly} (hf : f ≠ 0) :
    f.coeffs.length = natDeg f + 1 := by
  cases hc : f.coeffs with
  | nil => exact absurd (F2Poly.ext hc) hf
  | cons _ _ => unfold natDeg; rw [hc]; simp

theorem eq_one_of_ne_zero_natDeg_zero {f : F2Poly} (hf : f ≠ 0) (hd : natDeg f = 0) :
    f = 1 := by
  have hlen : f.coeffs.length = 1 := by rw [length_eq_natDeg_succ hf, hd]
  have h0 : coeff f 0 = true := by rw [← hd]; exact coeff_natDeg_eq_true hf
  apply ext_coeff; intro n
  cases n with
  | zero => exact h0
  | succ m =>
    rw [coeff_eq_false_of_gt_natDeg f (by omega : f.coeffs.length ≤ m + 1)]
    rfl

theorem degLt_add {d : Nat} {f g : F2Poly} (hf : degLt d f) (hg : degLt d g) :
    degLt d (f + g) := by
  apply length_le_of_coeff_false
  intro n hn
  rw [coeff_add, coeff_eq_false_of_gt_natDeg f (by unfold degLt at hf; omega),
      coeff_eq_false_of_gt_natDeg g (by unfold degLt at hg; omega)]
  rfl

theorem length_add_le (f g : F2Poly) :
    (f + g).coeffs.length ≤ Nat.max f.coeffs.length g.coeffs.length :=
  degLt_add (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem degLt_of_inMonicShell_add {m : Nat} {x y : F2Poly}
    (hx : inMonicShell m x) (hy : inMonicShell m y) : degLt m (x + y) := by
  have hne_x : x ≠ 0 := by intro h; rw [h] at hx; cases hx
  have hne_y : y ≠ 0 := by intro h; rw [h] at hy; cases hy
  have hdx : natDeg x = m := natDeg_eq_of_length hx
  have hdy : natDeg y = m := natDeg_eq_of_length hy
  apply length_le_of_coeff_false
  intro n hn
  by_cases heq : n = m
  · subst heq
    rw [coeff_add]
    have cx : coeff x n = true := by rw [← hdx]; exact coeff_natDeg_eq_true hne_x
    have cy : coeff y n = true := by rw [← hdy]; exact coeff_natDeg_eq_true hne_y
    rw [cx, cy]; rfl
  · have hgt : m + 1 ≤ n := by omega
    rw [coeff_add,
        coeff_eq_false_of_gt_natDeg x (by rw [hx]; exact hgt),
        coeff_eq_false_of_gt_natDeg y (by rw [hy]; exact hgt)]
    rfl

private theorem listMul_top_zero : ∀ (xs ys : List Bool) (d₁ d₂ n : Nat),
    (∀ i, d₁ < i → listCoeff xs i = false) →
    (∀ j, d₂ < j → listCoeff ys j = false) →
    d₁ + d₂ < n →
    listCoeff (listMul xs ys) n = false
  | [], _, _, _, _, _, _, _ => rfl
  | b :: tl, ys, 0, d₂, n, hx, hy, hn => by
    have htl : ∀ i, listCoeff tl i = false := fun i => hx (i + 1) (by omega)
    have hzero_tl : ∀ k, listCoeff (listMul tl ys) k = false := by
      intro k
      rw [listMul_left_congr tl [] ys (fun i => by rw [htl i]; rfl)]
      rfl
    cases n with
    | zero => omega
    | succ m =>
      rw [listCoeff_listMul_cons_succ, hzero_tl m, hy (m + 1) (by omega)]
      cases b <;> rfl
  | b :: tl, ys, d₁ + 1, d₂, n, hx, hy, hn => by
    cases n with
    | zero => omega
    | succ m =>
      rw [listCoeff_listMul_cons_succ]
      have ih := listMul_top_zero tl ys d₁ d₂ m (fun i hi => hx (i + 1) (by omega)) hy (by omega)
      rw [ih, hy (m + 1) (by omega)]
      cases b <;> rfl

private theorem listMul_lead_coeff : ∀ (xs ys : List Bool) (d₁ d₂ : Nat),
    listCoeff xs d₁ = true →
    (∀ i, d₁ < i → listCoeff xs i = false) →
    listCoeff ys d₂ = true →
    (∀ j, d₂ < j → listCoeff ys j = false) →
    listCoeff (listMul xs ys) (d₁ + d₂) = true
  | [], _, d₁, _, hx0, _, _, _ => by cases hx0
  | b :: tl, ys, 0, d₂, hx0, hx, hy0, _ => by
    simp only [Nat.zero_add]
    have hb : b = true := hx0
    subst hb
    have htl : ∀ i, listCoeff tl i = false := fun i => hx (i + 1) (by omega)
    have hzero_tl : ∀ k, listCoeff (listMul tl ys) k = false := by
      intro k
      rw [listMul_left_congr tl [] ys (fun i => by rw [htl i]; rfl)]
      rfl
    cases d₂ with
    | zero => rw [listCoeff_listMul_cons_zero]; simp [hy0]
    | succ m => rw [listCoeff_listMul_cons_succ]; simp [hy0, hzero_tl m]
  | b :: tl, ys, d₁ + 1, d₂, hx0, hx, hy0, hy => by
    have hadd : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    rw [hadd, listCoeff_listMul_cons_succ]
    have ih := listMul_lead_coeff tl ys d₁ d₂ hx0 (fun i hi => hx (i + 1) (by omega)) hy0 hy
    rw [ih, hy (d₁ + d₂ + 1) (by omega)]
    cases b <;> rfl

/-- Exact length / degree additivity and integral-domain property on `𝔽₂[T]`. -/
theorem mul_length_and_ne_zero {f g : F2Poly} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeffs.length = natDeg f + natDeg g + 1 ∧ f * g ≠ 0 ∧
    natDeg (f * g) = natDeg f + natDeg g := by
  have hlen_f := length_eq_natDeg_succ hf
  have hlen_g := length_eq_natDeg_succ hg
  have hlead : coeff (f * g) (natDeg f + natDeg g) = true := by
    change coeff (ofList (listMul f.coeffs g.coeffs)) _ = true
    rw [coeff_ofList]
    exact listMul_lead_coeff f.coeffs g.coeffs (natDeg f) (natDeg g)
      (coeff_natDeg_eq_true hf)
      (fun i hi => coeff_eq_false_of_gt_natDeg f (by omega))
      (coeff_natDeg_eq_true hg)
      (fun j hj => coeff_eq_false_of_gt_natDeg g (by omega))
  have htop : ∀ n, natDeg f + natDeg g < n → coeff (f * g) n = false := by
    intro n hn
    change coeff (ofList (listMul f.coeffs g.coeffs)) n = false
    rw [coeff_ofList]
    exact listMul_top_zero f.coeffs g.coeffs (natDeg f) (natDeg g) n
      (fun i hi => coeff_eq_false_of_gt_natDeg f (by omega))
      (fun j hj => coeff_eq_false_of_gt_natDeg g (by omega))
      hn
  have hlen := length_eq_succ_of_lead (f * g) (natDeg f + natDeg g) hlead htop
  have hne : f * g ≠ 0 := by intro hz; rw [hz] at hlen; cases hlen
  exact ⟨hlen, hne, natDeg_eq_of_length hlen⟩

theorem mul_ne_zero {f g : F2Poly} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 :=
  (mul_length_and_ne_zero hf hg).2.1

theorem natDeg_mul {f g : F2Poly} (hf : f ≠ 0) (hg : g ≠ 0) :
    natDeg (f * g) = natDeg f + natDeg g :=
  (mul_length_and_ne_zero hf hg).2.2

theorem mul_eq_zero {f g : F2Poly} (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · by_cases hg : g = 0
    · exact Or.inr hg
    · exact absurd h (mul_ne_zero hf hg)

theorem mul_left_cancel {c a b : F2Poly} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  have h0 : c * (a + b) = 0 := by
    rw [left_distrib, h, add_self_eq_zero]
  cases mul_eq_zero h0 with
  | inl hcz => exact absurd hcz hc
  | inr hab => exact (eq_iff_add_eq_zero a b).mpr hab

theorem mul_right_cancel {c a b : F2Poly} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  apply mul_left_cancel hc
  rw [mul_comm c a, mul_comm c b, h]

theorem pow_ne_zero {f : F2Poly} (hf : f ≠ 0) : ∀ n : Nat, pow f n ≠ 0
  | 0 => one_ne_zero
  | n + 1 => mul_ne_zero hf (pow_ne_zero hf n)

theorem natDeg_pow {f : F2Poly} (hf : f ≠ 0) : ∀ n : Nat, natDeg (pow f n) = n * natDeg f
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, natDeg_mul hf (pow_ne_zero hf n), natDeg_pow hf n, Nat.succ_mul, Nat.add_comm]

theorem pow_X_ne_zero (k : Nat) : pow X k ≠ 0 := pow_ne_zero X_ne_zero k

theorem natDeg_pow_X (k : Nat) : natDeg (pow X k) = k := by
  rw [natDeg_pow X_ne_zero k, natDeg_X, Nat.mul_one]

theorem natDeg_shiftX {f : F2Poly} (hf : f ≠ 0) (k : Nat) :
    natDeg (shiftX k f) = k + natDeg f := by
  rw [shiftX_eq_pow_X_mul, natDeg_mul (pow_X_ne_zero k) hf, natDeg_pow_X]

/-! ## 4. Euclidean Division, Divisibility, Extended GCD (Bézout), and Modular Inverse -/

/-- Fuel-bounded Euclidean division `a = b * q + r` over `𝔽₂[T]`. -/
def divModAux : Nat → F2Poly → F2Poly → F2Poly × F2Poly
  | 0, r, _ => (0, r)
  | fuel + 1, r, b =>
    if b = 0 then (0, r)
    else if r.coeffs.length < b.coeffs.length then (0, r)
    else
      let sh := r.coeffs.length - b.coeffs.length
      let qStep := pow X sh
      let r' := r + shiftX sh b
      let qr := divModAux fuel r' b
      (qStep + qr.1, qr.2)

def divMod (a b : F2Poly) : F2Poly × F2Poly :=
  divModAux a.coeffs.length a b

def div (a b : F2Poly) : F2Poly := (divMod a b).1
def mod (a b : F2Poly) : F2Poly := (divMod a b).2
def dvd (b a : F2Poly) : Prop   := ∃ q : F2Poly, a = b * q

private theorem shiftX_cancel_top {r b : F2Poly} (hb : b ≠ 0)
    (hge : b.coeffs.length ≤ r.coeffs.length) :
    (r + shiftX (r.coeffs.length - b.coeffs.length) b).coeffs.length < r.coeffs.length := by
  have hbl := length_eq_natDeg_succ hb
  have hr : r ≠ 0 := by
    intro hz
    have hrl0 : r.coeffs.length = 0 := by rw [hz]; rfl
    omega
  have hrl := length_eq_natDeg_succ hr
  have hsh : (r.coeffs.length - b.coeffs.length) + natDeg b = natDeg r := by omega
  have hlen_le : (r + shiftX (r.coeffs.length - b.coeffs.length) b).coeffs.length ≤ natDeg r := by
    apply length_le_of_coeff_false
    intro n hn
    rw [coeff_add]
    by_cases heq : n = natDeg r
    · subst heq
      rw [coeff_natDeg_eq_true hr, coeff_shiftX]
      have hnot : ¬ (natDeg r < r.coeffs.length - b.coeffs.length) := by omega
      have hsub : natDeg r - (r.coeffs.length - b.coeffs.length) = natDeg b := by omega
      simp [hnot, hsub, coeff_natDeg_eq_true hb]
    · have hgt_r : r.coeffs.length ≤ n := by omega
      rw [coeff_eq_false_of_gt_natDeg r hgt_r, coeff_shiftX]
      by_cases hlt : n < r.coeffs.length - b.coeffs.length
      · simp [hlt]
      · have hgt_b : b.coeffs.length ≤ n - (r.coeffs.length - b.coeffs.length) := by omega
        simp [hlt, coeff_eq_false_of_gt_natDeg b hgt_b]
  omega

private theorem divModAux_spec : ∀ (fuel : Nat) (r b : F2Poly),
    b ≠ 0 → r.coeffs.length ≤ fuel →
    r = b * (divModAux fuel r b).1 + (divModAux fuel r b).2 ∧
    (divModAux fuel r b).2.coeffs.length < b.coeffs.length
  | 0, r, b, hb, hfuel => by
    have hr0 : r.coeffs.length = 0 := by omega
    have hbl := length_eq_natDeg_succ hb
    dsimp only [divModAux]
    rw [mul_zero, zero_add]
    exact ⟨rfl, by omega⟩
  | fuel + 1, r, b, hb, hfuel => by
    simp only [divModAux, hb, ↓reduceIte]
    split
    · next hlt =>
      rw [mul_zero, zero_add]
      exact ⟨rfl, hlt⟩
    · next hge =>
      have hle : b.coeffs.length ≤ r.coeffs.length := by omega
      have hlt_step := shiftX_cancel_top hb hle
      have hfuel' : (r + shiftX (r.coeffs.length - b.coeffs.length) b).coeffs.length ≤ fuel := by
        omega
      have ih := divModAux_spec fuel (r + shiftX (r.coeffs.length - b.coeffs.length) b) b hb hfuel'
      refine ⟨?_, ih.2⟩
      rw [left_distrib]
      have hsh_mul : b * pow X (r.coeffs.length - b.coeffs.length) =
          shiftX (r.coeffs.length - b.coeffs.length) b := by
        rw [mul_comm, ← shiftX_eq_pow_X_mul]
      rw [hsh_mul, add_assoc]
      have heq := ih.1
      have hr_eq : r = shiftX (r.coeffs.length - b.coeffs.length) b +
          (r + shiftX (r.coeffs.length - b.coeffs.length) b) := by
        rw [add_comm r, add_cancel_left]
      rw [← heq]
      exact hr_eq

theorem div_add_mod (a b : F2Poly) (hb : b ≠ 0) :
    a = b * div a b + mod a b :=
  (divModAux_spec a.coeffs.length a b hb (Nat.le_refl _)).1

theorem mod_length_lt (a : F2Poly) {b : F2Poly} (hb : b ≠ 0) :
    (mod a b).coeffs.length < b.coeffs.length :=
  (divModAux_spec a.coeffs.length a b hb (Nat.le_refl _)).2

theorem divMod_unique {b q₁ r₁ q₂ r₂ : F2Poly} (hb : b ≠ 0)
    (h1 : r₁.coeffs.length < b.coeffs.length)
    (h2 : r₂.coeffs.length < b.coeffs.length)
    (heq : b * q₁ + r₁ = b * q₂ + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hdiff : b * (q₁ + q₂) = r₁ + r₂ := by
    rw [left_distrib]
    apply ext_coeff; intro n
    have hc := congrArg (fun p => coeff p n) heq
    simp only [coeff_add] at hc ⊢
    revert hc
    cases coeff (b * q₁) n <;> cases coeff (b * q₂) n <;>
      cases coeff r₁ n <;> cases coeff r₂ n <;> intro hc <;> first | rfl | cases hc
  have hq : q₁ + q₂ = 0 := by
    by_cases hqz : q₁ + q₂ = 0
    · exact hqz
    · have hmul_len := (mul_length_and_ne_zero hb hqz).1
      have hbl := length_eq_natDeg_succ hb
      have hsum_len := length_add_le r₁ r₂
      rw [hdiff] at hmul_len
      have hmax : Nat.max r₁.coeffs.length r₂.coeffs.length < b.coeffs.length :=
        Nat.max_lt.mpr ⟨h1, h2⟩
      omega
  have hq_eq : q₁ = q₂ := (eq_iff_add_eq_zero q₁ q₂).mpr hq
  subst hq_eq
  rw [add_self_eq_zero, mul_zero] at hdiff
  exact ⟨rfl, (eq_iff_add_eq_zero r₁ r₂).mpr hdiff.symm⟩

theorem dvd_refl (a : F2Poly) : dvd a a := ⟨1, (mul_one a).symm⟩
theorem dvd_zero (a : F2Poly) : dvd a 0 := ⟨0, (mul_zero a).symm⟩
theorem one_dvd (a : F2Poly) : dvd 1 a := ⟨a, (one_mul a).symm⟩

theorem dvd_trans {a b c : F2Poly} (h1 : dvd a b) (h2 : dvd b c) : dvd a c := by
  rcases h1 with ⟨q₁, rfl⟩
  rcases h2 with ⟨q₂, rfl⟩
  exact ⟨q₁ * q₂, mul_assoc a q₁ q₂⟩

theorem dvd_add {m a b : F2Poly} (ha : dvd m a) (hb : dvd m b) : dvd m (a + b) := by
  rcases ha with ⟨q₁, rfl⟩
  rcases hb with ⟨q₂, rfl⟩
  exact ⟨q₁ + q₂, (left_distrib m q₁ q₂).symm⟩

theorem dvd_mul_right {m a : F2Poly} (ha : dvd m a) (b : F2Poly) : dvd m (a * b) := by
  rcases ha with ⟨q, rfl⟩
  exact ⟨q * b, mul_assoc m q b⟩

theorem dvd_mul_left {m b : F2Poly} (a : F2Poly) (hb : dvd m b) : dvd m (a * b) := by
  rw [mul_comm]; exact dvd_mul_right hb a

theorem dvd_iff_mod_eq_zero {b : F2Poly} (hb : b ≠ 0) (a : F2Poly) :
    dvd b a ↔ mod a b = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    have h1 := div_add_mod (b * q) b hb
    have h2 : b * q = b * q + 0 := (add_zero _).symm
    have h0len : (0 : F2Poly).coeffs.length < b.coeffs.length := by
      rw [length_eq_natDeg_succ hb]; simp
    exact (divMod_unique hb (mod_length_lt (b * q) hb) h0len (h1.symm.trans h2)).2
  · intro hm
    have h1 := div_add_mod a b hb
    rw [hm, add_zero] at h1
    exact ⟨div a b, h1⟩

theorem div_mul_cancel {b a : F2Poly} (hb : b ≠ 0) (hd : dvd b a) :
    b * div a b = a := by
  have hm := (dvd_iff_mod_eq_zero hb a).mp hd
  have h1 := div_add_mod a b hb
  rw [hm, add_zero] at h1
  exact h1.symm

theorem natDeg_le_of_dvd {a b : F2Poly} (hb : b ≠ 0) (hd : dvd a b) :
    natDeg a ≤ natDeg b := by
  rcases hd with ⟨q, rfl⟩
  have ha : a ≠ 0 := by intro hz; rw [hz, zero_mul] at hb; exact hb rfl
  have hq : q ≠ 0 := by intro hz; rw [hz, mul_zero] at hb; exact hb rfl
  rw [natDeg_mul ha hq]
  omega

theorem eq_one_of_dvd_one {a : F2Poly} (hd : dvd a 1) : a = 1 := by
  have ha : a ≠ 0 := by rintro rfl; rcases hd with ⟨q, h⟩; rw [zero_mul] at h; exact one_ne_zero h
  have hdeg : natDeg a ≤ 0 := by
    have h := natDeg_le_of_dvd one_ne_zero hd
    simpa using h
  exact eq_one_of_ne_zero_natDeg_zero ha (by omega)

/-- Fuel-bounded Extended Euclidean Algorithm returning `(g, u, v)` with `u * a + v * b = g`. -/
def extGcdAux : Nat → F2Poly → F2Poly → F2Poly × F2Poly × F2Poly
  | 0, a, _ => (a, 1, 0)
  | fuel + 1, a, b =>
    if b = 0 then (a, 1, 0)
    else
      let q := div a b
      let r := mod a b
      let res := extGcdAux fuel b r
      (res.1, res.2.2, res.2.1 + q * res.2.2)

def extGcd (a b : F2Poly) : F2Poly × F2Poly × F2Poly :=
  extGcdAux b.coeffs.length a b

def gcd (a b : F2Poly) : F2Poly := (extGcd a b).1
def coprime (a b : F2Poly) : Prop := gcd a b = 1
def modInv (x M : F2Poly) : F2Poly := mod (extGcd x M).2.1 M

private theorem extGcdAux_spec : ∀ (fuel : Nat) (a b : F2Poly),
    b.coeffs.length ≤ fuel →
    (extGcdAux fuel a b).2.1 * a + (extGcdAux fuel a b).2.2 * b = (extGcdAux fuel a b).1 ∧
    dvd (extGcdAux fuel a b).1 a ∧ dvd (extGcdAux fuel a b).1 b ∧
    ((a ≠ 0 ∨ b ≠ 0) → (extGcdAux fuel a b).1 ≠ 0)
  | 0, a, b, hfuel => by
    have hb0 : b = 0 := (eq_zero_iff_coeffs_nil b).mpr (List.eq_nil_of_length_eq_zero (by omega))
    subst hb0
    dsimp only [extGcdAux]
    rw [one_mul, zero_mul, add_zero]
    exact ⟨rfl, dvd_refl a, dvd_zero a, fun h => by cases h with | inl ha => exact ha | inr hb => exact absurd rfl hb⟩
  | fuel + 1, a, b, _ => by
    by_cases hb : b = 0
    · subst hb
      dsimp only [extGcdAux]
      simp only [↓reduceIte]
      rw [one_mul, zero_mul, add_zero]
      exact ⟨rfl, dvd_refl a, dvd_zero a, fun h => by cases h with | inl ha => exact ha | inr hbn => exact absurd rfl hbn⟩
    · simp only [extGcdAux, hb, ↓reduceIte]
      have hlen_r : (mod a b).coeffs.length ≤ fuel := by
        have hlt := mod_length_lt a hb; omega
      rcases extGcdAux_spec fuel b (mod a b) hlen_r with ⟨hbez, hdb, hdr, hne⟩
      have hdiv := div_add_mod a b hb
      have hr_eq : mod a b = a + b * div a b := by
        calc mod a b
            = b * div a b + (b * div a b + mod a b) := (add_cancel_left _ _).symm
          _ = b * div a b + a := by rw [← hdiv]
          _ = a + b * div a b := add_comm _ _
      have hbez' : (extGcdAux fuel b (mod a b)).2.2 * a +
          ((extGcdAux fuel b (mod a b)).2.1 + div a b * (extGcdAux fuel b (mod a b)).2.2) * b =
          (extGcdAux fuel b (mod a b)).1 := by
        let u' := (extGcdAux fuel b (mod a b)).2.1
        let v' := (extGcdAux fuel b (mod a b)).2.2
        calc v' * a + (u' + div a b * v') * b
            = v' * a + (u' * b + (div a b * v') * b) := by rw [right_distrib]
          _ = u' * b + (v' * a + v' * (b * div a b)) := by
              have hm : (div a b * v') * b = v' * (b * div a b) := by
                rw [mul_comm (div a b) v', mul_assoc, mul_comm (div a b) b]
              rw [hm]
              apply ext_coeff; intro n; simp only [coeff_add]
              cases coeff (v' * a) n <;> cases coeff (u' * b) n <;>
                cases coeff (v' * (b * div a b)) n <;> rfl
          _ = u' * b + v' * (a + b * div a b) := by rw [← left_distrib]
          _ = u' * b + v' * mod a b := by rw [← hr_eq]
          _ = (extGcdAux fuel b (mod a b)).1 := hbez
      have hda : dvd (extGcdAux fuel b (mod a b)).1 a := by
        have hda_sum : dvd (extGcdAux fuel b (mod a b)).1 (b * div a b + mod a b) :=
          dvd_add (dvd_mul_right hdb (div a b)) hdr
        rw [← hdiv] at hda_sum
        exact hda_sum
      exact ⟨hbez', hda, hdb, fun _ => hne (Or.inl hb)⟩

theorem gcd_bezout (a b : F2Poly) :
    (extGcd a b).2.1 * a + (extGcd a b).2.2 * b = gcd a b :=
  (extGcdAux_spec b.coeffs.length a b (Nat.le_refl _)).1

theorem gcd_dvd_left (a b : F2Poly) : dvd (gcd a b) a :=
  (extGcdAux_spec b.coeffs.length a b (Nat.le_refl _)).2.1

theorem gcd_dvd_right (a b : F2Poly) : dvd (gcd a b) b :=
  (extGcdAux_spec b.coeffs.length a b (Nat.le_refl _)).2.2.1

theorem gcd_ne_zero {a b : F2Poly} (h : a ≠ 0 ∨ b ≠ 0) : gcd a b ≠ 0 :=
  (extGcdAux_spec b.coeffs.length a b (Nat.le_refl _)).2.2.2 h

theorem dvd_gcd {c a b : F2Poly} (ha : dvd c a) (hb : dvd c b) : dvd c (gcd a b) := by
  rw [← gcd_bezout a b]
  exact dvd_add (dvd_mul_left _ ha) (dvd_mul_left _ hb)

theorem gcd_comm (a b : F2Poly) : gcd a b = gcd b a := by
  by_cases hz : a = 0 ∧ b = 0
  · rcases hz with ⟨rfl, rfl⟩; rfl
  · have hor : a ≠ 0 ∨ b ≠ 0 := by
      by_cases ha : a = 0
      · exact Or.inr (fun hb => hz ⟨ha, hb⟩)
      · exact Or.inl ha
    have h1 : dvd (gcd a b) (gcd b a) := dvd_gcd (gcd_dvd_right a b) (gcd_dvd_left a b)
    have h2 : dvd (gcd b a) (gcd a b) := dvd_gcd (gcd_dvd_right b a) (gcd_dvd_left b a)
    rcases h1 with ⟨q₁, hq1⟩
    rcases h2 with ⟨q₂, hq2⟩
    have hmul : gcd a b * 1 = gcd a b * (q₁ * q₂) := by
      rw [mul_one, ← mul_assoc, ← hq1, ← hq2]
    have hq12 : q₁ * q₂ = 1 := (mul_left_cancel (gcd_ne_zero hor) hmul).symm
    have hq1_one : q₁ = 1 := eq_one_of_dvd_one ⟨q₂, hq12.symm⟩
    rw [hq1_one, mul_one] at hq1
    exact hq1.symm

theorem coprime_comm {a b : F2Poly} (h : coprime a b) : coprime b a := by
  unfold coprime at h ⊢; rw [gcd_comm]; exact h

/-- Euclid's Lemma over `𝔽₂[T]`: if `gcd(a, m) = 1` and `m ∣ a * b`, then `m ∣ b`. -/
theorem Euclid_dvd_of_coprime {m a b : F2Poly} (hcop : coprime a m) (hd : dvd m (a * b)) :
    dvd m b := by
  have hbez := gcd_bezout a m
  rw [hcop] at hbez
  let u := (extGcd a m).2.1
  let v := (extGcd a m).2.2
  have hb : b = u * (a * b) + m * (v * b) := by
    calc b = 1 * b := (one_mul b).symm
      _ = (u * a + v * m) * b := by rw [hbez]
      _ = (u * a) * b + (v * m) * b := right_distrib _ _ _
      _ = u * (a * b) + m * (v * b) := by
          rw [mul_assoc u a b, mul_comm v m, mul_assoc m v b]
  rw [hb]
  exact dvd_add (dvd_mul_left u hd) ⟨v * b, rfl⟩

theorem coprime_mul_left {a b m : F2Poly} (ha : coprime a m) (hb : coprime b m) :
    coprime (a * b) m := by
  apply eq_one_of_dvd_one
  have hd_ab : dvd (gcd (a * b) m) (a * b) := gcd_dvd_left (a * b) m
  have hd_m  : dvd (gcd (a * b) m) m       := gcd_dvd_right (a * b) m
  have hcop_a : coprime a (gcd (a * b) m) := by
    apply eq_one_of_dvd_one
    exact dvd_trans (dvd_gcd (gcd_dvd_left a _) (dvd_trans (gcd_dvd_right a _) hd_m))
                    (by rw [ha]; exact dvd_refl 1)
  have hd_b : dvd (gcd (a * b) m) b := Euclid_dvd_of_coprime hcop_a hd_ab
  exact dvd_trans (dvd_gcd hd_b hd_m) (by rw [hb]; exact dvd_refl 1)

theorem coprime_pow_left {a m : F2Poly} (ha : coprime a m) : ∀ n : Nat, coprime (pow a n) m
  | 0 => eq_one_of_dvd_one (gcd_dvd_left 1 m)
  | n + 1 => coprime_mul_left ha (coprime_pow_left ha n)

/-- Correctness of `modInv x M`: `M ∣ (x * modInv x M + 1)` whenever `gcd(x, M) = 1` and `M ≠ 0`. -/
theorem modInv_spec {x M : F2Poly} (hM : M ≠ 0) (hcop : coprime x M) :
    dvd M (x * modInv x M + 1) := by
  have hbez := gcd_bezout x M
  rw [hcop] at hbez
  let u := (extGcd x M).2.1
  let v := (extGcd x M).2.2
  have hu := div_add_mod u M hM
  change dvd M (x * mod u M + 1)
  have hid : x * mod u M + 1 = M * (x * div u M + v) := by
    calc x * mod u M + 1
        = x * (u + M * div u M) + (u * x + v * M) := by
            rw [← hbez]
            have hmod : mod u M = u + M * div u M := by
              calc mod u M = M * div u M + (M * div u M + mod u M) := (add_cancel_left _ _).symm
                _ = M * div u M + u := by rw [← hu]
                _ = u + M * div u M := add_comm _ _
            rw [hmod]
      _ = (x * u + x * (M * div u M)) + (x * u + M * v) := by
            rw [left_distrib, mul_comm u x, mul_comm v M]
      _ = x * (M * div u M) + M * v := by
            apply ext_coeff; intro n; simp only [coeff_add]
            cases coeff (x * u) n <;> cases coeff (x * (M * div u M)) n <;>
              cases coeff (M * v) n <;> rfl
      _ = M * (x * div u M + v) := by
            rw [left_distrib, ← mul_assoc x M, mul_comm x M, mul_assoc M x]
  exact ⟨x * div u M + v, hid⟩

/-! ## 5. Section 2 (Lemma 2.2): 4-Point Reciprocal Decoupling & 7-Branch Classification -/

/-- Predicate that every nontrivial divisor of `M` has degree `≥ m`
(satisfied uniformly by `Q₀^2`, `q₁ q₂`, and `M ∈ 𝒫_{2m}`). -/
def HasMinFactorDeg (m : Nat) (M : F2Poly) : Prop :=
  ∀ p : F2Poly, dvd p M → p ≠ 1 → m ≤ natDeg p

/-- Diagonal predicate on 4-tuples `(x₁, x₂, y₁, y₂)`. -/
def IsDiagonal4 (x₁ x₂ y₁ y₂ : F2Poly) : Prop :=
  (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁)

/-- All 7 nonzero `𝔽₂`-linear combinations of `(u, δ, h)` are nonzero. -/
def LinIndep3 (u d h : F2Poly) : Prop :=
  u ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ (u + d) ≠ 0 ∧ (u + h) ≠ 0 ∧ (d + h) ≠ 0 ∧ (u + d + h) ≠ 0

theorem coprime_of_nonzero_degLt {m : Nat} {M f : F2Poly}
    (_hM0 : M ≠ 0) (hmin : HasMinFactorDeg m M) (hf0 : f ≠ 0) (hdeg : degLt m f) :
    coprime f M := by
  unfold coprime
  by_cases hg : gcd f M = 1
  · exact hg
  · have hm_le : m ≤ natDeg (gcd f M) := hmin (gcd f M) (gcd_dvd_right f M) hg
    have hf_le : natDeg (gcd f M) ≤ natDeg f := natDeg_le_of_dvd hf0 (gcd_dvd_left f M)
    have hlen := length_eq_natDeg_succ hf0
    unfold degLt at hdeg
    omega

theorem not_dvd_of_coprime_ne_zero {M f : F2Poly}
    (hMdeg : 1 ≤ natDeg M) (_hf0 : f ≠ 0) (hcop : coprime f M) : ¬ dvd M f := by
  intro hd
  have hd_gcd : dvd M (gcd f M) := dvd_gcd hd (dvd_refl M)
  rw [hcop] at hd_gcd
  have hM1 : M = 1 := eq_one_of_dvd_one hd_gcd
  rw [hM1] at hMdeg
  simp at hMdeg

/-- **Lemma 2.2(i) (Characteristic-2 Linear Cross-Term Annihilation Identity):** -/
theorem char2_decoupled_ring_identity (x₁ x₂ y₁ y₂ : F2Poly) :
    let u := x₁ + x₂
    let d := x₁ + x₂ + y₁ + y₂
    let h := x₁ + y₁
    (x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ =
      d * pow x₁ 2 + u * h * (u + d + h) := by
  dsimp only
  let u := x₁ + x₂
  let h := x₁ + y₁
  let w := x₁ + y₂
  have hx₂ : x₂ = x₁ + u := by
    apply ext_coeff; intro n; simp only [u, coeff_add]
    cases coeff x₁ n <;> cases coeff x₂ n <;> rfl
  have hy₁ : y₁ = x₁ + h := by
    apply ext_coeff; intro n; simp only [h, coeff_add]
    cases coeff x₁ n <;> cases coeff y₁ n <;> rfl
  have hy₂ : y₂ = x₁ + w := by
    apply ext_coeff; intro n; simp only [w, coeff_add]
    cases coeff x₁ n <;> cases coeff y₂ n <;> rfl
  have hy12 : y₁ + y₂ = h + w := by
    apply ext_coeff; intro n; simp only [h, w, coeff_add]
    cases coeff x₁ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
  have hd_eq : x₁ + x₂ + y₁ + y₂ = u + (h + w) := by
    apply ext_coeff; intro n; simp only [u, h, w, coeff_add]
    cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
  have hudh : (x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁) = w := by
    apply ext_coeff; intro n; simp only [w, coeff_add]
    cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
  rw [hudh, hd_eq, pow_two]
  change u * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂ = (u + (h + w)) * (x₁ * x₁) + u * h * w
  rw [hy12, hy₁, hy₂, hx₂]
  have hp1 : (x₁ + h) * (x₁ + w) = (x₁ * x₁ + (h + w) * x₁) + h * w := by
    rw [left_distrib (x₁ + h) x₁ w, right_distrib x₁ h x₁, right_distrib x₁ h w,
        mul_comm x₁ w, right_distrib h w x₁]
    apply ext_coeff; intro n; simp only [coeff_add]
    cases coeff (x₁ * x₁) n <;> cases coeff (h * x₁) n <;>
      cases coeff (w * x₁) n <;> cases coeff (h * w) n <;> rfl
  have hp2 : x₁ * (x₁ + u) = x₁ * x₁ + u * x₁ := by
    rw [left_distrib, mul_comm x₁ u]
  rw [mul_assoc u (x₁ + h) (x₁ + w), hp1, left_distrib u _ (h * w), left_distrib u (x₁ * x₁),
      ← mul_assoc u (h + w) x₁, ← mul_assoc u h w]
  rw [mul_assoc (h + w) x₁ (x₁ + u), hp2, left_distrib (h + w), ← mul_assoc (h + w) u x₁,
      mul_comm (h + w) u, right_distrib u (h + w) (x₁ * x₁)]
  apply ext_coeff; intro n; simp only [coeff_add]
  cases coeff (u * (x₁ * x₁)) n <;> cases coeff ((u * (h + w)) * x₁) n <;>
    cases coeff ((u * h) * w) n <;> cases coeff ((h + w) * (x₁ * x₁)) n <;> rfl

/-- **Lemma 2.2(ii-a) (Exact Equivalence of 4-Point Reciprocal Collision and Decoupled Congruence):** -/
theorem four_reciprocal_congr_iff_decoupled_sq {M x₁ x₂ y₁ y₂ : F2Poly}
    (hM : 1 ≤ natDeg M)
    (hx₁ : coprime x₁ M) (hx₂ : coprime x₂ M)
    (hy₁ : coprime y₁ M) (hy₂ : coprime y₂ M) :
    dvd M (modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M) ↔
      let u := x₁ + x₂
      let d := x₁ + x₂ + y₁ + y₂
      let h := x₁ + y₁
      dvd M (d * pow x₁ 2 + u * h * (u + d + h)) := by
  dsimp only
  have hM0 : M ≠ 0 := by intro hz; rw [hz] at hM; simp at hM
  let i₁ := modInv x₁ M
  let i₂ := modInv x₂ M
  let j₁ := modInv y₁ M
  let j₂ := modInv y₂ M
  let P := x₁ * x₂ * y₁ * y₂
  have hcopP : coprime P M :=
    coprime_mul_left (coprime_mul_left (coprime_mul_left hx₁ hx₂) hy₁) hy₂
  have hdiff : dvd M (P * (i₁ + i₂ + j₁ + j₂) + ((x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂)) := by
    have h1 : dvd M ((x₁ * i₁ + 1) * (x₂ * y₁ * y₂)) := dvd_mul_right (modInv_spec hM0 hx₁) _
    have h2 : dvd M ((x₂ * i₂ + 1) * (x₁ * y₁ * y₂)) := dvd_mul_right (modInv_spec hM0 hx₂) _
    have h3 : dvd M ((y₁ * j₁ + 1) * (x₁ * x₂ * y₂)) := dvd_mul_right (modInv_spec hM0 hy₁) _
    have h4 : dvd M ((y₂ * j₂ + 1) * (x₁ * x₂ * y₁)) := dvd_mul_right (modInv_spec hM0 hy₂) _
    have hsum := dvd_add (dvd_add (dvd_add h1 h2) h3) h4
    have halg :
        (x₁ * i₁ + 1) * (x₂ * y₁ * y₂) + (x₂ * i₂ + 1) * (x₁ * y₁ * y₂) +
        (y₁ * j₁ + 1) * (x₁ * x₂ * y₂) + (y₂ * j₂ + 1) * (x₁ * x₂ * y₁) =
        P * (i₁ + i₂ + j₁ + j₂) + ((x₁ + x₂) * y₁ * y₂ + (y₁ + y₂) * x₁ * x₂) := by
      have t1 : (x₁ * i₁) * (x₂ * y₁ * y₂) = P * i₁ := by
        dsimp [P]
        calc (x₁ * i₁) * ((x₂ * y₁) * y₂)
            = (i₁ * x₁) * ((x₂ * y₁) * y₂) := by rw [mul_comm x₁ i₁]
          _ = i₁ * (x₁ * ((x₂ * y₁) * y₂)) := mul_assoc _ _ _
          _ = i₁ * ((x₁ * (x₂ * y₁)) * y₂) := by rw [← mul_assoc x₁ (x₂ * y₁) y₂]
          _ = i₁ * (((x₁ * x₂) * y₁) * y₂) := by rw [← mul_assoc x₁ x₂ y₁]
          _ = (((x₁ * x₂) * y₁) * y₂) * i₁ := mul_comm _ _
      have t2 : (x₂ * i₂) * (x₁ * y₁ * y₂) = P * i₂ := by
        dsimp [P]
        calc (x₂ * i₂) * ((x₁ * y₁) * y₂)
            = (i₂ * x₂) * ((x₁ * y₁) * y₂) := by rw [mul_comm x₂ i₂]
          _ = i₂ * (x₂ * ((x₁ * y₁) * y₂)) := mul_assoc _ _ _
          _ = i₂ * ((x₂ * (x₁ * y₁)) * y₂) := by rw [← mul_assoc x₂ (x₁ * y₁) y₂]
          _ = i₂ * (((x₂ * x₁) * y₁) * y₂) := by rw [← mul_assoc x₂ x₁ y₁]
          _ = i₂ * (((x₁ * x₂) * y₁) * y₂) := by rw [mul_comm x₂ x₁]
          _ = (((x₁ * x₂) * y₁) * y₂) * i₂ := mul_comm _ _
      have t3 : (y₁ * j₁) * (x₁ * x₂ * y₂) = P * j₁ := by
        dsimp [P]
        calc (y₁ * j₁) * ((x₁ * x₂) * y₂)
            = (j₁ * y₁) * ((x₁ * x₂) * y₂) := by rw [mul_comm y₁ j₁]
          _ = j₁ * (y₁ * ((x₁ * x₂) * y₂)) := mul_assoc _ _ _
          _ = j₁ * (((x₁ * x₂) * y₂) * y₁) := by rw [mul_comm y₁ ((x₁ * x₂) * y₂)]
          _ = j₁ * ((x₁ * x₂) * (y₂ * y₁)) := by rw [mul_assoc (x₁ * x₂) y₂ y₁]
          _ = j₁ * ((x₁ * x₂) * (y₁ * y₂)) := by rw [mul_comm y₂ y₁]
          _ = j₁ * (((x₁ * x₂) * y₁) * y₂) := by rw [← mul_assoc (x₁ * x₂) y₁ y₂]
          _ = (((x₁ * x₂) * y₁) * y₂) * j₁ := mul_comm _ _
      have t4 : (y₂ * j₂) * (x₁ * x₂ * y₁) = P * j₂ := by
        dsimp [P]
        calc (y₂ * j₂) * ((x₁ * x₂) * y₁)
            = (j₂ * y₂) * ((x₁ * x₂) * y₁) := by rw [mul_comm y₂ j₂]
          _ = j₂ * (y₂ * ((x₁ * x₂) * y₁)) := mul_assoc _ _ _
          _ = j₂ * (((x₁ * x₂) * y₁) * y₂) := by rw [mul_comm y₂ ((x₁ * x₂) * y₁)]
          _ = (((x₁ * x₂) * y₁) * y₂) * j₂ := mul_comm _ _
      simp only [right_distrib, left_distrib, one_mul, t1, t2, t3, t4]
      have s1 : y₁ * x₁ * x₂ = x₁ * x₂ * y₁ := by
        rw [mul_assoc y₁ x₁ x₂, mul_comm y₁ (x₁ * x₂)]
      have s2 : y₂ * x₁ * x₂ = x₁ * x₂ * y₂ := by
        rw [mul_assoc y₂ x₁ x₂, mul_comm y₂ (x₁ * x₂)]
      rw [s1, s2]
      apply ext_coeff; intro n; simp only [coeff_add]
      cases coeff (P * i₁) n <;> cases coeff (P * i₂) n <;>
        cases coeff (P * j₁) n <;> cases coeff (P * j₂) n <;>
        cases coeff (x₁ * y₁ * y₂) n <;> cases coeff (x₂ * y₁ * y₂) n <;>
        cases coeff (x₁ * x₂ * y₁) n <;> cases coeff (x₁ * x₂ * y₂) n <;> rfl
    rw [← halg]
    exact hsum
  rw [← char2_decoupled_ring_identity x₁ x₂ y₁ y₂]
  constructor
  · intro hS
    have hPS : dvd M (P * (i₁ + i₂ + j₁ + j₂)) := dvd_mul_left P hS
    have hR := dvd_add hPS hdiff
    rw [add_cancel_left] at hR
    exact hR
  · intro hR
    have hPS := dvd_add hdiff hR
    rw [add_cancel_right] at hPS
    exact Euclid_dvd_of_coprime hcopP hPS

private theorem pair_inv_sum_zero {m : Nat} {M a b : F2Poly}
    (hMdeg : 1 ≤ natDeg M) (hM0 : M ≠ 0) (hmin : HasMinFactorDeg m M)
    (ha : coprime a M) (hb : coprime b M) (hdeg : degLt m (a + b))
    (hdvd : dvd M (modInv a M + modInv b M)) : a = b := by
  by_cases heq : a = b
  · exact heq
  · have hne : a + b ≠ 0 := fun hz => heq ((eq_iff_add_eq_zero a b).mpr hz)
    have h1 : dvd M ((a * modInv a M + 1) * b) := dvd_mul_right (modInv_spec hM0 ha) b
    have h2 : dvd M ((b * modInv b M + 1) * a) := dvd_mul_right (modInv_spec hM0 hb) a
    have h3 : dvd M ((a * b) * (modInv a M + modInv b M)) := dvd_mul_left (a * b) hdvd
    have hsum := dvd_add (dvd_add h1 h2) h3
    have halg :
        (a * modInv a M + 1) * b + (b * modInv b M + 1) * a +
        (a * b) * (modInv a M + modInv b M) = a + b := by
      simp only [right_distrib, left_distrib, one_mul]
      have t1 : (a * modInv a M) * b = (a * b) * modInv a M := by
        rw [mul_assoc, mul_comm (modInv a M) b, ← mul_assoc]
      have t2 : (b * modInv b M) * a = (a * b) * modInv b M := by
        rw [mul_comm (b * modInv b M) a, ← mul_assoc]
      rw [t1, t2]
      apply ext_coeff; intro n; simp only [coeff_add]
      cases coeff ((a * b) * modInv a M) n <;> cases coeff ((a * b) * modInv b M) n <;>
        cases coeff a n <;> cases coeff b n <;> rfl
    rw [halg] at hsum
    have hcop_ab := coprime_of_nonzero_degLt hM0 hmin hne hdeg
    exact absurd hsum (not_dvd_of_coprime_ne_zero hMdeg hne hcop_ab)

/-- **Lemma 2.2(ii-b) (Complete Degenerate & Zero-Divisor Classification Across All 3 Modulus Classes):** -/
theorem offDiagonal_iff_linIndep3 {m m' : Nat} {M x₁ x₂ y₁ y₂ : F2Poly}
    (hm : 2 ≤ m) (_hm'1 : 1 ≤ m') (hmm' : m' ≤ m)
    (hM_sh : inMonicShell (2 * m) M) (hM_min : HasMinFactorDeg m M)
    (hx₁ : inMonicShell m' x₁ ∧ coprime x₁ M) (hx₂ : inMonicShell m' x₂ ∧ coprime x₂ M)
    (hy₁ : inMonicShell m' y₁ ∧ coprime y₁ M) (hy₂ : inMonicShell m' y₂ ∧ coprime y₂ M)
    (hcoll : dvd M (modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₂ M)) :
    (¬ IsDiagonal4 x₁ x₂ y₁ y₂ ↔
      LinIndep3 (x₁ + x₂) (x₁ + x₂ + y₁ + y₂) (x₁ + y₁)) ∧
    (¬ IsDiagonal4 x₁ x₂ y₁ y₂ →
      coprime (x₁ + x₂ + y₁ + y₂) M ∧ coprime (x₁ + x₂) M ∧ coprime (x₁ + y₁) M) := by
  have hM0 : M ≠ 0 := by intro hz; rw [hz] at hM_sh; cases hM_sh
  have hMdeg : 1 ≤ natDeg M := by
    have hd := natDeg_eq_of_length hM_sh; omega
  have hdeg_m : ∀ {a b : F2Poly}, inMonicShell m' a → inMonicShell m' b → degLt m (a + b) := by
    intro a b ha hb
    have hlt := degLt_of_inMonicShell_add ha hb
    unfold degLt at hlt ⊢; omega
  let u := x₁ + x₂
  let d := x₁ + x₂ + y₁ + y₂
  let h := x₁ + y₁
  have hdu : degLt m u := hdeg_m hx₁.1 hx₂.1
  have hdh : degLt m h := hdeg_m hx₁.1 hy₁.1
  have hd_ud : degLt m (u + d) := by
    have heq : u + d = y₁ + y₂ := by
      apply ext_coeff; intro n; simp only [u, d, coeff_add]
      cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
    rw [heq]; exact hdeg_m hy₁.1 hy₂.1
  have hdd : degLt m d := by
    have heq : d = u + (u + d) := (add_cancel_left u d).symm
    rw [heq]; exact degLt_add hdu hd_ud
  have hdec := (four_reciprocal_congr_iff_decoupled_sq hMdeg hx₁.2 hx₂.2 hy₁.2 hy₂.2).mp hcoll
  have hd0_of_mul : dvd M (d * pow x₁ 2) → d = 0 := by
    intro hdm
    rw [mul_comm] at hdm
    have hddvd : dvd M d := Euclid_dvd_of_coprime (coprime_pow_left hx₁.2 2) hdm
    by_cases hdz : d = 0
    · exact hdz
    · exact absurd hddvd (not_dvd_of_coprime_ne_zero hMdeg hdz (coprime_of_nonzero_degLt hM0 hM_min hdz hdd))
  have hiff : ¬ IsDiagonal4 x₁ x₂ y₁ y₂ ↔ LinIndep3 u d h := by
    constructor
    · intro hnot
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hu0
        have hd_mul : dvd M (d * pow x₁ 2) := by
          have : (x₁ + x₂ + y₁ + y₂) * pow x₁ 2 + (x₁ + x₂) * (x₁ + y₁) * ((x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁)) =
              d * pow x₁ 2 := by
            change d * pow x₁ 2 + u * h * (u + d + h) = _
            rw [hu0, zero_mul, zero_mul, add_zero]
          rw [← this]; exact hdec
        have hd0 := hd0_of_mul hd_mul
        have hx12 : x₁ = x₂ := (eq_iff_add_eq_zero x₁ x₂).mpr hu0
        have hy12 : y₁ = y₂ := by
          apply (eq_iff_add_eq_zero y₁ y₂).mpr
          have : y₁ + y₂ = u + d := by
            apply ext_coeff; intro n; simp only [u, d, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
          rw [this, hu0, hd0, add_zero]
        exact hnot (Or.inl ⟨hx12, hy12⟩)
      · intro hd0
        have hrhs : dvd M (u * h * (u + h)) := by
          have : (x₁ + x₂ + y₁ + y₂) * pow x₁ 2 + (x₁ + x₂) * (x₁ + y₁) * ((x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁)) =
              u * h * (u + h) := by
            change d * pow x₁ 2 + u * h * (u + d + h) = _
            rw [hd0, zero_mul, zero_add, add_zero]
          rw [← this]; exact hdec
        by_cases hu0 : u = 0
        · have hx12 : x₁ = x₂ := (eq_iff_add_eq_zero x₁ x₂).mpr hu0
          have hy12 : y₁ = y₂ := by
            apply (eq_iff_add_eq_zero y₁ y₂).mpr
            have : y₁ + y₂ = u + d := by
              apply ext_coeff; intro n; simp only [u, d, coeff_add]
              cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
            rw [this, hu0, hd0, add_zero]
          exact hnot (Or.inl ⟨hx12, hy12⟩)
        · by_cases hh0 : h = 0
          · have hx1y1 : x₁ = y₁ := (eq_iff_add_eq_zero x₁ y₁).mpr hh0
            have hx2y2 : x₂ = y₂ := by
              apply (eq_iff_add_eq_zero x₂ y₂).mpr
              have : x₂ + y₂ = d + h := by
                apply ext_coeff; intro n; simp only [d, h, coeff_add]
                cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
              rw [this, hd0, hh0, add_zero]
            exact hnot (Or.inr (Or.inl ⟨hx1y1, hx2y2⟩))
          · by_cases huh0 : u + h = 0
            · have hx2y1 : x₂ = y₁ := by
                apply (eq_iff_add_eq_zero x₂ y₁).mpr
                have : x₂ + y₁ = u + h := by
                  apply ext_coeff; intro n; simp only [u, h, coeff_add]
                  cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> rfl
                rw [this, huh0]
              have hx1y2 : x₁ = y₂ := by
                apply (eq_iff_add_eq_zero x₁ y₂).mpr
                have : x₁ + y₂ = d + (u + h) := by
                  apply ext_coeff; intro n; simp only [d, u, h, coeff_add]
                  cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
                rw [this, hd0, huh0, add_zero]
              exact hnot (Or.inr (Or.inr ⟨hx1y2, hx2y1⟩))
            · have hcop3 : coprime (u * h * (u + h)) M :=
                coprime_mul_left
                  (coprime_mul_left (coprime_of_nonzero_degLt hM0 hM_min hu0 hdu)
                                    (coprime_of_nonzero_degLt hM0 hM_min hh0 hdh))
                  (coprime_of_nonzero_degLt hM0 hM_min huh0 (degLt_add hdu hdh))
              have hne3 : u * h * (u + h) ≠ 0 := mul_ne_zero (mul_ne_zero hu0 hh0) huh0
              exact not_dvd_of_coprime_ne_zero hMdeg hne3 hcop3 hrhs
      · intro hh0
        have hd_mul : dvd M (d * pow x₁ 2) := by
          have : (x₁ + x₂ + y₁ + y₂) * pow x₁ 2 + (x₁ + x₂) * (x₁ + y₁) * ((x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁)) =
              d * pow x₁ 2 := by
            change d * pow x₁ 2 + u * h * (u + d + h) = _
            rw [hh0, mul_zero, zero_mul, add_zero]
          rw [← this]; exact hdec
        have hd0 := hd0_of_mul hd_mul
        have hx1y1 : x₁ = y₁ := (eq_iff_add_eq_zero x₁ y₁).mpr hh0
        have hx2y2 : x₂ = y₂ := by
          apply (eq_iff_add_eq_zero x₂ y₂).mpr
          have : x₂ + y₂ = d + h := by
            apply ext_coeff; intro n; simp only [d, h, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
          rw [this, hd0, hh0, add_zero]
        exact hnot (Or.inr (Or.inl ⟨hx1y1, hx2y2⟩))
      · intro hud0
        have hy12 : y₁ = y₂ := by
          apply (eq_iff_add_eq_zero y₁ y₂).mpr
          have : y₁ + y₂ = u + d := by
            apply ext_coeff; intro n; simp only [u, d, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
          rw [this, hud0]
        subst hy12
        have hcoll2 : dvd M (modInv x₁ M + modInv x₂ M) := by
          have : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv y₁ M =
              modInv x₁ M + modInv x₂ M := by
            rw [add_assoc (modInv x₁ M + modInv x₂ M), add_self_eq_zero, add_zero]
          rw [← this]; exact hcoll
        have hx12 := pair_inv_sum_zero hMdeg hM0 hM_min hx₁.2 hx₂.2 hdu hcoll2
        exact hnot (Or.inl ⟨hx12, rfl⟩)
      · intro huh0
        have hx2y1 : x₂ = y₁ := by
          apply (eq_iff_add_eq_zero x₂ y₁).mpr
          have : x₂ + y₁ = u + h := by
            apply ext_coeff; intro n; simp only [u, h, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> rfl
          rw [this, huh0]
        subst hx2y1
        have hcoll2 : dvd M (modInv x₁ M + modInv y₂ M) := by
          have : modInv x₁ M + modInv x₂ M + modInv x₂ M + modInv y₂ M =
              modInv x₁ M + modInv y₂ M := by
            rw [add_assoc (modInv x₁ M) (modInv x₂ M) (modInv x₂ M), add_self_eq_zero, add_zero]
          rw [← this]; exact hcoll
        have hx1y2 := pair_inv_sum_zero hMdeg hM0 hM_min hx₁.2 hy₂.2 (hdeg_m hx₁.1 hy₂.1) hcoll2
        exact hnot (Or.inr (Or.inr ⟨hx1y2, rfl⟩))
      · intro hdh0
        have hx2y2 : x₂ = y₂ := by
          apply (eq_iff_add_eq_zero x₂ y₂).mpr
          have : x₂ + y₂ = d + h := by
            apply ext_coeff; intro n; simp only [d, h, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
          rw [this, hdh0]
        subst hx2y2
        have hcoll2 : dvd M (modInv x₁ M + modInv y₁ M) := by
          have : modInv x₁ M + modInv x₂ M + modInv y₁ M + modInv x₂ M =
              modInv x₁ M + modInv y₁ M := by
            apply ext_coeff; intro n; simp only [coeff_add]
            cases coeff (modInv x₁ M) n <;> cases coeff (modInv x₂ M) n <;>
              cases coeff (modInv y₁ M) n <;> rfl
          rw [← this]; exact hcoll
        have hx1y1 := pair_inv_sum_zero hMdeg hM0 hM_min hx₁.2 hy₁.2 hdh hcoll2
        exact hnot (Or.inr (Or.inl ⟨hx1y1, rfl⟩))
      · intro hudh0
        have hd_mul : dvd M (d * pow x₁ 2) := by
          have : (x₁ + x₂ + y₁ + y₂) * pow x₁ 2 + (x₁ + x₂) * (x₁ + y₁) * ((x₁ + x₂) + (x₁ + x₂ + y₁ + y₂) + (x₁ + y₁)) =
              d * pow x₁ 2 := by
            change d * pow x₁ 2 + u * h * (u + d + h) = _
            rw [hudh0, mul_zero, add_zero]
          rw [← this]; exact hdec
        have hd0 := hd0_of_mul hd_mul
        have hx1y2 : x₁ = y₂ := by
          apply (eq_iff_add_eq_zero x₁ y₂).mpr
          have : x₁ + y₂ = u + d + h := by
            apply ext_coeff; intro n; simp only [u, d, h, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
          rw [this, hudh0]
        have hx2y1 : x₂ = y₁ := by
          apply (eq_iff_add_eq_zero x₂ y₁).mpr
          have : x₂ + y₁ = d + (u + d + h) := by
            apply ext_coeff; intro n; simp only [u, d, h, coeff_add]
            cases coeff x₁ n <;> cases coeff x₂ n <;> cases coeff y₁ n <;> cases coeff y₂ n <;> rfl
          rw [this, hudh0, hd0, add_zero]
        exact hnot (Or.inr (Or.inr ⟨hx1y2, hx2y1⟩))
    · intro hlin hdiag
      rcases hlin with ⟨hu0, _, hh0, _, _, _, hudh0⟩
      rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu0 (add_self_eq_zero x₁)
      · exact hh0 (add_self_eq_zero x₁)
      · apply hudh0
        apply ext_coeff; intro n; simp only [u, d, h, coeff_add, coeff_zero]
        cases coeff x₁ n <;> cases coeff x₂ n <;> rfl
  refine ⟨hiff, fun hnot => ?_⟩
  have hlin := hiff.mp hnot
  exact ⟨coprime_of_nonzero_degLt hM0 hM_min hlin.2.1 hdd,
         coprime_of_nonzero_degLt hM0 hM_min hlin.1 hdu,
         coprime_of_nonzero_degLt hM0 hM_min hlin.2.2.1 hdh⟩

end F2CriticalInit
