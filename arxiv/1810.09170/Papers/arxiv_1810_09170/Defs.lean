module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishe Feng, "The Hessenberg matrices and
   Catalan and its generalized numbers", arXiv:1810.09170, https://arxiv.org/abs/1810.09170.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Kreweras
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Normalized Upper Hessenberg Matrices and Binomial Bounds for `arxiv-1810.09170`

Defines Ulrich Tamm's normalized (unit-subdiagonal) upper Hessenberg matrices, restates
Krattenthaler's nonlinear-boundary lattice-path determinant theorem on canonical `PaperLib`
carriers, and defines the upper-boundary sequences and normalized upper Hessenberg binomial
matrices for the $k$-Fuss--Catalan and rational-slope generalized Fuss--Catalan numbers.

## Main declarations

- `Papers.arxiv_1810_09170.IsNormalizedUpperHessenberg`: predicate for a square matrix over
  `Fin n` to be upper Hessenberg with all subdiagonal entries equal to `1`.
- `Papers.arxiv_1810_09170.isNormalizedUpperHessenberg_krewerasMatrix`: every Kreweras matrix
  associated to weakly increasing upper bounds dominating the lower bounds is normalized upper
  Hessenberg.
- `Papers.arxiv_1810_09170.theorem1_krattenthaler_lattice_path_det`: Theorem 1 (Krattenthaler,
  Theorem 10.7.1) enumerating height-bounded East--North lattice paths by the Kreweras determinant.
- `Papers.arxiv_1810_09170.fussCatalanUpperBound`,
  `Papers.arxiv_1810_09170.fussCatalanHessenbergMatrix`: upper-boundary sequence $a_i = k i$
  (0-indexed) and the resulting $n \times n$ normalized upper Hessenberg binomial matrix.
- `Papers.arxiv_1810_09170.rationalSlopeUpperBound`,
  `Papers.arxiv_1810_09170.generalizedFussCatalanMatrix`: Feng's floor upper-boundary sequence
  and $mn \times mn$ normalized upper Hessenberg binomial matrix for slope $r/m$, together with
  equivalence to $\lfloor r i / m \rfloor$ and monotonicity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1810.09170`):
- Section 1 (lines 83--98): `IsNormalizedUpperHessenberg` and basic closure properties.
- Section 1, Theorem 1 (lines 145--156): `theorem1_krattenthaler_lattice_path_det`.
- Section 2 (lines 171--181): `fussCatalanUpperBound`, `fussCatalanHessenbergMatrix`.
- Section 3 (lines 290--302): `rationalSlopeUpperBound`, `generalizedFussCatalanMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1810_09170

open Combinatorics Matrix

/-! ### Normalized Upper Hessenberg Matrices -/

section NormalizedHessenberg

/-- A square matrix `H : Matrix (Fin n) (Fin n) R` is *normalized upper Hessenberg* (in the sense
of Ulrich Tamm) if it is upper Hessenberg (`H i j = 0` for `j + 1 < i`) and every subdiagonal
entry `H (i + 1) i` equals `1`. -/
def IsNormalizedUpperHessenberg {R : Type*} [Zero R] [One R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) : Prop :=
  H.IsUpperHessenberg ∧ ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) → H ⟨(i : ℕ) + 1, hi⟩ i = 1

/-- Unfolding equation for `IsNormalizedUpperHessenberg`. -/
theorem isNormalizedUpperHessenberg_def {R : Type*} [Zero R] [One R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    IsNormalizedUpperHessenberg H =
      (H.IsUpperHessenberg ∧
        ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) → H ⟨(i : ℕ) + 1, hi⟩ i = 1) := by
  rfl

@[simp, grind =]
theorem isNormalizedUpperHessenberg_iff {R : Type*} [Zero R] [One R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R) :
    IsNormalizedUpperHessenberg H ↔
      H.IsUpperHessenberg ∧
        ∀ i : Fin n, (hi : (i : ℕ) + 1 < n) → H ⟨(i : ℕ) + 1, hi⟩ i = 1 := by
  rfl

/-- Every normalized upper Hessenberg matrix is upper Hessenberg. -/
theorem IsNormalizedUpperHessenberg.isUpperHessenberg {R : Type*} [Zero R] [One R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H) :
    H.IsUpperHessenberg :=
  hH.1

/-- Every subdiagonal entry of a normalized upper Hessenberg matrix equals `1`. -/
theorem IsNormalizedUpperHessenberg.subdiag_eq_one {R : Type*} [Zero R] [One R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H)
    {i j : Fin n} (hij : (i : ℕ) = (j : ℕ) + 1) :
    H i j = 1 := by
  have hj : (j : ℕ) + 1 < n := by omega
  have hi : i = ⟨(j : ℕ) + 1, hj⟩ := Fin.ext hij
  rw [hi]
  exact hH.2 j hj

/-- Every entry strictly below the first subdiagonal of a normalized upper Hessenberg matrix
vanishes. -/
theorem IsNormalizedUpperHessenberg.apply_eq_zero {R : Type*} [Zero R] [One R] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H)
    {i j : Fin n} (hij : (j : ℕ) + 1 < (i : ℕ)) :
    H i j = 0 :=
  (Matrix.isUpperHessenberg_fin_iff.mp hH.1) i j hij

/-- Every leading principal submatrix of a normalized upper Hessenberg matrix is normalized upper
Hessenberg. -/
theorem IsNormalizedUpperHessenberg.submatrix_castLE {R : Type*} [Zero R] [One R] {n k : ℕ}
    (hk : k ≤ n) {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H) :
    IsNormalizedUpperHessenberg (H.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  rw [isNormalizedUpperHessenberg_iff]
  refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · exact hH.apply_eq_zero hij
  · exact hH.subdiag_eq_one rfl

/-- Applying a `0`- and `1`-preserving map entrywise preserves the normalized upper Hessenberg
property. -/
theorem IsNormalizedUpperHessenberg.map {R S : Type*} [Zero R] [One R] [Zero S] [One S] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) R} (hH : IsNormalizedUpperHessenberg H)
    {f : R → S} (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    IsNormalizedUpperHessenberg (H.map f) := by
  rw [isNormalizedUpperHessenberg_iff]
  refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [Matrix.map_apply, hH.apply_eq_zero hij, hf0]
  · simp only [Matrix.map_apply, hH.subdiag_eq_one (i := ⟨(i : ℕ) + 1, hi⟩) (j := i) rfl, hf1]

/-- Every Kreweras matrix `krewerasMatrix a b` with weakly increasing `a` and `b i ≤ a i` for
all `i` is normalized upper Hessenberg. -/
theorem isNormalizedUpperHessenberg_krewerasMatrix {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hab : ∀ i, b i ≤ a i) :
    IsNormalizedUpperHessenberg (krewerasMatrix a b) := by
  rw [isNormalizedUpperHessenberg_iff]
  exact ⟨isUpperHessenberg_krewerasMatrix a b,
    fun i hi ↦ krewerasMatrix_subdiag_eq_one ha hab (i := ⟨(i : ℕ) + 1, hi⟩) (j := i) rfl⟩

end NormalizedHessenberg

/-! ### Section 1: Krattenthaler's Nonlinear-Boundary Lattice-Path Determinant -/

section Krattenthaler

/-- Kreweras--Krattenthaler nonlinear-boundary lattice-path determinant: for `n > 0` and weakly
increasing integer sequences `a, b : Fin n → ℤ` with `b i ≤ a i` for all `i`, the number of
East--North lattice paths from `(0, b 0)` to `(n, a (n - 1))` whose `i`-th East step has height
in `[b i, a i]` equals the determinant of the Kreweras matrix
`(Int.posChoose (a i - b j + 1) (j - i + 1))_{i, j}`. -/
theorem theorem1_krattenthaler_lattice_path_det {n : ℕ} (hn : 0 < n) {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    (Fintype.card (BoundedLatticePath hn a b) : ℤ) = (krewerasMatrix a b).det :=
  card_boundedLatticePath_eq_det_krewerasMatrix hn ha hb hab

end Krattenthaler

/-! ### Section 2: $k$-Fuss--Catalan Upper Bounds and Hessenberg Matrices -/

section FussCatalanMatrix

/-- Upper-boundary sequence $a_i = k i$ (0-indexed, corresponding to $a_i = k(i - 1)$ in
1-indexing) for $k$-Fuss--Catalan paths of length $n$. -/
def fussCatalanUpperBound (k n : ℕ) : Fin n → ℤ :=
  fun i ↦ ((k * i.val : ℕ) : ℤ)

/-- Unfolding equation for `fussCatalanUpperBound`. -/
theorem fussCatalanUpperBound_def (k n : ℕ) :
    fussCatalanUpperBound k n = fun i ↦ ((k * i.val : ℕ) : ℤ) := by
  rfl

@[simp, grind =]
theorem fussCatalanUpperBound_apply (k n : ℕ) (i : Fin n) :
    fussCatalanUpperBound k n i = ((k * i.val : ℕ) : ℤ) := by
  rfl

/-- `fussCatalanUpperBound k n` is weakly increasing. -/
theorem monotone_fussCatalanUpperBound (k n : ℕ) : Monotone (fussCatalanUpperBound k n) := by
  intro i j hij
  simp only [fussCatalanUpperBound_apply]
  exact_mod_cast Nat.mul_le_mul_left k (Fin.le_def.mp hij)

/-- Every entry of `fussCatalanUpperBound k n` is non-negative. -/
theorem fussCatalanUpperBound_nonneg (k n : ℕ) (i : Fin n) :
    0 ≤ fussCatalanUpperBound k n i := by
  simp only [fussCatalanUpperBound_apply]
  exact Nat.cast_nonneg _

/-- The $n \times n$ normalized upper Hessenberg binomial matrix whose determinant equals the
$k$-Fuss--Catalan number $F_n^{(k)}$, with `(i, j)`-entry `Int.posChoose (k * i + 1) (j - i + 1)`.
-/
def fussCatalanHessenbergMatrix (k n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  krewerasMatrix (fussCatalanUpperBound k n) 0

/-- Unfolding equation for `fussCatalanHessenbergMatrix`. -/
theorem fussCatalanHessenbergMatrix_def (k n : ℕ) :
    fussCatalanHessenbergMatrix k n = krewerasMatrix (fussCatalanUpperBound k n) 0 := by
  rfl

@[simp, grind =]
theorem fussCatalanHessenbergMatrix_apply (k n : ℕ) (i j : Fin n) :
    fussCatalanHessenbergMatrix k n i j =
      Int.posChoose (((k * i.val : ℕ) : ℤ) + 1) ((j : ℤ) - (i : ℤ) + 1) := by
  simp [fussCatalanHessenbergMatrix_def]

/-- `fussCatalanHessenbergMatrix k n` is a normalized upper Hessenberg matrix. -/
theorem isNormalizedUpperHessenberg_fussCatalanHessenbergMatrix (k n : ℕ) :
    IsNormalizedUpperHessenberg (fussCatalanHessenbergMatrix k n) := by
  rw [fussCatalanHessenbergMatrix_def]
  exact isNormalizedUpperHessenberg_krewerasMatrix (monotone_fussCatalanUpperBound k n)
    (fussCatalanUpperBound_nonneg k n)

/-- Every `fussCatalanHessenbergMatrix k n` has determinant at least `1`. -/
theorem one_le_det_fussCatalanHessenbergMatrix (k n : ℕ) :
    1 ≤ (fussCatalanHessenbergMatrix k n).det := by
  rw [fussCatalanHessenbergMatrix_def]
  exact one_le_det_krewerasMatrix (monotone_fussCatalanUpperBound k n) monotone_const
    (fussCatalanUpperBound_nonneg k n)

end FussCatalanMatrix

/-! ### Section 3: Rational-Slope Upper Bounds and Generalized Fuss--Catalan Matrices -/

section GeneralizedFussCatalanMatrix

/-- Feng's floor upper-boundary sequence for slope $r/m$ (0-indexed: for $0 \le t < m n$,
$a_t = r \lfloor t / m \rfloor + \lfloor \frac{r}{m}(t - m \lfloor t / m \rfloor) \rfloor$,
matching $a_i = r \lfloor (i - 1) / m \rfloor +
\lfloor \frac{r}{m}(i - m \lfloor (i - 1) / m \rfloor - 1) \rfloor$ in 1-indexing). -/
def rationalSlopeUpperBound (m r n : ℕ) : Fin (m * n) → ℤ :=
  fun i ↦
    (r : ℤ) * ((i.val / m : ℕ) : ℤ) + ((r * (i.val - m * (i.val / m)) / m : ℕ) : ℤ)

/-- Unfolding equation for `rationalSlopeUpperBound`. -/
theorem rationalSlopeUpperBound_def (m r n : ℕ) :
    rationalSlopeUpperBound m r n = fun i ↦
      (r : ℤ) * ((i.val / m : ℕ) : ℤ) + ((r * (i.val - m * (i.val / m)) / m : ℕ) : ℤ) := by
  rfl

@[simp, grind =]
theorem rationalSlopeUpperBound_apply (m r n : ℕ) (i : Fin (m * n)) :
    rationalSlopeUpperBound m r n i =
      (r : ℤ) * ((i.val / m : ℕ) : ℤ) + ((r * (i.val - m * (i.val / m)) / m : ℕ) : ℤ) := by
  rfl

/-- For `m > 0`, Feng's split floor formula simplifies to integer division `⌊r * i / m⌋ =
(r * i) / m`. -/
theorem rationalSlopeUpperBound_eq_natDiv {m : ℕ} (hm : 0 < m) (r n : ℕ) (i : Fin (m * n)) :
    rationalSlopeUpperBound m r n i = ((r * i.val / m : ℕ) : ℤ) := by
  rw [rationalSlopeUpperBound_apply]
  have hmod : i.val - m * (i.val / m) = i.val % m := by
    have hdiv := Nat.div_add_mod i.val m
    omega
  rw [hmod]
  have hnat : r * (i.val / m) + r * (i.val % m) / m = r * i.val / m := by
    have hmul : r * i.val = r * (i.val % m) + m * (r * (i.val / m)) := by
      have hdiv := Nat.div_add_mod i.val m
      nlinarith
    rw [hmul, Nat.add_mul_div_left _ _ hm, add_comm]
  exact_mod_cast hnat

private lemma floor_rat_div_nat (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = ((a / b : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hdiv : (b : ℚ) * ((a / b : ℕ) : ℚ) ≤ (a : ℚ) := by
    exact_mod_cast Nat.mul_div_le a b
  have hlt : (a : ℚ) < (b : ℚ) * (((a / b : ℕ) : ℚ) + 1) := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    have hnat : a < b * (a / b + 1) := by nlinarith
    exact_mod_cast hnat
  constructor
  · rw [Int.cast_natCast, le_div_iff₀ hbQ]
    linarith
  · rw [Int.cast_natCast, div_lt_iff₀ hbQ]
    linarith

/-- For `m > 0`, `rationalSlopeUpperBound m r n i` equals the rational floor
`⌊((r : ℚ) / (m : ℚ)) * i⌋`. -/
theorem rationalSlopeUpperBound_eq_ratFloor {m : ℕ} (hm : 0 < m) (r n : ℕ) (i : Fin (m * n)) :
    rationalSlopeUpperBound m r n i = ⌊((r : ℚ) / (m : ℚ)) * (i.val : ℚ)⌋ := by
  rw [rationalSlopeUpperBound_eq_natDiv hm, div_mul_eq_mul_div, ← Nat.cast_mul,
    floor_rat_div_nat _ hm]

/-- For `m > 0`, `rationalSlopeUpperBound m r n i` matches Feng's literal rational-floor formula
`r * ⌊i / m⌋ + ⌊(r / m) * (i - m * ⌊i / m⌋)⌋`. -/
theorem rationalSlopeUpperBound_eq_fengRatFloor {m : ℕ} (hm : 0 < m) (r n : ℕ) (i : Fin (m * n)) :
    rationalSlopeUpperBound m r n i =
      (r : ℤ) * ⌊(i.val : ℚ) / (m : ℚ)⌋ +
        ⌊((r : ℚ) / (m : ℚ)) * ((i.val : ℚ) - (m : ℚ) * (⌊(i.val : ℚ) / (m : ℚ)⌋ : ℚ))⌋ := by
  rw [floor_rat_div_nat i.val hm, rationalSlopeUpperBound_apply]
  congr 1
  have hle : m * (i.val / m) ≤ i.val := Nat.mul_div_le i.val m
  have hsub : (i.val : ℚ) - (m : ℚ) * (((i.val / m : ℕ) : ℤ) : ℚ) =
      ((i.val - m * (i.val / m) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul, Int.cast_natCast]
  rw [hsub, div_mul_eq_mul_div, ← Nat.cast_mul, floor_rat_div_nat _ hm]

/-- For `m > 0`, `rationalSlopeUpperBound m r n` is weakly increasing. -/
theorem monotone_rationalSlopeUpperBound {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    Monotone (rationalSlopeUpperBound m r n) := by
  intro i j hij
  rw [rationalSlopeUpperBound_eq_natDiv hm, rationalSlopeUpperBound_eq_natDiv hm]
  exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left r (Fin.le_def.mp hij))

/-- Every entry of `rationalSlopeUpperBound m r n` is non-negative. -/
theorem rationalSlopeUpperBound_nonneg (m r n : ℕ) (i : Fin (m * n)) :
    0 ≤ rationalSlopeUpperBound m r n i := by
  rw [rationalSlopeUpperBound_apply]
  positivity

/-- At `m = 1`, `rationalSlopeUpperBound 1 r n` agrees with `fussCatalanUpperBound r n`. -/
theorem rationalSlopeUpperBound_one_left (r n : ℕ) (i : Fin n) :
    rationalSlopeUpperBound 1 r n (Fin.cast (one_mul n).symm i) =
      fussCatalanUpperBound r n i := by
  rw [rationalSlopeUpperBound_eq_natDiv Nat.zero_lt_one, fussCatalanUpperBound_apply]
  simp

/-- The $m n \times m n$ normalized upper Hessenberg binomial matrix whose determinant equals the
generalized Fuss--Catalan number $W_n(m, r)$, with `(i, j)`-entry
`Int.posChoose (rationalSlopeUpperBound m r n i + 1) (j - i + 1)`. -/
def generalizedFussCatalanMatrix (m r n : ℕ) : Matrix (Fin (m * n)) (Fin (m * n)) ℤ :=
  krewerasMatrix (rationalSlopeUpperBound m r n) 0

/-- Unfolding equation for `generalizedFussCatalanMatrix`. -/
theorem generalizedFussCatalanMatrix_def (m r n : ℕ) :
    generalizedFussCatalanMatrix m r n = krewerasMatrix (rationalSlopeUpperBound m r n) 0 := by
  rfl

@[simp, grind =]
theorem generalizedFussCatalanMatrix_apply (m r n : ℕ) (i j : Fin (m * n)) :
    generalizedFussCatalanMatrix m r n i j =
      Int.posChoose (rationalSlopeUpperBound m r n i + 1) ((j : ℤ) - (i : ℤ) + 1) := by
  simp [generalizedFussCatalanMatrix_def]

/-- For `m > 0`, `generalizedFussCatalanMatrix m r n` is a normalized upper Hessenberg matrix. -/
theorem isNormalizedUpperHessenberg_generalizedFussCatalanMatrix {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    IsNormalizedUpperHessenberg (generalizedFussCatalanMatrix m r n) := by
  rw [generalizedFussCatalanMatrix_def]
  exact isNormalizedUpperHessenberg_krewerasMatrix (monotone_rationalSlopeUpperBound hm r n)
    (rationalSlopeUpperBound_nonneg m r n)

/-- For `m > 0`, every `generalizedFussCatalanMatrix m r n` has determinant at least `1`. -/
theorem one_le_det_generalizedFussCatalanMatrix {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    1 ≤ (generalizedFussCatalanMatrix m r n).det := by
  rw [generalizedFussCatalanMatrix_def]
  exact one_le_det_krewerasMatrix (monotone_rationalSlopeUpperBound hm r n) monotone_const
    (rationalSlopeUpperBound_nonneg m r n)

end GeneralizedFussCatalanMatrix

end Papers.arxiv_1810_09170
