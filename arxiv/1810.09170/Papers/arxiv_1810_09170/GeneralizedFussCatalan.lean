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

public import PaperLib.Combinatorics.LatticePath.RationalDyck
public import Papers.arxiv_1810_09170.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import PaperLib.Combinatorics.LatticePath.Bizley

/-!
# Generalized Fuss--Catalan Numbers and Normalized Upper Hessenberg Determinants

Formalizes Section 3 of `arXiv:1810.09170` under standard Lean axioms: the determinantal
representation of the generalized Fuss--Catalan numbers $W_n(m, r)$ (enumerating East--North
lattice paths from $(0, 0)$ to $(m n, r n)$ weakly below the rational-slope line
$y = \frac{r}{m}x$) as the determinant of an $m n \times m n$ normalized upper Hessenberg binomial
matrix, proved via Theorem 1 (Krattenthaler / Kreweras lattice-path determinant) and linked to
Bizley's (1954) partition-sum formula when $\gcd(m, r) = 1$.

## Main declarations

- `Papers.arxiv_1810_09170.GeneralizedFussCatalanPath`: rational-slope Dyck paths from `(0, 0)`
  to `(m * n, r * n)` staying weakly below `m * y = r * x`.
- `Papers.arxiv_1810_09170.generalizedFussCatalanPathEquivBounded`: explicit bijection between
  `GeneralizedFussCatalanPath m r n` and height-bounded East--North lattice paths
  `BoundedLatticePath (Nat.mul_pos hm hn) (rationalSlopeUpperBound m r n) 0`.
- `Papers.arxiv_1810_09170.card_generalizedFussCatalanPath_eq_det_via_theorem1`: Theorem 3 for
  `m > 0` and `n > 0` proved directly via `generalizedFussCatalanPathEquivBounded` and
  `theorem1_krattenthaler_lattice_path_det`.
- `Papers.arxiv_1810_09170.theorem3_generalizedFussCatalan_det_general`,
  `Papers.arxiv_1810_09170.theorem3_generalizedFussCatalan_det`: Theorem 3 for all `n : ℕ` (both
  for arbitrary `r : ℕ` and combined with Bizley's partition sum when `Nat.Coprime m r`).
- `Papers.arxiv_1810_09170.det_generalizedFussCatalanMatrix_eq_bizleyWeightedSum`: identity
  between the normalized upper Hessenberg determinant and Bizley's explicit part-multiplicity sum.
- `Papers.arxiv_1810_09170.det_generalizedFussCatalanMatrix_one_left`: specialization at `m = 1`
  recovering `fussCatalanHessenbergMatrix r n`.
- `Papers.arxiv_1810_09170.rationalSlopeUpperBound_add_one_7_16_1`,
  `Papers.arxiv_1810_09170.generalizedFussCatalanMatrix_7_16_1_eq`,
  `Papers.arxiv_1810_09170.card_generalizedFussCatalanPath_7_16_1`,
  `Papers.arxiv_1810_09170.det_generalizedFussCatalanMatrix_7_16_1`: verification of the worked
  `7 × 7` example `(m, r, n) = (7, 16, 1)` with value `10659`, together with the `n = 2` witness
  `(m, r, n) = (2, 3, 2)` of value `23` and non-coprime sharpness witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1810.09170`), Section 3
(lines 278--355):
- Bizley's partition-sum formula (lines 280--286): `theorem3_generalizedFussCatalan_det`,
  `det_generalizedFussCatalanMatrix_eq_bizleyWeightedSum`.
- Theorem 3 and its proof via Theorem 1 (lines 290--311):
  `generalizedFussCatalanPathEquivBounded`, `card_generalizedFussCatalanPath_eq_det_via_theorem1`,
  `theorem3_generalizedFussCatalan_det_general`, `theorem3_generalizedFussCatalan_det`.
- Worked `7 × 7` example `(m, r, n) = (7, 16, 1)` (lines 313--330):
  `rationalSlopeUpperBound_add_one_7_16_1`, `generalizedFussCatalanMatrix_7_16_1_eq`,
  `card_generalizedFussCatalanPath_7_16_1`, `det_generalizedFussCatalanMatrix_7_16_1`.
- Maple procedure equivalence (lines 332--355): `mapleFjsBound`, `mapleFjsBound_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1810_09170

open Combinatorics Matrix PaperLib

/-! ### Carriers and Bijection to Krattenthaler's Bounded Lattice Paths -/

section PathBijection

/-- Rational-slope generalized Fuss--Catalan lattice paths of parameters `(m, r, n)`: East--North
lattice paths on `ℤ × ℤ` from `(0, 0)` to `(m * n, r * n)` that may touch but never rise above the
line `m * y = r * x` (i.e., `y = (r / m) * x` for `m > 0`). -/
abbrev GeneralizedFussCatalanPath (m r n : ℕ) : Type :=
  Combinatorics.RationalDyckPath m r n

/-- Equal-endpoint cast between `BoundedMonotoneTuple a₁ b` and `BoundedMonotoneTuple a₂ b` when
two upper-boundary sequences agree pointwise. -/
private def boundedMonotoneTupleCongr {N : ℕ} {a₁ a₂ b : Fin N → ℤ} (ha : ∀ i, a₁ i = a₂ i) :
    BoundedMonotoneTuple a₁ b ≃ BoundedMonotoneTuple a₂ b where
  toFun y := ⟨y.1, y.2.1, fun i ↦ ⟨(y.2.2 i).1, ha i ▸ (y.2.2 i).2⟩⟩
  invFun y := ⟨y.1, y.2.1, fun i ↦ ⟨(y.2.2 i).1, (ha i).symm ▸ (y.2.2 i).2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp]
private lemma boundedMonotoneTupleCongr_apply {N : ℕ} {a₁ a₂ b : Fin N → ℤ}
    (ha : ∀ i, a₁ i = a₂ i) (y : BoundedMonotoneTuple a₁ b) (i : Fin N) :
    (boundedMonotoneTupleCongr ha y).1 i = y.1 i :=
  rfl

/-- Explicit bijection between rational-slope Dyck paths `GeneralizedFussCatalanPath m r n`
(`m > 0`, `n > 0`) from `(0, 0)` to `(m * n, r * n)` weakly below `y = (r / m) * x` and
height-bounded East--North lattice paths from `(0, 0)` to `(m * n, a_{m * n - 1})` with Feng's
split-floor upper boundary `a = rationalSlopeUpperBound m r n` and lower boundary `b = 0`.

Note that the upper-bounded path ends at height `a_{m * n - 1} = ⌊r * (m * n - 1) / m⌋`, whereas a
rational-slope Dyck path ends at height `r * n` after taking `r * n - y_{m * n - 1}` trailing
North steps along the vertical line `x = m * n`; both path families are canonically indexed by the
same East-step height sequence `(y_0, ..., y_{m * n - 1})`. -/
def generalizedFussCatalanPathEquivBounded {m r n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    GeneralizedFussCatalanPath m r n ≃
      Combinatorics.BoundedLatticePath (Nat.mul_pos hm hn) (rationalSlopeUpperBound m r n) 0 :=
  (rationalDyckPathEquivMonotone hm r n).trans
    ((boundedMonotoneTupleCongr fun i ↦ (rationalSlopeUpperBound_eq_natDiv hm r n i).symm).trans
      (boundedLatticePathEquivMonotone (Nat.mul_pos hm hn)
        (monotone_rationalSlopeUpperBound hm r n) monotone_const
        (rationalSlopeUpperBound_nonneg m r n)).symm)

/-- `generalizedFussCatalanPathEquivBounded` preserves the `i`-th East-step height for every
`i : Fin (m * n)`. -/
theorem generalizedFussCatalanPathEquivBounded_eastHeight {m r n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (P : GeneralizedFussCatalanPath m r n) (i : Fin (m * n)) :
    (generalizedFussCatalanPathEquivBounded hm hn P).1.eastHeight ⟨i.val, by omega⟩ =
      P.1.eastHeight ⟨i.val, by omega⟩ := by
  have h := boundedLatticePathEquivMonotone_apply (Nat.mul_pos hm hn)
    (monotone_rationalSlopeUpperBound hm r n) monotone_const
    (rationalSlopeUpperBound_nonneg m r n) (generalizedFussCatalanPathEquivBounded hm hn P) i
  rw [← h]
  dsimp only [generalizedFussCatalanPathEquivBounded, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply, boundedMonotoneTupleCongr_apply,
    rationalDyckPathEquivMonotone_apply]

/-- For `m > 0` and `n > 0`, the number of rational-slope Dyck paths of size `n` equals
`(generalizedFussCatalanMatrix m r n).det`, proved directly via the East-step height bijection
`generalizedFussCatalanPathEquivBounded` and `theorem1_krattenthaler_lattice_path_det`. -/
theorem card_generalizedFussCatalanPath_eq_det_via_theorem1 {m r n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    (Fintype.card (GeneralizedFussCatalanPath m r n) : ℤ) =
      (generalizedFussCatalanMatrix m r n).det := by
  rw [Fintype.card_congr (generalizedFussCatalanPathEquivBounded hm hn),
    theorem1_krattenthaler_lattice_path_det (b := 0) (Nat.mul_pos hm hn)
      (monotone_rationalSlopeUpperBound hm r n) monotone_const
      (rationalSlopeUpperBound_nonneg m r n),
    generalizedFussCatalanMatrix_def]

end PathBijection

/-! ### Determinantal Representation and Bizley's Partition-Sum Formula -/

section Theorem3

/-- At `n = 0`, `generalizedFussCatalanMatrix m r 0` is the empty `0 × 0` matrix of determinant
`1`. -/
theorem det_generalizedFussCatalanMatrix_zero (m r : ℕ) :
    (generalizedFussCatalanMatrix m r 0).det = 1 := by
  let e : Fin (m * 0) ≃ Fin 0 := finCongr (Nat.mul_zero m)
  rw [← Matrix.det_reindex_self e (generalizedFussCatalanMatrix m r 0)]
  exact Matrix.det_isEmpty

/-- Determinantal enumeration for general rational slopes $r / m$ without coprimality: for every
`m > 0` and all `r, n : ℕ`, the number of rational-slope Dyck paths from `(0, 0)` to
`(m * n, r * n)` weakly below `y = (r / m) * x` equals the determinant of the `(m * n) × (m * n)`
normalized upper Hessenberg matrix `generalizedFussCatalanMatrix m r n`. -/
theorem theorem3_generalizedFussCatalan_det_general {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    (Fintype.card (GeneralizedFussCatalanPath m r n) : ℤ) =
      (generalizedFussCatalanMatrix m r n).det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [card_rationalDyckPath_zero, det_generalizedFussCatalanMatrix_zero, Nat.cast_one]
  · exact card_generalizedFussCatalanPath_eq_det_via_theorem1 hm hn

/-- Determinantal and Bizley partition-sum representations of rational-slope generalized
Fuss--Catalan numbers: for coprime positive integers `m` and `r` and every `n : ℕ`, the
generalized Fuss--Catalan number `|GeneralizedFussCatalanPath m r n|` equals the determinant of
`generalizedFussCatalanMatrix m r n`, and its rational cast equals Bizley's partition sum
`Combinatorics.bizleySum m r n`. -/
theorem theorem3_generalizedFussCatalan_det {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) (n : ℕ) :
    (Fintype.card (GeneralizedFussCatalanPath m r n) : ℤ) =
      (generalizedFussCatalanMatrix m r n).det ∧
      ((generalizedFussCatalanMatrix m r n).det : ℚ) = Combinatorics.bizleySum m r n := by
  have hdet := theorem3_generalizedFussCatalan_det_general hm r n
  refine ⟨hdet, ?_⟩
  have hQ : ((generalizedFussCatalanMatrix m r n).det : ℚ) =
      (Fintype.card (GeneralizedFussCatalanPath m r n) : ℚ) := by
    exact_mod_cast hdet.symm
  rw [hQ, card_rationalDyckPath_eq_bizleySum hm hr hcop n]

/-- **Bizley Part-Multiplicity Determinant Formula**: for coprime positive integers `m` and `r`
and every `n : ℕ`, the determinant of `generalizedFussCatalanMatrix m r n` equals the weighted
part-multiplicity sum
`∑_{∑ i a_i = n} ∏_{i = 1}^n ((1 / (i (m + r))) * Nat.choose (i (m + r)) (i m))^{a_i} / a_i!`. -/
theorem det_generalizedFussCatalanMatrix_eq_bizleyWeightedSum {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (hcop : Nat.Coprime m r) (n : ℕ) :
    ((generalizedFussCatalanMatrix m r n).det : ℚ) =
      ∑ a ∈ (Finset.Icc 1 n).weightedFinsuppAntidiag (fun i ↦ ⟨max 1 i, by omega⟩) n,
        ∏ i ∈ Finset.Icc 1 n,
          (Combinatorics.bizleyTerm m r i) ^ (a i) / ((a i).factorial : ℚ) := by
  rw [(theorem3_generalizedFussCatalan_det hm hr hcop n).2,
    bizleySum_eq_weightedFinsuppAntidiag]

/-- Reindexing `generalizedFussCatalanMatrix 1 r n` along `1 * n = n` recovers the integer-slope
Fuss--Catalan Hessenberg matrix `fussCatalanHessenbergMatrix r n`. -/
theorem reindex_generalizedFussCatalanMatrix_one_left (r n : ℕ) :
    Matrix.reindex (finCongr (one_mul n)) (finCongr (one_mul n))
      (generalizedFussCatalanMatrix 1 r n) = fussCatalanHessenbergMatrix r n := by
  ext i j
  simp [Matrix.reindex_apply, generalizedFussCatalanMatrix_apply,
    fussCatalanHessenbergMatrix_apply]

/-- At `m = 1`, the determinant of `generalizedFussCatalanMatrix 1 r n` agrees with the
determinant of the $r$-Fuss--Catalan Hessenberg matrix `fussCatalanHessenbergMatrix r n`. -/
theorem det_generalizedFussCatalanMatrix_one_left (r n : ℕ) :
    (generalizedFussCatalanMatrix 1 r n).det = (fussCatalanHessenbergMatrix r n).det := by
  rw [← reindex_generalizedFussCatalanMatrix_one_left r n, Matrix.det_reindex_self]

/-- At `m = 1`, `Fintype.card (GeneralizedFussCatalanPath 1 r n)` recovers the `r`-Fuss--Catalan
number `Nat.fussCatalan r n`, matching `(generalizedFussCatalanMatrix 1 r n).det`. -/
theorem det_generalizedFussCatalanMatrix_one_left_eq_fussCatalan (r n : ℕ) :
    (generalizedFussCatalanMatrix 1 r n).det = (Nat.fussCatalan r n : ℤ) := by
  rw [← theorem3_generalizedFussCatalan_det_general Nat.zero_lt_one r n,
    card_rationalDyckPath_one_eq_fussCatalan]

/-- The case-split floor expression in the `FjsDyckpath` Maple procedure (`c[i] = ⌊r * i / m⌋` for
`i < m` and `⌊r * (i - m * ⌊i / m⌋) / m⌋ + r * ⌊i / m⌋` otherwise, 0-indexed) agrees identically
with `rationalSlopeUpperBound m r n`. -/
def mapleFjsBound (m r n : ℕ) (i : Fin (m * n)) : ℤ :=
  if i.val < m then
    ((r * i.val / m : ℕ) : ℤ)
  else
    ((r * (i.val - m * (i.val / m)) / m : ℕ) : ℤ) + (r : ℤ) * ((i.val / m : ℕ) : ℤ)

/-- Unfolding equation for `mapleFjsBound`. -/
theorem mapleFjsBound_def (m r n : ℕ) :
    mapleFjsBound m r n = fun i : Fin (m * n) ↦
      if i.val < m then
        ((r * i.val / m : ℕ) : ℤ)
      else
        ((r * (i.val - m * (i.val / m)) / m : ℕ) : ℤ) + (r : ℤ) * ((i.val / m : ℕ) : ℤ) := by
  rfl

/-- Pointwise evaluation of `mapleFjsBound`. -/
@[simp, grind =]
theorem mapleFjsBound_apply (m r n : ℕ) (i : Fin (m * n)) :
    mapleFjsBound m r n i =
      if i.val < m then
        ((r * i.val / m : ℕ) : ℤ)
      else
        ((r * (i.val - m * (i.val / m)) / m : ℕ) : ℤ) + (r : ℤ) * ((i.val / m : ℕ) : ℤ) := by
  rfl

/-- For `m > 0`, `mapleFjsBound m r n` agrees pointwise with `rationalSlopeUpperBound m r n`. -/
theorem mapleFjsBound_eq {m : ℕ} (hm : 0 < m) (r n : ℕ) (i : Fin (m * n)) :
    mapleFjsBound m r n i = rationalSlopeUpperBound m r n i := by
  rw [mapleFjsBound_apply]
  split_ifs with hlt
  · exact (rationalSlopeUpperBound_eq_natDiv hm r n i).symm
  · rw [rationalSlopeUpperBound_apply, add_comm]

end Theorem3

/-! ### Worked `7 × 7` Example `(m, r, n) = (7, 16, 1)` and Multiplicity `n = 2` Witness -/

section ConcreteExamples

/-- For `(m, r, n) = (7, 16, 1)`, the upper-boundary sequence `rationalSlopeUpperBound 7 16 1`
equals `![0, 2, 4, 6, 9, 11, 13]`. -/
theorem rationalSlopeUpperBound_7_16_1 :
    rationalSlopeUpperBound 7 16 1 = ![0, 2, 4, 6, 9, 11, 13] := by
  ext i
  fin_cases i <;> simp [rationalSlopeUpperBound_apply]

/-- For `(m, r, n) = (7, 16, 1)`, the shifted upper-boundary entries
`rationalSlopeUpperBound 7 16 1 i + 1` appearing as the upper binomial indices in each row of the
`7 × 7` matrix equal `![1, 3, 5, 7, 10, 12, 14]`. -/
theorem rationalSlopeUpperBound_add_one_7_16_1 (i : Fin (7 * 1)) :
    rationalSlopeUpperBound 7 16 1 i + 1 = (![1, 3, 5, 7, 10, 12, 14] : Fin 7 → ℤ) i := by
  fin_cases i <;> simp [rationalSlopeUpperBound_apply]

/-- Explicit `7 × 7` normalized upper Hessenberg binomial matrix displayed for `(m, r, n) =
(7, 16, 1)`, with row binomial indices `[1, 3, 5, 7, 10, 12, 14]` and column offsets `j - i + 1`.
-/
def exampleMatrix_7_16_1 : Matrix (Fin (7 * 1)) (Fin (7 * 1)) ℤ :=
  Matrix.of fun (i j : Fin (7 * 1)) ↦
    if (j : ℤ) - (i : ℤ) + 1 < 0 then 0
    else (Nat.choose ((![1, 3, 5, 7, 10, 12, 14] : Fin 7 → ℕ) i)
      ((j : ℤ) - (i : ℤ) + 1).toNat : ℤ)

/-- Unfolding equation for `exampleMatrix_7_16_1`. -/
theorem exampleMatrix_7_16_1_def :
    exampleMatrix_7_16_1 = Matrix.of fun (i j : Fin (7 * 1)) ↦
      if (j : ℤ) - (i : ℤ) + 1 < 0 then 0
      else (Nat.choose ((![1, 3, 5, 7, 10, 12, 14] : Fin 7 → ℕ) i)
        ((j : ℤ) - (i : ℤ) + 1).toNat : ℤ) := by
  rfl

/-- Entrywise evaluation of `exampleMatrix_7_16_1`. -/
@[simp, grind =]
theorem exampleMatrix_7_16_1_apply (i j : Fin (7 * 1)) :
    exampleMatrix_7_16_1 i j =
      if (j : ℤ) - (i : ℤ) + 1 < 0 then 0
      else (Nat.choose ((![1, 3, 5, 7, 10, 12, 14] : Fin 7 → ℕ) i)
        ((j : ℤ) - (i : ℤ) + 1).toNat : ℤ) := by
  rfl

/-- `generalizedFussCatalanMatrix 7 16 1` agrees entry-for-entry with the displayed `7 × 7`
binomial matrix `exampleMatrix_7_16_1` (including zero entries wherever `j - i + 1 > a_i + 1`,
such as columns `j ≥ 1` of row `0` and columns `j ≥ 4` of row `1`). -/
theorem generalizedFussCatalanMatrix_7_16_1_eq :
    generalizedFussCatalanMatrix 7 16 1 = exampleMatrix_7_16_1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generalizedFussCatalanMatrix_apply, rationalSlopeUpperBound_apply,
      exampleMatrix_7_16_1_apply, Int.posChoose_def, Nat.choose_succ_succ]

/-- Evaluation of Bizley's sum for `(m, r, n) = (7, 16, 1)`:
`bizleySum 7 16 1 = (1 / 23) * Nat.choose 23 7 = 10659`. -/
theorem bizleySum_7_16_1 : Combinatorics.bizleySum 7 16 1 = 10659 := by
  rw [bizleySum_one, bizleyTerm_def']
  have hchoose : Nat.choose (1 * (7 + 16)) (1 * 7) = 245157 := by decide
  rw [hchoose]
  norm_num

/-- There are `10659` East--North lattice paths from `(0, 0)` to `(7, 16)` staying weakly below
the line `y = (16 / 7) * x`. -/
theorem card_generalizedFussCatalanPath_7_16_1 :
    Fintype.card (GeneralizedFussCatalanPath 7 16 1) = 10659 := by
  have hQ : (Fintype.card (GeneralizedFussCatalanPath 7 16 1) : ℚ) = 10659 := by
    rw [card_rationalDyckPath_eq_bizleySum (by decide : 0 < 7) (by decide : 0 < 16)
      (by decide : Nat.Coprime 7 16) 1, bizleySum_7_16_1]
  exact_mod_cast hQ

/-- The determinant of the `7 × 7` normalized upper Hessenberg matrix
`generalizedFussCatalanMatrix 7 16 1` equals `10659`. -/
theorem det_generalizedFussCatalanMatrix_7_16_1 :
    (generalizedFussCatalanMatrix 7 16 1).det = 10659 := by
  rw [← theorem3_generalizedFussCatalan_det_general (by decide : 0 < 7) 16 1,
    card_generalizedFussCatalanPath_7_16_1]
  rfl

/-- Higher-multiplicity (`n = 2`) non-vacuity witness: there are `23` rational-slope Dyck paths
from `(0, 0)` to `(4, 6)` weakly below `y = (3 / 2) * x`. -/
theorem card_generalizedFussCatalanPath_2_3_2 :
    Fintype.card (GeneralizedFussCatalanPath 2 3 2) = 23 :=
  card_rationalDyckPath_two_three_two

/-- Higher-multiplicity (`n = 2`) determinant witness: the `4 × 4` normalized upper Hessenberg
matrix `generalizedFussCatalanMatrix 2 3 2` (with upper bounds `![0, 1, 3, 4]`) has determinant
`23`, matching Bizley's two-partition sum `(1 / 5 * C(5, 2))^2 / 2! + (1 / 10) * C(10, 4) =
2 + 21 = 23`. -/
theorem det_generalizedFussCatalanMatrix_2_3_2 :
    (generalizedFussCatalanMatrix 2 3 2).det = 23 := by
  rw [← theorem3_generalizedFussCatalan_det_general (by decide : 0 < 2) 3 2,
    card_generalizedFussCatalanPath_2_3_2]
  rfl

/-- Sharpness of the coprimality hypothesis in the Bizley identity of
`theorem3_generalizedFussCatalan_det`: while `(generalizedFussCatalanMatrix m r n).det` counts
`GeneralizedFussCatalanPath m r n` for all `m > 0`, `bizleySum m r n` can disagree (even taking
non-integer rational values) when `¬ Nat.Coprime m r`. -/
theorem exists_not_coprime_det_generalizedFussCatalanMatrix_ne_bizleySum :
    ∃ m r n : ℕ, 0 < m ∧ 0 < r ∧ 1 ≤ n ∧ ¬ Nat.Coprime m r ∧
      ((generalizedFussCatalanMatrix m r n).det : ℚ) ≠ Combinatorics.bizleySum m r n := by
  rcases exists_not_coprime_bizleySum_ne_card with ⟨m, r, n, hm, hr, hn, hncop, hne⟩
  refine ⟨m, r, n, hm, hr, hn, hncop, ?_⟩
  have hdet : ((generalizedFussCatalanMatrix m r n).det : ℚ) =
      (Fintype.card (GeneralizedFussCatalanPath m r n) : ℚ) := by
    exact_mod_cast (theorem3_generalizedFussCatalan_det_general hm r n).symm
  rw [hdet]
  exact hne.symm

end ConcreteExamples

end Papers.arxiv_1810_09170
