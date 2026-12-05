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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1810_09170.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Iterative Forward Elimination for Normalized Upper Hessenberg Matrices

Formalizes Section 4 of `arXiv:1810.09170` under standard Lean axioms: Feng's iterative forward
row-elimination algorithm reducing a normalized upper Hessenberg matrix over a field to upper
triangular form by successively adding the negative reciprocal of each pivot row's diagonal entry
times that row to the immediately following row.

## Main declarations

- `Papers.arxiv_1810_09170.hessenbergElimStep`, `Papers.arxiv_1810_09170.hessenbergElim`,
  `Papers.arxiv_1810_09170.hessenbergReduce`: forward elimination steps and full reduction.
- `Papers.arxiv_1810_09170.det_hessenbergElimStep`,
  `Papers.arxiv_1810_09170.det_hessenbergElim`,
  `Papers.arxiv_1810_09170.det_hessenbergReduce`,
  `Papers.arxiv_1810_09170.submatrix_castLE_hessenbergElim`: determinant invariance and
  commutation with leading principal submatrices.
- `Papers.arxiv_1810_09170.isUpperTriangular_hessenbergReduce`,
  `Papers.arxiv_1810_09170.prod_diag_hessenbergReduce_eq_leadingMinor`,
  `Papers.arxiv_1810_09170.det_eq_prod_diag_hessenbergReduce`: upper-triangularity and
  determinant evaluation under non-vanishing leading principal minors.
- `Papers.arxiv_1810_09170.isUpperTriangular_hessenbergReduce_krewerasMatrix`,
  `Papers.arxiv_1810_09170.det_krewerasMatrix_eq_prod_diag_hessenbergReduce`,
  `Papers.arxiv_1810_09170.diag_pos_hessenbergReduce_krewerasMatrix_rat`, and corollaries for
  `fussCatalanHessenbergMatrix` and `generalizedFussCatalanMatrix`.
- `Papers.arxiv_1810_09170.hessenbergReduce_example4x4`,
  `Papers.arxiv_1810_09170.det_example4x4`,
  `Papers.arxiv_1810_09170.hessenbergReduce_example9x9`,
  `Papers.arxiv_1810_09170.det_example9x9`,
  `Papers.arxiv_1810_09170.exists_zero_pivot_hessenbergReduce_not_upperTriangular`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1810.09170`), Section 4
(lines 356--414): forward elimination method (lines 358--366), `4 × 4` example (lines 368--385),
and `9 × 9` example (lines 387--413).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1810_09170

open Combinatorics Matrix

/-! ### Forward Row-Elimination Algorithm -/

section Algorithm

/-- Single forward elimination step at index `k`: when `k + 1 < n`, adds `-(A k k)⁻¹` times row
`k` to row `k + 1`; otherwise leaves `A` unchanged. -/
def hessenbergElimStep {K : Type*} [Field K] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  if hk : k + 1 < n then
    let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let i' : Fin n := ⟨k + 1, hk⟩
    A.updateRow i' (A i' + (-(A i i)⁻¹) • A i)
  else
    A

/-- Unfolding equation for `hessenbergElimStep`. -/
theorem hessenbergElimStep_def {K : Type*} [Field K] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    hessenbergElimStep k A =
      if hk : k + 1 < n then
        A.updateRow ⟨k + 1, hk⟩
          (A ⟨k + 1, hk⟩ +
            (-(A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹) •
              A ⟨k, Nat.lt_of_succ_lt hk⟩)
      else
        A := by
  rfl

/-- When `n ≤ k + 1`, `hessenbergElimStep k` leaves the matrix unchanged. -/
@[simp]
theorem hessenbergElimStep_of_ge {K : Type*} [Field K] {n : ℕ} {k : ℕ} (hk : n ≤ k + 1)
    (A : Matrix (Fin n) (Fin n) K) :
    hessenbergElimStep k A = A := by
  rw [hessenbergElimStep_def]
  split_ifs with h
  · omega
  · rfl

/-- Every row of `A` other than row `k + 1` is unchanged by `hessenbergElimStep k`. -/
theorem hessenbergElimStep_row_of_ne {K : Type*} [Field K] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) {i : Fin n} (hi : i.val ≠ k + 1) :
    hessenbergElimStep k A i = A i := by
  rw [hessenbergElimStep_def]
  split_ifs with hk
  · exact Matrix.updateRow_ne (fun h ↦ hi (congrArg Fin.val h))
  · rfl

/-- Every entry outside row `k + 1` is unchanged by `hessenbergElimStep k`. -/
@[simp]
theorem hessenbergElimStep_apply_of_ne {K : Type*} [Field K] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) {i : Fin n} (hi : i.val ≠ k + 1) (j : Fin n) :
    hessenbergElimStep k A i j = A i j :=
  congrFun (hessenbergElimStep_row_of_ne k A hi) j

/-- Evaluation of `hessenbergElimStep k` on the updated row `k + 1`. -/
@[simp]
theorem hessenbergElimStep_apply_succ {K : Type*} [Field K] {n : ℕ} {k : ℕ} (hk : k + 1 < n)
    (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    hessenbergElimStep k A ⟨k + 1, hk⟩ j =
      A ⟨k + 1, hk⟩ j -
        (A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ *
          A ⟨k, Nat.lt_of_succ_lt hk⟩ j := by
  rw [hessenbergElimStep_def]
  split_ifs
  rw [Matrix.updateRow_self]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]

/-- Iterative application of the first `s` forward elimination steps `0, 1, ..., s - 1`. -/
def hessenbergElim {K : Type*} [Field K] {n : ℕ} :
    ℕ → Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K
  | 0, A => A
  | s + 1, A => hessenbergElimStep s (hessenbergElim s A)

/-- Zero elimination steps leave the matrix unchanged. -/
@[simp]
theorem hessenbergElim_zero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    hessenbergElim 0 A = A := by
  rfl

/-- Applying `s + 1` elimination steps applies `hessenbergElimStep s` after `s` steps. -/
@[simp]
theorem hessenbergElim_succ {K : Type*} [Field K] {n : ℕ} (s : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    hessenbergElim (s + 1) A = hessenbergElimStep s (hessenbergElim s A) := by
  rfl

/-- Full forward Hessenberg row reduction applying `n - 1` consecutive elimination steps. -/
def hessenbergReduce {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  hessenbergElim (n - 1) A

/-- Unfolding equation for `hessenbergReduce`. -/
theorem hessenbergReduce_def {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    hessenbergReduce A = hessenbergElim (n - 1) A := by
  rfl

/-- Rows strictly below index `s` have not yet been modified after `s` elimination steps. -/
theorem hessenbergElim_row_of_gt {K : Type*} [Field K] {n : ℕ} (s : ℕ)
    (A : Matrix (Fin n) (Fin n) K) {i : Fin n} (hi : s < i.val) :
    hessenbergElim s A i = A i := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [hessenbergElim_succ, hessenbergElimStep_row_of_ne s _ (by omega)]
    exact ih (by omega)

/-- Rows with index at most `s` are frozen during all subsequent elimination steps `t ≥ s`. -/
theorem hessenbergElim_row_of_le {K : Type*} [Field K] {n : ℕ} {s t : ℕ} (hst : s ≤ t)
    (A : Matrix (Fin n) (Fin n) K) {i : Fin n} (hi : i.val ≤ s) :
    hessenbergElim t A i = hessenbergElim s A i := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ m hsm ih =>
    rw [hessenbergElim_succ, hessenbergElimStep_row_of_ne m _ (by omega)]
    exact ih

/-- Any number of elimination steps `s ≥ n - 1` produces the same matrix as `hessenbergReduce`. -/
theorem hessenbergElim_of_pred_le {K : Type*} [Field K] {n s : ℕ} (hs : n - 1 ≤ s)
    (A : Matrix (Fin n) (Fin n) K) :
    hessenbergElim s A = hessenbergReduce A := by
  rw [hessenbergReduce_def]
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ n =>
      rw [hessenbergElim_succ, hessenbergElimStep_of_ge (by omega), ih]

/-- Row `i` of `hessenbergReduce A` already stabilizes after `s` steps whenever `i.val ≤ s < n`. -/
theorem hessenbergReduce_row_eq_hessenbergElim {K : Type*} [Field K] {n s : ℕ} (hs : s < n)
    (A : Matrix (Fin n) (Fin n) K) {i : Fin n} (hi : i.val ≤ s) :
    hessenbergReduce A i = hessenbergElim s A i := by
  rw [hessenbergReduce_def]
  exact hessenbergElim_row_of_le (by omega) A hi

/-- Row `0` of `hessenbergReduce A` equals row `0` of `A`. -/
theorem hessenbergReduce_apply_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    hessenbergReduce A ⟨0, hn⟩ j = A ⟨0, hn⟩ j :=
  congrFun (hessenbergReduce_row_eq_hessenbergElim hn A (i := ⟨0, hn⟩) (Nat.le_refl 0)) j

/-- Direct row-by-row recurrence satisfied by `hessenbergReduce A`: row `k + 1` is obtained from
row `k + 1` of `A` and the already-reduced row `k`. -/
theorem hessenbergReduce_apply_succ {K : Type*} [Field K] {n k : ℕ} (hk : k + 1 < n)
    (A : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    hessenbergReduce A ⟨k + 1, hk⟩ j =
      A ⟨k + 1, hk⟩ j -
        (hessenbergReduce A ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ *
          hessenbergReduce A ⟨k, Nat.lt_of_succ_lt hk⟩ j := by
  have h1 : hessenbergReduce A ⟨k + 1, hk⟩ j = hessenbergElim (k + 1) A ⟨k + 1, hk⟩ j :=
    congrFun (hessenbergReduce_row_eq_hessenbergElim hk A (i := ⟨k + 1, hk⟩) (Nat.le_refl _)) j
  have h2 : hessenbergReduce A ⟨k, Nat.lt_of_succ_lt hk⟩ =
      hessenbergElim k A ⟨k, Nat.lt_of_succ_lt hk⟩ :=
    hessenbergReduce_row_eq_hessenbergElim (Nat.lt_of_succ_lt hk) A
      (i := ⟨k, Nat.lt_of_succ_lt hk⟩) (Nat.le_refl _)
  have h3 : hessenbergElim k A ⟨k + 1, hk⟩ j = A ⟨k + 1, hk⟩ j :=
    congrFun (hessenbergElim_row_of_gt k A (i := ⟨k + 1, hk⟩) (Nat.lt_succ_self k)) j
  rw [h1, hessenbergElim_succ, hessenbergElimStep_apply_succ hk, h3, h2]

/-- Characterization of `hessenbergReduce A` by the row-0 initial condition and the single-step
forward recurrence. -/
theorem hessenbergReduce_eq_of_rec {K : Type*} [Field K] {n : ℕ}
    {A E : Matrix (Fin n) (Fin n) K}
    (h0 : ∀ (hn : 0 < n) (j : Fin n), E ⟨0, hn⟩ j = A ⟨0, hn⟩ j)
    (hsucc : ∀ (k : ℕ) (hk : k + 1 < n) (j : Fin n),
      E ⟨k + 1, hk⟩ j =
        A ⟨k + 1, hk⟩ j -
          (E ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ *
            E ⟨k, Nat.lt_of_succ_lt hk⟩ j) :
    hessenbergReduce A = E := by
  ext ⟨i, hi⟩ j
  induction i generalizing j with
  | zero => rw [hessenbergReduce_apply_zero hi, h0 hi j]
  | succ k ih =>
    have hk : k < n := Nat.lt_of_succ_lt hi
    rw [hessenbergReduce_apply_succ hi, hsucc k hi j, ih hk ⟨k, hk⟩, ih hk j]

end Algorithm

/-! ### Determinant Invariance and Principal Submatrix Commutation -/

section Invariance

/-- Each single forward elimination step preserves the determinant. -/
theorem det_hessenbergElimStep {K : Type*} [Field K] {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    (hessenbergElimStep k A).det = A.det := by
  rw [hessenbergElimStep_def]
  split_ifs with hk
  · exact Matrix.det_updateRow_add_smul_self A
      (i := ⟨k + 1, hk⟩) (j := ⟨k, Nat.lt_of_succ_lt hk⟩) (by simp [Fin.ext_iff]) _
  · rfl

/-- Applying `s` forward elimination steps preserves the determinant. -/
theorem det_hessenbergElim {K : Type*} [Field K] {n : ℕ} (s : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    (hessenbergElim s A).det = A.det := by
  induction s with
  | zero => rfl
  | succ s ih => rw [hessenbergElim_succ, det_hessenbergElimStep, ih]

/-- Full forward Hessenberg row reduction preserves the determinant. -/
theorem det_hessenbergReduce {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (hessenbergReduce A).det = A.det := by
  rw [hessenbergReduce_def, det_hessenbergElim]

/-- A single forward elimination step commutes with taking a leading principal submatrix. -/
theorem submatrix_castLE_hessenbergElimStep {K : Type*} [Field K] {n m : ℕ} (hm : m ≤ n) (k : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    (hessenbergElimStep k A).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      hessenbergElimStep k (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
  ext i j
  simp only [Matrix.submatrix_apply]
  by_cases hkm : k + 1 < m
  · have hkn : k + 1 < n := lt_of_lt_of_le hkm hm
    by_cases hi : i.val = k + 1
    · have hi_eq : i = ⟨k + 1, hkm⟩ := Fin.ext hi
      subst hi_eq
      have hcast : Fin.castLE hm ⟨k + 1, hkm⟩ = (⟨k + 1, hkn⟩ : Fin n) := rfl
      rw [hcast, hessenbergElimStep_apply_succ hkn, hessenbergElimStep_apply_succ hkm]
      rfl
    · rw [hessenbergElimStep_apply_of_ne k A (by simpa using hi),
        hessenbergElimStep_apply_of_ne k _ hi]
      rfl
  · have hge : m ≤ k + 1 := Nat.not_lt.mp hkm
    rw [hessenbergElimStep_of_ge hge,
      hessenbergElimStep_apply_of_ne k A (by simp only [Fin.val_castLE]; omega)]
    rfl

/-- Prefix forward elimination commutes with taking a leading principal submatrix. -/
theorem submatrix_castLE_hessenbergElim {K : Type*} [Field K] {n m : ℕ} (hm : m ≤ n) (s : ℕ)
    (A : Matrix (Fin n) (Fin n) K) :
    (hessenbergElim s A).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      hessenbergElim s (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [hessenbergElim_succ, submatrix_castLE_hessenbergElimStep hm s, ih, hessenbergElim_succ]

/-- Full forward reduction commutes with taking a leading principal submatrix. -/
theorem submatrix_castLE_hessenbergReduce {K : Type*} [Field K] {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) K) :
    (hessenbergReduce A).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      hessenbergReduce (A.submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
  rw [hessenbergReduce_def, submatrix_castLE_hessenbergElim hm (n - 1),
    hessenbergElim_of_pred_le (Nat.sub_le_sub_right hm 1)]

end Invariance

/-! ### Main Reduction Theorems -/

section Reduction

private lemma hessenbergElim_eq_zero_of_le_of_lt {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K}
    (hH : IsNormalizedUpperHessenberg A)
    (hminors : ∀ k : ℕ, (hk : 1 ≤ k) → (hkn : k < n) →
      (A.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)).det ≠ 0) :
    ∀ s : ℕ, (hs : s < n) → ∀ i j : Fin n, i.val ≤ s → j < i → hessenbergElim s A i j = 0 := by
  intro s
  induction s with
  | zero =>
    intro _ i j hi hji
    have : j.val < i.val := hji
    omega
  | succ s ih =>
    intro hs1 i j hi hji
    have hs : s < n := Nat.lt_of_succ_lt hs1
    by_cases his : i.val ≤ s
    · rw [hessenbergElim_succ, hessenbergElimStep_apply_of_ne s _ (by omega)]
      exact ih hs i j his hji
    · have hi_eq : i = ⟨s + 1, hs1⟩ := Fin.ext (by dsimp; omega)
      subst hi_eq
      have hrow : hessenbergElim s A ⟨s + 1, hs1⟩ j = A ⟨s + 1, hs1⟩ j :=
        congrFun (hessenbergElim_row_of_gt s A (i := ⟨s + 1, hs1⟩) (Nat.lt_succ_self s)) j
      rw [hessenbergElim_succ, hessenbergElimStep_apply_succ hs1, hrow]
      have hjle : j.val ≤ s := Nat.lt_succ_iff.mp hji
      by_cases hjs : j.val < s
      · have hA0 : A ⟨s + 1, hs1⟩ j = 0 := hH.apply_eq_zero (by dsimp; omega)
        have hB0 : hessenbergElim s A ⟨s, hs⟩ j = 0 := ih hs ⟨s, hs⟩ j (Nat.le_refl s) hjs
        rw [hA0, hB0, mul_zero, sub_zero]
      · have hj_eq : j = ⟨s, hs⟩ := Fin.ext (by dsimp; omega)
        subst hj_eq
        have hA1 : A ⟨s + 1, hs1⟩ ⟨s, hs⟩ = 1 := hH.subdiag_eq_one rfl
        have hpivot : hessenbergElim s A ⟨s, hs⟩ ⟨s, hs⟩ ≠ 0 := by
          let M : Matrix (Fin (s + 1)) (Fin (s + 1)) K :=
            (hessenbergElim s A).submatrix (Fin.castLE hs1.le) (Fin.castLE hs1.le)
          have hM_tri : M.IsUpperTriangular := fun a b hba ↦
            ih hs (Fin.castLE hs1.le a) (Fin.castLE hs1.le b) (Nat.le_of_lt_succ a.isLt) hba
          have hM_det : M.det ≠ 0 := by
            have hcomm : M = hessenbergElim s
                (A.submatrix (Fin.castLE hs1.le) (Fin.castLE hs1.le)) :=
              submatrix_castLE_hessenbergElim hs1.le s A
            rw [hcomm, det_hessenbergElim]
            exact hminors (s + 1) (Nat.succ_pos s) hs1
          have hdiag := (hM_tri.det_ne_zero_iff.mp hM_det) ⟨s, Nat.lt_succ_self s⟩
          simpa [M, Matrix.diag_apply] using hdiag
        rw [hA1, inv_mul_cancel₀ hpivot, sub_self]

/-- Forward Hessenberg elimination reduces any normalized upper Hessenberg matrix with
non-vanishing leading principal minors to an upper triangular matrix. -/
theorem isUpperTriangular_hessenbergReduce {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K}
    (hH : IsNormalizedUpperHessenberg A)
    (hminors : ∀ k : ℕ, (hk : 1 ≤ k) → (hkn : k < n) →
      (A.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)).det ≠ 0) :
    (hessenbergReduce A).IsUpperTriangular := by
  intro i j hji
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [hessenbergReduce_def]
    exact hessenbergElim_eq_zero_of_le_of_lt hH hminors m (Nat.lt_succ_self m) i j
      (Nat.le_of_lt_succ i.isLt) hji

/-- The product of the first `k` diagonal entries of `hessenbergReduce A` equals the `k × k`
leading principal minor of `A`. -/
theorem prod_diag_hessenbergReduce_eq_leadingMinor {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K}
    (hH : IsNormalizedUpperHessenberg A)
    (hminors : ∀ k : ℕ, (hk : 1 ≤ k) → (hkn : k < n) →
      (A.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)).det ≠ 0)
    {k : ℕ} (hk : k ≤ n) :
    ∏ i : Fin k, (hessenbergReduce A) (Fin.castLE hk i) (Fin.castLE hk i) =
      (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  have htri : ((hessenbergReduce A).submatrix (Fin.castLE hk)
      (Fin.castLE hk)).IsUpperTriangular :=
    fun _ _ hji ↦ isUpperTriangular_hessenbergReduce hH hminors hji
  calc
    ∏ i : Fin k, (hessenbergReduce A) (Fin.castLE hk i) (Fin.castLE hk i)
        = ∏ i : Fin k, ((hessenbergReduce A).submatrix (Fin.castLE hk) (Fin.castLE hk)) i i := rfl
    _ = ((hessenbergReduce A).submatrix (Fin.castLE hk) (Fin.castLE hk)).det :=
        (Matrix.det_of_isUpperTriangular htri).symm
    _ = (hessenbergReduce (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det := by
        rw [submatrix_castLE_hessenbergReduce hk]
    _ = (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := det_hessenbergReduce _

/-- The determinant of a normalized upper Hessenberg matrix with non-vanishing leading principal
minors equals the product of the main diagonal entries of `hessenbergReduce A`. -/
theorem det_eq_prod_diag_hessenbergReduce {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K}
    (hH : IsNormalizedUpperHessenberg A)
    (hminors : ∀ k : ℕ, (hk : 1 ≤ k) → (hkn : k < n) →
      (A.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)).det ≠ 0) :
    A.det = ∏ i : Fin n, (hessenbergReduce A) i i := by
  rw [← det_hessenbergReduce A,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_hessenbergReduce hH hminors)]

/-- Each diagonal entry `(hessenbergReduce A) i i` links the consecutive leading principal minors
of sizes `i` and `i + 1`. -/
theorem leadingMinor_succ_eq_mul_diag_hessenbergReduce {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K}
    (hH : IsNormalizedUpperHessenberg A)
    (hminors : ∀ k : ℕ, (hk : 1 ≤ k) → (hkn : k < n) →
      (A.submatrix (Fin.castLE hkn.le) (Fin.castLE hkn.le)).det ≠ 0)
    (i : Fin n) :
    (A.submatrix (Fin.castLE (Nat.succ_le_of_lt i.isLt))
        (Fin.castLE (Nat.succ_le_of_lt i.isLt))).det =
      (A.submatrix (Fin.castLE i.isLt.le) (Fin.castLE i.isLt.le)).det *
        (hessenbergReduce A) i i := by
  rw [← prod_diag_hessenbergReduce_eq_leadingMinor hH hminors (Nat.succ_le_of_lt i.isLt),
    ← prod_diag_hessenbergReduce_eq_leadingMinor hH hminors i.isLt.le, Fin.prod_univ_castSucc]
  rfl

end Reduction

/-! ### Unconditional Elimination for Kreweras and Fuss--Catalan Matrices -/

section CombinatorialApplications

private lemma krewerasMatrix_map_leadingMinor_eq {K : Type*} [Field K] {n : ℕ}
    (a b : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    (((krewerasMatrix a b).map (Int.cast : ℤ → K)).submatrix
        (Fin.castLE hk) (Fin.castLE hk)).det =
      ((krewerasMatrix (a ∘ Fin.castLE hk) (b ∘ Fin.castLE hk)).det : K) := by
  have hmap : ((krewerasMatrix a b).map (Int.cast : ℤ → K)).submatrix
        (Fin.castLE hk) (Fin.castLE hk) =
      (Int.castRingHom K).mapMatrix
        ((krewerasMatrix a b).submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
    ext i j
    rfl
  rw [hmap, ← RingHom.map_det (Int.castRingHom K), submatrix_castLE_krewerasMatrix a b hk]
  rfl

private lemma krewerasMatrix_map_leadingMinor_ne_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i)
    (k : ℕ) (hkn : k < n) :
    (((krewerasMatrix a b).map (Int.cast : ℤ → K)).submatrix
        (Fin.castLE hkn.le) (Fin.castLE hkn.le)).det ≠ 0 := by
  rw [krewerasMatrix_map_leadingMinor_eq a b hkn.le]
  have h1 : 1 ≤ (krewerasMatrix (a ∘ Fin.castLE hkn.le) (b ∘ Fin.castLE hkn.le)).det :=
    one_le_det_krewerasMatrix (fun _ _ h ↦ ha h) (fun _ _ h ↦ hb h) (fun i ↦ hab _)
  exact Int.cast_ne_zero.mpr (by omega)

private lemma krewerasMatrix_leadingMinor_pos_rat {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) {k : ℕ} (hk : k ≤ n) :
    (0 : ℚ) < ((krewerasMatrix (a ∘ Fin.castLE hk) (b ∘ Fin.castLE hk)).det : ℚ) := by
  have h1 : 1 ≤ (krewerasMatrix (a ∘ Fin.castLE hk) (b ∘ Fin.castLE hk)).det :=
    one_le_det_krewerasMatrix (fun _ _ h ↦ ha h) (fun _ _ h ↦ hb h) (fun j ↦ hab _)
  exact_mod_cast (show (0 : ℤ) < _ by omega)

/-- Over any field of characteristic zero, forward Hessenberg elimination unconditionally reduces
every Kreweras matrix with weakly increasing `a, b` and `b ≤ a` to upper triangular form. -/
theorem isUpperTriangular_hessenbergReduce_krewerasMatrix {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    (hessenbergReduce ((krewerasMatrix a b).map (Int.cast : ℤ → K))).IsUpperTriangular :=
  isUpperTriangular_hessenbergReduce
    ((isNormalizedUpperHessenberg_krewerasMatrix ha hab).map Int.cast_zero Int.cast_one)
    fun k _ hkn ↦ krewerasMatrix_map_leadingMinor_ne_zero ha hb hab k hkn

/-- Over any field of characteristic zero, the determinant of a Kreweras matrix equals the product
of the main diagonal entries of its forward Hessenberg reduction. -/
theorem det_krewerasMatrix_eq_prod_diag_hessenbergReduce {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) :
    ((krewerasMatrix a b).det : K) =
      ∏ i : Fin n, (hessenbergReduce ((krewerasMatrix a b).map (Int.cast : ℤ → K))) i i := by
  have hmap : ((krewerasMatrix a b).det : K) =
      ((krewerasMatrix a b).map (Int.cast : ℤ → K)).det := by
    simpa using RingHom.map_det (Int.castRingHom K) (krewerasMatrix a b)
  rw [hmap]
  exact det_eq_prod_diag_hessenbergReduce
    ((isNormalizedUpperHessenberg_krewerasMatrix ha hab).map Int.cast_zero Int.cast_one)
    fun k _ hkn ↦ krewerasMatrix_map_leadingMinor_ne_zero ha hb hab k hkn

/-- Over `ℚ`, every main diagonal entry of the forward Hessenberg reduction of a Kreweras matrix
is strictly positive. -/
theorem diag_pos_hessenbergReduce_krewerasMatrix_rat {n : ℕ} {a b : Fin n → ℤ}
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ i, b i ≤ a i) (i : Fin n) :
    0 < (hessenbergReduce ((krewerasMatrix a b).map (Int.cast : ℤ → ℚ))) i i := by
  have hrel := leadingMinor_succ_eq_mul_diag_hessenbergReduce
    ((isNormalizedUpperHessenberg_krewerasMatrix ha hab).map Int.cast_zero Int.cast_one)
    (fun k _ hkn ↦ krewerasMatrix_map_leadingMinor_ne_zero (K := ℚ) ha hb hab k hkn) i
  rw [krewerasMatrix_map_leadingMinor_eq a b (Nat.succ_le_of_lt i.isLt),
    krewerasMatrix_map_leadingMinor_eq a b i.isLt.le] at hrel
  have hprev := krewerasMatrix_leadingMinor_pos_rat ha hb hab i.isLt.le
  have hcurr := krewerasMatrix_leadingMinor_pos_rat ha hb hab (Nat.succ_le_of_lt i.isLt)
  rw [hrel] at hcurr
  exact pos_of_mul_pos_right hcurr hprev.le

/-- Over any field of characteristic zero, forward Hessenberg elimination reduces
`fussCatalanHessenbergMatrix k n` to an upper triangular matrix. -/
theorem isUpperTriangular_hessenbergReduce_fussCatalanHessenbergMatrix
    {K : Type*} [Field K] [CharZero K] (k n : ℕ) :
    (hessenbergReduce
      ((fussCatalanHessenbergMatrix k n).map (Int.cast : ℤ → K))).IsUpperTriangular := by
  rw [fussCatalanHessenbergMatrix_def]
  exact isUpperTriangular_hessenbergReduce_krewerasMatrix
    (monotone_fussCatalanUpperBound k n) monotone_const (fussCatalanUpperBound_nonneg k n)

/-- Over any field of characteristic zero, the determinant of `fussCatalanHessenbergMatrix k n`
equals the product of the main diagonal entries of its forward Hessenberg reduction. -/
theorem det_fussCatalanHessenbergMatrix_eq_prod_diag_hessenbergReduce
    {K : Type*} [Field K] [CharZero K] (k n : ℕ) :
    ((fussCatalanHessenbergMatrix k n).det : K) =
      ∏ i : Fin n,
        (hessenbergReduce ((fussCatalanHessenbergMatrix k n).map (Int.cast : ℤ → K))) i i := by
  rw [fussCatalanHessenbergMatrix_def]
  exact det_krewerasMatrix_eq_prod_diag_hessenbergReduce
    (monotone_fussCatalanUpperBound k n) monotone_const (fussCatalanUpperBound_nonneg k n)

/-- Over `ℚ`, every main diagonal entry of the forward Hessenberg reduction of
`fussCatalanHessenbergMatrix k n` is strictly positive. -/
theorem diag_pos_hessenbergReduce_fussCatalanHessenbergMatrix_rat (k n : ℕ) (i : Fin n) :
    0 < (hessenbergReduce
      ((fussCatalanHessenbergMatrix k n).map (Int.cast : ℤ → ℚ))) i i := by
  rw [fussCatalanHessenbergMatrix_def]
  exact diag_pos_hessenbergReduce_krewerasMatrix_rat
    (monotone_fussCatalanUpperBound k n) monotone_const (fussCatalanUpperBound_nonneg k n) i

/-- Over any field of characteristic zero, forward Hessenberg elimination reduces
`generalizedFussCatalanMatrix m r n` (`0 < m`) to an upper triangular matrix. -/
theorem isUpperTriangular_hessenbergReduce_generalizedFussCatalanMatrix
    {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    (hessenbergReduce
      ((generalizedFussCatalanMatrix m r n).map (Int.cast : ℤ → K))).IsUpperTriangular := by
  rw [generalizedFussCatalanMatrix_def]
  exact isUpperTriangular_hessenbergReduce_krewerasMatrix
    (monotone_rationalSlopeUpperBound hm r n) monotone_const (rationalSlopeUpperBound_nonneg m r n)

/-- Over any field of characteristic zero, the determinant of `generalizedFussCatalanMatrix m r n`
(`0 < m`) equals the product of the main diagonal entries of its forward Hessenberg reduction. -/
theorem det_generalizedFussCatalanMatrix_eq_prod_diag_hessenbergReduce
    {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 0 < m) (r n : ℕ) :
    ((generalizedFussCatalanMatrix m r n).det : K) =
      ∏ i : Fin (m * n),
        (hessenbergReduce
          ((generalizedFussCatalanMatrix m r n).map (Int.cast : ℤ → K))) i i := by
  rw [generalizedFussCatalanMatrix_def]
  exact det_krewerasMatrix_eq_prod_diag_hessenbergReduce
    (monotone_rationalSlopeUpperBound hm r n) monotone_const (rationalSlopeUpperBound_nonneg m r n)

/-- Over `ℚ`, every main diagonal entry of the forward Hessenberg reduction of
`generalizedFussCatalanMatrix m r n` (`0 < m`) is strictly positive. -/
theorem diag_pos_hessenbergReduce_generalizedFussCatalanMatrix_rat
    {m : ℕ} (hm : 0 < m) (r n : ℕ) (i : Fin (m * n)) :
    0 < (hessenbergReduce
      ((generalizedFussCatalanMatrix m r n).map (Int.cast : ℤ → ℚ))) i i := by
  rw [generalizedFussCatalanMatrix_def]
  exact diag_pos_hessenbergReduce_krewerasMatrix_rat
    (monotone_rationalSlopeUpperBound hm r n) monotone_const
    (rationalSlopeUpperBound_nonneg m r n) i

end CombinatorialApplications

/-! ### Worked Examples and Sharpness Counterexample -/

section Examples

/-- The exact reduced `4 × 4` upper triangular rational matrix obtained by forward Hessenberg
elimination on `generalizedFussCatalanMatrix 2 1 2`. -/
def example4x4Reduced : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 3 => 1
    | 2, 2 => 2
    | 3, 3 => 3 / 2
    | _, _ => 0

/-- Unfolding equation for `example4x4Reduced`. -/
theorem example4x4Reduced_def :
    example4x4Reduced = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 3 => 1
      | 2, 2 => 2
      | 3, 3 => 3 / 2
      | _, _ => 0 := by
  rfl

/-- Entrywise evaluation of `example4x4Reduced`. -/
@[simp, grind =]
theorem example4x4Reduced_apply (i j : Fin 4) :
    example4x4Reduced i j =
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 3 => 1
      | 2, 2 => 2
      | 3, 3 => 3 / 2
      | _, _ => 0 := by
  rfl

/-- Forward Hessenberg elimination reduces `generalizedFussCatalanMatrix 2 1 2` entrywise to
`example4x4Reduced`. -/
theorem hessenbergReduce_example4x4 :
    hessenbergReduce ((generalizedFussCatalanMatrix 2 1 2).map (Int.cast : ℤ → ℚ)) =
      example4x4Reduced := by
  refine hessenbergReduce_eq_of_rec ?_ ?_
  · intro _ j
    fin_cases j <;>
      simp [example4x4Reduced_apply, generalizedFussCatalanMatrix_apply,
        rationalSlopeUpperBound_apply, Int.posChoose_def, Nat.choose_succ_succ]
  · intro k hk j
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> fin_cases j <;>
      simp [example4x4Reduced_apply, generalizedFussCatalanMatrix_apply,
        rationalSlopeUpperBound_apply, Int.posChoose_def, Nat.choose_succ_succ]
    norm_num

/-- The product of the main diagonal entries of `example4x4Reduced` equals `3`. -/
theorem prod_diag_example4x4 : ∏ i : Fin 4, example4x4Reduced i i = 3 := by
  simp [Fin.prod_univ_four, example4x4Reduced_apply]
  norm_num

/-- The determinant of `generalizedFussCatalanMatrix 2 1 2` equals `3`. -/
theorem det_example4x4 : (generalizedFussCatalanMatrix 2 1 2).det = 3 := by
  have hQ : ((generalizedFussCatalanMatrix 2 1 2).det : ℚ) = 3 := by
    rw [det_generalizedFussCatalanMatrix_eq_prod_diag_hessenbergReduce Nat.zero_lt_two 1 2]
    change ∏ i : Fin 4,
      (hessenbergReduce ((generalizedFussCatalanMatrix 2 1 2).map (Int.cast : ℤ → ℚ))) i i = 3
    rw [hessenbergReduce_example4x4, prod_diag_example4x4]
  exact_mod_cast hQ

/-- The `9 × 9` Kreweras matrix of the second worked example, with upper-boundary sequence
`[0, 0, 0, 1, 1, 2, 2, 2, 3]` and zero lower boundary. -/
def example9x9Matrix : Matrix (Fin 9) (Fin 9) ℤ :=
  krewerasMatrix ![0, 0, 0, 1, 1, 2, 2, 2, 3] 0

/-- Unfolding equation for `example9x9Matrix`. -/
theorem example9x9Matrix_def :
    example9x9Matrix = krewerasMatrix ![0, 0, 0, 1, 1, 2, 2, 2, 3] 0 := by
  rfl

/-- Entrywise evaluation of `example9x9Matrix`. -/
@[simp, grind =]
theorem example9x9Matrix_apply (i j : Fin 9) :
    example9x9Matrix i j =
      Int.posChoose ((![0, 0, 0, 1, 1, 2, 2, 2, 3] : Fin 9 → ℤ) i + 1)
        ((j : ℤ) - (i : ℤ) + 1) := by
  simp [example9x9Matrix_def]

/-- The exact reduced `9 × 9` upper triangular rational matrix obtained by forward Hessenberg
elimination on `example9x9Matrix`. -/
def example9x9Reduced : Matrix (Fin 9) (Fin 9) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 4 | 4, 5 | 5, 7 | 6, 8 => 1
    | 3, 3 => 2
    | 4, 4 => 3 / 2
    | 5, 5 => 7 / 3
    | 5, 6 => 3
    | 6, 6 => 12 / 7
    | 6, 7 => 18 / 7
    | 7, 7 => 18 / 12
    | 7, 8 => 29 / 12
    | 8, 8 => 43 / 18
    | _, _ => 0

/-- Unfolding equation for `example9x9Reduced`. -/
theorem example9x9Reduced_def :
    example9x9Reduced = Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 2 | 3, 4 | 4, 5 | 5, 7 | 6, 8 => 1
      | 3, 3 => 2
      | 4, 4 => 3 / 2
      | 5, 5 => 7 / 3
      | 5, 6 => 3
      | 6, 6 => 12 / 7
      | 6, 7 => 18 / 7
      | 7, 7 => 18 / 12
      | 7, 8 => 29 / 12
      | 8, 8 => 43 / 18
      | _, _ => 0 := by
  rfl

/-- Entrywise evaluation of `example9x9Reduced`. -/
@[simp, grind =]
theorem example9x9Reduced_apply (i j : Fin 9) :
    example9x9Reduced i j =
      match i.val, j.val with
      | 0, 0 | 1, 1 | 2, 2 | 3, 4 | 4, 5 | 5, 7 | 6, 8 => 1
      | 3, 3 => 2
      | 4, 4 => 3 / 2
      | 5, 5 => 7 / 3
      | 5, 6 => 3
      | 6, 6 => 12 / 7
      | 6, 7 => 18 / 7
      | 7, 7 => 18 / 12
      | 7, 8 => 29 / 12
      | 8, 8 => 43 / 18
      | _, _ => 0 := by
  rfl

/-- Forward Hessenberg elimination reduces `example9x9Matrix` entrywise to `example9x9Reduced`. -/
theorem hessenbergReduce_example9x9 :
    hessenbergReduce (example9x9Matrix.map (Int.cast : ℤ → ℚ)) = example9x9Reduced := by
  refine hessenbergReduce_eq_of_rec ?_ ?_
  · intro _ j
    fin_cases j <;>
      simp [example9x9Reduced_apply, example9x9Matrix_apply, Int.posChoose_def,
        Nat.choose_succ_succ]
  · intro k hk j
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
      simp [example9x9Reduced_apply, example9x9Matrix_apply, Int.posChoose_def,
        Nat.choose_succ_succ] <;>
      norm_num

/-- The product of the main diagonal entries of `example9x9Reduced` equals `43`. -/
theorem prod_diag_example9x9 : ∏ i : Fin 9, example9x9Reduced i i = 43 := by
  simp [Fin.prod_univ_succ, example9x9Reduced_apply]
  norm_num

/-- The determinant of `example9x9Matrix` equals `43`. -/
theorem det_example9x9 : example9x9Matrix.det = 43 := by
  have hmono : Monotone (![0, 0, 0, 1, 1, 2, 2, 2, 3] : Fin 9 → ℤ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hnonneg : ∀ i : Fin 9, (0 : ℤ) ≤ (![0, 0, 0, 1, 1, 2, 2, 2, 3] : Fin 9 → ℤ) i := by
    intro i
    fin_cases i <;> decide
  have hQ : (example9x9Matrix.det : ℚ) = 43 := by
    rw [example9x9Matrix_def,
      det_krewerasMatrix_eq_prod_diag_hessenbergReduce (b := 0) hmono monotone_const hnonneg,
      ← example9x9Matrix_def, hessenbergReduce_example9x9, prod_diag_example9x9]
  exact_mod_cast hQ

/-- Sharpness counterexample: without non-vanishing leading principal minors, forward Hessenberg
elimination fails to reduce even a nonsingular `2 × 2` normalized upper Hessenberg matrix to upper
triangular form. -/
theorem exists_zero_pivot_hessenbergReduce_not_upperTriangular :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      IsNormalizedUpperHessenberg A ∧ ¬ (hessenbergReduce A).IsUpperTriangular := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 | 1, 0 => 1
    | _, _ => 0
  refine ⟨A, ?_, ?_⟩
  · rw [isNormalizedUpperHessenberg_iff]
    refine ⟨Matrix.isUpperHessenberg_fin_iff.mpr fun i j hij ↦ by omega, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    rfl
  · intro htri
    have h0 : hessenbergReduce A 1 0 = 0 := htri (by decide : (0 : Fin 2) < 1)
    have h1 : hessenbergReduce A 1 0 = 1 := by
      change hessenbergReduce A ⟨1, by decide⟩ ⟨0, by decide⟩ = 1
      rw [hessenbergReduce_apply_succ (k := 0) (by decide),
        hessenbergReduce_apply_zero (by decide)]
      simp [A]
    norm_num [h1] at h0

end Examples

end Papers.arxiv_1810_09170
