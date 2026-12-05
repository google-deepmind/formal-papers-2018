module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_07422.MongeDefs
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Distribution Matrices, Sub-Permutation Matrices, and Active Compression

This module formalizes Section 4's distribution matrices, permutation matrices, sparse
sub-permutation representation (`SubPerm`), and partial-map inversion helpers
(`main.tex:570-620`) of Gawrychowski, Manea, and Serafin, "Fast and Longest Rollercoasters"
(`arXiv:1810.07422`):
1. **Definition 1** (`main.tex:570-573`): distribution matrix
   `A^Σ[x, y] = ∑_{i ≥ x, j < y} A[i, j]`, its exact cross-difference identity, Monge property, and
   telescoping uniqueness.
2. **Definition 2** (`main.tex:575-577`): `IsPermutationMatrix` and `IsSubPermutationMatrix`.
3. `SubPerm r c`: $O(r + c)$-space sparse representation of $r \times c$ sub-permutation matrices
   with 1-step row/column difference identities and tropical min-plus product `minPlusDist`.
4. Linear-time `invertPartialMap`, `splitSubPermA`, `splitSubPermB`, and `uncompressSubPerm` used
   in Tiskin's $O(n \log n)$ unit-Monge sub-permutation multiplication (`UnitMongeMul.lean`).

## Main definitions

* `Papers.arxiv_1810_07422.distributionMatrix` (**Definition 1**, `main.tex:570-573`).
* `Papers.arxiv_1810_07422.IsPermutationMatrix` (**Definition 2**, `main.tex:575-577`).
* `Papers.arxiv_1810_07422.IsSubPermutationMatrix`, `SubPerm`, `SubPerm.Valid`, `SubPerm.dist`.
* `Papers.arxiv_1810_07422.minPlusDist`: tropical min-plus product of distribution matrices.

## Main results

* `Papers.arxiv_1810_07422.distributionMatrix_isMonge` and
  `neg_distributionMatrix_isAntiMonge`: every non-negative distribution matrix is Monge.
* `Papers.arxiv_1810_07422.distributionMatrix_eq_of_crossDiff`: telescoping uniqueness.
* `Papers.arxiv_1810_07422.splitSubPermA_spec`, `splitSubPermB_spec`,
  `uncompressSubPerm_spec`: linear-time active compression preserving distribution matrices.
-/

public section

namespace Papers.arxiv_1810_07422

open Cslib.Algorithms.Lean (TimeM)

section DistributionMatrix

variable {β : Type*}

/-- **Definition 1** (`main.tex:570-573`): the distribution matrix `A^Σ` of an `m × n` matrix `A`
is the `(m + 1) × (n + 1)` matrix with `A^Σ[x, y] = ∑_{i ≥ x, j < y} A[i, j]`. -/
def distributionMatrix [AddCommMonoid β] {m n : ℕ} (A : Fin m → Fin n → β)
    (x : Fin (m + 1)) (y : Fin (n + 1)) : β :=
  ∑ i : Fin m, ∑ j : Fin n, if x.val ≤ i.val ∧ j.val < y.val then A i j else 0

/-- **Definition 2** (`main.tex:575-577`): a square matrix `A` is a *permutation matrix* if every
entry is `0` or `1` and every row and every column sums to `1`. -/
def IsPermutationMatrix {n : ℕ} (A : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
    (∀ j : Fin n, ∑ i : Fin n, A i j = 1)

/-- An `m × n` matrix `A` is a *sub-permutation matrix* if every entry is `0` or `1` and every row
and every column sums to at most `1`. -/
def IsSubPermutationMatrix {m n : ℕ} (A : Fin m → Fin n → ℕ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i : Fin m, ∑ j : Fin n, A i j ≤ 1) ∧
    (∀ j : Fin n, ∑ i : Fin m, A i j ≤ 1)

/-- Unfolding lemma for `distributionMatrix`. -/
theorem distributionMatrix_eq [AddCommMonoid β] {m n : ℕ} (A : Fin m → Fin n → β)
    (x : Fin (m + 1)) (y : Fin (n + 1)) :
    distributionMatrix A x y =
      ∑ i : Fin m, ∑ j : Fin n, if x.val ≤ i.val ∧ j.val < y.val then A i j else 0 := by
  rfl

/-- Unfolding lemma for `IsPermutationMatrix`. -/
theorem isPermutationMatrix_iff {n : ℕ} {A : Fin n → Fin n → ℕ} :
    IsPermutationMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i : Fin n, ∑ j : Fin n, A i j = 1) ∧
        (∀ j : Fin n, ∑ i : Fin n, A i j = 1) :=
  Iff.rfl

/-- Unfolding lemma for `IsSubPermutationMatrix`. -/
theorem isSubPermutationMatrix_iff {m n : ℕ} {A : Fin m → Fin n → ℕ} :
    IsSubPermutationMatrix A ↔
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i : Fin m, ∑ j : Fin n, A i j ≤ 1) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j ≤ 1) :=
  Iff.rfl

/-- Column `0` of any distribution matrix is identically `0`. -/
theorem distributionMatrix_zero_col [AddCommMonoid β] {m n : ℕ} (A : Fin m → Fin n → β)
    (x : Fin (m + 1)) : distributionMatrix A x ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
  simp [distributionMatrix]

/-- Bottom row `m` of any distribution matrix is identically `0`. -/
theorem distributionMatrix_last_row [AddCommMonoid β] {m n : ℕ} (A : Fin m → Fin n → β)
    (y : Fin (n + 1)) : distributionMatrix A ⟨m, Nat.lt_succ_self m⟩ y = 0 := by
  unfold distributionMatrix
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  have hi : ¬ m ≤ i.val := by omega
  simp [hi]

/-- Exact rectangle cross-difference identity for `distributionMatrix`. -/
theorem distributionMatrix_crossDiff [AddCommMonoid β] {m n : ℕ} (A : Fin m → Fin n → β)
    {x x' : Fin (m + 1)} (hx : x ≤ x') {y y' : Fin (n + 1)} (hy : y ≤ y') :
    distributionMatrix A x y' + distributionMatrix A x' y =
      distributionMatrix A x y + distributionMatrix A x' y' +
        ∑ i : Fin m, ∑ j : Fin n,
          if x.val ≤ i.val ∧ i.val < x'.val ∧ y.val ≤ j.val ∧ j.val < y'.val then A i j else 0 := by
  unfold distributionMatrix
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hxv : x.val ≤ x'.val := hx
  have hyv : y.val ≤ y'.val := hy
  by_cases h1 : x'.val ≤ i.val
  · by_cases h2 : j.val < y.val
    · have h3 : x.val ≤ i.val := by omega
      have h4 : j.val < y'.val := by omega
      have h5 : ¬ i.val < x'.val := by omega
      simp [h1, h2, h3, h4, h5]
    · by_cases h4 : j.val < y'.val
      · have h3 : x.val ≤ i.val := by omega
        have h5 : ¬ i.val < x'.val := by omega
        simp [h1, h2, h3, h4, h5]
      · simp [h1, h2, h4]
  · by_cases h3 : x.val ≤ i.val
    · have h5 : i.val < x'.val := by omega
      by_cases h2 : j.val < y.val
      · have h4 : j.val < y'.val := by omega
        have h6 : ¬ y.val ≤ j.val := by omega
        simp [h1, h2, h3, h4, h6]
      · have h6 : y.val ≤ j.val := by omega
        by_cases h4 : j.val < y'.val
        · simp [h1, h2, h3, h4, h5, h6]
        · simp [h1, h2, h3, h4]
    · simp [h1, h3]

/-- For any `ℕ`-valued matrix `A`, `distributionMatrix A` is Monge. -/
theorem distributionMatrix_isMonge {m n : ℕ} (A : Fin m → Fin n → ℕ) :
    IsMonge (distributionMatrix A) := by
  rw [isMonge_iff]
  intro i j hij k l hkl
  have h := distributionMatrix_crossDiff A (le_of_lt hij) (le_of_lt hkl)
  omega

/-- For any `ℕ`-valued matrix `A`, `-distributionMatrix A` (in `ℤ`) is anti-Monge. -/
theorem neg_distributionMatrix_isAntiMonge {m n : ℕ} (A : Fin m → Fin n → ℕ) :
    IsAntiMonge (fun x y => -((distributionMatrix A x y : ℕ) : ℤ)) := by
  rw [isAntiMonge_iff]
  intro i j hij k l hkl
  have h := (isMonge_iff.mp (distributionMatrix_isMonge A)) i j hij k l hkl
  omega

/-- Unit `1 × 1` cross-difference identity recovering `A x y` from `A^Σ`. -/
theorem distributionMatrix_unit_crossDiff [AddCommMonoid β] {m n : ℕ} (A : Fin m → Fin n → β)
    (x : Fin m) (y : Fin n) :
    distributionMatrix A x.castSucc y.succ + distributionMatrix A x.succ y.castSucc =
      distributionMatrix A x.castSucc y.castSucc + distributionMatrix A x.succ y.succ + A x y := by
  have h := distributionMatrix_crossDiff A (x := x.castSucc) (x' := x.succ)
    (Fin.le_def.mpr (by simp)) (y := y.castSucc) (y' := y.succ) (Fin.le_def.mpr (by simp))
  rw [h]
  congr 1
  have hsum :
      (∑ i : Fin m, ∑ j : Fin n,
        if x.val ≤ i.val ∧ i.val < x.val + 1 ∧ y.val ≤ j.val ∧ j.val < y.val + 1
        then A i j else 0) = A x y := by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hj
        split_ifs with hc
        · exact absurd (Fin.ext (by omega)) hj
        · rfl
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hc
      · exact absurd (Fin.ext (by omega)) hi
      · rfl
    · intro h; exact absurd (Finset.mem_univ x) h
  simpa using hsum

/-- Telescoping uniqueness: if `D : Fin (m + 1) → Fin (n + 1) → ℕ` vanishes on row `m` and
column `0` and has unit cross-differences equal to `A`, then `D = distributionMatrix A`. -/
theorem distributionMatrix_eq_of_crossDiff {m n : ℕ} (A : Fin m → Fin n → ℕ)
    (D : Fin (m + 1) → Fin (n + 1) → ℕ)
    (hrow : ∀ y, D ⟨m, Nat.lt_succ_self m⟩ y = 0)
    (hcol : ∀ x, D x ⟨0, Nat.zero_lt_succ n⟩ = 0)
    (hcd : ∀ (x : Fin m) (y : Fin n),
      D x.castSucc y.succ + D x.succ y.castSucc =
        D x.castSucc y.castSucc + D x.succ y.succ + A x y) :
    ∀ x y, distributionMatrix A x y = D x y := by
  have haux : ∀ (d : ℕ) (hd : d ≤ m) (y : ℕ) (hy : y ≤ n),
      distributionMatrix A ⟨m - d, by omega⟩ ⟨y, by omega⟩ =
        D ⟨m - d, by omega⟩ ⟨y, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ y hy
      simp only [Nat.sub_zero]
      rw [distributionMatrix_last_row, hrow]
    | succ d ihd =>
      intro hd y
      induction y with
      | zero =>
        intro _
        rw [distributionMatrix_zero_col, hcol]
      | succ y ihy =>
        intro hy
        let xf : Fin m := ⟨m - (d + 1), by omega⟩
        let yf : Fin n := ⟨y, by omega⟩
        have hx1 : xf.castSucc = ⟨m - (d + 1), by omega⟩ := Fin.ext rfl
        have hx2 : xf.succ = ⟨m - d, by omega⟩ := Fin.ext (by dsimp [xf]; omega)
        have hy1 : yf.castSucc = ⟨y, by omega⟩ := Fin.ext rfl
        have hy2 : yf.succ = ⟨y + 1, by omega⟩ := Fin.ext rfl
        have h1 := distributionMatrix_unit_crossDiff A xf yf
        have h2 := hcd xf yf
        rw [hx1, hx2, hy1, hy2] at h1 h2
        have e1 := ihy (by omega)
        have e2 := ihd (by omega) y (by omega)
        have e3 := ihd (by omega) (y + 1) hy
        omega
  intro x y
  have h := haux (m - x.val) (by omega) y.val (by omega)
  have hx_eq : (⟨m - (m - x.val), by omega⟩ : Fin (m + 1)) = x := Fin.ext (by dsimp; omega)
  have hy_eq : (⟨y.val, by omega⟩ : Fin (n + 1)) = y := Fin.ext rfl
  simpa [hx_eq, hy_eq] using h

/-- Row-wise telescoping of unit cross-differences gives exact column sums. -/
theorem col_sum_eq_of_crossDiff {m n : ℕ} (A : Fin m → Fin n → ℕ)
    (D : Fin (m + 1) → Fin (n + 1) → ℕ)
    (hrow : ∀ y, D ⟨m, Nat.lt_succ_self m⟩ y = 0)
    (hcd : ∀ (x : Fin m) (y : Fin n),
      D x.castSucc y.succ + D x.succ y.castSucc =
        D x.castSucc y.castSucc + D x.succ y.succ + A x y)
    (y : Fin n) :
    (∑ x : Fin m, A x y) + D ⟨0, Nat.zero_lt_succ m⟩ y.castSucc =
      D ⟨0, Nat.zero_lt_succ m⟩ y.succ := by
  have haux : ∀ (d : ℕ) (hd : d ≤ m),
      (∑ i : Fin m, if m - d ≤ i.val then A i y else 0) +
        D ⟨m - d, by omega⟩ y.castSucc = D ⟨m - d, by omega⟩ y.succ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hrow, add_zero]
      apply Finset.sum_eq_zero; intro i _
      have hi : ¬ m ≤ i.val := by omega
      simp [hi]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let xf : Fin m := ⟨m - (d + 1), by omega⟩
      have hstep := hcd xf y
      have hx1 : xf.castSucc = ⟨m - (d + 1), by omega⟩ := Fin.ext rfl
      have hx2 : xf.succ = ⟨m - d, by omega⟩ := Fin.ext (by dsimp [xf]; omega)
      rw [hx1, hx2] at hstep
      have hsplit :
          (∑ i : Fin m, if m - (d + 1) ≤ i.val then A i y else 0) =
            A xf y + (∑ i : Fin m, if m - d ≤ i.val then A i y else 0) := by
        have h1 : ∀ i : Fin m,
            (if m - (d + 1) ≤ i.val then A i y else 0) =
              (if i = xf then A i y else 0) + (if m - d ≤ i.val then A i y else 0) := by
          intro i
          by_cases heq : i = xf
          · subst heq; simp [xf]; omega
          · have hne : i.val ≠ m - (d + 1) := fun h => heq (Fin.ext h)
            by_cases hlt : m - d ≤ i.val
            · have hle : m - (d + 1) ≤ i.val := by omega
              simp [heq, hlt, hle]
            · have hnot : ¬ m - (d + 1) ≤ i.val := by omega
              simp [heq, hlt, hnot]
        have hsum_xf : (∑ i : Fin m, if i = xf then A i y else 0) = A xf y := by
          rw [Finset.sum_eq_single xf]
          · simp
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ xf) h
        simp_rw [h1, Finset.sum_add_distrib, hsum_xf]
      omega
  have h := haux m le_rfl
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at h
  exact h

end DistributionMatrix

section SubPerm

/-- Sparse $O(r + c)$ representation of an `r × c` sub-permutation matrix storing both the
row-to-column partial map and its inverse column-to-row partial map. -/
@[ext]
structure SubPerm (r c : ℕ) where
  /-- For each row `i < r`, the unique column `j < c` containing a `1`, or `none`. -/
  rowToCol : Array (Option (Fin c))
  /-- For each column `j < c`, the unique row `i < r` containing a `1`, or `none`. -/
  colToRow : Array (Option (Fin r))

/-- Validity invariant for a sparse `SubPerm r c`: exact array sizes and mutual inversion. -/
structure SubPerm.Valid {r c : ℕ} (P : SubPerm r c) : Prop where
  /-- `rowToCol` has length `r`. -/
  row_size : P.rowToCol.size = r
  /-- `colToRow` has length `c`. -/
  col_size : P.colToRow.size = c
  /-- `rowToCol` and `colToRow` are mutual partial inverses. -/
  inv_iff : ∀ (i : Fin r) (j : Fin c),
    P.rowToCol[i.val]'(row_size.symm ▸ i.isLt) = some j ↔
      P.colToRow[j.val]'(col_size.symm ▸ j.isLt) = some i

/-- Dense `{0, 1}` matrix represented by a `SubPerm r c`. -/
def SubPerm.mat {r c : ℕ} (P : SubPerm r c) (i : Fin r) (j : Fin c) : ℕ :=
  if P.rowToCol[i.val]? = some (some j) then 1 else 0

/-- Distribution matrix `P^Σ` of a `SubPerm r c`. -/
def SubPerm.dist {r c : ℕ} (P : SubPerm r c) (x : Fin (r + 1)) (y : Fin (c + 1)) : ℕ :=
  distributionMatrix P.mat x y

/-- Unfolding lemma for `SubPerm.mat`. -/
theorem SubPerm.mat_eq {r c : ℕ} (P : SubPerm r c) (i : Fin r) (j : Fin c) :
    P.mat i j = if P.rowToCol[i.val]? = some (some j) then 1 else 0 := by
  rfl

/-- Unfolding lemma for `SubPerm.dist`. -/
theorem SubPerm.dist_eq {r c : ℕ} (P : SubPerm r c) (x : Fin (r + 1)) (y : Fin (c + 1)) :
    P.dist x y = distributionMatrix P.mat x y := by
  rfl

/-- `SubPerm.mat` in terms of `P.rowToCol[i]` when `P.Valid`. -/
theorem SubPerm.mat_eq_row {r c : ℕ} {P : SubPerm r c} (hP : P.Valid) (i : Fin r) (j : Fin c) :
    P.mat i j = if P.rowToCol[i.val]'(hP.row_size.symm ▸ i.isLt) = some j then 1 else 0 := by
  unfold SubPerm.mat
  rw [Array.getElem?_eq_getElem (hP.row_size.symm ▸ i.isLt)]
  simp

/-- `SubPerm.mat` in terms of `P.colToRow[j]` when `P.Valid`. -/
theorem SubPerm.mat_eq_col {r c : ℕ} {P : SubPerm r c} (hP : P.Valid) (i : Fin r) (j : Fin c) :
    P.mat i j = if P.colToRow[j.val]'(hP.col_size.symm ▸ j.isLt) = some i then 1 else 0 := by
  rw [P.mat_eq_row hP]
  simp only [hP.inv_iff i j]

/-- Every valid `SubPerm r c` represents a sub-permutation matrix. -/
theorem SubPerm.valid_isSubPermutationMatrix {r c : ℕ} {P : SubPerm r c} (hP : P.Valid) :
    IsSubPermutationMatrix P.mat := by
  refine ⟨fun i j => by unfold SubPerm.mat; split_ifs <;> simp, fun i => ?_, fun j => ?_⟩
  · simp_rw [P.mat_eq_row hP]
    cases hr : P.rowToCol[i.val]'(hP.row_size.symm ▸ i.isLt) with
    | none => simp
    | some j0 =>
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j0) h
  · simp_rw [P.mat_eq_col hP]
    cases hc : P.colToRow[j.val]'(hP.col_size.symm ▸ j.isLt) with
    | none => simp
    | some i0 =>
      rw [Finset.sum_eq_single i0]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ i0) h

/-- Exact 1-row step formula for `P.dist`: moving up from row `x + 1` to row `x`. -/
theorem SubPerm.dist_row_step {r c : ℕ} {P : SubPerm r c} (hP : P.Valid)
    (x : Fin r) (y : Fin (c + 1)) :
    P.dist x.castSucc y = P.dist x.succ y +
      match P.rowToCol[x.val]'(hP.row_size.symm ▸ x.isLt) with
      | some j => if j.val < y.val then 1 else 0
      | none => 0 := by
  have hcd := distributionMatrix_crossDiff P.mat (x := x.castSucc) (x' := x.succ)
    (Fin.le_def.mpr (by simp)) (y := ⟨0, Nat.zero_lt_succ c⟩) (y' := y) (Fin.le_def.mpr (by simp))
  rw [distributionMatrix_zero_col, distributionMatrix_zero_col, Nat.add_zero, Nat.zero_add] at hcd
  change P.dist x.castSucc y = P.dist x.succ y + _ at hcd
  rw [hcd]; congr 1
  rw [Finset.sum_eq_single x]
  · simp_rw [P.mat_eq_row hP]
    cases hr : P.rowToCol[x.val]'(hP.row_size.symm ▸ x.isLt) with
    | none => simp
    | some j0 =>
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j0) h
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _
    split_ifs with hc
    · simp only [Fin.val_castSucc, Fin.val_succ] at hc
      exact absurd (Fin.ext (by omega)) hi
    · rfl
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Exact 1-column step formula for `P.dist`: moving right from col `y` to col `y + 1`. -/
theorem SubPerm.dist_col_step {r c : ℕ} {P : SubPerm r c} (hP : P.Valid)
    (x : Fin (r + 1)) (y : Fin c) :
    P.dist x y.succ = P.dist x y.castSucc +
      match P.colToRow[y.val]'(hP.col_size.symm ▸ y.isLt) with
      | some i => if x.val ≤ i.val then 1 else 0
      | none => 0 := by
  have hcd := distributionMatrix_crossDiff P.mat (x := x) (x' := ⟨r, Nat.lt_succ_self r⟩)
    (Fin.le_def.mpr (by dsimp; omega)) (y := y.castSucc) (y' := y.succ) (Fin.le_def.mpr (by simp))
  rw [distributionMatrix_last_row, distributionMatrix_last_row, Nat.add_zero, Nat.add_zero] at hcd
  change P.dist x y.succ = P.dist x y.castSucc + _ at hcd
  rw [hcd]; congr 1
  rw [Finset.sum_comm, Finset.sum_eq_single y]
  · simp_rw [P.mat_eq_col hP]
    cases hc : P.colToRow[y.val]'(hP.col_size.symm ▸ y.isLt) with
    | none => simp
    | some i0 =>
      rw [Finset.sum_eq_single i0]
      · simp [i0.isLt]
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
  · intro j _ hj
    apply Finset.sum_eq_zero; intro i _
    split_ifs with hc
    · simp only [Fin.val_castSucc, Fin.val_succ] at hc
      exact absurd (Fin.ext (by omega)) hj
    · rfl
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Row monotonicity of `P.dist`: `x ≤ x' → P.dist x' y ≤ P.dist x y`. -/
theorem SubPerm.dist_anti_row {r c : ℕ} (P : SubPerm r c) {x x' : Fin (r + 1)} (hx : x ≤ x')
    (y : Fin (c + 1)) : P.dist x' y ≤ P.dist x y := by
  unfold SubPerm.dist distributionMatrix
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨le_trans hx h1.1, h1.2⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- Column monotonicity of `P.dist`: `y ≤ y' → P.dist x y ≤ P.dist x y'`. -/
theorem SubPerm.dist_mono_col {r c : ℕ} (P : SubPerm r c) (x : Fin (r + 1))
    {y y' : Fin (c + 1)} (hy : y ≤ y') : P.dist x y ≤ P.dist x y' := by
  unfold SubPerm.dist distributionMatrix
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨h1.1, lt_of_lt_of_le h1.2 hy⟩
  · exact Nat.zero_le _
  · exact le_rfl

/-- Tropical min-plus product `(A^Σ ⊙ B^Σ)[x, y] = min_{0 ≤ z ≤ h} (A^Σ[x, z] + B^Σ[z, y])`. -/
def minPlusDist {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c)
    (x : Fin (r + 1)) (y : Fin (c + 1)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun z : Fin (h + 1) => A.dist x z + B.dist z y

/-- Every intermediate index `z` upper-bounds `minPlusDist A B x y`. -/
theorem minPlusDist_le {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c)
    (x : Fin (r + 1)) (y : Fin (c + 1)) (z : Fin (h + 1)) :
    minPlusDist A B x y ≤ A.dist x z + B.dist z y :=
  Finset.inf'_le (f := fun z : Fin (h + 1) => A.dist x z + B.dist z y) (Finset.mem_univ z)

/-- `minPlusDist A B x y` is attained by some `z : Fin (h + 1)`. -/
theorem exists_minPlusDist_eq {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c)
    (x : Fin (r + 1)) (y : Fin (c + 1)) :
    ∃ z : Fin (h + 1), minPlusDist A B x y = A.dist x z + B.dist z y := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun z : Fin (h + 1) => A.dist x z + B.dist z y)
  exact ⟨z, hz⟩

/-- Lower bound characterization of `minPlusDist`. -/
theorem le_minPlusDist {r h c : ℕ} {A : SubPerm r h} {B : SubPerm h c}
    {x : Fin (r + 1)} {y : Fin (c + 1)} {v : ℕ}
    (hv : ∀ z : Fin (h + 1), v ≤ A.dist x z + B.dist z y) :
    v ≤ minPlusDist A B x y := by
  obtain ⟨z, hz⟩ := exists_minPlusDist_eq A B x y
  rw [hz]; exact hv z

/-- Bottom row of `minPlusDist` is `0`. -/
theorem minPlusDist_last_row {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c) (y : Fin (c + 1)) :
    minPlusDist A B ⟨r, Nat.lt_succ_self r⟩ y = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h1 := minPlusDist_le A B ⟨r, Nat.lt_succ_self r⟩ y ⟨h, Nat.lt_succ_self h⟩
  simp only [SubPerm.dist, distributionMatrix_last_row, Nat.add_zero] at h1
  exact h1

/-- Column `0` of `minPlusDist` is `0`. -/
theorem minPlusDist_zero_col {r h c : ℕ} (A : SubPerm r h) (B : SubPerm h c) (x : Fin (r + 1)) :
    minPlusDist A B x ⟨0, Nat.zero_lt_succ c⟩ = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h1 := minPlusDist_le A B x ⟨0, Nat.zero_lt_succ c⟩ ⟨0, Nat.zero_lt_succ h⟩
  simp only [SubPerm.dist, distributionMatrix_zero_col, Nat.add_zero] at h1
  exact h1

/-- If row `i` of `A` is empty, then `minPlusDist A B` is constant across rows `i` and `i + 1`. -/
theorem minPlusDist_empty_row {r h c : ℕ} {A : SubPerm r h} (hA : A.Valid) (B : SubPerm h c)
    (x : Fin r) (hempty : A.rowToCol[x.val]'(hA.row_size.symm ▸ x.isLt) = none) (y : Fin (c + 1)) :
    minPlusDist A B x.castSucc y = minPlusDist A B x.succ y := by
  unfold minPlusDist
  congr 1; funext z
  rw [A.dist_row_step hA x z, hempty, Nat.add_zero]

/-- If column `j` of `B` is empty, then `minPlusDist A B` is constant across columns `j` and
`j + 1`. -/
theorem minPlusDist_empty_col {r h c : ℕ} (A : SubPerm r h) {B : SubPerm h c} (hB : B.Valid)
    (x : Fin (r + 1)) (y : Fin c)
    (hempty : B.colToRow[y.val]'(hB.col_size.symm ▸ y.isLt) = none) :
    minPlusDist A B x y.succ = minPlusDist A B x y.castSucc := by
  unfold minPlusDist
  congr 1; funext z
  rw [B.dist_col_step hB z y, hempty, Nat.add_zero]

/-- The zero `r × c` sub-permutation matrix (constructed in `r + c` ticks). -/
def SubPerm.empty (r c : ℕ) : TimeM ℕ (SubPerm r c) := do
  TimeM.tick (r + c)
  return ⟨Array.replicate r none, Array.replicate c none⟩

/-- Specification of `SubPerm.empty`. -/
theorem SubPerm.empty_spec (r c : ℕ) :
    let out := SubPerm.empty r c
    out.ret.Valid ∧ (∀ x y, out.ret.dist x y = 0) ∧ out.time = r + c := by
  have hret : (SubPerm.empty r c).ret = ⟨Array.replicate r none, Array.replicate c none⟩ := by
    simp [SubPerm.empty]
  have htime : (SubPerm.empty r c).time = r + c := by simp [SubPerm.empty]
  dsimp only; rw [hret, htime]
  refine ⟨⟨by simp, by simp, fun i j => by simp⟩, fun x y => ?_, rfl⟩
  unfold SubPerm.dist distributionMatrix SubPerm.mat
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  simp

end SubPerm

section PartialMapInversion

private def invertMapLoop {r c : ℕ} (fwd : Array (Option (Fin c))) (cur : ℕ)
    (inv : Array (Option (Fin r))) : TimeM ℕ (Array (Option (Fin r))) :=
  if h : cur < r then do
    TimeM.tick 1
    let inv' :=
      match fwd[cur]? with
      | some (some j) =>
        if hj : j.val < inv.size then inv.set j.val (some ⟨cur, h⟩) hj else inv
      | _ => inv
    invertMapLoop fwd (cur + 1) inv'
  else
    pure inv
termination_by r - cur

private theorem invertMapLoop_size {r c : ℕ} (fwd : Array (Option (Fin c))) :
    ∀ (cur : ℕ) (inv : Array (Option (Fin r))),
      (invertMapLoop fwd cur inv).ret.size = inv.size := by
  intro cur
  induction hrem : r - cur generalizing cur with
  | zero =>
    intro inv
    have hnot : ¬ cur < r := by omega
    rw [invertMapLoop]; simp [hnot]
  | succ d ih =>
    intro inv
    have hlt : cur < r := by omega
    rw [invertMapLoop]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    rw [ih (cur + 1) (by omega)]
    cases fwd[cur]? with
    | none => rfl
    | some o => cases o with | none => rfl | some j => dsimp only; split_ifs <;> simp

private theorem invertMapLoop_spec {r c : ℕ} (fwd : Array (Option (Fin c))) (hfwd : fwd.size = r)
    (hinj : ∀ (i₁ i₂ : Fin r) (j : Fin c),
      fwd[i₁.val]'(hfwd.symm ▸ i₁.isLt) = some j →
      fwd[i₂.val]'(hfwd.symm ▸ i₂.isLt) = some j → i₁ = i₂) :
    ∀ (d cur : ℕ), r - cur = d → cur ≤ r →
      ∀ (inv : Array (Option (Fin r))) (hinv : inv.size = c),
      (∀ (j : Fin c) (i : Fin r),
        inv[j.val]'(hinv.symm ▸ j.isLt) = some i ↔
          i.val < cur ∧ fwd[i.val]'(hfwd.symm ▸ i.isLt) = some j) →
      let out := invertMapLoop fwd cur inv
      out.ret.size = c ∧
        (∀ (j : Fin c) (i : Fin r),
          out.ret[j.val]'(by rw [invertMapLoop_size, hinv]; exact j.isLt) = some i ↔
            fwd[i.val]'(hfwd.symm ▸ i.isLt) = some j) ∧
        out.time = d := by
  intro d
  induction d with
  | zero =>
    intro cur hrem hcur inv hinv hprev
    have hnot : ¬ cur < r := by omega
    have hret : (invertMapLoop fwd cur inv).ret = inv := by rw [invertMapLoop]; simp [hnot]
    have htime : (invertMapLoop fwd cur inv).time = 0 := by rw [invertMapLoop]; simp [hnot]
    dsimp only; simp only [hret, htime]
    refine ⟨hinv, fun j i => ?_, trivial⟩
    rw [hprev j i]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  | succ d ih =>
    intro cur hrem hcur inv hinv hprev
    have hlt : cur < r := by omega
    have hget : fwd[cur]? = some (fwd[cur]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    let inv' : Array (Option (Fin r)) :=
      match fwd[cur]'(by omega) with
      | some j => inv.set j.val (some ⟨cur, hlt⟩) (hinv.symm ▸ j.isLt)
      | none => inv
    have hinv'_sz : inv'.size = c := by
      dsimp only [inv']
      cases fwd[cur]'(by omega) <;> simp [hinv]
    have hinv'_prev : ∀ (j : Fin c) (i : Fin r),
        inv'[j.val]'(hinv'_sz.symm ▸ j.isLt) = some i ↔
          i.val < cur + 1 ∧ fwd[i.val]'(hfwd.symm ▸ i.isLt) = some j := by
      intro j i
      cases hfc : fwd[cur]'(by omega) with
      | none =>
        have heq_i : inv' = inv := by simp [inv', hfc]
        simp only [heq_i, hprev j i]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hge
          have hce : i.val = cur := by omega
          have hfe : fwd[i.val]'(hfwd.symm ▸ i.isLt) = fwd[cur]'(by omega) := by congr 1
          rw [hfe, hfc] at h2; cases h2
      | some j0 =>
        have heq_i : inv' = inv.set j0.val (some ⟨cur, hlt⟩) (hinv.symm ▸ j0.isLt) := by
          simp [inv', hfc]
        by_cases hj : j = j0
        · subst hj
          have hget' : inv'[j.val]'(hinv'_sz.symm ▸ j.isLt) = some ⟨cur, hlt⟩ := by
            simp [heq_i]
          rw [hget']
          constructor
          · intro h
            have hi : i = ⟨cur, hlt⟩ := (Option.some.inj h).symm
            subst hi; exact ⟨by dsimp; omega, hfc⟩
          · rintro ⟨_, h2⟩
            have hi : i = ⟨cur, hlt⟩ := hinj i ⟨cur, hlt⟩ j h2 hfc
            rw [hi]
        · have hne : j0.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          have hget' : inv'[j.val]'(hinv'_sz.symm ▸ j.isLt) = inv[j.val]'(hinv.symm ▸ j.isLt) := by
            simp only [heq_i]
            exact Array.getElem_set_ne (hinv.symm ▸ j0.isLt) (hinv.symm ▸ j.isLt) hne
          rw [hget', hprev j i]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_contra hge
            have hce : i.val = cur := by omega
            have hfe : fwd[i.val]'(hfwd.symm ▸ i.isLt) = fwd[cur]'(by omega) := by congr 1
            rw [hfe, hfc] at h2
            exact hj (Option.some.inj h2).symm
    have hrec := ih (cur + 1) (by omega) (by omega) inv' hinv'_sz hinv'_prev
    have hret : (invertMapLoop fwd cur inv).ret = (invertMapLoop fwd (cur + 1) inv').ret := by
      rw [invertMapLoop]
      simp only [hlt, ↓reduceDIte, TimeM.ret_bind, hget]
      cases hfc : fwd[cur]'(by omega) with
      | none => simp [inv', hfc]
      | some j0 => simp [inv', hfc, hinv]
    have htime : (invertMapLoop fwd cur inv).time =
        1 + (invertMapLoop fwd (cur + 1) inv').time := by
      rw [invertMapLoop]
      simp only [hlt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, hget]
      cases hfc : fwd[cur]'(by omega) with
      | none => simp [inv', hfc]
      | some j0 => simp [inv', hfc, hinv]
    dsimp only; simp only [hret, htime]
    exact ⟨hrec.1, hrec.2.1, by omega⟩

/-- Build the inverse map `c → Option (Fin r)` from an injective partial map `r → Option (Fin c)`
in `r + c` ticks. -/
def invertPartialMap {r c : ℕ} (fwd : Array (Option (Fin c))) :
    TimeM ℕ (Array (Option (Fin r))) := do
  TimeM.tick c
  invertMapLoop fwd 0 (Array.replicate c none)

/-- Specification of `invertPartialMap`: computes the exact inverse array in `r + c` ticks. -/
theorem invertPartialMap_spec {r c : ℕ} (fwd : Array (Option (Fin c))) (hfwd : fwd.size = r)
    (hinj : ∀ (i₁ i₂ : Fin r) (j : Fin c),
      fwd[i₁.val]'(hfwd.symm ▸ i₁.isLt) = some j →
      fwd[i₂.val]'(hfwd.symm ▸ i₂.isLt) = some j → i₁ = i₂) :
    let out := invertPartialMap (r := r) fwd
    ∃ (hsz : out.ret.size = c),
      (∀ (j : Fin c) (i : Fin r),
        out.ret[j.val]'(hsz.symm ▸ j.isLt) = some i ↔
          fwd[i.val]'(hfwd.symm ▸ i.isLt) = some j) ∧
      out.time = r + c := by
  have h := invertMapLoop_spec fwd hfwd hinj r 0 (by omega) (Nat.zero_le r)
    (Array.replicate c none) (by simp) (fun j i => by simp)
  have hret : (invertPartialMap (r := r) fwd).ret =
      (invertMapLoop (r := r) fwd 0 (Array.replicate c none)).ret := by
    simp [invertPartialMap]
  have htime : (invertPartialMap (r := r) fwd).time =
      c + (invertMapLoop (r := r) fwd 0 (Array.replicate c none)).time := by
    simp [invertPartialMap]
  dsimp only; simp only [hret, htime]
  exact ⟨h.1, h.2.1, by omega⟩

end PartialMapInversion


end Papers.arxiv_1810_07422
