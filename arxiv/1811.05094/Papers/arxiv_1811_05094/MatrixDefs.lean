module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Dragomir Z. Djokovic, Ilias
   Kotsireas, Vijay Ganesh, "A SAT+CAS Approach to Finding Good Matrices: New Examples and
   Counterexamples", arXiv:1811.05094v1 (2018-11-13), https://arxiv.org/abs/1811.05094v1, DOI:
   https://doi.org/10.1609/aaai.v33i01.33011435. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Good Matrices, Wallis's Skew-Hadamard Array, and Circulant Row Reversal

This module formalizes the matrix-level definitions and constructions from Section 2 of Bright,
Đoković, Kotsireas, and Ganesh (`arXiv:1811.05094v1`) on canonical upstream matrix carriers
(`Matrix.IsPmOne`, `Matrix.AreAmicable`, `Matrix.williamsonArray`, `Matrix.williamsonMatrix`,
`Matrix.IsWilliamsonType`, `Matrix.IsSkewHadamard`, `Matrix.rowCirculant`, `Matrix.IsRowCirculant`,
and `Matrix.backCirculant`).

## Main declarations

1. **Skew-type matrices, amicability bridges, and circulant shift characterization**:
   - `IsSkewType`: square matrices with unit diagonal and skew-symmetric off-diagonal entries,
     with `isSkewType_iff_add_transpose_eq_two` (`M + Mᵀ = 2 • 1`) and
     `isSkewHadamard_iff_isHadamard_and_isSkewType` bridging to `Matrix.IsSkewHadamard`.
   - `isSymm_mul_transpose_iff_areAmicable` and `areAmicable_iff_commute_of_isSymm`: bridges
     between `(X * Yᵀ).IsSymm`, `Matrix.AreAmicable`, and `Commute`.
   - `forall_apply_eq_sub_one_iff_eq_rowCirculant`: shift characterization
     `(∀ i j : Fin n, M i j = M (i - 1) (j - 1)) ↔ M = rowCirculant (M 0)`.
2. **Good quadruples and Wallis's skew-Hadamard construction**:
   - `IsGoodQuadruple`: pairwise amicable `{±1}`-matrices `(A, B, C, D)` with `A` of skew type,
     `B, C, D` symmetric, and `A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * card ι) • 1`.
   - `IsGoodQuadruple.isWilliamsonType`, `IsGoodQuadruple.isSkewHadamard_williamsonArray`, and
     `IsGoodQuadruple.isSkewHadamard_williamsonMatrix` (Wallis's theorem on `williamsonArray` /
     `williamsonMatrix`).
3. **Circulant good matrices and row reversal**:
   - `IsCirculantGood`, `reverseRows`, `reverseRows_rowCirculant_eq_backCirculant`,
     `isSymm_reverseRows_rowCirculant`, `IsCirculantGood.isGoodQuadruple_reverseRows`, and
     `IsCirculantGood.isSkewHadamard_williamsonMatrix`.

## Source correspondence

- `good.tex` (`arXiv:1811.05094v1`), Section 2:
  - Lines 178–187: `IsSkewType`, `isSkewType_iff_add_transpose_eq_two`,
    `isSkewHadamard_iff_isHadamard_and_isSkewType`, `forall_apply_eq_sub_one_iff_eq_rowCirculant`.
  - Lines 191–199, Definition 1: `isSymm_mul_transpose_iff_areAmicable`,
    `IsGoodQuadruple`, `isGoodQuadruple_iff_isSymm_mul_transpose`.
  - Lines 208–217, Theorem 1 (Wallis's construction): `IsGoodQuadruple.isWilliamsonType`,
    `IsGoodQuadruple.isSkewHadamard_williamsonArray`,
    `IsGoodQuadruple.isSkewHadamard_williamsonMatrix`.
  - Lines 230–241 (condition `(a')` and row reversal): `IsCirculantGood`, `reverseRows`,
    `reverseRows_rowCirculant_eq_backCirculant`, `IsCirculantGood.isGoodQuadruple_reverseRows`.

## Formalization notes

No statement discrepancies in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1811_05094

open Matrix
open scoped BigOperators

/-! ### `{±1}`-matrix helpers, skew-type matrices, amicability, and shift characterization -/

section PmOneHelpers

variable {ι κ : Type*}

/-- An integer matrix is `{±1}`-valued if and only if all entries lie in `unitary ℤ`. -/
theorem isPmOne_iff_mem_unitary {M : Matrix ι κ ℤ} :
    M.IsPmOne ↔ ∀ i j, M i j ∈ unitary ℤ := by
  simp [Matrix.isPmOne_iff, Unitary.mem_iff_eq_one_or_eq_neg_one]

/-- Every entry of an integer `{±1}`-matrix multiplies with itself to `1`. -/
theorem isPmOne_entry_mul_self {M : Matrix ι κ ℤ} (h : M.IsPmOne) (i : ι) (j : κ) :
    M i j * M i j = 1 := by
  rcases h i j with h1 | h1 <;> simp [h1]

/-- Every entry of an integer `{±1}`-matrix squares to `1`. -/
theorem isPmOne_entry_sq {M : Matrix ι κ ℤ} (h : M.IsPmOne) (i : ι) (j : κ) :
    M i j ^ 2 = 1 := by
  rw [sq, isPmOne_entry_mul_self h]

end PmOneHelpers

section SkewType

/-- A square matrix `M` is of skew type if diagonal entries equal `1` and off-diagonal
entries satisfy `M i j = -M j i`. -/
def IsSkewType {ι R : Type*} [One R] [Neg R] (M : Matrix ι ι R) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → M i j = -M j i

theorem isSkewType_def {ι R : Type*} [One R] [Neg R] (M : Matrix ι ι R) :
    IsSkewType M = ((∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → M i j = -M j i) := by rfl

@[simp, grind =]
theorem isSkewType_iff {ι R : Type*} [One R] [Neg R] {M : Matrix ι ι R} :
    IsSkewType M ↔ (∀ i, M i i = 1) ∧ ∀ i j, i ≠ j → M i j = -M j i := by rfl

/-- Every diagonal entry of a skew-type matrix equals `1`. -/
theorem IsSkewType.diag_eq_one {ι R : Type*} [One R] [Neg R] {M : Matrix ι ι R}
    (h : IsSkewType M) (i : ι) : M i i = 1 := by exact h.1 i

/-- Off-diagonal entries of a skew-type matrix negate under transpose. -/
theorem IsSkewType.offDiag_eq_neg {ι R : Type*} [One R] [Neg R] {M : Matrix ι ι R}
    (h : IsSkewType M) {i j : ι} (hij : i ≠ j) : M i j = -M j i := by exact h.2 i j hij

/-- Simultaneous row and column reindexing preserves `IsSkewType`. -/
theorem IsSkewType.reindex {ι κ R : Type*} [One R] [Neg R] {M : Matrix ι ι R}
    (e : ι ≃ κ) (h : IsSkewType M) : IsSkewType (Matrix.reindex e e M) := by
  exact ⟨fun i ↦ h.1 (e.symm i),
    fun i j hij ↦ h.2 (e.symm i) (e.symm j) (e.symm.injective.ne hij)⟩

/-- Over a type with involutive negation, the transpose of a skew-type matrix is skew type. -/
theorem IsSkewType.transpose {ι R : Type*} [One R] [InvolutiveNeg R] {M : Matrix ι ι R}
    (h : IsSkewType M) : IsSkewType Mᵀ := by
  exact ⟨fun i ↦ h.1 i, fun i j hij ↦ by simp [transpose_apply, h.2 j i hij.symm]⟩

/-- Any skew-type matrix over a ring satisfies `M + Mᵀ = 2 • 1`. -/
theorem IsSkewType.add_transpose_eq_two {ι R : Type*} [DecidableEq ι] [Ring R]
    {M : Matrix ι ι R} (h : IsSkewType M) :
    M + Mᵀ = (2 : R) • (1 : Matrix ι ι R) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [h.1 i, one_add_one_eq_two]
  · simp [one_apply_ne hij, h.2 i j hij]

/-- Over a ring where `2` is torsion-free (`[NoZeroSMulDivisors ℕ R]`), `M` is of skew type if
and only if `M + Mᵀ = 2 • 1`. -/
theorem isSkewType_iff_add_transpose_eq_two {ι R : Type*} [DecidableEq ι] [Ring R]
    [NoZeroSMulDivisors ℕ R] {M : Matrix ι ι R} :
    IsSkewType M ↔ M + Mᵀ = (2 : R) • (1 : Matrix ι ι R) := by
  refine ⟨IsSkewType.add_transpose_eq_two, fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · have hi : M i i + M i i = 2 := by simpa using congrFun (congrFun h i) i
    have hsmul : (2 : ℕ) • (M i i - 1) = 0 := by
      rw [two_smul]
      calc (M i i - 1) + (M i i - 1) = (M i i + M i i) - (1 + 1) := by abel
        _ = 2 - 2 := by rw [hi, one_add_one_eq_two]
        _ = 0 := sub_self 2
    rcases smul_eq_zero.mp hsmul with h2 | hsub
    · omega
    · exact sub_eq_zero.mp hsub
  · exact add_eq_zero_iff_eq_neg.mp
      (by simpa [one_apply_ne hij] using congrFun (congrFun h i) j)

/-- Bridge to upstream `Matrix.IsSkewHadamard`: over a torsion-free ring, `H.IsSkewHadamard` holds
if and only if `H.IsHadamard ∧ IsSkewType H`. -/
theorem isSkewHadamard_iff_isHadamard_and_isSkewType {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [StarRing R] [NoZeroSMulDivisors ℕ R] {H : Matrix ι ι R} :
    H.IsSkewHadamard ↔ H.IsHadamard ∧ IsSkewType H := by
  rw [Matrix.isSkewHadamard_iff, isSkewType_iff_add_transpose_eq_two]

/-- Simultaneous row and column reindexing preserves `Matrix.IsSkewHadamard`. -/
theorem isSkewHadamard_reindex {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [CommRing R] [StarRing R] [NoZeroSMulDivisors ℕ R] {H : Matrix ι ι R}
    (e : ι ≃ κ) (h : H.IsSkewHadamard) : (Matrix.reindex e e H).IsSkewHadamard := by
  rw [isSkewHadamard_iff_isHadamard_and_isSkewType] at h ⊢
  exact ⟨h.1.reindex e e, h.2.reindex e⟩

/-- Casting an integer skew Hadamard matrix to `ℝ` yields a real skew Hadamard matrix. -/
theorem isSkewHadamard_map_intCast_real {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℤ}
    (h : H.IsSkewHadamard) : (H.map (Int.cast : ℤ → ℝ)).IsSkewHadamard := by
  rw [isSkewHadamard_iff_isHadamard_and_isSkewType] at h ⊢
  exact ⟨h.1.map_intCast_real,
    ⟨fun i ↦ by simp [h.2.1 i], fun i j hij ↦ by simp [h.2.2 i j hij]⟩⟩

end SkewType

section AmicableAndShift

/-- Over any commutative semiring, `(X * Yᵀ).IsSymm` holds if and only if `X` and `Y` satisfy
`Matrix.AreAmicable X Y` (`X * Yᵀ = Y * Xᵀ`). -/
@[simp, grind =]
theorem isSymm_mul_transpose_iff_areAmicable {ι R : Type*} [Fintype ι] [CommSemiring R]
    {X Y : Matrix ι ι R} : (X * Yᵀ).IsSymm ↔ AreAmicable X Y := by
  rw [IsSymm, transpose_mul, transpose_transpose, Matrix.areAmicable_iff, eq_comm]

/-- Symmetric matrices over a commutative semiring are amicable if and only if they commute. -/
theorem areAmicable_iff_commute_of_isSymm {ι R : Type*} [Fintype ι] [CommSemiring R]
    {X Y : Matrix ι ι R} (hX : X.IsSymm) (hY : Y.IsSymm) :
    AreAmicable X Y ↔ Commute X Y := by
  rw [Matrix.areAmicable_iff, hY.eq, hX.eq, commute_iff_eq]

/-- Every row-circulant matrix is invariant under simultaneous cyclic shift
`(i, j) ↦ (i - 1, j - 1)` of row and column indices modulo `n`. -/
theorem rowCirculant_sub_one {n : ℕ} [NeZero n] {R : Type*} (a : Fin n → R) (i j : Fin n) :
    rowCirculant a (i - 1) (j - 1) = rowCirculant a i j := by
  simp [rowCirculant_apply, sub_sub_sub_cancel_right]

/-- Shift characterization of row-circulant matrices: `M i j = M (i - 1) (j - 1)` for all
`i, j : Fin n` if and only if `M = rowCirculant (M 0)`. -/
theorem forall_apply_eq_sub_one_iff_eq_rowCirculant {n : ℕ} [NeZero n] {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) :
    (∀ i j : Fin n, M i j = M (i - 1) (j - 1)) ↔ M = rowCirculant (M 0) := by
  constructor
  · intro h
    have hshift : ∀ (m : ℕ) (hm : m < n) (j : Fin n),
        M ⟨m, hm⟩ j = M 0 (j - ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero =>
        intro hm j
        have h0 : (⟨0, hm⟩ : Fin n) = 0 := rfl
        simp [h0]
      | succ m ih =>
        intro hm j
        have hstep : (⟨m, by omega⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := by
          ext
          rw [Fin.val_add]
          have h1 : (1 : Fin n).val = 1 := by
            change 1 % n = 1
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
          exact Nat.mod_eq_of_lt hm
        have hsub1 : (⟨m + 1, hm⟩ : Fin n) - 1 = ⟨m, by omega⟩ := by
          rw [← hstep, add_sub_cancel_right]
        rw [h ⟨m + 1, hm⟩ j, hsub1, ih (by omega) (j - 1)]
        congr 1; rw [← hstep]; abel
    ext ⟨m, hm⟩ j
    exact hshift m hm j
  · rintro h i j
    rw [h, rowCirculant_sub_one]

/-- Shift characterization of `Matrix.IsRowCirculant` for positive order `n`. -/
theorem forall_apply_eq_sub_one_iff_isRowCirculant {n : ℕ} [NeZero n] {R : Type*}
    (M : Matrix (Fin n) (Fin n) R) :
    (∀ i j : Fin n, M i j = M (i - 1) (j - 1)) ↔ IsRowCirculant M := by
  rw [forall_apply_eq_sub_one_iff_eq_rowCirculant]
  exact ⟨fun h ↦ ⟨M 0, h⟩, fun h ↦ (rowCirculant_row_zero_eq_self h).symm⟩

end AmicableAndShift

/-! ### Good quadruples and Wallis's skew-Hadamard construction -/

section GoodQuadrupleAndWallis

/-- Four `{±1}`-matrices `A, B, C, D` indexed by a finite type `ι` form a quadruple of good
matrices if they are pairwise amicable (`AreAmicable`), `A` is of skew type, `B, C, D` are
symmetric, and `A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * card ι) • 1`. -/
def IsGoodQuadruple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℤ) : Prop :=
  (∀ r s : Fin 4, AreAmicable (![A, B, C, D] r) (![A, B, C, D] s)) ∧
    A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
    IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
    A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ)

theorem isGoodQuadruple_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℤ) :
    IsGoodQuadruple A B C D =
      ((∀ r s : Fin 4, AreAmicable (![A, B, C, D] r) (![A, B, C, D] s)) ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 =
          (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ)) := by rfl

@[simp, grind =]
theorem isGoodQuadruple_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D : Matrix ι ι ℤ} :
    IsGoodQuadruple A B C D ↔
      (∀ r s : Fin 4, AreAmicable (![A, B, C, D] r) (![A, B, C, D] s)) ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 =
          (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ) := by rfl

/-- Characterization of `IsGoodQuadruple` directly in terms of `(X * Yᵀ).IsSymm` as written in
Definition 1(a) of the paper. -/
theorem isGoodQuadruple_iff_isSymm_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Matrix ι ι ℤ} :
    IsGoodQuadruple A B C D ↔
      (∀ r s : Fin 4, (![A, B, C, D] r * (![A, B, C, D] s)ᵀ).IsSymm) ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 =
          (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ) := by
  simp [isGoodQuadruple_iff]

section GoodProjections

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D : Matrix ι ι ℤ}

theorem IsGoodQuadruple.areAmicable_at (h : IsGoodQuadruple A B C D) (r s : Fin 4) :
    AreAmicable (![A, B, C, D] r) (![A, B, C, D] s) := by exact h.1 r s
theorem IsGoodQuadruple.isPmOne_first (h : IsGoodQuadruple A B C D) : A.IsPmOne := by exact h.2.1
theorem IsGoodQuadruple.isPmOne_second (h : IsGoodQuadruple A B C D) : B.IsPmOne := by
  exact h.2.2.1
theorem IsGoodQuadruple.isPmOne_third (h : IsGoodQuadruple A B C D) : C.IsPmOne := by
  exact h.2.2.2.1
theorem IsGoodQuadruple.isPmOne_fourth (h : IsGoodQuadruple A B C D) : D.IsPmOne := by
  exact h.2.2.2.2.1
theorem IsGoodQuadruple.isSkewType_first (h : IsGoodQuadruple A B C D) : IsSkewType A := by
  exact h.2.2.2.2.2.1
theorem IsGoodQuadruple.isSymm_second (h : IsGoodQuadruple A B C D) : B.IsSymm := by
  exact h.2.2.2.2.2.2.1
theorem IsGoodQuadruple.isSymm_third (h : IsGoodQuadruple A B C D) : C.IsSymm := by
  exact h.2.2.2.2.2.2.2.1
theorem IsGoodQuadruple.isSymm_fourth (h : IsGoodQuadruple A B C D) : D.IsSymm := by
  exact h.2.2.2.2.2.2.2.2.1
theorem IsGoodQuadruple.sum_sq_eq (h : IsGoodQuadruple A B C D) :
    A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ) := by
  exact h.2.2.2.2.2.2.2.2.2

theorem IsGoodQuadruple.areAmicable_ab (h : IsGoodQuadruple A B C D) : AreAmicable A B :=
  h.areAmicable_at 0 1
theorem IsGoodQuadruple.areAmicable_ac (h : IsGoodQuadruple A B C D) : AreAmicable A C :=
  h.areAmicable_at 0 2
theorem IsGoodQuadruple.areAmicable_ad (h : IsGoodQuadruple A B C D) : AreAmicable A D :=
  h.areAmicable_at 0 3
theorem IsGoodQuadruple.areAmicable_bc (h : IsGoodQuadruple A B C D) : AreAmicable B C :=
  h.areAmicable_at 1 2
theorem IsGoodQuadruple.areAmicable_bd (h : IsGoodQuadruple A B C D) : AreAmicable B D :=
  h.areAmicable_at 1 3
theorem IsGoodQuadruple.areAmicable_cd (h : IsGoodQuadruple A B C D) : AreAmicable C D :=
  h.areAmicable_at 2 3

theorem IsGoodQuadruple.commute_bc (h : IsGoodQuadruple A B C D) : Commute B C :=
  (areAmicable_iff_commute_of_isSymm h.isSymm_second h.isSymm_third).mp h.areAmicable_bc
theorem IsGoodQuadruple.commute_bd (h : IsGoodQuadruple A B C D) : Commute B D :=
  (areAmicable_iff_commute_of_isSymm h.isSymm_second h.isSymm_fourth).mp h.areAmicable_bd
theorem IsGoodQuadruple.commute_cd (h : IsGoodQuadruple A B C D) : Commute C D :=
  (areAmicable_iff_commute_of_isSymm h.isSymm_third h.isSymm_fourth).mp h.areAmicable_cd

/-- Every quadruple of good matrices is a Williamson-type quadruple (`Matrix.IsWilliamsonType`). -/
theorem IsGoodQuadruple.isWilliamsonType (h : IsGoodQuadruple A B C D) :
    IsWilliamsonType A B C D where
  isPmOne_A := h.isPmOne_first
  isPmOne_B := h.isPmOne_second
  isPmOne_C := h.isPmOne_third
  isPmOne_D := h.isPmOne_fourth
  gram_sum := by
    simpa only [sq, h.isSymm_second.eq, h.isSymm_third.eq, h.isSymm_fourth.eq] using h.sum_sq_eq
  amicable_AB := h.areAmicable_ab
  amicable_AC := h.areAmicable_ac
  amicable_AD := h.areAmicable_ad
  amicable_BC := h.areAmicable_bc
  amicable_BD := h.areAmicable_bd
  amicable_CD := h.areAmicable_cd

end GoodProjections

private lemma isSkewType_williamsonArray {ι R : Type*} [Ring R] {A B C D : Matrix ι ι R}
    (hA : IsSkewType A) (hB : B.IsSymm) (hC : C.IsSymm) (hD : D.IsSymm) :
    IsSkewType (williamsonArray A B C D) := by
  refine ⟨fun ⟨r, i⟩ ↦ ?_, ?_⟩
  · rw [williamsonArray_apply]
    fin_cases r <;> simp [hA.1 i]
  · rintro ⟨r, i⟩ ⟨s, j⟩ hpq
    rw [williamsonArray_apply, williamsonArray_apply]
    by_cases hrs : r = s
    · subst hrs
      have hij : i ≠ j := fun h ↦ hpq (Prod.ext rfl h)
      fin_cases r <;> simp [hA.2 i j hij]
    · fin_cases r <;> fin_cases s <;>
        simp_all [hB.apply j i, hC.apply j i, hD.apply j i]

/-- **Theorem 1** (`good.tex` lines 208–217, block-array form on `Fin 4 × ι`): if `(A, B, C, D)`
is a quadruple of good matrices, then `williamsonArray A B C D` (`[[A, B, C, D], [-B, A, D, -C],
[-C, -D, A, B], [-D, C, -B, A]]`) is a skew Hadamard matrix (`Matrix.IsSkewHadamard`). -/
theorem IsGoodQuadruple.isSkewHadamard_williamsonArray {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B C D : Matrix ι ι ℤ} (h : IsGoodQuadruple A B C D) :
    (williamsonArray A B C D).IsSkewHadamard := by
  rw [isSkewHadamard_iff_isHadamard_and_isSkewType]
  exact ⟨h.isWilliamsonType.isHadamard_williamsonArray,
    isSkewType_williamsonArray h.isSkewType_first h.isSymm_second h.isSymm_third h.isSymm_fourth⟩

/-- **Theorem 1** (`good.tex` lines 208–217, `Fin (4 * n)` form): if `A, B, C, D` are good
matrices of order `n`, then `williamsonMatrix A B C D` is a skew Hadamard matrix of order
`4 * n`. -/
theorem IsGoodQuadruple.isSkewHadamard_williamsonMatrix {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsGoodQuadruple A B C D) :
    (williamsonMatrix A B C D).IsSkewHadamard :=
  isSkewHadamard_reindex finProdFinEquiv h.isSkewHadamard_williamsonArray

end GoodQuadrupleAndWallis

/-! ### Circulant good matrices and row reversal -/

section CirculantGoodAndReverseRows

/-- Four `{±1}`-matrices `A, B, C, D` of order `n` satisfy condition `(a')`, `(b)`, `(c)`
(`IsCirculantGood`) if each is row-circulant (`Matrix.IsRowCirculant`), `A` is of skew type,
`B, C, D` are symmetric, and `A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * n) • 1`. -/
def IsCirculantGood {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsRowCirculant A ∧ IsRowCirculant B ∧ IsRowCirculant C ∧ IsRowCirculant D ∧
    A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
    IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
    A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)

theorem isCirculantGood_def {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℤ) :
    IsCirculantGood A B C D =
      (IsRowCirculant A ∧ IsRowCirculant B ∧ IsRowCirculant C ∧ IsRowCirculant D ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  rfl

theorem isCirculantGood_iff {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℤ} :
    IsCirculantGood A B C D ↔
      IsRowCirculant A ∧ IsRowCirculant B ∧ IsRowCirculant C ∧ IsRowCirculant D ∧
        A.IsPmOne ∧ B.IsPmOne ∧ C.IsPmOne ∧ D.IsPmOne ∧
        IsSkewType A ∧ B.IsSymm ∧ C.IsSymm ∧ D.IsSymm ∧
        A * Aᵀ + B ^ 2 + C ^ 2 + D ^ 2 = (4 * (n : ℤ)) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rfl

/-- Reverse the order of the rows of a square matrix on `Fin n` via `Fin.rev`. -/
@[expose] def reverseRows {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ M (Fin.rev i) j

theorem reverseRows_def {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) :
    reverseRows M = Matrix.of fun i j ↦ M (Fin.rev i) j := rfl

@[simp, grind =]
theorem reverseRows_apply {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    reverseRows M i j = M (Fin.rev i) j := rfl

/-- Reversing the rows twice returns the original matrix. -/
@[simp, grind =]
theorem reverseRows_reverseRows {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) :
    reverseRows (reverseRows M) = M := by ext i j; simp

/-- Reversing the rows preserves `Matrix.IsPmOne`. -/
theorem isPmOne_reverseRows {n : ℕ} {R : Type*} [One R] [Neg R] {M : Matrix (Fin n) (Fin n) R}
    (h : M.IsPmOne) : (reverseRows M).IsPmOne :=
  fun i j ↦ h (Fin.rev i) j

private lemma fin_rev_eq_neg_one_sub {n : ℕ} [NeZero n] (x : Fin n) :
    Fin.rev x = -1 - x := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact Subsingleton.elim _ _
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have hsum : (x + Fin.rev x) + 1 = 0 := by
      ext
      rw [Fin.val_add, Fin.val_add, Fin.val_zero, Fin.val_rev]
      have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt hn2
      have hx : x.val + (n - (x.val + 1)) = n - 1 := by have := x.isLt; omega
      have hmod1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, hx, hmod1, show n - 1 + 1 = n by omega, Nat.mod_self]
    calc Fin.rev x = ((x + Fin.rev x) + 1) - 1 - x := by abel
      _ = -1 - x := by rw [hsum, zero_sub]

/-- Reversing the rows of `rowCirculant v` of positive order `n` produces the back-circulant
matrix `backCirculant (fun k ↦ v (k + 1))`. -/
theorem reverseRows_rowCirculant_eq_backCirculant {n : ℕ} [NeZero n] {R : Type*}
    (v : Fin n → R) :
    reverseRows (rowCirculant v) = backCirculant (fun k ↦ v (k + 1)) := by
  ext i j
  simp only [reverseRows_apply, rowCirculant_apply, backCirculant_apply]
  congr 1
  rw [fin_rev_eq_neg_one_sub]
  abel

/-- Reversing the rows of any row-circulant matrix produces a symmetric matrix. -/
theorem isSymm_reverseRows_rowCirculant {n : ℕ} {R : Type*} (v : Fin n → R) :
    (reverseRows (rowCirculant v)).IsSymm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.ext fun i ↦ Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    rw [reverseRows_rowCirculant_eq_backCirculant]
    exact isSymm_backCirculant _

/-- Transpose invariance of a row-reversed row-circulant matrix. -/
@[simp]
theorem transpose_reverseRows_rowCirculant {n : ℕ} {R : Type*} (v : Fin n → R) :
    (reverseRows (rowCirculant v))ᵀ = reverseRows (rowCirculant v) :=
  (isSymm_reverseRows_rowCirculant v).eq

/-- Product identity for two matrices whose row reversals are symmetric:
`reverseRows M * (reverseRows N)ᵀ = Mᵀ * N`. -/
theorem reverseRows_mul_transpose_reverseRows {n : ℕ} {R : Type*} [Semiring R]
    {M N : Matrix (Fin n) (Fin n) R}
    (hM : (reverseRows M).IsSymm) (hN : (reverseRows N).IsSymm) :
    reverseRows M * (reverseRows N)ᵀ = Mᵀ * N := by
  rw [hN.eq, ← hM.eq]
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, reverseRows_apply]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- Squaring `reverseRows (rowCirculant v)` when `rowCirculant v` is symmetric yields
`rowCirculant v ^ 2`. -/
theorem reverseRows_rowCirculant_sq {n : ℕ} {R : Type*} [Semiring R] {v : Fin n → R}
    (hv : (rowCirculant v).IsSymm) :
    reverseRows (rowCirculant v) ^ 2 = rowCirculant v ^ 2 := by
  have hrev := isSymm_reverseRows_rowCirculant v
  calc reverseRows (rowCirculant v) ^ 2
      = reverseRows (rowCirculant v) * (reverseRows (rowCirculant v))ᵀ := by rw [sq, hrev.eq]
    _ = (rowCirculant v)ᵀ * rowCirculant v := reverseRows_mul_transpose_reverseRows hrev hrev
    _ = rowCirculant v ^ 2 := by rw [hv.eq, sq]

/-- Any row-circulant matrix is amicable (`Matrix.AreAmicable`) with the row reversal of any
row-circulant matrix over a commutative semiring. -/
theorem areAmicable_rowCirculant_reverseRows_rowCirculant {n : ℕ} {R : Type*} [CommSemiring R]
    (a b : Fin n → R) :
    AreAmicable (rowCirculant a) (reverseRows (rowCirculant b)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.ext fun i ↦ Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    rw [Matrix.areAmicable_iff, transpose_reverseRows_rowCirculant,
      reverseRows_rowCirculant_eq_backCirculant]
    exact rowCirculant_mul_backCirculant_eq_mul_transpose a _

/-- Row reversals of two symmetric row-circulant matrices are amicable (`Matrix.AreAmicable`). -/
theorem areAmicable_reverseRows_rowCirculant {n : ℕ} {R : Type*} [CommSemiring R]
    {b c : Fin n → R} (hb : (rowCirculant b).IsSymm) (hc : (rowCirculant c).IsSymm) :
    AreAmicable (reverseRows (rowCirculant b)) (reverseRows (rowCirculant c)) := by
  rw [← isSymm_mul_transpose_iff_areAmicable,
    reverseRows_mul_transpose_reverseRows (isSymm_reverseRows_rowCirculant b)
      (isSymm_reverseRows_rowCirculant c),
    hb.eq, IsSymm, transpose_mul, hc.eq, hb.eq, rowCirculant_mul_comm]

/-- Row-reversal bridge (`good.tex` lines 236–240): reversing the rows of `B, C, D` turns any
circulant good quadruple into a genuine quadruple of good matrices (`IsGoodQuadruple`). -/
theorem IsCirculantGood.isGoodQuadruple_reverseRows {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsCirculantGood A B C D) :
    IsGoodQuadruple A (reverseRows B) (reverseRows C) (reverseRows D) := by
  rcases h with ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩,
    hApm, hBpm, hCpm, hDpm, hAsk, hBsym, hCsym, hDsym, hsum⟩
  let v : Fin 4 → Matrix (Fin n) (Fin n) ℤ :=
    ![rowCirculant a, reverseRows (rowCirculant b), reverseRows (rowCirculant c),
      reverseRows (rowCirculant d)]
  have hv0 : v 0 = rowCirculant a := rfl
  have hv1 : v 1 = reverseRows (rowCirculant b) := rfl
  have hv2 : v ⟨2, by decide⟩ = reverseRows (rowCirculant c) := rfl
  have hv3 : v ⟨3, by decide⟩ = reverseRows (rowCirculant d) := rfl
  refine ⟨fun r s ↦ ?_, hApm, isPmOne_reverseRows hBpm, isPmOne_reverseRows hCpm,
    isPmOne_reverseRows hDpm, hAsk, isSymm_reverseRows_rowCirculant b,
    isSymm_reverseRows_rowCirculant c, isSymm_reverseRows_rowCirculant d, ?_⟩
  · change AreAmicable (v r) (v s)
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hv0, hv1, hv2, hv3]
    exacts [AreAmicable.refl _, areAmicable_rowCirculant_reverseRows_rowCirculant a b,
      areAmicable_rowCirculant_reverseRows_rowCirculant a c,
      areAmicable_rowCirculant_reverseRows_rowCirculant a d,
      (areAmicable_rowCirculant_reverseRows_rowCirculant a b).symm, AreAmicable.refl _,
      areAmicable_reverseRows_rowCirculant hBsym hCsym,
      areAmicable_reverseRows_rowCirculant hBsym hDsym,
      (areAmicable_rowCirculant_reverseRows_rowCirculant a c).symm,
      areAmicable_reverseRows_rowCirculant hCsym hBsym, AreAmicable.refl _,
      areAmicable_reverseRows_rowCirculant hCsym hDsym,
      (areAmicable_rowCirculant_reverseRows_rowCirculant a d).symm,
      areAmicable_reverseRows_rowCirculant hDsym hBsym,
      areAmicable_reverseRows_rowCirculant hDsym hCsym, AreAmicable.refl _]
  · rw [reverseRows_rowCirculant_sq hBsym, reverseRows_rowCirculant_sq hCsym,
      reverseRows_rowCirculant_sq hDsym, Fintype.card_fin]
    exact hsum

/-- Any quadruple of circulant good matrices yields a skew Hadamard matrix of order `4 * n` via
`williamsonMatrix`. -/
theorem IsCirculantGood.isSkewHadamard_williamsonMatrix {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℤ} (h : IsCirculantGood A B C D) :
    (williamsonMatrix A (reverseRows B) (reverseRows C) (reverseRows D)).IsSkewHadamard :=
  h.isGoodQuadruple_reverseRows.isSkewHadamard_williamsonMatrix

end CirculantGoodAndReverseRows

end Papers.arxiv_1811_05094
