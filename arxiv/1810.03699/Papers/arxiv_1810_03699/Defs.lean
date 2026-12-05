module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.ClusterAlgebra.Seed

import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric Matrices, Quiver Multigraphs, and Arrow Mutation

This module formalizes the quiver and matrix mutation background in Section 2.1 of Grace Zhang,
*"Stable Cluster Variables"* (`arXiv:1810.03699v1`), together with the directed multigraph 2-cycle
mutation framework introduced in Section 4.

1. **Skew-symmetric matrices, quiver multigraphs, and 4-step mutation**:
   - `Papers.arxiv_1810_03699.IsSkewSymmetric` (`Bᵀ = -B`), implying zero diagonal and absence of
     2-cycles over `ℤ`.
   - `Papers.arxiv_1810_03699.matrixMutation_apply_piecewise` and
     `Papers.arxiv_1810_03699.matrixMutation_refl_apply_piecewise`: agreement of
     `TauCeti.matrixMutation` with the four-branch piecewise formula.
   - `Papers.arxiv_1810_03699.IsQuiverMultigraph`, `Papers.arxiv_1810_03699.signedAdjacency`,
     `Papers.arxiv_1810_03699.quiverMultigraphOfMatrix`,
     `Papers.arxiv_1810_03699.quiverMultigraphEquivSkewSymmetric`,
     `Papers.arxiv_1810_03699.mutateQuiverMultigraph`, and
     `Papers.arxiv_1810_03699.mutateMultigraphLabels`: bijection between loop-free, 2-cycle-free
     directed multigraphs and skew-symmetric integer matrices, intertwining the four-step
     arrow-mutation algorithm with `TauCeti.matrixMutation` and `TauCeti.clusterTupleMutation`.
2. **Directed multigraph mutation with mutable 2-cycles (`K ⊕ K`)**:
   - `Papers.arxiv_1810_03699.MultigraphSeed`,
     `Papers.arxiv_1810_03699.mutateMultigraphEdgesWithTwoCycles`, and
     `Papers.arxiv_1810_03699.mutateMultigraphWithTwoCycles`: directed multigraph mutation on
     `K ⊕ K` retaining mutable 2-cycles while deleting self-loops and cancelling frozen-incident
     2-cycles, reducing to `TauCeti.ClusterSeed.mutate` when no mutable 2-cycles are present.

## Main declarations

- `Papers.arxiv_1810_03699.IsSkewSymmetric`,
  `Papers.arxiv_1810_03699.matrixMutation_apply_piecewise`,
  `Papers.arxiv_1810_03699.matrixMutation_refl_apply_piecewise`
- `Papers.arxiv_1810_03699.IsQuiverMultigraph`, `Papers.arxiv_1810_03699.signedAdjacency`,
  `Papers.arxiv_1810_03699.quiverMultigraphOfMatrix`,
  `Papers.arxiv_1810_03699.quiverMultigraphEquivSkewSymmetric`,
  `Papers.arxiv_1810_03699.addTwoPaths`, `Papers.arxiv_1810_03699.cancelTwoCyclesAndLoops`,
  `Papers.arxiv_1810_03699.reverseIncidentArrows`,
  `Papers.arxiv_1810_03699.mutateQuiverMultigraph`,
  `Papers.arxiv_1810_03699.mutateMultigraphLabels`,
  `Papers.arxiv_1810_03699.signedAdjacency_mutateQuiverMultigraph`,
  `Papers.arxiv_1810_03699.mutateMultigraphLabels_eq_clusterTupleMutation`
- `Papers.arxiv_1810_03699.MultigraphSeed`,
  `Papers.arxiv_1810_03699.mutateMultigraphEdgesWithTwoCycles`,
  `Papers.arxiv_1810_03699.mutateMultigraphWithTwoCycles`,
  `Papers.arxiv_1810_03699.signedAdjacency_mutateMultigraphEdgesWithTwoCycles`,
  `Papers.arxiv_1810_03699.toClusterSeed_mutateMultigraphWithTwoCycles`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Section 2.1 (`lines 86–108`): `Papers.arxiv_1810_03699.IsSkewSymmetric`,
    `Papers.arxiv_1810_03699.matrixMutation_refl_apply_piecewise`,
    `Papers.arxiv_1810_03699.IsQuiverMultigraph`, `Papers.arxiv_1810_03699.signedAdjacency`,
    `Papers.arxiv_1810_03699.quiverMultigraphEquivSkewSymmetric`,
    `Papers.arxiv_1810_03699.mutateQuiverMultigraph`,
    `Papers.arxiv_1810_03699.mutateMultigraphLabels`.
  - Section 4 multigraph mutation convention (`line 486`):
    `Papers.arxiv_1810_03699.MultigraphSeed`,
    `Papers.arxiv_1810_03699.mutateMultigraphEdgesWithTwoCycles`,
    `Papers.arxiv_1810_03699.mutateMultigraphWithTwoCycles`.

## Formalization notes

In Section 2.1 (`stable_cluster_variables_arxiv.tex`, line 98), the displayed exchange formula
writes scalar multiples $\prod_{B_{jk} > 0} B_{jk} \ell_j + \prod_{B_{kj} > 0} B_{kj} \ell_j$ in
place of the multiplicities-as-exponents products $\prod_{B_{jk} > 0} \ell_j^{B_{jk}} +
\prod_{B_{kj} > 0} \ell_j^{B_{kj}}$ stated in Step 1 of the arrow algorithm on line 102
(`Papers.arxiv_1810_03699.mutateMultigraphLabels`); the Kronecker separation witness is proved in
`Papers.arxiv_1810_03699.FramedSeed`.
-/

public section

namespace Papers.arxiv_1810_03699

open Matrix TauCeti

/-! ### 1. Skew-Symmetric Matrices -/

section SkewSymmetric

variable {V R : Type*}

/-- A square matrix `B : Matrix V V R` is *skew-symmetric* if `Bᵀ = -B`. -/
def IsSkewSymmetric [Neg R] (B : Matrix V V R) : Prop := Bᵀ = -B

theorem isSkewSymmetric_def [Neg R] (B : Matrix V V R) : IsSkewSymmetric B = (Bᵀ = -B) := by rfl

/-- Entrywise characterization of skew-symmetry: `IsSkewSymmetric B` holds if and only if
`B j i = -B i j` for all `i, j : V`. -/
@[grind =] theorem isSkewSymmetric_iff [Neg R] {B : Matrix V V R} :
    IsSkewSymmetric B ↔ ∀ i j : V, B j i = -B i j := by
  rw [isSkewSymmetric_def, ← Matrix.ext_iff]; rfl

/-- Transpose identity `Bᵀ = -B` for a skew-symmetric matrix. -/
theorem IsSkewSymmetric.transpose_eq [Neg R] {B : Matrix V V R} (hB : IsSkewSymmetric B) :
    Bᵀ = -B := hB

/-- Transposed-entry negation law `B j i = -B i j` for a skew-symmetric matrix. -/
theorem IsSkewSymmetric.apply [Neg R] {B : Matrix V V R} (hB : IsSkewSymmetric B) (i j : V) :
    B j i = -B i j := isSkewSymmetric_iff.mp hB i j

@[simp] theorem isSkewSymmetric_zero [AddGroup R] : IsSkewSymmetric (0 : Matrix V V R) :=
  isSkewSymmetric_iff.mpr fun _ _ ↦ by simp

/-- Negating a skew-symmetric matrix preserves skew-symmetry. -/
protected theorem IsSkewSymmetric.neg [AddGroup R] {B : Matrix V V R} (hB : IsSkewSymmetric B) :
    IsSkewSymmetric (-B) := isSkewSymmetric_iff.mpr fun i j ↦ by simp [hB.apply j i]

end SkewSymmetric

section IntSkewSymmetric

variable {V : Type*} {B : Matrix V V ℤ}

/-- A skew-symmetric integer matrix is skew-symmetrized by the constant unit family `fun _ ↦ 1`. -/
theorem IsSkewSymmetric.isSkewSymmetrizer_one (hB : IsSkewSymmetric B) :
    B.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := zero_lt_one
  mul_apply i j := by simp [hB.apply j i]

/-- Over `ℤ`, skew-symmetry is equivalent to `IsSkewSymmetrizer (fun _ ↦ 1)`. -/
theorem isSkewSymmetric_iff_isSkewSymmetrizer_one :
    IsSkewSymmetric B ↔ B.IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨IsSkewSymmetric.isSkewSymmetrizer_one, fun h ↦
    isSkewSymmetric_iff.mpr fun i j ↦ by simpa using h.mul_apply j i⟩

/-- Every skew-symmetric integer matrix has zero diagonal (no self-loops). -/
theorem IsSkewSymmetric.apply_self (hB : IsSkewSymmetric B) (i : V) : B i i = 0 :=
  hB.isSkewSymmetrizer_one.apply_self i

/-- A skew-symmetric integer matrix has no 2-cycles (`¬(0 < B i j ∧ 0 < B j i)`). -/
theorem IsSkewSymmetric.not_pos_and_pos (hB : IsSkewSymmetric B) (i j : V) :
    ¬ (0 < B i j ∧ 0 < B j i) := by
  rintro ⟨hij, hji⟩
  have hlt : B j i < 0 := hB.isSkewSymmetrizer_one.apply_pos_iff.mp hij
  omega

/-- Positive part of a transposed entry in a skew-symmetric integer matrix. -/
theorem IsSkewSymmetric.posPart_transpose (hB : IsSkewSymmetric B) (i j : V) :
    (B j i)⁺ = (B i j)⁻ := by simpa using hB.isSkewSymmetrizer_one.mul_posPart j i

/-- Negative part of a transposed entry in a skew-symmetric integer matrix. -/
theorem IsSkewSymmetric.negPart_transpose (hB : IsSkewSymmetric B) (i j : V) :
    (B j i)⁻ = (B i j)⁺ := by simpa using hB.isSkewSymmetrizer_one.mul_negPart j i

/-- Square Fomin–Zelevinsky matrix mutation preserves skew-symmetry. -/
protected theorem IsSkewSymmetric.matrixMutation [DecidableEq V] (hB : IsSkewSymmetric B) (k : V) :
    IsSkewSymmetric (TauCeti.matrixMutation (Function.Embedding.refl V) B k) :=
  isSkewSymmetric_iff_isSkewSymmetrizer_one.mpr (hB.isSkewSymmetrizer_one.matrixMutation k)

end IntSkewSymmetric

/-! ### 2. Piecewise Matrix Mutation and the 4-Step Quiver Mutation Algorithm -/

section PiecewiseAndMultigraph

/-- Equivalence of `TauCeti.matrixMutation` with the four-branch piecewise formula. -/
theorem matrixMutation_apply_piecewise {I K : Type*} [DecidableEq I] [DecidableEq K]
    (row : K ↪ I) (B : Matrix I K ℤ) (k : K) (i : I) (j : K) :
    matrixMutation row B k i j =
      if i = row k ∨ j = k then -B i j
      else if 0 < B i k ∧ 0 < B (row k) j then B i j + B i k * B (row k) j
      else if B i k < 0 ∧ B (row k) j < 0 then B i j - B i k * B (row k) j
      else B i j := by
  rw [matrixMutation_apply]
  by_cases hrc : i = row k ∨ j = k
  · rw [ite_eq_left hrc, ite_eq_left hrc]
  · rw [ite_eq_right hrc, ite_eq_right hrc]
    by_cases hpos : 0 < B i k ∧ 0 < B (row k) j
    · rw [ite_eq_left hpos, posPart_eq_self.mpr hpos.1.le, posPart_eq_self.mpr hpos.2.le,
        negPart_eq_zero.mpr hpos.1.le, zero_mul, sub_zero]
    · rw [ite_eq_right hpos]
      by_cases hneg : B i k < 0 ∧ B (row k) j < 0
      · rw [ite_eq_left hneg, posPart_eq_zero.mpr hneg.1.le, zero_mul, add_zero,
          negPart_eq_neg.mpr hneg.1.le, negPart_eq_neg.mpr hneg.2.le, neg_mul_neg, sub_eq_add_neg]
      · rw [ite_eq_right hneg]
        have hp0 : (B i k)⁺ * (B (row k) j)⁺ = 0 := by
          rcases not_and_or.mp hpos with h1 | h2
          · rw [posPart_eq_zero.mpr (not_lt.mp h1), zero_mul]
          · rw [posPart_eq_zero.mpr (not_lt.mp h2), mul_zero]
        have hn0 : (B i k)⁻ * (B (row k) j)⁻ = 0 := by
          rcases not_and_or.mp hneg with h1 | h2
          · rw [negPart_eq_zero.mpr (not_lt.mp h1), zero_mul]
          · rw [negPart_eq_zero.mpr (not_lt.mp h2), mul_zero]
        rw [hp0, hn0, add_zero, sub_zero]

/-- Four-branch piecewise formula for square matrix mutation `matrixMutation (Embedding.refl V)`. -/
theorem matrixMutation_refl_apply_piecewise {V : Type*} [DecidableEq V]
    (B : Matrix V V ℤ) (k i j : V) :
    matrixMutation (Function.Embedding.refl V) B k i j =
      if i = k ∨ j = k then -B i j
      else if 0 < B i k ∧ 0 < B k j then B i j + B i k * B k j
      else if B i k < 0 ∧ B k j < 0 then B i j - B i k * B k j
      else B i j :=
  matrixMutation_apply_piecewise (Function.Embedding.refl V) B k i j

/-- A directed multigraph `E : Matrix V V ℕ` is a *quiver multigraph* if it has no self-loops
(`∀ i, E i i = 0`) and no 2-cycles (`∀ i j, E i j = 0 ∨ E j i = 0`). -/
def IsQuiverMultigraph {V : Type*} (E : Matrix V V ℕ) : Prop :=
  (∀ i : V, E i i = 0) ∧ ∀ i j : V, E i j = 0 ∨ E j i = 0

theorem isQuiverMultigraph_def {V : Type*} (E : Matrix V V ℕ) :
    IsQuiverMultigraph E = ((∀ i : V, E i i = 0) ∧ ∀ i j : V, E i j = 0 ∨ E j i = 0) := by rfl

/-- Logical characterization of `IsQuiverMultigraph E` as absence of self-loops and 2-cycles. -/
@[grind =] theorem isQuiverMultigraph_iff {V : Type*} {E : Matrix V V ℕ} :
    IsQuiverMultigraph E ↔ (∀ i : V, E i i = 0) ∧ ∀ i j : V, E i j = 0 ∨ E j i = 0 := Iff.rfl

/-- Absence of self-loops in a quiver multigraph. -/
theorem IsQuiverMultigraph.apply_self {V : Type*} {E : Matrix V V ℕ} (hE : IsQuiverMultigraph E)
    (i : V) : E i i = 0 := hE.1 i

/-- Absence of 2-cycles in a quiver multigraph. -/
theorem IsQuiverMultigraph.eq_zero_or {V : Type*} {E : Matrix V V ℕ} (hE : IsQuiverMultigraph E)
    (i j : V) : E i j = 0 ∨ E j i = 0 := hE.2 i j

/-- Signed adjacency matrix `(E i j : ℤ) - (E j i : ℤ)` of a directed multigraph `E`. -/
def signedAdjacency {V : Type*} (E : Matrix V V ℕ) : Matrix V V ℤ :=
  Matrix.of fun i j ↦ (E i j : ℤ) - (E j i : ℤ)

theorem signedAdjacency_def {V : Type*} (E : Matrix V V ℕ) :
    signedAdjacency E = Matrix.of fun i j ↦ (E i j : ℤ) - (E j i : ℤ) := by rfl

@[simp, grind =] theorem signedAdjacency_apply {V : Type*} (E : Matrix V V ℕ) (i j : V) :
    signedAdjacency E i j = (E i j : ℤ) - (E j i : ℤ) := by rfl

/-- Every `signedAdjacency` matrix is skew-symmetric. -/
theorem isSkewSymmetric_signedAdjacency {V : Type*} (E : Matrix V V ℕ) :
    IsSkewSymmetric (signedAdjacency E) :=
  isSkewSymmetric_iff.mpr fun _ _ ↦ by simp

/-- Directed multigraph of positive arrow counts `(B i j)⁺.toNat` extracted from `B`. -/
def quiverMultigraphOfMatrix {V : Type*} (B : Matrix V V ℤ) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ (B i j)⁺.toNat

theorem quiverMultigraphOfMatrix_def {V : Type*} (B : Matrix V V ℤ) :
    quiverMultigraphOfMatrix B = Matrix.of fun i j ↦ (B i j)⁺.toNat := by rfl

@[simp, grind =] theorem quiverMultigraphOfMatrix_apply {V : Type*} (B : Matrix V V ℤ) (i j : V) :
    quiverMultigraphOfMatrix B i j = (B i j)⁺.toNat := by rfl

/-- The multigraph extracted from a skew-symmetric integer matrix is loop-free and 2-cycle-free. -/
theorem isQuiverMultigraph_quiverMultigraphOfMatrix {V : Type*} {B : Matrix V V ℤ}
    (hB : IsSkewSymmetric B) : IsQuiverMultigraph (quiverMultigraphOfMatrix B) := by
  refine ⟨fun i ↦ by simp [hB.apply_self i], fun i j ↦ ?_⟩
  by_cases hij : 0 < B i j
  · right; simp [posPart_eq_zero.mpr (hB.isSkewSymmetrizer_one.apply_pos_iff.mp hij).le]
  · left; simp [posPart_eq_zero.mpr (not_lt.mp hij)]

private lemma posPart_sub_natCast_of_or_zero {a b : ℕ} (h : a = 0 ∨ b = 0) :
    (((a : ℤ) - (b : ℤ))⁺).toNat = a ∧ (((a : ℤ) - (b : ℤ))⁻).toNat = b ∧
      ((a : ℤ) - (b : ℤ))⁺ = (a : ℤ) ∧ ((a : ℤ) - (b : ℤ))⁻ = (b : ℤ) := by
  rcases h with rfl | rfl <;> simp

/-- On a 2-cycle-free pair `(i, j)`, `((signedAdjacency E i j)⁺).toNat` recovers `E i j`. -/
theorem posPart_toNat_signedAdjacency {V : Type*} {E : Matrix V V ℕ} {i j : V}
    (h : E i j = 0 ∨ E j i = 0) : ((signedAdjacency E i j)⁺).toNat = E i j :=
  (posPart_sub_natCast_of_or_zero h).1

/-- On a 2-cycle-free pair `(i, j)`, `((signedAdjacency E i j)⁻).toNat` recovers `E j i`. -/
theorem negPart_toNat_signedAdjacency {V : Type*} {E : Matrix V V ℕ} {i j : V}
    (h : E i j = 0 ∨ E j i = 0) : ((signedAdjacency E i j)⁻).toNat = E j i :=
  (posPart_sub_natCast_of_or_zero h).2.1

@[simp, grind =] theorem quiverMultigraphOfMatrix_signedAdjacency {V : Type*} {E : Matrix V V ℕ}
    (hE : IsQuiverMultigraph E) : quiverMultigraphOfMatrix (signedAdjacency E) = E := by
  ext i j; exact posPart_toNat_signedAdjacency (hE.2 i j)

@[simp, grind =] theorem signedAdjacency_quiverMultigraphOfMatrix {V : Type*} {B : Matrix V V ℤ}
    (hB : IsSkewSymmetric B) : signedAdjacency (quiverMultigraphOfMatrix B) = B := by
  ext i j
  rw [signedAdjacency_apply, quiverMultigraphOfMatrix_apply, quiverMultigraphOfMatrix_apply,
    Int.toNat_of_nonneg (posPart_nonneg _), Int.toNat_of_nonneg (posPart_nonneg _),
    hB.posPart_transpose i j, posPart_sub_negPart]

/-- Bijection between loop-free, 2-cycle-free directed multigraphs and skew-symmetric matrices. -/
def quiverMultigraphEquivSkewSymmetric (V : Type*) :
    { E : Matrix V V ℕ // IsQuiverMultigraph E } ≃
      { B : Matrix V V ℤ // IsSkewSymmetric B } where
  toFun E := ⟨signedAdjacency E.1, isSkewSymmetric_signedAdjacency E.1⟩
  invFun B := ⟨quiverMultigraphOfMatrix B.1, isQuiverMultigraph_quiverMultigraphOfMatrix B.2⟩
  left_inv E := Subtype.ext (quiverMultigraphOfMatrix_signedAdjacency E.2)
  right_inv B := Subtype.ext (signedAdjacency_quiverMultigraphOfMatrix B.2)

@[simp, grind =] theorem quiverMultigraphEquivSkewSymmetric_apply {V : Type*}
    (E : { E : Matrix V V ℕ // IsQuiverMultigraph E }) :
    (quiverMultigraphEquivSkewSymmetric V E).1 = signedAdjacency E.1 := by rfl

@[simp, grind =] theorem quiverMultigraphEquivSkewSymmetric_symm_apply {V : Type*}
    (B : { B : Matrix V V ℤ // IsSkewSymmetric B }) :
    ((quiverMultigraphEquivSkewSymmetric V).symm B).1 = quiverMultigraphOfMatrix B.1 := by rfl

/-- Step 2 of the arrow-mutation algorithm: add `E i k * E k j` 2-paths for `i ≠ k`, `j ≠ k`. -/
def addTwoPaths {V : Type*} [DecidableEq V] (E : Matrix V V ℕ) (k : V) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ if i = k ∨ j = k then E i j else E i j + E i k * E k j

theorem addTwoPaths_def {V : Type*} [DecidableEq V] (E : Matrix V V ℕ) (k : V) :
    addTwoPaths E k =
      Matrix.of fun i j ↦ if i = k ∨ j = k then E i j else E i j + E i k * E k j := by rfl

@[simp, grind =] theorem addTwoPaths_apply {V : Type*} [DecidableEq V] (E : Matrix V V ℕ)
    (k i j : V) :
    addTwoPaths E k i j = if i = k ∨ j = k then E i j else E i j + E i k * E k j := by rfl

/-- Step 3 of the arrow-mutation algorithm: cancel 2-cycles and self-loops via
`E i j - min (E i j) (E j i)`. -/
def cancelTwoCyclesAndLoops {V : Type*} (E : Matrix V V ℕ) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ E i j - min (E i j) (E j i)

theorem cancelTwoCyclesAndLoops_def {V : Type*} (E : Matrix V V ℕ) :
    cancelTwoCyclesAndLoops E = Matrix.of fun i j ↦ E i j - min (E i j) (E j i) := by rfl

@[simp, grind =] theorem cancelTwoCyclesAndLoops_apply {V : Type*} (E : Matrix V V ℕ) (i j : V) :
    cancelTwoCyclesAndLoops E i j = E i j - min (E i j) (E j i) := by rfl

/-- Step 4 of the arrow-mutation algorithm: reverse all arrows incident to `k`. -/
def reverseIncidentArrows {V : Type*} [DecidableEq V] (E : Matrix V V ℕ) (k : V) : Matrix V V ℕ :=
  Matrix.of fun i j ↦ if i = k ∨ j = k then E j i else E i j

theorem reverseIncidentArrows_def {V : Type*} [DecidableEq V] (E : Matrix V V ℕ) (k : V) :
    reverseIncidentArrows E k = Matrix.of fun i j ↦ if i = k ∨ j = k then E j i else E i j := by rfl

@[simp, grind =] theorem reverseIncidentArrows_apply {V : Type*} [DecidableEq V] (E : Matrix V V ℕ)
    (k i j : V) :
    reverseIncidentArrows E k i j = if i = k ∨ j = k then E j i else E i j := by rfl

/-- Four-step quiver arrow-mutation of a directed multigraph `E` at vertex `k`. -/
def mutateQuiverMultigraph {V : Type*} [DecidableEq V] (E : Matrix V V ℕ) (k : V) :
    Matrix V V ℕ :=
  reverseIncidentArrows (cancelTwoCyclesAndLoops (addTwoPaths E k)) k

theorem mutateQuiverMultigraph_def {V : Type*} [DecidableEq V] (E : Matrix V V ℕ) (k : V) :
    mutateQuiverMultigraph E k =
      reverseIncidentArrows (cancelTwoCyclesAndLoops (addTwoPaths E k)) k := by rfl

/-- Entrywise expansion of `mutateQuiverMultigraph E k i j`. -/
theorem mutateQuiverMultigraph_apply {V : Type*} [DecidableEq V] (E : Matrix V V ℕ)
    (k i j : V) :
    mutateQuiverMultigraph E k i j =
      reverseIncidentArrows (cancelTwoCyclesAndLoops (addTwoPaths E k)) k i j := by rfl

private lemma sub_min_cast_sub {a b : ℕ} :
    ((a - min a b : ℕ) : ℤ) - ((b - min b a : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by
  rw [Nat.cast_sub (Nat.min_le_left a b), Nat.cast_sub (Nat.min_le_left b a), Nat.min_comm b a]
  ring

private lemma sub_min_eq_zero_or {a b : ℕ} : a - min a b = 0 ∨ b - min b a = 0 := by
  rcases le_total a b with hab | hba
  · left; rw [Nat.min_eq_left hab, Nat.sub_self]
  · right; rw [Nat.min_eq_left hba, Nat.sub_self]

/-- `mutateQuiverMultigraph E k` is always loop-free and 2-cycle-free. -/
theorem isQuiverMultigraph_mutateQuiverMultigraph {V : Type*} [DecidableEq V]
    (E : Matrix V V ℕ) (k : V) : IsQuiverMultigraph (mutateQuiverMultigraph E k) := by
  refine ⟨fun i ↦ by simp [mutateQuiverMultigraph_def], fun i j ↦ ?_⟩
  simp only [mutateQuiverMultigraph_def, reverseIncidentArrows_apply, cancelTwoCyclesAndLoops_apply]
  by_cases hij : i = k ∨ j = k
  · simp only [hij, hij.symm, ↓reduceIte]; exact sub_min_eq_zero_or
  · have hji : ¬ (j = k ∨ i = k) := fun h ↦ hij h.symm
    simp only [hij, hji, ↓reduceIte]; exact sub_min_eq_zero_or

/-- On any loop-free, 2-cycle-free multigraph `E`, the 4-step arrow-mutation algorithm corresponds
under `signedAdjacency` to `TauCeti.matrixMutation (Function.Embedding.refl V)`. -/
theorem signedAdjacency_mutateQuiverMultigraph {V : Type*} [DecidableEq V] {E : Matrix V V ℕ}
    (hE : IsQuiverMultigraph E) (k : V) :
    signedAdjacency (mutateQuiverMultigraph E k) =
      matrixMutation (Function.Embedding.refl V) (signedAdjacency E) k := by
  ext i j
  simp only [mutateQuiverMultigraph_def, signedAdjacency_apply, reverseIncidentArrows_apply,
    cancelTwoCyclesAndLoops_apply, matrixMutation_apply, Function.Embedding.refl_apply]
  by_cases hrc : i = k ∨ j = k
  · simp only [hrc, hrc.symm, ↓reduceIte, sub_min_cast_sub, addTwoPaths_apply]; ring
  · have hcr : ¬ (j = k ∨ i = k) := fun h ↦ hrc h.symm
    simp only [hrc, hcr, ↓reduceIte, sub_min_cast_sub, addTwoPaths_apply]
    have hik := posPart_sub_natCast_of_or_zero (hE.2 i k)
    have hkj := posPart_sub_natCast_of_or_zero (hE.2 k j)
    rw [hik.2.2.1, hik.2.2.2, hkj.2.2.1, hkj.2.2.2]; push_cast; ring

/-- Inverse form of the bijective arrow-mutation correspondence on skew-symmetric matrices. -/
theorem mutateQuiverMultigraph_quiverMultigraphOfMatrix {V : Type*} [DecidableEq V]
    {B : Matrix V V ℤ} (hB : IsSkewSymmetric B) (k : V) :
    mutateQuiverMultigraph (quiverMultigraphOfMatrix B) k =
      quiverMultigraphOfMatrix (matrixMutation (Function.Embedding.refl V) B k) := by
  have h1 := signedAdjacency_mutateQuiverMultigraph
    (isQuiverMultigraph_quiverMultigraphOfMatrix hB) k
  rw [signedAdjacency_quiverMultigraphOfMatrix hB] at h1
  rw [← h1, quiverMultigraphOfMatrix_signedAdjacency
    (isQuiverMultigraph_mutateQuiverMultigraph _ k)]

/-- Step 1 of the arrow-mutation algorithm: update vertex label `ℓ k` to
`((∏ j, ℓ j ^ E j k) + (∏ j, ℓ j ^ E k j)) / ℓ k` while keeping all other labels fixed. -/
def mutateMultigraphLabels {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (ℓ : V → F) (E : Matrix V V ℕ) (k : V) : V → F :=
  fun i ↦ if i = k then ((∏ j : V, ℓ j ^ E j k) + (∏ j : V, ℓ j ^ E k j)) / ℓ k else ℓ i

theorem mutateMultigraphLabels_def {V F : Type*} [Fintype V] [DecidableEq V] [Field F]
    (ℓ : V → F) (E : Matrix V V ℕ) (k : V) :
    mutateMultigraphLabels ℓ E k =
      fun i ↦
        if i = k then ((∏ j : V, ℓ j ^ E j k) + (∏ j : V, ℓ j ^ E k j)) / ℓ k else ℓ i := by
  rfl

@[simp, grind =] theorem mutateMultigraphLabels_apply {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] (ℓ : V → F) (E : Matrix V V ℕ) (k i : V) :
    mutateMultigraphLabels ℓ E k i =
      if i = k then ((∏ j : V, ℓ j ^ E j k) + (∏ j : V, ℓ j ^ E k j)) / ℓ k else ℓ i := by rfl

/-- Whenever `E` has no 2-cycles incident to `k`, `mutateMultigraphLabels ℓ E k` agrees with
`clusterTupleMutation ℓ (signedAdjacency E) k`. -/
theorem mutateMultigraphLabels_eq_clusterTupleMutation {V F : Type*} [Fintype V] [DecidableEq V]
    [Field F] (ℓ : V → F) {E : Matrix V V ℕ} {k : V} (hk : ∀ j : V, E j k = 0 ∨ E k j = 0) :
    mutateMultigraphLabels ℓ E k = clusterTupleMutation ℓ (signedAdjacency E) k := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [mutateMultigraphLabels_apply, clusterTupleMutation_apply, ↓reduceIte,
      clusterExchangeBinomial_def, clusterPosMonomial_def, clusterNegMonomial_def]
    have hpos : (∏ j : V, ℓ j ^ E j i) = ∏ j : V, ℓ j ^ ((signedAdjacency E j i)⁺).toNat :=
      Finset.prod_congr rfl fun j _ ↦ by rw [posPart_toNat_signedAdjacency (hk j)]
    have hneg : (∏ j : V, ℓ j ^ E i j) = ∏ j : V, ℓ j ^ ((signedAdjacency E j i)⁻).toNat :=
      Finset.prod_congr rfl fun j _ ↦ by rw [negPart_toNat_signedAdjacency (hk j)]
    rw [hpos, hneg, div_eq_inv_mul]
  · simp [hik]

end PiecewiseAndMultigraph

/-! ### 3. Directed Multigraph Mutation with 2-Cycles (`K ⊕ K`) -/

section MultigraphWithTwoCycles

/-- A labeled directed multigraph seed `(x, E)` with vertex labels `x : V → F` and nonnegative
directed edge multiplicities `E : Matrix V V ℕ`. -/
@[ext]
structure MultigraphSeed (V F : Type*) where
  /-- Vertex labels of the multigraph seed. -/
  x : V → F
  /-- Directed arrow multiplicity matrix of the multigraph seed. -/
  E : Matrix V V ℕ

/-- Associated `ClusterSeed` obtained by taking `signedAdjacency s.E`. -/
def MultigraphSeed.toClusterSeed {V F : Type*} (s : MultigraphSeed V F) : ClusterSeed V F :=
  ⟨s.x, signedAdjacency s.E⟩

theorem MultigraphSeed.toClusterSeed_def {V F : Type*} (s : MultigraphSeed V F) :
    s.toClusterSeed = ⟨s.x, signedAdjacency s.E⟩ := by rfl

@[simp, grind =] theorem MultigraphSeed.toClusterSeed_x {V F : Type*} (s : MultigraphSeed V F) :
    s.toClusterSeed.x = s.x := by rfl

@[simp, grind =] theorem MultigraphSeed.toClusterSeed_B {V F : Type*} (s : MultigraphSeed V F) :
    s.toClusterSeed.B = signedAdjacency s.E := by rfl

/-- Edge-multiplicity update on `K ⊕ K` at mutable vertex `k : K` permitting mutable 2-cycles:
add 2-paths through `Sum.inl k`, delete all self-loops, cancel newly created 2-cycles involving
frozen vertices (`¬(i.isLeft ∧ j.isLeft)`), and reverse arrows incident to `Sum.inl k`. -/
def mutateMultigraphEdgesWithTwoCycles {K : Type*} [DecidableEq K]
    (E : Matrix (K ⊕ K) (K ⊕ K) ℕ) (k : K) : Matrix (K ⊕ K) (K ⊕ K) ℕ :=
  let E₃ : Matrix (K ⊕ K) (K ⊕ K) ℕ :=
    Matrix.of fun u v ↦ if u = v then 0 else addTwoPaths E (Sum.inl k) u v
  reverseIncidentArrows
    (Matrix.of fun u v ↦ if u.isLeft ∧ v.isLeft then E₃ u v else E₃ u v - min (E₃ u v) (E₃ v u))
    (Sum.inl k)

theorem mutateMultigraphEdgesWithTwoCycles_def {K : Type*} [DecidableEq K]
    (E : Matrix (K ⊕ K) (K ⊕ K) ℕ) (k : K) :
    mutateMultigraphEdgesWithTwoCycles E k =
      reverseIncidentArrows
        (Matrix.of fun u v ↦
          let E₃ : Matrix (K ⊕ K) (K ⊕ K) ℕ :=
            Matrix.of fun a b ↦ if a = b then 0 else addTwoPaths E (Sum.inl k) a b
          if u.isLeft ∧ v.isLeft then E₃ u v else E₃ u v - min (E₃ u v) (E₃ v u))
        (Sum.inl k) := by rfl

@[simp, grind =] theorem mutateMultigraphEdgesWithTwoCycles_self {K : Type*} [DecidableEq K]
    (E : Matrix (K ⊕ K) (K ⊕ K) ℕ) (k : K) (v : K ⊕ K) :
    mutateMultigraphEdgesWithTwoCycles E k v v = 0 := by
  simp [mutateMultigraphEdgesWithTwoCycles_def]

/-- `mutateMultigraphEdgesWithTwoCycles` leaves no 2-cycles involving frozen vertices. -/
theorem mutateMultigraphEdgesWithTwoCycles_no_frozen_two_cycle {K : Type*} [DecidableEq K]
    (E : Matrix (K ⊕ K) (K ⊕ K) ℕ) (k : K) {u v : K ⊕ K} (huv : ¬ (u.isLeft ∧ v.isLeft)) :
    mutateMultigraphEdgesWithTwoCycles E k u v = 0 ∨
      mutateMultigraphEdgesWithTwoCycles E k v u = 0 := by
  have hvu : ¬ (v.isLeft ∧ u.isLeft) := fun h ↦ huv ⟨h.2, h.1⟩
  simp only [mutateMultigraphEdgesWithTwoCycles_def, reverseIncidentArrows_apply]
  by_cases hrc : u = Sum.inl k ∨ v = Sum.inl k
  · simp only [hrc, hrc.symm, ↓reduceIte, of_apply, huv, hvu]; exact sub_min_eq_zero_or
  · have hcr : ¬ (v = Sum.inl k ∨ u = Sum.inl k) := fun h ↦ hrc h.symm
    simp only [hrc, hcr, ↓reduceIte, of_apply, huv, hvu]; exact sub_min_eq_zero_or

/-- Label and multigraph mutation with 2-cycles on `K ⊕ K` at mutable vertex `k : K`. -/
def mutateMultigraphWithTwoCycles {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    (s : MultigraphSeed (K ⊕ K) F) (k : K) : MultigraphSeed (K ⊕ K) F :=
  ⟨mutateMultigraphLabels s.x s.E (Sum.inl k), mutateMultigraphEdgesWithTwoCycles s.E k⟩

theorem mutateMultigraphWithTwoCycles_def {K F : Type*} [Fintype K] [DecidableEq K] [Field F]
    (s : MultigraphSeed (K ⊕ K) F) (k : K) :
    mutateMultigraphWithTwoCycles s k =
      ⟨mutateMultigraphLabels s.x s.E (Sum.inl k),
        mutateMultigraphEdgesWithTwoCycles s.E k⟩ := by rfl

@[simp, grind =] theorem mutateMultigraphWithTwoCycles_x {K F : Type*} [Fintype K] [DecidableEq K]
    [Field F] (s : MultigraphSeed (K ⊕ K) F) (k : K) :
    (mutateMultigraphWithTwoCycles s k).x = mutateMultigraphLabels s.x s.E (Sum.inl k) := by rfl

@[simp, grind =] theorem mutateMultigraphWithTwoCycles_E {K F : Type*} [Fintype K] [DecidableEq K]
    [Field F] (s : MultigraphSeed (K ⊕ K) F) (k : K) :
    (mutateMultigraphWithTwoCycles s k).E = mutateMultigraphEdgesWithTwoCycles s.E k := by rfl

@[simp, grind =] theorem mutateMultigraphWithTwoCycles_x_inr {K F : Type*} [Fintype K]
    [DecidableEq K] [Field F] (s : MultigraphSeed (K ⊕ K) F) (k i : K) :
    (mutateMultigraphWithTwoCycles s k).x (Sum.inr i) = s.x (Sum.inr i) := by simp

/-- When `E` has no frozen 2-cycles and no mutable 2-cycles, `mutateMultigraphEdgesWithTwoCycles`
induces `matrixMutation` on `signedAdjacency E`. -/
theorem signedAdjacency_mutateMultigraphEdgesWithTwoCycles {K : Type*} [DecidableEq K]
    {E : Matrix (K ⊕ K) (K ⊕ K) ℕ}
    (hfrozen : ∀ u v : K ⊕ K, ¬ (u.isLeft ∧ v.isLeft) → E u v = 0 ∨ E v u = 0)
    (hmut : ∀ i j : K, E (Sum.inl i) (Sum.inl j) = 0 ∨ E (Sum.inl j) (Sum.inl i) = 0) (k : K) :
    signedAdjacency (mutateMultigraphEdgesWithTwoCycles E k) =
      matrixMutation (Function.Embedding.refl (K ⊕ K)) (signedAdjacency E) (Sum.inl k) := by
  have hall : ∀ u v : K ⊕ K, E u v = 0 ∨ E v u = 0 := by
    rintro (i | i) (j | j)
    · exact hmut i j
    · exact hfrozen _ _ (by simp)
    · exact hfrozen _ _ (by simp)
    · exact hfrozen _ _ (by simp)
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [(isSkewSymmetric_signedAdjacency E).matrixMutation (Sum.inl k) |>.apply_self u]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [mutateMultigraphEdgesWithTwoCycles_def, signedAdjacency_apply,
      reverseIncidentArrows_apply, matrixMutation_apply, Function.Embedding.refl_apply]
    have h4 : ∀ a b : K ⊕ K,
        (((if a.isLeft ∧ b.isLeft then addTwoPaths E (Sum.inl k) a b
            else addTwoPaths E (Sum.inl k) a b -
              min (addTwoPaths E (Sum.inl k) a b) (addTwoPaths E (Sum.inl k) b a)) : ℕ) : ℤ) -
        (((if b.isLeft ∧ a.isLeft then addTwoPaths E (Sum.inl k) b a
            else addTwoPaths E (Sum.inl k) b a -
              min (addTwoPaths E (Sum.inl k) b a) (addTwoPaths E (Sum.inl k) a b)) : ℕ) : ℤ) =
        (addTwoPaths E (Sum.inl k) a b : ℤ) - (addTwoPaths E (Sum.inl k) b a : ℤ) := by
      intro a b
      by_cases hab : a.isLeft ∧ b.isLeft
      · have hba : b.isLeft ∧ a.isLeft := ⟨hab.2, hab.1⟩
        rw [ite_eq_left hab, ite_eq_left hba]
      · have hba : ¬ (b.isLeft ∧ a.isLeft) := fun h ↦ hab ⟨h.2, h.1⟩
        rw [ite_eq_right hab, ite_eq_right hba]; exact sub_min_cast_sub
    by_cases hrc : u = Sum.inl k ∨ v = Sum.inl k
    · simp only [hrc, hrc.symm, ↓reduceIte, of_apply, hvu, huv]
      rw [h4 v u]; simp only [addTwoPaths_apply, hrc.symm, hrc, ↓reduceIte]; ring
    · have hcr : ¬ (v = Sum.inl k ∨ u = Sum.inl k) := fun h ↦ hrc h.symm
      simp only [hrc, hcr, ↓reduceIte, of_apply, huv, hvu]
      rw [h4 u v]; simp only [addTwoPaths_apply, hrc, hcr, ↓reduceIte]
      have huk := posPart_sub_natCast_of_or_zero (hall u (Sum.inl k))
      have hkv := posPart_sub_natCast_of_or_zero (hall (Sum.inl k) v)
      rw [huk.2.2.1, huk.2.2.2, hkv.2.2.1, hkv.2.2.2]; push_cast; ring

/-- When `s.E` has no frozen 2-cycles and no mutable 2-cycles, `mutateMultigraphWithTwoCycles`
reduces on `toClusterSeed` identically to `ClusterSeed.mutate`. -/
theorem toClusterSeed_mutateMultigraphWithTwoCycles {K F : Type*} [Fintype K] [DecidableEq K]
    [Field F] {s : MultigraphSeed (K ⊕ K) F}
    (hfrozen : ∀ u v : K ⊕ K, ¬ (u.isLeft ∧ v.isLeft) → s.E u v = 0 ∨ s.E v u = 0)
    (hmut : ∀ i j : K, s.E (Sum.inl i) (Sum.inl j) = 0 ∨ s.E (Sum.inl j) (Sum.inl i) = 0)
    (k : K) :
    (mutateMultigraphWithTwoCycles s k).toClusterSeed =
      s.toClusterSeed.mutate (Sum.inl k) := by
  have hk : ∀ j : K ⊕ K, s.E j (Sum.inl k) = 0 ∨ s.E (Sum.inl k) j = 0 := by
    rintro (j | j)
    · exact hmut j k
    · exact hfrozen _ _ (by simp)
  ext1
  · exact mutateMultigraphLabels_eq_clusterTupleMutation s.x hk
  · exact signedAdjacency_mutateMultigraphEdgesWithTwoCycles hfrozen hmut k

end MultigraphWithTwoCycles

end Papers.arxiv_1810_03699

end
