module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, "Koopman-Based
   Approach to Non-intrusive Projection-Based Reduced-Order Modeling with Black-Box
   High-Fidelity Models. Part II: Application", arXiv:1811.05765 (v2),
   https://arxiv.org/abs/1811.05765v2, DOI: https://doi.org/10.2514/1.J058744. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Koopman-Based Non-Intrusive Projection-Based Reduced-Order Modeling

This module formalizes the Koopman observable lifting, algebraic closure constraints, proper
orthogonal decomposition (POD) basis extraction via thin singular value decomposition,
block-diagonal trial basis synthesis, Petrov–Galerkin normal-equation projection, and constrained
nonlinear reduced-order optimization under standard Lean axioms.

## Main declarations

* **Koopman observable lifting**: `stackObservables`, `blockVecEquiv`, `liftObservables`,
  `liftedAffineResidual`, `koopmanLifted_eq_zero_iff`, `mulVec_add_eq_zero_iff_mulVec_eq_neg`,
  `fom_eq_zero_iff_transformed`, `fom_eq_zero_iff_lifted_affine`.
* **Algebraic closure constraints**: `primaryObservables`, `closureResidual`,
  `closureResidual_eq_zero_iff`, `reconstructFromPrimary`,
  `closureResidual_eq_zero_iff_eq_reconstructFromPrimary`,
  `eq_of_closureResidual_eq_zero_of_primary_eq`, `paddedClosureResidual`, `liftedClosureMap`,
  `fom_eq_zero_iff_closedLifted`, `closedLifted_iff_fom_eq_zero`.
* **Thin-SVD POD basis extraction and energy retention**: `extractPodBasis`, `canonicalPodBasis`,
  `isOrthonormalCols_extractPodBasis`, `transpose_extractPodBasis_mul_self`, `rank_extractPodBasis`,
  `reducedObservable`, `projectObservable`, `singularValueFraction`,
  `singularValueFraction_eq_podEnergyRatio`, `singularValueFraction_mono`,
  `singularValueFraction_mem_Icc`, `singularValueFraction_of_ge`,
  `singularValueFraction_le_podEnergyRatio_sq`.
* **Block-diagonal trial basis**: `sigmaGridEquiv`, `sigmaModeEquiv`, `modeVecEquiv`,
  `podBlockBasisSigma`, `podBlockBasis`, `blockVecEquiv_symm_podBlockBasis_mulVec`,
  `modeVecEquiv_symm_transpose_podBlockBasis_mulVec`, `transpose_podBlockBasis_mul_self`,
  `isOrthonormalCols_podBlockBasis`, `rank_podBlockBasis`.
* **Petrov–Galerkin projection, normal equations, and constrained ROM**:
  `petrovGalerkinTestBasis`, `normalMatrix`, `reducedNormalMatrix`, `reducedRhs`,
  `reducedNormalMatrix_eq_transpose_mul_self`, `isSymm_reducedNormalMatrix`,
  `posSemidef_reducedNormalMatrix`, `liftedLeastSquares`, `dotProductCLM`,
  `hasFDerivAt_liftedLeastSquares`, `petrovGalerkin_iff_galerkin_normal_iff_rom`,
  `petrovGalerkin_rom_tfae`, `romObjective`, `projectedConstraint`, `romObjective_eq_zero_iff`,
  `hasFDerivAt_romObjective`, `unique_unconstrained_minimizer_romObjective`,
  `exists_constrained_minimizer_romObjective`,
  `exists_constrained_minimizer_reducedNormalMatrix`.
* **Concrete intended-domain benchmark witness (`O = 2, S = 1, nGrid = 2`)**:
  `benchmarkObs`, `benchmarkMatrixA`, `benchmarkRhs`, `benchmarkFom`, `benchmarkSVD₀`,
  `benchmarkSVD₁`, `benchmarkBlockBasis`, `benchmark_joint_verification`.

## Source correspondence

This module corresponds to `main.tex`, Section II
(, lines 101–141), Subsection II.A (, lines 142–202), and
line 415:
* `\eqref{e:nl_static_FOM}`, `\eqref{e:lifted}`, `\eqref{e:Obs_Form}`, `\eqref{e:transformed_FOM}`:
  `stackObservables`, `liftObservables`, `liftedAffineResidual`,
  `mulVec_add_eq_zero_iff_mulVec_eq_neg`, `fom_eq_zero_iff_transformed`.
* `\eqref{e:nl_cons_generalform}` (lines 145–159): `closureResidual`,
  `closureResidual_eq_zero_iff`, `eq_of_closureResidual_eq_zero_of_primary_eq`,
  `closedLifted_iff_fom_eq_zero`.
* `\eqref{e:thin-svd}` and line 415: `extractPodBasis`, `canonicalPodBasis`, `reducedObservable`,
  `singularValueFraction`, `singularValueFraction_le_podEnergyRatio_sq`.
* `\eqref{e:POD_basis}`: `podBlockBasisSigma`, `podBlockBasis`, `isOrthonormalCols_podBlockBasis`,
  `rank_podBlockBasis`.
* `\eqref{e:ROM}`: `petrovGalerkinTestBasis`, `normalMatrix`, `reducedNormalMatrix`, `reducedRhs`,
  `petrovGalerkin_iff_galerkin_normal_iff_rom`, `petrovGalerkin_rom_tfae`.
* `\eqref{e:conmin}`: `romObjective`, `projectedConstraint`, `hasFDerivAt_romObjective`,
  `unique_unconstrained_minimizer_romObjective`,
  `exists_constrained_minimizer_reducedNormalMatrix`.

## Formalization Notes

None in Section II.A.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators Matrix
open PaperLib

namespace Papers.arxiv_1811_05765

/-! ### 1. Koopman Observable Lifting and Linearized Full-Order Equations -/

section KoopmanLifting

/-- Stacked observable array `(i, x) ↦ g i u x` evaluating `O` observables on `nGrid` nodes. -/
def stackObservables {O nGrid : ℕ} (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (u : Fin nGrid → ℝ) : Fin O × Fin nGrid → ℝ :=
  fun p ↦ g p.1 u p.2

theorem stackObservables_def {O nGrid : ℕ} (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (u : Fin nGrid → ℝ) : stackObservables g u = fun p ↦ g p.1 u p.2 := rfl

@[simp, grind =] theorem stackObservables_apply {O nGrid : ℕ}
    (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)) (u : Fin nGrid → ℝ)
    (i : Fin O) (x : Fin nGrid) : stackObservables g u (i, x) = g i u x := rfl

/-- Linear equivalence flattening block observable vectors `Fin O → Fin nGrid → ℝ` into
`Fin (O * nGrid) → ℝ` via `finProdFinEquiv`. -/
def blockVecEquiv (O nGrid : ℕ) : (Fin O → Fin nGrid → ℝ) ≃ₗ[ℝ] (Fin (O * nGrid) → ℝ) where
  toFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z i x := z (finProdFinEquiv (i, x))
  left_inv y := by
    ext i x; exact congrArg (fun p : Fin O × Fin nGrid ↦ y p.1 p.2)
      (finProdFinEquiv.symm_apply_apply (i, x))
  right_inv z := by ext k; exact congrArg z (finProdFinEquiv.apply_symm_apply k)

@[simp, grind =] theorem blockVecEquiv_apply (O nGrid : ℕ) (y : Fin O → Fin nGrid → ℝ)
    (k : Fin (O * nGrid)) :
    blockVecEquiv O nGrid y k = y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[grind =] theorem blockVecEquiv_finProdFinEquiv (O nGrid : ℕ) (y : Fin O → Fin nGrid → ℝ)
    (i : Fin O) (x : Fin nGrid) : blockVecEquiv O nGrid y (finProdFinEquiv (i, x)) = y i x :=
  congrArg (fun p : Fin O × Fin nGrid ↦ y p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, x))

@[simp, grind =] theorem blockVecEquiv_symm_apply (O nGrid : ℕ) (z : Fin (O * nGrid) → ℝ)
    (i : Fin O) (x : Fin nGrid) :
    (blockVecEquiv O nGrid).symm z i x = z (finProdFinEquiv (i, x)) := rfl

/-- Flattened Koopman observable vector `[g_1(u)ᵀ, …, g_O(u)ᵀ]ᵀ` in `Fin (O * nGrid) → ℝ`. -/
def liftObservables {O nGrid : ℕ} (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (u : Fin nGrid → ℝ) : Fin (O * nGrid) → ℝ :=
  stackObservables g u ∘ finProdFinEquiv.symm

theorem liftObservables_def {O nGrid : ℕ} (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (u : Fin nGrid → ℝ) : liftObservables g u = stackObservables g u ∘ finProdFinEquiv.symm := rfl

@[simp, grind =] theorem liftObservables_apply {O nGrid : ℕ}
    (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)) (u : Fin nGrid → ℝ) (k : Fin (O * nGrid)) :
    liftObservables g u k = g (finProdFinEquiv.symm k).1 u (finProdFinEquiv.symm k).2 := rfl

@[grind =] theorem liftObservables_finProdFinEquiv {O nGrid : ℕ}
    (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)) (u : Fin nGrid → ℝ)
    (i : Fin O) (x : Fin nGrid) : liftObservables g u (finProdFinEquiv (i, x)) = g i u x :=
  congrArg (stackObservables g u) (finProdFinEquiv.symm_apply_apply (i, x))

theorem liftObservables_comp_finProdFinEquiv {O nGrid : ℕ}
    (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)) (u : Fin nGrid → ℝ) :
    liftObservables g u ∘ finProdFinEquiv = stackObservables g u := by
  ext ⟨i, x⟩; exact liftObservables_finProdFinEquiv g u i x

theorem liftObservables_eq_blockVecEquiv {O nGrid : ℕ}
    (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)) (u : Fin nGrid → ℝ) :
    liftObservables g u = blockVecEquiv O nGrid (fun i ↦ g i u) := rfl

@[simp, grind =] theorem blockVecEquiv_symm_liftObservables {O nGrid : ℕ}
    (g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)) (u : Fin nGrid → ℝ) :
    (blockVecEquiv O nGrid).symm (liftObservables g u) = fun i ↦ g i u :=
  (blockVecEquiv O nGrid).symm_apply_apply (fun i ↦ g i u)

/-- Affine discretized lifted operator `y ↦ A *ᵥ y + b_a`. -/
def liftedAffineResidual {nEq O nGrid : ℕ} (A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ)
    (b_a : Fin nEq → ℝ) (y : Fin (O * nGrid) → ℝ) : Fin nEq → ℝ := A *ᵥ y + b_a

theorem liftedAffineResidual_def {nEq O nGrid : ℕ} (A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ)
    (b_a : Fin nEq → ℝ) (y : Fin (O * nGrid) → ℝ) :
    liftedAffineResidual A b_a y = A *ᵥ y + b_a := rfl

@[simp, grind =] theorem liftedAffineResidual_apply {nEq O nGrid : ℕ}
    (A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ) (b_a : Fin nEq → ℝ)
    (y : Fin (O * nGrid) → ℝ) (j : Fin nEq) :
    liftedAffineResidual A b_a y j = (A *ᵥ y) j + b_a j := rfl

/-- Exact Koopman operator lifting: if `N u = L (liftObservables g u)`, then `N u = 0` iff
`L (liftObservables g u) = 0`. -/
theorem koopmanLifted_eq_zero_iff {nEq O nGrid : ℕ} {N : (Fin nGrid → ℝ) → (Fin nEq → ℝ)}
    {g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {L : (Fin (O * nGrid) → ℝ) → (Fin nEq → ℝ)} {u : Fin nGrid → ℝ}
    (hL : N u = L (liftObservables g u)) : N u = 0 ↔ L (liftObservables g u) = 0 := by rw [hL]

/-- Equivalence `A *ᵥ y + b_a = 0 ↔ A *ᵥ y = -b_a`. -/
theorem mulVec_add_eq_zero_iff_mulVec_eq_neg {nEq m : ℕ} (A : Matrix (Fin nEq) (Fin m) ℝ)
    (b_a : Fin nEq → ℝ) (y : Fin m → ℝ) : A *ᵥ y + b_a = 0 ↔ A *ᵥ y = -b_a :=
  add_eq_zero_iff_eq_neg

theorem liftedAffineResidual_eq_zero_iff {nEq O nGrid : ℕ}
    (A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ) (b_a : Fin nEq → ℝ) (y : Fin (O * nGrid) → ℝ) :
    liftedAffineResidual A b_a y = 0 ↔ A *ᵥ y = -b_a := add_eq_zero_iff_eq_neg

theorem liftedAffineResidual_eq_zero_iff_transformed {nEq O nGrid : ℕ}
    (A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ) {b_a f : Fin nEq → ℝ}
    (hf : f = -b_a) (y : Fin (O * nGrid) → ℝ) :
    liftedAffineResidual A b_a y = 0 ↔ A *ᵥ y = f := by
  rw [liftedAffineResidual_eq_zero_iff, hf]

/-- Solution transfer `N u = 0 ↔ A *ᵥ liftObservables g u = f` under `N u = A *ᵥ y(u) - f`. -/
theorem fom_eq_zero_iff_transformed {nEq O nGrid : ℕ} {N : (Fin nGrid → ℝ) → (Fin nEq → ℝ)}
    {g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ} {f : Fin nEq → ℝ} {u : Fin nGrid → ℝ}
    (hN : N u = A *ᵥ liftObservables g u - f) :
    N u = 0 ↔ A *ᵥ liftObservables g u = f := by rw [hN, sub_eq_zero]

/-- Solution transfer in boundary-vector form `N u = A *ᵥ liftObservables g u + b_a`. -/
theorem fom_eq_zero_iff_lifted_affine {nEq O nGrid : ℕ} {N : (Fin nGrid → ℝ) → (Fin nEq → ℝ)}
    {g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ} {b_a : Fin nEq → ℝ} {u : Fin nGrid → ℝ}
    (hN : N u = A *ᵥ liftObservables g u + b_a) :
    N u = 0 ↔ A *ᵥ liftObservables g u = -b_a := by rw [hN, add_eq_zero_iff_eq_neg]

end KoopmanLifting

/-! ### 2. Algebraic Closure Constraints and State Recovery -/

section AlgebraicClosure

/-- Extracts the leading `S` primary observable blocks from `y : Fin O → Fin nGrid → ℝ`. -/
def primaryObservables {S O nGrid : ℕ} (hSO : S ≤ O) (y : Fin O → Fin nGrid → ℝ) :
    Fin S → Fin nGrid → ℝ := fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩

theorem primaryObservables_def {S O nGrid : ℕ} (hSO : S ≤ O) (y : Fin O → Fin nGrid → ℝ) :
    primaryObservables hSO y = fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩ := rfl

@[simp, grind =] theorem primaryObservables_apply {S O nGrid : ℕ} (hSO : S ≤ O)
    (y : Fin O → Fin nGrid → ℝ) (j : Fin S) :
    primaryObservables hSO y j = y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩ := rfl

/-- Algebraic closure residual `h_i(y) = y_{S+i} - fCons_i(y_1, …, y_S)` for `i : Fin (O - S)`. -/
def closureResidual {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) : Fin (O - S) → Fin nGrid → ℝ :=
  fun i ↦ y ⟨S + i.1, by omega⟩ - fCons i (fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩)

theorem closureResidual_def {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) :
    closureResidual hSO fCons y =
      fun i ↦ y ⟨S + i.1, by omega⟩ - fCons i (fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩) := rfl

@[simp, grind =] theorem closureResidual_apply {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) (i : Fin (O - S)) :
    closureResidual hSO fCons y i =
      y ⟨S + i.1, by omega⟩ - fCons i (fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩) := rfl

/-- `closureResidual` vanishes iff every excess observable `y_{S+i}` equals `fCons_i(y_1, …, y_S)`.
-/
theorem closureResidual_eq_zero_iff {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) :
    closureResidual hSO fCons y = 0 ↔
      ∀ i : Fin (O - S),
        y ⟨S + i.1, by omega⟩ = fCons i (fun j ↦ y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩) := by
  simp only [funext_iff, Pi.zero_apply, closureResidual_apply, sub_eq_zero]

/-- Reconstructs all `O` observable blocks from the `S` primary blocks via `fCons`. -/
def reconstructFromPrimary {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yPrim : Fin S → Fin nGrid → ℝ) : Fin O → Fin nGrid → ℝ :=
  fun l ↦ if hl : l.1 < S then yPrim ⟨l.1, hl⟩ else fCons ⟨l.1 - S, by omega⟩ yPrim

theorem reconstructFromPrimary_def {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yPrim : Fin S → Fin nGrid → ℝ) :
    reconstructFromPrimary hSO fCons yPrim =
      fun l ↦ if hl : l.1 < S then yPrim ⟨l.1, hl⟩ else fCons ⟨l.1 - S, by omega⟩ yPrim := rfl

@[simp, grind =] theorem reconstructFromPrimary_castLE {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yPrim : Fin S → Fin nGrid → ℝ) (j : Fin S) :
    reconstructFromPrimary hSO fCons yPrim ⟨j.1, lt_of_lt_of_le j.2 hSO⟩ = yPrim j := by
  simp [reconstructFromPrimary, j.2]

@[simp, grind =] theorem reconstructFromPrimary_excess {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yPrim : Fin S → Fin nGrid → ℝ) (i : Fin (O - S)) :
    reconstructFromPrimary hSO fCons yPrim ⟨S + i.1, by omega⟩ = fCons i yPrim := by
  have hnot : ¬ S + i.1 < S := by omega
  simp [reconstructFromPrimary, hnot]

@[simp, grind =] theorem closureResidual_reconstructFromPrimary {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yPrim : Fin S → Fin nGrid → ℝ) :
    closureResidual hSO fCons (reconstructFromPrimary hSO fCons yPrim) = 0 := by
  rw [closureResidual_eq_zero_iff]; intro i; simp

/-- `closureResidual hSO fCons y = 0` iff `y` equals `reconstructFromPrimary` of its primary blocks.
-/
theorem closureResidual_eq_zero_iff_eq_reconstructFromPrimary {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) :
    closureResidual hSO fCons y = 0 ↔
      y = reconstructFromPrimary hSO fCons (primaryObservables hSO y) := by
  constructor
  · intro h; rw [closureResidual_eq_zero_iff] at h; ext ⟨l, hl⟩ x
    dsimp only [reconstructFromPrimary, primaryObservables_def]
    split_ifs with hlt
    · rfl
    · have hex := h ⟨l - S, by omega⟩
      have hidx : (⟨S + (l - S), by omega⟩ : Fin O) = ⟨l, hl⟩ := by ext; dsimp; omega
      rw [hidx] at hex; exact congrFun hex x
  · intro hy; rw [hy, closureResidual_reconstructFromPrimary]

/-- Primary observables uniquely determine all `O` observables on the closure locus. -/
theorem eq_of_closureResidual_eq_zero_of_primary_eq {S O nGrid : ℕ} {hSO : S ≤ O}
    {fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {y₁ y₂ : Fin O → Fin nGrid → ℝ} (h₁ : closureResidual hSO fCons y₁ = 0)
    (h₂ : closureResidual hSO fCons y₂ = 0)
    (hPrim : primaryObservables hSO y₁ = primaryObservables hSO y₂) : y₁ = y₂ := by
  rw [(closureResidual_eq_zero_iff_eq_reconstructFromPrimary hSO fCons y₁).mp h₁,
    (closureResidual_eq_zero_iff_eq_reconstructFromPrimary hSO fCons y₂).mp h₂, hPrim]

/-- Zero-padded `O`-block closure residual placing `0` on primary blocks and `closureResidual` on
excess blocks. -/
def paddedClosureResidual {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) : Fin O → Fin nGrid → ℝ :=
  fun l ↦ if hl : l.1 < S then 0 else closureResidual hSO fCons y ⟨l.1 - S, by omega⟩

theorem paddedClosureResidual_def {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) :
    paddedClosureResidual hSO fCons y =
      fun l ↦ if hl : l.1 < S then 0 else closureResidual hSO fCons y ⟨l.1 - S, by omega⟩ := rfl

@[simp, grind =] theorem paddedClosureResidual_castLE {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) (j : Fin S) :
    paddedClosureResidual hSO fCons y ⟨j.1, lt_of_lt_of_le j.2 hSO⟩ = 0 := by
  simp [paddedClosureResidual, j.2]

@[simp, grind =] theorem paddedClosureResidual_excess {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) (i : Fin (O - S)) :
    paddedClosureResidual hSO fCons y ⟨S + i.1, by omega⟩ = closureResidual hSO fCons y i := by
  have hnot : ¬ S + i.1 < S := by omega
  simp [paddedClosureResidual, hnot]

@[simp, grind =] theorem paddedClosureResidual_eq_zero_iff {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (y : Fin O → Fin nGrid → ℝ) :
    paddedClosureResidual hSO fCons y = 0 ↔ closureResidual hSO fCons y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    ext l x; dsimp only [paddedClosureResidual]; rw [h]; split_ifs <;> rfl⟩
  ext i x; simpa [paddedClosureResidual_excess] using congrFun (congrFun h ⟨S + i.1, by omega⟩) x

/-- Flattened full-space closure constraint map `(Fin (O * nGrid) → ℝ) → (Fin (O * nGrid) → ℝ)`. -/
def liftedClosureMap {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yFlat : Fin (O * nGrid) → ℝ) : Fin (O * nGrid) → ℝ :=
  blockVecEquiv O nGrid (paddedClosureResidual hSO fCons ((blockVecEquiv O nGrid).symm yFlat))

theorem liftedClosureMap_def {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yFlat : Fin (O * nGrid) → ℝ) :
    liftedClosureMap hSO fCons yFlat =
      blockVecEquiv O nGrid
        (paddedClosureResidual hSO fCons ((blockVecEquiv O nGrid).symm yFlat)) := rfl

@[simp, grind =] theorem liftedClosureMap_eq_zero_iff {S O nGrid : ℕ} (hSO : S ≤ O)
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yFlat : Fin (O * nGrid) → ℝ) :
    liftedClosureMap hSO fCons yFlat = 0 ↔
      closureResidual hSO fCons ((blockVecEquiv O nGrid).symm yFlat) = 0 := by
  rw [liftedClosureMap, LinearEquiv.map_eq_zero_iff, paddedClosureResidual_eq_zero_iff]

/-- Forward closed-lifting equivalence for a state `u` when `g` obeys `closureResidual`. -/
theorem fom_eq_zero_iff_closedLifted {nEq S O nGrid : ℕ} (hSO : S ≤ O)
    {N : (Fin nGrid → ℝ) → (Fin nEq → ℝ)}
    {g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ} {f : Fin nEq → ℝ} {u : Fin nGrid → ℝ}
    (hg : closureResidual hSO fCons (fun l ↦ g l u) = 0)
    (hN : N u = A *ᵥ liftObservables g u - f) :
    N u = 0 ↔
      A *ᵥ liftObservables g u = f ∧
        closureResidual hSO fCons ((blockVecEquiv O nGrid).symm (liftObservables g u)) = 0 := by
  rw [fom_eq_zero_iff_transformed hN, blockVecEquiv_symm_liftObservables]
  exact ⟨fun hA ↦ ⟨hA, hg⟩, fun h ↦ h.1⟩

/-- Exact equivalence between the closed lifted equations and `N u = 0` when `g` satisfies
`closureResidual` and primary observables invertibly recover `u` via `ePrim`. -/
theorem closedLifted_iff_fom_eq_zero {nEq S O nGrid : ℕ} (hSO : S ≤ O)
    {N : (Fin nGrid → ℝ) → (Fin nEq → ℝ)}
    {g : Fin O → (Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ)}
    {A : Matrix (Fin nEq) (Fin (O * nGrid)) ℝ} {f : Fin nEq → ℝ}
    (ePrim : (Fin nGrid → ℝ) ≃ (Fin S → Fin nGrid → ℝ))
    (hePrim : ∀ u, primaryObservables hSO (fun l ↦ g l u) = ePrim u)
    (hg : ∀ u, closureResidual hSO fCons (fun l ↦ g l u) = 0)
    (hN : ∀ u, N u = A *ᵥ liftObservables g u - f) (yFlat : Fin (O * nGrid) → ℝ) :
    (A *ᵥ yFlat = f ∧ closureResidual hSO fCons ((blockVecEquiv O nGrid).symm yFlat) = 0) ↔
      ∃ u : Fin nGrid → ℝ, yFlat = liftObservables g u ∧ N u = 0 := by
  constructor
  · rintro ⟨hAy, hCons⟩
    let y := (blockVecEquiv O nGrid).symm yFlat
    let u := ePrim.symm (primaryObservables hSO y)
    have hPrimEq : primaryObservables hSO y = primaryObservables hSO (fun l ↦ g l u) := by
      rw [hePrim u, ePrim.apply_symm_apply]
    have hyEq : y = fun l ↦ g l u :=
      eq_of_closureResidual_eq_zero_of_primary_eq hCons (hg u) hPrimEq
    have hyFlat : yFlat = liftObservables g u := by
      rw [liftObservables_eq_blockVecEquiv, ← hyEq]
      exact ((blockVecEquiv O nGrid).apply_symm_apply yFlat).symm
    exact ⟨u, hyFlat, (fom_eq_zero_iff_transformed (hN u)).mpr (hyFlat ▸ hAy)⟩
  · rintro ⟨u, rfl, hu⟩
    exact (fom_eq_zero_iff_closedLifted hSO (hg u) (hN u)).mp hu

end AlgebraicClosure

/-! ### 3. Thin-SVD POD Basis Extraction and Singular-Value Energy Retention -/

section PodBasisExtraction

/-- Truncated POD basis `Φ_i ∈ ℝ^{nGrid × k}` obtained as the first `k` columns of `D.U`. -/
def extractPodBasis {nGrid M r k : ℕ} (D : Matrix.CompactSVD nGrid M r) (hk : k ≤ r) :
    Matrix (Fin nGrid) (Fin k) ℝ :=
  D.U.submatrix id (Fin.castLE hk)

theorem extractPodBasis_def {nGrid M r k : ℕ} (D : Matrix.CompactSVD nGrid M r) (hk : k ≤ r) :
    extractPodBasis D hk = D.U.submatrix id (Fin.castLE hk) := rfl

@[simp, grind =]
theorem extractPodBasis_apply {nGrid M r k : ℕ} (D : Matrix.CompactSVD nGrid M r) (hk : k ≤ r)
    (x : Fin nGrid) (j : Fin k) : extractPodBasis D hk x j = D.U x (Fin.castLE hk j) := rfl

/-- Canonical truncated POD basis extracted from `Matrix.canonicalThinSVD Y`. -/
noncomputable def canonicalPodBasis {nGrid M k : ℕ} (Y : Matrix (Fin nGrid) (Fin M) ℝ)
    (hk : k ≤ min nGrid M) : Matrix (Fin nGrid) (Fin k) ℝ :=
  extractPodBasis (Matrix.canonicalThinSVD Y) hk

theorem canonicalPodBasis_def {nGrid M k : ℕ} (Y : Matrix (Fin nGrid) (Fin M) ℝ)
    (hk : k ≤ min nGrid M) :
    canonicalPodBasis Y hk = extractPodBasis (Matrix.canonicalThinSVD Y) hk := rfl

@[simp, grind =]
theorem canonicalPodBasis_apply {nGrid M k : ℕ} (Y : Matrix (Fin nGrid) (Fin M) ℝ)
    (hk : k ≤ min nGrid M) (x : Fin nGrid) (j : Fin k) :
    canonicalPodBasis Y hk x j = (Matrix.canonicalThinSVD Y).U x (Fin.castLE hk j) := rfl

/-- Extracting the first `k` columns of `D.U` preserves orthonormal columns. -/
theorem isOrthonormalCols_extractPodBasis_of_left {nGrid M r k : ℕ}
    {D : Matrix.CompactSVD nGrid M r} (hU : D.U.IsOrthonormalCols) (hk : k ≤ r) :
    (extractPodBasis D hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [extractPodBasis_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hk).eq_iff] using hab

/-- Orthonormality `(extractPodBasis D hk).IsOrthonormalCols` for any compact SVD `D` of `Y`. -/
theorem isOrthonormalCols_extractPodBasis {nGrid M r k : ℕ} {D : Matrix.CompactSVD nGrid M r}
    {Y : Matrix (Fin nGrid) (Fin M) ℝ} (hD : D.IsCompactSVD Y) (hk : k ≤ r) :
    (extractPodBasis D hk).IsOrthonormalCols :=
  isOrthonormalCols_extractPodBasis_of_left hD.1 hk

/-- Gram identity `(extractPodBasis D hk)ᵀ * extractPodBasis D hk = 1`. -/
theorem transpose_extractPodBasis_mul_self {nGrid M r k : ℕ} {D : Matrix.CompactSVD nGrid M r}
    {Y : Matrix (Fin nGrid) (Fin M) ℝ} (hD : D.IsCompactSVD Y) (hk : k ≤ r) :
    (extractPodBasis D hk)ᵀ * extractPodBasis D hk = 1 :=
  Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_extractPodBasis hD hk)

/-- Full column rank `(extractPodBasis D hk).rank = k` for any compact SVD `D` of `Y`. -/
theorem rank_extractPodBasis {nGrid M r k : ℕ} {D : Matrix.CompactSVD nGrid M r}
    {Y : Matrix (Fin nGrid) (Fin M) ℝ} (hD : D.IsCompactSVD Y) (hk : k ≤ r) :
    (extractPodBasis D hk).rank = k :=
  (isOrthonormalCols_extractPodBasis hD hk).rank_eq

theorem isOrthonormalCols_canonicalPodBasis {nGrid M k : ℕ} (Y : Matrix (Fin nGrid) (Fin M) ℝ)
    (hk : k ≤ min nGrid M) : (canonicalPodBasis Y hk).IsOrthonormalCols :=
  isOrthonormalCols_extractPodBasis (Matrix.isOrderedThinSVD_canonicalThinSVD Y).1 hk

@[simp, grind =]
theorem transpose_canonicalPodBasis_mul_self {nGrid M k : ℕ} (Y : Matrix (Fin nGrid) (Fin M) ℝ)
    (hk : k ≤ min nGrid M) : (canonicalPodBasis Y hk)ᵀ * canonicalPodBasis Y hk = 1 :=
  Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_canonicalPodBasis Y hk)

@[simp, grind =]
theorem rank_canonicalPodBasis {nGrid M k : ℕ} (Y : Matrix (Fin nGrid) (Fin M) ℝ)
    (hk : k ≤ min nGrid M) : (canonicalPodBasis Y hk).rank = k :=
  (isOrthonormalCols_canonicalPodBasis Y hk).rank_eq

/-- Reduced observable coordinate vector `ỹ_i = Φ_iᵀ y_i`. -/
def reducedObservable {nGrid k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ) (y : Fin nGrid → ℝ) :
    Fin k → ℝ := Φᵀ *ᵥ y

theorem reducedObservable_def {nGrid k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ)
    (y : Fin nGrid → ℝ) : reducedObservable Φ y = Φᵀ *ᵥ y := rfl

@[simp, grind =]
theorem reducedObservable_apply {nGrid k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ)
    (y : Fin nGrid → ℝ) (j : Fin k) : reducedObservable Φ y j = (Φᵀ *ᵥ y) j := rfl

/-- Orthogonal POD subspace projector `y ↦ Φ (Φᵀ y)`. -/
def projectObservable {nGrid k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ) (y : Fin nGrid → ℝ) :
    Fin nGrid → ℝ := Φ *ᵥ reducedObservable Φ y

theorem projectObservable_def {nGrid k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ)
    (y : Fin nGrid → ℝ) : projectObservable Φ y = Φ *ᵥ (Φᵀ *ᵥ y) := rfl

theorem reducedObservable_mulVec_of_isOrthonormalCols {nGrid k : ℕ}
    {Φ : Matrix (Fin nGrid) (Fin k) ℝ} (hΦ : Φ.IsOrthonormalCols) (yRed : Fin k → ℝ) :
    reducedObservable Φ (Φ *ᵥ yRed) = yRed := by
  rw [reducedObservable_def, Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hΦ,
    Matrix.one_mulVec]

theorem projectObservable_idem {nGrid k : ℕ} {Φ : Matrix (Fin nGrid) (Fin k) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (y : Fin nGrid → ℝ) :
    projectObservable Φ (projectObservable Φ y) = projectObservable Φ y := by
  dsimp only [projectObservable]
  rw [reducedObservable_mulVec_of_isOrthonormalCols hΦ]

theorem dotProduct_sub_projectObservable {nGrid k : ℕ} {Φ : Matrix (Fin nGrid) (Fin k) ℝ}
    (hΦ : Φ.IsOrthonormalCols) (y : Fin nGrid → ℝ) (z : Fin k → ℝ) :
    (y - projectObservable Φ y) ⬝ᵥ (Φ *ᵥ z) = 0 := by
  rw [sub_dotProduct, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, projectObservable_def,
    Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hΦ, Matrix.one_mulVec, sub_self]

/-- Cumulative fraction sum of the leading `k` singular values `(\sum_{j < k} s_j) / (\sum_j s_j)`.
-/
noncomputable def singularValueFraction {r : ℕ} (s : Fin r → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (·.1 < k), s j) / (∑ j : Fin r, s j)

theorem singularValueFraction_def {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    singularValueFraction s k =
      (∑ j ∈ Finset.univ.filter (·.1 < k), s j) / (∑ j : Fin r, s j) := rfl

theorem singularValueFraction_eq_podEnergyRatio {r : ℕ} (s : Fin r → ℝ) (k : ℕ) :
    singularValueFraction s k = ReducedOrder.podEnergyRatio s k := by
  rw [singularValueFraction_def, ReducedOrder.podEnergyRatio_def,
    ReducedOrder.podCapturedEnergy_def, ReducedOrder.podTotalEnergy_def]

@[simp, grind =]
theorem singularValueFraction_zero {r : ℕ} (s : Fin r → ℝ) : singularValueFraction s 0 = 0 := by
  rw [singularValueFraction_eq_podEnergyRatio]
  exact ReducedOrder.podEnergyRatio_zero s

theorem singularValueFraction_nonneg {r : ℕ} {s : Fin r → ℝ} (hs : ∀ j, 0 ≤ s j) (k : ℕ) :
    0 ≤ singularValueFraction s k := by
  rw [singularValueFraction_eq_podEnergyRatio]
  exact ReducedOrder.podEnergyRatio_nonneg hs k

theorem singularValueFraction_le_one {r : ℕ} {s : Fin r → ℝ} (hs : ∀ j, 0 ≤ s j) (k : ℕ) :
    singularValueFraction s k ≤ 1 := by
  rw [singularValueFraction_eq_podEnergyRatio]
  exact ReducedOrder.podEnergyRatio_le_one hs k

theorem singularValueFraction_mem_Icc {r : ℕ} {s : Fin r → ℝ} (hs : ∀ j, 0 ≤ s j) (k : ℕ) :
    singularValueFraction s k ∈ Set.Icc 0 1 :=
  ⟨singularValueFraction_nonneg hs k, singularValueFraction_le_one hs k⟩

theorem singularValueFraction_mono {r : ℕ} {s : Fin r → ℝ} (hs : ∀ j, 0 ≤ s j) :
    Monotone (singularValueFraction s) := by
  intro a b hab
  rw [singularValueFraction_eq_podEnergyRatio, singularValueFraction_eq_podEnergyRatio]
  exact ReducedOrder.podEnergyRatio_mono hs hab

theorem singularValueFraction_of_ge {r k : ℕ} {s : Fin r → ℝ} (hpos : 0 < ∑ j : Fin r, s j)
    (hk : r ≤ k) : singularValueFraction s k = 1 := by
  rw [singularValueFraction_eq_podEnergyRatio]
  exact ReducedOrder.podEnergyRatio_of_ge
    (by rw [ReducedOrder.podTotalEnergy_def]; exact hpos) hk

/-- Comparison between the cumulative singular-value fraction and the squared-singular-value POD
energy ratio: for any nonnegative antitone spectrum `s`,
`singularValueFraction s k ≤ ReducedOrder.podEnergyRatio (fun j ↦ s j ^ 2) k`. -/
theorem singularValueFraction_le_podEnergyRatio_sq {r : ℕ} {s : Fin r → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hanti : Antitone s) (k : ℕ) :
    singularValueFraction s k ≤ ReducedOrder.podEnergyRatio (fun j ↦ s j ^ 2) k := by
  let S₁ := Finset.univ.filter (fun j : Fin r ↦ j.1 < k)
  let S₂ := Finset.univ.filter (fun j : Fin r ↦ ¬ j.1 < k)
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hs j).eq_or_lt with hzero | hpos
  · have hall : ∀ j : Fin r, s j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hs i)).mp hzero.symm j (Finset.mem_univ j)
    simp [singularValueFraction_def, ReducedOrder.podEnergyRatio_def,
      ReducedOrder.podTotalEnergy_def, hall]
  · have hpos_sq : 0 < ∑ j : Fin r, s j ^ 2 := by
      rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (s j)).eq_or_lt with h0 | h1
      · exfalso
        have hall0 : ∀ j : Fin r, s j = 0 := fun j ↦
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (s i)).mp
            h0.symm j (Finset.mem_univ j))
        exact hpos.ne' (Finset.sum_eq_zero fun j _ ↦ hall0 j)
      · exact h1
    rw [singularValueFraction_def, ReducedOrder.podEnergyRatio_def,
      ReducedOrder.podCapturedEnergy_def, ReducedOrder.podTotalEnergy_def,
      div_le_div_iff₀ hpos hpos_sq]
    have hsplit₁ : ∑ j : Fin r, s j = (∑ j ∈ S₁, s j) + ∑ j ∈ S₂, s j :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.1 < k) s).symm
    have hsplit₂ : ∑ j : Fin r, s j ^ 2 = (∑ j ∈ S₁, s j ^ 2) + ∑ j ∈ S₂, s j ^ 2 :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r ↦ j.1 < k)
        (fun j ↦ s j ^ 2)).symm
    have hcross :
        (∑ j ∈ S₁, s j) * (∑ l ∈ S₂, s l ^ 2) ≤ (∑ j ∈ S₁, s j ^ 2) * (∑ l ∈ S₂, s l) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hjl : j ≤ l := Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hj).2
        (Nat.not_lt.mp (Finset.mem_filter.mp hl).2)))
      have hslj : s l ≤ s j := hanti hjl
      have hnn : 0 ≤ s j * s l * (s j - s l) :=
        mul_nonneg (mul_nonneg (hs j) (hs l)) (sub_nonneg.mpr hslj)
      nlinarith
    change (∑ j ∈ S₁, s j) * (∑ j : Fin r, s j ^ 2) ≤ (∑ j ∈ S₁, s j ^ 2) * (∑ j : Fin r, s j)
    rw [hsplit₁, hsplit₂]; linarith

theorem singularValueFraction_le_podEnergyRatio_sq_of_isOrderedThinSVD {nGrid M : ℕ}
    {D : Matrix.CompactSVD nGrid M (min nGrid M)} {Y : Matrix (Fin nGrid) (Fin M) ℝ}
    (hD : D.IsOrderedThinSVD Y) (k : ℕ) :
    singularValueFraction D.s k ≤ ReducedOrder.podEnergyRatio (fun j ↦ D.s j ^ 2) k :=
  singularValueFraction_le_podEnergyRatio_sq hD.1.2.2.1 hD.2 k

end PodBasisExtraction

/-! ### 4. Block-Diagonal Trial Basis across Observables -/

section BlockDiagonalBasis

/-- Equivalence flattening `Σ _ : Fin O, Fin nGrid` into `Fin (O * nGrid)`. -/
def sigmaGridEquiv (O nGrid : ℕ) : (Σ _ : Fin O, Fin nGrid) ≃ Fin (O * nGrid) :=
  (Equiv.sigmaEquivProd (Fin O) (Fin nGrid)).trans finProdFinEquiv

theorem sigmaGridEquiv_def (O nGrid : ℕ) :
    sigmaGridEquiv O nGrid = (Equiv.sigmaEquivProd (Fin O) (Fin nGrid)).trans finProdFinEquiv := rfl

@[simp, grind =]
theorem sigmaGridEquiv_apply (O nGrid : ℕ) (i : Fin O) (x : Fin nGrid) :
    sigmaGridEquiv O nGrid ⟨i, x⟩ = finProdFinEquiv (i, x) := rfl

/-- Equivalence flattening `Σ i : Fin O, Fin (k i)` into `Fin (∑ i : Fin O, k i)`. -/
def sigmaModeEquiv {O : ℕ} (k : Fin O → ℕ) : (Σ i : Fin O, Fin (k i)) ≃ Fin (∑ i : Fin O, k i) :=
  finSigmaFinEquiv

theorem sigmaModeEquiv_def {O : ℕ} (k : Fin O → ℕ) : sigmaModeEquiv k = finSigmaFinEquiv := rfl

/-- Linear equivalence flattening per-observable reduced coordinates into `Fin (∑ i, k i) → ℝ`. -/
def modeVecEquiv {O : ℕ} (k : Fin O → ℕ) :
    (∀ i : Fin O, Fin (k i) → ℝ) ≃ₗ[ℝ] (Fin (∑ i : Fin O, k i) → ℝ) where
  toFun y m := y ((sigmaModeEquiv k).symm m).1 ((sigmaModeEquiv k).symm m).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z i j := z (sigmaModeEquiv k ⟨i, j⟩)
  left_inv y := by
    ext i j
    exact congrArg (fun p : Σ l : Fin O, Fin (k l) ↦ y p.1 p.2)
      ((sigmaModeEquiv k).symm_apply_apply ⟨i, j⟩)
  right_inv z := by
    ext m
    exact congrArg z ((sigmaModeEquiv k).apply_symm_apply m)

@[simp, grind =]
theorem modeVecEquiv_apply {O : ℕ} (k : Fin O → ℕ) (y : ∀ i : Fin O, Fin (k i) → ℝ)
    (m : Fin (∑ i : Fin O, k i)) :
    modeVecEquiv k y m = y ((sigmaModeEquiv k).symm m).1 ((sigmaModeEquiv k).symm m).2 := rfl

@[grind =]
theorem modeVecEquiv_sigmaModeEquiv {O : ℕ} (k : Fin O → ℕ) (y : ∀ i : Fin O, Fin (k i) → ℝ)
    (i : Fin O) (j : Fin (k i)) :
    modeVecEquiv k y (sigmaModeEquiv k ⟨i, j⟩) = y i j :=
  congrArg (fun p : Σ l : Fin O, Fin (k l) ↦ y p.1 p.2) ((sigmaModeEquiv k).symm_apply_apply ⟨i, j⟩)

@[simp, grind =]
theorem modeVecEquiv_symm_apply {O : ℕ} (k : Fin O → ℕ) (z : Fin (∑ i : Fin O, k i) → ℝ)
    (i : Fin O) (j : Fin (k i)) :
    (modeVecEquiv k).symm z i j = z (sigmaModeEquiv k ⟨i, j⟩) := rfl

/-- Sigma-indexed block-diagonal POD trial basis `blkdiag(Φ_1, …, Φ_O)`. -/
def podBlockBasisSigma {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) :
    Matrix (Σ _ : Fin O, Fin nGrid) (Σ i : Fin O, Fin (k i)) ℝ :=
  Matrix.blockDiagonal' Φ

theorem podBlockBasisSigma_def {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) :
    podBlockBasisSigma Φ = Matrix.blockDiagonal' Φ := rfl

@[simp, grind =]
theorem podBlockBasisSigma_apply_same {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ)
    (i : Fin O) (x : Fin nGrid) (m : Fin (k i)) :
    podBlockBasisSigma Φ ⟨i, x⟩ ⟨i, m⟩ = Φ i x m := Matrix.blockDiagonal'_apply_eq Φ i x m

theorem podBlockBasisSigma_apply_ne {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ)
    {i j : Fin O} (x : Fin nGrid) (m : Fin (k j)) (hij : i ≠ j) :
    podBlockBasisSigma Φ ⟨i, x⟩ ⟨j, m⟩ = 0 := Matrix.blockDiagonal'_apply_ne Φ x m hij

/-- Flattened block-diagonal POD trial basis `Matrix (Fin (O * nGrid)) (Fin (∑ i, k i)) ℝ`. -/
def podBlockBasis {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) :
    Matrix (Fin (O * nGrid)) (Fin (∑ i : Fin O, k i)) ℝ :=
  (podBlockBasisSigma Φ).submatrix (sigmaGridEquiv O nGrid).symm (sigmaModeEquiv k).symm

theorem podBlockBasis_def {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) :
    podBlockBasis Φ =
      (podBlockBasisSigma Φ).submatrix (sigmaGridEquiv O nGrid).symm (sigmaModeEquiv k).symm := rfl

@[simp, grind =]
theorem podBlockBasis_apply_same {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ)
    (i : Fin O) (x : Fin nGrid) (m : Fin (k i)) :
    podBlockBasis Φ (finProdFinEquiv (i, x)) (sigmaModeEquiv k ⟨i, m⟩) = Φ i x m := by
  have hg : (sigmaGridEquiv O nGrid).symm (finProdFinEquiv (i, x)) = ⟨i, x⟩ :=
    (sigmaGridEquiv O nGrid).symm_apply_apply ⟨i, x⟩
  have hm : (sigmaModeEquiv k).symm (sigmaModeEquiv k ⟨i, m⟩) = ⟨i, m⟩ :=
    (sigmaModeEquiv k).symm_apply_apply ⟨i, m⟩
  dsimp only [podBlockBasis, Matrix.submatrix_apply]
  rw [hg, hm, podBlockBasisSigma_apply_same]

theorem podBlockBasis_apply_ne {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ)
    {i j : Fin O} (x : Fin nGrid) (m : Fin (k j)) (hij : i ≠ j) :
    podBlockBasis Φ (finProdFinEquiv (i, x)) (sigmaModeEquiv k ⟨j, m⟩) = 0 := by
  have hg : (sigmaGridEquiv O nGrid).symm (finProdFinEquiv (i, x)) = ⟨i, x⟩ :=
    (sigmaGridEquiv O nGrid).symm_apply_apply ⟨i, x⟩
  have hm : (sigmaModeEquiv k).symm (sigmaModeEquiv k ⟨j, m⟩) = ⟨j, m⟩ :=
    (sigmaModeEquiv k).symm_apply_apply ⟨j, m⟩
  dsimp only [podBlockBasis, Matrix.submatrix_apply]
  rw [hg, hm, podBlockBasisSigma_apply_ne Φ x m hij]

/-- Blockwise synthesis identity for `podBlockBasis Φ *ᵥ z`. -/
@[simp, grind =]
theorem blockVecEquiv_symm_podBlockBasis_mulVec {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) (z : Fin (∑ i : Fin O, k i) → ℝ) :
    (blockVecEquiv O nGrid).symm (podBlockBasis Φ *ᵥ z) =
      fun i ↦ Φ i *ᵥ ((modeVecEquiv k).symm z i) := by
  ext i x
  simp only [blockVecEquiv_symm_apply, Matrix.mulVec, dotProduct]
  rw [← (sigmaModeEquiv k).sum_comp]
  simp only [Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · exact Finset.sum_congr rfl fun m _ ↦ by simp [podBlockBasis_apply_same]
  · intro j hj
    exact Finset.sum_eq_zero fun m _ ↦ by simp [podBlockBasis_apply_ne Φ x m hj.symm]

@[simp, grind =]
theorem podBlockBasis_mulVec_modeVecEquiv {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) (yRed : ∀ i : Fin O, Fin (k i) → ℝ) :
    podBlockBasis Φ *ᵥ modeVecEquiv k yRed = blockVecEquiv O nGrid (fun i ↦ Φ i *ᵥ yRed i) := by
  apply (blockVecEquiv O nGrid).symm.injective; simp

/-- Blockwise transpose-projection identity for `(podBlockBasis Φ)ᵀ *ᵥ w`. -/
@[simp, grind =]
theorem modeVecEquiv_symm_transpose_podBlockBasis_mulVec {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) (w : Fin (O * nGrid) → ℝ) :
    (modeVecEquiv k).symm ((podBlockBasis Φ)ᵀ *ᵥ w) =
      fun i ↦ (Φ i)ᵀ *ᵥ ((blockVecEquiv O nGrid).symm w i) := by
  ext i m
  simp only [modeVecEquiv_symm_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [← (sigmaGridEquiv O nGrid).sum_comp]
  simp only [Fintype.sum_sigma, sigmaGridEquiv_apply]
  rw [Fintype.sum_eq_single i]
  · exact Finset.sum_congr rfl fun x _ ↦ by simp [podBlockBasis_apply_same]
  · intro j hj
    exact Finset.sum_eq_zero fun x _ ↦ by simp [podBlockBasis_apply_ne Φ x m hj]

@[simp, grind =]
theorem transpose_podBlockBasis_mulVec_blockVecEquiv {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) (y : Fin O → Fin nGrid → ℝ) :
    (podBlockBasis Φ)ᵀ *ᵥ blockVecEquiv O nGrid y =
      modeVecEquiv k (fun i ↦ (Φ i)ᵀ *ᵥ y i) := by
  apply (modeVecEquiv k).symm.injective; simp

theorem transpose_podBlockBasisSigma_mul_self {O nGrid : ℕ} {k : Fin O → ℕ}
    (Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ) :
    (podBlockBasisSigma Φ)ᵀ * podBlockBasisSigma Φ =
      Matrix.blockDiagonal' (fun i ↦ (Φ i)ᵀ * Φ i) := by
  rw [podBlockBasisSigma_def, Matrix.blockDiagonal'_transpose, Matrix.blockDiagonal'_mul]

theorem isOrthonormalCols_podBlockBasisSigma {O nGrid : ℕ} {k : Fin O → ℕ}
    {Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ} (hΦ : ∀ i, (Φ i).IsOrthonormalCols) :
    (podBlockBasisSigma Φ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, transpose_podBlockBasisSigma_mul_self,
    show (fun i ↦ (Φ i)ᵀ * Φ i) = 1 from funext fun i ↦ Matrix.isOrthonormalCols_iff.mp (hΦ i),
    Matrix.blockDiagonal'_one]

/-- If `(Φ i)ᵀ * Φ i = 1` for every `i`, then `(podBlockBasis Φ)ᵀ * podBlockBasis Φ = 1`. -/
theorem transpose_podBlockBasis_mul_self {O nGrid : ℕ} {k : Fin O → ℕ}
    {Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ} (hΦ : ∀ i, (Φ i)ᵀ * Φ i = 1) :
    (podBlockBasis Φ)ᵀ * podBlockBasis Φ = 1 := by
  rw [podBlockBasis_def, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    transpose_podBlockBasisSigma_mul_self, show (fun i ↦ (Φ i)ᵀ * Φ i) = 1 from funext hΦ,
    Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]

/-- Orthonormality of `podBlockBasis Φ` when every block `Φ i` has orthonormal columns. -/
theorem isOrthonormalCols_podBlockBasis {O nGrid : ℕ} {k : Fin O → ℕ}
    {Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ} (hΦ : ∀ i, (Φ i).IsOrthonormalCols) :
    (podBlockBasis Φ).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr
    (transpose_podBlockBasis_mul_self fun i ↦ Matrix.isOrthonormalCols_iff.mp (hΦ i))

/-- Full column rank `(podBlockBasis Φ).rank = ∑ i : Fin O, k i` under orthonormal blocks. -/
theorem rank_podBlockBasis {O nGrid : ℕ} {k : Fin O → ℕ}
    {Φ : ∀ i : Fin O, Matrix (Fin nGrid) (Fin (k i)) ℝ} (hΦ : ∀ i, (Φ i).IsOrthonormalCols) :
    (podBlockBasis Φ).rank = ∑ i : Fin O, k i :=
  (isOrthonormalCols_podBlockBasis hΦ).rank_eq

/-- Blockwise evaluation of `(podBlockBasis Φ)ᵀ *ᵥ liftedClosureMap …` on excess block `S + i`. -/
theorem modeVecEquiv_symm_transpose_podBlockBasis_liftedClosureMap_excess
    {S O nGrid : ℕ} (hSO : S ≤ O) {k : Fin O → ℕ}
    {Φ : ∀ l : Fin O, Matrix (Fin nGrid) (Fin (k l)) ℝ}
    (fCons : Fin (O - S) → (Fin S → Fin nGrid → ℝ) → (Fin nGrid → ℝ))
    (yRed : ∀ l : Fin O, Fin (k l) → ℝ) (i : Fin (O - S))
    (hΦi : (Φ ⟨S + i.1, by omega⟩).IsOrthonormalCols) :
    (modeVecEquiv k).symm
      ((podBlockBasis Φ)ᵀ *ᵥ
        liftedClosureMap hSO fCons (podBlockBasis Φ *ᵥ modeVecEquiv k yRed))
      ⟨S + i.1, by omega⟩ =
      yRed ⟨S + i.1, by omega⟩ -
        (Φ ⟨S + i.1, by omega⟩)ᵀ *ᵥ
          fCons i (fun j ↦ Φ ⟨j.1, lt_of_lt_of_le j.2 hSO⟩ *ᵥ
            yRed ⟨j.1, lt_of_lt_of_le j.2 hSO⟩) := by
  simp only [liftedClosureMap_def, podBlockBasis_mulVec_modeVecEquiv,
    LinearEquiv.symm_apply_apply, transpose_podBlockBasis_mulVec_blockVecEquiv,
    paddedClosureResidual_excess, closureResidual_apply, Matrix.mulVec_sub]
  rw [Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hΦi, Matrix.one_mulVec]

end BlockDiagonalBasis

/-! ### 5. Petrov–Galerkin Projection, Normal Equations, and Constrained ROM -/

section PetrovGalerkinRom

/-- Petrov–Galerkin test basis `Ψ = A * Φ`. -/
def petrovGalerkinTestBasis {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : Matrix (Fin nEq) (Fin k) ℝ := A * Φ

theorem petrovGalerkinTestBasis_def {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : petrovGalerkinTestBasis A Φ = A * Φ := rfl

@[simp, grind =]
theorem petrovGalerkinTestBasis_apply {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (i : Fin nEq) (j : Fin k) :
    petrovGalerkinTestBasis A Φ i j = (A * Φ) i j := rfl

/-- Full-space normal-equation matrix `B = Aᵀ * A`. -/
def normalMatrix {nEq nFull : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ) :
    Matrix (Fin nFull) (Fin nFull) ℝ := Aᵀ * A

theorem normalMatrix_def {nEq nFull : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ) :
    normalMatrix A = Aᵀ * A := rfl

theorem isSymm_normalMatrix {nEq nFull : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ) :
    (normalMatrix A).IsSymm := by
  rw [normalMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem posSemidef_normalMatrix {nEq nFull : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ) :
    (normalMatrix A).PosSemidef := by
  rw [normalMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- Reduced normal-equation matrix `B̃ = Φᵀ * (Aᵀ * A) * Φ`. -/
def reducedNormalMatrix {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ := Φᵀ * (Aᵀ * A) * Φ

theorem reducedNormalMatrix_def {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : reducedNormalMatrix A Φ = Φᵀ * (Aᵀ * A) * Φ := rfl

theorem reducedNormalMatrix_eq_mul_normalMatrix {nEq nFull k : ℕ}
    (A : Matrix (Fin nEq) (Fin nFull) ℝ) (Φ : Matrix (Fin nFull) (Fin k) ℝ) :
    reducedNormalMatrix A Φ = Φᵀ * normalMatrix A * Φ := rfl

/-- Gram factorization `reducedNormalMatrix A Φ = (A * Φ)ᵀ * (A * Φ)`. -/
theorem reducedNormalMatrix_eq_transpose_mul_self {nEq nFull k : ℕ}
    (A : Matrix (Fin nEq) (Fin nFull) ℝ) (Φ : Matrix (Fin nFull) (Fin k) ℝ) :
    reducedNormalMatrix A Φ = (A * Φ)ᵀ * (A * Φ) := by
  simp only [reducedNormalMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Symmetry of `reducedNormalMatrix A Φ`. -/
theorem isSymm_reducedNormalMatrix {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : (reducedNormalMatrix A Φ).IsSymm := by
  rw [reducedNormalMatrix_eq_transpose_mul_self, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem isHermitian_reducedNormalMatrix {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : (reducedNormalMatrix A Φ).IsHermitian := by
  simpa only [Matrix.isHermitian_iff_isSymm] using isSymm_reducedNormalMatrix A Φ

/-- Positive semidefiniteness of `reducedNormalMatrix A Φ`. -/
theorem posSemidef_reducedNormalMatrix {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) : (reducedNormalMatrix A Φ).PosSemidef := by
  rw [reducedNormalMatrix_eq_transpose_mul_self]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (A * Φ)

/-- Exact positive-definiteness criterion: `(reducedNormalMatrix A Φ).PosDef` iff `(A * Φ).mulVec`
is injective. -/
theorem posDef_reducedNormalMatrix_iff {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) :
    (reducedNormalMatrix A Φ).PosDef ↔ Function.Injective (A * Φ).mulVec := by
  refine ⟨fun hPos x y hxy ↦ hPos.mulVec_injective ?_, fun hinj ↦ ?_⟩
  · rw [reducedNormalMatrix_eq_transpose_mul_self,
      ← Matrix.mulVec_mulVec x (A * Φ)ᵀ (A * Φ),
      ← Matrix.mulVec_mulVec y (A * Φ)ᵀ (A * Φ), hxy]
  · rw [reducedNormalMatrix_eq_transpose_mul_self]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (A * Φ) hinj

/-- Reduced right-hand-side vector `f̃ = (Φᵀ * Aᵀ) *ᵥ f`. -/
def reducedRhs {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) : Fin k → ℝ := (Φᵀ * Aᵀ) *ᵥ f

theorem reducedRhs_def {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) : reducedRhs A Φ f = (Φᵀ * Aᵀ) *ᵥ f := rfl

theorem reducedRhs_eq_transpose_testBasis_mulVec {nEq nFull k : ℕ}
    (A : Matrix (Fin nEq) (Fin nFull) ℝ) (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) :
    reducedRhs A Φ f = (petrovGalerkinTestBasis A Φ)ᵀ *ᵥ f := by
  rw [reducedRhs_def, petrovGalerkinTestBasis_def, Matrix.transpose_mul]

/-- Continuous linear functional `v ↦ g ⬝ᵥ v` on `Fin k → ℝ` representing Euclidean gradients. -/
noncomputable def dotProductCLM {k : ℕ} (g : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ g ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add g u v
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }

theorem dotProductCLM_def {k : ℕ} (g v : Fin k → ℝ) : dotProductCLM g v = g ⬝ᵥ v := rfl

@[simp, grind =]
theorem dotProductCLM_apply {k : ℕ} (g v : Fin k → ℝ) : dotProductCLM g v = g ⬝ᵥ v := rfl

@[simp, grind =]
theorem dotProductCLM_eq_zero_iff {k : ℕ} {g : Fin k → ℝ} : dotProductCLM g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by subst h; ext v; simp⟩
  simpa [dotProductCLM_apply] using ContinuousLinearMap.ext_iff.mp h (Pi.single j 1)

private lemma norm_toLp_two_sq {m : ℕ} (v : Fin m → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin m, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm

private lemma half_sum_mulVec_sub_sq_hasFDerivAt {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ) (y : Fin k → ℝ) :
    HasFDerivAt (fun z : Fin k → ℝ ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (M *ᵥ z - b) i ^ 2)
      (dotProductCLM (Mᵀ *ᵥ (M *ᵥ y - b))) y := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hsum : HasFDerivAt (fun z : Fin k → ℝ ↦ ∑ i : Fin m, (M *ᵥ z - b) i ^ 2)
      (∑ i : Fin m, ((2 : ℝ) * (M *ᵥ y - b) i) • ((ContinuousLinearMap.proj i).comp L)) y := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasFDerivAt (fun z : Fin k → ℝ ↦ (M *ᵥ z - b) i ^ 2)
          (((2 : ℝ) * (M *ᵥ y - b) i) • ((ContinuousLinearMap.proj i).comp L)) y := fun i _ ↦ by
      have hc : HasFDerivAt (fun z : Fin k → ℝ ↦ (M *ᵥ z) i - b i)
          ((ContinuousLinearMap.proj i).comp L) y :=
        (((ContinuousLinearMap.proj i).comp L).hasFDerivAt).sub_const (b i)
      convert hc.pow 2 using 1
      ext v
      simp only [Pi.sub_apply, Nat.add_one_sub_one, pow_one, smul_apply, nsmul_eq_mul,
        smul_eq_mul, Nat.cast_ofNat]
    simpa only [← Finset.sum_fn] using HasFDerivAt.sum hterm
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  ext v
  change ∑ j : Fin k, (∑ i : Fin m, M i j * (M *ᵥ y - b) i) * v j =
    (1 / 2 : ℝ) * ((∑ i : Fin m,
      ((2 : ℝ) * (M *ᵥ y - b) i) • ((ContinuousLinearMap.proj i).comp L)) v)
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  simp_rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  have hL : ∀ i : Fin m, L v i = ∑ j : Fin k, M i j * v j := fun i ↦ rfl
  simp_rw [hL, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma half_sum_mulVec_sub_sq_expansion {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ) (y z : Fin k → ℝ) :
    (1 / 2 : ℝ) * (∑ i : Fin m, (M *ᵥ z - b) i ^ 2) -
        (1 / 2 : ℝ) * (∑ i : Fin m, (M *ᵥ y - b) i ^ 2) =
      (Mᵀ *ᵥ (M *ᵥ y - b)) ⬝ᵥ (z - y) + (1 / 2 : ℝ) * ∑ i : Fin m, (M *ᵥ (z - y)) i ^ 2 := by
  have hdiff : M *ᵥ z - b = (M *ᵥ y - b) + M *ᵥ (z - y) := by rw [Matrix.mulVec_sub]; abel
  have hcross : (Mᵀ *ᵥ (M *ᵥ y - b)) ⬝ᵥ (z - y) =
      ∑ i : Fin m, (M *ᵥ y - b) i * (M *ᵥ (z - y)) i := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.transpose_transpose,
      dotProduct]
  rw [hdiff, hcross, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; ring

private lemma normal_eq_zero_iff_forall_le_half_sum_sq {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (b : Fin m → ℝ) (y : Fin k → ℝ) :
    Mᵀ *ᵥ (M *ᵥ y - b) = 0 ↔
      ∀ z : Fin k → ℝ,
        (1 / 2 : ℝ) * ∑ i : Fin m, (M *ᵥ y - b) i ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin m, (M *ᵥ z - b) i ^ 2 := by
  constructor
  · intro hg z
    have hexp := half_sum_mulVec_sub_sq_expansion M b y z
    rw [hg, zero_dotProduct, zero_add] at hexp
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (M *ᵥ (z - y)) i ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    linarith
  · intro hmin
    let g := Mᵀ *ᵥ (M *ᵥ y - b)
    let N := g ⬝ᵥ g
    let S := ∑ i : Fin m, (M *ᵥ g) i ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hden_pos : 0 < 1 + S := by linarith
    let t := N / (1 + S)
    have hstep := hmin (y - t • g)
    have hexp := half_sum_mulVec_sub_sq_expansion M b y (y - t • g)
    have hsub : y - t • g - y = (-t) • g := by ext j; simp
    have hsq : ∑ i : Fin m, (M *ᵥ ((-t) • g)) i ^ 2 = t ^ 2 * S := by
      rw [Matrix.mulVec_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, dotProduct_smul, smul_eq_mul, hsq] at hexp
    have hineq : 0 ≤ -t * N + (1 / 2 : ℝ) * (t ^ 2 * S) := by
      change 0 ≤ -t * (g ⬝ᵥ g) + (1 / 2 : ℝ) * (t ^ 2 * S); linarith
    have hmul : 0 ≤ (2 * (1 + S) ^ 2) * (-t * N + (1 / 2 : ℝ) * (t ^ 2 * S)) :=
      mul_nonneg (by positivity) hineq
    have hident : (2 * (1 + S) ^ 2) * (-t * N + (1 / 2 : ℝ) * (t ^ 2 * S)) =
        -(N ^ 2 * (2 + S)) := by
      dsimp [t]; field_simp [hden_pos.ne']; ring
    rw [hident] at hmul
    exact dotProduct_self_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg N)))

/-- Full-space lifted least-squares residual `(1 / 2) ‖A (Φ ỹ) - f‖_2^2`. -/
noncomputable def liftedLeastSquares {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (Φ *ᵥ yRed) - f)‖ ^ 2

theorem liftedLeastSquares_def {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    liftedLeastSquares A Φ f yRed = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ (Φ *ᵥ yRed) - f)‖ ^ 2 := rfl

theorem liftedLeastSquares_eq_half_sum_sq {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    liftedLeastSquares A Φ f yRed = (1 / 2 : ℝ) * ∑ i : Fin nEq, ((A * Φ) *ᵥ yRed - f) i ^ 2 := by
  rw [liftedLeastSquares_def, norm_toLp_two_sq, Matrix.mulVec_mulVec]

/-- Exact Fréchet derivative of `liftedLeastSquares A Φ f` at `yRed`. -/
theorem hasFDerivAt_liftedLeastSquares {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    HasFDerivAt (liftedLeastSquares A Φ f)
      (dotProductCLM ((petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f))) yRed := by
  rw [funext (liftedLeastSquares_eq_half_sum_sq A Φ f), petrovGalerkinTestBasis_def,
    Matrix.mulVec_mulVec]
  exact half_sum_mulVec_sub_sq_hasFDerivAt (A * Φ) f yRed

theorem fderiv_liftedLeastSquares {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    fderiv ℝ (liftedLeastSquares A Φ f) yRed =
      dotProductCLM ((petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f)) :=
  (hasFDerivAt_liftedLeastSquares A Φ f yRed).fderiv

/-- Algebraic identity equating the Petrov–Galerkin residual, the normal-equation Galerkin
residual, and `B̃ ỹ - f̃`. -/
theorem petrovGalerkin_residual_eq {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    (petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f) =
      Φᵀ *ᵥ (normalMatrix A *ᵥ (Φ *ᵥ yRed) - Aᵀ *ᵥ f) ∧
    Φᵀ *ᵥ (normalMatrix A *ᵥ (Φ *ᵥ yRed) - Aᵀ *ᵥ f) =
      reducedNormalMatrix A Φ *ᵥ yRed - reducedRhs A Φ f := by
  refine ⟨?_, ?_⟩
  · rw [petrovGalerkinTestBasis_def, normalMatrix_def, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  · rw [normalMatrix_def, reducedNormalMatrix_def, reducedRhs_def, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Pairwise equivalence between Petrov–Galerkin orthogonality (`Ψ = A Φ`), normal-equation
Galerkin projection, and the reduced linear equation `B̃ ỹ = f̃`. -/
theorem petrovGalerkin_iff_galerkin_normal_iff_rom {nEq nFull k : ℕ}
    (A : Matrix (Fin nEq) (Fin nFull) ℝ) (Φ : Matrix (Fin nFull) (Fin k) ℝ)
    (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    ((petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f) = 0 ↔
        Φᵀ *ᵥ (normalMatrix A *ᵥ (Φ *ᵥ yRed) - Aᵀ *ᵥ f) = 0) ∧
    (Φᵀ *ᵥ (normalMatrix A *ᵥ (Φ *ᵥ yRed) - Aᵀ *ᵥ f) = 0 ↔
        reducedNormalMatrix A Φ *ᵥ yRed = reducedRhs A Φ f) := by
  obtain ⟨h₁, h₂⟩ := petrovGalerkin_residual_eq A Φ f yRed
  exact ⟨by rw [h₁], by rw [h₂, sub_eq_zero]⟩

/-- **Main Petrov–Galerkin / Normal-Equations / Least-Squares Equivalence**:
Petrov–Galerkin residual orthogonality, Galerkin projection on the normal equations, the reduced
linear equation `B̃ ỹ = f̃`, vanishing gradient of `liftedLeastSquares`, and global minimization of
`liftedLeastSquares` are unconditionally equivalent. -/
theorem petrovGalerkin_rom_tfae {nEq nFull k : ℕ} (A : Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin nFull) (Fin k) ℝ) (f : Fin nEq → ℝ) (yRed : Fin k → ℝ) :
    List.TFAE
      [ (petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f) = 0,
        Φᵀ *ᵥ (normalMatrix A *ᵥ (Φ *ᵥ yRed) - Aᵀ *ᵥ f) = 0,
        reducedNormalMatrix A Φ *ᵥ yRed = reducedRhs A Φ f,
        fderiv ℝ (liftedLeastSquares A Φ f) yRed = 0,
        ∀ z : Fin k → ℝ, liftedLeastSquares A Φ f yRed ≤ liftedLeastSquares A Φ f z ] := by
  obtain ⟨h12, h23⟩ := petrovGalerkin_iff_galerkin_normal_iff_rom A Φ f yRed
  have h14 : (petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f) = 0 ↔
      fderiv ℝ (liftedLeastSquares A Φ f) yRed = 0 := by
    rw [fderiv_liftedLeastSquares, dotProductCLM_eq_zero_iff]
  have h15 : (petrovGalerkinTestBasis A Φ)ᵀ *ᵥ (A *ᵥ (Φ *ᵥ yRed) - f) = 0 ↔
      ∀ z : Fin k → ℝ, liftedLeastSquares A Φ f yRed ≤ liftedLeastSquares A Φ f z := by
    simp only [petrovGalerkinTestBasis_def, Matrix.mulVec_mulVec,
      liftedLeastSquares_eq_half_sum_sq]
    exact normal_eq_zero_iff_forall_le_half_sum_sq (A * Φ) f yRed
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_finish

/-- Reduced-space least-squares objective `(1 / 2) ‖B̃ ỹ - f̃‖_2^2` of the constrained ROM program.
-/
noncomputable def romObjective {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ)
    (fRed yRed : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin k, (BRed *ᵥ yRed - fRed) j ^ 2

theorem romObjective_def {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ) (fRed yRed : Fin k → ℝ) :
    romObjective BRed fRed yRed = (1 / 2 : ℝ) * ∑ j : Fin k, (BRed *ᵥ yRed - fRed) j ^ 2 := rfl

theorem romObjective_eq_norm_toLp_sq {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ)
    (fRed yRed : Fin k → ℝ) :
    romObjective BRed fRed yRed = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (BRed *ᵥ yRed - fRed)‖ ^ 2 := by
  rw [romObjective_def, norm_toLp_two_sq]

/-- Projected nonlinear equality constraint `ỹ ↦ Φᵀ *ᵥ h (Φ *ᵥ ỹ)` of the constrained ROM program.
-/
def projectedConstraint {nFull k : ℕ} (Φ : Matrix (Fin nFull) (Fin k) ℝ)
    (h : (Fin nFull → ℝ) → (Fin nFull → ℝ)) (yRed : Fin k → ℝ) : Fin k → ℝ :=
  Φᵀ *ᵥ h (Φ *ᵥ yRed)

theorem projectedConstraint_def {nFull k : ℕ} (Φ : Matrix (Fin nFull) (Fin k) ℝ)
    (h : (Fin nFull → ℝ) → (Fin nFull → ℝ)) (yRed : Fin k → ℝ) :
    projectedConstraint Φ h yRed = Φᵀ *ᵥ h (Φ *ᵥ yRed) := rfl

@[simp, grind =]
theorem projectedConstraint_apply {nFull k : ℕ} (Φ : Matrix (Fin nFull) (Fin k) ℝ)
    (h : (Fin nFull → ℝ) → (Fin nFull → ℝ)) (yRed : Fin k → ℝ) (j : Fin k) :
    projectedConstraint Φ h yRed j = (Φᵀ *ᵥ h (Φ *ᵥ yRed)) j := rfl

theorem romObjective_nonneg {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ) (fRed yRed : Fin k → ℝ) :
    0 ≤ romObjective BRed fRed yRed :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `romObjective BRed fRed yRed = 0` iff `BRed *ᵥ yRed = fRed`. -/
@[simp, grind =] theorem romObjective_eq_zero_iff {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ)
    (fRed yRed : Fin k → ℝ) : romObjective BRed fRed yRed = 0 ↔ BRed *ᵥ yRed = fRed := by
  constructor
  · intro h
    have hsum : ∑ j : Fin k, (BRed *ᵥ yRed - fRed) j ^ 2 = 0 := by
      rw [romObjective_def] at h; linarith
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
      hsum j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h; simp [romObjective_def, h]

/-- Exact Fréchet derivative of `romObjective BRed fRed` at `yRed`. -/
theorem hasFDerivAt_romObjective {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ)
    (fRed yRed : Fin k → ℝ) :
    HasFDerivAt (romObjective BRed fRed) (dotProductCLM (BRedᵀ *ᵥ (BRed *ᵥ yRed - fRed))) yRed :=
  half_sum_mulVec_sub_sq_hasFDerivAt BRed fRed yRed

theorem fderiv_romObjective {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ) (fRed yRed : Fin k → ℝ) :
    fderiv ℝ (romObjective BRed fRed) yRed = dotProductCLM (BRedᵀ *ᵥ (BRed *ᵥ yRed - fRed)) :=
  (hasFDerivAt_romObjective BRed fRed yRed).fderiv

theorem continuous_romObjective {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ) (fRed : Fin k → ℝ) :
    Continuous (romObjective BRed fRed) :=
  Differentiable.continuous fun y ↦ (hasFDerivAt_romObjective BRed fRed y).differentiableAt

theorem romObjective_inv_mulVec_eq_zero {k : ℕ} {BRed : Matrix (Fin k) (Fin k) ℝ}
    (hB : BRed.PosDef) (fRed : Fin k → ℝ) : romObjective BRed fRed (BRed⁻¹ *ᵥ fRed) = 0 := by
  rw [romObjective_eq_zero_iff, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv BRed hB.det_pos.ne'.isUnit, Matrix.one_mulVec]

/-- Unique global unconstrained minimizer `BRed⁻¹ *ᵥ fRed` of `romObjective` when `BRed.PosDef`. -/
theorem unique_unconstrained_minimizer_romObjective {k : ℕ} {BRed : Matrix (Fin k) (Fin k) ℝ}
    (hB : BRed.PosDef) (fRed : Fin k → ℝ) :
    (∀ y : Fin k → ℝ, romObjective BRed fRed (BRed⁻¹ *ᵥ fRed) ≤ romObjective BRed fRed y) ∧
    ∀ yStar : Fin k → ℝ,
      (∀ y : Fin k → ℝ, romObjective BRed fRed yStar ≤ romObjective BRed fRed y) ↔
        yStar = BRed⁻¹ *ᵥ fRed := by
  have hzero := romObjective_inv_mulVec_eq_zero hB fRed
  refine ⟨fun y ↦ hzero.symm ▸ romObjective_nonneg BRed fRed y, fun yStar ↦ ⟨fun hmin ↦ ?_, ?_⟩⟩
  · have heq0 : romObjective BRed fRed yStar = 0 :=
      le_antisymm (hzero ▸ hmin (BRed⁻¹ *ᵥ fRed)) (romObjective_nonneg BRed fRed yStar)
    exact hB.mulVec_injective ((romObjective_eq_zero_iff _ _ _).mp heq0 |>.trans
      ((romObjective_eq_zero_iff _ _ _).mp hzero).symm)
  · rintro rfl y; exact hzero.symm ▸ romObjective_nonneg BRed fRed y

theorem norm_sub_le_sqrt_romObjective {k : ℕ} (BRed : Matrix (Fin k) (Fin k) ℝ)
    (fRed yRed : Fin k → ℝ) :
    ‖BRed *ᵥ yRed - fRed‖ ≤ Real.sqrt (2 * romObjective BRed fRed yRed) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j; rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [show 2 * romObjective BRed fRed yRed = ∑ i : Fin k, (BRed *ᵥ yRed - fRed) i ^ 2 by
    rw [romObjective_def]; ring]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Coercivity bound controlling `‖yRed‖` via `romObjective BRed fRed yRed` when `BRed.PosDef`. -/
theorem norm_le_of_posDef_romObjective {k : ℕ} {BRed : Matrix (Fin k) (Fin k) ℝ}
    (hB : BRed.PosDef) (fRed yRed : Fin k → ℝ) :
    ‖yRed‖ ≤
      ‖BRed⁻¹.mulVecLin.toContinuousLinearMap‖ * Real.sqrt (2 * romObjective BRed fRed yRed) +
        ‖BRed⁻¹ *ᵥ fRed‖ := by
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := BRed⁻¹.mulVecLin.toContinuousLinearMap
  have hy : yRed = L (BRed *ᵥ yRed - fRed) + BRed⁻¹ *ᵥ fRed := by
    change yRed = BRed⁻¹ *ᵥ (BRed *ᵥ yRed - fRed) + BRed⁻¹ *ᵥ fRed
    rw [Matrix.mulVec_sub, sub_add_cancel, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul BRed hB.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have h1 : ‖yRed‖ ≤ ‖L (BRed *ᵥ yRed - fRed)‖ + ‖BRed⁻¹ *ᵥ fRed‖ :=
    (congrArg norm hy).trans_le (norm_add_le _ _)
  have h2 : ‖L (BRed *ᵥ yRed - fRed)‖ ≤ ‖L‖ * ‖BRed *ᵥ yRed - fRed‖ := L.le_opNorm _
  have h3 : ‖L‖ * ‖BRed *ᵥ yRed - fRed‖ ≤ ‖L‖ * Real.sqrt (2 * romObjective BRed fRed yRed) :=
    mul_le_mul_of_nonneg_left (norm_sub_le_sqrt_romObjective BRed fRed yRed) (norm_nonneg L)
  linarith

/-- **Weierstrass Existence of Constrained ROM Minimizers**: if `BRed.PosDef` and the feasible locus
`{yRed | P yRed = 0}` is closed and nonempty, `romObjective BRed fRed` attains a global minimum on
`{yRed | P yRed = 0}`. -/
theorem exists_constrained_minimizer_romObjective {k : ℕ} {β : Type*} [Zero β]
    {BRed : Matrix (Fin k) (Fin k) ℝ} (hB : BRed.PosDef) (fRed : Fin k → ℝ)
    {P : (Fin k → ℝ) → β} (hClosed : IsClosed {yRed | P yRed = 0})
    (hNonempty : {yRed | P yRed = 0}.Nonempty) :
    ∃ yStar : Fin k → ℝ, P yStar = 0 ∧
      ∀ yRed : Fin k → ℝ, P yRed = 0 →
        romObjective BRed fRed yStar ≤ romObjective BRed fRed yRed := by
  obtain ⟨y₀, hy₀⟩ := hNonempty
  let c₀ := romObjective BRed fRed y₀
  let S₀ : Set (Fin k → ℝ) := {yRed | P yRed = 0} ∩ {yRed | romObjective BRed fRed yRed ≤ c₀}
  have hS₀_ne : S₀.Nonempty := ⟨y₀, hy₀, le_refl c₀⟩
  have hS₀_closed : IsClosed S₀ :=
    hClosed.inter (isClosed_le (continuous_romObjective BRed fRed) continuous_const)
  let L : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := BRed⁻¹.mulVecLin.toContinuousLinearMap
  let R := ‖L‖ * Real.sqrt (2 * c₀) + ‖BRed⁻¹ *ᵥ fRed‖
  have hS₀_sub : S₀ ⊆ Metric.closedBall 0 R := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy2 : romObjective BRed fRed y ≤ c₀ := hy.2
    have hmul : ‖L‖ * Real.sqrt (2 * romObjective BRed fRed y) ≤ ‖L‖ * Real.sqrt (2 * c₀) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg L)
    have hcoer := norm_le_of_posDef_romObjective hB fRed y
    change ‖y‖ ≤ ‖L‖ * Real.sqrt (2 * c₀) + ‖BRed⁻¹ *ᵥ fRed‖; linarith
  have hS₀_compact : IsCompact S₀ :=
    Metric.isCompact_of_isClosed_isBounded hS₀_closed (Metric.isBounded_closedBall.subset hS₀_sub)
  obtain ⟨yStar, hyStar, hmin⟩ :=
    hS₀_compact.exists_isMinOn hS₀_ne (continuous_romObjective BRed fRed).continuousOn
  refine ⟨yStar, hyStar.1, fun y hy ↦ ?_⟩
  by_cases hle : romObjective BRed fRed y ≤ c₀
  · exact hmin ⟨hy, hle⟩
  · have hyStar_le : romObjective BRed fRed yStar ≤ c₀ := hyStar.2; linarith

/-- Constrained ROM minimizer existence specialized to `reducedNormalMatrix A Φ`. -/
theorem exists_constrained_minimizer_reducedNormalMatrix {nEq nFull k : ℕ} {β : Type*} [Zero β]
    {A : Matrix (Fin nEq) (Fin nFull) ℝ} {Φ : Matrix (Fin nFull) (Fin k) ℝ}
    (hPos : (reducedNormalMatrix A Φ).PosDef) (fRed : Fin k → ℝ)
    {P : (Fin k → ℝ) → β} (hClosed : IsClosed {yRed | P yRed = 0})
    (hNonempty : {yRed | P yRed = 0}.Nonempty) :
    ∃ yStar : Fin k → ℝ, P yStar = 0 ∧
      ∀ yRed : Fin k → ℝ, P yRed = 0 →
        romObjective (reducedNormalMatrix A Φ) fRed yStar ≤
          romObjective (reducedNormalMatrix A Φ) fRed yRed :=
  exists_constrained_minimizer_romObjective hPos fRed hClosed hNonempty

/-- Constrained ROM minimizer existence for continuous full-space constraints via
`projectedConstraint Φ h`. -/
theorem exists_constrained_minimizer_projectedConstraint {nEq nFull k : ℕ}
    {A : Matrix (Fin nEq) (Fin nFull) ℝ} {Φ : Matrix (Fin nFull) (Fin k) ℝ}
    (hPos : (reducedNormalMatrix A Φ).PosDef) (fRed : Fin k → ℝ)
    {h : (Fin nFull → ℝ) → (Fin nFull → ℝ)} (hCont : Continuous h)
    (hFeas : ∃ y₀ : Fin k → ℝ, projectedConstraint Φ h y₀ = 0) :
    ∃ yStar : Fin k → ℝ, projectedConstraint Φ h yStar = 0 ∧
      ∀ yRed : Fin k → ℝ, projectedConstraint Φ h yRed = 0 →
        romObjective (reducedNormalMatrix A Φ) fRed yStar ≤
          romObjective (reducedNormalMatrix A Φ) fRed yRed := by
  let L₁ : (Fin k → ℝ) →L[ℝ] (Fin nFull → ℝ) := Φ.mulVecLin.toContinuousLinearMap
  let L₂ : (Fin nFull → ℝ) →L[ℝ] (Fin k → ℝ) := Φᵀ.mulVecLin.toContinuousLinearMap
  exact exists_constrained_minimizer_reducedNormalMatrix hPos fRed
    (isClosed_singleton.preimage (L₂.continuous.comp (hCont.comp L₁.continuous))) hFeas

end PetrovGalerkinRom

/-! ### 6. Non-Degenerate Intended-Domain Benchmark Witness (`O = 2, S = 1, nGrid = 2`) -/

section BenchmarkWitness

/-- Two-observable family (`O = 2`, `nGrid = 2`) for a discretized steady quadratic conservation
equation: `g_0(u) = u` and `g_1(u)_x = u_x^2 - 7 u_x`. -/
def benchmarkObs : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun l u x ↦ if l = 0 then u x else (u x) ^ 2 - 7 * u x

/-- Algebraic closure map `y_1 = y_0^2 - 7 y_0` from the `S = 1` primary observable `y_0`. -/
def benchmarkFCons : Fin (2 - 1) → (Fin 1 → Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun _ yPrim x ↦ (yPrim 0 x) ^ 2 - 7 * yPrim 0 x

/-- Discretized `2 × 4` finite-volume operator coupling grid differences of `y_0` with `y_1`. -/
def benchmarkMatrixA : Matrix (Fin 2) (Fin (2 * 2)) ℝ := !![1, 0, 1, 0; -1, 1, 0, 1]

/-- Transformed right-hand-side vector `f = ![72, 148]` (`b_a = ![-72, -148]`). -/
def benchmarkRhs : Fin 2 → ℝ := ![72, 148]

/-- Discretized nonlinear full-order operator `N(u)` on `Fin 2 → ℝ`. -/
def benchmarkFom (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 0 + ((u 0) ^ 2 - 7 * u 0) - 72, -u 0 + u 1 + ((u 1) ^ 2 - 7 * u 1) - 148]

/-- Non-constant ground-truth state `u⋆ = ![12, 16]`. -/
def benchmarkState : Fin 2 → ℝ := ![12, 16]

/-- Two-snapshot training matrix for `y_0` with ground-truth first column `![12, 16]`. -/
def benchmarkSnapshots₀ : Matrix (Fin 2) (Fin 2) ℝ := !![12, -4; 16, 3]

/-- Two-snapshot training matrix for `y_1` with ground-truth first column `![60, 144]`. -/
def benchmarkSnapshots₁ : Matrix (Fin 2) (Fin 2) ℝ := !![60, -12; 144, 5]

/-- Exact ordered thin SVD of `benchmarkSnapshots₀` with `3-4-5` Givens left singular vectors. -/
noncomputable def benchmarkSVD₀ : Matrix.CompactSVD 2 2 2 where
  U := !![(3 : ℝ) / 5, -((4 : ℝ) / 5); (4 : ℝ) / 5, (3 : ℝ) / 5]
  s := ![20, 5]
  V := 1

/-- Exact ordered thin SVD of `benchmarkSnapshots₁` with `5-12-13` Givens left singular vectors. -/
noncomputable def benchmarkSVD₁ : Matrix.CompactSVD 2 2 2 where
  U := !![(5 : ℝ) / 13, -((12 : ℝ) / 13); (12 : ℝ) / 13, (5 : ℝ) / 13]
  s := ![156, 13]
  V := 1

/-- Uniform `1`-mode-per-observable retention schedule (`K = 2 < 4`). -/
abbrev benchmarkModeCounts : Fin 2 → ℕ := fun _ ↦ 1

/-- Per-observable truncated POD bases extracted from `benchmarkSVD₀` and `benchmarkSVD₁`. -/
noncomputable def benchmarkPodFamily (i : Fin 2) :
    Matrix (Fin 2) (Fin (benchmarkModeCounts i)) ℝ :=
  if i = 0 then extractPodBasis benchmarkSVD₀ (Nat.one_le_of_lt (Nat.zero_lt_succ 1))
  else extractPodBasis benchmarkSVD₁ (Nat.one_le_of_lt (Nat.zero_lt_succ 1))

/-- Flattened `4 × 2` block-diagonal POD basis `Φ = blkdiag(Φ_0, Φ_1)`. -/
noncomputable def benchmarkBlockBasis :
    Matrix (Fin (2 * 2)) (Fin (∑ i : Fin 2, benchmarkModeCounts i)) ℝ :=
  podBlockBasis benchmarkPodFamily

/-- Exact reduced observable coordinate `ỹ⋆` corresponding to `benchmarkState`. -/
noncomputable def benchmarkReducedSol : Fin (∑ i : Fin 2, benchmarkModeCounts i) → ℝ :=
  modeVecEquiv benchmarkModeCounts (fun i _ ↦ if i = 0 then 20 else 156)

/-- Joint non-vacuity and intended-domain verification of all Koopman lifting, closure, thin-SVD
POD, block-diagonal basis, Petrov–Galerkin, and constrained ROM theorems on
`(O, S, nGrid) = (2, 1, 2)`. -/
theorem benchmark_joint_verification :
    (∀ u, benchmarkFom u = benchmarkMatrixA *ᵥ liftObservables benchmarkObs u - benchmarkRhs) ∧
    benchmarkFom benchmarkState = 0 ∧
    (∀ u, closureResidual (by decide : 1 ≤ 2) benchmarkFCons (fun l ↦ benchmarkObs l u) = 0) ∧
    benchmarkSVD₀.IsOrderedThinSVD benchmarkSnapshots₀ ∧
    benchmarkSVD₁.IsOrderedThinSVD benchmarkSnapshots₁ ∧
    singularValueFraction benchmarkSVD₀.s 1 <
      ReducedOrder.podEnergyRatio (fun j ↦ benchmarkSVD₀.s j ^ 2) 1 ∧
    benchmarkBlockBasis.IsOrthonormalCols ∧
    benchmarkBlockBasis.rank = 2 ∧
    (reducedNormalMatrix benchmarkMatrixA benchmarkBlockBasis).PosDef ∧
    reducedNormalMatrix benchmarkMatrixA benchmarkBlockBasis *ᵥ benchmarkReducedSol =
      reducedRhs benchmarkMatrixA benchmarkBlockBasis benchmarkRhs ∧
    romObjective (reducedNormalMatrix benchmarkMatrixA benchmarkBlockBasis)
      (reducedRhs benchmarkMatrixA benchmarkBlockBasis benchmarkRhs) benchmarkReducedSol = 0 ∧
    projectedConstraint benchmarkBlockBasis
      (liftedClosureMap (by decide : 1 ≤ 2) benchmarkFCons) benchmarkReducedSol = 0 := by
  have hp00 : (0 : Fin (2 * 2)) = finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) := by decide
  have hp01 : (1 : Fin (2 * 2)) = finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) := by decide
  have hp10 : (2 : Fin (2 * 2)) = finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) := by decide
  have hp11 : (3 : Fin (2 * 2)) = finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) := by decide
  have hLift : ∀ u,
      benchmarkFom u = benchmarkMatrixA *ᵥ liftObservables benchmarkObs u - benchmarkRhs := by
    intro u; ext i
    have hv : liftObservables benchmarkObs u =
        ![u 0, u 1, (u 0) ^ 2 - 7 * u 0, (u 1) ^ 2 - 7 * u 1] := by
      ext p; fin_cases p
      · change liftObservables benchmarkObs u 0 = _; rw [hp00]; simp [benchmarkObs]
      · change liftObservables benchmarkObs u 1 = _; rw [hp01]; simp [benchmarkObs]
      · change liftObservables benchmarkObs u 2 = _; rw [hp10]; simp [benchmarkObs]
      · change liftObservables benchmarkObs u 3 = _; rw [hp11]; simp [benchmarkObs]
    rw [hv]; fin_cases i <;> simp [benchmarkFom, benchmarkMatrixA, benchmarkRhs]; ring
  have hFomZero : benchmarkFom benchmarkState = 0 := by
    ext i; fin_cases i <;> simp [benchmarkFom, benchmarkState] <;> norm_num
  have hCons : ∀ u,
      closureResidual (by decide : 1 ≤ 2) benchmarkFCons (fun l ↦ benchmarkObs l u) = 0 := by
    intro u; ext i x; fin_cases i; simp [closureResidual, benchmarkFCons, benchmarkObs]
  have hSVD₀ : benchmarkSVD₀.IsOrderedThinSVD benchmarkSnapshots₀ := by
    refine ⟨⟨?_, Matrix.isOrthonormalCols_one, ?_, ?_⟩, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [benchmarkSVD₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · intro i; fin_cases i <;> simp [benchmarkSVD₀]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [benchmarkSnapshots₀, benchmarkSVD₀, Matrix.CompactSVD.eval_apply,
          Matrix.one_apply] <;> norm_num
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [benchmarkSVD₀]; norm_num
  have hSVD₁ : benchmarkSVD₁.IsOrderedThinSVD benchmarkSnapshots₁ := by
    refine ⟨⟨?_, Matrix.isOrthonormalCols_one, ?_, ?_⟩, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [benchmarkSVD₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · intro i; fin_cases i <;> simp [benchmarkSVD₁]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [benchmarkSnapshots₁, benchmarkSVD₁, Matrix.CompactSVD.eval_apply,
          Matrix.one_apply] <;> norm_num
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [benchmarkSVD₁]; norm_num
  have hFracLt : singularValueFraction benchmarkSVD₀.s 1 <
      ReducedOrder.podEnergyRatio (fun j ↦ benchmarkSVD₀.s j ^ 2) 1 := by
    have hflt : Finset.univ.filter (fun j : Fin 2 ↦ j.1 < 1) = ({0} : Finset (Fin 2)) := by decide
    rw [singularValueFraction_def, ReducedOrder.podEnergyRatio_def,
      ReducedOrder.podCapturedEnergy_def, ReducedOrder.podTotalEnergy_def, hflt]
    simp only [Finset.sum_singleton, Fin.sum_univ_two, benchmarkSVD₀]; norm_num
  have hFamOrtho : ∀ i : Fin 2, (benchmarkPodFamily i).IsOrthonormalCols := by
    intro i; fin_cases i
    · simpa [benchmarkPodFamily] using
        isOrthonormalCols_extractPodBasis hSVD₀.1 (Nat.one_le_of_lt (Nat.zero_lt_succ 1))
    · simpa [benchmarkPodFamily] using
        isOrthonormalCols_extractPodBasis hSVD₁.1 (Nat.one_le_of_lt (Nat.zero_lt_succ 1))
  have hBlockOrtho : benchmarkBlockBasis.IsOrthonormalCols :=
    isOrthonormalCols_podBlockBasis hFamOrtho
  have hBlockRank : benchmarkBlockBasis.rank = 2 :=
    (rank_podBlockBasis hFamOrtho).trans (by decide)
  have hReconstruct : benchmarkBlockBasis *ᵥ benchmarkReducedSol =
      liftObservables benchmarkObs benchmarkState := by
    rw [benchmarkBlockBasis, benchmarkReducedSol, podBlockBasis_mulVec_modeVecEquiv,
      liftObservables_eq_blockVecEquiv]
    congr 1; ext i x; fin_cases i <;> fin_cases x <;>
      simp [benchmarkPodFamily, extractPodBasis, benchmarkSVD₀, benchmarkSVD₁,
        benchmarkObs, benchmarkState, Matrix.mulVec, dotProduct] <;> norm_num
  have hPosDef : (reducedNormalMatrix benchmarkMatrixA benchmarkBlockBasis).PosDef := by
    rw [posDef_reducedNormalMatrix_iff]
    intro x y hxy
    let d := (modeVecEquiv benchmarkModeCounts).symm (x - y)
    have hsub : benchmarkMatrixA *ᵥ (benchmarkBlockBasis *ᵥ modeVecEquiv benchmarkModeCounts d) =
        0 := by
      rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self]
    have hvec : benchmarkBlockBasis *ᵥ modeVecEquiv benchmarkModeCounts d =
        ![((3 : ℝ) / 5) * d 0 0, ((4 : ℝ) / 5) * d 0 0,
          ((5 : ℝ) / 13) * d 1 0, ((12 : ℝ) / 13) * d 1 0] := by
      rw [benchmarkBlockBasis, podBlockBasis_mulVec_modeVecEquiv]
      ext p; fin_cases p
      · change blockVecEquiv 2 2 _ 0 = _; rw [hp00, blockVecEquiv_finProdFinEquiv]
        simp [benchmarkPodFamily, extractPodBasis, benchmarkSVD₀, Matrix.mulVec, dotProduct]
      · change blockVecEquiv 2 2 _ 1 = _; rw [hp01, blockVecEquiv_finProdFinEquiv]
        simp [benchmarkPodFamily, extractPodBasis, benchmarkSVD₀, Matrix.mulVec, dotProduct]
      · change blockVecEquiv 2 2 _ 2 = _; rw [hp10, blockVecEquiv_finProdFinEquiv]
        simp [benchmarkPodFamily, extractPodBasis, benchmarkSVD₁, Matrix.mulVec, dotProduct]
      · change blockVecEquiv 2 2 _ 3 = _; rw [hp11, blockVecEquiv_finProdFinEquiv]
        simp [benchmarkPodFamily, extractPodBasis, benchmarkSVD₁, Matrix.mulVec, dotProduct]
    rw [hvec] at hsub
    have h0 := congrFun hsub 0; have h1 := congrFun hsub 1
    simp [benchmarkMatrixA] at h0 h1
    have hd0 : d 0 0 = 0 := by linarith
    have hd1 : d 1 0 = 0 := by linarith
    have hd_zero : d = 0 := by
      ext i j; fin_cases i <;> fin_cases j
      · exact hd0
      · exact hd1
    exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp hd_zero)
  have hAy : benchmarkMatrixA *ᵥ (benchmarkBlockBasis *ᵥ benchmarkReducedSol) = benchmarkRhs :=
    (fom_eq_zero_iff_transformed (hLift benchmarkState)).mp hFomZero |> (hReconstruct.symm ▸ ·)
  have hRomEq : reducedNormalMatrix benchmarkMatrixA benchmarkBlockBasis *ᵥ benchmarkReducedSol =
      reducedRhs benchmarkMatrixA benchmarkBlockBasis benchmarkRhs := by
    obtain ⟨h12, h23⟩ := petrovGalerkin_iff_galerkin_normal_iff_rom
      benchmarkMatrixA benchmarkBlockBasis benchmarkRhs benchmarkReducedSol
    rw [← h23, ← h12, hAy, sub_self, Matrix.mulVec_zero]
  have hObjZero : romObjective (reducedNormalMatrix benchmarkMatrixA benchmarkBlockBasis)
      (reducedRhs benchmarkMatrixA benchmarkBlockBasis benchmarkRhs) benchmarkReducedSol = 0 :=
    (romObjective_eq_zero_iff _ _ _).mpr hRomEq
  have hProjCons : projectedConstraint benchmarkBlockBasis
      (liftedClosureMap (by decide : 1 ≤ 2) benchmarkFCons) benchmarkReducedSol = 0 := by
    rw [projectedConstraint_def, hReconstruct]
    have hMapZero : liftedClosureMap (by decide : 1 ≤ 2) benchmarkFCons
        (liftObservables benchmarkObs benchmarkState) = 0 := by
      rw [liftedClosureMap_eq_zero_iff, blockVecEquiv_symm_liftObservables]
      exact hCons benchmarkState
    rw [hMapZero, Matrix.mulVec_zero]
  exact ⟨hLift, hFomZero, hCons, hSVD₀, hSVD₁, hFracLt, hBlockOrtho, hBlockRank, hPosDef,
    hRomEq, hObjZero, hProjCons⟩

end BenchmarkWitness

end Papers.arxiv_1811_05765
