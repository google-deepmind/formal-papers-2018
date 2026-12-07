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

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_1811_05765.CompressibleEuler
public import Papers.arxiv_1811_05765.KoopmanRom
public import TauCeti.Geometry.Manifold.Instances.PositiveDefiniteMatrix

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow

/-!
# Manifold Interpolation of Symmetric Positive Definite Reduced-Order Operators

This module formalizes under standard Lean axioms the Riemannian tangent-space interpolation of
parametric reduced normal-equation matrices $\tilde{\mathbf{B}}(\boldsymbol{\theta})$ on the cone of
symmetric positive definite (SPD) matrices, together with sharp subspace characterizations for
$\tilde{\mathbf{B}} = \mathbf{\Phi}^\top \mathbf{A}^\top \mathbf{A} \mathbf{\Phi}$, the smooth
anchored exponential/logarithmic chart diffeomorphism, the bridge to affine-invariant geodesics and
the trace Riemannian metric, multivariate tensor-product Lagrange reduced-order operator
interpolation, and concrete counterexamples for both source discrepancies in Section II.B.

## Main declarations

* **Sharp SPD subspace characterization and 2D compressible Euler witnesses**:
  `posDef_reducedNormalMatrix_iff_disjoint_ker_range`,
  `posDef_reducedNormalMatrix_iff_of_isOrthonormalCols`,
  `le_rank_of_posDef_reducedNormalMatrix`,
  `rank_eq_and_le_rank_of_posDef_reducedNormalMatrix`,
  `eulerSingularPodBasisFin2`, `not_posDef_reducedNormalMatrix_eulerFin2`,
  `eulerPosDefPodBasisFin2`, `posDef_reducedNormalMatrix_eulerFin2`,
  `eulerSingularPodBasisAllActive`, `not_posDef_reducedNormalMatrix_eulerAllActive`,
  `eulerPosDefPodBasisAllActive`, `posDef_reducedNormalMatrix_eulerAllActive`.
* **Affine-invariant functional calculus, printed-exponential cancellation, and repaired charts**:
  `spdFunctionalMap`, `isHermitian_spdFunctionalMap`, `isSymm_spdFunctionalMap`,
  `spdFunctionalMap_one_left`, `spdFunctionalMap_self`,
  `spdExpPrinted`, `spdExpPrinted_eq_exp`, `erratumAnchorFin2`,
  `spdExpPrinted_zero_ne_erratumAnchorFin2`, `spdExpPrinted_spdLog_self_ne_erratumAnchorFin2`,
  `spdExp`, `spdLog`, `spdLog_eq_spdFunctionalMap`, `isHermitian_spdLog`, `isSymm_spdLog`,
  `posDef_spdExp`, `posDef_spdExp_of_isSymm`, `spdLog_self`, `spdExp_zero`,
  `spdExp_spdLog`, `spdLog_spdExp`, `spdLog_spdExp_of_isSymm`.
* **Global smooth manifold diffeomorphism and affine-invariant geodesic bridge**:
  `spdExpDiffeomorph`, `coe_spdExpDiffeomorph_apply`, `coe_spdExpDiffeomorph_symm_apply`,
  `coe_geodesic_eq_spdExp_smul_spdLog`, `deriv_geodesic_zero_eq_spdLog`,
  `traceMetric_spdLog_eq_dist_sq`, `dist_eq_sqrt_traceMetric_spdLog`.
* **Nearest-snapshot anchor selection, multivariate Lagrange ROM interpolation, and Euclidean
  failure**: `standardizedParamDistSq`, `standardizedParamDist`, `IsNearestParamSnapshot`,
  `exists_isNearestParamSnapshot`, `spdTangentInterpolate`, `posDef_spdTangentInterpolate`,
  `spdTangentInterpolatePosDef`, `multivarGridNode`, `multivarLagrangeBasis`,
  `secondOrderLagrangeBasis`, `multivarLagrangeBasis_gridNode`, `sum_multivarLagrangeBasis`,
  `spdMultivarLagrangeMatrix`, `spdMultivarLagrangeRhs`, `spdMultivarLagrangeRom`,
  `posDef_spdMultivarLagrangeMatrix`, `spdMultivarLagrangeRom_gridNode`,
  `exists_constrained_minimizer_spdMultivarLagrangeRom`,
  `directLagrangeInterpolateFin2`, `not_posSemidef_directLagrangeInterpolateFin2`,
  `direct_lagrange_fails_while_tangent_preserves_posDef`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1811.05765v2`), Subsection II.B
(, lines 203–248), Figure  (lines 208–218), and
Section IV (line 479):
* Lines 205–207 (standardized Euclidean nearest-snapshot anchor selection and tangent-plane
  interpolation workflow): `standardizedParamDist`, `IsNearestParamSnapshot`,
  `exists_isNearestParamSnapshot`, `spdTangentInterpolate`.
* Figure  and line 240 (failure of direct element-wise second-order Lagrange
  interpolation on $\mathrm{SPD}(k)$ versus unconditional SPD retention via tangent-space
  interpolation): `multivarLagrangeBasis`, `secondOrderLagrangeBasis`, `spdMultivarLagrangeRom`,
  `direct_lagrange_fails_while_tangent_preserves_posDef`.
* Lines 221–222 (positive definiteness of $\tilde{\mathbf{B}} = \mathbf{\Phi}^\top \mathbf{A}^\top
  \mathbf{A} \mathbf{\Phi}$): `posDef_reducedNormalMatrix_iff_disjoint_ker_range`,
  `posDef_reducedNormalMatrix_iff_of_isOrthonormalCols`, `not_posDef_reducedNormalMatrix_eulerFin2`,
  `not_posDef_reducedNormalMatrix_eulerAllActive`, `posDef_reducedNormalMatrix_eulerFin2`.
* Equations `\eqref{e:SPD_f}`, `\eqref{e:ExpSPD}`, `\eqref{e:LogSPD}` (lines 223–239):
  `spdFunctionalMap`, `spdExpPrinted`, `spdExp`, `spdLog`, `spdExpDiffeomorph`,
  `coe_geodesic_eq_spdExp_smul_spdLog`, `traceMetric_spdLog_eq_dist_sq`.

## Formalization Notes

Two mathematical discrepancies in `arXiv:1811.05765v2`, Subsection II.B,
are documented with counterexamples on the paper's carriers and repaired statements:
1. **Lines 221–222 (rank condition for SPD reduced normal matrices)**: The text states that
   multiplying the positive semidefinite matrix $\mathbf{A}^\top \mathbf{A}$ by an orthonormal
   matrix $\mathbf{\Phi}$ of rank $k < \mathrm{rank}(\mathbf{A})$ ensures that
   $\tilde{\mathbf{B}} = \mathbf{\Phi}^\top \mathbf{A}^\top \mathbf{A} \mathbf{\Phi}$ is symmetric
   positive definite. Because the lifted operator $\mathbf{A} \in \mathbb{R}^{4N \times 8N}$ is
   underdetermined ($\dim \ker \mathbf{A} \ge 4N$), $\mathrm{range}(\mathbf{\Phi})$ can intersect
   $\ker(\mathbf{A})$ nontrivially even when $\mathbf{\Phi} = \mathrm{blkdiag}(\Phi_1, \dots,
   \Phi_8)$ has orthonormal blocks and $0 < k < \mathrm{rank}(\mathbf{A})$ (see
   `not_posDef_reducedNormalMatrix_eulerFin2` and `not_posDef_reducedNormalMatrix_eulerAllActive`).
   The exact criterion for orthonormal $\mathbf{\Phi}$ is
   $\ker(\mathbf{A}) \cap \mathrm{range}(\mathbf{\Phi}) = \{0\}$
   (`posDef_reducedNormalMatrix_iff_of_isOrthonormalCols`), realized on the positive companion
   witnesses `posDef_reducedNormalMatrix_eulerFin2` and `posDef_reducedNormalMatrix_eulerAllActive`.
2. **Line 230, Equation `\eqref{e:ExpSPD}` (parenthesization of the SPD exponential map)**:
   Equation (13) prints $\mathbf{Exp}_{\tilde{\mathbf{B}}_0} \tilde{\mathbf{B}} =
   \tilde{\mathbf{B}}_0^{1/2}(\tilde{\mathbf{B}}_0^{-1/2} \exp(\tilde{\mathbf{B}}')
   \tilde{\mathbf{B}}_0^{-1/2})\tilde{\mathbf{B}}_0^{1/2}$ with the conjugation factors outside
   $\exp(\cdot)$ (and with $\tilde{\mathbf{B}}, \tilde{\mathbf{B}}'$ swapped on the left-hand sides
   of Equations (13)–(14)). By associativity, the outer and inner factors cancel identically to
   $\exp(\tilde{\mathbf{B}}')$ (`spdExpPrinted_eq_exp`), failing both $\mathrm{Exp}_{B_0}(0) = B_0$
   and $\mathrm{Exp}_{B_0}(\mathrm{Log}_{B_0}(B_0)) = B_0$ at $B_0 = 2 I_2$
   (`spdExpPrinted_zero_ne_erratumAnchorFin2`, `spdExpPrinted_spdLog_self_ne_erratumAnchorFin2`).
   Placing the whitened tangent matrix inside the exponential (`spdExp`) restores exact mutual
   inverses with `spdLog` (`spdExp_spdLog`, `spdLog_spdExp`) and defines a global smooth
   diffeomorphism (`spdExpDiffeomorph`).
-/

@[expose] public section

open TopologicalSpace
open scoped BigOperators ContDiff Manifold Matrix MatrixOrder

noncomputable section

namespace Papers.arxiv_1811_05765

/-! ### 1. Subspace Criterion for Reduced Normal-Matrix Positive Definiteness and Euler Witnesses -/

section ReducedNormalSpd

/-- Exact subspace characterization of positive definiteness for `reducedNormalMatrix A Φ`:
`Φᵀ (Aᵀ A) Φ` is symmetric positive definite if and only if `ker A` and `range Φ` have trivial
intersection and `Φ.mulVec` is injective. -/
theorem posDef_reducedNormalMatrix_iff_disjoint_ker_range {nEq nFull k : ℕ}
    (A : Matrix (Fin nEq) (Fin nFull) ℝ) (Φ : Matrix (Fin nFull) (Fin k) ℝ) :
    (reducedNormalMatrix A Φ).PosDef ↔
      Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.range Φ.mulVecLin) ∧
        Function.Injective Φ.mulVec := by
  rw [posDef_reducedNormalMatrix_iff, Submodule.disjoint_def]
  constructor
  · intro hinj
    refine ⟨fun w hwKer hwRange ↦ ?_, fun x y hxy ↦ hinj ?_⟩
    · rcases LinearMap.mem_range.mp hwRange with ⟨z, rfl⟩
      have hz0 : (A * Φ) *ᵥ z = (A * Φ) *ᵥ 0 := by
        rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec]
        exact LinearMap.mem_ker.mp hwKer
      rw [hinj hz0, map_zero]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  · rintro ⟨hDisj, hΦinj⟩ x y hxy
    have hker : Φ.mulVecLin (x - y) ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hxy, sub_self]
    have hzero : Φ *ᵥ (x - y) = Φ *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      exact hDisj (Φ.mulVecLin (x - y)) hker (LinearMap.mem_range_self Φ.mulVecLin (x - y))
    exact sub_eq_zero.mp (hΦinj hzero)

/-- For any trial basis `Φ` with orthonormal columns, `reducedNormalMatrix A Φ` is positive
definite if and only if `ker A` and `range Φ` intersect trivially. -/
theorem posDef_reducedNormalMatrix_iff_of_isOrthonormalCols {nEq nFull k : ℕ}
    (A : Matrix (Fin nEq) (Fin nFull) ℝ) {Φ : Matrix (Fin nFull) (Fin k) ℝ}
    (hΦ : Φ.IsOrthonormalCols) :
    (reducedNormalMatrix A Φ).PosDef ↔
      Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.range Φ.mulVecLin) := by
  rw [posDef_reducedNormalMatrix_iff_disjoint_ker_range, and_iff_left hΦ.mulVec_injective]

/-- Positive definiteness of `reducedNormalMatrix A Φ` implies that the reduced dimension `k`
does not exceed `A.rank`. -/
theorem le_rank_of_posDef_reducedNormalMatrix {nEq nFull k : ℕ}
    {A : Matrix (Fin nEq) (Fin nFull) ℝ} {Φ : Matrix (Fin nFull) (Fin k) ℝ}
    (hPos : (reducedNormalMatrix A Φ).PosDef) :
    k ≤ A.rank := by
  have hrk : (reducedNormalMatrix A Φ).rank = k := by
    simpa using Matrix.rank_of_det_ne_zero hPos.det_pos.ne'
  calc
    k = (reducedNormalMatrix A Φ).rank := hrk.symm
    _ = ((A * Φ)ᵀ * (A * Φ)).rank := by rw [reducedNormalMatrix_eq_transpose_mul_self]
    _ ≤ (A * Φ).rank := Matrix.rank_mul_le_right (A * Φ)ᵀ (A * Φ)
    _ ≤ A.rank := Matrix.rank_mul_le_left A Φ

/-- When `Φ` has orthonormal columns and `reducedNormalMatrix A Φ` is positive definite, `Φ` has
full column rank `k` and `k ≤ A.rank`. -/
theorem rank_eq_and_le_rank_of_posDef_reducedNormalMatrix {nEq nFull k : ℕ}
    {A : Matrix (Fin nEq) (Fin nFull) ℝ} {Φ : Matrix (Fin nFull) (Fin k) ℝ}
    (hPos : (reducedNormalMatrix A Φ).PosDef) (hΦ : Φ.IsOrthonormalCols) :
    Φ.rank = k ∧ k ≤ A.rank :=
  ⟨hΦ.rank_eq, le_rank_of_posDef_reducedNormalMatrix hPos⟩

private lemma eulerDiscreteMatrix_mulVec_blockVecEquiv {nGrid : ℕ}
    (Gx Gy : Matrix (Fin nGrid) (Fin nGrid) ℝ) (y : Fin 8 → Fin nGrid → ℝ)
    (r : Fin 4) (x : Fin nGrid) :
    (eulerDiscreteMatrix Gx Gy *ᵥ blockVecEquiv 8 nGrid y) (finProdFinEquiv (r, x)) =
      match r.val with
      | 0 => (Gx *ᵥ y 0) x + (Gy *ᵥ y 1) x
      | 1 => (Gy *ᵥ y 2) x + (Gx *ᵥ y 3) x + (Gx *ᵥ y 4) x
      | 2 => (Gx *ᵥ y 2) x + (Gy *ᵥ y 3) x + (Gy *ᵥ y 5) x
      | _ => (Gx *ᵥ y 6) x + (Gy *ᵥ y 7) x := by
  rw [eulerDiscreteMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_symm, finProdFinEquiv.symm_apply_apply]
  have hcomp :
      (blockVecEquiv 8 nGrid y ∘ ⇑finProdFinEquiv) = fun p : Fin 8 × Fin nGrid ↦ y p.1 p.2 := by
    ext ⟨c, j⟩
    exact blockVecEquiv_finProdFinEquiv 8 nGrid y c j
  rw [hcomp]
  exact eulerBlockMatrix_mulVec Gx Gy (fun p ↦ y p.1 p.2) r x

/-- Mode-count schedule `[0, 0, 0, 1, 1, 1, 0, 0]` activating the pressure (`p`, index `3`) and
normal momentum-flux (`ρ u²`, `ρ v²`, indices `4` and `5`) observables with `3` total modes. -/
def eulerErratumModeCountsFin2 : Fin 8 → ℕ := ![0, 0, 0, 1, 1, 1, 0, 0]

/-- Per-observable orthonormal POD blocks on a `2`-cell mesh placing `[1, 0]ᵀ` on `p`, `ρ u²`,
and `ρ v²`, so `p = e₀, ρ u² = -e₀, ρ v² = -e₀` lies in `ker(eulerDiscreteMatrix 1 1)`. -/
def eulerSingularBlocksFin2 (i : Fin 8) :
    Matrix (Fin 2) (Fin (eulerErratumModeCountsFin2 i)) ℝ :=
  Matrix.of fun x _ ↦ if x = 0 then 1 else 0

/-- Block-diagonal POD trial basis `blkdiag(Φ_0, …, Φ_7)` on `nGrid = 2` built from
`eulerSingularBlocksFin2`. -/
def eulerSingularPodBasisFin2 :
    Matrix (Fin (8 * 2)) (Fin (∑ i : Fin 8, eulerErratumModeCountsFin2 i)) ℝ :=
  podBlockBasis eulerSingularBlocksFin2

private lemma mulVec_eq_zero_of_modeCount_zero {nGrid m : ℕ} (h : m = 0)
    (Φ : Matrix (Fin nGrid) (Fin m) ℝ) (v : Fin m → ℝ) : Φ *ᵥ v = 0 := by
  subst h; ext x
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j

private lemma mulVec_apply_of_modeCount_one {nGrid m : ℕ} (hm : m = 1)
    (Φ : Matrix (Fin nGrid) (Fin m) ℝ) (v : Fin m → ℝ) (x : Fin nGrid) :
    (Φ *ᵥ v) x = Φ x ⟨0, by omega⟩ * v ⟨0, by omega⟩ := by
  subst hm; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]; rfl

/-- Orthonormality of every block in `eulerSingularBlocksFin2`. -/
theorem isOrthonormalCols_eulerSingularBlocksFin2 (i : Fin 8) :
    (eulerSingularBlocksFin2 i).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  fin_cases i <;> ext a b <;> fin_cases a <;>
    (fin_cases b; simp [eulerSingularBlocksFin2, Matrix.mul_apply])

/-- Counterexample on `nGrid = 2` with invertible discrete gradients `Gx = 1`, `Gy = 1`:
`eulerSingularPodBasisFin2` has orthonormal columns and strictly positive rank `3 < 8 = A.rank`,
yet `reducedNormalMatrix (eulerDiscreteMatrix 1 1) eulerSingularPodBasisFin2` is not `PosDef`. -/
theorem not_posDef_reducedNormalMatrix_eulerFin2 :
    (∀ i, (eulerSingularBlocksFin2 i).IsOrthonormalCols) ∧
    eulerSingularPodBasisFin2.IsOrthonormalCols ∧
    (0 < eulerSingularPodBasisFin2.rank ∧
      eulerSingularPodBasisFin2.rank <
        (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).rank) ∧
    ¬ (reducedNormalMatrix (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        eulerSingularPodBasisFin2).PosDef := by
  have hBlocks := isOrthonormalCols_eulerSingularBlocksFin2
  have hOrtho := isOrthonormalCols_podBlockBasis hBlocks
  have hRankPod : eulerSingularPodBasisFin2.rank = 3 :=
    (rank_podBlockBasis hBlocks).trans (by decide)
  have hRankEuler : (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).rank = 8 :=
    rank_eulerDiscreteMatrix_of_isUnit_left isUnit_one 1
  refine ⟨hBlocks, hOrtho, ⟨by omega, by omega⟩, ?_⟩
  rw [posDef_reducedNormalMatrix_iff]
  intro hinj
  let yRed : ∀ i : Fin 8, Fin (eulerErratumModeCountsFin2 i) → ℝ := fun i _ ↦
    if i.val = 3 then 1 else if i.val = 4 ∨ i.val = 5 then -1 else 0
  let z := modeVecEquiv eulerErratumModeCountsFin2 yRed
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have h3 : modeVecEquiv eulerErratumModeCountsFin2 yRed
        (sigmaModeEquiv eulerErratumModeCountsFin2 ⟨3, ⟨0, by decide⟩⟩) = 0 := congrFun hz0 _
    rw [modeVecEquiv_sigmaModeEquiv] at h3
    norm_num [yRed] at h3
  have hAz :
      (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 *
          eulerSingularPodBasisFin2) *ᵥ z =
        (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 *
          eulerSingularPodBasisFin2) *ᵥ 0 := by
    rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec]
    change eulerDiscreteMatrix 1 1 *ᵥ (podBlockBasis eulerSingularBlocksFin2 *ᵥ
      modeVecEquiv eulerErratumModeCountsFin2 yRed) = 0
    rw [podBlockBasis_mulVec_modeVecEquiv]
    have hzBlk (i : Fin 8) (hi : eulerErratumModeCountsFin2 i = 0) :
        eulerSingularBlocksFin2 i *ᵥ yRed i = 0 :=
      mulVec_eq_zero_of_modeCount_zero hi _ _
    have h1Blk (i : Fin 8) (hi : eulerErratumModeCountsFin2 i = 1) (x : Fin 2) :
        (eulerSingularBlocksFin2 i *ᵥ yRed i) x =
          eulerSingularBlocksFin2 i x ⟨0, by omega⟩ * yRed i ⟨0, by omega⟩ :=
      mulVec_apply_of_modeCount_one hi _ _ x
    ext p
    obtain ⟨⟨r, x⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [eulerDiscreteMatrix_mulVec_blockVecEquiv, Pi.zero_apply]
    fin_cases r
    · simp only [Matrix.one_mulVec, hzBlk 0 rfl, hzBlk 1 rfl, Pi.zero_apply, add_zero]
    · simp only [Matrix.one_mulVec, hzBlk 2 rfl, h1Blk 3 rfl, h1Blk 4 rfl, Pi.zero_apply]
      fin_cases x <;> simp [eulerSingularBlocksFin2, yRed]
    · simp only [Matrix.one_mulVec, hzBlk 2 rfl, h1Blk 3 rfl, h1Blk 5 rfl, Pi.zero_apply]
      fin_cases x <;> simp [eulerSingularBlocksFin2, yRed]
    · simp only [Matrix.one_mulVec, hzBlk 6 rfl, hzBlk 7 rfl, Pi.zero_apply, add_zero]
  exact hz_ne (hinj hAz)

/-- Companion per-observable orthonormal POD blocks on `nGrid = 2` with the same mode counts
`eulerErratumModeCountsFin2`, placing `[1, 0]ᵀ` on `p` and `[0, 1]ᵀ` on `ρ u²` and `ρ v²`. -/
def eulerPosDefBlocksFin2 (i : Fin 8) :
    Matrix (Fin 2) (Fin (eulerErratumModeCountsFin2 i)) ℝ :=
  Matrix.of fun x _ ↦
    if i.val = 3 then (if x = 0 then 1 else 0) else (if x = 1 then 1 else 0)

/-- Companion block-diagonal POD trial basis on `nGrid = 2` built from `eulerPosDefBlocksFin2`. -/
def eulerPosDefPodBasisFin2 :
    Matrix (Fin (8 * 2)) (Fin (∑ i : Fin 8, eulerErratumModeCountsFin2 i)) ℝ :=
  podBlockBasis eulerPosDefBlocksFin2

/-- Orthonormality of every block in `eulerPosDefBlocksFin2`. -/
theorem isOrthonormalCols_eulerPosDefBlocksFin2 (i : Fin 8) :
    (eulerPosDefBlocksFin2 i).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  fin_cases i <;> ext a b <;> fin_cases a <;>
    (fin_cases b; simp [eulerPosDefBlocksFin2, Matrix.mul_apply])

/-- Positive companion witness on `eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1`: for the
same mode counts `eulerErratumModeCountsFin2`, choosing blocks transverse to `ker A` yields a
genuinely positive definite `reducedNormalMatrix`. -/
theorem posDef_reducedNormalMatrix_eulerFin2 :
    (∀ i, (eulerPosDefBlocksFin2 i).IsOrthonormalCols) ∧
    eulerPosDefPodBasisFin2.IsOrthonormalCols ∧
    (0 < eulerPosDefPodBasisFin2.rank ∧
      eulerPosDefPodBasisFin2.rank <
        (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).rank) ∧
    (reducedNormalMatrix (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
      eulerPosDefPodBasisFin2).PosDef := by
  have hBlocks := isOrthonormalCols_eulerPosDefBlocksFin2
  have hOrtho := isOrthonormalCols_podBlockBasis hBlocks
  have hRankPod : eulerPosDefPodBasisFin2.rank = 3 :=
    (rank_podBlockBasis hBlocks).trans (by decide)
  have hRankEuler : (eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).rank = 8 :=
    rank_eulerDiscreteMatrix_of_isUnit_left isUnit_one 1
  refine ⟨hBlocks, hOrtho, ⟨by omega, by omega⟩, ?_⟩
  rw [posDef_reducedNormalMatrix_iff]
  intro u v huv
  let d := (modeVecEquiv eulerErratumModeCountsFin2).symm (u - v)
  have hsub : eulerDiscreteMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 *ᵥ
      (podBlockBasis eulerPosDefBlocksFin2 *ᵥ modeVecEquiv eulerErratumModeCountsFin2 d) = 0 := by
    rw [LinearEquiv.apply_symm_apply]
    change eulerDiscreteMatrix 1 1 *ᵥ (eulerPosDefPodBasisFin2 *ᵥ (u - v)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, huv,
      sub_self]
  rw [podBlockBasis_mulVec_modeVecEquiv] at hsub
  have h10 := congrFun hsub (finProdFinEquiv ((1 : Fin 4), (0 : Fin 2)))
  have h11 := congrFun hsub (finProdFinEquiv ((1 : Fin 4), (1 : Fin 2)))
  have h21 := congrFun hsub (finProdFinEquiv ((2 : Fin 4), (1 : Fin 2)))
  rw [eulerDiscreteMatrix_mulVec_blockVecEquiv] at h10 h11 h21
  have h2z : eulerPosDefBlocksFin2 2 *ᵥ d 2 = 0 := mulVec_eq_zero_of_modeCount_zero rfl _ _
  have h1Blk (i : Fin 8) (hi : eulerErratumModeCountsFin2 i = 1) (x : Fin 2) :
      (eulerPosDefBlocksFin2 i *ᵥ d i) x =
        eulerPosDefBlocksFin2 i x ⟨0, by omega⟩ * d i ⟨0, by omega⟩ :=
    mulVec_apply_of_modeCount_one hi _ _ x
  simp only [Matrix.one_mulVec, h2z, h1Blk 3 rfl, h1Blk 4 rfl, Pi.zero_apply] at h10 h11
  simp only [Matrix.one_mulVec, h2z, h1Blk 3 rfl, h1Blk 5 rfl, Pi.zero_apply] at h21
  have hd3 : d 3 ⟨0, by decide⟩ = 0 := by simpa [eulerPosDefBlocksFin2] using h10
  have hd4 : d 4 ⟨0, by decide⟩ = 0 := by simpa [eulerPosDefBlocksFin2] using h11
  have hd5 : d 5 ⟨0, by decide⟩ = 0 := by simpa [eulerPosDefBlocksFin2] using h21
  have hd0 : d = 0 := by
    ext i j; fin_cases i <;> fin_cases j
    · exact hd3
    · exact hd4
    · exact hd5
  exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp hd0)

/-- Uniform `1`-mode-per-observable schedule (`k_i = 1 > 0` for all `8` Euler observables). -/
abbrev eulerAllActiveModeCounts : Fin 8 → ℕ := fun _ ↦ 1

/-- Orthonormal POD blocks on a `3`-cell mesh with `1` mode in every observable (`k = 8 < 12`),
placing `[1, 0, 0]ᵀ` in every block so `ker A ∩ range Φ ≠ {0}`. -/
def eulerSingularBlocksAllActive (_ : Fin 8) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun x _ ↦ if x = 0 then 1 else 0

/-- Block-diagonal POD basis on `nGrid = 3` with every observable retaining `1` orthonormal mode. -/
def eulerSingularPodBasisAllActive :
    Matrix (Fin (8 * 3)) (Fin (∑ i : Fin 8, eulerAllActiveModeCounts i)) ℝ :=
  podBlockBasis eulerSingularBlocksAllActive

/-- Strengthened counterexample on `nGrid = 3` where every single one of the `8` Euler observables
retains a nonempty (`k_i = 1 > 0`) orthonormal POD block (`0 < 8 < 12 = A.rank`), yet
`reducedNormalMatrix (eulerDiscreteMatrix 1 1) eulerSingularPodBasisAllActive` fails `PosDef`. -/
theorem not_posDef_reducedNormalMatrix_eulerAllActive :
    (∀ i : Fin 8, 0 < eulerAllActiveModeCounts i) ∧
    (∀ i : Fin 8, (eulerSingularBlocksAllActive i).IsOrthonormalCols) ∧
    eulerSingularPodBasisAllActive.IsOrthonormalCols ∧
    (0 < eulerSingularPodBasisAllActive.rank ∧
      eulerSingularPodBasisAllActive.rank <
        (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).rank) ∧
    ¬ (reducedNormalMatrix (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1)
        eulerSingularPodBasisAllActive).PosDef := by
  have hBlocks : ∀ i : Fin 8, (eulerSingularBlocksAllActive i).IsOrthonormalCols := fun _ ↦ by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [eulerSingularBlocksAllActive, Matrix.mul_apply]
  have hOrtho : eulerSingularPodBasisAllActive.IsOrthonormalCols :=
    isOrthonormalCols_podBlockBasis hBlocks
  have hRankPod : eulerSingularPodBasisAllActive.rank = 8 :=
    (rank_podBlockBasis hBlocks).trans (by decide)
  have hRankEuler : (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).rank = 12 :=
    rank_eulerDiscreteMatrix_of_isUnit_left isUnit_one 1
  refine ⟨fun _ ↦ Nat.zero_lt_one, hBlocks, hOrtho, ⟨by omega, by omega⟩, ?_⟩
  rw [posDef_reducedNormalMatrix_iff]
  intro hinj
  let yRed : Fin 8 → Fin 1 → ℝ := fun i _ ↦
    if i.val = 0 then 1 else if i.val = 1 then -1 else 0
  let z := modeVecEquiv eulerAllActiveModeCounts yRed
  have hz_ne : z ≠ 0 := by
    intro hz0
    have h0 : modeVecEquiv eulerAllActiveModeCounts yRed
        (sigmaModeEquiv eulerAllActiveModeCounts ⟨0, 0⟩) = 0 := congrFun hz0 _
    rw [modeVecEquiv_sigmaModeEquiv] at h0
    norm_num [yRed] at h0
  have hAz :
      (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 *
          eulerSingularPodBasisAllActive) *ᵥ z =
        (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 *
          eulerSingularPodBasisAllActive) *ᵥ 0 := by
    rw [Matrix.mulVec_zero, ← Matrix.mulVec_mulVec]
    change eulerDiscreteMatrix 1 1 *ᵥ (podBlockBasis eulerSingularBlocksAllActive *ᵥ
      modeVecEquiv eulerAllActiveModeCounts yRed) = 0
    rw [podBlockBasis_mulVec_modeVecEquiv]
    ext p
    obtain ⟨⟨r, x⟩, rfl⟩ := finProdFinEquiv.surjective p
    rw [eulerDiscreteMatrix_mulVec_blockVecEquiv, Pi.zero_apply]
    fin_cases r <;>
    · simp only [Matrix.one_mulVec]
      fin_cases x <;>
        simp [eulerSingularBlocksAllActive, yRed, Matrix.mulVec, dotProduct]
  exact hz_ne (hinj hAz)

/-- Companion all-active (`k_i = 1`) orthonormal POD blocks on `nGrid = 3` aligning observables
along independent mesh basis vectors so `ker A ∩ range Φ = {0}`. -/
def eulerPosDefBlocksAllActive (i : Fin 8) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun x _ ↦
    match i.val with
    | 0 | 2 | 6 => if x = 0 then 1 else 0
    | 1 | 3 | 7 => if x = 1 then 1 else 0
    | _ => if x = 2 then 1 else 0

/-- Companion block-diagonal POD basis on `nGrid = 3` with `1` mode in all `8` observables. -/
def eulerPosDefPodBasisAllActive :
    Matrix (Fin (8 * 3)) (Fin (∑ i : Fin 8, eulerAllActiveModeCounts i)) ℝ :=
  podBlockBasis eulerPosDefBlocksAllActive

/-- Companion positive-definiteness witness on `nGrid = 3` with all `8` Euler observables active
(`k_i = 1 > 0`, `0 < 8 < 12 = A.rank`) where `reducedNormalMatrix` is `PosDef`. -/
theorem posDef_reducedNormalMatrix_eulerAllActive :
    (∀ i : Fin 8, 0 < eulerAllActiveModeCounts i) ∧
    (∀ i : Fin 8, (eulerPosDefBlocksAllActive i).IsOrthonormalCols) ∧
    eulerPosDefPodBasisAllActive.IsOrthonormalCols ∧
    (0 < eulerPosDefPodBasisAllActive.rank ∧
      eulerPosDefPodBasisAllActive.rank <
        (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).rank) ∧
    (reducedNormalMatrix (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1)
      eulerPosDefPodBasisAllActive).PosDef := by
  have hBlocks : ∀ i : Fin 8, (eulerPosDefBlocksAllActive i).IsOrthonormalCols := fun i ↦ by
    rw [Matrix.isOrthonormalCols_iff]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [eulerPosDefBlocksAllActive, Matrix.mul_apply]
  have hOrtho : eulerPosDefPodBasisAllActive.IsOrthonormalCols :=
    isOrthonormalCols_podBlockBasis hBlocks
  have hRankPod : eulerPosDefPodBasisAllActive.rank = 8 :=
    (rank_podBlockBasis hBlocks).trans (by decide)
  have hRankEuler : (eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).rank = 12 :=
    rank_eulerDiscreteMatrix_of_isUnit_left isUnit_one 1
  refine ⟨fun _ ↦ Nat.zero_lt_one, hBlocks, hOrtho, ⟨by omega, by omega⟩, ?_⟩
  rw [posDef_reducedNormalMatrix_iff]
  intro u v huv
  let d := (modeVecEquiv eulerAllActiveModeCounts).symm (u - v)
  have hsub :
      eulerDiscreteMatrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 *ᵥ
        (podBlockBasis eulerPosDefBlocksAllActive *ᵥ
          modeVecEquiv eulerAllActiveModeCounts d) = 0 := by
    rw [LinearEquiv.apply_symm_apply]
    change eulerDiscreteMatrix 1 1 *ᵥ (eulerPosDefPodBasisAllActive *ᵥ (u - v)) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, huv,
      sub_self]
  rw [podBlockBasis_mulVec_modeVecEquiv] at hsub
  have evalRow (r : Fin 4) (x : Fin 3) := by
    have h := congrFun hsub (finProdFinEquiv (r, x))
    rw [eulerDiscreteMatrix_mulVec_blockVecEquiv, Pi.zero_apply] at h
    exact h
  have hd0 : d 0 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 0 0
  have hd1 : d 1 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 0 1
  have hd2 : d 2 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 1 0
  have hd3 : d 3 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 1 1
  have hd4 : d 4 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 1 2
  have hd5 : d 5 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 2 2
  have hd6 : d 6 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 3 0
  have hd7 : d 7 0 = 0 := by
    simpa [eulerPosDefBlocksAllActive, Matrix.mulVec, dotProduct] using evalRow 3 1
  have hd_zero : d = 0 := by
    ext i j
    fin_cases j
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
    · exact hd4
    · exact hd5
    · exact hd6
    · exact hd7
  exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp hd_zero)

end ReducedNormalSpd

/-! ### 2. Affine-Invariant Functional Calculus, Printed `Exp` Cancellation, and Repaired Maps -/

section SpdCharts

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isHermitian_rpow_posDef {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr (hP.isStrictlyPositive.rpow P s).isSelfAdjoint

private lemma posDef_rpow_posDef {P : Matrix n n ℝ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.isStrictlyPositive_iff_posDef.mp (hP.isStrictlyPositive.rpow P s)

private lemma rpow_half_mul_self {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) = P := by
  open scoped Matrix.Norms.L2Operator in
  rw [← CFC.rpow_add hP.isUnit]
  norm_num
  exact CFC.rpow_one P hP.posSemidef.nonneg

private lemma rpow_neg_half_mul_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_half_mul_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ)) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  exact CFC.rpow_mul_rpow_neg (1 / 2 : ℝ) hP.isStrictlyPositive

private lemma rpow_neg_half_mul_self_mul_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P * P ^ (-(1 / 2 : ℝ)) = 1 := by
  have hPeq := rpow_half_mul_self hP
  calc
    P ^ (-(1 / 2 : ℝ)) * P * P ^ (-(1 / 2 : ℝ))
        = (P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ)) *
            (P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ))) := by
          conv_lhs => lhs; rhs; rw [← hPeq]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rpow_neg_half_mul_half hP, rpow_half_mul_neg_half hP, Matrix.one_mul]

private lemma rpow_half_conj_neg_half {P : Matrix n n ℝ} (hP : P.PosDef) (Q : Matrix n n ℝ) :
    P ^ (1 / 2 : ℝ) * (P ^ (-(1 / 2 : ℝ)) * Q * P ^ (-(1 / 2 : ℝ))) * P ^ (1 / 2 : ℝ) = Q := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P ^ (1 / 2 : ℝ)) (P ^ (-(1 / 2 : ℝ))), rpow_half_mul_neg_half hP,
    Matrix.one_mul, rpow_neg_half_mul_half hP, Matrix.mul_one]

private lemma rpow_neg_half_conj_half {P : Matrix n n ℝ} (hP : P.PosDef) (Q : Matrix n n ℝ) :
    P ^ (-(1 / 2 : ℝ)) * (P ^ (1 / 2 : ℝ) * Q * P ^ (1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = Q := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P ^ (-(1 / 2 : ℝ))) (P ^ (1 / 2 : ℝ)), rpow_neg_half_mul_half hP,
    Matrix.one_mul, rpow_half_mul_neg_half hP, Matrix.mul_one]

private lemma isHermitian_conj_same {m : Type*} [Fintype m] {S M : Matrix m m ℝ}
    (hS : S.IsHermitian) (hM : M.IsHermitian) : (S * M * S).IsHermitian := by
  have h := Matrix.isHermitian_conjTranspose_mul_mul S hM
  rwa [hS.eq] at h

private lemma posDef_conj_rpow {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (s : ℝ) :
    (P ^ s * Q * P ^ s).PosDef := by
  have hPs := posDef_rpow_posDef hP s
  have h := hQ.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hPs.isUnit)
  rwa [hPs.1.eq] at h

/-- Affine-invariant functional calculus coupling
`B₁^(1/2) * f(B₁^(-1/2) * B₂ * B₁^(-1/2)) * B₁^(1/2)` on symmetric `n × n` real matrices. -/
def spdFunctionalMap (f : ℝ → ℝ) (B₁ B₂ : Matrix n n ℝ) : Matrix n n ℝ :=
  B₁ ^ (1 / 2 : ℝ) * cfc f (B₁ ^ (-(1 / 2 : ℝ)) * B₂ * B₁ ^ (-(1 / 2 : ℝ))) * B₁ ^ (1 / 2 : ℝ)

theorem spdFunctionalMap_def (f : ℝ → ℝ) (B₁ B₂ : Matrix n n ℝ) :
    spdFunctionalMap f B₁ B₂ =
      B₁ ^ (1 / 2 : ℝ) * cfc f (B₁ ^ (-(1 / 2 : ℝ)) * B₂ * B₁ ^ (-(1 / 2 : ℝ))) *
        B₁ ^ (1 / 2 : ℝ) := rfl

/-- `spdFunctionalMap f B₁ B₂` is Hermitian whenever `B₁` is positive definite. -/
theorem isHermitian_spdFunctionalMap (f : ℝ → ℝ) {B₁ : Matrix n n ℝ} (hB₁ : B₁.PosDef)
    (B₂ : Matrix n n ℝ) : (spdFunctionalMap f B₁ B₂).IsHermitian :=
  isHermitian_conj_same (isHermitian_rpow_posDef hB₁ (1 / 2 : ℝ))
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f _))

/-- `spdFunctionalMap f B₁ B₂` is symmetric whenever `B₁` is positive definite. -/
theorem isSymm_spdFunctionalMap (f : ℝ → ℝ) {B₁ : Matrix n n ℝ} (hB₁ : B₁.PosDef)
    (B₂ : Matrix n n ℝ) : (spdFunctionalMap f B₁ B₂).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_spdFunctionalMap f hB₁ B₂)

/-- At the identity anchor `B₁ = 1`, `spdFunctionalMap f 1 B₂` reduces to `cfc f B₂`. -/
@[simp, grind =]
theorem spdFunctionalMap_one_left (f : ℝ → ℝ) (B₂ : Matrix n n ℝ) :
    spdFunctionalMap f 1 B₂ = cfc f B₂ := by
  have h1half : (1 : Matrix n n ℝ) ^ (1 / 2 : ℝ) = 1 := by
    open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
  have h1neghalf : (1 : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
  rw [spdFunctionalMap_def, h1half, h1neghalf, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Evaluating `spdFunctionalMap f B₁ B₁` at coincident positive definite arguments yields
`f 1 • B₁`. -/
theorem spdFunctionalMap_self (f : ℝ → ℝ) {B₁ : Matrix n n ℝ} (hB₁ : B₁.PosDef) :
    spdFunctionalMap f B₁ B₁ = f 1 • B₁ := by
  rw [spdFunctionalMap_def, rpow_neg_half_mul_self_mul_neg_half hB₁, cfc_apply_one (f := f),
    Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    rpow_half_mul_self hB₁]

/-- Verbatim parenthesized exponential expression
`B₀^(1/2) * (B₀^(-1/2) * exp(B') * B₀^(-1/2)) * B₀^(1/2)` placing the inverse-square-root
factors outside `NormedSpace.exp`. -/
def spdExpPrinted (B₀ B' : Matrix n n ℝ) : Matrix n n ℝ :=
  B₀ ^ (1 / 2 : ℝ) * (B₀ ^ (-(1 / 2 : ℝ)) * NormedSpace.exp B' * B₀ ^ (-(1 / 2 : ℝ))) *
    B₀ ^ (1 / 2 : ℝ)

theorem spdExpPrinted_def (B₀ B' : Matrix n n ℝ) :
    spdExpPrinted B₀ B' =
      B₀ ^ (1 / 2 : ℝ) * (B₀ ^ (-(1 / 2 : ℝ)) * NormedSpace.exp B' * B₀ ^ (-(1 / 2 : ℝ))) *
        B₀ ^ (1 / 2 : ℝ) := rfl

/-- Universal anchor cancellation: for every positive definite anchor `B₀`, `spdExpPrinted B₀ B'`
collapses identically to `NormedSpace.exp B'` independent of `B₀`. -/
theorem spdExpPrinted_eq_exp {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (B' : Matrix n n ℝ) :
    spdExpPrinted B₀ B' = NormedSpace.exp B' :=
  rpow_half_conj_neg_half hB₀ (NormedSpace.exp B')

/-- Repaired affine-invariant Riemannian exponential map
`Exp_{B₀}(B') = B₀^(1/2) * exp(B₀^(-1/2) * B' * B₀^(-1/2)) * B₀^(1/2)` mapping a symmetric
tangent matrix `B'` at `B₀` into the positive definite cone. -/
def spdExp (B₀ B' : Matrix n n ℝ) : Matrix n n ℝ :=
  B₀ ^ (1 / 2 : ℝ) * NormedSpace.exp (B₀ ^ (-(1 / 2 : ℝ)) * B' * B₀ ^ (-(1 / 2 : ℝ))) *
    B₀ ^ (1 / 2 : ℝ)

theorem spdExp_def (B₀ B' : Matrix n n ℝ) :
    spdExp B₀ B' =
      B₀ ^ (1 / 2 : ℝ) * NormedSpace.exp (B₀ ^ (-(1 / 2 : ℝ)) * B' * B₀ ^ (-(1 / 2 : ℝ))) *
        B₀ ^ (1 / 2 : ℝ) := rfl

/-- Affine-invariant Riemannian logarithmic map
`Log_{B₀}(B) = B₀^(1/2) * log(B₀^(-1/2) * B * B₀^(-1/2)) * B₀^(1/2)` mapping a positive
definite matrix `B` to the symmetric tangent space at `B₀`. -/
def spdLog (B₀ B : Matrix n n ℝ) : Matrix n n ℝ :=
  B₀ ^ (1 / 2 : ℝ) * cfc Real.log (B₀ ^ (-(1 / 2 : ℝ)) * B * B₀ ^ (-(1 / 2 : ℝ))) *
    B₀ ^ (1 / 2 : ℝ)

theorem spdLog_def (B₀ B : Matrix n n ℝ) :
    spdLog B₀ B =
      B₀ ^ (1 / 2 : ℝ) * cfc Real.log (B₀ ^ (-(1 / 2 : ℝ)) * B * B₀ ^ (-(1 / 2 : ℝ))) *
        B₀ ^ (1 / 2 : ℝ) := rfl

/-- `spdLog` is the `Real.log` specialization of `spdFunctionalMap`. -/
theorem spdLog_eq_spdFunctionalMap (B₀ B : Matrix n n ℝ) :
    spdLog B₀ B = spdFunctionalMap Real.log B₀ B := rfl

/-- `spdLog B₀ B` is Hermitian for every positive definite anchor `B₀`. -/
theorem isHermitian_spdLog {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (B : Matrix n n ℝ) :
    (spdLog B₀ B).IsHermitian :=
  isHermitian_spdFunctionalMap Real.log hB₀ B

/-- `spdLog B₀ B` is symmetric for every positive definite anchor `B₀`. -/
theorem isSymm_spdLog {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (B : Matrix n n ℝ) :
    (spdLog B₀ B).IsSymm :=
  isSymm_spdFunctionalMap Real.log hB₀ B

/-- `spdLog B₀ B` belongs to the tangent model space `selfAdjoint (Matrix n n ℝ)` whenever
`B₀.PosDef`. -/
theorem spdLog_mem_selfAdjoint {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (B : Matrix n n ℝ) :
    spdLog B₀ B ∈ selfAdjoint (Matrix n n ℝ) :=
  Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_spdLog hB₀ B)

/-- `spdExp B₀ B'` is symmetric positive definite whenever `B₀.PosDef` and `B'.IsHermitian`. -/
theorem posDef_spdExp {B₀ B' : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB' : B'.IsHermitian) :
    (spdExp B₀ B').PosDef := by
  open scoped Matrix.Norms.L2Operator in
  have hInner : (B₀ ^ (-(1 / 2 : ℝ)) * B' * B₀ ^ (-(1 / 2 : ℝ))).IsHermitian :=
    isHermitian_conj_same (isHermitian_rpow_posDef hB₀ (-(1 / 2 : ℝ))) hB'
  exact posDef_conj_rpow hB₀ hInner.posDef_exp (1 / 2 : ℝ)

/-- Symmetric-matrix form of `posDef_spdExp`: if `B₀.PosDef` and `B'.IsSymm`, then
`(spdExp B₀ B').PosDef`. -/
theorem posDef_spdExp_of_isSymm {B₀ B' : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB' : B'.IsSymm) :
    (spdExp B₀ B').PosDef :=
  posDef_spdExp hB₀ (Matrix.isHermitian_iff_isSymm.mpr hB')

/-- `spdExp B₀ B'` is Hermitian whenever `B₀.PosDef` and `B'.IsHermitian`. -/
theorem isHermitian_spdExp {B₀ B' : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB' : B'.IsHermitian) :
    (spdExp B₀ B').IsHermitian :=
  (posDef_spdExp hB₀ hB').1

/-- `spdExp B₀ B'` is symmetric whenever `B₀.PosDef` and `B'.IsSymm`. -/
theorem isSymm_spdExp {B₀ B' : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB' : B'.IsSymm) :
    (spdExp B₀ B').IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_spdExp hB₀ (Matrix.isHermitian_iff_isSymm.mpr hB'))

/-- Basepoint vanishing of the logarithmic map: `spdLog B₀ B₀ = 0` for any `B₀.PosDef`. -/
@[simp, grind =]
theorem spdLog_self {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) : spdLog B₀ B₀ = 0 := by
  rw [spdLog_eq_spdFunctionalMap, spdFunctionalMap_self Real.log hB₀, Real.log_one, zero_smul]

/-- Basepoint identity of the repaired exponential map: `spdExp B₀ 0 = B₀` for any `B₀.PosDef`. -/
@[simp, grind =]
theorem spdExp_zero {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) : spdExp B₀ 0 = B₀ := by
  rw [spdExp_def, Matrix.mul_zero, Matrix.zero_mul, NormedSpace.exp_zero, Matrix.mul_one,
    rpow_half_mul_self hB₀]

/-- At the identity anchor `B₀ = 1`, `spdExp 1 B' = NormedSpace.exp B'`. -/
@[simp, grind =]
theorem spdExp_one_left (B' : Matrix n n ℝ) : spdExp 1 B' = NormedSpace.exp B' := by
  have h1half : (1 : Matrix n n ℝ) ^ (1 / 2 : ℝ) = 1 := by
    open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
  have h1neghalf : (1 : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    open scoped Matrix.Norms.L2Operator in exact CFC.one_rpow
  rw [spdExp_def, h1half, h1neghalf, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- At the identity anchor `B₀ = 1`, `spdLog 1 B = cfc Real.log B`. -/
@[simp, grind =]
theorem spdLog_one_left (B : Matrix n n ℝ) : spdLog 1 B = cfc Real.log B :=
  spdFunctionalMap_one_left Real.log B

/-- Right-inverse identity: for positive definite `B₀` and `B`, `spdExp B₀ (spdLog B₀ B) = B`. -/
@[simp, grind =]
theorem spdExp_spdLog {B₀ B : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB : B.PosDef) :
    spdExp B₀ (spdLog B₀ B) = B := by
  open scoped Matrix.Norms.L2Operator in
  have hM : (B₀ ^ (-(1 / 2 : ℝ)) * B * B₀ ^ (-(1 / 2 : ℝ))).PosDef :=
    posDef_conj_rpow hB₀ hB (-(1 / 2 : ℝ))
  rw [spdExp_def, spdLog_def, rpow_neg_half_conj_half hB₀, hM.exp_cfc_log,
    rpow_half_conj_neg_half hB₀]

/-- Left-inverse identity: for `B₀.PosDef` and `B'.IsHermitian`, `spdLog B₀ (spdExp B₀ B') = B'`.
-/
@[grind =]
theorem spdLog_spdExp {B₀ B' : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB' : B'.IsHermitian) :
    spdLog B₀ (spdExp B₀ B') = B' := by
  open scoped Matrix.Norms.L2Operator in
  have hX : (B₀ ^ (-(1 / 2 : ℝ)) * B' * B₀ ^ (-(1 / 2 : ℝ))).IsHermitian :=
    isHermitian_conj_same (isHermitian_rpow_posDef hB₀ (-(1 / 2 : ℝ))) hB'
  rw [spdLog_def, spdExp_def, rpow_neg_half_conj_half hB₀, hX.cfc_log_exp,
    rpow_half_conj_neg_half hB₀]

/-- Symmetric-matrix form of `spdLog_spdExp`. -/
@[simp, grind =]
theorem spdLog_spdExp_of_isSymm {B₀ B' : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB' : B'.IsSymm) :
    spdLog B₀ (spdExp B₀ B') = B' :=
  spdLog_spdExp hB₀ (Matrix.isHermitian_iff_isSymm.mpr hB')

/-- Concrete `2 × 2` symmetric positive definite anchor `2 • 1` witnessing anchor cancellation in
`spdExpPrinted`. -/
def erratumAnchorFin2 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

/-- Positive definiteness of `erratumAnchorFin2 = 2 • 1`. -/
theorem posDef_erratumAnchorFin2 : erratumAnchorFin2.PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)

/-- At `B₀ = 2 • 1` on `Fin 2`, `spdExpPrinted B₀ 0 ≠ B₀` (whereas `spdExp B₀ 0 = B₀`). -/
theorem spdExpPrinted_zero_ne_erratumAnchorFin2 :
    spdExpPrinted erratumAnchorFin2 0 ≠ erratumAnchorFin2 := by
  rw [spdExpPrinted_eq_exp posDef_erratumAnchorFin2, NormedSpace.exp_zero]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [erratumAnchorFin2] at h00

/-- At `B₀ = 2 • 1` on `Fin 2`, `spdExpPrinted B₀ (spdLog B₀ B₀) ≠ B₀`, demonstrating that
`spdExpPrinted` fails to invert `spdLog` even at the anchor point itself. -/
theorem spdExpPrinted_spdLog_self_ne_erratumAnchorFin2 :
    spdExpPrinted erratumAnchorFin2 (spdLog erratumAnchorFin2 erratumAnchorFin2) ≠
      erratumAnchorFin2 := by
  rw [spdLog_self posDef_erratumAnchorFin2]
  exact spdExpPrinted_zero_ne_erratumAnchorFin2

end SpdCharts

/-! ### 3. Anchored Smooth Manifold Diffeomorphism and Affine-Invariant Geodesic Bridge -/

section ManifoldAndGeodesic

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {n : Type*} [Fintype n] [DecidableEq n]

private def conjSelfAdjoint {S : Matrix n n ℝ} (hS : S.IsHermitian)
    (X : selfAdjoint (Matrix n n ℝ)) : selfAdjoint (Matrix n n ℝ) :=
  ⟨S * (X : Matrix n n ℝ) * S,
    Matrix.isHermitian_iff_isSelfAdjoint.mp
      (isHermitian_conj_same hS (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.prop))⟩

private lemma contDiff_conjSelfAdjoint {S : Matrix n n ℝ} (hS : S.IsHermitian) (k : ℕ∞ω) :
    ContDiff ℝ k (conjSelfAdjoint hS) := by
  have hmat : ContDiff ℝ k (fun X : selfAdjoint (Matrix n n ℝ) ↦ S * (X : Matrix n n ℝ) * S) :=
    (contDiff_const.mul (selfAdjoint.contDiff_subtype_val ℝ)).mul contDiff_const
  have hcomp : ContDiff ℝ k (fun X : selfAdjoint (Matrix n n ℝ) ↦
      selfAdjointPartL ℝ (Matrix n n ℝ) (S * (X : Matrix n n ℝ) * S)) :=
    (selfAdjointPartL ℝ (Matrix n n ℝ)).contDiff.comp hmat
  have heq : conjSelfAdjoint hS = fun X : selfAdjoint (Matrix n n ℝ) ↦
      selfAdjointPartL ℝ (Matrix n n ℝ) (S * (X : Matrix n n ℝ) * S) := by
    funext X
    exact ((conjSelfAdjoint hS X).prop.selfAdjointPart_apply ℝ).symm
  rwa [heq]

private def conjPosDefOpens {S : Matrix n n ℝ} (hS : S.PosDef)
    (P : Matrix.posDefOpens n ℝ) : Matrix.posDefOpens n ℝ :=
  ⟨conjSelfAdjoint hS.1 P.1, by
    rw [Matrix.mem_posDefOpens]
    have hP : (P.1 : Matrix n n ℝ).PosDef := (Matrix.mem_posDefOpens P.1).mp P.prop
    have h := hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS.isUnit)
    rwa [hS.1.eq] at h⟩

private lemma contMDiff_conjPosDefOpens {S : Matrix n n ℝ} (hS : S.PosDef) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, selfAdjoint (Matrix n n ℝ)) 𝓘(ℝ, selfAdjoint (Matrix n n ℝ)) k
      (conjPosDefOpens hS) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff (Matrix.posDefOpens n ℝ) _).mp
  exact (contDiff_conjSelfAdjoint hS.1 k).contMDiff.comp contMDiff_subtype_val

/-- Global `C^k` (including `C^∞` and real-analytic `C^ω`) diffeomorphism from the symmetric
tangent space `selfAdjoint (Matrix n n ℝ)` onto the open positive-definite submanifold
`Matrix.posDefOpens n ℝ` anchored at `B₀`, with forward map `spdExp B₀` and inverse `spdLog B₀`. -/
def spdExpDiffeomorph {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (k : ℕ∞ω) :
    selfAdjoint (Matrix n n ℝ) ≃ₘ^k⟮𝓘(ℝ, selfAdjoint (Matrix n n ℝ)),
      𝓘(ℝ, selfAdjoint (Matrix n n ℝ))⟯ Matrix.posDefOpens n ℝ where
  toFun X :=
    ⟨⟨spdExp B₀ (X : Matrix n n ℝ),
        Matrix.isHermitian_iff_isSelfAdjoint.mp
          (isHermitian_spdExp hB₀ (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.prop))⟩,
      (Matrix.mem_posDefOpens _).mpr
        (posDef_spdExp hB₀ (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.prop))⟩
  invFun P := ⟨spdLog B₀ (P.1 : Matrix n n ℝ), spdLog_mem_selfAdjoint hB₀ (P.1 : Matrix n n ℝ)⟩
  left_inv X := Subtype.ext (spdLog_spdExp hB₀ (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.prop))
  right_inv P :=
    Subtype.ext (Subtype.ext (spdExp_spdLog hB₀ ((Matrix.mem_posDefOpens P.1).mp P.prop)))
  contMDiff_toFun := by
    have hHalf : (B₀ ^ (1 / 2 : ℝ)).PosDef := posDef_rpow_posDef hB₀ (1 / 2 : ℝ)
    have hNegHalf : (B₀ ^ (-(1 / 2 : ℝ))).IsHermitian :=
      isHermitian_rpow_posDef hB₀ (-(1 / 2 : ℝ))
    have hcomp : ContMDiff 𝓘(ℝ, selfAdjoint (Matrix n n ℝ)) 𝓘(ℝ, selfAdjoint (Matrix n n ℝ)) k
        (fun X : selfAdjoint (Matrix n n ℝ) ↦
          conjPosDefOpens hHalf
            (Matrix.hermitianExpDiffeomorph n ℝ k (conjSelfAdjoint hNegHalf X))) :=
      (contMDiff_conjPosDefOpens hHalf k).comp
        ((Matrix.hermitianExpDiffeomorph n ℝ k).contMDiff.comp
          (contDiff_conjSelfAdjoint hNegHalf k).contMDiff)
    refine hcomp.congr fun X ↦ Subtype.ext (Subtype.ext ?_)
    change spdExp B₀ (X : Matrix n n ℝ) =
      B₀ ^ (1 / 2 : ℝ) *
        (((Matrix.hermitianExpDiffeomorph n ℝ k (conjSelfAdjoint hNegHalf X)).1 :
          selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) * B₀ ^ (1 / 2 : ℝ)
    rw [Matrix.coe_hermitianExpDiffeomorph_apply]
    rfl
  contMDiff_invFun := by
    have hHalf : (B₀ ^ (1 / 2 : ℝ)).IsHermitian := isHermitian_rpow_posDef hB₀ (1 / 2 : ℝ)
    have hNegHalf : (B₀ ^ (-(1 / 2 : ℝ))).PosDef := posDef_rpow_posDef hB₀ (-(1 / 2 : ℝ))
    have hcomp : ContMDiff 𝓘(ℝ, selfAdjoint (Matrix n n ℝ)) 𝓘(ℝ, selfAdjoint (Matrix n n ℝ)) k
        (fun P : Matrix.posDefOpens n ℝ ↦
          conjSelfAdjoint hHalf
            ((Matrix.hermitianExpDiffeomorph n ℝ k).symm (conjPosDefOpens hNegHalf P))) :=
      (contDiff_conjSelfAdjoint hHalf k).contMDiff.comp
        ((Matrix.hermitianExpDiffeomorph n ℝ k).symm.contMDiff.comp
          (contMDiff_conjPosDefOpens hNegHalf k))
    refine hcomp.congr fun P ↦ Subtype.ext ?_
    change spdLog B₀ (P.1 : Matrix n n ℝ) =
      B₀ ^ (1 / 2 : ℝ) *
        (((Matrix.hermitianExpDiffeomorph n ℝ k).symm (conjPosDefOpens hNegHalf P) :
          selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) * B₀ ^ (1 / 2 : ℝ)
    rw [Matrix.coe_hermitianExpDiffeomorph_symm_apply]
    rfl

/-- Underlying matrix of the forward chart `spdExpDiffeomorph` is `spdExp B₀`. -/
@[simp]
theorem coe_spdExpDiffeomorph_apply {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (k : ℕ∞ω)
    (X : selfAdjoint (Matrix n n ℝ)) :
    (((spdExpDiffeomorph hB₀ k X).1 : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) =
      spdExp B₀ (X : Matrix n n ℝ) := rfl

/-- Underlying matrix of the inverse chart `(spdExpDiffeomorph hB₀ k).symm` is `spdLog B₀`. -/
@[simp]
theorem coe_spdExpDiffeomorph_symm_apply {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (k : ℕ∞ω)
    (P : Matrix.posDefOpens n ℝ) :
    ((spdExpDiffeomorph hB₀ k).symm P : Matrix n n ℝ) = spdLog B₀ (P.1 : Matrix n n ℝ) := rfl

/-- At `0`, `spdExpDiffeomorph hB₀ k` evaluates to the anchor point `B₀` in `Matrix.posDefOpens`. -/
theorem spdExpDiffeomorph_zero {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (k : ℕ∞ω) :
    (((spdExpDiffeomorph hB₀ k 0).1 : selfAdjoint (Matrix n n ℝ)) : Matrix n n ℝ) = B₀ := by
  rw [coe_spdExpDiffeomorph_apply]
  exact spdExp_zero hB₀

/-- Constant-speed affine-invariant geodesics `P.geodesic Q t` coincide identically with rays
`t ↦ spdExp P (t • spdLog P Q)` in the anchored tangent space at `P`. -/
theorem coe_geodesic_eq_spdExp_smul_spdLog (P Q : Matrix.PosDefMatrix n) (t : ℝ) :
    (P.geodesic Q t : Matrix n n ℝ) =
      spdExp (P : Matrix n n ℝ) (t • spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ)) := by
  rw [Matrix.PosDefMatrix.coe_geodesic, spdExp_def, spdLog_def, Matrix.mul_smul, Matrix.smul_mul,
    rpow_neg_half_conj_half P.prop]

/-- Exact derivative of the geodesic `s ↦ (P.geodesic Q s : Matrix n n ℝ)` at `s = 0`: its initial
velocity vector is `spdLog P Q`. -/
theorem hasDerivAt_geodesic_zero (P Q : Matrix.PosDefMatrix n) :
    HasDerivAt (fun s : ℝ ↦ (P.geodesic Q s : Matrix n n ℝ))
      (spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ)) 0 := by
  let H := cfc Real.log ((P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) * (Q : Matrix n n ℝ) *
    (P : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)))
  have hderiv : HasDerivAt (fun s : ℝ ↦ (P.geodesic Q s : Matrix n n ℝ))
      ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ) * (NormedSpace.exp ((0 : ℝ) • H) * H) *
        (P : Matrix n n ℝ) ^ (1 / 2 : ℝ)) 0 := by
    simp only [Matrix.PosDefMatrix.coe_geodesic]
    exact ((hasDerivAt_exp_smul_const H 0).const_mul
      ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))).mul_const ((P : Matrix n n ℝ) ^ (1 / 2 : ℝ))
  simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, spdLog_def, H] using hderiv

/-- Initial velocity identity `deriv (fun s ↦ (P.geodesic Q s : Matrix n n ℝ)) 0 = spdLog P Q`. -/
theorem deriv_geodesic_zero_eq_spdLog (P Q : Matrix.PosDefMatrix n) :
    deriv (fun s : ℝ ↦ (P.geodesic Q s : Matrix n n ℝ)) 0 =
      spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ) :=
  (hasDerivAt_geodesic_zero P Q).deriv

/-- Squared affine-invariant Riemannian distance `dist P Q ^ 2` equals the `traceMetric` quadratic
form at `P` evaluated on the logarithmic tangent vector `spdLog P Q`. -/
theorem traceMetric_spdLog_eq_dist_sq (P Q : Matrix.PosDefMatrix n) :
    P.traceMetric (spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ))
      (spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ)) = dist P Q ^ 2 := by
  have hspeed := P.geodesic_speed Q 0
  rwa [P.geodesic_zero Q, deriv_geodesic_zero_eq_spdLog P Q] at hspeed

/-- Affine-invariant Riemannian distance expressed as the square root of `P.traceMetric` applied to
`spdLog P Q`. -/
theorem dist_eq_sqrt_traceMetric_spdLog (P Q : Matrix.PosDefMatrix n) :
    dist P Q =
      √(P.traceMetric (spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ))
        (spdLog (P : Matrix n n ℝ) (Q : Matrix n n ℝ))) := by
  rw [traceMetric_spdLog_eq_dist_sq, Real.sqrt_sq dist_nonneg]

end ManifoldAndGeodesic

/-! ### 4. Nearest-Snapshot Selection and Multivariate Lagrange Tangent-Space Interpolation -/

section TangentLagrangeInterpolation

/-- Squared standardized Euclidean parameter distance
`∑ l, ((θ₁ l - θ₂ l) / scale l)^2` between parameter vectors `θ₁, θ₂ : Fin d → ℝ`. -/
def standardizedParamDistSq {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) : ℝ :=
  ∑ l : Fin d, ((θ₁ l - θ₂ l) / scale l) ^ 2

theorem standardizedParamDistSq_def {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) :
    standardizedParamDistSq scale θ₁ θ₂ = ∑ l : Fin d, ((θ₁ l - θ₂ l) / scale l) ^ 2 := rfl

/-- Standardized Euclidean parameter distance `√(∑ l, ((θ₁ l - θ₂ l) / scale l)^2)`. -/
def standardizedParamDist {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) : ℝ :=
  √(standardizedParamDistSq scale θ₁ θ₂)

theorem standardizedParamDist_def {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) :
    standardizedParamDist scale θ₁ θ₂ = √(standardizedParamDistSq scale θ₁ θ₂) := rfl

theorem standardizedParamDist_nonneg {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) :
    0 ≤ standardizedParamDist scale θ₁ θ₂ :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem standardizedParamDist_self {d : ℕ} (scale : Fin d → ℝ) (θ : Fin d → ℝ) :
    standardizedParamDist scale θ θ = 0 := by
  simp [standardizedParamDist_def, standardizedParamDistSq_def]

theorem standardizedParamDist_comm {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ : Fin d → ℝ) :
    standardizedParamDist scale θ₁ θ₂ = standardizedParamDist scale θ₂ θ₁ := by
  rw [standardizedParamDist_def, standardizedParamDist_def, standardizedParamDistSq_def,
    standardizedParamDistSq_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- When all coordinate scales are nonzero, `standardizedParamDist scale θ₁ θ₂ = 0 ↔ θ₁ = θ₂`. -/
theorem standardizedParamDist_eq_zero_iff {d : ℕ} {scale : Fin d → ℝ}
    (hScale : ∀ l, scale l ≠ 0) (θ₁ θ₂ : Fin d → ℝ) :
    standardizedParamDist scale θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  rw [standardizedParamDist_def, standardizedParamDistSq_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ funext fun l ↦ ?_, fun h ↦ by subst h; simp⟩
  have hl := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h l (Finset.mem_univ l)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hl)).resolve_right (hScale l))

/-- Triangle inequality for `standardizedParamDist`. -/
theorem standardizedParamDist_triangle {d : ℕ} (scale : Fin d → ℝ) (θ₁ θ₂ θ₃ : Fin d → ℝ) :
    standardizedParamDist scale θ₁ θ₃ ≤
      standardizedParamDist scale θ₁ θ₂ + standardizedParamDist scale θ₂ θ₃ := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun l ↦ (θ₁ l - θ₂ l) / scale l
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun l ↦ (θ₂ l - θ₃ l) / scale l
  have huv : u + v = WithLp.toLp 2 fun l ↦ (θ₁ l - θ₃ l) / scale l := by
    ext l; simp [u, v]; ring
  have hnorm (w : Fin d → ℝ) : ‖WithLp.toLp 2 w‖ = √(∑ l : Fin d, w l ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
  have htr := norm_add_le u v
  rwa [huv, hnorm, hnorm, hnorm, ← standardizedParamDistSq_def, ← standardizedParamDistSq_def,
    ← standardizedParamDistSq_def, ← standardizedParamDist_def, ← standardizedParamDist_def,
    ← standardizedParamDist_def] at htr

/-- Predicate asserting that training index `i₀ : ι` minimizes the standardized Euclidean parameter
distance to `θTest` across all snapshots `θSnap : ι → Fin d → ℝ`. -/
def IsNearestParamSnapshot {ι : Type*} {d : ℕ} (scale : Fin d → ℝ)
    (θSnap : ι → Fin d → ℝ) (θTest : Fin d → ℝ) (i₀ : ι) : Prop :=
  ∀ i : ι, standardizedParamDist scale (θSnap i₀) θTest ≤
    standardizedParamDist scale (θSnap i) θTest

theorem isNearestParamSnapshot_def {ι : Type*} {d : ℕ} (scale : Fin d → ℝ)
    (θSnap : ι → Fin d → ℝ) (θTest : Fin d → ℝ) (i₀ : ι) :
    IsNearestParamSnapshot scale θSnap θTest i₀ =
      ∀ i : ι, standardizedParamDist scale (θSnap i₀) θTest ≤
        standardizedParamDist scale (θSnap i) θTest := rfl

@[simp, grind =]
theorem isNearestParamSnapshot_iff {ι : Type*} {d : ℕ} {scale : Fin d → ℝ}
    {θSnap : ι → Fin d → ℝ} {θTest : Fin d → ℝ} {i₀ : ι} :
    IsNearestParamSnapshot scale θSnap θTest i₀ ↔
      ∀ i : ι, standardizedParamDist scale (θSnap i₀) θTest ≤
        standardizedParamDist scale (θSnap i) θTest := Iff.rfl

/-- Every nonempty finite snapshot database admits a nearest parameter snapshot in the standardized
Euclidean sense. -/
theorem exists_isNearestParamSnapshot {ι : Type*} [Finite ι] [Nonempty ι] {d : ℕ}
    (scale : Fin d → ℝ) (θSnap : ι → Fin d → ℝ) (θTest : Fin d → ℝ) :
    ∃ i₀ : ι, IsNearestParamSnapshot scale θSnap θTest i₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i ↦ standardizedParamDist scale (θSnap i) θTest) Finset.univ_nonempty
  exact ⟨i₀, fun i ↦ hi₀ i (Finset.mem_univ i)⟩

/-- Tangent-space weighted SPD matrix interpolation anchored at `B₀`: maps each `B i` to the
symmetric tangent plane via `spdLog B₀`, forms the real linear combination `∑ i, w i • spdLog B₀
(B i)`, and maps back to the SPD manifold via `spdExp B₀`. -/
def spdTangentInterpolate {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (B₀ : Matrix n n ℝ) (w : ι → ℝ) (B : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  spdExp B₀ (∑ i : ι, w i • spdLog B₀ (B i))

theorem spdTangentInterpolate_def {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (B₀ : Matrix n n ℝ) (w : ι → ℝ) (B : ι → Matrix n n ℝ) :
    spdTangentInterpolate B₀ w B = spdExp B₀ (∑ i : ι, w i • spdLog B₀ (B i)) := rfl

/-- Unconditional positive-definiteness preservation of `spdTangentInterpolate`: for any positive
definite anchor `B₀`, any matrix family `B`, and arbitrary real weights `w : ι → ℝ` (including
negative weights), `(spdTangentInterpolate B₀ w B).PosDef` holds. -/
theorem posDef_spdTangentInterpolate {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (w : ι → ℝ) (B : ι → Matrix n n ℝ) :
    (spdTangentInterpolate B₀ w B).PosDef := by
  apply posDef_spdExp hB₀
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, (isHermitian_spdLog hB₀ (B i)).eq]

theorem isSymm_spdTangentInterpolate {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) (w : ι → ℝ) (B : ι → Matrix n n ℝ) :
    (spdTangentInterpolate B₀ w B).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_spdTangentInterpolate hB₀ w B).1

/-- Bundled `Matrix.PosDefMatrix` tangent-space interpolant for a family of SPD matrices. -/
def spdTangentInterpolatePosDef {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (P₀ : Matrix.PosDefMatrix n) (w : ι → ℝ) (P : ι → Matrix.PosDefMatrix n) :
    Matrix.PosDefMatrix n :=
  ⟨spdTangentInterpolate (P₀ : Matrix n n ℝ) w (fun i ↦ (P i : Matrix n n ℝ)),
    posDef_spdTangentInterpolate P₀.prop w _⟩

@[simp, grind =]
theorem coe_spdTangentInterpolatePosDef {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (P₀ : Matrix.PosDefMatrix n) (w : ι → ℝ) (P : ι → Matrix.PosDefMatrix n) :
    (spdTangentInterpolatePosDef P₀ w P : Matrix n n ℝ) =
      spdTangentInterpolate (P₀ : Matrix n n ℝ) w (fun i ↦ (P i : Matrix n n ℝ)) := rfl

/-- Kronecker-delta weight reproduction: if `w i₀ = 1` and `w i = 0` for `i ≠ i₀`, then
`spdTangentInterpolate B₀ w B = B i₀` for every SPD anchor `B₀` whenever `(B i₀).PosDef`. -/
theorem spdTangentInterpolate_eq_of_eq_ite {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {B₀ : Matrix n n ℝ} (hB₀ : B₀.PosDef) {w : ι → ℝ}
    {B : ι → Matrix n n ℝ} {i₀ : ι} (hw : ∀ i, w i = if i = i₀ then 1 else 0)
    (hBi₀ : (B i₀).PosDef) :
    spdTangentInterpolate B₀ w B = B i₀ := by
  rw [spdTangentInterpolate_def, Finset.sum_eq_single i₀]
  · rw [hw i₀, ite_eq_left rfl, one_smul, spdExp_spdLog hB₀ hBi₀]
  · intro i _ hi
    rw [hw i, ite_eq_right hi, zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i₀))

/-- Constant SPD family reproduction: whenever `∑ i, w i = 1`, `spdTangentInterpolate` reproduces
a constant SPD matrix `BConst` regardless of the anchor `B₀`. -/
theorem spdTangentInterpolate_const {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {B₀ BConst : Matrix n n ℝ} (hB₀ : B₀.PosDef) (hB : BConst.PosDef) {w : ι → ℝ}
    (hw : ∑ i : ι, w i = 1) :
    spdTangentInterpolate B₀ w (fun _ ↦ BConst) = BConst := by
  rw [spdTangentInterpolate_def, ← Finset.sum_smul, hw, one_smul, spdExp_spdLog hB₀ hB]

/-- Tensor-product grid parameter node `l ↦ nodes l (idx l)` in `Fin d → ℝ`. -/
def multivarGridNode {d deg : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (idx : Fin d → Fin (deg + 1)) : Fin d → ℝ :=
  fun l ↦ nodes l (idx l)

theorem multivarGridNode_def {d deg : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (idx : Fin d → Fin (deg + 1)) :
    multivarGridNode nodes idx = fun l ↦ nodes l (idx l) := rfl

@[simp, grind =]
theorem multivarGridNode_apply {d deg : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (idx : Fin d → Fin (deg + 1)) (l : Fin d) :
    multivarGridNode nodes idx l = nodes l (idx l) := rfl

/-- Multivariate tensor-product Lagrange basis weight `∏ l, L_{idx l}(θ l)` of coordinatewise
polynomial degree `deg` built from `Lagrange.basis`. -/
def multivarLagrangeBasis {d deg : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (idx : Fin d → Fin (deg + 1)) (θ : Fin d → ℝ) : ℝ :=
  ∏ l : Fin d, (Lagrange.basis Finset.univ (nodes l) (idx l)).eval (θ l)

theorem multivarLagrangeBasis_def {d deg : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (idx : Fin d → Fin (deg + 1)) (θ : Fin d → ℝ) :
    multivarLagrangeBasis nodes idx θ =
      ∏ l : Fin d, (Lagrange.basis Finset.univ (nodes l) (idx l)).eval (θ l) := rfl

/-- Second-order (`deg = 2`, three nodes per coordinate) multivariate tensor-product Lagrange basis
weight. -/
abbrev secondOrderLagrangeBasis {d : ℕ} (nodes : Fin d → Fin 3 → ℝ)
    (idx : Fin d → Fin 3) (θ : Fin d → ℝ) : ℝ :=
  multivarLagrangeBasis (deg := 2) nodes idx θ

/-- Diagonal nodal property `multivarLagrangeBasis nodes idx (multivarGridNode nodes idx) = 1` for
coordinatewise injective nodes. -/
@[simp, grind =]
theorem multivarLagrangeBasis_self {d deg : ℕ} {nodes : Fin d → Fin (deg + 1) → ℝ}
    (hInj : ∀ l, Function.Injective (nodes l)) (idx : Fin d → Fin (deg + 1)) :
    multivarLagrangeBasis nodes idx (multivarGridNode nodes idx) = 1 := by
  rw [multivarLagrangeBasis_def]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  exact Lagrange.eval_basis_self (hInj l).injOn (Finset.mem_univ (idx l))

/-- Off-diagonal nodal vanishing `multivarLagrangeBasis nodes idx (multivarGridNode nodes idx') = 0`
for `idx ≠ idx'`. -/
theorem multivarLagrangeBasis_of_ne {d deg : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    {idx idx' : Fin d → Fin (deg + 1)} (hNe : idx ≠ idx') :
    multivarLagrangeBasis nodes idx (multivarGridNode nodes idx') = 0 := by
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hNe
  rw [multivarLagrangeBasis_def]
  exact Finset.prod_eq_zero (Finset.mem_univ l₀)
    (Lagrange.eval_basis_of_ne hl₀ (Finset.mem_univ (idx' l₀)))

/-- Kronecker-delta nodal property of `multivarLagrangeBasis` across all tensor-grid nodes. -/
theorem multivarLagrangeBasis_gridNode {d deg : ℕ} {nodes : Fin d → Fin (deg + 1) → ℝ}
    (hInj : ∀ l, Function.Injective (nodes l)) (idx idx' : Fin d → Fin (deg + 1)) :
    multivarLagrangeBasis nodes idx (multivarGridNode nodes idx') =
      if idx = idx' then 1 else 0 := by
  split_ifs with h
  · subst h; exact multivarLagrangeBasis_self hInj idx
  · exact multivarLagrangeBasis_of_ne nodes h

/-- Partition of unity: `∑ idx, multivarLagrangeBasis nodes idx θ = 1` for every `θ : Fin d → ℝ`
whenever each coordinate node family `nodes l` is injective. -/
theorem sum_multivarLagrangeBasis {d deg : ℕ} {nodes : Fin d → Fin (deg + 1) → ℝ}
    (hInj : ∀ l, Function.Injective (nodes l)) (θ : Fin d → ℝ) :
    ∑ idx : Fin d → Fin (deg + 1), multivarLagrangeBasis nodes idx θ = 1 := by
  have hpi : (Fintype.piFinset fun _ : Fin d ↦ (Finset.univ : Finset (Fin (deg + 1)))) =
      Finset.univ := by ext idx; simp
  simp_rw [multivarLagrangeBasis_def]
  rw [← hpi, Finset.sum_prod_piFinset Finset.univ
    (fun l j ↦ (Lagrange.basis Finset.univ (nodes l) j).eval (θ l))]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  rw [← Polynomial.eval_finsetSum,
    Lagrange.sum_basis (hInj l).injOn Finset.univ_nonempty, Polynomial.eval_one]

/-- Euclidean-space weighted linear interpolation `∑ i, w i • fSnap i` of reduced right-hand-side
vectors `fSnap : ι → Fin k → ℝ`. -/
def euclideanRomRhsInterpolate {ι : Type*} [Fintype ι] {k : ℕ}
    (w : ι → ℝ) (fSnap : ι → Fin k → ℝ) : Fin k → ℝ :=
  ∑ i : ι, w i • fSnap i

theorem euclideanRomRhsInterpolate_def {ι : Type*} [Fintype ι] {k : ℕ}
    (w : ι → ℝ) (fSnap : ι → Fin k → ℝ) :
    euclideanRomRhsInterpolate w fSnap = ∑ i : ι, w i • fSnap i := rfl

/-- Multivariate Lagrange tangent-space interpolant for the parametric reduced normal matrix
`B̃(θ)`. -/
def spdMultivarLagrangeMatrix {d deg k : ℕ} (B₀ : Matrix (Fin k) (Fin k) ℝ)
    (nodes : Fin d → Fin (deg + 1) → ℝ)
    (BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ)
    (θ : Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  spdTangentInterpolate B₀ (fun idx ↦ multivarLagrangeBasis nodes idx θ) BSnap

theorem spdMultivarLagrangeMatrix_def {d deg k : ℕ} (B₀ : Matrix (Fin k) (Fin k) ℝ)
    (nodes : Fin d → Fin (deg + 1) → ℝ)
    (BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ)
    (θ : Fin d → ℝ) :
    spdMultivarLagrangeMatrix B₀ nodes BSnap θ =
      spdTangentInterpolate B₀ (fun idx ↦ multivarLagrangeBasis nodes idx θ) BSnap := rfl

/-- Multivariate Lagrange Euclidean-space interpolant for the parametric reduced right-hand side
`f̃(θ)`. -/
def spdMultivarLagrangeRhs {d deg k : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (fSnap : (Fin d → Fin (deg + 1)) → Fin k → ℝ) (θ : Fin d → ℝ) : Fin k → ℝ :=
  euclideanRomRhsInterpolate (fun idx ↦ multivarLagrangeBasis nodes idx θ) fSnap

theorem spdMultivarLagrangeRhs_def {d deg k : ℕ} (nodes : Fin d → Fin (deg + 1) → ℝ)
    (fSnap : (Fin d → Fin (deg + 1)) → Fin k → ℝ) (θ : Fin d → ℝ) :
    spdMultivarLagrangeRhs nodes fSnap θ =
      euclideanRomRhsInterpolate (fun idx ↦ multivarLagrangeBasis nodes idx θ) fSnap := rfl

/-- Combined parametric ROM interpolant `(B̃(θ), f̃(θ))` pairing tangent-space multivariate Lagrange
interpolation of `B̃` with Euclidean multivariate Lagrange interpolation of `f̃`. -/
def spdMultivarLagrangeRom {d deg k : ℕ} (B₀ : Matrix (Fin k) (Fin k) ℝ)
    (nodes : Fin d → Fin (deg + 1) → ℝ)
    (BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ)
    (fSnap : (Fin d → Fin (deg + 1)) → Fin k → ℝ)
    (θ : Fin d → ℝ) : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) :=
  (spdMultivarLagrangeMatrix B₀ nodes BSnap θ, spdMultivarLagrangeRhs nodes fSnap θ)

theorem spdMultivarLagrangeRom_def {d deg k : ℕ} (B₀ : Matrix (Fin k) (Fin k) ℝ)
    (nodes : Fin d → Fin (deg + 1) → ℝ)
    (BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ)
    (fSnap : (Fin d → Fin (deg + 1)) → Fin k → ℝ) (θ : Fin d → ℝ) :
    spdMultivarLagrangeRom B₀ nodes BSnap fSnap θ =
      (spdMultivarLagrangeMatrix B₀ nodes BSnap θ, spdMultivarLagrangeRhs nodes fSnap θ) := rfl

/-- Every multivariate Lagrange tangent-space interpolated matrix `spdMultivarLagrangeMatrix B₀
nodes BSnap θ` is symmetric positive definite at every test parameter `θ`, even where Lagrange
basis polynomials take negative values. -/
theorem posDef_spdMultivarLagrangeMatrix {d deg k : ℕ} {B₀ : Matrix (Fin k) (Fin k) ℝ}
    (hB₀ : B₀.PosDef) (nodes : Fin d → Fin (deg + 1) → ℝ)
    (BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ) (θ : Fin d → ℝ) :
    (spdMultivarLagrangeMatrix B₀ nodes BSnap θ).PosDef :=
  posDef_spdTangentInterpolate hB₀ _ BSnap

/-- Exact snapshot reproduction of `spdMultivarLagrangeRom` at every training parameter node
`multivarGridNode nodes idx₀`, independent of which SPD anchor `B₀` is selected, together with
global positive definiteness across the entire parameter space. -/
theorem spdMultivarLagrangeRom_gridNode {d deg k : ℕ} {B₀ : Matrix (Fin k) (Fin k) ℝ}
    (hB₀ : B₀.PosDef) {nodes : Fin d → Fin (deg + 1) → ℝ}
    (hInj : ∀ l, Function.Injective (nodes l))
    {BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ}
    (hBSnap : ∀ idx, (BSnap idx).PosDef)
    (fSnap : (Fin d → Fin (deg + 1)) → Fin k → ℝ) :
    (∀ θ : Fin d → ℝ, (spdMultivarLagrangeRom B₀ nodes BSnap fSnap θ).1.PosDef) ∧
    (∀ idx₀ : Fin d → Fin (deg + 1),
      spdMultivarLagrangeRom B₀ nodes BSnap fSnap (multivarGridNode nodes idx₀) =
        (BSnap idx₀, fSnap idx₀)) := by
  refine ⟨posDef_spdMultivarLagrangeMatrix hB₀ nodes BSnap, fun idx₀ ↦ Prod.ext ?_ ?_⟩
  · exact spdTangentInterpolate_eq_of_eq_ite hB₀
      (fun idx ↦ multivarLagrangeBasis_gridNode hInj idx idx₀) (hBSnap idx₀)
  · rw [spdMultivarLagrangeRom_def, spdMultivarLagrangeRhs_def, euclideanRomRhsInterpolate_def,
      Finset.sum_eq_single idx₀]
    · rw [multivarLagrangeBasis_self hInj idx₀, one_smul]
    · intro idx _ hne; rw [multivarLagrangeBasis_of_ne nodes hne, zero_smul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ idx₀))

/-- Anchor invariance on constant SPD families: if `BSnap` is constant equal to `BConst`, then
`spdMultivarLagrangeMatrix B₀ nodes (fun _ ↦ BConst) θ = BConst` for every `θ` and every SPD
anchor `B₀`. -/
theorem spdMultivarLagrangeMatrix_const {d deg k : ℕ} {B₀ BConst : Matrix (Fin k) (Fin k) ℝ}
    (hB₀ : B₀.PosDef) (hB : BConst.PosDef) {nodes : Fin d → Fin (deg + 1) → ℝ}
    (hInj : ∀ l, Function.Injective (nodes l)) (θ : Fin d → ℝ) :
    spdMultivarLagrangeMatrix B₀ nodes (fun _ ↦ BConst) θ = BConst :=
  spdTangentInterpolate_const hB₀ hB (sum_multivarLagrangeBasis hInj θ)

/-- Online solvability of the interpolated constrained ROM optimization problem: because
`spdMultivarLagrangeRom` preserves positive definiteness at every test parameter `θ`, the
interpolated `romObjective` attains a global constrained minimizer on any closed nonempty feasible
set. -/
theorem exists_constrained_minimizer_spdMultivarLagrangeRom {d deg k : ℕ} {β : Type*} [Zero β]
    {B₀ : Matrix (Fin k) (Fin k) ℝ} (hB₀ : B₀.PosDef)
    (nodes : Fin d → Fin (deg + 1) → ℝ)
    (BSnap : (Fin d → Fin (deg + 1)) → Matrix (Fin k) (Fin k) ℝ)
    (fSnap : (Fin d → Fin (deg + 1)) → Fin k → ℝ) (θ : Fin d → ℝ)
    {P : (Fin k → ℝ) → β} (hClosed : IsClosed {yRed | P yRed = 0})
    (hNonempty : {yRed | P yRed = 0}.Nonempty) :
    ∃ yStar : Fin k → ℝ, P yStar = 0 ∧
      ∀ yRed : Fin k → ℝ, P yRed = 0 →
        romObjective (spdMultivarLagrangeRom B₀ nodes BSnap fSnap θ).1
          (spdMultivarLagrangeRom B₀ nodes BSnap fSnap θ).2 yStar ≤
        romObjective (spdMultivarLagrangeRom B₀ nodes BSnap fSnap θ).1
          (spdMultivarLagrangeRom B₀ nodes BSnap fSnap θ).2 yRed :=
  exists_constrained_minimizer_romObjective
    (posDef_spdMultivarLagrangeMatrix hB₀ nodes BSnap θ) _ hClosed hNonempty

end TangentLagrangeInterpolation

/-! ### 5. Failure of Direct Element-Wise Second-Order Lagrange Interpolation on `SPD(2)` -/

section DirectLagrangeFailure

/-- Three distinct univariate parameter nodes `0, 1, 2` for second-order Lagrange interpolation. -/
def lagrangeNodesThree : Fin 3 → ℝ := ![0, 1, 2]

/-- Interior test parameter `θ̂ = 3 / 2 ∈ (0, 2)` lying strictly inside the training interval. -/
def lagrangeTestParam : ℝ := 3 / 2

/-- Injectivity of `lagrangeNodesThree`. -/
theorem injective_lagrangeNodesThree : Function.Injective lagrangeNodesThree := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp [lagrangeNodesThree] at hij ⊢

/-- `lagrangeTestParam = 3 / 2` lies strictly between the extreme training nodes `0` and `2`. -/
theorem lagrangeTestParam_mem_Ioo :
    lagrangeTestParam ∈ Set.Ioo (lagrangeNodesThree 0) (lagrangeNodesThree 2) := by
  norm_num [lagrangeTestParam, lagrangeNodesThree]

/-- Three `2 × 2` symmetric positive definite snapshot matrices on `Fin 2`, including off-diagonal
coupling at node `0`. -/
def spdLagrangeSnapshotsFin2 : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![20, 4], ![4, 20]]
  | 1 => Matrix.of ![![1, 0], ![0, 2]]
  | 2 => Matrix.of ![![2, 0], ![0, 1]]

private lemma sq_sum_pos_fin2 {x : Fin 2 → ℝ} (hx : x ≠ 0) : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]

/-- Every snapshot matrix in `spdLagrangeSnapshotsFin2` is symmetric positive definite. -/
theorem posDef_spdLagrangeSnapshotsFin2 (m : Fin 3) : (spdLagrangeSnapshotsFin2 m).PosDef := by
  fin_cases m
  · change (spdLagrangeSnapshotsFin2 0).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [spdLagrangeSnapshotsFin2]) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (spdLagrangeSnapshotsFin2 0 *ᵥ x) =
        16 * ((x 0) ^ 2 + (x 1) ^ 2) + 4 * (x 0 + x 1) ^ 2 := by
      simp [spdLagrangeSnapshotsFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith [hq, sq_sum_pos_fin2 hx, sq_nonneg (x 0 + x 1)]
  · change (spdLagrangeSnapshotsFin2 1).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [spdLagrangeSnapshotsFin2]) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (spdLagrangeSnapshotsFin2 1 *ᵥ x) = (x 0) ^ 2 + 2 * (x 1) ^ 2 := by
      simp [spdLagrangeSnapshotsFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith [hq, sq_sum_pos_fin2 hx, sq_nonneg (x 1)]
  · change (spdLagrangeSnapshotsFin2 2).PosDef
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [spdLagrangeSnapshotsFin2]) fun x hx ↦ ?_
    have hq : star x ⬝ᵥ (spdLagrangeSnapshotsFin2 2 *ᵥ x) = 2 * (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [spdLagrangeSnapshotsFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    nlinarith [hq, sq_sum_pos_fin2 hx, sq_nonneg (x 0)]

/-- Exact values of the three second-order Lagrange basis polynomials at `θ̂ = 3 / 2`:
`L_0(3/2) = -1/8 < 0`, `L_1(3/2) = 3/4`, and `L_2(3/2) = 3/8`. -/
theorem eval_lagrange_basis_lagrangeTestParam :
    (Lagrange.basis Finset.univ lagrangeNodesThree 0).eval lagrangeTestParam = -(1 / 8 : ℝ) ∧
    (Lagrange.basis Finset.univ lagrangeNodesThree 1).eval lagrangeTestParam = (3 / 4 : ℝ) ∧
    (Lagrange.basis Finset.univ lagrangeNodesThree 2).eval lagrangeTestParam = (3 / 8 : ℝ) := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by
    ext j; fin_cases j <;> simp
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by
    ext j; fin_cases j <;> simp
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by
    ext j; fin_cases j <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ 0)
        (by norm_num [lagrangeTestParam, lagrangeNodesThree]),
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, Lagrange.eval_nodal,
      Fin.prod_univ_three, he0, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [lagrangeTestParam, lagrangeNodesThree]
  · rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ 1)
        (by norm_num [lagrangeTestParam, lagrangeNodesThree]),
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, Lagrange.eval_nodal,
      Fin.prod_univ_three, he1, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [lagrangeTestParam, lagrangeNodesThree]
  · rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ 2)
        (by norm_num [lagrangeTestParam, lagrangeNodesThree]),
      Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, Lagrange.eval_nodal,
      Fin.prod_univ_three, he2, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [lagrangeTestParam, lagrangeNodesThree]

/-- Direct element-wise second-order Lagrange matrix interpolant on `SPD(2)` evaluated at the
interior parameter `lagrangeTestParam = 3 / 2`. -/
def directLagrangeInterpolateFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ m : Fin 3,
    (Lagrange.basis Finset.univ lagrangeNodesThree m).eval lagrangeTestParam •
      spdLagrangeSnapshotsFin2 m

theorem directLagrangeInterpolateFin2_def :
    directLagrangeInterpolateFin2 =
      ∑ m : Fin 3,
        (Lagrange.basis Finset.univ lagrangeNodesThree m).eval lagrangeTestParam •
          spdLagrangeSnapshotsFin2 m := rfl

/-- Direct element-wise second-order Lagrange interpolation of `spdLagrangeSnapshotsFin2` at
`θ̂ = 3 / 2` leaves even the positive semidefinite cone (`(0, 0)` entry equals `-1 < 0`). -/
theorem not_posSemidef_directLagrangeInterpolateFin2 :
    ¬ directLagrangeInterpolateFin2.PosSemidef := by
  intro hPsd
  obtain ⟨h0, h1, h2⟩ := eval_lagrange_basis_lagrangeTestParam
  have hnn := hPsd.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
  have hval : star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (directLagrangeInterpolateFin2 *ᵥ ![1, 0]) = -1 := by
    rw [directLagrangeInterpolateFin2_def, Fin.sum_univ_three, h0, h1, h2]
    simp [spdLagrangeSnapshotsFin2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  linarith

/-- Direct element-wise second-order Lagrange interpolation at `θ̂ = 3 / 2` fails to produce a
symmetric positive definite matrix. -/
theorem not_posDef_directLagrangeInterpolateFin2 :
    ¬ directLagrangeInterpolateFin2.PosDef :=
  fun hPd ↦ not_posSemidef_directLagrangeInterpolateFin2 hPd.posSemidef

/-- Contrast theorem between direct element-wise and Riemannian tangent-space second-order Lagrange
interpolation on `SPD(2)`: at the interior test point `θ̂ = 3 / 2 ∈ (0, 2)`, the first Lagrange
weight is negative (`-1 / 8 < 0`) so direct Euclidean entrywise interpolation leaves the positive
semidefinite and positive definite cones, whereas `spdTangentInterpolate` with the exact same
Lagrange weights remains strictly inside `SPD(2)` for every SPD anchor (including `B_0`, `B_1`,
`B_2`). -/
theorem direct_lagrange_fails_while_tangent_preserves_posDef :
    Function.Injective lagrangeNodesThree ∧
    lagrangeTestParam ∈ Set.Ioo (lagrangeNodesThree 0) (lagrangeNodesThree 2) ∧
    (Lagrange.basis Finset.univ lagrangeNodesThree 0).eval lagrangeTestParam < 0 ∧
    (∀ m : Fin 3, (spdLagrangeSnapshotsFin2 m).PosDef) ∧
    ¬ (∑ m : Fin 3,
        (Lagrange.basis Finset.univ lagrangeNodesThree m).eval lagrangeTestParam •
          spdLagrangeSnapshotsFin2 m).PosSemidef ∧
    ¬ (∑ m : Fin 3,
        (Lagrange.basis Finset.univ lagrangeNodesThree m).eval lagrangeTestParam •
          spdLagrangeSnapshotsFin2 m).PosDef ∧
    (spdTangentInterpolate (spdLagrangeSnapshotsFin2 0)
      (fun m ↦ (Lagrange.basis Finset.univ lagrangeNodesThree m).eval lagrangeTestParam)
      spdLagrangeSnapshotsFin2).PosDef ∧
    (spdTangentInterpolate (spdLagrangeSnapshotsFin2 1)
      (fun m ↦ (Lagrange.basis Finset.univ lagrangeNodesThree m).eval lagrangeTestParam)
      spdLagrangeSnapshotsFin2).PosDef := by
  obtain ⟨h0, _, _⟩ := eval_lagrange_basis_lagrangeTestParam
  exact ⟨injective_lagrangeNodesThree, lagrangeTestParam_mem_Ioo, by rw [h0]; norm_num,
    posDef_spdLagrangeSnapshotsFin2, not_posSemidef_directLagrangeInterpolateFin2,
    not_posDef_directLagrangeInterpolateFin2,
    posDef_spdTangentInterpolate (posDef_spdLagrangeSnapshotsFin2 0) _ spdLagrangeSnapshotsFin2,
    posDef_spdTangentInterpolate (posDef_spdLagrangeSnapshotsFin2 1) _ spdLagrangeSnapshotsFin2⟩

end DirectLagrangeFailure

end Papers.arxiv_1811_05765
