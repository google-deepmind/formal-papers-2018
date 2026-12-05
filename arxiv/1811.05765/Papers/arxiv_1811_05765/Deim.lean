module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, "Koopman-Based
   Approach to Non-intrusive Projection-Based Reduced-Order Modeling with Black-Box
   High-Fidelity Models. Part II: Application", arXiv:1811.05765 (v1),
   https://arxiv.org/abs/1811.05765v1, DOI: https://doi.org/10.2514/1.J058744. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Papers.arxiv_1811_05765.CompressibleEuler
public import Papers.arxiv_1811_05765.CstParameterization
public import Papers.arxiv_1811_05765.KoopmanRom

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Empirical Interpolation Method (DEIM) and End-to-End Compressible Euler ROM

This module formalizes the Discrete Empirical Interpolation Method (DEIM) for non-intrusive
reduced-order nonlinear constraint evaluation, reduced-space componentwise nonlinearity
compression, DEIM hyper-reduction of the discrete compressible Euler closure residual with
co-basis collapse, and an end-to-end multi-cell two-dimensional compressible Euler + Koopman-ROM +
CST + DEIM synthesis under standard Lean axioms.

## Main declarations

- **DEIM row extraction, coefficient solve, oblique projection, and greedy error bounds**:
  `deimRowExtract`, `deimSubmatrix`, `deimCoeffs`,
  `transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract`,
  `transpose_deimSelectionMatrix_mul_eq_deimSubmatrix`,
  `deimSubmatrix_mulVec_deimCoeffs`, `deim_coeff_eq_iff`, `existsUnique_deim_coeff_eq`,
  `mulVec_deimCoeffs_eq_deimProj`, `deimProj_exact_of_mem_range`,
  `deimRowExtract_deimProj_eq`, `isQOrthonormal_one_iff_isOrthonormalCols`,
  `isUnit_deimSubmatrix_deimIndices_of_isOrthonormalCols`,
  `deim_euclidean_error_bound`, `deim_greedy_error_bound`.
- **Reduced-space componentwise nonlinearity compression**:
  `deimPrecomputedMatrix`, `deimReducedNonlinear`, `deimReducedHomogeneous`,
  `deimReducedNonlinear_comm_deimProj`, `deimReducedHomogeneous_comm_deimProj`,
  `deimReducedNonlinear_exact_of_mem_range`, `deimReducedHomogeneous_exact_of_mem_range`.
- **DEIM reduction of the first discrete compressible Euler closure constraint**:
  `eulerDiscreteConstraintH1`, `eulerDiscreteConstraintH1_eq_eulerClosureResidual_zero`,
  `eulerClosureFCons`, `closureResidual_eulerClosureFCons_eq`,
  `eulerDeimReducedH1`, `eulerDeimReducedH1_eq_transpose_mulVec_sub_deimProj`,
  `eulerDeimReducedH1_sub_exact_excess`, `deimPrecomputedMatrix_self_eq_inv`,
  `eulerDeimReducedH1_self_eq`, `eulerDeimReducedH1_exact_of_mem_range`,
  `eulerDeimReducedH1_self_eq_zero_of_consistent`,
  `eulerDeimReducedH1_self_eq_zero_of_observables`.
- **End-to-end multi-cell 2D compressible Euler + Koopman-ROM + CST + DEIM witness**:
  `eulerWitnessState`, `eulerWitnessGx`, `eulerWitnessGy`, `eulerWitnessRhs`,
  `eulerWitnessPodBasis`, `eulerWitnessReducedCoords`, `eulerWitnessDeimIndices5`,
  `eulerWitnessCstAirfoil`, `euler_koopman_rom_deim_joint_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1811.05765v1`), Appendix C
(, lines 917–964), synthesized end-to-end with Section II.A,
Section III.A, and Appendix A:
- Lines 920–941, Eqs. (34)–(37): `deimRowExtract`, `deimSubmatrix`, `deimCoeffs`,
  `deim_coeff_eq_iff`, `existsUnique_deim_coeff_eq`, `mulVec_deimCoeffs_eq_deimProj`,
  `deimProj_exact_of_mem_range`, `deimRowExtract_deimProj_eq`, `deim_euclidean_error_bound`,
  `deim_greedy_error_bound`.
- Lines 943–950, Eq. (38): `deimPrecomputedMatrix`, `deimReducedNonlinear`,
  `deimReducedHomogeneous`, `deimReducedNonlinear_comm_deimProj`,
  `deimReducedNonlinear_exact_of_mem_range` (note: line 943 contains a minor prose transpose slip
  writing $\mathbf{u} = \Phi_k^\top \tilde{\mathbf{u}}$ before immediately writing the
  dimensionally consistent $\mathbf{f}(\mathbf{P}^\top \Phi_k \tilde{\mathbf{u}})$ in Eq. (38) on
  line 946, matching $\mathbf{u} = \Phi_k \tilde{\mathbf{u}}$ from Section II.A).
- Lines 951–964, Eqs. (39)–(40) and line 963: `eulerDiscreteConstraintH1`,
  `eulerDiscreteConstraintH1_eq_eulerClosureResidual_zero`, `eulerDeimReducedH1`,
  `eulerDeimReducedH1_eq_transpose_mulVec_sub_deimProj`, `eulerDeimReducedH1_sub_exact_excess`,
  `deimPrecomputedMatrix_self_eq_inv`, `eulerDeimReducedH1_self_eq`,
  `eulerDeimReducedH1_self_eq_zero_of_consistent`.
- End-to-end multi-cell (`nGrid = 2`, $\gamma = 7/5$, $S = 4$, $O = 8$) synthesis:
  `euler_koopman_rom_deim_joint_witness`.

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators

noncomputable section

namespace Papers.arxiv_1811_05765

/-! ### 1. DEIM Row Extraction, Coefficient System, Oblique Projection, and Greedy Error Bounds -/

section DeimRowAndCoeffs

/-- Row-extraction operator $\mathbf{v}(\varrho) = \mathbf{v} \circ \varrho$ evaluating a full-grid
vector `v : Fin nGrid → ℝ` at the `q` DEIM interpolation indices `ϱ : Fin q → Fin nGrid`. -/
def deimRowExtract {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) (v : Fin nGrid → ℝ) : Fin q → ℝ :=
  v ∘ ϱ

theorem deimRowExtract_def {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) (v : Fin nGrid → ℝ) :
    deimRowExtract ϱ v = v ∘ ϱ := by rfl

@[simp, grind =]
theorem deimRowExtract_apply {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) (v : Fin nGrid → ℝ)
    (j : Fin q) : deimRowExtract ϱ v j = v (ϱ j) := by rfl

@[simp, grind =]
theorem deimRowExtract_zero {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) :
    deimRowExtract ϱ 0 = 0 := by rfl

theorem deimRowExtract_add {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) (u v : Fin nGrid → ℝ) :
    deimRowExtract ϱ (u + v) = deimRowExtract ϱ u + deimRowExtract ϱ v := by rfl

theorem deimRowExtract_sub {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) (u v : Fin nGrid → ℝ) :
    deimRowExtract ϱ (u - v) = deimRowExtract ϱ u - deimRowExtract ϱ v := by rfl

theorem deimRowExtract_smul {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid) (c : ℝ) (v : Fin nGrid → ℝ) :
    deimRowExtract ϱ (c • v) = c • deimRowExtract ϱ v := by rfl

/-- Row-extracted submatrix $\mathbf{X}(\varrho, :) \in \mathbb{R}^{q \times r}$ formed by
selecting the rows of `X : Matrix (Fin nGrid) (Fin r) ℝ` indexed by `ϱ : Fin q → Fin nGrid`. -/
def deimSubmatrix {q nGrid r : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin r) ℝ) : Matrix (Fin q) (Fin r) ℝ :=
  X.submatrix ϱ id

theorem deimSubmatrix_def {q nGrid r : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin r) ℝ) :
    deimSubmatrix ϱ X = X.submatrix ϱ id := by rfl

@[simp, grind =]
theorem deimSubmatrix_apply {q nGrid r : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin r) ℝ) (j : Fin q) (l : Fin r) :
    deimSubmatrix ϱ X j l = X (ϱ j) l := by rfl

/-- Left-multiplying a grid vector `v` by `(Matrix.deimSelectionMatrix ϱ)ᵀ` extracts the `ϱ` rows:
$\mathbf{P}^\top \mathbf{v} = \mathbf{v}(\varrho)$. -/
theorem transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract {q nGrid : ℕ}
    (ϱ : Fin q → Fin nGrid) (v : Fin nGrid → ℝ) :
    (Matrix.deimSelectionMatrix ϱ)ᵀ *ᵥ v = deimRowExtract ϱ v := by
  rw [Matrix.transpose_deimSelectionMatrix_mulVec, deimRowExtract_def]

/-- Left-multiplying a matrix `X` by `(Matrix.deimSelectionMatrix ϱ)ᵀ` extracts the `ϱ` rows of
`X`: $\mathbf{P}^\top \mathbf{X} = \mathbf{X}(\varrho, :)$. -/
theorem transpose_deimSelectionMatrix_mul_eq_deimSubmatrix {q nGrid r : ℕ}
    (ϱ : Fin q → Fin nGrid) (X : Matrix (Fin nGrid) (Fin r) ℝ) :
    (Matrix.deimSelectionMatrix ϱ)ᵀ * X = deimSubmatrix ϱ X := by
  rw [Matrix.transpose_deimSelectionMatrix_mul, deimSubmatrix_def]

/-- Row extraction commutes with matrix-vector multiplication:
$(\mathbf{X} \mathbf{c})(\varrho) = \mathbf{X}(\varrho, :) \mathbf{c}$. -/
@[simp, grind =]
theorem deimRowExtract_mulVec {q nGrid r : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin r) ℝ) (c : Fin r → ℝ) :
    deimRowExtract ϱ (X *ᵥ c) = deimSubmatrix ϱ X *ᵥ c := by
  rw [← transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract, Matrix.mulVec_mulVec,
    transpose_deimSelectionMatrix_mul_eq_deimSubmatrix]

/-- DEIM expansion coefficient vector
$\mathbf{c} = [\mathbf{X}(\varrho, :)]^{-1} \mathbf{f}(\varrho)$ solving the $q \times q$
interpolation equation $(\mathbf{P}^\top \mathbf{X}) \mathbf{c} = \mathbf{P}^\top \mathbf{f}$. -/
def deimCoeffs {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (f : Fin nGrid → ℝ) : Fin q → ℝ :=
  (deimSubmatrix ϱ X)⁻¹ *ᵥ deimRowExtract ϱ f

theorem deimCoeffs_def {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (f : Fin nGrid → ℝ) :
    deimCoeffs ϱ X f = (deimSubmatrix ϱ X)⁻¹ *ᵥ deimRowExtract ϱ f := by rfl

@[simp, grind =]
theorem deimCoeffs_zero {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) :
    deimCoeffs ϱ X 0 = 0 := by
  rw [deimCoeffs_def, deimRowExtract_zero, Matrix.mulVec_zero]

theorem deimCoeffs_add {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (f g : Fin nGrid → ℝ) :
    deimCoeffs ϱ X (f + g) = deimCoeffs ϱ X f + deimCoeffs ϱ X g := by
  rw [deimCoeffs_def, deimCoeffs_def, deimCoeffs_def, deimRowExtract_add, Matrix.mulVec_add]

theorem deimCoeffs_smul {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (a : ℝ) (f : Fin nGrid → ℝ) :
    deimCoeffs ϱ X (a • f) = a • deimCoeffs ϱ X f := by
  rw [deimCoeffs_def, deimCoeffs_def, deimRowExtract_smul, Matrix.mulVec_smul]

/-- When `deimSubmatrix ϱ X` is invertible, `deimCoeffs ϱ X f` satisfies the $q \times q$ row
equation $\mathbf{X}(\varrho, :) \mathbf{c} = \mathbf{f}(\varrho)$. -/
theorem deimSubmatrix_mulVec_deimCoeffs {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    (f : Fin nGrid → ℝ) :
    deimSubmatrix ϱ X *ᵥ deimCoeffs ϱ X f = deimRowExtract ϱ f := by
  rw [deimCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-- Recovering exact basis coordinates: if $\mathbf{f} = \mathbf{X} \mathbf{a}$ and
`deimSubmatrix ϱ X` is invertible, then `deimCoeffs ϱ X (X *ᵥ a) = a`. -/
theorem deimCoeffs_mulVec_self {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    (a : Fin q → ℝ) :
    deimCoeffs ϱ X (X *ᵥ a) = a := by
  rw [deimCoeffs_def, deimRowExtract_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]

/-- Characterization of the $q \times q$ DEIM linear equation
$(\mathbf{P}^\top \mathbf{X}) \mathbf{c} = \mathbf{P}^\top \mathbf{f}$: when `deimSubmatrix ϱ X` is
invertible, a coefficient vector `c` solves the equation if and only if `c = deimCoeffs ϱ X f`. -/
theorem deim_coeff_eq_iff {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    (f : Fin nGrid → ℝ) (c : Fin q → ℝ) :
    ((Matrix.deimSelectionMatrix ϱ)ᵀ * X) *ᵥ c = (Matrix.deimSelectionMatrix ϱ)ᵀ *ᵥ f ↔
      c = deimCoeffs ϱ X f := by
  rw [transpose_deimSelectionMatrix_mul_eq_deimSubmatrix,
    transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract]
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc ▸ deimSubmatrix_mulVec_deimCoeffs hInv f⟩
  have hmul := congrArg ((deimSubmatrix ϱ X)⁻¹ *ᵥ ·) hc
  rwa [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
    Matrix.one_mulVec, ← deimCoeffs_def] at hmul

/-- Unique solvability of the $q \times q$ DEIM coefficient equation
$(\mathbf{P}^\top \mathbf{X}) \mathbf{c} = \mathbf{P}^\top \mathbf{f}$ when `deimSubmatrix ϱ X` is
invertible, with unique solution `deimCoeffs ϱ X f`. -/
theorem existsUnique_deim_coeff_eq {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    (f : Fin nGrid → ℝ) :
    ∃! c : Fin q → ℝ,
      ((Matrix.deimSelectionMatrix ϱ)ᵀ * X) *ᵥ c = (Matrix.deimSelectionMatrix ϱ)ᵀ *ᵥ f := by
  refine ⟨deimCoeffs ϱ X f, (deim_coeff_eq_iff hInv f _).mpr rfl,
    fun c hc ↦ (deim_coeff_eq_iff hInv f c).mp hc⟩

/-- Synthesizing the collateral basis expansion $\mathbf{X} \mathbf{c}$ at `c = deimCoeffs ϱ X f`
coincides with applying the oblique DEIM projector
$\mathbf{X} (\mathbf{P}^\top \mathbf{X})^{-1} \mathbf{P}^\top \mathbf{f}$. -/
theorem mulVec_deimCoeffs_eq_deimProj {q nGrid : ℕ} (ϱ : Fin q → Fin nGrid)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (f : Fin nGrid → ℝ) :
    X *ᵥ deimCoeffs ϱ X f =
      Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ f := by
  rw [Matrix.deimProj_def, deimCoeffs_def, ← transpose_deimSelectionMatrix_mul_eq_deimSubmatrix,
    ← transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Exact subspace reproduction: when `IsUnit (deimSubmatrix ϱ X)` and
`f ∈ LinearMap.range X.mulVecLin`, the DEIM oblique projection reproduces `f` identically. -/
theorem deimProj_exact_of_mem_range {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    {f : Fin nGrid → ℝ} (hf : f ∈ LinearMap.range X.mulVecLin) :
    Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ f = f := by
  obtain ⟨c, rfl⟩ := hf
  have hUnit : IsUnit ((Matrix.deimSelectionMatrix ϱ)ᵀ * X) := by
    rwa [transpose_deimSelectionMatrix_mul_eq_deimSubmatrix]
  exact Matrix.deimProj_mulVec_of_mem_range hUnit c

/-- Exactness of `X *ᵥ deimCoeffs ϱ X f = f` whenever `IsUnit (deimSubmatrix ϱ X)` and
`f ∈ LinearMap.range X.mulVecLin`. -/
theorem mulVec_deimCoeffs_exact_of_mem_range {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    {f : Fin nGrid → ℝ} (hf : f ∈ LinearMap.range X.mulVecLin) :
    X *ᵥ deimCoeffs ϱ X f = f := by
  rw [mulVec_deimCoeffs_eq_deimProj]
  exact deimProj_exact_of_mem_range hInv hf

/-- Interpolation at all selected DEIM rows: when `IsUnit (deimSubmatrix ϱ X)`, the DEIM
approximation agrees with `f` at every index `ϱ j` (`j : Fin q`). -/
theorem deimRowExtract_deimProj_eq {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    (f : Fin nGrid → ℝ) :
    deimRowExtract ϱ (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ f) =
      deimRowExtract ϱ f := by
  have hUnit : IsUnit ((Matrix.deimSelectionMatrix ϱ)ᵀ * X) := by
    rwa [transpose_deimSelectionMatrix_mul_eq_deimSubmatrix]
  rw [← transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract,
    ← transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract]
  exact Matrix.deimProj_interp_eq hUnit f

/-- Pointwise DEIM interpolation at each selected grid index `ϱ j`. -/
theorem deimProj_apply_selected_eq {q nGrid : ℕ} {ϱ : Fin q → Fin nGrid}
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hInv : IsUnit (deimSubmatrix ϱ X))
    (f : Fin nGrid → ℝ) (j : Fin q) :
    (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ f) (ϱ j) = f (ϱ j) :=
  congrFun (deimRowExtract_deimProj_eq hInv f) j

/-- Equivalence between unweighted `Matrix.IsQOrthonormal 1 X` and `X.IsOrthonormalCols`. -/
theorem isQOrthonormal_one_iff_isOrthonormalCols {nGrid q : ℕ}
    (X : Matrix (Fin nGrid) (Fin q) ℝ) :
    Matrix.IsQOrthonormal (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) X ↔ X.IsOrthonormalCols := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.isOrthonormalCols_iff]

/-- Greedy DEIM index selection `Matrix.deimIndices X` yields injective indices and an invertible
$q \times q$ extracted submatrix `deimSubmatrix (Matrix.deimIndices X) X` for every orthonormal POD
basis `X.IsOrthonormalCols` on a nonempty grid. -/
theorem isUnit_deimSubmatrix_deimIndices_of_isOrthonormalCols {nGrid q : ℕ}
    [Nonempty (Fin nGrid)] {X : Matrix (Fin nGrid) (Fin q) ℝ} (hX : X.IsOrthonormalCols) :
    Function.Injective (Matrix.deimIndices X) ∧
      IsUnit (deimSubmatrix (Matrix.deimIndices X) X) := by
  have hQO : Matrix.IsQOrthonormal (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) X :=
    (isQOrthonormal_one_iff_isOrthonormalCols X).mpr hX
  have hinj : Function.Injective (Matrix.deimIndices X) :=
    Matrix.deimIndices_injective (Matrix.mulVec_injective_iff.mp hQO.mulVec_injective)
  have hUnit : IsUnit ((Matrix.deimSelectionMatrix (Matrix.deimIndices X))ᵀ * X) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_of_isQOrthonormal hQO
  rw [transpose_deimSelectionMatrix_mul_eq_deimSubmatrix] at hUnit
  exact ⟨hinj, hUnit⟩

/-- Chaturantabut–Sorensen Euclidean error bound for an orthonormal collateral POD basis
`X.IsOrthonormalCols`, injective selection `ϱ`, and invertible `deimSubmatrix ϱ X`:
$\|\mathbf{f} - \mathbf{X} \mathbf{c}\|_2 \le \|[\mathbf{X}(\varrho, :)]^{-1}\|_2
\|(\mathbf{I} - \mathbf{X} \mathbf{X}^\top) \mathbf{f}\|_2$. -/
theorem deim_euclidean_error_bound {nGrid q : ℕ} [Nonempty (Fin q)]
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hX : X.IsOrthonormalCols)
    {ϱ : Fin q → Fin nGrid} (hϱ : Function.Injective ϱ) (hInv : IsUnit (deimSubmatrix ϱ X))
    (f : Fin nGrid → ℝ) :
    Matrix.qNorm (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) (f - X *ᵥ deimCoeffs ϱ X f) ≤
      Matrix.qOpNorm (1 : Matrix (Fin q) (Fin q) ℝ) (deimSubmatrix ϱ X)⁻¹ *
        Matrix.qNorm (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) (f - projectObservable X f) := by
  have hQO : Matrix.IsQOrthonormal (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) X :=
    (isQOrthonormal_one_iff_isOrthonormalCols X).mpr hX
  have hUnit : IsUnit ((Matrix.deimSelectionMatrix ϱ)ᵀ * X) := by
    rwa [transpose_deimSelectionMatrix_mul_eq_deimSubmatrix]
  have hOrth : (1 - Matrix.qOrthProj (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) X) *ᵥ f =
      f - projectObservable X f := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.qOrthProj_def, Matrix.mul_one,
      projectObservable_def, Matrix.mulVec_mulVec]
  rw [mulVec_deimCoeffs_eq_deimProj, ← transpose_deimSelectionMatrix_mul_eq_deimSubmatrix,
    ← hOrth]
  exact Matrix.qNorm_sub_deimProj_one_le hQO hϱ hUnit f

/-- Unconditional Chaturantabut–Sorensen Euclidean error bound for greedy DEIM selection
`ϱ = Matrix.deimIndices X` on any orthonormal basis `X.IsOrthonormalCols`. -/
theorem deim_greedy_error_bound {nGrid q : ℕ} [Nonempty (Fin nGrid)] [Nonempty (Fin q)]
    {X : Matrix (Fin nGrid) (Fin q) ℝ} (hX : X.IsOrthonormalCols) (f : Fin nGrid → ℝ) :
    let ϱ := Matrix.deimIndices X
    Matrix.qNorm (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) (f - X *ᵥ deimCoeffs ϱ X f) ≤
      Matrix.qOpNorm (1 : Matrix (Fin q) (Fin q) ℝ) (deimSubmatrix ϱ X)⁻¹ *
        Matrix.qNorm (1 : Matrix (Fin nGrid) (Fin nGrid) ℝ) (f - projectObservable X f) := by
  obtain ⟨hinj, hInv⟩ := isUnit_deimSubmatrix_deimIndices_of_isOrthonormalCols hX
  exact deim_euclidean_error_bound hX hinj hInv f

end DeimRowAndCoeffs

/-! ### 2. Reduced-Space Componentwise Nonlinearity Compression -/

section ReducedNonlinearityCompression

/-- State-independent precomputed $k \times q$ DEIM projection matrix
$\Phi_k^\top \mathbf{X} (\mathbf{P}^\top \mathbf{X})^{-1} =
\Phi_k^\top \mathbf{X} [\mathbf{X}(\varrho, :)]^{-1}$. -/
def deimPrecomputedMatrix {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid) : Matrix (Fin k) (Fin q) ℝ :=
  Φkᵀ * X * (deimSubmatrix ϱ X)⁻¹

theorem deimPrecomputedMatrix_def {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid) :
    deimPrecomputedMatrix Φk X ϱ = Φkᵀ * X * (deimSubmatrix ϱ X)⁻¹ := by rfl

/-- Equivalent formulation of `deimPrecomputedMatrix` directly in terms of
`(Matrix.deimSelectionMatrix ϱ)ᵀ * X`. -/
theorem deimPrecomputedMatrix_eq_selection {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid) :
    deimPrecomputedMatrix Φk X ϱ =
      Φkᵀ * X * ((Matrix.deimSelectionMatrix ϱ)ᵀ * X)⁻¹ := by
  rw [deimPrecomputedMatrix_def, transpose_deimSelectionMatrix_mul_eq_deimSubmatrix]

/-- Reduced-space DEIM evaluation $\tilde{\mathbf{f}}(\tilde{\mathbf{u}}) =
\Phi_k^\top \mathbf{X} [\mathbf{X}(\varrho, :)]^{-1}
\bigl(\varphi_{\varrho_j}((\Phi_k(\varrho, :) \tilde{\mathbf{u}})_j)\bigr)_{j=1}^q$ for a
potentially cell-dependent scalar nonlinearity `fScalar : Fin nGrid → ℝ → ℝ`, requiring nonlinear
evaluations only at the `q` selected rows of $\Phi_k \tilde{\mathbf{u}}$. -/
def deimReducedNonlinear {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid)
    (fScalar : Fin nGrid → ℝ → ℝ) (uRed : Fin k → ℝ) : Fin k → ℝ :=
  deimPrecomputedMatrix Φk X ϱ *ᵥ
    (fun j ↦ fScalar (ϱ j) ((deimSubmatrix ϱ Φk *ᵥ uRed) j))

theorem deimReducedNonlinear_def {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid)
    (fScalar : Fin nGrid → ℝ → ℝ) (uRed : Fin k → ℝ) :
    deimReducedNonlinear Φk X ϱ fScalar uRed =
      deimPrecomputedMatrix Φk X ϱ *ᵥ
        (fun j ↦ fScalar (ϱ j) ((deimSubmatrix ϱ Φk *ᵥ uRed) j)) := by rfl

/-- Homogeneous componentwise specialization $\tilde{\mathbf{f}}(\tilde{\mathbf{u}}) =
\Phi_k^\top \mathbf{X} (\mathbf{P}^\top \mathbf{X})^{-1} \mathbf{f}(\mathbf{P}^\top \Phi_k
\tilde{\mathbf{u}})$ for a uniform scalar function `φ : ℝ → ℝ` applied entrywise across the grid. -/
def deimReducedHomogeneous {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid)
    (φ : ℝ → ℝ) (uRed : Fin k → ℝ) : Fin k → ℝ :=
  deimReducedNonlinear Φk X ϱ (fun _ s ↦ φ s) uRed

theorem deimReducedHomogeneous_def {nGrid k q : ℕ} (Φk : Matrix (Fin nGrid) (Fin k) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ : Fin q → Fin nGrid)
    (φ : ℝ → ℝ) (uRed : Fin k → ℝ) :
    deimReducedHomogeneous Φk X ϱ φ uRed =
      deimPrecomputedMatrix Φk X ϱ *ᵥ
        (fun j ↦ φ ((deimSubmatrix ϱ Φk *ᵥ uRed) j)) := by rfl

/-- Row-selection commutation for componentwise nonlinearities: if `∀ u x, F u x = φ x (u x)`, then
extracting the `ϱ` rows of `F u` depends only on the `ϱ` rows of `u`. -/
theorem transpose_deimSelectionMatrix_mulVec_componentwise {nGrid q : ℕ}
    (ϱ : Fin q → Fin nGrid) {F : (Fin nGrid → ℝ) → (Fin nGrid → ℝ)} {φ : Fin nGrid → ℝ → ℝ}
    (hF : ∀ u x, F u x = φ x (u x)) (u : Fin nGrid → ℝ) :
    (Matrix.deimSelectionMatrix ϱ)ᵀ *ᵥ F u =
      fun j ↦ φ (ϱ j) (((Matrix.deimSelectionMatrix ϱ)ᵀ *ᵥ u) j) := by
  ext j
  rw [transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract,
    transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract,
    deimRowExtract_apply, deimRowExtract_apply, hF]

/-- **Fundamental DEIM Nonlinearity Compression Identity**: for any componentwise operator
`F : (Fin nGrid → ℝ) → (Fin nGrid → ℝ)` satisfying `∀ u x, F u x = φ x (u x)` on the full-order
trial state $\mathbf{u} = \Phi_k \tilde{\mathbf{u}}$, projecting the DEIM oblique approximation of
`F (Φk *ᵥ uRed)` onto `Φk` equals `deimReducedNonlinear Φk X ϱ φ uRed`, evaluating `φ` exclusively
at the `q` selected rows `ϱ j`. -/
theorem deimReducedNonlinear_comm_deimProj {nGrid k q : ℕ}
    (Φk : Matrix (Fin nGrid) (Fin k) ℝ) (X : Matrix (Fin nGrid) (Fin q) ℝ)
    (ϱ : Fin q → Fin nGrid) {F : (Fin nGrid → ℝ) → (Fin nGrid → ℝ)} {φ : Fin nGrid → ℝ → ℝ}
    (hF : ∀ u x, F u x = φ x (u x)) (uRed : Fin k → ℝ) :
    Φkᵀ *ᵥ (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ F (Φk *ᵥ uRed)) =
      deimReducedNonlinear Φk X ϱ φ uRed := by
  calc Φkᵀ *ᵥ (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ F (Φk *ᵥ uRed))
      = (Φkᵀ * X * ((Matrix.deimSelectionMatrix ϱ)ᵀ * X)⁻¹) *ᵥ
          ((Matrix.deimSelectionMatrix ϱ)ᵀ *ᵥ F (Φk *ᵥ uRed)) := by
        rw [Matrix.deimProj_def, ← Matrix.mulVec_mulVec (F (Φk *ᵥ uRed)),
          Matrix.mulVec_mulVec _ Φkᵀ, ← Matrix.mul_assoc Φkᵀ]
    _ = deimReducedNonlinear Φk X ϱ φ uRed := by
        rw [deimReducedNonlinear_def, deimPrecomputedMatrix_eq_selection,
          transpose_deimSelectionMatrix_mulVec_componentwise ϱ hF (Φk *ᵥ uRed)]
        congr 1
        ext j
        rw [transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract, deimRowExtract_mulVec]

/-- Homogeneous specialization of the fundamental DEIM compression identity: for
`F u = fun x ↦ φ (u x)`, $\Phi_k^\top \mathbb{P}_{X, \varrho} \mathbf{f}(\Phi_k \tilde{\mathbf{u}})
= \Phi_k^\top \mathbf{X} (\mathbf{P}^\top \mathbf{X})^{-1}
\mathbf{f}(\Phi_k(\varrho, :) \tilde{\mathbf{u}})$. -/
theorem deimReducedHomogeneous_comm_deimProj {nGrid k q : ℕ}
    (Φk : Matrix (Fin nGrid) (Fin k) ℝ) (X : Matrix (Fin nGrid) (Fin q) ℝ)
    (ϱ : Fin q → Fin nGrid) (φ : ℝ → ℝ) (uRed : Fin k → ℝ) :
    Φkᵀ *ᵥ (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ) *ᵥ (fun x ↦ φ ((Φk *ᵥ uRed) x))) =
      deimReducedHomogeneous Φk X ϱ φ uRed :=
  deimReducedNonlinear_comm_deimProj Φk X ϱ (fun _ _ ↦ rfl) uRed

/-- Exactness of `deimReducedNonlinear`: when `F (Φk *ᵥ uRed) ∈ LinearMap.range X.mulVecLin` and
`IsUnit (deimSubmatrix ϱ X)`, the $O(q)$-evaluated reduced vector `deimReducedNonlinear` equals the
exact full-grid Galerkin projection `Φkᵀ *ᵥ F (Φk *ᵥ uRed)`. -/
theorem deimReducedNonlinear_exact_of_mem_range {nGrid k q : ℕ}
    (Φk : Matrix (Fin nGrid) (Fin k) ℝ) {X : Matrix (Fin nGrid) (Fin q) ℝ}
    {ϱ : Fin q → Fin nGrid} (hInv : IsUnit (deimSubmatrix ϱ X))
    {F : (Fin nGrid → ℝ) → (Fin nGrid → ℝ)} {φ : Fin nGrid → ℝ → ℝ}
    (hF : ∀ u x, F u x = φ x (u x)) {uRed : Fin k → ℝ}
    (hMem : F (Φk *ᵥ uRed) ∈ LinearMap.range X.mulVecLin) :
    deimReducedNonlinear Φk X ϱ φ uRed = Φkᵀ *ᵥ F (Φk *ᵥ uRed) := by
  rw [← deimReducedNonlinear_comm_deimProj Φk X ϱ hF uRed, deimProj_exact_of_mem_range hInv hMem]

/-- Exactness of `deimReducedHomogeneous` when `(fun x ↦ φ ((Φk *ᵥ uRed) x))` lies in the column
span of `X` and `IsUnit (deimSubmatrix ϱ X)`. -/
theorem deimReducedHomogeneous_exact_of_mem_range {nGrid k q : ℕ}
    (Φk : Matrix (Fin nGrid) (Fin k) ℝ) {X : Matrix (Fin nGrid) (Fin q) ℝ}
    {ϱ : Fin q → Fin nGrid} (hInv : IsUnit (deimSubmatrix ϱ X))
    (φ : ℝ → ℝ) {uRed : Fin k → ℝ}
    (hMem : (fun x ↦ φ ((Φk *ᵥ uRed) x)) ∈ LinearMap.range X.mulVecLin) :
    deimReducedHomogeneous Φk X ϱ φ uRed = Φkᵀ *ᵥ (fun x ↦ φ ((Φk *ᵥ uRed) x)) :=
  deimReducedNonlinear_exact_of_mem_range Φk hInv (fun _ _ ↦ rfl) hMem

end ReducedNonlinearityCompression

/-! ### 3. DEIM Reduction of the First Discrete Euler Constraint and Co-Basis Collapse -/

section EulerConstraintDeim

/-- Discrete first compressible Euler algebraic closure constraint vector on `Fin nGrid → ℝ`:
$\mathbf{h}_1 = \mathbf{y}_5 - \frac{\mathbf{y}_1 \mathbf{y}_3}{\mathbf{y}_2}$ (in 1-based paper
indexing, corresponding to 0-based observable indices `4`, `0`, `2`, `1` in `Fin 8`). -/
def eulerDiscreteConstraintH1 {nGrid : ℕ} (y₁ y₂ y₃ y₅ : Fin nGrid → ℝ) : Fin nGrid → ℝ :=
  fun x ↦ y₅ x - (y₁ x * y₃ x) / y₂ x

theorem eulerDiscreteConstraintH1_def {nGrid : ℕ} (y₁ y₂ y₃ y₅ : Fin nGrid → ℝ) :
    eulerDiscreteConstraintH1 y₁ y₂ y₃ y₅ = fun x ↦ y₅ x - (y₁ x * y₃ x) / y₂ x := by rfl

@[simp, grind =]
theorem eulerDiscreteConstraintH1_apply {nGrid : ℕ} (y₁ y₂ y₃ y₅ : Fin nGrid → ℝ)
    (x : Fin nGrid) :
    eulerDiscreteConstraintH1 y₁ y₂ y₃ y₅ x = y₅ x - (y₁ x * y₃ x) / y₂ x := by rfl

/-- Pointwise compatibility between `eulerDiscreteConstraintH1` and component `0` of
`eulerClosureResidual` across any 8-observable grid family `y : Fin 8 → Fin nGrid → ℝ`. -/
theorem eulerDiscreteConstraintH1_eq_eulerClosureResidual_zero {nGrid : ℕ} (γ : ℝ)
    (y : Fin 8 → Fin nGrid → ℝ) (x : Fin nGrid) :
    eulerDiscreteConstraintH1 (y 0) (y 1) (y 2) (y 4) x =
      eulerClosureResidual γ (fun c ↦ y c x) 0 := by
  rw [eulerDiscreteConstraintH1_apply, eulerClosureResidual_zero]

/-- Gridwise secondary-observable map `fCons : Fin (8 - 4) → (Fin 4 → Fin nGrid → ℝ) →
(Fin nGrid → ℝ)` expressing the four excess Euler observables $(y_4, y_5, y_6, y_7)$ in terms of
the four primary observables $(y_0, y_1, y_2, y_3)$ on an `nGrid`-cell mesh. -/
def eulerClosureFCons {nGrid : ℕ} (γ : ℝ) :
    Fin (8 - 4) → (Fin 4 → Fin nGrid → ℝ) → (Fin nGrid → ℝ) :=
  fun i yPrim x ↦
    let e := (1 / 2 : ℝ) * ((yPrim 2 x / yPrim 1 x) ^ 2 + (yPrim 2 x / yPrim 0 x) ^ 2) +
      1 / (γ - 1) * ((yPrim 3 x * yPrim 2 x) / (yPrim 0 x * yPrim 1 x))
    match i.val with
    | 0 => (yPrim 0 x * yPrim 2 x) / yPrim 1 x
    | 1 => (yPrim 1 x * yPrim 2 x) / yPrim 0 x
    | 2 => yPrim 0 x * (e + (yPrim 3 x * yPrim 2 x) / (yPrim 0 x * yPrim 1 x))
    | _ => yPrim 1 x * (e + (yPrim 3 x * yPrim 2 x) / (yPrim 0 x * yPrim 1 x))

theorem eulerClosureFCons_zero_apply {nGrid : ℕ} (γ : ℝ) (yPrim : Fin 4 → Fin nGrid → ℝ)
    (x : Fin nGrid) :
    eulerClosureFCons γ 0 yPrim x = (yPrim 0 x * yPrim 2 x) / yPrim 1 x := by rfl

/-- Exact agreement between `closureResidual` with `eulerClosureFCons γ` and cellwise
`eulerClosureResidual γ` across all four excess Euler constraints and all grid cells. -/
theorem closureResidual_eulerClosureFCons_eq {nGrid : ℕ} (γ : ℝ)
    (y : Fin 8 → Fin nGrid → ℝ) (i : Fin (8 - 4)) (x : Fin nGrid) :
    closureResidual (by decide : 4 ≤ 8) (eulerClosureFCons γ) y i x =
      eulerClosureResidual γ (fun c ↦ y c x) i := by
  fin_cases i
  · change y 4 x - (y 0 x * y 2 x) / y 1 x = eulerClosureResidual γ (fun c ↦ y c x) 0
    rw [eulerClosureResidual_zero]
  · change y 5 x - (y 1 x * y 2 x) / y 0 x = eulerClosureResidual γ (fun c ↦ y c x) 1
    rw [eulerClosureResidual_one]
  · change y 6 x - eulerClosureFCons γ 2 (fun j : Fin 4 ↦ y ⟨j.1, by omega⟩) x =
      eulerClosureResidual γ (fun c ↦ y c x) 2
    rw [eulerClosureResidual_two, eulerEnergyFromObs_def]
    rfl
  · change y 7 x - eulerClosureFCons γ 3 (fun j : Fin 4 ↦ y ⟨j.1, by omega⟩) x =
      eulerClosureResidual γ (fun c ↦ y c x) 3
    rw [eulerClosureResidual_three, eulerEnergyFromObs_def]
    rfl

/-- DEIM-approximated reduced first Euler closure constraint
$\tilde{\mathbf{h}}_1 = \tilde{\mathbf{y}}_5 -
\Phi_5^\top \mathbf{X} [\mathbf{X}(\varrho_5, :)]^{-1}
\left\{\frac{\Phi_1(\varrho_5, :) \tilde{\mathbf{y}}_1 \odot \Phi_3(\varrho_5, :)
\tilde{\mathbf{y}}_3}{\Phi_2(\varrho_5, :) \tilde{\mathbf{y}}_2}\right\}$. -/
def eulerDeimReducedH1 {nGrid k₁ k₂ k₃ k₅ q : ℕ}
    (Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ) (Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ)
    (Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ) (Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ₅ : Fin q → Fin nGrid)
    (yRed₁ : Fin k₁ → ℝ) (yRed₂ : Fin k₂ → ℝ) (yRed₃ : Fin k₃ → ℝ) (yRed₅ : Fin k₅ → ℝ) :
    Fin k₅ → ℝ :=
  yRed₅ - deimPrecomputedMatrix Φ₅ X ϱ₅ *ᵥ
    (fun j ↦ ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
      (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j)

theorem eulerDeimReducedH1_def {nGrid k₁ k₂ k₃ k₅ q : ℕ}
    (Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ) (Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ)
    (Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ) (Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ₅ : Fin q → Fin nGrid)
    (yRed₁ : Fin k₁ → ℝ) (yRed₂ : Fin k₂ → ℝ) (yRed₃ : Fin k₃ → ℝ) (yRed₅ : Fin k₅ → ℝ) :
    eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ X ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ =
      yRed₅ - deimPrecomputedMatrix Φ₅ X ϱ₅ *ᵥ
        (fun j ↦ ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
          (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j) := by rfl

private lemma deimPrecomputed_mulVec_eulerH1_eq {nGrid k₁ k₂ k₃ k₅ q : ℕ}
    (Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ) (Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ)
    (Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ) (Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ₅ : Fin q → Fin nGrid)
    (yRed₁ : Fin k₁ → ℝ) (yRed₂ : Fin k₂ → ℝ) (yRed₃ : Fin k₃ → ℝ) :
    deimPrecomputedMatrix Φ₅ X ϱ₅ *ᵥ
        (fun j ↦ ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
          (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j) =
      Φ₅ᵀ *ᵥ (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ₅) *ᵥ
        (fun x ↦ ((Φ₁ *ᵥ yRed₁) x * (Φ₃ *ᵥ yRed₃) x) / (Φ₂ *ᵥ yRed₂) x)) := by
  calc deimPrecomputedMatrix Φ₅ X ϱ₅ *ᵥ
          (fun j ↦ ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
            (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j)
      = Φ₅ᵀ *ᵥ ((X * ((Matrix.deimSelectionMatrix ϱ₅)ᵀ * X)⁻¹) *ᵥ
          (fun j ↦ ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
            (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j)) := by
        rw [deimPrecomputedMatrix_eq_selection, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = Φ₅ᵀ *ᵥ ((X * ((Matrix.deimSelectionMatrix ϱ₅)ᵀ * X)⁻¹) *ᵥ
          ((Matrix.deimSelectionMatrix ϱ₅)ᵀ *ᵥ
            (fun x ↦ ((Φ₁ *ᵥ yRed₁) x * (Φ₃ *ᵥ yRed₃) x) / (Φ₂ *ᵥ yRed₂) x))) := by
        congr 2
        ext j
        rw [transpose_deimSelectionMatrix_mulVec_eq_deimRowExtract, deimRowExtract_apply,
          ← deimRowExtract_mulVec ϱ₅ Φ₁ yRed₁, ← deimRowExtract_mulVec ϱ₅ Φ₂ yRed₂,
          ← deimRowExtract_mulVec ϱ₅ Φ₃ yRed₃]
        rfl
    _ = Φ₅ᵀ *ᵥ (Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ₅) *ᵥ
          (fun x ↦ ((Φ₁ *ᵥ yRed₁) x * (Φ₃ *ᵥ yRed₃) x) / (Φ₂ *ᵥ yRed₂) x)) := by
        congr 1
        rw [Matrix.deimProj_def, Matrix.mulVec_mulVec]

/-- Full-grid projection representation of `eulerDeimReducedH1`: when `Φ₅.IsOrthonormalCols`,
`eulerDeimReducedH1` equals $\Phi_5^\top \bigl(\Phi_5 \tilde{\mathbf{y}}_5 -
\mathbb{P}_{X, \varrho_5}(\frac{(\Phi_1 \tilde{\mathbf{y}}_1)(\Phi_3 \tilde{\mathbf{y}}_3)}{\Phi_2
\tilde{\mathbf{y}}_2})\bigr)$. -/
theorem eulerDeimReducedH1_eq_transpose_mulVec_sub_deimProj {nGrid k₁ k₂ k₃ k₅ q : ℕ}
    (Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ) (Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ)
    (Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ) {Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ}
    (hΦ₅ : Φ₅.IsOrthonormalCols)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ₅ : Fin q → Fin nGrid)
    (yRed₁ : Fin k₁ → ℝ) (yRed₂ : Fin k₂ → ℝ) (yRed₃ : Fin k₃ → ℝ) (yRed₅ : Fin k₅ → ℝ) :
    eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ X ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ =
      Φ₅ᵀ *ᵥ (Φ₅ *ᵥ yRed₅ - Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ₅) *ᵥ
        (fun x ↦ ((Φ₁ *ᵥ yRed₁) x * (Φ₃ *ᵥ yRed₃) x) / (Φ₂ *ᵥ yRed₂) x)) := by
  rw [eulerDeimReducedH1_def, deimPrecomputed_mulVec_eulerH1_eq, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec yRed₅ Φ₅ᵀ Φ₅, Matrix.isOrthonormalCols_iff.mp hΦ₅, Matrix.one_mulVec]

/-- Discrepancy identity connecting `eulerDeimReducedH1` directly to block `4` (`S + 0`) of the
exact block-projected `liftedClosureMap` from `KoopmanRom`: their difference is the `Φ 4`
projection of the DEIM oblique projection residual $(I - \mathbb{P}_{X, \varrho_5}) g_1$. -/
theorem eulerDeimReducedH1_sub_exact_excess {nGrid q : ℕ} (γ : ℝ) {k : Fin 8 → ℕ}
    {Φ : ∀ l : Fin 8, Matrix (Fin nGrid) (Fin (k l)) ℝ} (hΦ4 : (Φ 4).IsOrthonormalCols)
    (X : Matrix (Fin nGrid) (Fin q) ℝ) (ϱ₅ : Fin q → Fin nGrid)
    (yRed : ∀ l : Fin 8, Fin (k l) → ℝ) :
    eulerDeimReducedH1 (Φ 0) (Φ 1) (Φ 2) (Φ 4) X ϱ₅ (yRed 0) (yRed 1) (yRed 2) (yRed 4) -
      (modeVecEquiv k).symm
        ((podBlockBasis Φ)ᵀ *ᵥ
          liftedClosureMap (by decide : 4 ≤ 8) (eulerClosureFCons γ)
            (podBlockBasis Φ *ᵥ modeVecEquiv k yRed)) 4 =
      (Φ 4)ᵀ *ᵥ
        ((fun x ↦ ((Φ 0 *ᵥ yRed 0) x * (Φ 2 *ᵥ yRed 2) x) / (Φ 1 *ᵥ yRed 1) x) -
          Matrix.deimProj X (Matrix.deimSelectionMatrix ϱ₅) *ᵥ
            (fun x ↦ ((Φ 0 *ᵥ yRed 0) x * (Φ 2 *ᵥ yRed 2) x) / (Φ 1 *ᵥ yRed 1) x)) := by
  have hex : (modeVecEquiv k).symm
      ((podBlockBasis Φ)ᵀ *ᵥ
        liftedClosureMap (by decide : 4 ≤ 8) (eulerClosureFCons γ)
          (podBlockBasis Φ *ᵥ modeVecEquiv k yRed)) 4 =
      yRed 4 - (Φ 4)ᵀ *ᵥ eulerClosureFCons γ 0
        (fun j ↦ Φ ⟨j.1, lt_of_lt_of_le j.2 (by decide : 4 ≤ 8)⟩ *ᵥ
          yRed ⟨j.1, lt_of_lt_of_le j.2 (by decide : 4 ≤ 8)⟩) :=
    modeVecEquiv_symm_transpose_podBlockBasis_liftedClosureMap_excess
      (by decide : 4 ≤ 8) (eulerClosureFCons γ) yRed (0 : Fin (8 - 4)) hΦ4
  rw [hex, eulerDeimReducedH1_def, deimPrecomputed_mulVec_eulerH1_eq, Matrix.mulVec_sub]
  have hf : eulerClosureFCons γ 0
      (fun j : Fin 4 ↦ Φ ⟨j.1, lt_of_lt_of_le j.2 (by decide : 4 ≤ 8)⟩ *ᵥ
        yRed ⟨j.1, lt_of_lt_of_le j.2 (by decide : 4 ≤ 8)⟩) =
      fun x ↦ ((Φ 0 *ᵥ yRed 0) x * (Φ 2 *ᵥ yRed 2) x) / (Φ 1 *ᵥ yRed 1) x := rfl
  rw [hf]
  abel

/-- Exact agreement between `eulerDeimReducedH1` and block `4` of the full-grid projected closure
constraint whenever the rational flux term lies in `LinearMap.range X.mulVecLin` and
`IsUnit (deimSubmatrix ϱ₅ X)`. -/
theorem eulerDeimReducedH1_exact_of_mem_range {nGrid q : ℕ} (γ : ℝ) {k : Fin 8 → ℕ}
    {Φ : ∀ l : Fin 8, Matrix (Fin nGrid) (Fin (k l)) ℝ} (hΦ4 : (Φ 4).IsOrthonormalCols)
    {X : Matrix (Fin nGrid) (Fin q) ℝ} {ϱ₅ : Fin q → Fin nGrid}
    (hInv : IsUnit (deimSubmatrix ϱ₅ X)) (yRed : ∀ l : Fin 8, Fin (k l) → ℝ)
    (hMem : (fun x ↦ ((Φ 0 *ᵥ yRed 0) x * (Φ 2 *ᵥ yRed 2) x) / (Φ 1 *ᵥ yRed 1) x) ∈
      LinearMap.range X.mulVecLin) :
    eulerDeimReducedH1 (Φ 0) (Φ 1) (Φ 2) (Φ 4) X ϱ₅ (yRed 0) (yRed 1) (yRed 2) (yRed 4) =
      (modeVecEquiv k).symm
        ((podBlockBasis Φ)ᵀ *ᵥ
          liftedClosureMap (by decide : 4 ≤ 8) (eulerClosureFCons γ)
            (podBlockBasis Φ *ᵥ modeVecEquiv k yRed)) 4 := by
  apply sub_eq_zero.mp
  rw [eulerDeimReducedH1_sub_exact_excess γ hΦ4 X ϱ₅ yRed, deimProj_exact_of_mem_range hInv hMem,
    sub_self, Matrix.mulVec_zero]

/-- **Co-Basis Collapse Identity**: when the collateral DEIM basis equals the 5th observable's
orthonormal POD basis ($\mathbf{X} = \Phi_5$, `Φ₅.IsOrthonormalCols`), the precomputed DEIM matrix
$\Phi_5^\top \Phi_5 [\Phi_5(\varrho_5, :)]^{-1}$ collapses to the $q \times q$ inverse
$[\Phi_5(\varrho_5, :)]^{-1}$. -/
theorem deimPrecomputedMatrix_self_eq_inv {nGrid k₅ : ℕ}
    {Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ} (hΦ₅ : Φ₅.IsOrthonormalCols)
    (ϱ₅ : Fin k₅ → Fin nGrid) :
    deimPrecomputedMatrix Φ₅ Φ₅ ϱ₅ = (deimSubmatrix ϱ₅ Φ₅)⁻¹ := by
  rw [deimPrecomputedMatrix_def, Matrix.isOrthonormalCols_iff.mp hΦ₅, Matrix.one_mul]

/-- Simplified co-basis DEIM constraint formula ($\mathbf{X} = \Phi_5$): under
`Φ₅.IsOrthonormalCols`, `eulerDeimReducedH1` reduces directly to
$\tilde{\mathbf{y}}_5 - [\Phi_5(\varrho_5, :)]^{-1} \left\{\frac{\Phi_1(\varrho_5, :)
\tilde{\mathbf{y}}_1 \odot \Phi_3(\varrho_5, :) \tilde{\mathbf{y}}_3}{\Phi_2(\varrho_5, :)
\tilde{\mathbf{y}}_2}\right\}$. -/
theorem eulerDeimReducedH1_self_eq {nGrid k₁ k₂ k₃ k₅ : ℕ}
    (Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ) (Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ)
    (Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ) {Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ}
    (hΦ₅ : Φ₅.IsOrthonormalCols) (ϱ₅ : Fin k₅ → Fin nGrid)
    (yRed₁ : Fin k₁ → ℝ) (yRed₂ : Fin k₂ → ℝ) (yRed₃ : Fin k₃ → ℝ) (yRed₅ : Fin k₅ → ℝ) :
    eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ Φ₅ ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ =
      yRed₅ - (deimSubmatrix ϱ₅ Φ₅)⁻¹ *ᵥ
        (fun j ↦ ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
          (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j) := by
  rw [eulerDeimReducedH1_def, deimPrecomputedMatrix_self_eq_inv hΦ₅ ϱ₅]

/-- Exact vanishing of `eulerDeimReducedH1` on consistent reduced Euler snapshots: if
$\Phi_2 \tilde{\mathbf{y}}_2$ is cellwise nonzero, $\Phi_5 \tilde{\mathbf{y}}_5 =
\frac{(\Phi_1 \tilde{\mathbf{y}}_1)(\Phi_3 \tilde{\mathbf{y}}_3)}{\Phi_2 \tilde{\mathbf{y}}_2}$
across the grid, `Φ₅.IsOrthonormalCols`, and `IsUnit (deimSubmatrix ϱ₅ Φ₅)`, then
`eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ Φ₅ ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ = 0`. -/
theorem eulerDeimReducedH1_self_eq_zero_of_consistent {nGrid k₁ k₂ k₃ k₅ : ℕ}
    {Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ} {Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ}
    {Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ} {Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ}
    (hΦ₅ : Φ₅.IsOrthonormalCols) {ϱ₅ : Fin k₅ → Fin nGrid}
    (hInv : IsUnit (deimSubmatrix ϱ₅ Φ₅))
    {yRed₁ : Fin k₁ → ℝ} {yRed₂ : Fin k₂ → ℝ} {yRed₃ : Fin k₃ → ℝ} {yRed₅ : Fin k₅ → ℝ}
    (hy₂ : ∀ x : Fin nGrid, (Φ₂ *ᵥ yRed₂) x ≠ 0)
    (hCons : ∀ x : Fin nGrid,
      (Φ₅ *ᵥ yRed₅) x = ((Φ₁ *ᵥ yRed₁) x * (Φ₃ *ᵥ yRed₃) x) / (Φ₂ *ᵥ yRed₂) x) :
    eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ Φ₅ ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ = 0 := by
  have hrhs : (fun j : Fin k₅ ↦
      ((deimSubmatrix ϱ₅ Φ₁ *ᵥ yRed₁) j * (deimSubmatrix ϱ₅ Φ₃ *ᵥ yRed₃) j) /
        (deimSubmatrix ϱ₅ Φ₂ *ᵥ yRed₂) j) = deimSubmatrix ϱ₅ Φ₅ *ᵥ yRed₅ := by
    ext j
    have hj_ne : (Φ₂ *ᵥ yRed₂) (ϱ₅ j) ≠ 0 := hy₂ (ϱ₅ j)
    rw [← deimRowExtract_mulVec ϱ₅ Φ₁ yRed₁, ← deimRowExtract_mulVec ϱ₅ Φ₂ yRed₂,
      ← deimRowExtract_mulVec ϱ₅ Φ₃ yRed₃, ← deimRowExtract_mulVec ϱ₅ Φ₅ yRed₅,
      deimRowExtract_apply, deimRowExtract_apply, deimRowExtract_apply, deimRowExtract_apply]
    have hmul : (Φ₅ *ᵥ yRed₅) (ϱ₅ j) * (Φ₂ *ᵥ yRed₂) (ϱ₅ j) =
        (Φ₁ *ᵥ yRed₁) (ϱ₅ j) * (Φ₃ *ᵥ yRed₃) (ϱ₅ j) :=
      (eq_div_iff hj_ne).mp (hCons (ϱ₅ j))
    exact (div_eq_iff hj_ne).mpr hmul.symm
  rw [eulerDeimReducedH1_self_eq Φ₁ Φ₂ Φ₃ hΦ₅ ϱ₅, hrhs, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv),
    Matrix.one_mulVec, sub_self]

/-- Any cellwise admissible primitive Euler flow field `s : Fin nGrid → EulerPrimState` whose
observables $(y_0, y_1, y_2, y_4)$ are represented by `(Φ₁ *ᵥ yRed₁, Φ₂ *ᵥ yRed₂, Φ₃ *ᵥ yRed₃,
Φ₅ *ᵥ yRed₅)` satisfies `eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ Φ₅ ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ = 0`. -/
theorem eulerDeimReducedH1_self_eq_zero_of_observables {nGrid k₁ k₂ k₃ k₅ : ℕ} (γ : ℝ)
    {s : Fin nGrid → EulerPrimState} (hs : ∀ x, IsAdmissibleEulerState (s x))
    {Φ₁ : Matrix (Fin nGrid) (Fin k₁) ℝ} {Φ₂ : Matrix (Fin nGrid) (Fin k₂) ℝ}
    {Φ₃ : Matrix (Fin nGrid) (Fin k₃) ℝ} {Φ₅ : Matrix (Fin nGrid) (Fin k₅) ℝ}
    (hΦ₅ : Φ₅.IsOrthonormalCols) {ϱ₅ : Fin k₅ → Fin nGrid}
    (hInv : IsUnit (deimSubmatrix ϱ₅ Φ₅))
    {yRed₁ : Fin k₁ → ℝ} {yRed₂ : Fin k₂ → ℝ} {yRed₃ : Fin k₃ → ℝ} {yRed₅ : Fin k₅ → ℝ}
    (hy₁ : Φ₁ *ᵥ yRed₁ = fun x ↦ eulerObservables γ (s x) 0)
    (hy₂ : Φ₂ *ᵥ yRed₂ = fun x ↦ eulerObservables γ (s x) 1)
    (hy₃ : Φ₃ *ᵥ yRed₃ = fun x ↦ eulerObservables γ (s x) 2)
    (hy₅ : Φ₅ *ᵥ yRed₅ = fun x ↦ eulerObservables γ (s x) 4) :
    eulerDeimReducedH1 Φ₁ Φ₂ Φ₃ Φ₅ Φ₅ ϱ₅ yRed₁ yRed₂ yRed₃ yRed₅ = 0 := by
  refine eulerDeimReducedH1_self_eq_zero_of_consistent hΦ₅ hInv (fun x ↦ ?_) (fun x ↦ ?_)
  · obtain ⟨hρ, _, hv⟩ := isAdmissibleEulerState_iff.mp (hs x)
    rw [congrFun hy₂ x, eulerObservables_one]
    exact mul_ne_zero hρ.ne' hv
  · obtain ⟨hρ, _, hv⟩ := isAdmissibleEulerState_iff.mp (hs x)
    rw [congrFun hy₁ x, congrFun hy₂ x, congrFun hy₃ x, congrFun hy₅ x,
      eulerObservables_zero, eulerObservables_one, eulerObservables_two, eulerObservables_four]
    have hρ0 : (s x).rho ≠ 0 := hρ.ne'
    field_simp [hρ0, hv]

end EulerConstraintDeim

/-! ### 4. End-to-End Multi-Cell 2D Compressible Euler + Koopman-ROM + CST + DEIM Witness -/

section EndToEndEulerWitness

/-- Spatially non-constant 2-cell 2D compressible Euler primitive state field (`nGrid = 2`,
$\gamma = \mathrm{gammaAir}$) with distinct positive densities, velocities, and pressures across
cells `0` and `1`: cell `0` has $(\rho, u, v, p) = (4, 3, 4, 12)$ and cell `1` has
$(\rho, u, v, p) = (3, 4, 3, 9)$. -/
def eulerWitnessState (x : Fin 2) : EulerPrimState :=
  if x = 0 then ⟨4, 3, 4, 12⟩ else ⟨3, 4, 3, 9⟩

theorem eulerWitnessState_zero : eulerWitnessState 0 = ⟨4, 3, 4, 12⟩ := by rfl

theorem eulerWitnessState_one : eulerWitnessState 1 = ⟨3, 4, 3, 9⟩ := by rfl

/-- Spatial non-constancy of `eulerWitnessState` across the 2-cell mesh. -/
theorem eulerWitnessState_zero_ne_one : eulerWitnessState 0 ≠ eulerWitnessState 1 := by
  intro h
  have hρ := congrArg EulerPrimState.rho h
  norm_num [eulerWitnessState] at hρ

private lemma eulerWitnessState_enthalpy_eq (γ : ℝ) :
    eulerTotalEnthalpy γ (eulerWitnessState 1) = eulerTotalEnthalpy γ (eulerWitnessState 0) := by
  rw [eulerTotalEnthalpy_def, eulerTotalEnthalpy_def, eulerTotalEnergy_def, eulerTotalEnergy_def,
    eulerWitnessState_zero, eulerWitnessState_one]
  dsimp only
  have h1 : (9 : ℝ) / (3 * (γ - 1)) = 3 / (γ - 1) := by
    rw [show (9 : ℝ) = 3 * 3 by norm_num]
    exact mul_div_mul_left 3 (γ - 1) (by norm_num)
  have h2 : (12 : ℝ) / (4 * (γ - 1)) = 3 / (γ - 1) := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num]
    exact mul_div_mul_left 3 (γ - 1) (by norm_num)
  rw [h1, h2]
  norm_num

/-- Invertible $2 \times 2$ discrete horizontal gradient matrix $\mathbf{G}_x = I_2$. -/
def eulerWitnessGx : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

/-- Invertible $2 \times 2$ discrete vertical gradient matrix
$\mathbf{G}_y = \begin{bmatrix} 2 & -1 \\ 1 & 2 \end{bmatrix}$ coupling the two grid cells. -/
def eulerWitnessGy : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then 1 else 2)

/-- Discrete right-hand side vector $\mathbf{f} = \mathbf{A} \mathbf{y}(\mathbf{s})$ balancing the
discrete conservation flux divergence of `eulerWitnessState` for `gammaAir`. -/
def eulerWitnessRhs : Fin (4 * 2) → ℝ :=
  eulerDiscreteMatrix eulerWitnessGx eulerWitnessGy *ᵥ
    eulerDiscreteObs gammaAir eulerWitnessState

/-- Mode retention counts $k_i = 1$ across all $O = 8$ Koopman observables ($\sum_{i=1}^8 k_i = 8
< 16 = O \cdot N$). -/
abbrev eulerWitnessModes : Fin 8 → ℕ := fun _ ↦ 1

private def unitCol2 (a b : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun x _ ↦ (if x = 0 then a else b) / Real.sqrt (a ^ 2 + b ^ 2)

private lemma isOrthonormalCols_unitCol2 {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    (unitCol2 a b).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i
  fin_cases j
  simp only [unitCol2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Matrix.one_apply_eq]
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  calc a / Real.sqrt (a ^ 2 + b ^ 2) * (a / Real.sqrt (a ^ 2 + b ^ 2)) +
        b / Real.sqrt (a ^ 2 + b ^ 2) * (b / Real.sqrt (a ^ 2 + b ^ 2))
      = (a ^ 2 + b ^ 2) / Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hsq, div_self hpos.ne']

private lemma unitCol2_mulVec_scale (a b c : ℝ) (hpos : 0 < a ^ 2 + b ^ 2) (x : Fin 2) :
    (unitCol2 a b *ᵥ fun _ ↦ c * Real.sqrt (a ^ 2 + b ^ 2)) x =
      c * (if x = 0 then a else b) := by
  have hne : Real.sqrt (a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [unitCol2, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
  field_simp [hne]

private def eulerWitnessDir (i : Fin 8) : Fin 2 → ℝ :=
  match i.val with
  | 0 => ![1, 1]
  | 1 => ![16, 9]
  | 2 => ![4, 3]
  | 3 => ![4, 3]
  | 4 => ![3, 4]
  | 5 => ![64, 27]
  | 6 => ![1, 1]
  | _ => ![16, 9]

private def eulerWitnessScale (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 12
  | 1 => 1
  | 2 => 12
  | 3 => 3
  | 4 => 12
  | 5 => 1
  | 6 => 12 * eulerTotalEnthalpy gammaAir (eulerWitnessState 0)
  | _ => eulerTotalEnthalpy gammaAir (eulerWitnessState 0)

private lemma eulerWitnessDir_normSq_pos (i : Fin 8) :
    0 < eulerWitnessDir i 0 ^ 2 + eulerWitnessDir i 1 ^ 2 := by
  fin_cases i <;> norm_num [eulerWitnessDir]

/-- Normalized $1$-column POD basis family $\Phi_i \in \mathbb{R}^{2 \times 1}$ ($i \in
\mathrm{Fin}\;8$) whose block-diagonal span contains `eulerDiscreteObs gammaAir eulerWitnessState`
and yields a positive-definite $8 \times 8$ ROM normal matrix. -/
def eulerWitnessPodBasis (i : Fin 8) : Matrix (Fin 2) (Fin (eulerWitnessModes i)) ℝ :=
  unitCol2 (eulerWitnessDir i 0) (eulerWitnessDir i 1)

/-- Reduced observable coordinates $\tilde{\mathbf{y}}_i \in \mathbb{R}^1$ ($i \in \mathrm{Fin}\;8$)
synthesizing `eulerDiscreteObs gammaAir eulerWitnessState` via `podBlockBasis eulerWitnessPodBasis`.
-/
def eulerWitnessReducedCoords (i : Fin 8) : Fin (eulerWitnessModes i) → ℝ :=
  fun _ ↦ eulerWitnessScale i *
    Real.sqrt (eulerWitnessDir i 0 ^ 2 + eulerWitnessDir i 1 ^ 2)

/-- Greedy DEIM row-selection map $\varrho_5 = \mathrm{deimIndices}(\Phi_5) : \mathrm{Fin}\;1 \to
\mathrm{Fin}\;2$ for the 5th observable's POD basis `eulerWitnessPodBasis 4`. -/
def eulerWitnessDeimIndices5 : Fin (eulerWitnessModes 4) → Fin 2 :=
  Matrix.deimIndices (eulerWitnessPodBasis 4)

/-- Perturbed NACA0012 CST airfoil parameter matrix $(11/10) A_{\mathrm{NACA0012}}$ lying inside
the $\pm 30\%$ relative perturbation box around `naca0012CstParams`. -/
def eulerWitnessCstAirfoil : Matrix (Fin 2) (Fin 3) ℝ :=
  (11 / 10 : ℝ) • naca0012CstParams

private lemma isUnit_eulerWitnessGx : IsUnit eulerWitnessGx := by
  have h1 : eulerWitnessGx = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eulerWitnessGx]
  rw [h1]
  exact isUnit_one

private lemma isUnit_eulerWitnessGy : IsUnit eulerWitnessGy := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [eulerWitnessGy]
  norm_num

private lemma isOrthonormalCols_eulerWitnessPodBasis (i : Fin 8) :
    (eulerWitnessPodBasis i).IsOrthonormalCols :=
  isOrthonormalCols_unitCol2 (eulerWitnessDir_normSq_pos i)

private lemma eulerWitnessPodBasis_mulVec_coords (i : Fin 8) (x : Fin 2) :
    (eulerWitnessPodBasis i *ᵥ eulerWitnessReducedCoords i) x =
      eulerObservables gammaAir (eulerWitnessState x) i := by
  have hmul : (eulerWitnessPodBasis i *ᵥ eulerWitnessReducedCoords i) x =
      eulerWitnessScale i * (if x = 0 then eulerWitnessDir i 0 else eulerWitnessDir i 1) :=
    unitCol2_mulVec_scale (eulerWitnessDir i 0) (eulerWitnessDir i 1) (eulerWitnessScale i)
      (eulerWitnessDir_normSq_pos i) x
  rw [hmul]
  have hH := eulerWitnessState_enthalpy_eq gammaAir
  fin_cases i
  · fin_cases x <;> simp [eulerWitnessScale, eulerWitnessDir, eulerWitnessState] <;> norm_num
  · fin_cases x <;> simp [eulerWitnessScale, eulerWitnessDir, eulerWitnessState] <;> norm_num
  · fin_cases x <;> simp [eulerWitnessScale, eulerWitnessDir, eulerWitnessState] <;> norm_num
  · fin_cases x <;> simp [eulerWitnessScale, eulerWitnessDir, eulerWitnessState] <;> norm_num
  · fin_cases x <;> simp [eulerWitnessScale, eulerWitnessDir, eulerWitnessState] <;> norm_num
  · fin_cases x <;> simp [eulerWitnessScale, eulerWitnessDir, eulerWitnessState] <;> norm_num
  · fin_cases x
    · change (12 * eulerTotalEnthalpy gammaAir (eulerWitnessState 0)) * (1 : ℝ) =
        eulerObservables gammaAir (eulerWitnessState 0) 6
      rw [eulerObservables_six, eulerWitnessState_zero]
      dsimp only
      ring
    · change (12 * eulerTotalEnthalpy gammaAir (eulerWitnessState 0)) * (1 : ℝ) =
        eulerObservables gammaAir (eulerWitnessState 1) 6
      rw [eulerObservables_six, hH, eulerWitnessState_one]
      dsimp only
      ring
  · fin_cases x
    · change eulerTotalEnthalpy gammaAir (eulerWitnessState 0) * (16 : ℝ) =
        eulerObservables gammaAir (eulerWitnessState 0) 7
      rw [eulerObservables_seven, eulerWitnessState_zero]
      dsimp only
      ring
    · change eulerTotalEnthalpy gammaAir (eulerWitnessState 0) * (9 : ℝ) =
        eulerObservables gammaAir (eulerWitnessState 1) 7
      rw [eulerObservables_seven, hH, eulerWitnessState_one]
      dsimp only
      ring

private lemma podBlockBasis_mulVec_eulerWitness :
    podBlockBasis eulerWitnessPodBasis *ᵥ
        modeVecEquiv eulerWitnessModes eulerWitnessReducedCoords =
      eulerDiscreteObs gammaAir eulerWitnessState := by
  rw [podBlockBasis_mulVec_modeVecEquiv]
  ext k
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [blockVecEquiv_finProdFinEquiv, eulerDiscreteObs_finProdFinEquiv]
  exact eulerWitnessPodBasis_mulVec_coords i x

private lemma posDef_eulerWitness_reducedNormalMatrix :
    (reducedNormalMatrix (eulerDiscreteMatrix eulerWitnessGx eulerWitnessGy)
      (podBlockBasis eulerWitnessPodBasis)).PosDef := by
  rw [posDef_reducedNormalMatrix_iff]
  intro u v huv
  let d := (modeVecEquiv eulerWitnessModes).symm (u - v)
  let q : Fin 8 → ℝ := fun c ↦
    d c 0 / Real.sqrt (eulerWitnessDir c 0 ^ 2 + eulerWitnessDir c 1 ^ 2)
  have hAv : eulerDiscreteMatrix eulerWitnessGx eulerWitnessGy *ᵥ
      (podBlockBasis eulerWitnessPodBasis *ᵥ modeVecEquiv eulerWitnessModes d) = 0 := by
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_sub, huv, sub_self]
  let yBlk : Fin 8 × Fin 2 → ℝ := fun (c, j) ↦ eulerWitnessDir c j * q c
  have hBlk : ∀ (r : Fin 4) (x : Fin 2),
      (eulerBlockMatrix eulerWitnessGx eulerWitnessGy *ᵥ yBlk) (r, x) = 0 := by
    intro r x
    have h1 := congrFun hAv (finProdFinEquiv (r, x))
    rw [eulerDiscreteMatrix_def, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv] at h1
    simp only [Function.comp_apply, Equiv.symm_symm, finProdFinEquiv.symm_apply_apply,
      Pi.zero_apply] at h1
    have hcomp : ((podBlockBasis eulerWitnessPodBasis *ᵥ modeVecEquiv eulerWitnessModes d) ∘
        ⇑finProdFinEquiv) = yBlk := by
      ext ⟨c, j⟩
      change (podBlockBasis eulerWitnessPodBasis *ᵥ modeVecEquiv eulerWitnessModes d)
        (finProdFinEquiv (c, j)) = eulerWitnessDir c j * q c
      rw [podBlockBasis_mulVec_modeVecEquiv, blockVecEquiv_finProdFinEquiv]
      fin_cases j
      · change (unitCol2 (eulerWitnessDir c 0) (eulerWitnessDir c 1) *ᵥ d c) 0 =
          eulerWitnessDir c 0 * q c
        simp only [unitCol2, q, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Fin.isValue, ↓reduceIte]
        ring
      · change (unitCol2 (eulerWitnessDir c 0) (eulerWitnessDir c 1) *ᵥ d c) 1 =
          eulerWitnessDir c 1 * q c
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [unitCol2, q, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
        split_ifs with h0
        · exact absurd h0 h10
        · ring
    rwa [hcomp] at h1
  have hr0x0 := hBlk 0 0; have hr0x1 := hBlk 0 1
  have hr1x0 := hBlk 1 0; have hr1x1 := hBlk 1 1
  have hr2x0 := hBlk 2 0; have hr2x1 := hBlk 2 1
  have hr3x0 := hBlk 3 0; have hr3x1 := hBlk 3 1
  rw [eulerBlockMatrix_mulVec] at hr0x0 hr0x1 hr1x0 hr1x1 hr2x0 hr2x1 hr3x0 hr3x1
  simp only [yBlk, eulerWitnessGx, eulerWitnessGy, eulerWitnessDir,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hr0x0 hr0x1 hr1x0 hr1x1 hr2x0 hr2x1 hr3x0 hr3x1
  norm_num at hr0x0 hr0x1 hr1x0 hr1x1 hr2x0 hr2x1 hr3x0 hr3x1
  have hq0 : q 0 = 0 := by linarith [hr0x0, hr0x1]
  have hq1 : q 1 = 0 := by linarith [hr0x0, hr0x1]
  have hq6 : q 6 = 0 := by linarith [hr3x0, hr3x1]
  have hq7 : q 7 = 0 := by linarith [hr3x0, hr3x1]
  have hq2 : q 2 = 0 := by linarith [hr1x0, hr1x1, hr2x0, hr2x1]
  have hq3 : q 3 = 0 := by linarith [hr1x0, hr1x1, hr2x0, hr2x1]
  have hq4 : q 4 = 0 := by linarith [hr1x0, hr1x1, hr2x0, hr2x1]
  have hq5 : q 5 = 0 := by linarith [hr1x0, hr1x1, hr2x0, hr2x1]
  have hq_all : ∀ i : Fin 8, q i = 0 := fun i ↦ by
    fin_cases i
    · exact hq0
    · exact hq1
    · exact hq2
    · exact hq3
    · exact hq4
    · exact hq5
    · exact hq6
    · exact hq7
  have hd_zero : d = 0 := by
    ext i m
    fin_cases m
    have hsqrt_ne : Real.sqrt (eulerWitnessDir i 0 ^ 2 + eulerWitnessDir i 1 ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (eulerWitnessDir_normSq_pos i)).ne'
    exact (div_eq_zero_iff.mp (hq_all i)).resolve_right hsqrt_ne
  exact sub_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp hd_zero)

/-- **End-to-End Intended-Domain Multi-Cell 2D Compressible Euler + Koopman-ROM + CST + DEIM
Joint Witness** (`nGrid = 2`, $\gamma = \mathrm{gammaAir}$, $S = 4$, $O = 8$): simultaneously
establishes spatially non-constant admissible primitive states, exact cellwise closure, full row
rank $8$ of `eulerDiscreteMatrix`, orthonormal block-diagonal POD trial basis with
positive-definite $8 \times 8$ ROM normal matrix, NACA0012 CST design-box membership and chord
symmetry, greedy DEIM submatrix invertibility and co-basis collapse, zero ROM normal-equation
objective (`romObjective = 0`), full-grid and DEIM-reduced closure satisfaction
(`eulerDeimReducedH1 = 0`), and exact cellwise primitive state recovery via `recoverEulerState`. -/
theorem euler_koopman_rom_deim_joint_witness :
    let s := eulerWitnessState
    let A := eulerDiscreteMatrix eulerWitnessGx eulerWitnessGy
    let Φ := eulerWitnessPodBasis
    let ΦBlk := podBlockBasis Φ
    let yRed := modeVecEquiv eulerWitnessModes eulerWitnessReducedCoords
    let f := eulerWitnessRhs
    let ϱ₅ := eulerWitnessDeimIndices5
    (s 0 ≠ s 1 ∧ (∀ x : Fin 2, IsAdmissibleEulerState (s x)) ∧
      ∀ x : Fin 2, eulerClosureResidual gammaAir (eulerObservables gammaAir (s x)) = 0) ∧
    (IsUnit eulerWitnessGx ∧ IsUnit eulerWitnessGy ∧ A.rank = 8 ∧
      ΦBlk.IsOrthonormalCols ∧ (reducedNormalMatrix A ΦBlk).PosDef) ∧
    (naca0012CstParams ∈ cstPerturbBox |cstDefaultPerturbRadius| naca0012CstParams ∧
      eulerWitnessCstAirfoil ∈ cstPerturbBox (3 / 10) naca0012CstParams ∧
      0 < cstAirfoilThickness 2 naca0012CstParams (1 / 2) ∧
      ∀ ψ ∈ Set.Icc (0 : ℝ) 1,
        airfoilCstCurve 2 (eulerWitnessCstAirfoil 1) ψ =
          -airfoilCstCurve 2 (eulerWitnessCstAirfoil 0) ψ) ∧
    (Function.Injective ϱ₅ ∧ IsUnit (deimSubmatrix ϱ₅ (Φ 4)) ∧
      deimPrecomputedMatrix (Φ 4) (Φ 4) ϱ₅ = (deimSubmatrix ϱ₅ (Φ 4))⁻¹) ∧
    (reducedNormalMatrix A ΦBlk *ᵥ yRed = reducedRhs A ΦBlk f ∧
      romObjective (reducedNormalMatrix A ΦBlk) (reducedRhs A ΦBlk f) yRed = 0 ∧
      projectedConstraint ΦBlk (liftedClosureMap (by decide : 4 ≤ 8) (eulerClosureFCons gammaAir))
        yRed = 0 ∧
      eulerDeimReducedH1 (Φ 0) (Φ 1) (Φ 2) (Φ 4) (Φ 4) ϱ₅
        (eulerWitnessReducedCoords 0) (eulerWitnessReducedCoords 1)
        (eulerWitnessReducedCoords 2) (eulerWitnessReducedCoords 4) = 0) ∧
    (∀ x : Fin 2,
      recoverEulerState (fun c ↦ (blockVecEquiv 8 2).symm (ΦBlk *ᵥ yRed) c x) = s x) := by
  dsimp only
  have hs_adm : ∀ x : Fin 2, IsAdmissibleEulerState (eulerWitnessState x) := by
    intro x
    rw [isAdmissibleEulerState_iff]
    fin_cases x <;> simp [eulerWitnessState]
  have hs_clos : ∀ x : Fin 2,
      eulerClosureResidual gammaAir (eulerObservables gammaAir (eulerWitnessState x)) = 0 :=
    fun x ↦ by
      obtain ⟨hρ, hu, hv⟩ := isAdmissibleEulerState_iff.mp (hs_adm x)
      exact eulerClosureResidual_observables hρ.ne' hu hv gammaAir_gt_one.ne'
  have hArank : (eulerDiscreteMatrix eulerWitnessGx eulerWitnessGy).rank = 8 :=
    rank_eulerDiscreteMatrix_of_isUnit_left isUnit_eulerWitnessGx eulerWitnessGy
  have hΦOrtho : (podBlockBasis eulerWitnessPodBasis).IsOrthonormalCols :=
    isOrthonormalCols_podBlockBasis isOrthonormalCols_eulerWitnessPodBasis
  have hCstBase : naca0012CstParams ∈
      cstPerturbBox |cstDefaultPerturbRadius| naca0012CstParams :=
    self_mem_cstPerturbBox (abs_nonneg cstDefaultPerturbRadius) naca0012CstParams
  have hCstPert : eulerWitnessCstAirfoil ∈ cstPerturbBox (3 / 10) naca0012CstParams := by
    rw [mem_cstPerturbBox_iff]
    intro r j
    change |(11 / 10 : ℝ) * naca0012CstParams r j - naca0012CstParams r j| ≤
      (3 / 10 : ℝ) * |naca0012CstParams r j|
    have hsub : (11 / 10 : ℝ) * naca0012CstParams r j - naca0012CstParams r j =
        (1 / 10 : ℝ) * naca0012CstParams r j := by ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    linarith [abs_nonneg (naca0012CstParams r j)]
  have hCstThick : 0 < cstAirfoilThickness 2 naca0012CstParams (1 / 2) :=
    naca0012_thickness_pos (by norm_num)
  have hCstSymm : ∀ ψ ∈ Set.Icc (0 : ℝ) 1,
      airfoilCstCurve 2 (eulerWitnessCstAirfoil 1) ψ =
        -airfoilCstCurve 2 (eulerWitnessCstAirfoil 0) ψ := by
    refine (airfoilCstCurve_lower_eq_neg_upper_iff eulerWitnessCstAirfoil).mp ?_
    ext j
    change (11 / 10 : ℝ) * naca0012CstParams 1 j = -((11 / 10 : ℝ) * naca0012CstParams 0 j)
    have hj := congrFun naca0012CstParams_lower_eq_neg_upper j
    simp only [Pi.neg_apply] at hj
    rw [hj]
    ring
  obtain ⟨hϱ_inj, hϱ_unit⟩ :=
    isUnit_deimSubmatrix_deimIndices_of_isOrthonormalCols (isOrthonormalCols_eulerWitnessPodBasis 4)
  have hCollapse :
      deimPrecomputedMatrix (eulerWitnessPodBasis 4) (eulerWitnessPodBasis 4)
        eulerWitnessDeimIndices5 =
      (deimSubmatrix eulerWitnessDeimIndices5 (eulerWitnessPodBasis 4))⁻¹ :=
    deimPrecomputedMatrix_self_eq_inv (isOrthonormalCols_eulerWitnessPodBasis 4)
      eulerWitnessDeimIndices5
  let A := eulerDiscreteMatrix eulerWitnessGx eulerWitnessGy
  let ΦBlk := podBlockBasis eulerWitnessPodBasis
  let yRed := modeVecEquiv eulerWitnessModes eulerWitnessReducedCoords
  have hAy : A *ᵥ (ΦBlk *ᵥ yRed) = eulerWitnessRhs := by
    dsimp only [A, ΦBlk, yRed]
    rw [podBlockBasis_mulVec_eulerWitness]
    rfl
  have hNormalEq : reducedNormalMatrix A ΦBlk *ᵥ yRed = reducedRhs A ΦBlk eulerWitnessRhs := by
    obtain ⟨h12, h23⟩ := petrovGalerkin_iff_galerkin_normal_iff_rom A ΦBlk eulerWitnessRhs yRed
    rw [← h23, ← h12, hAy, sub_self, Matrix.mulVec_zero]
  have hObjZero : romObjective (reducedNormalMatrix A ΦBlk)
      (reducedRhs A ΦBlk eulerWitnessRhs) yRed = 0 :=
    (romObjective_eq_zero_iff _ _ _).mpr hNormalEq
  have hFullClosure : closureResidual (by decide : 4 ≤ 8) (eulerClosureFCons gammaAir)
      ((blockVecEquiv 8 2).symm (ΦBlk *ᵥ yRed)) = 0 := by
    ext i x
    rw [closureResidual_eulerClosureFCons_eq]
    have hcell : (fun c : Fin 8 ↦ (blockVecEquiv 8 2).symm (ΦBlk *ᵥ yRed) c x) =
        eulerObservables gammaAir (eulerWitnessState x) := by
      ext c
      dsimp only [ΦBlk, yRed]
      rw [podBlockBasis_mulVec_eulerWitness, blockVecEquiv_symm_apply,
        eulerDiscreteObs_finProdFinEquiv]
    rw [hcell]
    exact congrFun (hs_clos x) i
  have hProjCons : projectedConstraint ΦBlk
      (liftedClosureMap (by decide : 4 ≤ 8) (eulerClosureFCons gammaAir)) yRed = 0 := by
    rw [projectedConstraint_def]
    have hMap0 : liftedClosureMap (by decide : 4 ≤ 8) (eulerClosureFCons gammaAir)
        (ΦBlk *ᵥ yRed) = 0 :=
      (liftedClosureMap_eq_zero_iff (by decide : 4 ≤ 8) (eulerClosureFCons gammaAir) _).mpr
        hFullClosure
    rw [hMap0, Matrix.mulVec_zero]
  have hDeimH1 : eulerDeimReducedH1
      (eulerWitnessPodBasis 0) (eulerWitnessPodBasis 1) (eulerWitnessPodBasis 2)
      (eulerWitnessPodBasis 4) (eulerWitnessPodBasis 4) eulerWitnessDeimIndices5
      (eulerWitnessReducedCoords 0) (eulerWitnessReducedCoords 1)
      (eulerWitnessReducedCoords 2) (eulerWitnessReducedCoords 4) = 0 :=
    eulerDeimReducedH1_self_eq_zero_of_observables gammaAir hs_adm
      (isOrthonormalCols_eulerWitnessPodBasis 4) hϱ_unit
      (funext (eulerWitnessPodBasis_mulVec_coords 0))
      (funext (eulerWitnessPodBasis_mulVec_coords 1))
      (funext (eulerWitnessPodBasis_mulVec_coords 2))
      (funext (eulerWitnessPodBasis_mulVec_coords 4))
  have hRecov : ∀ x : Fin 2,
      recoverEulerState (fun c ↦ (blockVecEquiv 8 2).symm (ΦBlk *ᵥ yRed) c x) =
        eulerWitnessState x := by
    intro x
    have hcell : (fun c : Fin 8 ↦ (blockVecEquiv 8 2).symm (ΦBlk *ᵥ yRed) c x) =
        eulerObservables gammaAir (eulerWitnessState x) := by
      ext c
      dsimp only [ΦBlk, yRed]
      rw [podBlockBasis_mulVec_eulerWitness, blockVecEquiv_symm_apply,
        eulerDiscreteObs_finProdFinEquiv]
    rw [hcell]
    exact recoverEulerState_observables gammaAir (hs_adm x)
  exact ⟨⟨eulerWitnessState_zero_ne_one, hs_adm, hs_clos⟩,
    ⟨isUnit_eulerWitnessGx, isUnit_eulerWitnessGy, hArank, hΦOrtho,
      posDef_eulerWitness_reducedNormalMatrix⟩,
    ⟨hCstBase, hCstPert, hCstThick, hCstSymm⟩,
    ⟨hϱ_inj, hϱ_unit, hCollapse⟩,
    ⟨hNormalEq, hObjZero, hProjCons, hDeimH1⟩,
    hRecov⟩

end EndToEndEulerWitness

end Papers.arxiv_1811_05765
