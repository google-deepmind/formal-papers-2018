module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Pinaki Ranjan Ghosh,
   "Rectifying curves on a smooth surface immersed in the euclidean space", arXiv:1808.03270
   (v1), https://arxiv.org/abs/1808.03270. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Orthogonal Differential Frame Matrix and Cross-Product Leibniz Calculus

This module develops the $3 \times 3$ special orthogonal matrix algebra and coordinate partial
derivative calculus for the differential frame map $F_*(u, v)$ between parametrized surfaces in
$\mathbb{R}^3$, under standard Lean axioms:

1. **Cross-product action of $3 \times 3$ matrices**: for any
   $M \in \mathrm{Mat}_{3 \times 3}(\mathbb{R})$,
   $(Mx) \times (My) = \mathrm{adj}(M)^\top (x \times y)$, so every special orthogonal matrix
   ($M^\top M = I$, $\det M = 1$) preserves the Euclidean cross product on $\mathbb{R}^3$.
2. **Canonical tangent-normal frame matrix and $F_*(u, v)$**: `tangentNormalMatrix φ p`
   assembles
   $(\partial_0 \varphi, \partial_1 \varphi, \partial_0 \varphi \times \partial_1 \varphi)$ as
   columns with $\det = \|\partial_0 \varphi \times \partial_1 \varphi\|^2$, and
   `isometryFrameMatrix φ barPhi p` is the unique matrix mapping
   $(\partial_0 \varphi, \partial_1 \varphi, \partial_0 \varphi \times \partial_1 \varphi)$ to
   $(\partial_0 \bar{\varphi}, \partial_1 \bar{\varphi},
   \partial_0 \bar{\varphi} \times \partial_1 \bar{\varphi})$. When the first fundamental forms
   agree at a regular point, `isometryFrameMatrix φ barPhi p` belongs to $\mathrm{SO}(3)$ and
   preserves the unit normal and all cross products.
3. **Coordinate partial derivatives and cross-product Leibniz identities**: differentiability of
   `tangentNormalMatrix` and `isometryFrameMatrix`, the product rule `matrixPartialDeriv_mulVec_eq`,
   the four second-partial identities, and all six cross-product Leibniz identities.

## Main declarations

- `Papers.arxiv_1808_03270.cross_mulVec_eq_adjugate_transpose`,
  `Papers.arxiv_1808_03270.mulVec_cross3_of_orth_det_one`
- `Papers.arxiv_1808_03270.tangentNormalMatrix`,
  `Papers.arxiv_1808_03270.det_tangentNormalMatrix`,
  `Papers.arxiv_1808_03270.isUnit_det_tangentNormalMatrix`,
  `Papers.arxiv_1808_03270.transpose_mul_tangentNormalMatrix`
- `Papers.arxiv_1808_03270.isometryFrameMatrix`,
  `Papers.arxiv_1808_03270.isometryFrameMatrix_mulVec_paramTangent`,
  `Papers.arxiv_1808_03270.isometryFrameMatrix_mulVec_normalCross`,
  `Papers.arxiv_1808_03270.isometryFrameMatrix_mulVec_unitNormal`,
  `Papers.arxiv_1808_03270.eq_isometryFrameMatrix_of_mulVec`,
  `Papers.arxiv_1808_03270.transpose_mul_isometryFrameMatrix`,
  `Papers.arxiv_1808_03270.isometryFrameMatrix_mul_transpose`,
  `Papers.arxiv_1808_03270.det_isometryFrameMatrix`,
  `Papers.arxiv_1808_03270.isometryFrameMatrix_mulVec_cross3`
- `Papers.arxiv_1808_03270.matrixPartialDeriv`,
  `Papers.arxiv_1808_03270.differentiableAt_tangentNormalMatrix`,
  `Papers.arxiv_1808_03270.differentiableAt_isometryFrameMatrix`,
  `Papers.arxiv_1808_03270.matrixPartialDeriv_mulVec_eq`,
  `Papers.arxiv_1808_03270.paramSecondDeriv_eq_of_mulVec_paramTangent`,
  `Papers.arxiv_1808_03270.cross3_mulVec_matrixPartialDeriv_eq`

## Source correspondence

Corresponds to Section 4 of Absos Ali Shaikh and Pinaki Ranjan Ghosh, *Rectifying curves on a
smooth surface immersed in the euclidean space* (`arXiv:1808.03270v1`):
- Construction and orthogonality of the $3 \times 3$ differential frame matrix $F_*(u, v)$
  (compiled equations `(5)`–`(6)`): `tangentNormalMatrix`, `isometryFrameMatrix`,
  `transpose_mul_isometryFrameMatrix`, `isometryFrameMatrix_mul_transpose`,
  `det_isometryFrameMatrix`, `isometryFrameMatrix_mulVec_cross3`.
- Coordinate partial derivatives of $F_* \phi_u$ and $F_* \phi_v$ (compiled equation `(7)`):
  `matrixPartialDeriv_mulVec_eq`, `paramSecondDeriv_eq_of_mulVec_paramTangent`,
  `paramSecondDeriv_zero_zero_eq`, `paramSecondDeriv_one_one_eq`,
  `paramSecondDeriv_zero_one_eq_zero`, `paramSecondDeriv_zero_one_eq_one`.
- Cross-product Leibniz identities for $(F_* \phi_c) \times (\partial_a F_* \phi_b)$
  (compiled equations `(8)`–`(9)`): `cross3_mulVec_matrixPartialDeriv_eq` and its six component
  corollaries.

## Formalization notes

See `README.md` (`## Formalization Notes`) for package-level notes.
-/

@[expose] public section

open Function Matrix WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_1808_03270

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Cross-product action of $3 \times 3$ special orthogonal matrices -/

section CrossProductAction

/-- For any $3 \times 3$ real matrix $M$ and vectors $x, y \in \mathbb{R}^3$, the cross product of
$M x$ and $M y$ equals the transpose of the adjugate of $M$ applied to $x \times y$. -/
theorem cross_mulVec_eq_adjugate_transpose (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (M *ᵥ x) ⨯₃ (M *ᵥ y) = M.adjugateᵀ *ᵥ (x ⨯₃ y) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, cross_apply, Matrix.adjugate_apply, Matrix.det_fin_three,
      Fin.sum_univ_three] <;>
    ring

/-- Every $3 \times 3$ special orthogonal matrix ($M^\top M = I$ and $\det M = 1$) preserves the
Euclidean cross product on $\mathbb{R}^3$. -/
theorem mulVec_cross3_of_orth_det_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) (x y : ℝ³) :
    toLp 2 (M *ᵥ ofLp (InnerProductGeometry.cross3 x y)) =
      InnerProductGeometry.cross3 (toLp 2 (M *ᵥ ofLp x)) (toLp 2 (M *ᵥ ofLp y)) := by
  have hadj : M.adjugate = Mᵀ := by
    calc
      M.adjugate = 1 * M.adjugate := (Matrix.one_mul _).symm
      _ = (Mᵀ * M) * M.adjugate := by rw [horth]
      _ = Mᵀ * (M * M.adjugate) := Matrix.mul_assoc _ _ _
      _ = Mᵀ * (M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [Matrix.mul_adjugate]
      _ = Mᵀ := by simp [hdet]
  have hadjT : M.adjugateᵀ = M := by rw [hadj, Matrix.transpose_transpose]
  simp only [InnerProductGeometry.cross3_def, ofLp_toLp,
    cross_mulVec_eq_adjugate_transpose, hadjT]

/-- Every $3 \times 3$ orthogonal matrix ($M^\top M = I$) preserves the Euclidean inner product
on $\mathbb{R}^3$. -/
theorem inner_mulVec_of_orth {M : Matrix (Fin 3) (Fin 3) ℝ} (horth : Mᵀ * M = 1) (x y : ℝ³) :
    inner ℝ (toLp 2 (M *ᵥ ofLp x)) (toLp 2 (M *ᵥ ofLp y)) = inner ℝ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, ofLp_toLp, ofLp_toLp, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, horth, Matrix.one_mulVec]

end CrossProductAction

/-! ### Canonical tangent-normal basis matrix and differential matrix $F_*(u, v)$ -/

section FrameMatrix

/-- The canonical $3 \times 3$ tangent-normal basis matrix of a surface parametrization
$\varphi : \mathbb{R}^2 \to \mathbb{R}^3$ at $p$, whose columns are $\partial_0 \varphi(p)$,
$\partial_1 \varphi(p)$, and $\partial_0 \varphi(p) \times \partial_1 \varphi(p)$. -/
def tangentNormalMatrix (φ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with
    | 0 => (ParametricSurface.paramTangent φ p 0).ofLp i
    | 1 => (ParametricSurface.paramTangent φ p 1).ofLp i
    | 2 => (ParametricSurface.normalCross φ p).ofLp i

/-- Defining formula for `tangentNormalMatrix`. -/
theorem tangentNormalMatrix_def (φ : ℝ² → ℝ³) (p : ℝ²) :
    tangentNormalMatrix φ p =
      Matrix.of fun i j ↦ match j with
        | 0 => (ParametricSurface.paramTangent φ p 0).ofLp i
        | 1 => (ParametricSurface.paramTangent φ p 1).ofLp i
        | 2 => (ParametricSurface.normalCross φ p).ofLp i := rfl

/-- Column-$0$ entry evaluation of `tangentNormalMatrix`. -/
@[simp, grind =]
theorem tangentNormalMatrix_apply_zero (φ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 3) :
    tangentNormalMatrix φ p i 0 = (ParametricSurface.paramTangent φ p 0).ofLp i := rfl

/-- Column-$1$ entry evaluation of `tangentNormalMatrix`. -/
@[simp, grind =]
theorem tangentNormalMatrix_apply_one (φ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 3) :
    tangentNormalMatrix φ p i 1 = (ParametricSurface.paramTangent φ p 1).ofLp i := rfl

/-- Column-$2$ entry evaluation of `tangentNormalMatrix`. -/
@[simp, grind =]
theorem tangentNormalMatrix_apply_two (φ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 3) :
    tangentNormalMatrix φ p i 2 = (ParametricSurface.normalCross φ p).ofLp i := rfl

/-- Column $0$ of `tangentNormalMatrix φ p` is `ofLp (ParametricSurface.paramTangent φ p 0)`. -/
@[simp]
theorem tangentNormalMatrix_col_zero (φ : ℝ² → ℝ³) (p : ℝ²) :
    (tangentNormalMatrix φ p).col 0 = ofLp (ParametricSurface.paramTangent φ p 0) := by
  ext i; rfl

/-- Column $1$ of `tangentNormalMatrix φ p` is `ofLp (ParametricSurface.paramTangent φ p 1)`. -/
@[simp]
theorem tangentNormalMatrix_col_one (φ : ℝ² → ℝ³) (p : ℝ²) :
    (tangentNormalMatrix φ p).col 1 = ofLp (ParametricSurface.paramTangent φ p 1) := by
  ext i; rfl

/-- Column $2$ of `tangentNormalMatrix φ p` is `ofLp (ParametricSurface.normalCross φ p)`. -/
@[simp]
theorem tangentNormalMatrix_col_two (φ : ℝ² → ℝ³) (p : ℝ²) :
    (tangentNormalMatrix φ p).col 2 = ofLp (ParametricSurface.normalCross φ p) := by
  ext i; rfl

/-- Action of `tangentNormalMatrix φ p` on `ofLp (EuclideanSpace.single 0 1)` yields
$\partial_0 \varphi(p)$. -/
theorem tangentNormalMatrix_mulVec_single_zero (φ : ℝ² → ℝ³) (p : ℝ²) :
    tangentNormalMatrix φ p *ᵥ ofLp (EuclideanSpace.single (0 : Fin 3) 1) =
      ofLp (ParametricSurface.paramTangent φ p 0) := by
  simp

/-- Action of `tangentNormalMatrix φ p` on `ofLp (EuclideanSpace.single 1 1)` yields
$\partial_1 \varphi(p)$. -/
theorem tangentNormalMatrix_mulVec_single_one (φ : ℝ² → ℝ³) (p : ℝ²) :
    tangentNormalMatrix φ p *ᵥ ofLp (EuclideanSpace.single (1 : Fin 3) 1) =
      ofLp (ParametricSurface.paramTangent φ p 1) := by
  simp

/-- Action of `tangentNormalMatrix φ p` on `ofLp (EuclideanSpace.single 2 1)` yields
$\partial_0 \varphi(p) \times \partial_1 \varphi(p)$. -/
theorem tangentNormalMatrix_mulVec_single_two (φ : ℝ² → ℝ³) (p : ℝ²) :
    tangentNormalMatrix φ p *ᵥ ofLp (EuclideanSpace.single (2 : Fin 3) 1) =
      ofLp (ParametricSurface.normalCross φ p) := by
  simp

/-- Action of `tangentNormalMatrix φ p` on `ofLp (EuclideanSpace.single j.castSucc 1)` for
`j : Fin 2` yields $\partial_j \varphi(p)$. -/
theorem tangentNormalMatrix_mulVec_single_castSucc (φ : ℝ² → ℝ³) (p : ℝ²) (j : Fin 2) :
    tangentNormalMatrix φ p *ᵥ ofLp (EuclideanSpace.single j.castSucc 1) =
      ofLp (ParametricSurface.paramTangent φ p j) := by
  fin_cases j <;> simp

/-- **Determinant identity.** The determinant of `tangentNormalMatrix φ p` equals the squared
Euclidean norm of `ParametricSurface.normalCross φ p`. -/
theorem det_tangentNormalMatrix (φ : ℝ² → ℝ³) (p : ℝ²) :
    (tangentNormalMatrix φ p).det = ‖ParametricSurface.normalCross φ p‖ ^ 2 := by
  let u := ofLp (ParametricSurface.paramTangent φ p 0)
  let v := ofLp (ParametricSurface.paramTangent φ p 1)
  let n := ofLp (ParametricSurface.normalCross φ p)
  have hT : (tangentNormalMatrix φ p)ᵀ = ![u, v, n] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_transpose, hT, ← triple_product_eq_det,
    triple_product_permutation u v n, triple_product_permutation v n u]
  change n ⬝ᵥ n = ‖ParametricSurface.normalCross φ p‖ ^ 2
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- At a regular point (`ParametricSurface.normalCross φ p ≠ 0`), `tangentNormalMatrix φ p` has
unit determinant. -/
theorem isUnit_det_tangentNormalMatrix {φ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0) :
    IsUnit (tangentNormalMatrix φ p).det := by
  rw [det_tangentNormalMatrix, isUnit_iff_ne_zero]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)

/-- **Gram matrix identity.** `(tangentNormalMatrix φ p)ᵀ * tangentNormalMatrix φ p` is block
diagonal with top-left $2 \times 2$ block `ParametricSurface.firstFundForm φ p` and bottom-right
entry `‖ParametricSurface.normalCross φ p‖ ^ 2`. -/
theorem transpose_mul_tangentNormalMatrix (φ : ℝ² → ℝ³) (p : ℝ²) :
    (tangentNormalMatrix φ p)ᵀ * tangentNormalMatrix φ p =
      Matrix.of
        ![![ParametricSurface.firstFundForm φ p 0 0,
            ParametricSurface.firstFundForm φ p 0 1, 0],
          ![ParametricSurface.firstFundForm φ p 1 0,
            ParametricSurface.firstFundForm φ p 1 1, 0],
          ![0, 0, ‖ParametricSurface.normalCross φ p‖ ^ 2]] := by
  let cols : Fin 3 → ℝ³ :=
    ![ParametricSurface.paramTangent φ p 0,
      ParametricSurface.paramTangent φ p 1,
      ParametricSurface.normalCross φ p]
  have hcol : ∀ k j : Fin 3, tangentNormalMatrix φ p k j = (cols j).ofLp k := by
    intro k j
    fin_cases j <;> rfl
  have hentry : ∀ i j : Fin 3,
      ((tangentNormalMatrix φ p)ᵀ * tangentNormalMatrix φ p) i j =
        inner ℝ (cols i) (cols j) := by
    intro i j
    simp [Matrix.mul_apply, hcol, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  ext i j
  rw [hentry i j]
  fin_cases i <;> fin_cases j <;>
    simp [cols, ParametricSurface.firstFundForm_apply]

/-- The canonical $3 \times 3$ differential frame matrix $F_*(p)$ mapping the tangent-normal
basis of $\varphi$ at $p$ to that of $\bar{\varphi}$ at $p$. -/
def isometryFrameMatrix (φ barPhi : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  tangentNormalMatrix barPhi p * (tangentNormalMatrix φ p)⁻¹

/-- Defining formula for `isometryFrameMatrix`. -/
theorem isometryFrameMatrix_def (φ barPhi : ℝ² → ℝ³) (p : ℝ²) :
    isometryFrameMatrix φ barPhi p =
      tangentNormalMatrix barPhi p * (tangentNormalMatrix φ p)⁻¹ := rfl

/-- At a regular point of $\varphi$, `isometryFrameMatrix φ barPhi p` maps each coordinate tangent
vector $\partial_j \varphi(p)$ to $\partial_j \bar{\varphi}(p)$. -/
theorem isometryFrameMatrix_mulVec_paramTangent {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0) (j : Fin 2) :
    toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp (ParametricSurface.paramTangent φ p j)) =
      ParametricSurface.paramTangent barPhi p j := by
  have hdet := isUnit_det_tangentNormalMatrix hnc
  calc
    toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp (ParametricSurface.paramTangent φ p j))
      = toLp 2 ((tangentNormalMatrix barPhi p * (tangentNormalMatrix φ p)⁻¹) *ᵥ
          (tangentNormalMatrix φ p *ᵥ ofLp (EuclideanSpace.single j.castSucc 1))) := by
          rw [isometryFrameMatrix_def, tangentNormalMatrix_mulVec_single_castSucc]
    _ = toLp 2 (tangentNormalMatrix barPhi p *ᵥ
          (((tangentNormalMatrix φ p)⁻¹ * tangentNormalMatrix φ p) *ᵥ
            ofLp (EuclideanSpace.single j.castSucc 1))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ParametricSurface.paramTangent barPhi p j := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
            tangentNormalMatrix_mulVec_single_castSucc, toLp_ofLp]

/-- At a regular point of $\varphi$, `isometryFrameMatrix φ barPhi p` maps
`ParametricSurface.normalCross φ p` to `ParametricSurface.normalCross barPhi p`. -/
theorem isometryFrameMatrix_mulVec_normalCross {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0) :
    toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp (ParametricSurface.normalCross φ p)) =
      ParametricSurface.normalCross barPhi p := by
  have hdet := isUnit_det_tangentNormalMatrix hnc
  calc
    toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp (ParametricSurface.normalCross φ p))
      = toLp 2 ((tangentNormalMatrix barPhi p * (tangentNormalMatrix φ p)⁻¹) *ᵥ
          (tangentNormalMatrix φ p *ᵥ ofLp (EuclideanSpace.single (2 : Fin 3) 1))) := by
          rw [isometryFrameMatrix_def, tangentNormalMatrix_mulVec_single_two]
    _ = toLp 2 (tangentNormalMatrix barPhi p *ᵥ
          (((tangentNormalMatrix φ p)⁻¹ * tangentNormalMatrix φ p) *ᵥ
            ofLp (EuclideanSpace.single (2 : Fin 3) 1))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = ParametricSurface.normalCross barPhi p := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
            tangentNormalMatrix_mulVec_single_two, toLp_ofLp]

/-- At a regular point where the first fundamental forms of $\varphi$ and $\bar{\varphi}$ agree,
`isometryFrameMatrix φ barPhi p` maps `ParametricSurface.unitNormal φ p` to
`ParametricSurface.unitNormal barPhi p`. -/
theorem isometryFrameMatrix_mulVec_unitNormal {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p) :
    toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp (ParametricSurface.unitNormal φ p)) =
      ParametricSurface.unitNormal barPhi p := by
  have hnorm : ‖ParametricSurface.normalCross barPhi p‖ = ‖ParametricSurface.normalCross φ p‖ := by
    rw [ParametricSurface.norm_normalCross_eq_sqrt_det,
      ParametricSurface.norm_normalCross_eq_sqrt_det, hI]
  rw [ParametricSurface.unitNormal_def, ofLp_smul, Matrix.mulVec_smul, toLp_smul,
    isometryFrameMatrix_mulVec_normalCross hnc, ← hnorm, ← ParametricSurface.unitNormal_def]

/-- **Uniqueness of the differential frame matrix.** Any $3 \times 3$ matrix $M$ mapping
$\partial_0 \varphi(p)$, $\partial_1 \varphi(p)$, and
$\partial_0 \varphi(p) \times \partial_1 \varphi(p)$ to $\partial_0 \bar{\varphi}(p)$,
$\partial_1 \bar{\varphi}(p)$, and $\partial_0 \bar{\varphi}(p) \times \partial_1 \bar{\varphi}(p)$
at a regular point of $\varphi$ coincides with `isometryFrameMatrix φ barPhi p`. -/
theorem eq_isometryFrameMatrix_of_mulVec {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (h0 : toLp 2 (M *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)) =
      ParametricSurface.paramTangent barPhi p 0)
    (h1 : toLp 2 (M *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)) =
      ParametricSurface.paramTangent barPhi p 1)
    (h2 : toLp 2 (M *ᵥ ofLp (ParametricSurface.normalCross φ p)) =
      ParametricSurface.normalCross barPhi p) :
    M = isometryFrameMatrix φ barPhi p := by
  have hMmul : M * tangentNormalMatrix φ p = tangentNormalMatrix barPhi p := by
    ext i j
    fin_cases j
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : ℝ³ ↦ v.ofLp i) h0
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : ℝ³ ↦ v.ofLp i) h1
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : ℝ³ ↦ v.ofLp i) h2
  have hdet := isUnit_det_tangentNormalMatrix hnc
  calc
    M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (tangentNormalMatrix φ p * (tangentNormalMatrix φ p)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet]
    _ = (M * tangentNormalMatrix φ p) * (tangentNormalMatrix φ p)⁻¹ :=
        (Matrix.mul_assoc _ _ _).symm
    _ = isometryFrameMatrix φ barPhi p := by
        rw [hMmul, isometryFrameMatrix_def]

/-- **Column orthogonality of $F_*(p)$.** At a regular point where the first fundamental forms of
$\varphi$ and $\bar{\varphi}$ agree, `isometryFrameMatrix φ barPhi p` is orthogonal:
$F_*(p)^\top F_*(p) = I$. -/
theorem transpose_mul_isometryFrameMatrix {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p) :
    (isometryFrameMatrix φ barPhi p)ᵀ * isometryFrameMatrix φ barPhi p = 1 := by
  have hnormSq :
      ‖ParametricSurface.normalCross barPhi p‖ ^ 2 =
        ‖ParametricSurface.normalCross φ p‖ ^ 2 := by
    rw [← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
      ← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, hI]
  have hGram :
      (tangentNormalMatrix barPhi p)ᵀ * tangentNormalMatrix barPhi p =
        (tangentNormalMatrix φ p)ᵀ * tangentNormalMatrix φ p := by
    rw [transpose_mul_tangentNormalMatrix, transpose_mul_tangentNormalMatrix, hI, hnormSq]
  have hdet := isUnit_det_tangentNormalMatrix hnc
  rw [isometryFrameMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (tangentNormalMatrix barPhi p)ᵀ, hGram,
    Matrix.mul_assoc (tangentNormalMatrix φ p)ᵀ, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet,
    Matrix.transpose_one]

/-- **Row orthogonality of $F_*(p)$.** At a regular point where the first fundamental forms of
$\varphi$ and $\bar{\varphi}$ agree, $F_*(p) F_*(p)^\top = I$. -/
theorem isometryFrameMatrix_mul_transpose {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p) :
    isometryFrameMatrix φ barPhi p * (isometryFrameMatrix φ barPhi p)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_mul_isometryFrameMatrix hnc hI)

/-- **Orientation preservation of $F_*(p)$.** At a regular point where the first fundamental forms
of $\varphi$ and $\bar{\varphi}$ agree, $\det F_*(p) = 1$. -/
theorem det_isometryFrameMatrix {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p) :
    (isometryFrameMatrix φ barPhi p).det = 1 := by
  have hdetB : (tangentNormalMatrix barPhi p).det = (tangentNormalMatrix φ p).det := by
    rw [det_tangentNormalMatrix, det_tangentNormalMatrix,
      ← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
      ← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, hI]
  have hne : (tangentNormalMatrix φ p).det ≠ 0 := (isUnit_det_tangentNormalMatrix hnc).ne_zero
  rw [isometryFrameMatrix_def, Matrix.det_mul, Matrix.det_nonsing_inv, hdetB,
    Ring.inverse_eq_inv, mul_inv_cancel₀ hne]

/-- **Cross-product equivariance of $F_*(p)$.** At a regular point where the first fundamental
forms of $\varphi$ and $\bar{\varphi}$ agree, $F_*(p)(x \times y) = F_*(p)x \times F_*(p)y$ for
all $x, y \in \mathbb{R}^3$. -/
theorem isometryFrameMatrix_mulVec_cross3 {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p)
    (x y : ℝ³) :
    toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp (InnerProductGeometry.cross3 x y)) =
      InnerProductGeometry.cross3
        (toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp x))
        (toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp y)) :=
  mulVec_cross3_of_orth_det_one
    (transpose_mul_isometryFrameMatrix hnc hI) (det_isometryFrameMatrix hnc hI) x y

/-- At a regular point where the first fundamental forms of $\varphi$ and $\bar{\varphi}$ agree,
`isometryFrameMatrix φ barPhi p` preserves the Euclidean inner product on $\mathbb{R}^3$. -/
theorem isometryFrameMatrix_inner_mulVec {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross φ p ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p)
    (x y : ℝ³) :
    inner ℝ
        (toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp x))
        (toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp y)) =
      inner ℝ x y :=
  inner_mulVec_of_orth (transpose_mul_isometryFrameMatrix hnc hI) x y

end FrameMatrix

/-! ### Coordinate partial derivatives and cross-product Leibniz identities -/

section PartialDerivativesAndLeibniz

/-- Coordinate partial derivative $\frac{\partial M}{\partial u^i}(p)$ of a matrix field
$M : \mathbb{R}^2 \to \mathrm{Mat}_{3 \times 3}(\mathbb{R})$. -/
def matrixPartialDeriv (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 2) (p : ℝ²) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fderiv ℝ M p (EuclideanSpace.single i 1)

/-- Defining formula for `matrixPartialDeriv`. -/
theorem matrixPartialDeriv_def (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 2) (p : ℝ²) :
    matrixPartialDeriv M i p = fderiv ℝ M p (EuclideanSpace.single i 1) := rfl

private def entryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j

private def ofCLM {m n : ℕ} : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    n
    fun f ↦ by
      have hsup : ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖f i j‖₊) ≤
          (n : NNReal) * ‖f‖₊ := by
        refine Finset.sup_le fun i _ ↦ ?_
        calc
          ∑ j : Fin n, ‖f i j‖₊ ≤ ∑ _j : Fin n, ‖f‖₊ :=
            Finset.sum_le_sum fun j _ ↦
              (nnNorm_le_pi_nnNorm (f i) j).trans (nnNorm_le_pi_nnNorm f i)
          _ = (n : NNReal) * ‖f‖₊ := by simp
      change ‖Matrix.of f‖ ≤ (n : ℝ) * ‖f‖
      rw [Matrix.linfty_opNorm_def]
      exact_mod_cast hsup

private def mulVecLpBL : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun M ↦
        { toFun := fun x ↦ toLp 2 (M *ᵥ ofLp x)
          map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
          map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }
      map_add' := fun M N ↦ by ext x i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext x i; simp [Matrix.smul_mulVec] }
    3
    fun M x ↦ by
      have hof : ‖ofLp x‖ ≤ ‖x‖ :=
        pi_norm_le_iff_of_nonneg (norm_nonneg x) |>.mpr fun k ↦ PiLp.norm_apply_le x k
      have hmv : ‖M *ᵥ ofLp x‖ ≤ ‖M‖ * ‖x‖ :=
        (Matrix.linfty_opNorm_mulVec M (ofLp x)).trans
          (mul_le_mul_of_nonneg_left hof (norm_nonneg M))
      have hsq : ‖toLp 2 (M *ᵥ ofLp x)‖ ^ 2 ≤ (3 * ‖M‖ * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle : ∀ i : Fin 3, ‖(M *ᵥ ofLp x) i‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
          intro i
          have hi := (norm_le_pi_norm (M *ᵥ ofLp x) i).trans hmv
          exact sq_le_sq' (by linarith [norm_nonneg ((M *ᵥ ofLp x) i)]) hi
        calc
          ∑ i : Fin 3, ‖(M *ᵥ ofLp x) i‖ ^ 2 ≤ ∑ _i : Fin 3, (‖M‖ * ‖x‖) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hle i
          _ = 3 * (‖M‖ * ‖x‖) ^ 2 := by simp
          _ ≤ (3 * ‖M‖ * ‖x‖) ^ 2 := by nlinarith [sq_nonneg (‖M‖ * ‖x‖)]
      have hnonneg : 0 ≤ 3 * ‖M‖ * ‖x‖ :=
        mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg M)) (norm_nonneg x)
      change ‖toLp 2 (M *ᵥ ofLp x)‖ ≤ 3 * ‖M‖ * ‖x‖
      nlinarith [norm_nonneg (toLp 2 (M *ᵥ ofLp x))]

private def crossBL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ toLp 2 (ofLp u ⨯₃ ofLp v)
          map_add' := fun v w ↦ by
            ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by
            ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by
        ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← InnerProductGeometry.cross3_def, InnerProductGeometry.norm_cross3_sq]
        nlinarith [sq_nonneg ⟪u, v⟫]
      have hle : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (toLp 2 (ofLp u ⨯₃ ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      change ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using hle

private lemma differentiableAt_paramTangent {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (j : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent φ q j) p := by
  simpa only [ParametricSurface.paramTangent_def] using
    (hφ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).differentiableAt

private lemma differentiableAt_normalCross {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (ParametricSurface.normalCross φ) p :=
  (crossBL.hasFDerivAt_of_bilinear
    (differentiableAt_paramTangent hφ 0).hasFDerivAt
    (differentiableAt_paramTangent hφ 1).hasFDerivAt).differentiableAt

/-- At a $C^2$ point of $\varphi$, `tangentNormalMatrix φ` is differentiable at $p$. -/
theorem differentiableAt_tangentNormalMatrix {φ : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (tangentNormalMatrix φ) p := by
  have hpi : DifferentiableAt ℝ (fun q i j ↦ tangentNormalMatrix φ q i j) p := by
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    let proj := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
    fin_cases j
    · exact proj.differentiableAt.comp p (differentiableAt_paramTangent hφ 0)
    · exact proj.differentiableAt.comp p (differentiableAt_paramTangent hφ 1)
    · exact proj.differentiableAt.comp p (differentiableAt_normalCross hφ)
  exact ofCLM.differentiableAt.comp p hpi

private lemma differentiableAt_matrix_inv {n : ℕ} {A : ℝ² → Matrix (Fin n) (Fin n) ℝ}
    {p : ℝ²} (hA : DifferentiableAt ℝ A p) (hdet : IsUnit (A p).det) :
    DifferentiableAt ℝ (fun q ↦ (A q)⁻¹) p := by
  have hdet_ne : (A p).det ≠ 0 := hdet.ne_zero
  have hdet_diff : DifferentiableAt ℝ (fun q ↦ (A q).det) p :=
    (Matrix.differentiable_det (A p)).comp p hA
  have hinv_det : DifferentiableAt ℝ (fun q ↦ ((A q).det)⁻¹) p := hdet_diff.inv hdet_ne
  have hA_entry : ∀ i j, DifferentiableAt ℝ (fun q ↦ A q i j) p :=
    fun i j ↦ (entryCLM i j).differentiableAt.comp p hA
  have hadj_diff : DifferentiableAt ℝ (fun q ↦ (A q).adjugate) p :=
    ofCLM.differentiableAt.comp p <|
      differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦
        Matrix.differentiableAt_adjugate_apply A p hA_entry i j
  have hinv_eq :
      (fun q ↦ (A q)⁻¹) = (fun q ↦ ((A q).det)⁻¹) • fun q ↦ (A q).adjugate := by
    funext q
    change (A q)⁻¹ = (A q).det⁻¹ • (A q).adjugate
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact hinv_eq ▸ hinv_det.smul hadj_diff

/-- At a regular point $p$ where both $\varphi$ and $\bar{\varphi}$ are $C^2$,
`isometryFrameMatrix φ barPhi` is differentiable at $p$. -/
theorem differentiableAt_isometryFrameMatrix {φ barPhi : ℝ² → ℝ³} {p : ℝ²}
    (hφ : ContDiffAt ℝ 2 φ p) (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ParametricSurface.normalCross φ p ≠ 0) :
    DifferentiableAt ℝ (isometryFrameMatrix φ barPhi) p :=
  (differentiableAt_tangentNormalMatrix hbarPhi).mul
    (differentiableAt_matrix_inv (differentiableAt_tangentNormalMatrix hφ)
      (isUnit_det_tangentNormalMatrix hnc))

/-- **Product rule for matrix-vector fields.** If
$M : \mathbb{R}^2 \to \mathrm{Mat}_{3 \times 3}(\mathbb{R})$ and
$v : \mathbb{R}^2 \to \mathbb{R}^3$ are differentiable at $p$, then the $i$-th coordinate partial
derivative of $q \mapsto M(q) v(q)$ equals
$\frac{\partial M}{\partial u^i}(p) v(p) + M(p) \frac{\partial v}{\partial u^i}(p)$. -/
theorem matrixPartialDeriv_mulVec_eq {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {v : ℝ² → ℝ³}
    {p : ℝ²} (i : Fin 2) (hM : DifferentiableAt ℝ M p) (hv : DifferentiableAt ℝ v p) :
    fderiv ℝ (fun q ↦ toLp 2 (M q *ᵥ ofLp (v q))) p (EuclideanSpace.single i 1) =
      toLp 2 (matrixPartialDeriv M i p *ᵥ ofLp (v p)) +
        toLp 2 (M p *ᵥ ofLp (fderiv ℝ v p (EuclideanSpace.single i 1))) := by
  have hbil := (mulVecLpBL.isBoundedBilinearMap.hasFDerivAt (M p, v p)).comp p
    (hM.hasFDerivAt.prodMk hv.hasFDerivAt)
  have heval := congrArg (fun L : ℝ² →L[ℝ] ℝ³ ↦ L (EuclideanSpace.single i 1)) hbil.fderiv
  change fderiv ℝ (fun q ↦ toLp 2 (M q *ᵥ ofLp (v q))) p (EuclideanSpace.single i 1) =
    toLp 2 (M p *ᵥ ofLp (fderiv ℝ v p (EuclideanSpace.single i 1))) +
      toLp 2 (matrixPartialDeriv M i p *ᵥ ofLp (v p)) at heval
  rw [add_comm] at heval
  exact heval

private lemma paramSecondDeriv_eq_of_differentiableAt {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : DifferentiableAt ℝ M p)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j)
    (a b : Fin 2) :
    ParametricSurface.paramSecondDeriv barPhi p a b =
      toLp 2 (matrixPartialDeriv M a p *ᵥ ofLp (ParametricSurface.paramTangent φ p b)) +
        toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramSecondDeriv φ p a b)) := by
  have hev :
      (fun q ↦ ParametricSurface.paramTangent barPhi q b) =ᶠ[𝓝 p]
        fun q ↦ toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q b)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (hmap q hq b).symm
  rw [ParametricSurface.paramSecondDeriv_def, hev.fderiv_eq,
    matrixPartialDeriv_mulVec_eq a hM (differentiableAt_paramTangent hφ b),
    ← ParametricSurface.paramSecondDeriv_def]

/-- **Coordinate second-partial identity** for any $C^1$ matrix field $M$ on an open set $U$
mapping $\partial_j \varphi$ to $\partial_j \bar{\varphi}$ on $U$:
$\partial_a \partial_b \bar{\varphi}(p) = \frac{\partial M}{\partial u^a}(p) \partial_b \varphi(p)
+ M(p) \partial_a \partial_b \varphi(p)$. -/
theorem paramSecondDeriv_eq_of_mulVec_paramTangent {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j)
    (a b : Fin 2) :
    ParametricSurface.paramSecondDeriv barPhi p a b =
      toLp 2 (matrixPartialDeriv M a p *ᵥ ofLp (ParametricSurface.paramTangent φ p b)) +
        toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramSecondDeriv φ p a b)) :=
  paramSecondDeriv_eq_of_differentiableAt hU hp
    ((hM.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)) hφ hmap a b

/-- Second partial derivative $\bar{\varphi}_{uu} = \frac{\partial M}{\partial u} \varphi_u +
M \varphi_{uu}$. -/
theorem paramSecondDeriv_zero_zero_eq {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    ParametricSurface.paramSecondDeriv barPhi p 0 0 =
      toLp 2 (matrixPartialDeriv M 0 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)) +
        toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramSecondDeriv φ p 0 0)) :=
  paramSecondDeriv_eq_of_mulVec_paramTangent hU hp hM hφ hmap 0 0

/-- Second partial derivative $\bar{\varphi}_{vv} = \frac{\partial M}{\partial v} \varphi_v +
M \varphi_{vv}$. -/
theorem paramSecondDeriv_one_one_eq {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    ParametricSurface.paramSecondDeriv barPhi p 1 1 =
      toLp 2 (matrixPartialDeriv M 1 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)) +
        toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramSecondDeriv φ p 1 1)) :=
  paramSecondDeriv_eq_of_mulVec_paramTangent hU hp hM hφ hmap 1 1

/-- Mixed second partial derivative $\bar{\varphi}_{uv} = \frac{\partial M}{\partial u} \varphi_v +
M \varphi_{uv}$. -/
theorem paramSecondDeriv_zero_one_eq_zero {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    ParametricSurface.paramSecondDeriv barPhi p 0 1 =
      toLp 2 (matrixPartialDeriv M 0 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)) +
        toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramSecondDeriv φ p 0 1)) :=
  paramSecondDeriv_eq_of_mulVec_paramTangent hU hp hM hφ hmap 0 1

/-- Mixed second partial derivative via Schwarz symmetry:
$\bar{\varphi}_{uv} = \frac{\partial M}{\partial v} \varphi_u + M \varphi_{uv}$. -/
theorem paramSecondDeriv_zero_one_eq_one {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hφ : ContDiffAt ℝ 2 φ p) (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    ParametricSurface.paramSecondDeriv barPhi p 0 1 =
      toLp 2 (matrixPartialDeriv M 1 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)) +
        toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramSecondDeriv φ p 0 1)) := by
  rw [ParametricSurface.paramSecondDeriv_comm hbarPhi 0 1,
    paramSecondDeriv_eq_of_mulVec_paramTangent hU hp hM hφ hmap 1 0,
    ParametricSurface.paramSecondDeriv_comm hφ 1 0]

/-- Second-partial identity specialized to `M = isometryFrameMatrix φ barPhi`. -/
theorem isometryFrameMatrix_paramSecondDeriv_eq {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffAt ℝ 2 φ p) (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ∀ q ∈ U, ParametricSurface.normalCross φ q ≠ 0) (a b : Fin 2) :
    ParametricSurface.paramSecondDeriv barPhi p a b =
      toLp 2 (matrixPartialDeriv (isometryFrameMatrix φ barPhi) a p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p b)) +
        toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ
          ofLp (ParametricSurface.paramSecondDeriv φ p a b)) :=
  paramSecondDeriv_eq_of_differentiableAt hU hp
    (differentiableAt_isometryFrameMatrix hφ hbarPhi (hnc p hp)) hφ
    (fun q hq j ↦ isometryFrameMatrix_mulVec_paramTangent (hnc q hq) j) a b

/-- Second partial derivative $\bar{\varphi}_{uu}$ in terms of `isometryFrameMatrix φ barPhi`. -/
theorem isometryFrameMatrix_paramSecondDeriv_zero_zero {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    {p : ℝ²} (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffAt ℝ 2 φ p)
    (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ∀ q ∈ U, ParametricSurface.normalCross φ q ≠ 0) :
    ParametricSurface.paramSecondDeriv barPhi p 0 0 =
      toLp 2 (matrixPartialDeriv (isometryFrameMatrix φ barPhi) 0 p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p 0)) +
        toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ
          ofLp (ParametricSurface.paramSecondDeriv φ p 0 0)) :=
  isometryFrameMatrix_paramSecondDeriv_eq hU hp hφ hbarPhi hnc 0 0

/-- Second partial derivative $\bar{\varphi}_{vv}$ in terms of `isometryFrameMatrix φ barPhi`. -/
theorem isometryFrameMatrix_paramSecondDeriv_one_one {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    {p : ℝ²} (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffAt ℝ 2 φ p)
    (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ∀ q ∈ U, ParametricSurface.normalCross φ q ≠ 0) :
    ParametricSurface.paramSecondDeriv barPhi p 1 1 =
      toLp 2 (matrixPartialDeriv (isometryFrameMatrix φ barPhi) 1 p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p 1)) +
        toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ
          ofLp (ParametricSurface.paramSecondDeriv φ p 1 1)) :=
  isometryFrameMatrix_paramSecondDeriv_eq hU hp hφ hbarPhi hnc 1 1

/-- Mixed second partial derivative $\bar{\varphi}_{uv}$ in terms of
`matrixPartialDeriv (isometryFrameMatrix φ barPhi) 0 p`. -/
theorem isometryFrameMatrix_paramSecondDeriv_zero_one_zero {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    {p : ℝ²} (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffAt ℝ 2 φ p)
    (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ∀ q ∈ U, ParametricSurface.normalCross φ q ≠ 0) :
    ParametricSurface.paramSecondDeriv barPhi p 0 1 =
      toLp 2 (matrixPartialDeriv (isometryFrameMatrix φ barPhi) 0 p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p 1)) +
        toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ
          ofLp (ParametricSurface.paramSecondDeriv φ p 0 1)) :=
  isometryFrameMatrix_paramSecondDeriv_eq hU hp hφ hbarPhi hnc 0 1

/-- Mixed second partial derivative $\bar{\varphi}_{uv}$ in terms of
`matrixPartialDeriv (isometryFrameMatrix φ barPhi) 1 p`. -/
theorem isometryFrameMatrix_paramSecondDeriv_zero_one_one {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    {p : ℝ²} (hU : IsOpen U) (hp : p ∈ U) (hφ : ContDiffAt ℝ 2 φ p)
    (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ∀ q ∈ U, ParametricSurface.normalCross φ q ≠ 0) :
    ParametricSurface.paramSecondDeriv barPhi p 0 1 =
      toLp 2 (matrixPartialDeriv (isometryFrameMatrix φ barPhi) 1 p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p 0)) +
        toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ
          ofLp (ParametricSurface.paramSecondDeriv φ p 0 1)) := by
  rw [ParametricSurface.paramSecondDeriv_comm hbarPhi 0 1,
    isometryFrameMatrix_paramSecondDeriv_eq hU hp hφ hbarPhi hnc 1 0,
    ParametricSurface.paramSecondDeriv_comm hφ 1 0]

private lemma cross3_mulVec_matrixPartialDeriv_eq_of_differentiableAt {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : DifferentiableAt ℝ M p)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j)
    (a b c : Fin 2) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p c)))
        (toLp 2 (matrixPartialDeriv M a p *ᵥ ofLp (ParametricSurface.paramTangent φ p b))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p c)
        (ParametricSurface.paramSecondDeriv barPhi p a b) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p c)
          (ParametricSurface.paramSecondDeriv φ p a b))) := by
  have hsec := paramSecondDeriv_eq_of_differentiableAt hU hp hM hφ hmap a b
  have hcross := mulVec_cross3_of_orth_det_one hMorth hMdet
    (ParametricSurface.paramTangent φ p c) (ParametricSurface.paramSecondDeriv φ p a b)
  rw [hsec, InnerProductGeometry.cross3_add_right, hcross, hmap p hp c, add_sub_cancel_right]

/-- **Unified cross-product Leibniz identity.** For any $C^1$ matrix field $M$ on an open set
$U$ mapping $\partial_j \varphi$ to $\partial_j \bar{\varphi}$ on $U$ with
$M(p) \in \mathrm{SO}(3)$, and for all $a, b, c \in \mathrm{Fin}\,2$:
$(M(p)\partial_c\varphi(p)) \times (\frac{\partial M}{\partial u^a}(p)\partial_b\varphi(p))
= \partial_c\bar{\varphi}(p) \times \partial_a\partial_b\bar{\varphi}(p)
- M(p)(\partial_c\varphi(p) \times \partial_a\partial_b\varphi(p))$. -/
theorem cross3_mulVec_matrixPartialDeriv_eq {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j)
    (a b c : Fin 2) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p c)))
        (toLp 2 (matrixPartialDeriv M a p *ᵥ ofLp (ParametricSurface.paramTangent φ p b))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p c)
        (ParametricSurface.paramSecondDeriv barPhi p a b) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p c)
          (ParametricSurface.paramSecondDeriv φ p a b))) :=
  cross3_mulVec_matrixPartialDeriv_eq_of_differentiableAt hU hp
    ((hM.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)) hMorth hMdet hφ hmap a b c

/-- First cross-product Leibniz identity:
$(M \varphi_u) \times (\frac{\partial M}{\partial u} \varphi_u)
= \bar{\varphi}_u \times \bar{\varphi}_{uu} - M(\varphi_u \times \varphi_{uu})$. -/
theorem cross3_mulVec_paramTangent_zero_partialDeriv_zero_zero {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
        (toLp 2 (matrixPartialDeriv M 0 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p 0)
        (ParametricSurface.paramSecondDeriv barPhi p 0 0) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p 0)
          (ParametricSurface.paramSecondDeriv φ p 0 0))) :=
  cross3_mulVec_matrixPartialDeriv_eq hU hp hM hMorth hMdet hφ hmap 0 0 0

/-- Second cross-product Leibniz identity:
$(M \varphi_u) \times (\frac{\partial M}{\partial u} \varphi_v)
= \bar{\varphi}_u \times \bar{\varphi}_{uv} - M(\varphi_u \times \varphi_{uv})$. -/
theorem cross3_mulVec_paramTangent_zero_partialDeriv_zero_one {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
        (toLp 2 (matrixPartialDeriv M 0 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p 0)
        (ParametricSurface.paramSecondDeriv barPhi p 0 1) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p 0)
          (ParametricSurface.paramSecondDeriv φ p 0 1))) :=
  cross3_mulVec_matrixPartialDeriv_eq hU hp hM hMorth hMdet hφ hmap 0 1 0

/-- Third cross-product Leibniz identity:
$(M \varphi_u) \times (\frac{\partial M}{\partial v} \varphi_v)
= \bar{\varphi}_u \times \bar{\varphi}_{vv} - M(\varphi_u \times \varphi_{vv})$. -/
theorem cross3_mulVec_paramTangent_zero_partialDeriv_one_one {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0)))
        (toLp 2 (matrixPartialDeriv M 1 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p 0)
        (ParametricSurface.paramSecondDeriv barPhi p 1 1) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p 0)
          (ParametricSurface.paramSecondDeriv φ p 1 1))) :=
  cross3_mulVec_matrixPartialDeriv_eq hU hp hM hMorth hMdet hφ hmap 1 1 0

/-- Fourth cross-product Leibniz identity:
$(M \varphi_v) \times (\frac{\partial M}{\partial u} \varphi_u)
= \bar{\varphi}_v \times \bar{\varphi}_{uu} - M(\varphi_v \times \varphi_{uu})$. -/
theorem cross3_mulVec_paramTangent_one_partialDeriv_zero_zero {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
        (toLp 2 (matrixPartialDeriv M 0 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 0))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p 1)
        (ParametricSurface.paramSecondDeriv barPhi p 0 0) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p 1)
          (ParametricSurface.paramSecondDeriv φ p 0 0))) :=
  cross3_mulVec_matrixPartialDeriv_eq hU hp hM hMorth hMdet hφ hmap 0 0 1

/-- Fifth cross-product Leibniz identity:
$(M \varphi_v) \times (\frac{\partial M}{\partial u} \varphi_v)
= \bar{\varphi}_v \times \bar{\varphi}_{uv} - M(\varphi_v \times \varphi_{uv})$. -/
theorem cross3_mulVec_paramTangent_one_partialDeriv_zero_one {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
        (toLp 2 (matrixPartialDeriv M 0 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p 1)
        (ParametricSurface.paramSecondDeriv barPhi p 0 1) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p 1)
          (ParametricSurface.paramSecondDeriv φ p 0 1))) :=
  cross3_mulVec_matrixPartialDeriv_eq hU hp hM hMorth hMdet hφ hmap 0 1 1

/-- Sixth cross-product Leibniz identity:
$(M \varphi_v) \times (\frac{\partial M}{\partial v} \varphi_v)
= \bar{\varphi}_v \times \bar{\varphi}_{vv} - M(\varphi_v \times \varphi_{vv})$. -/
theorem cross3_mulVec_paramTangent_one_partialDeriv_one_one {φ barPhi : ℝ² → ℝ³}
    {M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {U : Set ℝ²} {p : ℝ²}
    (hU : IsOpen U) (hp : p ∈ U) (hM : ContDiffOn ℝ 1 M U)
    (hMorth : (M p)ᵀ * M p = 1) (hMdet : (M p).det = 1)
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmap : ∀ q ∈ U, ∀ j : Fin 2,
      toLp 2 (M q *ᵥ ofLp (ParametricSurface.paramTangent φ q j)) =
        ParametricSurface.paramTangent barPhi q j) :
    InnerProductGeometry.cross3
        (toLp 2 (M p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1)))
        (toLp 2 (matrixPartialDeriv M 1 p *ᵥ ofLp (ParametricSurface.paramTangent φ p 1))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p 1)
        (ParametricSurface.paramSecondDeriv barPhi p 1 1) -
      toLp 2 (M p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p 1)
          (ParametricSurface.paramSecondDeriv φ p 1 1))) :=
  cross3_mulVec_matrixPartialDeriv_eq hU hp hM hMorth hMdet hφ hmap 1 1 1

/-- **Cross-product Leibniz identity for `isometryFrameMatrix`.** At a regular point $p \in U$
where the first fundamental forms of $\varphi$ and $\bar{\varphi}$ agree, for all
$a, b, c \in \mathrm{Fin}\,2$:
$(F_*(p)\partial_c\varphi(p)) \times (\frac{\partial F_*}{\partial u^a}(p)\partial_b\varphi(p))
= \partial_c\bar{\varphi}(p) \times \partial_a\partial_b\bar{\varphi}(p)
- F_*(p)(\partial_c\varphi(p) \times \partial_a\partial_b\varphi(p))$. -/
theorem isometryFrameMatrix_cross3_mulVec_matrixPartialDeriv_eq {φ barPhi : ℝ² → ℝ³}
    {U : Set ℝ²} {p : ℝ²} (hU : IsOpen U) (hp : p ∈ U)
    (hφ : ContDiffAt ℝ 2 φ p) (hbarPhi : ContDiffAt ℝ 2 barPhi p)
    (hnc : ∀ q ∈ U, ParametricSurface.normalCross φ q ≠ 0)
    (hI : ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p)
    (a b c : Fin 2) :
    InnerProductGeometry.cross3
        (toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p c)))
        (toLp 2 (matrixPartialDeriv (isometryFrameMatrix φ barPhi) a p *ᵥ
          ofLp (ParametricSurface.paramTangent φ p b))) =
      InnerProductGeometry.cross3
        (ParametricSurface.paramTangent barPhi p c)
        (ParametricSurface.paramSecondDeriv barPhi p a b) -
      toLp 2 (isometryFrameMatrix φ barPhi p *ᵥ ofLp
        (InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ p c)
          (ParametricSurface.paramSecondDeriv φ p a b))) :=
  cross3_mulVec_matrixPartialDeriv_eq_of_differentiableAt hU hp
    (differentiableAt_isometryFrameMatrix hφ hbarPhi (hnc p hp))
    (transpose_mul_isometryFrameMatrix (hnc p hp) hI)
    (det_isometryFrameMatrix (hnc p hp) hI)
    hφ (fun q hq j ↦ isometryFrameMatrix_mulVec_paramTangent (hnc q hq) j) a b c

end PartialDerivativesAndLeibniz

section Witness

/-- Non-vacuity witness: on the hyperbolic saddle and its $90^\circ$ rotation around the third
axis, `isometryFrameMatrix` is a nontrivial special orthogonal matrix with `F_* ≠ I`. -/
theorem exists_isometryFrameMatrix_ne_one :
    ∃ (φ barPhi : ℝ² → ℝ³) (p : ℝ²),
      ParametricSurface.normalCross φ p ≠ 0 ∧
        ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p ∧
        (isometryFrameMatrix φ barPhi p)ᵀ * isometryFrameMatrix φ barPhi p = 1 ∧
        (isometryFrameMatrix φ barPhi p).det = 1 ∧
        isometryFrameMatrix φ barPhi p ≠ 1 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]]
  let φ : ℝ² → ℝ³ := fun p ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]
  let barPhi : ℝ² → ℝ³ := fun p ↦ mulVecLpBL R (φ p)
  have hRorth : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  have hRdet : R.det = 1 := by
    simp [R, Matrix.det_fin_three]
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hφ_eq : φ = fun p ↦ P0 p • e0 + P1 p • e1 + (P0 p * P0 p - P1 p * P1 p) • e2 := by
    funext p; ext k; fin_cases k <;> simp [φ, P0, P1, e0, e1, e2, sq]
  have hdφ : HasFDerivAt φ (P0.smulRight e0 + P1.smulRight e1) 0 := by
    rw [hφ_eq]
    have h0 := (P0.hasFDerivAt (x := 0)).smul_const e0
    have h1 := (P1.hasFDerivAt (x := 0)).smul_const e1
    have hq0 : HasFDerivAt (fun p ↦ P0 p * P0 p) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa using (P0.hasFDerivAt (x := 0)).fun_mul (P0.hasFDerivAt (x := 0))
    have hq1 : HasFDerivAt (fun p ↦ P1 p * P1 p) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa using (P1.hasFDerivAt (x := 0)).fun_mul (P1.hasFDerivAt (x := 0))
    simpa using (h0.fun_add h1).fun_add ((hq0.fun_sub hq1).smul_const e2)
  have hdbar : HasFDerivAt barPhi
      ((mulVecLpBL R).comp (P0.smulRight e0 + P1.smulRight e1)) 0 :=
    (mulVecLpBL R).hasFDerivAt.comp 0 hdφ
  have ht_bar : ∀ j : Fin 2,
      ParametricSurface.paramTangent barPhi 0 j =
        toLp 2 (R *ᵥ ofLp (ParametricSurface.paramTangent φ 0 j)) := by
    intro j
    rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
      hdbar.fderiv, hdφ.fderiv]
    rfl
  have hnc : ParametricSurface.normalCross φ 0 ≠ 0 := by
    have h0 : ParametricSurface.paramTangent φ 0 0 = e0 := by
      rw [ParametricSurface.paramTangent_def, hdφ.fderiv]
      ext k; fin_cases k <;> simp [P0, P1, e0, e1]
    have h1 : ParametricSurface.paramTangent φ 0 1 = e1 := by
      rw [ParametricSurface.paramTangent_def, hdφ.fderiv]
      ext k; fin_cases k <;> simp [P0, P1, e0, e1]
    have hnc_eq : ParametricSurface.normalCross φ 0 = e2 := by
      rw [ParametricSurface.normalCross_def, h0, h1]
      ext k; fin_cases k <;> simp [e0, e1, e2, cross_apply]
    rw [hnc_eq]
    intro h
    have h2 := congrArg (fun x : ℝ³ ↦ x.ofLp 2) h
    simp [e2] at h2
  have hnc_bar :
      toLp 2 (R *ᵥ ofLp (ParametricSurface.normalCross φ 0)) =
        ParametricSurface.normalCross barPhi 0 := by
    rw [ParametricSurface.normalCross_def, ← InnerProductGeometry.cross3_def,
      mulVec_cross3_of_orth_det_one hRorth hRdet, ← ht_bar 0, ← ht_bar 1,
      InnerProductGeometry.cross3_def, ← ParametricSurface.normalCross_def]
  have hM : R = isometryFrameMatrix φ barPhi 0 :=
    eq_isometryFrameMatrix_of_mulVec hnc (ht_bar 0).symm (ht_bar 1).symm hnc_bar
  have hI : ParametricSurface.firstFundForm barPhi 0 = ParametricSurface.firstFundForm φ 0 := by
    ext i j
    rw [ParametricSurface.firstFundForm_apply, ParametricSurface.firstFundForm_apply,
      ht_bar i, ht_bar j, inner_mulVec_of_orth hRorth]
  refine ⟨φ, barPhi, 0, hnc, hI, ?_, ?_, ?_⟩
  · rw [← hM]; exact hRorth
  · rw [← hM]; exact hRdet
  · rw [← hM]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp [R] at h00

end Witness

end Papers.arxiv_1808_03270

end
