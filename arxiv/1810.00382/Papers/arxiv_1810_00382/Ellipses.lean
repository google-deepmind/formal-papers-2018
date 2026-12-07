module

public import PaperLib.NumberTheory.ModularForms.EpsteinZeta
public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.FunctionalEquation
public import Papers.arxiv_1810_00382.Basic
public import Papers.arxiv_1810_00382.EisensteinFormula
public import Papers.arxiv_1810_00382.EllipseHypergeometric
public import Papers.arxiv_1810_00382.GroupActionAndFE

import PaperLib.Analysis.Fourier.BernsteinHolder
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v2 (2018-09-30), https://arxiv.org/abs/1810.00382v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# The Case of Ellipses

This module formalizes the geometry, Proposition 34, Epstein functional equation (repaired Eq. (8)),
and Eisenstein series expansion from Section 5 ("The Case of Ellipses") of Michael Montoro's
*The Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v2`), using standard Lean
axioms only. The binomial cosine-power Fourier series, ${}_2F_1$ reduction, Euler transformation,
and repaired Theorem 35 identities are formalized in
`Papers.arxiv_1810_00382.EllipseHypergeometric`.

## Main declarations

- `Papers.arxiv_1810_00382.ellipseGL`, `Papers.arxiv_1810_00382.ellipseMatrix`,
  `Papers.arxiv_1810_00382.ellipseMatrix_posDef`, `Papers.arxiv_1810_00382.det_ellipseMatrix`,
  `Papers.arxiv_1810_00382.inv_ellipseMatrix`: ellipse shear matrix $g_e$, associated
  positive-definite quadratic form $(g_e^{-1})^\top g_e^{-1}$, determinant $(ab)^{-2}$, and dual.
- `Papers.arxiv_1810_00382.ellipseRadius`, `Papers.arxiv_1810_00382.ellipseRadius_eq_polar`,
  `Papers.arxiv_1810_00382.hlawkaZeta_ellipseRadius`,
  `Papers.arxiv_1810_00382.ellipseRadius_dual_eq`: polar radius $r_e = g_e \cdot 1$,
  Proposition 34 ($Z(r_e, s) = \mathcal{E}((g_e^{-1})^\top g_e^{-1}, s)$), and the dual ellipse.
- `Papers.arxiv_1810_00382.ellipseZetaCont`,
  `Papers.arxiv_1810_00382.ellipseZetaCont_functional_equation`: meromorphic continuation and
  repaired Eq. (8) functional equation.
- `Papers.arxiv_1810_00382.radialPower_ellipseRadius_zero`,
  `Papers.arxiv_1810_00382.ellipseRadius_eq_rotateRadius`,
  `Papers.arxiv_1810_00382.sharpRealAnalyticEisensteinCont_four_mul_add_pi_div_two`,
  `Papers.arxiv_1810_00382.hlawkaZeta_ellipseRadius_eq_eisenstein`: Eisenstein series expansion
  and quarter-turn invariance.
- `Papers.arxiv_1810_00382.epstein_fe_dim_erratum`,
  `Papers.arxiv_1810_00382.ellipse_eq8_erratum_det_factor`,
  `Papers.arxiv_1810_00382.ellipse_polar_erratum_prefactor`: Section 5 statement-discrepancy checks.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 5 (lines 763–829):
  - Ellipse shear matrix $g_e$ and boundary equation (lines 767–770): `ellipseGL`,
    `mem_frontier_starDomain_ellipseRadius_iff`.
  - Definition 33 and Proposition 34 (lines 771–785): `Matrix.epsteinZeta`, `ellipseMatrix`,
    `hlawkaZeta_ellipseRadius`.
  - Taylor functional equation and Eq. (8) (lines 787–793): `ellipseZetaCont`,
    `ellipseZetaCont_functional_equation`.
  - Polar formula for $g_e \cdot 1$ (lines 796–800): `ellipseRadius_eq_polar`.
  - Eisenstein expansion and quarter-turn dual rotation (lines 801–829):
    `radialPower_ellipseRadius_zero`, `hlawkaZeta_ellipseRadius_eq_eisenstein`,
    `sharpRealAnalyticEisensteinCont_four_mul_add_pi_div_two`.

See `README.md` (`## Formalization Notes`) for the Section 5 exponent, Eq. (8) determinant factor,
and polar prefactor notes (`epstein_fe_dim_erratum`, `ellipse_eq8_erratum_det_factor`,
`ellipse_polar_erratum_prefactor`).
-/

public section

open Complex Filter Matrix MeasureTheory Topology
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_1810_00382

local instance instFactTwoPiPosEllipses : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### 1. Ellipse Transformation $g_e$, Matrix $(g_e^{-1})^\top g_e^{-1}$, and Polar Formula -/

section EllipseGeometry

/-- Ellipse shear matrix
$g_e = \kappa_{-\varphi} \mathrm{diag}(a, b) \in \mathrm{GL}(2, \mathbb{R})$
for semi-axes $a, b > 0$ and counterclockwise rotation angle $\varphi$. -/
noncomputable def ellipseGL (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) : GL (Fin 2) ℝ :=
  rotGL (-φ) * diagGL a b ha hb

/-- Definitional unfolding of `ellipseGL`. -/
theorem ellipseGL_def (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseGL a b φ ha hb = rotGL (-φ) * diagGL a b ha hb := by
  rfl

/-- Inverse of `ellipseGL a b φ ha hb`. -/
@[simp]
theorem ellipseGL_inv (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ellipseGL a b φ ha hb)⁻¹ = diagGL a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb) * rotGL φ := by
  rw [ellipseGL_def, _root_.mul_inv_rev, diagGL_inv, rotGL_inv, neg_neg]

/-- Determinant of `ellipseGL a b φ ha hb` equals `a * b`. -/
@[simp]
theorem det_ellipseGL (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((ellipseGL a b φ ha hb : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = a * b := by
  have hdet : ((rotGL (-φ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (rotGL_mem_specialOrthogonalGroup (-φ)).2
  rw [ellipseGL_def, Units.val_mul, Matrix.det_mul, hdet, one_mul, coe_diagGL,
    Matrix.det_diagonal, Fin.prod_univ_two]
  rfl

/-- Transpose of the inverse `(g_e⁻¹)ᵀ` equals `ellipseGL a⁻¹ b⁻¹ φ`. -/
theorem ellipseGL_inv_transpose (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      (ellipseGL a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [ellipseGL_inv, ellipseGL_def, Units.val_mul, Units.val_mul, Matrix.transpose_mul,
    coe_diagGL, Matrix.diagonal_transpose, ← coe_diagGL a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb)]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_rotGL]

/-- Positive-definite symmetric matrix $(g_e^{-1})^\top g_e^{-1}$ defining the ellipse norm. -/
noncomputable def ellipseMatrix (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
    (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `ellipseMatrix`. -/
theorem ellipseMatrix_def (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseMatrix a b φ ha hb =
      (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Conjugation form `ellipseMatrix a b φ ha hb = κ_{-φ} diag(a⁻², b⁻²) κ_{-φ}ᵀ`. -/
theorem ellipseMatrix_eq_conj (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseMatrix a b φ ha hb =
      (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![a⁻¹ ^ 2, b⁻¹ ^ 2] *
        (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  have hrotT :
      (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_rotGL]
  have hrot :
      (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ) = (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [← hrotT, Matrix.transpose_transpose]
  rw [ellipseMatrix_def, ellipseGL_inv, Units.val_mul, Matrix.transpose_mul, coe_diagGL,
    Matrix.diagonal_transpose, hrotT]
  calc (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![a⁻¹, b⁻¹] *
        (Matrix.diagonal ![a⁻¹, b⁻¹] * (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ))
      = (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ) *
          (Matrix.diagonal ![a⁻¹, b⁻¹] * Matrix.diagonal ![a⁻¹, b⁻¹]) *
          (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
          rw [hrot]; simp only [Matrix.mul_assoc]
    _ = _ := by
          congr 2
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]

/-- Quadratic form evaluation:
`x ⬝ᵥ (ellipseMatrix a b φ ha hb *ᵥ x) = ‖gl2Action g_e⁻¹ v‖^2`. -/
theorem dotProduct_ellipseMatrix_mulVec (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    dotProduct v.ofLp (ellipseMatrix a b φ ha hb *ᵥ v.ofLp) =
      ‖gl2Action (ellipseGL a b φ ha hb)⁻¹ v‖ ^ 2 := by
  have hnorm : ‖gl2Action (ellipseGL a b φ ha hb)⁻¹ v‖ ^ 2 =
      dotProduct ((ellipseGL a b φ ha hb)⁻¹.1 *ᵥ v.ofLp)
        ((ellipseGL a b φ ha hb)⁻¹.1 *ᵥ v.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
    simp [gl2Action_apply, sq]
  rw [hnorm, ellipseMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- `ellipseMatrix a b φ ha hb` is symmetric and positive definite. -/
theorem ellipseMatrix_posDef (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ellipseMatrix a b φ ha hb).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ellipseMatrix_def,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hact : gl2Action (ellipseGL a b φ ha hb)⁻¹ v ≠ 0 := gl2Action_ne_zero _ hv
    have hpos : 0 < ‖gl2Action (ellipseGL a b φ ha hb)⁻¹ v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hact)
    rw [← dotProduct_ellipseMatrix_mulVec a b φ ha hb v] at hpos
    simpa [v] using hpos

/-- Determinant of `ellipseMatrix a b φ ha hb` equals `(a * b) ^ (-2 : ℤ)`. -/
theorem det_ellipseMatrix (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ellipseMatrix a b φ ha hb).det = (a * b) ^ (-2 : ℤ) := by
  have hdet : ((rotGL φ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
    (rotGL_mem_specialOrthogonalGroup φ).2
  have hinv_det :
      (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det =
        (a * b)⁻¹ := by
    rw [ellipseGL_inv, Units.val_mul, Matrix.det_mul, coe_diagGL, Matrix.det_diagonal,
      Fin.prod_univ_two, hdet, mul_one]
    change a⁻¹ * b⁻¹ = (a * b)⁻¹
    rw [mul_inv]
  rw [ellipseMatrix_def, Matrix.det_mul, Matrix.det_transpose, hinv_det, ← sq,
    _root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]

/-- Square root of `det (ellipseMatrix a b φ ha hb)` equals `(a * b)⁻¹`. -/
theorem sqrt_det_ellipseMatrix (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (ellipseMatrix a b φ ha hb).det = (a * b)⁻¹ := by
  rw [det_ellipseMatrix, _root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    ← inv_pow, Real.sqrt_sq (inv_nonneg.mpr (mul_pos ha hb).le)]

/-- The inverse of `ellipseMatrix a b φ ha hb` is `ellipseMatrix a⁻¹ b⁻¹ φ`. -/
theorem inv_ellipseMatrix (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (ellipseMatrix a b φ ha hb)⁻¹ =
      ellipseMatrix a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) := by
  refine Matrix.inv_eq_right_inv ?_
  have hO := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp
    (rotGL_mem_specialOrthogonalGroup (-φ)).1
  have hO' := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp
    (rotGL_mem_specialOrthogonalGroup (-φ)).1
  set R : Matrix (Fin 2) (Fin 2) ℝ := (rotGL (-φ) : Matrix (Fin 2) (Fin 2) ℝ)
  have hdiag : Matrix.diagonal ![a⁻¹ ^ 2, b⁻¹ ^ 2] *
      Matrix.diagonal ![(a⁻¹)⁻¹ ^ 2, (b⁻¹)⁻¹ ^ 2] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha.ne', hb.ne']
  rw [ellipseMatrix_eq_conj, ellipseMatrix_eq_conj]
  calc (R * Matrix.diagonal ![a⁻¹ ^ 2, b⁻¹ ^ 2] * Rᵀ) *
        (R * Matrix.diagonal ![(a⁻¹)⁻¹ ^ 2, (b⁻¹)⁻¹ ^ 2] * Rᵀ)
      = R * Matrix.diagonal ![a⁻¹ ^ 2, b⁻¹ ^ 2] * (Rᵀ * R) *
          Matrix.diagonal ![(a⁻¹)⁻¹ ^ 2, (b⁻¹)⁻¹ ^ 2] * Rᵀ := by
          simp only [Matrix.mul_assoc]
    _ = R * (Matrix.diagonal ![a⁻¹ ^ 2, b⁻¹ ^ 2] *
          Matrix.diagonal ![(a⁻¹)⁻¹ ^ 2, (b⁻¹)⁻¹ ^ 2]) * Rᵀ := by
          rw [hO', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = R * Rᵀ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := hO

/-- Radial profile $r_e = g_e \cdot 1 \in C(\mathbb{R}/2\pi\mathbb{Z}, (0, \infty))$ of the
ellipse determined by $g_e = \kappa_{-\varphi} \mathrm{diag}(a, b)$. -/
noncomputable def ellipseRadius (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  gl2ActRadius (ellipseGL a b φ ha hb) unitCircleRadius

/-- Definitional unfolding of `ellipseRadius`. -/
theorem ellipseRadius_def (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseRadius a b φ ha hb = gl2ActRadius (ellipseGL a b φ ha hb) unitCircleRadius := by
  rfl

/-- Pointwise evaluation formula for `ellipseRadius`. -/
@[simp]
theorem ellipseRadius_apply (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) (θ : Real.Angle) :
    (ellipseRadius a b φ ha hb θ : ℝ) =
      (gl2ActRadius (ellipseGL a b φ ha hb) unitCircleRadius θ : ℝ) := by
  rfl

private theorem ellipseGL_cartan_split (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseGL a b φ ha hb =
      scalarGL b hb * (rotGL (-φ) * diagGL (a / b) 1 (div_pos ha hb) zero_lt_one) := by
  apply Units.ext
  rw [ellipseGL_def, Units.val_mul, Units.val_mul, Units.val_mul, coe_scalarGL, coe_diagGL,
    coe_diagGL, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 2
  ext i
  fin_cases i <;> simp [mul_div_cancel₀ _ hb.ne']

private theorem ellipse_quad_form_pos (c : ℝ) (hc : 0 < c) (ψ : Real.Angle) :
    0 < c ^ 2 + (1 - c ^ 2) * Real.Angle.cos ψ ^ 2 := by
  have hpyth := Real.Angle.cos_sq_add_sin_sq ψ
  have heq : c ^ 2 + (1 - c ^ 2) * Real.Angle.cos ψ ^ 2 =
      c ^ 2 * Real.Angle.sin ψ ^ 2 + Real.Angle.cos ψ ^ 2 := by
    linear_combination -(c ^ 2) * hpyth
  rw [heq]
  by_cases hcos : Real.Angle.cos ψ = 0
  · rw [hcos] at hpyth
    have hsin : Real.Angle.sin ψ ^ 2 = 1 := by linarith
    rw [hcos, hsin]
    simpa using sq_pos_of_pos hc
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg c) (sq_nonneg _))
      (sq_pos_of_ne_zero hcos)

/-- **Polar formula for `ellipseRadius` (repaired line 800)**:
$r_e(\theta) = a \bigl((a/b)^2 + (1 - (a/b)^2) \cos^2(\theta - \varphi)\bigr)^{-1/2}$. -/
theorem ellipseRadius_eq_polar (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) (θ : Real.Angle) :
    (ellipseRadius a b φ ha hb θ : ℝ) =
      a * ((a / b) ^ 2 + (1 - (a / b) ^ 2) * Real.Angle.cos (θ - (φ : Real.Angle)) ^ 2) ^
        (-(1 / 2 : ℝ)) := by
  have hab : 0 < a / b := div_pos ha hb
  have hden_pos := ellipse_quad_form_pos (a / b) hab (θ - (φ : Real.Angle))
  rw [ellipseRadius_apply, ellipseGL_cartan_split a b φ ha hb, gl2ActRadius_mul,
    gl2ActRadius_scalarGL, gl2ActRadius_mul, gl2ActRadius_rotGL, Real.Angle.coe_neg,
    ← sub_eq_add_neg, gl2ActRadius_diagGL_one_unitCircle hab]
  rw [Real.sqrt_div (sq_nonneg (a / b)), Real.sqrt_sq hab.le, ← mul_div_assoc,
    mul_div_cancel₀ _ hb.ne', div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hden_pos.le,
    one_div]

/-- Symmetric quadratic polar formula:
$r_e(\theta) = \bigl((\cos(\theta - \varphi)/a)^2 + (\sin(\theta - \varphi)/b)^2\bigr)^{-1/2}$. -/
theorem ellipseRadius_eq_rpow (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) (θ : Real.Angle) :
    (ellipseRadius a b φ ha hb θ : ℝ) =
      ((Real.Angle.cos (θ - (φ : Real.Angle)) / a) ^ 2 +
        (Real.Angle.sin (θ - (φ : Real.Angle)) / b) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  set ψ : Real.Angle := θ - (φ : Real.Angle)
  have hden : (Real.Angle.cos ψ / a) ^ 2 + (Real.Angle.sin ψ / b) ^ 2 =
      a⁻¹ ^ 2 * ((a / b) ^ 2 + (1 - (a / b) ^ 2) * Real.Angle.cos ψ ^ 2) := by
    have hpyth := Real.Angle.cos_sq_add_sin_sq ψ
    have h1 : (Real.Angle.cos ψ / a) ^ 2 + (Real.Angle.sin ψ / b) ^ 2 =
        a⁻¹ ^ 2 * (Real.Angle.cos ψ ^ 2 + (a / b) ^ 2 * Real.Angle.sin ψ ^ 2) := by
      field_simp [ha.ne', hb.ne']
    rw [h1]
    congr 1
    linear_combination (a / b) ^ 2 * hpyth
  have hinner_pos := ellipse_quad_form_pos (a / b) (div_pos ha hb) ψ
  rw [ellipseRadius_eq_polar, hden, Real.mul_rpow (sq_nonneg a⁻¹) hinner_pos.le,
    ← Real.rpow_natCast a⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr ha.le)]
  have hpow : (a⁻¹ : ℝ) ^ ((2 : ℕ) * -(1 / 2 : ℝ)) = a := by
    rw [show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  rw [hpow]

/-- **Erratum counterexample (Section 5, line 800)**: for $a = 3, b = 2, \varphi = 0, \theta = 0$,
$(g_e \cdot 1)(0) = 3 \neq 3 \cdot 2$. -/
theorem ellipse_polar_erratum_prefactor :
    (ellipseRadius 3 2 0 (by norm_num) (by norm_num) 0 : ℝ) = 3 ∧
      (ellipseRadius 3 2 0 (by norm_num) (by norm_num) 0 : ℝ) ≠ 3 * 2 := by
  have hval : (ellipseRadius 3 2 0 (by norm_num) (by norm_num) 0 : ℝ) = 3 := by
    rw [ellipseRadius_eq_polar]
    simp [Real.Angle.coe_zero, Real.Angle.cos_zero]
  exact ⟨hval, by rw [hval]; norm_num⟩

private theorem norm_gl2Action_inv_eq_norm_div (g : GL (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖gl2Action g⁻¹ v‖ =
      if v = 0 then 0 else ‖v‖ / (gl2ActRadius g unitCircleRadius (polarAngle2 v) : ℝ) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim)]
    set r_g := gl2ActRadius g unitCircleRadius
    set ψ := polarAngle2 v
    set φ := gl2AngleMap g⁻¹ unitCircleRadius ψ
    have hact := gl2Action_polarMap_eq g unitCircleRadius φ
    rw [gl2AngleMap_comp_inv_apply] at hact
    have hu : polarMap (unitCircleRadius φ) φ = polarMap ⟨1, zero_lt_one⟩ φ := by
      ext i; fin_cases i <;> simp [unitCircleRadius_apply]
    have hact' : polarMap ⟨1, zero_lt_one⟩ φ =
        (r_g ψ : ℝ) • gl2Action g⁻¹ (polarMap ⟨1, zero_lt_one⟩ ψ) := by
      have h1 : polarMap (r_g ψ) ψ = (r_g ψ : ℝ) • polarMap ⟨1, zero_lt_one⟩ ψ := by
        rw [smul_polarMap (r_g ψ).2]
        congr 1
        ext
        simp
      have h2 := congrArg (gl2Action g⁻¹) hact
      rw [gl2Action_inv_self, hu, h1, gl2Action_smul] at h2
      exact h2
    have hnorm1 := congrArg norm hact'
    rw [norm_polarMap, norm_smul, Real.norm_of_nonneg (r_g ψ).2.le] at hnorm1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hv_eq : v = ‖v‖ • polarMap ⟨1, zero_lt_one⟩ ψ := by
      conv_lhs => rw [← polarMap_polarAngle2 hv]
      rw [smul_polarMap hv_pos]
      congr 1
      ext
      simp
    have hnormv : ‖gl2Action g⁻¹ v‖ =
        ‖v‖ * ‖gl2Action g⁻¹ (polarMap ⟨1, zero_lt_one⟩ ψ)‖ := by
      conv_lhs => rw [hv_eq, gl2Action_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
    rw [hnormv, eq_div_iff (r_g ψ).2.ne']
    calc ‖v‖ * ‖gl2Action g⁻¹ (polarMap ⟨1, zero_lt_one⟩ ψ)‖ * (r_g ψ : ℝ)
        = ‖v‖ * ((r_g ψ : ℝ) * ‖gl2Action g⁻¹ (polarMap ⟨1, zero_lt_one⟩ ψ)‖) := by ring
      _ = ‖v‖ * 1 := by rw [← hnorm1]
      _ = ‖v‖ := mul_one _

/-- **Ellipse boundary equation (line 770)**:
$\|g_e^{-1} x\| = 1 \iff x \in \partial (g_e \cdot D_1)$. -/
theorem mem_frontier_starDomain_ellipseRadius_iff (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖gl2Action (ellipseGL a b φ ha hb)⁻¹ v‖ = 1 ↔
      v ∈ frontier (starDomain (ellipseRadius a b φ ha hb)) := by
  have hfr : v ∈ frontier (starDomain (ellipseRadius a b φ ha hb)) ↔
      ‖v‖ = (ellipseRadius a b φ ha hb (polarAngle2 v) : ℝ) := by
    simpa only [one_smul, one_mul] using
      mem_frontier_smul_starDomain_iff (ellipseRadius a b φ ha hb) zero_lt_one (v := v)
  rw [hfr, norm_gl2Action_inv_eq_norm_div]
  by_cases hv : v = 0
  · subst hv
    have hne : (0 : ℝ) ≠
        (gl2ActRadius (ellipseGL a b φ ha hb) unitCircleRadius (polarAngle2 0) : ℝ) :=
      (gl2ActRadius (ellipseGL a b φ ha hb) unitCircleRadius (polarAngle2 0)).2.ne
    simpa [gl2Action_zero, norm_zero, zero_ne_one, false_iff, ellipseRadius_apply] using hne
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hv h).elim), ellipseRadius_apply,
      div_eq_one_iff_eq (gl2ActRadius _ unitCircleRadius _).2.ne']

/-- **Dual ellipse identification (lines 793 and 823–829)**: the dual ellipse
$g_e^* = (g_e^{-1})^\top$ equals `ellipseGL a⁻¹ b⁻¹ φ`, yields the same radial profile as
$\kappa_{-\varphi + \pi/2} \mathrm{diag}(1/b, 1/a)$, and has polar radius
$b^{-1}\bigl((a/b)^2 + (1 - (a/b)^2)\cos^2(\theta - (\varphi - \pi/2))\bigr)^{-1/2}$. -/
theorem ellipseRadius_dual_eq (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (((ellipseGL a b φ ha hb)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
        (ellipseGL a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ellipseRadius a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) =
        gl2ActRadius (rotGL (-φ + Real.pi / 2) * diagGL b⁻¹ a⁻¹ (inv_pos.mpr hb)
          (inv_pos.mpr ha)) unitCircleRadius ∧
      ∀ θ : Real.Angle,
        (ellipseRadius a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) θ : ℝ) =
          b⁻¹ * ((a / b) ^ 2 + (1 - (a / b) ^ 2) *
            Real.Angle.cos (θ - ((φ - Real.pi / 2 : ℝ) : Real.Angle)) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  refine ⟨ellipseGL_inv_transpose a b φ ha hb, ?_, ?_⟩
  · have hmat : ellipseGL a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) =
        (rotGL (-φ + Real.pi / 2) * diagGL b⁻¹ a⁻¹ (inv_pos.mpr hb) (inv_pos.mpr ha)) *
          rotGL (-(Real.pi / 2)) := by
      apply Units.ext
      rw [ellipseGL_def]
      ext i j
      simp only [Units.val_mul, coe_rotGL, coe_diagGL, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_neg, Real.sin_neg]
      fin_cases i <;> fin_cases j <;> simp
    rw [ellipseRadius_def, hmat, gl2ActRadius_mul, gl2ActRadius_rotGL_unitCircle]
  · intro θ
    rw [ellipseRadius_eq_rpow]
    have hang : θ - ((φ - Real.pi / 2 : ℝ) : Real.Angle) =
        (θ - (φ : Real.Angle)) + ((Real.pi / 2 : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub]
      abel
    set ψ : Real.Angle := θ - (φ : Real.Angle)
    have hcos_shift : Real.Angle.cos (ψ + ((Real.pi / 2 : ℝ) : Real.Angle)) =
        -Real.Angle.sin ψ := by
      rw [← Real.Angle.coe_toReal ψ, ← Real.Angle.coe_add, Real.Angle.cos_coe,
        Real.Angle.sin_coe, Real.cos_add_pi_div_two]
    have hinner : ((Real.Angle.cos ψ / a⁻¹) ^ 2 + (Real.Angle.sin ψ / b⁻¹) ^ 2) =
        b ^ 2 * ((a / b) ^ 2 + (1 - (a / b) ^ 2) * Real.Angle.cos (ψ +
          ((Real.pi / 2 : ℝ) : Real.Angle)) ^ 2) := by
      rw [hcos_shift, neg_sq]
      have hpyth := Real.Angle.cos_sq_add_sin_sq ψ
      have hdiv : (Real.Angle.cos ψ / a⁻¹) ^ 2 + (Real.Angle.sin ψ / b⁻¹) ^ 2 =
          b ^ 2 * ((a / b) ^ 2 * Real.Angle.cos ψ ^ 2 + Real.Angle.sin ψ ^ 2) := by
        field_simp [ha.ne', hb.ne']
      rw [hdiv]
      congr 1
      linear_combination (a / b) ^ 2 * hpyth
    have hpos := ellipse_quad_form_pos (a / b) (div_pos ha hb)
      (ψ + ((Real.pi / 2 : ℝ) : Real.Angle))
    rw [hang, hinner, Real.mul_rpow (sq_nonneg b) hpos.le, ← Real.rpow_natCast b 2,
      ← Real.rpow_mul hb.le]
    have hpow : (b : ℝ) ^ ((2 : ℕ) * -(1 / 2 : ℝ)) = b⁻¹ := by
      rw [show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow]

end EllipseGeometry

/-! ### 2. Proposition 34, Continuation, and Taylor Functional Equation (Eq. (8)) -/

section Proposition34AndEq8

private def prodNeZeroEquivFinTwoNeZero :
    {p : ℤ × ℤ // p ≠ 0} ≃ {x : Fin 2 → ℤ // x ≠ 0} where
  toFun p := ⟨![p.1.1, p.1.2], fun h ↦ p.2 <| Prod.ext (congrFun h 0) (congrFun h 1)⟩
  invFun x := ⟨(x.1 0, x.1 1), fun h ↦ x.2 <| by
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h⟩
  left_inv _ := Subtype.ext rfl
  right_inv x := Subtype.ext <| by ext i; fin_cases i <;> rfl

/-- Squared ray parameter of `ellipseRadius` equals the quadratic form of `ellipseMatrix`. -/
theorem rayParam_ellipseRadius_sq (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) {p : ℤ × ℤ}
    (hp : p ≠ 0) :
    rayParam (ellipseRadius a b φ ha hb) p ^ 2 =
      dotProduct (fun i : Fin 2 ↦ ((![p.1, p.2] i : ℤ) : ℝ))
        (ellipseMatrix a b φ ha hb *ᵥ fun i : Fin 2 ↦ ((![p.1, p.2] i : ℤ) : ℝ)) := by
  have hpv : latticeVec p ≠ 0 := fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h)
  have hvec : (latticeVec p).ofLp = fun i : Fin 2 ↦ ((![p.1, p.2] i : ℤ) : ℝ) := by
    ext i; fin_cases i <;> simp [latticeVec_apply_zero, latticeVec_apply_one]
  have hnorm := norm_gl2Action_inv_eq_norm_div (ellipseGL a b φ ha hb) (latticeVec p)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpv] at hnorm
  rw [rayParam_eq_norm_div _ hp, ellipseRadius_apply, ← hnorm,
    ← dotProduct_ellipseMatrix_mulVec a b φ ha hb (latticeVec p), hvec]

/-- **Proposition 34**: for all $s \in \mathbb{C}$, the Hlawka zeta function of an ellipse equals
the Epstein zeta function of $(g_e^{-1})^\top g_e^{-1}$:
$Z(r_e, s) = \mathcal{E}((g_e^{-1})^\top g_e^{-1}, s)$. -/
theorem hlawkaZeta_ellipseRadius (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    hlawkaZeta (ellipseRadius a b φ ha hb) s =
      Matrix.epsteinZeta (ellipseMatrix a b φ ha hb) s := by
  rw [hlawkaZeta_eq_subtype, Matrix.epsteinZeta_apply, ← prodNeZeroEquivFinTwoNeZero.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp only [prodNeZeroEquivFinTwoNeZero, Equiv.coe_fn_mk]
  have hray_pos : 0 < rayParam (ellipseRadius a b φ ha hb) p.1 := rayParam_pos _ p.2
  rw [← rayParam_ellipseRadius_sq a b φ ha hb p.2]
  have hsq_pos : 0 < rayParam (ellipseRadius a b φ ha hb) p.1 ^ 2 := sq_pos_of_pos hray_pos
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hray_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsq_pos.ne'),
    ← Complex.ofReal_log hray_pos.le, ← Complex.ofReal_log hsq_pos.le, Real.log_pow]
  congr 1
  push_cast
  ring

/-- Meromorphic continuation of the Hlawka zeta function of an ellipse via
`Matrix.epsteinZetaCont`. -/
noncomputable def ellipseZetaCont (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) (s : ℂ) : ℂ :=
  Matrix.epsteinZetaCont (ellipseMatrix a b φ ha hb) s

/-- Definitional unfolding of `ellipseZetaCont`. -/
theorem ellipseZetaCont_def (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseZetaCont a b φ ha hb =
      fun s : ℂ ↦ Matrix.epsteinZetaCont (ellipseMatrix a b φ ha hb) s := by
  rfl

/-- Pointwise evaluation formula for `ellipseZetaCont`. -/
@[simp]
theorem ellipseZetaCont_apply (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    ellipseZetaCont a b φ ha hb s = Matrix.epsteinZetaCont (ellipseMatrix a b φ ha hb) s := by
  rfl

/-- On $\mathrm{Re}(s) > 1$, `ellipseZetaCont` agrees with `hlawkaZeta (ellipseRadius ...) s`. -/
theorem ellipseZetaCont_eq_hlawkaZeta (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) {s : ℂ}
    (hs : 1 < s.re) :
    ellipseZetaCont a b φ ha hb s = hlawkaZeta (ellipseRadius a b φ ha hb) s := by
  rw [ellipseZetaCont_apply,
    Matrix.epsteinZetaCont_eq_epsteinZeta (ellipseMatrix_posDef a b φ ha hb) (by simpa using hs),
    hlawkaZeta_ellipseRadius]

/-- Holomorphy of `ellipseZetaCont a b φ ha hb` on $\mathbb{C} \setminus \{1\}$. -/
theorem differentiableAt_ellipseZetaCont (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) {s : ℂ}
    (hs : s ≠ 1) : DifferentiableAt ℂ (ellipseZetaCont a b φ ha hb) s :=
  Matrix.differentiableAt_epsteinZetaCont (ellipseMatrix_posDef a b φ ha hb) (by simpa using hs)

/-- **Repaired Eq. (8) (lines 791–793)**: functional equation for the continued ellipse zeta
function relating $r_e$ to the dual ellipse $r_e^*$ with determinant factor $ab$:
$\pi^{-s}\Gamma(s) Z_{r_e}(s) = \pi^{-(1-s)}\Gamma(1-s) (ab) Z_{r_e^*}(1-s)$. -/
theorem ellipseZetaCont_functional_equation (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) {s : ℂ}
    (hs₁ : ∀ m : ℕ, s ≠ -(m : ℂ)) (hs₂ : ∀ m : ℕ, 1 - s ≠ -(m : ℂ)) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ellipseZetaCont a b φ ha hb s =
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) * ((a * b : ℝ) : ℂ) *
        ellipseZetaCont a⁻¹ b⁻¹ φ (inv_pos.mpr ha) (inv_pos.mpr hb) (1 - s) := by
  have hfe := Matrix.mul_Gamma_mul_epsteinZetaCont_functional_equation
    (ellipseMatrix_posDef a b φ ha hb) hs₂ (by simpa using hs₁)
  have h2 : ((2 : ℕ) : ℂ) / 2 = (1 : ℂ) := by norm_num
  have hdet_sqrt : (Real.sqrt (ellipseMatrix a b φ ha hb).det : ℂ)⁻¹ = ((a * b : ℝ) : ℂ) := by
    rw [sqrt_det_ellipseMatrix, ← Complex.ofReal_inv, inv_inv]
  rw [h2, show (1 : ℂ) - (1 - s) = s by ring, inv_ellipseMatrix, hdet_sqrt] at hfe
  rw [ellipseZetaCont_apply, ellipseZetaCont_apply, hfe]
  ring

/-- **Erratum counterexample (Section 5, line 788)**: in dimension $n = 4$ with $u = I_4$ and
pole-free $s = 5/2$ (away from poles of $\Gamma$ and $\mathcal{E}(I_4, \cdot)$ on both sides),
the true LHS $\pi^{-5/2}\Gamma(5/2)\mathcal{E}(I_4, 5/2)$ has strictly positive real part,
whereas replacing $\pi^{-(n/2-s)}\Gamma(n/2-s) = \pi^{1/2}\Gamma(-1/2)$ by
$\pi^{-(1-s)}\Gamma(1-s) = \pi^{3/2}\Gamma(-3/2)$ scales the RHS by $-(2/3)\pi$, giving a
strictly negative real part. -/
theorem epstein_fe_dim_erratum :
    let u : Matrix (Fin 4) (Fin 4) ℝ := 1
    let lhs : ℂ :=
      (Real.pi : ℂ) ^ (-(5 / 2 : ℂ)) * Complex.Gamma (5 / 2) * Matrix.epsteinZetaCont u (5 / 2)
    let printedRHSFactor : ℂ :=
      (Real.pi : ℂ) ^ (-(1 - (5 / 2 : ℂ))) * Complex.Gamma (1 - (5 / 2 : ℂ)) *
        (Real.sqrt u.det : ℂ)⁻¹ * Matrix.epsteinZetaCont u⁻¹ (4 / 2 - 5 / 2)
    0 < lhs.re ∧ printedRHSFactor.re < 0 ∧
      printedRHSFactor = -(2 / 3 : ℂ) * (Real.pi : ℂ) * lhs ∧ lhs ≠ printedRHSFactor := by
  intro u lhs printedRHSFactor
  have hu : u.PosDef := Matrix.PosDef.one
  have hcont : Matrix.epsteinZetaCont u (5 / 2) = Matrix.epsteinZeta u (5 / 2) :=
    Matrix.epsteinZetaCont_eq_epsteinZeta hu (by norm_num)
  have hs : Summable fun x : Fin 4 → ℤ ↦
      if x = 0 then (0 : ℂ)
      else ((dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^
        (-(5 / 2 : ℂ)) :=
    Matrix.summable_epsteinZeta hu (by norm_num)
  have hzeta_pos : 0 < (Matrix.epsteinZeta u (5 / 2)).re := by
    rw [Matrix.epsteinZeta_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
    have hnonneg : ∀ x : Fin 4 → ℤ, 0 ≤ Complex.reCLM
        (if x = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^
          (-(5 / 2 : ℂ))) := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · have hne : (fun i : Fin 4 ↦ (x i : ℝ)) ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by
          have h1 := congrFun h0 i
          simp only [Pi.zero_apply, Int.cast_eq_zero] at h1
          exact h1
        have hq : 0 < dotProduct (fun i ↦ (x i : ℝ)) (u *ᵥ fun i ↦ (x i : ℝ)) := by
          simpa using hu.dotProduct_mulVec_pos hne
        rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
          show (-(5 / 2 : ℂ)) = (((-(5 / 2 : ℝ)) : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow hq.le, Complex.reCLM_apply, Complex.ofReal_re]
        exact Real.rpow_nonneg hq.le _
    have hx1 : (![1, 0, 0, 0] : Fin 4 → ℤ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hterm1 : Complex.reCLM (if (![1, 0, 0, 0] : Fin 4 → ℤ) = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ ((![1, 0, 0, 0] : Fin 4 → ℤ) i : ℝ))
          (u *ᵥ fun i ↦ ((![1, 0, 0, 0] : Fin 4 → ℤ) i : ℝ)) : ℝ) : ℂ) ^ (-(5 / 2 : ℂ))) =
        1 := by
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx1 h).elim)]
      simp [u, dotProduct, Fin.sum_univ_four]
    have hle :=
      (Complex.reCLM.summable hs).le_tsum (![1, 0, 0, 0] : Fin 4 → ℤ) fun x _ ↦ hnonneg x
    linarith [hterm1]
  have hpi_pos : 0 < Real.pi ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos Real.pi_pos _
  have hG52 : Complex.Gamma (5 / 2 : ℂ) = (((3 / 4 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num),
      show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    push_cast
    ring
  have hpre_pos : 0 < Real.pi ^ (-(5 / 2 : ℝ)) * ((3 / 4 : ℝ) * Real.sqrt Real.pi) :=
    mul_pos hpi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  have hlhs_pos : 0 < lhs.re := by
    have hpi52 : (Real.pi : ℂ) ^ (-(5 / 2 : ℂ)) = ((Real.pi ^ (-(5 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (-(5 / 2 : ℂ)) = (((-(5 / 2 : ℝ)) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow Real.pi_pos.le]
    have hlhs_eq : lhs =
        ((Real.pi ^ (-(5 / 2 : ℝ)) * ((3 / 4 : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) *
          Matrix.epsteinZeta u (5 / 2) := by
      dsimp only [lhs]
      rw [hcont, hpi52, hG52]
      push_cast
      ring
    rw [hlhs_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hpre_pos hzeta_pos
  have hs₁ : ∀ m : ℕ, -(1 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    norm_num at hre
    have h2 : 2 * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * m = 1)
    omega
  have hs₂ : ∀ m : ℕ, ((4 : ℕ) : ℂ) / 2 - -(1 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    norm_num at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfe := Matrix.mul_Gamma_mul_epsteinZetaCont_functional_equation hu hs₁ hs₂
  rw [show ((4 : ℕ) : ℂ) / 2 - -(1 / 2 : ℂ) = 5 / 2 by norm_num,
    show -(5 / 2 : ℂ) = -(5 / 2 : ℂ) from rfl] at hfe
  have hGamma_rel :
      Complex.Gamma (-(1 / 2 : ℂ)) = -(3 / 2 : ℂ) * Complex.Gamma (-(3 / 2 : ℂ)) := by
    conv_lhs =>
      rw [show -(1 / 2 : ℂ) = -(3 / 2 : ℂ) + 1 by norm_num,
        Complex.Gamma_add_one _ (by norm_num)]
  have hpi_rel : (Real.pi : ℂ) ^ (3 / 2 : ℂ) = (Real.pi : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.cpow_one]
  have hmul_rel : printedRHSFactor = -(2 / 3 : ℂ) * (Real.pi : ℂ) * lhs := by
    have hlhs_fe : lhs = (Real.sqrt u.det : ℂ)⁻¹ *
        ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-(1 / 2 : ℂ)) *
          Matrix.epsteinZetaCont u⁻¹ (-(1 / 2 : ℂ))) := by
      dsimp only [lhs]
      simpa [show -(-(1 / 2 : ℂ)) = (1 / 2 : ℂ) by norm_num] using hfe
    have hrhs_rew : printedRHSFactor =
        ((Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma (-(3 / 2 : ℂ))) *
          ((Real.sqrt u.det : ℂ)⁻¹ * Matrix.epsteinZetaCont u⁻¹ (-(1 / 2 : ℂ))) := by
      dsimp only [printedRHSFactor]
      rw [show -(1 - (5 / 2 : ℂ)) = 3 / 2 by norm_num,
        show 1 - (5 / 2 : ℂ) = -(3 / 2 : ℂ) by norm_num,
        show (4 / 2 : ℂ) - 5 / 2 = -(1 / 2 : ℂ) by norm_num]
      ring
    have hlhs_rew : lhs =
        ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-(1 / 2 : ℂ))) *
          ((Real.sqrt u.det : ℂ)⁻¹ * Matrix.epsteinZetaCont u⁻¹ (-(1 / 2 : ℂ))) := by
      rw [hlhs_fe]
      ring
    have hpref : (Real.pi : ℂ) ^ (3 / 2 : ℂ) * Complex.Gamma (-(3 / 2 : ℂ)) =
        (-(2 / 3 : ℂ) * (Real.pi : ℂ)) *
          ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.Gamma (-(1 / 2 : ℂ))) := by
      rw [hpi_rel, hGamma_rel]
      ring
    rw [hrhs_rew, hpref, mul_assoc, ← hlhs_rew]
  have hrhs_re : printedRHSFactor.re < 0 := by
    have hcoeff : -(2 / 3 : ℂ) * (Real.pi : ℂ) = (((-(2 / 3 : ℝ) * Real.pi : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hmul_rel, hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hneg : -(2 / 3 : ℝ) * Real.pi < 0 := by linarith [Real.pi_pos]
    exact mul_neg_of_neg_of_pos hneg hlhs_pos
  exact ⟨hlhs_pos, hrhs_re, hmul_rel, fun h ↦ by linarith [congrArg Complex.re h]⟩

/-- **Erratum counterexample (Section 5, Eq. (8), line 791)**: at $a = 2, b = 1, \varphi = 0,
s = 3/2$, the true LHS $\pi^{-3/2}\Gamma(3/2) Z_{r_e}(3/2)$ is strictly positive, whereas the
printed determinant factor $(ab)^{-1/2} = 2^{-1/2}$ disagrees with the true determinant factor
$\det((g_e^{-1})^\top g_e^{-1})^{-1/2} = ab = 2$. -/
theorem ellipse_eq8_erratum_det_factor :
    let ha : (0 : ℝ) < 2 := by norm_num
    let hb : (0 : ℝ) < 1 := by norm_num
    let s : ℂ := 3 / 2
    let lhs : ℂ := (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
      hlawkaZeta (ellipseRadius 2 1 0 ha hb) s
    let rhsCore : ℂ := (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      ellipseZetaCont 2⁻¹ 1⁻¹ 0 (inv_pos.mpr ha) (inv_pos.mpr hb) (1 - s)
    0 < lhs.re ∧ lhs = (2 : ℂ) * rhsCore ∧
      lhs ≠ ((2 * 1 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * rhsCore := by
  intro ha hb s lhs rhsCore
  have hs_re : 1 < s.re := by simp [s]; norm_num
  have hs1 : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h
    simp [s] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs2 : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m h ↦ by
    dsimp only [s] at h
    have h3 := congrArg Complex.re h
    norm_num at h3
    have h4 : (2 : ℝ) * (m : ℝ) = 1 := by linarith
    have h5 : 2 * m = 1 := by exact_mod_cast h4
    omega
  have hfe := ellipseZetaCont_functional_equation 2 1 0 ha hb hs1 hs2
  rw [ellipseZetaCont_eq_hlawkaZeta 2 1 0 ha hb hs_re] at hfe
  have hlhs_eq : lhs = (2 : ℂ) * rhsCore := by
    dsimp only [lhs, rhsCore]
    rw [hfe]
    push_cast
    ring
  have hu := ellipseMatrix_posDef 2 1 0 ha hb
  have hsum : Summable fun x : Fin 2 → ℤ ↦
      if x = 0 then (0 : ℂ)
      else ((dotProduct (fun i ↦ (x i : ℝ))
        (ellipseMatrix 2 1 0 ha hb *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s) :=
    Matrix.summable_epsteinZeta hu (by simpa [s] using hs_re)
  have hzeta_pos : 0 < (hlawkaZeta (ellipseRadius 2 1 0 ha hb) s).re := by
    rw [hlawkaZeta_ellipseRadius, Matrix.epsteinZeta_def, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hsum]
    have hnonneg : ∀ x : Fin 2 → ℤ, 0 ≤ Complex.reCLM
        (if x = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ (x i : ℝ))
          (ellipseMatrix 2 1 0 ha hb *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) ^ (-s)) := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · have hne : (fun i : Fin 2 ↦ (x i : ℝ)) ≠ 0 := fun h0 ↦ hx <| funext fun i ↦ by
          have h1 := congrFun h0 i
          simp only [Pi.zero_apply, Int.cast_eq_zero] at h1
          exact h1
        have hq : 0 < dotProduct (fun i ↦ (x i : ℝ))
            (ellipseMatrix 2 1 0 ha hb *ᵥ fun i ↦ (x i : ℝ)) := by
          simpa using hu.dotProduct_mulVec_pos hne
        rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
          show (-s : ℂ) = (((-(3 / 2 : ℝ)) : ℝ) : ℂ) by simp [s],
          ← Complex.ofReal_cpow hq.le, Complex.reCLM_apply, Complex.ofReal_re]
        exact Real.rpow_nonneg hq.le _
    have hx1 : (![1, 0] : Fin 2 → ℤ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hterm1 : 0 < Complex.reCLM
        (if (![1, 0] : Fin 2 → ℤ) = 0 then (0 : ℂ)
        else ((dotProduct (fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ))
          (ellipseMatrix 2 1 0 ha hb *ᵥ fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ)) : ℝ) : ℂ) ^
            (-s)) := by
      have hne : (fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ)) ≠ 0 := fun h0 ↦ hx1 <|
        funext fun i ↦ by
          have h1 := congrFun h0 i
          simp only [Pi.zero_apply, Int.cast_eq_zero] at h1
          exact h1
      have hq : 0 < dotProduct (fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ))
          (ellipseMatrix 2 1 0 ha hb *ᵥ fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℝ)) := by
        simpa using hu.dotProduct_mulVec_pos hne
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx1 h).elim),
        show (-s : ℂ) = (((-(3 / 2 : ℝ)) : ℝ) : ℂ) by simp [s],
        ← Complex.ofReal_cpow hq.le, Complex.reCLM_apply, Complex.ofReal_re]
      exact Real.rpow_pos_of_pos hq _
    have hle := (Complex.reCLM.summable hsum).le_tsum (![1, 0] : Fin 2 → ℤ) fun x _ ↦ hnonneg x
    linarith
  have hlhs_pos : 0 < lhs.re := by
    have hG32 : Complex.Gamma (3 / 2 : ℂ) = (((1 / 2 : ℝ) * Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
        Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
      push_cast
      ring
    have hpi32 : (Real.pi : ℂ) ^ (-s) = ((Real.pi ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [show (-s : ℂ) = (((-(3 / 2 : ℝ)) : ℝ) : ℂ) by simp [s],
        ← Complex.ofReal_cpow Real.pi_pos.le]
    have hpre_pos : 0 < Real.pi ^ (-(3 / 2 : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt Real.pi) :=
      mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
    have hlhs_c : lhs = ((Real.pi ^ (-(3 / 2 : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) *
        hlawkaZeta (ellipseRadius 2 1 0 ha hb) s := by
      dsimp only [lhs]
      rw [hpi32, show s = 3 / 2 from rfl, hG32]
      push_cast
      ring
    rw [hlhs_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hpre_pos hzeta_pos
  refine ⟨hlhs_pos, hlhs_eq, fun heq ↦ ?_⟩
  have hlhs_ne : lhs ≠ 0 := fun h0 ↦ hlhs_pos.ne' (by rw [h0, Complex.zero_re])
  have hrhs_ne : rhsCore ≠ 0 := fun h0 ↦ hlhs_ne (by rw [hlhs_eq, h0, mul_zero])
  have hfac : (2 : ℂ) = ((2 * 1 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) :=
    mul_right_cancel₀ hrhs_ne (hlhs_eq.symm.trans heq)
  have hnorm := congrArg norm hfac
  have hn2 : ‖((2 * 1 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  rw [Complex.norm_ofNat, hn2] at hnorm
  have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  linarith

end Proposition34AndEq8

/-! ### 3. Fourier Series and Eisenstein Expansion for Ellipses -/

section FourierAndTheorem35

/-- Relation between `radialPower (ellipseRadius a b 0 ha hb) (2 * s)` and
`ellipseBasePower ((a / b) ^ 2) s`. -/
theorem radialPower_ellipseRadius_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (s : ℂ)
    (θ : Real.Angle) :
    radialPower (ellipseRadius a b 0 ha hb) (2 * s) θ =
      (a : ℂ) ^ (2 * s) * ellipseBasePower ((a / b) ^ 2) s θ := by
  have hpos := ellipse_quad_form_pos (a / b) (div_pos ha hb) θ
  rw [radialPower_apply, ellipseRadius_eq_polar, Real.Angle.coe_zero, sub_zero,
    ellipseBasePower_apply, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ha.le (Real.rpow_nonneg hpos.le _),
    ← Complex.cpow_mul_ofReal_nonneg hpos.le (-(1 / 2 : ℝ)) (2 * s)]
  congr 2
  push_cast
  ring

/-- Rotation reduction:
`ellipseRadius a b φ ha hb = rotateRadius (-φ) (ellipseRadius a b 0 ha hb)`. -/
theorem ellipseRadius_eq_rotateRadius (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipseRadius a b φ ha hb =
      rotateRadius ((-φ : ℝ) : Real.Angle) (ellipseRadius a b 0 ha hb) := by
  ext θ
  simp only [ellipseRadius_eq_polar, rotateRadius_apply, Real.Angle.coe_zero, sub_zero,
    Real.Angle.coe_neg]
  rw [sub_eq_add_neg θ]

private theorem exists_lipschitz_ellipseRadius (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, ∀ x y : Real.Angle,
      |(ellipseRadius a b 0 ha hb x : ℝ) - (ellipseRadius a b 0 ha hb y : ℝ)| ≤ C * dist x y := by
  have hcos_lip : ∀ x y : Real.Angle, |Real.Angle.cos x - Real.Angle.cos y| ≤ dist x y := by
    intro x y
    have hy : y = (y.toReal : Real.Angle) := (Real.Angle.coe_toReal y).symm
    have hd : x - y = ((x - y).toReal : Real.Angle) := (Real.Angle.coe_toReal (x - y)).symm
    have hxy : x = ((y.toReal + (x - y).toReal : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, ← hy, ← hd, add_sub_cancel]
    have hlip := Real.lipschitzWith_cos.dist_le_mul (y.toReal + (x - y).toReal) y.toReal
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, NNReal.coe_one, one_mul] at hlip
    calc |Real.Angle.cos x - Real.Angle.cos y|
        = |Real.cos (y.toReal + (x - y).toReal) - Real.cos y.toReal| := by
            conv_lhs =>
              rw [hxy, Real.Angle.cos_coe]
              conv in y.cos => rw [hy, Real.Angle.cos_coe]
      _ ≤ |(x - y).toReal| := hlip
      _ = ‖((x - y).toReal : Real.Angle)‖ :=
            ((AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
              (by simpa [abs_of_pos Real.two_pi_pos] using
                Real.Angle.abs_toReal_le_pi (x - y))).symm
      _ = dist x y := by rw [← hd, dist_eq_norm]
  let c : ℝ := (a / b) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (div_pos ha hb)
  let g : ℝ → ℝ := fun t ↦ a * (c + (1 - c) * t ^ 2) ^ (-(1 / 2 : ℝ))
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, m ≤ c + (1 - c) * t ^ 2 := by
    refine ⟨min 1 c, lt_min zero_lt_one hc_pos, fun t ht ↦ ?_⟩
    have htsq : t ^ 2 ≤ 1 := by
      have h_abs : |t| ≤ 1 := abs_le.mpr ht
      rw [← sq_abs t]
      nlinarith [abs_nonneg t]
    rcases le_or_gt 1 c with hc1 | hc1
    · exact (min_le_left 1 c).trans (by nlinarith)
    · exact (min_le_right 1 c).trans (by nlinarith [sq_nonneg t])
  obtain ⟨m, hm_pos, hm_le⟩ := hm
  let C : ℝ := |a| * ((1 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ)) * (|1 - c| * 2))
  refine ⟨C, fun x y ↦ ?_⟩
  have hgx : (ellipseRadius a b 0 ha hb x : ℝ) = g (Real.Angle.cos x) := by
    rw [ellipseRadius_eq_polar, Real.Angle.coe_zero, sub_zero]
  have hgy : (ellipseRadius a b 0 ha hb y : ℝ) = g (Real.Angle.cos y) := by
    rw [ellipseRadius_eq_polar, Real.Angle.coe_zero, sub_zero]
  rw [hgx, hgy]
  have hcx : Real.Angle.cos x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← Real.Angle.coe_toReal x, Real.Angle.cos_coe]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hcy : Real.Angle.cos y ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [← Real.Angle.coe_toReal y, Real.Angle.cos_coe]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hdiff : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt g (a * (((1 - c) * (2 * t)) * -(1 / 2 : ℝ) *
        (c + (1 - c) * t ^ 2) ^ (-(3 / 2 : ℝ)))) t := by
    intro t ht
    have hpt : 0 < c + (1 - c) * t ^ 2 := hm_pos.trans_le (hm_le t ht)
    have hinner : HasDerivAt (fun u : ℝ ↦ c + (1 - c) * u ^ 2) ((1 - c) * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 - c)).const_add c
    have hrpow : HasDerivAt (fun u : ℝ ↦ (c + (1 - c) * u ^ 2) ^ (-(1 / 2 : ℝ)))
        (((1 - c) * (2 * t)) * -(1 / 2 : ℝ) * (c + (1 - c) * t ^ 2) ^ (-(1 / 2 : ℝ) - 1)) t :=
      hinner.rpow_const (Or.inl hpt.ne')
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at hrpow
    exact hrpow.const_mul a
  have hnorm_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖a * (((1 - c) * (2 * t)) * -(1 / 2 : ℝ) *
        (c + (1 - c) * t ^ 2) ^ (-(3 / 2 : ℝ)))‖ ≤ C := by
    intro t ht
    have hpt : m ≤ c + (1 - c) * t ^ 2 := hm_le t ht
    have hpow_le : (c + (1 - c) * t ^ 2) ^ (-(3 / 2 : ℝ)) ≤ m ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hpt (by norm_num)
    have ht_abs : |t| ≤ 1 := abs_le.mpr ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (Real.rpow_nonneg (hm_pos.trans_le hpt).le _),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [C]
    calc |a| * (|1 - c| * (2 * |t|) * (1 / 2) * (c + (1 - c) * t ^ 2) ^ (-(3 / 2 : ℝ)))
        ≤ |a| * (|1 - c| * (2 * 1) * (1 / 2) * m ^ (-(3 / 2 : ℝ))) := by
          gcongr
          exact Real.rpow_nonneg (hm_pos.trans_le hpt).le _
      _ = |a| * ((1 / 2 : ℝ) * m ^ (-(3 / 2 : ℝ)) * (|1 - c| * 2)) := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hnorm_bd (convex_Icc (-1 : ℝ) 1) hcy hcx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_left (hcos_lip x y) (by positivity))

/-- Quarter-turn invariance of `sharpRealAnalyticEisensteinCont (4 * q)` under right shift by
$\pi / 2$ (lines 826–829). -/
theorem sharpRealAnalyticEisensteinCont_four_mul_add_pi_div_two (q : ℤ) (φ : ℝ) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinCont (4 * q)
        (↑(Matrix.SpecialLinearGroup.rotation (-φ + Real.pi / 2)) : GL(2, ℝ)⁺) s =
      ModularForm.sharpRealAnalyticEisensteinCont (4 * q)
        (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s := by
  rw [Matrix.SpecialLinearGroup.rotation_add, map_mul,
    ModularForm.sharpRealAnalyticEisensteinCont_mul_rotation]
  have hexp : Complex.exp (((4 * q : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((4 * q : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        (q : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, one_mul]

/-- **Repaired Eisenstein series expansion for an ellipse (line 822)**: for $a, b > 0$,
$\varphi \in \mathbb{R}$, and $\mathrm{Re}(s) > 1$, the Hlawka zeta function $Z(r_e, s)$ expands
as the `q = 0` term plus half the sum over $q \ge 1$ (`4 * (q + 1)`), with prefactor $a^{2s}$
and rotations at $\kappa_{-\varphi}$. -/
theorem hlawkaZeta_ellipseRadius_eq_eisenstein (a b φ : ℝ) (ha : 0 < a) (hb : 0 < b) {s : ℂ}
    (hs : 1 < s.re) :
    hlawkaZeta (ellipseRadius a b φ ha hb) s =
      (a : ℂ) ^ (2 * s) *
        (cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) 0 *
            ModularForm.sharpRealAnalyticEisensteinOne 0
              (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s +
          (1 / 2 : ℂ) * ∑' q : ℕ,
            cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) (4 * (q + 1)) *
              (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q + 1) : ℤ)
                  (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s +
                ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q + 1) : ℤ))
                  (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s)) := by
  obtain ⟨C, hLip⟩ := exists_lipschitz_ellipseRadius a b ha hb
  have hH : ∀ x y : Real.Angle,
      |(ellipseRadius a b 0 ha hb x : ℝ) - (ellipseRadius a b 0 ha hb y : ℝ)| ≤
        C * dist x y ^ (1 : ℝ) := by
    intro x y
    simpa only [Real.rpow_one] using hLip x y
  have hrot := hlawkaZeta_rotateRadius_eq_eisenstein (ellipseRadius a b 0 ha hb)
    (by norm_num : (1 / 2 : ℝ) < 1) hH (-φ) hs
  rw [← ellipseRadius_eq_rotateRadius a b φ ha hb] at hrot
  have hHr : ∀ x y : Real.Angle,
      |(ellipseRadius a b φ ha hb x : ℝ) - (ellipseRadius a b φ ha hb y : ℝ)| ≤
        C * dist x y ^ (1 : ℝ) := by
    intro x y
    rw [ellipseRadius_eq_rotateRadius a b φ ha hb, rotateRadius_apply, rotateRadius_apply,
      ← dist_add_right x y ((-φ : ℝ) : Real.Angle)]
    exact hH (x + ((-φ : ℝ) : Real.Angle)) (y + ((-φ : ℝ) : Real.Angle))
  have hsum_norm := summable_norm_eisenstein_simplified (ellipseRadius a b φ ha hb)
    (by norm_num : (1 / 2 : ℝ) < 1) hHr hs
  have hsum_rot : Summable fun q : ℤ ↦
      fourierCoeff (radialPower (ellipseRadius a b 0 ha hb) (2 * s)) (4 * q) *
        ModularForm.sharpRealAnalyticEisensteinOne (4 * q)
          (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s := by
    refine hsum_norm.of_norm.congr fun q ↦ ?_
    have htr : radialPower (ellipseRadius a b φ ha hb) (2 * s) =
        fun θ : Real.Angle ↦
          radialPower (ellipseRadius a b 0 ha hb) (2 * s) (θ + ((-φ : ℝ) : Real.Angle)) := by
      ext θ
      rw [radialPower_apply, radialPower_apply, ellipseRadius_eq_rotateRadius, rotateRadius_apply]
    rw [htr, fourierCoeff_translate, sharpRealAnalyticEisensteinOne_rotation]
    ring
  have hrad_eq : radialPower (ellipseRadius a b 0 ha hb) (2 * s) =
      fun θ : Real.Angle ↦ (a : ℂ) ^ (2 * s) * ellipseBasePower ((a / b) ^ 2) s θ :=
    funext (radialPower_ellipseRadius_zero a b ha hb s)
  have heven_base : ∀ θ : Real.Angle,
      ellipseBasePower ((a / b) ^ 2) s (-θ) = ellipseBasePower ((a / b) ^ 2) s θ :=
    ellipseBasePower_neg _ s
  have hfc_eq : ∀ n : ℤ, fourierCoeff (radialPower (ellipseRadius a b 0 ha hb) (2 * s)) n =
      (a : ℂ) ^ (2 * s) * fourierCoeff (ellipseBasePower ((a / b) ^ 2) s) n := by
    intro n
    rw [hrad_eq]
    exact fourierCoeff.const_smul (T := 2 * Real.pi) (ellipseBasePower ((a / b) ^ 2) s)
      ((a : ℂ) ^ (2 * s)) n
  have hsplit : (∑' q : ℤ,
      fourierCoeff (radialPower (ellipseRadius a b 0 ha hb) (2 * s)) (4 * q) *
        ModularForm.sharpRealAnalyticEisensteinOne (4 * q)
          (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s) =
      (a : ℂ) ^ (2 * s) *
        (cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) 0 *
            ModularForm.sharpRealAnalyticEisensteinOne 0
              (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s +
          (1 / 2 : ℂ) * ∑' q : ℕ,
            cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) (4 * (q + 1)) *
              (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q + 1) : ℤ)
                  (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s +
                ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q + 1) : ℤ))
                  (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s)) := by
    let g : ℤ → ℂ := fun q ↦
      fourierCoeff (radialPower (ellipseRadius a b 0 ha hb) (2 * s)) (4 * q) *
        ModularForm.sharpRealAnalyticEisensteinOne (4 * q)
          (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s
    have hp : Summable fun q : ℕ ↦ g ((q + 1 : ℕ) : ℤ) :=
      hsum_rot.comp_injective fun _ _ h ↦ by omega
    have hn : Summable fun q : ℕ ↦ g (-((q + 1 : ℕ) : ℤ)) :=
      hsum_rot.comp_injective fun _ _ h ↦ by omega
    have hz := (hp.hasSum.of_add_one_of_neg_add_one hn.hasSum).tsum_eq
    rw [show (∑' q : ℤ, g q) = g 0 + ∑' q : ℕ, (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) from
      by rw [hz, hp.tsum_add hn]; ring]
    have h0 : g 0 = (a : ℂ) ^ (2 * s) *
        (cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) 0 *
          ModularForm.sharpRealAnalyticEisensteinOne 0
            (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s) := by
      dsimp only [g]
      rw [mul_zero, hfc_eq 0, cosineSeriesCoeff_zero]
      ring
    have hterm (q : ℕ) : g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ)) =
        (a : ℂ) ^ (2 * s) * (1 / 2 : ℂ) *
          (cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) (4 * (q + 1)) *
            (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q + 1) : ℤ)
                (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s +
              ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q + 1) : ℤ))
                (↑(Matrix.SpecialLinearGroup.rotation (-φ)) : GL(2, ℝ)⁺) s)) := by
      dsimp only [g]
      have hq_pos : (4 : ℤ) * ((q + 1 : ℕ) : ℤ) = ((4 * (q + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have hq_neg : (4 : ℤ) * -((q + 1 : ℕ) : ℤ) = -((4 * (q + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [hq_pos, hq_neg, hfc_eq, hfc_eq, AddCircle.fourierCoeff_neg_of_even heven_base,
        cosineSeriesCoeff_of_ne_zero _ (by omega),
        show ((4 * (q + 1) : ℕ) : ℤ) = (4 * (q + 1) : ℤ) by push_cast; ring,
        show -((4 * (q + 1) : ℤ)) = -(4 * (q + 1) : ℤ) by rfl]
      ring
    rw [h0, tsum_congr hterm, tsum_mul_left]
    ring
  exact hrot.trans hsplit

end FourierAndTheorem35

end Papers.arxiv_1810_00382
