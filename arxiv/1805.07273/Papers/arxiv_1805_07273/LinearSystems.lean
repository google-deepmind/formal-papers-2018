module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf, "Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach",
arXiv:1805.07273v1, https://arxiv.org/abs/1805.07273v1, Phys. Rev. E 98, 022136 (2018),
DOI: 10.1103/PhysRevE.98.022136. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1805_07273.Decomposition

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear Dynamical Systems: Quadratic Potentials and Eigenvalue Structure

This module formalizes the first two parts of Section IV.A (Eqs. (23)–(25)) of R. D. Brackston,
A. Wynn, and M. P. H. Stumpf, *Construction of quasi-potentials for stochastic dynamical systems:
an optimization approach* (`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136, 2018):

1. **Quadratic potentials and linear decompositions (Section IV.A, Eqs. (23)–(25))**:
   bridges quadratic potentials `U(x) = (1 / 2) xᵀ P x` (`P = Pᵀ`, matching `-A_g`) and linear
   drifts `f(x) = A x`, proves `∇ U(x) = P *ᵥ x`, computes `⟪∇ U(x), f_U(x)⟫`, characterizes
   sub-orthogonality `(-(P * A + Aᵀ * P + 2 • P ^ 2)).PosSemidef`, and characterizes exact
   orthogonality via `P * A + Aᵀ * P + 2 • P ^ 2 = 0` and `(P * (A + P))ᵀ = -(P * (A + P))`.
2. **Eigenvalues of `A_g` and `A_c` (Section IV.A)**:
   symmetric `A_g` has purely real eigenvalues; when `(-A_g).PosDef` and
   `(A_g * A_c)ᵀ = -(A_g * A_c)`, every complex eigenvalue `z` of `A_c` satisfies `z.re = 0`. A
   concrete `2 × 2` counterexample exhibits an orthogonal decomposition with singular `A_g` whose
   `A_c` has eigenvalue `-1`.

## Main declarations

* `Papers.arxiv_1805_07273.linearDrift`, `Papers.arxiv_1805_07273.quadPotential`,
  `Papers.arxiv_1805_07273.hasGradientAt_quadPotential`,
  `Papers.arxiv_1805_07273.curlComponent_linear_quadPotential`,
  `Papers.arxiv_1805_07273.inner_gradient_quadPotential_curlComponent`,
  `Papers.arxiv_1805_07273.isSubOrthogonal_linear_quadPotential_iff`,
  `Papers.arxiv_1805_07273.isOrthogonal_linear_quadPotential_iff`,
  `Papers.arxiv_1805_07273.isOrthogonal_linear_quadPotential_iff_antisymm`.
* `Papers.arxiv_1805_07273.isHermitian_real_eigval_re`,
  `Papers.arxiv_1805_07273.eigval_re_eq_zero_of_isOrthogonal_posDef`,
  `Papers.arxiv_1805_07273.linear_ac_eigenval_singular_ag_counterexample`.

## Source correspondence

* Section IV.A (Eqs. (23)–(25)): `Papers.arxiv_1805_07273.linearDrift`,
  `Papers.arxiv_1805_07273.quadPotential`,
  `Papers.arxiv_1805_07273.curlComponent_linear_quadPotential`,
  `Papers.arxiv_1805_07273.inner_gradient_quadPotential_curlComponent`,
  `Papers.arxiv_1805_07273.isSubOrthogonal_linear_quadPotential_iff`,
  `Papers.arxiv_1805_07273.isOrthogonal_linear_quadPotential_iff`,
  `Papers.arxiv_1805_07273.isOrthogonal_linear_quadPotential_iff_antisymm`,
  `Papers.arxiv_1805_07273.isHermitian_real_eigval_re`,
  `Papers.arxiv_1805_07273.eigval_re_eq_zero_of_isOrthogonal_posDef`.

## Formalization notes

* Section IV.A states unconditionally that `A_c` has purely imaginary eigenvalues when the
  decomposition is orthogonal; when `A_g` is singular, `A_c` may have nonzero real eigenvalues
  (`Papers.arxiv_1805_07273.linear_ac_eigenval_singular_ag_counterexample`).
-/

public section

open Filter Matrix MatrixOrder Topology
open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_1805_07273

/-! ### 1. Linear Drift, Quadratic Potentials, and Orthogonality -/

section LinearQuadratic

/-- Linear deterministic drift `x ↦ A *ᵥ x` on `EuclideanSpace ℝ (Fin n)`. -/
def linearDrift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ fun i ↦ x i)

/-- Definitional unfolding of `Papers.arxiv_1805_07273.linearDrift`. -/
theorem linearDrift_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearDrift A x = (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ fun i ↦ x i) := by rfl

/-- Coordinate evaluation of `Papers.arxiv_1805_07273.linearDrift`. -/
@[simp, grind =]
theorem linearDrift_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    linearDrift A x i = (A *ᵥ fun j ↦ x j) i := by rfl

/-- Continuity of `Papers.arxiv_1805_07273.linearDrift A`. -/
theorem continuous_linearDrift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (linearDrift A) := by
  rw [show linearDrift A =
      fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ fun i ↦ x i)
    from funext (linearDrift_def A)]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  exact A.mulVecLin.toContinuousLinearMap.continuous.comp
    (EuclideanSpace.equiv (Fin n) ℝ).continuous

/-- Quadratic potential `U(x) = (1 / 2) xᵀ P x` on `EuclideanSpace ℝ (Fin n)`, matching
`U(x) = -(1 / 2) xᵀ A_g x` under the identification `A_g = -P`. -/
def quadPotential {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ((fun i ↦ x i) ⬝ᵥ (P *ᵥ fun i ↦ x i))

/-- Definitional unfolding of `Papers.arxiv_1805_07273.quadPotential`. -/
theorem quadPotential_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadPotential P x = (1 / 2 : ℝ) * ((fun i ↦ x i) ⬝ᵥ (P *ᵥ fun i ↦ x i)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_1805_07273.quadPotential`. -/
@[simp, grind =]
theorem quadPotential_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadPotential P x = (1 / 2 : ℝ) * ((fun i ↦ x i) ⬝ᵥ (P *ᵥ fun i ↦ x i)) := by rfl

/-- Exact gradient of `quadPotential P`: when `P = Pᵀ`, `∇ U(x) = P x`. -/
theorem hasGradientAt_quadPotential {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadPotential P)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ fun i ↦ x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  have hdiff : ∀ y : EuclideanSpace ℝ (Fin n),
      quadPotential P y - quadPotential P x -
        ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ fun i ↦ x i), y - x⟫_ℝ =
        quadPotential P (y - x) := by
    intro y
    let xv : Fin n → ℝ := fun i ↦ x i
    let yv : Fin n → ℝ := fun i ↦ y i
    let dv : Fin n → ℝ := yv - xv
    have hxy : yv = xv + dv := by
      ext i
      simp [dv]
    have hinner : ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ xv), y - x⟫_ℝ =
        dv ⬝ᵥ (P *ᵥ xv) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_comm]
        rfl
    have hsym : xv ⬝ᵥ (P *ᵥ dv) = dv ⬝ᵥ (P *ᵥ xv) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.eq, dotProduct_comm]
    simp only [quadPotential_apply]
    rw [hinner]
    change (1 / 2 : ℝ) * (yv ⬝ᵥ (P *ᵥ yv)) - (1 / 2 : ℝ) * (xv ⬝ᵥ (P *ᵥ xv)) -
        dv ⬝ᵥ (P *ᵥ xv) = (1 / 2 : ℝ) * (dv ⬝ᵥ (P *ᵥ dv))
    rw [hxy, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]
    ring
  have hnorm : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      |quadPotential P z| ≤ C * ‖z‖ ^ 2 := by
    refine ⟨(1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, |P i j|) + 1, by positivity, fun z ↦ ?_⟩
    have hq : |quadPotential P z| =
        (1 / 2 : ℝ) * |∑ i : Fin n, ∑ j : Fin n, z i * P i j * z j| := by
      simp only [quadPotential_apply, dotProduct, Matrix.mulVec, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbound : |∑ i : Fin n, ∑ j : Fin n, z i * P i j * z j| ≤
        (∑ i : Fin n, ∑ j : Fin n, |P i j|) * ‖z‖ ^ 2 := by
      calc |∑ i : Fin n, ∑ j : Fin n, z i * P i j * z j|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |z i * P i j * z j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            exact Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |P i j| * ‖z‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hi : |z i| ≤ ‖z‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
            have hj : |z j| ≤ ‖z‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
            rw [abs_mul, abs_mul]
            calc |z i| * |P i j| * |z j|
                ≤ ‖z‖ * |P i j| * ‖z‖ := by gcongr
              _ = |P i j| * ‖z‖ ^ 2 := by ring
        _ = (∑ i : Fin n, ∑ j : Fin n, |P i j|) * ‖z‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
    rw [hq]
    have h0 : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨C, hC0, hC⟩ := hnorm
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y - x‖⁻¹ * ‖quadPotential P y - quadPotential P x -
        ⟪(EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ fun i ↦ x i), y - x⟫_ℝ‖) (nhds x) (𝓝 0) := by
    have hzero : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ C * ‖y - x‖) (nhds x) (𝓝 0) := by
      have hsub_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖) :=
        (continuous_id.sub continuous_const).norm
      have hlim_norm : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x‖) (nhds x) (𝓝 0) := by
        simpa using (hsub_cont.continuousAt (x := x)).tendsto
      simpa [mul_zero] using tendsto_const_nhds.mul hlim_norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_
    intro y
    have hdiff_y := hdiff y
    dsimp only
    rw [hdiff_y, Real.norm_eq_abs]
    by_cases hy : y = x
    · subst hy
      simp [quadPotential_apply]
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      have h1 := hC (y - x)
      calc ‖y - x‖⁻¹ * |quadPotential P (y - x)|
          ≤ ‖y - x‖⁻¹ * (C * ‖y - x‖ ^ 2) := by gcongr
        _ = C * ‖y - x‖ := by field_simp [hpos.ne']
  simpa using hlim

/-- Differentiability of `quadPotential P` when `P.IsSymm`. -/
theorem differentiable_quadPotential {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    Differentiable ℝ (quadPotential P) :=
  fun x ↦ (hasGradientAt_quadPotential hP x).differentiableAt

/-- Explicit formula `gradient (quadPotential P) x = P *ᵥ x` for symmetric `P`. -/
@[simp, grind =]
theorem gradient_quadPotential {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadPotential P) x =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ fun i ↦ x i) :=
  (hasGradientAt_quadPotential hP x).gradient

/-- Continuity of `gradient (quadPotential P)` for symmetric `P`. -/
theorem continuous_gradient_quadPotential {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    Continuous (gradient (quadPotential P)) := by
  rw [show gradient (quadPotential P) =
      fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ fun i ↦ x i)
    from funext (gradient_quadPotential hP)]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (P.mulVecLin.toContinuousLinearMap.continuous.comp
      (EuclideanSpace.equiv (Fin n) ℝ).continuous)

/-- Curl component of a linear drift `A x` under quadratic potential `U(x) = (1 / 2) xᵀ P x`
for symmetric `P`: `f_U(x) = (A + P) x` (matching `A_c = A + P = A - A_g` under `A_g = -P`). -/
theorem curlComponent_linear_quadPotential {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    curlComponent (linearDrift A) (quadPotential P) x = linearDrift (A + P) x := by
  ext i
  simp [curlComponent_apply, gradient_quadPotential hP, Matrix.add_mulVec]

/-- Inner product `⟪∇ U(x), f_U(x)⟫` for linear drift `A x` and symmetric quadratic potential
`U(x) = (1 / 2) xᵀ P x`: equals `(1 / 2) xᵀ (P A + Aᵀ P + 2 P²) x`. -/
theorem inner_gradient_quadPotential_curlComponent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (quadPotential P) x, curlComponent (linearDrift A) (quadPotential P) x⟫_ℝ =
      (1 / 2 : ℝ) * ((fun i ↦ x i) ⬝ᵥ
        ((P * A + Aᵀ * P + (2 : ℝ) • P ^ 2) *ᵥ fun i ↦ x i)) := by
  let xv : Fin n → ℝ := fun i ↦ x i
  rw [gradient_quadPotential hP, curlComponent_linear_quadPotential A hP,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h0 : (linearDrift (A + P) x).ofLp ⬝ᵥ
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ xv)).ofLp =
      (P *ᵥ xv) ⬝ᵥ ((A + P) *ᵥ xv) := by
    rw [dotProduct_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((EuclideanSpace.equiv (Fin n) ℝ).symm (P *ᵥ xv) i) * linearDrift (A + P) x i =
      (P *ᵥ xv) i * ((A + P) *ᵥ xv) i
    rw [linearDrift_apply]
    rfl
  rw [h0]
  have h1 : (P *ᵥ xv) ⬝ᵥ ((A + P) *ᵥ xv) = xv ⬝ᵥ ((P * (A + P)) *ᵥ xv) := by
    calc (P *ᵥ xv) ⬝ᵥ ((A + P) *ᵥ xv)
        = (Pᵀ *ᵥ xv) ⬝ᵥ ((A + P) *ᵥ xv) := by rw [hP.eq]
      _ = (xv ᵥ* P) ⬝ᵥ ((A + P) *ᵥ xv) := by rw [Matrix.mulVec_transpose]
      _ = xv ⬝ᵥ (P *ᵥ ((A + P) *ᵥ xv)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = xv ⬝ᵥ ((P * (A + P)) *ᵥ xv) := by rw [Matrix.mulVec_mulVec]
  have h2 : xv ⬝ᵥ ((P * (A + P)) *ᵥ xv) = xv ⬝ᵥ (((P * (A + P))ᵀ) *ᵥ xv) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  have hsym_eq : (P * (A + P)) + (P * (A + P))ᵀ = P * A + Aᵀ * P + (2 : ℝ) • P ^ 2 := by
    rw [Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq,
      two_smul, pow_two]
    abel_nf
  have hadd : xv ⬝ᵥ (((P * (A + P)) + (P * (A + P))ᵀ) *ᵥ xv) =
      2 * (xv ⬝ᵥ ((P * (A + P)) *ᵥ xv)) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← h2]
    ring
  change (P *ᵥ xv) ⬝ᵥ ((A + P) *ᵥ xv) =
    (1 / 2 : ℝ) * (xv ⬝ᵥ ((P * A + Aᵀ * P + (2 : ℝ) • P ^ 2) *ᵥ xv))
  rw [h1, ← hsym_eq, hadd]
  ring

/-- Sub-orthogonality of `(linearDrift A, quadPotential P)` is equivalent to
`(-(P * A + Aᵀ * P + 2 • P ^ 2)).PosSemidef`, i.e., `xᵀ (P * (A + P)) x ≤ 0` everywhere. -/
theorem isSubOrthogonal_linear_quadPotential_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    IsSubOrthogonal (linearDrift A) (quadPotential P) ↔
      (-(P * A + Aᵀ * P + (2 : ℝ) • P ^ 2)).PosSemidef := by
  have hsym_mat : (-(P * A + Aᵀ * P + (2 : ℝ) • P ^ 2)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_pow, hP.eq, Matrix.transpose_transpose]
    abel_nf
  rw [isSubOrthogonal_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨by simpa [Matrix.isHermitian_iff_isSymm] using hsym_mat, fun v ↦ ?_⟩
    have hv := h ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
    rw [inner_gradient_quadPotential_curlComponent A hP] at hv
    have hv' : (fun i ↦ ((EuclideanSpace.equiv (Fin n) ℝ).symm v) i) = v := rfl
    rw [hv'] at hv
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    linarith
  · intro ⟨_, hq⟩ x
    rw [inner_gradient_quadPotential_curlComponent A hP]
    have hx := hq (fun i ↦ x i)
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hx
    linarith

private lemma zero_of_isSymm_of_forall_dotProduct_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hq : ∀ v : Fin n → ℝ, v ⬝ᵥ (M *ᵥ v) = 0) : M = 0 := by
  have hMpos : M.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.isHermitian_iff_isSymm] using hM, fun v ↦ by simp [hq v]⟩
  have hMneg : (-M).PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.isHermitian_iff_isSymm] using hM.neg,
      fun v ↦ by simp [Matrix.neg_mulVec, hq v]⟩
  exact le_antisymm (by rwa [Matrix.le_iff, zero_sub]) (by rwa [Matrix.le_iff, sub_zero])

/-- **Orthogonality characterization via continuous algebraic Riccati equation**: for symmetric
`P` (`A_g = -P`), `IsOrthogonal (linearDrift A) (quadPotential P)` holds if and only if
`(2 : ℝ) • P ^ 2 + P * A + Aᵀ * P = 0`. -/
theorem isOrthogonal_linear_quadPotential_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    IsOrthogonal (linearDrift A) (quadPotential P) ↔
      (2 : ℝ) • P ^ 2 + P * A + Aᵀ * P = 0 := by
  have hsym_mat : ((2 : ℝ) • P ^ 2 + P * A + Aᵀ * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_pow, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq,
      Matrix.transpose_transpose]
    abel_nf
  rw [isOrthogonal_iff]
  constructor
  · intro horth
    have hsum : (2 : ℝ) • P ^ 2 + P * A + Aᵀ * P = P * A + Aᵀ * P + (2 : ℝ) • P ^ 2 := by abel
    rw [hsum]
    refine zero_of_isSymm_of_forall_dotProduct_eq_zero (by rw [← hsum]; exact hsym_mat) fun v ↦ ?_
    have hv := horth ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
    rw [inner_gradient_quadPotential_curlComponent A hP] at hv
    have hv' : (fun i ↦ ((EuclideanSpace.equiv (Fin n) ℝ).symm v) i) = v := rfl
    rw [hv'] at hv
    linarith
  · intro hric x
    rw [inner_gradient_quadPotential_curlComponent A hP]
    have hsum : P * A + Aᵀ * P + (2 : ℝ) • P ^ 2 = (2 : ℝ) • P ^ 2 + P * A + Aᵀ * P := by abel
    rw [hsum, hric, Matrix.zero_mulVec, dotProduct_zero, mul_zero]

/-- **Antisymmetric product characterization**: for symmetric `P` (`A_g = -P`, `A_c = A + P`),
`(linearDrift A, quadPotential P)` is orthogonal if and only if
`(P * (A + P))ᵀ = -(P * (A + P))`. -/
theorem isOrthogonal_linear_quadPotential_iff_antisymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    IsOrthogonal (linearDrift A) (quadPotential P) ↔
      (P * (A + P))ᵀ = -(P * (A + P)) := by
  rw [isOrthogonal_linear_quadPotential_iff A hP]
  have hid : (P * (A + P))ᵀ + P * (A + P) = (2 : ℝ) • P ^ 2 + P * A + Aᵀ * P := by
    rw [Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hP.eq,
      two_smul, pow_two]
    abel_nf
  rw [← hid, add_eq_zero_iff_neg_eq', eq_comm]

end LinearQuadratic

/-! ### 2. Eigenvalue Properties of Gradient and Curl Matrices -/

section Eigenvalues

/-- Any symmetric real matrix `A_g = A_gᵀ` has purely real eigenvalues (`z.im = 0` for every
complex eigenvector `(z, v)` of `A_g`). -/
theorem isHermitian_real_eigval_re {n : ℕ} {A_g : Matrix (Fin n) (Fin n) ℝ} (hAg : A_g.IsSymm)
    {z : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : (A_g.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z.im = 0 := by
  have hH : (A_g.map (algebraMap ℝ ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [Matrix.conjTranspose_apply, hAg.apply j i]
  have hdot1 : star v ⬝ᵥ ((A_g.map (algebraMap ℝ ℂ)) *ᵥ v) = z * (star v ⬝ᵥ v) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hdot2 : star (star v ⬝ᵥ ((A_g.map (algebraMap ℝ ℂ)) *ᵥ v)) =
      star v ⬝ᵥ ((A_g.map (algebraMap ℝ ℂ)) *ᵥ v) := by
    calc star (star v ⬝ᵥ ((A_g.map (algebraMap ℝ ℂ)) *ᵥ v))
        = star ((A_g.map (algebraMap ℝ ℂ)) *ᵥ v) ⬝ᵥ star (star v) :=
            (star_dotProduct_star _ _).symm
      _ = (star v ᵥ* (A_g.map (algebraMap ℝ ℂ))ᴴ) ⬝ᵥ v := by
            rw [Matrix.star_mulVec, star_star]
      _ = star v ⬝ᵥ ((A_g.map (algebraMap ℝ ℂ))ᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((A_g.map (algebraMap ℝ ℂ)) *ᵥ v) := by rw [hH.eq]
  rw [hdot1] at hdot2
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin n, Complex.normSq (v i) := by
      simp [dotProduct, Complex.normSq_apply]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hi₀_pos : 0 < Complex.normSq (v i₀) := Complex.normSq_pos.mpr hi₀
    have hle : Complex.normSq (v i₀) ≤ ∑ i : Fin n, Complex.normSq (v i) :=
      Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀)
    linarith
  have hnorm_real : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_eq_zero fun i _ ↦ by ring
  have him : (star (z * (star v ⬝ᵥ v))).im = (z * (star v ⬝ᵥ v)).im := congrArg Complex.im hdot2
  have hstar_im : (star (z * (star v ⬝ᵥ v))).im = -(z * (star v ⬝ᵥ v)).im := by
    simp [RCLike.star_def]
    ring
  have him0 : (z * (star v ⬝ᵥ v)).im = 0 := by linarith
  rw [Complex.mul_im, hnorm_real, mul_zero, zero_add] at him0
  exact (mul_eq_zero.mp him0).resolve_right hnorm_pos.ne'

/-- If `(-A_g).PosDef` and `(A_g * A_c)ᵀ = -(A_g * A_c)`, then every complex eigenpair `(z, v)` of
`A_c` (`v ≠ 0`) has purely imaginary eigenvalue `z.re = 0`. -/
theorem eigval_re_eq_zero_of_isOrthogonal_posDef {n : ℕ} {A_g A_c : Matrix (Fin n) (Fin n) ℝ}
    (hPos : (-A_g).PosDef) (hAnti : (A_g * A_c)ᵀ = -(A_g * A_c))
    {z : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : (A_c.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    z.re = 0 := by
  let P : Matrix (Fin n) (Fin n) ℝ := -A_g
  let PC : Matrix (Fin n) (Fin n) ℂ := P.map (algebraMap ℝ ℂ)
  let AcC : Matrix (Fin n) (Fin n) ℂ := A_c.map (algebraMap ℝ ℂ)
  have hP_symm : P.IsSymm := by simpa [P, Matrix.isHermitian_iff_isSymm] using hPos.1
  have hAntiC : (PC * AcC)ᵀ = -(PC * AcC) := by
    have hmul : P * A_c = -(A_g * A_c) := by simp [P]
    have hPC : PC * AcC = (P * A_c).map (algebraMap ℝ ℂ) := by
      rw [Matrix.map_mul]
    have htr : ((P * A_c).map (algebraMap ℝ ℂ))ᵀ = (-(P * A_c)).map (algebraMap ℝ ℂ) := by
      rw [← Matrix.transpose_map, hmul, Matrix.transpose_neg, hAnti, neg_neg]
    have hneg : (-(P * A_c)).map (algebraMap ℝ ℂ) = -((P * A_c).map (algebraMap ℝ ℂ)) := by
      ext i j
      simp
    rw [hPC, htr, hneg]
  have hquad_pos : 0 < (star v ⬝ᵥ (PC *ᵥ v)).re := by
    let x : Fin n → ℝ := fun i ↦ (v i).re
    let y : Fin n → ℝ := fun i ↦ (v i).im
    have hv_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hv
      ext i
      exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
    have hre : (star v ⬝ᵥ (PC *ᵥ v)).re = x ⬝ᵥ (P *ᵥ x) + y ⬝ᵥ (P *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, PC, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.star_apply, RCLike.star_def, Complex.re_sum]
      calc ∑ i : Fin n, (starRingEnd ℂ (v i) * ∑ j : Fin n, (P i j : ℂ) * v j).re
          = ∑ i : Fin n, ∑ j : Fin n, (x i * P i j * x j + y i * P i j * y j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Complex.re_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, x, y]
              ring
        _ = (∑ i : Fin n, x i * ∑ j : Fin n, P i j * x j) +
              (∑ i : Fin n, y i * ∑ j : Fin n, P i j * y j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hre]
    rcases hv_ne with hx | hy
    · have h1 : 0 < x ⬝ᵥ (P *ᵥ x) := by simpa [star_trivial] using hPos.dotProduct_mulVec_pos hx
      have h2 : 0 ≤ y ⬝ᵥ (P *ᵥ y) := by
        simpa [star_trivial] using hPos.posSemidef.dotProduct_mulVec_nonneg y
      linarith
    · have h1 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
        simpa [star_trivial] using hPos.posSemidef.dotProduct_mulVec_nonneg x
      have h2 : 0 < y ⬝ᵥ (P *ᵥ y) := by simpa [star_trivial] using hPos.dotProduct_mulVec_pos hy
      linarith
  have h1 : star v ⬝ᵥ ((PC * AcC) *ᵥ v) = z * (star v ⬝ᵥ (PC *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : (star v ⬝ᵥ ((PC * AcC) *ᵥ v)).re = 0 := by
    have hPCAcH : (PC * AcC)ᴴ = -(PC * AcC) := by
      ext i j
      have htr := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hAntiC
      have hij : (PC * AcC) j i = ((P * A_c).map (algebraMap ℝ ℂ)) j i := by
        rw [← Matrix.map_mul]
      have hconj : star ((PC * AcC) j i) = (PC * AcC) j i := by
        rw [hij, Matrix.map_apply]
        simp [RCLike.star_def]
      simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.neg_apply,
        hconj] using htr
    have hskew : star (star v ⬝ᵥ ((PC * AcC) *ᵥ v)) = -(star v ⬝ᵥ ((PC * AcC) *ᵥ v)) := by
      calc star (star v ⬝ᵥ ((PC * AcC) *ᵥ v))
          = star ((PC * AcC) *ᵥ v) ⬝ᵥ star (star v) := (star_dotProduct_star _ _).symm
        _ = (star v ᵥ* (PC * AcC)ᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec, star_star]
        _ = star v ⬝ᵥ ((PC * AcC)ᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = -(star v ⬝ᵥ ((PC * AcC) *ᵥ v)) := by
              rw [hPCAcH, Matrix.neg_mulVec, dotProduct_neg]
    have hre := congrArg Complex.re hskew
    have hcre : (star (star v ⬝ᵥ ((PC * AcC) *ᵥ v))).re =
        (star v ⬝ᵥ ((PC * AcC) *ᵥ v)).re := by
      simp [RCLike.star_def]
    rw [hcre, Complex.neg_re] at hre
    linarith
  have him_q : (star v ⬝ᵥ (PC *ᵥ v)).im = 0 := by
    have hPC_herm : PC.IsHermitian := by
      rw [Matrix.IsHermitian]
      ext i j
      simp [Matrix.conjTranspose_apply, PC, hP_symm.apply j i]
    have hs : star (star v ⬝ᵥ (PC *ᵥ v)) = star v ⬝ᵥ (PC *ᵥ v) := by
      calc star (star v ⬝ᵥ (PC *ᵥ v))
          = star (PC *ᵥ v) ⬝ᵥ star (star v) := (star_dotProduct_star _ _).symm
        _ = (star v ᵥ* PCᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec, star_star]
        _ = star v ⬝ᵥ (PCᴴ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (PC *ᵥ v) := by rw [hPC_herm.eq]
    have him := congrArg Complex.im hs
    have hcim : (star (star v ⬝ᵥ (PC *ᵥ v))).im = -(star v ⬝ᵥ (PC *ᵥ v)).im := by
      simp [RCLike.star_def]
    rw [hcim] at him
    linarith
  have h1re := congrArg Complex.re h1
  rw [h2, Complex.mul_re, him_q, mul_zero, sub_zero] at h1re
  nlinarith

/-- Counterexample showing that negative semidefiniteness of `A_g` alone is not enough to force
purely imaginary eigenvalues for `A_c`: for `n = 2`, `A = -1`, `A_g = diag(-1, 0)`,
`A_c = diag(0, -1)`, `A` is Hurwitz stable, `A = A_g + A_c` is orthogonal with Lyapunov potential
`quadPotential (-A_g)`, yet `A_c` has real eigenvalue `-1 ≠ 0`. -/
theorem linear_ac_eigenval_singular_ag_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let A_g : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 0]
    let A_c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, -1]
    A.IsHurwitzStable ∧ A = A_g + A_c ∧ A_g.IsSymm ∧ (A_g * A_c)ᵀ = -(A_g * A_c) ∧
      IsOrthogonal (linearDrift A) (quadPotential (-A_g)) ∧
      IsLyapunovPotential (linearDrift A) (quadPotential (-A_g)) ∧
      ∃ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ (A_c.map (algebraMap ℝ ℂ)) *ᵥ v = z • v ∧ z.re ≠ 0 := by
  intro A A_g A_c
  have hAnti : (A_g * A_c)ᵀ = -(A_g * A_c) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A_g, A_c]
  have horth : IsOrthogonal (linearDrift A) (quadPotential (-A_g)) := by
    rw [isOrthogonal_linear_quadPotential_iff A (by simp [A_g, Matrix.IsSymm])]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A_g, pow_two]; norm_num
  have hlyap : IsLyapunovPotential (linearDrift A) (quadPotential (-A_g)) := by
    refine horth.isSubOrthogonal.isLyapunovPotential fun x ↦ ?_
    have hq : quadPotential (-A_g) x = (1 / 2 : ℝ) * x 0 ^ 2 := by
      rw [quadPotential_apply, dotProduct, Fin.sum_univ_two, Matrix.neg_mulVec,
        Pi.neg_apply, Pi.neg_apply]
      simp only [A_g, Matrix.mulVec_diagonal]
      change (1 / 2 : ℝ) * (x 0 * -(-1 * x 0) + x 1 * -(0 * x 1)) = (1 / 2 : ℝ) * x 0 ^ 2
      ring
    rw [hq]
    positivity
  refine ⟨Matrix.isHurwitzStable_neg_one, ?_, ?_, hAnti, horth, hlyap, -1, ![0, 1], ?_, ?_,
    by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A_g, A_c]
  · simp [A_g, Matrix.IsSymm]
  · intro h0
    have h1 := congrFun h0 1
    simp at h1
  · ext i
    fin_cases i
    · simp [A_c, Matrix.mulVec_diagonal]
    · simp [A_c, Matrix.mulVec_diagonal]

end Eigenvalues

end Papers.arxiv_1805_07273
