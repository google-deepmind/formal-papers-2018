module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wenqiang Yang, Wenyuan Wu, and
Robert M. Corless, "SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by
Conjugate Gradient Method", arXiv:1805.01085 (v2), https://arxiv.org/abs/1805.01085.
Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Papers.arxiv_1805_01085.LinearODEDefect

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# RC Ladder Network Exact IVP and BVP Solutions and Uniform Subdivisions

Two-stage RC ladder circuit state-space ODE model, exact integrating-factor initial value problem
(IVP) solution and uniqueness on $[0, 2]$, propagator positivity, dissipative semigroup
contraction, exact boundary value problem (BVP) shooting solution, uniqueness, and quantitative
initial-voltage and $L^2$ global-error stability on $[0, 2]$, together with uniform strict interval
subdivisions and benchmark meshes, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1805_01085.rcLadderMatrix`, `rcStateMatrix`,
  `rcLadderMatrix_paper_params`, `isSymm_rcStateMatrix`, `det_rcStateMatrix`,
  `isUnit_rcStateMatrix`, `posDef_neg_rcStateMatrix`: $2 \times 2$ RC ladder state matrix, benchmark
  specialization, symmetry, unit determinant, invertibility, and negative definiteness.
- `Papers.arxiv_1805_01085.rcInputSignal`, `rcForcing`, `continuous_rcInputSignal`,
  `contDiff_rcInputSignal`, `continuous_rcForcing`, `contDiff_rcForcing`: sinusoidal input signal
  $u(t) = 2 \sin(2t)$ and forcing vector $q(t) = (u(t), 0)^T$.
- `Papers.arxiv_1805_01085.rcExactIVPSolution`,
  `rcExactIVPSolution_eq_exp_integral`, `rcExactIVPSolution_zero`,
  `isLinearODESolutionOn_rcExactIVPSolution`, `residualError_rcExactIVPSolution`,
  `isLinearODESolutionOn_rcIVP_iff_eqOn`: exact IVP solution and uniqueness on $[0, 2]$.
- `Papers.arxiv_1805_01085.rcPropagatorEntry11_pos`, `eqOn_zero_of_rcHomogeneousBVP`,
  `rcInitialVoltageX2`, `rcExactBVPSolution`, `isLinearODESolutionOn_rcExactBVPSolution`,
  `rcExactBVPSolution_bc_left`, `rcExactBVPSolution_bc_right`, `residualError_rcExactBVPSolution`,
  `eqOn_rcExactBVPSolution_of_bvp`, `rcInitialVoltageX2_eq_of_bvp`,
  `isLinearODESolutionOn_rcBVP_iff_eqOn`: propagator positivity, homogeneous uniqueness, unique
  initial voltage $x_2(0)$, and exact BVP solution on $[0, 2]$.
- `Papers.arxiv_1805_01085.norm_exp_smul_rcStateMatrix_le_of_nonneg`,
  `rcInitialVoltageX2_sub_eq_div`, `rcBVPInitErrorConst`, `rcBVPInitErrorConst_pos`,
  `abs_sub_rcInitialVoltageX2_le_of_residualError`, `norm_forwardError_rcExactBVPSolution_le`,
  `rcBVPGlobalErrorConst`, `rcBVPGlobalErrorConst_pos`,
  `globalError_rcExactBVPSolution_le_of_residualError`,
  `rcInitialVoltageX2_and_globalError_eq_zero_of_residualError_eq_zero`: dissipative contraction,
  exact initial-voltage defect identity, and quantitative stability bounds via `residualError`.
- `Papers.arxiv_1805_01085.uniformSubdivision`,
  `isStrictIntervalSubdivision_uniformSubdivision`, `rcIVPUniformMesh`,
  `isStrictIntervalSubdivision_rcIVPUniformMesh`, `rcBVPUniformMesh`,
  `isStrictIntervalSubdivision_rcBVPUniformMesh`: uniform $(m + 1)$-node mesh on $[a, b]$ and
  $13$-node ($m = 12$) and $10$-node ($m = 9$) benchmark subdivisions on $[0, 2]$.

## Source correspondence

Formalizes Section 4 of Wenqiang Yang, Wenyuan Wu, and Robert M. Corless,
*SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by Conjugate Gradient
Method*, `arXiv:1805.01085v2`:
- Section 4.1: `rcLadderMatrix`, `rcStateMatrix`,
  `rcLadderMatrix_paper_params`, `rcInputSignal`, `rcForcing`, `rcExactIVPSolution`,
  `rcExactIVPSolution_eq_exp_integral`, `isLinearODESolutionOn_rcExactIVPSolution`,
  `residualError_rcExactIVPSolution`, `isLinearODESolutionOn_rcIVP_iff_eqOn`, `rcIVPUniformMesh`,
  and `isStrictIntervalSubdivision_rcIVPUniformMesh`.
- Section 4.2: `rcPropagatorEntry11_pos`, `eqOn_zero_of_rcHomogeneousBVP`,
  `rcInitialVoltageX2`, `rcExactBVPSolution`, `isLinearODESolutionOn_rcExactBVPSolution`,
  `rcExactBVPSolution_bc_left`, `rcExactBVPSolution_bc_right`, `eqOn_rcExactBVPSolution_of_bvp`,
  `rcInitialVoltageX2_eq_of_bvp`, `norm_exp_smul_rcStateMatrix_le_of_nonneg`,
  `rcInitialVoltageX2_sub_eq_div`, `rcBVPInitErrorConst`,
  `abs_sub_rcInitialVoltageX2_le_of_residualError`, `norm_forwardError_rcExactBVPSolution_le`,
  `rcBVPGlobalErrorConst`, `globalError_rcExactBVPSolution_le_of_residualError`,
  `rcInitialVoltageX2_and_globalError_eq_zero_of_residualError_eq_zero`, `rcBVPUniformMesh`, and
  `isStrictIntervalSubdivision_rcBVPUniformMesh`.
- Section 2.1 & Section 4: `uniformSubdivision` and
  `isStrictIntervalSubdivision_uniformSubdivision`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_1805_01085

/-! ### 1. RC Ladder Network State Matrix, Forcing Vector, and Spectral Properties -/

section RCLadderModel

/-- Physical $2 \times 2$ state matrix
$\begin{pmatrix} -(1/(R_1 C_1) + 1/(R_2 C_1)) & 1/(R_2 C_1) \\ 1/(R_2 C_2) & -1/(R_2 C_2)
\end{pmatrix}$ of a two-capacitor RC ladder network with resistances $R_1, R_2$ and capacitances
$C_1, C_2$. -/
noncomputable def rcLadderMatrix (R₁ R₂ C₁ C₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(1 / (R₁ * C₁) + 1 / (R₂ * C₁)), 1 / (R₂ * C₁)],
    ![1 / (R₂ * C₂), -(1 / (R₂ * C₂))]]

/-- Definitional formula for `rcLadderMatrix`. -/
theorem rcLadderMatrix_def (R₁ R₂ C₁ C₂ : ℝ) : rcLadderMatrix R₁ R₂ C₁ C₂ =
    Matrix.of ![![-(1 / (R₁ * C₁) + 1 / (R₂ * C₁)), 1 / (R₂ * C₁)],
      ![1 / (R₂ * C₂), -(1 / (R₂ * C₂))]] := rfl

@[simp, grind =] theorem rcLadderMatrix_zero_zero (R₁ R₂ C₁ C₂ : ℝ) :
    rcLadderMatrix R₁ R₂ C₁ C₂ 0 0 = -(1 / (R₁ * C₁) + 1 / (R₂ * C₁)) := rfl
@[simp, grind =] theorem rcLadderMatrix_zero_one (R₁ R₂ C₁ C₂ : ℝ) :
    rcLadderMatrix R₁ R₂ C₁ C₂ 0 1 = 1 / (R₂ * C₁) := rfl
@[simp, grind =] theorem rcLadderMatrix_one_zero (R₁ R₂ C₁ C₂ : ℝ) :
    rcLadderMatrix R₁ R₂ C₁ C₂ 1 0 = 1 / (R₂ * C₂) := rfl
@[simp, grind =] theorem rcLadderMatrix_one_one (R₁ R₂ C₁ C₂ : ℝ) :
    rcLadderMatrix R₁ R₂ C₁ C₂ 1 1 = -(1 / (R₂ * C₂)) := rfl

/-- Determinant $\frac{1}{R_1 C_1 R_2 C_2}$ of the general RC ladder state matrix. -/
theorem det_rcLadderMatrix (R₁ R₂ C₁ C₂ : ℝ) :
    (rcLadderMatrix R₁ R₂ C₁ C₂).det = 1 / (R₁ * C₁) * (1 / (R₂ * C₂)) := by
  rw [Matrix.det_fin_two]
  simp only [rcLadderMatrix_zero_zero, rcLadderMatrix_zero_one, rcLadderMatrix_one_zero,
    rcLadderMatrix_one_one]; ring

/-- When the two capacitances are equal ($C_1 = C_2$), `rcLadderMatrix R₁ R₂ C₁ C₂` is
symmetric. -/
theorem isSymm_rcLadderMatrix_of_eq {R₁ R₂ C₁ C₂ : ℝ} (hC : C₁ = C₂) :
    (rcLadderMatrix R₁ R₂ C₁ C₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rcLadderMatrix, hC]

/-- Constant state matrix $A = \begin{pmatrix} -2 & 1 \\ 1 & -1 \end{pmatrix}$ of the RC ladder
network at the benchmark circuit parameters $R_1 = R_2 = 10\,\mathrm{k}\Omega$ and
$C_1 = C_2 = 100\,\mu\mathrm{F}$. -/
def rcStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![1, -1]]

/-- Definitional formula for `rcStateMatrix`. -/
theorem rcStateMatrix_def : rcStateMatrix = Matrix.of ![![-2, 1], ![1, -1]] := rfl

@[simp, grind =] theorem rcStateMatrix_zero_zero : rcStateMatrix 0 0 = -2 := rfl
@[simp, grind =] theorem rcStateMatrix_zero_one : rcStateMatrix 0 1 = 1 := rfl
@[simp, grind =] theorem rcStateMatrix_one_zero : rcStateMatrix 1 0 = 1 := rfl
@[simp, grind =] theorem rcStateMatrix_one_one : rcStateMatrix 1 1 = -1 := rfl

/-- Evaluating `rcLadderMatrix` at $R_1 = R_2 = 10^4$ ($10\,\mathrm{k}\Omega$) and
$C_1 = C_2 = 10^{-4}$ ($100\,\mu\mathrm{F}$) yields `rcStateMatrix`. -/
theorem rcLadderMatrix_paper_params :
    rcLadderMatrix 10000 10000 (1 / 10000) (1 / 10000) = rcStateMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [rcLadderMatrix, rcStateMatrix]

/-- The RC ladder state matrix `rcStateMatrix` is symmetric. -/
theorem isSymm_rcStateMatrix : rcStateMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The RC ladder state matrix `rcStateMatrix` has determinant $1$. -/
@[simp, grind =] theorem det_rcStateMatrix : rcStateMatrix.det = 1 := by
  rw [Matrix.det_fin_two]; norm_num [rcStateMatrix]

/-- The RC ladder state matrix `rcStateMatrix` is invertible as a $2 \times 2$ real matrix. -/
theorem isUnit_rcStateMatrix : IsUnit rcStateMatrix :=
  (Matrix.isUnit_iff_isUnit_det rcStateMatrix).mpr (det_rcStateMatrix ▸ isUnit_one)

/-- `-rcStateMatrix` is symmetric positive definite, with quadratic form
$2 v_0^2 - 2 v_0 v_1 + v_1^2 = (v_0 - v_1)^2 + v_0^2 > 0$ for all $v \ne 0$. -/
theorem posDef_neg_rcStateMatrix : (-rcStateMatrix).PosDef := by
  have hHerm : (-rcStateMatrix).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_rcStateMatrix.neg
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ ((-rcStateMatrix) *ᵥ v) = (v 0 - v 1) ^ 2 + v 0 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.neg_apply,
      rcStateMatrix_zero_zero, rcStateMatrix_zero_one, rcStateMatrix_one_zero,
      rcStateMatrix_one_one]; ring
  rw [hquad]; by_contra! hle
  have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0)]
  have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 - v 1), hv0]
  exact hv (funext (Fin.forall_fin_two.mpr ⟨hv0, hv1⟩))

/-- Input voltage signal $u(t) = 2 \sin(2t)$ driving the RC ladder network. -/
noncomputable def rcInputSignal (t : ℝ) : ℝ := 2 * Real.sin (2 * t)

/-- Definitional formula for `rcInputSignal`. -/
theorem rcInputSignal_def (t : ℝ) : rcInputSignal t = 2 * Real.sin (2 * t) := rfl

@[simp, grind =] theorem rcInputSignal_zero : rcInputSignal 0 = 0 := by simp [rcInputSignal]

/-- Continuity of the input signal `rcInputSignal`. -/
theorem continuous_rcInputSignal : Continuous rcInputSignal :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Smoothness ($C^k$ for every order $k$) of the input signal `rcInputSignal`. -/
theorem contDiff_rcInputSignal {k : WithTop ℕ∞} : ContDiff ℝ k rcInputSignal :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Inhomogeneous forcing vector $q(t) = (u(t), 0)^T = (2 \sin(2t), 0)^T \in \mathbb{R}^2$ of the
RC ladder ODE system $x'(t) = A x(t) + q(t)$. -/
noncomputable def rcForcing (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rcInputSignal t, 0]

/-- Definitional formula for `rcForcing`. -/
theorem rcForcing_def (t : ℝ) : rcForcing t = WithLp.toLp 2 ![rcInputSignal t, 0] := rfl

@[simp, grind =] theorem rcForcing_ofLp_zero (t : ℝ) : (rcForcing t).ofLp 0 = rcInputSignal t := rfl
@[simp, grind =] theorem rcForcing_ofLp_one (t : ℝ) : (rcForcing t).ofLp 1 = 0 := rfl

@[simp, grind =] theorem rcForcing_zero : rcForcing 0 = 0 := by ext i; fin_cases i <;> simp

/-- Representation of `rcForcing` as $u(t) e_1 = \begin{pmatrix} 1 \\ 0 \end{pmatrix} u(t)$. -/
theorem rcForcing_eq_smul_single (t : ℝ) :
    rcForcing t = rcInputSignal t • EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp

/-- Smoothness ($C^k$ for every order $k$) of the forcing vector `rcForcing`. -/
theorem contDiff_rcForcing {k : WithTop ℕ∞} : ContDiff ℝ k rcForcing := by
  rw [funext rcForcing_eq_smul_single]; exact contDiff_rcInputSignal.smul contDiff_const

/-- Continuity of the forcing vector `rcForcing`. -/
theorem continuous_rcForcing : Continuous rcForcing := (contDiff_rcForcing (k := 0)).continuous

end RCLadderModel

/-! ### 2. Exact IVP Solution and Uniqueness on `[0, 2]` (Section 4.1) -/

section ExactIVP

/-- Exact variation-of-parameters solution $x^*(t) = e^{A t} \int_0^t e^{-A s} q(s)\,ds$ of the
RC ladder initial value problem $x'(t) = A x(t) + q(t)$, $x(0) = 0$. -/
noncomputable def rcExactIVPSolution (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  constMatrixIVPSolution rcStateMatrix rcForcing 0 0 t

/-- Definitional formula for `rcExactIVPSolution`. -/
theorem rcExactIVPSolution_def (t : ℝ) :
    rcExactIVPSolution t = constMatrixIVPSolution rcStateMatrix rcForcing 0 0 t := rfl

/-- Integrating-factor representation $x^*(t) = e^{A t} \int_0^t e^{-A s} q(s)\,ds$ of
`rcExactIVPSolution`. -/
theorem rcExactIVPSolution_eq_exp_integral (t : ℝ) :
    rcExactIVPSolution t = NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix) (rcForcing s)) :=
  constMatrixIVPSolution_zero_init rcStateMatrix rcForcing t

@[simp, grind =] theorem rcExactIVPSolution_zero : rcExactIVPSolution 0 = 0 :=
  constMatrixIVPSolution_init rcStateMatrix rcForcing 0 0

/-- Global two-sided derivative formula $(x^*)'(t) = A x^*(t) + q(t)$ for `rcExactIVPSolution`. -/
theorem hasDerivAt_rcExactIVPSolution (t : ℝ) :
    HasDerivAt rcExactIVPSolution
      (rcStateMatrix.toEuclideanLin (rcExactIVPSolution t) + rcForcing t) t :=
  hasDerivAt_constMatrixIVPSolution rcStateMatrix continuous_rcForcing 0 0 t

/-- Global $C^1$ regularity of `rcExactIVPSolution`. -/
theorem contDiff_rcExactIVPSolution : ContDiff ℝ 1 rcExactIVPSolution :=
  contDiff_constMatrixIVPSolution rcStateMatrix continuous_rcForcing 0 0

/-- `rcExactIVPSolution` is a classical $C^1$ solution of the RC ladder ODE on $[0, 2]$. -/
theorem isLinearODESolutionOn_rcExactIVPSolution :
    IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 rcExactIVPSolution :=
  isLinearODESolutionOn_constMatrixIVPSolution rcStateMatrix continuous_rcForcing zero_lt_two 0

/-- The $L^2$ residual error of `rcExactIVPSolution` on $[0, 2]$ vanishes identically. -/
@[simp, grind =] theorem residualError_rcExactIVPSolution :
    residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 rcExactIVPSolution = 0 :=
  residualError_constMatrixIVPSolution_eq_zero rcStateMatrix continuous_rcForcing zero_lt_two 0

/-- **Unique characterization of the RC ladder IVP on $[0, 2]$**: a trajectory $x$ solves
$x'(t) = A x(t) + q(t)$ on $[0, 2]$ with initial condition $x(0) = 0$ if and only if $x$ agrees
pointwise with `rcExactIVPSolution` on $[0, 2]$. -/
theorem isLinearODESolutionOn_rcIVP_iff_eqOn (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 x ∧ x 0 = 0) ↔
      EqOn x rcExactIVPSolution (Icc 0 2) :=
  isLinearODESolutionOn_const_iff_eqOn_constMatrixIVPSolution rcStateMatrix continuous_rcForcing
    zero_lt_two 0 x

/-- Any classical solution $x$ of the RC ladder ODE on $[0, 2]$ satisfying $x(0) = 0$ coincides
with `rcExactIVPSolution` across $[0, 2]$. -/
theorem eqOn_rcExactIVPSolution_of_ivp {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 x) (hx0 : x 0 = 0) :
    EqOn x rcExactIVPSolution (Icc 0 2) :=
  (isLinearODESolutionOn_rcIVP_iff_eqOn x).mp ⟨hx, hx0⟩

end ExactIVP

/-! ### 3. Propagator Positivity and Exact BVP Solution on `[0, 2]` (Section 4.2) -/

section ExactBVP

/-- For every time $T \in \mathbb{R}$ and nonzero vector $v \in \mathbb{R}^2$, the symmetric
propagator $e^{T A}$ satisfies $\langle e^{T A} v, v \rangle = \|e^{(T / 2) A} v\|^2 > 0$. -/
theorem inner_exp_rcStateMatrix_pos (T : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < ⟪NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix) v, v⟫_ℝ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix
  let B := (T / 2) • L
  have hrc_sa : IsSelfAdjoint rcStateMatrix := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_rcStateMatrix
  have hB_sa : IsSelfAdjoint B :=
    IsSelfAdjoint.smul (IsSelfAdjoint.all (T / 2)) (hrc_sa.map (Matrix.toEuclideanCLM (𝕜 := ℝ)))
  have hsplit : NormedSpace.exp (T • L) v = NormedSpace.exp B (NormedSpace.exp B v) := by
    conv_lhs => rw [(add_halves T).symm]
    exact ContinuousLinearMap.exp_add_smul_apply L (T / 2) (T / 2) v
  have hadj : ContinuousLinearMap.adjoint (NormedSpace.exp B) = NormedSpace.exp B := hB_sa.exp
  rw [hsplit, ← ContinuousLinearMap.adjoint_inner_right, hadj, real_inner_self_eq_norm_sq]
  refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
  rw [← ContinuousLinearMap.expEquiv_apply]; exact B.expEquiv.map_ne_zero_iff.mpr hv

/-- For every $T \in \mathbb{R}$, the $(1, 1)$-entry $(e^{T A} e_2)_2$ of the RC ladder propagator
is strictly positive. -/
theorem rcPropagatorEntry11_pos_of_time (T : ℝ) :
    0 < (NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (EuclideanSpace.single 1 1)).ofLp 1 := by
  let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h; simp [e₂] at h1
  have hpos := inner_exp_rcStateMatrix_pos T he₂_ne
  have hinner : ⟪NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix) e₂, e₂⟫_ℝ =
      (NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix) e₂).ofLp 1 := by
    simp [e₂, PiLp.inner_apply]
  rwa [hinner] at hpos

/-- Strict positivity of the terminal propagator entry $(e^{2 A} e_2)_2 > 0$ governing shooting
controllability of the RC ladder boundary value problem on $[0, 2]$. -/
theorem rcPropagatorEntry11_pos :
    0 < (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (EuclideanSpace.single 1 1)).ofLp 1 := rcPropagatorEntry11_pos_of_time 2

private lemma eq_smul_single_one_of_ofLp_zero_eq_zero {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : v.ofLp 0 = 0) : v = v.ofLp 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [hv0]

/-- **Homogeneous RC ladder BVP uniqueness**: any classical solution of the homogeneous system
$x'(t) = A x(t)$ on $[0, 2]$ satisfying boundary conditions $x_1(0) = 0$ and $x_2(2) = 0$ vanishes
identically on $[0, 2]$. -/
theorem eqOn_zero_of_rcHomogeneousBVP {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) 0 0 2 x)
    (hbc0 : (x 0).ofLp 0 = 0) (hbc2 : (x 2).ofLp 1 = 0) :
    ∀ t ∈ Icc 0 2, x t = 0 := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix
  have heq := (isLinearODESolutionOn_const_iff_eqOn_constMatrixIVPSolution rcStateMatrix
    (q := 0) continuous_zero zero_lt_two (x 0) x).mp ⟨hx, rfl⟩
  have hx2 : x 2 = NormedSpace.exp ((2 : ℝ) • L) (x 0) := by
    have h2 := heq ⟨zero_le_two, le_rfl⟩
    rwa [constMatrixIVPSolution_zero_forcing, sub_zero] at h2
  have hx0_decomp : x 0 = (x 0).ofLp 1 • EuclideanSpace.single 1 1 :=
    eq_smul_single_one_of_ofLp_zero_eq_zero hbc0
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hx2
  rw [hbc2, hx0_decomp, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1
  have hx0_one : (x 0).ofLp 1 = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_right rcPropagatorEntry11_pos.ne'
  have hx0 : x 0 = 0 := by rw [hx0_decomp, hx0_one, zero_smul]
  intro t ht; have hxt := heq ht
  rwa [constMatrixIVPSolution_zero_forcing, hx0, map_zero] at hxt

/-- Unique initial voltage $x_2(0) = \frac{1 - x^*_2(2)}{(e^{2 A} e_2)_2}$ on the second capacitor
steering the RC ladder network from $x_1(0) = 0$ to $x_2(2) = 1$ under $u(t) = 2 \sin(2t)$. -/
noncomputable def rcInitialVoltageX2 : ℝ :=
  (1 - (rcExactIVPSolution 2).ofLp 1) /
    (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (EuclideanSpace.single 1 1)).ofLp 1

/-- Definitional formula for `rcInitialVoltageX2`. -/
theorem rcInitialVoltageX2_def :
    rcInitialVoltageX2 = (1 - (rcExactIVPSolution 2).ofLp 1) /
      (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
        (EuclideanSpace.single 1 1)).ofLp 1 := rfl

/-- Exact solution of the RC ladder boundary value problem $x'(t) = A x(t) + q(t)$ on $[0, 2]$ with
boundary conditions $x_1(0) = 0$ and $x_2(2) = 1$. -/
noncomputable def rcExactBVPSolution (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  constMatrixIVPSolution rcStateMatrix rcForcing 0 (WithLp.toLp 2 ![0, rcInitialVoltageX2]) t

/-- Definitional formula for `rcExactBVPSolution`. -/
theorem rcExactBVPSolution_def (t : ℝ) :
    rcExactBVPSolution t = constMatrixIVPSolution rcStateMatrix rcForcing 0
      (WithLp.toLp 2 ![0, rcInitialVoltageX2]) t := rfl

/-- Superposition (shooting) decomposition
$x_{\mathrm{BVP}}(t) = x_2(0)\, e^{t A} e_2 + x_{\mathrm{IVP}}^*(t)$ of `rcExactBVPSolution`. -/
theorem rcExactBVPSolution_eq_smul_add_ivp (t : ℝ) :
    rcExactBVPSolution t =
      rcInitialVoltageX2 • NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
        (EuclideanSpace.single 1 1) + rcExactIVPSolution t := by
  have hinit : (WithLp.toLp 2 ![0, rcInitialVoltageX2] : EuclideanSpace ℝ (Fin 2)) =
      rcInitialVoltageX2 • EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp
  rw [rcExactBVPSolution, constMatrixIVPSolution_def, sub_zero, hinit, map_smul,
    ← rcExactIVPSolution_eq_exp_integral]

/-- Initial state vector $x(0) = (0, x_2(0))^T$ of `rcExactBVPSolution` at $t = 0$. -/
theorem rcExactBVPSolution_zero :
    rcExactBVPSolution 0 = WithLp.toLp 2 ![0, rcInitialVoltageX2] :=
  constMatrixIVPSolution_init rcStateMatrix rcForcing 0 (WithLp.toLp 2 ![0, rcInitialVoltageX2])

/-- Global two-sided derivative formula for `rcExactBVPSolution`. -/
theorem hasDerivAt_rcExactBVPSolution (t : ℝ) :
    HasDerivAt rcExactBVPSolution
      (rcStateMatrix.toEuclideanLin (rcExactBVPSolution t) + rcForcing t) t :=
  hasDerivAt_constMatrixIVPSolution rcStateMatrix continuous_rcForcing 0
    (WithLp.toLp 2 ![0, rcInitialVoltageX2]) t

/-- Global $C^1$ regularity of `rcExactBVPSolution`. -/
theorem contDiff_rcExactBVPSolution : ContDiff ℝ 1 rcExactBVPSolution :=
  contDiff_constMatrixIVPSolution rcStateMatrix continuous_rcForcing 0
    (WithLp.toLp 2 ![0, rcInitialVoltageX2])

/-- `rcExactBVPSolution` is a classical $C^1$ solution of the RC ladder ODE on $[0, 2]$. -/
theorem isLinearODESolutionOn_rcExactBVPSolution :
    IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 rcExactBVPSolution :=
  isLinearODESolutionOn_constMatrixIVPSolution rcStateMatrix continuous_rcForcing zero_lt_two
    (WithLp.toLp 2 ![0, rcInitialVoltageX2])

/-- Left boundary condition $x_1(0) = 0$ of `rcExactBVPSolution`. -/
@[simp, grind =] theorem rcExactBVPSolution_bc_left : (rcExactBVPSolution 0).ofLp 0 = 0 := by
  rw [rcExactBVPSolution_zero]; rfl

/-- Initial second-capacitor voltage $x_2(0)$ of `rcExactBVPSolution`. -/
@[simp, grind =] theorem rcExactBVPSolution_init_x2 :
    (rcExactBVPSolution 0).ofLp 1 = rcInitialVoltageX2 := by
  rw [rcExactBVPSolution_zero]; rfl

/-- Right boundary condition $x_2(2) = 1$ of `rcExactBVPSolution`. -/
@[simp, grind =] theorem rcExactBVPSolution_bc_right : (rcExactBVPSolution 2).ofLp 1 = 1 := by
  rw [rcExactBVPSolution_eq_smul_add_ivp, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, rcInitialVoltageX2, div_mul_cancel₀ _ rcPropagatorEntry11_pos.ne',
    sub_add_cancel]

/-- The $L^2$ residual error of `rcExactBVPSolution` on $[0, 2]$ vanishes identically. -/
@[simp, grind =] theorem residualError_rcExactBVPSolution :
    residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 rcExactBVPSolution = 0 :=
  residualError_constMatrixIVPSolution_eq_zero rcStateMatrix continuous_rcForcing zero_lt_two
    (WithLp.toLp 2 ![0, rcInitialVoltageX2])

/-- **Uniqueness of the RC ladder BVP on $[0, 2]$**: any classical solution $x$ of
$x'(t) = A x(t) + q(t)$ on $[0, 2]$ satisfying $x_1(0) = 0$ and $x_2(2) = 1$ agrees pointwise with
`rcExactBVPSolution` across $[0, 2]$. -/
theorem eqOn_rcExactBVPSolution_of_bvp {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 x)
    (hbc0 : (x 0).ofLp 0 = 0) (hbc2 : (x 2).ofLp 1 = 1) :
    EqOn x rcExactBVPSolution (Icc 0 2) := by
  have hsub := isLinearODESolutionOn_sub hx isLinearODESolutionOn_rcExactBVPSolution
  exact fun t ht ↦ sub_eq_zero.mp
    (eqOn_zero_of_rcHomogeneousBVP hsub (by simp [hbc0]) (by simp [hbc2]) t ht)

/-- **Uniqueness of the initial capacitor voltage $x_2(0)$**: any classical solution $x$ of the RC
ladder ODE on $[0, 2]$ with $x_1(0) = 0$ and $x_2(2) = 1$ has $x_2(0)$ equal to
`rcInitialVoltageX2`. -/
theorem rcInitialVoltageX2_eq_of_bvp {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 x)
    (hbc0 : (x 0).ofLp 0 = 0) (hbc2 : (x 2).ofLp 1 = 1) :
    (x 0).ofLp 1 = rcInitialVoltageX2 := by
  rw [eqOn_rcExactBVPSolution_of_bvp hx hbc0 hbc2 ⟨le_rfl, zero_le_two⟩, rcExactBVPSolution_init_x2]

/-- **Unique characterization of the RC ladder BVP on $[0, 2]$**: a trajectory $x$ solves
$x'(t) = A x(t) + q(t)$ on $[0, 2]$ with boundary conditions $x_1(0) = 0$ and $x_2(2) = 1$ if and
only if $x$ agrees pointwise with `rcExactBVPSolution` on $[0, 2]$. -/
theorem isLinearODESolutionOn_rcBVP_iff_eqOn (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsLinearODESolutionOn (fun _ ↦ rcStateMatrix) rcForcing 0 2 x ∧
      (x 0).ofLp 0 = 0 ∧ (x 2).ofLp 1 = 1) ↔
      EqOn x rcExactBVPSolution (Icc 0 2) := by
  refine ⟨fun ⟨hx, hbc0, hbc2⟩ ↦ eqOn_rcExactBVPSolution_of_bvp hx hbc0 hbc2, fun heq ↦ ?_⟩
  have hu := isLinearODESolutionOn_rcExactBVPSolution
  exact ⟨⟨hu.1.congr heq, fun t ht ↦ by rw [derivWithin_congr heq (heq ht), hu.2 t ht, heq ht]⟩,
    by rw [heq ⟨le_rfl, zero_le_two⟩, rcExactBVPSolution_bc_left],
    by rw [heq ⟨zero_le_two, le_rfl⟩, rcExactBVPSolution_bc_right]⟩

/-- **Dissipative propagator contraction**: because `-rcStateMatrix` is symmetric positive
definite, the RC ladder semigroup $e^{t A}$ is a Euclidean contraction ($\|e^{t A} v\| \le \|v\|$)
for all $t \ge 0$ and $v \in \mathbb{R}^2$. -/
theorem norm_exp_smul_rcStateMatrix_le_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix) v‖ ≤ ‖v‖ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ NormedSpace.exp (r • L) v
  have hL_in : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪L u, u⟫_ℝ = -((u.ofLp 0 - u.ofLp 1) ^ 2 + (u.ofLp 0) ^ 2) := fun u ↦ by
    change ⟪L (WithLp.toLp 2 u.ofLp), u⟫_ℝ = _
    simp only [L, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, rcStateMatrix_zero_zero, rcStateMatrix_zero_one,
      rcStateMatrix_one_zero, rcStateMatrix_one_one]; ring
  have hw_d : ∀ r : ℝ, HasDerivAt w (L (w r)) r := fun r ↦
    ((hasDerivAt_exp_smul_const' L r).clm_apply (hasDerivAt_const r v)).congr_deriv (by simp [w])
  have hw_c : Continuous w := (differentiable_exp_smul_const ℝ L).continuous.clm_apply
    continuous_const
  have hg'_c : Continuous fun r ↦ ⟪w r, L (w r)⟫_ℝ + ⟪L (w r), w r⟫_ℝ :=
    (hw_c.inner (L.continuous.comp hw_c)).add ((L.continuous.comp hw_c).inner hw_c)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ (hw_d r).inner ℝ (hw_d r)) (hg'_c.intervalIntegrable 0 t)
  have hle : ∫ r in (0 : ℝ)..t, (⟪w r, L (w r)⟫_ℝ + ⟪L (w r), w r⟫_ℝ) ≤ 0 :=
    (intervalIntegral.integral_mono_on ht (hg'_c.intervalIntegrable 0 t) intervalIntegrable_const
      fun r _ ↦ by
        rw [real_inner_comm (L (w r)), hL_in (w r)]
        nlinarith [sq_nonneg ((w r).ofLp 0 - (w r).ofLp 1), sq_nonneg ((w r).ofLp 0)]).trans_eq
      intervalIntegral.integral_zero
  have hw0 : w 0 = v := by
    dsimp only [w]
    rw [zero_smul ℝ L, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  rw [hftc, hw0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hle
  nlinarith [norm_nonneg (w t), norm_nonneg v]

private lemma forwardError_rcExactBVPSolution_eq {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2)) {t : ℝ} (ht : t ∈ Icc 0 2) :
    forwardError rcExactBVPSolution xApprox t =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
        (forwardError rcExactBVPSolution xApprox 0) -
      NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
        (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
          (odeResidual (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox s)) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix
  let e := forwardError rcExactBVPSolution xApprox
  let δ := odeResidual (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox
  let E : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ NormedSpace.exp ((-s) • L)
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ E s (e s)
  have hE_c : Continuous E := (differentiable_exp_smul_const ℝ L).continuous.comp continuous_neg
  have he_cd : ContDiffOn ℝ 1 e (Icc 0 2) := by
    rw [show e = rcExactBVPSolution - xApprox from
      funext fun s ↦ forwardError_def rcExactBVPSolution xApprox s]
    exact contDiff_rcExactBVPSolution.contDiffOn.sub hxApprox
  have hδ_c : ContinuousOn δ (Icc 0 2) :=
    continuousOn_odeResidual continuousOn_const continuous_rcForcing.continuousOn hxApprox
  have hF0 : F 0 = e 0 := by
    dsimp only [F, E]
    rw [neg_zero, zero_smul ℝ L, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply]
  have hFt : F t = e 0 - ∫ s in (0 : ℝ)..t, E s (δ s) := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hF0, intervalIntegral.integral_same, sub_zero]
    · have hsub : Icc 0 t ⊆ Icc 0 2 := Icc_subset_Icc_right ht.2
      have hF_d : ∀ s ∈ Ioo 0 t, HasDerivAt F (-E s (δ s)) s := fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 2 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have he_d : HasDerivAt e (L (e s) - δ s) s := by
          have hd := ((he_cd.differentiableOn one_ne_zero s hs_Icc).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
          rwa [derivWithin_forwardError_eq zero_lt_two isLinearODESolutionOn_rcExactBVPSolution
            hxApprox hs_Icc, ← DFunLike.congr_fun
              (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin rcStateMatrix) (e s)] at hd
        have hE_eq : E = fun u : ℝ ↦ NormedSpace.exp (u • (-L)) :=
          funext fun u ↦ congrArg NormedSpace.exp ((neg_smul u L).trans (smul_neg u L).symm)
        have hE_d : HasDerivAt E (E s * (-L)) s :=
          (hE_eq ▸ hasDerivAt_exp_smul_const (-L) s).congr_deriv
            (congrArg (· * (-L)) (congrFun hE_eq s).symm)
        exact (hE_d.clm_apply he_d).congr_deriv
          (by simp only [mul_apply_eq_comp, neg_apply, map_neg, map_sub]; abel)
      have hftc : ∫ s in (0 : ℝ)..t, -E s (δ s) = F t - F 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
          (hE_c.continuousOn.clm_apply (he_cd.continuousOn.mono hsub)) hF_d
          (((hE_c.continuousOn.clm_apply hδ_c).neg.mono hsub).intervalIntegrable_of_Icc ht_pos.le)
      rw [intervalIntegral.integral_neg, hF0] at hftc
      exact (sub_eq_iff_eq_add.mp hftc.symm).trans (by abel)
  simpa only [F, E, e, δ, L, map_sub, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply] using congrArg (fun v ↦ NormedSpace.exp (t • L) v) hFt

private lemma forwardError_rcExactBVPSolution_zero_eq_smul
    {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)} (hbc0 : (xApprox 0).ofLp 0 = 0) :
    forwardError rcExactBVPSolution xApprox 0 =
      (rcInitialVoltageX2 - (xApprox 0).ofLp 1) • EuclideanSpace.single 1 1 := by
  have he0 : (forwardError rcExactBVPSolution xApprox 0).ofLp 0 = 0 := by
    rw [forwardError_def, WithLp.ofLp_sub, Pi.sub_apply, rcExactBVPSolution_bc_left, hbc0, sub_zero]
  rw [eq_smul_single_one_of_ofLp_zero_eq_zero he0, forwardError_def, WithLp.ofLp_sub, Pi.sub_apply,
    rcExactBVPSolution_init_x2]

/-- **Exact initial-voltage defect identity**: for any $C^1$ trajectory `xApprox` on $[0, 2]$
satisfying $\widetilde{x}_1(0) = 0$ and $\widetilde{x}_2(2) = 1$, the initial voltage error
$x_2(0) - \widetilde{x}_2(0)$ equals $(e^{2 A} \int_0^2 e^{-s A} \delta(s)\,ds)_2 /
(e^{2 A} e_2)_2$. -/
theorem rcInitialVoltageX2_sub_eq_div {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2))
    (hbc0 : (xApprox 0).ofLp 0 = 0) (hbc2 : (xApprox 2).ofLp 1 = 1) :
    rcInitialVoltageX2 - (xApprox 0).ofLp 1 =
      (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
        (∫ s in (0 : ℝ)..2, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
          (odeResidual (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox s))).ofLp 1 /
        (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
          (EuclideanSpace.single 1 1)).ofLp 1 := by
  have he2 := forwardError_rcExactBVPSolution_eq hxApprox ⟨zero_le_two, le_rfl⟩
  rw [forwardError_rcExactBVPSolution_zero_eq_smul hbc0, map_smul] at he2
  have he2_one : (forwardError rcExactBVPSolution xApprox 2).ofLp 1 = 0 := by
    rw [forwardError_def, WithLp.ofLp_sub, Pi.sub_apply, rcExactBVPSolution_bc_right, hbc2,
      sub_self]
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) he2
  rw [he2_one, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hcoord
  exact eq_div_of_mul_eq rcPropagatorEntry11_pos.ne' (sub_eq_zero.mp hcoord.symm)

private lemma norm_exp_integral_odeResidual_le {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2)) {t : ℝ} (ht : t ∈ Icc 0 2) :
    ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
        (odeResidual (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox s))‖ ≤
      Real.sqrt 2 * residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix
  let δ := odeResidual (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox
  have hsub : Icc 0 t ⊆ Icc 0 2 := Icc_subset_Icc_right ht.2
  have hδ_c : ContinuousOn δ (Icc 0 2) :=
    continuousOn_odeResidual continuousOn_const continuous_rcForcing.continuousOn hxApprox
  have hexp_c : Continuous fun u : ℝ ↦ NormedSpace.exp (u • L) :=
    (differentiable_exp_smul_const ℝ L).continuous
  have hf_int : IntervalIntegrable (fun s ↦ NormedSpace.exp ((-s) • L) (δ s)) volume 0 t :=
    (((hexp_c.comp continuous_neg).continuousOn.clm_apply hδ_c).mono hsub
      ).intervalIntegrable_of_Icc ht.1
  have hg_c : ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • L) (δ s)) (Icc 0 t) :=
    ((hexp_c.comp (continuous_const.sub continuous_id)).continuousOn).clm_apply (hδ_c.mono hsub)
  have hint_0t : IntervalIntegrable (fun s ↦ ‖δ s‖) volume 0 t :=
    (hδ_c.norm.mono hsub).intervalIntegrable_of_Icc ht.1
  have hint_t2 : IntervalIntegrable (fun s ↦ ‖δ s‖) volume t 2 :=
    (hδ_c.norm.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
  have hint_02 : IntervalIntegrable (fun s ↦ ‖δ s‖) volume 0 2 :=
    hδ_c.norm.intervalIntegrable_of_Icc zero_le_two
  have hint_sq : IntervalIntegrable (fun s ↦ ‖δ s‖ ^ 2) volume 0 2 :=
    (hδ_c.norm.pow 2).intervalIntegrable_of_Icc zero_le_two
  rw [← (NormedSpace.exp (t • L)).intervalIntegral_comp_comm hf_int,
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]]
  have hstep1 : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • L) (δ s)‖ ≤
      ∫ s in (0 : ℝ)..2, ‖δ s‖ := by
    refine ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 (hg_c.norm.intervalIntegrable_of_Icc ht.1) hint_0t
        fun s hs ↦ norm_exp_smul_rcStateMatrix_le_of_nonneg (sub_nonneg.mpr hs.2) (δ s))).trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0t hint_t2]
    linarith [intervalIntegral.integral_nonneg (μ := volume) ht.2 fun s _ ↦ norm_nonneg (δ s)]
  set I := ∫ s in (0 : ℝ)..2, ‖δ s‖; set J := ∫ s in (0 : ℝ)..2, ‖δ s‖ ^ 2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_two fun s _ ↦ norm_nonneg (δ s)
  have hcs_sq : I ^ 2 ≤ 2 * J := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..2, (2 * ‖δ s‖ - I) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_two fun _ _ ↦ sq_nonneg _
    have hexp : ∫ s in (0 : ℝ)..2, (2 * ‖δ s‖ - I) ^ 2 = 2 * (2 * J - I ^ 2) := by
      rw [intervalIntegral.integral_congr (g := fun s ↦ (4 * ‖δ s‖ ^ 2 - (4 * I) * ‖δ s‖) + I ^ 2)
        (fun _ _ ↦ by ring), intervalIntegral.integral_add ((hint_sq.const_mul 4).sub
          (hint_02.const_mul (4 * I))) intervalIntegrable_const, intervalIntegral.integral_sub
          (hint_sq.const_mul 4) (hint_02.const_mul (4 * I)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [I, J]; ring
    linarith
  rw [residualError_def, residualErrorSq_eq_integral_norm_sq, ← Real.sqrt_mul zero_le_two]
  exact hstep1.trans ((Real.sqrt_sq hI).symm ▸ Real.sqrt_le_sqrt hcs_sq)

/-- Explicit positive stability constant $C_{\mathrm{init}} = \frac{\sqrt{2}}{(e^{2 A} e_2)_2}$
controlling $|\widetilde{x}_2(0) - x_2(0)|$ by the $L^2$ residual error on $[0, 2]$. -/
noncomputable def rcBVPInitErrorConst : ℝ :=
  Real.sqrt 2 / (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
    (EuclideanSpace.single 1 1)).ofLp 1

/-- Definitional formula for `rcBVPInitErrorConst`. -/
theorem rcBVPInitErrorConst_def : rcBVPInitErrorConst = Real.sqrt 2 /
    (NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (EuclideanSpace.single 1 1)).ofLp 1 := rfl

/-- Strict positivity of the initial-voltage stability constant `rcBVPInitErrorConst`. -/
theorem rcBVPInitErrorConst_pos : 0 < rcBVPInitErrorConst :=
  div_pos (Real.sqrt_pos.mpr zero_lt_two) rcPropagatorEntry11_pos

/-- **Quantitative initial-voltage stability bound**: for any $C^1$ trajectory `xApprox` on $[0, 2]$
satisfying $\widetilde{x}_1(0) = 0$ and $\widetilde{x}_2(2) = 1$,
$|\widetilde{x}_2(0) - x_2(0)| \le C_{\mathrm{init}} \cdot \mathrm{residualError}$. -/
theorem abs_sub_rcInitialVoltageX2_le_of_residualError {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2))
    (hbc0 : (xApprox 0).ofLp 0 = 0) (hbc2 : (xApprox 2).ofLp 1 = 1) :
    |(xApprox 0).ofLp 1 - rcInitialVoltageX2| ≤
      rcBVPInitErrorConst * residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox := by
  let w := NormedSpace.exp ((2 : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
    (∫ s in (0 : ℝ)..2, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) rcStateMatrix)
      (odeResidual (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox s))
  rw [abs_sub_comm, rcInitialVoltageX2_sub_eq_div hxApprox hbc0 hbc2, abs_div,
    abs_of_pos rcPropagatorEntry11_pos, rcBVPInitErrorConst_def, div_mul_eq_mul_div]
  have hcoord : |w.ofLp 1| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
  exact div_le_div_of_nonneg_right
    (hcoord.trans (norm_exp_integral_odeResidual_le hxApprox ⟨zero_le_two, le_rfl⟩))
    rcPropagatorEntry11_pos.le

/-- **Pointwise forward-error stability bound for the RC ladder BVP**: for any $C^1$ trajectory
`xApprox` on $[0, 2]$ satisfying $\widetilde{x}_1(0) = 0$ and $\widetilde{x}_2(2) = 1$,
$\|x_{\mathrm{BVP}}(t) - \widetilde{x}(t)\| \le (C_{\mathrm{init}} + \sqrt{2}) \cdot
\mathrm{residualError}$ for every $t \in [0, 2]$. -/
theorem norm_forwardError_rcExactBVPSolution_le {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2))
    (hbc0 : (xApprox 0).ofLp 0 = 0) (hbc2 : (xApprox 2).ofLp 1 = 1) {t : ℝ} (ht : t ∈ Icc 0 2) :
    ‖forwardError rcExactBVPSolution xApprox t‖ ≤
      (rcBVPInitErrorConst + Real.sqrt 2) *
        residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox := by
  have h0_norm : ‖forwardError rcExactBVPSolution xApprox 0‖ =
      |(xApprox 0).ofLp 1 - rcInitialVoltageX2| := by
    rw [forwardError_rcExactBVPSolution_zero_eq_smul hbc0, norm_smul, PiLp.norm_single,
      Real.norm_eq_abs, norm_one, mul_one, abs_sub_comm]
  rw [forwardError_rcExactBVPSolution_eq hxApprox ht, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_exp_smul_rcStateMatrix_le_of_nonneg ht.1 _).trans
    (h0_norm.le.trans (abs_sub_rcInitialVoltageX2_le_of_residualError hxApprox hbc0 hbc2)))
    (norm_exp_integral_odeResidual_le hxApprox ht))

/-- Explicit positive $L^2$ global-error stability constant
$C_{\mathrm{glob}} = \sqrt{2}\,(C_{\mathrm{init}} + \sqrt{2})$ for the RC ladder BVP on $[0, 2]$. -/
noncomputable def rcBVPGlobalErrorConst : ℝ := Real.sqrt 2 * (rcBVPInitErrorConst + Real.sqrt 2)

/-- Definitional formula for `rcBVPGlobalErrorConst`. -/
theorem rcBVPGlobalErrorConst_def :
    rcBVPGlobalErrorConst = Real.sqrt 2 * (rcBVPInitErrorConst + Real.sqrt 2) := rfl

/-- Strict positivity of the $L^2$ global-error stability constant `rcBVPGlobalErrorConst`. -/
theorem rcBVPGlobalErrorConst_pos : 0 < rcBVPGlobalErrorConst :=
  mul_pos (Real.sqrt_pos.mpr zero_lt_two)
    (add_pos rcBVPInitErrorConst_pos (Real.sqrt_pos.mpr zero_lt_two))

/-- **Quantitative $L^2$ global-error stability bound for the RC ladder BVP**: for any $C^1$
trajectory `xApprox` on $[0, 2]$ satisfying $\widetilde{x}_1(0) = 0$ and $\widetilde{x}_2(2) = 1$,
`globalError 0 2 rcExactBVPSolution xApprox ≤ rcBVPGlobalErrorConst * residualError`. -/
theorem globalError_rcExactBVPSolution_le_of_residualError {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2))
    (hbc0 : (xApprox 0).ofLp 0 = 0) (hbc2 : (xApprox 2).ofLp 1 = 1) :
    globalError 0 2 rcExactBVPSolution xApprox ≤
      rcBVPGlobalErrorConst * residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox := by
  set R := residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox
  have hR : 0 ≤ R := residualError_nonneg (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox
  have hint_err :
      IntervalIntegrable (fun t ↦ ‖forwardError rcExactBVPSolution xApprox t‖ ^ 2) volume 0 2 := by
    rw [funext fun s ↦ forwardError_def rcExactBVPSolution xApprox s]
    exact ((contDiff_rcExactBVPSolution.continuous.continuousOn.sub
      hxApprox.continuousOn).norm.pow 2).intervalIntegrable_of_Icc zero_le_two
  have hsq : globalErrorSq 0 2 rcExactBVPSolution xApprox ≤ (rcBVPGlobalErrorConst * R) ^ 2 := by
    rw [globalErrorSq_eq_integral_norm_sq]
    refine (intervalIntegral.integral_mono_on zero_le_two hint_err intervalIntegrable_const
      fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _)
        (norm_forwardError_rcExactBVPSolution_le hxApprox hbc0 hbc2 ht) 2).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp only [rcBVPGlobalErrorConst_def, mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [globalError_def]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg rcBVPGlobalErrorConst_pos.le hR, hsq⟩

/-- Vanishing $L^2$ residual error for a $C^1$ trajectory on $[0, 2]$ satisfying
$\widetilde{x}_1(0) = 0$ and $\widetilde{x}_2(2) = 1$ forces exact recovery of both
`rcInitialVoltageX2` and zero $L^2$ global error. -/
theorem rcInitialVoltageX2_and_globalError_eq_zero_of_residualError_eq_zero
    {xApprox : ℝ → EuclideanSpace ℝ (Fin 2)} (hxApprox : ContDiffOn ℝ 1 xApprox (Icc 0 2))
    (hbc0 : (xApprox 0).ofLp 0 = 0) (hbc2 : (xApprox 2).ofLp 1 = 1)
    (hres : residualError (fun _ ↦ rcStateMatrix) rcForcing 0 2 xApprox = 0) :
    (xApprox 0).ofLp 1 = rcInitialVoltageX2 ∧ globalError 0 2 rcExactBVPSolution xApprox = 0 := by
  have hinit := abs_sub_rcInitialVoltageX2_le_of_residualError hxApprox hbc0 hbc2
  have hglob := globalError_rcExactBVPSolution_le_of_residualError hxApprox hbc0 hbc2
  rw [hres, mul_zero] at hinit hglob
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hinit),
    le_antisymm hglob (globalError_nonneg 0 2 rcExactBVPSolution xApprox)⟩

end ExactBVP

/-! ### 4. Uniform Strict Interval Subdivisions -/

section UniformSubdivision

/-- Uniform $(m + 1)$-node mesh $t_k = a + \frac{k}{m}(b - a)$ subdividing $[a, b]$ into $m$ equal
cells. -/
noncomputable def uniformSubdivision (a b : ℝ) (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  a + (k.val : ℝ) / (m : ℝ) * (b - a)

/-- Definitional formula for `uniformSubdivision`. -/
theorem uniformSubdivision_def (a b : ℝ) (m : ℕ) (k : Fin (m + 1)) :
    uniformSubdivision a b m k = a + (k.val : ℝ) / (m : ℝ) * (b - a) := rfl

@[simp, grind =] theorem uniformSubdivision_zero (a b : ℝ) (m : ℕ) :
    uniformSubdivision a b m 0 = a := by simp [uniformSubdivision]

@[simp, grind =] theorem uniformSubdivision_last {a b : ℝ} {m : ℕ} (hm : 0 < m) :
    uniformSubdivision a b m (Fin.last m) = b := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [uniformSubdivision, div_self hm']

/-- Constant cell width $t_{i + 1} - t_i = \frac{b - a}{m}$ of `uniformSubdivision`. -/
theorem uniformSubdivision_succ_sub_castSucc (a b : ℝ) {m : ℕ} (i : Fin m) :
    uniformSubdivision a b m i.succ - uniformSubdivision a b m i.castSucc = (b - a) / (m : ℝ) := by
  simp only [uniformSubdivision, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring

/-- Strict monotonicity of `uniformSubdivision a b m` when $a < b$ and $0 < m$. -/
theorem strictMono_uniformSubdivision {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 0 < m) :
    StrictMono (uniformSubdivision a b m) := fun _ _ hij ↦ by
  dsimp only [uniformSubdivision]
  linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) (Nat.cast_pos.mpr hm)) (sub_pos.mpr hab)]

/-- Monotonicity of `uniformSubdivision a b m` when $a \le b$. -/
theorem monotone_uniformSubdivision {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Monotone (uniformSubdivision a b m) := fun _ _ hij ↦ by
  dsimp only [uniformSubdivision]
  linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Fin.le_iff_val_le_val.mp hij)) (Nat.cast_nonneg m)) (sub_nonneg.mpr hab)]

/-- For $a < b$ and $0 < m$, `uniformSubdivision a b m` is a strict interval subdivision of
$[a, b]$. -/
theorem isStrictIntervalSubdivision_uniformSubdivision {a b : ℝ} {m : ℕ} (hab : a < b)
    (hm : 0 < m) : Order.IsStrictIntervalSubdivision (uniformSubdivision a b m) a b :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨strictMono_uniformSubdivision hab hm,
    uniformSubdivision_zero a b m, uniformSubdivision_last hm⟩

/-- For $a \le b$ and $0 < m$, `uniformSubdivision a b m` is an interval subdivision of
$[a, b]$. -/
theorem isIntervalSubdivision_uniformSubdivision {a b : ℝ} {m : ℕ} (hab : a ≤ b) (hm : 0 < m) :
    Order.IsIntervalSubdivision (uniformSubdivision a b m) a b :=
  Order.isIntervalSubdivision_iff.mpr ⟨monotone_uniformSubdivision hab m,
    uniformSubdivision_zero a b m, uniformSubdivision_last hm⟩

/-- Uniform $13$-node ($12$-cell) benchmark mesh subdividing $[0, 2]$ for the RC ladder IVP. -/
noncomputable def rcIVPUniformMesh : Fin 13 → ℝ := uniformSubdivision 0 2 12

/-- Definitional formula for `rcIVPUniformMesh`. -/
theorem rcIVPUniformMesh_def : rcIVPUniformMesh = uniformSubdivision 0 2 12 := rfl

/-- Closed-form node coordinate $t_k = k / 6$ of `rcIVPUniformMesh`. -/
theorem rcIVPUniformMesh_apply (k : Fin 13) : rcIVPUniformMesh k = (k.val : ℝ) / 6 := by
  simp only [rcIVPUniformMesh, uniformSubdivision_def]; ring

@[simp, grind =] theorem rcIVPUniformMesh_zero : rcIVPUniformMesh 0 = 0 :=
  uniformSubdivision_zero 0 2 12
@[simp, grind =] theorem rcIVPUniformMesh_last : rcIVPUniformMesh (Fin.last 12) = 2 :=
  uniformSubdivision_last (by decide)

/-- The $13$-node mesh `rcIVPUniformMesh` is a strict interval subdivision of $[0, 2]$. -/
theorem isStrictIntervalSubdivision_rcIVPUniformMesh :
    Order.IsStrictIntervalSubdivision rcIVPUniformMesh 0 2 :=
  isStrictIntervalSubdivision_uniformSubdivision zero_lt_two (by decide)

/-- Uniform $10$-node ($9$-cell) benchmark mesh subdividing $[0, 2]$ for the RC ladder BVP. -/
noncomputable def rcBVPUniformMesh : Fin 10 → ℝ := uniformSubdivision 0 2 9

/-- Definitional formula for `rcBVPUniformMesh`. -/
theorem rcBVPUniformMesh_def : rcBVPUniformMesh = uniformSubdivision 0 2 9 := rfl

/-- Closed-form node coordinate $t_k = 2 k / 9$ of `rcBVPUniformMesh`. -/
theorem rcBVPUniformMesh_apply (k : Fin 10) : rcBVPUniformMesh k = 2 * (k.val : ℝ) / 9 := by
  simp only [rcBVPUniformMesh, uniformSubdivision_def]; ring

@[simp, grind =] theorem rcBVPUniformMesh_zero : rcBVPUniformMesh 0 = 0 :=
  uniformSubdivision_zero 0 2 9
@[simp, grind =] theorem rcBVPUniformMesh_last : rcBVPUniformMesh (Fin.last 9) = 2 :=
  uniformSubdivision_last (by decide)

/-- The $10$-node mesh `rcBVPUniformMesh` is a strict interval subdivision of $[0, 2]$. -/
theorem isStrictIntervalSubdivision_rcBVPUniformMesh :
    Order.IsStrictIntervalSubdivision rcBVPUniformMesh 0 2 :=
  isStrictIntervalSubdivision_uniformSubdivision zero_lt_two (by decide)

end UniformSubdivision

end Papers.arxiv_1805_01085
