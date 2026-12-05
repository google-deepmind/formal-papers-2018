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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear Ordinary Differential Equation Defect, Error Analysis, and Exact IVP Flow

Classical $C^1$ solution theory, residual (defect) and forward/global $L^2$ error functionals,
Grönwall stability and uniqueness estimates, and constant-matrix variation-of-parameters solutions
for linear ordinary differential equation systems $x'(t) = A(t) x(t) + q(t)$ on $\mathbb{R}^n$,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1805_01085.IsLinearODESolutionOn` (`_def`,
  `isLinearODESolutionOn_iff`, `isLinearODESolutionOn_of_hasDerivAt`, `isLinearODESolutionOn_zero`,
  `isLinearODESolutionOn_homogeneous_add`, `isLinearODESolutionOn_homogeneous_smul`,
  `isLinearODESolutionOn_sub`): classical $C^1$ solutions and linear superposition on $[a, b]$.
- `Papers.arxiv_1805_01085.odeResidual`, `residualErrorSq`, `residualError`,
  `forwardError`, `globalErrorSq`, `globalError`: defect, forward error, and $L^2$ residual and
  global errors, with dot-product formulas, nonnegativity, continuity, and zero characterizations
  (`residualError_eq_zero_iff_isLinearODESolutionOn`, `globalError_eq_zero_iff_eqOn`).
- `Papers.arxiv_1805_01085.derivWithin_forwardError_eq`,
  `eqOn_zero_of_isLinearODESolutionOn_zero`, `eqOn_of_isLinearODESolutionOn_ivp`,
  `norm_forwardError_le_gronwall`, `globalError_le_of_residualError`: error-defect ODE, IVP
  uniqueness, and quantitative Grönwall pointwise and $L^2$ global-error bounds.
- `Papers.arxiv_1805_01085.constMatrixIVPSolution` (`_def`,
  `constMatrixIVPSolution_zero_init`, `constMatrixIVPSolution_init`,
  `constMatrixIVPSolution_eq_duhamel`, `hasDerivAt_constMatrixIVPSolution`,
  `isLinearODESolutionOn_constMatrixIVPSolution`,
  `isLinearODESolutionOn_const_iff_eqOn_constMatrixIVPSolution`): constant-matrix integrating-factor
  exact IVP solution and unique characterization.

## Source correspondence

Formalizes the linear ODE, defect, and exact-solution foundations of Wenqiang Yang, Wenyuan Wu,
and Robert M. Corless, *SHORT-MT: Optimal Solution of Linear Ordinary Differential Equations by
Conjugate Gradient Method*, `arXiv:1805.01085v2`:
- Section 1 (Eq. (1)): `IsLinearODESolutionOn` and linear superposition.
- Section 2.2 (Definition 1, Eqs. (2)–(3)): `odeResidual`, `residualError`, `forwardError`,
  `globalError`, vanishing characterizations, `derivWithin_forwardError_eq`, and
  `globalError_le_of_residualError`.
- Section 4.1: `constMatrixIVPSolution`, `constMatrixIVPSolution_zero_init`,
  `constMatrixIVPSolution_eq_duhamel`, and
  `isLinearODESolutionOn_const_iff_eqOn_constMatrixIVPSolution`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_1805_01085

/-! ### Linear ODE Systems on Closed Intervals -/

section LinearODE

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
  {q x x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}

/-- A curve `x : ℝ → EuclideanSpace ℝ (Fin n)` is a classical $C^1$ solution of the linear
ordinary differential equation system $x'(t) = A(t) x(t) + q(t)$ on $[a, b]$ if `x` is continuously
differentiable on $[a, b]$ and its derivative within $[a, b]$ equals $A(t) x(t) + q(t)$ at every
point of $[a, b]$. -/
def IsLinearODESolutionOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiffOn ℝ 1 x (Icc a b) ∧
    ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = (A t).toEuclideanLin (x t) + q t

/-- Definitional unfolding of `IsLinearODESolutionOn`. -/
theorem isLinearODESolutionOn_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsLinearODESolutionOn A q a b x =
      (ContDiffOn ℝ 1 x (Icc a b) ∧
        ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = (A t).toEuclideanLin (x t) + q t) := rfl

@[simp, grind =] theorem isLinearODESolutionOn_iff :
    IsLinearODESolutionOn A q a b x ↔
      ContDiffOn ℝ 1 x (Icc a b) ∧
        ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = (A t).toEuclideanLin (x t) + q t := Iff.rfl

/-- Every classical solution of $x'(t) = A(t) x(t) + q(t)$ on $[a, b]$ is $C^1$ on $[a, b]$. -/
theorem IsLinearODESolutionOn.contDiffOn (hx : IsLinearODESolutionOn A q a b x) :
    ContDiffOn ℝ 1 x (Icc a b) := hx.1

/-- Every classical solution of $x'(t) = A(t) x(t) + q(t)$ on $[a, b]$ is continuous there. -/
theorem IsLinearODESolutionOn.continuousOn (hx : IsLinearODESolutionOn A q a b x) :
    ContinuousOn x (Icc a b) := hx.1.continuousOn

/-- Pointwise differential equation within $[a, b]$ for `IsLinearODESolutionOn`. -/
theorem IsLinearODESolutionOn.derivWithin_eq (hx : IsLinearODESolutionOn A q a b x)
    {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin x (Icc a b) t = (A t).toEuclideanLin (x t) + q t := hx.2 t ht

/-- A $C^1$ curve on $[a, b]$ ($a < b$) having two-sided derivative $A(t) x(t) + q(t)$ at every
point of $[a, b]$ satisfies `IsLinearODESolutionOn A q a b x`. -/
theorem isLinearODESolutionOn_of_hasDerivAt (hab : a < b) (hx : ContDiffOn ℝ 1 x (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt x ((A t).toEuclideanLin (x t) + q t) t) :
    IsLinearODESolutionOn A q a b x :=
  ⟨hx, fun t ht ↦ (hderiv t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)⟩

/-- The zero curve solves the homogeneous linear system $x'(t) = A(t) x(t)$ on $[a, b]$. -/
theorem isLinearODESolutionOn_zero (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    IsLinearODESolutionOn A 0 a b 0 := by
  refine ⟨contDiffOn_const, fun t _ ↦ ?_⟩
  change derivWithin (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) (Icc a b) t = _; simp

/-- Sums of classical solutions of the homogeneous system $x'(t) = A(t) x(t)$ on $[a, b]$ remain
solutions of the homogeneous system. -/
theorem isLinearODESolutionOn_homogeneous_add (hx₁ : IsLinearODESolutionOn A 0 a b x₁)
    (hx₂ : IsLinearODESolutionOn A 0 a b x₂) :
    IsLinearODESolutionOn A 0 a b (x₁ + x₂) := by
  refine ⟨hx₁.1.add hx₂.1, fun t ht ↦ ?_⟩
  rw [derivWithin_add (hx₁.1.differentiableOn one_ne_zero t ht)
      (hx₂.1.differentiableOn one_ne_zero t ht),
    hx₁.2 t ht, hx₂.2 t ht, Pi.add_apply, map_add, Pi.zero_apply]
  abel

/-- Scalar multiples of classical solutions of the homogeneous system $x'(t) = A(t) x(t)$ on
$[a, b]$ remain solutions of the homogeneous system. -/
theorem isLinearODESolutionOn_homogeneous_smul (c : ℝ) (hx : IsLinearODESolutionOn A 0 a b x) :
    IsLinearODESolutionOn A 0 a b (c • x) := by
  refine ⟨hx.1.const_smul c, fun t ht ↦ ?_⟩
  rw [derivWithin_const_smul c (hx.1.differentiableOn one_ne_zero t ht),
    hx.2 t ht, Pi.smul_apply, map_smul, Pi.zero_apply, add_zero, add_zero]

/-- The difference of any two classical solutions of the same inhomogeneous system
$x'(t) = A(t) x(t) + q(t)$ on $[a, b]$ solves the homogeneous system $z'(t) = A(t) z(t)$ on
$[a, b]$. -/
theorem isLinearODESolutionOn_sub (hx₁ : IsLinearODESolutionOn A q a b x₁)
    (hx₂ : IsLinearODESolutionOn A q a b x₂) :
    IsLinearODESolutionOn A 0 a b (x₁ - x₂) := by
  refine ⟨hx₁.1.sub hx₂.1, fun t ht ↦ ?_⟩
  rw [derivWithin_sub (hx₁.1.differentiableOn one_ne_zero t ht)
      (hx₂.1.differentiableOn one_ne_zero t ht),
    hx₁.2 t ht, hx₂.2 t ht, Pi.sub_apply, map_sub, Pi.zero_apply, add_zero]
  abel

end LinearODE

/-! ### Residual (Defect), Residual Error, Forward Error, and Global Error -/

section ResidualAndError

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
  {q x xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}

private lemma toEuclideanCLM_apply_eq (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M v = M.toEuclideanLin v :=
  DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M) v

private lemma continuous_toEuclideanCLM :
    Continuous (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    ).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

/-- The ODE **residual** (or **defect**) $\delta(t) = \widetilde{x}'(t) - A(t) \widetilde{x}(t) -
q(t)$ of an approximate solution `xApprox` on $[a, b]$. -/
noncomputable def odeResidual (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ)
    (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  derivWithin xApprox (Icc a b) t - (A t).toEuclideanLin (xApprox t) - q t

/-- Definitional formula for `odeResidual`. -/
theorem odeResidual_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    odeResidual A q a b xApprox t =
      derivWithin xApprox (Icc a b) t - (A t).toEuclideanLin (xApprox t) - q t := rfl

/-- Squared $L^2$ **residual error** $\int_a^b \langle \delta(t), \delta(t) \rangle\,dt$ on
$[a, b]$. -/
noncomputable def residualErrorSq (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ)
    (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in a..b, ⟪odeResidual A q a b xApprox t, odeResidual A q a b xApprox t⟫_ℝ

/-- Definitional formula for `residualErrorSq`. -/
theorem residualErrorSq_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    residualErrorSq A q a b xApprox =
      ∫ t in a..b, ⟪odeResidual A q a b xApprox t, odeResidual A q a b xApprox t⟫_ℝ := rfl

/-- The $L^2$ **residual error** $\sqrt{\int_a^b \delta(t)^T \delta(t)\,dt}$ of an approximate
solution `xApprox` on $[a, b]$. -/
noncomputable def residualError (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ)
    (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (residualErrorSq A q a b xApprox)

/-- Definitional formula for `residualError`. -/
theorem residualError_def (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (q : ℝ → EuclideanSpace ℝ (Fin n))
    (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    residualError A q a b xApprox = Real.sqrt (residualErrorSq A q a b xApprox) := rfl

/-- Pointwise **forward error** $\Delta x(t) = x^*(t) - \widetilde{x}(t)$ between an exact
reference trajectory `xExact` and an approximate trajectory `xApprox`. -/
def forwardError (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  xExact t - xApprox t

/-- Definitional formula for `forwardError`. -/
theorem forwardError_def (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    forwardError xExact xApprox t = xExact t - xApprox t := rfl

@[simp, grind =]
theorem forwardError_self (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    forwardError x x t = 0 := sub_self (x t)

@[simp, grind =]
theorem forwardError_eq_zero_iff {t : ℝ} :
    forwardError xExact xApprox t = 0 ↔ xExact t = xApprox t := sub_eq_zero

/-- Squared $L^2$ **global error** $\int_a^b \langle \Delta x(t), \Delta x(t) \rangle\,dt$ on
$[a, b]$. -/
noncomputable def globalErrorSq (a b : ℝ) (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in a..b, ⟪forwardError xExact xApprox t, forwardError xExact xApprox t⟫_ℝ

/-- Definitional formula for `globalErrorSq`. -/
theorem globalErrorSq_def (a b : ℝ) (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalErrorSq a b xExact xApprox =
      ∫ t in a..b, ⟪forwardError xExact xApprox t, forwardError xExact xApprox t⟫_ℝ := rfl

/-- The $L^2$ **global error** $\sqrt{\int_a^b \Delta x(t)^T \Delta x(t)\,dt}$ between `xExact`
and `xApprox` on $[a, b]$. -/
noncomputable def globalError (a b : ℝ) (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (globalErrorSq a b xExact xApprox)

/-- Definitional formula for `globalError`. -/
theorem globalError_def (a b : ℝ) (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalError a b xExact xApprox = Real.sqrt (globalErrorSq a b xExact xApprox) := rfl

@[simp, grind =]
theorem globalErrorSq_self (a b : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalErrorSq a b x x = 0 := by simp [globalErrorSq]

@[simp, grind =]
theorem globalError_self (a b : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalError a b x x = 0 := by simp [globalError]

/-- Evaluation of `odeResidual` at a point $t \in [a, b]$ ($a < b$) where `xApprox` has two-sided
derivative `x'`. -/
theorem odeResidual_eq_of_hasDerivAt (hab : a < b) {x' : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : t ∈ Icc a b) (hderiv : HasDerivAt xApprox x' t) :
    odeResidual A q a b xApprox t = x' - (A t).toEuclideanLin (xApprox t) - q t := by
  rw [odeResidual, hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]

/-- The ODE residual vanishes identically on $[a, b]$ for any exact solution of the linear ODE. -/
theorem odeResidual_of_isLinearODESolutionOn (hx : IsLinearODESolutionOn A q a b x)
    {t : ℝ} (ht : t ∈ Icc a b) : odeResidual A q a b x t = 0 := by
  rw [odeResidual, hx.2 t ht]; abel

private lemma inner_self_eq_dotProduct_ofLp (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, v⟫_ℝ = WithLp.ofLp v ⬝ᵥ WithLp.ofLp v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

/-- Norm-square integral representation of `residualErrorSq`. -/
theorem residualErrorSq_eq_integral_norm_sq (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    residualErrorSq A q a b xApprox = ∫ t in a..b, ‖odeResidual A q a b xApprox t‖ ^ 2 := by
  simp only [residualErrorSq, real_inner_self_eq_norm_sq]

/-- Coordinate dot-product representation $\int_a^b \delta(t)^T \delta(t)\,dt$ of
`residualErrorSq`. -/
theorem residualErrorSq_eq_integral_dotProduct (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    residualErrorSq A q a b xApprox =
      ∫ t in a..b,
        WithLp.ofLp (odeResidual A q a b xApprox t) ⬝ᵥ
          WithLp.ofLp (odeResidual A q a b xApprox t) := by
  simp only [residualErrorSq, inner_self_eq_dotProduct_ofLp]

/-- Coordinate dot-product representation $\sqrt{\int_a^b \delta(t)^T \delta(t)\,dt}$ of
`residualError`. -/
theorem residualError_eq_sqrt_integral_dotProduct (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    residualError A q a b xApprox =
      Real.sqrt (∫ t in a..b,
        WithLp.ofLp (odeResidual A q a b xApprox t) ⬝ᵥ
          WithLp.ofLp (odeResidual A q a b xApprox t)) := by
  rw [residualError, residualErrorSq_eq_integral_dotProduct]

/-- Norm-square integral representation of `globalErrorSq`. -/
theorem globalErrorSq_eq_integral_norm_sq (a b : ℝ)
    (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalErrorSq a b xExact xApprox = ∫ t in a..b, ‖forwardError xExact xApprox t‖ ^ 2 := by
  simp only [globalErrorSq, real_inner_self_eq_norm_sq]

/-- Coordinate dot-product representation $\int_a^b \Delta x(t)^T \Delta x(t)\,dt$ of
`globalErrorSq`. -/
theorem globalErrorSq_eq_integral_dotProduct (a b : ℝ)
    (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalErrorSq a b xExact xApprox =
      ∫ t in a..b,
        WithLp.ofLp (forwardError xExact xApprox t) ⬝ᵥ
          WithLp.ofLp (forwardError xExact xApprox t) := by
  simp only [globalErrorSq, inner_self_eq_dotProduct_ofLp]

/-- Coordinate dot-product representation $\sqrt{\int_a^b \Delta x(t)^T \Delta x(t)\,dt}$ of
`globalError`. -/
theorem globalError_eq_sqrt_integral_dotProduct (a b : ℝ)
    (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    globalError a b xExact xApprox =
      Real.sqrt (∫ t in a..b,
        WithLp.ofLp (forwardError xExact xApprox t) ⬝ᵥ
          WithLp.ofLp (forwardError xExact xApprox t)) := by
  rw [globalError, globalErrorSq_eq_integral_dotProduct]

/-- Nonnegativity of the squared residual error when $a \le b$. -/
theorem residualErrorSq_nonneg (hab : a ≤ b) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ residualErrorSq A q a b xApprox :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ real_inner_self_nonneg

/-- Nonnegativity of `residualError`. -/
theorem residualError_nonneg (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ residualError A q a b xApprox := Real.sqrt_nonneg _

/-- Nonnegativity of the squared global error when $a \le b$. -/
theorem globalErrorSq_nonneg (hab : a ≤ b) (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ globalErrorSq a b xExact xApprox :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ real_inner_self_nonneg

/-- Nonnegativity of `globalError`. -/
theorem globalError_nonneg (a b : ℝ) (xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)) :
    0 ≤ globalError a b xExact xApprox := Real.sqrt_nonneg _

/-- Continuity of the ODE residual on $[a, b]$ when $A$ and $q$ are continuous on $[a, b]$ and
`xApprox` is $C^1$ on $[a, b]$. -/
theorem continuousOn_odeResidual (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx : ContDiffOn ℝ 1 xApprox (Icc a b)) :
    ContinuousOn (odeResidual A q a b xApprox) (Icc a b) := by
  have hderiv : ContinuousOn (derivWithin xApprox (Icc a b)) (Icc a b) := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hx.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    · rw [Icc_self]; exact continuousOn_singleton _ _
    · rw [Icc_eq_empty hba.not_ge]; exact continuousOn_empty _
  have hAx_eq : (fun t ↦ (A t).toEuclideanLin (xApprox t)) =
      fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A t) (xApprox t) :=
    funext fun t ↦ (toEuclideanCLM_apply_eq (A t) (xApprox t)).symm
  have hAx : ContinuousOn (fun t ↦ (A t).toEuclideanLin (xApprox t)) (Icc a b) := by
    rw [hAx_eq]
    exact (continuous_toEuclideanCLM.comp_continuousOn hA).clm_apply hx.continuousOn
  exact (hderiv.sub hAx).sub hq

private lemma eqOn_zero_of_continuousOn_nonneg_integral_eq_zero {g : ℝ → ℝ}
    (hab : a < b) (hg : ContinuousOn g (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hint0 : ∫ t in a..b, g t = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < g t₀ := lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg t₀ ht₀) (g t₀ / 2) (half_pos hpos)
  set u := max a (t₀ - δ / 2); set v := min b (t₀ + δ / 2)
  have hau : a ≤ u := le_max_left _ _; have hvb : v ≤ b := min_le_left _ _
  have huv : u < v :=
    lt_min (max_lt hab (by linarith [ht₀.2])) (max_lt (by linarith [ht₀.1]) (by linarith))
  have hsub_uv : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
  have hge_half : ∀ t ∈ Icc u v, g t₀ / 2 ≤ g t := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right a (t₀ - δ / 2)],
        by linarith [ht.2, min_le_right b (t₀ + δ / 2)]⟩
    have hlt := hball (hsub_uv ht) hdist
    rw [Real.dist_eq, abs_lt] at hlt; linarith [hlt.1]
  have hint_au : IntervalIntegrable g volume a u :=
    (hg.mono (Icc_subset_Icc_right (huv.le.trans hvb))).intervalIntegrable_of_Icc hau
  have hint_uv : IntervalIntegrable g volume u v :=
    (hg.mono hsub_uv).intervalIntegrable_of_Icc huv.le
  have hint_vb : IntervalIntegrable g volume v b :=
    (hg.mono (Icc_subset_Icc_left (hau.trans huv.le))).intervalIntegrable_of_Icc hvb
  have hsplit : ∫ t in a..b, g t =
      (∫ t in a..u, g t) + (∫ t in u..v, g t) + ∫ t in v..b, g t := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv,
      intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb]
  have h1 : 0 ≤ ∫ t in a..u, g t :=
    intervalIntegral.integral_nonneg hau fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (huv.le.trans hvb)⟩
  have h3 : 0 ≤ ∫ t in v..b, g t :=
    intervalIntegral.integral_nonneg hvb fun t ht ↦ hnn t ⟨(hau.trans huv.le).trans ht.1, ht.2⟩
  have h2 := intervalIntegral.integral_mono_on (f := fun _ ↦ g t₀ / 2) huv.le
    (intervalIntegrable_const (μ := volume)) hint_uv hge_half
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith [mul_pos (sub_pos.mpr huv) (half_pos hpos)]

/-- For $a < b$, continuous $A$ and $q$, and $C^1$ approximate trajectory `xApprox`, the $L^2$
residual error vanishes if and only if `xApprox` is an exact solution of the linear ODE on
$[a, b]$. -/
theorem residualError_eq_zero_iff_isLinearODESolutionOn (hab : a < b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx : ContDiffOn ℝ 1 xApprox (Icc a b)) :
    residualError A q a b xApprox = 0 ↔ IsLinearODESolutionOn A q a b xApprox := by
  constructor
  · intro h0
    rw [residualError, Real.sqrt_eq_zero (residualErrorSq_nonneg hab.le xApprox),
      residualErrorSq_eq_integral_norm_sq] at h0
    have hzero := eqOn_zero_of_continuousOn_nonneg_integral_eq_zero hab
      ((continuousOn_odeResidual hA hq hx).norm.pow 2) (fun _ _ ↦ sq_nonneg _) h0
    refine ⟨hx, fun t ht ↦ ?_⟩
    have hres0 : odeResidual A q a b xApprox t = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero t ht))
    rw [odeResidual, sub_eq_zero] at hres0
    rw [add_comm]; exact sub_eq_iff_eq_add.mp hres0
  · intro hsol
    have hcongr : residualErrorSq A q a b xApprox = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab.le] at ht; simp [odeResidual_of_isLinearODESolutionOn hsol ht]
    rw [residualError, hcongr]; simp

/-- For $a < b$ and continuous trajectories `xExact` and `xApprox` on $[a, b]$, the $L^2$ global
error vanishes if and only if `xExact` and `xApprox` agree pointwise on $[a, b]$. -/
theorem globalError_eq_zero_iff_eqOn (hab : a < b)
    (hxExact : ContinuousOn xExact (Icc a b)) (hxApprox : ContinuousOn xApprox (Icc a b)) :
    globalError a b xExact xApprox = 0 ↔ EqOn xExact xApprox (Icc a b) := by
  constructor
  · intro h0
    rw [globalError, Real.sqrt_eq_zero (globalErrorSq_nonneg hab.le xExact xApprox),
      globalErrorSq_eq_integral_norm_sq] at h0
    have hzero := eqOn_zero_of_continuousOn_nonneg_integral_eq_zero hab
      ((hxExact.sub hxApprox).norm.pow 2) (fun _ _ ↦ sq_nonneg _) h0
    exact fun t ht ↦ forwardError_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero t ht)))
  · intro heq
    have hcongr : globalErrorSq a b xExact xApprox = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hab.le] at ht; simp [forwardError, heq ht]
    rw [globalError, hcongr]; simp

end ResidualAndError

/-! ### Error-Defect ODE, Initial-Value Uniqueness, and Grönwall Global-Error Bounds -/

section ErrorDefectAndGronwall

variable {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
  {q x x₁ x₂ xExact xApprox : ℝ → EuclideanSpace ℝ (Fin n)} {a b M t : ℝ}

/-- **Error-defect differential equation**: on $[a, b]$ ($a < b$), the forward error
$\Delta x = x^* - \widetilde{x}$ between an exact solution $x^*$ and any $C^1$ approximation
$\widetilde{x}$ satisfies $(\Delta x)'(t) = A(t) \Delta x(t) - \delta(t)$. -/
theorem derivWithin_forwardError_eq (hab : a < b)
    (hxExact : IsLinearODESolutionOn A q a b xExact)
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc a b)) (ht : t ∈ Icc a b) :
    derivWithin (forwardError xExact xApprox) (Icc a b) t =
      (A t).toEuclideanLin (forwardError xExact xApprox t) - odeResidual A q a b xApprox t := by
  have hdExact := (hxExact.1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hdApprox := (hxApprox.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  change derivWithin (xExact - xApprox) (Icc a b) t = _
  rw [(hdExact.sub hdApprox).derivWithin (uniqueDiffOn_Icc hab t ht),
    hxExact.2 t ht, forwardError, odeResidual, map_sub]
  abel

private lemma integral_le_sqrt_sub_mul_sqrt_integral_sq {ψ : ℝ → ℝ} (hab : a ≤ b)
    (hψ : ContinuousOn ψ (Icc a b)) :
    ∫ s in a..b, ψ s ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, ψ s ^ 2) := by
  set I := ∫ s in a..b, ψ s; set J := ∫ s in a..b, ψ s ^ 2; set L := b - a
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hint1 : IntervalIntegrable ψ volume a b := hψ.intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun s ↦ ψ s ^ 2) volume a b :=
    (hψ.pow 2).intervalIntegrable_of_Icc hab
  have hsq_le : I ^ 2 ≤ L * J := by
    rcases hL.eq_or_lt with hL0 | hLpos
    · have hab_eq : a = b := by dsimp [L] at hL0; linarith
      subst hab_eq; simp [I, L]
    · have hnn : 0 ≤ ∫ s in a..b, (L * ψ s - I) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
      have hexp : ∫ s in a..b, (L * ψ s - I) ^ 2 = L * (L * J - I ^ 2) := by
        have hcongr : ∫ s in a..b, (L * ψ s - I) ^ 2 =
            ∫ s in a..b, ((L ^ 2 * ψ s ^ 2 - (2 * L * I) * ψ s) + I ^ 2) :=
          intervalIntegral.integral_congr fun s _ ↦ by ring
        rw [hcongr,
          intervalIntegral.integral_add
            ((hint2.const_mul (L ^ 2)).sub (hint1.const_mul (2 * L * I)))
            intervalIntegrable_const,
          intervalIntegral.integral_sub (hint2.const_mul (L ^ 2)) (hint1.const_mul (2 * L * I)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp [I, J, L]; ring
      rw [hexp] at hnn; nlinarith
  rcases le_total I 0 with hI | hI
  · exact hI.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · calc I = Real.sqrt (I ^ 2) := (Real.sqrt_sq hI).symm
      _ ≤ Real.sqrt (L * J) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt L * Real.sqrt J := Real.sqrt_mul hL J

private lemma norm_forwardError_le_add_integral_mul_exp (hab : a < b)
    (hA : ContinuousOn A (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hxExact : IsLinearODESolutionOn A q a b xExact)
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc a b)) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc a b, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A s)‖ ≤ M) (ht : t ∈ Icc a b) :
    ‖forwardError xExact xApprox t‖ ≤
      (‖forwardError xExact xApprox a‖ + ∫ s in a..b, ‖odeResidual A q a b xApprox s‖) *
        Real.exp (M * (t - a)) := by
  let e : ℝ → EuclideanSpace ℝ (Fin n) := forwardError xExact xApprox
  let δ : ℝ → EuclideanSpace ℝ (Fin n) := odeResidual A q a b xApprox
  have he_cd : ContDiffOn ℝ 1 e (Icc a b) := hxExact.1.sub hxApprox
  have he_cont : ContinuousOn e (Icc a b) := he_cd.continuousOn
  have hδ_cont : ContinuousOn δ (Icc a b) := continuousOn_odeResidual hA hq hxApprox
  have he'_cont : ContinuousOn (derivWithin e (Icc a b)) (Icc a b) :=
    he_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hint_bound : ∀ r ∈ Icc a b,
      ‖e r‖ ≤ (‖e a‖ + ∫ s in a..b, ‖δ s‖) + M * ∫ s in a..r, ‖e s‖ := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | har
    · simp only [intervalIntegral.integral_same, mul_zero, add_zero, le_add_iff_nonneg_right]
      exact intervalIntegral.integral_nonneg hab.le fun _ _ ↦ norm_nonneg _
    · have hsub_ar : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
      have hftc : ∫ s in a..r, derivWithin e (Icc a b) s = e r - e a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (he_cont.mono hsub_ar)
          (fun s hs ↦ ((he_cd.differentiableOn one_ne_zero s
            ⟨hs.1.le, hs.2.le.trans hr.2⟩).hasDerivWithinAt).hasDerivAt
              (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2)))
          ((he'_cont.mono hsub_ar).intervalIntegrable_of_Icc hr.1)
      have hnorm_er : ‖e r‖ ≤ ‖e a‖ + ∫ s in a..r, ‖derivWithin e (Icc a b) s‖ := by
        calc ‖e r‖ = ‖e a + (e r - e a)‖ := by rw [add_sub_cancel]
          _ ≤ ‖e a‖ + ‖e r - e a‖ := norm_add_le _ _
          _ = ‖e a‖ + ‖∫ s in a..r, derivWithin e (Icc a b) s‖ := by rw [hftc]
          _ ≤ ‖e a‖ + ∫ s in a..r, ‖derivWithin e (Icc a b) s‖ :=
              add_le_add_right (intervalIntegral.norm_integral_le_integral_norm hr.1) _
      have hint_e : IntervalIntegrable (fun s ↦ ‖e s‖) volume a r :=
        (he_cont.norm.mono hsub_ar).intervalIntegrable_of_Icc hr.1
      have hint_δ_ar : IntervalIntegrable (fun s ↦ ‖δ s‖) volume a r :=
        (hδ_cont.norm.mono hsub_ar).intervalIntegrable_of_Icc hr.1
      have hint_δ_rb : IntervalIntegrable (fun s ↦ ‖δ s‖) volume r b :=
        (hδ_cont.norm.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
      have hmono_ar : ∫ s in a..r, ‖derivWithin e (Icc a b) s‖ ≤
          M * (∫ s in a..r, ‖e s‖) + ∫ s in a..r, ‖δ s‖ := by
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hint_e.const_mul M) hint_δ_ar]
        refine intervalIntegral.integral_mono_on hr.1
          ((he'_cont.norm.mono hsub_ar).intervalIntegrable_of_Icc hr.1)
          ((hint_e.const_mul M).add hint_δ_ar) fun s hs ↦ ?_
        have hs_ab : s ∈ Icc a b := hsub_ar hs
        rw [derivWithin_forwardError_eq hab hxExact hxApprox hs_ab,
          ← toEuclideanCLM_apply_eq (A s) (e s)]
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A s) (e s) - δ s‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A s) (e s)‖ + ‖δ s‖ := norm_sub_le _ _
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A s)‖ * ‖e s‖ + ‖δ s‖ :=
              add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
          _ ≤ M * ‖e s‖ + ‖δ s‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hM s hs_ab) (norm_nonneg _)) le_rfl
      have hδ_le : ∫ s in a..r, ‖δ s‖ ≤ ∫ s in a..b, ‖δ s‖ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_δ_ar hint_δ_rb]
        linarith [intervalIntegral.integral_nonneg (μ := volume) hr.2 fun s _ ↦ norm_nonneg (δ s)]
      linarith
  exact TauCeti.le_mul_exp_of_le_add_mul_integral he_cont.norm hM0 hint_bound t ht

/-- **Pointwise Grönwall forward-error bound**: if `xExact` solves $x'(t) = A(t) x(t) + q(t)$ on
$[a, b]$ ($a < b$), `xApprox` is $C^1$ on $[a, b]$ with matching initial value
`xApprox a = xExact a`, and $\|A(t)\|_2 \le M$ ($M \ge 0$) on $[a, b]$, then
$\|\Delta x(t)\| \le \sqrt{b - a}\, e^{M(t - a)} \cdot \mathrm{residualError}$ for all
$t \in [a, b]$. -/
theorem norm_forwardError_le_gronwall (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hxExact : IsLinearODESolutionOn A q a b xExact)
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc a b)) (hinit : xApprox a = xExact a) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc a b, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A s)‖ ≤ M) (ht : t ∈ Icc a b) :
    ‖forwardError xExact xApprox t‖ ≤
      Real.sqrt (b - a) * Real.exp (M * (t - a)) * residualError A q a b xApprox := by
  have h1 := norm_forwardError_le_add_integral_mul_exp hab hA hq hxExact hxApprox hM0 hM ht
  have hea : ‖forwardError xExact xApprox a‖ = 0 := by simp [forwardError, hinit]
  have hcs := integral_le_sqrt_sub_mul_sqrt_integral_sq hab.le
    (continuousOn_odeResidual hA hq hxApprox).norm
  rw [← residualErrorSq_eq_integral_norm_sq, ← residualError] at hcs
  rw [hea, zero_add] at h1
  calc ‖forwardError xExact xApprox t‖
      ≤ (∫ s in a..b, ‖odeResidual A q a b xApprox s‖) * Real.exp (M * (t - a)) := h1
    _ ≤ (Real.sqrt (b - a) * residualError A q a b xApprox) * Real.exp (M * (t - a)) :=
        mul_le_mul_of_nonneg_right hcs (Real.exp_nonneg _)
    _ = Real.sqrt (b - a) * Real.exp (M * (t - a)) * residualError A q a b xApprox := by ring

/-- **Quantitative $L^2$ global-error bound from residual error**: under matching initial values
`xApprox a = xExact a` and operator norm bound $\|A(t)\|_2 \le M$ ($M \ge 0$) on $[a, b]$
($a < b$), the $L^2$ global error is bounded by
$(b - a) e^{M(b - a)} \cdot \mathrm{residualError}$. -/
theorem globalError_le_of_residualError (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (hxExact : IsLinearODESolutionOn A q a b xExact)
    (hxApprox : ContDiffOn ℝ 1 xApprox (Icc a b)) (hinit : xApprox a = xExact a) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc a b, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)‖ ≤ M) :
    globalError a b xExact xApprox ≤
      (b - a) * Real.exp (M * (b - a)) * residualError A q a b xApprox := by
  set R := residualError A q a b xApprox
  set B := Real.sqrt (b - a) * Real.exp (M * (b - a)) * R
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hR : 0 ≤ R := residualError_nonneg A q a b xApprox
  have hpt : ∀ t ∈ Icc a b, ‖forwardError xExact xApprox t‖ ^ 2 ≤ B ^ 2 := fun t ht ↦ by
    have hle : ‖forwardError xExact xApprox t‖ ≤ B := by
      refine (norm_forwardError_le_gronwall hab hA hq hxExact hxApprox hinit hM0 hM ht).trans ?_
      have hexp : Real.exp (M * (t - a)) ≤ Real.exp (M * (b - a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) hR
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hint_err : IntervalIntegrable (fun t ↦ ‖forwardError xExact xApprox t‖ ^ 2) volume a b :=
    ((hxExact.continuousOn.sub hxApprox.continuousOn).norm.pow 2).intervalIntegrable_of_Icc hab.le
  have hsq_int : globalErrorSq a b xExact xApprox ≤
      ((b - a) * Real.exp (M * (b - a)) * R) ^ 2 := by
    rw [globalErrorSq_eq_integral_norm_sq]
    calc ∫ t in a..b, ‖forwardError xExact xApprox t‖ ^ 2
        ≤ ∫ _ in a..b, B ^ 2 :=
          intervalIntegral.integral_mono_on hab.le hint_err intervalIntegrable_const hpt
      _ = (b - a) * B ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = ((b - a) * Real.exp (M * (b - a)) * R) ^ 2 := by
          dsimp [B]; rw [mul_pow, mul_pow, Real.sq_sqrt hba]; ring
  rw [globalError]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg hba (Real.exp_nonneg _)) hR, hsq_int⟩

/-- **Homogeneous linear IVP uniqueness on $[a, b]$**: if $A$ is continuous on $[a, b]$ ($a < b$)
and $x$ solves $x'(t) = A(t) x(t)$ on $[a, b]$ with $x(a) = 0$, then $x(t) = 0$ for all
$t \in [a, b]$. -/
theorem eqOn_zero_of_isLinearODESolutionOn_zero (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (hx : IsLinearODESolutionOn A 0 a b x) (hinit : x a = 0) :
    ∀ t ∈ Icc a b, x t = 0 := by
  have hnorm_cont : ContinuousOn (fun t ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A t)‖) (Icc a b) :=
    (continuous_toEuclideanCLM.comp_continuousOn hA).norm
  obtain ⟨tMax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hnorm_cont
  have hres0 : residualError A 0 a b 0 = 0 :=
    (residualError_eq_zero_iff_isLinearODESolutionOn hab hA continuousOn_const
      contDiffOn_const).mpr (isLinearODESolutionOn_zero A a b)
  intro t ht
  have hle := norm_forwardError_le_gronwall (q := 0) (xApprox := 0) hab hA continuousOn_const
    hx contDiffOn_const hinit.symm
    (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (A tMax))) (fun s hs ↦ hmax hs) ht
  rw [hres0, mul_zero] at hle
  simpa [forwardError] using norm_le_zero_iff.mp hle

/-- **Linear IVP uniqueness on $[a, b]$**: any two classical $C^1$ solutions of
$x'(t) = A(t) x(t) + q(t)$ on $[a, b]$ ($a < b$) with continuous $A$ and equal initial values at
$a$ coincide across $[a, b]$. -/
theorem eqOn_of_isLinearODESolutionOn_ivp (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (hx₁ : IsLinearODESolutionOn A q a b x₁) (hx₂ : IsLinearODESolutionOn A q a b x₂)
    (hinit : x₁ a = x₂ a) : EqOn x₁ x₂ (Icc a b) :=
  fun t ht ↦ sub_eq_zero.mp (eqOn_zero_of_isLinearODESolutionOn_zero hab hA
    (isLinearODESolutionOn_sub hx₁ hx₂) (sub_eq_zero.mpr hinit) t ht)

end ErrorDefectAndGronwall

/-! ### Constant-Matrix Variation-of-Parameters Exact Solution -/

section ConstMatrixIVP

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- Integrating-factor variation-of-parameters formula
$x(t) = e^{(t - t_0) A} x_0 + e^{t A} \int_{t_0}^t e^{-s A} q(s)\,ds$ for the constant-matrix
initial value problem $x'(t) = A x(t) + q(t)$, $x(t_0) = x_0$ on $\mathbb{R}^n$. -/
noncomputable def constMatrixIVPSolution (q : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  NormedSpace.exp ((t - t₀) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) x₀ +
    NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (∫ s in t₀..t, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (q s))

/-- Definitional formula for `constMatrixIVPSolution`. -/
theorem constMatrixIVPSolution_def (q : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    constMatrixIVPSolution A q t₀ x₀ t =
      NormedSpace.exp ((t - t₀) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) x₀ +
        NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
          (∫ s in t₀..t, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (q s)) := rfl

@[simp, grind =]
theorem constMatrixIVPSolution_zero_init (q : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    constMatrixIVPSolution A q 0 0 t =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
        (∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (q s)) := by
  simp [constMatrixIVPSolution]

@[simp, grind =]
theorem constMatrixIVPSolution_init (q : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    constMatrixIVPSolution A q t₀ x₀ t₀ = x₀ := by simp [constMatrixIVPSolution]

@[simp, grind =]
theorem constMatrixIVPSolution_zero_forcing (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    constMatrixIVPSolution A 0 t₀ x₀ t =
      NormedSpace.exp ((t - t₀) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) x₀ := by
  simp [constMatrixIVPSolution]

/-- Equivalence between the integrating-factor formula `constMatrixIVPSolution` and the Duhamel
convolution integral $e^{(t - t_0) A} x_0 + \int_{t_0}^t e^{(t - s) A} q(s)\,ds$ for continuous
forcing $q$. -/
theorem constMatrixIVPSolution_eq_duhamel {q : ℝ → EuclideanSpace ℝ (Fin n)} (hq : Continuous q)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    constMatrixIVPSolution A q t₀ x₀ t =
      NormedSpace.exp ((t - t₀) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) x₀ +
        ∫ s in t₀..t, NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A) (q s) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hf_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • L) (q s) :=
    ((differentiable_exp_smul_const ℝ L).continuous.comp continuous_neg).clm_apply hq
  rw [constMatrixIVPSolution,
    ← (NormedSpace.exp (t • L)).intervalIntegral_comp_comm (hf_cont.intervalIntegrable t₀ t)]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]

/-- Global two-sided derivative formula for `constMatrixIVPSolution`: for continuous $q$,
$\frac{d}{dt} x(t) = A x(t) + q(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_constMatrixIVPSolution {q : ℝ → EuclideanSpace ℝ (Fin n)} (hq : Continuous q)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (constMatrixIVPSolution A q t₀ x₀)
      (A.toEuclideanLin (constMatrixIVPSolution A q t₀ x₀ t) + q t) t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ NormedSpace.exp ((-s) • L) (q s)
  have hf_cont : Continuous f :=
    ((differentiable_exp_smul_const ℝ L).continuous.comp continuous_neg).clm_apply hq
  let G : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun r ↦ NormedSpace.exp ((-t₀) • L) x₀ + ∫ s in t₀..r, f s
  have hG_deriv : HasDerivAt G (f t) t := by
    simpa only [G] using (intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable t₀ t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt).const_add
        (NormedSpace.exp ((-t₀) • L) x₀)
  have heq : constMatrixIVPSolution A q t₀ x₀ = fun r ↦ NormedSpace.exp (r • L) (G r) := by
    ext r; simp only [constMatrixIVPSolution, G, f, L, map_add,
      ← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  rw [← toEuclideanCLM_apply_eq A (constMatrixIVPSolution A q t₀ x₀ t), heq]
  refine ((hasDerivAt_exp_smul_const' L t).clm_apply hG_deriv).congr_deriv ?_
  change L (NormedSpace.exp (t • L) (G t)) + NormedSpace.exp (t • L) (f t) =
    L (NormedSpace.exp (t • L) (G t)) + q t
  congr 1; simp only [f, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- For continuous forcing $q$, `constMatrixIVPSolution A q t₀ x₀` is globally $C^1$ on
$\mathbb{R}$. -/
theorem contDiff_constMatrixIVPSolution {q : ℝ → EuclideanSpace ℝ (Fin n)} (hq : Continuous q)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (constMatrixIVPSolution A q t₀ x₀) := by
  let u := constMatrixIVPSolution A q t₀ x₀
  have hderiv : ∀ t, HasDerivAt u (A.toEuclideanLin (u t) + q t) t :=
    hasDerivAt_constMatrixIVPSolution A hq t₀ x₀
  have hdiff : Differentiable ℝ u := fun t ↦ (hderiv t).differentiableAt
  have hderiv_eq : deriv u = fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (u t) + q t := by
    ext t; rw [(hderiv t).deriv, toEuclideanCLM_apply_eq]
  rw [contDiff_one_iff_deriv]
  exact ⟨hdiff,
    hderiv_eq ▸ (((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.comp hdiff.continuous).add hq)⟩

/-- On any nondegenerate interval $[a, b]$ ($a < b$) with continuous forcing $q$,
`constMatrixIVPSolution A q a x₀` is a classical $C^1$ solution of $x'(t) = A x(t) + q(t)$. -/
theorem isLinearODESolutionOn_constMatrixIVPSolution {q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : Continuous q) {a b : ℝ} (hab : a < b) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLinearODESolutionOn (fun _ ↦ A) q a b (constMatrixIVPSolution A q a x₀) :=
  isLinearODESolutionOn_of_hasDerivAt hab (contDiff_constMatrixIVPSolution A hq a x₀).contDiffOn
    fun t _ ↦ hasDerivAt_constMatrixIVPSolution A hq a x₀ t

/-- The $L^2$ residual error of `constMatrixIVPSolution A q a x₀` on $[a, b]$ ($a < b$) vanishes
identically for continuous forcing $q$. -/
theorem residualError_constMatrixIVPSolution_eq_zero {q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : Continuous q) {a b : ℝ} (hab : a < b) (x₀ : EuclideanSpace ℝ (Fin n)) :
    residualError (fun _ ↦ A) q a b (constMatrixIVPSolution A q a x₀) = 0 :=
  (residualError_eq_zero_iff_isLinearODESolutionOn hab continuousOn_const hq.continuousOn
    (contDiff_constMatrixIVPSolution A hq a x₀).contDiffOn).mpr
    (isLinearODESolutionOn_constMatrixIVPSolution A hq hab x₀)

/-- **Unique IVP characterization for constant-matrix linear systems**: on $[a, b]$ ($a < b$) with
continuous forcing $q$, a curve $x$ solves $x'(t) = A x(t) + q(t)$ on $[a, b]$ with initial value
$x(a) = x_0$ if and only if $x$ agrees pointwise with `constMatrixIVPSolution A q a x₀` on
$[a, b]$. -/
theorem isLinearODESolutionOn_const_iff_eqOn_constMatrixIVPSolution
    {q : ℝ → EuclideanSpace ℝ (Fin n)} (hq : Continuous q) {a b : ℝ} (hab : a < b)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    (IsLinearODESolutionOn (fun _ ↦ A) q a b x ∧ x a = x₀) ↔
      EqOn x (constMatrixIVPSolution A q a x₀) (Icc a b) := by
  constructor
  · rintro ⟨hx, hxa⟩
    exact eqOn_of_isLinearODESolutionOn_ivp hab continuousOn_const hx
      (isLinearODESolutionOn_constMatrixIVPSolution A hq hab x₀)
      (hxa.trans (constMatrixIVPSolution_init A q a x₀).symm)
  · intro heq
    have hu := isLinearODESolutionOn_constMatrixIVPSolution A hq hab x₀
    refine ⟨⟨hu.1.congr heq, fun t ht ↦ ?_⟩, ?_⟩
    · rw [derivWithin_congr heq (heq ht), hu.2 t ht, heq ht]
    · rw [heq ⟨le_rfl, hab.le⟩, constMatrixIVPSolution_init]

end ConstMatrixIVP

end Papers.arxiv_1805_01085
