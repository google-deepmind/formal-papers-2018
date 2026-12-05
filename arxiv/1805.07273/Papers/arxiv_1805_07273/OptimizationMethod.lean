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

public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1805_07273.Decomposition

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sum-of-Squares Lyapunov Optimization and Schur-Complement Sub-Orthogonality

This module formalizes Sections III.A and III.B of R. D. Brackston, A. Wynn, and M. P. H. Stumpf,
*Construction of quasi-potentials for stochastic dynamical systems: an optimization approach*
(`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136, 2018):

1. **Polynomial vector fields and standard SOS Lyapunov feasibility (Section III.A, Eq. (11))**:
   bridges multivariate polynomials `MvPolynomial (Fin n) ℝ` to gradients on
   `EuclideanSpace ℝ (Fin n)`, and proves that `IsSOSLyapunovFeasible` implies
   `IsLyapunovPotential` via `Optimization.SumOfSquares.IsBoundedDegreeSOS`.
2. **Schur complement matrix inequality (Section III.B, Eqs. (12)–(15))**:
   constructs the `(n + 1) × (n + 1)` block matrix `M_U(x)`, proves
   `(orthMatrix f U x).PosSemidef ↔ ⟪∇ U x, f_U x⟫ ≤ 0` via `Matrix.PosDef.fromBlocks₂₂`,
   and connects `IsOrthProgramFeasible` to `IsSubOrthogonal`, `IsLyapunovPotential`, and
   `quasiPotential` lower bounds.

## Main declarations

* `Papers.arxiv_1805_07273.polyGrad`, `Papers.arxiv_1805_07273.polyDriftInner`,
  `Papers.arxiv_1805_07273.polyCurlInner`, `Papers.arxiv_1805_07273.polyEval`,
  `Papers.arxiv_1805_07273.polyVecEval`,
  `Papers.arxiv_1805_07273.hasGradientAt_polyEval`.
* `Papers.arxiv_1805_07273.IsSOSLyapunovFeasible`,
  `Papers.arxiv_1805_07273.isSOSLyapunovFeasible_iff`,
  `Papers.arxiv_1805_07273.IsSOSLyapunovFeasible.isLyapunovPotential`.
* `Papers.arxiv_1805_07273.orthMatrix`,
  `Papers.arxiv_1805_07273.orthMatrix_posSemidef_iff`,
  `Papers.arxiv_1805_07273.forall_orthMatrix_posSemidef_iff_isSubOrthogonal`,
  `Papers.arxiv_1805_07273.orthMatrix_posSemidef_imp_drift_nonpos`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible`,
  `Papers.arxiv_1805_07273.isOrthProgramFeasible_iff`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible.isSubOrthogonal`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible.isLyapunovPotential_of_nonneg`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible.le_quasiPotential`.

## Source correspondence

* Section III.A (Eq. (11), Footnote 2): `Papers.arxiv_1805_07273.polyGrad`,
  `Papers.arxiv_1805_07273.polyDriftInner`, `Papers.arxiv_1805_07273.polyEval`,
  `Papers.arxiv_1805_07273.polyVecEval`, `Papers.arxiv_1805_07273.IsSOSLyapunovFeasible`,
  `Papers.arxiv_1805_07273.IsSOSLyapunovFeasible.isLyapunovPotential`.
* Section III.B (Eqs. (12)–(15)):
  `Papers.arxiv_1805_07273.polyCurlInner`, `Papers.arxiv_1805_07273.orthMatrix`,
  `Papers.arxiv_1805_07273.orthMatrix_posSemidef_iff`,
  `Papers.arxiv_1805_07273.forall_orthMatrix_posSemidef_iff_isSubOrthogonal`,
  `Papers.arxiv_1805_07273.orthMatrix_posSemidef_imp_drift_nonpos`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible.isSubOrthogonal`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible.isLyapunovPotential_of_nonneg`,
  `Papers.arxiv_1805_07273.IsOrthProgramFeasible.le_quasiPotential`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_1805_07273

/-! ### 1. Polynomial Gradients and Sum-of-Squares Lyapunov Feasibility -/

section PolynomialBridge

/-- Formal polynomial gradient `(∂U/∂x₀, ..., ∂U/∂x_{n-1})` of `U : MvPolynomial (Fin n) ℝ`. -/
def polyGrad {n : ℕ} (U : MvPolynomial (Fin n) ℝ) : Fin n → MvPolynomial (Fin n) ℝ :=
  fun i ↦ MvPolynomial.pderiv i U

/-- Definitional unfolding of `polyGrad`. -/
theorem polyGrad_def {n : ℕ} (U : MvPolynomial (Fin n) ℝ) :
    polyGrad U = fun i ↦ MvPolynomial.pderiv i U := by rfl

/-- Component evaluation of `polyGrad`. -/
@[simp, grind =]
theorem polyGrad_apply {n : ℕ} (U : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    polyGrad U i = MvPolynomial.pderiv i U := by rfl

/-- Formal polynomial inner product `∇ U · f = ∑ i, (∂U/∂x_i) * f_i`. -/
def polyDriftInner {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, polyGrad U i * f i

/-- Definitional unfolding of `polyDriftInner`. -/
theorem polyDriftInner_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Fin n) ℝ) :
    polyDriftInner f U = ∑ i : Fin n, polyGrad U i * f i := by rfl

/-- Formal polynomial inner product `∇ U · f_U = ∇ U · f + ∑ i, (∂U/∂x_i)²`. -/
def polyCurlInner {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  polyDriftInner f U + ∑ i : Fin n, polyGrad U i ^ 2

/-- Definitional unfolding of `polyCurlInner`. -/
theorem polyCurlInner_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Fin n) ℝ) :
    polyCurlInner f U = polyDriftInner f U + ∑ i : Fin n, polyGrad U i ^ 2 := by rfl

/-- Evaluation of `p : MvPolynomial (Fin n) ℝ` as a function `EuclideanSpace ℝ (Fin n) → ℝ`. -/
def polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) p

/-- Definitional unfolding of `polyEval`. -/
theorem polyEval_def {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval p x = MvPolynomial.eval (fun i ↦ x i) p := by rfl

/-- Pointwise evaluation of `polyEval`. -/
@[simp, grind =]
theorem polyEval_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    polyEval p x = MvPolynomial.eval (fun i ↦ x i) p := by rfl

/-- Evaluation of a polynomial vector field `f : Fin n → MvPolynomial (Fin n) ℝ` as a vector
field on `EuclideanSpace ℝ (Fin n)`. -/
def polyVecEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ MvPolynomial.eval (fun j ↦ x j) (f i)

/-- Definitional unfolding of `polyVecEval`. -/
theorem polyVecEval_def {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyVecEval f x =
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ MvPolynomial.eval (fun j ↦ x j) (f i) := by
  rfl

/-- Coordinatewise evaluation of `polyVecEval`. -/
@[simp, grind =]
theorem polyVecEval_apply {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    polyVecEval f x i = MvPolynomial.eval (fun j ↦ x j) (f i) := by rfl

/-- Continuity of `polyEval p`. -/
theorem continuous_polyEval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Continuous (polyEval p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hc : polyEval (C r : MvPolynomial (Fin n) ℝ) = fun _ ↦ r := by
      ext y
      simp
    rw [hc]
    exact continuous_const
  | add p q hp hq =>
    have hsum : polyEval (p + q) = fun x ↦ polyEval p x + polyEval q x := by
      ext x
      simp [polyEval_apply]
    rw [hsum]
    exact hp.add hq
  | mul_X p j hp =>
    have hmul : polyEval (p * X j) = fun x ↦ polyEval p x * x j := by
      ext x
      simp [polyEval_apply]
    rw [hmul]
    exact hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

/-- Continuity of `polyVecEval f`. -/
theorem continuous_polyVecEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ) :
    Continuous (polyVecEval f) := by
  rw [show polyVecEval f = fun x ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ MvPolynomial.eval (fun j ↦ x j) (f i)
    from funext (polyVecEval_def f)]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun i ↦ continuous_polyEval (f i)

/-- Exact Fréchet derivative of `polyEval U` at `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_polyEval {n : ℕ} (U : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (polyEval U)
      (∑ i : Fin n,
        MvPolynomial.eval (fun j ↦ x j) (polyGrad U i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  induction U using MvPolynomial.induction_on with
  | C r =>
    have hc : polyEval (C r : MvPolynomial (Fin n) ℝ) = fun _ ↦ r := by
      ext y
      simp
    rw [hc]
    have h0 : (∑ i : Fin n,
        MvPolynomial.eval (fun j ↦ x j) (polyGrad (C r : MvPolynomial (Fin n) ℝ) i) •
          EuclideanSpace.proj (𝕜 := ℝ) i) = 0 := by
      ext v
      simp [polyGrad_apply]
    rw [h0]
    exact hasFDerivAt_const r x
  | add p q hp hq =>
    have ha : polyEval (p + q) = fun y ↦ polyEval p y + polyEval q y := by
      ext y
      simp
    rw [ha]
    refine (hp.add hq).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_add, sum_apply, smul_apply,
      Pi.add_apply, PiLp.proj_apply, polyGrad_apply, map_add, add_mul,
      Finset.sum_add_distrib, smul_eq_mul]
  | mul_X p j hp =>
    have hm : polyEval (p * X j) = fun y ↦ polyEval p y * y j := by
      ext y
      simp
    rw [hm]
    have hx : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    refine (hp.mul hx).congr_fderiv ?_
    ext v
    classical
    simp only [FunLike.coe_add, FunLike.coe_smul, sum_apply,
      smul_apply, Pi.add_apply, Pi.smul_apply, PiLp.proj_apply,
      polyGrad_apply, pderiv_mul, pderiv_X, map_add, map_mul, eval_X, smul_eq_mul]
    have hsum : (∑ i : Fin n,
        (eval (fun k ↦ x k) (pderiv i p) * x j +
          eval (fun k ↦ x k) p *
            eval (fun k ↦ x k) (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) ℝ) i 1 j)) *
            v i) =
        x j * (∑ i : Fin n, eval (fun k ↦ x k) (pderiv i p) * v i) +
          eval (fun k ↦ x k) p * v j := by
      have hsingle : ∀ i : Fin n,
          eval (fun k ↦ x k) (Pi.single (M := fun _ ↦ MvPolynomial (Fin n) ℝ) i 1 j) =
            if i = j then (1 : ℝ) else 0 := fun i ↦ by
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      simp_rw [hsingle, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    simp only [polyEval_apply]
    ring_nf

/-- Exact gradient of `polyEval U` at `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasGradientAt_polyEval {n : ℕ} (U : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (polyEval U) (polyVecEval (polyGrad U) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_polyEval U x).congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, PiLp.proj_apply,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, polyVecEval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `polyEval U` is differentiable everywhere. -/
theorem differentiable_polyEval {n : ℕ} (U : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (polyEval U) :=
  fun x ↦ (hasGradientAt_polyEval U x).differentiableAt

/-- Explicit formula `gradient (polyEval U) x = polyVecEval (polyGrad U) x`. -/
@[simp, grind =]
theorem gradient_polyEval {n : ℕ} (U : MvPolynomial (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (polyEval U) x = polyVecEval (polyGrad U) x :=
  (hasGradientAt_polyEval U x).gradient

/-- Continuity of `gradient (polyEval U)`. -/
theorem continuous_gradient_polyEval {n : ℕ} (U : MvPolynomial (Fin n) ℝ) :
    Continuous (gradient (polyEval U)) := by
  rw [show gradient (polyEval U) = polyVecEval (polyGrad U) from funext (gradient_polyEval U)]
  exact continuous_polyVecEval (polyGrad U)

/-- Inner product identity `⟪∇ (polyEval U) x, polyVecEval f x⟫ = eval x (polyDriftInner f U)`. -/
theorem inner_gradient_polyVecEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (polyEval U) x, polyVecEval f x⟫_ℝ =
      MvPolynomial.eval (fun i ↦ x i) (polyDriftInner f U) := by
  rw [gradient_polyEval, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    polyDriftInner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [polyVecEval_apply, map_mul]
  ring

/-- Inner product identity
`⟪∇ (polyEval U) x, curlComponent (polyVecEval f) (polyEval U) x⟫ = eval x (polyCurlInner f U)`. -/
theorem inner_gradient_curlComponent_polyVecEval {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℝ)
    (U : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient (polyEval U) x, curlComponent (polyVecEval f) (polyEval U) x⟫_ℝ =
      MvPolynomial.eval (fun i ↦ x i) (polyCurlInner f U) := by
  rw [curlComponent_apply, inner_add_right, inner_gradient_polyVecEval,
    real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, gradient_polyEval, polyCurlInner_def,
    map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [polyVecEval_apply, Real.norm_eq_abs, sq_abs]

/-- Standard sum-of-squares Lyapunov feasibility predicate: `U = c₀ + ∑ c_j p_j` satisfies
`U - ε ∑ x_i² ∈ Σ_d` (`0 < ε`) and `-∇ U · f ∈ Σ_d`. -/
def IsSOSLyapunovFeasible {n m : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (ε c₀ : ℝ) (c : Fin m → ℝ) : Prop :=
  let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
  0 < ε ∧
    IsBoundedDegreeSOS d (U - C ε * ∑ i : Fin n, X i ^ 2) ∧
    IsBoundedDegreeSOS d (-polyDriftInner f U)

/-- Definitional unfolding of `IsSOSLyapunovFeasible`. -/
theorem isSOSLyapunovFeasible_def {n m : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (ε c₀ : ℝ) (c : Fin m → ℝ) :
    IsSOSLyapunovFeasible d f p ε c₀ c =
      (let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
      0 < ε ∧
        IsBoundedDegreeSOS d (U - C ε * ∑ i : Fin n, X i ^ 2) ∧
        IsBoundedDegreeSOS d (-polyDriftInner f U)) := by rfl

/-- Characterization of `IsSOSLyapunovFeasible`. -/
@[simp, grind =]
theorem isSOSLyapunovFeasible_iff {n m d : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {ε c₀ : ℝ} {c : Fin m → ℝ} :
    IsSOSLyapunovFeasible d f p ε c₀ c ↔
      let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
      0 < ε ∧
        IsBoundedDegreeSOS d (U - C ε * ∑ i : Fin n, X i ^ 2) ∧
        IsBoundedDegreeSOS d (-polyDriftInner f U) := by rfl

/-- Any feasible solution of `IsSOSLyapunovFeasible` defines a Lyapunov potential
(`IsLyapunovPotential`) satisfying `ε * ‖x‖ ^ 2 ≤ polyEval U x` everywhere. -/
theorem IsSOSLyapunovFeasible.isLyapunovPotential {n m d : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {ε c₀ : ℝ} {c : Fin m → ℝ} (h : IsSOSLyapunovFeasible d f p ε c₀ c) :
    let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
    IsLyapunovPotential (polyVecEval f) (polyEval U) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ε * ‖x‖ ^ 2 ≤ polyEval U x := by
  intro U
  rcases h with ⟨hε, hpos, hdec⟩
  have hbnd : ∀ x : EuclideanSpace ℝ (Fin n), ε * ‖x‖ ^ 2 ≤ polyEval U x := by
    intro x
    have hnn := hpos.eval_nonneg (fun i ↦ x i)
    simp only [map_sub, map_mul, eval_C, map_sum, map_pow, eval_X] at hnn
    rw [EuclideanSpace.norm_sq_eq]
    have hsq : (∑ i : Fin n, ‖x i‖ ^ 2) = ∑ i : Fin n, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [← polyEval_apply] at hnn
    rw [hsq]
    linarith
  refine ⟨isLyapunovPotential_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩, hbnd⟩
  · have h1 : 0 ≤ ε * ‖x‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
    exact h1.trans (hbnd x)
  · have hnn := hdec.eval_nonneg (fun i ↦ x i)
    rw [map_neg, neg_nonneg, ← inner_gradient_polyVecEval] at hnn
    exact hnn

end PolynomialBridge

/-! ### 2. Schur Complement LMI and Sub-Orthogonal Optimization -/

section SchurComplementLMI

/-- The `(n + 1) × (n + 1)` Schur-complement block matrix
`M_U(x) = [[-∇ U(x) · f(x), (∇ U(x))ᵀ], [∇ U(x), I_n]]`. -/
def orthMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (_ _ : Unit) ↦ -⟪gradient U x, f x⟫_ℝ)
    (Matrix.of fun (_ : Unit) (j : Fin n) ↦ gradient U x j)
    (Matrix.of fun (i : Fin n) (_ : Unit) ↦ gradient U x i)
    (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `orthMatrix`. -/
theorem orthMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    orthMatrix f U x =
      Matrix.fromBlocks
        (Matrix.of fun (_ _ : Unit) ↦ -⟪gradient U x, f x⟫_ℝ)
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ gradient U x j)
        (Matrix.of fun (i : Fin n) (_ : Unit) ↦ gradient U x i)
        (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- **Schur complement characterization**: `M_U(x) ⪰ 0` if and only if
`⟪∇ U(x), f_U(x)⟫ ≤ 0`. -/
theorem orthMatrix_posSemidef_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (orthMatrix f U x).PosSemidef ↔ ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ 0 := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ -⟪gradient U x, f x⟫_ℝ
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ j ↦ gradient U x j
  have hB : Bᴴ = Matrix.of fun i (_ : Unit) ↦ gradient U x i := by
    ext i _
    simp [B, Matrix.conjTranspose_apply, star_trivial]
  have hM : orthMatrix f U x = Matrix.fromBlocks A B Bᴴ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [orthMatrix_def, hB]
  let : Invertible (1 : Matrix (Fin n) (Fin n) ℝ) := invertibleOne
  rw [hM, Matrix.PosDef.fromBlocks₂₂ A B (Matrix.PosDef.one (n := Fin n) (R := ℝ))]
  rw [inv_one, Matrix.mul_one]
  have hunit : (A - B * Bᴴ).PosSemidef ↔ 0 ≤ (A - B * Bᴴ) () () := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · intro ⟨_, hq⟩
      have h1 := hq (fun _ ↦ 1)
      simpa [dotProduct, Matrix.mulVec, star_trivial] using h1
    · intro h0
      refine ⟨?_, fun v ↦ ?_⟩
      · ext _ _
        simp [Matrix.conjTranspose_apply, star_trivial]
      · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_unique]
        have hsq : 0 ≤ v () * ((A - B * Bᴴ) () () * v ()) := by
          rw [show v () * ((A - B * Bᴴ) () () * v ()) = (A - B * Bᴴ) () () * (v () ^ 2) by ring]
          exact mul_nonneg h0 (sq_nonneg _)
        exact hsq
  rw [hunit]
  have hval : (A - B * Bᴴ) () () = -⟪gradient U x, curlComponent f U x⟫_ℝ := by
    have hBB : (B * Bᴴ) () () = ‖gradient U x‖ ^ 2 := by
      rw [Matrix.mul_apply, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [B, Real.norm_eq_abs, sq]
    simp only [Matrix.sub_apply, hBB, A, Matrix.of_apply]
    rw [inner_gradient_drift_eq]
    ring
  rw [hval, neg_nonneg]

/-- Global `M_U(x) ⪰ 0` everywhere is equivalent to `IsSubOrthogonal f U`. -/
theorem forall_orthMatrix_posSemidef_iff_isSubOrthogonal {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∀ x, (orthMatrix f U x).PosSemidef) ↔ IsSubOrthogonal f U := by
  simp_rw [orthMatrix_posSemidef_iff, isSubOrthogonal_iff]

/-- Pointwise `M_U(x) ⪰ 0` implies Lyapunov drift descent `⟪∇ U(x), f(x)⟫ ≤ 0`. -/
theorem orthMatrix_posSemidef_imp_drift_nonpos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hM : (orthMatrix f U x).PosSemidef) :
    ⟪gradient U x, f x⟫_ℝ ≤ 0 := by
  have hsub := (orthMatrix_posSemidef_iff f U x).mp hM
  rw [inner_gradient_drift_eq]
  nlinarith [sq_nonneg ‖gradient U x‖]

/-- Feasibility predicate for the lower-bound sub-orthogonal sum-of-squares optimization program:
`U = c₀ + ∑ c_j p_j`, `U - ∑ ε_i b_i ∈ Σ_d`, and `-∇ U · f_U ∈ Σ_d`. -/
def IsOrthProgramFeasible {n m k : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (b : Fin k → MvPolynomial (Fin n) ℝ)
    (c₀ : ℝ) (c : Fin m → ℝ) (ε : Fin k → ℝ) : Prop :=
  let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
  let B : MvPolynomial (Fin n) ℝ := ∑ i : Fin k, C (ε i) * b i
  IsBoundedDegreeSOS d (U - B) ∧ IsBoundedDegreeSOS d (-polyCurlInner f U)

/-- Definitional unfolding of `IsOrthProgramFeasible`. -/
theorem isOrthProgramFeasible_def {n m k : ℕ} (d : ℕ) (f : Fin n → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) (b : Fin k → MvPolynomial (Fin n) ℝ)
    (c₀ : ℝ) (c : Fin m → ℝ) (ε : Fin k → ℝ) :
    IsOrthProgramFeasible d f p b c₀ c ε =
      (let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
      let B : MvPolynomial (Fin n) ℝ := ∑ i : Fin k, C (ε i) * b i
      IsBoundedDegreeSOS d (U - B) ∧ IsBoundedDegreeSOS d (-polyCurlInner f U)) := by rfl

/-- Characterization of `IsOrthProgramFeasible`. -/
@[simp, grind =]
theorem isOrthProgramFeasible_iff {n m k d : ℕ} {f : Fin n → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {b : Fin k → MvPolynomial (Fin n) ℝ}
    {c₀ : ℝ} {c : Fin m → ℝ} {ε : Fin k → ℝ} :
    IsOrthProgramFeasible d f p b c₀ c ε ↔
      let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
      let B : MvPolynomial (Fin n) ℝ := ∑ i : Fin k, C (ε i) * b i
      IsBoundedDegreeSOS d (U - B) ∧ IsBoundedDegreeSOS d (-polyCurlInner f U) := by rfl

/-- Every feasible solution of `IsOrthProgramFeasible` satisfies `B(x) ≤ U(x)`, `M_U(x) ⪰ 0`,
and `IsSubOrthogonal (polyVecEval f) (polyEval U)`. -/
theorem IsOrthProgramFeasible.isSubOrthogonal {n m k d : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {b : Fin k → MvPolynomial (Fin n) ℝ} {c₀ : ℝ} {c : Fin m → ℝ} {ε : Fin k → ℝ}
    (h : IsOrthProgramFeasible d f p b c₀ c ε) :
    let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
    let B : MvPolynomial (Fin n) ℝ := ∑ i : Fin k, C (ε i) * b i
    (∀ x, polyEval B x ≤ polyEval U x) ∧
      (∀ x, (orthMatrix (polyVecEval f) (polyEval U) x).PosSemidef) ∧
      IsSubOrthogonal (polyVecEval f) (polyEval U) := by
  intro U B
  rcases h with ⟨hbnd, hcurl⟩
  have hsub : IsSubOrthogonal (polyVecEval f) (polyEval U) := isSubOrthogonal_iff.mpr fun x ↦ by
    have hnn := hcurl.eval_nonneg (fun i ↦ x i)
    rw [map_neg, neg_nonneg, ← inner_gradient_curlComponent_polyVecEval] at hnn
    exact hnn
  refine ⟨fun x ↦ ?_, (forall_orthMatrix_posSemidef_iff_isSubOrthogonal _ _).mpr hsub, hsub⟩
  have hnn := hbnd.eval_nonneg (fun i ↦ x i)
  rw [map_sub, sub_nonneg, ← polyEval_apply B x, ← polyEval_apply U x] at hnn
  exact hnn

/-- Every feasible solution of `IsOrthProgramFeasible` whose lower-bound polynomial `B` is
globally nonnegative defines a Lyapunov potential (`IsLyapunovPotential`). -/
theorem IsOrthProgramFeasible.isLyapunovPotential_of_nonneg {n m k d : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {b : Fin k → MvPolynomial (Fin n) ℝ} {c₀ : ℝ} {c : Fin m → ℝ} {ε : Fin k → ℝ}
    (h : IsOrthProgramFeasible d f p b c₀ c ε)
    (hb_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ polyEval (∑ i : Fin k, C (ε i) * b i) x) :
    let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
    IsLyapunovPotential (polyVecEval f) (polyEval U) := by
  intro U
  obtain ⟨hbnd, -, hsub⟩ := h.isSubOrthogonal
  exact hsub.isLyapunovPotential fun x ↦ (hb_nn x).trans (hbnd x)

/-- For any `σ ≠ 0`, every feasible solution of `IsOrthProgramFeasible` provides the global
quasi-potential lower bound `(4 / σ²) * (U(x) - U(a)) ≤ Q_a(x)`. -/
theorem IsOrthProgramFeasible.le_quasiPotential {n m k d : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {b : Fin k → MvPolynomial (Fin n) ℝ} {c₀ : ℝ} {c : Fin m → ℝ} {ε : Fin k → ℝ}
    (h : IsOrthProgramFeasible d f p b c₀ c ε) {σ : ℝ} (hσ : σ ≠ 0)
    (a x : EuclideanSpace ℝ (Fin n)) :
    let U : MvPolynomial (Fin n) ℝ := C c₀ + ∑ j : Fin m, C (c j) * p j
    4 / σ ^ 2 * (polyEval U x - polyEval U a) ≤
      quasiPotential (polyVecEval f) σ a x := by
  intro U
  exact le_quasiPotential_of_isSubOrthogonal (continuous_polyVecEval f)
    (differentiable_polyEval U) (continuous_gradient_polyEval U) h.isSubOrthogonal.2.2 hσ a x

end SchurComplementLMI

end Papers.arxiv_1805_07273
