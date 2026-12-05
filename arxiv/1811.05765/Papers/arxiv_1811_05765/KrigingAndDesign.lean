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

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Papers.arxiv_1811_05765.CompressibleEuler
public import Papers.arxiv_1811_05765.CstParameterization
public import Papers.arxiv_1811_05765.KoopmanRom
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.NumericalAnalysis.Approximation.ExponentialKernel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# POD + Kriging Surrogate Modeling, Closure Inconsistency, Inverse Design, and KDE UQ

Formalizes the stationary squared-exponential Kriging surrogate baseline, Gaussian process
posterior conditioning and noise-free nodal interpolation, log marginal likelihood analysis
(including the unit-variance discrepancy in the printed formula and the unique global variance
MLE), failure of direct POD + Kriging interpolation to preserve ideal-gas and compressible Euler
observable closure consistency, box-constrained aerodynamic inverse design via Petrov–Galerkin
ROMs, and Monte Carlo UQ via Epanechnikov kernel density estimation under standard Lean axioms.

## Main declarations

* **Kernel & covariance**: `sqExpKernel`, `isStrictlyPosDefKernel_sqExpKernel`, `krigCorrMatrix`,
  `posDef_krigCorrMatrix`, `krigCrossCorr`, `krigCovMatrix`, `krigJointCov`, `krigPrintedJointCov`.
* **Gaussian posterior & POD-Kriging**: `krigPosteriorMean`, `krigPosteriorVar`,
  `condDistrib_krigJointCov`, `krigPosteriorMean_node`, `krigPosteriorVar_node`,
  `krigPosteriorVar_pos`, `podKrigTrainingTarget`, `podKrigTrainingTarget_eq_svd_row`.
* **Log marginal likelihood & Erratum 3**: `krigLogMLPrinted`, `krigLogML`,
  `krigLogML_eq_krigLogMLPrinted_cov`, `log_multivariateGaussianPDFReal_eq_krigLogML`,
  `erratum3_logML_discrepancy`, `krigVarianceMLE`, `isMaxOn_krigLogML_iff_eq_varianceMLE`.
* **Closure inconsistency**: `ordinaryKrigMean`, `not_isIdealGasState_ordinaryKrig_midpoint`,
  `idealGasAirWitness_not_isIdealGasState`, `eulerPodKrigMidpoint_closureResidual_ne_zero`.
* **Inverse design**: `inverseDesignObjective`, `fomInverseFeasibleSet`, `romInverseFeasibleSet`,
  `romInverseReducedState`, `exists_romInverseDesign_minimizer`.
* **Epanechnikov KDE UQ**: `epanechnikovKernel`, `isDensityKernel_epanechnikovKernel`,
  `isSecondOrderKernel_epanechnikovKernel`, `cdMonteCarloKDE_properties`,
  `clMonteCarloKDE_properties`, `uq4000MonteCarloKDE_isProbabilityMeasure`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1811.05765v1`), Section I (line
95) and Section V (, lines 527–740):
* Subsection V.A (, lines 533–577, `\eqref{e:SE_kernel}`,
  `\eqref{e:log_ML}`): squared-exponential kernel, joint/conditional Gaussian laws, nodal
  interpolation, thin-SVD training targets, log marginal likelihood, and variance MLE.
* Section I (line 95) and Section V (line 531): failure of direct / POD + Kriging interpolation to
  preserve $p = \rho R T$ and nonlinear 2D Euler observable closure.
* Subsection V.B (, lines 579–604, `\eqref{e:Inverse_design}`,
  `\eqref{e:Inverse_design_ROM}`): surface $C_P$ tracking objective, CST box constraints, and
  Weierstrass existence of optimal Petrov–Galerkin ROM shapes.
* Subsection V.C (, lines 661–706, Figure ): Epanechnikov kernel,
  drag ($h = 0.001$) and lift ($h = 0.017$) bandwidths, 100-point grid, and Borel probability laws.

## Formalization Notes

* **Subsection V.A, Eq. (27) (, line 575, `arXiv:1811.05765v1`)**: The printed
  formula $-\frac{1}{2}(\tilde{\mathbf{y}}^j)^\top \mathbf{R}^{-1}\tilde{\mathbf{y}}^j -
  \frac{1}{2}\log|\mathbf{R}| - \frac{M}{2}\log(2\pi)$ omits $\sigma^{-2}$ on the quadratic form
  and $-\frac{M}{2}\log(\sigma^2)$ from $\log|\sigma^2\mathbf{R}|$, matching `krigLogML` only when
  $\sigma^2 = 1$ (`krigLogML_one`, `erratum3_logML_discrepancy`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_1811_05765

/-! ### 1. Stationary Squared-Exponential Kriging Kernel and Correlation Matrices -/

section KrigingKernel

/-- Isotropic stationary squared-exponential correlation kernel
$r(\theta_1, \theta_2; \ell) = \exp\bigl(-\|\theta_1 - \theta_2\|^2 / (2 \ell^2)\bigr)$ on a
seminormed additive commutative group. -/
def sqExpKernel {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (θ₁ θ₂ : E) : ℝ :=
  Real.exp (-‖θ₁ - θ₂‖ ^ 2 / (2 * ℓ ^ 2))

theorem sqExpKernel_def {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (θ₁ θ₂ : E) :
    sqExpKernel ℓ θ₁ θ₂ = Real.exp (-‖θ₁ - θ₂‖ ^ 2 / (2 * ℓ ^ 2)) := by rfl

/-- Symmetry of `sqExpKernel ℓ` in its two arguments. -/
theorem sqExpKernel_symm {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (θ₁ θ₂ : E) :
    sqExpKernel ℓ θ₁ θ₂ = sqExpKernel ℓ θ₂ θ₁ := by
  rw [sqExpKernel_def, sqExpKernel_def, norm_sub_rev]

/-- Unit diagonal correlation $r(\theta, \theta; \ell) = 1$. -/
@[simp, grind =]
theorem sqExpKernel_self {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (θ : E) :
    sqExpKernel ℓ θ θ = 1 := by simp [sqExpKernel_def]

/-- Strict positivity of `sqExpKernel ℓ θ₁ θ₂`. -/
theorem sqExpKernel_pos {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (θ₁ θ₂ : E) :
    0 < sqExpKernel ℓ θ₁ θ₂ := Real.exp_pos _

/-- Upper bound $r(\theta_1, \theta_2; \ell) \le 1$ across all parameters and lengthscales. -/
theorem sqExpKernel_le_one {E : Type*} [SeminormedAddCommGroup E] (ℓ : ℝ) (θ₁ θ₂ : E) :
    sqExpKernel ℓ θ₁ θ₂ ≤ 1 := by
  rw [sqExpKernel_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- Exact bridge identifying `sqExpKernel ℓ` with `RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2))`. -/
theorem sqExpKernel_eq_gaussianKernel {E : Type*} [SeminormedAddCommGroup E]
    (ℓ : ℝ) (θ₁ θ₂ : E) :
    sqExpKernel ℓ θ₁ θ₂ = RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2)) θ₁ θ₂ := by
  rw [sqExpKernel_def, RadialBasis.gaussianKernel_def]; congr 1; ring

/-- Strict positive definiteness of `sqExpKernel ℓ` on any real inner-product space when $\ell > 0$.
-/
theorem isStrictlyPosDefKernel_sqExpKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Matrix.IsStrictlyPosDefKernel (sqExpKernel ℓ (E := E)) := by
  rw [show sqExpKernel ℓ (E := E) = RadialBasis.gaussianKernel (1 / (2 * ℓ ^ 2)) (E := E) from
    funext fun θ₁ ↦ funext fun θ₂ ↦ sqExpKernel_eq_gaussianKernel ℓ θ₁ θ₂]
  exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (by positivity)

/-- Unconditional positive semidefiniteness of `sqExpKernel ℓ` on any real inner-product space. -/
theorem posSemidef_sqExpKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : ℝ) : Matrix.PosSemidef (sqExpKernel ℓ (E := E)) := by
  have heq : sqExpKernel ℓ (E := E) =
      fun θ₁ θ₂ : E ↦ Real.exp (-((1 / (2 * ℓ ^ 2)) * ‖θ₁ - θ₂‖ ^ 2)) := by
    ext θ₁ θ₂; rw [sqExpKernel_def]; congr 1; ring
  rw [heq]; exact Matrix.posSemidef_rexp_neg_mul_sq_norm (by positivity)

/-- Training correlation matrix $\mathbf{R}_{i,j} = r(\Theta_i, \Theta_j; \ell)$ for $M$ parameter
snapshots $\Theta : \mathrm{Fin}\,M \to E$. -/
def krigCorrMatrix {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ) (Θ : Fin M → E) :
    Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ sqExpKernel ℓ (Θ i) (Θ j)

theorem krigCorrMatrix_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (ℓ : ℝ) (Θ : Fin M → E) :
    krigCorrMatrix ℓ Θ = Matrix.of fun i j ↦ sqExpKernel ℓ (Θ i) (Θ j) := by rfl

@[simp, grind =]
theorem krigCorrMatrix_apply {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (ℓ : ℝ) (Θ : Fin M → E) (i j : Fin M) :
    krigCorrMatrix ℓ Θ i j = sqExpKernel ℓ (Θ i) (Θ j) := by rfl

@[grind =]
theorem krigCorrMatrix_diag {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (ℓ : ℝ) (Θ : Fin M → E) (i : Fin M) : krigCorrMatrix ℓ Θ i i = 1 := by
  simp [krigCorrMatrix_apply]

/-- Symmetry of `krigCorrMatrix ℓ Θ`. -/
theorem isSymm_krigCorrMatrix {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (ℓ : ℝ) (Θ : Fin M → E) : (krigCorrMatrix ℓ Θ).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ sqExpKernel_symm ℓ (Θ j) (Θ i)

/-- Positive semidefiniteness of `krigCorrMatrix ℓ Θ` for arbitrary snapshots $\Theta$. -/
theorem posSemidef_krigCorrMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (ℓ : ℝ) (Θ : Fin M → E) : (krigCorrMatrix ℓ Θ).PosSemidef :=
  (posSemidef_sqExpKernel ℓ).submatrix Θ

/-- Strict positive definiteness of `krigCorrMatrix ℓ Θ` for $\ell > 0$ and pairwise distinct
snapshots $\Theta$. -/
theorem posDef_krigCorrMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ) :
    (krigCorrMatrix ℓ Θ).PosDef :=
  (isStrictlyPosDefKernel_sqExpKernel hℓ).posDef_of_injective hΘ

/-- Cross-correlation vector $r(\theta^*, \Theta)_i = r(\theta^*, \Theta_i; \ell)$ between a query
parameter $\theta^*$ and training snapshots $\Theta$. -/
def krigCrossCorr {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ) (Θ : Fin M → E)
    (θStar : E) : Fin M → ℝ := fun i ↦ sqExpKernel ℓ θStar (Θ i)

theorem krigCrossCorr_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) :
    krigCrossCorr ℓ Θ θStar = fun i ↦ sqExpKernel ℓ θStar (Θ i) := by rfl

@[simp, grind =]
theorem krigCrossCorr_apply {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) (i : Fin M) :
    krigCrossCorr ℓ Θ θStar i = sqExpKernel ℓ θStar (Θ i) := by rfl

/-- Evaluating `krigCrossCorr ℓ Θ` at a training snapshot $\Theta_m$ yields column $m$ of
`krigCorrMatrix ℓ Θ`. -/
theorem krigCrossCorr_node_eq_col {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (ℓ : ℝ) (Θ : Fin M → E) (m : Fin M) :
    krigCrossCorr ℓ Θ (Θ m) = fun i ↦ krigCorrMatrix ℓ Θ i m :=
  funext fun i ↦ sqExpKernel_symm ℓ (Θ m) (Θ i)

/-- Homoscedastic training covariance matrix $\mathbf{C} = \sigma^2 \mathbf{R}$. -/
def krigCovMatrix {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ) (Θ : Fin M → E) :
    Matrix (Fin M) (Fin M) ℝ := σ ^ 2 • krigCorrMatrix ℓ Θ

theorem krigCovMatrix_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) : krigCovMatrix σ ℓ Θ = σ ^ 2 • krigCorrMatrix ℓ Θ := by rfl

@[simp, grind =]
theorem krigCovMatrix_apply {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) (i j : Fin M) :
    krigCovMatrix σ ℓ Θ i j = σ ^ 2 * sqExpKernel ℓ (Θ i) (Θ j) := by rfl

/-- Positive semidefiniteness of `krigCovMatrix σ ℓ Θ`. -/
theorem posSemidef_krigCovMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (σ ℓ : ℝ) (Θ : Fin M → E) : (krigCovMatrix σ ℓ Θ).PosSemidef :=
  (posSemidef_krigCorrMatrix ℓ Θ).smul (sq_nonneg σ)

/-- Strict positive definiteness of `krigCovMatrix σ ℓ Θ` when $\sigma > 0$, $\ell > 0$, and
$\Theta$ is injective. -/
theorem posDef_krigCovMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ) :
    (krigCovMatrix σ ℓ Θ).PosDef :=
  (posDef_krigCorrMatrix hℓ hΘ).smul (sq_pos_of_pos hσ)

/-- Combined node family on `Unit ⊕ Fin M` placing $\theta^*$ on `Sum.inl ()` and $\Theta$ on
`Sum.inr`. -/
def krigJointNode {E : Type*} {M : ℕ} (Θ : Fin M → E) (θStar : E) : Unit ⊕ Fin M → E :=
  Sum.elim (fun _ ↦ θStar) Θ

theorem krigJointNode_def {E : Type*} {M : ℕ} (Θ : Fin M → E) (θStar : E) :
    krigJointNode Θ θStar = Sum.elim (fun _ ↦ θStar) Θ := by rfl

@[simp, grind =]
theorem krigJointNode_inl {E : Type*} {M : ℕ} (Θ : Fin M → E) (θStar : E) (u : Unit) :
    krigJointNode Θ θStar (Sum.inl u) = θStar := by rfl

@[simp, grind =]
theorem krigJointNode_inr {E : Type*} {M : ℕ} (Θ : Fin M → E) (θStar : E) (i : Fin M) :
    krigJointNode Θ θStar (Sum.inr i) = Θ i := by rfl

/-- `krigJointNode Θ θStar` is injective whenever $\Theta$ is injective and
$\theta^* \notin \mathrm{range}\,\Theta$. -/
theorem injective_krigJointNode {E : Type*} {M : ℕ} {Θ : Fin M → E}
    (hΘ : Function.Injective Θ) {θStar : E} (hθStar : θStar ∉ Set.range Θ) :
    Function.Injective (krigJointNode Θ θStar) := by
  rintro (⟨⟩ | i) (⟨⟩ | j) hij
  · rfl
  · exact (hθStar ⟨j, hij.symm⟩).elim
  · exact (hθStar ⟨i, hij⟩).elim
  · exact congrArg Sum.inr (hΘ hij)

/-- Joint $(1 + M) \times (1 + M)$ correlation matrix on `Unit ⊕ Fin M` for $(y^*, \mathbf{y})$. -/
def krigJointCorr {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ) (Θ : Fin M → E)
    (θStar : E) : Matrix (Unit ⊕ Fin M) (Unit ⊕ Fin M) ℝ :=
  Matrix.of fun a b ↦ sqExpKernel ℓ (krigJointNode Θ θStar a) (krigJointNode Θ θStar b)

theorem krigJointCorr_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) :
    krigJointCorr ℓ Θ θStar = Matrix.of fun a b ↦
      sqExpKernel ℓ (krigJointNode Θ θStar a) (krigJointNode Θ θStar b) := by rfl

/-- Joint $(1 + M) \times (1 + M)$ Gaussian process covariance matrix
$\sigma^2 \mathbf{R}_{\mathrm{joint}}$ on `Unit ⊕ Fin M`, ordered with the predicted block `Unit`
first and the observed block `Fin M` second to match `condDistrib_multivariateGaussian`. -/
def krigJointCov {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ) (Θ : Fin M → E)
    (θStar : E) : Matrix (Unit ⊕ Fin M) (Unit ⊕ Fin M) ℝ :=
  σ ^ 2 • krigJointCorr ℓ Θ θStar

theorem krigJointCov_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) :
    krigJointCov σ ℓ Θ θStar = σ ^ 2 • krigJointCorr ℓ Θ θStar := by rfl

@[simp, grind =]
theorem krigJointCov_submatrix_inl_inl {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) (θStar : E) :
    (krigJointCov σ ℓ Θ θStar).submatrix Sum.inl Sum.inl = Matrix.of fun _ _ ↦ σ ^ 2 := by
  ext ⟨⟩ ⟨⟩; simp [krigJointCov_def, krigJointCorr_def]

@[simp, grind =]
theorem krigJointCov_submatrix_inl_inr {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) (θStar : E) :
    (krigJointCov σ ℓ Θ θStar).submatrix Sum.inl Sum.inr =
      Matrix.of fun _ j ↦ σ ^ 2 * krigCrossCorr ℓ Θ θStar j := by
  ext ⟨⟩ j; simp [krigJointCov_def, krigJointCorr_def, krigCrossCorr_apply]

@[simp, grind =]
theorem krigJointCov_submatrix_inr_inl {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) (θStar : E) :
    (krigJointCov σ ℓ Θ θStar).submatrix Sum.inr Sum.inl =
      Matrix.of fun i _ ↦ σ ^ 2 * krigCrossCorr ℓ Θ θStar i := by
  ext i ⟨⟩; simp [krigJointCov_def, krigJointCorr_def, krigCrossCorr_apply, sqExpKernel_symm]

@[simp, grind =]
theorem krigJointCov_submatrix_inr_inr {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) (θStar : E) :
    (krigJointCov σ ℓ Θ θStar).submatrix Sum.inr Sum.inr = krigCovMatrix σ ℓ Θ := by
  ext i j; simp [krigJointCov_def, krigJointCorr_def, krigCovMatrix_apply]

/-- Block-partitioned joint covariance matrix on `Fin M ⊕ Unit` in the paper's printed block order
$(\tilde{\mathbf{y}}^j, \tilde{y}_{ij}^*)$:
$\sigma^2 \begin{bmatrix} \mathbf{R} & r(\Theta, \theta^*) \\
r(\theta^*, \Theta) & 1 \end{bmatrix}$. -/
def krigPrintedJointCov {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℝ :=
  σ ^ 2 • Matrix.fromBlocks (krigCorrMatrix ℓ Θ)
    (Matrix.of fun i _ ↦ krigCrossCorr ℓ Θ θStar i)
    (Matrix.of fun _ j ↦ krigCrossCorr ℓ Θ θStar j) (Matrix.of fun _ _ ↦ 1)

theorem krigPrintedJointCov_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) :
    krigPrintedJointCov σ ℓ Θ θStar =
      σ ^ 2 • Matrix.fromBlocks (krigCorrMatrix ℓ Θ)
        (Matrix.of fun i _ ↦ krigCrossCorr ℓ Θ θStar i)
        (Matrix.of fun _ j ↦ krigCrossCorr ℓ Θ θStar j) (Matrix.of fun _ _ ↦ 1) := by rfl

/-- Exact block-permutation equivalence between `krigPrintedJointCov` on `Fin M ⊕ Unit` and
`krigJointCov` on `Unit ⊕ Fin M` via `Equiv.sumComm`. -/
theorem reindex_krigPrintedJointCov {E : Type*} [SeminormedAddCommGroup E] {M : ℕ}
    (σ ℓ : ℝ) (Θ : Fin M → E) (θStar : E) :
    Matrix.reindex (Equiv.sumComm (Fin M) Unit) (Equiv.sumComm (Fin M) Unit)
        (krigPrintedJointCov σ ℓ Θ θStar) = krigJointCov σ ℓ Θ θStar := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;>
    simp [krigPrintedJointCov_def, krigJointCov_def, krigJointCorr_def, sqExpKernel_symm]

/-- Positive semidefiniteness of `krigJointCov σ ℓ Θ θStar` for arbitrary $\sigma, \ell, \Theta$,
and $\theta^*$ (including repeated or on-sample query points). -/
theorem posSemidef_krigJointCov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (σ ℓ : ℝ) (Θ : Fin M → E) (θStar : E) :
    (krigJointCov σ ℓ Θ θStar).PosSemidef :=
  ((posSemidef_sqExpKernel ℓ).submatrix (krigJointNode Θ θStar)).smul (sq_nonneg σ)

/-- Strict positive definiteness of `krigJointCov σ ℓ Θ θStar` when $\sigma > 0$, $\ell > 0$,
$\Theta$ is injective, and $\theta^* \notin \mathrm{range}\,\Theta$. -/
theorem posDef_krigJointCov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    {θStar : E} (hθStar : θStar ∉ Set.range Θ) :
    (krigJointCov σ ℓ Θ θStar).PosDef :=
  ((isStrictlyPosDefKernel_sqExpKernel hℓ).posDef_of_injective
    (injective_krigJointNode hΘ hθStar)).smul (sq_pos_of_pos hσ)

end KrigingKernel

/-! ### 2. Conditional Gaussian Posterior, Exact Interpolation, and POD-Kriging Targets -/

section KrigingPosterior

/-- Kriging posterior predictive mean
$\mu_*(\theta^*) = r(\theta^*, \Theta)^\top \mathbf{R}^{-1} \mathbf{y}_{\mathrm{train}}$. -/
def krigPosteriorMean {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ) (Θ : Fin M → E)
    (yTrain : Fin M → ℝ) (θStar : E) : ℝ :=
  krigCrossCorr ℓ Θ θStar ⬝ᵥ ((krigCorrMatrix ℓ Θ)⁻¹ *ᵥ yTrain)

theorem krigPosteriorMean_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ)
    (Θ : Fin M → E) (yTrain : Fin M → ℝ) (θStar : E) :
    krigPosteriorMean ℓ Θ yTrain θStar =
      krigCrossCorr ℓ Θ θStar ⬝ᵥ ((krigCorrMatrix ℓ Θ)⁻¹ *ᵥ yTrain) := by rfl

/-- Kriging posterior predictive variance
$s^2(\theta^*) = \sigma^2 \bigl(1 - r(\theta^*, \Theta)^\top \mathbf{R}^{-1}
r(\theta^*, \Theta)\bigr)$. -/
def krigPosteriorVar {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ) (Θ : Fin M → E)
    (θStar : E) : ℝ :=
  σ ^ 2 * (1 - krigCrossCorr ℓ Θ θStar ⬝ᵥ ((krigCorrMatrix ℓ Θ)⁻¹ *ᵥ krigCrossCorr ℓ Θ θStar))

theorem krigPosteriorVar_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (σ ℓ : ℝ)
    (Θ : Fin M → E) (θStar : E) :
    krigPosteriorVar σ ℓ Θ θStar =
      σ ^ 2 * (1 - krigCrossCorr ℓ Θ θStar ⬝ᵥ
        ((krigCorrMatrix ℓ Θ)⁻¹ *ᵥ krigCrossCorr ℓ Θ θStar)) := by rfl

private lemma nonsing_inv_smul_of_posDef {M : ℕ} {R : Matrix (Fin M) (Fin M) ℝ} (hR : R.PosDef)
    {c : ℝ} (hc : c ≠ 0) : (c • R)⁻¹ = c⁻¹ • R⁻¹ := by
  have hunitR : IsUnit R.det := hR.det_pos.ne'.isUnit
  have hmul : (c • R) * (c⁻¹ • R⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv R hunitR]
  have hdet_smul : IsUnit (c • R).det := by
    rw [Matrix.det_smul, Fintype.card_fin]; exact (pow_ne_zero M hc).isUnit.mul hunitR
  calc (c • R)⁻¹ = (c • R)⁻¹ * ((c • R) * (c⁻¹ • R⁻¹)) := by rw [hmul, Matrix.mul_one]
    _ = ((c • R)⁻¹ * (c • R)) * (c⁻¹ • R⁻¹) := by rw [Matrix.mul_assoc]
    _ = c⁻¹ • R⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet_smul, Matrix.one_mul]

/-- Identification of the conditional Gaussian mean `EuclideanSpace.gaussianCondMean` of
`krigJointCov σ ℓ Θ θStar` with `krigPosteriorMean ℓ Θ` when $\sigma > 0$, $\ell > 0$, and
$\Theta$ is injective. -/
theorem gaussianCondMean_krigJointCov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (θStar : E) (x₂ : EuclideanSpace ℝ (Fin M)) :
    (0 : EuclideanSpace ℝ (Unit ⊕ Fin M)).gaussianCondMean (krigJointCov σ ℓ Θ θStar) x₂ =
      WithLp.toLp 2 (fun _ : Unit ↦ krigPosteriorMean ℓ Θ x₂.ofLp θStar) := by
  have hS₂₂ : ((krigJointCov σ ℓ Θ θStar).submatrix Sum.inr Sum.inr).PosDef := by
    rw [krigJointCov_submatrix_inr_inr]; exact posDef_krigCovMatrix hσ hℓ hΘ
  rw [EuclideanSpace.gaussianCondMean_of_posDef 0 hS₂₂ x₂]
  have h0_fst : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Unit ⊕ Fin M))).1 = 0 :=
    map_zero _ |> congrArg Prod.fst
  have h0_snd : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Unit ⊕ Fin M))).2 = 0 :=
    map_zero _ |> congrArg Prod.snd
  rw [h0_fst, h0_snd, zero_add, sub_zero, krigJointCov_submatrix_inl_inr,
    krigJointCov_submatrix_inr_inr, krigCovMatrix_def,
    nonsing_inv_smul_of_posDef (posDef_krigCorrMatrix hℓ hΘ) (pow_ne_zero 2 hσ.ne')]
  ext ⟨⟩
  let B := (Matrix.of fun _ : Unit ↦ fun j : Fin M ↦ σ ^ 2 * krigCrossCorr ℓ Θ θStar j) *
    ((σ ^ 2)⁻¹ • (krigCorrMatrix ℓ Θ)⁻¹)
  have htoLp : (B.toEuclideanLin x₂).ofLp = Matrix.mulVec B x₂.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) B x₂
  change (B.toEuclideanLin x₂).ofLp () = krigPosteriorMean ℓ Θ x₂.ofLp θStar
  rw [htoLp]; dsimp only [B]; rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    krigPosteriorMean_def]
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hσ.ne']

/-- Identification of the $1 \times 1$ conditional Gaussian covariance `Matrix.gaussianCondCov` of
`krigJointCov σ ℓ Θ θStar` with `krigPosteriorVar σ ℓ Θ θStar` for $\sigma \ge 0$, $\ell > 0$,
and injective $\Theta$. -/
theorem gaussianCondCov_krigJointCov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {σ ℓ : ℝ} (hσ : 0 ≤ σ) (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (θStar : E) :
    (krigJointCov σ ℓ Θ θStar).gaussianCondCov =
      Matrix.of fun _ _ : Unit ↦ krigPosteriorVar σ ℓ Θ θStar := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · ext ⟨⟩ ⟨⟩; simp [Matrix.gaussianCondCov_def, krigJointCov_def, krigPosteriorVar_def]
  · have hS₂₂ : ((krigJointCov σ ℓ Θ θStar).submatrix Sum.inr Sum.inr).PosDef := by
      rw [krigJointCov_submatrix_inr_inr]; exact posDef_krigCovMatrix hσ_pos hℓ hΘ
    have hsymmInv : ∀ i j : Fin M,
        (krigCorrMatrix ℓ Θ)⁻¹ j i = (krigCorrMatrix ℓ Θ)⁻¹ i j := fun i j ↦ by
      have ht : ((krigCorrMatrix ℓ Θ)⁻¹)ᵀ = (krigCorrMatrix ℓ Θ)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, (isSymm_krigCorrMatrix ℓ Θ).eq]
      exact congrFun (congrFun ht i) j
    rw [Matrix.gaussianCondCov_of_posDef hS₂₂, krigJointCov_submatrix_inl_inl,
      krigJointCov_submatrix_inl_inr, krigJointCov_submatrix_inr_inl,
      krigJointCov_submatrix_inr_inr, krigCovMatrix_def,
      nonsing_inv_smul_of_posDef (posDef_krigCorrMatrix hℓ hΘ) (pow_ne_zero 2 hσ_pos.ne')]
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      krigPosteriorVar_def, dotProduct, Matrix.mulVec]
    rw [mul_sub, mul_one]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymmInv j i]; field_simp [hσ_pos.ne']

/-- **Measure-Theoretic Kriging Conditional Distribution Theorem**: for any jointly Gaussian vector
$X$ on `EuclideanSpace ℝ (Unit ⊕ Fin M)` with law
`multivariateGaussian 0 (krigJointCov σ ℓ Θ θStar)` ($\ell > 0$, $\sigma \ge 0$, $\Theta$
injective), the regular conditional distribution `condDistrib` of $y^*$ given $\mathbf{y}$ agrees
almost everywhere with `gaussianCondKernel`, and for $\sigma > 0$ evaluates at every observation
`x₂` to $\mathcal{N}(\text{krigPosteriorMean},\, \text{krigPosteriorVar})$. -/
theorem condDistrib_krigJointCov {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℕ}
    (X : Ω → EuclideanSpace ℝ (Unit ⊕ Fin M)) {σ ℓ : ℝ} (hσ : 0 ≤ σ) (hℓ : 0 < ℓ)
    {Θ : Fin M → E} (hΘ : Function.Injective Θ) (θStar : E)
    (hX : HasLaw X (multivariateGaussian 0 (krigJointCov σ ℓ Θ θStar)) P) :
    (condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
          P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
        (0 : EuclideanSpace ℝ (Unit ⊕ Fin M)).gaussianCondKernel (krigJointCov σ ℓ Θ θStar)) ∧
      ((krigJointCov σ ℓ Θ θStar).gaussianCondCov =
        Matrix.of fun _ _ : Unit ↦ krigPosteriorVar σ ℓ Θ θStar) ∧
      (0 < σ → ∀ x₂ : EuclideanSpace ℝ (Fin M),
        (0 : EuclideanSpace ℝ (Unit ⊕ Fin M)).gaussianCondKernel (krigJointCov σ ℓ Θ θStar) x₂ =
          multivariateGaussian
            (WithLp.toLp 2 (fun _ : Unit ↦ krigPosteriorMean ℓ Θ x₂.ofLp θStar))
            (Matrix.of fun _ _ : Unit ↦ krigPosteriorVar σ ℓ Θ θStar)) := by
  refine ⟨TauCeti.Probability.condDistrib_multivariateGaussian X 0 hX
      (posSemidef_krigJointCov σ ℓ Θ θStar),
    gaussianCondCov_krigJointCov hσ hℓ hΘ θStar, fun hσ_pos x₂ ↦ ?_⟩
  rw [EuclideanSpace.gaussianCondKernel_apply, gaussianCondMean_krigJointCov hσ_pos hℓ hΘ θStar x₂,
    gaussianCondCov_krigJointCov hσ hℓ hΘ θStar]

/-- Cardinal basis vector identity: $\mathbf{R}^{-1} r(\Theta_m, \Theta) = e_m$ for $\ell > 0$ and
injective $\Theta$. -/
theorem krigCorrMatrix_inv_mulVec_krigCrossCorr_node {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E}
    (hΘ : Function.Injective Θ) (m : Fin M) :
    (krigCorrMatrix ℓ Θ)⁻¹ *ᵥ krigCrossCorr ℓ Θ (Θ m) = Pi.single m 1 := by
  have hPos : (krigCorrMatrix ℓ Θ).PosDef := posDef_krigCorrMatrix hℓ hΘ
  have hcol : krigCorrMatrix ℓ Θ *ᵥ Pi.single m 1 = krigCrossCorr ℓ Θ (Θ m) := by
    ext i; simp [Matrix.mulVec_single, sqExpKernel_symm ℓ (Θ i) (Θ m)]
  rw [← hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPos.det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- **Noise-Free Nodal Interpolation (Mean)**: at every training snapshot $\Theta_m$,
`krigPosteriorMean ℓ Θ yTrain (Θ m) = yTrain m` whenever $\ell > 0$ and $\Theta$ is injective. -/
theorem krigPosteriorMean_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (yTrain : Fin M → ℝ) (m : Fin M) : krigPosteriorMean ℓ Θ yTrain (Θ m) = yTrain m := by
  have hsymmInv : ((krigCorrMatrix ℓ Θ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_krigCorrMatrix ℓ Θ).eq]
  rw [krigPosteriorMean_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymmInv.eq,
    krigCorrMatrix_inv_mulVec_krigCrossCorr_node hℓ hΘ m, single_dotProduct, one_mul]

/-- **Noise-Free Nodal Interpolation (Zero Uncertainty)**: at every training snapshot $\Theta_m$,
`krigPosteriorVar σ ℓ Θ (Θ m) = 0` whenever $\ell > 0$ and $\Theta$ is injective. -/
theorem krigPosteriorVar_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (σ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (m : Fin M) : krigPosteriorVar σ ℓ Θ (Θ m) = 0 := by
  rw [krigPosteriorVar_def, krigCorrMatrix_inv_mulVec_krigCrossCorr_node hℓ hΘ m,
    dotProduct_single, mul_one, krigCrossCorr_apply, sqExpKernel_self, sub_self, mul_zero]

/-- Nonnegativity of `krigPosteriorVar σ ℓ Θ θStar` across all query points ($\ell > 0$, $\Theta$
injective). -/
theorem krigPosteriorVar_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (σ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (θStar : E) : 0 ≤ krigPosteriorVar σ ℓ Θ θStar := by
  have hcov := (posSemidef_krigJointCov |σ| ℓ Θ θStar).gaussianCondCov
  rw [gaussianCondCov_krigJointCov (abs_nonneg σ) hℓ hΘ θStar] at hcov
  simpa [krigPosteriorVar_def, sq_abs] using hcov.diag_nonneg (i := ())

/-- Strictly positive off-sample predictive variance: for $\sigma > 0$, $\ell > 0$, injective
$\Theta$, and $\theta^* \notin \mathrm{range}\,\Theta$, `0 < krigPosteriorVar σ ℓ Θ θStar`. -/
theorem krigPosteriorVar_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {σ ℓ : ℝ} (hσ : 0 < σ) (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    {θStar : E} (hθStar : θStar ∉ Set.range Θ) : 0 < krigPosteriorVar σ ℓ Θ θStar := by
  have hPD := (posDef_krigJointCov hσ hℓ hΘ hθStar).gaussianCondCov
  rw [gaussianCondCov_krigJointCov hσ.le hℓ hΘ θStar] at hPD
  simpa [Matrix.det_unique] using hPD.det_pos

/-- Prior-variance upper bound `krigPosteriorVar σ ℓ Θ θStar ≤ σ ^ 2` ($\ell > 0$, $\Theta$
injective). -/
theorem krigPosteriorVar_le_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (σ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (θStar : E) : krigPosteriorVar σ ℓ Θ θStar ≤ σ ^ 2 := by
  have hquad := (posDef_krigCorrMatrix hℓ hΘ).inv.posSemidef.dotProduct_mulVec_nonneg
    (krigCrossCorr ℓ Θ θStar)
  rw [star_trivial] at hquad; rw [krigPosteriorVar_def]; nlinarith [sq_nonneg σ]

/-- POD-Kriging training vector $\tilde{\mathbf{y}}^j \in \mathbb{R}^M$ for reduced mode $j$. -/
def podKrigTrainingTarget {nGrid M k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ)
    (Y : Matrix (Fin nGrid) (Fin M) ℝ) (j : Fin k) : Fin M → ℝ :=
  fun m ↦ reducedObservable Φ (fun x ↦ Y x m) j

theorem podKrigTrainingTarget_def {nGrid M k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ)
    (Y : Matrix (Fin nGrid) (Fin M) ℝ) (j : Fin k) :
    podKrigTrainingTarget Φ Y j = fun m ↦ reducedObservable Φ (fun x ↦ Y x m) j := by rfl

@[simp, grind =]
theorem podKrigTrainingTarget_apply {nGrid M k : ℕ} (Φ : Matrix (Fin nGrid) (Fin k) ℝ)
    (Y : Matrix (Fin nGrid) (Fin M) ℝ) (j : Fin k) (m : Fin M) :
    podKrigTrainingTarget Φ Y j m = reducedObservable Φ (fun x ↦ Y x m) j := by rfl

/-- Exact thin-SVD identity: when `D` is a compact SVD of the snapshot matrix $Y$ (`Y = U Σ Vᵀ`),
`podKrigTrainingTarget (extractPodBasis D hk) Y j` equals row $j$ of $\Sigma V^\top$. -/
theorem podKrigTrainingTarget_eq_svd_row {nGrid M r k : ℕ} {D : Matrix.CompactSVD nGrid M r}
    {Y : Matrix (Fin nGrid) (Fin M) ℝ} (hD : D.IsCompactSVD Y) (hk : k ≤ r)
    (j : Fin k) (m : Fin M) :
    podKrigTrainingTarget (extractPodBasis D hk) Y j m =
      D.s (Fin.castLE hk j) * D.V m (Fin.castLE hk j) := by
  obtain ⟨hU, _, _, hY⟩ := (Matrix.CompactSVD.isCompactSVD_iff D Y).mp hD
  rw [podKrigTrainingTarget_apply, reducedObservable_apply, hY]
  have hcol : ((extractPodBasis D hk)ᵀ *ᵥ fun x ↦ D.eval x m) j =
      ((extractPodBasis D hk)ᵀ * D.eval) j m := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hcol, extractPodBasis_def, Matrix.CompactSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hsubU : (D.U.submatrix id (Fin.castLE hk))ᵀ * D.U =
      (1 : Matrix (Fin r) (Fin r) ℝ).submatrix (Fin.castLE hk) id := by
    ext a b
    change (D.Uᵀ * D.U) (Fin.castLE hk a) b = (1 : Matrix (Fin r) (Fin r) ℝ) (Fin.castLE hk a) b
    rw [hU]
  rw [hsubU]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (Fin.castLE hk j)]
  · rw [Finset.sum_eq_single (Fin.castLE hk j)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro b _ hb
    have hzero : ∑ c : Fin r, (if Fin.castLE hk j = c then (1 : ℝ) else 0) *
        (if c = b then D.s c else 0) = 0 := Finset.sum_eq_zero fun c _ ↦ by
      by_cases hc : Fin.castLE hk j = c
      · subst hc; simp [hb.symm]
      · simp [hc]
    rw [hzero, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Exact nodal recovery of projected POD snapshots under POD + Kriging at every $\Theta_m$. -/
theorem podKrig_reconstruct_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {nGrid M k : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (Φ : Matrix (Fin nGrid) (Fin k) ℝ) (Y : Matrix (Fin nGrid) (Fin M) ℝ) (m : Fin M) :
    Φ *ᵥ (fun j ↦ krigPosteriorMean ℓ Θ (podKrigTrainingTarget Φ Y j) (Θ m)) =
      projectObservable Φ (fun x ↦ Y x m) := by
  rw [projectObservable_def, ← reducedObservable_def]; congr 1; ext j
  rw [krigPosteriorMean_node hℓ hΘ, podKrigTrainingTarget_apply]

end KrigingPosterior

/-! ### 3. Log Marginal Likelihood, Erratum 3 Disproof, Repaired Identity, and Variance MLE -/

section LogMarginalLikelihood

/-- Printed log marginal likelihood formula
$-\frac{1}{2}\mathbf{y}^\top \mathbf{R}^{-1}\mathbf{y} - \frac{1}{2}\log|\mathbf{R}| -
\frac{M}{2}\log(2\pi)$, which omits the variance hyperparameter $\sigma^2$. -/
def krigLogMLPrinted {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (y ⬝ᵥ (R⁻¹ *ᵥ y)) - (1 / 2 : ℝ) * Real.log R.det -
    ((M : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Repaired Gaussian log marginal likelihood
$-\frac{1}{2\sigma^2}\mathbf{y}^\top \mathbf{R}^{-1}\mathbf{y} - \frac{1}{2}\log|\mathbf{R}| -
\frac{M}{2}\log(\sigma^2) - \frac{M}{2}\log(2\pi)$ for covariance $\sigma^2 \mathbf{R}$. -/
def krigLogML {M : ℕ} (σSq : ℝ) (R : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ℝ :=
  -(1 / (2 * σSq)) * (y ⬝ᵥ (R⁻¹ *ᵥ y)) - (1 / 2 : ℝ) * Real.log R.det -
    ((M : ℝ) / 2) * Real.log σSq - ((M : ℝ) / 2) * Real.log (2 * Real.pi)

/-- At unit variance $\sigma^2 = 1$, `krigLogML 1 R y` coincides with `krigLogMLPrinted R y`. -/
theorem krigLogML_one {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    krigLogML 1 R y = krigLogMLPrinted R y := by
  simp only [krigLogML, krigLogMLPrinted, Real.log_one, mul_zero, sub_zero, mul_one]

/-- Exact covariance-rescaling bridge: for $\sigma^2 > 0$ and positive-definite $\mathbf{R}$,
`krigLogML σSq R y = krigLogMLPrinted (σSq • R) y`. -/
theorem krigLogML_eq_krigLogMLPrinted_cov {M : ℕ} {σSq : ℝ} (hσSq : 0 < σSq)
    {R : Matrix (Fin M) (Fin M) ℝ} (hR : R.PosDef) (y : Fin M → ℝ) :
    krigLogML σSq R y = krigLogMLPrinted (σSq • R) y := by
  simp only [krigLogML, krigLogMLPrinted, nonsing_inv_smul_of_posDef hR hσSq.ne',
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (pow_pos hσSq M).ne' hR.det_pos.ne', Real.log_pow]
  field_simp [hσSq.ne']; ring

/-- Strict positivity of `TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R)`. -/
theorem multivariateGaussianPDFReal_krig_pos {M : ℕ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R.PosDef) {σ : ℝ} (hσ : 0 < σ) (y : Fin M → ℝ) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R) (WithLp.toLp 2 y) :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos
    (hR.smul (sq_pos_of_pos hσ)).det_pos 0 (WithLp.toLp 2 y)

/-- **Measure-Theoretic Gaussian Log-Density Identity**: for positive-definite $\mathbf{R}$ and
$\sigma > 0$, $\log \mathrm{multivariateGaussianPDFReal}\,0\,(\sigma^2 \mathbf{R})\,y =
\mathrm{krigLogML}\,(\sigma^2)\,\mathbf{R}\,y$. -/
theorem log_multivariateGaussianPDFReal_eq_krigLogML {M : ℕ} {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R.PosDef) {σ : ℝ} (hσ : 0 < σ) (y : Fin M → ℝ) :
    0 < TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R) (WithLp.toLp 2 y) ∧
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R) (WithLp.toLp 2 y)) =
        krigLogML (σ ^ 2) R y := by
  refine ⟨multivariateGaussianPDFReal_krig_pos hR hσ y, ?_⟩
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hdetR : 0 < R.det := hR.det_pos
  have hdetS_eq : (σ ^ 2 • R).det = (σ ^ 2) ^ M * R.det := by rw [Matrix.det_smul, Fintype.card_fin]
  have hdetS : 0 < (σ ^ 2 • R).det := by rw [hdetS_eq]; positivity
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hf1 : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin M) : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hf2 : 0 < (σ ^ 2 • R).det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdetS _
  have hf3 : 0 < Real.exp
      (-⟪WithLp.toLp 2 y - 0, (σ ^ 2 • R)⁻¹.toEuclideanLin (WithLp.toLp 2 y - 0)⟫ / 2) :=
    Real.exp_pos _
  have hpdf_eval := congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def
    (0 : EuclideanSpace ℝ (Fin M)) (σ ^ 2 • R)) (WithLp.toLp 2 y)
  rw [hpdf_eval, Real.log_mul (mul_pos hf1 hf2).ne' hf3.ne', Real.log_mul hf1.ne' hf2.ne',
    Real.log_rpow h2pi, Real.log_rpow hdetS, Real.log_exp, Fintype.card_fin, hdetS_eq,
    Real.log_mul (pow_pos hσ2 M).ne' hdetR.ne', Real.log_pow, sub_zero,
    nonsing_inv_smul_of_posDef hR hσ2.ne']
  have hquad : ⟪WithLp.toLp 2 y, ((σ ^ 2)⁻¹ • R⁻¹).toEuclideanLin (WithLp.toLp 2 y)⟫ =
      (σ ^ 2)⁻¹ * (y ⬝ᵥ (R⁻¹ *ᵥ y)) := by
    have htoLp : (((σ ^ 2)⁻¹ • R⁻¹).toEuclideanLin (WithLp.toLp 2 y)).ofLp =
        ((σ ^ 2)⁻¹ • R⁻¹) *ᵥ y := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) ((σ ^ 2)⁻¹ • R⁻¹) (WithLp.toLp 2 y)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, htoLp, Matrix.smul_mulVec,
      smul_dotProduct, smul_eq_mul, WithLp.ofLp_toLp, dotProduct_comm]
  rw [hquad]; simp only [krigLogML]; field_simp [hσ2.ne']; ring

/-- Concrete distinct two-snapshot parameter configuration $\Theta = (0, e_0)$ in
`EuclideanSpace ℝ (Fin 1)` for Erratum 3. -/
def erratum3Nodes : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 1]

theorem erratum3Nodes_injective : Function.Injective erratum3Nodes := by
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · exfalso; have h0 := congrFun (congrArg WithLp.ofLp hij) 0; simp [erratum3Nodes] at h0
  · exfalso; have h0 := congrFun (congrArg WithLp.ofLp hij) 0; simp [erratum3Nodes] at h0
  · rfl

/-- **Erratum 3 Counterexample on Genuine Squared-Exponential Kriging Data**: for `erratum3Nodes`,
$\ell = 1 > 0$, $\sigma = 2$, and $\mathbf{y} = [1, 0]^\top$, the exact Gaussian log marginal
likelihood differs strictly from the printed formula `krigLogMLPrinted R y`. -/
theorem erratum3_logML_discrepancy :
    let R := krigCorrMatrix 1 erratum3Nodes
    let σ : ℝ := 2
    let y : Fin 2 → ℝ := ![1, 0]
    R.PosDef ∧
      0 < TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R) (WithLp.toLp 2 y) ∧
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 (σ ^ 2 • R) (WithLp.toLp 2 y)) ≠
        krigLogMLPrinted R y := by
  dsimp only
  set R := krigCorrMatrix 1 erratum3Nodes; set σ : ℝ := 2; set y : Fin 2 → ℝ := ![1, 0]
  have hR : R.PosDef := posDef_krigCorrMatrix zero_lt_one erratum3Nodes_injective
  obtain ⟨hpdf_pos, hlog_eq⟩ :=
    log_multivariateGaussianPDFReal_eq_krigLogML hR (by norm_num [σ] : (0 : ℝ) < σ) y
  refine ⟨hR, hpdf_pos, ?_⟩; rw [hlog_eq]; intro heq
  have hr2 : sqExpKernel 1 (erratum3Nodes 0) (erratum3Nodes 1) ^ 2 = Real.exp (-1) := by
    have hr_eq : sqExpKernel 1 (erratum3Nodes 0) (erratum3Nodes 1) = Real.exp (-1 / 2) := by
      rw [sqExpKernel_def]
      have hnorm : ‖erratum3Nodes 0 - erratum3Nodes 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [erratum3Nodes]
      rw [hnorm]; congr 1; norm_num
    rw [hr_eq, ← Real.exp_nat_mul]; congr 1; norm_num
  have hexp_neg1_lt_half : Real.exp (-1) < 1 / 2 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1)]
  have hdet_val : R.det = 1 - Real.exp (-1) := by
    rw [Matrix.det_fin_two]
    simp only [R, krigCorrMatrix_apply, sqExpKernel_self,
      sqExpKernel_symm 1 (erratum3Nodes 1) (erratum3Nodes 0)]; nlinarith [hr2]
  have hquad_val : y ⬝ᵥ (R⁻¹ *ᵥ y) = 1 / R.det := by
    have hcram : R *ᵥ ![1 / R.det,
        -sqExpKernel 1 (erratum3Nodes 0) (erratum3Nodes 1) / R.det] = y := by
      ext i; fin_cases i
      · change (R *ᵥ ![1 / R.det,
            -sqExpKernel 1 (erratum3Nodes 0) (erratum3Nodes 1) / R.det]) 0 = y 0
        simp only [R, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, krigCorrMatrix_apply,
          sqExpKernel_self, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd0 : R.det ≠ 0 := hR.det_pos.ne'
        field_simp [hd0]; rw [div_eq_one_iff_eq hd0]; linarith [hdet_val, hr2]
      · change (R *ᵥ ![1 / R.det,
            -sqExpKernel 1 (erratum3Nodes 0) (erratum3Nodes 1) / R.det]) 1 = y 1
        simp only [R, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, krigCorrMatrix_apply,
          sqExpKernel_self, sqExpKernel_symm 1 (erratum3Nodes 1) (erratum3Nodes 0),
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hv : R⁻¹ *ᵥ y =
        ![1 / R.det, -sqExpKernel 1 (erratum3Nodes 0) (erratum3Nodes 1) / R.det] := by
      rw [← hcram, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    simp [y, dotProduct, Fin.sum_univ_two, hv]
  have hquad_lt_two : y ⬝ᵥ (R⁻¹ *ᵥ y) < 2 := by
    rw [hquad_val]; exact (div_lt_iff₀ hR.det_pos).mpr (by linarith)
  have hlog4_gt : (3 / 4 : ℝ) < Real.log 4 := by
    have hexp_m : (1 / 4 : ℝ) < Real.exp (-3 / 4) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-3 / 4 : ℝ) ≠ 0)]
    have hexp_p : Real.exp (3 / 4) < 4 := by
      have hprod : Real.exp (3 / 4) * Real.exp (-3 / 4) = 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (3 / 4)]
    exact (Real.log_exp (3 / 4)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_p)
  have hdiff : krigLogML (σ ^ 2) R y - krigLogMLPrinted R y =
      (3 / 8 : ℝ) * (y ⬝ᵥ (R⁻¹ *ᵥ y)) - Real.log 4 := by
    simp only [krigLogML, krigLogMLPrinted, σ]; norm_num; ring
  have hzero : krigLogML (σ ^ 2) R y - krigLogMLPrinted R y = 0 := sub_eq_zero.mpr heq
  rw [hzero] at hdiff; linarith

/-- Closed-form maximum likelihood estimator
$\hat{\sigma}^2 = \frac{1}{M} \mathbf{y}^\top \mathbf{R}^{-1} \mathbf{y}$. -/
def krigVarianceMLE {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ℝ :=
  (y ⬝ᵥ (R⁻¹ *ᵥ y)) / (M : ℝ)

theorem krigVarianceMLE_def {M : ℕ} (R : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    krigVarianceMLE R y = (y ⬝ᵥ (R⁻¹ *ᵥ y)) / (M : ℝ) := by rfl

/-- Strict positivity of `krigVarianceMLE R y` when $M > 0$, $\mathbf{R}$ is positive definite, and
$\mathbf{y} \ne 0$. -/
theorem krigVarianceMLE_pos {M : ℕ} (hM : 0 < M) {R : Matrix (Fin M) (Fin M) ℝ} (hR : R.PosDef)
    {y : Fin M → ℝ} (hy : y ≠ 0) : 0 < krigVarianceMLE R y :=
  div_pos (by simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hR.inv).2 hy)
    (Nat.cast_pos.mpr hM)

/-- **Strict Global Optimality of the Kriging Variance MLE**: for $M > 0$, positive-definite
$\mathbf{R}$, and $\mathbf{y} \ne 0$, every $\sigma^2 > 0$ with $\sigma^2 \ne \hat{\sigma}^2$
satisfies `krigLogML σSq R y < krigLogML (krigVarianceMLE R y) R y`. -/
theorem krigLogML_lt_at_varianceMLE {M : ℕ} (hM : 0 < M) {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0) {σSq : ℝ} (hσSq : 0 < σSq)
    (hne : σSq ≠ krigVarianceMLE R y) :
    krigLogML σSq R y < krigLogML (krigVarianceMLE R y) R y := by
  set sHat := krigVarianceMLE R y
  have hsHat : 0 < sHat := krigVarianceMLE_pos hM hR hy
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hquad : y ⬝ᵥ (R⁻¹ *ᵥ y) = (M : ℝ) * sHat := by
    dsimp [sHat]; rw [krigVarianceMLE_def, mul_div_cancel₀ _ hM_pos.ne']
  set u := sHat / σSq
  have hu_pos : 0 < u := div_pos hsHat hσSq
  have hlog_ne0 : Real.log u ≠ 0 := fun h0 ↦ by
    have hexp := congrArg Real.exp h0
    rw [Real.exp_log hu_pos, Real.exp_zero] at hexp
    exact hne ((div_eq_one_iff_eq hσSq.ne').mp hexp).symm
  have hineq : 1 + Real.log u < u := by
    simpa [Real.exp_log hu_pos, add_comm] using Real.add_one_lt_exp hlog_ne0
  have hdiff : krigLogML sHat R y - krigLogML σSq R y =
      ((M : ℝ) / 2) * (u - 1 - Real.log u) := by
    simp only [krigLogML, hquad]; dsimp [u]; rw [Real.log_div hsHat.ne' hσSq.ne']
    field_simp [hsHat.ne', hσSq.ne']; ring
  linarith [mul_pos (by positivity : (0 : ℝ) < (M : ℝ) / 2) (by linarith : 0 < u - 1 - Real.log u)]

/-- Unique global maximizer characterization for `krigLogML` over $(0, \infty)$. -/
theorem isMaxOn_krigLogML_iff_eq_varianceMLE {M : ℕ} (hM : 0 < M) {R : Matrix (Fin M) (Fin M) ℝ}
    (hR : R.PosDef) {y : Fin M → ℝ} (hy : y ≠ 0) {σSq : ℝ} (hσSq : 0 < σSq) :
    IsMaxOn (fun τSq ↦ krigLogML τSq R y) (Set.Ioi 0) σSq ↔ σSq = krigVarianceMLE R y := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · by_contra hne
    have hle : krigLogML (krigVarianceMLE R y) R y ≤ krigLogML σSq R y :=
      hmax (krigVarianceMLE_pos hM hR hy)
    linarith [krigLogML_lt_at_varianceMLE hM hR hy hσSq hne]
  · rintro rfl τSq hτSq
    rcases eq_or_ne τSq (krigVarianceMLE R y) with rfl | hne
    · exact le_rfl
    · exact (krigLogML_lt_at_varianceMLE hM hR hy hτSq hne).le

end LogMarginalLikelihood

/-! ### 4. Ideal-Gas and Euler Closure Inconsistency of Direct POD + Kriging Interpolation -/

section ClosureInconsistency

/-- Generalized least-squares constant-mean estimate
$\hat{\mu} = (\mathbf{1}^\top \mathbf{R}^{-1} \mathbf{y}) / (\mathbf{1}^\top \mathbf{R}^{-1}
\mathbf{1})$ for the ordinary Kriging model $\tilde{y}(\theta) = \mu + z(\theta)$. -/
def ordinaryKrigMeanEstimate {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ)
    (Θ : Fin M → E) (yTrain : Fin M → ℝ) : ℝ :=
  ((fun _ : Fin M ↦ (1 : ℝ)) ⬝ᵥ ((krigCorrMatrix ℓ Θ)⁻¹ *ᵥ yTrain)) /
    ((fun _ : Fin M ↦ (1 : ℝ)) ⬝ᵥ ((krigCorrMatrix ℓ Θ)⁻¹ *ᵥ fun _ : Fin M ↦ (1 : ℝ)))

/-- Ordinary Kriging predictor $\hat{\mu} + r(\theta^*, \Theta)^\top \mathbf{R}^{-1}
(\mathbf{y} - \hat{\mu}\mathbf{1})$ corresponding to $\tilde{y}(\theta) = \mu + z(\theta)$. -/
def ordinaryKrigMean {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ) (Θ : Fin M → E)
    (yTrain : Fin M → ℝ) (θStar : E) : ℝ :=
  let μ := ordinaryKrigMeanEstimate ℓ Θ yTrain
  μ + krigPosteriorMean ℓ Θ (yTrain - fun _ ↦ μ) θStar

theorem ordinaryKrigMean_def {E : Type*} [SeminormedAddCommGroup E] {M : ℕ} (ℓ : ℝ)
    (Θ : Fin M → E) (yTrain : Fin M → ℝ) (θStar : E) :
    ordinaryKrigMean ℓ Θ yTrain θStar = ordinaryKrigMeanEstimate ℓ Θ yTrain +
      krigPosteriorMean ℓ Θ (yTrain - fun _ ↦ ordinaryKrigMeanEstimate ℓ Θ yTrain) θStar := by rfl

/-- Noise-free nodal interpolation of `ordinaryKrigMean` at every training snapshot $\Theta_m$. -/
theorem ordinaryKrigMean_node {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin M → E} (hΘ : Function.Injective Θ)
    (yTrain : Fin M → ℝ) (m : Fin M) : ordinaryKrigMean ℓ Θ yTrain (Θ m) = yTrain m := by
  rw [ordinaryKrigMean_def, krigPosteriorMean_node hℓ hΘ, Pi.sub_apply, add_sub_cancel]

private lemma injective_fin_two_of_ne {E : Type*} {Θ : Fin 2 → E} (hΘ : Θ 0 ≠ Θ 1) :
    Function.Injective Θ := by
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · exact (hΘ hij).elim
  · exact (hΘ hij.symm).elim
  · rfl

private lemma krigCorrMatrix_inv_ones_fin_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin 2 → E} (hΘ : Θ 0 ≠ Θ 1) :
    (krigCorrMatrix ℓ Θ)⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) =
      fun _ : Fin 2 ↦ (1 + sqExpKernel ℓ (Θ 0) (Θ 1))⁻¹ := by
  have hPos := posDef_krigCorrMatrix hℓ (injective_fin_two_of_ne hΘ)
  have h1r : 1 + sqExpKernel ℓ (Θ 0) (Θ 1) ≠ 0 :=
    (add_pos zero_lt_one (sqExpKernel_pos ℓ (Θ 0) (Θ 1))).ne'
  have hmul : krigCorrMatrix ℓ Θ *ᵥ (fun _ : Fin 2 ↦ (1 + sqExpKernel ℓ (Θ 0) (Θ 1))⁻¹) =
      fun _ : Fin 2 ↦ (1 : ℝ) := by
    ext i; fin_cases i
    · change (krigCorrMatrix ℓ Θ *ᵥ _) 0 = 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, krigCorrMatrix_apply,
        sqExpKernel_self]; field_simp [h1r]
    · change (krigCorrMatrix ℓ Θ *ᵥ _) 1 = 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, krigCorrMatrix_apply,
        sqExpKernel_self, sqExpKernel_symm ℓ (Θ 1) (Θ 0)]; field_simp [h1r]; ring
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPos.det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- Two-snapshot midpoint formula for `krigPosteriorMean`: at $\theta_{\mathrm{mid}} =
\frac{1}{2}(\Theta_0 + \Theta_1)$, both training snapshots receive equal positive weight
$w = r(\theta_{\mathrm{mid}}, \Theta_0; \ell) / (1 + r(\Theta_0, \Theta_1; \ell)) > 0$. -/
theorem krigPosteriorMean_midpoint_fin_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin 2 → E} (hΘ : Θ 0 ≠ Θ 1)
    (yTrain : Fin 2 → ℝ) :
    let θMid := (1 / 2 : ℝ) • (Θ 0 + Θ 1)
    krigPosteriorMean ℓ Θ yTrain θMid =
      (sqExpKernel ℓ θMid (Θ 0) / (1 + sqExpKernel ℓ (Θ 0) (Θ 1))) * (yTrain 0 + yTrain 1) := by
  intro θMid
  have hnorm : ‖θMid - Θ 1‖ = ‖θMid - Θ 0‖ := by
    have h0 : θMid - Θ 0 = (1 / 2 : ℝ) • (Θ 1 - Θ 0) := by dsimp [θMid]; module
    have h1 : θMid - Θ 1 = (1 / 2 : ℝ) • (Θ 0 - Θ 1) := by dsimp [θMid]; module
    rw [h0, h1, norm_smul, norm_smul, norm_sub_rev]
  have hcross : krigCrossCorr ℓ Θ θMid =
      sqExpKernel ℓ θMid (Θ 0) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i; fin_cases i
    · change sqExpKernel ℓ θMid (Θ 0) = sqExpKernel ℓ θMid (Θ 0) * 1; rw [mul_one]
    · change sqExpKernel ℓ θMid (Θ 1) = sqExpKernel ℓ θMid (Θ 0) * 1
      rw [mul_one, sqExpKernel_def, sqExpKernel_def, hnorm]
  have hsymmInv : ((krigCorrMatrix ℓ Θ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_krigCorrMatrix ℓ Θ).eq]
  rw [krigPosteriorMean_def, hcross, smul_dotProduct, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsymmInv.eq, krigCorrMatrix_inv_ones_fin_two hℓ hΘ]
  simp only [smul_eq_mul, dotProduct, Fin.sum_univ_two]; ring

/-- Two-snapshot midpoint formula for `ordinaryKrigMean`: at $\theta_{\mathrm{mid}} =
\frac{1}{2}(\Theta_0 + \Theta_1)$, `ordinaryKrigMean ℓ Θ yTrain θMid = (yTrain 0 + yTrain 1) / 2`
for every $\ell > 0$ and $\Theta_0 \ne \Theta_1$. -/
theorem ordinaryKrigMean_midpoint_fin_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin 2 → E} (hΘ : Θ 0 ≠ Θ 1)
    (yTrain : Fin 2 → ℝ) :
    ordinaryKrigMean ℓ Θ yTrain ((1 / 2 : ℝ) • (Θ 0 + Θ 1)) = (yTrain 0 + yTrain 1) / 2 := by
  have hsymmInv : ((krigCorrMatrix ℓ Θ)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_krigCorrMatrix ℓ Θ).eq]
  set c := (1 + sqExpKernel ℓ (Θ 0) (Θ 1))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (add_pos zero_lt_one (sqExpKernel_pos ℓ (Θ 0) (Θ 1))).ne'
  have hμ : ordinaryKrigMeanEstimate ℓ Θ yTrain = (yTrain 0 + yTrain 1) / 2 := by
    unfold ordinaryKrigMeanEstimate
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymmInv.eq,
      krigCorrMatrix_inv_ones_fin_two hℓ hΘ]
    simp only [dotProduct, Fin.sum_univ_two]
    change (c * yTrain 0 + c * yTrain 1) / (1 * c + 1 * c) = (yTrain 0 + yTrain 1) / 2
    rw [show c * yTrain 0 + c * yTrain 1 = (yTrain 0 + yTrain 1) * c by ring,
      show 1 * c + 1 * c = 2 * c by ring, mul_div_mul_right _ _ hc]
  rw [ordinaryKrigMean_def, hμ, krigPosteriorMean_midpoint_fin_two hℓ hΘ]
  simp only [Pi.sub_apply]; ring

/-- **Ideal-Gas Law Inconsistency of Direct Kriging Interpolation**: for any two distinct parameter
snapshots $\Theta_0 \ne \Theta_1$, lengthscale $\ell > 0$, gas constant $R_{\mathrm{gas}} \ne 0$,
and ideal-gas states $(s_1, T_1)$ and $(s_2, T_2)$ satisfying `IsIdealGasState`, independent
ordinary Kriging interpolation of $(\rho, u, v, p)$ and $T$ at the midpoint
$\frac{1}{2}(\Theta_0 + \Theta_1)$ violates `IsIdealGasState` whenever
$(\rho_1 - \rho_2)(T_1 - T_2) \ne 0$. -/
theorem not_isIdealGasState_ordinaryKrig_midpoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin 2 → E} (hΘ : Θ 0 ≠ Θ 1)
    {Rgas T₁ T₂ : ℝ} (hRgas : Rgas ≠ 0) {s₁ s₂ : EulerPrimState}
    (hs₁ : IsIdealGasState Rgas T₁ s₁) (hs₂ : IsIdealGasState Rgas T₂ s₂)
    (hCross : (s₁.rho - s₂.rho) * (T₁ - T₂) ≠ 0) :
    let θMid := (1 / 2 : ℝ) • (Θ 0 + Θ 1)
    let sMid : EulerPrimState :=
      ⟨ordinaryKrigMean ℓ Θ ![s₁.rho, s₂.rho] θMid, ordinaryKrigMean ℓ Θ ![s₁.u, s₂.u] θMid,
       ordinaryKrigMean ℓ Θ ![s₁.v, s₂.v] θMid, ordinaryKrigMean ℓ Θ ![s₁.p, s₂.p] θMid⟩
    let TMid := ordinaryKrigMean ℓ Θ ![T₁, T₂] θMid
    ¬ IsIdealGasState Rgas TMid sMid := by
  intro θMid sMid TMid hMid
  rw [isIdealGasState_iff] at hs₁ hs₂ hMid
  have hρ : sMid.rho = (s₁.rho + s₂.rho) / 2 := ordinaryKrigMean_midpoint_fin_two hℓ hΘ _
  have hp : sMid.p = (s₁.p + s₂.p) / 2 := ordinaryKrigMean_midpoint_fin_two hℓ hΘ _
  have hT : TMid = (T₁ + T₂) / 2 := ordinaryKrigMean_midpoint_fin_two hℓ hΘ _
  have hident : sMid.p - sMid.rho * Rgas * TMid =
      (Rgas / 4) * ((s₁.rho - s₂.rho) * (T₁ - T₂)) := by rw [hp, hρ, hT, hs₁, hs₂]; ring
  rw [hMid, sub_self] at hident
  exact hCross ((mul_eq_zero.mp hident.symm).resolve_left (div_ne_zero hRgas (by norm_num)))

/-- Concrete positive-density, positive-temperature dry-air witness ($R_{\mathrm{gas}} = 287$,
$(\rho_1, T_1) = (1, 300)$, $(\rho_2, T_2) = (2, 400)$) showing that both ordinary Kriging and
zero-mean Kriging violate `IsIdealGasState` at the midpoint while preserving $\rho, T > 0$. -/
theorem idealGasAirWitness_not_isIdealGasState :
    let Rgas : ℝ := 287
    let s₁ : EulerPrimState := ⟨1, 100, 10, 86100⟩
    let s₂ : EulerPrimState := ⟨2, 100, 10, 229600⟩
    let Θ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, (4 : ℝ) • EuclideanSpace.single 0 1]
    let θMid := (1 / 2 : ℝ) • (Θ 0 + Θ 1)
    let sOrd : EulerPrimState :=
      ⟨ordinaryKrigMean 1 Θ ![s₁.rho, s₂.rho] θMid, ordinaryKrigMean 1 Θ ![s₁.u, s₂.u] θMid,
       ordinaryKrigMean 1 Θ ![s₁.v, s₂.v] θMid, ordinaryKrigMean 1 Θ ![s₁.p, s₂.p] θMid⟩
    let TOrd := ordinaryKrigMean 1 Θ ![300, 400] θMid
    let sZero : EulerPrimState :=
      ⟨krigPosteriorMean 1 Θ ![s₁.rho, s₂.rho] θMid, krigPosteriorMean 1 Θ ![s₁.u, s₂.u] θMid,
       krigPosteriorMean 1 Θ ![s₁.v, s₂.v] θMid, krigPosteriorMean 1 Θ ![s₁.p, s₂.p] θMid⟩
    let TZero := krigPosteriorMean 1 Θ ![300, 400] θMid
    IsIdealGasState Rgas 300 s₁ ∧ IsIdealGasState Rgas 400 s₂ ∧
      0 < sOrd.rho ∧ 0 < TOrd ∧ ¬ IsIdealGasState Rgas TOrd sOrd ∧
      0 < sZero.rho ∧ 0 < TZero ∧ ¬ IsIdealGasState Rgas TZero sZero := by
  dsimp only
  set Θ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, (4 : ℝ) • EuclideanSpace.single 0 1]
  set θMid := (1 / 2 : ℝ) • (Θ 0 + Θ 1)
  have hΘ : Θ 0 ≠ Θ 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [Θ] at h0
  have hs₁ : IsIdealGasState 287 300 ⟨1, 100, 10, 86100⟩ := by rw [isIdealGasState_iff]; norm_num
  have hs₂ : IsIdealGasState 287 400 ⟨2, 100, 10, 229600⟩ := by rw [isIdealGasState_iff]; norm_num
  have hOrd_not := not_isIdealGasState_ordinaryKrig_midpoint zero_lt_one hΘ
    (by norm_num : (287 : ℝ) ≠ 0) hs₁ hs₂ (by norm_num)
  have hOrd_rho : 0 < ordinaryKrigMean 1 Θ ![1, 2] θMid := by
    rw [ordinaryKrigMean_midpoint_fin_two zero_lt_one hΘ]; norm_num
  have hOrd_T : 0 < ordinaryKrigMean 1 Θ ![300, 400] θMid := by
    rw [ordinaryKrigMean_midpoint_fin_two zero_lt_one hΘ]; norm_num
  set w := sqExpKernel 1 θMid (Θ 0) / (1 + sqExpKernel 1 (Θ 0) (Θ 1))
  have hw_pos : 0 < w := div_pos (sqExpKernel_pos 1 θMid (Θ 0))
    (add_pos zero_lt_one (sqExpKernel_pos 1 (Θ 0) (Θ 1)))
  have hc_lt : sqExpKernel 1 θMid (Θ 0) < 1 / 4 := by
    have hc_eq : sqExpKernel 1 θMid (Θ 0) = Real.exp (-2) := by
      rw [sqExpKernel_def]
      have hn : ‖θMid - Θ 0‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq]; simp [θMid, Θ]; norm_num
      rw [hn]; congr 1; norm_num
    rw [hc_eq]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hprod : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-2)]
  have hw_lt : w < 1 / 4 := by
    dsimp [w]
    have hden : 1 < 1 + sqExpKernel 1 (Θ 0) (Θ 1) := by linarith [sqExpKernel_pos 1 (Θ 0) (Θ 1)]
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  have hZ_rho : krigPosteriorMean 1 Θ ![1, 2] θMid = 3 * w := by
    rw [krigPosteriorMean_midpoint_fin_two zero_lt_one hΘ]; dsimp [w]; ring
  have hZ_T : krigPosteriorMean 1 Θ ![300, 400] θMid = 700 * w := by
    rw [krigPosteriorMean_midpoint_fin_two zero_lt_one hΘ]; dsimp [w]; ring
  have hZ_p : krigPosteriorMean 1 Θ ![86100, 229600] θMid = 315700 * w := by
    rw [krigPosteriorMean_midpoint_fin_two zero_lt_one hΘ]; dsimp [w]; ring
  refine ⟨hs₁, hs₂, hOrd_rho, hOrd_T, hOrd_not, by linarith, by linarith, ?_⟩
  rw [isIdealGasState_iff]; dsimp only; rw [hZ_p, hZ_rho, hZ_T]; intro heq; nlinarith

private def twoColMatrix (q₁ q₂ : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 2) ℝ :=
  Matrix.of fun x j ↦ if j = 0 then q₁ x else q₂ x

private lemma twoModePodBasis_exists {y₁ y₂ : Fin 8 → ℝ}
    (hy₁0 : y₁ 0 = 1) (hy₁1 : y₁ 1 = 1) (hy₂0 : y₂ 0 = 2) (hy₂1 : y₂ 1 = 1) :
    ∃ Φ : Matrix (Fin 8) (Fin 2) ℝ, Φ.IsOrthonormalCols ∧
      projectObservable Φ y₁ = y₁ ∧ projectObservable Φ y₂ = y₂ := by
  set s₁ := y₁ ⬝ᵥ y₁
  have hs₁_pos : 0 < s₁ := by
    have h0 : y₁ 0 ^ 2 ≤ ∑ i : Fin 8, y₁ i * y₁ i := by
      simpa [sq] using Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (y₁ i)) (Finset.mem_univ 0)
    dsimp [s₁, dotProduct]; nlinarith
  set n₁ := Real.sqrt s₁
  have hn₁_pos : 0 < n₁ := Real.sqrt_pos.mpr hs₁_pos
  set q₁ := n₁⁻¹ • y₁
  have hq₁_norm : q₁ ⬝ᵥ q₁ = 1 := by
    dsimp [q₁]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : n₁ * n₁ = s₁ := Real.mul_self_sqrt hs₁_pos.le
    change n₁⁻¹ * (n₁⁻¹ * s₁) = 1; field_simp [hn₁_pos.ne']; linarith
  set c := q₁ ⬝ᵥ y₂
  set w₂ := y₂ - c • q₁
  have hw₂_ne : w₂ ≠ 0 := fun hw0 ↦ by
    have hy₂_eq : y₂ = (c * n₁⁻¹) • y₁ := by
      rw [sub_eq_zero.mp hw0]; dsimp [q₁]; rw [smul_smul]
    have hc0 := congrFun hy₂_eq 0; have hc1 := congrFun hy₂_eq 1
    simp only [Pi.smul_apply, smul_eq_mul, hy₁0, hy₁1, hy₂0, hy₂1] at hc0 hc1; linarith
  have hq₁_w₂ : q₁ ⬝ᵥ w₂ = 0 := by
    dsimp [w₂]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hq₁_norm, mul_one]
    exact sub_self c
  set s₂ := w₂ ⬝ᵥ w₂
  have hs₂_pos : 0 < s₂ := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w₂ i))
    fun h0 ↦ hw₂_ne (dotProduct_self_eq_zero.mp h0.symm)
  set n₂ := Real.sqrt s₂
  have hn₂_pos : 0 < n₂ := Real.sqrt_pos.mpr hs₂_pos
  set q₂ := n₂⁻¹ • w₂
  have hq₂_norm : q₂ ⬝ᵥ q₂ = 1 := by
    dsimp [q₂]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hsq : n₂ * n₂ = s₂ := Real.mul_self_sqrt hs₂_pos.le
    change n₂⁻¹ * (n₂⁻¹ * s₂) = 1; field_simp [hn₂_pos.ne']; linarith
  have hq₁_q₂ : q₁ ⬝ᵥ q₂ = 0 := by dsimp [q₂]; rw [dotProduct_smul, smul_eq_mul, hq₁_w₂, mul_zero]
  have hq₂_q₁ : q₂ ⬝ᵥ q₁ = 0 := by rw [dotProduct_comm, hq₁_q₂]
  let Φ := twoColMatrix q₁ q₂
  have hOrtho : Φ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a <;> fin_cases b
    · simpa [Φ, twoColMatrix, Matrix.mul_apply, dotProduct] using hq₁_norm
    · simpa [Φ, twoColMatrix, Matrix.mul_apply, dotProduct] using hq₁_q₂
    · simpa [Φ, twoColMatrix, Matrix.mul_apply, dotProduct] using hq₂_q₁
    · simpa [Φ, twoColMatrix, Matrix.mul_apply, dotProduct] using hq₂_norm
  have hy₁_span : Φ *ᵥ ![n₁, 0] = y₁ := by
    ext x; simp only [Φ, twoColMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero]
    change (n₁⁻¹ * y₁ x) * n₁ = y₁ x; field_simp [hn₁_pos.ne']
  have hy₂_span : Φ *ᵥ ![c, n₂] = y₂ := by
    ext x; simp only [Φ, twoColMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    change q₁ x * c + (n₂⁻¹ * w₂ x) * n₂ = y₂ x
    have hw_val : (n₂⁻¹ * w₂ x) * n₂ = w₂ x := by field_simp [hn₂_pos.ne']
    rw [hw_val]; change q₁ x * c + (y₂ x - c * q₁ x) = y₂ x; ring
  refine ⟨Φ, hOrtho, ?_, ?_⟩
  · rw [← hy₁_span, projectObservable_def, ← reducedObservable_def,
      reducedObservable_mulVec_of_isOrthonormalCols hOrtho]
  · rw [← hy₂_span, projectObservable_def, ← reducedObservable_def,
      reducedObservable_mulVec_of_isOrthonormalCols hOrtho]

/-- **Failure of POD + Kriging to Preserve Compressible Euler Observable Closure**: for two
admissible 2D Euler states $s_1 = (1, 1, 1, 100000)$ and $s_2 = (1, 2, 1, 100000)$ whose lifted
8-observable vectors $y_1, y_2$ satisfy `IsClosedEulerObs gammaAir` and lie in the column space of
an orthonormal POD basis $\Phi \in \mathbb{R}^{8 \times 2}$, POD + Kriging at
$\frac{1}{2}(\Theta_0 + \Theta_1)$ ($\ell > 0$, $\Theta_0 \ne \Theta_1$) violates closure. -/
theorem eulerPodKrigMidpoint_closureResidual_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ℓ : ℝ} (hℓ : 0 < ℓ) {Θ : Fin 2 → E} (hΘ : Θ 0 ≠ Θ 1) :
    let s₁ : EulerPrimState := ⟨1, 1, 1, 100000⟩
    let s₂ : EulerPrimState := ⟨1, 2, 1, 100000⟩
    let y₁ := eulerObservables gammaAir s₁
    let y₂ := eulerObservables gammaAir s₂
    let Y : Matrix (Fin 8) (Fin 2) ℝ := Matrix.of fun x m ↦ if m = 0 then y₁ x else y₂ x
    ∃ Φ : Matrix (Fin 8) (Fin 2) ℝ,
      Φ.IsOrthonormalCols ∧ IsAdmissibleEulerState s₁ ∧ IsAdmissibleEulerState s₂ ∧
      IsClosedEulerObs gammaAir y₁ ∧ IsClosedEulerObs gammaAir y₂ ∧
      projectObservable Φ y₁ = y₁ ∧ projectObservable Φ y₂ = y₂ ∧
      let θMid := (1 / 2 : ℝ) • (Θ 0 + Θ 1)
      let yMid := Φ *ᵥ fun j ↦ krigPosteriorMean ℓ Θ (podKrigTrainingTarget Φ Y j) θMid
      eulerClosureResidual gammaAir yMid ≠ 0 ∧ ¬ IsClosedEulerObs gammaAir yMid := by
  dsimp only
  set s₁ : EulerPrimState := ⟨1, 1, 1, 100000⟩; set s₂ : EulerPrimState := ⟨1, 2, 1, 100000⟩
  set y₁ := eulerObservables gammaAir s₁; set y₂ := eulerObservables gammaAir s₂
  set Y : Matrix (Fin 8) (Fin 2) ℝ := Matrix.of fun x m ↦ if m = 0 then y₁ x else y₂ x
  have hs₁ : IsAdmissibleEulerState s₁ := by rw [isAdmissibleEulerState_iff]; norm_num [s₁]
  have hs₂ : IsAdmissibleEulerState s₂ := by rw [isAdmissibleEulerState_iff]; norm_num [s₂]
  have hc₁ : IsClosedEulerObs gammaAir y₁ := isClosedEulerObs_observables gammaAir_gt_one.ne' hs₁
  have hc₂ : IsClosedEulerObs gammaAir y₂ := isClosedEulerObs_observables gammaAir_gt_one.ne' hs₂
  have hy₁ : y₁ 0 = 1 ∧ y₁ 1 = 1 ∧ y₁ 2 = 1 ∧ y₁ 4 = 1 := by simp [y₁, s₁]
  have hy₂ : y₂ 0 = 2 ∧ y₂ 1 = 1 ∧ y₂ 2 = 2 ∧ y₂ 4 = 4 := by simp [y₂, s₂]; norm_num
  obtain ⟨Φ, hOrtho, hproj₁, hproj₂⟩ := twoModePodBasis_exists hy₁.1 hy₁.2.1 hy₂.1 hy₂.2.1
  refine ⟨Φ, hOrtho, hs₁, hs₂, hc₁, hc₂, hproj₁, hproj₂, ?_⟩
  set θMid := (1 / 2 : ℝ) • (Θ 0 + Θ 1)
  set w := sqExpKernel ℓ θMid (Θ 0) / (1 + sqExpKernel ℓ (Θ 0) (Θ 1))
  have hw_pos : 0 < w := div_pos (sqExpKernel_pos ℓ θMid (Θ 0))
    (add_pos zero_lt_one (sqExpKernel_pos ℓ (Θ 0) (Θ 1)))
  have hyMid_eq : (Φ *ᵥ fun j ↦ krigPosteriorMean ℓ Θ (podKrigTrainingTarget Φ Y j) θMid) =
      w • (y₁ + y₂) := by
    have hvec : (fun j ↦ krigPosteriorMean ℓ Θ (podKrigTrainingTarget Φ Y j) θMid) =
        w • (reducedObservable Φ y₁ + reducedObservable Φ y₂) := by
      ext j; rw [krigPosteriorMean_midpoint_fin_two hℓ hΘ]
      have hY0 : (fun x ↦ Y x 0) = y₁ := rfl
      have hY1 : (fun x ↦ Y x 1) = y₂ := rfl
      rw [podKrigTrainingTarget_apply, podKrigTrainingTarget_apply, hY0, hY1]; rfl
    have hp₁ : Φ *ᵥ reducedObservable Φ y₁ = y₁ := by
      rwa [projectObservable_def, ← reducedObservable_def] at hproj₁
    have hp₂ : Φ *ᵥ reducedObservable Φ y₂ = y₂ := by
      rwa [projectObservable_def, ← reducedObservable_def] at hproj₂
    rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_add, hp₁, hp₂]
  have hres0 : eulerClosureResidual gammaAir (w • (y₁ + y₂)) 0 ≠ 0 := by
    rw [eulerClosureResidual_zero]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hy₁.1, hy₁.2.1, hy₁.2.2.1, hy₁.2.2.2,
      hy₂.1, hy₂.2.1, hy₂.2.2.1, hy₂.2.2.2]
    have hw_ne : w ≠ 0 := hw_pos.ne'
    have hval : w * (1 + 4) - w * (1 + 2) * (w * (1 + 2)) / (w * (1 + 1)) = w / 2 := by
      field_simp [hw_ne]; ring
    rw [hval]; positivity
  have hres_ne : eulerClosureResidual gammaAir
      (Φ *ᵥ fun j ↦ krigPosteriorMean ℓ Θ (podKrigTrainingTarget Φ Y j) θMid) ≠ 0 := by
    rw [hyMid_eq]; exact fun h0 ↦ hres0 (congrFun h0 0)
  exact ⟨hres_ne, fun hcl ↦ hres_ne (isClosedEulerObs_iff.mp hcl).2.2.2⟩

end ClosureInconsistency

/-! ### 5. Aerodynamic Inverse Design under CST Box Constraints and Petrov–Galerkin ROM -/

section InverseDesign

/-- Surface pressure-coefficient tracking objective $\frac{1}{2}\|C_P - C_P^*\|_2^2$. -/
def inverseDesignObjective {nSurf : ℕ} (cpTarget cpEval : Fin nSurf → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (cpEval - cpTarget)‖ ^ 2

theorem inverseDesignObjective_def {nSurf : ℕ} (cpTarget cpEval : Fin nSurf → ℝ) :
    inverseDesignObjective cpTarget cpEval =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (cpEval - cpTarget)‖ ^ 2 := by rfl

/-- Sum-of-squares expansion of `inverseDesignObjective`. -/
theorem inverseDesignObjective_eq_half_sum_sq {nSurf : ℕ} (cpTarget cpEval : Fin nSurf → ℝ) :
    inverseDesignObjective cpTarget cpEval =
      (1 / 2 : ℝ) * ∑ i : Fin nSurf, (cpEval i - cpTarget i) ^ 2 := by
  rw [inverseDesignObjective_def, EuclideanSpace.real_norm_sq_eq]; rfl

/-- Nonnegativity of `inverseDesignObjective`. -/
theorem inverseDesignObjective_nonneg {nSurf : ℕ} (cpTarget cpEval : Fin nSurf → ℝ) :
    0 ≤ inverseDesignObjective cpTarget cpEval := by rw [inverseDesignObjective_def]; positivity

/-- `inverseDesignObjective cpTarget cpEval = 0` holds iff `cpEval = cpTarget`. -/
@[simp, grind =]
theorem inverseDesignObjective_eq_zero_iff {nSurf : ℕ} (cpTarget cpEval : Fin nSurf → ℝ) :
    inverseDesignObjective cpTarget cpEval = 0 ↔ cpEval = cpTarget := by
  rw [inverseDesignObjective_eq_half_sum_sq, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by rw [h, sub_self, sq, mul_zero]⟩

/-- Continuity of `cpEval ↦ inverseDesignObjective cpTarget cpEval`. -/
theorem continuous_inverseDesignObjective {nSurf : ℕ} (cpTarget : Fin nSurf → ℝ) :
    Continuous (inverseDesignObjective cpTarget) := by
  rw [funext (inverseDesignObjective_eq_half_sum_sq cpTarget)]; fun_prop

/-- Full-order inverse-design feasible set
$\{(u, \theta) \mid R(u, \theta) = 0 \land \theta \in \mathrm{cstPerturbBox}\,\delta\,A_0\}$. -/
def fomInverseFeasibleSet {n nState nEq : ℕ} (δ : ℝ) (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ)
    (R : (Fin nState → ℝ) → Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ)) :
    Set ((Fin nState → ℝ) × Matrix (Fin 2) (Fin (n + 1)) ℝ) :=
  {p | R p.1 p.2 = 0 ∧ p.2 ∈ cstPerturbBox δ A₀}

@[simp, grind =]
theorem mem_fomInverseFeasibleSet_iff {n nState nEq : ℕ} {δ : ℝ}
    {A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ}
    {R : (Fin nState → ℝ) → Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ)}
    {p : (Fin nState → ℝ) × Matrix (Fin 2) (Fin (n + 1)) ℝ} :
    p ∈ fomInverseFeasibleSet δ A₀ R ↔ R p.1 p.2 = 0 ∧ p.2 ∈ cstPerturbBox δ A₀ := Iff.rfl

/-- Petrov–Galerkin ROM inverse-design feasible set
$\{(\tilde{y}, \theta) \mid \Psi(\theta)^\top (A(\theta)\Phi(\theta)\tilde{y} - f(\theta)) = 0
\land \theta \in \mathrm{cstPerturbBox}\,\delta\,A_0\}$. -/
def romInverseFeasibleSet {n nEq nFull k : ℕ} (δ : ℝ) (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ)
    (A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ)
    (f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ)) :
    Set ((Fin k → ℝ) × Matrix (Fin 2) (Fin (n + 1)) ℝ) :=
  {p | (petrovGalerkinTestBasis (A p.2) (Φ p.2))ᵀ *ᵥ (A p.2 *ᵥ (Φ p.2 *ᵥ p.1) - f p.2) = 0 ∧
    p.2 ∈ cstPerturbBox δ A₀}

@[simp, grind =]
theorem mem_romInverseFeasibleSet_iff {n nEq nFull k : ℕ} {δ : ℝ}
    {A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ}
    {Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ}
    {f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ)}
    {p : (Fin k → ℝ) × Matrix (Fin 2) (Fin (n + 1)) ℝ} :
    p ∈ romInverseFeasibleSet δ A₀ A Φ f ↔
      (petrovGalerkinTestBasis (A p.2) (Φ p.2))ᵀ *ᵥ (A p.2 *ᵥ (Φ p.2 *ᵥ p.1) - f p.2) = 0 ∧
        p.2 ∈ cstPerturbBox δ A₀ := Iff.rfl

/-- Equivalence of the Petrov–Galerkin ROM equality constraint with
$\tilde{B}(\theta) \tilde{y} = \tilde{f}(\theta)$. -/
theorem romInverseConstraint_iff_normalEq {n nEq nFull k : ℕ}
    (A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ)
    (f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ))
    (θ : Matrix (Fin 2) (Fin (n + 1)) ℝ) (yRed : Fin k → ℝ) :
    (petrovGalerkinTestBasis (A θ) (Φ θ))ᵀ *ᵥ (A θ *ᵥ (Φ θ *ᵥ yRed) - f θ) = 0 ↔
      reducedNormalMatrix (A θ) (Φ θ) *ᵥ yRed = reducedRhs (A θ) (Φ θ) (f θ) := by
  obtain ⟨h12, h23⟩ := petrovGalerkin_iff_galerkin_normal_iff_rom (A θ) (Φ θ) (f θ) yRed
  exact h12.trans h23

/-- Parameter-to-reduced-state map $\tilde{y}^*(\theta) = \tilde{B}(\theta)^{-1} \tilde{f}(\theta)$.
-/
def romInverseReducedState {n nEq nFull k : ℕ}
    (A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ)
    (f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ))
    (θ : Matrix (Fin 2) (Fin (n + 1)) ℝ) : Fin k → ℝ :=
  (reducedNormalMatrix (A θ) (Φ θ))⁻¹ *ᵥ reducedRhs (A θ) (Φ θ) (f θ)

theorem romInverseReducedState_def {n nEq nFull k : ℕ}
    (A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ)
    (f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ))
    (θ : Matrix (Fin 2) (Fin (n + 1)) ℝ) :
    romInverseReducedState A Φ f θ =
      (reducedNormalMatrix (A θ) (Φ θ))⁻¹ *ᵥ reducedRhs (A θ) (Φ θ) (f θ) := by rfl

/-- Unique solvability of the Petrov–Galerkin ROM constraint when $\tilde{B}(\theta)$ is SPD. -/
theorem romInverseConstraint_iff_eq_reducedState {n nEq nFull k : ℕ}
    (A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ)
    (Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ)
    (f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ))
    {θ : Matrix (Fin 2) (Fin (n + 1)) ℝ} (hPos : (reducedNormalMatrix (A θ) (Φ θ)).PosDef)
    (yRed : Fin k → ℝ) :
    (petrovGalerkinTestBasis (A θ) (Φ θ))ᵀ *ᵥ (A θ *ᵥ (Φ θ *ᵥ yRed) - f θ) = 0 ↔
      yRed = romInverseReducedState A Φ f θ := by
  rw [romInverseConstraint_iff_normalEq, romInverseReducedState_def]
  have hunit : IsUnit (reducedNormalMatrix (A θ) (Φ θ)).det := hPos.det_pos.ne'.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

private lemma continuousOn_matrix_inv_of_posDef {X : Type*} [TopologicalSpace X] {k : ℕ}
    {S : Set X} {B : X → Matrix (Fin k) (Fin k) ℝ} (hB : ContinuousOn B S)
    (hPos : ∀ x ∈ S, (B x).PosDef) : ContinuousOn (fun x ↦ (B x)⁻¹) S := fun x hx ↦ by
  have hring : ContinuousAt Ring.inverse (B x).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (hPos x hx).det_pos.ne'
  exact (continuousAt_matrix_inv (B x) hring).comp_continuousWithinAt (hB x hx)

/-- Continuity of `romInverseReducedState A Φ f` on `cstPerturbBox δ A₀`. -/
theorem continuousOn_romInverseReducedState {n nEq nFull k : ℕ} {δ : ℝ}
    {A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ}
    {A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ}
    {Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ}
    {f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ)}
    (hA : ContinuousOn A (cstPerturbBox δ A₀)) (hΦ : ContinuousOn Φ (cstPerturbBox δ A₀))
    (hf : ContinuousOn f (cstPerturbBox δ A₀))
    (hPos : ∀ θ ∈ cstPerturbBox δ A₀, (reducedNormalMatrix (A θ) (Φ θ)).PosDef) :
    ContinuousOn (romInverseReducedState A Φ f) (cstPerturbBox δ A₀) := by
  let S := cstPerturbBox δ A₀
  have hA_sub := continuousOn_iff_continuous_domRestrict.mp hA
  have hΦ_sub := continuousOn_iff_continuous_domRestrict.mp hΦ
  have hf_sub := continuousOn_iff_continuous_domRestrict.mp hf
  have hB_sub : Continuous (fun q : S ↦ reducedNormalMatrix (A q.1) (Φ q.1)) := by
    rw [show (fun q : S ↦ reducedNormalMatrix (A q.1) (Φ q.1)) =
        fun q : S ↦ (A q.1 * Φ q.1)ᵀ * (A q.1 * Φ q.1) from
      funext fun q ↦ reducedNormalMatrix_eq_transpose_mul_self (A q.1) (Φ q.1)]
    exact ((hA_sub.matrix_mul hΦ_sub).matrix_transpose).matrix_mul (hA_sub.matrix_mul hΦ_sub)
  have hInv_sub := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_matrix_inv_of_posDef (continuousOn_iff_continuous_domRestrict.mpr hB_sub) hPos)
  have hRhs_sub : Continuous (fun q : S ↦ reducedRhs (A q.1) (Φ q.1) (f q.1)) := by
    rw [show (fun q : S ↦ reducedRhs (A q.1) (Φ q.1) (f q.1)) =
        fun q : S ↦ ((Φ q.1)ᵀ * (A q.1)ᵀ) *ᵥ f q.1 from
      funext fun q ↦ reducedRhs_def (A q.1) (Φ q.1) (f q.1)]
    exact (hΦ_sub.matrix_transpose.matrix_mul hA_sub.matrix_transpose).matrix_mulVec hf_sub
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  rw [show S.domRestrict (romInverseReducedState A Φ f) =
      fun q : S ↦ (reducedNormalMatrix (A q.1) (Φ q.1))⁻¹ *ᵥ reducedRhs (A q.1) (Φ q.1) (f q.1)
    from funext fun q ↦ romInverseReducedState_def A Φ f q.1]
  exact hInv_sub.matrix_mulVec hRhs_sub

/-- **Weierstrass Existence of Optimal CST Shapes for Petrov–Galerkin ROM Inverse Design**. -/
theorem exists_romInverseDesign_minimizer {n nEq nFull k nSurf : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (A₀ : Matrix (Fin 2) (Fin (n + 1)) ℝ) (cpTarget : Fin nSurf → ℝ)
    {A : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nEq) (Fin nFull) ℝ}
    {Φ : Matrix (Fin 2) (Fin (n + 1)) ℝ → Matrix (Fin nFull) (Fin k) ℝ}
    {f : Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nEq → ℝ)}
    (hA : ContinuousOn A (cstPerturbBox δ A₀)) (hΦ : ContinuousOn Φ (cstPerturbBox δ A₀))
    (hf : ContinuousOn f (cstPerturbBox δ A₀))
    (hPos : ∀ θ ∈ cstPerturbBox δ A₀, (reducedNormalMatrix (A θ) (Φ θ)).PosDef)
    {cpMap : (Fin k → ℝ) × Matrix (Fin 2) (Fin (n + 1)) ℝ → (Fin nSurf → ℝ)}
    (hCp : Continuous cpMap) :
    ∃ pStar ∈ romInverseFeasibleSet δ A₀ A Φ f,
      ∀ p ∈ romInverseFeasibleSet δ A₀ A Φ f,
        inverseDesignObjective cpTarget (cpMap pStar) ≤
          inverseDesignObjective cpTarget (cpMap p) := by
  have hState := continuousOn_romInverseReducedState hA hΦ hf hPos
  let J := fun θ ↦ inverseDesignObjective cpTarget (cpMap (romInverseReducedState A Φ f θ, θ))
  have hJ_cont : ContinuousOn J (cstPerturbBox δ A₀) :=
    ((continuous_inverseDesignObjective cpTarget).comp hCp).comp_continuousOn
      (hState.prodMk continuousOn_id)
  obtain ⟨θStar, hθStar_mem, hθStar_min⟩ :=
    (isCompact_cstPerturbBox δ A₀).exists_isMinOn ⟨A₀, self_mem_cstPerturbBox hδ A₀⟩ hJ_cont
  refine ⟨(romInverseReducedState A Φ f θStar, θStar), ?_, ?_⟩
  · rw [mem_romInverseFeasibleSet_iff,
      romInverseConstraint_iff_eq_reducedState A Φ f (hPos θStar hθStar_mem)]
    exact ⟨rfl, hθStar_mem⟩
  · rintro ⟨yRed, θ⟩ hp; rw [mem_romInverseFeasibleSet_iff] at hp
    obtain rfl := (romInverseConstraint_iff_eq_reducedState A Φ f (hPos θ hp.2) yRed).mp hp.1
    exact hθStar_min hp.2

end InverseDesign

/-! ### 6. Monte Carlo Uncertainty Quantification via Epanechnikov Kernel Density Estimation -/

section UncertaintyQuantification

/-- Epanechnikov parabolic smoothing kernel
$K_{\mathrm{Epan}}(u) = \frac{3}{4}(1 - u^2) \mathbf{1}_{[-1, 1]}(u)$. -/
def epanechnikovKernel (u : ℝ) : ℝ := if |u| ≤ 1 then (3 / 4 : ℝ) * (1 - u ^ 2) else 0
theorem epanechnikovKernel_def (u : ℝ) :
    epanechnikovKernel u = if |u| ≤ 1 then (3 / 4 : ℝ) * (1 - u ^ 2) else 0 := by rfl
@[simp, grind =]
theorem epanechnikovKernel_apply (u : ℝ) :
    epanechnikovKernel u = if |u| ≤ 1 then (3 / 4 : ℝ) * (1 - u ^ 2) else 0 := by rfl

/-- Indicator-function representation of `epanechnikovKernel` on $[-1, 1]$. -/
theorem epanechnikovKernel_eq_indicator :
    epanechnikovKernel = (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ (3 / 4 : ℝ) * (1 - u ^ 2)) := by
  ext u
  have hiff : (|u| ≤ 1) = (u ∈ Set.Icc (-1 : ℝ) 1) := propext abs_le
  simp only [epanechnikovKernel_apply, Set.indicator_apply, hiff]

/-- Even symmetry $K_{\mathrm{Epan}}(-u) = K_{\mathrm{Epan}}(u)$. -/
theorem epanechnikovKernel_even (u : ℝ) : epanechnikovKernel (-u) = epanechnikovKernel u := by
  simp [epanechnikovKernel_apply]

/-- Pointwise nonnegativity of `epanechnikovKernel`. -/
theorem epanechnikovKernel_nonneg (u : ℝ) : 0 ≤ epanechnikovKernel u := by
  rw [epanechnikovKernel_apply]; split_ifs with hu
  · obtain ⟨h1, h2⟩ := abs_le.mp hu; nlinarith
  · exact le_rfl

/-- Borel measurability of `epanechnikovKernel`. -/
theorem measurable_epanechnikovKernel : Measurable epanechnikovKernel := by
  rw [epanechnikovKernel_eq_indicator]
  exact (Continuous.measurable (by fun_prop)).indicator measurableSet_Icc

private lemma integral_indicator_Icc_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ u, (Set.Icc a b).indicator g u = ∫ u in a..b, g u := by
  rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- **Epanechnikov Probability Density Kernel Theorem**. -/
theorem isDensityKernel_epanechnikovKernel :
    ProbabilityTheory.IsDensityKernel epanechnikovKernel := by
  rw [ProbabilityTheory.isDensityKernel_iff]; refine ⟨?_, epanechnikovKernel_nonneg, ?_⟩
  · rw [epanechnikovKernel_eq_indicator]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  · rw [epanechnikovKernel_eq_indicator, integral_indicator_Icc_interval (by norm_num),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable continuous_const _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, integral_pow]; norm_num

/-- **Epanechnikov Second-Order Smoothing Kernel Theorem** (second moment $\frac{1}{5}$). -/
theorem isSecondOrderKernel_epanechnikovKernel :
    ProbabilityTheory.IsSecondOrderKernel epanechnikovKernel ∧
      ∫ u, u ^ 2 * epanechnikovKernel u = 1 / 5 := by
  have hint1 : Integrable (fun u ↦ u * epanechnikovKernel u) volume := by
    have heq : (fun u ↦ u * epanechnikovKernel u) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ u * ((3 / 4 : ℝ) * (1 - u ^ 2))) := by
      ext u; rw [epanechnikovKernel_eq_indicator]
      by_cases h : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [h]
    rw [heq]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  have heq2 : (fun u ↦ u ^ 2 * epanechnikovKernel u) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun u ↦ (3 / 4 : ℝ) * u ^ 2 - (3 / 4 : ℝ) * u ^ 4) := by
    ext u; rw [epanechnikovKernel_eq_indicator]
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]; ring
  have hint2 : Integrable (fun u ↦ u ^ 2 * epanechnikovKernel u) volume := by
    rw [heq2]
    exact (Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc
  refine ⟨ProbabilityTheory.isSecondOrderKernel_of_even epanechnikovKernel_even
      isDensityKernel_epanechnikovKernel.integrable
      isDensityKernel_epanechnikovKernel.integral_eq_one hint1 hint2, ?_⟩
  rw [heq2, integral_indicator_Icc_interval (by norm_num),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]; norm_num

/-- Drag-coefficient ($h_{C_d} = 0.001$) and lift-coefficient ($h_{C_l} = 0.017$) KDE bandwidths. -/
def cdKdeBandwidth : ℝ := 1 / 1000
theorem cdKdeBandwidth_def : cdKdeBandwidth = 1 / 1000 := by rfl
theorem cdKdeBandwidth_pos : 0 < cdKdeBandwidth := by rw [cdKdeBandwidth_def]; norm_num

/-- Lift-coefficient KDE bandwidth $h_{C_l} = 0.017 = 17 / 1000$. -/
def clKdeBandwidth : ℝ := 17 / 1000
theorem clKdeBandwidth_def : clKdeBandwidth = 17 / 1000 := by rfl
theorem clKdeBandwidth_pos : 0 < clKdeBandwidth := by rw [clKdeBandwidth_def]; norm_num

/-- Monte Carlo sample count $N_{\mathrm{MC}} = 4000$ used for CST shape uncertainty propagation. -/
def uqMonteCarloSampleCount : ℕ := 4000

/-- 100-point equally spaced evaluation grid $t_j = a + \frac{j}{99}(b - a)$ on $[a, b]$. -/
def kdeUniformGrid (a b : ℝ) (j : Fin 100) : ℝ := a + ((j : ℝ) / 99) * (b - a)
theorem kdeUniformGrid_def (a b : ℝ) (j : Fin 100) :
    kdeUniformGrid a b j = a + ((j : ℝ) / 99) * (b - a) := by rfl

@[simp, grind =]
theorem kdeUniformGrid_zero (a b : ℝ) : kdeUniformGrid a b 0 = a := by simp [kdeUniformGrid_def]

@[simp, grind =]
theorem kdeUniformGrid_last (a b : ℝ) : kdeUniformGrid a b (Fin.last 99) = b := by
  rw [kdeUniformGrid_def]; simp only [Fin.val_last, Nat.cast_ofNat]; ring

/-- `kdeUniformGrid a b` maps `Fin 100` into $[a, b]$ whenever $a \le b$. -/
theorem kdeUniformGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) (j : Fin 100) :
    kdeUniformGrid a b j ∈ Set.Icc a b := by
  rw [kdeUniformGrid_def]
  have hj_le : (j : ℝ) ≤ 99 := by exact_mod_cast Nat.lt_succ_iff.mp j.2
  have hfrac_nn : 0 ≤ (j : ℝ) / 99 := div_nonneg (Nat.cast_nonneg j) (by norm_num)
  have hfrac_le : (j : ℝ) / 99 ≤ 1 := (div_le_one (by norm_num)).mpr hj_le
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict monotonicity of `kdeUniformGrid a b` when $a < b$. -/
theorem kdeUniformGrid_strictMono {a b : ℝ} (hab : a < b) : StrictMono (kdeUniformGrid a b) := by
  intro i j hij; rw [kdeUniformGrid_def, kdeUniformGrid_def]
  nlinarith [Nat.cast_lt (α := ℝ).mpr hij, sub_pos.mpr hab]

/-- General Epanechnikov KDE validity for any positive bandwidth $h > 0$ and nonempty sample $X$. -/
theorem epanechnikovMonteCarloKDE_properties {ι : Type*} [Fintype ι] [Nonempty ι] {h : ℝ}
    (hh : 0 < h) (X : ι → ℝ) :
    (∀ t, 0 ≤ ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel h X t) ∧
      Integrable (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel h X) volume ∧
      (∫ t, ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel h X t = 1) ∧
      IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal
        (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel h X t)) :=
  ⟨ProbabilityTheory.parzenRosenblattKDE_nonneg isDensityKernel_epanechnikovKernel hh X,
    ProbabilityTheory.integrable_parzenRosenblattKDE
      isDensityKernel_epanechnikovKernel.integrable hh X,
    isDensityKernel_epanechnikovKernel.integral_parzenRosenblattKDE_eq_one hh X,
    isDensityKernel_epanechnikovKernel.isProbabilityMeasure_withDensity_parzenRosenblattKDE hh X⟩

/-- **Monte Carlo Epanechnikov KDE Validity for Drag ($h = 0.001$)**. -/
theorem cdMonteCarloKDE_properties {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    (∀ t, 0 ≤ ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel cdKdeBandwidth X t) ∧
      Integrable (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel cdKdeBandwidth X)
        volume ∧
      (∫ t, ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel cdKdeBandwidth X t = 1) ∧
      IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal
        (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel cdKdeBandwidth X t)) :=
  epanechnikovMonteCarloKDE_properties cdKdeBandwidth_pos X

/-- **Monte Carlo Epanechnikov KDE Validity for Lift ($h = 0.017$)**. -/
theorem clMonteCarloKDE_properties {ι : Type*} [Fintype ι] [Nonempty ι] (X : ι → ℝ) :
    (∀ t, 0 ≤ ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel clKdeBandwidth X t) ∧
      Integrable (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel clKdeBandwidth X)
        volume ∧
      (∫ t, ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel clKdeBandwidth X t = 1) ∧
      IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal
        (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel clKdeBandwidth X t)) :=
  epanechnikovMonteCarloKDE_properties clKdeBandwidth_pos X

/-- Explicit specialization of `cdMonteCarloKDE_properties` and `clMonteCarloKDE_properties` to the
paper's `uqMonteCarloSampleCount = 4000` sample ensemble. -/
theorem uq4000MonteCarloKDE_isProbabilityMeasure
    (cdSamples clSamples : Fin uqMonteCarloSampleCount → ℝ) :
    have : Nonempty (Fin uqMonteCarloSampleCount) := ⟨⟨0, by decide⟩⟩
    IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal
      (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel cdKdeBandwidth cdSamples t)) ∧
    IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal
      (ProbabilityTheory.parzenRosenblattKDE epanechnikovKernel clKdeBandwidth clSamples t)) := by
  have : Nonempty (Fin uqMonteCarloSampleCount) := ⟨⟨0, by decide⟩⟩
  exact ⟨(cdMonteCarloKDE_properties cdSamples).2.2.2,
    (clMonteCarloKDE_properties clSamples).2.2.2⟩

end UncertaintyQuantification

end Papers.arxiv_1811_05765
