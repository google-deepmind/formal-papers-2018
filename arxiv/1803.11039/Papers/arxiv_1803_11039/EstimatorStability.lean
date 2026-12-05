module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.GaussianLift
public import Papers.arxiv_1803_11039.CovarianceVariation
public import Papers.arxiv_1803_11039.ItoRoughPath

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Continuous Rough Path Estimator, Positive Definiteness, and Pathwise Stability

This module formalizes the continuous rough path estimator for the multi-dimensional fractional
Ornstein–Uhlenbeck drift matrix, its strict almost-sure positive-definiteness, the repaired
Corollary 4.2 stochastic integral representation together with a genuine-carrier counterexample to
the unscaled printed formula, and Theorem 4.9 pathwise stability with respect to the $p$-variation
rough path distance from Sections 4.1, 4.2.1, and 4.3 (plus the 2D entrywise specialization from
the commented-out numerical study in `fOU_ActaMS.tex:1721–2150`) of Zhongmin Qian and Xingcheng Xu,
*"Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path
Theory"* (`arXiv:1803.11039v3`), proved under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 4.1 (Eqs. (4.4)–(4.11), `fOU_ActaMS.tex:1212–1284`):
  `fouGramMatrix`, `roughCrossIntegral`, `roughPathEstimator`, `generalGramOperator`,
  `generalCrossMatrix`, `fouProcess_inv_mulVec`, `roughPathEstimator_mulVec_equivariance`,
  `roughPathEstimator_fin_one`, `det_fouGramMatrix_fin_two`,
  `roughPathEstimator_transpose_fin_two`.
* `arXiv:1803.11039v3`, 2D entrywise formula (Eqs. (4.9)–(4.11), `fOU_ActaMS.tex:1268–1281`;
  also in the commented-out numerical study): `roughPathEstimator_fin_two_apply`.
* `arXiv:1803.11039v3`, Section 4.2.1 (Corollary 4.2, Eq. (4.21), `fOU_ActaMS.tex:1368–1374`):
  `roughPathEstimator_transpose_eq_sub_ito`, `not_cor_4_2_unscaled`.
* `arXiv:1803.11039v3`, Section 4.3 (Theorem 4.9, `fOU_ActaMS.tex:1562–1602`):
  `tendsto_roughPathEstimator_of_pRoughDist`,
  `exists_delta_norm_roughPathEstimator_sub_lt_of_pRoughDist`,
  `IsMultiDimTwoSidedFBM.ae_pRoughDist_continuous_roughPathEstimator`.

## Formalization notes

* Missing scalar volatility factor in Corollary 4.2 (Eq. (4.21), `fOU_ActaMS.tex:1368–1374` of
  `arXiv:1803.11039v3`): the printed identity $\widehat{\Gamma}_t^{\mathsf{T}} =
  \Gamma^{\mathsf{T}} - (\int_0^t X_s \otimes X_s\,\mathrm{d}s)^{-1} \int_0^t X_s \otimes
  \mathrm{d}_{\mathfrak{R}_1}\mathbf{B}^{H,\mathrm{It\hat{o}}}$ omits the scalar volatility
  factor $\sigma$ on the stochastic integral term when $\sigma \neq 1$. The sharp repaired identity
  `roughPathEstimator_transpose_eq_sub_ito` supplies the factor $\sigma$, and
  `not_cor_4_2_unscaled` proves that the unscaled formula fails to hold almost surely
  (`¬ ∀ᵐ ω ∂P, ...`) for $d = 1$, $H = 1/2$, $\Gamma = 1$, $\sigma = 2$, $x_0 = 0$, $t = 1$.
-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Continuous Rough Path Estimator (Section 4.1, Eqs. (4.4)–(4.11)) -/

section ContinuousEstimator

/-- Finite-horizon empirical Gram matrix $\mathcal{L}_t(X) = \int_0^t X_s \otimes X_s\,ds$,
defined entrywise by scalar interval integration. -/
noncomputable def fouGramMatrix {d : ℕ} (X : ℝ → (Fin d → ℝ)) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, X s i * X s j

theorem fouGramMatrix_def {d : ℕ} (X : ℝ → (Fin d → ℝ)) (t : ℝ) :
    fouGramMatrix X t = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, X s i * X s j := rfl

@[simp, grind =]
theorem fouGramMatrix_apply {d : ℕ} (X : ℝ → (Fin d → ℝ)) (t : ℝ) (i j : Fin d) :
    fouGramMatrix X t i j = ∫ s in (0 : ℝ)..t, X s i * X s j := rfl

/-- Symmetry $\mathcal{L}_t(X)^{\mathsf{T}} = \mathcal{L}_t(X)$ of the empirical Gram matrix. -/
theorem isSymm_fouGramMatrix {d : ℕ} (X : ℝ → (Fin d → ℝ)) (t : ℝ) :
    (fouGramMatrix X t).IsSymm := by ext i j; simp [fouGramMatrix_apply, mul_comm]

private lemma fouGramMatrix_quadratic {d : ℕ} {X : ℝ → (Fin d → ℝ)} {t : ℝ}
    (hX : ContinuousOn X (uIcc 0 t)) (x : Fin d → ℝ) :
    star x ⬝ᵥ (fouGramMatrix X t).mulVec x = ∫ s in (0 : ℝ)..t, (∑ i : Fin d, x i * X s i) ^ 2 := by
  have hc (i j : Fin d) : ContinuousOn (fun s ↦ x i * x j * (X s i * X s j)) (uIcc 0 t) :=
    continuousOn_const.mul
      (((continuous_apply i).comp_continuousOn hX).mul ((continuous_apply j).comp_continuousOn hX))
  simp only [dotProduct, star_trivial, Matrix.mulVec, fouGramMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm _ (x j), ← mul_assoc, ← intervalIntegral.integral_const_mul]).trans
      (intervalIntegral.integral_finsetSum fun j _ ↦ (hc i j).intervalIntegrable).symm,
    ← intervalIntegral.integral_finsetSum fun i _ ↦
      (continuousOn_finsetSum _ fun j _ ↦ hc i j).intervalIntegrable]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [sq, Finset.sum_mul,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `fouGramMatrix X t` for $t \ge 0$ when $X$ is continuous on
$[0, t]$. -/
theorem posSemidef_fouGramMatrix {d : ℕ} {X : ℝ → (Fin d → ℝ)} {t : ℝ} (ht : 0 ≤ t)
    (hX : ContinuousOn X (Icc 0 t)) : (fouGramMatrix X t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_fouGramMatrix X t)) fun x ↦ ?_
  rw [fouGramMatrix_quadratic (uIcc_of_le ht ▸ hX) x]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _

/-- Linear transformation law $\mathcal{L}_t(M X) = M \mathcal{L}_t(X) M^{\mathsf{T}}$ for
`fouGramMatrix` when $X$ is continuous on `uIcc 0 t`. -/
theorem fouGramMatrix_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {X : ℝ → (Fin d → ℝ)}
    {t : ℝ} (hX : ContinuousOn X (uIcc 0 t)) :
    fouGramMatrix (fun s ↦ M.mulVec (X s)) t = M * fouGramMatrix X t * Mᵀ := by
  ext i j
  have hc (q p : Fin d) : ContinuousOn (fun s ↦ M i p * M j q * (X s p * X s q)) (uIcc 0 t) :=
    continuousOn_const.mul
      (((continuous_apply p).comp_continuousOn hX).mul ((continuous_apply q).comp_continuousOn hX))
  rw [fouGramMatrix_apply, intervalIntegral.integral_congr fun s _ ↦ show
      M.mulVec (X s) i * M.mulVec (X s) j = ∑ q, ∑ p, M i p * M j q * (X s p * X s q) by
      simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun q _ ↦
      (continuousOn_finsetSum _ fun p _ ↦ hc q p).intervalIntegrable]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, fouGramMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun p _ ↦ (hc q p).intervalIntegrable]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

/-- First-level anchored rough integral matrix
$\int_0^t X_s \otimes d_{\mathfrak{R}_1}\mathbf{X} = X_0 \otimes (X_t - X_0) + \mathbb{X}_{0, t}$
(`arXiv:1803.11039v3`, Eq. (4.7)). -/
noncomputable def roughCrossIntegral {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ X 0 i * (X t j - X 0 j)) + 𝕏 (0, t)

theorem roughCrossIntegral_def {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    roughCrossIntegral X 𝕏 t = Matrix.of (fun i j ↦ X 0 i * (X t j - X 0 j)) + 𝕏 (0, t) := rfl

@[simp, grind =]
theorem roughCrossIntegral_apply {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (i j : Fin d) :
    roughCrossIntegral X 𝕏 t i j = X 0 i * (X t j - X 0 j) + 𝕏 (0, t) i j := rfl

/-- Identification of `roughCrossIntegral X 𝕏 t` with `fouRoughIntegralX X 𝕏 0 t`. -/
theorem roughCrossIntegral_eq_fouRoughIntegralX {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    roughCrossIntegral X 𝕏 t = fouRoughIntegralX X 𝕏 0 t := by
  ext i j; simp [roughCrossIntegral_apply, fouRoughIntegralX_apply, matrixOuterProd_apply, mul_sub]

/-- Linear transformation law for `roughCrossIntegral` under $X \mapsto M X$,
$\mathbb{X} \mapsto M \mathbb{X} M^{\mathsf{T}}$. -/
theorem roughCrossIntegral_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    roughCrossIntegral (fun s ↦ M.mulVec (X s)) (fun st ↦ M * 𝕏 st * Mᵀ) t =
      M * roughCrossIntegral X 𝕏 t * Mᵀ := by
  ext i j
  simp only [roughCrossIntegral_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul,
    Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous rough path estimator $\widehat{\Gamma}_t(X, \mathbb{X})$ satisfying
$\widehat{\Gamma}_t^{\mathsf{T}} = -\mathcal{L}_t(X)^{-1}
\int_0^t X_s \otimes d_{\mathfrak{R}_1}\mathbf{X}$ (`arXiv:1803.11039v3`, Eq. (4.7)). -/
noncomputable def roughPathEstimator {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -((fouGramMatrix X t)⁻¹ * roughCrossIntegral X 𝕏 t)ᵀ

theorem roughPathEstimator_def {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    roughPathEstimator X 𝕏 t = -((fouGramMatrix X t)⁻¹ * roughCrossIntegral X 𝕏 t)ᵀ := rfl

@[simp, grind =]
theorem roughPathEstimator_apply {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (i j : Fin d) :
    roughPathEstimator X 𝕏 t i j = -((fouGramMatrix X t)⁻¹ * roughCrossIntegral X 𝕏 t) j i := rfl

/-- Transpose identity matching Eq. (4.7) of `arXiv:1803.11039v3`. -/
theorem roughPathEstimator_transpose {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    (roughPathEstimator X 𝕏 t)ᵀ = -(fouGramMatrix X t)⁻¹ * roughCrossIntegral X 𝕏 t := by
  simp [roughPathEstimator_def]

/-- General non-degenerate diffusion least-squares operator
$\mathcal{L}_t(A) = \int_0^t (I \otimes X_s)^{\mathsf{T}} Q^{-1} (I \otimes X_s) A\,ds =
Q^{-1} A \mathcal{L}_t(X)$ (`arXiv:1803.11039v3`, Eqs. (4.4)–(4.6), `fOU_ActaMS.tex:1239–1246`). -/
noncomputable def generalGramOperator {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ → (Fin d → ℝ)) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun A := Q⁻¹ * A * fouGramMatrix X t
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp

/-- Entrywise integral representation of `generalGramOperator Q X t A` when $X$ is continuous on
`uIcc 0 t`. -/
theorem generalGramOperator_apply_eq_integral {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {X : ℝ → (Fin d → ℝ)} {t : ℝ} (hX : ContinuousOn X (uIcc 0 t))
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    generalGramOperator Q X t A i j =
      ∫ s in (0 : ℝ)..t, (Q⁻¹ * A * Matrix.of (fun p q ↦ X s p * X s q)) i j := by
  let B := Q⁻¹ * A
  have hint (p : Fin d) : IntervalIntegrable (fun s ↦ B i p * (X s p * X s j)) volume 0 t :=
    (continuousOn_const.mul (((continuous_apply p).comp_continuousOn hX).mul
      ((continuous_apply j).comp_continuousOn hX))).intervalIntegrable
  change (B * fouGramMatrix X t) i j =
    ∫ s in (0 : ℝ)..t, (B * Matrix.of fun p q ↦ X s p * X s q) i j
  rw [Matrix.mul_apply]; simp_rw [fouGramMatrix_apply, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun p _ ↦ hint p]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [Matrix.mul_apply]; simp

/-- General non-degenerate diffusion right-hand matrix
$S_t = \int_0^t (I \otimes X_s)^{\mathsf{T}} Q^{-1} d_{\mathfrak{R}_1}\mathbf{X} =
Q^{-1} \left(\int_0^t X_s \otimes d_{\mathfrak{R}_1}\mathbf{X}\right)^{\mathsf{T}}$
(`arXiv:1803.11039v3`, Eq. (4.6), `fOU_ActaMS.tex:1245`). -/
noncomputable def generalCrossMatrix {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ → (Fin d → ℝ)) (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Q⁻¹ * (roughCrossIntegral X 𝕏 t)ᵀ

/-- Unique normal-equation characterization (`\widehat{\Gamma}_t = -\mathcal{L}_t^{-1} S_t`,
line 1291): for any invertible `Q` and invertible `fouGramMatrix X t`, the general diffusion
estimator equation `generalGramOperator Q X t G = -generalCrossMatrix Q X 𝕏 t` is uniquely solved
by `G = roughPathEstimator X 𝕏 t` independently of `Q`. -/
theorem generalGramOperator_eq_neg_generalCrossMatrix_iff {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : IsUnit Q) {X : ℝ → (Fin d → ℝ)}
    {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (hL : IsUnit (fouGramMatrix X t))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    generalGramOperator Q X t G = -generalCrossMatrix Q X 𝕏 t ↔
      G = roughPathEstimator X 𝕏 t := by
  have hQd := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hLd := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hEst : roughPathEstimator X 𝕏 t = -(roughCrossIntegral X 𝕏 t)ᵀ * (fouGramMatrix X t)⁻¹ := by
    rw [roughPathEstimator_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      isSymm_fouGramMatrix X t, Matrix.neg_mul]
  change Q⁻¹ * G * fouGramMatrix X t = -(Q⁻¹ * (roughCrossIntegral X 𝕏 t)ᵀ) ↔ _
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, hEst, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLd]⟩
  have h1 := congrArg (fun M ↦ Q * M * (fouGramMatrix X t)⁻¹) h
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left Q _ hQd, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_nonsing_inv _ hLd, Matrix.mul_one] at h1
  simpa [hEst, Matrix.neg_mul, Matrix.mul_assoc] using h1

/-- Pathwise SDE rotation equivalence (`arXiv:1803.11039v3`, `fOU_ActaMS.tex:1258–1260`): acting
by $S^{-1}$
transforms `fouProcess Γ S x₀ B` into the unit-noise process
`fouProcess (S⁻¹ * Γ * S) 1 (S⁻¹.mulVec x₀) B`. -/
theorem fouProcess_inv_mulVec {Ω : Type*} {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    {Smat : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit Smat) (x₀ : Fin d → ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (t : ℝ) (ω : Ω) :
    Smat⁻¹.mulVec (fouProcess Γ Smat x₀ B t ω) =
      fouProcess (Smat⁻¹ * Γ * Smat) 1 (Smat⁻¹.mulVec x₀) B t ω := by
  have hSd := (Matrix.isUnit_iff_isUnit_det _).mp hS
  let u : (Matrix (Fin d) (Fin d) ℝ)ˣ :=
    ⟨Smat⁻¹, Smat, Matrix.nonsing_inv_mul _ hSd, Matrix.mul_nonsing_inv _ hSd⟩
  have hexp (r : ℝ) : NormedSpace.exp (r • (Smat⁻¹ * Γ * Smat)) =
      Smat⁻¹ * NormedSpace.exp (r • Γ) * Smat := by
    have hc := Matrix.exp_units_conj u (r • Γ)
    change NormedSpace.exp (Smat⁻¹ * (r • Γ) * Smat) = Smat⁻¹ * NormedSpace.exp (r • Γ) * Smat at hc
    rwa [Matrix.mul_smul, Matrix.smul_mul] at hc
  let L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    { toFun := Smat⁻¹.mulVec, invFun := Smat.mulVec, map_add' := Matrix.mulVec_add Smat⁻¹
      map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul]
      left_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSd]
      right_inv := fun _ ↦ by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSd]
      continuous_toFun := (Matrix.mulVecLin Smat⁻¹).toContinuousLinearMap.continuous
      continuous_invFun := (Matrix.mulVecLin Smat).toContinuousLinearMap.continuous }
  have hL_int (g : ℝ → (Fin d → ℝ)) : L (∫ s in (0 : ℝ)..t, g s) = ∫ s in (0 : ℝ)..t, L (g s) := by
    simp_rw [intervalIntegral, L.integral_comp_comm, L.map_sub]
  change L (fouProcess Γ Smat x₀ B t ω) = _
  rw [fouProcess_apply, fouProcess_apply, map_sub, map_add, hL_int,
    show L ((NormedSpace.exp (-t • Γ)).mulVec x₀) =
        (NormedSpace.exp (-t • (Smat⁻¹ * Γ * Smat))).mulVec (Smat⁻¹.mulVec x₀) by
      change Smat⁻¹.mulVec ((NormedSpace.exp (-t • Γ)).mulVec x₀) = _
      rw [hexp (-t), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc Smat⁻¹, Matrix.mul_nonsing_inv _ hSd, Matrix.mul_one],
    show L (Smat.mulVec (B t ω)) = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec (B t ω) by
      rw [Matrix.one_mulVec]; exact L.apply_symm_apply (B t ω)]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change Smat⁻¹.mulVec ((Γ * NormedSpace.exp (-(t - s) • Γ) * Smat).mulVec (B s ω)) = _
  rw [Matrix.mulVec_mulVec, hexp (-(t - s)), Matrix.mul_one]
  congr 1; simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hSd]

/-- Step-two rough-area rotation identity for invertible diffusion matrix `Smat`. -/
theorem fouStepTwo_inv_mulVec {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    {Smat : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit Smat) (x₀ : Fin d → ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)
    (st : ℝ × ℝ) :
    Smat⁻¹ * fouStepTwo Γ Smat x₀ b 𝔹 st * (Smat⁻¹)ᵀ =
      fouStepTwo (Smat⁻¹ * Γ * Smat) 1 (Smat⁻¹.mulVec x₀) b 𝔹 st := by
  have hSd := (Matrix.isUnit_iff_isUnit_det _).mp hS
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedRing (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedAlgebra
  let _ : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  have hSt : Smatᵀ * (Smat⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hSd, Matrix.transpose_one]
  let I₁ : Matrix (Fin d) (Fin d) ℝ := 1
  let Γ' := Smat⁻¹ * Γ * Smat; let y₀ := Smat⁻¹.mulVec x₀
  let x₁ : ℝ → Fin d → ℝ := fun r ↦ fouProcess Γ Smat x₀ (fun u _ ↦ b u) r ()
  let x₂ : ℝ → Fin d → ℝ := fun r ↦ fouProcess Γ' 1 y₀ (fun u _ ↦ b u) r ()
  have hX (r : ℝ) : Smat⁻¹.mulVec (x₁ r) = x₂ r :=
    fouProcess_inv_mulVec Γ hS x₀ (fun u _ ↦ b u) r ()
  have hΓX (r : ℝ) : Smat⁻¹.mulVec (Γ.mulVec (x₁ r)) = Γ'.mulVec (x₂ r) := by
    rw [← hX r, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Smat⁻¹ * Γ),
      Matrix.mul_nonsing_inv _ hSd, Matrix.mul_one]
  have hD (r : ℝ) : Smat⁻¹.mulVec (x₁ r - Smat.mulVec (b r)) = x₂ r - I₁.mulVec (b r) := by
    rw [Matrix.mulVec_sub, hX r, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSd]
  have hΓ_cont : Continuous fun u ↦ Γ.mulVec (x₁ u) :=
    (Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp (continuous_fouProcess Γ Smat x₀ hb)
  have hconj (A B : Matrix (Fin d) (Fin d) ℝ) {f g : ℝ → (Fin d → ℝ)}
      (hf : Continuous f) (hg : Continuous g) :
      A * (∫ u in st.1..st.2, matrixOuterProd (Fin d) (f u) (g u)) * B =
        ∫ u in st.1..st.2, matrixOuterProd (Fin d) (A.mulVec (f u)) (Bᵀ.mulVec (g u)) := by
    let L := ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ)).flip B).comp
      (ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) A)
    refine (L.intervalIntegral_comp_comm (((matrixOuterProdCLM d).continuous₂.comp
        (hf.prodMk hg)).intervalIntegrable (μ := volume) st.1 st.2)).symm.trans
      (intervalIntegral.integral_congr fun u _ ↦ ?_)
    ext i j; change (A * matrixOuterProd (Fin d) (f u) (g u) * B) i j = _
    simp only [Matrix.mul_apply, matrixOuterProd_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  let dx₁ (u : ℝ) := (x₁ u - Smat.mulVec (b u)) - (x₁ st.1 - Smat.mulVec (b st.1))
  let dx₂ (u : ℝ) := (x₂ u - I₁.mulVec (b u)) - (x₂ st.1 - I₁.mulVec (b st.1))
  have hBD : fouCrossBD Γ Smat x₀ b st * (Smat⁻¹)ᵀ = fouCrossBD Γ' 1 y₀ b st := by
    rw [fouCrossBD_apply, fouCrossBD_apply, Matrix.neg_mul]; congr 1
    simpa [Matrix.one_mul, Matrix.one_mulVec, Matrix.transpose_transpose, hΓX] using
      hconj 1 (Smat⁻¹)ᵀ (hb.sub continuous_const) hΓ_cont
  have hDB : Smat⁻¹ * fouCrossDB Γ Smat x₀ b st = fouCrossDB Γ' 1 y₀ b st := by
    change Smat⁻¹ * (matrixOuterProd (Fin d) (dx₁ st.2) (b st.2 - b st.1) +
        ∫ u in st.1..st.2, matrixOuterProd (Fin d) (Γ.mulVec (x₁ u)) (b u - b st.1)) =
      matrixOuterProd (Fin d) (dx₂ st.2) (b st.2 - b st.1) +
        ∫ u in st.1..st.2, matrixOuterProd (Fin d) (Γ'.mulVec (x₂ u)) (b u - b st.1)
    rw [Matrix.mul_add]; congr 1
    · ext i j; simp only [dx₁, dx₂, Matrix.mul_apply, matrixOuterProd_apply, Pi.sub_apply,
        ← hD st.2, ← hD st.1, ← Matrix.mulVec_sub, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simpa [I₁, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mulVec, hΓX] using
        hconj Smat⁻¹ 1 hΓ_cont (hb.sub continuous_const)
  have hDD : Smat⁻¹ * fouCrossDD Γ Smat x₀ b st * (Smat⁻¹)ᵀ = fouCrossDD Γ' 1 y₀ b st := by
    change Smat⁻¹ * -(∫ u in st.1..st.2, matrixOuterProd (Fin d) (dx₁ u) (Γ.mulVec (x₁ u))) *
      (Smat⁻¹)ᵀ = -(∫ u in st.1..st.2, matrixOuterProd (Fin d) (dx₂ u) (Γ'.mulVec (x₂ u)))
    rw [Matrix.mul_neg, Matrix.neg_mul]; congr 1
    have hDc : Continuous dx₁ := ((continuous_fouProcess Γ Smat x₀ hb).sub
      ((Matrix.mulVecLin Smat).toContinuousLinearMap.continuous.comp hb)).sub continuous_const
    simpa only [dx₁, dx₂, I₁, Matrix.transpose_transpose, Matrix.mulVec_sub, hD, hΓX] using
      hconj Smat⁻¹ (Smat⁻¹)ᵀ hDc hΓ_cont
  simp only [fouStepTwo_apply, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, hDD]
  have hS2 (M : Matrix (Fin d) (Fin d) ℝ) : (M * Smatᵀ) * (Smat⁻¹)ᵀ = M := by
    rw [Matrix.mul_assoc, hSt, Matrix.mul_one]
  rw [Matrix.mul_assoc Smat⁻¹ (Smat * 𝔹 st * Smatᵀ) (Smat⁻¹)ᵀ, hS2,
    Matrix.nonsing_inv_mul_cancel_left _ _ hSd, Matrix.nonsing_inv_mul_cancel_left _ _ hSd, hBD,
    Matrix.mul_assoc Smat⁻¹ (fouCrossDB Γ Smat x₀ b st * Smatᵀ) (Smat⁻¹)ᵀ, hS2, hDB]

/-- Conjugation equivariance of `roughPathEstimator`: for any invertible matrix `M`,
`roughPathEstimator (M X) (M 𝕏 Mᵀ) t = M * roughPathEstimator X 𝕏 t * M⁻¹` whenever
`fouGramMatrix X t` is invertible and `X` is continuous on `uIcc 0 t`. -/
theorem roughPathEstimator_mulVec_equivariance {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M) {X : ℝ → (Fin d → ℝ)} (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t : ℝ} (hX : ContinuousOn X (uIcc 0 t)) (hL : IsUnit (fouGramMatrix X t)) :
    roughPathEstimator (fun s ↦ M.mulVec (X s)) (fun st ↦ M * 𝕏 st * Mᵀ) t =
      M * roughPathEstimator X 𝕏 t * M⁻¹ := by
  have hMd := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hLd := (Matrix.isUnit_iff_isUnit_det _).mp hL
  rw [roughPathEstimator_def, fouGramMatrix_mulVec M hX, roughCrossIntegral_mulVec M X 𝕏 t]
  have hinv : (M * fouGramMatrix X t * Mᵀ)⁻¹ = (Mᵀ)⁻¹ * (fouGramMatrix X t)⁻¹ * M⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hMd, Matrix.one_mul,
      ← Matrix.mul_assoc (fouGramMatrix X t)⁻¹ _, Matrix.nonsing_inv_mul _ hLd, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ (by simpa using hMd)]
  rw [hinv, show ((Mᵀ)⁻¹ * (fouGramMatrix X t)⁻¹ * M⁻¹) * (M * roughCrossIntegral X 𝕏 t * Mᵀ) =
      (Mᵀ)⁻¹ * ((fouGramMatrix X t)⁻¹ * roughCrossIntegral X 𝕏 t) * Mᵀ by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc M⁻¹ M, Matrix.nonsing_inv_mul _ hMd,
      Matrix.one_mul], Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, roughPathEstimator_def]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Explicit 1D rough path estimator formula (Eq. (4.8), `fOU_ActaMS.tex:1264–1266` of
`arXiv:1803.11039v3`). -/
theorem roughPathEstimator_fin_one (X : ℝ → (Fin 1 → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ) (t : ℝ) :
    roughPathEstimator X 𝕏 t 0 0 =
      -((𝕏 (0, t) 0 0 + X 0 0 * (X t 0 - X 0 0)) / ∫ s in (0 : ℝ)..t, X s 0 ^ 2) := by
  rw [roughPathEstimator_apply, Matrix.inv_def, Matrix.det_fin_one, fouGramMatrix_apply,
    Matrix.adjugate_fin_one, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, smul_eq_mul, roughCrossIntegral_apply, div_eq_mul_inv,
    intervalIntegral.integral_congr fun s _ ↦ (sq (X s 0)).symm]
  ring

/-- Determinant of the 2D empirical Gram matrix (`arXiv:1803.11039v3`, Eq. (4.10),
`fOU_ActaMS.tex:1278–1279`). -/
theorem det_fouGramMatrix_fin_two (X : ℝ → (Fin 2 → ℝ)) (t : ℝ) :
    (fouGramMatrix X t).det =
      (∫ s in (0 : ℝ)..t, X s 0 ^ 2) * (∫ s in (0 : ℝ)..t, X s 1 ^ 2) -
        (∫ s in (0 : ℝ)..t, X s 0 * X s 1) ^ 2 := by
  rw [Matrix.det_fin_two, fouGramMatrix_apply, fouGramMatrix_apply, fouGramMatrix_apply,
    fouGramMatrix_apply, intervalIntegral.integral_congr fun s _ ↦ (sq (X s 0)).symm,
    intervalIntegral.integral_congr fun s _ ↦ (sq (X s 1)).symm,
    intervalIntegral.integral_congr (f := fun s ↦ X s 1 * X s 0) fun s _ ↦ mul_comm _ _, sq]

/-- Explicit 2D matrix adjugate formula for `(roughPathEstimator X 𝕏 t)ᵀ` (Eqs. (4.11)–(4.13),
Eqs. (4.9)–(4.11), `fOU_ActaMS.tex:1268–1281` of `arXiv:1803.11039v3`). -/
theorem roughPathEstimator_transpose_fin_two (X : ℝ → (Fin 2 → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (roughPathEstimator X 𝕏 t)ᵀ =
      -((fouGramMatrix X t).det⁻¹ •
        Matrix.of (fun i j : Fin 2 ↦
          if i = j then ∫ s in (0 : ℝ)..t, X s (i + 1) ^ 2
          else -(∫ s in (0 : ℝ)..t, X s 0 * X s 1)) *
        roughCrossIntegral X 𝕏 t) := by
  rw [roughPathEstimator_transpose, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.neg_mul]
  congr 1; rw [Matrix.smul_mul, Matrix.smul_mul]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, fouGramMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, sq,
      mul_comm]

/-- Explicit 2D entrywise formula for `roughPathEstimator X 𝕏 t i j` matching Eqs. (4.9)–(4.11)
(`fOU_ActaMS.tex:1268–1281` of `arXiv:1803.11039v3`). -/
theorem roughPathEstimator_fin_two_apply (X : ℝ → (Fin 2 → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (i j : Fin 2) :
    roughPathEstimator X 𝕏 t i j =
      -((fouGramMatrix X t).det⁻¹ *
        ((∫ s in (0 : ℝ)..t, X s (j + 1) ^ 2) * roughCrossIntegral X 𝕏 t j i -
          (∫ s in (0 : ℝ)..t, X s i * X s (i + 1)) * roughCrossIntegral X 𝕏 t (j + 1) i)) := by
  have htr := congrFun (congrFun (roughPathEstimator_transpose_fin_two X 𝕏 t) j) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul] at htr
  rw [htr]; fin_cases i <;> fin_cases j <;> simp [mul_comm] <;> ring

end ContinuousEstimator

/-! ### 2. Strict `P`-a.s. Positive-Definiteness of `fouGramMatrix` on `(0, ∞)` -/

section GramPosDef

private lemma linearIndep_exp_complex :
    ∀ (m : ℕ) (w : Fin m → ℂ), Function.Injective w →
      ∀ c : Fin m → ℂ, (∀ x : ℝ, ∑ j : Fin m, c j * Complex.exp (w j * (x : ℂ)) = 0) → c = 0
  | 0, _, _, _, _ => funext fun j ↦ Fin.elim0 j
  | m + 1, w, hw, c, h => by
    let w' : Fin m → ℂ := fun j ↦ w j.succ - w 0
    have hw' : Function.Injective w' := fun i j hij ↦
      Fin.succ_injective m (hw (sub_left_inj.mp hij))
    have hzero (x : ℝ) : ∑ j : Fin m, (c j.succ * w' j) * Complex.exp (w' j * (x : ℂ)) = 0 := by
      have hmul (y : ℝ) : c 0 + ∑ j : Fin m, c j.succ * Complex.exp (w' j * (y : ℂ)) = 0 := by
        have hy := congrArg (· * Complex.exp (-w 0 * (y : ℂ))) (h y)
        rw [zero_mul, Finset.sum_mul, Fin.sum_univ_succ] at hy
        have hje (j : Fin m) : Complex.exp (w j.succ * (y : ℂ)) *
            Complex.exp (-(w 0 * (y : ℂ))) = Complex.exp (w' j * (y : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp [w']; ring
        simpa [mul_assoc, neg_mul, ← Complex.exp_add, hje] using hy
      have hderiv : HasDerivAt
          (fun y : ℝ ↦ c 0 + ∑ j : Fin m, c j.succ * Complex.exp (w' j * (y : ℂ)))
          (∑ j : Fin m, (c j.succ * w' j) * Complex.exp (w' j * (x : ℂ))) x :=
        HasDerivAt.const_add (c 0) (HasDerivAt.fun_sum fun j _ ↦
          (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (w' j) :
            HasDerivAt (fun y : ℝ ↦ w' j * (y : ℂ)) (w' j) x).cexp.const_mul
              (c j.succ)).congr_deriv (by ring)))
      exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
        (.of_forall hmul)).unique hderiv |>.symm
    have hsucc (j : Fin m) : c j.succ = 0 :=
      (mul_eq_zero.mp (congrFun (linearIndep_exp_complex m w' hw' _ hzero) j)).resolve_right
        (sub_ne_zero.mpr (fun heq ↦ Fin.succ_ne_zero j (hw heq)))
    refine funext (Fin.cases ?_ hsucc)
    have hx := h 0; rw [Fin.sum_univ_succ] at hx; simpa [hsucc] using hx

private lemma trig_sq_sum_pos_of_ne_zero {m : ℕ} {u : Fin m → ℝ} (hu : Function.Injective u)
    {a : Fin m → ℝ} (ha : a ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ 0 < (∑ j : Fin m, a j * Real.cos (u j * x)) ^ 2 +
        (∑ j : Fin m, a j * Real.sin (u j * x)) ^ 2 := by
  by_contra hnone; push Not at hnone
  let f : ℝ → ℝ := fun x ↦
    (∑ j : Fin m, a j * Real.cos (u j * x)) ^ 2 + (∑ j : Fin m, a j * Real.sin (u j * x)) ^ 2
  have hf_pos (x : ℝ) (hx : 0 < x) : f x = 0 :=
    le_antisymm (hnone x hx) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hf_zero : f 0 = 0 := tendsto_nhds_unique
    (((by fun_prop : Continuous f).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    (tendsto_const_nhds.congr fun n ↦ (hf_pos _ (by positivity)).symm)
  have hf_all (x : ℝ) : f x = 0 := by
    rcases lt_trichotomy x 0 with hx | rfl | hx <;> [skip; exact hf_zero; exact hf_pos x hx]
    simpa [f, mul_neg, Real.cos_neg, Real.sin_neg, Finset.sum_neg_distrib] using
      hf_pos (-x) (neg_pos.mpr hx)
  have hexp_zero (x : ℝ) :
      ∑ j : Fin m, (a j : ℂ) * Complex.exp (((u j : ℂ) * Complex.I) * (x : ℂ)) = 0 := by
    have hfx := hf_all x; dsimp [f] at hfx
    obtain ⟨hcos2, hsin2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hfx
    have hcast (j : Fin m) : ((u j : ℂ) * Complex.I) * (x : ℂ) =
        ((u j * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re]
      convert sq_eq_zero_iff.mp hcos2 using 2 with j; rw [hcast j, Complex.exp_ofReal_mul_I_re]
    · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.zero_im]
      convert sq_eq_zero_iff.mp hsin2 using 2 with j; rw [hcast j, Complex.exp_ofReal_mul_I_im]
  exact ha (funext fun j ↦ Complex.ofReal_injective (congrFun (linearIndep_exp_complex m _
    (fun i j hij ↦ hu (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hij)))
    (fun j ↦ (a j : ℂ)) hexp_zero) j))

private lemma variance_fouOneSided1D_linear_comb_pos {Ω : Type*} [MeasurableSpace Ω]
    {H σ lam : ℝ} (hH1 : H < 1) (hσ : σ ≠ 0) (hlam : 0 < lam) (y₀ : ℝ)
    {b : ℝ → Ω → ℝ} {P : Measure Ω} (hb : IsTwoSidedFBM H b P) {k : ℕ}
    {s : Fin k → ℝ} (hs_pos : ∀ j, 0 < s j) (hs_mono : StrictMono s) {w : Fin k → ℝ} (hw : w ≠ 0) :
    0 < Var[fun ω ↦ ∑ j : Fin k, w j * fouOneSided1D σ lam y₀ b (s j) ω; P] := by
  have : IsProbabilityMeasure P := hb.isProbabilityMeasure
  have hH0 : 0 < H := hb.hurst_pos
  let τ : Fin (k + 1) → ℝ := Fin.cons 0 s
  have hτ_mono : StrictMono τ := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hij.ne
    · exact hs_pos j'
    · exact absurd hij (Fin.zero_le _).not_gt
    · exact hs_mono (Fin.succ_lt_succ_iff.mp hij)
  let a : Fin (k + 1) → ℝ := Fin.cons (-∑ j : Fin k, w j * Real.exp (-lam * s j)) w
  have ha : a ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw
    exact Function.ne_iff.mpr ⟨j₀.succ, by simpa [a] using hj₀⟩
  let S_stat : Ω → ℝ := fun ω ↦ ∑ i : Fin (k + 1), a i * fouStationary1D σ lam b (τ i) ω
  let C_det : ℝ := ∑ j : Fin k, w j * (Real.exp (-lam * s j) * y₀)
  have hae : (fun ω ↦ ∑ j : Fin k, w j * fouOneSided1D σ lam y₀ b (s j) ω) =ᵐ[P]
      fun ω ↦ S_stat ω + C_det := by
    filter_upwards [hb.ae_fouOneSided1D_zero_eq_stationary_sub σ hlam] with ω hω
    simp_rw [fun j ↦ show fouOneSided1D σ lam y₀ b (s j) ω =
        Real.exp (-lam * s j) * y₀ + fouOneSided1D σ lam 0 b (s j) ω by
      simp only [fouOneSided1D_apply]; ring, hω _ (hs_pos _).le]
    dsimp [S_stat, C_det, τ, a]; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]; ring
  have hmem_stat : MemLp S_stat 2 P := (memLp_finsetSum' Finset.univ fun i _ ↦
    (hb.memLp_fouStationary1D σ hlam (τ i)).const_mul (a i)).ae_eq
      (.of_forall fun _ ↦ by simp [S_stat])
  have hvar_eq : Var[fun ω ↦ ∑ j : Fin k, w j * fouOneSided1D σ lam y₀ b (s j) ω; P] =
      ∫ ω, S_stat ω ^ 2 ∂P := by
    rw [variance_congr hae, variance_add_const hmem_stat.aestronglyMeasurable,
      variance_eq_integral hmem_stat.aemeasurable, integral_finsetSum _ fun i _ ↦
        ((hb.memLp_fouStationary1D σ hlam (τ i)).integrable one_le_two).const_mul _,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_const_mul, hb.integral_fouStationary1D σ hlam (τ i), mul_zero]]; simp
  have hcov_sum : ∫ ω, S_stat ω ^ 2 ∂P =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), a i * a j * fouStationaryCov H σ lam (τ j - τ i) := by
    have hm (i j : Fin (k + 1)) : Integrable (fun ω ↦ (a i * a j) *
        (fouStationary1D σ lam b (τ i) ω * fouStationary1D σ lam b (τ j) ω)) P :=
      ((hb.memLp_fouStationary1D σ hlam (τ i)).integrable_mul
        (hb.memLp_fouStationary1D σ hlam (τ j))).const_mul _
    rw [show (fun ω ↦ S_stat ω ^ 2) = fun ω ↦ ∑ i, ∑ j,
        (a i * a j) * (fouStationary1D σ lam b (τ i) ω * fouStationary1D σ lam b (τ j) ω) by
      ext ω; dsimp [S_stat]; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hm i j]
    exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hm i j).trans
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_const_mul, cov_fouStationary1D_eq hb σ hlam (τ i) (τ j)])
  let κ : ℝ := (σ ^ 2 / lam ^ (2 * H)) * (Real.Gamma (2 * H + 1) * Real.sin (Real.pi * H) / Real.pi)
  let g : ℝ → ℝ := fun x ↦ x ^ (1 - 2 * H) / (1 + x ^ 2)
  let Φ : ℝ → ℝ := fun x ↦ (∑ i : Fin (k + 1), a i * Real.cos (lam * τ i * x)) ^ 2 +
    (∑ i : Fin (k + 1), a i * Real.sin (lam * τ i * x)) ^ 2
  have hint_cos (i j : Fin (k + 1)) :
      IntegrableOn (fun x ↦ a i * a j * (Real.cos (lam * (τ j - τ i) * x) * g x)) (Ioi 0) :=
    (integrableOn_spectral_fouStationaryCov hH0 hH1 (lam * (τ j - τ i))).const_mul (a i * a j)
  have hspec : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        a i * a j * fouStationaryCov H σ lam (τ j - τ i)) = κ * ∫ x in Ioi (0 : ℝ), Φ x * g x := by
    simp_rw [fouStationaryCov_eq_spectral_integral hH0 hH1 σ hlam]
    rw [show (∑ i, ∑ j, a i * a j * (κ * ∫ x in Ioi (0 : ℝ), Real.cos (lam * (τ j - τ i) * x) *
          (x ^ (1 - 2 * H) / (1 + x ^ 2)))) = κ * ∑ i, ∑ j, ∫ x in Ioi (0 : ℝ),
          a i * a j * (Real.cos (lam * (τ j - τ i) * x) * g x) by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        by simp_rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
          by dsimp [g]; ring]
    congr 1; simp_rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_cos _ j]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      (integrable_finsetSum Finset.univ fun j _ ↦ hint_cos i j).congr (.of_forall fun _ ↦ by simp)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have htrig (i j : Fin (k + 1)) : Real.cos (lam * (τ j - τ i) * x) =
        Real.cos (lam * τ i * x) * Real.cos (lam * τ j * x) +
          Real.sin (lam * τ i * x) * Real.sin (lam * τ j * x) := by
      rw [show lam * (τ j - τ i) * x = lam * τ j * x - lam * τ i * x by ring,
        Real.cos_sub, mul_comm (Real.cos _), mul_comm (Real.sin _)]
    simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1; dsimp [Φ]
    simp_rw [htrig, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨x₁, hx₁_pos, hx₁_Φ⟩ := trig_sq_sum_pos_of_ne_zero
    ((mul_right_injective₀ hlam.ne').comp hτ_mono.injective) ha
  have hg_pos (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < g x :=
    div_pos (Real.rpow_pos_of_pos hx _) (by positivity)
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) :=
    (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).div
      (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn fun _ _ ↦ by positivity
  have hsub : Icc (x₁ / 2) (3 * x₁ / 2) ⊆ Ioi 0 := fun _ hx ↦ lt_of_lt_of_le (half_pos hx₁_pos) hx.1
  have hint_Ioc : IntegrableOn (fun x ↦ Φ x * g x) (Ioi 0) := by
    let M : ℝ := (∑ j : Fin (k + 1), |a j|) ^ 2 + (∑ j : Fin (k + 1), |a j|) ^ 2
    refine ((by simpa [g] using integrableOn_spectral_fouStationaryCov hH0 hH1 0 :
      IntegrableOn g (Ioi 0)).const_mul M).mono'
      (((by fun_prop : Continuous Φ).continuousOn.mul hg_cont).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hbd (φ : Fin (k + 1) → ℝ) (hφ : ∀ j, |φ j| ≤ 1) : |∑ j, a j * φ j| ≤ ∑ j, |a j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hφ j))
    have hnn : 0 ≤ ∑ j : Fin (k + 1), |a j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hg_pos x hx).le)]
    exact mul_le_mul_of_nonneg_right (add_le_add
      (sq_le_sq.mpr ((hbd _ fun _ ↦ Real.abs_cos_le_one _).trans_eq (abs_of_nonneg hnn).symm))
      (sq_le_sq.mpr ((hbd _ fun _ ↦ Real.abs_sin_le_one _).trans_eq (abs_of_nonneg hnn).symm)))
      (hg_pos x hx).le
  have hκ_pos : 0 < κ := mul_pos (div_pos (sq_pos_of_ne_zero hσ) (Real.rpow_pos_of_pos hlam _))
    (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))) Real.pi_pos)
  rw [hvar_eq, hcov_sum, hspec]
  refine mul_pos hκ_pos (lt_of_lt_of_le (intervalIntegral.integral_pos (by linarith)
      (((by fun_prop : Continuous Φ).continuousOn.mul hg_cont).mono hsub)
      (fun x hx ↦ mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (hg_pos x (hsub ⟨hx.1.le, hx.2⟩)).le)
      ⟨x₁, ⟨by linarith, by linarith⟩, mul_pos hx₁_Φ (hg_pos x₁ hx₁_pos)⟩) ?_)
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_mono_set hint_Ioc (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hg_pos x hx).le)
    (Eventually.of_forall fun _ hx ↦ hsub ⟨hx.1.le, hx.2⟩)

private lemma gaussian_dotProduct_zero_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {R : Ω → (Fin d → ℝ)}
    (hR : HasGaussianLaw R P) (hvar : ∀ w : Fin d → ℝ, w ≠ 0 → 0 < Var[fun ω ↦ w ⬝ᵥ R ω; P])
    {w : Fin d → ℝ} (hw : w ≠ 0) : (P.map R) {r | w ⬝ᵥ r = 0} = 0 := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := (w ⬝ᵥ ·), map_add' := dotProduct_add w
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hZ : HasGaussianLaw (L ∘ R) P := hR.map L
  have hs : MeasurableSet {r : Fin d → ℝ | w ⬝ᵥ r = 0} :=
    (isClosed_singleton.preimage (continuous_const.dotProduct continuous_id)).measurableSet
  rw [Measure.map_apply_of_aemeasurable hR.aemeasurable hs,
    show R ⁻¹' {r | w ⬝ᵥ r = 0} = (L ∘ R) ⁻¹' {0} from rfl,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton 0),
    hZ.map_eq_gaussianReal]
  exact @measure_singleton _ _ _ (nullSingletonClass_gaussianReal
    (ne_of_gt (Real.toNNReal_pos.mpr (hvar w hw)))) 0

private lemma gram_det_eq_zero_iff_exists_mulVec {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    (M * Mᵀ).det = 0 ↔ ∃ v : Fin m → ℝ, v ≠ 0 ∧ ∑ a : Fin m, v a • M a = 0 := by
  refine ⟨fun hdet ↦ ?_, fun ⟨v, hv, hsum⟩ ↦ (Matrix.exists_mulVec_eq_zero_iff (M := M * Mᵀ)).mp
    ⟨v, hv, by rw [← Matrix.mulVec_mulVec, show Mᵀ.mulVec v = 0 from funext fun k ↦ by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum k, Matrix.mulVec_zero]⟩⟩
  obtain ⟨v, hv, hmul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M * Mᵀ)).mpr hdet
  have hdot := congrArg (v ⬝ᵥ ·) hmul
  rw [dotProduct_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose] at hdot
  have hvec : Mᵀ.mulVec v = 0 := funext fun k ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp (by simpa only [dotProduct, sq] using hdot) k (Finset.mem_univ k))
  exact ⟨v, hv, funext fun k ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hvec k⟩

private lemma orthogonal_of_fin_lt {m n : ℕ} (hm : m < n) (B : Fin m → (Fin n → ℝ)) :
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ ∀ j : Fin m, B j ⬝ᵥ w = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (Matrix.of B).mulVecLin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker L
    have hle := (Submodule.finrank_le (LinearMap.range L)).trans_eq (Module.finrank_fin_fun ℝ)
    rw [Module.finrank_fin_fun] at hrank; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker L)
    fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  exact ⟨w, hw_ne, fun j ↦ by
    simpa [L, Matrix.mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hw_mem) j⟩

private lemma continuous_det_fin {m : ℕ} {α : Type*} [TopologicalSpace α]
    (M : α → Fin m → Fin m → ℝ) (hM : ∀ i j, Continuous fun x ↦ M x i j) :
    Continuous fun x ↦ (Matrix.of (M x)).det := by
  simp_rw [Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ ↦ (continuous_finsetProd _ fun i _ ↦ hM (σ i) i).const_smul _

private lemma measure_pi_det_eq_zero_of_hyperplane_null (n : ℕ)
    (ν : Fin (n + 1) → Measure (Fin (n + 1) → ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (hnull : ∀ (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ), w ≠ 0 → ν i {r | w ⬝ᵥ r = 0} = 0) :
    (Measure.pi ν) {R : Fin (n + 1) → (Fin (n + 1) → ℝ) | (Matrix.of R).det = 0} = 0 := by
  let G (m : ℕ) (hm : m ≤ n + 1) (R : Fin (n + 1) → (Fin (n + 1) → ℝ)) : ℝ :=
    (Matrix.of (fun a : Fin m ↦ R ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩) *
      (Matrix.of fun a : Fin m ↦ R ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩)ᵀ).det
  have hG_cont (m : ℕ) (hm : m ≤ n + 1) : Continuous (G m hm) :=
    continuous_det_fin (fun (R : Fin (n + 1) → (Fin (n + 1) → ℝ)) a b ↦ ∑ k,
        R ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩ k * R ⟨b.1, Nat.lt_of_lt_of_le b.2 hm⟩ k)
      fun _ _ ↦ by fun_prop
  have hG_null : ∀ (m : ℕ) (hm : m ≤ n + 1), (Measure.pi ν) {R | G m hm R = 0} = 0 := by
    intro m hm; induction m with
    | zero => simp [G]
    | succ m ih =>
      have hm0 : m ≤ n + 1 := Nat.le_of_succ_le hm
      let E : Set (Fin (n + 1) → (Fin (n + 1) → ℝ)) := {R | G m hm0 R ≠ 0 ∧ G (m + 1) hm R = 0}
      have hEm : MeasurableSet E := (isClosed_singleton.preimage (hG_cont m hm0)).isOpen_compl
        |>.measurableSet.inter (isClosed_singleton.preimage (hG_cont (m + 1) hm)).measurableSet
      have hE0 : (Measure.pi ν) E = 0 := by
        let i₀ : Fin (n + 1) := ⟨m, hm⟩
        let φ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ (Fin (n + 1) → ℝ)) i₀
        rw [← (measurePreserving_piFinSuccAbove ν i₀).symm.measure_preimage hEm.nullMeasurableSet,
          Measure.prod_apply_symm (φ.symm.measurable hEm)]
        rw [show (fun B : Fin n → (Fin (n + 1) → ℝ) ↦
            ν i₀ ((fun r ↦ (r, B)) ⁻¹' (φ.symm ⁻¹' E))) = fun _ ↦ 0 from funext fun B ↦ by
          let B_rows : Fin m → (Fin (n + 1) → ℝ) := fun a ↦ B ⟨a.1, by omega⟩
          have hrow (r : Fin (n + 1) → ℝ) (a : Fin m) :
              φ.symm (r, B) ⟨a.1, Nat.lt_of_lt_of_le a.2 hm0⟩ = B_rows a := by
            rw [← show i₀.succAbove ⟨a.1, by omega⟩ = ⟨a.1, Nat.lt_of_lt_of_le a.2 hm0⟩ from by
                rw [Fin.succAbove_of_castSucc_lt i₀ ⟨a.1, by omega⟩ (show a.1 < m from a.2)]; rfl,
              MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact Fin.insertNth_apply_succAbove (α := fun _ ↦ (Fin (n + 1) → ℝ)) i₀ r B _
          have hGm_eq (r : Fin (n + 1) → ℝ) :
              G m hm0 (φ.symm (r, B)) = (Matrix.of B_rows * (Matrix.of B_rows)ᵀ).det := by
            have hM : (fun a : Fin m ↦ φ.symm (r, B) ⟨a.1, Nat.lt_of_lt_of_le a.2 hm0⟩) = B_rows :=
              funext fun a ↦ hrow r a
            simp only [G, hM]
          by_cases hB0 : (Matrix.of B_rows * (Matrix.of B_rows)ᵀ).det = 0
          · rw [show (fun r ↦ (r, B)) ⁻¹' (φ.symm ⁻¹' E) = ∅ by
              ext r; change (G m hm0 (φ.symm (r, B)) ≠ 0 ∧ G (m + 1) hm (φ.symm (r, B)) = 0) ↔ False
              simp only [hGm_eq r, hB0, ne_eq, not_true_eq_false, false_and], measure_empty]
          · obtain ⟨w, hw, hBw⟩ := orthogonal_of_fin_lt (by omega : m < n + 1) B_rows
            refine measure_mono_null (fun r hr ↦ ?_) (hnull i₀ w hw)
            change G m hm0 (φ.symm (r, B)) ≠ 0 ∧ G (m + 1) hm (φ.symm (r, B)) = 0 at hr
            let M_succ : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
              Matrix.of fun a : Fin (m + 1) ↦ φ.symm (r, B) ⟨a.1, Nat.lt_of_lt_of_le a.2 hm⟩
            obtain ⟨v, hv, hvsum⟩ := (gram_det_eq_zero_iff_exists_mulVec M_succ).mp hr.2
            have hlast_eq : M_succ (Fin.last m) = r := by
              change φ.symm (r, B) i₀ = r; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
              exact Fin.insertNth_apply_same (α := fun _ ↦ (Fin (n + 1) → ℝ)) i₀ r B
            rw [Fin.sum_univ_castSucc, hlast_eq] at hvsum
            simp_rw [show ∀ a : Fin m, M_succ a.castSucc = B_rows a from
              fun a ↦ funext fun k ↦ congrFun (hrow r a) k] at hvsum
            have hv_last : v (Fin.last m) ≠ 0 := fun h0 ↦ hB0 <|
              (gram_det_eq_zero_iff_exists_mulVec (Matrix.of B_rows)).mpr ⟨fun a ↦ v a.castSucc,
                fun heq ↦ hv (funext (Fin.lastCases h0 fun a ↦ congrFun heq a)),
                by rw [h0, zero_smul, add_zero] at hvsum; exact hvsum⟩
            have hdot := congrArg (· ⬝ᵥ w) hvsum
            rw [add_dotProduct, sum_dotProduct, zero_dotProduct, Finset.sum_eq_zero fun a _ ↦ by
                rw [smul_dotProduct, hBw a, smul_zero], zero_add, smul_dotProduct, smul_eq_mul,
              mul_eq_zero] at hdot
            change w ⬝ᵥ r = 0; rw [dotProduct_comm]; exact hdot.resolve_left hv_last,
          lintegral_zero]
      exact measure_mono_null (fun R hR ↦ by
        by_cases hGm : G m hm0 R = 0 <;> [exact Or.inl hGm; exact Or.inr ⟨hGm, hR⟩])
        (measure_union_null (ih hm0) hE0)
  convert hG_null (n + 1) le_rfl using 2; ext R
  change (Matrix.of R).det = 0 ↔ G (n + 1) le_rfl R = 0
  simp only [G, Matrix.det_mul, Matrix.det_transpose, ← sq, sq_eq_zero_iff]

private lemma iIndepFun_fouOneSided1D_fin {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (σ : ℝ) (lam x₀ : Fin d → ℝ) {n : ℕ} {s : Fin n → ℝ} (hs : ∀ k : Fin n, 0 ≤ s k) :
    iIndepFun (fun (i : Fin d) (ω : Ω) (k : Fin n) ↦
      fouOneSided1D σ (lam i) (x₀ i) (fun r ω' ↦ B r ω' i) (s k) ω) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let X : Fin d → Ω → (Fin n → ℝ) := fun i ω k ↦
    fouOneSided1D σ (lam i) (x₀ i) (fun r ω' ↦ B r ω' i) (s k) ω
  let f (N : ℕ) (i : Fin d) (g : ℝ → ℝ) (k : Fin n) : ℝ :=
    Real.exp (-lam i * s k) * x₀ i + σ * g (s k) - σ * lam i * ((s k / (N : ℝ)) *
      ∑ j ∈ Finset.range N, Real.exp (-lam i * (s k - (j : ℝ) * (s k / (N : ℝ)))) *
        g ((j : ℝ) * (s k / (N : ℝ))))
  let R (N : ℕ) (i : Fin d) (ω : Ω) (k : Fin n) : ℝ := f N i (fun r ↦ B r ω i) k
  have hR_ind (N : ℕ) : iIndepFun (R N) P := hB.iIndepFun_coords.comp (f N) fun i ↦
    measurable_pi_iff.mpr fun k ↦ (measurable_const.add (measurable_const.mul
      (measurable_pi_apply (s k)))).sub (measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _))))
  have hR_meas (N : ℕ) (i : Fin d) : Measurable (R N i) := measurable_pi_iff.mpr fun k ↦
    (measurable_const.add (measurable_const.mul ((hB.coord i).measurable_eval (s k)))).sub
      (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((hB.coord i).measurable_eval _))))
  have hlim (i : Fin d) (ω : Ω) : Tendsto (fun N ↦ R N i ω) atTop (𝓝 (X i ω)) := by
    rw [tendsto_pi_nhds]; intro k
    have hc : Continuous fun u ↦ Real.exp (-lam i * (s k - u)) * B u ω i :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        ((hB.coord i).continuous_paths ω)
    simpa [R, f, X, fouOneSided1D_apply] using tendsto_const_nhds.sub
      ((tendsto_riemannSum_left_Icc (hs k) hc.continuousOn).const_mul (σ * lam i))
  have hX_meas (i : Fin d) : Measurable (X i) :=
    measurable_of_tendsto_metrizable (hR_meas · i) (tendsto_pi_nhds.mpr (hlim i))
  rw [iIndepFun_iff_charFunDual_pi fun i ↦ (hX_meas i).aemeasurable]; intro L
  have hcf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
      {Z : ℕ → Ω → E} {Zlim : Ω → E} (hZm : ∀ N, Measurable (Z N)) (hZlm : Measurable Zlim)
      (hZlim : ∀ ω, Tendsto (fun N ↦ Z N ω) atTop (𝓝 (Zlim ω))) (M : StrongDual ℝ E) :
      Tendsto (fun N ↦ charFunDual (P.map (Z N)) M) atTop (𝓝 (charFunDual (P.map Zlim) M)) := by
    have heq {Y : Ω → E} (hY : Measurable Y) :
        charFunDual (P.map Y) M = ∫ ω, Complex.exp (((M (Y ω) : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hY.aemeasurable (by fun_prop)]
    rw [heq hZlm]; simp_rw [fun N ↦ heq (hZm N)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by fun_prop : Measurable fun x : E ↦
        Complex.exp (((M x : ℝ) : ℂ) * Complex.I)).comp (hZm N) |>.aestronglyMeasurable)
      (integrable_const 1) (fun _ ↦ .of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (.of_forall fun ω ↦ (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp
          ((M.continuous.tendsto _).comp (hZlim ω))).mul_const _))
  exact tendsto_nhds_unique (hcf (E := Fin d → Fin n → ℝ)
      (measurable_pi_iff.mpr fun i ↦ hR_meas · i) (measurable_pi_iff.mpr hX_meas)
      (fun ω ↦ tendsto_pi_nhds.mpr fun i ↦ hlim i ω) L)
    ((tendsto_finsetProd _ fun i _ ↦ hcf (fun N ↦ hR_meas N i) (hX_meas i) (hlim i)
      (L.comp (.single ℝ (fun _ ↦ Fin n → ℝ) i))).congr fun N ↦
      ((iIndepFun_iff_charFunDual_pi fun i ↦ (hR_meas N i).aemeasurable).mp (hR_ind N) L).symm)

/-- **Simultaneous `P`-almost-sure strict positive-definiteness of `fouGramMatrix`** for every
$t > 0$ when $0 < H < 1$, $\sigma \neq 0$, and $\Gamma$ is symmetric positive-definite. -/
theorem IsMultiDimTwoSidedFBM.ae_posDef_fouGramMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H σ : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hH1 : H < 1) (hσ : σ ≠ 0) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t → (fouGramMatrix (fun s ↦ fouProcess Γ (σ • 1) x₀ B s ω) t).PosDef := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact .of_forall fun _ _ _ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_fouGramMatrix _ _)) fun _ hx ↦
      absurd (funext fun i ↦ Fin.elim0 i) hx
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨U, lam, hU, hUt, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
    let B' : ℝ → Ω → (Fin (n + 1) → ℝ) := fun s ω ↦ U.mulVec (B s ω)
    have hB' : IsMultiDimTwoSidedFBM (n + 1) H B' P := hB.mulVec_orthogonal hU
    let y₀ : Fin (n + 1) → ℝ := U.mulVec x₀
    let Y (r : ℝ) (ω : Ω) : Fin (n + 1) → ℝ := fouProcess (Matrix.diagonal lam) (σ • 1) y₀ B' r ω
    have hdet_m (m : ℕ) : ∀ᵐ ω ∂P, (Matrix.of (fun (i k : Fin (n + 1)) ↦
          Y (((k : ℝ) + 1) / ((n : ℝ) + 2) * (1 / ((m : ℝ) + 1))) ω i)).det ≠ 0 := by
      let t_m : ℝ := 1 / ((m : ℝ) + 1)
      let s : Fin (n + 1) → ℝ := fun k ↦ ((k : ℝ) + 1) / ((n : ℝ) + 2) * t_m
      have hs_pos : ∀ k, 0 < s k := fun _ ↦ by positivity
      have hs_mono : StrictMono s := fun i j hij ↦ by
        have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
        dsimp [s]; gcongr
      let R (i : Fin (n + 1)) (ω : Ω) (k : Fin (n + 1)) : ℝ :=
        fouOneSided1D σ (lam i) (y₀ i) (fun r ω' ↦ B' r ω' i) (s k) ω
      have hR_gauss (i : Fin (n + 1)) : HasGaussianLaw (R i) P :=
        (((hB'.coord i).isGaussianProcess_fouOneSided1D σ (lam i) (y₀ i)).hasGaussianLaw
          (Finset.univ.image s)).map (LinearMap.toContinuousLinearMap
            { toFun := fun f k ↦ f ⟨s k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
      have hR_null (i : Fin (n + 1)) (w : Fin (n + 1) → ℝ) (hw : w ≠ 0) :
          (P.map (R i)) {r | w ⬝ᵥ r = 0} = 0 :=
        gaussian_dotProduct_zero_measure_eq_zero (hR_gauss i) (fun u hu ↦ by
          simpa [R, dotProduct] using variance_fouOneSided1D_linear_comb_pos hH1 hσ (hlam i)
            (y₀ i) (hB'.coord i) hs_pos hs_mono hu) hw
      have hzero : P {ω | (Matrix.of (fun i k ↦ R i ω k)).det = 0} = 0 := by
        have hs : MeasurableSet {M : Fin (n + 1) → Fin (n + 1) → ℝ | (Matrix.of M).det = 0} :=
          (isClosed_singleton.preimage (continuous_det_fin (fun (M : Fin (n + 1) →
            Fin (n + 1) → ℝ) i k ↦ M i k) fun i k ↦
            (continuous_apply k).comp (continuous_apply i))).measurableSet
        rw [show {ω | (Matrix.of (fun i k ↦ R i ω k)).det = 0} = (fun ω i ↦ R i ω) ⁻¹'
              {M : Fin (n + 1) → (Fin (n + 1) → ℝ) | (Matrix.of M).det = 0} from rfl,
          ← Measure.map_apply_of_aemeasurable
            (aemeasurable_pi_iff.mpr fun i ↦ (hR_gauss i).aemeasurable) hs,
          (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hR_gauss i).aemeasurable).mp
            (iIndepFun_fouOneSided1D_fin hB' σ lam y₀ fun k ↦ (hs_pos k).le)]
        exact measure_pi_det_eq_zero_of_hyperplane_null n (fun i ↦ P.map (R i)) hR_null
      rw [ae_iff]; convert hzero using 2; ext ω
      simp only [Set.mem_ofPred_eq, not_not]
      rw [show (Matrix.of (fun i k ↦ R i ω k)) = Matrix.of fun i k ↦ Y (s k) ω i from Matrix.ext
        fun i k ↦ (fouProcess_diagonal_apply lam σ y₀ (hB'.continuous_paths ω) (s k) i).symm]
    filter_upwards [ae_all_iff.mpr hdet_m] with ω hω t ht
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht
    let t_m : ℝ := 1 / ((m : ℝ) + 1)
    let s : Fin (n + 1) → ℝ := fun k ↦ ((k : ℝ) + 1) / ((n : ℝ) + 2) * t_m
    have ht_m_pos : 0 < t_m := by positivity
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_fouGramMatrix _ _)) fun v hv ↦ ?_
    let w : Fin (n + 1) → ℝ := U.mulVec v
    have hw_ne : w ≠ 0 := fun h0 ↦ hv <| by
      have h1 := congrArg Uᵀ.mulVec h0; dsimp [w] at h1
      rwa [Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have hX_cont : Continuous fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω :=
      continuous_fouProcess Γ (σ • 1) x₀ (hB.continuous_paths ω)
    have hY_eq (r : ℝ) : U.mulVec (fouProcess Γ (σ • 1) x₀ B r ω) = Y r ω :=
      (mulVec_fouProcess_orthogonal Γ σ x₀ B hU r ω).trans (by rw [hdiag])
    have hY_cont : Continuous fun r ↦ Y r ω :=
      ((Matrix.mulVecLin U).toContinuousLinearMap.continuous.comp hX_cont).congr hY_eq
    have hquad_eq : star v ⬝ᵥ (fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t).mulVec v =
        ∫ r in (0 : ℝ)..t, (∑ i : Fin (n + 1), w i * Y r ω i) ^ 2 := by
      rw [← fouGramMatrix_quadratic hY_cont.continuousOn w, show fouGramMatrix (fun r ↦ Y r ω) t =
          U * fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω) t * Uᵀ from by
          simpa [hY_eq] using fouGramMatrix_mulVec U hX_cont.continuousOn (t := t),
        star_trivial, star_trivial]
      dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _), hUt, Matrix.mul_one,
        Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose U,
        Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc, hUt, Matrix.one_mul]
    let f : ℝ → ℝ := fun r ↦ (∑ i : Fin (n + 1), w i * Y r ω i) ^ 2
    have hf_cont : Continuous f := (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp hY_cont)).pow 2
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp fun h0 ↦
      (by rw [← Matrix.det_transpose]; exact hω m : (Matrix.of (fun k i ↦ Y (s k) ω i)).det ≠ 0)
        (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, h0⟩)
    have hk1 : (k₀ : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt k₀.2
    have hsk₀_mem : s k₀ ∈ Icc 0 t_m := ⟨by positivity,
      mul_le_of_le_one_left ht_m_pos.le ((div_le_one (by positivity)).mpr (by linarith))⟩
    have hpos_m : 0 < ∫ r in (0 : ℝ)..t_m, f r := intervalIntegral.integral_pos ht_m_pos
      hf_cont.continuousOn (fun _ _ ↦ sq_nonneg _) ⟨s k₀, hsk₀_mem, sq_pos_of_ne_zero
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk₀)⟩
    rw [hquad_eq]; exact lt_of_lt_of_le hpos_m (intervalIntegral.integral_mono_interval le_rfl
      ht_m_pos.le hm.le (.of_forall fun _ ↦ sq_nonneg _) (hf_cont.intervalIntegrable _ _))

/-- Fixed-horizon `P`-a.s. positive-definiteness of `fouGramMatrix` for `t > 0`. -/
theorem IsMultiDimTwoSidedFBM.ae_posDef_fouGramMatrix_at {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H σ : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hH1 : H < 1) (hσ : σ ≠ 0) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (x₀ : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P, (fouGramMatrix (fun s ↦ fouProcess Γ (σ • 1) x₀ B s ω) t).PosDef :=
  (hB.ae_posDef_fouGramMatrix hH1 hσ hΓ x₀).mono fun _ h ↦ h t ht

/-- Simultaneous `P`-a.s. invertibility `IsUnit (fouGramMatrix ... t)` for every `t > 0`. -/
theorem IsMultiDimTwoSidedFBM.ae_isUnit_fouGramMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H σ : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hH1 : H < 1) (hσ : σ ≠ 0) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      IsUnit (fouGramMatrix (fun s ↦ fouProcess Γ (σ • 1) x₀ B s ω) t) :=
  (hB.ae_posDef_fouGramMatrix hH1 hσ hΓ x₀).mono fun _ h t ht ↦ (h t ht).isUnit

/-- Simultaneous `P`-a.s. strict positivity `(fouGramMatrix ... t).det > 0` for every `t > 0`. -/
theorem IsMultiDimTwoSidedFBM.ae_det_pos_fouGramMatrix {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H σ : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hH1 : H < 1) (hσ : σ ≠ 0) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (x₀ : Fin d → ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      0 < (fouGramMatrix (fun s ↦ fouProcess Γ (σ • 1) x₀ B s ω) t).det :=
  (hB.ae_posDef_fouGramMatrix hH1 hσ hΓ x₀).mono fun _ h t ht ↦ (h t ht).det_pos

/-- Canonical bridge from `IsMultiDimTwoSidedFBM` (`1 / 3 < H ≤ 1 / 2`) to
`RoughPath.IsGaussianRoughProcess`. -/
theorem IsMultiDimTwoSidedFBM.toIsGaussianRoughProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) : IsGaussianRoughProcess d H B P :=
  isGaussianRoughProcess_fbm hH3 hH1 hB.isGaussianProcess hB.measurable_eval hB.continuous_paths
    hB.integral_eval (fun s t {_ _} hij ↦ by simp [hB.cov_eval s t _ _, hij])
    (fun {s t} hs ht i ↦ by simp [hB.cov_eval s t i i, twoSidedFBMCov_of_nonneg H hs ht])

end GramPosDef

/-! ### 3. Section 4.2.1 Corollary 4.2 and Counterexample to the Unscaled Formula -/

section Cor4_2

/-- Simplification of `fouRoughIntegralXDB` when the fOU process starts at `0` and `b 0 = 0`. -/
theorem fouRoughIntegralXDB_zero_init {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb0 : b 0 = 0) (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    fouRoughIntegralXDB Γ S 0 b 𝔹 t = fouCrossXB Γ S 0 b 𝔹 (0, t) := by
  rw [fouRoughIntegralXDB_apply, fouProcess_zero_time Γ S 0 hb0]
  ext i j; simp

private lemma fouGramMatrix_eq_integral_outerProd {d : ℕ} {X : ℝ → (Fin d → ℝ)} (hX : Continuous X)
    (t : ℝ) :
    let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedSpace
    fouGramMatrix X t = ∫ s in (0 : ℝ)..t, matrixOuterProd (Fin d) (X s) (X s) := by
  dsimp only
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedSpace
  have hc : Continuous (fun s ↦ matrixOuterProd (Fin d) (X s) (X s)) :=
    (matrixOuterProdCLM d).continuous₂.comp (hX.prodMk hX)
  ext i j
  let entry : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact entry.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)

/-- **Repaired Corollary 4.2 (Eq. (4.21), `fOU_ActaMS.tex:1368–1374`)**: for $H \in (1/3, 1/2]$,
$X_0 = 0$,
and invertible empirical Gram matrix $\mathcal{L}_t(X)$,
$\widehat{\Gamma}_t^{\mathsf{T}} = \Gamma^{\mathsf{T}} - \sigma \mathcal{L}_t(X)^{-1}
\int_0^t X_s \otimes d_{\mathfrak{R}_1}\mathbf{B}^{H,\mathrm{It\hat{o}}}$. -/
theorem roughPathEstimator_transpose_eq_sub_ito {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) {t : ℝ}
    (hL : IsUnit (fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) 0 (fun u _ ↦ b u) r ()) t)) :
    (roughPathEstimator (fun r ↦ fouProcess Γ (σ • 1) 0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ (σ • 1) 0 b 𝔹) t)ᵀ =
      Γᵀ - σ • ((fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) 0 (fun u _ ↦ b u) r ()) t)⁻¹ *
        fouRoughIntegralXDB Γ (σ • 1) 0 b 𝔹 t) := by
  let _ : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.frobeniusNormedSpace
  let _ : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))
  let X : ℝ → (Fin d → ℝ) := fun r ↦ fouProcess Γ (σ • 1) 0 (fun u _ ↦ b u) r ()
  have hcr := fou_rough_chain_rule_smul_one Γ σ 0 hb hb0 𝔹 t
  rw [← roughCrossIntegral_eq_fouRoughIntegralX, ← fouGramMatrix_eq_integral_outerProd
    (continuous_fouProcess Γ (σ • 1) 0 (B := fun u _ ↦ b u) (ω := ()) hb) t] at hcr
  rw [roughPathEstimator_transpose]
  change -(fouGramMatrix X t)⁻¹ * roughCrossIntegral X (fouStepTwo Γ (σ • 1) 0 b 𝔹) t = _
  rw [hcr, Matrix.neg_mul, Matrix.mul_add, neg_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL),
    Matrix.one_mul, Matrix.mul_smul, ← sub_eq_add_neg]

/-- Unit-volatility specialization ($\sigma = 1$) of `roughPathEstimator_transpose_eq_sub_ito`,
matching the printed identity Eq. (4.21) of `arXiv:1803.11039v3`. -/
theorem roughPathEstimator_transpose_eq_sub_ito_unit {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (𝔹 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) {t : ℝ}
    (hL : IsUnit (fouGramMatrix (fun r ↦ fouProcess Γ 1 0 (fun u _ ↦ b u) r ()) t)) :
    (roughPathEstimator (fun r ↦ fouProcess Γ 1 0 (fun u _ ↦ b u) r ())
        (fouStepTwo Γ 1 0 b 𝔹) t)ᵀ =
      Γᵀ - (fouGramMatrix (fun r ↦ fouProcess Γ 1 0 (fun u _ ↦ b u) r ()) t)⁻¹ *
        fouRoughIntegralXDB Γ 1 0 b 𝔹 t := by
  simpa only [one_smul] using roughPathEstimator_transpose_eq_sub_ito Γ 1 hb hb0 𝔹
    (by simpa only [one_smul] using hL)

/-- **Unconditional `P`-a.s. Corollary 4.2** for all $t > 0$ (no `IsUnit` hypothesis smuggled). -/
theorem IsMultiDimTwoSidedFBM.ae_roughPathEstimator_transpose_eq_sub_ito {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {H σ : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (hH1 : H < 1) (hσ : σ ≠ 0)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef)
    (𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 < t →
      (roughPathEstimator (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω)
          (fouStepTwo Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) t)ᵀ =
        Γᵀ - σ • ((fouGramMatrix (fun r ↦ fouProcess Γ (σ • 1) 0 B r ω) t)⁻¹ *
          fouRoughIntegralXDB Γ (σ • 1) 0 (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t) := by
  filter_upwards [hB.ae_isUnit_fouGramMatrix hH1 hσ hΓ 0] with ω hω t ht
  exact roughPathEstimator_transpose_eq_sub_ito Γ σ (hB.continuous_paths ω) (hB.eval_zero ω)
    (fbmItoStepTwo H Γ (𝔹 · ω)) (hω t ht)

/-- **Genuine-carrier counterexample to the unscaled printed Corollary 4.2 formula** (Eq. (4.21),
`fOU_ActaMS.tex:1371–1373` of `arXiv:1803.11039v3`): for $d = 1$, $H = 1/2$, $\Gamma = 1$,
$\sigma = 2$, $x_0 = 0$, and $t = 1$, the unscaled identity fails to hold almost surely
(`¬ ∀ᵐ ω ∂P, ...`). -/
theorem not_cor_4_2_unscaled :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ → Ω → (Fin 1 → ℝ)) (𝔹 : ℝ × ℝ → Ω → Matrix (Fin 1) (Fin 1) ℝ),
      IsMultiDimTwoSidedFBM 1 (1 / 2) B P ∧ IsGaussianRoughProcess 1 (1 / 2) B P ∧
      IsGaussianRoughPathLift 1 (1 / 2) B 𝔹 P ∧
      ¬ ∀ᵐ ω ∂P,
        let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
        let X : ℝ → (Fin 1 → ℝ) := fun s ↦ fouProcess Γ ((2 : ℝ) • 1) 0 B s ω
        let 𝔹_ito : ℝ × ℝ → Matrix (Fin 1) (Fin 1) ℝ := fbmItoStepTwo (1 / 2) Γ (𝔹 · ω)
        (roughPathEstimator X (fouStepTwo Γ ((2 : ℝ) • 1) 0 (B · ω) 𝔹_ito) 1)ᵀ =
          Γᵀ - (fouGramMatrix X 1)⁻¹ * fouRoughIntegralXDB Γ ((2 : ℝ) • 1) 0 (B · ω) 𝔹_ito 1 := by
  obtain ⟨Ω, mΩ, P, hP, B, hB⟩ := exists_isMultiDimTwoSidedFBM 1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hProc := hB.toIsGaussianRoughProcess (by norm_num) (by norm_num)
  obtain ⟨𝔹, h𝔹⟩ := exists_isGaussianRoughPathLift hProc
  refine ⟨Ω, mΩ, P, hP, B, 𝔹, hB, hProc, h𝔹, fun hbad ↦ ?_⟩
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X (ω : Ω) (s : ℝ) : Fin 1 → ℝ := fouProcess Γ ((2 : ℝ) • 1) 0 B s ω
  let 𝔹_ito (ω : Ω) (st : ℝ × ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fbmItoStepTwo (1 / 2) Γ (𝔹 · ω) st
  have hbound : ∀ᵐ ω ∂P, |X ω 1 0| ≤ 2 := by
    filter_upwards [hbad, hB.ae_roughPathEstimator_transpose_eq_sub_ito (σ := 2)
        (by norm_num) (by norm_num) Matrix.PosDef.one 𝔹,
      hB.ae_posDef_fouGramMatrix_at (σ := 2) (by norm_num) (by norm_num) Matrix.PosDef.one 0
        zero_lt_one] with ω hbad_ω hrep_ω hpd_ω
    let M := (fouGramMatrix (X ω) 1)⁻¹ * fouRoughIntegralXDB Γ ((2 : ℝ) • 1) 0 (B · ω) (𝔹_ito ω) 1
    have hM0 : M = 0 := by
      have h2 := congrArg (1 - ·) ((hrep_ω 1 zero_lt_one).symm.trans hbad_ω)
      simp only [Matrix.transpose_one, sub_sub_cancel] at h2; ext i j
      have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢; linarith
    have hJ0 : fouRoughIntegralXDB Γ ((2 : ℝ) • 1) 0 (B · ω) (𝔹_ito ω) 1 = 0 := by
      have h3 := congrArg (fouGramMatrix (X ω) 1 * ·) hM0; dsimp [M] at h3
      rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hpd_ω.isUnit), Matrix.one_mul, Matrix.mul_zero] at h3
    let _ : NormedAddCommGroup (Matrix (Fin 1) (Fin 1) ℝ) := Matrix.frobeniusNormedAddCommGroup
    let _ : NormedSpace ℝ (Matrix (Fin 1) (Fin 1) ℝ) := Matrix.frobeniusNormedSpace
    let _ : CompleteSpace (Matrix (Fin 1) (Fin 1) ℝ) :=
      inferInstanceAs (CompleteSpace (Fin 1 → Fin 1 → ℝ))
    have hcr00 := congrFun (congrFun (fou_rough_chain_rule_smul_one Γ 2 0
      (hB.continuous_paths ω) (hB.eval_zero ω) (𝔹_ito ω) 1) 0) 0
    have hgram00 : (∫ s in (0 : ℝ)..1, matrixOuterProd (Fin 1) (X ω s) (X ω s)) 0 0 =
        fouGramMatrix (X ω) 1 0 0 := (congrFun (congrFun (fouGramMatrix_eq_integral_outerProd
      (continuous_fouProcess Γ ((2 : ℝ) • 1) 0 (hB.continuous_paths ω)) 1) 0) 0).symm
    have hadd_tr := congrFun (congrFun (fouStepTwo_add_transpose Γ ((2 : ℝ) • 1) 0
      (hB.continuous_paths ω) (𝔹 := fun st ↦ 𝔹 st ω) (s := 0) (t := 1) (h𝔹.isGeometric ω 0 1)) 0) 0
    have hshift := congrFun (congrFun (fouStepTwo_fbmItoStepTwo (1 / 2) Γ ((2 : ℝ) • 1) 0
      (B · ω) (𝔹 · ω) 0 1) 0) 0
    have hx0 : X ω 0 = 0 := fouProcess_zero_time Γ ((2 : ℝ) • 1) 0 (hB.eval_zero ω)
    rw [fouItoCorrection_half Γ zero_le_one,
      fouItoCorrection_zero (by norm_num) Γ, sub_zero] at hshift
    change _ = _ at hadd_tr
    rw [show fouProcess Γ ((2 : ℝ) • 1) 0 (fun r _ ↦ B r ω) 0 () = X ω 0 from rfl,
      show fouProcess Γ ((2 : ℝ) • 1) 0 (fun r _ ↦ B r ω) 1 () = X ω 1 from rfl, hx0] at hadd_tr
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.one_apply_eq, Matrix.add_apply, sub_zero,
      matrixOuterProd_apply, Γ] at hshift hadd_tr; norm_num at hshift
    simp only [Γ, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, Matrix.one_apply_eq, mul_one, Matrix.smul_apply, smul_eq_mul,
      hJ0, Matrix.zero_apply, mul_zero, add_zero] at hcr00
    change fouRoughIntegralX (X ω) (fouStepTwo 1 ((2 : ℝ) • 1) 0 (B · ω) (𝔹_ito ω)) 0 1 0 0 =
      -((∫ s in (0 : ℝ)..1, matrixOuterProd (Fin 1) (X ω s) (X ω s)) 0 0) at hcr00
    rw [show fouRoughIntegralX (X ω) (fouStepTwo 1 ((2 : ℝ) • 1) 0 (B · ω) (𝔹_ito ω))
        0 1 0 0 = fouStepTwo 1 ((2 : ℝ) • 1) 0 (B · ω) (𝔹_ito ω) (0, 1) 0 0 by
      simp [fouRoughIntegralX_apply, X, hx0], hgram00] at hcr00
    have hsq : X ω 1 0 ^ 2 ≤ 4 := by linarith [hpd_ω.diag_pos (i := 0), sq (X ω 1 0)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let Z : Ω → ℝ := fun ω ↦ X ω 1 0
  have hZ_eq (ω : Ω) : Z ω = fouOneSided1D 2 1 0 (fun r ω' ↦ B r ω' 0) 1 ω := by
    simpa [Z, X, Γ, ← Matrix.diagonal_one] using
      fouProcess_diagonal_apply (fun _ ↦ 1) 2 0 (hB.continuous_paths ω) 1 0
  have hZ_gauss : HasGaussianLaw Z P :=
    (((hB.coord 0).isGaussianProcess_fouOneSided1D 2 1 0).hasGaussianLaw_eval 1).congr
      (.of_forall fun ω ↦ (hZ_eq ω).symm)
  have hZ_var : 0 < Var[Z; P] := by
    simpa [Z, hZ_eq] using variance_fouOneSided1D_linear_comb_pos (k := 1) (s := fun _ ↦ 1)
      (w := fun _ ↦ 1) (by norm_num) (by norm_num) zero_lt_one 0 (hB.coord 0)
      (fun _ ↦ zero_lt_one) (fun _ _ h ↦ absurd (Subsingleton.elim _ _) h.ne)
      (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
  have hIoi0 : (P.map Z) (Ioi 2) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ_gauss.aemeasurable measurableSet_Ioi]
    exact measure_mono_null (show Z ⁻¹' Ioi 2 ⊆ {ω | ¬|X ω 1 0| ≤ 2} from fun ω hω hle ↦
      not_le_of_gt hω (le_trans (le_abs_self _) hle)) (ae_iff.mp hbound)
  rw [hZ_gauss.map_eq_gaussianReal] at hIoi0
  exact ENNReal.zero_ne_top (((gaussianReal_absolutelyContinuous' (∫ ω, Z ω ∂P)
    (ne_of_gt (Real.toNNReal_pos.mpr hZ_var))) hIoi0).symm.trans Real.volume_Ioi)

end Cor4_2

/-! ### 4. Section 4.3 Theorem 4.9: Pathwise Stability under `pRoughDist` -/

section PathwiseStability

open scoped Matrix.Norms.Frobenius

private lemma tendsto_matrix_det_of_entry {ι : Type*} {l : Filter ι} {d : ℕ}
    {Aseq : ι → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (htend : ∀ i j : Fin d, Tendsto (fun n ↦ Aseq n i j) l (𝓝 (A i j))) :
    Tendsto (fun n ↦ (Aseq n).det) l (𝓝 A.det) := by
  simp_rw [Matrix.det_apply]
  exact tendsto_finsetSum _ fun σ _ ↦ (tendsto_finsetProd _ fun i _ ↦ htend (σ i) i).const_smul _

private lemma tendsto_matrix_inv_of_entry {ι : Type*} {l : Filter ι} {d : ℕ}
    {Aseq : ι → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ} (hdet : A.det ≠ 0)
    (htend : ∀ i j : Fin d, Tendsto (fun n ↦ Aseq n i j) l (𝓝 (A i j))) :
    ∀ i j : Fin d, Tendsto (fun n ↦ (Aseq n)⁻¹ i j) l (𝓝 (A⁻¹ i j)) := fun i j ↦ by
  have hadj : Tendsto (fun n ↦ (Aseq n).adjugate i j) l (𝓝 (A.adjugate i j)) := by
    simp_rw [Matrix.adjugate_apply]
    refine tendsto_matrix_det_of_entry fun p q ↦ ?_
    by_cases hpj : p = j
    · subst hpj; simp only [Matrix.updateRow_self]; exact tendsto_const_nhds
    · simp only [Matrix.updateRow_ne hpj]; exact htend p q
  simpa [Matrix.inv_def, Ring.inverse_eq_inv'] using
    ((tendsto_matrix_det_of_entry htend).inv₀ hdet).mul hadj

private noncomputable def coordProdCLM {d : ℕ} (i j : Fin d) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v ↦ u i * v j)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)) 1 fun u v ↦ by
      simpa [abs_mul] using mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j)
        (abs_nonneg _) (norm_nonneg _)

private lemma roughCrossIntegral_eq_anchoredTrace {d : ℕ} (X : ℝ → (Fin d → ℝ))
    (𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    roughCrossIntegral X 𝕏 t = matrixOuterProdCLM d (X 0) (X t - X 0) + 𝕏 (0, t) := by
  ext i j; simp [roughCrossIntegral_apply, matrixOuterProdCLM_apply]; ring

/-- Identification of `roughCrossIntegral X 𝕏 t` with Gubinelli `RoughPath.roughIntegral` when
`(X, 𝕏)` lifts to a `HolderRoughPath` on `[0, t]` (`0 ≤ t`). -/
theorem roughCrossIntegral_eq_roughIntegral {d : ℕ} {t : ℝ} (ht : 0 ≤ t) {α : ℝ≥0}
    (X : HolderRoughPath (matrixOuterProdCLM d) α (Icc 0 t))
    {x : ℝ → (Fin d → ℝ)} {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hx_inc : ∀ p q : Icc 0 t, X.1.1 (p, q) = x q - x p)
    (h𝕏_eq : ∀ p q : Icc 0 t, X.1.2 (p, q) = 𝕏 (p, q)) :
    roughCrossIntegral x 𝕏 t =
      roughIntegral ht X (matrixContractionCLM d (Matrix (Fin d) (Fin d) ℝ))
        (matrixSelfControlledPath ht X x hx_inc)
        (⟨0, left_mem_Icc.mpr ht⟩, ⟨t, right_mem_Icc.mpr ht⟩) := by
  rw [roughCrossIntegral_eq_fouRoughIntegralX, fouRoughIntegralX_eq_roughIntegral ht X hx_inc h𝕏_eq]

private lemma tendsto_fouGramMatrix_entry_of_pRoughDist {ι : Type*} {l : Filter ι} {d : ℕ}
    {p T : ℝ} (hT : 0 ≤ T) {Xseq : ι → (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    {X : (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    (hX : IsPRoughPathOn (matrixOuterProdCLM d) p X.1 X.2 0 T)
    (hseq : ∀ᶠ n in l, IsPRoughPathOn (matrixOuterProdCLM d) p (Xseq n).1 (Xseq n).2 0 T)
    (htend : Tendsto (fun n ↦ ‖(Xseq n).1 0 - X.1 0‖ + pRoughDist p 0 T (Xseq n) X) l (𝓝 0))
    (i j : Fin d) :
    Tendsto (fun n ↦ fouGramMatrix (Xseq n).1 T i j) l (𝓝 (fouGramMatrix X.1 T i j)) := by
  rcases isPRoughPathOn_iff.mp hX with ⟨_, _, _, hcX, _, hvX, _⟩
  exact tendsto_integral_bilinear_self_of_pRoughDist (by linarith) hT (coordProdCLM i j) hcX hvX
    (hseq.mono fun _ hn ↦ (isPRoughPathOn_iff.mp hn).2.2.2.1)
    (hseq.mono fun _ hn ↦ hvX.sub (isPRoughPathOn_iff.mp hn).2.2.2.2.2.1 (by linarith)) htend

/-- **Gram matrix continuity under `RoughPath.pRoughDist`**: if `(Xseq n)` converges to `X` in
`‖X_n(0) - X(0)‖ + pRoughDist p 0 T (Xseq n) X`, then `fouGramMatrix (Xseq n).1 T →
fouGramMatrix X.1 T` (`arXiv:1803.11039v3`, Section 4.3). -/
theorem tendsto_fouGramMatrix_of_pRoughDist {ι : Type*} {l : Filter ι} {d : ℕ} {p T : ℝ}
    (hT : 0 ≤ T) {Xseq : ι → (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    {X : (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    (hX : IsPRoughPathOn (matrixOuterProdCLM d) p X.1 X.2 0 T)
    (hseq : ∀ᶠ n in l, IsPRoughPathOn (matrixOuterProdCLM d) p (Xseq n).1 (Xseq n).2 0 T)
    (htend : Tendsto (fun n ↦ ‖(Xseq n).1 0 - X.1 0‖ + pRoughDist p 0 T (Xseq n) X) l (𝓝 0)) :
    Tendsto (fun n ↦ fouGramMatrix (Xseq n).1 T) l (𝓝 (fouGramMatrix X.1 T)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_fouGramMatrix_entry_of_pRoughDist hT hX hseq htend i j

/-- **Rough cross-integral continuity under `RoughPath.pRoughDist`**: if `(Xseq n)` converges to
`X` in `‖X_n(0) - X(0)‖ + pRoughDist p 0 T (Xseq n) X`, then `roughCrossIntegral` converges. -/
theorem tendsto_roughCrossIntegral_of_pRoughDist {ι : Type*} {l : Filter ι} {d : ℕ} {p T : ℝ}
    (hT : 0 ≤ T) {Xseq : ι → (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    {X : (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    (hX : IsPRoughPathOn (matrixOuterProdCLM d) p X.1 X.2 0 T)
    (hseq : ∀ᶠ n in l, IsPRoughPathOn (matrixOuterProdCLM d) p (Xseq n).1 (Xseq n).2 0 T)
    (htend : Tendsto (fun n ↦ ‖(Xseq n).1 0 - X.1 0‖ + pRoughDist p 0 T (Xseq n) X) l (𝓝 0)) :
    Tendsto (fun n ↦ roughCrossIntegral (Xseq n).1 (Xseq n).2 T) l
      (𝓝 (roughCrossIntegral X.1 X.2 T)) := by
  rcases isPRoughPathOn_iff.mp hX with ⟨_, _, _, _, _, hvX, hv𝕏⟩
  simp_rw [roughCrossIntegral_eq_anchoredTrace]
  exact tendsto_anchoredTraceIntegral_of_pRoughDist (by linarith) hT (matrixOuterProdCLM d)
    (hseq.mono fun _ hn ↦ hvX.sub (isPRoughPathOn_iff.mp hn).2.2.2.2.2.1 (by linarith))
    (hseq.mono fun _ hn ↦ hv𝕏.sub (isPRoughPathOn_iff.mp hn).2.2.2.2.2.2 (by linarith)) htend

/-- **Theorem 4.9 (Pathwise stability of `roughPathEstimator`)**: at any $p$-rough path
`X = (X^1, X^2)` on $[0, T]$ with invertible Gram matrix `fouGramMatrix X.1 T`,
`roughPathEstimator (Xseq n).1 (Xseq n).2 T → roughPathEstimator X.1 X.2 T` whenever
`‖(Xseq n).1 0 - X.1 0‖ + pRoughDist p 0 T (Xseq n) X → 0`. -/
theorem tendsto_roughPathEstimator_of_pRoughDist {ι : Type*} {l : Filter ι} {d : ℕ} {p T : ℝ}
    (hT : 0 ≤ T) {Xseq : ι → (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    {X : (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    (hX : IsPRoughPathOn (matrixOuterProdCLM d) p X.1 X.2 0 T)
    (hL : IsUnit (fouGramMatrix X.1 T))
    (hseq : ∀ᶠ n in l, IsPRoughPathOn (matrixOuterProdCLM d) p (Xseq n).1 (Xseq n).2 0 T)
    (htend : Tendsto (fun n ↦ ‖(Xseq n).1 0 - X.1 0‖ + pRoughDist p 0 T (Xseq n) X) l (𝓝 0)) :
    Tendsto (fun n ↦ roughPathEstimator (Xseq n).1 (Xseq n).2 T) l
      (𝓝 (roughPathEstimator X.1 X.2 T)) := by
  have hinv := tendsto_matrix_inv_of_entry ((Matrix.isUnit_iff_isUnit_det _).mp hL).ne_zero
    (tendsto_fouGramMatrix_entry_of_pRoughDist hT hX hseq htend)
  have hcross := tendsto_roughCrossIntegral_of_pRoughDist hT hX hseq htend
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [roughPathEstimator_apply, Matrix.mul_apply]
  exact (tendsto_finsetSum _ fun k _ ↦ (hinv j k).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hcross k) i)).neg

/-- **Theorem 4.9 (pinned at `X.1 0`)**: filter continuity of `roughPathEstimator · · T` with
respect to `pRoughDist p 0 T` along `p`-rough paths with `(Xseq n).1 0 = X.1 0`. -/
theorem tendsto_roughPathEstimator_of_pRoughDist_pinned {ι : Type*} {l : Filter ι} {d : ℕ}
    {p T : ℝ} (hT : 0 ≤ T) {Xseq : ι → (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    {X : (ℝ → (Fin d → ℝ)) × (ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ)}
    (hX : IsPRoughPathOn (matrixOuterProdCLM d) p X.1 X.2 0 T)
    (hL : IsUnit (fouGramMatrix X.1 T))
    (hseq : ∀ᶠ n in l, IsPRoughPathOn (matrixOuterProdCLM d) p (Xseq n).1 (Xseq n).2 0 T)
    (hpin : ∀ᶠ n in l, (Xseq n).1 0 = X.1 0)
    (htend : Tendsto (fun n ↦ pRoughDist p 0 T (Xseq n) X) l (𝓝 0)) :
    Tendsto (fun n ↦ roughPathEstimator (Xseq n).1 (Xseq n).2 T) l
      (𝓝 (roughPathEstimator X.1 X.2 T)) :=
  tendsto_roughPathEstimator_of_pRoughDist hT hX hL hseq <| by
    simpa only [zero_add] using Filter.Tendsto.congr' (hpin.mono fun n hn ↦ by simp [hn])
      ((tendsto_const_nhds (x := (0 : ℝ))).add htend)

/-- **Theorem 4.9 ($\varepsilon$-$\delta$ stability)**: for every $\varepsilon > 0$ there exists
$\delta > 0$ such that any $p$-rough path $(Y, \mathbb{Y})$ on $[0, T]$ with $Y_0 = X_0$ and
`pRoughDist p 0 T (Y, 𝕐) (X, 𝕏) < δ` satisfies `‖roughPathEstimator Y 𝕐 T -
roughPathEstimator X 𝕏 T‖ < ε`. -/
theorem exists_delta_norm_roughPathEstimator_sub_lt_of_pRoughDist {d : ℕ} {p T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → (Fin d → ℝ)} {𝕏 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hX : IsPRoughPathOn (matrixOuterProdCLM d) p X 𝕏 0 T)
    (hL : IsUnit (fouGramMatrix X T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (Y : ℝ → (Fin d → ℝ)) (𝕐 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ),
      Y 0 = X 0 → IsPRoughPathOn (matrixOuterProdCLM d) p Y 𝕐 0 T →
      pRoughDist p 0 T (Y, 𝕐) (X, 𝕏) < δ →
      ‖roughPathEstimator Y 𝕐 T - roughPathEstimator X 𝕏 T‖ < ε := by
  by_contra hno; push Not at hno
  choose Y 𝕐 hY0 hY_rp hdist hge using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  exact absurd (ge_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_roughPathEstimator_of_pRoughDist_pinned hT hX hL (.of_forall hY_rp) (.of_forall hY0)
      (squeeze_zero (fun n ↦ pRoughDist_nonneg p 0 T (Y n, 𝕐 n) (X, 𝕏))
        (fun n ↦ (hdist n).le) tendsto_one_div_add_atTop_nhds_zero_nat)))
    (.of_forall hge)) (not_le_of_gt hε)

/-- **Theorem 4.9 for fOU Itô rough paths (`arXiv:1803.11039v3`, Section 4.3)**: for
$H \in (1/3, 1/2]$, $\sigma \neq 0$, symmetric positive-definite $\Gamma$, $T > 0$, and any
Gaussian geometric rough path lift $\mathbb{B}$ of $B$, for $P$-a.e. $\omega$ simultaneously for
all $p \in (1/H, 3)$, the fOU Itô rough path $(X(\omega), \mathbb{X}^{\mathrm{Ito}}(\omega))$
is a $p$-rough path on $[0, T]$ with invertible Gram matrix $\mathcal{L}_T(X(\omega))$ at which
`roughPathEstimator · · T` is $\varepsilon$-$\delta$ continuous in `RoughPath.pRoughDist p 0 T`. -/
theorem IsMultiDimTwoSidedFBM.ae_pRoughDist_continuous_roughPathEstimator {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {H σ : ℝ} {B : ℝ → Ω → (Fin d → ℝ)}
    {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2) (hσ : σ ≠ 0)
    {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (x₀ : Fin d → ℝ) {T : ℝ} (hT : 0 < T)
    (h𝔹 : IsGaussianRoughPathLift d H B 𝔹 P) :
    ∀ᵐ ω ∂P,
      let X : ℝ → (Fin d → ℝ) := fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω
      let 𝕏_ito : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ :=
        fouStepTwo Γ (σ • 1) x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))
      IsUnit (fouGramMatrix X T) ∧
      ∀ p : ℝ, 1 / H < p → p < 3 →
        IsPRoughPathOn (matrixOuterProdCLM d) p X 𝕏_ito 0 T ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
          ∀ (Y : ℝ → (Fin d → ℝ)) (𝕐 : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ),
            Y 0 = x₀ → IsPRoughPathOn (matrixOuterProdCLM d) p Y 𝕐 0 T →
            pRoughDist p 0 T (Y, 𝕐) (X, 𝕏_ito) < δ →
            ‖roughPathEstimator Y 𝕐 T - roughPathEstimator X 𝕏_ito T‖ < ε := by
  filter_upwards [hB.ae_isUnit_fouGramMatrix (lt_of_le_of_lt hH1 (by norm_num)) hσ hΓ x₀,
    h𝔹.ae_forall_isPRoughPathOn hH3] with ω hunit hB_rp
  refine ⟨hunit T hT, fun p hp1 hp3 ↦ ?_⟩
  have hX_rp : IsPRoughPathOn (matrixOuterProdCLM d) p
      (fun r ↦ fouProcess Γ (σ • 1) x₀ B r ω)
      (fouStepTwo Γ (σ • 1) x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω))) 0 T :=
    isPRoughPathOn_fouStepTwo hT.le Γ (σ • 1) x₀
      (isPRoughPathOn_fbmItoStepTwo hB.hurst_pos Γ (hB_rp T p hT.le hp1 hp3))
  exact ⟨hX_rp, fun ε hε ↦ by simpa [fouProcess_zero_time Γ (σ • 1) x₀ (hB.eval_zero ω)] using
    exists_delta_norm_roughPathEstimator_sub_lt_of_pRoughDist hT.le hX_rp (hunit T hT) hε⟩

end PathwiseStability

end Papers.arxiv_1803_11039
