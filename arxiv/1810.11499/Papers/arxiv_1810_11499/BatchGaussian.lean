module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parinaz Farajiparvar, Ahmad Beirami,
   Matthew Nokleby, "Information Bottleneck Methods for Distributed Learning", arXiv:1810.11499
   (v1), https://arxiv.org/abs/1810.11499. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.GaussianBottleneckOptimality
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import PaperLib.Analysis.Matrix.OstrowskiCongruence
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Batch Data: Covariance Sufficiency and Linear Compressor Reduction

Formalization of the Gaussian batch data model (`problem_setting.tex:5-47`), sufficient
statistic reduction `X - θ - X̄_k`, and reduction from general `kd × kd` linear compressors on
`X^k` to `d × d` linear compressors on `X̄_k` (`results_batch.tex:1-17`) of Farajiparvar, Beirami,
and Nokleby, *Information Bottleneck Methods for Distributed Learning* (`arXiv:1810.11499v1`),
proved under standard Lean axioms. Closed-form trade-offs, iterative updates, and scaling laws
appear in `BatchGaussianTradeoff`.

## Main declarations

- **Gaussian batch model & sufficiency**: `gaussianTestCov`, `gaussianSampleMeanCov`,
  `gaussianSampleMeanCondTestCov`, `gaussianTestCondSampleMeanCov`, `gaussianBatchSampleCov`,
  `gaussianBatchSampleCondTestCov`, `gaussianBatchJointCov`, `gaussianTestMeanJointCov`,
  `gaussianBatchMeanMap`, `map_gaussianBatchMeanMap_multivariateGaussian`,
  `gaussianBatchJointCov_gaussianCondCov_eq`, `gaussianBatchJointCov_gaussianCondKernel_eq`,
  `multivariateDiffEntropy_gaussianBatch_condKernel_eq`, `gaussianBatch_condEntropy_chainRule`.
- **Linear compressor reduction**: `gaussianBatchBlockSum`, `gaussianBatchOrthResidual`,
  `gaussianBatchResidualCov`, `gaussianBatchWhitenedBlockSum`, `gaussianBatchLiftProj`,
  `gaussianLinearRelInfo_batch_eq_whitened`, `gaussianLinearRate_whitened_le_batch`,
  `gaussianIBObjective_optProj_le_batch`, `gaussianIBObjective_batch_liftProj_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped BigOperators Matrix MatrixOrder Kronecker

/-! ### 1. Gaussian Batch Model, Covariance Algebra, and Sufficiency -/

section BatchModel

section BatchDefs

variable {ι : Type*}

/-- Marginal test-point covariance `Σ_X = Σ_θ + Σ_x`. -/
def gaussianTestCov (covTheta covX : Matrix ι ι ℝ) : Matrix ι ι ℝ := covTheta + covX

theorem gaussianTestCov_def (covTheta covX : Matrix ι ι ℝ) :
    gaussianTestCov covTheta covX = covTheta + covX := by dsimp [gaussianTestCov]

@[simp, grind =] theorem gaussianTestCov_apply (covTheta covX : Matrix ι ι ℝ) (i j : ι) :
    gaussianTestCov covTheta covX i j = covTheta i j + covX i j := by
  dsimp [gaussianTestCov]

/-- Sample-mean covariance `Σ_{X̄_k} = Σ_θ + k⁻¹ • Σ_x`. -/
def gaussianSampleMeanCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  covTheta + (k : ℝ)⁻¹ • covX

theorem gaussianSampleMeanCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianSampleMeanCov covTheta covX k = covTheta + (k : ℝ)⁻¹ • covX := by
  dsimp [gaussianSampleMeanCov]

@[simp, grind =] theorem gaussianSampleMeanCov_apply (covTheta covX : Matrix ι ι ℝ) (k : ℕ)
    (i j : ι) :
    gaussianSampleMeanCov covTheta covX k i j = covTheta i j + (k : ℝ)⁻¹ * covX i j := by
  dsimp [gaussianSampleMeanCov]

/-- `k`-sample training covariance `Σ_{X^k}`. -/
def gaussianBatchSampleCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    Matrix (Fin k × ι) (Fin k × ι) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦ covTheta a b + if i = j then covX a b else 0

theorem gaussianBatchSampleCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchSampleCov covTheta covX k =
      Matrix.of fun (i, a) (j, b) ↦ covTheta a b + if i = j then covX a b else 0 := by
  dsimp [gaussianBatchSampleCov]

@[simp, grind =] theorem gaussianBatchSampleCov_apply (covTheta covX : Matrix ι ι ℝ) (k : ℕ)
    (i j : Fin k) (a b : ι) :
    gaussianBatchSampleCov covTheta covX k (i, a) (j, b) =
      covTheta a b + if i = j then covX a b else 0 := by
  dsimp [gaussianBatchSampleCov]

private def batchCrossCov (covTheta : Matrix ι ι ℝ) (k : ℕ) : Matrix ι (Fin k × ι) ℝ :=
  Matrix.of fun a (_, b) ↦ covTheta a b

private def batchCopyMat (ι : Type*) [DecidableEq ι] (k : ℕ) : Matrix ι (Fin k × ι) ℝ :=
  Matrix.of fun a (_, b) ↦ if a = b then 1 else 0

/-- Joint covariance of `(X, X^k)`. -/
def gaussianBatchJointCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    Matrix (ι ⊕ (Fin k × ι)) (ι ⊕ (Fin k × ι)) ℝ :=
  Matrix.fromBlocks (gaussianTestCov covTheta covX) (batchCrossCov covTheta k)
    (batchCrossCov covTheta k)ᵀ (gaussianBatchSampleCov covTheta covX k)

theorem gaussianBatchJointCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchJointCov covTheta covX k =
      Matrix.fromBlocks (gaussianTestCov covTheta covX) (Matrix.of fun a (_, b) ↦ covTheta a b)
        (Matrix.of fun (_, a) b ↦ covTheta b a) (gaussianBatchSampleCov covTheta covX k) := by
  dsimp [gaussianBatchJointCov, batchCrossCov]

/-- Joint covariance of `(X, X̄_k)`. -/
def gaussianTestMeanJointCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (gaussianTestCov covTheta covX) covTheta covTheta
    (gaussianSampleMeanCov covTheta covX k)

theorem gaussianTestMeanJointCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianTestMeanJointCov covTheta covX k =
      Matrix.fromBlocks (gaussianTestCov covTheta covX) covTheta covTheta
        (gaussianSampleMeanCov covTheta covX k) := by dsimp [gaussianTestMeanJointCov]

/-- Linear sufficient-statistic map `(x, x^k) ↦ (x, k⁻¹ ∑ i, x_i)`. -/
def gaussianBatchMeanMap [DecidableEq ι] (k : ℕ) : Matrix (ι ⊕ ι) (ι ⊕ (Fin k × ι)) ℝ :=
  Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0
    (Matrix.of fun a (_, b) ↦ if a = b then (k : ℝ)⁻¹ else 0)

theorem gaussianBatchMeanMap_def [DecidableEq ι] (k : ℕ) :
    gaussianBatchMeanMap (ι := ι) k = Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0
      (Matrix.of fun a (_, b) ↦ if a = b then (k : ℝ)⁻¹ else 0) := by
  dsimp [gaussianBatchMeanMap]

variable [Fintype ι] [DecidableEq ι]

/-- Conditional sample-mean covariance `Σ_{X̄_k | X} = Σ_{X̄_k} - Σ_θ (Σ_θ + Σ_x)⁻¹ Σ_θ`. -/
def gaussianSampleMeanCondTestCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  gaussianSampleMeanCov covTheta covX k - covTheta * (gaussianTestCov covTheta covX)⁻¹ * covTheta

theorem gaussianSampleMeanCondTestCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianSampleMeanCondTestCov covTheta covX k =
      gaussianSampleMeanCov covTheta covX k -
        covTheta * (gaussianTestCov covTheta covX)⁻¹ * covTheta := by
  dsimp [gaussianSampleMeanCondTestCov]

/-- Conditional test covariance `Σ_{X | X̄_k} = Σ_X - Σ_θ Σ_{X̄_k}⁻¹ Σ_θ`. -/
def gaussianTestCondSampleMeanCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  gaussianTestCov covTheta covX - covTheta * (gaussianSampleMeanCov covTheta covX k)⁻¹ * covTheta

theorem gaussianTestCondSampleMeanCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianTestCondSampleMeanCov covTheta covX k =
      gaussianTestCov covTheta covX -
        covTheta * (gaussianSampleMeanCov covTheta covX k)⁻¹ * covTheta := by
  dsimp [gaussianTestCondSampleMeanCov]

/-- Conditional training-set covariance `Cov(X^k | X)`. -/
def gaussianBatchSampleCondTestCov (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    Matrix (Fin k × ι) (Fin k × ι) ℝ :=
  gaussianBatchSampleCov covTheta covX k -
    (batchCrossCov covTheta k)ᵀ * (gaussianTestCov covTheta covX)⁻¹ * batchCrossCov covTheta k

theorem gaussianBatchSampleCondTestCov_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchSampleCondTestCov covTheta covX k =
      gaussianBatchSampleCov covTheta covX k -
        Matrix.of (fun (p : Fin k × ι) b ↦ covTheta b p.2) * (gaussianTestCov covTheta covX)⁻¹ *
          Matrix.of (fun a (q : Fin k × ι) ↦ covTheta a q.2) := by
  dsimp [gaussianBatchSampleCondTestCov, batchCrossCov]

end BatchDefs

variable {ι : Type*}

private lemma posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩)
    fun v hv ↦ ?_
  let v₁ : m → ℝ := fun a ↦ v (Sum.inl a); let v₂ : n → ℝ := fun b ↦ v (Sum.inr b)
  have hq : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ v) =
      star v₁ ⬝ᵥ (A *ᵥ v₁) + star v₂ ⬝ᵥ (D *ᵥ v₂) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, v₁, v₂]
  rw [hq]
  have h1 := hA.posSemidef.dotProduct_mulVec_nonneg v₁
  have h2 := hD.posSemidef.dotProduct_mulVec_nonneg v₂
  by_cases hv₁ : v₁ = 0
  · have hv₂ : v₂ ≠ 0 := fun h ↦ hv (funext fun x ↦ by
      cases x with | inl a => exact congrFun hv₁ a | inr b => exact congrFun h b)
    linarith [hD.dotProduct_mulVec_pos hv₂]
  · linarith [hA.dotProduct_mulVec_pos hv₁]

theorem posDef_gaussianTestCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) : (gaussianTestCov covTheta covX).PosDef := by
  rw [gaussianTestCov_def]; exact hθ.add hx

theorem posDef_gaussianSampleMeanCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianSampleMeanCov covTheta covX k).PosDef := by
  rw [gaussianSampleMeanCov_def]
  exact hθ.add (hx.smul (inv_pos.mpr (Nat.cast_pos.mpr hk)))

theorem posDef_gaussianBatchJointCov [Finite ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (k : ℕ) :
    (gaussianBatchJointCov covTheta covX k).PosDef := by
  let _ := Fintype.ofFinite ι; classical
  let L : Matrix (ι ⊕ (Fin k × ι)) ι ℝ := Matrix.fromRows 1 (batchCopyMat ι k)ᵀ
  have hθsym : ∀ a b, covTheta a b = covTheta b a := fun a b ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hθ.isHermitian.eq b) a
  have hdecomp : gaussianBatchJointCov covTheta covX k = L * covTheta * Lᵀ +
      Matrix.fromBlocks covX 0 0 ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) := by
    ext (a | ⟨i, a⟩) (b | ⟨j, b⟩) <;>
      simp [L, batchCopyMat, gaussianBatchJointCov_def, Matrix.mul_apply, Matrix.one_apply, hθsym]
  rw [hdecomp, add_comm]
  have hθp : (L * covTheta * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hθ.posSemidef.mul_mul_conjTranspose_same L
  exact (posDef_fromBlocks_diag hx (Matrix.PosDef.one.kronecker hx)).add_posSemidef hθp

theorem posDef_gaussianTestMeanJointCov [Finite ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianTestMeanJointCov covTheta covX k).PosDef := by
  let _ := Fintype.ofFinite ι; classical
  let L : Matrix (ι ⊕ ι) ι ℝ := Matrix.fromRows (1 : Matrix ι ι ℝ) 1
  have hdecomp : gaussianTestMeanJointCov covTheta covX k =
      L * covTheta * Lᵀ + Matrix.fromBlocks covX 0 0 ((k : ℝ)⁻¹ • covX) := by
    ext (a | a) (b | b) <;> simp [L, gaussianTestMeanJointCov_def, Matrix.mul_apply,
      Matrix.one_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
  rw [hdecomp, add_comm]
  have hθp : (L * covTheta * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hθ.posSemidef.mul_mul_conjTranspose_same L
  exact (posDef_fromBlocks_diag hx
    (hx.smul (inv_pos.mpr (Nat.cast_pos.mpr hk)))).add_posSemidef hθp

theorem posDef_gaussianBatchSampleCov [Finite ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (k : ℕ) :
    (gaussianBatchSampleCov covTheta covX k).PosDef := by
  have h : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
      gaussianBatchSampleCov covTheta covX k := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  rw [← h]; exact (posDef_gaussianBatchJointCov hθ hx k).submatrix Sum.inr_injective

private lemma posDef_conj_symm [Fintype ι] {M N : Matrix ι ι ℝ} (hM : M.PosDef) (hN : N.PosDef) :
    (M * N * M).PosDef := by
  classical
  have hinj : Function.Injective (fun v : ι → ℝ ↦ v ᵥ* M) := fun x y hxy ↦ by
    have hu := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hu] using
      congrArg (fun w ↦ w ᵥ* M⁻¹) hxy
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
    show Mᵀ = M from by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq] using
    hN.mul_mul_conjTranspose_same hinj

section WithFintype

variable [Fintype ι] [DecidableEq ι]

theorem posDef_gaussianSampleMeanCondTestCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianSampleMeanCondTestCov covTheta covX k).PosDef := by
  let S := (gaussianTestMeanJointCov covTheta covX k).submatrix Sum.swap Sum.swap
  have hS : S.PosDef := (posDef_gaussianTestMeanJointCov hθ hx hk).submatrix
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)
  have hS22 : (S.submatrix Sum.inr Sum.inr).PosDef := by
    have : S.submatrix Sum.inr Sum.inr = gaussianTestCov covTheta covX := by ext a b; rfl
    rw [this]; exact posDef_gaussianTestCov hθ hx
  have heq : S.gaussianCondCov = gaussianSampleMeanCondTestCov covTheta covX k := by
    rw [Matrix.gaussianCondCov_of_posDef hS22, gaussianSampleMeanCondTestCov_def]; rfl
  rw [← heq]; exact hS.gaussianCondCov

theorem posDef_gaussianTestCondSampleMeanCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianTestCondSampleMeanCov covTheta covX k).PosDef := by
  have hS := posDef_gaussianTestMeanJointCov hθ hx hk
  have hS22 : ((gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr).PosDef := by
    have : (gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
        gaussianSampleMeanCov covTheta covX k := by ext a b; rfl
    rw [this]; exact posDef_gaussianSampleMeanCov hθ hx hk
  have heq : (gaussianTestMeanJointCov covTheta covX k).gaussianCondCov =
      gaussianTestCondSampleMeanCov covTheta covX k := by
    rw [Matrix.gaussianCondCov_of_posDef hS22, gaussianTestCondSampleMeanCov_def]; rfl
  rw [← heq]; exact hS.gaussianCondCov

theorem posDef_gaussianBatchSampleCondTestCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (k : ℕ) :
    (gaussianBatchSampleCondTestCov covTheta covX k).PosDef := by
  let S := (gaussianBatchJointCov covTheta covX k).submatrix Sum.swap Sum.swap
  have hS : S.PosDef := (posDef_gaussianBatchJointCov hθ hx k).submatrix
    (fun a b h ↦ by cases a <;> cases b <;> simp_all)
  have hS22 : (S.submatrix Sum.inr Sum.inr).PosDef := by
    have : S.submatrix Sum.inr Sum.inr = gaussianTestCov covTheta covX := by ext a b; rfl
    rw [this]; exact posDef_gaussianTestCov hθ hx
  have heq : S.gaussianCondCov = gaussianBatchSampleCondTestCov covTheta covX k := by
    rw [Matrix.gaussianCondCov_of_posDef hS22, gaussianBatchSampleCondTestCov_def]
    have h11 : S.submatrix Sum.inl Sum.inl = gaussianBatchSampleCov covTheta covX k := by
      ext ⟨i, a⟩ ⟨j, b⟩; rfl
    have h12 : S.submatrix Sum.inl Sum.inr = Matrix.of fun (p : Fin k × ι) b ↦ covTheta b p.2 := by
      ext ⟨i, a⟩ b; rfl
    have h21 : S.submatrix Sum.inr Sum.inl = Matrix.of fun a (q : Fin k × ι) ↦ covTheta a q.2 := by
      ext a ⟨j, b⟩; rfl
    have h22 : S.submatrix Sum.inr Sum.inr = gaussianTestCov covTheta covX := by ext a b; rfl
    rw [h11, h12, h21, h22]
  rw [← heq]; exact hS.gaussianCondCov

theorem posDef_gaussianSampleMeanCov_sub_condTestCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (k : ℕ) :
    (gaussianSampleMeanCov covTheta covX k -
      gaussianSampleMeanCondTestCov covTheta covX k).PosDef := by
  rw [gaussianSampleMeanCondTestCov_def, sub_sub_cancel]
  exact posDef_conj_symm hθ (posDef_gaussianTestCov hθ hx).inv

theorem posDef_gaussianTestCov_sub_condSampleMeanCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianTestCov covTheta covX - gaussianTestCondSampleMeanCov covTheta covX k).PosDef := by
  rw [gaussianTestCondSampleMeanCov_def, sub_sub_cancel]
  exact posDef_conj_symm hθ (posDef_gaussianSampleMeanCov hθ hx hk).inv

/-- Linear sufficiency map acts as `(x, x^k) ↦ (x, k⁻¹ ∑ i, x_i)`. -/
theorem gaussianBatchMeanMap_toEuclideanLin (k : ℕ) (x : EuclideanSpace ℝ (ι ⊕ (Fin k × ι))) :
    (∀ a : ι, (gaussianBatchMeanMap k).toEuclideanLin x (Sum.inl a) = x (Sum.inl a)) ∧
      (∀ a : ι, (gaussianBatchMeanMap k).toEuclideanLin x (Sum.inr a) =
        (k : ℝ)⁻¹ * ∑ i : Fin k, x (Sum.inr (i, a))) := by
  have hof : ∀ r, ((gaussianBatchMeanMap (ι := ι) k).toEuclideanLin x).ofLp r =
      (gaussianBatchMeanMap (ι := ι) k *ᵥ x.ofLp) r := fun r ↦
    congrFun (by simp [Matrix.toLin'_apply]) r
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [hof]
    simp [gaussianBatchMeanMap_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.one_apply]
  · rw [hof]
    simp only [gaussianBatchMeanMap_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Matrix.of_apply,
      ite_mul, zero_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp

private lemma batchCopyMat_mul_transpose (k : ℕ) :
    batchCopyMat ι k * (batchCopyMat ι k)ᵀ = (k : ℝ) • (1 : Matrix ι ι ℝ) := by
  ext a b
  simp only [batchCopyMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with h1 h2 <;> simp_all

private lemma batchCopyMat_mul_kronecker_one_mul_transpose (covX : Matrix ι ι ℝ) (k : ℕ) :
    batchCopyMat ι k * ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) * (batchCopyMat ι k)ᵀ =
      (k : ℝ) • covX := by
  ext a b
  simp only [batchCopyMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp [Finset.sum_ite_eq', mul_comm]

private lemma batchCopyMat_mul_const_left (M : Matrix ι ι ℝ) (k : ℕ) :
    M * batchCopyMat ι k = Matrix.of fun a (_, b) ↦ M a b := by
  ext a ⟨i, b⟩; simp [batchCopyMat, Matrix.mul_apply]

private lemma transpose_batchCopyMat_mul_const_right (M : Matrix ι ι ℝ) (k : ℕ) :
    (batchCopyMat ι k)ᵀ * M = Matrix.of fun (_, a) b ↦ M a b := by
  ext ⟨i, a⟩ b; simp [batchCopyMat, Matrix.mul_apply, eq_comm]

private lemma gaussianBatchSampleCov_eq_decomp (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchSampleCov covTheta covX k =
      (batchCopyMat ι k)ᵀ * covTheta * batchCopyMat ι k +
        (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [gaussianBatchSampleCov_apply, Matrix.mul_assoc,
    Matrix.mul_apply, batchCopyMat, Matrix.one_apply]

/-- Affine pushforward of `(X, X^k)` under `(x, x^k) ↦ (x, X̄_k)` yields `(X, X̄_k)`. -/
theorem map_gaussianBatchMeanMap_multivariateGaussian {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι)))
        (gaussianBatchJointCov covTheta covX k)).map
        (fun x ↦ (gaussianBatchMeanMap k).toEuclideanLin x) =
      multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (gaussianTestMeanJointCov covTheta covX k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcov : gaussianBatchMeanMap k * gaussianBatchJointCov covTheta covX k *
      (gaussianBatchMeanMap k)ᵀ = gaussianTestMeanJointCov covTheta covX k := by
    have hm : gaussianBatchMeanMap (ι := ι) k =
        Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 ((k : ℝ)⁻¹ • batchCopyMat ι k) := by
      ext (a | a) (b | ⟨i, b⟩) <;>
        simp [gaussianBatchMeanMap_def, batchCopyMat, Matrix.one_apply]
    have hmt : (gaussianBatchMeanMap (ι := ι) k)ᵀ =
        Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 ((k : ℝ)⁻¹ • (batchCopyMat ι k)ᵀ) := by
      rw [hm, Matrix.fromBlocks_transpose]; simp
    have hθsym : covThetaᵀ = covTheta := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hθ.isHermitian.eq
    have hj : gaussianBatchJointCov covTheta covX k =
        Matrix.fromBlocks (gaussianTestCov covTheta covX) (covTheta * batchCopyMat ι k)
          ((batchCopyMat ι k)ᵀ * covTheta)
          ((batchCopyMat ι k)ᵀ * covTheta * batchCopyMat ι k +
            (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) := by
      rw [gaussianBatchJointCov_def, ← gaussianBatchSampleCov_eq_decomp]
      congr 1
      · exact (batchCopyMat_mul_const_left covTheta k).symm
      · rw [transpose_batchCopyMat_mul_const_right]
        ext ⟨i, a⟩ b; exact congrFun (congrFun hθsym a) b
    rw [hmt, hm, hj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      gaussianTestMeanJointCov_def]
    have hJJ := batchCopyMat_mul_transpose (ι := ι) k
    have hJ1 := batchCopyMat_mul_kronecker_one_mul_transpose covX k
    have h12 : (covTheta * batchCopyMat ι k) * ((k : ℝ)⁻¹ • (batchCopyMat ι k)ᵀ) = covTheta := by
      rw [Matrix.mul_smul, Matrix.mul_assoc, hJJ, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        inv_mul_cancel₀ hk0, one_smul]
    have h21 : ((k : ℝ)⁻¹ • batchCopyMat ι k) * ((batchCopyMat ι k)ᵀ * covTheta) = covTheta := by
      rw [Matrix.smul_mul, ← Matrix.mul_assoc, hJJ, Matrix.smul_mul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ hk0, one_smul]
    have h22 : ((k : ℝ)⁻¹ • batchCopyMat ι k) *
        ((batchCopyMat ι k)ᵀ * covTheta * batchCopyMat ι k +
          (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) * ((k : ℝ)⁻¹ • (batchCopyMat ι k)ᵀ) =
        gaussianSampleMeanCov covTheta covX k := by
      have ha : ((k : ℝ)⁻¹ • batchCopyMat ι k) *
          ((batchCopyMat ι k)ᵀ * covTheta * batchCopyMat ι k) *
          ((k : ℝ)⁻¹ • (batchCopyMat ι k)ᵀ) = covTheta := by
        calc ((k : ℝ)⁻¹ • batchCopyMat ι k) *
              ((batchCopyMat ι k)ᵀ * covTheta * batchCopyMat ι k) *
              ((k : ℝ)⁻¹ • (batchCopyMat ι k)ᵀ)
            = ((k : ℝ)⁻¹ * (k : ℝ)⁻¹) •
                (((batchCopyMat ι k * (batchCopyMat ι k)ᵀ) * covTheta) *
                  (batchCopyMat ι k * (batchCopyMat ι k)ᵀ)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = covTheta := by
              rw [hJJ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
                smul_smul]
              have h1 : (k : ℝ)⁻¹ * (k : ℝ)⁻¹ * (k : ℝ) * (k : ℝ) = 1 := by field_simp [hk0]
              rw [h1, one_smul]
      have hb : ((k : ℝ)⁻¹ • batchCopyMat ι k) * ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) *
          ((k : ℝ)⁻¹ • (batchCopyMat ι k)ᵀ) = (k : ℝ)⁻¹ • covX := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hJ1, smul_smul, smul_smul]
        have h1 : (k : ℝ)⁻¹ * (k : ℝ)⁻¹ * (k : ℝ) = (k : ℝ)⁻¹ := by field_simp [hk0]
        rw [h1]
      rw [Matrix.mul_add, Matrix.add_mul, ha, hb, gaussianSampleMeanCov_def]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero,
      zero_add, h12, h21, h22]
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι))) (posDef_gaussianBatchJointCov hθ hx k).posSemidef
    (gaussianBatchMeanMap k) 0
  simpa only [map_zero, add_zero, hcov] using hmap

private lemma batchCrossCov_transpose {covTheta : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (k : ℕ) :
    (batchCrossCov covTheta k)ᵀ = (batchCopyMat ι k)ᵀ * covTheta := by
  have hθsym : ∀ a b, covTheta a b = covTheta b a := fun a b ↦ by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hθ.isHermitian.eq b) a
  rw [transpose_batchCopyMat_mul_const_right]
  ext ⟨i, a⟩ b; simp [batchCrossCov, hθsym]

private lemma batchCrossCov_eq (covTheta : Matrix ι ι ℝ) (k : ℕ) :
    batchCrossCov covTheta k = covTheta * batchCopyMat ι k := by
  rw [batchCopyMat_mul_const_left]; rfl

private lemma batchCopyMat_mul_kronecker_one (R covX : Matrix ι ι ℝ) (k : ℕ) :
    (R * batchCopyMat ι k) * ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) =
      (R * covX) * batchCopyMat ι k := by
  ext a ⟨j, c⟩
  have h1 : ∀ (i : Fin k) (b : ι), (R * batchCopyMat ι k) a (i, b) = R a b := fun i b ↦ by
    simp [Matrix.mul_apply, batchCopyMat]
  have h2 : (R * covX * batchCopyMat ι k) a (j, c) = (R * covX) a c := by
    simp [Matrix.mul_apply, batchCopyMat]
  rw [Matrix.mul_apply, Fintype.sum_prod_type, h2, Matrix.mul_apply,
    Finset.sum_comm (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [h1, Matrix.one_apply]

private lemma batchCrossCov_mul_sampleCov_inv {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    batchCrossCov covTheta k * (gaussianBatchSampleCov covTheta covX k)⁻¹ =
      (k : ℝ)⁻¹ • ((covTheta * (gaussianSampleMeanCov covTheta covX k)⁻¹) * batchCopyMat ι k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have huS : IsUnit (gaussianBatchSampleCov covTheta covX k).det :=
    isUnit_iff_ne_zero.mpr (posDef_gaussianBatchSampleCov hθ hx k).det_pos.ne'
  have huM : IsUnit (gaussianSampleMeanCov covTheta covX k).det :=
    isUnit_iff_ne_zero.mpr (posDef_gaussianSampleMeanCov hθ hx hk).det_pos.ne'
  set M := gaussianSampleMeanCov covTheta covX k
  set W := (k : ℝ)⁻¹ • ((covTheta * M⁻¹) * batchCopyMat ι k)
  have hmul : W * gaussianBatchSampleCov covTheta covX k = batchCrossCov covTheta k := by
    rw [gaussianBatchSampleCov_eq_decomp, Matrix.mul_add]
    have h1 : W * ((batchCopyMat ι k)ᵀ * covTheta * batchCopyMat ι k) =
        (covTheta * M⁻¹ * covTheta) * batchCopyMat ι k := by
      dsimp only [W]
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (batchCopyMat ι k),
        ← Matrix.mul_assoc (batchCopyMat ι k), batchCopyMat_mul_transpose]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hk0,
        one_smul, Matrix.mul_assoc]
    have h2 : W * ((1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX) =
        (covTheta * M⁻¹ * ((k : ℝ)⁻¹ • covX)) * batchCopyMat ι k := by
      dsimp only [W]
      rw [Matrix.smul_mul, batchCopyMat_mul_kronecker_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, ← gaussianSampleMeanCov_def,
      Matrix.mul_assoc covTheta M⁻¹ M, Matrix.nonsing_inv_mul _ huM, Matrix.mul_one,
      ← batchCrossCov_eq]
  calc batchCrossCov covTheta k * (gaussianBatchSampleCov covTheta covX k)⁻¹
      = (W * gaussianBatchSampleCov covTheta covX k) *
          (gaussianBatchSampleCov covTheta covX k)⁻¹ := by rw [hmul]
    _ = W := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huS, Matrix.mul_one]

private lemma batchCrossCov_mul_sampleCov_inv_mul_transpose {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    batchCrossCov covTheta k * (gaussianBatchSampleCov covTheta covX k)⁻¹ *
        (batchCrossCov covTheta k)ᵀ =
      covTheta * (gaussianSampleMeanCov covTheta covX k)⁻¹ * covTheta := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [batchCrossCov_mul_sampleCov_inv hθ hx hk, batchCrossCov_transpose hθ k, Matrix.smul_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (batchCopyMat ι k), batchCopyMat_mul_transpose,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hk0, one_smul,
    Matrix.mul_assoc]

/-- Conditional test covariance given `X^k` equals that given `X̄_k`. -/
theorem gaussianBatchJointCov_gaussianCondCov_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianBatchJointCov covTheta covX k).gaussianCondCov =
      gaussianTestCondSampleMeanCov covTheta covX k := by
  have hS22 : ((gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr).PosDef := by
    have : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
        gaussianBatchSampleCov covTheta covX k := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
    rw [this]; exact posDef_gaussianBatchSampleCov hθ hx k
  rw [Matrix.gaussianCondCov_of_posDef hS22, gaussianTestCondSampleMeanCov_def]
  have h11 : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inl Sum.inl =
      gaussianTestCov covTheta covX := by ext a b; rfl
  have h12 : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inl Sum.inr =
      batchCrossCov covTheta k := by ext a ⟨i, b⟩; rfl
  have h21 : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inl =
      (batchCrossCov covTheta k)ᵀ := by ext ⟨i, a⟩ b; rfl
  have h22 : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
      gaussianBatchSampleCov covTheta covX k := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  rw [h11, h12, h21, h22, batchCrossCov_mul_sampleCov_inv_mul_transpose hθ hx hk]

theorem gaussianTestMeanJointCov_gaussianCondCov_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianTestMeanJointCov covTheta covX k).gaussianCondCov =
      gaussianTestCondSampleMeanCov covTheta covX k := by
  have hS22 : ((gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr).PosDef := by
    have : (gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
        gaussianSampleMeanCov covTheta covX k := by ext a b; rfl
    rw [this]; exact posDef_gaussianSampleMeanCov hθ hx hk
  rw [Matrix.gaussianCondCov_of_posDef hS22, gaussianTestCondSampleMeanCov_def]; rfl

/-- Exact sufficiency of the conditional Gaussian kernel `p(x | x^k) = p(x | x̄_k)`. -/
theorem gaussianBatchJointCov_gaussianCondKernel_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k)
    (xs : EuclideanSpace ℝ (Fin k × ι)) :
    EuclideanSpace.gaussianCondKernel (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι)))
        (gaussianBatchJointCov covTheta covX k) xs =
      EuclideanSpace.gaussianCondKernel (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (gaussianTestMeanJointCov covTheta covX k)
        (WithLp.toLp 2 fun a ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, xs (i, a)) := by
  have hS22a : ((gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr).PosDef := by
    have : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
        gaussianBatchSampleCov covTheta covX k := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
    rw [this]; exact posDef_gaussianBatchSampleCov hθ hx k
  have hS22b : ((gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr).PosDef := by
    have : (gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
        gaussianSampleMeanCov covTheta covX k := by ext a b; rfl
    rw [this]; exact posDef_gaussianSampleMeanCov hθ hx hk
  simp only [EuclideanSpace.gaussianCondKernel_apply,
    gaussianBatchJointCov_gaussianCondCov_eq hθ hx hk,
    gaussianTestMeanJointCov_gaussianCondCov_eq hθ hx hk]
  congr 1
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS22a,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS22b]
  have h12a : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inl Sum.inr =
      batchCrossCov covTheta k := by ext a ⟨i, b⟩; rfl
  have h22a : (gaussianBatchJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
      gaussianBatchSampleCov covTheta covX k := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  have h12b : (gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inl Sum.inr = covTheta := by
    ext a b; rfl
  have h22b : (gaussianTestMeanJointCov covTheta covX k).submatrix Sum.inr Sum.inr =
      gaussianSampleMeanCov covTheta covX k := by ext a b; rfl
  rw [h12a, h22a, h12b, h22b, batchCrossCov_mul_sampleCov_inv hθ hx hk]
  ext a
  have h01a : (EuclideanSpace.sumEquivProd
      (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι)))).1 = 0 := rfl
  have h02a : (EuclideanSpace.sumEquivProd
      (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι)))).2 = 0 := rfl
  have h01b : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (ι ⊕ ι))).1 = 0 := rfl
  have h02b : (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (ι ⊕ ι))).2 = 0 := rfl
  rw [h01a, h02a, h01b, h02b, zero_add, zero_add, sub_zero, sub_zero]
  set M := covTheta * (gaussianSampleMeanCov covTheta covX k)⁻¹
  have hof1 : (((k : ℝ)⁻¹ • (M * batchCopyMat ι k)).toEuclideanLin xs).ofLp =
      ((k : ℝ)⁻¹ • (M * batchCopyMat ι k)) *ᵥ xs.ofLp := by
    simp [Matrix.toLin'_apply, Matrix.smul_mulVec]
  have hof2 : (M.toEuclideanLin
      (WithLp.toLp 2 fun a ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, xs (i, a))).ofLp =
      M *ᵥ (WithLp.toLp 2 fun a ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, xs (i, a)).ofLp := by
    simp [Matrix.toLin'_apply]
  change (((k : ℝ)⁻¹ • (M * batchCopyMat ι k)).toEuclideanLin xs).ofLp a =
    (M.toEuclideanLin (WithLp.toLp 2 fun a ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, xs (i, a))).ofLp a
  rw [hof1, hof2, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, batchCopyMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hs : ∑ x : Fin k, ∑ x_1 : ι, (if b = x_1 then (1 : ℝ) else 0) * xs.ofLp (x, x_1) =
      ∑ x : Fin k, xs.ofLp (x, b) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hs]; change (k : ℝ)⁻¹ * (M a b * ∑ x : Fin k, xs.ofLp (x, b)) =
    M a b * ((k : ℝ)⁻¹ * ∑ x : Fin k, xs.ofLp (x, b)); ring

/-- Conditional differential entropy `h(X | X^k) = h(X | X̄_k)`. -/
theorem multivariateDiffEntropy_gaussianBatch_condKernel_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k)
    (xs : EuclideanSpace ℝ (Fin k × ι)) (xbar : EuclideanSpace ℝ ι) :
    multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι))) (gaussianBatchJointCov covTheta covX k) xs) =
      multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ ι)) (gaussianTestMeanJointCov covTheta covX k) xbar) ∧
    multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ ι)) (gaussianTestMeanJointCov covTheta covX k) xbar) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
        (gaussianTestCondSampleMeanCov covTheta covX k).det) : ℝ) : EReal) := by
  have hpd := posDef_gaussianTestCondSampleMeanCov hθ hx hk
  have hb : multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
      (0 : EuclideanSpace ℝ (ι ⊕ ι)) (gaussianTestMeanJointCov covTheta covX k) xbar) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
        (gaussianTestCondSampleMeanCov covTheta covX k).det) : ℝ) : EReal) := by
    rw [EuclideanSpace.gaussianCondKernel_apply,
      gaussianTestMeanJointCov_gaussianCondCov_eq hθ hx hk,
      multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hpd]
  refine ⟨?_, hb⟩
  rw [EuclideanSpace.gaussianCondKernel_apply, gaussianBatchJointCov_gaussianCondCov_eq hθ hx hk,
    multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hpd, hb]

/-- Chain-rule differential entropy sufficiency `h(X, X^k) - h(X^k) = h(X, X̄_k) - h(X̄_k)`. -/
theorem gaussianBatch_condEntropy_chainRule {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι)))
        (gaussianBatchJointCov covTheta covX k)) -
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k × ι))
        (gaussianBatchSampleCov covTheta covX k)) =
    multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
        (gaussianTestMeanJointCov covTheta covX k)) -
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (gaussianSampleMeanCov covTheta covX k)) := by
  have hJ1 := posDef_gaussianBatchJointCov hθ hx k
  have hS1 := posDef_gaussianBatchSampleCov hθ hx k
  have hJ2 := posDef_gaussianTestMeanJointCov hθ hx hk
  have hS2 := posDef_gaussianSampleMeanCov hθ hx hk
  have hC := posDef_gaussianTestCondSampleMeanCov hθ hx hk
  let _ := hS1.isUnit.invertible; let _ := hS2.isUnit.invertible
  have hdet1 : (gaussianBatchJointCov covTheta covX k).det =
      (gaussianBatchSampleCov covTheta covX k).det *
        (gaussianTestCondSampleMeanCov covTheta covX k).det := by
    rw [gaussianBatchJointCov, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
      batchCrossCov_mul_sampleCov_inv_mul_transpose hθ hx hk, gaussianTestCondSampleMeanCov_def]
  have hdet2 : (gaussianTestMeanJointCov covTheta covX k).det =
      (gaussianSampleMeanCov covTheta covX k).det *
        (gaussianTestCondSampleMeanCov covTheta covX k).det := by
    rw [gaussianTestMeanJointCov_def, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
      gaussianTestCondSampleMeanCov_def]
  rw [multivariateDiffEntropy_multivariateGaussian _ hJ1,
    multivariateDiffEntropy_multivariateGaussian _ hS1,
    multivariateDiffEntropy_multivariateGaussian _ hJ2,
    multivariateDiffEntropy_multivariateGaussian _ hS2,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff, hdet1, hdet2,
    Real.log_mul hS1.det_pos.ne' hC.det_pos.ne',
    Real.log_mul hS2.det_pos.ne' hC.det_pos.ne']
  simp only [Fintype.card_sum, Nat.cast_add]; ring

end WithFintype

end BatchModel

/-! ### 2. Reduction from `kd × kd` Linear Compressors to `d × d` on `X̄_k` -/

section BatchCompressorReduction

section ReductionDefs

variable {ι κ : Type*}

/-- Block-sum matrix `B̄` with `B̄ r c = ∑ i, B r (i, c)`. -/
def gaussianBatchBlockSum {k : ℕ} (B : Matrix κ (Fin k × ι) ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun r c ↦ ∑ i : Fin k, B r (i, c)

theorem gaussianBatchBlockSum_def {k : ℕ} (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianBatchBlockSum B = Matrix.of fun r c ↦ ∑ i : Fin k, B r (i, c) := by
  dsimp [gaussianBatchBlockSum]

@[simp, grind =] theorem gaussianBatchBlockSum_apply {k : ℕ} (B : Matrix κ (Fin k × ι) ℝ)
    (r : κ) (c : ι) : gaussianBatchBlockSum B r c = ∑ i : Fin k, B r (i, c) := by
  dsimp [gaussianBatchBlockSum]

/-- Orthogonal projection residual covariance kernel `(I_k - k⁻¹ 1 1ᵀ) ⊗ Σ_x`. -/
def gaussianBatchOrthResidual (covX : Matrix ι ι ℝ) (k : ℕ) :
    Matrix (Fin k × ι) (Fin k × ι) ℝ :=
  Matrix.of fun (i, a) (j, b) ↦ ((if i = j then (1 : ℝ) else 0) - (k : ℝ)⁻¹) * covX a b

theorem gaussianBatchOrthResidual_def (covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchOrthResidual covX k = Matrix.of fun (i, a) (j, b) ↦
      ((if i = j then (1 : ℝ) else 0) - (k : ℝ)⁻¹) * covX a b := by
  dsimp [gaussianBatchOrthResidual]

@[simp, grind =] theorem gaussianBatchOrthResidual_apply (covX : Matrix ι ι ℝ) (k : ℕ)
    (i j : Fin k) (a b : ι) :
    gaussianBatchOrthResidual covX k (i, a) (j, b) =
      ((if i = j then (1 : ℝ) else 0) - (k : ℝ)⁻¹) * covX a b := by
  dsimp [gaussianBatchOrthResidual]

/-- Lifting a `d × d` compressor `A` on `X̄_k` to `B_i = k⁻¹ • A` on `X^k`. -/
def gaussianBatchLiftProj (k : ℕ) (A : Matrix κ ι ℝ) : Matrix κ (Fin k × ι) ℝ :=
  Matrix.of fun r (_, c) ↦ (k : ℝ)⁻¹ * A r c

theorem gaussianBatchLiftProj_def (k : ℕ) (A : Matrix κ ι ℝ) :
    gaussianBatchLiftProj k A = Matrix.of fun r (_, c) ↦ (k : ℝ)⁻¹ * A r c := by
  dsimp [gaussianBatchLiftProj]

@[simp, grind =] theorem gaussianBatchLiftProj_apply (k : ℕ) (A : Matrix κ ι ℝ)
    (r : κ) (i : Fin k) (c : ι) :
    gaussianBatchLiftProj k A r (i, c) = (k : ℝ)⁻¹ * A r c := by dsimp [gaussianBatchLiftProj]

variable [Fintype ι]

/-- Residual sample-fluctuation covariance `E = B * ((I_k - k⁻¹ 1 1ᵀ) ⊗ Σ_x) * Bᵀ`. -/
def gaussianBatchResidualCov {k : ℕ} (B : Matrix κ (Fin k × ι) ℝ) (covX : Matrix ι ι ℝ) :
    Matrix κ κ ℝ :=
  B * gaussianBatchOrthResidual covX k * Bᵀ

theorem gaussianBatchResidualCov_def {k : ℕ} (B : Matrix κ (Fin k × ι) ℝ)
    (covX : Matrix ι ι ℝ) :
    gaussianBatchResidualCov B covX = B * gaussianBatchOrthResidual covX k * Bᵀ := by
  dsimp [gaussianBatchResidualCov]

/-- Whitened `d × d` compressor `B̃ = (E + 1)^{-1/2} B̄`. -/
def gaussianBatchWhitenedBlockSum [Fintype κ] [DecidableEq κ] {k : ℕ}
    (B : Matrix κ (Fin k × ι) ℝ) (covX : Matrix ι ι ℝ) : Matrix κ ι ℝ :=
  (CFC.sqrt (gaussianBatchResidualCov B covX + 1))⁻¹ * gaussianBatchBlockSum B

theorem gaussianBatchWhitenedBlockSum_def [Fintype κ] [DecidableEq κ] {k : ℕ}
    (B : Matrix κ (Fin k × ι) ℝ) (covX : Matrix ι ι ℝ) :
    gaussianBatchWhitenedBlockSum B covX =
      (CFC.sqrt (gaussianBatchResidualCov B covX + 1))⁻¹ * gaussianBatchBlockSum B := by
  dsimp [gaussianBatchWhitenedBlockSum]

end ReductionDefs

variable {ι : Type*}

theorem posSemidef_gaussianBatchOrthResidual [Finite ι] {covX : Matrix ι ι ℝ} (hx : covX.PosSemidef)
    {k : ℕ} (hk : 0 < k) : (gaussianBatchOrthResidual covX k).PosSemidef := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let P : Matrix (Fin k) (Fin k) ℝ := (1 : Matrix (Fin k) (Fin k) ℝ) -
    (k : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)
  have hP_herm : P.IsHermitian := by
    ext i j; simp [P, Matrix.one_apply, eq_comm]
  have hPP : Pᴴ * P = P := by
    rw [hP_herm.eq]; ext i j
    simp only [P, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, mul_one, sub_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hk0]; ring
  have hP_psd : P.PosSemidef := by
    rw [← hPP]; exact Matrix.posSemidef_conjTranspose_mul_self P
  have heq : gaussianBatchOrthResidual covX k = P ⊗ₖ covX := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [P, gaussianBatchOrthResidual_apply, Matrix.one_apply]
  rw [heq]; exact hP_psd.kronecker hx

theorem posSemidef_gaussianBatchResidualCov [Fintype ι] {κ : Type*} [Finite κ] {k : ℕ}
    (B : Matrix κ (Fin k × ι) ℝ) {covX : Matrix ι ι ℝ} (hx : covX.PosSemidef) (hk : 0 < k) :
    (gaussianBatchResidualCov B covX).PosSemidef := by
  rw [gaussianBatchResidualCov_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_gaussianBatchOrthResidual hx hk).mul_mul_conjTranspose_same B

private lemma gaussianBatchBlockSum_eq_mul [Fintype ι] [DecidableEq ι] {κ : Type*} {k : ℕ}
    (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianBatchBlockSum B = B * (batchCopyMat ι k)ᵀ := by
  ext r c
  simp only [gaussianBatchBlockSum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    batchCopyMat, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp

private lemma one_kronecker_eq_batchMean_add_orth [Fintype ι] [DecidableEq ι]
    (covX : Matrix ι ι ℝ) (k : ℕ) :
    (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX =
      (k : ℝ)⁻¹ • ((batchCopyMat ι k)ᵀ * covX * batchCopyMat ι k) +
        gaussianBatchOrthResidual covX k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_assoc, Matrix.mul_apply,
    batchCopyMat, Matrix.of_apply, gaussianBatchOrthResidual_apply]
  simp; split_ifs <;> ring

theorem gaussianBatchSampleCov_conj_eq [Fintype ι] {κ : Type*} {k : ℕ}
    (covTheta covX : Matrix ι ι ℝ) (B : Matrix κ (Fin k × ι) ℝ) :
    B * gaussianBatchSampleCov covTheta covX k * Bᵀ =
      gaussianBatchBlockSum B * gaussianSampleMeanCov covTheta covX k *
        (gaussianBatchBlockSum B)ᵀ + gaussianBatchResidualCov B covX := by
  classical
  rw [gaussianBatchSampleCov_eq_decomp, one_kronecker_eq_batchMean_add_orth,
    gaussianBatchBlockSum_eq_mul, gaussianSampleMeanCov_def, gaussianBatchResidualCov_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  abel

theorem gaussianBatchSampleCondTestCov_conj_eq [Fintype ι] [DecidableEq ι] {κ : Type*} {k : ℕ}
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (B : Matrix κ (Fin k × ι) ℝ) :
    B * gaussianBatchSampleCondTestCov covTheta covX k * Bᵀ =
      gaussianBatchBlockSum B * gaussianSampleMeanCondTestCov covTheta covX k *
        (gaussianBatchBlockSum B)ᵀ + gaussianBatchResidualCov B covX := by
  have hdecomp : gaussianBatchSampleCondTestCov covTheta covX k =
      (batchCopyMat ι k)ᵀ *
        (covTheta - covTheta * (gaussianTestCov covTheta covX)⁻¹ * covTheta) *
        batchCopyMat ι k + (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ covX := by
    rw [gaussianBatchSampleCondTestCov, batchCrossCov_transpose hθ k, batchCrossCov_eq covTheta k,
      gaussianBatchSampleCov_eq_decomp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hdecomp, one_kronecker_eq_batchMean_add_orth, gaussianBatchBlockSum_eq_mul,
    gaussianSampleMeanCondTestCov_def, gaussianSampleMeanCov_def, gaussianBatchResidualCov_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  abel

private lemma gaussianLinearRate_batch_add_residual [Fintype ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {k : ℕ} (hk : 0 < k) {covU : Matrix ι ι ℝ} (hU : covU.PosSemidef)
    {covX : Matrix ι ι ℝ} (hx : covX.PosSemidef) (B : Matrix κ (Fin k × ι) ℝ)
    {covB : Matrix (Fin k × ι) (Fin k × ι) ℝ}
    (hconj : B * covB * Bᵀ =
      gaussianBatchBlockSum B * covU * (gaussianBatchBlockSum B)ᵀ +
        gaussianBatchResidualCov B covX) :
    gaussianLinearRate covB B =
      gaussianLinearRate covU (gaussianBatchWhitenedBlockSum B covX) +
        2⁻¹ * Real.log (gaussianBatchResidualCov B covX + 1).det := by
  have hE : (gaussianBatchResidualCov B covX).PosSemidef :=
    posSemidef_gaussianBatchResidualCov B hx hk
  have hE1 : (gaussianBatchResidualCov B covX + 1).PosDef := by
    rw [add_comm]; exact Matrix.PosDef.one.add_posSemidef hE
  rw [gaussianLinearRate_def, hconj, add_assoc,
    gaussianBatchWhitenedBlockSum_def (k := k) B covX,
    ← gaussianLinearChannelRate_eq_gaussianLinearRate hU hE1 (gaussianBatchBlockSum B),
    gaussianLinearChannelRate_def]
  ring

theorem gaussianLinearRelInfo_batch_eq_whitened [Fintype ι] [DecidableEq ι] {κ : Type*}
    [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianLinearRelInfo (gaussianBatchSampleCov covTheta covX k)
        (gaussianBatchSampleCondTestCov covTheta covX k) B =
      gaussianLinearRelInfo (gaussianSampleMeanCov covTheta covX k)
        (gaussianSampleMeanCondTestCov covTheta covX k)
        (gaussianBatchWhitenedBlockSum B covX) := by
  have h1 := gaussianLinearRate_batch_add_residual hk
    (posDef_gaussianSampleMeanCov hθ hx hk).posSemidef hx.posSemidef B
    (gaussianBatchSampleCov_conj_eq covTheta covX B)
  have h2 := gaussianLinearRate_batch_add_residual hk
    (posDef_gaussianSampleMeanCondTestCov hθ hx hk).posSemidef hx.posSemidef B
    (gaussianBatchSampleCondTestCov_conj_eq hθ B)
  rw [gaussianLinearRelInfo_def, gaussianLinearRelInfo_def, h1, h2]; ring

theorem gaussianLinearRate_batch_eq_whitened_add [Fintype ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {k : ℕ} (hk : 0 < k) (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianLinearRate (gaussianBatchSampleCov covTheta covX k) B =
      gaussianLinearRate (gaussianSampleMeanCov covTheta covX k)
        (gaussianBatchWhitenedBlockSum B covX) +
        2⁻¹ * Real.log (gaussianBatchResidualCov B covX + 1).det :=
  gaussianLinearRate_batch_add_residual hk (posDef_gaussianSampleMeanCov hθ hx hk).posSemidef
    hx.posSemidef B (gaussianBatchSampleCov_conj_eq covTheta covX B)

theorem gaussianLinearRate_whitened_le_batch [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianLinearRate (gaussianSampleMeanCov covTheta covX k)
        (gaussianBatchWhitenedBlockSum B covX) ≤
      gaussianLinearRate (gaussianBatchSampleCov covTheta covX k) B := by
  rw [gaussianLinearRate_batch_eq_whitened_add hθ hx hk B]
  have hE : (gaussianBatchResidualCov B covX).PosSemidef :=
    posSemidef_gaussianBatchResidualCov B hx.posSemidef hk
  have h1le : 1 ≤ (gaussianBatchResidualCov B covX + 1).det := by
    rw [add_comm]; exact hE.one_le_det_one_add
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (Real.log_nonneg h1le)]

theorem gaussianIBObjective_optProj_le_batch [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {k : ℕ} (hk : 0 < k) {β : ℝ} (hβ : 0 < β) (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianIBObjective (gaussianSampleMeanCov covTheta covX k)
        (gaussianSampleMeanCondTestCov covTheta covX k) β
        (gaussianIBOptProj (posDef_gaussianSampleMeanCov hθ hx hk)
          (posDef_gaussianSampleMeanCondTestCov hθ hx hk) β) ≤
      gaussianIBObjective (gaussianBatchSampleCov covTheta covX k)
        (gaussianBatchSampleCondTestCov covTheta covX k) β B := by
  have hopt := gaussianIBObjective_optProj_le (posDef_gaussianSampleMeanCov hθ hx hk)
    (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
    (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k).posSemidef hβ
    (gaussianBatchWhitenedBlockSum B covX)
  have hle := gaussianLinearRate_whitened_le_batch hθ hx hk B
  have hrel := gaussianLinearRelInfo_batch_eq_whitened hθ hx hk B
  rw [gaussianIBObjective_def, gaussianIBObjective_def, hrel]
  rw [gaussianIBObjective_def, gaussianIBObjective_def] at hopt
  linarith

theorem gaussianBatchLiftProj_blockSum {κ : Type*} {k : ℕ} (hk : 0 < k) (A : Matrix κ ι ℝ) :
    gaussianBatchBlockSum (gaussianBatchLiftProj k A) = A := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext r c; simp [← mul_assoc, mul_inv_cancel₀ hk0]

theorem gaussianBatchResidualCov_liftProj [Fintype ι] {κ : Type*} {k : ℕ} (hk : 0 < k)
    (covX : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) :
    gaussianBatchResidualCov (gaussianBatchLiftProj k A) covX = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ext r s
  simp only [gaussianBatchResidualCov_def, Matrix.mul_apply, Fintype.sum_prod_type,
    gaussianBatchLiftProj_apply, gaussianBatchOrthResidual_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_left ?_ _
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hs : ∑ i : Fin k, ((k : ℝ)⁻¹ * A r a *
      (((if i = j then (1 : ℝ) else 0) - (k : ℝ)⁻¹) * covX a b)) =
      ((k : ℝ)⁻¹ * A r a * covX a b) *
        ∑ i : Fin k, ((if i = j then (1 : ℝ) else 0) - (k : ℝ)⁻¹) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_inv_cancel₀ hk0]
  simp

theorem gaussianIBObjective_batch_liftProj [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) {k : ℕ} (hk : 0 < k)
    (β : ℝ) (A : Matrix κ ι ℝ) :
    gaussianIBObjective (gaussianBatchSampleCov covTheta covX k)
        (gaussianBatchSampleCondTestCov covTheta covX k) β (gaussianBatchLiftProj k A) =
      gaussianIBObjective (gaussianSampleMeanCov covTheta covX k)
        (gaussianSampleMeanCondTestCov covTheta covX k) β A := by
  rw [gaussianIBObjective_def, gaussianIBObjective_def, gaussianLinearRelInfo_def,
    gaussianLinearRelInfo_def, gaussianLinearRate_def, gaussianLinearRate_def,
    gaussianLinearRate_def, gaussianLinearRate_def, gaussianBatchSampleCov_conj_eq,
    gaussianBatchSampleCondTestCov_conj_eq hθ, gaussianBatchLiftProj_blockSum hk,
    gaussianBatchResidualCov_liftProj hk, add_zero, add_zero]

theorem gaussianIBObjective_batch_liftProj_le [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {k : ℕ} (hk : 0 < k) {β : ℝ} (hβ : 0 < β) (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianIBObjective (gaussianBatchSampleCov covTheta covX k)
        (gaussianBatchSampleCondTestCov covTheta covX k) β
        (gaussianBatchLiftProj k (gaussianIBOptProj (posDef_gaussianSampleMeanCov hθ hx hk)
          (posDef_gaussianSampleMeanCondTestCov hθ hx hk) β)) ≤
      gaussianIBObjective (gaussianBatchSampleCov covTheta covX k)
        (gaussianBatchSampleCondTestCov covTheta covX k) β B := by
  rw [gaussianIBObjective_batch_liftProj hθ hk]
  exact gaussianIBObjective_optProj_le_batch hθ hx hk hβ B

end BatchCompressorReduction

end Papers.arxiv_1810_11499
