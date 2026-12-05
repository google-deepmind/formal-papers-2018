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

public import Papers.arxiv_1810_11499.BatchGaussian

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.OstrowskiCongruence
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gaussian Batch Data: Closed-Form Trade-Off, Iterative IB Updates, and Scaling Laws

Formalization of the closed-form Gaussian Information Bottleneck parametric rate-distortion
solution `R(β)` and `D(β)`, conditional differential-entropy representations, boundary limits,
corrected iterative IB updates, concrete counterexamples and repairs for the un-inverted batch
eigenvalue equation and iterative updates, `O(1/k)` sample-complexity gap bounds, and `Ω(log k)`
achievability and converse scaling laws (`results_batch.tex:18-29, 53-74`, Figures
`GIB_DifferentNumebrofSamples.pdf` and `Rate_Samples.pdf`) of Farajiparvar, Beirami, and
Nokleby, *Information Bottleneck Methods for Distributed Learning* (`arXiv:1810.11499v1`), proved
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped BigOperators Matrix MatrixOrder

/-! ### Private Matrix and Determinant Helpers -/

section PrivateHelpers

private lemma det_eq_prod_eigenvaluesInc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.det = ∏ i : Fin (Fintype.card ι), hM.eigenvaluesInc i := by
  rw [hM.det_eq_prod_eigenvalues]
  let e : Fin (Fintype.card ι) ≃ ι := (Equiv.ofBijective Fin.rev Fin.rev_bijective).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  exact (Fintype.prod_equiv e _ _ fun i ↦ by
    change hM.eigenvaluesInc i =
      hM.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) i.rev)
    rw [hM.eigenvalues_apply_equivOfCardEq, hM.eigenvaluesInc_def]).symm

private lemma cfcSqrt_facts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (CFC.sqrt S).det ≠ 0 ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧ ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ ∧
      CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 ∧ (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 ∧
      (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
    have h := hS.det_pos; rw [← hsq, Matrix.det_mul, h0, mul_zero] at h; exact lt_irrefl 0 h
  have hu := isUnit_iff_ne_zero.mpr hdet
  have hsym := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hisym := (Matrix.isHermitian_inv_cfcSqrt S).eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hsym hisym
  refine ⟨hdet, hsym, hisym, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu, ?_⟩
  conv_lhs => enter [1, 2]; rw [← hsq]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.mul_nonsing_inv _ hu]

private lemma inv_smul_posDef_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix ι ι ℝ} (hA : A.PosDef) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ := invertibleOfNonzero hc
  simpa using Matrix.inv_smul A c (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

private lemma posDef_mul_transpose_add_posDef {ι κ : Type*} [Fintype ι] [Finite κ]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) {Z : Matrix κ κ ℝ} (hZ : Z.PosDef)
    (A : Matrix κ ι ℝ) : (A * C * Aᵀ + Z).PosDef := by
  rw [add_comm]; exact hZ.add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same A)

private lemma posSemidef_sym_conj_gram {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Matrix ι ι ℝ} (hS : Sᵀ = S) (A : Matrix κ ι ℝ) : (S * (Aᵀ * A) * S).PosSemidef := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self A).mul_mul_conjTranspose_same S
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial S, hS] at h

private lemma posDef_conj_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.det ≠ 0) (hBsym : Bᵀ = B) : (B * A * B).PosDef := by
  have hinj : Function.Injective fun v : ι → ℝ ↦ v ᵥ* B := fun x y hxy ↦ by
    have h := congrArg (fun w ↦ w ᵥ* B⁻¹) hxy
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.vecMul_one,
      Matrix.vecMul_one] at h
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hBsym] using
    hA.mul_mul_conjTranspose_same hinj

private lemma det_smul_one_add_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix ι ι ℝ) + P).det = ∏ i : ι, (a + hP.isHermitian.eigenvalues i) := by
  rw [show a • (1 : Matrix ι ι ℝ) + P = a • (1 - (-a⁻¹) • P) by
      rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ ha.ne', neg_smul, sub_neg_eq_add,
        one_smul],
    Matrix.det_smul, hP.isHermitian.det_one_sub_smul (-a⁻¹), ← Finset.card_univ,
    ← Finset.prod_const (b := a), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq]; field_simp [ha.ne']; ring

private lemma posDef_det_lt_det_add_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) : A.det < (A + B).det := by
  set C := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹; have hC : C.PosDef := hA.posDef_inv_cfcSqrt_conj hB
  have hdet_eq : (1 + C).det = (A + B).det * A.det⁻¹ := by
    rw [show (1 + C : Matrix ι ι ℝ) = (CFC.sqrt A)⁻¹ * (A + B) * (CFC.sqrt A)⁻¹ by
        rw [Matrix.mul_add, Matrix.add_mul, (cfcSqrt_facts hA).2.2.2.2.2],
      hA.det_inv_cfcSqrt_conj, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have hprod : (1 + C).det = ∏ i : ι, (1 + hC.isHermitian.eigenvalues i) := by
    simpa using det_smul_one_add_posSemidef hC.posSemidef one_pos
  have hpos : ∀ i, 0 < 1 + hC.isHermitian.eigenvalues i := fun i ↦ by
    linarith [hC.eigenvalues_pos i]
  have h1_lt : 1 < (1 + C).det := by
    rw [hprod, ← Real.log_pos_iff (Finset.prod_nonneg fun i _ ↦ (hpos i).le),
      Real.log_prod fun i _ ↦ (hpos i).ne']
    exact Finset.sum_pos (fun i _ ↦ Real.log_pos (lt_add_of_pos_right 1 (hC.eigenvalues_pos i)))
      Finset.univ_nonempty
  rwa [hdet_eq, lt_mul_inv_iff₀ hA.det_pos, one_mul] at h1_lt

private lemma isHermitian_le_smul_one_of_maxEigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ} (hμ : hM.maxEigenvalue ≤ μ) :
    M ≤ μ • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.IsHermitian.smul_one_real μ).sub hM) fun v ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact (hM.dotProduct_le_maxEigenvalue_mul v).trans
    (mul_le_mul_of_nonneg_right hμ (dotProduct_self_star_nonneg v))

private lemma fin1_eq_smul_one {M : Matrix (Fin 1) (Fin 1) ℝ} {c : ℝ} (h : M 0 0 = c) :
    M = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by ext i j; fin_cases i; fin_cases j; simpa using h

private lemma fin1_inv_eq {M : Matrix (Fin 1) (Fin 1) ℝ} {c : ℝ} (hc : c ≠ 0) (h : M 0 0 = c) :
    M⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [fin1_eq_smul_one h, inv_smul_posDef_eq hc Matrix.PosDef.one, inv_one]

private lemma det_gaussianIBSymMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q QY : Matrix ι ι ℝ} (hQ : Q.PosDef) : (gaussianIBSymMatrix Q QY).det = QY.det / Q.det := by
  rw [gaussianIBSymMatrix_def, hQ.det_inv_cfcSqrt_conj, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, div_eq_mul_inv]

private lemma half_log_const_pow_mul {d : ℕ} {a : ℝ} (ha : 0 < a) :
    2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ d * a) =
      2⁻¹ * (d : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log a := by
  rw [Real.log_mul (pow_ne_zero _ (by positivity)) ha.ne', Real.log_pow]; ring

private lemma half_log_mul_sub_half_log_mul {c a b : ℝ} (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    2⁻¹ * Real.log (c * a) - 2⁻¹ * Real.log (c * b) = 2⁻¹ * Real.log (a / b) := by
  rw [Real.log_mul hc ha.ne', Real.log_mul hc hb.ne', Real.log_div ha.ne' hb.ne']; ring

private lemma ibEigenvalues_sub_eq_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q Δ : Matrix ι ι ℝ} (hQ : Q.PosDef) (hQD : (Q - Δ).PosDef) (hΔ : Δ.PosSemidef)
    (i : Fin (Fintype.card ι)) :
    gaussianIBEigenvalues hQ hQD i =
      1 - (Matrix.posSemidef_inv_cfcSqrt_conj Q hΔ).isHermitian.eigenvaluesInc i.rev := by
  have hM := posDef_gaussianIBSymMatrix hQ hQD
  have hR := (Matrix.posSemidef_inv_cfcSqrt_conj Q hΔ).isHermitian
  have hAff := hR.smul_one_sub_smul_real 1 1
  have hsub : gaussianIBSymMatrix Q (Q - Δ) =
      (1 : ℝ) • (1 : Matrix ι ι ℝ) - (1 : ℝ) • ((CFC.sqrt Q)⁻¹ * Δ * (CFC.sqrt Q)⁻¹) := by
    rw [one_smul, one_smul, gaussianIBSymMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
      (cfcSqrt_facts hQ).2.2.2.2.2]
  rw [gaussianIBEigenvalues_def, congrFun (hM.isHermitian.eigenvaluesInc_congr hsub hAff) i,
    hR.eigenvaluesInc_smul_one_sub_real_of_nonneg 1 zero_le_one hAff i, one_mul]

end PrivateHelpers

/-! ### 1. Closed-Form Parametric Solution `R(β)`, `D(β)`, and Limits -/

section ClosedFormTradeoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section BatchParamDefs

variable {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
  {k : ℕ} (hk : 0 < k)

/-- Ascending eigenvalues of `M_k = (Σ_{X̄_k})^{-1/2} Σ_{X̄_k | X} (Σ_{X̄_k})^{-1/2}`. -/
def gaussianBatchEigenvalues : Fin (Fintype.card ι) → ℝ :=
  gaussianIBEigenvalues (posDef_gaussianSampleMeanCov hθ hx hk)
    (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
theorem gaussianBatchEigenvalues_def : gaussianBatchEigenvalues hθ hx hk =
    gaussianIBEigenvalues (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk) := by dsimp [gaussianBatchEigenvalues]
@[simp, grind =] theorem gaussianBatchEigenvalues_apply (i : Fin (Fintype.card ι)) :
    gaussianBatchEigenvalues hθ hx hk i =
      gaussianIBEigenvalues (posDef_gaussianSampleMeanCov hθ hx hk)
        (posDef_gaussianSampleMeanCondTestCov hθ hx hk) i := by dsimp [gaussianBatchEigenvalues]
theorem monotone_gaussianBatchEigenvalues : Monotone (gaussianBatchEigenvalues hθ hx hk) :=
  gaussianBatchEigenvalues_def hθ hx hk ▸ monotone_gaussianIBEigenvalues _ _
theorem gaussianBatchEigenvalues_pos (i : Fin (Fintype.card ι)) :
    0 < gaussianBatchEigenvalues hθ hx hk i :=
  (gaussianBatchEigenvalues_apply hθ hx hk i).symm ▸ gaussianIBEigenvalues_pos _ _ i
theorem gaussianBatchEigenvalues_lt_one (i : Fin (Fintype.card ι)) :
    gaussianBatchEigenvalues hθ hx hk i < 1 :=
  (gaussianBatchEigenvalues_apply hθ hx hk i).symm ▸
    gaussianIBEigenvalues_lt_one _ _ (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k) i

/-- Critical trade-off thresholds `(1 - λ_i)⁻¹` for the batch Gaussian IB curve. -/
def gaussianBatchCritBeta (i : Fin (Fintype.card ι)) : ℝ :=
  gaussianIBCritBeta (gaussianBatchEigenvalues hθ hx hk i)
theorem gaussianBatchCritBeta_def (i : Fin (Fintype.card ι)) :
    gaussianBatchCritBeta hθ hx hk i =
      gaussianIBCritBeta (gaussianBatchEigenvalues hθ hx hk i) := by dsimp [gaussianBatchCritBeta]
theorem monotone_gaussianBatchCritBeta : Monotone (gaussianBatchCritBeta hθ hx hk) :=
  fun _ _ hij ↦ by
    simp only [gaussianBatchCritBeta_def, gaussianBatchEigenvalues_apply]
    exact monotone_gaussianIBCritBeta_eigenvalues _ _
      (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k) hij
theorem one_lt_gaussianBatchCritBeta (i : Fin (Fintype.card ι)) :
    1 < gaussianBatchCritBeta hθ hx hk i := by
  have hpos := gaussianBatchEigenvalues_pos hθ hx hk i
  have hlt := gaussianBatchEigenvalues_lt_one hθ hx hk i
  rw [gaussianBatchCritBeta_def, gaussianIBCritBeta_def, one_lt_inv₀ (sub_pos.mpr hlt)]; linarith

/-- Number of active eigenmodes `n(β)` whose critical threshold is strictly below `β`. -/
def gaussianBatchActiveCount (β : ℝ) : ℕ :=
  Fintype.card {i : Fin (Fintype.card ι) // gaussianBatchCritBeta hθ hx hk i < β}
theorem gaussianBatchActiveCount_def (β : ℝ) : gaussianBatchActiveCount hθ hx hk β =
    Fintype.card {i : Fin (Fintype.card ι) // gaussianBatchCritBeta hθ hx hk i < β} := by
  dsimp [gaussianBatchActiveCount]

/-- Optimal `d × d` linear projection matrix `A*(β)` on the batch sample mean `X̄_k`. -/
def gaussianBatchOptProj (β : ℝ) : Matrix (Fin (Fintype.card ι)) ι ℝ :=
  gaussianIBOptProj (posDef_gaussianSampleMeanCov hθ hx hk)
    (posDef_gaussianSampleMeanCondTestCov hθ hx hk) β
theorem gaussianBatchOptProj_def (β : ℝ) : gaussianBatchOptProj hθ hx hk β =
    gaussianIBOptProj (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk) β := by dsimp [gaussianBatchOptProj]
@[simp, grind =] theorem gaussianBatchOptProj_apply (β : ℝ) (i : Fin (Fintype.card ι)) (j : ι) :
    gaussianBatchOptProj hθ hx hk β i j = gaussianIBOptProj (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk) β i j := by dsimp [gaussianBatchOptProj]

/-- Parametric compression rate `R(β) = I(X̄_k; T*)` along the batch Gaussian IB curve. -/
def gaussianBatchRate (β : ℝ) : ℝ :=
  gaussianLinearRate (gaussianSampleMeanCov covTheta covX k) (gaussianBatchOptProj hθ hx hk β)
theorem gaussianBatchRate_def (β : ℝ) : gaussianBatchRate hθ hx hk β =
    gaussianLinearRate (gaussianSampleMeanCov covTheta covX k)
      (gaussianBatchOptProj hθ hx hk β) := by dsimp [gaussianBatchRate]

end BatchParamDefs

/-- Differential entropy `h(X)` of the test vector `X ~ N(0, Σ_θ + Σ_x)`. -/
def gaussianBatchTestEntropy (covTheta covX : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * Real.log
    ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * (gaussianTestCov covTheta covX).det)
theorem gaussianBatchTestEntropy_def (covTheta covX : Matrix ι ι ℝ) :
    gaussianBatchTestEntropy covTheta covX = 2⁻¹ * Real.log
      ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * (gaussianTestCov covTheta covX).det) := by
  dsimp [gaussianBatchTestEntropy]
theorem gaussianBatchTestEntropy_eq_multivariateDiffEntropy {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    ((gaussianBatchTestEntropy covTheta covX : ℝ) : EReal) =
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (gaussianTestCov covTheta covX)) := by
  rw [gaussianBatchTestEntropy_def,
    multivariateDiffEntropy_multivariateGaussian_eq_half_log _ (posDef_gaussianTestCov hθ hx)]

/-- Parametric distortion `D(β) = h(X) - I(X; T*)` along the batch Gaussian IB curve. -/
def gaussianBatchDistortion {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) (β : ℝ) : ℝ :=
  gaussianBatchTestEntropy covTheta covX -
    gaussianLinearRelInfo (gaussianSampleMeanCov covTheta covX k)
      (gaussianSampleMeanCondTestCov covTheta covX k) (gaussianBatchOptProj hθ hx hk β)
theorem gaussianBatchDistortion_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) (β : ℝ) :
    gaussianBatchDistortion hθ hx hk β = gaussianBatchTestEntropy covTheta covX -
      gaussianLinearRelInfo (gaussianSampleMeanCov covTheta covX k)
        (gaussianSampleMeanCondTestCov covTheta covX k) (gaussianBatchOptProj hθ hx hk β) := by
  dsimp [gaussianBatchDistortion]

/-- Joint covariance of `(X, A X̄_k + Z)` for independent unit-variance Gaussian noise `Z`. -/
def gaussianTestFeatureJointCov {κ : Type*} [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ) (k : ℕ)
    (A : Matrix κ ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (gaussianTestCov covTheta covX) (covTheta * Aᵀ) (A * covTheta)
    (A * gaussianSampleMeanCov covTheta covX k * Aᵀ + 1)
omit [DecidableEq ι] in
theorem gaussianTestFeatureJointCov_def {κ : Type*} [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ)
    (k : ℕ) (A : Matrix κ ι ℝ) : gaussianTestFeatureJointCov covTheta covX k A =
      Matrix.fromBlocks (gaussianTestCov covTheta covX) (covTheta * Aᵀ) (A * covTheta)
        (A * gaussianSampleMeanCov covTheta covX k * Aᵀ + 1) := by
  dsimp [gaussianTestFeatureJointCov]
omit [DecidableEq ι] in
theorem posDef_gaussianTestFeatureJointCov {κ : Type*} [Finite κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) (k : ℕ)
    (A : Matrix κ ι ℝ) : (gaussianTestFeatureJointCov covTheta covX k A).PosDef := by
  classical
  let L : Matrix (ι ⊕ κ) ι ℝ := Matrix.fromRows 1 A
  have hdecomp : gaussianTestFeatureJointCov covTheta covX k A = L * covTheta * Lᵀ +
      Matrix.fromBlocks covX 0 0 (A * ((k : ℝ)⁻¹ • covX) * Aᵀ + 1) := by
    rw [gaussianTestFeatureJointCov_def, gaussianTestCov_def, gaussianSampleMeanCov_def,
      Matrix.mul_add, Matrix.add_mul, add_assoc (A * covTheta * Aᵀ)]
    ext (a | a) (b | b) <;> simp [L, Matrix.mul_apply, Matrix.one_apply]
  rw [hdecomp, add_comm]
  exact (Matrix.PosDef.fromBlocks_diagonal_iff.mpr ⟨hx, posDef_mul_transpose_add_posDef
    (hx.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg k))) Matrix.PosDef.one A⟩).add_posSemidef
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hθ.posSemidef.mul_mul_conjTranspose_same L)

/-- Conditional differential entropy `h(X | T) = h(X, T) - h(T)` equals `h(X) - I(X; T)` for any
linear compressor `A` applied to `X̄_k`. -/
theorem multivariateDiffEntropy_gaussianTestFeatureJointCov_condKernel_eq {κ : Type*} [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {k : ℕ} (hk : 0 < k) (A : Matrix κ ι ℝ) (t : EuclideanSpace ℝ κ) :
    multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ κ)) (gaussianTestFeatureJointCov covTheta covX k A) t) =
      ((gaussianBatchTestEntropy covTheta covX -
        gaussianLinearRelInfo (gaussianSampleMeanCov covTheta covX k)
          (gaussianSampleMeanCondTestCov covTheta covX k) A : ℝ) : EReal) ∧
    multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ κ))
        (gaussianTestFeatureJointCov covTheta covX k A)) -
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ κ)
        (A * gaussianSampleMeanCov covTheta covX k * Aᵀ + 1)) =
      ((gaussianBatchTestEntropy covTheta covX -
        gaussianLinearRelInfo (gaussianSampleMeanCov covTheta covX k)
          (gaussianSampleMeanCondTestCov covTheta covX k) A : ℝ) : EReal) := by
  have hJ := posDef_gaussianTestFeatureJointCov hθ hx k A
  have hT := posDef_mul_transpose_add_posDef (posDef_gaussianSampleMeanCov hθ hx hk).posSemidef
    Matrix.PosDef.one A
  have hTY := posDef_mul_transpose_add_posDef
    (posDef_gaussianSampleMeanCondTestCov hθ hx hk).posSemidef Matrix.PosDef.one A
  have hX := posDef_gaussianTestCov hθ hx; have hC := hJ.gaussianCondCov
  let _ := hX.isUnit.invertible; let _ := hT.isUnit.invertible
  have hdet1 : (gaussianTestFeatureJointCov covTheta covX k A).det =
      (gaussianTestCov covTheta covX).det *
        (A * gaussianSampleMeanCondTestCov covTheta covX k * Aᵀ + 1).det := by
    rw [gaussianTestFeatureJointCov_def, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    congr 2; rw [gaussianSampleMeanCondTestCov_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hS22 : (gaussianTestFeatureJointCov covTheta covX k A).submatrix Sum.inr Sum.inr =
      A * gaussianSampleMeanCov covTheta covX k * Aᵀ + 1 := by
    rw [gaussianTestFeatureJointCov_def]; ext a b; rfl
  have hdet2 : (gaussianTestFeatureJointCov covTheta covX k A).det =
      (gaussianTestFeatureJointCov covTheta covX k A).gaussianCondCov.det *
        (A * gaussianSampleMeanCov covTheta covX k * Aᵀ + 1).det := by
    rw [Matrix.gaussianCondCov_of_posDef (hS22 ▸ hT), gaussianTestFeatureJointCov_def,
      Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, mul_comm]; congr 1
  have hlog : Real.log (gaussianTestFeatureJointCov covTheta covX k A).gaussianCondCov.det =
      Real.log (gaussianTestCov covTheta covX).det -
        (Real.log (A * gaussianSampleMeanCov covTheta covX k * Aᵀ + 1).det -
          Real.log (A * gaussianSampleMeanCondTestCov covTheta covX k * Aᵀ + 1).det) := by
    have h1 := congrArg Real.log (hdet1.symm.trans hdet2)
    rw [Real.log_mul hC.det_pos.ne' hT.det_pos.ne',
      Real.log_mul hX.det_pos.ne' hTY.det_pos.ne'] at h1; linarith
  have hrhs : 2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
      (gaussianTestFeatureJointCov covTheta covX k A).gaussianCondCov.det) =
      gaussianBatchTestEntropy covTheta covX - gaussianLinearRelInfo
        (gaussianSampleMeanCov covTheta covX k)
        (gaussianSampleMeanCondTestCov covTheta covX k) A := by
    rw [half_log_const_pow_mul hC.det_pos, hlog, gaussianBatchTestEntropy_def,
      half_log_const_pow_mul hX.det_pos, gaussianLinearRelInfo_def, gaussianLinearRate_def,
      gaussianLinearRate_def]; ring
  refine ⟨by rw [EuclideanSpace.gaussianCondKernel_apply,
      multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hC, hrhs], ?_⟩
  rw [multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hJ,
    multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hT, ← EReal.coe_sub, ← hrhs]
  congr 1; rw [Fintype.card_sum, hdet2, half_log_const_pow_mul (mul_pos hC.det_pos hT.det_pos),
    half_log_const_pow_mul hC.det_pos, half_log_const_pow_mul hT.det_pos,
    Real.log_mul hC.det_pos.ne' hT.det_pos.ne', Nat.cast_add]; ring

theorem gaussianBatchDistortion_eq_multivariateDiffEntropy_condKernel
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (β : ℝ) (t : EuclideanSpace ℝ (Fin (Fintype.card ι))) :
    (gaussianBatchDistortion hθ hx hk β : EReal) =
      multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ Fin (Fintype.card ι)))
        (gaussianTestFeatureJointCov covTheta covX k (gaussianBatchOptProj hθ hx hk β)) t) := by
  rw [gaussianBatchDistortion_def,
    (multivariateDiffEntropy_gaussianTestFeatureJointCov_condKernel_eq hθ hx hk _ t).1]

theorem gaussianBatchRate_eq_sum {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) (β : ℝ) :
    gaussianBatchRate hθ hx hk β =
      2⁻¹ * ∑ i : Fin (Fintype.card ι) with gaussianBatchCritBeta hθ hx hk i < β,
        Real.log ((β - 1) * (1 - gaussianBatchEigenvalues hθ hx hk i) /
          gaussianBatchEigenvalues hθ hx hk i) := by
  rw [gaussianBatchRate_def, gaussianBatchOptProj_def,
    gaussianLinearRate_optProj (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
      (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k) β]
  simp only [gaussianBatchCritBeta_def, gaussianBatchEigenvalues_def]

theorem gaussianBatchDistortion_eq_sum {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) (β : ℝ) :
    gaussianBatchDistortion hθ hx hk β = gaussianBatchTestEntropy covTheta covX +
      2⁻¹ * ∑ i : Fin (Fintype.card ι) with gaussianBatchCritBeta hθ hx hk i < β,
        Real.log (gaussianBatchEigenvalues hθ hx hk i * β / (β - 1)) := by
  rw [gaussianBatchDistortion_def, gaussianBatchOptProj_def,
    gaussianLinearRelInfo_optProj (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
      (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k) β]
  simp only [gaussianBatchCritBeta_def, gaussianBatchEigenvalues_def]; ring

theorem gaussianBatchOptProj_rank_eq_activeCount {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) (β : ℝ) :
    (gaussianBatchOptProj hθ hx hk β).rank = gaussianBatchActiveCount hθ hx hk β := by
  rw [gaussianBatchOptProj_def, gaussianBatchActiveCount_def,
    rank_gaussianIBOptProj (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
      (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k) β]
  simp only [gaussianBatchCritBeta_def, gaussianBatchEigenvalues_def]

theorem gaussianBatchRate_eq_zero_of_le_first_critBeta [Nonempty ι]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) {β : ℝ} (hβ : β ≤ gaussianBatchCritBeta hθ hx hk ⟨0, Fintype.card_pos⟩) :
    gaussianBatchOptProj hθ hx hk β = 0 ∧ gaussianBatchRate hθ hx hk β = 0 ∧
      gaussianBatchDistortion hθ hx hk β = gaussianBatchTestEntropy covTheta covX := by
  have hproj : gaussianBatchOptProj hθ hx hk β = 0 := gaussianBatchOptProj_def hθ hx hk β ▸
    gaussianIBOptProj_eq_zero_of_le_first_critBeta (posDef_gaussianSampleMeanCov hθ hx hk)
      (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
      (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k) hβ
  refine ⟨hproj, by rw [gaussianBatchRate_def, hproj, gaussianLinearRate_zero],
    by rw [gaussianBatchDistortion_def, hproj, gaussianLinearRelInfo_zero, sub_zero]⟩

theorem tendsto_gaussianBatchRate_nhds_zero [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    Tendsto (gaussianBatchRate hθ hx hk) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (one_lt_gaussianBatchCritBeta hθ hx hk ⟨0, Fintype.card_pos⟩)]
      with β hβ
    exact (gaussianBatchRate_eq_zero_of_le_first_critBeta hθ hx hk hβ.2.le).2.1.symm)

theorem tendsto_gaussianBatchDistortion_nhds_testEntropy [Nonempty ι]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) :
    Tendsto (gaussianBatchDistortion hθ hx hk) (𝓝[>] (1 : ℝ))
      (𝓝 (gaussianBatchTestEntropy covTheta covX)) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (one_lt_gaussianBatchCritBeta hθ hx hk ⟨0, Fintype.card_pos⟩)]
      with β hβ
    exact (gaussianBatchRate_eq_zero_of_le_first_critBeta hθ hx hk hβ.2.le).2.2.symm)

/-- Schur-complement identity `det(Σ_{X̄_k | X}) det(Σ_X) = det(Σ_{X | X̄_k}) det(Σ_{X̄_k})`. -/
theorem det_gaussianSampleMeanCondTestCov_mul_testCov_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    (gaussianSampleMeanCondTestCov covTheta covX k).det * (gaussianTestCov covTheta covX).det =
      (gaussianTestCondSampleMeanCov covTheta covX k).det *
        (gaussianSampleMeanCov covTheta covX k).det := by
  let _ := (posDef_gaussianTestCov hθ hx).isUnit.invertible
  let _ := (posDef_gaussianSampleMeanCov hθ hx hk).isUnit.invertible
  have h1 : (gaussianTestMeanJointCov covTheta covX k).det = (gaussianTestCov covTheta covX).det *
      (gaussianSampleMeanCondTestCov covTheta covX k).det := by
    rw [gaussianTestMeanJointCov_def, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
      gaussianSampleMeanCondTestCov_def]
  have h2 : (gaussianTestMeanJointCov covTheta covX k).det =
      (gaussianSampleMeanCov covTheta covX k).det *
        (gaussianTestCondSampleMeanCov covTheta covX k).det := by
    rw [gaussianTestMeanJointCov_def, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
      gaussianTestCondSampleMeanCov_def]
  linarith

/-- Conditional differential entropy `h(X | X^k) = h(X | X̄_k)` given the batch sample. -/
def gaussianTestCondSampleMeanEntropy (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
    (gaussianTestCondSampleMeanCov covTheta covX k).det)
theorem gaussianTestCondSampleMeanEntropy_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianTestCondSampleMeanEntropy covTheta covX k = 2⁻¹ * Real.log
      ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι *
        (gaussianTestCondSampleMeanCov covTheta covX k).det) := by
  dsimp [gaussianTestCondSampleMeanEntropy]
theorem gaussianTestCondSampleMeanEntropy_eq_multivariateDiffEntropy
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ}
    (hk : 0 < k) (xs : EuclideanSpace ℝ (Fin k × ι)) :
    ((gaussianTestCondSampleMeanEntropy covTheta covX k : ℝ) : EReal) =
      multivariateDiffEntropy (EuclideanSpace.gaussianCondKernel
        (0 : EuclideanSpace ℝ (ι ⊕ (Fin k × ι))) (gaussianBatchJointCov covTheta covX k) xs) := by
  have h := multivariateDiffEntropy_gaussianBatch_condKernel_eq hθ hx hk xs 0
  rw [gaussianTestCondSampleMeanEntropy_def, ← h.2, ← h.1]

theorem gaussianBatchDistortion_of_forall_critBeta_lt {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) {β : ℝ} (hβ1 : 1 < β)
    (hall : ∀ i : Fin (Fintype.card ι), gaussianBatchCritBeta hθ hx hk i < β) :
    gaussianBatchDistortion hθ hx hk β = gaussianTestCondSampleMeanEntropy covTheta covX k +
      2⁻¹ * (Fintype.card ι : ℝ) * Real.log (β / (β - 1)) := by
  set Q := gaussianSampleMeanCov covTheta covX k
  set QY := gaussianSampleMeanCondTestCov covTheta covX k
  have hQ := posDef_gaussianSampleMeanCov hθ hx hk
  have hQY := posDef_gaussianSampleMeanCondTestCov hθ hx hk
  have hX := posDef_gaussianTestCov hθ hx; have hXY := posDef_gaussianTestCondSampleMeanCov hθ hx hk
  have hprod : ∏ i, gaussianBatchEigenvalues hθ hx hk i = QY.det / Q.det := by
    rw [← det_gaussianIBSymMatrix hQ (QY := QY),
      det_eq_prod_eigenvaluesInc (posDef_gaussianIBSymMatrix hQ hQY).isHermitian]
    simp [gaussianBatchEigenvalues_apply, gaussianIBEigenvalues_def]
  have hsplit : ∀ i, Real.log (gaussianBatchEigenvalues hθ hx hk i * β / (β - 1)) =
      Real.log (gaussianBatchEigenvalues hθ hx hk i) + Real.log (β / (β - 1)) := fun i ↦ by
    rw [mul_div_assoc, Real.log_mul (gaussianBatchEigenvalues_pos hθ hx hk i).ne'
      (div_pos (by linarith) (sub_pos.mpr hβ1)).ne']
  have hsum_log : ∑ i, Real.log (gaussianBatchEigenvalues hθ hx hk i * β / (β - 1)) =
      Real.log (QY.det / Q.det) + (Fintype.card ι : ℝ) * Real.log (β / (β - 1)) := by
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Real.log_prod fun i _ ↦ (gaussianBatchEigenvalues_pos hθ hx hk i).ne', hprod]
  rw [gaussianBatchDistortion_eq_sum, Finset.filter_eq_self.mpr fun i _ ↦ hall i, hsum_log,
    gaussianBatchTestEntropy_def, gaussianTestCondSampleMeanEntropy_def,
    half_log_const_pow_mul hX.det_pos, half_log_const_pow_mul hXY.det_pos,
    Real.log_div hQY.det_pos.ne' hQ.det_pos.ne']
  have hdet := congrArg Real.log (det_gaussianSampleMeanCondTestCov_mul_testCov_eq hθ hx hk)
  rw [Real.log_mul hQY.det_pos.ne' hX.det_pos.ne',
    Real.log_mul hXY.det_pos.ne' hQ.det_pos.ne'] at hdet; linarith

theorem tendsto_gaussianBatchDistortion_atTop {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    Tendsto (gaussianBatchDistortion hθ hx hk) atTop
      (𝓝 (gaussianTestCondSampleMeanEntropy covTheta covX k)) := by
  let B : ℝ := 1 + ∑ i : Fin (Fintype.card ι), gaussianBatchCritBeta hθ hx hk i
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
    (zero_lt_one.trans (one_lt_gaussianBatchCritBeta hθ hx hk i)).le)
  have hdiv : Tendsto (fun β : ℝ ↦ β / (β - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun β : ℝ ↦ (1 - β⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀
        (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
    have hβ0 : β ≠ 0 := by linarith
    have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
    field_simp
  have hlog : Tendsto (fun β : ℝ ↦ gaussianTestCondSampleMeanEntropy covTheta covX k +
      2⁻¹ * (Fintype.card ι : ℝ) * Real.log (β / (β - 1))) atTop
      (𝓝 (gaussianTestCondSampleMeanEntropy covTheta covX k)) := by
    simpa only [Function.comp_def, Real.log_one, mul_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv))
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop B] with β hβ
  have hall : ∀ i, gaussianBatchCritBeta hθ hx hk i < β := fun i ↦ by
    have hle := Finset.single_le_sum (f := fun j ↦ gaussianBatchCritBeta hθ hx hk j)
      (fun j _ ↦ (zero_lt_one.trans (one_lt_gaussianBatchCritBeta hθ hx hk j)).le)
      (Finset.mem_univ i)
    linarith
  exact (gaussianBatchDistortion_of_forall_critBeta_lt hθ hx hk (hB1.trans_lt hβ) hall).symm

end ClosedFormTradeoff

/-! ### 2. Corrected Iterative Gaussian IB Updates and Counterexamples -/

section CorrectedIterativeAlgorithmAndRepairs

/-- Literal matrix expression printed in the un-inverted batch eigenvector equation. -/
def gaussianBatchLiteralEq21 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  (k : ℝ)⁻¹ • (covX + covTheta) + (((k : ℝ) - 1) / (k : ℝ)) • covTheta -
    covTheta * (covX + covTheta)⁻¹ * covTheta
theorem gaussianBatchLiteralEq21_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : gaussianBatchLiteralEq21 covTheta covX k =
      (k : ℝ)⁻¹ • (covX + covTheta) + (((k : ℝ) - 1) / (k : ℝ)) • covTheta -
        covTheta * (covX + covTheta)⁻¹ * covTheta := by dsimp [gaussianBatchLiteralEq21]
theorem gaussianBatchLiteralEq21_eq_condTestCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (covTheta covX : Matrix ι ι ℝ) {k : ℕ} (hk : 0 < k) :
    gaussianBatchLiteralEq21 covTheta covX k = gaussianSampleMeanCondTestCov covTheta covX k := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [gaussianBatchLiteralEq21_def, gaussianSampleMeanCondTestCov_def, gaussianSampleMeanCov_def,
    gaussianTestCov_def]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_comm covX]
  field_simp [hk0]; ring

/-- Concrete 1D counterexample showing the missing right inverse factor `Σ_{X̄_k}⁻¹` in the
printed batch eigenvalue formula produces an eigenvalue `> 1` and negative threshold `< 0`,
whereas the true symmetrized matrix has eigenvalue `3 / 4 ∈ (0, 1)` and threshold `4 > 1`. -/
theorem exists_counterexample_batch_eq21_missing_inv :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let hθ : covTheta.PosDef := Matrix.PosDef.one
    let hx : covX.PosDef := Matrix.PosDef.one
    gaussianBatchLiteralEq21 covTheta covX 1 = (3 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      (1 : ℝ) < 3 / 2 ∧ gaussianIBCritBeta (3 / 2 : ℝ) = -2 ∧
      gaussianSampleMeanCondTestCov covTheta covX 1 * (gaussianSampleMeanCov covTheta covX 1)⁻¹ =
        (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      gaussianBatchEigenvalues hθ hx zero_lt_one 0 = 3 / 4 ∧
      gaussianBatchCritBeta hθ hx zero_lt_one 0 = 4 := by
  intro covTheta covX hθ hx
  have hsum_inv : (covX + covTheta)⁻¹ = (2⁻¹ : ℝ) • 1 :=
    fin1_inv_eq (by norm_num) (by simp [covX, covTheta]; norm_num)
  have hMlit : gaussianBatchLiteralEq21 covTheta covX 1 = (3 / 2 : ℝ) • 1 := by
    rw [gaussianBatchLiteralEq21_def, hsum_inv]
    exact fin1_eq_smul_one (by simp [covTheta, covX]; norm_num)
  have hQinv : (gaussianSampleMeanCov covTheta covX 1)⁻¹ = (2⁻¹ : ℝ) • 1 := by
    rwa [gaussianSampleMeanCov_def, Nat.cast_one, inv_one, one_smul, add_comm covTheta covX]
  have hPeq : gaussianSampleMeanCondTestCov covTheta covX 1 = (3 / 2 : ℝ) • 1 :=
    (gaussianBatchLiteralEq21_eq_condTestCov covTheta covX zero_lt_one).symm.trans hMlit
  have hsym : gaussianIBSymMatrix (gaussianSampleMeanCov covTheta covX 1)
      (gaussianSampleMeanCondTestCov covTheta covX 1) = Matrix.diagonal fun _ : Fin 1 ↦ 3 / 4 := by
    rw [gaussianIBSymMatrix_def, hPeq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (posDef_gaussianSampleMeanCov hθ hx zero_lt_one).inv_cfcSqrt_mul_inv_cfcSqrt,
      hQinv, smul_smul]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hl0 : gaussianBatchEigenvalues hθ hx zero_lt_one 0 = 3 / 4 := by
    have hD : (Matrix.diagonal (fun _ : Fin 1 ↦ (3 / 4 : ℝ))).IsHermitian := by
      ext i j; fin_cases i; fin_cases j; simp
    have hM := (posDef_gaussianIBSymMatrix (posDef_gaussianSampleMeanCov hθ hx zero_lt_one)
      (posDef_gaussianSampleMeanCondTestCov hθ hx zero_lt_one)).isHermitian
    rw [gaussianBatchEigenvalues_apply, gaussianIBEigenvalues_def,
      congrFun (hM.eigenvaluesInc_congr hsym hD) 0]
    exact hD.eigenvaluesInc_diagonal (fun _ _ _ ↦ le_rfl) 0
  refine ⟨hMlit, by norm_num, by rw [gaussianIBCritBeta_def]; norm_num, ?_, hl0,
    by rw [gaussianBatchCritBeta_def, hl0, gaussianIBCritBeta_def]; norm_num⟩
  rw [hPeq, hQinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num

section IterativeUpdates

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Corrected Gaussian IB noise-covariance update
`Σ_Z^{(n+1)} = (β • Σ_{t|x}⁻¹ - (β - 1) • Σ_t⁻¹)⁻¹`. -/
def gaussianIBNoiseUpdate (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ)
    (covZ : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (β • (A * covUY * Aᵀ + covZ)⁻¹ - (β - 1) • (A * covU * Aᵀ + covZ)⁻¹)⁻¹
theorem gaussianIBNoiseUpdate_def (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ)
    (covZ : Matrix κ κ ℝ) : gaussianIBNoiseUpdate covU covUY β A covZ =
      (β • (A * covUY * Aᵀ + covZ)⁻¹ - (β - 1) • (A * covU * Aᵀ + covZ)⁻¹)⁻¹ := by
  dsimp [gaussianIBNoiseUpdate]

/-- Corrected Gaussian IB projection-matrix update
`A^{(n+1)} = β • Σ_Z * Σ_{t|x}⁻¹ * A * (1 - Σ_{X̄_k | X} * Σ_{X̄_k}⁻¹)`. -/
def gaussianIBProjUpdate [DecidableEq ι] (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ)
    (covZ : Matrix κ κ ℝ) : Matrix κ ι ℝ :=
  β • (covZ * (A * covUY * Aᵀ + covZ)⁻¹ * A * (1 - covUY * covU⁻¹))
theorem gaussianIBProjUpdate_def [DecidableEq ι] (covU covUY : Matrix ι ι ℝ) (β : ℝ)
    (A : Matrix κ ι ℝ) (covZ : Matrix κ κ ℝ) : gaussianIBProjUpdate covU covUY β A covZ =
      β • (covZ * (A * covUY * Aᵀ + covZ)⁻¹ * A * (1 - covUY * covU⁻¹)) := by
  dsimp [gaussianIBProjUpdate]

/-- Literal noise-covariance update printed without matrix inverses on `Σ_{t|x}` and `Σ_t`. -/
def gaussianBatchLiteralEq55 (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ)
    (covZ : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (β • (A * covUY * Aᵀ + covZ) - (β - 1) • (A * covU * Aᵀ + covZ))⁻¹
theorem gaussianBatchLiteralEq55_def (covU covUY : Matrix ι ι ℝ) (β : ℝ) (A : Matrix κ ι ℝ)
    (covZ : Matrix κ κ ℝ) : gaussianBatchLiteralEq55 covU covUY β A covZ =
      (β • (A * covUY * Aᵀ + covZ) - (β - 1) • (A * covU * Aᵀ + covZ))⁻¹ := by
  dsimp [gaussianBatchLiteralEq55]

/-- Literal projection-matrix update printed with `Σ_{X | X̄_k}` in place of `Σ_{X̄_k | X}`. -/
def gaussianBatchLiteralEq56 [DecidableEq ι] (covTheta covX : Matrix ι ι ℝ) (k : ℕ) (β : ℝ)
    (A : Matrix κ ι ℝ) (covZ : Matrix κ κ ℝ) : Matrix κ ι ℝ :=
  β • (covZ * (A * gaussianSampleMeanCondTestCov covTheta covX k * Aᵀ + covZ)⁻¹ * A *
    (1 - gaussianTestCondSampleMeanCov covTheta covX k *
      (gaussianSampleMeanCov covTheta covX k)⁻¹))
theorem gaussianBatchLiteralEq56_def [DecidableEq ι] (covTheta covX : Matrix ι ι ℝ) (k : ℕ)
    (β : ℝ) (A : Matrix κ ι ℝ) (covZ : Matrix κ κ ℝ) :
    gaussianBatchLiteralEq56 covTheta covX k β A covZ =
      β • (covZ * (A * gaussianSampleMeanCondTestCov covTheta covX k * Aᵀ + covZ)⁻¹ * A *
        (1 - gaussianTestCondSampleMeanCov covTheta covX k *
          (gaussianSampleMeanCov covTheta covX k)⁻¹)) := by dsimp [gaussianBatchLiteralEq56]

/-- Stationarity equivalence for the generalized Gaussian IB Lagrangian with arbitrary noise
covariance `covZ`. -/
theorem gaussianIB_fderiv_withNoise_eq_zero_iff {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosSemidef) (hUY : covUY.PosSemidef) {covZ : Matrix κ κ ℝ} (hZ : covZ.PosDef)
    (β : ℝ) (A : Matrix κ ι ℝ) :
    fderiv ℝ (fun B : Matrix κ ι ℝ ↦
        2⁻¹ * ((1 - β) * Real.log (B * covU * Bᵀ + covZ).det +
          β * Real.log (B * covUY * Bᵀ + covZ).det)) A = 0 ↔
      (1 - β) • ((A * covU * Aᵀ + covZ)⁻¹ * A * covU) +
        β • ((A * covUY * Aᵀ + covZ)⁻¹ * A * covUY) = 0 := by
  open scoped Matrix.Norms.Operator in
  let S : Matrix κ κ ℝ := CFC.sqrt covZ
  obtain ⟨hS_nz, _, hSi_sym, hSSi, hSiS, _⟩ := cfcSqrt_facts hZ
  have hS_sq : S * S = covZ := CFC.sqrt_mul_sqrt_self covZ hZ.posSemidef.nonneg
  have hSSi' : S * S⁻¹ = 1 := hSSi; have hSiS' : S⁻¹ * S = 1 := hSiS
  have hSi_sym' : S⁻¹ᵀ = S⁻¹ := hSi_sym
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_nz
  let L : Matrix κ ι ℝ →L[ℝ] Matrix κ ι ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ S⁻¹ * B, map_add' := fun _ _ ↦ Matrix.mul_add S⁻¹ _ _,
      map_smul' := fun _ _ ↦ Matrix.mul_smul S⁻¹ _ _ }
  have hL : ∀ B : Matrix κ ι ℝ, L B = S⁻¹ * B := fun _ ↦ rfl
  have hobj_eq : (fun B : Matrix κ ι ℝ ↦
      2⁻¹ * ((1 - β) * Real.log (B * covU * Bᵀ + covZ).det +
        β * Real.log (B * covUY * Bᵀ + covZ).det)) =
      fun B ↦ gaussianIBObjective covU covUY β (L B) + 2⁻¹ * Real.log covZ.det :=
    funext fun B ↦ by
      have hlog_eq : ∀ {C : Matrix ι ι ℝ}, C.PosSemidef → Real.log (B * C * Bᵀ + covZ).det =
          Real.log (L B * C * (L B)ᵀ + 1).det + Real.log covZ.det := fun {C} hC ↦ by
        have hC_pd := hL B ▸ posDef_mul_transpose_add_posDef hC Matrix.PosDef.one (L B)
        have hmat : B * C * Bᵀ + covZ = S * ((S⁻¹ * B) * C * (S⁻¹ * B)ᵀ + 1) * S := by
          rw [Matrix.transpose_mul, hSi_sym', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS_sq]
          calc B * C * Bᵀ + covZ = (S * S⁻¹) * B * C * Bᵀ * (S⁻¹ * S) + covZ := by
                rw [hSSi', hSiS', Matrix.one_mul, Matrix.mul_one]
            _ = S * (S⁻¹ * B * C * (Bᵀ * S⁻¹)) * S + covZ := by simp only [Matrix.mul_assoc]
        rw [hL, hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hS_sq,
          mul_comm covZ.det, Real.log_mul hC_pd.det_pos.ne' hZ.det_pos.ne']
      rw [gaussianIBObjective_eq_log_det, hlog_eq hU, hlog_eq hUY]; ring
  have hfd₀ := hasFDerivAt_gaussianIBObjective hU hUY β (L A)
  have hfd : HasFDerivAt (fun B : Matrix κ ι ℝ ↦
      gaussianIBObjective covU covUY β (L B) + 2⁻¹ * Real.log covZ.det)
      ((fderiv ℝ (gaussianIBObjective covU covUY β) (L A)).comp L) A := by
    have h := (hfd₀.comp A L.hasFDerivAt).add_const (2⁻¹ * Real.log covZ.det)
    rw [← hfd₀.fderiv] at h; exact h
  have hcomp_iff : (fderiv ℝ (gaussianIBObjective covU covUY β) (L A)).comp L = 0 ↔
      fderiv ℝ (gaussianIBObjective covU covUY β) (L A) = 0 :=
    ⟨fun h ↦ ContinuousLinearMap.ext fun Y ↦ by
      simpa [hL, ← Matrix.mul_assoc, hSiS'] using DFunLike.congr_fun h (S * Y),
      fun h ↦ by rw [h, ContinuousLinearMap.zero_comp]⟩
  have hinv_eq : ∀ C : Matrix ι ι ℝ,
      (S⁻¹ * A * C * (S⁻¹ * A)ᵀ + 1)⁻¹ * (S⁻¹ * A) * C = S * ((A * C * Aᵀ + covZ)⁻¹ * A * C) :=
    fun C ↦ by
      have h1 : (1 : Matrix κ κ ℝ) = S⁻¹ * covZ * S⁻¹ := by
        rw [← hS_sq, ← Matrix.mul_assoc S⁻¹ S S, hSiS', Matrix.one_mul, hSSi']
      have hm : S⁻¹ * A * C * (S⁻¹ * A)ᵀ + 1 = S⁻¹ * (A * C * Aᵀ + covZ) * S⁻¹ := by
        rw [Matrix.transpose_mul, hSi_sym', h1, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
      rw [hm, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hS_det]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S⁻¹, hSSi', Matrix.one_mul]
  rw [hobj_eq, hfd.fderiv, hcomp_iff, fderiv_gaussianIBObjective_eq_zero_iff hU hUY β (L A),
    hL, hinv_eq covU, hinv_eq covUY,
    ← Matrix.mul_smul S (1 - β) ((A * covU * Aᵀ + covZ)⁻¹ * A * covU),
    ← Matrix.mul_smul S β ((A * covUY * Aᵀ + covZ)⁻¹ * A * covUY), ← Matrix.mul_add]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero]⟩
  have h1 := congrArg (S⁻¹ * ·) h
  rwa [← Matrix.mul_assoc, hSiS', Matrix.one_mul, Matrix.mul_zero] at h1

/-- Exact fixed-point equivalence for the corrected iterative Gaussian IB updates. -/
theorem gaussianBatchIter_fixedPoint_iff [DecidableEq ι] {covU covUY : Matrix ι ι ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosSemidef) (β : ℝ) (A : Matrix κ ι ℝ) {covZ : Matrix κ κ ℝ}
    (hZ : covZ.PosDef)
    (hinv : (β • (A * covUY * Aᵀ + covZ)⁻¹ - (β - 1) • (A * covU * Aᵀ + covZ)⁻¹).PosDef) :
    (gaussianIBNoiseUpdate covU covUY β A covZ = covZ ∧
        gaussianIBProjUpdate covU covUY β A covZ = A) ↔
      ((1 - β) • (A * covU * Aᵀ + covZ)⁻¹ + β • (A * covUY * Aᵀ + covZ)⁻¹ - covZ⁻¹ = 0 ∧
        fderiv ℝ (fun B : Matrix κ ι ℝ ↦
          2⁻¹ * ((1 - β) * Real.log (B * covU * Bᵀ + covZ).det +
            β * Real.log (B * covUY * Bᵀ + covZ).det)) A = 0) := by
  set covT := A * covU * Aᵀ + covZ; set covTY := A * covUY * Aᵀ + covZ
  have huU := isUnit_iff_ne_zero.mpr hU.det_pos.ne'
  have huZ := isUnit_iff_ne_zero.mpr hZ.det_pos.ne'
  have huinv := isUnit_iff_ne_zero.mpr hinv.det_pos.ne'
  have h1_iff : gaussianIBNoiseUpdate covU covUY β A covZ = covZ ↔
      (1 - β) • covT⁻¹ + β • covTY⁻¹ - covZ⁻¹ = 0 := by
    rw [gaussianIBNoiseUpdate_def]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h2 := congrArg (·⁻¹) h; rw [Matrix.nonsing_inv_nonsing_inv _ huinv] at h2
      rw [← h2]; module
    · have h2 : β • covTY⁻¹ - (β - 1) • covT⁻¹ = covZ⁻¹ := by
        have := eq_add_of_sub_eq h; rw [zero_add] at this; rw [← this]; module
      rw [h2, Matrix.nonsing_inv_nonsing_inv _ huZ]
  rw [gaussianIB_fderiv_withNoise_eq_zero_iff hU.posSemidef hUY hZ β A, h1_iff]
  refine and_congr_right fun hZeq ↦ ?_
  have hZinv : covZ⁻¹ = β • covTY⁻¹ - (β - 1) • covT⁻¹ := by
    have := eq_add_of_sub_eq hZeq; rw [zero_add] at this; rw [← this]; module
  have hmul_iff : gaussianIBProjUpdate covU covUY β A covZ = A ↔
      covZ⁻¹ * gaussianIBProjUpdate covU covUY β A covZ * covU = covZ⁻¹ * A * covU :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huU, Matrix.mul_one,
        ← Matrix.mul_assoc covZ covZ⁻¹, Matrix.mul_nonsing_inv _ huZ, Matrix.one_mul] using
        congrArg (fun M ↦ covZ * M * covU⁻¹) h⟩
  have hlhs : covZ⁻¹ * gaussianIBProjUpdate covU covUY β A covZ * covU =
      β • (covTY⁻¹ * A * covU) - β • (covTY⁻¹ * A * covUY) := by
    rw [gaussianIBProjUpdate_def, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ huZ, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc covUY, Matrix.nonsing_inv_mul _ huU, Matrix.mul_one,
      Matrix.mul_sub, Matrix.mul_sub, smul_sub]
    dsimp only [covTY]; simp only [Matrix.mul_assoc]
  have hrhs : covZ⁻¹ * A * covU = β • (covTY⁻¹ * A * covU) - (β - 1) • (covT⁻¹ * A * covU) := by
    rw [hZinv, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.smul_mul]
  have hdiff : (β • (covTY⁻¹ * A * covU) - β • (covTY⁻¹ * A * covUY)) -
      (β • (covTY⁻¹ * A * covU) - (β - 1) • (covT⁻¹ * A * covU)) =
      -((1 - β) • (covT⁻¹ * A * covU) + β • (covTY⁻¹ * A * covUY)) := by module
  rw [hmul_iff, hlhs, hrhs]; refine ⟨fun h ↦ ?_, fun h ↦ sub_eq_zero.mp ?_⟩
  · have h0 := neg_eq_zero.mp (hdiff ▸ sub_eq_zero.mpr h)
    dsimp only [covT, covTY] at h0; simpa only [Matrix.mul_assoc] using h0
  · rw [hdiff, neg_eq_zero]; dsimp only [covT, covTY]; simpa only [Matrix.mul_assoc] using h

end IterativeUpdates

/-- Concrete 1D fixed-point counterexample separating the corrected iterative updates from the
inverse-free noise update and the swapped conditional covariance projection update. -/
theorem exists_counterexample_batch_eq55_eq56_iterative_updates :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covU := gaussianSampleMeanCov covTheta covX 2
    let covUY := gaussianSampleMeanCondTestCov covTheta covX 2
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covZ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 6
    gaussianIBNoiseUpdate covU covUY β A covZ = covZ ∧
      gaussianIBProjUpdate covU covUY β A covZ = A ∧
      fderiv ℝ (gaussianIBObjective covU covUY β) A = 0 ∧
      gaussianBatchLiteralEq55 covU covUY β A covZ = (-2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ (gaussianBatchLiteralEq55 covU covUY β A covZ).PosSemidef ∧
      gaussianBatchLiteralEq56 covTheta covX 2 β A covZ =
        (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      gaussianBatchLiteralEq56 covTheta covX 2 β A covZ ≠ A := by
  intro covTheta covX covU covUY A covZ β
  have hU_eq : covU = (3 / 2 : ℝ) • 1 := fin1_eq_smul_one (by simp [covU, covTheta, covX]; norm_num)
  have hX_inv : (gaussianTestCov covTheta covX)⁻¹ = (2⁻¹ : ℝ) • 1 :=
    fin1_inv_eq (by norm_num) (by simp [covTheta, covX]; norm_num)
  have hUY_eq : covUY = 1 := by
    dsimp only [covUY]; rw [gaussianSampleMeanCondTestCov_def]
    change covU - covTheta * (gaussianTestCov covTheta covX)⁻¹ * covTheta = 1
    rw [hU_eq, hX_inv]; simpa using fin1_eq_smul_one (c := 1) (by simp [covTheta]; norm_num)
  have hU_inv : covU⁻¹ = (2 / 3 : ℝ) • 1 := by
    rw [hU_eq, inv_smul_posDef_eq (by norm_num) Matrix.PosDef.one, inv_one]; norm_num
  have hXY_eq : gaussianTestCondSampleMeanCov covTheta covX 2 = (4 / 3 : ℝ) • 1 := by
    rw [gaussianTestCondSampleMeanCov_def, gaussianTestCov_def]
    change covTheta + covX - covTheta * covU⁻¹ * covTheta = _
    rw [hU_inv]; exact fin1_eq_smul_one (by simp [covTheta, covX]; norm_num)
  have hT_inv : (A * covU * Aᵀ + covZ)⁻¹ = (2 / 5 : ℝ) • 1 := by
    rw [fin1_inv_eq (c := 5 / 2) (by norm_num) (by rw [hU_eq]; simp [A, covZ]; norm_num)]; norm_num
  have hTY_inv : (A * covUY * Aᵀ + covZ)⁻¹ = (2⁻¹ : ℝ) • 1 :=
    fin1_inv_eq (c := 2) (by norm_num) (by rw [hUY_eq]; simp [A, covZ]; norm_num)
  have h55_corr : gaussianIBNoiseUpdate covU covUY β A covZ = covZ := by
    rw [gaussianIBNoiseUpdate_def, hTY_inv, hT_inv, show β • ((2⁻¹ : ℝ) • (1 : Matrix (Fin 1)
        (Fin 1) ℝ)) - (β - 1) • ((2 / 5 : ℝ) • 1) = 1 by
      simpa using fin1_eq_smul_one (c := 1) (by simp [β]; norm_num), inv_one]
  have h56_corr : gaussianIBProjUpdate covU covUY β A covZ = A := by
    rw [gaussianIBProjUpdate_def, hTY_inv, hUY_eq, hU_inv]
    simpa using fin1_eq_smul_one (c := 1) (by simp [A, covZ, β]; norm_num)
  have hfd : fderiv ℝ (gaussianIBObjective covU covUY β) A = 0 := by
    rw [fderiv_gaussianIBObjective_eq_zero_iff (posDef_gaussianSampleMeanCov
      (Matrix.PosDef.one : covTheta.PosDef) Matrix.PosDef.one (by norm_num : 0 < 2)).posSemidef
      (posDef_gaussianSampleMeanCondTestCov (Matrix.PosDef.one : covTheta.PosDef)
        Matrix.PosDef.one (by norm_num : 0 < 2)).posSemidef β A]
    change (1 - β) • ((A * covU * Aᵀ + covZ)⁻¹ * A * covU) +
      β • ((A * covUY * Aᵀ + covZ)⁻¹ * A * covUY) = 0
    rw [hT_inv, hTY_inv, hU_eq, hUY_eq]; ext i j; fin_cases i; fin_cases j; simp [A, β]; norm_num
  have h55_lit : gaussianBatchLiteralEq55 covU covUY β A covZ = (-2 : ℝ) • 1 := by
    rw [gaussianBatchLiteralEq55_def, fin1_inv_eq (c := -1 / 2) (by norm_num)
      (by rw [hUY_eq, hU_eq]; simp [A, covZ, β]; norm_num)]; norm_num
  have h55_not_psd : ¬ (gaussianBatchLiteralEq55 covU covUY β A covZ).PosSemidef := by
    rw [h55_lit]; intro hpsd
    have hq := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    simp [dotProduct, Matrix.mulVec] at hq; linarith
  have h56_lit : gaussianBatchLiteralEq56 covTheta covX 2 β A covZ = (1 / 3 : ℝ) • 1 := by
    rw [gaussianBatchLiteralEq56_def]
    change β • (covZ * (A * covUY * Aᵀ + covZ)⁻¹ * A *
      (1 - gaussianTestCondSampleMeanCov covTheta covX 2 * covU⁻¹)) = _
    rw [hTY_inv, hXY_eq, hU_inv]; exact fin1_eq_smul_one (by simp [A, covZ, β]; norm_num)
  refine ⟨h55_corr, h56_corr, hfd, h55_lit, h55_not_psd, h56_lit, fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0; rw [h56_lit] at h0; simp [A] at h0⟩

end CorrectedIterativeAlgorithmAndRepairs

/-! ### 3. Sample-Complexity `O(1/k)` Gap and `Ω(log k)` Rate-Scaling Optimality -/

section SampleComplexityAndRateScaling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Oracle conditional differential entropy `h(X | θ) = h(N(0, Σ_x))`. -/
def gaussianTestCondParamEntropy (_covTheta covX : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * covX.det)
theorem gaussianTestCondParamEntropy_def (_covTheta covX : Matrix ι ι ℝ) :
    gaussianTestCondParamEntropy _covTheta covX =
      2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * covX.det) := by
  dsimp [gaussianTestCondParamEntropy]
theorem gaussianTestCondParamEntropy_eq_multivariateDiffEntropy (_covTheta : Matrix ι ι ℝ)
    {covX : Matrix ι ι ℝ} (hx : covX.PosDef) :
    ((gaussianTestCondParamEntropy _covTheta covX : ℝ) : EReal) =
      multivariateDiffEntropy (multivariateGaussian (0 : EuclideanSpace ℝ ι) covX) := by
  rw [gaussianTestCondParamEntropy_def,
    multivariateDiffEntropy_multivariateGaussian_eq_half_log _ hx]

/-- Full-information mutual information `I(X; θ) = h(X) - h(X | θ)`. -/
def gaussianTestParamMutualInfo (covTheta covX : Matrix ι ι ℝ) : ℝ :=
  gaussianBatchTestEntropy covTheta covX - gaussianTestCondParamEntropy covTheta covX
theorem gaussianTestParamMutualInfo_def (covTheta covX : Matrix ι ι ℝ) :
    gaussianTestParamMutualInfo covTheta covX =
      gaussianBatchTestEntropy covTheta covX - gaussianTestCondParamEntropy covTheta covX := by
  dsimp [gaussianTestParamMutualInfo]
theorem gaussianTestParamMutualInfo_eq_half_log_det_div {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    gaussianTestParamMutualInfo covTheta covX =
      2⁻¹ * Real.log ((gaussianTestCov covTheta covX).det / covX.det) := by
  rw [gaussianTestParamMutualInfo_def, gaussianBatchTestEntropy_def,
    gaussianTestCondParamEntropy_def]
  exact half_log_mul_sub_half_log_mul (pow_ne_zero _ (by positivity))
    (posDef_gaussianTestCov hθ hx).det_pos hx.det_pos

/-- Sample-complexity entropy gap `h(X | X^k) - h(X | θ)`. -/
def gaussianBatchSampleGap (covTheta covX : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  gaussianTestCondSampleMeanEntropy covTheta covX k - gaussianTestCondParamEntropy covTheta covX
theorem gaussianBatchSampleGap_def (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchSampleGap covTheta covX k = gaussianTestCondSampleMeanEntropy covTheta covX k -
      gaussianTestCondParamEntropy covTheta covX := by dsimp [gaussianBatchSampleGap]
theorem gaussianBatchSampleGap_eq_mutualInfo_sub (covTheta covX : Matrix ι ι ℝ) (k : ℕ) :
    gaussianBatchSampleGap covTheta covX k = gaussianTestParamMutualInfo covTheta covX -
      (gaussianBatchTestEntropy covTheta covX -
        gaussianTestCondSampleMeanEntropy covTheta covX k) := by
  rw [gaussianBatchSampleGap_def, gaussianTestParamMutualInfo_def]; ring
theorem gaussianBatchSampleGap_eq_half_log_det_div {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    gaussianBatchSampleGap covTheta covX k =
      2⁻¹ * Real.log ((gaussianTestCondSampleMeanCov covTheta covX k).det / covX.det) := by
  rw [gaussianBatchSampleGap_def, gaussianTestCondSampleMeanEntropy_def,
    gaussianTestCondParamEntropy_def]
  exact half_log_mul_sub_half_log_mul (pow_ne_zero _ (by positivity))
    (posDef_gaussianTestCondSampleMeanCov hθ hx hk).det_pos hx.det_pos

/-- Exact Woodbury identity `Σ_{X | X̄_k} = Σ_x + (Σ_θ⁻¹ + k • Σ_x⁻¹)⁻¹`. -/
theorem gaussianTestCondSampleMeanCov_eq_add_inv {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    gaussianTestCondSampleMeanCov covTheta covX k = covX + (covTheta⁻¹ + (k : ℝ) • covX⁻¹)⁻¹ := by
  have hB : ((k : ℝ)⁻¹ • covX).PosDef := hx.smul (inv_pos.mpr (Nat.cast_pos.mpr hk))
  rw [gaussianTestCondSampleMeanCov_def, gaussianTestCov_def, gaussianSampleMeanCov_def,
    add_comm covTheta covX, add_sub_assoc, ← Matrix.PosDef.parallelSum_eq_sub_quadOverLin hθ hB,
    hθ.parallelSum_eq_inv_add_inv hB,
    inv_smul_posDef_eq (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) hx, inv_inv]

theorem gaussianBatchSampleGap_pos [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    0 < gaussianBatchSampleGap covTheta covX k := by
  have hW : (covTheta⁻¹ + (k : ℝ) • covX⁻¹).PosDef :=
    hθ.inv.add (hx.inv.smul (Nat.cast_pos.mpr hk))
  rw [gaussianBatchSampleGap_eq_half_log_det_div hθ hx hk,
    gaussianTestCondSampleMeanCov_eq_add_inv hθ hx hk]
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hx.det_pos).mpr
    (posDef_det_lt_det_add_of_posDef hx hW.inv)))

theorem gaussianBatchSampleGap_le {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) :
    gaussianBatchSampleGap covTheta covX k ≤ (Fintype.card ι : ℝ) / 2 * Real.log (1 + (k : ℝ)⁻¹) ∧
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + (k : ℝ)⁻¹) ≤
        (Fintype.card ι : ℝ) / (2 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hWinv_le : (covTheta⁻¹ + (k : ℝ) • covX⁻¹)⁻¹ ≤ (k : ℝ)⁻¹ • covX := by
    have h1 := (hx.inv.smul hkpos).inv_le_inv (show (k : ℝ) • covX⁻¹ ≤ covTheta⁻¹ + (k : ℝ) • covX⁻¹
      by rw [Matrix.le_iff, add_sub_cancel_right]; exact hθ.inv.posSemidef)
    rwa [inv_smul_posDef_eq hkpos.ne' hx.inv,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')] at h1
  have hdet_le := (posDef_gaussianTestCondSampleMeanCov hθ hx hk).posSemidef.det_le_det
    (show gaussianTestCondSampleMeanCov covTheta covX k ≤ (1 + (k : ℝ)⁻¹) • covX by
      rw [gaussianTestCondSampleMeanCov_eq_add_inv hθ hx hk, add_smul, one_smul]; gcongr)
  rw [Matrix.det_smul] at hdet_le
  have hlog1 : Real.log ((gaussianTestCondSampleMeanCov covTheta covX k).det / covX.det) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (k : ℝ)⁻¹) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (div_pos (posDef_gaussianTestCondSampleMeanCov hθ hx hk).det_pos
      hx.det_pos) ((div_le_iff₀ hx.det_pos).mpr hdet_le)
  have hlog2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (k : ℝ)⁻¹)
  refine ⟨by rw [gaussianBatchSampleGap_eq_half_log_det_div hθ hx hk]; linarith, ?_⟩
  rw [div_eq_mul_inv (Fintype.card ι : ℝ), div_eq_mul_inv (Fintype.card ι : ℝ), mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem gaussianBatchSampleGap_lower_bound [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 0 < k → c / k ≤ gaussianBatchSampleGap covTheta covX k := by
  set Sx := CFC.sqrt covX; obtain ⟨hSx_nz, hSx_sym, _, hSSxi, _, _⟩ := cfcSqrt_facts hx
  set M₀ := Sx * covTheta⁻¹ * Sx
  have hM₀_herm := Matrix.isHermitian_sqrt_mul_mul_sqrt covX hθ.inv.isHermitian
  have hM₀_pd : M₀.PosDef := posDef_conj_of_isUnit hθ.inv hSx_nz hSx_sym
  set μ := hM₀_herm.maxEigenvalue
  have hμ_pos : 0 < μ :=
    lt_of_lt_of_le hM₀_pd.minEigenvalue_pos hM₀_herm.minEigenvalue_le_maxEigenvalue
  have hθi_le : covTheta⁻¹ ≤ μ • covX⁻¹ := by
    have hM₀_le := isHermitian_le_smul_one_of_maxEigenvalue_le hM₀_herm le_rfl
    have h1 : (Sx⁻¹)ᴴ * (μ • (1 : Matrix ι ι ℝ) - M₀) * Sx⁻¹ = μ • covX⁻¹ - covTheta⁻¹ := by
      rw [(Matrix.isHermitian_inv_cfcSqrt covX).eq, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hx.inv_cfcSqrt_mul_inv_cfcSqrt]
      congr 1; dsimp only [M₀]; simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hSx_nz), hSSxi,
        Matrix.mul_one]
    rw [Matrix.le_iff] at hM₀_le ⊢; rw [← h1]; exact hM₀_le.conjTranspose_mul_mul_same Sx⁻¹
  refine ⟨(Fintype.card ι : ℝ) / (2 * (μ + 2)), by positivity, fun {k} hk ↦ ?_⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hμk_pos : 0 < μ + (k : ℝ) := by linarith
  have hWinv_ge : (μ + (k : ℝ))⁻¹ • covX ≤ (covTheta⁻¹ + (k : ℝ) • covX⁻¹)⁻¹ := by
    have h1 := (hθ.inv.add (hx.inv.smul hkpos)).inv_le_inv
      (show covTheta⁻¹ + (k : ℝ) • covX⁻¹ ≤ (μ + (k : ℝ)) • covX⁻¹ by rw [add_smul]; gcongr)
    rwa [inv_smul_posDef_eq hμk_pos.ne' hx.inv,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne')] at h1
  have hdet_ge := (hx.smul (by positivity : 0 < 1 + (μ + (k : ℝ))⁻¹)).posSemidef.det_le_det
    (show (1 + (μ + (k : ℝ))⁻¹) • covX ≤ gaussianTestCondSampleMeanCov covTheta covX k by
      rw [gaussianTestCondSampleMeanCov_eq_add_inv hθ hx hk, add_smul, one_smul]; gcongr)
  rw [Matrix.det_smul] at hdet_ge
  have hlog_ge : (Fintype.card ι : ℝ) * Real.log (1 + (μ + (k : ℝ))⁻¹) ≤
      Real.log ((gaussianTestCondSampleMeanCov covTheta covX k).det / covX.det) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ((le_div_iff₀ hx.det_pos).mpr hdet_ge)
  have hlog_lin : ((μ + 2) * (k : ℝ))⁻¹ ≤ Real.log (1 + (μ + (k : ℝ))⁻¹) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + (μ + (k : ℝ))⁻¹)
    have hden2 : 0 < μ + (k : ℝ) + 1 := by positivity
    rw [show 1 - (1 + (μ + (k : ℝ))⁻¹)⁻¹ = (μ + (k : ℝ) + 1)⁻¹ by
      field_simp [hμk_pos.ne', hden2.ne']; ring] at h1
    exact (inv_anti₀ hden2 (by nlinarith)).trans h1
  rw [gaussianBatchSampleGap_eq_half_log_det_div hθ hx hk]
  have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlog_lin
    (by positivity : 0 ≤ (Fintype.card ι : ℝ))).trans hlog_ge) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [show (Fintype.card ι : ℝ) / (2 * (μ + 2)) / (k : ℝ) =
    2⁻¹ * ((Fintype.card ι : ℝ) * ((μ + 2) * (k : ℝ))⁻¹) by
    field_simp [hkpos.ne', (by linarith : μ + 2 ≠ 0)]]

theorem tendsto_gaussianBatchSampleGap_atTop {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    Tendsto (gaussianBatchSampleGap covTheta covX) atTop (𝓝 0) := by
  have hup : Tendsto (fun k : ℕ ↦ (Fintype.card ι : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_inv, mul_zero, ← mul_assoc] using
      ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).mul_const (2 : ℝ)⁻¹).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rcases isEmpty_or_nonempty ι with _ | _
    · have h0 := Fintype.card_eq_zero (α := ι)
      rw [gaussianBatchSampleGap_eq_half_log_det_div hθ hx hk,
        Matrix.det_eq_one_of_card_eq_zero h0, Matrix.det_eq_one_of_card_eq_zero h0]; simp
    · exact (gaussianBatchSampleGap_pos hθ hx hk).le
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (gaussianBatchSampleGap_le hθ hx hk).1.trans (gaussianBatchSampleGap_le hθ hx hk).2

/-! #### Uniform `k`-Independent Eigenvalue and Threshold Bounds -/

private lemma batchDelta_posSemidef {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    (covTheta * (covTheta + covX)⁻¹ * covTheta).PosSemidef := by
  have h := (posDef_gaussianTestCov hθ hx).inv.posSemidef.mul_mul_conjTranspose_same covTheta
  rwa [gaussianTestCov_def, hθ.isHermitian.eq] at h

private lemma gaussianBatchEigenvalues_eq_one_sub_delta {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k)
    (i : Fin (Fintype.card ι)) :
    gaussianBatchEigenvalues hθ hx hk i = 1 -
      (Matrix.posSemidef_inv_cfcSqrt_conj (gaussianSampleMeanCov covTheta covX k)
        (batchDelta_posSemidef hθ hx)).isHermitian.eigenvaluesInc i.rev := by
  have heq : gaussianSampleMeanCondTestCov covTheta covX k =
      gaussianSampleMeanCov covTheta covX k - covTheta * (covTheta + covX)⁻¹ * covTheta := by
    rw [gaussianSampleMeanCondTestCov_def, gaussianTestCov_def]
  have h0 := ibEigenvalues_sub_eq_one_sub (posDef_gaussianSampleMeanCov hθ hx hk)
    (heq ▸ posDef_gaussianSampleMeanCondTestCov hθ hx hk) (batchDelta_posSemidef hθ hx) i
  rw [gaussianBatchEigenvalues_apply]; convert h0 using 2

/-- Uniform upper bound `λ_i(k) ≤ λ_i(1)` for all `k ≥ 1` and all `i`. -/
theorem gaussianBatchEigenvalues_le_one_step {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k)
    (i : Fin (Fintype.card ι)) :
    gaussianBatchEigenvalues hθ hx hk i ≤ gaussianBatchEigenvalues hθ hx zero_lt_one i := by
  have hQdiff : (gaussianSampleMeanCov covTheta covX 1 -
      gaussianSampleMeanCov covTheta covX k).PosSemidef := by
    rw [gaussianSampleMeanCov_def, gaussianSampleMeanCov_def, Nat.cast_one, inv_one, one_smul,
      show covTheta + covX - (covTheta + (k : ℝ)⁻¹ • covX) = (1 - (k : ℝ)⁻¹) • covX by
        rw [sub_smul, one_smul]; abel]
    exact hx.posSemidef.smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk)))
  have hant := Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_antitone
    (posDef_gaussianSampleMeanCov hθ hx hk) (posDef_gaussianSampleMeanCov hθ hx zero_lt_one)
    (batchDelta_posSemidef hθ hx) hQdiff i.rev
  rw [gaussianBatchEigenvalues_eq_one_sub_delta hθ hx hk i,
    gaussianBatchEigenvalues_eq_one_sub_delta hθ hx zero_lt_one i]; linarith

/-- Uniform positive lower bound `λ_i(Σ_θ, parallelSum Σ_θ Σ_x) ≤ λ_i(k)` independent
of `k ≥ 1`. -/
theorem gaussianBatchEigenvalues_ge_limit [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    ∃ lamMin : ℝ, 0 < lamMin ∧ lamMin < 1 ∧
      ∀ {k : ℕ} (hk : 0 < k) (i : Fin (Fintype.card ι)),
        lamMin ≤ gaussianBatchEigenvalues hθ hx hk i := by
  have hΔ_pd : (covTheta * (covTheta + covX)⁻¹ * covTheta).PosDef := by
    have h :=
      posDef_conj_of_isUnit (posDef_gaussianTestCov hθ hx).inv hθ.det_pos.ne' hθ.isHermitian.eq
    rwa [gaussianTestCov_def] at h
  have hpar_sub : (covTheta - Matrix.parallelSum covTheta covX).PosDef := by
    rwa [hθ.parallelSum_eq_sub_quadOverLin hx, sub_sub_cancel]
  refine ⟨gaussianIBEigenvalues hθ (hθ.posDef_parallelSum hx) ⟨0, Fintype.card_pos⟩,
    gaussianIBEigenvalues_pos _ _ _, gaussianIBEigenvalues_lt_one _ _ hpar_sub _, fun {k} hk i ↦ ?_⟩
  have hQdiff : (gaussianSampleMeanCov covTheta covX k - covTheta).PosSemidef := by
    rw [gaussianSampleMeanCov_def, add_sub_cancel_left]
    exact hx.posSemidef.smul (inv_nonneg.mpr (Nat.cast_nonneg k))
  have hant := Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_antitone hθ
    (posDef_gaussianSampleMeanCov hθ hx hk) hΔ_pd.posSemidef hQdiff i.rev
  have hlim_eq : gaussianIBEigenvalues hθ (hθ.posDef_parallelSum hx) i =
      1 - (Matrix.posSemidef_inv_cfcSqrt_conj covTheta
        hΔ_pd.posSemidef).isHermitian.eigenvaluesInc i.rev := by
    have h0 := ibEigenvalues_sub_eq_one_sub hθ
      ((hθ.parallelSum_eq_sub_quadOverLin hx).symm ▸ hθ.posDef_parallelSum hx) hΔ_pd.posSemidef i
    convert h0 using 2; exact hθ.parallelSum_eq_sub_quadOverLin hx
  have hmono := monotone_gaussianIBEigenvalues hθ (hθ.posDef_parallelSum hx)
    (Fin.zero_le i : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)) ≤ i)
  change gaussianIBEigenvalues hθ (hθ.posDef_parallelSum hx) ⟨0, Fintype.card_pos⟩ ≤ _ at hmono
  rw [hlim_eq] at hmono; rw [gaussianBatchEigenvalues_eq_one_sub_delta hθ hx hk i]; linarith

/-- Uniform `k`-independent upper bound on the largest critical threshold `β_c` at `k = 1`. -/
def gaussianBatchMaxCritBeta [Nonempty ι] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) : ℝ :=
  gaussianBatchCritBeta hθ hx zero_lt_one
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
theorem gaussianBatchMaxCritBeta_def [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    gaussianBatchMaxCritBeta hθ hx = gaussianBatchCritBeta hθ hx zero_lt_one
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  dsimp [gaussianBatchMaxCritBeta]

private lemma cMin_pos [Nonempty ι] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) : 0 < (gaussianBatchEigenvalues hθ hx zero_lt_one
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ - 1 :=
  sub_pos.mpr ((one_lt_inv₀ (gaussianBatchEigenvalues_pos hθ hx zero_lt_one _)).mpr
    (gaussianBatchEigenvalues_lt_one hθ hx zero_lt_one _))

theorem gaussianBatchCritBeta_le_max [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k)
    (i : Fin (Fintype.card ι)) :
    gaussianBatchCritBeta hθ hx hk i ≤ gaussianBatchMaxCritBeta hθ hx := by
  have hle : gaussianBatchEigenvalues hθ hx hk i ≤ gaussianBatchEigenvalues hθ hx zero_lt_one
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    (gaussianBatchEigenvalues_le_one_step hθ hx hk i).trans
      (monotone_gaussianBatchEigenvalues hθ hx zero_lt_one (Nat.le_sub_one_of_lt i.isLt))
  rw [gaussianBatchCritBeta_def, gaussianBatchMaxCritBeta_def, gaussianBatchCritBeta_def,
    gaussianIBCritBeta_def, gaussianIBCritBeta_def]
  exact inv_anti₀ (sub_pos.mpr (gaussianBatchEigenvalues_lt_one hθ hx zero_lt_one _))
    (sub_le_sub_left hle 1)

theorem gaussianBatchRate_log_scaling [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {c : ℝ}
    (hc : gaussianBatchMaxCritBeta hθ hx < c) :
    ∃ C₁ : ℝ, ∀ {k : ℕ} (hk : 0 < k),
      gaussianBatchRate hθ hx hk (c * (k : ℝ)) ≤
        (Fintype.card ι : ℝ) / 2 * Real.log (k : ℝ) + C₁ := by
  obtain ⟨lamMin, hlamMin_pos, hlamMin_lt, hlam_ge⟩ := gaussianBatchEigenvalues_ge_limit hθ hx
  have hc1 : 1 < c := (one_lt_gaussianBatchCritBeta hθ hx zero_lt_one _).trans
    (by rwa [← gaussianBatchMaxCritBeta_def])
  refine ⟨(Fintype.card ι : ℝ) / 2 * Real.log (c * (1 - lamMin) / lamMin), fun {k} hk ↦ ?_⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hall : ∀ i, gaussianBatchCritBeta hθ hx hk i < c * (k : ℝ) := fun i ↦
    (gaussianBatchCritBeta_le_max hθ hx hk i).trans_lt
      (hc.trans_le (le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.mpr hk)))
  rw [gaussianBatchRate_eq_sum hθ hx hk, Finset.filter_eq_self.mpr fun i _ ↦ hall i]
  have hterm : ∀ i, Real.log ((c * (k : ℝ) - 1) * (1 - gaussianBatchEigenvalues hθ hx hk i) /
        gaussianBatchEigenvalues hθ hx hk i) ≤
      Real.log (k : ℝ) + Real.log (c * (1 - lamMin) / lamMin) := fun i ↦ by
    have hl_pos := gaussianBatchEigenvalues_pos hθ hx hk i
    have hl_lt := gaussianBatchEigenvalues_lt_one hθ hx hk i
    have hck1 : 0 < c * (k : ℝ) - 1 := by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hk]
    have hratio : (1 - gaussianBatchEigenvalues hθ hx hk i) /
        gaussianBatchEigenvalues hθ hx hk i ≤ (1 - lamMin) / lamMin :=
      div_le_div₀ (by linarith) (by linarith [hlam_ge hk i]) hlamMin_pos (hlam_ge hk i)
    have hprod_le : (c * (k : ℝ) - 1) * (1 - gaussianBatchEigenvalues hθ hx hk i) /
        gaussianBatchEigenvalues hθ hx hk i ≤ (k : ℝ) * (c * (1 - lamMin) / lamMin) := by
      rw [mul_div_assoc, show (k : ℝ) * (c * (1 - lamMin) / lamMin) =
          (c * (k : ℝ)) * ((1 - lamMin) / lamMin) by ring]
      exact mul_le_mul (by linarith) hratio (div_nonneg (sub_nonneg.mpr hl_lt.le) hl_pos.le)
        (by positivity)
    exact (Real.log_le_log (div_pos (mul_pos hck1 (sub_pos.mpr hl_lt)) hl_pos) hprod_le).trans_eq
      (Real.log_mul hkpos.ne' (div_pos (mul_pos (by linarith) (sub_pos.mpr hlamMin_lt))
        hlamMin_pos).ne')
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

theorem gaussianBatchDistortion_sub_condParamEntropy_le [Nonempty ι]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {c : ℝ}
    (hc : gaussianBatchMaxCritBeta hθ hx < c) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {k : ℕ} (hk : 0 < k),
      gaussianBatchDistortion hθ hx hk (c * (k : ℝ)) -
        gaussianTestCondParamEntropy covTheta covX ≤ C₂ / k := by
  have hc1 : 1 < c := (one_lt_gaussianBatchCritBeta hθ hx zero_lt_one _).trans
    (by rwa [← gaussianBatchMaxCritBeta_def])
  refine ⟨(Fintype.card ι : ℝ) / 2 * (1 + (c - 1)⁻¹), by positivity, fun {k} hk ↦ ?_⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hall : ∀ i, gaussianBatchCritBeta hθ hx hk i < c * (k : ℝ) := fun i ↦
    (gaussianBatchCritBeta_le_max hθ hx hk i).trans_lt
      (hc.trans_le (le_mul_of_one_le_right (by linarith) (Nat.one_le_cast.mpr hk)))
  have hβ1 : 1 < c * (k : ℝ) := hc1.trans_le (le_mul_of_one_le_right (by linarith)
    (Nat.one_le_cast.mpr hk))
  have hck1 : 0 < c * (k : ℝ) - 1 := sub_pos.mpr hβ1
  have hlog : Real.log ((c * (k : ℝ)) / (c * (k : ℝ) - 1)) ≤ (c - 1)⁻¹ / k := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos (one_pos.trans hc1) hkpos) hck1)
    rw [show (c * (k : ℝ)) / (c * (k : ℝ) - 1) - 1 = (c * (k : ℝ) - 1)⁻¹ by
      field_simp [hck1.ne']; ring] at h1
    have hinv := inv_anti₀ (mul_pos (sub_pos.mpr hc1) hkpos)
      (show (c - 1) * (k : ℝ) ≤ c * (k : ℝ) - 1 by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hk])
    rw [mul_inv, mul_comm (c - 1)⁻¹, ← div_eq_inv_mul] at hinv; exact h1.trans hinv
  rw [gaussianBatchDistortion_of_forall_critBeta_lt hθ hx hk hβ1 hall,
    show gaussianTestCondSampleMeanEntropy covTheta covX k +
      2⁻¹ * (Fintype.card ι : ℝ) * Real.log (c * (k : ℝ) / (c * (k : ℝ) - 1)) -
      gaussianTestCondParamEntropy covTheta covX = gaussianBatchSampleGap covTheta covX k +
      2⁻¹ * (Fintype.card ι : ℝ) * Real.log (c * (k : ℝ) / (c * (k : ℝ) - 1)) by
      rw [gaussianBatchSampleGap_def]; ring]
  have hgap := (gaussianBatchSampleGap_le hθ hx hk).1.trans (gaussianBatchSampleGap_le hθ hx hk).2
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2⁻¹ * (Fintype.card ι : ℝ))
  linarith [show (Fintype.card ι : ℝ) / (2 * (k : ℝ)) + 2⁻¹ * (Fintype.card ι : ℝ) *
    ((c - 1)⁻¹ / (k : ℝ)) = (Fintype.card ι : ℝ) / 2 * (1 + (c - 1)⁻¹) / (k : ℝ) by ring]

/-! #### Necessary `Ω(log k)` Converse for Arbitrary Linear Batch Compressors -/

private lemma relInfo_gap_eq_half_log_det_sym {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (A : Matrix κ ι ℝ) :
    let Q := gaussianSampleMeanCov covTheta covX k
    let QY := gaussianSampleMeanCondTestCov covTheta covX k
    let M := gaussianIBSymMatrix Q QY
    let P := CFC.sqrt Q * (Aᵀ * A) * CFC.sqrt Q
    (gaussianBatchTestEntropy covTheta covX - gaussianLinearRelInfo Q QY A) -
        gaussianTestCondSampleMeanEntropy covTheta covX k =
      2⁻¹ * (Real.log (M⁻¹ + P).det - Real.log (1 + P).det) := by
  intro Q QY M P
  have hQ := posDef_gaussianSampleMeanCov hθ hx hk
  have hQY := posDef_gaussianSampleMeanCondTestCov hθ hx hk
  have hX := posDef_gaussianTestCov hθ hx; have hXY := posDef_gaussianTestCondSampleMeanCov hθ hx hk
  have hM := posDef_gaussianIBSymMatrix hQ hQY
  obtain ⟨hS_nz, hS_sym, _, hSSi, _, _⟩ := cfcSqrt_facts hQ
  have hdet_gap : (gaussianTestCov covTheta covX).det /
      (gaussianTestCondSampleMeanCov covTheta covX k).det = M.det⁻¹ := by
    have h1 := det_gaussianSampleMeanCondTestCov_mul_testCov_eq hθ hx hk
    rw [show M.det = QY.det / Q.det from det_gaussianIBSymMatrix hQ, inv_div,
      div_eq_div_iff hXY.det_pos.ne' hQY.det_pos.ne']
    dsimp only [Q, QY]; linarith
  have hrate_QY : gaussianLinearRate QY A = 2⁻¹ * (Real.log (M⁻¹ + P).det + Real.log M.det) := by
    have hconj : CFC.sqrt Q * (1 + Aᵀ * A * QY) * (CFC.sqrt Q)⁻¹ = 1 + P * M := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSSi]
      congr 1; dsimp only [P, M]; rw [gaussianIBSymMatrix_def]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Q) (CFC.sqrt Q)⁻¹, hSSi, Matrix.one_mul]
    have hdet1 : (1 + Aᵀ * A * QY).det = (1 + P * M).det := by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
        mul_assoc, mul_comm _ (CFC.sqrt Q).det⁻¹, ← mul_assoc, mul_inv_cancel₀ hS_nz, one_mul]
    rw [gaussianLinearRate_eq_det_transpose_mul, hdet1, show 1 + P * M = (M⁻¹ + P) * M by
        rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')],
      Matrix.det_mul, Real.log_mul
        (hM.inv.add_posSemidef (posSemidef_sym_conj_gram hS_sym A)).det_pos.ne'
        hM.det_pos.ne']
  rw [gaussianLinearRelInfo_def, gaussianLinearRate_eq_sqrt_sandwich hQ.posSemidef A, hrate_QY,
    gaussianBatchTestEntropy_def, gaussianTestCondSampleMeanEntropy_def, sub_right_comm,
    half_log_mul_sub_half_log_mul (pow_ne_zero _ (by positivity)) hX.det_pos hXY.det_pos,
    hdet_gap, Real.log_inv]; ring

private lemma convexOn_log_one_add_exp_neg {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun y : ℝ ↦ Real.log (1 + c * Real.exp (-y))) := by
  let g : ℝ → ℝ := fun y ↦ Real.log (1 + c * Real.exp (-y))
  have hderiv : ∀ y, HasDerivAt g (c * (Real.exp (-y) * -1) / (1 + c * Real.exp (-y))) y :=
    fun y ↦ ((((hasDerivAt_neg y).exp).const_mul c).const_add 1).log (ne_of_gt (by positivity))
  have hmono : MonotoneOn (deriv g) (interior Set.univ) := fun a _ b _ hab ↦ by
    have hsimp (x : ℝ) :
        c * (Real.exp (-x) * -1) / (1 + c * Real.exp (-x)) = -c / (Real.exp x + c) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos x).ne']
    rw [(hderiv a).deriv, (hderiv b).deriv, hsimp a, hsimp b, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hc.le (by positivity)
      (add_le_add_left (Real.exp_le_exp.mpr hab) c)
  exact hmono.convexOn_of_deriv convex_univ (Continuous.log (continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))
    fun y ↦ (add_pos one_pos (mul_pos hc (Real.exp_pos (-y)))).ne').continuousOn
    fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt

private lemma relInfo_gap_jensen_lower [Nonempty ι] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (A : Matrix κ ι ℝ) {R : ℝ}
    (hR : gaussianLinearRate (gaussianSampleMeanCov covTheta covX k) A ≤ R) :
    let lamMax1 := gaussianBatchEigenvalues hθ hx zero_lt_one
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let cMin := lamMax1⁻¹ - 1
    (Fintype.card ι : ℝ) / 2 * Real.log (1 + cMin * Real.exp (-(2 * R / Fintype.card ι))) ≤
      (gaussianBatchTestEntropy covTheta covX -
        gaussianLinearRelInfo (gaussianSampleMeanCov covTheta covX k)
          (gaussianSampleMeanCondTestCov covTheta covX k) A) -
        gaussianTestCondSampleMeanEntropy covTheta covX k := by
  intro lamMax1 cMin
  set Q := gaussianSampleMeanCov covTheta covX k
  set M := gaussianIBSymMatrix Q (gaussianSampleMeanCondTestCov covTheta covX k)
  set P := CFC.sqrt Q * (Aᵀ * A) * CFC.sqrt Q
  have hQ := posDef_gaussianSampleMeanCov hθ hx hk
  have hM := posDef_gaussianIBSymMatrix hQ (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
  have hP_psd : P.PosSemidef := posSemidef_sym_conj_gram (cfcSqrt_facts hQ).2.1 A
  have hcMin_pos : 0 < cMin := cMin_pos hθ hx
  have hM_le : M ≤ lamMax1 • (1 : Matrix ι ι ℝ) := by
    refine isHermitian_le_smul_one_of_maxEigenvalue_le hM.isHermitian ?_
    rw [Matrix.IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last]
    simpa only [lamMax1, gaussianBatchEigenvalues_apply, gaussianIBEigenvalues_def] using
      gaussianBatchEigenvalues_le_one_step hθ hx hk
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hMinv_ge : (1 + cMin) • (1 : Matrix ι ι ℝ) ≤ M⁻¹ := by
    have h1 := hM.inv_le_inv hM_le
    rwa [inv_smul_posDef_eq (gaussianBatchEigenvalues_pos hθ hx zero_lt_one _).ne'
        Matrix.PosDef.one,
      inv_one, show lamMax1⁻¹ = 1 + cMin by dsimp [cMin]; ring] at h1
  have h1cP_pd : ((1 + cMin) • (1 : Matrix ι ι ℝ) + P).PosDef :=
    (Matrix.PosDef.one.smul (by linarith)).add_posSemidef hP_psd
  have hdet_ge : ((1 + cMin) • (1 : Matrix ι ι ℝ) + P).det ≤ (M⁻¹ + P).det :=
    h1cP_pd.posSemidef.det_le_det (by gcongr)
  set μ := hP_psd.isHermitian.eigenvalues; have hμ_nn : ∀ i, 0 ≤ μ i := hP_psd.eigenvalues_nonneg
  have hdet_1P : (1 + P).det = ∏ i : ι, (1 + μ i) := by
    simpa using det_smul_one_add_posSemidef hP_psd one_pos
  have hdet_1cP : ((1 + cMin) • (1 : Matrix ι ι ℝ) + P).det = ∏ i : ι, (1 + cMin + μ i) := by
    simpa [add_assoc] using det_smul_one_add_posSemidef hP_psd (a := 1 + cMin) (by linarith)
  set y : ι → ℝ := fun i ↦ Real.log (1 + μ i)
  have hsum_y : ∑ i : ι, y i ≤ 2 * R := by
    rw [gaussianLinearRate_eq_sqrt_sandwich hQ.posSemidef A] at hR
    have hr : Real.log (1 + P).det ≤ 2 * R := by linarith
    rwa [hdet_1P, Real.log_prod fun i _ ↦ by linarith [hμ_nn i]] at hr
  have hlog_ratio : ∑ i : ι, Real.log (1 + cMin * Real.exp (-y i)) =
      Real.log ((1 + cMin) • (1 : Matrix ι ι ℝ) + P).det - Real.log (1 + P).det := by
    have heq : ∀ i, Real.log (1 + cMin * Real.exp (-y i)) =
        Real.log (1 + cMin + μ i) - Real.log (1 + μ i) := fun i ↦ by
      have h1μ : 0 < 1 + μ i := by linarith [hμ_nn i]
      rw [Real.exp_neg, show y i = Real.log (1 + μ i) from rfl, Real.exp_log h1μ,
        show 1 + cMin * (1 + μ i)⁻¹ = (1 + cMin + μ i) / (1 + μ i) by field_simp [h1μ.ne']; ring,
        Real.log_div (by linarith [hμ_nn i]) h1μ.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ heq i, Finset.sum_sub_distrib,
      ← Real.log_prod fun i _ ↦ by linarith [hμ_nn i],
      ← Real.log_prod fun i _ ↦ by linarith [hμ_nn i], ← hdet_1cP, ← hdet_1P]
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hjensen := (convexOn_log_one_add_exp_neg hcMin_pos).map_sum_le (t := Finset.univ)
    (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := y) (fun _ _ ↦ inv_nonneg.mpr hd_pos.le)
    (by simp [hd_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hanti : Real.log (1 + cMin * Real.exp (-(2 * R / Fintype.card ι))) ≤
      Real.log (1 + cMin * Real.exp (-((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, y i))) := by
    refine Real.log_le_log (by positivity) ?_; gcongr
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hsum_y (inv_nonneg.mpr hd_pos.le)
  have hj_mul : (Fintype.card ι : ℝ) *
      Real.log (1 + cMin * Real.exp (-(2 * R / Fintype.card ι))) ≤
      Real.log ((1 + cMin) • (1 : Matrix ι ι ℝ) + P).det - Real.log (1 + P).det := by
    have h := mul_le_mul_of_nonneg_left (hanti.trans hjensen) hd_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul, hlog_ratio] at h
  have hlog_det := Real.log_le_log h1cP_pd.det_pos hdet_ge
  rw [relInfo_gap_eq_half_log_det_sym hθ hx hk A]; linarith

theorem gaussianTestCondSampleMeanEntropy_le_linearEncoder {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {k : ℕ} (hk : 0 < k) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (B : Matrix κ (Fin k × ι) ℝ) :
    gaussianTestCondSampleMeanEntropy covTheta covX k ≤ gaussianBatchTestEntropy covTheta covX -
      gaussianLinearRelInfo (gaussianBatchSampleCov covTheta covX k)
        (gaussianBatchSampleCondTestCov covTheta covX k) B := by
  have hQ := posDef_gaussianSampleMeanCov hθ hx hk
  have hM := posDef_gaussianIBSymMatrix hQ (posDef_gaussianSampleMeanCondTestCov hθ hx hk)
  set A := gaussianBatchWhitenedBlockSum B covX
  set P := CFC.sqrt (gaussianSampleMeanCov covTheta covX k) * (Aᵀ * A) *
    CFC.sqrt (gaussianSampleMeanCov covTheta covX k)
  have hM_le : gaussianIBSymMatrix (gaussianSampleMeanCov covTheta covX k)
      (gaussianSampleMeanCondTestCov covTheta covX k) ≤ 1 := by
    rw [Matrix.le_iff, gaussianIBSymMatrix_def, ← (cfcSqrt_facts hQ).2.2.2.2.2,
      ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact Matrix.posSemidef_inv_cfcSqrt_conj _
      (posDef_gaussianSampleMeanCov_sub_condTestCov hθ hx k).posSemidef
  have hMinv_ge := hM.inv_le_inv hM_le; rw [inv_one] at hMinv_ge
  have h1P_pd := Matrix.PosDef.one.add_posSemidef
    (posSemidef_sym_conj_gram (cfcSqrt_facts hQ).2.1 A)
  have hlog_ge := sub_nonneg.mpr (Real.log_le_log h1P_pd.det_pos (h1P_pd.posSemidef.det_le_det
    (show 1 + P ≤ (gaussianIBSymMatrix (gaussianSampleMeanCov covTheta covX k)
      (gaussianSampleMeanCondTestCov covTheta covX k))⁻¹ + P by gcongr)))
  rw [gaussianLinearRelInfo_batch_eq_whitened hθ hx hk B]
  have hgap := relInfo_gap_eq_half_log_det_sym hθ hx hk A; dsimp only at hgap
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hlog_ge]

theorem gaussianLinearEncoderTestCondEntropy_sub_condSampleMeanEntropy_ge_of_rate_le
    [Nonempty ι] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {k : ℕ} (hk : 0 < k) {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ (Fin k × ι) ℝ)
    {R : ℝ} (hR : gaussianLinearRate (gaussianBatchSampleCov covTheta covX k) B ≤ R) :
    let lamMax1 := gaussianBatchEigenvalues hθ hx zero_lt_one
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let cMin := lamMax1⁻¹ - 1
    0 < cMin ∧
      (Fintype.card ι : ℝ) / 2 * Real.log (1 + cMin * Real.exp (-(2 * R / Fintype.card ι))) ≤
        (gaussianBatchTestEntropy covTheta covX -
          gaussianLinearRelInfo (gaussianBatchSampleCov covTheta covX k)
            (gaussianBatchSampleCondTestCov covTheta covX k) B) -
          gaussianTestCondSampleMeanEntropy covTheta covX k := by
  refine ⟨cMin_pos hθ hx, ?_⟩
  rw [gaussianLinearRelInfo_batch_eq_whitened hθ hx hk B]
  exact relInfo_gap_jensen_lower hθ hx hk (gaussianBatchWhitenedBlockSum B covX)
    ((gaussianLinearRate_whitened_le_batch hθ hx hk B).trans hR)

theorem gaussianLinearEncoderTestCondEntropy_sub_condParamEntropy_ge_of_rate_le
    [Nonempty ι] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) :
    ∃ cMin cGap : ℝ, 0 < cMin ∧ 0 < cGap ∧
      ∀ {k : ℕ} (_hk : 0 < k) {κ : Type*} [Fintype κ] [DecidableEq κ]
        (B : Matrix κ (Fin k × ι) ℝ) {R : ℝ},
        gaussianLinearRate (gaussianBatchSampleCov covTheta covX k) B ≤ R →
        cGap / k + (Fintype.card ι : ℝ) / 2 *
            Real.log (1 + cMin * Real.exp (-(2 * R / Fintype.card ι))) ≤
          (gaussianBatchTestEntropy covTheta covX -
            gaussianLinearRelInfo (gaussianBatchSampleCov covTheta covX k)
              (gaussianBatchSampleCondTestCov covTheta covX k) B) -
            gaussianTestCondParamEntropy covTheta covX := by
  obtain ⟨cGap, hcGap_pos, hcGap⟩ := gaussianBatchSampleGap_lower_bound hθ hx
  refine ⟨_, cGap, cMin_pos hθ hx, hcGap_pos, fun {k} hk κ _ _ B {R} hR ↦ ?_⟩
  have hj := (gaussianLinearEncoderTestCondEntropy_sub_condSampleMeanEntropy_ge_of_rate_le
    hθ hx hk B hR).2
  have hg := hcGap hk; rw [gaussianBatchSampleGap_def] at hg; linarith

theorem gaussianLinearEncoder_rate_ge_log_of_dist_gap_le_inv [Nonempty ι]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {C : ℝ}
    (hC : 0 < C) :
    ∃ C_lb : ℝ, ∀ {k : ℕ}, 0 < k → ∀ {κ : Type*} [Fintype κ] [DecidableEq κ]
      (B : Matrix κ (Fin k × ι) ℝ) {R : ℝ},
      gaussianLinearRate (gaussianBatchSampleCov covTheta covX k) B ≤ R →
      (gaussianBatchTestEntropy covTheta covX -
          gaussianLinearRelInfo (gaussianBatchSampleCov covTheta covX k)
            (gaussianBatchSampleCondTestCov covTheta covX k) B) -
        gaussianTestCondSampleMeanEntropy covTheta covX k ≤ C / k →
      (Fintype.card ι : ℝ) / 2 * Real.log (k : ℝ) + C_lb ≤ R := by
  set d : ℝ := (Fintype.card ι : ℝ); have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  set cMin := (gaussianBatchEigenvalues hθ hx zero_lt_one
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ - 1
  have hcMin_pos : 0 < cMin := cMin_pos hθ hx
  set K₀ : ℝ := max 1 (4 * C / d)
  refine ⟨min (-(d / 2 * Real.log K₀)) (-(d / 2 * Real.log (4 * C / (d * cMin)))),
    fun {k} hk κ _ _ B {R} hR hgap ↦ ?_⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hR_nn : 0 ≤ R :=
    (gaussianLinearRate_nonneg (posDef_gaussianBatchSampleCov hθ hx k).posSemidef B).trans hR
  by_cases hsmall : (k : ℝ) ≤ K₀
  · have h1 : d / 2 * Real.log (k : ℝ) + -(d / 2 * Real.log K₀) ≤ 0 := by
      nlinarith [Real.log_le_log hkpos hsmall]
    linarith [min_le_left (-(d / 2 * Real.log K₀)) (-(d / 2 * Real.log (4 * C / (d * cMin))))]
  · have hbig : 4 * C / d < (k : ℝ) := (le_max_right 1 (4 * C / d)).trans_lt (not_le.mp hsmall)
    set u : ℝ := 2 * C / (d * (k : ℝ))
    have hu_le : u ≤ 1 / 2 := by
      rw [show u = 2 * C / (d * k) from rfl, div_le_div_iff₀ (mul_pos hd_pos hkpos) two_pos]
      linarith [(div_lt_iff₀ hd_pos).mp hbig]
    have hj := (gaussianLinearEncoderTestCondEntropy_sub_condSampleMeanEntropy_ge_of_rate_le
      hθ hx hk B hR).2
    have hlog_le : Real.log (1 + cMin * Real.exp (-(2 * R / d))) ≤ u := by
      have hm := mul_le_mul_of_nonneg_left (hj.trans hgap) (by positivity : 0 ≤ 2 / d)
      rwa [show 2 / d * (d / 2 * Real.log (1 + cMin * Real.exp (-(2 * R / d)))) =
          Real.log (1 + cMin * Real.exp (-(2 * R / d))) by field_simp [hd_pos.ne'],
        show 2 / d * (C / k) = u by dsimp only [u]; field_simp [hd_pos.ne', hkpos.ne']] at hm
    have hexp_le : 1 + cMin * Real.exp (-(2 * R / d)) ≤ Real.exp u := by
      rw [← Real.exp_log (by positivity : 0 < 1 + cMin * Real.exp (-(2 * R / d)))]
      exact Real.exp_le_exp.mpr hlog_le
    have hexp_ub : Real.exp u - 1 ≤ 2 * u := by
      have h1mu : 0 < 1 - u := by linarith
      have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
        have h := Real.add_one_le_exp (-u); rw [show -u + 1 = 1 - u by ring] at h
        simpa only [Real.exp_neg, inv_inv] using inv_anti₀ h1mu h
      have hu_nn : 0 ≤ u := by positivity
      have hdiv : (1 - u)⁻¹ - 1 ≤ 2 * u := by
        rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ h1mu]; nlinarith [hu_nn, hu_le]
      linarith
    have hc_exp : Real.exp (-(2 * R / d)) ≤ 4 * C / (d * cMin) * (k : ℝ)⁻¹ := by
      have h1 : cMin * Real.exp (-(2 * R / d)) ≤ 4 * C / (d * k) := by
        have h2u : 2 * u = 4 * C / (d * k) := by dsimp only [u]; ring
        linarith
      have h2 : Real.exp (-(2 * R / d)) ≤ 4 * C / (d * (k : ℝ)) / cMin :=
        (le_div_iff₀ hcMin_pos).mpr (by rw [mul_comm]; exact h1)
      rwa [show 4 * C / (d * k) / cMin = 4 * C / (d * cMin) * (k : ℝ)⁻¹ by
        field_simp [hd_pos.ne', hkpos.ne', hcMin_pos.ne']] at h2
    have hlog_step : -(2 * R / d) ≤ Real.log (4 * C / (d * cMin)) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hc_exp
      rwa [Real.log_exp, Real.log_mul (div_pos (mul_pos (by norm_num) hC)
          (mul_pos hd_pos hcMin_pos)).ne' (inv_ne_zero hkpos.ne'), Real.log_inv,
        ← sub_eq_add_neg] at h1
    have hR_lb : d / 2 * Real.log (k : ℝ) + -(d / 2 * Real.log (4 * C / (d * cMin))) ≤ R := by
      have hm := mul_le_mul_of_nonneg_left hlog_step (by positivity : 0 ≤ d / 2)
      rw [show d / 2 * (-(2 * R / d)) = -R by field_simp [hd_pos.ne'],
        show d / 2 * (Real.log (4 * C / (d * cMin)) - Real.log k) =
          d / 2 * Real.log (4 * C / (d * cMin)) - d / 2 * Real.log k by ring] at hm
      linarith
    linarith [min_le_right (-(d / 2 * Real.log K₀)) (-(d / 2 * Real.log (4 * C / (d * cMin))))]

end SampleComplexityAndRateScaling

end Papers.arxiv_1810_11499
