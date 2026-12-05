module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Esrafilian, Rajeev Gangula, David
   Gesbert, "Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches",
   arXiv:1806.05165 (v1), https://arxiv.org/abs/1806.05165. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1806_05165.Defs
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Moments.Variance

/-!
# Channel Model Equivalences, Woodbury Learning Recursion, and Throughput Jensen Bound

Formalizes the linear-to-dB channel gain conversion, stacked linear regression and MSE trace
identities, Woodbury recursive trace reduction and telescoping learning objective, Appendix A
average channel gain and Gaussian shadowing moment identities, and Jensen's throughput bound.

## Main declarations

* `Papers.arxiv_1806_05165.gainToDb_linearChannelGain`: Equivalence of eq. (2) and eq. (3).
* `Papers.arxiv_1806_05165.channelParamVec`, `Papers.arxiv_1806_05165.olsEstimate`,
  `Papers.arxiv_1806_05165.olsEstimate_sub_eq`,
  `Papers.arxiv_1806_05165.olsEstimate_unbiased`,
  `Papers.arxiv_1806_05165.olsEstimate_mse_eq_trace`,
  `Papers.arxiv_1806_05165.totalWeightedMse_eq`: Stacked linear regression eq. (6)–(8), normal
  equation error eq. (10), unbiasedness, MSE trace eq. (11), and weighted total MSE eq. (12).
* `Papers.arxiv_1806_05165.trace_inv_add_trans_mul_self`,
  `Papers.arxiv_1806_05165.slotErrorImprovement_nonneg`,
  `Papers.arxiv_1806_05165.segmentError_telescoping`,
  `Papers.arxiv_1806_05165.totalLearningObjective_eq_sum_stageCost`,
  `Papers.arxiv_1806_05165.totalLearningObjective_eq_top_of_not_posDef_los`,
  `Papers.arxiv_1806_05165.totalLearningObjective_eq_top_of_not_posDef_nlos`: Woodbury recursive
  trace reduction eq. (14)–(15), improvement nonnegativity, finite-slot telescoping eq. (14) and
  eq. (16a), and `⊤` assignment under rank deficiency.
* `Papers.arxiv_1806_05165.avgChannelGain_eq_convexComb`,
  `Papers.arxiv_1806_05165.integral_shadowing_gaussianReal`,
  `Papers.arxiv_1806_05165.shadowing_mean_factor_ne_unscaled`: Appendix A average channel gain
  eq. (26) and (36)–(37), Gaussian log-normal shadowing mean, and witness for the missing
  `(ln 10 / 10)^2` normalization factor.
* `Papers.arxiv_1806_05165.expectedSlotThroughput`,
  `Papers.arxiv_1806_05165.expectedSlotThroughput_le_slotThroughputUp`,
  `Papers.arxiv_1806_05165.avgUserThroughput`,
  `Papers.arxiv_1806_05165.avgUserThroughput_le_avgUserThroughputUp`: Jensen's upper bound
  `C_k[n] ≤ C_k^{up}[n]` (eq. (22) and eq. (28)) and `C_k ≤ C_k^{up}` (eq. (23) and eq. (27)).

## Source correspondence

Corresponds to Sections II-A, III-A, III-B, IV-C, V, and Appendix A of Omid Esrafilian, Rajeev
Gangula, and David Gesbert, *"Learning to Communicate in UAV-aided Wireless Networks: Map-based
Approaches"* (`arXiv:1806.05165v1`, `TrajectoryDesign.tex`): `eq:CH_Model`, `eq:CH_Model_dB`,
`eq:regression-function-1-1-1`, `eq:EachSegMeas-1-1`, `eq:TotalCHMeasModel`, `eq:MLE_Sol`,
`eq:Param_MSE-1`, `eq:LearningTrjError`, `eq:Learn_ReGenOpt`, `eq:LoS_Prob`, `eq:AverageChGain`,
`eq:Cap_upperBound`, `eq:AvgChGain_Proof`, `eq:AverageChGain_b`.
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real Matrix ENNReal NNReal
open MeasureTheory ProbabilityTheory

private lemma inv_mul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosDef) : G⁻¹ * G = 1 :=
  Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)

private lemma integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ u, ∑ i ∈ s, f i u ∂P = ∑ i ∈ s, ∫ u, f i u ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### 1. Linear and Decibel Channel Gain Equivalence -/

/-- Equivalence between linear channel gain eq. (2) and dB channel gain eq. (3). -/
theorem gainToDb_linearChannelGain {beta d xi : ℝ} (hbeta : 0 < beta) (hd : 0 < d) (hxi : 0 < xi)
    (alpha : ℝ) :
    gainToDb (linearChannelGain beta alpha d xi) =
      dbChannelGain (gainToDb beta) alpha d (gainToDb xi) := by
  have hdPow : 0 < d ^ alpha := Real.rpow_pos_of_pos hd alpha
  rw [linearChannelGain_def, dbChannelGain_def, gainToDb_def, gainToDb_def, gainToDb_def,
    logDistanceScale_def, Real.logb_mul (div_ne_zero hbeta.ne' hdPow.ne') hxi.ne',
    Real.logb_div hbeta.ne' hdPow.ne', Real.logb_rpow_eq_mul_logb_of_pos hd]
  ring

/-! ### 2. Stacked Linear Regression, Normal Equations, and MSE Trace Identity -/

/-- Channel parameter vector `omega_s = [alpha_s, beta_{s,dB}]^T` in eq. (6). -/
@[expose] noncomputable def channelParamVec (alpha betaDb : ℝ) : Fin 2 → ℝ := ![alpha, betaDb]

lemma channelParamVec_def (alpha betaDb : ℝ) :
    channelParamVec alpha betaDb = ![alpha, betaDb] := rfl

@[simp]
lemma channelParamVec_zero (alpha betaDb : ℝ) : channelParamVec alpha betaDb 0 = alpha := rfl

@[simp]
lemma channelParamVec_one (alpha betaDb : ℝ) : channelParamVec alpha betaDb 1 = betaDb := rfl

/-- Single measurement regression identity eq. (6): `g_{s,i} = a_{s,i}^T omega_s + eta_{s,i}`. -/
theorem dbChannelGain_eq_dotProduct (betaDb alpha d eta : ℝ) :
    dbChannelGain betaDb alpha d eta = regressorRow d ⬝ᵥ channelParamVec alpha betaDb + eta := by
  rw [dbChannelGain_def]
  simp only [dotProduct, Fin.sum_univ_two, regressorRow_zero, regressorRow_one,
    channelParamVec_zero, channelParamVec_one]
  ring

/-- Single-slot measurement vector model eq. (7): `g_{s,n} = A_{s,n} omega_s + eta_{s,n}`. -/
theorem slotMeasurement_eq_mulVec {m : ℕ} (betaDb alpha : ℝ) (d eta : Fin m → ℝ) :
    (fun i ↦ dbChannelGain betaDb alpha (d i) (eta i)) =
      slotDesignMatrix d *ᵥ channelParamVec alpha betaDb + eta := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, slotDesignMatrix_apply]
  exact dbChannelGain_eq_dotProduct betaDb alpha (d i) (eta i)

/-- Row index type for measurements stacked across time slots `0, ..., min(n, N) - 1` in eq. (8).
-/
abbrev StackedRowIdx {N : ℕ} (rowCount : Fin N → ℕ) (n : ℕ) : Type :=
  Σ k : {k : Fin N // k.1 < n}, Fin (rowCount k.1)

/-- Stacked design matrix `A_bar_{s,n}` formed from slot design matrices `A_{s,0}, ..., A_{s,n-1}`
in eq. (8). -/
@[expose] def stackedDesignMatrix {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (n : ℕ) :
    Matrix (StackedRowIdx rowCount n) (Fin 2) ℝ :=
  Matrix.of fun idx j ↦ A idx.1.1 idx.2 j

lemma stackedDesignMatrix_def {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (n : ℕ) :
    stackedDesignMatrix rowCount A n = Matrix.of fun idx j ↦ A idx.1.1 idx.2 j := rfl

@[simp] lemma stackedDesignMatrix_apply {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (n : ℕ)
    (idx : StackedRowIdx rowCount n) (j : Fin 2) :
    stackedDesignMatrix rowCount A n idx j = A idx.1.1 idx.2 j := rfl

/-- Stacked vector of per-slot vectors `v_0, ..., v_{n-1}` in eq. (8). -/
@[expose] def stackedVector {N : ℕ} (rowCount : Fin N → ℕ)
    (v : ∀ k : Fin N, Fin (rowCount k) → ℝ) (n : ℕ) : StackedRowIdx rowCount n → ℝ :=
  fun idx ↦ v idx.1.1 idx.2

lemma stackedVector_def {N : ℕ} (rowCount : Fin N → ℕ)
    (v : ∀ k : Fin N, Fin (rowCount k) → ℝ) (n : ℕ) :
    stackedVector rowCount v n = fun idx ↦ v idx.1.1 idx.2 := rfl

@[simp] lemma stackedVector_apply {N : ℕ} (rowCount : Fin N → ℕ)
    (v : ∀ k : Fin N, Fin (rowCount k) → ℝ) (n : ℕ) (idx : StackedRowIdx rowCount n) :
    stackedVector rowCount v n idx = v idx.1.1 idx.2 := rfl

/-- Stacked linear observation equation eq. (8):
`g_bar_{s,n} = A_bar_{s,n} omega_s + eta_bar_{s,n}`. -/
theorem stackedVector_eq_mulVec {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ)
    (g eta : ∀ k : Fin N, Fin (rowCount k) → ℝ) (omega : Fin 2 → ℝ)
    (hSlot : ∀ k : Fin N, g k = A k *ᵥ omega + eta k) (n : ℕ) :
    stackedVector rowCount g n =
      stackedDesignMatrix rowCount A n *ᵥ omega + stackedVector rowCount eta n := by
  ext idx
  have hEntry := congr_fun (hSlot idx.1.1) idx.2
  simpa only [stackedVector_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    stackedDesignMatrix_apply] using hEntry

/-- The Gram matrix of `stackedDesignMatrix` equals `stackedGram` from `Defs.lean`. -/
theorem transpose_stackedDesignMatrix_mul_self {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (n : ℕ) :
    (stackedDesignMatrix rowCount A n)ᵀ * stackedDesignMatrix rowCount A n =
      stackedGram rowCount A n := by
  ext i j
  rw [stackedGram_def, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  simp only [Matrix.transpose_apply, stackedDesignMatrix_apply]
  have hRhs :
      (∑ k : Fin N, (if k.1 < n then (A k)ᵀ * A k else 0) i j) =
        ∑ k : {k : Fin N // k.1 < n}, ((A k.1)ᵀ * A k.1) i j := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin N ↦ k.1 < n)
      (fun _ ↦ by simp) (fun k ↦ ((A k)ᵀ * A k) i j), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 < n <;> simp [hk]
  rw [hRhs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mul_apply]

/-- Ordinary least-squares / Gaussian maximum-likelihood estimator eq. (9):
`omega_hat = (A_bar^T A_bar)^{-1} A_bar^T g_bar`. -/
@[expose] noncomputable def olsEstimate {M : Type*} [Fintype M]
    (ABar : Matrix M (Fin 2) ℝ) (gBar : M → ℝ) : Fin 2 → ℝ :=
  (ABarᵀ * ABar)⁻¹ *ᵥ (ABarᵀ *ᵥ gBar)

lemma olsEstimate_def {M : Type*} [Fintype M]
    (ABar : Matrix M (Fin 2) ℝ) (gBar : M → ℝ) :
    olsEstimate ABar gBar = (ABarᵀ * ABar)⁻¹ *ᵥ (ABarᵀ *ᵥ gBar) := rfl

private lemma transpose_mulVec_linearModel {M : Type*} [Fintype M]
    (ABar : Matrix M (Fin 2) ℝ) (omega : Fin 2 → ℝ) (etaBar : M → ℝ) :
    ABarᵀ *ᵥ (ABar *ᵥ omega + etaBar) = (ABarᵀ * ABar) *ᵥ omega + ABarᵀ *ᵥ etaBar := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Estimation error identity eq. (10): when `A_bar^T A_bar` is positive definite,
`omega_hat - omega = (A_bar^T A_bar)^{-1} A_bar^T eta_bar`. -/
theorem olsEstimate_sub_eq {M : Type*} [Fintype M]
    {ABar : Matrix M (Fin 2) ℝ} (hG : (ABarᵀ * ABar).PosDef)
    (omega : Fin 2 → ℝ) (etaBar : M → ℝ) :
    olsEstimate ABar (ABar *ᵥ omega + etaBar) - omega =
      (ABarᵀ * ABar)⁻¹ *ᵥ (ABarᵀ *ᵥ etaBar) := by
  rw [olsEstimate_def, transpose_mulVec_linearModel, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    inv_mul_of_posDef hG, Matrix.one_mulVec, add_sub_cancel_left]

/-- Unbiasedness of the OLS/MLE estimator under zero-mean shadowing noise:
`E[omega_hat_j] = omega_j`. -/
theorem olsEstimate_unbiased {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ABar : Matrix M (Fin 2) ℝ} (hG : (ABarᵀ * ABar).PosDef)
    (omega : Fin 2 → ℝ) (etaBar : M → Ω → ℝ)
    (hInt : ∀ i : M, Integrable (etaBar i) P)
    (hMean : ∀ i : M, ∫ u, etaBar i u ∂P = 0) (j : Fin 2) :
    ∫ u, olsEstimate ABar (ABar *ᵥ omega + fun i ↦ etaBar i u) j ∂P = omega j := by
  let B : Matrix (Fin 2) M ℝ := (ABarᵀ * ABar)⁻¹ * ABarᵀ
  have hPoint : ∀ u : Ω,
      olsEstimate ABar (ABar *ᵥ omega + fun i ↦ etaBar i u) j =
        omega j + ∑ i : M, B j i * etaBar i u := by
    intro u
    have hSub := congr_fun (olsEstimate_sub_eq hG omega (fun i ↦ etaBar i u)) j
    rw [Pi.sub_apply, sub_eq_iff_eq_add', Matrix.mulVec_mulVec] at hSub
    exact hSub
  simp_rw [hPoint]
  have hSumInt : Integrable (fun u ↦ ∑ i : M, B j i * etaBar i u) P :=
    integrable_sum Finset.univ fun i _ ↦ (hInt i).const_mul (B j i)
  rw [integral_add (integrable_const _) hSumInt, integral_const, probReal_univ, one_smul,
    integral_sum Finset.univ fun i _ ↦ (hInt i).const_mul (B j i)]
  simp [integral_const_mul, hMean]

/-- Mean squared error trace identity eq. (11): for uncorrelated zero-mean noise components with
common variance `sigma^2`, `E[‖omega_hat - omega‖^2] = sigma^2 * tr((A_bar^T A_bar)^{-1})`. -/
theorem olsEstimate_mse_eq_trace {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] [DecidableEq M]
    {P : Measure Ω}
    {ABar : Matrix M (Fin 2) ℝ} (hG : (ABarᵀ * ABar).PosDef)
    (omega : Fin 2 → ℝ) (etaBar : M → Ω → ℝ) (sigma : ℝ)
    (hIntProd : ∀ i₁ i₂ : M, Integrable (fun u ↦ etaBar i₁ u * etaBar i₂ u) P)
    (hCov : ∀ i₁ i₂ : M,
      ∫ u, etaBar i₁ u * etaBar i₂ u ∂P = if i₁ = i₂ then sigma ^ 2 else 0) :
    ∫ u, ∑ j : Fin 2, (olsEstimate ABar (ABar *ᵥ omega + fun i ↦ etaBar i u) j - omega j) ^ 2 ∂P =
      sigma ^ 2 * (ABarᵀ * ABar)⁻¹.trace := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := ABarᵀ * ABar
  let B : Matrix (Fin 2) M ℝ := G⁻¹ * ABarᵀ
  have hComp : ∀ (j : Fin 2) (u : Ω),
      (olsEstimate ABar (ABar *ᵥ omega + fun i ↦ etaBar i u) j - omega j) ^ 2 =
        ∑ i₁ : M, ∑ i₂ : M, (B j i₁ * B j i₂) * (etaBar i₁ u * etaBar i₂ u) := by
    intro j u
    have hSub := congr_fun (olsEstimate_sub_eq hG omega (fun i ↦ etaBar i u)) j
    rw [Pi.sub_apply, Matrix.mulVec_mulVec] at hSub
    rw [hSub, sq, Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    ring
  have hCompInt : ∀ j : Fin 2, Integrable (fun u ↦
      (olsEstimate ABar (ABar *ᵥ omega + fun i ↦ etaBar i u) j - omega j) ^ 2) P := by
    intro j; simp_rw [hComp j]
    exact integrable_sum Finset.univ fun i₁ _ ↦
      integrable_sum Finset.univ fun i₂ _ ↦ (hIntProd i₁ i₂).const_mul _
  have hCompExp : ∀ j : Fin 2,
      ∫ u, (olsEstimate ABar (ABar *ᵥ omega + fun i ↦ etaBar i u) j - omega j) ^ 2 ∂P =
        sigma ^ 2 * (B * Bᵀ) j j := by
    intro j; simp_rw [hComp j]
    rw [integral_sum Finset.univ fun i₁ _ ↦
      integrable_sum Finset.univ fun i₂ _ ↦ (hIntProd i₁ i₂).const_mul _]
    simp_rw [integral_sum Finset.univ fun i₂ _ ↦ (hIntProd _ i₂).const_mul _,
      integral_const_mul, hCov]
    simp [Matrix.mul_apply, mul_comm, Finset.mul_sum]
  rw [integral_sum Finset.univ fun j _ ↦ hCompInt j]
  simp_rw [hCompExp, ← Finset.mul_sum]
  simp only [Matrix.trace, Matrix.diag]
  have hGT : Gᵀ = G := by dsimp [G]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hGInvT : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hGT]
  have hBBT : B * Bᵀ = G⁻¹ := by
    calc B * Bᵀ = G⁻¹ * ABarᵀ * (ABar * (G⁻¹)ᵀ) := by
          dsimp [B]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (G⁻¹ * G) * G⁻¹ := by rw [hGInvT]; dsimp [G]; simp only [Matrix.mul_assoc]
      _ = G⁻¹ := by rw [inv_mul_of_posDef hG, Matrix.one_mul]
  rw [hBBT]

/-- Total weighted estimation error identity eq. (12):
`sigma_LoS^2 * e_LoS + sigma_NLoS^2 * e_NLoS = sigma_LoS^2 * (e_LoS + kappa * e_NLoS)`. -/
theorem totalWeightedMse_eq (p : ChannelModelParams) (eLos eNlos : ℝ) :
    p.los.sigma ^ 2 * eLos + p.nlos.sigma ^ 2 * eNlos =
      p.los.sigma ^ 2 * (eLos + p.kappa * eNlos) := by
  have hSig : p.los.sigma ≠ 0 := p.los.sigma_pos.ne'
  rw [ChannelModelParams.kappa_def]
  field_simp [hSig]

/-! ### 3. Woodbury Recursive Reduction, Telescoping Objective, and Rank-Deficient Case -/

/-- Positive definiteness is preserved when adding a rank-`m` measurement Gram update `A^T A`. -/
theorem posDef_add_trans_mul_self {m : ℕ} {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    (A : Matrix (Fin m) (Fin 2) ℝ) : (G + Aᵀ * A).PosDef := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have h := hG.woodbury_posDef (Matrix.PosDef.one (n := Fin m)) A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using h

/-- Positive definiteness of the Woodbury capacitance matrix `I + A G^{-1} A^T` in eq. (15). -/
theorem posDef_one_add_mul_inv_mul_trans {m : ℕ} {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    (A : Matrix (Fin m) (Fin 2) ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) + A * G⁻¹ * Aᵀ).PosDef := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have h := hG.woodbury_capacitance_posDef (Matrix.PosDef.one (n := Fin m)) A
  simpa only [inv_one, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Woodbury matrix inversion identity for the Gram update `G + A^T A` in eq. (14)–(15). -/
theorem inv_add_trans_mul_self {m : ℕ} {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    (A : Matrix (Fin m) (Fin 2) ℝ) :
    (G + Aᵀ * A)⁻¹ =
      G⁻¹ - G⁻¹ * Aᵀ * ((1 : Matrix (Fin m) (Fin m) ℝ) + A * G⁻¹ * Aᵀ)⁻¹ * A * G⁻¹ := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  have h := hG.woodbury_inv_eq_sub (Matrix.PosDef.one (n := Fin m)) A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, inv_one] using h

/-- Recursive trace reduction eq. (14)–(15):
`tr((G + A^T A)^{-1}) = tr(G^{-1}) - slotErrorImprovement G A`. -/
theorem trace_inv_add_trans_mul_self {m : ℕ} {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    (A : Matrix (Fin m) (Fin 2) ℝ) :
    (G + Aᵀ * A)⁻¹.trace = G⁻¹.trace - slotErrorImprovement G A := by
  rw [inv_add_trans_mul_self hG A, Matrix.trace_sub, slotErrorImprovement_def]

/-- Nonnegativity of the per-slot estimation error improvement `r_s[n] ≥ 0` in eq. (15). -/
theorem slotErrorImprovement_nonneg {m : ℕ} {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    (A : Matrix (Fin m) (Fin 2) ℝ) : 0 ≤ slotErrorImprovement G A := by
  have hCap := posDef_one_add_mul_inv_mul_trans hG A
  have hCapInv : ((1 : Matrix (Fin m) (Fin m) ℝ) + A * G⁻¹ * Aᵀ)⁻¹.PosSemidef :=
    hCap.inv.posSemidef
  have hSymm : (G⁻¹)ᴴ = G⁻¹ := hG.isHermitian.inv
  have hPsd :
      ((A * G⁻¹)ᴴ * ((1 : Matrix (Fin m) (Fin m) ℝ) + A * G⁻¹ * Aᵀ)⁻¹ * (A * G⁻¹)).PosSemidef :=
    hCapInv.conjTranspose_mul_mul_same (A * G⁻¹)
  have hEq :
      (A * G⁻¹)ᴴ * ((1 : Matrix (Fin m) (Fin m) ℝ) + A * G⁻¹ * Aᵀ)⁻¹ * (A * G⁻¹) =
        G⁻¹ * Aᵀ * ((1 : Matrix (Fin m) (Fin m) ℝ) + A * G⁻¹ * Aᵀ)⁻¹ * A * G⁻¹ := by
    rw [Matrix.conjTranspose_mul, hSymm, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.mul_assoc]
  rw [slotErrorImprovement_def, ← hEq]
  exact hPsd.trace_nonneg

/-- Step recurrence for `stackedGram` when advancing from `n` to `n + 1` (`n < N`). -/
theorem stackedGram_succ {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) {n : ℕ} (hn : n < N) :
    stackedGram rowCount A (n + 1) =
      stackedGram rowCount A n + (A ⟨n, hn⟩)ᵀ * A ⟨n, hn⟩ := by
  rw [stackedGram_def, stackedGram_def]
  have hSingle :
      (A ⟨n, hn⟩)ᵀ * A ⟨n, hn⟩ = ∑ k : Fin N, if k = ⟨n, hn⟩ then (A k)ᵀ * A k else 0 := by simp
  rw [hSingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkn : k.1 < n
  · have hkn1 : k.1 < n + 1 := Nat.lt_succ_of_lt hkn
    have hne : k ≠ ⟨n, hn⟩ := fun h ↦ by simp [h] at hkn
    simp [hkn, hkn1, hne]
  · by_cases hkeq : k.1 = n
    · have hk : k = ⟨n, hn⟩ := Fin.ext hkeq; subst hk; simp
    · have hgt : n + 1 ≤ k.1 := by omega
      have hne : k ≠ ⟨n, hn⟩ := fun h ↦ by simp [h] at hkeq
      simp [not_lt.mpr hgt, hkn, hne]

/-- First-slot Gram matrix `stackedGram rowCount A 1 = A_0^T A_0` when `0 < N`. -/
theorem stackedGram_one {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (hN : 0 < N) :
    stackedGram rowCount A 1 = (A ⟨0, hN⟩)ᵀ * A ⟨0, hN⟩ := by
  have h0 : stackedGram rowCount A 0 = 0 := by simp [stackedGram_def]
  rw [stackedGram_succ rowCount A hN, h0, zero_add]

/-- Per-slot improvement `r_s[k]` indexed by slot `k : ℕ` (`0` out of range). -/
@[expose] noncomputable def slotStepImprovement {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (k : ℕ) : ℝ :=
  if hk : k < N then slotErrorImprovement (stackedGram rowCount A k) (A ⟨k, hk⟩) else 0

lemma slotStepImprovement_of_lt {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) {k : ℕ} (hk : k < N) :
    slotStepImprovement rowCount A k =
      slotErrorImprovement (stackedGram rowCount A k) (A ⟨k, hk⟩) := by
  dsimp [slotStepImprovement]; split_ifs; rfl

/-- Positive definiteness propagates from slot `1` through all slots `1 ≤ n ≤ N`. -/
theorem stackedGram_posDef_of_one_le {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ)
    (hG1 : (stackedGram rowCount A 1).PosDef) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (stackedGram rowCount A n).PosDef := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn1 with hEq | hGt
    · cases hEq; exact hG1
    · have hm1 : 1 ≤ m := Nat.lt_succ_iff.mp hGt
      have hmN : m < N := Nat.lt_of_succ_le hnN
      rw [stackedGram_succ rowCount A hmN]
      exact posDef_add_trans_mul_self (ih hm1 hmN.le) (A ⟨m, hmN⟩)

/-- Finite-slot telescoping identity eq. (14) in `ℝ`:
`tr(G_n^{-1}) = tr(G_1^{-1}) - ∑_{k=1}^{n-1} r_s[k]` for `1 ≤ n ≤ N`. -/
theorem trace_inv_stackedGram_telescoping {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ)
    (hG1 : (stackedGram rowCount A 1).PosDef) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (stackedGram rowCount A n)⁻¹.trace =
      (stackedGram rowCount A 1)⁻¹.trace -
        ∑ k ∈ Finset.Ico 1 n, slotStepImprovement rowCount A k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn1 with hEq | hGt
    · cases hEq; simp
    · have hm1 : 1 ≤ m := Nat.lt_succ_iff.mp hGt
      have hmN : m < N := Nat.lt_of_succ_le hnN
      have hGm := stackedGram_posDef_of_one_le rowCount A hG1 hm1 hmN.le
      rw [stackedGram_succ rowCount A hmN, trace_inv_add_trans_mul_self hGm,
        ih hm1 hmN.le, Finset.sum_Ico_succ_top hm1, slotStepImprovement_of_lt rowCount A hmN]
      ring

/-- Finite-slot telescoping identity eq. (14) in `WithTop ℝ` for `segmentError`. -/
theorem segmentError_telescoping {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ)
    (hG1 : (stackedGram rowCount A 1).PosDef) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    segmentError (stackedGram rowCount A n) =
      (((stackedGram rowCount A 1)⁻¹.trace -
        ∑ k ∈ Finset.Ico 1 n, slotStepImprovement rowCount A k : ℝ) : WithTop ℝ) := by
  have hGn := stackedGram_posDef_of_one_le rowCount A hG1 hn1 hnN
  rw [segmentError_of_posDef hGn, trace_inv_stackedGram_telescoping rowCount A hG1 hn1 hnN]

/-- Additive stage cost `e_tilde_LoS[n] + kappa * e_tilde_NLoS[n]` in eq. (16a)–(16b). -/
@[expose] def learningStageCost (kappa e1Los e1Nlos : ℝ) (rLos rNlos : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then e1Los + kappa * e1Nlos else -(rLos k + kappa * rNlos k)

lemma learningStageCost_zero (kappa e1Los e1Nlos : ℝ) (rLos rNlos : ℕ → ℝ) :
    learningStageCost kappa e1Los e1Nlos rLos rNlos 0 = e1Los + kappa * e1Nlos := rfl

lemma learningStageCost_of_ne_zero (kappa e1Los e1Nlos : ℝ) (rLos rNlos : ℕ → ℝ) {k : ℕ}
    (hk : k ≠ 0) :
    learningStageCost kappa e1Los e1Nlos rLos rNlos k = -(rLos k + kappa * rNlos k) :=
  ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk

private lemma totalLearningObjective_eq_add (kappa : ℝ) (GLos GNlos : Matrix (Fin 2) (Fin 2) ℝ) :
    totalLearningObjective kappa GLos GNlos =
      segmentError GLos + (kappa : ℝ) * segmentError GNlos := rfl

/-- Additive DP objective reformulation eq. (16a): when both segments are full-rank from slot `1`,
`e_LoS[N] + kappa * e_NLoS[N]` equals `∑_{k=0}^{N-1} (e_tilde_LoS[k] + kappa * e_tilde_NLoS[k])`.
-/
theorem totalLearningObjective_eq_sum_stageCost {N : ℕ} (hN : 1 ≤ N) (kappa : ℝ)
    (rowLos rowNlos : Fin N → ℕ)
    (ALos : ∀ k : Fin N, Matrix (Fin (rowLos k)) (Fin 2) ℝ)
    (ANlos : ∀ k : Fin N, Matrix (Fin (rowNlos k)) (Fin 2) ℝ)
    (hGLos1 : (stackedGram rowLos ALos 1).PosDef)
    (hGNlos1 : (stackedGram rowNlos ANlos 1).PosDef) :
    totalLearningObjective kappa
        (stackedGram rowLos ALos N) (stackedGram rowNlos ANlos N) =
      ((∑ k ∈ Finset.range N,
        learningStageCost kappa
          (stackedGram rowLos ALos 1)⁻¹.trace
          (stackedGram rowNlos ANlos 1)⁻¹.trace
          (slotStepImprovement rowLos ALos)
          (slotStepImprovement rowNlos ANlos) k : ℝ) : WithTop ℝ) := by
  have hGLosN := stackedGram_posDef_of_one_le rowLos ALos hGLos1 hN le_rfl
  have hGNlosN := stackedGram_posDef_of_one_le rowNlos ANlos hGNlos1 hN le_rfl
  have hRange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hNotMem : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
  rw [totalLearningObjective_eq_add, segmentError_of_posDef hGLosN,
    segmentError_of_posDef hGNlosN,
    trace_inv_stackedGram_telescoping rowLos ALos hGLos1 hN le_rfl,
    trace_inv_stackedGram_telescoping rowNlos ANlos hGNlos1 hN le_rfl,
    hRange, Finset.sum_insert hNotMem, learningStageCost_zero]
  have hTerms :
      ∀ k ∈ Finset.Ico 1 N,
        learningStageCost kappa
          (stackedGram rowLos ALos 1)⁻¹.trace
          (stackedGram rowNlos ANlos 1)⁻¹.trace
          (slotStepImprovement rowLos ALos)
          (slotStepImprovement rowNlos ANlos) k =
        -(slotStepImprovement rowLos ALos k + kappa * slotStepImprovement rowNlos ANlos k) := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    exact learningStageCost_of_ne_zero _ _ _ _ _ hk0
  rw [Finset.sum_congr rfl hTerms, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  norm_cast
  ring

/-- Rank-deficient `LoS` segment assigns `⊤` to the total learning objective (Section III-A). -/
theorem totalLearningObjective_eq_top_of_not_posDef_los (kappa : ℝ)
    {GLos GNlos : Matrix (Fin 2) (Fin 2) ℝ} (hLos : ¬GLos.PosDef) :
    totalLearningObjective kappa GLos GNlos = ⊤ := by
  rw [totalLearningObjective_eq_add, segmentError_of_not_posDef hLos, top_add]

/-- Rank-deficient `NLoS` segment assigns `⊤` to the total learning objective when `kappa > 0`
(Section III-A). -/
theorem totalLearningObjective_eq_top_of_not_posDef_nlos {kappa : ℝ} (hKappa : 0 < kappa)
    {GLos GNlos : Matrix (Fin 2) (Fin 2) ℝ} (hNlos : ¬GNlos.PosDef) :
    totalLearningObjective kappa GLos GNlos = ⊤ := by
  rw [totalLearningObjective_eq_add, segmentError_of_not_posDef hNlos,
    WithTop.mul_top (WithTop.coe_ne_zero.mpr hKappa.ne'), add_top]

/-! ### 4. Appendix A Average Channel Gain and Gaussian Shadowing Mean -/

/-- Appendix A eq. (36)–(37) / eq. (26): convex combination of `LoS` and `NLoS` path gains
with logistic `LoS` probability equals `avgChannelGain`. -/
theorem avgChannelGain_eq_convexComb (p : ChannelModelParams) (c : LoSModelCoeffs)
    {d : ℝ} (hd : 0 < d) (theta : ℝ) :
    losProb c theta * (p.los.beta / d ^ p.los.alpha) +
        (1 - losProb c theta) * (p.nlos.beta / d ^ p.nlos.alpha) =
      avgChannelGain p c d theta := by
  have hAlphaPos : p.los.alpha ≠ 0 := p.los.alpha_pos.ne'
  have hBetaPos : p.los.beta ≠ 0 := p.los.beta_pos.ne'
  have hdNlos : d ^ p.nlos.alpha ≠ 0 := (Real.rpow_pos_of_pos hd p.nlos.alpha).ne'
  have hExp : (p.alphaRatio - 1) * p.los.alpha = p.nlos.alpha - p.los.alpha := by
    rw [ChannelModelParams.alphaRatio_def]; field_simp [hAlphaPos]
  have hPow : d ^ ((p.alphaRatio - 1) * p.los.alpha) * (p.los.beta / d ^ p.nlos.alpha) =
      p.los.beta / d ^ p.los.alpha := by rw [hExp, Real.rpow_sub hd]; field_simp [hdNlos]
  have hBeta : p.betaRatio * (p.los.beta / d ^ p.nlos.alpha) = p.nlos.beta / d ^ p.nlos.alpha := by
    rw [ChannelModelParams.betaRatio_def]; field_simp [hBetaPos]
  rw [avgChannelGain_def, losProb_def]
  set q := (1 + Real.exp (-c.a * theta + c.b))⁻¹
  calc q * (p.los.beta / d ^ p.los.alpha) + (1 - q) * (p.nlos.beta / d ^ p.nlos.alpha)
      = q * (d ^ ((p.alphaRatio - 1) * p.los.alpha) * (p.los.beta / d ^ p.nlos.alpha)) +
          (1 - q) * (p.betaRatio * (p.los.beta / d ^ p.nlos.alpha)) := by rw [hPow, hBeta]
    _ = ((d ^ ((p.alphaRatio - 1) * p.los.alpha) - p.betaRatio) * q + p.betaRatio) *
          (p.los.beta / d ^ p.nlos.alpha) := by ring
    _ = ((d ^ ((p.alphaRatio - 1) * p.los.alpha) - p.betaRatio) /
          (1 + Real.exp (-c.a * theta + c.b)) + p.betaRatio) *
          (p.los.beta / d ^ p.nlos.alpha) := by simp only [q, div_eq_mul_inv]

/-- Gaussian log-normal shadowing mean on `(ℝ, gaussianReal 0 v)`:
`E[10^{eta / 10}] = exp(((ln 10 / 10)^2 * v) / 2)`. -/
theorem integral_shadowing_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, (10 : ℝ) ^ (x / 10) ∂(gaussianReal 0 v) =
      Real.exp (((Real.log 10 / 10) ^ 2 * (v : ℝ)) / 2) := by
  have hPow : ∀ x : ℝ, (10 : ℝ) ^ (x / 10) = Real.exp ((Real.log 10 / 10) * x) := by
    intro x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]; ring_nf
  simp_rw [hPow]
  have hMgf := congr_fun (mgf_id_gaussianReal (μ := 0) (v := v)) (Real.log 10 / 10)
  rw [mgf] at hMgf
  simpa [zero_mul, zero_add, mul_comm, mul_left_comm, mul_assoc] using hMgf

/-- Gaussian log-normal shadowing mean for a random variable `eta : Ω → ℝ` with law
`gaussianReal 0 v` (eq. (3) and Appendix A `subsec:ProofOfAvgChGain`). -/
theorem integral_shadowing_of_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {eta : Ω → ℝ} {v : ℝ≥0}
    (hMeas : AEMeasurable eta P) (hLaw : P.map eta = gaussianReal 0 v) :
    ∫ u : Ω, (10 : ℝ) ^ (eta u / 10) ∂P =
      Real.exp (((Real.log 10 / 10) ^ 2 * (v : ℝ)) / 2) := by
  have hCont : Continuous (fun x : ℝ ↦ (10 : ℝ) ^ (x / 10)) :=
    continuous_const.rpow (continuous_id.div_const 10) (fun _ ↦ Or.inl (by norm_num))
  rw [← integral_map hMeas hCont.aestronglyMeasurable, hLaw]
  exact integral_shadowing_gaussianReal v

/-- Witness at `v = 1` that the true dB-Gaussian shadowing mean differs from `exp(1 / 2)`. -/
theorem shadowing_mean_factor_ne_unscaled :
    Real.exp (((Real.log 10 / 10) ^ 2 * 1) / 2) ≠ Real.exp (1 / 2) := by
  intro h
  have hArg := Real.exp_injective h
  have hLogNonneg : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)
  have hLogLe : Real.log 10 ≤ 9 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  nlinarith

/-! ### 5. Jensen Throughput Upper Bound -/

/-- Exact expected slot throughput `C_k[n] = E[log2(1 + P * gamma_k[n] / sigma^2)]` in eq. (22).
-/
@[expose] noncomputable def expectedSlotThroughput {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) (P noiseVar : ℝ) (gamma : Ω → ℝ) : ℝ :=
  ∫ u, slotThroughputUp P noiseVar (gamma u) ∂prob

lemma expectedSlotThroughput_def {Ω : Type*} [MeasurableSpace Ω]
    (prob : Measure Ω) (P noiseVar : ℝ) (gamma : Ω → ℝ) :
    expectedSlotThroughput prob P noiseVar gamma =
      ∫ u, slotThroughputUp P noiseVar (gamma u) ∂prob := rfl

private lemma concaveOn_slotThroughputUp {P noiseVar : ℝ} (hP : 0 < P) (hNoise : 0 < noiseVar) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (slotThroughputUp P noiseVar) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici] at hx hy
  have hxPos : 0 < 1 + P * x / noiseVar := by positivity
  have hyPos : 0 < 1 + P * y / noiseVar := by positivity
  have hAff : 1 + P * (a * x + b * y) / noiseVar =
      a * (1 + P * x / noiseVar) + b * (1 + P * y / noiseVar) := by
    calc 1 + P * (a * x + b * y) / noiseVar
        = (a + b) + P * (a * x + b * y) / noiseVar := by rw [hab]
      _ = a * (1 + P * x / noiseVar) + b * (1 + P * y / noiseVar) := by ring
  have hLog := strictConcaveOn_log_Ioi.concaveOn.2 hxPos hyPos ha hb hab
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [slotThroughputUp_def, Real.logb, smul_eq_mul]
  rw [hAff, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hLog hLog2Pos.le

private lemma continuousOn_slotThroughputUp {P noiseVar : ℝ} (hP : 0 < P) (hNoise : 0 < noiseVar) :
    ContinuousOn (slotThroughputUp P noiseVar) (Set.Ici (0 : ℝ)) := by
  intro x hx
  simp only [Set.mem_Ici] at hx
  have hPos : 0 < 1 + P * x / noiseVar := by positivity
  have hInner : ContinuousAt (fun z : ℝ ↦ 1 + P * z / noiseVar) x := by fun_prop
  have hLog : ContinuousAt (fun z : ℝ ↦ Real.log (1 + P * z / noiseVar)) x :=
    ContinuousAt.comp (g := Real.log) (f := fun z : ℝ ↦ 1 + P * z / noiseVar)
      (Real.continuousAt_log hPos.ne') hInner
  have hDiv : ContinuousAt (fun z : ℝ ↦ Real.log (1 + P * z / noiseVar) / Real.log 2) x :=
    hLog.div_const (Real.log 2)
  have hEq : slotThroughputUp P noiseVar =
      fun z : ℝ ↦ Real.log (1 + P * z / noiseVar) / Real.log 2 := by
    ext z; simp [slotThroughputUp_def, Real.logb]
  rw [hEq]
  exact hDiv.continuousWithinAt

/-- Jensen throughput upper bound between eq. (22) and eq. (28):
`C_k[n] = E[log2(1 + P * gamma / sigma^2)] ≤ log2(1 + P * E[gamma] / sigma^2) = C_k^{up}[n]`. -/
theorem expectedSlotThroughput_le_slotThroughputUp {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsProbabilityMeasure prob]
    {P noiseVar : ℝ} (hP : 0 < P) (hNoise : 0 < noiseVar)
    {gamma : Ω → ℝ} (hNonneg : ∀ᵐ u ∂prob, 0 ≤ gamma u)
    (hIntGain : Integrable gamma prob)
    (hIntRate : Integrable (fun u ↦ slotThroughputUp P noiseVar (gamma u)) prob) :
    expectedSlotThroughput prob P noiseVar gamma ≤
      slotThroughputUp P noiseVar (∫ u, gamma u ∂prob) := by
  rw [expectedSlotThroughput_def]
  exact (concaveOn_slotThroughputUp hP hNoise).le_map_integral
    (continuousOn_slotThroughputUp hP hNoise) isClosed_Ici hNonneg hIntGain hIntRate

/-- Exact average achievable user throughput `C_k = (1 / N_c) * ∑ n, q_k[n] * C_k[n]` in eq. (23).
-/
@[expose] noncomputable def avgUserThroughput {Ω : Type*} [MeasurableSpace Ω] {Nc : ℕ}
    (prob : Measure Ω) (P noiseVar : ℝ) (q : Fin Nc → ℝ) (gamma : Fin Nc → Ω → ℝ) : ℝ :=
  (∑ n : Fin Nc, q n * expectedSlotThroughput prob P noiseVar (gamma n)) / (Nc : ℝ)

lemma avgUserThroughput_def {Ω : Type*} [MeasurableSpace Ω] {Nc : ℕ}
    (prob : Measure Ω) (P noiseVar : ℝ) (q : Fin Nc → ℝ) (gamma : Fin Nc → Ω → ℝ) :
    avgUserThroughput prob P noiseVar q gamma =
      (∑ n : Fin Nc, q n * expectedSlotThroughput prob P noiseVar (gamma n)) / (Nc : ℝ) := rfl

/-- Average user throughput Jensen upper bound between eq. (23) and eq. (27):
`C_k ≤ C_k^{up}` for any nonnegative scheduling weights `q_k[n] ≥ 0`. -/
theorem avgUserThroughput_le_avgUserThroughputUp {Ω : Type*} [MeasurableSpace Ω] {Nc : ℕ}
    {prob : Measure Ω} [IsProbabilityMeasure prob]
    {P noiseVar : ℝ} (hP : 0 < P) (hNoise : 0 < noiseVar)
    {q : Fin Nc → ℝ} (hq : ∀ n : Fin Nc, 0 ≤ q n)
    {gamma : Fin Nc → Ω → ℝ}
    (hNonneg : ∀ n : Fin Nc, ∀ᵐ u ∂prob, 0 ≤ gamma n u)
    (hIntGain : ∀ n : Fin Nc, Integrable (gamma n) prob)
    (hIntRate : ∀ n : Fin Nc, Integrable (fun u ↦ slotThroughputUp P noiseVar (gamma n u)) prob) :
    avgUserThroughput prob P noiseVar q gamma ≤
      avgUserThroughputUp q (fun n ↦ slotThroughputUp P noiseVar (∫ u, gamma n u ∂prob)) := by
  rw [avgUserThroughput_def, avgUserThroughputUp_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_) (Nat.cast_nonneg Nc)
  exact mul_le_mul_of_nonneg_left
    (expectedSlotThroughput_le_slotThroughputUp hP hNoise (hNonneg n) (hIntGain n) (hIntRate n))
    (hq n)

end Papers.arxiv_1806_05165
