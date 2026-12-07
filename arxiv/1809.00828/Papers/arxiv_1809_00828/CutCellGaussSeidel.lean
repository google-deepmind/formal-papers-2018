module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetricGaussSeidel.DiagDominance
public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetricGaussSeidel.Sweeps
public import Papers.arxiv_1809_00828.CutCellConditioning

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remark 1: Failure of Gauss–Seidel and Symmetric Gauss–Seidel on a `2 × 2` Cut Cell

Formalization of Remark 1 (`preconditioning/preconditioning.tex`,
lines 41–43) for both forward Gauss–Seidel (GS) and symmetric Gauss–Seidel (SGS) on the `2 × 2`
cut-cell stiffness matrix `cutCellStiffness2x2 η`:

## Main declarations

- **Asymptotic contraction ratio**: `cutCellGSRatio`, `cutCellGSRatio_def`,
  `cutCellGSRatio_pos`, `cutCellGSRatio_lt_one`, `one_sub_cutCellGSRatio_eq`,
  `one_sub_cutCellGSRatio_pos`, `one_sub_cutCellGSRatio_le`, `tendsto_cutCellGSRatio`.
- **Splittings and SPD preconditioner**: `cutCellStiffness2x2_diag_pos`,
  `isMatrixSplitting_gaussSeidel_cutCellStiffness2x2`,
  `isMatrixSplitting_sgs_cutCellStiffness2x2`, `posDef_symmGaussSeidelPrecond_cutCellStiffness2x2`,
  `posDef_sgsM_cutCellStiffness2x2`.
- **Exact GS / SGS spectra and spectral radii**: `gaussSeidelMatrix_cutCellStiffness2x2`,
  `symmetricGaussSeidelMatrix_cutCellStiffness2x2`, `charpoly_gaussSeidel_cutCellStiffness2x2`,
  `spectralRadius_gaussSeidel_cutCellStiffness2x2`, `spectralRadius_sgs_cutCellStiffness2x2`,
  `tendsto_spectralRadius_gaussSeidel_cutCellStiffness2x2`,
  `tendsto_spectralRadius_sgs_cutCellStiffness2x2`.
- **Slow iterate decay**: `forwardGaussSeidelStep_iterate_sub_cutCellStiffness2x2`,
  `symmetricGaussSeidelStep_iterate_sub_cutCellStiffness2x2`.
- **SGS-preconditioned condition number blowup**: `eigenvectors_pcg_sgs_cutCellStiffness2x2`,
  `spectralCond_sgs_cutCellStiffness2x2`, `remark1_gs_sgs_vs_schwarz_separation`.

## Source correspondence

- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.1, Remark 1 (lines 41–43).
-/

public section

namespace Papers.arxiv_1809_00828

open Filter
open scoped Matrix MatrixOrder NNReal ENNReal Topology
open Matrix (pcgPrecondMatrix pcgPrecondMatrix_def posDef_pcgPrecondMatrix)

/-! ### 1. Asymptotic GS / SGS Contraction Ratio on the `2 × 2` Cut Cell -/
section GSRatio

/-- Exact nonzero eigenvalue `(1 + η / 2)^2 / (1 + η + η^2 / 3)` of both the forward and
symmetric Gauss–Seidel iteration matrices on `cutCellStiffness2x2 η`. -/
noncomputable def cutCellGSRatio (η : ℝ) : ℝ :=
  (1 + η / 2) ^ 2 / (1 + η + η ^ 2 / 3)

/-- Definitional expansion of `cutCellGSRatio`. -/
theorem cutCellGSRatio_def (η : ℝ) :
    cutCellGSRatio η = (1 + η / 2) ^ 2 / (1 + η + η ^ 2 / 3) := by rfl

private lemma cutCellDenom_pos (η : ℝ) : 0 < 1 + η + η ^ 2 / 3 := by
  have hid : 1 + η + η ^ 2 / 3 = (1 + η / 2) ^ 2 + η ^ 2 / 12 := by ring
  rw [hid]
  by_cases hη : η = 0
  · subst hη; norm_num
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos (sq_pos_of_ne_zero hη) (by norm_num))

/-- Strict positivity `0 < cutCellGSRatio η` for `η > 0`. -/
theorem cutCellGSRatio_pos {η : ℝ} (hη : 0 < η) : 0 < cutCellGSRatio η := by
  rw [cutCellGSRatio_def]
  exact div_pos (sq_pos_of_pos (by linarith)) (cutCellDenom_pos η)

/-- Exact residual gap `1 - cutCellGSRatio η = (η ^ 2 / 12) / (1 + η + η ^ 2 / 3)`. -/
theorem one_sub_cutCellGSRatio_eq (η : ℝ) :
    1 - cutCellGSRatio η = (η ^ 2 / 12) / (1 + η + η ^ 2 / 3) := by
  have hd : 1 + η + η ^ 2 / 3 ≠ 0 := (cutCellDenom_pos η).ne'
  rw [cutCellGSRatio_def, one_sub_div hd]; congr 1; ring

/-- Strict contraction `cutCellGSRatio η < 1` for `η > 0`. -/
theorem cutCellGSRatio_lt_one {η : ℝ} (hη : 0 < η) : cutCellGSRatio η < 1 := by
  rw [← sub_pos, one_sub_cutCellGSRatio_eq]
  exact div_pos (div_pos (sq_pos_of_pos hη) (by norm_num)) (cutCellDenom_pos η)

/-- Strict positivity `0 < 1 - cutCellGSRatio η` for `η > 0`. -/
theorem one_sub_cutCellGSRatio_pos {η : ℝ} (hη : 0 < η) : 0 < 1 - cutCellGSRatio η :=
  sub_pos.mpr (cutCellGSRatio_lt_one hη)

/-- Quadratic spectral gap collapse `1 - cutCellGSRatio η ≤ η ^ 2 / 12` for `η ≥ 0`. -/
theorem one_sub_cutCellGSRatio_le {η : ℝ} (hη : 0 ≤ η) :
    1 - cutCellGSRatio η ≤ η ^ 2 / 12 := by
  rw [one_sub_cutCellGSRatio_eq]
  exact div_le_self (div_nonneg (sq_nonneg η) (by norm_num)) (by nlinarith [sq_nonneg η])

/-- As `η → 0⁺`, `cutCellGSRatio η → 1`. -/
theorem tendsto_cutCellGSRatio :
    Tendsto cutCellGSRatio (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : ContinuousAt cutCellGSRatio 0 := by
    rw [show cutCellGSRatio = fun η : ℝ ↦ (1 + η / 2) ^ 2 / (1 + η + η ^ 2 / 3) from
      funext cutCellGSRatio_def]
    fun_prop (disch := norm_num)
  have ht : Tendsto cutCellGSRatio (nhds 0) (nhds 1) := by
    simpa [cutCellGSRatio_def] using hcont.tendsto
  exact ht.mono_left nhdsWithin_le_nhds

end GSRatio

/-! ### 2. Splittings and SPD Preconditioners for `cutCellStiffness2x2 η` -/
section SplittingsAndSPD

/-- Strict positivity of the diagonal entries of `cutCellStiffness2x2 η` for `η > 0`. -/
theorem cutCellStiffness2x2_diag_pos {η : ℝ} (hη : 0 < η) (i : Fin 2) :
    0 < cutCellStiffness2x2 η i i :=
  (posDef_cutCellStiffness2x2 hη).diag_pos

private lemma cutCellStiffness2x2_diag_ne_zero {η : ℝ} (hη : 0 < η) (i : Fin 2) :
    cutCellStiffness2x2 η i i ≠ 0 :=
  (cutCellStiffness2x2_diag_pos hη i).ne'

/-- Forward Gauss–Seidel splitting `(D - L, U)` of `cutCellStiffness2x2 η` for `η > 0`. -/
theorem isMatrixSplitting_gaussSeidel_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    A.IsMatrixSplitting (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart :=
  Matrix.isMatrixSplitting_gaussSeidel (cutCellStiffness2x2_diag_ne_zero hη)

/-- Composite symmetric Gauss–Seidel splitting `(A.sgsM, A.sgsN)` of `cutCellStiffness2x2 η`
for `η > 0`. -/
theorem isMatrixSplitting_sgs_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    A.IsMatrixSplitting A.sgsM A.sgsN :=
  Matrix.isMatrixSplitting_symmetricGaussSeidel (cutCellStiffness2x2_diag_ne_zero hη)

/-- Positive definiteness of `(cutCellStiffness2x2 η).symmGaussSeidelPrecond` for `η > 0`. -/
theorem posDef_symmGaussSeidelPrecond_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    (cutCellStiffness2x2 η).symmGaussSeidelPrecond.PosDef :=
  Matrix.posDef_symmGaussSeidelPrecond (posDef_cutCellStiffness2x2 hη)

/-- Positive definiteness of the SGS splitting preconditioner `(cutCellStiffness2x2 η).sgsM`
for `η > 0`. -/
theorem posDef_sgsM_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    (cutCellStiffness2x2 η).sgsM.PosDef := by
  let A := cutCellStiffness2x2 η
  have hpre : (A.sgsM)⁻¹.PosDef := by
    rw [Matrix.sgsM_inv_eq_symmGaussSeidelPrecond]
    exact posDef_symmGaussSeidelPrecond_cutCellStiffness2x2 hη
  have hdet : IsUnit A.sgsM.det :=
    A.sgsM.isUnit_iff_isUnit_det.mp (isMatrixSplitting_sgs_cutCellStiffness2x2 hη).isUnit
  simpa only [Matrix.nonsing_inv_nonsing_inv A.sgsM hdet] using hpre.inv

end SplittingsAndSPD

/-! ### 3. Exact GS and SGS Iteration Matrices, Charpoly, and Spectral Radii -/
section IterationMatricesAndSpectra

private lemma inv_DL_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    (A.diagPart - A.strictLowerNegPart)⁻¹ =
      Matrix.of ![![η⁻¹, 0],
        ![-(1 + η / 2) * (η * (1 + η + η ^ 2 / 3))⁻¹, (η * (1 + η + η ^ 2 / 3))⁻¹]] := by
  let A := cutCellStiffness2x2 η
  let invDL : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![η⁻¹, 0],
    ![-(1 + η / 2) * (η * (1 + η + η ^ 2 / 3))⁻¹, (η * (1 + η + η ^ 2 / 3))⁻¹]]
  have hd : 1 + η + η ^ 2 / 3 ≠ 0 := (cutCellDenom_pos η).ne'
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two, hη.ne']
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hη.ne', hd]; ring
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hη.ne', hd]

private lemma inv_DU_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    (A.diagPart - A.strictUpperNegPart)⁻¹ =
      Matrix.of ![![η⁻¹, -(1 + η / 2) * (η * (1 + η + η ^ 2 / 3))⁻¹],
        ![0, (η * (1 + η + η ^ 2 / 3))⁻¹]] := by
  let A := cutCellStiffness2x2 η
  let invDU : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![η⁻¹, -(1 + η / 2) * (η * (1 + η + η ^ 2 / 3))⁻¹],
      ![0, (η * (1 + η + η ^ 2 / 3))⁻¹]]
  have hd : 1 + η + η ^ 2 / 3 ≠ 0 := (cutCellDenom_pos η).ne'
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two, hη.ne']
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hη.ne', hd]; ring
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hη.ne', hd]

/-- Closed-form forward Gauss–Seidel iteration matrix of `cutCellStiffness2x2 η` for `η > 0`. -/
theorem gaussSeidelMatrix_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    (cutCellStiffness2x2 η).gaussSeidelMatrix =
      Matrix.of ![![0, -(1 + η / 2)], ![0, cutCellGSRatio η]] := by
  have hd : 1 + η + η ^ 2 / 3 ≠ 0 := (cutCellDenom_pos η).ne'
  rw [Matrix.gaussSeidelMatrix_def, inv_DL_cutCellStiffness2x2 hη]
  ext i j; fin_cases i <;> fin_cases j
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply]
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply]
    field_simp [hη.ne']; ring
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply]
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, cutCellGSRatio_def]
    field_simp [hη.ne', hd]; ring

/-- Closed-form symmetric Gauss–Seidel iteration matrix of `cutCellStiffness2x2 η` for `η > 0`. -/
theorem symmetricGaussSeidelMatrix_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    (cutCellStiffness2x2 η).symmetricGaussSeidelMatrix =
      Matrix.of ![![0, -(1 + η / 2) * cutCellGSRatio η], ![0, cutCellGSRatio η]] := by
  have hd : 1 + η + η ^ 2 / 3 ≠ 0 := (cutCellDenom_pos η).ne'
  have hη3 : 3 + 3 * η + η ^ 2 ≠ 0 := by nlinarith
  rw [Matrix.symmetricGaussSeidelMatrix_def, Matrix.backwardGaussSeidelMatrix_def,
    inv_DU_cutCellStiffness2x2 hη, gaussSeidelMatrix_cutCellStiffness2x2 hη]
  ext i j; fin_cases i <;> fin_cases j
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply]
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, cutCellGSRatio_def]
    field_simp [hη.ne', hd, hη3]; ring
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply]
  · simp [cutCellStiffness2x2_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, cutCellGSRatio_def]
    field_simp [hη.ne', hd, hη3]; ring

/-- Exact characteristic polynomial `X * (X - C (cutCellGSRatio η))` of the forward
Gauss–Seidel iteration matrix of `cutCellStiffness2x2 η` for `η > 0`. -/
theorem charpoly_gaussSeidel_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    (cutCellStiffness2x2 η).gaussSeidelMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (cutCellGSRatio η)) := by
  rw [gaussSeidelMatrix_cutCellStiffness2x2 hη, Matrix.charpoly, Matrix.charmatrix,
    Matrix.det_fin_two]
  simp

/-- Exact spectral radius `cutCellGSRatio η < 1` of the forward Gauss–Seidel iteration matrix of
`cutCellStiffness2x2 η` for `η > 0`. -/
theorem spectralRadius_gaussSeidel_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    spectralRadius ℂ ((cutCellStiffness2x2 η).gaussSeidelMatrix.map Complex.ofReal) =
        ENNReal.ofReal (cutCellGSRatio η) ∧
      (spectralRadius ℂ
          ((cutCellStiffness2x2 η).gaussSeidelMatrix.map Complex.ofReal)).toReal =
        cutCellGSRatio η ∧
      spectralRadius ℂ ((cutCellStiffness2x2 η).gaussSeidelMatrix.map Complex.ofReal) < 1 := by
  let G := (cutCellStiffness2x2 η).gaussSeidelMatrix.map Complex.ofReal
  have hchar : G.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (cutCellGSRatio η : ℂ)) := by
    change ((cutCellStiffness2x2 η).gaussSeidelMatrix.map
        (Complex.ofRealHom : ℝ →+* ℂ)).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (cutCellGSRatio η : ℂ))
    rw [Matrix.charpoly_map, charpoly_gaussSeidel_cutCellStiffness2x2 hη]
    simp
  have hspec : spectrum ℂ G = {0, (cutCellGSRatio η : ℂ)} := by
    ext μ
    simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hr_pos : 0 < cutCellGSRatio η := cutCellGSRatio_pos hη
  have hrad : spectralRadius ℂ G = ENNReal.ofReal (cutCellGSRatio η) := by
    rw [spectralRadius_eq_of_unital, hspec, iSup_pair]
    have h0 : (‖(0 : ℂ)‖₊ : ℝ≥0∞) = 0 := by simp
    have hr : (‖(cutCellGSRatio η : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (cutCellGSRatio η) := by
      rw [Complex.nnNorm_real, Real.nnNorm_of_nonneg hr_pos.le, ← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [h0, hr]
    exact max_eq_right zero_le
  refine ⟨hrad, ?_, ?_⟩
  · rw [hrad, ENNReal.toReal_ofReal hr_pos.le]
  · rw [hrad, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact cutCellGSRatio_lt_one hη

/-- Exact spectral radius `cutCellGSRatio η < 1` and quadratic gap collapse `1 - ρ ≤ η^2 / 12`
for symmetric Gauss–Seidel on `cutCellStiffness2x2 η` (`η > 0`). -/
theorem spectralRadius_sgs_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    spectralRadius ℂ ((cutCellStiffness2x2 η).symmetricGaussSeidelMatrix.map Complex.ofReal) =
        ENNReal.ofReal (cutCellGSRatio η) ∧
      (spectralRadius ℂ
          ((cutCellStiffness2x2 η).symmetricGaussSeidelMatrix.map Complex.ofReal)).toReal =
        cutCellGSRatio η ∧
      spectralRadius ℂ ((cutCellStiffness2x2 η).symmetricGaussSeidelMatrix.map Complex.ofReal) <
        1 ∧
      1 - (spectralRadius ℂ
          ((cutCellStiffness2x2 η).symmetricGaussSeidelMatrix.map Complex.ofReal)).toReal ≤
        η ^ 2 / 12 := by
  have hcoin := Matrix.spectralRadius_ofReal_symmetricGaussSeidelMatrix_fin_two
    (cutCellStiffness2x2_diag_ne_zero hη 0) (cutCellStiffness2x2_diag_ne_zero hη 1)
  obtain ⟨h1, h2, h3⟩ := spectralRadius_gaussSeidel_cutCellStiffness2x2 hη
  refine ⟨hcoin.trans h1, (congrArg ENNReal.toReal hcoin).trans h2, hcoin ▸ h3, ?_⟩
  rw [congrArg ENNReal.toReal hcoin, h2]
  exact one_sub_cutCellGSRatio_le hη.le

/-- As `η → 0⁺`, the forward Gauss–Seidel spectral radius approaches `1`. -/
theorem tendsto_spectralRadius_gaussSeidel_cutCellStiffness2x2 :
    Tendsto (fun η ↦ (spectralRadius ℂ
      ((cutCellStiffness2x2 η).gaussSeidelMatrix.map Complex.ofReal)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_cutCellGSRatio.congr' (eventually_nhdsWithin_of_forall fun _ hη ↦
    (spectralRadius_gaussSeidel_cutCellStiffness2x2 hη).2.1.symm)

/-- As `η → 0⁺`, the symmetric Gauss–Seidel spectral radius approaches `1`. -/
theorem tendsto_spectralRadius_sgs_cutCellStiffness2x2 :
    Tendsto (fun η ↦ (spectralRadius ℂ
      ((cutCellStiffness2x2 η).symmetricGaussSeidelMatrix.map Complex.ofReal)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  tendsto_cutCellGSRatio.congr' (eventually_nhdsWithin_of_forall fun _ hη ↦
    (spectralRadius_sgs_cutCellStiffness2x2 hη).2.1.symm)

end IterationMatricesAndSpectra

/-! ### 4. Slow Iterate Decay of Forward GS and Symmetric GS -/
section SlowIterateDecay

private lemma pow_upperTri_mulVec_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ) (h10 : M 1 0 = 0)
    (v : Fin 2 → ℝ) (k : ℕ) : ((M ^ k) *ᵥ v) 1 = (M 1 1) ^ k * v 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10,
      zero_mul, zero_add, ih, pow_succ']; ring

/-- **Slow forward Gauss–Seidel iterate decay (Remark 1)**: starting from initial error
`x₀ - A⁻¹ *ᵥ b = Pi.single 1 1` on `cutCellStiffness2x2 η` (`0 < η ≤ 1`), coordinate `1` of the
`k`-th GS error equals `(cutCellGSRatio η) ^ k ≥ (1 - η ^ 2 / 12) ^ k`. -/
theorem forwardGaussSeidelStep_iterate_sub_cutCellStiffness2x2 {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (b x₀ : Fin 2 → ℝ)
    (hx₀ : x₀ - (cutCellStiffness2x2 η)⁻¹ *ᵥ b = Pi.single 1 (1 : ℝ)) (k : ℕ) :
    let A := cutCellStiffness2x2 η
    ((A.forwardGaussSeidelStep b)^[k] x₀ - A⁻¹ *ᵥ b) 1 = (cutCellGSRatio η) ^ k ∧
      (1 - η ^ 2 / 12) ^ k ≤ ((A.forwardGaussSeidelStep b)^[k] x₀ - A⁻¹ *ᵥ b) 1 := by
  intro A
  have hdiag : ∀ i : Fin 2, A i i ≠ 0 := cutCellStiffness2x2_diag_ne_zero hη0
  have hfun : A.forwardGaussSeidelStep b =
      Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b :=
    funext (Matrix.forwardGaussSeidelStep_eq_splittingStep hdiag b)
  have herr := Matrix.splittingStep_iterate_sub_inv_mulVec
    (isMatrixSplitting_gaussSeidel_cutCellStiffness2x2 hη0)
    (posDef_cutCellStiffness2x2 hη0).isUnit b x₀ k
  rw [← hfun, ← Matrix.gaussSeidelMatrix_eq_splittingIterMatrix, hx₀] at herr
  have hG10 : A.gaussSeidelMatrix 1 0 = 0 := by
    rw [gaussSeidelMatrix_cutCellStiffness2x2 hη0]; simp
  have hG11 : A.gaussSeidelMatrix 1 1 = cutCellGSRatio η := by
    rw [gaussSeidelMatrix_cutCellStiffness2x2 hη0]; simp
  have hcoord : ((A.forwardGaussSeidelStep b)^[k] x₀ - A⁻¹ *ᵥ b) 1 = (cutCellGSRatio η) ^ k := by
    rw [herr, pow_upperTri_mulVec_apply_one _ hG10 _ k, hG11]
    simp
  have hlow : 1 - η ^ 2 / 12 ≤ cutCellGSRatio η := by
    linarith [one_sub_cutCellGSRatio_le hη0.le]
  have hnn : 0 ≤ 1 - η ^ 2 / 12 := by nlinarith [sq_nonneg η]
  exact ⟨hcoord, hcoord ▸ pow_le_pow_left₀ hnn hlow k⟩

/-- **Slow symmetric Gauss–Seidel iterate decay (Remark 1)**: starting from initial error
`x₀ - A⁻¹ *ᵥ b = Pi.single 1 1` on `cutCellStiffness2x2 η` (`0 < η ≤ 1`), coordinate `1` of the
`k`-th SGS error equals `(cutCellGSRatio η) ^ k ≥ (1 - η ^ 2 / 12) ^ k`. -/
theorem symmetricGaussSeidelStep_iterate_sub_cutCellStiffness2x2 {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (b x₀ : Fin 2 → ℝ)
    (hx₀ : x₀ - (cutCellStiffness2x2 η)⁻¹ *ᵥ b = Pi.single 1 (1 : ℝ)) (k : ℕ) :
    let A := cutCellStiffness2x2 η
    ((A.symmetricGaussSeidelStep b)^[k] x₀ - A⁻¹ *ᵥ b) 1 = (cutCellGSRatio η) ^ k ∧
      (1 - η ^ 2 / 12) ^ k ≤ ((A.symmetricGaussSeidelStep b)^[k] x₀ - A⁻¹ *ᵥ b) 1 := by
  intro A
  have hdiag : ∀ i : Fin 2, A i i ≠ 0 := cutCellStiffness2x2_diag_ne_zero hη0
  have hfun : A.symmetricGaussSeidelStep b = Matrix.splittingStep A.sgsM A.sgsN b :=
    funext (Matrix.symmetricGaussSeidelStep_eq_splittingStep hdiag b)
  have herr := Matrix.splittingStep_iterate_sub_inv_mulVec
    (isMatrixSplitting_sgs_cutCellStiffness2x2 hη0)
    (posDef_cutCellStiffness2x2 hη0).isUnit b x₀ k
  rw [← hfun, Matrix.splittingIterMatrix_symmetricGaussSeidel hdiag, hx₀] at herr
  have hG10 : A.symmetricGaussSeidelMatrix 1 0 = 0 := by
    rw [symmetricGaussSeidelMatrix_cutCellStiffness2x2 hη0]; simp
  have hG11 : A.symmetricGaussSeidelMatrix 1 1 = cutCellGSRatio η := by
    rw [symmetricGaussSeidelMatrix_cutCellStiffness2x2 hη0]; simp
  have hcoord : ((A.symmetricGaussSeidelStep b)^[k] x₀ - A⁻¹ *ᵥ b) 1 = (cutCellGSRatio η) ^ k := by
    rw [herr, pow_upperTri_mulVec_apply_one _ hG10 _ k, hG11]
    simp
  have hlow : 1 - η ^ 2 / 12 ≤ cutCellGSRatio η := by
    linarith [one_sub_cutCellGSRatio_le hη0.le]
  have hnn : 0 ≤ 1 - η ^ 2 / 12 := by nlinarith [sq_nonneg η]
  exact ⟨hcoord, hcoord ▸ pow_le_pow_left₀ hnn hlow k⟩

end SlowIterateDecay

/-! ### 5. SGS-Preconditioned Condition Number Blowup -/
section PreconditionedConditioning

private lemma isUnit_sqrt_of_posDef_real {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.PosDef) : IsUnit (CFC.sqrt K) := by
  rw [Matrix.isUnit_iff_isUnit_det, hK.posSemidef.det_sqrt,
    RCLike.sqrt_of_nonneg hK.posSemidef.det_nonneg]
  exact (Real.sqrt_pos.mpr hK.det_pos).ne'.isUnit

/-- Exact eigenvalues `1` and `1 - cutCellGSRatio η` and eigenvectors of the SGS-preconditioned
system `pcgPrecondMatrix A A.symmGaussSeidelPrecond` on `cutCellStiffness2x2 η` (`η > 0`). -/
theorem eigenvectors_pcg_sgs_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    let P := pcgPrecondMatrix A A.symmGaussSeidelPrecond
    let R := CFC.sqrt A.symmGaussSeidelPrecond
    let v₁ : Fin 2 → ℝ := R⁻¹ *ᵥ ![1, 0]
    let v₂ : Fin 2 → ℝ := R⁻¹ *ᵥ ![-(1 + η / 2), 1]
    v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ P *ᵥ v₁ = (1 : ℝ) • v₁ ∧ P *ᵥ v₂ = (1 - cutCellGSRatio η) • v₂ := by
  intro A P R v₁ v₂
  have hK : A.symmGaussSeidelPrecond.PosDef := posDef_symmGaussSeidelPrecond_cutCellStiffness2x2 hη
  have hR_sq : R * R = A.symmGaussSeidelPrecond :=
    CFC.sqrt_mul_sqrt_self A.symmGaussSeidelPrecond hK.posSemidef.nonneg
  have hR_unit : IsUnit R := isUnit_sqrt_of_posDef_real hK
  have hR_det : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR_unit
  have hR_inv_inj : Function.Injective R⁻¹.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((R⁻¹).isUnit_iff_isUnit_det.mpr (by rw [Matrix.det_nonsing_inv]; exact hR_det.ringInverse))
  have hw₁_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0; simp at this
  have hw₂_ne : (![-(1 + η / 2), 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 1; simp at this
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hw₁_ne (hR_inv_inj (h0.trans (Matrix.mulVec_zero R⁻¹).symm))
  have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ hw₂_ne (hR_inv_inj (h0.trans (Matrix.mulVec_zero R⁻¹).symm))
  have hKA_eq : A.symmGaussSeidelPrecond * A = 1 - A.symmetricGaussSeidelMatrix := by
    rw [Matrix.symmetricGaussSeidelMatrix_eq_symmGaussSeidelErrorMatrix
      (cutCellStiffness2x2_diag_ne_zero hη), Matrix.symmGaussSeidelErrorMatrix_def, sub_sub_cancel]
  have hP_conj : ∀ (w : Fin 2 → ℝ) (μ : ℝ),
      (A.symmGaussSeidelPrecond * A) *ᵥ w = μ • w → P *ᵥ (R⁻¹ *ᵥ w) = μ • (R⁻¹ *ᵥ w) := by
    intro w μ hKAw
    have h1 : P *ᵥ (R⁻¹ *ᵥ w) = R *ᵥ (A *ᵥ w) := by
      dsimp only [P, R]
      rw [pcgPrecondMatrix_def, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (CFC.sqrt A.symmGaussSeidelPrecond * A) _ _,
        Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hKA_mul : R⁻¹ *ᵥ ((A.symmGaussSeidelPrecond * A) *ᵥ w) = R *ᵥ (A *ᵥ w) := by
      rw [← hR_sq, Matrix.mul_assoc R R A, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc R⁻¹ R (R * A), Matrix.nonsing_inv_mul R hR_det, Matrix.one_mul,
        Matrix.mulVec_mulVec]
    rw [h1, ← hKA_mul, hKAw, Matrix.mulVec_smul]
  have hGw₁ : A.symmetricGaussSeidelMatrix *ᵥ ![1, 0] = 0 := by
    rw [symmetricGaussSeidelMatrix_cutCellStiffness2x2 hη]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hGw₂ : A.symmetricGaussSeidelMatrix *ᵥ ![-(1 + η / 2), 1] =
      cutCellGSRatio η • ![-(1 + η / 2), 1] := by
    rw [symmetricGaussSeidelMatrix_cutCellStiffness2x2 hη]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hKAw₁ : (A.symmGaussSeidelPrecond * A) *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] := by
    rw [hKA_eq, Matrix.sub_mulVec, Matrix.one_mulVec, hGw₁, sub_zero, one_smul]
  have hKAw₂ : (A.symmGaussSeidelPrecond * A) *ᵥ ![-(1 + η / 2), 1] =
      (1 - cutCellGSRatio η) • ![-(1 + η / 2), 1] := by
    rw [hKA_eq, Matrix.sub_mulVec, Matrix.one_mulVec, hGw₂, sub_smul, one_smul]
  exact ⟨hv₁_ne, hv₂_ne, hP_conj _ 1 hKAw₁, hP_conj _ (1 - cutCellGSRatio η) hKAw₂⟩

/-- **Remark 1 (failure of Symmetric Gauss–Seidel preconditioning)**: for `η > 0`, the
SGS-preconditioned system `pcgPrecondMatrix A A.symmGaussSeidelPrecond` on `cutCellStiffness2x2 η`
has exact condition number `12 * η^(-2) + 12 * η^(-1) + 4 ≥ 12 * η^(-2)`. -/
theorem spectralCond_sgs_cutCellStiffness2x2 {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    let hP := posDef_pcgPrecondMatrix (posDef_cutCellStiffness2x2 hη : A.PosDef)
      (posDef_symmGaussSeidelPrecond_cutCellStiffness2x2 hη : A.symmGaussSeidelPrecond.PosDef)
    hP.spectralCond = 12 * η ^ (-2 : ℝ) + 12 * η ^ (-1 : ℝ) + 4 ∧
      12 * η ^ (-2 : ℝ) ≤ hP.spectralCond := by
  intro A hP
  let K := A.symmGaussSeidelPrecond
  let P := pcgPrecondMatrix A K
  let R := CFC.sqrt K
  let v₁ : Fin 2 → ℝ := R⁻¹ *ᵥ ![1, 0]
  let v₂ : Fin 2 → ℝ := R⁻¹ *ᵥ ![-(1 + η / 2), 1]
  obtain ⟨hv₁_ne, hv₂_ne, hPv₁, hPv₂⟩ := eigenvectors_pcg_sgs_cutCellStiffness2x2 hη
  change v₁ ≠ 0 at hv₁_ne
  change v₂ ≠ 0 at hv₂_ne
  change P *ᵥ v₁ = (1 : ℝ) • v₁ at hPv₁
  change P *ᵥ v₂ = (1 - cutCellGSRatio η) • v₂ at hPv₂
  have hK : K.PosDef := posDef_symmGaussSeidelPrecond_cutCellStiffness2x2 hη
  have hR_det : IsUnit R.det := R.isUnit_iff_isUnit_det.mp (isUnit_sqrt_of_posDef_real hK)
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hv₁₂_orth : dotProduct v₁ v₂ = 0 := by
    have hcomm : dotProduct v₁ (P *ᵥ v₂) = dotProduct v₂ (P *ᵥ v₁) :=
      hPsymm.dotProduct_mulVec_comm
    rw [hPv₁, hPv₂, one_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm v₂ v₁] at hcomm
    have hr_ne : cutCellGSRatio η ≠ 0 := (cutCellGSRatio_pos hη).ne'
    have hdiff : cutCellGSRatio η * dotProduct v₁ v₂ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hr_ne
  have hspan : ∀ x : Fin 2 → ℝ, ∃ a b : ℝ, x = a • v₁ + b • v₂ := fun x ↦ by
    let w := R *ᵥ x
    refine ⟨w 0 + (1 + η / 2) * w 1, w 1, ?_⟩
    have hwx : x = R⁻¹ *ᵥ w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR_det, Matrix.one_mulVec]
    have hw_eq : w = (w 0 + (1 + η / 2) * w 1) • (![1, 0] : Fin 2 → ℝ) +
        w 1 • (![-(1 + η / 2), 1] : Fin 2 → ℝ) := by
      ext i; fin_cases i <;> simp; ring
    calc x = R⁻¹ *ᵥ w := hwx
      _ = (w 0 + (1 + η / 2) * w 1) • v₁ + w 1 • v₂ := by
          nth_rw 1 [hw_eq]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hray_bounds : ∀ x : Fin 2 → ℝ,
      (1 - cutCellGSRatio η) * dotProduct x x ≤ dotProduct x (P *ᵥ x) ∧
        dotProduct x (P *ᵥ x) ≤ 1 * dotProduct x x := fun x ↦ by
    obtain ⟨a, b, rfl⟩ := hspan x
    have hv₂₁_orth : dotProduct v₂ v₁ = 0 := by rw [dotProduct_comm, hv₁₂_orth]
    have hnorm : dotProduct (a • v₁ + b • v₂) (a • v₁ + b • v₂) =
        a ^ 2 * dotProduct v₁ v₁ + b ^ 2 * dotProduct v₂ v₂ := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₁₂_orth, hv₂₁_orth]
      ring
    have hquad : dotProduct (a • v₁ + b • v₂) (P *ᵥ (a • v₁ + b • v₂)) =
        a ^ 2 * dotProduct v₁ v₁ +
          (1 - cutCellGSRatio η) * (b ^ 2 * dotProduct v₂ v₂) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hPv₁, hPv₂, one_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hv₁₂_orth, hv₂₁_orth]
      ring
    have hv₁_nn : 0 ≤ dotProduct v₁ v₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hv₂_nn : 0 ≤ dotProduct v₂ v₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hn₁ : 0 ≤ a ^ 2 * dotProduct v₁ v₁ := mul_nonneg (sq_nonneg a) hv₁_nn
    have hn₂ : 0 ≤ b ^ 2 * dotProduct v₂ v₂ := mul_nonneg (sq_nonneg b) hv₂_nn
    have hlt1 : 1 - cutCellGSRatio η ≤ 1 := by linarith [cutCellGSRatio_pos hη]
    rw [hnorm, hquad]
    constructor
    · nlinarith
    · nlinarith
  have hmax_eq : hPsymm.maxEigenvalue = 1 := le_antisymm
    (hPsymm.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ (hray_bounds x).2)
    (hPsymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv₁_ne hPv₁).2
  have hmin_eq : hPsymm.minEigenvalue = 1 - cutCellGSRatio η := le_antisymm
    (hPsymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv₂_ne hPv₂).1
    (hPsymm.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ (hray_bounds x).1)
  have hcond_eq : hP.spectralCond = 12 * η ^ (-2 : ℝ) + 12 * η ^ (-1 : ℝ) + 4 := by
    rw [Matrix.PosDef.spectralCond_def, hmax_eq, hmin_eq, one_sub_cutCellGSRatio_eq]
    have hη_neg2 : η ^ (-2 : ℝ) = (η ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη.le, Real.rpow_natCast]
    have hη_neg1 : η ^ (-1 : ℝ) = η⁻¹ := Real.rpow_neg_one η
    rw [hη_neg2, hη_neg1]
    field_simp [hη.ne']; ring
  refine ⟨hcond_eq, ?_⟩
  have h1 : 0 ≤ 12 * η ^ (-1 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hη.le _)
  linarith [hcond_eq]

/-- **Remark 1 full separation**: on `cutCellStiffness2x2 η` (`η > 0`), Jacobi diagonal scaling
and Symmetric Gauss–Seidel both suffer `Ω(η^(-2))` spectral conditioning blowup
(`12 * η^(-2) ≤ κ`), whereas single-block Additive Schwarz achieves `κ = 1`. -/
theorem remark1_gs_sgs_vs_schwarz_separation {η : ℝ} (hη : 0 < η) :
    let A := cutCellStiffness2x2 η
    let ℬ : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    have hA : A.PosDef := posDef_cutCellStiffness2x2 hη
    have hcov : ∀ i : Fin 2, ∃ b : Fin 1, i ∈ ℬ b := fun _ ↦ ⟨0, Finset.mem_univ _⟩
    12 * η ^ (-2 : ℝ) ≤ (posDef_cutCellJacobiScaled hη).spectralCond ∧
      12 * η ^ (-2 : ℝ) ≤ (posDef_pcgPrecondMatrix hA
        (posDef_symmGaussSeidelPrecond_cutCellStiffness2x2 hη)).spectralCond ∧
      (posDef_pcgPrecondMatrix hA (posDef_blockSchwarzPrecond hA hcov)).spectralCond = 1 :=
  ⟨spectralCond_cutCellJacobiScaled_ge hη, (spectralCond_sgs_cutCellStiffness2x2 hη).2,
    (cutCell_singleBlock_schwarz_eq_one hη).2⟩

end PreconditionedConditioning

end Papers.arxiv_1809_00828
