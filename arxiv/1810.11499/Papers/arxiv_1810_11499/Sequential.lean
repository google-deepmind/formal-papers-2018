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

public import Papers.arxiv_1810_11499.SequentialConditioning

import PaperLib.Analysis.Matrix.OstrowskiCongruence
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Gaussian Sequential Data: Online Theorem 1 and Repaired Two-Pass Theorem 2

Formalization of the online and two-pass fundamental limits for sequential Gaussian data
(`problem_setting.tex:48-99`, Figure `StreamAliceBob.pdf`, and `results_sequantioal.tex:19-94`) of
Farajiparvar, Beirami, and Nokleby, *Information Bottleneck Methods for Distributed Learning*
(`arXiv:1810.11499v1`), proved under standard Lean axioms. The comprehensive sequential formulation
and greedy suboptimality witness appear in `SequentialComprehensive`, and iterative Algorithms 1–2
appear in `SequentialAlgorithms`.

## Main declarations

- **One-dimensional evaluation helpers**: `seqFin1_eq_smul_one`, `seqFin1_smul_one_inv`,
  `seqFin1_posDef_iff`, `seqFin1_gaussianLinearRate`, `seqFin1_gaussianIBEigenvalue_eq`,
  `seqFin1_gaussianIBOptProj_sq`, `seqFin1_sum_sq_optProj`.
- **Unified spectral separation**: `posDef_seqCondMeanCov_sub_condTestCov`.
- **Online IB (Theorem 1)**: `posDef_seqOnlineCondCov_sub_condTestCov`, `seqOnlineCondCov`,
  `seqOnlineCondTestCov`, `seqOnlineRate`, `seqOnlineRelInfo`, `seqOnlineObjective`,
  `seqOnlineOptProj`, `seqOnlineObjective_optProj_le`, `seqOnlineOptProj_eigenEquation`,
  `seqOnlineOptProj_row_eq_zero_iff`, `rank_seqOnlineOptProj`, `seqOnlineRate_optProj`,
  `seqOnlineRelInfo_optProj`.
- **Repaired Two-Pass IB (Theorem 2)**: `seqTwoPassCondCov`, `seqTwoPassCondTestCov`,
  `seqTwoPassRate`, `seqTwoPassRelInfo`, `seqTwoPassObjective`,
  `posDef_seqTwoPassCondCov_sub_condTestCov`, `seqTwoPassOptProj`,
  `seqTwoPassObjective_optProj_le`, `seqTwoPassOptProj_eigenEquation`,
  `seqTwoPassOptProj_row_eq_zero_iff`, `rank_seqTwoPassOptProj`, `seqTwoPassRate_optProj`,
  `seqTwoPassRelInfo_optProj`, `posDef_seqTwoPassCondCov_sub_condTestCov_finTwo`,
  `exists_counterexample_seq_theorem2_literal`,
  `exists_nonDiagonal_finTwo_threeRound_twoPass_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped BigOperators Matrix MatrixOrder Kronecker

/-! ### Private Matrix Helpers -/

section PrivateHelpers

private lemma isHermitian_transpose_eq {m : Type*} {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    Mᵀ = M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq

private lemma posDef_mul_transpose_add_one {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    {S : Matrix m m ℝ} (hS : S.PosSemidef) (A : Matrix n m ℝ) : (A * S * Aᵀ + 1).PosDef := by
  let _ := Fintype.ofFinite n; rw [add_comm]
  exact Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same A)

private lemma posDef_conj_of_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {K D : Matrix m m ℝ} (hK : K.det ≠ 0) (hD : D.PosDef) : (K * D * Kᵀ).PosDef := by
  have hu := isUnit_iff_ne_zero.mpr hK
  have hinj : Function.Injective (fun v : m → ℝ ↦ v ᵥ* K) := fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv K hu] using
      congrArg (fun w ↦ w ᵥ* K⁻¹) hxy
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same hinj

end PrivateHelpers

/-! ### 1. One-Dimensional (`Fin 1`) Gaussian IB Evaluation Helpers -/

section Fin1Helpers

theorem seqFin1_eq_smul_one {M : Matrix (Fin 1) (Fin 1) ℝ} {c : ℝ} (h : M 0 0 = c) :
    M = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [h]

theorem seqFin1_smul_one_inv (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  by_cases hc : c = 0
  · subst hc; simp
  · exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.one_mul])

theorem seqFin1_posDef_iff (M : Matrix (Fin 1) (Fin 1) ℝ) : M.PosDef ↔ 0 < M 0 0 := by
  refine ⟨fun h ↦ h.diag_pos, fun hpos ↦ ?_⟩
  rw [seqFin1_eq_smul_one (M := M) rfl]; exact Matrix.PosDef.one.smul hpos

theorem seqFin1_gaussianLinearRate {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (u : ℝ)
    (A : Matrix κ' (Fin 1) ℝ) :
    gaussianLinearRate (u • (1 : Matrix (Fin 1) (Fin 1) ℝ)) A =
      2⁻¹ * Real.log (1 + u * ∑ r : κ', (A r 0) ^ 2) := by
  rw [gaussianLinearRate_eq_det_transpose_mul]
  have hmat : (1 : Matrix (Fin 1) (Fin 1) ℝ) + Aᵀ * A * (u • 1) =
      (1 + u * ∑ r : κ', (A r 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, sq]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]

theorem seqFin1_gaussianIBEigenvalue_eq {covU covUY : Matrix (Fin 1) (Fin 1) ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) (i : Fin (Fintype.card (Fin 1))) :
    gaussianIBEigenvalues hU hUY i = covUY 0 0 / covU 0 0 := by
  have hu : 0 < covU 0 0 := hU.diag_pos
  set S : Matrix (Fin 1) (Fin 1) ℝ := Real.sqrt (covU 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)
  have hSS : S * S = covU := by
    rw [show S * S = (Real.sqrt (covU 0 0) * Real.sqrt (covU 0 0)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) by simp [S, smul_smul],
      Real.mul_self_sqrt hu.le, ← seqFin1_eq_smul_one (M := covU) rfl]
  have hsqrt : CFC.sqrt covU = S :=
    (CFC.sqrt_eq_iff covU S hU.posSemidef.nonneg hS_psd.nonneg).mpr hSS
  have hsym : gaussianIBSymMatrix covU covUY =
      Matrix.diagonal (fun _ : Fin 1 ↦ covUY 0 0 / covU 0 0) := by
    rw [gaussianIBSymMatrix_def, hsqrt, seqFin1_smul_one_inv,
      seqFin1_eq_smul_one (M := covUY) rfl, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_assoc,
      mul_left_comm (Real.sqrt (covU 0 0))⁻¹ (covUY 0 0), ← mul_inv, Real.mul_self_sqrt hu.le,
      ← div_eq_mul_inv]
    ext a b; fin_cases a; fin_cases b; simp
  let hM : (gaussianIBSymMatrix covU covUY).IsHermitian :=
    (posDef_gaussianIBSymMatrix hU hUY).isHermitian
  have hD : (Matrix.diagonal fun _ : Fin 1 ↦ covUY 0 0 / covU 0 0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]
  have hmono : Monotone (fun _ : Fin 1 ↦ covUY 0 0 / covU 0 0) := fun _ _ _ ↦ le_rfl
  rw [gaussianIBEigenvalues_def, congrFun (hM.eigenvaluesInc_congr hsym hD) i,
    hD.eigenvaluesInc_diagonal hmono i]

theorem seqFin1_gaussianIBOptProj_sq {covU covUY : Matrix (Fin 1) (Fin 1) ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) (β : ℝ) :
    let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
    let lam := covUY 0 0 / covU 0 0
    (gaussianIBOptProj hU hUY β i0 0) ^ 2 =
      (if 1 < β * (1 - lam) then (β * (1 - lam) - 1) / lam else 0) / covU 0 0 := by
  intro i0 lam
  have hu : 0 < covU 0 0 := hU.diag_pos
  have huy : 0 < covUY 0 0 := hUY.diag_pos
  have hlam_pos : 0 < lam := div_pos huy hu
  have hq := gaussianIBLeftEigenmatrix_row_quadForm hU hUY i0
  have hvsq : (gaussianIBLeftEigenmatrix hU hUY i0 0) ^ 2 = (covU 0 0)⁻¹ := by
    have hq1 : gaussianIBLeftEigenmatrix hU hUY i0 0 *
        (covU 0 0 * gaussianIBLeftEigenmatrix hU hUY i0 0) = 1 := by
      simpa [dotProduct, Matrix.mulVec] using hq
    exact eq_inv_of_mul_eq_one_right (by linarith)
  rw [gaussianIBOptProj_apply, seqFin1_gaussianIBEigenvalue_eq hU hUY i0, mul_pow, hvsq,
    ← div_eq_mul_inv]
  congr 1; dsimp only [lam]
  rw [gaussianIBScale_def]; split_ifs with hact
  · rw [mul_one, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hact.le) hlam_pos.le)]
  · simp

theorem seqFin1_sum_sq_optProj {covU covUY : Matrix (Fin 1) (Fin 1) ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) (β : ℝ) :
    let lam := covUY 0 0 / covU 0 0
    ∑ r : Fin (Fintype.card (Fin 1)), (gaussianIBOptProj hU hUY β r 0) ^ 2 =
      (if 1 < β * (1 - lam) then (β * (1 - lam) - 1) / lam else 0) / covU 0 0 := by
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  rw [Finset.sum_eq_single i0
    (fun r _ hr ↦ absurd (Fin.ext (by have := r.2; omega)) hr)
    (fun h ↦ absurd (Finset.mem_univ i0) h)]
  exact seqFin1_gaussianIBOptProj_sq hU hUY β

end Fin1Helpers

/-! ### 1b. Unconditional Spectral Separation for Arbitrary Conditioned Subsets -/

section SpectralSeparation

private lemma fin_prefix_inv_sum {K : ℕ} (p : Fin K) :
    (∑ i : Fin K, if i ≤ p then ((p.1 + 1 : ℕ) : ℝ)⁻¹ else 0) = 1 := by
  have himg : (Finset.univ.filter fun i : Fin K ↦ i ≤ p) =
      Finset.image (fun j : Fin (p.1 + 1) ↦ ⟨j.1, lt_of_lt_of_le j.2 p.2⟩) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.le_def]
    exact ⟨fun hi ↦ ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.lt_succ_iff.mp j.2⟩
  have hinj : Function.Injective (fun j : Fin (p.1 + 1) ↦
      (⟨j.1, lt_of_lt_of_le j.2 p.2⟩ : Fin K)) := fun _ _ hj ↦
    Fin.ext (Fin.mk.inj hj)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, himg,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p.1))

private lemma fin_prefix_inv_mul_sum {K : ℕ} (p q : Fin K) :
    (∑ i : Fin K, (if i ≤ p then ((p.1 + 1 : ℕ) : ℝ)⁻¹ else 0) *
        (if i ≤ q then ((q.1 + 1 : ℕ) : ℝ)⁻¹ else 0)) =
      ((max p.1 q.1 + 1 : ℕ) : ℝ)⁻¹ := by
  rcases le_total p q with hpq | hqp
  · have hpq' : p.1 ≤ q.1 := hpq
    simp only [max_eq_right hpq']
    have hsub : ∀ i : Fin K,
        (if i ≤ p then ((p.1 + 1 : ℕ) : ℝ)⁻¹ else 0) *
          (if i ≤ q then ((q.1 + 1 : ℕ) : ℝ)⁻¹ else 0) =
        (if i ≤ p then ((p.1 + 1 : ℕ) : ℝ)⁻¹ else 0) * ((q.1 + 1 : ℕ) : ℝ)⁻¹ := fun i ↦ by
      by_cases hp : i ≤ p <;> by_cases hq : i ≤ q
      · simp [hp, hq]
      · exact absurd (hp.trans hpq) hq
      · simp [hp, hq]
      · simp [hp, hq]
    simp_rw [hsub]; rw [← Finset.sum_mul, fin_prefix_inv_sum p, one_mul]
  · have hqp' : q.1 ≤ p.1 := hqp
    simp only [max_eq_left hqp']
    have hsub : ∀ i : Fin K,
        (if i ≤ p then ((p.1 + 1 : ℕ) : ℝ)⁻¹ else 0) *
          (if i ≤ q then ((q.1 + 1 : ℕ) : ℝ)⁻¹ else 0) =
        ((p.1 + 1 : ℕ) : ℝ)⁻¹ * (if i ≤ q then ((q.1 + 1 : ℕ) : ℝ)⁻¹ else 0) := fun i ↦ by
      by_cases hp : i ≤ p <;> by_cases hq : i ≤ q
      · simp [hp, hq]
      · simp [hp, hq]
      · exact absurd (hq.trans hqp) hp
      · simp [hp, hq]
    simp_rw [hsub]; rw [← Finset.mul_sum, fin_prefix_inv_sum q, mul_one]

private def prefixSampleKernel {ι κ S : Type*} [Fintype ι] {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) (Wx : Matrix ι ι ℝ) :
    Matrix (S × κ) (Fin K × ι) ℝ :=
  Matrix.of fun (s, r) (i, a) ↦
    if i ≤ sel s then (((sel s).1 + 1 : ℕ) : ℝ)⁻¹ * (A (sel s) * Wx) r a else 0

private def prefixTargetRow {ι : Type*} (K : ℕ) (l : Fin K) (Wx : Matrix ι ι ℝ) :
    Matrix ι (Fin K × ι) ℝ :=
  Matrix.of fun a (i, b) ↦ if i ≤ l then ((l.1 + 1 : ℕ) : ℝ)⁻¹ * Wx a b else 0

private def prefixInvCol {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ) (Wx : Matrix ι ι ℝ) :
    Matrix (Fin K × ι) ι ℝ :=
  Matrix.of fun (_, b) c ↦ Wx⁻¹ b c

private def prefixSelEncoder {ι κ S : Type*} {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) : Matrix (S × κ) ι ℝ :=
  Matrix.of fun (s, r) a ↦ A (sel s) r a

private lemma det_prefix_ridge_ne_zero {ι κ S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype S] {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) {Wx : Matrix ι ι ℝ} (huWx : IsUnit Wx.det) :
    let U_S := prefixSampleKernel A sel Wx
    let L_l := prefixTargetRow K l Wx
    let J_1 := prefixInvCol K Wx
    let Q : Matrix (Fin K × ι) (Fin K × ι) ℝ := 1 + U_Sᵀ * U_S
    (L_l * Q⁻¹ * J_1).det ≠ 0 := by
  classical
  intro U_S L_l J_1 Q hdet
  have hQ_pd : Q.PosDef := Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_one] using Matrix.PosDef.one.posSemidef.mul_mul_conjTranspose_same U_Sᵀ)
  have huQ := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  obtain ⟨x, hx0, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hx0
  let y : Fin K × ι → ℝ := Q⁻¹ *ᵥ (J_1 *ᵥ x)
  have hQy : Q *ᵥ y = J_1 *ᵥ x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huQ, Matrix.one_mulVec]
  have hLy : L_l *ᵥ y = 0 := by
    simpa only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hmul0
  have hsum_y : ∀ b : ι, (∑ i : Fin K, if i ≤ l then y (i, b) else 0) = 0 := by
    have hW0 : Wx *ᵥ (fun b ↦ ∑ i : Fin K, if i ≤ l then y (i, b) else 0) = 0 := by
      ext a
      have hLa := congrFun hLy a
      simp only [Matrix.mulVec, dotProduct, L_l, prefixTargetRow, Matrix.of_apply, Pi.zero_apply,
        Fintype.sum_prod_type] at hLa ⊢
      have hl_nz : ((l.1 + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l.1)
      have hLHS : ∑ b : ι, Wx a b * ∑ i : Fin K, (if i ≤ l then y (i, b) else 0) =
          ((l.1 + 1 : ℕ) : ℝ) * ∑ i : Fin K, ∑ b : ι,
            (if i ≤ l then ((l.1 + 1 : ℕ) : ℝ)⁻¹ * Wx a b else 0) * y (i, b) := by
        calc ∑ b : ι, Wx a b * ∑ i : Fin K, (if i ≤ l then y (i, b) else 0)
            = ∑ b : ι, ∑ i : Fin K, Wx a b * (if i ≤ l then y (i, b) else 0) :=
              Finset.sum_congr rfl fun b _ ↦ Finset.mul_sum _ _ _
          _ = ∑ i : Fin K, ∑ b : ι, Wx a b * (if i ≤ l then y (i, b) else 0) :=
              Finset.sum_comm
          _ = ((l.1 + 1 : ℕ) : ℝ) * ∑ i : Fin K, ∑ b : ι,
                (if i ≤ l then ((l.1 + 1 : ℕ) : ℝ)⁻¹ * Wx a b else 0) * y (i, b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases hi : i ≤ l
              · simp only [hi, ↓reduceIte]
                rw [← mul_assoc (((l.1 + 1 : ℕ) : ℝ)), ← mul_assoc (((l.1 + 1 : ℕ) : ℝ)),
                  mul_inv_cancel₀ hl_nz, one_mul]
              · simp only [hi, ↓reduceIte, mul_zero, zero_mul]
      rw [hLHS, hLa, mul_zero]
    have h0 := congrArg (fun v ↦ Wx⁻¹ *ᵥ v) hW0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huWx, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h0
    exact congrFun h0
  let yLe : Fin K × ι → ℝ := fun (i, a) ↦ if i ≤ l then y (i, a) else 0
  have hdot_rhs : yLe ⬝ᵥ (J_1 *ᵥ x) = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hJ : ∀ i : Fin K, (J_1 *ᵥ x) (i, b) = (J_1 *ᵥ x) (l, b) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, J_1, prefixInvCol, Matrix.of_apply]
    calc ∑ i : Fin K, yLe (i, b) * (J_1 *ᵥ x) (i, b)
        = (∑ i : Fin K, if i ≤ l then y (i, b) else 0) * (J_1 *ᵥ x) (l, b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hJ i]
      _ = 0 := by rw [hsum_y b, zero_mul]
  have hUy_le : ∀ s r, (U_S *ᵥ yLe) (s, r) =
      if sel s ≤ l then (U_S *ᵥ y) (s, r) else 0 := fun s r ↦ by
    simp only [Matrix.mulVec, dotProduct, U_S, prefixSampleKernel, Matrix.of_apply,
      Fintype.sum_prod_type, yLe]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hi : i ≤ sel s
      · simp [hi, hi.trans hs]
      · simp [hi]
    · have hgt : l < sel s := lt_of_not_ge hs
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hfac : ∀ i : Fin K,
          (if i ≤ sel s then (((sel s).1 + 1 : ℕ) : ℝ)⁻¹ * (A (sel s) * Wx) r b else 0) *
            (if i ≤ l then y (i, b) else 0) =
          ((((sel s).1 + 1 : ℕ) : ℝ)⁻¹ * (A (sel s) * Wx) r b) *
            (if i ≤ l then y (i, b) else 0) := fun i ↦ by
        by_cases hi : i ≤ l
        · simp [hi, hi.trans hgt.le]
        · simp [hi]
      simp_rw [hfac, ← Finset.mul_sum, hsum_y b, mul_zero]
  have hdot_lhs : yLe ⬝ᵥ (Q *ᵥ y) =
      (∑ i : Fin K, ∑ a : ι, (yLe (i, a)) ^ 2) +
        ∑ s : S, ∑ r : κ, if sel s ≤ l then ((U_S *ᵥ y) (s, r)) ^ 2 else 0 := by
    have hQmul : Q *ᵥ y = y + U_Sᵀ *ᵥ (U_S *ᵥ y) := by
      dsimp only [Q]; rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rw [hQmul, dotProduct_add, Matrix.dotProduct_mulVec yLe U_Sᵀ, Matrix.vecMul_transpose]
    congr 1
    · rw [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [yLe]; split_ifs <;> ring
    · rw [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hUy_le s r]; split_ifs <;> ring
  have hsum_zero : (∑ i : Fin K, ∑ a : ι, (yLe (i, a)) ^ 2) +
      (∑ s : S, ∑ r : κ, if sel s ≤ l then ((U_S *ᵥ y) (s, r)) ^ 2 else 0) = 0 := by
    rw [← hdot_lhs, hQy, hdot_rhs]
  have hnn1 : 0 ≤ ∑ i : Fin K, ∑ a : ι, (yLe (i, a)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ s : S, ∑ r : κ, if sel s ≤ l then ((U_S *ᵥ y) (s, r)) ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hzero1 : (∑ i : Fin K, ∑ a : ι, (yLe (i, a)) ^ 2) = 0 := by linarith
  have hy_le : ∀ i : Fin K, i ≤ l → ∀ a : ι, y (i, a) = 0 := fun i hi a ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero1 i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h1 a
      (Finset.mem_univ a)
    simp only [yLe, hi, ↓reduceIte] at h2
    exact sq_eq_zero_iff.mp h2
  have hrow_eq : ∀ (j : Fin K) (a : ι),
      y (j, a) + (U_Sᵀ *ᵥ (U_S *ᵥ y)) (j, a) = (J_1 *ᵥ x) (j, a) := fun j a ↦ by
    have hQmul : Q *ᵥ y = y + U_Sᵀ *ᵥ (U_S *ᵥ y) := by
      dsimp only [Q]; rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have h := congrFun hQy (j, a)
    rw [hQmul, Pi.add_apply] at h; exact h
  have hrow_l : ∀ a : ι, (U_Sᵀ *ᵥ (U_S *ᵥ y)) (l, a) = (J_1 *ᵥ x) (l, a) := fun a ↦ by
    have h := hrow_eq l a
    rw [hy_le l le_rfl a, zero_add] at h; exact h
  have hy_all : ∀ n : ℕ, ∀ j : Fin K, j.1 = n → ∀ a : ι, y (j, a) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hj a
      by_cases hjl : j ≤ l
      · exact hy_le j hjl a
      · have hlj : l < j := lt_of_not_ge hjl
        have hUy_lt : ∀ s : S, sel s < j → ∀ r : κ, (U_S *ᵥ y) (s, r) = 0 := fun s hs r ↦ by
          simp only [Matrix.mulVec, dotProduct, U_S, prefixSampleKernel, Matrix.of_apply,
            Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hi
          · have hilt : i.1 < n := hj ▸ (hi.trans_lt hs)
            rw [ih i.1 hilt i rfl b, mul_zero]
          · rw [zero_mul]
        have hUT_eq : (U_Sᵀ *ᵥ (U_S *ᵥ y)) (j, a) = (U_Sᵀ *ᵥ (U_S *ᵥ y)) (l, a) := by
          let v : S × κ → ℝ := U_S *ᵥ y
          change (U_Sᵀ *ᵥ v) (j, a) = (U_Sᵀ *ᵥ v) (l, a)
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U_S, prefixSampleKernel,
            Matrix.of_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hjs : j ≤ sel s
          · simp only [hjs, hlj.le.trans hjs, ↓reduceIte]
          · have hsj : sel s < j := lt_of_not_ge hjs
            have hv0 : v (s, r) = 0 := hUy_lt s hsj r
            rw [hv0, mul_zero, mul_zero]
        have hJ : (J_1 *ᵥ x) (j, a) = (J_1 *ᵥ x) (l, a) := by
          simp only [Matrix.mulVec, dotProduct, J_1, prefixInvCol, Matrix.of_apply]
        have h1 := hrow_eq j a
        rw [hUT_eq, hJ, hrow_l a] at h1
        linarith
  have hy_zero : y = 0 := funext fun (j, a) ↦ hy_all j.1 j rfl a
  have hJx0 : J_1 *ᵥ x = 0 := by rw [← hQy, hy_zero, Matrix.mulVec_zero]
  have hWx_inv_x : Wx⁻¹ *ᵥ x = 0 := by
    ext a
    have h := congrFun hJx0 (l, a)
    simpa [Matrix.mulVec, dotProduct, J_1, prefixInvCol, Matrix.of_apply] using h
  have h0 := congrArg (fun v ↦ Wx *ᵥ v) hWx_inv_x
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huWx, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h0
  exact h0

private lemma prefixSampleKernel_mul_transpose {ι κ S : Type*} [Fintype ι] {K : ℕ}
    (covX : Matrix ι ι ℝ) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K)
    {Wx : Matrix ι ι ℝ} (hWx_sq : Wx * Wx = covX) (hWx_sym : Wxᵀ = Wx) :
    prefixSampleKernel A sel Wx * (prefixSampleKernel A sel Wx)ᵀ =
      Matrix.of fun (s₁, r₁) (s₂, r₂) ↦
        ((max (sel s₁).1 (sel s₂).1 + 1 : ℕ) : ℝ)⁻¹ *
          (A (sel s₁) * covX * (A (sel s₂))ᵀ) r₁ r₂ := by
  ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  have hcov_entry : (∑ a : ι, (A (sel s₁) * Wx) r₁ a * (A (sel s₂) * Wx) r₂ a) =
      (A (sel s₁) * covX * (A (sel s₂))ᵀ) r₁ r₂ := by
    have h0 : (∑ a : ι, (A (sel s₁) * Wx) r₁ a * (A (sel s₂) * Wx) r₂ a) =
        ((A (sel s₁) * Wx) * (A (sel s₂) * Wx)ᵀ) r₁ r₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hmul : (A (sel s₁) * Wx) * (A (sel s₂) * Wx)ᵀ = A (sel s₁) * covX * (A (sel s₂))ᵀ := by
      rw [Matrix.transpose_mul, hWx_sym, ← Matrix.mul_assoc (A (sel s₁) * Wx),
        Matrix.mul_assoc (A (sel s₁)), hWx_sq]
    rw [h0, hmul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfac : ∀ i : Fin K,
      (∑ a : ι, prefixSampleKernel A sel Wx (s₁, r₁) (i, a) *
        (prefixSampleKernel A sel Wx)ᵀ (i, a) (s₂, r₂)) =
      ((if i ≤ sel s₁ then (((sel s₁).1 + 1 : ℕ) : ℝ)⁻¹ else 0) *
        (if i ≤ sel s₂ then (((sel s₂).1 + 1 : ℕ) : ℝ)⁻¹ else 0)) *
      (∑ a : ι, (A (sel s₁) * Wx) r₁ a * (A (sel s₂) * Wx) r₂ a) := fun i ↦ by
    by_cases h1 : i ≤ sel s₁ <;> by_cases h2 : i ≤ sel s₂
    · simp only [prefixSampleKernel, Matrix.of_apply, Matrix.transpose_apply, h1, h2, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [prefixSampleKernel, h1, h2]
    · simp [prefixSampleKernel, h1, h2]
    · simp [prefixSampleKernel, h1, h2]
  simp_rw [hfac, ← Finset.sum_mul, fin_prefix_inv_mul_sum, hcov_entry, Matrix.of_apply]

private lemma prefixSampleKernel_mul_invCol {ι κ S : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K) {Wx : Matrix ι ι ℝ}
    (huWx : IsUnit Wx.det) :
    prefixSampleKernel A sel Wx * prefixInvCol K Wx = prefixSelEncoder A sel := by
  ext ⟨s, r⟩ c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hWW : (∑ b : ι, (A (sel s) * Wx) r b * Wx⁻¹ b c) = A (sel s) r c := by
    have h1 : A (sel s) * Wx * Wx⁻¹ = A (sel s) := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huWx, Matrix.mul_one]
    simpa [Matrix.mul_apply] using congrFun (congrFun h1 r) c
  have hfac : ∀ i : Fin K,
      (∑ b : ι, prefixSampleKernel A sel Wx (s, r) (i, b) * prefixInvCol K Wx (i, b) c) =
      (if i ≤ sel s then (((sel s).1 + 1 : ℕ) : ℝ)⁻¹ else 0) * A (sel s) r c := fun i ↦ by
    simp only [prefixSampleKernel, prefixInvCol, Matrix.of_apply]
    split_ifs with hi
    · rw [← hWW, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    · simp
  simp_rw [hfac, ← Finset.sum_mul, fin_prefix_inv_sum, one_mul]; rfl

private lemma prefixTargetRow_mul_invCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (l : Fin K) {Wx : Matrix ι ι ℝ} (huWx : IsUnit Wx.det) :
    prefixTargetRow K l Wx * prefixInvCol K Wx = 1 := by
  ext a c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hWW : (∑ b : ι, Wx a b * Wx⁻¹ b c) = (1 : Matrix ι ι ℝ) a c := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv _ huWx) a) c
  have hfac : ∀ i : Fin K,
      (∑ b : ι, prefixTargetRow K l Wx a (i, b) * prefixInvCol K Wx (i, b) c) =
      (if i ≤ l then ((l.1 + 1 : ℕ) : ℝ)⁻¹ else 0) * (1 : Matrix ι ι ℝ) a c := fun i ↦ by
    simp only [prefixTargetRow, prefixInvCol, Matrix.of_apply]
    split_ifs with hi
    · rw [← hWW, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    · simp
  simp_rw [hfac, ← Finset.sum_mul, fin_prefix_inv_sum, one_mul]

private lemma prefixTargetRow_mul_sampleKernel_transpose {ι κ S : Type*} [Fintype ι]
    {K : ℕ} (covX : Matrix ι ι ℝ) (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (sel : S → Fin K)
    {Wx : Matrix ι ι ℝ} (hWx_sq : Wx * Wx = covX) (hWx_sym : Wxᵀ = Wx) :
    prefixTargetRow K l Wx * (prefixSampleKernel A sel Wx)ᵀ =
      Matrix.of fun a (s, r) ↦
        ((max l.1 (sel s).1 + 1 : ℕ) : ℝ)⁻¹ * (covX * (A (sel s))ᵀ) a r := by
  ext a ⟨s, r⟩
  have hcov_entry : (∑ b : ι, Wx a b * (A (sel s) * Wx) r b) = (covX * (A (sel s))ᵀ) a r := by
    have h0 : (∑ b : ι, Wx a b * (A (sel s) * Wx) r b) = (Wx * (A (sel s) * Wx)ᵀ) a r := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hmul : Wx * (A (sel s) * Wx)ᵀ = covX * (A (sel s))ᵀ := by
      rw [Matrix.transpose_mul, hWx_sym, ← Matrix.mul_assoc, hWx_sq]
    rw [h0, hmul]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hfac : ∀ i : Fin K,
      (∑ b : ι, prefixTargetRow K l Wx a (i, b) *
        (prefixSampleKernel A sel Wx)ᵀ (i, b) (s, r)) =
      ((if i ≤ l then ((l.1 + 1 : ℕ) : ℝ)⁻¹ else 0) *
        (if i ≤ sel s then (((sel s).1 + 1 : ℕ) : ℝ)⁻¹ else 0)) *
      (∑ b : ι, Wx a b * (A (sel s) * Wx) r b) := fun i ↦ by
    by_cases h1 : i ≤ l <;> by_cases h2 : i ≤ sel s
    · simp only [prefixTargetRow, prefixSampleKernel, Matrix.of_apply, Matrix.transpose_apply, h1,
        h2, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp [prefixTargetRow, prefixSampleKernel, h1, h2]
    · simp [prefixTargetRow, prefixSampleKernel, h1, h2]
    · simp [prefixTargetRow, prefixSampleKernel, h1, h2]
  simp_rw [hfac, ← Finset.sum_mul, fin_prefix_inv_mul_sum, hcov_entry, Matrix.of_apply]

private lemma opaque_woodbury_kmat_det_ne_zero {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    {covTheta : Matrix α α ℝ} {covS : Matrix β β ℝ} {C_U C_X : Matrix α β ℝ}
    {B_S : Matrix β α ℝ} {U_S : Matrix β γ ℝ} {L_l : Matrix α γ ℝ} {J_1 : Matrix γ α ℝ}
    (hθ : covTheta.PosDef) (hS_pd : covS.PosDef)
    (hS_eq : covS = B_S * covTheta * B_Sᵀ + (U_S * U_Sᵀ + 1))
    (hCX_eq : C_X = covTheta * B_Sᵀ)
    (hCU_eq : C_U = covTheta * B_Sᵀ + L_l * U_Sᵀ)
    (hUJ_eq : U_S * J_1 = B_S)
    (hLJ_eq : L_l * J_1 = 1)
    (hLQL_det : (L_l * (1 + U_Sᵀ * U_S)⁻¹ * J_1).det ≠ 0) :
    (covTheta - C_U * covS⁻¹ * C_Xᵀ).det ≠ 0 := by
  let R_S : Matrix β β ℝ := U_S * U_Sᵀ + 1
  have hR_pd : R_S.PosDef := by
    simpa only [Matrix.mul_one] using
      posDef_mul_transpose_add_one Matrix.PosDef.one.posSemidef U_S
  have huR := isUnit_iff_ne_zero.mpr hR_pd.det_pos.ne'
  have huS := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have huθ := isUnit_iff_ne_zero.mpr hθ.det_pos.ne'
  let P : Matrix α α ℝ := covTheta⁻¹ + B_Sᵀ * R_S⁻¹ * B_S
  have hP_pd : P.PosDef := hθ.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hR_pd.inv.posSemidef.mul_mul_conjTranspose_same B_Sᵀ)
  have huP := isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne'
  let Q : Matrix γ γ ℝ := 1 + U_Sᵀ * U_S
  have hQ_pd : Q.PosDef := Matrix.PosDef.one.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      Matrix.mul_one] using Matrix.PosDef.one.posSemidef.mul_mul_conjTranspose_same U_Sᵀ)
  have huQ := isUnit_iff_ne_zero.mpr hQ_pd.det_pos.ne'
  have hS_inv_C : covS⁻¹ * C_Xᵀ = R_S⁻¹ * B_S * P⁻¹ := by
    have hmul : covS * (R_S⁻¹ * B_S * P⁻¹) = C_Xᵀ := by
      have hθsym := isHermitian_transpose_eq hθ.isHermitian
      have hBθ : B_S * covTheta * P = B_S * (1 + covTheta * (B_Sᵀ * R_S⁻¹ * B_S)) := by
        dsimp only [P]
        rw [Matrix.mul_assoc B_S covTheta, Matrix.mul_add, Matrix.mul_nonsing_inv _ huθ,
          Matrix.mul_assoc]
      have haux : covS * (R_S⁻¹ * B_S) = B_S * covTheta * P := by
        rw [hS_eq, Matrix.add_mul]
        have hR : R_S * (R_S⁻¹ * B_S) = B_S := by
          dsimp only [R_S]
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huR, Matrix.one_mul]
        dsimp only [R_S] at hR
        rw [hR, hBθ]; simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
      rw [← Matrix.mul_assoc, haux, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huP, Matrix.mul_one,
        hCX_eq, Matrix.transpose_mul, Matrix.transpose_transpose, hθsym]
    calc covS⁻¹ * C_Xᵀ = covS⁻¹ * (covS * (R_S⁻¹ * B_S * P⁻¹)) := by rw [hmul]
      _ = R_S⁻¹ * B_S * P⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huS, Matrix.one_mul]
  have hURU : U_Sᵀ * R_S⁻¹ * U_S = 1 - Q⁻¹ := by
    have hQR : Q * U_Sᵀ = U_Sᵀ * R_S := by
      dsimp only [Q, R_S]
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
      abel
    have hinv_eq : U_Sᵀ * R_S⁻¹ = Q⁻¹ * U_Sᵀ := by
      calc U_Sᵀ * R_S⁻¹ = Q⁻¹ * (Q * U_Sᵀ) * R_S⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huQ, Matrix.one_mul]
        _ = Q⁻¹ * (U_Sᵀ * R_S) * R_S⁻¹ := by rw [hQR]
        _ = Q⁻¹ * U_Sᵀ := by
            rw [Matrix.mul_assoc Q⁻¹ (U_Sᵀ * R_S) R_S⁻¹, Matrix.mul_assoc U_Sᵀ R_S R_S⁻¹,
              Matrix.mul_nonsing_inv _ huR, Matrix.mul_one]
    rw [hinv_eq, Matrix.mul_assoc Q⁻¹ U_Sᵀ U_S]
    have hUU : U_Sᵀ * U_S = Q - 1 := by dsimp only [Q]; abel
    rw [hUU, Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ huQ]
  have hK_mul_P : (covTheta - C_U * covS⁻¹ * C_Xᵀ) * P = L_l * Q⁻¹ * J_1 := by
    have hK_eq : covTheta - C_U * covS⁻¹ * C_Xᵀ =
        covTheta - (covTheta * B_Sᵀ + L_l * U_Sᵀ) * (R_S⁻¹ * B_S * P⁻¹) := by
      rw [Matrix.mul_assoc, hS_inv_C, hCU_eq]
    rw [hK_eq, Matrix.sub_mul, Matrix.mul_assoc (covTheta * B_Sᵀ + L_l * U_Sᵀ),
      Matrix.mul_assoc (R_S⁻¹ * B_S) P⁻¹ P, Matrix.nonsing_inv_mul _ huP, Matrix.mul_one]
    have h1 : covTheta * P = 1 + covTheta * B_Sᵀ * R_S⁻¹ * B_S := by
      dsimp only [P]
      rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ huθ]; simp only [Matrix.mul_assoc]
    have h2 : (covTheta * B_Sᵀ + L_l * U_Sᵀ) * (R_S⁻¹ * B_S) =
        covTheta * B_Sᵀ * R_S⁻¹ * B_S + L_l * (1 - Q⁻¹) * J_1 := by
      rw [Matrix.add_mul, ← hUJ_eq]
      congr 1
      · simp only [Matrix.mul_assoc]
      · calc L_l * U_Sᵀ * (R_S⁻¹ * (U_S * J_1))
            = L_l * (U_Sᵀ * R_S⁻¹ * U_S) * J_1 := by simp only [Matrix.mul_assoc]
          _ = L_l * (1 - Q⁻¹) * J_1 := by rw [hURU]
    rw [h1, h2]
    calc 1 + covTheta * B_Sᵀ * R_S⁻¹ * B_S -
          (covTheta * B_Sᵀ * R_S⁻¹ * B_S + L_l * (1 - Q⁻¹) * J_1)
        = 1 - L_l * (1 - Q⁻¹) * J_1 := by abel
      _ = 1 - L_l * J_1 + L_l * Q⁻¹ * J_1 := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; abel
      _ = L_l * Q⁻¹ * J_1 := by rw [hLJ_eq, sub_self, zero_add]
  intro hK0
  apply hLQL_det
  have hd := congrArg Matrix.det hK_mul_P
  rw [Matrix.det_mul, hK0, zero_mul] at hd
  exact hd.symm

/-- Unconditional strict spectral separation `Σ_{X̄_{l+1}|T_S} - Σ_{X̄_{l+1}|X, T_S} ≻ 0` for
any round count `K`, target round `l : Fin K`, encoder family `A`, and conditioned subset
`sel : S → Fin K`. -/
theorem posDef_seqCondMeanCov_sub_condTestCov {ι κ S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype S] [DecidableEq S] {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (sel : S → Fin K) :
    (seqCondMeanCov covTheta covX l A sel -
      seqCondMeanGivenTestSubCov covTheta covX l A sel).PosDef := by
  let _ : Nonempty (Fin K) := ⟨l⟩
  have hD := (posDef_seqTestSubJointCov hθ hx A sel).gaussianCondCov
  rw [seqCondMeanCov_sub_condTestCov_eq hθ hx l A sel]
  let Wx : Matrix ι ι ℝ := CFC.sqrt covX
  have hWx_sq : Wx * Wx = covX := CFC.sqrt_mul_sqrt_self covX hx.posSemidef.nonneg
  have hWx_psd : Wx.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg covX)
  have hWx_sym : Wxᵀ = Wx := isHermitian_transpose_eq hWx_psd.isHermitian
  have hWx_det : Wx.det ≠ 0 := fun h0 ↦ by
    have hd := hx.det_pos
    rw [← hWx_sq, Matrix.det_mul, h0, mul_zero] at hd; exact lt_irrefl 0 hd
  have huWx := isUnit_iff_ne_zero.mpr hWx_det
  have hS_eq : seqSubCov covTheta covX A sel = prefixSelEncoder A sel * covTheta *
      (prefixSelEncoder A sel)ᵀ +
      (prefixSampleKernel A sel Wx * (prefixSampleKernel A sel Wx)ᵀ + 1) := by
    rw [prefixSampleKernel_mul_transpose covX A sel hWx_sq hWx_sym]
    ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
    simp only [seqSubCov_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    have hBθ : (prefixSelEncoder A sel * covTheta * (prefixSelEncoder A sel)ᵀ) (s₁, r₁)
        (s₂, r₂) = (A (sel s₁) * covTheta * (A (sel s₂))ᵀ) r₁ r₂ := by
      simp [prefixSelEncoder, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← add_assoc, add_right_comm, hBθ]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hCX_eq : seqCrossTestSubCov covTheta A sel = covTheta * (prefixSelEncoder A sel)ᵀ := by
    ext a ⟨s, r⟩; simp [seqCrossTestSubCov_apply, Matrix.mul_apply, prefixSelEncoder]
  have hCU_eq : seqCrossMeanSubCov covTheta covX l A sel =
      covTheta * (prefixSelEncoder A sel)ᵀ +
        prefixTargetRow K l Wx * (prefixSampleKernel A sel Wx)ᵀ := by
    rw [prefixTargetRow_mul_sampleKernel_transpose covX l A sel hWx_sq hWx_sym]
    ext a ⟨s, r⟩
    simp only [seqCrossMeanSubCov_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, prefixSelEncoder,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  exact posDef_conj_of_det_ne_zero (opaque_woodbury_kmat_det_ne_zero hθ
    (posDef_seqSubCov hθ hx A sel) hS_eq hCX_eq hCU_eq
    (prefixSampleKernel_mul_invCol A sel huWx)
    (prefixTargetRow_mul_invCol l huWx)
    (det_prefix_ridge_ne_zero l A sel huWx)) hD.inv

end SpectralSeparation

/-! ### 2. Online Sequential IB and Theorem 1 -/

section OnlineSolution

theorem posDef_seqOnlineCondCov_sub_condTestCov {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) :
    (seqCondMeanCov covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc -
      seqCondMeanGivenTestSubCov covTheta covX ⟨m, Nat.lt_succ_self m⟩
        (Fin.snoc A_prev 0) Fin.castSucc).PosDef := by
  exact posDef_seqCondMeanCov_sub_condTestCov hθ hx ⟨m, Nat.lt_succ_self m⟩
    (Fin.snoc A_prev 0) Fin.castSucc

section OnlineDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Online conditional covariance `Σ_{X̄_{m+1} | T^{<m}}` given prior encoders `A_prev`. -/
def seqOnlineCondCov (covTheta covX : Matrix ι ι ℝ) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) :
    Matrix ι ι ℝ :=
  seqCondMeanCov covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc

omit [DecidableEq ι] in
theorem seqOnlineCondCov_def (covTheta covX : Matrix ι ι ℝ) (m : ℕ)
    (A_prev : Fin m → Matrix κ ι ℝ) :
    seqOnlineCondCov covTheta covX m A_prev =
      seqCondMeanCov covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc := by
  dsimp [seqOnlineCondCov]

/-- Online conditional covariance `Σ_{X̄_{m+1} | X, T^{<m}}` given prior encoders `A_prev`. -/
def seqOnlineCondTestCov (covTheta covX : Matrix ι ι ℝ) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) :
    Matrix ι ι ℝ :=
  seqCondMeanGivenTestSubCov covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0)
    Fin.castSucc

theorem seqOnlineCondTestCov_def (covTheta covX : Matrix ι ι ℝ) (m : ℕ)
    (A_prev : Fin m → Matrix κ ι ℝ) :
    seqOnlineCondTestCov covTheta covX m A_prev =
      seqCondMeanGivenTestSubCov covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0)
        Fin.castSucc := by
  dsimp [seqOnlineCondTestCov]

/-- Online compression rate `I(X̄_{m+1}; T_m | T^{<m})`. -/
def seqOnlineRate {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (A_m : Matrix κ' ι ℝ) : ℝ :=
  seqCondRate covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc A_m

theorem seqOnlineRate_def {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ)
    (A_m : Matrix κ' ι ℝ) :
    seqOnlineRate covTheta covX m A_prev A_m =
      seqCondRate covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc A_m := by
  dsimp [seqOnlineRate]

/-- Online relevant information `I(X; T_m | T^{<m})`. -/
def seqOnlineRelInfo {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (A_m : Matrix κ' ι ℝ) : ℝ :=
  seqCondRelInfo covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc A_m

theorem seqOnlineRelInfo_def {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ)
    (A_m : Matrix κ' ι ℝ) :
    seqOnlineRelInfo covTheta covX m A_prev A_m =
      seqCondRelInfo covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc
        A_m := by
  dsimp [seqOnlineRelInfo]

/-- Online conditional IB objective `I(X̄_{m+1}; T_m | T^{<m}) - β I(X; T_m | T^{<m})`. -/
def seqOnlineObjective {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) (A_m : Matrix κ' ι ℝ) : ℝ :=
  seqCondObjective covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc β A_m

theorem seqOnlineObjective_def {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ)
    (A_m : Matrix κ' ι ℝ) :
    seqOnlineObjective covTheta covX m A_prev β A_m =
      seqCondObjective covTheta covX ⟨m, Nat.lt_succ_self m⟩ (Fin.snoc A_prev 0) Fin.castSucc β
        A_m := by
  dsimp [seqOnlineObjective]

end OnlineDefs

section OnlineTheorems

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem posDef_seqOnlineCondCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) :
    (seqOnlineCondCov covTheta covX m A_prev).PosDef := by
  rw [seqOnlineCondCov_def]; exact posDef_seqCondMeanCov hθ hx _ _ _

theorem posDef_seqOnlineCondTestCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) :
    (seqOnlineCondTestCov covTheta covX m A_prev).PosDef := by
  rw [seqOnlineCondTestCov_def]; exact posDef_seqCondMeanGivenTestSubCov hθ hx _ _ _

theorem posDef_seqOnlineCondCov_sub_condTestCov' {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) :
    (seqOnlineCondCov covTheta covX m A_prev -
      seqOnlineCondTestCov covTheta covX m A_prev).PosDef := by
  rw [seqOnlineCondCov_def, seqOnlineCondTestCov_def]
  exact posDef_seqOnlineCondCov_sub_condTestCov hθ hx m A_prev

theorem seqOnlineRate_eq_gaussianLinearRate {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) (m : ℕ)
    (A_prev : Fin m → Matrix κ ι ℝ) (A_m : Matrix κ' ι ℝ) :
    seqOnlineRate covTheta covX m A_prev A_m =
      gaussianLinearRate (seqOnlineCondCov covTheta covX m A_prev) A_m := by
  rw [seqOnlineRate_def, seqOnlineCondCov_def]
  exact seqCondRate_eq_gaussianLinearRate hθ hx _ _ _ _

theorem seqOnlineRelInfo_eq_gaussianLinearRelInfo {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) (m : ℕ)
    (A_prev : Fin m → Matrix κ ι ℝ) (A_m : Matrix κ' ι ℝ) :
    seqOnlineRelInfo covTheta covX m A_prev A_m =
      gaussianLinearRelInfo (seqOnlineCondCov covTheta covX m A_prev)
        (seqOnlineCondTestCov covTheta covX m A_prev) A_m := by
  rw [seqOnlineRelInfo_def, seqOnlineCondCov_def, seqOnlineCondTestCov_def]
  exact seqCondRelInfo_eq_gaussianLinearRelInfo hθ hx _ _ _ _

theorem seqOnlineObjective_eq_gaussianIBObjective {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) (m : ℕ)
    (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) (A_m : Matrix κ' ι ℝ) :
    seqOnlineObjective covTheta covX m A_prev β A_m =
      gaussianIBObjective (seqOnlineCondCov covTheta covX m A_prev)
        (seqOnlineCondTestCov covTheta covX m A_prev) β A_m := by
  rw [seqOnlineObjective_def, seqOnlineCondCov_def, seqOnlineCondTestCov_def]
  exact seqCondObjective_eq_gaussianIBObjective hθ hx _ _ _ _ _

/-- Optimal online projection `A_{m+1}` (Theorem 1). -/
def seqOnlineOptProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) : Matrix (Fin (Fintype.card ι)) ι ℝ :=
  gaussianIBOptProj (posDef_seqOnlineCondCov hθ hx m A_prev)
    (posDef_seqOnlineCondTestCov hθ hx m A_prev) β

theorem seqOnlineOptProj_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) :
    seqOnlineOptProj hθ hx m A_prev β = gaussianIBOptProj (posDef_seqOnlineCondCov hθ hx m A_prev)
      (posDef_seqOnlineCondTestCov hθ hx m A_prev) β := by
  dsimp [seqOnlineOptProj]

/-- Theorem 1 (`results_sequantioal.tex:26-41`): global optimality of `seqOnlineOptProj` across
arbitrary finite output dimensions `κ'` and matrices `A_m : Matrix κ' ι ℝ`. -/
theorem seqOnlineObjective_optProj_le {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) (m : ℕ)
    (A_prev : Fin m → Matrix κ ι ℝ) {β : ℝ} (hβ : 0 < β) (A_m : Matrix κ' ι ℝ) :
    seqOnlineObjective covTheta covX m A_prev β (seqOnlineOptProj hθ hx m A_prev β) ≤
      seqOnlineObjective covTheta covX m A_prev β A_m := by
  rw [seqOnlineObjective_eq_gaussianIBObjective hθ hx,
    seqOnlineObjective_eq_gaussianIBObjective hθ hx, seqOnlineOptProj_def]
  exact gaussianIBObjective_optProj_le (posDef_seqOnlineCondCov hθ hx m A_prev)
    (posDef_seqOnlineCondTestCov hθ hx m A_prev)
    (posDef_seqOnlineCondCov_sub_condTestCov' hθ hx m A_prev).posSemidef hβ A_m

theorem seqOnlineOptProj_eigenEquation {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) {β : ℝ} (hβ : β ≠ 0) :
    let U := seqOnlineCondCov covTheta covX m A_prev
    let U_X := seqOnlineCondTestCov covTheta covX m A_prev
    let A_m := seqOnlineOptProj hθ hx m A_prev β
    ((β - 1) / β) • ((A_m * U_X * A_mᵀ + 1) * (A_m * U * A_mᵀ + 1)⁻¹ * A_m) =
      A_m * (U_X * U⁻¹) := by
  rw [seqOnlineOptProj_def]
  exact gaussianIBOptProj_eigenEquation (posDef_seqOnlineCondCov hθ hx m A_prev)
    (posDef_seqOnlineCondTestCov hθ hx m A_prev) hβ

theorem seqOnlineOptProj_row_eq_zero_iff {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ)
    (i : Fin (Fintype.card ι)) :
    seqOnlineOptProj hθ hx m A_prev β i = 0 ↔
      β ≤ gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqOnlineCondCov hθ hx m A_prev)
        (posDef_seqOnlineCondTestCov hθ hx m A_prev) i) := by
  rw [seqOnlineOptProj_def]
  exact gaussianIBOptProj_row_eq_zero_iff (posDef_seqOnlineCondCov hθ hx m A_prev)
    (posDef_seqOnlineCondTestCov hθ hx m A_prev)
    (gaussianIBEigenvalues_lt_one (posDef_seqOnlineCondCov hθ hx m A_prev)
      (posDef_seqOnlineCondTestCov hθ hx m A_prev)
      (posDef_seqOnlineCondCov_sub_condTestCov' hθ hx m A_prev) i) β

theorem rank_seqOnlineOptProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) :
    (seqOnlineOptProj hθ hx m A_prev β).rank =
      Fintype.card {i : Fin (Fintype.card ι) //
        gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqOnlineCondCov hθ hx m A_prev)
          (posDef_seqOnlineCondTestCov hθ hx m A_prev) i) < β} := by
  rw [seqOnlineOptProj_def]
  exact rank_gaussianIBOptProj (posDef_seqOnlineCondCov hθ hx m A_prev)
    (posDef_seqOnlineCondTestCov hθ hx m A_prev)
    (posDef_seqOnlineCondCov_sub_condTestCov' hθ hx m A_prev) β

theorem seqOnlineRate_optProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) :
    let hU := posDef_seqOnlineCondCov hθ hx m A_prev
    let hUY := posDef_seqOnlineCondTestCov hθ hx m A_prev
    seqOnlineRate covTheta covX m A_prev (seqOnlineOptProj hθ hx m A_prev β) =
      2⁻¹ * ∑ i : Fin (Fintype.card ι) with
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β,
        Real.log ((β - 1) * (1 - gaussianIBEigenvalues hU hUY i) /
          gaussianIBEigenvalues hU hUY i) := by
  rw [seqOnlineRate_eq_gaussianLinearRate hθ hx, seqOnlineOptProj_def]
  exact gaussianLinearRate_optProj _ _ (posDef_seqOnlineCondCov_sub_condTestCov' hθ hx m A_prev) β

theorem seqOnlineRelInfo_optProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (m : ℕ) (A_prev : Fin m → Matrix κ ι ℝ) (β : ℝ) :
    let hU := posDef_seqOnlineCondCov hθ hx m A_prev
    let hUY := posDef_seqOnlineCondTestCov hθ hx m A_prev
    seqOnlineRelInfo covTheta covX m A_prev (seqOnlineOptProj hθ hx m A_prev β) =
      -(2⁻¹ * ∑ i : Fin (Fintype.card ι) with
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β,
        Real.log (gaussianIBEigenvalues hU hUY i * β / (β - 1))) := by
  rw [seqOnlineRelInfo_eq_gaussianLinearRelInfo hθ hx, seqOnlineOptProj_def]
  exact gaussianLinearRelInfo_optProj _ _
    (posDef_seqOnlineCondCov_sub_condTestCov' hθ hx m A_prev) β

end OnlineTheorems

end OnlineSolution

/-! ### 3. Repaired Two-Pass IB (Theorem 2) and Literal Counterexample -/

section TwoPassSolution

section TwoPassDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Two-pass conditional covariance `Σ_{X̄_{l+1} | T^{-l}}` conditioned on all rounds `j ≠ l`. -/
def seqTwoPassCondCov (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  seqCondMeanCov covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K)

omit [DecidableEq ι] in
theorem seqTwoPassCondCov_def (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) : seqTwoPassCondCov covTheta covX l A =
      seqCondMeanCov covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) := by
  dsimp [seqTwoPassCondCov]

/-- Two-pass conditional covariance `Σ_{X̄_{l+1} | X, T^{-l}}` conditioned on `(X, T^{-l})`. -/
def seqTwoPassCondTestCov (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) : Matrix ι ι ℝ :=
  seqCondMeanGivenTestSubCov covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K)

theorem seqTwoPassCondTestCov_def (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) : seqTwoPassCondTestCov covTheta covX l A =
      seqCondMeanGivenTestSubCov covTheta covX l A
        (Subtype.val : {j : Fin K // j ≠ l} → Fin K) := by
  dsimp [seqTwoPassCondTestCov]

/-- Two-pass conditional compression rate `I(X̄_{l+1}; T_l | T^{-l})`. -/
def seqTwoPassRate {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (A_l : Matrix κ' ι ℝ) : ℝ :=
  seqCondRate covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) A_l

theorem seqTwoPassRate_def {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (A_l : Matrix κ' ι ℝ) : seqTwoPassRate covTheta covX l A A_l =
      seqCondRate covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) A_l := by
  dsimp [seqTwoPassRate]

/-- Two-pass conditional relevant information `I(X; T_l | T^{-l})`. -/
def seqTwoPassRelInfo {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (A_l : Matrix κ' ι ℝ) : ℝ :=
  seqCondRelInfo covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) A_l

theorem seqTwoPassRelInfo_def {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (A_l : Matrix κ' ι ℝ) : seqTwoPassRelInfo covTheta covX l A A_l =
      seqCondRelInfo covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) A_l := by
  dsimp [seqTwoPassRelInfo]

/-- Two-pass IB Lagrangian `I(X̄_{l+1}; T_l | T^{-l}) - β I(X; T_l | T^{-l})`. -/
def seqTwoPassObjective {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ) (A_l : Matrix κ' ι ℝ) : ℝ :=
  seqCondObjective covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) β A_l

theorem seqTwoPassObjective_def {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ)
    (A_l : Matrix κ' ι ℝ) : seqTwoPassObjective covTheta covX l A β A_l =
      seqCondObjective covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) β A_l := by
  dsimp [seqTwoPassObjective]

end TwoPassDefs

section TwoPassTheorems

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem posDef_seqTwoPassCondCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) :
    (seqTwoPassCondCov covTheta covX l A).PosDef := by
  rw [seqTwoPassCondCov_def]; exact posDef_seqCondMeanCov hθ hx l A _

theorem posDef_seqTwoPassCondTestCov {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) :
    (seqTwoPassCondTestCov covTheta covX l A).PosDef := by
  rw [seqTwoPassCondTestCov_def]; exact posDef_seqCondMeanGivenTestSubCov hθ hx l A _

theorem posSemidef_seqTwoPassCondCov_sub_condTestCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) :
    (seqTwoPassCondCov covTheta covX l A - seqTwoPassCondTestCov covTheta covX l A).PosSemidef :=
  by
  rw [seqTwoPassCondCov_def, seqTwoPassCondTestCov_def]
  exact posSemidef_seqCondMeanCov_sub_condTestCov hθ hx l A _

theorem seqTwoPassRate_eq_gaussianLinearRate {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (A_l : Matrix κ' ι ℝ) :
    seqTwoPassRate covTheta covX l A A_l =
      gaussianLinearRate (seqTwoPassCondCov covTheta covX l A) A_l := by
  rw [seqTwoPassRate_def, seqTwoPassCondCov_def]
  exact seqCondRate_eq_gaussianLinearRate hθ hx l A _ A_l

theorem seqTwoPassRelInfo_eq_gaussianLinearRelInfo {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (A_l : Matrix κ' ι ℝ) :
    seqTwoPassRelInfo covTheta covX l A A_l =
      gaussianLinearRelInfo (seqTwoPassCondCov covTheta covX l A)
        (seqTwoPassCondTestCov covTheta covX l A) A_l := by
  rw [seqTwoPassRelInfo_def, seqTwoPassCondCov_def, seqTwoPassCondTestCov_def]
  exact seqCondRelInfo_eq_gaussianLinearRelInfo hθ hx l A _ A_l

theorem seqTwoPassObjective_eq_gaussianIBObjective {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) (β : ℝ) (A_l : Matrix κ' ι ℝ) :
    seqTwoPassObjective covTheta covX l A β A_l =
      gaussianIBObjective (seqTwoPassCondCov covTheta covX l A)
        (seqTwoPassCondTestCov covTheta covX l A) β A_l := by
  rw [seqTwoPassObjective_def, seqTwoPassCondCov_def, seqTwoPassCondTestCov_def]
  exact seqCondObjective_eq_gaussianIBObjective hθ hx l A _ β A_l

/-- Repaired optimal two-pass projection `A_l` using true two-pass conditional covariances
`Σ_{X̄_{l+1} | T^{-l}}` and `Σ_{X̄_{l+1} | X, T^{-l}}`. -/
def seqTwoPassOptProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ) : Matrix (Fin (Fintype.card ι)) ι ℝ :=
  gaussianIBOptProj (posDef_seqTwoPassCondCov hθ hx l A) (posDef_seqTwoPassCondTestCov hθ hx l A) β

theorem seqTwoPassOptProj_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ) :
    seqTwoPassOptProj hθ hx l A β =
      gaussianIBOptProj (posDef_seqTwoPassCondCov hθ hx l A)
        (posDef_seqTwoPassCondTestCov hθ hx l A) β := by
  dsimp [seqTwoPassOptProj]

/-- Repaired Theorem 2 (`results_sequantioal.tex:72-94`): global optimality of `seqTwoPassOptProj`
over all finite dimensions `κ'` and round matrices `A_l : Matrix κ' ι ℝ`. -/
theorem seqTwoPassObjective_optProj_le {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) {β : ℝ} (hβ : 0 < β) (A_l : Matrix κ' ι ℝ) :
    seqTwoPassObjective covTheta covX l A β (seqTwoPassOptProj hθ hx l A β) ≤
      seqTwoPassObjective covTheta covX l A β A_l := by
  rw [seqTwoPassObjective_eq_gaussianIBObjective hθ hx,
    seqTwoPassObjective_eq_gaussianIBObjective hθ hx, seqTwoPassOptProj_def]
  exact gaussianIBObjective_optProj_le (posDef_seqTwoPassCondCov hθ hx l A)
    (posDef_seqTwoPassCondTestCov hθ hx l A)
    (posSemidef_seqTwoPassCondCov_sub_condTestCov hθ hx l A) hβ A_l

theorem seqTwoPassOptProj_eigenEquation {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) {β : ℝ} (hβ : β ≠ 0) :
    let U := seqTwoPassCondCov covTheta covX l A
    let U_X := seqTwoPassCondTestCov covTheta covX l A
    let A_l := seqTwoPassOptProj hθ hx l A β
    ((β - 1) / β) • ((A_l * U_X * A_lᵀ + 1) * (A_l * U * A_lᵀ + 1)⁻¹ * A_l) =
      A_l * (U_X * U⁻¹) := by
  rw [seqTwoPassOptProj_def]
  exact gaussianIBOptProj_eigenEquation (posDef_seqTwoPassCondCov hθ hx l A)
    (posDef_seqTwoPassCondTestCov hθ hx l A) hβ

/-- Unconditional strict spectral separation `Σ_{X̄_{l+1}|T^{-l}} - Σ_{X̄_{l+1}|X, T^{-l}} ≻ 0`
for any round count `K`, round `l : Fin K`, and encoder family `A`. -/
theorem posDef_seqTwoPassCondCov_sub_condTestCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) :
    (seqTwoPassCondCov covTheta covX l A - seqTwoPassCondTestCov covTheta covX l A).PosDef := by
  rw [seqTwoPassCondCov_def, seqTwoPassCondTestCov_def]
  exact posDef_seqCondMeanCov_sub_condTestCov hθ hx l A _

theorem seqTwoPassOptProj_row_eq_zero_iff {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ)
    (β : ℝ) (i : Fin (Fintype.card ι)) :
    seqTwoPassOptProj hθ hx l A β i = 0 ↔
      β ≤ gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx l A)
        (posDef_seqTwoPassCondTestCov hθ hx l A) i) := by
  rw [seqTwoPassOptProj_def]
  exact gaussianIBOptProj_row_eq_zero_iff (posDef_seqTwoPassCondCov hθ hx l A)
    (posDef_seqTwoPassCondTestCov hθ hx l A)
    (gaussianIBEigenvalues_lt_one (posDef_seqTwoPassCondCov hθ hx l A)
      (posDef_seqTwoPassCondTestCov hθ hx l A)
      (posDef_seqTwoPassCondCov_sub_condTestCov hθ hx l A) i) β

theorem rank_seqTwoPassOptProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ) :
    (seqTwoPassOptProj hθ hx l A β).rank =
      Fintype.card {i : Fin (Fintype.card ι) //
        gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx l A)
          (posDef_seqTwoPassCondTestCov hθ hx l A) i) < β} := by
  rw [seqTwoPassOptProj_def]
  exact rank_gaussianIBOptProj (posDef_seqTwoPassCondCov hθ hx l A)
    (posDef_seqTwoPassCondTestCov hθ hx l A)
    (posDef_seqTwoPassCondCov_sub_condTestCov hθ hx l A) β

theorem seqTwoPassRate_optProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ) :
    let hU := posDef_seqTwoPassCondCov hθ hx l A
    let hUY := posDef_seqTwoPassCondTestCov hθ hx l A
    seqTwoPassRate covTheta covX l A (seqTwoPassOptProj hθ hx l A β) =
      2⁻¹ * ∑ i : Fin (Fintype.card ι) with
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β,
        Real.log ((β - 1) * (1 - gaussianIBEigenvalues hU hUY i) /
          gaussianIBEigenvalues hU hUY i) := by
  rw [seqTwoPassRate_eq_gaussianLinearRate hθ hx, seqTwoPassOptProj_def]
  exact gaussianLinearRate_optProj _ _ (posDef_seqTwoPassCondCov_sub_condTestCov hθ hx l A) β

theorem seqTwoPassRelInfo_optProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K) (A : Fin K → Matrix κ ι ℝ) (β : ℝ) :
    let hU := posDef_seqTwoPassCondCov hθ hx l A
    let hUY := posDef_seqTwoPassCondTestCov hθ hx l A
    seqTwoPassRelInfo covTheta covX l A (seqTwoPassOptProj hθ hx l A β) =
      -(2⁻¹ * ∑ i : Fin (Fintype.card ι) with
        gaussianIBCritBeta (gaussianIBEigenvalues hU hUY i) < β,
        Real.log (gaussianIBEigenvalues hU hUY i * β / (β - 1))) := by
  rw [seqTwoPassRelInfo_eq_gaussianLinearRelInfo hθ hx, seqTwoPassOptProj_def]
  exact gaussianLinearRelInfo_optProj _ _ (posDef_seqTwoPassCondCov_sub_condTestCov hθ hx l A) β

/-- Unconditional strict spectral separation for the two-pass problem when `K = 2`. -/
theorem posDef_seqTwoPassCondCov_sub_condTestCov_finTwo {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (l : Fin 2) (A : Fin 2 → Matrix κ ι ℝ) :
    (seqTwoPassCondCov covTheta covX l A - seqTwoPassCondTestCov covTheta covX l A).PosDef :=
  posDef_seqTwoPassCondCov_sub_condTestCov hθ hx l A

/-- Concrete scalar witness (`K = 2, l = 0, covTheta = 1, covX = 1, A = ![0, 1], β = 4`) refuting
the literal Theorem 2 statement in `results_sequantioal.tex:76-90`: literal Theorem 2 outputs a
strictly suboptimal nonzero projection using the round-2 online conditional matrices, whereas the
repaired `seqTwoPassOptProj` vanishes and globally minimizes the round-1 two-pass Lagrangian. -/
theorem exists_counterexample_seq_theorem2_literal :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, 1]
    let β : ℝ := 4
    let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
    ∃ (hθ : covTheta.PosDef) (hx : covX.PosDef),
      let A_true := seqTwoPassOptProj hθ hx 0 A β
      let A_lit := seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) β
      gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx 0 A)
          (posDef_seqTwoPassCondTestCov hθ hx 0 A) i0 = 10 / 11 ∧
        gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx 0 A)
          (posDef_seqTwoPassCondTestCov hθ hx 0 A) i0) = 11 ∧
        gaussianIBEigenvalues (posDef_seqOnlineCondCov hθ hx 1 (fun _ ↦ A 0))
          (posDef_seqOnlineCondTestCov hθ hx 1 (fun _ ↦ A 0)) i0 = 2 / 3 ∧
        gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqOnlineCondCov hθ hx 1 (fun _ ↦ A 0))
          (posDef_seqOnlineCondTestCov hθ hx 1 (fun _ ↦ A 0)) i0) = 3 ∧
        A_true = 0 ∧ (A_lit i0 0) ^ 2 = 1 / 3 ∧ A_lit ≠ 0 ∧
        seqTwoPassObjective covTheta covX 0 A β A_true <
          seqTwoPassObjective covTheta covX 0 A β A_lit := by
  have hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨hθ, hx, ?_⟩
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![0, 1]
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  let e : Fin 1 ≃ {j : Fin 2 // j ≠ 0} :=
    { toFun := fun _ ↦ ⟨1, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Fin.ext (by omega)
      right_inv := fun j ↦ Subtype.ext (by
        rcases j with ⟨j, hj⟩; fin_cases j
        · exact absurd rfl hj
        · rfl) }
  have hU_true_val : seqTwoPassCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A 0 0 = 11 / 10 := by
    rw [seqTwoPassCondCov_def, ← seqCondMeanCov_reindex hθ hx 0 A Subtype.val e, seqCondMeanCov_def]
    have hS : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e) =
        (5 / 2 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
      ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
      fin_cases i₁; fin_cases i₂; fin_cases r₁; fin_cases r₂
      simp [seqSubCov_apply, e, A]; norm_num
    have hSinv : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e))⁻¹ =
        (2 / 5 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
      rw [hS]; refine Matrix.inv_eq_right_inv ?_; ext ⟨i₁, r₁⟩ ⟨i₂, r₂⟩
      fin_cases i₁; fin_cases i₂; fin_cases r₁; fin_cases r₂
      simp [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [hSinv]
    simp [gaussianSampleMeanCov_def, seqCrossMeanSubCov_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, e, A]; norm_num
  have hUX_true_val :
      seqTwoPassCondTestCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A 0 0 = 1 := by
    rw [seqTwoPassCondTestCov_def,
      ← seqCondMeanGivenTestSubCov_reindex hθ hx 0 A Subtype.val e,
      seqCondMeanGivenTestSubCov_def]
    let Jinv : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ :=
      Matrix.of fun p q ↦ match p, q with
        | Sum.inl _, Sum.inl _ => 5 / 8
        | Sum.inl _, Sum.inr _ => -(1 / 4)
        | Sum.inr _, Sum.inl _ => -(1 / 4)
        | Sum.inr _, Sum.inr _ => 1 / 2
    have hJinv :
        (seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e))⁻¹ = Jinv := by
      refine Matrix.inv_eq_right_inv ?_
      ext (a | ⟨i₁, r₁⟩) (b | ⟨i₂, r₂⟩)
      · fin_cases a; fin_cases b
        simp [Jinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          seqTestSubJointCov_def, gaussianTestCov_def, seqCrossTestSubCov_apply,
          e, A]; norm_num
      · fin_cases a; fin_cases i₂; fin_cases r₂
        simp [Jinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          seqTestSubJointCov_def, gaussianTestCov_def, seqCrossTestSubCov_apply,
          e, A]; norm_num
      · fin_cases i₁; fin_cases r₁; fin_cases b
        simp [Jinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          seqTestSubJointCov_def, gaussianTestCov_def, seqCrossTestSubCov_apply,
          seqSubCov_apply, e, A]; norm_num
      · fin_cases i₁; fin_cases r₁; fin_cases i₂; fin_cases r₂
        simp [Jinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          seqTestSubJointCov_def, gaussianTestCov_def, seqCrossTestSubCov_apply,
          seqSubCov_apply, e, A]; norm_num
    rw [hJinv]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Jinv, seqCrossMeanSubCov_apply, e, A]; norm_num
  have hU_lit_val :
      seqOnlineCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (fun _ ↦ A 0) 0 0 = 3 / 2 := by
    simp [seqOnlineCondCov_def, seqCondMeanCov_def, gaussianSampleMeanCov_def,
      seqCrossMeanSubCov_apply, Matrix.mul_apply, Fintype.sum_prod_type, A]; norm_num
  have hUX_lit_val :
      seqOnlineCondTestCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (fun _ ↦ A 0) 0 0 = 1 := by
    rw [seqOnlineCondTestCov_def, seqCondMeanGivenTestSubCov_def]
    let JinvL : Matrix (Fin 1 ⊕ (Fin 1 × Fin 1)) (Fin 1 ⊕ (Fin 1 × Fin 1)) ℝ :=
      Matrix.of fun p q ↦ match p, q with
        | Sum.inl _, Sum.inl _ => 1 / 2
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr _, Sum.inr _ => 1
    have hJinvL : (seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (Fin.snoc (fun _ : Fin 1 ↦ A 0) 0) Fin.castSucc)⁻¹ = JinvL := by
      refine Matrix.inv_eq_right_inv ?_
      ext (a | ⟨i₁, r₁⟩) (b | ⟨i₂, r₂⟩)
      · fin_cases a; fin_cases b
        simp [JinvL, Matrix.mul_apply, Fintype.sum_sum_type, seqTestSubJointCov_def,
          gaussianTestCov_def, A]; norm_num
      · fin_cases a; fin_cases i₂; fin_cases r₂
        simp [JinvL, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          seqTestSubJointCov_def, gaussianTestCov_def, seqCrossTestSubCov_apply, A]
      · fin_cases i₁; fin_cases r₁; fin_cases b
        simp [JinvL, Matrix.mul_apply, Fintype.sum_sum_type, seqTestSubJointCov_def,
          gaussianTestCov_def, seqCrossTestSubCov_apply, A]
      · fin_cases i₁; fin_cases r₁; fin_cases i₂; fin_cases r₂
        simp [JinvL, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          seqTestSubJointCov_def, gaussianTestCov_def, seqCrossTestSubCov_apply,
          seqSubCov_apply, A]
    rw [hJinvL]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, JinvL, seqCrossMeanSubCov_apply, A]
  have heig_true : gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx 0 A)
      (posDef_seqTwoPassCondTestCov hθ hx 0 A) i0 = 10 / 11 := by
    rw [seqFin1_gaussianIBEigenvalue_eq, hUX_true_val, hU_true_val]; norm_num
  have hbeta_true : gaussianIBCritBeta (gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx 0 A)
      (posDef_seqTwoPassCondTestCov hθ hx 0 A) i0) = 11 := by
    rw [heig_true, gaussianIBCritBeta_def]; norm_num
  have heig_lit : gaussianIBEigenvalues (posDef_seqOnlineCondCov hθ hx 1 (fun _ ↦ A 0))
      (posDef_seqOnlineCondTestCov hθ hx 1 (fun _ ↦ A 0)) i0 = 2 / 3 := by
    rw [seqFin1_gaussianIBEigenvalue_eq, hUX_lit_val, hU_lit_val]; norm_num
  have hbeta_lit : gaussianIBCritBeta (gaussianIBEigenvalues
      (posDef_seqOnlineCondCov hθ hx 1 (fun _ ↦ A 0))
      (posDef_seqOnlineCondTestCov hθ hx 1 (fun _ ↦ A 0)) i0) = 3 := by
    rw [heig_lit, gaussianIBCritBeta_def]; norm_num
  have hA_true : seqTwoPassOptProj hθ hx 0 A 4 = 0 := by
    have hrow : seqTwoPassOptProj hθ hx 0 A 4 i0 = 0 :=
      (seqTwoPassOptProj_row_eq_zero_iff hθ hx 0 A 4 i0).mpr
        (by rw [hbeta_true]; norm_num)
    ext r j; fin_cases j
    have hr : r = i0 := Fin.ext (by
      have h := r.2; have hcard := Fintype.card_fin 1; dsimp only [i0]; omega)
    subst hr; exact congrFun hrow 0
  have hAlit_sq : (seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) 4 i0 0) ^ 2 = 1 / 3 := by
    rw [seqOnlineOptProj_def, seqFin1_gaussianIBOptProj_sq, hUX_lit_val, hU_lit_val]; norm_num
  have hAlit_ne : seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) 4 ≠ 0 := fun h0 ↦ by
    have hz : seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) 4 i0 0 = 0 := congrFun (congrFun h0 i0) 0
    rw [hz] at hAlit_sq; norm_num at hAlit_sq
  have hobj_lt : seqTwoPassObjective 1 1 0 A 4 (seqTwoPassOptProj hθ hx 0 A 4) <
      seqTwoPassObjective 1 1 0 A 4 (seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) 4) := by
    have hlhs : seqTwoPassObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A 4
        (seqTwoPassOptProj hθ hx 0 A 4) = 0 := by
      rw [hA_true, seqTwoPassObjective_eq_gaussianIBObjective hθ hx, gaussianIBObjective_def,
        gaussianLinearRate_zero, gaussianLinearRelInfo_zero, mul_zero, sub_zero]
    have hsum : ∑ r : Fin (Fintype.card (Fin 1)),
        (seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) 4 r 0) ^ 2 = 1 / 3 := by
      rw [Finset.sum_eq_single i0
        (fun r _ hr ↦ absurd (Fin.ext (by
          have h := r.2; have hcard := Fintype.card_fin 1; dsimp only [i0]; omega)) hr)
        (fun h ↦ absurd (Finset.mem_univ i0) h), hAlit_sq]
    have hrhs : seqTwoPassObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A 4
        (seqOnlineOptProj hθ hx 1 (fun _ ↦ A 0) 4) =
        2⁻¹ * (4 * Real.log (4 / 3) - 3 * Real.log (41 / 30)) := by
      rw [seqTwoPassObjective_eq_gaussianIBObjective hθ hx, gaussianIBObjective_def,
        gaussianLinearRelInfo_def, seqFin1_eq_smul_one hU_true_val,
        seqFin1_eq_smul_one hUX_true_val, seqFin1_gaussianLinearRate,
        seqFin1_gaussianLinearRate, hsum]
      norm_num; ring
    have hpow : 3 * Real.log (41 / 30 : ℝ) < 4 * Real.log (4 / 3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_pow]
      exact Real.log_lt_log (by positivity) (by norm_num)
    rw [hlhs, hrhs]; linarith
  exact ⟨heig_true, hbeta_true, heig_lit, hbeta_lit, hA_true, hAlit_sq, hAlit_ne, hobj_lt⟩

/-- Non-diagonal, non-commuting 2D three-round (`K = 3, l = 1`) witness confirming joint
non-vacuity of the repaired Theorem 2 spectral separation, eigenvalue bounds, and optimality. -/
theorem exists_nonDiagonal_finTwo_threeRound_twoPass_witness :
    let covTheta : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let covX : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, !![1, 1; 0, 1], !![0, 1; 1, 0]]
    ∃ (hθ : covTheta.PosDef) (hx : covX.PosDef),
      covTheta 0 1 ≠ 0 ∧ covTheta * covX ≠ covX * covTheta ∧
      (seqTwoPassCondCov covTheta covX 1 A - seqTwoPassCondTestCov covTheta covX 1 A).PosDef ∧
      (∀ i : Fin 2,
        0 < gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx 1 A)
          (posDef_seqTwoPassCondTestCov hθ hx 1 A) i ∧
        gaussianIBEigenvalues (posDef_seqTwoPassCondCov hθ hx 1 A)
          (posDef_seqTwoPassCondTestCov hθ hx 1 A) i < 1) ∧
      seqTwoPassObjective covTheta covX 1 A 12 (seqTwoPassOptProj hθ hx 1 A 12) ≤
        seqTwoPassObjective covTheta covX 1 A 12 (A 1) := by
  let covTheta : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let covX : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
  let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![1, !![1, 1; 0, 1], !![0, 1; 1, 0]]
  have hθ : covTheta.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [covTheta]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, covTheta, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      have hsq : 0 < (v 0 + v 1) ^ 2 + (v 0) ^ 2 + (v 1) ^ 2 := by
        rcases hv01 with h0 | h1 <;> positivity
      nlinarith
  have hx : covX.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [covX]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, covX, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rcases hv01 with h0 | h1
      · have h0sq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
        have h1sq : 0 ≤ (v 1) ^ 2 := sq_nonneg _
        nlinarith
      · have h0sq : 0 ≤ (v 0) ^ 2 := sq_nonneg _
        have h1sq : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith
  refine ⟨hθ, hx, by norm_num [covTheta], fun hcomm ↦ ?_,
    posDef_seqTwoPassCondCov_sub_condTestCov hθ hx 1 A, fun i ↦ ?_,
    seqTwoPassObjective_optProj_le hθ hx 1 A (by norm_num) (A 1)⟩
  · have h01 := congrFun (congrFun hcomm 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  · exact ⟨gaussianIBEigenvalues_pos (posDef_seqTwoPassCondCov hθ hx 1 A)
        (posDef_seqTwoPassCondTestCov hθ hx 1 A) i,
      gaussianIBEigenvalues_lt_one (posDef_seqTwoPassCondCov hθ hx 1 A)
        (posDef_seqTwoPassCondTestCov hθ hx 1 A)
        (posDef_seqTwoPassCondCov_sub_condTestCov hθ hx 1 A) i⟩

end TwoPassTheorems

end TwoPassSolution

end Papers.arxiv_1810_11499
