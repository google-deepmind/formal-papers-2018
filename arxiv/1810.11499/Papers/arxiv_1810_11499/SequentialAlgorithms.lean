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

public import Papers.arxiv_1810_11499.SequentialComprehensive

/-!
# Gaussian Sequential Data: Iterative Online and Two-Pass Algorithms (Algorithms 1–2)

Formalization of Algorithm 1 (online sequential Gaussian IB) and the repaired Algorithm 2
(two-pass sequential Gaussian IB) (`results_sequantioal.tex:131-192`, Figures
`DisSamplesDifRates.pdf`, `DisRatesRcrVsOnline.pdf`, and `CompareRcrComprehensive.pdf`) of
Farajiparvar, Beirami, and Nokleby, *Information Bottleneck Methods for Distributed Learning*
(`arXiv:1810.11499v1`), proved under standard Lean axioms.

## Main declarations

- **Algorithm 1 (`results_sequantioal.tex:131-159`)**: `seqOnlineAlgoPrefix`, `seqOnlineAlgo`,
  `seqOnlineAlgo_zero`, `seqOnlineAlgo_succ`, `seqOnlineAlgo_prefix_congr`,
  `seqOnlineAlgo_eq_seqOnlineOptProj`, `isCausalLinearMap_seqOnlineAlgo`,
  `seqOnlineAlgo_objective_le`, `seqOnlineAlgo_eigenEquation`, `rank_seqOnlineAlgo`,
  `seqPrefixTestEntropy_seqOnlineAlgo_congr`, `seqOnlineAlgo_prefix_distortion_antitone`,
  `seqOnlineAlgo_distortion_antitone`.
- **Repaired Algorithm 2 (`results_sequantioal.tex:162-192`)**: `seqSubCov_ne_eq_submatrix`,
  `seqCrossMeanSubCov_ne_eq_submatrix`, `seqSubCov_id_eq_encoder_cov`,
  `seqTwoPassRoundUpdate`, `seqTwoPassCondCov_update_eq`, `seqTwoPassCondTestCov_update_eq`,
  `seqTwoPassObjective_update_eq`, `seqTwoPassRoundUpdate_objective_le`,
  `seqTwoPassOptProj_last_eq_seqOnlineOptProj`, `seqTwoPassBackwardSweep`,
  `seqTwoPassForwardSweep`, `seqTwoPassIter`, `IsSeqTwoPassFixedPoint`,
  `isSeqTwoPassFixedPoint_iff`.
- **Concrete performance and source-correction witnesses**:
  `exists_twoPass_strictly_improves_finalDistortion_rate`,
  `exists_counterexample_twoPass_strictly_suboptimal`,
  `exists_counterexample_seq_algo_literal_crossCov`,
  `exists_counterexample_seq_algo2_literal_forwardSweep`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped BigOperators Matrix MatrixOrder Kronecker

/-! ### Private Matrix and One-Dimensional Helpers -/

section PrivateHelpers

private lemma subsingleton_mat_inv_eq {α : Type*} [Fintype α] [DecidableEq α] [Subsingleton α]
    (a₀ : α) (M : Matrix α α ℝ) (c : ℝ) (hc : c ≠ 0) (hM : M a₀ a₀ = c) :
    M⁻¹ = Matrix.of fun _ _ ↦ c⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ a₀, Subsingleton.elim p a₀,
    Subsingleton.elim q a₀, Matrix.of_apply, hM, mul_inv_cancel₀ hc]
  simp only [Matrix.one_apply, ↓reduceIte]

private lemma fin2Equiv_mat_inv_eq {α : Type*} [Fintype α] [DecidableEq α] (e : Fin 2 ≃ α)
    (M : Matrix α α ℝ) (a b c d det : ℝ)
    (h00 : M (e 0) (e 0) = a) (h01 : M (e 0) (e 1) = b)
    (h10 : M (e 1) (e 0) = c) (h11 : M (e 1) (e 1) = d)
    (hdet : a * d - b * c = det) (hdet_nz : det ≠ 0) :
    M⁻¹ = Matrix.of fun p q ↦ match e.symm p, e.symm q with
      | 0, 0 => d / det
      | 0, 1 => -(b / det)
      | 1, 0 => -(c / det)
      | 1, 1 => a / det := by
  refine Matrix.inv_eq_right_inv ?_
  ext p q
  rw [← e.apply_symm_apply p, ← e.apply_symm_apply q]
  generalize e.symm p = i; generalize e.symm q = j
  rw [Matrix.mul_apply, ← e.sum_comp, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [e.injective.eq_iff, h00, h01, h10, h11] <;>
    field_simp [hdet_nz] <;> linarith

private def fin2ProdEquiv {κ : Type*} [Subsingleton κ] (k₀ : κ) : Fin 2 ≃ Fin 2 × κ where
  toFun i := (i, k₀)
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

private def fin2TestJointEquiv {κ : Type*} [Subsingleton κ] (k₀ : κ) :
    Fin 2 ≃ Fin 1 ⊕ (Fin 1 × κ) where
  toFun i := if i = 0 then Sum.inl 0 else Sum.inr (0, k₀)
  invFun x := match x with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with a | ⟨j, r⟩
    · simp [Subsingleton.elim a 0]
    · simp [Subsingleton.elim j 0, Subsingleton.elim r k₀]

private lemma fin1_optProj_eq_zero_of_le {covU covUY : Matrix (Fin 1) (Fin 1) ℝ}
    (hU : covU.PosDef) (hUY : covUY.PosDef) {β : ℝ}
    (hle : β * (1 - covUY 0 0 / covU 0 0) ≤ 1) :
    gaussianIBOptProj hU hUY β = 0 := by
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  have hsq := seqFin1_gaussianIBOptProj_sq hU hUY β
  have hnot : ¬ (1 < β * (1 - covUY 0 0 / covU 0 0)) := not_lt.mpr hle
  dsimp only at hsq
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_div, sq_eq_zero_iff] at hsq
  ext r j; fin_cases j
  have hr : r = i0 := Fin.ext (by
    have h1 := r.2; have hcard := Fintype.card_fin 1; dsimp only [i0]; omega)
  subst hr; exact hsq

private lemma fin1_fin2_subCov_det {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (k₀ : κ) (A : Fin 2 → Matrix κ (Fin 1) ℝ) :
    (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id).det =
      (1 + 2 * (A 0 k₀ 0) ^ 2) * (1 + 3 / 2 * (A 1 k₀ 0) ^ 2) -
        9 / 4 * (A 0 k₀ 0) ^ 2 * (A 1 k₀ 0) ^ 2 := by
  set a0 := A 0 k₀ 0; set a1 := A 1 k₀ 0
  let e := fin2ProdEquiv k₀
  have h00 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 0) (e 0) = 1 + 2 * a0 ^ 2 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a0]; ring
  have h01 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 0) (e 1) =
      3 / 2 * a0 * a1 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a0, a1, -mul_eq_mul_right_iff]
    ring
  have h10 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 1) (e 0) =
      3 / 2 * a0 * a1 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a0, a1]
    ring
  have h11 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 1) (e 1) =
      1 + 3 / 2 * a1 ^ 2 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a1]; ring
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, h00, h01, h10, h11]
  ring

private lemma fin1_fin2_prefixTestCondCov_0 {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (k₀ : κ) (A : Fin 2 → Matrix κ (Fin 1) ℝ) :
    seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A 0 0 0 =
      2 - (A 0 k₀ 0) ^ 2 / (1 + 2 * (A 0 k₀ 0) ^ 2) := by
  set a0 := A 0 k₀ 0
  have h1c0 : 1 + 2 * a0 ^ 2 ≠ 0 := by positivity
  have hsel0 : seqPrefixSel (0 : Fin 2) (0 : Fin 1) = 0 := Fin.ext (seqPrefixSel_apply _ _)
  have hSinv : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (seqPrefixSel (0 : Fin 2)))⁻¹ =
      Matrix.of fun _ _ ↦ (1 + 2 * a0 ^ 2)⁻¹ := by
    refine subsingleton_mat_inv_eq ((0 : Fin 1), k₀) _ (1 + 2 * a0 ^ 2) h1c0 ?_
    simp [seqSubCov_apply, hsel0, Matrix.mul_apply, a0]; ring
  rw [seqPrefixTestCondCov_def, seqSubTestCondCov_def, hSinv]
  simp only [gaussianTestCov_def, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_subsingleton _ k₀,
    seqCrossTestSubCov_apply, Matrix.transpose_apply]
  have hcard : ∀ f : Fin ((0 : Fin 2).1 + 1) → ℝ, ∑ i, f i = f 0 := fun f ↦
    Fin.sum_univ_one (f := f)
  rw [hcard, hcard]
  have hsel0' : seqPrefixSel (0 : Fin 2) (0 : Fin ((0 : Fin 2).1 + 1)) = 0 := hsel0
  rw [hsel0']
  simp only [a0]
  norm_num; ring

private lemma fin1_fin2_prefixTestCondCov_1 {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (k₀ : κ) (A : Fin 2 → Matrix κ (Fin 1) ℝ) :
    seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A 1 0 0 =
      2 - ((1 + 3 / 2 * (A 1 k₀ 0) ^ 2) * (A 0 k₀ 0) ^ 2 -
          3 * (A 0 k₀ 0) ^ 2 * (A 1 k₀ 0) ^ 2 +
          (1 + 2 * (A 0 k₀ 0) ^ 2) * (A 1 k₀ 0) ^ 2) /
        ((1 + 2 * (A 0 k₀ 0) ^ 2) * (1 + 3 / 2 * (A 1 k₀ 0) ^ 2) -
          9 / 4 * (A 0 k₀ 0) ^ 2 * (A 1 k₀ 0) ^ 2) := by
  set a0 := A 0 k₀ 0; set a1 := A 1 k₀ 0
  set det := (1 + 2 * a0 ^ 2) * (1 + 3 / 2 * a1 ^ 2) - 9 / 4 * a0 ^ 2 * a1 ^ 2
  have h1 : seqPrefixSel (1 : Fin 2) = id := funext fun j ↦ Fin.ext (seqPrefixSel_apply _ j)
  have hdet_pos : 0 < det := by
    have hpd := (posDef_seqSubCov (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
      Matrix.PosDef.one A id).det_pos
    rwa [fin1_fin2_subCov_det k₀ A] at hpd
  let e := fin2ProdEquiv k₀
  have h00 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 0) (e 0) = 1 + 2 * a0 ^ 2 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a0]; ring
  have h01 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 0) (e 1) =
      3 / 2 * a0 * a1 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a0, a1, -mul_eq_mul_right_iff]
    ring
  have h10 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 1) (e 0) =
      3 / 2 * a0 * a1 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a0, a1]
    ring
  have h11 : seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id (e 1) (e 1) =
      1 + 3 / 2 * a1 ^ 2 := by
    simp [e, fin2ProdEquiv, seqSubCov_apply, Matrix.mul_apply, a1]; ring
  have hdet' : (1 + 2 * a0 ^ 2) * (1 + 3 / 2 * a1 ^ 2) -
      (3 / 2 * a0 * a1) * (3 / 2 * a0 * a1) = det := by dsimp only [det]; ring
  have hSinv := fin2Equiv_mat_inv_eq e (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A id)
    (1 + 2 * a0 ^ 2) (3 / 2 * a0 * a1) (3 / 2 * a0 * a1) (1 + 3 / 2 * a1 ^ 2) det
    h00 h01 h10 h11 hdet' hdet_pos.ne'
  rw [seqPrefixTestCondCov_def, seqSubTestCondCov_def, h1, hSinv]
  simp only [gaussianTestCov_def, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_subsingleton _ k₀,
    seqCrossTestSubCov_apply, id_eq, Matrix.transpose_apply]
  have hsum2 : ∀ f : Fin ((1 : Fin 2).1 + 1) → ℝ, ∑ i, f i = f 0 + f 1 := fun f ↦
    Fin.sum_univ_two (f := f)
  simp only [hsum2, e, fin2ProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, a0, a1]
  norm_num; ring

private lemma fin1_fin2_twoPassCond_0 {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (k₀ : κ) (A : Fin 2 → Matrix κ (Fin 1) ℝ) :
    seqTwoPassCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A 0 0 =
        2 - (9 / 4) * (A 1 k₀ 0) ^ 2 / (1 + 3 / 2 * (A 1 k₀ 0) ^ 2) ∧
      seqTwoPassCondTestCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A 0 0 =
        2 - (1 + 3 * (A 1 k₀ 0) ^ 2) / (2 + 2 * (A 1 k₀ 0) ^ 2) := by
  set a1 := A 1 k₀ 0; set c1 := a1 ^ 2
  have hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  let e : Fin 1 ≃ {j : Fin 2 // j ≠ 0} :=
    { toFun := fun _ ↦ ⟨1, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ Fin.ext (by omega)
      right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (by
        fin_cases j
        · exact absurd rfl hj
        · rfl) }
  have hc1_nn : 0 ≤ c1 := sq_nonneg _
  have hden1 : 1 + 3 / 2 * c1 ≠ 0 := by linarith
  have hden2 : 2 + 2 * c1 ≠ 0 := by linarith
  have hSinv : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e))⁻¹ =
      Matrix.of fun _ _ ↦ (1 + 3 / 2 * c1)⁻¹ := by
    refine subsingleton_mat_inv_eq ((0 : Fin 1), k₀) _ (1 + 3 / 2 * c1) hden1 ?_
    simp [Function.comp_apply, e, seqSubCov_apply, Matrix.mul_apply, c1, a1]; ring
  refine ⟨?_, ?_⟩
  · rw [seqTwoPassCondCov_def, ← seqCondMeanCov_reindex hθ hx 0 A Subtype.val e,
      seqCondMeanCov_def, hSinv]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_subsingleton _ k₀, seqCrossMeanSubCov_apply, Function.comp_apply, e, c1, a1]
    norm_num; ring
  · rw [seqTwoPassCondTestCov_def,
      ← seqCondMeanGivenTestSubCov_reindex hθ hx 0 A Subtype.val e,
      seqCondMeanGivenTestSubCov_def]
    let eJ := fin2TestJointEquiv k₀
    have h00 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e)
        (eJ 0) (eJ 0) = 2 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, gaussianTestCov_def]; norm_num
    have h01 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e)
        (eJ 0) (eJ 1) = a1 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, Matrix.mul_apply, e, a1]
    have h10 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e)
        (eJ 1) (eJ 0) = a1 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, Matrix.mul_apply, e, a1]
    have h11 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A (Subtype.val ∘ e)
        (eJ 1) (eJ 1) = 1 + 3 / 2 * c1 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, seqSubCov_apply, Function.comp_apply,
        e, Matrix.mul_apply, c1, a1]; ring
    have hdet : 2 * (1 + 3 / 2 * c1) - a1 * a1 = 2 + 2 * c1 := by dsimp only [c1]; ring
    have hJinv := fin2Equiv_mat_inv_eq eJ _ 2 a1 a1 (1 + 3 / 2 * c1) (2 + 2 * c1)
      h00 h01 h10 h11 hdet hden2
    rw [hJinv]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_subsingleton _ k₀,
      seqCrossMeanSubCov_apply, Function.comp_apply, e, eJ, fin2TestJointEquiv, c1, a1]
    norm_num; ring

private lemma fin1_fin2_onlineCond_1 {κ : Type*} [Fintype κ] [DecidableEq κ] [Subsingleton κ]
    (k₀ : κ) (A0 : Matrix κ (Fin 1) ℝ) :
    seqOnlineCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (fun _ : Fin 1 ↦ A0) 0 0 =
        3 / 2 - (9 / 4) * (A0 k₀ 0) ^ 2 / (1 + 2 * (A0 k₀ 0) ^ 2) ∧
      seqOnlineCondTestCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (fun _ : Fin 1 ↦ A0) 0 0 =
        3 / 2 - (1 + 7 / 2 * (A0 k₀ 0) ^ 2) / (2 + 3 * (A0 k₀ 0) ^ 2) := by
  set a0 := A0 k₀ 0; set c0 := a0 ^ 2
  have hc0_nn : 0 ≤ c0 := sq_nonneg _
  have hden1 : 1 + 2 * c0 ≠ 0 := by linarith
  have hden2 : 2 + 3 * c0 ≠ 0 := by linarith
  have hSinv : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (Fin.snoc (fun _ : Fin 1 ↦ A0) 0) Fin.castSucc)⁻¹ =
      Matrix.of fun _ _ ↦ (1 + 2 * c0)⁻¹ := by
    refine subsingleton_mat_inv_eq ((0 : Fin 1), k₀) _ (1 + 2 * c0) hden1 ?_
    simp [seqSubCov_apply, Matrix.mul_apply, c0, a0]; ring
  refine ⟨?_, ?_⟩
  · rw [seqOnlineCondCov_def, seqCondMeanCov_def, hSinv]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_subsingleton _ k₀, seqCrossMeanSubCov_apply, c0, a0]
    norm_num; ring
  · rw [seqOnlineCondTestCov_def, seqCondMeanGivenTestSubCov_def]
    let eJ := fin2TestJointEquiv k₀
    have h00 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (Fin.snoc (fun _ : Fin 1 ↦ A0) 0) Fin.castSucc (eJ 0) (eJ 0) = 2 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, gaussianTestCov_def]; norm_num
    have h01 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (Fin.snoc (fun _ : Fin 1 ↦ A0) 0) Fin.castSucc (eJ 0) (eJ 1) = a0 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, Matrix.mul_apply, a0]
    have h10 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (Fin.snoc (fun _ : Fin 1 ↦ A0) 0) Fin.castSucc (eJ 1) (eJ 0) = a0 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, Matrix.mul_apply, a0]
    have h11 : seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (Fin.snoc (fun _ : Fin 1 ↦ A0) 0) Fin.castSucc (eJ 1) (eJ 1) = 1 + 2 * c0 := by
      simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, seqSubCov_apply, Matrix.mul_apply,
        c0, a0]; ring
    have hdet : 2 * (1 + 2 * c0) - a0 * a0 = 2 + 3 * c0 := by dsimp only [c0]; ring
    have hJinv := fin2Equiv_mat_inv_eq eJ _ 2 a0 a0 (1 + 2 * c0) (2 + 3 * c0)
      h00 h01 h10 h11 hdet hden2
    rw [hJinv]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_subsingleton _ k₀,
      seqCrossMeanSubCov_apply, eJ, fin2TestJointEquiv, c0, a0]
    norm_num; ring

end PrivateHelpers

/-! ### 1. Algorithm 1: Sequential Online Gaussian IB -/

section OnlineAlgorithm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Prefix recursion constructing the first `m` optimal online projection matrices
`A_0, ..., A_{m-1}` of Algorithm 1 (`results_sequantioal.tex:131-159`). -/
def seqOnlineAlgoPrefix {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) :
    (m : ℕ) → Fin m → Matrix (Fin (Fintype.card ι)) ι ℝ
  | 0 => Fin.elim0
  | m + 1 =>
      let prev := seqOnlineAlgoPrefix hθ hx β m
      Fin.snoc prev (seqOnlineOptProj hθ hx m prev β)

/-- Algorithm 1 (`results_sequantioal.tex:131-159`): `K`-round online projection sequence. -/
def seqOnlineAlgo {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    (β : ℝ) (K : ℕ) : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ :=
  seqOnlineAlgoPrefix hθ hx β K

theorem seqOnlineAlgo_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) (K : ℕ) :
    seqOnlineAlgo hθ hx β K = seqOnlineAlgoPrefix hθ hx β K := by
  dsimp [seqOnlineAlgo]

theorem seqOnlineAlgo_zero {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) :
    seqOnlineAlgo hθ hx β 0 = Fin.elim0 := by
  dsimp [seqOnlineAlgo, seqOnlineAlgoPrefix]

theorem seqOnlineAlgo_succ {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) (m : ℕ) :
    seqOnlineAlgo hθ hx β (m + 1) =
      Fin.snoc (seqOnlineAlgo hθ hx β m)
        (seqOnlineOptProj hθ hx m (seqOnlineAlgo hθ hx β m) β) := by
  dsimp [seqOnlineAlgo, seqOnlineAlgoPrefix]

theorem seqOnlineAlgo_castSucc {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) {m : ℕ} (j : Fin m) :
    seqOnlineAlgo hθ hx β (m + 1) (Fin.castSucc j) = seqOnlineAlgo hθ hx β m j := by
  rw [seqOnlineAlgo_succ, Fin.snoc_castSucc]

theorem seqOnlineAlgo_last {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) (m : ℕ) :
    seqOnlineAlgo hθ hx β (m + 1) (Fin.last m) =
      seqOnlineOptProj hθ hx m (seqOnlineAlgo hθ hx β m) β := by
  rw [seqOnlineAlgo_succ, Fin.snoc_last]

theorem seqOnlineAlgo_prefix_congr {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) {n K : ℕ} (hn : n ≤ K) (j : Fin n) :
    seqOnlineAlgo hθ hx β K ⟨j.1, lt_of_lt_of_le j.2 hn⟩ = seqOnlineAlgo hθ hx β n j := by
  induction K with
  | zero =>
      have hn0 : n = 0 := Nat.le_zero.mp hn
      subst hn0; exact Fin.elim0 j
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · rfl
      · have hnk : n ≤ k := Nat.lt_succ_iff.mp hlt
        have hidx : (⟨j.1, lt_of_lt_of_le j.2 hn⟩ : Fin (k + 1)) =
            Fin.castSucc ⟨j.1, lt_of_lt_of_le j.2 hnk⟩ := Fin.ext rfl
        rw [hidx, seqOnlineAlgo_castSucc, ih hnk]

theorem seqOnlineAlgo_eq_seqOnlineOptProj {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) {K : ℕ} (l : Fin K) :
    seqOnlineAlgo hθ hx β K l =
      seqOnlineOptProj hθ hx l.1 (seqOnlineAlgo hθ hx β l.1) β := by
  have heq := seqOnlineAlgo_prefix_congr hθ hx β (Nat.succ_le_of_lt l.2) (Fin.last l.1)
  have hl : (⟨(Fin.last l.1).1, lt_of_lt_of_le (Fin.last l.1).2 (Nat.succ_le_of_lt l.2)⟩ :
      Fin K) = l := Fin.ext (Fin.val_last l.1)
  rw [hl] at heq
  exact heq.trans (seqOnlineAlgo_last hθ hx β l.1)

theorem isCausalLinearMap_seqOnlineAlgo {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) (K : ℕ) :
    IsCausalLinearMap (seqMeanEncoder (seqOnlineAlgo hθ hx β K) * seqMeanMap (ι := ι) K) :=
  isCausalLinearMap_seqMeanEncoder_mul_seqMeanMap (seqOnlineAlgo hθ hx β K)

private lemma seqOnlineAlgo_condCov_eq {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) {K : ℕ} (l : Fin K) :
    seqCondMeanCov covTheta covX l (seqOnlineAlgo hθ hx β K) (seqStrictlyBeforeSel l) =
      seqOnlineCondCov covTheta covX l.1 (seqOnlineAlgo hθ hx β l.1) := by
  rw [seqOnlineCondCov_def]
  exact seqCondMeanCov_congr_sel covTheta covX (l₁ := l) (l₂ := ⟨l.1, Nat.lt_succ_self l.1⟩) rfl
    (seqOnlineAlgo hθ hx β K) (Fin.snoc (seqOnlineAlgo hθ hx β l.1) 0)
    (seqStrictlyBeforeSel l) Fin.castSucc
    (fun j ↦ by rw [seqStrictlyBeforeSel_apply, Fin.val_castSucc])
    (fun j ↦ by
      rw [Fin.snoc_castSucc,
        show seqStrictlyBeforeSel l j = ⟨j.1, lt_trans j.2 l.2⟩ from
          Fin.ext (seqStrictlyBeforeSel_apply l j)]
      exact seqOnlineAlgo_prefix_congr hθ hx β l.2.le j)

private lemma seqOnlineAlgo_condTestCov_eq {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) {K : ℕ} (l : Fin K) :
    seqCondMeanGivenTestSubCov covTheta covX l (seqOnlineAlgo hθ hx β K)
        (seqStrictlyBeforeSel l) =
      seqOnlineCondTestCov covTheta covX l.1 (seqOnlineAlgo hθ hx β l.1) := by
  rw [seqOnlineCondTestCov_def]
  exact seqCondMeanGivenTestSubCov_congr_sel covTheta covX (l₁ := l)
    (l₂ := ⟨l.1, Nat.lt_succ_self l.1⟩) rfl
    (seqOnlineAlgo hθ hx β K) (Fin.snoc (seqOnlineAlgo hθ hx β l.1) 0)
    (seqStrictlyBeforeSel l) Fin.castSucc
    (fun j ↦ by rw [seqStrictlyBeforeSel_apply, Fin.val_castSucc])
    (fun j ↦ by
      rw [Fin.snoc_castSucc,
        show seqStrictlyBeforeSel l j = ⟨j.1, lt_trans j.2 l.2⟩ from
          Fin.ext (seqStrictlyBeforeSel_apply l j)]
      exact seqOnlineAlgo_prefix_congr hθ hx β l.2.le j)

theorem seqOnlineAlgo_objective_le {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {β : ℝ} (hβ : 0 < β)
    {K : ℕ} (l : Fin K) (B_l : Matrix κ' ι ℝ) :
    seqCondObjective covTheta covX l (seqOnlineAlgo hθ hx β K) (seqStrictlyBeforeSel l) β
        (seqOnlineAlgo hθ hx β K l) ≤
      seqCondObjective covTheta covX l (seqOnlineAlgo hθ hx β K) (seqStrictlyBeforeSel l) β
        B_l := by
  rw [seqCondObjective_eq_gaussianIBObjective hθ hx,
    seqCondObjective_eq_gaussianIBObjective hθ hx,
    seqOnlineAlgo_condCov_eq hθ hx β l, seqOnlineAlgo_condTestCov_eq hθ hx β l,
    ← seqOnlineObjective_eq_gaussianIBObjective hθ hx,
    ← seqOnlineObjective_eq_gaussianIBObjective hθ hx, seqOnlineAlgo_eq_seqOnlineOptProj]
  exact seqOnlineObjective_optProj_le hθ hx l.1 (seqOnlineAlgo hθ hx β l.1) hβ B_l

theorem seqOnlineAlgo_eigenEquation {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {β : ℝ} (hβ : β ≠ 0) {K : ℕ} (l : Fin K) :
    let U := seqCondMeanCov covTheta covX l (seqOnlineAlgo hθ hx β K) (seqStrictlyBeforeSel l)
    let U_X := seqCondMeanGivenTestSubCov covTheta covX l (seqOnlineAlgo hθ hx β K)
      (seqStrictlyBeforeSel l)
    let A_l := seqOnlineAlgo hθ hx β K l
    ((β - 1) / β) • ((A_l * U_X * A_lᵀ + 1) * (A_l * U * A_lᵀ + 1)⁻¹ * A_l) =
      A_l * (U_X * U⁻¹) := by
  dsimp only
  rw [seqOnlineAlgo_condCov_eq hθ hx β l, seqOnlineAlgo_condTestCov_eq hθ hx β l,
    seqOnlineAlgo_eq_seqOnlineOptProj]
  exact seqOnlineOptProj_eigenEquation hθ hx l.1 (seqOnlineAlgo hθ hx β l.1) hβ

theorem rank_seqOnlineAlgo {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) {K : ℕ} (l : Fin K) :
    (seqOnlineAlgo hθ hx β K l).rank =
      Fintype.card {i : Fin (Fintype.card ι) //
        gaussianIBCritBeta (gaussianIBEigenvalues
          (posDef_seqOnlineCondCov hθ hx l.1 (seqOnlineAlgo hθ hx β l.1))
          (posDef_seqOnlineCondTestCov hθ hx l.1 (seqOnlineAlgo hθ hx β l.1)) i) < β} := by
  rw [seqOnlineAlgo_eq_seqOnlineOptProj]
  exact rank_seqOnlineOptProj hθ hx l.1 (seqOnlineAlgo hθ hx β l.1) β

theorem seqPrefixTestEntropy_seqOnlineAlgo_congr {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (β : ℝ) {n K : ℕ} (hn : n < K) :
    seqPrefixTestEntropy covTheta covX (seqOnlineAlgo hθ hx β K) ⟨n, hn⟩ =
      seqPrefixTestEntropy covTheta covX (seqOnlineAlgo hθ hx β (n + 1)) (Fin.last n) := by
  have hcov : seqPrefixTestCondCov covTheta covX (seqOnlineAlgo hθ hx β K) ⟨n, hn⟩ =
      seqPrefixTestCondCov covTheta covX (seqOnlineAlgo hθ hx β (n + 1)) (Fin.last n) := by
    rw [seqPrefixTestCondCov_def, seqPrefixTestCondCov_def]
    refine seqSubTestCondCov_congr_sel (S := Fin (n + 1)) covTheta covX _ _
      (seqPrefixSel (⟨n, hn⟩ : Fin K)) (seqPrefixSel (Fin.last n))
      (fun j ↦ by rw [seqPrefixSel_apply, seqPrefixSel_apply]) fun j ↦ ?_
    have h1 : seqPrefixSel (⟨n, hn⟩ : Fin K) j =
        ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt hn)⟩ :=
      Fin.ext (seqPrefixSel_apply (⟨n, hn⟩ : Fin K) j)
    have h2 : seqPrefixSel (Fin.last n) j = j := Fin.ext (seqPrefixSel_apply (Fin.last n) j)
    rw [h1, h2]
    exact seqOnlineAlgo_prefix_congr hθ hx β (Nat.succ_le_of_lt hn) j
  rw [seqPrefixTestEntropy_def, seqPrefixTestEntropy_def, seqSubTestEntropy_def,
    seqSubTestEntropy_def, ← seqPrefixTestCondCov_def, ← seqPrefixTestCondCov_def, hcov]

theorem seqOnlineAlgo_prefix_distortion_antitone {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (β : ℝ) (K : ℕ) :
    Antitone (seqPrefixTestEntropy covTheta covX (seqOnlineAlgo hθ hx β K)) :=
  seqPrefixTestEntropy_antitone hθ hx (seqOnlineAlgo hθ hx β K)

/-- Sample-size monotonicity of Algorithm 1 (`results_sequantioal.tex:159`, Figure
`DisSamplesDifRates.pdf`): adding streaming rounds never increases final test entropy. -/
theorem seqOnlineAlgo_distortion_antitone {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) :
    Antitone (fun m : ℕ ↦
      seqPrefixTestEntropy covTheta covX (seqOnlineAlgo hθ hx β (m + 1)) (Fin.last m)) := by
  intro m n hmn
  dsimp only
  have hm : m < n + 1 := Nat.lt_succ_of_le hmn
  rw [← seqPrefixTestEntropy_seqOnlineAlgo_congr hθ hx β hm]
  exact seqPrefixTestEntropy_antitone hθ hx (seqOnlineAlgo hθ hx β (n + 1))
    (show (⟨m, hm⟩ : Fin (n + 1)) ≤ Fin.last n from hmn)

end OnlineAlgorithm

/-! ### 2. Repaired Algorithm 2: Two-Pass Coordinate Descent -/

section TwoPassAlgorithm

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] in
/-- Eliminating round `l` from the joint output covariance `Σ_{T^K}` (`results_sequantioal.tex:179`)
yields the two-pass conditioned covariance `Σ_{T^{-l}}`. -/
theorem seqSubCov_ne_eq_submatrix (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) :
    seqSubCov covTheta covX A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) =
      (seqSubCov covTheta covX A id).submatrix
        (Prod.map (Subtype.val : {j : Fin K // j ≠ l} → Fin K) id)
        (Prod.map (Subtype.val : {j : Fin K // j ≠ l} → Fin K) id) := by
  ext ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  simp [seqSubCov_apply, Matrix.one_apply, Subtype.ext_iff]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Eliminating round `l` columns from `Cov(X̄_{l+1}, T^K)` yields `Cov(X̄_{l+1}, T^{-l})`. -/
theorem seqCrossMeanSubCov_ne_eq_submatrix (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix κ ι ℝ) :
    seqCrossMeanSubCov covTheta covX l A (Subtype.val : {j : Fin K // j ≠ l} → Fin K) =
      (seqCrossMeanSubCov covTheta covX l A id).submatrix id
        (Prod.map (Subtype.val : {j : Fin K // j ≠ l} → Fin K) id) := by
  ext a ⟨s, r⟩; simp [seqCrossMeanSubCov_apply]

omit [Fintype κ] in
/-- Full joint output covariance `Σ_{T^K}` agrees with `B Σ_{X^K} Bᵀ + I` for
`B = seqMeanEncoder A * seqMeanMap K` (`results_sequantioal.tex:187`). -/
theorem seqSubCov_id_eq_encoder_cov (covTheta covX : Matrix ι ι ℝ) (K : ℕ)
    (A : Fin K → Matrix κ ι ℝ) :
    (seqMeanEncoder A * seqMeanMap (ι := ι) K) * gaussianBatchSampleCov covTheta covX K *
        (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ + 1 =
      seqSubCov covTheta covX A id := by
  have h1 : (seqMeanEncoder A * seqMeanMap (ι := ι) K) * gaussianBatchSampleCov covTheta covX K *
      (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ =
      seqMeanEncoder A * seqPrefixMeanCov covTheta covX K * (seqMeanEncoder A)ᵀ := by
    calc (seqMeanEncoder A * seqMeanMap (ι := ι) K) * gaussianBatchSampleCov covTheta covX K *
          (seqMeanEncoder A * seqMeanMap (ι := ι) K)ᵀ
        = seqMeanEncoder A * (seqMeanMap (ι := ι) K * gaussianBatchSampleCov covTheta covX K *
            (seqMeanMap (ι := ι) K)ᵀ) * (seqMeanEncoder A)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = seqMeanEncoder A * seqPrefixMeanCov covTheta covX K * (seqMeanEncoder A)ᵀ := by
          rw [seqMeanMap_mul_batchSampleCov_mul_transpose]
  rw [h1]
  ext ⟨l, r₁⟩ ⟨j, r₂⟩
  rw [Matrix.add_apply, seqSubCov_apply]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hL : ∀ (x : Fin K) (b : ι),
      (seqMeanEncoder A * seqPrefixMeanCov covTheta covX K) (l, r₁) (x, b) =
        ∑ a : ι, A l r₁ a * (covTheta a b + ((max l.1 x.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b) :=
    fun x b ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [seqMeanEncoder_apply, seqPrefixMeanCov_apply]
      rw [Finset.sum_eq_single l (fun y _ hy ↦ Finset.sum_eq_zero fun a _ ↦ by
          simp [Ne.symm hy]) (fun h ↦ absurd (Finset.mem_univ l) h)]
      simp
  have hL' : ∑ x : Fin K, ∑ b : ι,
      (seqMeanEncoder A * seqPrefixMeanCov covTheta covX K) (l, r₁) (x, b) *
        (seqMeanEncoder A)ᵀ (x, b) (j, r₂) =
      ∑ x : Fin K, ∑ b : ι,
        (∑ a : ι, A l r₁ a * (covTheta a b + ((max l.1 x.1 + 1 : ℕ) : ℝ)⁻¹ * covX a b)) *
          (if j = x then A j r₂ b else 0) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hL x b]; simp [Matrix.transpose_apply, seqMeanEncoder_apply]
  rw [hL', Finset.sum_eq_single j (fun x _ hx ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [Ne.symm hx]) (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Single coordinate update at round `l` for the repaired two-pass algorithm. -/
def seqTwoPassRoundUpdate {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) :
    Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ :=
  Function.update A l (seqTwoPassOptProj hθ hx l A β)

theorem seqTwoPassRoundUpdate_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) :
    seqTwoPassRoundUpdate hθ hx l A β =
      Function.update A l (seqTwoPassOptProj hθ hx l A β) := by
  dsimp [seqTwoPassRoundUpdate]

theorem seqTwoPassRoundUpdate_self {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) :
    seqTwoPassRoundUpdate hθ hx l A β l = seqTwoPassOptProj hθ hx l A β := by
  rw [seqTwoPassRoundUpdate_def, Function.update_self]

theorem seqTwoPassRoundUpdate_ne {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} {l j : Fin K} (hjl : j ≠ l)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) :
    seqTwoPassRoundUpdate hθ hx l A β j = A j := by
  rw [seqTwoPassRoundUpdate_def, Function.update_of_ne hjl]

theorem seqTwoPassCondCov_update_eq {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) :
    seqTwoPassCondCov covTheta covX l (seqTwoPassRoundUpdate hθ hx l A β) =
      seqTwoPassCondCov covTheta covX l A := by
  rw [seqTwoPassCondCov_def, seqTwoPassCondCov_def]
  exact seqCondMeanCov_congr_sel covTheta covX rfl _ _ _ _ (fun _ ↦ rfl) fun ⟨j, hjl⟩ ↦
    seqTwoPassRoundUpdate_ne hθ hx hjl A β

theorem seqTwoPassCondTestCov_update_eq {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) :
    seqTwoPassCondTestCov covTheta covX l (seqTwoPassRoundUpdate hθ hx l A β) =
      seqTwoPassCondTestCov covTheta covX l A := by
  rw [seqTwoPassCondTestCov_def, seqTwoPassCondTestCov_def]
  exact seqCondMeanGivenTestSubCov_congr_sel covTheta covX rfl _ _ _ _ (fun _ ↦ rfl)
    fun ⟨j, hjl⟩ ↦ seqTwoPassRoundUpdate_ne hθ hx hjl A β

theorem seqTwoPassObjective_update_eq {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) (β : ℝ) (B_l : Matrix κ' ι ℝ) :
    seqTwoPassObjective covTheta covX l (seqTwoPassRoundUpdate hθ hx l A β) β B_l =
      seqTwoPassObjective covTheta covX l A β B_l := by
  rw [seqTwoPassObjective_eq_gaussianIBObjective hθ hx,
    seqTwoPassObjective_eq_gaussianIBObjective hθ hx,
    seqTwoPassCondCov_update_eq hθ hx l A β,
    seqTwoPassCondTestCov_update_eq hθ hx l A β]

theorem seqTwoPassRoundUpdate_objective_le {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (l : Fin K)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) {β : ℝ} (hβ : 0 < β) (B_l : Matrix κ' ι ℝ) :
    seqTwoPassObjective covTheta covX l (seqTwoPassRoundUpdate hθ hx l A β) β
        (seqTwoPassRoundUpdate hθ hx l A β l) ≤
      seqTwoPassObjective covTheta covX l A β B_l := by
  rw [seqTwoPassObjective_update_eq, seqTwoPassRoundUpdate_self]
  exact seqTwoPassObjective_optProj_le hθ hx l A hβ B_l

private def finLastNeEquiv (K' : ℕ) : Fin K' ≃ {j : Fin (K' + 1) // j ≠ Fin.last K'} where
  toFun j := ⟨Fin.castSucc j, (Fin.castSucc_lt_last j).ne⟩
  invFun j := ⟨j.1.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.1.2) (fun h ↦ j.2 (Fin.ext h))⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

omit [DecidableEq ι] in
theorem seqTwoPassCondCov_last_eq_seqOnlineCondCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (K' : ℕ) (A : Fin (K' + 1) → Matrix κ ι ℝ) :
    seqTwoPassCondCov covTheta covX (Fin.last K') A =
      seqOnlineCondCov covTheta covX K' (fun j ↦ A (Fin.castSucc j)) := by
  rw [seqTwoPassCondCov_def, seqOnlineCondCov_def,
    ← seqCondMeanCov_reindex hθ hx (Fin.last K') A Subtype.val (finLastNeEquiv K')]
  refine seqCondMeanCov_congr_sel covTheta covX rfl _ _ _ _ (fun _ ↦ rfl) fun j ↦ ?_
  simp [finLastNeEquiv]

theorem seqTwoPassCondTestCov_last_eq_seqOnlineCondTestCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (K' : ℕ) (A : Fin (K' + 1) → Matrix κ ι ℝ) :
    seqTwoPassCondTestCov covTheta covX (Fin.last K') A =
      seqOnlineCondTestCov covTheta covX K' (fun j ↦ A (Fin.castSucc j)) := by
  rw [seqTwoPassCondTestCov_def, seqOnlineCondTestCov_def,
    ← seqCondMeanGivenTestSubCov_reindex hθ hx (Fin.last K') A Subtype.val (finLastNeEquiv K')]
  refine seqCondMeanGivenTestSubCov_congr_sel covTheta covX rfl _ _ _ _ (fun _ ↦ rfl) fun j ↦ ?_
  simp [finLastNeEquiv]

/-- At the final round `K - 1`, two-pass conditioning on `T^{-(K-1)}` coincides with online
conditioning on `T^{<K-1}`, explaining why Algorithm 2's backward loop starts at `K - 1`. -/
theorem seqTwoPassOptProj_last_eq_seqOnlineOptProj {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) (K' : ℕ) (A : Fin (K' + 1) → Matrix κ ι ℝ)
    (β : ℝ) :
    seqTwoPassOptProj hθ hx (Fin.last K') A β =
      seqOnlineOptProj hθ hx K' (fun j ↦ A (Fin.castSucc j)) β := by
  rw [seqTwoPassOptProj_def, seqOnlineOptProj_def]
  have h1 := seqTwoPassCondCov_last_eq_seqOnlineCondCov hθ hx K' A
  have h2 := seqTwoPassCondTestCov_last_eq_seqOnlineCondTestCov hθ hx K' A
  congr 1

/-- Backward two-pass coordinate sweep updating rounds `K - 1, K - 2, ..., 0`. -/
def seqTwoPassBackwardSweep {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ :=
  ((List.finRange K).reverse).foldl (fun A' l ↦ seqTwoPassRoundUpdate hθ hx l A' β) A

theorem seqTwoPassBackwardSweep_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ) (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    seqTwoPassBackwardSweep hθ hx β A =
      ((List.finRange K).reverse).foldl (fun A' l ↦ seqTwoPassRoundUpdate hθ hx l A' β) A := by
  dsimp [seqTwoPassBackwardSweep]

theorem seqTwoPassBackwardSweep_finTwo {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) (A : Fin 2 → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    seqTwoPassBackwardSweep hθ hx β A =
      let A1 := seqTwoPassRoundUpdate hθ hx 1 A β
      seqTwoPassRoundUpdate hθ hx 0 A1 β := by
  rw [seqTwoPassBackwardSweep_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  rfl

/-- Repaired forward two-pass coordinate sweep updating rounds `0, 1, ..., K - 1` using two-pass
conditioning `T^{-l}` (preventing the literal Algorithm 2 forward overwrite bug). -/
def seqTwoPassForwardSweep {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ)
    (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ :=
  (List.finRange K).foldl (fun A' l ↦ seqTwoPassRoundUpdate hθ hx l A' β) A

theorem seqTwoPassForwardSweep_def {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ) (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    seqTwoPassForwardSweep hθ hx β A =
      (List.finRange K).foldl (fun A' l ↦ seqTwoPassRoundUpdate hθ hx l A' β) A := by
  dsimp [seqTwoPassForwardSweep]

theorem seqTwoPassForwardSweep_finTwo {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (β : ℝ) (A : Fin 2 → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    seqTwoPassForwardSweep hθ hx β A =
      let A0 := seqTwoPassRoundUpdate hθ hx 0 A β
      seqTwoPassRoundUpdate hθ hx 1 A0 β := by
  rw [seqTwoPassForwardSweep_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  rfl

/-- Repaired iterative Algorithm 2 (`results_sequantioal.tex:162-192`): initialized at the
Algorithm 1 online solution (`n = 0`), then alternating backward and repaired forward sweeps. -/
def seqTwoPassIter {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef)
    (K : ℕ) (β : ℝ) : ℕ → Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ
  | 0 => seqOnlineAlgo hθ hx β K
  | n + 1 =>
      seqTwoPassForwardSweep hθ hx β (seqTwoPassBackwardSweep hθ hx β (seqTwoPassIter hθ hx K β n))

theorem seqTwoPassIter_zero {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (K : ℕ) (β : ℝ) :
    seqTwoPassIter hθ hx K β 0 = seqOnlineAlgo hθ hx β K := by
  dsimp [seqTwoPassIter]

theorem seqTwoPassIter_succ {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) (K : ℕ) (β : ℝ) (n : ℕ) :
    seqTwoPassIter hθ hx K β (n + 1) =
      seqTwoPassForwardSweep hθ hx β
        (seqTwoPassBackwardSweep hθ hx β (seqTwoPassIter hθ hx K β n)) := by
  dsimp [seqTwoPassIter]

/-- Coordinate-wise fixed-point predicate for repaired Algorithm 2. -/
def IsSeqTwoPassFixedPoint {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ) (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) : Prop :=
  ∀ l : Fin K, A l = seqTwoPassOptProj hθ hx l A β

theorem isSeqTwoPassFixedPoint_iff {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ) (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ) :
    IsSeqTwoPassFixedPoint hθ hx β A ↔ ∀ l : Fin K, seqTwoPassRoundUpdate hθ hx l A β = A := by
  refine ⟨fun h l ↦ ?_, fun h l ↦ ?_⟩
  · rw [seqTwoPassRoundUpdate_def, Function.update_eq_self_iff]; exact (h l).symm
  · rw [← seqTwoPassRoundUpdate_self hθ hx l A β, h l]

private lemma foldl_update_eq_of_fixedPoint {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (β : ℝ) (A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ)
    (hfp : IsSeqTwoPassFixedPoint hθ hx β A) (L : List (Fin K)) :
    L.foldl (fun A' l ↦ seqTwoPassRoundUpdate hθ hx l A' β) A = A := by
  induction L with
  | nil => rfl
  | cons l L ih =>
      simp only [List.foldl_cons, (isSeqTwoPassFixedPoint_iff hθ hx β A).mp hfp l]
      exact ih

theorem IsSeqTwoPassFixedPoint.backwardSweep_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} {β : ℝ}
    {A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ} (hfp : IsSeqTwoPassFixedPoint hθ hx β A) :
    seqTwoPassBackwardSweep hθ hx β A = A := by
  rw [seqTwoPassBackwardSweep_def]
  exact foldl_update_eq_of_fixedPoint hθ hx β A hfp _

theorem IsSeqTwoPassFixedPoint.forwardSweep_eq {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} {β : ℝ}
    {A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ} (hfp : IsSeqTwoPassFixedPoint hθ hx β A) :
    seqTwoPassForwardSweep hθ hx β A = A := by
  rw [seqTwoPassForwardSweep_def]
  exact foldl_update_eq_of_fixedPoint hθ hx β A hfp _

theorem IsSeqTwoPassFixedPoint.objective_le {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} {β : ℝ}
    (hβ : 0 < β) {A : Fin K → Matrix (Fin (Fintype.card ι)) ι ℝ}
    (hfp : IsSeqTwoPassFixedPoint hθ hx β A) (l : Fin K) (B_l : Matrix κ' ι ℝ) :
    seqTwoPassObjective covTheta covX l A β (A l) ≤
      seqTwoPassObjective covTheta covX l A β B_l := by
  rw [hfp l]; exact seqTwoPassObjective_optProj_le hθ hx l A hβ B_l

end TwoPassAlgorithm

/-! ### 3. Concrete Witnesses: Two-Pass Improvement, Suboptimality, and Literal `Σ_C` Formula -/

section AlgorithmWitnesses

private lemma fin1_fin2_witness_vals (hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
    (hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef) :
    let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
    let A_on := seqOnlineAlgo hθ hx 12 2
    let A_bw := seqTwoPassBackwardSweep hθ hx 12 A_on
    let A_tp := seqTwoPassIter hθ hx 2 12 1
    (A_on 0 i0 0) ^ 2 = 4 / 3 ∧
      (A_on 1 i0 0) ^ 2 = 11 / 5 ∧
      A_bw = ![0, A_on 1] ∧
      (A_tp 0 i0 0) ^ 2 = 0 ∧
      (A_tp 1 i0 0) ^ 2 = 3 ∧
      IsSeqTwoPassFixedPoint hθ hx 12 A_tp := by
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  let instSub : Subsingleton (Fin (Fintype.card (Fin 1))) :=
    ⟨fun a b ↦ Fin.ext (by have ha := a.2; have hb := b.2; have hcard := Fintype.card_fin 1; omega)⟩
  let _ := instSub
  let A_on := seqOnlineAlgo hθ hx 12 2
  let A_bw := seqTwoPassBackwardSweep hθ hx 12 A_on
  let A_tp := seqTwoPassIter hθ hx 2 12 1
  let Z0 : Fin 0 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ := Fin.elim0
  have hA_on0_sq : (A_on 0 i0 0) ^ 2 = 4 / 3 := by
    have h0 : A_on 0 = seqOnlineOptProj hθ hx 0 Z0 12 := by
      dsimp only [A_on]
      exact seqOnlineAlgo_eq_seqOnlineOptProj hθ hx 12 0
    have hU0 : seqOnlineCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 Z0 0 0 = 2 := by
      simp [seqOnlineCondCov_def, seqCondMeanCov_def, gaussianSampleMeanCov_def,
        Matrix.mul_apply]; norm_num
    have hUX0 : seqOnlineCondTestCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 Z0 0 0 = 3 / 2 := by
      rw [seqOnlineCondTestCov_def, seqCondMeanGivenTestSubCov_def]
      have hJinv : (seqTestSubJointCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
          (Fin.snoc Z0 (0 : Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ))
          Fin.castSucc)⁻¹ =
          Matrix.of fun (p q : Fin 1 ⊕ (Fin 0 × Fin (Fintype.card (Fin 1)))) ↦
            match p, q with
            | Sum.inl _, Sum.inl _ => (1 / 2 : ℝ)
            | _, _ => 0 := by
        refine Matrix.inv_eq_right_inv ?_
        ext (a | ⟨i, _⟩) (b | ⟨j, _⟩)
        · fin_cases a; fin_cases b
          simp [Matrix.mul_apply, seqTestSubJointCov_def, gaussianTestCov_def]; norm_num
        · exact Fin.elim0 j
        · exact Fin.elim0 i
        · exact Fin.elim0 i
      rw [hJinv]
      simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_sum_type]; norm_num
    rw [h0, seqOnlineOptProj_def, seqFin1_gaussianIBOptProj_sq, hU0, hUX0]; norm_num
  have hA_on1_eq : A_on 1 = seqOnlineOptProj hθ hx 1 (fun _ : Fin 1 ↦ A_on 0) 12 := by
    dsimp only [A_on]
    rw [seqOnlineAlgo_eq_seqOnlineOptProj hθ hx 12 1]
    congr 2
  have hA_on1_sq : (A_on 1 i0 0) ^ 2 = 11 / 5 := by
    obtain ⟨hU1, hUX1⟩ := fin1_fin2_onlineCond_1 i0 (A_on 0)
    rw [hA_on0_sq] at hU1 hUX1; norm_num at hU1 hUX1
    rw [hA_on1_eq, seqOnlineOptProj_def, seqFin1_gaussianIBOptProj_sq, hU1, hUX1]; norm_num
  have hA_on_last : seqTwoPassRoundUpdate hθ hx 1 A_on 12 = A_on := by
    rw [seqTwoPassRoundUpdate_def, Function.update_eq_self_iff,
      show (1 : Fin 2) = Fin.last 1 from rfl, seqTwoPassOptProj_last_eq_seqOnlineOptProj]
    have hfn : (fun j : Fin 1 ↦ A_on (Fin.castSucc j)) = fun _ ↦ A_on 0 := by
      funext j; fin_cases j; rfl
    rw [hfn]; exact hA_on1_eq.symm
  have hA_bw0_zero : seqTwoPassOptProj hθ hx 0 A_on 12 = 0 := by
    obtain ⟨hU0, hUX0⟩ := fin1_fin2_twoPassCond_0 i0 A_on
    rw [hA_on1_sq] at hU0 hUX0; norm_num at hU0 hUX0
    rw [seqTwoPassOptProj_def]
    exact fin1_optProj_eq_zero_of_le _ _ (by rw [hU0, hUX0]; norm_num)
  have hA_bw_eq : A_bw = ![0, A_on 1] := by
    dsimp only [A_bw]
    rw [seqTwoPassBackwardSweep_finTwo, hA_on_last, seqTwoPassRoundUpdate_def, hA_bw0_zero]
    ext l r j; fin_cases l <;> rfl
  have hA_bw1_sq : (A_bw 1 i0 0) ^ 2 = 11 / 5 := by rw [hA_bw_eq]; exact hA_on1_sq
  have hA_bw_step0 : seqTwoPassRoundUpdate hθ hx 0 A_bw 12 = A_bw := by
    rw [seqTwoPassRoundUpdate_def, Function.update_eq_self_iff]
    have h0 : seqTwoPassOptProj hθ hx 0 A_bw 12 = 0 := by
      obtain ⟨hU0, hUX0⟩ := fin1_fin2_twoPassCond_0 i0 A_bw
      rw [hA_bw1_sq] at hU0 hUX0; norm_num at hU0 hUX0
      rw [seqTwoPassOptProj_def]
      exact fin1_optProj_eq_zero_of_le _ _ (by rw [hU0, hUX0]; norm_num)
    rw [h0, hA_bw_eq]; rfl
  have hA_tp_eq : A_tp = ![0, seqOnlineOptProj hθ hx 1
      (fun _ : Fin 1 ↦ (0 : Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ)) 12] := by
    dsimp only [A_tp]
    rw [seqTwoPassIter_succ, seqTwoPassIter_zero]
    change seqTwoPassForwardSweep hθ hx 12 A_bw = _
    rw [seqTwoPassForwardSweep_finTwo, hA_bw_step0, seqTwoPassRoundUpdate_def,
      show (1 : Fin 2) = Fin.last 1 from rfl, seqTwoPassOptProj_last_eq_seqOnlineOptProj]
    have hfn : (fun j : Fin 1 ↦ A_bw (Fin.castSucc j)) = fun _ ↦ 0 := by
      funext j; fin_cases j; rw [hA_bw_eq]; rfl
    rw [hfn, hA_bw_eq]; ext l r j; fin_cases l <;> simp
  have hA_tp0_sq : (A_tp 0 i0 0) ^ 2 = 0 := by rw [hA_tp_eq]; simp
  have hA_tp1_sq : (A_tp 1 i0 0) ^ 2 = 3 := by
    obtain ⟨hU1, hUX1⟩ := fin1_fin2_onlineCond_1 i0 (0 : Matrix (Fin (Fintype.card (Fin 1)))
      (Fin 1) ℝ)
    simp only [Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_div, sub_zero] at hU1 hUX1
    have hA_tp1 : A_tp 1 = seqOnlineOptProj hθ hx 1
        (fun _ : Fin 1 ↦ (0 : Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ)) 12 := by
      rw [hA_tp_eq]; rfl
    rw [hA_tp1, seqOnlineOptProj_def, seqFin1_gaussianIBOptProj_sq, hU1, hUX1]; norm_num
  have hfp : IsSeqTwoPassFixedPoint hθ hx 12 A_tp := by
    intro l; fin_cases l
    · change A_tp 0 = seqTwoPassOptProj hθ hx 0 A_tp 12
      obtain ⟨hU0, hUX0⟩ := fin1_fin2_twoPassCond_0 i0 A_tp
      rw [hA_tp1_sq] at hU0 hUX0; norm_num at hU0 hUX0
      rw [seqTwoPassOptProj_def, fin1_optProj_eq_zero_of_le _ _ (by rw [hU0, hUX0]; norm_num),
        hA_tp_eq]; rfl
    · change A_tp 1 = seqTwoPassOptProj hθ hx 1 A_tp 12
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, seqTwoPassOptProj_last_eq_seqOnlineOptProj]
      have hfn : (fun j : Fin 1 ↦ A_tp (Fin.castSucc j)) = fun _ ↦ 0 := by
        funext j; fin_cases j; rw [hA_tp_eq]; rfl
      rw [hfn, hA_tp_eq]; rfl
  exact ⟨hA_on0_sq, hA_on1_sq, hA_bw_eq, hA_tp0_sq, hA_tp1_sq, hfp⟩

/-- Concrete scalar witness (`K = 2, covTheta = 1, covX = 1, β = 12`):
- Online Algorithm 1 yields `A_on` (`a₀² = 4/3, a₁² = 11/5`, `det Σ_{T^2} = 55/6`, final
  conditional variance `V₁ = 16/11`).
- One backward sweep yields `(0, a₁)` (`det Σ_{T^2} = 43/10`).
- One full iteration `A_tp := seqTwoPassIter hθ hx 2 12 1` yields `(0, a₁')` with `a₁'² = 3` and
  `det Σ_{T^2} = 11/2`, which is a fixed point of repaired Algorithm 2 (`IsSeqTwoPassFixedPoint`)
  and achieves the exact same final distortion `V₁ = 16/11` at strictly lower total rate
  (`results_sequantioal.tex:199`, Figure `DisRatesRcrVsOnline.pdf`). -/
theorem exists_twoPass_strictly_improves_finalDistortion_rate :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 12
    ∃ (hθ : covTheta.PosDef) (hx : covX.PosDef),
      let A_on := seqOnlineAlgo hθ hx β 2
      let A_bw := seqTwoPassBackwardSweep hθ hx β A_on
      let A_tp := seqTwoPassIter hθ hx 2 β 1
      IsSeqTwoPassFixedPoint hθ hx β A_tp ∧
        (seqSubCov covTheta covX A_on id).det = 55 / 6 ∧
        (seqSubCov covTheta covX A_bw id).det = 43 / 10 ∧
        (seqSubCov covTheta covX A_tp id).det = 11 / 2 ∧
        seqPrefixTestCondCov covTheta covX A_on 1 0 0 = 16 / 11 ∧
        seqPrefixTestCondCov covTheta covX A_tp 1 0 0 = 16 / 11 ∧
        seqPrefixTestEntropy covTheta covX A_tp 1 = seqPrefixTestEntropy covTheta covX A_on 1 ∧
        seqTotalRate covTheta covX A_tp < seqTotalRate covTheta covX A_on := by
  have hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨hθ, hx, ?_⟩
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  let _ : Subsingleton (Fin (Fintype.card (Fin 1))) :=
    ⟨fun a b ↦ Fin.ext (by have ha := a.2; have hb := b.2; have hcard := Fintype.card_fin 1; omega)⟩
  obtain ⟨hA_on0_sq, hA_on1_sq, hA_bw_eq, hA_tp0_sq, hA_tp1_sq, hfp⟩ :=
    fin1_fin2_witness_vals hθ hx
  let A_on := seqOnlineAlgo hθ hx 12 2
  let A_bw := seqTwoPassBackwardSweep hθ hx 12 A_on
  let A_tp := seqTwoPassIter hθ hx 2 12 1
  have hA_bw0_sq : (A_bw 0 i0 0) ^ 2 = 0 := by rw [show A_bw = ![0, A_on 1] from hA_bw_eq]; simp
  have hA_bw1_sq : (A_bw 1 i0 0) ^ 2 = 11 / 5 := by
    rw [show A_bw = ![0, A_on 1] from hA_bw_eq]; exact hA_on1_sq
  have hdet_on : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_on id).det = 55 / 6 := by
    rw [fin1_fin2_subCov_det i0 A_on, hA_on0_sq, hA_on1_sq]; norm_num
  have hdet_bw : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_bw id).det = 43 / 10 := by
    rw [fin1_fin2_subCov_det i0 A_bw, hA_bw0_sq, hA_bw1_sq]; norm_num
  have hdet_tp : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp id).det = 11 / 2 := by
    rw [fin1_fin2_subCov_det i0 A_tp, hA_tp0_sq, hA_tp1_sq]; norm_num
  have hV_on : seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_on 1 0 0 = 16 / 11 := by
    rw [fin1_fin2_prefixTestCondCov_1 i0 A_on, hA_on0_sq, hA_on1_sq]; norm_num
  have hV_tp : seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp 1 0 0 = 16 / 11 := by
    rw [fin1_fin2_prefixTestCondCov_1 i0 A_tp, hA_tp0_sq, hA_tp1_sq]; norm_num
  have hdist_eq : seqPrefixTestEntropy (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp 1 =
      seqPrefixTestEntropy 1 1 A_on 1 := by
    rw [seqPrefixTestEntropy_def, seqPrefixTestEntropy_def, seqSubTestEntropy_def,
      seqSubTestEntropy_def, ← seqPrefixTestCondCov_def, ← seqPrefixTestCondCov_def,
      Matrix.det_fin_one, Matrix.det_fin_one, hV_tp, hV_on]
  have hrate_lt : seqTotalRate (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp <
      seqTotalRate 1 1 A_on := by
    rw [seqTotalRate_eq_half_log_det_seqSubCov hθ hx,
      seqTotalRate_eq_half_log_det_seqSubCov hθ hx, hdet_tp, hdet_on]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨hfp, hdet_on, hdet_bw, hdet_tp, hV_on, hV_tp, hdist_eq, hrate_lt⟩

/-- Concrete scalar witness (`K = 2, covTheta = 1, covX = 1, β = 12`): the two-pass fixed point
`A_tp := seqTwoPassIter hθ hx 2 12 1` (`det = 11/2`, `V₀ = 2, V₁ = 16/11`, `V₀ V₁ = 32/11`) is
strictly dominated by `A_alt = ![1, 1]` (`det = 21/4 < 11/2`, `V₀ = 5/3, V₁ = 32/21`,
`V₀ V₁ = 160/63 < 32/11`) simultaneously on total rate, total distortion, and both comprehensive
objectives (`results_sequantioal.tex:201`, Figure `CompareRcrComprehensive.pdf`). -/
theorem exists_counterexample_twoPass_strictly_suboptimal :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 12
    let A_alt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![(1 : ℝ) • 1, (1 : ℝ) • 1]
    ∃ (hθ : covTheta.PosDef) (hx : covX.PosDef),
      let A_tp := seqTwoPassIter hθ hx 2 β 1
      (seqSubCov covTheta covX A_tp id).det = 11 / 2 ∧
        (seqSubCov covTheta covX A_alt id).det = 21 / 4 ∧
        seqTotalRate covTheta covX A_alt < seqTotalRate covTheta covX A_tp ∧
        seqTotalDistortion covTheta covX A_alt < seqTotalDistortion covTheta covX A_tp ∧
        seqComprehensiveObjective covTheta covX β A_alt <
          seqComprehensiveObjective covTheta covX β A_tp ∧
        seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A_tp <
          seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A_alt := by
  have hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨hθ, hx, ?_⟩
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  let _ : Subsingleton (Fin (Fintype.card (Fin 1))) :=
    ⟨fun a b ↦ Fin.ext (by have ha := a.2; have hb := b.2; have hcard := Fintype.card_fin 1; omega)⟩
  obtain ⟨_, _, _, htp0, htp1, _⟩ := fin1_fin2_witness_vals hθ hx
  let A_tp := seqTwoPassIter hθ hx 2 12 1
  let A_alt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![(1 : ℝ) • 1, (1 : ℝ) • 1]
  have hdet_tp : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp id).det = 11 / 2 := by
    rw [fin1_fin2_subCov_det i0 A_tp, htp0, htp1]; norm_num
  have halt0 : (A_alt 0 (0 : Fin 1) 0) ^ 2 = 1 := by simp [A_alt]
  have halt1 : (A_alt 1 (0 : Fin 1) 0) ^ 2 = 1 := by simp [A_alt]
  have hdet_alt : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_alt id).det = 21 / 4 := by
    rw [fin1_fin2_subCov_det (0 : Fin 1) A_alt, halt0, halt1]; norm_num
  have hrate_lt : seqTotalRate (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_alt <
      seqTotalRate 1 1 A_tp := by
    rw [seqTotalRate_eq_half_log_det_seqSubCov hθ hx,
      seqTotalRate_eq_half_log_det_seqSubCov hθ hx, hdet_alt, hdet_tp]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hVtp0 : seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp 0 0 0 = 2 := by
    rw [fin1_fin2_prefixTestCondCov_0 i0 A_tp, htp0]; norm_num
  have hVtp1 : seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp 1 0 0 = 16 / 11 := by
    rw [fin1_fin2_prefixTestCondCov_1 i0 A_tp, htp0, htp1]; norm_num
  have hValt0 : seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_alt 0 0 0 = 5 / 3 := by
    rw [fin1_fin2_prefixTestCondCov_0 (0 : Fin 1) A_alt, halt0]; norm_num
  have hValt1 : seqPrefixTestCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_alt 1 0 0 = 32 / 21 := by
    rw [fin1_fin2_prefixTestCondCov_1 (0 : Fin 1) A_alt, halt0, halt1]; norm_num
  have hc_pos : (2 * Real.pi * Real.exp 1 : ℝ) ≠ 0 := by positivity
  have hdist_tp : seqTotalDistortion (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_tp =
      Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (32 / 11) := by
    have hlog2 := Real.log_mul hc_pos (by norm_num : (2 : ℝ) ≠ 0)
    have hlog16 := Real.log_mul hc_pos (by norm_num : (16 / 11 : ℝ) ≠ 0)
    have hprod : Real.log (2 : ℝ) + Real.log (16 / 11 : ℝ) = Real.log (32 / 11 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [seqTotalDistortion_def, Fin.sum_univ_two, seqPrefixTestEntropy_def,
      seqPrefixTestEntropy_def, seqSubTestEntropy_def, seqSubTestEntropy_def,
      ← seqPrefixTestCondCov_def, ← seqPrefixTestCondCov_def, Matrix.det_fin_one,
      Matrix.det_fin_one, hVtp0, hVtp1, Fintype.card_fin, pow_one, hlog2, hlog16]
    linarith [hprod]
  have hdist_alt : seqTotalDistortion (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_alt =
      Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (160 / 63) := by
    have hlog5 := Real.log_mul hc_pos (by norm_num : (5 / 3 : ℝ) ≠ 0)
    have hlog32 := Real.log_mul hc_pos (by norm_num : (32 / 21 : ℝ) ≠ 0)
    have hprod : Real.log (5 / 3 : ℝ) + Real.log (32 / 21 : ℝ) = Real.log (160 / 63 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [seqTotalDistortion_def, Fin.sum_univ_two, seqPrefixTestEntropy_def,
      seqPrefixTestEntropy_def, seqSubTestEntropy_def, seqSubTestEntropy_def,
      ← seqPrefixTestCondCov_def, ← seqPrefixTestCondCov_def, Matrix.det_fin_one,
      Matrix.det_fin_one, hValt0, hValt1, Fintype.card_fin, pow_one, hlog5, hlog32]
    linarith [hprod]
  have hdist_lt : seqTotalDistortion (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 A_alt <
      seqTotalDistortion 1 1 A_tp := by
    have hlog_lt : Real.log (160 / 63 : ℝ) < Real.log (32 / 11 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [hdist_alt, hdist_tp]; linarith
  have hobj_lt : seqComprehensiveObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 12 A_alt <
      seqComprehensiveObjective 1 1 12 A_tp := by
    rw [seqComprehensiveObjective_eq_sum_entropy, seqComprehensiveObjective_eq_sum_entropy]
    linarith
  have hw_lt : seqComprehensiveWeightedObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (fun _ ↦ (12 : ℝ)⁻¹) A_tp <
      seqComprehensiveWeightedObjective 1 1 (fun _ ↦ (12 : ℝ)⁻¹) A_alt := by
    have h1 := seqComprehensiveObjective_eq_weighted (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (by norm_num : (12 : ℝ) ≠ 0) A_tp
    have h2 := seqComprehensiveObjective_eq_weighted (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (by norm_num : (12 : ℝ) ≠ 0) A_alt
    linarith
  exact ⟨hdet_tp, hdet_alt, hrate_lt, hdist_lt, hobj_lt, hw_lt⟩

/-- Concrete scalar witness (`K = 2, covTheta = 1, covX = 1, A₀ = 2 • 1`): the literal cross
covariance formula printed in Algorithms 1 and 2 (`results_sequantioal.tex:139, 171`) at `k = 2`
evaluates to `(covX + covTheta) * A₀ = 4` instead of `covTheta + 2⁻¹ • covX = 3`, producing a
non-positive-semidefinite Schur complement `(-5/18) • 1`, whereas `seqCrossMeanSubCov` yields `3`
and the positive-definite conditional covariance `(1/2) • 1`. -/
theorem exists_counterexample_seq_algo_literal_crossCov :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![(2 : ℝ) • 1, 0]
    let A_prev : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ A 0
    let covCLit : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ :=
      Matrix.of fun a (_, r) ↦ ((covX + ((2 - 1 : ℕ) : ℝ) • covTheta) * (A 0)ᵀ) a r
    let covT0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ :=
      seqSubCov covTheta covX (Fin.snoc A_prev 0) Fin.castSucc
    let covLit : Matrix (Fin 1) (Fin 1) ℝ :=
      gaussianSampleMeanCov covTheta covX 2 - covCLit * covT0⁻¹ * covCLitᵀ
    ∃ (_hθ : covTheta.PosDef) (_hx : covX.PosDef),
      covLit = (-5 / 18 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
        ¬ covLit.PosSemidef ∧
        seqCrossMeanSubCov covTheta covX 1 (Fin.snoc A_prev 0) Fin.castSucc =
          Matrix.of (fun _ _ ↦ (3 : ℝ)) ∧
        seqOnlineCondCov covTheta covX 1 A_prev =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
        (seqOnlineCondCov covTheta covX 1 A_prev).PosDef := by
  have hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨hθ, hx, ?_⟩
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![(2 : ℝ) • 1, 0]
  let A_prev : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ A 0
  let covCLit : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ :=
    Matrix.of fun a (_, r) ↦
      (((1 : Matrix (Fin 1) (Fin 1) ℝ) +
        ((2 - 1 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (A 0)ᵀ) a r
  have hT0_inv : (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (Fin.snoc A_prev 0) Fin.castSucc)⁻¹ = Matrix.of fun _ _ ↦ (9 : ℝ)⁻¹ := by
    refine subsingleton_mat_inv_eq ((0 : Fin 1), (0 : Fin 1)) _ 9 (by norm_num) ?_
    simp [seqSubCov_apply, A_prev, A, Matrix.mul_apply]; norm_num
  have hlit_eq : gaussianSampleMeanCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 2 -
      covCLit * (seqSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Fin.snoc A_prev 0) Fin.castSucc)⁻¹ *
        covCLitᵀ =
      (-5 / 18 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hT0_inv]
    ext i j; fin_cases i; fin_cases j
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_prod_type, Function.swap,
      covCLit, A]
    norm_num
  have hnot_psd : ¬ ((-5 / 18 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    simp [dotProduct, Matrix.mulVec] at hq; linarith
  have hC_true : seqCrossMeanSubCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
      (Fin.snoc A_prev 0) Fin.castSucc = Matrix.of (fun _ _ ↦ (3 : ℝ)) := by
    ext a ⟨s, r⟩; fin_cases a; fin_cases s; fin_cases r
    simp [seqCrossMeanSubCov_apply, A_prev, A, Matrix.mul_apply]; norm_num
  have hU_true : seqOnlineCondCov (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 A_prev =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := (fin1_fin2_onlineCond_1 (0 : Fin 1) (A 0)).1
    have ha0 : (A 0 (0 : Fin 1) 0) ^ 2 = 4 := by simp [A]; norm_num
    rw [ha0] at h; norm_num at h
    exact seqFin1_eq_smul_one h
  refine ⟨hlit_eq, ?_, hC_true, hU_true, ?_⟩
  · rw [hlit_eq]; exact hnot_psd
  · rw [hU_true]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Concrete scalar witness (`K = 2, covTheta = 1, covX = 1, β = 12`): starting from the
two-pass fixed point `A_tp := seqTwoPassIter hθ hx 2 12 1` (`a₀² = 0, a₁² = 3`), the repaired
Algorithm 2 forward sweep preserves `A_tp` (`seqTwoPassForwardSweep hθ hx β A_tp = A_tp`), whereas
the literal Algorithm 2 forward loop (`results_sequantioal.tex:168-176`, specifically `:174`),
which re-runs the online pass `seqOnlineAlgo hθ hx β 2`, overwrites `A_tp` with `A_on ≠ A_tp`,
strictly worsening the round-0 two-pass objective `seqTwoPassObjective` and strictly increasing
`seqTotalRate` at identical final distortion. -/
theorem exists_counterexample_seq_algo2_literal_forwardSweep :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 12
    ∃ (hθ : covTheta.PosDef) (hx : covX.PosDef),
      let A_tp := seqTwoPassIter hθ hx 2 β 1
      let A_on := seqOnlineAlgo hθ hx β 2
      seqTwoPassForwardSweep hθ hx β A_tp = A_tp ∧
        A_on ≠ A_tp ∧
        seqTwoPassObjective covTheta covX 0 A_tp β (A_tp 0) <
          seqTwoPassObjective covTheta covX 0 A_tp β (A_on 0) ∧
        seqPrefixTestEntropy covTheta covX A_tp 1 = seqPrefixTestEntropy covTheta covX A_on 1 ∧
        seqTotalRate covTheta covX A_tp < seqTotalRate covTheta covX A_on := by
  obtain ⟨hθ, hx, _, _, _, _, _, _, hdist_eq, hrate_lt⟩ :=
    exists_twoPass_strictly_improves_finalDistortion_rate
  refine ⟨hθ, hx, ?_⟩
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  let _ : Subsingleton (Fin (Fintype.card (Fin 1))) :=
    ⟨fun a b ↦ Fin.ext (by have ha := a.2; have hb := b.2; have hcard := Fintype.card_fin 1; omega)⟩
  obtain ⟨hon0_sq, _, _, htp0_sq, htp1_sq, hfp⟩ := fin1_fin2_witness_vals hθ hx
  let A_tp := seqTwoPassIter hθ hx 2 12 1
  let A_on := seqOnlineAlgo hθ hx 12 2
  have hne : A_on ≠ A_tp := fun heq ↦ by
    have hsq := congrArg (fun f ↦ (f 0 i0 0) ^ 2) heq
    rw [hon0_sq, htp0_sq] at hsq
    norm_num at hsq
  have hA_tp0 : A_tp 0 = 0 := by
    have hz : A_tp 0 i0 0 = 0 := sq_eq_zero_iff.mp htp0_sq
    ext r j; fin_cases j
    rw [Subsingleton.elim r i0]; exact hz
  have hlhs : seqTwoPassObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A_tp 12 (A_tp 0) = 0 := by
    rw [hA_tp0, seqTwoPassObjective_eq_gaussianIBObjective hθ hx, gaussianIBObjective_def,
      gaussianLinearRate_zero, gaussianLinearRelInfo_zero, mul_zero, sub_zero]
  obtain ⟨hU, hUX⟩ := fin1_fin2_twoPassCond_0 i0 A_tp
  rw [htp1_sq] at hU hUX; norm_num at hU hUX
  have hsum_on : ∑ r : Fin (Fintype.card (Fin 1)), (A_on 0 r 0) ^ 2 = 4 / 3 := by
    rw [Finset.sum_eq_single i0
      (fun r _ hr ↦ absurd (Subsingleton.elim r i0) hr)
      (fun h ↦ absurd (Finset.mem_univ i0) h), hon0_sq]
  have hrhs : seqTwoPassObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A_tp 12 (A_on 0) =
      2⁻¹ * (Real.log (67 / 33) - 12 * Real.log (67 / 66)) := by
    rw [seqTwoPassObjective_eq_gaussianIBObjective hθ hx, gaussianIBObjective_def,
      gaussianLinearRelInfo_def, seqFin1_eq_smul_one hU, seqFin1_eq_smul_one hUX,
      seqFin1_gaussianLinearRate, seqFin1_gaussianLinearRate, hsum_on]
    have hlog_eq : Real.log (67 / 66 : ℝ) = Real.log (67 / 33) - Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    norm_num; rw [hlog_eq]; ring
  have hobj_lt : seqTwoPassObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 0 A_tp 12 (A_tp 0) <
      seqTwoPassObjective 1 1 0 A_tp 12 (A_on 0) := by
    have hpow : 12 * Real.log (67 / 66 : ℝ) < Real.log (67 / 33 : ℝ) := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
      exact Real.log_lt_log (by positivity) (by norm_num)
    rw [hlhs, hrhs]; linarith
  exact ⟨hfp.forwardSweep_eq hθ hx, hne, hobj_lt, hdist_eq, hrate_lt⟩

end AlgorithmWitnesses

end Papers.arxiv_1810_11499

end
