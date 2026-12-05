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

public import Papers.arxiv_1810_11499.SequentialPrefix

/-!
# Gaussian Sequential Data: Comprehensive Formulation, Distortion-Rate, and Greedy Suboptimality

Formalization of the comprehensive sequential distortion-rate problem, weighted Lagrangian,
telescoping total rate, online distortion-rate formulation, and concrete suboptimality witness
showing that greedy online encoding is strictly suboptimal for the comprehensive objective
(`problem_setting.tex:62-84`, `results_sequantioal.tex:6-18, 96-104`, Figure `CompareStream.pdf`)
of Farajiparvar, Beirami, and Nokleby, *Information Bottleneck Methods for Distributed Learning*
(`arXiv:1810.11499v1`), proved under standard Lean axioms.

## Main declarations

- **Total rate, distortion, and comprehensive Lagrangians**: `seqTotalRate`,
  `seqTotalRate_nonneg`, `seqTotalRate_eq_half_log_det_seqSubCov`, `seqTotalDistortion`,
  `seqTotalDistortion_ge_sum_condSampleMeanEntropy`, `sum_seqPrefixTestRelInfo_eq`,
  `seqComprehensiveWeightedObjective`, `seqComprehensiveObjective`,
  `seqComprehensiveObjective_eq_sum_entropy`, `seqComprehensiveObjective_eq_weighted`.
- **Sequential distortion-rate functions**: `seqComprehensiveDistortionRate`,
  `seqComprehensiveDistortionRate_le_of_feasible`, `le_seqComprehensiveDistortionRate`,
  `seqComprehensiveTotalDistortionRate`, `seqComprehensiveTotalDistortionRate_le_of_feasible`,
  `le_seqComprehensiveTotalDistortionRate`,
  `seqComprehensiveTotalDistortionRate_le_comprehensiveDistortionRate`,
  `seqOnlineDistortionRate`, `seqOnlineDistortionRate_le_of_feasible`,
  `le_seqOnlineDistortionRate`, `seqPrefixTestEntropy_snoc_eq_sub_seqOnlineRelInfo`.
- **Greedy online suboptimality witness**:
  `exists_counterexample_greedy_online_strictly_suboptimal`.
-/

public section

noncomputable section

namespace Papers.arxiv_1810_11499

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped BigOperators Matrix MatrixOrder Kronecker

/-! ### Private Matrix Evaluation Helpers -/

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

private lemma fin1_seqSubCov_det_pos_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) {n : ℕ} (hn : n ≤ K) :
    0 < (seqSubCov covTheta covX A (fun j : Fin n ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩)).det := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    rw [Matrix.det_eq_one_of_card_eq_zero (by simp)]; exact one_pos
  · let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact (posDef_seqSubCov hθ hx A _).det_pos

end PrivateHelpers

/-! ### 1. Total Rate, Total Distortion, and Comprehensive Lagrangians -/

section ComprehensiveObjectives

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Total causal sequential rate `∑ m, I(X̄_{m+1}; T_m | T^{<m})`. -/
def seqTotalRate (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) : ℝ :=
  ∑ m : Fin K, seqRoundRate covTheta covX A m

theorem seqTotalRate_def (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) :
    seqTotalRate covTheta covX A = ∑ m : Fin K, seqRoundRate covTheta covX A m := by
  dsimp [seqTotalRate]

theorem seqTotalRate_nonneg {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) :
    0 ≤ seqTotalRate covTheta covX A := by
  rw [seqTotalRate_def]
  exact Finset.sum_nonneg fun m _ ↦ seqRoundRate_nonneg hθ hx A m

/-- Telescoping total rate identity (`results_sequantioal.tex:6-18`):
`∑ m, I(X̄_{m+1}; T_m | T^{<m}) = (1/2) log det Σ_{T^K}`. -/
theorem seqTotalRate_eq_half_log_det_seqSubCov {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) :
    seqTotalRate covTheta covX A =
      2⁻¹ * Real.log (seqSubCov covTheta covX A id).det := by
  have hprefix : ∀ (n : ℕ) (hn : n ≤ K),
      (∑ m : Fin n, seqRoundRate covTheta covX A ⟨m.1, lt_of_lt_of_le m.2 hn⟩) =
        2⁻¹ * Real.log (seqSubCov covTheta covX A
          (fun j : Fin n ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩)).det := by
    intro n; induction n with
    | zero =>
        intro hn
        simp [Matrix.det_eq_one_of_card_eq_zero (by simp : Fintype.card (Fin 0 × κ) = 0)]
    | succ n ih =>
        intro hn
        have hn_le : n ≤ K := Nat.le_of_lt hn
        have hstep := seqRoundRate_eq_half_log_det_div hθ hx A ⟨n, hn⟩
        have hsb : seqSubCov covTheta covX A (seqStrictlyBeforeSel (⟨n, hn⟩ : Fin K)) =
            seqSubCov covTheta covX A (fun j : Fin n ↦ ⟨j.1, lt_of_lt_of_le j.2 hn_le⟩) := by
          congr 1; funext j; exact Fin.ext (seqStrictlyBeforeSel_apply _ j)
        have hsp : seqSubCov covTheta covX A (seqPrefixSel (⟨n, hn⟩ : Fin K)) =
            seqSubCov covTheta covX A (fun j : Fin (n + 1) ↦ ⟨j.1, lt_of_lt_of_le j.2 hn⟩) := by
          congr 1; funext j; exact Fin.ext (seqPrefixSel_apply _ j)
        have hd₀ := fin1_seqSubCov_det_pos_submatrix hθ hx A hn_le
        have hd₁ := fin1_seqSubCov_det_pos_submatrix hθ hx A hn
        rw [Fin.sum_univ_castSucc]
        have hinit : (∑ x : Fin n, seqRoundRate covTheta covX A
            ⟨(Fin.castSucc x).1, lt_of_lt_of_le (Fin.castSucc x).2 hn⟩) =
            ∑ m : Fin n, seqRoundRate covTheta covX A ⟨m.1, lt_of_lt_of_le m.2 hn_le⟩ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
        have hlast_idx : (⟨(Fin.last n).1, lt_of_lt_of_le (Fin.last n).2 hn⟩ : Fin K) = ⟨n, hn⟩ :=
          Fin.ext (Fin.val_last n)
        rw [hinit, hlast_idx, ih hn_le, hstep, hsb, hsp, Real.log_div hd₁.ne' hd₀.ne']; ring
  rw [seqTotalRate_def]
  have hid : (fun j : Fin K ↦ (⟨j.1, lt_of_lt_of_le j.2 le_rfl⟩ : Fin K)) = id :=
    funext fun j ↦ Fin.ext rfl
  simpa only [hid] using hprefix K le_rfl

/-- Total sequential distortion `∑ m, h(X | T^{≤ m})` (`problem_setting.tex:66`). -/
def seqTotalDistortion (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) : ℝ :=
  ∑ m : Fin K, seqPrefixTestEntropy covTheta covX A m

theorem seqTotalDistortion_def (covTheta covX : Matrix ι ι ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) :
    seqTotalDistortion covTheta covX A = ∑ m : Fin K, seqPrefixTestEntropy covTheta covX A m := by
  dsimp [seqTotalDistortion]

theorem seqTotalDistortion_ge_sum_condSampleMeanEntropy {covTheta covX : Matrix ι ι ℝ}
    (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) :
    (∑ m : Fin K, gaussianTestCondSampleMeanEntropy covTheta covX (m.1 + 1)) ≤
      seqTotalDistortion covTheta covX A := by
  rw [seqTotalDistortion_def]
  exact Finset.sum_le_sum fun m _ ↦ seqPrefixTestEntropy_ge_condSampleMeanEntropy hθ hx A m

theorem sum_seqPrefixTestRelInfo_eq (covTheta covX : Matrix ι ι ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) :
    (∑ m : Fin K, seqPrefixTestRelInfo covTheta covX A m) =
      (K : ℝ) * gaussianBatchTestEntropy covTheta covX - seqTotalDistortion covTheta covX A := by
  simp_rw [seqPrefixTestRelInfo_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, seqTotalDistortion_def]

/-- Weighted comprehensive variational objective (`problem_setting.tex:72`,
`results_sequantioal.tex:13`): `∑ m, (I(X; T^{≤ m}) - α_m I(X̄_{m+1}; T_m | T^{<m}))`
(to be maximized). -/
def seqComprehensiveWeightedObjective (covTheta covX : Matrix ι ι ℝ) {K : ℕ} (α : Fin K → ℝ)
    (A : Fin K → Matrix κ ι ℝ) : ℝ :=
  ∑ m : Fin K, (seqPrefixTestRelInfo covTheta covX A m - α m * seqRoundRate covTheta covX A m)

theorem seqComprehensiveWeightedObjective_def (covTheta covX : Matrix ι ι ℝ) {K : ℕ}
    (α : Fin K → ℝ) (A : Fin K → Matrix κ ι ℝ) :
    seqComprehensiveWeightedObjective covTheta covX α A =
      ∑ m : Fin K,
        (seqPrefixTestRelInfo covTheta covX A m - α m * seqRoundRate covTheta covX A m) := by
  dsimp [seqComprehensiveWeightedObjective]

/-- Uniform-tradeoff comprehensive IB Lagrangian `∑ m, I(X̄_{m+1}; T_m | T^{<m}) - β ∑ m,
I(X; T^{≤ m})` (to be minimized). -/
def seqComprehensiveObjective (covTheta covX : Matrix ι ι ℝ) (β : ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) : ℝ :=
  seqTotalRate covTheta covX A - β * ∑ m : Fin K, seqPrefixTestRelInfo covTheta covX A m

theorem seqComprehensiveObjective_def (covTheta covX : Matrix ι ι ℝ) (β : ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) :
    seqComprehensiveObjective covTheta covX β A =
      seqTotalRate covTheta covX A - β * ∑ m : Fin K, seqPrefixTestRelInfo covTheta covX A m := by
  dsimp [seqComprehensiveObjective]

theorem seqComprehensiveObjective_eq_sum_entropy (covTheta covX : Matrix ι ι ℝ) (β : ℝ) {K : ℕ}
    (A : Fin K → Matrix κ ι ℝ) :
    seqComprehensiveObjective covTheta covX β A =
      seqTotalRate covTheta covX A + β * seqTotalDistortion covTheta covX A -
        β * ((K : ℝ) * gaussianBatchTestEntropy covTheta covX) := by
  rw [seqComprehensiveObjective_def, sum_seqPrefixTestRelInfo_eq]; ring

theorem seqComprehensiveObjective_eq_weighted (covTheta covX : Matrix ι ι ℝ) {β : ℝ}
    (hβ : β ≠ 0) {K : ℕ} (A : Fin K → Matrix κ ι ℝ) :
    seqComprehensiveObjective covTheta covX β A =
      -β * seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A := by
  have h1 : -β * seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A =
      -β * (∑ m : Fin K, seqPrefixTestRelInfo covTheta covX A m) +
        (β * β⁻¹) * ∑ m : Fin K, seqRoundRate covTheta covX A m := by
    rw [seqComprehensiveWeightedObjective_def, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [h1, mul_inv_cancel₀ hβ, one_mul, seqComprehensiveObjective_def, seqTotalRate_def]; ring

end ComprehensiveObjectives

/-! ### 2. Comprehensive and Online Distortion-Rate Functions -/

section SequentialDistortionRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Comprehensive sequential distortion-rate function (`problem_setting.tex:66`) under
per-round causal rate budgets `R : Fin K → ℝ` and feature space `κ`. -/
def seqComprehensiveDistortionRate (covTheta covX : Matrix ι ι ℝ) (κ : Type*)
    [Fintype κ] [DecidableEq κ] {K : ℕ} (R : Fin K → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ A : Fin K → Matrix κ ι ℝ,
    (∀ m : Fin K, seqRoundRate covTheta covX A m ≤ R m) ∧
      seqTotalDistortion covTheta covX A = d}

theorem seqComprehensiveDistortionRate_def (covTheta covX : Matrix ι ι ℝ) (κ : Type*)
    [Fintype κ] [DecidableEq κ] {K : ℕ} (R : Fin K → ℝ) :
    seqComprehensiveDistortionRate covTheta covX κ R =
      sInf {d : ℝ | ∃ A : Fin K → Matrix κ ι ℝ,
        (∀ m : Fin K, seqRoundRate covTheta covX A m ≤ R m) ∧
          seqTotalDistortion covTheta covX A = d} := by
  dsimp [seqComprehensiveDistortionRate]

theorem seqComprehensiveDistortionRate_le_of_feasible {κ : Type*} [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ}
    {R : Fin K → ℝ} {A : Fin K → Matrix κ ι ℝ}
    (hR : ∀ m : Fin K, seqRoundRate covTheta covX A m ≤ R m) :
    seqComprehensiveDistortionRate covTheta covX κ R ≤ seqTotalDistortion covTheta covX A := by
  rw [seqComprehensiveDistortionRate_def]
  refine csInf_le ⟨∑ m : Fin K, gaussianTestCondSampleMeanEntropy covTheta covX (m.1 + 1), ?_⟩
    ⟨A, hR, rfl⟩
  rintro _ ⟨A', _, rfl⟩
  exact seqTotalDistortion_ge_sum_condSampleMeanEntropy hθ hx A'

theorem le_seqComprehensiveDistortionRate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} {K : ℕ} {R : Fin K → ℝ} {B : ℝ}
    (hfeas : ∃ A : Fin K → Matrix κ ι ℝ, ∀ m : Fin K, seqRoundRate covTheta covX A m ≤ R m)
    (hbound : ∀ A : Fin K → Matrix κ ι ℝ,
      (∀ m : Fin K, seqRoundRate covTheta covX A m ≤ R m) →
        B ≤ seqTotalDistortion covTheta covX A) :
    B ≤ seqComprehensiveDistortionRate covTheta covX κ R := by
  rcases hfeas with ⟨A₀, hA₀⟩
  rw [seqComprehensiveDistortionRate_def]
  refine le_csInf ⟨_, A₀, hA₀, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩; exact hbound A hA

/-- Comprehensive sequential distortion-rate function under total causal rate budget `R_tot`
(`results_sequantioal.tex:97`, Figure `CompareStream.pdf`). -/
def seqComprehensiveTotalDistortionRate (covTheta covX : Matrix ι ι ℝ) (κ : Type*)
    [Fintype κ] [DecidableEq κ] (K : ℕ) (R_tot : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ A : Fin K → Matrix κ ι ℝ,
    seqTotalRate covTheta covX A ≤ R_tot ∧ seqTotalDistortion covTheta covX A = d}

theorem seqComprehensiveTotalDistortionRate_def (covTheta covX : Matrix ι ι ℝ) (κ : Type*)
    [Fintype κ] [DecidableEq κ] (K : ℕ) (R_tot : ℝ) :
    seqComprehensiveTotalDistortionRate covTheta covX κ K R_tot =
      sInf {d : ℝ | ∃ A : Fin K → Matrix κ ι ℝ,
        seqTotalRate covTheta covX A ≤ R_tot ∧ seqTotalDistortion covTheta covX A = d} := by
  dsimp [seqComprehensiveTotalDistortionRate]

theorem seqComprehensiveTotalDistortionRate_le_of_feasible {κ : Type*} [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {K : ℕ} {R_tot : ℝ}
    {A : Fin K → Matrix κ ι ℝ} (hR : seqTotalRate covTheta covX A ≤ R_tot) :
    seqComprehensiveTotalDistortionRate covTheta covX κ K R_tot ≤
      seqTotalDistortion covTheta covX A := by
  rw [seqComprehensiveTotalDistortionRate_def]
  refine csInf_le ⟨∑ m : Fin K, gaussianTestCondSampleMeanEntropy covTheta covX (m.1 + 1), ?_⟩
    ⟨A, hR, rfl⟩
  rintro _ ⟨A', _, rfl⟩
  exact seqTotalDistortion_ge_sum_condSampleMeanEntropy hθ hx A'

theorem le_seqComprehensiveTotalDistortionRate {κ : Type*} [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} {K : ℕ} {R_tot B : ℝ}
    (hfeas : ∃ A : Fin K → Matrix κ ι ℝ, seqTotalRate covTheta covX A ≤ R_tot)
    (hbound : ∀ A : Fin K → Matrix κ ι ℝ,
      seqTotalRate covTheta covX A ≤ R_tot → B ≤ seqTotalDistortion covTheta covX A) :
    B ≤ seqComprehensiveTotalDistortionRate covTheta covX κ K R_tot := by
  rcases hfeas with ⟨A₀, hA₀⟩
  rw [seqComprehensiveTotalDistortionRate_def]
  refine le_csInf ⟨_, A₀, hA₀, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩; exact hbound A hA

theorem seqComprehensiveTotalDistortionRate_le_comprehensiveDistortionRate
    {κ : Type*} [Fintype κ] [DecidableEq κ] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {K : ℕ} {R : Fin K → ℝ} {R_tot : ℝ} (hsum : ∑ m : Fin K, R m ≤ R_tot)
    (hfeas : ∃ A : Fin K → Matrix κ ι ℝ, ∀ m : Fin K, seqRoundRate covTheta covX A m ≤ R m) :
    seqComprehensiveTotalDistortionRate covTheta covX κ K R_tot ≤
      seqComprehensiveDistortionRate covTheta covX κ R := by
  refine le_seqComprehensiveDistortionRate hfeas fun A hA ↦ ?_
  exact seqComprehensiveTotalDistortionRate_le_of_feasible hθ hx
    (by rw [seqTotalRate_def]; exact (Finset.sum_le_sum fun m _ ↦ hA m).trans hsum)

/-- Exact identity relating prefix test entropy at the final round of `Fin.snoc A_prev A_m` to
prior conditional test entropy minus online conditional relevant information. -/
theorem seqPrefixTestEntropy_snoc_eq_sub_seqOnlineRelInfo {κ : Type*} [Fintype κ] [DecidableEq κ]
    {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef) (hx : covX.PosDef) {m : ℕ}
    (A_prev : Fin m → Matrix κ ι ℝ) (A_m : Matrix κ ι ℝ) :
    seqPrefixTestEntropy covTheta covX (Fin.snoc A_prev A_m) (Fin.last m) =
      seqSubTestEntropy covTheta covX (Fin.snoc A_prev (0 : Matrix κ ι ℝ)) Fin.castSucc -
        seqOnlineRelInfo covTheta covX m A_prev A_m := by
  let A : Fin (m + 1) → Matrix κ ι ℝ := Fin.snoc A_prev A_m
  let A₀ : Fin (m + 1) → Matrix κ ι ℝ := Fin.snoc A_prev (0 : Matrix κ ι ℝ)
  have hrel := seqRoundRelInfo_eq_sub_entropy hθ hx A (Fin.last m)
  have hsb : seqSubTestEntropy covTheta covX A (seqStrictlyBeforeSel (Fin.last m)) =
      seqSubTestEntropy covTheta covX A₀ Fin.castSucc := by
    have hcov : seqSubTestCondCov covTheta covX A (seqStrictlyBeforeSel (Fin.last m)) =
        seqSubTestCondCov covTheta covX A₀ Fin.castSucc := by
      refine seqSubTestCondCov_congr_sel covTheta covX A A₀
        (seqStrictlyBeforeSel (Fin.last m)) Fin.castSucc
        (fun j ↦ seqStrictlyBeforeSel_apply _ j) fun j ↦ ?_
      have h1 : seqStrictlyBeforeSel (Fin.last m) j = Fin.castSucc j :=
        Fin.ext (seqStrictlyBeforeSel_apply _ j)
      dsimp only [A, A₀]; rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [seqSubTestEntropy_def, seqSubTestEntropy_def, hcov]
  have hri : seqRoundRelInfo covTheta covX A (Fin.last m) =
      seqOnlineRelInfo covTheta covX m A_prev A_m := by
    rw [seqRoundRelInfo_def, seqOnlineRelInfo_def,
      seqCondRelInfo_eq_gaussianLinearRelInfo hθ hx,
      seqCondRelInfo_eq_gaussianLinearRelInfo hθ hx]
    have hU := seqCondMeanCov_congr_sel covTheta covX (l₁ := Fin.last m)
      (l₂ := ⟨m, Nat.lt_succ_self m⟩) rfl A A₀ (seqStrictlyBeforeSel (Fin.last m)) Fin.castSucc
      (fun j ↦ seqStrictlyBeforeSel_apply _ j) fun j ↦ by
        dsimp only [A, A₀]
        rw [show seqStrictlyBeforeSel (Fin.last m) j = Fin.castSucc j from
          Fin.ext (seqStrictlyBeforeSel_apply _ j), Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hUX := seqCondMeanGivenTestSubCov_congr_sel covTheta covX (l₁ := Fin.last m)
      (l₂ := ⟨m, Nat.lt_succ_self m⟩) rfl A A₀ (seqStrictlyBeforeSel (Fin.last m)) Fin.castSucc
      (fun j ↦ seqStrictlyBeforeSel_apply _ j) fun j ↦ by
        dsimp only [A, A₀]
        rw [show seqStrictlyBeforeSel (Fin.last m) j = Fin.castSucc j from
          Fin.ext (seqStrictlyBeforeSel_apply _ j), Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [hU, hUX]; dsimp only [A]; rw [Fin.snoc_last]
  linarith

/-- Online round-`m` distortion-rate function (`problem_setting.tex:82`) given fixed prior
encoders `A_prev : Fin m → Matrix κ ι ℝ`, new output space `κ'`, and rate budget `R_m`. -/
def seqOnlineDistortionRate {κ : Type*} [Fintype κ] [DecidableEq κ] (covTheta covX : Matrix ι ι ℝ)
    {m : ℕ} (A_prev : Fin m → Matrix κ ι ℝ) (κ' : Type*) [Fintype κ'] [DecidableEq κ']
    (R_m : ℝ) : ℝ :=
  sInf {d : ℝ | ∃ A_m : Matrix κ' ι ℝ,
    seqOnlineRate covTheta covX m A_prev A_m ≤ R_m ∧
      seqSubTestEntropy covTheta covX (Fin.snoc A_prev (0 : Matrix κ ι ℝ)) Fin.castSucc -
        seqOnlineRelInfo covTheta covX m A_prev A_m = d}

theorem seqOnlineDistortionRate_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (covTheta covX : Matrix ι ι ℝ) {m : ℕ} (A_prev : Fin m → Matrix κ ι ℝ) (κ' : Type*)
    [Fintype κ'] [DecidableEq κ'] (R_m : ℝ) :
    seqOnlineDistortionRate covTheta covX A_prev κ' R_m =
      sInf {d : ℝ | ∃ A_m : Matrix κ' ι ℝ,
        seqOnlineRate covTheta covX m A_prev A_m ≤ R_m ∧
          seqSubTestEntropy covTheta covX (Fin.snoc A_prev (0 : Matrix κ ι ℝ)) Fin.castSucc -
            seqOnlineRelInfo covTheta covX m A_prev A_m = d} := by
  dsimp [seqOnlineDistortionRate]

theorem seqOnlineDistortionRate_le_of_feasible {κ κ' : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] {covTheta covX : Matrix ι ι ℝ} (hθ : covTheta.PosDef)
    (hx : covX.PosDef) {m : ℕ} (A_prev : Fin m → Matrix κ ι ℝ) {R_m : ℝ} {A_m : Matrix κ' ι ℝ}
    (hR : seqOnlineRate covTheta covX m A_prev A_m ≤ R_m) :
    seqOnlineDistortionRate covTheta covX A_prev κ' R_m ≤
      seqSubTestEntropy covTheta covX (Fin.snoc A_prev (0 : Matrix κ ι ℝ)) Fin.castSucc -
        seqOnlineRelInfo covTheta covX m A_prev A_m := by
  rw [seqOnlineDistortionRate_def]
  refine csInf_le ⟨seqSubTestEntropy covTheta covX (Fin.snoc A_prev 0) Fin.castSucc - R_m, ?_⟩
    ⟨A_m, hR, rfl⟩
  rintro _ ⟨A', hA', rfl⟩
  have hle : seqOnlineRelInfo covTheta covX m A_prev A' ≤
      seqOnlineRate covTheta covX m A_prev A' := by
    rw [seqOnlineRelInfo_eq_gaussianLinearRelInfo hθ hx,
      seqOnlineRate_eq_gaussianLinearRate hθ hx]
    exact gaussianLinearRelInfo_le_gaussianLinearRate
      (posDef_seqOnlineCondTestCov hθ hx m A_prev).posSemidef A'
  linarith

theorem le_seqOnlineDistortionRate {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (covTheta covX : Matrix ι ι ℝ) {m : ℕ} (A_prev : Fin m → Matrix κ ι ℝ)
    {R_m B : ℝ} (hfeas : ∃ A_m : Matrix κ' ι ℝ, seqOnlineRate covTheta covX m A_prev A_m ≤ R_m)
    (hbound : ∀ A_m : Matrix κ' ι ℝ, seqOnlineRate covTheta covX m A_prev A_m ≤ R_m →
      B ≤ seqSubTestEntropy covTheta covX (Fin.snoc A_prev (0 : Matrix κ ι ℝ)) Fin.castSucc -
        seqOnlineRelInfo covTheta covX m A_prev A_m) :
    B ≤ seqOnlineDistortionRate covTheta covX A_prev κ' R_m := by
  rcases hfeas with ⟨A₀, hA₀⟩
  rw [seqOnlineDistortionRate_def]
  refine le_csInf ⟨_, A₀, hA₀, rfl⟩ ?_
  rintro _ ⟨A_m, hA, rfl⟩; exact hbound A_m hA

end SequentialDistortionRate

/-! ### 3. Concrete Witness for Greedy Online Suboptimality -/

section GreedySuboptimalityWitness

/-- Concrete scalar witness (`K = 2, covTheta = 1, covX = 1, β = 10`): the greedy online solution
(`A_on` with `a₀² = 1, a₁² = 5/3`, `det = 27/4`, conditional variances `V₀ = 5/3, V₁ = 40/27`)
is strictly dominated by `A_alt = ![(4/3) • 1, (5/6) • 1]` (`det = 1409/216 < 27/4`,
`V₀' = 66/41, V₁' = 6452/4227`, `V₀' V₁' = 141944/57769 < 200/81`) simultaneously on total rate,
total distortion, uniform comprehensive objective `seqComprehensiveObjective`, and weighted
comprehensive objective `seqComprehensiveWeightedObjective`. -/
theorem exists_counterexample_greedy_online_strictly_suboptimal :
    let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let β : ℝ := 10
    let A_alt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![(4 / 3 : ℝ) • 1, (5 / 6 : ℝ) • 1]
    ∃ (hθ : covTheta.PosDef) (hx : covX.PosDef),
      let A_on0 := seqOnlineOptProj hθ hx 0
        (Fin.elim0 : Fin 0 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ) β
      let A_on1 := seqOnlineOptProj hθ hx 1 (fun _ : Fin 1 ↦ A_on0) β
      let A_on : Fin 2 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ := ![A_on0, A_on1]
      (seqSubCov covTheta covX A_on id).det = 27 / 4 ∧
        (seqSubCov covTheta covX A_alt id).det = 1409 / 216 ∧
        seqTotalRate covTheta covX A_alt < seqTotalRate covTheta covX A_on ∧
        seqTotalDistortion covTheta covX A_alt < seqTotalDistortion covTheta covX A_on ∧
        seqComprehensiveObjective covTheta covX β A_alt <
          seqComprehensiveObjective covTheta covX β A_on ∧
        seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A_on <
          seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A_alt := by
  have hθ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hx : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨hθ, hx, ?_⟩
  let covTheta : Matrix (Fin 1) (Fin 1) ℝ := 1
  let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
  let β : ℝ := 10
  let i0 : Fin (Fintype.card (Fin 1)) := ⟨0, by simp⟩
  let _ : Subsingleton (Fin (Fintype.card (Fin 1))) :=
    ⟨fun a b ↦ Fin.ext (by have ha := a.2; have hb := b.2; have hcard := Fintype.card_fin 1; omega)⟩
  let A_on0 := seqOnlineOptProj hθ hx 0
    (Fin.elim0 : Fin 0 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ) β
  let A_on1 := seqOnlineOptProj hθ hx 1 (fun _ : Fin 1 ↦ A_on0) β
  let A_on : Fin 2 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ := ![A_on0, A_on1]
  let A_alt : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![(4 / 3 : ℝ) • 1, (5 / 6 : ℝ) • 1]
  have hU0 : seqOnlineCondCov covTheta covX 0
      (Fin.elim0 : Fin 0 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ) 0 0 = 2 := by
    simp [seqOnlineCondCov_def, seqCondMeanCov_def, gaussianSampleMeanCov_def,
      Matrix.mul_apply, covTheta, covX]
    norm_num
  have hUX0 : seqOnlineCondTestCov covTheta covX 0
      (Fin.elim0 : Fin 0 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ) 0 0 = 3 / 2 := by
    rw [seqOnlineCondTestCov_def, seqCondMeanGivenTestSubCov_def]
    have hJinv : (seqTestSubJointCov covTheta covX
        (Fin.snoc (Fin.elim0 : Fin 0 → Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ) 0)
        Fin.castSucc)⁻¹ =
        Matrix.of fun (p q : Fin 1 ⊕ (Fin 0 × Fin (Fintype.card (Fin 1)))) ↦
          match p, q with
          | Sum.inl _, Sum.inl _ => (1 / 2 : ℝ)
          | _, _ => 0 := by
      refine Matrix.inv_eq_right_inv ?_
      ext (a | ⟨i, _⟩) (b | ⟨j, _⟩)
      · fin_cases a; fin_cases b
        simp [Matrix.mul_apply, seqTestSubJointCov_def, gaussianTestCov_def, covTheta, covX]
        norm_num
      · exact Fin.elim0 j
      · exact Fin.elim0 i
      · exact Fin.elim0 i
    rw [hJinv]
    simp [gaussianSampleMeanCov_def, Matrix.mul_apply, Fintype.sum_sum_type, covTheta, covX]
    norm_num
  have ha0_sq : (A_on0 i0 0) ^ 2 = 1 := by
    rw [show A_on0 = seqOnlineOptProj hθ hx 0 _ β from rfl, seqOnlineOptProj_def,
      seqFin1_gaussianIBOptProj_sq, hU0, hUX0]
    norm_num
  set a0 := A_on0 i0 0
  have hS0_inv : (seqSubCov covTheta covX
      (Fin.snoc (fun _ : Fin 1 ↦ A_on0) (0 : Matrix (Fin (Fintype.card (Fin 1))) (Fin 1) ℝ))
      Fin.castSucc)⁻¹ = Matrix.of fun _ _ ↦ (3 : ℝ)⁻¹ := by
    refine subsingleton_mat_inv_eq ((0 : Fin 1), i0) _ 3 (by norm_num) ?_
    simp only [Nat.reduceAdd, Fin.isValue, seqSubCov_apply, Fin.castSucc_zero,
      Fin.snoc_apply_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, max_self, zero_add, Nat.cast_one,
      inv_one, one_smul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Matrix.add_apply, Finset.sum_singleton, Matrix.transpose_apply, Matrix.one_apply_eq,
      covTheta, covX]
    norm_num; rw [show A_on0 i0 0 = a0 from rfl]; linear_combination 2 * ha0_sq
  have hU1 : seqOnlineCondCov covTheta covX 1 (fun _ : Fin 1 ↦ A_on0) 0 0 = 3 / 4 := by
    rw [seqOnlineCondCov_def, seqCondMeanCov_def, hS0_inv]
    simp only [Nat.reduceAdd, gaussianSampleMeanCov_def, Nat.cast_ofNat, Nat.succ_eq_add_one,
      Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, mul_one, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, seqCrossMeanSubCov_apply,
      Fin.coe_ofNat_eq_mod, Nat.mod_succ, Fin.val_castSucc, Fin.val_eq_zero, zero_le,
      sup_of_le_left, Fin.snoc_castSucc, Matrix.transpose_apply, Finset.sum_singleton,
      Fintype.sum_subsingleton _ i0, Finset.sum_const, Finset.card_singleton, one_smul,
      covTheta, covX]
    norm_num; rw [show A_on0 i0 0 = a0 from rfl]; linear_combination -(3 / 4 : ℝ) * ha0_sq
  have hUX1 : seqOnlineCondTestCov covTheta covX 1 (fun _ : Fin 1 ↦ A_on0) 0 0 = 3 / 5 := by
    rw [seqOnlineCondTestCov_def, seqCondMeanGivenTestSubCov_def]
    let eJ := fin2TestJointEquiv i0
    have hJ1inv : (seqTestSubJointCov covTheta covX (Fin.snoc (fun _ : Fin 1 ↦ A_on0) 0)
        Fin.castSucc)⁻¹ = Matrix.of fun p q ↦ match eJ.symm p, eJ.symm q with
          | 0, 0 => 3 / 5
          | 0, 1 => -(a0 / 5)
          | 1, 0 => -(a0 / 5)
          | 1, 1 => 2 / 5 := by
      refine fin2Equiv_mat_inv_eq eJ _ 2 a0 a0 3 5 ?_ ?_ ?_ ?_ ?_ (by norm_num)
      · simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, gaussianTestCov_def, covTheta, covX]
        norm_num
      · simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, Matrix.mul_apply, covTheta, a0]
      · simp [eJ, fin2TestJointEquiv, seqTestSubJointCov_def, Matrix.mul_apply, covTheta, a0]
      · simp only [Nat.reduceAdd, fin2TestJointEquiv, Fin.isValue, Equiv.coe_fn_mk, one_ne_zero,
          ↓reduceIte, seqTestSubJointCov_def, Matrix.fromBlocks_apply₂₂, seqSubCov_apply,
          Fin.castSucc_zero, Fin.snoc_apply_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, max_self,
          zero_add, Nat.cast_one, inv_one, one_smul, Matrix.mul_apply, Finset.univ_unique,
          Fin.default_eq_zero, Matrix.add_apply, Finset.sum_singleton, Matrix.transpose_apply,
          Matrix.one_apply_eq, covTheta, covX, eJ]
        norm_num; rw [show A_on0 i0 0 = a0 from rfl]; linear_combination 2 * ha0_sq
      · linear_combination -ha0_sq
    rw [hJ1inv]
    simp only [gaussianSampleMeanCov_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_prod_type,
      Fintype.sum_subsingleton _ i0, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.transpose_apply, Matrix.of_apply, seqCrossMeanSubCov_apply, Fin.snoc_castSucc,
      covTheta, covX, eJ, fin2TestJointEquiv]
    simp only [Matrix.one_apply, ↓reduceIte, mul_one, one_mul, Equiv.coe_fn_symm_mk]
    norm_num; rw [show A_on0 i0 0 = a0 from rfl]; linear_combination -(3 / 10 : ℝ) * ha0_sq
  have ha1_sq : (A_on1 i0 0) ^ 2 = 5 / 3 := by
    rw [show A_on1 = seqOnlineOptProj hθ hx 1 (fun _ : Fin 1 ↦ A_on0) β from rfl,
      seqOnlineOptProj_def, seqFin1_gaussianIBOptProj_sq, hU1, hUX1]
    norm_num
  set a1 := A_on1 i0 0
  let eOn := fin2ProdEquiv i0
  have hSon_00 : seqSubCov covTheta covX A_on id (eOn 0) (eOn 0) = 3 := by
    simp only [eOn, fin2ProdEquiv, Equiv.coe_fn_mk, seqSubCov_apply, A_on, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, covTheta, covX, id_eq,
      Matrix.cons_val_zero, Fin.sum_univ_one, Fin.isValue, max_self, Fin.val_zero, zero_add,
      Nat.cast_one, inv_one, one_smul, ↓reduceIte]
    norm_num; rw [show A_on0 i0 0 = a0 from rfl]; linear_combination 2 * ha0_sq
  have hSon_01 : seqSubCov covTheta covX A_on id (eOn 0) (eOn 1) = (3 / 2 : ℝ) * a0 * a1 := by
    simp only [eOn, fin2ProdEquiv, Equiv.coe_fn_mk, seqSubCov_apply, A_on, Matrix.add_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.one_apply,
      covTheta, covX, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.sum_univ_one, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_max,
      Nat.reduceAdd, Nat.cast_ofNat, Prod.mk.injEq, zero_ne_one, ↓reduceIte]
    norm_num; change a0 * (3 / 2) * a1 = 3 / 2 * a0 * a1; ring
  have hSon_10 : seqSubCov covTheta covX A_on id (eOn 1) (eOn 0) = (3 / 2 : ℝ) * a0 * a1 := by
    simp only [eOn, fin2ProdEquiv, Equiv.coe_fn_mk, seqSubCov_apply, A_on, Matrix.add_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.one_apply,
      covTheta, covX, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.sum_univ_one, Fin.isValue, Fin.val_one, Fin.val_zero, Nat.max_zero,
      Nat.reduceAdd, Nat.cast_ofNat, Prod.mk.injEq, one_ne_zero, ↓reduceIte]
    norm_num; change a1 * (3 / 2) * a0 = 3 / 2 * a0 * a1; ring
  have hSon_11 : seqSubCov covTheta covX A_on id (eOn 1) (eOn 1) = 7 / 2 := by
    simp only [eOn, fin2ProdEquiv, Equiv.coe_fn_mk, seqSubCov_apply, A_on, Matrix.add_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.one_apply,
      covTheta, covX, id_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_one,
      Fin.isValue, max_self, Fin.val_one, Nat.reduceAdd, Nat.cast_ofNat, ↓reduceIte]
    norm_num; rw [show A_on1 i0 0 = a1 from rfl]; linear_combination (3 / 2 : ℝ) * ha1_sq
  have hSon_det : (seqSubCov covTheta covX A_on id).det = 27 / 4 := by
    rw [← Matrix.det_submatrix_equiv_self eOn, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hSon_00, hSon_01, hSon_10, hSon_11]
    linear_combination -(9 / 4 : ℝ) * a0 ^ 2 * ha1_sq - (15 / 4 : ℝ) * ha0_sq
  let eAlt := fin2ProdEquiv (0 : Fin 1)
  have hSalt_00 : seqSubCov covTheta covX A_alt id (eAlt 0) (eAlt 0) = 41 / 9 := by
    simp [eAlt, fin2ProdEquiv, seqSubCov_apply, A_alt, Matrix.mul_apply, Matrix.one_apply,
      covTheta, covX]
    norm_num
  have hSalt_01 : seqSubCov covTheta covX A_alt id (eAlt 0) (eAlt 1) = 5 / 3 := by
    simp [eAlt, fin2ProdEquiv, seqSubCov_apply, A_alt, Matrix.mul_apply, Matrix.one_apply,
      covTheta, covX]
    norm_num
  have hSalt_10 : seqSubCov covTheta covX A_alt id (eAlt 1) (eAlt 0) = 5 / 3 := by
    simp [eAlt, fin2ProdEquiv, seqSubCov_apply, A_alt, Matrix.mul_apply, Matrix.one_apply,
      covTheta, covX]
    norm_num
  have hSalt_11 : seqSubCov covTheta covX A_alt id (eAlt 1) (eAlt 1) = 49 / 24 := by
    simp [eAlt, fin2ProdEquiv, seqSubCov_apply, A_alt, Matrix.mul_apply, Matrix.one_apply,
      covTheta, covX]
    norm_num
  have hSalt_det : (seqSubCov covTheta covX A_alt id).det = 1409 / 216 := by
    rw [← Matrix.det_submatrix_equiv_self eAlt, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hSalt_00, hSalt_01, hSalt_10, hSalt_11]
    norm_num
  have hrate_lt : seqTotalRate covTheta covX A_alt < seqTotalRate covTheta covX A_on := by
    rw [seqTotalRate_eq_half_log_det_seqSubCov hθ hx,
      seqTotalRate_eq_half_log_det_seqSubCov hθ hx, hSalt_det, hSon_det]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hsel0 : seqPrefixSel (0 : Fin 2) (0 : Fin 1) = 0 := Fin.ext (seqPrefixSel_apply _ _)
  have hSon0_inv : (seqSubCov covTheta covX A_on (seqPrefixSel (0 : Fin 2)))⁻¹ =
      Matrix.of fun _ _ ↦ (3 : ℝ)⁻¹ := by
    refine subsingleton_mat_inv_eq ((0 : Fin 1), i0) _ 3 (by norm_num) ?_
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceAdd, seqSubCov_apply,
      hsel0, Matrix.cons_val_zero, max_self, zero_add, Nat.cast_one, inv_one, one_smul,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Matrix.add_apply,
      Matrix.one_apply, Finset.sum_singleton, Matrix.transpose_apply, ↓reduceIte,
      covTheta, covX, A_on]
    norm_num; rw [show A_on0 i0 0 = a0 from rfl]; linear_combination 2 * ha0_sq
  have hSon1_inv : (seqSubCov covTheta covX A_on id)⁻¹ =
      Matrix.of fun p q ↦ match eOn.symm p, eOn.symm q with
        | 0, 0 => 14 / 27
        | 0, 1 => -(2 / 9 * a0 * a1)
        | 1, 0 => -(2 / 9 * a0 * a1)
        | 1, 1 => 4 / 9 := by
    have hdet' : (3 : ℝ) * (7 / 2) - ((3 / 2 : ℝ) * a0 * a1) * ((3 / 2 : ℝ) * a0 * a1) =
        27 / 4 := by
      linear_combination -(9 / 4 : ℝ) * a0 ^ 2 * ha1_sq - (15 / 4 : ℝ) * ha0_sq
    have h := fin2Equiv_mat_inv_eq eOn (seqSubCov covTheta covX A_on id)
      3 ((3 / 2 : ℝ) * a0 * a1) ((3 / 2 : ℝ) * a0 * a1) (7 / 2) (27 / 4)
      hSon_00 hSon_01 hSon_10 hSon_11 hdet' (by norm_num)
    rw [h]; ext p q
    rcases hp : eOn.symm p with _ | _ <;> rcases hq : eOn.symm q with _ | _ <;> simp <;> ring
  have hSalt0_inv : (seqSubCov covTheta covX A_alt (seqPrefixSel (0 : Fin 2)))⁻¹ =
      Matrix.of fun _ _ ↦ (9 / 41 : ℝ) := by
    have h := subsingleton_mat_inv_eq ((0 : Fin 1), (0 : Fin 1))
      (seqSubCov covTheta covX A_alt (seqPrefixSel (0 : Fin 2))) (41 / 9) (by norm_num) (by
        simp [seqSubCov_apply, A_alt, Matrix.mul_apply, Matrix.one_apply, covTheta, covX, hsel0]
        norm_num)
    rwa [inv_div] at h
  have hSalt1_inv : (seqSubCov covTheta covX A_alt id)⁻¹ =
      Matrix.of fun p q ↦ match eAlt.symm p, eAlt.symm q with
        | 0, 0 => 441 / 1409
        | 0, 1 => -(360 / 1409)
        | 1, 0 => -(360 / 1409)
        | 1, 1 => 984 / 1409 := by
    have h := fin2Equiv_mat_inv_eq eAlt (seqSubCov covTheta covX A_alt id)
      (41 / 9) (5 / 3) (5 / 3) (49 / 24) (1409 / 216)
      hSalt_00 hSalt_01 hSalt_10 hSalt_11 (by norm_num) (by norm_num)
    rw [h]; ext p q
    rcases hp : eAlt.symm p with _ | _ <;> rcases hq : eAlt.symm q with _ | _ <;> simp <;> norm_num
  have hVon0 : seqPrefixTestCondCov covTheta covX A_on 0 0 0 = 5 / 3 := by
    rw [seqPrefixTestCondCov_def, seqSubTestCondCov_def, hSon0_inv]
    simp only [gaussianTestCov_def, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceAdd,
      Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, seqCrossTestSubCov_apply,
      Matrix.transpose_apply, Finset.sum_singleton, one_mul, Fintype.sum_subsingleton _ i0, hsel0,
      Matrix.cons_val_zero, covTheta, covX, A_on]
    rw [show A_on0 i0 0 = a0 from rfl]; linear_combination -(3⁻¹ : ℝ) * ha0_sq
  have hVon1 : seqPrefixTestCondCov covTheta covX A_on 1 0 0 = 40 / 27 := by
    have h1 : seqPrefixSel (1 : Fin 2) = id := funext fun j ↦ Fin.ext (seqPrefixSel_apply _ j)
    rw [seqPrefixTestCondCov_def, seqSubTestCondCov_def, h1, hSon1_inv]
    simp only [gaussianTestCov_def, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
      Nat.reduceAdd, fin2ProdEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Matrix.sub_apply,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, seqCrossTestSubCov_apply, id_eq, Finset.univ_unique,
      Fin.default_eq_zero, Matrix.transpose_apply, Finset.sum_singleton, one_mul,
      Fintype.sum_subsingleton _ i0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_neg, covTheta, covX, A_on, eOn]
    rw [show A_on0 i0 0 = a0 from rfl, show A_on1 i0 0 = a1 from rfl]
    have ha0 : a0 ^ 2 = 1 := ha0_sq
    have ha1 : a1 ^ 2 = 5 / 3 := ha1_sq
    linear_combination (4 / 9 : ℝ) * a0 ^ 2 * ha1 + (2 / 9 : ℝ) * ha0 - (4 / 9 : ℝ) * ha1
  have hValt0 : seqPrefixTestCondCov covTheta covX A_alt 0 0 0 = 66 / 41 := by
    rw [seqPrefixTestCondCov_def, seqSubTestCondCov_def, hSalt0_inv]
    simp [gaussianTestCov_def, seqCrossTestSubCov_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      covTheta, covX, A_alt, hsel0]
    norm_num
  have hValt1 : seqPrefixTestCondCov covTheta covX A_alt 1 0 0 = 6452 / 4227 := by
    have h1 : seqPrefixSel (1 : Fin 2) = id := funext fun j ↦ Fin.ext (seqPrefixSel_apply _ j)
    rw [seqPrefixTestCondCov_def, seqSubTestCondCov_def, h1, hSalt1_inv]
    simp [gaussianTestCov_def, seqCrossTestSubCov_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fintype.sum_prod_type, covTheta, covX, eAlt, fin2ProdEquiv, A_alt]
    norm_num
  have hdet_V : ∀ (M : Matrix (Fin 1) (Fin 1) ℝ), M.det = M 0 0 := fun M ↦ by
    rw [Matrix.det_fin_one]
  have hc_pos : (2 * Real.pi * Real.exp 1 : ℝ) ≠ 0 := by positivity
  have hdist_on : seqTotalDistortion covTheta covX A_on =
      Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (200 / 81) := by
    have hlog5 : Real.log ((2 * Real.pi * Real.exp 1 : ℝ) * (5 / 3)) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log (5 / 3) :=
      Real.log_mul hc_pos (by norm_num)
    have hlog40 : Real.log ((2 * Real.pi * Real.exp 1 : ℝ) * (40 / 27)) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log (40 / 27) :=
      Real.log_mul hc_pos (by norm_num)
    have hlog200 : Real.log (5 / 3 : ℝ) + Real.log (40 / 27 : ℝ) = Real.log (200 / 81 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [seqTotalDistortion_def, Fin.sum_univ_two, seqPrefixTestEntropy_def,
      seqPrefixTestEntropy_def, seqSubTestEntropy_def, seqSubTestEntropy_def,
      ← seqPrefixTestCondCov_def, ← seqPrefixTestCondCov_def, hdet_V, hdet_V, hVon0, hVon1,
      Fintype.card_fin, pow_one, hlog5, hlog40]
    linarith [hlog200]
  have hdist_alt : seqTotalDistortion covTheta covX A_alt =
      Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log (141944 / 57769) := by
    have hlog66 : Real.log ((2 * Real.pi * Real.exp 1 : ℝ) * (66 / 41)) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log (66 / 41) :=
      Real.log_mul hc_pos (by norm_num)
    have hlog6452 : Real.log ((2 * Real.pi * Real.exp 1 : ℝ) * (6452 / 4227)) =
        Real.log (2 * Real.pi * Real.exp 1) + Real.log (6452 / 4227) :=
      Real.log_mul hc_pos (by norm_num)
    have hlog_prod : Real.log (66 / 41 : ℝ) + Real.log (6452 / 4227 : ℝ) =
        Real.log (141944 / 57769 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [seqTotalDistortion_def, Fin.sum_univ_two, seqPrefixTestEntropy_def,
      seqPrefixTestEntropy_def, seqSubTestEntropy_def, seqSubTestEntropy_def,
      ← seqPrefixTestCondCov_def, ← seqPrefixTestCondCov_def, hdet_V, hdet_V, hValt0, hValt1,
      Fintype.card_fin, pow_one, hlog66, hlog6452]
    linarith [hlog_prod]
  have hdist_lt :
      seqTotalDistortion covTheta covX A_alt < seqTotalDistortion covTheta covX A_on := by
    have hlog_lt : Real.log (141944 / 57769 : ℝ) < Real.log (200 / 81 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [hdist_alt, hdist_on]; linarith
  have hobj_lt : seqComprehensiveObjective covTheta covX β A_alt <
      seqComprehensiveObjective covTheta covX β A_on := by
    rw [seqComprehensiveObjective_eq_sum_entropy, seqComprehensiveObjective_eq_sum_entropy]
    linarith
  have hw_lt : seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A_on <
      seqComprehensiveWeightedObjective covTheta covX (fun _ ↦ β⁻¹) A_alt := by
    have h1 := seqComprehensiveObjective_eq_weighted covTheta covX (by norm_num : β ≠ 0) A_on
    have h2 := seqComprehensiveObjective_eq_weighted covTheta covX (by norm_num : β ≠ 0) A_alt
    dsimp only [β] at hobj_lt h1 h2; linarith
  exact ⟨hSon_det, hSalt_det, hrate_lt, hdist_lt, hobj_lt, hw_lt⟩

end GreedySuboptimalityWitness

end Papers.arxiv_1810_11499
