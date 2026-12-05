module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengfeng Ji, Debbie Leung, Thomas Vidick,
   "A three-player coherent state embezzlement game", arXiv:1802.04926,
   https://arxiv.org/abs/1802.04926, DOI: https://doi.org/10.22331/q-2020-10-26-349. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04926.PauliTestStabilizers
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The three-player Pauli test: self-testing rigidity (`thm:3pauli`)

This module proves the `O(√ε)` and `O(ε^{1/4})` self-testing rigidity bounds for `pauliTestGame`
and assembles Theorem 5 (`thm:3pauli`, Section 3) of Ji, Leung, and Vidick,
*A three-player coherent state embezzlement game* (`arXiv:1802.04926`).

## Main results

* `pauliTestGame_rigidity_sqrt`: `O(√ε)` self-testing rigidity to `|GHZ⟩⊗² ⊗ |ψ'⟩` and two-qubit
  `σ_x, σ_z` Pauli observables (with explicit ancilla projection structure for rank bounds).
* `pauliTestGame_rigidity`: `O(ε^{1/4})` self-testing rigidity for all `ε ≥ 0` (Theorem 5, item 4).
* `thm_3pauli`: combined statement of Theorem 5 (`thm:3pauli`).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.PCP
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

private abbrev ApproxPauliRels {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : AlgState (Matrix ι ι ℂ)) (X₁ X₂ Z₁ Z₂ : Matrix ι ι ℂ) (η : ℝ) : Prop :=
  φ.norm (Z₂ * X₁ - X₁ * Z₂) ≤ 12 * η ∧
  φ.norm (Z₁ * X₂ - X₂ * Z₁) ≤ 12 * η ∧
  φ.norm (Z₁ * X₁ + X₁ * Z₁) ≤ 32 * η ∧
  φ.norm (Z₂ * X₂ + X₂ * Z₂) ≤ 32 * η ∧
  φ.norm ((Z₁ * Z₂) * X₁ + X₁ * (Z₁ * Z₂)) ≤ 46 * η ∧
  φ.norm ((Z₁ * Z₂) * X₂ + X₂ * (Z₁ * Z₂)) ≤ 46 * η

private theorem pauliTest_ms_approx_relations_core {κ κ₁ κ₂ κ₃ : Type}
    [Fintype κ] [DecidableEq κ] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (φ : AlgState (Matrix ((κ₁ × κ₂) × κ₃) ((κ₁ × κ₂) × κ₃) ℂ))
    (meas : MSQuestion → POVM (Bool × Bool) κ)
    (hP : ∀ q, (meas q).toMeasurement.IsProjective)
    (emb : Matrix κ κ ℂ →⋆ₐ[ℂ] Matrix ((κ₁ × κ₂) × κ₃) ((κ₁ × κ₂) × κ₃) ℂ)
    (P : Fin 3 → Fin 3 → Matrix ((κ₁ × κ₂) × κ₃) ((κ₁ × κ₂) × κ₃) ℂ)
    (hP_bin : ∀ r c, IsBinaryObs (P r c))
    (hcomm : ∀ (M : Matrix κ κ ℂ) (r c : Fin 3), Commute (emb M) (P r c))
    {η : ℝ}
    (hrow_stab : ∀ r c, φ.norm (emb (msObs (meas (msRow r)) (msRow r) c) * P r c - 1) ≤ η)
    (hcol_stab : ∀ r c, φ.norm (emb (msObs (meas (msCol c)) (msCol c) r) * P r c - 1) ≤ η) :
    ApproxPauliRels φ (emb (msObs (meas .r1) .r1 0)) (emb (msObs (meas .r1) .r1 1))
      (emb (msObs (meas .r2) .r2 1)) (emb (msObs (meas .r2) .r2 0)) η := by
  have hdiff : ∀ {A B : Matrix ((κ₁ × κ₂) × κ₃) ((κ₁ × κ₂) × κ₃) ℂ},
      IsBinaryObs B → Commute A B → φ.norm (A * B - 1) ≤ η → φ.norm (A - B) ≤ η := by
    intro A B hB hc hAB
    have heq : A - B = B * (A * B - 1) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc,
        hB.2, Matrix.mul_one]
    rw [heq]
    have hcontr : star B * B ≤ 1 := by rw [Matrix.star_eq_conjTranspose, hB.1.eq, hB.2]
    exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ hcontr _).trans hAB
  have hemb_bin : ∀ {M : Matrix κ κ ℂ}, IsBinaryObs M → IsBinaryObs (emb M) := fun hM =>
    ⟨by rw [IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
          hM.1.eq],
      by rw [← map_mul, hM.2, map_one]⟩
  let R : Fin 3 → Fin 3 → Matrix ((κ₁ × κ₂) × κ₃) _ ℂ :=
    fun r c => emb (msObs (meas (msRow r)) (msRow r) c)
  let C : Fin 3 → Fin 3 → Matrix ((κ₁ × κ₂) × κ₃) _ ℂ :=
    fun r c => emb (msObs (meas (msCol c)) (msCol c) r)
  simpa only [R, msRow_zero, msRow_one] using
    ms_approx_pauli_relations φ R C P (η := η)
      (fun r c => hemb_bin (isBinaryObs_msObs _ (hP _) _ _))
      (fun r c => hemb_bin (isBinaryObs_msObs _ (hP _) _ _)) hP_bin
      (fun r c₁ c₂ => (commute_msObs _ (hP _) _ c₁ c₂).map emb)
      (fun c r₁ r₂ => (commute_msObs _ (hP _) _ r₁ r₂).map emb)
      (fun r => by
        have h := msObs_triple_prod (meas (msRow r)) (hP _) (msRow r)
        have hne : msRow r ≠ .c3 := by fin_cases r <;> decide
        simp only [hne, ite_false] at h
        simp only [R, ← map_mul, h, map_one])
      (by
        simp only [C, msCol_zero, ← map_mul, msObs_triple_prod (meas .c1) (hP _) .c1,
          reduceCtorEq, ite_false, map_one])
      (by
        simp only [C, msCol_one, ← map_mul, msObs_triple_prod (meas .c2) (hP _) .c2,
          reduceCtorEq, ite_false, map_one])
      (by
        simp only [C, msCol_two, ← map_mul, msObs_triple_prod (meas .c3) (hP _) .c3,
          ite_true, map_neg, map_one])
      (fun r c r' c' => hcomm _ r' c') (fun r c r' c' => hcomm _ r' c')
      (fun r c => hdiff (hP_bin r c) (hcomm _ r c) (hrow_stab r c))
      (fun r c => hdiff (hP_bin r c) (hcomm _ r c) (hcol_stab r c))

/-- Player 1's Magic Square observables in any projective `pauliTestGame` strategy winning with
probability at least `1 - ε` satisfy all two-qubit Pauli approximate commutation and
anti-commutation relations under the state norm up to `O(√ε)`. -/
theorem pauliTest_ms_approx_relations₁ {ε : ℝ} {κ₁ κ₂ κ₃ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) κ₁ κ₂ κ₃)
    (hP1 : ∀ q, (S.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S.meas₃ q).toMeasurement.IsProjective)
    (hwin : 1 - ε ≤ pauliTestGame.winProb S) :
    let φ := AlgState.vector S.state S.norm_state
    let X₁ := tripleOp1 (ι₂ := κ₂) (ι₃ := κ₃) (msObs (S.meas₁ .r1) .r1 0)
    let X₂ := tripleOp1 (ι₂ := κ₂) (ι₃ := κ₃) (msObs (S.meas₁ .r1) .r1 1)
    let Z₂ := tripleOp1 (ι₂ := κ₂) (ι₃ := κ₃) (msObs (S.meas₁ .r2) .r2 0)
    let Z₁ := tripleOp1 (ι₂ := κ₂) (ι₃ := κ₃) (msObs (S.meas₁ .r2) .r2 1)
    φ.norm (Z₂ * X₁ - X₁ * Z₂) ≤ 12 * (30 * Real.sqrt ε) ∧
    φ.norm (Z₁ * X₂ - X₂ * Z₁) ≤ 12 * (30 * Real.sqrt ε) ∧
    φ.norm (Z₁ * X₁ + X₁ * Z₁) ≤ 32 * (30 * Real.sqrt ε) ∧
    φ.norm (Z₂ * X₂ + X₂ * Z₂) ≤ 32 * (30 * Real.sqrt ε) ∧
    φ.norm ((Z₁ * Z₂) * X₁ + X₁ * (Z₁ * Z₂)) ≤ 46 * (30 * Real.sqrt ε) ∧
    φ.norm ((Z₁ * Z₂) * X₂ + X₂ * (Z₁ * Z₂)) ≤ 46 * (30 * Real.sqrt ε) := by
  let P₁ : Fin 3 → Fin 3 → Matrix ((κ₁ × κ₂) × κ₃) _ ℂ := fun r c =>
    let t := pauliPartner r c
    tripleKron (1 : Matrix κ₁ κ₁ ℂ) (msGroupObs (S.meas₂ t.1) t.1 t.2.1)
      (msGroupObs (S.meas₃ t.2.2.1) t.2.2.1 t.2.2.2)
  simpa only [tripleOp1Hom_apply] using
    pauliTest_ms_approx_relations_core (AlgState.vector S.state S.norm_state) S.meas₁ hP1
      (tripleOp1Hom (ι₂ := κ₂) (ι₃ := κ₃)) P₁
      (fun r c => (isBinaryObs_one.kronecker (isBinaryObs_msGroupObs _ (hP2 _) _ _)).kronecker
        (isBinaryObs_msGroupObs _ (hP3 _) _ _))
      (fun M r c => by
        rw [tripleOp1Hom_apply, tripleOp1_eq_tripleKron]
        change tripleKron M 1 1 * P₁ r c = P₁ r c * tripleKron M 1 1
        simp only [P₁, tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul])
      (fun r c => by
        have h := pauliTest_stab_err S hP1 hP2 hP3 hwin (msRow r) (pauliPartner r c).1
          (pauliPartner r c).2.2.1 (some c) (pauliPartner r c).2.1 (pauliPartner r c).2.2.2 false
          (pauliPartner_row_valid r c).1
        simpa only [P₁, tripleOp1Hom_apply, tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using h)
      (fun r c => by
        have h := pauliTest_stab_err S hP1 hP2 hP3 hwin (msCol c) (pauliPartner r c).1
          (pauliPartner r c).2.2.1 (some r) (pauliPartner r c).2.1 (pauliPartner r c).2.2.2 false
          (pauliPartner_col_valid r c).1
        simpa only [P₁, tripleOp1Hom_apply, tripleOp1_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using h)

private theorem pauliTest_ms_approx_relations₂ {ε : ℝ} {κ₁ κ₂ κ₃ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) κ₁ κ₂ κ₃)
    (hP1 : ∀ q, (S.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S.meas₃ q).toMeasurement.IsProjective)
    (hwin : 1 - ε ≤ pauliTestGame.winProb S) :
    ApproxPauliRels (AlgState.vector S.state S.norm_state)
      (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) (msObs (S.meas₂ .r1) .r1 0))
      (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) (msObs (S.meas₂ .r1) .r1 1))
      (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) (msObs (S.meas₂ .r2) .r2 1))
      (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) (msObs (S.meas₂ .r2) .r2 0)) (30 * Real.sqrt ε) := by
  let P₂ : Fin 3 → Fin 3 → Matrix ((κ₁ × κ₂) × κ₃) _ ℂ := fun r c =>
    let t := pauliPartner r c
    tripleKron (msGroupObs (S.meas₁ t.1) t.1 t.2.1) (1 : Matrix κ₂ κ₂ ℂ)
      (msGroupObs (S.meas₃ t.2.2.1) t.2.2.1 t.2.2.2)
  simpa only [tripleOp2Hom_apply] using
    pauliTest_ms_approx_relations_core (AlgState.vector S.state S.norm_state) S.meas₂ hP2
      (tripleOp2Hom (ι₁ := κ₁) (ι₃ := κ₃)) P₂
      (fun r c => ((isBinaryObs_msGroupObs _ (hP1 _) _ _).kronecker isBinaryObs_one).kronecker
        (isBinaryObs_msGroupObs _ (hP3 _) _ _))
      (fun M r c => by
        rw [tripleOp2Hom_apply, tripleOp2_eq_tripleKron]
        change tripleKron 1 M 1 * P₂ r c = P₂ r c * tripleKron 1 M 1
        simp only [P₂, tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul])
      (fun r c => by
        have h := pauliTest_stab_err S hP1 hP2 hP3 hwin (pauliPartner r c).1 (msRow r)
          (pauliPartner r c).2.2.1 (pauliPartner r c).2.1 (some c) (pauliPartner r c).2.2.2 false
          (pauliPartner_row_valid r c).2.1
        simpa only [P₂, tripleOp2Hom_apply, tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using h)
      (fun r c => by
        have h := pauliTest_stab_err S hP1 hP2 hP3 hwin (pauliPartner r c).1 (msCol c)
          (pauliPartner r c).2.2.1 (pauliPartner r c).2.1 (some r) (pauliPartner r c).2.2.2 false
          (pauliPartner_col_valid r c).2.1
        simpa only [P₂, tripleOp2Hom_apply, tripleOp2_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using h)

private theorem pauliTest_ms_approx_relations₃ {ε : ℝ} {κ₁ κ₂ κ₃ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) κ₁ κ₂ κ₃)
    (hP1 : ∀ q, (S.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S.meas₃ q).toMeasurement.IsProjective)
    (hwin : 1 - ε ≤ pauliTestGame.winProb S) :
    ApproxPauliRels (AlgState.vector S.state S.norm_state)
      (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) (msObs (S.meas₃ .r1) .r1 0))
      (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) (msObs (S.meas₃ .r1) .r1 1))
      (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) (msObs (S.meas₃ .r2) .r2 1))
      (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) (msObs (S.meas₃ .r2) .r2 0)) (30 * Real.sqrt ε) := by
  let P₃ : Fin 3 → Fin 3 → Matrix ((κ₁ × κ₂) × κ₃) _ ℂ := fun r c =>
    let t := pauliPartner r c
    tripleKron (msGroupObs (S.meas₁ t.1) t.1 t.2.1)
      (msGroupObs (S.meas₂ t.2.2.1) t.2.2.1 t.2.2.2) (1 : Matrix κ₃ κ₃ ℂ)
  simpa only [tripleOp3Hom_apply] using
    pauliTest_ms_approx_relations_core (AlgState.vector S.state S.norm_state) S.meas₃ hP3
      (tripleOp3Hom (ι₁ := κ₁) (ι₂ := κ₂)) P₃
      (fun r c => ((isBinaryObs_msGroupObs _ (hP1 _) _ _).kronecker
        (isBinaryObs_msGroupObs _ (hP2 _) _ _)).kronecker isBinaryObs_one)
      (fun M r c => by
        rw [tripleOp3Hom_apply, tripleOp3_eq_tripleKron]
        change tripleKron 1 1 M * P₃ r c = P₃ r c * tripleKron 1 1 M
        simp only [P₃, tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul])
      (fun r c => by
        have h := pauliTest_stab_err S hP1 hP2 hP3 hwin (pauliPartner r c).1
          (pauliPartner r c).2.2.1 (msRow r) (pauliPartner r c).2.1 (pauliPartner r c).2.2.2
          (some c) false (pauliPartner_row_valid r c).2.2
        simpa only [P₃, tripleOp3Hom_apply, tripleOp3_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using h)
      (fun r c => by
        have h := pauliTest_stab_err S hP1 hP2 hP3 hwin (pauliPartner r c).1
          (pauliPartner r c).2.2.1 (msCol c) (pauliPartner r c).2.1 (pauliPartner r c).2.2.2
          (some r) false (pauliPartner_col_valid r c).2.2
        simpa only [P₃, tripleOp3Hom_apply, tripleOp3_eq_tripleKron, tripleKron_mul_tripleKron,
          Matrix.mul_one, Matrix.one_mul, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using h)

private theorem pauli_projective_rigidity {ε : ℝ} {κ₁ κ₂ κ₃ : Type}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) κ₁ κ₂ κ₃)
    (hP1 : ∀ q, (S.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S.meas₃ q).toMeasurement.IsProjective)
    (hwin : 1 - ε ≤ pauliTestGame.winProb S) :
    ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
      (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
      (W₁ : Matrix ((Bool × Bool) × J₁) κ₁ ℂ)
      (W₂ : Matrix ((Bool × Bool) × J₂) κ₂ ℂ)
      (W₃ : Matrix ((Bool × Bool) × J₃) κ₃ ℂ)
      (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
      IsMatrixIsometry W₁ ∧ IsMatrixIsometry W₂ ∧ IsMatrixIsometry W₃ ∧ ‖ψ'‖ = 1 ∧
      IsTwoGHZAncillaProj (WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ S.state.ofLp)) ψ' ∧
      ‖twoGHZTargetState ψ' - WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ S.state.ofLp)‖ ≤
        6500 * Real.sqrt ε ∧
      W₁ * msObs (S.meas₁ .r2) .r2 1 = (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁ ∧
      W₁ * msObs (S.meas₁ .r2) .r2 0 = (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁ ∧
      W₂ * msObs (S.meas₂ .r2) .r2 1 = (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂ ∧
      W₂ * msObs (S.meas₂ .r2) .r2 0 = (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂ ∧
      W₃ * msObs (S.meas₃ .r2) .r2 1 = (pauliZI ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) * W₃ ∧
      W₃ * msObs (S.meas₃ .r2) .r2 0 = (pauliIZ ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) * W₃ ∧
      ‖(WithLp.toLp 2 (tripleKron (W₁ * msObs (S.meas₁ .r1) .r1 0 - (pauliXI ⊗ₖ 1) * W₁) W₂ W₃ *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        1000 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron (W₁ * msObs (S.meas₁ .r1) .r1 1 - (pauliIX ⊗ₖ 1) * W₁) W₂ W₃ *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        1000 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * msObs (S.meas₂ .r1) .r1 0 - (pauliXI ⊗ₖ 1) * W₂) W₃ *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        1000 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * msObs (S.meas₂ .r1) .r1 1 - (pauliIX ⊗ₖ 1) * W₂) W₃ *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        1000 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * msObs (S.meas₃ .r1) .r1 0 - (pauliXI ⊗ₖ 1) * W₃) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        1000 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * msObs (S.meas₃ .r1) .r1 1 - (pauliIX ⊗ₖ 1) * W₃) *ᵥ
        S.state.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        1000 * Real.sqrt ε := by
  let φ := AlgState.vector S.state S.norm_state
  have hrel1 := pauliTest_ms_approx_relations₁ S hP1 hP2 hP3 hwin
  have hrel2 := pauliTest_ms_approx_relations₂ S hP1 hP2 hP3 hwin
  have hrel3 := pauliTest_ms_approx_relations₃ S hP1 hP2 hP3 hwin
  dsimp only at hrel1 hrel2 hrel3
  obtain ⟨J₁, _, _, W₁, hW₁, hW₁Z₁, hW₁Z₂, hW₁X₁, hW₁X₂⟩ := exists_twoQubit_isometry
    (isBinaryObs_msObs _ (hP1 .r1) .r1 0) (isBinaryObs_msObs _ (hP1 .r1) .r1 1)
    (isBinaryObs_msObs _ (hP1 .r2) .r2 1) (isBinaryObs_msObs _ (hP1 .r2) .r2 0)
    (commute_msObs _ (hP1 .r1) .r1 0 1) (commute_msObs _ (hP1 .r2) .r2 1 0)
  obtain ⟨J₂, _, _, W₂, hW₂, hW₂Z₁, hW₂Z₂, hW₂X₁, hW₂X₂⟩ := exists_twoQubit_isometry
    (isBinaryObs_msObs _ (hP2 .r1) .r1 0) (isBinaryObs_msObs _ (hP2 .r1) .r1 1)
    (isBinaryObs_msObs _ (hP2 .r2) .r2 1) (isBinaryObs_msObs _ (hP2 .r2) .r2 0)
    (commute_msObs _ (hP2 .r1) .r1 0 1) (commute_msObs _ (hP2 .r2) .r2 1 0)
  obtain ⟨J₃, _, _, W₃, hW₃, hW₃Z₁, hW₃Z₂, hW₃X₁, hW₃X₂⟩ := exists_twoQubit_isometry
    (isBinaryObs_msObs _ (hP3 .r1) .r1 0) (isBinaryObs_msObs _ (hP3 .r1) .r1 1)
    (isBinaryObs_msObs _ (hP3 .r2) .r2 1) (isBinaryObs_msObs _ (hP3 .r2) .r2 0)
    (commute_msObs _ (hP3 .r1) .r1 0 1) (commute_msObs _ (hP3 .r2) .r2 1 0)
  let emb₁ := tripleOp1Hom (ι₁ := κ₁) (ι₂ := κ₂) (ι₃ := κ₃)
  let emb₂ := tripleOp2Hom (ι₁ := κ₁) (ι₂ := κ₂) (ι₃ := κ₃)
  let emb₃ := tripleOp3Hom (ι₁ := κ₁) (ι₂ := κ₂) (ι₃ := κ₃)
  have hemb₁ : ∀ M, emb₁ M = tripleOp1 M := tripleOp1Hom_apply
  have hemb₂ : ∀ M, emb₂ M = tripleOp2 M := tripleOp2Hom_apply
  have hemb₃ : ∀ M, emb₃ M = tripleOp3 M := tripleOp3Hom_apply
  let φ₁ := φ.comap emb₁ (OrderHomClass.mono _)
  let φ₂ := φ.comap emb₂ (OrderHomClass.mono _)
  let φ₃ := φ.comap emb₃ (OrderHomClass.mono _)
  have hφ₁ : ∀ M : Matrix κ₁ κ₁ ℂ,
      (star S.state.ofLp ⬝ᵥ (tripleOp1 M *ᵥ S.state.ofLp)).re = (φ₁ M).re := fun M => by
    simp only [φ₁, AlgState.comap_apply, hemb₁]; rfl
  have hφ₂ : ∀ M : Matrix κ₂ κ₂ ℂ,
      (star S.state.ofLp ⬝ᵥ (tripleOp2 M *ᵥ S.state.ofLp)).re = (φ₂ M).re := fun M => by
    simp only [φ₂, AlgState.comap_apply, hemb₂]; rfl
  have hφ₃ : ∀ M : Matrix κ₃ κ₃ ℂ,
      (star S.state.ofLp ⬝ᵥ (tripleOp3 M *ᵥ S.state.ofLp)).re = (φ₃ M).re := fun M => by
    simp only [φ₃, AlgState.comap_apply, hemb₃]; rfl
  have hX11_err : ‖(WithLp.toLp 2 (tripleKron (W₁ * msObs (S.meas₁ .r1) .r1 0 -
      (pauliXI ⊗ₖ 1) * W₁) W₂ W₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 1000 * Real.sqrt ε := by
    have hsq := norm_tripleKron_iso_left (W₁ * msObs (S.meas₁ .r1) .r1 0 -
      (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁) W₂ W₃ hW₂ hW₃ S.state
    have hval := hW₁X₁ φ₁; dsimp only at hval
    rw [hφ₁, hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    simp only [hemb₁] at hsq
    exact pauli_sq_bound (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith only [hrel1.2.2.1]) (by linarith only [hrel1.1])
      (by linarith only [hrel1.2.2.2.2.1])
  have hX12_err : ‖(WithLp.toLp 2 (tripleKron (W₁ * msObs (S.meas₁ .r1) .r1 1 -
      (pauliIX ⊗ₖ 1) * W₁) W₂ W₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 1000 * Real.sqrt ε := by
    have hsq := norm_tripleKron_iso_left (W₁ * msObs (S.meas₁ .r1) .r1 1 -
      (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁) W₂ W₃ hW₂ hW₃ S.state
    have hval := hW₁X₂ φ₁; dsimp only at hval
    rw [hφ₁, hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    simp only [hemb₁] at hsq
    rw [show ∀ x y z : ℝ, x + y + z = y + x + z from fun _ _ _ => by ring] at hsq
    exact pauli_sq_bound (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith only [hrel1.2.2.2.1]) (by linarith only [hrel1.2.1])
      (by linarith only [hrel1.2.2.2.2.2])
  have hX21_err : ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * msObs (S.meas₂ .r1) .r1 0 -
      (pauliXI ⊗ₖ 1) * W₂) W₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 1000 * Real.sqrt ε := by
    have hsq := norm_tripleKron_iso_mid W₁ (W₂ * msObs (S.meas₂ .r1) .r1 0 -
      (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂) W₃ hW₁ hW₃ S.state
    have hval := hW₂X₁ φ₂; dsimp only at hval
    rw [hφ₂, hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    simp only [hemb₂] at hsq
    exact pauli_sq_bound (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith only [hrel2.2.2.1]) (by linarith only [hrel2.1])
      (by linarith only [hrel2.2.2.2.2.1])
  have hX22_err : ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * msObs (S.meas₂ .r1) .r1 1 -
      (pauliIX ⊗ₖ 1) * W₂) W₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 1000 * Real.sqrt ε := by
    have hsq := norm_tripleKron_iso_mid W₁ (W₂ * msObs (S.meas₂ .r1) .r1 1 -
      (pauliIX ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂) W₃ hW₁ hW₃ S.state
    have hval := hW₂X₂ φ₂; dsimp only at hval
    rw [hφ₂, hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    simp only [hemb₂] at hsq
    rw [show ∀ x y z : ℝ, x + y + z = y + x + z from fun _ _ _ => by ring] at hsq
    exact pauli_sq_bound (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith only [hrel2.2.2.2.1]) (by linarith only [hrel2.2.1])
      (by linarith only [hrel2.2.2.2.2.2])
  have hX31_err : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * msObs (S.meas₃ .r1) .r1 0 -
      (pauliXI ⊗ₖ 1) * W₃) *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 1000 * Real.sqrt ε := by
    have hsq := norm_tripleKron_iso_right W₁ W₂ (W₃ * msObs (S.meas₃ .r1) .r1 0 -
      (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) * W₃) hW₁ hW₂ S.state
    have hval := hW₃X₁ φ₃; dsimp only at hval
    rw [hφ₃, hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    simp only [hemb₃] at hsq
    exact pauli_sq_bound (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith only [hrel3.2.2.1]) (by linarith only [hrel3.1])
      (by linarith only [hrel3.2.2.2.2.1])
  have hX32_err : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * msObs (S.meas₃ .r1) .r1 1 -
      (pauliIX ⊗ₖ 1) * W₃) *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ ≤ 1000 * Real.sqrt ε := by
    have hsq := norm_tripleKron_iso_right W₁ W₂ (W₃ * msObs (S.meas₃ .r1) .r1 1 -
      (pauliIX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) * W₃) hW₁ hW₂ S.state
    have hval := hW₃X₂ φ₃; dsimp only at hval
    rw [hφ₃, hval, AlgState.norm_comap, AlgState.norm_comap, AlgState.norm_comap] at hsq
    simp only [map_add, map_sub, map_mul] at hsq
    simp only [hemb₃] at hsq
    rw [show ∀ x y z : ℝ, x + y + z = y + x + z from fun _ _ _ => by ring] at hsq
    exact pauli_sq_bound (φ.norm_nonneg _) (φ.norm_nonneg _) (φ.norm_nonneg _)
      (Real.sqrt_nonneg ε) hsq (by linarith only [hrel3.2.2.2.1]) (by linarith only [hrel3.2.1])
      (by linarith only [hrel3.2.2.2.2.2])
  let ψ_ext : EuclideanSpace ℂ
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
    WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ S.state.ofLp)
  have hψ_ext : ‖ψ_ext‖ = 1 := by
    dsimp only [ψ_ext, tripleKron]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hW₁.kronecker hW₂).kronecker hW₃),
      S.norm_state]
  have hnorm_W : ∀ M : Matrix ((κ₁ × κ₂) × κ₃) ((κ₁ × κ₂) × κ₃) ℂ,
      ‖(WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ * M) *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ =
        φ.norm M := fun M => by
    dsimp only [tripleKron]
    rw [← mulVec_mulVec]
    exact (Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      ((hW₁.kronecker hW₂).kronecker hW₃)
      (WithLp.toLp 2 (M *ᵥ S.state.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))).trans
      (AlgState.norm_vector S.state S.norm_state M).symm
  have hG1 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliXI ⊗ₖ 1) (pauliXI ⊗ₖ 1) - 1) ≤
      3030 * Real.sqrt ε := by
    have h := pauli_x_stab_err S.norm_state hW₁ hW₂ hW₃
      (isBinaryObs_msObs _ (hP1 .r1) .r1 0) (isBinaryObs_msObs _ (hP2 .r1) .r1 0)
      (isBinaryObs_sigmaX.kronecker isBinaryObs_one)
      hX11_err hX21_err hX31_err (by
        have hs := pauliTest_stab_err S hP1 hP2 hP3 hwin .r1 .r1 .r1 (some 0) (some 0) (some 0)
          false (by decide)
        simpa only [msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using hs)
    dsimp only at h
    exact h.trans (by linarith only [Real.sqrt_nonneg ε])
  have hG4 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIX ⊗ₖ 1) (pauliIX ⊗ₖ 1) - 1) ≤
      3030 * Real.sqrt ε := by
    have h := pauli_x_stab_err S.norm_state hW₁ hW₂ hW₃
      (isBinaryObs_msObs _ (hP1 .r1) .r1 1) (isBinaryObs_msObs _ (hP2 .r1) .r1 1)
      (isBinaryObs_one.kronecker isBinaryObs_sigmaX)
      hX12_err hX22_err hX32_err (by
        have hs := pauliTest_stab_err S hP1 hP2 hP3 hwin .r1 .r1 .r1 (some 1) (some 1) (some 1)
          false (by decide)
        simpa only [msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
          Complex.ofReal_one, one_smul] using hs)
    dsimp only at h
    exact h.trans (by linarith only [Real.sqrt_nonneg ε])
  have hG2 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliZI ⊗ₖ 1) 1 - 1) ≤ 30 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (tripleKron (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliZI ⊗ₖ 1) 1 - 1) *ᵥ ψ_ext.ofLp =
        (tripleKron W₁ W₂ W₃ *
          (tripleKron (msObs (S.meas₁ .r2) .r2 1) (msObs (S.meas₂ .r2) .r2 1) 1 - 1)) *ᵥ
            S.state.ofLp := by
      simp only [ψ_ext, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, tripleKron_mul_tripleKron, hW₁Z₁, hW₂Z₁]
    have hto : (WithLp.toLp 2 ((tripleKron (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliZI ⊗ₖ 1) 1 - 1)
        *ᵥ ψ_ext.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ *
          (tripleKron (msObs (S.meas₁ .r2) .r2 1) (msObs (S.meas₂ .r2) .r2 1) 1 - 1)) *ᵥ
            S.state.ofLp) := by ext p; exact congrFun hvec p
    rw [hto, hnorm_W]
    have hs := pauliTest_stab_err S hP1 hP2 hP3 hwin .r2 .r2 .r1 (some 1) (some 1) none
      false (by decide)
    simpa only [msGroupObs_some, msGroupObs_none, signVal, Bool.false_eq_true, ite_false,
      Complex.ofReal_one, one_smul] using hs
  have hG3 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron 1 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliZI ⊗ₖ 1) - 1) ≤ 30 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (tripleKron 1 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliZI ⊗ₖ 1) - 1) *ᵥ ψ_ext.ofLp =
        (tripleKron W₁ W₂ W₃ *
          (tripleKron 1 (msObs (S.meas₂ .r2) .r2 1) (msObs (S.meas₃ .r2) .r2 1) - 1)) *ᵥ
            S.state.ofLp := by
      simp only [ψ_ext, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, tripleKron_mul_tripleKron, hW₂Z₁, hW₃Z₁]
    have hto : (WithLp.toLp 2 ((tripleKron 1 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliZI ⊗ₖ 1) - 1)
        *ᵥ ψ_ext.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ *
          (tripleKron 1 (msObs (S.meas₂ .r2) .r2 1) (msObs (S.meas₃ .r2) .r2 1) - 1)) *ᵥ
            S.state.ofLp) := by ext p; exact congrFun hvec p
    rw [hto, hnorm_W]
    have hs := pauliTest_stab_err S hP1 hP2 hP3 hwin .r1 .r2 .r2 none (some 1) (some 1)
      false (by decide)
    simpa only [msGroupObs_some, msGroupObs_none, signVal, Bool.false_eq_true, ite_false,
      Complex.ofReal_one, one_smul] using hs
  have hG5 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIZ ⊗ₖ 1) 1 - 1) ≤ 30 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (tripleKron (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIZ ⊗ₖ 1) 1 - 1) *ᵥ ψ_ext.ofLp =
        (tripleKron W₁ W₂ W₃ *
          (tripleKron (msObs (S.meas₁ .r2) .r2 0) (msObs (S.meas₂ .r2) .r2 0) 1 - 1)) *ᵥ
            S.state.ofLp := by
      simp only [ψ_ext, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, tripleKron_mul_tripleKron, hW₁Z₂, hW₂Z₂]
    have hto : (WithLp.toLp 2 ((tripleKron (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIZ ⊗ₖ 1) 1 - 1)
        *ᵥ ψ_ext.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ *
          (tripleKron (msObs (S.meas₁ .r2) .r2 0) (msObs (S.meas₂ .r2) .r2 0) 1 - 1)) *ᵥ
            S.state.ofLp) := by ext p; exact congrFun hvec p
    rw [hto, hnorm_W]
    have hs := pauliTest_stab_err S hP1 hP2 hP3 hwin .r2 .r2 .r1 (some 0) (some 0) none
      false (by decide)
    simpa only [msGroupObs_some, msGroupObs_none, signVal, Bool.false_eq_true, ite_false,
      Complex.ofReal_one, one_smul] using hs
  have hG6 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron 1 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliIZ ⊗ₖ 1) - 1) ≤ 30 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (tripleKron 1 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliIZ ⊗ₖ 1) - 1) *ᵥ ψ_ext.ofLp =
        (tripleKron W₁ W₂ W₃ *
          (tripleKron 1 (msObs (S.meas₂ .r2) .r2 0) (msObs (S.meas₃ .r2) .r2 0) - 1)) *ᵥ
            S.state.ofLp := by
      simp only [ψ_ext, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, tripleKron_mul_tripleKron, hW₂Z₂, hW₃Z₂]
    have hto : (WithLp.toLp 2 ((tripleKron 1 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliIZ ⊗ₖ 1) - 1)
        *ᵥ ψ_ext.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ *
          (tripleKron 1 (msObs (S.meas₂ .r2) .r2 0) (msObs (S.meas₃ .r2) .r2 0) - 1)) *ᵥ
            S.state.ofLp) := by ext p; exact congrFun hvec p
    rw [hto, hnorm_W]
    have hs := pauliTest_stab_err S hP1 hP2 hP3 hwin .r1 .r2 .r2 none (some 0) (some 0)
      false (by decide)
    simpa only [msGroupObs_some, msGroupObs_none, signVal, Bool.false_eq_true, ite_false,
      Complex.ofReal_one, one_smul] using hs
  obtain ⟨ψ', hψ'_norm, hψ'_proj, hψ'_close⟩ :=
    exists_ancilla_of_twoGHZ_stabilizer_errors ψ_ext hψ_ext hG1 hG2 hG3 hG4 hG5 hG6
  refine ⟨J₁, J₂, J₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, W₁, W₂, W₃, ψ', hW₁, hW₂, hW₃, hψ'_norm, hψ'_proj, ?_,
    hW₁Z₁, hW₁Z₂, hW₂Z₁, hW₂Z₂, hW₃Z₁, hW₃Z₂,
    hX11_err, hX12_err, hX21_err, hX22_err, hX31_err, hX32_err⟩
  linarith only [hψ'_close, Real.sqrt_nonneg ε]

/-! ### Dilated-to-original observable pullback and `O(√ε)` / `O(ε^{1/4})` rigidity -/

private theorem isMatrixIsometry_comp_ancilla2 {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    {W : Matrix ((Bool × Bool) × J) (ι × Bool × Bool) ℂ} (hW : IsMatrixIsometry W) :
    IsMatrixIsometry (W * ancillaEmbed (ι := ι) (false, false)) :=
  hW.comp (conjTranspose_ancillaEmbed_mul (false, false))

private theorem compress_dilate_msObs_fac {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (M : POVM (Bool × Bool) ι) {W : Matrix ((Bool × Bool) × J) (ι × Bool × Bool) ℂ}
    (hW : IsMatrixIsometry W) (q : MSQuestion) (k : Fin 3)
    (T : Matrix ((Bool × Bool) × J) ((Bool × Bool) × J) ℂ) :
    let E : Matrix (ι × Bool × Bool) ι ℂ := ancillaEmbed (false, false)
    msObs M q k - (W * E)ᴴ * T * (W * E) =
      Eᴴ * (Wᴴ * (W * msObs (M.dilate (false, false)) q k - T * W)) * E := by
  intro E
  rw [Matrix.mul_sub, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.mul_assoc Eᴴ, compress_dilate_msObs, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem norm_le_of_eq_conj_tripleKron_mulVec {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    {V₁ : Matrix κ₁ ι₁ ℂ} {V₂ : Matrix κ₂ ι₂ ℂ} {V₃ : Matrix κ₃ ι₃ ℂ}
    (hV₁ : IsMatrixIsometry V₁) (hV₂ : IsMatrixIsometry V₂) (hV₃ : IsMatrixIsometry V₃)
    {M : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ}
    {ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)} {v : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)} {δ : ℝ}
    (heq : M *ᵥ ψ.ofLp = (tripleKron V₁ V₂ V₃)ᴴ *ᵥ v.ofLp) (hv : ‖v‖ ≤ δ) :
    ‖(WithLp.toLp 2 (M *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤ δ := by
  have hto : (WithLp.toLp 2 (M *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) =
      WithLp.toLp 2 ((tripleKron V₁ V₂ V₃)ᴴ *ᵥ v.ofLp) := by ext p; exact congrFun heq p
  rw [hto]
  exact (norm_conjTranspose_isometry_mulVec_le ((hV₁.kronecker hV₂).kronecker hV₃) v).trans hv

private theorem op_isometric_of_dilate_ms3₁ {ι₁ ι₂ ι₃ J₁ J₂ J₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃)
    {W₁ : Matrix ((Bool × Bool) × J₁) (ι₁ × Bool × Bool) ℂ}
    {W₂ : Matrix ((Bool × Bool) × J₂) (ι₂ × Bool × Bool) ℂ}
    {W₃ : Matrix ((Bool × Bool) × J₃) (ι₃ × Bool × Bool) ℂ}
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃)
    (q : MSQuestion) (k : Fin 3) (T : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ) {δ : ℝ}
    (h : ‖(WithLp.toLp 2 (tripleKron (W₁ * msObs ((S.meas₁ q).dilate (false, false)) q k - T * W₁)
        W₂ W₃ *ᵥ (S.dilate (false, false) (false, false) (false, false)).state.ofLp) :
      EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
      δ) :
    IsOpIsometric3₁ S.state δ (msObs (S.meas₁ q) q k) T (W₁ * ancillaEmbed (false, false)) := by
  have hV₁ := isMatrixIsometry_comp_ancilla2 hW₁
  have hV₂ := isMatrixIsometry_comp_ancilla2 hW₂
  have hV₃ := isMatrixIsometry_comp_ancilla2 hW₃
  refine ⟨hV₁, norm_le_of_eq_conj_tripleKron_mulVec hV₁ hV₂ hV₃ ?_ h⟩
  rw [tripleOp1_eq_tripleKron, compress_dilate_msObs_fac (S.meas₁ q) hW₁ q k T]
  change _ = (tripleKron (W₁ * ancillaEmbed (false, false)) (W₂ * ancillaEmbed (false, false))
    (W₃ * ancillaEmbed (false, false)))ᴴ *ᵥ
    (tripleKron (W₁ * msObs ((S.meas₁ q).dilate (false, false)) q k - T * W₁) W₂ W₃ *ᵥ
      (S.dilate (false, false) (false, false) (false, false)).state.ofLp)
  rw [S.dilate_state, mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
  have h2 : (ancillaEmbed (ι := ι₂) (false, false))ᴴ * W₂ᴴ * W₂ *
      ancillaEmbed (ι := ι₂) (false, false) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hV₂.conjTranspose_mul_self
  have h3 : (ancillaEmbed (ι := ι₃) (false, false))ᴴ * W₃ᴴ * W₃ *
      ancillaEmbed (ι := ι₃) (false, false) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hV₃.conjTranspose_mul_self
  rw [h2, h3]; simp only [Matrix.mul_assoc]

private theorem op_isometric_of_dilate_ms3₂ {ι₁ ι₂ ι₃ J₁ J₂ J₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃)
    {W₁ : Matrix ((Bool × Bool) × J₁) (ι₁ × Bool × Bool) ℂ}
    {W₂ : Matrix ((Bool × Bool) × J₂) (ι₂ × Bool × Bool) ℂ}
    {W₃ : Matrix ((Bool × Bool) × J₃) (ι₃ × Bool × Bool) ℂ}
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃)
    (q : MSQuestion) (k : Fin 3) (T : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ) {δ : ℝ}
    (h : ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * msObs ((S.meas₂ q).dilate (false, false)) q k -
      T * W₂)
        W₃ *ᵥ (S.dilate (false, false) (false, false) (false, false)).state.ofLp) :
      EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
      δ) :
    IsOpIsometric3₂ S.state δ (msObs (S.meas₂ q) q k) T (W₂ * ancillaEmbed (false, false)) := by
  have hV₁ := isMatrixIsometry_comp_ancilla2 hW₁
  have hV₂ := isMatrixIsometry_comp_ancilla2 hW₂
  have hV₃ := isMatrixIsometry_comp_ancilla2 hW₃
  refine ⟨hV₂, norm_le_of_eq_conj_tripleKron_mulVec hV₁ hV₂ hV₃ ?_ h⟩
  rw [tripleOp2_eq_tripleKron, compress_dilate_msObs_fac (S.meas₂ q) hW₂ q k T]
  change _ = (tripleKron (W₁ * ancillaEmbed (false, false)) (W₂ * ancillaEmbed (false, false))
    (W₃ * ancillaEmbed (false, false)))ᴴ *ᵥ
    (tripleKron W₁ (W₂ * msObs ((S.meas₂ q).dilate (false, false)) q k - T * W₂) W₃ *ᵥ
      (S.dilate (false, false) (false, false) (false, false)).state.ofLp)
  rw [S.dilate_state, mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
  have h1 : (ancillaEmbed (ι := ι₁) (false, false))ᴴ * W₁ᴴ * W₁ *
      ancillaEmbed (ι := ι₁) (false, false) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hV₁.conjTranspose_mul_self
  have h3 : (ancillaEmbed (ι := ι₃) (false, false))ᴴ * W₃ᴴ * W₃ *
      ancillaEmbed (ι := ι₃) (false, false) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hV₃.conjTranspose_mul_self
  rw [h1, h3]; simp only [Matrix.mul_assoc]

private theorem op_isometric_of_dilate_ms3₃ {ι₁ ι₂ ι₃ J₁ J₂ J₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃)
    {W₁ : Matrix ((Bool × Bool) × J₁) (ι₁ × Bool × Bool) ℂ}
    {W₂ : Matrix ((Bool × Bool) × J₂) (ι₂ × Bool × Bool) ℂ}
    {W₃ : Matrix ((Bool × Bool) × J₃) (ι₃ × Bool × Bool) ℂ}
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃)
    (q : MSQuestion) (k : Fin 3) (T : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ) {δ : ℝ}
    (h : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * msObs ((S.meas₃ q).dilate (false, false)) q k -
      T * W₃)
        *ᵥ (S.dilate (false, false) (false, false) (false, false)).state.ofLp) :
      EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
      δ) :
    IsOpIsometric3₃ S.state δ (msObs (S.meas₃ q) q k) T (W₃ * ancillaEmbed (false, false)) := by
  have hV₁ := isMatrixIsometry_comp_ancilla2 hW₁
  have hV₂ := isMatrixIsometry_comp_ancilla2 hW₂
  have hV₃ := isMatrixIsometry_comp_ancilla2 hW₃
  refine ⟨hV₃, norm_le_of_eq_conj_tripleKron_mulVec hV₁ hV₂ hV₃ ?_ h⟩
  rw [tripleOp3_eq_tripleKron, compress_dilate_msObs_fac (S.meas₃ q) hW₃ q k T]
  change _ = (tripleKron (W₁ * ancillaEmbed (false, false)) (W₂ * ancillaEmbed (false, false))
    (W₃ * ancillaEmbed (false, false)))ᴴ *ᵥ
    (tripleKron W₁ W₂ (W₃ * msObs ((S.meas₃ q).dilate (false, false)) q k - T * W₃) *ᵥ
      (S.dilate (false, false) (false, false) (false, false)).state.ofLp)
  rw [S.dilate_state, mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
  have h1 : (ancillaEmbed (ι := ι₁) (false, false))ᴴ * W₁ᴴ * W₁ *
      ancillaEmbed (ι := ι₁) (false, false) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hV₁.conjTranspose_mul_self
  have h2 : (ancillaEmbed (ι := ι₂) (false, false))ᴴ * W₂ᴴ * W₂ *
      ancillaEmbed (ι := ι₂) (false, false) = 1 := by
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using hV₂.conjTranspose_mul_self
  rw [h1, h2]; simp only [Matrix.mul_assoc]

/-- Sharp `O(√ε)` self-testing rigidity for `pauliTestGame` (stronger than the `O(ε^{1/4})` bound
stated in Theorem 5, item 4), including the explicit ancilla projection property
`IsTwoGHZAncillaProj` used in the entanglement-rank lower bound. -/
theorem pauliTestGame_rigidity_sqrt :
    ∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        [Fintype ι₃] [DecidableEq ι₃]
        (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
          (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃),
        1 - ε ≤ pauliTestGame.winProb S →
        ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
          (V₁ : Matrix ((Bool × Bool) × J₁) ι₁ ℂ)
          (V₂ : Matrix ((Bool × Bool) × J₂) ι₂ ℂ)
          (V₃ : Matrix ((Bool × Bool) × J₃) ι₃ ℂ)
          (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
          ‖ψ'‖ = 1 ∧
          IsTwoGHZAncillaProj (WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ S.state.ofLp)) ψ' ∧
          IsStateIsometric3 S.state (twoGHZTargetState ψ') (C * Real.sqrt ε) V₁ V₂ V₃ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (msObs (S.meas₁ .r1) .r1 0) (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (msObs (S.meas₁ .r1) .r1 1) (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (msObs (S.meas₁ .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (msObs (S.meas₁ .r2) .r2 1) (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (msObs (S.meas₂ .r1) .r1 0) (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (msObs (S.meas₂ .r1) .r1 1) (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (msObs (S.meas₂ .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (msObs (S.meas₂ .r2) .r2 1) (pauliZI ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (msObs (S.meas₃ .r1) .r1 0) (pauliXI ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (msObs (S.meas₃ .r1) .r1 1) (pauliIX ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (msObs (S.meas₃ .r2) .r2 0) (pauliIZ ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (msObs (S.meas₃ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₃ := by
  refine ⟨6500, by norm_num, fun ε _hε ι₁ ι₂ ι₃ _ _ _ _ _ _ S hwin => ?_⟩
  let Sd := S.dilate (false, false) (false, false) (false, false)
  have hwin_d : 1 - ε ≤ pauliTestGame.winProb Sd := by
    rw [ThreePlayerGame.winProb_dilate]
    exact hwin
  obtain ⟨J₁, J₂, J₃, _, _, _, _, _, _, W₁, W₂, W₃, ψ', hW₁, hW₂, hW₃, hψ', hproj, hst,
    hW₁Z₁, hW₁Z₂, hW₂Z₁, hW₂Z₂, hW₃Z₁, hW₃Z₂,
    hX11, hX12, hX21, hX22, hX31, hX32⟩ :=
    pauli_projective_rigidity Sd
      (S.isProjective_meas₁_dilate (false, false) (false, false) (false, false))
      (S.isProjective_meas₂_dilate (false, false) (false, false) (false, false))
      (S.isProjective_meas₃_dilate (false, false) (false, false) (false, false)) hwin_d
  let E₁ : Matrix (ι₁ × Bool × Bool) ι₁ ℂ := ancillaEmbed (false, false)
  let E₂ : Matrix (ι₂ × Bool × Bool) ι₂ ℂ := ancillaEmbed (false, false)
  let E₃ : Matrix (ι₃ × Bool × Bool) ι₃ ℂ := ancillaEmbed (false, false)
  let V₁ : Matrix ((Bool × Bool) × J₁) ι₁ ℂ := W₁ * E₁
  let V₂ : Matrix ((Bool × Bool) × J₂) ι₂ ℂ := W₂ * E₂
  let V₃ : Matrix ((Bool × Bool) × J₃) ι₃ ℂ := W₃ * E₃
  have hV₁ : IsMatrixIsometry V₁ := hW₁.comp (conjTranspose_ancillaEmbed_mul (false, false))
  have hV₂ : IsMatrixIsometry V₂ := hW₂.comp (conjTranspose_ancillaEmbed_mul (false, false))
  have hV₃ : IsMatrixIsometry V₃ := hW₃.comp (conjTranspose_ancillaEmbed_mul (false, false))
  have hVst : tripleKron V₁ V₂ V₃ *ᵥ S.state.ofLp = tripleKron W₁ W₂ W₃ *ᵥ Sd.state.ofLp := by
    rw [S.dilate_state, mulVec_mulVec, tripleKron_mul_tripleKron]
  have hZ1 : ∀ {q k T}, W₁ * msObs (Sd.meas₁ q) q k = T * W₁ →
      ‖(WithLp.toLp 2 (tripleKron (W₁ * msObs (Sd.meas₁ q) q k - T * W₁) W₂ W₃ *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 6500 * Real.sqrt ε := fun h => by
    rw [sub_eq_zero.mpr h]; simp only [tripleKron, zero_kronecker, zero_mulVec, WithLp.toLp_zero,
      norm_zero]; positivity
  have hZ2 : ∀ {q k T}, W₂ * msObs (Sd.meas₂ q) q k = T * W₂ →
      ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * msObs (Sd.meas₂ q) q k - T * W₂) W₃ *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 6500 * Real.sqrt ε := fun h => by
    rw [sub_eq_zero.mpr h]; simp only [tripleKron, kronecker_zero, zero_kronecker, zero_mulVec,
      WithLp.toLp_zero, norm_zero]; positivity
  have hZ3 : ∀ {q k T}, W₃ * msObs (Sd.meas₃ q) q k = T * W₃ →
      ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * msObs (Sd.meas₃ q) q k - T * W₃) *ᵥ Sd.state.ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 6500 * Real.sqrt ε := fun h => by
    rw [sub_eq_zero.mpr h]; simp only [tripleKron, kronecker_zero, zero_mulVec, WithLp.toLp_zero,
      norm_zero]; positivity
  have hle : 1000 * Real.sqrt ε ≤ 6500 * Real.sqrt ε := by linarith only [Real.sqrt_nonneg ε]
  refine ⟨J₁, J₂, J₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, V₁, V₂, V₃, ψ', hψ', ?_, ⟨hV₁, hV₂, hV₃, by rw [hVst]; exact hst⟩,
    op_isometric_of_dilate_ms3₁ S hW₁ hW₂ hW₃ .r1 0 _
      (by rw [← S.dilate_meas₁]; exact hX11.trans hle),
    op_isometric_of_dilate_ms3₁ S hW₁ hW₂ hW₃ .r1 1 _
      (by rw [← S.dilate_meas₁]; exact hX12.trans hle),
    op_isometric_of_dilate_ms3₁ S hW₁ hW₂ hW₃ .r2 0 _ (by rw [← S.dilate_meas₁]; exact hZ1 hW₁Z₂),
    op_isometric_of_dilate_ms3₁ S hW₁ hW₂ hW₃ .r2 1 _ (by rw [← S.dilate_meas₁]; exact hZ1 hW₁Z₁),
    op_isometric_of_dilate_ms3₂ S hW₁ hW₂ hW₃ .r1 0 _
      (by rw [← S.dilate_meas₂]; exact hX21.trans hle),
    op_isometric_of_dilate_ms3₂ S hW₁ hW₂ hW₃ .r1 1 _
      (by rw [← S.dilate_meas₂]; exact hX22.trans hle),
    op_isometric_of_dilate_ms3₂ S hW₁ hW₂ hW₃ .r2 0 _ (by rw [← S.dilate_meas₂]; exact hZ2 hW₂Z₂),
    op_isometric_of_dilate_ms3₂ S hW₁ hW₂ hW₃ .r2 1 _ (by rw [← S.dilate_meas₂]; exact hZ2 hW₂Z₁),
    op_isometric_of_dilate_ms3₃ S hW₁ hW₂ hW₃ .r1 0 _
      (by rw [← S.dilate_meas₃]; exact hX31.trans hle),
    op_isometric_of_dilate_ms3₃ S hW₁ hW₂ hW₃ .r1 1 _
      (by rw [← S.dilate_meas₃]; exact hX32.trans hle),
    op_isometric_of_dilate_ms3₃ S hW₁ hW₂ hW₃ .r2 0 _ (by rw [← S.dilate_meas₃]; exact hZ3 hW₃Z₂),
    op_isometric_of_dilate_ms3₃ S hW₁ hW₂ hW₃ .r2 1 _ (by rw [← S.dilate_meas₃]; exact hZ3 hW₃Z₁)⟩
  simpa only [hVst] using hproj

private def leftAncillaEmbed {ι : Type*} [DecidableEq ι] :
    Matrix ((Bool × Bool) × ι) ι ℂ :=
  Matrix.of fun (q, i) j => if q = (false, false) ∧ i = j then 1 else 0

private theorem isMatrixIsometry_leftAncillaEmbed {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsMatrixIsometry (leftAncillaEmbed (ι := ι)) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, leftAncillaEmbed, Matrix.of_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (false, false)
    (fun q _ hq => Finset.sum_eq_zero fun k _ => by simp [hq]) (by simp)]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  by_cases h : i = j <;> simp [h]

private theorem norm_msObs_tripleOp1_le {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M : POVM (Bool × Bool) ι₁) (q : MSQuestion) (k : Fin 3)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (hψ : ‖ψ‖ = 1) :
    ‖(WithLp.toLp 2 (tripleOp1 (msObs M q k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤
      1 := by
  let E₁ : Matrix (ι₁ × Bool × Bool) ι₁ ℂ := ancillaEmbed (false, false)
  have hE₁ : IsMatrixIsometry E₁ := conjTranspose_ancillaEmbed_mul (false, false)
  let O := msObs (M.dilate (false, false)) q k
  have hO : IsBinaryObs O := isBinaryObs_msObs _ (M.isProjective_dilate _) q k
  let w : EuclideanSpace ℂ (((ι₁ × Bool × Bool) × ι₂) × ι₃) :=
    WithLp.toLp 2 (tripleOp1 O *ᵥ (tripleKron E₁ 1 1 *ᵥ ψ.ofLp))
  have heq : tripleOp1 (msObs M q k) *ᵥ ψ.ofLp = (tripleKron E₁ 1 1)ᴴ *ᵥ w.ofLp := by
    change tripleKron (msObs M q k) 1 1 *ᵥ ψ.ofLp =
      (tripleKron E₁ 1 1)ᴴ *ᵥ (tripleKron O 1 1 *ᵥ (tripleKron E₁ 1 1 *ᵥ ψ.ofLp))
    rw [← compress_dilate_msObs M q k, mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
    simp only [conjTranspose_one, Matrix.mul_one]; rfl
  have hto : (WithLp.toLp 2 (tripleOp1 (msObs M q k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ _) =
      WithLp.toLp 2 ((tripleKron E₁ 1 1)ᴴ *ᵥ w.ofLp) := by ext p; exact congrFun heq p
  have hiso : IsMatrixIsometry (tripleKron E₁ (1 : Matrix ι₂ ι₂ ℂ) (1 : Matrix ι₃ ι₃ ℂ)) :=
    (hE₁.kronecker IsMatrixIsometry.one).kronecker IsMatrixIsometry.one
  have hOiso : IsMatrixIsometry (tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃) O) :=
    IsMatrixIsometry.of_mem_unitaryGroup
      ((hO.kronecker isBinaryObs_one).kronecker isBinaryObs_one).mem_unitaryGroup
  rw [hto]
  calc ‖(WithLp.toLp 2 ((tripleKron E₁ 1 1)ᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖
      ≤ ‖w‖ := norm_conjTranspose_isometry_mulVec_le hiso w
    _ = ‖(WithLp.toLp 2 (tripleKron E₁ 1 1 *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)‖ := by
        simpa [w] using Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hOiso
          (WithLp.toLp 2 (tripleKron E₁ 1 1 *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)
    _ = 1 := by rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hiso, hψ]

private theorem norm_msObs_tripleOp2_le {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M : POVM (Bool × Bool) ι₂) (q : MSQuestion) (k : Fin 3)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (hψ : ‖ψ‖ = 1) :
    ‖(WithLp.toLp 2 (tripleOp2 (msObs M q k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤
      1 := by
  let E₂ : Matrix (ι₂ × Bool × Bool) ι₂ ℂ := ancillaEmbed (false, false)
  have hE₂ : IsMatrixIsometry E₂ := conjTranspose_ancillaEmbed_mul (false, false)
  let O := msObs (M.dilate (false, false)) q k
  have hO : IsBinaryObs O := isBinaryObs_msObs _ (M.isProjective_dilate _) q k
  let w : EuclideanSpace ℂ ((ι₁ × (ι₂ × Bool × Bool)) × ι₃) :=
    WithLp.toLp 2 (tripleOp2 O *ᵥ (tripleKron 1 E₂ 1 *ᵥ ψ.ofLp))
  have heq : tripleOp2 (msObs M q k) *ᵥ ψ.ofLp = (tripleKron 1 E₂ 1)ᴴ *ᵥ w.ofLp := by
    change tripleKron 1 (msObs M q k) 1 *ᵥ ψ.ofLp =
      (tripleKron 1 E₂ 1)ᴴ *ᵥ (tripleKron 1 O 1 *ᵥ (tripleKron 1 E₂ 1 *ᵥ ψ.ofLp))
    rw [← compress_dilate_msObs M q k, mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
    simp only [conjTranspose_one, Matrix.mul_one]; rfl
  have hto : (WithLp.toLp 2 (tripleOp2 (msObs M q k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ _) =
      WithLp.toLp 2 ((tripleKron 1 E₂ 1)ᴴ *ᵥ w.ofLp) := by ext p; exact congrFun heq p
  have hiso : IsMatrixIsometry (tripleKron (1 : Matrix ι₁ ι₁ ℂ) E₂ (1 : Matrix ι₃ ι₃ ℂ)) :=
    (IsMatrixIsometry.one.kronecker hE₂).kronecker IsMatrixIsometry.one
  have hOiso : IsMatrixIsometry (tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃) O) :=
    IsMatrixIsometry.of_mem_unitaryGroup
      ((isBinaryObs_one.kronecker hO).kronecker isBinaryObs_one).mem_unitaryGroup
  rw [hto]
  calc ‖(WithLp.toLp 2 ((tripleKron 1 E₂ 1)ᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖
      ≤ ‖w‖ := norm_conjTranspose_isometry_mulVec_le hiso w
    _ = ‖(WithLp.toLp 2 (tripleKron 1 E₂ 1 *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)‖ := by
        simpa [w] using Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hOiso
          (WithLp.toLp 2 (tripleKron 1 E₂ 1 *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)
    _ = 1 := by rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hiso, hψ]

private theorem norm_msObs_tripleOp3_le {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (M : POVM (Bool × Bool) ι₃) (q : MSQuestion) (k : Fin 3)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (hψ : ‖ψ‖ = 1) :
    ‖(WithLp.toLp 2 (tripleOp3 (msObs M q k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃))‖ ≤
      1 := by
  let E₃ : Matrix (ι₃ × Bool × Bool) ι₃ ℂ := ancillaEmbed (false, false)
  have hE₃ : IsMatrixIsometry E₃ := conjTranspose_ancillaEmbed_mul (false, false)
  let O := msObs (M.dilate (false, false)) q k
  have hO : IsBinaryObs O := isBinaryObs_msObs _ (M.isProjective_dilate _) q k
  let w : EuclideanSpace ℂ ((ι₁ × ι₂) × (ι₃ × Bool × Bool)) :=
    WithLp.toLp 2 (tripleOp3 O *ᵥ (tripleKron 1 1 E₃ *ᵥ ψ.ofLp))
  have heq : tripleOp3 (msObs M q k) *ᵥ ψ.ofLp = (tripleKron 1 1 E₃)ᴴ *ᵥ w.ofLp := by
    change tripleKron 1 1 (msObs M q k) *ᵥ ψ.ofLp =
      (tripleKron 1 1 E₃)ᴴ *ᵥ (tripleKron 1 1 O *ᵥ (tripleKron 1 1 E₃ *ᵥ ψ.ofLp))
    rw [← compress_dilate_msObs M q k, mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
    simp only [conjTranspose_one, Matrix.mul_one]; rfl
  have hto : (WithLp.toLp 2 (tripleOp3 (msObs M q k) *ᵥ ψ.ofLp) : EuclideanSpace ℂ _) =
      WithLp.toLp 2 ((tripleKron 1 1 E₃)ᴴ *ᵥ w.ofLp) := by ext p; exact congrFun heq p
  have hiso : IsMatrixIsometry (tripleKron (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) E₃) :=
    (IsMatrixIsometry.one.kronecker IsMatrixIsometry.one).kronecker hE₃
  have hOiso : IsMatrixIsometry (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂) O) :=
    IsMatrixIsometry.of_mem_unitaryGroup
      ((isBinaryObs_one.kronecker isBinaryObs_one).kronecker hO).mem_unitaryGroup
  rw [hto]
  calc ‖(WithLp.toLp 2 ((tripleKron 1 1 E₃)ᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖
      ≤ ‖w‖ := norm_conjTranspose_isometry_mulVec_le hiso w
    _ = ‖(WithLp.toLp 2 (tripleKron 1 1 E₃ *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)‖ := by
        simpa [w] using Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hOiso
          (WithLp.toLp 2 (tripleKron 1 1 E₃ *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)
    _ = 1 := by rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hiso, hψ]

/-- Self-testing rigidity of `pauliTestGame` with `δ = O(ε^{1/4})` (`thm:3pauli`, item 4). -/
theorem pauliTestGame_rigidity :
    ∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        [Fintype ι₃] [DecidableEq ι₃]
        (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
          (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃),
        1 - ε ≤ pauliTestGame.winProb S →
        ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
          (V₁ : Matrix ((Bool × Bool) × J₁) ι₁ ℂ)
          (V₂ : Matrix ((Bool × Bool) × J₂) ι₂ ℂ)
          (V₃ : Matrix ((Bool × Bool) × J₃) ι₃ ℂ)
          (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
          ‖ψ'‖ = 1 ∧
          IsStateIsometric3 S.state (twoGHZTargetState ψ') (C * ε ^ (1 / 4 : ℝ)) V₁ V₂ V₃ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r1) .r1 0)
            (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r1) .r1 1)
            (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r2) .r2 0)
            (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r1) .r1 0)
            (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r1) .r1 1)
            (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r2) .r2 0)
            (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r1) .r1 0)
            (pauliXI ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r1) .r1 1)
            (pauliIX ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r2) .r2 0)
            (pauliIZ ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₃ := by
  obtain ⟨C, hC, hsqrt⟩ := pauliTestGame_rigidity_sqrt
  refine ⟨max C 2, lt_of_lt_of_le hC (le_max_left _ _), fun ε hε ι₁ ι₂ ι₃ _ _ _ _ _ _ S hwin => ?_⟩
  by_cases hε1 : ε ≤ 1
  · have hpow : Real.sqrt ε ≤ ε ^ (1 / 4 : ℝ) := by
      rcases eq_or_lt_of_le hε with rfl | hpos
      · simp
      · rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hε1 (by norm_num)
    have hmul : C * Real.sqrt ε ≤ max C 2 * ε ^ (1 / 4 : ℝ) :=
      mul_le_mul (le_max_left C 2) hpow (Real.sqrt_nonneg ε)
        (le_trans (le_of_lt hC) (le_max_left _ _))
    obtain ⟨J₁, J₂, J₃, _, _, _, _, _, _, V₁, V₂, V₃, ψ', hψ', _, hst,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hsqrt ε hε S hwin
    exact ⟨J₁, J₂, J₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, V₁, V₂, V₃, ψ', hψ',
      ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.trans hmul⟩,
      ⟨h1.1, h1.2.trans hmul⟩, ⟨h2.1, h2.2.trans hmul⟩,
      ⟨h3.1, h3.2.trans hmul⟩, ⟨h4.1, h4.2.trans hmul⟩,
      ⟨h5.1, h5.2.trans hmul⟩, ⟨h6.1, h6.2.trans hmul⟩,
      ⟨h7.1, h7.2.trans hmul⟩, ⟨h8.1, h8.2.trans hmul⟩,
      ⟨h9.1, h9.2.trans hmul⟩, ⟨h10.1, h10.2.trans hmul⟩,
      ⟨h11.1, h11.2.trans hmul⟩, ⟨h12.1, h12.2.trans hmul⟩⟩
  · push Not at hε1
    have h1pow : (1 : ℝ) ≤ ε ^ (1 / 4 : ℝ) := Real.one_le_rpow (le_of_lt hε1) (by norm_num)
    have h2le : (2 : ℝ) ≤ max C 2 * ε ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = 2 * 1 := by ring
        _ ≤ max C 2 * ε ^ (1 / 4 : ℝ) := mul_le_mul (le_max_right C 2) h1pow (by norm_num)
            (le_trans (by norm_num) (le_max_right C 2))
    let V₁ : Matrix ((Bool × Bool) × ι₁) ι₁ ℂ := leftAncillaEmbed
    let V₂ : Matrix ((Bool × Bool) × ι₂) ι₂ ℂ := leftAncillaEmbed
    let V₃ : Matrix ((Bool × Bool) × ι₃) ι₃ ℂ := leftAncillaEmbed
    have hV₁ : IsMatrixIsometry V₁ := isMatrixIsometry_leftAncillaEmbed
    have hV₂ : IsMatrixIsometry V₂ := isMatrixIsometry_leftAncillaEmbed
    have hV₃ : IsMatrixIsometry V₃ := isMatrixIsometry_leftAncillaEmbed
    have htriv1 : ∀ q k P, IsBinaryObs P →
        IsOpIsometric3₁ S.state (max C 2 * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ q) q k)
          (P ⊗ₖ 1) V₁ := by
      intro q k P hP
      refine ⟨hV₁, ?_⟩
      have hsub : (WithLp.toLp 2 (tripleOp1 (msObs (S.meas₁ q) q k -
          V₁ᴴ * (P ⊗ₖ 1) * V₁) *ᵥ S.state.ofLp) : EuclideanSpace ℂ _) =
          WithLp.toLp 2 (tripleOp1 (msObs (S.meas₁ q) q k) *ᵥ S.state.ofLp) -
          WithLp.toLp 2 (tripleOp1 (V₁ᴴ * (P ⊗ₖ 1) * V₁) *ᵥ S.state.ofLp) := by
        ext p
        change (tripleKron _ 1 1 *ᵥ S.state.ofLp) p = _
        rw [tripleKron_sub_left, sub_mulVec]; rfl
      rw [hsub]
      have ha := norm_msObs_tripleOp1_le (S.meas₁ q) q k S.state S.norm_state
      have hb : ‖(WithLp.toLp 2 (tripleOp1 (V₁ᴴ * (P ⊗ₖ 1) * V₁) *ᵥ S.state.ofLp) :
          EuclideanSpace ℂ _)‖ ≤ 1 := by
        let w : EuclideanSpace ℂ ((((Bool × Bool) × ι₁) × ι₂) × ι₃) :=
          WithLp.toLp 2 (tripleOp1 (P ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)) *ᵥ
            (tripleKron V₁ 1 1 *ᵥ S.state.ofLp))
        have heq : tripleOp1 (V₁ᴴ * (P ⊗ₖ 1) * V₁) *ᵥ S.state.ofLp =
            (tripleKron V₁ 1 1)ᴴ *ᵥ w.ofLp := by
          change tripleKron (V₁ᴴ * (P ⊗ₖ 1) * V₁) 1 1 *ᵥ S.state.ofLp =
            (tripleKron V₁ 1 1)ᴴ *ᵥ (tripleKron (P ⊗ₖ 1) 1 1 *ᵥ (tripleKron V₁ 1 1 *ᵥ S.state.ofLp))
          rw [mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron, tripleKron_mul_tripleKron,
            tripleKron_mul_tripleKron]
          simp only [conjTranspose_one, Matrix.mul_one]
        have hto : (WithLp.toLp 2 (tripleOp1 (V₁ᴴ * (P ⊗ₖ 1) * V₁) *ᵥ S.state.ofLp) :
            EuclideanSpace ℂ _) = WithLp.toLp 2 ((tripleKron V₁ 1 1)ᴴ *ᵥ w.ofLp) := by
          ext p; exact congrFun heq p
        have hiso : IsMatrixIsometry (tripleKron V₁ (1 : Matrix ι₂ ι₂ ℂ) (1 : Matrix ι₃ ι₃ ℂ)) :=
          (hV₁.kronecker IsMatrixIsometry.one).kronecker IsMatrixIsometry.one
        have hT : IsBinaryObs (P ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ)) := hP.kronecker isBinaryObs_one
        have hTiso : IsMatrixIsometry (tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃)
            (P ⊗ₖ (1 : Matrix ι₁ ι₁ ℂ))) :=
          IsMatrixIsometry.of_mem_unitaryGroup
            ((hT.kronecker isBinaryObs_one).kronecker isBinaryObs_one).mem_unitaryGroup
        rw [hto]
        calc ‖(WithLp.toLp 2 ((tripleKron V₁ 1 1)ᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖
            ≤ ‖w‖ := norm_conjTranspose_isometry_mulVec_le hiso w
          _ = ‖(WithLp.toLp 2 (tripleKron V₁ 1 1 *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ := by
              simpa [w] using Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hTiso
                (WithLp.toLp 2 (tripleKron V₁ 1 1 *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)
          _ = 1 := by rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hiso, S.norm_state]
      exact (norm_sub_le _ _).trans (by linarith only [ha, hb, h2le])
    have htriv2 : ∀ q k P, IsBinaryObs P →
        IsOpIsometric3₂ S.state (max C 2 * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ q) q k)
          (P ⊗ₖ 1) V₂ := by
      intro q k P hP
      refine ⟨hV₂, ?_⟩
      have hsub : (WithLp.toLp 2 (tripleOp2 (msObs (S.meas₂ q) q k -
          V₂ᴴ * (P ⊗ₖ 1) * V₂) *ᵥ S.state.ofLp) : EuclideanSpace ℂ _) =
          WithLp.toLp 2 (tripleOp2 (msObs (S.meas₂ q) q k) *ᵥ S.state.ofLp) -
          WithLp.toLp 2 (tripleOp2 (V₂ᴴ * (P ⊗ₖ 1) * V₂) *ᵥ S.state.ofLp) := by
        ext p
        change (tripleKron 1 _ 1 *ᵥ S.state.ofLp) p = _
        rw [tripleKron_sub_mid, sub_mulVec]; rfl
      rw [hsub]
      have ha := norm_msObs_tripleOp2_le (S.meas₂ q) q k S.state S.norm_state
      have hb : ‖(WithLp.toLp 2 (tripleOp2 (V₂ᴴ * (P ⊗ₖ 1) * V₂) *ᵥ S.state.ofLp) :
          EuclideanSpace ℂ _)‖ ≤ 1 := by
        let w : EuclideanSpace ℂ ((ι₁ × ((Bool × Bool) × ι₂)) × ι₃) :=
          WithLp.toLp 2 (tripleOp2 (P ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *ᵥ
            (tripleKron 1 V₂ 1 *ᵥ S.state.ofLp))
        have heq : tripleOp2 (V₂ᴴ * (P ⊗ₖ 1) * V₂) *ᵥ S.state.ofLp =
            (tripleKron 1 V₂ 1)ᴴ *ᵥ w.ofLp := by
          change tripleKron 1 (V₂ᴴ * (P ⊗ₖ 1) * V₂) 1 *ᵥ S.state.ofLp =
            (tripleKron 1 V₂ 1)ᴴ *ᵥ (tripleKron 1 (P ⊗ₖ 1) 1 *ᵥ (tripleKron 1 V₂ 1 *ᵥ S.state.ofLp))
          rw [mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron, tripleKron_mul_tripleKron,
            tripleKron_mul_tripleKron]
          simp only [conjTranspose_one, Matrix.mul_one]
        have hto : (WithLp.toLp 2 (tripleOp2 (V₂ᴴ * (P ⊗ₖ 1) * V₂) *ᵥ S.state.ofLp) :
            EuclideanSpace ℂ _) = WithLp.toLp 2 ((tripleKron 1 V₂ 1)ᴴ *ᵥ w.ofLp) := by
          ext p; exact congrFun heq p
        have hiso : IsMatrixIsometry (tripleKron (1 : Matrix ι₁ ι₁ ℂ) V₂ (1 : Matrix ι₃ ι₃ ℂ)) :=
          (IsMatrixIsometry.one.kronecker hV₂).kronecker IsMatrixIsometry.one
        have hT : IsBinaryObs (P ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) := hP.kronecker isBinaryObs_one
        have hTiso : IsMatrixIsometry (tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃)
            (P ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ))) :=
          IsMatrixIsometry.of_mem_unitaryGroup
            ((isBinaryObs_one.kronecker hT).kronecker isBinaryObs_one).mem_unitaryGroup
        rw [hto]
        calc ‖(WithLp.toLp 2 ((tripleKron 1 V₂ 1)ᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖
            ≤ ‖w‖ := norm_conjTranspose_isometry_mulVec_le hiso w
          _ = ‖(WithLp.toLp 2 (tripleKron 1 V₂ 1 *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ := by
              simpa [w] using Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hTiso
                (WithLp.toLp 2 (tripleKron 1 V₂ 1 *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)
          _ = 1 := by rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hiso, S.norm_state]
      exact (norm_sub_le _ _).trans (by linarith only [ha, hb, h2le])
    have htriv3 : ∀ q k P, IsBinaryObs P →
        IsOpIsometric3₃ S.state (max C 2 * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ q) q k)
          (P ⊗ₖ 1) V₃ := by
      intro q k P hP
      refine ⟨hV₃, ?_⟩
      have hsub : (WithLp.toLp 2 (tripleOp3 (msObs (S.meas₃ q) q k -
          V₃ᴴ * (P ⊗ₖ 1) * V₃) *ᵥ S.state.ofLp) : EuclideanSpace ℂ _) =
          WithLp.toLp 2 (tripleOp3 (msObs (S.meas₃ q) q k) *ᵥ S.state.ofLp) -
          WithLp.toLp 2 (tripleOp3 (V₃ᴴ * (P ⊗ₖ 1) * V₃) *ᵥ S.state.ofLp) := by
        ext p
        change (tripleKron 1 1 _ *ᵥ S.state.ofLp) p = _
        rw [tripleKron_sub_right, sub_mulVec]; rfl
      rw [hsub]
      have ha := norm_msObs_tripleOp3_le (S.meas₃ q) q k S.state S.norm_state
      have hb : ‖(WithLp.toLp 2 (tripleOp3 (V₃ᴴ * (P ⊗ₖ 1) * V₃) *ᵥ S.state.ofLp) :
          EuclideanSpace ℂ _)‖ ≤ 1 := by
        let w : EuclideanSpace ℂ ((ι₁ × ι₂) × ((Bool × Bool) × ι₃)) :=
          WithLp.toLp 2 (tripleOp3 (P ⊗ₖ (1 : Matrix ι₃ ι₃ ℂ)) *ᵥ
            (tripleKron 1 1 V₃ *ᵥ S.state.ofLp))
        have heq : tripleOp3 (V₃ᴴ * (P ⊗ₖ 1) * V₃) *ᵥ S.state.ofLp =
            (tripleKron 1 1 V₃)ᴴ *ᵥ w.ofLp := by
          change tripleKron 1 1 (V₃ᴴ * (P ⊗ₖ 1) * V₃) *ᵥ S.state.ofLp =
            (tripleKron 1 1 V₃)ᴴ *ᵥ (tripleKron 1 1 (P ⊗ₖ 1) *ᵥ (tripleKron 1 1 V₃ *ᵥ S.state.ofLp))
          rw [mulVec_mulVec, mulVec_mulVec, conjTranspose_tripleKron, tripleKron_mul_tripleKron,
            tripleKron_mul_tripleKron]
          simp only [conjTranspose_one, Matrix.mul_one]
        have hto : (WithLp.toLp 2 (tripleOp3 (V₃ᴴ * (P ⊗ₖ 1) * V₃) *ᵥ S.state.ofLp) :
            EuclideanSpace ℂ _) = WithLp.toLp 2 ((tripleKron 1 1 V₃)ᴴ *ᵥ w.ofLp) := by
          ext p; exact congrFun heq p
        have hiso : IsMatrixIsometry (tripleKron (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) V₃) :=
          (IsMatrixIsometry.one.kronecker IsMatrixIsometry.one).kronecker hV₃
        have hT : IsBinaryObs (P ⊗ₖ (1 : Matrix ι₃ ι₃ ℂ)) := hP.kronecker isBinaryObs_one
        have hTiso : IsMatrixIsometry (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂)
            (P ⊗ₖ (1 : Matrix ι₃ ι₃ ℂ))) :=
          IsMatrixIsometry.of_mem_unitaryGroup
            ((isBinaryObs_one.kronecker isBinaryObs_one).kronecker hT).mem_unitaryGroup
        rw [hto]
        calc ‖(WithLp.toLp 2 ((tripleKron 1 1 V₃)ᴴ *ᵥ w.ofLp) : EuclideanSpace ℂ _)‖
            ≤ ‖w‖ := norm_conjTranspose_isometry_mulVec_le hiso w
          _ = ‖(WithLp.toLp 2 (tripleKron 1 1 V₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ := by
              simpa [w] using Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hTiso
                (WithLp.toLp 2 (tripleKron 1 1 V₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)
          _ = 1 := by rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hiso, S.norm_state]
      exact (norm_sub_le _ _).trans (by linarith only [ha, hb, h2le])
    have hbinXI : IsBinaryObs pauliXI := isBinaryObs_sigmaX.kronecker isBinaryObs_one
    have hbinIX : IsBinaryObs pauliIX := isBinaryObs_one.kronecker isBinaryObs_sigmaX
    have hbinZI : IsBinaryObs pauliZI := isBinaryObs_sigmaZ.kronecker isBinaryObs_one
    have hbinIZ : IsBinaryObs pauliIZ := isBinaryObs_one.kronecker isBinaryObs_sigmaZ
    refine ⟨ι₁, ι₂, ι₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, V₁, V₂, V₃, S.state, S.norm_state, ⟨hV₁, hV₂, hV₃, ?_⟩,
      htriv1 .r1 0 pauliXI hbinXI, htriv1 .r1 1 pauliIX hbinIX,
      htriv1 .r2 0 pauliIZ hbinIZ, htriv1 .r2 1 pauliZI hbinZI,
      htriv2 .r1 0 pauliXI hbinXI, htriv2 .r1 1 pauliIX hbinIX,
      htriv2 .r2 0 pauliIZ hbinIZ, htriv2 .r2 1 pauliZI hbinZI,
      htriv3 .r1 0 pauliXI hbinXI, htriv3 .r1 1 pauliIX hbinIX,
      htriv3 .r2 0 pauliIZ hbinIZ, htriv3 .r2 1 pauliZI hbinZI⟩
    calc ‖twoGHZTargetState S.state - WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ S.state.ofLp)‖
        ≤ ‖twoGHZTargetState S.state‖ +
            ‖(WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ S.state.ofLp) : EuclideanSpace ℂ _)‖ :=
          norm_sub_le _ _
      _ = 2 := by
          dsimp only [tripleKron]
          rw [norm_twoGHZTargetState, S.norm_state,
            Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hV₁.kronecker hV₂).kronecker hV₃),
            S.norm_state]
          norm_num
      _ ≤ max C 2 * ε ^ (1 / 4 : ℝ) := h2le

/-- Theorem 5 (`thm:3pauli`): the three-player `Pauli` test (`pauliTestGame`) has uniform marginals
over `MSQuestion`, 2-bit answers, probability-1 completeness on eigenvalue-1 eigenstates of
`G(X₁, Y₁) · G(X₂, Y₂)`, and `O(ε^{1/4})` self-testing rigidity to `|GHZ⟩⊗² ⊗ |ψ'⟩` and two-qubit
`σ_x, σ_z` Pauli observables. -/
theorem thm_3pauli :
    (pauliTestGame.seed.map (fun r => (pauliTestGame.query r).1) =
        Cslib.Probability.PMF.uniformOfFintype MSQuestion ∧
      pauliTestGame.seed.map (fun r => (pauliTestGame.query r).2.1) =
        Cslib.Probability.PMF.uniformOfFintype MSQuestion ∧
      pauliTestGame.seed.map (fun r => (pauliTestGame.query r).2.2) =
        Cslib.Probability.PMF.uniformOfFintype MSQuestion) ∧
    Fintype.card (Bool × Bool) = 4 ∧
    (∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
        [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
        {X₁₁ Y₁₁ Z₁₁ X₁₂ Y₁₂ Z₁₂ : Matrix ι₁ ι₁ ℂ}
        {X₂₁ Y₂₁ Z₂₁ X₂₂ Y₂₂ Z₂₂ : Matrix ι₂ ι₂ ℂ}
        {X₃₁ Y₃₁ Z₃₁ X₃₂ Y₃₂ Z₃₂ : Matrix ι₃ ι₃ ℂ},
      IsPauliTriple X₁₁ Y₁₁ Z₁₁ → IsPauliTriple X₁₂ Y₁₂ Z₁₂ →
      Commute X₁₁ X₁₂ → Commute X₁₁ Y₁₂ → Commute X₁₁ Z₁₂ →
      Commute Y₁₁ X₁₂ → Commute Y₁₁ Y₁₂ → Commute Y₁₁ Z₁₂ →
      Commute Z₁₁ X₁₂ → Commute Z₁₁ Y₁₂ → Commute Z₁₁ Z₁₂ →
      IsPauliTriple X₂₁ Y₂₁ Z₂₁ → IsPauliTriple X₂₂ Y₂₂ Z₂₂ →
      Commute X₂₁ X₂₂ → Commute X₂₁ Y₂₂ → Commute X₂₁ Z₂₂ →
      Commute Y₂₁ X₂₂ → Commute Y₂₁ Y₂₂ → Commute Y₂₁ Z₂₂ →
      Commute Z₂₁ X₂₂ → Commute Z₂₁ Y₂₂ → Commute Z₂₁ Z₂₂ →
      IsPauliTriple X₃₁ Y₃₁ Z₃₁ → IsPauliTriple X₃₂ Y₃₂ Z₃₂ →
      Commute X₃₁ X₃₂ → Commute X₃₁ Y₃₂ → Commute X₃₁ Z₃₂ →
      Commute Y₃₁ X₃₂ → Commute Y₃₁ Y₃₂ → Commute Y₃₁ Z₃₂ →
      Commute Z₃₁ X₃₂ → Commute Z₃₁ Y₃₂ → Commute Z₃₁ Z₃₂ →
      ∃ ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃), ‖ψ‖ = 1 ∧
        (ghzOperator X₁₁ Y₁₁ X₂₁ Y₂₁ X₃₁ Y₃₁ * ghzOperator X₁₂ Y₁₂ X₂₂ Y₂₂ X₃₂ Y₃₂) *ᵥ ψ.ofLp =
          ψ.ofLp ∧
        ∃ S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
            (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃,
          S.state = ψ ∧ pauliTestGame.winProb S = 1) ∧
    (∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        [Fintype ι₃] [DecidableEq ι₃]
        (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
          (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃),
        1 - ε ≤ pauliTestGame.winProb S →
        ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
          (V₁ : Matrix ((Bool × Bool) × J₁) ι₁ ℂ)
          (V₂ : Matrix ((Bool × Bool) × J₂) ι₂ ℂ)
          (V₃ : Matrix ((Bool × Bool) × J₃) ι₃ ℂ)
          (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
          ‖ψ'‖ = 1 ∧
          IsStateIsometric3 S.state (twoGHZTargetState ψ') (C * ε ^ (1 / 4 : ℝ)) V₁ V₂ V₃ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r1) .r1 0)
            (pauliXI ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r1) .r1 1)
            (pauliIX ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r2) .r2 0)
            (pauliIZ ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₁ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₁ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₁ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r1) .r1 0)
            (pauliXI ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r1) .r1 1)
            (pauliIX ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r2) .r2 0)
            (pauliIZ ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₂ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₂ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₂ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r1) .r1 0)
            (pauliXI ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r1) .r1 1)
            (pauliIX ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r2) .r2 0)
            (pauliIZ ⊗ₖ 1) V₃ ∧
          IsOpIsometric3₃ S.state (C * ε ^ (1 / 4 : ℝ)) (msObs (S.meas₃ .r2) .r2 1)
            (pauliZI ⊗ₖ 1) V₃) :=
  ⟨⟨pauliTestGame_marginal₁, pauliTestGame_marginal₂, pauliTestGame_marginal₃⟩, by decide,
    fun h11 h12 c1XX c1XY c1XZ c1YX c1YY c1YZ c1ZX c1ZY c1ZZ
        h21 h22 c2XX c2XY c2XZ c2YX c2YY c2YZ c2ZX c2ZY c2ZZ
        h31 h32 c3XX c3XY c3XZ c3YX c3YY c3YZ c3ZX c3ZY c3ZZ => by
      obtain ⟨ψ, hψ, heig, S, hS, _, _, _, hwin⟩ := pauliTestGame_completeness
        h11 h12 c1XX c1XY c1XZ c1YX c1YY c1YZ c1ZX c1ZY c1ZZ
        h21 h22 c2XX c2XY c2XZ c2YX c2YY c2YZ c2ZX c2ZY c2ZZ
        h31 h32 c3XX c3XY c3XZ c3YX c3YY c3YZ c3ZX c3ZY c3ZZ
      exact ⟨ψ, hψ, heig, S, hS, hwin⟩,
    pauliTestGame_rigidity⟩

end Papers.arxiv_1802_04926
