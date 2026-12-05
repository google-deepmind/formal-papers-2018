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

public import Papers.arxiv_1802_04926.Defs
public import Papers.arxiv_1802_04926.PauliTest
public import Papers.arxiv_1802_04926.EmbezzlementBound
public import Papers.arxiv_1802_04926.Game
public import Papers.arxiv_1802_04926.Completeness
public import Papers.arxiv_1802_04926.SoundnessParts
public import Papers.arxiv_1802_04926.SoundnessPartD
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod

/-!
# Soundness of `G_{3EMB}` and Main Theorem (`lem:soundness`, `thm:main`)

This module completes the proof of Lemma 8 (`lem:soundness`, Section 4) and Theorem 1 (`thm:main`,
Section 1) of Ji, Leung, and Vidick, *A three-player coherent state embezzlement game*
(`arXiv:1802.04926`):
1. Part (a) lifting + invoking Parts (b) and (c) from `SoundnessParts.lean`.
2. Part (d) eigenbasis-free coherent embezzlement reduction using `pauliTest_ms_approx_relations₁`
   and `pauliTest_stab_err`.
3. Entropic dimension lower bounds across both cuts `(V, A) : B` and `(V, B) : A` via
   `bipartite_embezzlement_rank_bound` (`EmbezzlementBound.lean`).
4. `lem_soundness`, `game3EMB_winProb_lt_one`, and `thm_main`.

## Main results

* `lem_soundness`: any finite-dimensional strategy winning `game3EMB` with probability `≥ 1 - ε`
  requires local dimension `2^{Ω(ε^{-c})}` for both `P_A` and `P_B` (proved with `c = 1/4`).
* `game3EMB_winProb_lt_one`: every finite-dimensional quantum strategy wins `game3EMB` with
  probability strictly less than `1`.
* `thm_main`: Theorem 1 (`thm:main`), combining question/answer sizes, `lem_completeness`, and
  `lem_soundness`.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder


/-! ### Auxiliary rpow helpers -/


private theorem sqrt_sqrt_eq_rpow_quarter {ε : ℝ} (hε : 0 ≤ ε) :
    Real.sqrt (Real.sqrt ε) = ε ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε]
  congr 1; norm_num

private theorem sqrt_le_rpow_quarter {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.sqrt ε ≤ ε ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by norm_num) (by norm_num)

private theorem le_sqrt_of_le_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ≤ Real.sqrt ε := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith

/-! ### Part (a) lifting and assembly of Parts (a)–(c) -/

private theorem winProb_extendIsometry {R Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Finite R] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]
    [Fintype A₃] [DecidableEq A₃]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (G : ThreePlayerGame R Q₁ Q₂ Q₃ A₁ A₂ A₃)
    (S : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ ι₁ ι₂ ι₃)
    (V₁ : Matrix κ₁ ι₁ ℂ) (V₂ : Matrix κ₂ ι₂ ℂ) (V₃ : Matrix κ₃ ι₃ ℂ)
    (hV₁ : IsMatrixIsometry V₁) (hV₂ : IsMatrixIsometry V₂) (hV₃ : IsMatrixIsometry V₃)
    (a₁₀ : A₁) (a₂₀ : A₂) (a₃₀ : A₃) :
    let S_ext : ThreePlayerStrategy Q₁ Q₂ Q₃ A₁ A₂ A₃ κ₁ κ₂ κ₃ :=
      { state := WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ S.state.ofLp)
        norm_state := by
          dsimp only [tripleKron]
          rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
            ((hV₁.kronecker hV₂).kronecker hV₃), S.norm_state]
        meas₁ := fun q => povmExtendIsometry (S.meas₁ q) V₁ hV₁ a₁₀
        meas₂ := fun q => povmExtendIsometry (S.meas₂ q) V₂ hV₂ a₂₀
        meas₃ := fun q => povmExtendIsometry (S.meas₃ q) V₃ hV₃ a₃₀ }
    G.winProb S_ext = G.winProb S := by
  have := Fintype.ofFinite R
  intro S_ext
  rw [ThreePlayerGame.winProb_eq_sum, ThreePlayerGame.winProb_eq_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg ((G.seed r).toReal * ·) ?_
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
    Finset.sum_congr rfl fun a₃ _ => ?_
  split_ifs
  · simp only [ThreePlayerStrategy.prob_eq, S_ext]
    congr 1
    rw [mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron, tripleKron_mul_tripleKron, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, povmExtendIsometry_compress, povmExtendIsometry_compress,
      povmExtendIsometry_compress]
  · rfl

private theorem soundness_parts_abc :
    ∃ (C₁ C₂ C₃ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
      ∀ {ιV ιA ιB : Type} [Fintype ιV] [DecidableEq ιV] [Fintype ιA] [DecidableEq ιA]
        [Fintype ιB] [DecidableEq ιB]
        (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
          ιV ιA ιB),
        1 - ε ≤ game3EMB.winProb S →
        ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
          (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃))
          (S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
            ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃)),
          ‖ψ'‖ = 1 ∧
          S₁.state = twoGHZTargetState ψ' ∧
          (∀ q, (S₁.meas₁ q).toMeasurement.IsProjective) ∧
          (∀ q, (S₁.meas₂ q).toMeasurement.IsProjective) ∧
          (∀ q, (S₁.meas₃ q).toMeasurement.IsProjective) ∧
          (partialTraceLeft (pureState ψ')).rank ≤ 16 * Fintype.card ιB ∧
          (partialTraceLeft (pureState (swap23Vec ψ'))).rank ≤ 16 * Fintype.card ιA ∧
          1 - C₁ * Real.sqrt ε ≤ game3EMB_d.winProb S₁ ∧
          (∀ w : MSQuestion,
            ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
              EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤
              C₂ * ε ^ (1 / 4 : ℝ)) ∧
          ‖(WithLp.toLp 2 (tripleOp1 (msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1 -
              (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ (idealPostState ψ').ofLp) :
            EuclideanSpace ℂ _)‖ ≤ C₃ * ε ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hrig⟩ := pauliTestGame_rigidity_sqrt
  let C₁ : ℝ := 4 + 4 * C₀
  let Cη : ℝ := Real.sqrt (4 * C₀) + 8 * C₀ + 120
  let C₂ : ℝ := Real.sqrt (48 * C₁) + 3 * Cη
  let C₃ : ℝ := 2 * Real.sqrt 2 * C₂ + Real.sqrt 2 * (Real.sqrt (4 * C₁) + Cη)
  have hC₁_pos : 0 < C₁ := by positivity
  have hCη_pos : 0 < Cη := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨C₁, C₂, C₃, hC₁_pos, hC₂_pos, hC₃_pos, ?_⟩
  intro ε hε0 hε1 ιV ιA ιB _ _ _ _ _ _ S hwin
  let : DecidableEq (((ιV × PVAnswer) × (ιA × PABAnswer)) × (ιB × PABAnswer)) :=
    @instDecidableEqProd _ _ (@instDecidableEqProd _ _ inferInstance inferInstance) inferInstance
  let Sd := S.dilate (false, (false, false)) (false, false) (false, false)
  have hwin_d : 1 - ε ≤ game3EMB.winProb Sd := by
    rw [ThreePlayerGame.winProb_dilate]; exact hwin
  obtain ⟨hPa, hPb, hPc, hPd⟩ := game3EMB_parts_winProb_ge Sd hwin_d
  have hPd1 := S.isProjective_meas₁_dilate (false, (false, false)) (false, false) (false, false)
  have hPd2 := S.isProjective_meas₂_dilate (false, (false, false)) (false, false) (false, false)
  have hPd3 := S.isProjective_meas₃_dilate (false, (false, false)) (false, false) (false, false)
  -- Restrict Sd to Part (a) as a projective pauliTestGame strategy S_a
  let S_a : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool)
      (ιV × PVAnswer) (ιA × PABAnswer) (ιB × PABAnswer) :=
    { state := Sd.state
      norm_state := Sd.norm_state
      meas₁ := fun q => pvMarginalPOVM (Sd.meas₁ (false, q))
      meas₂ := fun q => Sd.meas₂ (false, q)
      meas₃ := fun q => Sd.meas₃ (false, q) }
  have hSa_P1 : ∀ q, (S_a.meas₁ q).toMeasurement.IsProjective :=
    fun q => isProjective_pvMarginalPOVM _ (hPd1 (false, q))
  have hSa_P2 : ∀ q, (S_a.meas₂ q).toMeasurement.IsProjective := fun q => hPd2 (false, q)
  have hSa_P3 : ∀ q, (S_a.meas₃ q).toMeasurement.IsProjective := fun q => hPd3 (false, q)
  have hSa_win : 1 - 4 * ε ≤ pauliTestGame.winProb S_a := by
    have heq : pauliTestGame.winProb S_a = game3EMB_a.winProb Sd := by
      rw [ThreePlayerGame.winProb_eq_sum, ThreePlayerGame.winProb_eq_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsd : (pauliTestGame.seed r).toReal = (game3EMB_a.seed r).toReal := by
        rw [game3EMB_a_seed_toReal, pauliTestGame_seed]
        simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
          card_msQuestion, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul,
          ENNReal.toReal_ofNat]
        norm_num
      rw [hsd]; congr 1
      simp only [pauliTestGame_query, pauliTestGame_accepts, game3EMB_a_query, game3EMB_a_accepts]
      have hprob_v : ∀ (v a b : Bool × Bool),
          S_a.prob r.1 r.2.1 r.2.2 v a b =
            Sd.prob (false, r.1) (false, r.2.1) (false, r.2.2) (false, v) a b +
            Sd.prob (false, r.1) (false, r.2.1) (false, r.2.2) (true, v) a b := fun v a b => by
        simp only [ThreePlayerStrategy.prob_eq, S_a]
        change (star Sd.state.ofLp ⬝ᵥ (tripleKron
          ((Sd.meas₁ (false, r.1)).effect (false, v) + (Sd.meas₁ (false, r.1)).effect (true, v))
          ((Sd.meas₂ (false, r.2.1)).effect a) ((Sd.meas₃ (false, r.2.2)).effect b) *ᵥ
          Sd.state.ofLp)).re = _
        dsimp only [tripleKron]
        rw [add_kronecker, add_kronecker, add_mulVec, dotProduct_add, Complex.add_re]
      conv_rhs =>
        rw [Fintype.sum_prod_type (α₁ := Bool), Fintype.sum_bool, add_comm,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact hprob_v v a b
      · ring
    rw [heq]; exact hPa
  obtain ⟨J₁, J₂, J₃, _, _, _, _, _, _, V₁, V₂, V₃, ψ', hψ', hproj, hst_iso,
    _, _, _, _, hA_r1_0, _, hA_r2_0, hA_r2_1, hB_r1_0, _, _, _⟩ :=
    hrig (4 * ε) (by linarith) S_a hSa_win
  have hV₁ : IsMatrixIsometry V₁ := hst_iso.1
  have hV₂ : IsMatrixIsometry V₂ := hst_iso.2.1
  have hV₃ : IsMatrixIsometry V₃ := hst_iso.2.2.1
  have hsqrt4 : Real.sqrt (4 * ε) = 2 * Real.sqrt ε := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hst_close : ‖twoGHZTargetState ψ' -
      WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ Sd.state.ofLp)‖ ≤ 2 * C₀ * Real.sqrt ε := by
    have h := hst_iso.2.2.2
    rw [hsqrt4] at h
    simpa [mul_assoc, mul_left_comm] using h
  -- Rank bounds from IsTwoGHZAncillaProj
  have hrankB : (partialTraceLeft (pureState ψ')).rank ≤ 16 * Fintype.card ιB := by
    have h := rank_partialTraceLeft_le_of_isTwoGHZAncillaProj Sd.norm_state hproj
    rw [Fintype.card_prod, card_pabAnswer] at h
    omega
  have hrankA : (partialTraceLeft (pureState (swap23Vec ψ'))).rank ≤ 16 * Fintype.card ιA := by
    have h := rank_partialTraceMid_le_of_isTwoGHZAncillaProj Sd.norm_state hproj
    rw [Fintype.card_prod, card_pabAnswer] at h
    omega
  -- Construct lifted projective strategy S₁ on twoGHZTargetState ψ'
  let S₁ : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃) :=
    { state := twoGHZTargetState ψ'
      norm_state := by rw [norm_twoGHZTargetState, hψ']
      meas₁ := fun q => povmExtendIsometry (Sd.meas₁ q) V₁ hV₁ (false, (false, false))
      meas₂ := fun q => povmExtendIsometry (Sd.meas₂ q) V₂ hV₂ (false, false)
      meas₃ := fun q => povmExtendIsometry (Sd.meas₃ q) V₃ hV₃ (false, false) }
  let S_ext : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ((Bool × Bool) × J₁) ((Bool × Bool) × J₂) ((Bool × Bool) × J₃) :=
    { state := WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ Sd.state.ofLp)
      norm_state := by
        dsimp only [tripleKron]
        rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
          ((hV₁.kronecker hV₂).kronecker hV₃), Sd.norm_state]
      meas₁ := S₁.meas₁
      meas₂ := S₁.meas₂
      meas₃ := S₁.meas₃ }
  have hS1_P1 : ∀ q, (S₁.meas₁ q).toMeasurement.IsProjective :=
    fun q => isProjective_povmExtendIsometry (hPd1 q) V₁ hV₁ _
  have hS1_P2 : ∀ q, (S₁.meas₂ q).toMeasurement.IsProjective :=
    fun q => isProjective_povmExtendIsometry (hPd2 q) V₂ hV₂ _
  have hS1_P3 : ∀ q, (S₁.meas₃ q).toMeasurement.IsProjective :=
    fun q => isProjective_povmExtendIsometry (hPd3 q) V₃ hV₃ _
  have hwin_lift : ∀ {R : Type} [Fintype R]
      (G : ThreePlayerGame R EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer),
      1 - 4 * ε ≤ G.winProb Sd → 1 - C₁ * Real.sqrt ε ≤ G.winProb S₁ := by
    intro R _ G hG
    have hext : G.winProb S_ext = G.winProb Sd :=
      winProb_extendIsometry G Sd V₁ V₂ V₃ hV₁ hV₂ hV₃ _ _ _
    have hdiff := G.abs_winProb_sub_le_two_mul_norm_sub S₁ S_ext rfl rfl rfl
    have hle := (abs_sub_le_iff.mp hdiff).2
    have hε_le := le_sqrt_of_le_one hε0 hε1
    dsimp only [C₁]
    linarith [hext, hst_close]
  have hS1_b := hwin_lift game3EMB_b hPb
  have hS1_c := hwin_lift game3EMB_c hPc
  have hS1_d := hwin_lift game3EMB_d hPd
  -- Observable approximations on S₁.state for A and B
  have hlift_op2 : ∀ {O : Matrix (ιA × PABAnswer) (ιA × PABAnswer) ℂ}
      {O_ext T : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ},
      IsBinaryObs O → IsBinaryObs O_ext → IsBinaryObs T →
      O_ext * V₂ = V₂ * O → IsOpIsometric3₂ S_a.state (C₀ * Real.sqrt (4 * ε)) O T V₂ →
      ‖(WithLp.toLp 2 (tripleOp2 (O_ext - T) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
    intro O O_ext T hO hOe hT hinter hiso
    have h1 := norm_tripleOp2_sub_of_isOpIsometric Sd.norm_state hV₁ hV₂ hV₃ hO hOe hT hinter hiso
    have hsplit : (WithLp.toLp 2 (tripleOp2 (O_ext - T) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp2 (O_ext - T) *ᵥ S_ext.state.ofLp) +
        WithLp.toLp 2 ((tripleOp2 O_ext - tripleOp2 T) *ᵥ (S₁.state - S_ext.state).ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, tripleOp2_sub,
        mulVec_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have h2 : ‖(WithLp.toLp 2 ((tripleOp2 O_ext - tripleOp2 T) *ᵥ (S₁.state - S_ext.state).ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 2 * (2 * C₀ * Real.sqrt ε) := by
      have hbin1 : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
          O_ext) := (isBinaryObs_one.kronecker hOe).kronecker isBinaryObs_one
      have hbin2 : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
          T) := (isBinaryObs_one.kronecker hT).kronecker isBinaryObs_one
      exact (norm_bin_sub_mulVec_le hbin1 hbin2 (S₁.state - S_ext.state)).trans
        (by linarith [hst_close])
    have hsq1 :
        Real.sqrt (2 * (C₀ * Real.sqrt (4 * ε))) = Real.sqrt (4 * C₀) * ε ^ (1 / 4 : ℝ) := by
      rw [hsqrt4, show 2 * (C₀ * (2 * Real.sqrt ε)) = (4 * C₀) * Real.sqrt ε by ring,
        Real.sqrt_mul (by positivity), sqrt_sqrt_eq_rpow_quarter hε0]
    have hq := sqrt_le_rpow_quarter hε0 hε1
    calc _ ≤ ‖(WithLp.toLp 2 (tripleOp2 (O_ext - T) *ᵥ S_ext.state.ofLp) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 ((tripleOp2 O_ext - tripleOp2 T) *ᵥ (S₁.state - S_ext.state).ofLp) :
            EuclideanSpace ℂ _)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (4 * C₀) * ε ^ (1 / 4 : ℝ) + 4 * C₀ * Real.sqrt ε := by
          rw [hsq1] at h1; linarith
      _ ≤ (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
          have : 4 * C₀ * Real.sqrt ε ≤ 4 * C₀ * ε ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          linarith
  have hlift_op3 : ∀ {O : Matrix (ιB × PABAnswer) (ιB × PABAnswer) ℂ}
      {O_ext T : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ},
      IsBinaryObs O → IsBinaryObs O_ext → IsBinaryObs T →
      O_ext * V₃ = V₃ * O → IsOpIsometric3₃ S_a.state (C₀ * Real.sqrt (4 * ε)) O T V₃ →
      ‖(WithLp.toLp 2 (tripleOp3 (O_ext - T) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
    intro O O_ext T hO hOe hT hinter hiso
    have h1 := norm_tripleOp3_sub_of_isOpIsometric Sd.norm_state hV₁ hV₂ hV₃ hO hOe hT hinter hiso
    have hsplit : (WithLp.toLp 2 (tripleOp3 (O_ext - T) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp3 (O_ext - T) *ᵥ S_ext.state.ofLp) +
        WithLp.toLp 2 ((tripleOp3 O_ext - tripleOp3 T) *ᵥ (S₁.state - S_ext.state).ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, tripleOp3_sub,
        mulVec_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have h2 : ‖(WithLp.toLp 2 ((tripleOp3 O_ext - tripleOp3 T) *ᵥ (S₁.state - S_ext.state).ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 2 * (2 * C₀ * Real.sqrt ε) := by
      have hbin1 : IsBinaryObs (tripleOp3 (ι₁ := (Bool × Bool) × J₁) (ι₂ := (Bool × Bool) × J₂)
          O_ext) := (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hOe
      have hbin2 : IsBinaryObs (tripleOp3 (ι₁ := (Bool × Bool) × J₁) (ι₂ := (Bool × Bool) × J₂)
          T) := (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hT
      exact (norm_bin_sub_mulVec_le hbin1 hbin2 (S₁.state - S_ext.state)).trans
        (by linarith [hst_close])
    have hsq1 :
        Real.sqrt (2 * (C₀ * Real.sqrt (4 * ε))) = Real.sqrt (4 * C₀) * ε ^ (1 / 4 : ℝ) := by
      rw [hsqrt4, show 2 * (C₀ * (2 * Real.sqrt ε)) = (4 * C₀) * Real.sqrt ε by ring,
        Real.sqrt_mul (by positivity), sqrt_sqrt_eq_rpow_quarter hε0]
    have hq := sqrt_le_rpow_quarter hε0 hε1
    calc _ ≤ ‖(WithLp.toLp 2 (tripleOp3 (O_ext - T) *ᵥ S_ext.state.ofLp) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 ((tripleOp3 O_ext - tripleOp3 T) *ᵥ (S₁.state - S_ext.state).ofLp) :
            EuclideanSpace ℂ _)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (4 * C₀) * ε ^ (1 / 4 : ℝ) + 4 * C₀ * Real.sqrt ε := by
          rw [hsq1] at h1; linarith
      _ ≤ (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
          have : 4 * C₀ * Real.sqrt ε ≤ 4 * C₀ * ε ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          linarith
  have hη_le : (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) ≤ Cη * ε ^ (1 / 4 : ℝ) := by
    have hq : 0 ≤ ε ^ (1 / 4 : ℝ) := Real.rpow_nonneg hε0 _
    dsimp only [Cη]; nlinarith
  have hZA₂_base := hlift_op2 (isBinaryObs_msObs _ (hSa_P2 .r2) .r2 0)
    (isBinaryObs_msObs _ (hS1_P2 (false, .r2)) .r2 0)
    ((isBinaryObs_one.kronecker isBinaryObs_sigmaZ).kronecker isBinaryObs_one)
    (msObs_povmExtendIsometry_mul _ V₂ hV₂ _ .r2 0) hA_r2_0
  have hZA₁_base := hlift_op2 (isBinaryObs_msObs _ (hSa_P2 .r2) .r2 1)
    (isBinaryObs_msObs _ (hS1_P2 (false, .r2)) .r2 1)
    ((isBinaryObs_sigmaZ.kronecker isBinaryObs_one).kronecker isBinaryObs_one)
    (msObs_povmExtendIsometry_mul _ V₂ hV₂ _ .r2 1) hA_r2_1
  have hXA₁_base := hlift_op2 (isBinaryObs_msObs _ (hSa_P2 .r1) .r1 0)
    (isBinaryObs_msObs _ (hS1_P2 (false, .r1)) .r1 0)
    ((isBinaryObs_sigmaX.kronecker isBinaryObs_one).kronecker isBinaryObs_one)
    (msObs_povmExtendIsometry_mul _ V₂ hV₂ _ .r1 0) hA_r1_0
  have hXB₁_base := hlift_op3 (isBinaryObs_msObs _ (hSa_P3 .r1) .r1 0)
    (isBinaryObs_msObs _ (hS1_P3 (false, .r1)) .r1 0)
    ((isBinaryObs_sigmaX.kronecker isBinaryObs_one).kronecker isBinaryObs_one)
    (msObs_povmExtendIsometry_mul _ V₃ hV₃ _ .r1 0) hB_r1_0
  -- Relate .c1 observables on A and B to .r1/.r2 via pauliTest_stab_err on S_a
  have hSa_c1_diff2 : ∀ (q₁ q₃ : MSQuestion) (s₁ s₃ : Option (Fin 3))
      (k_c1 k_r : Fin 3) (q_r : MSQuestion),
      twoGHZStabSign (msGroupPauli q₁ s₁) (msGroupPauli .c1 (some k_c1)) (msGroupPauli q₃ s₃) =
        some false →
      twoGHZStabSign (msGroupPauli q₁ s₁) (msGroupPauli q_r (some k_r)) (msGroupPauli q₃ s₃) =
        some false →
      ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1 -
          msObs (S₁.meas₂ (false, q_r)) q_r k_r) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        (120 + 4 * C₀) * Real.sqrt ε := by
    intro q₁ q₃ s₁ s₃ k_c1 k_r q_r hst1 hst2
    have he1 := pauliTest_stab_err S_a hSa_P1 hSa_P2 hSa_P3 hSa_win q₁ .c1 q₃ s₁ (some k_c1) s₃
      false hst1
    have he2 := pauliTest_stab_err S_a hSa_P1 hSa_P2 hSa_P3 hSa_win q₁ q_r q₃ s₁ (some k_r) s₃
      false hst2
    simp only [AlgState.norm_vector, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
      Complex.ofReal_one, one_smul, hsqrt4] at he1 he2
    have hP_bin : IsBinaryObs (tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁)
        (1 : Matrix (ιA × PABAnswer) (ιA × PABAnswer) ℂ) (msGroupObs (S_a.meas₃ q₃) q₃ s₃)) :=
      ((isBinaryObs_msGroupObs _ (hSa_P1 q₁) q₁ s₁).kronecker isBinaryObs_one).kronecker
        (isBinaryObs_msGroupObs _ (hSa_P3 q₃) q₃ s₃)
    have hdiff_Sa : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S_a.meas₂ .c1) .c1 k_c1 -
        msObs (S_a.meas₂ q_r) q_r k_r) *ᵥ Sd.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        120 * Real.sqrt ε := by
      have hvec : (WithLp.toLp 2 (tripleOp2 (msObs (S_a.meas₂ .c1) .c1 k_c1 -
            msObs (S_a.meas₂ q_r) q_r k_r) *ᵥ Sd.state.ofLp) : EuclideanSpace ℂ _) =
          WithLp.toLp 2 (tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) 1
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) *ᵥ
            ((tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) (msObs (S_a.meas₂ .c1) .c1 k_c1)
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) - 1) *ᵥ Sd.state.ofLp)) -
          WithLp.toLp 2 (tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) 1
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) *ᵥ
            ((tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) (msObs (S_a.meas₂ q_r) q_r k_r)
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) - 1) *ᵥ Sd.state.ofLp)) := by
        ext p
        simp only [WithLp.ofLp_sub, Pi.sub_apply]
        rw [tripleOp2_sub, mulVec_mulVec, mulVec_mulVec]
        simp only [Matrix.mul_sub, Matrix.mul_one, tripleOp2_eq_tripleKron,
          tripleKron_mul_tripleKron, (isBinaryObs_msGroupObs _ (hSa_P1 q₁) q₁ s₁).2,
          (isBinaryObs_msGroupObs _ (hSa_P3 q₃) q₃ s₃).2, Matrix.one_mul, sub_mulVec, Pi.sub_apply]
        ring
      rw [hvec]
      calc _ ≤ ‖(WithLp.toLp 2 (tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) 1
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) *ᵥ
            ((tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) (msObs (S_a.meas₂ .c1) .c1 k_c1)
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) - 1) *ᵥ Sd.state.ofLp)) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 (tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) 1
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) *ᵥ
            ((tripleKron (msGroupObs (S_a.meas₁ q₁) q₁ s₁) (msObs (S_a.meas₂ q_r) q_r k_r)
              (msGroupObs (S_a.meas₃ q₃) q₃ s₃) - 1) *ᵥ Sd.state.ofLp)) : EuclideanSpace ℂ _)‖ :=
            norm_sub_le _ _
        _ ≤ 30 * (2 * Real.sqrt ε) + 30 * (2 * Real.sqrt ε) := by
            rw [norm_bin_mulVec_eq hP_bin, norm_bin_mulVec_eq hP_bin]
            exact add_le_add he1 he2
        _ = 120 * Real.sqrt ε := by ring
    have hext_eq : (WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1 -
          msObs (S₁.meas₂ (false, q_r)) q_r k_r) *ᵥ S_ext.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ
          (tripleOp2 (msObs (S_a.meas₂ .c1) .c1 k_c1 -
            msObs (S_a.meas₂ q_r) q_r k_r) *ᵥ Sd.state.ofLp)) := by
      ext p
      dsimp only [S_ext, S₁, S_a]
      rw [tripleOp2_eq_tripleKron, tripleOp2_eq_tripleKron, mulVec_mulVec, mulVec_mulVec,
        tripleKron_mul_tripleKron, tripleKron_mul_tripleKron, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub,
        msObs_povmExtendIsometry_mul, msObs_povmExtendIsometry_mul]
    have hsplit : (WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1 -
          msObs (S₁.meas₂ (false, q_r)) q_r k_r) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1 -
          msObs (S₁.meas₂ (false, q_r)) q_r k_r) *ᵥ S_ext.state.ofLp) +
        WithLp.toLp 2 ((tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1) -
          tripleOp2 (msObs (S₁.meas₂ (false, q_r)) q_r k_r)) *ᵥ (S₁.state - S_ext.state).ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, tripleOp2_sub,
        mulVec_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have hnorm_ext : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1 -
        msObs (S₁.meas₂ (false, q_r)) q_r k_r) *ᵥ S_ext.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        120 * Real.sqrt ε := by
      rw [hext_eq]
      dsimp only [tripleKron]
      rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hV₁.kronecker hV₂).kronecker hV₃)]
      exact hdiff_Sa
    have hnorm_st : ‖(WithLp.toLp 2 ((tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1) -
        tripleOp2 (msObs (S₁.meas₂ (false, q_r)) q_r k_r)) *ᵥ (S₁.state - S_ext.state).ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 4 * C₀ * Real.sqrt ε := by
      have hbin1 : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
          (msObs (S₁.meas₂ (false, .c1)) .c1 k_c1)) :=
        (isBinaryObs_one.kronecker (isBinaryObs_msObs _ (hS1_P2 _) .c1 k_c1)).kronecker
          isBinaryObs_one
      have hbin2 : IsBinaryObs (tripleOp2 (ι₁ := (Bool × Bool) × J₁) (ι₃ := (Bool × Bool) × J₃)
          (msObs (S₁.meas₂ (false, q_r)) q_r k_r)) :=
        (isBinaryObs_one.kronecker (isBinaryObs_msObs _ (hS1_P2 _) q_r k_r)).kronecker
          isBinaryObs_one
      exact (norm_bin_sub_mulVec_le hbin1 hbin2 (S₁.state - S_ext.state)).trans
        (by linarith [hst_close])
    exact (norm_add_le _ _).trans (by linarith)
  have hSa_c1_diff3 : ‖(WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
        msObs (S₁.meas₃ (false, .r1)) .r1 0) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      (120 + 4 * C₀) * Real.sqrt ε := by
    have he1 := pauliTest_stab_err S_a hSa_P1 hSa_P2 hSa_P3 hSa_win .r1 .r1 .c1 (some 0) (some 0)
      (some 0) false (by decide)
    have he2 := pauliTest_stab_err S_a hSa_P1 hSa_P2 hSa_P3 hSa_win .r1 .r1 .r1 (some 0) (some 0)
      (some 0) false (by decide)
    simp only [AlgState.norm_vector, msGroupObs_some, signVal, Bool.false_eq_true, ite_false,
      Complex.ofReal_one, one_smul, hsqrt4] at he1 he2
    have hP_bin : IsBinaryObs (tripleKron (msObs (S_a.meas₁ .r1) .r1 0)
        (msObs (S_a.meas₂ .r1) .r1 0) (1 : Matrix (ιB × PABAnswer) (ιB × PABAnswer) ℂ)) :=
      ((isBinaryObs_msObs _ (hSa_P1 .r1) .r1 0).kronecker
        (isBinaryObs_msObs _ (hSa_P2 .r1) .r1 0)).kronecker isBinaryObs_one
    have hdiff_Sa : ‖(WithLp.toLp 2 (tripleOp3 (msObs (S_a.meas₃ .c1) .c1 0 -
        msObs (S_a.meas₃ .r1) .r1 0) *ᵥ Sd.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        120 * Real.sqrt ε := by
      have hvec : (WithLp.toLp 2 (tripleOp3 (msObs (S_a.meas₃ .c1) .c1 0 -
            msObs (S_a.meas₃ .r1) .r1 0) *ᵥ Sd.state.ofLp) : EuclideanSpace ℂ _) =
          WithLp.toLp 2 (tripleKron (msObs (S_a.meas₁ .r1) .r1 0) (msObs (S_a.meas₂ .r1) .r1 0) 1 *ᵥ
            ((tripleKron (msObs (S_a.meas₁ .r1) .r1 0) (msObs (S_a.meas₂ .r1) .r1 0)
              (msObs (S_a.meas₃ .c1) .c1 0) - 1) *ᵥ Sd.state.ofLp)) -
          WithLp.toLp 2 (tripleKron (msObs (S_a.meas₁ .r1) .r1 0) (msObs (S_a.meas₂ .r1) .r1 0) 1 *ᵥ
            ((tripleKron (msObs (S_a.meas₁ .r1) .r1 0) (msObs (S_a.meas₂ .r1) .r1 0)
              (msObs (S_a.meas₃ .r1) .r1 0) - 1) *ᵥ Sd.state.ofLp)) := by
        ext p
        simp only [WithLp.ofLp_sub, Pi.sub_apply]
        rw [tripleOp3_sub, mulVec_mulVec, mulVec_mulVec]
        simp only [Matrix.mul_sub, Matrix.mul_one, tripleOp3_eq_tripleKron,
          tripleKron_mul_tripleKron, (isBinaryObs_msObs _ (hSa_P1 .r1) .r1 0).2,
          (isBinaryObs_msObs _ (hSa_P2 .r1) .r1 0).2, Matrix.one_mul, sub_mulVec, Pi.sub_apply]
        ring
      rw [hvec]
      calc _ ≤ ‖(WithLp.toLp 2 (tripleKron (msObs (S_a.meas₁ .r1) .r1 0)
              (msObs (S_a.meas₂ .r1) .r1 0) 1 *ᵥ
            ((tripleKron (msObs (S_a.meas₁ .r1) .r1 0) (msObs (S_a.meas₂ .r1) .r1 0)
              (msObs (S_a.meas₃ .c1) .c1 0) - 1) *ᵥ Sd.state.ofLp)) : EuclideanSpace ℂ _)‖ +
          ‖(WithLp.toLp 2 (tripleKron (msObs (S_a.meas₁ .r1) .r1 0)
              (msObs (S_a.meas₂ .r1) .r1 0) 1 *ᵥ
            ((tripleKron (msObs (S_a.meas₁ .r1) .r1 0) (msObs (S_a.meas₂ .r1) .r1 0)
              (msObs (S_a.meas₃ .r1) .r1 0) - 1) *ᵥ Sd.state.ofLp)) : EuclideanSpace ℂ _)‖ :=
            norm_sub_le _ _
        _ ≤ 30 * (2 * Real.sqrt ε) + 30 * (2 * Real.sqrt ε) := by
            rw [norm_bin_mulVec_eq hP_bin, norm_bin_mulVec_eq hP_bin]
            exact add_le_add he1 he2
        _ = 120 * Real.sqrt ε := by ring
    have hext_eq : (WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
          msObs (S₁.meas₃ (false, .r1)) .r1 0) *ᵥ S_ext.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleKron V₁ V₂ V₃ *ᵥ
          (tripleOp3 (msObs (S_a.meas₃ .c1) .c1 0 -
            msObs (S_a.meas₃ .r1) .r1 0) *ᵥ Sd.state.ofLp)) := by
      ext p
      dsimp only [S_ext, S₁, S_a]
      rw [tripleOp3_eq_tripleKron, tripleOp3_eq_tripleKron, mulVec_mulVec, mulVec_mulVec,
        tripleKron_mul_tripleKron, tripleKron_mul_tripleKron, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub,
        msObs_povmExtendIsometry_mul, msObs_povmExtendIsometry_mul]
    have hsplit : (WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
          msObs (S₁.meas₃ (false, .r1)) .r1 0) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
          msObs (S₁.meas₃ (false, .r1)) .r1 0) *ᵥ S_ext.state.ofLp) +
        WithLp.toLp 2 ((tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0) -
          tripleOp3 (msObs (S₁.meas₃ (false, .r1)) .r1 0)) *ᵥ (S₁.state - S_ext.state).ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub, tripleOp3_sub,
        mulVec_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have hnorm_ext : ‖(WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
        msObs (S₁.meas₃ (false, .r1)) .r1 0) *ᵥ S_ext.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        120 * Real.sqrt ε := by
      rw [hext_eq]
      dsimp only [tripleKron]
      rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hV₁.kronecker hV₂).kronecker hV₃)]
      exact hdiff_Sa
    have hnorm_st : ‖(WithLp.toLp 2 ((tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0) -
        tripleOp3 (msObs (S₁.meas₃ (false, .r1)) .r1 0)) *ᵥ (S₁.state - S_ext.state).ofLp) :
        EuclideanSpace ℂ _)‖ ≤ 4 * C₀ * Real.sqrt ε := by
      have hbin1 : IsBinaryObs (tripleOp3 (ι₁ := (Bool × Bool) × J₁) (ι₂ := (Bool × Bool) × J₂)
          (msObs (S₁.meas₃ (false, .c1)) .c1 0)) :=
        (isBinaryObs_one.kronecker isBinaryObs_one).kronecker (isBinaryObs_msObs _ (hS1_P3 _) .c1 0)
      have hbin2 : IsBinaryObs (tripleOp3 (ι₁ := (Bool × Bool) × J₁) (ι₂ := (Bool × Bool) × J₂)
          (msObs (S₁.meas₃ (false, .r1)) .r1 0)) :=
        (isBinaryObs_one.kronecker isBinaryObs_one).kronecker (isBinaryObs_msObs _ (hS1_P3 _) .r1 0)
      exact (norm_bin_sub_mulVec_le hbin1 hbin2 (S₁.state - S_ext.state)).trans
        (by linarith [hst_close])
    exact (norm_add_le _ _).trans (by linarith)
  have hZAc_raw := hSa_c1_diff2 .r2 .r2 (some 0) none 1 0 .r2 (by decide) (by decide)
  have hXAc_raw := hSa_c1_diff2 .r1 .r1 (some 0) (some 0) 0 0 .r1 (by decide) (by decide)
  have hq_ge : Real.sqrt ε ≤ ε ^ (1 / 4 : ℝ) := sqrt_le_rpow_quarter hε0 hε1
  have hZA₂ : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 0 -
      (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Cη * ε ^ (1 / 4 : ℝ) := by
    simpa only [pauliIZ_eq_kronecker] using hZA₂_base.trans hη_le
  have hZA₁ : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 1 -
      (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Cη * ε ^ (1 / 4 : ℝ) := by
    simpa only [pauliZI_eq_kronecker] using hZA₁_base.trans hη_le
  have hZAc : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 1 -
      (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Cη * ε ^ (1 / 4 : ℝ) := by
    have hsplit : (WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 1 -
          (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 1 -
          msObs (S₁.meas₂ (false, .r2)) .r2 0) *ᵥ S₁.state.ofLp) +
        WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 0 -
          (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, tripleOp2_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have h1 : (120 + 4 * C₀) * Real.sqrt ε ≤ (120 + 4 * C₀) * ε ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hq_ge (by positivity)
    have h2 : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r2)) .r2 0 -
        (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
      simpa only [pauliIZ_eq_kronecker] using hZA₂_base
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (120 + 4 * C₀) * ε ^ (1 / 4 : ℝ) + (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
          linarith [hZAc_raw]
      _ = Cη * ε ^ (1 / 4 : ℝ) := by dsimp only [Cη]; ring
  have hXAc : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 0 -
      (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Cη * ε ^ (1 / 4 : ℝ) := by
    have hsplit : (WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 0 -
          (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .c1)) .c1 0 -
          msObs (S₁.meas₂ (false, .r1)) .r1 0) *ᵥ S₁.state.ofLp) +
        WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r1)) .r1 0 -
          (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, tripleOp2_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have h1 : (120 + 4 * C₀) * Real.sqrt ε ≤ (120 + 4 * C₀) * ε ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hq_ge (by positivity)
    have h2 : ‖(WithLp.toLp 2 (tripleOp2 (msObs (S₁.meas₂ (false, .r1)) .r1 0 -
        (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
      simpa only [pauliXI_eq_kronecker] using hXA₁_base
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (120 + 4 * C₀) * ε ^ (1 / 4 : ℝ) + (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
          linarith [hXAc_raw]
      _ = Cη * ε ^ (1 / 4 : ℝ) := by dsimp only [Cη]; ring
  have hXBc : ‖(WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
      (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
      Cη * ε ^ (1 / 4 : ℝ) := by
    have hsplit : (WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
          (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _) =
        WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .c1)) .c1 0 -
          msObs (S₁.meas₃ (false, .r1)) .r1 0) *ᵥ S₁.state.ofLp) +
        WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .r1)) .r1 0 -
          (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) *ᵥ S₁.state.ofLp) := by
      ext p
      simp only [WithLp.ofLp_add, Pi.add_apply, tripleOp3_sub, sub_mulVec, Pi.sub_apply]
      ring
    rw [hsplit]
    have h1 : (120 + 4 * C₀) * Real.sqrt ε ≤ (120 + 4 * C₀) * ε ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hq_ge (by positivity)
    have h2 : ‖(WithLp.toLp 2 (tripleOp3 (msObs (S₁.meas₃ (false, .r1)) .r1 0 -
        (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) *ᵥ S₁.state.ofLp) : EuclideanSpace ℂ _)‖ ≤
        (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
      simpa only [pauliXI_eq_kronecker] using hXB₁_base
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ (120 + 4 * C₀) * ε ^ (1 / 4 : ℝ) + (Real.sqrt (4 * C₀) + 4 * C₀) * ε ^ (1 / 4 : ℝ) := by
          linarith [hSa_c1_diff3]
      _ = Cη * ε ^ (1 / 4 : ℝ) := by dsimp only [Cη]; ring
  have hε₁_nonneg : 0 ≤ C₁ * Real.sqrt ε := by positivity
  have hη_nonneg : 0 ≤ Cη * ε ^ (1 / 4 : ℝ) := mul_nonneg hCη_pos.le (Real.rpow_nonneg hε0 _)
  have hb_bound : ∀ w : MSQuestion,
      ‖(WithLp.toLp 2 (tripleOp1 (pvBitUProj0 (S₁.meas₁ (true, w))) *ᵥ S₁.state.ofLp) :
        EuclideanSpace ℂ _) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • idealPostState ψ'‖ ≤
        C₂ * ε ^ (1 / 4 : ℝ) := fun w => by
    have h := part_b_proj_bounds S₁ rfl hS1_P1 hS1_P2 hS1_P3 hε₁_nonneg hη_nonneg hS1_b
      hZA₂ hZA₁ hZAc hXAc hXBc w
    have hsq : Real.sqrt (48 * (C₁ * Real.sqrt ε)) = Real.sqrt (48 * C₁) * ε ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), sqrt_sqrt_eq_rpow_quarter hε0]
    rw [hsq] at h
    exact h.trans_eq (by dsimp only [C₂]; ring)
  have hc_bound :
      ‖(WithLp.toLp 2 (tripleOp1 (msObs (pvMarginalPOVM (S₁.meas₁ (true, .r2))) .r2 1 -
          (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))) *ᵥ (idealPostState ψ').ofLp) :
        EuclideanSpace ℂ _)‖ ≤ C₃ * ε ^ (1 / 4 : ℝ) := by
    have h := part_c_z1_bound S₁ rfl hS1_P1 hS1_P2 hS1_c hZA₂ (hb_bound .r2)
    have hsq : Real.sqrt (4 * (C₁ * Real.sqrt ε)) = Real.sqrt (4 * C₁) * ε ^ (1 / 4 : ℝ) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), sqrt_sqrt_eq_rpow_quarter hε0]
    rw [hsq] at h
    exact h.trans_eq (by dsimp only [C₃]; ring)
  exact ⟨J₁, J₂, J₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ψ', S₁, hψ', rfl, hS1_P1, hS1_P2, hS1_P3, hrankB, hrankA, hS1_d, hb_bound,
    hc_bound⟩


/-! ### Headline soundness theorem (`lem:soundness`), no-perfect-strategy, and `thm:main` -/

/-- Lemma 8 (`lem:soundness`): there exist positive constants `c, c_exp, c_pref, ε₀` (achieved with
`c = 1/4`) such that for every `ε > 0` and every finite-dimensional quantum strategy winning
`game3EMB` with probability at least `1 - ε`, both `P_A` and `P_B` require local dimension at least
`c_pref * 2^(c_exp * ε^(-c))` (and at least `2^(c_exp * ε^(-c))` whenever `ε ≤ ε₀`), establishing
the `2^{Ω(ε^{-c})}` lower bound for both `P_A` and `P_B`. -/
theorem lem_soundness :
    ∃ (c c_exp c_pref ε₀ : ℝ), 0 < c ∧ 0 < c_exp ∧ 0 < c_pref ∧ 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε →
      ∀ {ιV ιA ιB : Type} [Fintype ιV] [DecidableEq ιV] [Fintype ιA] [DecidableEq ιA]
        [Fintype ιB] [DecidableEq ιB]
        (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
          ιV ιA ιB),
        1 - ε ≤ game3EMB.winProb S →
        (c_pref * (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιA : ℝ) ∧
         c_pref * (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιB : ℝ)) ∧
        (ε ≤ ε₀ →
          (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιA : ℝ) ∧
          (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιB : ℝ)) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, habc⟩ := soundness_parts_abc
  let C_emb : ℝ := 2100 * Real.sqrt (4 * C₁ + 4 * C₂ ^ 2) + 4 * C₃
  have hC_emb_pos : 0 < C_emb := by positivity
  let c : ℝ := 1 / 4
  let c_exp : ℝ := 1 / (8 * C_emb)
  let ε₀ : ℝ := min 1 ((1 / (48 * C_emb)) ^ (4 : ℕ))
  have hc_pos : 0 < c := by norm_num [c]
  have hcexp_pos : 0 < c_exp := by positivity
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  let c_pref : ℝ := ((2 : ℝ) ^ (c_exp * ε₀ ^ (-c)))⁻¹
  have hcpref_pos : 0 < c_pref := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hcpref_le1 : c_pref ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    have hexp_nonneg : 0 ≤ c_exp * ε₀ ^ (-c) :=
      mul_nonneg hcexp_pos.le (Real.rpow_nonneg hε₀_pos.le _)
    exact Real.one_le_rpow (by norm_num) hexp_nonneg
  refine ⟨c, c_exp, c_pref, ε₀, hc_pos, hcexp_pos, hcpref_pos, hε₀_pos, ?_⟩
  intro ε hε ιV ιA ιB _ _ _ _ _ _ S hwin
  have hcardA_pos : (1 : ℝ) ≤ (Fintype.card ιA : ℝ) := by
    have hne : Nonempty ιA := by
      by_contra h
      have : IsEmpty ιA := not_nonempty_iff.mp h
      have h0 : ‖S.state‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
      linarith [S.norm_state]
    exact_mod_cast Fintype.card_pos (α := ιA)
  have hcardB_pos : (1 : ℝ) ≤ (Fintype.card ιB : ℝ) := by
    have hne : Nonempty ιB := by
      by_contra h
      have : IsEmpty ιB := not_nonempty_iff.mp h
      have h0 : ‖S.state‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
      linarith [S.norm_state]
    exact_mod_cast Fintype.card_pos (α := ιB)
  have hsmall : ε ≤ ε₀ →
      (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιA : ℝ) ∧
      (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιB : ℝ) := by
    intro hle
    have hε1 : ε ≤ 1 := hle.trans hε₀_le1
    obtain ⟨J₁, J₂, J₃, _, _, _, _, _, _, ψ', S₁, hψ', _, hP1, hP2, hP3, hrankB, hrankA, hS1_d,
      hb, hc⟩ := habc hε.le hε1 S hwin
    let X₁V := msObs (pvMarginalPOVM (S₁.meas₁ (true, .r1))) .r1 0
    let X₁A := msObs (S₁.meas₂ (true, .r1)) .r1 0
    let X₁B := msObs (S₁.meas₃ (true, .r1)) .r1 0
    obtain ⟨hX₁V, hX₁A, hX₁B, hclose⟩ :=
      soundness_part_d_embezzle hψ' S₁ hP1 hP2 hP3 hC₁ hC₂ hε.le hS1_d hb hc
    let δ : ℝ := C_emb * ε ^ (1 / 4 : ℝ)
    have hδ0 : 0 < δ := mul_pos hC_emb_pos (Real.rpow_pos_of_pos hε _)
    have hδ_le48 : δ ≤ 1 / 48 := by
      have hε_pow : ε ≤ (1 / (48 * C_emb)) ^ (4 : ℕ) := hle.trans (min_le_right _ _)
      have hq : ε ^ (1 / 4 : ℝ) ≤ ((1 / (48 * C_emb)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hε.le hε_pow (by norm_num)
      have hsimp : ((1 / (48 * C_emb)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1 / (48 * C_emb) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hsimp] at hq
      have := mul_le_mul_of_nonneg_left hq hC_emb_pos.le
      calc δ = C_emb * ε ^ (1 / 4 : ℝ) := rfl
        _ ≤ C_emb * (1 / (48 * C_emb)) := this
        _ = 1 / 48 := by field_simp [hC_emb_pos.ne']
    have hδ1 : δ < 1 / (2 * Real.exp 1) := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2e : 0 < 2 * Real.exp 1 := by positivity
      calc δ ≤ 1 / 48 := hδ_le48
        _ < 1 / (2 * Real.exp 1) := by
          rw [one_div_lt_one_div (by norm_num) h2e]; linarith
    have hstep_exp : (2 : ℝ) ^ (c_exp * ε ^ (-c)) * 64 ≤ (2 : ℝ) ^ (1 / (4 * δ)) := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
      rw [h64, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hinv : ε ^ (-c) = (ε ^ (1 / 4 : ℝ))⁻¹ := by
        dsimp only [c]; rw [Real.rpow_neg hε.le]
      have hce : c_exp * ε ^ (-c) = 1 / (8 * δ) := by
        rw [hinv]; dsimp only [c_exp, δ]; field_simp [hC_emb_pos.ne',
          (Real.rpow_pos_of_pos hε (1 / 4 : ℝ)).ne']
      rw [hce]
      have h12 : (12 : ℝ) ≤ 1 / (4 * δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hhalf : 1 / (8 * δ) = (1 / (4 * δ)) / 2 := by field_simp; ring
      linarith
    have hB_raw : (2 : ℝ) ^ (1 / (4 * δ)) ≤ (64 * Fintype.card ιB : ℝ) :=
      dim_lower_bound_of_embezzle hψ' hX₁V hX₁A hX₁B hδ0 hδ1 hclose hrankB
    have hA_raw : (2 : ℝ) ^ (1 / (4 * δ)) ≤ (64 * Fintype.card ιA : ℝ) := by
      have hclose_sw : ‖(WithLp.toLp 2 (tripleKron X₁V X₁B X₁A *ᵥ
            (embBranch0 (swap23Vec ψ')).ofLp) : EuclideanSpace ℂ _) -
          embBranch1 (swap23Vec ψ')‖ ≤ δ := by
        rw [swap23_embezzle_norm]; exact hclose
      exact dim_lower_bound_of_embezzle (norm_swap23Vec ψ' ▸ hψ') hX₁V hX₁B hX₁A hδ0 hδ1
        hclose_sw hrankA
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, hsmall⟩
  by_cases hle : ε ≤ ε₀
  · obtain ⟨hA, hB⟩ := hsmall hle
    have hpos2 : 0 ≤ (2 : ℝ) ^ (c_exp * ε ^ (-c)) := Real.rpow_nonneg (by norm_num) _
    exact ⟨(mul_le_of_le_one_left hpos2 hcpref_le1).trans hA,
      (mul_le_of_le_one_left hpos2 hcpref_le1).trans hB⟩
  · push Not at hle
    have hexp : c_exp * ε ^ (-c) ≤ c_exp * ε₀ ^ (-c) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε₀_pos hle.le (by linarith)) hcexp_pos.le
    have h2 : (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (2 : ℝ) ^ (c_exp * ε₀ ^ (-c)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h1 : c_pref * (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ 1 := by
      calc c_pref * (2 : ℝ) ^ (c_exp * ε ^ (-c))
          ≤ c_pref * (2 : ℝ) ^ (c_exp * ε₀ ^ (-c)) :=
            mul_le_mul_of_nonneg_left h2 hcpref_pos.le
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
    exact ⟨h1.trans hcardA_pos, h1.trans hcardB_pos⟩

/-- Every finite-dimensional quantum strategy wins `game3EMB` with probability strictly less than
`1` (equivalently, `game3EMB` has no perfect finite-dimensional quantum strategy). -/
theorem game3EMB_winProb_lt_one {ιV ιA ιB : Type}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ιV ιA ιB) :
    game3EMB.winProb S < 1 := by
  by_contra h
  push Not at h
  obtain ⟨c, c_exp, _, ε₀, hc, hcexp, _, hε₀, hsound⟩ := lem_soundness
  let M : ℝ := (Fintype.card ιA : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let L : ℝ := max 1 (Real.logb 2 M + 1)
  have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let ε : ℝ := min ε₀ ((c_exp / L) ^ (c⁻¹))
  have hε_pos : 0 < ε := lt_min hε₀ (Real.rpow_pos_of_pos (div_pos hcexp hL_pos) _)
  have hε_le0 : ε ≤ ε₀ := min_le_left _ _
  have hwin : 1 - ε ≤ game3EMB.winProb S := by linarith
  have hbound := ((hsound ε hε_pos S hwin).2 hε_le0).1
  have hε_le_pow : ε ≤ (c_exp / L) ^ (c⁻¹) := min_le_right _ _
  have hpow_ge : L ≤ c_exp * ε ^ (-c) := by
    have h1 : ε ^ c ≤ ((c_exp / L) ^ (c⁻¹)) ^ c :=
      Real.rpow_le_rpow hε_pos.le hε_le_pow hc.le
    rw [← Real.rpow_mul (div_pos hcexp hL_pos).le, inv_mul_cancel₀ hc.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hε_pos.le]
    have hεc_pos : 0 < ε ^ c := Real.rpow_pos_of_pos hε_pos c
    rw [← div_eq_mul_inv, le_div_iff₀ hεc_pos]
    have := mul_le_mul_of_nonneg_left h1 hL_pos.le
    rwa [mul_div_cancel₀ _ hL_pos.ne'] at this
  have hgt : (Fintype.card ιA : ℝ) < (2 : ℝ) ^ (c_exp * ε ^ (-c)) := by
    calc (Fintype.card ιA : ℝ) < M := by dsimp only [M]; linarith
      _ = (2 : ℝ) ^ (Real.logb 2 M) := (Real.rpow_logb (by norm_num) (by norm_num) hM_pos).symm
      _ < (2 : ℝ) ^ L := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
            (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      _ ≤ (2 : ℝ) ^ (c_exp * ε ^ (-c)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_ge
  linarith

/-- Theorem 1 (`thm:main`): the three-player nonlocal game `game3EMB` satisfies all three
properties of Theorem 1 in Ji–Leung–Vidick (`arXiv:1802.04926`):
1. `12` questions per player, `3`-bit answers (`8` outcomes) for `P_V`, and `2`-bit answers (`4`
   outcomes) for `P_A` and `P_B`.
2. For any `ε > 0`, there exists `d ≥ 1` with `d ≤ 1 / (8 ε) + 1` (hence `d = O(ε⁻¹)`) and a
   finite-dimensional strategy with local dimensions `8`, `2^(d + 3)`, `2^(d + 3)` winning
   `game3EMB` with probability at least `1 - ε`.
3. There exist positive constants `c, c_exp, c_pref, ε₀` (proved with `c = 1/4`) such that for any
   `ε > 0`, any finite-dimensional strategy winning `game3EMB` with probability at least `1 - ε`
   requires local dimension at least `2^{Ω(ε^{-c})}` for both `P_A` and `P_B` (and no
   finite-dimensional strategy achieves winning probability `1`). -/
theorem thm_main :
    (Fintype.card EmbQuestion = 12 ∧
     Fintype.card PVAnswer = 8 ∧
     Fintype.card PABAnswer = 4) ∧
    (∀ (ε : ℝ), 0 < ε →
      ∃ (d : ℕ) (ιV ιA ιB : Type) (_ : Fintype ιV) (_ : DecidableEq ιV)
        (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB) (_ : DecidableEq ιB)
        (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
          ιV ιA ιB),
        1 ≤ d ∧ (d : ℝ) ≤ 1 / (8 * ε) + 1 ∧
        Fintype.card ιV = 8 ∧
        Fintype.card ιA = 2 ^ (d + 3) ∧
        Fintype.card ιB = 2 ^ (d + 3) ∧
        1 - ε ≤ game3EMB.winProb S) ∧
    (∃ (c c_exp c_pref ε₀ : ℝ), 0 < c ∧ 0 < c_exp ∧ 0 < c_pref ∧ 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε →
      ∀ {ιV ιA ιB : Type} [Fintype ιV] [DecidableEq ιV] [Fintype ιA] [DecidableEq ιA]
        [Fintype ιB] [DecidableEq ιB]
        (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
          ιV ιA ιB),
        1 - ε ≤ game3EMB.winProb S →
        (c_pref * (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιA : ℝ) ∧
         c_pref * (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιB : ℝ)) ∧
        (ε ≤ ε₀ →
          (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιA : ℝ) ∧
          (2 : ℝ) ^ (c_exp * ε ^ (-c)) ≤ (Fintype.card ιB : ℝ))) := by
  refine ⟨⟨card_embQuestion, card_pvAnswer, card_pabAnswer⟩, ?_, lem_soundness⟩
  intro ε hε
  let d : ℕ := max 1 (Nat.ceil (1 / (8 * ε)))
  have hd : 1 ≤ d := le_max_left _ _
  have hd_ge : 1 / (8 * ε) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / (8 * ε))))
  have hd_le : (d : ℝ) ≤ 1 / (8 * ε) + 1 := by
    by_cases h1 : 1 ≤ Nat.ceil (1 / (8 * ε))
    · have heq : d = Nat.ceil (1 / (8 * ε)) := max_eq_right h1
      rw [heq]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · push Not at h1
      have heq : d = 1 := max_eq_left (by omega)
      rw [heq, Nat.cast_one]
      have : (0 : ℝ) < 1 / (8 * ε) := by positivity
      linarith
  obtain ⟨ιV, ιA, ιB, _, _, _, _, _, _, S, hV, hA, hB, _, _, _, _, hwin⟩ := lem_completeness d hd
  refine ⟨d, ιV, ιA, ιB, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S, hd, hd_le, by norm_num at hV; exact hV, hA, hB, ?_⟩
  have h1d : 1 / (8 * (d : ℝ)) ≤ ε := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hd_ge (show (0 : ℝ) ≤ 8 * ε by positivity)
    rw [mul_one_div_cancel (by positivity)] at hmul
    linarith
  linarith

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Non-vacuity witness: for `d = 1`, `honestEmbStrategy 1` is an explicit finite-dimensional
strategy on `8 × 16 × 16` winning `game3EMB` with probability in `[7/8, 1)`. -/
private example :
    ∃ (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
        HonestRegV (HonestRegAB 1) (HonestRegAB 1)),
      (7 / 8 : ℝ) ≤ game3EMB.winProb S ∧ game3EMB.winProb S < 1 := by
  refine ⟨honestEmbStrategy 1 (by norm_num), ?_, game3EMB_winProb_lt_one _⟩
  rw [game3EMB_winProb_eq_avg, honestEmbStrategy_winProb_a (by norm_num),
    honestEmbStrategy_winProb_b (by norm_num), honestEmbStrategy_winProb_c (by norm_num)]
  have hd := honestEmbStrategy_winProb_d (d := 1) (by norm_num)
  norm_num at hd
  linarith

end Papers.arxiv_1802_04926
