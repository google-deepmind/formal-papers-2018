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

public import Papers.arxiv_1806_05165.Defs
public import Papers.arxiv_1806_05165.ChannelAndWoodbury
public import Papers.arxiv_1806_05165.ScpSubproblems
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Alternating Optimization Convergence (`Algorithm 1`) and Trajectory Initialization

Formalizes Sections V-D (`alg:ItrAlg`), V-E (Proof of Convergence), and V-F (`subsec:TrjIniti`) of
Esrafilian, Gangula, and Gesbert (`arXiv:1806.05165v1`, `TrajectoryDesign.tex`):
1. **Alternating optimization convergence (`alg:ItrAlg`, Sections V-D–V-E)**: defines one full
   iteration `IsAlg1Step` combining optimality of the scheduling LP (eq. (30)), the repaired convex
   horizontal SCP subproblem (`IsFeasibleRepairedTrjOpt`), and the repaired convex altitude SCP
   subproblem (`IsFeasibleRepairedAltOpt`); proves feasibility preservation, monotone non-decreasing
   worst-case user throughput `μ(Q^j, X^j, z^j) ≤ μ(Q^{j+1}, X^{j+1}, z^{j+1})`, uniform finite
   upper bound on `[h_min, h_max]`, sequence convergence to `⨆ j, μ(Q^j, X^j, z^j)`, and an
   intended-domain non-vacuity witness (`exists_intended_alg1_fixed_point`).
2. **Circular trajectory initialization (`subsec:TrjIniti`, Section V-F)**: weighted center of
   gravity `c_trj`, radius `r_trj = L_max / (2π)`, altitude `h_max`, loop closure
   `X_init[0] = X_init[N_c - 1]`, exact chord length `2 r_trj sin(π / (N_c - 1))`, feasibility
   criterion `N_c sin(π / (N_c - 1)) ≤ π` (which holds for `N_c = 2, 3` and fails for every
   `N_c ≥ 4`, proved in `not_circularInitTraj_isValidCommTrajectory_of_four_le`), and repaired
   scaled circular radius `((N_c - 1) / N_c) * r_trj` which is feasible for every `N_c ≥ 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real InnerProductSpace
open Filter Set Topology

/-! ### 1. Monotone Convergence of Algorithm 1 (Sections V-D–V-E, `alg:ItrAlg`) -/

/-- One full iteration `(X^j, z^j) ↦ (Q^{j+1}, X^{j+1}, z^{j+1})` of Algorithm 1 (`alg:ItrAlg`)
using optimal solutions to the scheduling LP (eq. (30)), the repaired convex horizontal SCP
subproblem (`IsFeasibleRepairedTrjOpt`), and the repaired convex altitude SCP subproblem
(`IsFeasibleRepairedAltOpt`). -/
def IsAlg1Step {K Nc : ℕ} (hK : 0 < K) (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2))
    (Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj : ℝ)
    (Qj1 : Fin K → Fin Nc → ℝ) (Xj1 : Fin Nc → EuclideanSpace ℝ (Fin 2)) (zj1 : ℝ) : Prop :=
  IsValidRelaxedSchedule Qj1 ∧
  (∀ Q : Fin K → Fin Nc → ℝ, IsValidRelaxedSchedule Q →
    minUserThroughputUp hK p c P noiseVar u Q Xj zj ≤
      minUserThroughputUp hK p c P noiseVar u Qj1 Xj zj) ∧
  (∃ (f w lUp lLo theta : Fin K → Fin Nc → ℝ) (muHp : ℝ),
    IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Qj1 Xj zj Xj1
      f w lUp lLo theta muHp ∧
    ∀ (X' : Fin Nc → EuclideanSpace ℝ (Fin 2))
      (f' w' lUp' lLo' theta' : Fin K → Fin Nc → ℝ) (muHp' : ℝ),
      IsFeasibleRepairedTrjOpt hNc p c P noiseVar hMin hMax rhoMax u Qj1 Xj zj X'
        f' w' lUp' lLo' theta' muHp' → muHp' ≤ muHp) ∧
  (∃ (m o : Fin K → Fin Nc → ℝ) (hUp hLo muAlt : ℝ),
    IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Qj1 Xj1 zj m o hUp hLo zj1 muAlt ∧
    ∀ (m' o' : Fin K → Fin Nc → ℝ) (hUp' hLo' z' muAlt' : ℝ),
      IsFeasibleRepairedAltOpt p c P noiseVar hMin hMax u Qj1 Xj1 zj m' o' hUp' hLo' z' muAlt' →
        muAlt' ≤ muAlt)

/-- Every iterate `(Q^{j+1}, X^{j+1}, z^{j+1})` produced by `IsAlg1Step` is feasible for the
relaxed communication problem `IsFeasibleRelaxedComm` (eq. (29)). -/
theorem IsAlg1Step.isFeasibleRelaxedComm {K Nc : ℕ} {hK : 0 < K} {hNc : 0 < Nc}
    {p : ChannelModelParams} {c : Fin K → LoSModelCoeffs} {P noiseVar hMin hMax rhoMax : ℝ}
    {u : Fin K → EuclideanSpace ℝ (Fin 2)}
    {Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)} {zj : ℝ}
    {Qj1 : Fin K → Fin Nc → ℝ} {Xj1 : Fin Nc → EuclideanSpace ℝ (Fin 2)} {zj1 : ℝ}
    (hStep : IsAlg1Step hK hNc p c P noiseVar hMin hMax rhoMax u Xj zj Qj1 Xj1 zj1) :
    IsFeasibleRelaxedComm hNc hMin hMax rhoMax Qj1 Xj1 zj1 := by
  rcases hStep with ⟨hQj1, _, ⟨f, w, lUp, lLo, theta, muHp, hTrjFeas, _⟩,
    ⟨m, o, hUp, hLo, muAlt, hAltFeas, _⟩⟩
  rw [isFeasibleRepairedTrjOpt_def] at hTrjFeas
  rw [isFeasibleRepairedAltOpt_def] at hAltFeas
  refine ⟨hQj1, hAltFeas.1, hAltFeas.2.1, hTrjFeas.1.2.2.1, hTrjFeas.1.2.2.2⟩

/-- **Monotone improvement of Algorithm 1 (Section V-E, repaired Steps `(a)–(f)`)**:
under `IsAlg1Step`, `μ(Q^j, X^j, z^j) ≤ μ(Q^{j+1}, X^{j+1}, z^{j+1})`. -/
theorem alg1_step_monotone {K Nc : ℕ} (hK : 0 < K) (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2))
    {Qj : Fin K → Fin Nc → ℝ} {Xj : Fin Nc → EuclideanSpace ℝ (Fin 2)} {zj : ℝ}
    {Qj1 : Fin K → Fin Nc → ℝ} {Xj1 : Fin Nc → EuclideanSpace ℝ (Fin 2)} {zj1 : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hhMin : 0 < hMin)
    (hFeasj : IsFeasibleRelaxedComm hNc hMin hMax rhoMax Qj Xj zj)
    (hRj : ∀ k n, 0 < ‖Xj n - u k‖) (hRj1 : ∀ k n, 0 < ‖Xj1 n - u k‖)
    (hDom : ∀ (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ), hMin ≤ z →
      ∀ k n, p.betaRatio <
        (z ^ 2 + horizDistSq (X n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2))
    (hStep : IsAlg1Step hK hNc p c P noiseVar hMin hMax rhoMax u Xj zj Qj1 Xj1 zj1) :
    minUserThroughputUp hK p c P noiseVar u Qj Xj zj ≤
      minUserThroughputUp hK p c P noiseVar u Qj1 Xj1 zj1 := by
  rcases hStep with ⟨hQj1, hSchedOpt, ⟨f, w, lUp, lLo, theta, muHp, hTrjFeas, hTrjOpt⟩,
    ⟨m, o, hUp, hLo, muAlt, hAltFeas, hAltOpt⟩⟩
  have hAltMin : hMin ≤ zj1 :=
    ((isFeasibleRepairedAltOpt_def p c P noiseVar hMin hMax u Qj1 Xj1 zj m o hUp hLo zj1 muAlt).mp
      hAltFeas).1
  have hzj_pos : 0 < zj := lt_of_lt_of_le hhMin hFeasj.2.1
  have hzj1_pos : 0 < zj1 := lt_of_lt_of_le hhMin hAltMin
  have hStepSched : minUserThroughputUp hK p c P noiseVar u Qj Xj zj ≤
      minUserThroughputUp hK p c P noiseVar u Qj1 Xj zj :=
    hSchedOpt Qj hFeasj.1
  have hTightTrj := repairedTrjOpt_tight_at_current hK hNc p c P noiseVar hMin hMax rhoMax u Qj1
    Xj zj hFeasj.2 hzj_pos hRj (hDom Xj zj hFeasj.2.1)
  have hStepB : minUserThroughputUp hK p c P noiseVar u Qj1 Xj zj ≤ muHp :=
    hTrjOpt Xj _ _ _ _ _ _ hTightTrj
  have hStepC : muHp ≤ minUserThroughputUp hK p c P noiseVar u Qj1 Xj1 zj :=
    repairedTrjOpt_le_minUserThroughputUp hK hNc p c P noiseVar hMin hMax rhoMax u Qj1 Xj zj
      hQj1 hP hnoise hzj_pos hRj (hDom Xj zj hFeasj.2.1) (hDom Xj1 zj hFeasj.2.1) hTrjFeas
  have hTightAlt := repairedAltOpt_tight_at_current hK p c P noiseVar hMin hMax u Qj1 Xj1 zj
    hFeasj.2.1 hFeasj.2.2.1 hzj_pos hRj1 (fun k n ↦ by
      simpa only [phiH_def, horizDistSq_def] using hDom Xj1 zj hFeasj.2.1 k n)
  have hStepE : minUserThroughputUp hK p c P noiseVar u Qj1 Xj1 zj ≤ muAlt :=
    hAltOpt _ _ _ _ zj _ hTightAlt
  have hStepF : muAlt ≤ minUserThroughputUp hK p c P noiseVar u Qj1 Xj1 zj1 := by
    refine repairedAltOpt_le_minUserThroughputUp hK p c P noiseVar hMin hMax u Qj1 Xj1 zj
      hQj1 hP hnoise hRj1 ?_ hzj1_pos ?_ hAltFeas
    · intro k n; simpa only [phiH_def, horizDistSq_def] using hDom Xj1 zj hFeasj.2.1 k n
    · intro k n; simpa only [phiH_def, horizDistSq_def] using hDom Xj1 zj1 hAltMin k n
  exact hStepSched.trans (hStepB.trans (hStepC.trans (hStepE.trans hStepF)))

/-- **Uniform finite upper bound on worst-case user throughput (Section V-E)**:
`log₂(1 + P (β_LoS / h_min^{α_LoS} + β_NLoS / h_min^{α_NLoS}) / σ²)`. -/
noncomputable def throughputUpperBound (p : ChannelModelParams) (P noiseVar hMin : ℝ) : ℝ :=
  Real.logb 2 (1 + P *
    (p.los.beta / hMin ^ p.los.alpha + p.nlos.beta / hMin ^ p.nlos.alpha) / noiseVar)

/-- Whenever `0 < hMin ≤ z`, the worst-case user throughput on any feasible relaxed schedule and
trajectory is bounded above by `throughputUpperBound p P noiseVar hMin` (Section V-E). -/
theorem minUserThroughputUp_le_upperBound {K Nc : ℕ} (hK : 0 < K) (hNc : 0 < Nc)
    (p : ChannelModelParams) (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2))
    {Q : Fin K → Fin Nc → ℝ} {X : Fin Nc → EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hhMin : 0 < hMin)
    (hFeas : IsFeasibleRelaxedComm hNc hMin hMax rhoMax Q X z) :
    minUserThroughputUp hK p c P noiseVar u Q X z ≤ throughputUpperBound p P noiseVar hMin := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [minUserThroughputUp_def]
  refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, hK⟩)).trans ?_
  rw [avgUserThroughputUp_def, div_le_iff₀ (Nat.cast_pos.mpr hNc)]
  have h1 : 0 ≤ p.los.beta / hMin ^ p.los.alpha :=
    div_nonneg p.los.beta_pos.le (Real.rpow_pos_of_pos hhMin p.los.alpha).le
  have h2 : 0 ≤ p.nlos.beta / hMin ^ p.nlos.alpha :=
    div_nonneg p.nlos.beta_pos.le (Real.rpow_pos_of_pos hhMin p.nlos.alpha).le
  have hU_nn : 0 ≤ throughputUpperBound p P noiseVar hMin := by
    rw [throughputUpperBound]
    exact Real.logb_nonneg one_lt_two
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hP.le (add_nonneg h1 h2)) hnoise.le))
  have hz_pos : 0 < z := lt_of_lt_of_le hhMin hFeas.2.1
  have hslot_le : ∀ n : Fin Nc,
      Q ⟨0, hK⟩ n * nodeSlotThroughputUp p (c ⟨0, hK⟩) P noiseVar (u ⟨0, hK⟩) (X n) z ≤
        throughputUpperBound p P noiseVar hMin := by
    intro n
    have hq_nn : 0 ≤ Q ⟨0, hK⟩ n := (hFeas.1.1 ⟨0, hK⟩ n).1
    have hq_le : Q ⟨0, hK⟩ n ≤ 1 := (hFeas.1.1 ⟨0, hK⟩ n).2
    have hd_ge : hMin ≤ dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ := by
      rw [dist3DFromHoriz_def]
      calc hMin ≤ z := hFeas.2.1
        _ = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz_pos.le).symm
        _ ≤ Real.sqrt (z ^ 2 + ‖X n - u ⟨0, hK⟩‖ ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖X n - u ⟨0, hK⟩‖])
    have hd_pos : 0 < dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ := lt_of_lt_of_le hhMin hd_ge
    have hgain_nn : 0 ≤ avgChannelGain p (c ⟨0, hK⟩) (dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖)
        (elevationAngle z ‖X n - u ⟨0, hK⟩‖) := by
      rw [avgChannelGain_def]
      set x := dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ ((p.alphaRatio - 1) * p.los.alpha)
      set E := Real.exp (-(c ⟨0, hK⟩).a * elevationAngle z ‖X n - u ⟨0, hK⟩‖ + (c ⟨0, hK⟩).b)
      have hx : 0 ≤ x := (Real.rpow_pos_of_pos hd_pos _).le
      have hE : 0 ≤ E := (Real.exp_pos _).le
      have hbr := p.betaRatio_pos.le
      have hnum : 0 ≤ (x - p.betaRatio) / (1 + E) + p.betaRatio := by
        rw [div_add' _ _ _ (by positivity)]
        exact div_nonneg (by nlinarith) (by positivity)
      exact mul_nonneg hnum
        (div_nonneg p.los.beta_pos.le (Real.rpow_pos_of_pos hd_pos _).le)
    have hrate_le : nodeSlotThroughputUp p (c ⟨0, hK⟩) P noiseVar (u ⟨0, hK⟩) (X n) z ≤
        throughputUpperBound p P noiseVar hMin := by
      rw [nodeSlotThroughputUp_def, slotThroughputUp_def, nodeSlotAvgGain_def,
        throughputUpperBound]
      refine Real.logb_le_logb_of_le one_lt_two (by positivity) ?_
      have hgain_le : avgChannelGain p (c ⟨0, hK⟩) (dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖)
          (elevationAngle z ‖X n - u ⟨0, hK⟩‖) ≤
          p.los.beta / hMin ^ p.los.alpha + p.nlos.beta / hMin ^ p.nlos.alpha := by
        rw [avgChannelGain_def]
        have hExp_pos : 0 < Real.exp (-(c ⟨0, hK⟩).a * elevationAngle z ‖X n - u ⟨0, hK⟩‖ +
            (c ⟨0, hK⟩).b) := Real.exp_pos _
        have hDen_ge : 1 ≤ 1 + Real.exp (-(c ⟨0, hK⟩).a * elevationAngle z ‖X n - u ⟨0, hK⟩‖ +
            (c ⟨0, hK⟩).b) := by linarith
        have hExpId : (p.alphaRatio - 1) * p.los.alpha = p.nlos.alpha - p.los.alpha := by
          rw [ChannelModelParams.alphaRatio_def]; field_simp [p.los.alpha_pos.ne']
        have hPow1 : dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ ((p.alphaRatio - 1) * p.los.alpha) *
            (p.los.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.nlos.alpha) =
            p.los.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.los.alpha := by
          rw [hExpId, Real.rpow_sub hd_pos]
          field_simp [(Real.rpow_pos_of_pos hd_pos p.nlos.alpha).ne',
            (Real.rpow_pos_of_pos hd_pos p.los.alpha).ne']
        have hPow2 : p.betaRatio *
            (p.los.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.nlos.alpha) =
            p.nlos.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.nlos.alpha := by
          rw [ChannelModelParams.betaRatio_def]; field_simp [p.los.beta_pos.ne']
        have hTerm1 : p.los.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.los.alpha ≤
            p.los.beta / hMin ^ p.los.alpha :=
          div_le_div_of_nonneg_left p.los.beta_pos.le (Real.rpow_pos_of_pos hhMin p.los.alpha)
            (Real.rpow_le_rpow hhMin.le hd_ge p.los.alpha_pos.le)
        have hTerm2 : p.nlos.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.nlos.alpha ≤
            p.nlos.beta / hMin ^ p.nlos.alpha :=
          div_le_div_of_nonneg_left p.nlos.beta_pos.le (Real.rpow_pos_of_pos hhMin p.nlos.alpha)
            (Real.rpow_le_rpow hhMin.le hd_ge p.nlos.alpha_pos.le)
        have hNum_le :
            (dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ ((p.alphaRatio - 1) * p.los.alpha) -
              p.betaRatio) /
              (1 + Real.exp (-(c ⟨0, hK⟩).a * elevationAngle z ‖X n - u ⟨0, hK⟩‖ +
                (c ⟨0, hK⟩).b)) ≤
            max 0 (dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ ((p.alphaRatio - 1) * p.los.alpha) -
              p.betaRatio) := by
          rcases le_total 0 (dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^
              ((p.alphaRatio - 1) * p.los.alpha) - p.betaRatio) with hpos | hneg
          · rw [max_eq_right hpos]; exact div_le_self hpos hDen_ge
          · rw [max_eq_left hneg]; exact div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
        have hScale_nn : 0 ≤ p.los.beta / dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^ p.nlos.alpha :=
          div_nonneg p.los.beta_pos.le (Real.rpow_pos_of_pos hd_pos p.nlos.alpha).le
        have hProd := mul_le_mul_of_nonneg_right (add_le_add_right hNum_le p.betaRatio) hScale_nn
        rcases max_cases (0 : ℝ) (dist3DFromHoriz z ‖X n - u ⟨0, hK⟩‖ ^
            ((p.alphaRatio - 1) * p.los.alpha) - p.betaRatio) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · rw [hmax, add_zero, hPow2] at hProd; linarith
        · rw [hmax, add_sub_cancel, hPow1] at hProd
          rw [add_comm _ p.betaRatio]; linarith [hProd.trans hTerm1]
      exact add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgain_le hP.le) hnoise.le) 1
    calc Q ⟨0, hK⟩ n * nodeSlotThroughputUp p (c ⟨0, hK⟩) P noiseVar (u ⟨0, hK⟩) (X n) z
        ≤ 1 * throughputUpperBound p P noiseVar hMin := mul_le_mul hq_le hrate_le
          (by rw [nodeSlotThroughputUp_def, slotThroughputUp_def, nodeSlotAvgGain_def]
              exact Real.logb_nonneg one_lt_two
                (le_add_of_nonneg_right (div_nonneg (mul_nonneg hP.le hgain_nn) hnoise.le)))
          zero_le_one
      _ = throughputUpperBound p P noiseVar hMin := one_mul _
  calc ∑ n : Fin Nc, Q ⟨0, hK⟩ n * nodeSlotThroughputUp p (c ⟨0, hK⟩) P noiseVar (u ⟨0, hK⟩) (X n) z
      ≤ ∑ _n : Fin Nc, throughputUpperBound p P noiseVar hMin :=
        Finset.sum_le_sum fun n _ ↦ hslot_le n
    _ = throughputUpperBound p P noiseVar hMin * (Nc : ℝ) := by simp [mul_comm]

/-- **Convergence of Algorithm 1 (Section V-E, `alg:ItrAlg`)**:
starting from any feasible initial iterate `(Q 0, X 0, z 0)`, the sequence generated by
`IsAlg1Step` remains feasible for all `j`, has monotone non-decreasing worst-case user throughput
`μ(Q^j, X^j, z^j)`, and converges to its finite supremum `⨆ j, μ(Q^j, X^j, z^j)`. -/
theorem alg1_objective_converges {K Nc : ℕ} (hK : 0 < K) (hNc : 0 < Nc) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar hMin hMax rhoMax : ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : ℕ → Fin K → Fin Nc → ℝ) (X : ℕ → Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℕ → ℝ)
    (hP : 0 < P) (hnoise : 0 < noiseVar) (hhMin : 0 < hMin)
    (hFeas0 : IsFeasibleRelaxedComm hNc hMin hMax rhoMax (Q 0) (X 0) (z 0))
    (hR : ∀ (j : ℕ) (k : Fin K) (n : Fin Nc), 0 < ‖X j n - u k‖)
    (hDom : ∀ (Y : Fin Nc → EuclideanSpace ℝ (Fin 2)) (alt : ℝ), hMin ≤ alt →
      ∀ k n, p.betaRatio <
        (alt ^ 2 + horizDistSq (Y n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2))
    (hStep : ∀ j : ℕ, IsAlg1Step hK hNc p c P noiseVar hMin hMax rhoMax u
      (X j) (z j) (Q (j + 1)) (X (j + 1)) (z (j + 1))) :
    (∀ j : ℕ, IsFeasibleRelaxedComm hNc hMin hMax rhoMax (Q j) (X j) (z j)) ∧
      Monotone (fun j : ℕ ↦ minUserThroughputUp hK p c P noiseVar u (Q j) (X j) (z j)) ∧
      Tendsto (fun j : ℕ ↦ minUserThroughputUp hK p c P noiseVar u (Q j) (X j) (z j))
        atTop (𝓝 (⨆ j : ℕ, minUserThroughputUp hK p c P noiseVar u (Q j) (X j) (z j))) := by
  have hFeas : ∀ j : ℕ, IsFeasibleRelaxedComm hNc hMin hMax rhoMax (Q j) (X j) (z j) := by
    intro j
    cases j with
    | zero => exact hFeas0
    | succ k => exact (hStep k).isFeasibleRelaxedComm
  have hMono : Monotone (fun j : ℕ ↦ minUserThroughputUp hK p c P noiseVar u (Q j) (X j) (z j)) :=
    monotone_nat_of_le_succ fun j ↦ alg1_step_monotone hK hNc p c P noiseVar hMin hMax rhoMax u
      hP hnoise hhMin (hFeas j) (hR j) (hR (j + 1)) hDom (hStep j)
  have hBdd : BddAbove (Set.range fun j : ℕ ↦
      minUserThroughputUp hK p c P noiseVar u (Q j) (X j) (z j)) := by
    refine ⟨throughputUpperBound p P noiseVar hMin, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    exact minUserThroughputUp_le_upperBound hK hNc p c P noiseVar hMin hMax rhoMax u
      hP hnoise hhMin (hFeas j)
  exact ⟨hFeas, hMono, tendsto_atTop_ciSup hMono hBdd⟩

private noncomputable def intendedP : ChannelModelParams :=
  ⟨⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩,
   ⟨4, 1, 1, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

private noncomputable def intendedC : Fin 2 → LoSModelCoeffs := fun _ ↦ ⟨1, 0, by norm_num⟩

private noncomputable def intendedU : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![pos2D (-2) 0, pos2D 2 0]

private def intendedQ : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

private noncomputable def intendedX : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pos2D 0 0

private lemma intendedP_alphaRatio : intendedP.alphaRatio = 2 := by
  rw [ChannelModelParams.alphaRatio_def]; dsimp [intendedP]; norm_num

private lemma intendedP_betaRatio : intendedP.betaRatio = 1 := by
  rw [ChannelModelParams.betaRatio_def]; dsimp [intendedP]; norm_num

private lemma intendedP_gamma :
    (intendedP.alphaRatio - 1) * intendedP.los.alpha / 2 = 1 := by
  rw [intendedP_alphaRatio]; dsimp [intendedP]; norm_num

private lemma intended_norm (k n : Fin 2) : ‖intendedX n - intendedU k‖ = 2 := by
  have hsq : ‖intendedX n - intendedU k‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    fin_cases k <;>
      simp [intendedX, intendedU, pos2D_apply_zero, pos2D_apply_one] <;> norm_num
  nlinarith [norm_nonneg (intendedX n - intendedU k)]

private lemma intended_horizDistSq (k n : Fin 2) :
    horizDistSq (intendedX n) (intendedU k) = 4 := by
  rw [horizDistSq_def, intended_norm k n]; norm_num

private lemma intended_slotRate_eq (k n : Fin 2) :
    nodeSlotThroughputUp intendedP (intendedC k) 1 1 (intendedU k) (intendedX n) 2 =
      nodeSlotThroughputUp intendedP (intendedC 0) 1 1 (intendedU 0) (intendedX 0) 2 := by
  simp only [nodeSlotThroughputUp_def, slotThroughputUp_def, nodeSlotAvgGain_def,
    intended_norm k n, intended_norm 0 0, intendedC]

private lemma intended_minThroughput :
    minUserThroughputUp (by norm_num : 0 < 2) intendedP intendedC 1 1
        intendedU intendedQ intendedX 2 =
      nodeSlotThroughputUp intendedP (intendedC 0) 1 1 (intendedU 0) (intendedX 0) 2 / 2 := by
  have hAvg : ∀ k : Fin 2, avgUserThroughputUp (intendedQ k)
      (fun n ↦ nodeSlotThroughputUp intendedP (intendedC k) 1 1
        (intendedU k) (intendedX n) 2) =
      nodeSlotThroughputUp intendedP (intendedC 0) 1 1 (intendedU 0) (intendedX 0) 2 / 2 := by
    intro k; rw [avgUserThroughputUp_def, Fin.sum_univ_two]; simp_rw [intended_slotRate_eq]
    fin_cases k <;> simp [intendedQ]
  rw [minUserThroughputUp_def]; simp_rw [hAvg]; simp

private lemma intended_trj_opt
    (X' : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (f' w' lUp' lLo' theta' : Fin 2 → Fin 2 → ℝ) (muHp' : ℝ)
    (hFeas' : IsFeasibleRepairedTrjOpt (by norm_num : 0 < 2) intendedP intendedC 1 1 2 3 1
      intendedU intendedQ intendedX 2 X' f' w' lUp' lLo' theta' muHp') :
    muHp' ≤ minUserThroughputUp (by norm_num : 0 < 2) intendedP intendedC 1 1
      intendedU intendedQ intendedX 2 := by
  rw [intended_minThroughput]
  rw [isFeasibleRepairedTrjOpt_def] at hFeas'
  rcases hFeas' with ⟨hTrj', hAux', hCap'⟩
  have hXeq : X' 0 = X' 1 := hTrj'.2.2.1
  set R := nodeSlotThroughputUp intendedP (intendedC 0) 1 1 (intendedU 0) (intendedX 0) 2
  set θ₀ : ℝ := Real.arctan 1
  set f₀ : ℝ := Real.exp (-θ₀)
  set w₀ : ℝ := (7 : ℝ)⁻¹
  have hR : ∀ k n, 0 < ‖intendedX n - intendedU k‖ := fun k n ↦ by
    rw [intended_norm k n]; norm_num
  have hθ0_eq : ∀ k n, elevationAngle 2 ‖intendedX n - intendedU k‖ = θ₀ := fun k n ↦ by
    rw [elevationAngle_of_ne_zero 2 (hR k n).ne', intended_norm k n]; dsimp [θ₀]; norm_num
  have hf0_eq : ∀ k n,
      phiF (intendedC k).a (intendedC k).b (elevationAngle 2 ‖intendedX n - intendedU k‖) = f₀ :=
    fun k n ↦ by rw [phiF_def, hθ0_eq k n]; dsimp [intendedC, f₀]; ring_nf
  have hw0_4 : phiW 2 ((intendedP.alphaRatio - 1) * intendedP.los.alpha / 2)
      intendedP.betaRatio 4 = w₀ := by
    rw [phiW_def, intendedP_gamma, intendedP_betaRatio]; dsimp [w₀]; norm_num
  have hAuxR : auxThroughput intendedP 1 1 2 f₀ w₀ 4 = R := by
    have h := auxThroughput_eq_nodeSlotThroughputUp intendedP (intendedC 0)
      (P := 1) (noiseVar := 1) (by norm_num : (0 : ℝ) < 2) (intendedU 0) (intendedX 0)
    dsimp only at h
    rw [intended_horizDistSq 0 0, hf0_eq 0 0, hw0_4] at h
    exact h
  have h0 := hCap' 0; have h1 := hCap' 1
  rw [Fin.sum_univ_two] at h0 h1
  simp only [intendedQ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
    zero_add, intended_horizDistSq, hf0_eq, hw0_4, Nat.cast_ofNat] at h0 h1
  set df := deriv (fun f1 ↦ auxThroughput intendedP 1 1 2 f1 w₀ 4) f₀
  set dw := deriv (fun w1 ↦ auxThroughput intendedP 1 1 2 f₀ w1 4) w₀
  set dl := deriv (fun l1 ↦ auxThroughput intendedP 1 1 2 f₀ w₀ l1) 4
  have hf₀_pos : 0 < f₀ := Real.exp_pos _
  have hw₀_pos : 0 < w₀ := by dsimp [w₀]; norm_num
  have hdf_neg : df ≤ 0 := by
    dsimp [df]
    rw [(hasDerivAt_auxThroughput_f intendedP zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by linarith) hw₀_pos (by norm_num)).deriv]
    have hnum : 0 < 1 * intendedP.los.beta / (1 * (2 ^ 2 + 4) ^ (intendedP.nlos.alpha / 2)) := by
      have hb := intendedP.los.beta_pos; positivity
    have hden : 0 < w₀ * (1 + f₀) ^ 2 * Real.log 2 *
        (1 + (1 / (w₀ * (1 + f₀)) + intendedP.betaRatio) *
          (1 * intendedP.los.beta / (1 * (2 ^ 2 + 4) ^ (intendedP.nlos.alpha / 2)))) := by
      have hbrp := intendedP.betaRatio_pos; have hl2 := Real.log_pos one_lt_two; positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hdw_neg : dw ≤ 0 := by
    dsimp [dw]
    rw [(hasDerivAt_auxThroughput_w intendedP zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by linarith) hw₀_pos (by norm_num)).deriv]
    have hnum : 0 < 1 * intendedP.los.beta / (1 * (2 ^ 2 + 4) ^ (intendedP.nlos.alpha / 2)) := by
      have hb := intendedP.los.beta_pos; positivity
    have hden : 0 < w₀ ^ 2 * (1 + f₀) * Real.log 2 *
        (1 + (1 / (w₀ * (1 + f₀)) + intendedP.betaRatio) *
          (1 * intendedP.los.beta / (1 * (2 ^ 2 + 4) ^ (intendedP.nlos.alpha / 2)))) := by
      have hbrp := intendedP.betaRatio_pos; have hl2 := Real.log_pos one_lt_two; positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hdl_neg : dl ≤ 0 := by
    dsimp [dl]
    rw [(hasDerivAt_auxThroughput_l intendedP zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by linarith) hw₀_pos (by norm_num)).deriv]
    have hnum : 0 < (1 / (w₀ * (1 + f₀)) + intendedP.betaRatio) * 1 * intendedP.los.beta *
        (intendedP.nlos.alpha / 2) := by
      have hb := intendedP.los.beta_pos; have hbrp := intendedP.betaRatio_pos
      have ha := intendedP.nlos.alpha_pos; positivity
    have hden : 0 < 1 * (2 ^ 2 + 4) ^ (intendedP.nlos.alpha / 2 + 1) * Real.log 2 *
        (1 + (1 / (w₀ * (1 + f₀)) + intendedP.betaRatio) *
          (1 * intendedP.los.beta / (1 * (2 ^ 2 + 4) ^ (intendedP.nlos.alpha / 2)))) := by
      have hb := intendedP.los.beta_pos; have hbrp := intendedP.betaRatio_pos
      have hl2 := Real.log_pos one_lt_two; positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  obtain ⟨_, _, hlLo0_nn, _, _, hDomLo0, hlUp0_ge, hlLo0_le, hw0_ge, hth0_le, hf0_ge⟩ := hAux' 0 0
  obtain ⟨_, _, hlLo1_nn, _, _, hDomLo1, hlUp1_ge, hlLo1_le, hw1_ge, hth1_le, hf1_ge⟩ := hAux' 1 1
  have hlUp_sum : 8 ≤ lUp' 0 0 + lUp' 1 1 := by
    rw [phiL_def] at hlUp0_ge hlUp1_ge
    rw [← hXeq] at hlUp1_ge
    have hsq0 : ‖X' 0 - intendedU 0‖ ^ 2 = (X' 0 0 + 2) ^ 2 + (X' 0 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [intendedU, pos2D_apply_zero, pos2D_apply_one]
    have hsq1 : ‖X' 0 - intendedU 1‖ ^ 2 = (X' 0 0 - 2) ^ 2 + (X' 0 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [intendedU, pos2D_apply_zero, pos2D_apply_one]
    nlinarith [sq_nonneg (X' 0 0), sq_nonneg (X' 0 1)]
  have hlLo_sum : lLo' 0 0 + lLo' 1 1 ≤ 8 := by
    rw [phiLTaylor_def, phiL_def] at hlLo0_le hlLo1_le
    rw [← hXeq] at hlLo1_le
    have hX0_eq : intendedX 0 = intendedX 1 := rfl
    rw [← hX0_eq] at hlLo1_le
    have hin : inner ℝ (intendedX 0 - intendedU 0) (X' 0 - intendedX 0) +
        inner ℝ (intendedX 0 - intendedU 1) (X' 0 - intendedX 0) = 0 := by
      rw [← inner_add_left]
      have hzero : (intendedX 0 - intendedU 0) + (intendedX 0 - intendedU 1) = 0 := by
        ext i; fin_cases i <;> simp [intendedX, intendedU, pos2D_apply_zero, pos2D_apply_one]
      rw [hzero, inner_zero_left]
    have hn0 : ‖intendedX 0 - intendedU 0‖ ^ 2 = 4 := by rw [intended_norm 0 0]; norm_num
    have hn1 : ‖intendedX 0 - intendedU 1‖ ^ 2 = 4 := by rw [intended_norm 1 0]; norm_num
    linarith [hlLo0_le, hlLo1_le, hin, hn0, hn1]
  have hw_sum : 2 * w₀ ≤ w' 0 0 + w' 1 1 := by
    have hcvx := (convexOn_phiW (z := 2) (gamma := 1) (B := 1) (by norm_num) zero_le_one
      zero_le_one).2
      (show lLo' 0 0 ∈ {l : ℝ | 0 ≤ l ∧ 1 < ((2 : ℝ) ^ 2 + l) ^ (1 : ℝ)} from
        ⟨hlLo0_nn, by simpa [intendedP_betaRatio, intendedP_gamma] using hDomLo0⟩)
      (show lLo' 1 1 ∈ {l : ℝ | 0 ≤ l ∧ 1 < ((2 : ℝ) ^ 2 + l) ^ (1 : ℝ)} from
        ⟨hlLo1_nn, by simpa [intendedP_betaRatio, intendedP_gamma] using hDomLo1⟩)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcvx
    have hmid_mem : (1 / 2 : ℝ) * lLo' 0 0 + (1 / 2 : ℝ) * lLo' 1 1 ∈
        {l : ℝ | 0 ≤ l ∧ 1 < ((2 : ℝ) ^ 2 + l) ^ (1 : ℝ)} := by
      refine ⟨by linarith [hlLo0_nn, hlLo1_nn], ?_⟩
      rw [Real.rpow_one]; nlinarith [hlLo0_nn, hlLo1_nn]
    have hanti := (strictAntiOn_phiW (z := 2) (gamma := 1) (B := 1) (by norm_num)
      zero_lt_one).antitoneOn hmid_mem
      (show (4 : ℝ) ∈ {l : ℝ | 0 ≤ l ∧ 1 < ((2 : ℝ) ^ 2 + l) ^ (1 : ℝ)} from
        ⟨by norm_num, by norm_num⟩) (by linarith [hlLo_sum])
    have hw_4 : phiW 2 1 1 4 = w₀ := by rw [phiW_def]; dsimp [w₀]; norm_num
    rw [intendedP_gamma, intendedP_betaRatio] at hw0_ge hw1_ge
    linarith [hcvx, hanti, hw_4, hw0_ge, hw1_ge]
  have hth_sum : theta' 0 0 + theta' 1 1 ≤ 2 * θ₀ := by
    rw [phiThetaTaylor_def, intended_horizDistSq 0 0] at hth0_le
    rw [phiThetaTaylor_def, intended_horizDistSq 1 1] at hth1_le
    have hth_4 : phiTheta 2 4 = θ₀ := by
      rw [phiTheta_def]; dsimp [θ₀]; norm_num [show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hd_neg : deriv (phiTheta 2) 4 ≤ 0 := by
      rw [(hasDerivAt_phiTheta 2 (by norm_num : (0 : ℝ) < 4)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    rw [hth_4] at hth0_le hth1_le
    have hmul := mul_nonpos_of_nonpos_of_nonneg hd_neg
      (show 0 ≤ (lUp' 0 0 - 4) + (lUp' 1 1 - 4) by linarith [hlUp_sum])
    linarith [hth0_le, hth1_le, hmul]
  have hf_sum : 2 * f₀ ≤ f' 0 0 + f' 1 1 := by
    have hcvx := (convexOn_phiF 1 0).2 (Set.mem_univ (theta' 0 0)) (Set.mem_univ (theta' 1 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hcvx
    have hanti := (strictAnti_phiF zero_lt_one 0).antitone (show (1 / 2 : ℝ) * theta' 0 0 +
      (1 / 2 : ℝ) * theta' 1 1 ≤ θ₀ by linarith [hth_sum])
    have hf_eq0 : phiF 1 0 θ₀ = f₀ := by rw [phiF_def]; dsimp [f₀]; ring_nf
    dsimp [intendedC] at hf0_ge hf1_ge
    linarith [hcvx, hanti, hf_eq0, hf0_ge, hf1_ge]
  rw [auxThroughputTaylor_def, hAuxR] at h0 h1
  have h0' : 2 * muHp' ≤ R + df * (f' 0 0 - f₀) + dw * (w' 0 0 - w₀) + dl * (lUp' 0 0 - 4) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h0
  have h1' : 2 * muHp' ≤ R + df * (f' 1 1 - f₀) + dw * (w' 1 1 - w₀) + dl * (lUp' 1 1 - 4) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h1
  have h1f := mul_nonpos_of_nonpos_of_nonneg hdf_neg
    (show 0 ≤ (f' 0 0 - f₀) + (f' 1 1 - f₀) by linarith only [hf_sum])
  have h1w := mul_nonpos_of_nonpos_of_nonneg hdw_neg
    (show 0 ≤ (w' 0 0 - w₀) + (w' 1 1 - w₀) by linarith only [hw_sum])
  have h1l := mul_nonpos_of_nonpos_of_nonneg hdl_neg
    (show 0 ≤ (lUp' 0 0 - 4) + (lUp' 1 1 - 4) by linarith only [hlUp_sum])
  rw [mul_add] at h1f h1w h1l
  linarith only [h0', h1', h1f, h1w, h1l]

private lemma intended_alt_opt
    (m' o' : Fin 2 → Fin 2 → ℝ) (hUp' hLo' z' muAlt' : ℝ)
    (hFeas' : IsFeasibleRepairedAltOpt intendedP intendedC 1 1 2 3
      intendedU intendedQ intendedX 2 m' o' hUp' hLo' z' muAlt') :
    muAlt' ≤ minUserThroughputUp (by norm_num : 0 < 2) intendedP intendedC 1 1
      intendedU intendedQ intendedX 2 := by
  rw [intended_minThroughput]
  rw [isFeasibleRepairedAltOpt_def] at hFeas'
  rcases hFeas' with ⟨hzMin', _, hhLo_nn, _, hhUp_ge, hhLo_le, hmo', hCap'⟩
  set R := nodeSlotThroughputUp intendedP (intendedC 0) 1 1 (intendedU 0) (intendedX 0) 2
  have h0 := hCap' 0
  rw [Fin.sum_univ_two] at h0
  simp only [intendedQ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero,
    intended_norm 0 0, phiH_def, Nat.cast_ofNat] at h0
  set m₀ : ℝ := phiM 1 0 2 2
  set o₀ : ℝ := (7 : ℝ)⁻¹
  have hm0_pos : 0 < m₀ := by dsimp [m₀]; rw [phiM_def]; positivity
  have ho0_eq : phiO 2 ((intendedP.alphaRatio - 1) * intendedP.los.alpha / 2)
      intendedP.betaRatio ((2 : ℝ) ^ 2) = o₀ := by
    rw [phiO_def, intendedP_gamma, intendedP_betaRatio]; dsimp [o₀]; norm_num
  have hAuxR : auxThroughput intendedP 1 1 2 m₀ o₀ 4 = R := by
    have h := auxThroughput_eq_nodeSlotThroughputUp intendedP (intendedC 0)
      (P := 1) (noiseVar := 1) (by norm_num : (0 : ℝ) < 2) (intendedU 0) (intendedX 0)
    dsimp only at h
    have hm_eq : m₀ = phiF (intendedC 0).a (intendedC 0).b
        (elevationAngle 2 ‖intendedX 0 - intendedU 0‖) := by
      dsimp [m₀, intendedC]
      rw [phiM_def, phiF_def, elevationAngle_of_ne_zero 2 (by rw [intended_norm 0 0]; norm_num),
        intended_norm 0 0]
    have ho_eq : o₀ = phiW 2 ((intendedP.alphaRatio - 1) * intendedP.los.alpha / 2)
        intendedP.betaRatio 4 := by
      rw [phiW_def, intendedP_gamma, intendedP_betaRatio]; dsimp [o₀]; norm_num
    rw [intended_horizDistSq 0 0] at h
    rw [hm_eq, ho_eq]; exact h
  have h0' : 2 * muAlt' ≤
      R + deriv (fun f1 ↦ auxThroughput intendedP 1 1 2 f1 o₀ 4) m₀ * (m' 0 0 - m₀) +
        deriv (fun w1 ↦ auxThroughput intendedP 1 1 2 m₀ w1 4) o₀ * (o' 0 0 - o₀) +
        deriv (fun l1 ↦ auxThroughput intendedP 1 1 2 m₀ o₀ l1) 4 * (hUp' - 4) := by
    rw [auxThroughputTaylor_def, ho0_eq] at h0
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    have hm_id : phiM (intendedC 0).a (intendedC 0).b 2 2 = m₀ := rfl
    rw [h2sq, hm_id, hAuxR] at h0
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h0
  set t : ℝ := z' - 2
  have ht_nn : 0 ≤ t := by dsimp [t]; linarith only [hzMin']
  obtain ⟨_, _, _, hm_ge, ho_ge⟩ := hmo' 0 0
  have hm_lb : m' 0 0 - m₀ ≥ -(1 / 4) * m₀ * t := by
    have htlb := taylor_lower_bound_real (convexOn_phiM zero_le_one 0 (by norm_num : (0 : ℝ) < 2))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
      (hasDerivAt_phiM 1 0 (by norm_num : (2 : ℝ) ≠ 0) 2)
      (Set.mem_Ici.mpr (by linarith only [hzMin'] : (0 : ℝ) ≤ z'))
    have hm_eq : phiM 1 0 2 2 = m₀ := rfl
    have hexp_eq : Real.exp (-1 * Real.arctan (2 / 2) + 0) = m₀ := rfl
    rw [hm_eq, hexp_eq] at htlb
    have hge' : phiM 1 0 2 z' ≤ m' 0 0 := by simpa [intendedC, intended_norm 0 0] using hm_ge
    dsimp [t]; linarith only [htlb, hge']
  have ho_lb : o' 0 0 - o₀ ≥ -(4 / 49) * t := by
    rw [phiHTaylor_def, (hasDerivAt_phiH 2).deriv, phiH_def] at hhLo_le
    have hhLo_ub : hLo' ≤ 4 + 4 * t := by dsimp [t]; linarith only [hhLo_le]
    have ho_ge' : (hLo' + 4 - 1)⁻¹ ≤ o' 0 0 := by
      rw [phiO_def, intended_norm 0 0, intendedP_gamma, intendedP_betaRatio, Real.rpow_one] at ho_ge
      norm_num at ho_ge; exact ho_ge
    have hden_pos : 0 < hLo' + 4 - 1 := by linarith only [hhLo_nn]
    have hden_le : hLo' + 4 - 1 ≤ 7 + 4 * t := by linarith only [hhLo_ub]
    have hinv_ge : (7 + 4 * t)⁻¹ ≤ (hLo' + 4 - 1)⁻¹ := inv_anti₀ hden_pos hden_le
    have hdiff : (7 + 4 * t)⁻¹ - (7 : ℝ)⁻¹ ≥ -(4 / 49) * t := by
      have hpos7t : 0 < 7 + 4 * t := by linarith only [ht_nn]
      have heq : (7 + 4 * t)⁻¹ - (7 : ℝ)⁻¹ = -(4 * t / (7 * (7 + 4 * t))) := by
        field_simp [hpos7t.ne']; ring
      rw [heq, ge_iff_le]
      have hle : 4 * t / (7 * (7 + 4 * t)) ≤ 4 / 49 * t := by
        rw [show (4 / 49 : ℝ) * t = 4 * t / 49 by ring]
        exact div_le_div_of_nonneg_left (by linarith only [ht_nn]) (by norm_num)
          (by linarith only [ht_nn])
      linarith only [hle]
    dsimp [o₀]; linarith only [ho_ge', hinv_ge, hdiff]
  have hh_lb : hUp' - 4 ≥ 4 * t := by
    rw [phiH_def] at hhUp_ge
    have hsq : z' ^ 2 - 4 = 4 * t + t ^ 2 := by dsimp [t]; ring
    linarith only [hhUp_ge, hsq, sq_nonneg t]
  set D := 1 + (1 / (o₀ * (1 + m₀)) + 1) * (1 / 64)
  have hD_pos : 0 < D := by dsimp [D, o₀]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1m_pos : 0 < 1 + m₀ := by linarith only [hm0_pos]
  have hdm_eq : deriv (fun f1 ↦ auxThroughput intendedP 1 1 2 f1 o₀ 4) m₀ =
      -(1 / (64 * Real.log 2 * D)) * (7 / (1 + m₀) ^ 2) := by
    rw [(hasDerivAt_auxThroughput_f intendedP zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hm0_pos]) (by dsimp [o₀]; norm_num) (by norm_num)).deriv]
    rw [intendedP_betaRatio]; dsimp [intendedP, D, o₀]
    have h8 : ((2 : ℝ) ^ 2 + 4) ^ ((4 : ℝ) / 2) = 64 := by
      rw [show ((4 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h8]; field_simp [hlog2_pos.ne', hD_pos.ne', h1m_pos.ne']
  have hdo_eq : deriv (fun w1 ↦ auxThroughput intendedP 1 1 2 m₀ w1 4) o₀ =
      -(1 / (64 * Real.log 2 * D)) * (49 / (1 + m₀)) := by
    rw [(hasDerivAt_auxThroughput_w intendedP zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hm0_pos]) (by dsimp [o₀]; norm_num) (by norm_num)).deriv]
    rw [intendedP_betaRatio]; dsimp [intendedP, D, o₀]
    have h8 : ((2 : ℝ) ^ 2 + 4) ^ ((4 : ℝ) / 2) = 64 := by
      rw [show ((4 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h8]; field_simp [hlog2_pos.ne', hD_pos.ne', h1m_pos.ne']; ring
  have hdh_eq : deriv (fun l1 ↦ auxThroughput intendedP 1 1 2 m₀ o₀ l1) 4 =
      -(1 / (64 * Real.log 2 * D)) * ((7 / (1 + m₀) + 1) / 4) := by
    rw [(hasDerivAt_auxThroughput_l intendedP zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2)
      (by linarith only [hm0_pos]) (by dsimp [o₀]; norm_num) (by norm_num)).deriv]
    rw [intendedP_betaRatio]; dsimp [intendedP, D, o₀]
    have h8 : ((2 : ℝ) ^ 2 + 4) ^ ((4 : ℝ) / 2) = 64 := by
      rw [show ((4 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have h83 : ((2 : ℝ) ^ 2 + 4) ^ ((4 : ℝ) / 2 + 1) = 512 := by
      rw [show ((4 : ℝ) / 2 + 1) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [h8, h83]; field_simp [hlog2_pos.ne', hD_pos.ne', h1m_pos.ne']; ring
  set Kfac := 1 / (64 * Real.log 2 * D)
  have hKfac_pos : 0 < Kfac := by dsimp [Kfac]; positivity
  have hterm_le :
      deriv (fun f1 ↦ auxThroughput intendedP 1 1 2 f1 o₀ 4) m₀ * (m' 0 0 - m₀) +
      deriv (fun w1 ↦ auxThroughput intendedP 1 1 2 m₀ w1 4) o₀ * (o' 0 0 - o₀) +
      deriv (fun l1 ↦ auxThroughput intendedP 1 1 2 m₀ o₀ l1) 4 * (hUp' - 4) ≤ 0 := by
    rw [hdm_eq, hdo_eq, hdh_eq]
    have hc1 : -Kfac * (7 / (1 + m₀) ^ 2) * (m' 0 0 - m₀) ≤
        Kfac * t * (7 * m₀ / (4 * (1 + m₀) ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hm_lb (by positivity : 0 ≤ Kfac * (7 / (1 + m₀) ^ 2))
      have hid : -(Kfac * (7 / (1 + m₀) ^ 2) * (-(1 / 4) * m₀ * t)) =
          Kfac * t * (7 * m₀ / (4 * (1 + m₀) ^ 2)) := by
        field_simp [h1m_pos.ne']
      linarith only [hmul, hid]
    have hc2 : -Kfac * (49 / (1 + m₀)) * (o' 0 0 - o₀) ≤
        Kfac * t * (4 / (1 + m₀)) := by
      have hmul := mul_le_mul_of_nonneg_left ho_lb (by positivity : 0 ≤ Kfac * (49 / (1 + m₀)))
      have hid : -(Kfac * (49 / (1 + m₀)) * (-(4 / 49) * t)) =
          Kfac * t * (4 / (1 + m₀)) := by ring
      linarith only [hmul, hid]
    have hc3 : -Kfac * ((7 / (1 + m₀) + 1) / 4) * (hUp' - 4) ≤
        -Kfac * t * (7 / (1 + m₀) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hh_lb
        (by positivity : 0 ≤ Kfac * ((7 / (1 + m₀) + 1) / 4))
      have hid : -(Kfac * ((7 / (1 + m₀) + 1) / 4) * (4 * t)) =
          -Kfac * t * (7 / (1 + m₀) + 1) := by ring
      linarith only [hmul, hid]
    have hbracket : 7 * m₀ / (4 * (1 + m₀) ^ 2) + 4 / (1 + m₀) - (7 / (1 + m₀) + 1) ≤ 0 := by
      have hratio : 7 * m₀ / (4 * (1 + m₀) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith only [sq_nonneg (m₀ - 1), hm0_pos]
      have h3 : 4 / (1 + m₀) ≤ 7 / (1 + m₀) :=
        div_le_div_of_nonneg_right (by norm_num) h1m_pos.le
      linarith only [hratio, h3]
    have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hKfac_pos.le ht_nn) hbracket
    have hexpand : Kfac * t * (7 * m₀ / (4 * (1 + m₀) ^ 2) + 4 / (1 + m₀) - (7 / (1 + m₀) + 1)) =
        Kfac * t * (7 * m₀ / (4 * (1 + m₀) ^ 2)) + Kfac * t * (4 / (1 + m₀)) -
          Kfac * t * (7 / (1 + m₀) + 1) := by ring
    linarith only [hc1, hc2, hc3, hprod, hexpand]
  linarith only [h0', hterm_le]

/-- **Intended-domain non-vacuity witness for `IsAlg1Step` and `alg1_objective_converges`**:
constructs a non-degenerate 2-user network (`u 0 = (-2, 0) ≠ (2, 0) = u 1`), strict altitude
interval `[2, 3]`, positive step bound `rhoMax = 1`, binary TDMA schedule `Q*`, midpoint trajectory
`X* = 0` (`‖X* n - u k‖ = 2 > 0`), and altitude `z* = 2` that jointly satisfy every hypothesis of
`alg1_step_monotone` and `alg1_objective_converges` with strictly positive worst-case user
throughput `0 < μ(Q*, X*, z*)`. -/
theorem exists_intended_alg1_fixed_point :
    ∃ (p : ChannelModelParams) (c : Fin 2 → LoSModelCoeffs)
      (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Q : Fin 2 → Fin 2 → ℝ)
      (X : Fin 2 → EuclideanSpace ℝ (Fin 2)) (z : ℝ),
      u 0 ≠ u 1 ∧
      IsValidBinarySchedule Q ∧
      IsFeasibleRelaxedComm (by norm_num : 0 < 2) 2 3 1 Q X z ∧
      (∀ k n, 0 < ‖X n - u k‖) ∧
      (∀ (Y : Fin 2 → EuclideanSpace ℝ (Fin 2)) (alt : ℝ), 2 ≤ alt →
        ∀ k n, p.betaRatio <
          (alt ^ 2 + horizDistSq (Y n) (u k)) ^ ((p.alphaRatio - 1) * p.los.alpha / 2)) ∧
      IsAlg1Step (by norm_num : 0 < 2) (by norm_num : 0 < 2) p c 1 1 2 3 1 u X z Q X z ∧
      0 < minUserThroughputUp (by norm_num : 0 < 2) p c 1 1 u Q X z := by
  have hR : ∀ k n, 0 < ‖intendedX n - intendedU k‖ := fun k n ↦ by
    rw [intended_norm k n]; norm_num
  have hDom : ∀ (Y : Fin 2 → EuclideanSpace ℝ (Fin 2)) (alt : ℝ), 2 ≤ alt →
      ∀ k n, intendedP.betaRatio <
        (alt ^ 2 + horizDistSq (Y n) (intendedU k)) ^
          ((intendedP.alphaRatio - 1) * intendedP.los.alpha / 2) := by
    intro Y alt halt k n
    rw [intendedP_betaRatio, intendedP_gamma, Real.rpow_one]
    nlinarith [horizDistSq_nonneg (Y n) (intendedU k)]
  have hQbin : IsValidBinarySchedule intendedQ := by
    rw [isValidBinarySchedule_def]
    refine ⟨fun k n ↦ ?_, fun n ↦ ?_⟩
    · fin_cases k <;> fin_cases n <;> simp [intendedQ]
    · fin_cases n <;> simp [intendedQ]
  have hQrel : IsValidRelaxedSchedule intendedQ := hQbin.toRelaxed
  have hTraj : IsValidCommTrajectory (by norm_num : 0 < 2) 2 3 1 intendedX 2 := by
    rw [isValidCommTrajectory_def]
    exact ⟨le_rfl, by norm_num, rfl, fun n ↦ by simp [intendedX]⟩
  have huNe : intendedU 0 ≠ intendedU 1 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [intendedU, pos2D_apply_zero] at h0; norm_num at h0
  have hR_pos : 0 < nodeSlotThroughputUp intendedP (intendedC 0) 1 1
      (intendedU 0) (intendedX 0) 2 := by
    rw [nodeSlotThroughputUp_def, slotThroughputUp_def, nodeSlotAvgGain_def, avgChannelGain_def]
    refine Real.logb_pos one_lt_two ?_
    have hd : 0 < dist3DFromHoriz 2 ‖intendedX 0 - intendedU 0‖ := dist3DFromHoriz_pos (by norm_num)
    have hExp : 0 < Real.exp (-(intendedC 0).a * elevationAngle 2 ‖intendedX 0 - intendedU 0‖ +
        (intendedC 0).b) := Real.exp_pos _
    have hpow_gt : intendedP.betaRatio <
        dist3DFromHoriz 2 ‖intendedX 0 - intendedU 0‖ ^
          ((intendedP.alphaRatio - 1) * intendedP.los.alpha) := by
      rw [intendedP_betaRatio, intendedP_alphaRatio]; dsimp [intendedP]
      have hd_eq : dist3DFromHoriz 2 ‖intendedX 0 - intendedU 0‖ ^ ((2 - 1 : ℝ) * 2) = 8 := by
        rw [dist3DFromHoriz_def, intended_norm 0 0]
        rw [show ((2 - 1 : ℝ) * 2) = (2 : ℕ) by norm_num, Real.rpow_natCast,
          Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hnum : 0 < (dist3DFromHoriz 2 ‖intendedX 0 - intendedU 0‖ ^
          ((intendedP.alphaRatio - 1) * intendedP.los.alpha) - intendedP.betaRatio) /
        (1 + Real.exp (-(intendedC 0).a * elevationAngle 2 ‖intendedX 0 - intendedU 0‖ +
          (intendedC 0).b)) + intendedP.betaRatio := by
      have h1 := div_pos (sub_pos.mpr hpow_gt) (by linarith : 0 < 1 + Real.exp _)
      linarith [intendedP.betaRatio_pos]
    have hgain := mul_pos hnum
      (div_pos intendedP.los.beta_pos (Real.rpow_pos_of_pos hd intendedP.nlos.alpha))
    linarith
  have hSchedOpt : ∀ Q' : Fin 2 → Fin 2 → ℝ, IsValidRelaxedSchedule Q' →
      minUserThroughputUp (by norm_num : 0 < 2) intendedP intendedC 1 1 intendedU Q' intendedX 2 ≤
        minUserThroughputUp (by norm_num : 0 < 2) intendedP intendedC 1 1
          intendedU intendedQ intendedX 2 := by
    intro Q' hQ'
    rw [intended_minThroughput]
    have hle0 := (minUserThroughputUp_le_iff (by norm_num : 0 < 2) intendedP intendedC 1 1
      intendedU Q' intendedX 2 _).mp le_rfl 0
    have hle1 := (minUserThroughputUp_le_iff (by norm_num : 0 < 2) intendedP intendedC 1 1
      intendedU Q' intendedX 2 _).mp le_rfl 1
    rw [avgUserThroughputUp_def, Fin.sum_univ_two] at hle0 hle1
    simp_rw [intended_slotRate_eq] at hle0 hle1
    have hs0 := hQ'.2 0; have hs1 := hQ'.2 1
    rw [Fin.sum_univ_two] at hs0 hs1
    push_cast at hle0 hle1
    nlinarith [hR_pos]
  refine ⟨intendedP, intendedC, intendedU, intendedQ, intendedX, 2, huNe, hQbin, ⟨hQrel, hTraj⟩,
    hR, hDom, ⟨hQrel, hSchedOpt, ?_, ?_⟩, by rw [intended_minThroughput]; linarith [hR_pos]⟩
  · exact ⟨_, _, _, _, _, _,
      repairedTrjOpt_tight_at_current (by norm_num : 0 < 2) (by norm_num : 0 < 2) intendedP
        intendedC 1 1 2 3 1 intendedU intendedQ intendedX 2 hTraj (by norm_num) hR
        (hDom intendedX 2 le_rfl),
      intended_trj_opt⟩
  · exact ⟨_, _, _, _, _,
      repairedAltOpt_tight_at_current (by norm_num : 0 < 2) intendedP intendedC 1 1 2 3
        intendedU intendedQ intendedX 2 le_rfl (by norm_num) (by norm_num) hR (fun k n ↦ by
          simpa only [phiH_def, horizDistSq_def] using hDom intendedX 2 le_rfl k n),
      intended_alt_opt⟩

/-! ### 2. Circular Trajectory Initialization (Section V-F, `subsec:TrjIniti`) -/

/-- Weighted center of gravity `c_trj = (∑_k w_k u_k) / (∑_k w_k)` of ground nodes in
Section V-F (`subsec:TrjIniti`). -/
noncomputable def weightedCentroid2D {K : ℕ} (w : Fin K → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (∑ k : Fin K, w k)⁻¹ • ∑ k : Fin K, w k • u k

lemma weightedCentroid2D_def {K : ℕ} (w : Fin K → ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin 2)) :
    weightedCentroid2D w u = (∑ k : Fin K, w k)⁻¹ • ∑ k : Fin K, w k • u k := by
  dsimp [weightedCentroid2D]

/-- Initial circular trajectory radius `r_trj = L_max / (2π) = (T_c v_max) / (2π)` in
Section V-F (`subsec:TrjIniti`). -/
noncomputable def circularInitRadius (Tc vMax : ℝ) : ℝ :=
  (Tc * vMax) / (2 * Real.pi)

lemma circularInitRadius_def (Tc vMax : ℝ) :
    circularInitRadius Tc vMax = (Tc * vMax) / (2 * Real.pi) := by
  dsimp [circularInitRadius]

/-- Repaired scaled circular trajectory radius `((N_c - 1) / N_c) * (T_c v_max / (2π))` ensuring
exact step-length feasibility for every discretization `N_c ≥ 2`. -/
noncomputable def scaledCircularInitRadius (Nc : ℕ) (Tc vMax : ℝ) : ℝ :=
  (((Nc - 1 : ℕ) : ℝ) / (Nc : ℝ)) * circularInitRadius Tc vMax

lemma scaledCircularInitRadius_def (Nc : ℕ) (Tc vMax : ℝ) :
    scaledCircularInitRadius Nc Tc vMax =
      (((Nc - 1 : ℕ) : ℝ) / (Nc : ℝ)) * circularInitRadius Tc vMax := by
  dsimp [scaledCircularInitRadius]

/-- Initial circular horizontal trajectory `X_init[n] = c_trj + r_trj (cos θ_n, sin θ_n)` with
`θ_n = 2π n / (N_c - 1)` closing at `n = N_c - 1` (`X_init[0] = X_init[N_c - 1]`). -/
noncomputable def circularInitTraj (Nc : ℕ) (center : EuclideanSpace ℝ (Fin 2))
    (radius : ℝ) (n : Fin Nc) : EuclideanSpace ℝ (Fin 2) :=
  let angle := 2 * Real.pi * (n.1 : ℝ) / ((Nc - 1 : ℕ) : ℝ)
  center + radius • pos2D (Real.cos angle) (Real.sin angle)

lemma circularInitTraj_def (Nc : ℕ) (center : EuclideanSpace ℝ (Fin 2))
    (radius : ℝ) (n : Fin Nc) :
    circularInitTraj Nc center radius n =
      center + radius • pos2D (Real.cos (2 * Real.pi * (n.1 : ℝ) / ((Nc - 1 : ℕ) : ℝ)))
        (Real.sin (2 * Real.pi * (n.1 : ℝ) / ((Nc - 1 : ℕ) : ℝ))) := by
  dsimp [circularInitTraj]

/-- Loop closure `X_init[0] = X_init[N_c - 1]` of the initial circular trajectory for `N_c ≥ 2`. -/
theorem circularInitTraj_loop {Nc : ℕ} (hNc : 2 ≤ Nc) (center : EuclideanSpace ℝ (Fin 2))
    (radius : ℝ) :
    circularInitTraj Nc center radius ⟨0, by omega⟩ =
      circularInitTraj Nc center radius ⟨Nc - 1, by omega⟩ := by
  rw [circularInitTraj_def, circularInitTraj_def]
  have hDen : ((Nc - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / ((Nc - 1 : ℕ) : ℝ) = 0 := by simp
  have hEnd : 2 * Real.pi * ((Nc - 1 : ℕ) : ℝ) / ((Nc - 1 : ℕ) : ℝ) = 2 * Real.pi :=
    mul_div_cancel_right₀ (2 * Real.pi) hDen
  rw [h0, hEnd, Real.cos_zero, Real.sin_zero, Real.cos_two_pi, Real.sin_two_pi]

/-- Exact Euclidean chord step distance `‖X_init[n+1] - X_init[n]‖ = 2 r_trj sin(π / (N_c - 1))`
for `N_c ≥ 2` and `radius ≥ 0`. -/
theorem dist_circularInitTraj_succ {Nc : ℕ} (hNc : 2 ≤ Nc) (center : EuclideanSpace ℝ (Fin 2))
    {radius : ℝ} (hr : 0 ≤ radius) (n : Fin (Nc - 1)) :
    ‖circularInitTraj Nc center radius ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
      circularInitTraj Nc center radius ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩‖ =
      2 * radius * Real.sin (Real.pi / ((Nc - 1 : ℕ) : ℝ)) := by
  rw [circularInitTraj_def, circularInitTraj_def, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hr]
  set M : ℝ := ((Nc - 1 : ℕ) : ℝ)
  have hM : 0 < M := Nat.cast_pos.mpr (by omega)
  let α := 2 * Real.pi * ((n.1 + 1 : ℕ) : ℝ) / M
  let β := 2 * Real.pi * (n.1 : ℝ) / M
  have hDiff : α - β = 2 * (Real.pi / M) := by
    dsimp [α, β]; push_cast; field_simp [hM.ne']; ring
  have hNormSq : ‖pos2D (Real.cos α) (Real.sin α) - pos2D (Real.cos β) (Real.sin β)‖ ^ 2 =
      (2 * Real.sin (Real.pi / M)) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (pos2D (Real.cos α) (Real.sin α) 0 - pos2D (Real.cos β) (Real.sin β) 0) ^ 2 +
        (pos2D (Real.cos α) (Real.sin α) 1 - pos2D (Real.cos β) (Real.sin β) 1) ^ 2 =
      (2 * Real.sin (Real.pi / M)) ^ 2
    simp only [pos2D_apply_zero, pos2D_apply_one]
    have hId : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
        2 * (1 - (Real.cos α * Real.cos β + Real.sin α * Real.sin β)) := by
      have hc := Real.cos_sq_add_sin_sq α; have hs := Real.cos_sq_add_sin_sq β
      linear_combination hc + hs
    rw [hId, ← Real.cos_sub, hDiff, Real.cos_two_mul]
    have hs := Real.cos_sq_add_sin_sq (Real.pi / M)
    linear_combination -4 * hs
  have hOneLe : (1 : ℝ) ≤ M := by
    dsimp [M]; exact_mod_cast (show 1 ≤ Nc - 1 by omega)
  have hSin_nn : 0 ≤ Real.sin (Real.pi / M) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (div_le_self Real.pi_pos.le hOneLe)
  have hNormEq : ‖pos2D (Real.cos α) (Real.sin α) - pos2D (Real.cos β) (Real.sin β)‖ =
      2 * Real.sin (Real.pi / M) :=
    sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp hNormSq
  dsimp [α, β] at hNormEq; rw [hNormEq]; ring

/-- **Feasibility criterion for circular trajectory initialization (Section V-F,
`subsec:TrjIniti`)**: setting `z = h_max` and `X = circularInitTraj Nc c_trj (L_max / (2π))` yields
a valid closed communication trajectory (`IsValidCommTrajectory`) whenever `h_min ≤ h_max` and
`N_c * sin(π / (N_c - 1)) ≤ π` (which holds for `N_c = 2` and `N_c = 3`, and fails for every
`N_c ≥ 4`). -/
theorem circularInitTraj_isValidCommTrajectory {Nc : ℕ} (hNc : 2 ≤ Nc)
    {hMin hMax Tc vMax : ℝ} (hh : hMin ≤ hMax) (hTc : 0 ≤ Tc) (hv : 0 ≤ vMax)
    (center : EuclideanSpace ℝ (Fin 2))
    (hChord : (Nc : ℝ) * Real.sin (Real.pi / ((Nc - 1 : ℕ) : ℝ)) ≤ Real.pi) :
    IsValidCommTrajectory (by omega : 0 < Nc) hMin hMax (vMax * Tc / (Nc : ℝ))
      (circularInitTraj Nc center (circularInitRadius Tc vMax)) hMax := by
  rw [isValidCommTrajectory_def]
  refine ⟨hh, le_rfl, circularInitTraj_loop hNc center _, fun n ↦ ?_⟩
  have hr : 0 ≤ circularInitRadius Tc vMax := by
    rw [circularInitRadius_def]; positivity
  rw [dist_circularInitTraj_succ hNc center hr n, circularInitRadius_def]
  have hNcPos : (0 : ℝ) < Nc := Nat.cast_pos.mpr (by omega)
  have hPiPos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hEq : 2 * (Tc * vMax / (2 * Real.pi)) * Real.sin (Real.pi / ((Nc - 1 : ℕ) : ℝ)) =
      (vMax * Tc / (Nc : ℝ)) *
        (((Nc : ℝ) * Real.sin (Real.pi / ((Nc - 1 : ℕ) : ℝ))) / Real.pi) := by
    field_simp [hPiPos.ne', hNcPos.ne']
  rw [hEq]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hPiPos).mpr hChord)

private lemma sub_cube_div_six_lt_sin {x : ℝ} (hx : 0 < x) : x - x ^ 3 / 6 < Real.sin x := by
  let g : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_cos.sub (continuous_const.sub
        ((continuous_pow 2).div_const 2))).continuousOn
    · intro t ht
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      have hd : HasDerivAt g (t - Real.sin t) t := by
        have h1 := (Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 2)))
        exact h1.congr_deriv (by ring)
      rw [hd.deriv]; linarith [Real.sin_lt ht']
  let f : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6)
  have hf_mono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.sub
        ((continuous_pow 3).div_const 6))).continuousOn
    · intro t ht
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      have hd : HasDerivAt f (g t) t := by
        have h1 := (Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id' t).sub (((hasDerivAt_pow 3 t).div_const 6)))
        exact h1.congr_deriv (by dsimp [g]; ring)
      rw [hd.deriv]
      have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht'.le) ht'
      dsimp [g] at h0; simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, sub_zero, sub_self] at h0
      exact h0
  have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  dsimp [f] at h0
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0
  linarith

/-- **Failure of literal circular initialization for every `N_c ≥ 4` (Section V-F)**:
for all `N_c ≥ 4` and any `T_c, v_max > 0`, `(N_c) sin(π / (N_c - 1)) > π`, so the closed
`N_c`-point discretization of the circle of radius `r_trj = T_c v_max / (2π)` has step length
strictly exceeding `ρ_max = v_max T_c / N_c` and violates `IsValidCommTrajectory`. -/
theorem not_circularInitTraj_isValidCommTrajectory_of_four_le {Nc : ℕ} (hNc : 4 ≤ Nc)
    {hMin hMax Tc vMax : ℝ} (hTc : 0 < Tc) (hv : 0 < vMax)
    (center : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsValidCommTrajectory (by omega : 0 < Nc) hMin hMax (vMax * Tc / (Nc : ℝ))
        (circularInitTraj Nc center (circularInitRadius Tc vMax)) hMax := by
  intro hValid
  rw [isValidCommTrajectory_def] at hValid
  have hStep0 := hValid.2.2.2 ⟨0, by omega⟩
  have hr : 0 ≤ circularInitRadius Tc vMax := by rw [circularInitRadius_def]; positivity
  rw [dist_circularInitTraj_succ (by omega : 2 ≤ Nc) center hr ⟨0, by omega⟩,
    circularInitRadius_def] at hStep0
  set M : ℝ := ((Nc - 1 : ℕ) : ℝ)
  have hM3 : (3 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (show 3 ≤ Nc - 1 by omega)
  have hM_pos : 0 < M := by linarith
  have hNc_eq : (Nc : ℝ) = M + 1 := by
    dsimp [M]; exact_mod_cast (show Nc = Nc - 1 + 1 by omega)
  set x : ℝ := Real.pi / M
  have hx_pos : 0 < x := div_pos Real.pi_pos hM_pos
  have hsin : x - x ^ 3 / 6 < Real.sin x := sub_cube_div_six_lt_sin hx_pos
  have hpi_sq : Real.pi ^ 2 < 10 := by
    have hp := Real.pi_lt_d2; have h0 := Real.pi_pos; nlinarith
  have hquad : Real.pi ^ 2 * (M + 1) < 6 * M ^ 2 := by nlinarith
  have hchord_gt : Real.pi < (Nc : ℝ) * Real.sin x := by
    rw [hNc_eq]
    have h1 : (M + 1) * (x - x ^ 3 / 6) < (M + 1) * Real.sin x :=
      mul_lt_mul_of_pos_left hsin (by linarith)
    have h2 : Real.pi ≤ (M + 1) * (x - x ^ 3 / 6) := by
      have hid : (M + 1) * (x - x ^ 3 / 6) - Real.pi =
          Real.pi * (6 * M ^ 2 - Real.pi ^ 2 * (M + 1)) / (6 * M ^ 3) := by
        dsimp [x]; field_simp [hM_pos.ne']; ring
      have hpos : 0 < Real.pi * (6 * M ^ 2 - Real.pi ^ 2 * (M + 1)) / (6 * M ^ 3) :=
        div_pos (mul_pos Real.pi_pos (by linarith)) (by positivity)
      linarith
    linarith
  have hNc_pos : (0 : ℝ) < Nc := Nat.cast_pos.mpr (by omega)
  have hPi_pos : 0 < Real.pi := Real.pi_pos
  have hEq : 2 * (Tc * vMax / (2 * Real.pi)) * Real.sin x =
      (vMax * Tc / (Nc : ℝ)) * (((Nc : ℝ) * Real.sin x) / Real.pi) := by
    field_simp [hPi_pos.ne', hNc_pos.ne']
  have hGt : vMax * Tc / (Nc : ℝ) < 2 * (Tc * vMax / (2 * Real.pi)) * Real.sin x := by
    rw [hEq]
    exact lt_mul_of_one_lt_right (by positivity) ((one_lt_div hPi_pos).mpr hchord_gt)
  dsimp [x, M] at hGt
  linarith

/-- Discretization counterexample at `N_c = 4` (special case of
`not_circularInitTraj_isValidCommTrajectory_of_four_le`). -/
theorem not_circularInitTraj_isValidCommTrajectory_four {hMin hMax Tc vMax : ℝ}
    (hTc : 0 < Tc) (hv : 0 < vMax) (center : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsValidCommTrajectory (by norm_num : 0 < 4) hMin hMax (vMax * Tc / 4)
        (circularInitTraj 4 center (circularInitRadius Tc vMax)) hMax := by
  simpa using not_circularInitTraj_isValidCommTrajectory_of_four_le (by norm_num : 4 ≤ 4)
    (hMin := hMin) (hMax := hMax) hTc hv center

/-- **Repaired circular trajectory initialization for every `N_c ≥ 2` (Section V-F)**:
scaling the circle radius by `(N_c - 1) / N_c` guarantees `2 r_scaled sin(π / (N_c - 1)) ≤ ρ_max`
and hence `IsValidCommTrajectory` for every discretization `N_c ≥ 2`. -/
theorem scaledCircularInitTraj_isValidCommTrajectory {Nc : ℕ} (hNc : 2 ≤ Nc)
    {hMin hMax Tc vMax : ℝ} (hh : hMin ≤ hMax) (hTc : 0 ≤ Tc) (hv : 0 ≤ vMax)
    (center : EuclideanSpace ℝ (Fin 2)) :
    IsValidCommTrajectory (by omega : 0 < Nc) hMin hMax (vMax * Tc / (Nc : ℝ))
      (circularInitTraj Nc center (scaledCircularInitRadius Nc Tc vMax)) hMax := by
  rw [isValidCommTrajectory_def]
  refine ⟨hh, le_rfl, circularInitTraj_loop hNc center _, fun n ↦ ?_⟩
  have hr : 0 ≤ scaledCircularInitRadius Nc Tc vMax := by
    rw [scaledCircularInitRadius_def, circularInitRadius_def]; positivity
  rw [dist_circularInitTraj_succ hNc center hr n, scaledCircularInitRadius_def,
    circularInitRadius_def]
  have hM_pos : (0 : ℝ) < ((Nc - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNc_pos : (0 : ℝ) < Nc := Nat.cast_pos.mpr (by omega)
  have hPi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_le : Real.sin (Real.pi / ((Nc - 1 : ℕ) : ℝ)) ≤ Real.pi / ((Nc - 1 : ℕ) : ℝ) :=
    (Real.sin_lt (div_pos hPi_pos hM_pos)).le
  have hfac_nn : 0 ≤ 2 * ((((Nc - 1 : ℕ) : ℝ) / (Nc : ℝ)) * (Tc * vMax / (2 * Real.pi))) := by
    positivity
  calc 2 * ((((Nc - 1 : ℕ) : ℝ) / (Nc : ℝ)) * (Tc * vMax / (2 * Real.pi))) *
        Real.sin (Real.pi / ((Nc - 1 : ℕ) : ℝ))
      ≤ 2 * ((((Nc - 1 : ℕ) : ℝ) / (Nc : ℝ)) * (Tc * vMax / (2 * Real.pi))) *
        (Real.pi / ((Nc - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hsin_le hfac_nn
    _ = vMax * Tc / (Nc : ℝ) := by field_simp [hM_pos.ne', hNc_pos.ne', hPi_pos.ne']

end Papers.arxiv_1806_05165
