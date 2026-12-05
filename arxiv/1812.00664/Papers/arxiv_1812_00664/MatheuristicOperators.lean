module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Felberbauer, Walter Gutjahr, Karl
   Doerner, "Stochastic project management: Multiple projects with multi-skilled human
   resources", arXiv:1812.00664, https://arxiv.org/abs/1812.00664, DOI:
   https://doi.org/10.1007/s10951-018-0592-y. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00664.StaffingSubproblem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Matheuristic Capacity Profiles, Bidirectional Schedule Repair, and `k`-Move Neighborhoods

This module formalizes the stochastic and deterministic capacity-profile decompositions,
bidirectional schedule feasibility restoration (`RepairSolution()`), and local-search `k`-move
neighborhood operators in Section 3.4.2 and Algorithm 3 (`MH`) of Felberbauer, Gutjahr, and
Doerner (`arXiv:1812.00664v1`):

1. **Period external cost breakdown, stochastic expected capacity profile, and bottleneck sorting**:
   deterministic period external cost `periodExternalCost` and activity contribution
   `activityPeriodExternalCost`, stochastic expected period cost `expectedPeriodExternalCost` and
   expected activity contribution `expectedActivityPeriodExternalCost` (with summation identities to
   `expectedExternalCost` and `periodRecourse`, plus `Measure.dirac` specialization), bottleneck
   period selection `bottleneckPeriod`, and descending cost sorting `sortedBottleneckActivities` via
   `List.mergeSort`.
2. **Bidirectional `RepairSolution()`, contiguous `k`-moves, and `kNeighborhood`**:
   forward successor clamping (`repairProjectRow`, `repairSchedule`) for forward shifts (`0 ≤ δ`)
   and backward predecessor clamping (`repairProjectRowBackward`, `repairScheduleBackward`) for
   backward shifts (`δ < 0`), proving universal feasibility restoration and idempotence for both
   directions, directional move-effectiveness (`applyKMoveSlice_selected_forward`,
   `applyKMoveSlice_selected_backward`), worked-example backward moves (`![3, 4, 5] ↦ ![2, 3, 4]`
   and `![2, 3, 5] ↦ ![1, 2, 5]`), and `kNeighborhood`.

## Main declarations

* `Papers.arxiv_1812_00664.periodExternalCost`,
  `Papers.arxiv_1812_00664.activityPeriodExternalCost`,
  `Papers.arxiv_1812_00664.expectedPeriodExternalCost`,
  `Papers.arxiv_1812_00664.sum_expectedPeriodExternalCost_eq_expectedExternalCost`,
  `Papers.arxiv_1812_00664.expectedPeriodExternalCost_eq_sum_periodRecourse`,
  `Papers.arxiv_1812_00664.expectedActivityPeriodExternalCost`,
  `Papers.arxiv_1812_00664.sum_expectedActivityPeriodExternalCost_eq_expectedPeriodExternalCost`,
  `Papers.arxiv_1812_00664.bottleneckPeriod`,
  `Papers.arxiv_1812_00664.sortedBottleneckActivities`: deterministic and stochastic period
  capacity cost profiles and sorted bottleneck activity list.
* `Papers.arxiv_1812_00664.repairProjectRow`,
  `Papers.arxiv_1812_00664.repairSchedule`,
  `Papers.arxiv_1812_00664.repairProjectRowBackward`,
  `Papers.arxiv_1812_00664.repairScheduleBackward`,
  `Papers.arxiv_1812_00664.isFeasibleScheduleMatrix_repairScheduleBackward`,
  `Papers.arxiv_1812_00664.repairScheduleBackward_eq_self`,
  `Papers.arxiv_1812_00664.applyKMoveSlice`,
  `Papers.arxiv_1812_00664.applyKMove`,
  `Papers.arxiv_1812_00664.applyKMoveSlice_selected_forward`,
  `Papers.arxiv_1812_00664.applyKMoveSlice_selected_backward`,
  `Papers.arxiv_1812_00664.workedScheduleExample_backward_move`,
  `Papers.arxiv_1812_00664.kNeighborhood`,
  `Papers.arxiv_1812_00664.isFeasibleScheduleMatrix_of_mem_kNeighborhood`: bidirectional
  feasibility repair, local `k`-moves, move-effectiveness, and `k`-neighborhoods.

## Source correspondence

* Section 3.4.2 and Algorithm 3 (`MH`): `periodExternalCost`, `activityPeriodExternalCost`,
  `expectedPeriodExternalCost`, `expectedActivityPeriodExternalCost`, `bottleneckPeriod`,
  `scheduledActivitiesInPeriod`, `sortedBottleneckActivities`, `repairProjectRow`,
  `repairSchedule`, `repairProjectRowBackward`, `repairScheduleBackward`, `applyKMove`,
  `applyKMoveSlice`, `kNeighborhood`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_1812_00664

/-! ### Period external cost profile and bottleneck activity sorting -/

section BottleneckProfile

/-- Period external outsourcing cost in period `t` for realization `d`, binary schedule `z`,
and staffing plan `x`, summing over projects active in period `t` (`t ∈ [ES_p, LF_p]`). -/
def periodExternalCost (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) : ℝ :=
  ∑ p : Fin inst.numProjects,
    if t ∈ inst.projectHorizon p then
      ∑ s : Fin inst.numSkills,
        inst.externalCost s * ProbabilityTheory.callPayoff
          (∑ k ∈ inst.capableResources s, x p t s k)
          (∑ q ∈ inst.eligibleActivities p t, d p s q * z p q t)
    else 0

lemma periodExternalCost_def (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    periodExternalCost inst d z x t =
      ∑ p : Fin inst.numProjects,
        if t ∈ inst.projectHorizon p then
          ∑ s : Fin inst.numSkills,
            inst.externalCost s * ProbabilityTheory.callPayoff
              (∑ k ∈ inst.capableResources s, x p t s k)
              (∑ q ∈ inst.eligibleActivities p t, d p s q * z p q t)
        else 0 := rfl

/-- Nonnegativity of `periodExternalCost` under `IsWellFormedInstance`. -/
theorem periodExternalCost_nonneg {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (d : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    0 ≤ periodExternalCost inst d z x t := by
  rw [periodExternalCost_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · refine Finset.sum_nonneg fun s _ ↦ ?_
    exact mul_nonneg (h.externalCost_nonneg s) (ProbabilityTheory.callPayoff_nonneg _ _)
  · exact le_rfl

/-- Summing `periodExternalCost` over `t ∈ {1, ..., T}` equals `scenarioExternalCost`. -/
theorem sum_periodExternalCost_eq_scenarioExternalCost
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (d : DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) :
    ∑ t ∈ Finset.Icc 1 inst.horizon, periodExternalCost inst d z x t =
      scenarioExternalCost inst d z x := by
  simp_rw [periodExternalCost_def]
  rw [Finset.sum_comm, scenarioExternalCost_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun t _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun ht ↦ inst.projectHorizon_subset_horizon h p ht

/-- External cost contribution of activity `(p, q)` in period `t` under realization `d`, schedule
matrix `Z`, and staffing plan `x` (`0` when `Z_{pq} ≠ t`). -/
def activityPeriodExternalCost (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) : ℝ :=
  if Z p q = t then
    ∑ s : Fin inst.numSkills,
      inst.externalCost s * ProbabilityTheory.callPayoff
        (∑ k ∈ inst.capableResources s, x p t s k)
        (d p s q)
  else 0

lemma activityPeriodExternalCost_def (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    activityPeriodExternalCost inst d Z x p q t =
      if Z p q = t then
        ∑ s : Fin inst.numSkills,
          inst.externalCost s * ProbabilityTheory.callPayoff
            (∑ k ∈ inst.capableResources s, x p t s k)
            (d p s q)
      else 0 := rfl

@[simp, grind =]
lemma activityPeriodExternalCost_of_eq (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) {t : ℕ} (ht : Z p q = t) :
    activityPeriodExternalCost inst d Z x p q t =
      ∑ s : Fin inst.numSkills,
        inst.externalCost s * ProbabilityTheory.callPayoff
          (∑ k ∈ inst.capableResources s, x p t s k)
          (d p s q) := by
  rw [activityPeriodExternalCost_def, ite_eq_left ht]

@[simp, grind =]
lemma activityPeriodExternalCost_of_ne (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) {t : ℕ} (ht : Z p q ≠ t) :
    activityPeriodExternalCost inst d Z x p q t = 0 := by
  rw [activityPeriodExternalCost_def, ite_eq_right ht]

private lemma sum_project_activityPeriodExternalCost_eq
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst} {x : StaffingVec inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (hx : inst.IsFeasibleStaffing x)
    (d : DemandArray inst) (p : Fin inst.numProjects) (t : ℕ) :
    ∑ q : Fin (inst.duration p), activityPeriodExternalCost inst d Z x p q t =
      if t ∈ inst.projectHorizon p then
        ∑ s : Fin inst.numSkills,
          inst.externalCost s * ProbabilityTheory.callPayoff
            (∑ k ∈ inst.capableResources s, x p t s k)
            (∑ q ∈ inst.eligibleActivities p t,
              d p s q * scheduleVecOfMatrix inst Z p q t)
      else 0 := by
  by_cases hex : ∃ q : Fin (inst.duration p), Z p q = t
  · rcases hex with ⟨q₀, hq₀⟩
    have hinj : Function.Injective (Z p) := (strictMono_scheduleMatrix hZ p).injective
    have hlhs : ∑ q : Fin (inst.duration p), activityPeriodExternalCost inst d Z x p q t =
        ∑ s : Fin inst.numSkills,
          inst.externalCost s * ProbabilityTheory.callPayoff
            (∑ k ∈ inst.capableResources s, x p t s k)
            (d p s q₀) := by
      rw [Finset.sum_eq_single q₀]
      · exact activityPeriodExternalCost_of_eq inst d Z x p q₀ hq₀
      · intro q _ hne
        exact activityPeriodExternalCost_of_ne inst d Z x p q
          (fun hZeq ↦ hne (hinj (hZeq.trans hq₀.symm)))
      · intro hnot
        exact absurd (Finset.mem_univ q₀) hnot
    have hhor : t ∈ inst.projectHorizon p := hq₀ ▸ hZ.mem_projectHorizon p q₀
    have helig : q₀ ∈ inst.eligibleActivities p t :=
      (inst.mem_eligibleActivities_iff p t q₀).mpr (hq₀ ▸ hZ.mem_activityWindow p q₀)
    rw [hlhs, ite_eq_left hhor]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 2
    rw [Finset.sum_eq_single q₀]
    · simp [scheduleVecOfMatrix_apply, hq₀]
    · intro q _ hne
      have hZne : t ≠ Z p q := fun hteq ↦ hne (hinj (hteq.symm.trans hq₀.symm))
      simp [scheduleVecOfMatrix_apply, hZne]
    · intro hnot
      exact absurd helig hnot
  · push Not at hex
    have hlhs : ∑ q : Fin (inst.duration p), activityPeriodExternalCost inst d Z x p q t = 0 :=
      Finset.sum_eq_zero fun q _ ↦ activityPeriodExternalCost_of_ne inst d Z x p q (hex q)
    rw [hlhs]
    split_ifs
    · refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
      have hdem : ∑ q ∈ inst.eligibleActivities p t,
          d p s q * scheduleVecOfMatrix inst Z p q t = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          simp [scheduleVecOfMatrix_apply, Ne.symm (hex q)]
      rw [hdem, ProbabilityTheory.callPayoff_apply]
      have hcap : 0 ≤ ∑ k ∈ inst.capableResources s, x p t s k :=
        Finset.sum_nonneg fun k _ ↦ hx.nonneg p t s k
      rw [max_eq_right (by linarith), mul_zero]
    · rfl

/-- Summing `activityPeriodExternalCost` over all activities `(p, q)` equals
`periodExternalCost` for the corresponding binary schedule `scheduleVecOfMatrix inst Z`. -/
theorem sum_activityPeriodExternalCost_eq_periodExternalCost
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst} {x : StaffingVec inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (hx : inst.IsFeasibleStaffing x)
    (d : DemandArray inst) (t : ℕ) :
    ∑ p : Fin inst.numProjects, ∑ q : Fin (inst.duration p),
      activityPeriodExternalCost inst d Z x p q t =
      periodExternalCost inst d (scheduleVecOfMatrix inst Z) x t := by
  rw [periodExternalCost_def]
  exact Finset.sum_congr rfl fun p _ ↦ sum_project_activityPeriodExternalCost_eq hZ hx d p t

/-- Stochastic expected external outsourcing cost in period `t` under probability/measure `μ` and
random demand `demand`, forming the stochastic capacity profile of schedule `z` and staffing `x`.
-/
noncomputable def expectedPeriodExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) : ℝ :=
  ∫ ω, periodExternalCost inst (demand ω) z x t ∂μ

lemma expectedPeriodExternalCost_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    expectedPeriodExternalCost inst μ demand z x t =
      ∫ ω, periodExternalCost inst (demand ω) z x t ∂μ := rfl

/-- Nonnegativity of `expectedPeriodExternalCost` under `IsWellFormedInstance`. -/
theorem expectedPeriodExternalCost_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    0 ≤ expectedPeriodExternalCost inst μ demand z x t := by
  rw [expectedPeriodExternalCost_def]
  exact integral_nonneg fun ω ↦ periodExternalCost_nonneg h (demand ω) z x t

/-- Under a Dirac point-mass measure `Measure.dirac d`, `expectedPeriodExternalCost` specializes to
the deterministic `periodExternalCost`. -/
@[simp]
theorem expectedPeriodExternalCost_dirac (inst : ProjectSchedulingInstance)
    (d : DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    expectedPeriodExternalCost inst (Measure.dirac d) id z x t =
      periodExternalCost inst d z x t := by
  rw [expectedPeriodExternalCost_def, integral_dirac]
  rfl

private lemma integrable_periodExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    Integrable (fun ω ↦ periodExternalCost inst (demand ω) z x t) μ := by
  simp_rw [periodExternalCost_def]
  refine integrable_finsetSum Finset.univ fun p _ ↦ ?_
  split_ifs
  · refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
    exact (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
      (inst.externalCost s)
  · exact integrable_zero _ _ _

/-- Summing `expectedPeriodExternalCost` over `t ∈ {1, ..., T}` equals `expectedExternalCost`. -/
theorem sum_expectedPeriodExternalCost_eq_expectedExternalCost {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    ∑ t ∈ Finset.Icc 1 inst.horizon, expectedPeriodExternalCost inst μ demand z x t =
      expectedExternalCost inst μ demand z x := by
  simp_rw [expectedPeriodExternalCost_def]
  rw [← integral_finsetSum (Finset.Icc 1 inst.horizon) fun t _ ↦
    integrable_periodExternalCost inst μ demand hint z x t, expectedExternalCost_def]
  exact integral_congr_ae (ae_of_all μ fun ω ↦
    sum_periodExternalCost_eq_scenarioExternalCost h (demand ω) z x)

/-- Representation of `expectedPeriodExternalCost` in terms of `periodRecourse` `φ_{pst}` across
projects active in period `t`. -/
theorem expectedPeriodExternalCost_eq_sum_periodRecourse {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) (t : ℕ) :
    expectedPeriodExternalCost inst μ demand z x t =
      ∑ p : Fin inst.numProjects,
        if t ∈ inst.projectHorizon p then
          ∑ s : Fin inst.numSkills,
            inst.externalCost s * periodRecourse μ
              (scheduledPeriodDemand inst demand z p s t)
              (∑ k ∈ inst.capableResources s, x p t s k)
        else 0 := by
  rw [expectedPeriodExternalCost_def]
  simp_rw [periodExternalCost_def]
  rw [integral_finsetSum Finset.univ fun p _ ↦ by
    split_ifs
    · exact integrable_finsetSum Finset.univ fun s _ ↦
        (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
          (inst.externalCost s)
    · exact integrable_zero _ _ _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs
  · rw [integral_finsetSum Finset.univ fun s _ ↦
      (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
        (inst.externalCost s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_const_mul]
    have hmeas := (integrable_scheduledPeriodDemand inst μ demand hint z p s t).aemeasurable
    simp_rw [← scheduledPeriodDemand_apply]
    rw [← periodRecourse_eq_integral μ hmeas (∑ k ∈ inst.capableResources s, x p t s k)]
  · exact integral_zero Ω ℝ

/-- Expected external cost contribution of activity `(p, q)` in period `t` under `μ`, `demand`,
schedule matrix `Z`, and staffing `x`. -/
noncomputable def expectedActivityPeriodExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) : ℝ :=
  ∫ ω, activityPeriodExternalCost inst (demand ω) Z x p q t ∂μ

lemma expectedActivityPeriodExternalCost_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    expectedActivityPeriodExternalCost inst μ demand Z x p q t =
      ∫ ω, activityPeriodExternalCost inst (demand ω) Z x p q t ∂μ := rfl

@[simp, grind =]
lemma expectedActivityPeriodExternalCost_of_ne {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) {t : ℕ} (ht : Z p q ≠ t) :
    expectedActivityPeriodExternalCost inst μ demand Z x p q t = 0 := by
  simp [expectedActivityPeriodExternalCost_def, ht]

/-- Under a Dirac point-mass measure `Measure.dirac d`, `expectedActivityPeriodExternalCost`
specializes to `activityPeriodExternalCost`. -/
@[simp]
theorem expectedActivityPeriodExternalCost_dirac (inst : ProjectSchedulingInstance)
    (d : DemandArray inst) (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    expectedActivityPeriodExternalCost inst (Measure.dirac d) id Z x p q t =
      activityPeriodExternalCost inst d Z x p q t := by
  rw [expectedActivityPeriodExternalCost_def, integral_dirac]
  rfl

private lemma integrable_activityPeriodExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    Integrable (fun ω ↦ activityPeriodExternalCost inst (demand ω) Z x p q t) μ := by
  by_cases ht : Z p q = t
  · simp_rw [activityPeriodExternalCost_of_eq inst _ Z x p q ht]
    refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
    set cap : ℝ := ∑ k ∈ inst.capableResources s, x p t s k
    have hlip := ProbabilityTheory.lipschitzWith_one_callPayoff_right cap
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ProbabilityTheory.callPayoff cap (demand ω p s q)) μ :=
      hlip.continuous.comp_aestronglyMeasurable (hint p s q).aestronglyMeasurable
    have hcp : Integrable (fun ω ↦ ProbabilityTheory.callPayoff cap (demand ω p s q)) μ := by
      refine ((integrable_const |cap|).add (hint p s q).norm).mono' hmeas (ae_of_all μ fun ω ↦ ?_)
      change ‖ProbabilityTheory.callPayoff cap (demand ω p s q)‖ ≤ |cap| + ‖demand ω p s q‖
      rw [Real.norm_eq_abs, ProbabilityTheory.callPayoff_apply, Real.norm_eq_abs]
      rcases le_total (demand ω p s q) cap with hle | hge
      · rw [max_eq_right (sub_nonpos.mpr hle), abs_zero]; positivity
      · rw [max_eq_left (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hge)]
        linarith [le_abs_self (demand ω p s q), neg_le_abs cap]
    exact hcp.const_mul (inst.externalCost s)
  · simp_rw [activityPeriodExternalCost_of_ne inst _ Z x p q ht]
    exact integrable_zero _ _ _

/-- Summing `expectedActivityPeriodExternalCost` over all activities `(p, q)` equals
`expectedPeriodExternalCost` for `scheduleVecOfMatrix inst Z`. -/
theorem sum_expectedActivityPeriodExternalCost_eq_expectedPeriodExternalCost
    {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst} {x : StaffingVec inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (hx : inst.IsFeasibleStaffing x)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (t : ℕ) :
    ∑ p : Fin inst.numProjects, ∑ q : Fin (inst.duration p),
      expectedActivityPeriodExternalCost inst μ demand Z x p q t =
      expectedPeriodExternalCost inst μ demand (scheduleVecOfMatrix inst Z) x t := by
  simp_rw [expectedActivityPeriodExternalCost_def]
  have hrow : ∀ p : Fin inst.numProjects,
      ∑ q : Fin (inst.duration p), ∫ ω, activityPeriodExternalCost inst (demand ω) Z x p q t ∂μ =
      ∫ ω, ∑ q : Fin (inst.duration p), activityPeriodExternalCost inst (demand ω) Z x p q t ∂μ :=
    fun p ↦ (integral_finsetSum Finset.univ fun q _ ↦
      integrable_activityPeriodExternalCost inst μ demand hint Z x p q t).symm
  simp_rw [hrow]
  rw [← integral_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦
      integrable_activityPeriodExternalCost inst μ demand hint Z x p q t,
    expectedPeriodExternalCost_def]
  exact integral_congr_ae (ae_of_all μ fun ω ↦
    sum_activityPeriodExternalCost_eq_periodExternalCost hZ hx (demand ω) t)

/-- Period `t* ∈ {1, ..., T}` maximizing `expectedPeriodExternalCost inst μ demand z x t` when
`0 < T`. -/
noncomputable def bottleneckPeriod {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) : ℕ :=
  Classical.choose
    (Finset.exists_max_image (Finset.Icc 1 inst.horizon)
      (expectedPeriodExternalCost inst μ demand z x) (Finset.nonempty_Icc.mpr hT))

lemma bottleneckPeriod_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) :
    bottleneckPeriod inst μ demand z x hT =
      Classical.choose
        (Finset.exists_max_image (Finset.Icc 1 inst.horizon)
          (expectedPeriodExternalCost inst μ demand z x) (Finset.nonempty_Icc.mpr hT)) := rfl

/-- The bottleneck period belongs to `{1, ..., T}`. -/
theorem bottleneckPeriod_mem {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) :
    bottleneckPeriod inst μ demand z x hT ∈ Finset.Icc 1 inst.horizon :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.Icc 1 inst.horizon)
      (expectedPeriodExternalCost inst μ demand z x) (Finset.nonempty_Icc.mpr hT))).1

/-- Every period `t ∈ {1, ..., T}` has expected external cost at most that of `bottleneckPeriod`. -/
theorem expectedPeriodExternalCost_le_bottleneckPeriod {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst)
    (hT : 0 < inst.horizon) {t : ℕ} (ht : t ∈ Finset.Icc 1 inst.horizon) :
    expectedPeriodExternalCost inst μ demand z x t ≤
      expectedPeriodExternalCost inst μ demand z x
        (bottleneckPeriod inst μ demand z x hT) :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.Icc 1 inst.horizon)
      (expectedPeriodExternalCost inst μ demand z x) (Finset.nonempty_Icc.mpr hT))).2 t ht

/-- Uniqueness characterization of `bottleneckPeriod` when `t₀ ∈ {1, ..., T}` strictly dominates all
other periods in expected external cost. -/
theorem bottleneckPeriod_eq_of_strict_max {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    {t₀ : ℕ} (ht₀ : t₀ ∈ Finset.Icc 1 inst.horizon)
    (hstrict : ∀ t ∈ Finset.Icc 1 inst.horizon, t ≠ t₀ →
      expectedPeriodExternalCost inst μ demand z x t <
        expectedPeriodExternalCost inst μ demand z x t₀) :
    bottleneckPeriod inst μ demand z x hT = t₀ := by
  by_contra hne
  have hmem := bottleneckPeriod_mem inst μ demand z x hT
  have hlt := hstrict _ hmem hne
  have hle := expectedPeriodExternalCost_le_bottleneckPeriod inst μ demand z x hT ht₀
  linarith

/-- Canonical enumeration of all project-activity pairs `(p, q)` in `inst`. -/
def allActivities (inst : ProjectSchedulingInstance) :
    List ((p : Fin inst.numProjects) × Fin (inst.duration p)) :=
  (List.finRange inst.numProjects).flatMap fun p ↦
    (List.finRange (inst.duration p)).map fun q ↦ ⟨p, q⟩

lemma allActivities_def (inst : ProjectSchedulingInstance) :
    allActivities inst =
      (List.finRange inst.numProjects).flatMap fun p ↦
        (List.finRange (inst.duration p)).map fun q ↦ ⟨p, q⟩ := rfl

lemma mem_allActivities (inst : ProjectSchedulingInstance)
    (a : (p : Fin inst.numProjects) × Fin (inst.duration p)) :
    a ∈ allActivities inst := by
  rcases a with ⟨p, q⟩
  rw [allActivities_def, List.mem_flatMap]
  exact ⟨p, List.mem_finRange p, List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩⟩

lemma nodup_allActivities (inst : ProjectSchedulingInstance) :
    (allActivities inst).Nodup := by
  rw [allActivities_def, List.nodup_flatMap]
  refine ⟨fun p _ ↦ (List.nodup_finRange (inst.duration p)).map ?_, ?_⟩
  · intro q₁ q₂ h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · refine (List.nodup_finRange inst.numProjects).imp fun {p₁ p₂} hne a ha₁ ha₂ ↦ ?_
    rcases List.mem_map.mp ha₁ with ⟨q₁, _, rfl⟩
    rcases List.mem_map.mp ha₂ with ⟨q₂, _, h⟩
    exact hne (Sigma.mk.inj_iff.mp h).1.symm

/-- List of activities `(p, q)` executed in period `t` under schedule matrix `Z`. -/
def scheduledActivitiesInPeriod (inst : ProjectSchedulingInstance)
    (Z : ScheduleMatrix inst) (t : ℕ) :
    List ((p : Fin inst.numProjects) × Fin (inst.duration p)) :=
  (allActivities inst).filter fun a ↦ decide (Z a.1 a.2 = t)

lemma scheduledActivitiesInPeriod_def (inst : ProjectSchedulingInstance)
    (Z : ScheduleMatrix inst) (t : ℕ) :
    scheduledActivitiesInPeriod inst Z t =
      (allActivities inst).filter fun a ↦ decide (Z a.1 a.2 = t) := rfl

@[simp, grind =]
lemma mem_scheduledActivitiesInPeriod_iff (inst : ProjectSchedulingInstance)
    (Z : ScheduleMatrix inst) (t : ℕ)
    (a : (p : Fin inst.numProjects) × Fin (inst.duration p)) :
    a ∈ scheduledActivitiesInPeriod inst Z t ↔ Z a.1 a.2 = t := by
  rw [scheduledActivitiesInPeriod_def, List.mem_filter]
  simp [mem_allActivities]

lemma nodup_scheduledActivitiesInPeriod (inst : ProjectSchedulingInstance)
    (Z : ScheduleMatrix inst) (t : ℕ) :
    (scheduledActivitiesInPeriod inst Z t).Nodup := by
  rw [scheduledActivitiesInPeriod_def]
  exact (nodup_allActivities inst).filter _

/-- Bottleneck-period activities sorted in descending order of
`expectedActivityPeriodExternalCost` using `List.mergeSort`. -/
noncomputable def sortedBottleneckActivities {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) :
    List ((p : Fin inst.numProjects) × Fin (inst.duration p)) :=
  let tStar := bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT
  (scheduledActivitiesInPeriod inst Z tStar).mergeSort fun a b ↦
    decide (expectedActivityPeriodExternalCost inst μ demand Z x b.1 b.2 tStar ≤
      expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2 tStar)

lemma sortedBottleneckActivities_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) :
    sortedBottleneckActivities inst μ demand Z x hT =
      let tStar := bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT
      (scheduledActivitiesInPeriod inst Z tStar).mergeSort fun a b ↦
        decide (expectedActivityPeriodExternalCost inst μ demand Z x b.1 b.2 tStar ≤
          expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2 tStar) := rfl

/-- `sortedBottleneckActivities` is a permutation of `scheduledActivitiesInPeriod` at the
bottleneck period. -/
theorem sortedBottleneckActivities_perm {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) :
    (sortedBottleneckActivities inst μ demand Z x hT).Perm
      (scheduledActivitiesInPeriod inst Z
        (bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT)) := by
  rw [sortedBottleneckActivities_def]
  exact List.mergeSort_perm _ _

/-- `sortedBottleneckActivities` is sorted in descending order of
`expectedActivityPeriodExternalCost`. -/
theorem sortedBottleneckActivities_pairwise {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) :
    List.Pairwise
      (fun a b ↦
        expectedActivityPeriodExternalCost inst μ demand Z x b.1 b.2
          (bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT) ≤
        expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2
          (bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT))
      (sortedBottleneckActivities inst μ demand Z x hT) := by
  rw [sortedBottleneckActivities_def]
  set tStar := bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT
  have hpw := List.pairwise_mergeSort
    (le := fun a b : (p : Fin inst.numProjects) × Fin (inst.duration p) ↦
      decide (expectedActivityPeriodExternalCost inst μ demand Z x b.1 b.2 tStar ≤
        expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2 tStar))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hbc.trans hab)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _)
    (scheduledActivitiesInPeriod inst Z tStar)
  exact hpw.imp fun h ↦ decide_eq_true_eq.mp h

/-- Summing `expectedActivityPeriodExternalCost` over `scheduledActivitiesInPeriod` recovers
`expectedPeriodExternalCost`. -/
theorem sum_map_scheduledActivitiesInPeriod_eq {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst} {x : StaffingVec inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (hx : inst.IsFeasibleStaffing x)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (t : ℕ) :
    ((scheduledActivitiesInPeriod inst Z t).map
      fun a ↦ expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2 t).sum =
      expectedPeriodExternalCost inst μ demand (scheduleVecOfMatrix inst Z) x t := by
  let f : (p : Fin inst.numProjects) × Fin (inst.duration p) → ℝ :=
    fun a ↦ expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2 t
  have hfilt : ((scheduledActivitiesInPeriod inst Z t).map f).sum =
      ((allActivities inst).map f).sum := by
    rw [scheduledActivitiesInPeriod_def]
    induction allActivities inst with
    | nil => rfl
    | cons a tl ih =>
      rw [List.filter_cons]
      by_cases ha : Z a.1 a.2 = t
      · simp [ha, ih]
      · have hfa : f a = 0 :=
          expectedActivityPeriodExternalCost_of_ne inst μ demand Z x a.1 a.2 ha
        simp [ha, hfa, ih]
  have hflat : ∀ (l : List (Fin inst.numProjects))
      (g : Fin inst.numProjects → List ℝ),
      (l.flatMap g).sum = (l.map fun p ↦ (g p).sum).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons p tl ih => simp [ih]
  rw [hfilt, allActivities_def, List.map_flatMap, hflat]
  simp only [List.map_map, Function.comp_def, ← Fin.sum_univ_def]
  exact sum_expectedActivityPeriodExternalCost_eq_expectedPeriodExternalCost hZ hx μ demand hint t

/-- Summing `expectedActivityPeriodExternalCost` over `sortedBottleneckActivities` recovers the
bottleneck period expected external cost. -/
theorem sum_map_sortedBottleneckActivities_eq {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst} {x : StaffingVec inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (hx : inst.IsFeasibleStaffing x)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (hT : 0 < inst.horizon) :
    let tStar := bottleneckPeriod inst μ demand (scheduleVecOfMatrix inst Z) x hT
    ((sortedBottleneckActivities inst μ demand Z x hT).map
      fun a ↦ expectedActivityPeriodExternalCost inst μ demand Z x a.1 a.2 tStar).sum =
      expectedPeriodExternalCost inst μ demand (scheduleVecOfMatrix inst Z) x tStar := by
  intro tStar
  rw [((sortedBottleneckActivities_perm inst μ demand Z x hT).map _).sum_eq]
  exact sum_map_scheduledActivitiesInPeriod_eq hZ hx μ demand hint tStar

end BottleneckProfile

/-! ### Bidirectional schedule repair (`RepairSolution()`) and local `k`-move operator -/

section RepairAndKMove

/-- Recursive forward successor-clamping helper for `repairProjectRow`. -/
def repairRowAux (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) : (q : ℕ) → q < inst.duration p → ℕ
  | 0, h0 =>
    max (inst.earliestActivityStart p ⟨0, h0⟩)
      (min (row ⟨0, h0⟩) (inst.latestActivityStart p ⟨0, h0⟩))
  | q + 1, hq =>
    let prev := repairRowAux inst p row q (Nat.lt_of_succ_lt hq)
    let lower := max (inst.earliestActivityStart p ⟨q + 1, hq⟩) (prev + 1)
    max lower (min (row ⟨q + 1, hq⟩) (inst.latestActivityStart p ⟨q + 1, hq⟩))

@[simp, grind =]
lemma repairRowAux_zero (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (h0 : 0 < inst.duration p) :
    repairRowAux inst p row 0 h0 =
      max (inst.earliestActivityStart p ⟨0, h0⟩)
        (min (row ⟨0, h0⟩) (inst.latestActivityStart p ⟨0, h0⟩)) := rfl

@[simp, grind =]
lemma repairRowAux_succ (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (q : ℕ) (hq : q + 1 < inst.duration p) :
    repairRowAux inst p row (q + 1) hq =
      max (max (inst.earliestActivityStart p ⟨q + 1, hq⟩)
          (repairRowAux inst p row q (Nat.lt_of_succ_lt hq) + 1))
        (min (row ⟨q + 1, hq⟩) (inst.latestActivityStart p ⟨q + 1, hq⟩)) := rfl

/-- Forward successor-clamping pass `RepairSolution()` along `q = 0, ..., d_p - 1` of project `p`,
enforcing `ES_{p,0} ≤ Z'_{p,0} ≤ LS_{p,0}` and `Z'_{p,q} + 1 ≤ Z'_{p,q+1} ≤ LS_{p,q+1}`. -/
def repairProjectRow (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) : Fin (inst.duration p) → ℕ :=
  fun q ↦ repairRowAux inst p row q.val q.isLt

lemma repairProjectRow_def (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) :
    repairProjectRow inst p row = fun q ↦ repairRowAux inst p row q.val q.isLt := rfl

@[simp, grind =]
lemma repairProjectRow_apply (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (q : Fin (inst.duration p)) :
    repairProjectRow inst p row q = repairRowAux inst p row q.val q.isLt := rfl

private lemma repairRowAux_bounds {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) :
    ∀ (q : ℕ) (hq : q < inst.duration p),
      inst.earliestActivityStart p ⟨q, hq⟩ ≤ repairRowAux inst p row q hq ∧
      repairRowAux inst p row q hq ≤ inst.latestActivityStart p ⟨q, hq⟩ := by
  intro q
  induction q with
  | zero =>
    intro h0
    refine ⟨le_max_left _ _, max_le ?_ (min_le_right _ _)⟩
    rw [inst.earliestActivityStart_def, inst.latestActivityStart_def]
    exact h.earliestStart_le_latestStart p
  | succ q ih =>
    intro hq
    have hprev := ih (Nat.lt_of_succ_lt hq)
    refine ⟨le_trans (le_max_left _ _) (le_max_left _ _),
      max_le (max_le ?_ ?_) (min_le_right _ _)⟩
    · rw [inst.earliestActivityStart_def, inst.latestActivityStart_def]
      have hes := h.earliestStart_le_latestStart p
      omega
    · have hlt := hprev.2
      rw [inst.latestActivityStart_def] at hlt ⊢
      change repairRowAux inst p row q (Nat.lt_of_succ_lt hq) ≤ inst.latestStart p + q at hlt
      change repairRowAux inst p row q (Nat.lt_of_succ_lt hq) + 1 ≤ inst.latestStart p + (q + 1)
      omega

private lemma repairRowAux_lt_succ (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (q : ℕ) (hq : q + 1 < inst.duration p) :
    repairRowAux inst p row q (Nat.lt_of_succ_lt hq) < repairRowAux inst p row (q + 1) hq := by
  have hle : repairRowAux inst p row q (Nat.lt_of_succ_lt hq) + 1 ≤
      repairRowAux inst p row (q + 1) hq :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  omega

private lemma repairRowAux_eq_self {inst : ProjectSchedulingInstance}
    (p : Fin inst.numProjects) (row : Fin (inst.duration p) → ℕ)
    (hwin : ∀ q : Fin (inst.duration p), row q ∈ inst.activityWindow p q)
    (hlt : ∀ (q : ℕ) (hq : q + 1 < inst.duration p),
      row ⟨q, Nat.lt_of_succ_lt hq⟩ < row ⟨q + 1, hq⟩) :
    ∀ (q : ℕ) (hq : q < inst.duration p), repairRowAux inst p row q hq = row ⟨q, hq⟩ := by
  intro q
  induction q with
  | zero =>
    intro h0
    have hw := (inst.mem_activityWindow_iff p ⟨0, h0⟩ (row ⟨0, h0⟩)).mp (hwin ⟨0, h0⟩)
    rw [repairRowAux_zero, min_eq_left hw.2, max_eq_right hw.1]
  | succ q ih =>
    intro hq
    have hw := (inst.mem_activityWindow_iff p ⟨q + 1, hq⟩ (row ⟨q + 1, hq⟩)).mp
      (hwin ⟨q + 1, hq⟩)
    have hstep := hlt q hq
    rw [repairRowAux_succ, ih (Nat.lt_of_succ_lt hq), min_eq_left hw.2,
      max_eq_right (max_le hw.1 (by omega))]

/-- Forward schedule repair operator `RepairSolution()`, applying `repairProjectRow` to each
project row of schedule matrix `Z` to repair successor periods. -/
def repairSchedule (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    ScheduleMatrix inst :=
  fun p ↦ repairProjectRow inst p (Z p)

lemma repairSchedule_def (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    repairSchedule inst Z = fun p ↦ repairProjectRow inst p (Z p) := rfl

@[simp, grind =]
lemma repairSchedule_apply (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    repairSchedule inst Z p q = repairProjectRow inst p (Z p) q := rfl

/-- Under `IsWellFormedInstance`, `repairSchedule inst Z` produces a feasible schedule matrix
for every input `Z : ScheduleMatrix inst`. -/
theorem isFeasibleScheduleMatrix_repairSchedule {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (Z : ScheduleMatrix inst) :
    inst.IsFeasibleScheduleMatrix (repairSchedule inst Z) := by
  rw [isFeasibleScheduleMatrix_def]
  refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
  · rw [inst.mem_activityWindow_iff, repairSchedule_apply, repairProjectRow_apply]
    exact repairRowAux_bounds h p (Z p) q.val q.isLt
  · simp only [repairSchedule_apply, repairProjectRow_apply]
    exact repairRowAux_lt_succ inst p (Z p) q hq

/-- `repairSchedule` acts as the identity on any already feasible schedule matrix `Z`. -/
theorem repairSchedule_eq_self {inst : ProjectSchedulingInstance}
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z) :
    repairSchedule inst Z = Z := by
  ext p q
  rw [repairSchedule_apply, repairProjectRow_apply]
  exact repairRowAux_eq_self p (Z p) (fun q' ↦ hZ.mem_activityWindow p q')
    (fun q' hq' ↦ hZ.lt_succ p q' hq') q.val q.isLt

/-- Idempotence of `repairSchedule` under `IsWellFormedInstance`. -/
theorem repairSchedule_idempotent {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (Z : ScheduleMatrix inst) :
    repairSchedule inst (repairSchedule inst Z) = repairSchedule inst Z :=
  repairSchedule_eq_self (isFeasibleScheduleMatrix_repairSchedule h Z)

/-- Recursive backward predecessor-clamping helper for `repairProjectRowBackward`, indexed by
reverse offset `rem < d_p` corresponding to activity `q = d_p - 1 - rem`. -/
def repairRowBackwardAux (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) : (rem : ℕ) → rem < inst.duration p → ℕ
  | 0, h0 =>
    let qLast : Fin (inst.duration p) := ⟨inst.duration p - 1, Nat.sub_lt h0 Nat.one_pos⟩
    max (inst.earliestActivityStart p qLast)
      (min (row qLast) (inst.latestActivityStart p qLast))
  | rem + 1, hrem =>
    let next := repairRowBackwardAux inst p row rem (Nat.lt_of_succ_lt hrem)
    let q : Fin (inst.duration p) := ⟨inst.duration p - 1 - (rem + 1), by omega⟩
    let upper := min (inst.latestActivityStart p q) (next - 1)
    max (inst.earliestActivityStart p q) (min (row q) upper)

@[simp, grind =]
lemma repairRowBackwardAux_zero (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (h0 : 0 < inst.duration p) :
    repairRowBackwardAux inst p row 0 h0 =
      max (inst.earliestActivityStart p ⟨inst.duration p - 1, Nat.sub_lt h0 Nat.one_pos⟩)
        (min (row ⟨inst.duration p - 1, Nat.sub_lt h0 Nat.one_pos⟩)
          (inst.latestActivityStart p ⟨inst.duration p - 1, Nat.sub_lt h0 Nat.one_pos⟩)) := rfl

@[simp, grind =]
lemma repairRowBackwardAux_succ (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (rem : ℕ) (hrem : rem + 1 < inst.duration p) :
    repairRowBackwardAux inst p row (rem + 1) hrem =
      let next := repairRowBackwardAux inst p row rem (Nat.lt_of_succ_lt hrem)
      let q : Fin (inst.duration p) := ⟨inst.duration p - 1 - (rem + 1), by omega⟩
      max (inst.earliestActivityStart p q)
        (min (row q) (min (inst.latestActivityStart p q) (next - 1))) := rfl

/-- Backward predecessor-clamping pass `RepairSolution()` from `q = d_p - 1` down to `0` of
project `p`, enforcing `ES_{p,q} ≤ Z'_{p,q} ≤ min(LS_{p,q}, Z'_{p,q+1} - 1)`. -/
def repairProjectRowBackward (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) : Fin (inst.duration p) → ℕ :=
  fun q ↦ repairRowBackwardAux inst p row (inst.duration p - 1 - q.val) (by omega)

lemma repairProjectRowBackward_def (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) :
    repairProjectRowBackward inst p row =
      fun q ↦ repairRowBackwardAux inst p row (inst.duration p - 1 - q.val) (by omega) := rfl

@[simp, grind =]
lemma repairProjectRowBackward_apply (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (q : Fin (inst.duration p)) :
    repairProjectRowBackward inst p row q =
      repairRowBackwardAux inst p row (inst.duration p - 1 - q.val) (by omega) := rfl

private lemma repairRowBackwardAux_ge_earliest (inst : ProjectSchedulingInstance)
    (p : Fin inst.numProjects) (row : Fin (inst.duration p) → ℕ)
    (rem : ℕ) (hrem : rem < inst.duration p) :
    inst.earliestActivityStart p ⟨inst.duration p - 1 - rem, by omega⟩ ≤
      repairRowBackwardAux inst p row rem hrem := by
  cases rem with
  | zero => exact le_max_left _ _
  | succ r => exact le_max_left _ _

private lemma repairRowBackwardAux_bounds {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (p : Fin inst.numProjects)
    (row : Fin (inst.duration p) → ℕ) (rem : ℕ) (hrem : rem < inst.duration p) :
    let q : Fin (inst.duration p) := ⟨inst.duration p - 1 - rem, by omega⟩
    inst.earliestActivityStart p q ≤ repairRowBackwardAux inst p row rem hrem ∧
      repairRowBackwardAux inst p row rem hrem ≤ inst.latestActivityStart p q := by
  refine ⟨repairRowBackwardAux_ge_earliest inst p row rem hrem, ?_⟩
  have hes := h.earliestStart_le_latestStart p
  cases rem with
  | zero =>
    rw [repairRowBackwardAux_zero]
    refine max_le ?_ (min_le_right _ _)
    rw [inst.earliestActivityStart_def, inst.latestActivityStart_def]
    exact Nat.add_le_add_right hes _
  | succ r =>
    rw [repairRowBackwardAux_succ]
    refine max_le ?_ ((min_le_right _ _).trans (min_le_left _ _))
    rw [inst.earliestActivityStart_def, inst.latestActivityStart_def]
    exact Nat.add_le_add_right hes _

private lemma repairRowBackwardAux_succ_lt (inst : ProjectSchedulingInstance)
    (p : Fin inst.numProjects) (row : Fin (inst.duration p) → ℕ)
    (rem : ℕ) (hrem : rem + 1 < inst.duration p) :
    repairRowBackwardAux inst p row (rem + 1) hrem <
      repairRowBackwardAux inst p row rem (Nat.lt_of_succ_lt hrem) := by
  have hnext := repairRowBackwardAux_ge_earliest inst p row rem (Nat.lt_of_succ_lt hrem)
  rw [inst.earliestActivityStart_def] at hnext
  change inst.earliestStart p + (inst.duration p - 1 - rem) ≤
    repairRowBackwardAux inst p row rem (Nat.lt_of_succ_lt hrem) at hnext
  rw [repairRowBackwardAux_succ]
  dsimp only
  rw [max_lt_iff]
  refine ⟨?_, ?_⟩
  · rw [inst.earliestActivityStart_def]
    change inst.earliestStart p + (inst.duration p - 1 - (rem + 1)) < _
    omega
  · have hmin : min (row ⟨inst.duration p - 1 - (rem + 1), by omega⟩)
        (min (inst.latestActivityStart p ⟨inst.duration p - 1 - (rem + 1), by omega⟩)
          (repairRowBackwardAux inst p row rem (Nat.lt_of_succ_lt hrem) - 1)) ≤
        repairRowBackwardAux inst p row rem (Nat.lt_of_succ_lt hrem) - 1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    omega

private lemma repairRowBackwardAux_eq_self {inst : ProjectSchedulingInstance}
    (p : Fin inst.numProjects) (row : Fin (inst.duration p) → ℕ)
    (hwin : ∀ q : Fin (inst.duration p), row q ∈ inst.activityWindow p q)
    (hlt : ∀ (q : ℕ) (hq : q + 1 < inst.duration p),
      row ⟨q, Nat.lt_of_succ_lt hq⟩ < row ⟨q + 1, hq⟩) :
    ∀ (rem : ℕ) (hrem : rem < inst.duration p),
      repairRowBackwardAux inst p row rem hrem =
        row ⟨inst.duration p - 1 - rem, by omega⟩ := by
  intro rem
  induction rem with
  | zero =>
    intro h0
    let qLast : Fin (inst.duration p) := ⟨inst.duration p - 1, Nat.sub_lt h0 Nat.one_pos⟩
    have hw := (inst.mem_activityWindow_iff p qLast (row qLast)).mp (hwin qLast)
    rw [repairRowBackwardAux_zero, min_eq_left hw.2, max_eq_right hw.1]
    rfl
  | succ r ih =>
    intro hr
    let q : Fin (inst.duration p) := ⟨inst.duration p - 1 - (r + 1), by omega⟩
    have hw := (inst.mem_activityWindow_iff p q (row q)).mp (hwin q)
    have hq_succ : q.val + 1 < inst.duration p := by dsimp [q]; omega
    have hidx : (⟨q.val + 1, hq_succ⟩ : Fin (inst.duration p)) =
        ⟨inst.duration p - 1 - r, by omega⟩ := by
      ext; dsimp [q]; omega
    have hstep : row q < row ⟨inst.duration p - 1 - r, by omega⟩ := by
      simpa [hidx] using hlt q.val hq_succ
    rw [repairRowBackwardAux_succ]
    dsimp only
    rw [ih (Nat.lt_of_succ_lt hr), min_eq_left (le_min hw.2 (by omega)), max_eq_right hw.1]

/-- Backward schedule repair operator `RepairSolution()`, applying `repairProjectRowBackward` to
each project row of schedule matrix `Z` to repair predecessor periods on backward shifts. -/
def repairScheduleBackward (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    ScheduleMatrix inst :=
  fun p ↦ repairProjectRowBackward inst p (Z p)

lemma repairScheduleBackward_def (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    repairScheduleBackward inst Z = fun p ↦ repairProjectRowBackward inst p (Z p) := rfl

@[simp, grind =]
lemma repairScheduleBackward_apply (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    repairScheduleBackward inst Z p q = repairProjectRowBackward inst p (Z p) q := rfl

/-- Under `IsWellFormedInstance`, `repairScheduleBackward inst Z` produces a feasible schedule
matrix for every input `Z : ScheduleMatrix inst`. -/
theorem isFeasibleScheduleMatrix_repairScheduleBackward {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (Z : ScheduleMatrix inst) :
    inst.IsFeasibleScheduleMatrix (repairScheduleBackward inst Z) := by
  rw [isFeasibleScheduleMatrix_def]
  refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
  · rw [inst.mem_activityWindow_iff, repairScheduleBackward_apply, repairProjectRowBackward_apply]
    have hb := repairRowBackwardAux_bounds h p (Z p) (inst.duration p - 1 - q.val) (by omega)
    have hq_eq : (⟨inst.duration p - 1 - (inst.duration p - 1 - q.val), by omega⟩ :
        Fin (inst.duration p)) = q := by ext; dsimp only; omega
    simpa [hq_eq] using hb
  · simp only [repairScheduleBackward_apply, repairProjectRowBackward_apply]
    let rem := inst.duration p - 1 - (q + 1)
    have hrem : rem + 1 < inst.duration p := by omega
    have h1 : inst.duration p - 1 - q = rem + 1 := by omega
    have h2 : inst.duration p - 1 - (q + 1) = rem := rfl
    simp only [h1]
    exact repairRowBackwardAux_succ_lt inst p (Z p) rem hrem

/-- `repairScheduleBackward` acts as the identity on any already feasible schedule matrix `Z`. -/
theorem repairScheduleBackward_eq_self {inst : ProjectSchedulingInstance}
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z) :
    repairScheduleBackward inst Z = Z := by
  ext p q
  rw [repairScheduleBackward_apply, repairProjectRowBackward_apply,
    repairRowBackwardAux_eq_self p (Z p) (fun q' ↦ hZ.mem_activityWindow p q')
      (fun q' hq' ↦ hZ.lt_succ p q' hq')]
  congr 1
  ext
  dsimp only
  omega

/-- Idempotence of `repairScheduleBackward` under `IsWellFormedInstance`. -/
theorem repairScheduleBackward_idempotent {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (Z : ScheduleMatrix inst) :
    repairScheduleBackward inst (repairScheduleBackward inst Z) =
      repairScheduleBackward inst Z :=
  repairScheduleBackward_eq_self (isFeasibleScheduleMatrix_repairScheduleBackward h Z)

/-- Unrepaired contiguous `k`-slice move shifting the `k` consecutive bottleneck activities starting
at list position `offset` in `sortedBottleneckActivities` by integer offset `δ`. -/
noncomputable def rawKMoveSlice {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (offset k : ℕ) (δ : ℤ) : ScheduleMatrix inst :=
  let selected := ((sortedBottleneckActivities inst μ demand Z x hT).drop offset).take k
  fun p q ↦
    if (⟨p, q⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈ selected then
      ((Z p q : ℤ) + δ).toNat
    else Z p q

@[simp, grind =]
lemma rawKMoveSlice_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (offset k : ℕ) (δ : ℤ) (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    rawKMoveSlice inst μ demand Z x hT offset k δ p q =
      if (⟨p, q⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈
          ((sortedBottleneckActivities inst μ demand Z x hT).drop offset).take k then
        ((Z p q : ℤ) + δ).toNat
      else Z p q := rfl

/-- Repaired contiguous `k`-slice local move shifting `k` consecutive sorted bottleneck activities
from `offset` by `δ`, applying `repairScheduleBackward` (predecessor repair) when `δ < 0` and
`repairSchedule` (successor repair) when `0 ≤ δ`. -/
noncomputable def applyKMoveSlice {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (offset k : ℕ) (δ : ℤ) : ScheduleMatrix inst :=
  if δ < 0 then
    repairScheduleBackward inst (rawKMoveSlice inst μ demand Z x hT offset k δ)
  else
    repairSchedule inst (rawKMoveSlice inst μ demand Z x hT offset k δ)

lemma applyKMoveSlice_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (offset k : ℕ) (δ : ℤ) :
    applyKMoveSlice inst μ demand Z x hT offset k δ =
      if δ < 0 then
        repairScheduleBackward inst (rawKMoveSlice inst μ demand Z x hT offset k δ)
      else
        repairSchedule inst (rawKMoveSlice inst μ demand Z x hT offset k δ) := rfl

/-- Every contiguous `k`-slice move produces a feasible schedule matrix on a well-formed instance.
-/
theorem isFeasibleScheduleMatrix_applyKMoveSlice {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (Z : ScheduleMatrix inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (offset k : ℕ) (δ : ℤ) :
    inst.IsFeasibleScheduleMatrix (applyKMoveSlice inst μ demand Z x hT offset k δ) := by
  rw [applyKMoveSlice_def]
  split_ifs
  · exact isFeasibleScheduleMatrix_repairScheduleBackward h _
  · exact isFeasibleScheduleMatrix_repairSchedule h _

private lemma mem_of_mem_drop_take {α : Type*} {a : α} {l : List α} {offset k : ℕ}
    (h : a ∈ (l.drop offset).take k) : a ∈ l := by
  have htake : ∀ {x : α} {xs : List α} {n : ℕ}, x ∈ xs.take n → x ∈ xs := by
    intro x xs n
    induction xs generalizing n with
    | nil => simp
    | cons b tl ih =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [List.take_succ_cons, List.mem_cons]
        exact Or.imp_right ih
  have hdrop : ∀ {x : α} {xs : List α} {n : ℕ}, x ∈ xs.drop n → x ∈ xs := by
    intro x xs n
    induction xs generalizing n with
    | nil => simp
    | cons b tl ih =>
      cases n with
      | zero => exact id
      | succ n =>
        simp only [List.drop_succ_cons]
        exact fun hm ↦ List.mem_cons_of_mem b (ih hm)
  exact hdrop (htake h)

private lemma eq_of_mem_selected_bottleneck {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) {offset k : ℕ}
    {p : Fin inst.numProjects} {q q₀ : Fin (inst.duration p)}
    (hq : (⟨p, q⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈
      ((sortedBottleneckActivities inst μ demand Z x hT).drop offset).take k)
    (hq₀ : (⟨p, q₀⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈
      ((sortedBottleneckActivities inst μ demand Z x hT).drop offset).take k) :
    q = q₀ := by
  have hperm := sortedBottleneckActivities_perm inst μ demand Z x hT
  have h1 := (mem_scheduledActivitiesInPeriod_iff inst Z _ _).mp
    (hperm.mem_iff.mp (mem_of_mem_drop_take hq))
  have h2 := (mem_scheduledActivitiesInPeriod_iff inst Z _ _).mp
    (hperm.mem_iff.mp (mem_of_mem_drop_take hq₀))
  exact (strictMono_scheduleMatrix hZ p).injective (h1.trans h2.symm)

/-- **Forward `k`-move effectiveness**: for any feasible schedule `Z` and selected bottleneck
activity `(p, q₀)` with slack `Z p q₀ + 1 ≤ LS_{p, q₀}`, the forward move (`δ = 1`) shifts `(p, q₀)`
to `Z p q₀ + 1` while repairing successor periods forward. -/
theorem applyKMoveSlice_selected_forward {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) {offset k : ℕ}
    {p : Fin inst.numProjects} {q₀ : Fin (inst.duration p)}
    (hsel : (⟨p, q₀⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈
      ((sortedBottleneckActivities inst μ demand Z x hT).drop offset).take k)
    (hslack : Z p q₀ + 1 ≤ inst.latestActivityStart p q₀) :
    applyKMoveSlice inst μ demand Z x hT offset k 1 p q₀ = Z p q₀ + 1 := by
  set raw := rawKMoveSlice inst μ demand Z x hT offset k 1
  have hraw_eq : raw p q₀ = Z p q₀ + 1 := by
    dsimp [raw]
    rw [ite_eq_left hsel]
  have hraw_ne : ∀ q : Fin (inst.duration p), q ≠ q₀ → raw p q = Z p q := by
    intro q hne
    dsimp [raw]
    exact ite_eq_right fun hm ↦ hne (eq_of_mem_selected_bottleneck hZ μ demand x hT hm hsel)
  have hprefix : ∀ (q : ℕ) (hq : q < q₀.val),
      repairRowAux inst p (raw p) q (lt_trans hq q₀.isLt) =
        Z p ⟨q, lt_trans hq q₀.isLt⟩ := by
    intro q
    induction q with
    | zero =>
      intro h0
      have hne : (⟨0, lt_trans h0 q₀.isLt⟩ : Fin (inst.duration p)) ≠ q₀ := by
        intro heq; exact (Nat.ne_of_lt h0) (congrArg Fin.val heq)
      have hw := (inst.mem_activityWindow_iff p ⟨0, lt_trans h0 q₀.isLt⟩ _).mp
        (hZ.mem_activityWindow p ⟨0, lt_trans h0 q₀.isLt⟩)
      rw [repairRowAux_zero, hraw_ne _ hne, min_eq_left hw.2, max_eq_right hw.1]
    | succ r ih =>
      intro hr
      have hne : (⟨r + 1, lt_trans hr q₀.isLt⟩ : Fin (inst.duration p)) ≠ q₀ := by
        intro heq; exact (Nat.ne_of_lt hr) (congrArg Fin.val heq)
      have hw := (inst.mem_activityWindow_iff p ⟨r + 1, lt_trans hr q₀.isLt⟩ _).mp
        (hZ.mem_activityWindow p ⟨r + 1, lt_trans hr q₀.isLt⟩)
      have hlt := hZ.lt_succ p r (lt_trans hr q₀.isLt)
      rw [repairRowAux_succ, ih (Nat.lt_of_succ_lt hr), hraw_ne _ hne, min_eq_left hw.2,
        max_eq_right (max_le hw.1 (by omega))]
  rw [applyKMoveSlice_def, ite_eq_right (by norm_num), repairSchedule_apply,
    repairProjectRow_apply]
  change repairRowAux inst p (raw p) q₀.val q₀.isLt = Z p q₀ + 1
  have hw₀ := (inst.mem_activityWindow_iff p q₀ (Z p q₀)).mp (hZ.mem_activityWindow p q₀)
  rcases q₀ with ⟨_ | q', hq₀⟩
  · rw [repairRowAux_zero, hraw_eq, min_eq_left hslack, max_eq_right (by omega)]
  · have hprev := hprefix q' (Nat.lt_succ_self q')
    have hlt := hZ.lt_succ p q' hq₀
    rw [repairRowAux_succ, hprev, hraw_eq, min_eq_left hslack,
      max_eq_right (max_le (by omega) (by omega))]

/-- **Backward `k`-move effectiveness**: for any feasible schedule `Z` on a well-formed instance and
selected bottleneck activity `(p, q₀)` with slack `ES_{p, q₀} + 1 ≤ Z p q₀`, the backward move
(`δ = -1`) shifts `(p, q₀)` to `Z p q₀ - 1` while repairing predecessor periods backward. -/
theorem applyKMoveSlice_selected_backward {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) {offset k : ℕ}
    {p : Fin inst.numProjects} {q₀ : Fin (inst.duration p)}
    (hsel : (⟨p, q₀⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈
      ((sortedBottleneckActivities inst μ demand Z x hT).drop offset).take k)
    (hslack : inst.earliestActivityStart p q₀ + 1 ≤ Z p q₀) :
    applyKMoveSlice inst μ demand Z x hT offset k (-1) p q₀ = Z p q₀ - 1 := by
  let raw := rawKMoveSlice inst μ demand Z x hT offset k (-1)
  have hes_pos : 0 < inst.earliestActivityStart p q₀ := by
    rw [inst.earliestActivityStart_def]
    have hp := h.earliestStart_pos p
    omega
  have hraw_eq : raw p q₀ = Z p q₀ - 1 := by
    dsimp [raw]
    rw [ite_eq_left hsel]
    omega
  have hraw_ne : ∀ q : Fin (inst.duration p), q ≠ q₀ → raw p q = Z p q := by
    intro q hne
    dsimp [raw]
    exact ite_eq_right fun hm ↦ hne (eq_of_mem_selected_bottleneck hZ μ demand x hT hm hsel)
  let rem₀ := inst.duration p - 1 - q₀.val
  have hsuffix : ∀ (rem : ℕ) (hrem : rem < rem₀),
      repairRowBackwardAux inst p (raw p) rem (by dsimp [rem₀] at hrem; omega) =
        Z p ⟨inst.duration p - 1 - rem, by dsimp [rem₀] at hrem; omega⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro h0
      dsimp [rem₀] at h0
      let qLast : Fin (inst.duration p) := ⟨inst.duration p - 1, by omega⟩
      have hne : qLast ≠ q₀ := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [qLast] at hv
        omega
      have hw := (inst.mem_activityWindow_iff p qLast (Z p qLast)).mp
        (hZ.mem_activityWindow p qLast)
      rw [repairRowBackwardAux_zero, hraw_ne qLast hne, min_eq_left hw.2, max_eq_right hw.1]
      rfl
    | succ r ih =>
      intro hr
      dsimp [rem₀] at hr
      let q : Fin (inst.duration p) := ⟨inst.duration p - 1 - (r + 1), by omega⟩
      have hne : q ≠ q₀ := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp [q] at hv
        omega
      have hw := (inst.mem_activityWindow_iff p q (Z p q)).mp (hZ.mem_activityWindow p q)
      have hq_succ : q.val + 1 < inst.duration p := by dsimp [q]; omega
      have hidx : (⟨q.val + 1, hq_succ⟩ : Fin (inst.duration p)) =
          ⟨inst.duration p - 1 - r, by omega⟩ := by
        ext; dsimp [q]; omega
      have hstep : Z p q < Z p ⟨inst.duration p - 1 - r, by omega⟩ := by
        simpa [hidx] using hZ.lt_succ p q.val hq_succ
      rw [repairRowBackwardAux_succ]
      dsimp only
      rw [ih (by dsimp [rem₀]; omega), hraw_ne q hne,
        min_eq_left (le_min hw.2 (by omega)), max_eq_right hw.1]
  rw [applyKMoveSlice_def, ite_eq_left (by norm_num), repairScheduleBackward_apply,
    repairProjectRowBackward_apply]
  change repairRowBackwardAux inst p (raw p) (inst.duration p - 1 - q₀.val) _ = Z p q₀ - 1
  have hw₀ := (inst.mem_activityWindow_iff p q₀ (Z p q₀)).mp (hZ.mem_activityWindow p q₀)
  rcases eq_or_lt_of_le (Nat.zero_le rem₀) with hrem0 | hrem_pos
  · have hrem0' : inst.duration p - 1 - q₀.val = 0 := hrem0.symm
    have hq₀_eq : q₀ = ⟨inst.duration p - 1, Nat.sub_lt (h.duration_pos p) Nat.one_pos⟩ := by
      ext; dsimp only; omega
    subst hq₀_eq
    have hsub : inst.duration p - 1 - (inst.duration p - 1) = 0 := Nat.sub_self _
    simp only [hsub, repairRowBackwardAux_zero]
    rw [hraw_eq, min_eq_left (by omega), max_eq_right (by omega)]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrem_pos)
    have hr_val : inst.duration p - 1 - q₀.val = r + 1 := hr
    have hr_lt : r < rem₀ := by dsimp [rem₀]; omega
    have hnext := hsuffix r hr_lt
    have hq₀_idx : (⟨inst.duration p - 1 - (r + 1), by omega⟩ : Fin (inst.duration p)) = q₀ := by
      ext; dsimp only; omega
    have hq₀_succ : q₀.val + 1 < inst.duration p := by omega
    have hsucc_idx : (⟨inst.duration p - 1 - r, by omega⟩ : Fin (inst.duration p)) =
        ⟨q₀.val + 1, hq₀_succ⟩ := by
      ext; dsimp only; omega
    have hlt : Z p q₀ < Z p ⟨inst.duration p - 1 - r, by omega⟩ := by
      rw [hsucc_idx]
      exact hZ.lt_succ p q₀.val hq₀_succ
    simp only [hr_val, repairRowBackwardAux_succ, hq₀_idx]
    rw [hnext, hraw_eq, min_eq_left (le_min (by omega) (by omega)), max_eq_right (by omega)]

/-- Unrepaired local `k`-move operator shifting the top `k` consecutive bottleneck activities
(`offset = 0`) by integer offset `δ`. -/
noncomputable def rawKMoveSchedule {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (k : ℕ) (δ : ℤ) : ScheduleMatrix inst :=
  rawKMoveSlice inst μ demand Z x hT 0 k δ

@[simp, grind =]
lemma rawKMoveSchedule_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (k : ℕ) (δ : ℤ) (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    rawKMoveSchedule inst μ demand Z x hT k δ p q =
      if (⟨p, q⟩ : (p' : Fin inst.numProjects) × Fin (inst.duration p')) ∈
          (sortedBottleneckActivities inst μ demand Z x hT).take k then
        ((Z p q : ℤ) + δ).toNat
      else Z p q := rfl

/-- Local `k`-move operator (`offset = 0`): shifts the top `k` consecutive bottleneck activities by
integer offset `δ` and restores feasibility backward (`δ < 0`) or forward (`0 ≤ δ`). -/
noncomputable def applyKMove {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (k : ℕ) (δ : ℤ) : ScheduleMatrix inst :=
  applyKMoveSlice inst μ demand Z x hT 0 k δ

lemma applyKMove_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (k : ℕ) (δ : ℤ) :
    applyKMove inst μ demand Z x hT k δ =
      if δ < 0 then
        repairScheduleBackward inst (rawKMoveSchedule inst μ demand Z x hT k δ)
      else
        repairSchedule inst (rawKMoveSchedule inst μ demand Z x hT k δ) := rfl

@[simp, grind =]
theorem applyKMoveSlice_zero_offset {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon)
    (k : ℕ) (δ : ℤ) :
    applyKMoveSlice inst μ demand Z x hT 0 k δ = applyKMove inst μ demand Z x hT k δ := rfl

/-- The local `k`-move operator always produces a feasible schedule matrix under
`IsWellFormedInstance`. -/
theorem isFeasibleScheduleMatrix_applyKMove {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (Z : ScheduleMatrix inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (k : ℕ) (δ : ℤ) :
    inst.IsFeasibleScheduleMatrix (applyKMove inst μ demand Z x hT k δ) :=
  isFeasibleScheduleMatrix_applyKMoveSlice h μ demand Z x hT 0 k δ

/-- Applying a `0`-move to a feasible schedule matrix leaves it unchanged. -/
theorem applyKMove_zero_k {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (μ : Measure Ω) (demand : Ω → DemandArray inst)
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (δ : ℤ) :
    applyKMove inst μ demand Z x hT 0 δ = Z := by
  have hraw : rawKMoveSchedule inst μ demand Z x hT 0 δ = Z := by ext p q; simp
  rw [applyKMove_def, hraw]
  split_ifs
  · exact repairScheduleBackward_eq_self hZ
  · exact repairSchedule_eq_self hZ

/-- Applying a `k`-move with zero shift `δ = 0` to a feasible schedule matrix leaves it
unchanged. -/
theorem applyKMove_zero_delta {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (μ : Measure Ω) (demand : Ω → DemandArray inst)
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (k : ℕ) :
    applyKMove inst μ demand Z x hT k 0 = Z := by
  have hraw : rawKMoveSchedule inst μ demand Z x hT k 0 = Z := by
    ext p q; rw [rawKMoveSchedule_apply]; split_ifs <;> simp
  rw [applyKMove_def, ite_eq_right (by norm_num), hraw]
  exact repairSchedule_eq_self hZ

/-- Worked-example verification of backward predecessor repair on `workedScheduleExampleInstance`:
when period `5` is the bottleneck for `Z = ![3, 4, 5]`, the backward `1`-move shifts activity `2`
to `4` and repairs predecessors `1 ↦ 3` and `0 ↦ 2` (`![2, 3, 4]`); when period `3` is the
bottleneck for `Z = ![2, 3, 5]`, the backward `1`-move shifts activity `1` to `2` and repairs
predecessor `0 ↦ 1` (`![1, 2, 5]`). -/
theorem workedScheduleExample_backward_move {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (demand : Ω → DemandArray workedScheduleExampleInstance)
    (x₁ x₂ : StaffingVec workedScheduleExampleInstance)
    (hb₁ : bottleneckPeriod workedScheduleExampleInstance μ demand
      (scheduleVecOfMatrix workedScheduleExampleInstance (fun _ ↦ ![3, 4, 5])) x₁ (by decide) = 5)
    (hb₂ : bottleneckPeriod workedScheduleExampleInstance μ demand
      (scheduleVecOfMatrix workedScheduleExampleInstance (fun _ ↦ ![2, 3, 5])) x₂ (by decide) = 3) :
    let Z₁ : ScheduleMatrix workedScheduleExampleInstance := fun _ ↦ ![3, 4, 5]
    let Z₂ : ScheduleMatrix workedScheduleExampleInstance := fun _ ↦ ![2, 3, 5]
    applyKMove workedScheduleExampleInstance μ demand Z₁ x₁ (by decide) 1 (-1) =
        (fun _ ↦ ![2, 3, 4]) ∧
      applyKMove workedScheduleExampleInstance μ demand Z₂ x₂ (by decide) 1 (-1) =
        (fun _ ↦ ![1, 2, 5]) := by
  intro Z₁ Z₂
  refine ⟨?_, ?_⟩
  · have hsched : scheduledActivitiesInPeriod workedScheduleExampleInstance Z₁ 5 =
        [⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩] := rfl
    have hsort : sortedBottleneckActivities workedScheduleExampleInstance μ demand
        Z₁ x₁ (by decide) = [⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩] := by
      have hp := sortedBottleneckActivities_perm workedScheduleExampleInstance μ demand
        Z₁ x₁ (by decide)
      rw [show bottleneckPeriod workedScheduleExampleInstance μ demand
        (scheduleVecOfMatrix workedScheduleExampleInstance Z₁) x₁ _ = 5 from hb₁, hsched] at hp
      exact List.perm_singleton.mp hp
    have hraw : rawKMoveSchedule workedScheduleExampleInstance μ demand
        Z₁ x₁ (by decide) 1 (-1) = (fun _ ↦ ![3, 4, 4]) := by
      ext p q
      rw [rawKMoveSchedule_apply, hsort]
      fin_cases p
      fin_cases q <;> decide
    rw [applyKMove_def, ite_eq_left (by norm_num), hraw]
    ext p q
    fin_cases p
    fin_cases q <;> decide
  · have hsched : scheduledActivitiesInPeriod workedScheduleExampleInstance Z₂ 3 =
        [⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩] := rfl
    have hsort : sortedBottleneckActivities workedScheduleExampleInstance μ demand
        Z₂ x₂ (by decide) = [⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩] := by
      have hp := sortedBottleneckActivities_perm workedScheduleExampleInstance μ demand
        Z₂ x₂ (by decide)
      rw [show bottleneckPeriod workedScheduleExampleInstance μ demand
        (scheduleVecOfMatrix workedScheduleExampleInstance Z₂) x₂ _ = 3 from hb₂, hsched] at hp
      exact List.perm_singleton.mp hp
    have hraw : rawKMoveSchedule workedScheduleExampleInstance μ demand
        Z₂ x₂ (by decide) 1 (-1) = (fun _ ↦ ![2, 2, 5]) := by
      ext p q
      rw [rawKMoveSchedule_apply, hsort]
      fin_cases p
      fin_cases q <;> decide
    rw [applyKMove_def, ite_eq_left (by norm_num), hraw]
    ext p q
    fin_cases p
    fin_cases q <;> decide

/-- Full `k`-neighborhood of `Z`, enumerating backward (`δ = -1`) and forward (`δ = 1`) repaired
`k`-moves across all contiguous length-`k` slices of `sortedBottleneckActivities`. -/
noncomputable def kNeighborhood {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) (k : ℕ) :
    List (ScheduleMatrix inst) :=
  let acts := sortedBottleneckActivities inst μ demand Z x hT
  if k = 0 ∨ acts.length < k then []
  else
    (List.range (acts.length + 1 - k)).flatMap fun offset ↦
      [applyKMoveSlice inst μ demand Z x hT offset k (-1),
        applyKMoveSlice inst μ demand Z x hT offset k 1]

lemma kNeighborhood_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (Z : ScheduleMatrix inst) (x : StaffingVec inst) (hT : 0 < inst.horizon) (k : ℕ) :
    kNeighborhood inst μ demand Z x hT k =
      let acts := sortedBottleneckActivities inst μ demand Z x hT
      if k = 0 ∨ acts.length < k then []
      else
        (List.range (acts.length + 1 - k)).flatMap fun offset ↦
          [applyKMoveSlice inst μ demand Z x hT offset k (-1),
            applyKMoveSlice inst μ demand Z x hT offset k 1] := rfl

/-- Every schedule matrix in `kNeighborhood` is feasible under `IsWellFormedInstance`. -/
theorem isFeasibleScheduleMatrix_of_mem_kNeighborhood {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (Z : ScheduleMatrix inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (k : ℕ)
    {Z' : ScheduleMatrix inst} (hmem : Z' ∈ kNeighborhood inst μ demand Z x hT k) :
    inst.IsFeasibleScheduleMatrix Z' := by
  rw [kNeighborhood_def] at hmem
  dsimp only at hmem
  split_ifs at hmem
  · simp at hmem
  · rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨offset, _, hpair⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl <;>
      exact isFeasibleScheduleMatrix_applyKMoveSlice h μ demand Z x hT offset k _

end RepairAndKMove

end Papers.arxiv_1812_00664

end
