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

public import Papers.arxiv_1812_00664.ProblemModel
public import Papers.arxiv_1812_00664.StaffingSubproblem
public import PaperLib.Optimization.FirstOrder.ConditionalGradient

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frank–Wolfe Algorithms for the Stochastic Staffing Subproblem

This module formalizes Section 3.4.1 (Equations (16)–(19), Algorithm 1, and Algorithm 2) of
Felberbauer, Gutjahr, and Doerner (`arXiv:1812.00664v1`):

1. **Cost-reduction potential and Fréchet differential (Equations (17)–(19))**:
   allocated skill capacity `allocatedSkillCapacity`, cost-reduction potential
   `costReductionPotential` `χ_{tk}(p, s) = c_s^e a_{kt} η_{sk} [1 - H_{pst}(ζ)]`, loop-filter
   vanishing on unowned skills (`s ∉ S_k`) and inactive project periods (`∑_q z_{pqt} = 0`), full
   Fréchet differential `staffingFDeriv` of `simplexStaffingObj`, and the first-order convexity
   supporting hyperplane inequality `simplexStaffingObj_add_fderiv_le`.
2. **Basic Frank–Wolfe algorithm (Algorithm 1)**:
   column-wise argmax oracle `fwColumnArgmax`, scheduled-activity loop-filter equivalence
   `exists_scheduled_argmax_eq_fwColumnArgmax`, unit-vector target `basicFrankWolfeTarget`, exact
   duality-gap attainment `staffingFDeriv_sub_basicFrankWolfeTarget_eq_gap`, outer step
   `basicFrankWolfeStep`, iteration sequence `basicFrankWolfeIter`, feasibility invariance in
   `StaffingSimplexSet`, and monotone objective descent under exact line search.
3. **Modified Gauss–Seidel Frank–Wolfe (Algorithm 2)**:
   single-column target `modifiedFrankWolfeTargetCol`, immediate column update
   `modifiedFrankWolfeColUpdate`, full matrix sweep `modifiedFrankWolfeSweep`, outer iteration
   `modifiedFrankWolfeIter`, feasibility invariance, and monotone objective descent under exact
   segment line search on `simplexStaffingObj`.

## Main declarations

* `Papers.arxiv_1812_00664.allocatedSkillCapacity`,
  `Papers.arxiv_1812_00664.costReductionPotential`,
  `Papers.arxiv_1812_00664.activeCostReductionPotential`,
  `Papers.arxiv_1812_00664.staffingFDeriv`: cost-reduction potential `χ_{tk}(p, s)` and full
  Fréchet derivative of `simplexStaffingObj`.
* `Papers.arxiv_1812_00664.NonnegUtilizationSet`,
  `Papers.arxiv_1812_00664.hasFDerivWithinAt_simplexStaffingObj_nonneg`,
  `Papers.arxiv_1812_00664.hasFDerivWithinAt_simplexStaffingObj`,
  `Papers.arxiv_1812_00664.hasFDerivAt_simplexStaffingObj`,
  `Papers.arxiv_1812_00664.simplexStaffingObj_add_fderiv_le`: within-orthant and
  within-simplex Fréchet differentiability, interior Fréchet differentiability, and first-order
  convexity underestimator on `StaffingSimplexSet inst`.
* `Papers.arxiv_1812_00664.fwColumnArgmax`,
  `Papers.arxiv_1812_00664.exists_scheduled_argmax_eq_fwColumnArgmax`,
  `Papers.arxiv_1812_00664.basicFrankWolfeTarget`,
  `Papers.arxiv_1812_00664.basicFrankWolfeStep`,
  `Papers.arxiv_1812_00664.basicFrankWolfeIter`: Algorithm 1 (simultaneous Frank–Wolfe).
* `Papers.arxiv_1812_00664.modifiedFrankWolfeTargetCol`,
  `Papers.arxiv_1812_00664.modifiedFrankWolfeColUpdate`,
  `Papers.arxiv_1812_00664.modifiedFrankWolfeSweep`,
  `Papers.arxiv_1812_00664.modifiedFrankWolfeIter`: Algorithm 2 (column-wise Gauss–Seidel
  Frank–Wolfe).

## Source correspondence

* Section 3.4.1 (Equations (17)–(19)): `allocatedSkillCapacity`, `costReductionPotential`,
  `activeCostReductionPotential`, `staffingFDeriv`, `hasFDerivWithinAt_simplexStaffingObj`,
  `hasFDerivAt_simplexStaffingObj`, `costReductionPotential_eq_zero_of_notMem_skillSet`,
  `costReductionPotential_eq_zero_of_inactive_period`.
* Algorithm 1: `fwColumnArgmax`, `exists_scheduled_argmax_eq_fwColumnArgmax`,
  `basicFrankWolfeTarget`, `basicFrankWolfeStep`, `basicFrankWolfeIter`,
  `basicFrankWolfeIter_mem_staffingSimplexSet`, `simplexStaffingObj_basicFrankWolfeStep_le`.
* Algorithm 2: `modifiedFrankWolfeTargetCol`, `modifiedFrankWolfeColUpdate`,
  `modifiedFrankWolfeSweep`, `modifiedFrankWolfeIter`,
  `simplexStaffingObj_modifiedFrankWolfeColUpdate_le`,
  `simplexStaffingObj_modifiedFrankWolfeSweep_le`,
  `antitone_simplexStaffingObj_modifiedFrankWolfeIter`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1812_00664

/-! ### 1. Allocated skill capacity, cost-reduction potential, and Fréchet differential -/

section CostReductionAndDifferential

/-- Allocated internal effective work capacity `∑_{k ∈ K_s} η_{sk} a_{kt} u_{ptsk}` assigned to
project `p`, period `t`, and skill `s` under utilization matrix `u`. -/
def allocatedSkillCapacity (inst : ProjectSchedulingInstance) (u : UtilizationVec inst)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) : ℝ :=
  ∑ k ∈ inst.capableResources s,
    if ht : t ∈ Finset.Icc 1 inst.horizon then
      inst.efficiency s k * inst.capacity k t *
        u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
          (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
    else 0

/-- Definitional unfolding of `allocatedSkillCapacity`. -/
lemma allocatedSkillCapacity_def (inst : ProjectSchedulingInstance) (u : UtilizationVec inst)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) :
    allocatedSkillCapacity inst u p t s =
      ∑ k ∈ inst.capableResources s,
        if ht : t ∈ Finset.Icc 1 inst.horizon then
          inst.efficiency s k * inst.capacity k t *
            u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
              (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
        else 0 := rfl

/-- Evaluation formula for `allocatedSkillCapacity`. -/
@[simp, grind =]
lemma allocatedSkillCapacity_apply (inst : ProjectSchedulingInstance) (u : UtilizationVec inst)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) :
    allocatedSkillCapacity inst u p t s =
      ∑ k ∈ inst.capableResources s,
        if ht : t ∈ Finset.Icc 1 inst.horizon then
          inst.efficiency s k * inst.capacity k t *
            u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
              (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
        else 0 := rfl

/-- Evaluation of `allocatedSkillCapacity` on a 1-based horizon period `tIdx.val + 1`. -/
lemma allocatedSkillCapacity_period_succ (inst : ProjectSchedulingInstance)
    (u : UtilizationVec inst) (p : Fin inst.numProjects) (tIdx : Fin inst.horizon)
    (s : Fin inst.numSkills) :
    allocatedSkillCapacity inst u p (tIdx.val + 1) s =
      ∑ k ∈ inst.capableResources s,
        inst.efficiency s k * inst.capacity k (tIdx.val + 1) * u ⟨tIdx, k⟩ (p, s) := by
  rw [allocatedSkillCapacity_apply]
  refine Finset.sum_congr rfl fun k _hk ↦ ?_
  have ht : tIdx.val + 1 ∈ Finset.Icc 1 inst.horizon :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos tIdx.val, tIdx.isLt⟩
  split_ifs
  have hidx : (⟨⟨tIdx.val + 1 - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
      (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ : TimeResourceIdx inst) =
      ⟨tIdx, k⟩ := by
    ext <;> simp
  rw [hidx]

/-- Expression of `simplexStaffingObj` in terms of `allocatedSkillCapacity`. -/
lemma simplexStaffingObj_eq_sum_allocatedSkillCapacity {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst) (u : UtilizationVec inst) :
    simplexStaffingObj inst μ demand z u =
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s *
          periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
            (allocatedSkillCapacity inst u p t s) := by
  rw [simplexStaffingObj_apply]
  refine Finset.sum_congr rfl fun p _hp ↦ Finset.sum_congr rfl fun t _ht ↦
    Finset.sum_congr rfl fun s _hs ↦ ?_
  rw [← allocatedSkillCapacity_apply]

/-- Continuous coordinate projection functional `u ↦ u ν σ` on `UtilizationVec inst`. -/
noncomputable def utilizationCoordCLM (inst : ProjectSchedulingInstance)
    (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst) : UtilizationVec inst →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ProjectSkillIdx inst ↦ ℝ) σ).comp
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : TimeResourceIdx inst ↦ ProjectSkillIdx inst → ℝ) ν)

@[simp, grind =]
lemma utilizationCoordCLM_apply (inst : ProjectSchedulingInstance)
    (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst) (u : UtilizationVec inst) :
    utilizationCoordCLM inst ν σ u = u ν σ := rfl

/-- Continuous linear functional representing `allocatedSkillCapacity inst · p t s`. -/
noncomputable def allocatedSkillCapacityCLM (inst : ProjectSchedulingInstance)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) :
    UtilizationVec inst →L[ℝ] ℝ :=
  if ht : t ∈ Finset.Icc 1 inst.horizon then
    ∑ k ∈ inst.capableResources s,
      (inst.efficiency s k * inst.capacity k t) •
        utilizationCoordCLM inst
          ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
  else 0

@[simp, grind =]
lemma allocatedSkillCapacityCLM_apply (inst : ProjectSchedulingInstance)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) (u : UtilizationVec inst) :
    allocatedSkillCapacityCLM inst p t s u = allocatedSkillCapacity inst u p t s := by
  rw [allocatedSkillCapacityCLM, allocatedSkillCapacity_apply]
  split_ifs with ht
  · simp [sum_apply, smul_apply, smul_eq_mul]
  · simp

/-- Cost-reduction potential `χ_{tk}(p, s) = c_s^e a_{kt} η_{sk} [1 - H_{pst}(ζ)]` for
time-resource pair `ν = (t - 1, k)` and project-skill pair `σ = (p, s)`. -/
noncomputable def costReductionPotential {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (σ : ProjectSkillIdx inst) : ℝ :=
  let t : ℕ := ν.1.val + 1
  let ζ : ℝ := allocatedSkillCapacity inst u σ.1 t σ.2
  inst.externalCost σ.2 * inst.capacity ν.2 t * inst.efficiency σ.2 ν.2 *
    (1 - ProbabilityTheory.cdf (μ.map (scheduledPeriodDemand inst demand z σ.1 σ.2 t)) ζ)

/-- Definitional unfolding of `costReductionPotential`. -/
lemma costReductionPotential_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (σ : ProjectSkillIdx inst) :
    costReductionPotential inst μ demand z u ν σ =
      inst.externalCost σ.2 * inst.capacity ν.2 (ν.1.val + 1) * inst.efficiency σ.2 ν.2 *
        (1 - ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z σ.1 σ.2 (ν.1.val + 1)))
          (allocatedSkillCapacity inst u σ.1 (ν.1.val + 1) σ.2)) := rfl

/-- Evaluation formula for `costReductionPotential`. -/
@[simp, grind =]
lemma costReductionPotential_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (σ : ProjectSkillIdx inst) :
    costReductionPotential inst μ demand z u ν σ =
      inst.externalCost σ.2 * inst.capacity ν.2 (ν.1.val + 1) * inst.efficiency σ.2 ν.2 *
        (1 - ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z σ.1 σ.2 (ν.1.val + 1)))
          (allocatedSkillCapacity inst u σ.1 (ν.1.val + 1) σ.2)) := rfl

/-- Active-horizon indicator extension of `costReductionPotential`, zero outside
`t ∈ [ES_p, LF_p]`. -/
noncomputable def activeCostReductionPotential {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (σ : ProjectSkillIdx inst) : ℝ :=
  if ν.1.val + 1 ∈ inst.projectHorizon σ.1 then
    costReductionPotential inst μ demand z u ν σ
  else 0

/-- Definitional unfolding of `activeCostReductionPotential`. -/
lemma activeCostReductionPotential_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (σ : ProjectSkillIdx inst) :
    activeCostReductionPotential inst μ demand z u ν σ =
      if ν.1.val + 1 ∈ inst.projectHorizon σ.1 then
        costReductionPotential inst μ demand z u ν σ
      else 0 := rfl

/-- Evaluation formula for `activeCostReductionPotential`. -/
@[simp, grind =]
lemma activeCostReductionPotential_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (σ : ProjectSkillIdx inst) :
    activeCostReductionPotential inst μ demand z u ν σ =
      if ν.1.val + 1 ∈ inst.projectHorizon σ.1 then
        costReductionPotential inst μ demand z u ν σ
      else 0 := rfl

/-- Nonnegativity of `costReductionPotential` on well-formed instances. -/
theorem costReductionPotential_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst) :
    0 ≤ costReductionPotential inst μ demand z u ν σ := by
  rw [costReductionPotential_apply]
  have ht : ν.1.val + 1 ∈ Finset.Icc 1 inst.horizon :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos ν.1.val, ν.1.isLt⟩
  have heff : 0 ≤ inst.efficiency σ.2 ν.2 := by
    by_cases hsk : σ.2 ∈ inst.skillSet ν.2
    · exact (hinst.efficiency_pos hsk).le
    · exact (hinst.efficiency_eq_zero hsk).ge
  have hcdf : ProbabilityTheory.cdf
      (μ.map (scheduledPeriodDemand inst demand z σ.1 σ.2 (ν.1.val + 1)))
      (allocatedSkillCapacity inst u σ.1 (ν.1.val + 1) σ.2) ≤ 1 :=
    ProbabilityTheory.cdf_le_one _ _
  exact mul_nonneg (mul_nonneg (mul_nonneg (hinst.externalCost_nonneg σ.2)
    (hinst.capacity_nonneg ν.2 ht)) heff) (sub_nonneg.mpr hcdf)

/-- Nonnegativity of `activeCostReductionPotential` on well-formed instances. -/
theorem activeCostReductionPotential_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst) :
    0 ≤ activeCostReductionPotential inst μ demand z u ν σ := by
  rw [activeCostReductionPotential_apply]
  split_ifs
  · exact costReductionPotential_nonneg hinst μ demand z u ν σ
  · exact le_rfl

/-- Vanishing of `costReductionPotential` on unowned skills (`s ∉ S_k`): when resource `k = ν.2`
does not possess skill `s = σ.2`, `η_{sk} = 0` so `costReductionPotential` vanishes. -/
theorem costReductionPotential_eq_zero_of_notMem_skillSet {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst)
    (hnot : σ.2 ∉ inst.skillSet ν.2) :
    costReductionPotential inst μ demand z u ν σ = 0 := by
  rw [costReductionPotential_apply, hinst.efficiency_eq_zero hnot]
  ring

/-- Vanishing of `costReductionPotential` on inactive periods (`∑_q z_{pqt} = 0`): when no activity
of project `p = σ.1` is scheduled in period `t = ν.1.val + 1` and allocated capacity `ζ ≥ 0`,
`D'_{pst} = 0` identically so `H_{pst}(ζ) = 1` and `costReductionPotential` vanishes. -/
theorem costReductionPotential_eq_zero_of_inactive_period {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (demand : Ω → DemandArray inst) (Z : ScheduleMatrix inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst)
    (hnone : ∀ q : Fin (inst.duration σ.1), Z σ.1 q ≠ ν.1.val + 1)
    (hζ : 0 ≤ allocatedSkillCapacity inst u σ.1 (ν.1.val + 1) σ.2) :
    costReductionPotential inst μ demand (scheduleVecOfMatrix inst Z) u ν σ = 0 := by
  rw [costReductionPotential_apply]
  have hD : scheduledPeriodDemand inst demand (scheduleVecOfMatrix inst Z)
      σ.1 σ.2 (ν.1.val + 1) = (0 : Ω → ℝ) := by
    ext ω
    rw [Pi.zero_apply]
    exact scheduledPeriodDemand_scheduleVecOfMatrix_eq_zero inst Z demand σ.1 σ.2 hnone ω
  have hmap : μ.map (scheduledPeriodDemand inst demand (scheduleVecOfMatrix inst Z)
      σ.1 σ.2 (ν.1.val + 1)) = Measure.dirac (0 : ℝ) := by
    rw [hD, show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      Measure.map_const, measure_univ, one_smul]
  have hcdf : ProbabilityTheory.cdf
      (μ.map (scheduledPeriodDemand inst demand (scheduleVecOfMatrix inst Z)
        σ.1 σ.2 (ν.1.val + 1)))
      (allocatedSkillCapacity inst u σ.1 (ν.1.val + 1) σ.2) = 1 := by
    rw [hmap, ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.dirac_apply' 0 measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr hζ) (1 : ℝ → ℝ≥0∞),
      Pi.one_apply, ENNReal.toReal_one]
  rw [hcdf, sub_self, mul_zero]

/-- Coordinate partial derivative identity in terms of `costReductionPotential`:
`∂Θ_z(u) / ∂u_{p₀, t₀, s₀, k₀} = -χ_{t₀, k₀}(p₀, s₀)`. -/
theorem hasDerivAt_simplexStaffingObj_coord_eq_neg_potential {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν₀ : TimeResourceIdx inst) (σ₀ : ProjectSkillIdx inst)
    (htp : ν₀.1.val + 1 ∈ inst.projectHorizon σ₀.1) (hsk : σ₀.2 ∈ inst.skillSet ν₀.2)
    (h : ℝ → ℝ)
    (hdens : μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 (ν₀.1.val + 1)) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)))
    (hh_nonneg : ∀ θ, 0 ≤ h θ) (hh_int : Integrable h)
    (hhθ_int : Integrable (fun θ ↦ θ * h θ)) (hh_one : ∫ θ, h θ = 1) :
    HasDerivAt
      (fun τ : ℝ ↦ simplexStaffingObj inst μ demand z
        (Function.update u ν₀ (Function.update (u ν₀) σ₀ τ)))
      (-costReductionPotential inst μ demand z u ν₀ σ₀) (u ν₀ σ₀) := by
  have hd := hasDerivAt_simplexStaffingObj_coord hinst μ demand z u ν₀ σ₀ htp hsk h
    hdens hh_nonneg hh_int hhθ_int hh_one
  refine hd.congr_deriv ?_
  rw [← allocatedSkillCapacity_period_succ, costReductionPotential_apply]
  ring

/-- Continuous Fréchet differential `DΘ_z(u) : UtilizationVec inst →L[ℝ] ℝ` of
`simplexStaffingObj` at `u`. -/
noncomputable def staffingFDeriv {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) : UtilizationVec inst →L[ℝ] ℝ :=
  ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst,
    (-activeCostReductionPotential inst μ demand z u ν σ) • utilizationCoordCLM inst ν σ

/-- Action of `staffingFDeriv` on a tangent utilization vector `v : UtilizationVec inst`:
`DΘ_z(u)(v) = ∑ ν, ∑ σ, (-χ^{act}_ν(σ)) * v ν σ`. -/
theorem staffingFDeriv_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u v : UtilizationVec inst) :
    staffingFDeriv inst μ demand z u v =
      ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst,
        (-activeCostReductionPotential inst μ demand z u ν σ) * v ν σ := by
  simp only [staffingFDeriv, sum_apply, smul_apply, utilizationCoordCLM_apply, smul_eq_mul]

/-- Reindexing helper swapping project-horizon / capable-resource sums into
`(tIdx, k) : TimeResourceIdx inst` and `(p, s) : ProjectSkillIdx inst`. -/
lemma sum_projectHorizon_capableResources_eq {inst : ProjectSchedulingInstance}
    (hinst : inst.IsWellFormedInstance)
    (f : Fin inst.numProjects → ℕ → Fin inst.numSkills → Fin inst.numResources → ℝ)
    (hf_zero : ∀ p t s k, s ∉ inst.skillSet k → f p t s k = 0) :
    (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
      ∑ k ∈ inst.capableResources s, f p t s k) =
      ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst,
        if ν.1.val + 1 ∈ inst.projectHorizon σ.1 then
          f σ.1 (ν.1.val + 1) σ.2 ν.2
        else 0 := by
  have h1 : ∀ p : Fin inst.numProjects,
      (∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        ∑ k ∈ inst.capableResources s, f p t s k) =
      ∑ t ∈ Finset.Icc 1 inst.horizon,
        if t ∈ inst.projectHorizon p then
          ∑ s : Fin inst.numSkills, ∑ k ∈ inst.capableResources s, f p t s k
        else 0 := fun p ↦ by
    rw [← Finset.sum_filter,
      Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (inst.projectHorizon_subset_horizon hinst p)]
  simp_rw [h1]
  have h2 : ∀ (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills),
      (∑ k ∈ inst.capableResources s, f p t s k) = ∑ k : Fin inst.numResources, f p t s k :=
    fun p t s ↦ Finset.sum_subset (Finset.subset_univ _) fun k _hk hnot ↦
      hf_zero p t s k (by rwa [inst.mem_capableResources_iff] at hnot)
  simp_rw [h2]
  have hbij : ∀ p : Fin inst.numProjects,
      (∑ t ∈ Finset.Icc 1 inst.horizon,
        if t ∈ inst.projectHorizon p then
          ∑ s : Fin inst.numSkills, ∑ k : Fin inst.numResources, f p t s k
        else 0) =
      ∑ tIdx : Fin inst.horizon,
        if tIdx.val + 1 ∈ inst.projectHorizon p then
          ∑ s : Fin inst.numSkills, ∑ k : Fin inst.numResources, f p (tIdx.val + 1) s k
        else 0 := fun p ↦ by
    refine (Finset.sum_bij (fun (tIdx : Fin inst.horizon) _ht ↦ tIdx.val + 1)
      (fun tIdx _ht ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos tIdx.val, tIdx.isLt⟩)
      (fun a _ha b _hb hab ↦ Fin.ext (Nat.succ.inj hab))
      (fun t ht ↦ ?_) (fun _tIdx _ht ↦ rfl)).symm
    obtain ⟨ht1, hth⟩ := Finset.mem_Icc.mp ht
    exact ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add ht1).mpr (Nat.lt_add_one_of_le hth)⟩,
      Finset.mem_univ _, Nat.sub_add_cancel ht1⟩
  have hpush : ∀ (p : Fin inst.numProjects) (tIdx : Fin inst.horizon),
      (if tIdx.val + 1 ∈ inst.projectHorizon p then
        ∑ s : Fin inst.numSkills, ∑ k : Fin inst.numResources, f p (tIdx.val + 1) s k
      else 0) =
      ∑ s : Fin inst.numSkills, ∑ k : Fin inst.numResources,
        if tIdx.val + 1 ∈ inst.projectHorizon p then f p (tIdx.val + 1) s k else 0 :=
    fun p tIdx ↦ by split_ifs <;> simp
  simp_rw [hbij, hpush]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun tIdx _ht ↦ ?_
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _hp ↦ Finset.sum_comm

/-- Nonnegative utilization orthant `u ν σ ≥ 0` containing `StaffingSimplexSet inst`. -/
def NonnegUtilizationSet (inst : ProjectSchedulingInstance) : Set (UtilizationVec inst) :=
  {u | ∀ ν σ, 0 ≤ u ν σ}

/-- Definitional unfolding of `NonnegUtilizationSet`. -/
lemma nonnegUtilizationSet_def (inst : ProjectSchedulingInstance) :
    NonnegUtilizationSet inst = {u | ∀ ν σ, 0 ≤ u ν σ} := rfl

/-- Coordinate membership characterization of `NonnegUtilizationSet`. -/
@[simp, grind =]
lemma mem_nonnegUtilizationSet_iff (inst : ProjectSchedulingInstance)
    (u : UtilizationVec inst) :
    u ∈ NonnegUtilizationSet inst ↔ ∀ ν σ, 0 ≤ u ν σ := Iff.rfl

/-- Convexity of `NonnegUtilizationSet inst`. -/
theorem convex_nonnegUtilizationSet (inst : ProjectSchedulingInstance) :
    Convex ℝ (NonnegUtilizationSet inst) := by
  intro u hu w hw a b ha hb _hab ν σ
  exact add_nonneg (mul_nonneg ha (hu ν σ)) (mul_nonneg hb (hw ν σ))

/-- Inclusion `StaffingSimplexSet inst ⊆ NonnegUtilizationSet inst`. -/
theorem staffingSimplexSet_subset_nonnegUtilizationSet (inst : ProjectSchedulingInstance) :
    StaffingSimplexSet inst ⊆ NonnegUtilizationSet inst := by
  intro u hu ν σ
  exact ((mem_staffingSimplexSet_iff inst u).mp hu ν).1 σ

/-- Nonnegativity of `allocatedSkillCapacity` on `NonnegUtilizationSet inst` for well-formed
instances. -/
theorem allocatedSkillCapacity_nonneg_of_mem {inst : ProjectSchedulingInstance}
    (hinst : inst.IsWellFormedInstance) {u : UtilizationVec inst}
    (hu : u ∈ NonnegUtilizationSet inst)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) :
    0 ≤ allocatedSkillCapacity inst u p t s := by
  rw [allocatedSkillCapacity_apply]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  split_ifs with ht
  · rw [inst.mem_capableResources_iff] at hk
    exact mul_nonneg (mul_nonneg (hinst.efficiency_pos hk).le (hinst.capacity_nonneg k ht))
      (hu _ _)
  · exact le_rfl

/-- One-sided derivative within `[0, ∞)` of `periodRecourse μ 0` at every `ζ ≥ 0`, matching
`cdf (μ.map 0) ζ - 1 = 0`. -/
theorem hasDerivWithinAt_Ici_periodRecourse_zero_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ζ : ℝ} (hζ : 0 ≤ ζ) :
    HasDerivWithinAt (periodRecourse μ (0 : Ω → ℝ))
      (ProbabilityTheory.cdf (μ.map (0 : Ω → ℝ)) ζ - 1) (Set.Ici 0) ζ := by
  have hmap : μ.map (0 : Ω → ℝ) = Measure.dirac (0 : ℝ) := by
    rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl, Measure.map_const, measure_univ, one_smul]
  have hcdf : ProbabilityTheory.cdf (μ.map (0 : Ω → ℝ)) ζ - 1 = 0 := by
    rw [hmap, ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.dirac_apply' 0 measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr hζ) (1 : ℝ → ℝ≥0∞),
      Pi.one_apply, ENNReal.toReal_one, sub_self]
  rw [hcdf]
  refine (hasDerivWithinAt_const ζ (Set.Ici 0) (0 : ℝ)).congr
    (fun y (hy : 0 ≤ y) ↦ ?_) ?_
  · rw [periodRecourse_zero_eq μ y, max_eq_right (neg_nonpos.mpr hy)]
  · rw [periodRecourse_zero_eq μ ζ, max_eq_right (neg_nonpos.mpr hζ)]

private lemma staffingFDeriv_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) :
    (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
      (inst.externalCost s * (ProbabilityTheory.cdf
        (μ.map (scheduledPeriodDemand inst demand z p s t))
        (allocatedSkillCapacity inst u p t s) - 1)) •
        allocatedSkillCapacityCLM inst p t s) =
    staffingFDeriv inst μ demand z u := by
  ext v
  rw [staffingFDeriv_apply]
  simp only [sum_apply, smul_apply, allocatedSkillCapacityCLM_apply, smul_eq_mul,
    allocatedSkillCapacity_apply]
  have hsplit : ∀ (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills),
      inst.externalCost s * (ProbabilityTheory.cdf
        (μ.map (scheduledPeriodDemand inst demand z p s t))
        (∑ k ∈ inst.capableResources s,
          if ht : t ∈ Finset.Icc 1 inst.horizon then
            inst.efficiency s k * inst.capacity k t *
              u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
          else 0) - 1) *
        (∑ k ∈ inst.capableResources s,
          if ht : t ∈ Finset.Icc 1 inst.horizon then
            inst.efficiency s k * inst.capacity k t *
              v ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
          else 0) =
      ∑ k ∈ inst.capableResources s,
        inst.externalCost s * (ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z p s t))
          (allocatedSkillCapacity inst u p t s) - 1) *
          (if ht : t ∈ Finset.Icc 1 inst.horizon then
            inst.efficiency s k * inst.capacity k t *
              v ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
          else 0) := fun p t s ↦ by
    rw [allocatedSkillCapacity_apply, Finset.mul_sum]
  simp_rw [hsplit]
  rw [sum_projectHorizon_capableResources_eq hinst _ (fun p t s k hnot ↦ by
    simp [hinst.efficiency_eq_zero hnot])]
  refine Finset.sum_congr rfl fun ν _hν ↦ Finset.sum_congr rfl fun σ _hσ ↦ ?_
  rw [activeCostReductionPotential_apply]
  have ht1 : ν.1.val + 1 ∈ Finset.Icc 1 inst.horizon :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos ν.1.val, ν.1.isLt⟩
  split_ifs with htp
  · rw [costReductionPotential_apply]
    have hidx : (⟨⟨ν.1.val + 1 - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht1).1).mpr
        (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht1).2)⟩, ν.2⟩ :
        TimeResourceIdx inst) = ν := by
      ext <;> simp
    rw [hidx]
    ring
  · ring

/-- Fréchet differentiability within `NonnegUtilizationSet inst` of
`simplexStaffingObj inst μ demand z` at `u ∈ NonnegUtilizationSet inst`, allowing both
active-period Lebesgue densities and inactive periods (`scheduledPeriodDemand ... = 0`). -/
theorem hasFDerivWithinAt_simplexStaffingObj_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    {u : UtilizationVec inst} (hu : u ∈ NonnegUtilizationSet inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1) :
    HasFDerivWithinAt (simplexStaffingObj inst μ demand z)
      (staffingFDeriv inst μ demand z u) (NonnegUtilizationSet inst) u := by
  have hterm : ∀ (p : Fin inst.numProjects) (t : ℕ), t ∈ inst.projectHorizon p →
      ∀ (s : Fin inst.numSkills),
        HasFDerivWithinAt
          (fun w : UtilizationVec inst ↦ inst.externalCost s *
            periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
              (allocatedSkillCapacityCLM inst p t s w))
          ((inst.externalCost s * (ProbabilityTheory.cdf
            (μ.map (scheduledPeriodDemand inst demand z p s t))
            (allocatedSkillCapacity inst u p t s) - 1)) •
            allocatedSkillCapacityCLM inst p t s)
          (NonnegUtilizationSet inst) u := by
    intro p t htp s
    have hmaps : MapsTo (allocatedSkillCapacityCLM inst p t s)
        (NonnegUtilizationSet inst) (Set.Ici (0 : ℝ)) := fun w hw ↦ by
      rw [allocatedSkillCapacityCLM_apply]
      exact allocatedSkillCapacity_nonneg_of_mem hinst hw p t s
    have hderiv : HasDerivWithinAt
        (periodRecourse μ (scheduledPeriodDemand inst demand z p s t))
        (ProbabilityTheory.cdf (μ.map (scheduledPeriodDemand inst demand z p s t))
          (allocatedSkillCapacityCLM inst p t s u) - 1)
        (Set.Ici (0 : ℝ)) (allocatedSkillCapacityCLM inst p t s u) := by
      rcases hdens p t htp s with hD0 | ⟨h, hμ, hh0, hhint, hhθ, hh1⟩
      · rw [hD0, allocatedSkillCapacityCLM_apply]
        exact hasDerivWithinAt_Ici_periodRecourse_zero_of_nonneg μ
          (allocatedSkillCapacity_nonneg_of_mem hinst hu p t s)
      · exact (hasDerivAt_periodRecourse_of_density μ (scheduledPeriodDemand inst demand z p s t)
          h hμ hh0 hhint hhθ hh1 (allocatedSkillCapacityCLM inst p t s u)).hasDerivWithinAt
    have hcomp := (HasDerivWithinAt.comp_hasFDerivWithinAt u hderiv
      (allocatedSkillCapacityCLM inst p t s).hasFDerivWithinAt hmaps).const_smul
        (inst.externalCost s)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, allocatedSkillCapacityCLM_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivWithinAt
      (fun w : UtilizationVec inst ↦
        ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
          inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
            (allocatedSkillCapacityCLM inst p t s w))
      (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        (inst.externalCost s * (ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z p s t))
          (allocatedSkillCapacity inst u p t s) - 1)) •
          allocatedSkillCapacityCLM inst p t s)
      (NonnegUtilizationSet inst) u :=
    HasFDerivWithinAt.fun_sum fun p _hp ↦
      HasFDerivWithinAt.fun_sum fun t ht ↦
        HasFDerivWithinAt.fun_sum fun s _hs ↦ hterm p t ht s
  have hfn_eq : (fun w : UtilizationVec inst ↦
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
          (allocatedSkillCapacityCLM inst p t s w)) =
      simplexStaffingObj inst μ demand z := by
    ext w
    simp_rw [allocatedSkillCapacityCLM_apply, simplexStaffingObj_eq_sum_allocatedSkillCapacity]
  rwa [hfn_eq, staffingFDeriv_eq_sum hinst] at hsum

/-- Fréchet differentiability within `StaffingSimplexSet inst` of
`simplexStaffingObj inst μ demand z` at every `u ∈ StaffingSimplexSet inst`, allowing both
active-period Lebesgue densities and inactive periods (`scheduledPeriodDemand ... = 0`). -/
theorem hasFDerivWithinAt_simplexStaffingObj {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    {u : UtilizationVec inst} (hu : u ∈ StaffingSimplexSet inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1) :
    HasFDerivWithinAt (simplexStaffingObj inst μ demand z)
      (staffingFDeriv inst μ demand z u) (StaffingSimplexSet inst) u :=
  (hasFDerivWithinAt_simplexStaffingObj_nonneg hinst μ demand z
    (staffingSimplexSet_subset_nonnegUtilizationSet inst hu) hdens).mono
    (staffingSimplexSet_subset_nonnegUtilizationSet inst)

/-- Full ambient Fréchet differentiability `HasFDerivAt` of `simplexStaffingObj inst μ demand z`
at `u` under active-period Lebesgue densities or strictly positive capacity allocation
`0 < allocatedSkillCapacity inst u p t s` on inactive periods. -/
theorem hasFDerivAt_simplexStaffingObj {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        (scheduledPeriodDemand inst demand z p s t = 0 ∧
          0 < allocatedSkillCapacity inst u p t s) ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1) :
    HasFDerivAt (simplexStaffingObj inst μ demand z) (staffingFDeriv inst μ demand z u) u := by
  have hterm : ∀ (p : Fin inst.numProjects) (t : ℕ), t ∈ inst.projectHorizon p →
      ∀ (s : Fin inst.numSkills),
        HasFDerivAt
          (fun w : UtilizationVec inst ↦ inst.externalCost s *
            periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
              (allocatedSkillCapacityCLM inst p t s w))
          ((inst.externalCost s * (ProbabilityTheory.cdf
            (μ.map (scheduledPeriodDemand inst demand z p s t))
            (allocatedSkillCapacity inst u p t s) - 1)) •
            allocatedSkillCapacityCLM inst p t s)
          u := by
    intro p t htp s
    have hderiv : HasDerivAt
        (periodRecourse μ (scheduledPeriodDemand inst demand z p s t))
        (ProbabilityTheory.cdf (μ.map (scheduledPeriodDemand inst demand z p s t))
          (allocatedSkillCapacityCLM inst p t s u) - 1)
        (allocatedSkillCapacityCLM inst p t s u) := by
      rcases hdens p t htp s with ⟨hD0, hpos⟩ | ⟨h, hμ, hh0, hhint, hhθ, hh1⟩
      · rw [hD0, allocatedSkillCapacityCLM_apply]
        exact hasDerivAt_periodRecourse_zero_of_pos μ hpos
      · exact hasDerivAt_periodRecourse_of_density μ (scheduledPeriodDemand inst demand z p s t)
          h hμ hh0 hhint hhθ hh1 (allocatedSkillCapacityCLM inst p t s u)
    have hcomp := (hderiv.hasFDerivAt.comp u
      (allocatedSkillCapacityCLM inst p t s).hasFDerivAt).const_smul (inst.externalCost s)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, allocatedSkillCapacityCLM_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt
      (fun w : UtilizationVec inst ↦
        ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
          inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
            (allocatedSkillCapacityCLM inst p t s w))
      (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        (inst.externalCost s * (ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z p s t))
          (allocatedSkillCapacity inst u p t s) - 1)) •
          allocatedSkillCapacityCLM inst p t s)
      u :=
    HasFDerivAt.fun_sum fun p _hp ↦
      HasFDerivAt.fun_sum fun t ht ↦
        HasFDerivAt.fun_sum fun s _hs ↦ hterm p t ht s
  have hfn_eq : (fun w : UtilizationVec inst ↦
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
          (allocatedSkillCapacityCLM inst p t s w)) =
      simplexStaffingObj inst μ demand z := by
    ext w
    simp_rw [allocatedSkillCapacityCLM_apply, simplexStaffingObj_eq_sum_allocatedSkillCapacity]
  rwa [hfn_eq, staffingFDeriv_eq_sum hinst] at hsum

/-- First-order convexity supporting-hyperplane underestimator on `NonnegUtilizationSet inst` for
`simplexStaffingObj`: `Θ_z(y) + DΘ_z(y)(w - y) ≤ Θ_z(w)`. -/
theorem simplexStaffingObj_add_fderiv_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    {y w : UtilizationVec inst}
    (hy : y ∈ NonnegUtilizationSet inst) (hw : w ∈ NonnegUtilizationSet inst) :
    simplexStaffingObj inst μ demand z y +
      (staffingFDeriv inst μ demand z y).toLinearMap (w - y) ≤
      simplexStaffingObj inst μ demand z w := by
  have hconv := convexOn_simplexStaffingObj hinst μ demand hint z
  have hdf := hasFDerivWithinAt_simplexStaffingObj_nonneg hinst μ demand z hy hdens
  have hd : Tendsto (fun t : ℝ ↦ t • (w - y)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • (w - y) ∈ NonnegUtilizationSet inst := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hpt : y + t • (w - y) = (1 - t) • y + t • w := by module
    rw [hpt]
    exact convex_nonnegUtilizationSet inst hy hw (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
  have hslope : Tendsto
      (fun t : ℝ ↦ t⁻¹ * (simplexStaffingObj inst μ demand z (y + t • (w - y)) -
        simplexStaffingObj inst μ demand z y))
      (𝓝[>] 0) (𝓝 ((staffingFDeriv inst μ demand z y) (w - y))) := by
    refine hdf.lim hd hmem (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (inv_smul_smul₀ ht.ne' (w - y)).symm
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (simplexStaffingObj inst μ demand z (y + t • (w - y)) -
        simplexStaffingObj inst μ demand z y) ≤
      simplexStaffingObj inst μ demand z w - simplexStaffingObj inst μ demand z y := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hpt : y + t • (w - y) = (1 - t) • y + t • w := by module
    have hj := hconv.2 (Set.mem_univ y) (Set.mem_univ w) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hj
    have hle : simplexStaffingObj inst μ demand z (y + t • (w - y)) -
        simplexStaffingObj inst μ demand z y ≤
        t * (simplexStaffingObj inst μ demand z w - simplexStaffingObj inst μ demand z y) := by
      linarith
    rw [inv_mul_le_iff₀ ht.1]
    exact hle
  have hlim_le : (staffingFDeriv inst μ demand z y) (w - y) ≤
      simplexStaffingObj inst μ demand z w - simplexStaffingObj inst μ demand z y :=
    le_of_tendsto hslope hev
  change simplexStaffingObj inst μ demand z y + (staffingFDeriv inst μ demand z y) (w - y) ≤
    simplexStaffingObj inst μ demand z w
  linarith

/-- First-order convexity supporting-hyperplane underestimator on `StaffingSimplexSet inst` for
`simplexStaffingObj`: `Θ_z(y) + DΘ_z(y)(w - y) ≤ Θ_z(w)`. -/
theorem simplexStaffingObj_add_fderiv_le {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    {y w : UtilizationVec inst}
    (hy : y ∈ StaffingSimplexSet inst) (hw : w ∈ StaffingSimplexSet inst) :
    simplexStaffingObj inst μ demand z y +
      (staffingFDeriv inst μ demand z y).toLinearMap (w - y) ≤
      simplexStaffingObj inst μ demand z w :=
  simplexStaffingObj_add_fderiv_le_of_nonneg hinst μ demand hint z hdens
    (staffingSimplexSet_subset_nonnegUtilizationSet inst hy)
    (staffingSimplexSet_subset_nonnegUtilizationSet inst hw)

end CostReductionAndDifferential

/-! ### 2. Basic Frank–Wolfe algorithm (Algorithm 1) -/

section BasicFrankWolfe

/-- Columnwise Frank–Wolfe argmax selection `σ*(ν) = (p*(ν), s*(ν)) ∈ argmax_{p,s} χ^{act}_ν(p,s)`
maximizing `activeCostReductionPotential` for time-resource pair `ν`. -/
noncomputable def fwColumnArgmax {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) : ProjectSkillIdx inst :=
  (Finset.exists_max_image Finset.univ
    (activeCostReductionPotential inst μ demand z u ν)
    ⟨(⟨0, hproj⟩, ⟨0, hskill⟩), Finset.mem_univ _⟩).choose

/-- Optimality of `fwColumnArgmax` over all project-skill pairs `σ : ProjectSkillIdx inst`. -/
theorem le_activeCostReductionPotential_fwColumnArgmax {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst) :
    activeCostReductionPotential inst μ demand z u ν σ ≤
      activeCostReductionPotential inst μ demand z u ν
        (fwColumnArgmax inst hproj hskill μ demand z u ν) :=
  (Finset.exists_max_image Finset.univ
    (activeCostReductionPotential inst μ demand z u ν)
    ⟨(⟨0, hproj⟩, ⟨0, hskill⟩), Finset.mem_univ _⟩).choose_spec.2 σ (Finset.mem_univ σ)

/-- Restriction of the column argmax to active tuples `(t ∈ [ES_p, LF_p] ∧ s ∈ S_k)`: whenever at
least one active project-skill pair exists for `(t, k) = ν`, an active pair achieves the full
global maximum potential. -/
theorem exists_active_argmax_eq_fwColumnArgmax {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (hact : ∃ σ₀ : ProjectSkillIdx inst,
      ν.1.val + 1 ∈ inst.projectHorizon σ₀.1 ∧ σ₀.2 ∈ inst.skillSet ν.2) :
    ∃ σStar : ProjectSkillIdx inst,
      ν.1.val + 1 ∈ inst.projectHorizon σStar.1 ∧
      σStar.2 ∈ inst.skillSet ν.2 ∧
      activeCostReductionPotential inst μ demand z u ν σStar =
        activeCostReductionPotential inst μ demand z u ν
          (fwColumnArgmax inst hproj hskill μ demand z u ν) := by
  let σMax := fwColumnArgmax inst hproj hskill μ demand z u ν
  by_cases hmem : ν.1.val + 1 ∈ inst.projectHorizon σMax.1 ∧ σMax.2 ∈ inst.skillSet ν.2
  · exact ⟨σMax, hmem.1, hmem.2, rfl⟩
  · obtain ⟨σ₀, htp₀, hsk₀⟩ := hact
    have hmax0 : activeCostReductionPotential inst μ demand z u ν σMax = 0 := by
      rw [not_and_or] at hmem
      rcases hmem with hnot_t | hnot_s
      · rw [activeCostReductionPotential_apply]
        split_ifs
        rfl
      · rw [activeCostReductionPotential_apply]
        split_ifs
        · exact costReductionPotential_eq_zero_of_notMem_skillSet hinst μ demand z u ν σMax hnot_s
        · rfl
    have hle : activeCostReductionPotential inst μ demand z u ν σ₀ ≤
        activeCostReductionPotential inst μ demand z u ν σMax :=
      le_activeCostReductionPotential_fwColumnArgmax inst hproj hskill μ demand z u ν σ₀
    have hge : 0 ≤ activeCostReductionPotential inst μ demand z u ν σ₀ :=
      activeCostReductionPotential_nonneg hinst μ demand z u ν σ₀
    exact ⟨σ₀, htp₀, hsk₀, by linarith⟩

/-- Scheduled-activity loop-filter equivalence (`∑_q z_{pqt} > 0` and `s ∈ S_k`): for any
feasible schedule `z` and `u ∈ NonnegUtilizationSet inst`, whenever some `(p, s)` has positive
scheduled activity sum in period `t = ν.1.val + 1` and `s ∈ S_k`, such a pair achieves the full
column maximum of `activeCostReductionPotential`. -/
theorem exists_scheduled_argmax_eq_fwColumnArgmax {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    {z : ScheduleVec inst} (hz : inst.IsFeasibleSchedule z)
    {u : UtilizationVec inst} (hu : u ∈ NonnegUtilizationSet inst) (ν : TimeResourceIdx inst)
    (hsched : ∃ σ₀ : ProjectSkillIdx inst,
      0 < ∑ q ∈ inst.eligibleActivities σ₀.1 (ν.1.val + 1), z σ₀.1 q (ν.1.val + 1) ∧
        σ₀.2 ∈ inst.skillSet ν.2) :
    ∃ σStar : ProjectSkillIdx inst,
      0 < ∑ q ∈ inst.eligibleActivities σStar.1 (ν.1.val + 1), z σStar.1 q (ν.1.val + 1) ∧
      σStar.2 ∈ inst.skillSet ν.2 ∧
      costReductionPotential inst μ demand z u ν σStar =
        activeCostReductionPotential inst μ demand z u ν
          (fwColumnArgmax inst hproj hskill μ demand z u ν) := by
  let t := ν.1.val + 1
  have hmem_hor : ∀ p : Fin inst.numProjects,
      0 < ∑ q ∈ inst.eligibleActivities p t, z p q t → t ∈ inst.projectHorizon p := fun p hpos ↦ by
    obtain ⟨q, hq, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact inst.activityWindow_subset_projectHorizon p q
      ((inst.mem_eligibleActivities_iff p t q).mp hq)
  let σMax := fwColumnArgmax inst hproj hskill μ demand z u ν
  by_cases hok : 0 < ∑ q ∈ inst.eligibleActivities σMax.1 t, z σMax.1 q t ∧
      σMax.2 ∈ inst.skillSet ν.2
  · exact ⟨σMax, hok.1, hok.2,
      (ite_eq_left_iff.mpr fun hc ↦ absurd (hmem_hor σMax.1 hok.1) hc).symm⟩
  · obtain ⟨σ₀, hpos₀, hsk₀⟩ := hsched
    have hmax0 : activeCostReductionPotential inst μ demand z u ν σMax = 0 := by
      rw [activeCostReductionPotential_apply]
      split_ifs with htp
      · by_cases hsk : σMax.2 ∈ inst.skillSet ν.2
        · have hnp : ¬ 0 < ∑ q ∈ inst.eligibleActivities σMax.1 t, z σMax.1 q t :=
            fun hp ↦ hok ⟨hp, hsk⟩
          let Z := (feasibleScheduleEquiv inst ⟨z, hz⟩).1
          have hzeq : z = scheduleVecOfMatrix inst Z :=
            (scheduleVecOfMatrix_scheduleMatrixOfVec hz).symm
          have hnone : ∀ q : Fin (inst.duration σMax.1), Z σMax.1 q ≠ t := fun q hq ↦ hnp (by
            have hqm : q ∈ inst.eligibleActivities σMax.1 t :=
              (inst.mem_eligibleActivities_iff σMax.1 t q).mpr
                (hq ▸ (feasibleScheduleEquiv inst ⟨z, hz⟩).2.mem_activityWindow σMax.1 q)
            have h1 : (1 : ℝ) ≤ ∑ q' ∈ inst.eligibleActivities σMax.1 t, z σMax.1 q' t := by
              rw [hzeq]
              refine le_trans (by simp [scheduleVecOfMatrix_apply, hq])
                (Finset.single_le_sum (fun q' _ ↦ by
                  simp only [scheduleVecOfMatrix_apply]; split_ifs <;> norm_num) hqm)
            linarith)
          rw [hzeq]
          exact costReductionPotential_eq_zero_of_inactive_period inst μ demand Z u ν σMax hnone
            (allocatedSkillCapacity_nonneg_of_mem hinst hu σMax.1 t σMax.2)
        · exact costReductionPotential_eq_zero_of_notMem_skillSet hinst μ demand z u ν σMax hsk
      · rfl
    have hle := le_activeCostReductionPotential_fwColumnArgmax inst hproj hskill μ demand z u ν σ₀
    have hge := activeCostReductionPotential_nonneg hinst μ demand z u ν σ₀
    have hact₀ : activeCostReductionPotential inst μ demand z u ν σ₀ =
        costReductionPotential inst μ demand z u ν σ₀ :=
      ite_eq_left_iff.mpr fun hc ↦ absurd (hmem_hor σ₀.1 hpos₀) hc
    exact ⟨σ₀, hpos₀, hsk₀, by linarith⟩

/-- Extreme-point target utilization matrix `g = (e_{σ*(1)}, ..., e_{σ*(L)})` assigning each
column `ν` to the unit basis vector at `fwColumnArgmax`. -/
noncomputable def basicFrankWolfeTarget {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) : UtilizationVec inst :=
  fun ν ↦ Pi.single (fwColumnArgmax inst hproj hskill μ demand z u ν) (1 : ℝ)

lemma basicFrankWolfeTarget_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (u : UtilizationVec inst) :
    basicFrankWolfeTarget inst hproj hskill μ demand z u =
      fun ν ↦ Pi.single (fwColumnArgmax inst hproj hskill μ demand z u ν) (1 : ℝ) := rfl

@[simp, grind =]
lemma basicFrankWolfeTarget_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (u : UtilizationVec inst) (ν : TimeResourceIdx inst) :
    basicFrankWolfeTarget inst hproj hskill μ demand z u ν =
      Pi.single (fwColumnArgmax inst hproj hskill μ demand z u ν) (1 : ℝ) := rfl

/-- Feasibility of `basicFrankWolfeTarget` in `StaffingSimplexSet inst`. -/
theorem basicFrankWolfeTarget_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) :
    basicFrankWolfeTarget inst hproj hskill μ demand z u ∈ StaffingSimplexSet inst := by
  rw [staffingSimplexSet_def, Set.mem_pi]
  intro ν _hν
  exact pi_single_mem_stdSimplex inst (fwColumnArgmax inst hproj hskill μ demand z u ν)

/-- Exact product-simplex linear minimization optimality of `basicFrankWolfeTarget`:
`DΘ_z(u)(g) ≤ DΘ_z(u)(r)` for every `r ∈ StaffingSimplexSet inst`. -/
theorem staffingFDeriv_basicFrankWolfeTarget_le {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) {r : UtilizationVec inst} (hr : r ∈ StaffingSimplexSet inst) :
    (staffingFDeriv inst μ demand z u).toLinearMap
        (basicFrankWolfeTarget inst hproj hskill μ demand z u) ≤
      (staffingFDeriv inst μ demand z u).toLinearMap r := by
  change staffingFDeriv inst μ demand z u
      (basicFrankWolfeTarget inst hproj hskill μ demand z u) ≤
    staffingFDeriv inst μ demand z u r
  rw [staffingFDeriv_apply, staffingFDeriv_apply]
  have hmin : ∀ ν σ,
      (-activeCostReductionPotential inst μ demand z u ν
        (fwColumnArgmax inst hproj hskill μ demand z u ν)) ≤
      (-activeCostReductionPotential inst μ demand z u ν σ) := fun ν σ ↦
    neg_le_neg (le_activeCostReductionPotential_fwColumnArgmax inst hproj hskill μ demand z u ν σ)
  obtain ⟨_, hval, hbound, _⟩ := linearization_sum_eq_sum_min inst
    (fun ν σ ↦ -activeCostReductionPotential inst μ demand z u ν σ)
    (fwColumnArgmax inst hproj hskill μ demand z u) hmin
  rw [basicFrankWolfeTarget_def]
  exact hval.trans_le (hbound r hr)

/-- Duality-gap attainment at `basicFrankWolfeTarget`:
`DΘ_z(u)(u - g) = TauCeti.frankWolfeGap (StaffingSimplexSet inst) ... u`. -/
theorem staffingFDeriv_sub_basicFrankWolfeTarget_eq_gap {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) :
    (staffingFDeriv inst μ demand z u).toLinearMap
        (u - basicFrankWolfeTarget inst hproj hskill μ demand z u) =
      TauCeti.frankWolfeGap (StaffingSimplexSet inst)
        (fun y ↦ (staffingFDeriv inst μ demand z y).toLinearMap) u := by
  have hbdd : BddAbove ((fun s ↦ (staffingFDeriv inst μ demand z u).toLinearMap (u - s)) ''
      StaffingSimplexSet inst) :=
    ⟨(staffingFDeriv inst μ demand z u).toLinearMap
      (u - basicFrankWolfeTarget inst hproj hskill μ demand z u), by
      rintro _ ⟨s, hs, rfl⟩
      have hle : staffingFDeriv inst μ demand z u
          (basicFrankWolfeTarget inst hproj hskill μ demand z u) ≤
          staffingFDeriv inst μ demand z u s :=
        staffingFDeriv_basicFrankWolfeTarget_le inst hproj hskill μ demand z u hs
      simp only [ContinuousLinearMap.coe_coe, map_sub]
      linarith⟩
  exact le_antisymm
    (TauCeti.le_frankWolfeGap (df := fun y ↦ (staffingFDeriv inst μ demand z y).toLinearMap)
      hbdd (basicFrankWolfeTarget_mem_staffingSimplexSet inst hproj hskill μ demand z u))
    ((TauCeti.frankWolfeGap_le_iff (df := fun y ↦ (staffingFDeriv inst μ demand z y).toLinearMap)
      ⟨basicFrankWolfeTarget inst hproj hskill μ demand z u,
        basicFrankWolfeTarget_mem_staffingSimplexSet inst hproj hskill μ demand z u⟩ hbdd).2
      fun s hs ↦ by
        have hle : staffingFDeriv inst μ demand z u
            (basicFrankWolfeTarget inst hproj hskill μ demand z u) ≤
            staffingFDeriv inst μ demand z u s :=
          staffingFDeriv_basicFrankWolfeTarget_le inst hproj hskill μ demand z u hs
        simp only [ContinuousLinearMap.coe_coe, map_sub]
        linarith)

/-- Simultaneous conditional-gradient step `(1 - ϑ) • u + ϑ • g` toward `basicFrankWolfeTarget`
parameterized by step-size rule `stepRule k u g ∈ [0, 1]`. -/
noncomputable def basicFrankWolfeStep {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (k : ℕ) (u : UtilizationVec inst) : UtilizationVec inst :=
  let g := basicFrankWolfeTarget inst hproj hskill μ demand z u
  let ϑ := stepRule k u g
  (1 - ϑ) • u + ϑ • g

lemma basicFrankWolfeStep_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (k : ℕ) (u : UtilizationVec inst) :
    basicFrankWolfeStep inst hproj hskill μ demand z stepRule k u =
      (1 - stepRule k u (basicFrankWolfeTarget inst hproj hskill μ demand z u)) • u +
        stepRule k u (basicFrankWolfeTarget inst hproj hskill μ demand z u) •
          basicFrankWolfeTarget inst hproj hskill μ demand z u := rfl

/-- Trajectory generated by iterating `basicFrankWolfeStep` from initial utilization `u₀`. -/
noncomputable def basicFrankWolfeIter {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (u₀ : UtilizationVec inst) : ℕ → UtilizationVec inst
  | 0 => u₀
  | k + 1 => basicFrankWolfeStep inst hproj hskill μ demand z stepRule k
      (basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀ k)

@[simp, grind =]
lemma basicFrankWolfeIter_zero {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (u₀ : UtilizationVec inst) :
    basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀ 0 = u₀ := rfl

@[simp, grind =]
lemma basicFrankWolfeIter_succ {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (u₀ : UtilizationVec inst) (k : ℕ) :
    basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀ (k + 1) =
      basicFrankWolfeStep inst hproj hskill μ demand z stepRule k
        (basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀ k) := rfl

/-- One-step feasibility preservation in `StaffingSimplexSet inst` for `basicFrankWolfeStep`. -/
theorem basicFrankWolfeStep_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (k : ℕ) {u : UtilizationVec inst} (hu : u ∈ StaffingSimplexSet inst)
    (hϑ : stepRule k u (basicFrankWolfeTarget inst hproj hskill μ demand z u) ∈ Set.Icc (0 : ℝ) 1) :
    basicFrankWolfeStep inst hproj hskill μ demand z stepRule k u ∈ StaffingSimplexSet inst := by
  rw [basicFrankWolfeStep_def]
  exact convex_staffingSimplexSet inst hu
    (basicFrankWolfeTarget_mem_staffingSimplexSet inst hproj hskill μ demand z u)
    (sub_nonneg.mpr hϑ.2) hϑ.1 (sub_add_cancel 1 _)

/-- Trajectory feasibility invariance in `StaffingSimplexSet inst` for `basicFrankWolfeIter`. -/
theorem basicFrankWolfeIter_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (hstep : ∀ k u g, stepRule k u g ∈ Set.Icc (0 : ℝ) 1)
    {u₀ : UtilizationVec inst} (hu₀ : u₀ ∈ StaffingSimplexSet inst) (k : ℕ) :
    basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀ k ∈ StaffingSimplexSet inst := by
  induction k with
  | zero => exact hu₀
  | succ n ihn =>
    rw [basicFrankWolfeIter_succ]
    exact basicFrankWolfeStep_mem_staffingSimplexSet inst hproj hskill μ demand z stepRule n ihn
      (hstep n _ _)

/-- Monotone descent of `simplexStaffingObj` under `basicFrankWolfeStep` whenever `stepRule`
selects an exact line-search minimizer on `[0, 1]`. -/
theorem simplexStaffingObj_basicFrankWolfeStep_le {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (k : ℕ) (u : UtilizationVec inst)
    (hmin : IsMinOn
      (fun ϑ : ℝ ↦ simplexStaffingObj inst μ demand z
        ((1 - ϑ) • u + ϑ • basicFrankWolfeTarget inst hproj hskill μ demand z u))
      (Set.Icc (0 : ℝ) 1)
      (stepRule k u (basicFrankWolfeTarget inst hproj hskill μ demand z u))) :
    simplexStaffingObj inst μ demand z
        (basicFrankWolfeStep inst hproj hskill μ demand z stepRule k u) ≤
      simplexStaffingObj inst μ demand z u := by
  rw [basicFrankWolfeStep_def]
  have h0 := hmin ⟨le_rfl, zero_le_one⟩
  simpa using h0

end BasicFrankWolfe

/-! ### 3. Modified Gauss–Seidel Frank–Wolfe algorithm -/

section ModifiedFrankWolfe

/-- Single-column target matrix obtained from `u` by replacing only column `ν` with the unit
basis vector `Pi.single (fwColumnArgmax ... u ν) 1`. -/
noncomputable def modifiedFrankWolfeTargetCol {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν : TimeResourceIdx inst) : UtilizationVec inst :=
  Function.update u ν (Pi.single (fwColumnArgmax inst hproj hskill μ demand z u ν) (1 : ℝ))

lemma modifiedFrankWolfeTargetCol_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (u : UtilizationVec inst) (ν : TimeResourceIdx inst) :
    modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν =
      Function.update u ν (Pi.single (fwColumnArgmax inst hproj hskill μ demand z u ν) (1 : ℝ)) :=
  rfl

/-- Feasibility of `modifiedFrankWolfeTargetCol` in `StaffingSimplexSet inst`. -/
theorem modifiedFrankWolfeTargetCol_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) {u : UtilizationVec inst} (hu : u ∈ StaffingSimplexSet inst)
    (ν : TimeResourceIdx inst) :
    modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν ∈ StaffingSimplexSet inst := by
  rw [staffingSimplexSet_def, Set.mem_pi] at hu ⊢
  intro ν' _hν'
  rw [modifiedFrankWolfeTargetCol_def]
  by_cases heq : ν' = ν
  · subst heq; rw [Function.update_self]
    exact pi_single_mem_stdSimplex inst (fwColumnArgmax inst hproj hskill μ demand z u ν')
  · rw [Function.update_of_ne heq]; exact hu ν' (Set.mem_univ ν')

/-- Immediate single-column convex-combination update `(1 - ϑ) • u + ϑ • g` toward
`modifiedFrankWolfeTargetCol`. -/
noncomputable def modifiedFrankWolfeColUpdate {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (k : ℕ) (u : UtilizationVec inst) (ν : TimeResourceIdx inst) : UtilizationVec inst :=
  let g := modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν
  let ϑ := colStepRule k u g ν
  (1 - ϑ) • u + ϑ • g

lemma modifiedFrankWolfeColUpdate_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (k : ℕ) (u : UtilizationVec inst) (ν : TimeResourceIdx inst) :
    modifiedFrankWolfeColUpdate inst hproj hskill μ demand z colStepRule k u ν =
      (1 - colStepRule k u (modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν) ν) • u +
        colStepRule k u (modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν) ν •
          modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν := rfl

/-- Single-column feasibility preservation in `StaffingSimplexSet inst` for
`modifiedFrankWolfeColUpdate`. -/
theorem modifiedFrankWolfeColUpdate_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (k : ℕ) {u : UtilizationVec inst} (hu : u ∈ StaffingSimplexSet inst)
    (ν : TimeResourceIdx inst)
    (hϑ : colStepRule k u (modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν) ν ∈
      Set.Icc (0 : ℝ) 1) :
    modifiedFrankWolfeColUpdate inst hproj hskill μ demand z colStepRule k u ν ∈
      StaffingSimplexSet inst := by
  rw [modifiedFrankWolfeColUpdate_def]
  exact convex_staffingSimplexSet inst hu
    (modifiedFrankWolfeTargetCol_mem_staffingSimplexSet inst hproj hskill μ demand z hu ν)
    (sub_nonneg.mpr hϑ.2) hϑ.1 (sub_add_cancel 1 _)

/-- Monotone descent of `simplexStaffingObj` under `modifiedFrankWolfeColUpdate` whenever
`colStepRule` selects an exact line-search minimizer of `simplexStaffingObj` on `[0, 1]`. -/
theorem simplexStaffingObj_modifiedFrankWolfeColUpdate_le {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (k : ℕ) (u : UtilizationVec inst) (ν : TimeResourceIdx inst)
    (hmin : IsMinOn
      (fun ϑ : ℝ ↦ simplexStaffingObj inst μ demand z
        ((1 - ϑ) • u + ϑ • modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν))
      (Set.Icc (0 : ℝ) 1)
      (colStepRule k u (modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν) ν)) :
    simplexStaffingObj inst μ demand z
        (modifiedFrankWolfeColUpdate inst hproj hskill μ demand z colStepRule k u ν) ≤
      simplexStaffingObj inst μ demand z u := by
  rw [modifiedFrankWolfeColUpdate_def]
  simpa using hmin ⟨le_rfl, zero_le_one⟩

/-- Full Gauss–Seidel sweep over an ordered list of time-resource pairs `cols`. -/
noncomputable def modifiedFrankWolfeSweep {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (k : ℕ) (cols : List (TimeResourceIdx inst)) (u : UtilizationVec inst) :
    UtilizationVec inst :=
  cols.foldl (modifiedFrankWolfeColUpdate inst hproj hskill μ demand z colStepRule k) u

/-- Feasibility preservation of `modifiedFrankWolfeSweep` across any column list `cols`. -/
theorem modifiedFrankWolfeSweep_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (hstep : ∀ k u g ν, colStepRule k u g ν ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (cols : List (TimeResourceIdx inst))
    {u : UtilizationVec inst} (hu : u ∈ StaffingSimplexSet inst) :
    modifiedFrankWolfeSweep inst hproj hskill μ demand z colStepRule k cols u ∈
      StaffingSimplexSet inst := by
  induction cols generalizing u with
  | nil => exact hu
  | cons ν rest ih =>
    simp only [modifiedFrankWolfeSweep, List.foldl_cons]
    exact ih (modifiedFrankWolfeColUpdate_mem_staffingSimplexSet inst hproj hskill μ demand z
      colStepRule k hu ν (hstep k _ _ ν))

/-- Monotone descent of `simplexStaffingObj` across a full `modifiedFrankWolfeSweep` under exact
segment line search. -/
theorem simplexStaffingObj_modifiedFrankWolfeSweep_le {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (hmin : ∀ k u ν, IsMinOn
      (fun ϑ : ℝ ↦ simplexStaffingObj inst μ demand z
        ((1 - ϑ) • u + ϑ • modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν))
      (Set.Icc (0 : ℝ) 1)
      (colStepRule k u (modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν) ν))
    (k : ℕ) (cols : List (TimeResourceIdx inst)) (u : UtilizationVec inst) :
    simplexStaffingObj inst μ demand z
        (modifiedFrankWolfeSweep inst hproj hskill μ demand z colStepRule k cols u) ≤
      simplexStaffingObj inst μ demand z u := by
  induction cols generalizing u with
  | nil => exact le_rfl
  | cons ν rest ih =>
    simp only [modifiedFrankWolfeSweep, List.foldl_cons]
    exact (ih _).trans (simplexStaffingObj_modifiedFrankWolfeColUpdate_le inst hproj hskill μ
      demand z colStepRule k u ν (hmin k u ν))

/-- Outer iteration trajectory of `modifiedFrankWolfeSweep` starting from `u₀`. -/
noncomputable def modifiedFrankWolfeIter {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (cols : List (TimeResourceIdx inst)) (u₀ : UtilizationVec inst) :
    ℕ → UtilizationVec inst
  | 0 => u₀
  | k + 1 => modifiedFrankWolfeSweep inst hproj hskill μ demand z colStepRule k cols
      (modifiedFrankWolfeIter inst hproj hskill μ demand z colStepRule cols u₀ k)

/-- Trajectory feasibility invariance in `StaffingSimplexSet inst` for `modifiedFrankWolfeIter`. -/
theorem modifiedFrankWolfeIter_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (hstep : ∀ k u g ν, colStepRule k u g ν ∈ Set.Icc (0 : ℝ) 1)
    (cols : List (TimeResourceIdx inst)) {u₀ : UtilizationVec inst}
    (hu₀ : u₀ ∈ StaffingSimplexSet inst) (k : ℕ) :
    modifiedFrankWolfeIter inst hproj hskill μ demand z colStepRule cols u₀ k ∈
      StaffingSimplexSet inst := by
  induction k with
  | zero => exact hu₀
  | succ n ihn =>
    exact modifiedFrankWolfeSweep_mem_staffingSimplexSet inst hproj hskill μ demand z
      colStepRule hstep n cols ihn

/-- Monotone descent (`Antitone`) of `simplexStaffingObj` along `modifiedFrankWolfeIter` under
exact segment line search. -/
theorem antitone_simplexStaffingObj_modifiedFrankWolfeIter {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (colStepRule : ℕ → UtilizationVec inst → UtilizationVec inst → TimeResourceIdx inst → ℝ)
    (hmin : ∀ k u ν, IsMinOn
      (fun ϑ : ℝ ↦ simplexStaffingObj inst μ demand z
        ((1 - ϑ) • u + ϑ • modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν))
      (Set.Icc (0 : ℝ) 1)
      (colStepRule k u (modifiedFrankWolfeTargetCol inst hproj hskill μ demand z u ν) ν))
    (cols : List (TimeResourceIdx inst)) (u₀ : UtilizationVec inst) :
    Antitone (fun k ↦ simplexStaffingObj inst μ demand z
      (modifiedFrankWolfeIter inst hproj hskill μ demand z colStepRule cols u₀ k)) :=
  antitone_nat_of_succ_le fun k ↦
    simplexStaffingObj_modifiedFrankWolfeSweep_le inst hproj hskill μ demand z colStepRule hmin
      k cols _

end ModifiedFrankWolfe

end Papers.arxiv_1812_00664

end
