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
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import TauCeti.Probability.Distributions.Triangular.Moments

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Value MILP, Sample Average Approximation, Budget Bias, VSS, and Triangular Demand

This module formalizes the Expected Value (EV) MILP, Sample Average Approximation (SAA),
Budget Bias and Value of the Stochastic Solution (VSS), and triangular demand models of
Felberbauer, Gutjahr, and Doerner (`arXiv:1812.00664v1`):

1. **Expected Value (EV) MILP (Section 3.2, Equations (8)–(10))**: `ExternalWorkVec`,
   `evObjective`, `IsFeasibleEVExternal`, `optimalEVExternal`, feasibility/optimality of
   `optimalEVExternal`, and exact equality with `scenarioExternalCost`.
2. **Sample Average Approximation (SAA) deterministic equivalent (Sections 3.5 and 4.3,
   Equations (20)–(23))**: `saaMilpObjective`, `IsFeasibleSAAExternal`, `optimalSAAExternal`,
   bridge to `ProbabilityTheory.saaIndexedObjective`, unbiasedness
   `integral_saaObjective_eq_expectedExternalCost`, Mak--Morton--Wood downward optimality bias
   `integral_saaOptimalValue_le`, and relative SAA evaluation gap `saaRelativeGap`.
3. **Budget Bias, Value of the Stochastic Solution, and Birge--Louveaux chain (Section 4.5,
   Equations (25)–(28))**: `budgetBias`, `relBudgetBias`, convexity in demand, Jensen's inequality
   `scenarioExternalCost_expectedDemand_le`, `0 ≤ BB`, `0 ≤ BB^{rel} ≤ 1`,
   `valueOfStochasticSolution`, `relValueOfStochasticSolution`, and bridges to `Optimization.vss`,
   `Optimization.relVss`, and `Optimization.birge_louveaux_chain`.
4. **Triangular demand distributions and joint intended-domain witness (Sections 4.1 and 4.8)**:
   `symmetricTriangularDemandMeasure` and `rightSkewedTriangularDemandMeasure` with probability,
   mean, and variance identities, plus a multi-project, multi-skill two-scenario witness with
   feasible schedule/staffing, EV and SAA exactness, `0 < BB`, and `0 < VSS`.

## Main declarations

* `Papers.arxiv_1812_00664.ExternalWorkVec`, `Papers.arxiv_1812_00664.evObjective`,
  `Papers.arxiv_1812_00664.IsFeasibleEVExternal`,
  `Papers.arxiv_1812_00664.optimalEVExternal`.
* `Papers.arxiv_1812_00664.saaMilpObjective`, `Papers.arxiv_1812_00664.IsFeasibleSAAExternal`,
  `Papers.arxiv_1812_00664.optimalSAAExternal`,
  `Papers.arxiv_1812_00664.integral_saaObjective_eq_expectedExternalCost`,
  `Papers.arxiv_1812_00664.integral_saaOptimalValue_le`,
  `Papers.arxiv_1812_00664.saaRelativeGap`.
* `Papers.arxiv_1812_00664.budgetBias`, `Papers.arxiv_1812_00664.relBudgetBias`,
  `Papers.arxiv_1812_00664.convexOn_scenarioExternalCost_demand`,
  `Papers.arxiv_1812_00664.scenarioExternalCost_expectedDemand_le`,
  `Papers.arxiv_1812_00664.valueOfStochasticSolution`,
  `Papers.arxiv_1812_00664.relValueOfStochasticSolution`.
* `Papers.arxiv_1812_00664.symmetricTriangularDemandMeasure`,
  `Papers.arxiv_1812_00664.rightSkewedTriangularDemandMeasure`,
  `Papers.arxiv_1812_00664.rightSkewedTriangular_mode_eq`,
  `Papers.arxiv_1812_00664.exists_joint_nonvacuity_witness`.

## Source correspondence

* Section 3.2 (Equations (8)–(10)): `ExternalWorkVec`, `evObjective`, `IsFeasibleEVExternal`,
  `optimalEVExternal`, `isFeasibleEVExternal_optimalEVExternal`, `evObjective_optimalEVExternal_le`,
  `evObjective_optimalEVExternal_eq_scenarioExternalCost`.
* Section 3.5 (Equations (20)–(22)) and Section 4.3 (Equation (23)): `saaMilpObjective`,
  `IsFeasibleSAAExternal`, `optimalSAAExternal`, `isFeasibleSAAExternal_optimalSAAExternal`,
  `saaMilpObjective_optimalSAAExternal_le`,
  `saaMilpObjective_optimalSAAExternal_eq_saaIndexedObjective`,
  `integral_saaObjective_eq_expectedExternalCost`, `integral_saaOptimalValue_le`, `saaRelativeGap`.
* Section 4.5 (Sections 4.5.1–4.5.2, Equations (25)–(28)): `budgetBias`, `relBudgetBias`,
  `convexOn_scenarioExternalCost_demand`, `scenarioExternalCost_expectedDemand_le`,
  `budgetBias_nonneg`, `relBudgetBias_nonneg`, `relBudgetBias_le_one`, `valueOfStochasticSolution`,
  `relValueOfStochasticSolution`, and bridges to `Optimization.vss`, `Optimization.relVss`, and
  `Optimization.birge_louveaux_chain`.
* Sections 4.1 and 4.8: `symmetricTriangularDemandMeasure`,
  `rightSkewedTriangularDemandMeasure`, `rightSkewedTriangular_mode_eq`,
  `exists_joint_nonvacuity_witness`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_1812_00664

/-! ### 1. Expected Value (EV) mixed-integer linear program -/

section ExpectedValueMILP

/-- Auxiliary external work time array `y_{pts}` per project `p`, period `t`, and skill `s`. -/
abbrev ExternalWorkVec (inst : ProjectSchedulingInstance) : Type :=
  Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ

/-- Expected Value (EV) MILP objective
`Θ_EV(y) = ∑_{p ∈ P} ∑_{t = ES_p}^{LF_p} ∑_{s ∈ S} c_s^e y_{pts}`. -/
def evObjective (inst : ProjectSchedulingInstance) (y : ExternalWorkVec inst) : ℝ :=
  ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
    inst.externalCost s * y p t s

lemma evObjective_def (inst : ProjectSchedulingInstance) (y : ExternalWorkVec inst) :
    evObjective inst y = ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p,
      ∑ s : Fin inst.numSkills, inst.externalCost s * y p t s := rfl

@[simp, grind =]
lemma evObjective_apply (inst : ProjectSchedulingInstance) (y : ExternalWorkVec inst) :
    evObjective inst y = ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p,
      ∑ s : Fin inst.numSkills, inst.externalCost s * y p t s := rfl

/-- Auxiliary external work feasibility for the Expected Value MILP given mean demand `dbar`,
schedule `z`, and staffing `x`. -/
def IsFeasibleEVExternal (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (y : ExternalWorkVec inst) : Prop :=
  (∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s,
    (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t) ≤
      y p t s + ∑ k ∈ inst.capableResources s, x p t s k) ∧
  (∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s, 0 ≤ y p t s)

lemma isFeasibleEVExternal_def (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (y : ExternalWorkVec inst) :
    IsFeasibleEVExternal inst dbar z x y =
      ((∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s,
        (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t) ≤
          y p t s + ∑ k ∈ inst.capableResources s, x p t s k) ∧
      (∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s, 0 ≤ y p t s)) := rfl

@[simp, grind =]
lemma isFeasibleEVExternal_iff (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) (y : ExternalWorkVec inst) :
    IsFeasibleEVExternal inst dbar z x y ↔
      (∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s,
        (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t) ≤
          y p t s + ∑ k ∈ inst.capableResources s, x p t s k) ∧
      (∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s, 0 ≤ y p t s) := Iff.rfl

lemma IsFeasibleEVExternal.demand_le {inst : ProjectSchedulingInstance}
    {dbar : DemandArray inst} {z : ScheduleVec inst} {x : StaffingVec inst}
    {y : ExternalWorkVec inst} (hy : IsFeasibleEVExternal inst dbar z x y)
    (p : Fin inst.numProjects) {t : ℕ} (ht : t ∈ inst.projectHorizon p)
    (s : Fin inst.numSkills) :
    (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t) ≤
      y p t s + ∑ k ∈ inst.capableResources s, x p t s k := hy.1 p t ht s

lemma IsFeasibleEVExternal.nonneg {inst : ProjectSchedulingInstance}
    {dbar : DemandArray inst} {z : ScheduleVec inst} {x : StaffingVec inst}
    {y : ExternalWorkVec inst} (hy : IsFeasibleEVExternal inst dbar z x y)
    (p : Fin inst.numProjects) {t : ℕ} (ht : t ∈ inst.projectHorizon p)
    (s : Fin inst.numSkills) : 0 ≤ y p t s := hy.2 p t ht s

/-- Optimal auxiliary external work allocation
`y*_{pts} = [∑_{q ∈ τ_{pt}} dbar_{psq} z_{pqt} - ∑_{k ∈ K_s} x_{ptsk}]^+`. -/
def optimalEVExternal (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) : ExternalWorkVec inst :=
  fun p t s ↦ ProbabilityTheory.callPayoff
    (∑ k ∈ inst.capableResources s, x p t s k)
    (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t)

lemma optimalEVExternal_def (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    optimalEVExternal inst dbar z x = fun p t s ↦ ProbabilityTheory.callPayoff
      (∑ k ∈ inst.capableResources s, x p t s k)
      (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t) := rfl

@[simp, grind =]
lemma optimalEVExternal_apply (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) :
    optimalEVExternal inst dbar z x p t s = ProbabilityTheory.callPayoff
      (∑ k ∈ inst.capableResources s, x p t s k)
      (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t) := rfl

/-- `optimalEVExternal inst dbar z x` is feasible for `IsFeasibleEVExternal`. -/
theorem isFeasibleEVExternal_optimalEVExternal (inst : ProjectSchedulingInstance)
    (dbar : DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) :
    IsFeasibleEVExternal inst dbar z x (optimalEVExternal inst dbar z x) := by
  refine ⟨fun p t _ s ↦ ?_, fun p t _ s ↦ ProbabilityTheory.callPayoff_nonneg _ _⟩
  rw [optimalEVExternal_apply]
  linarith [ProbabilityTheory.sub_le_callPayoff
    (∑ k ∈ inst.capableResources s, x p t s k)
    (∑ q ∈ inst.eligibleActivities p t, dbar p s q * z p q t)]

/-- Under nonnegative external cost rates, `optimalEVExternal inst dbar z x` minimizes `evObjective`
over all auxiliary external work vectors satisfying `IsFeasibleEVExternal inst dbar z x`. -/
theorem evObjective_optimalEVExternal_le {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst)
    {y : ExternalWorkVec inst} (hy : IsFeasibleEVExternal inst dbar z x y) :
    evObjective inst (optimalEVExternal inst dbar z x) ≤ evObjective inst y := by
  rw [evObjective_apply, evObjective_apply]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun t ht ↦
    Finset.sum_le_sum fun s _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (h.externalCost_nonneg s)
  rw [optimalEVExternal_apply, ProbabilityTheory.callPayoff_apply]
  exact max_le (sub_le_iff_le_add.mpr (hy.demand_le p ht s)) (hy.nonneg p ht s)

/-- Exact equality between `evObjective inst (optimalEVExternal inst dbar z x)` and
`scenarioExternalCost inst dbar z x`. -/
theorem evObjective_optimalEVExternal_eq_scenarioExternalCost
    (inst : ProjectSchedulingInstance) (dbar : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    evObjective inst (optimalEVExternal inst dbar z x) =
      scenarioExternalCost inst dbar z x := by
  rw [evObjective_apply, scenarioExternalCost_def]
  simp only [optimalEVExternal_apply]

end ExpectedValueMILP

/-! ### 2. Sample Average Approximation (SAA) deterministic equivalent -/

section SampleAverageApproximation

/-- Sample Average Approximation (SAA) deterministic equivalent MILP objective. -/
noncomputable def saaMilpObjective {ι : Type*} [Fintype ι]
    (inst : ProjectSchedulingInstance) (y : ι → ExternalWorkVec inst) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, evObjective inst (y i)

lemma saaMilpObjective_def {ι : Type*} [Fintype ι]
    (inst : ProjectSchedulingInstance) (y : ι → ExternalWorkVec inst) :
    saaMilpObjective inst y = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, evObjective inst (y i) := rfl

@[simp, grind =]
lemma saaMilpObjective_apply {ι : Type*} [Fintype ι]
    (inst : ProjectSchedulingInstance) (y : ι → ExternalWorkVec inst) :
    saaMilpObjective inst y = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, evObjective inst (y i) := rfl

/-- Auxiliary external work feasibility for the SAA deterministic equivalent MILP. -/
def IsFeasibleSAAExternal {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst)
    (y : ι → ExternalWorkVec inst) : Prop :=
  ∀ i : ι, IsFeasibleEVExternal inst (dSample i) z x (y i)

lemma isFeasibleSAAExternal_def {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst)
    (y : ι → ExternalWorkVec inst) :
    IsFeasibleSAAExternal inst dSample z x y =
      (∀ i : ι, IsFeasibleEVExternal inst (dSample i) z x (y i)) := rfl

@[simp, grind =]
lemma isFeasibleSAAExternal_iff {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst)
    (y : ι → ExternalWorkVec inst) :
    IsFeasibleSAAExternal inst dSample z x y ↔
      ∀ i : ι, IsFeasibleEVExternal inst (dSample i) z x (y i) := Iff.rfl

lemma IsFeasibleSAAExternal.scenario {ι : Type*} {inst : ProjectSchedulingInstance}
    {dSample : ι → DemandArray inst} {z : ScheduleVec inst} {x : StaffingVec inst}
    {y : ι → ExternalWorkVec inst} (hy : IsFeasibleSAAExternal inst dSample z x y) (i : ι) :
    IsFeasibleEVExternal inst (dSample i) z x (y i) := hy i

/-- Optimal scenario-indexed auxiliary external work allocation for the SAA MILP. -/
def optimalSAAExternal {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) :
    ι → ExternalWorkVec inst :=
  fun i ↦ optimalEVExternal inst (dSample i) z x

lemma optimalSAAExternal_def {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) :
    optimalSAAExternal inst dSample z x = fun i ↦ optimalEVExternal inst (dSample i) z x := rfl

@[simp, grind =]
lemma optimalSAAExternal_apply {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) (i : ι) :
    optimalSAAExternal inst dSample z x i = optimalEVExternal inst (dSample i) z x := rfl

/-- Two-stage recourse cost integrand `(z, x) ↦ d ↦ scenarioExternalCost inst d z x`. -/
def saaRecourseCost (inst : ProjectSchedulingInstance)
    (zx : ScheduleVec inst × StaffingVec inst) (d : DemandArray inst) : ℝ :=
  scenarioExternalCost inst d zx.1 zx.2

lemma saaRecourseCost_def (inst : ProjectSchedulingInstance)
    (zx : ScheduleVec inst × StaffingVec inst) (d : DemandArray inst) :
    saaRecourseCost inst zx d = scenarioExternalCost inst d zx.1 zx.2 := rfl

@[simp, grind =]
lemma saaRecourseCost_apply (inst : ProjectSchedulingInstance)
    (zx : ScheduleVec inst × StaffingVec inst) (d : DemandArray inst) :
    saaRecourseCost inst zx d = scenarioExternalCost inst d zx.1 zx.2 := rfl

/-- Feasibility of `optimalSAAExternal inst dSample z x` for `IsFeasibleSAAExternal`. -/
theorem isFeasibleSAAExternal_optimalSAAExternal {ι : Type*} (inst : ProjectSchedulingInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) :
    IsFeasibleSAAExternal inst dSample z x (optimalSAAExternal inst dSample z x) :=
  fun i ↦ isFeasibleEVExternal_optimalEVExternal inst (dSample i) z x

/-- Optimality of `optimalSAAExternal inst dSample z x` for `saaMilpObjective` on any nonempty
finite scenario sample. -/
theorem saaMilpObjective_optimalSAAExternal_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (dSample : ι → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst)
    {y : ι → ExternalWorkVec inst} (hy : IsFeasibleSAAExternal inst dSample z x y) :
    saaMilpObjective inst (optimalSAAExternal inst dSample z x) ≤ saaMilpObjective inst y := by
  rw [saaMilpObjective_apply, saaMilpObjective_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact evObjective_optimalEVExternal_le h (dSample i) z x (hy.scenario i)

/-- Bridge identifying `saaMilpObjective inst (optimalSAAExternal inst dSample z x)` with
`ProbabilityTheory.saaIndexedObjective`. -/
theorem saaMilpObjective_optimalSAAExternal_eq_saaIndexedObjective {ι : Type*} [Fintype ι]
    (inst : ProjectSchedulingInstance) (dSample : ι → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    saaMilpObjective inst (optimalSAAExternal inst dSample z x) =
      ProbabilityTheory.saaIndexedObjective (saaRecourseCost inst) dSample (z, x) := by
  rw [saaMilpObjective_apply, ProbabilityTheory.saaIndexedObjective_apply]
  simp only [optimalSAAExternal_apply, evObjective_optimalEVExternal_eq_scenarioExternalCost,
    saaRecourseCost_apply]

/-- Unbiasedness of the SAA objective via `ProbabilityTheory.integral_saaIndexedObjective_eq`. -/
theorem integral_saaObjective_eq_expectedExternalCost {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι] [Nonempty ι]
    (inst : ProjectSchedulingInstance) (demand : Ω → DemandArray inst)
    (dSample : ι → Ω → DemandArray inst)
    (hint : ∀ i p s q, Integrable (fun ω ↦ dSample i ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst)
    (hmean : ∀ i, expectedExternalCost inst μ (dSample i) z x =
      expectedExternalCost inst μ demand z x) :
    ∫ ω, saaMilpObjective inst (optimalSAAExternal inst (fun i ↦ dSample i ω) z x) ∂μ =
      expectedExternalCost inst μ demand z x := by
  simp_rw [saaMilpObjective_optimalSAAExternal_eq_saaIndexedObjective]
  refine @ProbabilityTheory.integral_saaIndexedObjective_eq
    Ω (ScheduleVec inst × StaffingVec inst) (DemandArray inst) ι _ μ _ _
    (saaRecourseCost inst) dSample (fun zx ↦ expectedExternalCost inst μ demand zx.1 zx.2)
    (z, x) (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [saaRecourseCost_apply]
    exact integrable_scenarioExternalCost inst μ (dSample i) (hint i) z x
  · simp only [saaRecourseCost_apply]
    rw [← expectedExternalCost_def]
    exact hmean i

/-- Mak--Morton--Wood downward optimality bias over any nonempty finite candidate set `D`. -/
theorem integral_saaOptimalValue_le_inf'_integral {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι]
    (inst : ProjectSchedulingInstance)
    (D : Finset (ScheduleVec inst × StaffingVec inst)) (hD : D.Nonempty)
    (dSample : ι → Ω → DemandArray inst)
    (hint : ∀ i p s q, Integrable (fun ω ↦ dSample i ω p s q) μ) :
    ∫ ω, ProbabilityTheory.saaOptimalValue D hD
      (saaRecourseCost inst) (fun i ↦ dSample i ω) ∂μ ≤
      D.inf' hD (fun zx ↦ ∫ ω, saaMilpObjective inst
        (optimalSAAExternal inst (fun i ↦ dSample i ω) zx.1 zx.2) ∂μ) := by
  simp_rw [saaMilpObjective_optimalSAAExternal_eq_saaIndexedObjective]
  refine @ProbabilityTheory.integral_saaOptimalValue_le_inf'_integral
    Ω (ScheduleVec inst × StaffingVec inst) (DemandArray inst) ι _ μ _
    D hD (saaRecourseCost inst) dSample (fun zx _ i ↦ ?_)
  simp only [saaRecourseCost_apply]
  exact integrable_scenarioExternalCost inst μ (dSample i) (hint i) zx.1 zx.2

/-- Unbiased Mak--Morton--Wood downward optimality bias comparing the expected SAA optimal value
against the minimum true expected external cost over `D`. -/
theorem integral_saaOptimalValue_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [Fintype ι] [Nonempty ι]
    (inst : ProjectSchedulingInstance) (demand : Ω → DemandArray inst)
    (D : Finset (ScheduleVec inst × StaffingVec inst)) (hD : D.Nonempty)
    (dSample : ι → Ω → DemandArray inst)
    (hint : ∀ i p s q, Integrable (fun ω ↦ dSample i ω p s q) μ)
    (hmean : ∀ zx ∈ D, ∀ i, expectedExternalCost inst μ (dSample i) zx.1 zx.2 =
      expectedExternalCost inst μ demand zx.1 zx.2) :
    ∫ ω, ProbabilityTheory.saaOptimalValue D hD
      (saaRecourseCost inst) (fun i ↦ dSample i ω) ∂μ ≤
      D.inf' hD (fun zx ↦ expectedExternalCost inst μ demand zx.1 zx.2) := by
  refine (integral_saaOptimalValue_le_inf'_integral inst D hD dSample hint).trans_eq ?_
  refine Finset.inf'_congr hD rfl fun zx hzx ↦ ?_
  exact integral_saaObjective_eq_expectedExternalCost inst demand dSample hint zx.1 zx.2
    (hmean zx hzx)

/-- Relative SAA evaluation gap
`|E[G(z_SAA, x_SAA, ξ)] - Θ_SAA(z_SAA, x_SAA)| / E[G(z_SAA, x_SAA, ξ)]`. -/
noncomputable def saaRelativeGap {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (dSample : ι → DemandArray inst)
    (zSAA : ScheduleVec inst) (xSAA : StaffingVec inst) : ℝ :=
  |expectedExternalCost inst μ demand zSAA xSAA -
    saaMilpObjective inst (optimalSAAExternal inst dSample zSAA xSAA)| /
    expectedExternalCost inst μ demand zSAA xSAA

lemma saaRelativeGap_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (dSample : ι → DemandArray inst)
    (zSAA : ScheduleVec inst) (xSAA : StaffingVec inst) :
    saaRelativeGap inst μ demand dSample zSAA xSAA =
      |expectedExternalCost inst μ demand zSAA xSAA -
        saaMilpObjective inst (optimalSAAExternal inst dSample zSAA xSAA)| /
        expectedExternalCost inst μ demand zSAA xSAA := rfl

@[simp, grind =]
lemma saaRelativeGap_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (dSample : ι → DemandArray inst)
    (zSAA : ScheduleVec inst) (xSAA : StaffingVec inst) :
    saaRelativeGap inst μ demand dSample zSAA xSAA =
      |expectedExternalCost inst μ demand zSAA xSAA -
        saaMilpObjective inst (optimalSAAExternal inst dSample zSAA xSAA)| /
        expectedExternalCost inst μ demand zSAA xSAA := rfl

/-- Nonnegativity of `saaRelativeGap` when `0 < E[G(z_SAA, x_SAA, ξ)]`. -/
theorem saaRelativeGap_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (dSample : ι → DemandArray inst)
    (zSAA : ScheduleVec inst) (xSAA : StaffingVec inst)
    (hPos : 0 < expectedExternalCost inst μ demand zSAA xSAA) :
    0 ≤ saaRelativeGap inst μ demand dSample zSAA xSAA := by
  rw [saaRelativeGap_apply]
  exact div_nonneg (abs_nonneg _) hPos.le

end SampleAverageApproximation

/-! ### 3. Budget Bias, Value of the Stochastic Solution, and Birge--Louveaux chain -/

section BudgetBiasAndVSS

/-- Expected work package demand array `dbar_{psq} = E[D_{psq}]`. -/
noncomputable def expectedDemand {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst) :
    DemandArray inst :=
  fun p s q ↦ ∫ ω, demand ω p s q ∂μ

lemma expectedDemand_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst) :
    expectedDemand inst μ demand = fun p s q ↦ ∫ ω, demand ω p s q ∂μ := rfl

@[simp, grind =]
lemma expectedDemand_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (p : Fin inst.numProjects) (s : Fin inst.numSkills) (q : Fin (inst.duration p)) :
    expectedDemand inst μ demand p s q = ∫ ω, demand ω p s q ∂μ := rfl

/-- Budget bias `BB = E[G(z_EV, x_EV, ξ)] - Θ_EV(z_EV, x_EV)`. -/
noncomputable def budgetBias {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) : ℝ :=
  expectedExternalCost inst μ demand zEV xEV -
    evObjective inst (optimalEVExternal inst (expectedDemand inst μ demand) zEV xEV)

lemma budgetBias_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    budgetBias inst μ demand zEV xEV = expectedExternalCost inst μ demand zEV xEV -
      evObjective inst (optimalEVExternal inst (expectedDemand inst μ demand) zEV xEV) := rfl

@[simp, grind =]
lemma budgetBias_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    budgetBias inst μ demand zEV xEV = expectedExternalCost inst μ demand zEV xEV -
      evObjective inst (optimalEVExternal inst (expectedDemand inst μ demand) zEV xEV) := rfl

/-- Relative budget bias `BB^{rel} = BB / E[G(z_EV, x_EV, ξ)]`. -/
noncomputable def relBudgetBias {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) : ℝ :=
  budgetBias inst μ demand zEV xEV / expectedExternalCost inst μ demand zEV xEV

lemma relBudgetBias_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    relBudgetBias inst μ demand zEV xEV =
      budgetBias inst μ demand zEV xEV / expectedExternalCost inst μ demand zEV xEV := rfl

@[simp, grind =]
lemma relBudgetBias_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    relBudgetBias inst μ demand zEV xEV =
      budgetBias inst μ demand zEV xEV / expectedExternalCost inst μ demand zEV xEV := rfl

private lemma callPayoff_convex_comb_le {a b cap₁ cap₂ dem₁ dem₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ProbabilityTheory.callPayoff (a * cap₁ + b * cap₂) (a * dem₁ + b * dem₂) ≤
      a * ProbabilityTheory.callPayoff cap₁ dem₁ + b * ProbabilityTheory.callPayoff cap₂ dem₂ := by
  rw [ProbabilityTheory.callPayoff_apply, ProbabilityTheory.callPayoff_apply,
    ProbabilityTheory.callPayoff_apply]
  refine max_le ?_ (by positivity)
  have h1 : a * (dem₁ - cap₁) ≤ a * max (dem₁ - cap₁) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h2 : b * (dem₂ - cap₂) ≤ b * max (dem₂ - cap₂) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  linarith

private lemma sum_demand_convex_comb (inst : ProjectSchedulingInstance) (p : Fin inst.numProjects)
    (t : ℕ) (s : Fin inst.numSkills) (d₁ d₂ : DemandArray inst) (z : ScheduleVec inst)
    (a b : ℝ) :
    (∑ q ∈ inst.eligibleActivities p t, (a • d₁ + b • d₂) p s q * z p q t) =
      a * (∑ q ∈ inst.eligibleActivities p t, d₁ p s q * z p q t) +
      b * (∑ q ∈ inst.eligibleActivities p t, d₂ p s q * z p q t) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun q _ ↦ mul_assoc a (d₁ p s q) (z p q t))
    (Finset.sum_congr rfl fun q _ ↦ mul_assoc b (d₂ p s q) (z p q t))

/-- Convexity of the scenario external cost `d ↦ G(z, x, d)` with respect to demands `d`. -/
theorem convexOn_scenarioExternalCost_demand {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (z : ScheduleVec inst) (x : StaffingVec inst) :
    ConvexOn ℝ Set.univ (fun d : DemandArray inst ↦ scenarioExternalCost inst d z x) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb hab ↦ ?_⟩
  simp only [scenarioExternalCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun t _ ↦
    Finset.sum_le_sum fun s _ ↦ ?_
  set cap : ℝ := ∑ k ∈ inst.capableResources s, x p t s k
  have hcap : cap = a * cap + b * cap := by
    calc cap = (a + b) * cap := by rw [hab, one_mul]
      _ = a * cap + b * cap := add_mul a b cap
  rw [sum_demand_convex_comb inst p t s d₁ d₂ z a b]
  nth_rw 1 [hcap]
  have hconv := callPayoff_convex_comb_le (cap₁ := cap) (cap₂ := cap)
    (dem₁ := ∑ q ∈ inst.eligibleActivities p t, d₁ p s q * z p q t)
    (dem₂ := ∑ q ∈ inst.eligibleActivities p t, d₂ p s q * z p q t) ha hb
  have hmul := mul_le_mul_of_nonneg_left hconv (h.externalCost_nonneg s)
  linarith

/-- Jensen's inequality for scenario external cost: under a probability measure `μ` with integrable
demands, evaluating `scenarioExternalCost` at expected demand is at most `expectedExternalCost`. -/
theorem scenarioExternalCost_expectedDemand_le {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    scenarioExternalCost inst (fun p s q ↦ ∫ ω, demand ω p s q ∂μ) z x ≤
      expectedExternalCost inst μ demand z x := by
  rw [scenarioExternalCost_def,
    expectedExternalCost_eq_sum_integral inst μ demand hint z x]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun t _ ↦
    Finset.sum_le_sum fun s _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (h.externalCost_nonneg s)
  set cap : ℝ := ∑ k ∈ inst.capableResources s, x p t s k
  set load : Ω → ℝ := fun ω ↦ ∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t
  have hload_int : Integrable load μ :=
    integrable_finsetSum (inst.eligibleActivities p t) fun q _ ↦ (hint p s q).mul_const (z p q t)
  have hpay_int : Integrable (fun ω ↦ ProbabilityTheory.callPayoff cap (load ω)) μ :=
    integrable_periodSkillCallPayoff inst μ demand hint z x p t s
  have hload_eq : ∑ q ∈ inst.eligibleActivities p t, (∫ ω, demand ω p s q ∂μ) * z p q t =
      ∫ ω, load ω ∂μ := by
    rw [integral_finsetSum (inst.eligibleActivities p t) fun q _ ↦
      (hint p s q).mul_const (z p q t)]
    refine Finset.sum_congr rfl fun q _ ↦ (integral_mul_const (z p q t) _).symm
  rw [hload_eq, ProbabilityTheory.callPayoff_apply]
  refine max_le ?_ (integral_nonneg fun ω ↦ ProbabilityTheory.callPayoff_nonneg cap (load ω))
  have hsub : (∫ ω, load ω ∂μ) - cap = ∫ ω, (load ω - cap) ∂μ := by
    rw [integral_sub hload_int (integrable_const cap), integral_const, probReal_univ, one_smul]
  rw [hsub]
  exact integral_mono (hload_int.sub (integrable_const cap)) hpay_int
    (fun ω ↦ ProbabilityTheory.sub_le_callPayoff cap (load ω))

/-- Systematic EV cost underestimation: `0 ≤ budgetBias inst μ demand zEV xEV`. -/
theorem budgetBias_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    0 ≤ budgetBias inst μ demand zEV xEV := by
  rw [budgetBias_apply, evObjective_optimalEVExternal_eq_scenarioExternalCost]
  exact sub_nonneg.mpr (scenarioExternalCost_expectedDemand_le h μ demand hint zEV xEV)

/-- Nonnegativity of the relative budget bias `0 ≤ BB^{rel}` when `0 < E[G(z_EV, x_EV, ξ)]`. -/
theorem relBudgetBias_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst)
    (hPos : 0 < expectedExternalCost inst μ demand zEV xEV) :
    0 ≤ relBudgetBias inst μ demand zEV xEV :=
  div_nonneg (budgetBias_nonneg h μ demand hint zEV xEV) hPos.le

/-- Upper bound `BB^{rel} ≤ 1` when `0 < E[G(z_EV, x_EV, ξ)]`. -/
theorem relBudgetBias_le_one {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst)
    (hPos : 0 < expectedExternalCost inst μ demand zEV xEV) :
    relBudgetBias inst μ demand zEV xEV ≤ 1 := by
  rw [relBudgetBias_apply, budgetBias_apply, evObjective_optimalEVExternal_eq_scenarioExternalCost,
    div_le_one hPos]
  linarith [scenarioExternalCost_nonneg h (expectedDemand inst μ demand) zEV xEV]

/-- Feasible set of first-stage scheduling and staffing decisions `(z, x)`. -/
def feasibleSolutionSet (inst : ProjectSchedulingInstance) :
    Set (ScheduleVec inst × StaffingVec inst) := {zx | inst.IsFeasibleSolution zx.1 zx.2}

lemma feasibleSolutionSet_def (inst : ProjectSchedulingInstance) :
    feasibleSolutionSet inst = {zx | inst.IsFeasibleSolution zx.1 zx.2} := rfl

@[simp, grind =]
lemma mem_feasibleSolutionSet_iff (inst : ProjectSchedulingInstance)
    (zx : ScheduleVec inst × StaffingVec inst) :
    zx ∈ feasibleSolutionSet inst ↔ inst.IsFeasibleSolution zx.1 zx.2 := Iff.rfl

/-- Feasible set of first-stage staffing plans `x : StaffingVec inst`. -/
def feasibleStaffingSet (inst : ProjectSchedulingInstance) : Set (StaffingVec inst) :=
  {x | inst.IsFeasibleStaffing x}

lemma feasibleStaffingSet_def (inst : ProjectSchedulingInstance) :
    feasibleStaffingSet inst = {x | inst.IsFeasibleStaffing x} := rfl

@[simp, grind =]
lemma mem_feasibleStaffingSet_iff (inst : ProjectSchedulingInstance) (x : StaffingVec inst) :
    x ∈ feasibleStaffingSet inst ↔ inst.IsFeasibleStaffing x := Iff.rfl

private lemma sum_inv_efficiency_mul_const (inst : ProjectSchedulingInstance)
    (k : Fin inst.numResources) (t : ℕ) (c : ℝ) (x : StaffingVec inst) :
    (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
      (1 / inst.efficiency s k) * (c * x p t s k)) =
      c * ∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
        (1 / inst.efficiency s k) * x p t s k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Convexity of the first-stage staffing feasible set `feasibleStaffingSet inst`. -/
theorem convex_feasibleStaffingSet (inst : ProjectSchedulingInstance) :
    Convex ℝ (feasibleStaffingSet inst) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_feasibleStaffingSet_iff, isFeasibleStaffing_def] at hx₁ hx₂ ⊢
  refine ⟨fun p t s k ↦ ?_, fun p t s k hnot ↦ ?_, fun k t ht ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx₁.1 p t s k)) (mul_nonneg hb (hx₂.1 p t s k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx₁.2.1 p t s k hnot,
      hx₂.2.1 p t s k hnot, mul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      sum_inv_efficiency_mul_const]
    calc a * (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
            (1 / inst.efficiency s k) * x₁ p t s k) +
          b * (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
            (1 / inst.efficiency s k) * x₂ p t s k)
      _ ≤ a * inst.capacity k t + b * inst.capacity k t :=
          add_le_add (mul_le_mul_of_nonneg_left (hx₁.2.2 k t ht) ha)
            (mul_le_mul_of_nonneg_left (hx₂.2.2 k t ht) hb)
      _ = inst.capacity k t := by rw [← add_mul, hab, one_mul]

/-- Exact two-stage stochastic recourse optimal value `RP = inf_{(z, x) ∈ S} E[G(z, x, ξ)]`. -/
noncomputable def stochasticOptimalValue {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst) : ℝ :=
  sInf ((fun zx : ScheduleVec inst × StaffingVec inst ↦
    expectedExternalCost inst μ demand zx.1 zx.2) '' feasibleSolutionSet inst)

lemma stochasticOptimalValue_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst) :
    stochasticOptimalValue inst μ demand = sInf ((fun zx : ScheduleVec inst × StaffingVec inst ↦
      expectedExternalCost inst μ demand zx.1 zx.2) '' feasibleSolutionSet inst) := rfl

@[simp, grind =]
lemma stochasticOptimalValue_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst) :
    stochasticOptimalValue inst μ demand = sInf ((fun zx : ScheduleVec inst × StaffingVec inst ↦
      expectedExternalCost inst μ demand zx.1 zx.2) '' feasibleSolutionSet inst) := rfl

/-- Under `IsWellFormedInstance`, `expectedExternalCost` is bounded below by `0` on
`feasibleSolutionSet inst`. -/
theorem bddBelow_expectedExternalCost {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) :
    BddBelow ((fun zx : ScheduleVec inst × StaffingVec inst ↦
      expectedExternalCost inst μ demand zx.1 zx.2) '' feasibleSolutionSet inst) :=
  ⟨0, by rintro _ ⟨zx, _, rfl⟩; exact expectedExternalCost_nonneg h μ demand zx.1 zx.2⟩

/-- Any feasible `(z, x)` provides an upper bound `stochasticOptimalValue ≤ E[G(z, x, ξ)]`. -/
theorem stochasticOptimalValue_le {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    {z : ScheduleVec inst} {x : StaffingVec inst} (hzx : inst.IsFeasibleSolution z x) :
    stochasticOptimalValue inst μ demand ≤ expectedExternalCost inst μ demand z x :=
  csInf_le (bddBelow_expectedExternalCost h μ demand) ⟨(z, x), hzx, rfl⟩

/-- Value of the Stochastic Solution `VSS = E[G(z_EV, x_EV, ξ)] - RP`. -/
noncomputable def valueOfStochasticSolution {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) : ℝ :=
  expectedExternalCost inst μ demand zEV xEV - stochasticOptimalValue inst μ demand

lemma valueOfStochasticSolution_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    valueOfStochasticSolution inst μ demand zEV xEV =
      expectedExternalCost inst μ demand zEV xEV - stochasticOptimalValue inst μ demand := rfl

@[simp, grind =]
lemma valueOfStochasticSolution_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    valueOfStochasticSolution inst μ demand zEV xEV =
      expectedExternalCost inst μ demand zEV xEV - stochasticOptimalValue inst μ demand := rfl

/-- Relative Value of the Stochastic Solution `VSS^{rel} = VSS / E[G(z_EV, x_EV, ξ)]`. -/
noncomputable def relValueOfStochasticSolution {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) : ℝ :=
  valueOfStochasticSolution inst μ demand zEV xEV / expectedExternalCost inst μ demand zEV xEV

lemma relValueOfStochasticSolution_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    relValueOfStochasticSolution inst μ demand zEV xEV =
      valueOfStochasticSolution inst μ demand zEV xEV /
        expectedExternalCost inst μ demand zEV xEV := rfl

@[simp, grind =]
lemma relValueOfStochasticSolution_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    relValueOfStochasticSolution inst μ demand zEV xEV =
      valueOfStochasticSolution inst μ demand zEV xEV /
        expectedExternalCost inst μ demand zEV xEV := rfl

/-- Nonnegativity of `valueOfStochasticSolution` for any feasible EV solution `(zEV, xEV)`. -/
theorem valueOfStochasticSolution_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    {zEV : ScheduleVec inst} {xEV : StaffingVec inst} (hEV : inst.IsFeasibleSolution zEV xEV) :
    0 ≤ valueOfStochasticSolution inst μ demand zEV xEV :=
  sub_nonneg.mpr (stochasticOptimalValue_le h μ demand hEV)

/-- Discrete probability measure on a finite scenario space `Ω` induced by weights `w : Ω → ℝ`. -/
noncomputable def finiteScenarioMeasure {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (w : Ω → ℝ) : Measure Ω :=
  ∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω

lemma finiteScenarioMeasure_def {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] (w : Ω → ℝ) :
    finiteScenarioMeasure w = ∑ ω : Ω, ENNReal.ofReal (w ω) • Measure.dirac ω := rfl

private lemma finset_sum_measure_apply {Ω α : Type*} [MeasurableSpace Ω]
    (t : Finset α) (m : α → Measure Ω) (s : Set Ω) :
    (∑ i ∈ t, m i) s = ∑ i ∈ t, m i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

@[simp, grind =]
lemma finiteScenarioMeasure_apply {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (w : Ω → ℝ) (s : Set Ω) :
    finiteScenarioMeasure w s = ∑ ω : Ω, ENNReal.ofReal (w ω) * Measure.dirac ω s := by
  rw [finiteScenarioMeasure_def, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [smul_apply, smul_eq_mul]

/-- Under `Optimization.IsProbWeights w`, `finiteScenarioMeasure w` is a probability measure. -/
theorem isProbabilityMeasure_finiteScenarioMeasure {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) :
    IsProbabilityMeasure (finiteScenarioMeasure w) := by
  constructor
  rw [finiteScenarioMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hw.nonneg ω), hw.sum_eq_one, ENNReal.ofReal_one]

/-- Integration against `finiteScenarioMeasure w` reduces to the `w`-weighted sum over `Ω`. -/
theorem integral_finiteScenarioMeasure {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (f : Ω → ℝ) :
    ∫ ω, f ω ∂(finiteScenarioMeasure w) = ∑ ω : Ω, w ω * f ω := by
  have hprob : IsProbabilityMeasure (finiteScenarioMeasure w) :=
    isProbabilityMeasure_finiteScenarioMeasure hw
  rw [MeasureTheory.integral_fintype
    (Integrable.of_finite : Integrable f (finiteScenarioMeasure w))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.real_def, finiteScenarioMeasure_apply, Finset.sum_eq_single ω]
  · simp [ENNReal.toReal_ofReal (hw.nonneg ω), smul_eq_mul]
  · intro ω' _ hne
    have hdir : Measure.dirac ω' ({ω} : Set Ω) = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton ω), Set.indicator_of_notMem]
      simp only [Set.mem_singleton_iff]; exact hne
    rw [hdir, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ ω) hnot

/-- Bridge identifying `expectedDemand inst (finiteScenarioMeasure w) demand` with
`Optimization.scenarioExpectation w demand`. -/
theorem expectedDemand_finiteScenarioMeasure {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (inst : ProjectSchedulingInstance)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst) :
    expectedDemand inst (finiteScenarioMeasure w) demand =
      Optimization.scenarioExpectation w demand := by
  ext p s q
  rw [expectedDemand_apply, Optimization.scenarioExpectation_apply,
    integral_finiteScenarioMeasure hw]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Bridge identifying `expectedExternalCost inst (finiteScenarioMeasure w) demand z x` with
`Optimization.recourseObjective`. -/
theorem expectedExternalCost_finiteScenarioMeasure {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (inst : ProjectSchedulingInstance)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    expectedExternalCost inst (finiteScenarioMeasure w) demand z x =
      Optimization.recourseObjective w (fun ω (zx : ScheduleVec inst × StaffingVec inst) ↦
        scenarioExternalCost inst (demand ω) zx.1 zx.2) (z, x) := by
  rw [expectedExternalCost_def, Optimization.recourseObjective_apply,
    integral_finiteScenarioMeasure hw]

/-- Bridge identifying `stochasticOptimalValue inst (finiteScenarioMeasure w) demand` with
`Optimization.recourseOptVal`. -/
theorem stochasticOptimalValue_finiteScenarioMeasure {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (inst : ProjectSchedulingInstance)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst) :
    stochasticOptimalValue inst (finiteScenarioMeasure w) demand =
      Optimization.recourseOptVal (feasibleSolutionSet inst) w
        (fun ω (zx : ScheduleVec inst × StaffingVec inst) ↦
          scenarioExternalCost inst (demand ω) zx.1 zx.2) := by
  rw [stochasticOptimalValue_apply, Optimization.recourseOptVal_apply]
  congr 1; ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨zx, hzx, h⟩ ↦ ⟨zx, hzx, h ▸ (expectedExternalCost_finiteScenarioMeasure inst hw
      demand zx.1 zx.2).symm⟩,
    fun ⟨zx, hzx, h⟩ ↦ ⟨zx, hzx, h ▸ expectedExternalCost_finiteScenarioMeasure inst hw
      demand zx.1 zx.2⟩⟩

/-- Bridge identifying `valueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV`
with `Optimization.vss`. -/
theorem valueOfStochasticSolution_eq_optimization_vss {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (inst : ProjectSchedulingInstance)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    valueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV =
      Optimization.vss (feasibleSolutionSet inst) w demand
        (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2) (zEV, xEV) := by
  rw [valueOfStochasticSolution_apply, Optimization.vss_apply, Optimization.eevVal_def,
    expectedExternalCost_finiteScenarioMeasure inst hw demand zEV xEV,
    stochasticOptimalValue_finiteScenarioMeasure inst hw demand]

/-- Bridge identifying `relValueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV`
with `Optimization.relVss`. -/
theorem relValueOfStochasticSolution_eq_optimization_relVss {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (inst : ProjectSchedulingInstance)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst) :
    relValueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV =
      Optimization.relVss (feasibleSolutionSet inst) w demand
        (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2) (zEV, xEV) := by
  rw [relValueOfStochasticSolution_apply, Optimization.relVss_apply,
    valueOfStochasticSolution_eq_optimization_vss inst hw demand zEV xEV,
    Optimization.eevVal_def, expectedExternalCost_finiteScenarioMeasure inst hw demand zEV xEV]

private lemma bddBelow_recourseObjective_scheduling {Ω : Type*} [Fintype Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst) :
    BddBelow (Optimization.recourseObjective w
      (fun ω (zx : ScheduleVec inst × StaffingVec inst) ↦
        scenarioExternalCost inst (demand ω) zx.1 zx.2) '' feasibleSolutionSet inst) :=
  Optimization.bddBelow_recourseObjective hw.nonneg fun ω ↦
    ⟨0, by rintro _ ⟨zx, _, rfl⟩; exact scenarioExternalCost_nonneg h (demand ω) zx.1 zx.2⟩

/-- Nonnegativity of finite-scenario `valueOfStochasticSolution` via `Optimization.vss_nonneg`. -/
theorem valueOfStochasticSolution_finiteScenario_nonneg {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (demand : Ω → DemandArray inst) {zEV : ScheduleVec inst} {xEV : StaffingVec inst}
    (hEV : inst.IsFeasibleSolution zEV xEV) :
    0 ≤ valueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV := by
  rw [valueOfStochasticSolution_eq_optimization_vss inst hw demand zEV xEV]
  exact Optimization.vss_nonneg ((mem_feasibleSolutionSet_iff inst (zEV, xEV)).mpr hEV)
    (bddBelow_recourseObjective_scheduling h hw demand)

/-- Nonnegativity of finite-scenario `relValueOfStochasticSolution` via
`Optimization.relVss_nonneg`. -/
theorem relValueOfStochasticSolution_finiteScenario_nonneg {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (demand : Ω → DemandArray inst) {zEV : ScheduleVec inst} {xEV : StaffingVec inst}
    (hEV : inst.IsFeasibleSolution zEV xEV)
    (hPos : 0 < expectedExternalCost inst (finiteScenarioMeasure w) demand zEV xEV) :
    0 ≤ relValueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV := by
  rw [relValueOfStochasticSolution_eq_optimization_relVss inst hw demand zEV xEV]
  refine Optimization.relVss_nonneg ((mem_feasibleSolutionSet_iff inst (zEV, xEV)).mpr hEV)
    (bddBelow_recourseObjective_scheduling h hw demand) ?_
  rw [Optimization.eevVal_def,
    ← expectedExternalCost_finiteScenarioMeasure inst hw demand zEV xEV]
  exact hPos

/-- Upper bound `VSS^{rel} ≤ 1` on finite-scenario `relValueOfStochasticSolution` via
`Optimization.relVss_le_one`. -/
theorem relValueOfStochasticSolution_finiteScenario_le_one {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (demand : Ω → DemandArray inst) (zEV : ScheduleVec inst) (xEV : StaffingVec inst)
    (hPos : 0 < expectedExternalCost inst (finiteScenarioMeasure w) demand zEV xEV) :
    relValueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV ≤ 1 := by
  rw [relValueOfStochasticSolution_eq_optimization_relVss inst hw demand zEV xEV]
  refine Optimization.relVss_le_one ?_ ?_
  · rw [Optimization.eevVal_def,
      ← expectedExternalCost_finiteScenarioMeasure inst hw demand zEV xEV]
    exact hPos
  · rw [← stochasticOptimalValue_finiteScenarioMeasure inst hw demand,
      stochasticOptimalValue_apply]
    by_cases hne : (feasibleSolutionSet inst).Nonempty
    · exact le_csInf (hne.image _) (by
        rintro _ ⟨zx, _, rfl⟩
        exact expectedExternalCost_nonneg h (finiteScenarioMeasure w) demand zx.1 zx.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

/-- Joint convexity of `(d, x) ↦ scenarioExternalCost inst d z x` on
`Set.univ ×ˢ feasibleStaffingSet inst` for any fixed schedule `z`. -/
theorem convexOn_scenarioExternalCost_demand_staffing {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (z : ScheduleVec inst) :
    ConvexOn ℝ (Set.univ ×ˢ feasibleStaffingSet inst)
      (fun p : DemandArray inst × StaffingVec inst ↦ scenarioExternalCost inst p.1 z p.2) := by
  refine ⟨convex_univ.prod (convex_feasibleStaffingSet inst),
    fun ⟨d₁, x₁⟩ _ ⟨d₂, x₂⟩ _ a b ha hb _ ↦ ?_⟩
  simp only [scenarioExternalCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
  have hcap : (∑ k ∈ inst.capableResources s, (a • x₁ + b • x₂) p t s k) =
      a * (∑ k ∈ inst.capableResources s, x₁ p t s k) +
      b * (∑ k ∈ inst.capableResources s, x₂ p t s k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add]
  rw [hcap, sum_demand_convex_comb inst p t s d₁ d₂ z a b]
  have hconv := callPayoff_convex_comb_le
    (cap₁ := ∑ k ∈ inst.capableResources s, x₁ p t s k)
    (cap₂ := ∑ k ∈ inst.capableResources s, x₂ p t s k)
    (dem₁ := ∑ q ∈ inst.eligibleActivities p t, d₁ p s q * z p q t)
    (dem₂ := ∑ q ∈ inst.eligibleActivities p t, d₂ p s q * z p q t) ha hb
  linarith [mul_le_mul_of_nonneg_left hconv (h.externalCost_nonneg s)]

/-- Birge--Louveaux inequality chain `EVP ≤ WS ≤ RP ≤ EEV` for the stochastic staffing subproblem
at any fixed schedule `z`, bridged directly to `Optimization.birge_louveaux_chain`. -/
theorem birge_louveaux_chain_staffing {Ω : Type*} [Fintype Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (z : ScheduleVec inst) {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (demand : Ω → DemandArray inst) {xEV : StaffingVec inst}
    (hMVP : Optimization.IsMVPOptimal (feasibleStaffingSet inst) w demand
      (fun d x ↦ scenarioExternalCost inst d z x) xEV) :
    Optimization.expectedValueProblemVal (feasibleStaffingSet inst) w demand
        (fun d x ↦ scenarioExternalCost inst d z x) ≤
      Optimization.waitAndSeeVal (feasibleStaffingSet inst) w
        (fun ω x ↦ scenarioExternalCost inst (demand ω) z x) ∧
    Optimization.waitAndSeeVal (feasibleStaffingSet inst) w
        (fun ω x ↦ scenarioExternalCost inst (demand ω) z x) ≤
      Optimization.recourseOptVal (feasibleStaffingSet inst) w
        (fun ω x ↦ scenarioExternalCost inst (demand ω) z x) ∧
    Optimization.recourseOptVal (feasibleStaffingSet inst) w
        (fun ω x ↦ scenarioExternalCost inst (demand ω) z x) ≤
      Optimization.eevVal w demand (fun d x ↦ scenarioExternalCost inst d z x) xEV :=
  Optimization.birge_louveaux_chain hw (fun _ ↦ Set.mem_univ _)
    (convexOn_scenarioExternalCost_demand_staffing h z)
    (fun d _ ↦ ⟨0, by rintro _ ⟨x, _, rfl⟩; exact scenarioExternalCost_nonneg h d z x⟩) hMVP

private lemma birge_louveaux_chain_joint {Ω : Type*} [Fintype Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    {U : Set (DemandArray inst)} {w : Ω → ℝ} (hw : Optimization.IsProbWeights w)
    (demand : Ω → DemandArray inst) (hU : ∀ ω : Ω, demand ω ∈ U)
    (hConv : ConvexOn ℝ U (fun d ↦ sInf ((fun zx : ScheduleVec inst × StaffingVec inst ↦
      scenarioExternalCost inst d zx.1 zx.2) '' feasibleSolutionSet inst)))
    {zEV : ScheduleVec inst} {xEV : StaffingVec inst}
    (hMVP : Optimization.IsMVPOptimal (feasibleSolutionSet inst) w demand
      (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2) (zEV, xEV)) :
    Optimization.expectedValueProblemVal (feasibleSolutionSet inst) w demand
        (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2) ≤
      Optimization.waitAndSeeVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ∧
    Optimization.waitAndSeeVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ≤
      Optimization.recourseOptVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ∧
    Optimization.recourseOptVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ≤
      Optimization.eevVal w demand (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2)
        (zEV, xEV) :=
  Optimization.birge_louveaux_chain_of_convexOn_inf hw hU hConv
    (fun ω ↦ ⟨0, by
      rintro _ ⟨zx, _, rfl⟩
      exact scenarioExternalCost_nonneg h (demand ω) zx.1 zx.2⟩)
    hMVP

/-- For instances with zero time-window slack (`timeWindowSize p = 0` for all `p`), the joint
Birge--Louveaux chain `EVP ≤ WS ≤ RP ≤ EEV` holds unconditionally. -/
theorem birge_louveaux_chain_of_timeWindowSize_zero {Ω : Type*} [Fintype Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (htw : ∀ p : Fin inst.numProjects, inst.timeWindowSize p = 0)
    {w : Ω → ℝ} (hw : Optimization.IsProbWeights w) (demand : Ω → DemandArray inst)
    {zEV : ScheduleVec inst} {xEV : StaffingVec inst}
    (hMVP : Optimization.IsMVPOptimal (feasibleSolutionSet inst) w demand
      (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2) (zEV, xEV)) :
    Optimization.expectedValueProblemVal (feasibleSolutionSet inst) w demand
        (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2) ≤
      Optimization.waitAndSeeVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ∧
    Optimization.waitAndSeeVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ≤
      Optimization.recourseOptVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ∧
    Optimization.recourseOptVal (feasibleSolutionSet inst) w
        (fun ω zx ↦ scenarioExternalCost inst (demand ω) zx.1 zx.2) ≤
      Optimization.eevVal w demand (fun d zx ↦ scenarioExternalCost inst d zx.1 zx.2)
        (zEV, xEV) := by
  have hls : ∀ p, inst.latestStart p = inst.earliestStart p := fun p ↦ by
    have h1 := h.earliestStart_le_latestStart p
    have h2 : inst.latestStart p - inst.earliestStart p = 0 := by
      rw [← ProjectSchedulingInstance.timeWindowSize_def]; exact htw p
    omega
  let Z₀ : ScheduleMatrix inst := fun p q ↦ inst.earliestStart p + q.val
  have hZ₀ : inst.IsFeasibleScheduleMatrix Z₀ := by
    rw [isFeasibleScheduleMatrix_def]
    refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
    · rw [ProjectSchedulingInstance.mem_activityWindow_iff,
        ProjectSchedulingInstance.earliestActivityStart_def,
        ProjectSchedulingInstance.latestActivityStart_def, hls p]
      exact ⟨le_rfl, le_rfl⟩
    · dsimp [Z₀]; omega
  let z₀ : ScheduleVec inst := ((feasibleScheduleEquiv inst).symm ⟨Z₀, hZ₀⟩).1
  have hz₀_unique : ∀ z, inst.IsFeasibleSchedule z → z = z₀ := fun z hz ↦ by
    let Z := feasibleScheduleEquiv inst ⟨z, hz⟩
    have hZeq : Z.1 = Z₀ := by
      ext p q
      have hmem := Z.2.mem_activityWindow p q
      rw [ProjectSchedulingInstance.mem_activityWindow_iff,
        ProjectSchedulingInstance.earliestActivityStart_def,
        ProjectSchedulingInstance.latestActivityStart_def, hls p] at hmem
      exact le_antisymm hmem.2 hmem.1
    have hsub : feasibleScheduleEquiv inst ⟨z, hz⟩ = ⟨Z₀, hZ₀⟩ := Subtype.ext hZeq
    simpa [z₀] using congrArg (fun u ↦ ((feasibleScheduleEquiv inst).symm u).1) hsub
  have himg : ∀ d : DemandArray inst,
      ((fun zx : ScheduleVec inst × StaffingVec inst ↦
          scenarioExternalCost inst d zx.1 zx.2) '' feasibleSolutionSet inst) =
        ((fun x : StaffingVec inst ↦ scenarioExternalCost inst d z₀ x) ''
          feasibleStaffingSet inst) := fun d ↦ by
    ext y
    simp only [Set.mem_image, mem_feasibleSolutionSet_iff, mem_feasibleStaffingSet_iff,
      isFeasibleSolution_iff]
    exact ⟨fun ⟨⟨z, x⟩, ⟨hz, hx⟩, h⟩ ↦ ⟨x, hx, by rw [← h, hz₀_unique z hz]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨(z₀, x), ⟨((feasibleScheduleEquiv inst).symm ⟨Z₀, hZ₀⟩).2, hx⟩, h⟩⟩
  have hconv : ConvexOn ℝ Set.univ (fun d : DemandArray inst ↦
      sInf ((fun zx : ScheduleVec inst × StaffingVec inst ↦
        scenarioExternalCost inst d zx.1 zx.2) '' feasibleSolutionSet inst)) := by
    simp_rw [himg]
    refine Optimization.convexOn_waitAndSee_inf ⟨fun _ _ _ _ ↦ 0, isFeasibleStaffing_zero h⟩
      (convexOn_scenarioExternalCost_demand_staffing h z₀)
      (fun d _ ↦ ⟨0, by rintro _ ⟨x, _, rfl⟩; exact scenarioExternalCost_nonneg h d z₀ x⟩)
  exact birge_louveaux_chain_joint h hw demand (fun _ ↦ Set.mem_univ _) hconv hMVP

end BudgetBiasAndVSS

/-! ### 4. Triangular demand distributions and joint intended-domain non-vacuity witness -/

section TriangularDemandAndWitness

/-- Symmetric triangular demand distribution `Tri(c_min * d_mod, c_max * d_mod, d_mod)`. -/
noncomputable def symmetricTriangularDemandMeasure (dMod cMin cMax : ℝ) : Measure ℝ :=
  TauCeti.Probability.triangularMeasure (cMin * dMod) (cMax * dMod) dMod

lemma symmetricTriangularDemandMeasure_def (dMod cMin cMax : ℝ) :
    symmetricTriangularDemandMeasure dMod cMin cMax =
      TauCeti.Probability.triangularMeasure (cMin * dMod) (cMax * dMod) dMod := rfl

private lemma symmetricTriangular_params {dMod cMin cMax : ℝ}
    (hd : 0 < dMod) (hcMin : cMin < 1) (hcMax : 1 < cMax) :
    cMin * dMod < cMax * dMod ∧ cMin * dMod ≤ dMod ∧ dMod ≤ cMax * dMod :=
  ⟨mul_lt_mul_of_pos_right (hcMin.trans hcMax) hd,
    mul_le_of_le_one_left hd.le hcMin.le, le_mul_of_one_le_left hd.le hcMax.le⟩

/-- For `0 < dMod` and `cMin < 1 < cMax`, `symmetricTriangularDemandMeasure dMod cMin cMax` is a
probability measure. -/
theorem isProbabilityMeasure_symmetricTriangularDemandMeasure {dMod cMin cMax : ℝ}
    (hd : 0 < dMod) (hcMin : cMin < 1) (hcMax : 1 < cMax) :
    IsProbabilityMeasure (symmetricTriangularDemandMeasure dMod cMin cMax) :=
  let ⟨hab, hac, hcb⟩ := symmetricTriangular_params hd hcMin hcMax
  TauCeti.Probability.isProbabilityMeasure_triangularMeasure hab hac hcb

/-- Mean identity for `symmetricTriangularDemandMeasure`: when `cMin + cMax = 2`, the expected
demand equals `dMod`. -/
theorem integral_id_symmetricTriangularDemandMeasure {dMod cMin cMax : ℝ}
    (hd : 0 < dMod) (hcMin : cMin < 1) (hcMax : 1 < cMax) (hsym : cMin + cMax = 2) :
    ∫ x, x ∂symmetricTriangularDemandMeasure dMod cMin cMax = dMod := by
  obtain ⟨hab, hac, hcb⟩ := symmetricTriangular_params hd hcMin hcMax
  rw [symmetricTriangularDemandMeasure_def,
    TauCeti.Probability.integral_id_triangularMeasure hab hac hcb]
  have hsum : cMin * dMod + cMax * dMod = 2 * dMod := by
    calc cMin * dMod + cMax * dMod = (cMin + cMax) * dMod := (add_mul cMin cMax dMod).symm
      _ = 2 * dMod := by rw [hsym]
  linarith

/-- Variance identity for `symmetricTriangularDemandMeasure`: when `cMin + cMax = 2`, the
variance equals `dMod ^ 2 * (cMax - cMin) ^ 2 / 24`. -/
theorem variance_id_symmetricTriangularDemandMeasure {dMod cMin cMax : ℝ}
    (hd : 0 < dMod) (hcMin : cMin < 1) (hcMax : 1 < cMax) (hsym : cMin + cMax = 2) :
    ProbabilityTheory.variance id (symmetricTriangularDemandMeasure dMod cMin cMax) =
      dMod ^ 2 * (cMax - cMin) ^ 2 / 24 := by
  obtain ⟨hab, hac, hcb⟩ := symmetricTriangular_params hd hcMin hcMax
  rw [symmetricTriangularDemandMeasure_def,
    TauCeti.Probability.variance_id_triangularMeasure hab hac hcb]
  have hcMax_eq : cMax = 2 - cMin := by linarith
  rw [hcMax_eq]; ring

/-- Unit-mean right-skewed triangular demand distribution
`Tri(1 - 5/12 * δ, 1 + 7/12 * δ, 1 - 1/6 * δ)` with support width `δ`. -/
noncomputable def rightSkewedTriangularDemandMeasure (delta : ℝ) : Measure ℝ :=
  TauCeti.Probability.triangularMeasure
    (1 - 5 / 12 * delta) (1 + 7 / 12 * delta) (1 - 1 / 6 * delta)

lemma rightSkewedTriangularDemandMeasure_def (delta : ℝ) :
    rightSkewedTriangularDemandMeasure delta = TauCeti.Probability.triangularMeasure
      (1 - 5 / 12 * delta) (1 + 7 / 12 * delta) (1 - 1 / 6 * delta) := rfl

/-- Skewness mode placement identity `c_mode = c_min + (c_max - c_min) * (1 / 4)`. -/
theorem rightSkewedTriangular_mode_eq (delta : ℝ) :
    (1 - 1 / 6 * delta : ℝ) =
      (1 - 5 / 12 * delta) + ((1 + 7 / 12 * delta) - (1 - 5 / 12 * delta)) * (1 / 4) := by ring

private lemma rightSkewedTriangular_params {delta : ℝ} (hdelta : 0 < delta) :
    (1 - 5 / 12 * delta : ℝ) < 1 + 7 / 12 * delta ∧
    (1 - 5 / 12 * delta : ℝ) ≤ 1 - 1 / 6 * delta ∧
    (1 - 1 / 6 * delta : ℝ) ≤ 1 + 7 / 12 * delta := ⟨by linarith, by linarith, by linarith⟩

/-- For `0 < delta`, `rightSkewedTriangularDemandMeasure delta` is a probability measure. -/
theorem isProbabilityMeasure_rightSkewedTriangularDemandMeasure {delta : ℝ} (hdelta : 0 < delta) :
    IsProbabilityMeasure (rightSkewedTriangularDemandMeasure delta) :=
  let ⟨hab, hac, hcb⟩ := rightSkewedTriangular_params hdelta
  TauCeti.Probability.isProbabilityMeasure_triangularMeasure hab hac hcb

/-- Unit-mean identity for `rightSkewedTriangularDemandMeasure delta` when `0 < delta`. -/
theorem integral_id_rightSkewedTriangularDemandMeasure {delta : ℝ} (hdelta : 0 < delta) :
    ∫ x, x ∂rightSkewedTriangularDemandMeasure delta = 1 := by
  obtain ⟨hab, hac, hcb⟩ := rightSkewedTriangular_params hdelta
  rw [rightSkewedTriangularDemandMeasure_def,
    TauCeti.Probability.integral_id_triangularMeasure hab hac hcb]; ring

/-- Variance identity `13 / 288 * delta ^ 2` for `rightSkewedTriangularDemandMeasure delta`. -/
theorem variance_id_rightSkewedTriangularDemandMeasure {delta : ℝ} (hdelta : 0 < delta) :
    ProbabilityTheory.variance id (rightSkewedTriangularDemandMeasure delta) =
      13 / 288 * delta ^ 2 := by
  obtain ⟨hab, hac, hcb⟩ := rightSkewedTriangular_params hdelta
  rw [rightSkewedTriangularDemandMeasure_def,
    TauCeti.Probability.variance_id_triangularMeasure hab hac hcb]; ring

/-- Two-project, two-skill, two-resource, two-period instance for the joint non-vacuity witness.
-/
abbrev witnessInstance : ProjectSchedulingInstance where
  numProjects := 2; numSkills := 2; numResources := 2; horizon := 2
  duration := fun _ ↦ 1
  earliestStart := fun _ ↦ 1
  latestStart := fun p ↦ if p = 0 then 2 else 1
  skillSet := fun k ↦ if k = 0 then {0, 1} else {1}
  efficiency := fun s k ↦ if k = 0 ∨ s = 1 then 1 else 0
  capacity := fun k t ↦ match k.val, t with | 0, 1 => 10 | 0, 2 => 4 | 1, 2 => 4 | _, _ => 0
  externalCost := fun s ↦ if s = 0 then 100 else 20

/-- Verification that `witnessInstance` satisfies `IsWellFormedInstance`. -/
theorem isWellFormed_witnessInstance : witnessInstance.IsWellFormedInstance := by
  rw [ProjectSchedulingInstance.isWellFormedInstance_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; dsimp; norm_num
  · intro p; dsimp; norm_num
  · intro p; fin_cases p <;> decide
  · intro p; rw [ProjectSchedulingInstance.latestFinish_def]; fin_cases p <;> decide
  · intro s k hsk; fin_cases s <;> fin_cases k <;> simp_all
  · intro s k hsk; fin_cases s <;> fin_cases k <;> simp_all
  · intro k t ht
    rw [Finset.mem_Icc] at ht; rcases ht with ⟨ht1, ht2⟩
    fin_cases k <;> interval_cases t <;> norm_num
  · intro s; fin_cases s <;> norm_num

/-- Equiprobable scenario weights `(1/2, 1/2)` on `Bool`. -/
noncomputable def witnessWeights : Bool → ℝ := Optimization.uniformWeights Bool

lemma witnessWeights_def : witnessWeights = Optimization.uniformWeights Bool := rfl

@[simp, grind =]
lemma witnessWeights_apply (ω : Bool) : witnessWeights ω = 1 / 2 := by
  rw [witnessWeights_def, Optimization.uniformWeights_apply]; norm_num

/-- `witnessWeights` forms valid probability weights on `Bool`. -/
theorem isProbWeights_witnessWeights : Optimization.IsProbWeights witnessWeights :=
  Optimization.isProbWeights_uniformWeights Bool

/-- Equiprobable two-scenario probability measure on `Bool`. -/
noncomputable def witnessMeasure : Measure Bool := finiteScenarioMeasure witnessWeights

lemma witnessMeasure_def : witnessMeasure = finiteScenarioMeasure witnessWeights := rfl

/-- `witnessMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure :=
  isProbabilityMeasure_finiteScenarioMeasure isProbWeights_witnessWeights

/-- Two-scenario demand realization on `witnessInstance`. -/
def witnessDemand : Bool → DemandArray witnessInstance := fun ω p s _ ↦
  if p.val = 0 ∧ s.val = 0 then (if ω then 10 else 0)
  else if p.val = 1 ∧ s.val = 1 then 5 else 0

lemma witnessDemand_def :
    witnessDemand = fun ω p s (_ : Fin (witnessInstance.duration p)) ↦
      if p.val = 0 ∧ s.val = 0 then (if ω then 10 else 0)
      else if p.val = 1 ∧ s.val = 1 then 5 else 0 := rfl

@[simp, grind =]
lemma witnessDemand_apply (ω : Bool) (p : Fin witnessInstance.numProjects)
    (s : Fin witnessInstance.numSkills) (q : Fin (witnessInstance.duration p)) :
    witnessDemand ω p s q =
      if p.val = 0 ∧ s.val = 0 then (if ω then 10 else 0)
      else if p.val = 1 ∧ s.val = 1 then 5 else 0 := rfl

/-- First-stage schedule scheduling both projects in period `1`. -/
def witnessScheduleEV : ScheduleVec witnessInstance :=
  scheduleVecOfMatrix witnessInstance (fun _ _ ↦ 1)

lemma witnessScheduleEV_def :
    witnessScheduleEV = scheduleVecOfMatrix witnessInstance (fun _ _ ↦ 1) := rfl

/-- Feasibility of `witnessScheduleEV`. -/
theorem isFeasibleSchedule_witnessScheduleEV :
    witnessInstance.IsFeasibleSchedule witnessScheduleEV := by
  refine isFeasibleSchedule_scheduleVecOfMatrix ?_
  rw [isFeasibleScheduleMatrix_def]
  refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
  · fin_cases p <;> fin_cases q <;> decide
  · fin_cases p <;> dsimp at hq <;> omega

/-- Two-entry period-1 staffing template on `witnessInstance`. -/
def twoEntryStaffing (a b : ℝ) : StaffingVec witnessInstance := fun p t s k ↦
  if p.val = 0 ∧ t = 1 ∧ s.val = 0 ∧ k.val = 0 then a
  else if p.val = 1 ∧ t = 1 ∧ s.val = 1 ∧ k.val = 0 then b else 0

lemma twoEntryStaffing_def (a b : ℝ) :
    twoEntryStaffing a b = fun p t s k ↦
      if p.val = 0 ∧ t = 1 ∧ s.val = 0 ∧ k.val = 0 then a
      else if p.val = 1 ∧ t = 1 ∧ s.val = 1 ∧ k.val = 0 then b else 0 := rfl

@[simp, grind =]
lemma twoEntryStaffing_apply (a b : ℝ) (p : Fin witnessInstance.numProjects) (t : ℕ)
    (s : Fin witnessInstance.numSkills) (k : Fin witnessInstance.numResources) :
    twoEntryStaffing a b p t s k =
      if p.val = 0 ∧ t = 1 ∧ s.val = 0 ∧ k.val = 0 then a
      else if p.val = 1 ∧ t = 1 ∧ s.val = 1 ∧ k.val = 0 then b else 0 := rfl

/-- Deterministic EV staffing plan `twoEntryStaffing 5 5`. -/
def witnessStaffingEV : StaffingVec witnessInstance := twoEntryStaffing 5 5

lemma witnessStaffingEV_def : witnessStaffingEV = twoEntryStaffing 5 5 := rfl

/-- Stochastic hedging staffing plan `twoEntryStaffing 10 0`. -/
def witnessStaffingStoch : StaffingVec witnessInstance := twoEntryStaffing 10 0

lemma witnessStaffingStoch_def : witnessStaffingStoch = twoEntryStaffing 10 0 := rfl

private lemma isFeasibleStaffing_twoEntry {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 10) : witnessInstance.IsFeasibleStaffing (twoEntryStaffing a b) := by
  rw [isFeasibleStaffing_def]
  refine ⟨fun p t s k ↦ ?_, fun p t s k hnot ↦ ?_, fun k t ht ↦ ?_⟩
  · simp only [twoEntryStaffing_apply]; split_ifs <;> positivity
  · rcases hnot with ht | hk
    · have ht1 : t ≠ 1 := fun h1 ↦ ht (by subst h1; fin_cases p <;> decide)
      simp only [twoEntryStaffing_apply]; split_ifs with h1 h2
      · exact absurd h1.2.1 ht1
      · exact absurd h2.2.1 ht1
      · rfl
    · rw [ProjectSchedulingInstance.mem_capableResources_iff] at hk
      have hk0 : k ≠ 0 := by fin_cases s <;> fin_cases k <;> simp_all
      simp only [twoEntryStaffing_apply]; split_ifs with h1 h2
      · exact absurd (Fin.ext h1.2.2.2) hk0
      · exact absurd (Fin.ext h2.2.2.2) hk0
      · rfl
  · rw [Finset.mem_Icc] at ht; rcases ht with ⟨ht1, ht2⟩
    have hsum_k0 : ∀ t₀, (∑ p : Fin 2, ∑ s ∈ witnessInstance.skillSet 0,
        (1 / witnessInstance.efficiency s 0) * twoEntryStaffing a b p t₀ s 0) =
        if t₀ = 1 then a + b else 0 := fun t₀ ↦ by
      rw [Fin.sum_univ_two]
      have hs0 : witnessInstance.skillSet 0 = {0, 1} := rfl
      rw [hs0, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [twoEntryStaffing]; split_ifs <;> ring
    have hsum_k1 : ∀ t₀, (∑ p : Fin 2, ∑ s ∈ witnessInstance.skillSet 1,
        (1 / witnessInstance.efficiency s 1) * twoEntryStaffing a b p t₀ s 1) = 0 :=
      fun t₀ ↦ by
        rw [Fin.sum_univ_two]
        have hs1 : witnessInstance.skillSet 1 = {1} := rfl
        rw [hs1, Finset.sum_singleton]
        simp [twoEntryStaffing]
    fin_cases k <;> interval_cases t
    · change (∑ p : Fin 2, ∑ s ∈ witnessInstance.skillSet 0,
        (1 / witnessInstance.efficiency s 0) * twoEntryStaffing a b p 1 s 0) ≤
        witnessInstance.capacity 0 1
      rw [hsum_k0 1]; norm_num; exact hab
    · change (∑ p : Fin 2, ∑ s ∈ witnessInstance.skillSet 0,
        (1 / witnessInstance.efficiency s 0) * twoEntryStaffing a b p 2 s 0) ≤
        witnessInstance.capacity 0 2
      rw [hsum_k0 2]; norm_num
    · change (∑ p : Fin 2, ∑ s ∈ witnessInstance.skillSet 1,
        (1 / witnessInstance.efficiency s 1) * twoEntryStaffing a b p 1 s 1) ≤
        witnessInstance.capacity 1 1
      rw [hsum_k1 1]; norm_num
    · change (∑ p : Fin 2, ∑ s ∈ witnessInstance.skillSet 1,
        (1 / witnessInstance.efficiency s 1) * twoEntryStaffing a b p 2 s 1) ≤
        witnessInstance.capacity 1 2
      rw [hsum_k1 2]; norm_num

/-- Joint feasibility of `(witnessScheduleEV, witnessStaffingEV)`. -/
theorem isFeasibleSolution_witnessEV :
    witnessInstance.IsFeasibleSolution witnessScheduleEV witnessStaffingEV :=
  ⟨isFeasibleSchedule_witnessScheduleEV,
    isFeasibleStaffing_twoEntry (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint feasibility of `(witnessScheduleEV, witnessStaffingStoch)`. -/
theorem isFeasibleSolution_witnessStoch :
    witnessInstance.IsFeasibleSolution witnessScheduleEV witnessStaffingStoch :=
  ⟨isFeasibleSchedule_witnessScheduleEV,
    isFeasibleStaffing_twoEntry (by norm_num) (by norm_num) (by norm_num)⟩

private lemma witness_expectedDemand_eval (p : Fin witnessInstance.numProjects)
    (s : Fin witnessInstance.numSkills) (q : Fin (witnessInstance.duration p)) :
    expectedDemand witnessInstance witnessMeasure witnessDemand p s q =
      if p.val = 0 ∧ s.val = 0 then 5
      else if p.val = 1 ∧ s.val = 1 then 5 else 0 := by
  rw [expectedDemand_apply, witnessMeasure_def,
    integral_finiteScenarioMeasure isProbWeights_witnessWeights, Fintype.sum_bool]
  fin_cases p <;> fin_cases s <;> fin_cases q <;>
    simp [witnessWeights_apply, witnessDemand_apply] <;> norm_num

private lemma scenarioExternalCost_twoEntry (d : DemandArray witnessInstance) (a b : ℝ) :
    scenarioExternalCost witnessInstance d witnessScheduleEV (twoEntryStaffing a b) =
      100 * ProbabilityTheory.callPayoff a (d 0 0 0) +
        20 * ProbabilityTheory.callPayoff b (d 1 1 0) +
        20 * ProbabilityTheory.callPayoff 0 (d 0 1 0) +
        100 * ProbabilityTheory.callPayoff 0 (d 1 0 0) := by
  rw [scenarioExternalCost_def, Fin.sum_univ_two]
  have hp0 : witnessInstance.projectHorizon 0 = {1, 2} := rfl
  have hp1 : witnessInstance.projectHorizon 1 = {1} := rfl
  rw [hp0, hp1, Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  simp only [Fin.sum_univ_two]
  have he01 : witnessInstance.eligibleActivities 0 1 = {0} := rfl
  have he02 : witnessInstance.eligibleActivities 0 2 = {0} := rfl
  have he11 : witnessInstance.eligibleActivities 1 1 = {0} := rfl
  have hc0 : witnessInstance.capableResources 0 = {0} := rfl
  have hc1 : witnessInstance.capableResources 1 = {0, 1} := rfl
  rw [he01, he02, he11, hc0, hc1]
  simp only [Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton]
  simp [witnessScheduleEV_def, scheduleVecOfMatrix_apply, twoEntryStaffing]
  ring

private lemma witness_scenarioCost_EV_false :
    scenarioExternalCost witnessInstance (witnessDemand false)
      witnessScheduleEV witnessStaffingEV = 0 := by
  rw [witnessStaffingEV_def, scenarioExternalCost_twoEntry]
  simp [witnessDemand_apply, ProbabilityTheory.callPayoff_apply]

private lemma witness_scenarioCost_EV_true :
    scenarioExternalCost witnessInstance (witnessDemand true)
      witnessScheduleEV witnessStaffingEV = 500 := by
  rw [witnessStaffingEV_def, scenarioExternalCost_twoEntry]
  simp [witnessDemand_apply, ProbabilityTheory.callPayoff_apply]; norm_num

private lemma witness_scenarioCost_Stoch (ω : Bool) :
    scenarioExternalCost witnessInstance (witnessDemand ω)
      witnessScheduleEV witnessStaffingStoch = 100 := by
  rw [witnessStaffingStoch_def, scenarioExternalCost_twoEntry]
  cases ω <;> simp [witnessDemand_apply, ProbabilityTheory.callPayoff_apply] <;> norm_num

/-- Exact EV optimality and zero deterministic EV recourse cost on `witnessInstance`. -/
theorem witness_ev_exact :
    evObjective witnessInstance (optimalEVExternal witnessInstance
      (expectedDemand witnessInstance witnessMeasure witnessDemand)
      witnessScheduleEV witnessStaffingEV) = 0 ∧
    Optimization.IsMVPOptimal (feasibleSolutionSet witnessInstance) witnessWeights witnessDemand
      (fun d zx ↦ scenarioExternalCost witnessInstance d zx.1 zx.2)
      (witnessScheduleEV, witnessStaffingEV) := by
  have hev_zero : evObjective witnessInstance (optimalEVExternal witnessInstance
      (expectedDemand witnessInstance witnessMeasure witnessDemand)
      witnessScheduleEV witnessStaffingEV) = 0 := by
    rw [evObjective_optimalEVExternal_eq_scenarioExternalCost, witnessStaffingEV_def,
      scenarioExternalCost_twoEntry]
    simp only [witness_expectedDemand_eval, ProbabilityTheory.callPayoff_apply]; norm_num
  refine ⟨hev_zero, ?_⟩
  rw [Optimization.isMVPOptimal_iff]
  refine ⟨(mem_feasibleSolutionSet_iff witnessInstance _).mpr isFeasibleSolution_witnessEV, ?_⟩
  rw [isMinOn_iff]
  intro zx _
  rw [Optimization.mvpObjective_apply, Optimization.mvpObjective_apply,
    ← expectedDemand_finiteScenarioMeasure witnessInstance isProbWeights_witnessWeights
      witnessDemand,
    ← witnessMeasure_def, ← evObjective_optimalEVExternal_eq_scenarioExternalCost, hev_zero]
  exact scenarioExternalCost_nonneg isWellFormed_witnessInstance _ zx.1 zx.2

private lemma witness_expectedCost_EV :
    expectedExternalCost witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingEV = 250 := by
  rw [expectedExternalCost_def, witnessMeasure_def,
    integral_finiteScenarioMeasure isProbWeights_witnessWeights, Fintype.sum_bool,
    witnessWeights_apply, witnessWeights_apply,
    witness_scenarioCost_EV_false, witness_scenarioCost_EV_true]; norm_num

private lemma witness_expectedCost_Stoch :
    expectedExternalCost witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingStoch = 100 := by
  rw [expectedExternalCost_def, witnessMeasure_def,
    integral_finiteScenarioMeasure isProbWeights_witnessWeights, Fintype.sum_bool,
    witnessWeights_apply, witnessWeights_apply,
    witness_scenarioCost_Stoch false, witness_scenarioCost_Stoch true]; norm_num

/-- Exact SAA agreement with the two-scenario expectation on `witnessInstance`. -/
theorem witness_saa_exact :
    saaMilpObjective witnessInstance
        (optimalSAAExternal witnessInstance witnessDemand witnessScheduleEV witnessStaffingEV) =
      expectedExternalCost witnessInstance witnessMeasure witnessDemand
        witnessScheduleEV witnessStaffingEV ∧
    saaMilpObjective witnessInstance
        (optimalSAAExternal witnessInstance witnessDemand
          witnessScheduleEV witnessStaffingStoch) =
      expectedExternalCost witnessInstance witnessMeasure witnessDemand
        witnessScheduleEV witnessStaffingStoch := by
  constructor
  · rw [witness_expectedCost_EV, saaMilpObjective_optimalSAAExternal_eq_saaIndexedObjective,
      ProbabilityTheory.saaIndexedObjective_apply, Fintype.sum_bool]
    simp [saaRecourseCost_apply, witness_scenarioCost_EV_false, witness_scenarioCost_EV_true]
    norm_num
  · rw [witness_expectedCost_Stoch, saaMilpObjective_optimalSAAExternal_eq_saaIndexedObjective,
      ProbabilityTheory.saaIndexedObjective_apply, Fintype.sum_bool]
    simp [saaRecourseCost_apply, witness_scenarioCost_Stoch]; norm_num

/-- Strictly positive budget bias `BB = 250 > 0` on `witnessInstance`. -/
theorem witness_budgetBias_pos :
    budgetBias witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingEV = 250 ∧
    0 < budgetBias witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingEV :=
  ⟨by rw [budgetBias_apply, witness_expectedCost_EV, witness_ev_exact.1, sub_zero],
    by rw [budgetBias_apply, witness_expectedCost_EV, witness_ev_exact.1, sub_zero]; norm_num⟩

/-- Strictly positive value of the stochastic solution `150 ≤ VSS` (`0 < VSS`) on
`witnessInstance`. -/
theorem witness_vss_pos :
    150 ≤ valueOfStochasticSolution witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingEV ∧
    0 < valueOfStochasticSolution witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingEV := by
  have hrp : stochasticOptimalValue witnessInstance witnessMeasure witnessDemand ≤ 100 := by
    simpa [witness_expectedCost_Stoch] using stochasticOptimalValue_le
      isWellFormed_witnessInstance witnessMeasure witnessDemand isFeasibleSolution_witnessStoch
  have hvss : 150 ≤ valueOfStochasticSolution witnessInstance witnessMeasure witnessDemand
      witnessScheduleEV witnessStaffingEV := by
    rw [valueOfStochasticSolution_apply, witness_expectedCost_EV]; linarith
  exact ⟨hvss, by linarith⟩

/-- Joint intended-domain non-vacuity witness on a multi-project, multi-skill, well-formed
instance with two equiprobable scenarios exhibiting feasible scheduling and staffing, EV and SAA
exactness, strictly positive budget bias (`0 < BB`), and strictly positive value of the stochastic
solution (`0 < VSS`). -/
theorem exists_joint_nonvacuity_witness :
    ∃ (inst : ProjectSchedulingInstance),
      inst.IsWellFormedInstance ∧ 1 < inst.numProjects ∧ 1 < inst.numSkills ∧
      ∃ (w : Bool → ℝ) (demand : Bool → DemandArray inst)
        (zEV zStoch : ScheduleVec inst) (xEV xStoch : StaffingVec inst),
        Optimization.IsProbWeights w ∧
        inst.IsFeasibleSolution zEV xEV ∧ inst.IsFeasibleSolution zStoch xStoch ∧
        evObjective inst (optimalEVExternal inst
          (expectedDemand inst (finiteScenarioMeasure w) demand) zEV xEV) =
          scenarioExternalCost inst (expectedDemand inst (finiteScenarioMeasure w) demand)
            zEV xEV ∧
        saaMilpObjective inst (optimalSAAExternal inst demand zStoch xStoch) =
          expectedExternalCost inst (finiteScenarioMeasure w) demand zStoch xStoch ∧
        0 < budgetBias inst (finiteScenarioMeasure w) demand zEV xEV ∧
        0 < valueOfStochasticSolution inst (finiteScenarioMeasure w) demand zEV xEV :=
  ⟨witnessInstance, isWellFormed_witnessInstance, by decide, by decide,
    witnessWeights, witnessDemand, witnessScheduleEV, witnessScheduleEV,
    witnessStaffingEV, witnessStaffingStoch, isProbWeights_witnessWeights,
    isFeasibleSolution_witnessEV, isFeasibleSolution_witnessStoch,
    evObjective_optimalEVExternal_eq_scenarioExternalCost witnessInstance _ _ _,
    witness_saa_exact.2, witness_budgetBias_pos.2, witness_vss_pos.2⟩

end TriangularDemandAndWitness

end Papers.arxiv_1812_00664

end
