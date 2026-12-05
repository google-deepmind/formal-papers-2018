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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Scheduling.TimeWindow
public import PaperLib.Probability.ConvexOrder.CallOption
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Multi-Project Scheduling and Multi-Skilled Staffing Model

This module formalizes the two-stage stochastic optimization model for simultaneous multi-project
scheduling and multi-skilled workforce planning from Section 2, Section 2.1, and Section 3.1 of
Felberbauer, Gutjahr, and Doerner (`arXiv:1812.00664v1`):

1. **Problem parameters and structural regularity**:
   `Papers.arxiv_1812_00664.ProjectSchedulingInstance`,
   `Papers.arxiv_1812_00664.IsWellFormedInstance`, latest finish periods `LF_p = LS_p + d_p - 1`,
   time window sizes `γ_p = LS_p - ES_p`, activity time windows `[ES_{pq}, LS_{pq}]`, eligible
   activity sets `τ_{pt}`, and capable resource sets `K_s`.
2. **Scheduling and staffing feasibility**: binary activity-period schedules `z_{pqt}`, ascending
   precedence constraints, two-dimensional schedule matrices `Z_{pq}`, an explicit bijection
   `Papers.arxiv_1812_00664.feasibleScheduleEquiv` between binary schedules and schedule matrices,
   the no-parallel-activity property `∑_{q ∈ τ_{pt}} z_{pqt} ≤ 1`, and internal resource capacity
   and nonnegativity constraints `x_{ptsk}`.
3. **Recourse objective and convexity**: scenario external outsourcing cost `G(z, x, ξ)`, expected
   external cost `g(z, x) = E[G(z, x, ξ)]`, Bochner integrability and expectation-sum interchange,
   nonnegativity, and convexity of the objective with respect to staffing decisions `x`.

## Main declarations

* `Papers.arxiv_1812_00664.ProjectSchedulingInstance`: multi-project, multi-skill instance data.
* `Papers.arxiv_1812_00664.IsWellFormedInstance`: standing parameter well-formedness predicate.
* `Papers.arxiv_1812_00664.IsFeasibleSchedule`,
  `Papers.arxiv_1812_00664.IsFeasibleScheduleMatrix`,
  `Papers.arxiv_1812_00664.IsFeasibleStaffing`,
  `Papers.arxiv_1812_00664.IsFeasibleSolution`: first-stage feasibility predicates.
* `Papers.arxiv_1812_00664.feasibleScheduleEquiv`: bijection between binary schedules `z_{pqt}`
  and two-dimensional schedule matrices `Z_{pq}`.
* `Papers.arxiv_1812_00664.sum_eligibleActivities_le_one`: at most one activity per project is
  scheduled in any time period.
* `Papers.arxiv_1812_00664.scenarioExternalCost`,
  `Papers.arxiv_1812_00664.expectedExternalCost`,
  `Papers.arxiv_1812_00664.expectedExternalCost_eq_sum_integral`,
  `Papers.arxiv_1812_00664.convexOn_expectedExternalCost_staffing`: two-stage recourse objective,
  expectation-sum interchange, and convexity in staffing decisions.

## Source correspondence

* Section 2: `ProjectSchedulingInstance`, `IsWellFormedInstance`, `latestFinish`,
  `timeWindowSize`, `earliestActivityStart`, `latestActivityStart`, `capableResources`,
  `isInTimeWindow_iff_mem_activityWindow`, `workedScheduleExampleInstance`,
  `workedScheduleExample_spec`.
* Section 2.1 (Equations (1)–(7)): `eligibleActivities`, `IsFeasibleSchedule`,
  `IsFeasibleStaffing`, `IsFeasibleSolution`, `sum_eligibleActivities_le_one`,
  `expectedExternalCost_eq_sum_integral`.
* Section 3.1: `scenarioExternalCost`, `expectedExternalCost`,
  `convexOn_scenarioExternalCost_staffing`, `convexOn_expectedExternalCost_staffing`.
* Section 3.4.2 (`Z_{pq}` matrix representation): `IsFeasibleScheduleMatrix`,
  `feasibleScheduleEquiv`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_1812_00664

/-! ### Instance parameters and time-window structure -/

section InstanceParameters

/-- Multi-project scheduling and multi-skilled workforce planning instance specifying project,
skill, and resource counts, planning horizon `T`, project durations `d_p`, start time windows
`[ES_p, LS_p]`, employee skill sets `S_k`, skill efficiencies `η_{sk}`, period capacities `a_{kt}`,
and external skill cost rates `c_s^e`. -/
@[ext]
structure ProjectSchedulingInstance where
  /-- Number of independent projects `|P|`. -/
  numProjects : ℕ
  /-- Number of skills `|S|`. -/
  numSkills : ℕ
  /-- Number of internal human resources `|K|`. -/
  numResources : ℕ
  /-- Discrete planning horizon `T` (periods `1, ..., T`). -/
  horizon : ℕ
  /-- Number of consecutive discrete activities `d_p` of project `p`. -/
  duration : Fin numProjects → ℕ
  /-- Earliest start time period `ES_p` of project `p`. -/
  earliestStart : Fin numProjects → ℕ
  /-- Latest start time period `LS_p` of project `p`. -/
  latestStart : Fin numProjects → ℕ
  /-- Subset of skills `S_k ⊆ S` owned by internal resource `k`. -/
  skillSet : Fin numResources → Finset (Fin numSkills)
  /-- Speed efficiency `η_{sk}` of resource `k` in skill `s` (`0` for `s ∉ S_k`). -/
  efficiency : Fin numSkills → Fin numResources → ℝ
  /-- Available capacity `a_{kt}` of internal resource `k` in period `t`. -/
  capacity : Fin numResources → ℕ → ℝ
  /-- External cost rate `c_s^e` per unit of effective work time in skill `s`. -/
  externalCost : Fin numSkills → ℝ

namespace ProjectSchedulingInstance

variable (inst : ProjectSchedulingInstance)

/-- Latest finish period `LF_p = LS_p + d_p - 1` of project `p`. -/
def latestFinish (p : Fin inst.numProjects) : ℕ :=
  inst.latestStart p + inst.duration p - 1

/-- Definitional unfolding of `latestFinish`. -/
lemma latestFinish_def (p : Fin inst.numProjects) :
    inst.latestFinish p = inst.latestStart p + inst.duration p - 1 := rfl

/-- Time window size `γ_p = LS_p - ES_p` of project `p`. -/
def timeWindowSize (p : Fin inst.numProjects) : ℕ :=
  inst.latestStart p - inst.earliestStart p

/-- Definitional unfolding of `timeWindowSize`. -/
lemma timeWindowSize_def (p : Fin inst.numProjects) :
    inst.timeWindowSize p = inst.latestStart p - inst.earliestStart p := rfl

/-- Earliest start period `ES_{pq} = ES_p + q` (with 0-based `q : Fin d_p`, matching
`ES_p + (q + 1) - 1`) of activity `q` of project `p`. -/
def earliestActivityStart (p : Fin inst.numProjects) (q : Fin (inst.duration p)) : ℕ :=
  inst.earliestStart p + q.val

/-- Definitional unfolding of `earliestActivityStart`. -/
lemma earliestActivityStart_def (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    inst.earliestActivityStart p q = inst.earliestStart p + q.val := rfl

/-- Latest start and finish period `LS_{pq} = LF_{pq} = LS_p + q` (with 0-based `q : Fin d_p`,
matching `LS_p + (q + 1) - 1`) of activity `q` of project `p`. -/
def latestActivityStart (p : Fin inst.numProjects) (q : Fin (inst.duration p)) : ℕ :=
  inst.latestStart p + q.val

/-- Definitional unfolding of `latestActivityStart`. -/
lemma latestActivityStart_def (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    inst.latestActivityStart p q = inst.latestStart p + q.val := rfl

/-- Set of discrete periods `[ES_p, LF_p]` in which project `p` may be active. -/
def projectHorizon (p : Fin inst.numProjects) : Finset ℕ :=
  Finset.Icc (inst.earliestStart p) (inst.latestFinish p)

/-- Definitional unfolding of `projectHorizon`. -/
lemma projectHorizon_def (p : Fin inst.numProjects) :
    inst.projectHorizon p = Finset.Icc (inst.earliestStart p) (inst.latestFinish p) := rfl

/-- Membership characterization for `projectHorizon`. -/
@[simp, grind =]
lemma mem_projectHorizon_iff (p : Fin inst.numProjects) (t : ℕ) :
    t ∈ inst.projectHorizon p ↔ inst.earliestStart p ≤ t ∧ t ≤ inst.latestFinish p :=
  Finset.mem_Icc

/-- Set of discrete periods `[ES_{pq}, LS_{pq}]` in which activity `q` of project `p` can be
scheduled. -/
def activityWindow (p : Fin inst.numProjects) (q : Fin (inst.duration p)) : Finset ℕ :=
  Finset.Icc (inst.earliestActivityStart p q) (inst.latestActivityStart p q)

/-- Definitional unfolding of `activityWindow`. -/
lemma activityWindow_def (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    inst.activityWindow p q =
      Finset.Icc (inst.earliestActivityStart p q) (inst.latestActivityStart p q) := rfl

/-- Membership characterization for `activityWindow`. -/
@[simp, grind =]
lemma mem_activityWindow_iff (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    t ∈ inst.activityWindow p q ↔
      inst.earliestActivityStart p q ≤ t ∧ t ≤ inst.latestActivityStart p q :=
  Finset.mem_Icc

/-- Bridge between discrete activity time-window membership and continuous unit-duration
`Scheduling.IsInTimeWindow` on `[ES_{pq}, LS_{pq}]`. -/
theorem isInTimeWindow_iff_mem_activityWindow
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    Scheduling.IsInTimeWindow
        (inst.earliestActivityStart p q : ℝ) (inst.latestActivityStart p q : ℝ) 0 (t : ℝ) ↔
      t ∈ inst.activityWindow p q := by
  rw [Scheduling.isInTimeWindow_iff, add_zero, mem_activityWindow_iff]
  exact and_congr Nat.cast_le Nat.cast_le

/-- Set `τ_{pt} = {q ∈ {0, ..., d_p - 1} | ES_{pq} ≤ t ≤ LS_{pq}}` of activities of project `p`
that can be executed in time period `t`. -/
def eligibleActivities (p : Fin inst.numProjects) (t : ℕ) : Finset (Fin (inst.duration p)) :=
  Finset.univ.filter fun q ↦
    inst.earliestActivityStart p q ≤ t ∧ t ≤ inst.latestActivityStart p q

/-- Definitional unfolding of `eligibleActivities`. -/
lemma eligibleActivities_def (p : Fin inst.numProjects) (t : ℕ) :
    inst.eligibleActivities p t =
      Finset.univ.filter fun q ↦
        inst.earliestActivityStart p q ≤ t ∧ t ≤ inst.latestActivityStart p q := rfl

/-- Duality between `q ∈ τ_{pt}` and `t ∈ [ES_{pq}, LS_{pq}]`. -/
@[simp, grind =]
lemma mem_eligibleActivities_iff (p : Fin inst.numProjects) (t : ℕ) (q : Fin (inst.duration p)) :
    q ∈ inst.eligibleActivities p t ↔ t ∈ inst.activityWindow p q := by
  simp [eligibleActivities_def, mem_activityWindow_iff]

/-- Set `K_s = {k ∈ K | s ∈ S_k}` of internal resources capable of performing skill `s`. -/
def capableResources (s : Fin inst.numSkills) : Finset (Fin inst.numResources) :=
  Finset.univ.filter fun k ↦ s ∈ inst.skillSet k

/-- Definitional unfolding of `capableResources`. -/
lemma capableResources_def (s : Fin inst.numSkills) :
    inst.capableResources s = Finset.univ.filter fun k ↦ s ∈ inst.skillSet k := rfl

/-- Membership equivalence `k ∈ K_s ↔ s ∈ S_k`. -/
@[simp, grind =]
lemma mem_capableResources_iff (s : Fin inst.numSkills) (k : Fin inst.numResources) :
    k ∈ inst.capableResources s ↔ s ∈ inst.skillSet k := by
  simp [capableResources_def]

/-- Standing well-formedness assumptions on a `ProjectSchedulingInstance`: positive project
durations, 1-based start windows inside the horizon `T`, strictly positive efficiencies on owned
skills and zero off-skill efficiencies, nonnegative resource capacities, and nonnegative external
cost rates. -/
def IsWellFormedInstance : Prop :=
  (∀ p, 0 < inst.duration p) ∧
  (∀ p, 0 < inst.earliestStart p) ∧
  (∀ p, inst.earliestStart p ≤ inst.latestStart p) ∧
  (∀ p, inst.latestFinish p ≤ inst.horizon) ∧
  (∀ s k, s ∈ inst.skillSet k → 0 < inst.efficiency s k) ∧
  (∀ s k, s ∉ inst.skillSet k → inst.efficiency s k = 0) ∧
  (∀ k t, t ∈ Finset.Icc 1 inst.horizon → 0 ≤ inst.capacity k t) ∧
  (∀ s, 0 ≤ inst.externalCost s)

/-- Definitional unfolding of `IsWellFormedInstance`. -/
lemma isWellFormedInstance_def :
    inst.IsWellFormedInstance =
      ((∀ p, 0 < inst.duration p) ∧
      (∀ p, 0 < inst.earliestStart p) ∧
      (∀ p, inst.earliestStart p ≤ inst.latestStart p) ∧
      (∀ p, inst.latestFinish p ≤ inst.horizon) ∧
      (∀ s k, s ∈ inst.skillSet k → 0 < inst.efficiency s k) ∧
      (∀ s k, s ∉ inst.skillSet k → inst.efficiency s k = 0) ∧
      (∀ k t, t ∈ Finset.Icc 1 inst.horizon → 0 ≤ inst.capacity k t) ∧
      (∀ s, 0 ≤ inst.externalCost s)) := rfl

section WellFormedAccessors

variable {inst}

lemma IsWellFormedInstance.duration_pos (h : inst.IsWellFormedInstance) (p : Fin inst.numProjects) :
    0 < inst.duration p := h.1 p

lemma IsWellFormedInstance.earliestStart_pos (h : inst.IsWellFormedInstance)
    (p : Fin inst.numProjects) : 0 < inst.earliestStart p := h.2.1 p

lemma IsWellFormedInstance.earliestStart_le_latestStart (h : inst.IsWellFormedInstance)
    (p : Fin inst.numProjects) : inst.earliestStart p ≤ inst.latestStart p := h.2.2.1 p

lemma IsWellFormedInstance.latestFinish_le_horizon (h : inst.IsWellFormedInstance)
    (p : Fin inst.numProjects) : inst.latestFinish p ≤ inst.horizon := h.2.2.2.1 p

lemma IsWellFormedInstance.efficiency_pos (h : inst.IsWellFormedInstance)
    {s : Fin inst.numSkills} {k : Fin inst.numResources} (hs : s ∈ inst.skillSet k) :
    0 < inst.efficiency s k := h.2.2.2.2.1 s k hs

lemma IsWellFormedInstance.efficiency_eq_zero (h : inst.IsWellFormedInstance)
    {s : Fin inst.numSkills} {k : Fin inst.numResources} (hs : s ∉ inst.skillSet k) :
    inst.efficiency s k = 0 := h.2.2.2.2.2.1 s k hs

lemma IsWellFormedInstance.capacity_nonneg (h : inst.IsWellFormedInstance)
    (k : Fin inst.numResources) {t : ℕ} (ht : t ∈ Finset.Icc 1 inst.horizon) :
    0 ≤ inst.capacity k t := h.2.2.2.2.2.2.1 k t ht

lemma IsWellFormedInstance.externalCost_nonneg (h : inst.IsWellFormedInstance)
    (s : Fin inst.numSkills) : 0 ≤ inst.externalCost s := h.2.2.2.2.2.2.2 s

end WellFormedAccessors

/-- Every activity window `[ES_{pq}, LS_{pq}]` is contained in the project horizon
`[ES_p, LF_p]`. -/
theorem activityWindow_subset_projectHorizon
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    inst.activityWindow p q ⊆ inst.projectHorizon p := by
  intro t ht
  rw [mem_activityWindow_iff, earliestActivityStart_def, latestActivityStart_def] at ht
  rw [mem_projectHorizon_iff, latestFinish_def]
  have hq : q.val + 1 ≤ inst.duration p := q.isLt
  omega

/-- Under `IsWellFormedInstance`, every project horizon `[ES_p, LF_p]` lies within `{1, ..., T}`. -/
theorem projectHorizon_subset_horizon (h : inst.IsWellFormedInstance) (p : Fin inst.numProjects) :
    inst.projectHorizon p ⊆ Finset.Icc 1 inst.horizon := by
  intro t ht
  rw [mem_projectHorizon_iff] at ht
  rw [Finset.mem_Icc]
  exact ⟨(h.earliestStart_pos p).trans_le ht.1, ht.2.trans (h.latestFinish_le_horizon p)⟩

/-- Cardinality of `[ES_p, LF_p]` equals `d_p + γ_p` whenever `0 < d_p` and `ES_p ≤ LS_p`. -/
theorem card_projectHorizon (h : inst.IsWellFormedInstance) (p : Fin inst.numProjects) :
    (inst.projectHorizon p).card = inst.duration p + inst.timeWindowSize p := by
  rw [projectHorizon_def, Nat.card_Icc, latestFinish_def, timeWindowSize_def]
  have hd : 0 < inst.duration p := h.duration_pos p
  have hes : inst.earliestStart p ≤ inst.latestStart p := h.earliestStart_le_latestStart p
  omega

/-- Under `ES_p ≤ LS_p`, every activity window `[ES_{pq}, LS_{pq}]` is nonempty. -/
theorem nonempty_activityWindow (h : inst.IsWellFormedInstance)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    (inst.activityWindow p q).Nonempty := by
  refine ⟨inst.earliestActivityStart p q, ?_⟩
  rw [mem_activityWindow_iff, earliestActivityStart_def, latestActivityStart_def]
  have hes : inst.earliestStart p ≤ inst.latestStart p := h.earliestStart_le_latestStart p
  omega

end ProjectSchedulingInstance

end InstanceParameters

/-! ### Scheduling and staffing decisions, feasibility, and schedule matrix bijection -/

section DecisionsAndFeasibility

/-- Binary activity-period schedule array `z_{pqt}`. -/
abbrev ScheduleVec (inst : ProjectSchedulingInstance) : Type :=
  (p : Fin inst.numProjects) → Fin (inst.duration p) → ℕ → ℝ

/-- Two-dimensional schedule matrix `Z_{pq}` storing the execution period of activity `q` of
project `p`. -/
abbrev ScheduleMatrix (inst : ProjectSchedulingInstance) : Type :=
  (p : Fin inst.numProjects) → Fin (inst.duration p) → ℕ

/-- Staffing allocation array `x_{ptsk}` measuring effective work time assigned to internal
resource `k` in skill `s` during period `t` for project `p`. -/
abbrev StaffingVec (inst : ProjectSchedulingInstance) : Type :=
  Fin inst.numProjects → ℕ → Fin inst.numSkills → Fin inst.numResources → ℝ

/-- Feasibility predicate for a binary schedule `z`: each activity `q` of project `p` is binary
on `[ES_{pq}, LS_{pq}]` (and `0` outside), scheduled in a single period, and executed in strictly
ascending period order. -/
def ProjectSchedulingInstance.IsFeasibleSchedule
    (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) : Prop :=
  (∀ p q t, t ∈ inst.activityWindow p q → Optimization.IsBinary (z p q t)) ∧
  (∀ p q t, t ∉ inst.activityWindow p q → z p q t = 0) ∧
  (∀ p q, ∑ t ∈ inst.activityWindow p q, z p q t = 1) ∧
  (∀ p (q : ℕ) (hq : q + 1 < inst.duration p),
    (∑ t ∈ inst.activityWindow p ⟨q, Nat.lt_of_succ_lt hq⟩,
      (t : ℝ) * z p ⟨q, Nat.lt_of_succ_lt hq⟩ t) <
    ∑ t ∈ inst.activityWindow p ⟨q + 1, hq⟩, (t : ℝ) * z p ⟨q + 1, hq⟩ t)

/-- Definitional unfolding of `IsFeasibleSchedule`. -/
lemma isFeasibleSchedule_def (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) :
    inst.IsFeasibleSchedule z =
      ((∀ p q t, t ∈ inst.activityWindow p q → Optimization.IsBinary (z p q t)) ∧
      (∀ p q t, t ∉ inst.activityWindow p q → z p q t = 0) ∧
      (∀ p q, ∑ t ∈ inst.activityWindow p q, z p q t = 1) ∧
      (∀ p (q : ℕ) (hq : q + 1 < inst.duration p),
        (∑ t ∈ inst.activityWindow p ⟨q, Nat.lt_of_succ_lt hq⟩,
          (t : ℝ) * z p ⟨q, Nat.lt_of_succ_lt hq⟩ t) <
        ∑ t ∈ inst.activityWindow p ⟨q + 1, hq⟩, (t : ℝ) * z p ⟨q + 1, hq⟩ t)) := rfl

lemma ProjectSchedulingInstance.IsFeasibleSchedule.isBinary
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst} (hz : inst.IsFeasibleSchedule z)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) {t : ℕ}
    (ht : t ∈ inst.activityWindow p q) : Optimization.IsBinary (z p q t) :=
  hz.1 p q t ht

lemma ProjectSchedulingInstance.IsFeasibleSchedule.eq_zero_of_notMem
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst} (hz : inst.IsFeasibleSchedule z)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) {t : ℕ}
    (ht : t ∉ inst.activityWindow p q) : z p q t = 0 :=
  hz.2.1 p q t ht

lemma ProjectSchedulingInstance.IsFeasibleSchedule.sum_eq_one
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst} (hz : inst.IsFeasibleSchedule z)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    ∑ t ∈ inst.activityWindow p q, z p q t = 1 :=
  hz.2.2.1 p q

lemma ProjectSchedulingInstance.IsFeasibleSchedule.precedence
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst} (hz : inst.IsFeasibleSchedule z)
    (p : Fin inst.numProjects) (q : ℕ) (hq : q + 1 < inst.duration p) :
    (∑ t ∈ inst.activityWindow p ⟨q, Nat.lt_of_succ_lt hq⟩,
      (t : ℝ) * z p ⟨q, Nat.lt_of_succ_lt hq⟩ t) <
    ∑ t ∈ inst.activityWindow p ⟨q + 1, hq⟩, (t : ℝ) * z p ⟨q + 1, hq⟩ t :=
  hz.2.2.2 p q hq

/-- Feasibility predicate for a schedule matrix `Z_{pq}`: each activity `q` of project `p` is
assigned a period `Z_{pq} ∈ [ES_{pq}, LS_{pq}]`, strictly increasing in `q`. -/
def ProjectSchedulingInstance.IsFeasibleScheduleMatrix
    (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) : Prop :=
  (∀ p q, Z p q ∈ inst.activityWindow p q) ∧
  (∀ p (q : ℕ) (hq : q + 1 < inst.duration p),
    Z p ⟨q, Nat.lt_of_succ_lt hq⟩ < Z p ⟨q + 1, hq⟩)

/-- Definitional unfolding of `IsFeasibleScheduleMatrix`. -/
lemma isFeasibleScheduleMatrix_def (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    inst.IsFeasibleScheduleMatrix Z =
      ((∀ p q, Z p q ∈ inst.activityWindow p q) ∧
      (∀ p (q : ℕ) (hq : q + 1 < inst.duration p),
        Z p ⟨q, Nat.lt_of_succ_lt hq⟩ < Z p ⟨q + 1, hq⟩)) := rfl

lemma ProjectSchedulingInstance.IsFeasibleScheduleMatrix.mem_activityWindow
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    Z p q ∈ inst.activityWindow p q :=
  hZ.1 p q

lemma ProjectSchedulingInstance.IsFeasibleScheduleMatrix.mem_projectHorizon
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    Z p q ∈ inst.projectHorizon p :=
  inst.activityWindow_subset_projectHorizon p q (hZ.1 p q)

lemma ProjectSchedulingInstance.IsFeasibleScheduleMatrix.lt_succ
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (p : Fin inst.numProjects)
    (q : ℕ) (hq : q + 1 < inst.duration p) :
    Z p ⟨q, Nat.lt_of_succ_lt hq⟩ < Z p ⟨q + 1, hq⟩ :=
  hZ.2 p q hq

private lemma existsUnique_eq_one_of_sum_binary {s : Finset ℕ} {f : ℕ → ℝ}
    (hbin : ∀ t ∈ s, Optimization.IsBinary (f t)) (hsum : ∑ t ∈ s, f t = 1) :
    ∃! t ∈ s, f t = 1 := by
  have hex : ∃ t ∈ s, f t = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ t ∈ s, f t = 0 := fun t ht ↦ (hbin t ht).eq_zero_of_ne_one (hnone t ht)
    rw [Finset.sum_eq_zero hzero] at hsum
    norm_num at hsum
  rcases hex with ⟨t₀, ht₀s, ht₀⟩
  refine ⟨t₀, ⟨ht₀s, ht₀⟩, ?_⟩
  rintro t₁ ⟨ht₁s, ht₁⟩
  by_contra hne
  have hnonneg : ∀ t ∈ s, 0 ≤ f t := fun t ht ↦ (hbin t ht).nonneg
  have hpair : f t₀ + f t₁ ≤ ∑ t ∈ s, f t := by
    rw [← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset_iff.mpr ⟨ht₀s, Finset.singleton_subset_iff.mpr ht₁s⟩)
      (fun t ht _ ↦ hnonneg t ht)
  linarith

private lemma sum_mul_eq_of_eq_one {s : Finset ℕ} {f : ℕ → ℝ} {t₀ : ℕ}
    (hbin : ∀ t ∈ s, Optimization.IsBinary (f t)) (hsum : ∑ t ∈ s, f t = 1)
    (ht₀s : t₀ ∈ s) (ht₀ : f t₀ = 1) :
    ∑ t ∈ s, (t : ℝ) * f t = (t₀ : ℝ) := by
  have hu := existsUnique_eq_one_of_sum_binary hbin hsum
  have hother : ∀ t ∈ s, t ≠ t₀ → f t = 0 := fun t ht hne ↦ by
    rcases hbin t ht with h0 | h1
    · exact h0
    · exact absurd (hu.unique ⟨ht, h1⟩ ⟨ht₀s, ht₀⟩) hne
  rw [Finset.sum_eq_single t₀]
  · rw [ht₀, mul_one]
  · intro t ht hne
    rw [hother t ht hne, mul_zero]
  · intro hnot
    exact absurd ht₀s hnot

/-- Extract the schedule matrix `Z_{pq}` from a binary schedule `z_{pqt}`. -/
noncomputable def scheduleMatrixOfVec
    (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) : ScheduleMatrix inst :=
  fun p q ↦ Classical.epsilon fun t ↦ t ∈ inst.activityWindow p q ∧ z p q t = 1

/-- Definitional unfolding of `scheduleMatrixOfVec`. -/
lemma scheduleMatrixOfVec_def (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) :
    scheduleMatrixOfVec inst z =
      fun p q ↦ Classical.epsilon fun t ↦ t ∈ inst.activityWindow p q ∧ z p q t = 1 := rfl

private lemma scheduleMatrixOfVec_spec {inst : ProjectSchedulingInstance} {z : ScheduleVec inst}
    (hz : inst.IsFeasibleSchedule z) (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    scheduleMatrixOfVec inst z p q ∈ inst.activityWindow p q ∧
      z p q (scheduleMatrixOfVec inst z p q) = 1 := by
  have hu := existsUnique_eq_one_of_sum_binary (hz.1 p q) (hz.2.2.1 p q)
  simpa only [scheduleMatrixOfVec_def] using Classical.epsilon_spec hu.exists

/-- Convert a schedule matrix `Z_{pq}` into its binary indicator array `z_{pqt}`. -/
def scheduleVecOfMatrix
    (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) : ScheduleVec inst :=
  fun p q t ↦ if t = Z p q then 1 else 0

/-- Definitional unfolding of `scheduleVecOfMatrix`. -/
lemma scheduleVecOfMatrix_def (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    scheduleVecOfMatrix inst Z = fun p q t ↦ if t = Z p q then 1 else 0 := rfl

/-- Evaluation formula for `scheduleVecOfMatrix`. -/
@[simp, grind =]
lemma scheduleVecOfMatrix_apply (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) (t : ℕ) :
    scheduleVecOfMatrix inst Z p q t = if t = Z p q then 1 else 0 := rfl

/-- A schedule matrix `Z` yields a feasible binary schedule `scheduleVecOfMatrix inst Z`. -/
theorem isFeasibleSchedule_scheduleVecOfMatrix
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) :
    inst.IsFeasibleSchedule (scheduleVecOfMatrix inst Z) := by
  refine ⟨fun p q t _ ↦ ?_, fun p q t ht ↦ ?_, fun p q ↦ ?_, fun p q hq ↦ ?_⟩
  · simp only [scheduleVecOfMatrix_apply]
    exact Optimization.isBinary_ite (t = Z p q)
  · have hne : t ≠ Z p q := fun heq ↦ ht (heq ▸ hZ.1 p q)
    simp [scheduleVecOfMatrix_apply, hne]
  · rw [Finset.sum_eq_single (Z p q)]
    · simp [scheduleVecOfMatrix_apply]
    · intro t _ hne
      simp [scheduleVecOfMatrix_apply, hne]
    · intro hnot
      exact absurd (hZ.1 p q) hnot
  · have hsum_eq : ∀ q' : Fin (inst.duration p),
        (∑ t ∈ inst.activityWindow p q', (t : ℝ) * scheduleVecOfMatrix inst Z p q' t) =
          (Z p q' : ℝ) := fun q' ↦ by
      rw [Finset.sum_eq_single (Z p q')]
      · simp [scheduleVecOfMatrix_apply]
      · intro t _ hne
        simp [scheduleVecOfMatrix_apply, hne]
      · intro hnot
        exact absurd (hZ.1 p q') hnot
    rw [hsum_eq, hsum_eq]
    exact Nat.cast_lt.mpr (hZ.2 p q hq)

/-- A feasible binary schedule `z` yields a feasible schedule matrix
`scheduleMatrixOfVec inst z`. -/
theorem isFeasibleScheduleMatrix_scheduleMatrixOfVec
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst}
    (hz : inst.IsFeasibleSchedule z) :
    inst.IsFeasibleScheduleMatrix (scheduleMatrixOfVec inst z) := by
  refine ⟨fun p q ↦ (scheduleMatrixOfVec_spec hz p q).1, fun p q hq ↦ ?_⟩
  have hlt := hz.2.2.2 p q hq
  have h1 := sum_mul_eq_of_eq_one (hz.1 p ⟨q, Nat.lt_of_succ_lt hq⟩)
    (hz.2.2.1 p ⟨q, Nat.lt_of_succ_lt hq⟩)
    (scheduleMatrixOfVec_spec hz p ⟨q, Nat.lt_of_succ_lt hq⟩).1
    (scheduleMatrixOfVec_spec hz p ⟨q, Nat.lt_of_succ_lt hq⟩).2
  have h2 := sum_mul_eq_of_eq_one (hz.1 p ⟨q + 1, hq⟩)
    (hz.2.2.1 p ⟨q + 1, hq⟩)
    (scheduleMatrixOfVec_spec hz p ⟨q + 1, hq⟩).1
    (scheduleMatrixOfVec_spec hz p ⟨q + 1, hq⟩).2
  rw [h1, h2] at hlt
  exact Nat.cast_lt.mp hlt

/-- Explicit bijection between feasible binary schedules `z_{pqt}` and feasible schedule matrices
`Z_{pq}`. -/
noncomputable def feasibleScheduleEquiv (inst : ProjectSchedulingInstance) :
    {z : ScheduleVec inst // inst.IsFeasibleSchedule z} ≃
      {Z : ScheduleMatrix inst // inst.IsFeasibleScheduleMatrix Z} where
  toFun z := ⟨scheduleMatrixOfVec inst z.1, isFeasibleScheduleMatrix_scheduleMatrixOfVec z.2⟩
  invFun Z := ⟨scheduleVecOfMatrix inst Z.1, isFeasibleSchedule_scheduleVecOfMatrix Z.2⟩
  left_inv z := by
    ext p q t
    simp only [scheduleVecOfMatrix_apply]
    split_ifs with ht
    · rw [ht]
      exact (scheduleMatrixOfVec_spec z.2 p q).2.symm
    · by_cases hwin : t ∈ inst.activityWindow p q
      · have hu := existsUnique_eq_one_of_sum_binary (z.2.1 p q) (z.2.2.2.1 p q)
        rcases z.2.1 p q t hwin with h0 | h1
        · exact h0.symm
        · exact absurd (hu.unique ⟨hwin, h1⟩ (scheduleMatrixOfVec_spec z.2 p q)) ht
      · exact (z.2.2.1 p q t hwin).symm
  right_inv Z := by
    ext p q
    have hfeas := isFeasibleSchedule_scheduleVecOfMatrix Z.2
    have hu := existsUnique_eq_one_of_sum_binary (hfeas.1 p q) (hfeas.2.2.1 p q)
    refine hu.unique (scheduleMatrixOfVec_spec hfeas p q) ⟨Z.2.1 p q, ?_⟩
    simp [scheduleVecOfMatrix_apply]

/-- Evaluation of `feasibleScheduleEquiv` on the schedule matrix component. -/
@[simp, grind =]
lemma feasibleScheduleEquiv_apply_coe (inst : ProjectSchedulingInstance)
    (z : {z : ScheduleVec inst // inst.IsFeasibleSchedule z}) :
    (feasibleScheduleEquiv inst z).1 = scheduleMatrixOfVec inst z.1 := rfl

/-- Evaluation of `(feasibleScheduleEquiv inst).symm` on the binary schedule component. -/
@[simp, grind =]
lemma feasibleScheduleEquiv_symm_apply_coe (inst : ProjectSchedulingInstance)
    (Z : {Z : ScheduleMatrix inst // inst.IsFeasibleScheduleMatrix Z}) :
    ((feasibleScheduleEquiv inst).symm Z).1 = scheduleVecOfMatrix inst Z.1 := rfl

/-- Round-trip identity `scheduleVecOfMatrix inst (scheduleMatrixOfVec inst z) = z` on feasible
binary schedules. -/
theorem scheduleVecOfMatrix_scheduleMatrixOfVec {inst : ProjectSchedulingInstance}
    {z : ScheduleVec inst} (hz : inst.IsFeasibleSchedule z) :
    scheduleVecOfMatrix inst (scheduleMatrixOfVec inst z) = z :=
  congrArg Subtype.val ((feasibleScheduleEquiv inst).left_inv ⟨z, hz⟩)

/-- Round-trip identity `scheduleMatrixOfVec inst (scheduleVecOfMatrix inst Z) = Z` on feasible
schedule matrices. -/
theorem scheduleMatrixOfVec_scheduleVecOfMatrix {inst : ProjectSchedulingInstance}
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z) :
    scheduleMatrixOfVec inst (scheduleVecOfMatrix inst Z) = Z :=
  congrArg Subtype.val ((feasibleScheduleEquiv inst).right_inv ⟨Z, hZ⟩)

/-- In any feasible schedule matrix `Z`, the activity periods `q ↦ Z_{pq}` are strictly increasing
and hence injective for each project `p`. -/
theorem strictMono_scheduleMatrix {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (p : Fin inst.numProjects) :
    StrictMono (Z p) := by
  intro q₁ q₂ hlt
  rcases q₁ with ⟨i, hi⟩
  rcases q₂ with ⟨j, hj⟩
  change i < j at hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  clear hlt
  induction k with
  | zero =>
    simpa using hZ.2 p i hj
  | succ k ih =>
    have hmid : i + k + 1 < inst.duration p := Nat.lt_of_succ_lt hj
    exact (ih hmid).trans (hZ.2 p (i + k + 1) hj)

/-- No-parallel-activity property: in any feasible schedule `z`, at most one
activity `q` of project `p` is executed in any time period `t`, so `∑_{q ∈ τ_{pt}} z_{pqt} ≤ 1`
(and the sum is binary). -/
theorem sum_eligibleActivities_isBinary {inst : ProjectSchedulingInstance} {z : ScheduleVec inst}
    (hz : inst.IsFeasibleSchedule z) (p : Fin inst.numProjects) (t : ℕ) :
    Optimization.IsBinary (∑ q ∈ inst.eligibleActivities p t, z p q t) := by
  let Z := feasibleScheduleEquiv inst ⟨z, hz⟩
  have hzeq : z = scheduleVecOfMatrix inst Z.1 :=
    (scheduleVecOfMatrix_scheduleMatrixOfVec hz).symm
  rw [hzeq]
  have hinj : Function.Injective (Z.1 p) := (strictMono_scheduleMatrix Z.2 p).injective
  by_cases hex : ∃ q ∈ inst.eligibleActivities p t, Z.1 p q = t
  · rcases hex with ⟨q₀, hq₀, hZq₀⟩
    rw [Finset.sum_eq_single q₀]
    · simp only [scheduleVecOfMatrix_apply, hZq₀, ↓reduceIte]
      exact Optimization.isBinary_one
    · intro q _ hne
      have hZne : t ≠ Z.1 p q := fun heq ↦ hne (hinj (hZq₀.trans heq)).symm
      simp [scheduleVecOfMatrix_apply, hZne]
    · intro hnot
      exact absurd hq₀ hnot
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact Optimization.isBinary_zero
    · intro q hq
      simp [scheduleVecOfMatrix_apply, Ne.symm (hex q hq)]

/-- For any feasible schedule `z`, project `p`, and period `t`, `∑_{q ∈ τ_{pt}} z_{pqt} ≤ 1`. -/
theorem sum_eligibleActivities_le_one {inst : ProjectSchedulingInstance} {z : ScheduleVec inst}
    (hz : inst.IsFeasibleSchedule z) (p : Fin inst.numProjects) (t : ℕ) :
    ∑ q ∈ inst.eligibleActivities p t, z p q t ≤ 1 :=
  (sum_eligibleActivities_isBinary hz p t).le_one

/-- Feasibility predicate for a staffing plan `x_{ptsk}`: nonnegativity, support restriction to
`(t ∈ [ES_p, LF_p], k ∈ K_s)`, and internal capacity limits
`∑_{p, s ∈ S_k} x_{ptsk} / η_{sk} ≤ a_{kt}` for all `k ∈ K` and `t ∈ {1, ..., T}`. -/
def ProjectSchedulingInstance.IsFeasibleStaffing
    (inst : ProjectSchedulingInstance) (x : StaffingVec inst) : Prop :=
  (∀ p t s k, 0 ≤ x p t s k) ∧
  (∀ p t s k, (t ∉ inst.projectHorizon p ∨ k ∉ inst.capableResources s) → x p t s k = 0) ∧
  (∀ k t, t ∈ Finset.Icc 1 inst.horizon →
    (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
      (1 / inst.efficiency s k) * x p t s k) ≤ inst.capacity k t)

/-- Definitional unfolding of `IsFeasibleStaffing`. -/
lemma isFeasibleStaffing_def (inst : ProjectSchedulingInstance) (x : StaffingVec inst) :
    inst.IsFeasibleStaffing x =
      ((∀ p t s k, 0 ≤ x p t s k) ∧
      (∀ p t s k, (t ∉ inst.projectHorizon p ∨ k ∉ inst.capableResources s) → x p t s k = 0) ∧
      (∀ k t, t ∈ Finset.Icc 1 inst.horizon →
        (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
          (1 / inst.efficiency s k) * x p t s k) ≤ inst.capacity k t)) := rfl

lemma ProjectSchedulingInstance.IsFeasibleStaffing.nonneg
    {inst : ProjectSchedulingInstance} {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) (k : Fin inst.numResources) :
    0 ≤ x p t s k :=
  hx.1 p t s k

lemma ProjectSchedulingInstance.IsFeasibleStaffing.eq_zero_of_notMem
    {inst : ProjectSchedulingInstance} {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) (k : Fin inst.numResources)
    (hnot : t ∉ inst.projectHorizon p ∨ k ∉ inst.capableResources s) :
    x p t s k = 0 :=
  hx.2.1 p t s k hnot

lemma ProjectSchedulingInstance.IsFeasibleStaffing.capacity_le
    {inst : ProjectSchedulingInstance} {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x)
    (k : Fin inst.numResources) {t : ℕ} (ht : t ∈ Finset.Icc 1 inst.horizon) :
    (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
      (1 / inst.efficiency s k) * x p t s k) ≤ inst.capacity k t :=
  hx.2.2 k t ht

/-- Joint first-stage feasibility of a scheduling-staffing pair `(z, x)`. -/
def ProjectSchedulingInstance.IsFeasibleSolution
    (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) (x : StaffingVec inst) : Prop :=
  inst.IsFeasibleSchedule z ∧ inst.IsFeasibleStaffing x

/-- Definitional unfolding of `IsFeasibleSolution`. -/
lemma isFeasibleSolution_def
    (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) (x : StaffingVec inst) :
    inst.IsFeasibleSolution z x = (inst.IsFeasibleSchedule z ∧ inst.IsFeasibleStaffing x) := rfl

/-- Equivalence characterization of `IsFeasibleSolution`. -/
@[simp, grind =]
lemma isFeasibleSolution_iff
    (inst : ProjectSchedulingInstance) (z : ScheduleVec inst) (x : StaffingVec inst) :
    inst.IsFeasibleSolution z x ↔ inst.IsFeasibleSchedule z ∧ inst.IsFeasibleStaffing x :=
  Iff.rfl

lemma ProjectSchedulingInstance.IsFeasibleSolution.schedule
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst} {x : StaffingVec inst}
    (h : inst.IsFeasibleSolution z x) : inst.IsFeasibleSchedule z := h.1

lemma ProjectSchedulingInstance.IsFeasibleSolution.staffing
    {inst : ProjectSchedulingInstance} {z : ScheduleVec inst} {x : StaffingVec inst}
    (h : inst.IsFeasibleSolution z x) : inst.IsFeasibleStaffing x := h.2

/-- Under `IsWellFormedInstance`, the zero staffing plan `x = 0` is always feasible. -/
theorem isFeasibleStaffing_zero {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) :
    inst.IsFeasibleStaffing (fun _ _ _ _ ↦ 0) := by
  refine ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ rfl, fun k t ht ↦ ?_⟩
  simp only [mul_zero, Finset.sum_const_zero]
  exact h.capacity_nonneg k ht

end DecisionsAndFeasibility

/-! ### Recourse objective function, expectation interchange, and convexity -/

section ObjectiveAndConvexity

/-- Realization array `d_{psq}` of work package effective work times. -/
abbrev DemandArray (inst : ProjectSchedulingInstance) : Type :=
  (p : Fin inst.numProjects) → Fin inst.numSkills → Fin (inst.duration p) → ℝ

/-- Scenario-level total external recourse cost `G(z, x, d)`:
`∑_{p ∈ P} ∑_{t = ES_p}^{LF_p} ∑_{s ∈ S}
c_s^e [∑_{q ∈ τ_{pt}} d_{psq} z_{pqt} - ∑_{k ∈ K_s} x_{ptsk}]^+`. -/
def scenarioExternalCost (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) : ℝ :=
  ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
    inst.externalCost s * ProbabilityTheory.callPayoff
      (∑ k ∈ inst.capableResources s, x p t s k)
      (∑ q ∈ inst.eligibleActivities p t, d p s q * z p q t)

/-- Definitional unfolding of `scenarioExternalCost`. -/
lemma scenarioExternalCost_def (inst : ProjectSchedulingInstance) (d : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    scenarioExternalCost inst d z x =
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * ProbabilityTheory.callPayoff
          (∑ k ∈ inst.capableResources s, x p t s k)
          (∑ q ∈ inst.eligibleActivities p t, d p s q * z p q t) := rfl

/-- Expected external recourse cost `g(z, x) = E[G(z, x, ξ)]`. -/
noncomputable def expectedExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) : ℝ :=
  ∫ ω, scenarioExternalCost inst (demand ω) z x ∂μ

/-- Definitional unfolding of `expectedExternalCost`. -/
lemma expectedExternalCost_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    expectedExternalCost inst μ demand z x =
      ∫ ω, scenarioExternalCost inst (demand ω) z x ∂μ := rfl

/-- Nonnegativity of `scenarioExternalCost` under nonnegative external cost rates. -/
theorem scenarioExternalCost_nonneg {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (d : DemandArray inst)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    0 ≤ scenarioExternalCost inst d z x := by
  rw [scenarioExternalCost_def]
  refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun s _ ↦ ?_
  exact mul_nonneg (h.externalCost_nonneg s) (ProbabilityTheory.callPayoff_nonneg _ _)

/-- Nonnegativity of `expectedExternalCost` under nonnegative external cost rates. -/
theorem expectedExternalCost_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst) (x : StaffingVec inst) :
    0 ≤ expectedExternalCost inst μ demand z x := by
  rw [expectedExternalCost_def]
  exact integral_nonneg fun ω ↦ scenarioExternalCost_nonneg h (demand ω) z x

/-- Integrability of each period-skill recourse term when work package demands are integrable. -/
theorem integrable_periodSkillCallPayoff {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst)
    (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills) :
    Integrable (fun ω ↦ ProbabilityTheory.callPayoff
      (∑ k ∈ inst.capableResources s, x p t s k)
      (∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t)) μ := by
  set cap : ℝ := ∑ k ∈ inst.capableResources s, x p t s k
  set load : Ω → ℝ := fun ω ↦ ∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t
  have hload_int : Integrable load μ :=
    integrable_finsetSum (inst.eligibleActivities p t) fun q _ ↦ (hint p s q).mul_const (z p q t)
  have hmeas : AEStronglyMeasurable (fun ω ↦ ProbabilityTheory.callPayoff cap (load ω)) μ :=
    (ProbabilityTheory.lipschitzWith_one_callPayoff_right cap).continuous.comp_aestronglyMeasurable
      hload_int.aestronglyMeasurable
  refine ((integrable_const |cap|).add hload_int.norm).mono' hmeas (ae_of_all μ fun ω ↦ ?_)
  change ‖ProbabilityTheory.callPayoff cap (load ω)‖ ≤ |cap| + ‖load ω‖
  rw [Real.norm_eq_abs, ProbabilityTheory.callPayoff_apply, Real.norm_eq_abs]
  rcases le_total (load ω) cap with hle | hge
  · rw [max_eq_right (sub_nonpos.mpr hle), abs_zero]
    positivity
  · rw [max_eq_left (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith [le_abs_self (load ω), neg_le_abs cap]

/-- Bochner integrability of the total scenario external cost `G(z, x, ξ)`. -/
theorem integrable_scenarioExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    Integrable (fun ω ↦ scenarioExternalCost inst (demand ω) z x) μ := by
  simp_rw [scenarioExternalCost_def]
  refine integrable_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum (inst.projectHorizon p) fun t _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ ?_
  exact (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
    (inst.externalCost s)

/-- Exact equivalence between `g(z, x) = E[G(z, x, ξ)]` and the explicit sum of expected
external costs over projects `p`, periods `t ∈ [ES_p, LF_p]`, and skills `s`. -/
theorem expectedExternalCost_eq_sum_integral {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    expectedExternalCost inst μ demand z x =
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * ∫ ω, ProbabilityTheory.callPayoff
          (∑ k ∈ inst.capableResources s, x p t s k)
          (∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t) ∂μ := by
  rw [expectedExternalCost_def]
  simp_rw [scenarioExternalCost_def]
  rw [integral_finsetSum Finset.univ fun p _ ↦
    integrable_finsetSum (inst.projectHorizon p) fun t _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦
        (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
          (inst.externalCost s)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum (inst.projectHorizon p) fun t _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦
      (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
        (inst.externalCost s)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun s _ ↦
    (integrable_periodSkillCallPayoff inst μ demand hint z x p t s).const_mul
      (inst.externalCost s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact integral_const_mul (inst.externalCost s) _

/-- Convexity of the scenario external cost `x ↦ G(z, x, d)` with respect to staffing decisions
`x` for any fixed schedule `z` and realization `d`. -/
theorem convexOn_scenarioExternalCost_staffing {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (d : DemandArray inst) (z : ScheduleVec inst) :
    ConvexOn ℝ Set.univ (fun x : StaffingVec inst ↦ scenarioExternalCost inst d z x) := by
  refine ⟨convex_univ, fun (x₁ : StaffingVec inst) _ (x₂ : StaffingVec inst) _ a b ha hb hab ↦ ?_⟩
  simp only [scenarioExternalCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun t _ ↦
    Finset.sum_le_sum fun s _ ↦ ?_
  have hlin : (∑ k ∈ inst.capableResources s, (a • x₁ + b • x₂) p t s k) =
      a * (∑ k ∈ inst.capableResources s, x₁ p t s k) +
      b * (∑ k ∈ inst.capableResources s, x₂ p t s k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  have hconv := (ProbabilityTheory.convexOn_callPayoff_left
    (∑ q ∈ inst.eligibleActivities p t, d p s q * z p q t)).2
    (Set.mem_univ (∑ k ∈ inst.capableResources s, x₁ p t s k))
    (Set.mem_univ (∑ k ∈ inst.capableResources s, x₂ p t s k)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (h.externalCost_nonneg s)
  linarith

/-- Convexity of the expected external cost `x ↦ g(z, x)` with respect to staffing decisions `x`
for any fixed schedule `z`. -/
theorem convexOn_expectedExternalCost_staffing {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance) (μ : Measure Ω)
    [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst) :
    ConvexOn ℝ Set.univ (fun x : StaffingVec inst ↦ expectedExternalCost inst μ demand z x) := by
  refine ⟨convex_univ, fun (x₁ : StaffingVec inst) _ (x₂ : StaffingVec inst) _ a b ha hb hab ↦ ?_⟩
  simp only [expectedExternalCost_def]
  have hi₁ := integrable_scenarioExternalCost inst μ demand hint z x₁
  have hi₂ := integrable_scenarioExternalCost inst μ demand hint z x₂
  have hi_comb := integrable_scenarioExternalCost inst μ demand hint z (a • x₁ + b • x₂)
  have hpt : ∫ ω, scenarioExternalCost inst (demand ω) z (a • x₁ + b • x₂) ∂μ ≤
      ∫ ω, (a * scenarioExternalCost inst (demand ω) z x₁ +
        b * scenarioExternalCost inst (demand ω) z x₂) ∂μ := by
    refine integral_mono hi_comb ((hi₁.const_mul a).add (hi₂.const_mul b)) fun ω ↦ ?_
    have hc := (convexOn_scenarioExternalCost_staffing h (demand ω) z).2
      (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simpa only [smul_eq_mul] using hc
  rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul,
    integral_const_mul] at hpt
  simpa only [smul_eq_mul] using hpt

end ObjectiveAndConvexity

/-! ### Worked example and joint feasibility witness -/

section WorkedExample

/-- Single-project worked instance with `ES_0 = 1`, `LS_0 = 3`, `d_0 = 3`, `T = 5` (`LF_0 = 5`),
and employee skill efficiency `η_{0,0} = 1.25`, illustrating feasible interrupted schedules
`(1, 2, 3)`, `(1, 4, 5)`, `(2, 3, 5)`, `(3, 4, 5)`, the infeasible schedule `(2, 4, 6)` exceeding
`LF_0 = 5`, and real work time `10 / 1.25 = 8`. -/
def workedScheduleExampleInstance : ProjectSchedulingInstance where
  numProjects := 1
  numSkills := 1
  numResources := 1
  horizon := 5
  duration := fun _ ↦ 3
  earliestStart := fun _ ↦ 1
  latestStart := fun _ ↦ 3
  skillSet := fun _ ↦ ({0} : Finset (Fin 1))
  efficiency := fun _ _ ↦ 1.25
  capacity := fun _ _ ↦ 20
  externalCost := fun _ ↦ 800

/-- Verification of the worked schedule example (`ES_0 = 1, LS_0 = 3, d_0 = 3, LF_0 = 5,
η_{0,0} = 1.25`): schedules `(1, 2, 3)`, `(1, 4, 5)`, `(2, 3, 5)`, and `(3, 4, 5)` are feasible,
`(2, 4, 6)` is infeasible because activity `2` exceeds `LF_0 = 5`, and `10 / η_{0,0} = 8`. -/
theorem workedScheduleExample_spec :
    workedScheduleExampleInstance.IsWellFormedInstance ∧
    workedScheduleExampleInstance.latestFinish ⟨0, by decide⟩ = 5 ∧
    (10 : ℝ) / workedScheduleExampleInstance.efficiency ⟨0, by decide⟩ ⟨0, by decide⟩ = 8 ∧
    workedScheduleExampleInstance.IsFeasibleScheduleMatrix (fun _ ↦ ![1, 2, 3]) ∧
    workedScheduleExampleInstance.IsFeasibleScheduleMatrix (fun _ ↦ ![1, 4, 5]) ∧
    workedScheduleExampleInstance.IsFeasibleScheduleMatrix (fun _ ↦ ![2, 3, 5]) ∧
    workedScheduleExampleInstance.IsFeasibleScheduleMatrix (fun _ ↦ ![3, 4, 5]) ∧
    ¬ workedScheduleExampleInstance.IsFeasibleScheduleMatrix (fun _ ↦ ![2, 4, 6]) := by
  have hfeas : ∀ row : Fin 3 → ℕ,
      row 0 ∈ Finset.Icc 1 3 → row 1 ∈ Finset.Icc 2 4 → row 2 ∈ Finset.Icc 3 5 →
      row 0 < row 1 → row 1 < row 2 →
      workedScheduleExampleInstance.IsFeasibleScheduleMatrix (fun _ ↦ row) := by
    intro row h0 h1 h2 h01 h12
    refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
    · fin_cases p
      fin_cases q
      · exact h0
      · exact h1
      · exact h2
    · fin_cases p
      dsimp [workedScheduleExampleInstance] at hq
      rcases q with _ | _ | n
      · exact h01
      · exact h12
      · omega
  refine ⟨?_, by decide, by dsimp [workedScheduleExampleInstance]; norm_num,
    hfeas ![1, 2, 3] (by decide) (by decide) (by decide) (by decide) (by decide),
    hfeas ![1, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide),
    hfeas ![2, 3, 5] (by decide) (by decide) (by decide) (by decide) (by decide),
    hfeas ![3, 4, 5] (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; fin_cases p; decide
    · intro p; fin_cases p; decide
    · intro p; fin_cases p; decide
    · intro p; fin_cases p; decide
    · intro s k _; fin_cases s; fin_cases k; dsimp [workedScheduleExampleInstance]; norm_num
    · intro s k hsk; fin_cases s; fin_cases k; exact absurd (by decide) hsk
    · intro _ _ _; dsimp [workedScheduleExampleInstance]; norm_num
    · intro s; fin_cases s; dsimp [workedScheduleExampleInstance]; norm_num
  · intro hbad
    have hmem := hbad.mem_activityWindow ⟨0, by decide⟩ ⟨2, by decide⟩
    exact absurd hmem (by decide)

/-- Concrete two-project, two-skill, two-resource benchmark instance with positive time-window
slack (`γ_0 = 1, γ_1 = 2`) and heterogeneous employee skill efficiencies. -/
def exampleSchedulingInstance : ProjectSchedulingInstance where
  numProjects := 2
  numSkills := 2
  numResources := 2
  horizon := 5
  duration := ![3, 2]
  earliestStart := ![2, 1]
  latestStart := ![3, 3]
  skillSet := ![({0, 1} : Finset (Fin 2)), ({1} : Finset (Fin 2))]
  efficiency := fun s k ↦
    match s.val, k.val with
    | 0, 0 => 1.25
    | 1, 0 => 1.0
    | 1, 1 => 0.8
    | _, _ => 0
  capacity := fun _ _ ↦ 20
  externalCost := ![800, 900]

/-- Verification that `exampleSchedulingInstance` satisfies `IsWellFormedInstance`. -/
theorem isWellFormed_exampleSchedulingInstance :
    exampleSchedulingInstance.IsWellFormedInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro s k hsk
    fin_cases s <;> fin_cases k <;>
      first | exact absurd hsk (by decide) | (dsimp [exampleSchedulingInstance]; norm_num)
  · intro s k hsk
    fin_cases s <;> fin_cases k <;>
      first | exact absurd (by decide) hsk | (dsimp [exampleSchedulingInstance]; norm_num)
  · intro k t _; dsimp [exampleSchedulingInstance]; norm_num
  · intro s; fin_cases s <;> dsimp [exampleSchedulingInstance] <;> norm_num

/-- Joint non-vacuity witness: `exampleSchedulingInstance` admits a feasible schedule matrix,
feasible binary schedule, and feasible staffing plan. -/
theorem exists_feasibleSolution_example :
    ∃ z x, exampleSchedulingInstance.IsFeasibleSolution z x := by
  let Z : ScheduleMatrix exampleSchedulingInstance := fun p q ↦
    match p.val, q.val with
    | 0, 0 => 2
    | 0, 1 => 4
    | 0, 2 => 5
    | 1, 0 => 1
    | 1, 1 => 3
    | _, _ => 1
  have hZ : exampleSchedulingInstance.IsFeasibleScheduleMatrix Z := by
    refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
    · fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> dsimp [exampleSchedulingInstance] at hq
      · rcases q with _ | _ | n <;>
          first | omega | (dsimp [Z, exampleSchedulingInstance]; norm_num)
      · rcases q with _ | n <;>
          first | omega | (dsimp [Z, exampleSchedulingInstance]; norm_num)
  refine ⟨((feasibleScheduleEquiv exampleSchedulingInstance).symm ⟨Z, hZ⟩).1,
    fun _ _ _ _ ↦ 0, ?_⟩
  exact ⟨((feasibleScheduleEquiv exampleSchedulingInstance).symm ⟨Z, hZ⟩).2,
    isFeasibleStaffing_zero isWellFormed_exampleSchedulingInstance⟩

end WorkedExample

end Papers.arxiv_1812_00664

end

