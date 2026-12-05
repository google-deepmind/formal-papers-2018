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

public import Papers.arxiv_1812_00664.FrankWolfeStaffing
public import Papers.arxiv_1812_00664.DeterministicAndSAA
public import PaperLib.Optimization.FirstOrder.UniversalWeights
public import PaperLib.Optimization.Nonconvex.GoldenSectionSearch
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frank–Wolfe Line Search Schemes, Jaggi Curvature, and Global `O(1 / k)` Convergence

This module formalizes Section 4.2 (`fs` pre-defined step sizes and `gs` Golden Section Search,
Table 4) and the global convergence theory of the Frank–Wolfe staffing solver for Felberbauer,
Gutjahr, and Doerner (`arXiv:1812.00664v1`):

1. **Line search schemes (`fs` open-loop step size & `gs` Golden Section Search, Section 4.2)**:
   fixed step size `paperFixedStepSize i = 2 / (i + 2)` bridged to `TauCeti.frankWolfeStepSize`
   and `Optimization.frankWolfe1Based` with `lim → 0`, divergence `∑ 2 / (i + 2) = ∞`, and
   square-summability `∑ (2 / (i + 2)) ^ 2 < ∞`; Golden Section Search `goldenSectionStep` via
   `Optimization.GoldenSection` with unit-interval invariance and geometric `φ⁻ⁿ` convergence; and
   all four `{old, new} × {fs, gs}` Frank–Wolfe instantiations `basicFrankWolfeFS`,
   `basicFrankWolfeGS`, `modifiedFrankWolfeFS`, and `modifiedFrankWolfeGS`.
2. **Lipschitz gradient and Jaggi curvature (`TauCeti.HasJaggiCurvatureOn`)**:
   bounded-density quadratic upper bound `periodRecourse_quad_upper_bound` and explicit Jaggi
   curvature constant `staffingJaggiCurvature` proving `hasJaggiCurvatureOn_simplexStaffingObj`
   under active-period bounded Lebesgue densities and inactive periods (`D'_{pst} = 0`).
3. **Non-asymptotic `O(1 / k)` primal convergence and duality-gap certificates**:
   `2 * C_curv / (k + 2)` suboptimality decay for both fixed-step (`fs`) and exact line-search
   Frank–Wolfe (`simplexStaffingObj_basicFrankWolfeFS_sub_le`,
   `simplexStaffingObj_exactLineSearch_sub_le`), asymptotic global optimality
   `tendsto_simplexStaffingObj_basicFrankWolfeFS`, minimum duality-gap certificates
   `exists_frankWolfeGap_le_basicFrankWolfeFS`, and variational optimality equivalence
   `frankWolfeGap_eq_zero_iff_isMinOn_simplexStaffingObj`.
4. **Intended-domain trajectory and triangular-demand convergence witnesses**:
   joint verification of `basicFrankWolfeFS`, `basicFrankWolfeGS`, `modifiedFrankWolfeFS`, and
   `modifiedFrankWolfeGS`, plus an end-to-end Table 1 symmetric-triangular demand witness
   `exists_triangular_frankWolfe_convergence_witness` and inactive-period counterexample
   `exampleSchedulingInstance_inactive_period_counterexample` on `exampleSchedulingInstance`.

## Main declarations

* `Papers.arxiv_1812_00664.paperFixedStepSize`,
  `Papers.arxiv_1812_00664.tendsto_paperFixedStepSize_zero`,
  `Papers.arxiv_1812_00664.not_summable_paperFixedStepSize`,
  `Papers.arxiv_1812_00664.summable_paperFixedStepSize_sq`: Section 4.2 open-loop step sizes `fs`
  (`ϑ*(i) = 2 / (i + 2)`).
* `Papers.arxiv_1812_00664.staffingLineObj`,
  `Papers.arxiv_1812_00664.goldenSectionStep`,
  `Papers.arxiv_1812_00664.goldenSectionStep_mem_Icc`,
  `Papers.arxiv_1812_00664.goldenSectionStep_error_bound`,
  `Papers.arxiv_1812_00664.tendsto_goldenSectionStep`: Golden Section Search line search `gs`
  with geometric `Real.goldenRatio⁻¹` contraction.
* `Papers.arxiv_1812_00664.basicFrankWolfeFS`,
  `Papers.arxiv_1812_00664.basicFrankWolfeGS`,
  `Papers.arxiv_1812_00664.modifiedFrankWolfeFS`,
  `Papers.arxiv_1812_00664.modifiedFrankWolfeGS`: all four `fs` and `gs` Frank–Wolfe variants.
* `Papers.arxiv_1812_00664.periodRecourse_quad_upper_bound`,
  `Papers.arxiv_1812_00664.staffingJaggiCurvature`,
  `Papers.arxiv_1812_00664.hasJaggiCurvatureOn_simplexStaffingObj`: bounded-density Lipschitz
  gradient and Jaggi curvature on `StaffingSimplexSet inst`.
* `Papers.arxiv_1812_00664.simplexStaffingObj_basicFrankWolfeFS_sub_le`,
  `Papers.arxiv_1812_00664.tendsto_simplexStaffingObj_basicFrankWolfeFS`,
  `Papers.arxiv_1812_00664.simplexStaffingObj_exactLineSearch_sub_le`,
  `Papers.arxiv_1812_00664.exists_frankWolfeGap_le_basicFrankWolfeFS`,
  `Papers.arxiv_1812_00664.frankWolfeGap_eq_zero_iff_isMinOn_simplexStaffingObj`: `O(1 / k)`
  global convergence and optimality certificates.
* `Papers.arxiv_1812_00664.exists_frankWolfe_nonvacuity_witness`,
  `Papers.arxiv_1812_00664.exists_triangular_frankWolfe_convergence_witness`,
  `Papers.arxiv_1812_00664.exampleSchedulingInstance_inactive_period_counterexample`:
  intended-domain trajectory, Table 1 triangular-demand convergence witness, and continuous-demand
  inactive-period counterexample on `exampleSchedulingInstance`.

## Source correspondence

* Section 4.2 (`fs` & `gs`, Table 4): `paperFixedStepSize`,
  `tendsto_paperFixedStepSize_zero`, `not_summable_paperFixedStepSize`,
  `summable_paperFixedStepSize_sq`, `staffingLineObj`, `convexOn_staffingLineObj`,
  `goldenSectionStep`, `goldenSectionStep_mem_Icc`, `goldenSectionStep_error_bound`,
  `tendsto_goldenSectionStep`, `basicFrankWolfeFS`, `basicFrankWolfeGS`,
  `modifiedFrankWolfeFS`, `modifiedFrankWolfeGS`.
* Section 3.4.1 & Section 4.2 global convergence: `periodRecourse_quad_upper_bound`,
  `staffingJaggiCurvature`, `hasJaggiCurvatureOn_simplexStaffingObj`,
  `simplexStaffingObj_basicFrankWolfeFS_sub_le`, `tendsto_simplexStaffingObj_basicFrankWolfeFS`,
  `simplexStaffingObj_exactLineSearch_sub_le`, `exists_frankWolfeGap_le_basicFrankWolfeFS`,
  `frankWolfeGap_eq_zero_iff_isMinOn_simplexStaffingObj`.

## Implementation notes

See `README.md` (`## Formalization Notes`) and
`exampleSchedulingInstance_inactive_period_counterexample` for notes on the Section 3.3
inactive-period boundary discrepancy, Section 4.2 active-period density bounds and 0-based
open-loop step-size indexing, and the Golden Section strict-unimodality precondition.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1812_00664

/-! ### 1. Line search variants: fixed step size (`fs`) & Golden Section (`gs`) -/

section LineSearchVariants

open PaperLib

/-- Pre-defined fixed Frank–Wolfe step size `ϑ*(i) = 2 / (i + 2)` (`fs` open-loop scheme). -/
def paperFixedStepSize (i : ℕ) : ℝ := 2 / ((i : ℝ) + 2)

lemma paperFixedStepSize_def (i : ℕ) : paperFixedStepSize i = 2 / ((i : ℝ) + 2) := rfl

/-- Direct equality with `TauCeti.frankWolfeStepSize`. -/
theorem paperFixedStepSize_eq_frankWolfeStepSize (i : ℕ) :
    paperFixedStepSize i = TauCeti.frankWolfeStepSize i := by
  rw [paperFixedStepSize_def, TauCeti.frankWolfeStepSize_def]

/-- Index-shift identity `paperFixedStepSize i = Optimization.frankWolfe1Based (i + 1)`. -/
theorem paperFixedStepSize_eq_frankWolfe1Based_succ (i : ℕ) :
    paperFixedStepSize i = Optimization.frankWolfe1Based (i + 1) :=
  (paperFixedStepSize_eq_frankWolfeStepSize i).trans
    (Optimization.frankWolfe1Based_succ i).symm

/-- Unit-interval membership `paperFixedStepSize i ∈ [0, 1]`. -/
theorem paperFixedStepSize_mem_Icc (i : ℕ) :
    paperFixedStepSize i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [paperFixedStepSize_eq_frankWolfeStepSize]
  exact TauCeti.frankWolfeStepSize_mem_Icc i

/-- Convergence of the fixed step sizes `2 / (i + 2)` to `0` as `i → ∞`. -/
theorem tendsto_paperFixedStepSize_zero :
    Tendsto paperFixedStepSize atTop (𝓝 0) := by
  have hlim : Tendsto (fun i : ℕ ↦ (i : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rw [funext paperFixedStepSize_def]
  exact tendsto_const_nhds.div_atTop hlim

/-- Non-summability `∑_{i=0}^∞ 2 / (i + 2) = ∞` of the open-loop step sizes. -/
theorem not_summable_paperFixedStepSize : ¬ Summable paperFixedStepSize := by
  intro hsum
  have hle : ∀ i : ℕ, (((i + 2 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹ ≤ paperFixedStepSize i := fun i ↦ by
    rw [paperFixedStepSize_def, Real.rpow_one, ← one_div]
    push_cast
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h1 : Summable (fun i : ℕ ↦ (((i + 2 : ℕ) : ℝ) ^ (1 : ℝ))⁻¹) :=
    Summable.of_nonneg_of_le (fun i ↦ by positivity) hle hsum
  rw [summable_nat_add_iff 2 (f := fun n : ℕ ↦ ((n : ℝ) ^ (1 : ℝ))⁻¹)] at h1
  exact (Real.summable_nat_rpow_inv.not.mpr (lt_irrefl 1)) h1

/-- Square-summability `∑_{i=0}^∞ (2 / (i + 2)) ^ 2 < ∞` of the open-loop step sizes. -/
theorem summable_paperFixedStepSize_sq :
    Summable (fun i : ℕ ↦ paperFixedStepSize i ^ 2) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr one_lt_two
  have hshift : Summable (fun i : ℕ ↦ (((i + 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    (summable_nat_add_iff 2 (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹)).mpr hbase
  have hmul : Summable (fun i : ℕ ↦ (4 : ℝ) * (((i + 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    Summable.mul_left 4 hshift
  refine hmul.congr fun i ↦ ?_
  rw [paperFixedStepSize_def, Real.rpow_two]
  push_cast
  field_simp
  ring

/-- Line-search objective `ϑ ↦ Θ_z((1 - ϑ) u + ϑ g)` along segment `[u, g]`. -/
noncomputable def staffingLineObj {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u g : UtilizationVec inst) (ϑ : ℝ) : ℝ :=
  simplexStaffingObj inst μ demand z ((1 - ϑ) • u + ϑ • g)

/-- Convexity of the 1D line-search function `staffingLineObj inst μ demand z u g` on `ℝ`. -/
theorem convexOn_staffingLineObj {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (u g : UtilizationVec inst) :
    ConvexOn ℝ Set.univ (staffingLineObj inst μ demand z u g) := by
  have hconv := convexOn_simplexStaffingObj hinst μ demand hint z
  refine ⟨convex_univ, fun ϑ₁ _ ϑ₂ _ a b ha hb hab ↦ ?_⟩
  have haff : (1 - (a • ϑ₁ + b • ϑ₂)) • u + (a • ϑ₁ + b • ϑ₂) • g =
      a • ((1 - ϑ₁) • u + ϑ₁ • g) + b • ((1 - ϑ₂) • u + ϑ₂ • g) := by
    ext ν σ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 1 - (a * ϑ₁ + b * ϑ₂) = a * (1 - ϑ₁) + b * (1 - ϑ₂) := by linarith
    rw [h1]
    ring
  rw [staffingLineObj, haff]
  exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Golden Section Search (`gs` line-search scheme) running `n` golden-ratio bracket contractions
on `[0, 1]` to minimize `ϑ ↦ Θ_z((1 - ϑ) u + ϑ g)`. -/
noncomputable def goldenSectionStep {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (n : ℕ) (u g : UtilizationVec inst) : ℝ :=
  ((Optimization.GoldenSection.Bracket.mk 0 1).iterMax
    (fun ϑ : ℝ ↦ -staffingLineObj inst μ demand z u g ϑ) n).left

/-- Unit-interval membership `goldenSectionStep inst μ demand z n u g ∈ [0, 1]` for every iteration
count `n`. -/
theorem goldenSectionStep_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (n : ℕ) (u g : UtilizationVec inst) :
    goldenSectionStep inst μ demand z n u g ∈ Set.Icc (0 : ℝ) 1 := by
  have hlt := Optimization.GoldenSection.Bracket.left_lt_right_iterMax
    (fun ϑ : ℝ ↦ -staffingLineObj inst μ demand z u g ϑ)
    (I := ⟨0, 1⟩) zero_lt_one n
  exact Optimization.GoldenSection.Bracket.Icc_iterMax_subset
    (fun ϑ : ℝ ↦ -staffingLineObj inst μ demand z u g ϑ)
    (I := ⟨0, 1⟩) zero_lt_one n ⟨le_rfl, hlt.le⟩

/-- Quantitative geometric convergence rate `|ϑ_n - ϑ*| ≤ 1 / Real.goldenRatio ^ n` of Golden
Section Search `gs` when the negated line-search objective is strictly unimodal on `[0, 1]` with
minimizer `ϑStar`. -/
theorem goldenSectionStep_error_bound {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u g : UtilizationVec inst) {ϑStar : ℝ}
    (hunim : Optimization.GoldenSection.IsStrictlyUnimodalOn
      (fun ϑ : ℝ ↦ -staffingLineObj inst μ demand z u g ϑ) 0 1 ϑStar)
    (n : ℕ) :
    |goldenSectionStep inst μ demand z n u g - ϑStar| ≤ 1 / Real.goldenRatio ^ n := by
  have hlt := Optimization.GoldenSection.Bracket.left_lt_right_iterMax
    (fun ϑ : ℝ ↦ -staffingLineObj inst μ demand z u g ϑ)
    (I := ⟨0, 1⟩) zero_lt_one n
  have hbound := Optimization.GoldenSection.abs_sub_le_of_isStrictlyUnimodalOn
    (I := ⟨0, 1⟩) zero_lt_one hunim n ⟨le_rfl, hlt.le⟩
  simpa [goldenSectionStep] using hbound

/-- Convergence `goldenSectionStep inst μ demand z n u g → ϑStar` as `n → ∞`. -/
theorem tendsto_goldenSectionStep {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u g : UtilizationVec inst) {ϑStar : ℝ}
    (hunim : Optimization.GoldenSection.IsStrictlyUnimodalOn
      (fun ϑ : ℝ ↦ -staffingLineObj inst μ demand z u g ϑ) 0 1 ϑStar) :
    Tendsto (fun n ↦ goldenSectionStep inst μ demand z n u g) atTop (𝓝 ϑStar) :=
  Optimization.GoldenSection.tendsto_left_iterMax_of_isStrictlyUnimodalOn
    (I := ⟨0, 1⟩) zero_lt_one hunim

/-- Basic Frank–Wolfe trajectory (`basicFrankWolfeIter`) with pre-defined fixed step sizes `fs`
(`paperFixedStepSize`, `2 / (i + 2)`). -/
noncomputable def basicFrankWolfeFS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u₀ : UtilizationVec inst) : ℕ → UtilizationVec inst :=
  basicFrankWolfeIter inst hproj hskill μ demand z (fun i _ _ ↦ paperFixedStepSize i) u₀

/-- Feasibility invariance of `basicFrankWolfeFS` in `StaffingSimplexSet inst`. -/
theorem basicFrankWolfeFS_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    {u₀ : UtilizationVec inst} (hu₀ : u₀ ∈ StaffingSimplexSet inst) (k : ℕ) :
    basicFrankWolfeFS inst hproj hskill μ demand z u₀ k ∈ StaffingSimplexSet inst :=
  basicFrankWolfeIter_mem_staffingSimplexSet inst hproj hskill μ demand z
    (fun i _ _ ↦ paperFixedStepSize i) (fun i _ _ ↦ paperFixedStepSize_mem_Icc i) hu₀ k

/-- Basic Frank–Wolfe trajectory (`basicFrankWolfeIter`) with `n`-step Golden Section Search line
search `gs`. -/
noncomputable def basicFrankWolfeGS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (n : ℕ) (u₀ : UtilizationVec inst) : ℕ → UtilizationVec inst :=
  basicFrankWolfeIter inst hproj hskill μ demand z
    (fun _ u g ↦ goldenSectionStep inst μ demand z n u g) u₀

/-- Feasibility invariance of `basicFrankWolfeGS` in `StaffingSimplexSet inst`. -/
theorem basicFrankWolfeGS_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (n : ℕ) {u₀ : UtilizationVec inst} (hu₀ : u₀ ∈ StaffingSimplexSet inst) (k : ℕ) :
    basicFrankWolfeGS inst hproj hskill μ demand z n u₀ k ∈ StaffingSimplexSet inst :=
  basicFrankWolfeIter_mem_staffingSimplexSet inst hproj hskill μ demand z
    (fun _ u g ↦ goldenSectionStep inst μ demand z n u g)
    (fun _ u g ↦ goldenSectionStep_mem_Icc inst μ demand z n u g) hu₀ k

/-- Modified Gauss–Seidel Frank–Wolfe trajectory (`modifiedFrankWolfeIter`) with pre-defined fixed
step sizes `fs` (`paperFixedStepSize`, `2 / (i + 2)`). -/
noncomputable def modifiedFrankWolfeFS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (cols : List (TimeResourceIdx inst)) (u₀ : UtilizationVec inst) :
    ℕ → UtilizationVec inst :=
  modifiedFrankWolfeIter inst hproj hskill μ demand z
    (fun i _ _ _ ↦ paperFixedStepSize i) cols u₀

/-- Feasibility invariance of `modifiedFrankWolfeFS` in `StaffingSimplexSet inst`. -/
theorem modifiedFrankWolfeFS_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (cols : List (TimeResourceIdx inst))
    {u₀ : UtilizationVec inst} (hu₀ : u₀ ∈ StaffingSimplexSet inst) (k : ℕ) :
    modifiedFrankWolfeFS inst hproj hskill μ demand z cols u₀ k ∈ StaffingSimplexSet inst :=
  modifiedFrankWolfeIter_mem_staffingSimplexSet inst hproj hskill μ demand z
    (fun i _ _ _ ↦ paperFixedStepSize i)
    (fun i _ _ _ ↦ paperFixedStepSize_mem_Icc i) cols hu₀ k

/-- Modified Gauss–Seidel Frank–Wolfe trajectory (`modifiedFrankWolfeIter`) with `n`-step Golden
Section Search per column. -/
noncomputable def modifiedFrankWolfeGS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (n : ℕ) (cols : List (TimeResourceIdx inst)) (u₀ : UtilizationVec inst) :
    ℕ → UtilizationVec inst :=
  modifiedFrankWolfeIter inst hproj hskill μ demand z
    (fun _ u g _ ↦ goldenSectionStep inst μ demand z n u g) cols u₀

/-- Feasibility invariance of `modifiedFrankWolfeGS` in `StaffingSimplexSet inst`. -/
theorem modifiedFrankWolfeGS_mem_staffingSimplexSet {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (n : ℕ) (cols : List (TimeResourceIdx inst))
    {u₀ : UtilizationVec inst} (hu₀ : u₀ ∈ StaffingSimplexSet inst) (k : ℕ) :
    modifiedFrankWolfeGS inst hproj hskill μ demand z n cols u₀ k ∈ StaffingSimplexSet inst :=
  modifiedFrankWolfeIter_mem_staffingSimplexSet inst hproj hskill μ demand z
    (fun _ u g _ ↦ goldenSectionStep inst μ demand z n u g)
    (fun _ u g _ ↦ goldenSectionStep_mem_Icc inst μ demand z n u g) cols hu₀ k

end LineSearchVariants

/-! ### 2. Lipschitz gradient and Jaggi curvature on `StaffingSimplexSet` -/

section LipschitzAndJaggiCurvature

/-- Lipschitz continuity of cumulative distribution integrals `ζ ↦ ∫ θ in Iic ζ, h θ` when `h`
is nonnegative, integrable, and bounded above by `M ≥ 0`. -/
private lemma abs_setIntegral_Iic_sub_le {h : ℝ → ℝ} {M : ℝ}
    (hh0 : ∀ θ, 0 ≤ h θ) (hh_int : Integrable h) (hh_le : ∀ θ, h θ ≤ M) (ζ₁ ζ₂ : ℝ) :
    |(∫ θ in Set.Iic ζ₂, h θ) - ∫ θ in Set.Iic ζ₁, h θ| ≤ M * |ζ₂ - ζ₁| := by
  have h_le_case : ∀ {a b : ℝ}, a ≤ b →
      0 ≤ (∫ θ in Set.Iic b, h θ) - ∫ θ in Set.Iic a, h θ ∧
      (∫ θ in Set.Iic b, h θ) - ∫ θ in Set.Iic a, h θ ≤ M * (b - a) := by
    intro a b hab
    have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
    have hsplit : (∫ θ in Set.Iic b, h θ) =
        (∫ θ in Set.Iic a, h θ) + ∫ θ in Set.Ioc a b, h θ := by
      rw [hunion]
      exact MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hh_int.integrableOn hh_int.integrableOn
    have hdiff : (∫ θ in Set.Iic b, h θ) - ∫ θ in Set.Iic a, h θ = ∫ θ in Set.Ioc a b, h θ :=
      sub_eq_of_eq_add' hsplit
    rw [hdiff]
    refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun θ _ ↦ hh0 θ, ?_⟩
    have hmeas : volume (Set.Ioc a b) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have hint_const : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioc a b) :=
      integrableOn_const hmeas
    have hle_int : (∫ θ in Set.Ioc a b, h θ) ≤ ∫ _θ in Set.Ioc a b, M :=
      MeasureTheory.setIntegral_mono_on hh_int.integrableOn hint_const measurableSet_Ioc
        fun θ _ ↦ hh_le θ
    rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm] at hle_int
    exact hle_int
  rcases le_total ζ₁ ζ₂ with hle | hge
  · obtain ⟨h0, hup⟩ := h_le_case hle
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hup
  · obtain ⟨h0, hup⟩ := h_le_case hge
    rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm ζ₂ ζ₁,
      abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hup

/-- Scalar quadratic smoothness upper bound for `periodRecourse μ D'` when `μ.map D'` admits a
Lebesgue probability density `h` bounded above by `M ≥ 0`:
`φ(ζ₂) ≤ φ(ζ₁) + φ'(ζ₁) * (ζ₂ - ζ₁) + (M / 2) * (ζ₂ - ζ₁) ^ 2`. -/
theorem periodRecourse_quad_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (h : ℝ → ℝ) {M : ℝ}
    (hdens : μ.map D' = volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)))
    (hh_nonneg : ∀ θ, 0 ≤ h θ) (hh_le : ∀ θ, h θ ≤ M) (hh_int : Integrable h)
    (hhθ_int : Integrable (fun θ ↦ θ * h θ)) (hh_one : ∫ θ, h θ = 1) (ζ₁ ζ₂ : ℝ) :
    periodRecourse μ D' ζ₂ ≤
      periodRecourse μ D' ζ₁ +
        (ProbabilityTheory.cdf (μ.map D') ζ₁ - 1) * (ζ₂ - ζ₁) +
        M / 2 * (ζ₂ - ζ₁) ^ 2 := by
  let φ : ℝ → ℝ := periodRecourse μ D'
  let φ' : ℝ → ℝ := fun ζ ↦ ProbabilityTheory.cdf (μ.map D') ζ - 1
  let ψ : ℝ → ℝ := fun t ↦
    φ (ζ₁ + t * (ζ₂ - ζ₁)) - φ ζ₁ - t * φ' ζ₁ * (ζ₂ - ζ₁) - (M / 2) * t ^ 2 * (ζ₂ - ζ₁) ^ 2
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt ψ
      ((φ' (ζ₁ + t * (ζ₂ - ζ₁)) - φ' ζ₁ - M * t * (ζ₂ - ζ₁)) * (ζ₂ - ζ₁)) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ ζ₁ + s * (ζ₂ - ζ₁)) (ζ₂ - ζ₁) t := by
      simpa using ((hasDerivAt_id' t).mul_const (ζ₂ - ζ₁)).const_add ζ₁
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ (ζ₁ + s * (ζ₂ - ζ₁)))
        (φ' (ζ₁ + t * (ζ₂ - ζ₁)) * (ζ₂ - ζ₁)) t :=
      HasDerivAt.comp t
        (hasDerivAt_periodRecourse_of_density μ D' h hdens hh_nonneg hh_int hhθ_int hh_one
          (ζ₁ + t * (ζ₂ - ζ₁)))
        hline
    have hlin2 : HasDerivAt (fun s : ℝ ↦ s * φ' ζ₁ * (ζ₂ - ζ₁)) (φ' ζ₁ * (ζ₂ - ζ₁)) t := by
      simpa using ((hasDerivAt_id' t).mul_const (φ' ζ₁)).mul_const (ζ₂ - ζ₁)
    have hquad : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2 * (ζ₂ - ζ₁) ^ 2)
        (M * t * (ζ₂ - ζ₁) * (ζ₂ - ζ₁)) t := by
      have hp := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (M / 2)).mul_const
        ((ζ₂ - ζ₁) ^ 2)
      simpa [sq] using hp.congr_deriv (by ring)
    exact (((hcomp.sub_const (φ ζ₁)).sub hlin2).sub hquad).congr_deriv (by ring)
  have hnonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (φ' (ζ₁ + t * (ζ₂ - ζ₁)) - φ' ζ₁ - M * t * (ζ₂ - ζ₁)) * (ζ₂ - ζ₁) ≤ 0 := by
    intro t ht
    have hcdf_eq : φ' (ζ₁ + t * (ζ₂ - ζ₁)) - φ' ζ₁ =
        (∫ θ in Set.Iic (ζ₁ + t * (ζ₂ - ζ₁)), h θ) - ∫ θ in Set.Iic ζ₁, h θ := by
      simp only [φ', cdf_map_eq_setIntegral_Iic_of_density μ D' h hh_nonneg hh_int hh_one hdens]
      ring
    have habs : |φ' (ζ₁ + t * (ζ₂ - ζ₁)) - φ' ζ₁| ≤ M * (t * |ζ₂ - ζ₁|) := by
      rw [hcdf_eq]
      have h1 := abs_setIntegral_Iic_sub_le hh_nonneg hh_int hh_le ζ₁ (ζ₁ + t * (ζ₂ - ζ₁))
      have hsub : (ζ₁ + t * (ζ₂ - ζ₁)) - ζ₁ = t * (ζ₂ - ζ₁) := by ring
      rw [hsub, abs_mul, abs_of_nonneg ht.1] at h1
      exact h1
    rcases le_total ζ₁ ζ₂ with hle | hge
    · have hdz : 0 ≤ ζ₂ - ζ₁ := sub_nonneg.mpr hle
      rw [abs_of_nonneg hdz] at habs
      have hbracket : φ' (ζ₁ + t * (ζ₂ - ζ₁)) - φ' ζ₁ - M * t * (ζ₂ - ζ₁) ≤ 0 := by
        linarith [(abs_le.mp habs).2]
      exact mul_nonpos_of_nonpos_of_nonneg hbracket hdz
    · have hdz : ζ₂ - ζ₁ ≤ 0 := sub_nonpos.mpr hge
      have hdz_neg : 0 ≤ -(ζ₂ - ζ₁) := neg_nonneg.mpr hdz
      rw [abs_of_nonpos hdz] at habs
      have hbracket : 0 ≤ φ' (ζ₁ + t * (ζ₂ - ζ₁)) - φ' ζ₁ - M * t * (ζ₂ - ζ₁) := by
        linarith [(abs_le.mp habs).1]
      exact mul_nonpos_of_nonneg_of_nonpos hbracket hdz
  have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
    fun t _ht ↦ (hderiv_ψ t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ zero_lt_one hcont
    (fun t _ht ↦ hderiv_ψ t)
  have h10 : ψ 1 ≤ ψ 0 := by
    have hdiv : ψ 1 - ψ 0 = (ψ 1 - ψ 0) / (1 - 0) := by ring
    have hc_le := hnonpos c (Ioo_subset_Icc_self hc)
    rw [hslope] at hc_le
    linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = φ ζ₂ - φ ζ₁ - φ' ζ₁ * (ζ₂ - ζ₁) - M / 2 * (ζ₂ - ζ₁) ^ 2 := by
    simp [ψ]
  rw [hψ0, hψ1] at h10
  dsimp only [φ, φ'] at h10
  linarith

/-- Explicit Jaggi curvature constant for `simplexStaffingObj` under upper bounds `M p t s` on the
scheduled demand densities `h_{pst}`:
`C_curv = ∑_{p ∈ P} ∑_{t = ES_p}^{LF_p} ∑_{s ∈ S} c_s^e M_{pst} (∑_{k ∈ K_s} η_{sk} a_{kt}) ^ 2`. -/
def staffingJaggiCurvature (inst : ProjectSchedulingInstance)
    (M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ) : ℝ :=
  ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
    inst.externalCost s * M p t s *
      (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2

/-- Definitional unfolding of `staffingJaggiCurvature`. -/
lemma staffingJaggiCurvature_def (inst : ProjectSchedulingInstance)
    (M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ) :
    staffingJaggiCurvature inst M =
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * M p t s *
          (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2 := rfl

/-- Bounded-density smoothness on active periods (allowing inactive periods with
`scheduledPeriodDemand ... = 0`) implies Jaggi's affine-invariant curvature condition
`TauCeti.HasJaggiCurvatureOn (StaffingSimplexSet inst) (staffingJaggiCurvature inst M)` for
`simplexStaffingObj inst μ demand z`. -/
theorem hasJaggiCurvatureOn_simplexStaffingObj {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (z : ScheduleVec inst)
    (M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ)
    (hM : ∀ p t s, 0 ≤ M p t s)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∀ θ, h θ ≤ M p t s) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1) :
    TauCeti.HasJaggiCurvatureOn (StaffingSimplexSet inst) (staffingJaggiCurvature inst M)
      (simplexStaffingObj inst μ demand z)
      (fun u ↦ (staffingFDeriv inst μ demand z u).toLinearMap) := by
  rw [TauCeti.hasJaggiCurvatureOn_iff]
  refine ⟨?_, fun u hu r hr η hη ↦ ?_⟩
  · rw [staffingJaggiCurvature_def]
    refine Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun t _ ↦
      Finset.sum_nonneg fun s _ ↦ mul_nonneg
        (mul_nonneg (hinst.externalCost_nonneg s) (hM p t s)) (sq_nonneg _)
  · set y := u + η • (r - u)
    have hy_mem : y ∈ StaffingSimplexSet inst := by
      have hy_eq : y = (1 - η) • u + η • r := by dsimp [y]; module
      rw [hy_eq]
      exact convex_staffingSimplexSet inst hu hr (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 η)
    have hdiff_cap : ∀ p t s,
        allocatedSkillCapacity inst y p t s - allocatedSkillCapacity inst u p t s =
          η * (allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s) :=
      fun p t s ↦ by
        simp only [allocatedSkillCapacity_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _hk ↦ ?_
        split_ifs
        · simp only [y, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        · ring
    have hcap_bound : ∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s,
        (allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s) ^ 2 ≤
          (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2 := by
      intro p t htp s
      have ht_hor : t ∈ Finset.Icc 1 inst.horizon := inst.projectHorizon_subset_horizon hinst p htp
      rw [mem_staffingSimplexSet_iff] at hu hr
      have habs : |allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s| ≤
          ∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t := by
        rw [allocatedSkillCapacity_apply, allocatedSkillCapacity_apply, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        split_ifs
        rw [inst.mem_capableResources_iff] at hk
        have heff_nn : 0 ≤ inst.efficiency s k * inst.capacity k t :=
          mul_nonneg (hinst.efficiency_pos hk).le (hinst.capacity_nonneg k ht_hor)
        let tIdx : Fin inst.horizon := ⟨t - 1,
          (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht_hor).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht_hor).2)⟩
        have hr0 : 0 ≤ r (tIdx, k) (p, s) := (hr (tIdx, k)).1 (p, s)
        have hr1 : r (tIdx, k) (p, s) ≤ 1 := by
          have hle := Finset.single_le_sum (f := r (tIdx, k))
            (fun σ' _ ↦ (hr (tIdx, k)).1 σ') (Finset.mem_univ (p, s))
          rwa [(hr (tIdx, k)).2] at hle
        have hu0 : 0 ≤ u (tIdx, k) (p, s) := (hu (tIdx, k)).1 (p, s)
        have hu1 : u (tIdx, k) (p, s) ≤ 1 := by
          have hle := Finset.single_le_sum (f := u (tIdx, k))
            (fun σ' _ ↦ (hu (tIdx, k)).1 σ') (Finset.mem_univ (p, s))
          rwa [(hu (tIdx, k)).2] at hle
        have hcoord : |r (tIdx, k) (p, s) - u (tIdx, k) (p, s)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← mul_sub, abs_mul, abs_of_nonneg heff_nn]
        exact mul_le_of_le_one_right heff_nn hcoord
      have hsq : |allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s| ^ 2 ≤
          (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hsq
    have hterm_le : ∀ p, ∀ t ∈ inst.projectHorizon p, ∀ s,
        inst.externalCost s *
          periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
            (allocatedSkillCapacity inst y p t s) ≤
        inst.externalCost s *
          periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
            (allocatedSkillCapacity inst u p t s) +
        η * (inst.externalCost s *
          (ProbabilityTheory.cdf (μ.map (scheduledPeriodDemand inst demand z p s t))
            (allocatedSkillCapacity inst u p t s) - 1) *
          (allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s)) +
        (inst.externalCost s * M p t s *
          (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2) / 2 *
          η ^ 2 := by
      intro p t htp s
      rcases hdens p t htp s with hD0 | ⟨h, hμ, hh0, hhM, hhint, hhθ, hh1⟩
      · have hu_nn : 0 ≤ allocatedSkillCapacity inst u p t s :=
          allocatedSkillCapacity_nonneg_of_mem hinst
            (staffingSimplexSet_subset_nonnegUtilizationSet inst hu) p t s
        have hy_nn : 0 ≤ allocatedSkillCapacity inst y p t s :=
          allocatedSkillCapacity_nonneg_of_mem hinst
            (staffingSimplexSet_subset_nonnegUtilizationSet inst hy_mem) p t s
        have hmap : μ.map (0 : Ω → ℝ) = Measure.dirac (0 : ℝ) := by
          rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl, Measure.map_const, measure_univ,
            one_smul]
        have hcdf0 : ProbabilityTheory.cdf (μ.map (0 : Ω → ℝ))
            (allocatedSkillCapacity inst u p t s) - 1 = 0 := by
          rw [hmap, ProbabilityTheory.cdf_eq_real, measureReal_def,
            Measure.dirac_apply' 0 measurableSet_Iic,
            Set.indicator_of_mem (Set.mem_Iic.mpr hu_nn) (1 : ℝ → ℝ≥0∞),
            Pi.one_apply, ENNReal.toReal_one, sub_self]
        rw [hD0, periodRecourse_zero_eq μ (allocatedSkillCapacity inst y p t s),
          max_eq_right (neg_nonpos.mpr hy_nn),
          periodRecourse_zero_eq μ (allocatedSkillCapacity inst u p t s),
          max_eq_right (neg_nonpos.mpr hu_nn), hcdf0]
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hinst.externalCost_nonneg s)
          (hM p t s)) (sq_nonneg _)) (by norm_num)) (sq_nonneg η)
      · have hquad := periodRecourse_quad_upper_bound μ
          (scheduledPeriodDemand inst demand z p s t) h hμ hh0 hhM hhint hhθ hh1
          (allocatedSkillCapacity inst u p t s) (allocatedSkillCapacity inst y p t s)
        rw [hdiff_cap p t s] at hquad
        have hmul := mul_le_mul_of_nonneg_left hquad (hinst.externalCost_nonneg s)
        have hcap_sq := hcap_bound p t htp s
        have hquad_bound : inst.externalCost s * (M p t s / 2 *
            (η * (allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s)) ^ 2) ≤
            (inst.externalCost s * M p t s *
              (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2) / 2 *
              η ^ 2 := by
          have hcoeff : 0 ≤ inst.externalCost s * M p t s / 2 * η ^ 2 :=
            mul_nonneg (div_nonneg (mul_nonneg (hinst.externalCost_nonneg s) (hM p t s))
              (by norm_num)) (sq_nonneg η)
          have hstep := mul_le_mul_of_nonneg_left hcap_sq hcoeff
          linarith [show inst.externalCost s * (M p t s / 2 *
              (η * (allocatedSkillCapacity inst r p t s -
                allocatedSkillCapacity inst u p t s)) ^ 2) =
            inst.externalCost s * M p t s / 2 * η ^ 2 *
              (allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s) ^ 2
              by ring,
            show (inst.externalCost s * M p t s *
              (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2) / 2 *
              η ^ 2 =
            inst.externalCost s * M p t s / 2 * η ^ 2 *
              (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2 by ring]
        linarith
    have hsum_all := Finset.sum_le_sum fun p (_hp : p ∈ Finset.univ) ↦
      Finset.sum_le_sum fun t (htp : t ∈ inst.projectHorizon p) ↦
        Finset.sum_le_sum fun s (_hs : s ∈ Finset.univ) ↦ hterm_le p t htp s
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have hlin_id :
        (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
          η * (inst.externalCost s *
            (ProbabilityTheory.cdf (μ.map (scheduledPeriodDemand inst demand z p s t))
              (allocatedSkillCapacity inst u p t s) - 1) *
            (allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s))) =
        η * (staffingFDeriv inst μ demand z u) (r - u) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [staffingFDeriv_apply]
      have hcap_diff : ∀ p t s,
          allocatedSkillCapacity inst r p t s - allocatedSkillCapacity inst u p t s =
            ∑ k ∈ inst.capableResources s,
              if ht : t ∈ Finset.Icc 1 inst.horizon then
                inst.efficiency s k * inst.capacity k t *
                  (r - u) ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                    (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
              else 0 := fun p t s ↦ by
        simp only [allocatedSkillCapacity_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _hk ↦ ?_
        split_ifs
        · simp only [Pi.sub_apply]
          ring
        · ring
      simp_rw [hcap_diff, Finset.mul_sum]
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
    have hcurv_id :
        (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
          (inst.externalCost s * M p t s *
            (∑ k ∈ inst.capableResources s, inst.efficiency s k * inst.capacity k t) ^ 2) / 2 *
            η ^ 2) =
        staffingJaggiCurvature inst M / 2 * η ^ 2 := by
      simp_rw [← Finset.sum_mul, ← Finset.sum_div, staffingJaggiCurvature_def]
    rw [← simplexStaffingObj_eq_sum_allocatedSkillCapacity,
      ← simplexStaffingObj_eq_sum_allocatedSkillCapacity, hlin_id, hcurv_id] at hsum_all
    exact hsum_all

end LipschitzAndJaggiCurvature

/-! ### 3. Global `O(1 / k)` convergence rates and duality-gap certificates -/

section GlobalConvergenceRates

/-- Verification that `basicFrankWolfeFS` is an exact (`δ = 0`) conditional-gradient trajectory in
`TauCeti.IsFrankWolfeSeqOn`. -/
theorem isFrankWolfeSeqOn_basicFrankWolfeFS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (Ccurv : ℝ) {u₀ : UtilizationVec inst} (hu₀ : u₀ ∈ StaffingSimplexSet inst) :
    TauCeti.IsFrankWolfeSeqOn (StaffingSimplexSet inst) Ccurv 0
      (fun y ↦ (staffingFDeriv inst μ demand z y).toLinearMap)
      (basicFrankWolfeFS inst hproj hskill μ demand z u₀) := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨basicFrankWolfeFS_mem_staffingSimplexSet inst hproj hskill μ demand z hu₀, fun k ↦ ?_⟩
  set uk := basicFrankWolfeFS inst hproj hskill μ demand z u₀ k
  set g := basicFrankWolfeTarget inst hproj hskill μ demand z uk
  refine ⟨g, basicFrankWolfeTarget_mem_staffingSimplexSet inst hproj hskill μ demand z uk, ?_,
    fun r hr ↦ ?_⟩
  · change basicFrankWolfeIter inst hproj hskill μ demand z
        (fun i _ _ ↦ paperFixedStepSize i) u₀ (k + 1) =
      (1 - TauCeti.frankWolfeStepSize k) • uk + TauCeti.frankWolfeStepSize k • g
    rw [basicFrankWolfeIter_succ, basicFrankWolfeStep_def,
      paperFixedStepSize_eq_frankWolfeStepSize]
    rfl
  · have hle : staffingFDeriv inst μ demand z uk g ≤
        staffingFDeriv inst μ demand z uk r :=
      staffingFDeriv_basicFrankWolfeTarget_le inst hproj hskill μ demand z uk hr
    simp only [mul_zero, zero_mul, add_zero, ContinuousLinearMap.coe_coe, map_sub]
    linarith

/-- **Non-asymptotic `O(1 / k)` global primal convergence of `basicFrankWolfeFS`
(`2 / (i + 2)`)**: for every starting utilization `u₀ ∈ StaffingSimplexSet inst`, every feasible
competitor `uStar ∈ StaffingSimplexSet inst`, and every `k ≥ 1`,
`Θ_z(u^{[k]}) - Θ_z(u^*) ≤ 2 * C_curv / (k + 2)`. -/
theorem simplexStaffingObj_basicFrankWolfeFS_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ)
    (hM : ∀ p t s, 0 ≤ M p t s)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∀ θ, h θ ≤ M p t s) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    {u₀ uStar : UtilizationVec inst}
    (hu₀ : u₀ ∈ StaffingSimplexSet inst) (huStar : uStar ∈ StaffingSimplexSet inst)
    {k : ℕ} (hk : 1 ≤ k) :
    simplexStaffingObj inst μ demand z
        (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k) -
      simplexStaffingObj inst μ demand z uStar ≤
      2 * staffingJaggiCurvature inst M / ((k : ℝ) + 2) := by
  have hcurv := hasJaggiCurvatureOn_simplexStaffingObj hinst μ demand z M hM hdens
  have hsupp : ∀ y ∈ StaffingSimplexSet inst, ∀ w ∈ StaffingSimplexSet inst,
      simplexStaffingObj inst μ demand z y +
        (staffingFDeriv inst μ demand z y).toLinearMap (w - y) ≤
      simplexStaffingObj inst μ demand z w := fun y hy w hw ↦
    simplexStaffingObj_add_fderiv_le hinst μ demand hint z
      (fun p t htp s ↦ (hdens p t htp s).imp_right fun ⟨h, hμ, hh0, _, hhint, hhθ, hh1⟩ ↦
        ⟨h, hμ, hh0, hhint, hhθ, hh1⟩) hy hw
  have hseq := isFrankWolfeSeqOn_basicFrankWolfeFS inst hproj hskill μ demand z
    (staffingJaggiCurvature inst M) hu₀
  simpa using TauCeti.sub_le_of_isFrankWolfeSeqOn le_rfl hcurv hsupp hseq huStar hk

/-- Asymptotic optimality `lim_{k → ∞} Θ_z(u^{[k]}) = Θ_z(u^*)` of `basicFrankWolfeFS` at any
global minimizer `uStar ∈ StaffingSimplexSet inst`. -/
theorem tendsto_simplexStaffingObj_basicFrankWolfeFS {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∃ M ≥ 0, ∀ θ, h θ ≤ M) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    {u₀ uStar : UtilizationVec inst}
    (hu₀ : u₀ ∈ StaffingSimplexSet inst) (huStar : uStar ∈ StaffingSimplexSet inst)
    (hmin : IsMinOn (simplexStaffingObj inst μ demand z) (StaffingSimplexSet inst) uStar) :
    Tendsto (fun k ↦ simplexStaffingObj inst μ demand z
        (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k))
      atTop (𝓝 (simplexStaffingObj inst μ demand z uStar)) := by
  have hdensM : ∀ (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills),
      ∃ M : ℝ, 0 ≤ M ∧ (t ∈ inst.projectHorizon p →
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∀ θ, h θ ≤ M) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1) := by
    intro p t s
    by_cases htp : t ∈ inst.projectHorizon p
    · rcases hdens p t htp s with h0 | ⟨h, hμ, hh0, ⟨M, hM0, hhM⟩, hhint, hhθ, hh1⟩
      · exact ⟨0, le_rfl, fun _ ↦ Or.inl h0⟩
      · exact ⟨M, hM0, fun _ ↦ Or.inr ⟨h, hμ, hh0, hhM, hhint, hhθ, hh1⟩⟩
    · exact ⟨0, le_rfl, fun htp' ↦ absurd htp' htp⟩
  let M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ :=
    fun p t s ↦ Classical.choose (hdensM p t s)
  have hM : ∀ p t s, 0 ≤ M p t s :=
    fun p t s ↦ (Classical.choose_spec (hdensM p t s)).1
  have hrate : ∀ k ≥ 1,
      simplexStaffingObj inst μ demand z uStar ≤
        simplexStaffingObj inst μ demand z
          (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k) ∧
      simplexStaffingObj inst μ demand z
          (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k) ≤
        simplexStaffingObj inst μ demand z uStar +
          2 * staffingJaggiCurvature inst M / ((k : ℝ) + 2) := by
    intro k hk
    refine ⟨isMinOn_iff.mp hmin _
      (basicFrankWolfeFS_mem_staffingSimplexSet inst hproj hskill μ demand z hu₀ k), ?_⟩
    linarith [simplexStaffingObj_basicFrankWolfeFS_sub_le hinst hproj hskill μ demand hint z
      M hM (fun p t htp s ↦ (Classical.choose_spec (hdensM p t s)).2 htp) hu₀ huStar hk]
  have hlim_hi : Tendsto (fun k : ℕ ↦ simplexStaffingObj inst μ demand z uStar +
      2 * staffingJaggiCurvature inst M / ((k : ℝ) + 2)) atTop
      (𝓝 (simplexStaffingObj inst μ demand z uStar + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  rw [add_zero] at hlim_hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi
    (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ (hrate k hk).1⟩)
    (Filter.eventually_atTop.2 ⟨1, fun k hk ↦ (hrate k hk).2⟩)

/-- **Non-asymptotic `O(1 / k)` global primal convergence of `basicFrankWolfeIter` under exact
line search**: whenever `stepRule` selects an exact minimizer of `ϑ ↦ Θ_z((1 - ϑ) u + ϑ g)` on
`[0, 1]`, `Θ_z(u^{[k]}) - Θ_z(u^*) ≤ 2 * C_curv / (k + 2)` for every `k ≥ 1`. -/
theorem simplexStaffingObj_exactLineSearch_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ)
    (hM : ∀ p t s, 0 ≤ M p t s)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∀ θ, h θ ≤ M p t s) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    (stepRule : ℕ → UtilizationVec inst → UtilizationVec inst → ℝ)
    (hmin : ∀ k u g,
      stepRule k u g ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMinOn
        (fun ϑ : ℝ ↦ simplexStaffingObj inst μ demand z ((1 - ϑ) • u + ϑ • g))
        (Set.Icc (0 : ℝ) 1) (stepRule k u g))
    {u₀ uStar : UtilizationVec inst}
    (hu₀ : u₀ ∈ StaffingSimplexSet inst) (huStar : uStar ∈ StaffingSimplexSet inst)
    {k : ℕ} (hk : 1 ≤ k) :
    simplexStaffingObj inst μ demand z
        (basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀ k) -
      simplexStaffingObj inst μ demand z uStar ≤
      2 * staffingJaggiCurvature inst M / ((k : ℝ) + 2) := by
  let f := simplexStaffingObj inst μ demand z
  let df := fun u ↦ (staffingFDeriv inst μ demand z u).toLinearMap
  let uSeq := basicFrankWolfeIter inst hproj hskill μ demand z stepRule u₀
  let Ccurv := staffingJaggiCurvature inst M
  have hcurv := hasJaggiCurvatureOn_simplexStaffingObj hinst μ demand z M hM hdens
  have hcurv_prop := TauCeti.hasJaggiCurvatureOn_iff.1 hcurv
  have hdens' : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1 :=
    fun p t htp s ↦ (hdens p t htp s).imp_right fun ⟨h, hμ, hh0, _, hhint, hhθ, hh1⟩ ↦
      ⟨h, hμ, hh0, hhint, hhθ, hh1⟩
  have huSeq_mem : ∀ n, uSeq n ∈ StaffingSimplexSet inst :=
    basicFrankWolfeIter_mem_staffingSimplexSet inst hproj hskill μ demand z stepRule
      (fun k u g ↦ (hmin k u g).1) hu₀
  have honeste : ∀ n : ℕ, f (uSeq (n + 1)) - f uStar ≤
      (1 - TauCeti.frankWolfeStepSize n) * (f (uSeq n) - f uStar) +
        Ccurv / 2 * TauCeti.frankWolfeStepSize n ^ 2 := fun n ↦ by
    set g := basicFrankWolfeTarget inst hproj hskill μ demand z (uSeq n)
    set η := TauCeti.frankWolfeStepSize n
    have hls : f (uSeq (n + 1)) ≤ f ((1 - η) • uSeq n + η • g) := by
      change f (basicFrankWolfeStep inst hproj hskill μ demand z stepRule n (uSeq n)) ≤ _
      rw [basicFrankWolfeStep_def]
      exact (hmin n (uSeq n) g).2 (TauCeti.frankWolfeStepSize_mem_Icc n)
    have hpt : (1 - η) • uSeq n + η • g = uSeq n + η • (g - uSeq n) := by module
    have hj := hcurv_prop.2 (uSeq n) (huSeq_mem n) g
      (basicFrankWolfeTarget_mem_staffingSimplexSet inst hproj hskill μ demand z (uSeq n))
      η (TauCeti.frankWolfeStepSize_mem_Icc n)
    rw [← hpt] at hj
    have hor : df (uSeq n) (g - uSeq n) ≤ df (uSeq n) (uStar - uSeq n) := by
      have hle : staffingFDeriv inst μ demand z (uSeq n) g ≤
          staffingFDeriv inst μ demand z (uSeq n) uStar :=
        staffingFDeriv_basicFrankWolfeTarget_le inst hproj hskill μ demand z (uSeq n) huStar
      simp only [df, ContinuousLinearMap.coe_coe, map_sub]
      linarith
    have hsupp :=
      simplexStaffingObj_add_fderiv_le hinst μ demand hint z hdens' (huSeq_mem n) huStar
    have hη_nn : 0 ≤ η := TauCeti.frankWolfeStepSize_nonneg n
    have hmul : η * df (uSeq n) (g - uSeq n) ≤ η * (f uStar - f (uSeq n)) :=
      mul_le_mul_of_nonneg_left (by linarith) hη_nn
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    have h0 := honeste 0
    rw [TauCeti.frankWolfeStepSize_zero] at h0
    have h0' : f (uSeq (0 + 1)) - f uStar ≤ Ccurv / 2 := by
      change f (uSeq 1) - f uStar ≤ Ccurv / 2
      linarith
    have hle : Ccurv / 2 ≤ 2 * Ccurv / (((0 + 1 : ℕ) : ℝ) + 2) := by
      have hC : 0 ≤ Ccurv := hcurv_prop.1
      norm_num
      linarith
    exact h0'.trans hle
  | succ m ihm =>
    have hprev := ihm (Nat.succ_le_succ (Nat.zero_le m))
    have hstep := honeste (m + 1)
    set d : ℝ := (m + 1 : ℕ) + 2
    have hd_pos : 0 < d := by positivity
    have hη_eq : TauCeti.frankWolfeStepSize (m + 1) = 2 / d :=
      TauCeti.frankWolfeStepSize_def (m + 1)
    have h1mη : 0 ≤ 1 - TauCeti.frankWolfeStepSize (m + 1) :=
      sub_nonneg.2 (TauCeti.frankWolfeStepSize_le_one (m + 1))
    have hcomb : f (uSeq (m + 1 + 1)) - f uStar ≤ 2 * Ccurv * (d - 1) / d ^ 2 := by
      have hm_step := mul_le_mul_of_nonneg_left hprev h1mη
      have halg : (1 - 2 / d) * (2 * Ccurv / d) + Ccurv / 2 * (2 / d) ^ 2 =
          2 * Ccurv * (d - 1) / d ^ 2 := by field_simp; ring
      rw [hη_eq] at hstep hm_step
      linarith
    refine hcomb.trans ?_
    have hd_next : ((m + 1 + 1 : ℕ) : ℝ) + 2 = d + 1 := by simp only [d]; push_cast; ring
    rw [hd_next, div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
    have hCcurv := hcurv_prop.1
    have hsq : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
    nlinarith

/-- Minimum Frank–Wolfe duality-gap certificate rate `9 * C_curv / (2 * (K + 1))` over
`k ∈ Finset.Icc K (2 * K)` for `basicFrankWolfeFS`. -/
theorem exists_frankWolfeGap_le_basicFrankWolfeFS {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (M : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ)
    (hM : ∀ p t s, 0 ≤ M p t s)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∀ θ, h θ ≤ M p t s) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    {u₀ uStar : UtilizationVec inst}
    (hu₀ : u₀ ∈ StaffingSimplexSet inst) (huStar : uStar ∈ StaffingSimplexSet inst)
    (hmin : IsMinOn (simplexStaffingObj inst μ demand z) (StaffingSimplexSet inst) uStar)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K),
      TauCeti.frankWolfeGap (StaffingSimplexSet inst)
        (fun y ↦ (staffingFDeriv inst μ demand z y).toLinearMap)
        (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k) ≤
        9 * staffingJaggiCurvature inst M / (2 * ((K : ℝ) + 1)) := by
  have hcurv := hasJaggiCurvatureOn_simplexStaffingObj hinst μ demand z M hM hdens
  have hdens' : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1 :=
    fun p t htp s ↦ (hdens p t htp s).imp_right fun ⟨h, hμ, hh0, _, hhint, hhθ, hh1⟩ ↦
      ⟨h, hμ, hh0, hhint, hhθ, hh1⟩
  have hsupp : ∀ y ∈ StaffingSimplexSet inst, ∀ w ∈ StaffingSimplexSet inst,
      simplexStaffingObj inst μ demand z y +
        (staffingFDeriv inst μ demand z y).toLinearMap (w - y) ≤
      simplexStaffingObj inst μ demand z w := fun y hy w hw ↦
    simplexStaffingObj_add_fderiv_le hinst μ demand hint z hdens' hy hw
  have hseq := isFrankWolfeSeqOn_basicFrankWolfeFS inst hproj hskill μ demand z
    (staffingJaggiCurvature inst M) hu₀
  have hbdd : ∀ k, BddAbove ((fun s ↦ (staffingFDeriv inst μ demand z
      (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k)).toLinearMap
        (basicFrankWolfeFS inst hproj hskill μ demand z u₀ k - s)) ''
      StaffingSimplexSet inst) :=
    fun k ↦ by
      set uk := basicFrankWolfeFS inst hproj hskill μ demand z u₀ k
      exact ⟨(staffingFDeriv inst μ demand z uk).toLinearMap
        (uk - basicFrankWolfeTarget inst hproj hskill μ demand z uk), by
        rintro _ ⟨s, hs, rfl⟩
        have hle : staffingFDeriv inst μ demand z uk
            (basicFrankWolfeTarget inst hproj hskill μ demand z uk) ≤
            staffingFDeriv inst μ demand z uk s :=
          staffingFDeriv_basicFrankWolfeTarget_le inst hproj hskill μ demand z uk hs
        simp only [ContinuousLinearMap.coe_coe, map_sub]
        linarith⟩
  exact TauCeti.exists_frankWolfeGap_le_of_exact hcurv hsupp hseq hbdd huStar hmin hK

/-- Variational optimality equivalence: `u ∈ StaffingSimplexSet inst` minimizes `Θ_z` on
`StaffingSimplexSet inst` if and only if its Frank–Wolfe duality gap vanishes. -/
theorem frankWolfeGap_eq_zero_iff_isMinOn_simplexStaffingObj {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    (hdens : ∀ (p : Fin inst.numProjects), ∀ t ∈ inst.projectHorizon p,
      ∀ (s : Fin inst.numSkills),
        scheduledPeriodDemand inst demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand inst demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1)
    {u : UtilizationVec inst} (hu : u ∈ StaffingSimplexSet inst) :
    TauCeti.frankWolfeGap (StaffingSimplexSet inst)
        (fun y ↦ (staffingFDeriv inst μ demand z y).toLinearMap) u = 0 ↔
      IsMinOn (simplexStaffingObj inst μ demand z) (StaffingSimplexSet inst) u := by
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
  exact TauCeti.frankWolfeGap_eq_zero_iff_isMinOn
    (convex_staffingSimplexSet inst)
    ⟨convex_staffingSimplexSet inst, fun x _ y _ a b ha hb hab ↦
      (convexOn_simplexStaffingObj hinst μ demand hint z).2
        (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    (fun y hy ↦ hasFDerivWithinAt_simplexStaffingObj hinst μ demand z hy hdens)
    hu hbdd

end GlobalConvergenceRates

/-! ### 4. Intended-domain Frank–Wolfe non-vacuity witness -/

section NonVacuityWitness

/-- Initial unit-column utilization vector on `exampleSchedulingInstance` assigning full capacity of
each `(t, k)` to `(p = 0, s = 0)`. -/
def exampleInitUtilization : UtilizationVec exampleSchedulingInstance :=
  fun _ν ↦ Pi.single (⟨0, by decide⟩, ⟨0, by decide⟩) (1 : ℝ)

lemma exampleInitUtilization_def :
    exampleInitUtilization =
      fun _ν ↦ Pi.single (⟨0, by decide⟩, ⟨0, by decide⟩) (1 : ℝ) := rfl

/-- Feasibility of `exampleInitUtilization` in `StaffingSimplexSet exampleSchedulingInstance`. -/
theorem exampleInitUtilization_mem_staffingSimplexSet :
    exampleInitUtilization ∈ StaffingSimplexSet exampleSchedulingInstance := by
  rw [exampleInitUtilization_def, staffingSimplexSet_def, Set.mem_pi]
  intro _ν _hν
  exact pi_single_mem_stdSimplex exampleSchedulingInstance (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- Joint intended-domain non-vacuity witness across all four `{old, new} × {fs, gs}` Frank–Wolfe
trajectories (`basicFrankWolfeFS`, `basicFrankWolfeGS`, `modifiedFrankWolfeFS`,
`modifiedFrankWolfeGS`) on `exampleSchedulingInstance`. -/
theorem exists_frankWolfe_nonvacuity_witness {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray exampleSchedulingInstance)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec exampleSchedulingInstance)
    (k : ℕ) :
    let uFS := basicFrankWolfeFS exampleSchedulingInstance (by decide) (by decide)
      μ demand z exampleInitUtilization
    let uGS := basicFrankWolfeGS exampleSchedulingInstance (by decide) (by decide)
      μ demand z 4 exampleInitUtilization
    let uModFS := modifiedFrankWolfeFS exampleSchedulingInstance (by decide) (by decide)
      μ demand z Finset.univ.toList exampleInitUtilization
    let uModGS := modifiedFrankWolfeGS exampleSchedulingInstance (by decide) (by decide)
      μ demand z 4 Finset.univ.toList exampleInitUtilization
    uFS k ∈ StaffingSimplexSet exampleSchedulingInstance ∧
      uGS k ∈ StaffingSimplexSet exampleSchedulingInstance ∧
      uModFS k ∈ StaffingSimplexSet exampleSchedulingInstance ∧
      uModGS k ∈ StaffingSimplexSet exampleSchedulingInstance ∧
      exampleSchedulingInstance.IsFeasibleStaffing
        (staffingFromUtilization exampleSchedulingInstance (uFS k)) ∧
      0 ≤ simplexStaffingObj exampleSchedulingInstance μ demand z (uFS k) := by
  intro uFS uGS uModFS uModGS
  have hfs := basicFrankWolfeFS_mem_staffingSimplexSet exampleSchedulingInstance
    (by decide) (by decide) μ demand z exampleInitUtilization_mem_staffingSimplexSet k
  have hgs := basicFrankWolfeGS_mem_staffingSimplexSet exampleSchedulingInstance
    (by decide) (by decide) μ demand z 4 exampleInitUtilization_mem_staffingSimplexSet k
  have hmodFS := modifiedFrankWolfeFS_mem_staffingSimplexSet exampleSchedulingInstance
    (by decide) (by decide) μ demand z Finset.univ.toList
    exampleInitUtilization_mem_staffingSimplexSet k
  have hmodGS := modifiedFrankWolfeGS_mem_staffingSimplexSet exampleSchedulingInstance
    (by decide) (by decide) μ demand z 4 Finset.univ.toList
    exampleInitUtilization_mem_staffingSimplexSet k
  have hfeas :=
    isFeasibleStaffing_staffingFromUtilization isWellFormed_exampleSchedulingInstance hfs
  have hnn : 0 ≤ simplexStaffingObj exampleSchedulingInstance μ demand z (uFS k) := by
    rw [simplexStaffingObj_eq_expectedExternalCost exampleSchedulingInstance μ demand hint z]
    exact expectedExternalCost_nonneg isWellFormed_exampleSchedulingInstance μ demand z _
  exact ⟨hfs, hgs, hmodFS, hmodGS, hfeas, hnn⟩

/-- Index type `(p, s, q)` of all individual work packages across projects `p`, skills `s`, and
activities `q` of `inst`. -/
abbrev WorkPackageIdx (inst : ProjectSchedulingInstance) : Type :=
  (p : Fin inst.numProjects) × Fin inst.numSkills × Fin (inst.duration p)

private lemma continuous_symmetricTriangularPDF_example :
    Continuous (TauCeti.Probability.triangularPDFReal (0.7 * 10) (1.3 * 10) 10) := by
  let hTri := TauCeti.Probability.triangularPDFReal (0.7 * 10) (1.3 * 10) 10
  have heq : hTri = fun x : ℝ ↦ max 0 (min ((x - 7) / 9) ((13 - x) / 9)) := by
    ext x
    dsimp only [hTri]
    rw [TauCeti.Probability.triangularPDFReal_def]
    by_cases hx : x ∈ Set.Ioo (0.7 * 10) (1.3 * 10)
    · have hcond : (0.7 * 10 : ℝ) ≤ 10 ∧ (10 : ℝ) ≤ 1.3 * 10 ∧
          x ∈ Set.Ioo (0.7 * 10) (1.3 * 10) := ⟨by norm_num, by norm_num, hx⟩
      rw [ite_eq_left hcond]
      rw [Set.mem_Ioo] at hx
      by_cases h10 : x < 10
      · rw [ite_eq_left h10, min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [ite_eq_right h10, min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
    · have hcond : ¬ ((0.7 * 10 : ℝ) ≤ 10 ∧ (10 : ℝ) ≤ 1.3 * 10 ∧
          x ∈ Set.Ioo (0.7 * 10) (1.3 * 10)) := fun h ↦ hx h.2.2
      rw [ite_eq_right hcond]
      rw [Set.mem_Ioo] at hx
      rcases le_or_gt x 7 with hx7 | hx7
      · symm
        exact max_eq_left ((min_le_left _ _).trans (by linarith))
      · have hx13 : 13 ≤ x := by
          by_contra hlt
          exact hx ⟨by linarith, by linarith⟩
        symm
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
  change Continuous hTri
  rw [heq]
  exact continuous_const.max
    (((continuous_id.sub continuous_const).div_const 9).min
      ((continuous_const.sub continuous_id).div_const 9))

/-- Joint intended-domain convergence witness on `exampleSchedulingInstance` (where project `0` has
time window size `γ_0 = 1 ≥ 1`, forcing inactive periods alongside active periods) under mutually
independent symmetric triangular work-package demands (`Measure.pi` of
`symmetricTriangularDemandMeasure 10 0.7 1.3`), simultaneously verifying mutual independence
`ProbabilityTheory.iIndepFun`, continuous triangular marginals, schedule feasibility, the
inactive-period hypothesis branch, Jaggi curvature `HasJaggiCurvatureOn`, and the non-asymptotic
`O(1 / k)` Frank–Wolfe convergence bound. -/
theorem exists_triangular_frankWolfe_convergence_witness :
    let μ₀ := symmetricTriangularDemandMeasure 10 0.7 1.3
    let μ : Measure (WorkPackageIdx exampleSchedulingInstance → ℝ) :=
      Measure.pi fun _ ↦ μ₀
    let demand : (WorkPackageIdx exampleSchedulingInstance → ℝ) →
        DemandArray exampleSchedulingInstance :=
      fun ω p s q ↦ ω ⟨p, (s, q)⟩
    let hTri := TauCeti.Probability.triangularPDFReal (0.7 * 10) (1.3 * 10) 10
    let M : Fin exampleSchedulingInstance.numProjects → ℕ →
        Fin exampleSchedulingInstance.numSkills → ℝ := fun _ _ _ ↦ 1 / 3
    ProbabilityTheory.iIndepFun
        (fun (i : WorkPackageIdx exampleSchedulingInstance) ω ↦ demand ω i.1 i.2.1 i.2.2) μ ∧
      (∀ p s q,
        μ.map (fun ω ↦ demand ω p s q) =
          volume.withDensity (fun θ ↦ ENNReal.ofReal (hTri θ))) ∧
      ∃ z : ScheduleVec exampleSchedulingInstance,
        exampleSchedulingInstance.IsFeasibleSchedule z ∧
        (∃ t₀ ∈ exampleSchedulingInstance.projectHorizon ⟨0, by decide⟩,
          scheduledPeriodDemand exampleSchedulingInstance demand z
            ⟨0, by decide⟩ ⟨0, by decide⟩ t₀ = 0) ∧
        TauCeti.HasJaggiCurvatureOn (StaffingSimplexSet exampleSchedulingInstance)
          (staffingJaggiCurvature exampleSchedulingInstance M)
          (simplexStaffingObj exampleSchedulingInstance μ demand z)
          (fun u ↦ (staffingFDeriv exampleSchedulingInstance μ demand z u).toLinearMap) ∧
        ∀ uStar ∈ StaffingSimplexSet exampleSchedulingInstance, ∀ {k : ℕ}, 1 ≤ k →
          simplexStaffingObj exampleSchedulingInstance μ demand z
              (basicFrankWolfeFS exampleSchedulingInstance (by decide) (by decide)
                μ demand z exampleInitUtilization k) -
            simplexStaffingObj exampleSchedulingInstance μ demand z uStar ≤
            2 * staffingJaggiCurvature exampleSchedulingInstance M / ((k : ℝ) + 2) := by
  intro μ₀ μ demand hTri M
  have hμ₀_def : μ₀ = TauCeti.Probability.triangularMeasure (0.7 * 10) (1.3 * 10) 10 :=
    symmetricTriangularDemandMeasure_def 10 0.7 1.3
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_symmetricTriangularDemandMeasure (by norm_num) (by norm_num) (by norm_num)
  have hμ₀_dens : μ₀ = volume.withDensity (fun θ ↦ ENNReal.ofReal (hTri θ)) := by
    rw [hμ₀_def, TauCeti.Probability.triangularMeasure_eq_withDensity]
    congr 1
    ext θ
    exact TauCeti.Probability.triangularPDF_eq_ofReal _ _ _ θ
  have hindep : ProbabilityTheory.iIndepFun
      (fun (i : WorkPackageIdx exampleSchedulingInstance) ω ↦ demand ω i.1 i.2.1 i.2.2) μ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  have hmarg : ∀ p s q,
      μ.map (fun ω ↦ demand ω p s q) =
        volume.withDensity (fun θ ↦ ENNReal.ofReal (hTri θ)) := by
    intro p s q
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : WorkPackageIdx exampleSchedulingInstance ↦ μ₀) ⟨p, (s, q)⟩
    change μ.map (Function.eval ⟨p, (s, q)⟩) = _
    rw [hmp.map_eq, hμ₀_dens]
  obtain ⟨z, _x, hz, _hx⟩ := exists_feasibleSolution_example
  obtain ⟨t₀, ht₀, _, hD₀⟩ := exists_inactive_period_of_timeWindowSize_pos
    isWellFormed_exampleSchedulingInstance ⟨0, by decide⟩ (by decide) demand hz
  have hint_id : Integrable (fun x : ℝ ↦ x) μ₀ := by
    rw [hμ₀_def]
    simpa only [pow_one] using
      TauCeti.Probability.integrable_pow_triangularMeasure (0.7 * 10) (1.3 * 10) 10 1
  have hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ := by
    intro p s q
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : WorkPackageIdx exampleSchedulingInstance ↦ μ₀) ⟨p, (s, q)⟩
    exact hmp.integrable_comp_of_integrable (g := fun x : ℝ ↦ x) hint_id
  have hM : ∀ p t s, 0 ≤ M p t s := fun _ _ _ ↦ by dsimp [M]; norm_num
  have hdens : ∀ (p : Fin exampleSchedulingInstance.numProjects),
      ∀ t ∈ exampleSchedulingInstance.projectHorizon p,
      ∀ (s : Fin exampleSchedulingInstance.numSkills),
        scheduledPeriodDemand exampleSchedulingInstance demand z p s t = 0 ∨
        ∃ h : ℝ → ℝ,
          μ.map (scheduledPeriodDemand exampleSchedulingInstance demand z p s t) =
            volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) ∧
          (∀ θ, 0 ≤ h θ) ∧ (∀ θ, h θ ≤ M p t s) ∧
          Integrable h ∧ Integrable (fun θ ↦ θ * h θ) ∧ ∫ θ, h θ = 1 := by
    intro p t _htp s
    set Z := scheduleMatrixOfVec exampleSchedulingInstance z
    have hZ : exampleSchedulingInstance.IsFeasibleScheduleMatrix Z :=
      isFeasibleScheduleMatrix_scheduleMatrixOfVec hz
    have hzeq : z = scheduleVecOfMatrix exampleSchedulingInstance Z :=
      (scheduleVecOfMatrix_scheduleMatrixOfVec hz).symm
    by_cases hex : ∃ q : Fin (exampleSchedulingInstance.duration p), Z p q = t
    · obtain ⟨q, hq⟩ := hex
      right
      have hD_eval : scheduledPeriodDemand exampleSchedulingInstance demand z p s t =
          fun ω ↦ demand ω p s q := by
        ext ω
        rw [hzeq]
        exact scheduledPeriodDemand_scheduleVecOfMatrix_eq hZ demand p s q hq ω
      refine ⟨hTri, ?_,
        TauCeti.Probability.triangularPDFReal_nonneg _ _ _, ?_,
        TauCeti.Probability.integrable_triangularPDFReal _ _ _, ?_,
        TauCeti.Probability.integral_triangularPDFReal (by norm_num) (by norm_num) (by norm_num)⟩
      · rw [hD_eval, hmarg p s q]
      · intro θ
        refine (TauCeti.Probability.triangularPDFReal_le (by norm_num) 10 θ).trans ?_
        dsimp [M]
        norm_num
      · have hint_tri : Integrable (fun θ : ℝ ↦ θ)
            (TauCeti.Probability.triangularMeasure (0.7 * 10) (1.3 * 10) 10) := by
          rwa [← hμ₀_def]
        have hiff := (TauCeti.Probability.integrable_triangularMeasure_iff
          (a := 0.7 * 10) (b := 1.3 * 10) (c := 10) (g := fun θ : ℝ ↦ θ)).mp hint_tri
        exact hiff.congr (Filter.Eventually.of_forall fun θ ↦ mul_comm _ _)
    · left
      push Not at hex
      ext ω
      rw [hzeq]
      exact scheduledPeriodDemand_scheduleVecOfMatrix_eq_zero
        exampleSchedulingInstance Z demand p s hex ω
  refine ⟨hindep, hmarg, z, hz, ⟨t₀, ht₀, hD₀ ⟨0, by decide⟩⟩,
    hasJaggiCurvatureOn_simplexStaffingObj isWellFormed_exampleSchedulingInstance
      μ demand z M hM hdens,
    fun uStar huStar {k} hk ↦
      simplexStaffingObj_basicFrankWolfeFS_sub_le isWellFormed_exampleSchedulingInstance
        (by decide) (by decide) μ demand hint z M hM hdens
        exampleInitUtilization_mem_staffingSimplexSet huStar hk⟩

/-- Intended-domain counterexample on `exampleSchedulingInstance` under mutually independent
continuous symmetric triangular work-package demands (`Measure.pi` of
`symmetricTriangularDemandMeasure 10 0.7 1.3`): all work-package demands `D_{psq}` are mutually
independent (`ProbabilityTheory.iIndepFun`) and each admits the continuous Lebesgue probability
density `triangularPDFReal (0.7 * 10) (1.3 * 10) 10`, yet for every feasible schedule `z` there
exists an active-horizon period `t₀ ∈ exampleSchedulingInstance.projectHorizon 0` whose scheduled
demand `D'_{0,s,t₀}` admits no Lebesgue density on `ℝ` and whose recourse expectation `φ_{0,s,t₀}`
is not two-sided differentiable at `ζ = 0`. -/
theorem exampleSchedulingInstance_inactive_period_counterexample :
    let μ₀ := symmetricTriangularDemandMeasure 10 0.7 1.3
    let μ : Measure (WorkPackageIdx exampleSchedulingInstance → ℝ) :=
      Measure.pi fun _ ↦ μ₀
    let demand : (WorkPackageIdx exampleSchedulingInstance → ℝ) →
        DemandArray exampleSchedulingInstance :=
      fun ω p s q ↦ ω ⟨p, (s, q)⟩
    let hTri := TauCeti.Probability.triangularPDFReal (0.7 * 10) (1.3 * 10) 10
    exampleSchedulingInstance.IsWellFormedInstance ∧
      Continuous hTri ∧
      ProbabilityTheory.iIndepFun
        (fun (i : WorkPackageIdx exampleSchedulingInstance) ω ↦ demand ω i.1 i.2.1 i.2.2) μ ∧
      (∀ p s q,
        μ.map (fun ω ↦ demand ω p s q) =
          volume.withDensity (fun θ ↦ ENNReal.ofReal (hTri θ))) ∧
      ∀ z : ScheduleVec exampleSchedulingInstance,
        exampleSchedulingInstance.IsFeasibleSchedule z →
        ∃ t₀ ∈ exampleSchedulingInstance.projectHorizon ⟨0, by decide⟩,
          ∀ s : Fin exampleSchedulingInstance.numSkills,
            (∀ h : ℝ → ℝ,
              μ.map (scheduledPeriodDemand exampleSchedulingInstance demand z
                  ⟨0, by decide⟩ s t₀) ≠
                volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ))) ∧
            ¬ DifferentiableAt ℝ
              (periodRecourse μ
                (scheduledPeriodDemand exampleSchedulingInstance demand z
                  ⟨0, by decide⟩ s t₀)) 0 := by
  intro μ₀ μ demand hTri
  have hμ₀_def : μ₀ = TauCeti.Probability.triangularMeasure (0.7 * 10) (1.3 * 10) 10 :=
    symmetricTriangularDemandMeasure_def 10 0.7 1.3
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_symmetricTriangularDemandMeasure (by norm_num) (by norm_num) (by norm_num)
  have hindep : ProbabilityTheory.iIndepFun
      (fun (i : WorkPackageIdx exampleSchedulingInstance) ω ↦ demand ω i.1 i.2.1 i.2.2) μ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
  refine ⟨isWellFormed_exampleSchedulingInstance, continuous_symmetricTriangularPDF_example,
    hindep, fun p s q ↦ ?_, fun z hz ↦ ?_⟩
  · have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : WorkPackageIdx exampleSchedulingInstance ↦ μ₀) ⟨p, (s, q)⟩
    change μ.map (Function.eval ⟨p, (s, q)⟩) = _
    rw [hmp.map_eq, hμ₀_def, TauCeti.Probability.triangularMeasure_eq_withDensity]
    congr 1
    ext θ
    exact TauCeti.Probability.triangularPDF_eq_ofReal _ _ _ θ
  · obtain ⟨t₀, ht₀, _, hD₀⟩ := exists_inactive_period_of_timeWindowSize_pos
      isWellFormed_exampleSchedulingInstance ⟨0, by decide⟩ (by decide) demand hz
    refine ⟨t₀, ht₀, fun s ↦ ?_⟩
    rw [hD₀ s]
    exact ⟨no_lebesgueDensity_map_zero μ, not_differentiableAt_periodRecourse_zero μ⟩

end NonVacuityWitness

end Papers.arxiv_1812_00664

end
