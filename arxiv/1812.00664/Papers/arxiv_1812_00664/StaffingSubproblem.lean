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
public import PaperLib.Probability.StochasticOrder.ConvexOrder.Dupire
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Probability.Cdf

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Stochastic Staffing Subproblem, Breeden–Litzenberger Derivative, and Simplex Decomposition

This module formalizes Section 3.3 (Equations (11)–(15)) and Section 3.4.1 (Equations (16)–(19))
of Felberbauer, Gutjahr, and Doerner (`arXiv:1812.00664v1`), together with the verified
inactive-period density and differentiability boundary discrepancy and its sharp repaired
right-derivative result:

1. **Fixed-schedule period demand (Equation (11))**:
   `Papers.arxiv_1812_00664.scheduledPeriodDemand`, Bochner integrability
   `Papers.arxiv_1812_00664.integrable_scheduledPeriodDemand`, and exact evaluation on schedule
   matrices `scheduleVecOfMatrix inst Z`.
2. **Period recourse function (Equations (13)–(14))**:
   `Papers.arxiv_1812_00664.periodRecourse`, Bochner expectation formula
   `Papers.arxiv_1812_00664.periodRecourse_eq_integral`, objective rewrite
   `Papers.arxiv_1812_00664.expectedExternalCost_eq_periodRecourse`, nonnegativity, strike
   antitonicity, strike convexity, and Lebesgue density bridge
   `Papers.arxiv_1812_00664.periodRecourse_eq_densityCallPrice`.
3. **Breeden–Litzenberger strike derivative (Equation (15)) and inactive-period boundary repair**:
   `Papers.arxiv_1812_00664.hasDerivAt_periodRecourse_of_density` for absolutely continuous laws,
   together with `Papers.arxiv_1812_00664.exists_inactive_period_of_timeWindowSize_pos`,
   `Papers.arxiv_1812_00664.periodRecourse_zero_eq`,
   `Papers.arxiv_1812_00664.not_differentiableAt_periodRecourse_zero`,
   `Papers.arxiv_1812_00664.no_lebesgueDensity_dirac_zero`, and the sharp repaired derivatives
   `Papers.arxiv_1812_00664.hasDerivWithinAt_Ici_periodRecourse_zero` and
   `Papers.arxiv_1812_00664.hasDerivAt_periodRecourse_zero_of_pos`.
4. **Utilization substitution and product-simplex linearization (Equations (16)–(19))**:
   `Papers.arxiv_1812_00664.ProjectSkillIdx`, `Papers.arxiv_1812_00664.TimeResourceIdx`,
   `Papers.arxiv_1812_00664.UtilizationVec`, `Papers.arxiv_1812_00664.StaffingSimplexSet`,
   `Papers.arxiv_1812_00664.staffingFromUtilization`,
   `Papers.arxiv_1812_00664.utilizationFromStaffing`,
   `Papers.arxiv_1812_00664.simplexStaffingObj`, active-constraint capacity saturation,
   optimal-value equivalence
   `Papers.arxiv_1812_00664.sInf_simplexStaffingObj_eq_sInf_expectedExternalCost`, and the
   product-simplex Frank–Wolfe linearization decomposition attained at unit basis vectors
   `Pi.single (σStar ν) 1`.

## Main declarations

* `Papers.arxiv_1812_00664.scheduledPeriodDemand`,
  `Papers.arxiv_1812_00664.integrable_scheduledPeriodDemand`: fixed-schedule skill demand per
  project and period and its Bochner integrability.
* `Papers.arxiv_1812_00664.periodRecourse`,
  `Papers.arxiv_1812_00664.expectedExternalCost_eq_periodRecourse`,
  `Papers.arxiv_1812_00664.periodRecourse_eq_densityCallPrice`: expected external recourse
  cost function `φ_{pst}(ζ)` and its Lebesgue density representation.
* `Papers.arxiv_1812_00664.hasDerivAt_periodRecourse_of_density`: Breeden–Litzenberger strike
  derivative `φ'_{pst}(ζ) = H_{pst}(ζ) - 1`.
* `Papers.arxiv_1812_00664.exists_inactive_period_of_timeWindowSize_pos`,
  `Papers.arxiv_1812_00664.not_differentiableAt_periodRecourse_zero`,
  `Papers.arxiv_1812_00664.no_lebesgueDensity_dirac_zero`,
  `Papers.arxiv_1812_00664.hasDerivWithinAt_Ici_periodRecourse_zero`,
  `Papers.arxiv_1812_00664.hasDerivAt_periodRecourse_zero_of_pos`: verified inactive-period
  density/differentiability counterexample and sharp repaired right-derivative theorem.
* `Papers.arxiv_1812_00664.StaffingSimplexSet`,
  `Papers.arxiv_1812_00664.staffingFromUtilization`,
  `Papers.arxiv_1812_00664.utilizationFromStaffing`,
  `Papers.arxiv_1812_00664.simplexStaffingObj`: utilization change of variables and Cartesian
  product of standard simplices.
* `Papers.arxiv_1812_00664.exists_saturated_staffing_of_isFeasibleStaffing`,
  `Papers.arxiv_1812_00664.exists_simplexUtilization_le_expectedExternalCost`,
  `Papers.arxiv_1812_00664.sInf_simplexStaffingObj_eq_sInf_expectedExternalCost`:
  active-constraint capacity saturation and optimal-value equivalence on `StaffingSimplexSet`.
* `Papers.arxiv_1812_00664.linearization_sum_eq_sum_min`,
  `Papers.arxiv_1812_00664.hasDerivAt_simplexStaffingObj_coord`: product-simplex linearization
  decomposition into `|T| * |K|` standard-simplex subproblems and partial-derivative formula.

## Source correspondence

* Section 3.3 (Equations (11)–(15)): `scheduledPeriodDemand`,
  `integrable_scheduledPeriodDemand`, `scheduledPeriodDemand_scheduleVecOfMatrix_eq`,
  `scheduledPeriodDemand_scheduleVecOfMatrix_eq_zero`, `periodRecourse`,
  `periodRecourse_eq_integral`, `expectedExternalCost_eq_periodRecourse`,
  `periodRecourse_nonneg`, `antitone_periodRecourse`, `convexOn_periodRecourse`,
  `periodRecourse_eq_densityCallPrice`, `hasDerivAt_periodRecourse_of_density`.
* Section 3.4.1 (Equations (16)–(19)): `ProjectSkillIdx`, `TimeResourceIdx`, `UtilizationVec`,
  `StaffingSimplexSet`, `mem_staffingSimplexSet_iff`, `convex_staffingSimplexSet`,
  `isCompact_staffingSimplexSet`, `staffingFromUtilization`, `utilizationFromStaffing`,
  `simplexStaffingObj`, `exists_saturated_staffing_of_isFeasibleStaffing`,
  `exists_simplexUtilization_le_expectedExternalCost`,
  `sInf_simplexStaffingObj_eq_sInf_expectedExternalCost`, `linearization_sum_eq_sum_min`,
  `hasDerivAt_simplexStaffingObj_coord`.

## Implementation notes

For any well-formed instance with `1 ≤ γ_p = LS_p - ES_p` and any feasible schedule `z`,
`[ES_p, LF_p]` has `d_p + γ_p > d_p` periods for `d_p` activities, forcing at least one inactive
period `t₀` where `D'_{pst₀} = 0` identically; hence `D'_{pst₀}` follows `Measure.dirac 0`
(admitting no Lebesgue density) and `φ_{pst₀}(ζ) = max (-ζ) 0` is not two-sided differentiable at
`ζ = 0` (left derivative `-1`, right derivative `0 = H_{pst₀}(0) - 1`). See `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_1812_00664

/-! ### Fixed-schedule period demand -/

section FixedScheduleDemand

/-- Effective work time demand `D'_{pst}(ω) = ∑_{q ∈ τ_{pt}} d_{psq}(ω) z_{pqt}` scheduled
for project `p`, skill `s`, and period `t` under a fixed schedule `z`. -/
def scheduledPeriodDemand {Ω : Type*} (inst : ProjectSchedulingInstance)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (p : Fin inst.numProjects) (s : Fin inst.numSkills) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t

/-- Definitional unfolding of `scheduledPeriodDemand`. -/
lemma scheduledPeriodDemand_def {Ω : Type*} (inst : ProjectSchedulingInstance)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (p : Fin inst.numProjects) (s : Fin inst.numSkills) (t : ℕ) :
    scheduledPeriodDemand inst demand z p s t =
      fun ω ↦ ∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t := rfl

/-- Evaluation formula for `scheduledPeriodDemand`. -/
@[simp, grind =]
lemma scheduledPeriodDemand_apply {Ω : Type*} (inst : ProjectSchedulingInstance)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (p : Fin inst.numProjects) (s : Fin inst.numSkills) (t : ℕ) (ω : Ω) :
    scheduledPeriodDemand inst demand z p s t ω =
      ∑ q ∈ inst.eligibleActivities p t, demand ω p s q * z p q t := rfl

/-- Bochner integrability of the fixed-schedule period demand `D'_{pst}` when work package demands
are integrable. -/
theorem integrable_scheduledPeriodDemand {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (p : Fin inst.numProjects) (s : Fin inst.numSkills) (t : ℕ) :
    Integrable (scheduledPeriodDemand inst demand z p s t) μ :=
  integrable_finsetSum (inst.eligibleActivities p t) fun q _ ↦ (hint p s q).mul_const (z p q t)

/-- On a feasible schedule matrix `Z`, when activity `q` of project `p` is scheduled in period `t`,
the fixed-schedule period demand `D'_{pst}` equals `demand ω p s q`. -/
theorem scheduledPeriodDemand_scheduleVecOfMatrix_eq {Ω : Type*}
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) (demand : Ω → DemandArray inst)
    (p : Fin inst.numProjects) (s : Fin inst.numSkills) (q : Fin (inst.duration p)) {t : ℕ}
    (ht : Z p q = t) (ω : Ω) :
    scheduledPeriodDemand inst demand (scheduleVecOfMatrix inst Z) p s t ω =
      demand ω p s q := by
  have hmem : q ∈ inst.eligibleActivities p t :=
    (inst.mem_eligibleActivities_iff p t q).mpr (ht ▸ hZ.mem_activityWindow p q)
  have hinj : Function.Injective (Z p) := (strictMono_scheduleMatrix hZ p).injective
  rw [scheduledPeriodDemand_apply, Finset.sum_eq_single q]
  · simp [scheduleVecOfMatrix_apply, ht]
  · intro q' _ hne
    have hZne : t ≠ Z p q' := fun heq ↦ hne (hinj (ht.trans heq).symm)
    simp [scheduleVecOfMatrix_apply, hZne]
  · intro hnot
    exact absurd hmem hnot

/-- On any schedule matrix `Z`, when no activity of project `p` is scheduled in period `t`, the
fixed-schedule period demand `D'_{pst}` vanishes identically. -/
theorem scheduledPeriodDemand_scheduleVecOfMatrix_eq_zero {Ω : Type*}
    (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) (demand : Ω → DemandArray inst)
    (p : Fin inst.numProjects) (s : Fin inst.numSkills) {t : ℕ}
    (hnone : ∀ q : Fin (inst.duration p), Z p q ≠ t) (ω : Ω) :
    scheduledPeriodDemand inst demand (scheduleVecOfMatrix inst Z) p s t ω = 0 := by
  rw [scheduledPeriodDemand_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  simp [scheduleVecOfMatrix_apply, Ne.symm (hnone q)]

end FixedScheduleDemand

/-! ### Period recourse function and Lebesgue density representation -/

section PeriodRecourse

/-- Period recourse function `φ_{pst}(ζ) = E[(D' - ζ)^+]` defined via `callPriceMeasure` of the
pushforward distribution `μ.map D'`. -/
noncomputable def periodRecourse {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (ζ : ℝ) : ℝ :=
  ProbabilityTheory.callPriceMeasure (μ.map D') ζ

/-- Definitional unfolding of `periodRecourse`. -/
lemma periodRecourse_def {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) :
    periodRecourse μ D' = ProbabilityTheory.callPriceMeasure (μ.map D') := rfl

/-- Evaluation formula for `periodRecourse`. -/
@[simp, grind =]
lemma periodRecourse_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (ζ : ℝ) :
    periodRecourse μ D' ζ = ProbabilityTheory.callPriceMeasure (μ.map D') ζ := rfl

/-- Bochner expectation formula `periodRecourse μ D' ζ = ∫ ω, max (D' ω - ζ) 0 ∂μ`. -/
theorem periodRecourse_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {D' : Ω → ℝ} (hD' : AEMeasurable D' μ) (ζ : ℝ) :
    periodRecourse μ D' ζ = ∫ ω, ProbabilityTheory.callPayoff ζ (D' ω) ∂μ := by
  rw [periodRecourse_apply, ProbabilityTheory.callPriceMeasure_apply]
  exact integral_map hD'
    (ProbabilityTheory.lipschitzWith_one_callPayoff_right ζ).continuous.aestronglyMeasurable

/-- Equivalence between `expectedExternalCost` and the sum of
`c_s^e * φ_{pst}(∑_{k ∈ K_s} x_{ptsk})` over all projects `p`, periods `t ∈ [ES_p, LF_p]`,
and skills `s`. -/
theorem expectedExternalCost_eq_periodRecourse {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (x : StaffingVec inst) :
    expectedExternalCost inst μ demand z x =
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
          (∑ k ∈ inst.capableResources s, x p t s k) := by
  rw [expectedExternalCost_eq_sum_integral inst μ demand hint z x]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun t _ ↦
    Finset.sum_congr rfl fun s _ ↦ ?_
  have hmeas := (integrable_scheduledPeriodDemand inst μ demand hint z p s t).aemeasurable
  simp_rw [← scheduledPeriodDemand_apply]
  rw [← periodRecourse_eq_integral μ hmeas (∑ k ∈ inst.capableResources s, x p t s k)]

/-- Nonnegativity of `periodRecourse`. -/
theorem periodRecourse_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (ζ : ℝ) :
    0 ≤ periodRecourse μ D' ζ :=
  ProbabilityTheory.callPriceMeasure_nonneg (μ.map D') ζ

/-- Antitonicity of `periodRecourse μ D'` with respect to allocated internal capacity `ζ`. -/
theorem antitone_periodRecourse {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {D' : Ω → ℝ} (hD' : Integrable D' μ) :
    Antitone (periodRecourse μ D') := by
  have : IsFiniteMeasure (μ.map D') := Measure.isFiniteMeasure_map μ D'
  have hid : Integrable id (μ.map D') :=
    (integrable_map_measure aestronglyMeasurable_id hD'.aemeasurable).mpr hD'
  exact ProbabilityTheory.antitone_callPriceMeasure hid

/-- Convexity of `periodRecourse μ D'` on `Set.univ` with respect to allocated internal capacity
`ζ`. -/
theorem convexOn_periodRecourse {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {D' : Ω → ℝ} (hD' : Integrable D' μ) :
    ConvexOn ℝ Set.univ (periodRecourse μ D') := by
  have : IsFiniteMeasure (μ.map D') := Measure.isFiniteMeasure_map μ D'
  have hid : Integrable id (μ.map D') :=
    (integrable_map_measure aestronglyMeasurable_id hD'.aemeasurable).mpr hD'
  exact ProbabilityTheory.convexOn_callPriceMeasure hid

/-- Tail-integral representation `densityCallPrice h ζ = ∫ θ in Set.Ioi ζ, (θ - ζ) * h θ`. -/
theorem densityCallPrice_eq_setIntegral_Ioi (h : ℝ → ℝ) (ζ : ℝ) :
    PaperLib.ProbabilityTheory.densityCallPrice h ζ = ∫ θ in Set.Ioi ζ, (θ - ζ) * h θ := by
  rw [PaperLib.ProbabilityTheory.densityCallPrice_apply,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  rcases le_or_gt θ ζ with hle | hgt
  · have hnot : θ ∉ Set.Ioi ζ := not_lt.mpr hle
    simp only [Set.indicator_of_notMem hnot, ProbabilityTheory.callPayoff_of_le hle, zero_mul]
  · have hmem : θ ∈ Set.Ioi ζ := hgt
    simp only [Set.indicator_of_mem hmem, ProbabilityTheory.callPayoff_of_ge hgt.le]

/-- Lebesgue density bridge: when `μ.map D'` has nonnegative a.e.-measurable Lebesgue density `h`,
`periodRecourse μ D' ζ` equals `ProbabilityTheory.densityCallPrice h ζ`. -/
theorem periodRecourse_eq_densityCallPrice {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (h : ℝ → ℝ)
    (hh_meas : AEMeasurable h volume) (hh_nonneg : ∀ θ, 0 ≤ h θ)
    (hdens : μ.map D' = volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)))
    {ζ : ℝ} (h_int : Integrable (fun θ ↦ ProbabilityTheory.callPayoff ζ θ * h θ)) :
    periodRecourse μ D' ζ = PaperLib.ProbabilityTheory.densityCallPrice h ζ := by
  rw [periodRecourse_apply, hdens]
  exact PaperLib.ProbabilityTheory.callPriceMeasure_withDensity_eq_densityCallPrice
    hh_meas hh_nonneg h_int

/-- Tail-integral formula `periodRecourse μ D' ζ = ∫ θ in Set.Ioi ζ, (θ - ζ) * h θ` when
`μ.map D'` has Lebesgue density `h`. -/
theorem periodRecourse_eq_setIntegral_Ioi_of_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (h : ℝ → ℝ)
    (hh_meas : AEMeasurable h volume) (hh_nonneg : ∀ θ, 0 ≤ h θ)
    (hdens : μ.map D' = volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)))
    {ζ : ℝ} (h_int : Integrable (fun θ ↦ ProbabilityTheory.callPayoff ζ θ * h θ)) :
    periodRecourse μ D' ζ = ∫ θ in Set.Ioi ζ, (θ - ζ) * h θ :=
  (periodRecourse_eq_densityCallPrice μ D' h hh_meas hh_nonneg hdens h_int).trans
    (densityCallPrice_eq_setIntegral_Ioi h ζ)

end PeriodRecourse

/-! ### Breeden–Litzenberger strike derivative and inactive-period boundary repair -/

section BreedenLitzenbergerAndErratum

/-- Complementary tail identity `-∫ θ in Set.Ioi ζ, h θ = (∫ θ in Set.Iic ζ, h θ) - 1` for a
unit-integral density `h : ℝ → ℝ`. -/
theorem neg_setIntegral_Ioi_eq_setIntegral_Iic_sub_one {h : ℝ → ℝ}
    (hh_int : Integrable h) (hh_one : ∫ θ, h θ = 1) (ζ : ℝ) :
    (-∫ θ in Set.Ioi ζ, h θ) = (∫ θ in Set.Iic ζ, h θ) - 1 := by
  have hsplit : (∫ θ in Set.Iic ζ, h θ) + ∫ θ in Set.Ioi ζ, h θ = ∫ θ, h θ := by
    rw [← Set.compl_Iic, MeasureTheory.integral_add_compl measurableSet_Iic hh_int]
  linarith

/-- Cumulative distribution function identity `cdf (μ.map D') ζ = ∫ θ in Set.Iic ζ, h θ` when
`μ.map D'` has nonnegative unit-integral Lebesgue density `h`. -/
theorem cdf_map_eq_setIntegral_Iic_of_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (h : ℝ → ℝ)
    (hh_nonneg : ∀ θ, 0 ≤ h θ) (hh_int : Integrable h) (hh_one : ∫ θ, h θ = 1)
    (hdens : μ.map D' = volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ))) (ζ : ℝ) :
    ProbabilityTheory.cdf (μ.map D') ζ = ∫ θ in Set.Iic ζ, h θ := by
  have hprob : IsProbabilityMeasure (μ.map D') := ⟨by
    rw [hdens, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int
        (ae_of_all _ fun θ ↦ hh_nonneg θ),
      hh_one, ENNReal.ofReal_one]⟩
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hdens,
    withDensity_apply _ measurableSet_Iic,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int.restrict
      (ae_of_all _ fun θ ↦ hh_nonneg θ),
    ENNReal.toReal_ofReal (integral_nonneg fun θ ↦ hh_nonneg θ)]

/-- Normalization `∫ θ, h θ = 1` for a nonnegative integrable Lebesgue density `h` of the
pushforward `μ.map D'` under a probability measure `μ`. -/
theorem integral_density_eq_one_of_map {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {D' : Ω → ℝ} (hD' : AEMeasurable D' μ)
    (h : ℝ → ℝ) (hh_nonneg : ∀ θ, 0 ≤ h θ) (hh_int : Integrable h)
    (hdens : μ.map D' = volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ))) :
    ∫ θ, h θ = 1 := by
  have huniv := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hdens
  rw [Measure.map_apply_of_aemeasurable hD' MeasurableSet.univ, Set.preimage_univ,
    measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int
      (ae_of_all _ fun θ ↦ hh_nonneg θ),
    ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun θ ↦ hh_nonneg θ) zero_le_one).mp
    huniv.symm

/-- First Breeden–Litzenberger strike-derivative identity: when `μ.map D'` admits a nonnegative
Lebesgue probability density `h` with finite first absolute moment, `periodRecourse μ D'` is
differentiable everywhere with derivative `ProbabilityTheory.cdf (μ.map D') ζ - 1`. -/
theorem hasDerivAt_periodRecourse_of_density {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D' : Ω → ℝ) (h : ℝ → ℝ)
    (hdens : μ.map D' = volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)))
    (hh_nonneg : ∀ θ, 0 ≤ h θ) (hh_int : Integrable h)
    (hhθ_int : Integrable (fun θ ↦ θ * h θ)) (hh_one : ∫ θ, h θ = 1) (ζ : ℝ) :
    HasDerivAt (periodRecourse μ D') (ProbabilityTheory.cdf (μ.map D') ζ - 1) ζ := by
  have heq : periodRecourse μ D' = PaperLib.ProbabilityTheory.densityCallPrice h := funext fun K ↦
    periodRecourse_eq_densityCallPrice μ D' h hh_int.aemeasurable hh_nonneg hdens
      (PaperLib.ProbabilityTheory.integrable_callPayoff_mul hh_int hhθ_int K)
  have hd := PaperLib.ProbabilityTheory.hasDerivAt_densityCallPrice hh_int hhθ_int ζ
  rw [← heq, neg_setIntegral_Ioi_eq_setIntegral_Iic_sub_one hh_int hh_one ζ,
    ← cdf_map_eq_setIntegral_Iic_of_density μ D' h hh_nonneg hh_int hh_one hdens ζ] at hd
  exact hd

/-- Inactive-period existence theorem: for any well-formed instance, any project `p` with
positive time window size `1 ≤ γ_p`, and any feasible schedule `z`, there exists an inactive
period `t₀ ∈ [ES_p, LF_p]` in which no activity of project `p` is executed and the scheduled
demand `D'_{pst₀}` vanishes identically for every skill `s`. -/
theorem exists_inactive_period_of_timeWindowSize_pos {Ω : Type*}
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (p : Fin inst.numProjects) (hwin : 1 ≤ inst.timeWindowSize p)
    (demand : Ω → DemandArray inst) {z : ScheduleVec inst}
    (hz : inst.IsFeasibleSchedule z) :
    ∃ t₀ ∈ inst.projectHorizon p,
      (∑ q ∈ inst.eligibleActivities p t₀, z p q t₀ = 0) ∧
      ∀ s, scheduledPeriodDemand inst demand z p s t₀ = 0 := by
  let Z : ScheduleMatrix inst := (feasibleScheduleEquiv inst ⟨z, hz⟩).1
  have hzeq : z = scheduleVecOfMatrix inst Z :=
    (scheduleVecOfMatrix_scheduleMatrixOfVec hz).symm
  let schedPeriods : Finset ℕ := Finset.univ.image (Z p)
  have hcard_le : schedPeriods.card ≤ inst.duration p :=
    Finset.card_image_le.trans_eq (Finset.card_fin (inst.duration p))
  have hcard_lt : schedPeriods.card < (inst.projectHorizon p).card := by
    rw [inst.card_projectHorizon hinst p]
    omega
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hnone : ∀ q : Fin (inst.duration p), Z p q ≠ t₀ := fun q hq ↦
    ht₀_not (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hq⟩)
  refine ⟨t₀, ht₀_mem, ?_, fun s ↦ ?_⟩
  · rw [hzeq]
    refine Finset.sum_eq_zero fun q _hq ↦ ?_
    simp [scheduleVecOfMatrix_apply, Ne.symm (hnone q)]
  · ext ω
    rw [Pi.zero_apply, hzeq]
    exact scheduledPeriodDemand_scheduleVecOfMatrix_eq_zero inst Z demand p s hnone ω

/-- Exact recourse value `φ(ζ) = max (-ζ) 0` on an inactive period (`D' = 0`) under any
probability measure. -/
theorem periodRecourse_zero_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ζ : ℝ) :
    periodRecourse μ (0 : Ω → ℝ) ζ = max (-ζ) 0 := by
  have hzero : (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  rw [hzero, periodRecourse_eq_integral μ measurable_const.aemeasurable ζ,
    integral_const, probReal_univ, one_smul, ProbabilityTheory.callPayoff_apply, zero_sub]

/-- Sharp repaired right-derivative at `ζ = 0` on an inactive period (`D' = 0`): the right
derivative within `[0, ∞)` is `0`. -/
theorem hasDerivWithinAt_Ici_periodRecourse_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    HasDerivWithinAt (periodRecourse μ (0 : Ω → ℝ)) 0 (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : ℝ)).congr
    (fun ζ (hζ : 0 ≤ ζ) ↦ ?_) ?_
  · rw [periodRecourse_zero_eq μ ζ, max_eq_right (neg_nonpos.mpr hζ)]
  · rw [periodRecourse_zero_eq μ 0, neg_zero, max_self]

/-- Non-differentiability counterexample on an inactive period (`D' = 0`): `periodRecourse μ 0` has
right derivative `0` and left derivative `-1` at `ζ = 0`, so it is not differentiable at `0`. -/
theorem not_differentiableAt_periodRecourse_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ DifferentiableAt ℝ (periodRecourse μ (0 : Ω → ℝ)) 0 := by
  intro hd
  have hright : HasDerivWithinAt (periodRecourse μ (0 : Ω → ℝ)) 0 (Set.Ici 0) 0 :=
    hasDerivWithinAt_Ici_periodRecourse_zero μ
  have hleft : HasDerivWithinAt (periodRecourse μ (0 : Ω → ℝ)) (-1) (Set.Iic 0) 0 := by
    refine ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg).congr
      (fun ζ (hζ : ζ ≤ 0) ↦ ?_) ?_
    · rw [periodRecourse_zero_eq μ ζ, max_eq_left (neg_nonneg.mpr hζ)]
      rfl
    · rw [periodRecourse_zero_eq μ 0, neg_zero, max_self]
      simp
  have h0 : (0 : ℝ) = deriv (periodRecourse μ (0 : Ω → ℝ)) 0 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1)
      ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hright hd.hasDerivAt.hasDerivWithinAt)
  have h1 : (-1 : ℝ) = deriv (periodRecourse μ (0 : Ω → ℝ)) 0 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1)
      ((uniqueDiffWithinAt_Iic (0 : ℝ)).eq hleft hd.hasDerivAt.hasDerivWithinAt)
  linarith

/-- Absence of Lebesgue density on an inactive period: `Measure.dirac 0` assigns measure `1` to
`{0}`, whereas `volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ))` assigns measure `0` to `{0}`
for every `h : ℝ → ℝ`. -/
theorem no_lebesgueDensity_dirac_zero (h : ℝ → ℝ) :
    Measure.dirac (0 : ℝ) ≠ volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) := by
  intro heq
  have h0 := congrArg (fun ν : Measure ℝ ↦ ν ({0} : Set ℝ)) heq
  have hdir : (Measure.dirac (0 : ℝ)) ({0} : Set ℝ) = 1 := by simp
  have hvol : (volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ))) ({0} : Set ℝ) = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
  rw [hdir, hvol] at h0
  exact one_ne_zero h0

/-- Pushforward of a probability measure under the zero demand map has no Lebesgue density. -/
theorem no_lebesgueDensity_map_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : ℝ → ℝ) :
    μ.map (0 : Ω → ℝ) ≠ volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)) := by
  have hmap : μ.map (0 : Ω → ℝ) = Measure.dirac (0 : ℝ) := by
    rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl, Measure.map_const, measure_univ, one_smul]
  rw [hmap]
  exact no_lebesgueDensity_dirac_zero h

/-- Sharp repaired two-sided derivative on `(0, ∞)` for an inactive period (`D' = 0`): for
every `ζ > 0`, `periodRecourse μ 0` is differentiable at `ζ` with derivative
`0 = ProbabilityTheory.cdf (μ.map 0) ζ - 1`. -/
theorem hasDerivAt_periodRecourse_zero_of_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ζ : ℝ} (hζ : 0 < ζ) :
    HasDerivAt (periodRecourse μ (0 : Ω → ℝ))
      (ProbabilityTheory.cdf (μ.map (0 : Ω → ℝ)) ζ - 1) ζ := by
  have hcdf : ProbabilityTheory.cdf (μ.map (0 : Ω → ℝ)) ζ - 1 = 0 := by
    have hmap : μ.map (0 : Ω → ℝ) = Measure.dirac (0 : ℝ) := by
      rw [show (0 : Ω → ℝ) = fun _ ↦ (0 : ℝ) from rfl, Measure.map_const, measure_univ, one_smul]
    rw [hmap, ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.dirac_apply' 0 measurableSet_Iic,
      Set.indicator_of_mem (Set.mem_Iic.mpr hζ.le) (1 : ℝ → ℝ≥0∞),
      Pi.one_apply, ENNReal.toReal_one, sub_self]
  rw [hcdf]
  refine (hasDerivAt_const ζ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hζ) fun y (hy : 0 < y) ↦ ?_)
  rw [periodRecourse_zero_eq μ y, max_eq_right (neg_nonpos.mpr hy.le)]

end BreedenLitzenbergerAndErratum

/-! ### Utilization substitution and product-simplex linearization -/

section UtilizationAndSimplexDecomposition

/-- Project-skill pair index `σ = (p, s) ∈ P × S`. -/
abbrev ProjectSkillIdx (inst : ProjectSchedulingInstance) : Type :=
  Fin inst.numProjects × Fin inst.numSkills

/-- Time-resource pair index `ν = (t, k) ∈ {0, ..., T - 1} × K`, where `t.val` indexes discrete
period `t.val + 1 ∈ {1, ..., T}`. -/
abbrev TimeResourceIdx (inst : ProjectSchedulingInstance) : Type :=
  Fin inst.horizon × Fin inst.numResources

/-- Utilization allocation array `u_{νσ}` giving the fraction of internal resource `k`'s
capacity in period `t + 1` assigned to project `p` and skill `s`. -/
abbrev UtilizationVec (inst : ProjectSchedulingInstance) : Type :=
  TimeResourceIdx inst → ProjectSkillIdx inst → ℝ

/-- Cartesian product of `|T| * |K|` standard simplices
`Convexity.StdSimplex ℝ (ProjectSkillIdx inst)` indexed by time-resource pairs `ν = (t, k)`. -/
def StaffingSimplexSet (inst : ProjectSchedulingInstance) : Set (UtilizationVec inst) :=
  Set.pi Set.univ fun _ : TimeResourceIdx inst ↦
    Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights

/-- Definitional unfolding of `StaffingSimplexSet`. -/
lemma staffingSimplexSet_def (inst : ProjectSchedulingInstance) :
    StaffingSimplexSet inst =
      Set.pi Set.univ fun _ : TimeResourceIdx inst ↦
        Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights := rfl

/-- Coordinate characterization of `StaffingSimplexSet`: nonnegativity `0 ≤ u ν σ` and unit
column sums `∑ σ, u ν σ = 1` for every time-resource pair `ν`. -/
@[simp, grind =]
lemma mem_staffingSimplexSet_iff (inst : ProjectSchedulingInstance) (u : UtilizationVec inst) :
    u ∈ StaffingSimplexSet inst ↔
      ∀ ν : TimeResourceIdx inst,
        (∀ σ : ProjectSkillIdx inst, 0 ≤ u ν σ) ∧ ∑ σ : ProjectSkillIdx inst, u ν σ = 1 := by
  simp only [staffingSimplexSet_def, Set.mem_pi, Set.mem_univ, forall_const,
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- Convexity of `StaffingSimplexSet inst`. -/
theorem convex_staffingSimplexSet (inst : ProjectSchedulingInstance) :
    Convex ℝ (StaffingSimplexSet inst) := by
  rw [staffingSimplexSet_def]
  exact convex_pi fun _ν _hν ↦
    Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (ProjectSkillIdx inst)

/-- Compactness of `StaffingSimplexSet inst` in the product topology. -/
theorem isCompact_staffingSimplexSet (inst : ProjectSchedulingInstance) :
    IsCompact (StaffingSimplexSet inst) := by
  rw [staffingSimplexSet_def]
  exact isCompact_univ_pi fun _ν ↦
    isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (ProjectSkillIdx inst)).continuous

/-- Recover effective work-time staffing allocations `x_{ptsk} = η_{sk} a_{kt} u_{(t-1,k),(p,s)}`
from utilization variables `u`, supported on active tuples `t ∈ [ES_p, LF_p]` and `s ∈ S_k`. -/
def staffingFromUtilization (inst : ProjectSchedulingInstance)
    (u : UtilizationVec inst) : StaffingVec inst :=
  fun p t s k ↦
    if ht : t ∈ Finset.Icc 1 inst.horizon then
      if t ∈ inst.projectHorizon p ∧ s ∈ inst.skillSet k then
        inst.efficiency s k * inst.capacity k t *
          u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
      else 0
    else 0

/-- Definitional unfolding of `staffingFromUtilization`. -/
lemma staffingFromUtilization_def (inst : ProjectSchedulingInstance)
    (u : UtilizationVec inst) :
    staffingFromUtilization inst u =
      fun p t s k ↦
        if ht : t ∈ Finset.Icc 1 inst.horizon then
          if t ∈ inst.projectHorizon p ∧ s ∈ inst.skillSet k then
            inst.efficiency s k * inst.capacity k t *
              u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
          else 0
        else 0 := rfl

/-- Evaluation formula for `staffingFromUtilization`. -/
@[simp, grind =]
lemma staffingFromUtilization_apply (inst : ProjectSchedulingInstance)
    (u : UtilizationVec inst) (p : Fin inst.numProjects) (t : ℕ)
    (s : Fin inst.numSkills) (k : Fin inst.numResources) :
    staffingFromUtilization inst u p t s k =
      if ht : t ∈ Finset.Icc 1 inst.horizon then
        if t ∈ inst.projectHorizon p ∧ s ∈ inst.skillSet k then
          inst.efficiency s k * inst.capacity k t *
            u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
              (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
        else 0
      else 0 := rfl

/-- Utilization change of variables `u_{ptsk} = x_{ptsk} / (η_{sk} a_{kt})`. -/
noncomputable def utilizationFromStaffing (inst : ProjectSchedulingInstance)
    (x : StaffingVec inst) : UtilizationVec inst :=
  fun ν σ ↦
    x σ.1 (ν.1.val + 1) σ.2 ν.2 / (inst.efficiency σ.2 ν.2 * inst.capacity ν.2 (ν.1.val + 1))

/-- Definitional unfolding of `utilizationFromStaffing`. -/
lemma utilizationFromStaffing_def (inst : ProjectSchedulingInstance) (x : StaffingVec inst) :
    utilizationFromStaffing inst x =
      fun ν σ ↦
        x σ.1 (ν.1.val + 1) σ.2 ν.2 /
          (inst.efficiency σ.2 ν.2 * inst.capacity ν.2 (ν.1.val + 1)) := rfl

/-- Evaluation formula for `utilizationFromStaffing`. -/
@[simp, grind =]
lemma utilizationFromStaffing_apply (inst : ProjectSchedulingInstance) (x : StaffingVec inst)
    (ν : TimeResourceIdx inst) (σ : ProjectSkillIdx inst) :
    utilizationFromStaffing inst x ν σ =
      x σ.1 (ν.1.val + 1) σ.2 ν.2 /
        (inst.efficiency σ.2 ν.2 * inst.capacity ν.2 (ν.1.val + 1)) := rfl

/-- Every utilization vector `u ∈ StaffingSimplexSet inst` maps to a feasible staffing allocation
`staffingFromUtilization inst u`. -/
theorem isFeasibleStaffing_staffingFromUtilization {inst : ProjectSchedulingInstance}
    (hinst : inst.IsWellFormedInstance) {u : UtilizationVec inst}
    (hu : u ∈ StaffingSimplexSet inst) :
    inst.IsFeasibleStaffing (staffingFromUtilization inst u) := by
  rw [mem_staffingSimplexSet_iff] at hu
  refine ⟨fun p t s k ↦ ?_, fun p t s k hnot ↦ ?_, fun k t ht ↦ ?_⟩
  · rw [staffingFromUtilization_apply]
    split_ifs with ht hmem
    · exact mul_nonneg
        (mul_nonneg (hinst.efficiency_pos hmem.2).le (hinst.capacity_nonneg k ht))
        ((hu _).1 (p, s))
    · exact le_rfl
    · exact le_rfl
  · rw [staffingFromUtilization_apply]
    split_ifs with ht hmem
    · rw [inst.mem_capableResources_iff] at hnot
      exact absurd hmem (not_and_or.mpr hnot)
    · rfl
    · rfl
  · let tIdx : Fin inst.horizon := ⟨t - 1,
      (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
        (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩
    have hterm : ∀ (p : Fin inst.numProjects) (s : Fin inst.numSkills), s ∈ inst.skillSet k →
        (1 / inst.efficiency s k) * staffingFromUtilization inst u p t s k ≤
          inst.capacity k t * u (tIdx, k) (p, s) := fun p s hsk ↦ by
      rw [staffingFromUtilization_apply]
      split_ifs with hmem
      · have heff : inst.efficiency s k ≠ 0 := (hinst.efficiency_pos hsk).ne'
        have heq : (1 / inst.efficiency s k) *
            (inst.efficiency s k * inst.capacity k t * u (tIdx, k) (p, s)) =
            inst.capacity k t * u (tIdx, k) (p, s) := by
          field_simp [heff]
        exact heq.le
      · rw [mul_zero]
        exact mul_nonneg (hinst.capacity_nonneg k ht) ((hu (tIdx, k)).1 (p, s))
    have hsum1 : (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
        (1 / inst.efficiency s k) * staffingFromUtilization inst u p t s k) ≤
        ∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
          inst.capacity k t * u (tIdx, k) (p, s) :=
      Finset.sum_le_sum fun p _hp ↦ Finset.sum_le_sum fun s hs ↦ hterm p s hs
    have hsum2 : (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
        inst.capacity k t * u (tIdx, k) (p, s)) ≤
        ∑ p : Fin inst.numProjects, ∑ s : Fin inst.numSkills,
          inst.capacity k t * u (tIdx, k) (p, s) :=
      Finset.sum_le_sum fun p _hp ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ (inst.skillSet k))
        fun s _hs _hnot ↦ mul_nonneg (hinst.capacity_nonneg k ht) ((hu (tIdx, k)).1 (p, s))
    have hsum3 : (∑ p : Fin inst.numProjects, ∑ s : Fin inst.numSkills,
        inst.capacity k t * u (tIdx, k) (p, s)) = inst.capacity k t := by
      rw [← Fintype.sum_prod_type', ← Finset.mul_sum, (hu (tIdx, k)).2, mul_one]
    exact (hsum1.trans hsum2).trans_eq hsum3

/-- Round-trip identity `staffingFromUtilization inst (utilizationFromStaffing inst x) = x` on
any feasible staffing `x` under positive period capacities. -/
theorem staffingFromUtilization_utilizationFromStaffing {inst : ProjectSchedulingInstance}
    (hinst : inst.IsWellFormedInstance)
    (hcap : ∀ k t, t ∈ Finset.Icc 1 inst.horizon → 0 < inst.capacity k t)
    {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x) :
    staffingFromUtilization inst (utilizationFromStaffing inst x) = x := by
  ext p t s k
  rw [staffingFromUtilization_apply]
  split_ifs with ht hmem
  · rw [utilizationFromStaffing_apply]
    have hsub : (t - 1) + 1 = t := Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1
    have heff : inst.efficiency s k ≠ 0 := (hinst.efficiency_pos hmem.2).ne'
    have hca : inst.capacity k t ≠ 0 := (hcap k t ht).ne'
    dsimp only
    rw [hsub]
    field_simp [heff, hca]
  · have hnot : t ∉ inst.projectHorizon p ∨ k ∉ inst.capableResources s := by
      rw [inst.mem_capableResources_iff]
      exact not_and_or.mp hmem
    exact (hx.eq_zero_of_notMem p t s k hnot).symm
  · have hnot : t ∉ inst.projectHorizon p := fun htp ↦
      ht (inst.projectHorizon_subset_horizon hinst p htp)
    exact (hx.eq_zero_of_notMem p t s k (Or.inl hnot)).symm

/-- Reformulated staffing subproblem objective `Θ_z(u)` in utilization variables `u`. -/
noncomputable def simplexStaffingObj {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) : ℝ :=
  ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
    inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
      (∑ k ∈ inst.capableResources s,
        if ht : t ∈ Finset.Icc 1 inst.horizon then
          inst.efficiency s k * inst.capacity k t *
            u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
              (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
        else 0)

/-- Definitional unfolding of `simplexStaffingObj`. -/
lemma simplexStaffingObj_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst) :
    simplexStaffingObj inst μ demand z = fun u ↦
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
          (∑ k ∈ inst.capableResources s,
            if ht : t ∈ Finset.Icc 1 inst.horizon then
              inst.efficiency s k * inst.capacity k t *
                u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                  (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
            else 0) := rfl

/-- Evaluation formula for `simplexStaffingObj`. -/
@[simp, grind =]
lemma simplexStaffingObj_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω)
    (demand : Ω → DemandArray inst) (z : ScheduleVec inst) (u : UtilizationVec inst) :
    simplexStaffingObj inst μ demand z u =
      ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
          (∑ k ∈ inst.capableResources s,
            if ht : t ∈ Finset.Icc 1 inst.horizon then
              inst.efficiency s k * inst.capacity k t *
                u ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
                  (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
            else 0) := rfl

/-- Exact equivalence between `simplexStaffingObj inst μ demand z u` and
`expectedExternalCost inst μ demand z (staffingFromUtilization inst u)`. -/
theorem simplexStaffingObj_eq_expectedExternalCost {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) [IsFiniteMeasure μ]
    (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) (u : UtilizationVec inst) :
    simplexStaffingObj inst μ demand z u =
      expectedExternalCost inst μ demand z (staffingFromUtilization inst u) := by
  rw [simplexStaffingObj_apply, expectedExternalCost_eq_periodRecourse inst μ demand hint z]
  refine Finset.sum_congr rfl fun p _hp ↦ Finset.sum_congr rfl fun t htp ↦
    Finset.sum_congr rfl fun s _hs ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [inst.mem_capableResources_iff] at hk
  rw [staffingFromUtilization_apply]
  split_ifs with ht hmem
  · rfl
  · exact absurd ⟨htp, hk⟩ hmem
  · rfl

/-- Convexity of `simplexStaffingObj inst μ demand z` on `Set.univ` under well-formed instance
parameters and integrable demands. -/
theorem convexOn_simplexStaffingObj {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst) :
    ConvexOn ℝ Set.univ (simplexStaffingObj inst μ demand z) := by
  have hlin : ∀ (a b : ℝ) (u₁ u₂ : UtilizationVec inst),
      staffingFromUtilization inst (a • u₁ + b • u₂) =
        a • staffingFromUtilization inst u₁ + b • staffingFromUtilization inst u₂ := by
    intro a b u₁ u₂
    ext p t s k
    simp only [staffingFromUtilization_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  refine ⟨convex_univ, fun u₁ _hu₁ u₂ _hu₂ a b ha hb hab ↦ ?_⟩
  rw [simplexStaffingObj_eq_expectedExternalCost inst μ demand hint z,
    simplexStaffingObj_eq_expectedExternalCost inst μ demand hint z,
    simplexStaffingObj_eq_expectedExternalCost inst μ demand hint z, hlin]
  exact (convexOn_expectedExternalCost_staffing hinst μ demand hint z).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Monotonicity of `scenarioExternalCost` with respect to staffing allocations: increasing internal
staffing `x₁ ≤ x₂` cannot increase external recourse costs. -/
theorem scenarioExternalCost_antitone_staffing {inst : ProjectSchedulingInstance}
    (hinst : inst.IsWellFormedInstance) (d : DemandArray inst) (z : ScheduleVec inst)
    {x₁ x₂ : StaffingVec inst} (hle : ∀ p t s k, x₁ p t s k ≤ x₂ p t s k) :
    scenarioExternalCost inst d z x₂ ≤ scenarioExternalCost inst d z x₁ := by
  rw [scenarioExternalCost_def, scenarioExternalCost_def]
  refine Finset.sum_le_sum fun p _hp ↦ Finset.sum_le_sum fun t _ht ↦
    Finset.sum_le_sum fun s _hs ↦ mul_le_mul_of_nonneg_left ?_ (hinst.externalCost_nonneg s)
  rw [ProbabilityTheory.callPayoff_apply, ProbabilityTheory.callPayoff_apply]
  exact max_le_max_right 0 (sub_le_sub_left (Finset.sum_le_sum fun k _hk ↦ hle p t s k) _)

/-- Monotonicity of `expectedExternalCost` with respect to staffing allocations. -/
theorem expectedExternalCost_antitone_staffing {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst)
    {x₁ x₂ : StaffingVec inst} (hle : ∀ p t s k, x₁ p t s k ≤ x₂ p t s k) :
    expectedExternalCost inst μ demand z x₂ ≤ expectedExternalCost inst μ demand z x₁ := by
  rw [expectedExternalCost_def, expectedExternalCost_def]
  exact integral_mono (integrable_scenarioExternalCost inst μ demand hint z x₂)
    (integrable_scenarioExternalCost inst μ demand hint z x₁)
    fun ω ↦ scenarioExternalCost_antitone_staffing hinst (demand ω) z hle

/-- Active-constraint capacity saturation theorem: given any feasible staffing `x`, if every
resource owns at least one skill and every horizon period belongs to at least one project's active
window, there exists a feasible staffing `xSat ≥ x` that saturates every period capacity constraint
with equality and achieves at most the same scenario recourse cost. -/
theorem exists_saturated_staffing_of_isFeasibleStaffing {inst : ProjectSchedulingInstance}
    (hinst : inst.IsWellFormedInstance)
    (hskill : ∀ k, (inst.skillSet k).Nonempty)
    (hproj : ∀ t ∈ Finset.Icc 1 inst.horizon, ∃ p, t ∈ inst.projectHorizon p)
    (z : ScheduleVec inst) {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x) :
    ∃ xSat : StaffingVec inst,
      inst.IsFeasibleStaffing xSat ∧
      (∀ p t s k, x p t s k ≤ xSat p t s k) ∧
      (∀ k t, t ∈ Finset.Icc 1 inst.horizon →
        (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
          (1 / inst.efficiency s k) * xSat p t s k) = inst.capacity k t) ∧
      (∀ d, scenarioExternalCost inst d z xSat ≤ scenarioExternalCost inst d z x) := by
  classical
  let s0 : Fin inst.numResources → Fin inst.numSkills := fun k ↦ (hskill k).choose
  have hs0 : ∀ k, s0 k ∈ inst.skillSet k := fun k ↦ (hskill k).choose_spec
  let slack : Fin inst.numResources → ℕ → ℝ := fun k t ↦
    inst.capacity k t - ∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
      (1 / inst.efficiency s k) * x p t s k
  have hslack : ∀ k t, t ∈ Finset.Icc 1 inst.horizon → 0 ≤ slack k t := fun k t ht ↦
    sub_nonneg.mpr (hx.capacity_le k ht)
  let xSat : StaffingVec inst := fun p t s k ↦
    if ht : t ∈ Finset.Icc 1 inst.horizon then
      if p = (hproj t ht).choose ∧ s = s0 k then
        x p t s k + inst.efficiency s k * slack k t
      else x p t s k
    else x p t s k
  have hle : ∀ p t s k, x p t s k ≤ xSat p t s k := fun p t s k ↦ by
    dsimp only [xSat]
    split_ifs with ht hps
    · exact le_add_of_nonneg_right
        (mul_nonneg (hinst.efficiency_pos (hps.2 ▸ hs0 k)).le (hslack k t ht))
    · exact le_rfl
    · exact le_rfl
  have hsat : ∀ k t, t ∈ Finset.Icc 1 inst.horizon →
      (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
        (1 / inst.efficiency s k) * xSat p t s k) = inst.capacity k t := by
    intro k t ht
    let p0 : Fin inst.numProjects := (hproj t ht).choose
    have hterm : ∀ (p : Fin inst.numProjects) (s : Fin inst.numSkills),
        (1 / inst.efficiency s k) * xSat p t s k =
          (1 / inst.efficiency s k) * x p t s k +
            if p = p0 ∧ s = s0 k then slack k t else 0 := fun p s ↦ by
      dsimp only [xSat]
      split_ifs with hps
      · have heff : inst.efficiency s k ≠ 0 := (hinst.efficiency_pos (hps.2 ▸ hs0 k)).ne'
        field_simp [heff]
      · rw [add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hslack_sum : (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
        if p = p0 ∧ s = s0 k then slack k t else 0) = slack k t := by
      rw [Finset.sum_eq_single p0]
      · rw [Finset.sum_eq_single (s0 k)]
        · simp
        · intro s _hs hne
          simp [hne]
        · intro hnot
          exact absurd (hs0 k) hnot
      · intro p _hp hne
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ p0) hnot
    rw [hslack_sum]
    dsimp only [slack]
    ring
  have hfeas : inst.IsFeasibleStaffing xSat := by
    refine ⟨fun p t s k ↦ (hx.nonneg p t s k).trans (hle p t s k), fun p t s k hnot ↦ ?_,
      fun k t ht ↦ (hsat k t ht).le⟩
    have hx0 : x p t s k = 0 := hx.eq_zero_of_notMem p t s k hnot
    dsimp only [xSat]
    split_ifs with ht hps
    · exfalso
      rw [inst.mem_capableResources_iff] at hnot
      have htp : t ∈ inst.projectHorizon p := hps.1 ▸ (hproj t ht).choose_spec
      have hsk : s ∈ inst.skillSet k := hps.2 ▸ hs0 k
      rcases hnot with h1 | h2
      · exact h1 htp
      · exact h2 hsk
    · exact hx0
    · exact hx0
  exact ⟨xSat, hfeas, hle, hsat, fun d ↦ scenarioExternalCost_antitone_staffing hinst d z hle⟩

/-- Any saturated feasible staffing `x` maps under `utilizationFromStaffing inst` into
`StaffingSimplexSet inst` whenever period capacities are strictly positive. -/
theorem utilizationFromStaffing_mem_staffingSimplexSet_of_saturated
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hcap : ∀ k t, t ∈ Finset.Icc 1 inst.horizon → 0 < inst.capacity k t)
    {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x)
    (hsat : ∀ k t, t ∈ Finset.Icc 1 inst.horizon →
      (∑ p : Fin inst.numProjects, ∑ s ∈ inst.skillSet k,
        (1 / inst.efficiency s k) * x p t s k) = inst.capacity k t) :
    utilizationFromStaffing inst x ∈ StaffingSimplexSet inst := by
  rw [mem_staffingSimplexSet_iff]
  rintro ⟨tIdx, k⟩
  let t : ℕ := tIdx.val + 1
  have ht : t ∈ Finset.Icc 1 inst.horizon :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos tIdx.val, tIdx.isLt⟩
  refine ⟨fun ⟨p, s⟩ ↦ ?_, ?_⟩
  · rw [utilizationFromStaffing_apply]
    have hnonneg_eff : 0 ≤ inst.efficiency s k := by
      by_cases hsk : s ∈ inst.skillSet k
      · exact (hinst.efficiency_pos hsk).le
      · exact (hinst.efficiency_eq_zero hsk).ge
    exact div_nonneg (hx.nonneg p t s k) (mul_nonneg hnonneg_eff (hcap k t ht).le)
  · rw [Fintype.sum_prod_type]
    simp_rw [utilizationFromStaffing_apply]
    have hinner : ∀ p : Fin inst.numProjects,
        (∑ s : Fin inst.numSkills, x p t s k / (inst.efficiency s k * inst.capacity k t)) =
          (∑ s ∈ inst.skillSet k, (1 / inst.efficiency s k) * x p t s k) /
            inst.capacity k t := by
      intro p
      rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ (inst.skillSet k))]
      · refine Finset.sum_congr rfl fun s _hs ↦ ?_
        ring
      · intro s _hs hnot
        have hx0 : x p t s k = 0 :=
          hx.eq_zero_of_notMem p t s k (Or.inr (by rwa [inst.mem_capableResources_iff]))
        rw [hx0, zero_div]
    rw [Finset.sum_congr rfl fun p _hp ↦ hinner p, ← Finset.sum_div, hsat k t ht,
      div_self (hcap k t ht).ne']

/-- Reduction of the staffing subproblem to `StaffingSimplexSet inst`: for every feasible
staffing `x` on a well-formed instance with `0 < numProjects` and `0 < numSkills`, there exists
`u ∈ StaffingSimplexSet inst` with
`simplexStaffingObj inst μ demand z u ≤ expectedExternalCost inst μ demand z x`. -/
theorem exists_simplexUtilization_le_expectedExternalCost {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ)
    (z : ScheduleVec inst) {x : StaffingVec inst} (hx : inst.IsFeasibleStaffing x) :
    ∃ u ∈ StaffingSimplexSet inst,
      simplexStaffingObj inst μ demand z u ≤ expectedExternalCost inst μ demand z x := by
  let σ₀ : ProjectSkillIdx inst := (⟨0, hproj⟩, ⟨0, hskill⟩)
  let w : TimeResourceIdx inst → ProjectSkillIdx inst → ℝ := fun ν σ ↦
    if 0 < inst.capacity ν.2 (ν.1.val + 1) then
      if ν.1.val + 1 ∈ inst.projectHorizon σ.1 ∧ σ.2 ∈ inst.skillSet ν.2 then
        x σ.1 (ν.1.val + 1) σ.2 ν.2 /
          (inst.efficiency σ.2 ν.2 * inst.capacity ν.2 (ν.1.val + 1))
      else 0
    else 0
  have hw_nn : ∀ ν σ, 0 ≤ w ν σ := fun ν σ ↦ by
    dsimp only [w]
    split_ifs with hcap hmem
    · exact div_nonneg (hx.nonneg _ _ _ _)
        (mul_pos (hinst.efficiency_pos hmem.2) hcap).le
    · exact le_rfl
    · exact le_rfl
  have hw_sum : ∀ ν, ∑ σ : ProjectSkillIdx inst, w ν σ ≤ 1 := fun ν ↦ by
    have ht : ν.1.val + 1 ∈ Finset.Icc 1 inst.horizon :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ν.1.isLt⟩
    by_cases hcap : 0 < inst.capacity ν.2 (ν.1.val + 1)
    · rw [Fintype.sum_prod_type]
      have hrow : ∀ p : Fin inst.numProjects,
          (∑ s : Fin inst.numSkills, w ν (p, s)) =
            (∑ s ∈ inst.skillSet ν.2,
              1 / inst.efficiency s ν.2 * x p (ν.1.val + 1) s ν.2) /
              inst.capacity ν.2 (ν.1.val + 1) := fun p ↦ by
        rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ (inst.skillSet ν.2))]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          dsimp only [w]
          rw [ite_eq_left hcap]
          by_cases hp : ν.1.val + 1 ∈ inst.projectHorizon p
          · rw [ite_eq_left ⟨hp, hs⟩]
            ring
          · have hx0 := hx.2.1 p (ν.1.val + 1) s ν.2 (Or.inl hp)
            rw [ite_eq_right (fun hm ↦ hp hm.1), hx0]
            ring
        · intro s _ hsnot
          dsimp only [w]
          rw [ite_eq_left hcap, ite_eq_right (fun hm ↦ hsnot hm.2)]
      simp_rw [hrow, ← Finset.sum_div]
      exact (div_le_one hcap).mpr (hx.2.2 ν.2 (ν.1.val + 1) ht)
    · have h0 : ∀ σ, w ν σ = 0 := fun σ ↦ by dsimp only [w]; exact ite_eq_right hcap
      simp [h0]
  let u : UtilizationVec inst := fun ν σ ↦
    w ν σ + if σ = σ₀ then 1 - ∑ σ' : ProjectSkillIdx inst, w ν σ' else 0
  have hu : u ∈ StaffingSimplexSet inst := by
    rw [mem_staffingSimplexSet_iff]
    intro ν
    refine ⟨fun σ ↦ ?_, ?_⟩
    · dsimp only [u]
      split_ifs
      · exact add_nonneg (hw_nn ν σ) (sub_nonneg.mpr (hw_sum ν))
      · linarith [hw_nn ν σ]
    · simp only [u, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  have hx_le : ∀ p t s k, x p t s k ≤ staffingFromUtilization inst u p t s k := by
    intro p t s k
    rw [staffingFromUtilization_apply]
    split_ifs with ht hmem
    · let ν : TimeResourceIdx inst := ⟨⟨t - 1,
        (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
          (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩
      have ht_eq : ν.1.val + 1 = t := Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1
      by_cases hcap : 0 < inst.capacity k t
      · have hw_le_u : w ν (p, s) ≤ u ν (p, s) := by
          dsimp only [u]
          split_ifs
          · linarith [hw_sum ν]
          · linarith
        have hw_eq : w ν (p, s) = x p t s k / (inst.efficiency s k * inst.capacity k t) := by
          dsimp only [w]
          have hcap' : 0 < inst.capacity ν.2 (ν.1.val + 1) := by simpa [ν, ht_eq] using hcap
          have hmem' : ν.1.val + 1 ∈ inst.projectHorizon p ∧ s ∈ inst.skillSet ν.2 := by
            simpa [ν, ht_eq] using hmem
          rw [ite_eq_left hcap', ite_eq_left hmem']
          simp only [ν, ht_eq]
        have hpos : 0 < inst.efficiency s k * inst.capacity k t :=
          mul_pos (hinst.efficiency_pos hmem.2) hcap
        have hmul := mul_le_mul_of_nonneg_left hw_le_u hpos.le
        rw [hw_eq, mul_div_cancel₀ _ hpos.ne'] at hmul
        exact hmul
      · have hcap0 : inst.capacity k t = 0 :=
          le_antisymm (not_lt.mp hcap) (hinst.capacity_nonneg k ht)
        have hsum_le := hx.2.2 k t ht
        rw [hcap0] at hsum_le
        have hrow_nn : ∀ p' : Fin inst.numProjects,
            0 ≤ ∑ s' ∈ inst.skillSet k, 1 / inst.efficiency s' k * x p' t s' k := fun p' ↦
          Finset.sum_nonneg fun s' hs' ↦
            mul_nonneg (div_nonneg zero_le_one (hinst.efficiency_pos hs').le)
              (hx.1 p' t s' k)
        have hp_le : ∑ s' ∈ inst.skillSet k, 1 / inst.efficiency s' k * x p t s' k ≤ 0 :=
          (Finset.single_le_sum (fun p' _ ↦ hrow_nn p') (Finset.mem_univ p)).trans hsum_le
        have hs_le : 1 / inst.efficiency s k * x p t s k ≤ 0 :=
          (Finset.single_le_sum
            (fun s' hs' ↦ mul_nonneg (div_nonneg zero_le_one (hinst.efficiency_pos hs').le)
              (hx.1 p t s' k)) hmem.2).trans hp_le
        have heff_inv_pos : 0 < 1 / inst.efficiency s k :=
          one_div_pos.mpr (hinst.efficiency_pos hmem.2)
        have hx0 : x p t s k ≤ 0 := nonpos_of_mul_nonpos_right hs_le heff_inv_pos
        rw [hcap0, mul_zero, zero_mul]
        exact hx0
    · have hor : t ∉ inst.projectHorizon p ∨ k ∉ inst.capableResources s := by
        rw [inst.mem_capableResources_iff]
        tauto
      exact (hx.2.1 p t s k hor).le
    · have hor : t ∉ inst.projectHorizon p ∨ k ∉ inst.capableResources s :=
        Or.inl fun hm ↦ ht (inst.projectHorizon_subset_horizon hinst p hm)
      exact (hx.2.1 p t s k hor).le
  refine ⟨u, hu, ?_⟩
  rw [simplexStaffingObj_eq_expectedExternalCost inst μ demand hint z u]
  exact expectedExternalCost_antitone_staffing hinst μ demand hint z hx_le

/-- Exact optimal-value equivalence between the product-simplex staffing problem
`inf_{u ∈ StaffingSimplexSet inst} Θ_z(u)` and the original staffing subproblem
`inf_{x : IsFeasibleStaffing x} g(z, x)`. -/
theorem sInf_simplexStaffingObj_eq_sInf_expectedExternalCost {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (hproj : 0 < inst.numProjects) (hskill : 0 < inst.numSkills)
    (μ : Measure Ω) [IsFiniteMeasure μ] (demand : Ω → DemandArray inst)
    (hint : ∀ p s q, Integrable (fun ω ↦ demand ω p s q) μ) (z : ScheduleVec inst) :
    sInf (simplexStaffingObj inst μ demand z '' StaffingSimplexSet inst) =
      sInf (expectedExternalCost inst μ demand z '' {x | inst.IsFeasibleStaffing x}) := by
  have hx_ne : ({x : StaffingVec inst | inst.IsFeasibleStaffing x}).Nonempty :=
    ⟨fun _ _ _ _ ↦ 0, isFeasibleStaffing_zero hinst⟩
  obtain ⟨u₀, hu₀, _⟩ := exists_simplexUtilization_le_expectedExternalCost
    hinst hproj hskill μ demand hint z (isFeasibleStaffing_zero hinst)
  have hu_ne : (StaffingSimplexSet inst).Nonempty := ⟨u₀, hu₀⟩
  have hx_bdd : BddBelow
      (expectedExternalCost inst μ demand z '' {x | inst.IsFeasibleStaffing x}) :=
    ⟨0, by rintro _ ⟨x, _, rfl⟩; exact expectedExternalCost_nonneg hinst μ demand z x⟩
  have hu_bdd : BddBelow (simplexStaffingObj inst μ demand z '' StaffingSimplexSet inst) :=
    ⟨0, by
      rintro _ ⟨u, _, rfl⟩
      rw [simplexStaffingObj_eq_expectedExternalCost inst μ demand hint z u]
      exact expectedExternalCost_nonneg hinst μ demand z _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hx_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hle⟩ := exists_simplexUtilization_le_expectedExternalCost
      hinst hproj hskill μ demand hint z hx
    exact (csInf_le hu_bdd ⟨u, hu, rfl⟩).trans hle
  · refine le_csInf (hu_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [simplexStaffingObj_eq_expectedExternalCost inst μ demand hint z u]
    exact csInf_le hx_bdd ⟨staffingFromUtilization inst u,
      isFeasibleStaffing_staffingFromUtilization hinst hu, rfl⟩

/-- Every standard unit basis vector `Pi.single σ₀ 1` lies in the standard simplex on
`ProjectSkillIdx inst`. -/
theorem pi_single_mem_stdSimplex (inst : ProjectSchedulingInstance) (σ₀ : ProjectSkillIdx inst) :
    (Pi.single σ₀ (1 : ℝ) : ProjectSkillIdx inst → ℝ) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun σ ↦ ?_, by simp⟩
  rcases eq_or_ne σ σ₀ with rfl | hne <;> simp [*]

/-- Single-column standard-simplex linear minimization: if `σStar` minimizes
`c : ProjectSkillIdx inst → ℝ`, then `Pi.single σStar 1` achieves the minimum value `c σStar`
over the standard simplex. -/
theorem linearization_subproblem_attained (inst : ProjectSchedulingInstance)
    (c : ProjectSkillIdx inst → ℝ) (σStar : ProjectSkillIdx inst)
    (hmin : ∀ σ, c σStar ≤ c σ) :
    (∑ σ : ProjectSkillIdx inst, c σ * (Pi.single σStar (1 : ℝ) : ProjectSkillIdx inst → ℝ) σ =
        c σStar) ∧
      ∀ rν ∈ (Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights),
        c σStar ≤ ∑ σ : ProjectSkillIdx inst, c σ * rν σ := by
  refine ⟨?_, fun rν hrν ↦ ?_⟩
  · rw [Finset.sum_eq_single σStar]
    · simp
    · intro σ _hσ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ σStar) hnot
  · obtain ⟨hr0, hr1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hrν
    calc c σStar = c σStar * ∑ σ, rν σ := by rw [hr1, mul_one]
      _ = ∑ σ, c σStar * rν σ := Finset.mul_sum _ _ _
      _ ≤ ∑ σ, c σ * rν σ :=
        Finset.sum_le_sum fun σ _hσ ↦ mul_le_mul_of_nonneg_right (hmin σ) (hr0 σ)

/-- Product-simplex linearization decomposition: the linear minimization over
`StaffingSimplexSet inst` attains its minimum at the product of unit basis vectors
`fun ν ↦ Pi.single (σStar ν) 1` and decomposes into `|T| * |K|` independent standard-simplex
minimizations. -/
theorem linearization_sum_eq_sum_min (inst : ProjectSchedulingInstance)
    (grad : TimeResourceIdx inst → ProjectSkillIdx inst → ℝ)
    (σStar : TimeResourceIdx inst → ProjectSkillIdx inst)
    (hmin : ∀ ν σ, grad ν (σStar ν) ≤ grad ν σ) :
    let rStar : UtilizationVec inst := fun ν ↦ Pi.single (σStar ν) (1 : ℝ)
    rStar ∈ StaffingSimplexSet inst ∧
      (∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst, grad ν σ * rStar ν σ =
        ∑ ν : TimeResourceIdx inst, grad ν (σStar ν)) ∧
      (∀ r ∈ StaffingSimplexSet inst,
        ∑ ν : TimeResourceIdx inst, grad ν (σStar ν) ≤
          ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst, grad ν σ * r ν σ) ∧
      ((⨅ r : StaffingSimplexSet inst,
          ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst, grad ν σ * r.1 ν σ) =
        ∑ ν : TimeResourceIdx inst,
          ⨅ rν : (Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights),
            ∑ σ : ProjectSkillIdx inst, grad ν σ * rν.1 σ) := by
  intro rStar
  have hrStar : rStar ∈ StaffingSimplexSet inst := by
    rw [staffingSimplexSet_def, Set.mem_pi]
    intro ν _hν
    exact pi_single_mem_stdSimplex inst (σStar ν)
  have hval : (∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst,
      grad ν σ * rStar ν σ) = ∑ ν : TimeResourceIdx inst, grad ν (σStar ν) :=
    Finset.sum_congr rfl fun ν _hν ↦
      (linearization_subproblem_attained inst (grad ν) (σStar ν) (hmin ν)).1
  have hbound : ∀ r ∈ StaffingSimplexSet inst,
      ∑ ν : TimeResourceIdx inst, grad ν (σStar ν) ≤
        ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst, grad ν σ * r ν σ := by
    intro r hr
    rw [staffingSimplexSet_def, Set.mem_pi] at hr
    exact Finset.sum_le_sum fun ν _hν ↦
      (linearization_subproblem_attained inst (grad ν) (σStar ν) (hmin ν)).2
        (r ν) (hr ν (Set.mem_univ ν))
  refine ⟨hrStar, hval, hbound, ?_⟩
  have hne_global : Nonempty (StaffingSimplexSet inst) := ⟨⟨rStar, hrStar⟩⟩
  have hbdd_global : BddBelow (Set.range fun r : StaffingSimplexSet inst ↦
      ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst, grad ν σ * r.1 ν σ) :=
    ⟨∑ ν : TimeResourceIdx inst, grad ν (σStar ν),
      Set.forall_mem_range.mpr fun r ↦ hbound r.1 r.2⟩
  have hlhs : (⨅ r : StaffingSimplexSet inst,
      ∑ ν : TimeResourceIdx inst, ∑ σ : ProjectSkillIdx inst, grad ν σ * r.1 ν σ) =
      ∑ ν : TimeResourceIdx inst, grad ν (σStar ν) := by
    refine le_antisymm ?_ (le_ciInf fun r ↦ hbound r.1 r.2)
    simpa only [hval] using ciInf_le hbdd_global ⟨rStar, hrStar⟩
  have hrhs : (∑ ν : TimeResourceIdx inst,
      ⨅ rν : (Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights),
        ∑ σ : ProjectSkillIdx inst, grad ν σ * rν.1 σ) =
      ∑ ν : TimeResourceIdx inst, grad ν (σStar ν) := by
    refine Finset.sum_congr rfl fun ν _hν ↦ ?_
    have hsub := linearization_subproblem_attained inst (grad ν) (σStar ν) (hmin ν)
    have hne_ν : Nonempty
        (Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights) :=
      ⟨⟨Pi.single (σStar ν) (1 : ℝ), pi_single_mem_stdSimplex inst (σStar ν)⟩⟩
    have hbdd_ν : BddBelow (Set.range fun rν :
        (Set.range fun s : Convexity.StdSimplex ℝ (ProjectSkillIdx inst) ↦ ⇑s.weights) ↦
          ∑ σ : ProjectSkillIdx inst, grad ν σ * rν.1 σ) :=
      ⟨grad ν (σStar ν), Set.forall_mem_range.mpr fun rν ↦ hsub.2 rν.1 rν.2⟩
    refine le_antisymm ?_ (le_ciInf fun rν ↦ hsub.2 rν.1 rν.2)
    simpa only [hsub.1] using ciInf_le hbdd_ν
      ⟨Pi.single (σStar ν) (1 : ℝ), pi_single_mem_stdSimplex inst (σStar ν)⟩
  exact hlhs.trans hrhs.symm

/-- Partial derivative of `simplexStaffingObj inst μ demand z` with respect to utilization
coordinate `u_{(t, k₀), (p₀, s₀)}` when `t + 1 ∈ [ES_{p₀}, LF_{p₀}]`, `s₀ ∈ S_{k₀}`, and the
scheduled demand `D'_{p₀, s₀, t + 1}` has Lebesgue probability density `h`:
`∂Θ_z(u) / ∂u_{p₀, t + 1, s₀, k₀} = c_{s₀}^e η_{s₀ k₀} a_{k₀, t + 1} (H_{p₀, s₀, t + 1}(ζ) - 1)`. -/
theorem hasDerivAt_simplexStaffingObj_coord {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (hinst : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (z : ScheduleVec inst)
    (u : UtilizationVec inst) (ν₀ : TimeResourceIdx inst) (σ₀ : ProjectSkillIdx inst)
    (htp : ν₀.1.val + 1 ∈ inst.projectHorizon σ₀.1) (hsk : σ₀.2 ∈ inst.skillSet ν₀.2)
    (h : ℝ → ℝ)
    (hdens : μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 (ν₀.1.val + 1)) =
      volume.withDensity (fun θ ↦ ENNReal.ofReal (h θ)))
    (hh_nonneg : ∀ θ, 0 ≤ h θ) (hh_int : Integrable h)
    (hhθ_int : Integrable (fun θ ↦ θ * h θ)) (hh_one : ∫ θ, h θ = 1) :
    let t₀ : ℕ := ν₀.1.val + 1
    let ζ₀ : ℝ := ∑ k ∈ inst.capableResources σ₀.2,
      inst.efficiency σ₀.2 k * inst.capacity k t₀ * u ⟨ν₀.1, k⟩ σ₀
    HasDerivAt
      (fun τ : ℝ ↦ simplexStaffingObj inst μ demand z
        (Function.update u ν₀ (Function.update (u ν₀) σ₀ τ)))
      (inst.externalCost σ₀.2 * inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀ *
        (ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀)) ζ₀ - 1))
      (u ν₀ σ₀) := by
  classical
  intro t₀ ζ₀
  let uAt : ℝ → UtilizationVec inst := fun τ ↦
    Function.update u ν₀ (Function.update (u ν₀) σ₀ τ)
  let capAt : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ → ℝ := fun p t s τ ↦
    ∑ k ∈ inst.capableResources s,
      if ht : t ∈ Finset.Icc 1 inst.horizon then
        inst.efficiency s k * inst.capacity k t *
          uAt τ ⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ (p, s)
      else 0
  let term : Fin inst.numProjects → ℕ → Fin inst.numSkills → ℝ → ℝ := fun p t s τ ↦
    inst.externalCost s * periodRecourse μ (scheduledPeriodDemand inst demand z p s t)
      (capAt p t s τ)
  have hcap_const : ∀ (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills),
      ¬ (p = σ₀.1 ∧ t = t₀ ∧ s = σ₀.2) → ∀ τ, capAt p t s τ = capAt p t s (u ν₀ σ₀) := by
    intro p t s hne τ
    refine Finset.sum_congr rfl fun k _hk ↦ ?_
    split_ifs with ht
    · let tIdx : Fin inst.horizon := ⟨t - 1,
        (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
          (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩
      by_cases hν : (tIdx, k) = ν₀
      · have hp_s : (p, s) ≠ σ₀ := by
          intro heq
          apply hne
          have ht_eq : t = t₀ := by
            have hv := congrArg (fun ν : TimeResourceIdx inst ↦ ν.1.val) hν
            dsimp only [tIdx, t₀] at hv ⊢
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            omega
          exact ⟨congrArg Prod.fst heq, ht_eq, congrArg Prod.snd heq⟩
        have hidx_eq : (⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ : TimeResourceIdx inst) = ν₀ :=
          hν
        rw [hidx_eq]
        dsimp only [uAt]
        simp only [Function.update_self, Function.update_of_ne hp_s]
      · have hidx_ne : (⟨⟨t - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht).2)⟩, k⟩ : TimeResourceIdx inst) ≠ ν₀ :=
          hν
        dsimp only [uAt]
        rw [Function.update_of_ne hidx_ne, Function.update_of_ne hidx_ne]
    · rfl
  have hterm_deriv : ∀ (p : Fin inst.numProjects) (t : ℕ) (s : Fin inst.numSkills),
      HasDerivAt (term p t s)
        (if p = σ₀.1 ∧ t = t₀ ∧ s = σ₀.2 then
          inst.externalCost σ₀.2 * inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀ *
            (ProbabilityTheory.cdf
              (μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀)) ζ₀ - 1)
        else 0) (u ν₀ σ₀) := by
    intro p t s
    by_cases heq : p = σ₀.1 ∧ t = t₀ ∧ s = σ₀.2
    · rcases heq with ⟨rfl, rfl, rfl⟩
      have ht₀ : t₀ ∈ Finset.Icc 1 inst.horizon :=
        inst.projectHorizon_subset_horizon hinst σ₀.1 htp
      have hk₀ : ν₀.2 ∈ inst.capableResources σ₀.2 :=
        (inst.mem_capableResources_iff σ₀.2 ν₀.2).mpr hsk
      let base : ℝ := ∑ k ∈ (inst.capableResources σ₀.2).erase ν₀.2,
        inst.efficiency σ₀.2 k * inst.capacity k t₀ * u ⟨ν₀.1, k⟩ σ₀
      have hidx_fn : ∀ k : Fin inst.numResources,
          (⟨⟨t₀ - 1, (Nat.sub_lt_iff_lt_add (Finset.mem_Icc.mp ht₀).1).mpr
            (Nat.lt_add_one_of_le (Finset.mem_Icc.mp ht₀).2)⟩, k⟩ :
            TimeResourceIdx inst) = ⟨ν₀.1, k⟩ := fun k ↦ by
        ext <;> simp [t₀]
      have hcap_eq : ∀ τ, capAt σ₀.1 t₀ σ₀.2 τ =
          base + (inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀) * τ := by
        intro τ
        dsimp only [capAt]
        rw [← Finset.add_sum_erase _ _ hk₀]
        split_ifs
        have hself : uAt τ ν₀ σ₀ = τ := by simp [uAt]
        rw [hidx_fn ν₀.2, Prod.mk.eta, hself, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_ne : k ≠ ν₀.2 := Finset.ne_of_mem_erase hk
        have hν_ne : (⟨ν₀.1, k⟩ : TimeResourceIdx inst) ≠ ν₀ := fun h ↦
          hk_ne (congrArg Prod.snd h)
        rw [hidx_fn k]
        simp [uAt, Function.update_of_ne hν_ne]
      have hbase_eq : base + (inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀) * (u ν₀ σ₀) =
          ζ₀ := by
        rw [← hcap_eq (u ν₀ σ₀)]
        dsimp only [capAt, ζ₀]
        refine Finset.sum_congr rfl fun k _hk ↦ ?_
        split_ifs
        have hu_self : uAt (u ν₀ σ₀) ⟨ν₀.1, k⟩ σ₀ = u ⟨ν₀.1, k⟩ σ₀ := by
          by_cases hk : k = ν₀.2
          · subst hk
            simp [uAt]
          · have hν_ne : (⟨ν₀.1, k⟩ : TimeResourceIdx inst) ≠ ν₀ := fun h ↦
              hk (congrArg Prod.snd h)
            simp [uAt, Function.update_of_ne hν_ne]
        rw [hidx_fn k, hu_self]
      have hlin_deriv : HasDerivAt
          (fun τ : ℝ ↦ base + (inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀) * τ)
          (inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀) (u ν₀ σ₀) := by
        simpa using ((hasDerivAt_id' (u ν₀ σ₀)).const_mul
          (inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀)).const_add base
      have hrec_deriv := hasDerivAt_periodRecourse_of_density μ
        (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀) h hdens
        hh_nonneg hh_int hhθ_int hh_one ζ₀
      rw [← hbase_eq] at hrec_deriv
      have hcomp := (hrec_deriv.comp (u ν₀ σ₀) hlin_deriv).const_mul (inst.externalCost σ₀.2)
      rw [hbase_eq] at hcomp
      have hfun_eq : term σ₀.1 t₀ σ₀.2 = fun τ ↦ inst.externalCost σ₀.2 *
          periodRecourse μ (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀)
            (base + (inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀) * τ) := by
        ext τ
        simp only [term, hcap_eq τ]
      rw [hfun_eq]
      split_ifs with hcond
      · refine hcomp.congr_deriv ?_
        ring
      · exact absurd ⟨rfl, rfl, rfl⟩ hcond
    · split_ifs
      have hconst : term p t s = fun _ ↦ term p t s (u ν₀ σ₀) := by
        ext τ
        dsimp only [term]
        rw [hcap_const p t s heq τ]
      rw [hconst]
      exact hasDerivAt_const (u ν₀ σ₀) _
  have hsum_deriv : HasDerivAt
      (fun τ : ℝ ↦ ∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p,
        ∑ s : Fin inst.numSkills, term p t s τ)
      (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p, ∑ s : Fin inst.numSkills,
        if p = σ₀.1 ∧ t = t₀ ∧ s = σ₀.2 then
          inst.externalCost σ₀.2 * inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀ *
            (ProbabilityTheory.cdf
              (μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀)) ζ₀ - 1)
        else 0) (u ν₀ σ₀) := by
    have hs := HasDerivAt.sum fun p (_hp : p ∈ Finset.univ) ↦
      HasDerivAt.sum fun t (_ht : t ∈ inst.projectHorizon p) ↦
        HasDerivAt.sum fun s (_hs : s ∈ Finset.univ) ↦ hterm_deriv p t s
    convert hs using 1
    ext τ
    simp only [Finset.sum_apply]
  have hsum_val : (∑ p : Fin inst.numProjects, ∑ t ∈ inst.projectHorizon p,
      ∑ s : Fin inst.numSkills,
        if p = σ₀.1 ∧ t = t₀ ∧ s = σ₀.2 then
          inst.externalCost σ₀.2 * inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀ *
            (ProbabilityTheory.cdf
              (μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀)) ζ₀ - 1)
        else 0) =
      inst.externalCost σ₀.2 * inst.efficiency σ₀.2 ν₀.2 * inst.capacity ν₀.2 t₀ *
        (ProbabilityTheory.cdf
          (μ.map (scheduledPeriodDemand inst demand z σ₀.1 σ₀.2 t₀)) ζ₀ - 1) := by
    rw [Finset.sum_eq_single σ₀.1]
    · rw [Finset.sum_eq_single t₀]
      · simp
      · intro t _ht hne
        simp [hne]
      · intro hnot
        exact absurd htp hnot
    · intro p _hp hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ σ₀.1) hnot
  rw [hsum_val] at hsum_deriv
  simpa only [simplexStaffingObj_apply] using hsum_deriv

/-- Nonemptiness of `StaffingSimplexSet inst` whenever `ProjectSkillIdx inst` is inhabited. -/
theorem staffingSimplexSet_nonempty (inst : ProjectSchedulingInstance)
    (σ₀ : ProjectSkillIdx inst) :
    (StaffingSimplexSet inst).Nonempty := by
  refine ⟨fun _ν ↦ Pi.single σ₀ (1 : ℝ), ?_⟩
  rw [staffingSimplexSet_def, Set.mem_pi]
  intro ν _hν
  exact pi_single_mem_stdSimplex inst σ₀

end UtilizationAndSimplexDecomposition

/-! ### Non-vacuity witnesses on the benchmark instance -/

section NonVacuityWitnesses

/-- Joint non-vacuity verification on `exampleSchedulingInstance`: positive time window size on
project `0`, nonempty skill sets for every resource, complete horizon coverage by active project
windows, strictly positive period capacities, and nonemptiness of `StaffingSimplexSet`. -/
theorem exampleSchedulingInstance_staffing_hypotheses :
    (1 ≤ exampleSchedulingInstance.timeWindowSize ⟨0, by decide⟩) ∧
      (∀ k, (exampleSchedulingInstance.skillSet k).Nonempty) ∧
      (∀ t ∈ Finset.Icc 1 exampleSchedulingInstance.horizon,
        ∃ p, t ∈ exampleSchedulingInstance.projectHorizon p) ∧
      (∀ k t, t ∈ Finset.Icc 1 exampleSchedulingInstance.horizon →
        0 < exampleSchedulingInstance.capacity k t) ∧
      (StaffingSimplexSet exampleSchedulingInstance).Nonempty := by
  refine ⟨by decide, fun k ↦ ?_, by decide, fun k t _ht ↦ ?_,
    staffingSimplexSet_nonempty exampleSchedulingInstance (⟨0, by decide⟩, ⟨0, by decide⟩)⟩
  · fin_cases k <;> decide
  · change (0 : ℝ) < 20
    norm_num

end NonVacuityWitnesses

end Papers.arxiv_1812_00664

end
