module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang and Shiqing Zhang,
   "A note on an Counter Example of Dacorogna", arXiv:1811.11511 (v1),
   https://arxiv.org/abs/1811.11511. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dacorogna's Non-Attainment Example and Analysis of Its Candidate Sequence

This module formalizes Dacorogna's variational counterexample from Section 1 (and its critique in
Section 2) of Yan Tang and Shiqing Zhang, *"A note on an Counter Example of Dacorogna"*
(`arXiv:1811.11511v1`), set on the Banach space $C([0,1], \mathbb{R})$ (`C(unitInterval, ℝ)`).

## Main declarations

* Constraint functional and admissible set (in `namespace Papers.arxiv_1811_11511`):
  `dacorognaFunctional`, `dacorognaFunctional_apply`, `dacorognaFunctional_symm`,
  `dacorognaFunctional_opNorm_le_one`, `dacorognaSet`, `dacorognaSet_def`, `mem_dacorognaSet_iff`,
  `dacorognaWitnessLinear`, `dacorognaWitnessLinear_mem_dacorognaSet`, `dacorognaSet_nonempty`.
* Identification of the supremum norm on `C(unitInterval, ℝ)` with $L^\infty([0,1])$ and the
  lower-bound chain:
  `eLpNorm_top_projIcc_eq_enorm`, `norm_eq_eLpNorm_top_toReal`,
  `dacorognaFunctional_le_integral_abs`, `integral_abs_le_norm`,
  `one_le_norm_of_mem_dacorognaSet`, `one_le_sInf_norm_dacorognaSet`.
* Non-attainment for continuous functions:
  `not_exists_norm_eq_integral_abs_and_dacorognaFunctional_eq_one`,
  `not_exists_mem_dacorognaSet_norm_eq_one`.
* Dacorogna's candidate sequence `u_N` and verification that `u_N ∉ X`:
  `dacorognaCandidateSeq`, `dacorognaCandidateSeq_def`, `dacorognaCandidateSeq_apply`,
  `dacorognaCandidateSeq_symm`, `dacorognaCandidateSeq_eq_one`,
  `dacorognaCandidateSeq_eq_linear`, `dacorognaCandidateSeq_eq_neg_one`,
  `norm_dacorognaCandidateSeq_le_one`, `norm_dacorognaCandidateSeq`,
  `dacorognaFunctional_dacorognaCandidateSeq`, `dacorognaCandidateSeq_notMem_dacorognaSet`,
  `dacorognaCandidateSeq_contradiction_of_mem`.

## Source correspondence

Reference: `Tang-Zhang.tex` (`arXiv:1811.11511v1`):

* Section 1, lines 80–95 (definition of $X \subseteq C[0,1]$, functional $I(u) = \|u\|_{L^\infty}$,
  inequality chain $I(u) \ge \int_0^1 |u(t)|\,dt \ge \int_0^{1/2} u(t)\,dt - \int_{1/2}^1 u(t)\,dt$
  $= 1$, and $\inf(P) \ge 1$):
  `dacorognaFunctional`, `dacorognaSet`, `norm_eq_eLpNorm_top_toReal`,
  `dacorognaFunctional_le_integral_abs`, `integral_abs_le_norm`,
  `one_le_norm_of_mem_dacorognaSet`, `one_le_sInf_norm_dacorognaSet`.
* Section 1, lines 97–105 (candidate sequence $u_N$):
  `dacorognaCandidateSeq`, `dacorognaCandidateSeq_eq_one`, `dacorognaCandidateSeq_eq_linear`,
  `dacorognaCandidateSeq_eq_neg_one`.
* Section 1, lines 106–110 (nonexistence of a continuous function attaining equality):
  `not_exists_norm_eq_integral_abs_and_dacorognaFunctional_eq_one`,
  `not_exists_mem_dacorognaSet_norm_eq_one`.
* Section 2, lines 113–119 (proof that $u_N \notin X$, evaluation
  $\int_0^{1/2} u_N(t)\,dt - \int_{1/2}^1 u_N(t)\,dt = 1 - 1/N \neq 1$, $\|u_N\|_{L^\infty} = 1$,
  and resulting contradiction if $u_N \in X$ and $\inf(P) = 1$):
  `dacorognaFunctional_dacorognaCandidateSeq`, `dacorognaCandidateSeq_notMem_dacorognaSet`,
  `norm_dacorognaCandidateSeq`, `dacorognaCandidateSeq_contradiction_of_mem`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval unitInterval

namespace Papers.arxiv_1811_11511

section Helpers

private lemma continuous_projIcc_comp (u : C(unitInterval, ℝ)) :
    Continuous (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t)) :=
  u.continuous.comp continuous_projIcc

private lemma intervalIntegrable_projIcc (u : C(unitInterval, ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t)) volume a b :=
  (continuous_projIcc_comp u).intervalIntegrable a b

private lemma projIcc_unit_mem (u : C(unitInterval, ℝ)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    u (Set.projIcc 0 1 zero_le_one t) = u ⟨t, ht⟩ := by
  rw [Set.projIcc_of_mem zero_le_one ht]

private lemma projIcc_one_sub (t : ℝ) :
    Set.projIcc 0 1 zero_le_one (1 - t) = unitInterval.symm (Set.projIcc 0 1 zero_le_one t) :=
  (unitInterval.symm_projIcc t).symm

private lemma integral_affine (m c a b : ℝ) :
    ∫ x in a..b, (m * x + c) = m * (b ^ 2 - a ^ 2) / 2 + c * (b - a) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

end Helpers

/-! ### Constraint functional, $L^\infty$ norm equivalence, and lower-bound chain -/

section FunctionalAndSet

/-- The continuous linear functional `u ↦ ∫ t in 0..1/2, u(t) - ∫ t in 1/2..1, u(t)` on
`C(unitInterval, ℝ)`. -/
noncomputable def dacorognaFunctional : StrongDual ℝ C(unitInterval, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) -
          (∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t))
      map_add' := fun u v ↦ by
        simp only [ContinuousMap.add_apply]
        have hu1 := intervalIntegrable_projIcc u 0 (1 / 2)
        have hv1 := intervalIntegrable_projIcc v 0 (1 / 2)
        have hu2 := intervalIntegrable_projIcc u (1 / 2) 1
        have hv2 := intervalIntegrable_projIcc v (1 / 2) 1
        rw [intervalIntegral.integral_add hu1 hv1, intervalIntegral.integral_add hu2 hv2]
        ring
      map_smul' := fun c u ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring }
    1
    fun u ↦ by
      change |((∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) -
          (∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t)))| ≤ 1 * ‖u‖
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ |u (Set.projIcc 0 1 zero_le_one t)|)
          volume 0 (1 / 2) := (continuous_projIcc_comp u).abs.intervalIntegrable 0 (1 / 2)
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ |u (Set.projIcc 0 1 zero_le_one t)|)
          volume (1 / 2) 1 := (continuous_projIcc_comp u).abs.intervalIntegrable (1 / 2) 1
      have h1 : |∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)| ≤
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      have h2 : |∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t)| ≤
          ∫ t in (1 / 2 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      have hadd : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) +
          (∫ t in (1 / 2 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) =
          ∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| :=
        intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hbound : (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ≤ ‖u‖ := by
        have hmono : (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ≤
            ∫ _ in (0 : ℝ)..(1 : ℝ), ‖u‖ := by
          refine intervalIntegral.integral_mono zero_le_one (hint1.trans hint2)
            (continuous_const.intervalIntegrable 0 1) fun t ↦ ?_
          simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t)
        simpa using hmono
      calc |(∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) -
              (∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t))|
          ≤ |∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)| +
              |∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t)| :=
            abs_sub _ _
        _ ≤ ‖u‖ := by linarith
        _ = 1 * ‖u‖ := (one_mul _).symm

@[simp, grind =]
theorem dacorognaFunctional_apply (u : C(unitInterval, ℝ)) :
    dacorognaFunctional u =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) -
        (∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) := by
  rw [dacorognaFunctional]
  rfl

/-- Operator norm bound `‖dacorognaFunctional‖ ≤ 1`. -/
theorem dacorognaFunctional_opNorm_le_one : ‖dacorognaFunctional‖ ≤ 1 := by
  rw [dacorognaFunctional]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- If `u` is odd about `1 / 2`, i.e. `u (σ t) = -u t`, then `dacorognaFunctional u` equals twice
its half-interval integral `∫ t in 0..1/2, u(t)`. -/
theorem dacorognaFunctional_symm {u : C(unitInterval, ℝ)}
    (hsymm : ∀ t : unitInterval, u (unitInterval.symm t) = -u t) :
    dacorognaFunctional u = 2 * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t) := by
  have hhalf : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t) =
      -∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t)) (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) 1
    have hpt : ∀ t : ℝ, u (Set.projIcc 0 1 zero_le_one (1 - t)) =
        -u (Set.projIcc 0 1 zero_le_one t) := fun t ↦ by
      rw [projIcc_one_sub, hsymm]
    simp only [hpt, intervalIntegral.integral_neg] at hsub
    norm_num at hsub
    linarith
  rw [dacorognaFunctional_apply, hhalf]
  ring

/-- The admissible affine hyperplane
`X = {u ∈ C([0,1], ℝ) | ∫_0^{1/2} u(t) dt - ∫_{1/2}^1 u(t) dt = 1}` in Dacorogna's problem. -/
def dacorognaSet : Set C(unitInterval, ℝ) :=
  {u : C(unitInterval, ℝ) | dacorognaFunctional u = 1}

theorem dacorognaSet_def :
    dacorognaSet = {u : C(unitInterval, ℝ) | dacorognaFunctional u = 1} := by
  rw [dacorognaSet]

@[simp, grind =]
theorem mem_dacorognaSet_iff {u : C(unitInterval, ℝ)} :
    u ∈ dacorognaSet ↔ dacorognaFunctional u = 1 := by
  rw [dacorognaSet_def]
  rfl

/-- Elementary linear witness `t ↦ 2 - 4 * t` in `dacorognaSet`. -/
noncomputable def dacorognaWitnessLinear : C(unitInterval, ℝ) :=
  ⟨fun t ↦ 2 - 4 * (t : ℝ), by fun_prop⟩

@[simp, grind =]
theorem dacorognaWitnessLinear_apply (t : unitInterval) :
    dacorognaWitnessLinear t = 2 - 4 * (t : ℝ) := by
  rw [dacorognaWitnessLinear]
  rfl

/-- `dacorognaWitnessLinear` satisfies the integral constraint defining `dacorognaSet`. -/
theorem dacorognaWitnessLinear_mem_dacorognaSet : dacorognaWitnessLinear ∈ dacorognaSet := by
  rw [mem_dacorognaSet_iff, dacorognaFunctional_apply]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      dacorognaWitnessLinear (Set.projIcc 0 1 zero_le_one t) = 1 / 2 := by
    have heq : EqOn (fun t : ℝ ↦ dacorognaWitnessLinear (Set.projIcc 0 1 zero_le_one t))
        (fun t : ℝ ↦ (-4 : ℝ) * t + 2) [[(0 : ℝ), 1 / 2]] := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      dsimp only
      rw [projIcc_unit_mem _ ⟨ht.1, ht.2.trans (by norm_num)⟩, dacorognaWitnessLinear_apply]
      ring
    rw [intervalIntegral.integral_congr heq, integral_affine]
    norm_num
  have h2 : ∫ t in (1 / 2 : ℝ)..(1 : ℝ),
      dacorognaWitnessLinear (Set.projIcc 0 1 zero_le_one t) = -(1 / 2) := by
    have heq : EqOn (fun t : ℝ ↦ dacorognaWitnessLinear (Set.projIcc 0 1 zero_le_one t))
        (fun t : ℝ ↦ (-4 : ℝ) * t + 2) [[(1 / 2 : ℝ), 1]] := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      dsimp only
      rw [projIcc_unit_mem _ ⟨le_trans (by norm_num) ht.1, ht.2⟩, dacorognaWitnessLinear_apply]
      ring
    rw [intervalIntegral.integral_congr heq, integral_affine]
    norm_num
  rw [h1, h2]
  norm_num

/-- The admissible set `dacorognaSet` is nonempty. -/
theorem dacorognaSet_nonempty : dacorognaSet.Nonempty :=
  ⟨dacorognaWitnessLinear, dacorognaWitnessLinear_mem_dacorognaSet⟩

/-- For every continuous function `u : C(unitInterval, ℝ)`, the supremum norm `‖u‖₊` agrees
with the `L^∞([0, 1])` essential supremum norm `eLpNorm ... ⊤ (volume.restrict unitInterval)`. -/
theorem eLpNorm_top_projIcc_eq_enorm (u : C(unitInterval, ℝ)) :
    eLpNorm (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t)) ⊤ (volume.restrict unitInterval) =
      (‖u‖₊ : ℝ≥0∞) := by
  let F : ℝ → ℝ := fun t ↦ u (Set.projIcc 0 1 zero_le_one t)
  let μ : Measure ℝ := volume.restrict unitInterval
  have hF_cont : Continuous F := continuous_projIcc_comp u
  rw [eLpNorm_exponent_top hF_cont.aestronglyMeasurable]
  have hle : eLpNormEssSup F μ ≤ (‖u‖₊ : ℝ≥0∞) := by
    have hbound : eLpNormEssSup F μ ≤ ENNReal.ofReal ‖u‖ :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun t ↦ u.norm_coe_le_norm _)
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal] at hbound
    exact hbound
  refine le_antisymm hle ?_
  have hfin : eLpNormEssSup F μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  suffices hreal : ‖u‖ ≤ (eLpNormEssSup F μ).toReal by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hreal
  by_contra! hgt
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.continuous.norm.continuousOn
  have hnorm_le : ‖u‖ ≤ ‖u t₀‖ :=
    (ContinuousMap.norm_le u (norm_nonneg (u t₀))).mpr fun t ↦ ht₀ (mem_univ t)
  have ht₀_lt : (eLpNormEssSup F μ).toReal < ‖F t₀.1‖ := by
    have hFt₀ : F t₀.1 = u t₀ := by simp [F]
    rw [hFt₀]
    exact hgt.trans_le hnorm_le
  have hopen_val : IsOpen {t : ℝ | (eLpNormEssSup F μ).toReal < ‖F t‖} :=
    isOpen_lt continuous_const hF_cont.norm
  have ht₀_clos : (t₀ : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t₀.2
  obtain ⟨z, hz_open, hz_Ioo⟩ := mem_closure_iff.mp ht₀_clos _ hopen_val ht₀_lt
  let U : Set ℝ := Ioo (0 : ℝ) 1 ∩ {t : ℝ | (eLpNormEssSup F μ).toReal < ‖F t‖}
  have hU_open : IsOpen U := isOpen_Ioo.inter hopen_val
  have hU_pos : 0 < μ U := by
    have hU_sub : U ⊆ unitInterval := fun x hx ↦ Ioo_subset_Icc_self hx.1
    rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_self_of_subset_left hU_sub]
    exact hU_open.measure_pos volume ⟨z, hz_Ioo, hz_open⟩
  have hU_zero : μ U = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_)
      ((ae_iff (μ := μ)).mp (ae_le_eLpNormEssSup (f := F) (μ := μ)))
    change ¬ ‖F t‖ₑ ≤ eLpNormEssSup F μ
    rw [not_le, ← ENNReal.ofReal_toReal hfin, ← ofReal_norm (F t)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg ht.2)).mpr ht.2
  exact hU_pos.ne' hU_zero

/-- Real-valued equality between the `C(unitInterval, ℝ)` norm `‖u‖` and the `L^∞([0, 1])`
essential supremum norm. -/
theorem norm_eq_eLpNorm_top_toReal (u : C(unitInterval, ℝ)) :
    ‖u‖ =
      (eLpNorm (fun t : ℝ ↦ u (Set.projIcc 0 1 zero_le_one t))
        ⊤ (volume.restrict unitInterval)).toReal := by
  rw [eLpNorm_top_projIcc_eq_enorm, ENNReal.coe_toReal, coe_nnNorm]

/-- Lower bound `∫_0^{1/2} u(t) dt - ∫_{1/2}^1 u(t) dt ≤ ∫_0^1 |u(t)| dt` for any
`u : C(unitInterval, ℝ)`. -/
theorem dacorognaFunctional_le_integral_abs (u : C(unitInterval, ℝ)) :
    dacorognaFunctional u ≤ ∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| := by
  rw [dacorognaFunctional_apply]
  have hu1 := intervalIntegrable_projIcc u 0 (1 / 2)
  have hu2 := intervalIntegrable_projIcc u (1 / 2) 1
  have ha1 : IntervalIntegrable (fun t : ℝ ↦ |u (Set.projIcc 0 1 zero_le_one t)|)
      volume 0 (1 / 2) := (continuous_projIcc_comp u).abs.intervalIntegrable 0 (1 / 2)
  have ha2 : IntervalIntegrable (fun t : ℝ ↦ |u (Set.projIcc 0 1 zero_le_one t)|)
      volume (1 / 2) 1 := (continuous_projIcc_comp u).abs.intervalIntegrable (1 / 2) 1
  have h1 : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) ≤
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| :=
    intervalIntegral.integral_mono (by norm_num) hu1 ha1 fun t ↦ le_abs_self _
  have h2 : -(∫ t in (1 / 2 : ℝ)..(1 : ℝ), u (Set.projIcc 0 1 zero_le_one t)) ≤
      ∫ t in (1 / 2 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono (by norm_num) hu2.neg ha2 fun t ↦ neg_le_abs _
  rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
  linarith

/-- Upper bound `∫_0^1 |u(t)| dt ≤ ‖u‖` for any `u : C(unitInterval, ℝ)`. -/
theorem integral_abs_le_norm (u : C(unitInterval, ℝ)) :
    (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ≤ ‖u‖ := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ |u (Set.projIcc 0 1 zero_le_one t)|) volume 0 1 :=
    (continuous_projIcc_comp u).abs.intervalIntegrable 0 1
  have hmono : (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ≤
      ∫ _ in (0 : ℝ)..(1 : ℝ), ‖u‖ := by
    refine intervalIntegral.integral_mono zero_le_one hint
      (continuous_const.intervalIntegrable 0 1) fun t ↦ ?_
    simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t)
  simpa using hmono

/-- Every `u ∈ dacorognaSet` satisfies `1 ≤ ‖u‖`. -/
theorem one_le_norm_of_mem_dacorognaSet {u : C(unitInterval, ℝ)} (hu : u ∈ dacorognaSet) :
    1 ≤ ‖u‖ := by
  rw [mem_dacorognaSet_iff] at hu
  linarith [dacorognaFunctional_le_integral_abs u, integral_abs_le_norm u]

/-- The infimum of `‖u‖` over `u ∈ dacorognaSet` is bounded below by `1`. -/
theorem one_le_sInf_norm_dacorognaSet :
    1 ≤ sInf ((norm : C(unitInterval, ℝ) → ℝ) '' dacorognaSet) :=
  le_csInf (dacorognaSet_nonempty.image norm) fun _ ⟨_, hu, h⟩ ↦
    h ▸ one_le_norm_of_mem_dacorognaSet hu

end FunctionalAndSet

/-! ### Non-attainment for continuous functions -/

section NonAttainment

/-- **Non-attainment in `C([0, 1], ℝ)`**: no continuous function `u` on `[0, 1]` can satisfy
`‖u‖ = ∫_0^1 |u(t)| dt` together with `∫_0^{1/2} u(t) dt - ∫_{1/2}^1 u(t) dt = 1`. -/
theorem not_exists_norm_eq_integral_abs_and_dacorognaFunctional_eq_one :
    ¬ ∃ u : C(unitInterval, ℝ),
      ‖u‖ = (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ∧
        dacorognaFunctional u = 1 := by
  rintro ⟨u, hnorm_eq, hfunc⟩
  let F : ℝ → ℝ := fun t ↦ u (Set.projIcc 0 1 zero_le_one t)
  have hF_cont : Continuous F := continuous_projIcc_comp u
  have hF_abs_eq : ∀ t ∈ Icc (0 : ℝ) 1, |F t| = ‖u‖ := fun t ht ↦ by
    have hle : |F t| ≤ ‖u‖ := by
      simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t)
    refine le_antisymm hle ?_
    by_contra! hlt
    have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hF_cont.abs.continuousOn continuousOn_const
      (fun s _ ↦ by
        simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s))
      ⟨t, ht, hlt⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_lt
    linarith [hnorm_eq]
  have hnorm_pos : 0 < ‖u‖ := by
    have h1 := one_le_norm_of_mem_dacorognaSet (mem_dacorognaSet_iff.mpr hfunc)
    linarith
  have hF_const : ∃ c : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, F t = c := by
    have h0 : |F 0| = ‖u‖ := hF_abs_eq 0 ⟨le_rfl, zero_le_one⟩
    rcases abs_eq (norm_nonneg u) |>.mp h0 with hpos | hneg
    · refine ⟨‖u‖, fun t ht ↦ ?_⟩
      rcases abs_eq (norm_nonneg u) |>.mp (hF_abs_eq t ht) with ht_pos | ht_neg
      · exact ht_pos
      · have h0_mem : (0 : ℝ) ∈ F '' Icc 0 t :=
          intermediate_value_Icc' ht.1 hF_cont.continuousOn ⟨by linarith, by linarith⟩
        obtain ⟨s, hs, hs0⟩ := h0_mem
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hs_abs := hF_abs_eq s hsI
        rw [hs0, abs_zero] at hs_abs
        linarith
    · refine ⟨-‖u‖, fun t ht ↦ ?_⟩
      rcases abs_eq (norm_nonneg u) |>.mp (hF_abs_eq t ht) with ht_pos | ht_neg
      · have h0_mem : (0 : ℝ) ∈ F '' Icc 0 t :=
          intermediate_value_Icc ht.1 hF_cont.continuousOn ⟨by linarith, by linarith⟩
        obtain ⟨s, hs, hs0⟩ := h0_mem
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hs_abs := hF_abs_eq s hsI
        rw [hs0, abs_zero] at hs_abs
        linarith
      · exact ht_neg
  obtain ⟨c, hc⟩ := hF_const
  have hleft : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t = c / 2 := by
    have heq : EqOn F (fun _ ↦ c) [[(0 : ℝ), 1 / 2]] := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact hc t ⟨ht.1, ht.2.trans (by norm_num)⟩
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hright : ∫ t in (1 / 2 : ℝ)..(1 : ℝ), F t = c / 2 := by
    have heq : EqOn F (fun _ ↦ c) [[(1 / 2 : ℝ), 1]] := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht
      exact hc t ⟨le_trans (by norm_num) ht.1, ht.2⟩
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [dacorognaFunctional_apply] at hfunc
  change (∫ t in (0 : ℝ)..(1 / 2 : ℝ), F t) - (∫ t in (1 / 2 : ℝ)..(1 : ℝ), F t) = 1 at hfunc
  rw [hleft, hright, sub_self] at hfunc
  exact zero_ne_one hfunc

/-- No function in `dacorognaSet` can have norm `1`. -/
theorem not_exists_mem_dacorognaSet_norm_eq_one :
    ¬ ∃ u ∈ dacorognaSet, ‖u‖ = 1 := by
  rintro ⟨u, hu, hnorm⟩
  have hfunc : dacorognaFunctional u = 1 := mem_dacorognaSet_iff.mp hu
  have h1 : 1 ≤ ∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)| :=
    hfunc.ge.trans (dacorognaFunctional_le_integral_abs u)
  have h2 : (∫ t in (0 : ℝ)..(1 : ℝ), |u (Set.projIcc 0 1 zero_le_one t)|) ≤ 1 :=
    (integral_abs_le_norm u).trans hnorm.le
  exact not_exists_norm_eq_integral_abs_and_dacorognaFunctional_eq_one
    ⟨u, by linarith, hfunc⟩

end NonAttainment

/-! ### Dacorogna's candidate sequence `u_N` and verification `u_N ∉ X` -/

section CandidateSeq

/-- Dacorogna's candidate sequence `u_N ∈ C(unitInterval, ℝ)`, defined continuously on `[0, 1]` by
`max (-1) (min 1 (-N * x + N / 2))`. For `N ≥ 2` it equals `1` on `[0, 1/2 - 1/N]`, `-N*x + N/2`
on `[1/2 - 1/N, 1/2 + 1/N]`, and `-1` on `[1/2 + 1/N, 1]`. -/
noncomputable def dacorognaCandidateSeq (N : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun x ↦ max (-1 : ℝ) (min (1 : ℝ) (-(N : ℝ) * (x : ℝ) + (N : ℝ) / 2)), by fun_prop⟩

theorem dacorognaCandidateSeq_def (N : ℕ) :
    dacorognaCandidateSeq N =
      ⟨fun x ↦ max (-1 : ℝ) (min (1 : ℝ) (-(N : ℝ) * (x : ℝ) + (N : ℝ) / 2)), by fun_prop⟩ := by
  rw [dacorognaCandidateSeq]

@[simp, grind =]
theorem dacorognaCandidateSeq_apply (N : ℕ) (x : unitInterval) :
    dacorognaCandidateSeq N x = max (-1 : ℝ) (min (1 : ℝ) (-(N : ℝ) * (x : ℝ) + (N : ℝ) / 2)) := by
  rw [dacorognaCandidateSeq]
  rfl

private lemma max_neg_one_min_one_neg (y : ℝ) :
    max (-1 : ℝ) (min (1 : ℝ) (-y)) = -max (-1 : ℝ) (min (1 : ℝ) y) := by
  rcases le_total y (-1) with hy1 | hy1
  · have hny : 1 ≤ -y := by linarith
    rw [min_eq_left hny, max_eq_right (by norm_num),
      min_eq_right (hy1.trans (by norm_num)), max_eq_left hy1]
    ring
  · rcases le_total y 1 with hy2 | hy2
    · rw [min_eq_right (by linarith : -y ≤ 1), max_eq_right (by linarith : -1 ≤ -y),
        min_eq_right hy2, max_eq_right hy1]
    · rw [min_eq_right (by linarith : -y ≤ 1), max_eq_left (by linarith : -y ≤ -1),
        min_eq_left hy2, max_eq_right (by norm_num)]

/-- Symmetry `u_N(1 - x) = -u_N(x)` of Dacorogna's candidate sequence. -/
theorem dacorognaCandidateSeq_symm (N : ℕ) (x : unitInterval) :
    dacorognaCandidateSeq N (unitInterval.symm x) = -dacorognaCandidateSeq N x := by
  simp only [dacorognaCandidateSeq_apply, unitInterval.coe_symm_eq]
  have hlin : -(N : ℝ) * (1 - (x : ℝ)) + (N : ℝ) / 2 = -(-(N : ℝ) * (x : ℝ) + (N : ℝ) / 2) := by
    ring
  rw [hlin, max_neg_one_min_one_neg]

/-- On `[0, 1/2 - 1/N]` (`N ≥ 1`), `dacorognaCandidateSeq N x = 1`. -/
theorem dacorognaCandidateSeq_eq_one {N : ℕ} (hN : 1 ≤ N) {x : unitInterval}
    (hx : (x : ℝ) ≤ 1 / 2 - 1 / (N : ℝ)) : dacorognaCandidateSeq N x = 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hge : (1 : ℝ) ≤ -(N : ℝ) * (x : ℝ) + (N : ℝ) / 2 := by
    have hmul : (N : ℝ) * (x : ℝ) ≤ (N : ℝ) * (1 / 2 - 1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hx hN_pos.le
    rw [mul_sub, mul_one_div_cancel hN_pos.ne'] at hmul
    linarith
  rw [dacorognaCandidateSeq_apply, min_eq_left hge, max_eq_right (by norm_num)]

/-- On `[1/2 - 1/N, 1/2 + 1/N]` (`N ≥ 1`), `dacorognaCandidateSeq N x = -N * x + N / 2`. -/
theorem dacorognaCandidateSeq_eq_linear {N : ℕ} (hN : 1 ≤ N) {x : unitInterval}
    (hx1 : 1 / 2 - 1 / (N : ℝ) ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ 1 / 2 + 1 / (N : ℝ)) :
    dacorognaCandidateSeq N x = -(N : ℝ) * (x : ℝ) + (N : ℝ) / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle1 : -(N : ℝ) * (x : ℝ) + (N : ℝ) / 2 ≤ 1 := by
    have hmul : (N : ℝ) * (1 / 2 - 1 / (N : ℝ)) ≤ (N : ℝ) * (x : ℝ) :=
      mul_le_mul_of_nonneg_left hx1 hN_pos.le
    rw [mul_sub, mul_one_div_cancel hN_pos.ne'] at hmul
    linarith
  have hge1 : -1 ≤ -(N : ℝ) * (x : ℝ) + (N : ℝ) / 2 := by
    have hmul : (N : ℝ) * (x : ℝ) ≤ (N : ℝ) * (1 / 2 + 1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hx2 hN_pos.le
    rw [mul_add, mul_one_div_cancel hN_pos.ne'] at hmul
    linarith
  rw [dacorognaCandidateSeq_apply, min_eq_right hle1, max_eq_right hge1]

/-- On `[1/2 + 1/N, 1]` (`N ≥ 1`), `dacorognaCandidateSeq N x = -1`. -/
theorem dacorognaCandidateSeq_eq_neg_one {N : ℕ} (hN : 1 ≤ N) {x : unitInterval}
    (hx : 1 / 2 + 1 / (N : ℝ) ≤ (x : ℝ)) : dacorognaCandidateSeq N x = -1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle : -(N : ℝ) * (x : ℝ) + (N : ℝ) / 2 ≤ -1 := by
    have hmul : (N : ℝ) * (1 / 2 + 1 / (N : ℝ)) ≤ (N : ℝ) * (x : ℝ) :=
      mul_le_mul_of_nonneg_left hx hN_pos.le
    rw [mul_add, mul_one_div_cancel hN_pos.ne'] at hmul
    linarith
  rw [dacorognaCandidateSeq_apply, min_eq_right (hle.trans (by norm_num)), max_eq_left hle]

/-- Universal norm bound `‖dacorognaCandidateSeq N‖ ≤ 1` for every `N : ℕ`. -/
theorem norm_dacorognaCandidateSeq_le_one (N : ℕ) : ‖dacorognaCandidateSeq N‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, dacorognaCandidateSeq_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- For every `N ≥ 2`, `‖dacorognaCandidateSeq N‖ = 1` (attained at `0`). -/
theorem norm_dacorognaCandidateSeq {N : ℕ} (hN : 2 ≤ N) : ‖dacorognaCandidateSeq N‖ = 1 := by
  refine le_antisymm (norm_dacorognaCandidateSeq_le_one N) ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have h0_le : (0 : ℝ) ≤ 1 / 2 - 1 / (N : ℝ) := by
    have hinv : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2N
    linarith
  have hval := dacorognaCandidateSeq_eq_one (by omega) (x := (0 : unitInterval)) h0_le
  have hnorm := (dacorognaCandidateSeq N).norm_coe_le_norm 0
  rw [hval, Real.norm_eq_abs, abs_one] at hnorm
  exact hnorm

/-- Half-interval integral of Dacorogna's candidate sequence: for `N ≥ 2`,
`∫_0^{1/2} u_N(t) dt = 1/2 - 1/(2N)`. -/
theorem integral_zero_half_dacorognaCandidateSeq {N : ℕ} (hN : 2 ≤ N) :
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t) = 1 / 2 - 1 / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h2N : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  let a : ℝ := 1 / 2 - 1 / (N : ℝ)
  have ha_nonneg : 0 ≤ a := by
    have hinv : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2N
    dsimp [a]; linarith
  have ha_le_half : a ≤ 1 / 2 := by
    dsimp [a]; linarith [one_div_nonneg.mpr hN_pos.le]
  have hsplit : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
      dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t) =
      (∫ t in (0 : ℝ)..a, dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t)) +
        (∫ t in a..(1 / 2 : ℝ), dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_projIcc (dacorognaCandidateSeq N) 0 a)
      (intervalIntegrable_projIcc (dacorognaCandidateSeq N) a (1 / 2))).symm
  have hleft : ∫ t in (0 : ℝ)..a, dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t) = a := by
    have heq : EqOn (fun t : ℝ ↦ dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t))
        (fun _ ↦ (1 : ℝ)) [[(0 : ℝ), a]] := fun t ht ↦ by
      rw [uIcc_of_le ha_nonneg] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (ha_le_half.trans (by norm_num))⟩
      dsimp only
      rw [projIcc_unit_mem _ htI]
      exact dacorognaCandidateSeq_eq_one (by omega) ht.2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  have hright : ∫ t in a..(1 / 2 : ℝ), dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t) =
      1 / (2 * (N : ℝ)) := by
    have heq : EqOn (fun t : ℝ ↦ dacorognaCandidateSeq N (Set.projIcc 0 1 zero_le_one t))
        (fun t : ℝ ↦ -(N : ℝ) * t + (N : ℝ) / 2) [[a, (1 / 2 : ℝ)]] := fun t ht ↦ by
      rw [uIcc_of_le ha_le_half] at ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ha_nonneg.trans ht.1, ht.2.trans (by norm_num)⟩
      dsimp only
      rw [projIcc_unit_mem _ htI]
      exact dacorognaCandidateSeq_eq_linear (by omega) ht.1
        (ht.2.trans (by linarith [one_div_nonneg.mpr hN_pos.le]))
    rw [intervalIntegral.integral_congr heq, integral_affine]
    dsimp [a]
    field_simp
    ring
  rw [hsplit, hleft, hright]
  dsimp [a]
  ring

/-- **Tang–Zhang Section 2 evaluation of Dacorogna's candidate sequence**: for every `N ≥ 2`,
`∫_0^{1/2} u_N(t) dt - ∫_{1/2}^1 u_N(t) dt = 1 - 1 / N`. -/
theorem dacorognaFunctional_dacorognaCandidateSeq {N : ℕ} (hN : 2 ≤ N) :
    dacorognaFunctional (dacorognaCandidateSeq N) = 1 - 1 / (N : ℝ) := by
  rw [dacorognaFunctional_symm (dacorognaCandidateSeq_symm N),
    integral_zero_half_dacorognaCandidateSeq hN]
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp

/-- For every `N : ℕ` (including `N = 0, 1`), Dacorogna's candidate `dacorognaCandidateSeq N`
fails to belong to `dacorognaSet`. -/
theorem dacorognaCandidateSeq_notMem_dacorognaSet (N : ℕ) :
    dacorognaCandidateSeq N ∉ dacorognaSet := by
  rw [mem_dacorognaSet_iff]
  rcases Nat.lt_trichotomy N 1 with h0 | h1 | hgt1
  · have hN0 : N = 0 := by omega
    subst hN0
    have hval : dacorognaCandidateSeq 0 = 0 := by
      ext x
      simp [dacorognaCandidateSeq_apply]
    rw [hval, map_zero]
    exact zero_ne_one
  · subst h1
    rw [dacorognaFunctional_symm (dacorognaCandidateSeq_symm 1)]
    have hleft : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        dacorognaCandidateSeq 1 (Set.projIcc 0 1 zero_le_one t) = 1 / 8 := by
      have heq : EqOn (fun t : ℝ ↦ dacorognaCandidateSeq 1 (Set.projIcc 0 1 zero_le_one t))
          (fun t : ℝ ↦ (-1 : ℝ) * t + (1 / 2 : ℝ)) [[(0 : ℝ), 1 / 2]] := fun t ht ↦ by
        rw [uIcc_of_le (by norm_num)] at ht
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
        dsimp only
        rw [projIcc_unit_mem _ htI]
        have hlin := dacorognaCandidateSeq_eq_linear (N := 1) le_rfl (x := ⟨t, htI⟩)
          (by norm_num; linarith [ht.1]) (by norm_num; linarith [ht.2])
        simpa using hlin
      rw [intervalIntegral.integral_congr heq, integral_affine]
      norm_num
    rw [hleft]
    norm_num
  · rw [dacorognaFunctional_dacorognaCandidateSeq hgt1]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    linarith [one_div_pos.mpr hN_pos]

/-- **Section 2 contradiction remark**: for `N ≥ 2`, `‖dacorognaCandidateSeq N‖ = 1`, so if
`dacorognaCandidateSeq N` belonged to `dacorognaSet` it would violate
`not_exists_mem_dacorognaSet_norm_eq_one` (and if additionally `sInf (norm '' dacorognaSet) = 1`,
it would attain that infimum). -/
theorem dacorognaCandidateSeq_contradiction_of_mem {N : ℕ} (hN : 2 ≤ N) :
    ‖dacorognaCandidateSeq N‖ = 1 ∧ dacorognaCandidateSeq N ∉ dacorognaSet :=
  ⟨norm_dacorognaCandidateSeq hN, dacorognaCandidateSeq_notMem_dacorognaSet N⟩

end CandidateSeq

end Papers.arxiv_1811_11511
