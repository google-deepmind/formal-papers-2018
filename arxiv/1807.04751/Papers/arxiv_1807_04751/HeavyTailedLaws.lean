module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina Jordanova, Monika P. Peteva, "Tails
   and probabilities for extreme outliers", arXiv:1807.04751v1, https://arxiv.org/abs/1807.04751,
   DOI: https://doi.org/10.1063/1.5064880. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.Distributions.Frechet
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Pareto.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Heavy-Tailed Parametric Laws, Quantiles, and Outlier Thresholds

This module constructs and analyzes the Hill-horror probability law alongside quantile, regularity,
threshold, and regular-variation properties for the Fréchet and Pareto laws used in
Pavlina Jordanova and Monika P. Peteva, *"Tails and probabilities for extreme outliers"*
(`arXiv:1807.04751v1`).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1807_04751.hillHorrorQuantileFormula`,
  `Papers.arxiv_1807_04751.hillHorrorMeasure`: the Hill-horror quantile formula
  $-\log(1 - p) (1 - p)^{-1/\alpha}$ and the corresponding probability measure on $\mathbb{R}$,
  together with `hillHorrorMeasure_eq_map_uniformMeasure`, `isProbabilityMeasure_hillHorrorMeasure`,
  `nullSingletonClass_hillHorrorMeasure`, `quantile_hillHorrorMeasure`,
  `strictMonoOn_cdf_hillHorrorMeasure`, `continuous_cdf_hillHorrorMeasure`,
  `continuousAt_quantile_hillHorrorMeasure`, and `cdf_hillHorrorMeasure_eq_one_sub_of_quantile`.
* `quantile_frechetScaleMeasure`, `strictMonoOn_cdf_frechetScaleMeasure`,
  `continuousAt_quantile_frechetScaleMeasure`: explicit quantile formula, strict monotonicity on
  $[0, \infty)$, and interior quantile continuity for `ProbabilityTheory.frechetScaleMeasure`.
* `strictMonoOn_cdf_paretoMeasure`, `continuous_cdf_paretoMeasure`,
  `continuousAt_quantile_paretoMeasure`: CDF continuity, strict monotonicity on $[t, \infty)$, and
  interior quantile continuity for `ProbabilityTheory.paretoMeasure`.
* `Papers.arxiv_1807_04751.frechetThresholdAlpha`: the exact Fréchet/negative-Weibull shape
  threshold $\alpha_0 = \log(\log 4 / \log(4/3)) / \log(4/3) \in (5.4, 5.5) \subset (5, 6)$,
  together with sign equivalences `four_mul_log_four_rpow_sub_pos_iff`,
  `three_mul_log_four_rpow_sub_pos_iff`, and `three_mul_log_four_rpow_sub_neg_iff`.
* `isRegularlyVarying_survivalFun_paretoMeasure`,
  `isRegularlyVarying_survivalFun_frechetScaleMeasure`: regular variation of index $-\alpha$ for
  the Pareto and Fréchet survival functions.

## Source correspondence

Corresponds to `AMiTaNSOutliers.tex` (`arXiv:1807.04751v1`):
* Section 2, Example 5 (Pareto distribution): `strictMonoOn_cdf_paretoMeasure`,
  `continuous_cdf_paretoMeasure`, `continuousAt_quantile_paretoMeasure`.
* Section 2, Example 6 (Fréchet distribution) and Example 7 (Weibull negative distribution):
  `quantile_frechetScaleMeasure`, `strictMonoOn_cdf_frechetScaleMeasure`,
  `continuousAt_quantile_frechetScaleMeasure`, `frechetThresholdAlpha`, and the sign equivalences.
* Section 2, Example 9 and Section 3.3 (Hill-horror distribution):
  `hillHorrorQuantileFormula`, `hillHorrorMeasure`, `quantile_hillHorrorMeasure`, and
  `cdf_hillHorrorMeasure_eq_one_sub_of_quantile`.
* Section 3, Equation (2) (regularly varying survival tails):
  `isRegularlyVarying_survivalFun_paretoMeasure`,
  `isRegularlyVarying_survivalFun_frechetScaleMeasure`.

## Formalization Notes

No statement discrepancies occur directly in this module; see `## Formalization Notes` in
`README.md` for source discrepancies analyzed using these threshold characterizations.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_1807_04751

variable {α s t x p : ℝ}

/-! ### 1. The Hill-Horror Distribution -/

/-- Closed-form Hill-horror quantile function
`p ↦ -Real.log (1 - p) * (1 - p) ^ (-1 / α)` for `p ∈ (0, 1)` and `α > 0`. -/
def hillHorrorQuantileFormula (α p : ℝ) : ℝ :=
  -Real.log (1 - p) * (1 - p) ^ (-1 / α)

/-- Definitional unfolding of `hillHorrorQuantileFormula`. -/
theorem hillHorrorQuantileFormula_def (α p : ℝ) :
    hillHorrorQuantileFormula α p = -Real.log (1 - p) * (1 - p) ^ (-1 / α) := rfl

/-- The Hill-horror distribution on `ℝ` with tail parameter `α > 0`, constructed as the pushforward
of the rate-one exponential law `expMeasure 1` under `e ↦ e * Real.exp (e / α)`.
At `α ≤ 0` this is the zero measure. -/
def hillHorrorMeasure (α : ℝ) : Measure ℝ :=
  if 0 < α then (expMeasure 1).map (fun e ↦ e * Real.exp (e / α)) else 0

/-- Definitional unfolding of `hillHorrorMeasure`. -/
theorem hillHorrorMeasure_def (α : ℝ) :
    hillHorrorMeasure α =
      if 0 < α then (expMeasure 1).map (fun e ↦ e * Real.exp (e / α)) else 0 := rfl

/-- For positive parameter `α > 0`, `hillHorrorMeasure α` is the exponential pushforward under
`e ↦ e * Real.exp (e / α)`. -/
@[simp]
theorem hillHorrorMeasure_of_pos (hα : 0 < α) :
    hillHorrorMeasure α = (expMeasure 1).map (fun e ↦ e * Real.exp (e / α)) := by
  rw [hillHorrorMeasure_def, ite_eq_left hα]

/-- For nonpositive parameter `α ≤ 0`, `hillHorrorMeasure α` is the zero measure. -/
@[simp]
theorem hillHorrorMeasure_of_nonpos (hα : α ≤ 0) :
    hillHorrorMeasure α = 0 := by
  rw [hillHorrorMeasure_def, ite_eq_right (not_lt.mpr hα)]

private lemma hillHorrorExpMap_strictMonoOn (hα : 0 < α) :
    StrictMonoOn (fun e : ℝ ↦ e * Real.exp (e / α)) (Ici 0) := by
  intro e₁ he₁ e₂ _ hlt
  have he₂_pos : 0 < e₂ := lt_of_le_of_lt he₁ hlt
  have hexp_lt : Real.exp (e₁ / α) < Real.exp (e₂ / α) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hlt hα)
  calc
    e₁ * Real.exp (e₁ / α) ≤ e₂ * Real.exp (e₁ / α) :=
      mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
    _ < e₂ * Real.exp (e₂ / α) :=
      mul_lt_mul_of_pos_left hexp_lt he₂_pos

/-- For `α > 0`, `hillHorrorMeasure α` coincides with the pushforward of `uniformMeasure 0 1`
under `hillHorrorQuantileFormula α`. -/
theorem hillHorrorMeasure_eq_map_uniformMeasure (hα : 0 < α) :
    hillHorrorMeasure α =
      (TauCeti.Probability.uniformMeasure 0 1).map (hillHorrorQuantileFormula α) := by
  have hU : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hExp : (TauCeti.Probability.uniformMeasure 0 1).map (expMeasure 1).quantile =
      expMeasure 1 := by
    rw [hU, Measure.map_quantile_volume_Ioo (expMeasure 1)]
  rw [hillHorrorMeasure_of_pos hα, ← hExp,
    Measure.map_map (by fun_prop) (Measure.measurable_quantile (expMeasure 1))]
  refine Measure.map_congr ?_
  have hae : ∀ᵐ p ∂TauCeti.Probability.uniformMeasure 0 1, p ∈ Ioo (0 : ℝ) 1 := by
    rw [hU]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with p hp
  dsimp only [Function.comp_apply]
  rw [TauCeti.Probability.quantile_expMeasure one_pos hp, div_one, hillHorrorQuantileFormula_def,
    Real.rpow_def_of_pos (sub_pos.mpr hp.2)]
  congr 2
  ring

/-- For `α > 0`, `hillHorrorMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_hillHorrorMeasure (hα : 0 < α) :
    IsProbabilityMeasure (hillHorrorMeasure α) := by
  rw [hillHorrorMeasure_of_pos hα]
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun e : ℝ ↦ e * Real.exp (e / α)).aemeasurable).mpr inferInstance

/-- `hillHorrorMeasure α` is a probability measure if and only if `0 < α`. -/
@[simp]
theorem isProbabilityMeasure_hillHorrorMeasure_iff :
    IsProbabilityMeasure (hillHorrorMeasure α) ↔ 0 < α := by
  constructor
  · intro hp
    by_contra h
    rw [hillHorrorMeasure_of_nonpos (not_lt.mp h)] at hp
    have hone : (0 : Measure ℝ) univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp
    exact zero_ne_one hone
  · exact isProbabilityMeasure_hillHorrorMeasure

/-- Every `hillHorrorMeasure α` is finite, including the zero measure at `α ≤ 0`. -/
instance instIsFiniteMeasureHillHorrorMeasure (α : ℝ) :
    IsFiniteMeasure (hillHorrorMeasure α) := by
  by_cases hα : 0 < α
  · let _ : IsProbabilityMeasure (hillHorrorMeasure α) :=
      isProbabilityMeasure_hillHorrorMeasure hα
    infer_instance
  · rw [hillHorrorMeasure_of_nonpos (not_lt.mp hα)]
    infer_instance

/-- Every `hillHorrorMeasure α` is atomless (has null singletons). -/
instance nullSingletonClass_hillHorrorMeasure (α : ℝ) :
    NullSingletonClass (hillHorrorMeasure α) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases hα : 0 < α
  · let g : ℝ → ℝ := fun e ↦ e * Real.exp (e / α)
    have hg_meas : Measurable g := by fun_prop
    rw [hillHorrorMeasure_of_pos hα, Measure.map_apply hg_meas (measurableSet_singleton x)]
    have hmono : StrictMonoOn g (Ioi 0) :=
      (hillHorrorExpMap_strictMonoOn hα).mono Ioi_subset_Ici_self
    have hnonpos : expMeasure 1 (Ioi 0)ᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr
        ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ he hmem ↦ hmem he)
    by_cases hne : (g ⁻¹' {x} ∩ Ioi 0).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      have hsub : g ⁻¹' {x} ⊆ {e₀} ∪ (Ioi 0)ᶜ := by
        intro e he
        by_cases he_pos : 0 < e
        · left
          exact hmono.injOn he_pos he₀.2 (by simpa [g] using (he.trans he₀.1.symm))
        · exact Or.inr he_pos
      exact measure_mono_null hsub (measure_union_null (measure_singleton e₀) hnonpos)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine measure_mono_null (fun e he ↦ ?_) hnonpos
      intro he_pos
      have hmem : e ∈ g ⁻¹' {x} ∩ Ioi 0 := ⟨he, he_pos⟩
      rw [hne] at hmem
      exact hmem
  · rw [hillHorrorMeasure_of_nonpos (not_lt.mp hα)]
    simp

/-- Every `hillHorrorMeasure α` is concentrated on the open positive half-line `(0, ∞)`. -/
theorem ae_pos_hillHorrorMeasure (α : ℝ) : ∀ᵐ x ∂hillHorrorMeasure α, 0 < x := by
  by_cases hα : 0 < α
  · rw [hillHorrorMeasure_of_pos hα,
      ae_map_iff (by fun_prop : Measurable fun e : ℝ ↦ e * Real.exp (e / α)).aemeasurable
        measurableSet_Ioi]
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    exact mul_pos he (Real.exp_pos _)
  · rw [hillHorrorMeasure_of_nonpos (not_lt.mp hα)]
    simp

/-- For `α > 0` and `p ∈ (0, 1)`, the Hill-horror quantile equals
`-Real.log (1 - p) * (1 - p) ^ (-1 / α)`. -/
theorem quantile_hillHorrorMeasure (hα : 0 < α) (hp : p ∈ Set.Ioo 0 1) :
    (hillHorrorMeasure α).quantile p = -Real.log (1 - p) * (1 - p) ^ (-1 / α) := by
  rw [hillHorrorMeasure_of_pos hα]
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hg_cont : Continuous fun e : ℝ ↦ e * Real.exp (e / α) := by fun_prop
  rw [Measure.quantile_map_of_monotoneOn ordConnected_Ioi
      (TauCeti.Probability.ae_pos_expMeasure 1)
      ((hillHorrorExpMap_strictMonoOn hα).mono Ioi_subset_Ici_self).monotoneOn
      hg_cont.continuousOn hp.1 hp.2,
    TauCeti.Probability.quantile_expMeasure one_pos hp, div_one,
    Real.rpow_def_of_pos (sub_pos.mpr hp.2)]
  congr 2
  ring

/-- For `α > 0` and `x ≤ 0`, the Hill-horror CDF vanishes. -/
theorem cdf_hillHorrorMeasure_of_nonpos (hα : 0 < α) (hx : x ≤ 0) :
    cdf (hillHorrorMeasure α) x = 0 := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) :=
    isProbabilityMeasure_hillHorrorMeasure hα
  have hnull : hillHorrorMeasure α (Iic x) = 0 :=
    measure_mono_null (fun y hy ↦ not_lt.mpr (Set.mem_Iic.mp hy |>.trans hx))
      (ae_iff.mp (ae_pos_hillHorrorMeasure α))
  rw [cdf_eq_real, measureReal_def, hnull, ENNReal.toReal_zero]

/-- For `α > 0` and `0 < x`, the Hill-horror CDF is strictly positive. -/
theorem cdf_hillHorrorMeasure_pos (hα : 0 < α) (hx : 0 < x) :
    0 < cdf (hillHorrorMeasure α) x := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) :=
    isProbabilityMeasure_hillHorrorMeasure hα
  have hcont : ContinuousAt (hillHorrorQuantileFormula α) 0 := by
    unfold hillHorrorQuantileFormula
    refine ContinuousAt.mul ?_ ?_
    · exact (Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.sub continuousAt_id) |>.neg
    · exact ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const
        (Or.inl (by norm_num))
  have h0 : hillHorrorQuantileFormula α 0 = 0 := by
    simp [hillHorrorQuantileFormula]
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ), hillHorrorQuantileFormula α p < x :=
    hcont.tendsto.eventually (gt_mem_nhds (by simpa [h0] using hx))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let q : ℝ := min (δ / 2) (1 / 2)
  have hq0 : 0 < q := lt_min (half_pos hδ) (by norm_num)
  have hq1 : q < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hq_dist : dist q 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hq0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hq_lt : (hillHorrorMeasure α).quantile q < x := by
    rw [quantile_hillHorrorMeasure hα ⟨hq0, hq1⟩]
    exact hball hq_dist
  exact hq0.trans_le ((Measure.quantile_le_iff _ hq0 hq1).mp hq_lt.le)

/-- For `α > 0` and every `x : ℝ`, the Hill-horror CDF is strictly less than `1`. -/
theorem cdf_hillHorrorMeasure_lt_one (hα : 0 < α) (x : ℝ) :
    cdf (hillHorrorMeasure α) x < 1 := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) :=
    isProbabilityMeasure_hillHorrorMeasure hα
  let d : ℝ := min (1 / 2) (Real.exp (-x) / 2)
  have hd_pos : 0 < d := lt_min (by norm_num) (half_pos (Real.exp_pos _))
  have hd_half : d ≤ 1 / 2 := min_le_left _ _
  let q : ℝ := 1 - d
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have h1q : 1 - q = d := by dsimp [q]; ring
  have h1q_pos : 0 < 1 - q := by rw [h1q]; exact hd_pos
  have h1q_le1 : 1 - q ≤ 1 := by rw [h1q]; linarith
  have hlog : x < -Real.log (1 - q) := by
    rw [h1q, lt_neg, Real.log_lt_iff_lt_exp hd_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos _))
  have hrpow : 1 ≤ (1 - q) ^ (-1 / α) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1q_pos h1q_le1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hα.le)
  have hq_gt : x < (hillHorrorMeasure α).quantile q := by
    rw [quantile_hillHorrorMeasure hα ⟨hq0, hq1⟩]
    refine hlog.trans_le ?_
    exact le_mul_of_one_le_right (by linarith [Real.log_nonpos h1q_pos.le h1q_le1]) hrpow
  exact ((Measure.lt_quantile_iff _ hq0 hq1).mp hq_gt).trans hq1

/-- For `α > 0`, the Hill-horror CDF is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_hillHorrorMeasure (hα : 0 < α) :
    StrictMonoOn (cdf (hillHorrorMeasure α)) (Set.Ici 0) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) :=
    isProbabilityMeasure_hillHorrorMeasure hα
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [cdf_hillHorrorMeasure_of_nonpos hα le_rfl]
    exact cdf_hillHorrorMeasure_pos hα hxy
  · let g : ℝ → ℝ := fun e ↦ e * Real.exp (e / α)
    have hg_cont : Continuous g := by fun_prop
    have hgy : y ≤ g y := by
      dsimp only [g]
      exact le_mul_of_one_le_right (hx_pos.trans hxy).le
        (Real.one_le_exp (div_nonneg (hx_pos.trans hxy).le hα.le))
    have hg0 : g 0 = 0 := by simp [g]
    have hx_mem : x ∈ Icc (g 0) (g y) := ⟨by rw [hg0]; exact hx_pos.le, hxy.le.trans hgy⟩
    have hy_mem : y ∈ Icc (g 0) (g y) := ⟨by rw [hg0]; exact (hx_pos.trans hxy).le, hgy⟩
    obtain ⟨e₁, he₁, hge₁⟩ :=
      intermediate_value_Icc (hx_pos.trans hxy).le hg_cont.continuousOn hx_mem
    obtain ⟨e₂, he₂, hge₂⟩ :=
      intermediate_value_Icc (hx_pos.trans hxy).le hg_cont.continuousOn hy_mem
    have he₁_pos : 0 < e₁ := by
      by_contra hle
      have : e₁ = 0 := le_antisymm (not_lt.mp hle) he₁.1
      rw [this, hg0] at hge₁
      exact hx_pos.ne hge₁
    have he₁₂ : e₁ < e₂ := by
      by_contra hle
      have hge := (hillHorrorExpMap_strictMonoOn hα).monotoneOn he₂.1 he₁.1 (not_lt.mp hle)
      dsimp only [g] at hge₁ hge₂
      linarith
    have hsub : Ioc e₁ e₂ ⊆ g ⁻¹' Ioc x y := by
      intro e he
      have he0 : 0 ≤ e := he₁_pos.le.trans he.1.le
      refine ⟨?_, ?_⟩
      · rw [← hge₁]
        exact hillHorrorExpMap_strictMonoOn hα he₁.1 he0 he.1
      · rw [← hge₂]
        exact (hillHorrorExpMap_strictMonoOn hα).monotoneOn he0 he₂.1 he.2
    have hdiff_pos : 0 < Real.exp (-e₁) - Real.exp (-e₂) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg he₁₂))
    have hIoc_pos : 0 < (expMeasure 1).real (Ioc e₁ e₂) := by
      rw [Measure.measureReal_Ioc_eq_cdf_sub _ he₁₂.le, cdf_expMeasure_eq one_pos,
        cdf_expMeasure_eq one_pos, ite_eq_left he₁.1, ite_eq_left he₂.1]
      simpa [one_mul] using hdiff_pos
    have hcdf_sub : 0 < cdf (hillHorrorMeasure α) y - cdf (hillHorrorMeasure α) x := by
      rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hxy.le, hillHorrorMeasure_of_pos hα,
        Measure.real_def, Measure.map_apply hg_cont.measurable measurableSet_Ioc]
      exact hIoc_pos.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub))
    linarith

/-- For `α > 0`, the Hill-horror CDF is continuous on `ℝ`. -/
theorem continuous_cdf_hillHorrorMeasure (hα : 0 < α) :
    Continuous (cdf (hillHorrorMeasure α)) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) :=
    isProbabilityMeasure_hillHorrorMeasure hα
  exact Measure.continuous_cdf_of_noAtoms (hillHorrorMeasure α)

private lemma strictMonoOn_cdf_hillHorrorMeasure_preimage (hα : 0 < α) :
    StrictMonoOn (cdf (hillHorrorMeasure α)) (cdf (hillHorrorMeasure α) ⁻¹' Set.Ioo 0 1) :=
  (strictMonoOn_cdf_hillHorrorMeasure hα).mono fun x hx ↦ by
    by_contra hnx
    rw [mem_Ici, not_le] at hnx
    rw [mem_preimage, cdf_hillHorrorMeasure_of_nonpos hα hnx.le] at hx
    exact lt_irrefl 0 hx.1

/-- For `α > 0` and `p ∈ (0, 1)`, the Hill-horror quantile function is continuous at `p`. -/
theorem continuousAt_quantile_hillHorrorMeasure (hα : 0 < α) (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt (hillHorrorMeasure α).quantile p :=
  (Measure.continuousOn_quantile (hillHorrorMeasure α)
    (strictMonoOn_cdf_hillHorrorMeasure_preimage hα) p hp).continuousAt (isOpen_Ioo.mem_nhds hp)

/-- **Hill-horror CDF/quantile inversion identity.** For `α > 0` and `x > 0`, the CDF value
`p = cdf (hillHorrorMeasure α) x` lies in `(0, 1)` and satisfies
`-Real.log (1 - p) * (1 - p) ^ (-1 / α) = x`. -/
theorem cdf_hillHorrorMeasure_eq_one_sub_of_quantile (hα : 0 < α) (hx : 0 < x) :
    cdf (hillHorrorMeasure α) x ∈ Set.Ioo 0 1 ∧
      -Real.log (1 - cdf (hillHorrorMeasure α) x) *
        (1 - cdf (hillHorrorMeasure α) x) ^ (-1 / α) = x := by
  have hp : cdf (hillHorrorMeasure α) x ∈ Set.Ioo 0 1 :=
    ⟨cdf_hillHorrorMeasure_pos hα hx, cdf_hillHorrorMeasure_lt_one hα x⟩
  refine ⟨hp, ?_⟩
  rw [← quantile_hillHorrorMeasure hα hp]
  exact Measure.quantile_cdf (hillHorrorMeasure α)
    (strictMonoOn_cdf_hillHorrorMeasure_preimage hα) hp

/-! ### 2. Fréchet Quantile & CDF Regularity -/

/-- For positive shape `α > 0` and scale `s > 0`, the Fréchet CDF is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_cdf_frechetScaleMeasure (hα : 0 < α) (hs : 0 < s) :
    StrictMonoOn (cdf (frechetScaleMeasure α s)) (Set.Ici 0) := by
  intro x hx y _ hxy
  have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [cdf_frechetScaleMeasure_of_nonpos hα hs le_rfl,
      cdf_frechetScaleMeasure_of_pos hα hs hy_pos]
    exact Real.exp_pos _
  · rw [cdf_frechetScaleMeasure_of_pos hα hs hx_pos, cdf_frechetScaleMeasure_of_pos hα hs hy_pos,
      Real.exp_lt_exp, neg_lt_neg_iff]
    exact Real.rpow_lt_rpow_of_neg (div_pos hx_pos hs) (div_lt_div_of_pos_right hxy hs)
      (neg_neg_of_pos hα)

/-- For `α > 0`, `s > 0`, and `p ∈ (0, 1)`, the Fréchet quantile equals
`s * (-Real.log p) ^ (-1 / α)`. -/
theorem quantile_frechetScaleMeasure (hα : 0 < α) (hs : 0 < s) (hp : p ∈ Set.Ioo 0 1) :
    (frechetScaleMeasure α s).quantile p = s * (-Real.log p) ^ (-1 / α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α s) :=
    isProbabilityMeasure_frechetScaleMeasure hα hs
  have hlog : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp.1 hp.2)
  have hx_pos : 0 < s * (-Real.log p) ^ (-1 / α) :=
    mul_pos hs (Real.rpow_pos_of_pos hlog _)
  have hcdf : cdf (frechetScaleMeasure α s) (s * (-Real.log p) ^ (-1 / α)) = p := by
    rw [cdf_frechetScaleMeasure_of_pos hα hs hx_pos, mul_div_cancel_left₀ _ hs.ne',
      ← Real.rpow_mul hlog.le, show (-1 / α) * (-α) = 1 by field_simp [hα.ne'],
      Real.rpow_one, neg_neg, Real.exp_log hp.1]
  exact (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (frechetScaleMeasure α s)
    ordConnected_Ici ((ae_pos_frechetScaleMeasure α s).mono fun _ h ↦ h.le)
    (continuous_cdf_frechetScaleMeasure hα hs)
    (strictMonoOn_cdf_frechetScaleMeasure hα hs) hp).mpr ⟨hx_pos.le, hcdf⟩

/-- For `α > 0`, `s > 0`, and `p ∈ (0, 1)`, the Fréchet quantile function is continuous at `p`. -/
theorem continuousAt_quantile_frechetScaleMeasure (hα : 0 < α) (hs : 0 < s)
    (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt (frechetScaleMeasure α s).quantile p := by
  have hmono : StrictMonoOn (cdf (frechetScaleMeasure α s))
      (cdf (frechetScaleMeasure α s) ⁻¹' Set.Ioo 0 1) :=
    (strictMonoOn_cdf_frechetScaleMeasure hα hs).mono fun y hy ↦ by
      by_contra hny
      rw [mem_Ici, not_le] at hny
      rw [mem_preimage, cdf_frechetScaleMeasure_of_nonpos hα hs hny.le] at hy
      exact lt_irrefl 0 hy.1
  exact (Measure.continuousOn_quantile (frechetScaleMeasure α s) hmono p hp).continuousAt
    (isOpen_Ioo.mem_nhds hp)

/-! ### 3. Pareto CDF Strict Monotonicity & Quantile Continuity -/

/-- For positive threshold `t > 0` and shape `α > 0`, the Pareto CDF is strictly increasing on
`[t, ∞)`. -/
theorem strictMonoOn_cdf_paretoMeasure (ht : 0 < t) (hα : 0 < α) :
    StrictMonoOn (cdf (paretoMeasure t α)) (Set.Ici t) := by
  intro x hx y hy hxy
  rw [TauCeti.Probability.cdf_paretoMeasure_eq ht hα x,
    TauCeti.Probability.cdf_paretoMeasure_eq ht hα y,
    ite_eq_right (not_lt.mpr hx), ite_eq_right (not_lt.mpr hy)]
  refine sub_lt_sub_left ?_ 1
  exact Real.rpow_lt_rpow (div_pos ht (ht.trans_le hy)).le
    (div_lt_div_of_pos_left ht (ht.trans_le hx) hxy) hα

/-- For `t > 0` and `α > 0`, the Pareto CDF is continuous on `ℝ`. -/
theorem continuous_cdf_paretoMeasure (ht : 0 < t) (hα : 0 < α) :
    Continuous (cdf (paretoMeasure t α)) := by
  let _ : IsProbabilityMeasure (paretoMeasure t α) := isProbabilityMeasure_paretoMeasure ht hα
  let _ : NullSingletonClass (paretoMeasure t α) := by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    infer_instance
  exact Measure.continuous_cdf_of_noAtoms (paretoMeasure t α)

/-- For `t > 0`, `α > 0`, and `p ∈ (0, 1)`, the Pareto quantile function is continuous at `p`. -/
theorem continuousAt_quantile_paretoMeasure (ht : 0 < t) (hα : 0 < α) (hp : p ∈ Set.Ioo 0 1) :
    ContinuousAt (paretoMeasure t α).quantile p := by
  have hmono : StrictMonoOn (cdf (paretoMeasure t α))
      (cdf (paretoMeasure t α) ⁻¹' Set.Ioo 0 1) :=
    (strictMonoOn_cdf_paretoMeasure ht hα).mono fun y hy ↦ by
      by_contra hny
      rw [mem_Ici, not_le] at hny
      rw [mem_preimage, TauCeti.Probability.cdf_paretoMeasure_eq ht hα y, ite_eq_left hny] at hy
      exact lt_irrefl 0 hy.1
  exact (Measure.continuousOn_quantile (paretoMeasure t α) hmono p hp).continuousAt
    (isOpen_Ioo.mem_nhds hp)

/-! ### 4. Exact Fréchet/Weibull Threshold `α₀` -/

/-- The exact shape threshold `α₀ = log (log 4 / log (4 / 3)) / log (4 / 3)` separating zero and
positive left-outlier probability in the Fréchet family (and right-outlier threshold behavior in the
reflected Weibull family). -/
def frechetThresholdAlpha : ℝ :=
  Real.log (Real.log 4 / Real.log (4 / 3)) / Real.log (4 / 3)

/-- Definitional unfolding of `frechetThresholdAlpha`. -/
theorem frechetThresholdAlpha_def :
    frechetThresholdAlpha = Real.log (Real.log 4 / Real.log (4 / 3)) / Real.log (4 / 3) := rfl

private lemma log_four_thirds_pos : 0 < Real.log (4 / 3) :=
  Real.log_pos (by norm_num)

private lemma log_four_thirds_lt_log_four : Real.log (4 / 3) < Real.log 4 :=
  Real.log_lt_log (by norm_num) (by norm_num)

private lemma one_lt_log_four_div_log_four_thirds :
    1 < Real.log 4 / Real.log (4 / 3) :=
  (one_lt_div log_four_thirds_pos).mpr log_four_thirds_lt_log_four

/-- The Fréchet/Weibull shape threshold `frechetThresholdAlpha` is strictly positive. -/
theorem frechetThresholdAlpha_pos : 0 < frechetThresholdAlpha := by
  rw [frechetThresholdAlpha_def]
  exact div_pos (Real.log_pos one_lt_log_four_div_log_four_thirds) log_four_thirds_pos

private lemma log_four_div_log_four_thirds_bounds :
    (4.818 : ℝ) < Real.log 4 / Real.log (4 / 3) ∧
      Real.log 4 / Real.log (4 / 3) < (4.82 : ℝ) := by
  have h4lo : (1.3862943606 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_gt_d9]
  have h4hi : Real.log 4 < (1.3862943616 : ℝ) := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have hlog43 : Real.log (4 / 3) = Real.log 4 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have h43lo : (0.2876820718 : ℝ) < Real.log (4 / 3) := by
    rw [hlog43]
    linarith [Real.log_three_lt_d9]
  have h43hi : Real.log (4 / 3) < (0.2876820731 : ℝ) := by
    rw [hlog43]
    linarith [Real.log_three_gt_d9]
  refine ⟨(lt_div_iff₀ log_four_thirds_pos).mpr ?_, (div_lt_iff₀ log_four_thirds_pos).mpr ?_⟩
  · nlinarith
  · nlinarith

/-- Sharper lower bound: `5.4 < frechetThresholdAlpha`. -/
theorem frechetThresholdAlpha_gt_27_div_5 : (27 : ℝ) / 5 < frechetThresholdAlpha := by
  rw [frechetThresholdAlpha_def, div_lt_div_iff₀ (by norm_num) log_four_thirds_pos]
  have hlhs : (27 : ℝ) * Real.log (4 / 3) = Real.log (((4 : ℝ) / 3) ^ (27 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hrhs : Real.log (Real.log 4 / Real.log (4 / 3)) * 5 =
      Real.log ((Real.log 4 / Real.log (4 / 3)) ^ (5 : ℕ)) := by
    rw [Real.log_pow, mul_comm]; norm_num
  rw [hlhs, hrhs]
  refine Real.log_lt_log (by norm_num) ?_
  have hlo : (4.818 : ℝ) < Real.log 4 / Real.log (4 / 3) :=
    log_four_div_log_four_thirds_bounds.1
  calc
    ((4 : ℝ) / 3) ^ 27 < (4.818 : ℝ) ^ 5 := by norm_num
    _ < (Real.log 4 / Real.log (4 / 3)) ^ 5 :=
      pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)

/-- Sharper upper bound: `frechetThresholdAlpha < 5.5`. -/
theorem frechetThresholdAlpha_lt_11_div_2 : frechetThresholdAlpha < (11 : ℝ) / 2 := by
  rw [frechetThresholdAlpha_def, div_lt_div_iff₀ log_four_thirds_pos (by norm_num)]
  have hlhs : Real.log (Real.log 4 / Real.log (4 / 3)) * 2 =
      Real.log ((Real.log 4 / Real.log (4 / 3)) ^ (2 : ℕ)) := by
    rw [Real.log_pow, mul_comm]; norm_num
  have hrhs : (11 : ℝ) * Real.log (4 / 3) = Real.log (((4 : ℝ) / 3) ^ (11 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  rw [hlhs, hrhs]
  refine Real.log_lt_log (pow_pos (by positivity) 2) ?_
  have hhi : Real.log 4 / Real.log (4 / 3) < (4.82 : ℝ) :=
    log_four_div_log_four_thirds_bounds.2
  calc
    (Real.log 4 / Real.log (4 / 3)) ^ 2 < (4.82 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hhi (by positivity) (by norm_num)
    _ < ((4 : ℝ) / 3) ^ 11 := by norm_num

/-- Coarse lower bound: `5 < frechetThresholdAlpha`. -/
theorem frechetThresholdAlpha_gt_five : 5 < frechetThresholdAlpha := by
  linarith [frechetThresholdAlpha_gt_27_div_5]

/-- Coarse upper bound: `frechetThresholdAlpha < 6`. -/
theorem frechetThresholdAlpha_lt_six : frechetThresholdAlpha < 6 := by
  linarith [frechetThresholdAlpha_lt_11_div_2]

private lemma rpow_log_ratio_lt_four_thirds_iff (hα : 0 < α) :
    (Real.log 4 / Real.log (4 / 3)) ^ (1 / α) < (4 : ℝ) / 3 ↔
      frechetThresholdAlpha < α := by
  have ha : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log (4 / 3) := log_four_thirds_pos
  calc
    (Real.log 4 / Real.log (4 / 3)) ^ (1 / α) < (4 : ℝ) / 3
        ↔ Real.log ((Real.log 4 / Real.log (4 / 3)) ^ (1 / α)) < Real.log (4 / 3) :=
          (Real.log_lt_log_iff (Real.rpow_pos_of_pos (div_pos ha hb) _) (by norm_num)).symm
    _ ↔ (1 / α) * Real.log (Real.log 4 / Real.log (4 / 3)) < Real.log (4 / 3) := by
          rw [Real.log_rpow (div_pos ha hb)]
    _ ↔ frechetThresholdAlpha < α := by
          rw [frechetThresholdAlpha_def, one_div, inv_mul_eq_div, div_lt_iff₀ hα,
            div_lt_iff₀ hb, mul_comm]

/-- For `α > 0`, `4 * (log 4) ^ (-1 / α) - 3 * (log (4 / 3)) ^ (-1 / α) > 0` if and only if
`frechetThresholdAlpha < α`. -/
theorem four_mul_log_four_rpow_sub_pos_iff (hα : 0 < α) :
    0 < 4 * (Real.log 4) ^ (-1 / α) - 3 * (Real.log (4 / 3)) ^ (-1 / α) ↔
      frechetThresholdAlpha < α := by
  have ha : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log (4 / 3) := log_four_thirds_pos
  have ha_pow : 0 < (Real.log 4) ^ (1 / α) := Real.rpow_pos_of_pos ha _
  have hb_pow : 0 < (Real.log (4 / 3)) ^ (1 / α) := Real.rpow_pos_of_pos hb _
  have hneg_a : (Real.log 4) ^ (-1 / α) = ((Real.log 4) ^ (1 / α))⁻¹ := by
    rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg ha.le]
  have hneg_b : (Real.log (4 / 3)) ^ (-1 / α) = ((Real.log (4 / 3)) ^ (1 / α))⁻¹ := by
    rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg hb.le]
  rw [← rpow_log_ratio_lt_four_thirds_iff hα, Real.div_rpow ha.le hb.le,
    div_lt_div_iff₀ hb_pow (by norm_num : (0 : ℝ) < 3), hneg_a, hneg_b, sub_pos,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_lt_div_iff₀ hb_pow ha_pow]
  constructor <;> intro h <;> linarith

/-- For `α > 0`, `3 * (log 4) ^ (1 / α) - 4 * (log (4 / 3)) ^ (1 / α) > 0` if and only if
`α < frechetThresholdAlpha`. -/
theorem three_mul_log_four_rpow_sub_pos_iff (hα : 0 < α) :
    0 < 3 * (Real.log 4) ^ (1 / α) - 4 * (Real.log (4 / 3)) ^ (1 / α) ↔
      α < frechetThresholdAlpha := by
  have ha : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log (4 / 3) := log_four_thirds_pos
  have hb_pow : 0 < (Real.log (4 / 3)) ^ (1 / α) := Real.rpow_pos_of_pos hb _
  calc
    0 < 3 * (Real.log 4) ^ (1 / α) - 4 * (Real.log (4 / 3)) ^ (1 / α)
        ↔ (4 : ℝ) / 3 < (Real.log 4 / Real.log (4 / 3)) ^ (1 / α) := by
          rw [sub_pos, Real.div_rpow ha.le hb.le,
            div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hb_pow]
          constructor <;> intro h <;> linarith
    _ ↔ Real.log (4 / 3) < Real.log ((Real.log 4 / Real.log (4 / 3)) ^ (1 / α)) :=
          (Real.log_lt_log_iff (by norm_num)
            (Real.rpow_pos_of_pos (div_pos ha hb) _)).symm
    _ ↔ Real.log (4 / 3) < (1 / α) * Real.log (Real.log 4 / Real.log (4 / 3)) := by
          rw [Real.log_rpow (div_pos ha hb)]
    _ ↔ α < frechetThresholdAlpha := by
          rw [frechetThresholdAlpha_def, lt_div_iff₀ hb, one_div, inv_mul_eq_div,
            lt_div_iff₀ hα, mul_comm]

/-- For `α > 0`, `3 * (log 4) ^ (1 / α) - 4 * (log (4 / 3)) ^ (1 / α) < 0` if and only if
`frechetThresholdAlpha < α`. -/
theorem three_mul_log_four_rpow_sub_neg_iff (hα : 0 < α) :
    3 * (Real.log 4) ^ (1 / α) - 4 * (Real.log (4 / 3)) ^ (1 / α) < 0 ↔
      frechetThresholdAlpha < α := by
  have ha : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log (4 / 3) := log_four_thirds_pos
  have hb_pow : 0 < (Real.log (4 / 3)) ^ (1 / α) := Real.rpow_pos_of_pos hb _
  rw [← rpow_log_ratio_lt_four_thirds_iff hα, sub_neg, Real.div_rpow ha.le hb.le,
    div_lt_div_iff₀ hb_pow (by norm_num : (0 : ℝ) < 3)]
  constructor <;> intro h <;> linarith

/-! ### 5. Regular Variation of Pareto and Fréchet Survival Functions -/

/-- For `t > 0` and `α > 0`, the Pareto survival function is regularly varying of index `-α`. -/
theorem isRegularlyVarying_survivalFun_paretoMeasure (ht : 0 < t) (hα : 0 < α) :
    Asymptotics.IsRegularlyVarying (survivalFun (paretoMeasure t α)) (-α) := by
  have hbase : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ x ^ (-α) * t ^ α) (-α) :=
    (Asymptotics.isSlowlyVarying_const (Real.rpow_pos_of_pos ht α)).rpow_mul (-α)
  refine hbase.congr ?_
  filter_upwards [eventually_ge_atTop t] with x hx
  have hx_pos : 0 < x := ht.trans_le hx
  rw [survivalFun_def, TauCeti.Probability.cdf_paretoMeasure_eq ht hα x,
    ite_eq_right (not_lt.mpr hx), sub_sub_cancel, Real.div_rpow ht.le hx_pos.le,
    Real.rpow_neg hx_pos.le, div_eq_mul_inv, mul_comm]

/-- For `α > 0` and `s > 0`, the Fréchet survival function is regularly varying of index `-α`. -/
theorem isRegularlyVarying_survivalFun_frechetScaleMeasure (hα : 0 < α) (hs : 0 < s) :
    Asymptotics.IsRegularlyVarying (survivalFun (frechetScaleMeasure α s)) (-α) := by
  have hbase : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ x ^ (-α) * s ^ α) (-α) :=
    (Asymptotics.isSlowlyVarying_const (Real.rpow_pos_of_pos hs α)).rpow_mul (-α)
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.exp h - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add, Real.exp_zero, smul_eq_mul] using
      (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have hu : Tendsto (fun x : ℝ ↦ -(x ^ (-α) * s ^ α)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_mul, neg_zero] using
        ((tendsto_rpow_neg_atTop hα).mul_const (s ^ α)).neg
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact neg_ne_zero.mpr (mul_pos (Real.rpow_pos_of_pos hx _)
        (Real.rpow_pos_of_pos hs _)).ne'
  have hdiv : Tendsto
      (fun x : ℝ ↦ survivalFun (frechetScaleMeasure α s) x / (x ^ (-α) * s ^ α))
      atTop (𝓝 1) := by
    refine (hslope.comp hu).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [survivalFun_def, cdf_frechetScaleMeasure_of_pos hα hs hx,
      Real.div_rpow hx.le hs.le, Real.rpow_neg hs.le, div_inv_eq_mul]
    have hne : x ^ (-α) * s ^ α ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hs _)).ne'
    field_simp [hne]
    ring
  exact hbase.of_isEquivalent
    ((Asymptotics.isEquivalent_iff_tendsto_one (hbase.eventually_ne_zero)).mpr hdiv)

end Papers.arxiv_1807_04751
