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

public import Papers.arxiv_1807_04751.OutlierCharacteristics
public import Papers.arxiv_1807_04751.HeavyTailedLaws
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Quantile
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gumbel.PDF
import TauCeti.Probability.Distributions.StudentT.Cdf
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Parametric Examples and Counterexamples for Extreme Outlier Characteristics

This module computes the quartiles, interquartile range, extreme outlier fences, and left/right
extreme outlier probabilities `p_{eL}`, `p_{eR}`, `p_{e2}` across all parametric distribution
families treated in Section 2 of Pavlina Jordanova and Monika P. Peteva, *"Tails and probabilities
for extreme outliers"* (`arXiv:1807.04751v1`), under standard Lean axioms. It also constructs
formal counterexamples and sharp characterizations for the discrepancies in Section 2.

## Main declarations

* Uniform distribution: `quartile1_uniformMeasure`, `quartile3_uniformMeasure`,
  `iqr_uniformMeasure`, `leftOutlierFence_uniformMeasure`, `rightOutlierFence_uniformMeasure`,
  `probExtremeLeft_uniformMeasure`, `probExtremeRight_uniformMeasure`,
  `probExtremeTwo_uniformMeasure`.
* Exponential distribution: `quartile1_expMeasure`, `quartile3_expMeasure`, `iqr_expMeasure`,
  `leftOutlierFence_expMeasure`, `leftOutlierFence_expMeasure_neg`, `probExtremeLeft_expMeasure`,
  `rightOutlierFence_expMeasure`, `probExtremeRight_expMeasure`, `probExtremeTwo_expMeasure`.
* Gamma distribution: scale-invariance reductions `probExtremeLeft_gammaMeasure`,
  `probExtremeRight_gammaMeasure`, `probExtremeTwo_gammaMeasure`, together with
  `probExtremeLeft_gammaMeasure_600_pos` (via Chebyshev's inequality) and
  `probExtremeRight_gammaMeasure_pos`.
* Normal distribution: affine reduction to `gaussianReal 0 1`, symmetry identities, and positivity
  `probExtremeLeft_gaussianReal_pos`, `probExtremeRight_gaussianReal_pos`.
* Student's t distribution: symmetry and positivity for all `0 < ν`, plus exact Cauchy formulas
  at `ν = 1` (`probExtremeLeft_studentTMeasure_one`, `probExtremeRight_studentTMeasure_one`).
* Pareto distribution: exact quartiles, `leftOutlierFence_paretoMeasure_le`,
  `probExtremeLeft_paretoMeasure`, and `probExtremeRight_paretoMeasure`.
* Fréchet distribution: location-scale quartiles, exact `probExtremeRight_frechet_add`, and sharp
  threshold equivalence `probExtremeLeft_frechet_add_eq_zero_iff`.
* Negative Weibull distribution: `negWeibullMeasure`, `cdf_negWeibullMeasure_eq`,
  `quantile_negWeibullMeasure`, exact `probExtremeLeft_negWeibullMeasure`, sharp thresholds
  `lt_rightOutlierFence_negWeibullMeasure_iff`, `probExtremeRight_negWeibullMeasure_eq_zero_iff`,
  and counterexamples at `α = 6`.
* Gumbel distribution: exact quartiles, outlier probabilities `probExtremeLeft_gumbelMeasure` and
  `probExtremeRight_gumbelMeasure`, and the comparison
  `three_mul_probExtremeRight_gumbelMeasure_lt_expMeasure`.
* Hill-horror distribution: exact quartiles, `leftOutlierFence_hillHorrorMeasure_neg`,
  `probExtremeLeft_hillHorrorMeasure`, `rightOutlierFence_hillHorrorMeasure_pos`, and
  `probExtremeRight_hillHorrorMeasure_pos`.
* Continuous symmetric counterexample to Theorem 1(a) and 1(d): `symmetricFlatQuartileMeasure`,
  `cdf_symmetricFlatQuartileMeasure_neg`, `isNegInvariant_symmetricFlatQuartileMeasure`,
  `probExtremeLeft_ne_probExtremeRight_neg_symmetricFlatQuartileMeasure`, and
  `probExtremeLeft_map_neg_one_ne_probExtremeRight_symmetricFlatQuartileMeasure`.

## Source correspondence

Corresponds to `AMiTaNSOutliers.tex` (`arXiv:1807.04751v1`), Section 2 (lines 103–240):
* Uniform distribution (line 125) and Examples 1–9 (lines 144–240).

## Formalization Notes

See `## Formalization Notes` in `README.md` for full details:
* Theorem 1(a) and 1(d) (lines 105 and 108): `symmetricFlatQuartileMeasure` is a continuous,
  negation-invariant probability law satisfying `cdf μ (-x) = 1 - cdf μ x` for all `x`, yet
  `probExtremeLeft μ = 0 ≠ 1 / 44 = probExtremeRight μ.neg` because of a flat plateau of `cdf μ`
  on `[1, 3]` at level `3 / 4`.
* Example 2 (Gamma distribution, line 150): `probExtremeLeft (gammaMeasure 600 β) > 0` for all
  `β > 0` (against `p_{eL}(X) = 0`), and `probExtremeRight (gammaMeasure α β) > 0` for all
  `α > 0, β > 0` (against `p_{eR}(X) > 0` only for `α < 1`).
* Example 7 (Negative Weibull distribution, lines 218–219): `rightOutlierFence < μ` and
  `0 < probExtremeRight` hold whenever `frechetThresholdAlpha < α` (e.g. `α = 6`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1807_04751

variable {a b α β γ δ lam μ ν σ x : ℝ}

/-! ### Shared Private Helpers -/

private lemma one_fourth_mem_Ioo : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
private lemma three_fourths_mem_Ioo : (3 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩

private lemma neg_log_one_fourth : -Real.log (1 - 1 / 4 : ℝ) = Real.log (4 / 3) := by
  have h : (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
  rw [h, Real.log_inv, neg_neg]

private lemma neg_log_three_fourths : -Real.log (1 - 3 / 4 : ℝ) = Real.log 4 := by
  have h : (1 - 3 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
  rw [h, Real.log_inv, neg_neg]

private lemma neg_log_quarter : -Real.log (1 / 4 : ℝ) = Real.log 4 := by
  rw [one_div, Real.log_inv, neg_neg]

private lemma neg_log_three_quarters : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) := by
  have h : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
  rw [h, Real.log_inv, neg_neg]

private lemma symmetric_cdf_characteristics {m : Measure ℝ} [IsProbabilityMeasure m]
    (hcdf : ∀ x : ℝ, cdf m (-x) = 1 - cdf m x)
    (hmono : StrictMonoOn (cdf m) (cdf m ⁻¹' Ioo 0 1)) :
    quartile1 m = -quartile3 m ∧ leftOutlierFence m = -rightOutlierFence m ∧
      probExtremeLeft m = probExtremeRight m := by
  have hsym := (isNegInvariant_and_noAtoms_of_cdf_neg_eq m hcdf).1
  have hq3 : m.upperQuantile (3 / 4) = m.quantile (3 / 4) :=
    upperQuantile_eq_quantile_of_strictMonoOn m hmono three_fourths_mem_Ioo
  have h14 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
  have hq1 : quartile1 m = -quartile3 m := by
    rw [quartile1_def]
    conv_lhs => rw [← hsym.neg_eq_self]
    rw [Measure.quantile_neg one_fourth_mem_Ioo.1 one_fourth_mem_Ioo.2, h14, hq3, quartile3_def]
  have hfence : leftOutlierFence m = -rightOutlierFence m := by
    rw [leftOutlierFence_def, rightOutlierFence_def, iqr_def, hq1]; ring
  exact ⟨hq1, hfence, probExtremeLeft_eq_probExtremeRight_of_cdf_neg_eq m hcdf
    (upperQuantile_eq_quantile_of_strictMonoOn m hmono one_fourth_mem_Ioo) hq3⟩

/-! ### 1. Uniform Distribution -/

section Uniform

/-- First quartile `a + (b - a) / 4` of the uniform distribution on `(a, b]`. -/
theorem quartile1_uniformMeasure (hab : a < b) :
    quartile1 (TauCeti.Probability.uniformMeasure a b) = a + (b - a) / 4 := by
  rw [quartile1_def, TauCeti.Probability.quantile_uniformMeasure hab one_fourth_mem_Ioo]; ring

/-- Third quartile `a + 3 * (b - a) / 4` of the uniform distribution on `(a, b]`. -/
theorem quartile3_uniformMeasure (hab : a < b) :
    quartile3 (TauCeti.Probability.uniformMeasure a b) = a + 3 * (b - a) / 4 := by
  rw [quartile3_def, TauCeti.Probability.quantile_uniformMeasure hab three_fourths_mem_Ioo]; ring

/-- Interquartile range `(b - a) / 2` of the uniform distribution on `(a, b]`. -/
theorem iqr_uniformMeasure (hab : a < b) :
    iqr (TauCeti.Probability.uniformMeasure a b) = (b - a) / 2 := by
  rw [iqr_def, quartile3_uniformMeasure hab, quartile1_uniformMeasure hab]; ring

/-- Lower extreme outlier fence of the uniform distribution on `(a, b]`. -/
theorem leftOutlierFence_uniformMeasure (hab : a < b) :
    leftOutlierFence (TauCeti.Probability.uniformMeasure a b) = a - 5 * (b - a) / 4 := by
  rw [leftOutlierFence_def, quartile1_uniformMeasure hab, iqr_uniformMeasure hab]; ring

/-- The lower extreme outlier fence of a uniform distribution lies below its lower endpoint `a`. -/
theorem leftOutlierFence_uniformMeasure_le (hab : a < b) :
    leftOutlierFence (TauCeti.Probability.uniformMeasure a b) ≤ a := by
  rw [leftOutlierFence_uniformMeasure hab]; linarith

/-- Upper extreme outlier fence of the uniform distribution on `(a, b]`. -/
theorem rightOutlierFence_uniformMeasure (hab : a < b) :
    rightOutlierFence (TauCeti.Probability.uniformMeasure a b) = b + 5 * (b - a) / 4 := by
  rw [rightOutlierFence_def, quartile3_uniformMeasure hab, iqr_uniformMeasure hab]; ring

/-- The upper extreme outlier fence of a uniform distribution lies above its upper endpoint `b`. -/
theorem le_rightOutlierFence_uniformMeasure (hab : a < b) :
    b ≤ rightOutlierFence (TauCeti.Probability.uniformMeasure a b) := by
  rw [rightOutlierFence_uniformMeasure hab]; linarith

/-- The uniform distribution on `(a, b]` has zero left extreme outlier probability. -/
theorem probExtremeLeft_uniformMeasure (hab : a < b) :
    probExtremeLeft (TauCeti.Probability.uniformMeasure a b) = 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  have hle : probExtremeLeft (TauCeti.Probability.uniformMeasure a b) ≤ 0 := by
    rw [probExtremeLeft_def]
    calc
      (TauCeti.Probability.uniformMeasure a b).real
          (Iio (leftOutlierFence (TauCeti.Probability.uniformMeasure a b)))
          ≤ (TauCeti.Probability.uniformMeasure a b).real (Iic a) :=
            measureReal_mono (Iio_subset_Iic (leftOutlierFence_uniformMeasure_le hab))
      _ = cdf (TauCeti.Probability.uniformMeasure a b) a := (cdf_eq_real _ a).symm
      _ = 0 := by rw [TauCeti.Probability.cdf_uniformMeasure hab a, ite_eq_left le_rfl]
  exact le_antisymm hle (probExtremeLeft_nonneg _)

/-- The uniform distribution on `(a, b]` has zero right extreme outlier probability. -/
theorem probExtremeRight_uniformMeasure (hab : a < b) :
    probExtremeRight (TauCeti.Probability.uniformMeasure a b) = 0 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [probExtremeRight_eq_one_sub_cdf, TauCeti.Probability.cdf_uniformMeasure hab,
    ite_eq_right (not_le.mpr (lt_of_lt_of_le hab (le_rightOutlierFence_uniformMeasure hab))),
    ite_eq_left (le_rightOutlierFence_uniformMeasure hab), sub_self]

/-- The uniform distribution on `(a, b]` has zero two-sided extreme outlier probability. -/
theorem probExtremeTwo_uniformMeasure (hab : a < b) :
    probExtremeTwo (TauCeti.Probability.uniformMeasure a b) = 0 := by
  rw [probExtremeTwo_def, probExtremeLeft_uniformMeasure hab,
    probExtremeRight_uniformMeasure hab, add_zero]

end Uniform

/-! ### 2. Example 1: Exponential Distribution -/

section Exponential

/-- First quartile `log (4 / 3) / lam` of the exponential distribution with rate `lam > 0`. -/
theorem quartile1_expMeasure (hlam : 0 < lam) :
    quartile1 (expMeasure lam) = Real.log (4 / 3) / lam := by
  rw [quartile1_def, TauCeti.Probability.quantile_expMeasure hlam one_fourth_mem_Ioo,
    neg_log_one_fourth]

/-- Third quartile `log 4 / lam` of the exponential distribution with rate `lam > 0`. -/
theorem quartile3_expMeasure (hlam : 0 < lam) :
    quartile3 (expMeasure lam) = Real.log 4 / lam := by
  rw [quartile3_def, TauCeti.Probability.quantile_expMeasure hlam three_fourths_mem_Ioo,
    neg_log_three_fourths]

/-- Interquartile range `log 3 / lam` of the exponential distribution with rate `lam > 0`. -/
theorem iqr_expMeasure (hlam : 0 < lam) :
    iqr (expMeasure lam) = Real.log 3 / lam := by
  rw [iqr_def, quartile3_expMeasure hlam, quartile1_expMeasure hlam,
    Real.log_div (by norm_num) (by norm_num)]
  ring

/-- Lower extreme outlier fence `(log 4 - 4 * log 3) / lam` of `expMeasure lam`. -/
theorem leftOutlierFence_expMeasure (hlam : 0 < lam) :
    leftOutlierFence (expMeasure lam) = (Real.log 4 - 4 * Real.log 3) / lam := by
  rw [leftOutlierFence_def, quartile1_expMeasure hlam, iqr_expMeasure hlam,
    Real.log_div (by norm_num) (by norm_num)]
  ring

/-- The lower extreme outlier fence of an exponential law is strictly negative. -/
theorem leftOutlierFence_expMeasure_neg (hlam : 0 < lam) :
    leftOutlierFence (expMeasure lam) < 0 := by
  rw [leftOutlierFence_expMeasure hlam, div_neg_iff]
  have h3p : (4 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (4 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hlog : Real.log 4 < 4 * Real.log 3 := by
    rw [h3p]; exact Real.log_lt_log (by norm_num) (by norm_num)
  exact Or.inr ⟨by linarith, hlam⟩

/-- Every positive-rate exponential law has zero left extreme outlier probability. -/
theorem probExtremeLeft_expMeasure (hlam : 0 < lam) :
    probExtremeLeft (expMeasure lam) = 0 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rw [probExtremeLeft_eq_cdf_of_noAtoms, cdf_expMeasure_eq hlam,
    ite_eq_right (not_le.mpr (leftOutlierFence_expMeasure_neg hlam))]

/-- Upper extreme outlier fence `(log 4 + 3 * log 3) / lam` of `expMeasure lam`. -/
theorem rightOutlierFence_expMeasure (hlam : 0 < lam) :
    rightOutlierFence (expMeasure lam) = (Real.log 4 + 3 * Real.log 3) / lam := by
  rw [rightOutlierFence_def, quartile3_expMeasure hlam, iqr_expMeasure hlam]; ring

/-- Every positive-rate exponential law has right extreme outlier probability `1 / 108`. -/
theorem probExtremeRight_expMeasure (hlam : 0 < lam) :
    probExtremeRight (expMeasure lam) = 1 / 108 := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hrpos : 0 ≤ rightOutlierFence (expMeasure lam) := by
    rw [rightOutlierFence_expMeasure hlam]
    exact div_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))) hlam.le
  rw [probExtremeRight_eq_one_sub_cdf, cdf_expMeasure_eq hlam, ite_eq_left hrpos,
    sub_sub_cancel, rightOutlierFence_expMeasure hlam, mul_div_cancel₀ _ hlam.ne']
  have h3p : (3 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (3 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hlog : Real.log 4 + 3 * Real.log 3 = Real.log 108 := by
    rw [h3p, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hlog, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Every positive-rate exponential law has two-sided extreme outlier probability `1 / 108`. -/
theorem probExtremeTwo_expMeasure (hlam : 0 < lam) :
    probExtremeTwo (expMeasure lam) = 1 / 108 := by
  rw [probExtremeTwo_def, probExtremeLeft_expMeasure hlam, probExtremeRight_expMeasure hlam,
    zero_add]

end Exponential

/-! ### 3. Example 2: Gamma Distribution -/

section Gamma

private lemma gammaMeasure_eq_map_rate_one (α : ℝ) (hβ : 0 < β) :
    (gammaMeasure α 1).map (fun x ↦ β⁻¹ * x) = gammaMeasure α β := by
  rw [TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr hβ), one_div, inv_inv]

/-- The left extreme outlier probability of `gammaMeasure α β` is independent of the rate `β > 0`.
-/
theorem probExtremeLeft_gammaMeasure (α : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    probExtremeLeft (gammaMeasure α β) = probExtremeLeft (gammaMeasure α 1) := by
  let _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  rw [← gammaMeasure_eq_map_rate_one α hβ,
    probExtremeLeft_map_const_mul_pos _ (inv_pos.mpr hβ)]

/-- The right extreme outlier probability of `gammaMeasure α β` is independent of the rate `β > 0`.
-/
theorem probExtremeRight_gammaMeasure (α : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    probExtremeRight (gammaMeasure α β) = probExtremeRight (gammaMeasure α 1) := by
  let _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  rw [← gammaMeasure_eq_map_rate_one α hβ,
    probExtremeRight_map_const_mul_pos _ (inv_pos.mpr hβ)]

/-- The two-sided extreme outlier probability of `gammaMeasure α β` is independent of the rate
`β > 0`. -/
theorem probExtremeTwo_gammaMeasure (α : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    probExtremeTwo (gammaMeasure α β) = probExtremeTwo (gammaMeasure α 1) := by
  let _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  rw [← gammaMeasure_eq_map_rate_one α hβ,
    probExtremeTwo_map_const_mul_pos _ (inv_pos.mpr hβ)]

private lemma gammaMeasure_600_one_chebyshev :
    (gammaMeasure 600 1).real {x | (60 : ℝ) ≤ |x - 600|} ≤ 1 / 6 := by
  let μ : Measure ℝ := gammaMeasure 600 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  have hmem : MemLp id 2 μ := TauCeti.Probability.memLp_id_gammaMeasure (by norm_num) one_pos
  have hmean : μ[id] = 600 := by
    simp [μ]
  have hvar : Var[id; μ] = 600 := by
    simp [μ]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (by norm_num : (0 : ℝ) < 60)
  rw [hmean, hvar] at hcheb
  have hbound : μ.real {x | (60 : ℝ) ≤ |x - 600|} ≤ (ENNReal.ofReal (600 / 60 ^ 2)).toReal := by
    rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  rw [ENNReal.toReal_ofReal (by norm_num)] at hbound
  linarith

/-- For `α = 600`, `β = 1`, Chebyshev's inequality forces the first quartile strictly above
`540`. -/
theorem quartile1_gammaMeasure_600_one_gt : 540 < quartile1 (gammaMeasure 600 1) := by
  let μ : Measure ℝ := gammaMeasure 600 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  rw [quartile1_def, Measure.lt_quantile_iff _ one_fourth_mem_Ioo.1 one_fourth_mem_Ioo.2]
  have hsub : Iic (540 : ℝ) ⊆ {x | (60 : ℝ) ≤ |x - 600|} := fun x hx ↦ by
    simp only [mem_Iic, Set.mem_ofPred_eq] at hx ⊢
    rw [abs_of_nonpos (by linarith)]; linarith
  have hcdf : cdf μ 540 ≤ 1 / 6 := by
    rw [cdf_eq_real]; exact (measureReal_mono hsub).trans gammaMeasure_600_one_chebyshev
  linarith

/-- For `α = 600`, `β = 1`, Chebyshev's inequality bounds the third quartile above by `660`. -/
theorem quartile3_gammaMeasure_600_one_le : quartile3 (gammaMeasure 600 1) ≤ 660 := by
  let μ : Measure ℝ := gammaMeasure 600 1
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  rw [quartile3_def, Measure.quantile_le_iff _ three_fourths_mem_Ioo.1 three_fourths_mem_Ioo.2]
  have hsub : Ioi (660 : ℝ) ⊆ {x | (60 : ℝ) ≤ |x - 600|} := fun x hx ↦ by
    simp only [mem_Ioi, Set.mem_ofPred_eq] at hx ⊢
    rw [abs_of_nonneg (by linarith)]; linarith
  have htail : 1 - cdf μ 660 ≤ 1 / 6 := by
    rw [← μ.measureReal_Ioi_eq_one_sub_cdf]
    exact (measureReal_mono hsub).trans gammaMeasure_600_one_chebyshev
  linarith

/-- At `α = 600`, `β = 1`, the lower extreme outlier fence is strictly positive (`> 180`),
yielding positive mass for left extreme outliers. -/
theorem leftOutlierFence_gammaMeasure_600_one_pos :
    0 < leftOutlierFence (gammaMeasure 600 1) := by
  rw [leftOutlierFence_def, iqr_def]
  linarith [quartile1_gammaMeasure_600_one_gt, quartile3_gammaMeasure_600_one_le]

/-- **Gamma left-outlier counterexample.** At shape `α = 600` and rate `β = 1`, the left extreme
outlier probability is strictly positive. -/
theorem probExtremeLeft_gammaMeasure_600_pos :
    0 < probExtremeLeft (gammaMeasure 600 1) := by
  let _ : IsProbabilityMeasure (gammaMeasure 600 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) one_pos
  rw [probExtremeLeft_eq_cdf_of_noAtoms,
    TauCeti.Probability.cdf_gammaMeasure_eq (by norm_num) one_pos, one_mul]
  exact TauCeti.regularizedGamma_pos (by norm_num) leftOutlierFence_gammaMeasure_600_one_pos

/-- **Gamma left-outlier counterexample for arbitrary positive rate.** At shape `α = 600` and
any rate `β > 0`, `probExtremeLeft (gammaMeasure 600 β) > 0`. -/
theorem probExtremeLeft_gammaMeasure_600_pos_of_pos (hβ : 0 < β) :
    0 < probExtremeLeft (gammaMeasure 600 β) := by
  rw [probExtremeLeft_gammaMeasure 600 (by norm_num) hβ]
  exact probExtremeLeft_gammaMeasure_600_pos

/-- **Gamma right-outlier positivity for all positive parameters.** Every Gamma distribution with
positive shape `α > 0` and rate `β > 0` has strictly positive right extreme outlier probability.
-/
theorem probExtremeRight_gammaMeasure_pos (hα : 0 < α) (hβ : 0 < β) :
    0 < probExtremeRight (gammaMeasure α β) := by
  let _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  rw [probExtremeRight_eq_one_sub_cdf]
  exact sub_pos.mpr (TauCeti.Probability.cdf_gammaMeasure_lt_one hα hβ _)

end Gamma

/-! ### 4. Example 3: Normal Distribution -/

section Gaussian

/-- Every nondegenerate Gaussian law `gaussianReal μ v` is the affine pushforward
`x ↦ μ + √v * x` of the standard Gaussian `gaussianReal 0 1`. -/
theorem gaussianReal_eq_map_standard (m : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x ↦ m + √(v : ℝ) * x) = gaussianReal m v := by
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  congr 1; apply NNReal.coe_injective; simp

private lemma gaussianReal_eq_map_add_map_mul (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v =
      ((gaussianReal 0 1).map (fun x ↦ √(v : ℝ) * x)).map (fun y ↦ y + m) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← gaussianReal_eq_map_standard m v]
  congr 1; ext x; simp [add_comm]

/-- Scaling and translating a nondegenerate normal law preserves its left extreme outlier
probability. -/
theorem probExtremeLeft_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probExtremeLeft (gaussianReal m v) = probExtremeLeft (gaussianReal 0 1) := by
  have hvpos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  let _ : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x ↦ √(v : ℝ) * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [gaussianReal_eq_map_add_map_mul m v, probExtremeLeft_map_add,
    probExtremeLeft_map_const_mul_pos _ hvpos]

/-- Scaling and translating a nondegenerate normal law preserves its right extreme outlier
probability. -/
theorem probExtremeRight_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probExtremeRight (gaussianReal m v) = probExtremeRight (gaussianReal 0 1) := by
  have hvpos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  let _ : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x ↦ √(v : ℝ) * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  rw [gaussianReal_eq_map_add_map_mul m v, probExtremeRight_map_add,
    probExtremeRight_map_const_mul_pos _ hvpos]

/-- Scaling and translating a nondegenerate normal law preserves its two-sided extreme outlier
probability. -/
theorem probExtremeTwo_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probExtremeTwo (gaussianReal m v) = probExtremeTwo (gaussianReal 0 1) := by
  rw [probExtremeTwo_def, probExtremeLeft_gaussianReal m hv, probExtremeRight_gaussianReal m hv,
    probExtremeTwo_def]

/-- Symmetry of the standard Gaussian quartiles: `Q_1(N(0, 1)) = -Q_3(N(0, 1))`. -/
theorem quartile1_gaussianReal_zero_one :
    quartile1 (gaussianReal 0 1) = -quartile3 (gaussianReal 0 1) :=
  (symmetric_cdf_characteristics TauCeti.Probability.cdf_gaussianReal_zero_one_neg
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)).1

/-- Symmetry of the standard Gaussian extreme outlier fences. -/
theorem leftOutlierFence_gaussianReal_zero_one :
    leftOutlierFence (gaussianReal 0 1) = -rightOutlierFence (gaussianReal 0 1) :=
  (symmetric_cdf_characteristics TauCeti.Probability.cdf_gaussianReal_zero_one_neg
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)).2.1

/-- Every nondegenerate normal law has equal left and right extreme outlier probabilities. -/
theorem probExtremeLeft_eq_probExtremeRight_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probExtremeLeft (gaussianReal m v) = probExtremeRight (gaussianReal m v) := by
  rw [probExtremeLeft_gaussianReal m hv, probExtremeRight_gaussianReal m hv]
  exact (symmetric_cdf_characteristics TauCeti.Probability.cdf_gaussianReal_zero_one_neg
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)).2.2

/-- Every nondegenerate normal law has strictly positive left extreme outlier probability. -/
theorem probExtremeLeft_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < probExtremeLeft (gaussianReal m v) := by
  rw [probExtremeLeft_gaussianReal m hv]
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    (isNegInvariant_and_noAtoms_of_cdf_neg_eq (gaussianReal 0 1)
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg).2
  rw [probExtremeLeft_eq_cdf_of_noAtoms]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _

/-- Every nondegenerate normal law has strictly positive right extreme outlier probability. -/
theorem probExtremeRight_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    0 < probExtremeRight (gaussianReal m v) := by
  rw [← probExtremeLeft_eq_probExtremeRight_gaussianReal m hv]
  exact probExtremeLeft_gaussianReal_pos m hv

end Gaussian

/-! ### 5. Example 4: Student's t Distribution -/

section StudentT

/-- Reflection symmetry of the Student's t cumulative distribution function. -/
theorem cdf_studentTMeasure_neg (hν : 0 < ν) (x : ℝ) :
    cdf (TauCeti.Probability.studentTMeasure ν) (-x) =
      1 - cdf (TauCeti.Probability.studentTMeasure ν) x := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  have hsing : TauCeti.Probability.studentTMeasure ν {-(-x)} = 0 :=
    TauCeti.Probability.studentTMeasure_absolutelyContinuous ν (measure_singleton _)
  have hneg := Measure.cdf_neg_of_measure_singleton_eq_zero hsing
  rw [(TauCeti.Probability.isNegInvariant_studentTMeasure ν).neg_eq_self, neg_neg] at hneg
  linarith

/-- Symmetry of Student's t quartiles: `Q_1(t(ν)) = -Q_3(t(ν))`. -/
theorem quartile1_studentTMeasure (hν : 0 < ν) :
    quartile1 (TauCeti.Probability.studentTMeasure ν) =
      -quartile3 (TauCeti.Probability.studentTMeasure ν) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  exact (symmetric_cdf_characteristics (cdf_studentTMeasure_neg hν)
    ((TauCeti.Probability.strictMono_cdf_studentTMeasure hν).strictMonoOn _)).1

/-- Symmetry of Student's t extreme outlier fences: `L(t(ν)) = -R(t(ν))`. -/
theorem leftOutlierFence_studentTMeasure (hν : 0 < ν) :
    leftOutlierFence (TauCeti.Probability.studentTMeasure ν) =
      -rightOutlierFence (TauCeti.Probability.studentTMeasure ν) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  exact (symmetric_cdf_characteristics (cdf_studentTMeasure_neg hν)
    ((TauCeti.Probability.strictMono_cdf_studentTMeasure hν).strictMonoOn _)).2.1

/-- For every `ν > 0`, Student's t distribution has equal left and right extreme outlier
probabilities. -/
theorem probExtremeLeft_eq_probExtremeRight_studentTMeasure (hν : 0 < ν) :
    probExtremeLeft (TauCeti.Probability.studentTMeasure ν) =
      probExtremeRight (TauCeti.Probability.studentTMeasure ν) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  exact (symmetric_cdf_characteristics (cdf_studentTMeasure_neg hν)
    ((TauCeti.Probability.strictMono_cdf_studentTMeasure hν).strictMonoOn _)).2.2

/-- Every Student's t distribution (`0 < ν`) has strictly positive right extreme outlier
probability. -/
theorem probExtremeRight_studentTMeasure_pos (hν : 0 < ν) :
    0 < probExtremeRight (TauCeti.Probability.studentTMeasure ν) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hν
  rw [probExtremeRight_eq_one_sub_cdf, sub_pos]
  exact Measure.cdf_lt_one_of_strictMonoOn_Ici _
    ((TauCeti.Probability.strictMono_cdf_studentTMeasure hν).strictMonoOn (Ici 0)) _

/-- Every Student's t distribution (`0 < ν`) has strictly positive left extreme outlier
probability. -/
theorem probExtremeLeft_studentTMeasure_pos (hν : 0 < ν) :
    0 < probExtremeLeft (TauCeti.Probability.studentTMeasure ν) := by
  rw [probExtremeLeft_eq_probExtremeRight_studentTMeasure hν]
  exact probExtremeRight_studentTMeasure_pos hν

/-- Exact first quartile of `studentTMeasure 1` (standard Cauchy): `-1`. -/
theorem quartile1_studentTMeasure_one :
    quartile1 (TauCeti.Probability.studentTMeasure 1) = -1 := by
  rw [quartile1_def, TauCeti.Probability.studentTMeasure_one,
    TauCeti.Probability.quantile_cauchyMeasure 0 1 one_fourth_mem_Ioo]
  have h : Real.pi * (1 / 4 - 1 / 2) = -(Real.pi / 4) := by ring
  rw [h, Real.tan_neg, Real.tan_pi_div_four]; simp

/-- Exact third quartile of `studentTMeasure 1` (standard Cauchy): `1`. -/
theorem quartile3_studentTMeasure_one :
    quartile3 (TauCeti.Probability.studentTMeasure 1) = 1 := by
  rw [quartile3_def, TauCeti.Probability.studentTMeasure_one,
    TauCeti.Probability.quantile_cauchyMeasure 0 1 three_fourths_mem_Ioo]
  have h : Real.pi * (3 / 4 - 1 / 2) = Real.pi / 4 := by ring
  rw [h, Real.tan_pi_div_four]; simp

/-- Exact interquartile range of `studentTMeasure 1`: `2`. -/
theorem iqr_studentTMeasure_one :
    iqr (TauCeti.Probability.studentTMeasure 1) = 2 := by
  rw [iqr_def, quartile3_studentTMeasure_one, quartile1_studentTMeasure_one]; norm_num

/-- Exact lower extreme outlier fence of `studentTMeasure 1`: `-7`. -/
theorem leftOutlierFence_studentTMeasure_one :
    leftOutlierFence (TauCeti.Probability.studentTMeasure 1) = -7 := by
  rw [leftOutlierFence_def, quartile1_studentTMeasure_one, iqr_studentTMeasure_one]; norm_num

/-- Exact upper extreme outlier fence of `studentTMeasure 1`: `7`. -/
theorem rightOutlierFence_studentTMeasure_one :
    rightOutlierFence (TauCeti.Probability.studentTMeasure 1) = 7 := by
  rw [rightOutlierFence_def, quartile3_studentTMeasure_one, iqr_studentTMeasure_one]; norm_num

/-- Exact right extreme outlier probability of `studentTMeasure 1`: `arctan (1 / 7) / π`. -/
theorem probExtremeRight_studentTMeasure_one :
    probExtremeRight (TauCeti.Probability.studentTMeasure 1) = Real.arctan (1 / 7) / Real.pi := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure one_pos
  rw [probExtremeRight_eq_one_sub_cdf, rightOutlierFence_studentTMeasure_one,
    TauCeti.Probability.studentTMeasure_one,
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero 7,
    sub_zero, NNReal.coe_one, div_one]
  have hinv := Real.arctan_inv_of_pos (by norm_num : (0 : ℝ) < 7)
  have h7 : (7 : ℝ)⁻¹ = 1 / 7 := by norm_num
  rw [h7] at hinv
  have hsub : 1 - (1 / 2 + Real.arctan 7 / Real.pi) = (Real.pi / 2 - Real.arctan 7) / Real.pi := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hsub, hinv]

/-- Exact left extreme outlier probability of `studentTMeasure 1`: `arctan (1 / 7) / π`. -/
theorem probExtremeLeft_studentTMeasure_one :
    probExtremeLeft (TauCeti.Probability.studentTMeasure 1) = Real.arctan (1 / 7) / Real.pi := by
  rw [probExtremeLeft_eq_probExtremeRight_studentTMeasure one_pos,
    probExtremeRight_studentTMeasure_one]

/-- Exact two-sided extreme outlier probability of `studentTMeasure 1`: `2 * arctan (1 / 7) / π`. -/
theorem probExtremeTwo_studentTMeasure_one :
    probExtremeTwo (TauCeti.Probability.studentTMeasure 1) =
      2 * Real.arctan (1 / 7) / Real.pi := by
  rw [probExtremeTwo_def, probExtremeLeft_studentTMeasure_one, probExtremeRight_studentTMeasure_one]
  ring

end StudentT

/-! ### 6. Example 5: Pareto Distribution -/

section Pareto

private lemma inv_three_fourths_rpow_neg :
    (1 - 1 / 4 : ℝ) ^ (-1 / α) = (4 / 3 : ℝ) ^ (1 / α) := by
  have h : (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
  have he : (-1 / α : ℝ) = -(1 / α) := by ring
  rw [h, he, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

private lemma inv_one_fourth_rpow_neg :
    (1 - 3 / 4 : ℝ) ^ (-1 / α) = (4 : ℝ) ^ (1 / α) := by
  have h : (1 - 3 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
  have he : (-1 / α : ℝ) = -(1 / α) := by ring
  rw [h, he, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]

/-- First quartile `δ * (4 / 3) ^ (1 / α)` of `paretoMeasure δ α` (`0 < δ`, `0 < α`). -/
theorem quartile1_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    quartile1 (paretoMeasure δ α) = δ * (4 / 3 : ℝ) ^ (1 / α) := by
  rw [quartile1_def, TauCeti.Probability.quantile_paretoMeasure hδ hα one_fourth_mem_Ioo,
    inv_three_fourths_rpow_neg]

/-- Third quartile `δ * 4 ^ (1 / α)` of `paretoMeasure δ α` (`0 < δ`, `0 < α`). -/
theorem quartile3_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    quartile3 (paretoMeasure δ α) = δ * (4 : ℝ) ^ (1 / α) := by
  rw [quartile3_def, TauCeti.Probability.quantile_paretoMeasure hδ hα three_fourths_mem_Ioo,
    inv_one_fourth_rpow_neg]

/-- Interquartile range `δ * 4 ^ (1 / α) * (1 - 3 ^ (-1 / α))` of `paretoMeasure δ α`. -/
theorem iqr_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    iqr (paretoMeasure δ α) = δ * (4 : ℝ) ^ (1 / α) * (1 - (3 : ℝ) ^ (-1 / α)) := by
  have h3ne : (3 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have he : (-1 / α : ℝ) = -(1 / α) := by ring
  rw [iqr_def, quartile3_paretoMeasure hδ hα, quartile1_paretoMeasure hδ hα,
    Real.div_rpow (by norm_num) (by norm_num), he, Real.rpow_neg (by norm_num)]
  field_simp [h3ne]

/-- Lower extreme outlier fence of `paretoMeasure δ α`. -/
theorem leftOutlierFence_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    leftOutlierFence (paretoMeasure δ α) =
      δ * (4 : ℝ) ^ (1 / α) * (4 / (3 : ℝ) ^ (1 / α) - 3) := by
  have h3ne : (3 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have he : (-1 / α : ℝ) = -(1 / α) := by ring
  rw [leftOutlierFence_def, quartile1_paretoMeasure hδ hα, iqr_paretoMeasure hδ hα,
    Real.div_rpow (by norm_num) (by norm_num), he, Real.rpow_neg (by norm_num)]
  field_simp [h3ne]; ring

/-- The lower extreme outlier fence of `paretoMeasure δ α` never exceeds the scale threshold `δ`.
-/
theorem leftOutlierFence_paretoMeasure_le (hδ : 0 < δ) (hα : 0 < α) :
    leftOutlierFence (paretoMeasure δ α) ≤ δ := by
  have h3ne : (3 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [leftOutlierFence_paretoMeasure hδ hα]
  have hrw : δ * (4 : ℝ) ^ (1 / α) * (4 / (3 : ℝ) ^ (1 / α) - 3) =
      δ * (4 * (4 / 3 : ℝ) ^ (1 / α) - 3 * (4 : ℝ) ^ (1 / α)) := by
    rw [Real.div_rpow (by norm_num) (by norm_num)]; field_simp [h3ne]
  rw [hrw]
  set u : ℝ := (4 / 3 : ℝ) ^ (1 / α)
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hα)
  have hu4 : u ^ 4 < (4 : ℝ) ^ (1 / α) := by
    have h1 : u ^ 4 = ((4 / 3 : ℝ) ^ (4 : ℝ)) ^ (1 / α) := by
      dsimp [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        mul_comm]
      norm_num
    rw [h1]; exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hα)
  have hfac : (u - 1) * (3 * u ^ 3 + 3 * u ^ 2 + 3 * u - 1) = 3 * u ^ 4 - 4 * u + 1 := by ring
  have hpos : 0 < (u - 1) * (3 * u ^ 3 + 3 * u ^ 2 + 3 * u - 1) :=
    mul_pos (sub_pos.mpr hu) (by nlinarith)
  have hlt1 : 4 * u - 3 * (4 : ℝ) ^ (1 / α) < 1 := by linarith
  nlinarith

/-- Every Pareto distribution (`0 < δ`, `0 < α`) has zero left extreme outlier probability. -/
theorem probExtremeLeft_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    probExtremeLeft (paretoMeasure δ α) = 0 := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  have hle : probExtremeLeft (paretoMeasure δ α) ≤ 0 := by
    rw [probExtremeLeft_def]
    calc
      (paretoMeasure δ α).real (Iio (leftOutlierFence (paretoMeasure δ α)))
          ≤ (paretoMeasure δ α).real (Iic δ) :=
            measureReal_mono (Iio_subset_Iic (leftOutlierFence_paretoMeasure_le hδ hα))
      _ = cdf (paretoMeasure δ α) δ := (cdf_eq_real _ δ).symm
      _ = 0 := by
            rw [TauCeti.Probability.cdf_paretoMeasure_eq hδ hα δ, ite_eq_right (not_lt.mpr le_rfl),
              div_self hδ.ne', Real.one_rpow, sub_self]
  exact le_antisymm hle (probExtremeLeft_nonneg _)

/-- Upper extreme outlier fence of `paretoMeasure δ α`. -/
theorem rightOutlierFence_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    rightOutlierFence (paretoMeasure δ α) =
      δ * (4 : ℝ) ^ (1 / α) * (4 - 3 * (3 : ℝ) ^ (-1 / α)) := by
  rw [rightOutlierFence_def, quartile3_paretoMeasure hδ hα, iqr_paretoMeasure hδ hα]; ring

/-- Closed-form right extreme outlier probability of `paretoMeasure δ α`. -/
theorem probExtremeRight_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    probExtremeRight (paretoMeasure δ α) = 3 / (4 * (4 * (3 : ℝ) ^ (1 / α) - 3) ^ α) := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  have h3_gt : 1 < (3 : ℝ) ^ (1 / α) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hα)
  have hbase_pos : 0 < 4 * (3 : ℝ) ^ (1 / α) - 3 := by linarith
  have h3inv : (3 : ℝ) ^ (-1 / α) = ((3 : ℝ) ^ (1 / α))⁻¹ := by
    have he : (-1 / α : ℝ) = -(1 / α) := by ring
    rw [he, Real.rpow_neg (by norm_num)]
  have hr_ge : δ ≤ rightOutlierFence (paretoMeasure δ α) := by
    rw [rightOutlierFence_paretoMeasure hδ hα]
    have h4_ge : 1 ≤ (4 : ℝ) ^ (1 / α) :=
      Real.one_le_rpow (by norm_num) (one_div_pos.mpr hα).le
    have h3inv_lt : (3 : ℝ) ^ (-1 / α) < 1 := by rw [h3inv]; exact inv_lt_one_of_one_lt₀ h3_gt
    have hgt1 : 1 ≤ 4 - 3 * (3 : ℝ) ^ (-1 / α) := by linarith
    calc
      δ = δ * 1 * 1 := by ring
      _ ≤ δ * (4 : ℝ) ^ (1 / α) * (4 - 3 * (3 : ℝ) ^ (-1 / α)) := by gcongr
  rw [probExtremeRight_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq hδ hα,
    ite_eq_right (not_lt.mpr hr_ge), sub_sub_cancel, rightOutlierFence_paretoMeasure hδ hα]
  have h3ne : (3 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h4ne : (4 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hdiv : δ / (δ * (4 : ℝ) ^ (1 / α) * (4 - 3 * (3 : ℝ) ^ (-1 / α))) =
      ((3 : ℝ) ^ (1 / α) / ((4 : ℝ) ^ (1 / α) * (4 * (3 : ℝ) ^ (1 / α) - 3))) := by
    rw [h3inv]; field_simp [hδ.ne', h3ne, h4ne, hbase_pos.ne']
  rw [hdiv, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hbase_pos.le,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one]

/-- Closed-form two-sided extreme outlier probability of `paretoMeasure δ α`. -/
theorem probExtremeTwo_paretoMeasure (hδ : 0 < δ) (hα : 0 < α) :
    probExtremeTwo (paretoMeasure δ α) = 3 / (4 * (4 * (3 : ℝ) ^ (1 / α) - 3) ^ α) := by
  rw [probExtremeTwo_def, probExtremeLeft_paretoMeasure hδ hα,
    probExtremeRight_paretoMeasure hδ hα, zero_add]

end Pareto

/-! ### 7. Example 6: Three-Parameter Fréchet Distribution -/

section Frechet

/-- First quartile of the three-parameter Fréchet distribution. -/
theorem quartile1_frechet_add (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    quartile1 ((frechetScaleMeasure α σ).map (· + m)) = m + σ * (Real.log 4) ^ (-1 / α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  rw [quartile1_map_add, quartile1_def, quantile_frechetScaleMeasure hα hσ one_fourth_mem_Ioo,
    neg_log_quarter, add_comm]

/-- Third quartile of the three-parameter Fréchet distribution. -/
theorem quartile3_frechet_add (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    quartile3 ((frechetScaleMeasure α σ).map (· + m)) =
      m + σ * (Real.log (4 / 3)) ^ (-1 / α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  rw [quartile3_map_add, quartile3_def,
    quantile_frechetScaleMeasure hα hσ three_fourths_mem_Ioo, neg_log_three_quarters, add_comm]

/-- Interquartile range of the three-parameter Fréchet distribution. -/
theorem iqr_frechet_add (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    iqr ((frechetScaleMeasure α σ).map (· + m)) =
      σ * ((Real.log (4 / 3)) ^ (-1 / α) - (Real.log 4) ^ (-1 / α)) := by
  rw [iqr_def, quartile3_frechet_add hα hσ, quartile1_frechet_add hα hσ]; ring

/-- Lower extreme outlier fence of the three-parameter Fréchet distribution. -/
theorem leftOutlierFence_frechet_add (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    leftOutlierFence ((frechetScaleMeasure α σ).map (· + m)) =
      m + σ * (4 * (Real.log 4) ^ (-1 / α) - 3 * (Real.log (4 / 3)) ^ (-1 / α)) := by
  rw [leftOutlierFence_def, quartile1_frechet_add hα hσ, iqr_frechet_add hα hσ]; ring

/-- Upper extreme outlier fence of the three-parameter Fréchet distribution. -/
theorem rightOutlierFence_frechet_add (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    rightOutlierFence ((frechetScaleMeasure α σ).map (· + m)) =
      m + σ * (4 * (Real.log (4 / 3)) ^ (-1 / α) - 3 * (Real.log 4) ^ (-1 / α)) := by
  rw [rightOutlierFence_def, quartile3_frechet_add hα hσ, iqr_frechet_add hα hσ]; ring

private lemma leftOutlierFence_frechetScaleMeasure (hα : 0 < α) (hσ : 0 < σ) :
    leftOutlierFence (frechetScaleMeasure α σ) =
      σ * (4 * (Real.log 4) ^ (-1 / α) - 3 * (Real.log (4 / 3)) ^ (-1 / α)) := by
  have h0 := leftOutlierFence_frechet_add hα hσ 0
  simp only [add_zero, Measure.map_id', zero_add] at h0
  exact h0

private lemma rightOutlierFence_frechetScaleMeasure (hα : 0 < α) (hσ : 0 < σ) :
    rightOutlierFence (frechetScaleMeasure α σ) =
      σ * (4 * (Real.log (4 / 3)) ^ (-1 / α) - 3 * (Real.log 4) ^ (-1 / α)) := by
  have h0 := rightOutlierFence_frechet_add hα hσ 0
  simp only [add_zero, Measure.map_id', zero_add] at h0
  exact h0

private lemma frechet_right_coeff_pos (hα : 0 < α) :
    0 < 4 * (Real.log (4 / 3)) ^ (-1 / α) - 3 * (Real.log 4) ^ (-1 / α) := by
  have h1 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h2 : Real.log (4 / 3) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt : (Real.log 4) ^ (-1 / α) < (Real.log (4 / 3)) ^ (-1 / α) :=
    Real.rpow_lt_rpow_of_neg h1 h2 (div_neg_of_neg_of_pos (by norm_num) hα)
  have hpos : 0 < (Real.log (4 / 3)) ^ (-1 / α) := Real.rpow_pos_of_pos h1 _
  linarith

/-- Exact right extreme outlier probability of the three-parameter Fréchet distribution. -/
theorem probExtremeRight_frechet_add (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    probExtremeRight ((frechetScaleMeasure α σ).map (· + m)) =
      1 - Real.exp
        (-(4 * (Real.log (4 / 3)) ^ (-1 / α) - 3 * (Real.log 4) ^ (-1 / α)) ^ (-α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hrf := rightOutlierFence_frechetScaleMeasure hα hσ
  have hrf_pos : 0 < rightOutlierFence (frechetScaleMeasure α σ) := by
    rw [hrf]; exact mul_pos hσ (frechet_right_coeff_pos hα)
  rw [probExtremeRight_map_add, probExtremeRight_eq_one_sub_cdf,
    cdf_frechetScaleMeasure_of_pos hα hσ hrf_pos, hrf, mul_div_cancel_left₀ _ hσ.ne']

/-- When `α ≤ frechetThresholdAlpha`, the Fréchet left extreme outlier probability vanishes. -/
theorem probExtremeLeft_frechet_add_of_le (hα : 0 < α) (hσ : 0 < σ) (m : ℝ)
    (hle : α ≤ frechetThresholdAlpha) :
    probExtremeLeft ((frechetScaleMeasure α σ).map (· + m)) = 0 := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hnonpos : leftOutlierFence (frechetScaleMeasure α σ) ≤ 0 := by
    rw [leftOutlierFence_frechetScaleMeasure hα hσ]
    exact mul_nonpos_of_nonneg_of_nonpos hσ.le
      (not_lt.mp (mt (four_mul_log_four_rpow_sub_pos_iff hα).mp (not_lt.mpr hle)))
  rw [probExtremeLeft_map_add, probExtremeLeft_eq_cdf_of_noAtoms,
    cdf_frechetScaleMeasure_of_nonpos hα hσ hnonpos]

/-- When `frechetThresholdAlpha < α`, the Fréchet left extreme outlier probability takes its
positive exponential closed form. -/
theorem probExtremeLeft_frechet_add_of_lt (hα : 0 < α) (hσ : 0 < σ) (m : ℝ)
    (hlt : frechetThresholdAlpha < α) :
    probExtremeLeft ((frechetScaleMeasure α σ).map (· + m)) =
      Real.exp (-(4 * (Real.log 4) ^ (-1 / α) - 3 * (Real.log (4 / 3)) ^ (-1 / α)) ^ (-α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hlf := leftOutlierFence_frechetScaleMeasure hα hσ
  have hpos : 0 < leftOutlierFence (frechetScaleMeasure α σ) := by
    rw [hlf]; exact mul_pos hσ ((four_mul_log_four_rpow_sub_pos_iff hα).mpr hlt)
  rw [probExtremeLeft_map_add, probExtremeLeft_eq_cdf_of_noAtoms,
    cdf_frechetScaleMeasure_of_pos hα hσ hpos, hlf, mul_div_cancel_left₀ _ hσ.ne']

/-- Sharp vanishing characterization for Fréchet left extreme outliers. -/
theorem probExtremeLeft_frechet_add_eq_zero_iff (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    probExtremeLeft ((frechetScaleMeasure α σ).map (· + m)) = 0 ↔
      α ≤ frechetThresholdAlpha := by
  refine ⟨fun hzero ↦ ?_, probExtremeLeft_frechet_add_of_le hα hσ m⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [probExtremeLeft_frechet_add_of_lt hα hσ m hlt] at hzero
  exact (Real.exp_pos _).ne' hzero

/-- Sharp positivity characterization for Fréchet left extreme outliers. -/
theorem probExtremeLeft_frechet_add_pos_iff (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    0 < probExtremeLeft ((frechetScaleMeasure α σ).map (· + m)) ↔
      frechetThresholdAlpha < α := by
  have hnn := probExtremeLeft_nonneg ((frechetScaleMeasure α σ).map (· + m))
  rw [hnn.lt_iff_ne, ne_eq, eq_comm, probExtremeLeft_frechet_add_eq_zero_iff hα hσ m, not_le]

end Frechet

/-! ### 8. Example 7: Negative Weibull Distribution -/

section NegativeWeibull

/-- The negative (reflected) Weibull distribution on `ℝ`, defined as the pushforward of
`TauCeti.Probability.weibullMeasure α σ` under `y ↦ μ - y`. -/
def negWeibullMeasure (α μ σ : ℝ) : Measure ℝ :=
  (TauCeti.Probability.weibullMeasure α σ).map (fun y ↦ μ - y)

/-- Unfolding identity for `negWeibullMeasure`. -/
theorem negWeibullMeasure_def (α μ σ : ℝ) :
    negWeibullMeasure α μ σ =
      (TauCeti.Probability.weibullMeasure α σ).map (fun y ↦ μ - y) := rfl

/-- For `α > 0` and `σ > 0`, `negWeibullMeasure α μ σ` is a probability measure. -/
theorem isProbabilityMeasure_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    IsProbabilityMeasure (negWeibullMeasure α m σ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure α σ) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hα hσ
  rw [negWeibullMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Every `negWeibullMeasure` is a finite measure. -/
instance instIsFiniteMeasureNegWeibullMeasure (α m σ : ℝ) :
    IsFiniteMeasure (negWeibullMeasure α m σ) := by
  rw [negWeibullMeasure_def]; infer_instance

/-- Every `negWeibullMeasure` is atomless (has null singletons). -/
instance nullSingletonClass_negWeibullMeasure (α m σ : ℝ) :
    NullSingletonClass (negWeibullMeasure α m σ) := by
  have hnullW : NullSingletonClass (TauCeti.Probability.weibullMeasure α σ) := by
    rw [TauCeti.Probability.weibullMeasure_def]; infer_instance
  refine ⟨fun x ↦ ?_⟩
  have hpre : (fun y : ℝ ↦ m - y) ⁻¹' {x} = {m - x} := by
    ext y; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [negWeibullMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton x), hpre,
    measure_singleton]

/-- Piecewise cumulative distribution function of `negWeibullMeasure α m σ` for `α > 0`, `σ > 0`.
-/
theorem cdf_negWeibullMeasure_eq (hα : 0 < α) (hσ : 0 < σ) (m x : ℝ) :
    cdf (negWeibullMeasure α m σ) x =
      if x < m then Real.exp (-((-(x - m) / σ) ^ α)) else 1 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure α σ) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hα hσ
  have hnullW : NullSingletonClass (TauCeti.Probability.weibullMeasure α σ) := by
    rw [TauCeti.Probability.weibullMeasure_def]; infer_instance
  have hmap : negWeibullMeasure α m σ =
      (TauCeti.Probability.weibullMeasure α σ).map (fun y ↦ m + (-1 : ℝ) * y) := by
    rw [negWeibullMeasure_def]; congr 1; ext y; ring
  have hdiv : (x - m) / (-1 : ℝ) = -(x - m) := by ring
  rw [hmap, TauCeti.Probability.cdf_map_affine_of_neg (by norm_num : (-1 : ℝ) < 0) x,
    measureReal_congr MeasureTheory.Iio_ae_eq_Iic, ← cdf_eq_real, hdiv,
    TauCeti.Probability.cdf_weibullMeasure_eq hα hσ]
  by_cases hxm : x < m
  · rw [ite_eq_left hxm, ite_eq_right (by linarith), sub_sub_cancel]
  · rw [ite_eq_right hxm, ite_eq_left (by linarith), sub_zero]

private lemma strictMonoOn_cdf_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    StrictMonoOn (cdf (negWeibullMeasure α m σ))
      (cdf (negWeibullMeasure α m σ) ⁻¹' Ioo 0 1) := by
  intro x hx y hy hxy
  have hxm : x < m := by
    by_contra h
    rw [mem_preimage, cdf_negWeibullMeasure_eq hα hσ, ite_eq_right h] at hx
    exact lt_irrefl 1 hx.2
  have hym : y < m := by
    by_contra h
    rw [mem_preimage, cdf_negWeibullMeasure_eq hα hσ, ite_eq_right h] at hy
    exact lt_irrefl 1 hy.2
  rw [cdf_negWeibullMeasure_eq hα hσ, cdf_negWeibullMeasure_eq hα hσ,
    ite_eq_left hxm, ite_eq_left hym, Real.exp_lt_exp, neg_lt_neg_iff]
  exact Real.rpow_lt_rpow (div_nonneg (by linarith) hσ.le)
    (div_lt_div_of_pos_right (by linarith) hσ) hα

/-- Closed-form quantile function `m - σ * (-log u) ^ (1 / α)` of `negWeibullMeasure α m σ`. -/
theorem quantile_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) {u : ℝ}
    (hu : u ∈ Ioo 0 1) :
    (negWeibullMeasure α m σ).quantile u = m - σ * (-Real.log u) ^ (1 / α) := by
  have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hpow : 0 < σ * (-Real.log u) ^ (1 / α) := mul_pos hσ (Real.rpow_pos_of_pos hlog _)
  have hcdf : cdf (negWeibullMeasure α m σ) (m - σ * (-Real.log u) ^ (1 / α)) = u := by
    rw [cdf_negWeibullMeasure_eq hα hσ, ite_eq_left (by linarith)]
    have hdiv : -(m - σ * (-Real.log u) ^ (1 / α) - m) / σ = (-Real.log u) ^ (1 / α) := by
      field_simp [hσ.ne']; ring
    rw [hdiv, ← Real.rpow_mul hlog.le, one_div_mul_cancel hα.ne', Real.rpow_one, neg_neg,
      Real.exp_log hu.1]
  exact Measure.quantile_eq_of_cdf_eq _ (strictMonoOn_cdf_negWeibullMeasure hα hσ m) hcdf hu

/-- First quartile of `negWeibullMeasure α m σ`. -/
theorem quartile1_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    quartile1 (negWeibullMeasure α m σ) = m - σ * (Real.log 4) ^ (1 / α) := by
  rw [quartile1_def, quantile_negWeibullMeasure hα hσ m one_fourth_mem_Ioo, neg_log_quarter]

/-- Third quartile of `negWeibullMeasure α m σ`. -/
theorem quartile3_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    quartile3 (negWeibullMeasure α m σ) = m - σ * (Real.log (4 / 3)) ^ (1 / α) := by
  rw [quartile3_def, quantile_negWeibullMeasure hα hσ m three_fourths_mem_Ioo,
    neg_log_three_quarters]

/-- Interquartile range of `negWeibullMeasure α m σ`. -/
theorem iqr_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    iqr (negWeibullMeasure α m σ) =
      σ * ((Real.log 4) ^ (1 / α) - (Real.log (4 / 3)) ^ (1 / α)) := by
  rw [iqr_def, quartile3_negWeibullMeasure hα hσ, quartile1_negWeibullMeasure hα hσ]; ring

/-- Lower extreme outlier fence of `negWeibullMeasure α m σ`. -/
theorem leftOutlierFence_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    leftOutlierFence (negWeibullMeasure α m σ) =
      m - σ * (4 * (Real.log 4) ^ (1 / α) - 3 * (Real.log (4 / 3)) ^ (1 / α)) := by
  rw [leftOutlierFence_def, quartile1_negWeibullMeasure hα hσ, iqr_negWeibullMeasure hα hσ]; ring

/-- Upper extreme outlier fence of `negWeibullMeasure α m σ`. -/
theorem rightOutlierFence_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    rightOutlierFence (negWeibullMeasure α m σ) =
      m + σ * (3 * (Real.log 4) ^ (1 / α) - 4 * (Real.log (4 / 3)) ^ (1 / α)) := by
  rw [rightOutlierFence_def, quartile3_negWeibullMeasure hα hσ, iqr_negWeibullMeasure hα hσ]; ring

/-- Exact left extreme outlier probability of `negWeibullMeasure α m σ`. -/
theorem probExtremeLeft_negWeibullMeasure (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    probExtremeLeft (negWeibullMeasure α m σ) =
      Real.exp (-(4 * (Real.log 4) ^ (1 / α) - 3 * (Real.log (4 / 3)) ^ (1 / α)) ^ α) := by
  let _ : IsProbabilityMeasure (negWeibullMeasure α m σ) :=
    isProbabilityMeasure_negWeibullMeasure hα hσ m
  have h1 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h2 : Real.log (4 / 3) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt : (Real.log (4 / 3)) ^ (1 / α) < (Real.log 4) ^ (1 / α) :=
    Real.rpow_lt_rpow h1.le h2 (one_div_pos.mpr hα)
  have hpos : 0 < (Real.log (4 / 3)) ^ (1 / α) := Real.rpow_pos_of_pos h1 _
  have hcoeff : 0 < 4 * (Real.log 4) ^ (1 / α) - 3 * (Real.log (4 / 3)) ^ (1 / α) := by linarith
  have hltm : leftOutlierFence (negWeibullMeasure α m σ) < m := by
    rw [leftOutlierFence_negWeibullMeasure hα hσ m]; linarith [mul_pos hσ hcoeff]
  have harg : -(leftOutlierFence (negWeibullMeasure α m σ) - m) / σ =
      4 * (Real.log 4) ^ (1 / α) - 3 * (Real.log (4 / 3)) ^ (1 / α) := by
    rw [leftOutlierFence_negWeibullMeasure hα hσ m]; field_simp [hσ.ne']; ring
  rw [probExtremeLeft_eq_cdf_of_noAtoms, cdf_negWeibullMeasure_eq hα hσ, ite_eq_left hltm, harg]

/-- The negative Weibull upper fence lies strictly above `m` iff `α < frechetThresholdAlpha`. -/
theorem lt_rightOutlierFence_negWeibullMeasure_iff (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    m < rightOutlierFence (negWeibullMeasure α m σ) ↔ α < frechetThresholdAlpha := by
  rw [rightOutlierFence_negWeibullMeasure hα hσ m, lt_add_iff_pos_right,
    mul_pos_iff_of_pos_left hσ, three_mul_log_four_rpow_sub_pos_iff hα]

/-- The negative Weibull upper fence lies strictly below `m` iff `frechetThresholdAlpha < α`. -/
theorem rightOutlierFence_negWeibullMeasure_lt_iff (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    rightOutlierFence (negWeibullMeasure α m σ) < m ↔ frechetThresholdAlpha < α := by
  have hmul :
      σ * (3 * (Real.log 4) ^ (1 / α) - 4 * (Real.log (4 / 3)) ^ (1 / α)) < 0 ↔
        3 * (Real.log 4) ^ (1 / α) - 4 * (Real.log (4 / 3)) ^ (1 / α) < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h hσ.le, fun h ↦ mul_neg_of_pos_of_neg hσ h⟩
  rw [rightOutlierFence_negWeibullMeasure hα hσ m, ← sub_lt_zero, add_sub_cancel_left,
    hmul, three_mul_log_four_rpow_sub_neg_iff hα]

/-- Sharp vanishing characterization for negative Weibull right extreme outliers:
`probExtremeRight = 0` iff `α ≤ frechetThresholdAlpha`. -/
theorem probExtremeRight_negWeibullMeasure_eq_zero_iff (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    probExtremeRight (negWeibullMeasure α m σ) = 0 ↔ α ≤ frechetThresholdAlpha := by
  let _ : IsProbabilityMeasure (negWeibullMeasure α m σ) :=
    isProbabilityMeasure_negWeibullMeasure hα hσ m
  rw [probExtremeRight_eq_one_sub_cdf, sub_eq_zero, eq_comm, cdf_negWeibullMeasure_eq hα hσ]
  by_cases hlt : rightOutlierFence (negWeibullMeasure α m σ) < m
  · rw [ite_eq_left hlt]
    have hgt : frechetThresholdAlpha < α :=
      (rightOutlierFence_negWeibullMeasure_lt_iff hα hσ m).mp hlt
    refine ⟨fun heq ↦ absurd heq ?_, fun hle ↦ absurd hgt (not_lt.mpr hle)⟩
    exact ne_of_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
      (Real.rpow_pos_of_pos (div_pos (neg_pos.mpr (sub_neg.mpr hlt)) hσ) _)))
  · rw [ite_eq_right hlt]
    simp only [true_iff]
    rw [rightOutlierFence_negWeibullMeasure_lt_iff hα hσ m] at hlt
    exact not_lt.mp hlt

/-- Sharp positivity characterization for negative Weibull right extreme outliers:
`0 < probExtremeRight` iff `frechetThresholdAlpha < α`. -/
theorem probExtremeRight_negWeibullMeasure_pos_iff (hα : 0 < α) (hσ : 0 < σ) (m : ℝ) :
    0 < probExtremeRight (negWeibullMeasure α m σ) ↔ frechetThresholdAlpha < α := by
  have hnn := probExtremeRight_nonneg (negWeibullMeasure α m σ)
  rw [hnn.lt_iff_ne, ne_eq, eq_comm,
    probExtremeRight_negWeibullMeasure_eq_zero_iff hα hσ m, not_le]

/-- **Negative Weibull upper-fence counterexample.** At `α = 6`, `m = 0`, `σ = 1`,
`rightOutlierFence < 0`. -/
theorem rightOutlierFence_negWeibullMeasure_six_lt :
    rightOutlierFence (negWeibullMeasure 6 0 1) < 0 :=
  (rightOutlierFence_negWeibullMeasure_lt_iff (by norm_num) one_pos 0).mpr
    frechetThresholdAlpha_lt_six

/-- **Negative Weibull right-outlier counterexample.** At `α = 6`, `m = 0`, `σ = 1`,
`0 < probExtremeRight (negWeibullMeasure 6 0 1)`. -/
theorem probExtremeRight_negWeibullMeasure_six_pos :
    0 < probExtremeRight (negWeibullMeasure 6 0 1) :=
  (probExtremeRight_negWeibullMeasure_pos_iff (by norm_num) one_pos 0).mpr
    frechetThresholdAlpha_lt_six

end NegativeWeibull

/-! ### 9. Example 8: Gumbel Distribution -/

section Gumbel

/-- First quartile `m - γ * log (log 4)` of `gumbelMeasure m γ`. -/
theorem quartile1_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    quartile1 (TauCeti.Probability.gumbelMeasure m γ) = m - γ * Real.log (Real.log 4) := by
  rw [quartile1_def, TauCeti.Probability.quantile_gumbelMeasure hγ m one_fourth_mem_Ioo,
    neg_log_quarter]

/-- Third quartile `m - γ * log (log (4 / 3))` of `gumbelMeasure m γ`. -/
theorem quartile3_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    quartile3 (TauCeti.Probability.gumbelMeasure m γ) =
      m - γ * Real.log (Real.log (4 / 3)) := by
  rw [quartile3_def, TauCeti.Probability.quantile_gumbelMeasure hγ m three_fourths_mem_Ioo,
    neg_log_three_quarters]

/-- Interquartile range of `gumbelMeasure m γ`. -/
theorem iqr_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    iqr (TauCeti.Probability.gumbelMeasure m γ) =
      γ * (Real.log (Real.log 4) - Real.log (Real.log (4 / 3))) := by
  rw [iqr_def, quartile3_gumbelMeasure hγ m, quartile1_gumbelMeasure hγ m]; ring

/-- Lower extreme outlier fence of `gumbelMeasure m γ`. -/
theorem leftOutlierFence_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    leftOutlierFence (TauCeti.Probability.gumbelMeasure m γ) =
      m - γ * (4 * Real.log (Real.log 4) - 3 * Real.log (Real.log (4 / 3))) := by
  rw [leftOutlierFence_def, quartile1_gumbelMeasure hγ m, iqr_gumbelMeasure hγ m]; ring

/-- Upper extreme outlier fence of `gumbelMeasure m γ`. -/
theorem rightOutlierFence_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    rightOutlierFence (TauCeti.Probability.gumbelMeasure m γ) =
      m + γ * (3 * Real.log (Real.log 4) - 4 * Real.log (Real.log (4 / 3))) := by
  rw [rightOutlierFence_def, quartile3_gumbelMeasure hγ m, iqr_gumbelMeasure hγ m]; ring

/-- Exact left extreme outlier probability of `gumbelMeasure m γ`. -/
theorem probExtremeLeft_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    probExtremeLeft (TauCeti.Probability.gumbelMeasure m γ) =
      Real.exp (-((Real.log 4) ^ 4 / (Real.log (4 / 3)) ^ 3)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure m γ) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hγ m
  let _ : NullSingletonClass (TauCeti.Probability.gumbelMeasure m γ) := by
    rw [TauCeti.Probability.gumbelMeasure_eq_withDensity]; infer_instance
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have harg : -((leftOutlierFence (TauCeti.Probability.gumbelMeasure m γ) - m) / γ) =
      ((4 : ℕ) : ℝ) * Real.log (Real.log 4) - ((3 : ℕ) : ℝ) * Real.log (Real.log (4 / 3)) := by
    rw [leftOutlierFence_gumbelMeasure hγ m, sub_sub_cancel_left, neg_div, neg_neg,
      mul_div_cancel_left₀ _ hγ.ne', h4, h3]
  rw [probExtremeLeft_eq_cdf_of_noAtoms, TauCeti.Probability.cdf_gumbelMeasure_eq hγ m, harg,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (Real.log_pos (by norm_num)), Real.exp_log (Real.log_pos (by norm_num))]

/-- Exact right extreme outlier probability of `gumbelMeasure m γ`. -/
theorem probExtremeRight_gumbelMeasure (hγ : 0 < γ) (m : ℝ) :
    probExtremeRight (TauCeti.Probability.gumbelMeasure m γ) =
      1 - Real.exp (-((Real.log (4 / 3)) ^ 4 / (Real.log 4) ^ 3)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure m γ) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hγ m
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have harg : -((rightOutlierFence (TauCeti.Probability.gumbelMeasure m γ) - m) / γ) =
      ((4 : ℕ) : ℝ) * Real.log (Real.log (4 / 3)) - ((3 : ℕ) : ℝ) * Real.log (Real.log 4) := by
    rw [rightOutlierFence_gumbelMeasure hγ m, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hγ.ne', neg_sub, h4, h3]
  rw [probExtremeRight_eq_one_sub_cdf, TauCeti.Probability.cdf_gumbelMeasure_eq hγ m, harg,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (Real.log_pos (by norm_num)), Real.exp_log (Real.log_pos (by norm_num))]

/-- **Gumbel vs. Exponential right-outlier comparison.** The exponential distribution has more than
three times higher probability of producing a right extreme outlier than any Gumbel law. -/
theorem three_mul_probExtremeRight_gumbelMeasure_lt_expMeasure
    (hlam : 0 < lam) (m : ℝ) (hγ : 0 < γ) :
    3 * probExtremeRight (TauCeti.Probability.gumbelMeasure m γ) <
      probExtremeRight (expMeasure lam) := by
  have h4lo : (1.386 : ℝ) < Real.log 4 := by
    rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
  have h43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h43hi : Real.log (4 / 3) < (0.288 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  set y : ℝ := (Real.log (4 / 3)) ^ 4 / (Real.log 4) ^ 3
  have hy_lt : y < (0.288 : ℝ) ^ 4 / (1.386 : ℝ) ^ 3 :=
    (div_lt_div_of_pos_right (pow_lt_pow_left₀ h43hi h43_pos.le (by norm_num))
      (by positivity)).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity)
        (pow_lt_pow_left₀ h4lo (by norm_num) (by norm_num)))
  have hexp_bound : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
  rw [probExtremeRight_gumbelMeasure hγ m, probExtremeRight_expMeasure hlam]
  calc
    3 * (1 - Real.exp (-y)) ≤ 3 * y := by gcongr
    _ < 3 * ((0.288 : ℝ) ^ 4 / (1.386 : ℝ) ^ 3) := by gcongr
    _ < 1 / 108 := by norm_num

end Gumbel

/-! ### 10. Example 9: Hill-Horror Distribution -/

section HillHorror

/-- First quartile `(4 / 3) ^ (1 / α) * log (4 / 3)` of `hillHorrorMeasure α`. -/
theorem quartile1_hillHorrorMeasure (hα : 0 < α) :
    quartile1 (hillHorrorMeasure α) = (4 / 3 : ℝ) ^ (1 / α) * Real.log (4 / 3) := by
  have h34 : (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
  have he : (-1 / α : ℝ) = -(1 / α) := by ring
  rw [quartile1_def, quantile_hillHorrorMeasure hα one_fourth_mem_Ioo, neg_log_one_fourth,
    h34, he, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, mul_comm]

/-- Third quartile `4 ^ (1 / α) * log 4` of `hillHorrorMeasure α`. -/
theorem quartile3_hillHorrorMeasure (hα : 0 < α) :
    quartile3 (hillHorrorMeasure α) = (4 : ℝ) ^ (1 / α) * Real.log 4 := by
  have h14 : (1 - 3 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
  have he : (-1 / α : ℝ) = -(1 / α) := by ring
  rw [quartile3_def, quantile_hillHorrorMeasure hα three_fourths_mem_Ioo, neg_log_three_fourths,
    h14, he, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, mul_comm]

/-- Interquartile range of `hillHorrorMeasure α`. -/
theorem iqr_hillHorrorMeasure (hα : 0 < α) :
    iqr (hillHorrorMeasure α) =
      (4 : ℝ) ^ (1 / α) * (Real.log 4 - Real.log (4 / 3) / (3 : ℝ) ^ (1 / α)) := by
  have h3ne : (3 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [iqr_def, quartile3_hillHorrorMeasure hα, quartile1_hillHorrorMeasure hα,
    Real.div_rpow (by norm_num) (by norm_num)]
  field_simp [h3ne]

/-- Lower extreme outlier fence of `hillHorrorMeasure α`. -/
theorem leftOutlierFence_hillHorrorMeasure (hα : 0 < α) :
    leftOutlierFence (hillHorrorMeasure α) =
      (4 : ℝ) ^ (1 / α) * (4 / (3 : ℝ) ^ (1 / α) * Real.log (4 / 3) - 3 * Real.log 4) := by
  have h3ne : (3 : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [leftOutlierFence_def, quartile1_hillHorrorMeasure hα, iqr_hillHorrorMeasure hα,
    Real.div_rpow (by norm_num) (by norm_num)]
  field_simp [h3ne]; ring

/-- The lower extreme outlier fence of `hillHorrorMeasure α` is strictly negative for all `α > 0`.
-/
theorem leftOutlierFence_hillHorrorMeasure_neg (hα : 0 < α) :
    leftOutlierFence (hillHorrorMeasure α) < 0 := by
  rw [leftOutlierFence_hillHorrorMeasure hα]
  refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) _) ?_
  have h3gt : 1 < (3 : ℝ) ^ (1 / α) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hα)
  have hdiv : 4 / (3 : ℝ) ^ (1 / α) < 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have h4p : (4 : ℝ) * Real.log (4 / 3) = Real.log (((4 : ℝ) / 3) ^ (4 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have h3p : (3 : ℝ) * Real.log 4 = Real.log ((4 : ℝ) ^ (3 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hlog : 4 * Real.log (4 / 3) < 3 * Real.log 4 := by
    rw [h4p, h3p]; exact Real.log_lt_log (by norm_num) (by norm_num)
  have h1 : 4 / (3 : ℝ) ^ (1 / α) * Real.log (4 / 3) < 4 * Real.log (4 / 3) :=
    mul_lt_mul_of_pos_right hdiv (Real.log_pos (by norm_num))
  linarith

/-- Every Hill-horror distribution (`α > 0`) has zero left extreme outlier probability. -/
theorem probExtremeLeft_hillHorrorMeasure (hα : 0 < α) :
    probExtremeLeft (hillHorrorMeasure α) = 0 := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  rw [probExtremeLeft_eq_cdf_of_noAtoms]
  exact cdf_hillHorrorMeasure_of_nonpos hα (leftOutlierFence_hillHorrorMeasure_neg hα).le

/-- Upper extreme outlier fence of `hillHorrorMeasure α`. -/
theorem rightOutlierFence_hillHorrorMeasure (hα : 0 < α) :
    rightOutlierFence (hillHorrorMeasure α) =
      (4 : ℝ) ^ (1 / α) * (4 * Real.log 4 - 3 / (3 : ℝ) ^ (1 / α) * Real.log (4 / 3)) := by
  rw [rightOutlierFence_def, quartile3_hillHorrorMeasure hα, iqr_hillHorrorMeasure hα]; ring

/-- The upper extreme outlier fence of `hillHorrorMeasure α` is strictly positive for all `α > 0`.
-/
theorem rightOutlierFence_hillHorrorMeasure_pos (hα : 0 < α) :
    0 < rightOutlierFence (hillHorrorMeasure α) := by
  rw [rightOutlierFence_hillHorrorMeasure hα]
  refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ?_
  have h3gt : 1 < (3 : ℝ) ^ (1 / α) := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hα)
  have hdiv : 3 / (3 : ℝ) ^ (1 / α) < 3 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hpos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h1 : 3 / (3 : ℝ) ^ (1 / α) * Real.log (4 / 3) < 3 * Real.log (4 / 3) :=
    mul_lt_mul_of_pos_right hdiv hpos
  have hlog : Real.log (4 / 3) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Every Hill-horror distribution (`α > 0`) has strictly positive right extreme outlier
probability. -/
theorem probExtremeRight_hillHorrorMeasure_pos (hα : 0 < α) :
    0 < probExtremeRight (hillHorrorMeasure α) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  rw [probExtremeRight_eq_one_sub_cdf, sub_pos]
  exact cdf_hillHorrorMeasure_lt_one hα _

end HillHorror

/-! ### 11. Continuous Symmetric 3-Interval Uniform Mixture Counterexample -/

section SymmetricPlateauCounterexample

/-- Symmetric continuous 3-interval uniform mixture on `(-14, -3] ∪ (-1, 1] ∪ (3, 14]`.
Its CDF is continuous and symmetric (`cdf μ (-x) = 1 - cdf μ x`), yet has a flat plateau at level
`3 / 4` on `[1, 3]`, refuting the plateau-free formulations of Theorem 1(a) and 1(d). -/
def symmetricFlatQuartileMeasure : Measure ℝ :=
  (1 / 4 : ENNReal) • TauCeti.Probability.uniformMeasure (-14) (-3) +
    (1 / 2 : ENNReal) • TauCeti.Probability.uniformMeasure (-1) 1 +
    (1 / 4 : ENNReal) • TauCeti.Probability.uniformMeasure 3 14

/-- Unfolding identity for `symmetricFlatQuartileMeasure`. -/
theorem symmetricFlatQuartileMeasure_def :
    symmetricFlatQuartileMeasure =
      (1 / 4 : ENNReal) • TauCeti.Probability.uniformMeasure (-14) (-3) +
        (1 / 2 : ENNReal) • TauCeti.Probability.uniformMeasure (-1) 1 +
        (1 / 4 : ENNReal) • TauCeti.Probability.uniformMeasure 3 14 := rfl

/-- `symmetricFlatQuartileMeasure` is a probability measure. -/
instance isProbabilityMeasure_symmetricFlatQuartileMeasure :
    IsProbabilityMeasure symmetricFlatQuartileMeasure := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-14 : ℝ) (-3)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (3 : ℝ) 14) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  constructor
  simp only [symmetricFlatQuartileMeasure_def, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  calc
    (1 / 4 : ENNReal) + 1 / 2 + 1 / 4
        = ENNReal.ofReal ((1 / 4 : ENNReal) + 1 / 2 + 1 / 4).toReal :=
          (ENNReal.ofReal_toReal (by simp)).symm
    _ = ENNReal.ofReal 1 := by
          have ht14 : (1 / 4 : ENNReal).toReal = 1 / 4 := by simp [one_div]
          have ht12 : (1 / 2 : ENNReal).toReal = 1 / 2 := by simp [one_div]
          congr 1
          rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
            ht14, ht12]
          norm_num
    _ = 1 := ENNReal.ofReal_one

/-- Closed-form CDF of `symmetricFlatQuartileMeasure` as a convex combination of its three
uniform components. -/
theorem cdf_symmetricFlatQuartileMeasure_eq (x : ℝ) :
    cdf symmetricFlatQuartileMeasure x =
      (1 / 4 : ℝ) * cdf (TauCeti.Probability.uniformMeasure (-14) (-3)) x +
        (1 / 2 : ℝ) * cdf (TauCeti.Probability.uniformMeasure (-1) 1) x +
        (1 / 4 : ℝ) * cdf (TauCeti.Probability.uniformMeasure 3 14) x := by
  let μ₁ := TauCeti.Probability.uniformMeasure (-14 : ℝ) (-3)
  let μ₂ := TauCeti.Probability.uniformMeasure (-1 : ℝ) 1
  let μ₃ := TauCeti.Probability.uniformMeasure (3 : ℝ) 14
  let _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure μ₃ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have h1 : (1 / 4 : ENNReal) * μ₁ (Iic x) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top μ₁ _)
  have h2 : (1 / 2 : ENNReal) * μ₂ (Iic x) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top μ₂ _)
  have h3 : (1 / 4 : ENNReal) * μ₃ (Iic x) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top μ₃ _)
  have h12 : (1 / 4 : ENNReal) * μ₁ (Iic x) + (1 / 2 : ENNReal) * μ₂ (Iic x) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h1, h2⟩
  have ht14 : (1 / 4 : ENNReal).toReal = 1 / 4 := by simp [one_div]
  have ht12 : (1 / 2 : ENNReal).toReal = 1 / 2 := by simp [one_div]
  rw [cdf_eq_real, measureReal_def, symmetricFlatQuartileMeasure_def, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add h12 h3, ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ht14, ht12, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real]

private lemma cdf_uniformMeasure_neg_symm (hab : a < b) (x : ℝ) :
    cdf (TauCeti.Probability.uniformMeasure (-b) (-a)) (-x) =
      1 - cdf (TauCeti.Probability.uniformMeasure a b) x := by
  have hneg : -b < -a := neg_lt_neg hab
  rw [TauCeti.Probability.cdf_uniformMeasure hneg (-x),
    TauCeti.Probability.cdf_uniformMeasure hab x]
  rcases le_or_gt x a with hxa | hxa
  · rw [ite_eq_left hxa, ite_eq_right (by linarith), ite_eq_left (by linarith)]; norm_num
  · rcases le_or_gt b x with hbx | hbx
    · rw [ite_eq_right (not_le.mpr hxa), ite_eq_left hbx, ite_eq_left (by linarith)]; norm_num
    · rw [ite_eq_right (not_le.mpr hxa), ite_eq_right (not_le.mpr hbx),
        ite_eq_right (by linarith), ite_eq_right (by linarith)]
      field_simp [(sub_pos.mpr hab).ne']; ring

/-- `symmetricFlatQuartileMeasure` has a symmetric CDF: `cdf μ (-x) = 1 - cdf μ x` for all
`x : ℝ`. -/
theorem cdf_symmetricFlatQuartileMeasure_neg (x : ℝ) :
    cdf symmetricFlatQuartileMeasure (-x) = 1 - cdf symmetricFlatQuartileMeasure x := by
  rw [cdf_symmetricFlatQuartileMeasure_eq (-x), cdf_symmetricFlatQuartileMeasure_eq x]
  have h1 := cdf_uniformMeasure_neg_symm (a := (3 : ℝ)) (b := 14) (by norm_num) x
  have h2 : cdf (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) (-x) =
      1 - cdf (TauCeti.Probability.uniformMeasure (-1 : ℝ) 1) x := by
    simpa using cdf_uniformMeasure_neg_symm (a := (-1 : ℝ)) (b := 1) (by norm_num) x
  have h3 : cdf (TauCeti.Probability.uniformMeasure (3 : ℝ) 14) (-x) =
      1 - cdf (TauCeti.Probability.uniformMeasure (-14 : ℝ) (-3)) x := by
    simpa using cdf_uniformMeasure_neg_symm (a := (-14 : ℝ)) (b := -3) (by norm_num) x
  have h14 : (-14 : ℝ) = -(14 : ℝ) := by norm_num
  have h3' : (-3 : ℝ) = -(3 : ℝ) := by norm_num
  rw [← h14, ← h3'] at h1
  rw [h1, h2, h3]; ring

/-- `symmetricFlatQuartileMeasure` is invariant under negation (`IsNegInvariant`). -/
instance isNegInvariant_symmetricFlatQuartileMeasure :
    symmetricFlatQuartileMeasure.IsNegInvariant :=
  (isNegInvariant_and_noAtoms_of_cdf_neg_eq symmetricFlatQuartileMeasure
    cdf_symmetricFlatQuartileMeasure_neg).1

/-- `symmetricFlatQuartileMeasure` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_symmetricFlatQuartileMeasure :
    NullSingletonClass symmetricFlatQuartileMeasure :=
  (isNegInvariant_and_noAtoms_of_cdf_neg_eq symmetricFlatQuartileMeasure
    cdf_symmetricFlatQuartileMeasure_neg).2

/-- The CDF of `symmetricFlatQuartileMeasure` is continuous everywhere on `ℝ`. -/
theorem continuous_cdf_symmetricFlatQuartileMeasure :
    Continuous (cdf symmetricFlatQuartileMeasure) :=
  Measure.continuous_cdf_of_noAtoms symmetricFlatQuartileMeasure

/-- First quartile of `symmetricFlatQuartileMeasure`: `-3`. -/
theorem quartile1_symmetricFlatQuartileMeasure :
    quartile1 symmetricFlatQuartileMeasure = -3 := by
  let _ := isProbabilityMeasure_symmetricFlatQuartileMeasure
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [quartile1_def, Measure.quantile_le_iff _ one_fourth_mem_Ioo.1 one_fourth_mem_Ioo.2,
    cdf_symmetricFlatQuartileMeasure_eq,
    TauCeti.Probability.cdf_uniformMeasure (a := (-14 : ℝ)) (b := -3) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (-1 : ℝ)) (b := 1) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (3 : ℝ)) (b := 14) (by norm_num)]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- Third quartile of `symmetricFlatQuartileMeasure`: `1` (the left endpoint of the `[1, 3]`
plateau at level `3 / 4`). -/
theorem quartile3_symmetricFlatQuartileMeasure :
    quartile3 symmetricFlatQuartileMeasure = 1 := by
  let _ := isProbabilityMeasure_symmetricFlatQuartileMeasure
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [quartile3_def, Measure.quantile_le_iff _ three_fourths_mem_Ioo.1 three_fourths_mem_Ioo.2,
    cdf_symmetricFlatQuartileMeasure_eq,
    TauCeti.Probability.cdf_uniformMeasure (a := (-14 : ℝ)) (b := -3) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (-1 : ℝ)) (b := 1) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (3 : ℝ)) (b := 14) (by norm_num)]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- Interquartile range of `symmetricFlatQuartileMeasure`: `4`. -/
theorem iqr_symmetricFlatQuartileMeasure :
    iqr symmetricFlatQuartileMeasure = 4 := by
  rw [iqr_def, quartile3_symmetricFlatQuartileMeasure, quartile1_symmetricFlatQuartileMeasure]
  norm_num

/-- Lower extreme outlier fence of `symmetricFlatQuartileMeasure`: `-15`. -/
theorem leftOutlierFence_symmetricFlatQuartileMeasure :
    leftOutlierFence symmetricFlatQuartileMeasure = -15 := by
  rw [leftOutlierFence_def, quartile1_symmetricFlatQuartileMeasure,
    iqr_symmetricFlatQuartileMeasure]
  norm_num

/-- Upper extreme outlier fence of `symmetricFlatQuartileMeasure`: `13`. -/
theorem rightOutlierFence_symmetricFlatQuartileMeasure :
    rightOutlierFence symmetricFlatQuartileMeasure = 13 := by
  rw [rightOutlierFence_def, quartile3_symmetricFlatQuartileMeasure,
    iqr_symmetricFlatQuartileMeasure]
  norm_num

/-- Left extreme outlier probability of `symmetricFlatQuartileMeasure`: `0`. -/
theorem probExtremeLeft_symmetricFlatQuartileMeasure :
    probExtremeLeft symmetricFlatQuartileMeasure = 0 := by
  rw [probExtremeLeft_eq_cdf_of_noAtoms, leftOutlierFence_symmetricFlatQuartileMeasure,
    cdf_symmetricFlatQuartileMeasure_eq,
    TauCeti.Probability.cdf_uniformMeasure (a := (-14 : ℝ)) (b := -3) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (-1 : ℝ)) (b := 1) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (3 : ℝ)) (b := 14) (by norm_num)]
  norm_num

/-- Right extreme outlier probability of `symmetricFlatQuartileMeasure`: `1 / 44`. -/
theorem probExtremeRight_symmetricFlatQuartileMeasure :
    probExtremeRight symmetricFlatQuartileMeasure = 1 / 44 := by
  rw [probExtremeRight_eq_one_sub_cdf, rightOutlierFence_symmetricFlatQuartileMeasure,
    cdf_symmetricFlatQuartileMeasure_eq,
    TauCeti.Probability.cdf_uniformMeasure (a := (-14 : ℝ)) (b := -3) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (-1 : ℝ)) (b := 1) (by norm_num),
    TauCeti.Probability.cdf_uniformMeasure (a := (3 : ℝ)) (b := 14) (by norm_num)]
  norm_num

/-- **Counterexample to unguarded Theorem 1(a).** `symmetricFlatQuartileMeasure` satisfies
`cdf μ (-x) = 1 - cdf μ x` everywhere and is continuous and symmetric (`IsNegInvariant`), yet
`probExtremeLeft μ ≠ probExtremeRight μ.neg`. -/
theorem probExtremeLeft_ne_probExtremeRight_neg_symmetricFlatQuartileMeasure :
    probExtremeLeft symmetricFlatQuartileMeasure ≠
      probExtremeRight symmetricFlatQuartileMeasure.neg := by
  rw [isNegInvariant_symmetricFlatQuartileMeasure.neg_eq_self,
    probExtremeLeft_symmetricFlatQuartileMeasure,
    probExtremeRight_symmetricFlatQuartileMeasure]
  norm_num

/-- **Counterexample to unguarded Theorem 1(d).** For `c = -1 < 0`,
`probExtremeLeft (μ.map ((-1 : ℝ) * ·)) ≠ probExtremeRight μ` for `symmetricFlatQuartileMeasure`.
-/
theorem probExtremeLeft_map_neg_one_ne_probExtremeRight_symmetricFlatQuartileMeasure :
    probExtremeLeft (symmetricFlatQuartileMeasure.map (fun x ↦ (-1 : ℝ) * x)) ≠
      probExtremeRight symmetricFlatQuartileMeasure := by
  have hmap : symmetricFlatQuartileMeasure.map (fun x : ℝ ↦ (-1 : ℝ) * x) =
      symmetricFlatQuartileMeasure := by
    calc
      symmetricFlatQuartileMeasure.map (fun x : ℝ ↦ (-1 : ℝ) * x)
          = symmetricFlatQuartileMeasure.neg := by rw [Measure.neg_def]; congr 1; ext x; ring
      _ = symmetricFlatQuartileMeasure := isNegInvariant_symmetricFlatQuartileMeasure.neg_eq_self
  rw [hmap, probExtremeLeft_symmetricFlatQuartileMeasure,
    probExtremeRight_symmetricFlatQuartileMeasure]
  norm_num

end SymmetricPlateauCounterexample

end Papers.arxiv_1807_04751
