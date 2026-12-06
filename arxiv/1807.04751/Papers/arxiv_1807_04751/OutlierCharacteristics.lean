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

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.Cdf.RationalGrid
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Quantile.Map

/-!
# Extreme Outlier Characteristics, Affine Invariance, and Empirical Quartile Consistency

This module formalizes the population and empirical extreme-outlier tail characteristics from
Sections 1 and 2 of Pavlina Jordanova and Monika P. Peteva, *"Tails and probabilities for extreme
outliers"* (`arXiv:1807.04751v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1807_04751.quartile1`, `Papers.arxiv_1807_04751.quartile3`,
  `Papers.arxiv_1807_04751.iqr`, `Papers.arxiv_1807_04751.leftOutlierFence`,
  `Papers.arxiv_1807_04751.rightOutlierFence`: population quartiles, interquartile range, and
  Tukey extreme outlier fences on `Measure ℝ`.
* `Papers.arxiv_1807_04751.probExtremeLeft`, `Papers.arxiv_1807_04751.probExtremeRight`,
  `Papers.arxiv_1807_04751.probExtremeTwo`: left, right, and two-sided extreme outlier tail
  probabilities `p_{eL}`, `p_{eR}`, and `p_{e2}`.
* `Papers.arxiv_1807_04751.probExtremeLeft_map_add`,
  `Papers.arxiv_1807_04751.probExtremeRight_map_add`,
  `Papers.arxiv_1807_04751.probExtremeTwo_map_add`,
  `Papers.arxiv_1807_04751.probExtremeLeft_map_const_mul_pos`,
  `Papers.arxiv_1807_04751.probExtremeRight_map_const_mul_pos`,
  `Papers.arxiv_1807_04751.probExtremeTwo_map_const_mul_pos`,
  `Papers.arxiv_1807_04751.probExtremeLeft_eq_probExtremeRight_neg`,
  `Papers.arxiv_1807_04751.probExtremeLeft_map_const_mul_neg`,
  `Papers.arxiv_1807_04751.probExtremeRight_map_const_mul_neg`,
  `Papers.arxiv_1807_04751.probExtremeTwo_map_const_mul_neg`: shift invariance, positive scaling
  invariance, reflection symmetry, and negative scaling interchange of extreme outlier
  probabilities.
* `Papers.arxiv_1807_04751.empiricalQuantileType6`, `Papers.arxiv_1807_04751.empQuartile1`,
  `Papers.arxiv_1807_04751.empQuartile3`, `Papers.arxiv_1807_04751.empIqr`,
  `Papers.arxiv_1807_04751.empLeftFence`, `Papers.arxiv_1807_04751.empRightFence`,
  `Papers.arxiv_1807_04751.empProbExtremeRight`: R type-6 empirical quantile function, empirical
  quartiles, empirical interquartile range, empirical outlier fences, and empirical right extreme
  outlier probability.
* `Papers.arxiv_1807_04751.tendsto_seqOrderStatistic_of_tendsto_kolmogorovSmirnovDist`,
  `Papers.arxiv_1807_04751.tendsto_empiricalQuantileType6_ae`,
  `Papers.arxiv_1807_04751.tendsto_empQuartile1_ae`,
  `Papers.arxiv_1807_04751.tendsto_empQuartile3_ae`,
  `Papers.arxiv_1807_04751.tendsto_empIqr_ae`,
  `Papers.arxiv_1807_04751.tendsto_empLeftFence_ae`,
  `Papers.arxiv_1807_04751.tendsto_empRightFence_ae`,
  `Papers.arxiv_1807_04751.tendsto_empProbExtremeRight_ae`: deterministic quantile consistency
  from Kolmogorov–Smirnov convergence and almost-sure strong consistency under pairwise
  independence (`tendsto_empProbExtremeRight_ae` is an auxiliary continuity-regime bridge lemma
  used for the continuous parametric families of Section 3, requiring
  `ContinuousAt (cdf Q) (rightOutlierFence Q)` for general laws in case an atom sits at the
  fence, whereas the Section 3 estimator theorems carry no continuity binders).
* `Papers.arxiv_1807_04751.erratum_empiricalQuantileType6_counterexample`: counterexample showing
  that almost-sure convergence of `empiricalQuantileType6` at fixed `p = 1 / 2` fails for i.i.d.
  symmetric Bernoulli variables on `{0, 1}` when `Q.quantile` is discontinuous at `1 / 2`.

## Source correspondence

* Section 1, Equation (1): `empiricalQuantileType6`,
  `empiricalQuantileType6_grid`, `tendsto_seqOrderStatistic_of_tendsto_kolmogorovSmirnovDist`,
  `tendsto_empiricalQuantileType6_ae`, `erratum_empiricalQuantileType6_counterexample`.
* Section 2, definitions (1)–(3) and Theorem 1(a)–(d): `quartile1`, `quartile3`, `iqr`,
  `leftOutlierFence`, `rightOutlierFence`, `probExtremeLeft`, `probExtremeRight`,
  `probExtremeTwo`, and the transformation theorems `*_map_add`, `*_map_const_mul_pos`,
  `probExtremeLeft_eq_probExtremeRight_neg`, and `*_map_const_mul_neg`, together with empirical
  consistency lemmas `tendsto_empLeftFence_ae`, `tendsto_empRightFence_ae`, and the auxiliary
  continuity-regime bridge lemma `tendsto_empProbExtremeRight_ae` used for Section 3.

## Formalization Notes

See `## Formalization Notes` in `README.md` for full details:
* Section 1, Equation (1) of `arXiv:1807.04751v1` states unqualifiedly that sample
  quantiles are strongly consistent estimators of theoretical quantiles `F_X^\leftarrow(p)`. At a
  discontinuity point of `Q.quantile`, this fails for the fixed-`p` type-6 empirical quantile
  itself: `erratum_empiricalQuantileType6_counterexample` constructs i.i.d. symmetric Bernoulli
  variables on `{0, 1}` with `Q.quantile (1 / 2) = 0`, whereas along odd sample sizes `2 * m + 1`
  the type-6 empirical median equals `1` with probability `1 / 2` and therefore fails to converge
  almost surely to `0`.
* Parts (a) and (d) of Theorem 1 in the source preprint (`arXiv:1807.04751v1`) assume without
  qualification that `Q_1(-X) = -Q_3(X)` and `Q_1(cX) = c Q_3(X)` for `c < 0`, which fails when
  the cumulative distribution function has a horizontal plateau at level `1/4` or `3/4` (since
  negation sends the lower quantile at `t` to minus the upper quantile at `1 - t`). Here those
  statements are amended by adding `μ.upperQuantile (1 / 4) = μ.quantile (1 / 4)` and
  `μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)`, together with corollaries under
  `StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_1807_04751

/-! ### Population Outlier Characteristics -/

section PopulationCharacteristics

/-- First quartile `Q_1(μ) = μ.quantile (1 / 4)` of a real measure. -/
def quartile1 (μ : Measure ℝ) : ℝ :=
  μ.quantile (1 / 4)

/-- Unfolding identity for `quartile1`. -/
theorem quartile1_def (μ : Measure ℝ) : quartile1 μ = μ.quantile (1 / 4) :=
  rfl

/-- Third quartile `Q_3(μ) = μ.quantile (3 / 4)` of a real measure. -/
def quartile3 (μ : Measure ℝ) : ℝ :=
  μ.quantile (3 / 4)

/-- Unfolding identity for `quartile3`. -/
theorem quartile3_def (μ : Measure ℝ) : quartile3 μ = μ.quantile (3 / 4) :=
  rfl

/-- Interquartile range `IQR(μ) = Q_3(μ) - Q_1(μ)` of a real measure. -/
def iqr (μ : Measure ℝ) : ℝ :=
  quartile3 μ - quartile1 μ

/-- Unfolding identity for `iqr`. -/
theorem iqr_def (μ : Measure ℝ) : iqr μ = quartile3 μ - quartile1 μ :=
  rfl

/-- Lower extreme outlier fence `Q_1(μ) - 3 * IQR(μ)` of a real measure. -/
def leftOutlierFence (μ : Measure ℝ) : ℝ :=
  quartile1 μ - 3 * iqr μ

/-- Unfolding identity for `leftOutlierFence`. -/
theorem leftOutlierFence_def (μ : Measure ℝ) :
    leftOutlierFence μ = quartile1 μ - 3 * iqr μ :=
  rfl

/-- Upper extreme outlier fence `Q_3(μ) + 3 * IQR(μ)` of a real measure. -/
def rightOutlierFence (μ : Measure ℝ) : ℝ :=
  quartile3 μ + 3 * iqr μ

/-- Unfolding identity for `rightOutlierFence`. -/
theorem rightOutlierFence_def (μ : Measure ℝ) :
    rightOutlierFence μ = quartile3 μ + 3 * iqr μ :=
  rfl

/-- Probability of observing a left extreme outlier `μ((-∞, Q_1(μ) - 3 * IQR(μ)))`. -/
def probExtremeLeft (μ : Measure ℝ) : ℝ :=
  μ.real (Set.Iio (leftOutlierFence μ))

/-- Unfolding identity for `probExtremeLeft`. -/
theorem probExtremeLeft_def (μ : Measure ℝ) :
    probExtremeLeft μ = μ.real (Set.Iio (leftOutlierFence μ)) :=
  rfl

/-- Probability of observing a right extreme outlier `μ((Q_3(μ) + 3 * IQR(μ), +∞))`. -/
def probExtremeRight (μ : Measure ℝ) : ℝ :=
  μ.real (Set.Ioi (rightOutlierFence μ))

/-- Unfolding identity for `probExtremeRight`. -/
theorem probExtremeRight_def (μ : Measure ℝ) :
    probExtremeRight μ = μ.real (Set.Ioi (rightOutlierFence μ)) :=
  rfl

/-- Two-sided extreme outlier probability `p_{e2}(μ) = p_{eL}(μ) + p_{eR}(μ)`. -/
def probExtremeTwo (μ : Measure ℝ) : ℝ :=
  probExtremeLeft μ + probExtremeRight μ

/-- Unfolding identity for `probExtremeTwo`. -/
theorem probExtremeTwo_def (μ : Measure ℝ) :
    probExtremeTwo μ = probExtremeLeft μ + probExtremeRight μ :=
  rfl

/-- The interquartile range of any measure on `ℝ` is nonnegative. -/
theorem iqr_nonneg (μ : Measure ℝ) : 0 ≤ iqr μ := by
  rw [iqr_def, quartile3_def, quartile1_def, sub_nonneg]
  exact μ.monotoneOn_quantile ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

/-- The lower extreme outlier fence never exceeds the first quartile. -/
theorem leftOutlierFence_le_quartile1 (μ : Measure ℝ) : leftOutlierFence μ ≤ quartile1 μ := by
  rw [leftOutlierFence_def]
  linarith [iqr_nonneg μ]

/-- The third quartile never exceeds the upper extreme outlier fence. -/
theorem quartile3_le_rightOutlierFence (μ : Measure ℝ) : quartile3 μ ≤ rightOutlierFence μ := by
  rw [rightOutlierFence_def]
  linarith [iqr_nonneg μ]

/-- The lower extreme outlier fence never exceeds the upper extreme outlier fence. -/
theorem leftOutlierFence_le_rightOutlierFence (μ : Measure ℝ) :
    leftOutlierFence μ ≤ rightOutlierFence μ := by
  have hq : quartile1 μ ≤ quartile3 μ := sub_nonneg.mp (iqr_nonneg μ)
  exact (leftOutlierFence_le_quartile1 μ).trans (hq.trans (quartile3_le_rightOutlierFence μ))

/-- The left extreme outlier probability is always nonnegative. -/
theorem probExtremeLeft_nonneg (μ : Measure ℝ) : 0 ≤ probExtremeLeft μ :=
  measureReal_nonneg

/-- For a probability measure on `ℝ`, the left extreme outlier probability is at most `1`. -/
theorem probExtremeLeft_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    probExtremeLeft μ ≤ 1 :=
  measureReal_le_one

/-- The right extreme outlier probability is always nonnegative. -/
theorem probExtremeRight_nonneg (μ : Measure ℝ) : 0 ≤ probExtremeRight μ :=
  measureReal_nonneg

/-- For a probability measure on `ℝ`, the right extreme outlier probability is at most `1`. -/
theorem probExtremeRight_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    probExtremeRight μ ≤ 1 :=
  measureReal_le_one

/-- The two-sided extreme outlier probability is always nonnegative. -/
theorem probExtremeTwo_nonneg (μ : Measure ℝ) : 0 ≤ probExtremeTwo μ :=
  add_nonneg (probExtremeLeft_nonneg μ) (probExtremeRight_nonneg μ)

/-- For a probability measure on `ℝ`, the two-sided extreme outlier probability is at most `1`,
because the left and right extreme outlier rays are disjoint. -/
theorem probExtremeTwo_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    probExtremeTwo μ ≤ 1 := by
  have hdisj : Disjoint (Set.Iio (leftOutlierFence μ)) (Set.Ioi (rightOutlierFence μ)) := by
    rw [Set.disjoint_left]
    intro x hxl hxr
    exact not_le_of_gt (hxr.trans hxl) (leftOutlierFence_le_rightOutlierFence μ)
  rw [probExtremeTwo_def, probExtremeLeft_def, probExtremeRight_def,
    ← measureReal_union hdisj measurableSet_Ioi]
  exact measureReal_le_one

/-- For an atomless probability measure, the left extreme outlier probability equals the cumulative
distribution function evaluated at the lower fence. -/
theorem probExtremeLeft_eq_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    probExtremeLeft μ = cdf μ (leftOutlierFence μ) := by
  rw [probExtremeLeft_def, measureReal_congr MeasureTheory.Iio_ae_eq_Iic, cdf_eq_real]

/-- For a probability measure on `ℝ`, the right extreme outlier probability equals one minus the
cumulative distribution function evaluated at the upper fence. -/
theorem probExtremeRight_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    probExtremeRight μ = 1 - cdf μ (rightOutlierFence μ) := by
  rw [probExtremeRight_def, μ.measureReal_Ioi_eq_one_sub_cdf]

end PopulationCharacteristics

/-! ### Shift, Scaling, and Reflection Properties of Outlier Characteristics -/

section AffineAndReflectionInvariance

private lemma one_fourth_mem_Ioo : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨by norm_num, by norm_num⟩

private lemma three_fourths_mem_Ioo : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨by norm_num, by norm_num⟩

/-- Shifting a probability law by `c` shifts its first quartile by `c`. -/
theorem quartile1_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    quartile1 (μ.map (fun x ↦ x + c)) = quartile1 μ + c := by
  have hfn : (fun x : ℝ ↦ x + c) = fun x ↦ c + 1 * x := by
    ext x
    ring
  rw [quartile1_def, hfn,
    TauCeti.Probability.quantile_map_affine_pos zero_lt_one one_fourth_mem_Ioo.1
      one_fourth_mem_Ioo.2,
    one_mul, add_comm, quartile1_def]

/-- Shifting a probability law by `c` shifts its third quartile by `c`. -/
theorem quartile3_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    quartile3 (μ.map (fun x ↦ x + c)) = quartile3 μ + c := by
  have hfn : (fun x : ℝ ↦ x + c) = fun x ↦ c + 1 * x := by
    ext x
    ring
  rw [quartile3_def, hfn,
    TauCeti.Probability.quantile_map_affine_pos zero_lt_one three_fourths_mem_Ioo.1
      three_fourths_mem_Ioo.2,
    one_mul, add_comm, quartile3_def]

/-- Shifting a probability law by `c` leaves its interquartile range unchanged. -/
theorem iqr_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    iqr (μ.map (fun x ↦ x + c)) = iqr μ := by
  rw [iqr_def, quartile3_map_add, quartile1_map_add, iqr_def]
  ring

/-- Shifting a probability law by `c` shifts its lower extreme outlier fence by `c`. -/
theorem leftOutlierFence_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    leftOutlierFence (μ.map (fun x ↦ x + c)) = leftOutlierFence μ + c := by
  rw [leftOutlierFence_def, quartile1_map_add, iqr_map_add, leftOutlierFence_def]
  ring

/-- Shifting a probability law by `c` shifts its upper extreme outlier fence by `c`. -/
theorem rightOutlierFence_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    rightOutlierFence (μ.map (fun x ↦ x + c)) = rightOutlierFence μ + c := by
  rw [rightOutlierFence_def, quartile3_map_add, iqr_map_add, rightOutlierFence_def]
  ring

/-- Shifting a probability law by a constant `c` preserves the left extreme outlier probability. -/
theorem probExtremeLeft_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    probExtremeLeft (μ.map (fun x ↦ x + c)) = probExtremeLeft μ := by
  have hm : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add_const c
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Set.Iio (leftOutlierFence μ + c) =
      Set.Iio (leftOutlierFence μ) := by
    ext x
    simp
  rw [probExtremeLeft_def, leftOutlierFence_map_add,
    map_measureReal_apply hm measurableSet_Iio, hpre, probExtremeLeft_def]

/-- Shifting a probability law by a constant `c` preserves the right extreme outlier
probability. -/
theorem probExtremeRight_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    probExtremeRight (μ.map (fun x ↦ x + c)) = probExtremeRight μ := by
  have hm : Measurable (fun x : ℝ ↦ x + c) := measurable_id.add_const c
  have hpre : (fun x : ℝ ↦ x + c) ⁻¹' Set.Ioi (rightOutlierFence μ + c) =
      Set.Ioi (rightOutlierFence μ) := by
    ext x
    simp
  rw [probExtremeRight_def, rightOutlierFence_map_add,
    map_measureReal_apply hm measurableSet_Ioi, hpre, probExtremeRight_def]

/-- Shifting a probability law by a constant `c` preserves the two-sided extreme outlier
probability. -/
theorem probExtremeTwo_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    probExtremeTwo (μ.map (fun x ↦ x + c)) = probExtremeTwo μ := by
  rw [probExtremeTwo_def, probExtremeLeft_map_add, probExtremeRight_map_add, probExtremeTwo_def]

/-- Scaling a probability law by a nonnegative factor `c` scales its first quartile by `c`. -/
theorem quartile1_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) : quartile1 (μ.map (fun x ↦ c * x)) = c * quartile1 μ := by
  rw [quartile1_def,
    Measure.quantile_map_const_mul hc.le one_fourth_mem_Ioo.1 one_fourth_mem_Ioo.2,
    quartile1_def]

/-- Scaling a probability law by a positive factor `c` scales its third quartile by `c`. -/
theorem quartile3_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) : quartile3 (μ.map (fun x ↦ c * x)) = c * quartile3 μ := by
  rw [quartile3_def,
    Measure.quantile_map_const_mul hc.le three_fourths_mem_Ioo.1 three_fourths_mem_Ioo.2,
    quartile3_def]

/-- Scaling a probability law by a positive factor `c` scales its interquartile range by `c`. -/
theorem iqr_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c) :
    iqr (μ.map (fun x ↦ c * x)) = c * iqr μ := by
  rw [iqr_def, quartile3_map_const_mul_pos μ hc, quartile1_map_const_mul_pos μ hc, iqr_def]
  ring

/-- Scaling a probability law by a positive factor `c` scales its lower outlier fence by `c`. -/
theorem leftOutlierFence_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) :
    leftOutlierFence (μ.map (fun x ↦ c * x)) = c * leftOutlierFence μ := by
  rw [leftOutlierFence_def, quartile1_map_const_mul_pos μ hc, iqr_map_const_mul_pos μ hc,
    leftOutlierFence_def]
  ring

/-- Scaling a probability law by a positive factor `c` scales its upper outlier fence by `c`. -/
theorem rightOutlierFence_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) :
    rightOutlierFence (μ.map (fun x ↦ c * x)) = c * rightOutlierFence μ := by
  rw [rightOutlierFence_def, quartile3_map_const_mul_pos μ hc, iqr_map_const_mul_pos μ hc,
    rightOutlierFence_def]
  ring

/-- Scaling a probability law by a positive constant `c` preserves the left extreme outlier
probability. -/
theorem probExtremeLeft_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) : probExtremeLeft (μ.map (fun x ↦ c * x)) = probExtremeLeft μ := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Iio (c * leftOutlierFence μ) =
      Set.Iio (leftOutlierFence μ) := by
    ext x
    exact mul_lt_mul_iff_right₀ hc
  rw [probExtremeLeft_def, leftOutlierFence_map_const_mul_pos μ hc,
    map_measureReal_apply hm measurableSet_Iio, hpre, probExtremeLeft_def]

/-- Scaling a probability law by a positive constant `c` preserves the right extreme outlier
probability. -/
theorem probExtremeRight_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) : probExtremeRight (μ.map (fun x ↦ c * x)) = probExtremeRight μ := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Ioi (c * rightOutlierFence μ) =
      Set.Ioi (rightOutlierFence μ) := by
    ext x
    exact mul_lt_mul_iff_right₀ hc
  rw [probExtremeRight_def, rightOutlierFence_map_const_mul_pos μ hc,
    map_measureReal_apply hm measurableSet_Ioi, hpre, probExtremeRight_def]

/-- Scaling a probability law by a positive constant `c` preserves the two-sided extreme outlier
probability. -/
theorem probExtremeTwo_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) : probExtremeTwo (μ.map (fun x ↦ c * x)) = probExtremeTwo μ := by
  rw [probExtremeTwo_def, probExtremeLeft_map_const_mul_pos μ hc,
    probExtremeRight_map_const_mul_pos μ hc, probExtremeTwo_def]

/-- If a real probability law satisfies `cdf μ (-x) = 1 - cdf μ x` for every `x : ℝ`, then `μ`
is atomless (its cumulative distribution function is continuous everywhere) and symmetric under
negation (`μ.IsNegInvariant`). -/
theorem isNegInvariant_and_noAtoms_of_cdf_neg_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x : ℝ, cdf μ (-x) = 1 - cdf μ x) :
    μ.IsNegInvariant ∧ NullSingletonClass μ := by
  have hno : NullSingletonClass μ := by
    refine ⟨fun x ↦ ?_⟩
    rw [← Measure.continuousAt_cdf_iff μ x,
      (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim,
      ((cdf μ).right_continuous x).rightLim_eq]
    have hneg_tend : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] x) (𝓝[≥] (-x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact le_of_lt (neg_lt_neg hy)
    have hcomp : Tendsto (fun y : ℝ ↦ cdf μ (-y)) (𝓝[<] x) (𝓝 (cdf μ (-x))) :=
      ((cdf μ).right_continuous (-x)).tendsto.comp hneg_tend
    have hsub : Tendsto (fun y : ℝ ↦ 1 - cdf μ y) (𝓝[<] x) (𝓝 (1 - cdf μ x)) := by
      simpa only [h] using hcomp
    have hleft : Tendsto (cdf μ) (𝓝[<] x) (𝓝 (cdf μ x)) := by
      simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
    exact leftLim_eq_of_tendsto hleft
  have hneg : μ.neg = μ := by
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    have hsing : μ {-x} = 0 := hno.measure_singleton (-x)
    rw [Measure.cdf_neg_of_measure_singleton_eq_zero hsing, h x, sub_sub_cancel]
  exact ⟨⟨hneg⟩, hno⟩

/-- Whenever `cdf μ` is strictly increasing on `(cdf μ)⁻¹'(0, 1)`, the upper and lower quantile
functions coincide on `(0, 1)`, even if `μ` has atoms. -/
theorem upperQuantile_eq_quantile_of_strictMonoOn (μ : Measure ℝ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    μ.upperQuantile u = μ.quantile u := by
  refine le_antisymm ?_ (Measure.quantile_le_upperQuantile μ hu.1 hu.2)
  by_contra! hlt
  obtain ⟨x₁, hqx₁, hx₁u⟩ := exists_between hlt
  obtain ⟨x₂, hx₁x₂, hx₂u⟩ := exists_between hx₁u
  have hle1 : u ≤ cdf μ x₁ := (Measure.quantile_le_iff μ hu.1 hu.2).mp hqx₁.le
  have hle2 : u ≤ cdf μ x₂ := (Measure.quantile_le_iff μ hu.1 hu.2).mp (hqx₁.trans hx₁x₂).le
  have hge1 : cdf μ x₁ ≤ u := not_lt.mp fun hgt ↦
    hx₁u.not_ge (Measure.upperQuantile_le_of_lt_cdf μ hu.1 hgt)
  have hge2 : cdf μ x₂ ≤ u := not_lt.mp fun hgt ↦
    hx₂u.not_ge (Measure.upperQuantile_le_of_lt_cdf μ hu.1 hgt)
  have heq1 : cdf μ x₁ = u := le_antisymm hge1 hle1
  have heq2 : cdf μ x₂ = u := le_antisymm hge2 hle2
  have hmem1 : x₁ ∈ cdf μ ⁻¹' Set.Ioo 0 1 := by
    rw [Set.mem_preimage, heq1]
    exact hu
  have hmem2 : x₂ ∈ cdf μ ⁻¹' Set.Ioo 0 1 := by
    rw [Set.mem_preimage, heq2]
    exact hu
  have hstrict := hmono hmem1 hmem2 hx₁x₂
  rw [heq1, heq2] at hstrict
  exact lt_irrefl u hstrict

/-- Negative affine scaling (`c < 0`) sends the first quartile to `c * quartile3 μ` whenever
`cdf μ` has no plateau at `3 / 4`. -/
theorem quartile1_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    quartile1 (μ.map (fun x ↦ c * x)) = c * quartile3 μ := by
  have hfn : (fun x : ℝ ↦ c * x) = fun x ↦ 0 + c * x := by
    ext x
    ring
  rw [quartile1_def, hfn,
    TauCeti.Probability.quantile_map_affine_neg hc one_fourth_mem_Ioo.1 one_fourth_mem_Ioo.2,
    zero_add, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, hq3, quartile3_def]

/-- Negative affine scaling (`c < 0`) sends the third quartile to `c * quartile1 μ` whenever
`cdf μ` has no plateau at `1 / 4`. -/
theorem quartile3_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4)) :
    quartile3 (μ.map (fun x ↦ c * x)) = c * quartile1 μ := by
  have hfn : (fun x : ℝ ↦ c * x) = fun x ↦ 0 + c * x := by
    ext x
    ring
  rw [quartile3_def, hfn,
    TauCeti.Probability.quantile_map_affine_neg hc three_fourths_mem_Ioo.1
      three_fourths_mem_Ioo.2,
    zero_add, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num, hq1, quartile1_def]

/-- Negative affine scaling (`c < 0`) scales the interquartile range by `-c` whenever `cdf μ` has
no plateaus at `1 / 4` and `3 / 4`. -/
theorem iqr_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (hc : c < 0)
    (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    iqr (μ.map (fun x ↦ c * x)) = -c * iqr μ := by
  rw [iqr_def, quartile3_map_const_mul_neg μ hc hq1, quartile1_map_const_mul_neg μ hc hq3,
    iqr_def]
  ring

/-- Negative affine scaling (`c < 0`) maps the lower outlier fence to `c * rightOutlierFence μ`
whenever `cdf μ` has no plateaus at `1 / 4` and `3 / 4`. -/
theorem leftOutlierFence_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    leftOutlierFence (μ.map (fun x ↦ c * x)) = c * rightOutlierFence μ := by
  rw [leftOutlierFence_def, quartile1_map_const_mul_neg μ hc hq3,
    iqr_map_const_mul_neg μ hc hq1 hq3, rightOutlierFence_def]
  ring

/-- Negative affine scaling (`c < 0`) maps the upper outlier fence to `c * leftOutlierFence μ`
whenever `cdf μ` has no plateaus at `1 / 4` and `3 / 4`. -/
theorem rightOutlierFence_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    rightOutlierFence (μ.map (fun x ↦ c * x)) = c * leftOutlierFence μ := by
  rw [rightOutlierFence_def, quartile3_map_const_mul_neg μ hc hq1,
    iqr_map_const_mul_neg μ hc hq1 hq3, leftOutlierFence_def]
  ring

/-- Negative scaling (`c < 0`) maps the left extreme outlier probability to the right extreme
outlier probability whenever `cdf μ` has no plateaus at `1 / 4` and `3 / 4`. -/
theorem probExtremeLeft_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    probExtremeLeft (μ.map (fun x ↦ c * x)) = probExtremeRight μ := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Iio (c * rightOutlierFence μ) =
      Set.Ioi (rightOutlierFence μ) := by
    ext x
    exact mul_lt_mul_left_of_neg hc
  rw [probExtremeLeft_def, leftOutlierFence_map_const_mul_neg μ hc hq1 hq3,
    map_measureReal_apply hm measurableSet_Iio, hpre, probExtremeRight_def]

/-- Negative scaling (`c < 0`) maps the right extreme outlier probability to the left extreme
outlier probability whenever `cdf μ` has no plateaus at `1 / 4` and `3 / 4`. -/
theorem probExtremeRight_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    probExtremeRight (μ.map (fun x ↦ c * x)) = probExtremeLeft μ := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Ioi (c * leftOutlierFence μ) =
      Set.Iio (leftOutlierFence μ) := by
    ext x
    exact mul_lt_mul_left_of_neg hc
  rw [probExtremeRight_def, rightOutlierFence_map_const_mul_neg μ hc hq1 hq3,
    map_measureReal_apply hm measurableSet_Ioi, hpre, probExtremeLeft_def]

/-- Negative scaling (`c < 0`) preserves the two-sided extreme outlier probability whenever
`cdf μ` has no plateaus at `1 / 4` and `3 / 4`. -/
theorem probExtremeTwo_map_const_mul_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c < 0) (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    probExtremeTwo (μ.map (fun x ↦ c * x)) = probExtremeTwo μ := by
  rw [probExtremeTwo_def, probExtremeLeft_map_const_mul_neg μ hc hq1 hq3,
    probExtremeRight_map_const_mul_neg μ hc hq1 hq3, add_comm, probExtremeTwo_def]

/-- Under strict monotonicity of `cdf μ` on `(cdf μ)⁻¹'(0, 1)`, negative scaling (`c < 0`) maps
the left extreme outlier probability to the right extreme outlier probability. -/
theorem probExtremeLeft_map_const_mul_neg_of_strictMonoOn (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : c < 0)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) :
    probExtremeLeft (μ.map (fun x ↦ c * x)) = probExtremeRight μ :=
  probExtremeLeft_map_const_mul_neg μ hc
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono one_fourth_mem_Ioo)
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono three_fourths_mem_Ioo)

/-- Under strict monotonicity of `cdf μ` on `(cdf μ)⁻¹'(0, 1)`, negative scaling (`c < 0`) maps
the right extreme outlier probability to the left extreme outlier probability. -/
theorem probExtremeRight_map_const_mul_neg_of_strictMonoOn (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : c < 0)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) :
    probExtremeRight (μ.map (fun x ↦ c * x)) = probExtremeLeft μ :=
  probExtremeRight_map_const_mul_neg μ hc
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono one_fourth_mem_Ioo)
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono three_fourths_mem_Ioo)

/-- Under strict monotonicity of `cdf μ` on `(cdf μ)⁻¹'(0, 1)`, negative scaling (`c < 0`)
preserves the two-sided extreme outlier probability. -/
theorem probExtremeTwo_map_const_mul_neg_of_strictMonoOn (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {c : ℝ} (hc : c < 0)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) :
    probExtremeTwo (μ.map (fun x ↦ c * x)) = probExtremeTwo μ :=
  probExtremeTwo_map_const_mul_neg μ hc
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono one_fourth_mem_Ioo)
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono three_fourths_mem_Ioo)

/-- For a symmetric probability law (`cdf μ (-x) = 1 - cdf μ x`) with no plateaus at levels `1/4`
and `3/4`, the left extreme outlier probability equals the right extreme outlier probability of
`μ`. -/
theorem probExtremeLeft_eq_probExtremeRight_of_cdf_neg_eq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h : ∀ x : ℝ, cdf μ (-x) = 1 - cdf μ x)
    (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    probExtremeLeft μ = probExtremeRight μ := by
  have hsym := (isNegInvariant_and_noAtoms_of_cdf_neg_eq μ h).1
  have hmap : μ.map (fun x : ℝ ↦ (-1 : ℝ) * x) = μ.neg := by
    rw [Measure.neg_def]
    congr 1
    ext x
    ring
  have hrev := probExtremeRight_map_const_mul_neg μ (c := -1) (by norm_num) hq1 hq3
  rw [hmap, hsym.neg_eq_self] at hrev
  exact hrev.symm

/-- Repaired symmetry property for extreme outlier probabilities: if `cdf μ (-x) = 1 - cdf μ x`
and `cdf μ` has no plateaus at `1/4` and `3/4`, then `probExtremeLeft μ = probExtremeRight μ.neg`.
-/
theorem probExtremeLeft_eq_probExtremeRight_neg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ x : ℝ, cdf μ (-x) = 1 - cdf μ x)
    (hq1 : μ.upperQuantile (1 / 4) = μ.quantile (1 / 4))
    (hq3 : μ.upperQuantile (3 / 4) = μ.quantile (3 / 4)) :
    probExtremeLeft μ = probExtremeRight μ.neg := by
  have hsym := (isNegInvariant_and_noAtoms_of_cdf_neg_eq μ h).1
  rw [hsym.neg_eq_self]
  exact probExtremeLeft_eq_probExtremeRight_of_cdf_neg_eq μ h hq1 hq3

/-- Symmetry corollary under strict monotonicity of `cdf μ` on `(cdf μ)⁻¹'(0, 1)`:
if `cdf μ (-x) = 1 - cdf μ x`, then `probExtremeLeft μ = probExtremeRight μ.neg`. -/
theorem probExtremeLeft_eq_probExtremeRight_neg_of_strictMonoOn (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h : ∀ x : ℝ, cdf μ (-x) = 1 - cdf μ x)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) :
    probExtremeLeft μ = probExtremeRight μ.neg :=
  probExtremeLeft_eq_probExtremeRight_neg μ h
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono one_fourth_mem_Ioo)
    (upperQuantile_eq_quantile_of_strictMonoOn μ hmono three_fourths_mem_Ioo)

end AffineAndReflectionInvariance

/-! ### Empirical Type-6 Quantiles and Strong Consistency -/

section EmpiricalQuantiles

/-- Empirical type-6 `p`-quantile of the first `n` observations `x 0, ..., x (n - 1)` (returning
`0` when `n = 0`): clamped to `seqOrderStatistic x n 1` when `k = ⌊(n + 1) * p⌋₊ < 1`, linearly
interpolating `seqOrderStatistic x n k` and `seqOrderStatistic x n (k + 1)` when `1 ≤ k < n`,
and clamped to `seqOrderStatistic x n n` when `n ≤ k`. -/
def empiricalQuantileType6 (x : ℕ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  if n = 0 then 0
  else
    let k := ⌊(n + 1 : ℝ) * p⌋₊
    if k < 1 then
      ProbabilityTheory.seqOrderStatistic x n 1
    else if k < n then
      ProbabilityTheory.seqOrderStatistic x n k +
        ((n + 1 : ℝ) * p - k) *
          (ProbabilityTheory.seqOrderStatistic x n (k + 1) -
            ProbabilityTheory.seqOrderStatistic x n k)
    else
      ProbabilityTheory.seqOrderStatistic x n n

/-- Unfolding identity for `empiricalQuantileType6`. -/
theorem empiricalQuantileType6_def (x : ℕ → ℝ) (n : ℕ) (p : ℝ) :
    empiricalQuantileType6 x n p =
      if n = 0 then 0
      else
        let k := ⌊(n + 1 : ℝ) * p⌋₊
        if k < 1 then
          ProbabilityTheory.seqOrderStatistic x n 1
        else if k < n then
          ProbabilityTheory.seqOrderStatistic x n k +
            ((n + 1 : ℝ) * p - k) *
              (ProbabilityTheory.seqOrderStatistic x n (k + 1) -
                ProbabilityTheory.seqOrderStatistic x n k)
        else
          ProbabilityTheory.seqOrderStatistic x n n :=
  rfl

/-- Empirical first quartile `Q̂_1(x, n)` defined via `empiricalQuantileType6` at `p = 1 / 4`. -/
def empQuartile1 (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  empiricalQuantileType6 x n (1 / 4)

/-- Unfolding identity for `empQuartile1`. -/
theorem empQuartile1_def (x : ℕ → ℝ) (n : ℕ) :
    empQuartile1 x n = empiricalQuantileType6 x n (1 / 4) :=
  rfl

/-- Empirical third quartile `Q̂_3(x, n)` defined via `empiricalQuantileType6` at `p = 3 / 4`. -/
def empQuartile3 (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  empiricalQuantileType6 x n (3 / 4)

/-- Unfolding identity for `empQuartile3`. -/
theorem empQuartile3_def (x : ℕ → ℝ) (n : ℕ) :
    empQuartile3 x n = empiricalQuantileType6 x n (3 / 4) :=
  rfl

/-- Empirical interquartile range `empQuartile3 x n - empQuartile1 x n`. -/
def empIqr (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  empQuartile3 x n - empQuartile1 x n

/-- Unfolding identity for `empIqr`. -/
theorem empIqr_def (x : ℕ → ℝ) (n : ℕ) :
    empIqr x n = empQuartile3 x n - empQuartile1 x n :=
  rfl

/-- Empirical lower extreme outlier fence `empQuartile1 x n - 3 * empIqr x n`. -/
def empLeftFence (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  empQuartile1 x n - 3 * empIqr x n

/-- Unfolding identity for `empLeftFence`. -/
theorem empLeftFence_def (x : ℕ → ℝ) (n : ℕ) :
    empLeftFence x n = empQuartile1 x n - 3 * empIqr x n :=
  rfl

/-- Empirical upper extreme outlier fence `empQuartile3 x n + 3 * empIqr x n`. -/
def empRightFence (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  empQuartile3 x n + 3 * empIqr x n

/-- Unfolding identity for `empRightFence`. -/
theorem empRightFence_def (x : ℕ → ℝ) (n : ℕ) :
    empRightFence x n = empQuartile3 x n + 3 * empIqr x n :=
  rfl

/-- Empirical probability of a right extreme outlier, counting the proportion of the first `n`
observations strictly above `empRightFence x n`. -/
def empProbExtremeRight (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if empRightFence x n < x i then 1 else 0

/-- Unfolding identity for `empProbExtremeRight`. -/
theorem empProbExtremeRight_def (x : ℕ → ℝ) (n : ℕ) :
    empProbExtremeRight x n =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if empRightFence x n < x i then 1 else 0 :=
  rfl

/-- At grid points `p = k / (n + 1)` with `1 ≤ k ≤ n`, the type-6 empirical quantile recovers the
`k`-th order statistic `seqOrderStatistic x n k`. -/
theorem empiricalQuantileType6_grid (x : ℕ → ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    empiricalQuantileType6 x n ((k : ℝ) / (n + 1)) =
      ProbabilityTheory.seqOrderStatistic x n k := by
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  have hprod : (n + 1 : ℝ) * ((k : ℝ) / (n + 1)) = k := mul_div_cancel₀ _ hpos
  rw [empiricalQuantileType6_def, hprod, Nat.floor_natCast]
  dsimp only
  split_ifs with hn0 hk1' hlt
  · omega
  · omega
  · simp
  · have hkeq : k = n := by omega
    rw [hkeq]

private lemma seqOrderStatistic_affine_pos (x : ℕ → ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ProbabilityTheory.seqOrderStatistic (fun i ↦ a + b * x i) n k =
      a + b * ProbabilityTheory.seqOrderStatistic x n k := by
  have hmem : 0 < k ∧ k ≤ n := ⟨hk1, hkn⟩
  rw [ProbabilityTheory.seqOrderStatistic_of_mem _ hmem,
    ProbabilityTheory.seqOrderStatistic_of_mem _ hmem]
  have hmono : Monotone (fun t : ℝ ↦ a + b * t) := fun _ _ h ↦
    add_le_add_right (mul_le_mul_of_nonneg_left h hb) a
  exact TauCeti.orderStatistic_comp_of_monotone (fun t : ℝ ↦ a + b * t) hmono
    ⟨k - 1, by omega⟩ (fun i : Fin n ↦ x i)

/-- Increasing affine transformations (`b ≥ 0`) commute with `empiricalQuantileType6` for all
`n ≥ 1` and `p : ℝ`. -/
theorem empiricalQuantileType6_eq_add_mul (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (p : ℝ) :
    empiricalQuantileType6 (fun i ↦ a + b * x i) n p =
      a + b * empiricalQuantileType6 x n p := by
  rw [empiricalQuantileType6_def, empiricalQuantileType6_def]
  dsimp only
  have hn0 : n ≠ 0 := by omega
  rw [ite_eq_right hn0, ite_eq_right hn0]
  split_ifs with hk1 hlt
  · exact seqOrderStatistic_affine_pos x le_rfl hn a hb
  · have hk_ge1 : 1 ≤ ⌊(n + 1 : ℝ) * p⌋₊ := by omega
    rw [seqOrderStatistic_affine_pos x hk_ge1 hlt.le a hb,
      seqOrderStatistic_affine_pos x (Nat.succ_pos _) hlt a hb]
    ring
  · exact seqOrderStatistic_affine_pos x hn le_rfl a hb

/-- Increasing affine equivariance (`0 ≤ b`) of the empirical first quartile for `n ≥ 1`. -/
theorem empQuartile1_map_affine_pos (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : empQuartile1 (fun i ↦ a + b * x i) n = a + b * empQuartile1 x n :=
  empiricalQuantileType6_eq_add_mul x hn a hb (1 / 4)

/-- Increasing affine equivariance (`0 ≤ b`) of the empirical third quartile for `n ≥ 1`. -/
theorem empQuartile3_map_affine_pos (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : empQuartile3 (fun i ↦ a + b * x i) n = a + b * empQuartile3 x n :=
  empiricalQuantileType6_eq_add_mul x hn a hb (3 / 4)

/-- Positive scaling / shift equivariance (`0 ≤ b`) of the empirical interquartile range for
`n ≥ 1`. -/
theorem empIqr_map_affine_pos (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    empIqr (fun i ↦ a + b * x i) n = b * empIqr x n := by
  rw [empIqr_def, empQuartile3_map_affine_pos x hn a hb,
    empQuartile1_map_affine_pos x hn a hb, empIqr_def]
  ring

/-- Increasing affine equivariance (`0 ≤ b`) of the empirical lower extreme outlier fence for
`n ≥ 1`. -/
theorem empLeftFence_map_affine_pos (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : empLeftFence (fun i ↦ a + b * x i) n = a + b * empLeftFence x n := by
  rw [empLeftFence_def, empQuartile1_map_affine_pos x hn a hb,
    empIqr_map_affine_pos x hn a hb, empLeftFence_def]
  ring

/-- Increasing affine equivariance (`0 ≤ b`) of the empirical upper extreme outlier fence for
`n ≥ 1`. -/
theorem empRightFence_map_affine_pos (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) : empRightFence (fun i ↦ a + b * x i) n = a + b * empRightFence x n := by
  rw [empRightFence_def, empQuartile3_map_affine_pos x hn a hb,
    empIqr_map_affine_pos x hn a hb, empRightFence_def]
  ring

/-- Strictly increasing affine invariance (`0 < b`) of the empirical right extreme outlier
probability for `n ≥ 1`. -/
theorem empProbExtremeRight_map_affine_pos (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {b : ℝ}
    (hb : 0 < b) :
    empProbExtremeRight (fun i ↦ a + b * x i) n = empProbExtremeRight x n := by
  rw [empProbExtremeRight_def, empRightFence_map_affine_pos x hn a hb.le, empProbExtremeRight_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : a + b * empRightFence x n < a + b * x i ↔ empRightFence x n < x i := by
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ hb]
  simp only [hiff]

private lemma seqOrderStatistic_le_iff_le_cdf (s : ℕ → ℝ) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (t : ℝ) :
    ProbabilityTheory.seqOrderStatistic s n k ≤ t ↔
      (k : ℝ) / n ≤ cdf (TauCeti.Probability.empiricalMeasure s (n - 1) : Measure ℝ) t := by
  classical
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmem : 0 < k ∧ k ≤ n := ⟨hk1, hkn⟩
  rw [ProbabilityTheory.seqOrderStatistic_of_mem s hmem, TauCeti.orderStatistic_le_iff]
  change k - 1 < (Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card ↔ _
  have hcard : k - 1 < (Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card ↔
      (k : ℝ) ≤ ((Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card : ℝ) := by
    have hk_iff : k - 1 < (Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card ↔
        k ≤ (Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card := by omega
    exact hk_iff.trans Nat.cast_le.symm
  have hcdf :
      cdf (TauCeti.Probability.empiricalMeasure s (n - 1) : Measure ℝ) t =
        ((Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card : ℝ) / n := by
    rw [cdf_eq_real, measureReal_def,
      TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Iic]
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc, ← Fin.sum_univ_eq_sum_range (fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (s i))]
    have hsum : (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (s i)) =
        ((Finset.univ.filter fun i : Fin n ↦ s i ≤ t).card : ℝ) := by
      simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, Finset.sum_boole]
    rw [hsum, div_eq_inv_mul]
  rw [hcard, hcdf, div_le_div_iff_of_pos_right hn_pos]

/-- Deterministic quantile consistency from Kolmogorov–Smirnov convergence: if the empirical
measures `empiricalMeasure s (n - 1)` converge to `Q` in Kolmogorov–Smirnov distance and
`k n / n → p ∈ (0, 1)` where `Q.quantile` is continuous, then `seqOrderStatistic s n (k n)`
converges to `Q.quantile p`. -/
theorem tendsto_seqOrderStatistic_of_tendsto_kolmogorovSmirnovDist
    (s : ℕ → ℝ) (Q : Measure ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcont : ContinuousAt Q.quantile p) (k : ℕ → ℕ)
    (hk_mem : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n)
    (hk_lim : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 p))
    (hks : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure s (n - 1) : Measure ℝ) Q) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ProbabilityTheory.seqOrderStatistic s n (k n)) atTop (𝓝 (Q.quantile p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont_mem : ∀ᶠ u in 𝓝 p, |Q.quantile u - Q.quantile p| < ε / 2 :=
    hcont.eventually (Metric.ball_mem_nhds (Q.quantile p) (half_pos hε))
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hcont_mem
  set δ : ℝ := min (r / 4) (min (p / 4) ((1 - p) / 4))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hp.1]) (by linarith [hp.2]))
  have hp_sub_mem : p - 2 * δ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : δ ≤ p / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (1 - p) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith [hp.2]⟩
  have hp_add_mem : p + 2 * δ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : δ ≤ p / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (1 - p) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hp.1], by linarith⟩
  have hq_sub_ball : |Q.quantile (p - 2 * δ) - Q.quantile p| < ε / 2 := by
    refine hr (Metric.mem_ball.mpr ?_)
    have h1 : δ ≤ r / 4 := min_le_left _ _
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hq_add_ball : |Q.quantile (p + 2 * δ) - Q.quantile p| < ε / 2 := by
    refine hr (Metric.mem_ball.mpr ?_)
    have h1 : δ ≤ r / 4 := min_le_left _ _
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  have hk_ev : ∀ᶠ n in atTop, |(k n : ℝ) / n - p| < δ / 2 :=
    hk_lim.eventually (Metric.ball_mem_nhds p (half_pos hδ_pos))
  have hks_ev : ∀ᶠ n in atTop, ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure s (n - 1) : Measure ℝ) Q < δ / 2 := by
    filter_upwards [hks.eventually (Metric.ball_mem_nhds 0 (half_pos hδ_pos))] with n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (ProbabilityTheory.kolmogorovSmirnovDist_nonneg _ _)] at hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_mem.and (hk_ev.and hks_ev))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨⟨hk1, hkn⟩, hk_close, hks_close⟩ := hN n hn
  have hsub_abs := (abs_lt.mp hq_sub_ball)
  have hadd_abs := (abs_lt.mp hq_add_ball)
  have hk_bounds := abs_lt.mp hk_close
  let P_n : Measure ℝ := (TauCeti.Probability.empiricalMeasure s (n - 1) : Measure ℝ)
  have hle_right : ProbabilityTheory.seqOrderStatistic s n (k n) ≤ Q.quantile (p + 2 * δ) := by
    rw [seqOrderStatistic_le_iff_le_cdf s hk1 hkn]
    have hcdf_Q : p + 2 * δ ≤ cdf Q (Q.quantile (p + 2 * δ)) :=
      Q.le_cdf_quantile hp_add_mem.2
    have hdiff : |cdf P_n (Q.quantile (p + 2 * δ)) - cdf Q (Q.quantile (p + 2 * δ))| ≤
        ProbabilityTheory.kolmogorovSmirnovDist P_n Q :=
      ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist P_n Q _
    have hdiff_le := (abs_le.mp hdiff).1
    linarith
  have hlt_left : Q.quantile p - ε / 2 < ProbabilityTheory.seqOrderStatistic s n (k n) := by
    by_contra! hle
    rw [seqOrderStatistic_le_iff_le_cdf s hk1 hkn] at hle
    have hlt_q : Q.quantile p - ε / 2 < Q.quantile (p - 2 * δ) := by linarith
    have hcdf_Q : cdf Q (Q.quantile p - ε / 2) < p - 2 * δ :=
      (Q.lt_quantile_iff hp_sub_mem.1 hp_sub_mem.2).mp hlt_q
    have hdiff : |cdf P_n (Q.quantile p - ε / 2) - cdf Q (Q.quantile p - ε / 2)| ≤
        ProbabilityTheory.kolmogorovSmirnovDist P_n Q :=
      ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist P_n Q _
    have hdiff_le := (abs_le.mp hdiff).2
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Strong consistency of the type-6 empirical quantile under pairwise independence: for pairwise
independent measurable random variables with common marginal `Q`, `empiricalQuantileType6` at
any interior continuity point `p` of `Q.quantile` converges almost surely to `Q.quantile p`. -/
theorem tendsto_empiricalQuantileType6_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt Q.quantile p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalQuantileType6 (fun i ↦ X i ω) n p)
      atTop (𝓝 (Q.quantile p)) := by
  filter_upwards [ProbabilityTheory.tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap
    hindep] with ω hks0
  have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hks : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ) Q)
      atTop (𝓝 0) := hks0.comp hsub
  let s : ℕ → ℝ := fun i ↦ X i ω
  let k : ℕ → ℕ := fun n ↦ ⌊(n + 1 : ℝ) * p⌋₊
  have hk_ev_lt : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / p)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (p / (1 - p))
    rw [eventually_atTop]
    refine ⟨max N₁ N₂ + 1, fun n hn ↦ ?_⟩
    have hn1 : (N₁ : ℝ) < n := by exact_mod_cast (by omega : N₁ < n)
    have hn2 : (N₂ : ℝ) < n := by exact_mod_cast (by omega : N₂ < n)
    have h1p : 1 ≤ (n + 1 : ℝ) * p := by
      have hgt : 1 / p < n := hN₁.trans hn1
      have hmul : 1 < (n : ℝ) * p := (div_lt_iff₀ hp.1).mp hgt
      linarith [hp.1]
    have hnp : (n + 1 : ℝ) * p < n := by
      have h1mp : 0 < 1 - p := sub_pos.mpr hp.2
      have hgt : p / (1 - p) < n := hN₂.trans hn2
      have hmul : p < (n : ℝ) * (1 - p) := (div_lt_iff₀ h1mp).mp hgt
      linarith
    refine ⟨by rw [Nat.one_le_floor_iff]; exact h1p, ?_⟩
    exact Nat.floor_lt (by positivity) |>.mpr hnp
  have hk_mem : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n :=
    hk_ev_lt.mono fun _ h ↦ ⟨h.1, h.2.le⟩
  have hk1_mem : ∀ᶠ n in atTop, 1 ≤ k n + 1 ∧ k n + 1 ≤ n :=
    hk_ev_lt.mono fun _ h ↦ ⟨Nat.succ_pos _, h.2⟩
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hn1_div_n : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / n) * p) atTop (𝓝 p) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / n) atTop (𝓝 1) := by
      have heq : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ) / n = 1 + 1 / n := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      simpa using tendsto_const_nhds.add hinv_n
    simpa using hdiv.mul_const p
  have hk_lim : Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 p) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hn1_div_n.sub hinv_n) hn1_div_n ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlt : (n + 1 : ℝ) * p - 1 < (k n : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * p)]
      have hdiv := div_le_div_of_nonneg_right hlt.le hn_pos.le
      have hsub_div : ((n + 1 : ℝ) * p - 1) / n = (n + 1 : ℝ) / n * p - (n : ℝ)⁻¹ := by ring
      exact hsub_div ▸ hdiv
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hle : (k n : ℝ) ≤ (n + 1 : ℝ) * p :=
        Nat.floor_le (mul_nonneg (by positivity) hp.1.le)
      have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
      have hmul_div : ((n + 1 : ℝ) * p) / n = (n + 1 : ℝ) / n * p := by ring
      exact hmul_div ▸ hdiv
  have hk1_lim : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / n) atTop (𝓝 p) := by
    have heq : ∀ᶠ n : ℕ in atTop, ((k n + 1 : ℕ) : ℝ) / n = (k n : ℝ) / n + 1 / n := by
      filter_upwards [eventually_ge_atTop 1] with n _
      push_cast
      ring
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    simpa using hk_lim.add hinv_n
  have hstat0 : Tendsto (fun n ↦ ProbabilityTheory.seqOrderStatistic s n (k n)) atTop
      (𝓝 (Q.quantile p)) :=
    tendsto_seqOrderStatistic_of_tendsto_kolmogorovSmirnovDist s Q hp hcont k hk_mem hk_lim hks
  have hstat1 : Tendsto (fun n ↦ ProbabilityTheory.seqOrderStatistic s n (k n + 1)) atTop
      (𝓝 (Q.quantile p)) :=
    tendsto_seqOrderStatistic_of_tendsto_kolmogorovSmirnovDist s Q hp hcont (fun n ↦ k n + 1)
      hk1_mem hk1_lim hks
  have hdiff_zero : Tendsto (fun n ↦ ProbabilityTheory.seqOrderStatistic s n (k n + 1) -
      ProbabilityTheory.seqOrderStatistic s n (k n)) atTop (𝓝 0) := by
    simpa using hstat1.sub hstat0
  have hrem_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) * p - k n) *
      (ProbabilityTheory.seqOrderStatistic s n (k n + 1) -
        ProbabilityTheory.seqOrderStatistic s n (k n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hdiff_zero.norm)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
      (Nat.floor_le (mul_nonneg (by positivity) hp.1.le)))]
    have hlt1 : (n + 1 : ℝ) * p - k n ≤ 1 := by
      linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * p)]
    exact mul_le_of_le_one_left (norm_nonneg _) hlt1
  have hsum : Tendsto (fun n : ℕ ↦ ProbabilityTheory.seqOrderStatistic s n (k n) +
      ((n + 1 : ℝ) * p - k n) * (ProbabilityTheory.seqOrderStatistic s n (k n + 1) -
        ProbabilityTheory.seqOrderStatistic s n (k n))) atTop (𝓝 (Q.quantile p)) := by
    simpa using hstat0.add hrem_zero
  refine hsum.congr' ?_
  filter_upwards [hk_ev_lt] with n hn
  rw [empiricalQuantileType6_def]
  dsimp only [s, k]
  have hn0 : n ≠ 0 := by omega
  have hnk1 : ¬ ⌊(n + 1 : ℝ) * p⌋₊ < 1 := not_lt.mpr hn.1
  rw [ite_eq_right hn0, ite_eq_right hnk1, ite_eq_left hn.2]

/-- Strong consistency of the empirical first quartile `empQuartile1` under pairwise
independence. -/
theorem tendsto_empQuartile1_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hcont : ContinuousAt Q.quantile (1 / 4)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empQuartile1 (fun i ↦ X i ω) n) atTop (𝓝 (quartile1 Q)) :=
  tendsto_empiricalQuantileType6_ae hX hmap hindep one_fourth_mem_Ioo hcont

/-- Strong consistency of the empirical third quartile `empQuartile3` under pairwise
independence. -/
theorem tendsto_empQuartile3_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hcont : ContinuousAt Q.quantile (3 / 4)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empQuartile3 (fun i ↦ X i ω) n) atTop (𝓝 (quartile3 Q)) :=
  tendsto_empiricalQuantileType6_ae hX hmap hindep three_fourths_mem_Ioo hcont

/-- Strong consistency of the empirical interquartile range `empIqr` under pairwise
independence. -/
theorem tendsto_empIqr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hcont1 : ContinuousAt Q.quantile (1 / 4)) (hcont3 : ContinuousAt Q.quantile (3 / 4)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empIqr (fun i ↦ X i ω) n) atTop (𝓝 (iqr Q)) := by
  filter_upwards [tendsto_empQuartile1_ae hX hmap hindep hcont1,
    tendsto_empQuartile3_ae hX hmap hindep hcont3] with ω h1 h3
  simpa only [empIqr_def, iqr_def] using h3.sub h1

/-- Strong consistency of the empirical lower extreme outlier fence `empLeftFence` under
pairwise independence. -/
theorem tendsto_empLeftFence_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hcont1 : ContinuousAt Q.quantile (1 / 4)) (hcont3 : ContinuousAt Q.quantile (3 / 4)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empLeftFence (fun i ↦ X i ω) n) atTop
      (𝓝 (leftOutlierFence Q)) := by
  filter_upwards [tendsto_empQuartile1_ae hX hmap hindep hcont1,
    tendsto_empIqr_ae hX hmap hindep hcont1 hcont3] with ω h1 hiqr
  simpa only [empLeftFence_def, leftOutlierFence_def] using h1.sub (hiqr.const_mul 3)

/-- Strong consistency of the empirical upper extreme outlier fence `empRightFence` under
pairwise independence. -/
theorem tendsto_empRightFence_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hcont1 : ContinuousAt Q.quantile (1 / 4)) (hcont3 : ContinuousAt Q.quantile (3 / 4)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empRightFence (fun i ↦ X i ω) n) atTop
      (𝓝 (rightOutlierFence Q)) := by
  filter_upwards [tendsto_empQuartile3_ae hX hmap hindep hcont3,
    tendsto_empIqr_ae hX hmap hindep hcont1 hcont3] with ω h3 hiqr
  simpa only [empRightFence_def, rightOutlierFence_def] using h3.add (hiqr.const_mul 3)

private lemma empProbExtremeRight_eq_one_sub_cdf (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    empProbExtremeRight x n =
      1 - cdf (TauCeti.Probability.empiricalMeasure x (n - 1) : Measure ℝ)
        (empRightFence x n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsucc : n - 1 + 1 = n := by omega
  rw [empProbExtremeRight_def, cdf_eq_real, measureReal_def,
    TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Iic, hsucc]
  have hsum :
      (∑ i ∈ Finset.range n, (Set.Iic (empRightFence x n)).indicator (1 : ℝ → ℝ) (x i)) +
        ∑ i ∈ Finset.range n, (if empRightFence x n < x i then (1 : ℝ) else 0) =
      (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i ∈ Finset.range n,
        (Set.Iic (empRightFence x n)).indicator (1 : ℝ → ℝ) (x i) +
          (if empRightFence x n < x i then (1 : ℝ) else 0) = 1 := by
      intro i _
      by_cases hi : x i ≤ empRightFence x n
      · simp [hi, not_lt.mpr hi]
      · have hgt : empRightFence x n < x i := lt_of_not_ge hi
        simp [hi, hgt]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hsolve :
      (∑ i ∈ Finset.range n, (if empRightFence x n < x i then (1 : ℝ) else 0)) =
        n - ∑ i ∈ Finset.range n, (Set.Iic (empRightFence x n)).indicator (1 : ℝ → ℝ) (x i) :=
    eq_sub_of_add_eq' hsum
  rw [hsolve]
  field_simp [hn_pos.ne']

/-- Auxiliary continuity-regime strong consistency lemma for the empirical right extreme outlier
probability `empProbExtremeRight` under pairwise independence (for continuous parametric laws):
requires `Q.quantile` to be continuous at `1/4` and `3/4` and `cdf Q` to be continuous at
`rightOutlierFence Q` in case an atom sits at the fence. -/
theorem tendsto_empProbExtremeRight_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hcont1 : ContinuousAt Q.quantile (1 / 4)) (hcont3 : ContinuousAt Q.quantile (3 / 4))
    (hcont_cdf : ContinuousAt (cdf Q) (rightOutlierFence Q)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empProbExtremeRight (fun i ↦ X i ω) n) atTop
      (𝓝 (probExtremeRight Q)) := by
  filter_upwards [ProbabilityTheory.tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hX hmap
    hindep, tendsto_empRightFence_ae hX hmap hindep hcont1 hcont3] with ω hks0 hrf
  have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hks : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ) Q)
      atTop (𝓝 0) := hks0.comp hsub
  have hcdf_rf : Tendsto
      (fun n ↦ cdf Q (empRightFence (fun i ↦ X i ω) n)) atTop
      (𝓝 (cdf Q (rightOutlierFence Q))) :=
    hcont_cdf.tendsto.comp hrf
  have hdiff_cdf : Tendsto
      (fun n ↦ |cdf Q (empRightFence (fun i ↦ X i ω) n) - cdf Q (rightOutlierFence Q)|)
      atTop (𝓝 0) := by
    simpa using (hcdf_rf.sub_const (cdf Q (rightOutlierFence Q))).abs
  have hbound_zero : Tendsto
      (fun n ↦ ProbabilityTheory.kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ) Q +
        |cdf Q (empRightFence (fun i ↦ X i ω) n) - cdf Q (rightOutlierFence Q)|)
      atTop (𝓝 0) := by
    simpa using hks.add hdiff_cdf
  rw [probExtremeRight_eq_one_sub_cdf]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [empProbExtremeRight_eq_one_sub_cdf _ hn, Real.norm_eq_abs]
  have htri :
      |1 - cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ)
          (empRightFence (fun i ↦ X i ω) n) - (1 - cdf Q (rightOutlierFence Q))| ≤
        |cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ)
            (empRightFence (fun i ↦ X i ω) n) - cdf Q (empRightFence (fun i ↦ X i ω) n)| +
          |cdf Q (empRightFence (fun i ↦ X i ω) n) - cdf Q (rightOutlierFence Q)| := by
    have heq :
        1 - cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ)
            (empRightFence (fun i ↦ X i ω) n) - (1 - cdf Q (rightOutlierFence Q)) =
          -(cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) : Measure ℝ)
              (empRightFence (fun i ↦ X i ω) n) - cdf Q (rightOutlierFence Q)) := by ring
    rw [heq, abs_neg]
    exact abs_sub_le _ (cdf Q (empRightFence (fun i ↦ X i ω) n)) _
  exact htri.trans (add_le_add
    (ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _) le_rfl)

private lemma bernoulliHalf_quantile_eq_zero :
    (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).quantile (1 / 2) = 0 := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let B := bernoulliMeasure (1 : ℝ) 0 p₀
  have hset : {x : ℝ | (1 / 2 : ℝ) ≤ cdf B x} = Ici 0 := by
    ext x
    rw [Set.mem_ofPred_eq, mem_Ici, cdf_eq_real]
    by_cases hx0 : 0 ≤ x
    · by_cases hx1 : 1 ≤ x
      · rw [bernoulliMeasure_real_apply_of_mem_of_mem p₀ measurableSet_Iic hx1 hx0]
        exact iff_of_true (by norm_num) hx0
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p₀ measurableSet_Iic hx1 hx0]
        change (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ↔ 0 ≤ x
        exact iff_of_true (by norm_num) hx0
    · have hnot1 : ¬ (1 : ℝ) ≤ x := fun h ↦ hx0 (zero_le_one.trans h)
      rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p₀ measurableSet_Iic hnot1 hx0]
      exact iff_of_false (by norm_num) hx0
  rw [Measure.quantile_def, hset, csInf_Ici]

private lemma empiricalQuantileType6_odd_half (x : ℕ → ℝ) (m : ℕ) :
    empiricalQuantileType6 x (2 * m + 1) (1 / 2) =
      ProbabilityTheory.seqOrderStatistic x (2 * m + 1) (m + 1) := by
  have hprod : ((2 * m + 1 : ℕ) + 1 : ℝ) * (1 / 2) = ((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [empiricalQuantileType6_def, hprod, Nat.floor_natCast]
  dsimp only
  rw [ite_eq_right (by omega : 2 * m + 1 ≠ 0), ite_eq_right (by omega : ¬ m + 1 < 1)]
  split_ifs with hlt
  · rw [show ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 0 by ring, zero_mul, add_zero]
  · have hm : m = 0 := by omega
    rw [hm]

private lemma seqOrderStatistic_odd_mid_eq_one_iff {s : ℕ → ℝ}
    (hs : ∀ i, s i = 0 ∨ s i = 1) (m : ℕ) :
    ProbabilityTheory.seqOrderStatistic s (2 * m + 1) (m + 1) = 1 ↔
      (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ s i ≤ 0).card ≤ m := by
  classical
  have hmem : 0 < m + 1 ∧ m + 1 ≤ 2 * m + 1 := ⟨Nat.succ_pos m, by omega⟩
  have h01 :
      ProbabilityTheory.seqOrderStatistic s (2 * m + 1) (m + 1) = 0 ∨
        ProbabilityTheory.seqOrderStatistic s (2 * m + 1) (m + 1) = 1 := by
    rw [ProbabilityTheory.seqOrderStatistic_of_mem s hmem, TauCeti.orderStatistic_def]
    exact hs _
  have hnot :
      ProbabilityTheory.seqOrderStatistic s (2 * m + 1) (m + 1) = 1 ↔
        ¬ ProbabilityTheory.seqOrderStatistic s (2 * m + 1) (m + 1) ≤ 0 := by
    rcases h01 with h | h <;> simp [h]
  rw [hnot, ProbabilityTheory.seqOrderStatistic_of_mem s hmem, TauCeti.orderStatistic_le_iff]
  change ¬ (m + 1 - 1 < (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ s i ≤ 0).card) ↔ _
  omega

private lemma seqOrderStatistic_odd_mid_flip_eq_one_iff {s : ℕ → ℝ}
    (hs : ∀ i, s i = 0 ∨ s i = 1) (m : ℕ) :
    ProbabilityTheory.seqOrderStatistic (fun i ↦ 1 - s i) (2 * m + 1) (m + 1) = 1 ↔
      ProbabilityTheory.seqOrderStatistic s (2 * m + 1) (m + 1) ≠ 1 := by
  classical
  have hs' : ∀ i, (fun j ↦ 1 - s j) i = 0 ∨ (fun j ↦ 1 - s j) i = 1 := fun i ↦ by
    rcases hs i with h | h
    · right; simp [h]
    · left; simp [h]
  simp only [ne_eq, seqOrderStatistic_odd_mid_eq_one_iff hs' m,
    seqOrderStatistic_odd_mid_eq_one_iff hs m]
  have hpred : ∀ i : Fin (2 * m + 1), (1 - s i ≤ 0) ↔ ¬ (s i ≤ 0) := fun i ↦ by
    rcases hs i with h | h <;> simp [h]
  have hfilter :
      (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ 1 - s i ≤ 0) =
        Finset.univ.filter fun i : Fin (2 * m + 1) ↦ ¬ (s i ≤ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred i]
  have hsum :
      (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ s i ≤ 0).card +
        (Finset.univ.filter fun i : Fin (2 * m + 1) ↦ 1 - s i ≤ 0).card = 2 * m + 1 := by
    rw [hfilter, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- Counterexample refuting unqualified strong consistency of fixed-`p` type-6 empirical quantiles
at discontinuity points of `Q.quantile`: for i.i.d. symmetric Bernoulli variables on `{0, 1}`,
`Q.quantile (1 / 2) = 0`, yet `empiricalQuantileType6` at `p = 1 / 2` equals `1` with probability
`1 / 2` along odd sample sizes `2 * m + 1` and fails to converge almost surely to `0`. -/
theorem erratum_empiricalQuantileType6_counterexample :
    let B : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ B)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    (∀ i, Measurable (X i)) ∧
      (∀ i, μ.map (X i) = B) ∧
      iIndepFun X μ ∧
      B.quantile (1 / 2) = 0 ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalQuantileType6 (fun i ↦ X i ω) n (1 / 2))
        atTop (𝓝 (B.quantile (1 / 2)))) := by
  intro B μ X
  refine ⟨fun i ↦ measurable_pi_apply i, fun i ↦ Measure.infinitePi_map_eval _ i, ?_,
    bernoulliHalf_quantile_eq_zero, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ B) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
  · intro htend
    rw [bernoulliHalf_quantile_eq_zero] at htend
    let flip : (ℕ → ℝ) → (ℕ → ℝ) := fun ω i ↦ 1 - ω i
    have hflip_meas : Measurable flip :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.sub (measurable_pi_apply i)
    have hB_flip : B.map (fun x : ℝ ↦ 1 - x) = B := by
      dsimp only [B]
      rw [map_bernoulliMeasure, bernoulliMeasure_def, bernoulliMeasure_def]
      simp only [sub_zero, sub_self]
      have hσ : unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩ =
          ⟨1 / 2, by norm_num, by norm_num⟩ := by
        ext; norm_num
      rw [hσ, add_comm]
    have hμ_flip : μ.map flip = μ := by
      dsimp only [μ, flip]
      rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ B) (f := fun (_ : ℕ) (x : ℝ) ↦ 1 - x)
        (fun _ ↦ measurable_const.sub measurable_id)]
      simp only [hB_flip]
    have hB_support : B ({(0 : ℝ), (1 : ℝ)}ᶜ) = 0 := by
      have h1 : B {0, 1} = 1 :=
        bernoulliMeasure_apply_of_mem_of_mem ⟨1 / 2, by norm_num, by norm_num⟩
          (by measurability) (by simp) (by simp)
      rw [measure_compl (by measurability) (measure_ne_top _ _), h1, measure_univ, tsub_self]
    have hae_coord : ∀ i : ℕ, ∀ᵐ ω ∂μ, ω i = 0 ∨ ω i = 1 := fun i ↦ by
      have hmap : μ.map (fun ω : ℕ → ℝ ↦ ω i) = B := Measure.infinitePi_map_eval _ i
      rw [ae_iff]
      have hpre : {ω : ℕ → ℝ | ¬ (ω i = 0 ∨ ω i = 1)} =
          (fun ω : ℕ → ℝ ↦ ω i) ⁻¹' ({(0 : ℝ), (1 : ℝ)}ᶜ) := by ext ω; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (by measurability), hmap, hB_support]
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : ℕ, ω i = 0 ∨ ω i = 1 := ae_all_iff.mpr hae_coord
    let A : ℕ → Set (ℕ → ℝ) :=
      fun m ↦ {ω | empiricalQuantileType6 (fun i ↦ ω i) (2 * m + 1) (1 / 2) = 1}
    have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ by
      have hfun :
          (fun ω : ℕ → ℝ ↦ empiricalQuantileType6 (fun i ↦ ω i) (2 * m + 1) (1 / 2)) =
            fun ω ↦ ProbabilityTheory.seqOrderStatistic ω (2 * m + 1) (m + 1) := by
        ext ω
        exact empiricalQuantileType6_odd_half ω m
      change MeasurableSet ((fun ω : ℕ → ℝ ↦
        empiricalQuantileType6 (fun i ↦ ω i) (2 * m + 1) (1 / 2)) ⁻¹' {1})
      rw [hfun]
      exact (ProbabilityTheory.measurable_seqOrderStatistic (2 * m + 1) (m + 1))
        (measurableSet_singleton 1)
    have huniv_real : μ.real Set.univ = 1 := by
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    have hA_real : ∀ m, μ.real (A m) = 1 / 2 := fun m ↦ by
      have hae_eq : (flip ⁻¹' A m : Set (ℕ → ℝ)) =ᵐ[μ] ((A m)ᶜ : Set (ℕ → ℝ)) := by
        filter_upwards [hae_all] with ω hω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, A, flip]
        rw [empiricalQuantileType6_odd_half, empiricalQuantileType6_odd_half]
        exact seqOrderStatistic_odd_mid_flip_eq_one_iff hω m
      have h1 : μ.real (A m) = μ.real ((A m)ᶜ) := by
        calc
          μ.real (A m) = (μ.map flip).real (A m) := by rw [hμ_flip]
          _ = μ.real (flip ⁻¹' A m) := map_measureReal_apply hflip_meas (hA_meas m)
          _ = μ.real ((A m)ᶜ) := measureReal_congr hae_eq
      rw [measureReal_compl (hA_meas m), huniv_real] at h1
      linarith
    let C : ℕ → Set (ℕ → ℝ) := fun N ↦ ⋂ m ≥ N, (A m)ᶜ
    have hC_mono : Monotone C := fun N₁ N₂ hN ω hω ↦ by
      simp only [C, Set.mem_iInter] at hω ⊢
      intro m hm
      exact hω m (hN.trans hm)
    have hC_meas : ∀ N, MeasurableSet (C N) := fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ (hA_meas m).compl
    have hae_union : ∀ᵐ ω ∂μ, ω ∈ ⋃ N, C N := by
      filter_upwards [htend] with ω hω
      have hodd :
          Tendsto (fun m ↦ empiricalQuantileType6 (fun i ↦ ω i) (2 * m + 1) (1 / 2))
            atTop (𝓝 0) :=
        hω.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
      have hev : ∀ᶠ m in atTop,
          empiricalQuantileType6 (fun i ↦ ω i) (2 * m + 1) (1 / 2) < 1 / 2 :=
        hodd.eventually (Iio_mem_nhds (by norm_num))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      rw [Set.mem_iUnion]
      refine ⟨N, ?_⟩
      simp only [C, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, A]
      intro m hm heq
      have hlt := hN m hm
      linarith
    have hC_union_eq_one : μ (⋃ N, C N) = 1 := by
      have hcompl_zero : μ ((⋃ N, C N)ᶜ) = 0 := ae_iff.mp hae_union
      rw [measure_compl (MeasurableSet.iUnion hC_meas) (measure_ne_top μ _),
        measure_univ] at hcompl_zero
      exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl_zero)
    have htend_enn : Tendsto (fun N ↦ μ (C N)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, hC_union_eq_one] using
        tendsto_measure_iUnion_atTop (μ := μ) hC_mono
    have htend_real : Tendsto (fun N ↦ μ.real (C N)) atTop (𝓝 1) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_enn
      simpa only [Function.comp_def, ← measureReal_def, ENNReal.toReal_one] using hcomp
    obtain ⟨N, hN⟩ :=
      (htend_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    have hsub : C N ⊆ (A N)ᶜ := fun ω hω ↦ Set.mem_iInter₂.mp hω N le_rfl
    have hCN_le : μ.real (C N) ≤ 1 / 2 := by
      calc
        μ.real (C N) ≤ μ.real ((A N)ᶜ) := measureReal_mono hsub
        _ = 1 - μ.real (A N) := by rw [measureReal_compl (hA_meas N), huniv_real]
        _ = 1 / 2 := by rw [hA_real N]; norm_num
    linarith

end EmpiricalQuantiles

end Papers.arxiv_1807_04751
