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
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1807_04751.HeavyTailedLaws
public import Papers.arxiv_1807_04751.OutlierCharacteristics

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Distribution-Sensitive Extremal Index Estimators and Strong Consistency

This module formalizes Section 3 of Pavlina Jordanova and Monika P. Peteva, *"Tails and
probabilities for extreme outliers"* (`arXiv:1807.04751v1`), together with two formal
counterexamples and amendments for statements in Sections 1 and 3, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1807_04751.isRegularlyVarying_survivalFun_iff`,
  `Papers.arxiv_1807_04751.exists_isRegularlyVarying_survivalFun_iff`,
  `Papers.arxiv_1807_04751.tailIndex_unique_of_isRegularlyVarying`,
  `Papers.arxiv_1807_04751.isRegularlyVarying_survivalFun_hillHorrorMeasure`: equivalence between
  the tail ratio limit for regularly varying tails and
  `Asymptotics.IsRegularlyVarying (survivalFun μ) (-α)`, index uniqueness, and regular variation of
  Pareto, Fréchet, and Hill-horror survival functions.
* `Papers.arxiv_1807_04751.estParetoN`, `Papers.arxiv_1807_04751.estParetoQ`,
  `Papers.arxiv_1807_04751.estFrechetN`, `Papers.arxiv_1807_04751.estFrechetQ`,
  `Papers.arxiv_1807_04751.estHillHorrorN`, `Papers.arxiv_1807_04751.estHillHorrorQ`:
  all six distribution-sensitive extremal index estimators.
* `Papers.arxiv_1807_04751.paretoN_population_eq`,
  `Papers.arxiv_1807_04751.paretoQ_population_eq`,
  `Papers.arxiv_1807_04751.frechetN_population_eq`,
  `Papers.arxiv_1807_04751.frechetQ_population_eq`,
  `Papers.arxiv_1807_04751.hillHorrorN_population_eq`,
  `Papers.arxiv_1807_04751.hillHorrorQ_population_eq`: exact population inversion identities on
  `paretoMeasure`, `frechetScaleMeasure`, and `hillHorrorMeasure`.
* `Papers.arxiv_1807_04751.estParetoQ_map_const_mul`,
  `Papers.arxiv_1807_04751.estFrechetQ_map_const_mul`,
  `Papers.arxiv_1807_04751.estHillHorrorQ_map_const_mul`: positive scale invariance of the
  three quantile-matching estimators.
* `Papers.arxiv_1807_04751.tendsto_estParetoN_ae`,
  `Papers.arxiv_1807_04751.tendsto_estParetoQ_ae`,
  `Papers.arxiv_1807_04751.tendsto_estFrechetN_ae`,
  `Papers.arxiv_1807_04751.tendsto_estFrechetQ_ae`,
  `Papers.arxiv_1807_04751.tendsto_estHillHorrorN_ae`,
  `Papers.arxiv_1807_04751.tendsto_estHillHorrorQ_ae`: almost-sure strong consistency of all six
  estimators under pairwise independence on their target parametric families.
* `Papers.arxiv_1807_04751.erratum_frechet_quantile_probExtremeRight_ne_rightOutlierFence`,
  `Papers.arxiv_1807_04751.quantile_one_sub_probExtremeRight_frechetScaleMeasure`,
  `Papers.arxiv_1807_04751.erratum_sampleQuantile_counterexample`: counterexamples and amended
  identities for the Fréchet fence quantile level and sample-quantile continuity notes.

## Source correspondence

* Section 1, line 86 (strong consistency of sample quantiles): analyzed and refuted without
  quantile-continuity in `erratum_sampleQuantile_counterexample`.
* Section 3, Equation (2) (lines 256–259): `isRegularlyVarying_survivalFun_iff`,
  `exists_isRegularlyVarying_survivalFun_iff`, `tailIndex_unique_of_isRegularlyVarying`,
  `tendsto_survivalRatio_paretoMeasure`, `tendsto_survivalRatio_frechetScaleMeasure`,
  `isRegularlyVarying_survivalFun_hillHorrorMeasure`.
* Section 3, part 1 (lines 265–278): `estParetoN`, `estParetoQ`, `paretoN_population_eq`,
  `paretoQ_population_eq`, `estParetoQ_map_const_mul`, `tendsto_estParetoN_ae`,
  `tendsto_estParetoQ_ae`.
* Section 3, part 2 (lines 280–289): `estFrechetN`, `estFrechetQ`, `frechetN_population_eq`,
  `frechetQ_population_eq`, `estFrechetQ_map_const_mul`, `tendsto_estFrechetN_ae`,
  `tendsto_estFrechetQ_ae`, `erratum_frechet_quantile_probExtremeRight_ne_rightOutlierFence`,
  `quantile_one_sub_probExtremeRight_frechetScaleMeasure`.
* Section 3, part 3 (lines 291–303): `estHillHorrorN`, `estHillHorrorQ`,
  `hillHorrorN_population_eq`, `hillHorrorQ_population_eq`, `estHillHorrorQ_map_const_mul`,
  `tendsto_estHillHorrorN_ae`, `tendsto_estHillHorrorQ_ae`.

## Formalization Notes

See `## Formalization Notes` in `README.md` for full details:
* Section 3, line 281 of `arXiv:1807.04751v1` writes
  $F^\leftarrow(p_{eR}(X)) = Q_3(X) + 3(Q_3(X) - Q_1(X))$ when deriving $\hat{\alpha}_{Fr,n}$,
  whereas the upper outlier fence corresponds to level $1 - p_{eR}(X)$ rather than $p_{eR}(X)$.
  For every Fréchet law with $\alpha > 0$ and $\sigma > 0$,
  $p_{eR}(X) < 1/4 < 3/4 < F_X(Q_3(X) + 3\,\mathrm{IQR}(X))$, so
  $F_X^\leftarrow(p_{eR}(X)) < Q_3(X) + 3\,\mathrm{IQR}(X)$ while
  $F_X^\leftarrow(1 - p_{eR}(X)) = Q_3(X) + 3\,\mathrm{IQR}(X)$ holds identically.
* Section 1, line 86 of `arXiv:1807.04751v1` states unqualifiedly that if $k_n \to \infty$ and
  $k_n / n \to p \in (0, 1)$ then $X_{(k_n:n)} \to F_X^\leftarrow(p)$ almost surely. This fails at
  discontinuity points of $F_X^\leftarrow$: for i.i.d. symmetric Bernoulli variables taking values
  in $\{0, 1\}$ with $p = 1/2$ and $k_n = \min(n, \lfloor n/2 \rfloor + \lfloor n^{3/4} \rfloor)$,
  we have $F_X^\leftarrow(1/2) = 0$ whereas $X_{(k_n:n)} = 1$ eventually almost surely by
  Hoeffding's inequality and the first Borel–Cantelli lemma.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_1807_04751

/-! ### 1. Regularly Varying Survival Tails and Uniqueness of the Tail Index -/

section RegularVariation

/-- A probability law has survival function regularly varying of index `-α` if and only if
`cdf μ t < 1` eventually as `t → +∞` and `(1 - cdf μ (x * t)) / (1 - cdf μ t) → x ^ (-α)`
for every `x > 0`. -/
theorem isRegularlyVarying_survivalFun_iff (μ : Measure ℝ) (α : ℝ) :
    Asymptotics.IsRegularlyVarying (survivalFun μ) (-α) ↔
      (∀ᶠ t in atTop, cdf μ t < 1) ∧
        ∀ x > 0, Tendsto (fun t ↦ (1 - cdf μ (x * t)) / (1 - cdf μ t)) atTop (𝓝 (x ^ (-α))) := by
  rw [Asymptotics.isRegularlyVarying_iff]
  simp only [survivalFun_def, sub_pos]

/-- Existential equivalence for the regular-variation tail condition with positive tail index
`α > 0`. -/
theorem exists_isRegularlyVarying_survivalFun_iff (μ : Measure ℝ) :
    (∃ α : ℝ, 0 < α ∧ Asymptotics.IsRegularlyVarying (survivalFun μ) (-α)) ↔
      ∃ α : ℝ, 0 < α ∧ (∀ᶠ t in atTop, cdf μ t < 1) ∧
        ∀ x > 0, Tendsto (fun t ↦ (1 - cdf μ (x * t)) / (1 - cdf μ t)) atTop (𝓝 (x ^ (-α))) := by
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  exact isRegularlyVarying_survivalFun_iff μ α

/-- Uniqueness of the tail index `α` for a measure whose survival function is regularly varying
of index `-α`. -/
theorem tailIndex_unique_of_isRegularlyVarying {μ : Measure ℝ} {α₁ α₂ : ℝ}
    (h₁ : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α₁))
    (h₂ : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α₂)) : α₁ = α₂ :=
  neg_inj.mp (h₁.index_unique h₂)

/-- Direct uniqueness of the tail index `α` from the survival-ratio limit characterization. -/
theorem tailIndex_unique_of_tendsto_survivalRatio {μ : Measure ℝ} {α₁ α₂ : ℝ}
    (hlt : ∀ᶠ t in atTop, cdf μ t < 1)
    (h₁ : ∀ x > 0, Tendsto (fun t ↦ (1 - cdf μ (x * t)) / (1 - cdf μ t)) atTop (𝓝 (x ^ (-α₁))))
    (h₂ : ∀ x > 0, Tendsto (fun t ↦ (1 - cdf μ (x * t)) / (1 - cdf μ t)) atTop (𝓝 (x ^ (-α₂)))) :
    α₁ = α₂ := by
  have hr₁ : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α₁) :=
    (isRegularlyVarying_survivalFun_iff μ α₁).mpr ⟨hlt, h₁⟩
  have hr₂ : Asymptotics.IsRegularlyVarying (survivalFun μ) (-α₂) :=
    (isRegularlyVarying_survivalFun_iff μ α₂).mpr ⟨hlt, h₂⟩
  exact tailIndex_unique_of_isRegularlyVarying hr₁ hr₂

/-- The Pareto distribution `paretoMeasure δ α` (`0 < δ`, `0 < α`) satisfies the regular-variation
survival-ratio limit with index `α`. -/
theorem tendsto_survivalRatio_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    (∀ᶠ t in atTop, cdf (paretoMeasure δ α) t < 1) ∧
      ∀ x > 0,
        Tendsto (fun t ↦ (1 - cdf (paretoMeasure δ α) (x * t)) / (1 - cdf (paretoMeasure δ α) t))
          atTop (𝓝 (x ^ (-α))) :=
  (isRegularlyVarying_survivalFun_iff (paretoMeasure δ α) α).mp
    (isRegularlyVarying_survivalFun_paretoMeasure hδ hα)

/-- The Fréchet distribution `frechetScaleMeasure α σ` (`0 < α`, `0 < σ`) satisfies the
regular-variation survival-ratio limit with index `α`. -/
theorem tendsto_survivalRatio_frechetScaleMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (∀ᶠ t in atTop, cdf (frechetScaleMeasure α σ) t < 1) ∧
      ∀ x > 0,
        Tendsto
          (fun t ↦
            (1 - cdf (frechetScaleMeasure α σ) (x * t)) / (1 - cdf (frechetScaleMeasure α σ) t))
          atTop (𝓝 (x ^ (-α))) :=
  (isRegularlyVarying_survivalFun_iff (frechetScaleMeasure α σ) α).mp
    (isRegularlyVarying_survivalFun_frechetScaleMeasure hα hσ)

/-- For `α > 0`, the Hill-horror survival function is regularly varying of index `-α`. -/
theorem isRegularlyVarying_survivalFun_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    Asymptotics.IsRegularlyVarying (survivalFun (hillHorrorMeasure α)) (-α) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  let S : ℝ → ℝ := survivalFun (hillHorrorMeasure α)
  let e : ℝ → ℝ := fun x ↦ -Real.log (S x)
  have hS_pos : ∀ x : ℝ, 0 < S x := fun x ↦
    survivalFun_pos_iff_cdf_lt_one.mpr (cdf_hillHorrorMeasure_lt_one hα x)
  have hS_lt_one : ∀ x > 0, S x < 1 := fun x hx ↦ by
    dsimp only [S]
    rw [survivalFun_def]
    linarith [cdf_hillHorrorMeasure_pos hα hx]
  have he_pos : ∀ x > 0, 0 < e x := fun x hx ↦
    neg_pos.mpr (Real.log_neg (hS_pos x) (hS_lt_one x hx))
  have hx_eq : ∀ x > 0, x = e x * (S x) ^ (-1 / α) := fun x hx ↦ by
    have hinv := (cdf_hillHorrorMeasure_eq_one_sub_of_quantile hα hx).2
    simpa only [S, e, survivalFun_def] using hinv.symm
  have hS_to_zero : Tendsto S atTop (𝓝 0) := tendsto_survivalFun_atTop (hillHorrorMeasure α)
  have he_atTop : Tendsto e atTop atTop := by
    refine Tendsto.comp tendsto_neg_atBot_atTop ?_
    exact Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hS_to_zero, Eventually.of_forall fun x ↦ (hS_pos x).ne'⟩)
  have hlog_div : Tendsto (fun x ↦ Real.log (e x) / e x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp he_atTop
  have hratio_inv : Tendsto (fun x ↦ α * Real.log x / e x) atTop (𝓝 1) := by
    have hlim : Tendsto (fun x ↦ α * (Real.log (e x) / e x) + 1) atTop (𝓝 (α * 0 + 1)) :=
      (tendsto_const_nhds.mul hlog_div).add tendsto_const_nhds
    rw [mul_zero, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hex : 0 < e x := he_pos x hx
    have hrpow : (S x) ^ (-1 / α) = Real.exp (e x / α) := by
      rw [Real.rpow_def_of_pos (hS_pos x)]
      congr 1
      dsimp only [e]
      ring
    have hx_exp : x = e x * Real.exp (e x / α) := by
      nth_rw 1 [hx_eq x hx]
      rw [hrpow]
    have hlogx : Real.log x = Real.log (e x) + e x / α := by
      conv_lhs => rw [hx_exp]
      rw [Real.log_mul hex.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlogx]
    field_simp [hα.ne', hex.ne']
  have hratio : Tendsto (fun x ↦ e x / (α * Real.log x)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hratio_inv.inv₀ one_ne_zero
  let L : ℝ → ℝ := fun x ↦ (α * Real.log x) ^ α
  have hL : Asymptotics.IsSlowlyVarying L :=
    (Asymptotics.isSlowlyVarying_log.const_mul hα).rpow_const α
  have hbase : Asymptotics.IsRegularlyVarying (fun x ↦ x ^ (-α) * L x) (-α) :=
    hL.rpow_mul (-α)
  have hequiv : Tendsto (fun x ↦ S x / (x ^ (-α) * L x)) atTop (𝓝 1) := by
    have hrpow_lim : Tendsto (fun x ↦ (e x / (α * Real.log x)) ^ α) atTop (𝓝 ((1 : ℝ) ^ α)) :=
      hratio.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hrpow_lim
    refine hrpow_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlogx_pos : 0 < α * Real.log x := mul_pos hα (Real.log_pos hx)
    have hS_pow : S x = (e x) ^ α * x ^ (-α) := by
      have hx_eq' : x = e x * (S x) ^ (-1 / α) := hx_eq x hx0
      have hpow_eq : x ^ α = (e x) ^ α * ((S x) ^ (-1 / α)) ^ α := by
        rw [← Real.mul_rpow (he_pos x hx0).le (Real.rpow_nonneg (hS_pos x).le _), ← hx_eq']
      rw [← Real.rpow_mul (hS_pos x).le,
        show (-1 / α : ℝ) * α = -1 by field_simp [hα.ne'], Real.rpow_neg_one] at hpow_eq
      have he_pow : (x ^ α)⁻¹ = x ^ (-α) := (Real.rpow_neg hx0.le α).symm
      rw [← he_pow]
      have hS_ne : S x ≠ 0 := (hS_pos x).ne'
      have hxα_ne : x ^ α ≠ 0 := (Real.rpow_pos_of_pos hx0 α).ne'
      calc
        S x = S x * (x ^ α * (x ^ α)⁻¹) := by rw [mul_inv_cancel₀ hxα_ne, mul_one]
        _ = (S x * ((e x) ^ α * (S x)⁻¹)) * (x ^ α)⁻¹ := by rw [← hpow_eq]; ring
        _ = (e x) ^ α * (x ^ α)⁻¹ := by rw [mul_comm (e x ^ α) (S x)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hS_ne, one_mul]
    dsimp only [L]
    rw [Real.div_rpow (he_pos x hx0).le hlogx_pos.le, hS_pow]
    have hL_ne : (α * Real.log x) ^ α ≠ 0 := (Real.rpow_pos_of_pos hlogx_pos α).ne'
    have hx_ne : x ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hx0 (-α)).ne'
    field_simp [hL_ne, hx_ne]
  exact hbase.of_isEquivalent
    ((Asymptotics.isEquivalent_iff_tendsto_one hbase.eventually_ne_zero).mpr hequiv)

end RegularVariation

/-! ### 2. Six Distribution-Sensitive Extremal Index Estimators -/

section EstimatorDefinitions

/-- Pareto-type fence/tail extremal index estimator
`-log (empProbExtremeRight x n) / log (empRightFence x n)`. -/
def estParetoN (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (empProbExtremeRight x n) / Real.log (empRightFence x n)

/-- Unfolding identity for `estParetoN`. -/
theorem estParetoN_def (x : ℕ → ℝ) (n : ℕ) :
    estParetoN x n = -Real.log (empProbExtremeRight x n) / Real.log (empRightFence x n) :=
  rfl

/-- Pareto-type quartile-matching extremal index estimator
`log 3 / (log (empQuartile3 x n) - log (empQuartile1 x n))`. -/
def estParetoQ (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log 3 / (Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n))

/-- Unfolding identity for `estParetoQ`. -/
theorem estParetoQ_def (x : ℕ → ℝ) (n : ℕ) :
    estParetoQ x n = Real.log 3 / (Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n)) :=
  rfl

/-- Fréchet-type fence/tail extremal index estimator
`-log (-log (1 - empProbExtremeRight x n)) / log (empRightFence x n)`. -/
def estFrechetN (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (-Real.log (1 - empProbExtremeRight x n)) / Real.log (empRightFence x n)

/-- Unfolding identity for `estFrechetN`. -/
theorem estFrechetN_def (x : ℕ → ℝ) (n : ℕ) :
    estFrechetN x n =
      -Real.log (-Real.log (1 - empProbExtremeRight x n)) / Real.log (empRightFence x n) :=
  rfl

/-- Fréchet-type quartile-matching extremal index estimator
`(log (log 4) - log (log (4 / 3))) / (log (empQuartile3 x n) - log (empQuartile1 x n))`. -/
def estFrechetQ (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.log (Real.log 4) - Real.log (Real.log (4 / 3))) /
    (Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n))

/-- Unfolding identity for `estFrechetQ`. -/
theorem estFrechetQ_def (x : ℕ → ℝ) (n : ℕ) :
    estFrechetQ x n =
      (Real.log (Real.log 4) - Real.log (Real.log (4 / 3))) /
        (Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n)) :=
  rfl

/-- Hill-horror fence/tail extremal index estimator
`log (empProbExtremeRight x n) / log (-log (empProbExtremeRight x n) / empRightFence x n)`. -/
def estHillHorrorN (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (empProbExtremeRight x n) /
    Real.log (-Real.log (empProbExtremeRight x n) / empRightFence x n)

/-- Unfolding identity for `estHillHorrorN`. -/
theorem estHillHorrorN_def (x : ℕ → ℝ) (n : ℕ) :
    estHillHorrorN x n =
      Real.log (empProbExtremeRight x n) /
        Real.log (-Real.log (empProbExtremeRight x n) / empRightFence x n) :=
  rfl

/-- Hill-horror quartile-matching extremal index estimator
`log 3 / (log (empQuartile3 x n) - log (empQuartile1 x n) + log (log (4 / 3)) - log (log 4))`. -/
def estHillHorrorQ (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log 3 /
    (Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n) +
      Real.log (Real.log (4 / 3)) - Real.log (Real.log 4))

/-- Unfolding identity for `estHillHorrorQ`. -/
theorem estHillHorrorQ_def (x : ℕ → ℝ) (n : ℕ) :
    estHillHorrorQ x n =
      Real.log 3 /
        (Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n) +
          Real.log (Real.log (4 / 3)) - Real.log (Real.log 4)) :=
  rfl

end EstimatorDefinitions

/-! ### 3. Exact Population Characteristics and Inversion Identities -/

section PopulationInversionIdentities

private lemma one_fourth_mem_Ioo_est : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨by norm_num, by norm_num⟩

private lemma three_fourths_mem_Ioo_est : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 :=
  ⟨by norm_num, by norm_num⟩

private lemma log_four_thirds_pos_est : 0 < Real.log (4 / 3) :=
  Real.log_pos (by norm_num)

private lemma log_four_pos_est : 0 < Real.log 4 :=
  Real.log_pos (by norm_num)

private lemma log_four_thirds_lt_log_four_est : Real.log (4 / 3) < Real.log 4 :=
  Real.log_lt_log (by norm_num) (by norm_num)

private lemma log_four_thirds_lt_one_est : Real.log (4 / 3) < 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

private lemma neg_log_one_fourth_est : -Real.log (1 / 4) = Real.log 4 := by
  rw [one_div, Real.log_inv, neg_neg]

private lemma neg_log_three_fourths_est : -Real.log (3 / 4) = Real.log (4 / 3) := by
  rw [← Real.log_inv, inv_div]

private lemma quartile1_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    quartile1 (paretoMeasure δ α) = δ * (4 / 3) ^ (1 / α) := by
  rw [quartile1_def,
    TauCeti.Probability.quantile_paretoMeasure hδ hα one_fourth_mem_Ioo_est,
    show (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 2; ring

private lemma quartile3_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    quartile3 (paretoMeasure δ α) = δ * 4 ^ (1 / α) := by
  rw [quartile3_def,
    TauCeti.Probability.quantile_paretoMeasure hδ hα three_fourths_mem_Ioo_est,
    show (1 - 3 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 2; ring

private lemma quartile1_paretoMeasure_pos {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    0 < quartile1 (paretoMeasure δ α) := by
  rw [quartile1_paretoMeasure hδ hα]
  exact mul_pos hδ (Real.rpow_pos_of_pos (by norm_num) _)

private lemma quartile3_paretoMeasure_pos {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    0 < quartile3 (paretoMeasure δ α) := by
  rw [quartile3_paretoMeasure hδ hα]
  exact mul_pos hδ (Real.rpow_pos_of_pos (by norm_num) _)

/-- Exact quartile ratio of the Pareto law: `Q_3 / Q_1 = 3 ^ (1 / α)`. -/
theorem quartile_ratio_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    quartile3 (paretoMeasure δ α) / quartile1 (paretoMeasure δ α) = 3 ^ (1 / α) := by
  rw [quartile3_paretoMeasure hδ hα, quartile1_paretoMeasure hδ hα,
    mul_div_mul_left _ _ hδ.ne', ← Real.div_rpow (by norm_num) (by norm_num)]
  norm_num

private lemma threshold_lt_rightOutlierFence_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    δ < rightOutlierFence (paretoMeasure δ α) := by
  have hq3 : δ < quartile3 (paretoMeasure δ α) := by
    rw [quartile3_paretoMeasure hδ hα]
    have hpow : 1 < (4 : ℝ) ^ (1 / α) := Real.one_lt_rpow (by norm_num) (div_pos one_pos hα)
    linarith [mul_lt_mul_of_pos_left hpow hδ]
  exact hq3.trans_le (quartile3_le_rightOutlierFence _)

private lemma one_lt_rightOutlierFence_paretoMeasure {α : ℝ} (hα : 0 < α) :
    1 < rightOutlierFence (paretoMeasure 1 α) :=
  threshold_lt_rightOutlierFence_paretoMeasure one_pos hα

/-- For `0 < α`, the upper extreme outlier fence of `paretoMeasure 1 α` exceeds `1`. -/
theorem paretoOne_one_lt_rightOutlierFence {α : ℝ} (hα : 0 < α) :
    1 < rightOutlierFence (paretoMeasure 1 α) :=
  one_lt_rightOutlierFence_paretoMeasure hα

private lemma probExtremeRight_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    probExtremeRight (paretoMeasure δ α) =
      (δ / rightOutlierFence (paretoMeasure δ α)) ^ α := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  have hlt := threshold_lt_rightOutlierFence_paretoMeasure hδ hα
  rw [probExtremeRight_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq hδ hα,
    ite_eq_right (not_lt.mpr hlt.le), sub_sub_cancel]

private lemma probExtremeRight_paretoMeasure_pos {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    0 < probExtremeRight (paretoMeasure δ α) := by
  rw [probExtremeRight_paretoMeasure hδ hα]
  have hR : 0 < rightOutlierFence (paretoMeasure δ α) :=
    hδ.trans (threshold_lt_rightOutlierFence_paretoMeasure hδ hα)
  exact Real.rpow_pos_of_pos (div_pos hδ hR) α

/-- For `0 < α`, `probExtremeRight (paretoMeasure 1 α)` is strictly positive. -/
theorem paretoOne_probExtremeRight_pos {α : ℝ} (hα : 0 < α) :
    0 < probExtremeRight (paretoMeasure 1 α) :=
  probExtremeRight_paretoMeasure_pos one_pos hα

/-- Exact population inversion identity for `estParetoN` on `paretoMeasure 1 α` (`0 < α`). -/
theorem paretoN_population_eq {α : ℝ} (hα : 0 < α) :
    -Real.log (probExtremeRight (paretoMeasure 1 α)) /
        Real.log (rightOutlierFence (paretoMeasure 1 α)) =
      α := by
  have hR1 : 1 < rightOutlierFence (paretoMeasure 1 α) := one_lt_rightOutlierFence_paretoMeasure hα
  have hR0 : 0 < rightOutlierFence (paretoMeasure 1 α) := zero_lt_one.trans hR1
  have hlogR : Real.log (rightOutlierFence (paretoMeasure 1 α)) ≠ 0 := (Real.log_pos hR1).ne'
  rw [probExtremeRight_paretoMeasure one_pos hα, one_div, Real.inv_rpow hR0.le,
    ← Real.rpow_neg hR0.le, Real.log_rpow hR0]
  field_simp [hlogR]

/-- Exact population inversion identity for `estParetoQ` on `paretoMeasure δ α` (`0 < δ`,
`0 < α`). -/
theorem paretoQ_population_eq {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    Real.log 3 /
        (Real.log (quartile3 (paretoMeasure δ α)) - Real.log (quartile1 (paretoMeasure δ α))) =
      α := by
  have hq1 : quartile1 (paretoMeasure δ α) ≠ 0 := (quartile1_paretoMeasure_pos hδ hα).ne'
  have hq3 : quartile3 (paretoMeasure δ α) ≠ 0 := (quartile3_paretoMeasure_pos hδ hα).ne'
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [← Real.log_div hq3 hq1, quartile_ratio_paretoMeasure hδ hα, Real.log_rpow (by norm_num)]
  field_simp [hlog3, hα.ne']

private lemma quartile1_frechetScaleMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    quartile1 (frechetScaleMeasure α σ) = σ * (Real.log 4) ^ (-1 / α) := by
  rw [quartile1_def, quantile_frechetScaleMeasure hα hσ one_fourth_mem_Ioo_est,
    neg_log_one_fourth_est]

private lemma quartile3_frechetScaleMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    quartile3 (frechetScaleMeasure α σ) = σ * (Real.log (4 / 3)) ^ (-1 / α) := by
  rw [quartile3_def, quantile_frechetScaleMeasure hα hσ three_fourths_mem_Ioo_est,
    neg_log_three_fourths_est]

private lemma quartile1_frechetScaleMeasure_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 < quartile1 (frechetScaleMeasure α σ) := by
  rw [quartile1_frechetScaleMeasure hα hσ]
  exact mul_pos hσ (Real.rpow_pos_of_pos log_four_pos_est _)

private lemma quartile3_frechetScaleMeasure_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 < quartile3 (frechetScaleMeasure α σ) := by
  rw [quartile3_frechetScaleMeasure hα hσ]
  exact mul_pos hσ (Real.rpow_pos_of_pos log_four_thirds_pos_est _)

/-- Exact quartile ratio of the Fréchet law `frechetScaleMeasure α σ`. -/
theorem quartile_ratio_frechetScaleMeasure {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    quartile3 (frechetScaleMeasure α σ) / quartile1 (frechetScaleMeasure α σ) =
      (-Real.log (3 / 4)) ^ (-1 / α) / (-Real.log (1 / 4)) ^ (-1 / α) := by
  rw [quartile3_frechetScaleMeasure hα hσ, quartile1_frechetScaleMeasure hα hσ,
    mul_div_mul_left _ _ hσ.ne', neg_log_one_fourth_est, neg_log_three_fourths_est]

private lemma one_lt_quartile3_le_rightOutlierFence_frechetScaleMeasure {α : ℝ} (hα : 0 < α) :
    1 < quartile3 (frechetScaleMeasure α 1) ∧
      quartile3 (frechetScaleMeasure α 1) ≤ rightOutlierFence (frechetScaleMeasure α 1) := by
  refine ⟨?_, quartile3_le_rightOutlierFence _⟩
  rw [quartile3_frechetScaleMeasure hα one_pos, one_mul,
    show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg log_four_thirds_pos_est.le,
    ← Real.inv_rpow log_four_thirds_pos_est.le]
  have hinv : 1 < (Real.log (4 / 3))⁻¹ :=
    (one_lt_inv₀ log_four_thirds_pos_est).mpr log_four_thirds_lt_one_est
  exact Real.one_lt_rpow hinv (div_pos one_pos hα)

/-- For unit-scale Fréchet (`σ = 1`, `α > 0`), `1 < quartile3 ≤ rightOutlierFence`. -/
theorem frechetOne_one_lt_quartile3_le_rightOutlierFence {α : ℝ} (hα : 0 < α) :
    1 < quartile3 (frechetScaleMeasure α 1) ∧
      quartile3 (frechetScaleMeasure α 1) ≤ rightOutlierFence (frechetScaleMeasure α 1) :=
  one_lt_quartile3_le_rightOutlierFence_frechetScaleMeasure hα

private lemma rightOutlierFence_frechetScaleMeasure_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    0 < rightOutlierFence (frechetScaleMeasure α σ) :=
  (quartile3_frechetScaleMeasure_pos hα hσ).trans_le (quartile3_le_rightOutlierFence _)

private lemma probExtremeRight_frechetScaleMeasure_eq {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    probExtremeRight (frechetScaleMeasure α σ) =
      1 - Real.exp (-(rightOutlierFence (frechetScaleMeasure α σ) / σ) ^ (-α)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  rw [probExtremeRight_eq_one_sub_cdf,
    cdf_frechetScaleMeasure_of_pos hα hσ (rightOutlierFence_frechetScaleMeasure_pos hα hσ)]

private lemma probExtremeRight_frechetScaleMeasure_mem_Ioo {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    probExtremeRight (frechetScaleMeasure α σ) ∈ Set.Ioo 0 1 := by
  rw [probExtremeRight_frechetScaleMeasure_eq hα hσ]
  have harg : 0 < (rightOutlierFence (frechetScaleMeasure α σ) / σ) ^ (-α) :=
    Real.rpow_pos_of_pos (div_pos (rightOutlierFence_frechetScaleMeasure_pos hα hσ) hσ) (-α)
  exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr harg)),
    sub_lt_self 1 (Real.exp_pos _)⟩

/-- For all `α > 0` and `σ > 0`, `probExtremeRight (frechetScaleMeasure α σ) ∈ (0, 1)`. -/
theorem frechetScale_probExtremeRight_mem_Ioo {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    probExtremeRight (frechetScaleMeasure α σ) ∈ Set.Ioo 0 1 :=
  probExtremeRight_frechetScaleMeasure_mem_Ioo hα hσ

/-- Exact population inversion identity for `estFrechetN` on `frechetScaleMeasure α 1` (`0 < α`). -/
theorem frechetN_population_eq {α : ℝ} (hα : 0 < α) :
    -Real.log (-Real.log (1 - probExtremeRight (frechetScaleMeasure α 1))) /
        Real.log (rightOutlierFence (frechetScaleMeasure α 1)) =
      α := by
  obtain ⟨hq3, hrf⟩ := one_lt_quartile3_le_rightOutlierFence_frechetScaleMeasure hα
  have hR1 : 1 < rightOutlierFence (frechetScaleMeasure α 1) := hq3.trans_le hrf
  have hR0 : 0 < rightOutlierFence (frechetScaleMeasure α 1) := zero_lt_one.trans hR1
  have hlogR : Real.log (rightOutlierFence (frechetScaleMeasure α 1)) ≠ 0 := (Real.log_pos hR1).ne'
  rw [probExtremeRight_frechetScaleMeasure_eq hα one_pos, div_one, sub_sub_cancel,
    Real.log_exp, neg_neg, Real.log_rpow hR0]
  field_simp [hlogR]

/-- Exact population inversion identity for `estFrechetQ` on `frechetScaleMeasure α σ` (`0 < α`,
`0 < σ`). -/
theorem frechetQ_population_eq {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (Real.log (Real.log 4) - Real.log (Real.log (4 / 3))) /
        (Real.log (quartile3 (frechetScaleMeasure α σ)) -
          Real.log (quartile1 (frechetScaleMeasure α σ))) =
      α := by
  have hq1 : quartile1 (frechetScaleMeasure α σ) ≠ 0 :=
    (quartile1_frechetScaleMeasure_pos hα hσ).ne'
  have hq3 : quartile3 (frechetScaleMeasure α σ) ≠ 0 :=
    (quartile3_frechetScaleMeasure_pos hα hσ).ne'
  have hnum_pos : 0 < Real.log (Real.log 4) - Real.log (Real.log (4 / 3)) :=
    sub_pos.mpr (Real.log_lt_log log_four_thirds_pos_est log_four_thirds_lt_log_four_est)
  rw [← Real.log_div hq3 hq1, quartile_ratio_frechetScaleMeasure hα hσ,
    neg_log_one_fourth_est, neg_log_three_fourths_est,
    ← Real.div_rpow log_four_thirds_pos_est.le log_four_pos_est.le,
    Real.log_rpow (div_pos log_four_thirds_pos_est log_four_pos_est),
    Real.log_div log_four_thirds_pos_est.ne' log_four_pos_est.ne']
  have hdiff : Real.log (Real.log (4 / 3)) - Real.log (Real.log 4) =
      -(Real.log (Real.log 4) - Real.log (Real.log (4 / 3))) := by ring
  rw [hdiff]
  field_simp [hnum_pos.ne', hα.ne']

private lemma quartile1_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    quartile1 (hillHorrorMeasure α) = Real.log (4 / 3) * (4 / 3) ^ (1 / α) := by
  rw [quartile1_def, quantile_hillHorrorMeasure hα one_fourth_mem_Ioo_est,
    show (1 - 1 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 2; ring

private lemma quartile3_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    quartile3 (hillHorrorMeasure α) = Real.log 4 * 4 ^ (1 / α) := by
  rw [quartile3_def, quantile_hillHorrorMeasure hα three_fourths_mem_Ioo_est,
    show (1 - 3 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 2; ring

private lemma quartile1_hillHorrorMeasure_pos {α : ℝ} (hα : 0 < α) :
    0 < quartile1 (hillHorrorMeasure α) := by
  rw [quartile1_hillHorrorMeasure hα]
  exact mul_pos log_four_thirds_pos_est (Real.rpow_pos_of_pos (by norm_num) _)

private lemma quartile3_hillHorrorMeasure_pos {α : ℝ} (hα : 0 < α) :
    0 < quartile3 (hillHorrorMeasure α) := by
  rw [quartile3_hillHorrorMeasure hα]
  exact mul_pos log_four_pos_est (Real.rpow_pos_of_pos (by norm_num) _)

/-- Exact quartile ratio of the Hill-horror law. -/
theorem quartile_ratio_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    quartile3 (hillHorrorMeasure α) / quartile1 (hillHorrorMeasure α) =
      3 ^ (1 / α) * Real.log 4 / (Real.log 4 - Real.log 3) := by
  rw [quartile3_hillHorrorMeasure hα, quartile1_hillHorrorMeasure hα,
    ← Real.log_div (by norm_num) (by norm_num)]
  have hpow : (4 : ℝ) ^ (1 / α) / (4 / 3 : ℝ) ^ (1 / α) = 3 ^ (1 / α) := by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]; norm_num
  calc
    Real.log 4 * 4 ^ (1 / α) / (Real.log (4 / 3) * (4 / 3) ^ (1 / α))
        = (4 ^ (1 / α) / (4 / 3) ^ (1 / α)) * Real.log 4 / Real.log (4 / 3) := by ring
    _ = 3 ^ (1 / α) * Real.log 4 / Real.log (4 / 3) := by rw [hpow]

private lemma rightOutlierFence_hillHorrorMeasure_pos {α : ℝ} (hα : 0 < α) :
    0 < rightOutlierFence (hillHorrorMeasure α) :=
  (quartile3_hillHorrorMeasure_pos hα).trans_le (quartile3_le_rightOutlierFence _)

/-- For `α > 0`, the upper extreme outlier fence of `hillHorrorMeasure α` is positive. -/
theorem hillHorror_rightOutlierFence_pos {α : ℝ} (hα : 0 < α) :
    0 < rightOutlierFence (hillHorrorMeasure α) :=
  rightOutlierFence_hillHorrorMeasure_pos hα

private lemma hillHorror_probExtremeRight_eq_and_mem {α : ℝ} (hα : 0 < α) :
    probExtremeRight (hillHorrorMeasure α) ∈ Set.Ioo 0 1 ∧
      -Real.log (probExtremeRight (hillHorrorMeasure α)) *
          (probExtremeRight (hillHorrorMeasure α)) ^ (-1 / α) =
        rightOutlierFence (hillHorrorMeasure α) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hinv := cdf_hillHorrorMeasure_eq_one_sub_of_quantile hα
    (rightOutlierFence_hillHorrorMeasure_pos hα)
  have hpeR : probExtremeRight (hillHorrorMeasure α) =
      1 - cdf (hillHorrorMeasure α) (rightOutlierFence (hillHorrorMeasure α)) :=
    probExtremeRight_eq_one_sub_cdf _
  rw [hpeR]
  exact ⟨⟨sub_pos.mpr hinv.1.2, sub_lt_self 1 hinv.1.1⟩, hinv.2⟩

private lemma probExtremeRight_hillHorrorMeasure_mem_Ioo {α : ℝ} (hα : 0 < α) :
    probExtremeRight (hillHorrorMeasure α) ∈ Set.Ioo 0 1 :=
  (hillHorror_probExtremeRight_eq_and_mem hα).1

/-- For `α > 0`, `probExtremeRight (hillHorrorMeasure α)` lies strictly in `(0, 1)`. -/
theorem hillHorror_probExtremeRight_mem_Ioo {α : ℝ} (hα : 0 < α) :
    probExtremeRight (hillHorrorMeasure α) ∈ Set.Ioo 0 1 :=
  probExtremeRight_hillHorrorMeasure_mem_Ioo hα

/-- For `α > 0`, `-Real.log (probExtremeRight (hillHorrorMeasure α))` is strictly less than
`rightOutlierFence (hillHorrorMeasure α)` (and in particular the two are unequal). -/
theorem neg_log_probExtremeRight_lt_rightOutlierFence_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    -Real.log (probExtremeRight (hillHorrorMeasure α)) <
      rightOutlierFence (hillHorrorMeasure α) := by
  obtain ⟨hp, heq⟩ := hillHorror_probExtremeRight_eq_and_mem hα
  have hlog : 0 < -Real.log (probExtremeRight (hillHorrorMeasure α)) :=
    neg_pos.mpr (Real.log_neg hp.1 hp.2)
  have hrpow : 1 < (probExtremeRight (hillHorrorMeasure α)) ^ (-1 / α) := by
    rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg hp.1.le, ← Real.inv_rpow hp.1.le]
    exact Real.one_lt_rpow ((one_lt_inv₀ hp.1).mpr hp.2) (div_pos one_pos hα)
  calc
    -Real.log (probExtremeRight (hillHorrorMeasure α))
        = -Real.log (probExtremeRight (hillHorrorMeasure α)) * 1 := (mul_one _).symm
    _ < -Real.log (probExtremeRight (hillHorrorMeasure α)) *
          (probExtremeRight (hillHorrorMeasure α)) ^ (-1 / α) :=
        mul_lt_mul_of_pos_left hrpow hlog
    _ = rightOutlierFence (hillHorrorMeasure α) := heq

/-- For `α > 0`, `rightOutlierFence (hillHorrorMeasure α) ≠ -Real.log (probExtremeRight _)`. -/
theorem rightOutlierFence_ne_neg_log_probExtremeRight_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    rightOutlierFence (hillHorrorMeasure α) ≠
      -Real.log (probExtremeRight (hillHorrorMeasure α)) :=
  (neg_log_probExtremeRight_lt_rightOutlierFence_hillHorrorMeasure hα).ne'

/-- Exact population inversion identity for `estHillHorrorN` on `hillHorrorMeasure α` (`0 < α`). -/
theorem hillHorrorN_population_eq {α : ℝ} (hα : 0 < α) :
    Real.log (probExtremeRight (hillHorrorMeasure α)) /
        Real.log
          (-Real.log (probExtremeRight (hillHorrorMeasure α)) /
            rightOutlierFence (hillHorrorMeasure α)) =
      α := by
  obtain ⟨hp, heq⟩ := hillHorror_probExtremeRight_eq_and_mem hα
  have hlogp : Real.log (probExtremeRight (hillHorrorMeasure α)) ≠ 0 :=
    (Real.log_neg hp.1 hp.2).ne
  have hneglog : 0 < -Real.log (probExtremeRight (hillHorrorMeasure α)) :=
    neg_pos.mpr (Real.log_neg hp.1 hp.2)
  have hR_pos : 0 < rightOutlierFence (hillHorrorMeasure α) :=
    rightOutlierFence_hillHorrorMeasure_pos hα
  have hdiv_eq :
      -Real.log (probExtremeRight (hillHorrorMeasure α)) /
          rightOutlierFence (hillHorrorMeasure α) =
        (probExtremeRight (hillHorrorMeasure α)) ^ (1 / α) := by
    rw [← heq, div_mul_eq_div_div, div_self hneglog.ne', one_div,
      ← Real.rpow_neg hp.1.le, neg_div, neg_neg]
  rw [hdiv_eq, Real.log_rpow hp.1]
  field_simp [hlogp, hα.ne']

/-- Exact population inversion identity for `estHillHorrorQ` on `hillHorrorMeasure α` (`0 < α`). -/
theorem hillHorrorQ_population_eq {α : ℝ} (hα : 0 < α) :
    Real.log 3 /
        (Real.log (quartile3 (hillHorrorMeasure α)) - Real.log (quartile1 (hillHorrorMeasure α)) +
          Real.log (Real.log (4 / 3)) - Real.log (Real.log 4)) =
      α := by
  have hq1 : quartile1 (hillHorrorMeasure α) ≠ 0 := (quartile1_hillHorrorMeasure_pos hα).ne'
  have hq3 : quartile3 (hillHorrorMeasure α) ≠ 0 := (quartile3_hillHorrorMeasure_pos hα).ne'
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog_sub : Real.log (quartile3 (hillHorrorMeasure α)) -
      Real.log (quartile1 (hillHorrorMeasure α)) +
      Real.log (Real.log (4 / 3)) - Real.log (Real.log 4) =
      (1 / α) * Real.log 3 := by
    rw [← Real.log_div hq3 hq1, quartile_ratio_hillHorrorMeasure hα,
      ← Real.log_div (by norm_num) (by norm_num),
      add_sub_assoc, ← Real.log_div log_four_thirds_pos_est.ne' log_four_pos_est.ne',
      ← Real.log_mul]
    · have hcancel :
          3 ^ (1 / α) * Real.log 4 / Real.log (4 / 3) * (Real.log (4 / 3) / Real.log 4) =
            3 ^ (1 / α) := by
        field_simp [log_four_pos_est.ne', log_four_thirds_pos_est.ne']
      rw [hcancel, Real.log_rpow (by norm_num)]
    · positivity
    · positivity
  rw [hlog_sub]
  field_simp [hlog3, hα.ne']

end PopulationInversionIdentities

/-! ### 4. Order-Statistic Monotonicity and Scale Invariance of Quantile Estimators -/

section ScaleInvariance

private lemma seqOrderStatistic_mono_k (x : ℕ → ℝ) {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    ProbabilityTheory.seqOrderStatistic x n k₁ ≤ ProbabilityTheory.seqOrderStatistic x n k₂ := by
  rw [ProbabilityTheory.seqOrderStatistic_of_mem x ⟨hk₁, hk₁₂.trans hk₂⟩,
    ProbabilityTheory.seqOrderStatistic_of_mem x ⟨hk₁.trans hk₁₂, hk₂⟩]
  simp only [TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort (fun i : Fin n ↦ x i) (Fin.mk_le_mk.mpr (by omega))

private lemma seqOrderStatistic_one_le_empiricalQuantileType6 (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (q : ℝ) :
    ProbabilityTheory.seqOrderStatistic x n 1 ≤ empiricalQuantileType6 x n q := by
  rw [empiricalQuantileType6_def, ite_eq_right (by omega : n ≠ 0)]
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · have hk1 : 1 ≤ ⌊(n + 1 : ℝ) * q⌋₊ := not_lt.mp h1
    have hq0 : 0 ≤ (n + 1 : ℝ) * q := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hk1
      omega
    have ht0 : 0 ≤ (n + 1 : ℝ) * q - ⌊(n + 1 : ℝ) * q⌋₊ := sub_nonneg.mpr (Nat.floor_le hq0)
    have hstat :
        ProbabilityTheory.seqOrderStatistic x n ⌊(n + 1 : ℝ) * q⌋₊ ≤
          ProbabilityTheory.seqOrderStatistic x n (⌊(n + 1 : ℝ) * q⌋₊ + 1) :=
      seqOrderStatistic_mono_k x hk1 (Nat.le_succ _) h2
    have h1k :
        ProbabilityTheory.seqOrderStatistic x n 1 ≤
          ProbabilityTheory.seqOrderStatistic x n ⌊(n + 1 : ℝ) * q⌋₊ :=
      seqOrderStatistic_mono_k x le_rfl hk1 h2.le
    linarith [mul_nonneg ht0 (sub_nonneg.mpr hstat)]
  · exact seqOrderStatistic_mono_k x le_rfl hn le_rfl

private lemma empiricalQuantileType6_le_seqOrderStatistic_n (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ) :
    empiricalQuantileType6 x n p ≤ ProbabilityTheory.seqOrderStatistic x n n := by
  rw [empiricalQuantileType6_def, ite_eq_right (by omega : n ≠ 0)]
  dsimp only
  split_ifs with h1 h2
  · exact seqOrderStatistic_mono_k x le_rfl hn le_rfl
  · have hk1 : 1 ≤ ⌊(n + 1 : ℝ) * p⌋₊ := not_lt.mp h1
    have ht1 : (n + 1 : ℝ) * p - ⌊(n + 1 : ℝ) * p⌋₊ ≤ 1 := by
      linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * p)]
    have hstat :
        ProbabilityTheory.seqOrderStatistic x n ⌊(n + 1 : ℝ) * p⌋₊ ≤
          ProbabilityTheory.seqOrderStatistic x n (⌊(n + 1 : ℝ) * p⌋₊ + 1) :=
      seqOrderStatistic_mono_k x hk1 (Nat.le_succ _) h2
    have hkn :
        ProbabilityTheory.seqOrderStatistic x n (⌊(n + 1 : ℝ) * p⌋₊ + 1) ≤
          ProbabilityTheory.seqOrderStatistic x n n :=
      seqOrderStatistic_mono_k x (Nat.succ_pos _) h2 le_rfl
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hstat) ht1]
  · exact le_rfl

private lemma empiricalQuantileType6_mono (x : ℕ → ℝ) (n : ℕ) {p q : ℝ} (hpq : p ≤ q) :
    empiricalQuantileType6 x n p ≤ empiricalQuantileType6 x n q := by
  by_cases hn0 : n = 0
  · simp [empiricalQuantileType6_def, hn0]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  by_cases hk₁_lt : ⌊(n + 1 : ℝ) * p⌋₊ < 1
  · rw [empiricalQuantileType6_def, ite_eq_right hn0]
    dsimp only
    rw [ite_eq_left hk₁_lt]
    exact seqOrderStatistic_one_le_empiricalQuantileType6 x hn q
  by_cases hk₂_ge : n ≤ ⌊(n + 1 : ℝ) * q⌋₊
  · rw [empiricalQuantileType6_def (p := q), ite_eq_right hn0]
    dsimp only
    rw [ite_eq_right (by omega : ¬ ⌊(n + 1 : ℝ) * q⌋₊ < 1), ite_eq_right (not_lt.mpr hk₂_ge)]
    exact empiricalQuantileType6_le_seqOrderStatistic_n x hn p
  rw [empiricalQuantileType6_def, empiricalQuantileType6_def,
    ite_eq_right hn0, ite_eq_right hn0]
  dsimp only
  set k₁ := ⌊(n + 1 : ℝ) * p⌋₊
  set k₂ := ⌊(n + 1 : ℝ) * q⌋₊
  have hk₁_ge1 : 1 ≤ k₁ := not_lt.mp hk₁_lt
  have hk₂_lt : k₂ < n := not_le.mp hk₂_ge
  have hk₁₂ : k₁ ≤ k₂ := Nat.floor_mono (mul_le_mul_of_nonneg_left hpq hn1_pos.le)
  have hk₁_lt_n : k₁ < n := hk₁₂.trans_lt hk₂_lt
  have hk₂_ge1 : 1 ≤ k₂ := hk₁_ge1.trans hk₁₂
  have hnp_nonneg : 0 ≤ (n + 1 : ℝ) * p := by
    by_contra! hneg
    have : k₁ = 0 := Nat.floor_of_nonpos hneg.le
    omega
  have hnq_nonneg : 0 ≤ (n + 1 : ℝ) * q :=
    hnp_nonneg.trans (mul_le_mul_of_nonneg_left hpq hn1_pos.le)
  have ht₁_le_one : (n + 1 : ℝ) * p - k₁ ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((n + 1 : ℝ) * p)]
  have ht₂_nonneg : 0 ≤ (n + 1 : ℝ) * q - k₂ := sub_nonneg.mpr (Nat.floor_le hnq_nonneg)
  rw [ite_eq_right (not_lt.mpr hk₁_ge1), ite_eq_right (not_lt.mpr hk₂_ge1),
    ite_eq_left hk₁_lt_n, ite_eq_left hk₂_lt]
  have hstat₁ :
      ProbabilityTheory.seqOrderStatistic x n k₁ ≤
        ProbabilityTheory.seqOrderStatistic x n (k₁ + 1) :=
    seqOrderStatistic_mono_k x hk₁_ge1 (Nat.le_succ k₁) hk₁_lt_n
  have hdiff₁ :
      0 ≤ ProbabilityTheory.seqOrderStatistic x n (k₁ + 1) -
        ProbabilityTheory.seqOrderStatistic x n k₁ := sub_nonneg.mpr hstat₁
  by_cases heq : k₁ = k₂
  · rw [← heq]
    have hsub : (n + 1 : ℝ) * p - k₁ ≤ (n + 1 : ℝ) * q - k₁ := by
      linarith [mul_le_mul_of_nonneg_left hpq hn1_pos.le]
    linarith [mul_le_mul_of_nonneg_right hsub hdiff₁]
  · have hleft_le :
        ProbabilityTheory.seqOrderStatistic x n k₁ +
            ((n + 1 : ℝ) * p - k₁) *
              (ProbabilityTheory.seqOrderStatistic x n (k₁ + 1) -
                ProbabilityTheory.seqOrderStatistic x n k₁) ≤
          ProbabilityTheory.seqOrderStatistic x n (k₁ + 1) := by
      linarith [mul_le_of_le_one_left hdiff₁ ht₁_le_one]
    have hmid :
        ProbabilityTheory.seqOrderStatistic x n (k₁ + 1) ≤
          ProbabilityTheory.seqOrderStatistic x n k₂ :=
      seqOrderStatistic_mono_k x (Nat.succ_pos _) (by omega) hk₂_lt.le
    have hstat₂ :
        ProbabilityTheory.seqOrderStatistic x n k₂ ≤
          ProbabilityTheory.seqOrderStatistic x n (k₂ + 1) :=
      seqOrderStatistic_mono_k x hk₂_ge1 (Nat.le_succ k₂) hk₂_lt
    have hright_ge :
        ProbabilityTheory.seqOrderStatistic x n k₂ ≤
          ProbabilityTheory.seqOrderStatistic x n k₂ +
            ((n + 1 : ℝ) * q - k₂) *
              (ProbabilityTheory.seqOrderStatistic x n (k₂ + 1) -
                ProbabilityTheory.seqOrderStatistic x n k₂) := by
      linarith [mul_nonneg ht₂_nonneg (sub_nonneg.mpr hstat₂)]
    exact hleft_le.trans (hmid.trans hright_ge)

/-- For every sample size `n`, the empirical first quartile never exceeds the empirical third
quartile. -/
theorem empQuartile1_le_empQuartile3 (x : ℕ → ℝ) (n : ℕ) :
    empQuartile1 x n ≤ empQuartile3 x n :=
  empiricalQuantileType6_mono x n (by norm_num)

private lemma log_empQ3_sub_log_empQ1_map_const_mul (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 0 < c) (hq1 : 0 < empQuartile1 x n) :
    Real.log (empQuartile3 (fun i ↦ c * x i) n) - Real.log (empQuartile1 (fun i ↦ c * x i) n) =
      Real.log (empQuartile3 x n) - Real.log (empQuartile1 x n) := by
  have hq3 : 0 < empQuartile3 x n := hq1.trans_le (empQuartile1_le_empQuartile3 x n)
  have h1 : empQuartile1 (fun i ↦ c * x i) n = c * empQuartile1 x n := by
    simpa only [zero_add] using empQuartile1_map_affine_pos x hn 0 hc.le
  have h3 : empQuartile3 (fun i ↦ c * x i) n = c * empQuartile3 x n := by
    simpa only [zero_add] using empQuartile3_map_affine_pos x hn 0 hc.le
  rw [h3, h1, Real.log_mul hc.ne' hq3.ne', Real.log_mul hc.ne' hq1.ne']
  ring

/-- Positive scale invariance of `estParetoQ` for `n ≥ 1` and `0 < empQuartile1 x n`. -/
theorem estParetoQ_map_const_mul (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hq1 : 0 < empQuartile1 x n) :
    estParetoQ (fun i ↦ c * x i) n = estParetoQ x n := by
  rw [estParetoQ_def, estParetoQ_def, log_empQ3_sub_log_empQ1_map_const_mul x hn hc hq1]

/-- Positive scale invariance of `estFrechetQ` for `n ≥ 1` and `0 < empQuartile1 x n`. -/
theorem estFrechetQ_map_const_mul (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hq1 : 0 < empQuartile1 x n) :
    estFrechetQ (fun i ↦ c * x i) n = estFrechetQ x n := by
  rw [estFrechetQ_def, estFrechetQ_def, log_empQ3_sub_log_empQ1_map_const_mul x hn hc hq1]

/-- Positive scale invariance of `estHillHorrorQ` for `n ≥ 1` and `0 < empQuartile1 x n`. -/
theorem estHillHorrorQ_map_const_mul (x : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (hq1 : 0 < empQuartile1 x n) :
    estHillHorrorQ (fun i ↦ c * x i) n = estHillHorrorQ x n := by
  rw [estHillHorrorQ_def, estHillHorrorQ_def, log_empQ3_sub_log_empQ1_map_const_mul x hn hc hq1]

end ScaleInvariance

/-! ### 5. Almost-Sure Strong Consistency of the Six Estimators -/

section StrongConsistency

/-- Strong consistency of `estParetoN` for pairwise independent observations distributed as
`paretoMeasure 1 α` (`0 < α`). -/
theorem tendsto_estParetoN_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = paretoMeasure 1 α)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estParetoN (fun i ↦ X i ω) n) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure one_pos hα
  have hc1 := continuousAt_quantile_paretoMeasure one_pos hα one_fourth_mem_Ioo_est
  have hc3 := continuousAt_quantile_paretoMeasure one_pos hα three_fourths_mem_Ioo_est
  have hcdf := (continuous_cdf_paretoMeasure one_pos hα).continuousAt
    (x := rightOutlierFence (paretoMeasure 1 α))
  filter_upwards [tendsto_empProbExtremeRight_ae hX hmap hindep hc1 hc3 hcdf,
    tendsto_empRightFence_ae hX hmap hindep hc1 hc3] with ω hp hrf
  have hp_pos : 0 < probExtremeRight (paretoMeasure 1 α) :=
    probExtremeRight_paretoMeasure_pos one_pos hα
  have hrf_gt1 : 1 < rightOutlierFence (paretoMeasure 1 α) :=
    one_lt_rightOutlierFence_paretoMeasure hα
  have hrf_pos : 0 < rightOutlierFence (paretoMeasure 1 α) := zero_lt_one.trans hrf_gt1
  have hnum : Tendsto (fun n ↦ -Real.log (empProbExtremeRight (fun i ↦ X i ω) n)) atTop
      (𝓝 (-Real.log (probExtremeRight (paretoMeasure 1 α)))) :=
    ((Real.continuousAt_log hp_pos.ne').tendsto.comp hp).neg
  have hden : Tendsto (fun n ↦ Real.log (empRightFence (fun i ↦ X i ω) n)) atTop
      (𝓝 (Real.log (rightOutlierFence (paretoMeasure 1 α)))) :=
    (Real.continuousAt_log hrf_pos.ne').tendsto.comp hrf
  have hlim := hnum.div hden (Real.log_pos hrf_gt1).ne'
  rwa [paretoN_population_eq hα] at hlim

/-- Strong consistency of `estParetoQ` for pairwise independent observations distributed as
`paretoMeasure δ α` (`0 < δ`, `0 < α`). -/
theorem tendsto_estParetoQ_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = paretoMeasure δ α)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estParetoQ (fun i ↦ X i ω) n) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  have hc1 := continuousAt_quantile_paretoMeasure hδ hα one_fourth_mem_Ioo_est
  have hc3 := continuousAt_quantile_paretoMeasure hδ hα three_fourths_mem_Ioo_est
  filter_upwards [tendsto_empQuartile1_ae hX hmap hindep hc1,
    tendsto_empQuartile3_ae hX hmap hindep hc3] with ω h1 h3
  have hq1 : 0 < quartile1 (paretoMeasure δ α) := quartile1_paretoMeasure_pos hδ hα
  have hq3 : 0 < quartile3 (paretoMeasure δ α) := quartile3_paretoMeasure_pos hδ hα
  have hlog_sub_ne :
      Real.log (quartile3 (paretoMeasure δ α)) - Real.log (quartile1 (paretoMeasure δ α)) ≠ 0 := by
    intro h0
    have hpop := paretoQ_population_eq hδ hα
    rw [h0, div_zero] at hpop
    exact hα.ne hpop
  have hden : Tendsto
      (fun n ↦ Real.log (empQuartile3 (fun i ↦ X i ω) n) -
        Real.log (empQuartile1 (fun i ↦ X i ω) n)) atTop
      (𝓝 (Real.log (quartile3 (paretoMeasure δ α)) -
        Real.log (quartile1 (paretoMeasure δ α)))) :=
    ((Real.continuousAt_log hq3.ne').tendsto.comp h3).sub
      ((Real.continuousAt_log hq1.ne').tendsto.comp h1)
  have hlim := (tendsto_const_nhds (x := Real.log 3)).div hden hlog_sub_ne
  rwa [paretoQ_population_eq hδ hα] at hlim

/-- Strong consistency of `estFrechetN` for pairwise independent observations distributed as
`frechetScaleMeasure α 1` (`0 < α`). -/
theorem tendsto_estFrechetN_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = frechetScaleMeasure α 1)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estFrechetN (fun i ↦ X i ω) n) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  have hc1 := continuousAt_quantile_frechetScaleMeasure hα one_pos one_fourth_mem_Ioo_est
  have hc3 := continuousAt_quantile_frechetScaleMeasure hα one_pos three_fourths_mem_Ioo_est
  have hcdf := (continuous_cdf_frechetScaleMeasure hα one_pos).continuousAt
    (x := rightOutlierFence (frechetScaleMeasure α 1))
  filter_upwards [tendsto_empProbExtremeRight_ae hX hmap hindep hc1 hc3 hcdf,
    tendsto_empRightFence_ae hX hmap hindep hc1 hc3] with ω hp hrf
  have hp_mem := probExtremeRight_frechetScaleMeasure_mem_Ioo hα one_pos
  have h1mp_pos : 0 < 1 - probExtremeRight (frechetScaleMeasure α 1) := sub_pos.mpr hp_mem.2
  have hneglog_pos : 0 < -Real.log (1 - probExtremeRight (frechetScaleMeasure α 1)) :=
    neg_pos.mpr (Real.log_neg h1mp_pos (sub_lt_self 1 hp_mem.1))
  obtain ⟨hq3, hq3_rf⟩ := one_lt_quartile3_le_rightOutlierFence_frechetScaleMeasure hα
  have hrf_gt1 : 1 < rightOutlierFence (frechetScaleMeasure α 1) := hq3.trans_le hq3_rf
  have hrf_pos : 0 < rightOutlierFence (frechetScaleMeasure α 1) := zero_lt_one.trans hrf_gt1
  have h1mp : Tendsto (fun n ↦ 1 - empProbExtremeRight (fun i ↦ X i ω) n) atTop
      (𝓝 (1 - probExtremeRight (frechetScaleMeasure α 1))) :=
    tendsto_const_nhds.sub hp
  have hinner : Tendsto (fun n ↦ -Real.log (1 - empProbExtremeRight (fun i ↦ X i ω) n)) atTop
      (𝓝 (-Real.log (1 - probExtremeRight (frechetScaleMeasure α 1)))) :=
    ((Real.continuousAt_log h1mp_pos.ne').tendsto.comp h1mp).neg
  have hnum : Tendsto
      (fun n ↦ -Real.log (-Real.log (1 - empProbExtremeRight (fun i ↦ X i ω) n))) atTop
      (𝓝 (-Real.log (-Real.log (1 - probExtremeRight (frechetScaleMeasure α 1))))) :=
    ((Real.continuousAt_log hneglog_pos.ne').tendsto.comp hinner).neg
  have hden : Tendsto (fun n ↦ Real.log (empRightFence (fun i ↦ X i ω) n)) atTop
      (𝓝 (Real.log (rightOutlierFence (frechetScaleMeasure α 1)))) :=
    (Real.continuousAt_log hrf_pos.ne').tendsto.comp hrf
  have hlim := hnum.div hden (Real.log_pos hrf_gt1).ne'
  rwa [frechetN_population_eq hα] at hlim

/-- Strong consistency of `estFrechetQ` for pairwise independent observations distributed as
`frechetScaleMeasure α σ` (`0 < α`, `0 < σ`). -/
theorem tendsto_estFrechetQ_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = frechetScaleMeasure α σ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estFrechetQ (fun i ↦ X i ω) n) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hc1 := continuousAt_quantile_frechetScaleMeasure hα hσ one_fourth_mem_Ioo_est
  have hc3 := continuousAt_quantile_frechetScaleMeasure hα hσ three_fourths_mem_Ioo_est
  filter_upwards [tendsto_empQuartile1_ae hX hmap hindep hc1,
    tendsto_empQuartile3_ae hX hmap hindep hc3] with ω h1 h3
  have hq1 : 0 < quartile1 (frechetScaleMeasure α σ) := quartile1_frechetScaleMeasure_pos hα hσ
  have hq3 : 0 < quartile3 (frechetScaleMeasure α σ) := quartile3_frechetScaleMeasure_pos hα hσ
  have hlog_sub_ne :
      Real.log (quartile3 (frechetScaleMeasure α σ)) -
        Real.log (quartile1 (frechetScaleMeasure α σ)) ≠ 0 := by
    intro h0
    have hpop := frechetQ_population_eq hα hσ
    rw [h0, div_zero] at hpop
    exact hα.ne hpop
  have hden : Tendsto
      (fun n ↦ Real.log (empQuartile3 (fun i ↦ X i ω) n) -
        Real.log (empQuartile1 (fun i ↦ X i ω) n)) atTop
      (𝓝 (Real.log (quartile3 (frechetScaleMeasure α σ)) -
        Real.log (quartile1 (frechetScaleMeasure α σ)))) :=
    ((Real.continuousAt_log hq3.ne').tendsto.comp h3).sub
      ((Real.continuousAt_log hq1.ne').tendsto.comp h1)
  have hlim :=
    (tendsto_const_nhds (x := Real.log (Real.log 4) - Real.log (Real.log (4 / 3)))).div hden
      hlog_sub_ne
  rwa [frechetQ_population_eq hα hσ] at hlim

/-- Strong consistency of `estHillHorrorN` for pairwise independent observations distributed as
`hillHorrorMeasure α` (`0 < α`). -/
theorem tendsto_estHillHorrorN_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = hillHorrorMeasure α)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estHillHorrorN (fun i ↦ X i ω) n) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hc1 := continuousAt_quantile_hillHorrorMeasure hα one_fourth_mem_Ioo_est
  have hc3 := continuousAt_quantile_hillHorrorMeasure hα three_fourths_mem_Ioo_est
  have hcdf := (continuous_cdf_hillHorrorMeasure hα).continuousAt
    (x := rightOutlierFence (hillHorrorMeasure α))
  filter_upwards [tendsto_empProbExtremeRight_ae hX hmap hindep hc1 hc3 hcdf,
    tendsto_empRightFence_ae hX hmap hindep hc1 hc3] with ω hp hrf
  have hp_mem := probExtremeRight_hillHorrorMeasure_mem_Ioo hα
  have hneglog_pos : 0 < -Real.log (probExtremeRight (hillHorrorMeasure α)) :=
    neg_pos.mpr (Real.log_neg hp_mem.1 hp_mem.2)
  have hR_pos : 0 < rightOutlierFence (hillHorrorMeasure α) :=
    rightOutlierFence_hillHorrorMeasure_pos hα
  have hratio_pos :
      0 < -Real.log (probExtremeRight (hillHorrorMeasure α)) /
        rightOutlierFence (hillHorrorMeasure α) := div_pos hneglog_pos hR_pos
  have hden_ne :
      Real.log
          (-Real.log (probExtremeRight (hillHorrorMeasure α)) /
            rightOutlierFence (hillHorrorMeasure α)) ≠ 0 := by
    intro h0
    have hpop := hillHorrorN_population_eq hα
    rw [h0, div_zero] at hpop
    exact hα.ne hpop
  have hnum : Tendsto (fun n ↦ Real.log (empProbExtremeRight (fun i ↦ X i ω) n)) atTop
      (𝓝 (Real.log (probExtremeRight (hillHorrorMeasure α)))) :=
    (Real.continuousAt_log hp_mem.1.ne').tendsto.comp hp
  have hinner_div :
      Tendsto
          (fun n ↦
            -Real.log (empProbExtremeRight (fun i ↦ X i ω) n) /
              empRightFence (fun i ↦ X i ω) n)
          atTop
          (𝓝 (-Real.log (probExtremeRight (hillHorrorMeasure α)) /
            rightOutlierFence (hillHorrorMeasure α))) :=
    hnum.neg.div hrf hR_pos.ne'
  have hden :
      Tendsto
          (fun n ↦
            Real.log
              (-Real.log (empProbExtremeRight (fun i ↦ X i ω) n) /
                empRightFence (fun i ↦ X i ω) n))
          atTop
          (𝓝 (Real.log
            (-Real.log (probExtremeRight (hillHorrorMeasure α)) /
              rightOutlierFence (hillHorrorMeasure α)))) :=
    (Real.continuousAt_log hratio_pos.ne').tendsto.comp hinner_div
  have hlim := hnum.div hden hden_ne
  rwa [hillHorrorN_population_eq hα] at hlim

/-- Strong consistency of `estHillHorrorQ` for pairwise independent observations distributed as
`hillHorrorMeasure α` (`0 < α`). -/
theorem tendsto_estHillHorrorQ_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = hillHorrorMeasure α)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ estHillHorrorQ (fun i ↦ X i ω) n) atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hc1 := continuousAt_quantile_hillHorrorMeasure hα one_fourth_mem_Ioo_est
  have hc3 := continuousAt_quantile_hillHorrorMeasure hα three_fourths_mem_Ioo_est
  filter_upwards [tendsto_empQuartile1_ae hX hmap hindep hc1,
    tendsto_empQuartile3_ae hX hmap hindep hc3] with ω h1 h3
  have hq1 : 0 < quartile1 (hillHorrorMeasure α) := quartile1_hillHorrorMeasure_pos hα
  have hq3 : 0 < quartile3 (hillHorrorMeasure α) := quartile3_hillHorrorMeasure_pos hα
  have hden_ne :
      Real.log (quartile3 (hillHorrorMeasure α)) - Real.log (quartile1 (hillHorrorMeasure α)) +
          Real.log (Real.log (4 / 3)) - Real.log (Real.log 4) ≠ 0 := by
    intro h0
    have hpop := hillHorrorQ_population_eq hα
    rw [h0, div_zero] at hpop
    exact hα.ne hpop
  have hden : Tendsto
      (fun n ↦ Real.log (empQuartile3 (fun i ↦ X i ω) n) -
        Real.log (empQuartile1 (fun i ↦ X i ω) n) +
        Real.log (Real.log (4 / 3)) - Real.log (Real.log 4)) atTop
      (𝓝 (Real.log (quartile3 (hillHorrorMeasure α)) -
        Real.log (quartile1 (hillHorrorMeasure α)) +
        Real.log (Real.log (4 / 3)) - Real.log (Real.log 4))) :=
    ((((Real.continuousAt_log hq3.ne').tendsto.comp h3).sub
      ((Real.continuousAt_log hq1.ne').tendsto.comp h1)).add tendsto_const_nhds).sub
      tendsto_const_nhds
  have hlim := (tendsto_const_nhds (x := Real.log 3)).div hden hden_ne
  rwa [hillHorrorQ_population_eq hα] at hlim

end StrongConsistency

/-! ### 6. Fréchet Fence Quantile Level (Counterexample and Repair) -/

section ErratumFrechetFenceQuantile

/-- For all `α > 0` and `σ > 0`, the right extreme outlier probability of
`frechetScaleMeasure α σ` is strictly less than `1 / 4` (and hence `< 1 / 2`), while the CDF at
the upper outlier fence exceeds `3 / 4`. -/
theorem probExtremeRight_frechetScaleMeasure_lt_one_fourth {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    probExtremeRight (frechetScaleMeasure α σ) < 1 / 4 ∧
      3 / 4 < cdf (frechetScaleMeasure α σ) (rightOutlierFence (frechetScaleMeasure α σ)) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hq1_lt_q3 :
      quartile1 (frechetScaleMeasure α σ) < quartile3 (frechetScaleMeasure α σ) := by
    rw [quartile1_frechetScaleMeasure hα hσ, quartile3_frechetScaleMeasure hα hσ]
    refine mul_lt_mul_of_pos_left ?_ hσ
    exact Real.rpow_lt_rpow_of_neg log_four_thirds_pos_est log_four_thirds_lt_log_four_est
      (div_neg_of_neg_of_pos (by norm_num) hα)
  have hq3_lt_rf :
      quartile3 (frechetScaleMeasure α σ) < rightOutlierFence (frechetScaleMeasure α σ) := by
    rw [rightOutlierFence_def, iqr_def]
    linarith
  have hcdf_q3 : cdf (frechetScaleMeasure α σ) (quartile3 (frechetScaleMeasure α σ)) = 3 / 4 :=
    Measure.cdf_quantile _ (continuous_cdf_frechetScaleMeasure hα hσ) (by norm_num) (by norm_num)
  have hcdf_lt :
      3 / 4 < cdf (frechetScaleMeasure α σ) (rightOutlierFence (frechetScaleMeasure α σ)) := by
    rw [← hcdf_q3]
    refine strictMonoOn_cdf_frechetScaleMeasure hα hσ ?_ ?_ hq3_lt_rf
    · exact (quartile3_frechetScaleMeasure_pos hα hσ).le
    · exact (rightOutlierFence_frechetScaleMeasure_pos hα hσ).le
  rw [probExtremeRight_eq_one_sub_cdf]
  exact ⟨by linarith, hcdf_lt⟩

/-- For all `α > 0` and `σ > 0`, evaluating the Fréchet quantile function at
`probExtremeRight (frechetScaleMeasure α σ)` gives a value strictly smaller than
`rightOutlierFence (frechetScaleMeasure α σ)`. -/
theorem quantile_probExtremeRight_lt_rightOutlierFence_frechetScaleMeasure {α σ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) :
    (frechetScaleMeasure α σ).quantile (probExtremeRight (frechetScaleMeasure α σ)) <
      rightOutlierFence (frechetScaleMeasure α σ) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hp_mem := probExtremeRight_frechetScaleMeasure_mem_Ioo hα hσ
  have hp_lt := (probExtremeRight_frechetScaleMeasure_lt_one_fourth hα hσ).1
  have hq_lt_q3 :
      (frechetScaleMeasure α σ).quantile (probExtremeRight (frechetScaleMeasure α σ)) <
        quartile3 (frechetScaleMeasure α σ) := by
    rw [quartile3_def]
    exact Measure.strictMonoOn_quantile_of_noAtoms (frechetScaleMeasure α σ)
      hp_mem three_fourths_mem_Ioo_est (hp_lt.trans (by norm_num))
  exact hq_lt_q3.trans_le (quartile3_le_rightOutlierFence _)

/-- Counterexample on `frechetScaleMeasure 1 1`: the quantile at `probExtremeRight` does not
equal `rightOutlierFence`. -/
theorem erratum_frechet_quantile_probExtremeRight_ne_rightOutlierFence :
    (frechetScaleMeasure 1 1).quantile (probExtremeRight (frechetScaleMeasure 1 1)) ≠
      rightOutlierFence (frechetScaleMeasure 1 1) :=
  (quantile_probExtremeRight_lt_rightOutlierFence_frechetScaleMeasure one_pos one_pos).ne

/-- Repaired quantile identity for the Fréchet upper extreme outlier fence: for all `α > 0` and
`σ > 0`, `quantile (1 - probExtremeRight) = rightOutlierFence`. -/
theorem quantile_one_sub_probExtremeRight_frechetScaleMeasure {α σ : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) :
    (frechetScaleMeasure α σ).quantile (1 - probExtremeRight (frechetScaleMeasure α σ)) =
      rightOutlierFence (frechetScaleMeasure α σ) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α σ) :=
    isProbabilityMeasure_frechetScaleMeasure hα hσ
  have hmono : StrictMonoOn (cdf (frechetScaleMeasure α σ))
      (cdf (frechetScaleMeasure α σ) ⁻¹' Set.Ioo 0 1) :=
    (strictMonoOn_cdf_frechetScaleMeasure hα hσ).mono fun y hy ↦ by
      by_contra hny
      rw [mem_Ici, not_le] at hny
      rw [mem_preimage, cdf_frechetScaleMeasure_of_nonpos hα hσ hny.le] at hy
      exact lt_irrefl 0 hy.1
  have hcdf_eq : 1 - probExtremeRight (frechetScaleMeasure α σ) =
      cdf (frechetScaleMeasure α σ) (rightOutlierFence (frechetScaleMeasure α σ)) := by
    rw [probExtremeRight_eq_one_sub_cdf, sub_sub_cancel]
  have hp_mem := probExtremeRight_frechetScaleMeasure_mem_Ioo hα hσ
  have hcdf_mem :
      cdf (frechetScaleMeasure α σ) (rightOutlierFence (frechetScaleMeasure α σ)) ∈
        Set.Ioo 0 1 := by
    rw [← hcdf_eq]
    exact ⟨sub_pos.mpr hp_mem.2, sub_lt_self 1 hp_mem.1⟩
  rw [hcdf_eq]
  exact Measure.quantile_cdf (frechetScaleMeasure α σ) hmono hcdf_mem

end ErratumFrechetFenceQuantile

/-! ### 7. Sample Quantiles at Discontinuity Points (Counterexample) -/

section ErratumSampleQuantile

private def counterexampleRank (n : ℕ) : ℕ :=
  min n (n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊)

/-- The median (`1 / 2`-quantile) of `bernoulliMeasure (1 : ℝ) 0 (1 / 2)` equals `0`. -/
theorem quantile_bernoulliHalf_eq_zero :
    (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩).quantile (1 / 2) = 0 := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let B := bernoulliMeasure (1 : ℝ) 0 p₀
  have hset : {x : ℝ | (1 / 2 : ℝ) ≤ cdf B x} = Ici 0 := by
    ext x
    rw [mem_ofPred_eq, mem_Ici, cdf_eq_real]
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

private lemma half_sub_le_cast_div_two (n : ℕ) : (n : ℝ) / 2 - 1 / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
  have hle : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  linarith

private lemma counterexampleRank_ge_half (n : ℕ) : n / 2 ≤ counterexampleRank n :=
  le_min (Nat.div_le_self n 2) (Nat.le_add_right _ _)

private lemma counterexampleRank_eq_of_ge {n : ℕ} (hn : 257 ≤ n) :
    counterexampleRank n = n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ := by
  have hn_real : (256 : ℝ) < n := by exact_mod_cast (by omega : 256 < n)
  have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
    rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 4,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrpow4 : (4 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
    nth_rw 1 [← h256]
    exact Real.rpow_lt_rpow (by norm_num) hn_real (by norm_num : (0 : ℝ) < 1 / 4)
  have hrpow34_pos : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hmul : 4 * (n : ℝ) ^ (3 / 4 : ℝ) < n := by
    calc
      4 * (n : ℝ) ^ (3 / 4 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) :=
        mul_lt_mul_of_pos_right hrpow4 hrpow34_pos
      _ = n := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < n),
          show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  have hfloor : (⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) < (n : ℝ) / 4 :=
    (Nat.floor_le hrpow34_pos.le).trans_lt (by linarith)
  have hdiv2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have hlt_nat : n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ < n := by
    exact_mod_cast (show ((n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) < n by push_cast; linarith)
  exact min_eq_right hlt_nat.le

private lemma tendsto_counterexampleRank_atTop : Tendsto counterexampleRank atTop atTop :=
  tendsto_atTop_mono counterexampleRank_ge_half
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)

private lemma tendsto_counterexampleRank_div :
    Tendsto (fun n ↦ (counterexampleRank n : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 : ℝ) / (2 * n)) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / n)) atTop (𝓝 (1 / 2 * 0)) :=
      tendsto_const_nhds.mul hinv_n
    rw [mul_zero] at h0
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ)).sub h0).congr fun n ↦ by ring
  have hhi : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (n : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
      have hraw := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop
      refine hraw.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring]
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hk_ge : (n : ℝ) / 2 - 1 / 2 ≤ (counterexampleRank n : ℝ) :=
      (half_sub_le_cast_div_two n).trans (by exact_mod_cast counterexampleRank_ge_half n)
    refine le_trans ?_ (div_le_div_of_nonneg_right hk_ge hn_pos.le)
    field_simp [hn_pos.ne']; ring_nf; exact le_rfl
  · filter_upwards [eventually_ge_atTop 257] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [counterexampleRank_eq_of_ge hn]
    have hdiv2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    have hfl : (⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hsum : ((n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (n : ℝ) / 2 + (n : ℝ) ^ (3 / 4 : ℝ) := by push_cast; linarith
    refine (div_le_div_of_nonneg_right hsum hn_pos.le).trans_eq ?_
    have hpow : (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one n, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    rw [add_div, show (n : ℝ) / 2 / n = 1 / 2 by field_simp [hn_pos.ne'], hpow]

private lemma seqOrderStatistic_eq_one_iff_of_zero_or_one {s : ℕ → ℝ}
    (hs : ∀ i, s i = 0 ∨ s i = 1) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ProbabilityTheory.seqOrderStatistic s n k = 1 ↔
      ∑ i ∈ Finset.range n, (1 / 2 - s i) < (k : ℝ) - (n : ℝ) / 2 := by
  classical
  have hmem_set : ProbabilityTheory.seqOrderStatistic s n k = 0 ∨
      ProbabilityTheory.seqOrderStatistic s n k = 1 := by
    rw [ProbabilityTheory.seqOrderStatistic_of_mem s ⟨hk1, hkn⟩, TauCeti.orderStatistic_def]
    exact hs _
  have hnot_le_zero :
      ProbabilityTheory.seqOrderStatistic s n k = 1 ↔
        ¬ ProbabilityTheory.seqOrderStatistic s n k ≤ 0 := by
    rcases hmem_set with h | h <;> simp [h]
  rw [hnot_le_zero, ProbabilityTheory.seqOrderStatistic_of_mem s ⟨hk1, hkn⟩,
    TauCeti.orderStatistic_le_iff]
  have hcard_eq :
      ((Finset.univ.filter fun i : Fin n ↦ s i ≤ 0).card : ℝ) =
        (n : ℝ) - ∑ i ∈ Finset.range n, s i := by
    have hpt : ∀ i : Fin n, (if s i ≤ 0 then (1 : ℝ) else 0) = 1 - s i := fun i ↦ by
      rcases hs i with h | h <;> simp [h]
    have hsum : (∑ i : Fin n, (if s i ≤ 0 then (1 : ℝ) else 0)) =
        (n : ℝ) - ∑ i ∈ Finset.range n, s i := by
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, Fin.sum_univ_eq_sum_range]
    simpa only [Finset.sum_boole] using hsum
  have hk_lt_iff : k - 1 < (Finset.univ.filter fun i : Fin n ↦ s i ≤ 0).card ↔
      k ≤ (Finset.univ.filter fun i : Fin n ↦ s i ≤ 0).card := by omega
  rw [hk_lt_iff, ← @Nat.cast_le ℝ, hcard_eq, not_le]
  have hsum_Y : ∑ i ∈ Finset.range n, (1 / 2 - s i) =
      (n : ℝ) / 2 - ∑ i ∈ Finset.range n, s i := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hsum_Y]
  constructor <;> intro h <;> linarith

/-- Almost-sure convergence of `seqOrderStatistic` at rank `counterexampleRank n` to `1` for i.i.d.
symmetric Bernoulli random variables on `{0, 1}`. -/
theorem eventually_seqOrderStatistic_bernoulliHalf_eq_one_ae :
    let B : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ B)
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ProbabilityTheory.seqOrderStatistic (fun i ↦ ω i) n
        (min n (n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊)) = 1 := by
  intro B μ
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
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ 1 / 2 - ω i
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hX_indep : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ B) (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hY_indep : iIndepFun Y μ :=
    hX_indep.comp (fun _ x ↦ 1 / 2 - x) (fun _ ↦ measurable_const.sub measurable_id)
  have hY_int : ∀ i, μ[Y i] = 0 := fun i ↦ by
    have hmap : μ.map (fun ω : ℕ → ℝ ↦ ω i) = B := Measure.infinitePi_map_eval _ i
    change ∫ ω, (1 / 2 - ω i) ∂μ = 0
    rw [← integral_map (measurable_pi_apply i).aemeasurable (by fun_prop), hmap,
      integral_bernoulliMeasure]
    norm_num
  have hY_subG : ∀ i,
      HasSubgaussianMGF (Y i) ((‖(1 / 2 : ℝ) - (-1 / 2)‖₊ / 2) ^ 2) μ := fun i ↦ by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hY_meas i).aemeasurable ?_ (hY_int i)
    filter_upwards [hae_coord i] with ω hω
    rcases hω with h0 | h1
    · simp only [Y, h0, sub_zero, mem_Icc]; constructor <;> norm_num
    · simp only [Y, h1, mem_Icc]; constructor <;> norm_num
  let ε : ℕ → ℝ := fun n ↦ (counterexampleRank n : ℝ) - (n : ℝ) / 2
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω | ε n ≤ ∑ i ∈ Finset.range n, Y i ω}
  have hprob_bound : ∀ n : ℕ, 257 ≤ n → μ.real (E n) ≤ 384 / (n : ℝ) ^ 2 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn256 : (256 : ℝ) ≤ n := by exact_mod_cast (by omega : 256 ≤ n)
    have h64 : (64 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have h256_34 : (256 : ℝ) ^ (3 / 4 : ℝ) = 64 := by
        rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      nth_rw 1 [← h256_34]
      exact Real.rpow_le_rpow (by norm_num) hn256 (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hhalf := half_sub_le_cast_div_two n
    have hfl_gt : (n : ℝ) ^ (3 / 4 : ℝ) - 1 < (⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ (3 / 4 : ℝ))]
    have hε_lb : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ ε n := by
      dsimp only [ε]; rw [counterexampleRank_eq_of_ge hn]; push_cast; linarith
    have hε_nonneg : 0 ≤ ε n := le_trans (by positivity) hε_lb
    have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep (n := n)
      (fun i _ ↦ hY_subG i) hε_nonneg
    have hnn_coe : (((‖(1 / 2 : ℝ) - (-1 / 2)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      push_cast; norm_num
    rw [hnn_coe] at hhoeff
    have hsq_lb : (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (ε n) ^ 2 := by
      have hsq : ((1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤ (ε n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε_lb 2
      have hrpow_sq : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith [show ((1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 =
        (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) by rw [mul_pow, hrpow_sq]; ring]
    have hexp_arg : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) ≤
        (ε n) ^ 2 / (2 * (n : ℝ) * (1 / 4 : ℝ)) := by
      rw [show 2 * (n : ℝ) * (1 / 4 : ℝ) = (n : ℝ) / 2 by ring]
      have hrpow_div : (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one n, ← Real.rpow_add hn_pos]; congr 1; norm_num
      calc
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
            = ((1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) / ((n : ℝ) / 2) := by
              rw [div_div_eq_mul_div, ← hrpow_div]; ring
        _ ≤ (ε n) ^ 2 / ((n : ℝ) / 2) := div_le_div_of_nonneg_right hsq_lb (by positivity)
    have hexp_le :
        Real.exp (-(ε n) ^ 2 / (2 * (n : ℝ) * (1 / 4 : ℝ))) ≤
          Real.exp (-((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
      rw [Real.exp_le_exp, neg_div]; linarith
    have hpoly : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) ≤
        Real.exp ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) :=
      Real.pow_div_factorial_le_exp (x := (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) (by positivity) 4
    have hy4 : ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
      have hr4 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hn_pos.le,
          show (1 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [mul_pow, hr4]; norm_num
    rw [hy4, show (Nat.factorial 4 : ℝ) = 24 by norm_num] at hpoly
    have hinv_exp :
        Real.exp (-((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) ≤ 384 / (n : ℝ) ^ 2 := by
      rw [Real.exp_neg]
      refine (inv_anti₀ (by positivity : 0 < ((1 / 16 : ℝ) * (n : ℝ) ^ 2) / 24) hpoly).trans_eq ?_
      field_simp [hn_pos.ne']; norm_num
    exact hhoeff.trans (hexp_le.trans hinv_exp)
  have hsum_real : Summable (fun n ↦ μ.real (E n)) := by
    rw [← summable_nat_add_iff 257]
    have hdom_all : Summable (fun n : ℕ ↦ (384 : ℝ) * ((n : ℝ) ^ 2)⁻¹) :=
      Summable.mul_left 384 (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    have hdom : Summable (fun n : ℕ ↦ (384 : ℝ) * (((n + 257 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 257).mpr hdom_all
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hdom
    simpa only [div_eq_mul_inv] using hprob_bound (n + 257) (by omega)
  have hsum_enn : (∑' n, μ (E n)) ≠ ∞ := by
    have hcongr : (fun n ↦ μ (E n)) = fun n ↦ ENNReal.ofReal (μ.real (E n)) := by
      ext n; exact (ENNReal.ofReal_toReal (measure_ne_top μ (E n))).symm
    rw [hcongr]
    exact hsum_real.tsum_ofReal_ne_top
  filter_upwards [hae_all, MeasureTheory.ae_eventually_notMem hsum_enn] with ω hω_bin hω_not
  filter_upwards [eventually_ge_atTop 257, hω_not] with n hn hnotE
  have hk1 : 1 ≤ counterexampleRank n := (by omega : 1 ≤ n / 2).trans (counterexampleRank_ge_half n)
  have hlt_sum : ∑ i ∈ Finset.range n, (1 / 2 - ω i) <
      (counterexampleRank n : ℝ) - (n : ℝ) / 2 := by
    by_contra! hge; exact hnotE hge
  exact (seqOrderStatistic_eq_one_iff_of_zero_or_one hω_bin hk1 (min_le_left _ _)).mpr hlt_sum

/-- Counterexample refuting unqualified strong consistency of sample quantiles: for i.i.d.
`bernoulliMeasure 1 0 (1 / 2)` observations with `k n = min n (n / 2 + ⌊n ^ (3 / 4)⌋₊)`, we
have `k n → ∞`, `k n / n → 1 / 2`, `(bernoulliMeasure 1 0 (1 / 2)).quantile (1 / 2) = 0`, and
yet `seqOrderStatistic` converges a.s. to `1 ≠ 0`. -/
theorem erratum_sampleQuantile_counterexample :
    let B : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ B)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let k : ℕ → ℕ := fun n ↦ min n (n / 2 + ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊)
    (∀ i, Measurable (X i)) ∧
      (∀ i, μ.map (X i) = B) ∧
      iIndepFun X μ ∧
      Tendsto k atTop atTop ∧
      Tendsto (fun n ↦ (k n : ℝ) / n) atTop (𝓝 (1 / 2)) ∧
      B.quantile (1 / 2) = 0 ∧
      ¬ (∀ᵐ ω ∂μ, Tendsto (fun n ↦ ProbabilityTheory.seqOrderStatistic (fun i ↦ X i ω) n (k n))
        atTop (𝓝 (B.quantile (1 / 2)))) := by
  intro B μ X k
  refine ⟨fun i ↦ measurable_pi_apply i, fun i ↦ Measure.infinitePi_map_eval _ i, ?_,
    tendsto_counterexampleRank_atTop, tendsto_counterexampleRank_div,
    quantile_bernoulliHalf_eq_zero, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ B) (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ measurable_id)
  · intro htend
    have hboth := eventually_seqOrderStatistic_bernoulliHalf_eq_one_ae.and htend
    obtain ⟨ω, h1, h0⟩ := hboth.exists
    rw [quantile_bernoulliHalf_eq_zero] at h0
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      h0.congr' (h1.mono fun n hn ↦ hn)
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim1 tendsto_const_nhds
    exact zero_ne_one h01

end ErratumSampleQuantile

end Papers.arxiv_1807_04751
