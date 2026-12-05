module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yunyi Zhang, Jiazheng Liu, Zexin Pan, and Dimitris N. Politis,
"$L_p$ and almost sure convergence of estimation on heavy tail index under random censoring",
arXiv:1808.08320v1, https://arxiv.org/abs/1808.08320.
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1808_08320.Defs

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Density

/-!
# Log-Gamma Distribution, Second-Order Slow Variation, and Censored Product Model

Formalization of the heavy-tailed log-gamma probability distribution on $[1, \infty)$, its upper
tail decomposition into a Pareto power and a slowly varying factor, verification of second-order
logarithmic derivative decay (`ConditionA2` with $\kappa = 1$) and Karamata slow variation, and
the canonical Kolmogorov infinite-product model realizing independent right-censored log-gamma
sequences and simulation parameter regimes.

## Main declarations

- `Papers.arxiv_1808_08320.logGammaConst`, `Papers.arxiv_1808_08320.logGammaPDFReal`,
  `Papers.arxiv_1808_08320.integral_logGammaPDFReal_eq_one`,
  `Papers.arxiv_1808_08320.logGammaMeasure`,
  `Papers.arxiv_1808_08320.isProbabilityMeasure_logGammaMeasure`: normalization constant
  $\alpha^\beta / \Gamma(\beta)$, real density $f(x) = C_f x^{-\alpha - 1} (\log x)^{\beta - 1}
  \mathbf{1}_{[1, \infty)}(x)$, unit-mass identity, and probability measure on $\mathbb{R}$.
- `Papers.arxiv_1808_08320.logGammaSlowVarying`,
  `Papers.arxiv_1808_08320.survivalFun_logGammaMeasure_eq`: slowly varying upper-tail factor
  $L(x) = C_f x^\alpha \int_x^\infty y^{-\alpha - 1} (\log y)^{\beta - 1}\,\mathrm{d}y$ and exact
  Pareto-type survival factorization $S(x) = L(x) x^{-\alpha}$ for $x \ge 1$.
- `Papers.arxiv_1808_08320.hasDerivAt_logGammaSlowVarying`,
  `Papers.arxiv_1808_08320.abs_mul_deriv_div_logGammaSlowVarying_le`,
  `Papers.arxiv_1808_08320.conditionA2_logGammaSlowVarying`,
  `Papers.arxiv_1808_08320.isSlowlyVarying_logGammaSlowVarying`: derivative formula, logarithmic
  bound $|x L'(x) / L(x)| \le |\beta - 1| / \log x$ for $x > 1$, and `ConditionA2` with
  $\kappa = 1$.
- `Papers.arxiv_1808_08320.logGammaCensoredMeasure`,
  `Papers.arxiv_1808_08320.logGammaDataSeq`, `Papers.arxiv_1808_08320.logGammaCensorSeq`,
  `Papers.arxiv_1808_08320.assumptionA1_logGammaCensoredMeasure`,
  `Papers.arxiv_1808_08320.assumptionA2_logGammaCensoredMeasure`,
  `Papers.arxiv_1808_08320.table2_case1_assumptions`: infinite-product probability space for
  i.i.d. right-censored log-gamma sequences satisfying `AssumptionA1`–`AssumptionA3` and
  `ConditionSTA3`.

## Source correspondence

Corresponds to Section 4 of `Draft_2_Tail_Index.tex` (`arXiv:1808.08320v1`):
- Eq. (62): `logGammaConst`, `logGammaPDFReal`, `integral_logGammaPDFReal_eq_one`,
  `logGammaMeasure`, `isProbabilityMeasure_logGammaMeasure`, `logGammaSlowVarying`,
  `survivalFun_logGammaMeasure_eq`.
- Theorem 7 (verification of condition A2 for the log-gamma distribution):
  `hasDerivAt_logGammaSlowVarying`, `abs_mul_deriv_div_logGammaSlowVarying`,
  `abs_mul_deriv_div_logGammaSlowVarying_le`, `conditionA2_logGammaSlowVarying`,
  `isSlowlyVarying_logGammaSlowVarying`.
- Table 2: `logGammaCensoredMeasure`, `logGammaDataSeq`, `logGammaCensorSeq`,
  `isProbabilityMeasure_logGammaCensoredMeasure`, `assumptionA1_logGammaCensoredMeasure`,
  `assumptionA2_logGammaCensoredMeasure`, `table2_case1_assumptions`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_1808_08320

/-! ### 1. Log-gamma density, probability measure, and upper-tail factorization -/

section LogGammaDistribution

/-- Normalization constant $C_f = \alpha^\beta / \Gamma(\beta)$ of the log-gamma density on
$[1, \infty)$. -/
noncomputable def logGammaConst (α β : ℝ) : ℝ := α ^ β / Real.Gamma β

/-- Definitional expansion of `logGammaConst`. -/
theorem logGammaConst_def (α β : ℝ) : logGammaConst α β = α ^ β / Real.Gamma β := by rfl

/-- When `0 < α` and `0 < β`, `logGammaConst α β` is strictly positive. -/
theorem logGammaConst_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < logGammaConst α β := by
  rw [logGammaConst_def]
  exact div_pos (Real.rpow_pos_of_pos hα β) (Real.Gamma_pos_of_pos hβ)

/-- Real-valued probability density function
$f(x) = (\alpha^\beta / \Gamma(\beta)) x^{-\alpha - 1} (\log x)^{\beta - 1}
\mathbf{1}_{[1, \infty)}(x)$ of the log-gamma distribution with parameters $\alpha$ and $\beta$. -/
noncomputable def logGammaPDFReal (α β x : ℝ) : ℝ :=
  if 1 ≤ x then logGammaConst α β * x ^ (-α - 1) * Real.log x ^ (β - 1) else 0

/-- Definitional expansion of `logGammaPDFReal`. -/
theorem logGammaPDFReal_def (α β x : ℝ) :
    logGammaPDFReal α β x =
      if 1 ≤ x then logGammaConst α β * x ^ (-α - 1) * Real.log x ^ (β - 1) else 0 := by rfl

/-- Evaluation of `logGammaPDFReal α β x` on `[1, ∞)`. -/
theorem logGammaPDFReal_of_one_le {α β x : ℝ} (hx : 1 ≤ x) :
    logGammaPDFReal α β x = logGammaConst α β * x ^ (-α - 1) * Real.log x ^ (β - 1) := by
  rw [logGammaPDFReal_def, ite_eq_left hx]

/-- Evaluation of `logGammaPDFReal α β x` on `(-∞, 1)`. -/
theorem logGammaPDFReal_of_lt_one {α β x : ℝ} (hx : x < 1) : logGammaPDFReal α β x = 0 := by
  rw [logGammaPDFReal_def, ite_eq_right (not_le.mpr hx)]

/-- On `(1, ∞)`, `logGammaPDFReal α β x` is strictly positive for `0 < α` and `0 < β`. -/
theorem logGammaPDFReal_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 1 < x) :
    0 < logGammaPDFReal α β x := by
  rw [logGammaPDFReal_of_one_le hx.le]
  exact mul_pos (mul_pos (logGammaConst_pos hα hβ)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _))
    (Real.rpow_pos_of_pos (Real.log_pos hx) _)

/-- For `0 < α` and `0 < β`, `logGammaPDFReal α β` is everywhere nonnegative on `ℝ`. -/
theorem logGammaPDFReal_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ logGammaPDFReal α β x := by
  by_cases hx : 1 ≤ x
  · rw [logGammaPDFReal_of_one_le hx]
    exact mul_nonneg (mul_nonneg (logGammaConst_pos hα hβ).le
      (Real.rpow_nonneg (zero_le_one.trans hx) _))
      (Real.rpow_nonneg (Real.log_nonneg hx) _)
  · rw [logGammaPDFReal_of_lt_one (lt_of_not_ge hx)]

/-- Borel measurability of `logGammaPDFReal α β`. -/
@[fun_prop]
theorem measurable_logGammaPDFReal (α β : ℝ) : Measurable (logGammaPDFReal α β) := by
  unfold logGammaPDFReal
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact ((measurable_id.pow_const (-α - 1)).const_mul _).mul
    (Real.measurable_log.pow_const (β - 1))

private lemma exp_mul_rpow_exp_mul_log {α p u : ℝ} :
    Real.exp u * ((Real.exp u) ^ (-α - 1) * Real.log (Real.exp u) ^ p) =
      u ^ p * Real.exp (-(α * u)) := by
  rw [← Real.exp_mul, Real.log_exp, ← mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  ring

/-- For `0 < α` and `0 < β`, `logGammaPDFReal α β` integrates to `1` over `ℝ`. -/
theorem integral_logGammaPDFReal_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, logGammaPDFReal α β x = 1 := by
  have hcompl : ∀ x ∉ Set.Ici (1 : ℝ), logGammaPDFReal α β x = 0 := fun x hx ↦
    logGammaPDFReal_of_lt_one (lt_of_not_ge hx)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ x in Set.Ioi (1 : ℝ), logGammaPDFReal α β x =
      ∫ x in Set.Ioi (Real.exp 0),
        logGammaConst α β * (x ^ (-α - 1) * Real.log x ^ (β - 1)) := by
    rw [Real.exp_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    rw [logGammaPDFReal_of_one_le hx.le, mul_assoc]
  rw [hcongr,
    ← integral_comp_exp_Ioi (fun x ↦ logGammaConst α β * (x ^ (-α - 1) * Real.log x ^ (β - 1))) 0]
  have hsub : ∫ u in Set.Ioi (0 : ℝ), Real.exp u •
        (logGammaConst α β * ((Real.exp u) ^ (-α - 1) * Real.log (Real.exp u) ^ (β - 1))) =
      ∫ u in Set.Ioi (0 : ℝ), logGammaConst α β * (u ^ (β - 1) * Real.exp (-(α * u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [smul_eq_mul]
    rw [← mul_left_comm, exp_mul_rpow_exp_mul_log]
  rw [hsub, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hβ hα, logGammaConst_def,
    Real.div_rpow zero_le_one hα.le, Real.one_rpow]
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hαβ : α ^ β ≠ 0 := (Real.rpow_pos_of_pos hα β).ne'
  field_simp [hΓ, hαβ]

/-- For `0 < α` and `0 < β`, `logGammaPDFReal α β` is Lebesgue integrable on `ℝ`. -/
theorem integrable_logGammaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (logGammaPDFReal α β) volume := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_logGammaPDFReal_eq_one hα hβ]
  exact one_ne_zero

/-- The log-gamma measure on $\mathbb{R}$ with density `logGammaPDFReal α β` with respect to
Lebesgue measure. -/
noncomputable def logGammaMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (logGammaPDFReal α β x))

/-- Definitional expansion of `logGammaMeasure`. -/
theorem logGammaMeasure_def (α β : ℝ) :
    logGammaMeasure α β = volume.withDensity (fun x ↦ ENNReal.ofReal (logGammaPDFReal α β x)) := by
  rfl

/-- For `0 < α` and `0 < β`, `logGammaMeasure α β` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_logGammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (logGammaMeasure α β) := by
  refine ⟨?_⟩
  rw [logGammaMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_logGammaPDFReal hα hβ)
      (ae_of_all _ (logGammaPDFReal_nonneg hα hβ)),
    integral_logGammaPDFReal_eq_one hα hβ, ENNReal.ofReal_one]

/-- Slowly varying upper-tail factor
$L(x) = (\alpha^\beta / \Gamma(\beta)) x^\alpha \int_x^\infty y^{-\alpha - 1}
(\log y)^{\beta - 1}\,\mathrm{d}y$ of the log-gamma distribution. -/
noncomputable def logGammaSlowVarying (α β x : ℝ) : ℝ :=
  logGammaConst α β * x ^ α * ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)

/-- Definitional expansion of `logGammaSlowVarying`. -/
theorem logGammaSlowVarying_def (α β x : ℝ) :
    logGammaSlowVarying α β x =
      logGammaConst α β * x ^ α * ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1) := by
  rfl

/-- Exact Pareto-type survival factorization
`survivalFun (logGammaMeasure α β) x = logGammaSlowVarying α β x * x ^ (-α)` for `x ≥ 1` when
`0 < α` and `0 < β`. -/
theorem survivalFun_logGammaMeasure_eq {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 1 ≤ x) :
    survivalFun (logGammaMeasure α β) x = logGammaSlowVarying α β x * x ^ (-α) := by
  let instProb : IsProbabilityMeasure (logGammaMeasure α β) :=
    isProbabilityMeasure_logGammaMeasure hα hβ
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rw [survivalFun_eq_measureReal_Ioi, logGammaMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_ae (ae_of_all _ (logGammaPDFReal_nonneg hα hβ)))
      measurableSet_Ioi (integrable_logGammaPDFReal hα hβ).integrableOn.aemeasurable]
  have hcongr : ∫ y in Set.Ioi x, logGammaPDFReal α β y =
      ∫ y in Set.Ioi x, logGammaConst α β * (y ^ (-α - 1) * Real.log y ^ (β - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : x < y) ↦ ?_
    rw [logGammaPDFReal_of_one_le (hx.trans hy.le), mul_assoc]
  rw [hcongr, integral_const_mul, logGammaSlowVarying_def]
  have hpow : x ^ α * x ^ (-α) = 1 := by
    rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
  calc logGammaConst α β * ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)
      = logGammaConst α β * (x ^ α * x ^ (-α)) *
          ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1) := by rw [hpow, mul_one]
    _ = logGammaConst α β * x ^ α *
          (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) * x ^ (-α) := by ring

end LogGammaDistribution

/-! ### 2. Second-order slow variation (`ConditionA2`) of the log-gamma upper tail -/

section SecondOrderSlowVariation

private lemma integrableOn_rpow_mul_log_rpow_Ioi {α : ℝ} (hα : 0 < α) (p : ℝ) {x : ℝ}
    (hx : 1 < x) :
    IntegrableOn (fun y ↦ y ^ (-α - 1) * Real.log y ^ p) (Set.Ioi x) volume := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hu₀ : 0 < Real.log x := Real.log_pos hx
  rw [← Real.exp_log hx_pos,
    ← integrableOn_comp_exp_Ioi (fun y ↦ y ^ (-α - 1) * Real.log y ^ p) (Real.log x)]
  have hcongr : IntegrableOn (fun u ↦ u ^ p * Real.exp (-(α * u))) (Set.Ioi (Real.log x)) volume ↔
      IntegrableOn (fun u ↦ Real.exp u • ((Real.exp u) ^ (-α - 1) * Real.log (Real.exp u) ^ p))
        (Set.Ioi (Real.log x)) volume := by
    refine integrableOn_congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [smul_eq_mul]
    exact exp_mul_rpow_exp_mul_log.symm
  rw [← hcongr]
  rcases lt_or_ge (-1) p with hp | hp
  · have hint0 : IntegrableOn (fun u ↦ u ^ ((p + 1) - 1) * Real.exp (-(α * u))) (Set.Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hα
    simp only [add_sub_cancel_right] at hint0
    exact hint0.mono_set (Set.Ioi_subset_Ioi hu₀.le)
  · have hp_nonpos : p ≤ 0 := by linarith
    have hdom : IntegrableOn (fun u ↦ Real.log x ^ p * Real.exp (-α * u))
        (Set.Ioi (Real.log x)) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) (Real.log x)).const_mul _
    refine hdom.mono'
      (((measurable_id.pow_const p).mul
        (Real.measurable_exp.comp (measurable_id.const_mul α).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : Real.log x < u)
    have hu_pos : 0 < u := hu₀.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le p)
      (Real.exp_pos _).le), neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hu₀ hu.le hp_nonpos)
      (Real.exp_pos _).le

private lemma setIntegral_rpow_mul_log_rpow_Ioi_pos {α : ℝ} (hα : 0 < α) (p : ℝ) {x : ℝ}
    (hx : 1 < x) :
    0 < ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ p := by
  let f : ℝ → ℝ := fun y ↦ y ^ (-α - 1) * Real.log y ^ p
  have hf_pos : ∀ y ∈ Set.Ioi x, 0 < f y := fun y hy ↦ by
    have hy1 : 1 < y := hx.trans hy
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hy1) _)
      (Real.rpow_pos_of_pos (Real.log_pos hy1) _)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (hf_pos y hy).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_rpow_mul_log_rpow_Ioi hα p hx)]
  have hsupp : Function.support f ∩ Set.Ioi x = Set.Ioi x :=
    Set.inter_eq_right.mpr fun y hy ↦ (hf_pos y hy).ne'
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- For `0 < α`, `0 < β`, and `1 < x`, `logGammaSlowVarying α β x` is strictly positive. -/
theorem logGammaSlowVarying_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 1 < x) :
    0 < logGammaSlowVarying α β x := by
  rw [logGammaSlowVarying_def]
  exact mul_pos (mul_pos (logGammaConst_pos hα hβ)
    (Real.rpow_pos_of_pos (zero_lt_one.trans hx) α))
    (setIntegral_rpow_mul_log_rpow_Ioi_pos hα (β - 1) hx)

private lemma hasDerivAt_setIntegral_Ioi_rpow_mul_log_rpow {α : ℝ} (hα : 0 < α) (p : ℝ) {x : ℝ}
    (hx : 1 < x) :
    HasDerivAt (fun u ↦ ∫ y in Set.Ioi u, y ^ (-α - 1) * Real.log y ^ p)
      (-(x ^ (-α - 1) * Real.log x ^ p)) x := by
  let h : ℝ → ℝ := fun y ↦ y ^ (-α - 1) * Real.log y ^ p
  let a : ℝ := (1 + x) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith
  have hax : a < x := by dsimp only [a]; linarith
  have ha_int : IntegrableOn h (Set.Ioi a) volume :=
    integrableOn_rpow_mul_log_rpow_Ioi hα p ha1
  have hint_ivl : IntervalIntegrable h volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr
      (ha_int.mono_set Set.Ioc_subset_Ioi_self)
  have hmeas : StronglyMeasurableAtFilter h (𝓝 x) :=
    ((measurable_id.pow_const (-α - 1)).mul
      (Real.measurable_log.pow_const p)).stronglyMeasurable.stronglyMeasurableAtFilter
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hcont : ContinuousAt h x :=
    (continuousAt_id.rpow_const (Or.inl hx_pos.ne')).mul
      ((Real.continuousAt_log hx_pos.ne').rpow_const (Or.inl (Real.log_pos hx).ne'))
  have hftc : HasDerivAt (fun u ↦ (∫ y in Set.Ioi a, h y) - ∫ y in a..u, h y) (-h x) x :=
    (intervalIntegral.integral_hasDerivAt_right hint_ivl hmeas hcont).const_sub _
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hax] with u (hu : a < u)
  have hu_int : IntegrableOn h (Set.Ioi u) volume :=
    integrableOn_rpow_mul_log_rpow_Ioi hα p (ha1.trans hu)
  linarith [intervalIntegral.integral_interval_add_Ioi ha_int hu_int]

private lemma mul_setIntegral_rpow_mul_log_rpow_Ioi {α : ℝ} (hα : 0 < α) (β : ℝ) {x : ℝ}
    (hx : 1 < x) :
    α * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) =
      x ^ (-α) * Real.log x ^ (β - 1) +
        (β - 1) * ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 2) := by
  let F : ℝ → ℝ := fun y ↦ -(1 / α) * (y ^ (-α) * Real.log y ^ (β - 1))
  let f₁ : ℝ → ℝ := fun y ↦ y ^ (-α - 1) * Real.log y ^ (β - 1)
  let f₂ : ℝ → ℝ := fun y ↦ y ^ (-α - 1) * Real.log y ^ (β - 2)
  have hderiv : ∀ y ∈ Set.Ici x, HasDerivAt F (f₁ y - ((β - 1) / α) * f₂ y) y := fun y hy ↦ by
    have hy1 : 1 < y := hx.trans_le hy
    have hy_pos : 0 < y := zero_lt_one.trans hy1
    have hd1 : HasDerivAt (fun w : ℝ ↦ w ^ (-α)) ((-α) * y ^ (-α - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
    have hd_log : HasDerivAt (fun w : ℝ ↦ Real.log w ^ (β - 1))
        (((β - 1) * Real.log y ^ (β - 1 - 1)) * y⁻¹) y :=
      (Real.hasDerivAt_rpow_const (Or.inl (Real.log_pos hy1).ne')).comp y
        (Real.hasDerivAt_log hy_pos.ne')
    have hd_prod := (hd1.mul hd_log).const_mul (-(1 / α))
    refine hd_prod.congr_deriv ?_
    have hy_pow : y ^ (-α) * y⁻¹ = y ^ (-α - 1) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hy_pos]
      rfl
    have hβ_sub : β - 1 - 1 = β - 2 := by ring
    rw [hβ_sub]
    dsimp only [f₁, f₂]
    calc -(1 / α) * (-α * y ^ (-α - 1) * Real.log y ^ (β - 1) +
            y ^ (-α) * ((β - 1) * Real.log y ^ (β - 2) * y⁻¹))
        = -(1 / α) * (-α) * (y ^ (-α - 1) * Real.log y ^ (β - 1)) -
            ((β - 1) / α) * ((y ^ (-α) * y⁻¹) * Real.log y ^ (β - 2)) := by ring
      _ = y ^ (-α - 1) * Real.log y ^ (β - 1) -
            ((β - 1) / α) * (y ^ (-α - 1) * Real.log y ^ (β - 2)) := by
          rw [hy_pow]
          have hcancel : -(1 / α) * (-α) = 1 := by field_simp [hα.ne']
          rw [hcancel, one_mul]
  have hf₁_int : IntegrableOn f₁ (Set.Ioi x) volume :=
    integrableOn_rpow_mul_log_rpow_Ioi hα (β - 1) hx
  have hf₂_int : IntegrableOn f₂ (Set.Ioi x) volume :=
    integrableOn_rpow_mul_log_rpow_Ioi hα (β - 2) hx
  have hlim0 : Tendsto (fun y : ℝ ↦ y ^ (-α) * Real.log y ^ (β - 1)) atTop (𝓝 0) :=
    (Asymptotics.isSlowlyVarying_log.rpow_const (β - 1)).tendsto_rpow_neg_mul_nhds_zero
      (Real.measurable_log.pow_const (β - 1)) hα
  have hlimF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, mul_zero] using hlim0.const_mul (-(1 / α))
  have h_ibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (hf₁_int.sub (hf₂_int.const_mul ((β - 1) / α))) hlimF
  rw [integral_sub hf₁_int (hf₂_int.const_mul ((β - 1) / α)), integral_const_mul] at h_ibp
  dsimp only [F] at h_ibp
  have hα_ne : α ≠ 0 := hα.ne'
  have hmul := congr_arg (α * ·) h_ibp
  dsimp only [f₁, f₂] at hmul
  have hleft : α * ((∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) -
        (β - 1) / α * ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 2)) =
      α * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) -
        (β - 1) * ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 2) := by
    field_simp [hα_ne]
  have hright : α * (0 - -(1 / α) * (x ^ (-α) * Real.log x ^ (β - 1))) =
      x ^ (-α) * Real.log x ^ (β - 1) := by
    field_simp [hα_ne]; ring
  rw [hleft, hright] at hmul
  linarith

/-- Explicit derivative of `logGammaSlowVarying α β` at `x > 1` for `0 < α`. -/
theorem hasDerivAt_logGammaSlowVarying {α β x : ℝ} (hα : 0 < α) (hx : 1 < x) :
    HasDerivAt (logGammaSlowVarying α β)
      (logGammaConst α β *
        (α * x ^ (α - 1) * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) -
          x ^ (-1 : ℝ) * Real.log x ^ (β - 1))) x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
  have hd_int := hasDerivAt_setIntegral_Ioi_rpow_mul_log_rpow hα (β - 1) hx
  have hd_mul := (hd_pow.mul hd_int).const_mul (logGammaConst α β)
  have heq : logGammaSlowVarying α β = fun u ↦ logGammaConst α β *
      (u ^ α * ∫ y in Set.Ioi u, y ^ (-α - 1) * Real.log y ^ (β - 1)) := by
    ext u; rw [logGammaSlowVarying_def, mul_assoc]
  rw [heq]
  refine hd_mul.congr_deriv ?_
  have hx_cancel : x ^ α * x ^ (-α - 1) = x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx_pos]
    congr 1; ring
  calc logGammaConst α β *
        (α * x ^ (α - 1) * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) +
          x ^ α * -(x ^ (-α - 1) * Real.log x ^ (β - 1)))
      = logGammaConst α β *
          (α * x ^ (α - 1) * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) -
            (x ^ α * x ^ (-α - 1)) * Real.log x ^ (β - 1)) := by ring
    _ = logGammaConst α β *
          (α * x ^ (α - 1) * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)) -
            x ^ (-1 : ℝ) * Real.log x ^ (β - 1)) := by rw [hx_cancel]

/-- Exact ratio representation of
`|x * deriv (logGammaSlowVarying α β) x / logGammaSlowVarying α β x|` for `x > 1`, `0 < α`, and
`0 < β`. -/
theorem abs_mul_deriv_div_logGammaSlowVarying {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 1 < x) :
    |x * deriv (logGammaSlowVarying α β) x / logGammaSlowVarying α β x| =
      |β - 1| * (∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 2)) /
        ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1) := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hC_pos : 0 < logGammaConst α β := logGammaConst_pos hα hβ
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx_pos α
  let I₁ : ℝ := ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)
  let I₂ : ℝ := ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 2)
  have hI₁_pos : 0 < I₁ := setIntegral_rpow_mul_log_rpow_Ioi_pos hα (β - 1) hx
  have hI₂_pos : 0 < I₂ := setIntegral_rpow_mul_log_rpow_Ioi_pos hα (β - 2) hx
  rw [(hasDerivAt_logGammaSlowVarying hα hx).deriv, logGammaSlowVarying_def]
  change |x * (logGammaConst α β * (α * x ^ (α - 1) * I₁ - x ^ (-1 : ℝ) * Real.log x ^ (β - 1))) /
      (logGammaConst α β * x ^ α * I₁)| = |β - 1| * I₂ / I₁
  have hx1 : x * x ^ (α - 1) = x ^ α := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx_pos]
    congr 1; ring
  have hx2 : x * x ^ (-1 : ℝ) = 1 := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
  have hx3 : x ^ α * x ^ (-α) = 1 := by
    rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
  have hnum : x * (logGammaConst α β *
        (α * x ^ (α - 1) * I₁ - x ^ (-1 : ℝ) * Real.log x ^ (β - 1))) =
      logGammaConst α β * x ^ α * (α * I₁ - x ^ (-α) * Real.log x ^ (β - 1)) := by
    calc x * (logGammaConst α β *
            (α * x ^ (α - 1) * I₁ - x ^ (-1 : ℝ) * Real.log x ^ (β - 1)))
        = logGammaConst α β * (α * (x * x ^ (α - 1)) * I₁ -
            (x * x ^ (-1 : ℝ)) * (x ^ α * x ^ (-α)) * Real.log x ^ (β - 1)) := by
          rw [hx3, mul_one]; ring
      _ = logGammaConst α β * x ^ α * (α * I₁ - x ^ (-α) * Real.log x ^ (β - 1)) := by
          rw [hx1, hx2]; ring
  have hibp : α * I₁ - x ^ (-α) * Real.log x ^ (β - 1) = (β - 1) * I₂ := by
    linarith [mul_setIntegral_rpow_mul_log_rpow_Ioi hα β hx]
  rw [hnum, hibp, mul_div_mul_left _ _ (mul_pos hC_pos hxα_pos).ne', abs_div, abs_mul,
    abs_of_pos hI₂_pos, abs_of_pos hI₁_pos]

/-- Explicit logarithmic decay bound
`|x * deriv (logGammaSlowVarying α β) x / logGammaSlowVarying α β x| ≤ |β - 1| / Real.log x`
for every `x > 1` when `0 < α` and `0 < β`. -/
theorem abs_mul_deriv_div_logGammaSlowVarying_le {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : 1 < x) :
    |x * deriv (logGammaSlowVarying α β) x / logGammaSlowVarying α β x| ≤
      |β - 1| / Real.log x := by
  rw [abs_mul_deriv_div_logGammaSlowVarying hα hβ hx]
  let I₁ : ℝ := ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 1)
  let I₂ : ℝ := ∫ y in Set.Ioi x, y ^ (-α - 1) * Real.log y ^ (β - 2)
  have hI₁_pos : 0 < I₁ := setIntegral_rpow_mul_log_rpow_Ioi_pos hα (β - 1) hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hI₂_le : I₂ ≤ (1 / Real.log x) * I₁ := by
    have hmono : I₂ ≤ ∫ y in Set.Ioi x, (1 / Real.log x) *
        (y ^ (-α - 1) * Real.log y ^ (β - 1)) := by
      refine setIntegral_mono_on (integrableOn_rpow_mul_log_rpow_Ioi hα (β - 2) hx)
        ((integrableOn_rpow_mul_log_rpow_Ioi hα (β - 1) hx).const_mul _) measurableSet_Ioi
        fun y (hy : x < y) ↦ ?_
      have hy1 : 1 < y := hx.trans hy
      have hy_pos : 0 < y := zero_lt_one.trans hy1
      have hlog_y : 0 < Real.log y := Real.log_pos hy1
      have hβ2 : Real.log y ^ (β - 2) = Real.log y ^ (β - 1) / Real.log y := by
        rw [show β - 2 = (β - 1) - 1 by ring, Real.rpow_sub hlog_y, Real.rpow_one]
      have hdiv : Real.log y ^ (β - 1) / Real.log y ≤ Real.log y ^ (β - 1) / Real.log x :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hlog_y.le _) hlog_pos
          (Real.log_le_log hx_pos hy.le)
      calc y ^ (-α - 1) * Real.log y ^ (β - 2)
          = y ^ (-α - 1) * (Real.log y ^ (β - 1) / Real.log y) := by rw [hβ2]
        _ ≤ y ^ (-α - 1) * (Real.log y ^ (β - 1) / Real.log x) :=
            mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hy_pos.le _)
        _ = (1 / Real.log x) * (y ^ (-α - 1) * Real.log y ^ (β - 1)) := by ring
    rwa [integral_const_mul] at hmono
  calc |β - 1| * I₂ / I₁
      ≤ |β - 1| * ((1 / Real.log x) * I₁) / I₁ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI₂_le (abs_nonneg _)) hI₁_pos.le
    _ = |β - 1| / Real.log x := by field_simp [hI₁_pos.ne', hlog_pos.ne']

/-- For `0 < α` and `0 < β`, `logGammaSlowVarying α β` satisfies `ConditionA2` with exponent
`κ = 1`. -/
theorem conditionA2_logGammaSlowVarying {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ConditionA2 (logGammaSlowVarying α β) 1 := by
  rw [conditionA2_iff]
  refine ⟨zero_lt_one, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact ⟨(hasDerivAt_logGammaSlowVarying hα hx).differentiableAt,
      logGammaSlowVarying_pos hα hβ hx⟩
  · refine Asymptotics.IsBigO.of_bound |β - 1| ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one,
      abs_of_pos (one_div_pos.mpr hlog_pos), mul_one_div]
    exact abs_mul_deriv_div_logGammaSlowVarying_le hα hβ hx

/-- For `0 < α` and `0 < β`, `logGammaSlowVarying α β` is Karamata slowly varying at `+∞`. -/
theorem isSlowlyVarying_logGammaSlowVarying {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Asymptotics.IsSlowlyVarying (logGammaSlowVarying α β) :=
  (conditionA2_logGammaSlowVarying hα hβ).isSlowlyVarying

end SecondOrderSlowVariation

/-! ### 3. Canonical Kolmogorov product model for right-censored log-gamma sequences -/

section CensoredProductModel

/-- Kolmogorov infinite-product measure on `ℕ ⊕ ℕ → ℝ` whose left coordinates are i.i.d.
`logGammaMeasure (1 / γX) βX` and whose right coordinates are i.i.d.
`logGammaMeasure (1 / γY) βY`. -/
noncomputable def logGammaCensoredMeasure (γX γY βX βY : ℝ) : Measure (ℕ ⊕ ℕ → ℝ) :=
  Measure.infinitePi
    (Sum.elim (fun _ : ℕ ↦ logGammaMeasure (1 / γX) βX)
      (fun _ : ℕ ↦ logGammaMeasure (1 / γY) βY))

/-- Definitional expansion of `logGammaCensoredMeasure`. -/
theorem logGammaCensoredMeasure_def (γX γY βX βY : ℝ) :
    logGammaCensoredMeasure γX γY βX βY =
      Measure.infinitePi
        (Sum.elim (fun _ : ℕ ↦ logGammaMeasure (1 / γX) βX)
          (fun _ : ℕ ↦ logGammaMeasure (1 / γY) βY)) := by rfl

/-- Latent data coordinate sequence `X_i(ω) = ω (Sum.inl i)` on `ℕ ⊕ ℕ → ℝ`. -/
def logGammaDataSeq (i : ℕ) (ω : ℕ ⊕ ℕ → ℝ) : ℝ := ω (Sum.inl i)

/-- Definitional expansion of `logGammaDataSeq`. -/
theorem logGammaDataSeq_def (i : ℕ) :
    logGammaDataSeq i = fun ω : ℕ ⊕ ℕ → ℝ ↦ ω (Sum.inl i) := by rfl

@[simp, grind =]
theorem logGammaDataSeq_apply (i : ℕ) (ω : ℕ ⊕ ℕ → ℝ) :
    logGammaDataSeq i ω = ω (Sum.inl i) := by rfl

/-- Coordinate projection `logGammaDataSeq i` is Borel measurable. -/
@[fun_prop]
theorem measurable_logGammaDataSeq (i : ℕ) : Measurable (logGammaDataSeq i) :=
  measurable_pi_apply (Sum.inl i)

/-- Right-censoring coordinate sequence `Y_i(ω) = ω (Sum.inr i)` on `ℕ ⊕ ℕ → ℝ`. -/
def logGammaCensorSeq (i : ℕ) (ω : ℕ ⊕ ℕ → ℝ) : ℝ := ω (Sum.inr i)

/-- Definitional expansion of `logGammaCensorSeq`. -/
theorem logGammaCensorSeq_def (i : ℕ) :
    logGammaCensorSeq i = fun ω : ℕ ⊕ ℕ → ℝ ↦ ω (Sum.inr i) := by rfl

@[simp, grind =]
theorem logGammaCensorSeq_apply (i : ℕ) (ω : ℕ ⊕ ℕ → ℝ) :
    logGammaCensorSeq i ω = ω (Sum.inr i) := by rfl

/-- Coordinate projection `logGammaCensorSeq i` is Borel measurable. -/
@[fun_prop]
theorem measurable_logGammaCensorSeq (i : ℕ) : Measurable (logGammaCensorSeq i) :=
  measurable_pi_apply (Sum.inr i)

/-- For `0 < γX`, `0 < γY`, `0 < βX`, and `0 < βY`, `logGammaCensoredMeasure γX γY βX βY` is a
probability measure on `ℕ ⊕ ℕ → ℝ`. -/
theorem isProbabilityMeasure_logGammaCensoredMeasure {γX γY βX βY : ℝ}
    (hγX : 0 < γX) (hγY : 0 < γY) (hβX : 0 < βX) (hβY : 0 < βY) :
    IsProbabilityMeasure (logGammaCensoredMeasure γX γY βX βY) := by
  let P : ℕ ⊕ ℕ → Measure ℝ :=
    Sum.elim (fun _ : ℕ ↦ logGammaMeasure (1 / γX) βX)
      (fun _ : ℕ ↦ logGammaMeasure (1 / γY) βY)
  let instFactor : ∀ u : ℕ ⊕ ℕ, IsProbabilityMeasure (P u) := by
    rintro (i | i)
    · exact isProbabilityMeasure_logGammaMeasure (one_div_pos.mpr hγX) hβX
    · exact isProbabilityMeasure_logGammaMeasure (one_div_pos.mpr hγY) hβY
  rw [logGammaCensoredMeasure_def]
  change IsProbabilityMeasure (Measure.infinitePi P)
  infer_instance

/-- For positive tail indices `γX, γY` and shape parameters `βX, βY`, the canonical product model
`(logGammaCensoredMeasure γX γY βX βY, logGammaDataSeq, logGammaCensorSeq)` satisfies
`AssumptionA1`. -/
theorem assumptionA1_logGammaCensoredMeasure {γX γY βX βY : ℝ}
    (hγX : 0 < γX) (hγY : 0 < γY) (hβX : 0 < βX) (hβY : 0 < βY) :
    AssumptionA1 (logGammaCensoredMeasure γX γY βX βY)
      logGammaDataSeq logGammaCensorSeq
      (logGammaSlowVarying (1 / γX) βX) (logGammaSlowVarying (1 / γY) βY) γX γY := by
  have hαX : 0 < 1 / γX := one_div_pos.mpr hγX
  have hαY : 0 < 1 / γY := one_div_pos.mpr hγY
  let P : ℕ ⊕ ℕ → Measure ℝ :=
    Sum.elim (fun _ : ℕ ↦ logGammaMeasure (1 / γX) βX)
      (fun _ : ℕ ↦ logGammaMeasure (1 / γY) βY)
  let instFactor : ∀ u : ℕ ⊕ ℕ, IsProbabilityMeasure (P u) := by
    rintro (i | i)
    · exact isProbabilityMeasure_logGammaMeasure hαX hβX
    · exact isProbabilityMeasure_logGammaMeasure hαY hβY
  let instProb : IsProbabilityMeasure (logGammaCensoredMeasure γX γY βX βY) :=
    isProbabilityMeasure_logGammaCensoredMeasure hγX hγY hβX hβY
  have hmap_inl : ∀ i : ℕ,
      (logGammaCensoredMeasure γX γY βX βY).map (logGammaDataSeq i) =
        logGammaMeasure (1 / γX) βX := fun i ↦ by
    rw [logGammaCensoredMeasure_def, logGammaDataSeq_def]
    exact Measure.infinitePi_map_eval P (Sum.inl i)
  have hmap_inr : ∀ i : ℕ,
      (logGammaCensoredMeasure γX γY βX βY).map (logGammaCensorSeq i) =
        logGammaMeasure (1 / γY) βY := fun i ↦ by
    rw [logGammaCensoredMeasure_def, logGammaCensorSeq_def]
    exact Measure.infinitePi_map_eval P (Sum.inr i)
  rw [assumptionA1_iff]
  refine ⟨hγX, hγY, fun i _ ↦ measurable_logGammaDataSeq i,
    fun i _ ↦ measurable_logGammaCensorSeq i, ?_, ?_, ?_,
    isSlowlyVarying_logGammaSlowVarying hαX hβX,
    isSlowlyVarying_logGammaSlowVarying hαY hβY, ?_, ?_⟩
  · have hall : iIndepFun (fun (u : ℕ ⊕ ℕ) (ω : ℕ ⊕ ℕ → ℝ) ↦ ω u) (Measure.infinitePi P) :=
      iIndepFun_infinitePi (P := P) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
    let e : {k : ℕ // 1 ≤ k} ⊕ {k : ℕ // 1 ≤ k} → ℕ ⊕ ℕ :=
      Sum.map Subtype.val Subtype.val
    have he : Function.Injective e := Subtype.val_injective.sumMap Subtype.val_injective
    have hpre := hall.precomp he
    have hfun : (fun v (ω : ℕ ⊕ ℕ → ℝ) ↦ ω (e v)) =
        Sum.elim (fun i : {k : ℕ // 1 ≤ k} ↦ logGammaDataSeq i.1)
          (fun i : {k : ℕ // 1 ≤ k} ↦ logGammaCensorSeq i.1) := by
      ext (i | i) ω <;> rfl
    rw [logGammaCensoredMeasure_def, ← hfun]
    exact hpre
  · intro i _
    exact ⟨(measurable_logGammaDataSeq i).aemeasurable,
      (measurable_logGammaDataSeq 1).aemeasurable, by rw [hmap_inl i, hmap_inl 1]⟩
  · intro i _
    exact ⟨(measurable_logGammaCensorSeq i).aemeasurable,
      (measurable_logGammaCensorSeq 1).aemeasurable, by rw [hmap_inr i, hmap_inr 1]⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [tailProb_eq_survivalFun_map (measurable_logGammaDataSeq 1) x, hmap_inl 1,
      survivalFun_logGammaMeasure_eq hαX hβX hx, neg_div]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [tailProb_eq_survivalFun_map (measurable_logGammaCensorSeq 1) x, hmap_inr 1,
      survivalFun_logGammaMeasure_eq hαY hβY hx, neg_div]

/-- For positive tail indices `γX, γY` and shape parameters `βX, βY`, the log-gamma slowly varying
factors satisfy `AssumptionA2` with `κ = 1`. -/
theorem assumptionA2_logGammaCensoredMeasure {γX γY βX βY : ℝ}
    (hγX : 0 < γX) (hγY : 0 < γY) (hβX : 0 < βX) (hβY : 0 < βY) :
    AssumptionA2 (logGammaSlowVarying (1 / γX) βX) (logGammaSlowVarying (1 / γY) βY) 1 :=
  assumptionA2_iff.mpr ⟨conditionA2_logGammaSlowVarying (one_div_pos.mpr hγX) hβX,
    conditionA2_logGammaSlowVarying (one_div_pos.mpr hγY) hβY⟩

/-- Joint satisfiability of `AssumptionA1`, `AssumptionA2` (`κ = 1`), `AssumptionA3`, and
`ConditionSTA3` for Case 1 of the simulation parameter regime (`γX = 2`, `γY = 2`,
`βX = 6 / 5`, `βY = 7 / 5`, `γ0 = 1 / 5`, `t n = n ^ (1 / 20)`, `s n = n ^ (-3 / 10)`). -/
theorem table2_case1_assumptions :
    AssumptionA1 (logGammaCensoredMeasure 2 2 (6 / 5) (7 / 5))
      logGammaDataSeq logGammaCensorSeq
      (logGammaSlowVarying (1 / 2) (6 / 5)) (logGammaSlowVarying (1 / 2) (7 / 5)) 2 2 ∧
    AssumptionA2 (logGammaSlowVarying (1 / 2) (6 / 5))
      (logGammaSlowVarying (1 / 2) (7 / 5)) 1 ∧
    AssumptionA3 2 2 (1 / 5) ∧
    ConditionSTA3 (fun n : ℕ ↦ (n : ℝ) ^ (1 / 20 : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 10 : ℝ)) (1 / 5) := by
  refine ⟨assumptionA1_logGammaCensoredMeasure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    assumptionA2_logGammaCensoredMeasure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    assumptionA3_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩,
    conditionSTA3_iff.mpr ⟨1 / 20, 3 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
      Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ by norm_num⟩⟩

end CensoredProductModel

end Papers.arxiv_1808_08320
