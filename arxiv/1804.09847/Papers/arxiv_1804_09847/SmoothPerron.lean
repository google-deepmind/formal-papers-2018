module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

/-!
# Smooth Perron Formula

This module formalizes the smooth analogue of Perron's formula used in Allysa Lumley,
*Complex Moments and the distribution of Values of $L(1,\chi_D)$ over Function Fields with
Applications to Class Numbers*, `arXiv:1804.09847` (following Dahl–Lamzouri).

## Main declarations

* `Papers.arxiv_1804_09847.perronStep`: the step function `1` for `y > 1` and `0` otherwise.
* `Papers.arxiv_1804_09847.smoothPerronIntegrand`: the complex integrand along `Re s = c`.
* `Papers.arxiv_1804_09847.smoothPerronKernel`: the smoothed Perron integral on `Re s = c`.
* `Papers.arxiv_1804_09847.smoothPerronKernel_eq_average`: representation as the uniform
  average of `perronStep (y * Real.exp (u₁ + ... + u_N))` over `[0, lam]^N`.
* `Papers.arxiv_1804_09847.perron_smooth_ineq_one` and
  `Papers.arxiv_1804_09847.perron_smooth_ineq_two`: the two smooth Perron inequalities
  (both in kernel-difference form and in explicit integral form).

## Source correspondence

* `perronStep` formalizes $\varphi(y)$.
* `smoothPerronKernel` formalizes the smoothed Perron integral in the smooth Perron lemma of
  Section 4.1.
* `perron_smooth_ineq_one` and `perron_smooth_ineq_two` (with their explicit integral forms)
  formalize the first and second smooth Perron inequalities (`Lemma 4.7`) of
  Section 4.1 under standard Lean axioms.

-/

public section

namespace Papers.arxiv_1804_09847

open Complex Filter MeasureTheory Topology

open scoped Real

/-! ### The Perron step function -/

/-- The sharp step function `\varphi(y)` equal to `1` for `y > 1` and `0` otherwise. -/
@[expose] noncomputable def perronStep (y : ℝ) : ℝ := if 1 < y then 1 else 0

/-- **Defining equation of `perronStep`.** -/
theorem perronStep_def (y : ℝ) : perronStep y = if 1 < y then 1 else 0 := rfl

@[simp, grind =] theorem perronStep_of_one_lt {y : ℝ} (hy : 1 < y) : perronStep y = 1 := by
  simp [perronStep_def, hy]

@[simp, grind =] theorem perronStep_of_le_one {y : ℝ} (hy : y ≤ 1) : perronStep y = 0 := by
  simp [perronStep_def, not_lt.2 hy]

theorem perronStep_nonneg (y : ℝ) : 0 ≤ perronStep y := by
  rw [perronStep_def]; split_ifs <;> norm_num

theorem perronStep_le_one (y : ℝ) : perronStep y ≤ 1 := by
  rw [perronStep_def]; split_ifs <;> norm_num

theorem perronStep_mono : Monotone perronStep := fun _ _ hab => by
  rw [perronStep_def, perronStep_def]
  split_ifs with ha hb <;> first | exact le_rfl | exact zero_le_one |
    exact absurd (lt_of_lt_of_le ha hab) hb

theorem measurable_perronStep : Measurable perronStep :=
  (show perronStep = (Set.Ioi (1 : ℝ)).indicator (fun _ => (1 : ℝ)) from
    funext fun y => by simp [perronStep_def, Set.indicator_apply]) ▸
    measurable_const.indicator measurableSet_Ioi

/-! ### Smooth Perron integrand, kernel, integrability, and realness -/

private theorem ofReal_add_mul_I_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 :=
  fun h => hc (by simpa using congrArg Complex.re h)

/-- The complex integrand along `s = c + i t` in the smoothed Perron integral of order `N`. -/
@[expose] noncomputable def smoothPerronIntegrand (y c lam : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
    ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
      (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I)

/-- **Defining equation of `smoothPerronIntegrand`.** -/
theorem smoothPerronIntegrand_def (y c lam : ℝ) (N : ℕ) (t : ℝ) :
    smoothPerronIntegrand y c lam N t =
      ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
        ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
          (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I) := rfl

/-- The smoothed Perron kernel of order `N` and smoothing parameter `lam` along `Re s = c`. -/
@[expose] noncomputable def smoothPerronKernel (y c lam : ℝ) (N : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t : ℝ,
    (((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
      ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
        (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I)).re

/-- **Defining equation of `smoothPerronKernel`.** -/
theorem smoothPerronKernel_def (y c lam : ℝ) (N : ℕ) :
    smoothPerronKernel y c lam N = (1 / (2 * Real.pi)) * ∫ t : ℝ,
      (((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
        ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
          (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I)).re := rfl

theorem smoothPerronKernel_eq_integral_re (y c lam : ℝ) (N : ℕ) :
    smoothPerronKernel y c lam N =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, (smoothPerronIntegrand y c lam N t).re := rfl

private theorem conj_smoothPerronIntegrand {y : ℝ} (hy : 0 ≤ y) (c lam : ℝ) (N : ℕ) (t : ℝ) :
    (starRingEnd ℂ) (smoothPerronIntegrand y c lam N t) =
      smoothPerronIntegrand y c lam N (-t) := by
  have harg : ((y : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy]; exact fun h => Real.pi_ne_zero h.symm
  have hline : (starRingEnd ℂ) ((c : ℂ) + (t : ℂ) * Complex.I) =
      (c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by simp
  have hcpow : (starRingEnd ℂ) ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (y : ℂ) ^ ((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
    rw [← hline, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  rw [smoothPerronIntegrand_def, smoothPerronIntegrand_def]
  simp only [map_div₀, map_mul, map_pow, map_sub, map_one, Complex.conj_ofReal]
  rw [hcpow, hline, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, hline]

private theorem continuous_smoothPerronIntegrand {y c lam : ℝ} (hy : y ≠ 0) (hc : c ≠ 0)
    (hlam : lam ≠ 0) (N : ℕ) : Continuous (smoothPerronIntegrand y c lam N) := by
  have hline : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hline_ne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 :=
    fun t => ofReal_add_mul_I_ne_zero hc t
  have hcpow : Continuous fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) :=
    (continuous_iff_continuousAt.2 fun _ =>
      continuousAt_const_cpow (Complex.ofReal_ne_zero.2 hy)).comp hline
  have hfactor : Continuous fun t : ℝ =>
      (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
        ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul hline)).sub continuous_const).div
      (continuous_const.mul hline) fun t =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 hlam) (hline_ne t)
  exact (hcpow.mul (hfactor.pow N)).div hline hline_ne

private theorem norm_smoothPerronIntegrand_le {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖smoothPerronIntegrand y c lam N t‖ ≤
      (y ^ c * (Real.exp (lam * c) + 1) ^ N / (|lam| ^ N * |c| ^ (N - 1))) *
        (c ^ 2 + t ^ 2)⁻¹ := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hs_sq : ‖s‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [show ‖s‖ = Real.sqrt (c ^ 2 + t ^ 2) by simpa [s] using Complex.norm_add_mul_I c t,
      Real.sq_sqrt (by positivity)]
  have hc_le_norm : |c| ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
  have hnorm_num : ‖Complex.exp ((lam : ℂ) * s) - 1‖ ≤ Real.exp (lam * c) + 1 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_exp, norm_one]; simp [s])
  have hpow : |c| ^ (N - 1) * (c ^ 2 + t ^ 2) ≤ ‖s‖ ^ (N + 1) := by
    rw [show N + 1 = (N - 1) + 2 by omega, pow_add, hs_sq]; gcongr
  rw [smoothPerronIntegrand_def]
  change ‖(y : ℂ) ^ s * ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, norm_pow, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, show s.re = c by simp [s], div_pow, mul_pow,
    show y ^ c * (‖Complex.exp ((lam : ℂ) * s) - 1‖ ^ N / (|lam| ^ N * ‖s‖ ^ N)) / ‖s‖ =
      y ^ c * ‖Complex.exp ((lam : ℂ) * s) - 1‖ ^ N / (|lam| ^ N * ‖s‖ ^ (N + 1)) by
      rw [pow_succ]; ring]
  have hle1 := div_le_div₀ (by positivity)
    (show y ^ c * ‖Complex.exp ((lam : ℂ) * s) - 1‖ ^ N ≤ y ^ c * (Real.exp (lam * c) + 1) ^ N by
      gcongr) (by positivity)
    (show |lam| ^ N * (|c| ^ (N - 1) * (c ^ 2 + t ^ 2)) ≤ |lam| ^ N * ‖s‖ ^ (N + 1) by gcongr)
  have hlam0 : |lam| ≠ 0 := abs_ne_zero.2 hlam
  have hc0 : |c| ≠ 0 := abs_ne_zero.2 hc
  have hsq0 : c ^ 2 + t ^ 2 ≠ 0 := by positivity
  exact hle1.trans_eq (by field_simp)

private theorem integrable_const_sq_add_sq_inv {c : ℝ} (hc : c ≠ 0) :
    Integrable fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹ := by
  refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hc)).const_mul (c ^ 2)⁻¹).congr
    (.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp

/-- For `y > 0`, `c ≠ 0`, `lam ≠ 0`, and `N ≥ 1`, the smoothed Perron integrand is integrable on
`ℝ`. -/
theorem integrable_smoothPerronIntegrand {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0) (hlam : lam ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) : Integrable (smoothPerronIntegrand y c lam N) := by
  let C : ℝ := y ^ c * (Real.exp (lam * c) + 1) ^ N / (|lam| ^ N * |c| ^ (N - 1))
  refine ((integrable_const_sq_add_sq_inv hc).const_mul C).mono
    (continuous_smoothPerronIntegrand hy.ne' hc hlam N).aestronglyMeasurable
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_smoothPerronIntegrand_le hy hc hlam hN t

/-- The real part of the smoothed Perron integrand is integrable on `ℝ`. -/
theorem integrable_smoothPerronIntegrand_re {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Integrable fun t : ℝ => (smoothPerronIntegrand y c lam N t).re :=
  Complex.reCLM.integrable_comp (integrable_smoothPerronIntegrand hy hc hlam hN)

/-- By conjugate symmetry `t ↦ -t`, the imaginary part of the full-line smoothed Perron integral
vanishes, so the complex integral equals the real value `smoothPerronKernel y c lam N`. -/
theorem complex_integral_smoothPerronIntegrand_eq {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, smoothPerronIntegrand y c lam N t =
      (smoothPerronKernel y c lam N : ℂ) := by
  have hint := integrable_smoothPerronIntegrand hy hc hlam hN
  have him_neg : ∀ t : ℝ,
      (smoothPerronIntegrand y c lam N (-t)).im = -(smoothPerronIntegrand y c lam N t).im :=
    fun t => by rw [← conj_smoothPerronIntegrand hy.le]; simp
  have him_int : ∫ t : ℝ, (smoothPerronIntegrand y c lam N t).im = 0 := by
    have heq := integral_neg_eq_self (fun t => (smoothPerronIntegrand y c lam N t).im) volume
    simp_rw [him_neg, integral_neg] at heq; linarith
  have him_zero : (∫ t : ℝ, smoothPerronIntegrand y c lam N t).im = 0 := by
    have him := Complex.imCLM.integral_comp_comm hint
    change (∫ t : ℝ, (smoothPerronIntegrand y c lam N t).im) =
      (∫ t : ℝ, smoothPerronIntegrand y c lam N t).im at him
    linarith
  have hre : (∫ t : ℝ, smoothPerronIntegrand y c lam N t).re =
      ∫ t : ℝ, (smoothPerronIntegrand y c lam N t).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [show ∫ t : ℝ, smoothPerronIntegrand y c lam N t =
      ((∫ t : ℝ, (smoothPerronIntegrand y c lam N t).re : ℝ) : ℂ) from by
    apply Complex.ext <;> simp [hre, him_zero],
    Complex.real_smul, ← Complex.ofReal_mul, smoothPerronKernel_eq_integral_re]

/-- Explicit-integrand version of `complex_integral_smoothPerronIntegrand_eq`. -/
theorem complex_integral_eq_smoothPerronKernel {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
          ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
            (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I) =
      (smoothPerronKernel y c lam N : ℂ) :=
  complex_integral_smoothPerronIntegrand_eq hy hc hlam hN

/-! ### Uniform bound on the truncated Perron kernel and hyperplane nullity -/

private theorem norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |θ| := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring

private theorem norm_truncatedPerronKernel_le_uniform {x c T : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hT : 0 < T) : ‖TauCeti.truncatedPerronKernel x c T‖ ≤ 1 + 2 * x ^ c := by
  by_cases hprod : 1 ≤ T * |Real.log x|
  · have hne : x ≠ 1 := by rintro rfl; simp at hprod; linarith
    have hsub := TauCeti.norm_truncatedPerronKernel_sub_step_le hx hne hc hT
    have hdiv : x ^ c / (Real.pi * T * |Real.log x|) ≤ x ^ c / Real.pi := by
      rw [mul_assoc]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le c) Real.pi_pos
        (le_mul_of_one_le_right Real.pi_pos.le hprod)
    have hpi1 : x ^ c / Real.pi ≤ x ^ c :=
      div_le_self (Real.rpow_nonneg hx.le c) (by linarith [Real.two_le_pi])
    have h1 : ‖TauCeti.truncatedPerronKernel x c T‖ ≤
        ‖TauCeti.truncatedPerronKernel x c T - TauCeti.perronStep x‖ +
          ‖TauCeti.perronStep x‖ := by
      simpa using norm_add_le (TauCeti.truncatedPerronKernel x c T - TauCeti.perronStep x)
        (TauCeti.perronStep x)
    linarith [h1, hsub, hdiv, hpi1, TauCeti.norm_perronStep_le_one x, Real.rpow_nonneg hx.le c]
  · push Not at hprod
    let g : ℝ → ℂ := fun t => ((x ^ c : ℝ) : ℂ) *
      ((Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I) - 1) /
        ((c : ℂ) + (t : ℂ) * Complex.I))
    have hsplit : ∀ t : ℝ, TauCeti.perronIntegrand x c t =
        g t + ((x ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t := fun t => by
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one]
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
      rw [show (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) = ((x ^ c : ℝ) : ℂ) *
          Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I) by
        rw [Complex.cpow_add _ _ hx_ne, ← Complex.ofReal_cpow hx.le c,
          Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]
        congr 2; push_cast; ring]
      simp only [g]; ring
    have hg_cont : Continuous g :=
      continuous_const.mul (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)).sub continuous_const).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        fun t => ofReal_add_mul_I_ne_zero hc.ne' t)
    have hkern : TauCeti.truncatedPerronKernel x c T =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, g t) +
          ((x ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T := by
      have h1_int := (TauCeti.intervalIntegrable_perronIntegrand
        one_ne_zero hc.ne' (-T) T).const_mul ((x ^ c : ℝ) : ℂ)
      have hmul1 : ∫ t in (-T)..T, ((x ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t =
          ((x ^ c : ℝ) : ℂ) * ∫ t in (-T)..T, TauCeti.perronIntegrand 1 c t :=
        intervalIntegral.integral_const_mul _ _
      rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def,
        intervalIntegral.integral_congr fun t _ => hsplit t,
        intervalIntegral.integral_add (hg_cont.intervalIntegrable (-T) T) h1_int, hmul1]; ring
    have hg_bd : ∀ t : ℝ, ‖g t‖ ≤ x ^ c * |Real.log x| := fun t => by
      simp only [g, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hx.le c)]
      rcases eq_or_ne t 0 with rfl | ht
      · simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, sub_self, norm_zero,
          zero_div, mul_zero]; positivity
      · have hnum := (norm_exp_ofReal_mul_I_sub_one_le (t * Real.log x)).trans_eq (abs_mul _ _)
        have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
          simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (norm_pos_iff.2
          (ofReal_add_mul_I_ne_zero hc.ne' t))).2 (hnum.trans
            ((mul_le_mul_of_nonneg_right hden (abs_nonneg _)).trans_eq (mul_comm _ _))))
          (Real.rpow_nonneg hx.le c)
    have hint_g : ‖∫ t in (-T)..T, g t‖ ≤ 2 * T * (x ^ c * |Real.log x|) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
        (fun t _ => hg_bd t)
      rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at h
      linarith
    have hterm1 : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, g t‖ ≤ x ^ c := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hint_g (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
      have h2 : (2 * Real.pi)⁻¹ * (2 * T * (x ^ c * |Real.log x|)) =
          (T * |Real.log x| / Real.pi) * x ^ c := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
      exact h1.trans (h2 ▸ mul_le_of_le_one_left (Real.rpow_nonneg hx.le c)
        ((div_le_one Real.pi_pos).2 (by linarith [Real.two_le_pi])))
    have hterm2 : ‖((x ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤ x ^ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le c)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le c)
        (TauCeti.norm_truncatedPerronKernel_one_le hc.ne' T)
    rw [hkern]; linarith [(norm_add_le _ _).trans (add_le_add hterm1 hterm2)]

private theorem volume_sum_eq_neg_log_zero {y : ℝ} (hy : 0 < y) {N : ℕ} (hN : 1 ≤ N) :
    volume {u : Fin N → ℝ | y * Real.exp (∑ i, u i) = 1} = 0 := by
  rcases N with _ | n; · omega
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let S : Set (Fin (n + 1) → ℝ) := {u | y * Real.exp (∑ i, u i) = 1}
  let S' : Set (ℝ × (Fin n → ℝ)) := {p | p.1 = -Real.log y - ∑ j, p.2 j}
  have hS'_meas : MeasurableSet S' := by
    have hcont : Continuous fun p : ℝ × (Fin n → ℝ) => p.1 + Real.log y + ∑ j, p.2 j := by
      fun_prop
    rw [show S' = (fun p : ℝ × (Fin n → ℝ) => p.1 + Real.log y + ∑ j, p.2 j) ⁻¹' {0} from by
      ext p; simp only [S', Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith]
    exact hcont.measurable (measurableSet_singleton 0)
  have hpre : S = e ⁻¹' S' := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, S']
    change y * Real.exp (∑ i, u i) = 1 ↔ u 0 = -Real.log y - ∑ j : Fin n, u (Fin.succ j)
    rw [Fin.sum_univ_succ u]; constructor
    · intro h
      have hlog := congrArg Real.log (show Real.exp (u 0 + ∑ j : Fin n, u (Fin.succ j)) = y⁻¹ by
        field_simp [hy.ne'] at h ⊢; linarith)
      rw [Real.log_exp, Real.log_inv] at hlog; linarith
    · intro h; rw [show u 0 + ∑ j : Fin n, u (Fin.succ j) = -Real.log y by linarith,
        Real.exp_neg, Real.exp_log hy]; field_simp [hy.ne']
  have hvol_S' : (volume : Measure (ℝ × (Fin n → ℝ))) S' = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hS'_meas]
    have hfib : ∀ v : Fin n → ℝ, volume ((fun x : ℝ => (x, v)) ⁻¹' S') = 0 := fun v => by
      rw [show (fun x : ℝ => (x, v)) ⁻¹' S' = {-Real.log y - ∑ j, v j} by ext x; simp [S'],
        Real.volume_singleton]
    simp [hfib]
  change volume S = 0
  rw [← hmp.measure_preimage hS'_meas.nullMeasurableSet] at hvol_S'
  rw [hpre]; exact hvol_S'

/-! ### Representation of `smoothPerronKernel` as a uniform average -/

private theorem isFiniteMeasure_cube (lam : ℝ) (N : ℕ) :
    IsFiniteMeasure (volume.restrict (Set.univ.pi fun _ : Fin N => Set.Icc 0 lam)) :=
  ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private theorem setIntegral_const_cube (lam : ℝ) (hlam : 0 ≤ lam) (N : ℕ) (a : ℝ) :
    ∫ _ in Set.univ.pi (fun _ : Fin N => Set.Icc 0 lam), a = lam ^ N * a := by
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, MeasureTheory.volume_pi_pi,
    ENNReal.toReal_prod]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal hlam]

private theorem integrableOn_perronStep_cube (y lam : ℝ) (N : ℕ) :
    IntegrableOn (fun u : Fin N → ℝ => perronStep (y * Real.exp (∑ i, u i)))
      (Set.univ.pi (fun _ : Fin N => Set.Icc 0 lam)) := by
  have := isFiniteMeasure_cube lam N
  have hmeas : Measurable fun u : Fin N → ℝ => perronStep (y * Real.exp (∑ i, u i)) :=
    measurable_perronStep.comp (continuous_const.mul (Real.continuous_exp.comp
      (by fun_prop))).measurable
  exact (integrable_const (1 : ℝ)).mono hmeas.aestronglyMeasurable (.of_forall fun u => by
    rw [Real.norm_of_nonneg (perronStep_nonneg _), Real.norm_of_nonneg zero_le_one]
    exact perronStep_le_one _)

private theorem cpow_exp_mul_eq {y : ℝ} (hy : 0 < y) (r : ℝ) (s : ℂ) :
    ((y * Real.exp r : ℝ) : ℂ) ^ s = (y : ℂ) ^ s * Complex.exp ((r : ℂ) * s) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le (Real.exp_pos r).le s]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos r).ne'),
    ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]

private theorem exp_sub_one_div_eq_intervalIntegral {s : ℂ} (hs : s ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) =
      (lam : ℂ)⁻¹ * ∫ u in (0 : ℝ)..lam, Complex.exp ((u : ℂ) * s) := by
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * s) / s) (Complex.exp ((u : ℂ) * s)) u :=
    fun u => (((hasDerivAt_id u).ofReal_comp.mul_const s).cexp.div_const s).congr_deriv
      (by simp [hs])
  have hcont : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * s) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable 0 lam)]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, ← sub_div]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam
  field_simp [hlamC, hs]

private theorem smoothPerronIntegrand_eq_integral_cube {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : 0 < lam) (N : ℕ) (t : ℝ) :
    smoothPerronIntegrand y c lam N t = (lam ^ N : ℂ)⁻¹ *
        ∫ u in Set.univ.pi (fun _ : Fin N => Set.Icc 0 lam),
          TauCeti.perronIntegrand (y * Real.exp (∑ i, u i)) c t := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hs : s ≠ 0 := ofReal_add_mul_I_ne_zero hc t
  let μ_lam : Measure ℝ := volume.restrict (Set.Icc 0 lam)
  have : IsFiniteMeasure μ_lam :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have h1d : ∫ u : ℝ, Complex.exp ((u : ℂ) * s) ∂μ_lam =
      ∫ u in (0 : ℝ)..lam, Complex.exp ((u : ℂ) * s) := by
    rw [intervalIntegral.integral_of_le hlam.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hpow : (∫ u : ℝ, Complex.exp ((u : ℂ) * s) ∂μ_lam) ^ N =
      ∫ u : Fin N → ℝ, ∏ i : Fin N, Complex.exp ((u i : ℂ) * s)
        ∂Measure.pi (fun _ : Fin N => μ_lam) := by
    simpa [Fintype.card_fin] using (MeasureTheory.integral_fintype_prod_eq_pow (ι := Fin N)
      (fun u : ℝ => Complex.exp ((u : ℂ) * s)) (μ := μ_lam)).symm
  have hprod_exp : ∀ u : Fin N → ℝ, (∏ i : Fin N, Complex.exp ((u i : ℂ) * s)) =
      Complex.exp (((∑ i : Fin N, u i : ℝ) : ℂ) * s) := fun u => by
    rw [← Complex.exp_sum, ← Finset.sum_mul]; congr 2; push_cast; rfl
  rw [smoothPerronIntegrand_def]
  change (y : ℂ) ^ s * ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s = _
  rw [exp_sub_one_div_eq_intervalIntegral hs hlam.ne', mul_pow, inv_pow, ← h1d, hpow,
    show volume.restrict (Set.univ.pi (fun _ : Fin N => Set.Icc 0 lam)) =
      Measure.pi (fun _ : Fin N => μ_lam) by rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]]
  simp_rw [hprod_exp]
  rw [show (y : ℂ) ^ s * (((lam : ℂ) ^ N)⁻¹ * ∫ u : Fin N → ℝ, Complex.exp
        (((∑ i : Fin N, u i : ℝ) : ℂ) * s) ∂Measure.pi (fun _ : Fin N => μ_lam)) / s =
      ((lam ^ N : ℂ)⁻¹) * ∫ u : Fin N → ℝ, ((y : ℂ) ^ s / s) * Complex.exp
        (((∑ i : Fin N, u i : ℝ) : ℂ) * s) ∂Measure.pi (fun _ : Fin N => μ_lam) by
    rw [MeasureTheory.integral_const_mul]; push_cast; ring]
  congr 1; refine integral_congr_ae (.of_forall fun u => ?_); dsimp only
  rw [TauCeti.perronIntegrand_def]
  change ((y : ℂ) ^ s / s) * Complex.exp (((∑ i : Fin N, u i : ℝ) : ℂ) * s) =
    ((y * Real.exp (∑ i : Fin N, u i) : ℝ) : ℂ) ^ s / s
  rw [cpow_exp_mul_eq hy (∑ i : Fin N, u i) s]; ring

private theorem volume_pi_Icc (lam : ℝ) (N : ℕ) :
    volume.restrict (Set.univ.pi fun _ : Fin N => Set.Icc 0 lam) =
      Measure.pi (fun _ : Fin N => volume.restrict (Set.Icc 0 lam)) := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]

private theorem integrableOn_perronIntegrand_prod {y c : ℝ} (hy : 0 < y) (hc : 0 < c)
    (lam : ℝ) (N : ℕ) (T : ℝ) :
    Integrable (Function.uncurry fun t (u : Fin N → ℝ) =>
        TauCeti.perronIntegrand (y * Real.exp (∑ i, u i)) c t)
      ((volume.restrict (Set.uIoc (-T) T)).prod
        (volume.restrict (Set.univ.pi fun _ : Fin N => Set.Icc 0 lam))) := by
  let cube := Set.univ.pi fun _ : Fin N => Set.Icc 0 lam
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (-T) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict cube) := isFiniteMeasure_cube lam N
  let F : ℝ × (Fin N → ℝ) → ℂ := Function.uncurry fun t (u : Fin N → ℝ) =>
    TauCeti.perronIntegrand (y * Real.exp (∑ i, u i)) c t
  have hF_cont : Continuous F := by
    rw [show F = fun p : ℝ × (Fin N → ℝ) =>
        ((y * Real.exp (∑ i, p.2 i) : ℝ) : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * Complex.I) /
          ((c : ℂ) + (p.1 : ℂ) * Complex.I) from funext fun ⟨t, u⟩ =>
      TauCeti.perronIntegrand_def _ _ _, continuous_iff_continuousAt]
    intro ⟨t, u⟩
    have hre : Continuous fun p : ℝ × (Fin N → ℝ) => y * Real.exp (∑ i, p.2 i) := by fun_prop
    have harg1 := (Complex.continuous_ofReal.comp hre).continuousAt (x := (t, u))
    have harg2 : ContinuousAt (fun p : ℝ × (Fin N → ℝ) => (c : ℂ) + (p.1 : ℂ) * Complex.I)
        (t, u) := (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_const)).continuousAt
    have hslit : ((y * Real.exp (∑ i, u i) : ℝ) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; rw [Complex.ofReal_re]
      exact mul_pos hy (Real.exp_pos _)
    exact (harg1.cpow harg2 hslit).div harg2 (ofReal_add_mul_I_ne_zero hc.ne' t)
  refine (integrable_const ((y * Real.exp (N * lam)) ^ c / c)).mono
    hF_cont.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod (MeasurableSet.univ_pi
    fun _ => measurableSet_Icc))] with ⟨t, u⟩ htu
  have hsum_le : ∑ i : Fin N, u i ≤ N * lam :=
    (Finset.sum_le_sum fun i _ => (htu.2 i (Set.mem_univ i)).2).trans_eq (by simp)
  have hx_pos : 0 < y * Real.exp (∑ i, u i) := mul_pos hy (Real.exp_pos _)
  have hnorm : ‖F (t, u)‖ ≤ (y * Real.exp (N * lam)) ^ c / c := by
    dsimp [F]; rw [TauCeti.norm_perronIntegrand hx_pos]
    exact div_le_div₀ (by positivity) (Real.rpow_le_rpow hx_pos.le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hy.le) hc.le) hc
      ((Real.sqrt_sq hc.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])))
  exact hnorm.trans (le_abs_self _)

/-- **Exact representation of `smoothPerronKernel`**: for `0 < y`, `0 < c`, `0 < lam`, and
`1 ≤ N`, `smoothPerronKernel y c lam N` equals the uniform average of
`perronStep (y * Real.exp (∑ i, u i))` over `u ∈ [0, lam]^N`. -/
theorem smoothPerronKernel_eq_average {y c lam : ℝ} (hy : 0 < y) (hc : 0 < c) (hlam : 0 < lam)
    {N : ℕ} (hN : 1 ≤ N) :
    smoothPerronKernel y c lam N = (lam ^ N)⁻¹ * ∫ u in Set.univ.pi
        (fun _ : Fin N => Set.Icc 0 lam), perronStep (y * Real.exp (∑ i, u i)) := by
  let cube : Set (Fin N → ℝ) := Set.univ.pi fun _ => Set.Icc 0 lam
  let μ_C : Measure (Fin N → ℝ) := volume.restrict cube
  have hcube_meas : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have : IsFiniteMeasure μ_C := isFiniteMeasure_cube lam N
  have hlim_lhs : Tendsto (fun T : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, smoothPerronIntegrand y c lam N t)
      atTop (𝓝 (smoothPerronKernel y c lam N : ℂ)) := by
    have h1 := (intervalIntegral_tendsto_integral
      (integrable_smoothPerronIntegrand hy hc.ne' hlam.ne' hN)
      tendsto_neg_atTop_atBot tendsto_id).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
    rwa [show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, smoothPerronIntegrand y c lam N t =
        (smoothPerronKernel y c lam N : ℂ) by
      rw [← complex_integral_smoothPerronIntegrand_eq hy hc.ne' hlam.ne' hN, Complex.real_smul]
      push_cast; ring] at h1
  have hswap : ∀ T : ℝ, 0 < T →
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, smoothPerronIntegrand y c lam N t =
        (lam ^ N : ℂ)⁻¹ * ∫ u : Fin N → ℝ,
          TauCeti.truncatedPerronKernel (y * Real.exp (∑ i, u i)) c T ∂μ_C := fun T _ => by
    have hFub := MeasureTheory.intervalIntegral_integral_swap (a := -T) (b := T) (μ := μ_C)
      (integrableOn_perronIntegrand_prod hy hc lam N T)
    rw [show ∫ t in (-T)..T, smoothPerronIntegrand y c lam N t = (lam ^ N : ℂ)⁻¹ *
        ∫ t in (-T)..T, ∫ u : Fin N → ℝ,
          TauCeti.perronIntegrand (y * Real.exp (∑ i, u i)) c t ∂μ_C by
      simp_rw [smoothPerronIntegrand_eq_integral_cube hy hc.ne' hlam N]
      exact intervalIntegral.integral_const_mul _ _, hFub, mul_left_comm,
      ← MeasureTheory.integral_const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)]
    exact congrArg _ (integral_congr_ae (.of_forall fun u =>
      (TauCeti.truncatedPerronKernel_def _ _ _).symm))
  have hmeas : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable
      (fun u : Fin N → ℝ => TauCeti.truncatedPerronKernel (y * Real.exp (∑ i, u i)) c T) μ_C := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hint_u := (integrableOn_perronIntegrand_prod hy hc lam N T).integral_prod_right
    rw [show (fun u : Fin N → ℝ => TauCeti.truncatedPerronKernel (y * Real.exp (∑ i, u i)) c T) =
        fun u : Fin N → ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in Set.uIoc (-T) T, TauCeti.perronIntegrand (y * Real.exp (∑ i, u i)) c t from
      funext fun u => by rw [TauCeti.truncatedPerronKernel_def,
        intervalIntegral.integral_of_le (by linarith), Set.uIoc_of_le (by linarith)]]
    exact (hint_u.const_mul _).aestronglyMeasurable
  have hbound : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ᵐ u ∂μ_C,
      ‖TauCeti.truncatedPerronKernel (y * Real.exp (∑ i, u i)) c T‖ ≤ C := by
    refine ⟨1 + 2 * (y * Real.exp (N * lam)) ^ c, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    filter_upwards [ae_restrict_mem hcube_meas] with u hu
    have hsum_le : ∑ i : Fin N, u i ≤ N * lam :=
      (Finset.sum_le_sum fun i _ => (hu i (Set.mem_univ i)).2).trans_eq (by simp)
    have hx_pos : 0 < y * Real.exp (∑ i, u i) := mul_pos hy (Real.exp_pos _)
    have hpow_le := Real.rpow_le_rpow hx_pos.le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hy.le) hc.le
    exact (norm_truncatedPerronKernel_le_uniform hx_pos hc hT).trans (by linarith)
  have hlim_ae : ∀ᵐ u ∂μ_C,
      Tendsto (fun T : ℝ => TauCeti.truncatedPerronKernel (y * Real.exp (∑ i, u i)) c T)
        atTop (𝓝 (perronStep (y * Real.exp (∑ i, u i)) : ℂ)) := by
    have hμ_null : μ_C {u | y * Real.exp (∑ i, u i) = 1} = 0 := le_antisymm
      ((Measure.restrict_apply_le cube _).trans (volume_sum_eq_neg_log_zero hy hN).le) bot_le
    filter_upwards [compl_mem_ae_iff.2 hμ_null] with u hu
    have htend := TauCeti.tendsto_truncatedPerronKernel (mul_pos hy (Real.exp_pos (∑ i, u i))) hc
    have hstep_eq : TauCeti.perronStep (y * Real.exp (∑ i, u i)) =
        (perronStep (y * Real.exp (∑ i, u i)) : ℂ) := by
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · rw [TauCeti.perronStep_of_lt_one hlt, perronStep_of_le_one hlt.le, Complex.ofReal_zero]
      · rw [TauCeti.perronStep_of_one_lt hgt, perronStep_of_one_lt hgt, Complex.ofReal_one]
    rwa [hstep_eq] at htend
  have heqC := tendsto_nhds_unique
    (hlim_lhs.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT => hswap T hT))
    ((MeasureTheory.tendsto_integral_filter_of_norm_le_const hmeas hbound hlim_ae).const_mul
      ((lam ^ N : ℂ)⁻¹))
  rw [integral_complex_ofReal] at heqC
  exact Complex.ofReal_inj.1 (by rw [heqC]; push_cast; rfl)

/-- For `N = 1`, `smoothPerronKernel` is the 1-dimensional average over `[0, lam]`. -/
theorem smoothPerronKernel_one_eq_intervalIntegral {y c lam : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hlam : 0 < lam) :
    smoothPerronKernel y c lam 1 = lam⁻¹ * ∫ u in (0 : ℝ)..lam, perronStep (y * Real.exp u) := by
  rw [smoothPerronKernel_eq_average hy hc hlam le_rfl, pow_one, volume_pi_Icc]; congr 1
  let μ_lam : Measure ℝ := volume.restrict (Set.Icc 0 lam)
  have hmp := MeasureTheory.measurePreserving_funUnique μ_lam (Fin 1)
  have heq : (∫ u : Fin 1 → ℝ, perronStep (y * Real.exp (∑ i : Fin 1, u i))
        ∂Measure.pi (fun _ : Fin 1 => μ_lam)) =
      ∫ u : Fin 1 → ℝ, perronStep (y * Real.exp (MeasurableEquiv.funUnique (Fin 1) ℝ u))
        ∂Measure.pi (fun _ : Fin 1 => μ_lam) := by congr 1; ext u; simp [MeasurableEquiv.funUnique]
  exact heq.trans ((hmp.integral_comp' (fun x : ℝ => perronStep (y * Real.exp x))).trans
    (by rw [intervalIntegral.integral_of_le hlam.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]))

/-- Inductive 1D interval-integral recurrence for `smoothPerronKernel`. -/
theorem smoothPerronKernel_succ_eq_intervalIntegral {y c lam : ℝ} (hy : 0 < y) (hc : 0 < c)
    (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    smoothPerronKernel y c lam (N + 1) =
      lam⁻¹ * ∫ u in (0 : ℝ)..lam, smoothPerronKernel (y * Real.exp u) c lam N := by
  let μ_lam : Measure ℝ := volume.restrict (Set.Icc 0 lam)
  let μ_C : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => μ_lam)
  have : IsFiniteMeasure μ_lam :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => μ_lam) 0
  have hFub_int : Integrable (fun p : ℝ × (Fin N → ℝ) =>
      perronStep (y * Real.exp (p.1 + ∑ j, p.2 j))) (μ_lam.prod μ_C) :=
    (integrable_const (1 : ℝ)).mono (measurable_perronStep.comp (continuous_const.mul
      (Real.continuous_exp.comp (by fun_prop))).measurable).aestronglyMeasurable
      (.of_forall fun p => by
        rw [Real.norm_of_nonneg (perronStep_nonneg _), Real.norm_of_nonneg zero_le_one]
        exact perronStep_le_one _)
  rw [smoothPerronKernel_eq_average hy hc hlam (by omega), volume_pi_Icc,
    show ∫ u : Fin (N + 1) → ℝ, perronStep (y * Real.exp (∑ i, u i))
          ∂Measure.pi (fun _ : Fin (N + 1) => μ_lam) =
        ∫ p : ℝ × (Fin N → ℝ), perronStep (y * Real.exp (p.1 + ∑ j, p.2 j))
          ∂(μ_lam.prod μ_C) by
      rw [← hmp.symm.integral_comp']; congr 1; ext ⟨u₀, v⟩; simp [Fin.sum_univ_succ],
    MeasureTheory.integral_prod _ hFub_int]
  have hinner : ∀ u₀ : ℝ, ∫ v : Fin N → ℝ, perronStep (y * Real.exp (u₀ + ∑ j, v j)) ∂μ_C =
      lam ^ N * smoothPerronKernel (y * Real.exp u₀) c lam N := fun u₀ => by
    have havg := smoothPerronKernel_eq_average (mul_pos hy (Real.exp_pos u₀)) hc hlam hN
    rw [volume_pi_Icc] at havg
    rw [show (fun v : Fin N → ℝ => perronStep (y * Real.exp (u₀ + ∑ j, v j))) =
        fun v : Fin N → ℝ => perronStep ((y * Real.exp u₀) * Real.exp (∑ j, v j)) from
      funext fun v => by rw [Real.exp_add, mul_assoc]]
    field_simp [pow_ne_zero N hlam.ne'] at havg ⊢; linarith
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  rw [intervalIntegral.integral_of_le hlam.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  change (lam ^ (N + 1))⁻¹ * (lam ^ N * ∫ u in Set.Icc 0 lam,
      smoothPerronKernel (y * Real.exp u) c lam N) = _
  rw [pow_succ']; field_simp [hlam.ne', pow_ne_zero N hlam.ne']

/-! ### Difference-kernel integral identities -/

private theorem smoothPerronDiffIntegrand₁_eq {y c lam : ℝ} (hy : 0 < y) (N : ℕ) (t : ℝ) :
    ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
      (lam * ((c : ℂ) + t * Complex.I))) ^ N * (1 - Complex.exp (-((lam : ℂ) * (N : ℂ) *
      ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I)) =
    smoothPerronIntegrand y c lam N t -
      smoothPerronIntegrand (Real.exp (-lam * N) * y) c lam N t := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hexp : ((Real.exp (-lam * N) * y : ℝ) : ℂ) ^ s =
      Complex.exp (-((lam : ℂ) * (N : ℂ) * s)) * (y : ℂ) ^ s := by
    rw [mul_comm (Real.exp (-lam * N)) y, cpow_exp_mul_eq hy (-lam * N) s, mul_comm ((y : ℂ) ^ s)]
    congr 2; push_cast; ring
  rw [smoothPerronIntegrand_def, smoothPerronIntegrand_def]
  change (y : ℂ) ^ s * ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N *
      (1 - Complex.exp (-((lam : ℂ) * (N : ℂ) * s))) / s =
    (y : ℂ) ^ s * ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s -
      ((Real.exp (-lam * N) * y : ℝ) : ℂ) ^ s *
        ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s
  rw [hexp]; ring

/-- The difference integrand for the first smooth Perron inequality is integrable on `ℝ`. -/
theorem integrable_smoothPerronDiffIntegrand₁ {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Integrable fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
      ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
        (lam * ((c : ℂ) + t * Complex.I))) ^ N *
      (1 - Complex.exp (-((lam : ℂ) * (N : ℂ) * ((c : ℂ) + t * Complex.I)))) /
      ((c : ℂ) + t * Complex.I) := by
  simp_rw [smoothPerronDiffIntegrand₁_eq hy N]
  exact (integrable_smoothPerronIntegrand hy hc hlam hN).sub
    (integrable_smoothPerronIntegrand (mul_pos (Real.exp_pos (-lam * N)) hy) hc hlam hN)

/-- The difference-kernel integral of the first smooth Perron inequality equals the difference of
two `smoothPerronKernel` values. -/
theorem smoothPerronKernel_diff_one_eq_integral {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
        ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
          (lam * ((c : ℂ) + t * Complex.I))) ^ N * (1 - Complex.exp (-((lam : ℂ) * (N : ℂ) *
          ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I)).re =
      smoothPerronKernel y c lam N - smoothPerronKernel (Real.exp (-lam * N) * y) c lam N := by
  simp_rw [smoothPerronDiffIntegrand₁_eq hy N, Complex.sub_re]
  rw [integral_sub (integrable_smoothPerronIntegrand_re hy hc hlam hN)
      (integrable_smoothPerronIntegrand_re (mul_pos (Real.exp_pos (-lam * N)) hy) hc hlam hN),
    mul_sub, smoothPerronKernel_eq_integral_re, smoothPerronKernel_eq_integral_re]

/-- Complex-integral version of `smoothPerronKernel_diff_one_eq_integral`. -/
theorem complex_integral_smoothPerronDiff₁_eq {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
        ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
          (lam * ((c : ℂ) + t * Complex.I))) ^ N * (1 - Complex.exp (-((lam : ℂ) * (N : ℂ) *
          ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I) =
      ((smoothPerronKernel y c lam N -
        smoothPerronKernel (Real.exp (-lam * N) * y) c lam N : ℝ) : ℂ) := by
  simp_rw [smoothPerronDiffIntegrand₁_eq hy N]
  rw [integral_sub (integrable_smoothPerronIntegrand hy hc hlam hN)
      (integrable_smoothPerronIntegrand (mul_pos (Real.exp_pos (-lam * N)) hy) hc hlam hN),
    smul_sub, complex_integral_smoothPerronIntegrand_eq hy hc hlam hN,
    complex_integral_smoothPerronIntegrand_eq (mul_pos (Real.exp_pos (-lam * N)) hy) hc hlam hN,
    Complex.ofReal_sub]

private theorem smoothPerronDiffIntegrand₂_eq {y c lam : ℝ} (hy : 0 < y) (t : ℝ) :
    ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
      (lam * ((c : ℂ) + t * Complex.I))) * (Complex.exp (lam * ((c : ℂ) + t * Complex.I)) -
      Complex.exp (-((lam : ℂ) * ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I)) =
    smoothPerronIntegrand (Real.exp lam * y) c lam 1 t -
      smoothPerronIntegrand (Real.exp (-lam) * y) c lam 1 t := by
  let s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hexp₁ : ((Real.exp lam * y : ℝ) : ℂ) ^ s = Complex.exp ((lam : ℂ) * s) * (y : ℂ) ^ s := by
    rw [mul_comm (Real.exp lam) y, cpow_exp_mul_eq hy lam s, mul_comm ((y : ℂ) ^ s)]
  have hexp₂ : ((Real.exp (-lam) * y : ℝ) : ℂ) ^ s =
      Complex.exp (-((lam : ℂ) * s)) * (y : ℂ) ^ s := by
    rw [mul_comm (Real.exp (-lam)) y, cpow_exp_mul_eq hy (-lam) s, mul_comm ((y : ℂ) ^ s)]
    congr 2; push_cast; ring
  rw [smoothPerronIntegrand_def, smoothPerronIntegrand_def]
  change (y : ℂ) ^ s * ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) *
      (Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))) / s =
    ((Real.exp lam * y : ℝ) : ℂ) ^ s *
        ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ 1 / s -
      ((Real.exp (-lam) * y : ℝ) : ℂ) ^ s *
        ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ 1 / s
  rw [hexp₁, hexp₂, pow_one]; ring

/-- The difference integrand for the second smooth Perron inequality is integrable on `ℝ`. -/
theorem integrable_smoothPerronDiffIntegrand₂ {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) :
    Integrable fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
      ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) / (lam * ((c : ℂ) + t * Complex.I))) *
      (Complex.exp (lam * ((c : ℂ) + t * Complex.I)) -
        Complex.exp (-((lam : ℂ) * ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I) := by
  simp_rw [smoothPerronDiffIntegrand₂_eq hy]
  exact (integrable_smoothPerronIntegrand (mul_pos (Real.exp_pos lam) hy) hc hlam le_rfl).sub
    (integrable_smoothPerronIntegrand (mul_pos (Real.exp_pos (-lam)) hy) hc hlam le_rfl)

/-- The difference-kernel integral of the second smooth Perron inequality equals the difference of
two `smoothPerronKernel` values at order `1`. -/
theorem smoothPerronKernel_diff_two_eq_integral {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
        ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) / (lam * ((c : ℂ) + t * Complex.I))) *
        (Complex.exp (lam * ((c : ℂ) + t * Complex.I)) -
          Complex.exp (-((lam : ℂ) * ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I)).re =
      smoothPerronKernel (Real.exp lam * y) c lam 1 -
        smoothPerronKernel (Real.exp (-lam) * y) c lam 1 := by
  simp_rw [smoothPerronDiffIntegrand₂_eq hy, Complex.sub_re]
  rw [integral_sub (integrable_smoothPerronIntegrand_re (mul_pos (Real.exp_pos lam) hy) hc hlam
      le_rfl) (integrable_smoothPerronIntegrand_re (mul_pos (Real.exp_pos (-lam)) hy) hc hlam
      le_rfl), mul_sub, smoothPerronKernel_eq_integral_re, smoothPerronKernel_eq_integral_re]

/-- Complex-integral version of `smoothPerronKernel_diff_two_eq_integral`. -/
theorem complex_integral_smoothPerronDiff₂_eq {y c lam : ℝ} (hy : 0 < y) (hc : c ≠ 0)
    (hlam : lam ≠ 0) :
    (1 / (2 * Real.pi)) • ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
        ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) / (lam * ((c : ℂ) + t * Complex.I))) *
        (Complex.exp (lam * ((c : ℂ) + t * Complex.I)) -
          Complex.exp (-((lam : ℂ) * ((c : ℂ) + t * Complex.I)))) / ((c : ℂ) + t * Complex.I) =
      ((smoothPerronKernel (Real.exp lam * y) c lam 1 -
        smoothPerronKernel (Real.exp (-lam) * y) c lam 1 : ℝ) : ℂ) := by
  simp_rw [smoothPerronDiffIntegrand₂_eq hy]
  rw [integral_sub (integrable_smoothPerronIntegrand (mul_pos (Real.exp_pos lam) hy) hc hlam le_rfl)
      (integrable_smoothPerronIntegrand (mul_pos (Real.exp_pos (-lam)) hy) hc hlam le_rfl),
    smul_sub, complex_integral_smoothPerronIntegrand_eq (mul_pos (Real.exp_pos lam) hy) hc hlam
      le_rfl, complex_integral_smoothPerronIntegrand_eq (mul_pos (Real.exp_pos (-lam)) hy) hc hlam
      le_rfl, Complex.ofReal_sub]

/-! ### Bounds, monotonicity, and the smooth Perron inequalities -/

/-- The smoothed Perron kernel is nonnegative for `y > 0`, `c > 0`, `lam > 0`, and `N ≥ 1`. -/
theorem smoothPerronKernel_nonneg {y c lam : ℝ} (hy : 0 < y) (hc : 0 < c) (hlam : 0 < lam)
    {N : ℕ} (hN : 1 ≤ N) : 0 ≤ smoothPerronKernel y c lam N :=
  (smoothPerronKernel_eq_average hy hc hlam hN).symm ▸ mul_nonneg (inv_nonneg.2 (pow_nonneg
    hlam.le N)) (setIntegral_nonneg (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      fun _ _ => perronStep_nonneg _)

/-- The smoothed Perron kernel is at most `1` for `y > 0`, `c > 0`, `lam > 0`, and `N ≥ 1`. -/
theorem smoothPerronKernel_le_one {y c lam : ℝ} (hy : 0 < y) (hc : 0 < c) (hlam : 0 < lam)
    {N : ℕ} (hN : 1 ≤ N) : smoothPerronKernel y c lam N ≤ 1 := by
  have := isFiniteMeasure_cube lam N; rw [smoothPerronKernel_eq_average hy hc hlam hN]
  have hint := setIntegral_mono_on (integrableOn_perronStep_cube y lam N)
    (integrable_const (1 : ℝ)) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    fun _ _ => perronStep_le_one _
  rw [setIntegral_const_cube lam hlam.le N 1, mul_one] at hint
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 (pow_pos hlam N).le)).trans_eq
    (inv_mul_cancel₀ (pow_pos hlam N).ne')

/-- `smoothPerronKernel` is monotone in `y > 0`. -/
theorem smoothPerronKernel_mono {y₁ y₂ c lam : ℝ} (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hc : 0 < c)
    (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N) :
    smoothPerronKernel y₁ c lam N ≤ smoothPerronKernel y₂ c lam N := by
  rw [smoothPerronKernel_eq_average hy₁ hc hlam hN,
    smoothPerronKernel_eq_average (lt_of_lt_of_le hy₁ hy) hc hlam hN]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOn_perronStep_cube y₁ lam N)
    (integrableOn_perronStep_cube y₂ lam N) (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    fun _ _ => perronStep_mono (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le))
    (inv_nonneg.2 (pow_nonneg hlam.le N))

/-- Lower bound in the first smooth Perron inequality:
`\varphi(y) ≤ smoothPerronKernel y c lam N`. -/
theorem perronStep_le_smoothPerronKernel {y c lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 1 ≤ N)
    (hc : 0 < c) (hy : 0 < y) : perronStep y ≤ smoothPerronKernel y c lam N := by
  let cube := Set.univ.pi (fun _ : Fin N => Set.Icc 0 lam)
  have := isFiniteMeasure_cube lam N; rw [smoothPerronKernel_eq_average hy hc hlam hN]
  have hmono : ∫ _ in cube, perronStep y ≤ ∫ u in cube, perronStep (y * Real.exp (∑ i, u i)) :=
    setIntegral_mono_on (integrable_const _) (integrableOn_perronStep_cube y lam N)
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun u hu => perronStep_mono
        (le_mul_of_one_le_right hy.le (Real.one_le_exp (Finset.sum_nonneg (s := Finset.univ)
          fun i _ => (hu i (Set.mem_univ i)).1)))
  rw [setIntegral_const_cube lam hlam.le N (perronStep y)] at hmono
  have hle := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (pow_pos hlam N).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_pos hlam N).ne', one_mul] at hle

/-- Shifted upper bound in the first smooth Perron inequality:
`smoothPerronKernel (exp (-lam * N) * y) c lam N ≤ \varphi(y)`. -/
theorem smoothPerronKernel_exp_neg_le_perronStep {y c lam : ℝ} (hlam : 0 < lam) {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) (hy : 0 < y) :
    smoothPerronKernel (Real.exp (-lam * N) * y) c lam N ≤ perronStep y := by
  let cube := Set.univ.pi (fun _ : Fin N => Set.Icc 0 lam)
  have := isFiniteMeasure_cube lam N
  rw [smoothPerronKernel_eq_average (mul_pos (Real.exp_pos _) hy) hc hlam hN]
  have hmono : ∫ u in cube, perronStep ((Real.exp (-lam * N) * y) * Real.exp (∑ i, u i)) ≤
      ∫ _ in cube, perronStep y :=
    setIntegral_mono_on (integrableOn_perronStep_cube (Real.exp (-lam * N) * y) lam N)
      (integrable_const _) (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun u hu => by
        have hsum_le : ∑ i : Fin N, u i ≤ N * lam :=
          (Finset.sum_le_sum fun i _ => (hu i (Set.mem_univ i)).2).trans_eq (by simp)
        have hexp_le : Real.exp (-lam * N) * Real.exp (∑ i : Fin N, u i) ≤ 1 := by
          rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
        exact perronStep_mono ((show (Real.exp (-lam * N) * y) * Real.exp (∑ i, u i) =
          y * (Real.exp (-lam * N) * Real.exp (∑ i, u i)) by ring) ▸
          mul_le_of_le_one_right hy.le hexp_le)
  rw [setIntegral_const_cube lam hlam.le N (perronStep y)] at hmono
  have hle := mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (pow_pos hlam N).le)
  rwa [← mul_assoc, inv_mul_cancel₀ (pow_pos hlam N).ne', one_mul] at hle

/-- **First smooth Perron inequality** (kernel-difference form): for `lam > 0`, `N ≥ 1`, `c > 0`,
and `y > 0`, `0 ≤ smoothPerronKernel y c lam N - perronStep y ≤ smoothPerronKernel y c lam N -
smoothPerronKernel (exp (-lam * N) * y) c lam N`. -/
theorem perron_smooth_ineq_one {lam : ℝ} {N : ℕ} {c y : ℝ} (hlam : 0 < lam) (hN : 1 ≤ N)
    (hc : 0 < c) (hy : 0 < y) :
    0 ≤ smoothPerronKernel y c lam N - perronStep y ∧
      smoothPerronKernel y c lam N - perronStep y ≤
        smoothPerronKernel y c lam N - smoothPerronKernel (Real.exp (-lam * N) * y) c lam N :=
  ⟨sub_nonneg.2 (perronStep_le_smoothPerronKernel hlam hN hc hy),
    sub_le_sub_left (smoothPerronKernel_exp_neg_le_perronStep hlam hN hc hy) _⟩

/-- **First smooth Perron inequality** (explicit integral form). -/
theorem perron_smooth_ineq_one_integral {lam : ℝ} {N : ℕ} {c y : ℝ} (hlam : 0 < lam) (hN : 1 ≤ N)
    (hc : 0 < c) (hy : 0 < y) :
    0 ≤ (1 / (2 * Real.pi)) * (∫ t : ℝ, (((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
          ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
            (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I)).re) -
        perronStep y ∧
      (1 / (2 * Real.pi)) * (∫ t : ℝ, (((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
          ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
            (lam * ((c : ℂ) + t * Complex.I))) ^ N) / ((c : ℂ) + t * Complex.I)).re) -
        perronStep y ≤
        (1 / (2 * Real.pi)) * ∫ t : ℝ, ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
          ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
            (lam * ((c : ℂ) + t * Complex.I))) ^ N *
          (1 - Complex.exp (-((lam : ℂ) * (N : ℂ) * ((c : ℂ) + t * Complex.I)))) /
          ((c : ℂ) + t * Complex.I)).re := by
  change 0 ≤ smoothPerronKernel y c lam N - perronStep y ∧
    smoothPerronKernel y c lam N - perronStep y ≤ _
  rw [smoothPerronKernel_diff_one_eq_integral hy hc.ne' hlam.ne' hN]
  exact perron_smooth_ineq_one hlam hN hc hy

/-- **Second smooth Perron inequality** (kernel-difference form): for `lam > 0`, `c > 0`, and
`y > 0`, `0 ≤ perronStep (exp lam * y) - perronStep y ≤ smoothPerronKernel (exp lam * y) c lam 1 -
smoothPerronKernel (exp (-lam) * y) c lam 1`. -/
theorem perron_smooth_ineq_two {lam c y : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hy : 0 < y) :
    0 ≤ perronStep (Real.exp lam * y) - perronStep y ∧
      perronStep (Real.exp lam * y) - perronStep y ≤
        smoothPerronKernel (Real.exp lam * y) c lam 1 -
          smoothPerronKernel (Real.exp (-lam) * y) c lam 1 := by
  have h0 := perronStep_mono (le_mul_of_one_le_left hy.le (Real.one_le_exp hlam.le))
  have h1 := perronStep_le_smoothPerronKernel hlam le_rfl hc (mul_pos (Real.exp_pos lam) hy)
  have h2 := smoothPerronKernel_exp_neg_le_perronStep hlam le_rfl hc hy
  simp only [Nat.cast_one, mul_one] at h2
  exact ⟨sub_nonneg.2 h0, sub_le_sub h1 h2⟩

/-- **Second smooth Perron inequality** (explicit integral form). -/
theorem perron_smooth_ineq_two_integral {lam c y : ℝ} (hlam : 0 < lam) (hc : 0 < c)
    (hy : 0 < y) :
    0 ≤ perronStep (Real.exp lam * y) - perronStep y ∧
      perronStep (Real.exp lam * y) - perronStep y ≤
        (1 / (2 * Real.pi)) * ∫ t : ℝ, ((y : ℂ) ^ ((c : ℂ) + t * Complex.I) *
          ((Complex.exp (lam * ((c : ℂ) + t * Complex.I)) - 1) /
            (lam * ((c : ℂ) + t * Complex.I))) *
          (Complex.exp (lam * ((c : ℂ) + t * Complex.I)) -
            Complex.exp (-((lam : ℂ) * ((c : ℂ) + t * Complex.I)))) /
          ((c : ℂ) + t * Complex.I)).re := by
  rw [smoothPerronKernel_diff_two_eq_integral hy hc.ne' hlam.ne']
  exact perron_smooth_ineq_two hlam hc hy

end Papers.arxiv_1804_09847
