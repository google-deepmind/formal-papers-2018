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

public import Papers.arxiv_1804_09847.ModelKappa
public import Papers.arxiv_1804_09847.ModelSaddleTaylor
public import Papers.arxiv_1804_09847.ModelCharDecay
public import Papers.arxiv_1804_09847.SmoothPerron

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distribution of the Random Model: Smooth Perron Fubini Bridge and Saddle-Point Asymptotics

This module establishes the Fubini bridge for the smoothed Perron formula on the random Euler
product $L(1, \mathbb{X})$ and its lower-tail dual $\zeta_{\mathbb{A}}(2) / L(1, \mathbb{X})$,
together with `Theorem 4.1` (saddle-point tail asymptotics and shift continuity),
strict positivity of $\Phi_{\mathbb{X}}(\tau)$ and $\Psi_{\mathbb{X}}(\tau)$ for all $\tau > 0$,
and small-$\tau$ shift estimates, for Allysa Lumley, *Complex Moments and the distribution of
Values of $L(1, \chi_D)$ over Function Fields with Applications to Class Numbers*
(`arXiv:1804.09847`, Section 4.1).

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Pointwise Real

/-! ### 1. Elementary Analytic and Integral Helpers -/

section AnalyticHelpers

private lemma integrable_inv_sq_add_sq {c : ℝ} (hc : c ≠ 0) :
    Integrable fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹ := by
  refine ((integrable_inv_one_add_mul_sq (inv_ne_zero hc)).const_mul (c ^ 2)⁻¹).congr
    (Filter.Eventually.of_forall fun t => ?_)
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp

private lemma setIntegral_inv_sq_Ioi {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, (t ^ 2)⁻¹ = T⁻¹ := by
  have h1 : ∫ t in Set.Ioi T, t ^ (-2 : ℝ) = -T ^ (-2 + 1 : ℝ) / (-2 + 1 : ℝ) :=
    integral_Ioi_rpow_of_lt (by norm_num) hT
  have h2 : Set.EqOn (fun t : ℝ => (t ^ 2)⁻¹) (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi T) := by
    intro t ht
    have ht0 : 0 < t := hT.trans ht
    dsimp only
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi h2, h1]
  have : (-2 + 1 : ℝ) = -1 := by norm_num
  rw [this, Real.rpow_neg_one]; ring

private lemma set_abs_gt_eq_union (T : ℝ) :
    {t : ℝ | T < |t|} = Set.Iio (-T) ∪ Set.Ioi T := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl h

private lemma integrableOn_inv_sq_Ioi {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi T) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hT).congr_fun
    (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := hT.trans ht
  dsimp only
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]

private lemma neg_Ioi_eq_Iio (T : ℝ) : (-Set.Ioi T : Set ℝ) = Set.Iio (-T) := by
  ext t; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith

/-- Integrability of `(t ^ 2)⁻¹` on `{t | T < |t|}` for `T > 0`. -/
theorem integrableOn_inv_sq_abs_gt {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) {t : ℝ | T < |t|} := by
  have hint_neg : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iio (-T)) := by
    have hcomp := (integrableOn_inv_sq_Ioi hT).comp_neg
    rw [neg_Ioi_eq_Iio] at hcomp
    simpa [neg_sq] using hcomp
  rw [set_abs_gt_eq_union]; exact hint_neg.union (integrableOn_inv_sq_Ioi hT)

/-- Explicit value `∫_{|t| > T} t⁻² dt = 2 / T` for `T > 0`. -/
theorem setIntegral_inv_sq_abs_gt {T : ℝ} (hT : 0 < T) :
    ∫ t in {t : ℝ | T < |t|}, (t ^ 2)⁻¹ = 2 * T⁻¹ := by
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by simp at ht1 ht2; linarith
  have hint_pos := integrableOn_inv_sq_Ioi hT
  have hint_neg : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iio (-T)) := by
    have hcomp := hint_pos.comp_neg
    rw [neg_Ioi_eq_Iio] at hcomp; simpa [neg_sq] using hcomp
  have hneg_eq : ∫ t in Set.Iio (-T), (t ^ 2)⁻¹ = ∫ t in Set.Ioi T, (t ^ 2)⁻¹ := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioi T
    · have ht' : -t ∈ Set.Iio (-T) := by simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢; linarith
      rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht, neg_sq]
    · have ht' : -t ∉ Set.Iio (-T) := by simp only [Set.mem_Iio, Set.mem_Ioi] at ht ⊢; linarith
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  rw [set_abs_gt_eq_union, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos, hneg_eq,
    setIntegral_inv_sq_Ioi hT]; ring

/-- Elementary exponential decay bound `u ^ n * exp (-u) ≤ n!` for `u ≥ 0`. -/
theorem exp_neg_mul_pow_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ^ n * Real.exp (-u) ≤ (Nat.factorial n : ℝ) := by
  have h1 : u ^ n / (Nat.factorial n : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu n
  have hfpos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  have h2 := (div_le_iff₀ hfpos).mp h1
  linarith

/-- Elementary logarithm bound `log x ≤ α⁻¹ * x ^ α` for `x > 0`, `α > 0`. -/
theorem real_log_le_mul_rpow {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)]
  rw [Real.log_rpow hx] at h1
  rw [← div_eq_inv_mul, le_div_iff₀ hα]; linarith

/-- Tail bound for a centered Gaussian integral on `{t | T < |t|}`. -/
theorem gaussian_tail_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    ∫ t in {t : ℝ | T < |t|}, Real.exp (-a * t ^ 2) ≤
      Real.sqrt 2 * Real.exp (-(a / 2) * T ^ 2) * Real.sqrt (Real.pi / a) := by
  have hga : Integrable fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hbound : ∀ t ∈ {t : ℝ | T < |t|},
      Real.exp (-a * t ^ 2) ≤ Real.exp (-(a / 2) * T ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    intro t ht
    rw [← Real.exp_add]
    have ht2 : T ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ hT.le (le_of_lt ht) 2
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h1 : ∫ t in {t : ℝ | T < |t|}, Real.exp (-a * t ^ 2) ≤
      ∫ t in {t : ℝ | T < |t|},
        Real.exp (-(a / 2) * T ^ 2) * Real.exp (-(a / 2) * t ^ 2) :=
    setIntegral_mono_on (integrable_exp_neg_mul_sq ha).integrableOn
      (hga.const_mul _).integrableOn
      (measurableSet_lt measurable_const continuous_abs.measurable) hbound
  have h2 : ∫ t in {t : ℝ | T < |t|},
        Real.exp (-(a / 2) * T ^ 2) * Real.exp (-(a / 2) * t ^ 2) ≤
      ∫ t : ℝ, Real.exp (-(a / 2) * T ^ 2) * Real.exp (-(a / 2) * t ^ 2) :=
    setIntegral_le_integral (hga.const_mul _)
      (Filter.Eventually.of_forall fun t => by positivity)
  have h3 : ∫ t : ℝ, Real.exp (-(a / 2) * T ^ 2) * Real.exp (-(a / 2) * t ^ 2) =
      Real.sqrt 2 * Real.exp (-(a / 2) * T ^ 2) * Real.sqrt (Real.pi / a) := by
    rw [integral_const_mul, integral_gaussian (a / 2),
      show Real.pi / (a / 2) = 2 * (Real.pi / a) by ring, Real.sqrt_mul (by norm_num)]
    ring
  linarith

/-- Integrability of `t ^ 2 * exp (-a * t ^ 2)` on `ℝ` for `a > 0`. -/
theorem integrable_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => t ^ 2 * Real.exp (-a * t ^ 2)) volume := by
  have hga : Integrable fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by linarith)
  refine (hga.const_mul (2 / a)).mono (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h1 : (a / 2) * t ^ 2 * Real.exp (-((a / 2) * t ^ 2)) ≤ 1 := by
    simpa using exp_neg_mul_pow_le (by positivity : 0 ≤ (a / 2) * t ^ 2) 1
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a / 2) * t ^ 2)).le
  rw [one_mul, mul_assoc, ← Real.exp_add,
    show -((a / 2) * t ^ 2) + -(a / 2) * t ^ 2 = -a * t ^ 2 by ring] at hmul
  have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / a by positivity)
  have hsimp : (2 / a) * ((a / 2) * t ^ 2 * Real.exp (-a * t ^ 2)) =
      t ^ 2 * Real.exp (-a * t ^ 2) := by field_simp [ha.ne']
  linarith

/-- Upper bound for the second Gaussian moment `∫ t ^ 2 * exp (-a * t ^ 2) dt`. -/
theorem gaussian_sq_moment_le {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) ≤
      (2 * Real.sqrt 2 / a) * Real.sqrt (Real.pi / a) := by
  have hga : Integrable fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hpt : ∀ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) ≤
      (2 / a) * Real.exp (-(a / 2) * t ^ 2) := fun t => by
    have h1 : (a / 2) * t ^ 2 * Real.exp (-((a / 2) * t ^ 2)) ≤ 1 := by
      simpa using exp_neg_mul_pow_le (by positivity : 0 ≤ (a / 2) * t ^ 2) 1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(a / 2) * t ^ 2)).le
    rw [one_mul, mul_assoc, ← Real.exp_add,
      show -((a / 2) * t ^ 2) + -(a / 2) * t ^ 2 = -a * t ^ 2 by ring] at hmul
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / a by positivity)
    have hsimp : (2 / a) * ((a / 2) * t ^ 2 * Real.exp (-a * t ^ 2)) =
        t ^ 2 * Real.exp (-a * t ^ 2) := by field_simp [ha.ne']
    linarith
  calc ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2)
      ≤ ∫ t : ℝ, (2 / a) * Real.exp (-(a / 2) * t ^ 2) :=
        integral_mono (integrable_sq_mul_exp_neg_mul_sq ha) (hga.const_mul _) hpt
    _ = (2 * Real.sqrt 2 / a) * Real.sqrt (Real.pi / a) := by
        rw [integral_const_mul, integral_gaussian (a / 2),
          show Real.pi / (a / 2) = 2 * (Real.pi / a) by ring, Real.sqrt_mul (by norm_num)]
        ring

/-- Integrability of `|t| ^ 3 * exp (-a * t ^ 2)` on `ℝ` for `a > 0`. -/
theorem integrable_abs_cube_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => |t| ^ 3 * Real.exp (-a * t ^ 2)) volume := by
  have hga : Integrable fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by linarith)
  refine (hga.const_mul (5 / (a * Real.sqrt a))).mono (by fun_prop)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  set u : ℝ := Real.sqrt a * |t|
  have hu2 : u ^ 2 = a * t ^ 2 := by
    dsimp only [u]; rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
  have h1 : u ^ 2 / 2 * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    simpa using exp_neg_mul_pow_le (by positivity : 0 ≤ u ^ 2 / 2) 1
  have h2 : (u ^ 2 / 2) ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 2 := by
    simpa using exp_neg_mul_pow_le (by positivity : 0 ≤ u ^ 2 / 2) 2
  have hu3 : u ^ 3 ≤ (u ^ 2 + u ^ 4) / 2 := by
    nlinarith [sq_nonneg (u - 1), sq_nonneg u]
  have hprod : u ^ 3 * Real.exp (-(u ^ 2 / 2)) ≤ 5 := by
    calc u ^ 3 * Real.exp (-(u ^ 2 / 2))
        ≤ ((u ^ 2 + u ^ 4) / 2) * Real.exp (-(u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hu3 (Real.exp_pos _).le
      _ = (u ^ 2 / 2 * Real.exp (-(u ^ 2 / 2))) +
            2 * ((u ^ 2 / 2) ^ 2 * Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 5 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(a / 2) * t ^ 2)).le
  rw [mul_assoc, ← Real.exp_add, hu2,
    show -(a * t ^ 2 / 2) + -(a / 2) * t ^ 2 = -a * t ^ 2 by ring] at hmul
  have hu3_eq : u ^ 3 = (a * Real.sqrt a) * |t| ^ 3 := by
    dsimp only [u]; rw [mul_pow, show Real.sqrt a ^ 3 = Real.sqrt a ^ 2 * Real.sqrt a by ring,
      Real.sq_sqrt ha.le]
  rw [hu3_eq] at hmul
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a * Real.sqrt a)]; linarith

/-- Upper bound for the third absolute Gaussian moment `∫ |t| ^ 3 * exp (-a * t ^ 2) dt`. -/
theorem gaussian_cube_moment_le {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, |t| ^ 3 * Real.exp (-a * t ^ 2) ≤
      (5 * Real.sqrt 2 / (a * Real.sqrt a)) * Real.sqrt (Real.pi / a) := by
  have hga : Integrable fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by linarith)
  have hpt : ∀ t : ℝ, |t| ^ 3 * Real.exp (-a * t ^ 2) ≤
      (5 / (a * Real.sqrt a)) * Real.exp (-(a / 2) * t ^ 2) := fun t => by
    set u : ℝ := Real.sqrt a * |t|
    have hu2 : u ^ 2 = a * t ^ 2 := by
      dsimp only [u]; rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
    have h1 : u ^ 2 / 2 * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
      simpa using exp_neg_mul_pow_le (by positivity : 0 ≤ u ^ 2 / 2) 1
    have h2 : (u ^ 2 / 2) ^ 2 * Real.exp (-(u ^ 2 / 2)) ≤ 2 := by
      simpa using exp_neg_mul_pow_le (by positivity : 0 ≤ u ^ 2 / 2) 2
    have hu3 : u ^ 3 ≤ (u ^ 2 + u ^ 4) / 2 := by
      nlinarith [sq_nonneg (u - 1), sq_nonneg u]
    have hprod : u ^ 3 * Real.exp (-(u ^ 2 / 2)) ≤ 5 := by
      calc u ^ 3 * Real.exp (-(u ^ 2 / 2))
          ≤ ((u ^ 2 + u ^ 4) / 2) * Real.exp (-(u ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hu3 (Real.exp_pos _).le
        _ = (u ^ 2 / 2 * Real.exp (-(u ^ 2 / 2))) +
              2 * ((u ^ 2 / 2) ^ 2 * Real.exp (-(u ^ 2 / 2))) := by ring
        _ ≤ 5 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(a / 2) * t ^ 2)).le
    rw [mul_assoc, ← Real.exp_add, hu2,
      show -(a * t ^ 2 / 2) + -(a / 2) * t ^ 2 = -a * t ^ 2 by ring] at hmul
    have hu3_eq : u ^ 3 = (a * Real.sqrt a) * |t| ^ 3 := by
      dsimp only [u]; rw [mul_pow, show Real.sqrt a ^ 3 = Real.sqrt a ^ 2 * Real.sqrt a by ring,
        Real.sq_sqrt ha.le]
    rw [hu3_eq] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < a * Real.sqrt a)]; linarith
  calc ∫ t : ℝ, |t| ^ 3 * Real.exp (-a * t ^ 2)
      ≤ ∫ t : ℝ, (5 / (a * Real.sqrt a)) * Real.exp (-(a / 2) * t ^ 2) :=
        integral_mono (integrable_abs_cube_mul_exp_neg_mul_sq ha) (hga.const_mul _) hpt
    _ = (5 * Real.sqrt 2 / (a * Real.sqrt a)) * Real.sqrt (Real.pi / a) := by
        rw [integral_const_mul, integral_gaussian (a / 2),
          show Real.pi / (a / 2) = 2 * (Real.pi / a) by ring, Real.sqrt_mul (by norm_num)]
        ring

/-- Uniform bound on `‖(exp w - 1) / w‖` in a half-plane `w.re ≤ B`. -/
theorem norm_exp_sub_one_div_le_of_re_le {w : ℂ} {B : ℝ}
    (hw : w ≠ 0) (hre : w.re ≤ B) :
    ‖(Complex.exp w - 1) / w‖ ≤ max 2 (Real.exp B + 1) := by
  rw [norm_div]
  rcases le_total ‖w‖ 1 with hle | hgt
  · have h1 := Complex.norm_exp_sub_one_le hle
    exact ((div_le_iff₀ (norm_pos_iff.mpr hw)).mpr h1).trans (le_max_left _ _)
  · have h1 : ‖Complex.exp w - 1‖ ≤ Real.exp B + 1 :=
      (norm_sub_le _ _).trans (by
        rw [Complex.norm_exp, norm_one]; linarith [Real.exp_le_exp.mpr hre])
    exact ((div_le_iff₀ (norm_pos_iff.mpr hw)).mpr
      (h1.trans (le_mul_of_one_le_right (by positivity) hgt))).trans (le_max_right _ _)

/-- Uniform bound on `‖(exp w - exp (-w)) / w‖` in a vertical strip `|w.re| ≤ B`. -/
theorem norm_exp_sub_exp_neg_div_le_of_abs_re_le {w : ℂ} {B : ℝ}
    (hw : w ≠ 0) (hre : |w.re| ≤ B) :
    ‖(Complex.exp w - Complex.exp (-w)) / w‖ ≤ max 4 (2 * Real.exp B) := by
  rw [norm_div]
  have hre1 : w.re ≤ B := (le_abs_self _).trans hre
  have hre2 : (-w).re ≤ B := by simpa using (neg_le_abs w.re).trans hre
  rcases le_total ‖w‖ 1 with hle | hgt
  · have h1 := Complex.norm_exp_sub_one_le hle
    have h2 : ‖Complex.exp (-w) - 1‖ ≤ 2 * ‖w‖ := by
      simpa using Complex.norm_exp_sub_one_le (x := -w) (by simpa using hle)
    have h3 : ‖Complex.exp w - Complex.exp (-w)‖ ≤ 4 * ‖w‖ := by
      have : Complex.exp w - Complex.exp (-w) = (Complex.exp w - 1) - (Complex.exp (-w) - 1) := by
        ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    exact ((div_le_iff₀ (norm_pos_iff.mpr hw)).mpr h3).trans (le_max_left _ _)
  · have h1 : ‖Complex.exp w - Complex.exp (-w)‖ ≤ 2 * Real.exp B :=
      (norm_sub_le _ _).trans (by
        rw [Complex.norm_exp, Complex.norm_exp]
        linarith [Real.exp_le_exp.mpr hre1, Real.exp_le_exp.mpr hre2])
    exact ((div_le_iff₀ (norm_pos_iff.mpr hw)).mpr
      (h1.trans (le_mul_of_one_le_right (by positivity) hgt))).trans (le_max_right _ _)

private lemma cpow_div_pos_eq {x A : ℝ} (hx : 0 < x) (hA : 0 < A) (s : ℂ) :
    ((x / A : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (A : ℂ) ^ (-s) := by
  have hxA : 0 < x / A := div_pos hx hA
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxA.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'),
    ← Complex.ofReal_log hxA.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hA.le,
    Real.log_div hx.ne' hA.ne', ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_ofReal_cpow_neg {A : ℝ} (hA : 0 < A) (c t : ℝ) :
    ‖(A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ = A ^ (-c) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]; simp

end AnalyticHelpers

/-! ### 2. Fubini Bridge for Smooth Perron on Positive Random Variables -/

section FubiniBridge

variable {Fq : Type*} [Field Fq]

private lemma tailProb_eq_integral_perronStep {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y)
    {A : ℝ} (hA : 0 < A) :
    (randSpaceMeasure Fq).real {ω | A < Y ω} =
      ∫ ω, perronStep (Y ω / A) ∂(randSpaceMeasure Fq) := by
  have hset : {ω | A < Y ω} = {ω | 1 < Y ω / A} := by
    ext ω; simp only [Set.mem_ofPred_eq, one_lt_div hA]
  have hmeas : MeasurableSet {ω | 1 < Y ω / A} :=
    measurableSet_lt measurable_const (hY_meas.div_const A)
  have hfun : (fun ω => perronStep (Y ω / A)) =
      {ω | 1 < Y ω / A}.indicator (fun _ => (1 : ℝ)) := by
    ext ω; simp [perronStep_def, Set.indicator_apply]
  rw [hset, hfun, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]

private lemma integrable_smoothPerronIntegrand_prod {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    Integrable
      (fun p : ℝ × RandOmega Fq => smoothPerronIntegrand (Y p.2 / A) c lam N p.1)
      (volume.prod (randSpaceMeasure Fq)) := by
  have hmeas_Y2 : Measurable (fun p : ℝ × RandOmega Fq => ((Y p.2 / A : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((hY_meas.div_const A).comp measurable_snd)
  have hmeas_s : Measurable (fun p : ℝ × RandOmega Fq => (c : ℂ) + (p.1 : ℂ) * Complex.I) :=
    measurable_const.add ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul_const _)
  have hmeas_cpow : Measurable
      (fun p : ℝ × RandOmega Fq =>
        ((Y p.2 / A : ℝ) : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * Complex.I)) :=
    hmeas_Y2.pow hmeas_s
  have hmeas_ker : Measurable (fun p : ℝ × RandOmega Fq =>
      ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (p.1 : ℂ) * Complex.I)) - 1) /
        ((lam : ℂ) * ((c : ℂ) + (p.1 : ℂ) * Complex.I))) ^ N /
        ((c : ℂ) + (p.1 : ℂ) * Complex.I)) :=
    (((Complex.continuous_exp.measurable.comp (measurable_const.mul hmeas_s)).sub measurable_const
      |>.div (measurable_const.mul hmeas_s)).pow_const N).div hmeas_s
  have hmeas_full : Measurable
      (fun p : ℝ × RandOmega Fq => smoothPerronIntegrand (Y p.2 / A) c lam N p.1) := by
    have heq : (fun p : ℝ × RandOmega Fq => smoothPerronIntegrand (Y p.2 / A) c lam N p.1) =
        fun p => (((Y p.2 / A : ℝ) : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * Complex.I)) *
          (((Complex.exp ((lam : ℂ) * ((c : ℂ) + (p.1 : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (p.1 : ℂ) * Complex.I))) ^ N /
            ((c : ℂ) + (p.1 : ℂ) * Complex.I)) := by
      ext p; simp [smoothPerronIntegrand_def, mul_div_assoc]
    rw [heq]; exact hmeas_cpow.mul hmeas_ker
  set K : ℝ := A ^ (-c) * (Real.exp (lam * c) + 1) ^ N / (|lam| ^ N * |c| ^ (N - 1))
  have hK_nn : 0 ≤ K := by positivity
  have hprod_int : Integrable (fun p : ℝ × RandOmega Fq => K * (c ^ 2 + p.1 ^ 2)⁻¹ * Y p.2 ^ c)
      (volume.prod (randSpaceMeasure Fq)) := by
    have h1 : Integrable (fun t : ℝ => K * (c ^ 2 + t ^ 2)⁻¹) volume :=
      (integrable_inv_sq_add_sq hc.ne').const_mul K
    exact h1.mul_prod hY_int
  refine hprod_int.mono hmeas_full.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have hy_pos : 0 < Y p.2 / A := div_pos (hY_pos p.2) hA
  set s : ℂ := (c : ℂ) + (p.1 : ℂ) * Complex.I
  have hs_sq : ‖s‖ ^ 2 = c ^ 2 + p.1 ^ 2 := by
    rw [show ‖s‖ = Real.sqrt (c ^ 2 + p.1 ^ 2) by simpa [s] using Complex.norm_add_mul_I c p.1,
      Real.sq_sqrt (by positivity)]
  have hc_le : |c| ≤ ‖s‖ := by simpa [s] using Complex.abs_re_le_norm s
  have hnorm_num : ‖Complex.exp ((lam : ℂ) * s) - 1‖ ≤ Real.exp (lam * c) + 1 :=
    (norm_sub_le _ _).trans (by rw [Complex.norm_exp, norm_one]; simp [s])
  have hpow : |c| ^ (N - 1) * (c ^ 2 + p.1 ^ 2) ≤ ‖s‖ ^ (N + 1) := by
    rw [show N + 1 = (N - 1) + 2 by omega, pow_add, hs_sq]; gcongr
  have hAY_nn : 0 ≤ A ^ (-c) * Y p.2 ^ c :=
    mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg (hY_pos p.2).le _)
  rw [Real.norm_of_nonneg (by
    exact mul_nonneg (mul_nonneg hK_nn (by positivity)) (Real.rpow_nonneg (hY_pos p.2).le c))]
  rw [smoothPerronIntegrand_def]
  change ‖((Y p.2 / A : ℝ) : ℂ) ^ s *
      ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s‖ ≤ _
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, norm_pow, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, show s.re = c by simp [s], div_pow, mul_pow,
    Real.div_rpow (hY_pos p.2).le hA.le c,
    show (Y p.2 ^ c / A ^ c) = A ^ (-c) * Y p.2 ^ c by
      rw [Real.rpow_neg hA.le, div_eq_mul_inv, mul_comm],
    show A ^ (-c) * Y p.2 ^ c * (‖Complex.exp ((lam : ℂ) * s) - 1‖ ^ N /
        (|lam| ^ N * ‖s‖ ^ N)) / ‖s‖ =
      A ^ (-c) * Y p.2 ^ c * ‖Complex.exp ((lam : ℂ) * s) - 1‖ ^ N /
        (|lam| ^ N * ‖s‖ ^ (N + 1)) by rw [pow_succ]; ring]
  have hle1 : A ^ (-c) * Y p.2 ^ c * ‖Complex.exp ((lam : ℂ) * s) - 1‖ ^ N /
        (|lam| ^ N * ‖s‖ ^ (N + 1)) ≤
      A ^ (-c) * Y p.2 ^ c * (Real.exp (lam * c) + 1) ^ N /
        (|lam| ^ N * (|c| ^ (N - 1) * (c ^ 2 + p.1 ^ 2))) :=
    div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_num N) hAY_nn)
      (by positivity) (by gcongr)
  have hlam0 : |lam| ≠ 0 := abs_ne_zero.mpr hlam.ne'
  have hc0 : |c| ≠ 0 := abs_ne_zero.mpr hc.ne'
  have hsq0 : c ^ 2 + p.1 ^ 2 ≠ 0 := by positivity
  exact hle1.trans_eq (by dsimp only [K]; field_simp)

private lemma integral_smoothPerronKernel_eq {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    ∫ ω, smoothPerronKernel (Y ω / A) c lam N ∂(randSpaceMeasure Fq) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re := by
  have hprod := integrable_smoothPerronIntegrand_prod hY_meas hY_pos hc hlam hN hA hY_int
  have hprod_re : Integrable
      (fun p : ℝ × RandOmega Fq => (smoothPerronIntegrand (Y p.2 / A) c lam N p.1).re)
      (volume.prod (randSpaceMeasure Fq)) :=
    Complex.reCLM.integrable_comp hprod
  have hswap := MeasureTheory.integral_integral_swap (μ := volume) (ν := randSpaceMeasure Fq)
    (f := fun t ω => (smoothPerronIntegrand (Y ω / A) c lam N t).re) hprod_re
  have hstep1 : ∫ ω, smoothPerronKernel (Y ω / A) c lam N ∂(randSpaceMeasure Fq) =
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ∫ ω, (smoothPerronIntegrand (Y ω / A) c lam N t).re ∂(randSpaceMeasure Fq) := by
    simp_rw [smoothPerronKernel_eq_integral_re, integral_const_mul, hswap]
  rw [hstep1]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  set K_t : ℂ := (A : ℂ) ^ (-s) *
    ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s
  have hfac : ∀ ω, smoothPerronIntegrand (Y ω / A) c lam N t = (Y ω : ℂ) ^ s * K_t := fun ω => by
    rw [smoothPerronIntegrand_def, cpow_div_pos_eq (hY_pos ω) hA s]
    dsimp only [K_t]; ring
  have hint_Ycpow : Integrable (fun ω => (Y ω : ℂ) ^ s) (randSpaceMeasure Fq) := by
    refine hY_int.mono
      ((Complex.continuous_ofReal.measurable.comp hY_meas).pow
        measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hY_pos ω), Real.norm_of_nonneg
      (Real.rpow_nonneg (hY_pos ω).le c)]
    simp [s]
  have hint_t : Integrable (fun ω => smoothPerronIntegrand (Y ω / A) c lam N t)
      (randSpaceMeasure Fq) := by
    simp_rw [hfac]; exact hint_Ycpow.mul_const K_t
  have hre_comm := Complex.reCLM.integral_comp_comm hint_t
  change ∫ ω, (smoothPerronIntegrand (Y ω / A) c lam N t).re ∂(randSpaceMeasure Fq) =
    (∫ ω, smoothPerronIntegrand (Y ω / A) c lam N t ∂(randSpaceMeasure Fq)).re at hre_comm
  dsimp only; rw [hre_comm]
  simp_rw [hfac, integral_mul_const]
  dsimp only [K_t]; congr 1; ring

private lemma integrable_smoothPerronKernel_of_pos {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    Integrable (fun ω => smoothPerronKernel (Y ω / A) c lam N) (randSpaceMeasure Fq) := by
  have hprod_re : Integrable
      (fun p : ℝ × RandOmega Fq => (smoothPerronIntegrand (Y p.2 / A) c lam N p.1).re)
      (volume.prod (randSpaceMeasure Fq)) :=
    Complex.reCLM.integrable_comp
      (integrable_smoothPerronIntegrand_prod hY_meas hY_pos hc hlam hN hA hY_int)
  have hint := hprod_re.integral_prod_right
  simpa only [smoothPerronKernel_eq_integral_re] using hint.const_mul (1 / (2 * Real.pi))

private lemma integrable_perronStep_div {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (A : ℝ) :
    Integrable (fun ω => perronStep (Y ω / A)) (randSpaceMeasure Fq) := by
  refine (integrable_const (1 : ℝ)).mono
    (measurable_perronStep.comp (hY_meas.div_const A)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (perronStep_nonneg _), Real.norm_of_nonneg zero_le_one]
  exact perronStep_le_one _

/-- Upper smooth Perron integral bound for a general positive random variable `Y`. -/
theorem tailProb_le_smoothPerron_integral {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    (randSpaceMeasure Fq).real {ω | A < Y ω} ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re := by
  rw [tailProb_eq_integral_perronStep hY_meas hA,
    ← integral_smoothPerronKernel_eq hY_meas hY_pos hc hlam hN hA hY_int]
  exact integral_mono (integrable_perronStep_div hY_meas A)
    (integrable_smoothPerronKernel_of_pos hY_meas hY_pos hc hlam hN hA hY_int)
    fun ω => perronStep_le_smoothPerronKernel hlam hN hc (div_pos (hY_pos ω) hA)

/-- Lower smooth Perron integral bound for a general positive random variable `Y`. -/
theorem smoothPerron_integral_le_tailProb {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (randSpaceMeasure Fq).real {ω | Real.exp (-lam * (N : ℝ)) * A < Y ω} := by
  have hA' : 0 < Real.exp (-lam * (N : ℝ)) * A := mul_pos (Real.exp_pos _) hA
  rw [← integral_smoothPerronKernel_eq hY_meas hY_pos hc hlam hN hA hY_int,
    tailProb_eq_integral_perronStep hY_meas hA']
  refine integral_mono
    (integrable_smoothPerronKernel_of_pos hY_meas hY_pos hc hlam hN hA hY_int)
    (integrable_perronStep_div hY_meas _) fun ω => ?_
  have heq : Y ω / A = Real.exp (-lam * (N : ℝ)) * (Y ω / (Real.exp (-lam * (N : ℝ)) * A)) := by
    have hne : Real.exp (-lam * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne, hA.ne']
  rw [heq]
  exact smoothPerronKernel_exp_neg_le_perronStep hlam hN hc (div_pos (hY_pos ω) hA')

/-- Integrability of the real part of the Fubini smooth Perron moment integrand. -/
theorem integrable_smoothPerron_moment_re {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    Integrable (fun t : ℝ =>
      ((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
        ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re) volume := by
  have hpr := (Complex.reCLM.integrable_comp
    (integrable_smoothPerronIntegrand_prod hY_meas hY_pos hc hlam hN hA hY_int))
    |>.integral_prod_left
  refine hpr.congr (Filter.Eventually.of_forall fun t => ?_)
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  set K_t : ℂ := (A : ℂ) ^ (-s) *
    ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ N / s
  have hfac : ∀ ω, smoothPerronIntegrand (Y ω / A) c lam N t = (Y ω : ℂ) ^ s * K_t := fun ω => by
    rw [smoothPerronIntegrand_def, cpow_div_pos_eq (hY_pos ω) hA s]; dsimp only [K_t]; ring
  have hint_Ycpow : Integrable (fun ω => (Y ω : ℂ) ^ s) (randSpaceMeasure Fq) :=
    hY_int.mono ((Complex.continuous_ofReal.measurable.comp hY_meas).pow
      measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hY_pos ω),
          Real.norm_of_nonneg (Real.rpow_nonneg (hY_pos ω).le c)]; simp [s])
  have hint_t : Integrable (fun ω => smoothPerronIntegrand (Y ω / A) c lam N t)
      (randSpaceMeasure Fq) := by
    simp_rw [hfac]; exact hint_Ycpow.mul_const K_t
  have hre_comm := Complex.reCLM.integral_comp_comm hint_t
  change ∫ ω, (smoothPerronIntegrand (Y ω / A) c lam N t).re ∂(randSpaceMeasure Fq) =
    (∫ ω, smoothPerronIntegrand (Y ω / A) c lam N t ∂(randSpaceMeasure Fq)).re at hre_comm
  dsimp only; change ∫ ω, (smoothPerronIntegrand (Y ω / A) c lam N t).re ∂(randSpaceMeasure Fq) = _
  rw [hre_comm]; simp_rw [hfac, integral_mul_const]; dsimp only [K_t]; congr 1; ring

/-- `AEStronglyMeasurable` of `t ↦ ∫ ω, (Y ω : ℂ) ^ (c + i t)` on `ℝ`. -/
theorem aestronglyMeasurable_moment_cpow {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c : ℝ} (hc : 0 < c) (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    AEStronglyMeasurable
      (fun t : ℝ => ∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq))
      volume := by
  have hprod_one : Integrable
      (fun p : ℝ × RandOmega Fq => (((c ^ 2 + p.1 ^ 2)⁻¹ : ℝ) : ℂ) *
        (Y p.2 : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * Complex.I))
      (volume.prod (randSpaceMeasure Fq)) := by
    have hmeas_inv : Measurable fun p : ℝ × RandOmega Fq => (c ^ 2 + p.1 ^ 2)⁻¹ :=
      (measurable_const.add (measurable_fst.pow_const 2)).inv
    have hmeas_f : Measurable (fun p : ℝ × RandOmega Fq => (((c ^ 2 + p.1 ^ 2)⁻¹ : ℝ) : ℂ) *
        (Y p.2 : ℂ) ^ ((c : ℂ) + (p.1 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.measurable.comp hmeas_inv).mul
        ((Complex.continuous_ofReal.measurable.comp (hY_meas.comp measurable_snd)).pow
          (measurable_const.add
            ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul_const _)))
    refine ((integrable_inv_sq_add_sq hc.ne').mul_prod hY_int).mono
      hmeas_f.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (hY_pos p.2),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hY_pos p.2).le c))]
    simp
  have h1 := hprod_one.integral_prod_left.aestronglyMeasurable
  have heq : (fun t : ℝ => ∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
        ∂(randSpaceMeasure Fq)) =
      fun t => ((c ^ 2 + t ^ 2 : ℝ) : ℂ) *
        ∫ ω, (((c ^ 2 + t ^ 2)⁻¹ : ℝ) : ℂ) *
          (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq) := by
    ext t; rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity : c ^ 2 + t ^ 2 ≠ 0), Complex.ofReal_one, one_mul]
  rw [heq]
  exact (Complex.continuous_ofReal.comp
    (continuous_const.add (continuous_id.pow 2))).aestronglyMeasurable.mul h1

/-- Smooth Perron difference bound for a general positive random variable `Y`. -/
theorem tailProb_sub_le_smoothPerron_diff {Y : RandOmega Fq → ℝ}
    (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {c lam A : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hA : 0 < A)
    (hY_int : Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq)) :
    (randSpaceMeasure Fq).real {ω | Real.exp (-lam) * A < Y ω} -
        (randSpaceMeasure Fq).real {ω | A < Y ω} ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ *
          A ^ (-c) *
          ‖((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
              ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) *
            (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
              Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) /
            ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hAm : 0 < Real.exp (-lam) * A := mul_pos (Real.exp_pos _) hA
  have hAp : 0 < Real.exp lam * A := mul_pos (Real.exp_pos _) hA
  have h1 := tailProb_eq_integral_perronStep hY_meas hAm
  have h2 := tailProb_eq_integral_perronStep hY_meas hA
  have hstep : ∫ ω, (perronStep (Y ω / (Real.exp (-lam) * A)) - perronStep (Y ω / A))
      ∂(randSpaceMeasure Fq) ≤
      ∫ ω, (smoothPerronKernel (Y ω / (Real.exp (-lam) * A)) c lam 1 -
        smoothPerronKernel (Y ω / (Real.exp lam * A)) c lam 1) ∂(randSpaceMeasure Fq) := by
    refine integral_mono
      ((integrable_perronStep_div hY_meas _).sub (integrable_perronStep_div hY_meas _))
      ((integrable_smoothPerronKernel_of_pos hY_meas hY_pos hc hlam le_rfl hAm hY_int).sub
        (integrable_smoothPerronKernel_of_pos hY_meas hY_pos hc hlam le_rfl hAp hY_int))
      fun ω => ?_
    have he1 : Y ω / (Real.exp (-lam) * A) = Real.exp lam * (Y ω / A) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos lam).ne', hA.ne']
    have he2 : Y ω / (Real.exp lam * A) = Real.exp (-lam) * (Y ω / A) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos lam).ne', hA.ne']
    rw [he1, he2]
    exact (perron_smooth_ineq_two hlam hc (div_pos (hY_pos ω) hA)).2
  rw [h1, h2, ← integral_sub (integrable_perronStep_div hY_meas _)
    (integrable_perronStep_div hY_meas _)]
  refine hstep.trans ?_
  rw [integral_sub
    (integrable_smoothPerronKernel_of_pos hY_meas hY_pos hc hlam le_rfl hAm hY_int)
    (integrable_smoothPerronKernel_of_pos hY_meas hY_pos hc hlam le_rfl hAp hY_int),
    integral_smoothPerronKernel_eq hY_meas hY_pos hc hlam le_rfl hAm hY_int,
    integral_smoothPerronKernel_eq hY_meas hY_pos hc hlam le_rfl hAp hY_int, ← mul_sub]
  have hint_m := integrable_smoothPerron_moment_re hY_meas hY_pos hc hlam le_rfl hAm hY_int
  have hint_p := integrable_smoothPerron_moment_re hY_meas hY_pos hc hlam le_rfl hAp hY_int
  have hm_meas := aestronglyMeasurable_moment_cpow hY_meas hY_pos hc hY_int
  have hker_cont : Continuous fun t : ℝ =>
      ‖((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) *
        (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) /
        ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have hline : Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hline_ne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h =>
      hc.ne' (by simpa using congrArg Complex.re h)
    have h1 : Continuous fun t : ℝ =>
        (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      ((Complex.continuous_exp.comp (continuous_const.mul hline)).sub continuous_const).div
        (continuous_const.mul hline) fun t =>
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (hline_ne t)
    have h2 : Continuous fun t : ℝ =>
        Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) :=
      (Complex.continuous_exp.comp (continuous_const.mul hline)).sub
        (Complex.continuous_exp.comp (continuous_const.mul hline).neg)
    exact ((h1.mul h2).div hline hline_ne).norm
  have hint_rhs : Integrable (fun t : ℝ =>
      ‖∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ *
        A ^ (-c) *
        ‖((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) *
          (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
            Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) /
          ((c : ℂ) + (t : ℂ) * Complex.I)‖) volume := by
    set M : ℝ := ∫ ω, Y ω ^ c ∂(randSpaceMeasure Fq)
    have hM_nn : 0 ≤ M := integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le c
    set C_dom : ℝ := M * A ^ (-c) * (Real.exp (lam * c) + 1) * (Real.exp (lam * c) + 1) / lam
    refine ((integrable_inv_sq_add_sq hc.ne').const_mul C_dom).mono
      ((hm_meas.norm.mul_const _).mul hker_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hs_sq : ‖s‖ ^ 2 = c ^ 2 + t ^ 2 := by
      rw [show ‖s‖ = Real.sqrt (c ^ 2 + t ^ 2) by simpa [s] using Complex.norm_add_mul_I c t,
        Real.sq_sqrt (by positivity)]
    have hm_le : ‖∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ ≤ M := by
      calc ‖∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖
          ≤ ∫ ω, ‖(Y ω : ℂ) ^ s‖ ∂(randSpaceMeasure Fq) := norm_integral_le_integral_norm _
        _ = M := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            dsimp only; rw [Complex.norm_cpow_eq_rpow_re_of_pos (hY_pos ω)]; simp [s]
    have hnum1 : ‖Complex.exp ((lam : ℂ) * s) - 1‖ ≤ Real.exp (lam * c) + 1 :=
      (norm_sub_le _ _).trans (by rw [Complex.norm_exp, norm_one]; simp [s])
    have hnum2 : ‖Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))‖ ≤
        Real.exp (lam * c) + 1 :=
      (norm_sub_le _ _).trans (by
        rw [Complex.norm_exp, Complex.norm_exp]
        have hre1 : ((lam : ℂ) * s).re = lam * c := by simp [s]
        have hre2 : (-((lam : ℂ) * s)).re = -(lam * c) := by simp [s]
        rw [hre1, hre2]
        linarith [Real.exp_le_one_iff.mpr (show -(lam * c) ≤ 0 by nlinarith)])
    have hker : ‖((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) *
          (Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))) / s‖ ≤
        (Real.exp (lam * c) + 1) * (Real.exp (lam * c) + 1) / lam * (c ^ 2 + t ^ 2)⁻¹ := by
      rw [norm_div, norm_mul, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam.le]
      have heq : ‖Complex.exp ((lam : ℂ) * s) - 1‖ / (lam * ‖s‖) *
            ‖Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))‖ / ‖s‖ =
          ‖Complex.exp ((lam : ℂ) * s) - 1‖ *
            ‖Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))‖ /
            (lam * ‖s‖ ^ 2) := by ring
      rw [heq, hs_sq]
      calc ‖Complex.exp ((lam : ℂ) * s) - 1‖ *
            ‖Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))‖ /
            (lam * (c ^ 2 + t ^ 2))
          ≤ (Real.exp (lam * c) + 1) * (Real.exp (lam * c) + 1) / (lam * (c ^ 2 + t ^ 2)) := by
            gcongr
        _ = (Real.exp (lam * c) + 1) * (Real.exp (lam * c) + 1) / lam * (c ^ 2 + t ^ 2)⁻¹ := by
            field_simp [hlam.ne', (show c ^ 2 + t ^ 2 ≠ 0 by positivity)]
    have hAc_nn : 0 ≤ A ^ (-c) := Real.rpow_nonneg hA.le _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ‖∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ * A ^ (-c) *
          ‖((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) *
            (Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))) / s‖
        ≤ M * A ^ (-c) *
            ((Real.exp (lam * c) + 1) * (Real.exp (lam * c) + 1) / lam * (c ^ 2 + t ^ 2)⁻¹) := by
          gcongr
      _ = C_dom * (c ^ 2 + t ^ 2)⁻¹ := by dsimp only [C_dom]; ring
  rw [← integral_sub hint_m hint_p]
  refine mul_le_mul_of_nonneg_left (integral_mono (hint_m.sub hint_p) hint_rhs fun t => ?_)
    (by positivity)
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  set M_c : ℂ := ∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)
  have hcm : ((Real.exp (-lam) * A : ℝ) : ℂ) ^ (-s) =
      Complex.exp ((lam : ℂ) * s) * (A : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hAm.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'),
      ← Complex.ofReal_log hAm.le, ← Complex.ofReal_log hA.le,
      Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcp : ((Real.exp lam * A : ℝ) : ℂ) ^ (-s) =
      Complex.exp (-((lam : ℂ) * s)) * (A : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hAp.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'),
      ← Complex.ofReal_log hAp.le, ← Complex.ofReal_log hA.le,
      Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hdiff_eq : M_c * ((Real.exp (-lam) * A : ℝ) : ℂ) ^ (-s) *
        ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ 1 / s -
      M_c * ((Real.exp lam * A : ℝ) : ℂ) ^ (-s) *
        ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) ^ 1 / s =
      M_c * (A : ℂ) ^ (-s) *
        (((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) *
          (Complex.exp ((lam : ℂ) * s) - Complex.exp (-((lam : ℂ) * s))) / s) := by
    rw [hcm, hcp, pow_one]; ring
  rw [← Complex.sub_re, hdiff_eq]
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_ofReal_cpow_neg hA c t]

end FubiniBridge

/-! ### 3. Public Fubini Bridge for `PhiX` and `PsiX` -/

/-- Upper-tail probability `PhiX Fq τ` as the expectation of `perronStep (L1Model ω / (e^γ τ))`. -/
theorem PhiX_eq_integral_perronStep (Fq : Type*) [Field Fq] [Finite Fq] {τ : ℝ} (hτ : 0 < τ) :
    PhiX Fq τ = ∫ ω, perronStep (L1Model (Fq := Fq) ω /
      (Real.exp Real.eulerMascheroniConstant * τ)) ∂(randSpaceMeasure Fq) := by
  rw [PhiX_def]
  exact tailProb_eq_integral_perronStep measurable_L1Model (mul_pos (Real.exp_pos _) hτ)

/-- Lower-tail probability `PsiX Fq τ` as the expectation of
`perronStep ((ζ_A(2) / L1Model ω) / (e^γ τ))`. -/
theorem PsiX_eq_integral_perronStep (Fq : Type*) [Field Fq] [Finite Fq] {τ : ℝ} (hτ : 0 < τ) :
    PsiX Fq τ = ∫ ω, perronStep ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) /
      (Real.exp Real.eulerMascheroniConstant * τ)) ∂(randSpaceMeasure Fq) := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  have hset : {ω : RandOmega Fq | L1Model ω <
        zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)} =
      {ω : RandOmega Fq | Real.exp Real.eulerMascheroniConstant * τ <
        zetaPolyAtTwo Fq / L1Model ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hA, lt_div_iff₀ (L1Model_pos ω)]
    rw [mul_comm]
  rw [PsiX_def, hset]
  exact tailProb_eq_integral_perronStep (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (measurable_const.div measurable_L1Model) hA

/-- Upper smooth Perron integral bound for `PhiX Fq τ`. -/
theorem PhiX_le_smoothPerron_integral (Fq : Type*) [Field Fq] [Finite Fq]
    {c lam τ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hτ : 0 < τ) :
    PhiX Fq τ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ((∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq)) *
        (((Real.exp Real.eulerMascheroniConstant * τ : ℝ) : ℂ) ^
          (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re := by
  rw [PhiX_def]
  exact tailProb_le_smoothPerron_integral measurable_L1Model L1Model_pos hc hlam hN
    (mul_pos (Real.exp_pos _) hτ) (integrable_L1Model_rpow c)

/-- Lower smooth Perron integral bound for `PhiX Fq (exp (-lam * N) * τ)`. -/
theorem smoothPerron_integral_le_PhiX (Fq : Type*) [Field Fq] [Finite Fq]
    {c lam τ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hτ : 0 < τ) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ((∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
          ∂(randSpaceMeasure Fq)) *
        (((Real.exp Real.eulerMascheroniConstant * τ : ℝ) : ℂ) ^
          (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re ≤
      PhiX Fq (Real.exp (-lam * (N : ℝ)) * τ) := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  have h := smoothPerron_integral_le_tailProb (Fq := Fq)
    (A := Real.exp Real.eulerMascheroniConstant * τ) measurable_L1Model L1Model_pos hc hlam hN hA
    (integrable_L1Model_rpow c)
  rw [PhiX_def]
  refine h.trans_eq ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [show Real.exp (-lam * (N : ℝ)) * (Real.exp Real.eulerMascheroniConstant * τ) =
    Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam * (N : ℝ)) * τ) by ring]

/-- Upper smooth Perron integral bound for `PsiX Fq τ`. -/
theorem PsiX_le_smoothPerron_integral (Fq : Type*) [Field Fq] [Finite Fq]
    {c lam τ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hτ : 0 < τ) :
    PsiX Fq τ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ((∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
          ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
        (((Real.exp Real.eulerMascheroniConstant * τ : ℝ) : ℂ) ^
          (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  have hset : {ω : RandOmega Fq | L1Model ω <
        zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)} =
      {ω : RandOmega Fq | Real.exp Real.eulerMascheroniConstant * τ <
        zetaPolyAtTwo Fq / L1Model ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hA, lt_div_iff₀ (L1Model_pos ω)]
    rw [mul_comm]
  rw [PsiX_def, hset]
  exact tailProb_le_smoothPerron_integral (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω)) hc hlam hN hA
    (integrable_zetaPolyAtTwo_div_L1Model_rpow c)

/-- Lower smooth Perron integral bound for `PsiX Fq (exp (-lam * N) * τ)`. -/
theorem smoothPerron_integral_le_PsiX (Fq : Type*) [Field Fq] [Finite Fq]
    {c lam τ : ℝ} {N : ℕ} (hc : 0 < c) (hlam : 0 < lam) (hN : 1 ≤ N) (hτ : 0 < τ) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ,
      ((∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
          ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
        (((Real.exp Real.eulerMascheroniConstant * τ : ℝ) : ℂ) ^
          (-((c : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
        ((c : ℂ) + (t : ℂ) * Complex.I)).re ≤
      PsiX Fq (Real.exp (-lam * (N : ℝ)) * τ) := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  have hA' : 0 < Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam * (N : ℝ)) * τ) :=
    mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) hτ)
  have h := smoothPerron_integral_le_tailProb (Fq := Fq)
    (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (A := Real.exp Real.eulerMascheroniConstant * τ) (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω)) hc hlam hN hA
    (integrable_zetaPolyAtTwo_div_L1Model_rpow c)
  rw [PsiX_def]
  refine h.trans_eq ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [show Real.exp (-lam * (N : ℝ)) * (Real.exp Real.eulerMascheroniConstant * τ) =
    Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam * (N : ℝ)) * τ) by ring,
    lt_div_iff₀ (L1Model_pos ω), lt_div_iff₀ hA', mul_comm]

/-- Smooth Perron difference bound for `PhiX Fq (exp (-lam) * τ) - PhiX Fq τ`. -/
theorem PhiX_sub_le_smoothPerron_diff (Fq : Type*) [Field Fq] [Finite Fq]
    {c lam τ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hτ : 0 < τ) :
    PhiX Fq (Real.exp (-lam) * τ) - PhiX Fq τ ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
            ∂(randSpaceMeasure Fq)‖ *
          (Real.exp Real.eulerMascheroniConstant * τ) ^ (-c) *
          ‖((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
              ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) *
            (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
              Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) /
            ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  have h := tailProb_sub_le_smoothPerron_diff (Fq := Fq)
    (A := Real.exp Real.eulerMascheroniConstant * τ) measurable_L1Model L1Model_pos hc hlam hA
    (integrable_L1Model_rpow c)
  rw [PhiX_def, PhiX_def]
  convert h using 2
  congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  rw [show Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam) * τ) =
    Real.exp (-lam) * (Real.exp Real.eulerMascheroniConstant * τ) by ring]

/-- Smooth Perron difference bound for `PsiX Fq (exp (-lam) * τ) - PsiX Fq τ`. -/
theorem PsiX_sub_le_smoothPerron_diff (Fq : Type*) [Field Fq] [Finite Fq]
    {c lam τ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hτ : 0 < τ) :
    PsiX Fq (Real.exp (-lam) * τ) - PsiX Fq τ ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^
            ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ *
          (Real.exp Real.eulerMascheroniConstant * τ) ^ (-c) *
          ‖((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
              ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) *
            (Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) -
              Complex.exp (-((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)))) /
            ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ
  have hAm : 0 < Real.exp (-lam) * (Real.exp Real.eulerMascheroniConstant * τ) :=
    mul_pos (Real.exp_pos _) hA
  have h := tailProb_sub_le_smoothPerron_diff (Fq := Fq)
    (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (A := Real.exp Real.eulerMascheroniConstant * τ) (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω)) hc hlam hA
    (integrable_zetaPolyAtTwo_div_L1Model_rpow c)
  rw [PsiX_def, PsiX_def]
  convert h using 2
  · congr 1; ext ω; simp only [Set.mem_ofPred_eq]
    rw [show Real.exp Real.eulerMascheroniConstant * (Real.exp (-lam) * τ) =
      Real.exp (-lam) * (Real.exp Real.eulerMascheroniConstant * τ) by ring,
      lt_div_iff₀ (L1Model_pos ω), lt_div_iff₀ hAm, mul_comm]
  · congr 1; ext ω; simp only [Set.mem_ofPred_eq, lt_div_iff₀ (L1Model_pos ω), lt_div_iff₀ hA]
    rw [mul_comm]

end Papers.arxiv_1804_09847
