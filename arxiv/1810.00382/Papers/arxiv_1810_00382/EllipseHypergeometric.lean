module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_1810_00382.EisensteinFormula

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v1 (2018-09-30), https://arxiv.org/abs/1810.00382v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Ellipse Fourier Coefficients, Hypergeometric Reduction, and Theorem 35

This module formalizes the binomial cosine-power Fourier expansion, hypergeometric ${}_2F_1$
reduction, Euler transformation, repaired Theorem 35 combinatorial identities, and associated
statement-discrepancy checks from Section 5 ("The Case of Ellipses") of Michael Montoro's *The
Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v1`), using standard Lean axioms
only.

## Main declarations

- `Papers.arxiv_1810_00382.ellipseBasePower`: normalized ellipse base factor
  $(c + (1 - c)\cos^2 \theta)^{-s}$ for $c > 1/2$.
- `Papers.arxiv_1810_00382.cosineSeriesCoeff_ellipseBasePower_eq_tsum`,
  `Papers.arxiv_1810_00382.ringChoose_neg_eq_Gamma`,
  `Papers.arxiv_1810_00382.cosineSeriesCoeff_ellipseBasePower_eq_Gamma_tsum`,
  `Papers.arxiv_1810_00382.two_mul_factorial_eq_ascPochhammer`,
  `Papers.arxiv_1810_00382.cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric`:
  binomial cosine-power series, Gamma ratio form, and ${}_2F_1$ representation of the $4q$-th
  Fourier coefficient of `ellipseBasePower c s`.
- `Papers.arxiv_1810_00382.hypergeometric_ellipse_betaIntegral`,
  `Papers.arxiv_1810_00382.hypergeometric_ellipse_euler_transform`: Beta integral and Euler
  transformation for ${}_2F_1(s + 2q, 2q + 1/2; 4q + 1; 1 - c^{-1})$.
- `Papers.arxiv_1810_00382.ellipse_fourier_functional_equation`,
  `Papers.arxiv_1810_00382.ellipse_fourier_functional_equation_axes`,
  `Papers.arxiv_1810_00382.ellipse_fourier_series_functional_equation`: repaired Theorem 35
  functional-equation identities.
- `Papers.arxiv_1810_00382.binom_gamma_erratum_ne`,
  `Papers.arxiv_1810_00382.ellipse_fourier_rhs_diverges`,
  `Papers.arxiv_1810_00382.ellipse_thm35_erratum_factor_ne`: counterexamples to the source
  discrepancies in Eq. (9) and Theorem 35 (Eq. (10)).

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 5 (lines 801–841):
  - Base factor $E(\theta) = (c + d \cos^2 \theta)^{-s}$ (lines 801–804): `ellipseBasePower`.
  - Binomial expansion, cosine powers, and Eq. (9) $4q$-Fourier coefficients (lines 805–820):
    `cosineSeriesCoeff_ellipseBasePower_eq_tsum`, `ringChoose_neg_eq_Gamma`,
    `cosineSeriesCoeff_ellipseBasePower_eq_Gamma_tsum`.
  - Hypergeometric ${}_2F_1$ representation and Euler transformation (lines 839–841):
    `two_mul_factorial_eq_ascPochhammer`,
    `cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric`,
    `hypergeometric_ellipse_betaIntegral`, `hypergeometric_ellipse_euler_transform`.
  - Theorem 35 / Eq. (10) (lines 830–837): `ellipse_fourier_functional_equation`,
    `ellipse_fourier_functional_equation_axes`, `ellipse_fourier_series_functional_equation`.

See `README.md` (`## Formalization Notes`) for the binomial-to-Gamma (line 807), Eq. (9)
(line 819), and Theorem 35 / Eq. (10) (lines 833–835) discrepancy notes.
-/

public section

open Complex Filter Finset MeasureTheory Polynomial Topology
open scoped Nat Real

namespace Papers.arxiv_1810_00382

local instance instFactTwoPiPosEllipseHypergeometric : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-! ### 1. Normalized Ellipse Power Profile -/

section BasePower

/-- Normalized ellipse radial power factor $E_{\mathrm{base}}(c, s, \theta) =
(c + (1 - c)\cos^2 \theta)^{-s}$ for $c > 1/2$. -/
noncomputable def ellipseBasePower (c : ℝ) (s : ℂ) (θ : Real.Angle) : ℂ :=
  ((c + (1 - c) * Real.Angle.cos θ ^ 2 : ℝ) : ℂ) ^ (-s)

/-- Unapplied definitional unfolding of `ellipseBasePower`. -/
theorem ellipseBasePower_def (c : ℝ) (s : ℂ) :
    ellipseBasePower c s = fun θ : Real.Angle ↦
      ((c + (1 - c) * Real.Angle.cos θ ^ 2 : ℝ) : ℂ) ^ (-s) := by
  rfl

/-- Pointwise evaluation formula for `ellipseBasePower`. -/
@[simp]
theorem ellipseBasePower_apply (c : ℝ) (s : ℂ) (θ : Real.Angle) :
    ellipseBasePower c s θ = ((c + (1 - c) * Real.Angle.cos θ ^ 2 : ℝ) : ℂ) ^ (-s) := by
  rfl

private theorem ellipseBase_pos {c : ℝ} (hc : 1 / 2 < c) (θ : Real.Angle) :
    0 < c + (1 - c) * Real.Angle.cos θ ^ 2 := by
  have hcos_nn : 0 ≤ Real.Angle.cos θ ^ 2 := sq_nonneg _
  have hcos_le : Real.Angle.cos θ ^ 2 ≤ 1 := by
    rw [← Real.Angle.coe_toReal θ, Real.Angle.cos_coe]
    exact Real.cos_sq_le_one θ.toReal
  rcases le_or_gt 1 c with hc1 | hc1 <;> nlinarith

/-- Evenness of `ellipseBasePower c s` on `Real.Angle`. -/
theorem ellipseBasePower_neg (c : ℝ) (s : ℂ) (θ : Real.Angle) :
    ellipseBasePower c s (-θ) = ellipseBasePower c s θ := by
  simp [ellipseBasePower_apply, Real.Angle.cos_neg]

/-- Continuity of `ellipseBasePower c s` on `Real.Angle` whenever `1 / 2 < c`. -/
theorem continuous_ellipseBasePower {c : ℝ} (hc : 1 / 2 < c) (s : ℂ) :
    Continuous (ellipseBasePower c s) := by
  have hbase : Continuous fun θ : Real.Angle ↦ (c + (1 - c) * Real.Angle.cos θ ^ 2 : ℝ) :=
    continuous_const.add (continuous_const.mul (Real.Angle.continuous_cos.pow 2))
  refine Continuous.cpow (Complex.continuous_ofReal.comp hbase) continuous_const fun θ ↦ ?_
  exact Complex.ofReal_mem_slitPlane.mpr (ellipseBase_pos hc θ)

end BasePower

/-! ### 2. Binomial Cosine-Power Fourier Series and ${}_2F_1$ Reduction -/

section FourierAndHypergeometric

private theorem abs_one_sub_div_lt_one {c : ℝ} (hc : 1 / 2 < c) : |(1 - c) / c| < 1 := by
  have hc_pos : 0 < c := by linarith
  rw [abs_div, abs_of_pos hc_pos, div_lt_one hc_pos, abs_lt]
  constructor <;> linarith

private theorem ellipseBasePower_eq_tsum {c : ℝ} (hc : 1 / 2 < c) (s : ℂ) (θ : ℝ) :
    ellipseBasePower c s (θ : Real.Angle) =
      (c : ℂ) ^ (-s) * ∑' k : ℕ,
        Ring.choose (-s) k * (((1 - c) / c : ℝ) : ℂ) ^ k * (Real.cos θ : ℂ) ^ (2 * k) := by
  have hc_pos : 0 < c := by linarith
  have hw_lt : |(1 - c) / c| < 1 := abs_one_sub_div_lt_one hc
  let x : ℂ := (((1 - c) / c * Real.cos θ ^ 2 : ℝ) : ℂ)
  have hx_norm : ‖x‖ < 1 := by
    dsimp only [x]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.cos_sq_le_one θ)).trans_lt hw_lt
  have hx_ball : x ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr hx_norm
  have hpow := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum hx_ball
  rw [zero_add] at hpow
  have h1x_pos : 0 < 1 + (1 - c) / c * Real.cos θ ^ 2 := by
    have hneg : -((1 - c) / c * Real.cos θ ^ 2) ≤ |(1 - c) / c * Real.cos θ ^ 2| :=
      neg_le_abs _
    have habs : |(1 - c) / c * Real.cos θ ^ 2| < 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos θ))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.cos_sq_le_one θ)).trans_lt hw_lt
    linarith
  have hsplit : ellipseBasePower c s (θ : Real.Angle) = (c : ℂ) ^ (-s) * (1 + x) ^ (-s) := by
    rw [ellipseBasePower_apply, Real.Angle.cos_coe,
      show c + (1 - c) * Real.cos θ ^ 2 = c * (1 + (1 - c) / c * Real.cos θ ^ 2) by
        field_simp [hc_pos.ne'],
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc_pos.le h1x_pos.le]
    congr 1
    push_cast [x]
    rfl
  rw [hsplit, ← hpow.tsum_eq]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, x]
  rw [Complex.ofReal_mul, mul_pow, Complex.ofReal_pow, pow_mul]
  ring

private theorem summable_norm_ellipse_binom {c : ℝ} (hc : 1 / 2 < c) (s : ℂ) :
    Summable fun k : ℕ ↦ ‖Ring.choose (-s) k * (((1 - c) / c : ℝ) : ℂ) ^ k‖ := by
  let w : ℂ := (((1 - c) / c : ℝ) : ℂ)
  have hw : ‖w‖ < 1 := by
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_one_sub_div_lt_one hc
  have hmem : w ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (-s)).radius :=
    Metric.eball_subset_eball (binomialSeries_radius_ge_one) (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr hw)
  refine ((binomialSeries ℂ (-s)).summable_norm_apply hmem).congr fun k ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, w,
    norm_mul, norm_pow]

private theorem two_mul_fourier_coeff_even_periodic (f : Real.Angle → ℂ) (n : ℤ) :
    2 * fourierCoeff f n =
      (Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        f (θ : Real.Angle) * Complex.exp ((-n : ℂ) * θ * Complex.I) := by
  rw [fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi)
    (f : AddCircle (2 * Real.pi) → ℂ) n 0]
  have hg_eq : ∀ θ : ℝ,
      (fourier (T := 2 * Real.pi) (-n) (θ : AddCircle (2 * Real.pi))) •
          (f : AddCircle (2 * Real.pi) → ℂ) (θ : AddCircle (2 * Real.pi)) =
        f (θ : Real.Angle) * Complex.exp ((-n : ℂ) * θ * Complex.I) := by
    intro θ
    change (fourier (T := 2 * Real.pi) (-n) (θ : Real.Angle)) • f (θ : Real.Angle) = _
    simp only [smul_eq_mul, fourier_coe_angle, Int.cast_neg, mul_comm]
  have hint :
      (∫ x in (0 : ℝ)..0 + 2 * Real.pi,
        (fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi))) •
          (f : AddCircle (2 * Real.pi) → ℂ) (x : AddCircle (2 * Real.pi))) =
        ∫ θ in (0 : ℝ)..0 + 2 * Real.pi,
          f (θ : Real.Angle) * Complex.exp ((-n : ℂ) * θ * Complex.I) :=
    intervalIntegral.integral_congr fun θ _ ↦ hg_eq θ
  have hg_per : Function.Periodic
      (fun θ : ℝ ↦ f (θ : Real.Angle) * Complex.exp ((-n : ℂ) * θ * Complex.I))
      (2 * Real.pi) := fun θ ↦ by
    dsimp only
    rw [← hg_eq (θ + 2 * Real.pi), ← hg_eq θ]
    change (fourier (T := 2 * Real.pi) (-n) ((θ + 2 * Real.pi : ℝ) : Real.Angle)) •
        f ((θ + 2 * Real.pi : ℝ) : Real.Angle) =
      (fourier (T := 2 * Real.pi) (-n) (θ : Real.Angle)) • f (θ : Real.Angle)
    simp only [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  rw [hint, hg_per.intervalIntegral_add_eq 0 (-Real.pi),
    show (-Real.pi) + 2 * Real.pi = Real.pi by ring, Complex.real_smul, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  push_cast
  field_simp [hpi]

private theorem integral_cos_even_pow_cexp_four_mul (k q : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi,
        (Real.cos θ : ℂ) ^ (2 * k) * Complex.exp (((-(4 * q : ℤ) : ℤ) : ℂ) * θ * Complex.I)) =
      if k < 2 * q then 0
      else (1 / 2 : ℂ) ^ (2 * k) * (((2 * k).choose (k - 2 * q) : ℕ) : ℂ) *
        (2 * (Real.pi : ℂ)) := by
  rw [TauCeti.integral_cos_pow_mul_cexp (2 * k) (-(4 * q : ℤ))]
  split_ifs with hkq
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_le : m ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : 2 * (m : ℤ) - ((2 * k : ℕ) : ℤ) + (-(4 * q : ℤ)) ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, mul_zero]
  · have h2qk : 2 * q ≤ k := Nat.le_of_not_lt hkq
    have hmem : k + 2 * q ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (k + 2 * q)]
    · have hzero : 2 * ((k + 2 * q : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) + (-(4 * q : ℤ)) = 0 := by
        push_cast; ring
      rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hzero h0,
        ← Nat.choose_symm (show k + 2 * q ≤ 2 * k by omega),
        show 2 * k - (k + 2 * q) = k - 2 * q by omega]
    · intro m _ hm_ne
      have hne : 2 * (m : ℤ) - ((2 * k : ℕ) : ℤ) + (-(4 * q : ℤ)) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne, mul_zero]
    · intro hnot; exact absurd hmem hnot

/-- **Binomial cosine-power series for the $4q$-th Fourier coefficient of $(c + d\cos^2\theta)^{-s}$
(repaired Eq. (9), lines 815–820)**: for $c > 1/2$, $q \ge 1$, and $s \in \mathbb{C}$,
$\widetilde{E_{\mathrm{base}}(c, s)}(4q) = c^{-s} \sum_{j=0}^\infty \binom{-s}{j + 2q}
\binom{2j + 4q}{j} \frac{((1 - c)/c)^{j + 2q}}{2^{4q - 1} 4^j}$. -/
theorem cosineSeriesCoeff_ellipseBasePower_eq_tsum {c : ℝ} (hc : 1 / 2 < c) (s : ℂ) {q : ℕ}
    (hq : 1 ≤ q) :
    cosineSeriesCoeff (ellipseBasePower c s) (4 * q) =
      (c : ℂ) ^ (-s) * ∑' j : ℕ,
        Ring.choose (-s) (j + 2 * q) * (((2 * j + 4 * q).choose j : ℕ) : ℂ) *
          (((1 - c) / c : ℝ) : ℂ) ^ (j + 2 * q) / ((2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ j) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [cosineSeriesCoeff_of_ne_zero _ (by omega), two_mul_fourier_coeff_even_periodic]
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    (Ring.choose (-s) k * (((1 - c) / c : ℝ) : ℂ) ^ k) *
      ((Real.cos θ : ℂ) ^ (2 * k) * Complex.exp (((-(4 * q : ℤ) : ℤ) : ℂ) * θ * Complex.I))
  have hF_norm (k : ℕ) (θ : ℝ) :
      ‖F k θ‖ ≤ ‖Ring.choose (-s) k * (((1 - c) / c : ℝ) : ℂ) ^ k‖ := by
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      show (((-(4 * q : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        ((((-(4 * q : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
  have hF_summable (θ : ℝ) : Summable fun k : ℕ ↦ F k θ :=
    Summable.of_norm_bounded (summable_norm_ellipse_binom hc s) (fun k ↦ hF_norm k θ)
  have hint_eq : (fun θ : ℝ ↦ ellipseBasePower c s (θ : Real.Angle) *
        Complex.exp ((-((4 * q : ℕ) : ℤ) : ℂ) * θ * Complex.I)) =
      fun θ : ℝ ↦ (c : ℂ) ^ (-s) * ∑' k : ℕ, F k θ := by
    funext θ
    rw [ellipseBasePower_eq_tsum hc s θ, mul_assoc, ← tsum_mul_right]
    congr 1
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    push_cast
    ring
  rw [hint_eq, intervalIntegral.integral_const_mul,
    ← mul_assoc, mul_comm (Real.pi : ℂ)⁻¹ ((c : ℂ) ^ (-s)), mul_assoc]
  congr 1
  have hF_cont (k : ℕ) : Continuous (F k) := by fun_prop
  have hF_int (k : ℕ) : Integrable (F k) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    (hF_cont k).integrableOn_Ioc
  have hF_int_sum : Summable fun k : ℕ ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖F k θ‖ := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_norm_ellipse_binom hc s).mul_left (2 * Real.pi))
    have hconst : IntegrableOn (fun _ : ℝ ↦ ‖Ring.choose (-s) k * (((1 - c) / c : ℝ) : ℂ) ^ k‖)
        (Set.Ioc (-Real.pi) Real.pi) :=
      continuous_const.integrableOn_Ioc
    refine (setIntegral_mono_on (hF_cont k).norm.integrableOn_Ioc hconst measurableSet_Ioc
      fun θ _ ↦ hF_norm k θ).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]
    ring
  have htsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_int_sum
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hswap : (∫ θ in (-Real.pi)..Real.pi, ∑' k : ℕ, F k θ) =
      ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, F k θ := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    exact htsum_int.tsum_eq.symm
  rw [hswap, ← tsum_mul_left]
  let G : ℕ → ℂ := fun k ↦
    (Real.pi : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, F k θ
  have hG_eval (k : ℕ) : G k = if k < 2 * q then 0
      else Ring.choose (-s) k * (((2 * (k - 2 * q) + 4 * q).choose (k - 2 * q) : ℕ) : ℂ) *
        (((1 - c) / c : ℝ) : ℂ) ^ k / ((2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ (k - 2 * q)) := by
    dsimp only [G, F]
    rw [intervalIntegral.integral_const_mul, integral_cos_even_pow_cexp_four_mul k q]
    split_ifs with hkq
    · simp
    · have h2qk : 2 * q ≤ k := Nat.le_of_not_lt hkq
      have hpow_4q : (2 : ℂ) ^ (4 * q) = 2 * (2 : ℂ) ^ (4 * q - 1) := by
        conv_lhs => rw [show 4 * q = (4 * q - 1) + 1 by omega, pow_succ]
        ring
      have hpow : (2 : ℂ) * (1 / 2 : ℂ) ^ (2 * k) =
          ((2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ (k - 2 * q))⁻¹ := by
        have h2k : 2 * k = 2 * (k - 2 * q) + 4 * q := by omega
        rw [one_div, inv_pow, h2k, pow_add, pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num, hpow_4q]
        field_simp
      rw [show (Real.pi : ℂ)⁻¹ * (Ring.choose (-s) k * (((1 - c) / c : ℝ) : ℂ) ^ k *
          ((1 / 2 : ℂ) ^ (2 * k) * (((2 * k).choose (k - 2 * q) : ℕ) : ℂ) *
            (2 * (Real.pi : ℂ)))) =
          Ring.choose (-s) k * (((2 * k).choose (k - 2 * q) : ℕ) : ℂ) *
            (((1 - c) / c : ℝ) : ℂ) ^ k * ((2 : ℂ) * (1 / 2 : ℂ) ^ (2 * k)) by
          field_simp [hpi], hpow, show 2 * (k - 2 * q) + 4 * q = 2 * k by omega, ← div_eq_mul_inv]
  have hinj : Function.Injective (fun j : ℕ ↦ j + 2 * q) := add_left_injective (2 * q)
  have hvan : ∀ k ∉ Set.range (fun j : ℕ ↦ j + 2 * q), G k = 0 := by
    intro k hk
    have hlt : k < 2 * q := by
      by_contra hge
      exact hk ⟨k - 2 * q, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
    rw [hG_eval k, ite_eq_left_iff.mpr fun h0 ↦ absurd hlt h0]
  have hsum_G : Summable G := by
    have hsum_eq : (fun k ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, F k θ) =
        fun k ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ :=
      funext fun k ↦ (intervalIntegral.integral_of_le hpi_le).symm
    have hsum_int : Summable fun k ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ := by
      rw [← hsum_eq]
      exact htsum_int.summable
    exact hsum_int.mul_left (Real.pi : ℂ)⁻¹
  have hsum_j : HasSum (G ∘ fun j : ℕ ↦ j + 2 * q) (∑' k : ℕ, G k) :=
    (hinj.hasSum_iff hvan).mpr hsum_G.hasSum
  change (∑' k : ℕ, G k) = _
  rw [← hsum_j.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hG_eval (j + 2 * q), ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega),
    Nat.add_sub_cancel]

private theorem neg_one_pow_mul_ringChoose_neg (s : ℂ) (k : ℕ) :
    (-1 : ℂ) ^ k * Ring.choose (-s) k = (ascPochhammer ℂ k).eval s / (k ! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : (-1 : ℂ) ^ k * Ring.choose (-s) k * (k ! : ℂ) = (ascPochhammer ℂ k).eval s :=
      (eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ih
    have hchoose : ((k + 1 : ℕ) : ℂ) * Ring.choose (-s) (k + 1) =
        Ring.choose (-s) k * (-s - k) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-s) (Nat.le_add_right k 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ k * (k ! : ℂ) * (-hchoose) + (s + (k : ℂ)) * hprev

private theorem ringChoose_neg_eq_ascPochhammer (s : ℂ) (k : ℕ) :
    Ring.choose (-s) k = (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval s / (k ! : ℂ) := by
  have h := congrArg ((-1 : ℂ) ^ k * ·) (neg_one_pow_mul_ringChoose_neg s k)
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h
  rw [h, mul_div_assoc']

/-- Exact binomial-to-Gamma conversion for negative exponents:
$\binom{-s}{k} = (-1)^k \frac{\Gamma(s + k)}{k! \, \Gamma(s)}$ whenever $s \notin -\mathbb{N}$. -/
theorem ringChoose_neg_eq_Gamma (s : ℂ) (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (k : ℕ) :
    Ring.choose (-s) k =
      (-1 : ℂ) ^ k * Complex.Gamma (s + k) / ((k ! : ℂ) * Complex.Gamma s) := by
  rw [ringChoose_neg_eq_ascPochhammer, ← Complex.Gamma_add_nat_div_Gamma_eq s hs]
  ring

/-- **Gamma-series form of the $4q$-th Fourier coefficient (repaired Eq. (9), line 819)**:
for $c > 1/2$, $q \ge 1$, and $s \notin -\mathbb{N}$,
$\widetilde{E_{\mathrm{base}}(c, s)}(4q) = c^{-s} \sum_{j=0}^\infty \binom{2j + 4q}{j}
\frac{(-1)^{j + 2q} \Gamma(s + j + 2q) ((1 - c)/c)^{j + 2q}}{(j + 2q)! \, \Gamma(s)
\, 2^{4q - 1} 4^j}$. -/
theorem cosineSeriesCoeff_ellipseBasePower_eq_Gamma_tsum {c : ℝ} (hc : 1 / 2 < c) {s : ℂ}
    (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) {q : ℕ} (hq : 1 ≤ q) :
    cosineSeriesCoeff (ellipseBasePower c s) (4 * q) =
      (c : ℂ) ^ (-s) * ∑' j : ℕ,
        (((2 * j + 4 * q).choose j : ℕ) : ℂ) * (-1 : ℂ) ^ (j + 2 * q) *
          Complex.Gamma (s + (j + 2 * q : ℕ)) * (((1 - c) / c : ℝ) : ℂ) ^ (j + 2 * q) /
          (((j + 2 * q)! : ℂ) * Complex.Gamma s * (2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ j) := by
  rw [cosineSeriesCoeff_ellipseBasePower_eq_tsum hc s hq]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [ringChoose_neg_eq_Gamma s hs]
  ring

/-- Double-factorial identity $(2n)! = 4^n (1/2)_n n!$ over $\mathbb{C}$. -/
theorem two_mul_factorial_eq_ascPochhammer (n : ℕ) :
    ((2 * n)! : ℂ) = (4 : ℂ) ^ n * (ascPochhammer ℂ n).eval (1 / 2 : ℂ) * (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n), Nat.factorial_succ n, ascPochhammer_succ_eval, pow_succ]
    push_cast
    linear_combination (2 * (n : ℂ) + 2) * (2 * (n : ℂ) + 1) * ih

private theorem ascPochhammer_eval_succ_mul_factorial (m j : ℕ) :
    (ascPochhammer ℂ j).eval ((m + 1 : ℕ) : ℂ) * (m ! : ℂ) = ((m + j)! : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, show m + (j + 1) = (m + j) + 1 by omega,
      Nat.factorial_succ (m + j)]
    push_cast at ih ⊢
    linear_combination ((m : ℂ) + 1 + (j : ℂ)) * ih

/-- **Hypergeometric ${}_2F_1$ representation (Section 5, lines 839–841)**:
for $c > 1/2$, $q \ge 1$, and $s \in \mathbb{C}$,
$\widetilde{E_{\mathrm{base}}(c, s)}(4q) = \frac{2 (s)_{2q} (1/2)_{2q}}{(4q)!}
c^{-s} \bigl(\frac{1 - c}{c}\bigr)^{2q} {}_2F_1(s + 2q, 2q + 1/2; 4q + 1; 1 - c^{-1})$. -/
theorem cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric {c : ℝ} (hc : 1 / 2 < c) (s : ℂ)
    {q : ℕ} (hq : 1 ≤ q) :
    cosineSeriesCoeff (ellipseBasePower c s) (4 * q) =
      (2 * (ascPochhammer ℂ (2 * q)).eval s * (ascPochhammer ℂ (2 * q)).eval (1 / 2) /
          ((4 * q)! : ℂ)) *
        (c : ℂ) ^ (-s) * (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) *
        ordinaryHypergeometric (s + 2 * q) (2 * q + 1 / 2) (4 * q + 1) (1 - (c : ℂ)⁻¹) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [cosineSeriesCoeff_ellipseBasePower_eq_tsum hc s hq, ordinaryHypergeometric_eq_tsum]
  have hmul : (2 * (ascPochhammer ℂ (2 * q)).eval s * (ascPochhammer ℂ (2 * q)).eval (1 / 2) /
        ((4 * q)! : ℂ)) * (c : ℂ) ^ (-s) * (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) *
      ∑' j : ℕ, (((j !⁻¹ : ℂ) * (ascPochhammer ℂ j).eval (s + 2 * (q : ℂ)) *
        (ascPochhammer ℂ j).eval (2 * (q : ℂ) + 1 / 2) *
        ((ascPochhammer ℂ j).eval (4 * (q : ℂ) + 1))⁻¹) • (1 - (c : ℂ)⁻¹) ^ j) =
      (c : ℂ) ^ (-s) * ∑' j : ℕ,
        (2 * (ascPochhammer ℂ (2 * q)).eval s * (ascPochhammer ℂ (2 * q)).eval (1 / 2) /
          ((4 * q)! : ℂ)) * (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) *
          (((j !⁻¹ : ℂ) * (ascPochhammer ℂ j).eval (s + 2 * (q : ℂ)) *
            (ascPochhammer ℂ j).eval (2 * (q : ℂ) + 1 / 2) *
            ((ascPochhammer ℂ j).eval (4 * (q : ℂ) + 1))⁻¹) * (1 - (c : ℂ)⁻¹) ^ j) := by
    simp only [smul_eq_mul]
    rw [← tsum_mul_left (α := ℂ), ← tsum_mul_left (α := ℂ)]
    refine tsum_congr fun j ↦ ?_
    ring
  rw [hmul]
  congr 1
  refine tsum_congr fun j ↦ ?_
  have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have h4q_ne : ((4 * q)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (4 * q).factorial_ne_zero
  have hj2q_ne : ((j + 2 * q)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 2 * q).factorial_ne_zero
  have hj4q_ne : ((j + 4 * q)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 4 * q).factorial_ne_zero
  have hpoch4q : (ascPochhammer ℂ j).eval (4 * (q : ℂ) + 1) * ((4 * q)! : ℂ) =
      ((j + 4 * q)! : ℂ) := by
    simpa [Nat.cast_mul, Nat.add_comm, add_comm] using
      ascPochhammer_eval_succ_mul_factorial (4 * q) j
  have hpoch4q_ne : (ascPochhammer ℂ j).eval (4 * (q : ℂ) + 1) ≠ 0 := fun h0 ↦
    hj4q_ne (by rw [← hpoch4q, h0, zero_mul])
  have hch : (((2 * j + 4 * q).choose j : ℕ) : ℂ) * (j ! : ℂ) * ((j + 4 * q)! : ℂ) =
      ((2 * (j + 2 * q))! : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + 4 * q by omega)
    rw [show 2 * j + 4 * q - j = j + 4 * q by omega] at hnat
    have hcast : (((2 * j + 4 * q).choose j : ℕ) : ℂ) * (j ! : ℂ) * ((j + 4 * q)! : ℂ) =
        ((2 * j + 4 * q)! : ℂ) := by exact_mod_cast hnat
    simpa [show 2 * j + 4 * q = 2 * (j + 2 * q) by omega] using hcast
  have hpoch_s : (ascPochhammer ℂ (j + 2 * q)).eval s =
      (ascPochhammer ℂ (2 * q)).eval s * (ascPochhammer ℂ j).eval (s + 2 * (q : ℂ)) := by
    rw [Nat.add_comm j (2 * q), Hypergeometric.ascPochhammer_eval_add]
    push_cast
    rfl
  have hpoch_half : (ascPochhammer ℂ (j + 2 * q)).eval (1 / 2) =
      (ascPochhammer ℂ (2 * q)).eval (1 / 2) *
        (ascPochhammer ℂ j).eval (2 * (q : ℂ) + 1 / 2) := by
    rw [Nat.add_comm j (2 * q), Hypergeometric.ascPochhammer_eval_add,
      show (1 / 2 : ℂ) + ((2 * q : ℕ) : ℂ) = 2 * (q : ℂ) + 1 / 2 by push_cast; ring]
  have hsign_pow : (-1 : ℂ) ^ (j + 2 * q) * (((1 - c) / c : ℝ) : ℂ) ^ (j + 2 * q) =
      (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) * (1 - (c : ℂ)⁻¹) ^ j := by
    have hw : (-1 : ℂ) * (((1 - c) / c : ℝ) : ℂ) = 1 - (c : ℂ)⁻¹ := by
      push_cast; field_simp [hc_ne]; ring
    have heven : (-1 : ℂ) ^ (2 * q) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    have h1 : (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) = (1 - (c : ℂ)⁻¹) ^ (2 * q) := by
      conv_lhs => rw [← one_mul ((((1 - c) / c : ℝ) : ℂ) ^ (2 * q)), ← heven, ← mul_pow, hw]
    rw [← mul_pow, hw, pow_add, h1, mul_comm]
  have hpow4 : (4 : ℂ) ^ (j + 2 * q) =
      (4 : ℂ) ^ j * (2 * (2 : ℂ) ^ (4 * q - 1)) := by
    have h4q : 4 * q = (4 * q - 1) + 1 := by omega
    rw [pow_add, show (4 : ℂ) ^ (2 * q) = (2 : ℂ) ^ (4 * q) by
      rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 (2 * q),
        show 2 * q * 2 = 4 * q by omega]]
    conv_lhs => rw [h4q, pow_succ]
    ring
  rw [ringChoose_neg_eq_ascPochhammer]
  have h2fac := two_mul_factorial_eq_ascPochhammer (j + 2 * q)
  have hne2 : (2 : ℂ) ^ (4 * q - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hne4 : (4 : ℂ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  calc (-1 : ℂ) ^ (j + 2 * q) * (ascPochhammer ℂ (j + 2 * q)).eval s / ((j + 2 * q)! : ℂ) *
        (((2 * j + 4 * q).choose j : ℕ) : ℂ) * (((1 - c) / c : ℝ) : ℂ) ^ (j + 2 * q) /
        ((2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ j)
      = ((ascPochhammer ℂ (j + 2 * q)).eval s *
          ((-1 : ℂ) ^ (j + 2 * q) * (((1 - c) / c : ℝ) : ℂ) ^ (j + 2 * q)) *
          ((2 * (j + 2 * q))! : ℂ)) /
          (((j + 2 * q)! : ℂ) * (j ! : ℂ) * ((j + 4 * q)! : ℂ) *
            ((2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ j)) := by
        rw [← hch]; field_simp [hj2q_ne, hj_ne, hj4q_ne, hne2, hne4]
    _ = _ := by
        rw [h2fac, hpoch_s, hpoch_half, hsign_pow, hpow4, ← hpoch4q]
        field_simp [hj2q_ne, hj_ne, h4q_ne, hpoch4q_ne, hne2, hne4]

end FourierAndHypergeometric

/-! ### 3. Euler Transformation and Repaired Theorem 35 -/

section EulerAndTheorem35

/-- **Euler Beta integral representation** for the ellipse hypergeometric series: for $c > 1/2$,
$q \ge 1$, and $s \in \mathbb{C}$,
$B(2q + 1/2, 2q + 1/2) \, {}_2F_1(s + 2q, 2q + 1/2; 4q + 1; 1 - c^{-1}) =
\int_0^1 x^{2q - 1/2} (1 - x)^{2q - 1/2} (1 - (1 - c^{-1}) x)^{-(s + 2q)} \, dx$. -/
theorem hypergeometric_ellipse_betaIntegral {c : ℝ} (hc : 1 / 2 < c) (s : ℂ) {q : ℕ}
    (_hq : 1 ≤ q) :
    Complex.betaIntegral (2 * q + 1 / 2) (2 * q + 1 / 2) *
        ordinaryHypergeometric (s + 2 * q) (2 * q + 1 / 2) (4 * q + 1) (1 - (c : ℂ)⁻¹) =
      ∫ x in (0 : ℝ)..1,
        (x : ℂ) ^ ((2 * q + 1 / 2 : ℂ) - 1) *
          ((1 - x : ℝ) : ℂ) ^ ((2 * q + 1 / 2 : ℂ) - 1) *
          (1 - (x : ℂ) * (1 - (c : ℂ)⁻¹)) ^ (-(s + 2 * q)) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz_norm : ‖1 - (c : ℂ)⁻¹‖ < 1 := by
    rw [show (1 - (c : ℂ)⁻¹) = -(((1 - c) / c : ℝ) : ℂ) by push_cast; field_simp [hc_ne]; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_one_sub_div_lt_one hc
  have hb_re : 0 < (2 * (q : ℂ) + 1 / 2).re := by
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re, div_ofNat_re]
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hcb_eq : (4 * (q : ℂ) + 1) - (2 * (q : ℂ) + 1 / 2) = 2 * (q : ℂ) + 1 / 2 := by ring
  have hcb_re : 0 < ((4 * (q : ℂ) + 1) - (2 * (q : ℂ) + 1 / 2)).re := by
    rw [hcb_eq]; exact hb_re
  have hbeta_eq := Complex.ordinaryHypergeometric_eq_betaIntegral
    (a := s + 2 * q) (b := 2 * q + 1 / 2) (c := 4 * q + 1) hz_norm hb_re hcb_re
  have hB_ne : Complex.betaIntegral (2 * (q : ℂ) + 1 / 2) ((4 * q + 1) - (2 * q + 1 / 2)) ≠ 0 := by
    rw [hcb_eq]
    have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral hb_re hb_re
    have hsum_re : 0 < ((2 * (q : ℂ) + 1 / 2) + (2 * (q : ℂ) + 1 / 2)).re := by
      rw [add_re]; exact add_pos hb_re hb_re
    have hG1 : Complex.Gamma (2 * (q : ℂ) + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
        div_ofNat_re, one_re, neg_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) k]
    intro h0
    rw [h0, mul_zero] at hgamma
    exact mul_ne_zero hG1 hG1 (by rw [hgamma])
  rw [hcb_eq] at hbeta_eq hB_ne
  rw [hbeta_eq, ← mul_assoc, mul_inv_cancel₀ hB_ne, one_mul,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **Euler transformation for the ellipse hypergeometric function**: for $c > 1/2$,
$q \in \mathbb{N}$, and $s \in \mathbb{C}$,
${}_2F_1(s + 2q, 2q + 1/2; 4q + 1; 1 - c^{-1}) =
c^{s - 1/2} {}_2F_1(1 - s + 2q, 2q + 1/2; 4q + 1; 1 - c^{-1})$. -/
theorem hypergeometric_ellipse_euler_transform {c : ℝ} (hc : 1 / 2 < c) (s : ℂ) (q : ℕ) :
    ordinaryHypergeometric (s + 2 * q) (2 * q + 1 / 2) (4 * q + 1) (1 - (c : ℂ)⁻¹) =
      (c : ℂ) ^ (s - 1 / 2) *
        ordinaryHypergeometric (1 - s + 2 * q) (2 * q + 1 / 2) (4 * q + 1) (1 - (c : ℂ)⁻¹) := by
  have hc_pos : 0 < c := by linarith
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hz_norm : ‖1 - (c : ℂ)⁻¹‖ < 1 := by
    rw [show (1 - (c : ℂ)⁻¹) = -(((1 - c) / c : ℝ) : ℂ) by push_cast; field_simp [hc_ne]; ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_one_sub_div_lt_one hc
  have hlower : ∀ n : ℕ, (4 * (q : ℂ) + 1) + n ≠ 0 := fun n h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) n]
  have heul := Complex.ordinaryHypergeometric_euler_transform
    (s + 2 * q) (2 * q + 1 / 2) (c := 4 * (q : ℂ) + 1) hlower hz_norm
  rw [show 1 - (1 - (c : ℂ)⁻¹) = (c : ℂ)⁻¹ by ring,
    show (4 * (q : ℂ) + 1) - (s + 2 * q) - (2 * q + 1 / 2) = 1 / 2 - s by ring,
    show (4 * (q : ℂ) + 1) - (s + 2 * q) = 1 - s + 2 * q by ring,
    show (4 * (q : ℂ) + 1) - (2 * q + 1 / 2) = 2 * q + 1 / 2 by ring] at heul
  have harg : (c : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hc_pos.le]
    exact Real.pi_ne_zero.symm
  rw [heul, Complex.inv_cpow (c : ℂ) (1 / 2 - s) harg, ← Complex.cpow_neg,
    show -(1 / 2 - s) = s - 1 / 2 by ring]

/-- **Repaired Theorem 35 (dimensionless form)**: for $c > 1/2$, $q \ge 1$, and
$s \in \mathbb{C} \setminus \mathbb{Z}$,
$\frac{\Gamma(s)^2}{\Gamma(s + 2q)\Gamma(s - 2q)} c^{s - 1/2}
\widetilde{E_{\mathrm{base}}(c, s)}(4q) = \widetilde{E_{\mathrm{base}}(c, 1 - s)}(4q)$. -/
theorem ellipse_fourier_functional_equation {c : ℝ} (hc : 1 / 2 < c) {s : ℂ}
    (hs : ∀ n : ℤ, s ≠ (n : ℂ)) {q : ℕ} (hq : 1 ≤ q) :
    (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
        (c : ℂ) ^ (s - 1 / 2) * cosineSeriesCoeff (ellipseBasePower c s) (4 * q) =
      cosineSeriesCoeff (ellipseBasePower c (1 - s)) (4 * q) := by
  have hc_pos : 0 < c := by linarith
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hs_neg : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m ↦ by simpa using hs (-(m : ℤ))
  have hs2q_neg : ∀ m : ℕ, s - ((2 * q : ℕ) : ℂ) ≠ -(m : ℂ) := fun m h ↦
    hs ((2 * q : ℕ) - (m : ℤ)) (by push_cast at h ⊢; linear_combination h)
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs_neg
  have hGs2q_ne : Complex.Gamma (s - ((2 * q : ℕ) : ℂ)) ≠ 0 := Complex.Gamma_ne_zero hs2q_neg
  have hpoch_s_ne : (ascPochhammer ℂ (2 * q)).eval s ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hs (-(k : ℤ)) (by push_cast; linear_combination hk)
  have hG_add : Complex.Gamma (s + ((2 * q : ℕ) : ℂ)) =
      (ascPochhammer ℂ (2 * q)).eval s * Complex.Gamma s :=
    (div_eq_iff hGs_ne).mp (Complex.Gamma_add_nat_div_Gamma_eq s hs_neg)
  have hG_sub : Complex.Gamma s =
      (ascPochhammer ℂ (2 * q)).eval (s - ((2 * q : ℕ) : ℂ)) *
        Complex.Gamma (s - ((2 * q : ℕ) : ℂ)) := by
    have h := (div_eq_iff hGs2q_ne).mp
      (Complex.Gamma_add_nat_div_Gamma_eq (n := 2 * q) (s - ((2 * q : ℕ) : ℂ)) hs2q_neg)
    simpa [sub_add_cancel] using h
  have hrefl : (ascPochhammer ℂ (2 * q)).eval (s - ((2 * q : ℕ) : ℂ)) =
      (ascPochhammer ℂ (2 * q)).eval (1 - s) := by
    have h := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := ℂ) (2 * q) (1 - s)
    rw [pow_mul, neg_one_sq, one_pow, one_mul, show 1 - (1 - s) - ((2 * q : ℕ) : ℂ) =
      s - ((2 * q : ℕ) : ℂ) by ring] at h
    exact h
  have hgamma_ratio : (Complex.Gamma s ^ 2 /
        (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
      (ascPochhammer ℂ (2 * q)).eval s = (ascPochhammer ℂ (2 * q)).eval (1 - s) := by
    have hG_add' : Complex.Gamma (s + 2 * (q : ℂ)) =
        (ascPochhammer ℂ (2 * q)).eval s * Complex.Gamma s := by
      simpa [Nat.cast_mul] using hG_add
    have hG_sub' : Complex.Gamma s =
        (ascPochhammer ℂ (2 * q)).eval (1 - s) * Complex.Gamma (s - 2 * (q : ℂ)) := by
      have h1 := hG_sub
      rw [hrefl] at h1
      simpa [Nat.cast_mul] using h1
    have hGs2q_ne' : Complex.Gamma (s - 2 * (q : ℂ)) ≠ 0 := by
      simpa [Nat.cast_mul] using hGs2q_ne
    calc (Complex.Gamma s ^ 2 /
          (Complex.Gamma (s + 2 * (q : ℂ)) * Complex.Gamma (s - 2 * (q : ℂ)))) *
          (ascPochhammer ℂ (2 * q)).eval s
        = (Complex.Gamma s * ((ascPochhammer ℂ (2 * q)).eval (1 - s) *
              Complex.Gamma (s - 2 * (q : ℂ))) /
            (((ascPochhammer ℂ (2 * q)).eval s * Complex.Gamma s) *
              Complex.Gamma (s - 2 * (q : ℂ)))) * (ascPochhammer ℂ (2 * q)).eval s := by
          conv_lhs => rw [sq, hG_add']
          nth_rw 2 [hG_sub']
      _ = (ascPochhammer ℂ (2 * q)).eval (1 - s) := by
          field_simp [hGs_ne, hGs2q_ne', hpoch_s_ne]
  have hcpow : (c : ℂ) ^ (s - 1 / 2) * (c : ℂ) ^ (-s) * (c : ℂ) ^ (s - 1 / 2) =
      (c : ℂ) ^ (-(1 - s)) := by
    rw [← Complex.cpow_add _ _ hc_ne, ← Complex.cpow_add _ _ hc_ne]
    congr 1
    ring
  rw [cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric hc s hq,
    cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric hc (1 - s) hq,
    hypergeometric_ellipse_euler_transform hc s q]
  calc (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
        (c : ℂ) ^ (s - 1 / 2) *
        ((2 * (ascPochhammer ℂ (2 * q)).eval s * (ascPochhammer ℂ (2 * q)).eval (1 / 2) /
            ((4 * q)! : ℂ)) * (c : ℂ) ^ (-s) * (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) *
          ((c : ℂ) ^ (s - 1 / 2) *
            ordinaryHypergeometric (1 - s + 2 * q) (2 * q + 1 / 2) (4 * q + 1) (1 - (c : ℂ)⁻¹)))
      = (2 * ((Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
            (ascPochhammer ℂ (2 * q)).eval s) * (ascPochhammer ℂ (2 * q)).eval (1 / 2) /
            ((4 * q)! : ℂ)) *
          ((c : ℂ) ^ (s - 1 / 2) * (c : ℂ) ^ (-s) * (c : ℂ) ^ (s - 1 / 2)) *
          (((1 - c) / c : ℝ) : ℂ) ^ (2 * q) *
          ordinaryHypergeometric (1 - s + 2 * q) (2 * q + 1 / 2) (4 * q + 1) (1 - (c : ℂ)⁻¹) := by
        ring
    _ = _ := by rw [hgamma_ratio, hcpow]

/-- **Repaired Theorem 35 (semi-axes form)**: for $0 < b < a$, $c = (a/b)^2$, $q \ge 1$, and
$s \in \mathbb{C} \setminus \mathbb{Z}$,
$\frac{\Gamma(s)^2}{\Gamma(s + 2q)\Gamma(s - 2q)} a^{2s}
\widetilde{E_{\mathrm{base}}(c, s)}(4q) = a b^{2s - 1}
\widetilde{E_{\mathrm{base}}(c, 1 - s)}(4q)$. -/
theorem ellipse_fourier_functional_equation_axes {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) {s : ℂ} (hs : ∀ n : ℤ, s ≠ (n : ℂ)) {q : ℕ} (hq : 1 ≤ q) :
    (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
        ((a : ℂ) ^ (2 * s)) *
        cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) (4 * q) =
      (a : ℂ) * (b : ℂ) ^ (2 * s - 1) *
        cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) (1 - s)) (4 * q) := by
  have hc1 : 1 < (a / b) ^ 2 := by
    have hab : 1 < a / b := (one_lt_div hb).mpr hba
    nlinarith
  have hc : 1 / 2 < (a / b) ^ 2 := by linarith
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hcab_ne : (((a / b) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hab_pow : (a : ℂ) ^ (2 * s) =
      (a : ℂ) * (b : ℂ) ^ (2 * s - 1) * (((a / b) ^ 2 : ℝ) : ℂ) ^ (s - 1 / 2) := by
    rw [Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hb_ne,
      Complex.cpow_def_of_ne_zero hcab_ne,
      ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
      ← Complex.ofReal_log (by positivity), Real.log_pow, Real.log_div ha.ne' hb.ne',
      show (a : ℂ) = Complex.exp (Complex.log (a : ℂ)) from (Complex.exp_log ha_ne).symm,
      ← Complex.ofReal_log ha.le, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hab_pow]
  calc (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
        ((a : ℂ) * (b : ℂ) ^ (2 * s - 1) * (((a / b) ^ 2 : ℝ) : ℂ) ^ (s - 1 / 2)) *
        cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) (4 * q)
      = (a : ℂ) * (b : ℂ) ^ (2 * s - 1) *
          ((Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
            (((a / b) ^ 2 : ℝ) : ℂ) ^ (s - 1 / 2) *
            cosineSeriesCoeff (ellipseBasePower ((a / b) ^ 2) s) (4 * q)) := by ring
    _ = _ := by rw [ellipse_fourier_functional_equation hc hs hq]

/-- **Repaired Theorem 35 (explicit Gamma-series form, Eq. (10), lines 830–837)**:
for $0 < b < a$, $c = (a/b)^2$, $d = 1 - c$, $q \ge 1$, and $s \in \mathbb{C} \setminus \mathbb{Z}$,
the repaired $4q$-th cosine-power series satisfies the exact Gamma-ratio identity. -/
theorem ellipse_fourier_series_functional_equation {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) {s : ℂ} (hs : ∀ n : ℤ, s ≠ (n : ℂ)) {q : ℕ} (hq : 1 ≤ q) :
    let c : ℝ := (a / b) ^ 2
    let d : ℝ := 1 - c
    (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
        ((a : ℂ) ^ (2 * s)) * (c : ℂ) ^ (-s) *
        ∑' j : ℕ,
          (((2 * j + 4 * q).choose j : ℕ) : ℂ) * (-1 : ℂ) ^ (j + 2 * q) *
            Complex.Gamma (s + (j + 2 * q : ℕ)) * ((d / c : ℝ) : ℂ) ^ (j + 2 * q) /
            (((j + 2 * q)! : ℂ) * Complex.Gamma s * (2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ j) =
      (a : ℂ) * (b : ℂ) ^ (2 * s - 1) * (c : ℂ) ^ (-(1 - s)) *
        ∑' j : ℕ,
          (((2 * j + 4 * q).choose j : ℕ) : ℂ) * (-1 : ℂ) ^ (j + 2 * q) *
            Complex.Gamma (1 - s + (j + 2 * q : ℕ)) * ((d / c : ℝ) : ℂ) ^ (j + 2 * q) /
            (((j + 2 * q)! : ℂ) * Complex.Gamma (1 - s) *
              (2 : ℂ) ^ (4 * q - 1) * (4 : ℂ) ^ j) := by
  intro c d
  have hc1 : 1 < c := by
    have hab : 1 < a / b := (one_lt_div hb).mpr hba
    dsimp only [c]
    nlinarith
  have hc : 1 / 2 < c := by linarith
  have hs_neg : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m ↦ by simpa using hs (-(m : ℤ))
  have h1s_neg : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m h ↦
    hs ((m : ℤ) + 1) (by push_cast; linear_combination -h)
  have hL := cosineSeriesCoeff_ellipseBasePower_eq_Gamma_tsum hc hs_neg hq
  have hR := cosineSeriesCoeff_ellipseBasePower_eq_Gamma_tsum hc h1s_neg hq
  have hfe := ellipse_fourier_functional_equation_axes ha hb hba hs hq
  change (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * q) * Complex.Gamma (s - 2 * q))) *
      ((a : ℂ) ^ (2 * s)) * cosineSeriesCoeff (ellipseBasePower c s) (4 * q) =
    (a : ℂ) * (b : ℂ) ^ (2 * s - 1) *
      cosineSeriesCoeff (ellipseBasePower c (1 - s)) (4 * q) at hfe
  rw [hL, hR] at hfe
  simpa only [d, mul_assoc] using hfe

end EulerAndTheorem35

/-! ### 4. Source Discrepancy Counterexamples (Lines 807, 819, and 833–835) -/

section Errata

/-- **Erratum counterexample (Section 5, line 807)**: at $r = 1/2, k = 2$,
$\binom{1/2}{2} = -1/8 \neq 3/8 = \frac{\Gamma(1/2 + 2)}{2! \, \Gamma(1/2)}$. -/
theorem binom_gamma_erratum_ne :
    Ring.choose (1 / 2 : ℂ) 2 = -(1 / 8 : ℂ) ∧
      Complex.Gamma (1 / 2 + 2 : ℂ) / (((2)! : ℂ) * Complex.Gamma (1 / 2 : ℂ)) = (3 / 8 : ℂ) ∧
      Ring.choose (1 / 2 : ℂ) 2 ≠
        Complex.Gamma (1 / 2 + 2 : ℂ) / (((2)! : ℂ) * Complex.Gamma (1 / 2 : ℂ)) := by
  have hch : Ring.choose (1 / 2 : ℂ) 2 = -(1 / 8 : ℂ) := by
    have h := Ring.choose_smul_choose (1 / 2 : ℂ) (show 1 ≤ 2 by omega)
    rw [show (2 : ℕ).choose 1 = 2 by decide, nsmul_eq_mul, Ring.choose_one_right,
      show 2 - 1 = 1 by omega, Ring.choose_one_right] at h
    linear_combination h / 2
  have hG12_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG52 : Complex.Gamma (1 / 2 + 2 : ℂ) = (3 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    rw [show (1 / 2 + 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num),
      show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num)]
    ring
  have hgam : Complex.Gamma (1 / 2 + 2 : ℂ) / (((2)! : ℂ) * Complex.Gamma (1 / 2 : ℂ)) =
      (3 / 8 : ℂ) := by
    rw [hG52, show (2)! = 2 by decide]
    push_cast
    field_simp [hG12_ne]
    ring
  refine ⟨hch, hgam, ?_⟩
  rw [hch, hgam]
  norm_num

private theorem choose_two_mul_add_four_step (j : ℕ) :
    2 * (2 * j + 4).choose j ≤ (2 * (j + 1) + 4).choose (j + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ 2 * j + 6 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + 4 by omega)
  rw [show 2 * j + 6 - (j + 1) = j + 5 by omega] at h1
  rw [show 2 * j + 4 - j = j + 4 by omega] at h2
  have hfac1 : (2 * j + 6)! = (2 * j + 6) * (2 * j + 5) * (2 * j + 4)! := by
    rw [show 2 * j + 6 = (2 * j + 5) + 1 by omega, Nat.factorial_succ (2 * j + 5),
      Nat.factorial_succ (2 * j + 4)]
    ring
  have hmul : 2 * (2 * j + 4).choose j * ((j + 1) * (j + 5)) * (j ! * (j + 4)!) ≤
      (2 * j + 6).choose (j + 1) * ((j + 1) * (j + 5)) * (j ! * (j + 4)!) := by
    have hLHS : 2 * (2 * j + 4).choose j * ((j + 1) * (j + 5)) * (j ! * (j + 4)!) =
        2 * (j + 1) * (j + 5) * (2 * j + 4)! := by
      calc 2 * (2 * j + 4).choose j * ((j + 1) * (j + 5)) * (j ! * (j + 4)!)
          = 2 * (j + 1) * (j + 5) * ((2 * j + 4).choose j * j ! * (j + 4)!) := by ring
        _ = 2 * (j + 1) * (j + 5) * (2 * j + 4)! := by rw [h2]
    have hRHS : (2 * j + 6).choose (j + 1) * ((j + 1) * (j + 5)) * (j ! * (j + 4)!) =
        (2 * j + 6) * (2 * j + 5) * (2 * j + 4)! := by
      calc (2 * j + 6).choose (j + 1) * ((j + 1) * (j + 5)) * (j ! * (j + 4)!)
          = (2 * j + 6).choose (j + 1) * ((j + 1) * j !) * ((j + 5) * (j + 4)!) := by ring
        _ = (2 * j + 6).choose (j + 1) * (j + 1)! * (j + 5)! := by
            rw [← Nat.factorial_succ j, ← Nat.factorial_succ (j + 4)]
        _ = (2 * j + 6)! := h1
        _ = (2 * j + 6) * (2 * j + 5) * (2 * j + 4)! := hfac1
    rw [hLHS, hRHS]
    have hquad : 2 * (j + 1) * (j + 5) ≤ (2 * j + 6) * (2 * j + 5) := by nlinarith
    exact Nat.mul_le_mul_right _ hquad
  have hle := Nat.le_of_mul_le_mul_right hmul
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  exact Nat.le_of_mul_le_mul_right hle (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- **Erratum counterexample (Section 5, Eq. (9), line 819)**: for $a = 2, b = 1, q = 1,
s = 3/2$ ($c = 4, d = -3$), the printed RHS series drops $(j + 2q)!$ in the denominator and
writes $2^{2q-1} 2^j$ in place of $2^{4q-1} 4^j$, so its summands diverge in norm to $\infty$
and the series is not summable. -/
theorem ellipse_fourier_rhs_diverges :
    let printedTerm : ℕ → ℂ := fun j ↦
      (((2 * j + 4).choose j : ℕ) : ℂ) *
        ((-3 : ℂ) ^ (j + 2) * Complex.Gamma ((j + 2 : ℕ) - (3 / 2 : ℂ)) /
          ((2 : ℂ) ^ 1 * (4 : ℂ) ^ (j + 2) * Complex.Gamma (-(3 / 2 : ℂ)))) * (1 / 2 : ℂ) ^ j
    Tendsto (fun j : ℕ ↦ ‖printedTerm j‖) atTop atTop ∧ ¬ Summable printedTerm := by
  intro printedTerm
  have hs_neg : ∀ m : ℕ, -(3 / 2 : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [neg_re, div_ofNat_re, re_ofNat, natCast_re] at hre
    have h2 : (2 * m : ℝ) = 3 := by linarith
    have h3 : 2 * m = 3 := by exact_mod_cast h2
    omega
  have hG_ne : Complex.Gamma (-(3 / 2 : ℂ)) ≠ 0 := Complex.Gamma_ne_zero hs_neg
  have hterm_eq (j : ℕ) : printedTerm j =
      (((2 * j + 4).choose j : ℕ) : ℂ) * ((-3 : ℂ) ^ (j + 2) / (32 * (4 : ℂ) ^ j)) *
        (1 / 2 : ℂ) ^ j * (ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ)) := by
    dsimp only [printedTerm]
    rw [show ((j + 2 : ℕ) : ℂ) - (3 / 2 : ℂ) = -(3 / 2 : ℂ) + ((j + 2 : ℕ) : ℂ) by ring,
      ← Complex.Gamma_add_nat_div_Gamma_eq (-(3 / 2 : ℂ)) hs_neg]
    have hpow4 : (4 : ℂ) ^ (j + 2) = 16 * (4 : ℂ) ^ j := by rw [pow_add]; ring
    rw [hpow4]
    field_simp [hG_ne]
    ring
  have hnorm_pos (j : ℕ) : 0 < ‖printedTerm j‖ := by
    rw [hterm_eq]
    have hch : 0 < ((2 * j + 4).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpoch_ne : (ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ)) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, _, hm⟩
      exact hs_neg m (by linear_combination hm)
    have hpoch_pos : 0 < ‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖ :=
      norm_pos_iff.mpr hpoch_ne
    simp only [norm_mul, norm_div, Complex.norm_natCast, norm_pow, _root_.norm_neg,
      norm_ofNat, norm_one]
    positivity
  have hstep : ∀ j ≥ 3, 2 * ‖printedTerm j‖ ≤ ‖printedTerm (j + 1)‖ := by
    intro j hj
    rw [hterm_eq (j + 1), hterm_eq j]
    have hpoch_step : (ascPochhammer ℂ (j + 3)).eval (-(3 / 2 : ℂ)) =
        (ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ)) * ((j : ℂ) + 1 / 2) := by
      rw [ascPochhammer_succ_eval]
      congr 1
      push_cast
      ring
    have hpoch_norm : ‖(ascPochhammer ℂ (j + 3)).eval (-(3 / 2 : ℂ))‖ =
        ‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖ * ((j : ℝ) + 1 / 2) := by
      rw [hpoch_step, norm_mul, show ((j : ℂ) + 1 / 2) = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hpow_step : ‖(-3 : ℂ) ^ (j + 1 + 2) / (32 * (4 : ℂ) ^ (j + 1))‖ * ‖(1 / 2 : ℂ) ^ (j + 1)‖ =
        (3 / 8 : ℝ) * (‖(-3 : ℂ) ^ (j + 2) / (32 * (4 : ℂ) ^ j)‖ * ‖(1 / 2 : ℂ) ^ j‖) := by
      simp only [norm_div, norm_mul, norm_pow, _root_.norm_neg, norm_ofNat, norm_one]
      rw [pow_succ _ (j + 2), pow_succ _ j, pow_succ _ j]
      ring
    have hch_step : (2 : ℝ) * ((2 * j + 4).choose j : ℝ) ≤
        ((2 * (j + 1) + 4).choose (j + 1) : ℝ) := by
      exact_mod_cast choose_two_mul_add_four_step j
    have hj_ge : (2 : ℝ) ≤ 2 * (3 / 8 : ℝ) * ((j : ℝ) + 1 / 2) := by
      have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    simp only [norm_mul, Complex.norm_natCast]
    rw [hpoch_norm]
    calc 2 * (((2 * j + 4).choose j : ℝ) * ‖(-3 : ℂ) ^ (j + 2) / (32 * (4 : ℂ) ^ j)‖ *
            ‖(1 / 2 : ℂ) ^ j‖ * ‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖)
        ≤ (2 * (3 / 8 : ℝ) * ((j : ℝ) + 1 / 2)) *
            (((2 * j + 4).choose j : ℝ) * ‖(-3 : ℂ) ^ (j + 2) / (32 * (4 : ℂ) ^ j)‖ *
              ‖(1 / 2 : ℂ) ^ j‖ * ‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖) := by
          gcongr
      _ = (2 * ((2 * j + 4).choose j : ℝ)) *
            ((3 / 8 : ℝ) * (‖(-3 : ℂ) ^ (j + 2) / (32 * (4 : ℂ) ^ j)‖ * ‖(1 / 2 : ℂ) ^ j‖)) *
            (‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖ * ((j : ℝ) + 1 / 2)) := by ring
      _ ≤ ((2 * (j + 1) + 4).choose (j + 1) : ℝ) *
            (‖(-3 : ℂ) ^ (j + 1 + 2) / (32 * (4 : ℂ) ^ (j + 1))‖ * ‖(1 / 2 : ℂ) ^ (j + 1)‖) *
            (‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖ * ((j : ℝ) + 1 / 2)) := by
          rw [← hpow_step]
          gcongr
      _ = ((2 * (j + 1) + 4).choose (j + 1) : ℝ) *
            ‖(-3 : ℂ) ^ (j + 1 + 2) / (32 * (4 : ℂ) ^ (j + 1))‖ * ‖(1 / 2 : ℂ) ^ (j + 1)‖ *
            (‖(ascPochhammer ℂ (j + 2)).eval (-(3 / 2 : ℂ))‖ * ((j : ℝ) + 1 / 2)) := by ring
  have hgeom (k : ℕ) : (2 : ℝ) ^ k * ‖printedTerm 3‖ ≤ ‖printedTerm (k + 3)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      calc (2 : ℝ) * ((2 : ℝ) ^ k * ‖printedTerm 3‖)
          ≤ 2 * ‖printedTerm (k + 3)‖ := by gcongr
        _ ≤ ‖printedTerm (k + 3 + 1)‖ := hstep (k + 3) (by omega)
        _ = ‖printedTerm ((k + 1) + 3)‖ := by rw [Nat.add_right_comm]
  have htend : Tendsto (fun j : ℕ ↦ ‖printedTerm j‖) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 3]
    have h2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * ‖printedTerm 3‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
        (hnorm_pos 3)
    exact tendsto_atTop_mono hgeom h2
  refine ⟨htend, fun hsum ↦ ?_⟩
  have ht0 : Tendsto (fun j : ℕ ↦ ‖printedTerm j‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using hsum.tendsto_cofinite_zero.norm
  exact not_tendsto_nhds_of_tendsto_atTop htend 0 ht0

/-- **Erratum counterexample (Section 5, Theorem 35, lines 833–835)**: at $a = 2, b = 1, q = 1,
$s = 1/2$, the $4$-th Fourier coefficient $\widetilde{E_{\mathrm{base}}(4, 1/2)}(4)$ has strictly
positive real part, $\frac{\Gamma(1/2)^2}{\Gamma(5/2)\Gamma(-3/2)} = 1$, and the printed prefactors
$\pi^{-1/2}\Gamma(1/2)(ab)^1$ vs $\pi^{-1/2}\Gamma(1/2)(ab)^{-1/2}$ are unequal because
$2 \neq 2^{-1/2}$. -/
theorem ellipse_thm35_erratum_factor_ne :
    let c : ℝ := (2 / 1) ^ 2
    let s : ℂ := 1 / 2
    let coeff := cosineSeriesCoeff (ellipseBasePower c s) (4 * 1)
    let printedLHS : ℂ :=
      (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((2 * 1 : ℝ) : ℂ) ^ (2 * s) * coeff
    let printedRHS : ℂ :=
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        (Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * 1) * Complex.Gamma (s - 2 * 1))) *
        ((2 * 1 : ℝ) : ℂ) ^ (2 * s - 3 / 2) *
        cosineSeriesCoeff (ellipseBasePower c (1 - s)) (4 * 1)
    0 < coeff.re ∧
      Complex.Gamma s ^ 2 / (Complex.Gamma (s + 2 * 1) * Complex.Gamma (s - 2 * 1)) = 1 ∧
      printedLHS ≠ printedRHS := by
  intro c s coeff printedLHS printedRHS
  have hc : 1 / 2 < c := by dsimp only [c]; norm_num
  have hcoeff_eq := cosineSeriesCoeff_ellipseBasePower_eq_hypergeometric hc s (q := 1) (by omega)
  have h2F1_pos : 0 <
      (ordinaryHypergeometric (s + 2 * (1 : ℕ)) (2 * (1 : ℕ) + 1 / 2) (4 * (1 : ℕ) + 1)
        (1 - (c : ℂ)⁻¹)).re := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    simp only [Nat.cast_one]
    have hs_norm : ‖1 - (c : ℂ)⁻¹‖ < 1 := by
      dsimp only [c]
      norm_num
    have hsum := (hasSum_ordinaryHypergeometric (s + 2 * (1 : ℕ)) (2 * (1 : ℕ) + 1 / 2)
      (4 * (1 : ℕ) + 1) hs_norm).summable
    have hsum_term : Summable fun n : ℕ ↦
        (((n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval (s + 2 * (1 : ℂ)) *
          (ascPochhammer ℂ n).eval (2 * (1 : ℂ) + 1 / 2) *
          ((ascPochhammer ℂ n).eval (4 * (1 : ℂ) + 1))⁻¹) • (1 - (c : ℂ)⁻¹) ^ n) := by
      refine hsum.congr fun n ↦ ?_
      simp only [ordinaryHypergeometricCoefficient, smul_eq_mul, Nat.cast_one]
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_term]
    have hterm_re (n : ℕ) : Complex.reCLM
        (((n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval (s + 2 * (1 : ℂ)) *
          (ascPochhammer ℂ n).eval (2 * (1 : ℂ) + 1 / 2) *
          ((ascPochhammer ℂ n).eval (4 * (1 : ℂ) + 1))⁻¹) • (1 - (c : ℂ)⁻¹) ^ n) =
        (n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval (5 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (5 / 2 : ℝ) *
          ((ascPochhammer ℝ n).eval (5 : ℝ))⁻¹ * (3 / 4 : ℝ) ^ n := by
      have hpoch_coe : ∀ (r : ℝ) (m : ℕ),
          (ascPochhammer ℂ m).eval (r : ℂ) = ↑((ascPochhammer ℝ m).eval r) := fun r m ↦ by
        change (ascPochhammer ℂ m).eval (Complex.ofRealHom r) =
          Complex.ofRealHom ((ascPochhammer ℝ m).eval r)
        rw [← ascPochhammer_map Complex.ofRealHom m, Polynomial.eval_map_apply]
      have hs1 : s + 2 * (1 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by dsimp only [s]; norm_num
      have hs2 : 2 * (1 : ℂ) + 1 / 2 = ((5 / 2 : ℝ) : ℂ) := by norm_num
      have hs3 : 4 * (1 : ℂ) + 1 = ((5 : ℝ) : ℂ) := by norm_num
      have hc34 : 1 - (c : ℂ)⁻¹ = ((3 / 4 : ℝ) : ℂ) := by dsimp only [c]; norm_num
      rw [smul_eq_mul, hs1, hs2, hs3, hc34, hpoch_coe, hpoch_coe]
      have hreal : (n !⁻¹ : ℂ) * ↑((ascPochhammer ℝ n).eval (5 / 2)) *
            ↑((ascPochhammer ℝ n).eval (5 / 2)) * (↑((ascPochhammer ℝ n).eval 5))⁻¹ *
            ((3 / 4 : ℝ) : ℂ) ^ n =
          (((n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval (5 / 2) * (ascPochhammer ℝ n).eval (5 / 2) *
            ((ascPochhammer ℝ n).eval 5)⁻¹ * (3 / 4 : ℝ) ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.reCLM_apply, Complex.ofReal_re]
    have hnonneg : ∀ n : ℕ, 0 ≤ Complex.reCLM
        (((n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval (s + 2 * (1 : ℂ)) *
          (ascPochhammer ℂ n).eval (2 * (1 : ℂ) + 1 / 2) *
          ((ascPochhammer ℂ n).eval (4 * (1 : ℂ) + 1))⁻¹) • (1 - (c : ℂ)⁻¹) ^ n) := by
      intro n
      rw [hterm_re n]
      have h1 := (ascPochhammer_pos n (5 / 2 : ℝ) (by norm_num)).le
      have h2 := (ascPochhammer_pos n (5 : ℝ) (by norm_num)).le
      positivity
    have h0 : Complex.reCLM
        (((0 !⁻¹ : ℂ) * (ascPochhammer ℂ 0).eval (s + 2 * (1 : ℂ)) *
          (ascPochhammer ℂ 0).eval (2 * (1 : ℂ) + 1 / 2) *
          ((ascPochhammer ℂ 0).eval (4 * (1 : ℂ) + 1))⁻¹) • (1 - (c : ℂ)⁻¹) ^ 0) = 1 := by
      rw [hterm_re 0]
      simp
    have hle := (Complex.reCLM.summable hsum_term).le_tsum 0 fun n _ ↦ hnonneg n
    linarith
  have hpre_eq : (2 * (ascPochhammer ℂ (2 * 1)).eval s *
        (ascPochhammer ℂ (2 * 1)).eval (1 / 2) / ((4 * 1)! : ℂ)) *
      (c : ℂ) ^ (-s) * (((1 - c) / c : ℝ) : ℂ) ^ (2 * 1) = ((27 / 2048 : ℝ) : ℂ) := by
    dsimp only [c, s]
    have hc4 : ((4 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show -(1 / 2 : ℂ) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num)]
      congr 1
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Hypergeometric.ascPochhammer_eval_succ_left, ascPochhammer_one,
      show (4 * 1)! = 24 by decide,
      show (((2 / 1 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((4 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) by
        norm_num,
      hc4]
    norm_num
  have hcoeff_pos : 0 < coeff.re := by
    dsimp only [coeff]
    rw [hcoeff_eq, hpre_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (by norm_num) h2F1_pos
  have hG12_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG52 : Complex.Gamma (s + 2 * 1) = (3 / 4 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    dsimp only [s]
    rw [show (1 / 2 : ℂ) + 2 * 1 = (3 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num),
      show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num)]
    ring
  have hGm32 : Complex.Gamma (s - 2 * 1) = (4 / 3 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    dsimp only [s]
    have h1 : Complex.Gamma (-(1 / 2 : ℂ)) = (-(3 / 2 : ℂ)) * Complex.Gamma (-(3 / 2 : ℂ)) := by
      conv_lhs =>
        rw [show -(1 / 2 : ℂ) = -(3 / 2 : ℂ) + 1 by norm_num,
          Complex.Gamma_add_one _ (by norm_num)]
    have h2 : Complex.Gamma (1 / 2 : ℂ) = (-(1 / 2 : ℂ)) * Complex.Gamma (-(1 / 2 : ℂ)) := by
      conv_lhs =>
        rw [show (1 / 2 : ℂ) = -(1 / 2 : ℂ) + 1 by norm_num,
          Complex.Gamma_add_one _ (by norm_num)]
    have h3 : Complex.Gamma (1 / 2 : ℂ) = (3 / 4 : ℂ) * Complex.Gamma (-(3 / 2 : ℂ)) := by
      rw [h2, h1]; ring
    rw [show (1 / 2 : ℂ) - 2 * 1 = -(3 / 2 : ℂ) by norm_num]
    linear_combination -(4 / 3 : ℂ) * h3
  have hratio : Complex.Gamma s ^ 2 /
      (Complex.Gamma (s + 2 * 1) * Complex.Gamma (s - 2 * 1)) = 1 := by
    dsimp only [s]
    rw [show (1 / 2 : ℂ) + 2 * 1 = s + 2 * 1 from rfl, hG52,
      show (1 / 2 : ℂ) - 2 * 1 = s - 2 * 1 from rfl, hGm32]
    field_simp [hG12_ne]
  refine ⟨hcoeff_pos, hratio, fun heq ↦ ?_⟩
  have h1s : 1 - s = s := by dsimp only [s]; norm_num
  have hcoeff_ne : coeff ≠ 0 := fun h0 ↦ hcoeff_pos.ne' (by rw [h0, Complex.zero_re])
  have hpi_ne : (Real.pi : ℂ) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hGs_ne : Complex.Gamma s ≠ 0 := by dsimp only [s]; exact hG12_ne
  dsimp only [coeff, printedLHS, printedRHS] at heq
  rw [h1s, hratio] at heq
  simp only [mul_one] at heq
  have heq' : ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * coeff) * ((2 : ℝ) : ℂ) ^ (2 * s) =
      ((Real.pi : ℂ) ^ (-s) * Complex.Gamma s * coeff) * ((2 : ℝ) : ℂ) ^ (2 * s - 3 / 2) := by
    dsimp only [coeff]
    simp only [mul_one]
    linear_combination heq
  have hpow_eq := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hpi_ne hGs_ne) hcoeff_ne) heq'
  have hnorm := congrArg norm hpow_eq
  have hn1 : ‖((2 : ℝ) : ℂ) ^ (2 * s)‖ = (2 : ℝ) := by
    dsimp only [s]
    norm_num
  have hn2 : ‖((2 : ℝ) : ℂ) ^ (2 * s - 3 / 2)‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp only [s]
    rw [show 2 * (1 / 2 : ℂ) - 3 / 2 = -(1 / 2 : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simp
  rw [hn1, hn2] at hnorm
  have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  linarith

end Errata

end Papers.arxiv_1810_00382
