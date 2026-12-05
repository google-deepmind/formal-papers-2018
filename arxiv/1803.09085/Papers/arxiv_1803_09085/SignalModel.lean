module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros-Apostolos A. Boulogeorgos,
   Nestor D. Chatzidiamantis, George K. Karagiannidis, "Spectrum Sensing with Multiple Primary
   Users over Fading Channels", arXiv:1803.09085 (v1), https://arxiv.org/abs/1803.09085, DOI:
   https://doi.org/10.1109/LCOMM.2016.2554545. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_09085.Occupancy
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Multi-Primary-User Baseband Signal Model and Conditional Energy Statistics

This module formalizes the multiple-primary-user (multi-PU) baseband received signal model, the
classical energy detector test statistic, conditional per-component Gaussian variances and laws
under independent circular-symmetric complex Gaussian transmitted signals and additive white
Gaussian noise, and the conditional chi-squared cumulative distribution function (including the
all-idle closed-form specialization) from `arXiv:1803.09085v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_09085.receivedSignalSample`: baseband received signal sample
  $y(n) \in \mathbb{C}$ under flat fading and path loss (`receivedSignalSample_eq_sum_activePUs`,
  `receivedSignalSample_allIdleConfig`).
* `Papers.arxiv_1803_09085.energyTestStatistic`,
  `Papers.arxiv_1803_09085.receivedEnergyTestStatistic`: classical energy detector test
  statistic $T$ over $N_s$ complex samples (`energyTestStatistic_eq_sum_re_sq_add_im_sq`) and its
  direct composition with `receivedSignalSample`.
* `Papers.arxiv_1803_09085.condComponentVariance`: conditional per-component variance
  $\sigma^2(H, \Theta)$ (`condComponentVariance_allIdleConfig`, `condComponentVariance_pos`),
  derived directly from mutually independent zero-mean circular-symmetric complex random variables
  via `second_moments_receivedSignalSample_of_iIndepFun` and from independent proper complex
  Gaussian processes via `hasLaw_re_im_receivedSignalSample_properComplexGaussian`.
* `Papers.arxiv_1803_09085.condEnergyMeasure`, `Papers.arxiv_1803_09085.condEnergyCDF`:
  conditional law and cumulative distribution function of the energy test statistic given
  $\sigma^2$, derived both for abstract Gaussian samples
  (`hasLaw_energyTestStatistic_condEnergyMeasure`) and end-to-end on
  `receivedEnergyTestStatistic` (`hasLaw_receivedEnergyTestStatistic_condEnergyMeasure`,
  `cdf_receivedEnergyTestStatistic_eq_condEnergyCDF`), linked to `ProbabilityTheory.cdf` via
  `cdf_condEnergyMeasure_eq_condEnergyCDF`, and expanded for integer $N_s \ge 1$ via
  `condEnergyCDF_eq_one_sub_sum`.
* `Papers.arxiv_1803_09085.allIdleEnergyCDF`,
  `Papers.arxiv_1803_09085.allIdleEnergyCDF_eq_one_sub_sum`,
  `Papers.arxiv_1803_09085.cdf_receivedEnergyTestStatistic_allIdleConfig_eq_one_sub_sum`:
  closed-form cumulative distribution function of the energy test statistic when all primary users
  are idle (Lemma 1).

## Source correspondence

* `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`
  (`arXiv:1803.09085v1`):
  - Eq. (1) (`\label{Eq:Received_signal_multiple_PUs}`, line 129): `receivedSignalSample`,
    `receivedSignalSample_eq_sum_activePUs`, `receivedSignalSample_allIdleConfig`.
  - Section III (`\label{sec:Probabilities}`, lines 141–175):
    - Eq. (2) (`\label{ED_classic}`, line 145): `energyTestStatistic`,
      `energyTestStatistic_eq_sum_re_sq_add_im_sq`, `receivedEnergyTestStatistic`.
    - Eq. (3) (`\label{Eq:sigma_MPU}`, line 156): `condComponentVariance`,
      `condComponentVariance_allIdleConfig`, `second_moments_receivedSignalSample_of_iIndepFun`,
      `hasLaw_re_im_receivedSignalSample_properComplexGaussian`.
    - Eq. (4) (`\label{eq:ideal_cond0}`, line 163): `condEnergyMeasure`, `condEnergyCDF`,
      `hasLaw_energyTestStatistic_condEnergyMeasure`,
      `hasLaw_receivedEnergyTestStatistic_condEnergyMeasure`,
      `condEnergyCDF_eq_regularizedGamma`, `cdf_condEnergyMeasure_eq_condEnergyCDF`,
      `cdf_receivedEnergyTestStatistic_eq_condEnergyCDF`.
    - Eq. (5) (`\label{eq:ideal_cond}`, line 169): `condEnergyCDF_eq_one_sub_sum`,
      `cdf_receivedEnergyTestStatistic_eq_one_sub_sum`, `condEnergyCDF_ne_printed_eq5_at_one`.
  - Lemma 1 (`\label{Eq:CDF_FA_MPU_all_idle}`, Eq. (11), lines 239–249): `allIdleEnergyCDF`,
    `allIdleEnergyCDF_eq_one_sub_sum`,
    `cdf_receivedEnergyTestStatistic_allIdleConfig_eq_allIdleEnergyCDF`,
    `cdf_receivedEnergyTestStatistic_allIdleConfig_eq_one_sub_sum`.

## Formalization notes

* In Eq. (5) (`\label{eq:ideal_cond}`, line 169 of `arXiv:1803.09085v1`), the integer-$N_s$
  expansion of Eq. (4) (`\label{eq:ideal_cond0}`) is printed with argument $N_s x / \sigma^2$ inside
  the power and exponential instead of $N_s x / (2 \sigma^2)$. The subsequent derivations in the
  paper (including Theorem 1 line 211 and Lemma 1 line 248, where substituting
  $\sigma^2 = \sigma_w^2 / 2$ yields $N_s x / (2 \sigma^2) = N_s x / \sigma_w^2$) use the factor of
  $2$ from Eq. (4). Theorem `condEnergyCDF_eq_one_sub_sum` proves the exact expansion with
  $N_s x / (2 \sigma^2)$, and `condEnergyCDF_ne_printed_eq5_at_one` gives a concrete counterexample
  to the printed expression at $N_s = 1$, $\sigma^2 = 1$, $x = 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_1803_09085

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### Baseband received signal model -/

/-- Baseband equivalent received signal sample
$y(n) = \sum_{i=1}^M \theta_i h_i(n) d_i^{-\xi_i/2} s_i(n) + w(n) \in \mathbb{C}$ at the secondary
user detector under occupancy configuration `Θ`, distances `d`, path-loss exponents `ξ`, fading
gains `h`, transmitted primary-user signal samples `s`, and additive noise sample `w`. -/
def receivedSignalSample {M : ℕ} (Θ : OccupancyConfig M) (d ξ : Fin M → ℝ)
    (h s : Fin M → ℂ) (w : ℂ) : ℂ :=
  (∑ i : Fin M, (puIndicator Θ i : ℂ) * h i * ((d i ^ (-(ξ i / 2)) : ℝ) : ℂ) * s i) + w

/-- Unfolding lemma for `receivedSignalSample`. -/
theorem receivedSignalSample_def {M : ℕ} (Θ : OccupancyConfig M) (d ξ : Fin M → ℝ)
    (h s : Fin M → ℂ) (w : ℂ) :
    receivedSignalSample Θ d ξ h s w =
      (∑ i : Fin M, (puIndicator Θ i : ℂ) * h i * ((d i ^ (-(ξ i / 2)) : ℝ) : ℂ) * s i) + w := by
  rfl

/-- The received signal sample is the sum over the active primary users `activePUs Θ` plus the
additive noise sample `w`. -/
theorem receivedSignalSample_eq_sum_activePUs {M : ℕ} (Θ : OccupancyConfig M) (d ξ : Fin M → ℝ)
    (h s : Fin M → ℂ) (w : ℂ) :
    receivedSignalSample Θ d ξ h s w =
      (∑ i ∈ activePUs Θ, h i * ((d i ^ (-(ξ i / 2)) : ℝ) : ℂ) * s i) + w := by
  rw [receivedSignalSample, activePUs_def, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [puIndicator_def]
  cases Θ i <;> simp

/-- When all primary users are idle ($\Theta = \Theta_0$), the received signal sample reduces to the
additive noise sample $w(n)$. -/
@[simp, grind =]
theorem receivedSignalSample_allIdleConfig {M : ℕ} (d ξ : Fin M → ℝ)
    (h s : Fin M → ℂ) (w : ℂ) :
    receivedSignalSample (allIdleConfig M) d ξ h s w = w := by
  simp [receivedSignalSample_eq_sum_activePUs]

/-! ### Classical energy detector test statistic and conditional variance -/

/-- Classical energy detector test statistic
$T = \frac{1}{N_s} \sum_{n=0}^{N_s - 1} |y(n)|^2$ over `N_s` complex samples. -/
def energyTestStatistic (N_s : ℕ) (y : Fin N_s → ℂ) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, ‖y n‖ ^ 2

/-- Unfolding lemma for `energyTestStatistic`. -/
theorem energyTestStatistic_def (N_s : ℕ) (y : Fin N_s → ℂ) :
    energyTestStatistic N_s y = (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, ‖y n‖ ^ 2 := by rfl

/-- Decomposition of the energy test statistic into the sum of squared real and imaginary parts
$T = \frac{1}{N_s} \sum_{n=0}^{N_s - 1} (\Re\{y(n)\}^2 + \Im\{y(n)\}^2)$. -/
theorem energyTestStatistic_eq_sum_re_sq_add_im_sq (N_s : ℕ) (y : Fin N_s → ℂ) :
    energyTestStatistic N_s y =
      (N_s : ℝ)⁻¹ * ∑ n : Fin N_s, ((y n).re ^ 2 + (y n).im ^ 2) := by
  rw [energyTestStatistic]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The energy test statistic is always nonnegative. -/
theorem energyTestStatistic_nonneg (N_s : ℕ) (y : Fin N_s → ℂ) :
    0 ≤ energyTestStatistic N_s y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_s))
    (Finset.sum_nonneg fun n _ ↦ sq_nonneg ‖y n‖)

/-- End-to-end energy detector test statistic
$T = \frac{1}{N_s} \sum_{n=0}^{N_s - 1} \left|\sum_{i=1}^M \theta_i h_i d_i^{-\xi_i/2} s_i(n) +
w(n)\right|^2$ obtained by composing `energyTestStatistic` (Eq. (2)) directly with
`receivedSignalSample` (Eq. (1)). -/
def receivedEnergyTestStatistic {M : ℕ} (N_s : ℕ) (Θ : OccupancyConfig M) (d ξ : Fin M → ℝ)
    (h : Fin M → ℂ) (s : Fin N_s → Fin M → ℂ) (w : Fin N_s → ℂ) : ℝ :=
  energyTestStatistic N_s (fun n ↦ receivedSignalSample Θ d ξ h (s n) (w n))

/-- Unfolding lemma for `receivedEnergyTestStatistic`. -/
theorem receivedEnergyTestStatistic_def {M : ℕ} (N_s : ℕ) (Θ : OccupancyConfig M)
    (d ξ : Fin M → ℝ) (h : Fin M → ℂ) (s : Fin N_s → Fin M → ℂ) (w : Fin N_s → ℂ) :
    receivedEnergyTestStatistic N_s Θ d ξ h s w =
      energyTestStatistic N_s (fun n ↦ receivedSignalSample Θ d ξ h (s n) (w n)) := by rfl

/-- When all primary users are idle ($\Theta = \Theta_0$), `receivedEnergyTestStatistic` reduces to
the noise-only energy test statistic `energyTestStatistic N_s w`. -/
@[simp, grind =]
theorem receivedEnergyTestStatistic_allIdleConfig {M : ℕ} (N_s : ℕ) (d ξ : Fin M → ℝ)
    (h : Fin M → ℂ) (s : Fin N_s → Fin M → ℂ) (w : Fin N_s → ℂ) :
    receivedEnergyTestStatistic N_s (allIdleConfig M) d ξ h s w = energyTestStatistic N_s w := by
  simp [receivedEnergyTestStatistic]

/-- `receivedEnergyTestStatistic` is always nonnegative. -/
theorem receivedEnergyTestStatistic_nonneg {M : ℕ} (N_s : ℕ) (Θ : OccupancyConfig M)
    (d ξ : Fin M → ℝ) (h : Fin M → ℂ) (s : Fin N_s → Fin M → ℂ) (w : Fin N_s → ℂ) :
    0 ≤ receivedEnergyTestStatistic N_s Θ d ξ h s w :=
  energyTestStatistic_nonneg N_s _

/-- Conditional variance $\sigma^2(H, \Theta) = \sum_{i=1}^M \theta_i |h_i|^2 d_i^{-\xi_i}
\frac{\sigma_{s_i}^2}{2} + \frac{\sigma_w^2}{2}$ of the real and imaginary components of the
received signal given channel realization `h` and primary-user occupancy configuration `Θ`. -/
def condComponentVariance {M : ℕ} (Θ : OccupancyConfig M) (d ξ σ_s_sq : Fin M → ℝ)
    (σ_w_sq : ℝ) (h : Fin M → ℂ) : ℝ :=
  (∑ i : Fin M, puIndicator Θ i * ‖h i‖ ^ 2 * d i ^ (-ξ i) * (σ_s_sq i / 2)) + σ_w_sq / 2

/-- Unfolding lemma for `condComponentVariance`. -/
theorem condComponentVariance_def {M : ℕ} (Θ : OccupancyConfig M) (d ξ σ_s_sq : Fin M → ℝ)
    (σ_w_sq : ℝ) (h : Fin M → ℂ) :
    condComponentVariance Θ d ξ σ_s_sq σ_w_sq h =
      (∑ i : Fin M, puIndicator Θ i * ‖h i‖ ^ 2 * d i ^ (-ξ i) * (σ_s_sq i / 2)) +
        σ_w_sq / 2 := by rfl

/-- The conditional per-component variance expressed as a sum over the active primary users
`activePUs Θ`. -/
theorem condComponentVariance_eq_sum_activePUs {M : ℕ} (Θ : OccupancyConfig M)
    (d ξ σ_s_sq : Fin M → ℝ) (σ_w_sq : ℝ) (h : Fin M → ℂ) :
    condComponentVariance Θ d ξ σ_s_sq σ_w_sq h =
      (∑ i ∈ activePUs Θ, ‖h i‖ ^ 2 * d i ^ (-ξ i) * (σ_s_sq i / 2)) + σ_w_sq / 2 := by
  rw [condComponentVariance, ← sum_puIndicator_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When all primary users are idle ($\Theta = \Theta_0$), the conditional per-component variance is
$\sigma_w^2 / 2$, independent of the channel realization `h`. -/
@[simp, grind =]
theorem condComponentVariance_allIdleConfig {M : ℕ} (d ξ σ_s_sq : Fin M → ℝ)
    (σ_w_sq : ℝ) (h : Fin M → ℂ) :
    condComponentVariance (allIdleConfig M) d ξ σ_s_sq σ_w_sq h = σ_w_sq / 2 := by
  simp [condComponentVariance_eq_sum_activePUs]

/-- Twice the all-idle conditional component variance equals the complex noise variance
$\sigma_w^2$. -/
theorem two_mul_condComponentVariance_allIdleConfig {M : ℕ} (d ξ σ_s_sq : Fin M → ℝ)
    (σ_w_sq : ℝ) (h : Fin M → ℂ) :
    2 * condComponentVariance (allIdleConfig M) d ξ σ_s_sq σ_w_sq h = σ_w_sq := by
  rw [condComponentVariance_allIdleConfig]
  ring

/-- The conditional per-component variance is nonnegative whenever distances, signal variances, and
noise variance are nonnegative. -/
theorem condComponentVariance_nonneg {M : ℕ} (Θ : OccupancyConfig M)
    {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (hσs : ∀ i, 0 ≤ σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 ≤ σ_w_sq) (h : Fin M → ℂ) :
    0 ≤ condComponentVariance Θ d ξ σ_s_sq σ_w_sq h := by
  refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (puIndicator_nonneg Θ i) (sq_nonneg _))
    (Real.rpow_nonneg (hd i) _)) (div_nonneg (hσs i) zero_le_two)

/-- The conditional per-component variance is strictly positive whenever the noise variance is
strictly positive and distances and signal variances are nonnegative. -/
theorem condComponentVariance_pos {M : ℕ} (Θ : OccupancyConfig M)
    {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (hσs : ∀ i, 0 ≤ σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ) :
    0 < condComponentVariance Θ d ξ σ_s_sq σ_w_sq h := by
  refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ ?_) (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (puIndicator_nonneg Θ i) (sq_nonneg _))
    (Real.rpow_nonneg (hd i) _)) (div_nonneg (hσs i) zero_le_two)

/-! ### Independent circular-symmetric complex Gaussian moments and conditional laws -/

/-- The effective complex channel weight $\theta_i h_i d_i^{-\xi_i / 2}$ of primary user `i` has
squared norm $\theta_i |h_i|^2 d_i^{-\xi_i}$ whenever $d_i \ge 0$. -/
theorem norm_sq_puChannelWeight {M : ℕ} (Θ : OccupancyConfig M) {d : Fin M → ℝ}
    (hd : ∀ i, 0 ≤ d i) (ξ : Fin M → ℝ) (h : Fin M → ℂ) (i : Fin M) :
    ‖(puIndicator Θ i : ℂ) * h i * ((d i ^ (-(ξ i / 2)) : ℝ) : ℂ)‖ ^ 2 =
      puIndicator Θ i * ‖h i‖ ^ 2 * d i ^ (-ξ i) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, puIndicator_sq_eq_self,
    ← Real.rpow_two (d i ^ (-(ξ i / 2))), ← Real.rpow_mul (hd i)]
  congr 2
  ring

private lemma integral_linear_comb₃ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b c : ℝ) {f g k : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hk : Integrable k P) :
    ∫ ω, (a * f ω + b * g ω + c * k ω) ∂P =
      a * (∫ ω, f ω ∂P) + b * (∫ ω, g ω ∂P) + c * (∫ ω, k ω ∂P) := by
  have hab : Integrable (fun ω ↦ a * f ω + b * g ω) P := (hf.const_mul a).add (hg.const_mul b)
  have h1 := integral_add hab (hk.const_mul c)
  have h2 := integral_add (hf.const_mul a) (hg.const_mul b)
  simp only [integral_const_mul] at h1 h2
  exact h1.trans (by rw [h2])

/-- If a complex random variable `s` on `(Ω, P)` has uncorrelated real and imaginary parts with
equal second moments $\sigma_s^2 / 2$, then for any complex gain `c`, the real and imaginary parts
of `c * s` are uncorrelated and each has second moment $\|c\|^2 (\sigma_s^2 / 2)$. -/
theorem circularSymmetric_second_moments_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ℂ) {s : Ω → ℂ} {σ_s_sq : ℝ}
    (hre_int : Integrable (fun ω ↦ (s ω).re ^ 2) P)
    (him_int : Integrable (fun ω ↦ (s ω).im ^ 2) P)
    (hcross_int : Integrable (fun ω ↦ (s ω).re * (s ω).im) P)
    (hre : ∫ ω, (s ω).re ^ 2 ∂P = σ_s_sq / 2)
    (him : ∫ ω, (s ω).im ^ 2 ∂P = σ_s_sq / 2)
    (hcross : ∫ ω, (s ω).re * (s ω).im ∂P = 0) :
    (∫ ω, (c * s ω).re ^ 2 ∂P = ‖c‖ ^ 2 * (σ_s_sq / 2)) ∧
      (∫ ω, (c * s ω).im ^ 2 ∂P = ‖c‖ ^ 2 * (σ_s_sq / 2)) ∧
      (∫ ω, (c * s ω).re * (c * s ω).im ∂P = 0) := by
  have hnorm : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 : (fun ω ↦ (c * s ω).re ^ 2) = fun ω ↦
      c.re ^ 2 * (s ω).re ^ 2 + c.im ^ 2 * (s ω).im ^ 2 +
        (-2 * c.re * c.im) * ((s ω).re * (s ω).im) := by
    ext ω; simp only [Complex.mul_re]; ring
  have h2 : (fun ω ↦ (c * s ω).im ^ 2) = fun ω ↦
      c.re ^ 2 * (s ω).im ^ 2 + c.im ^ 2 * (s ω).re ^ 2 +
        (2 * c.re * c.im) * ((s ω).re * (s ω).im) := by
    ext ω; simp only [Complex.mul_im]; ring
  have h3 : (fun ω ↦ (c * s ω).re * (c * s ω).im) = fun ω ↦
      (c.re * c.im) * (s ω).re ^ 2 + (-(c.re * c.im)) * (s ω).im ^ 2 +
        (c.re ^ 2 - c.im ^ 2) * ((s ω).re * (s ω).im) := by
    ext ω; simp only [Complex.mul_re, Complex.mul_im]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, integral_linear_comb₃ P _ _ _ hre_int him_int hcross_int, hre, him, hcross, ← hnorm]
    ring
  · rw [h2, integral_linear_comb₃ P _ _ _ him_int hre_int hcross_int, hre, him, hcross, ← hnorm]
    ring
  · rw [h3, integral_linear_comb₃ P _ _ _ hre_int him_int hcross_int, hre, him, hcross]
    ring

private lemma integral_mul_sum_of_iIndepFun_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {Z : ι → Ω → ℂ} (hindep : iIndepFun Z P)
    (hZ_meas : ∀ k, AEMeasurable (Z k) P)
    (hZ_memLp : ∀ k, MemLp (Z k) 2 P)
    (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    (f g : ℂ →L[ℝ] ℝ) :
    ∫ ω, f (∑ k, Z k ω) * g (∑ k, Z k ω) ∂P =
      ∑ k, ∫ ω, f (Z k ω) * g (Z k ω) ∂P := by
  have hf_mem (k : ι) : MemLp (fun ω ↦ f (Z k ω)) 2 P :=
    f.comp_memLp' (hZ_memLp k)
  have hg_mem (k : ι) : MemLp (fun ω ↦ g (Z k ω)) 2 P :=
    g.comp_memLp' (hZ_memLp k)
  have hf_mean (k : ι) : ∫ ω, f (Z k ω) ∂P = 0 := by
    rw [f.integral_comp_comm ((hZ_memLp k).integrable one_le_two), hZ_mean k, f.map_zero]
  have hprod_int (j k : ι) : Integrable (fun ω ↦ f (Z j ω) * g (Z k ω)) P :=
    (hf_mem j).integrable_mul (hg_mem k)
  have hcross_zero {j k : ι} (hjk : j ≠ k) :
      ∫ ω, f (Z j ω) * g (Z k ω) ∂P = 0 := by
    have hind : IndepFun (fun ω ↦ f (Z j ω)) (fun ω ↦ g (Z k ω)) P :=
      (hindep.indepFun hjk).comp f.measurable g.measurable
    change ∫ ω, ((fun ω ↦ f (Z j ω)) * (fun ω ↦ g (Z k ω))) ω ∂P = 0
    rw [hind.integral_mul_eq_mul_integral
      (f.measurable.comp_aemeasurable (hZ_meas j)).aestronglyMeasurable
      (g.measurable.comp_aemeasurable (hZ_meas k)).aestronglyMeasurable, hf_mean j, zero_mul]
  have hexpand :
      (fun ω ↦ f (∑ k, Z k ω) * g (∑ k, Z k ω)) =
        fun ω ↦ ∑ j, ∑ k, f (Z j ω) * g (Z k ω) := by
    ext ω
    simp only [map_sum, Finset.sum_mul_sum]
  rw [hexpand, integral_finsetSum Finset.univ
    (fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ hprod_int j k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun k _ ↦ hprod_int j k)]
  exact Finset.sum_eq_single j (fun k _ hkj ↦ hcross_zero hkj.symm) (by simp)

/-- **Equation (3)** (`\label{Eq:sigma_MPU}`): if the transmitted primary-user signals
`s : Fin M → Ω → ℂ` and additive white noise `w : Ω → ℂ` are mutually independent zero-mean
square-integrable circular-symmetric complex random variables with variances `σ_s_sq i` and
`σ_w_sq`, then the real and imaginary components of `receivedSignalSample Θ d ξ h (s · ω) (w ω)`
are uncorrelated ($\mathbb{E}[\Re\{y\}\Im\{y\}] = 0$) and each has variance
$\mathbb{E}[\Re\{y\}^2] = \mathbb{E}[\Im\{y\}^2] = \sigma^2(H, \Theta)$. -/
theorem second_moments_receivedSignalSample_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (Θ : OccupancyConfig M)
    {d : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (ξ σ_s_sq : Fin M → ℝ) (σ_w_sq : ℝ) (h : Fin M → ℂ)
    {s : Fin M → Ω → ℂ} {w : Ω → ℂ}
    (hindep : iIndepFun (Sum.elim s (fun _ : Unit ↦ w)) P)
    (hs_meas : ∀ i, AEMeasurable (s i) P) (hw_meas : AEMeasurable w P)
    (hs_memLp : ∀ i, MemLp (s i) 2 P) (hw_memLp : MemLp w 2 P)
    (hs_mean : ∀ i, ∫ ω, s i ω ∂P = 0) (hw_mean : ∫ ω, w ω ∂P = 0)
    (hs_re : ∀ i, ∫ ω, (s i ω).re ^ 2 ∂P = σ_s_sq i / 2)
    (hs_im : ∀ i, ∫ ω, (s i ω).im ^ 2 ∂P = σ_s_sq i / 2)
    (hs_cross : ∀ i, ∫ ω, (s i ω).re * (s i ω).im ∂P = 0)
    (hw_re : ∫ ω, (w ω).re ^ 2 ∂P = σ_w_sq / 2)
    (hw_im : ∫ ω, (w ω).im ^ 2 ∂P = σ_w_sq / 2)
    (hw_cross : ∫ ω, (w ω).re * (w ω).im ∂P = 0) :
    (∫ ω, (receivedSignalSample Θ d ξ h (fun i ↦ s i ω) (w ω)).re ^ 2 ∂P =
        condComponentVariance Θ d ξ σ_s_sq σ_w_sq h) ∧
      (∫ ω, (receivedSignalSample Θ d ξ h (fun i ↦ s i ω) (w ω)).im ^ 2 ∂P =
        condComponentVariance Θ d ξ σ_s_sq σ_w_sq h) ∧
      (∫ ω, (receivedSignalSample Θ d ξ h (fun i ↦ s i ω) (w ω)).re *
        (receivedSignalSample Θ d ξ h (fun i ↦ s i ω) (w ω)).im ∂P = 0) := by
  let c : Fin M → ℂ := fun i ↦ (puIndicator Θ i : ℂ) * h i * ((d i ^ (-(ξ i / 2)) : ℝ) : ℂ)
  let scaleMap : Fin M ⊕ Unit → ℂ → ℂ := Sum.elim (fun i z ↦ c i * z) (fun _ z ↦ z)
  let Z : Fin M ⊕ Unit → Ω → ℂ := fun k ω ↦ scaleMap k (Sum.elim s (fun _ : Unit ↦ w) k ω)
  have hZ_indep : iIndepFun Z P :=
    hindep.comp scaleMap (fun k ↦ by cases k <;> dsimp [scaleMap] <;> fun_prop)
  have hZ_meas : ∀ k, AEMeasurable (Z k) P := by
    rintro (i | ⟨⟩)
    · exact (measurable_const_mul (c i)).comp_aemeasurable (hs_meas i)
    · exact hw_meas
  have hZ_memLp : ∀ k, MemLp (Z k) 2 P := by
    rintro (i | ⟨⟩)
    · exact (hs_memLp i).const_mul (c i)
    · exact hw_memLp
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := by
    rintro (i | ⟨⟩)
    · change ∫ ω, c i * s i ω ∂P = 0
      rw [integral_const_mul, hs_mean i, mul_zero]
    · exact hw_mean
  have hy_eq (ω : Ω) :
      receivedSignalSample Θ d ξ h (fun i ↦ s i ω) (w ω) = ∑ k : Fin M ⊕ Unit, Z k ω := by
    rw [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
    rfl
  have hs_re_int (i : Fin M) : Integrable (fun ω ↦ (s i ω).re ^ 2) P := by
    have hmul := (Complex.reCLM.comp_memLp' (hs_memLp i)).integrable_mul
      (Complex.reCLM.comp_memLp' (hs_memLp i))
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ (sq (s i ω).re).symm)
  have hs_im_int (i : Fin M) : Integrable (fun ω ↦ (s i ω).im ^ 2) P := by
    have hmul := (Complex.imCLM.comp_memLp' (hs_memLp i)).integrable_mul
      (Complex.imCLM.comp_memLp' (hs_memLp i))
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ (sq (s i ω).im).symm)
  have hs_cross_int (i : Fin M) : Integrable (fun ω ↦ (s i ω).re * (s i ω).im) P :=
    (Complex.reCLM.comp_memLp' (hs_memLp i)).integrable_mul
      (Complex.imCLM.comp_memLp' (hs_memLp i))
  have hterm (i : Fin M) :=
    circularSymmetric_second_moments_const_mul P (c i)
      (hs_re_int i) (hs_im_int i) (hs_cross_int i) (hs_re i) (hs_im i) (hs_cross i)
  have hre_sum :=
    integral_mul_sum_of_iIndepFun_zero hZ_indep hZ_meas hZ_memLp hZ_mean
      Complex.reCLM Complex.reCLM
  have him_sum :=
    integral_mul_sum_of_iIndepFun_zero hZ_indep hZ_meas hZ_memLp hZ_mean
      Complex.imCLM Complex.imCLM
  have hcross_sum :=
    integral_mul_sum_of_iIndepFun_zero hZ_indep hZ_meas hZ_memLp hZ_mean
      Complex.reCLM Complex.imCLM
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hy_eq, sq]
    change ∫ ω, Complex.reCLM (∑ k, Z k ω) * Complex.reCLM (∑ k, Z k ω) ∂P = _
    rw [hre_sum, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
    simp only [Z, scaleMap, Sum.elim_inl, Sum.elim_inr, Complex.reCLM_apply, ← sq]
    rw [hw_re, condComponentVariance]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hterm i).1, norm_sq_puChannelWeight Θ hd ξ h i]
  · simp_rw [hy_eq, sq]
    change ∫ ω, Complex.imCLM (∑ k, Z k ω) * Complex.imCLM (∑ k, Z k ω) ∂P = _
    rw [him_sum, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
    simp only [Z, scaleMap, Sum.elim_inl, Sum.elim_inr, Complex.imCLM_apply, ← sq]
    rw [hw_im, condComponentVariance]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hterm i).2.1, norm_sq_puChannelWeight Θ hd ξ h i]
  · simp_rw [hy_eq]
    change ∫ ω, Complex.reCLM (∑ k, Z k ω) * Complex.imCLM (∑ k, Z k ω) ∂P = 0
    rw [hcross_sum, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton]
    simp only [Z, scaleMap, Sum.elim_inl, Sum.elim_inr, Complex.reCLM_apply, Complex.imCLM_apply]
    rw [hw_cross, add_zero]
    exact Finset.sum_eq_zero fun i _ ↦ (hterm i).2.2

/-- Conditional Gaussian component law of `receivedSignalSample`: if `s_i` (`i : Fin M`) and `w`
are mutually independent zero-mean proper complex Gaussian random variables (modeled via
`TauCeti.Probability.properComplexGaussianMeasure 0` on `Unit → ℂ`) with variances `σ_s_sq i ≥ 0`
and `σ_w_sq ≥ 0`, then the real and imaginary parts of `receivedSignalSample Θ d ξ h (s · ω) (w ω)`
have the independent Gaussian product law `(gaussianReal 0 v).prod (gaussianReal 0 v)` where
`v = (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h).toNNReal`. -/
theorem hasLaw_re_im_receivedSignalSample_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (Θ : OccupancyConfig M)
    {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (hσs : ∀ i, 0 ≤ σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 ≤ σ_w_sq) (h : Fin M → ℂ)
    {s : Fin M → Ω → Unit → ℂ} {w : Ω → Unit → ℂ}
    (hindep : iIndepFun (Sum.elim s (fun _ : Unit ↦ w)) P)
    (hs_law : ∀ i, HasLaw (s i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : HasLaw w
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P) :
    let v := (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h).toNNReal
    HasLaw (fun ω ↦
      ((receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ())).re,
       (receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ())).im))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) P := by
  intro v
  let c : Fin M → ℂ := fun i ↦ (puIndicator Θ i : ℂ) * h i * ((d i ^ (-(ξ i / 2)) : ℝ) : ℂ)
  let scaleMat : Fin M ⊕ Unit → Matrix Unit Unit ℂ :=
    Sum.elim (fun i ↦ Matrix.diagonal fun _ : Unit ↦ c i) (fun _ ↦ 1)
  let baseVar : Fin M ⊕ Unit → ℝ := Sum.elim σ_s_sq (fun _ : Unit ↦ σ_w_sq)
  let termVar : Fin M ⊕ Unit → ℝ :=
    Sum.elim (fun i ↦ puIndicator Θ i * ‖h i‖ ^ 2 * d i ^ (-ξ i) * σ_s_sq i)
      (fun _ : Unit ↦ σ_w_sq)
  let Z : Fin M ⊕ Unit → Ω → Unit → ℂ :=
    fun k ω ↦ (scaleMat k).mulVec (Sum.elim s (fun _ : Unit ↦ w) k ω) + 0
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun k z ↦ (scaleMat k).mulVec z + 0) (fun _ ↦ by fun_prop)
  have hbase_psd (k : Fin M ⊕ Unit) :
      (Matrix.diagonal fun _ : Unit ↦ (baseVar k : ℂ)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun _ ↦ ?_
    rw [Pi.zero_apply, RCLike.nonneg_iff]
    cases k with
    | inl i => exact ⟨hσs i, rfl⟩
    | inr _ => exact ⟨hσw, rfl⟩
  have hZ_law (k : Fin M ⊕ Unit) :
      HasLaw (Z k)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal fun _ : Unit ↦ (termVar k : ℂ))) P := by
    cases k with
    | inl i =>
        have haff := (hs_law i).affine_properComplexGaussianMeasure
          (hbase_psd (Sum.inl i)) (scaleMat (Sum.inl i)) 0
        have hcov :
            scaleMat (Sum.inl i) * (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ)) *
              (scaleMat (Sum.inl i))ᴴ =
              Matrix.diagonal fun _ : Unit ↦ (termVar (Sum.inl i) : ℂ) := by
          ext ⟨⟩ ⟨⟩
          simp only [scaleMat, Sum.elim_inl, termVar, Matrix.mul_apply, Fintype.univ_punit,
            Finset.sum_singleton, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply,
            Complex.star_def]
          have hconj : c i * (σ_s_sq i : ℂ) * (starRingEnd ℂ) (c i) =
              ((‖c i‖ ^ 2 * σ_s_sq i : ℝ) : ℂ) := by
            calc
              c i * (σ_s_sq i : ℂ) * (starRingEnd ℂ) (c i) =
                  (c i * (starRingEnd ℂ) (c i)) * (σ_s_sq i : ℂ) := by ring
              _ = ((‖c i‖ ^ 2 * σ_s_sq i : ℝ) : ℂ) := by
                  rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
          rw [hconj, norm_sq_puChannelWeight Θ hd ξ h i]
        simpa only [Z, Sum.elim_inl, Matrix.mulVec_zero, add_zero, hcov] using haff
    | inr u =>
        cases u
        have haff := hw_law.affine_properComplexGaussianMeasure
          (hbase_psd (Sum.inr ())) (scaleMat (Sum.inr ())) 0
        simpa only [Z, scaleMat, Sum.elim_inr, termVar, Matrix.one_mul, Matrix.conjTranspose_one,
          Matrix.mul_one, Matrix.mulVec_zero, add_zero] using haff
  let X : Fin M ⊕ Unit → Ω → EuclideanSpace ℝ (Unit ⊕ Unit) :=
    fun k ω ↦ TauCeti.complexToRealEuclidean Unit (Z k ω)
  have hX_indep : iIndepFun X P :=
    hZ_indep.comp (fun _ ↦ TauCeti.complexToRealEuclidean Unit) (fun _ ↦ by fun_prop)
  have hX_law (k : Fin M ⊕ Unit) :
      HasLaw (X k)
        (multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance
            (Matrix.diagonal fun _ : Unit ↦ (termVar k : ℂ)))) P := by
    simpa only [X, map_zero] using (hZ_law k).complexToRealEuclidean_properComplexGaussianMeasure
  have hterm_psd (k : Fin M ⊕ Unit) :
      (TauCeti.Probability.complexGaussianRealCovariance
        (Matrix.diagonal fun _ : Unit ↦ (termVar k : ℂ))).PosSemidef := by
    rw [TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff]
    refine Matrix.PosSemidef.diagonal fun _ ↦ ?_
    rw [Pi.zero_apply, RCLike.nonneg_iff]
    cases k with
    | inl i =>
        refine ⟨?_, rfl⟩
        exact mul_nonneg (mul_nonneg (mul_nonneg (puIndicator_nonneg Θ i) (sq_nonneg _))
          (Real.rpow_nonneg (hd i) _)) (hσs i)
    | inr _ => exact ⟨hσw, rfl⟩
  have hsum_X := hX_indep.hasLaw_sum_multivariateGaussian_zero hX_law hterm_psd
  let C_tot : Matrix Unit Unit ℂ :=
    Matrix.diagonal fun _ : Unit ↦ ((2 * condComponentVariance Θ d ξ σ_s_sq σ_w_sq h : ℝ) : ℂ)
  have hsum_half :
      (∑ i : Fin M, puIndicator Θ i * ‖h i‖ ^ 2 * d i ^ (-ξ i) * σ_s_sq i / 2) + σ_w_sq / 2 =
        2 * condComponentVariance Θ d ξ σ_s_sq σ_w_sq h / 2 := by
    rw [condComponentVariance, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcov_sum :
      (∑ k : Fin M ⊕ Unit,
        TauCeti.Probability.complexGaussianRealCovariance
          (Matrix.diagonal fun _ : Unit ↦ (termVar k : ℂ))) =
        TauCeti.Probability.complexGaussianRealCovariance C_tot := by
    ext a b
    cases a with
    | inl u =>
        cases u; cases b with
        | inl v =>
            cases v
            simpa only [Matrix.sum_apply, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
              Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
              Matrix.diagonal_apply_eq, Complex.ofReal_re, C_tot, termVar, Sum.elim_inl,
              Sum.elim_inr] using hsum_half
        | inr v =>
            cases v
            simp [Matrix.sum_apply, C_tot]
    | inr u =>
        cases u; cases b with
        | inl v =>
            cases v
            simp [Matrix.sum_apply, C_tot]
        | inr v =>
            cases v
            simpa only [Matrix.sum_apply, TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
              Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
              Matrix.diagonal_apply_eq, Complex.ofReal_re, C_tot, termVar, Sum.elim_inl,
              Sum.elim_inr] using hsum_half
  rw [hcov_sum] at hsum_X
  let Y : Ω → Unit → ℂ := fun ω ↦ ∑ k : Fin M ⊕ Unit, Z k ω
  have hY_eq : Y = fun ω ↦ (TauCeti.complexToRealEuclidean Unit).symm ((∑ k, X k) ω) := by
    ext ω ⟨⟩
    simp only [Y, X, Finset.sum_apply, ← map_sum, ContinuousLinearEquiv.symm_apply_apply]
  have hY_law : HasLaw Y (TauCeti.Probability.properComplexGaussianMeasure 0 C_tot) P := by
    rw [hY_eq, TauCeti.Probability.properComplexGaussianMeasure_def, map_zero]
    exact (HasLaw.mk (by fun_prop) rfl).comp hsum_X
  have hC_tot_psd : C_tot.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun _ ↦ ?_
    rw [Pi.zero_apply, RCLike.nonneg_iff]
    exact ⟨mul_nonneg zero_le_two (condComponentVariance_nonneg Θ hd hσs hσw h), rfl⟩
  have hre_im := hY_law.re_im_sub_eval_properComplexGaussianMeasure hC_tot_psd ()
  have hv_eq : ((C_tot () ()).re / 2).toNNReal = v := by
    simp only [C_tot, Matrix.diagonal_apply_eq, Complex.ofReal_re,
      mul_div_cancel_left₀ _ (two_ne_zero' ℝ), v]
  have hy_val (ω : Ω) :
      Y ω () = receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ()) := by
    simp only [Y, Z, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, add_zero, scaleMat, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec,
      Pi.add_apply, Finset.sum_apply]
    rw [receivedSignalSample]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, c]
  simpa only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, sub_zero, hv_eq, hy_val] using hre_im

/-! ### Conditional energy distribution and cumulative distribution function -/

/-- The conditional probability distribution of the energy test statistic $T$ given per-component
variance `σ_sq`, obtained by rescaling the chi-squared law with $2 N_s$ degrees of freedom by
$\sigma^2 / N_s$. -/
def condEnergyMeasure (N_s : ℕ) (σ_sq : ℝ) : Measure ℝ :=
  (TauCeti.Probability.chiSquaredMeasure (2 * (N_s : ℝ))).map
    (fun w : ℝ ↦ (σ_sq / (N_s : ℝ)) * w)

/-- Unfolding lemma for `condEnergyMeasure`. -/
theorem condEnergyMeasure_def (N_s : ℕ) (σ_sq : ℝ) :
    condEnergyMeasure N_s σ_sq =
      (TauCeti.Probability.chiSquaredMeasure (2 * (N_s : ℝ))).map
        (fun w : ℝ ↦ (σ_sq / (N_s : ℝ)) * w) := by rfl

/-- The conditional law `condEnergyMeasure N_s σ_sq` is a probability measure for every sample
count `N_s` and scale parameter `σ_sq`. -/
instance isProbabilityMeasure_condEnergyMeasure (N_s : ℕ) (σ_sq : ℝ) :
    IsProbabilityMeasure (condEnergyMeasure N_s σ_sq) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (2 * (N_s : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by positivity)
  refine ⟨?_⟩
  rw [condEnergyMeasure, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The family `σ_sq ↦ condEnergyMeasure N_s σ_sq` of conditional energy distributions is
measurable. -/
@[fun_prop]
theorem measurable_condEnergyMeasure (N_s : ℕ) :
    Measurable (condEnergyMeasure N_s) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (2 * (N_s : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by positivity)
  unfold condEnergyMeasure
  exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
    (f := fun σ_sq w : ℝ ↦ (σ_sq / (N_s : ℝ)) * w) (by fun_prop)

/-- **Conditional chi-squared law of the energy test statistic**: if `y : Fin N_s → Ω → ℂ` are
mutually independent complex samples (`0 < σ_sq`) whose real and imaginary components have the
independent Gaussian product law
`(gaussianReal 0 σ_sq.toNNReal).prod (gaussianReal 0 σ_sq.toNNReal)`, then
`ω ↦ energyTestStatistic N_s (fun n ↦ y n ω)` has law `condEnergyMeasure N_s σ_sq`. -/
theorem hasLaw_energyTestStatistic_condEnergyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N_s : ℕ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {y : Fin N_s → Ω → ℂ} (hindep : iIndepFun y P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ ((y n ω).re, (y n ω).im))
      ((gaussianReal 0 σ_sq.toNNReal).prod (gaussianReal 0 σ_sq.toNNReal)) P) :
    HasLaw (fun ω ↦ energyTestStatistic N_s (fun n ↦ y n ω))
      (condEnergyMeasure N_s σ_sq) P := by
  let v : ℝ≥0 := σ_sq.toNNReal
  have hv : (v : ℝ) = σ_sq := Real.coe_toNNReal σ_sq hσ.le
  have hunit_law (n : Fin N_s) :
      HasLaw (fun ω ↦ σ_sq⁻¹ * ‖y n ω‖ ^ 2)
        (TauCeti.Probability.chiSquaredMeasure 2) P := by
    have hfin2 : HasLaw (fun ω ↦ ![(y n ω).re, (y n ω).im])
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v) P := by
      have hmp := measurePreserving_finTwoArrow (gaussianReal 0 v)
      have h1 : HasLaw (fun p : ℝ × ℝ ↦ ![p.1, p.2])
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v)
          ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
        ⟨MeasurableEquiv.finTwoArrow.symm.measurable.aemeasurable, hmp.symm.map_eq⟩
      simpa only [Function.comp_def] using h1.comp (hlaw n)
    have hmeas_sum : Measurable (fun x : Fin 2 → ℝ ↦ ∑ j : Fin 2, x j ^ 2) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).pow_const 2
    have hsum2 :
        HasLaw (fun x : Fin 2 → ℝ ↦ ∑ j : Fin 2, x j ^ 2)
          ((TauCeti.Probability.chiSquaredMeasure 2).map (σ_sq * ·))
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v) := by
      refine ⟨hmeas_sum.aemeasurable, ?_⟩
      simpa [hv] using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) v
    have hinv :
        HasLaw (fun u : ℝ ↦ σ_sq⁻¹ * u)
          (TauCeti.Probability.chiSquaredMeasure 2)
          ((TauCeti.Probability.chiSquaredMeasure 2).map (σ_sq * ·)) := by
      refine ⟨(measurable_const_mul σ_sq⁻¹).aemeasurable, ?_⟩
      rw [Measure.map_map (measurable_const_mul σ_sq⁻¹) (measurable_const_mul σ_sq)]
      have hcomp_id : ((σ_sq⁻¹ * ·) ∘ (σ_sq * ·)) = (id : ℝ → ℝ) := by
        funext u
        simp [inv_mul_cancel_left₀ hσ.ne']
      rw [hcomp_id, Measure.map_id]
    refine (hinv.comp (hsum2.comp hfin2)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Function.comp_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hindep_unit : iIndepFun (fun n ω ↦ σ_sq⁻¹ * ‖y n ω‖ ^ 2) P :=
    hindep.comp (fun _ z ↦ σ_sq⁻¹ * ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hsum_chi := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep_unit hunit_law
  have hdeg : (∑ _ : Fin N_s, (2 : ℝ)) = 2 * (N_s : ℝ) := by
    simp [mul_comm]
  rw [hdeg] at hsum_chi
  have hrescale :
      HasLaw (fun w : ℝ ↦ (σ_sq / (N_s : ℝ)) * w)
        (condEnergyMeasure N_s σ_sq)
        (TauCeti.Probability.chiSquaredMeasure (2 * (N_s : ℝ))) :=
    ⟨(measurable_const_mul (σ_sq / (N_s : ℝ))).aemeasurable, (condEnergyMeasure_def N_s σ_sq).symm⟩
  refine (hrescale.comp hsum_chi).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, energyTestStatistic_def, ← Finset.mul_sum]
  have hmul : (σ_sq / (N_s : ℝ)) * σ_sq⁻¹ = (N_s : ℝ)⁻¹ := by
    field_simp [hσ.ne']
  rw [← mul_assoc, hmul]

private lemma iIndepFun_pi_blocks {Ω ι κ α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Finite ι] [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι × κ → Ω → α} (hindep : iIndepFun Z P)
    (hmeas : ∀ p, AEMeasurable (Z p) P) :
    iIndepFun (fun (i : ι) ω (k : κ) ↦ Z (i, k) ω) P := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  have hmeas_block (i : ι) : AEMeasurable (fun ω (k : κ) ↦ Z (i, k) ω) P :=
    AEMeasurable.of_eval fun k ↦ hmeas (i, k)
  have hmap := hindep.map_fun_eq_pi_map hmeas
  have hsigma : ∀ (i : ι) (k : κ), SigmaFinite (P.map (Z (i, k))) :=
    fun i k ↦ by
      have : IsProbabilityMeasure (P.map (Z (i, k))) :=
        (Measure.isProbabilityMeasure_map_iff (hmeas (i, k))).mpr inferInstance
      infer_instance
  have hmp := TauCeti.measurePreserving_piCurry
    (X := fun (_ : ι) (_ : κ) ↦ α) (fun i k ↦ P.map (Z (i, k)))
  have hmeas_tup : AEMeasurable (fun ω (p : ι × κ) ↦ Z p ω) P :=
    AEMeasurable.of_eval hmeas
  let eSigma : (ι × κ → α) ≃ᵐ ((_ : ι) × κ → α) :=
    MeasurableEquiv.piCongrLeft (fun _ : (_ : ι) × κ ↦ α) (Equiv.sigmaEquivProd ι κ).symm
  have hmp_sigma :
      MeasurePreserving eSigma
        (Measure.pi fun p : ι × κ ↦ P.map (Z p))
        (Measure.pi fun p : (_ : ι) × κ ↦ P.map (Z (p.1, p.2))) := by
    simpa [eSigma] using
      (measurePreserving_piCongrLeft
        (fun p : (_ : ι) × κ ↦ P.map (Z (p.1, p.2))) (Equiv.sigmaEquivProd ι κ).symm)
  have hblock_map :
      P.map (fun ω (i : ι) (k : κ) ↦ Z (i, k) ω) =
        Measure.pi (fun i : ι ↦ P.map (fun ω (k : κ) ↦ Z (i, k) ω)) := by
    let φ : (ι × κ → α) → (ι → κ → α) :=
      (MeasurableEquiv.piCurry fun (_ : ι) (_ : κ) ↦ α) ∘ eSigma
    have hφ_meas : Measurable φ :=
      (MeasurableEquiv.piCurry _).measurable.comp eSigma.measurable
    calc
      P.map (fun ω (i : ι) (k : κ) ↦ Z (i, k) ω) =
          (P.map (fun ω (p : ι × κ) ↦ Z p ω)).map φ := by
        rw [AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hmeas_tup]
        rfl
      _ = ((P.map (fun ω (p : ι × κ) ↦ Z p ω)).map eSigma).map
            (MeasurableEquiv.piCurry fun (_ : ι) (_ : κ) ↦ α) := by
        rw [Measure.map_map (MeasurableEquiv.piCurry _).measurable eSigma.measurable]
      _ = Measure.pi (fun i : ι ↦ Measure.pi (fun k : κ ↦ P.map (Z (i, k)))) := by
        rw [hmap, hmp_sigma.map_eq, hmp.map_eq]
      _ = Measure.pi (fun i : ι ↦ P.map (fun ω (k : κ) ↦ Z (i, k) ω)) := by
        congr 1; funext i
        exact ((hindep.precomp (Prod.mk_right_injective i)).map_fun_eq_pi_map
          (fun k ↦ hmeas (i, k))).symm
  exact (iIndepFun_iff_map_fun_eq_pi_map hmeas_block).mpr hblock_map

/-- **End-to-end conditional law of `receivedEnergyTestStatistic` (Eqs. (1)–(4))**: if the
transmitted primary-user signal samples `s n i` and additive white Gaussian noise samples `w n`
across `n : Fin N_s` are mutually independent zero-mean proper complex Gaussian random variables
with variances `σ_s_sq i ≥ 0` and `σ_w_sq > 0` (`d i ≥ 0`), then for any fixed channel realization
`h` and occupancy configuration `Θ`, the composed test statistic `receivedEnergyTestStatistic` has
law `condEnergyMeasure N_s (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h)`. -/
theorem hasLaw_receivedEnergyTestStatistic_condEnergyMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (Θ : OccupancyConfig M)
    {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (hσs : ∀ i, 0 ≤ σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hindep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P) :
    HasLaw
      (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ h
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))
      (condEnergyMeasure N_s (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h)) P := by
  have hmeas_p (p : Fin N_s × (Fin M ⊕ Unit)) :
      AEMeasurable (fun ω ↦ Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P := by
    rcases p with ⟨n, i | ⟨⟩⟩
    · exact (hs_law n i).aemeasurable
    · exact (hw_law n).aemeasurable
  have hblocks := iIndepFun_pi_blocks hindep hmeas_p
  let ySample : (Fin M ⊕ Unit → Unit → ℂ) → ℂ := fun z ↦
    receivedSignalSample Θ d ξ h (fun i ↦ z (.inl i) ()) (z (.inr ()) ())
  have hy_meas : Measurable ySample := by
    unfold ySample receivedSignalSample
    fun_prop
  have hy_indep : iIndepFun
      (fun n ω ↦ receivedSignalSample Θ d ξ h (fun i ↦ s n i ω ()) (w n ω ())) P :=
    hblocks.comp (fun _ ↦ ySample) (fun _ ↦ hy_meas)
  have hrow_indep (n : Fin N_s) :
      iIndepFun (Sum.elim (s n) (fun _ : Unit ↦ w n)) P := by
    have hpre := ProbabilityTheory.iIndepFun.precomp
      (g := Prod.mk n) (Prod.mk_right_injective n) hindep
    exact hpre
  have hy_law (n : Fin N_s) :=
    hasLaw_re_im_receivedSignalSample_properComplexGaussian Θ (ξ := ξ) hd hσs hσw.le h
      (hrow_indep n) (hs_law n) (hw_law n)
  exact hasLaw_energyTestStatistic_condEnergyMeasure
    (condComponentVariance_pos Θ hd hσs hσw h) hy_indep hy_law

/-- For positive sample count `0 < N_s` and positive variance `0 < σ_sq`, the conditional energy
law is the gamma distribution of shape $N_s$ and rate $N_s / (2 \sigma^2)$. -/
theorem condEnergyMeasure_eq_gammaMeasure {N_s : ℕ} (hN : 0 < N_s) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    condEnergyMeasure N_s σ_sq =
      gammaMeasure (N_s : ℝ) ((N_s : ℝ) / (2 * σ_sq)) := by
  have hN_pos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  have h2N_pos : (0 : ℝ) < 2 * (N_s : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < σ_sq / (N_s : ℝ) := div_pos hσ hN_pos
  rw [condEnergyMeasure, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure h2N_pos,
    TauCeti.Probability.gammaMeasure_map_const_mul hc_pos]
  congr 1 <;> field_simp

/-- Conditional cumulative distribution function
$F_T(x \mid H, \Theta) = \frac{\gamma(N_s, \frac{N_s x}{2 \sigma^2})}{\Gamma(N_s)}$ of the energy
test statistic given per-component variance `σ_sq`. -/
def condEnergyCDF (N_s : ℕ) (σ_sq x : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma (N_s : ℝ) ((N_s : ℝ) * x / (2 * σ_sq)) / Real.Gamma (N_s : ℝ)

/-- Unfolding lemma for `condEnergyCDF`. -/
theorem condEnergyCDF_def (N_s : ℕ) (σ_sq x : ℝ) :
    condEnergyCDF N_s σ_sq x =
      TauCeti.lowerIncompleteGamma (N_s : ℝ) ((N_s : ℝ) * x / (2 * σ_sq)) /
        Real.Gamma (N_s : ℝ) := by rfl

/-- The conditional energy CDF equals the regularized lower incomplete Gamma function
$P(N_s, \frac{N_s x}{2 \sigma^2})$. -/
theorem condEnergyCDF_eq_regularizedGamma (N_s : ℕ) (σ_sq x : ℝ) :
    condEnergyCDF N_s σ_sq x =
      TauCeti.regularizedGamma (N_s : ℝ) ((N_s : ℝ) * x / (2 * σ_sq)) :=
  (TauCeti.regularizedGamma_eq_div (N_s : ℝ) ((N_s : ℝ) * x / (2 * σ_sq))).symm

/-- The conditional energy CDF is nonnegative for all parameter values. -/
theorem condEnergyCDF_nonneg (N_s : ℕ) (σ_sq x : ℝ) :
    0 ≤ condEnergyCDF N_s σ_sq x := by
  rw [condEnergyCDF_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_nonneg _ _

/-- The conditional energy CDF is bounded above by `1` for all parameter values. -/
theorem condEnergyCDF_le_one (N_s : ℕ) (σ_sq x : ℝ) :
    condEnergyCDF N_s σ_sq x ≤ 1 := by
  rw [condEnergyCDF_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_le_one _ _

/-- Below the support ($x \le 0$) and for positive variance $\sigma^2 > 0$, the conditional energy
CDF vanishes. -/
@[simp, grind =]
theorem condEnergyCDF_of_nonpos (N_s : ℕ) {σ_sq x : ℝ} (hσ : 0 < σ_sq) (hx : x ≤ 0) :
    condEnergyCDF N_s σ_sq x = 0 := by
  rw [condEnergyCDF_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N_s) hx)
      (by linarith))

/-- For positive sample count `0 < N_s` and positive component variance `0 < σ_sq`, the
measure-theoretic cumulative distribution function `ProbabilityTheory.cdf` of
`condEnergyMeasure N_s σ_sq` equals `condEnergyCDF N_s σ_sq x`. -/
theorem cdf_condEnergyMeasure_eq_condEnergyCDF {N_s : ℕ} (hN : 0 < N_s)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (x : ℝ) :
    cdf (condEnergyMeasure N_s σ_sq) x = condEnergyCDF N_s σ_sq x := by
  have hN_pos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  have h2N_pos : (0 : ℝ) < 2 * (N_s : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < σ_sq / (N_s : ℝ) := div_pos hσ hN_pos
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (2 * (N_s : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure h2N_pos.le
  rw [condEnergyMeasure, Measure.cdf_map _ _ (by fun_prop)]
  have hpre : (fun w : ℝ ↦ (σ_sq / (N_s : ℝ)) * w) ⁻¹' Iic x =
      Iic (x / (σ_sq / (N_s : ℝ))) := by
    ext w
    simp only [mem_preimage, mem_Iic, le_div_iff₀' hc_pos]
  rw [hpre, ← cdf_eq_real, TauCeti.Probability.cdf_chiSquaredMeasure_eq h2N_pos,
    condEnergyCDF_eq_regularizedGamma]
  congr 1 <;> field_simp

/-- For positive sample count `0 < N_s`, the conditional cumulative distribution function of the
composed random test statistic `receivedEnergyTestStatistic` equals `condEnergyCDF` (Eq. (4)). -/
theorem cdf_receivedEnergyTestStatistic_eq_condEnergyCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 0 < N_s)
    (Θ : OccupancyConfig M) {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hσs : ∀ i, 0 ≤ σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hindep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P) (x : ℝ) :
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ h
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      condEnergyCDF N_s (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h) x := by
  rw [(hasLaw_receivedEnergyTestStatistic_condEnergyMeasure Θ hd hσs hσw h hindep hs_law
      hw_law).map_eq,
    cdf_condEnergyMeasure_eq_condEnergyCDF hN (condComponentVariance_pos Θ hd hσs hσw h) x]

/-! ### Integer-$N_s$ finite-series expansion and source discrepancy witness -/

/-- Exact finite-sum expansion of the conditional energy CDF for integer sample count $N_s \ge 1$,
positive component variance $\sigma^2 > 0$, and $x \ge 0$:
$$F_T(x \mid H, \Theta) = 1 - \sum_{n=0}^{N_s - 1} \frac{1}{n!}
  \left(\frac{N_s x}{2 \sigma^2}\right)^n \exp\left(-\frac{N_s x}{2 \sigma^2}\right).$$ -/
theorem condEnergyCDF_eq_one_sub_sum {N_s : ℕ} (hN : 1 ≤ N_s)
    {σ_sq x : ℝ} (hσ : 0 < σ_sq) (hx : 0 ≤ x) :
    condEnergyCDF N_s σ_sq x =
      1 - ∑ n ∈ Finset.range N_s,
        ((n.factorial : ℝ)⁻¹) * ((N_s : ℝ) * x / (2 * σ_sq)) ^ n *
          Real.exp (-((N_s : ℝ) * x / (2 * σ_sq))) := by
  have hN0 : N_s ≠ 0 := Nat.ne_of_gt hN
  have hy : 0 ≤ (N_s : ℝ) * x / (2 * σ_sq) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hx) (by linarith)
  rw [condEnergyCDF_eq_regularizedGamma, TauCeti.regularizedGamma_natCast hN0 hy, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Repaired Equation (5) (`\label{eq:ideal_cond}`) stated directly on the conditional CDF of the
composed random test statistic `receivedEnergyTestStatistic`. -/
theorem cdf_receivedEnergyTestStatistic_eq_one_sub_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    (Θ : OccupancyConfig M) {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hσs : ∀ i, 0 ≤ σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hindep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    {x : ℝ} (hx : 0 ≤ x) :
    let σ_sq := condComponentVariance Θ d ξ σ_s_sq σ_w_sq h
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ h
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      1 - ∑ n ∈ Finset.range N_s,
        ((n.factorial : ℝ)⁻¹) * ((N_s : ℝ) * x / (2 * σ_sq)) ^ n *
          Real.exp (-((N_s : ℝ) * x / (2 * σ_sq))) := by
  intro σ_sq
  rw [(hasLaw_receivedEnergyTestStatistic_condEnergyMeasure Θ hd hσs hσw h hindep hs_law
      hw_law).map_eq,
    cdf_condEnergyMeasure_eq_condEnergyCDF hN (condComponentVariance_pos Θ hd hσs hσw h) x,
    condEnergyCDF_eq_one_sub_sum hN (condComponentVariance_pos Θ hd hσs hσw h) hx]

/-- Counterexample at $N_s = 1$, $\sigma^2 = 1$, and $x = 2$ showing that `condEnergyCDF 1 1 2`
differs from the finite-series expression in Equation (5) (`\label{eq:ideal_cond}`) when the
denominator $2 \sigma^2$ is replaced by $\sigma^2$. -/
theorem condEnergyCDF_ne_printed_eq5_at_one :
    condEnergyCDF 1 1 2 ≠
      1 - ∑ n ∈ Finset.range 1,
        ((n.factorial : ℝ)⁻¹) * ((1 : ℝ) * 2 / 1) ^ n *
          Real.exp (-((1 : ℝ) * 2 / 1)) := by
  rw [condEnergyCDF_eq_one_sub_sum le_rfl zero_lt_one zero_le_two]
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one]
  intro h
  have hexp : Real.exp (-((1 : ℝ) * 2 / (2 * 1))) = Real.exp (-((1 : ℝ) * 2 / 1)) := by
    linarith
  have harg := Real.exp_injective hexp
  norm_num at harg

/-! ### All-idle cumulative distribution function -/

/-- The cumulative distribution function $F_T(x \mid \Theta_0)$ of the energy test statistic under
the all-idle occupancy configuration $\Theta_0 = [0, 0, \dots, 0]$. -/
def allIdleEnergyCDF {M : ℕ} (N_s : ℕ) (d ξ σ_s_sq : Fin M → ℝ) (σ_w_sq : ℝ)
    (h : Fin M → ℂ) (x : ℝ) : ℝ :=
  condEnergyCDF N_s (condComponentVariance (allIdleConfig M) d ξ σ_s_sq σ_w_sq h) x

/-- Unfolding lemma for `allIdleEnergyCDF`. -/
theorem allIdleEnergyCDF_def {M : ℕ} (N_s : ℕ) (d ξ σ_s_sq : Fin M → ℝ) (σ_w_sq : ℝ)
    (h : Fin M → ℂ) (x : ℝ) :
    allIdleEnergyCDF N_s d ξ σ_s_sq σ_w_sq h x =
      condEnergyCDF N_s (condComponentVariance (allIdleConfig M) d ξ σ_s_sq σ_w_sq h) x := by rfl

/-- Because $\sigma^2(H, \Theta_0) = \sigma_w^2 / 2$, the all-idle energy CDF depends only on
`N_s`, `σ_w_sq`, and `x`. -/
@[simp, grind =]
theorem allIdleEnergyCDF_eq_condEnergyCDF {M : ℕ} (N_s : ℕ) (d ξ σ_s_sq : Fin M → ℝ)
    (σ_w_sq : ℝ) (h : Fin M → ℂ) (x : ℝ) :
    allIdleEnergyCDF N_s d ξ σ_s_sq σ_w_sq h x = condEnergyCDF N_s (σ_w_sq / 2) x := by
  simp [allIdleEnergyCDF]

/-- The all-idle energy CDF expressed in terms of the regularized lower incomplete Gamma function
$P(N_s, \frac{N_s x}{\sigma_w^2})$. -/
theorem allIdleEnergyCDF_eq_regularizedGamma {M : ℕ} (N_s : ℕ) (d ξ σ_s_sq : Fin M → ℝ)
    (σ_w_sq : ℝ) (h : Fin M → ℂ) (x : ℝ) :
    allIdleEnergyCDF N_s d ξ σ_s_sq σ_w_sq h x =
      TauCeti.regularizedGamma (N_s : ℝ) ((N_s : ℝ) * x / σ_w_sq) := by
  rw [allIdleEnergyCDF_eq_condEnergyCDF, condEnergyCDF_eq_regularizedGamma]
  congr 1
  ring

/-- **Lemma 1** (`\label{Eq:CDF_FA_MPU_all_idle}`): closed-form cumulative distribution function of
the energy test statistic when all primary users are idle ($\Theta = \Theta_0$): for $N_s \ge 1$,
$\sigma_w^2 > 0$, and $x \ge 0$,
$$F_T(x \mid \Theta_0) = 1 - \sum_{n=0}^{N_s - 1} \frac{1}{n!}
  \left(\frac{N_s x}{\sigma_w^2}\right)^n \exp\left(-\frac{N_s x}{\sigma_w^2}\right).$$ -/
theorem allIdleEnergyCDF_eq_one_sub_sum {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (d ξ σ_s_sq : Fin M → ℝ) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {x : ℝ} (hx : 0 ≤ x) :
    allIdleEnergyCDF N_s d ξ σ_s_sq σ_w_sq h x =
      1 - ∑ n ∈ Finset.range N_s,
        ((n.factorial : ℝ)⁻¹) * ((N_s : ℝ) * x / σ_w_sq) ^ n *
          Real.exp (-((N_s : ℝ) * x / σ_w_sq)) := by
  rw [allIdleEnergyCDF, condEnergyCDF_eq_one_sub_sum hN
    (by simp [condComponentVariance_allIdleConfig]; linarith) hx,
    two_mul_condComponentVariance_allIdleConfig]

/-- Under the all-idle configuration $\Theta_0$, the cumulative distribution function of
`receivedEnergyTestStatistic` equals `allIdleEnergyCDF`. -/
theorem cdf_receivedEnergyTestStatistic_allIdleConfig_eq_allIdleEnergyCDF {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 0 < N_s)
    {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (hσs : ∀ i, 0 ≤ σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hindep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P) (x : ℝ) :
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s (allIdleConfig M) d ξ h
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      allIdleEnergyCDF N_s d ξ σ_s_sq σ_w_sq h x := by
  rw [(hasLaw_receivedEnergyTestStatistic_condEnergyMeasure (allIdleConfig M) hd hσs hσw h hindep
      hs_law hw_law).map_eq,
    cdf_condEnergyMeasure_eq_condEnergyCDF hN
      (condComponentVariance_pos (allIdleConfig M) hd hσs hσw h) x,
    allIdleEnergyCDF_def]

/-- **Lemma 1 on `receivedEnergyTestStatistic`** (`\label{Eq:CDF_FA_MPU_all_idle}`, Eq. (11)): when
all primary users are idle ($\Theta = \Theta_0$), the cumulative distribution function of the
composed test statistic `receivedEnergyTestStatistic` equals
$1 - \sum_{n=0}^{N_s - 1} \frac{1}{n!} (\frac{N_s x}{\sigma_w^2})^n
\exp(-\frac{N_s x}{\sigma_w^2})$. -/
theorem cdf_receivedEnergyTestStatistic_allIdleConfig_eq_one_sub_sum {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {d ξ σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (hσs : ∀ i, 0 ≤ σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hindep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s (allIdleConfig M) d ξ h
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      1 - ∑ n ∈ Finset.range N_s,
        ((n.factorial : ℝ)⁻¹) * ((N_s : ℝ) * x / σ_w_sq) ^ n *
          Real.exp (-((N_s : ℝ) * x / σ_w_sq)) := by
  rw [cdf_receivedEnergyTestStatistic_allIdleConfig_eq_allIdleEnergyCDF hN hd hσs hσw h hindep
      hs_law hw_law x,
    allIdleEnergyCDF_eq_one_sub_sum hN d ξ σ_s_sq hσw h hx]

end Papers.arxiv_1803_09085
