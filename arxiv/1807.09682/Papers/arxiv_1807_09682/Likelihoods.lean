module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Daniel Appelo,
   "Wasserstein metric-driven Bayesian inversion with applications to signal processing",
   arXiv:1807.09682 (v3), https://arxiv.org/abs/1807.09682. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Bayesian Likelihoods, Gibbs Posteriors, and Measurement Noise Models

Formalization of the Bayesian likelihood functions, posterior normalization, negative-log cost
functional recovery, and measurement noise models from Motamed and Appelö (`arXiv:1807.09682v3`):

1. **Gaussian and trace-by-trace $L^2$ likelihoods**: standard-deviation and precision
   parameterizations (`gaussianLikelihood`, `gaussianPrecisionLikelihood`), coordinate-product
   factorization against `ProbabilityTheory.gaussianPDFReal`, and multi-receiver squared-Euclidean
   misfit (`l2SquaredMisfit`, `multiReceiverL2Dist`).
2. **Wasserstein exponential likelihood**: single-signal and trace-by-trace multi-signal
   exponential likelihoods (`wassersteinLikelihood`, `traceByTraceMisfit`,
   `multiTraceWassersteinLikelihood`), monotonicity, bridge to
   `ProbabilityTheory.weightedGibbsLikelihood`, and negative-log recovery of deterministic
   Wasserstein optimization under uniform priors.
3. **Bayes' rule and Gibbs posterior well-definedness**: exact identification of the normalized
   Wasserstein posterior (`ProbabilityTheory.normalizedDensityMeasure`) with
   `ProbabilityTheory.gibbsPosterior`, probability-measure normalization for finite nonzero priors
   and measurable nonnegative misfits, and integral Bayes formulas.
4. **Measurement noise models**: exact expectations and variances for additive Gaussian noise,
   multiplicative Gamma speckle noise (`gammaMeasure s s`), symmetric uniform additive noise
   (`uniformMeasure (-a) a`), combined multiplicative-plus-additive noise on product measures and
   arbitrary independent random variables, and concrete Section 5 noise parameterizations.

## Main declarations

* `Papers.arxiv_1807_09682.l2SquaredMisfit`,
  `Papers.arxiv_1807_09682.multiReceiverL2Dist`,
  `Papers.arxiv_1807_09682.gaussianLikelihood`,
  `Papers.arxiv_1807_09682.gaussianPrecisionLikelihood`,
  `Papers.arxiv_1807_09682.gaussianLikelihood_eq_prod_gaussianPDFReal`,
  `Papers.arxiv_1807_09682.gaussianPrecisionLikelihood_inv_sq`,
  `Papers.arxiv_1807_09682.gaussianPrecisionLikelihood_zpow_neg_two`,
  `Papers.arxiv_1807_09682.gaussianPrecisionLikelihood_uncurry_eq`,
  `Papers.arxiv_1807_09682.prod_gaussianPrecisionLikelihood_eq_uncurry`.
* `Papers.arxiv_1807_09682.wassersteinLikelihood`,
  `Papers.arxiv_1807_09682.traceByTraceMisfit`,
  `Papers.arxiv_1807_09682.multiTraceWassersteinLikelihood`,
  `Papers.arxiv_1807_09682.wassersteinLikelihood_eq_weightedGibbsLikelihood`,
  `Papers.arxiv_1807_09682.neg_log_wassersteinLikelihood`,
  `Papers.arxiv_1807_09682.neg_log_wassersteinPosteriorDensity`,
  `Papers.arxiv_1807_09682.neg_log_wassersteinPosterior_le_iff_of_uniformPrior`.
* `Papers.arxiv_1807_09682.weightedGibbsPosterior_wassersteinLikelihood_eq_gibbsPosterior`,
  `Papers.arxiv_1807_09682.normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior`,
  `Papers.arxiv_1807_09682.isProbabilityMeasure_gibbsPosterior_wasserstein`,
  `Papers.arxiv_1807_09682.isProbabilityMeasure_normalizedDensityMeasure_wasserstein`,
  `Papers.arxiv_1807_09682.gibbsPosterior_wasserstein_real_apply`.
* `Papers.arxiv_1807_09682.integral_const_add_gaussianReal_zero`,
  `Papers.arxiv_1807_09682.variance_const_add_gaussianReal_zero`,
  `Papers.arxiv_1807_09682.hasLaw_const_add_gaussianReal`,
  `Papers.arxiv_1807_09682.integral_id_gammaMeasure_self`,
  `Papers.arxiv_1807_09682.variance_id_gammaMeasure_self`,
  `Papers.arxiv_1807_09682.integral_mul_const_gammaMeasure_self`,
  `Papers.arxiv_1807_09682.variance_mul_const_gammaMeasure_self`,
  `Papers.arxiv_1807_09682.integral_id_uniformMeasure_symm`,
  `Papers.arxiv_1807_09682.variance_id_uniformMeasure_symm`,
  `Papers.arxiv_1807_09682.integral_combinedNoise_prod`,
  `Papers.arxiv_1807_09682.variance_combinedNoise_prod`,
  `Papers.arxiv_1807_09682.variance_gamma_uniform_noise`,
  `Papers.arxiv_1807_09682.variance_combinedNoise_ex1A`,
  `Papers.arxiv_1807_09682.variance_combinedNoise_ex2`,
  `Papers.arxiv_1807_09682.variance_combinedNoise_ex3`.

## Source correspondence

* `Revised_paper.tex` (`arXiv:1807.09682v3`):
  * Section 2.1 (lines 184–228): Bayes' rule and product likelihood under independence.
  * Section 2.2 (lines 230–270): Gaussian likelihood, additive Gaussian noise, multiplicative
    Gamma speckle noise, and combined noise (Eq. (1), `\eqref{noise_structure}`).
  * Section 3 (lines 363–385): Wasserstein exponential likelihood (Eq. (5),
    `\eqref{W2_likelihood}`), negative-log deterministic cost recovery, and trace-by-trace
    multi-signal summation.
  * Section 4 (lines 500–538): prior densities and uniform product priors (Eq. (6),
    `\eqref{uniform_prior}`).
  * Section 5.1.1, Section 5.1.2, Section 5.2, Section 5.3 (lines 724–728, 766–803, 859–862,
    894–930, 1134–1138, 1157–1161, 1292–1296, 1316–1320): trace-by-trace Wasserstein and
    precision-parameterized Gaussian likelihoods and noise parameters.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1807_09682

/-! ### 1. Euclidean misfit and Gaussian likelihoods -/

section GaussianLikelihoods

section MisfitDefs

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

/-- Squared Euclidean distance $\sum_{i \in \iota} (g_i - f_i)^2$ between two discrete signals
`f` and `g` on a finite index type `ι`. -/
@[expose] def l2SquaredMisfit (f g : ι → ℝ) : ℝ :=
  ∑ i, (g i - f i) ^ 2

/-- Unfolding equation for `l2SquaredMisfit`. -/
theorem l2SquaredMisfit_def (f g : ι → ℝ) :
    l2SquaredMisfit f g = ∑ i, (g i - f i) ^ 2 := by rfl

/-- Pointwise expansion of `l2SquaredMisfit`. -/
@[simp, grind =]
theorem l2SquaredMisfit_apply (f g : ι → ℝ) :
    l2SquaredMisfit f g = ∑ i, (g i - f i) ^ 2 := by rfl

/-- Nonnegativity of `l2SquaredMisfit`. -/
theorem l2SquaredMisfit_nonneg (f g : ι → ℝ) : 0 ≤ l2SquaredMisfit f g := by
  rw [l2SquaredMisfit_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of `l2SquaredMisfit`. -/
theorem l2SquaredMisfit_comm (f g : ι → ℝ) :
    l2SquaredMisfit f g = l2SquaredMisfit g f := by
  simp only [l2SquaredMisfit_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The squared Euclidean misfit from a signal to itself vanishes. -/
@[grind =]
theorem l2SquaredMisfit_self (f : ι → ℝ) : l2SquaredMisfit f f = 0 := by
  simp

/-- Definiteness of `l2SquaredMisfit`: the misfit vanishes if and only if `f = g`. -/
@[grind =]
theorem l2SquaredMisfit_eq_zero_iff (f g : ι → ℝ) :
    l2SquaredMisfit f g = 0 ↔ f = g := by
  rw [l2SquaredMisfit_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ (h i).symm, fun h i ↦ by rw [h]⟩

/-- Trace-by-trace squared Euclidean misfit
$\sum_{r \in \rho} \sum_{k \in \iota} (g_{r, k} - f_{r, k})^2$ across multiple receivers `ρ` and
time indices `ι`. -/
@[expose] def multiReceiverL2Dist (f g : ρ → ι → ℝ) : ℝ :=
  ∑ r, ∑ k, (g r k - f r k) ^ 2

/-- Unfolding equation for `multiReceiverL2Dist`. -/
theorem multiReceiverL2Dist_def (f g : ρ → ι → ℝ) :
    multiReceiverL2Dist f g = ∑ r, ∑ k, (g r k - f r k) ^ 2 := by rfl

/-- Pointwise expansion of `multiReceiverL2Dist`. -/
@[simp, grind =]
theorem multiReceiverL2Dist_apply (f g : ρ → ι → ℝ) :
    multiReceiverL2Dist f g = ∑ r, ∑ k, (g r k - f r k) ^ 2 := by rfl

/-- Decomposition of `multiReceiverL2Dist` as the sum over receivers of single-trace
`l2SquaredMisfit` values. -/
theorem multiReceiverL2Dist_eq_sum_l2SquaredMisfit (f g : ρ → ι → ℝ) :
    multiReceiverL2Dist f g = ∑ r, l2SquaredMisfit (f r) (g r) := by
  rfl

/-- Identification of `multiReceiverL2Dist` with `l2SquaredMisfit` on uncurried `ρ × ι` arrays. -/
theorem multiReceiverL2Dist_eq_l2SquaredMisfit_uncurry (f g : ρ → ι → ℝ) :
    multiReceiverL2Dist f g = l2SquaredMisfit (Function.uncurry f) (Function.uncurry g) := by
  rw [multiReceiverL2Dist_def, l2SquaredMisfit_def, Fintype.sum_prod_type]
  rfl

/-- Nonnegativity of `multiReceiverL2Dist`. -/
theorem multiReceiverL2Dist_nonneg (f g : ρ → ι → ℝ) : 0 ≤ multiReceiverL2Dist f g := by
  rw [multiReceiverL2Dist_eq_l2SquaredMisfit_uncurry]
  exact l2SquaredMisfit_nonneg _ _

/-- Symmetry of `multiReceiverL2Dist`. -/
theorem multiReceiverL2Dist_comm (f g : ρ → ι → ℝ) :
    multiReceiverL2Dist f g = multiReceiverL2Dist g f := by
  rw [multiReceiverL2Dist_eq_l2SquaredMisfit_uncurry,
    multiReceiverL2Dist_eq_l2SquaredMisfit_uncurry, l2SquaredMisfit_comm]

/-- The multi-receiver squared Euclidean misfit from a signal family to itself vanishes. -/
@[grind =]
theorem multiReceiverL2Dist_self (f : ρ → ι → ℝ) : multiReceiverL2Dist f f = 0 := by
  simp

/-- Definiteness of `multiReceiverL2Dist`: the misfit vanishes if and only if `f = g`. -/
@[grind =]
theorem multiReceiverL2Dist_eq_zero_iff (f g : ρ → ι → ℝ) :
    multiReceiverL2Dist f g = 0 ↔ f = g := by
  rw [multiReceiverL2Dist_eq_l2SquaredMisfit_uncurry, l2SquaredMisfit_eq_zero_iff]
  exact ⟨fun h ↦ funext₂ fun r k ↦ congr_fun h (r, k), fun h ↦ by rw [h]⟩

end MisfitDefs

section GaussianDefs

variable {ι ρ Θ : Type*} [Fintype ι] [Fintype ρ]

/-- The standard-deviation-parameterized Gaussian likelihood
$$L_{\mathrm{norm}}(g \mid f, \sigma) =
\frac{1}{(2\pi)^{N/2} \sigma^N}
\exp\Bigl(-\frac{1}{2\sigma^2} \sum_{i \in \iota} (g_i - f_i)^2\Bigr)$$
with $N = |\iota|$ independent additive Gaussian observations of standard deviation $\sigma$. -/
@[expose] noncomputable def gaussianLikelihood (σ : ℝ) (g f : ι → ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σ ^ Fintype.card ι)⁻¹ *
    Real.exp (-(1 / (2 * σ ^ 2)) * ∑ i, (g i - f i) ^ 2)

/-- Unfolding equation for `gaussianLikelihood`. -/
theorem gaussianLikelihood_def (σ : ℝ) (g f : ι → ℝ) :
    gaussianLikelihood σ g f =
      ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σ ^ Fintype.card ι)⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * ∑ i, (g i - f i) ^ 2) := by rfl

/-- Pointwise evaluation of `gaussianLikelihood`. -/
@[simp, grind =]
theorem gaussianLikelihood_apply (σ : ℝ) (g f : ι → ℝ) :
    gaussianLikelihood σ g f =
      ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σ ^ Fintype.card ι)⁻¹ *
        Real.exp (-(1 / (2 * σ ^ 2)) * ∑ i, (g i - f i) ^ 2) := by rfl

/-- The precision-parameterized Gaussian likelihood
$$L_{\mathrm{norm}}(g \mid f, s) =
\Bigl(\frac{s}{2\pi}\Bigr)^{N/2}
\exp\Bigl(-\frac{s}{2} \sum_{i \in \iota} (g_i - f_i)^2\Bigr)$$
with precision $s = \sigma^{-2}$ and $N = |\iota|$. -/
@[expose] noncomputable def gaussianPrecisionLikelihood (s : ℝ) (g f : ι → ℝ) : ℝ :=
  (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) *
    Real.exp (-(s / 2) * ∑ i, (g i - f i) ^ 2)

/-- Unfolding equation for `gaussianPrecisionLikelihood`. -/
theorem gaussianPrecisionLikelihood_def (s : ℝ) (g f : ι → ℝ) :
    gaussianPrecisionLikelihood s g f =
      (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(s / 2) * ∑ i, (g i - f i) ^ 2) := by rfl

/-- Pointwise evaluation of `gaussianPrecisionLikelihood`. -/
@[simp, grind =]
theorem gaussianPrecisionLikelihood_apply (s : ℝ) (g f : ι → ℝ) :
    gaussianPrecisionLikelihood s g f =
      (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(s / 2) * ∑ i, (g i - f i) ^ 2) := by rfl

/-- Strict positivity of `gaussianLikelihood` when `0 < σ`. -/
theorem gaussianLikelihood_pos {σ : ℝ} (hσ : 0 < σ) (g f : ι → ℝ) :
    0 < gaussianLikelihood σ g f := by
  rw [gaussianLikelihood_def]
  positivity

/-- Nonnegativity of `gaussianLikelihood` when `0 ≤ σ`. -/
theorem gaussianLikelihood_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (g f : ι → ℝ) :
    0 ≤ gaussianLikelihood σ g f := by
  rw [gaussianLikelihood_def]
  positivity

/-- Strict positivity of `gaussianPrecisionLikelihood` when `0 < s`. -/
theorem gaussianPrecisionLikelihood_pos {s : ℝ} (hs : 0 < s) (g f : ι → ℝ) :
    0 < gaussianPrecisionLikelihood s g f := by
  rw [gaussianPrecisionLikelihood_def]
  positivity

/-- Nonnegativity of `gaussianPrecisionLikelihood` when `0 ≤ s`. -/
theorem gaussianPrecisionLikelihood_nonneg {s : ℝ} (hs : 0 ≤ s) (g f : ι → ℝ) :
    0 ≤ gaussianPrecisionLikelihood s g f := by
  rw [gaussianPrecisionLikelihood_def]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hs (by positivity)) _) (Real.exp_nonneg _)

/-- Representation of `gaussianLikelihood` in terms of `ProbabilityTheory.weightedGibbsLikelihood`
and `ProbabilityTheory.quadMisfitPotential`. -/
theorem gaussianLikelihood_eq_weightedGibbsLikelihood (σ : ℝ) (g : ι → ℝ)
    (F : Θ → ι → ℝ) (θ : Θ) :
    gaussianLikelihood σ g (F θ) =
      weightedGibbsLikelihood
        (fun _ ↦ ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σ ^ Fintype.card ι)⁻¹)
        (quadMisfitPotential (fun _ ↦ 1 / (2 * σ ^ 2)) g F) θ := by
  rw [gaussianLikelihood_def, weightedGibbsLikelihood_apply, quadMisfitPotential_apply, neg_mul]

/-- Representation of `gaussianPrecisionLikelihood` in terms of
`ProbabilityTheory.weightedGibbsLikelihood` and `ProbabilityTheory.quadMisfitPotential`. -/
theorem gaussianPrecisionLikelihood_eq_weightedGibbsLikelihood (s : ℝ) (g : ι → ℝ)
    (F : Θ → ι → ℝ) (θ : Θ) :
    gaussianPrecisionLikelihood s g (F θ) =
      weightedGibbsLikelihood
        (fun _ ↦ (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2))
        (quadMisfitPotential (fun _ ↦ s / 2) g F) θ := by
  rw [gaussianPrecisionLikelihood_def, weightedGibbsLikelihood_apply, quadMisfitPotential_apply,
    neg_mul]

/-- Equivalence between `gaussianPrecisionLikelihood` with precision `s = (σ ^ 2)⁻¹` and
`gaussianLikelihood` with standard deviation `σ > 0`. -/
theorem gaussianPrecisionLikelihood_inv_sq {σ : ℝ} (hσ : 0 < σ) (g f : ι → ℝ) :
    gaussianPrecisionLikelihood (σ ^ 2)⁻¹ g f = gaussianLikelihood σ g f := by
  rw [gaussianPrecisionLikelihood_def, gaussianLikelihood_def]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h_pref :
      ((σ ^ 2)⁻¹ / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) =
        ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σ ^ Fintype.card ι)⁻¹ := by
    rw [div_eq_mul_inv, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg σ)) (inv_nonneg.mpr hpi.le),
      Real.inv_rpow (sq_nonneg σ), Real.inv_rpow hpi.le, ← mul_inv, mul_comm,
      show σ ^ (2 : ℕ) = σ ^ (2 : ℝ) from (Real.rpow_two σ).symm,
      ← Real.rpow_mul hσ.le, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have h_exp : -((σ ^ 2)⁻¹ / 2) = -(1 / (2 * σ ^ 2)) := by ring
  rw [h_pref, h_exp]

/-- Equivalence between `gaussianPrecisionLikelihood` with precision `s = σ ^ (-2 : ℤ)` and
`gaussianLikelihood` with standard deviation `σ > 0`. -/
theorem gaussianPrecisionLikelihood_zpow_neg_two {σ : ℝ} (hσ : 0 < σ) (g f : ι → ℝ) :
    gaussianPrecisionLikelihood (σ ^ (-2 : ℤ)) g f = gaussianLikelihood σ g f := by
  rw [show σ ^ (-2 : ℤ) = (σ ^ 2)⁻¹ by norm_num]
  exact gaussianPrecisionLikelihood_inv_sq hσ g f

/-- Coordinate-product factorization of `gaussianLikelihood` into independent univariate Gaussian
densities `ProbabilityTheory.gaussianPDFReal` for any `σ ≥ 0`. -/
theorem gaussianLikelihood_eq_prod_gaussianPDFReal {σ : ℝ} (hσ : 0 ≤ σ) (g f : ι → ℝ) :
    gaussianLikelihood σ g f =
      ∏ i, gaussianPDFReal (f i) (σ ^ 2).toNNReal (g i) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have : Nonempty ι := ⟨i₀⟩
      have hcard : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
      have hlhs : gaussianLikelihood 0 g f = 0 := by
        simp [zero_pow hcard]
      have hrhs : (∏ i, gaussianPDFReal (f i) ((0 : ℝ) ^ 2).toNNReal (g i)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp
      rw [hlhs, hrhs]
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      simp
  · have hv : ((σ ^ 2).toNNReal : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    simp_rw [gaussianPDFReal, hv, Real.sqrt_mul hpi, Real.sqrt_sq hσ_pos.le,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const, Finset.card_univ,
      mul_pow, ← Real.exp_sum]
    have h_sqrt_pow : √(2 * Real.pi) ^ Fintype.card ι =
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi, one_div_mul_eq_div]
    have h_sum_eq :
        ∑ i, -(g i - f i) ^ 2 / (2 * σ ^ 2) = -(1 / (2 * σ ^ 2)) * ∑ i, (g i - f i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [gaussianLikelihood_def, h_sqrt_pow, h_sum_eq]

/-- Extended-nonnegative product factorization of `gaussianPDF` matching
`ENNReal.ofReal (gaussianLikelihood σ g f)`. -/
theorem prod_gaussianPDF_eq_ofReal_gaussianLikelihood {σ : ℝ} (hσ : 0 ≤ σ) (g f : ι → ℝ) :
    ∏ i, gaussianPDF (f i) (σ ^ 2).toNNReal (g i) =
      ENNReal.ofReal (gaussianLikelihood σ g f) := by
  simp_rw [gaussianPDF_def]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _),
    gaussianLikelihood_eq_prod_gaussianPDFReal hσ g f]

/-- Coordinate-product factorization of `gaussianPrecisionLikelihood` for precision `s > 0`. -/
theorem gaussianPrecisionLikelihood_eq_prod_gaussianPDFReal {s : ℝ} (hs : 0 < s)
    (g f : ι → ℝ) :
    gaussianPrecisionLikelihood s g f =
      ∏ i, gaussianPDFReal (f i) s⁻¹.toNNReal (g i) := by
  have hσ : 0 < √s⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hs)
  have hsq : (√s⁻¹) ^ 2 = s⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hs.le)
  have hs_eq : s = ((√s⁻¹) ^ 2)⁻¹ := by rw [hsq, inv_inv]
  conv_lhs => rw [hs_eq, gaussianPrecisionLikelihood_inv_sq hσ]
  rw [gaussianLikelihood_eq_prod_gaussianPDFReal hσ.le g f, hsq]

/-- Negative logarithm of `gaussianLikelihood` for `σ > 0`, recovering the weighted least-squares
misfit plus the log-normalization constant. -/
theorem neg_log_gaussianLikelihood {σ : ℝ} (hσ : 0 < σ) (g f : ι → ℝ) :
    -Real.log (gaussianLikelihood σ g f) =
      (1 / (2 * σ ^ 2)) * ∑ i, (g i - f i) ^ 2 +
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) +
          (Fintype.card ι : ℝ) * Real.log σ := by
  rw [gaussianLikelihood_def]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpref : (0 : ℝ) < (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * σ ^ Fintype.card ι :=
    by positivity
  rw [Real.log_mul (inv_ne_zero hpref.ne') (Real.exp_ne_zero _), Real.log_inv,
    Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (pow_pos hσ _).ne',
    Real.log_rpow hpi, Real.log_pow, Real.log_exp]
  ring

/-- Precision-parameterized Gaussian likelihood on a receiver–time product array `ρ × ι`, written
in terms of `multiReceiverL2Dist`. -/
theorem gaussianPrecisionLikelihood_uncurry_eq (s : ℝ) (g f : ρ → ι → ℝ) :
    gaussianPrecisionLikelihood s (Function.uncurry g) (Function.uncurry f) =
      (s / (2 * Real.pi)) ^ (((Fintype.card ρ : ℝ) * (Fintype.card ι : ℝ)) / 2) *
        Real.exp (-(s / 2) * multiReceiverL2Dist f g) := by
  rw [gaussianPrecisionLikelihood_def, Fintype.card_prod, Nat.cast_mul, multiReceiverL2Dist_def,
    Fintype.sum_prod_type]
  rfl

/-- Receiver-wise product factorization of `gaussianPrecisionLikelihood` into the joint `ρ × ι`
precision likelihood for any `s ≥ 0`. -/
theorem prod_gaussianPrecisionLikelihood_eq_uncurry {s : ℝ} (hs : 0 ≤ s)
    (g f : ρ → ι → ℝ) :
    (∏ r, gaussianPrecisionLikelihood s (g r) (f r)) =
      gaussianPrecisionLikelihood s (Function.uncurry g) (Function.uncurry f) := by
  simp_rw [gaussianPrecisionLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum]
  have h_pref :
      ((s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2)) ^ Fintype.card ρ =
        (s / (2 * Real.pi)) ^ ((Fintype.card (ρ × ι) : ℝ) / 2) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · by_cases hι : Fintype.card ι = 0
      · simp [hι]
      · by_cases hρ : Fintype.card ρ = 0
        · simp [hρ]
        · have h1 : (0 : ℝ) < (Fintype.card ι : ℝ) / 2 := by positivity
          have h2 : (0 : ℝ) < ((Fintype.card ρ : ℝ) * (Fintype.card ι : ℝ)) / 2 := by
            have hρ' : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hρ)
            have hι' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hι)
            positivity
          simp [zero_div, Real.zero_rpow h1.ne', Real.zero_rpow h2.ne', zero_pow hρ]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hs_pos.le (by positivity))]
      congr 1
      ring
  have h_sum :
      ∑ r, -(s / 2) * ∑ k, (g r k - f r k) ^ 2 =
        -(s / 2) * ∑ p : ρ × ι, (Function.uncurry g p - Function.uncurry f p) ^ 2 := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    rfl
  rw [h_pref, h_sum]

/-- Receiver-wise product of precision Gaussian likelihoods expressed via `multiReceiverL2Dist`. -/
theorem prod_gaussianPrecisionLikelihood_eq_multiReceiverL2Dist {s : ℝ} (hs : 0 ≤ s)
    (g f : ρ → ι → ℝ) :
    (∏ r, gaussianPrecisionLikelihood s (g r) (f r)) =
      (s / (2 * Real.pi)) ^ (((Fintype.card ρ : ℝ) * (Fintype.card ι : ℝ)) / 2) *
        Real.exp (-(s / 2) * multiReceiverL2Dist f g) := by
  rw [prod_gaussianPrecisionLikelihood_eq_uncurry hs g f, gaussianPrecisionLikelihood_uncurry_eq]

end GaussianDefs

end GaussianLikelihoods

/-! ### 2. Wasserstein exponential likelihood and negative log-posterior recovery -/

section WassersteinLikelihoods

section WassersteinDefs

variable {Θ ρ ρ₁ ρ₂ α : Type*} [Fintype ρ] [Fintype ρ₁] [Fintype ρ₂]

/-- The Wasserstein exponential likelihood
$$L_{\mathrm{exp}}(\theta) = s^N \exp(-s \, d_W)$$
with signal length parameter `N`, positive rate parameter `s`, and Wasserstein misfit `dW`. -/
@[expose] noncomputable def wassersteinLikelihood (N : ℕ) (s dW : ℝ) : ℝ :=
  s ^ N * Real.exp (-s * dW)

/-- Unfolding equation for `wassersteinLikelihood`. -/
theorem wassersteinLikelihood_def (N : ℕ) (s dW : ℝ) :
    wassersteinLikelihood N s dW = s ^ N * Real.exp (-s * dW) := by rfl

/-- Pointwise evaluation of `wassersteinLikelihood`. -/
@[simp, grind =]
theorem wassersteinLikelihood_apply (N : ℕ) (s dW : ℝ) :
    wassersteinLikelihood N s dW = s ^ N * Real.exp (-s * dW) := by rfl

/-- Representation of `wassersteinLikelihood` in terms of
`ProbabilityTheory.weightedGibbsLikelihood`. -/
theorem wassersteinLikelihood_eq_weightedGibbsLikelihood (N : ℕ) (s : ℝ) (dW : Θ → ℝ)
    (θ : Θ) :
    wassersteinLikelihood N s (dW θ) =
      weightedGibbsLikelihood (fun _ ↦ s ^ N) (fun t ↦ s * dW t) θ := by
  simp [weightedGibbsLikelihood_apply]

/-- Strict positivity of `wassersteinLikelihood` when `0 < s`. -/
theorem wassersteinLikelihood_pos {s : ℝ} (hs : 0 < s) (N : ℕ) (dW : ℝ) :
    0 < wassersteinLikelihood N s dW := by
  rw [wassersteinLikelihood_def]
  positivity

/-- Nonnegativity of `wassersteinLikelihood` when `0 ≤ s`. -/
theorem wassersteinLikelihood_nonneg {s : ℝ} (hs : 0 ≤ s) (N : ℕ) (dW : ℝ) :
    0 ≤ wassersteinLikelihood N s dW := by
  rw [wassersteinLikelihood_def]
  positivity

/-- For `s > 0`, `wassersteinLikelihood N s` is strictly antitone in the misfit `dW`. -/
theorem wassersteinLikelihood_strictAnti {N : ℕ} {s : ℝ} (hs : 0 < s) :
    StrictAnti (wassersteinLikelihood N s) := fun _ _ hlt ↦ by
  rw [wassersteinLikelihood_def, wassersteinLikelihood_def]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (by nlinarith)) (pow_pos hs N)

/-- For `s ≥ 0`, `wassersteinLikelihood N s` is antitone in the misfit `dW`. -/
theorem wassersteinLikelihood_antitone {N : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Antitone (wassersteinLikelihood N s) := fun _ _ hle ↦ by
  rw [wassersteinLikelihood_def, wassersteinLikelihood_def]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg hs N)

/-- Trace-by-trace multi-signal Wasserstein misfit $\sum_{r \in \rho} d_W(f_r, g_r)$ across
multiple receivers or source–receiver traces `ρ`. -/
@[expose] def traceByTraceMisfit (dW : α → α → ℝ) (f g : ρ → α) : ℝ :=
  ∑ r, dW (f r) (g r)

/-- Unfolding equation for `traceByTraceMisfit`. -/
theorem traceByTraceMisfit_def (dW : α → α → ℝ) (f g : ρ → α) :
    traceByTraceMisfit dW f g = ∑ r, dW (f r) (g r) := by rfl

/-- Pointwise expansion of `traceByTraceMisfit`. -/
@[simp, grind =]
theorem traceByTraceMisfit_apply (dW : α → α → ℝ) (f g : ρ → α) :
    traceByTraceMisfit dW f g = ∑ r, dW (f r) (g r) := by rfl

/-- Nonnegativity of `traceByTraceMisfit` when each trace misfit is nonnegative. -/
theorem traceByTraceMisfit_nonneg {dW : α → α → ℝ} {f g : ρ → α}
    (hdW : ∀ r, 0 ≤ dW (f r) (g r)) : 0 ≤ traceByTraceMisfit dW f g :=
  Finset.sum_nonneg fun r _ ↦ hdW r

/-- Double-sum expansion of `traceByTraceMisfit` on a product index type `ρ₁ × ρ₂` (such as
multiple sources and multiple receivers). -/
theorem traceByTraceMisfit_prod (dW : α → α → ℝ) (f g : ρ₁ → ρ₂ → α) :
    traceByTraceMisfit dW (Function.uncurry f) (Function.uncurry g) =
      ∑ i, ∑ r, dW (f i r) (g i r) := by
  rw [traceByTraceMisfit_def, Fintype.sum_prod_type]
  rfl

/-- Trace-by-trace multi-signal Wasserstein exponential likelihood
$s^N \exp\bigl(-s \sum_{r \in \rho} d_W(f_r, g_r)\bigr)$. -/
@[expose] noncomputable def multiTraceWassersteinLikelihood (N : ℕ) (s : ℝ)
    (dW : α → α → ℝ) (f g : ρ → α) : ℝ :=
  wassersteinLikelihood N s (traceByTraceMisfit dW f g)

/-- Unfolding equation for `multiTraceWassersteinLikelihood`. -/
theorem multiTraceWassersteinLikelihood_def (N : ℕ) (s : ℝ)
    (dW : α → α → ℝ) (f g : ρ → α) :
    multiTraceWassersteinLikelihood N s dW f g =
      wassersteinLikelihood N s (traceByTraceMisfit dW f g) := by rfl

/-- Pointwise evaluation of `multiTraceWassersteinLikelihood`. -/
@[simp, grind =]
theorem multiTraceWassersteinLikelihood_apply (N : ℕ) (s : ℝ)
    (dW : α → α → ℝ) (f g : ρ → α) :
    multiTraceWassersteinLikelihood N s dW f g =
      s ^ N * Real.exp (-s * ∑ r, dW (f r) (g r)) := by rfl

/-- Strict positivity of `multiTraceWassersteinLikelihood` when `0 < s`. -/
theorem multiTraceWassersteinLikelihood_pos {s : ℝ} (hs : 0 < s) (N : ℕ)
    (dW : α → α → ℝ) (f g : ρ → α) :
    0 < multiTraceWassersteinLikelihood N s dW f g :=
  wassersteinLikelihood_pos hs N _

/-- Nonnegativity of `multiTraceWassersteinLikelihood` when `0 ≤ s`. -/
theorem multiTraceWassersteinLikelihood_nonneg {s : ℝ} (hs : 0 ≤ s) (N : ℕ)
    (dW : α → α → ℝ) (f g : ρ → α) :
    0 ≤ multiTraceWassersteinLikelihood N s dW f g :=
  wassersteinLikelihood_nonneg hs N _

/-- Double-sum formula for `multiTraceWassersteinLikelihood` on a product index type `ρ₁ × ρ₂`. -/
theorem multiTraceWassersteinLikelihood_prod (N : ℕ) (s : ℝ)
    (dW : α → α → ℝ) (f g : ρ₁ → ρ₂ → α) :
    multiTraceWassersteinLikelihood N s dW (Function.uncurry f) (Function.uncurry g) =
      s ^ N * Real.exp (-s * ∑ i, ∑ r, dW (f i r) (g i r)) := by
  rw [multiTraceWassersteinLikelihood_def, wassersteinLikelihood_def, traceByTraceMisfit_prod]

/-- Algebraic product of single-trace Wasserstein likelihoods across `ρ`: multiplying `|ρ|`
independent trace likelihoods scales the exponent of `s` to `|ρ| * N`. -/
theorem prod_wassersteinLikelihood_eq (N : ℕ) (s : ℝ) (dW : α → α → ℝ) (f g : ρ → α) :
    (∏ r, wassersteinLikelihood N s (dW (f r) (g r))) =
      s ^ (Fintype.card ρ * N) * Real.exp (-s * traceByTraceMisfit dW f g) := by
  simp_rw [wassersteinLikelihood_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← pow_mul, ← Real.exp_sum, ← Finset.mul_sum, mul_comm (Fintype.card ρ) N]
  rfl

end WassersteinDefs

section NegLogRecovery

variable {Θ : Type*}

/-- Negative-log transformation of `wassersteinLikelihood` for fixed `s > 0`, recovering the
scaled deterministic Wasserstein misfit `s * dW - N * log s`. -/
theorem neg_log_wassersteinLikelihood {N : ℕ} {s : ℝ} (hs : 0 < s) (dW : ℝ) :
    -Real.log (wassersteinLikelihood N s dW) = s * dW - (N : ℝ) * Real.log s := by
  rw [wassersteinLikelihood_def, Real.log_mul (pow_pos hs N).ne' (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp]
  ring

/-- For fixed `s > 0`, minimizing `-log L_exp` is equivalent to minimizing the misfit `dW`. -/
theorem neg_log_wassersteinLikelihood_le_iff {N : ℕ} {s : ℝ} (hs : 0 < s) {d₁ d₂ : ℝ} :
    -Real.log (wassersteinLikelihood N s d₁) ≤ -Real.log (wassersteinLikelihood N s d₂) ↔
      d₁ ≤ d₂ := by
  rw [neg_log_wassersteinLikelihood hs d₁, neg_log_wassersteinLikelihood hs d₂,
    sub_le_sub_iff_right, mul_le_mul_iff_right₀ hs]

/-- Negative logarithm of the unnormalized Wasserstein posterior density
`wassersteinLikelihood N s (dW θ) * priorDensity θ` for `s > 0` and positive prior density. -/
theorem neg_log_wassersteinPosteriorDensity {N : ℕ} {s : ℝ} (hs : 0 < s)
    {dW priorDensity : Θ → ℝ} {θ : Θ} (hprior : 0 < priorDensity θ) :
    -Real.log (wassersteinLikelihood N s (dW θ) * priorDensity θ) =
      s * dW θ - Real.log (priorDensity θ) - (N : ℝ) * Real.log s := by
  rw [Real.log_mul (wassersteinLikelihood_pos hs N _).ne' hprior.ne', neg_add_rev,
    neg_log_wassersteinLikelihood hs (dW θ)]
  ring

/-- Negative logarithm of the normalized Wasserstein posterior density
`Z⁻¹ * (wassersteinLikelihood N s (dW θ) * priorDensity θ)` for `s > 0`, `Z > 0`, and positive
prior density. -/
theorem neg_log_normalizedWassersteinPosteriorDensity {N : ℕ} {s Z : ℝ}
    (hs : 0 < s) (hZ : 0 < Z) {dW priorDensity : Θ → ℝ} {θ : Θ}
    (hprior : 0 < priorDensity θ) :
    -Real.log (Z⁻¹ * (wassersteinLikelihood N s (dW θ) * priorDensity θ)) =
      s * dW θ - Real.log (priorDensity θ) - (N : ℝ) * Real.log s + Real.log Z := by
  have hnum : 0 < wassersteinLikelihood N s (dW θ) * priorDensity θ :=
    mul_pos (wassersteinLikelihood_pos hs N _) hprior
  rw [Real.log_mul (inv_pos.mpr hZ).ne' hnum.ne', Real.log_inv, neg_add_rev,
    neg_log_wassersteinPosteriorDensity hs hprior]
  ring

/-- Negative logarithm of `ProbabilityTheory.gibbsDensity μ_prior (fun θ ↦ s * dW θ)` when the
Gibbs partition function is strictly positive. -/
theorem neg_log_gibbsDensity_wasserstein [MeasurableSpace Θ] (μ_prior : Measure Θ)
    (s : ℝ) (dW : Θ → ℝ)
    (hZ : 0 < gibbsPartition μ_prior (fun θ ↦ s * dW θ)) (θ : Θ) :
    -Real.log (gibbsDensity μ_prior (fun θ ↦ s * dW θ) θ) =
      s * dW θ + Real.log (gibbsPartition μ_prior (fun θ ↦ s * dW θ)) := by
  rw [gibbsDensity_apply, Real.log_mul (inv_pos.mpr hZ).ne' (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  ring

/-- Equivalence between minimizing the negative log-posterior density and minimizing `dW` on the
support `S` of a uniform prior density taking constant value `c > 0` on `S`. -/
theorem neg_log_wassersteinPosterior_le_iff_of_uniformPrior {N : ℕ} {s Z c : ℝ}
    (hs : 0 < s) (hZ : 0 < Z) (hc : 0 < c) {S : Set Θ}
    {dW priorDensity : Θ → ℝ} (hunif : ∀ θ ∈ S, priorDensity θ = c)
    {θ₁ θ₂ : Θ} (h₁ : θ₁ ∈ S) (h₂ : θ₂ ∈ S) :
    -Real.log (Z⁻¹ * (wassersteinLikelihood N s (dW θ₁) * priorDensity θ₁)) ≤
      -Real.log (Z⁻¹ * (wassersteinLikelihood N s (dW θ₂) * priorDensity θ₂)) ↔
      dW θ₁ ≤ dW θ₂ := by
  have hp₁ : 0 < priorDensity θ₁ := by rw [hunif θ₁ h₁]; exact hc
  have hp₂ : 0 < priorDensity θ₂ := by rw [hunif θ₂ h₂]; exact hc
  rw [neg_log_normalizedWassersteinPosteriorDensity hs hZ hp₁,
    neg_log_normalizedWassersteinPosteriorDensity hs hZ hp₂, hunif θ₁ h₁, hunif θ₂ h₂]
  constructor <;> intro h <;> nlinarith

/-- Specialization to a product uniform prior density $\prod_{j=1}^m p_{\mathrm{Unif}(\alpha_j,
\beta_j)}(\theta_j)$: over the hyperrectangle $\prod_j (\alpha_j, \beta_j]$, minimizing the negative
log-posterior is equivalent to minimizing the Wasserstein misfit `dW`. -/
theorem neg_log_wassersteinPosterior_le_iff_of_prodUniformPDFReal {m N : ℕ} {s Z : ℝ}
    (hs : 0 < s) (hZ : 0 < Z) {a b : Fin m → ℝ} (hab : ∀ j, a j < b j)
    {dW : (Fin m → ℝ) → ℝ} {θ₁ θ₂ : Fin m → ℝ}
    (h₁ : ∀ j, θ₁ j ∈ Set.Ioc (a j) (b j)) (h₂ : ∀ j, θ₂ j ∈ Set.Ioc (a j) (b j)) :
    let π_prior : (Fin m → ℝ) → ℝ :=
      fun θ ↦ ∏ j, TauCeti.Probability.uniformPDFReal (a j) (b j) (θ j);
    -Real.log (Z⁻¹ * (wassersteinLikelihood N s (dW θ₁) * π_prior θ₁)) ≤
      -Real.log (Z⁻¹ * (wassersteinLikelihood N s (dW θ₂) * π_prior θ₂)) ↔
      dW θ₁ ≤ dW θ₂ := by
  intro π_prior
  set c : ℝ := ∏ j, (b j - a j)⁻¹
  have hc : 0 < c := Finset.prod_pos fun j _ ↦ inv_pos.mpr (sub_pos.mpr (hab j))
  refine neg_log_wassersteinPosterior_le_iff_of_uniformPrior hs hZ hc
    (S := {θ | ∀ j, θ j ∈ Set.Ioc (a j) (b j)}) (fun θ hθ ↦ ?_) h₁ h₂
  simp only [π_prior, c]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact TauCeti.Probability.uniformPDFReal_of_mem (hθ j)

end NegLogRecovery

end WassersteinLikelihoods

/-! ### 3. Bayes' rule, Gibbs posterior equivalence, and well-definedness -/

section GibbsPosteriorBridge

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Integrability of `fun θ ↦ Real.exp (-(s * dW θ))` with respect to a finite measure `μ_prior`
when `s ≥ 0` and `dW` is `μ_prior`-almost everywhere measurable and bounded below. -/
theorem integrable_exp_neg_mul_of_bddBelow {μ_prior : Measure Θ} [IsFiniteMeasure μ_prior]
    {s c : ℝ} (hs : 0 ≤ s) {dW : Θ → ℝ} (hdW_meas : AEStronglyMeasurable dW μ_prior)
    (hdW_bdd : ∀ᵐ θ ∂μ_prior, c ≤ dW θ) :
    Integrable (fun θ ↦ Real.exp (-(s * dW θ))) μ_prior := by
  have h := integrable_weightedGibbsLikelihood (ψ₀ := μ_prior) (A := fun _ ↦ (1 : ℝ))
    (Φ := fun θ ↦ s * dW θ) (c := s * c) (integrable_const 1)
    (hdW_meas.const_mul s) (hdW_bdd.mono fun θ hθ ↦ mul_le_mul_of_nonneg_left hθ hs)
  simpa [weightedGibbsLikelihood_def] using h

/-- Integrability of `fun θ ↦ wassersteinLikelihood N s (dW θ)` with respect to a finite measure
`μ_prior` when `s ≥ 0` and `dW` is `μ_prior`-almost everywhere measurable and bounded below. -/
theorem integrable_wassersteinLikelihood_of_bddBelow {μ_prior : Measure Θ}
    [IsFiniteMeasure μ_prior] (N : ℕ) {s c : ℝ} (hs : 0 ≤ s) {dW : Θ → ℝ}
    (hdW_meas : AEStronglyMeasurable dW μ_prior) (hdW_bdd : ∀ᵐ θ ∂μ_prior, c ≤ dW θ) :
    Integrable (fun θ ↦ wassersteinLikelihood N s (dW θ)) μ_prior := by
  have h := integrable_weightedGibbsLikelihood (ψ₀ := μ_prior) (A := fun _ ↦ s ^ N)
    (Φ := fun θ ↦ s * dW θ) (c := s * c) (integrable_const (s ^ N))
    (hdW_meas.const_mul s) (hdW_bdd.mono fun θ hθ ↦ mul_le_mul_of_nonneg_left hθ hs)
  simpa [wassersteinLikelihood_def, weightedGibbsLikelihood_def] using h

/-- Integrability of `fun θ ↦ wassersteinLikelihood N s (dW θ)` with respect to a finite measure
`μ_prior` for `s ≥ 0` and measurable nonnegative `dW`. -/
theorem integrable_wassersteinLikelihood_of_nonneg {μ_prior : Measure Θ}
    [IsFiniteMeasure μ_prior] (N : ℕ) {s : ℝ} (hs : 0 ≤ s) {dW : Θ → ℝ}
    (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    Integrable (fun θ ↦ wassersteinLikelihood N s (dW θ)) μ_prior :=
  integrable_wassersteinLikelihood_of_bddBelow N hs hdW_meas.aestronglyMeasurable
    (ae_of_all _ hdW_nn)

/-- Cancellation of the constant prefactor `s ^ N > 0` in
`ProbabilityTheory.weightedGibbsPosterior` for the Wasserstein exponential likelihood, using
`ProbabilityTheory.weightedGibbsPosterior_add_const`. -/
theorem weightedGibbsPosterior_wassersteinLikelihood_eq_gibbsPosterior
    (μ_prior : Measure Θ) (N : ℕ) {s : ℝ} (hs : 0 < s) (dW : Θ → ℝ) :
    weightedGibbsPosterior μ_prior (fun _ ↦ s ^ N) (fun θ ↦ s * dW θ) =
      gibbsPosterior μ_prior (fun θ ↦ s * dW θ) := by
  have hL :
      weightedGibbsLikelihood (fun _ ↦ s ^ N) (fun θ ↦ s * dW θ) =
        weightedGibbsLikelihood (fun _ ↦ (1 : ℝ)) (fun θ ↦ s * dW θ + (-(N : ℝ) * Real.log s)) := by
    ext θ
    rw [weightedGibbsLikelihood_apply, weightedGibbsLikelihood_apply, one_mul,
      neg_add, Real.exp_add, show -(-(N : ℝ) * Real.log s) = (N : ℝ) * Real.log s by ring,
      ← Real.log_pow, Real.exp_log (pow_pos hs N)]
    ring
  have hZ :
      weightedGibbsPartition μ_prior (fun _ ↦ s ^ N) (fun θ ↦ s * dW θ) =
        weightedGibbsPartition μ_prior (fun _ ↦ (1 : ℝ))
          (fun θ ↦ s * dW θ + (-(N : ℝ) * Real.log s)) := by
    rw [weightedGibbsPartition_def, weightedGibbsPartition_def, hL]
  have hf :
      weightedGibbsDensity μ_prior (fun _ ↦ s ^ N) (fun θ ↦ s * dW θ) =
        weightedGibbsDensity μ_prior (fun _ ↦ (1 : ℝ))
          (fun θ ↦ s * dW θ + (-(N : ℝ) * Real.log s)) := by
    ext θ
    rw [weightedGibbsDensity_apply, weightedGibbsDensity_apply, hZ, hL]
  rw [weightedGibbsPosterior_def, hf, ← weightedGibbsPosterior_def,
    weightedGibbsPosterior_add_const, gibbsPosterior_def]

/-- Exact equality between the normalized Wasserstein posterior measure
`ProbabilityTheory.normalizedDensityMeasure` and `ProbabilityTheory.gibbsPosterior` whenever
`s > 0` and `exp (-s * dW)` is `μ_prior`-integrable. -/
theorem normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior
    (μ_prior : Measure Θ) (N : ℕ) {s : ℝ} (hs : 0 < s) {dW : Θ → ℝ}
    (h_int : Integrable (fun θ ↦ Real.exp (-(s * dW θ))) μ_prior) :
    normalizedDensityMeasure μ_prior
        (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ))) =
      gibbsPosterior μ_prior (fun θ ↦ s * dW θ) := by
  by_cases hμ : μ_prior = 0
  · subst hμ
    simp [normalizedDensityMeasure_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  have : NeZero μ_prior := ⟨hμ⟩
  have hZ_pos : 0 < gibbsPartition μ_prior (fun θ ↦ s * dW θ) := gibbsPartition_pos h_int
  let c : ℝ≥0∞ := ENNReal.ofReal (s ^ N)
  have hc_pos : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hs N)).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let f : Θ → ℝ := fun θ ↦ Real.exp (-(s * dW θ))
  let g : Θ → ℝ := h_int.1.aemeasurable.mk f
  have hfg : f =ᵐ[μ_prior] g := h_int.1.aemeasurable.ae_eq_mk
  have hg_meas : Measurable g := h_int.1.aemeasurable.measurable_mk
  have hp_eq :
      (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ))) =
        fun θ ↦ c * ENNReal.ofReal (f θ) := by
    ext θ
    rw [wassersteinLikelihood_def, ENNReal.ofReal_mul (pow_pos hs N).le, neg_mul]
  have h_lint :
      (∫⁻ θ, ENNReal.ofReal (wassersteinLikelihood N s (dW θ)) ∂μ_prior) =
        c * ENNReal.ofReal (gibbsPartition μ_prior (fun θ ↦ s * dW θ)) := by
    rw [hp_eq, lintegral_const_mul' c _ hc_top,
      ← ofReal_integral_eq_lintegral_ofReal h_int (ae_of_all _ fun θ ↦ (Real.exp_pos _).le),
      gibbsPartition_eq_integral]
  have hwd2 :
      μ_prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) =
        μ_prior.withDensity (fun θ ↦ ENNReal.ofReal (g θ)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hfg] with θ hθ
    rw [hθ]
  have hwd :
      μ_prior.withDensity (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ))) =
        c • μ_prior.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) := by
    have hwd1 :
        μ_prior.withDensity (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ))) =
          μ_prior.withDensity (fun θ ↦ c * ENNReal.ofReal (g θ)) := by
      refine withDensity_congr_ae ?_
      filter_upwards [hfg] with θ hθ
      rw [congr_fun hp_eq θ, ← hθ]
    rw [hwd1, hwd2, ← withDensity_smul c hg_meas.ennreal_ofReal]
    rfl
  rw [normalizedDensityMeasure_def, h_lint, hwd, smul_smul, ENNReal.mul_inv (Or.inl hc_pos)
    (Or.inl hc_top), mul_right_comm c⁻¹ _ c, ENNReal.inv_mul_cancel hc_pos hc_top, one_mul,
    ← ENNReal.ofReal_inv_of_pos hZ_pos, hwd2, ← withDensity_smul _ hg_meas.ennreal_ofReal,
    show gibbsPosterior μ_prior (fun θ ↦ s * dW θ) =
      μ_prior.withDensity (fun θ ↦ ENNReal.ofReal (gibbsDensity μ_prior (fun θ ↦ s * dW θ) θ)) by
        rw [gibbsPosterior_def, weightedGibbsPosterior_def, gibbsDensity_def]]
  refine withDensity_congr_ae ?_
  filter_upwards [hfg] with θ hθ
  rw [Pi.smul_apply, smul_eq_mul, ← hθ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
    gibbsDensity_apply]

/-- Specialization of `normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior` for
bounded measurable misfit functions `dW` on a finite prior measure space `(Θ, μ_prior)`. -/
theorem normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior_of_bdd
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {dW : Θ → ℝ} (hdW_meas : Measurable dW) (hdW_bdd : ∃ C, ∀ θ, |dW θ| ≤ C) :
    normalizedDensityMeasure μ_prior
        (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ))) =
      gibbsPosterior μ_prior (fun θ ↦ s * dW θ) := by
  obtain ⟨C, hC⟩ := hdW_bdd
  refine normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior μ_prior N hs ?_
  exact integrable_exp_neg_mul_of_bddBelow hs.le hdW_meas.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ (abs_le.mp (hC θ)).1)

/-- Specialization of `normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior` for
measurable nonnegative misfit functions `dW` on a finite prior measure space `(Θ, μ_prior)`. -/
theorem normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior_of_nonneg
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] (N : ℕ) {s : ℝ} (hs : 0 < s)
    {dW : Θ → ℝ} (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    normalizedDensityMeasure μ_prior
        (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ))) =
      gibbsPosterior μ_prior (fun θ ↦ s * dW θ) :=
  normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior μ_prior N hs
    (integrable_exp_neg_mul_of_bddBelow hs.le hdW_meas.aestronglyMeasurable (ae_of_all _ hdW_nn))

/-- Well-definedness as a probability measure of the Wasserstein-exponential Gibbs posterior for any
finite nonzero prior measure `μ_prior`, rate `s ≥ 0`, and measurable nonnegative misfit `dW`. -/
theorem isProbabilityMeasure_gibbsPosterior_wasserstein
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] [NeZero μ_prior]
    {s : ℝ} (hs : 0 ≤ s) {dW : Θ → ℝ} (hdW_meas : Measurable dW)
    (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    IsProbabilityMeasure (gibbsPosterior μ_prior (fun θ ↦ s * dW θ)) :=
  isProbabilityMeasure_gibbsPosterior
    (integrable_exp_neg_mul_of_bddBelow hs hdW_meas.aestronglyMeasurable (ae_of_all _ hdW_nn))

/-- Well-definedness as a probability measure of the normalized Wasserstein likelihood measure
`ProbabilityTheory.normalizedDensityMeasure` for any finite nonzero prior measure `μ_prior`, rate
`s > 0`, and measurable nonnegative misfit `dW`. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_wasserstein
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] [NeZero μ_prior]
    (N : ℕ) {s : ℝ} (hs : 0 < s) {dW : Θ → ℝ} (hdW_meas : Measurable dW)
    (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    IsProbabilityMeasure
      (normalizedDensityMeasure μ_prior
        (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ)))) := by
  rw [normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior_of_nonneg μ_prior N hs
    hdW_meas hdW_nn]
  exact isProbabilityMeasure_gibbsPosterior_wasserstein μ_prior hs.le hdW_meas hdW_nn

/-- Well-definedness as a probability measure of the Wasserstein-exponential Gibbs posterior for
any finite nonzero prior measure `μ_prior`, rate `s ≥ 0`, and bounded measurable misfit `dW`. -/
theorem isProbabilityMeasure_gibbsPosterior_wasserstein_of_bdd
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] [NeZero μ_prior]
    {s : ℝ} (hs : 0 ≤ s) {dW : Θ → ℝ} (hdW_meas : Measurable dW)
    (hdW_bdd : ∃ C, ∀ θ, |dW θ| ≤ C) :
    IsProbabilityMeasure (gibbsPosterior μ_prior (fun θ ↦ s * dW θ)) := by
  obtain ⟨C, hC⟩ := hdW_bdd
  exact isProbabilityMeasure_gibbsPosterior
    (integrable_exp_neg_mul_of_bddBelow hs hdW_meas.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ (abs_le.mp (hC θ)).1))

/-- Well-definedness as a probability measure of the normalized Wasserstein likelihood measure
`ProbabilityTheory.normalizedDensityMeasure` for any finite nonzero prior measure `μ_prior`, rate
`s > 0`, and bounded measurable misfit `dW`. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_wasserstein_of_bdd
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] [NeZero μ_prior]
    (N : ℕ) {s : ℝ} (hs : 0 < s) {dW : Θ → ℝ} (hdW_meas : Measurable dW)
    (hdW_bdd : ∃ C, ∀ θ, |dW θ| ≤ C) :
    IsProbabilityMeasure
      (normalizedDensityMeasure μ_prior
        (fun θ ↦ ENNReal.ofReal (wassersteinLikelihood N s (dW θ)))) := by
  rw [normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior_of_bdd μ_prior N hs
    hdW_meas hdW_bdd]
  exact isProbabilityMeasure_gibbsPosterior_wasserstein_of_bdd μ_prior hs.le hdW_meas hdW_bdd

/-- Well-definedness as a probability measure of the trace-by-trace multi-signal Wasserstein Gibbs
posterior for any finite nonzero prior measure `μ_prior`, rate `s ≥ 0`, and measurable nonnegative
trace misfits. -/
theorem isProbabilityMeasure_gibbsPosterior_multiTrace {ρ α : Type*} [Fintype ρ]
    (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior] [NeZero μ_prior]
    {s : ℝ} (hs : 0 ≤ s) {dW : α → α → ℝ} {f : Θ → ρ → α} {g : ρ → α}
    (hm : Measurable (fun θ ↦ traceByTraceMisfit dW (f θ) g))
    (hnn : ∀ θ r, 0 ≤ dW (f θ r) (g r)) :
    IsProbabilityMeasure
      (gibbsPosterior μ_prior (fun θ ↦ s * traceByTraceMisfit dW (f θ) g)) :=
  isProbabilityMeasure_gibbsPosterior_wasserstein μ_prior hs hm
    (fun θ ↦ traceByTraceMisfit_nonneg (hnn θ))

/-- Bayes' rule evaluation of the Wasserstein-exponential Gibbs posterior on a measurable set `B`:
$\pi(B \mid g) = \frac{\int_B L_{\mathrm{exp}}(\theta)\,\mathrm{d}\mu_{\mathrm{prior}}(\theta)}
{\int_\Theta L_{\mathrm{exp}}(\theta)\,\mathrm{d}\mu_{\mathrm{prior}}(\theta)}$. -/
theorem gibbsPosterior_wasserstein_real_apply (μ_prior : Measure Θ) [IsFiniteMeasure μ_prior]
    (N : ℕ) {s : ℝ} (hs : 0 < s) {dW : Θ → ℝ} (hdW_meas : Measurable dW)
    (hdW_nn : ∀ θ, 0 ≤ dW θ) {B : Set Θ} (hB : MeasurableSet B) :
    (gibbsPosterior μ_prior (fun θ ↦ s * dW θ)).real B =
      (∫ θ in B, wassersteinLikelihood N s (dW θ) ∂μ_prior) /
        (∫ θ, wassersteinLikelihood N s (dW θ) ∂μ_prior) := by
  rw [← normalizedDensityMeasure_wassersteinLikelihood_eq_gibbsPosterior_of_nonneg μ_prior N hs
    hdW_meas hdW_nn, normalizedDensityMeasure_real_apply _ _ hB]
  have hL_int : Integrable (fun θ ↦ wassersteinLikelihood N s (dW θ)) μ_prior :=
    integrable_wassersteinLikelihood_of_nonneg N hs.le hdW_meas hdW_nn
  have hL_nn : ∀ θ, 0 ≤ wassersteinLikelihood N s (dW θ) :=
    fun θ ↦ wassersteinLikelihood_nonneg hs.le N _
  rw [← ofReal_integral_eq_lintegral_ofReal hL_int.restrict (ae_of_all _ hL_nn),
    ← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun θ _ ↦ hL_nn θ),
    ENNReal.toReal_ofReal (integral_nonneg hL_nn)]

/-- Density form of Bayes' rule when the prior measure has density `π_prior` against a reference
measure `ν`:
$\pi(B \mid g) = \frac{\int_B L_{\mathrm{exp}}(\theta)\pi_{\mathrm{prior}}(\theta)\,\mathrm{d}\nu}
{\int_\Theta L_{\mathrm{exp}}(\theta)\pi_{\mathrm{prior}}(\theta)\,\mathrm{d}\nu}$. -/
theorem gibbsPosterior_wasserstein_withDensity_real_apply {ν : Measure Θ}
    (N : ℕ) {s : ℝ} (hs : 0 < s) {dW π_prior : Θ → ℝ}
    (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ)
    (hπ_meas : Measurable π_prior) (hπ_nn : ∀ θ, 0 ≤ π_prior θ) (hπ_int : Integrable π_prior ν)
    {B : Set Θ} (hB : MeasurableSet B) :
    let μ_prior := ν.withDensity (fun θ ↦ ENNReal.ofReal (π_prior θ))
    (gibbsPosterior μ_prior (fun θ ↦ s * dW θ)).real B =
      (∫ θ in B, wassersteinLikelihood N s (dW θ) * π_prior θ ∂ν) /
        (∫ θ, wassersteinLikelihood N s (dW θ) * π_prior θ ∂ν) := by
  intro μ_prior
  have h_fin : IsFiniteMeasure μ_prior := isFiniteMeasure_withDensity <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hπ_int (ae_of_all _ hπ_nn)]
    exact ENNReal.ofReal_ne_top
  rw [gibbsPosterior_wasserstein_real_apply μ_prior N hs hdW_meas hdW_nn hB]
  have h_top : ∀ᵐ θ ∂ν, ENNReal.ofReal (π_prior θ) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have h_set :
      ∫ θ in B, wassersteinLikelihood N s (dW θ) ∂μ_prior =
        ∫ θ in B, wassersteinLikelihood N s (dW θ) * π_prior θ ∂ν := by
    dsimp only [μ_prior]
    rw [restrict_withDensity hB,
      integral_withDensity_eq_integral_toReal_smul hπ_meas.ennreal_ofReal
        (ae_restrict_of_ae h_top)]
    refine setIntegral_congr_fun hB fun θ _ ↦ ?_
    rw [ENNReal.toReal_ofReal (hπ_nn θ), smul_eq_mul, mul_comm]
  have h_full :
      ∫ θ, wassersteinLikelihood N s (dW θ) ∂μ_prior =
        ∫ θ, wassersteinLikelihood N s (dW θ) * π_prior θ ∂ν := by
    dsimp only [μ_prior]
    rw [integral_withDensity_eq_integral_toReal_smul hπ_meas.ennreal_ofReal h_top]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hπ_nn θ), smul_eq_mul, mul_comm]
  rw [h_set, h_full]

end GibbsPosteriorBridge

/-! ### 4. Measurement noise models (§2.2 and §5.1–§5.3) -/

section NoiseModels

section AdditiveGaussianNoise

/-- Expectation of an additive-Gaussian observation `f + ε` with
`ε ~ gaussianReal 0 (σ ^ 2).toNNReal` is `f`. -/
theorem integral_const_add_gaussianReal_zero (f σ : ℝ) :
    ∫ ε, f + ε ∂gaussianReal 0 (σ ^ 2).toNNReal = f := by
  have hint : Integrable (fun ε : ℝ ↦ ε) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const f) hint, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_id_gaussianReal, add_zero]

/-- Variance of an additive-Gaussian observation `f + ε` with
`ε ~ gaussianReal 0 (σ ^ 2).toNNReal` is `σ ^ 2`. -/
theorem variance_const_add_gaussianReal_zero (f σ : ℝ) :
    Var[fun ε ↦ f + ε; gaussianReal 0 (σ ^ 2).toNNReal] = σ ^ 2 := by
  rw [variance_const_add (X := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable f,
    variance_fun_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]

/-- For a random variable `ε` with law `gaussianReal 0 (σ ^ 2).toNNReal`, the noisy observation
`f + ε` has law `gaussianReal f (σ ^ 2).toNNReal`. -/
theorem hasLaw_const_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {f σ : ℝ} (hε : HasLaw ε (gaussianReal 0 (σ ^ 2).toNNReal) P) :
    HasLaw (fun ω ↦ f + ε ω) (gaussianReal f (σ ^ 2).toNNReal) P := by
  simpa using gaussianReal_const_add hε f

/-- Expectation of `f + ε` for any random variable `ε` with law `gaussianReal 0 (σ ^ 2).toNNReal`
equals `f`. -/
theorem integral_add_gaussian_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {f σ : ℝ} (hε : HasLaw ε (gaussianReal 0 (σ ^ 2).toNNReal) P) :
    ∫ ω, f + ε ω ∂P = f := by
  have hcomp :
      ∫ ω, f + ε ω ∂P = ∫ x, f + x ∂gaussianReal 0 (σ ^ 2).toNNReal := by
    rw [← hε.map_eq, integral_map hε.aemeasurable (by fun_prop)]
  rw [hcomp, integral_const_add_gaussianReal_zero]

/-- Variance of `f + ε` for any random variable `ε` with law `gaussianReal 0 (σ ^ 2).toNNReal`
equals `σ ^ 2`. -/
theorem variance_add_gaussian_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {f σ : ℝ} (hε : HasLaw ε (gaussianReal 0 (σ ^ 2).toNNReal) P) :
    Var[fun ω ↦ f + ε ω; P] = σ ^ 2 := by
  have hcomp :
      Var[fun ω ↦ f + ε ω; P] =
        Var[fun x ↦ f + x; gaussianReal 0 (σ ^ 2).toNNReal] := by
    rw [← hε.map_eq, variance_map (by fun_prop) hε.aemeasurable]
    rfl
  rw [hcomp, variance_const_add_gaussianReal_zero]

/-- Additive Gaussian noise variance for the one-dimensional source inversion example with
$\sigma = 0.1 = 1/10$, giving variance $1/100$. -/
theorem variance_add_gaussian_ex1B (f : ℝ) :
    Var[fun ε ↦ f + ε; gaussianReal 0 ((1 / 10 : ℝ) ^ 2).toNNReal] = 1 / 100 := by
  rw [variance_const_add_gaussianReal_zero]
  norm_num

end AdditiveGaussianNoise

section MultiplicativeGammaSpeckle

/-- The unit-mean Gamma speckle distribution `gammaMeasure s s` (`0 < s`) has expectation `1`. -/
theorem integral_id_gammaMeasure_self {s : ℝ} (hs : 0 < s) :
    ∫ x, x ∂gammaMeasure s s = 1 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hs hs, div_self hs.ne']

/-- The unit-mean Gamma speckle distribution `gammaMeasure s s` (`0 < s`) has variance `1 / s`. -/
theorem variance_id_gammaMeasure_self {s : ℝ} (hs : 0 < s) :
    Var[id; gammaMeasure s s] = 1 / s := by
  rw [TauCeti.Probability.variance_id_gammaMeasure hs hs, sq, div_mul_cancel_left₀ hs.ne', one_div]

/-- Expectation of a multiplicative Gamma speckle observation `ε * f` with `ε ~ gammaMeasure s s`
(`0 < s`) equals `f`. -/
theorem integral_mul_const_gammaMeasure_self {s : ℝ} (hs : 0 < s) (f : ℝ) :
    ∫ x, x * f ∂gammaMeasure s s = f := by
  rw [integral_mul_const, integral_id_gammaMeasure_self hs, one_mul]

/-- Variance of a multiplicative Gamma speckle observation `ε * f` with `ε ~ gammaMeasure s s`
(`0 < s`) equals `f ^ 2 / s`. -/
theorem variance_mul_const_gammaMeasure_self {s : ℝ} (hs : 0 < s) (f : ℝ) :
    Var[fun x ↦ x * f; gammaMeasure s s] = f ^ 2 / s := by
  rw [variance_mul_const f (fun x : ℝ ↦ x) (gammaMeasure s s),
    show Var[fun x : ℝ ↦ x; gammaMeasure s s] = Var[id; gammaMeasure s s] from rfl,
    variance_id_gammaMeasure_self hs]
  ring

/-- Expectation of `ε * f` for a random variable `ε` with law `gammaMeasure s s` (`0 < s`)
equals `f`. -/
theorem integral_mul_gamma_speckle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hε : HasLaw ε (gammaMeasure s s) P) (f : ℝ) :
    ∫ ω, ε ω * f ∂P = f := by
  have hcomp : ∫ ω, ε ω * f ∂P = ∫ x, x * f ∂gammaMeasure s s := by
    rw [← hε.map_eq, integral_map hε.aemeasurable (by fun_prop)]
  rw [hcomp, integral_mul_const_gammaMeasure_self hs f]

/-- Variance of `ε * f` for a random variable `ε` with law `gammaMeasure s s` (`0 < s`)
equals `f ^ 2 / s`. -/
theorem variance_mul_gamma_speckle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hε : HasLaw ε (gammaMeasure s s) P) (f : ℝ) :
    Var[fun ω ↦ ε ω * f; P] = f ^ 2 / s := by
  have hcomp : Var[fun ω ↦ ε ω * f; P] = Var[fun x ↦ x * f; gammaMeasure s s] := by
    rw [← hε.map_eq, variance_map (by fun_prop) hε.aemeasurable]
    rfl
  rw [hcomp, variance_mul_const_gammaMeasure_self hs f]

end MultiplicativeGammaSpeckle

section SymmetricUniformNoise

/-- The symmetric uniform distribution `uniformMeasure (-a) a` (`0 < a`) has mean `0`. -/
theorem integral_id_uniformMeasure_symm {a : ℝ} (ha : 0 < a) :
    ∫ x, x ∂TauCeti.Probability.uniformMeasure (-a) a = 0 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith), neg_add_cancel, zero_div]

/-- The symmetric uniform distribution `uniformMeasure (-a) a` (`0 < a`) has variance
`a ^ 2 / 3`. -/
theorem variance_id_uniformMeasure_symm {a : ℝ} (ha : 0 < a) :
    Var[id; TauCeti.Probability.uniformMeasure (-a) a] = a ^ 2 / 3 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
  ring

/-- The identity map belongs to `L²` under any uniform measure `uniformMeasure a b`. -/
theorem memLp_id_uniformMeasure (a b : ℝ) :
    MemLp id 2 (TauCeti.Probability.uniformMeasure a b) :=
  memLp_of_bounded
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx)
    measurable_id.aestronglyMeasurable 2

end SymmetricUniformNoise

section CombinedMultiplicativeAdditiveNoise

/-- Expectation of combined multiplicative + additive noise `ε₁ * f + ε₂` for integrable
variables `ε₁` of mean `1` and `ε₂` of mean `0`. -/
theorem integral_mul_add_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} (hε₁_int : Integrable ε₁ P) (hε₂_int : Integrable ε₂ P)
    (hε₁_mean : ∫ ω, ε₁ ω ∂P = 1) (hε₂_mean : ∫ ω, ε₂ ω ∂P = 0) (f : ℝ) :
    ∫ ω, ε₁ ω * f + ε₂ ω ∂P = f := by
  rw [integral_add (hε₁_int.mul_const f) hε₂_int, integral_mul_const,
    hε₁_mean, hε₂_mean, one_mul, add_zero]

/-- Variance of combined multiplicative + additive noise `ε₁ * f + ε₂` for independent
square-integrable random variables `ε₁` and `ε₂`. -/
theorem variance_mul_add_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} (hε₁_mem : MemLp ε₁ 2 P) (hε₂_mem : MemLp ε₂ 2 P)
    (h_ind : IndepFun ε₁ ε₂ P) (f : ℝ) :
    Var[fun ω ↦ ε₁ ω * f + ε₂ ω; P] = f ^ 2 * Var[ε₁; P] + Var[ε₂; P] := by
  have h_ind' : IndepFun (fun ω ↦ ε₁ ω * f) ε₂ P :=
    h_ind.comp (measurable_id.mul_const f) measurable_id
  rw [h_ind'.variance_fun_add (hε₁_mem.mul_const f) hε₂_mem, variance_mul_const]
  ring

/-- Expectation of `ε₁ * f + ε₂` for `ε₁ ~ gammaMeasure s s` (`0 < s`) and square-integrable
centered `ε₂` equals `f`. -/
theorem integral_gamma_mul_add_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hε₁ : HasLaw ε₁ (gammaMeasure s s) P)
    (hε₂_mem : MemLp ε₂ 2 P) (hε₂_mean : ∫ ω, ε₂ ω ∂P = 0) (f : ℝ) :
    ∫ ω, ε₁ ω * f + ε₂ ω ∂P = f := by
  have : IsProbabilityMeasure (gammaMeasure s s) := isProbabilityMeasure_gammaMeasure hs hs
  have : IsProbabilityMeasure P := hε₁.isProbabilityMeasure
  have hε₁_int : Integrable ε₁ P :=
    hε₁.integrable ((TauCeti.Probability.memLp_id_gammaMeasure hs hs).integrable one_le_two)
  have hε₁_mean : ∫ ω, ε₁ ω ∂P = 1 :=
    hε₁.integral_eq.trans (integral_id_gammaMeasure_self hs)
  exact integral_mul_add_of_indep hε₁_int (hε₂_mem.integrable one_le_two) hε₁_mean hε₂_mean f

/-- Variance of `ε₁ * f + ε₂` for independent `ε₁ ~ gammaMeasure s s` (`0 < s`) and
square-integrable `ε₂` equals `f ^ 2 / s + Var[ε₂; P]`. -/
theorem variance_gamma_mul_add_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hε₁ : HasLaw ε₁ (gammaMeasure s s) P)
    (hε₂_mem : MemLp ε₂ 2 P) (h_ind : IndepFun ε₁ ε₂ P) (f : ℝ) :
    Var[fun ω ↦ ε₁ ω * f + ε₂ ω; P] = f ^ 2 / s + Var[ε₂; P] := by
  have hε₁_mem : MemLp ε₁ 2 P := hε₁.memLp (TauCeti.Probability.memLp_id_gammaMeasure hs hs)
  have hvar : Var[ε₁; P] = 1 / s := hε₁.variance_eq.trans (variance_id_gammaMeasure_self hs)
  rw [variance_mul_add_of_indep hε₁_mem hε₂_mem h_ind f, hvar]
  ring

/-- Expectation of combined Gamma–Uniform noise `ε₁ * f + ε₂` for `ε₁ ~ gammaMeasure s s` and
`ε₂ ~ uniformMeasure (-a) a` (`0 < s`, `0 < a`) equals `f`. -/
theorem integral_gamma_uniform_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hε₁ : HasLaw ε₁ (gammaMeasure s s) P)
    (hε₂ : HasLaw ε₂ (TauCeti.Probability.uniformMeasure (-a) a) P) (f : ℝ) :
    ∫ ω, ε₁ ω * f + ε₂ ω ∂P = f := by
  have hε₂_mem : MemLp ε₂ 2 P := hε₂.memLp (memLp_id_uniformMeasure (-a) a)
  have hε₂_mean : ∫ ω, ε₂ ω ∂P = 0 :=
    hε₂.integral_eq.trans (integral_id_uniformMeasure_symm ha)
  exact integral_gamma_mul_add_centered hs hε₁ hε₂_mem hε₂_mean f

/-- Variance of combined Gamma–Uniform noise `ε₁ * f + ε₂` for independent
`ε₁ ~ gammaMeasure s s` and `ε₂ ~ uniformMeasure (-a) a` (`0 < s`, `0 < a`) equals
`f ^ 2 / s + a ^ 2 / 3`. -/
theorem variance_gamma_uniform_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ ε₂ : Ω → ℝ} {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hε₁ : HasLaw ε₁ (gammaMeasure s s) P)
    (hε₂ : HasLaw ε₂ (TauCeti.Probability.uniformMeasure (-a) a) P)
    (h_ind : IndepFun ε₁ ε₂ P) (f : ℝ) :
    Var[fun ω ↦ ε₁ ω * f + ε₂ ω; P] = f ^ 2 / s + a ^ 2 / 3 := by
  have hε₂_mem : MemLp ε₂ 2 P := hε₂.memLp (memLp_id_uniformMeasure (-a) a)
  have hvar : Var[ε₂; P] = a ^ 2 / 3 :=
    hε₂.variance_eq.trans (variance_id_uniformMeasure_symm ha)
  rw [variance_gamma_mul_add_centered hs hε₁ hε₂_mem h_ind f, hvar]

/-- Product-measure expectation of combined multiplicative Gamma and additive Uniform noise
`p.1 * f + p.2` under `(gammaMeasure s s).prod (uniformMeasure (-a) a)` (`0 < s`, `0 < a`). -/
theorem integral_combinedNoise_prod {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (f : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * f + p.2 ∂
      (gammaMeasure s s).prod (TauCeti.Probability.uniformMeasure (-a) a) = f := by
  have : IsProbabilityMeasure (gammaMeasure s s) := isProbabilityMeasure_gammaMeasure hs hs
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-a) a) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have h1 : Integrable (fun x : ℝ ↦ x * f) (gammaMeasure s s) :=
    ((TauCeti.Probability.memLp_id_gammaMeasure hs hs).integrable one_le_two).mul_const f
  have h2 : Integrable (fun y : ℝ ↦ y) (TauCeti.Probability.uniformMeasure (-a) a) :=
    (memLp_id_uniformMeasure (-a) a).integrable one_le_two
  rw [integral_add (h1.comp_fst _) (h2.comp_snd _),
    integral_fun_fst (fun x : ℝ ↦ x * f), integral_fun_snd (fun y : ℝ ↦ y)]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
    integral_mul_const_gammaMeasure_self hs f, integral_id_uniformMeasure_symm ha, add_zero]

/-- Product-measure variance of combined multiplicative Gamma and additive Uniform noise
`p.1 * f + p.2` under `(gammaMeasure s s).prod (uniformMeasure (-a) a)` (`0 < s`, `0 < a`),
equaling `f ^ 2 / s + a ^ 2 / 3`. -/
theorem variance_combinedNoise_prod {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (f : ℝ) :
    Var[fun p : ℝ × ℝ ↦ p.1 * f + p.2;
      (gammaMeasure s s).prod (TauCeti.Probability.uniformMeasure (-a) a)] =
      f ^ 2 / s + a ^ 2 / 3 := by
  have : IsProbabilityMeasure (gammaMeasure s s) := isProbabilityMeasure_gammaMeasure hs hs
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-a) a) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have h1 : MemLp (fun x : ℝ ↦ x * f) 2 (gammaMeasure s s) :=
    (TauCeti.Probability.memLp_id_gammaMeasure hs hs).mul_const f
  have h2 : MemLp (fun y : ℝ ↦ y) 2 (TauCeti.Probability.uniformMeasure (-a) a) :=
    memLp_id_uniformMeasure (-a) a
  rw [variance_add_prod h1 h2, variance_mul_const_gammaMeasure_self hs f,
    show Var[fun y : ℝ ↦ y; TauCeti.Probability.uniformMeasure (-a) a] =
      Var[id; TauCeti.Probability.uniformMeasure (-a) a] from rfl,
    variance_id_uniformMeasure_symm ha]

/-- Combined noise variance for the one-dimensional source inversion example (`Gamma(60, 60)`
speckle + `Unif(-1/4, 1/4)` additive noise), equaling `f ^ 2 / 60 + 1 / 48`. -/
theorem variance_combinedNoise_ex1A (f : ℝ) :
    Var[fun p : ℝ × ℝ ↦ p.1 * f + p.2;
      (gammaMeasure 60 60).prod (TauCeti.Probability.uniformMeasure (-(1 / 4 : ℝ)) (1 / 4))] =
      f ^ 2 / 60 + 1 / 48 := by
  rw [variance_combinedNoise_prod (by norm_num) (by norm_num) f]
  norm_num

/-- Combined noise variance for the two-dimensional elastic inversion example (`Gamma(500, 500)`
speckle + `Unif(-1/80, 1/80)` additive noise), equaling `f ^ 2 / 500 + 1 / 19200`. -/
theorem variance_combinedNoise_ex2 (f : ℝ) :
    Var[fun p : ℝ × ℝ ↦ p.1 * f + p.2;
      (gammaMeasure 500 500).prod (TauCeti.Probability.uniformMeasure (-(1 / 80 : ℝ)) (1 / 80))] =
      f ^ 2 / 500 + 1 / 19200 := by
  rw [variance_combinedNoise_prod (by norm_num) (by norm_num) f]
  norm_num

/-- Combined noise variance for the two-dimensional acoustic inversion example
(`Gamma(1000, 1000)` speckle + `Unif(-1/20, 1/20)` additive noise), equaling
`f ^ 2 / 1000 + 1 / 1200`. -/
theorem variance_combinedNoise_ex3 (f : ℝ) :
    Var[fun p : ℝ × ℝ ↦ p.1 * f + p.2;
      (gammaMeasure 1000 1000).prod
        (TauCeti.Probability.uniformMeasure (-(1 / 20 : ℝ)) (1 / 20))] =
      f ^ 2 / 1000 + 1 / 1200 := by
  rw [variance_combinedNoise_prod (by norm_num) (by norm_num) f]
  norm_num

end CombinedMultiplicativeAdditiveNoise

end NoiseModels

end Papers.arxiv_1807_09682
