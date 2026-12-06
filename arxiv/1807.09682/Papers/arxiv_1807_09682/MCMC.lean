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

public import Papers.arxiv_1807_09682.Preprocessing
public import Papers.arxiv_1807_09682.Likelihoods
public import Papers.arxiv_1807_09682.WaveModels
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Measurability
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Metropolis-within-Gibbs MCMC, Conjugate Rate Updates, and Time-Shift Log-Concavity

Formalization of the Metropolis-within-Gibbs MCMC algorithm, exact conjugate Gamma rate update,
symmetric Gaussian random-walk Metropolis-Hastings step, joint posterior stationarity, time-shift
convexity comparison, and Section 5.1.1 instantiation from Motamed and Appelö
(`arXiv:1807.09682v3`):

1. **Gamma–exponential conjugacy**: `gammaRatePosterior`, `gammaRateMarginalFactor`, pointwise
   product identity, `normalizedDensityMeasure` identification, and conditional moments.
2. **Uniform box prior**: `boxUniformPDFReal` on `EuclideanSpace ℝ (Fin m)`, measurability, and
   `boxUniformPrior` probability normalization.
3. **Symmetric Gaussian random-walk proposal**: `gaussianRWProposalDensity`,
   `gaussianRWProposalKernel`, symmetry, `volume`-reversibility, Markov property, and MH
   reduction to `targetRatioAcceptProb`.
4. **Algorithm 1 transition kernel**: `alg1JointLikelihood`, `alg1JointPosterior`,
   `alg1GibbsKernel`, `alg1MhKernel`, and `alg1Kernel := alg1MhKernel ∘ₖ alg1GibbsKernel`, with
   normalization, Markov, reversibility, stationarity, and acceptance-ratio cancellation proofs.
5. **Gaussian ($L^2$) vs Wasserstein ($W^2$) time-shift comparison**: `gaussianL2Likelihood`,
   strict convexity of `shiftedSupportW2Sq`, strict log-concavity of the shifted Wasserstein
   likelihood, and oscillatory/multi-modal `L^2` counterexamples.
6. **Section 5.1.1 instantiation**: `m = 1`, `a = 1`, `b = 0.1`, `α = ![2]`, `β = ![8]`,
   `Σ = 0.005 I₁`, `N = 101`, `N_r = 7`, total trace-sample count `ex1ATotalSamples = 707`,
   misfit measurability, and full kernel stationarity.

## Main declarations

* `gammaRatePosterior`, `wassersteinLikelihood_mul_gammaPDFReal`,
  `normalizedDensityMeasure_wassersteinLikelihood_gammaMeasure`, `integral_id_gammaRatePosterior`,
  `variance_id_gammaRatePosterior`.
* `boxUniformPDFReal`, `boxUniformPrior`, `isProbabilityMeasure_boxUniformPrior`.
* `gaussianRWProposalDensity`, `gaussianRWProposalKernel`,
  `isMarkovKernel_gaussianRWProposalKernel`, `isReversible_gaussianRWProposalKernel`,
  `mhKernel_gaussianRWProposal_eq_acceptRejectKernel`.
* `alg1JointLikelihood`, `alg1JointPosterior`, `isProbabilityMeasure_alg1JointPosterior`,
  `alg1GibbsKernel`, `alg1MhKernel`, `alg1Kernel`, `invariant_alg1GibbsKernel`,
  `isReversible_alg1MhKernel`, `invariant_alg1Kernel`.
* `gaussianL2Likelihood`, `shiftedSupportW2Sq`, `strictConvexOn_shiftedSupportW2Sq`,
  `strictConvexOn_neg_log_wassersteinLikelihood_shift`, `not_convexOn_oscShiftL2`,
  `exists_spurious_localMin_tiltedOscShiftL2`.
* `ex1ATotalSamples`, `ex1ARWCov_posDef`, `isProbabilityMeasure_ex1APosterior`,
  `isMarkovKernel_ex1AKernel`, `invariant_ex1AKernel`, `ex1A_noiseFree_witness`.

## Source correspondence

* `Revised_paper.tex` (`arXiv:1807.09682v3`): Section 4 (lines 446–621, Eq. (6) at lines
  533–536, Eq. (7) at lines 543–546, Algorithm 1 at lines 564–621) and Section 5.1.1 (lines
  702–790).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_1807_09682

/-! ### 1. Exact Gamma–Exponential Conjugate Posterior -/

section GammaExponentialConjugacy

/-- Conjugate Gamma posterior $\mathrm{Gamma}(a + N, b + d_W)$ on the rate parameter $s > 0$. -/
@[expose] def gammaRatePosterior (a b dW : ℝ) (N : ℕ) : Measure ℝ := gammaMeasure (a + N) (b + dW)

/-- Unfolding equation for `gammaRatePosterior`. -/
theorem gammaRatePosterior_def (a b dW : ℝ) (N : ℕ) :
    gammaRatePosterior a b dW N = gammaMeasure (a + N) (b + dW) := rfl

/-- Under `0 < a`, `0 < b`, and `0 ≤ dW`, `gammaRatePosterior a b dW N` is a probability measure. -/
theorem isProbabilityMeasure_gammaRatePosterior {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdW : 0 ≤ dW) (N : ℕ) : IsProbabilityMeasure (gammaRatePosterior a b dW N) :=
  isProbabilityMeasure_gammaMeasure (by positivity) (by linarith)

/-- Exact normalizing factor $(b^a \Gamma(a + N)) / ((b + d_W)^{a + N} \Gamma(a))$ relating
`wassersteinLikelihood N s dW * gammaPDFReal a b s` to `gammaPDFReal (a + N) (b + dW) s`. -/
@[expose] def gammaRateMarginalFactor (a b dW : ℝ) (N : ℕ) : ℝ :=
  (b ^ a * Real.Gamma (a + N)) / ((b + dW) ^ (a + N) * Real.Gamma a)

/-- Unfolding equation for `gammaRateMarginalFactor`. -/
theorem gammaRateMarginalFactor_def (a b dW : ℝ) (N : ℕ) :
    gammaRateMarginalFactor a b dW N =
      (b ^ a * Real.Gamma (a + N)) / ((b + dW) ^ (a + N) * Real.Gamma a) := rfl

/-- Positivity of `gammaRateMarginalFactor` when `0 < a`, `0 < b`, and `0 ≤ dW`. -/
theorem gammaRateMarginalFactor_pos {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW)
    (N : ℕ) : 0 < gammaRateMarginalFactor a b dW N := by
  rw [gammaRateMarginalFactor_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos (Real.rpow_pos_of_pos (by linarith) (a + N)) (Real.Gamma_pos_of_pos ha))

/-- Uniform upper bound on `gammaRateMarginalFactor a b dW N` for `0 ≤ dW`. -/
theorem gammaRateMarginalFactor_le {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW)
    (N : ℕ) : gammaRateMarginalFactor a b dW N ≤ Real.Gamma (a + N) / (b ^ N * Real.Gamma a) := by
  rw [gammaRateMarginalFactor_def]
  have hba : 0 < b ^ a := Real.rpow_pos_of_pos hb a
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGaN : 0 < Real.Gamma (a + N) := Real.Gamma_pos_of_pos (by positivity)
  have hrpow : b ^ (a + N) ≤ (b + dW) ^ (a + N) :=
    Real.rpow_le_rpow hb.le (by linarith) (by positivity)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hrpow hGa.le)).trans_eq ?_
  rw [Real.rpow_add hb, Real.rpow_natCast]; field_simp [hba.ne', (pow_pos hb N).ne', hGa.ne']

/-- **Pointwise Gamma–exponential conjugate density identity** on `(0, ∞)`. -/
theorem wassersteinLikelihood_mul_gammaPDFReal {a b dW s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdW : 0 ≤ dW) (hs : 0 < s) (N : ℕ) :
    wassersteinLikelihood N s dW * gammaPDFReal a b s =
      gammaRateMarginalFactor a b dW N * gammaPDFReal (a + N) (b + dW) s := by
  rw [wassersteinLikelihood_def, gammaRateMarginalFactor_def,
    TauCeti.Probability.gammaPDFReal_of_nonneg hs.le,
    TauCeti.Probability.gammaPDFReal_of_nonneg hs.le]
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGaN : Real.Gamma (a + N) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hbd : (b + dW) ^ (a + N) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) (a + N)).ne'
  have hpow : (s ^ N : ℝ) * s ^ (a - 1) = s ^ (a + N - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]; congr 1; ring
  have hexp : Real.exp (-s * dW) * Real.exp (-(b * s)) = Real.exp (-((b + dW) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (s ^ N * Real.exp (-s * dW)) *
        (b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s)))
      = (b ^ a / Real.Gamma a) * (s ^ (a + N - 1) * Real.exp (-((b + dW) * s))) := by
          rw [← hpow, ← hexp]; ring
    _ = ((b ^ a * Real.Gamma (a + N)) / ((b + dW) ^ (a + N) * Real.Gamma a)) *
          ((b + dW) ^ (a + N) / Real.Gamma (a + N) * s ^ (a + N - 1) *
            Real.exp (-((b + dW) * s))) := by field_simp [hGa, hGaN, hbd]

private lemma measurable_ofReal_wassersteinLikelihood (N : ℕ) (dW : ℝ) :
    Measurable (fun s : ℝ ↦ ENNReal.ofReal (wassersteinLikelihood N s dW)) := by
  rw [show (fun s : ℝ ↦ ENNReal.ofReal (wassersteinLikelihood N s dW)) =
      fun s ↦ ENNReal.ofReal (s ^ N * Real.exp (-s * dW)) from
    funext fun s ↦ by rw [wassersteinLikelihood_def]]
  fun_prop

private lemma ae_ofReal_gammaPDF_mul_wassersteinLikelihood {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdW : 0 ≤ dW) (N : ℕ) :
    (fun s : ℝ ↦ gammaPDF a b s * ENNReal.ofReal (wassersteinLikelihood N s dW)) =ᵐ[volume]
      fun s : ℝ ↦
        ENNReal.ofReal (gammaRateMarginalFactor a b dW N) * gammaPDF (a + N) (b + dW) s := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with s hs
  rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
  · simp [gammaPDF_of_neg hs_neg]
  · rw [gammaPDF, gammaPDF, ← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hb s), mul_comm,
      wassersteinLikelihood_mul_gammaPDFReal ha hb hdW hs_pos N,
      ENNReal.ofReal_mul (gammaRateMarginalFactor_pos ha hb hdW N).le]

/-- **Exact marginal normalizing integral** of `wassersteinLikelihood N s dW` against
`gammaMeasure a b`. -/
theorem lintegral_wassersteinLikelihood_gammaMeasure {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdW : 0 ≤ dW) (N : ℕ) :
    ∫⁻ s, ENNReal.ofReal (wassersteinLikelihood N s dW) ∂gammaMeasure a b =
      ENNReal.ofReal (gammaRateMarginalFactor a b dW N) := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDFReal a b).ennreal_ofReal
      (measurable_ofReal_wassersteinLikelihood N dW)]
  have hconv :
      (fun x ↦ ENNReal.ofReal (gammaPDFReal a b x)) *
        (fun s ↦ ENNReal.ofReal (wassersteinLikelihood N s dW)) =ᵐ[volume]
      fun s ↦ ENNReal.ofReal (gammaRateMarginalFactor a b dW N) *
        gammaPDF (a + N) (b + dW) s := by
    filter_upwards [ae_ofReal_gammaPDF_mul_wassersteinLikelihood ha hb hdW N] with s hs
    simpa only [Pi.mul_apply, gammaPDF] using hs
  rw [lintegral_congr_ae hconv,
    lintegral_const_mul _ (TauCeti.Probability.measurable_gammaPDF (a + N) (b + dW)),
    lintegral_gammaPDF_eq_one (by positivity) (by linarith), mul_one]

/-- **Exact Gamma–exponential conjugacy**: normalizing `gammaMeasure a b` by the Wasserstein
exponential likelihood yields `gammaRatePosterior a b dW N`. -/
theorem normalizedDensityMeasure_wassersteinLikelihood_gammaMeasure {a b dW : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hdW : 0 ≤ dW) (N : ℕ) :
    normalizedDensityMeasure (gammaMeasure a b)
        (fun s ↦ ENNReal.ofReal (wassersteinLikelihood N s dW)) =
      gammaRatePosterior a b dW N := by
  have hc_ne0 : ENNReal.ofReal (gammaRateMarginalFactor a b dW N) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (gammaRateMarginalFactor_pos ha hb hdW N)).ne'
  have hwd :
      (gammaMeasure a b).withDensity (fun s ↦ ENNReal.ofReal (wassersteinLikelihood N s dW)) =
        ENNReal.ofReal (gammaRateMarginalFactor a b dW N) • gammaRatePosterior a b dW N := by
    rw [gammaRatePosterior_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      ← withDensity_mul _ (measurable_gammaPDFReal a b).ennreal_ofReal
        (measurable_ofReal_wassersteinLikelihood N dW),
      withDensity_congr_ae (by
        simpa [gammaPDF, Pi.mul_def] using
          ae_ofReal_gammaPDF_mul_wassersteinLikelihood ha hb hdW N),
      ← withDensity_smul _ (measurable_gammaPDFReal (a + N) (b + dW)).ennreal_ofReal]; rfl
  rw [normalizedDensityMeasure_def, lintegral_wassersteinLikelihood_gammaMeasure ha hb hdW N, hwd,
    smul_smul, ENNReal.inv_mul_cancel hc_ne0 ENNReal.ofReal_ne_top, one_smul]

/-- Conditional expectation under `gammaRatePosterior a b dW N` is `(a + N) / (b + dW)`. -/
theorem integral_id_gammaRatePosterior {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW)
    (N : ℕ) : ∫ s, s ∂gammaRatePosterior a b dW N = (a + N) / (b + dW) :=
  TauCeti.Probability.integral_id_gammaMeasure (by positivity) (by linarith)

/-- Conditional variance under `gammaRatePosterior a b dW N` is `(a + N) / (b + dW) ^ 2`. -/
theorem variance_id_gammaRatePosterior {a b dW : ℝ} (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW)
    (N : ℕ) : Var[id; gammaRatePosterior a b dW N] = (a + N) / (b + dW) ^ 2 :=
  TauCeti.Probability.variance_id_gammaMeasure (by positivity) (by linarith)

/-- Boundary witness for the `gammaMeasure` density convention: at rate `b = 0`, `dW = 0`,
`gammaRatePosterior a 0 0 N` equals the zero measure and is not a probability measure. -/
theorem not_isProbabilityMeasure_gammaRatePosterior_zero_rate {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ¬ IsProbabilityMeasure (gammaRatePosterior a 0 0 N) := by
  intro hprob
  have h0 : gammaRatePosterior a 0 0 N = 0 := by
    rw [gammaRatePosterior_def, add_zero, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      show (fun x : ℝ ↦ ENNReal.ofReal (gammaPDFReal (a + N) 0 x)) = 0 from funext fun x ↦ by
        by_cases hx : 0 ≤ x <;>
          simp [gammaPDFReal, hx, Real.zero_rpow (by positivity : (a + N : ℝ) ≠ 0)],
      withDensity_zero]
  have h1 := hprob.measure_univ; rw [h0] at h1; simp at h1

end GammaExponentialConjugacy

/-! ### 2. Uniform Box Prior Density on `EuclideanSpace ℝ (Fin m)` -/

section BoxUniformPrior

variable {m : ℕ}

/-- Product uniform box prior density on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def boxUniformPDFReal (α β : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ i, if α i < θ i ∧ θ i < β i then (β i - α i)⁻¹ else 0

/-- Unfolding equation for `boxUniformPDFReal`. -/
theorem boxUniformPDFReal_def (α β : Fin m → ℝ) :
    boxUniformPDFReal α β =
      fun θ ↦ ∏ i, if α i < θ i ∧ θ i < β i then (β i - α i)⁻¹ else 0 := rfl

/-- Pointwise evaluation of `boxUniformPDFReal`. -/
@[simp, grind =]
theorem boxUniformPDFReal_apply (α β : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    boxUniformPDFReal α β θ =
      ∏ i, if α i < θ i ∧ θ i < β i then (β i - α i)⁻¹ else 0 := rfl

/-- `boxUniformPDFReal` is nonnegative everywhere. -/
theorem boxUniformPDFReal_nonneg (α β : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ boxUniformPDFReal α β θ := by
  rw [boxUniformPDFReal_apply]; refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs with h <;> [exact inv_nonneg.mpr (sub_pos.mpr (h.1.trans h.2)).le; exact le_rfl]

/-- Inside the open hyperrectangle, `boxUniformPDFReal α β θ = ∏ i, (β i - α i)⁻¹`. -/
theorem boxUniformPDFReal_of_mem {α β : Fin m → ℝ} {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : ∀ i, α i < θ i ∧ θ i < β i) : boxUniformPDFReal α β θ = ∏ i, (β i - α i)⁻¹ :=
  Finset.prod_congr rfl fun i _ ↦ by simp [hθ i]

/-- Outside the open hyperrectangle, `boxUniformPDFReal α β θ = 0`. -/
theorem boxUniformPDFReal_of_notMem {α β : Fin m → ℝ} {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : ∃ i, ¬ (α i < θ i ∧ θ i < β i)) : boxUniformPDFReal α β θ = 0 := by
  obtain ⟨i, hi⟩ := hθ; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `0 < boxUniformPDFReal α β θ` if and only if `θ` lies in the open hyperrectangle. -/
theorem boxUniformPDFReal_pos_iff (α β : Fin m → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    0 < boxUniformPDFReal α β θ ↔ ∀ i, α i < θ i ∧ θ i < β i := ⟨fun hpos i ↦ by
  by_contra hi; linarith [boxUniformPDFReal_of_notMem ⟨i, hi⟩],
  fun hmem ↦ by
    rw [boxUniformPDFReal_of_mem hmem]
    exact Finset.prod_pos fun i _ ↦ inv_pos.mpr (sub_pos.mpr ((hmem i).1.trans (hmem i).2))⟩

/-- Measurability of `boxUniformPDFReal α β` on `EuclideanSpace ℝ (Fin m)`. -/
@[fun_prop]
theorem measurable_boxUniformPDFReal (α β : Fin m → ℝ) : Measurable (boxUniformPDFReal α β) := by
  rw [boxUniformPDFReal_def]; refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hm := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact Measurable.ite ((measurableSet_lt measurable_const hm).inter
    (measurableSet_lt hm measurable_const)) measurable_const measurable_const

/-- Uniform box prior measure on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def boxUniformPrior (α β : Fin m → ℝ) : Measure (EuclideanSpace ℝ (Fin m)) :=
  volume.withDensity (fun θ ↦ ENNReal.ofReal (boxUniformPDFReal α β θ))

/-- Unfolding equation for `boxUniformPrior`. -/
theorem boxUniformPrior_def (α β : Fin m → ℝ) :
    boxUniformPrior α β = volume.withDensity (fun θ ↦ ENNReal.ofReal (boxUniformPDFReal α β θ)) :=
  rfl

/-- Exact Lebesgue normalization of `boxUniformPDFReal α β` whenever `∀ i, α i < β i`. -/
theorem lintegral_boxUniformPDFReal_eq_one {α β : Fin m → ℝ} (hab : ∀ i, α i < β i) :
    ∫⁻ θ : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (boxUniformPDFReal α β θ) ∂volume = 1 := by
  let fac : Fin m → ℝ → ℝ≥0∞ := fun i y ↦
    ENNReal.ofReal (if α i < y ∧ y < β i then (β i - α i)⁻¹ else 0)
  have hfac_meas : ∀ i, Measurable (fac i) := fun i ↦
    (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
      measurable_const measurable_const).ennreal_ofReal
  have hprod_eq : (fun θ : EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal (boxUniformPDFReal α β θ)) =
      fun θ : EuclideanSpace ℝ (Fin m) ↦ ∏ i, fac i (WithLp.ofLp θ i) := by
    ext θ; rw [boxUniformPDFReal_apply, ENNReal.ofReal_prod_of_nonneg]
    intro i _; split_ifs with h
    · exact inv_nonneg.mpr (sub_pos.mpr (h.1.trans h.2)).le
    · exact le_rfl
  have hmeas_prod : Measurable (fun x : Fin m → ℝ ↦ ∏ i, fac i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hfac_meas i).comp (measurable_pi_apply i)
  rw [hprod_eq, ← lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) hmeas_prod
      (PiLp.volume_preserving_ofLp (Fin m)).measurable,
    (PiLp.volume_preserving_ofLp (Fin m)).map_eq, MeasureTheory.volume_pi,
    TauCeti.lintegral_fintype_prod_eq_prod _ hfac_meas]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hba : 0 < β i - α i := sub_pos.mpr (hab i)
  rw [show fac i = (Set.Ioo (α i) (β i)).indicator (fun _ ↦ ENNReal.ofReal ((β i - α i)⁻¹)) from
      funext fun y ↦ by dsimp only [fac]; split_ifs <;> simp_all [Set.mem_Ioo],
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hba.le), inv_mul_cancel₀ hba.ne', ENNReal.ofReal_one]

/-- When `∀ i, α i < β i`, `boxUniformPrior α β` is a probability measure. -/
theorem isProbabilityMeasure_boxUniformPrior {α β : Fin m → ℝ} (hab : ∀ i, α i < β i) :
    IsProbabilityMeasure (boxUniformPrior α β) := ⟨by
  rw [boxUniformPrior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_boxUniformPDFReal_eq_one hab]⟩

/-- Sharpness witness: if some interval is degenerate (`β i ≤ α i`), `boxUniformPrior` is zero. -/
theorem not_isProbabilityMeasure_boxUniformPrior_of_le {α β : Fin m → ℝ}
    (hbad : ∃ i, β i ≤ α i) : ¬ IsProbabilityMeasure (boxUniformPrior α β) := by
  obtain ⟨i, hi⟩ := hbad; intro hprob
  have h0 : boxUniformPDFReal α β = 0 := funext fun θ ↦
    boxUniformPDFReal_of_notMem ⟨i, fun h ↦ absurd (h.1.trans h.2) (not_lt.mpr hi)⟩
  have h1 := hprob.measure_univ
  rw [show boxUniformPrior α β = 0 by rw [boxUniformPrior_def, h0]; simp] at h1; simp at h1

end BoxUniformPrior

/-! ### 3. Symmetric Gaussian Random-Walk Proposal -/

section GaussianRWProposal

variable {m : ℕ}

/-- Real-valued Gaussian random-walk proposal density `Normal(θ, Σ)(θ')`. -/
@[expose] def gaussianRWProposalDensity (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal θ cov θ'

/-- Unfolding equation for `gaussianRWProposalDensity`. -/
theorem gaussianRWProposalDensity_def (cov : Matrix (Fin m) (Fin m) ℝ) :
    gaussianRWProposalDensity cov =
      fun θ θ' ↦ TauCeti.Probability.multivariateGaussianPDFReal θ cov θ' := rfl

/-- Pointwise evaluation of `gaussianRWProposalDensity`. -/
@[simp, grind =]
theorem gaussianRWProposalDensity_apply (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) :
    gaussianRWProposalDensity cov θ θ' =
      TauCeti.Probability.multivariateGaussianPDFReal θ cov θ' := rfl

/-- `gaussianRWProposalDensity` is nonnegative everywhere. -/
theorem gaussianRWProposalDensity_nonneg (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) : 0 ≤ gaussianRWProposalDensity cov θ θ' :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg θ cov θ'

/-- `gaussianRWProposalDensity` is strictly positive whenever `0 < cov.det`. -/
theorem gaussianRWProposalDensity_pos {cov : Matrix (Fin m) (Fin m) ℝ} (hdet : 0 < cov.det)
    (θ θ' : EuclideanSpace ℝ (Fin m)) : 0 < gaussianRWProposalDensity cov θ θ' :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hdet θ θ'

/-- **Unconditional symmetry**: `gaussianRWProposalDensity cov θ θ' =
gaussianRWProposalDensity cov θ' θ`. -/
theorem gaussianRWProposalDensity_symm (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) :
    gaussianRWProposalDensity cov θ θ' = gaussianRWProposalDensity cov θ' θ := by
  rw [gaussianRWProposalDensity_apply, gaussianRWProposalDensity_apply,
    TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [show θ' - θ = -(θ - θ') from by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Joint continuity of `Function.uncurry (gaussianRWProposalDensity cov)`. -/
@[fun_prop]
theorem continuous_uncurry_gaussianRWProposalDensity (cov : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (Function.uncurry (gaussianRWProposalDensity cov)) := by
  rw [show Function.uncurry (gaussianRWProposalDensity cov) = fun p ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin m) : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - p.1, Matrix.toEuclideanCLM (𝕜 := ℝ) cov⁻¹ (p.2 - p.1)⟫ / 2) from by
    ext ⟨θ, θ'⟩; simp only [Function.uncurry_apply_pair, gaussianRWProposalDensity_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def]; rfl]
  fun_prop

/-- Joint measurability of `Function.uncurry (gaussianRWProposalDensity cov)`. -/
@[fun_prop]
theorem measurable_uncurry_gaussianRWProposalDensity (cov : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (Function.uncurry (gaussianRWProposalDensity cov)) :=
  (continuous_uncurry_gaussianRWProposalDensity cov).measurable

/-- `ℝ≥0∞`-valued Gaussian random-walk proposal density. -/
@[expose] def gaussianRWProposalENN (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianRWProposalDensity cov θ θ')

/-- Unfolding equation for `gaussianRWProposalENN`. -/
theorem gaussianRWProposalENN_def (cov : Matrix (Fin m) (Fin m) ℝ) :
    gaussianRWProposalENN cov =
      fun θ θ' ↦ ENNReal.ofReal (gaussianRWProposalDensity cov θ θ') := rfl

/-- Identification with `TauCeti.Probability.multivariateGaussianPDF`. -/
theorem gaussianRWProposalENN_eq_multivariateGaussianPDF (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) :
    gaussianRWProposalENN cov θ θ' = TauCeti.Probability.multivariateGaussianPDF θ cov θ' := by
  rw [gaussianRWProposalENN, gaussianRWProposalDensity_apply,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- Symmetry of `gaussianRWProposalENN`. -/
theorem gaussianRWProposalENN_symm (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) :
    gaussianRWProposalENN cov θ θ' = gaussianRWProposalENN cov θ' θ := by
  simp only [gaussianRWProposalENN, gaussianRWProposalDensity_symm]

/-- Finiteness of `gaussianRWProposalENN` everywhere. -/
theorem gaussianRWProposalENN_ne_top (cov : Matrix (Fin m) (Fin m) ℝ)
    (θ θ' : EuclideanSpace ℝ (Fin m)) : gaussianRWProposalENN cov θ θ' ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Strict positivity of `gaussianRWProposalENN` whenever `0 < cov.det`. -/
theorem gaussianRWProposalENN_pos {cov : Matrix (Fin m) (Fin m) ℝ} (hdet : 0 < cov.det)
    (θ θ' : EuclideanSpace ℝ (Fin m)) : 0 < gaussianRWProposalENN cov θ θ' :=
  ENNReal.ofReal_pos.mpr (gaussianRWProposalDensity_pos hdet θ θ')

/-- Joint measurability of `Function.uncurry (gaussianRWProposalENN cov)`. -/
@[fun_prop]
theorem measurable_uncurry_gaussianRWProposalENN (cov : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (Function.uncurry (gaussianRWProposalENN cov)) :=
  (measurable_uncurry_gaussianRWProposalDensity cov).ennreal_ofReal

/-- Normalization of `gaussianRWProposalENN cov θ` against Lebesgue `volume` when `cov.PosDef`. -/
theorem lintegral_gaussianRWProposalENN_eq_one {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef)
    (θ : EuclideanSpace ℝ (Fin m)) : ∫⁻ θ', gaussianRWProposalENN cov θ θ' ∂volume = 1 := by
  rw [show gaussianRWProposalENN cov θ = TauCeti.Probability.multivariateGaussianPDF θ cov from
      funext (gaussianRWProposalENN_eq_multivariateGaussianPDF cov θ),
    ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hcov θ, measure_univ]

/-- Gaussian random-walk proposal kernel on `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def gaussianRWProposalKernel (cov : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
  proposalDensityKernel volume (gaussianRWProposalENN cov)

/-- Unfolding equation for `gaussianRWProposalKernel`. -/
theorem gaussianRWProposalKernel_def (cov : Matrix (Fin m) (Fin m) ℝ) :
    gaussianRWProposalKernel cov = proposalDensityKernel volume (gaussianRWProposalENN cov) := rfl

/-- `gaussianRWProposalKernel cov` is always an s-finite kernel. -/
@[expose] scoped instance instIsSFiniteKernelGaussianRWProposalKernel
    (cov : Matrix (Fin m) (Fin m) ℝ) :
    IsSFiniteKernel (gaussianRWProposalKernel cov) :=
  isSFiniteKernel_proposalDensityKernel volume (gaussianRWProposalENN_ne_top cov)

/-- Evaluation of `gaussianRWProposalKernel cov` at `θ` when `cov.PosDef` equals
`multivariateGaussian θ cov`. -/
theorem gaussianRWProposalKernel_apply_eq_multivariateGaussian {cov : Matrix (Fin m) (Fin m) ℝ}
    (hcov : cov.PosDef) (θ : EuclideanSpace ℝ (Fin m)) :
    gaussianRWProposalKernel cov θ = multivariateGaussian θ cov := by
  rw [gaussianRWProposalKernel_def,
    proposalDensityKernel_apply volume (measurable_uncurry_gaussianRWProposalENN cov) θ,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hcov θ]
  exact withDensity_congr_ae (ae_of_all _ (gaussianRWProposalENN_eq_multivariateGaussianPDF cov θ))

/-- When `cov.PosDef`, `gaussianRWProposalKernel cov` is a Markov kernel. -/
theorem isMarkovKernel_gaussianRWProposalKernel {cov : Matrix (Fin m) (Fin m) ℝ}
    (hcov : cov.PosDef) : IsMarkovKernel (gaussianRWProposalKernel cov) :=
  isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_gaussianRWProposalENN cov)
    (lintegral_gaussianRWProposalENN_eq_one hcov)

/-- Reversibility of `gaussianRWProposalKernel cov` with respect to Lebesgue `volume`. -/
theorem isReversible_gaussianRWProposalKernel (cov : Matrix (Fin m) (Fin m) ℝ) :
    (gaussianRWProposalKernel cov).IsReversible volume := by
  intro A B _ _
  have hq := measurable_uncurry_gaussianRWProposalENN cov
  have h_eval : ∀ (S T : Set (EuclideanSpace ℝ (Fin m))),
      (∫⁻ θ in S, gaussianRWProposalKernel cov θ T ∂volume) =
        ∫⁻ θ in S, ∫⁻ θ' in T, gaussianRWProposalENN cov θ θ' ∂volume ∂volume := fun S T ↦
    lintegral_congr fun θ ↦ by
      rw [gaussianRWProposalKernel_def, proposalDensityKernel_apply' volume hq θ T]
  rw [h_eval A B, h_eval B A, lintegral_lintegral_swap hq.aemeasurable]
  exact lintegral_congr fun θ ↦ lintegral_congr fun θ' ↦ gaussianRWProposalENN_symm cov θ' θ

/-- Metropolis–Hastings simplification for the symmetric Gaussian random-walk proposal. -/
theorem mhKernel_gaussianRWProposal_eq_acceptRejectKernel (cov : Matrix (Fin m) (Fin m) ℝ)
    {π : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hπ : Measurable π) :
    mhKernel volume π (gaussianRWProposalENN cov) =
      acceptRejectKernel (gaussianRWProposalKernel cov) (targetRatioAcceptProb π) :=
  mhKernel_eq_acceptRejectKernel_of_symm volume hπ (measurable_uncurry_gaussianRWProposalENN cov)
    (gaussianRWProposalENN_symm cov) (gaussianRWProposalENN_ne_top cov)

/-- Detailed balance of the Gaussian RW Metropolis kernel with respect to `volume.withDensity π`. -/
theorem isReversible_mhKernel_gaussianRWProposal {cov : Matrix (Fin m) (Fin m) ℝ}
    (hcov : cov.PosDef) {π : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hπ : Measurable π)
    (hπ_top : ∀ θ, π θ ≠ ⊤) :
    (acceptRejectKernel (gaussianRWProposalKernel cov) (targetRatioAcceptProb π)).IsReversible
      (volume.withDensity π) := by
  have := isMarkovKernel_gaussianRWProposalKernel hcov
  exact isReversible_acceptRejectKernel_withDensity (isReversible_gaussianRWProposalKernel cov)
    hπ hπ_top

/-- Stationarity of `volume.withDensity π` under the symmetric Gaussian RW Metropolis kernel. -/
theorem invariant_mhKernel_gaussianRWProposal {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef)
    {π : EuclideanSpace ℝ (Fin m) → ℝ≥0∞} (hπ : Measurable π) (hπ_top : ∀ θ, π θ ≠ ⊤) :
    (acceptRejectKernel (gaussianRWProposalKernel cov) (targetRatioAcceptProb π)).Invariant
      (volume.withDensity π) := by
  have := isMarkovKernel_gaussianRWProposalKernel hcov
  exact invariant_acceptRejectKernel_withDensity (isReversible_gaussianRWProposalKernel cov)
    hπ hπ_top

end GaussianRWProposal

/-! ### 4. Algorithm 1 Kernel and Joint Posterior Stationarity -/

section Algorithm1

open scoped Papers.arxiv_1807_09682

variable {m : ℕ}

/-- Joint unnormalized likelihood density on `EuclideanSpace ℝ (Fin m) × ℝ` for Algorithm 1. -/
@[expose] def alg1JointLikelihood (M : ℕ) (α β : Fin m → ℝ) (dW : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (boxUniformPDFReal α β p.1 * wassersteinLikelihood M p.2 (dW p.1))

/-- Unfolding equation for `alg1JointLikelihood`. -/
theorem alg1JointLikelihood_def (M : ℕ) (α β : Fin m → ℝ) (dW : EuclideanSpace ℝ (Fin m) → ℝ) :
    alg1JointLikelihood M α β dW =
      fun p ↦ ENNReal.ofReal (boxUniformPDFReal α β p.1 * wassersteinLikelihood M p.2 (dW p.1)) :=
  rfl

/-- Pointwise evaluation of `alg1JointLikelihood`. -/
@[simp, grind =]
theorem alg1JointLikelihood_apply (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    alg1JointLikelihood M α β dW p =
      ENNReal.ofReal (boxUniformPDFReal α β p.1 * wassersteinLikelihood M p.2 (dW p.1)) := rfl

/-- `alg1JointLikelihood` is finite everywhere. -/
theorem alg1JointLikelihood_ne_top (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    alg1JointLikelihood M α β dW p ≠ ⊤ := ENNReal.ofReal_ne_top

/-- Measurability of `alg1JointLikelihood` when `dW` is measurable. -/
@[fun_prop]
theorem measurable_alg1JointLikelihood (M : ℕ) (α β : Fin m → ℝ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW : Measurable dW) :
    Measurable (alg1JointLikelihood M α β dW) := by
  rw [alg1JointLikelihood_def]
  have hw : Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      wassersteinLikelihood M p.2 (dW p.1)) := by
    simp_rw [wassersteinLikelihood_def]
    exact (measurable_snd.pow_const M).mul
      (Real.measurable_exp.comp ((measurable_snd.neg).mul (hdW.comp measurable_fst)))
  exact ((measurable_boxUniformPDFReal α β).comp measurable_fst |>.mul hw).ennreal_ofReal

/-- Joint Bayesian posterior measure on `EuclideanSpace ℝ (Fin m) × ℝ`. -/
@[expose] def alg1JointPosterior (a b : ℝ) (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) : Measure (EuclideanSpace ℝ (Fin m) × ℝ) :=
  normalizedDensityMeasure (volume.prod (gammaMeasure a b)) (alg1JointLikelihood M α β dW)

/-- Unfolding equation for `alg1JointPosterior`. -/
theorem alg1JointPosterior_def (a b : ℝ) (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) :
    alg1JointPosterior a b M α β dW =
      normalizedDensityMeasure (volume.prod (gammaMeasure a b)) (alg1JointLikelihood M α β dW) :=
  rfl

private lemma lintegral_alg1JointLikelihood_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (α β : Fin m → ℝ) {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW_nn : ∀ θ, 0 ≤ dW θ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    (∫⁻ s, alg1JointLikelihood M α β dW (θ, s) ∂gammaMeasure a b) =
      ENNReal.ofReal (boxUniformPDFReal α β θ) *
        ENNReal.ofReal (gammaRateMarginalFactor a b (dW θ) M) := by
  have hconv :
      (fun s : ℝ ↦ alg1JointLikelihood M α β dW (θ, s)) =ᵐ[gammaMeasure a b]
        fun s ↦ ENNReal.ofReal (boxUniformPDFReal α β θ) *
          ENNReal.ofReal (wassersteinLikelihood M s (dW θ)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a b] with s _
    rw [alg1JointLikelihood_apply, ENNReal.ofReal_mul (boxUniformPDFReal_nonneg α β θ)]
  rw [lintegral_congr_ae hconv, lintegral_const_mul _ (measurable_ofReal_wassersteinLikelihood M _),
    lintegral_wassersteinLikelihood_gammaMeasure ha hb (hdW_nn θ) M]

/-- Strictly positive joint normalizing constant for `alg1JointPosterior`. -/
theorem lintegral_alg1JointLikelihood_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    {α β : Fin m → ℝ} (hab : ∀ i, α i < β i) {dW : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    0 < ∫⁻ p, alg1JointLikelihood M α β dW p ∂(volume.prod (gammaMeasure a b)) := by
  rw [lintegral_prod _ (measurable_alg1JointLikelihood M α β hdW_meas).aemeasurable]
  simp_rw [lintegral_alg1JointLikelihood_snd ha hb M α β hdW_nn]
  let f : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun θ ↦
    ENNReal.ofReal (boxUniformPDFReal α β θ) * ENNReal.ofReal (gammaRateMarginalFactor a b (dW θ) M)
  have hf_meas : Measurable f := (measurable_boxUniformPDFReal α β).ennreal_ofReal.mul (by
    simp_rw [gammaRateMarginalFactor_def]
    exact (((measurable_const.mul measurable_const).div
      (((measurable_const.add hdW_meas).pow_const (a + M)).mul measurable_const))).ennreal_ofReal)
  rw [lintegral_pos_iff_support hf_meas]
  let B : Set (EuclideanSpace ℝ (Fin m)) := ⋂ i, {θ | α i < θ i ∧ θ i < β i}
  have hB_open : IsOpen B := isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)
  have hB_ne : B.Nonempty := ⟨WithLp.toLp 2 (fun i ↦ (α i + β i) / 2), by
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i; exact ⟨by linarith [hab i], by linarith [hab i]⟩⟩
  refine lt_of_lt_of_le (hB_open.measure_pos volume hB_ne) (measure_mono fun θ hθ ↦ ?_)
  have hmem : ∀ i, α i < θ i ∧ θ i < β i := by simpa [B] using hθ
  simp only [f, Function.mem_support, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or, not_le]
  exact ⟨(boxUniformPDFReal_pos_iff α β θ).mpr hmem, gammaRateMarginalFactor_pos ha hb (hdW_nn θ) M⟩

/-- Finiteness of the joint normalizing constant for `alg1JointPosterior`. -/
theorem lintegral_alg1JointLikelihood_ne_top {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    {α β : Fin m → ℝ} (hab : ∀ i, α i < β i) {dW : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    ∫⁻ p, alg1JointLikelihood M α β dW p ∂(volume.prod (gammaMeasure a b)) ≠ ⊤ := by
  rw [lintegral_prod _ (measurable_alg1JointLikelihood M α β hdW_meas).aemeasurable]
  simp_rw [lintegral_alg1JointLikelihood_snd ha hb M α β hdW_nn]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun θ ↦ mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (gammaRateMarginalFactor_le ha hb (hdW_nn θ) M)) _)
  rw [lintegral_mul_const _ (measurable_boxUniformPDFReal α β).ennreal_ofReal,
    lintegral_boxUniformPDFReal_eq_one hab, one_mul]; exact ENNReal.ofReal_ne_top

/-- Probability-measure normalization of `alg1JointPosterior a b M α β dW`. -/
theorem isProbabilityMeasure_alg1JointPosterior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    {α β : Fin m → ℝ} (hab : ∀ i, α i < β i) {dW : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    IsProbabilityMeasure (alg1JointPosterior a b M α β dW) :=
  isProbabilityMeasure_normalizedDensityMeasure
    (lintegral_alg1JointLikelihood_pos ha hb M hab hdW_meas hdW_nn)
    (lintegral_alg1JointLikelihood_ne_top ha hb M hab hdW_meas hdW_nn)

/-- Conditional Gamma rate update kernel mapping `(θ, s)` to `gammaMeasure (a + M) (b + dW θ)`. -/
@[expose] def gammaRateKernel (a b : ℝ) (M : ℕ) (dW : EuclideanSpace ℝ (Fin m) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m) × ℝ) ℝ :=
  Kernel.withDensity (Kernel.const _ volume) (fun p x ↦ gammaPDF (a + M) (b + dW p.1) x)

/-- Unfolding equation for `gammaRateKernel`. -/
theorem gammaRateKernel_def (a b : ℝ) (M : ℕ) (dW : EuclideanSpace ℝ (Fin m) → ℝ) :
    gammaRateKernel a b M dW =
      Kernel.withDensity (Kernel.const _ volume) (fun p x ↦ gammaPDF (a + M) (b + dW p.1) x) :=
  rfl

private lemma measurable_uncurry_gammaPDF_param (a b : ℝ) (M : ℕ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW : Measurable dW) :
    Measurable (Function.uncurry fun (p : EuclideanSpace ℝ (Fin m) × ℝ) (x : ℝ) ↦
      gammaPDF (a + M) (b + dW p.1) x) :=
  TauCeti.Probability.measurable_uncurry_gammaPDF.comp ((measurable_const.prodMk
    (measurable_const.add (hdW.comp (measurable_fst.comp measurable_fst)))).prodMk measurable_snd)

/-- Pointwise evaluation of `gammaRateKernel` when `dW` is measurable. -/
@[simp]
theorem gammaRateKernel_apply (a b : ℝ) (M : ℕ) {dW : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdW : Measurable dW) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    gammaRateKernel a b M dW p = gammaMeasure (a + M) (b + dW p.1) := by
  rw [gammaRateKernel_def,
    Kernel.withDensity_apply _ (measurable_uncurry_gammaPDF_param a b M hdW) p,
    Kernel.const_apply, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]; rfl

/-- `gammaRateKernel` is always an s-finite kernel. -/
@[expose] scoped instance instIsSFiniteKernelGammaRateKernel (a b : ℝ) (M : ℕ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) : IsSFiniteKernel (gammaRateKernel a b M dW) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const _ volume) fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Under `0 < a`, `0 < b`, `Measurable dW`, and `∀ θ, 0 ≤ dW θ`, `gammaRateKernel` is Markov. -/
theorem isMarkovKernel_gammaRateKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    IsMarkovKernel (gammaRateKernel a b M dW) := ⟨fun p ↦ by
  rw [gammaRateKernel_apply a b M hdW_meas p]
  exact isProbabilityMeasure_gammaMeasure (by positivity) (by linarith [hdW_nn p.1])⟩

/-- Algorithm 1 Step 2 (Gibbs sampler) transition kernel on `EuclideanSpace ℝ (Fin m) × ℝ`. -/
@[expose] def alg1GibbsKernel (a b : ℝ) (M : ℕ) (dW : EuclideanSpace ℝ (Fin m) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin m) × ℝ) :=
  (Kernel.deterministic Prod.fst measurable_fst) ×ₖ (gammaRateKernel a b M dW)

/-- Unfolding equation for `alg1GibbsKernel`. -/
theorem alg1GibbsKernel_def (a b : ℝ) (M : ℕ) (dW : EuclideanSpace ℝ (Fin m) → ℝ) :
    alg1GibbsKernel a b M dW =
      (Kernel.deterministic Prod.fst measurable_fst) ×ₖ (gammaRateKernel a b M dW) := rfl

/-- Pointwise evaluation of `alg1GibbsKernel` when `dW` is measurable. -/
@[simp, grind =]
theorem alg1GibbsKernel_apply (a b : ℝ) (M : ℕ) {dW : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdW : Measurable dW) (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    alg1GibbsKernel a b M dW p = (Measure.dirac p.1).prod (gammaMeasure (a + M) (b + dW p.1)) := by
  rw [alg1GibbsKernel_def, Kernel.prod_apply, Kernel.deterministic_apply,
    gammaRateKernel_apply a b M hdW p]

/-- Under `0 < a`, `0 < b`, `Measurable dW`, and `∀ θ, 0 ≤ dW θ`, `alg1GibbsKernel` is Markov. -/
theorem isMarkovKernel_alg1GibbsKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    IsMarkovKernel (alg1GibbsKernel a b M dW) := by
  have := isMarkovKernel_gammaRateKernel ha hb M hdW_meas hdW_nn
  rw [alg1GibbsKernel_def]; infer_instance

/-- **Stationarity of `alg1JointPosterior` under `alg1GibbsKernel`**, via conjugacy. -/
theorem invariant_alg1GibbsKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (α β : Fin m → ℝ) {dW : EuclideanSpace ℝ (Fin m) → ℝ}
    (hdW_meas : Measurable dW) (hdW_nn : ∀ θ, 0 ≤ dW θ) :
    (alg1GibbsKernel a b M dW).Invariant (alg1JointPosterior a b M α β dW) := by
  let L := alg1JointLikelihood M α β dW
  let μ₀ : Measure (EuclideanSpace ℝ (Fin m) × ℝ) := volume.prod (gammaMeasure a b)
  have hL_meas : Measurable L := measurable_alg1JointLikelihood M α β hdW_meas
  have h_unnorm : (alg1GibbsKernel a b M dW).Invariant (μ₀.withDensity L) := by
    rw [Kernel.Invariant]; ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_withDensity_eq_lintegral_mul
      μ₀ hL_meas ((alg1GibbsKernel a b M dW).measurable_coe hA), withDensity_apply _ hA,
      ← lintegral_indicator hA,
      lintegral_prod _ (hL_meas.mul ((alg1GibbsKernel a b M dW).measurable_coe hA)).aemeasurable,
      lintegral_prod _ (hL_meas.indicator hA).aemeasurable]
    simp only [Pi.mul_apply]
    refine lintegral_congr fun θ ↦ ?_
    have h_kap : ∀ s : ℝ, alg1GibbsKernel a b M dW (θ, s) A =
        ∫⁻ s', A.indicator 1 (θ, s') ∂gammaMeasure (a + M) (b + dW θ) := fun s ↦ by
      rw [alg1GibbsKernel_apply a b M hdW_meas (θ, s), Measure.dirac_prod,
        Measure.map_apply measurable_prodMk_left hA,
        ← lintegral_indicator_one (measurable_prodMk_left hA)]
      exact lintegral_congr fun s' ↦ by by_cases hs' : (θ, s') ∈ A <;> simp [hs']
    simp_rw [h_kap]
    set gθ : ℝ≥0∞ := ∫⁻ s', A.indicator 1 (θ, s') ∂gammaMeasure (a + M) (b + dW θ)
    rw [show (∫⁻ y : ℝ, L (θ, y) * gθ ∂gammaMeasure a b) =
        (∫⁻ s : ℝ, L (θ, s) ∂gammaMeasure a b) * gθ from
      lintegral_mul_const _ (hL_meas.comp measurable_prodMk_left),
      lintegral_alg1JointLikelihood_snd ha hb M α β hdW_nn θ]
    have hconj : ENNReal.ofReal (gammaRateMarginalFactor a b (dW θ) M) * gθ =
        ∫⁻ s', ENNReal.ofReal (wassersteinLikelihood M s' (dW θ)) *
          A.indicator 1 (θ, s') ∂gammaMeasure a b := by
      have hc_ne0 : ENNReal.ofReal (gammaRateMarginalFactor a b (dW θ) M) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (gammaRateMarginalFactor_pos ha hb (hdW_nn θ) M)).ne'
      have hpost := normalizedDensityMeasure_wassersteinLikelihood_gammaMeasure ha hb (hdW_nn θ) M
      rw [gammaRatePosterior_def] at hpost; dsimp only [gθ]
      rw [← hpost, normalizedDensityMeasure_def,
        lintegral_wassersteinLikelihood_gammaMeasure ha hb (hdW_nn θ) M, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 ENNReal.ofReal_ne_top, one_mul]
      exact lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_wassersteinLikelihood M _)
        ((measurable_const.indicator hA).comp measurable_prodMk_left)
    have hmeas_int : Measurable (fun s' : ℝ ↦
        ENNReal.ofReal (wassersteinLikelihood M s' (dW θ)) * A.indicator 1 (θ, s')) :=
      (measurable_ofReal_wassersteinLikelihood M _).mul
        ((measurable_const.indicator hA).comp measurable_prodMk_left)
    rw [mul_assoc, hconj, ← lintegral_const_mul _ hmeas_int]
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a b] with s' _
    by_cases hsA : (θ, s') ∈ A
    · simp only [Set.indicator_of_mem hsA, Pi.one_apply, mul_one, L, alg1JointLikelihood_apply,
        ENNReal.ofReal_mul (boxUniformPDFReal_nonneg α β θ)]
    · simp [Set.indicator_of_notMem hsA]
  rw [alg1JointPosterior_def, normalizedDensityMeasure_def]
  exact invariant_smul_measure h_unnorm _

/-- Algorithm 1 Step 3 (block-1 symmetric Gaussian random-walk MH update) kernel. -/
@[expose] def alg1MhKernel (M : ℕ) (α β : Fin m → ℝ) (dW : EuclideanSpace ℝ (Fin m) → ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin m) × ℝ) :=
  acceptRejectKernel (blockFirstProposal (gaussianRWProposalKernel cov))
    (targetRatioAcceptProb (alg1JointLikelihood M α β dW))

/-- Unfolding equation for `alg1MhKernel`. -/
theorem alg1MhKernel_def (M : ℕ) (α β : Fin m → ℝ) (dW : EuclideanSpace ℝ (Fin m) → ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) :
    alg1MhKernel M α β dW cov =
      acceptRejectKernel (blockFirstProposal (gaussianRWProposalKernel cov))
        (targetRatioAcceptProb (alg1JointLikelihood M α β dW)) := rfl

/-- When `cov.PosDef` and `dW` is measurable, `alg1MhKernel` is a Markov kernel. -/
theorem isMarkovKernel_alg1MhKernel (M : ℕ) (α β : Fin m → ℝ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW : Measurable dW)
    {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef) :
    IsMarkovKernel (alg1MhKernel M α β dW cov) := by
  have := isMarkovKernel_gaussianRWProposalKernel hcov
  have : IsMarkovKernel (blockFirstProposal (Θ₂ := ℝ) (gaussianRWProposalKernel cov)) :=
    inferInstance
  exact isMarkovKernel_acceptRejectKernel
    (blockFirstProposal (Θ₂ := ℝ) (gaussianRWProposalKernel cov))
    (measurable_uncurry_targetRatioAcceptProb (measurable_alg1JointLikelihood M α β hdW))
    (targetRatioAcceptProb_le_one _)

/-- **Detailed balance of `alg1MhKernel` with respect to `alg1JointPosterior`**. -/
theorem isReversible_alg1MhKernel (a b : ℝ) (M : ℕ) (α β : Fin m → ℝ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW : Measurable dW)
    {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef) :
    (alg1MhKernel M α β dW cov).IsReversible (alg1JointPosterior a b M α β dW) := by
  have := isMarkovKernel_gaussianRWProposalKernel hcov
  have : IsFiniteKernel (blockFirstProposal (Θ₂ := ℝ) (gaussianRWProposalKernel cov)) :=
    inferInstance
  have : SigmaFinite (gammaMeasure a b) := inferInstance
  have hrev_wd := isReversible_acceptRejectKernel_withDensity
    (isReversible_blockFirstProposal (Θ₂ := ℝ) (isReversible_gaussianRWProposalKernel cov)
      (μ₂ := gammaMeasure a b))
    (measurable_alg1JointLikelihood M α β hdW) (alg1JointLikelihood_ne_top M α β dW)
  rw [alg1JointPosterior_def, normalizedDensityMeasure_def]
  exact isReversible_smul_measure hrev_wd _

/-- **Stationarity of `alg1JointPosterior` under `alg1MhKernel`**. -/
theorem invariant_alg1MhKernel (a b : ℝ) (M : ℕ) (α β : Fin m → ℝ)
    {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW : Measurable dW)
    {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef) :
    (alg1MhKernel M α β dW cov).Invariant (alg1JointPosterior a b M α β dW) := by
  have := isMarkovKernel_alg1MhKernel M α β hdW hcov
  exact (isReversible_alg1MhKernel a b M α β hdW hcov).invariant

/-- On `(θ, s) ↦ (θ', s)`, the full MH ratio reduces to `targetRatioAcceptProb`. -/
theorem mhAcceptProb_alg1_eq_targetRatioAcceptProb (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef)
    (θ θ' : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    mhAcceptProb (alg1JointLikelihood M α β dW)
        (fun p p' ↦ gaussianRWProposalENN cov p.1 p'.1) (θ, s) (θ', s) =
      targetRatioAcceptProb (alg1JointLikelihood M α β dW) (θ, s) (θ', s) :=
  mhAcceptProb_eq_targetRatioAcceptProb_of_symm (gaussianRWProposalENN_symm cov θ θ')
    (gaussianRWProposalENN_pos hcov.det_pos θ θ') (gaussianRWProposalENN_ne_top cov θ θ')

private lemma box_prod_pos {α β : Fin m → ℝ} {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : ∀ i, α i < θ i ∧ θ i < β i) : 0 < ∏ i, (β i - α i)⁻¹ :=
  Finset.prod_pos fun i _ ↦ inv_pos.mpr (sub_pos.mpr ((hθ i).1.trans (hθ i).2))

private lemma alg1_real_pos_of_mem_box (M : ℕ) {α β : Fin m → ℝ}
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) {θ : EuclideanSpace ℝ (Fin m)}
    (hθ : ∀ i, α i < θ i ∧ θ i < β i) {s : ℝ} (hs : 0 < s) :
    0 < boxUniformPDFReal α β θ * wassersteinLikelihood M s (dW θ) := by
  rw [boxUniformPDFReal_of_mem hθ, wassersteinLikelihood_def]
  exact mul_pos (box_prod_pos hθ) (mul_pos (pow_pos hs M) (Real.exp_pos _))

/-- Inside the prior box with `0 < s`, both `boxUniformPDFReal` and `s ^ M` cancel. -/
theorem targetRatioAcceptProb_alg1_of_mem_box (M : ℕ) {α β : Fin m → ℝ}
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) {θ θ' : EuclideanSpace ℝ (Fin m)}
    (hθ : ∀ i, α i < θ i ∧ θ i < β i) (hθ' : ∀ i, α i < θ' i ∧ θ' i < β i)
    {s : ℝ} (hs : 0 < s) :
    targetRatioAcceptProb (alg1JointLikelihood M α β dW) (θ, s) (θ', s) =
      ENNReal.ofReal (min 1 (Real.exp (-s * (dW θ' - dW θ)))) := by
  have h1_pos := alg1_real_pos_of_mem_box M dW hθ hs
  have hne : alg1JointLikelihood M α β dW (θ, s) ≠ 0 := by
    rw [alg1JointLikelihood_apply]; exact (ENNReal.ofReal_pos.mpr h1_pos).ne'
  rw [targetRatioAcceptProb_of_ne_zero hne, alg1JointLikelihood_apply, alg1JointLikelihood_apply,
    ← ENNReal.ofReal_div_of_pos h1_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 2
  rw [boxUniformPDFReal_of_mem hθ, boxUniformPDFReal_of_mem hθ', wassersteinLikelihood_def,
    wassersteinLikelihood_def, mul_div_mul_left _ _ (box_prod_pos hθ).ne',
    mul_div_mul_left _ _ (pow_pos hs M).ne', ← Real.exp_sub]; congr 1; ring

/-- When `θ` is in the prior box, `θ'` is outside, and `0 < s`, the acceptance prob is `0`. -/
theorem targetRatioAcceptProb_alg1_of_notMem_box (M : ℕ) {α β : Fin m → ℝ}
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) {θ θ' : EuclideanSpace ℝ (Fin m)}
    (hθ : ∀ i, α i < θ i ∧ θ i < β i) (hθ' : ∃ i, ¬ (α i < θ' i ∧ θ' i < β i))
    {s : ℝ} (hs : 0 < s) :
    targetRatioAcceptProb (alg1JointLikelihood M α β dW) (θ, s) (θ', s) = 0 := by
  have hne : alg1JointLikelihood M α β dW (θ, s) ≠ 0 := by
    rw [alg1JointLikelihood_apply]
    exact (ENNReal.ofReal_pos.mpr (alg1_real_pos_of_mem_box M dW hθ hs)).ne'
  rw [targetRatioAcceptProb_of_ne_zero hne, alg1JointLikelihood_apply,
    boxUniformPDFReal_of_notMem hθ', zero_mul, ENNReal.ofReal_zero, ENNReal.zero_div,
    min_eq_right zero_le]

/-- Auxiliary uniform test equivalence: testing `u ≤ ratio` agrees `uniformMeasure 0 1`-a.e. with
`acceptRejectStep`. -/
theorem ae_acceptRejectStep_alg1_eq (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) (p p' : EuclideanSpace ℝ (Fin m) × ℝ)
    (hp0 : alg1JointLikelihood M α β dW p ≠ 0) :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1,
      (if ENNReal.ofReal u ≤ alg1JointLikelihood M α β dW p' / alg1JointLikelihood M α β dW p
          then p' else p) =
        acceptRejectStep (targetRatioAcceptProb (alg1JointLikelihood M α β dW)) p (p', u) := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
  rw [acceptRejectStep_apply, targetRatioAcceptProb_of_ne_zero hp0]
  have hiff : ENNReal.ofReal u ≤ min 1
      (alg1JointLikelihood M α β dW p' / alg1JointLikelihood M α β dW p) ↔
      ENNReal.ofReal u ≤ alg1JointLikelihood M α β dW p' / alg1JointLikelihood M α β dW p :=
    ⟨fun h ↦ h.trans (min_le_right _ _), fun h ↦ le_min (ENNReal.ofReal_le_one.mpr hu.2) h⟩
  simp only [hiff]

/-- Full Algorithm 1 transition kernel `alg1Kernel := alg1MhKernel ∘ₖ alg1GibbsKernel`. -/
@[expose] def alg1Kernel (a b : ℝ) (M : ℕ) (α β : Fin m → ℝ) (dW : EuclideanSpace ℝ (Fin m) → ℝ)
    (cov : Matrix (Fin m) (Fin m) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin m) × ℝ) :=
  alg1MhKernel M α β dW cov ∘ₖ alg1GibbsKernel a b M dW

/-- Unfolding equation for `alg1Kernel`. -/
theorem alg1Kernel_def (a b : ℝ) (M : ℕ) (α β : Fin m → ℝ)
    (dW : EuclideanSpace ℝ (Fin m) → ℝ) (cov : Matrix (Fin m) (Fin m) ℝ) :
    alg1Kernel a b M α β dW cov = alg1MhKernel M α β dW cov ∘ₖ alg1GibbsKernel a b M dW := rfl

/-- Under `0 < a`, `0 < b`, `Measurable dW`, `∀ θ, 0 ≤ dW θ`, and `cov.PosDef`, `alg1Kernel` is
Markov. -/
theorem isMarkovKernel_alg1Kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (α β : Fin m → ℝ) {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW_meas : Measurable dW)
    (hdW_nn : ∀ θ, 0 ≤ dW θ) {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef) :
    IsMarkovKernel (alg1Kernel a b M α β dW cov) := by
  have := isMarkovKernel_alg1GibbsKernel ha hb M hdW_meas hdW_nn
  have := isMarkovKernel_alg1MhKernel M α β hdW_meas hcov
  rw [alg1Kernel_def]; infer_instance

/-- **Stationarity of `alg1JointPosterior` under one full Algorithm 1 iteration `alg1Kernel`**. -/
theorem invariant_alg1Kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (α β : Fin m → ℝ) {dW : EuclideanSpace ℝ (Fin m) → ℝ} (hdW_meas : Measurable dW)
    (hdW_nn : ∀ θ, 0 ≤ dW θ) {cov : Matrix (Fin m) (Fin m) ℝ} (hcov : cov.PosDef) :
    (alg1Kernel a b M α β dW cov).Invariant (alg1JointPosterior a b M α β dW) := by
  rw [alg1Kernel_def]
  exact (invariant_alg1MhKernel a b M α β hdW_meas hcov).comp
    (invariant_alg1GibbsKernel ha hb M α β hdW_meas hdW_nn)

/-- Density-kernel boundary check for `alg1MhKernel` on `Fin 1`: at `cov = 0`, the Lebesgue
density `gaussianRWProposalENN 0` vanishes (`0 ^ (-1/2) = 0`), so the density-defined kernel
`alg1MhKernel ... 0` is not Markov. -/
theorem not_isMarkovKernel_alg1MhKernel_zero (M : ℕ) (α β : Fin 1 → ℝ)
    (dW : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ¬ IsMarkovKernel (alg1MhKernel M α β dW (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro hm
  have hqe0 : gaussianRWProposalENN (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext θ θ'; simp [gaussianRWProposalENN_def, gaussianRWProposalDensity_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def,
      Real.zero_rpow (by norm_num : -(1 : ℝ) / 2 ≠ 0)]
  have hker0 : gaussianRWProposalKernel (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext θ s _; rw [gaussianRWProposalKernel_def,
      proposalDensityKernel_apply' volume (measurable_uncurry_gaussianRWProposalENN 0) θ s,
      hqe0]; simp
  have hblk0 : blockFirstProposal (Θ₂ := ℝ)
      (gaussianRWProposalKernel (0 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
    rw [blockFirstProposal_def, hker0, Kernel.parallelComp_zero_left]
  have hp0 := (hm.isProbabilityMeasure 0).measure_univ
  have hval : alg1MhKernel M α β dW (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 Set.univ = 0 := by
    by_cases hmeas : Measurable (Function.uncurry
        (targetRatioAcceptProb (alg1JointLikelihood M α β dW)))
    · rw [alg1MhKernel_def, hblk0, acceptRejectKernel_apply _ hmeas 0]
      simp [acceptRejectRejectionProb_apply]
    · rw [alg1MhKernel_def, hblk0, acceptRejectKernel_of_not_measurable _ hmeas]; simp
  rw [hval] at hp0; exact zero_ne_one hp0

end Algorithm1

/-! ### 5. Gaussian ($L^2$) vs Wasserstein ($W^2$) Likelihood on Time-Shifted Signals -/

section TimeShiftComparison

/-- Scalar-misfit precision-parameterized Gaussian $L^2$ likelihood. -/
@[expose] def gaussianL2Likelihood (N : ℕ) (s d2 : ℝ) : ℝ :=
  (s / (2 * Real.pi)) ^ ((N : ℝ) / 2) * Real.exp (-(s / 2) * d2)

/-- Unfolding equation for `gaussianL2Likelihood`. -/
theorem gaussianL2Likelihood_def (N : ℕ) (s d2 : ℝ) :
    gaussianL2Likelihood N s d2 =
      (s / (2 * Real.pi)) ^ ((N : ℝ) / 2) * Real.exp (-(s / 2) * d2) := rfl

/-- Pointwise evaluation of `gaussianL2Likelihood`. -/
@[simp, grind =]
theorem gaussianL2Likelihood_apply (N : ℕ) (s d2 : ℝ) :
    gaussianL2Likelihood N s d2 =
      (s / (2 * Real.pi)) ^ ((N : ℝ) / 2) * Real.exp (-(s / 2) * d2) := rfl

/-- Strict positivity of `gaussianL2Likelihood` when `0 < s`. -/
theorem gaussianL2Likelihood_pos {s : ℝ} (hs : 0 < s) (N : ℕ) (d2 : ℝ) :
    0 < gaussianL2Likelihood N s d2 := by rw [gaussianL2Likelihood_def]; positivity

/-- Nonnegativity of `gaussianL2Likelihood` when `0 ≤ s`. -/
theorem gaussianL2Likelihood_nonneg {s : ℝ} (hs : 0 ≤ s) (N : ℕ) (d2 : ℝ) :
    0 ≤ gaussianL2Likelihood N s d2 := by
  rw [gaussianL2Likelihood_def]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hs (by positivity)) _) (Real.exp_nonneg _)

/-- Equivalence between `gaussianL2Likelihood N (σ ^ (-2 : ℤ)) d2` and the standard-deviation
formula for `0 < σ`. -/
theorem gaussianL2Likelihood_zpow_neg_two {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (d2 : ℝ) :
    gaussianL2Likelihood N (σ ^ (-2 : ℤ)) d2 =
      ((2 * Real.pi) ^ ((N : ℝ) / 2) * σ ^ N)⁻¹ * Real.exp (-(1 / (2 * σ ^ 2)) * d2) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [gaussianL2Likelihood_def, show σ ^ (-2 : ℤ) = (σ ^ 2)⁻¹ by norm_num,
    show ((σ ^ 2)⁻¹ / (2 * Real.pi)) ^ ((N : ℝ) / 2) =
      ((2 * Real.pi) ^ ((N : ℝ) / 2) * σ ^ N)⁻¹ from by
    rw [div_eq_mul_inv, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg σ)) (inv_nonneg.mpr hpi.le),
      Real.inv_rpow (sq_nonneg σ), Real.inv_rpow hpi.le, ← mul_inv, mul_comm,
      show σ ^ (2 : ℕ) = σ ^ (2 : ℝ) from (Real.rpow_two σ).symm,
      ← Real.rpow_mul hσ.le, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast],
    show -((σ ^ 2)⁻¹ / 2) = -(1 / (2 * σ ^ 2)) by ring]

/-- Bridge between `gaussianL2Likelihood` and `gaussianPrecisionLikelihood`. -/
theorem gaussianL2Likelihood_eq_gaussianPrecisionLikelihood {ι : Type*} [Fintype ι]
    (s : ℝ) (f g : ι → ℝ) :
    gaussianL2Likelihood (Fintype.card ι) s (l2SquaredMisfit f g) =
      gaussianPrecisionLikelihood s g f := by
  rw [gaussianL2Likelihood_def, l2SquaredMisfit_def, gaussianPrecisionLikelihood_def]

/-- Negative logarithm of `gaussianL2Likelihood` for `0 < s`. -/
theorem neg_log_gaussianL2Likelihood {s : ℝ} (hs : 0 < s) (N : ℕ) (d2 : ℝ) :
    -Real.log (gaussianL2Likelihood N s d2) =
      (s / 2) * d2 - ((N : ℝ) / 2) * Real.log (s / (2 * Real.pi)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [gaussianL2Likelihood_def,
    Real.log_mul (Real.rpow_pos_of_pos (div_pos hs hpi) _).ne' (Real.exp_ne_zero _),
    Real.log_rpow (div_pos hs hpi), Real.log_exp]; ring

/-- Squared quadratic Wasserstein misfit under time shift `t i ↦ t i - θ` relative to `θ₀`. -/
@[expose] def shiftedSupportW2Sq {ι : Type*} [Fintype ι] (t w : ι → ℝ) (θ₀ θ : ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure (fun i ↦ t i - θ) w)
    (MeasureTheory.finiteProbMeasure (fun i ↦ t i - θ₀) w)).toReal ^ 2

/-- Unfolding equation for `shiftedSupportW2Sq`. -/
theorem shiftedSupportW2Sq_def {ι : Type*} [Fintype ι] (t w : ι → ℝ) (θ₀ θ : ℝ) :
    shiftedSupportW2Sq t w θ₀ θ = (TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure (fun i ↦ t i - θ) w)
      (MeasureTheory.finiteProbMeasure (fun i ↦ t i - θ₀) w)).toReal ^ 2 := rfl

/-- **Exact quadratic shift law**: `shiftedSupportW2Sq t w θ₀ θ = (θ - θ₀) ^ 2`. -/
theorem shiftedSupportW2Sq_eq_sq {ι : Type*} [Fintype ι] (t : ι → ℝ) {w : ι → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (θ₀ θ : ℝ) :
    shiftedSupportW2Sq t w θ₀ θ = (θ - θ₀) ^ 2 := by
  let t' : ι → ℝ := fun i ↦ t i - θ₀
  rw [shiftedSupportW2Sq_def, TauCeti.wassersteinEDist_comm measurable_edist,
    show (fun i ↦ t i - θ) = fun i ↦ t' i + (θ₀ - θ) from funext fun i ↦ by dsimp [t']; ring,
    wassersteinEDist_two_finiteProbMeasure_shift_toReal_sq t' hw (θ₀ - θ)]
  ring

/-- **Global strict convexity of `shiftedSupportW2Sq t w θ₀`** on `ℝ`. -/
theorem strictConvexOn_shiftedSupportW2Sq {ι : Type*} [Fintype ι] (t : ι → ℝ) {w : ι → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (θ₀ : ℝ) :
    StrictConvexOn ℝ Set.univ (shiftedSupportW2Sq t w θ₀) := by
  rw [show shiftedSupportW2Sq t w θ₀ = fun θ : ℝ ↦ (θ - θ₀) ^ 2 from
    funext (shiftedSupportW2Sq_eq_sq t hw θ₀)]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : a * (x - θ₀) ^ 2 + b * (y - θ₀) ^ 2 - (a * x + b * y - θ₀) ^ 2 =
      a * b * (x - y) ^ 2 := by rw [show a = 1 - b by linarith]; ring
  have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  simp only [smul_eq_mul]; linarith

/-- **Strict convexity of the negative log-Wasserstein likelihood under time shift** (`0 < s`). -/
theorem strictConvexOn_neg_log_wassersteinLikelihood_shift {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (N : ℕ) {s : ℝ} (hs : 0 < s) (θ₀ : ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun θ ↦ -Real.log (wassersteinLikelihood N s (shiftedSupportW2Sq t w θ₀ θ))) := by
  rw [show (fun θ ↦ -Real.log (wassersteinLikelihood N s (shiftedSupportW2Sq t w θ₀ θ))) =
      fun θ ↦ s * shiftedSupportW2Sq t w θ₀ θ + (-((N : ℝ) * Real.log s)) from
    funext fun θ ↦ by rw [neg_log_wassersteinLikelihood hs]; ring]
  refine StrictConvexOn.add_const ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩ _
  have hsc := (strictConvexOn_shiftedSupportW2Sq t hw θ₀).2 (Set.mem_univ x) (Set.mem_univ y)
    hxy ha hb hab
  simp only [smul_eq_mul] at hsc ⊢; nlinarith

/-- **Strict log-concavity of the Wasserstein exponential likelihood under time shift**. -/
theorem strictConcaveOn_log_wassersteinLikelihood_shift {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (N : ℕ) {s : ℝ} (hs : 0 < s) (θ₀ : ℝ) :
    StrictConcaveOn ℝ Set.univ
      (fun θ ↦ Real.log (wassersteinLikelihood N s (shiftedSupportW2Sq t w θ₀ θ))) := by
  simpa [Pi.neg_def] using
    StrictConvexOn.neg (strictConvexOn_neg_log_wassersteinLikelihood_shift t hw N hs θ₀)

/-- Unique global maximization at `θ = θ₀` for the time-shifted Wasserstein likelihood. -/
theorem wassersteinLikelihood_shift_lt_self {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (N : ℕ) {s : ℝ} (hs : 0 < s)
    {θ₀ θ : ℝ} (hne : θ ≠ θ₀) :
    wassersteinLikelihood N s (shiftedSupportW2Sq t w θ₀ θ) <
      wassersteinLikelihood N s (shiftedSupportW2Sq t w θ₀ θ₀) := by
  rw [shiftedSupportW2Sq_eq_sq t hw θ₀ θ, shiftedSupportW2Sq_eq_sq t hw θ₀ θ₀, sub_self,
    zero_pow two_ne_zero]
  exact wassersteinLikelihood_strictAnti hs (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

/-- Pure oscillatory `L^2` time-shift misfit on a 4-point grid for `φ(t) = cos(π t)`. -/
@[expose] def oscShiftL2 (θ : ℝ) : ℝ :=
  l2SquaredMisfit (fun k : Fin 4 ↦ Real.cos (Real.pi * ((k : ℝ) - θ)))
    (fun k : Fin 4 ↦ Real.cos (Real.pi * (k : ℝ)))

/-- Closed-form identity `oscShiftL2 θ = 4 * (1 - Real.cos (Real.pi * θ)) ^ 2`. -/
theorem oscShiftL2_eq (θ : ℝ) : oscShiftL2 θ = 4 * (1 - Real.cos (Real.pi * θ)) ^ 2 := by
  have hcast : ((0 : Fin 4) : ℝ) = 0 ∧ ((1 : Fin 4) : ℝ) = 1 ∧
      ((2 : Fin 4) : ℝ) = 2 ∧ ((3 : Fin 4) : ℝ) = 3 := by norm_num
  rw [oscShiftL2, l2SquaredMisfit_def, Fin.sum_univ_four,
    hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]
  have h0 : Real.cos (Real.pi * (0 - θ)) = Real.cos (Real.pi * θ) := by simp [Real.cos_neg]
  have h1 : Real.cos (Real.pi * (1 - θ)) = -Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.cos_pi_sub]
  have h2 : Real.cos (Real.pi * (2 - θ)) = Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (2 - θ) = 2 * Real.pi - Real.pi * θ by ring, Real.cos_two_pi_sub]
  have h3 : Real.cos (Real.pi * (3 - θ)) = -Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (3 - θ) = Real.pi - (Real.pi * θ - 2 * Real.pi) by ring,
      Real.cos_pi_sub, Real.cos_sub_two_pi]
  have hv2 : Real.cos (Real.pi * 2) = 1 := by rw [mul_comm]; exact Real.cos_two_pi
  have hv3 : Real.cos (Real.pi * 3) = -1 := by
    rw [show Real.pi * 3 = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  rw [mul_zero, Real.cos_zero, mul_one, Real.cos_pi, h0, h1, h2, h3, hv2, hv3]; ring

/-- Non-convexity of `oscShiftL2`: `oscShiftL2 0 = 0 = oscShiftL2 2` while `oscShiftL2 1 = 16`. -/
theorem not_convexOn_oscShiftL2 : ¬ ConvexOn ℝ Set.univ oscShiftL2 := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : oscShiftL2 0 = 0 := by simp [oscShiftL2_eq]
  have h1 : oscShiftL2 1 = 16 := by simp [oscShiftL2_eq]; norm_num
  have h2 : oscShiftL2 2 = 0 := by rw [oscShiftL2_eq, mul_comm Real.pi 2, Real.cos_two_pi]; norm_num
  rw [show ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)) = 1 by norm_num, h1, h0, h2] at hineq
  norm_num at hineq

/-- Multiple global maxima of `gaussianL2Likelihood` on `oscShiftL2` at `θ = 0` and `θ = 2`. -/
theorem gaussianL2Likelihood_oscShift_multiModal {s : ℝ} (hs : 0 < s) :
    gaussianL2Likelihood 4 s (oscShiftL2 0) = gaussianL2Likelihood 4 s (oscShiftL2 2) ∧
      ∀ θ ∈ Set.Ioo 0 2,
        gaussianL2Likelihood 4 s (oscShiftL2 θ) < gaussianL2Likelihood 4 s (oscShiftL2 0) := by
  have h0 : oscShiftL2 0 = 0 := by simp [oscShiftL2_eq]
  have h2 : oscShiftL2 2 = 0 := by rw [oscShiftL2_eq, mul_comm Real.pi 2, Real.cos_two_pi]; norm_num
  refine ⟨by rw [h0, h2], fun θ hθ ↦ ?_⟩
  rw [h0, gaussianL2Likelihood_def, gaussianL2Likelihood_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  have hcos_lt : Real.cos (Real.pi * θ) < 1 := by
    rw [← Real.cos_zero]
    rcases le_or_gt (Real.pi * θ) Real.pi with hle | _
    · exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨(mul_pos Real.pi_pos hθ.1).le, hle⟩
        (mul_pos Real.pi_pos hθ.1)
    · have hsub : 0 < 2 * Real.pi - Real.pi * θ ∧ 2 * Real.pi - Real.pi * θ < Real.pi :=
        ⟨by nlinarith [Real.pi_pos, hθ.2], by linarith⟩
      rw [← Real.cos_two_pi_sub (Real.pi * θ)]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hsub.1.le, hsub.2.le⟩ hsub.1
  have hpos : 0 < oscShiftL2 θ := by
    rw [oscShiftL2_eq]; have : 0 < 1 - Real.cos (Real.pi * θ) := sub_pos.mpr hcos_lt; positivity
  nlinarith

/-- Tilted oscillatory `L^2` time-shift misfit on a 2-point grid for `φ(t) = cos(π t) + t / 10`.
-/
@[expose] def tiltedOscShiftL2 (θ : ℝ) : ℝ :=
  l2SquaredMisfit (fun k : Fin 2 ↦ Real.cos (Real.pi * ((k : ℝ) - θ)) + ((k : ℝ) - θ) / 10)
    (fun k : Fin 2 ↦ Real.cos (Real.pi * (k : ℝ)) + (k : ℝ) / 10)

/-- Closed-form identity for `tiltedOscShiftL2`. -/
theorem tiltedOscShiftL2_eq (θ : ℝ) :
    tiltedOscShiftL2 θ = 2 * (1 - Real.cos (Real.pi * θ)) ^ 2 + 2 * (θ / 10) ^ 2 := by
  have hcast : ((0 : Fin 2) : ℝ) = 0 ∧ ((1 : Fin 2) : ℝ) = 1 := by norm_num
  rw [tiltedOscShiftL2, l2SquaredMisfit_def, Fin.sum_univ_two, hcast.1, hcast.2]
  have h0 : Real.cos (Real.pi * (0 - θ)) = Real.cos (Real.pi * θ) := by simp [Real.cos_neg]
  have h1 : Real.cos (Real.pi * (1 - θ)) = -Real.cos (Real.pi * θ) := by
    rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.cos_pi_sub]
  rw [mul_zero, Real.cos_zero, mul_one, Real.cos_pi, h0, h1]; ring

/-- `tiltedOscShiftL2 θ` vanishes uniquely at `θ = 0`. -/
theorem tiltedOscShiftL2_eq_zero_iff (θ : ℝ) : tiltedOscShiftL2 θ = 0 ↔ θ = 0 := by
  rw [tiltedOscShiftL2_eq]; refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have h1 : 0 ≤ 2 * (1 - Real.cos (Real.pi * θ)) ^ 2 := by positivity
  have h2 : 0 ≤ 2 * (θ / 10) ^ 2 := by positivity
  have hsq : (θ / 10) ^ 2 = 0 := by nlinarith
  linarith [sq_eq_zero_iff.mp hsq]

/-- Non-convexity of `tiltedOscShiftL2` on `ℝ`. -/
theorem not_convexOn_tiltedOscShiftL2 : ¬ ConvexOn ℝ Set.univ tiltedOscShiftL2 := by
  intro hconv
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : tiltedOscShiftL2 0 = 0 := (tiltedOscShiftL2_eq_zero_iff 0).mpr rfl
  have h1 : tiltedOscShiftL2 1 = 8 + 2 / 100 := by rw [tiltedOscShiftL2_eq]; simp; norm_num
  have h2 : tiltedOscShiftL2 2 = 8 / 100 := by
    rw [tiltedOscShiftL2_eq, mul_comm Real.pi 2, Real.cos_two_pi]; norm_num
  rw [show ((1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ)) = 1 by norm_num, h1, h0, h2] at hineq
  norm_num at hineq

/-- **Spurious local minimum witness for `L^2` time-shift inversion** in `(3/2, 5/2)`. -/
theorem exists_spurious_localMin_tiltedOscShiftL2 :
    ∃ θ_loc ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2),
      IsLocalMin tiltedOscShiftL2 θ_loc ∧ 0 < tiltedOscShiftL2 θ_loc ∧
      ∀ s : ℝ, 0 < s →
        IsLocalMax (fun θ ↦ gaussianL2Likelihood 2 s (tiltedOscShiftL2 θ)) θ_loc ∧
        gaussianL2Likelihood 2 s (tiltedOscShiftL2 θ_loc) <
          gaussianL2Likelihood 2 s (tiltedOscShiftL2 0) := by
  have hcont : Continuous tiltedOscShiftL2 := by
    rw [show tiltedOscShiftL2 =
        fun θ ↦ 2 * (1 - Real.cos (Real.pi * θ)) ^ 2 + 2 * (θ / 10) ^ 2 from
      funext tiltedOscShiftL2_eq]; fun_prop
  obtain ⟨θ_loc, hθ_mem, hmin⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (3 / 2 : ℝ) (5 / 2))).exists_isMinOn
      ⟨(2 : ℝ), by norm_num, by norm_num⟩ hcont.continuousOn
  have h2_val : tiltedOscShiftL2 2 = 2 / 25 := by
    rw [tiltedOscShiftL2_eq, mul_comm Real.pi 2, Real.cos_two_pi]; norm_num
  have hleft_val : tiltedOscShiftL2 (3 / 2) = 2 + 9 / 200 := by
    rw [tiltedOscShiftL2_eq, show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
  have hright_val : tiltedOscShiftL2 (5 / 2) = 2 + 25 / 200 := by
    rw [tiltedOscShiftL2_eq, show Real.pi * (5 / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi_div_two]; norm_num
  have hle_2 : tiltedOscShiftL2 θ_loc ≤ tiltedOscShiftL2 2 := hmin ⟨by norm_num, by norm_num⟩
  have h_ioo : θ_loc ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2) :=
    ⟨lt_of_le_of_ne hθ_mem.1 (fun h ↦ by rw [← h] at hle_2; linarith),
     lt_of_le_of_ne hθ_mem.2 (fun h ↦ by rw [h] at hle_2; linarith)⟩
  have hloc_min : IsLocalMin tiltedOscShiftL2 θ_loc :=
    hmin.isLocalMin (Icc_mem_nhds h_ioo.1 h_ioo.2)
  have hpos : 0 < tiltedOscShiftL2 θ_loc :=
    lt_of_le_of_ne (by rw [tiltedOscShiftL2_eq]; positivity)
      fun h0 ↦ by linarith [(tiltedOscShiftL2_eq_zero_iff θ_loc).mp h0.symm, h_ioo.1]
  refine ⟨θ_loc, h_ioo, hloc_min, hpos, fun s hs ↦ ⟨?_, ?_⟩⟩
  · refine IsLocalMin.comp_antitone (g := fun d ↦ gaussianL2Likelihood 2 s d) hloc_min ?_
    intro x y hxy; dsimp only; rw [gaussianL2Likelihood_def, gaussianL2Likelihood_def]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
      (Real.rpow_nonneg (div_nonneg hs.le (by positivity)) _)
  · rw [(tiltedOscShiftL2_eq_zero_iff 0).mpr rfl, gaussianL2Likelihood_def,
      gaussianL2Likelihood_def]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (by positivity)

end TimeShiftComparison

/-! ### 6. Concrete Intended-Domain Instantiation (Section 5.1.1) -/

section Example1AInstantiation

/-- Coupling bound between any two weight vectors `u₁, u₂` on a common grid `t : ι → ℝ`. -/
theorem discreteW2Sq_le_sum_abs_sub {ι : Type*} [Fintype ι] (t : ι → ℝ) {u₁ u₂ : ι → ℝ}
    (hu₁ : MeasureTheory.IsWeightVec u₁) (hu₂ : MeasureTheory.IsWeightVec u₂) :
    discreteW2Sq t u₁ u₂ ≤ (∑ i, ∑ j, (t i - t j) ^ 2) * ∑ i, |u₁ i - u₂ i| := by
  classical
  let m : ι → ℝ := fun i ↦ min (u₁ i) (u₂ i)
  let r₁ : ι → ℝ := fun i ↦ u₁ i - m i
  let r₂ : ι → ℝ := fun j ↦ u₂ j - m j
  let Δ : ℝ := ∑ i, r₁ i
  have hm_nn : ∀ i, 0 ≤ m i := fun i ↦ le_min (hu₁.nonneg i) (hu₂.nonneg i)
  have hr₁_nn : ∀ i, 0 ≤ r₁ i := fun i ↦ sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ j, 0 ≤ r₂ j := fun j ↦ sub_nonneg.mpr (min_le_right _ _)
  have hsum_r₂ : ∑ j, r₂ j = Δ := by
    dsimp only [Δ, r₁, r₂]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu₁.sum_eq_one, hu₂.sum_eq_one]
  have hΔ_nn : 0 ≤ Δ := Finset.sum_nonneg fun i _ ↦ hr₁_nn i
  have hΔ_le : Δ ≤ ∑ i, |u₁ i - u₂ i| := Finset.sum_le_sum fun i _ ↦ by
    dsimp only [r₁, m]; rcases le_total (u₁ i) (u₂ i) with h | h
    · rw [min_eq_left h, sub_self]; exact abs_nonneg _
    · rw [min_eq_right h]; exact le_abs_self _
  have hC_nn : 0 ≤ ∑ i, ∑ j, (t i - t j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hr₁_0 : ∀ i, r₁ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hr₁_nn k).mp hΔ0.symm i (Finset.mem_univ i)
    have hr₂_0 : ∀ j, r₂ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hr₂_nn k).mp (hsum_r₂.trans hΔ0.symm) j
        (Finset.mem_univ j)
    rw [show u₁ = u₂ from funext fun i ↦ by rw [sub_eq_zero.mp (hr₁_0 i), sub_eq_zero.mp (hr₂_0 i)],
      discreteW2Sq_self]
    exact mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · let W : ι → ι → ℝ := fun i j ↦ (if i = j then m i else 0) + r₁ i * r₂ j / Δ
    have hW : MeasureTheory.IsDiscreteCoupling u₁ u₂ W := ⟨fun i j ↦ by
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (hr₁_nn i) (hr₂_nn j)) hΔ_pos.le)
      split_ifs <;> [exact hm_nn i; exact le_rfl],
      fun i ↦ by
        simp only [W, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_div, ← Finset.mul_sum, hsum_r₂, mul_div_cancel_right₀ _ hΔ_pos.ne']
        dsimp only [r₁]; ring,
      fun j ↦ by
        simp only [W, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Finset.sum_div, ← Finset.sum_mul, show ∑ i, r₁ i = Δ from rfl,
          mul_div_cancel_left₀ _ hΔ_pos.ne']
        dsimp only [r₂]; ring⟩
    have hW_sum : ∑ i, ∑ j, W i j * (t i - t j) ^ 2 ≤ (∑ i, ∑ j, (t i - t j) ^ 2) * Δ := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp only [W, hij, ↓reduceIte, zero_add]; rw [mul_comm ((t i - t j) ^ 2) Δ]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_le_iff₀ hΔ_pos]
        exact mul_le_mul (Finset.single_le_sum (fun k _ ↦ hr₁_nn k) (Finset.mem_univ i))
          (hsum_r₂ ▸ Finset.single_le_sum (fun k _ ↦ hr₂_nn k) (Finset.mem_univ j))
          (hr₂_nn j) hΔ_pos.le
    exact (discreteW2Sq_le_of_isDiscreteCoupling t hW).trans
      (hW_sum.trans (mul_le_mul_of_nonneg_left hΔ_le hC_nn))

/-- Measurability of `w ↦ discreteW2Sq t w v` on all of `ι → ℝ` whenever `v` is a weight vector.
-/
theorem measurable_discreteW2Sq_of_isWeightVec {ι : Type*} [Fintype ι] (t : ι → ℝ) {v : ι → ℝ}
    (hv : MeasureTheory.IsWeightVec v) : Measurable (fun w : ι → ℝ ↦ discreteW2Sq t w v) := by
  classical
  let P : Set (ι → ℝ) := {w | ∑ i, max (w i) 0 = 1}
  have hP_meas : MeasurableSet P := (isClosed_eq
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).max continuous_const)
    continuous_const).measurableSet
  let C : ℝ := ∑ i, ∑ j, (t i - t j) ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let wPlus : (ι → ℝ) → ι → ℝ := fun w i ↦ max (w i) 0
  have hmeas_eq : ∀ w : ι → ℝ, MeasureTheory.finiteProbMeasure t w =
      MeasureTheory.finiteProbMeasure t (wPlus w) := fun w ↦ by
    rw [MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_or_gt 0 (w i) with hi | hi
    · simp [wPlus, max_eq_left hi]
    · simp [wPlus, max_eq_right hi.le, ENNReal.ofReal_of_nonpos hi.le]
  have hsqrt_cont : ContinuousOn (fun w : ι → ℝ ↦ Real.sqrt (discreteW2Sq t w v)) P := by
    rw [Metric.continuousOn_iff]; intro w₁ hw₁ ε hε
    let K : ℝ := max C 1 * (Fintype.card ι + 1)
    have hK_pos : 0 < K := by positivity
    refine ⟨ε ^ 2 / K, by positivity, fun w₂ hw₂ hdist ↦ ?_⟩
    have hw₁' : MeasureTheory.IsWeightVec (wPlus w₁) := ⟨fun i ↦ le_max_right _ _, hw₁⟩
    have hw₂' : MeasureTheory.IsWeightVec (wPlus w₂) := ⟨fun i ↦ le_max_right _ _, hw₂⟩
    have htri₁ := sqrt_discreteW2Sq_triangle t hw₂' hw₁' hv
    have htri₂ := sqrt_discreteW2Sq_triangle t hw₁' hw₂' hv
    rw [discreteW2Sq_comm t (wPlus w₂) (wPlus w₁)] at htri₁
    have habs_tri : |Real.sqrt (discreteW2Sq t w₂ v) - Real.sqrt (discreteW2Sq t w₁ v)| ≤
        Real.sqrt (discreteW2Sq t (wPlus w₁) (wPlus w₂)) := by
      rw [show discreteW2Sq t w₁ v = discreteW2Sq t (wPlus w₁) v from by
          rw [discreteW2Sq_def, discreteW2Sq_def, hmeas_eq w₁],
        show discreteW2Sq t w₂ v = discreteW2Sq t (wPlus w₂) v from by
          rw [discreteW2Sq_def, discreteW2Sq_def, hmeas_eq w₂], abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hsum_le : ∑ i, |wPlus w₁ i - wPlus w₂ i| ≤ (Fintype.card ι : ℝ) * (ε ^ 2 / K) := by
      calc ∑ i, |wPlus w₁ i - wPlus w₂ i|
          ≤ ∑ i : ι, |w₁ i - w₂ i| := Finset.sum_le_sum fun i _ ↦ abs_max_sub_max_le_abs _ _ _
        _ ≤ ∑ _ : ι, dist w₂ w₁ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_sub_comm, ← Real.norm_eq_abs, dist_eq_norm]
            exact norm_le_pi_norm (w₂ - w₁) i
        _ = (Fintype.card ι : ℝ) * dist w₂ w₁ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card ι : ℝ) * (ε ^ 2 / K) :=
            mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
    have hbound := (discreteW2Sq_le_sum_abs_sub t hw₁' hw₂').trans
      (mul_le_mul_of_nonneg_left hsum_le hC_nn)
    have hlt_eps2 : C * ((Fintype.card ι : ℝ) * (ε ^ 2 / K)) < ε ^ 2 := by
      have hCK : C * (Fintype.card ι : ℝ) < K := by
        dsimp only [K]; nlinarith [le_max_left C 1, le_max_right C 1]
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hK_pos]; nlinarith [sq_pos_of_pos hε]
    rw [Real.dist_eq]
    exact habs_tri.trans_lt ((Real.sqrt_le_sqrt hbound).trans_lt (by rwa [Real.sqrt_lt' hε]))
  have hcont : ContinuousOn (fun w : ι → ℝ ↦ discreteW2Sq t w v) P :=
    (hsqrt_cont.pow 2).congr fun w _ ↦ (Real.sq_sqrt (discreteW2Sq_nonneg t w v)).symm
  have hzero : ∀ w ∉ P, discreteW2Sq t w v = 0 := fun w hw ↦ by
    have hnocoup : ¬ ∃ π, TauCeti.IsCoupling π
        (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t v) := by
      rintro ⟨π, hπ⟩; apply hw
      have hu : MeasureTheory.finiteProbMeasure t w Set.univ =
          MeasureTheory.finiteProbMeasure t v Set.univ := by
        rw [← hπ.fst_eq, ← hπ.snd_eq, Measure.fst_apply MeasurableSet.univ,
          Measure.snd_apply MeasurableSet.univ]
        simp only [Set.preimage_univ]
      rw [(MeasureTheory.isProbabilityMeasure_finiteProbMeasure t hv).measure_univ, hmeas_eq w,
        MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ] at hu
      dsimp only [wPlus] at hu; simp only [Set.indicator_univ, Pi.one_apply, mul_one] at hu
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ le_max_right (w i) 0), ← ENNReal.ofReal_one,
        ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ ↦ le_max_right (w i) 0) zero_le_one]
        at hu; exact hu
    rw [discreteW2Sq_def, TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hnocoup 2,
      ENNReal.toReal_top, zero_pow two_ne_zero]
  rw [show (fun w : ι → ℝ ↦ discreteW2Sq t w v) = P.piecewise (fun w ↦ discreteW2Sq t w v) 0 from
    funext fun w ↦ by by_cases hw : w ∈ P <;> simp [Set.piecewise, hw, hzero]]
  exact hcont.measurable_piecewise continuousOn_const hP_meas

/-- Prior Gamma shape `a = 1` for Section 5.1.1. -/
@[expose] def ex1APriorShape : ℝ := 1
/-- Prior Gamma rate `b = 0.1` for Section 5.1.1. -/
@[expose] def ex1APriorRate : ℝ := 0.1
/-- Uniform prior lower bound `α = ![2]` for Section 5.1.1. -/
@[expose] def ex1APriorLower : Fin 1 → ℝ := ![2]
/-- Uniform prior upper bound `β = ![8]` for Section 5.1.1. -/
@[expose] def ex1APriorUpper : Fin 1 → ℝ := ![8]
/-- Gaussian random-walk proposal covariance `Σ = 0.005 I₁` for Section 5.1.1. -/
@[expose] def ex1ARWCov : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ 0.005
/-- Initial amplitude `θ^(0) = 3` for Section 5.1.1. -/
@[expose] def ex1AInitParam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3]
/-- Initial rate `s^(0) = 70` for Section 5.1.1. -/
@[expose] def ex1AInitRate : ℝ := 70

/-- Trace-by-trace discrete quadratic Wasserstein misfit for Section 5.1.1. -/
@[expose] def ex1AMisfit (c : ℝ) (g : Fin 7 → Fin 101 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  traceByTraceMisfit (discreteW2Sq wave1DTimeGrid)
    (fun r ↦ linearShiftNormalize c (wave1DSimSignal1A (θ 0) r))
    (fun r ↦ linearShiftNormalize c (g r))

/-- Unfolding equation for `ex1AMisfit`. -/
theorem ex1AMisfit_def (c : ℝ) (g : Fin 7 → Fin 101 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    ex1AMisfit c g θ = traceByTraceMisfit (discreteW2Sq wave1DTimeGrid)
      (fun r ↦ linearShiftNormalize c (wave1DSimSignal1A (θ 0) r))
      (fun r ↦ linearShiftNormalize c (g r)) := rfl

/-- Nonnegativity of `ex1AMisfit`. -/
theorem ex1AMisfit_nonneg (c : ℝ) (g : Fin 7 → Fin 101 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ ex1AMisfit c g θ := traceByTraceMisfit_nonneg fun _ ↦ discreteW2Sq_nonneg _ _ _

/-- Positive definiteness of `ex1ARWCov`. -/
theorem ex1ARWCov_posDef : ex1ARWCov.PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- Verification that `(θ^(0), s^(0)) = (3, 70)` lies inside the prior support. -/
theorem ex1AInit_mem_prior :
    (ex1AInitParam 0 ∈ Set.Ioo (ex1APriorLower 0) (ex1APriorUpper 0)) ∧ 0 < ex1AInitRate := by
  change (3 : ℝ) ∈ Set.Ioo 2 8 ∧ (0 : ℝ) < 70; norm_num

private lemma wave1DSimSignal1A_eq_mul (a : ℝ) (r : Fin 7) (k : Fin 101) :
    wave1DSimSignal1A a r k =
      (1 / 2 : ℝ) * (a * (Real.exp (-100 * (wave1DReceiver r - wave1DTimeGrid k - 0.5) ^ 2) +
        Real.exp (-100 * (wave1DReceiver r - wave1DTimeGrid k) ^ 2) +
        Real.exp (-100 * (wave1DReceiver r - wave1DTimeGrid k + 0.5) ^ 2))) +
      (1 / 2 : ℝ) * (a * (Real.exp (-100 * (wave1DReceiver r + wave1DTimeGrid k - 0.5) ^ 2) +
        Real.exp (-100 * (wave1DReceiver r + wave1DTimeGrid k) ^ 2) +
        Real.exp (-100 * (wave1DReceiver r + wave1DTimeGrid k + 0.5) ^ 2))) := by
  change wave1DSolution 0 a (wave1DTimeGrid k) (wave1DReceiver r) = _
  rw [wave1DSolution_eq, waveInitialPulse_def, waveInitialPulse_def]; ring_nf

/-- Measurability of `ex1AMisfit c g` whenever `∀ r k, 0 < g r k + c`. -/
@[fun_prop]
theorem measurable_ex1AMisfit (c : ℝ) {g : Fin 7 → Fin 101 → ℝ} (hg : ∀ r k, 0 < g r k + c) :
    Measurable (ex1AMisfit c g) := by
  rw [show ex1AMisfit c g = fun θ ↦ ∑ r : Fin 7,
      discreteW2Sq wave1DTimeGrid (linearShiftNormalize c (wave1DSimSignal1A (θ 0) r))
        (linearShiftNormalize c (g r)) from
    funext fun θ ↦ by rw [ex1AMisfit_def, traceByTraceMisfit_def]]
  refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
  refine (measurable_discreteW2Sq_of_isWeightVec wave1DTimeGrid
    (isWeightVec_linearShiftNormalize c (g r) (hg r))).comp ?_
  rw [measurable_pi_iff]; intro k; simp_rw [linearShiftNormalize_apply, wave1DSimSignal1A_eq_mul]
  have hproj : Measurable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  have hterm : ∀ j : Fin 101, Measurable (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (θ 0 *
        (Real.exp (-100 * (wave1DReceiver r - wave1DTimeGrid j - 0.5) ^ 2) +
          Real.exp (-100 * (wave1DReceiver r - wave1DTimeGrid j) ^ 2) +
          Real.exp (-100 * (wave1DReceiver r - wave1DTimeGrid j + 0.5) ^ 2))) +
      (1 / 2 : ℝ) * (θ 0 *
        (Real.exp (-100 * (wave1DReceiver r + wave1DTimeGrid j - 0.5) ^ 2) +
          Real.exp (-100 * (wave1DReceiver r + wave1DTimeGrid j) ^ 2) +
          Real.exp (-100 * (wave1DReceiver r + wave1DTimeGrid j + 0.5) ^ 2))) + c) :=
    fun j ↦ ((measurable_const.mul (hproj.mul measurable_const)).add
      (measurable_const.mul (hproj.mul measurable_const))).add measurable_const
  exact (hterm k).div (Finset.measurable_sum Finset.univ fun j _ ↦ hterm j)

/-- Total scalar trace-sample count `N_r * N = 7 * 101 = 707` for Section 5.1.1
(using the multi-receiver product-likelihood exponent `N_r * N` rather than single-trace `N = 101`;
see `README.md ## Formalization Notes` item 2). -/
@[expose] def ex1ATotalSamples : ℕ := wave1DNumReceivers * wave1DNumTimeSteps

/-- Numerical identity `ex1ATotalSamples = 707`. -/
theorem ex1ATotalSamples_eq : ex1ATotalSamples = 707 := rfl

/-- Probability-measure normalization of the concrete Section 5.1.1 joint posterior. -/
theorem isProbabilityMeasure_ex1APosterior (c : ℝ) {g : Fin 7 → Fin 101 → ℝ}
    (hg : ∀ r k, 0 < g r k + c) :
    IsProbabilityMeasure (alg1JointPosterior ex1APriorShape ex1APriorRate ex1ATotalSamples
        ex1APriorLower ex1APriorUpper (ex1AMisfit c g)) :=
  isProbabilityMeasure_alg1JointPosterior (by norm_num [ex1APriorShape])
    (by norm_num [ex1APriorRate]) ex1ATotalSamples
    (fun i ↦ by fin_cases i; norm_num [ex1APriorLower, ex1APriorUpper])
    (measurable_ex1AMisfit c hg) (ex1AMisfit_nonneg c g)

/-- Markov property of the concrete Section 5.1.1 Algorithm 1 kernel. -/
theorem isMarkovKernel_ex1AKernel (c : ℝ) {g : Fin 7 → Fin 101 → ℝ} (hg : ∀ r k, 0 < g r k + c) :
    IsMarkovKernel (alg1Kernel ex1APriorShape ex1APriorRate ex1ATotalSamples
        ex1APriorLower ex1APriorUpper (ex1AMisfit c g) ex1ARWCov) :=
  isMarkovKernel_alg1Kernel (by norm_num [ex1APriorShape]) (by norm_num [ex1APriorRate])
    ex1ATotalSamples ex1APriorLower ex1APriorUpper (measurable_ex1AMisfit c hg)
    (ex1AMisfit_nonneg c g) ex1ARWCov_posDef

/-- Joint posterior stationarity of the concrete Section 5.1.1 Algorithm 1 kernel. -/
theorem invariant_ex1AKernel (c : ℝ) {g : Fin 7 → Fin 101 → ℝ} (hg : ∀ r k, 0 < g r k + c) :
    (alg1Kernel ex1APriorShape ex1APriorRate ex1ATotalSamples
        ex1APriorLower ex1APriorUpper (ex1AMisfit c g) ex1ARWCov).Invariant
      (alg1JointPosterior ex1APriorShape ex1APriorRate ex1ATotalSamples
        ex1APriorLower ex1APriorUpper (ex1AMisfit c g)) :=
  invariant_alg1Kernel (by norm_num [ex1APriorShape]) (by norm_num [ex1APriorRate])
    ex1ATotalSamples ex1APriorLower ex1APriorUpper (measurable_ex1AMisfit c hg)
    (ex1AMisfit_nonneg c g) ex1ARWCov_posDef

/-- Concrete noise-free Section 5.1.1 observation array at `θ* = 5`. -/
@[expose]
def ex1ANoiseFreeData : Fin 7 → Fin 101 → ℝ := fun r k ↦ wave1DSimSignal1A wave1DTrueParam1A r k

private lemma wave1DTrueParam1A_eq : wave1DTrueParam1A = 5 := rfl

/-- Positivity of `ex1ANoiseFreeData + 1` everywhere (valid shift `c = 1`). -/
theorem ex1ANoiseFreeData_shift_pos (r : Fin 7) (k : Fin 101) : 0 < ex1ANoiseFreeData r k + 1 := by
  have hp := wave1DSimSignal1A_pos (a := wave1DTrueParam1A) (by rw [wave1DTrueParam1A_eq]; norm_num)
    r k
  change 0 < wave1DSimSignal1A wave1DTrueParam1A r k + 1; linarith

/-- At the true parameter `θ* = 5`, the noise-free Section 5.1.1 misfit vanishes. -/
theorem ex1AMisfit_noiseFree_trueParam :
    ex1AMisfit 1 ex1ANoiseFreeData (WithLp.toLp 2 ![wave1DTrueParam1A]) = 0 := by
  rw [ex1AMisfit_def, traceByTraceMisfit_def]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  have h0 : (WithLp.toLp 2 ![wave1DTrueParam1A] : EuclideanSpace ℝ (Fin 1)) 0 =
      wave1DTrueParam1A := rfl
  rw [h0]; exact discreteW2Sq_self _ _

/-- **Concrete Section 5.1.1 intended-domain witness**. -/
theorem ex1A_noiseFree_witness :
    ex1ARWCov.PosDef ∧
      IsProbabilityMeasure (alg1JointPosterior ex1APriorShape ex1APriorRate ex1ATotalSamples
          ex1APriorLower ex1APriorUpper (ex1AMisfit 1 ex1ANoiseFreeData)) ∧
      IsMarkovKernel (alg1Kernel ex1APriorShape ex1APriorRate ex1ATotalSamples
          ex1APriorLower ex1APriorUpper (ex1AMisfit 1 ex1ANoiseFreeData) ex1ARWCov) ∧
      (alg1Kernel ex1APriorShape ex1APriorRate ex1ATotalSamples
          ex1APriorLower ex1APriorUpper (ex1AMisfit 1 ex1ANoiseFreeData) ex1ARWCov).Invariant
        (alg1JointPosterior ex1APriorShape ex1APriorRate ex1ATotalSamples
          ex1APriorLower ex1APriorUpper (ex1AMisfit 1 ex1ANoiseFreeData)) ∧
      ex1AMisfit 1 ex1ANoiseFreeData (WithLp.toLp 2 ![wave1DTrueParam1A]) = 0 ∧
      ∫ s, s ∂gammaRatePosterior ex1APriorShape ex1APriorRate 0 ex1ATotalSamples = 7080 := by
  refine ⟨ex1ARWCov_posDef, isProbabilityMeasure_ex1APosterior 1 ex1ANoiseFreeData_shift_pos,
    isMarkovKernel_ex1AKernel 1 ex1ANoiseFreeData_shift_pos,
    invariant_ex1AKernel 1 ex1ANoiseFreeData_shift_pos, ex1AMisfit_noiseFree_trueParam, ?_⟩
  rw [integral_id_gammaRatePosterior (by norm_num [ex1APriorShape])
    (by norm_num [ex1APriorRate]) le_rfl ex1ATotalSamples,
    ex1APriorShape, ex1APriorRate, ex1ATotalSamples_eq]; norm_num

end Example1AInstantiation

end Papers.arxiv_1807_09682
