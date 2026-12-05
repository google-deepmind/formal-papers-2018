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

public import Papers.arxiv_1807_09682.Likelihoods
public import Papers.arxiv_1807_09682.WaveModels
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Statement Discrepancies and Adjusted Formulations for `arXiv:1807.09682v3`

Formal counterexamples on canonical measure spaces and adjusted formulations for the two statement
discrepancies in Motamed and Appelö (`arXiv:1807.09682v3`, `Revised_paper.tex`):

1. **Gamma speckle noise rate vs. scale parameterization (Section 2.2, lines 258–264)**:
   under the paper's explicit shape–rate convention `Gamma(a, b)` with shape `a > 0` and rate
   `b > 0`, `Gamma(s, 1 / s)` has expectation `s ^ 2` and variance `s ^ 3` rather than mean `1`
   and variance `1 / s` (in Section 5.1.1 with `s = 60`, mean `3600 ≠ 1` and variance
   `216000 ≠ 1 / 60`). The adjusted formulation used in Sections 5.1–5.3 is `Gamma(s, s)`.
2. **Multi-receiver likelihood normalization exponent (Sections 5.1–5.3, lines 768–770, 794–796,
   895–897, 922–924, 1159–1161, 1318–1319)**: using the single-trace length `N` instead of the
   total sample count `N_r * N` yields a Gaussian likelihood whose product-Lebesgue integral on
   `Fin N_r → Fin N → ℝ` equals `(2π / s) ^ (((N_r - 1) * N) / 2)` (so `≠ 1` whenever `1 < N_r`,
   `0 < N`, and `s ≠ 2π`, including Section 5.1.2 with `N_r = 7`, `N = 101`, `s = 100`), and shifts
   the conjugate Gamma posterior shape on `s` from `a + N_r * N` to `a + N`.

## Main declarations

* `Papers.arxiv_1807_09682.integral_id_gammaMeasure_inv`,
  `Papers.arxiv_1807_09682.variance_id_gammaMeasure_inv`,
  `Papers.arxiv_1807_09682.gammaMeasure_inv_mean_ne_one`,
  `Papers.arxiv_1807_09682.gammaMeasure_inv_variance_ne_inv`,
  `Papers.arxiv_1807_09682.erratum1_counterexample_ex1A`,
  `Papers.arxiv_1807_09682.erratum1_repair`.
* `Papers.arxiv_1807_09682.paperMultiReceiverGaussianLikelihood`,
  `Papers.arxiv_1807_09682.repairedMultiReceiverGaussianLikelihood`,
  `Papers.arxiv_1807_09682.lintegral_paper_multiReceiverGaussianLikelihood`,
  `Papers.arxiv_1807_09682.paper_multiReceiverGaussianLikelihood_lintegral_ne_one`,
  `Papers.arxiv_1807_09682.erratum2_counterexample_ex1B`,
  `Papers.arxiv_1807_09682.erratum2_repair_multiReceiverGaussianLikelihood`.
* `Papers.arxiv_1807_09682.normalizedDensityMeasure_gammaMeasure_wassersteinLikelihood`,
  `Papers.arxiv_1807_09682.weightedGibbsPosterior_gammaMeasure_wassersteinLikelihood`,
  `Papers.arxiv_1807_09682.erratum2_wasserstein_conjugate_exponent_repair`.

## Source correspondence

* `Revised_paper.tex` (`arXiv:1807.09682v3`):
  * Section 2.2 (lines 258–264): `Gamma(s, 1 / s)` speckle noise specification vs. shape–rate
    convention.
  * Sections 5.1.1–5.1.2 (lines 768–770, 794–796, 895–897, 922–924), Section 5.2
    (lines 1159–1161), Section 5.3 (lines 1318–1319): multi-receiver likelihoods with exponent
    `N` in place of `N_r * N` (and `2 * N_r * N`, `N_s * N_r * N`).

## Formalization notes

See `README.md` (`## Formalization Notes`) for full narrative discussion.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1807_09682

/-! ### 1. Erratum 1: Gamma speckle noise rate vs. scale parameterization -/

section Erratum1GammaSpeckle

/-- Under the shape–rate parameterization `gammaMeasure a r` (`a > 0` shape, `r > 0` rate),
`gammaMeasure s (1 / s)` has expectation `s ^ 2` for every `0 < s`. -/
theorem integral_id_gammaMeasure_inv {s : ℝ} (hs : 0 < s) :
    ∫ x, x ∂gammaMeasure s (1 / s) = s ^ 2 := by
  rw [TauCeti.Probability.integral_id_gammaMeasure hs (one_div_pos.mpr hs)]
  field_simp [hs.ne']

/-- Under the shape–rate parameterization `gammaMeasure a r`, `gammaMeasure s (1 / s)` has
variance `s ^ 3` for every `0 < s`. -/
theorem variance_id_gammaMeasure_inv {s : ℝ} (hs : 0 < s) :
    Var[id; gammaMeasure s (1 / s)] = s ^ 3 := by
  rw [TauCeti.Probability.variance_id_gammaMeasure hs (one_div_pos.mpr hs)]
  field_simp [hs.ne']

/-- For `0 < s` with `s ≠ 1`, `gammaMeasure s (1 / s)` does not have unit mean. -/
theorem gammaMeasure_inv_mean_ne_one {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    ∫ x, x ∂gammaMeasure s (1 / s) ≠ 1 := by
  rw [integral_id_gammaMeasure_inv hs]
  intro hsq
  have hfac : (s - 1) * (s + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact hs1 (sub_eq_zero.mp h)
  · linarith

/-- For `0 < s` with `s ≠ 1`, `gammaMeasure s (1 / s)` does not have variance `1 / s`. -/
theorem gammaMeasure_inv_variance_ne_inv {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    Var[id; gammaMeasure s (1 / s)] ≠ 1 / s := by
  rw [variance_id_gammaMeasure_inv hs]
  intro hvar
  have hs4 : s ^ 4 = 1 := by
    have := congrArg (· * s) hvar
    rw [one_div_mul_cancel hs.ne', ← pow_succ] at this
    exact this
  have hfac : (s - 1) * (s + 1) * (s ^ 2 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h12 | hpos
  · rcases mul_eq_zero.mp h12 with h | h
    · exact hs1 (sub_eq_zero.mp h)
    · linarith
  · nlinarith [sq_nonneg s]

/-- Concrete speckle-noise counterexample at `s = 60`: `gammaMeasure 60 (1 / 60)` has mean
`3600 ≠ 1` and variance `216000 ≠ 1 / 60`. -/
theorem erratum1_counterexample_ex1A :
    ∫ x, x ∂gammaMeasure 60 (1 / 60) = 3600 ∧
      ∫ x, x ∂gammaMeasure 60 (1 / 60) ≠ 1 ∧
      Var[id; gammaMeasure 60 (1 / 60)] = 216000 ∧
      Var[id; gammaMeasure 60 (1 / 60)] ≠ 1 / 60 := by
  have hm : ∫ x, x ∂gammaMeasure 60 (1 / 60) = 3600 := by
    rw [integral_id_gammaMeasure_inv (by norm_num)]
    norm_num
  have hv : Var[id; gammaMeasure 60 (1 / 60)] = 216000 := by
    rw [variance_id_gammaMeasure_inv (by norm_num)]
    norm_num
  refine ⟨hm, ?_, hv, ?_⟩
  · rw [hm]; norm_num
  · rw [hv]; norm_num

/-- Concrete speckle-noise counterexample at `s = 500`: `gammaMeasure 500 (1 / 500)` has mean
`250000 ≠ 1` and variance `125000000 ≠ 1 / 500`. -/
theorem erratum1_counterexample_ex2 :
    ∫ x, x ∂gammaMeasure 500 (1 / 500) = 250000 ∧
      ∫ x, x ∂gammaMeasure 500 (1 / 500) ≠ 1 ∧
      Var[id; gammaMeasure 500 (1 / 500)] = 125000000 ∧
      Var[id; gammaMeasure 500 (1 / 500)] ≠ 1 / 500 := by
  have hm : ∫ x, x ∂gammaMeasure 500 (1 / 500) = 250000 := by
    rw [integral_id_gammaMeasure_inv (by norm_num)]
    norm_num
  have hv : Var[id; gammaMeasure 500 (1 / 500)] = 125000000 := by
    rw [variance_id_gammaMeasure_inv (by norm_num)]
    norm_num
  refine ⟨hm, ?_, hv, ?_⟩
  · rw [hm]; norm_num
  · rw [hv]; norm_num

/-- Concrete speckle-noise counterexample at `s = 1000`: `gammaMeasure 1000 (1 / 1000)` has mean
`1000000 ≠ 1` and variance `1000000000 ≠ 1 / 1000`. -/
theorem erratum1_counterexample_ex3 :
    ∫ x, x ∂gammaMeasure 1000 (1 / 1000) = 1000000 ∧
      ∫ x, x ∂gammaMeasure 1000 (1 / 1000) ≠ 1 ∧
      Var[id; gammaMeasure 1000 (1 / 1000)] = 1000000000 ∧
      Var[id; gammaMeasure 1000 (1 / 1000)] ≠ 1 / 1000 := by
  have hm : ∫ x, x ∂gammaMeasure 1000 (1 / 1000) = 1000000 := by
    rw [integral_id_gammaMeasure_inv (by norm_num)]
    norm_num
  have hv : Var[id; gammaMeasure 1000 (1 / 1000)] = 1000000000 := by
    rw [variance_id_gammaMeasure_inv (by norm_num)]
    norm_num
  refine ⟨hm, ?_, hv, ?_⟩
  · rw [hm]; norm_num
  · rw [hv]; norm_num

/-- Sharp repair for the Gamma speckle noise distribution: replacing rate `1 / s` with rate `s`
(`gammaMeasure s s`) yields exact mean `1` and variance `1 / s` for all `0 < s`. -/
theorem erratum1_repair {s : ℝ} (hs : 0 < s) :
    ∫ x, x ∂gammaMeasure s s = 1 ∧ Var[id; gammaMeasure s s] = 1 / s :=
  ⟨integral_id_gammaMeasure_self hs, variance_id_gammaMeasure_self hs⟩

end Erratum1GammaSpeckle

/-! ### 2. Erratum 2A: Multi-receiver Gaussian likelihood normalization -/

section Erratum2GaussianLikelihood

section Defs

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

/-- Multi-receiver Gaussian likelihood with single-signal time-step normalization exponent `|ι|`:
`(s / (2π)) ^ (|ι| / 2) * exp (-(s / 2) * multiReceiverL2Dist f g)`. -/
@[expose] noncomputable def paperMultiReceiverGaussianLikelihood (s : ℝ) (f g : ρ → ι → ℝ) : ℝ :=
  (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) *
    Real.exp (-(s / 2) * multiReceiverL2Dist f g)

/-- Unfolding equation for `paperMultiReceiverGaussianLikelihood`. -/
theorem paperMultiReceiverGaussianLikelihood_def (s : ℝ) (f g : ρ → ι → ℝ) :
    paperMultiReceiverGaussianLikelihood s f g =
      (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(s / 2) * multiReceiverL2Dist f g) := by rfl

/-- Pointwise evaluation of `paperMultiReceiverGaussianLikelihood`. -/
@[simp, grind =]
theorem paperMultiReceiverGaussianLikelihood_apply (s : ℝ) (f g : ρ → ι → ℝ) :
    paperMultiReceiverGaussianLikelihood s f g =
      (s / (2 * Real.pi)) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.exp (-(s / 2) * multiReceiverL2Dist f g) := by rfl

/-- Nonnegativity of `paperMultiReceiverGaussianLikelihood` when `0 ≤ s`. -/
theorem paperMultiReceiverGaussianLikelihood_nonneg {s : ℝ} (hs : 0 ≤ s) (f g : ρ → ι → ℝ) :
    0 ≤ paperMultiReceiverGaussianLikelihood s f g := by
  rw [paperMultiReceiverGaussianLikelihood_def]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hs (by positivity)) _) (Real.exp_nonneg _)

/-- Strict positivity of `paperMultiReceiverGaussianLikelihood` when `0 < s`. -/
theorem paperMultiReceiverGaussianLikelihood_pos {s : ℝ} (hs : 0 < s) (f g : ρ → ι → ℝ) :
    0 < paperMultiReceiverGaussianLikelihood s f g := by
  rw [paperMultiReceiverGaussianLikelihood_def]
  positivity

/-- Repaired multi-receiver Gaussian likelihood with total sample-count exponent `|ρ| * |ι|`:
`(s / (2π)) ^ ((|ρ| * |ι|) / 2) * exp (-(s / 2) * multiReceiverL2Dist f g)`. -/
@[expose] noncomputable def repairedMultiReceiverGaussianLikelihood (s : ℝ) (f g : ρ → ι → ℝ) : ℝ :=
  (s / (2 * Real.pi)) ^ (((Fintype.card ρ * Fintype.card ι : ℕ) : ℝ) / 2) *
    Real.exp (-(s / 2) * multiReceiverL2Dist f g)

/-- Unfolding equation for `repairedMultiReceiverGaussianLikelihood`. -/
theorem repairedMultiReceiverGaussianLikelihood_def (s : ℝ) (f g : ρ → ι → ℝ) :
    repairedMultiReceiverGaussianLikelihood s f g =
      (s / (2 * Real.pi)) ^ (((Fintype.card ρ * Fintype.card ι : ℕ) : ℝ) / 2) *
        Real.exp (-(s / 2) * multiReceiverL2Dist f g) := by rfl

/-- Pointwise evaluation of `repairedMultiReceiverGaussianLikelihood`. -/
@[simp, grind =]
theorem repairedMultiReceiverGaussianLikelihood_apply (s : ℝ) (f g : ρ → ι → ℝ) :
    repairedMultiReceiverGaussianLikelihood s f g =
      (s / (2 * Real.pi)) ^ (((Fintype.card ρ * Fintype.card ι : ℕ) : ℝ) / 2) *
        Real.exp (-(s / 2) * multiReceiverL2Dist f g) := by rfl

/-- Nonnegativity of `repairedMultiReceiverGaussianLikelihood` when `0 ≤ s`. -/
theorem repairedMultiReceiverGaussianLikelihood_nonneg {s : ℝ} (hs : 0 ≤ s)
    (f g : ρ → ι → ℝ) :
    0 ≤ repairedMultiReceiverGaussianLikelihood s f g := by
  rw [repairedMultiReceiverGaussianLikelihood_def]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg hs (by positivity)) _) (Real.exp_nonneg _)

/-- Identification of `repairedMultiReceiverGaussianLikelihood` with the receiver-wise product of
`gaussianPrecisionLikelihood` for `0 ≤ s`. -/
theorem repairedMultiReceiverGaussianLikelihood_eq_prod {s : ℝ} (hs : 0 ≤ s)
    (f g : ρ → ι → ℝ) :
    repairedMultiReceiverGaussianLikelihood s f g =
      ∏ r, gaussianPrecisionLikelihood s (g r) (f r) := by
  rw [repairedMultiReceiverGaussianLikelihood_def, Nat.cast_mul,
    prod_gaussianPrecisionLikelihood_eq_multiReceiverL2Dist hs g f]

end Defs

section NormalizationIntegrals

/-- Every single-receiver precision Gaussian likelihood `gaussianPrecisionLikelihood s · f`
integrates to `1` over `ι → ℝ` with respect to product Lebesgue measure when `0 < s`. -/
theorem lintegral_gaussianPrecisionLikelihood_eq_one {ι : Type*} [Fintype ι]
    {s : ℝ} (hs : 0 < s) (f : ι → ℝ) :
    ∫⁻ g : ι → ℝ, ENNReal.ofReal (gaussianPrecisionLikelihood s g f) ∂volume = 1 := by
  have hs_inv_pos : 0 < s⁻¹ := inv_pos.mpr hs
  have hv_ne : s⁻¹.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hs_inv_pos
  have hprod :
      (fun g : ι → ℝ ↦ ENNReal.ofReal (gaussianPrecisionLikelihood s g f)) =
        fun g : ι → ℝ ↦ ∏ i, gaussianPDF (f i) s⁻¹.toNNReal (g i) := by
    ext g
    rw [gaussianPrecisionLikelihood_eq_prod_gaussianPDFReal hs g f,
      ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gaussianPDF_def]
  rw [hprod]
  change ∫⁻ g : ι → ℝ, ∏ i, gaussianPDF (f i) s⁻¹.toNNReal (g i)
      ∂(Measure.pi fun _ : ι ↦ (volume : Measure ℝ)) = 1
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : ι ↦ (volume : Measure ℝ))
    (fun i ↦ measurable_gaussianPDF (f i) s⁻¹.toNNReal)]
  simp [lintegral_gaussianPDF_eq_one _ hv_ne]

/-- The repaired multi-receiver Gaussian likelihood integrates to `1` over `ρ → ι → ℝ` with
respect to product Lebesgue measure for all `[Fintype ρ] [Fintype ι]`, `0 < s`, and `f`. -/
theorem lintegral_repairedMultiReceiverGaussianLikelihood_eq_one {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] {s : ℝ} (hs : 0 < s) (f : ρ → ι → ℝ) :
    ∫⁻ g : ρ → ι → ℝ,
        ENNReal.ofReal (repairedMultiReceiverGaussianLikelihood s f g) ∂volume = 1 := by
  have hprod :
      (fun g : ρ → ι → ℝ ↦ ENNReal.ofReal (repairedMultiReceiverGaussianLikelihood s f g)) =
        fun g : ρ → ι → ℝ ↦ ∏ r, ENNReal.ofReal (gaussianPrecisionLikelihood s (g r) (f r)) := by
    ext g
    rw [repairedMultiReceiverGaussianLikelihood_eq_prod hs.le f g,
      ENNReal.ofReal_prod_of_nonneg (fun r _ ↦ gaussianPrecisionLikelihood_nonneg hs.le _ _)]
  have hmeas : ∀ r : ρ,
      Measurable (fun h : ι → ℝ ↦ ENNReal.ofReal (gaussianPrecisionLikelihood s h (f r))) := by
    intro r
    refine Measurable.ennreal_ofReal ?_
    simp_rw [gaussianPrecisionLikelihood_def]
    fun_prop
  rw [hprod]
  change ∫⁻ g : ρ → ι → ℝ, ∏ r, ENNReal.ofReal (gaussianPrecisionLikelihood s (g r) (f r))
      ∂(Measure.pi fun _ : ρ ↦ (volume : Measure (ι → ℝ))) = 1
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : ρ ↦ (volume : Measure (ι → ℝ))) hmeas]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  exact lintegral_gaussianPrecisionLikelihood_eq_one hs (f r)

/-- Sharp repair for the multi-receiver Gaussian likelihood on `Fin N_r → Fin N → ℝ`: replacing
exponent `N` by the total sample count `N_r * N` gives a normalized probability density integrating
to `1` for all `N_r`, `N`, `0 < s`, and `f`. -/
theorem erratum2_repair_multiReceiverGaussianLikelihood {N_r N : ℕ} {s : ℝ} (hs : 0 < s)
    (f : Fin N_r → Fin N → ℝ) :
    ∫⁻ g : Fin N_r → Fin N → ℝ,
        ENNReal.ofReal
          ((s / (2 * Real.pi)) ^ (((N_r * N : ℕ) : ℝ) / 2) *
            Real.exp (-(s / 2) * multiReceiverL2Dist f g)) ∂volume = 1 := by
  have h := lintegral_repairedMultiReceiverGaussianLikelihood_eq_one hs f
  simpa [repairedMultiReceiverGaussianLikelihood_def] using h

/-- Exact pointwise ratio between the paper's multi-receiver Gaussian likelihood and the repaired
normalized likelihood for `0 < s`. -/
theorem paperMultiReceiverGaussianLikelihood_eq_mul_repaired {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] {s : ℝ} (hs : 0 < s) (f g : ρ → ι → ℝ) :
    paperMultiReceiverGaussianLikelihood s f g =
      (2 * Real.pi / s) ^ ((((Fintype.card ρ : ℝ) - 1) * (Fintype.card ι : ℝ)) / 2) *
        repairedMultiReceiverGaussianLikelihood s f g := by
  rw [paperMultiReceiverGaussianLikelihood_def, repairedMultiReceiverGaussianLikelihood_def,
    ← mul_assoc]
  congr 1
  have hq : 0 < s / (2 * Real.pi) := by positivity
  have hinv : 2 * Real.pi / s = (s / (2 * Real.pi))⁻¹ := by
    rw [inv_div]
  rw [hinv, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, ← Real.rpow_add hq]
  congr 1
  rw [Nat.cast_mul]
  ring

/-- Exact Lebesgue integral of `paperMultiReceiverGaussianLikelihood` over `ρ → ι → ℝ` for any
finite index types `ρ`, `ι`, precision `0 < s`, and signal `f`. -/
theorem lintegral_paper_multiReceiverGaussianLikelihood_fintype {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] {s : ℝ} (hs : 0 < s) (f : ρ → ι → ℝ) :
    ∫⁻ g : ρ → ι → ℝ, ENNReal.ofReal (paperMultiReceiverGaussianLikelihood s f g) ∂volume =
      ENNReal.ofReal
        ((2 * Real.pi / s) ^ ((((Fintype.card ρ : ℝ) - 1) * (Fintype.card ι : ℝ)) / 2)) := by
  set c : ℝ :=
    (2 * Real.pi / s) ^ ((((Fintype.card ρ : ℝ) - 1) * (Fintype.card ι : ℝ)) / 2)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have heq :
      (fun g : ρ → ι → ℝ ↦ ENNReal.ofReal (paperMultiReceiverGaussianLikelihood s f g)) =
        fun g : ρ → ι → ℝ ↦
          ENNReal.ofReal c * ENNReal.ofReal (repairedMultiReceiverGaussianLikelihood s f g) := by
    ext g
    rw [paperMultiReceiverGaussianLikelihood_eq_mul_repaired hs f g,
      ENNReal.ofReal_mul hc_pos.le]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_repairedMultiReceiverGaussianLikelihood_eq_one hs f, mul_one]

/-- Exact Lebesgue integral of the paper's multi-receiver Gaussian likelihood on
`Fin N_r → Fin N → ℝ` equals `ENNReal.ofReal ((2π / s) ^ (((N_r - 1) * N) / 2))` for all `N_r`,
`N`, `0 < s`, and `f`. -/
theorem lintegral_paper_multiReceiverGaussianLikelihood {N_r N : ℕ} {s : ℝ} (hs : 0 < s)
    (f : Fin N_r → Fin N → ℝ) :
    ∫⁻ g : Fin N_r → Fin N → ℝ,
        ENNReal.ofReal (paperMultiReceiverGaussianLikelihood s f g) ∂volume =
      ENNReal.ofReal ((2 * Real.pi / s) ^ ((((N_r : ℝ) - 1) * (N : ℝ)) / 2)) := by
  simpa using lintegral_paper_multiReceiverGaussianLikelihood_fintype hs f

/-- Explicit product-measure form of `lintegral_paper_multiReceiverGaussianLikelihood` over
`Measure.pi fun _ : Fin N_r ↦ Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)`. -/
theorem lintegral_paper_multiReceiverGaussianLikelihood_pi {N_r N : ℕ} {s : ℝ} (hs : 0 < s)
    (f : Fin N_r → Fin N → ℝ) :
    ∫⁻ g : Fin N_r → Fin N → ℝ,
        ENNReal.ofReal
          ((s / (2 * Real.pi)) ^ ((N : ℝ) / 2) *
            Real.exp (-(s / 2) * multiReceiverL2Dist f g))
        ∂(Measure.pi fun _ : Fin N_r ↦ Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ)) =
      ENNReal.ofReal ((2 * Real.pi / s) ^ ((((N_r : ℝ) - 1) * (N : ℝ)) / 2)) := by
  change ∫⁻ g : Fin N_r → Fin N → ℝ,
      ENNReal.ofReal
        ((s / (2 * Real.pi)) ^ ((N : ℝ) / 2) *
          Real.exp (-(s / 2) * multiReceiverL2Dist f g)) ∂volume =
    ENNReal.ofReal ((2 * Real.pi / s) ^ ((((N_r : ℝ) - 1) * (N : ℝ)) / 2))
  simpa [paperMultiReceiverGaussianLikelihood_def] using
    lintegral_paper_multiReceiverGaussianLikelihood hs f

private lemma rpow_ne_one_of_pos_of_ne_one_of_pos {a b : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hb : 0 < b) : a ^ b ≠ 1 := by
  intro hab
  have hlog : Real.log (a ^ b) = 0 := by rw [hab, Real.log_one]
  rw [Real.log_rpow ha] at hlog
  rcases mul_eq_zero.mp hlog with hb0 | hloga
  · exact hb.ne' hb0
  · rw [Real.log_eq_zero] at hloga
    rcases hloga with ha0 | h1 | ham1
    · exact ha.ne' ha0
    · exact ha1 h1
    · linarith

/-- Whenever `1 < N_r`, `0 < N`, `0 < s`, and `s ≠ 2π`, the paper's multi-receiver Gaussian
likelihood fails to integrate to `1` over `Fin N_r → Fin N → ℝ`. -/
theorem paper_multiReceiverGaussianLikelihood_lintegral_ne_one {N_r N : ℕ} {s : ℝ}
    (hNr : 1 < N_r) (hN : 0 < N) (hs : 0 < s) (hsπ : s ≠ 2 * Real.pi)
    (f : Fin N_r → Fin N → ℝ) :
    ∫⁻ g : Fin N_r → Fin N → ℝ,
        ENNReal.ofReal (paperMultiReceiverGaussianLikelihood s f g) ∂volume ≠ 1 := by
  rw [lintegral_paper_multiReceiverGaussianLikelihood hs f]
  have ha : 0 < 2 * Real.pi / s := by positivity
  have ha1 : 2 * Real.pi / s ≠ 1 := by
    intro h
    apply hsπ
    have := congrArg (· * s) h
    rw [div_mul_cancel₀ _ hs.ne', one_mul] at this
    exact this.symm
  have hNr' : (1 : ℝ) < N_r := by exact_mod_cast hNr
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < (((N_r : ℝ) - 1) * (N : ℝ)) / 2 := by
    have : 0 < (N_r : ℝ) - 1 := sub_pos.mpr hNr'
    positivity
  have hne := rpow_ne_one_of_pos_of_ne_one_of_pos ha ha1 hb
  intro heq
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg ha.le _) zero_le_one]
    at heq
  exact hne heq

/-- Concrete counterexample for the 1D multi-receiver Gaussian likelihood (`N_r = 7`, `N = 101`,
`σ = 0.1`, `s = 100`, `f = wave1DSimSignal1B (0, 5)`): the paper's likelihood fails to normalize to
`1` on `Fin 7 → Fin 101 → ℝ`. -/
theorem erratum2_counterexample_ex1B :
    ∫⁻ g, ENNReal.ofReal
      (paperMultiReceiverGaussianLikelihood 100 (wave1DSimSignal1B (0, 5)) g) ∂volume ≠ 1 := by
  have hsπ : (100 : ℝ) ≠ 2 * Real.pi := by linarith [Real.pi_le_four]
  exact paper_multiReceiverGaussianLikelihood_lintegral_ne_one
    (by omega) (by omega) (by norm_num) hsπ (wave1DSimSignal1B (0, 5))

/-- Exact mass `(π / 50) ^ 303` of the unnormalized multi-receiver Gaussian likelihood in the
`N_r = 7`, `N = 101`, `s = 100` setting. -/
theorem erratum2_ex1B_exact_integral :
    ∫⁻ g, ENNReal.ofReal
        (paperMultiReceiverGaussianLikelihood 100 (wave1DSimSignal1B (0, 5)) g) ∂volume =
      ENNReal.ofReal ((Real.pi / 50) ^ (303 : ℝ)) := by
  rw [lintegral_paper_multiReceiverGaussianLikelihood (by norm_num) (wave1DSimSignal1B (0, 5))]
  norm_num [show (2 : ℝ) * Real.pi / 100 = Real.pi / 50 by ring]

end NormalizationIntegrals

end Erratum2GaussianLikelihood

/-! ### 3. Erratum 2B: Multi-receiver Wasserstein conjugate posterior exponent -/

section Erratum2WassersteinConjugacy

private lemma measurable_gammaPDF_aux (a r : ℝ) : Measurable (gammaPDF a r) := by
  rw [funext (gammaPDF_eq a r)]
  exact Measurable.ennreal_ofReal
    (Measurable.ite measurableSet_Ici
      (((measurable_id'.pow_const _).const_mul _).mul
        (measurable_id'.const_mul _).neg.exp)
      measurable_const)

private lemma gammaKernel_mul_wassersteinLikelihood (M : ℕ) {a b dW s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW) (hs : 0 < s) :
    let C : ℝ := b ^ a * Real.Gamma (a + M) / (Real.Gamma a * (b + dW) ^ (a + M))
    (b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s))) * wassersteinLikelihood M s dW =
      C * ((b + dW) ^ (a + M) / Real.Gamma (a + M) * s ^ (a + M - 1) *
        Real.exp (-((b + dW) * s))) := by
  intro C
  have hbd : 0 < b + dW := add_pos_of_pos_of_nonneg hb hdW
  have haM : 0 < a + (M : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg M)
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGaM : Real.Gamma (a + M) ≠ 0 := (Real.Gamma_pos_of_pos haM).ne'
  have hpow : s ^ (a - 1) * s ^ M = s ^ (a + M - 1) := by
    rw [← Real.rpow_natCast s M, ← Real.rpow_add hs]
    congr 1
    ring
  have hexp : Real.exp (-(b * s)) * Real.exp (-s * dW) = Real.exp (-((b + dW) * s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [wassersteinLikelihood_def]
  calc
    (b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s))) *
        (s ^ M * Real.exp (-s * dW))
      = (b ^ a / Real.Gamma a) * (s ^ (a - 1) * s ^ M) *
          (Real.exp (-(b * s)) * Real.exp (-s * dW)) := by ring
    _ = (b ^ a / Real.Gamma a) * s ^ (a + M - 1) * Real.exp (-((b + dW) * s)) := by
        rw [hpow, hexp]
    _ = C * ((b + dW) ^ (a + M) / Real.Gamma (a + M) * s ^ (a + M - 1) *
          Real.exp (-((b + dW) * s))) := by
        dsimp [C]
        field_simp [hGa, hGaM, (Real.rpow_pos_of_pos hbd (a + M)).ne']

/-- Conjugate Gamma–Exponential update for `normalizedDensityMeasure`: updating a
`gammaMeasure a b` prior (`a, b > 0`) by the likelihood `wassersteinLikelihood M · dW` (`dW ≥ 0`)
yields `gammaMeasure (a + M) (b + dW)`. -/
theorem normalizedDensityMeasure_gammaMeasure_wassersteinLikelihood (M : ℕ) {a b dW : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW) :
    normalizedDensityMeasure (gammaMeasure a b)
        (fun s ↦ ENNReal.ofReal (wassersteinLikelihood M s dW)) =
      gammaMeasure (a + M) (b + dW) := by
  have haM : 0 < a + (M : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg M)
  have hbd : 0 < b + dW := add_pos_of_pos_of_nonneg hb hdW
  set C : ℝ := b ^ a * Real.Gamma (a + M) / (Real.Gamma a * (b + dW) ^ (a + M))
  have hC_pos : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos haM))
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hbd (a + M)))
  let p : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (wassersteinLikelihood M s dW)
  have hp_meas : Measurable p := by
    refine Measurable.ennreal_ofReal ?_
    simp_rw [wassersteinLikelihood_def]
    fun_prop
  have h_pt_Ioi : ∀ s ∈ Ioi (0 : ℝ),
      gammaPDF a b s * p s = ENNReal.ofReal C * gammaPDF (a + M) (b + dW) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    rw [gammaPDF_of_nonneg hs_pos.le, gammaPDF_of_nonneg hs_pos.le]
    have hg_nn : 0 ≤ b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s)) := by positivity
    rw [← ENNReal.ofReal_mul hg_nn, ← ENNReal.ofReal_mul hC_pos.le]
    exact congrArg ENNReal.ofReal (gammaKernel_mul_wassersteinLikelihood M ha hb hdW hs_pos)
  have h_int_eq : ∀ {S : Set ℝ}, MeasurableSet S →
      ∫⁻ s in S, p s ∂gammaMeasure a b =
        ENNReal.ofReal C * gammaMeasure (a + M) (b + dW) S := by
    intro S hS
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a b,
      setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_gammaPDF_aux a b) hp_meas hS,
      Measure.restrict_restrict hS,
      setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun s hs ↦
        by rw [Pi.mul_apply, h_pt_Ioi s hs.2],
      ← Measure.restrict_restrict hS,
      lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top,
      ← withDensity_apply _ hS,
      ← TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (a + M) (b + dW)]
  have hZ : ∫⁻ s, p s ∂gammaMeasure a b = ENNReal.ofReal C := by
    have : IsProbabilityMeasure (gammaMeasure (a + M) (b + dW)) :=
      isProbabilityMeasure_gammaMeasure haM hbd
    rw [← setLIntegral_univ, h_int_eq MeasurableSet.univ, measure_univ, mul_one]
  ext S hS
  rw [normalizedDensityMeasure_apply (gammaMeasure a b) p hS, hZ, h_int_eq hS, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Exact partition function for `weightedGibbsPosterior` of `wassersteinLikelihood M · dW`
against `gammaMeasure a b`. -/
theorem weightedGibbsPartition_gammaMeasure_wassersteinLikelihood (M : ℕ) {a b dW : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW) :
    weightedGibbsPartition (gammaMeasure a b) (fun s ↦ s ^ M) (fun s ↦ s * dW) =
      b ^ a * Real.Gamma (a + M) / (Real.Gamma a * (b + dW) ^ (a + M)) := by
  have haM : 0 < a + (M : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg M)
  have hbd : 0 < b + dW := add_pos_of_pos_of_nonneg hb hdW
  have h_one : (1 : ℝ) = ∫ s, (1 : ℝ) ∂gammaMeasure (a + M) (b + dW) := by
    have : IsProbabilityMeasure (gammaMeasure (a + M) (b + dW)) :=
      isProbabilityMeasure_gammaMeasure haM hbd
    simp [integral_const]
  have h_one_Ioi :
      ∫ s in Ioi (0 : ℝ),
          ((b + dW) ^ (a + M) / Real.Gamma (a + M) * s ^ (a + M - 1) *
            Real.exp (-((b + dW) * s))) = 1 := by
    have htr :=
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi haM hbd (fun _ : ℝ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at htr
    rw [← htr, ← h_one]
  rw [weightedGibbsPartition_def]
  have h_eq :
      (fun s : ℝ ↦ weightedGibbsLikelihood (fun t ↦ t ^ M) (fun t ↦ t * dW) s) =
        fun s : ℝ ↦ wassersteinLikelihood M s dW := by
    ext s
    rw [weightedGibbsLikelihood_apply, wassersteinLikelihood_def, neg_mul]
  rw [h_eq, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hb]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      gammaKernel_mul_wassersteinLikelihood M ha hb hdW hs,
    integral_const_mul, h_one_Ioi, mul_one]

/-- Conjugate Gamma–Exponential update in `weightedGibbsPosterior` form:
`weightedGibbsPosterior (gammaMeasure a b) (fun s ↦ s ^ M) (fun s ↦ s * dW) =
gammaMeasure (a + M) (b + dW)`. -/
theorem weightedGibbsPosterior_gammaMeasure_wassersteinLikelihood (M : ℕ) {a b dW : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW) :
    weightedGibbsPosterior (gammaMeasure a b) (fun s ↦ s ^ M) (fun s ↦ s * dW) =
      gammaMeasure (a + M) (b + dW) := by
  have haM : 0 < a + (M : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg M)
  have hbd : 0 < b + dW := add_pos_of_pos_of_nonneg hb hdW
  set Z : ℝ := b ^ a * Real.Gamma (a + M) / (Real.Gamma a * (b + dW) ^ (a + M))
  have hZ_pos : 0 < Z := by
    dsimp [Z]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hb a) (Real.Gamma_pos_of_pos haM))
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.rpow_pos_of_pos hbd (a + M)))
  have hZ_eq :
      weightedGibbsPartition (gammaMeasure a b) (fun s ↦ s ^ M) (fun s ↦ s * dW) = Z :=
    weightedGibbsPartition_gammaMeasure_wassersteinLikelihood M ha hb hdW
  let q : ℝ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (weightedGibbsDensity (gammaMeasure a b) (fun t ↦ t ^ M) (fun t ↦ t * dW) s)
  have hq_meas : Measurable q := by
    refine Measurable.ennreal_ofReal ?_
    simp_rw [weightedGibbsDensity_def, weightedGibbsLikelihood_def]
    fun_prop
  have h_pt_Ioi : ∀ s ∈ Ioi (0 : ℝ), gammaPDF a b s * q s = gammaPDF (a + M) (b + dW) s := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hq_val :
        weightedGibbsDensity (gammaMeasure a b) (fun t ↦ t ^ M) (fun t ↦ t * dW) s =
          Z⁻¹ * wassersteinLikelihood M s dW := by
      rw [weightedGibbsDensity_apply, hZ_eq, weightedGibbsLikelihood_apply,
        wassersteinLikelihood_def, neg_mul]
    have hg_nn : 0 ≤ b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s)) := by positivity
    rw [gammaPDF_of_nonneg hs_pos.le, gammaPDF_of_nonneg hs_pos.le]
    dsimp [q]
    rw [hq_val, ← ENNReal.ofReal_mul hg_nn]
    congr 1
    calc
      (b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s))) *
          (Z⁻¹ * wassersteinLikelihood M s dW)
        = Z⁻¹ * ((b ^ a / Real.Gamma a * s ^ (a - 1) * Real.exp (-(b * s))) *
            wassersteinLikelihood M s dW) := by ring
      _ = Z⁻¹ * (Z * ((b + dW) ^ (a + M) / Real.Gamma (a + M) * s ^ (a + M - 1) *
            Real.exp (-((b + dW) * s)))) := by
          rw [gammaKernel_mul_wassersteinLikelihood M ha hb hdW hs_pos]
      _ = (b + dW) ^ (a + M) / Real.Gamma (a + M) * s ^ (a + M - 1) *
            Real.exp (-((b + dW) * s)) := inv_mul_cancel_left₀ hZ_pos.ne' _
  ext S hS
  have h_lhs :
      weightedGibbsPosterior (gammaMeasure a b) (fun s ↦ s ^ M) (fun s ↦ s * dW) S =
        ∫⁻ s in S, q s ∂gammaMeasure a b :=
    weightedGibbsPosterior_apply _ _ _ hS
  rw [h_lhs,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a b,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_gammaPDF_aux a b) hq_meas hS,
    Measure.restrict_restrict hS,
    setLIntegral_congr_fun (hS.inter measurableSet_Ioi) fun s hs ↦
      by rw [Pi.mul_apply, h_pt_Ioi s hs.2],
    ← Measure.restrict_restrict hS,
    ← withDensity_apply _ hS,
    ← TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (a + M) (b + dW)]

/-- Two Gamma distributions with positive rate and distinct positive shapes are distinct probability
measures (distinguished by their means). -/
theorem gammaMeasure_ne_of_shape_ne {a₁ a₂ r : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hr : 0 < r) (hne : a₁ ≠ a₂) :
    gammaMeasure a₁ r ≠ gammaMeasure a₂ r := by
  intro heq
  have hm := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
  rw [TauCeti.Probability.integral_id_gammaMeasure ha₁ hr,
    TauCeti.Probability.integral_id_gammaMeasure ha₂ hr] at hm
  exact hne ((div_left_inj₀ hr.ne').mp hm)

/-- Sharp repair for the multi-receiver Wasserstein conjugate-posterior exponent discrepancy:
using the paper's `multiTraceWassersteinLikelihood N` (`s ^ N`) instead of the product of `N_r`
single-trace likelihoods (`s ^ (N_r * N)`) shifts the conjugate Gamma posterior on `s` from shape
`a + N_r * N` to shape `a + N`. Whenever `1 < N_r` and `0 < N`, the posterior shape parameters,
posterior expectations, and posterior measures strictly differ. -/
theorem erratum2_wasserstein_conjugate_exponent_repair {N_r N : ℕ} {α : Type*}
    {dW : α → α → ℝ} {f g : Fin N_r → α} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdW : ∀ r, 0 ≤ dW (f r) (g r))
    (hNr : 1 < N_r) (hN : 0 < N) :
    normalizedDensityMeasure (gammaMeasure a b)
        (fun s ↦ ENNReal.ofReal (multiTraceWassersteinLikelihood N s dW f g)) =
      gammaMeasure (a + N) (b + traceByTraceMisfit dW f g) ∧
    normalizedDensityMeasure (gammaMeasure a b)
        (fun s ↦ ENNReal.ofReal (∏ r : Fin N_r, wassersteinLikelihood N s (dW (f r) (g r)))) =
      gammaMeasure (a + ((N_r * N : ℕ) : ℝ)) (b + traceByTraceMisfit dW f g) ∧
    (a + (N : ℝ) < a + ((N_r * N : ℕ) : ℝ)) ∧
    (∫ s, s ∂gammaMeasure (a + N) (b + traceByTraceMisfit dW f g) <
      ∫ s, s ∂gammaMeasure (a + ((N_r * N : ℕ) : ℝ)) (b + traceByTraceMisfit dW f g)) ∧
    gammaMeasure (a + N) (b + traceByTraceMisfit dW f g) ≠
      gammaMeasure (a + ((N_r * N : ℕ) : ℝ)) (b + traceByTraceMisfit dW f g) := by
  have hdW_nn : 0 ≤ traceByTraceMisfit dW f g := traceByTraceMisfit_nonneg hdW
  have hbd : 0 < b + traceByTraceMisfit dW f g := add_pos_of_pos_of_nonneg hb hdW_nn
  have ha1 : 0 < a + (N : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)
  have ha2 : 0 < a + ((N_r * N : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg (N_r * N))
  have h_paper_eq :
      (fun s ↦ ENNReal.ofReal (multiTraceWassersteinLikelihood N s dW f g)) =
        fun s ↦ ENNReal.ofReal (wassersteinLikelihood N s (traceByTraceMisfit dW f g)) := by
    ext s
    rw [multiTraceWassersteinLikelihood_def]
  have h_rep_eq :
      (fun s ↦ ENNReal.ofReal (∏ r : Fin N_r, wassersteinLikelihood N s (dW (f r) (g r)))) =
        fun s ↦
          ENNReal.ofReal (wassersteinLikelihood (N_r * N) s (traceByTraceMisfit dW f g)) := by
    ext s
    rw [prod_wassersteinLikelihood_eq, Fintype.card_fin, wassersteinLikelihood_def]
  have h_nat_lt : N < N_r * N := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hNr hN
  have h_shape_lt : a + (N : ℝ) < a + ((N_r * N : ℕ) : ℝ) := by
    gcongr
  have h_mean_lt :
      ∫ s, s ∂gammaMeasure (a + N) (b + traceByTraceMisfit dW f g) <
        ∫ s, s ∂gammaMeasure (a + ((N_r * N : ℕ) : ℝ)) (b + traceByTraceMisfit dW f g) := by
    rw [TauCeti.Probability.integral_id_gammaMeasure ha1 hbd,
      TauCeti.Probability.integral_id_gammaMeasure ha2 hbd]
    exact div_lt_div_of_pos_right h_shape_lt hbd
  refine ⟨?_, ?_, h_shape_lt, h_mean_lt, ?_⟩
  · rw [h_paper_eq]
    exact normalizedDensityMeasure_gammaMeasure_wassersteinLikelihood N ha hb hdW_nn
  · rw [h_rep_eq]
    exact normalizedDensityMeasure_gammaMeasure_wassersteinLikelihood (N_r * N) ha hb hdW_nn
  · exact gammaMeasure_ne_of_shape_ne ha1 ha2 hbd h_shape_lt.ne

/-- `weightedGibbsPosterior` companion to `erratum2_wasserstein_conjugate_exponent_repair`:
compares the paper's `s ^ N` prefactor with the repaired `s ^ (N_r * N)` prefactor under the
conjugate prior `gammaMeasure a b`. -/
theorem erratum2_wasserstein_weightedGibbsPosterior_repair {N_r N : ℕ} {dW a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdW : 0 ≤ dW) (hNr : 1 < N_r) (hN : 0 < N) :
    weightedGibbsPosterior (gammaMeasure a b) (fun s ↦ s ^ N) (fun s ↦ s * dW) =
      gammaMeasure (a + N) (b + dW) ∧
    weightedGibbsPosterior (gammaMeasure a b) (fun s ↦ s ^ (N_r * N)) (fun s ↦ s * dW) =
      gammaMeasure (a + ((N_r * N : ℕ) : ℝ)) (b + dW) ∧
    gammaMeasure (a + N) (b + dW) ≠ gammaMeasure (a + ((N_r * N : ℕ) : ℝ)) (b + dW) := by
  have hbd : 0 < b + dW := add_pos_of_pos_of_nonneg hb hdW
  have ha1 : 0 < a + (N : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg N)
  have ha2 : 0 < a + ((N_r * N : ℕ) : ℝ) :=
    add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg (N_r * N))
  have h_nat_lt : N < N_r * N := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hNr hN
  have h_shape_ne : a + (N : ℝ) ≠ a + ((N_r * N : ℕ) : ℝ) :=
    (show a + (N : ℝ) < a + ((N_r * N : ℕ) : ℝ) by gcongr).ne
  exact ⟨weightedGibbsPosterior_gammaMeasure_wassersteinLikelihood N ha hb hdW,
    weightedGibbsPosterior_gammaMeasure_wassersteinLikelihood (N_r * N) ha hb hdW,
    gammaMeasure_ne_of_shape_ne ha1 ha2 hbd h_shape_ne⟩

/-- Concrete 1D source inversion Wasserstein conjugate-posterior discrepancy (`N_r = 7`, `N = 101`,
prior `Gamma(1, 0.1)`): the paper's `s ^ 101` likelihood produces shape `102`, whereas the
7-receiver product likelihood `s ^ 707` produces shape `708`. -/
theorem erratum2_wasserstein_counterexample_ex1 {α : Type*} {dW : α → α → ℝ}
    {f g : Fin 7 → α} (hdW : ∀ r, 0 ≤ dW (f r) (g r)) :
    normalizedDensityMeasure (gammaMeasure 1 (1 / 10))
        (fun s ↦ ENNReal.ofReal (multiTraceWassersteinLikelihood 101 s dW f g)) =
      gammaMeasure 102 (1 / 10 + traceByTraceMisfit dW f g) ∧
    normalizedDensityMeasure (gammaMeasure 1 (1 / 10))
        (fun s ↦ ENNReal.ofReal (∏ r : Fin 7, wassersteinLikelihood 101 s (dW (f r) (g r)))) =
      gammaMeasure 708 (1 / 10 + traceByTraceMisfit dW f g) ∧
    gammaMeasure 102 (1 / 10 + traceByTraceMisfit dW f g) ≠
      gammaMeasure 708 (1 / 10 + traceByTraceMisfit dW f g) := by
  have h := erratum2_wasserstein_conjugate_exponent_repair (N_r := 7) (N := 101)
    (a := (1 : ℝ)) (b := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hdW (by omega) (by omega)
  have h102 : (1 : ℝ) + ((101 : ℕ) : ℝ) = 102 := by norm_num
  have h708 : (1 : ℝ) + ((7 * 101 : ℕ) : ℝ) = 708 := by norm_num
  rw [h102, h708] at h
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- Concrete 2D elastodynamic Wasserstein conjugate-posterior discrepancy (`2 * N_r = 180` scalar
traces, `N = 641`, prior `Gamma(1, 0.1)`): the paper's `s ^ 641` likelihood produces shape `642`,
whereas the 180-trace product likelihood `s ^ 115380` produces shape `115381`. -/
theorem erratum2_wasserstein_counterexample_ex2 {α : Type*} {dW : α → α → ℝ}
    {f g : Fin 180 → α} (hdW : ∀ r, 0 ≤ dW (f r) (g r)) :
    normalizedDensityMeasure (gammaMeasure 1 (1 / 10))
        (fun s ↦ ENNReal.ofReal (multiTraceWassersteinLikelihood 641 s dW f g)) =
      gammaMeasure 642 (1 / 10 + traceByTraceMisfit dW f g) ∧
    normalizedDensityMeasure (gammaMeasure 1 (1 / 10))
        (fun s ↦ ENNReal.ofReal (∏ r : Fin 180, wassersteinLikelihood 641 s (dW (f r) (g r)))) =
      gammaMeasure 115381 (1 / 10 + traceByTraceMisfit dW f g) ∧
    gammaMeasure 642 (1 / 10 + traceByTraceMisfit dW f g) ≠
      gammaMeasure 115381 (1 / 10 + traceByTraceMisfit dW f g) := by
  have h := erratum2_wasserstein_conjugate_exponent_repair (N_r := 180) (N := 641)
    (a := (1 : ℝ)) (b := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hdW (by omega) (by omega)
  have h642 : (1 : ℝ) + ((641 : ℕ) : ℝ) = 642 := by norm_num
  have h115381 : (1 : ℝ) + ((180 * 641 : ℕ) : ℝ) = 115381 := by norm_num
  rw [h642, h115381] at h
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- Concrete 2D acoustic Wasserstein conjugate-posterior discrepancy (`N_s * N_r = 1005` traces,
`N = 801`, prior `Gamma(1, 0.1)`): the paper's `s ^ 801` likelihood produces shape `802`, whereas
the 1005-trace product likelihood `s ^ 805005` produces shape `805006`. -/
theorem erratum2_wasserstein_counterexample_ex3 {α : Type*} {dW : α → α → ℝ}
    {f g : Fin 1005 → α} (hdW : ∀ r, 0 ≤ dW (f r) (g r)) :
    normalizedDensityMeasure (gammaMeasure 1 (1 / 10))
        (fun s ↦ ENNReal.ofReal (multiTraceWassersteinLikelihood 801 s dW f g)) =
      gammaMeasure 802 (1 / 10 + traceByTraceMisfit dW f g) ∧
    normalizedDensityMeasure (gammaMeasure 1 (1 / 10))
        (fun s ↦
          ENNReal.ofReal (∏ r : Fin 1005, wassersteinLikelihood 801 s (dW (f r) (g r)))) =
      gammaMeasure 805006 (1 / 10 + traceByTraceMisfit dW f g) ∧
    gammaMeasure 802 (1 / 10 + traceByTraceMisfit dW f g) ≠
      gammaMeasure 805006 (1 / 10 + traceByTraceMisfit dW f g) := by
  have h := erratum2_wasserstein_conjugate_exponent_repair (N_r := 1005) (N := 801)
    (a := (1 : ℝ)) (b := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hdW (by omega) (by omega)
  have h802 : (1 : ℝ) + ((801 : ℕ) : ℝ) = 802 := by norm_num
  have h805006 : (1 : ℝ) + ((1005 * 801 : ℕ) : ℝ) = 805006 := by norm_num
  rw [h802, h805006] at h
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

end Erratum2WassersteinConjugacy

end Papers.arxiv_1807_09682
