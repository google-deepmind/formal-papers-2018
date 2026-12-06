module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# SHAPE Mixture Convolution Density, Score Function, and Cramér–Rao Variance Bounds

Formalization of the SHAPE reactivity mixture model and Fisher information analysis from Section
5.2 (Eq. (7)) of Greenwood and Heitsch (`arXiv:1801.03055v2`).

## Main declarations

- Empirical SHAPE distributions: `sukosdLambda`, `sukosdXi`, `sukosdSigma`, `sukosdMu`,
  `gevLeftEndpoint`, `gevLeftEndpoint_sukosd_lt`, `abs_gevLeftEndpoint_sukosd_sub`, `gevShapePDF`,
  `pairedShapePDF`, `unpairedShapePDF`, `gevShapePDF_nonneg`,
  `gevShapePDF_pos_of_gt_leftEndpoint`, `gevShapePDF_eq_zero_of_le_leftEndpoint`,
  `measurable_gevShapePDF`, `continuousOn_gevShapePDF_Ioi`,
  `hasDerivAt_gevShapePDF_of_gt_leftEndpoint`, and `integral_gevShapePDF_eq_one`.
- Weighted convolution density and measure: `shapeMixturePDF`, `sukosdMixturePDF`,
  `shapeMixturePDF_eq_setIntegral_Ioo`, `shapeMixturePDF_eq_v_integral`,
  `sukosdMixturePDF_nonneg`, `sukosdMixturePDF_pos_of_gt`, `measurable_sukosdMixturePDF`,
  `integral_sukosdMixturePDF_eq_one`, `sukosdMixtureMeasure`, and
  `isProbabilityMeasure_sukosdMixtureMeasure`.
- Leibniz derivative, score, and Cramér–Rao bounds: `sukosdMixturePDFDeriv`,
  `hasDerivAt_sukosdMixturePDF`, `deriv_sukosdMixturePDF_eq`, `shapeScoreFun`, `shapeFisherInfo`,
  `fisherInfo_comp_one_sub`, `cramerRao_single`, `cramerRao_iid`, `cramerRao_two_orientation`,
  and `cramerRao_heterogeneous`.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2 (lines 454–518):
  Eq. (7) (lines 469–471; `shapeScoreFun`, `shapeFisherInfo`), lines 474/478/484/486
  (`fisherInfo_comp_one_sub`, `cramerRao_single`, `cramerRao_iid`, `cramerRao_two_orientation`,
  `cramerRao_heterogeneous`), unnumbered weighted convolution display (lines 489–493;
  `sukosdLambda`–`sukosdMixtureMeasure`), and lines 498–504 (`sukosdMixturePDFDeriv`,
  `hasDerivAt_sukosdMixturePDF`, `deriv_sukosdMixturePDF_eq`).

## Formalization notes

- In `DeconvolvingRNA.tex` (lines 490, 500, 501), the upper limit of the weighted convolution
  integral is printed as `y + 0.025(1 - p)` (containing the dummy variable `y` instead of `x` and
  rounding `-(μ - σ / ξ) ≈ 0.0250023` to `0.025`). The exact support condition
  `(x - y) / (1 - p) > μ - σ / ξ` gives the upper limit `x - (1 - p) * (μ - σ / ξ)`
  (`shapeMixturePDF_eq_setIntegral_Ioo`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section SukosdDistributions

/-- Sükösd et al. (2013) exponential rate parameter $\lambda = 1.46797$ for unpaired nucleotides. -/
@[expose] noncomputable def sukosdLambda : ℝ := 146797 / 100000
/-- Unfolding equation for `sukosdLambda`. -/
theorem sukosdLambda_def : sukosdLambda = 146797 / 100000 := rfl
/-- Sükösd et al. (2013) GEV shape parameter $\xi = 0.762581$ for center-paired nucleotides. -/
@[expose] noncomputable def sukosdXi : ℝ := 762581 / 1000000
/-- Unfolding equation for `sukosdXi`. -/
theorem sukosdXi_def : sukosdXi = 762581 / 1000000 := rfl
/-- Sükösd et al. (2013) GEV scale parameter $\sigma = 0.0492536$ for center-paired nucleotides. -/
@[expose] noncomputable def sukosdSigma : ℝ := 492536 / 10000000
/-- Unfolding equation for `sukosdSigma`. -/
theorem sukosdSigma_def : sukosdSigma = 492536 / 10000000 := rfl
/-- Sükösd et al. (2013) GEV location parameter $\mu = 0.0395857$ for center-paired nucleotides. -/
@[expose] noncomputable def sukosdMu : ℝ := 395857 / 10000000
/-- Unfolding equation for `sukosdMu`. -/
theorem sukosdMu_def : sukosdMu = 395857 / 10000000 := rfl
private lemma sukosdLambda_pos : 0 < sukosdLambda := by norm_num [sukosdLambda]
private lemma sukosdXi_pos : 0 < sukosdXi := by norm_num [sukosdXi]
private lemma sukosdSigma_pos : 0 < sukosdSigma := by norm_num [sukosdSigma]
/-- Left support endpoint $\mu - \sigma / \xi$ of a generalized extreme value distribution. -/
@[expose] noncomputable def gevLeftEndpoint (ξ σ μ : ℝ) : ℝ := μ - σ / ξ
/-- Unfolding equation for `gevLeftEndpoint`. -/
theorem gevLeftEndpoint_def (ξ σ μ : ℝ) : gevLeftEndpoint ξ σ μ = μ - σ / ξ := rfl
/-- The Sükösd et al. GEV left support endpoint lies strictly below $-1/40 = -0.025$. -/
theorem gevLeftEndpoint_sukosd_lt : gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < -1 / 40 := by
  norm_num [gevLeftEndpoint, sukosdXi, sukosdSigma, sukosdMu]
/-- The Sükösd et al. GEV left support endpoint differs from $-1/40$ by less than $10^{-5}$. -/
theorem abs_gevLeftEndpoint_sukosd_sub :
    |gevLeftEndpoint sukosdXi sukosdSigma sukosdMu - (-1 / 40)| < 1 / 100000 := by
  norm_num [gevLeftEndpoint, sukosdXi, sukosdSigma, sukosdMu]
/-- Probability density function of the generalized extreme value (GEV) distribution. -/
@[expose] noncomputable def gevShapePDF (ξ σ μ v : ℝ) : ℝ :=
  if 0 < 1 + ξ * ((v - μ) / σ) then (1 / σ) * (1 + ξ * ((v - μ) / σ)) ^ (-1 - 1 / ξ) *
    Real.exp (-((1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ))) else 0
/-- Unfolding equation for `gevShapePDF`. -/
theorem gevShapePDF_def (ξ σ μ v : ℝ) :
    gevShapePDF ξ σ μ v =
      if 0 < 1 + ξ * ((v - μ) / σ) then (1 / σ) * (1 + ξ * ((v - μ) / σ)) ^ (-1 - 1 / ξ) *
        Real.exp (-((1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ))) else 0 := rfl
/-- Empirical center-paired SHAPE reactivity density from Sükösd et al. (2013). -/
@[expose] noncomputable def pairedShapePDF (v : ℝ) : ℝ :=
  gevShapePDF sukosdXi sukosdSigma sukosdMu v
/-- Unfolding equation for `pairedShapePDF`. -/
theorem pairedShapePDF_def :
    pairedShapePDF = gevShapePDF sukosdXi sukosdSigma sukosdMu := rfl
/-- Empirical unpaired SHAPE reactivity density from Sükösd et al. (2013). -/
@[expose] noncomputable def unpairedShapePDF (u : ℝ) : ℝ := exponentialPDFReal sukosdLambda u
/-- Unfolding equation for `unpairedShapePDF`. -/
theorem unpairedShapePDF_def :
    unpairedShapePDF = exponentialPDFReal sukosdLambda := rfl
/-- Pointwise derivative of `gevShapePDF ξ σ μ` on its open support. -/
@[expose] noncomputable def gevShapePDFDeriv (ξ σ μ v : ℝ) : ℝ :=
  if 0 < 1 + ξ * ((v - μ) / σ) then gevShapePDF ξ σ μ v *
    (((1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ) - (ξ + 1)) / (σ * (1 + ξ * ((v - μ) / σ)))) else 0
/-- Unfolding equation for `gevShapePDFDeriv`. -/
theorem gevShapePDFDeriv_def (ξ σ μ v : ℝ) :
    gevShapePDFDeriv ξ σ μ v =
      if 0 < 1 + ξ * ((v - μ) / σ) then gevShapePDF ξ σ μ v *
        (((1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ) - (ξ + 1)) / (σ * (1 + ξ * ((v - μ) / σ)))) else 0 :=
  rfl
private noncomputable def sukosdV0 : ℝ := gevLeftEndpoint sukosdXi sukosdSigma sukosdMu
private noncomputable def pairedShapePDFDeriv := gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu
private lemma gev_arg_eq {ξ σ μ v : ℝ} (hξ : ξ ≠ 0) (hσ : σ ≠ 0) :
    1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - gevLeftEndpoint ξ σ μ) := by
  dsimp [gevLeftEndpoint]; field_simp [hξ, hσ]; ring
private lemma gev_arg_pos_iff {ξ σ μ v : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    0 < 1 + ξ * ((v - μ) / σ) ↔ gevLeftEndpoint ξ σ μ < v := by
  rw [gev_arg_eq hξ.ne' hσ.ne', mul_pos_iff_of_pos_left (div_pos hξ hσ), sub_pos]
/-- Nonnegativity of `gevShapePDF` everywhere on $\mathbb{R}$ when $\sigma > 0$. -/
theorem gevShapePDF_nonneg {ξ σ μ : ℝ} (hσ : 0 < σ) (v : ℝ) : 0 ≤ gevShapePDF ξ σ μ v := by
  dsimp only [gevShapePDF]; split_ifs with hz
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hσ.le) (Real.rpow_nonneg hz.le _))
      (Real.exp_pos _).le
  · exact le_rfl
/-- Strict positivity of `gevShapePDF` to the right of `gevLeftEndpoint ξ σ μ`. -/
theorem gevShapePDF_pos_of_gt_leftEndpoint {ξ σ μ v : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ)
    (hv : gevLeftEndpoint ξ σ μ < v) : 0 < gevShapePDF ξ σ μ v := by
  have hz := (gev_arg_pos_iff hξ hσ).mpr hv; simp only [gevShapePDF, hz, ↓reduceIte]
  exact mul_pos (mul_pos (one_div_pos.mpr hσ) (Real.rpow_pos_of_pos hz _)) (Real.exp_pos _)
/-- `gevShapePDF` vanishes identically at and to the left of `gevLeftEndpoint ξ σ μ`. -/
theorem gevShapePDF_eq_zero_of_le_leftEndpoint {ξ σ μ v : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ)
    (hv : v ≤ gevLeftEndpoint ξ σ μ) : gevShapePDF ξ σ μ v = 0 := by
  have hnot : ¬ 0 < 1 + ξ * ((v - μ) / σ) :=
    (gev_arg_pos_iff hξ hσ).not.mpr (not_lt.mpr hv)
  simp [gevShapePDF, hnot]
/-- Borel measurability of `gevShapePDF ξ σ μ`. -/
@[fun_prop] theorem measurable_gevShapePDF (ξ σ μ : ℝ) : Measurable (gevShapePDF ξ σ μ) := by
  have hz : Measurable (fun v : ℝ ↦ 1 + ξ * ((v - μ) / σ)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hz) ((measurable_const.mul
    (hz.pow_const (-1 - 1 / ξ))).mul (Real.measurable_exp.comp (hz.pow_const (-1 / ξ)).neg))
    measurable_const
@[fun_prop] private lemma measurable_unpairedShapePDF : Measurable unpairedShapePDF :=
  measurable_exponentialPDFReal sukosdLambda
/-- Continuity of `gevShapePDF ξ σ μ` on the open half-line `(gevLeftEndpoint ξ σ μ, ∞)`. -/
theorem continuousOn_gevShapePDF_Ioi {ξ σ μ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    ContinuousOn (gevShapePDF ξ σ μ) (Set.Ioi (gevLeftEndpoint ξ σ μ)) := by
  have hz : Continuous (fun v : ℝ ↦ 1 + ξ * ((v - μ) / σ)) := by fun_prop
  have hcont : ContinuousOn (fun v : ℝ ↦ (1 / σ) * (1 + ξ * ((v - μ) / σ)) ^ (-1 - 1 / ξ) *
      Real.exp (-((1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ)))) (Set.Ioi (gevLeftEndpoint ξ σ μ)) := by
    intro v hv
    have hzv := ((gev_arg_pos_iff hξ hσ).mpr hv).ne'
    exact ((continuousAt_const.mul (hz.continuousAt.rpow_const (Or.inl hzv))).mul
      (Real.continuous_exp.continuousAt.comp
        (hz.continuousAt.rpow_const (Or.inl hzv)).neg)).continuousWithinAt
  exact hcont.congr fun v hv ↦ by simp [gevShapePDF, (gev_arg_pos_iff hξ hσ).mpr hv]
private lemma hasDerivAt_gev_arg (ξ σ μ v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 + ξ * ((t - μ) / σ)) (ξ / σ) v :=
  ((((hasDerivAt_id v).sub_const μ).div_const σ).const_mul ξ).const_add 1 |>.congr_deriv (by ring)
/-- Derivative of `gevShapePDF ξ σ μ` at every point `v > gevLeftEndpoint ξ σ μ`. -/
theorem hasDerivAt_gevShapePDF_of_gt_leftEndpoint {ξ σ μ v : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ)
    (hv : gevLeftEndpoint ξ σ μ < v) :
    HasDerivAt (gevShapePDF ξ σ μ) (gevShapePDFDeriv ξ σ μ v) v := by
  have hzv := (gev_arg_pos_iff hξ hσ).mpr hv; have hz_d := hasDerivAt_gev_arg ξ σ μ v
  refine ((((hz_d.rpow_const (p := -1 - 1 / ξ) (Or.inl hzv.ne')).const_mul (1 / σ)).mul
    (hz_d.rpow_const (p := -1 / ξ) (Or.inl hzv.ne')).neg.exp).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hv) fun _ ht ↦ by
        simp [gevShapePDF, (gev_arg_pos_iff hξ hσ).mpr ht])).congr_deriv ?_
  dsimp only [gevShapePDFDeriv, gevShapePDF]; simp only [hzv, ↓reduceIte, Pi.neg_apply]
  have hz1 : (1 + ξ * ((v - μ) / σ)) ^ (-1 - 1 / ξ) =
      (1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ) * (1 + ξ * ((v - μ) / σ))⁻¹ := by
    rw [show (-1 - 1 / ξ : ℝ) = -1 / ξ + (-1) by ring, Real.rpow_add hzv, Real.rpow_neg_one]
  have hz2 : (1 + ξ * ((v - μ) / σ)) ^ (-1 - 1 / ξ - 1) =
      (1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ) * ((1 + ξ * ((v - μ) / σ)) ^ 2)⁻¹ := by
    rw [show (-1 - 1 / ξ - 1 : ℝ) = -1 / ξ + (-2) by ring, Real.rpow_add hzv,
      Real.rpow_neg hzv.le, Real.rpow_two]
  set z := 1 + ξ * ((v - μ) / σ)
  rw [hz1, hz2]
  field_simp [hξ.ne', hσ.ne', hzv.ne']
  rw [show (-1 - ξ) / ξ = -1 + (-1 / ξ) by field_simp [hξ.ne']; ring,
    Real.rpow_add hzv, Real.rpow_neg_one]
  field_simp [hzv.ne']
  generalize z ^ (-1 / ξ) = w
  ring
private lemma tendsto_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝[>] 0) := by
  have h0 : Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id'.const_mul c).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact tendsto_nhdsWithin_iff.mpr
    ⟨h0, eventually_of_mem self_mem_nhdsWithin fun _ hu ↦ mul_pos hc hu⟩
private lemma tendsto_rpow_neg_nhdsGT_zero {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun u : ℝ ↦ u ^ (-1 / ξ)) (𝓝[>] 0) atTop := by
  have h0 : Tendsto (fun u : ℝ ↦ u ^ (1 / ξ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 / ξ)) 0 :=
      Real.continuousAt_rpow_const 0 (1 / ξ) (Or.inr (one_div_nonneg.mpr hξ.le))
    rw [ContinuousAt, Real.zero_rpow (one_div_ne_zero hξ.ne')] at hc
    exact hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h0, eventually_of_mem self_mem_nhdsWithin fun _ hu ↦ Real.rpow_pos_of_pos hu _⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Function.comp_apply, show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hu.le]
private noncomputable def gevShapeCDF (ξ σ μ v : ℝ) : ℝ :=
  if gevLeftEndpoint ξ σ μ < v then Real.exp (-((1 + ξ * ((v - μ) / σ)) ^ (-1 / ξ))) else 0
private lemma hasDerivAt_gev_cdf_on_Ioi {ξ σ μ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    ContinuousWithinAt (gevShapeCDF ξ σ μ) (Set.Ici (gevLeftEndpoint ξ σ μ))
        (gevLeftEndpoint ξ σ μ) ∧
      (∀ v ∈ Set.Ioi (gevLeftEndpoint ξ σ μ),
        HasDerivAt (gevShapeCDF ξ σ μ) (gevShapePDF ξ σ μ v) v) ∧
      Tendsto (gevShapeCDF ξ σ μ) atTop (𝓝 1) := by
  let v₀ := gevLeftEndpoint ξ σ μ; refine ⟨?_, ?_, ?_⟩
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
      show gevShapeCDF ξ σ μ v₀ = 0 by simp [gevShapeCDF, v₀]]
    have hsub : Tendsto (fun v : ℝ ↦ v - v₀) (𝓝[>] v₀) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun v : ℝ ↦ v - v₀).tendsto v₀).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi v₀))
    have hsub_gt : Tendsto (fun v : ℝ ↦ v - v₀) (𝓝[>] v₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsub, eventually_of_mem self_mem_nhdsWithin fun _ hv ↦ sub_pos.mpr hv⟩
    refine ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_rpow_neg_nhdsGT_zero hξ))).comp (((tendsto_mul_nhdsGT_zero (div_pos hξ hσ)).comp
      hsub_gt).congr fun v ↦ (gev_arg_eq hξ.ne' hσ.ne').symm)).congr'
      (eventually_of_mem self_mem_nhdsWithin fun v hv ↦ by
        simp [gevShapeCDF, v₀, show v₀ < v from hv])
  · intro v hv; have hz := (gev_arg_pos_iff hξ hσ).mpr hv
    refine (((hasDerivAt_gev_arg ξ σ μ v).rpow_const (p := -1 / ξ)
      (Or.inl hz.ne')).neg.exp.congr_deriv ?_).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds hv) fun t ht ↦ by
          simp [gevShapeCDF, v₀, show v₀ < t from ht])
    dsimp only [gevShapePDF]; simp only [hz, ↓reduceIte, Pi.neg_apply]
    rw [show (-1 / ξ - 1 : ℝ) = -1 - 1 / ξ by ring]; field_simp [hξ.ne', hσ.ne']
  · have harg_top : Tendsto (fun v : ℝ ↦ 1 + ξ * ((v - μ) / σ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (((tendsto_atTop_add_const_right atTop (-μ) tendsto_id).atTop_div_const hσ).const_mul_atTop
          hξ)
    have h0 : Tendsto (fun u : ℝ ↦ -(u ^ (-1 / ξ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u ^ (-1 / ξ)) atTop (𝓝 0) := by
        simpa [show (-1 / ξ : ℝ) = -(1 / ξ) by ring] using
          tendsto_rpow_neg_atTop (one_div_pos.mpr hξ)
      simpa using h1.neg
    have hexp_lim : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ (-1 / ξ)))) atTop (𝓝 1) := by
      have h2 := (Real.continuous_exp.tendsto 0).comp h0
      rw [Real.exp_zero] at h2
      exact h2
    exact (hexp_lim.comp harg_top).congr'
      (eventually_of_mem (Ioi_mem_atTop v₀) fun v hv ↦ by
        simp [gevShapeCDF, v₀, show v₀ < v from hv, sub_eq_add_neg])
private lemma gevShapePDF_int_pair {ξ σ μ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    Integrable (gevShapePDF ξ σ μ) ∧ ∫ v, gevShapePDF ξ σ μ v = 1 := by
  obtain ⟨hG_cont, hG_deriv, hG_top⟩ := hasDerivAt_gev_cdf_on_Ioi (μ := μ) hξ hσ
  have h0 : ∀ v ∉ Set.Ioi (gevLeftEndpoint ξ σ μ), gevShapePDF ξ σ μ v = 0 :=
    fun v hv ↦ gevShapePDF_eq_zero_of_le_leftEndpoint hξ hσ (not_lt.mp hv)
  refine ⟨((integrableOn_Ioi_deriv_of_nonneg hG_cont hG_deriv
    (fun v _ ↦ gevShapePDF_nonneg hσ v) hG_top).integrable_indicator measurableSet_Ioi).congr
    (ae_of_all _ fun v ↦ by by_cases hv : gevLeftEndpoint ξ σ μ < v <;> simp [hv, h0]), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, integral_Ioi_of_hasDerivAt_of_nonneg
    hG_cont hG_deriv (fun v _ ↦ gevShapePDF_nonneg hσ v) hG_top]; simp [gevShapeCDF]
/-- Unit total integral $\int_{-\infty}^{\infty} f_{\mathrm{GEV}}(v; \xi, \sigma, \mu)\,dv = 1$
for $\xi > 0$ and $\sigma > 0$. -/
theorem integral_gevShapePDF_eq_one {ξ σ μ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    ∫ v, gevShapePDF ξ σ μ v = 1 := (gevShapePDF_int_pair hξ hσ).2
private lemma unpairedShapePDF_int_pair :
    Integrable unpairedShapePDF ∧ ∫ u, unpairedShapePDF u = 1 := by
  have h1 := lintegral_exponentialPDF_eq_one sukosdLambda_pos; simp only [exponentialPDF] at h1
  have hnn : ∀ᵐ u, 0 ≤ exponentialPDFReal sukosdLambda u :=
    Eventually.of_forall (exponentialPDFReal_nonneg sukosdLambda_pos)
  refine ⟨⟨measurable_unpairedShapePDF.aestronglyMeasurable, by
    rw [show unpairedShapePDF = exponentialPDFReal sukosdLambda from rfl,
      hasFiniteIntegral_iff_ofReal hnn, h1]; exact ENNReal.one_lt_top⟩, ?_⟩
  rw [show unpairedShapePDF = exponentialPDFReal sukosdLambda from rfl,
    integral_eq_lintegral_of_nonneg_ae hnn measurable_unpairedShapePDF.aestronglyMeasurable,
    h1, ENNReal.toReal_one]

end SukosdDistributions

section ShapeMixtureConvolution
/-- Weighted convolution probability density $g(x, p)$ of $p X_1 + (1 - p) X_2$. -/
@[expose] noncomputable def shapeMixturePDF (f_un f_pair : ℝ → ℝ) (p x : ℝ) : ℝ :=
  ∫ y, (1 / (p * (1 - p))) * f_un (y / p) * f_pair ((x - y) / (1 - p))
/-- Sükösd et al. weighted SHAPE mixture density $g(x, p)$ for conformational ratio $p$. -/
@[expose] noncomputable def sukosdMixturePDF (p x : ℝ) : ℝ :=
  shapeMixturePDF unpairedShapePDF pairedShapePDF p x
/-- Unfolding equation for `sukosdMixturePDF`. -/
theorem sukosdMixturePDF_def (p x : ℝ) :
    sukosdMixturePDF p x = shapeMixturePDF unpairedShapePDF pairedShapePDF p x := rfl
private lemma exponentialPDFReal_of_neg {r u : ℝ} (hu : u < 0) : exponentialPDFReal r u = 0 := by
  simp [exponentialPDFReal, gammaPDFReal, hu.not_ge]
private lemma exponentialPDFReal_of_nonneg {r u : ℝ} (hu : 0 ≤ u) :
    exponentialPDFReal r u = r * Real.exp (-(r * u)) := by
  simp [exponentialPDFReal, gammaPDFReal, hu]
private lemma exponentialPDFReal_le_rate {r : ℝ} (hr : 0 < r) (u : ℝ) :
    exponentialPDFReal r u ≤ r := by
  by_cases hu : 0 ≤ u
  · rw [exponentialPDFReal_of_nonneg hu]
    nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hu))]
  · rw [exponentialPDFReal_of_neg (not_le.mp hu)]; exact hr.le
/-- Exact support representation of `shapeMixturePDF` over
$(0, x - (1 - p)(\mu - \sigma/\xi))$ for $p \in (0, 1)$, correcting the upper-limit typo
$y + 0.025(1 - p)$ in the unnumbered display (line 490) of the source preprint. -/
theorem shapeMixturePDF_eq_setIntegral_Ioo {r ξ σ μ p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (_hr : 0 < r) (hξ : 0 < ξ) (hσ : 0 < σ) :
    shapeMixturePDF (exponentialPDFReal r) (gevShapePDF ξ σ μ) p x =
      ∫ y in Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint ξ σ μ),
        (1 / (p * (1 - p))) * exponentialPDFReal r (y / p) *
          gevShapePDF ξ σ μ ((x - y) / (1 - p)) := by
  rw [shapeMixturePDF, ← setIntegral_eq_integral_of_ae_compl_eq_zero]
  refine (by rw [ae_iff]; simp : ∀ᵐ y : ℝ, y ≠ 0).mono fun y hy0 hy_not ↦ ?_
  rw [Set.mem_Ioo, not_and_or] at hy_not; rcases hy_not with hle0 | hge
  · rw [exponentialPDFReal_of_neg (div_neg_of_neg_of_pos
      (lt_of_le_of_ne (not_lt.mp hle0) hy0) hp.1), mul_zero, zero_mul]
  · rw [gevShapePDF_eq_zero_of_le_leftEndpoint hξ hσ
      ((div_le_iff₀ (sub_pos.mpr hp.2)).mpr (by linarith [not_lt.mp hge])), mul_zero]
/-- One-dimensional $v$-coordinate representation of `shapeMixturePDF` over the fixed half-line
$(\mu - \sigma/\xi, \infty)$ for $p \in (0, 1)$. -/
theorem shapeMixturePDF_eq_v_integral {r ξ σ μ p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (_hr : 0 < r) (hξ : 0 < ξ) (hσ : 0 < σ) :
    shapeMixturePDF (exponentialPDFReal r) (gevShapePDF ξ σ μ) p x =
      ∫ v in Set.Ioi (gevLeftEndpoint ξ σ μ),
        (1 / p) * exponentialPDFReal r ((x - (1 - p) * v) / p) * gevShapePDF ξ σ μ v := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [shapeMixturePDF, ← integral_sub_left_eq_self (fun y ↦ (1 / (p * (1 - p))) *
    exponentialPDFReal r (y / p) * gevShapePDF ξ σ μ ((x - y) / (1 - p))) volume x]
  simp_rw [sub_sub_cancel]
  have hcomp := Measure.integral_comp_mul_left (fun z : ℝ ↦ (1 / (p * (1 - p))) *
    exponentialPDFReal r ((x - z) / p) * gevShapePDF ξ σ μ (z / (1 - p))) (1 - p)
  rw [abs_of_pos (inv_pos.mpr h1p), smul_eq_mul] at hcomp
  have hcongr : (∫ v : ℝ, (1 / (p * (1 - p))) * exponentialPDFReal r ((x - (1 - p) * v) / p) *
      gevShapePDF ξ σ μ ((1 - p) * v / (1 - p))) =
    ∫ v : ℝ, (1 / (p * (1 - p))) * exponentialPDFReal r ((x - (1 - p) * v) / p) *
      gevShapePDF ξ σ μ v := by
    congr 1 with v; rw [mul_div_cancel_left₀ v h1p.ne']
  rw [hcongr] at hcomp
  have h_eq_full : (∫ y : ℝ, (1 / (p * (1 - p))) * exponentialPDFReal r ((x - y) / p) *
      gevShapePDF ξ σ μ (y / (1 - p))) =
    (1 - p) * ∫ v : ℝ, (1 / (p * (1 - p))) * exponentialPDFReal r ((x - (1 - p) * v) / p) *
      gevShapePDF ξ σ μ v := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
  rw [h_eq_full, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Ioi (gevLeftEndpoint ξ σ μ)) fun v hv ↦ by
        simp [gevShapePDF_eq_zero_of_le_leftEndpoint hξ hσ (not_lt.mp hv)]]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  field_simp [hp.1.ne', h1p.ne']
private lemma integrable_v_kernel {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    Integrable (fun v ↦ (1 / p) * unpairedShapePDF ((x - (1 - p) * v) / p) *
      pairedShapePDF v) := by
  refine ((gevShapePDF_int_pair (μ := sukosdMu) sukosdXi_pos sukosdSigma_pos).1.const_mul
    ((1 / p) * sukosdLambda)).mono' (by dsimp only [pairedShapePDF]; fun_prop)
    (ae_of_all _ fun v ↦ ?_)
  dsimp only [unpairedShapePDF, pairedShapePDF]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (one_div_pos.mpr hp.1).le
    (exponentialPDFReal_nonneg sukosdLambda_pos _)) (gevShapePDF_nonneg sukosdSigma_pos _))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exponentialPDFReal_le_rate sukosdLambda_pos _) (one_div_pos.mpr hp.1).le)
    (gevShapePDF_nonneg sukosdSigma_pos _)
private lemma integrable_y_kernel {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    Integrable (fun y ↦ (1 / (p * (1 - p))) * unpairedShapePDF (y / p) *
      pairedShapePDF ((x - y) / (1 - p))) := by
  have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  refine (((integrable_v_kernel hp x).comp_div h1p0).const_mul (1 / (1 - p))).comp_sub_left x
    |>.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]; rw [mul_div_cancel₀ _ h1p0, sub_sub_cancel]
  field_simp [hp.1.ne', h1p0]
/-- Nonnegativity of `sukosdMixturePDF p x` for $p \in (0, 1)$. -/
theorem sukosdMixturePDF_nonneg {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (x : ℝ) :
    0 ≤ sukosdMixturePDF p x :=
  integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg
    (one_div_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))).le
    (exponentialPDFReal_nonneg sukosdLambda_pos _)) (gevShapePDF_nonneg sukosdSigma_pos _)
/-- Strict positivity of `sukosdMixturePDF p x` for $p \in (0, 1)$ and
$x > (1 - p)(\mu - \sigma/\xi)$. -/
theorem sukosdMixturePDF_pos_of_gt {p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < x) :
    0 < sukosdMixturePDF p x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  unfold sukosdMixturePDF unpairedShapePDF pairedShapePDF
  have hf_pos : ∀ y ∈ Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
      0 < (1 / (p * (1 - p))) * exponentialPDFReal sukosdLambda (y / p) *
        gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - p)) :=
    fun y hy ↦ mul_pos (mul_pos (one_div_pos.mpr (mul_pos hp.1 h1p))
      (exponentialPDFReal_pos sukosdLambda_pos (div_pos hy.1 hp.1)))
      (gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_pos sukosdSigma_pos
        ((lt_div_iff₀ h1p).mpr (by linarith [hy.2])))
  rw [shapeMixturePDF_eq_setIntegral_Ioo (μ := sukosdMu) hp sukosdLambda_pos sukosdXi_pos
      sukosdSigma_pos,
    setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ (hf_pos y hy).le)
      (integrable_y_kernel hp x).integrableOn]
  refine lt_of_lt_of_le ?_ (measure_mono fun y hy ↦
    ⟨Function.mem_support.mpr (hf_pos y hy).ne', hy⟩)
  rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)
/-- Borel measurability of `sukosdMixturePDF p` for every $p \in \mathbb{R}$. -/
@[fun_prop] theorem measurable_sukosdMixturePDF (p : ℝ) : Measurable (sukosdMixturePDF p) := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ (1 / (p * (1 - p))) * unpairedShapePDF (z.1 / p) *
      pairedShapePDF ((z.2 - z.1) / (1 - p))) := by
    dsimp only [unpairedShapePDF, pairedShapePDF]; fun_prop
  exact (StronglyMeasurable.integral_prod_left hm.stronglyMeasurable).measurable
private lemma lintegral_sukosdMixturePDF_eq_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫⁻ x, ENNReal.ofReal (sukosdMixturePDF p x) = 1 := by
  let K : ℝ → ℝ → ℝ := fun x v ↦
    (1 / p) * unpairedShapePDF ((x - (1 - p) * v) / p) * pairedShapePDF v
  have hx_eq : ∀ x : ℝ, ENNReal.ofReal (sukosdMixturePDF p x) = ∫⁻ v, ENNReal.ofReal (K x v) :=
    fun x ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_v_kernel hp x)
        (ae_of_all _ fun _ ↦ mul_nonneg (mul_nonneg (one_div_pos.mpr hp.1).le
          (exponentialPDFReal_nonneg sukosdLambda_pos _)) (gevShapePDF_nonneg sukosdSigma_pos _))]
      congr 1; unfold sukosdMixturePDF unpairedShapePDF pairedShapePDF
      rw [shapeMixturePDF_eq_v_integral (μ := sukosdMu) hp sukosdLambda_pos sukosdXi_pos
          sukosdSigma_pos,
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu)) fun v hv ↦ by
            simp [gevShapePDF_eq_zero_of_le_leftEndpoint sukosdXi_pos sukosdSigma_pos
              (not_lt.mp hv)]]
  have hv_eq : ∀ v : ℝ, ∫⁻ x, ENNReal.ofReal (K x v) = ENNReal.ofReal (pairedShapePDF v) :=
    fun v ↦ by
      have h_nn : ∀ x, 0 ≤ (1 / p) * unpairedShapePDF ((x - (1 - p) * v) / p) := fun _ ↦
        mul_nonneg (one_div_pos.mpr hp.1).le (exponentialPDFReal_nonneg sukosdLambda_pos _)
      simp_rw [K, ENNReal.ofReal_mul (h_nn _)]
      rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (by
        simpa only [div_eq_inv_mul] using ((unpairedShapePDF_int_pair.1.comp_div
          hp.1.ne').comp_sub_right ((1 - p) * v)).const_mul (1 / p)) (ae_of_all _ h_nn),
        show ∫ x, (1 / p) * unpairedShapePDF ((x - (1 - p) * v) / p) = 1 by
          rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ unpairedShapePDF (z / p))
            ((1 - p) * v), Measure.integral_comp_div unpairedShapePDF p, abs_of_pos hp.1,
            smul_eq_mul, unpairedShapePDF_int_pair.2]; field_simp [hp.1.ne'],
        ENNReal.ofReal_one, one_mul]
  have hK_meas : Measurable (Function.uncurry K) := by
    change Measurable fun z : ℝ × ℝ ↦
      (1 / p) * unpairedShapePDF ((z.1 - (1 - p) * z.2) / p) * pairedShapePDF z.2
    dsimp only [unpairedShapePDF, pairedShapePDF]; fun_prop
  simp_rw [hx_eq]
  rw [lintegral_lintegral_swap hK_meas.ennreal_ofReal.aemeasurable]
  simp_rw [hv_eq]
  dsimp only [pairedShapePDF]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (gevShapePDF_int_pair (μ := sukosdMu) sukosdXi_pos sukosdSigma_pos).1
      (ae_of_all _ (gevShapePDF_nonneg sukosdSigma_pos)),
    integral_gevShapePDF_eq_one sukosdXi_pos sukosdSigma_pos, ENNReal.ofReal_one]
/-- Unit total integral $\int_{-\infty}^{\infty} g(x, p)\,dx = 1$ for $p \in (0, 1)$. -/
theorem integral_sukosdMixturePDF_eq_one {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ x, sukosdMixturePDF p x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (sukosdMixturePDF_nonneg hp))
    (measurable_sukosdMixturePDF p).aestronglyMeasurable,
    lintegral_sukosdMixturePDF_eq_one hp, ENNReal.toReal_one]
/-- Probability measure on $\mathbb{R}$ with density `sukosdMixturePDF p`. -/
@[expose] noncomputable def sukosdMixtureMeasure (p : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (sukosdMixturePDF p x))
/-- Unfolding equation for `sukosdMixtureMeasure`. -/
theorem sukosdMixtureMeasure_def (p : ℝ) :
    sukosdMixtureMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (sukosdMixturePDF p x)) :=
  rfl
/-- For $p \in (0, 1)$, `sukosdMixtureMeasure p` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_sukosdMixtureMeasure {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (sukosdMixtureMeasure p) :=
  ⟨by rw [sukosdMixtureMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_sukosdMixturePDF_eq_one hp]⟩

end ShapeMixtureConvolution

section LeibnizScoreAndCramerRao
/-- Explicit three-term Leibniz derivative $\frac{\partial}{\partial p} g(x, p)$ of the Sükösd et
al. weighted SHAPE mixture density (Eqs. on lines 499–502 of `DeconvolvingRNA.tex`). -/
@[expose] noncomputable def sukosdMixturePDFDeriv (p x : ℝ) : ℝ :=
  let b := x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu
  let t1 := ((2 * p - 1) / (p ^ 2 * (1 - p) ^ 2)) *
    ∫ y in Set.Ioo 0 b, unpairedShapePDF (y / p) * pairedShapePDF ((x - y) / (1 - p))
  let t2 := (1 / (p * (1 - p))) * ∫ y in Set.Ioo 0 b,
    ((sukosdLambda * y / p ^ 2) * unpairedShapePDF (y / p)) * pairedShapePDF ((x - y) / (1 - p))
  let t3 := (1 / (p * (1 - p))) * ∫ y in Set.Ioo 0 b, unpairedShapePDF (y / p) *
    (((x - y) / (1 - p) ^ 2) * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - p)))
  t1 + t2 + t3
/-- Unfolding equation for `sukosdMixturePDFDeriv`. -/
theorem sukosdMixturePDFDeriv_def (p x : ℝ) :
    sukosdMixturePDFDeriv p x =
      let b := x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu
      let t1 := ((2 * p - 1) / (p ^ 2 * (1 - p) ^ 2)) *
        ∫ y in Set.Ioo 0 b, unpairedShapePDF (y / p) * pairedShapePDF ((x - y) / (1 - p))
      let t2 := (1 / (p * (1 - p))) * ∫ y in Set.Ioo 0 b,
        ((sukosdLambda * y / p ^ 2) * unpairedShapePDF (y / p)) * pairedShapePDF ((x - y) / (1 - p))
      let t3 := (1 / (p * (1 - p))) * ∫ y in Set.Ioo 0 b, unpairedShapePDF (y / p) *
        (((x - y) / (1 - p) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - p)))
      t1 + t2 + t3 := rfl
/-- Pointwise Fisher score function $s_p(x) = \frac{\partial_p g(x, p)}{g(x, p)}$ on the support
$\{x : g(x, p) > 0\}$ and $0$ elsewhere. -/
@[expose] noncomputable def shapeScoreFun (p x : ℝ) : ℝ :=
  if 0 < sukosdMixturePDF p x then sukosdMixturePDFDeriv p x / sukosdMixturePDF p x else 0
/-- Unfolding equation for `shapeScoreFun`. -/
theorem shapeScoreFun_def (p x : ℝ) :
    shapeScoreFun p x =
      if 0 < sukosdMixturePDF p x then sukosdMixturePDFDeriv p x / sukosdMixturePDF p x else 0 :=
  rfl
/-- Parametric Fisher information $I(p) = \int_{-\infty}^{\infty} s_p(x)^2 g(x, p)\,dx$
(Section 5.2, Eq. (7), lines 469–471 of `DeconvolvingRNA.tex`). -/
@[expose] noncomputable def shapeFisherInfo (p : ℝ) : ℝ :=
  ∫ x, shapeScoreFun p x ^ 2 * sukosdMixturePDF p x
/-- Unfolding equation for `shapeFisherInfo`. -/
theorem shapeFisherInfo_def (p : ℝ) :
    shapeFisherInfo p = ∫ x, shapeScoreFun p x ^ 2 * sukosdMixturePDF p x := rfl
private lemma rpow_mul_exp_neg_le {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    u ^ α * Real.exp (-u) ≤ 1 + ((Nat.ceil α).factorial : ℝ) := by
  by_cases hu1 : u ≤ 1
  · have := Real.rpow_le_one hu.le hu1 hα.le; have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    nlinarith [Real.rpow_nonneg hu.le α, Real.exp_pos (-u),
      Nat.cast_nonneg (α := ℝ) (Nat.ceil α).factorial]
  · push Not at hu1; set N := Nat.ceil α
    have h1 : u ^ α ≤ u ^ N := by
      rw [← Real.rpow_natCast u N]; exact Real.rpow_le_rpow_of_exponent_le hu1.le (Nat.le_ceil α)
    have h2 : u ^ N ≤ (N.factorial : ℝ) * Real.exp u := by
      linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp
        (Real.pow_div_factorial_le_exp u hu.le N), mul_comm (Real.exp u) (N.factorial : ℝ)]
    calc u ^ α * Real.exp (-u) ≤ u ^ N * Real.exp (-u) := by gcongr
      _ ≤ ((N.factorial : ℝ) * Real.exp u) * Real.exp (-u) := by gcongr
      _ = (N.factorial : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 + (N.factorial : ℝ) := by linarith
private lemma gevShapePDF_le_bound {ξ σ μ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, gevShapePDF ξ σ μ v ≤ C := by
  refine ⟨(1 / σ) * (1 + ((Nat.ceil (ξ + 1)).factorial : ℝ)), by positivity, fun v ↦ ?_⟩
  dsimp only [gevShapePDF]; split_ifs with hz
  · set z := 1 + ξ * ((v - μ) / σ)
    rw [show z ^ (-1 - 1 / ξ) = (z ^ (-1 / ξ)) ^ (ξ + 1) by
      rw [← Real.rpow_mul hz.le]; congr 1; field_simp [hξ.ne']; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le (by linarith) (Real.rpow_pos_of_pos hz _))
      (by positivity)
  · positivity
private lemma gevShapePDFDeriv_abs_le_bound {ξ σ μ : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, |gevShapePDFDeriv ξ σ μ v| ≤ C := by
  refine ⟨(1 / σ ^ 2) * ((1 + ((Nat.ceil (2 * ξ + 2)).factorial : ℝ)) +
    (ξ + 1) * (1 + ((Nat.ceil (2 * ξ + 1)).factorial : ℝ))), by positivity, fun v ↦ ?_⟩
  dsimp only [gevShapePDFDeriv, gevShapePDF]; split_ifs with hz
  · set z := 1 + ξ * ((v - μ) / σ); set u := z ^ (-1 / ξ)
    have hu := Real.rpow_pos_of_pos hz (-1 / ξ)
    have hpow : z ^ (-1 - 1 / ξ) / z = u ^ (2 * ξ + 1) := by
      dsimp only [u]; rw [← Real.rpow_sub_one hz.ne', ← Real.rpow_mul hz.le]
      congr 1; field_simp [hξ.ne']; ring
    rw [show ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z)) =
        (1 / σ ^ 2) *
          (u ^ (2 * ξ + 2) * Real.exp (-u) - (ξ + 1) * (u ^ (2 * ξ + 1) * Real.exp (-u)))
      by rw [show 2 * ξ + 2 = (2 * ξ + 1) + 1 by ring, @Real.rpow_add_one u hu.ne' (2 * ξ + 1),
        ← hpow]; field_simp [hσ.ne', hz.ne'],
      abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hσ))]
    have hle1 := rpow_mul_exp_neg_le (by linarith : 0 < 2 * ξ + 2) hu
    have hle2 := rpow_mul_exp_neg_le (by linarith : 0 < 2 * ξ + 1) hu
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by linarith : 0 < ξ + 1),
      abs_of_nonneg (by positivity)]; nlinarith
  · rw [abs_zero]; positivity
private lemma setIntegral_Ioo_rescaled {b : ℝ} (hb : 0 < b) (g : ℝ → ℝ) :
    ∫ y in Set.Ioo 0 b, g y = ∫ s in Set.Ioo 0 1, b * g (b * s) := by
  have hcomp := Measure.integral_comp_div
    (fun s ↦ Set.indicator (Set.Ioo 0 1) (fun u ↦ g (b * u)) s) b
  rw [abs_of_pos hb, smul_eq_mul] at hcomp
  have hrhs : (∫ s in Set.Ioo 0 1, b * g (b * s)) =
      b * ∫ y, (Set.Ioo 0 1).indicator (fun u ↦ g (b * u)) y := by
    rw [integral_const_mul, integral_indicator measurableSet_Ioo]
  rw [← integral_indicator measurableSet_Ioo, hrhs, ← hcomp]
  congr 1 with y
  by_cases hy : y ∈ Set.Ioo 0 b
  · have hy' : y / b ∈ Set.Ioo 0 1 := ⟨div_pos hy.1 hb, (div_lt_one hb).mpr hy.2⟩
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', mul_div_cancel₀ y hb.ne']
  · have hy' : y / b ∉ Set.Ioo 0 1 := fun h ↦
      hy ⟨(div_pos_iff_of_pos_right hb).mp h.1, (div_lt_one hb).mp h.2⟩
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
private lemma tendsto_gevShapePDF_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ pairedShapePDF (sukosdV0 + u)) (𝓝[>] 0) (𝓝 0) := by
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos; have hσ : 0 < σ := sukosdSigma_pos
  have h1 : Tendsto (fun r : ℝ ↦ r ^ (ξ + 1) * Real.exp (-r)) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun r : ℝ ↦ r⁻¹ * (1 + ((Nat.ceil ((ξ + 1) + 1)).factorial : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const
        (1 + ((Nat.ceil ((ξ + 1) + 1)).factorial : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv
      (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)
      (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun r hr ↦ ?_)
    have hle := rpow_mul_exp_neg_le (show 0 < (ξ + 1) + 1 by linarith) hr
    rw [Real.rpow_add_one hr.ne'] at hle
    calc r ^ (ξ + 1) * Real.exp (-r) = r⁻¹ * (r ^ (ξ + 1) * r * Real.exp (-r)) := by
          field_simp [hr.ne']
      _ ≤ r⁻¹ * (1 + ((Nat.ceil ((ξ + 1) + 1)).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr.le)
  refine ((by simpa only [mul_zero] using h1.const_mul (1 / σ) :
      Tendsto (fun r : ℝ ↦ (1 / σ) * (r ^ (ξ + 1) * Real.exp (-r))) atTop (𝓝 0)).comp
    ((tendsto_rpow_neg_nhdsGT_zero hξ).comp (tendsto_mul_nhdsGT_zero (div_pos hξ hσ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu; have hpos := mul_pos (div_pos hξ hσ) hu
  dsimp only [Function.comp_apply, pairedShapePDF, gevShapePDF, sukosdV0]
  rw [show 1 + ξ * ((gevLeftEndpoint ξ σ μ + u - μ) / σ) = (ξ / σ) * u by
    rw [gev_arg_eq hξ.ne' hσ.ne']; ring]; simp only [hpos, ↓reduceIte]
  rw [show ((ξ / σ) * u) ^ (-1 - 1 / ξ) = (((ξ / σ) * u) ^ (-1 / ξ)) ^ (ξ + 1) by
    rw [← Real.rpow_mul hpos.le]; congr 1; field_simp [hξ.ne']; ring, mul_assoc]
@[fun_prop] private lemma measurable_gevShapePDFDeriv (ξ σ μ : ℝ) :
    Measurable (gevShapePDFDeriv ξ σ μ) := by
  have hz : Measurable (fun v : ℝ ↦ 1 + ξ * ((v - μ) / σ)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hz) ((measurable_gevShapePDF ξ σ μ).mul
    (((hz.pow_const (-1 / ξ)).sub measurable_const).div (measurable_const.mul hz))) measurable_const
private lemma integrableOn_Ioo_of_abs_le {a b M : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hM : ∀ y ∈ Set.Ioo a b, |g y| ≤ M) : IntegrableOn g (Set.Ioo a b) :=
  (integrableOn_const (C := M) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
    hg.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ (Real.norm_eq_abs _).trans_le (hM y hy))
private lemma hasDerivAt_unpairedShapePDF_comp {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) (hpos : 0 < u t) :
    HasDerivAt (fun r ↦ unpairedShapePDF (u r))
      ((-(sukosdLambda * unpairedShapePDF (u t))) * u') t := by
  have h1 := ((hasDerivAt_id (u t)).const_mul sukosdLambda).fun_neg; simp only [id_eq] at h1
  refine (((by convert (h1.exp.const_mul sukosdLambda) using 1; ring :
    HasDerivAt (fun a : ℝ ↦ sukosdLambda * Real.exp (-(sukosdLambda * a)))
      (-(sukosdLambda * (sukosdLambda * Real.exp (-(sukosdLambda * u t)))))
      (u t)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun _ ha ↦
        exponentialPDFReal_of_nonneg ha.le)).comp t hu).congr_deriv ?_
  change -(sukosdLambda * (sukosdLambda * Real.exp (-(sukosdLambda * u t)))) * u' =
    -(sukosdLambda * exponentialPDFReal sukosdLambda (u t)) * u'
  rw [exponentialPDFReal_of_nonneg hpos.le]
private noncomputable def mixK (t y x : ℝ) : ℝ :=
  (1 / (t * (1 - t))) * unpairedShapePDF (y / t) * pairedShapePDF ((x - y) / (1 - t))
private noncomputable def mixG1 (t y x : ℝ) : ℝ := ((2 * t - 1) / (t ^ 2 * (1 - t) ^ 2)) *
  unpairedShapePDF (y / t) * pairedShapePDF ((x - y) / (1 - t))
private noncomputable def mixG2 (t y x : ℝ) : ℝ := (1 / (t * (1 - t))) *
  (((sukosdLambda * y / t ^ 2) * unpairedShapePDF (y / t)) * pairedShapePDF ((x - y) / (1 - t)))
private noncomputable def mixG3 (t y x : ℝ) : ℝ := (1 / (t * (1 - t))) * (unpairedShapePDF (y / t) *
  (((x - y) / (1 - t) ^ 2) * pairedShapePDFDeriv ((x - y) / (1 - t))))
private noncomputable def mixKt (t y x : ℝ) : ℝ := mixG1 t y x + mixG2 t y x + mixG3 t y x
private noncomputable def mixKy (t y x : ℝ) : ℝ := (1 / (t * (1 - t))) *
  (((-(sukosdLambda / t)) * unpairedShapePDF (y / t)) * pairedShapePDF ((x - y) / (1 - t)) +
    unpairedShapePDF (y / t) * ((-(1 / (1 - t))) * pairedShapePDFDeriv ((x - y) / (1 - t))))
private lemma abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
private lemma mixK_bounds {p_min om_min b_max C_pair C_dpair x : ℝ}
    (hp_min : 0 < p_min) (hom_min : 0 < om_min) (_hb_max : 0 < b_max)
    (hC_pair : ∀ v : ℝ, pairedShapePDF v ≤ C_pair)
    (hC_dpair : ∀ v : ℝ, |pairedShapePDFDeriv v| ≤ C_dpair) :
    ∃ M_K M_Kt M_Ky : ℝ, ∀ {t y : ℝ}, p_min ≤ t → t ≤ 1 → om_min ≤ 1 - t →
      y ∈ Set.Ioo (0 : ℝ) b_max → |mixK t y x| ≤ M_K ∧
      |mixG1 t y x| + |mixG2 t y x| + |mixG3 t y x| ≤ M_Kt ∧ |mixKy t y x| ≤ M_Ky := by
  refine ⟨(1 / (p_min * om_min)) * sukosdLambda * C_pair,
    (2 / (p_min ^ 2 * om_min ^ 2)) * sukosdLambda * C_pair +
      (1 / (p_min * om_min)) * ((sukosdLambda * b_max / p_min ^ 2) * sukosdLambda * C_pair) +
      (1 / (p_min * om_min)) * (sukosdLambda * (((|x| + b_max) / om_min ^ 2) * C_dpair)),
    (1 / (p_min * om_min)) *
      ((sukosdLambda / p_min) * sukosdLambda * C_pair + sukosdLambda * ((1 / om_min) * C_dpair)),
    fun {t y} ht_lo _ h1t_lo hy ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have hlam := sukosdLambda_pos
  have hdiv : ∀ {a A b B : ℝ}, 0 ≤ a → a ≤ A → 0 < B → B ≤ b → a / b ≤ A / B :=
    fun ha haA hB hBb ↦ div_le_div₀ (ha.trans haA) haA hB hBb
  have hinv : |1 / (t * (1 - t))| ≤ 1 / (p_min * om_min) := by
    rw [abs_of_pos (one_div_pos.mpr (mul_pos ht_pos h1t_pos))]
    exact hdiv zero_le_one le_rfl (mul_pos hp_min hom_min) (by nlinarith)
  have hu : |unpairedShapePDF (y / t)| ≤ sukosdLambda := by
    rw [unpairedShapePDF, abs_of_nonneg (exponentialPDFReal_nonneg hlam (y / t))]
    exact exponentialPDFReal_le_rate hlam (y / t)
  have hv : |pairedShapePDF ((x - y) / (1 - t))| ≤ C_pair := by
    have hv_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - t)) :=
      gevShapePDF_nonneg sukosdSigma_pos ((x - y) / (1 - t))
    rw [abs_of_nonneg hv_nn]
    exact hC_pair ((x - y) / (1 - t))
  have hg1_inv : |(t ^ 2 * (1 - t) ^ 2)⁻¹| ≤ (p_min ^ 2 * om_min ^ 2)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos h1t_pos)))]
    simpa only [one_div] using hdiv zero_le_one le_rfl
      (mul_pos (sq_pos_of_pos hp_min) (sq_pos_of_pos hom_min))
      (mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (sq_nonneg _) :
        p_min ^ 2 * om_min ^ 2 ≤ t ^ 2 * (1 - t) ^ 2)
  have hg2_c : |sukosdLambda * y / t ^ 2| ≤ sukosdLambda * b_max / p_min ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hlam.le hy.1.le) (sq_nonneg t))]
    exact hdiv (mul_nonneg hlam.le hy.1.le) (mul_le_mul_of_nonneg_left hy.2.le hlam.le)
      (sq_pos_of_pos hp_min) (by nlinarith)
  have hg3_c : |(x - y) / (1 - t) ^ 2| ≤ (|x| + b_max) / om_min ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos h1t_pos)]
    exact hdiv (abs_nonneg _) ((abs_sub _ _).trans (by
      rw [abs_of_nonneg hy.1.le]; linarith [hy.2])) (sq_pos_of_pos hom_min) (by nlinarith)
  have hky1 : |-(sukosdLambda / t)| ≤ sukosdLambda / p_min := by
    rw [abs_neg, abs_of_nonneg (div_nonneg hlam.le ht_pos.le)]
    exact hdiv hlam.le le_rfl hp_min ht_lo
  have hky2 : |-(1 / (1 - t))| ≤ 1 / om_min := by
    rw [abs_neg, abs_of_nonneg (div_nonneg zero_le_one h1t_pos.le)]
    exact hdiv zero_le_one le_rfl hom_min h1t_lo
  refine ⟨abs_mul_le (abs_mul_le hinv hu) hv, add_le_add (add_le_add
    (by dsimp only [mixG1]; simp only [div_eq_mul_inv]; exact abs_mul_le (abs_mul_le (abs_mul_le
          (by rw [abs_le]; constructor <;> linarith) hg1_inv) hu) hv)
    (abs_mul_le hinv (abs_mul_le (abs_mul_le hg2_c hu) hv)))
    (abs_mul_le hinv (abs_mul_le hu (abs_mul_le hg3_c (hC_dpair _)))),
    abs_mul_le hinv ((abs_add_le _ _).trans (add_le_add
      (abs_mul_le (abs_mul_le hky1 hu) hv)
      (abs_mul_le hu (abs_mul_le hky2 (hC_dpair _)))))⟩
private lemma hasDerivAt_mixK_y {p u x : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : 0 < u)
    (hw : gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < (x - u) / (1 - p)) :
    HasDerivAt (fun r ↦ mixK p r x) (mixKy p u x) u := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  convert ((hasDerivAt_unpairedShapePDF_comp ((hasDerivAt_id u).div_const p)
    (div_pos hu hp.1)).fun_mul ((hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_pos
      sukosdSigma_pos hw).comp u (((hasDerivAt_id u).const_sub x).div_const (1 - p)))).const_mul
    (1 / (p * (1 - p))) using 1
  · ext r; simp only [Function.comp_apply, mixK, pairedShapePDF, id_eq]; ring
  · simp only [Function.comp_apply, mixKy, pairedShapePDF, pairedShapePDFDeriv, id_eq]; ring
private lemma hasDerivAt_mixK_rescaled {x t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hbt : 0 < x - (1 - t) * sukosdV0) :
    let b : ℝ → ℝ := fun r ↦ x - (1 - r) * sukosdV0
    HasDerivAt (fun r ↦ b r * mixK r (b r * s) x) (sukosdV0 * mixK t (b t * s) x +
        b t * (mixKt t (b t * s) x + mixKy t (b t * s) x * (sukosdV0 * s))) t := by
  intro b; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hb_d : HasDerivAt b sukosdV0 t := by
    simpa [b] using (((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const sukosdV0).const_sub x
  have hy_d : HasDerivAt (fun r ↦ b r * s) (sukosdV0 * s) t := hb_d.mul_const s
  have hw_gt : gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < (x - b t * s) / (1 - t) := by
    rw [lt_div_iff₀ h1t]; dsimp only [b, sukosdV0] at hbt ⊢; nlinarith [hs.2]
  refine (hb_d.mul ((((((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub (1 : ℝ))).inv
      (mul_ne_zero ht.1.ne' h1t.ne')).mul (hasDerivAt_unpairedShapePDF_comp
        (hy_d.div (hasDerivAt_id t) ht.1.ne') (div_pos (mul_pos hbt hs.1) ht.1))).mul
      ((hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_pos sukosdSigma_pos hw_gt).comp t
        ((hy_d.const_sub x).div ((hasDerivAt_id t).const_sub (1 : ℝ))
          h1t.ne'))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [mixK, pairedShapePDF]) |>.congr_deriv (by
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.div_apply, Function.comp_apply, id_eq, mul_one,
        mixKt, mixG1, mixG2, mixG3, mixKy, pairedShapePDF, pairedShapePDFDeriv]
      field_simp [ht.1.ne', h1t.ne']; ring))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
private lemma integral_mixH'_eq_zero {p x M_K M_Ky : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : (1 - p) * sukosdV0 < x)
    (hMK : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |mixK p ((x - (1 - p) * sukosdV0) * s) x| ≤ M_K)
    (hMKy : ∀ s ∈ Set.Ioo (0 : ℝ) 1, |mixKy p ((x - (1 - p) * sukosdV0) * s) x| ≤ M_Ky) :
    let b := x - (1 - p) * sukosdV0
    ∫ s in Set.Ioo 0 1, (sukosdV0 * mixK p (b * s) x + b * mixKy p (b * s) x * (sukosdV0 * s)) =
      0 := by
  intro b; have hbp : 0 < b := sub_pos.mpr hx; have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  let H : ℝ → ℝ := fun s ↦ (sukosdV0 * s) * mixK p (b * s) x
  have hH_d : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H
      (sukosdV0 * mixK p (b * s) x + b * mixKy p (b * s) x * (sukosdV0 * s)) s := fun s hs ↦ by
    have hw : gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < (x - b * s) / (1 - p) := by
      rw [lt_div_iff₀ h1p]; dsimp only [b, sukosdV0] at hbp ⊢; nlinarith [hs.2]
    refine (((hasDerivAt_id s).const_mul sukosdV0).mul ((hasDerivAt_mixK_y hp (mul_pos hbp hs.1)
      hw).comp s ((hasDerivAt_id s).const_mul b))).congr_deriv ?_
    simp only [id_eq, mul_one, Function.comp_apply]; ring
  have hH_0 : Tendsto H (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by simpa using (continuous_id.tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).const_mul (|sukosdV0| * M_K))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
          rw [Real.norm_eq_abs]; dsimp only [H]; rw [mul_right_comm]
          exact abs_mul_le (abs_mul_le le_rfl (hMK s hs)) (by rw [abs_of_pos hs.1])))
  have hH_1 : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    have h1s : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    have h1s_gt : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨h1s, eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ sub_pos.mpr hs⟩
    have hpair_lim : Tendsto (fun s : ℝ ↦ pairedShapePDF ((x - b * s) / (1 - p)))
        (𝓝[<] 1) (𝓝 0) :=
      (tendsto_gevShapePDF_nhdsGT_zero.comp ((tendsto_mul_nhdsGT_zero (div_pos hbp h1p)).comp
        h1s_gt)).congr fun s ↦ by
          dsimp only [Function.comp_apply, b]; congr 1; field_simp [h1p.ne']; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (by simpa only [mul_zero] using
        hpair_lim.const_mul (|sukosdV0| * ((1 / (p * (1 - p))) * sukosdLambda)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hinv_pos : 0 < 1 / (p * (1 - p)) := one_div_pos.mpr (mul_pos hp.1 h1p)
    rw [Real.norm_eq_abs]; dsimp only [H, mixK, unpairedShapePDF, pairedShapePDF]
    simp only [← mul_assoc]
    refine abs_mul_le (abs_mul_le (abs_mul_le ?_ (by rw [abs_of_pos hinv_pos]))
      (by rw [abs_of_nonneg (exponentialPDFReal_nonneg sukosdLambda_pos _)]
          exact exponentialPDFReal_le_rate sukosdLambda_pos _))
      (by rw [abs_of_nonneg (gevShapePDF_nonneg sukosdSigma_pos _)])
    rw [abs_mul, abs_of_pos hs.1]; nlinarith [abs_nonneg sukosdV0, hs.2]
  have hH'_int : IntegrableOn
      (fun s ↦ sukosdV0 * mixK p (b * s) x + b * mixKy p (b * s) x * (sukosdV0 * s))
      (Set.Ioc 0 1) :=
    (integrableOn_Ioo_of_abs_le (M := |sukosdV0| * M_K + b * M_Ky * |sukosdV0|)
      (by dsimp only [mixK, mixKy, pairedShapePDF, pairedShapePDFDeriv]; fun_prop) fun s hs ↦
      (abs_add_le _ _).trans (add_le_add (abs_mul_le le_rfl (hMK s hs))
        (abs_mul_le (abs_mul_le (by rw [abs_of_pos hbp]) (hMKy s hs)) (by
          rw [abs_mul, abs_of_pos hs.1]; nlinarith [abs_nonneg sukosdV0, hs.2])))).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have h_it := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hH_d
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hH'_int) hH_0 hH_1
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, sub_zero] at h_it
/-- Leibniz differentiation under the integral sign for `sukosdMixturePDF` on $p \in (0, 1)$ and
$x > (1 - p)(\mu - \sigma/\xi)$ (lines 498–504 of `DeconvolvingRNA.tex`). -/
theorem hasDerivAt_sukosdMixturePDF {p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < x) :
    HasDerivAt (fun t ↦ sukosdMixturePDF t x) (sukosdMixturePDFDeriv p x) p := by
  let b : ℝ → ℝ := fun t ↦ x - (1 - t) * sukosdV0; have hbp : 0 < b p := sub_pos.mpr hx
  obtain ⟨_, _, hC_pair⟩ := gevShapePDF_le_bound (μ := sukosdMu) sukosdXi_pos sukosdSigma_pos
  obtain ⟨_, _, hC_dpair⟩ :=
    gevShapePDFDeriv_abs_le_bound (μ := sukosdMu) sukosdXi_pos sukosdSigma_pos
  obtain ⟨M_K, M_Kt, M_Ky, h_raw⟩ := mixK_bounds (x := x) (div_pos hp.1 zero_lt_two)
    (div_pos (sub_pos.mpr hp.2) zero_lt_two) (mul_pos zero_lt_two hbp) hC_pair hC_dpair
  have hp_mem_ioo : p ∈ Set.Ioo (p / 2) ((p + 1) / 2) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h_nhds_cond : ∀ᶠ t in 𝓝 p,
      t ∈ Set.Ioo (p / 2) ((p + 1) / 2) ∧ b p / 2 < b t ∧ b t < 2 * b p :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds hp_mem_ioo)
      (Filter.Eventually.and
        ((by dsimp [b]; fun_prop : Continuous b).continuousAt.eventually
          (lt_mem_nhds (by linarith : b p / 2 < b p)))
        ((by dsimp [b]; fun_prop : Continuous b).continuousAt.eventually
          (gt_mem_nhds (by linarith : b p < 2 * b p))))
  rcases Metric.nhds_basis_ball.eventually_iff.mp h_nhds_cond with ⟨δ, hδ_pos, hδ_mem⟩
  have hpB : p ∈ Metric.ball p δ := Metric.mem_ball_self hδ_pos
  have hbnd : ∀ t ∈ Metric.ball p δ, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      |mixK t (b t * s) x| ≤ M_K ∧
      |mixG1 t (b t * s) x| + |mixG2 t (b t * s) x| + |mixG3 t (b t * s) x| ≤ M_Kt ∧
      |mixKy t (b t * s) x| ≤ M_Ky := fun t ht s hs ↦ by
    obtain ⟨ht_ioo, hbt_lo, hbt_hi⟩ := hδ_mem ht
    exact h_raw ht_ioo.1.le (by linarith [hp.2, ht_ioo.2]) (by linarith [ht_ioo.2])
      ⟨mul_pos (by linarith) hs.1, by nlinarith [hs.2]⟩
  let F : ℝ → ℝ → ℝ := fun t s ↦ b t * mixK t (b t * s) x
  let F' : ℝ → ℝ → ℝ := fun t s ↦ sukosdV0 * mixK t (b t * s) x +
      b t * (mixKt t (b t * s) x + mixKy t (b t * s) x * (sukosdV0 * s))
  obtain ⟨hF'_int, h_deriv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds p hδ_pos)
    (eventually_of_mem (Metric.ball_mem_nhds p hδ_pos) fun t _ ↦
      (by dsimp only [F, mixK, pairedShapePDF]; fun_prop : Measurable (F t)).aestronglyMeasurable)
    (integrableOn_Ioo_of_abs_le (M := 2 * b p * M_K)
      (by dsimp only [F, mixK, pairedShapePDF]; fun_prop) fun s hs ↦ abs_mul_le
      (by rw [abs_of_pos hbp]; exact (hδ_mem hpB).2.2.le) (hbnd p hpB s hs).1)
    (by dsimp only [F', mixK, mixKt, mixG1, mixG2, mixG3, mixKy, pairedShapePDF,
          pairedShapePDFDeriv]; fun_prop : Measurable (F' p)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs t ht ↦ by
      obtain ⟨_, _, hbt_hi⟩ := hδ_mem ht; obtain ⟨hK_l, hKt_sum, hKy_l⟩ := hbnd t ht s hs
      rw [Real.norm_eq_abs]; dsimp only [F']
      refine (abs_add_le _ _).trans (add_le_add (abs_mul_le le_rfl hK_l)
        (abs_mul_le (by rw [abs_of_pos (by linarith [(hδ_mem ht).2.1])]; exact hbt_hi.le)
          ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans hKt_sum))
            (abs_mul_le hKy_l (by
              rw [abs_mul, abs_of_pos hs.1]; nlinarith [abs_nonneg sukosdV0, hs.2])))))))
    (integrableOn_const (C := |sukosdV0| * M_K + 2 * b p * (M_Kt + M_Ky * |sukosdV0|))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs t ht ↦ by
      obtain ⟨ht_ioo, hbt_lo, _⟩ := hδ_mem ht
      exact hasDerivAt_mixK_rescaled
        ⟨by linarith [hp.1, ht_ioo.1], by linarith [hp.2, ht_ioo.2]⟩ hs (by linarith))
  have h_kt_int : IntegrableOn (fun s ↦ b p * mixKt p (b p * s) x) (Set.Ioo 0 1) :=
    integrableOn_Ioo_of_abs_le (M := b p * M_Kt)
      (by dsimp only [mixKt, mixG1, mixG2, mixG3, pairedShapePDF, pairedShapePDFDeriv]; fun_prop)
      fun s hs ↦ abs_mul_le (by rw [abs_of_pos hbp])
        ((abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (hbnd p hpB s hs).2.1))
  have h_param_eq :
      (∫ s in Set.Ioo 0 1, b p * mixKt p (b p * s) x) = sukosdMixturePDFDeriv p x := by
    rw [← setIntegral_Ioo_rescaled hbp (fun y ↦ mixKt p y x)]
    have hle : ∀ y ∈ Set.Ioo 0 (b p), |mixG1 p y x| + |mixG2 p y x| + |mixG3 p y x| ≤ M_Kt :=
      fun y hy ↦ by simpa [mul_div_cancel₀ y hbp.ne'] using
        (hbnd p hpB (y / b p) ⟨div_pos hy.1 hbp, (div_lt_one hbp).mpr hy.2⟩).2.1
    have hi : ∀ (g : ℝ → ℝ), Measurable g → (∀ y ∈ Set.Ioo 0 (b p), |g y| ≤ M_Kt) →
        IntegrableOn g (Set.Ioo 0 (b p)) := fun _ hm hb ↦ integrableOn_Ioo_of_abs_le hm hb
    have hi1 := hi (fun y ↦ mixG1 p y x) (by unfold mixG1 pairedShapePDF; fun_prop) fun y hy ↦ by
      have := hle y hy; linarith [abs_nonneg (mixG2 p y x), abs_nonneg (mixG3 p y x)]
    have hi2 := hi (fun y ↦ mixG2 p y x) (by unfold mixG2 pairedShapePDF; fun_prop) fun y hy ↦ by
      have := hle y hy; linarith [abs_nonneg (mixG1 p y x), abs_nonneg (mixG3 p y x)]
    have hi3 := hi (fun y ↦ mixG3 p y x)
      (by unfold mixG3 pairedShapePDFDeriv; fun_prop) fun y hy ↦ by
        have := hle y hy; linarith [abs_nonneg (mixG1 p y x), abs_nonneg (mixG2 p y x)]
    change ∫ y in Set.Ioo 0 (b p), ((fun y ↦ mixG1 p y x) + (fun y ↦ mixG2 p y x)) y +
      mixG3 p y x = _
    rw [integral_add (hi1.add hi2) hi3]; simp only [Pi.add_apply]; rw [integral_add hi1 hi2]
    dsimp only [mixG1, mixG2, mixG3, sukosdMixturePDFDeriv, b, sukosdV0, pairedShapePDFDeriv]
    simp_rw [mul_assoc, integral_const_mul]
  have hF'_split : F' p = fun s ↦ (sukosdV0 * mixK p (b p * s) x +
      b p * mixKy p (b p * s) x * (sukosdV0 * s)) + b p * mixKt p (b p * s) x := by
    ext s; dsimp [F']; ring
  have h_diff_int : IntegrableOn
      (fun s ↦ sukosdV0 * mixK p (b p * s) x + b p * mixKy p (b p * s) x * (sukosdV0 * s))
      (Set.Ioo 0 1) := by
    rw [IntegrableOn]
    convert (hF'_split ▸ hF'_int).sub h_kt_int using 1
    ext s; simp [Pi.sub_apply]
  rw [show ∫ s in Set.Ioo 0 1, F' p s = sukosdMixturePDFDeriv p x by
    rw [hF'_split, integral_add h_diff_int h_kt_int,
      integral_mixH'_eq_zero hp hx (fun s hs ↦ (hbnd p hpB s hs).1)
        (fun s hs ↦ (hbnd p hpB s hs).2.2), zero_add, h_param_eq]] at h_deriv_int
  refine h_deriv_int.congr_of_eventuallyEq
    (eventuallyEq_of_mem (Metric.ball_mem_nhds p hδ_pos) fun t ht ↦ ?_)
  obtain ⟨ht_ioo, hbt_lo, _⟩ := hδ_mem ht
  have ht01 : t ∈ Set.Ioo 0 1 := ⟨by linarith [hp.1, ht_ioo.1], by linarith [hp.2, ht_ioo.2]⟩
  change shapeMixturePDF (exponentialPDFReal sukosdLambda)
    (gevShapePDF sukosdXi sukosdSigma sukosdMu) t x = _
  rw [shapeMixturePDF_eq_setIntegral_Ioo ht01 sukosdLambda_pos sukosdXi_pos sukosdSigma_pos]
  exact setIntegral_Ioo_rescaled (by dsimp only [b, sukosdV0] at hbp hbt_lo; linarith)
    (fun y ↦ mixK t y x)
/-- Exact derivative $\frac{\partial}{\partial p} g(x, p) = \mathrm{sukosdMixturePDFDeriv}(p, x)$
for $p \in (0, 1)$ and $x > (1 - p)(\mu - \sigma/\xi)$. -/
theorem deriv_sukosdMixturePDF_eq {p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < x) :
    deriv (fun t ↦ sukosdMixturePDF t x) p = sukosdMixturePDFDeriv p x :=
  (hasDerivAt_sukosdMixturePDF hp hx).deriv
/-- Reparametrization invariance of Fisher information under $t \mapsto 1 - t$
(line 484 of `DeconvolvingRNA.tex`). -/
theorem fisherInfo_comp_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {p : ℝ} {u : Lp ℝ 2 (P (1 - p))} (hP : HasScoreAt P (1 - p) u) :
    fisherInfo (fun t ↦ P (1 - t)) p = fisherInfo P (1 - p) := by
  rw [hP.fisherInfo_comp_hasDerivAt ((hasDerivAt_id p).const_sub 1)]; norm_num
/-- Single-sample Cramér–Rao variance lower bound $\mathrm{Var}_{P_p}(T) \ge 1 / I(p)$ for any
locally unbiased estimator $T$ (line 474 of `DeconvolvingRNA.tex`). -/
theorem cramerRao_single {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {p : ℝ} {u : Lp ℝ 2 (P p)} (hP : HasScoreAt P p u)
    {T : Ω → ℝ} (hT_meas : Measurable T) (hT_lp : ∀ᶠ t in 𝓝 p, MemLp T 2 (P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(P t)) p)
    (hunb : ∀ᶠ t in 𝓝 p, ∫ x, T x ∂(P t) = t) :
    1 / (fisherInfo P p).toReal ≤ variance T (P p) :=
  hP.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
/-- $n$-sample i.i.d. Cramér–Rao variance lower bound
$\mathrm{Var}_{P_p^{\otimes n}}(T) \ge \frac{1}{n I(p)}$ for any locally unbiased estimator $T$
(line 478 of `DeconvolvingRNA.tex`). -/
theorem cramerRao_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {p : ℝ} {u : Lp ℝ 2 (P p)} (hP : HasScoreAt P p u)
    (n : ℕ) {T : (Fin n → Ω) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 p, MemLp T 2 (Measure.pi fun _ : Fin n ↦ P t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t)) p)
    (hunb : ∀ᶠ t in 𝓝 p, ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ P t) = t) :
    1 / ((n : ℝ) * (fisherInfo P p).toReal) ≤ variance T (Measure.pi fun _ : Fin n ↦ P p) := by
  have hcr := (hP.pi (ι := Fin n)).inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  rwa [hP.fisherInfo_pi, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hcr
/-- Two-orientation $(k, \ell)$ Cramér–Rao variance lower bound
$\mathrm{Var}(T) \ge \frac{1}{k I(p) + \ell I(1 - p)}$ for $k$ positions with law $P_p$ and
$\ell$ positions with law $P_{1 - p}$ (line 484 of `DeconvolvingRNA.tex`). -/
theorem cramerRao_two_orientation {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {p : ℝ} {u₁ : Lp ℝ 2 (P p)} {u₂ : Lp ℝ 2 (P (1 - p))}
    (hP₁ : HasScoreAt P p u₁) (hP₂ : HasScoreAt P (1 - p) u₂) (k ℓ : ℕ)
    {T : (Fin k → Ω) × (Fin ℓ → Ω) → ℝ} (hT_meas : Measurable T) (hT_lp : ∀ᶠ t in 𝓝 p, MemLp T 2
      ((Measure.pi fun _ : Fin k ↦ P t).prod (Measure.pi fun _ : Fin ℓ ↦ P (1 - t))))
    (hT_cont : ContinuousAt (fun t ↦ ∫ z, T z ^ 2 ∂
      ((Measure.pi fun _ : Fin k ↦ P t).prod (Measure.pi fun _ : Fin ℓ ↦ P (1 - t)))) p)
    (hunb : ∀ᶠ t in 𝓝 p, ∫ z, T z ∂
      ((Measure.pi fun _ : Fin k ↦ P t).prod (Measure.pi fun _ : Fin ℓ ↦ P (1 - t))) = t) :
    1 / ((k : ℝ) * (fisherInfo P p).toReal + (ℓ : ℝ) * (fisherInfo P (1 - p)).toReal) ≤ variance T
        ((Measure.pi fun _ : Fin k ↦ P p).prod (Measure.pi fun _ : Fin ℓ ↦ P (1 - p))) := by
  have hP₂_rev := hP₂.comp_hasDerivAt ((hasDerivAt_id p).const_sub 1)
  have hcr := ((hP₁.pi (ι := Fin k)).prod
    (hP₂_rev.pi (ι := Fin ℓ))).inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  rwa [(hP₁.pi (ι := Fin k)).fisherInfo_prod (hP₂_rev.pi (ι := Fin ℓ)), hP₁.fisherInfo_pi,
    hP₂_rev.fisherInfo_pi, Fintype.card_fin, Fintype.card_fin, fisherInfo_comp_one_sub hP₂,
    ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) hP₁.fisherInfo_ne_top)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top ℓ) hP₂.fisherInfo_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hcr
private lemma hasScoreAt_transfer_nhds {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : ℝ → Measure Ω₁} {Q : ℝ → Measure Ω₂} {p : ℝ} {u : Lp ℝ 2 (P p)}
    (hP : HasScoreAt P p u) (e : Ω₁ ≃ᵐ Ω₂) (h_fam : (fun t ↦ (P t).map e) =ᶠ[𝓝 p] Q) :
    ∃ w : Lp ℝ 2 (Q p), HasScoreAt Q p w ∧ fisherInfo Q p = fisherInfo P p := by
  have hP₀ := hP.isProbabilityMeasure
  have hmp : MeasurePreserving e.symm ((P p).map e) (P p) := ⟨e.symm.measurable,
    by rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
  let w := Lp.compMeasurePreserving e.symm hmp u
  have hw_score : HasScoreAt (fun t ↦ (P t).map e) p w := by
    refine hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩
    · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
      have : IsProbabilityMeasure (P (p + t)) := ht; exact inferInstance
    · refine hP.tendsto_dqmRemainderSq.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
      have : IsProbabilityMeasure (P (p + t)) := ht; let μ := P p + P (p + t)
      have hmap_add : (P p).map e + (P (p + t)).map e = μ.map e :=
        (Measure.map_add (P p) (P (p + t)) e.measurable).symm
      congr 1; simp only [dqmRemainderSq_def]
      rw [hmap_add, integral_map e.measurable.aemeasurable (hmap_add ▸
        integrable_dqmIntegrand ((P p).map e) ((P (p + t)).map e) t w).aestronglyMeasurable]
      have hw_comp : (fun x ↦ w (e x)) =ᵐ[P p] u := by
        filter_upwards [(ae_map_iff e.measurable.aemeasurable (measurableSet_eq_fun w.1.measurable
          (u.1.measurable.comp e.symm.measurable))).mp
          (Lp.coeFn_compMeasurePreserving u hmp)] with x hx; simpa using hx
      refine integral_congr_ae ?_; filter_upwards [e.measurableEmbedding.rnDeriv_map (P p) μ,
        e.measurableEmbedding.rnDeriv_map (P (p + t)) μ,
        Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp] with x hPx hQx hwx
      rw [hPx, hQx]; dsimp only [μ]; by_cases h0 : (P p).rnDeriv (P p + P (p + t)) x = 0
      · simp [h0, Real.sq_sqrt ENNReal.toReal_nonneg]
      · simp [hwx h0]
  have h_eq : (P p).map e = Q p := h_fam.self_of_nhds
  exact ⟨h_eq ▸ w, (hasScoreAt_congr_nhds h_fam h_eq w).mp hw_score, by
    rw [← fisherInfo_congr_nhds h_fam, hw_score.fisherInfo_eq, hP.fisherInfo_eq,
      Lp.norm_compMeasurePreserving u hmp]⟩
private lemma hasScoreAt_pi_hetero_fin {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} :
    ∀ (n : ℕ) (Q : Fin n → ℝ → Measure Ω) (u : ∀ i : Fin n, Lp ℝ 2 (Q i p)),
      (∀ i : Fin n, HasScoreAt (Q i) p (u i)) → ∃ w : Lp ℝ 2 (Measure.pi fun i : Fin n ↦ Q i p),
        HasScoreAt (fun t ↦ Measure.pi fun i : Fin n ↦ Q i t) p w ∧
        fisherInfo (fun t ↦ Measure.pi fun i : Fin n ↦ Q i t) p = ∑ i : Fin n, fisherInfo (Q i) p
  | 0, Q, _, _ => by
      have : IsProbabilityMeasure (Measure.pi fun i : Fin 0 ↦ Q i p) := ⟨by simp⟩
      have h_fam : (fun _ : ℝ ↦ Measure.pi fun i : Fin 0 ↦ Q i p) =ᶠ[𝓝 p]
          fun t ↦ Measure.pi fun i : Fin 0 ↦ Q i t :=
        Eventually.of_forall fun t ↦ by dsimp only; congr 1; funext i; exact Fin.elim0 i
      refine ⟨0, (hasScoreAt_congr_nhds h_fam rfl 0).mp (HasScoreAt.const _ p), by
        rw [← fisherInfo_congr_nhds h_fam, fisherInfo_const, Finset.univ_eq_empty,
          Finset.sum_empty]⟩
  | n + 1, Q, u, hQ => by
      obtain ⟨w_tail, hw_tail, hfi_tail⟩ := hasScoreAt_pi_hetero_fin n (fun j : Fin n ↦ Q j.succ)
        (fun j : Fin n ↦ u j.succ) (fun j ↦ hQ j.succ)
      obtain ⟨w, hw, hfi⟩ := hasScoreAt_transfer_nhds ((hQ 0).prod hw_tail)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ω) 0).symm
        ((eventually_all.mpr fun i ↦ (hQ i).eventually_nhds_isProbabilityMeasure).mono
          fun s hs ↦ by
            have : ∀ i, IsProbabilityMeasure (Q i s) := hs
            exact ((measurePreserving_piFinSuccAbove (fun i ↦ Q i s) 0).symm).map_eq)
      exact ⟨w, hw, by rw [hfi, (hQ 0).fisherInfo_prod hw_tail, hfi_tail, Fin.sum_univ_succ]⟩
/-- General heterogeneous $m$-class Cramér–Rao variance lower bound
$\mathrm{Var}(T) \ge \left(\sum_{i \in \iota} I_{Q_i}(p)\right)^{-1}$ for any locally unbiased
estimator $T$ (remark on line 486 of `DeconvolvingRNA.tex`). -/
theorem cramerRao_heterogeneous {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {Q : ι → ℝ → Measure Ω} {p : ℝ} {u : ∀ i : ι, Lp ℝ 2 (Q i p)}
    (hQ : ∀ i : ι, HasScoreAt (Q i) p (u i)) {T : (ι → Ω) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 p, MemLp T 2 (Measure.pi fun i : ι ↦ Q i t))
    (hT_cont : ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun i : ι ↦ Q i t)) p)
    (hunb : ∀ᶠ t in 𝓝 p, ∫ x, T x ∂(Measure.pi fun i : ι ↦ Q i t) = t) :
    1 / (∑ i : ι, (fisherInfo (Q i) p).toReal) ≤ variance T (Measure.pi fun i : ι ↦ Q i p) := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨w0, hw0, hfi0⟩ := hasScoreAt_pi_hetero_fin (Fintype.card ι) (fun k ↦ Q (e k))
    (fun k ↦ u (e k)) (fun k ↦ hQ (e k))
  obtain ⟨w, hw, hfi⟩ := hasScoreAt_transfer_nhds hw0
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Ω) e)
    ((eventually_all.mpr fun i ↦ (hQ i).eventually_nhds_isProbabilityMeasure).mono
      fun s hs ↦ by
        have : ∀ i, IsProbabilityMeasure (Q i s) := hs
        exact Measure.pi_map_piCongrLeft e (fun i : ι ↦ Q i s))
  have hcr := hw.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont hunb
  rwa [hfi, hfi0, e.sum_comp (fun i ↦ fisherInfo (Q i) p),
    ENNReal.toReal_sum fun i _ ↦ (hQ i).fisherInfo_ne_top] at hcr

end LeibnizScoreAndCramerRao

end Papers.arxiv_1801_03055
