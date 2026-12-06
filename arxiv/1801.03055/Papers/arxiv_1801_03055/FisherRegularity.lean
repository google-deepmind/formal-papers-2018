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

public import Papers.arxiv_1801_03055.ShapeConvolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Cumulative-Moment Reduction of SHAPE Fisher Information

Establishes the exact one-dimensional cumulative-moment representation of `shapeFisherInfo (1 / 2)`
via integration by parts for the Sükösd et al. SHAPE reactivity mixture family at `p = 1 / 2`,
corresponding to Section 5.2 (Eq. (7)) of Greenwood and Heitsch (`arXiv:1801.03055v2`).

## Main declarations

- `sukosdLeftEndpoint`, `sukosdM0`, `sukosdD`, `sukosdN`, `sukosdFisherIntegrand1D`: left support
  endpoint $v_0 = \mu - \sigma / \xi$, decaying cumulative moments
  $\widetilde{M}_0(t) = \int_{v_0}^t e^{-\lambda(t - v)} f_{\mathrm{pair}}(v)\,dv$,
  $\widetilde{D}(t) = \int_{v_0}^t (4\lambda(t - v) - 2 - 2\lambda t)
  e^{-\lambda(t - v)} f_{\mathrm{pair}}(v)\,dv$, numerator $\widetilde{N}(t)$, and the 1D Fisher
  information integrand.
- `sukosdLeftEndpoint_mem_Ioo`, `sukosdM0_nonneg`, `sukosdM0_pos_of_gt`, `sukosdM0_eq_zero_of_le`:
  support localization and strict positivity of $\widetilde{M}_0(t)$ on `(sukosdLeftEndpoint, ∞)`.
- `sukosdMixturePDF_half_eq_sukosdM0`, `sukosdMixturePDFDeriv_half_eq_sukosdN`,
  `shapeFisherInfo_half_eq_integral_Ioi`: exact integration-by-parts identities reducing
  `shapeFisherInfo (1 / 2)` to a one-dimensional integral over `(sukosdLeftEndpoint, ∞)`.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2 (lines 468–518):
  Eq. (7), lines 494–505 (`sukosdMixturePDF_half_eq_sukosdM0`,
  `sukosdMixturePDFDeriv_half_eq_sukosdN`, `shapeFisherInfo_half_eq_integral_Ioi`).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section CumulativeMomentsAndReduction

/-- Left support endpoint `sukosdLeftEndpoint = sukosdMu - sukosdSigma / sukosdXi` of the Sükösd et
al. center-paired GEV density. -/
@[expose] noncomputable def sukosdLeftEndpoint : ℝ :=
  gevLeftEndpoint sukosdXi sukosdSigma sukosdMu

/-- Unfolding equation for `sukosdLeftEndpoint`. -/
theorem sukosdLeftEndpoint_def :
    sukosdLeftEndpoint = gevLeftEndpoint sukosdXi sukosdSigma sukosdMu := rfl

private lemma sukosdLambda_pos' : 0 < sukosdLambda := by norm_num[sukosdLambda_def]
private lemma sukosdXi_pos' : 0 < sukosdXi := by norm_num[sukosdXi_def]
private lemma sukosdSigma_pos' : 0 < sukosdSigma := by norm_num[sukosdSigma_def]

/-- The Sükösd et al. left endpoint satisfies `-3 / 100 < sukosdLeftEndpoint < -1 / 40`. -/
theorem sukosdLeftEndpoint_mem_Ioo : sukosdLeftEndpoint ∈ Set.Ioo (-3 / 100 : ℝ) (-1 / 40) := by
  refine ⟨?_, gevLeftEndpoint_sukosd_lt⟩
  have h := abs_gevLeftEndpoint_sukosd_sub
  rw [abs_sub_lt_iff] at h
  dsimp only[sukosdLeftEndpoint]
  linarith [h.1, h.2]

/-- Decaying zeroth moment
$\widetilde{M}_0(t) = \int_{v_0}^t e^{-\lambda(t - v)} f_{\mathrm{pair}}(v)\,dv$. -/
@[expose] noncomputable def sukosdM0 (t : ℝ) : ℝ :=
  ∫ v in Set.Ioc sukosdLeftEndpoint t,
    Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v

/-- Unfolding equation for `sukosdM0`. -/
theorem sukosdM0_def (t : ℝ) :
    sukosdM0 t = ∫ v in Set.Ioc sukosdLeftEndpoint t,
      Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := rfl

/-- Decaying first-moment difference
$\widetilde{D}(t) = \int_{v_0}^t (4\lambda(t - v) - 2 - 2\lambda t)
e^{-\lambda(t - v)} f_{\mathrm{pair}}(v)\,dv$. -/
@[expose] noncomputable def sukosdD (t : ℝ) : ℝ :=
  ∫ v in Set.Ioc sukosdLeftEndpoint t,
    (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
      Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v

/-- Unfolding equation for `sukosdD`. -/
theorem sukosdD_def (t : ℝ) :
    sukosdD t = ∫ v in Set.Ioc sukosdLeftEndpoint t,
      (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := rfl

/-- Scaled derivative numerator $\widetilde{N}(t) = 2 t f_{\mathrm{pair}}(t) + \widetilde{D}(t)$
at $p = 1/2$. -/
@[expose] noncomputable def sukosdN (t : ℝ) : ℝ :=
  2 * t * pairedShapePDF t + sukosdD t

/-- Unfolding equation for `sukosdN`. -/
theorem sukosdN_def (t : ℝ) :
    sukosdN t = 2 * t * pairedShapePDF t + sukosdD t := rfl

/-- One-dimensional Fisher information integrand in the $t = 2x$ coordinate at $p = 1/2$:
$\lambda \widetilde{N}(t)^2 / \widetilde{M}_0(t)$ on $\{t : \widetilde{M}_0(t) > 0\}$ and $0$
elsewhere. -/
@[expose] noncomputable def sukosdFisherIntegrand1D (t : ℝ) : ℝ :=
  if 0 < sukosdM0 t then sukosdLambda * sukosdN t ^ 2 / sukosdM0 t else 0

/-- Unfolding equation for `sukosdFisherIntegrand1D`. -/
theorem sukosdFisherIntegrand1D_def (t : ℝ) :
    sukosdFisherIntegrand1D t =
      if 0 < sukosdM0 t then sukosdLambda * sukosdN t ^ 2 / sukosdM0 t else 0 := rfl

private lemma rpow_mul_exp_neg_le' {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    u ^ α * Real.exp (-u) ≤ 1 + ((Nat.ceil α).factorial : ℝ) := by
  by_cases hu1 : u ≤ 1
  · have := Real.rpow_le_one hu.le hu1 hα.le
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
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

private lemma pairedShapePDF_le_bound : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, pairedShapePDF v ≤ C := by
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos'; have hσ : 0 < σ := sukosdSigma_pos'
  refine ⟨(1 / σ) * (1 + ((Nat.ceil (ξ + 1)).factorial : ℝ)), by positivity, fun v ↦ ?_⟩
  rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with hz
  · set z := 1 + ξ * ((v - μ) / σ)
    rw [show z ^ (-1 - 1 / ξ) = (z ^ (-1 / ξ)) ^ (ξ + 1) by
      rw [← Real.rpow_mul hz.le]; congr 1; field_simp [hξ.ne']; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (rpow_mul_exp_neg_le' (by linarith) (Real.rpow_pos_of_pos hz _))
      (by positivity)
  · positivity

private lemma gevShapePDFDeriv_abs_le' :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤ C := by
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos'; have hσ : 0 < σ := sukosdSigma_pos'
  refine ⟨(1 / σ ^ 2) * ((1 + ((Nat.ceil (2 * ξ + 2)).factorial : ℝ)) +
    (ξ + 1) * (1 + ((Nat.ceil (2 * ξ + 1)).factorial : ℝ))), by positivity, fun v ↦ ?_⟩
  rw [gevShapePDFDeriv_def, gevShapePDF_def]; split_ifs with hz
  · set z := 1 + ξ * ((v - μ) / σ); set u := z ^ (-1 / ξ)
    have hu := Real.rpow_pos_of_pos hz (-1 / ξ)
    have hpow : z ^ (-1 - 1 / ξ) / z = u ^ (2 * ξ + 1) := by
      dsimp only[u]; rw [← Real.rpow_sub_one hz.ne', ← Real.rpow_mul hz.le]
      congr 1; field_simp [hξ.ne']; ring
    rw [show ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z)) =
        (1 / σ ^ 2) *
          (u ^ (2 * ξ + 2) * Real.exp (-u) - (ξ + 1) * (u ^ (2 * ξ + 1) * Real.exp (-u)))
      by rw [show 2 * ξ + 2 = (2 * ξ + 1) + 1 by ring, @Real.rpow_add_one u hu.ne' (2 * ξ + 1),
        ← hpow]; field_simp [hσ.ne', hz.ne'],
      abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hσ))]
    have hle1 := rpow_mul_exp_neg_le' (by linarith : 0 < 2 * ξ + 2) hu
    have hle2 := rpow_mul_exp_neg_le' (by linarith : 0 < 2 * ξ + 1) hu
    have h1_nn : 0 ≤ u ^ (2 * ξ + 2) * Real.exp (-u) := by positivity
    have h2_nn : 0 ≤ u ^ (2 * ξ + 1) * Real.exp (-u) := by positivity
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_of_nonneg h1_nn, abs_mul, abs_of_pos (by linarith), abs_of_nonneg h2_nn]
    nlinarith
  · rw [abs_zero]; positivity

@[fun_prop] private lemma measurable_gevShapePDFDeriv' :
    Measurable (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) := by
  have hz : Measurable (fun v : ℝ ↦ 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)) := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const hz)
    ((measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu).mul
      (((hz.pow_const (-1 / sukosdXi)).sub measurable_const).div (measurable_const.mul hz)))
    measurable_const

private lemma integrable_pairedShapePDF : Integrable pairedShapePDF := by
  have h1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_pos' sukosdSigma_pos'
  by_contra hnot
  rw [pairedShapePDF_def] at hnot; rw [integral_undef hnot] at h1
  norm_num at h1

private lemma integrableOn_exp_mul_pairedShapePDF (t : ℝ) :
    IntegrableOn (fun v ↦ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  refine integrable_pairedShapePDF.integrableOn.mono' ?_ ?_
  · rw [pairedShapePDF_def]
    exact ((Real.measurable_exp.comp (by fun_prop)).mul
      (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
    rw [pairedShapePDF_def]; rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (gevShapePDF_nonneg (ξ := sukosdXi) (μ := sukosdMu) sukosdSigma_pos' v))]
    have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos'.le (sub_nonneg.mpr hv.2)))
    nlinarith [gevShapePDF_nonneg (ξ := sukosdXi) (μ := sukosdMu) sukosdSigma_pos' v]

private lemma abs_le_of_mem_Ioc_leftEndpoint {t v : ℝ}
    (hv : v ∈ Set.Ioc sukosdLeftEndpoint t) :
    |v| ≤ |t| + |sukosdLeftEndpoint| ∧ |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
  have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := by
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2, neg_abs_le t, le_abs_self t,
      neg_abs_le sukosdLeftEndpoint, le_abs_self sukosdLeftEndpoint]
  have hsub0 : |t - v| ≤ |t| + |v| := by simpa[zero_sub, abs_neg] using abs_sub_le t 0 v
  exact ⟨hv_abs, by linarith⟩

private lemma integrableOn_mul_exp_mul_pairedShapePDF (t : ℝ) {f : ℝ → ℝ} (C : ℝ) (hC : 0 ≤ C)
    (hf_meas : Measurable f) (hf_le : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t, |f v| ≤ C) :
    IntegrableOn (fun v ↦ f v * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  refine (integrable_pairedShapePDF.const_mul C).integrableOn.mono' ?_ ?_
  · rw [pairedShapePDF_def]
    exact ((hf_meas.mul (Real.measurable_exp.comp (by fun_prop))).mul
      (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
    rw [pairedShapePDF_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (gevShapePDF_nonneg (ξ := sukosdXi) (μ := sukosdMu) sukosdSigma_pos' v)]
    have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos'.le (sub_nonneg.mpr hv.2)))
    have hfv := hf_le v hv
    have hfp := gevShapePDF_nonneg (ξ := sukosdXi) (μ := sukosdMu) sukosdSigma_pos' v
    calc
      |f v| * Real.exp (-(sukosdLambda * (t - v))) * gevShapePDF sukosdXi sukosdSigma sukosdMu v
          ≤ C * 1 * gevShapePDF sukosdXi sukosdSigma sukosdMu v := by gcongr
      _ = C * gevShapePDF sukosdXi sukosdSigma sukosdMu v := by ring

private lemma integrableOn_D_integrand (t : ℝ) :
    IntegrableOn (fun v ↦ (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
  let C : ℝ := 4 * sukosdLambda * (2 * |t| + |sukosdLeftEndpoint|) + 2 + 2 * sukosdLambda * |t|
  refine integrableOn_mul_exp_mul_pairedShapePDF t C
    (by dsimp [C]; positivity [sukosdLambda_pos']) (by fun_prop) fun v hv ↦ ?_
  have htv : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint hv).2
  have h1 : |4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t| ≤
      |4 * sukosdLambda * (t - v)| + 2 + |2 * sukosdLambda * t| := by
    calc
      |4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t|
          ≤ |4 * sukosdLambda * (t - v) - 2| + |2 * sukosdLambda * t| := abs_sub _ _
      _ ≤ (|4 * sukosdLambda * (t - v)| + |(2 : ℝ)|) + |2 * sukosdLambda * t| := by
          gcongr; exact abs_sub _ _
      _ = |4 * sukosdLambda * (t - v)| + 2 + |2 * sukosdLambda * t| := by norm_num
  rw [abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos sukosdLambda_pos'] at h1
  dsimp only [C]
  nlinarith [sukosdLambda_pos']

/-- Nonnegativity of `sukosdM0 t` for all `t : ℝ`. -/
theorem sukosdM0_nonneg (t : ℝ) : 0 ≤ sukosdM0 t :=
  setIntegral_nonneg measurableSet_Ioc fun v _ ↦
    mul_nonneg (Real.exp_pos _).le
      (gevShapePDF_nonneg (ξ := sukosdXi) (μ := sukosdMu) sukosdSigma_pos' v)

/-- Strict positivity of `sukosdM0 t` for all `t > sukosdLeftEndpoint`. -/
theorem sukosdM0_pos_of_gt {t : ℝ} (ht : sukosdLeftEndpoint < t) : 0 < sukosdM0 t := by
  unfold sukosdM0
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun v _ ↦ by
      rw [pairedShapePDF_def]
      exact mul_nonneg (Real.exp_pos _).le
        (gevShapePDF_nonneg (ξ := sukosdXi) (μ := sukosdMu) sukosdSigma_pos' v))
    (integrableOn_exp_mul_pairedShapePDF t)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc sukosdLeftEndpoint t) fun v hv ↦ ?_)
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)
  · rw [pairedShapePDF_def]
    refine ⟨Function.mem_support.mpr (mul_pos (Real.exp_pos _)
      (gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_pos' sukosdSigma_pos' hv.1)).ne', hv⟩

/-- Vanishing of `sukosdM0 t` for `t ≤ sukosdLeftEndpoint`. -/
theorem sukosdM0_eq_zero_of_le {t : ℝ} (ht : t ≤ sukosdLeftEndpoint) : sukosdM0 t = 0 := by
  rw [sukosdM0, Set.Ioc_eq_empty_of_le ht, setIntegral_empty]

/-- Exact representation `sukosdMixturePDF (1 / 2) x = 2 * sukosdLambda * sukosdM0 (2 * x)`
for all `x : ℝ`. -/
theorem sukosdMixturePDF_half_eq_sukosdM0 (x : ℝ) :
    sukosdMixturePDF (1 / 2) x = 2 * sukosdLambda * sukosdM0 (2 * x) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def]
  unfold sukosdM0
  rw [shapeMixturePDF_eq_v_integral hp sukosdLambda_pos' sukosdXi_pos' sukosdSigma_pos',
    ← integral_const_mul, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1 with v
  by_cases hv1 : sukosdLeftEndpoint < v
  · by_cases hv2 : v ≤ 2 * x
    · have hmem : v ∈ Set.Ioc sukosdLeftEndpoint (2 * x) := ⟨hv1, hv2⟩
      have hu : 0 ≤ (x - (1 - 1 / 2) * v) / (1 / 2) := by linarith
      rw [Set.indicator_of_mem hv1, Set.indicator_of_mem hmem, exponentialPDFReal, gammaPDFReal]
      simp only[hu, ↓reduceIte, Real.Gamma_one]
      have harg : (x - (1 - 1 / 2) * v) / (1 / 2) = 2 * x - v := by ring
      rw [harg]
      rw [pairedShapePDF_def]
      norm_num
      ring
    · have hnot : v ∉ Set.Ioc sukosdLeftEndpoint (2 * x) := fun h ↦ hv2 h.2
      have hu : (x - (1 - 1 / 2) * v) / (1 / 2) < 0 := by linarith
      rw [Set.indicator_of_mem hv1, Set.indicator_of_notMem hnot, exponentialPDFReal, gammaPDFReal]
      simp only[hu.not_ge, ↓reduceIte, mul_zero, zero_mul]
  · have hnot : v ∉ Set.Ioc sukosdLeftEndpoint (2 * x) := fun h ↦ hv1 h.1
    rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem hnot]

private lemma continuousOn_pairedShapePDF_Icc (a b : ℝ) (ha : sukosdLeftEndpoint ≤ a) :
    ContinuousOn pairedShapePDF (Set.Icc a b) := by
  intro v hv
  rcases eq_or_lt_of_le (ha.trans hv.1) with rfl | hgt
  · rw [ContinuousWithinAt, show pairedShapePDF sukosdLeftEndpoint = 0 from
      gevShapePDF_eq_zero_of_le_leftEndpoint sukosdXi_pos' sukosdSigma_pos' le_rfl]
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hgt_lim :
        Tendsto (fun u : ℝ ↦ pairedShapePDF (sukosdLeftEndpoint + u)) (𝓝[>] 0) (𝓝 0) := by
      set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
      have hξ : 0 < ξ := sukosdXi_pos'; have hσ : 0 < σ := sukosdSigma_pos'
      have h1 : Tendsto (fun r : ℝ ↦ r ^ (ξ + 1) * Real.exp (-r)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun r : ℝ ↦ r⁻¹ * (1 + ((Nat.ceil (ξ + 2)).factorial : ℝ)))
            atTop (𝓝 0) := by
          have h0 : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
          simpa using h0.mul_const (1 + ((Nat.ceil (ξ + 2)).factorial : ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
          (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun r hr ↦
            mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le)
          (eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun r hr ↦ ?_)
        have hle := rpow_mul_exp_neg_le' (by linarith : 0 < ξ + 2) hr
        calc r ^ (ξ + 1) * Real.exp (-r) = r⁻¹ * (r ^ (ξ + 2) * Real.exp (-r)) := by
              rw [show ξ + 2 = ξ + (2 : ℕ) by norm_num, Real.rpow_add_natCast hr.ne']
              field_simp [hr.ne']
              rw [Real.rpow_add_one hr.ne', mul_comm]
          _ ≤ r⁻¹ * (1 + ((Nat.ceil (ξ + 2)).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hr))
      have hmul_gt : Tendsto (fun u : ℝ ↦ (ξ / σ) * u) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun _ hu ↦ mul_pos (div_pos hξ hσ) hu⟩
        have hc : Tendsto (fun u : ℝ ↦ (ξ / σ) * u) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_id.const_mul (ξ / σ)).tendsto 0
        exact hc.mono_left nhdsWithin_le_nhds
      have hrpow_gt : Tendsto (fun u : ℝ ↦ u ^ (-1 / ξ)) (𝓝[>] 0) atTop := by
        refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 / ξ)) 0 :=
            Real.continuousAt_rpow_const 0 (1 / ξ) (Or.inr (one_div_nonneg.mpr hξ.le))
          rw [ContinuousAt, Real.zero_rpow (one_div_ne_zero hξ.ne')] at hc
          exact hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))),
          eventually_of_mem self_mem_nhdsWithin fun _ hu ↦ Real.rpow_pos_of_pos hu _⟩)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        rw [Function.comp_apply, show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hu.le]
      refine ((by simpa only[mul_zero] using h1.const_mul (1 / σ) :
          Tendsto (fun r : ℝ ↦ (1 / σ) * (r ^ (ξ + 1) * Real.exp (-r))) atTop (𝓝 0)).comp
        (hrpow_gt.comp hmul_gt)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hpos := mul_pos (div_pos hξ hσ) hu
      rw [pairedShapePDF_def, gevShapePDF_def, sukosdLeftEndpoint_def, gevLeftEndpoint_def]
      dsimp only[Function.comp_apply]
      have harg : 1 + ξ * ((μ - σ / ξ + u - μ) / σ) = (ξ / σ) * u := by
        field_simp [hξ.ne', hσ.ne']; ring
      rw [harg]; simp only[hpos, ↓reduceIte]
      rw [show ((ξ / σ) * u) ^ (-1 - 1 / ξ) = (((ξ / σ) * u) ^ (-1 / ξ)) ^ (ξ + 1) by
        rw [← Real.rpow_mul hpos.le]; congr 1; field_simp [hξ.ne']; ring, mul_assoc]
    have hgt_lim' : Tendsto pairedShapePDF (𝓝[>] sukosdLeftEndpoint) (𝓝 0) := by
      have hshift :
          Tendsto (fun x : ℝ ↦ x - sukosdLeftEndpoint) (𝓝[>] sukosdLeftEndpoint) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa using
          ((by fun_prop : Continuous fun x : ℝ ↦ x - sukosdLeftEndpoint).tendsto
            sukosdLeftEndpoint).mono_left (nhdsWithin_le_nhds (s := Set.Ioi sukosdLeftEndpoint)),
          eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ sub_pos.mpr hx⟩
      exact (hgt_lim.comp hshift).congr fun x ↦ by simp[add_sub_cancel]
    have hle_lim : Tendsto pairedShapePDF (𝓝[≤] sukosdLeftEndpoint) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦
        (gevShapePDF_eq_zero_of_le_leftEndpoint sukosdXi_pos' sukosdSigma_pos' hx).symm)
    have huniv : 𝓝 sukosdLeftEndpoint = 𝓝[≤] sukosdLeftEndpoint ⊔ 𝓝[>] sukosdLeftEndpoint := by
      rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]
    rw [huniv]
    exact hle_lim.sup hgt_lim'
  · have hcont_Ioi := continuousOn_gevShapePDF_Ioi (μ := sukosdMu) sukosdXi_pos' sukosdSigma_pos'
    exact (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hgt)).continuousWithinAt

/-- Pre-integration-by-parts representation of `sukosdN t` on `(sukosdLeftEndpoint, t]`. -/
theorem sukosdN_eq_preIBP {t : ℝ} (ht : sukosdLeftEndpoint < t) :
    sukosdN t = ∫ v in Set.Ioc sukosdLeftEndpoint t,
      (2 * sukosdLambda * (t - v) * pairedShapePDF v +
        2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
        Real.exp (-(sukosdLambda * (t - v))) := by
  let u : ℝ → ℝ := fun v ↦ 2 * v * Real.exp (-(sukosdLambda * (t - v)))
  let u' : ℝ → ℝ := fun v ↦ (2 + 2 * sukosdLambda * v) * Real.exp (-(sukosdLambda * (t - v)))
  have hu_deriv : ∀ v ∈ Set.uIcc sukosdLeftEndpoint t, HasDerivAt u (u' v) v := by
    intro v _
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 v := by
      simpa using (hasDerivAt_id v).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(sukosdLambda * (t - s))))
        (sukosdLambda * Real.exp (-(sukosdLambda * (t - v)))) v := by
      have ha : HasDerivAt (fun s : ℝ ↦ -(sukosdLambda * (t - s))) sukosdLambda v := by
        simpa using (((hasDerivAt_id v).const_sub t).const_mul sukosdLambda).fun_neg.congr_deriv
          (by ring)
      exact (ha.exp).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp[u']; ring)
  have hw_deriv : ∀ v ∈ Set.Ioo (min sukosdLeftEndpoint t) (max sukosdLeftEndpoint t),
      HasDerivAt pairedShapePDF (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) v := by
    intro v hv
    rw [min_eq_left ht.le] at hv
    exact hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_pos' sukosdSigma_pos' hv.1
  have hu'_int : IntervalIntegrable u' volume sukosdLeftEndpoint t :=
    (by dsimp[u']; fun_prop : Continuous u').intervalIntegrable _ _
  obtain ⟨C_dp, _, hC_dp⟩ := gevShapePDFDeriv_abs_le'
  have hw'_int : IntervalIntegrable (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu)
      volume sukosdLeftEndpoint t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (integrableOn_const (C := C_dp)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      measurable_gevShapePDFDeriv'.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun v _ ↦
        (Real.norm_eq_abs _).trans_le (hC_dp v))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by dsimp[u]; fun_prop : Continuous u).continuousOn
    (by
      rw [Set.uIcc_of_le ht.le]
      exact continuousOn_pairedShapePDF_Icc sukosdLeftEndpoint t le_rfl)
    (fun v hv ↦ hu_deriv v (Set.Ioo_subset_Icc_self hv)) hw_deriv hu'_int hw'_int
  rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le] at hibp
  have hw0 : pairedShapePDF sukosdLeftEndpoint = 0 :=
    gevShapePDF_eq_zero_of_le_leftEndpoint sukosdXi_pos' sukosdSigma_pos' le_rfl
  have hut : u t = 2 * t := by dsimp[u]; simp
  have hibp' :
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * v * Real.exp (-(sukosdLambda * (t - v)))) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) =
      2 * t * pairedShapePDF t -
        ∫ v in Set.Ioc sukosdLeftEndpoint t,
          (2 + 2 * sukosdLambda * v) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
    change ∫ v in Set.Ioc sukosdLeftEndpoint t,
      u v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v = _
    rw [hibp, hut, hw0, mul_zero, sub_zero]
  have h_int1 : IntegrableOn (fun v ↦
      (2 * sukosdLambda * (t - v)) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
    let C₁ : ℝ := 2 * sukosdLambda * (2 * |t| + |sukosdLeftEndpoint|)
    refine integrableOn_mul_exp_mul_pairedShapePDF t C₁
      (by dsimp [C₁]; positivity [sukosdLambda_pos']) (by fun_prop) fun v hv ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos sukosdLambda_pos']
    have h1 : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint hv).2
    dsimp only [C₁]
    nlinarith [sukosdLambda_pos']
  have h_int2 : IntegrableOn (fun v ↦
      (2 + 2 * sukosdLambda * v) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
    let C₂ : ℝ := 2 + 2 * sukosdLambda * (|t| + |sukosdLeftEndpoint|)
    refine integrableOn_mul_exp_mul_pairedShapePDF t C₂
      (by dsimp [C₂]; positivity [sukosdLambda_pos']) (by fun_prop) fun v hv ↦ ?_
    have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint hv).1
    calc
      |2 + 2 * sukosdLambda * v| ≤ |(2 : ℝ)| + |2 * sukosdLambda * v| := abs_add_le _ _
      _ = 2 + 2 * sukosdLambda * |v| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos sukosdLambda_pos']
      _ ≤ C₂ := by dsimp only [C₂]; nlinarith [sukosdLambda_pos']
  have h_int3 : IntegrableOn (fun v ↦
      (2 * v * Real.exp (-(sukosdLambda * (t - v)))) *
        gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v)
      (Set.Ioc sukosdLeftEndpoint t) := by
    let C₃ : ℝ := 2 * (|t| + |sukosdLeftEndpoint|) * C_dp
    refine (integrableOn_const (C := C₃)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact (((by fun_prop : Measurable fun v : ℝ ↦ 2 * v).mul
        (Real.measurable_exp.comp (by fun_prop))).mul
        measurable_gevShapePDFDeriv').aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos'.le (sub_nonneg.mpr hv.2)))
      have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint hv).1
      have h2v : |(2 : ℝ)| * |v| ≤ 2 * (|t| + |sukosdLeftEndpoint|) := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
      have hdp := hC_dp v
      calc |(2 : ℝ)| * |v| * Real.exp (-(sukosdLambda * (t - v))) *
              |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|
          ≤ 2 * (|t| + |sukosdLeftEndpoint|) * 1 * C_dp := by gcongr
        _ = C₃ := by dsimp[C₃]; ring
  have hsum_int :
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * sukosdLambda * (t - v)) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) -
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 + 2 * sukosdLambda * v) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) =
      sukosdD t := by
    rw [← integral_sub h_int1 h_int2, sukosdD]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    ring
  have h13_eq :
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
          Real.exp (-(sukosdLambda * (t - v)))) =
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * sukosdLambda * (t - v)) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) +
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * v * Real.exp (-(sukosdLambda * (t - v)))) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) := by
    rw [← integral_add h_int1 h_int3]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    ring
  rw [h13_eq, hibp']
  dsimp only[sukosdN]
  linarith [hsum_int]

/-- Integration-by-parts identity for the `p = 1 / 2` derivative of `sukosdMixturePDF`:
`sukosdMixturePDFDeriv (1 / 2) x = 2 * sukosdLambda * sukosdN (2 * x)` for all
`x > (1 / 2) * sukosdLeftEndpoint`. -/
theorem sukosdMixturePDFDeriv_half_eq_sukosdN {x : ℝ}
    (hx : (1 / 2) * sukosdLeftEndpoint < x) :
    sukosdMixturePDFDeriv (1 / 2) x = 2 * sukosdLambda * sukosdN (2 * x) := by
  set t : ℝ := 2 * x
  have ht : sukosdLeftEndpoint < t := by dsimp[t]; linarith
  have hb_eq : x - (1 - 1 / 2) * sukosdLeftEndpoint = (t - sukosdLeftEndpoint) / 2 := by
    dsimp[t]; ring
  have hsub_y : ∀ g : ℝ → ℝ,
      (∫ y in Set.Ioo 0 ((t - sukosdLeftEndpoint) / 2), g y) =
        (1 / 2) * ∫ v in Set.Ioc sukosdLeftEndpoint t, g ((t - v) / 2) := by
    intro g
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le ht.le]
    have hcomp1 := intervalIntegral.integral_comp_sub_left (fun u ↦ g (u / 2)) t
      (a := sukosdLeftEndpoint) (b := t)
    have hcomp2 := intervalIntegral.integral_comp_div g (by norm_num : (2 : ℝ) ≠ 0)
      (a := 0) (b := t - sukosdLeftEndpoint)
    simp only[sub_self, zero_div, smul_eq_mul] at hcomp1 hcomp2
    rw [hcomp1, hcomp2]
    ring
  have ht1 :
      ((2 * (1 / 2 : ℝ) - 1) / ((1 / 2) ^ 2 * (1 - 1 / 2) ^ 2)) *
        ∫ y in Set.Ioo 0 (x - (1 - 1 / 2) * sukosdLeftEndpoint),
          unpairedShapePDF (y / (1 / 2)) * pairedShapePDF ((x - y) / (1 - 1 / 2)) = 0 := by
    norm_num
  have ht2 :
      (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) *
        ∫ y in Set.Ioo 0 (x - (1 - 1 / 2) * sukosdLeftEndpoint),
          ((sukosdLambda * y / (1 / 2) ^ 2) * unpairedShapePDF (y / (1 / 2))) *
            pairedShapePDF ((x - y) / (1 - 1 / 2)) =
      2 * sukosdLambda * ∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * sukosdLambda * (t - v)) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
    rw [hb_eq, hsub_y, ← mul_assoc,
      show (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) * (1 / 2) = 2 by norm_num,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have htv : 0 ≤ t - v := sub_nonneg.mpr hv.2
    have harg1 : ((t - v) / 2) / (1 / 2) = t - v := by ring
    have harg2 : (x - (t - v) / 2) / (1 - 1 / 2) = v := by dsimp[t]; ring
    rw [harg1, harg2, unpairedShapePDF_def, exponentialPDFReal, gammaPDFReal]
    simp only[htv, ↓reduceIte, Real.Gamma_one]
    norm_num
    ring
  have ht3 :
      (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) *
        ∫ y in Set.Ioo 0 (x - (1 - 1 / 2) * sukosdLeftEndpoint),
          unpairedShapePDF (y / (1 / 2)) *
            (((x - y) / (1 - 1 / 2) ^ 2) *
              gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - 1 / 2))) =
      2 * sukosdLambda * ∫ v in Set.Ioc sukosdLeftEndpoint t,
        (2 * v * Real.exp (-(sukosdLambda * (t - v)))) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v := by
    rw [hb_eq, hsub_y, ← mul_assoc,
      show (1 / ((1 / 2 : ℝ) * (1 - 1 / 2))) * (1 / 2) = 2 by norm_num,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have htv : 0 ≤ t - v := sub_nonneg.mpr hv.2
    have harg1 : ((t - v) / 2) / (1 / 2) = t - v := by ring
    have harg2 : (x - (t - v) / 2) / (1 - 1 / 2) = v := by dsimp[t]; ring
    rw [harg1, harg2, unpairedShapePDF_def, exponentialPDFReal, gammaPDFReal]
    simp only[htv, ↓reduceIte, Real.Gamma_one]
    dsimp only[t]
    norm_num
    ring
  have hint_a : IntegrableOn (fun v ↦
      (2 * sukosdLambda * (t - v)) * Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
      (Set.Ioc sukosdLeftEndpoint t) := by
    let C₁ : ℝ := 2 * sukosdLambda * (2 * |t| + |sukosdLeftEndpoint|)
    refine integrableOn_mul_exp_mul_pairedShapePDF t C₁
      (by dsimp [C₁]; positivity [sukosdLambda_pos']) (by fun_prop) fun v hv ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos sukosdLambda_pos']
    have h1 : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint hv).2
    dsimp only [C₁]
    nlinarith [sukosdLambda_pos']
  have hint_b : IntegrableOn (fun v ↦
      (2 * v * Real.exp (-(sukosdLambda * (t - v)))) *
        gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v)
      (Set.Ioc sukosdLeftEndpoint t) := by
    obtain ⟨C_dp, _, hC_dp⟩ := gevShapePDFDeriv_abs_le'
    let C₃ : ℝ := 2 * (|t| + |sukosdLeftEndpoint|) * C_dp
    refine (integrableOn_const (C := C₃)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact (((by fun_prop : Measurable fun v : ℝ ↦ 2 * v).mul
        (Real.measurable_exp.comp (by fun_prop))).mul
        measurable_gevShapePDFDeriv').aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos'.le (sub_nonneg.mpr hv.2)))
      have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := (abs_le_of_mem_Ioc_leftEndpoint hv).1
      have h2v : |(2 : ℝ)| * |v| ≤ 2 * (|t| + |sukosdLeftEndpoint|) := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
      have hdp := hC_dp v
      calc |(2 : ℝ)| * |v| * Real.exp (-(sukosdLambda * (t - v))) *
              |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|
          ≤ 2 * (|t| + |sukosdLeftEndpoint|) * 1 * C_dp := by gcongr
        _ = C₃ := by dsimp[C₃]; ring
  rw [sukosdMixturePDFDeriv_def]
  rw [← sukosdLeftEndpoint]
  change _ + _ + _ = _
  rw [ht1, zero_add, ht2, ht3, ← mul_add, sukosdN_eq_preIBP ht, ← integral_add hint_a hint_b]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
  ring

/-- Exact one-dimensional representation of `shapeFisherInfo (1 / 2)` in the $t = 2x$ coordinate:
`shapeFisherInfo (1 / 2) = ∫ t in Set.Ioi sukosdLeftEndpoint, sukosdFisherIntegrand1D t`. -/
theorem shapeFisherInfo_half_eq_integral_Ioi :
    shapeFisherInfo (1 / 2) = ∫ t in Set.Ioi sukosdLeftEndpoint, sukosdFisherIntegrand1D t := by
  rw [shapeFisherInfo_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.Ioi ((1 / 2) * sukosdLeftEndpoint))]
  · rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hcomp := Measure.integral_comp_mul_left
      (fun t ↦ Set.indicator (Set.Ioi sukosdLeftEndpoint) sukosdFisherIntegrand1D t) (2 : ℝ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), smul_eq_mul] at hcomp
    have hpt :
        (fun x : ℝ ↦ Set.indicator (Set.Ioi ((1 / 2) * sukosdLeftEndpoint))
          (fun y ↦ shapeScoreFun (1 / 2) y ^ 2 * sukosdMixturePDF (1 / 2) y) x) =
        fun x : ℝ ↦
          2 * Set.indicator (Set.Ioi sukosdLeftEndpoint) sukosdFisherIntegrand1D (2 * x) := by
      ext x
      by_cases hx : (1 / 2) * sukosdLeftEndpoint < x
      · have hx2 : sukosdLeftEndpoint < 2 * x := by linarith
        have hm0 : 0 < sukosdM0 (2 * x) := sukosdM0_pos_of_gt hx2
        have hg : 0 < sukosdMixturePDF (1 / 2) x := by
          rw [sukosdMixturePDF_half_eq_sukosdM0]
          exact mul_pos (by positivity [sukosdLambda_pos']) hm0
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx2]
        rw [shapeScoreFun_def]; unfold sukosdFisherIntegrand1D; split_ifs
        rw [sukosdMixturePDF_half_eq_sukosdM0, sukosdMixturePDFDeriv_half_eq_sukosdN hx]
        have hlam : sukosdLambda ≠ 0 := sukosdLambda_pos'.ne'
        have hm0_ne : sukosdM0 (2 * x) ≠ 0 := hm0.ne'
        field_simp [hlam, hm0_ne]
      · have hx2 : ¬ sukosdLeftEndpoint < 2 * x := by linarith
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx2, mul_zero]
    rw [hpt, integral_const_mul]
    linarith
  · intro x hx
    rw [Set.mem_Ioi, not_lt] at hx
    have hle : sukosdMixturePDF (1 / 2) x ≤ 0 := by
      rw [sukosdMixturePDF_half_eq_sukosdM0, sukosdM0_eq_zero_of_le (by linarith), mul_zero]
    have hle' : sukosdMixturePDF (2⁻¹) x ≤ 0 := by
      convert hle using 2
      norm_num
    rw [shapeScoreFun_def]; split_ifs with hpos
    · exfalso; linarith
    · simp

end CumulativeMomentsAndReduction

end Papers.arxiv_1801_03055
