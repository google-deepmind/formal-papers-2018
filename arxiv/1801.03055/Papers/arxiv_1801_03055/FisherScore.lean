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

public import Papers.arxiv_1801_03055.FisherTailRatio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic-Mean Score Regularity (`HasScoreAt`) for the Sükösd SHAPE Mixture at `p = 1/2`

Connects the analytic 1D Fisher integral `shapeFisherInfo (1 / 2)` to the canonical
`InformationTheory.HasScoreAt` and `InformationTheory.fisherInfo` framework from
`PaperLib.InformationTheory.FisherInformation.Score.Basic` at the symmetric mixture parameter
`p = 1 / 2` (Section 5.2, lines 470–520 of Greenwood and Heitsch, `arXiv:1801.03055v2`).

## Main declarations

- `integrable_shapeScoreFun_sq_mul_sukosdMixturePDF_half`: global integrability of
  $s_{1/2}(x)^2 g(x, 1/2)$ on $\mathbb{R}$.
- `memLp_shapeScoreFun_half`, `shapeScoreLp`: $L^2(P_{1/2})$ membership and canonical `Lp` element
  for the Sükösd SHAPE mixture score at `p = 1 / 2`.
- `hasScoreAt_sukosdMixtureMeasure_half`, `toReal_fisherInfo_sukosdMixtureMeasure_half`:
  differentiability in quadratic mean `HasScoreAt sukosdMixtureMeasure (1 / 2) shapeScoreLp` and
  exact identification `(fisherInfo sukosdMixtureMeasure (1 / 2)).toReal = shapeFisherInfo (1 / 2)`.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2 (lines 470–520):
  Eq. (7) and Lemma 4.

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section QuadraticMeanScoreAtHalf

private lemma sukosdLambda_pos5 : 0 < sukosdLambda := by norm_num[sukosdLambda_def]
private lemma sukosdXi_pos5 : 0 < sukosdXi := by norm_num[sukosdXi_def]
private lemma sukosdSigma_pos5 : 0 < sukosdSigma := by norm_num[sukosdSigma_def]

private lemma sukosdMixturePDF_eq_zero_of_le {p x : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hx : x ≤ (1 - p) * sukosdLeftEndpoint) :
    sukosdMixturePDF p x = 0 := by
  rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def];
    rw [shapeMixturePDF_eq_setIntegral_Ioo hp sukosdLambda_pos5 sukosdXi_pos5 sukosdSigma_pos5,
    Set.Ioo_eq_empty_of_le (by dsimp[sukosdLeftEndpoint_def] at hx; linarith), setIntegral_empty]

private lemma shapeScoreFun_half_sq_mul_eq_indicator (x : ℝ) :
    shapeScoreFun (1 / 2) x ^ 2 * sukosdMixturePDF (1 / 2) x =
      2 * Set.indicator (Set.Ioi sukosdLeftEndpoint) sukosdFisherIntegrand1D (2 * x) := by
  by_cases hx : (1 / 2) * sukosdLeftEndpoint < x
  · have hx2 : sukosdLeftEndpoint < 2 * x := by linarith
    have hm0 : 0 < sukosdM0 (2 * x) := sukosdM0_pos_of_gt hx2
    have hg : 0 < sukosdMixturePDF (1 / 2) x := by
      rw [sukosdMixturePDF_half_eq_sukosdM0]
      exact mul_pos (by positivity [sukosdLambda_pos5]) hm0
    rw [Set.indicator_of_mem hx2]
    rw [shapeScoreFun_def, sukosdFisherIntegrand1D_def]; split_ifs;
      rw [sukosdMixturePDF_half_eq_sukosdM0, sukosdMixturePDFDeriv_half_eq_sukosdN hx]
    have hlam : sukosdLambda ≠ 0 := sukosdLambda_pos5.ne'
    have hm0_ne : sukosdM0 (2 * x) ≠ 0 := hm0.ne'
    field_simp [hlam, hm0_ne]
  · have hx2 : ¬ sukosdLeftEndpoint < 2 * x := by linarith
    rw [Set.indicator_of_notMem hx2, mul_zero]
    have hle : sukosdMixturePDF (1 / 2) x ≤ 0 := by
      rw [sukosdMixturePDF_half_eq_sukosdM0, sukosdM0_eq_zero_of_le (by linarith), mul_zero]
    rw [shapeScoreFun_def]; split_ifs with hpos
    · exfalso; linarith
    · simp

private lemma measurable_sukosdMixturePDFDeriv (p : ℝ) :
    Measurable (sukosdMixturePDFDeriv p) := by
  have h_eq : sukosdMixturePDFDeriv p = fun x ↦
      ((2 * p - 1) / (p ^ 2 * (1 - p) ^ 2)) *
        (∫ y in Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          exponentialPDFReal sukosdLambda (y / p) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - p))) +
      (1 / (p * (1 - p))) *
        (∫ y in Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          ((sukosdLambda * y / p ^ 2) * exponentialPDFReal sukosdLambda (y / p)) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - p))) +
      (1 / (p * (1 - p))) *
        (∫ y in Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          exponentialPDFReal sukosdLambda (y / p) *
            (((x - y) / (1 - p) ^ 2) *
              gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - p)))) := by
    funext x
    rw [sukosdMixturePDFDeriv_def, unpairedShapePDF_def, pairedShapePDF_def]
  rw [h_eq]
  have mk_int (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
      Measurable (fun x : ℝ ↦
        ∫ y in Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          f (x, y)) := by
    let F_ind : ℝ → ℝ → ℝ := fun x y ↦
      (Set.Ioo 0 (x - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu)).indicator
        (fun y ↦ f (x, y)) y
    have h_ind : Measurable (Function.uncurry F_ind) := by
      have hs : MeasurableSet
          {q : ℝ × ℝ |
            q.2 ∈ Set.Ioo 0 (q.1 - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu)} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd (measurable_fst.sub measurable_const))
      rw [show Function.uncurry F_ind = fun q : ℝ × ℝ ↦
        if q.2 ∈ Set.Ioo 0 (q.1 - (1 - p) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu) then
          f q
        else 0 by
          ext q
          simp only[Function.uncurry, F_ind, Set.indicator_apply]]
      exact hf.ite hs measurable_const
    have hint : Measurable (fun x : ℝ ↦ ∫ y, F_ind x y) :=
      (StronglyMeasurable.integral_prod_right h_ind.stronglyMeasurable).measurable
    simpa[F_ind, integral_indicator measurableSet_Ioo] using hint
  have hm1 : Measurable (fun q : ℝ × ℝ ↦
      exponentialPDFReal sukosdLambda (q.2 / p) *
        gevShapePDF sukosdXi sukosdSigma sukosdMu ((q.1 - q.2) / (1 - p))) := by
    fun_prop
  have hm2 : Measurable (fun q : ℝ × ℝ ↦
      ((sukosdLambda * q.2 / p ^ 2) * exponentialPDFReal sukosdLambda (q.2 / p)) *
        gevShapePDF sukosdXi sukosdSigma sukosdMu ((q.1 - q.2) / (1 - p))) := by
    fun_prop
  have hm3 : Measurable (fun q : ℝ × ℝ ↦
      exponentialPDFReal sukosdLambda (q.2 / p) *
        (((q.1 - q.2) / (1 - p) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((q.1 - q.2) / (1 - p)))) := by
    have hdp : Measurable (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) :=
      measurable_gevShapePDFDeriv''
    exact ((by fun_prop : Measurable fun q : ℝ × ℝ ↦
        exponentialPDFReal sukosdLambda (q.2 / p)).mul
      ((by fun_prop : Measurable fun q : ℝ × ℝ ↦ (q.1 - q.2) / (1 - p) ^ 2).mul
        (hdp.comp (by fun_prop))))
  exact ((measurable_const.mul (mk_int _ hm1)).add
    (measurable_const.mul (mk_int _ hm2))).add
    (measurable_const.mul (mk_int _ hm3))

private lemma measurable_shapeScoreFun (p : ℝ) : Measurable (shapeScoreFun p) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_sukosdMixturePDF p))
    ((measurable_sukosdMixturePDFDeriv p).div (measurable_sukosdMixturePDF p))
    measurable_const

/-- Global integrability of $s_{1/2}(x)^2 g(x, 1/2)$ on $\mathbb{R}$. -/
theorem integrable_shapeScoreFun_sq_mul_sukosdMixturePDF_half :
    Integrable (fun x ↦ shapeScoreFun (1 / 2) x ^ 2 * sukosdMixturePDF (1 / 2) x) := by
  have h_eq : (fun x ↦ shapeScoreFun (1 / 2) x ^ 2 * sukosdMixturePDF (1 / 2) x) =
      fun x ↦ 2 * Set.indicator (Set.Ioi sukosdLeftEndpoint) sukosdFisherIntegrand1D (2 * x) :=
    funext shapeScoreFun_half_sq_mul_eq_indicator
  rw [h_eq]
  have hint_ind : Integrable
      (Set.indicator (Set.Ioi sukosdLeftEndpoint) sukosdFisherIntegrand1D) :=
    integrableOn_sukosdFisherIntegrand1D_Ioi.integrable_indicator measurableSet_Ioi
  exact (hint_ind.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2

/-- $L^2(P_{1/2})$ membership of the pointwise score `shapeScoreFun (1 / 2)`. -/
theorem memLp_shapeScoreFun_half :
    MemLp (shapeScoreFun (1 / 2)) 2 (sukosdMixtureMeasure (1 / 2)) := by
  have : IsProbabilityMeasure (sukosdMixtureMeasure (1 / 2)) :=
    isProbabilityMeasure_sukosdMixtureMeasure ⟨by norm_num, by norm_num⟩
  rw [memLp_two_iff_integrable_sq (measurable_shapeScoreFun (1 / 2)).aestronglyMeasurable]
  rw [sukosdMixtureMeasure_def]
  change Integrable (fun x ↦ shapeScoreFun (1 / 2) x ^ 2)
    (volume.withDensity (ENNReal.ofReal ∘ sukosdMixturePDF (1 / 2)))
  rw [integrable_withDensity_iff
    (ENNReal.measurable_ofReal.comp (measurable_sukosdMixturePDF (1 / 2)))
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_shapeScoreFun_sq_mul_sukosdMixturePDF_half.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (sukosdMixturePDF_nonneg ⟨by norm_num, by norm_num⟩ x)]

/-- Canonical $L^2(P_{1/2})$ score element for the Sükösd SHAPE mixture at `p = 1 / 2`. -/
@[expose] noncomputable def shapeScoreLp : Lp ℝ 2 (sukosdMixtureMeasure (1 / 2)) :=
  memLp_shapeScoreFun_half.toLp (shapeScoreFun (1 / 2))

/-- Almost-everywhere representative of `shapeScoreLp` under `sukosdMixtureMeasure (1 / 2)`. -/
theorem shapeScoreLp_ae_eq :
    (shapeScoreLp : ℝ → ℝ) =ᵐ[sukosdMixtureMeasure (1 / 2)] shapeScoreFun (1 / 2) :=
  memLp_shapeScoreFun_half.coeFn_toLp

private lemma integrableOn_rpow_Ioi_300 {α : ℝ} (hα : α < -1) :
    IntegrableOn (fun x : ℝ ↦ x ^ α) (Set.Ioi 300) := by
  have hα1 : α + 1 < 0 := by linarith
  let F : ℝ → ℝ := fun x ↦ (1 / (α + 1)) * x ^ (α + 1)
  have hderiv : ∀ x ∈ Set.Ici (300 : ℝ), HasDerivAt F (x ^ α) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [show (300 : ℝ) ≤ x from hx]
    have h1 := ((hasDerivAt_id' x).rpow_const (Or.inl hx_pos.ne') (p := α + 1)).const_mul
      (1 / (α + 1))
    refine h1.congr_deriv ?_
    have hne : α + 1 ≠ 0 := hα1.ne
    simp only[add_sub_cancel_right]
    field_simp [hne]
  have hcont : ContinuousWithinAt F (Set.Ici (300 : ℝ)) 300 :=
    (hderiv 300 le_rfl).continuousAt.continuousWithinAt
  have htendsto : Tendsto F atTop (𝓝 0) := by
    have h_neg : α + 1 = -(-(α + 1)) := by ring
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) atTop (𝓝 0) := by
      rw [h_neg]
      exact tendsto_rpow_neg_atTop (show 0 < -(α + 1) by linarith)
    simpa[F] using hrpow.const_mul (1 / (α + 1))
  exact integrableOn_Ioi_deriv_of_nonneg hcont (fun x hx ↦ hderiv x (le_of_lt hx))
    (fun x hx ↦ Real.rpow_nonneg (by linarith [show (300 : ℝ) < x from hx]) _) htendsto

private lemma hasDerivAt_sqrt_sukosdMixturePDF {p x : ℝ}
    (hp : p ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)) :
    HasDerivAt (fun q : ℝ ↦ Real.sqrt (sukosdMixturePDF q x))
      (if (1 - p) * sukosdLeftEndpoint < x then
        sukosdMixturePDFDeriv p x / (2 * Real.sqrt (sukosdMixturePDF p x))
      else 0) p := by
  have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  by_cases hx : (1 - p) * sukosdLeftEndpoint < x
  · simp only[hx, ↓reduceIte]
    have hg0 : 0 < sukosdMixturePDF p x := sukosdMixturePDF_pos_of_gt hp_ioo hx
    exact (hasDerivAt_sukosdMixturePDF hp_ioo
      (by rw [← sukosdLeftEndpoint_def]; exact hx)).sqrt hg0.ne'
  · simp only[hx, ↓reduceIte]
    push Not at hx
    have hg_p0 : sukosdMixturePDF p x = 0 := sukosdMixturePDF_eq_zero_of_le hp_ioo hx
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / 256 : ℝ) (ε / 10 ^ 10), lt_min (by norm_num) (by positivity),
      fun t ht_ne ht_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht_dist ⊢
    have ht_lt1 : |t| < 1 / 256 := lt_of_lt_of_le ht_dist (min_le_left _ _)
    have ht_lt2 : |t| < ε / 10 ^ 10 := lt_of_lt_of_le ht_dist (min_le_right _ _)
    have ht_abs_bounds : -(1 / 256 : ℝ) < t ∧ t < 1 / 256 := abs_lt.mp ht_lt1
    have hq_ioo : (p + t) ∈ Set.Ioo (1 / 16 : ℝ) (15 / 16) :=
      ⟨by linarith [hp.1, ht_abs_bounds.1], by linarith [hp.2, ht_abs_bounds.2]⟩
    have hq_01 : (p + t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hq_ioo.1], by linarith [hq_ioo.2]⟩
    simp only[smul_eq_mul, hg_p0, Real.sqrt_zero, sub_zero]
    rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]
    by_cases hxq : x ≤ (1 - (p + t)) * sukosdLeftEndpoint
    · rw [sukosdMixturePDF_eq_zero_of_le hq_01 hxq, Real.sqrt_zero, zero_div]
      exact hε
    · push Not at hxq
      have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
      have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by
        have := sukosdLeftEndpoint_mem_Ioo.1; linarith
      let b : ℝ := x - (1 - (p + t)) * sukosdLeftEndpoint
      have hb_pos : 0 < b := sub_pos.mpr hxq
      have hb_le_t : b ≤ |t| := by
        dsimp only[b]
        have h1 : x - (1 - (p + t)) * sukosdLeftEndpoint ≤ t * sukosdLeftEndpoint := by linarith
        have h2 : t * sukosdLeftEndpoint ≤ |t| * |sukosdLeftEndpoint| := by
          rw [← abs_mul]; exact le_abs_self _
        have hv0_abs : |sukosdLeftEndpoint| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg t]
      have hb_lt256 : b < 1 / 256 := lt_of_le_of_lt hb_le_t ht_lt1
      have hg_le : sukosdMixturePDF (p + t) x ≤ (10 ^ 10 * |t| ^ 2) ^ 2 := by
        rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def]
        rw [shapeMixturePDF_eq_setIntegral_Ioo hq_01 sukosdLambda_pos5 sukosdXi_pos5
          sukosdSigma_pos5, ← sukosdLeftEndpoint_def]
        have h1q_pos_outer : 0 < 1 - (p + t) := sub_pos.mpr hq_01.2
        have h_pt_le : ∀ y ∈ Set.Ioo 0 b,
            (1 / ((p + t) * (1 - (p + t)))) *
              exponentialPDFReal sukosdLambda (y / (p + t)) *
              gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - (p + t))) ≤
            10 ^ 20 * |t| ^ 4 := by
          intro y hy
          set v := (x - y) / (1 - (p + t))
          have h1q_pos : 0 < 1 - (p + t) := h1q_pos_outer
          have hv_sub : v - sukosdLeftEndpoint = (b - y) / (1 - (p + t)) := by
            dsimp only[v, b]; field_simp [h1q_pos.ne']; ring
          have hv_gt : sukosdLeftEndpoint < v := by
            rw [← sub_pos, hv_sub]; exact div_pos (sub_pos.mpr hy.2) h1q_pos
          set z := 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)
          have hz_eq : z = (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
            rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only[z]
            field_simp [sukosdXi_pos5.ne', sukosdSigma_pos5.ne']; ring
          have hz_pos : 0 < z := by
            rw [hz_eq]; exact mul_pos (div_pos sukosdXi_pos5 sukosdSigma_pos5) (sub_pos.mpr hv_gt)
          have hz_le_b : z ≤ 256 * b := by
            rw [hz_eq, hv_sub]
            have hξσ : sukosdXi / sukosdSigma ≤ 16 := by norm_num[sukosdXi_def, sukosdSigma_def]
            have hby : b - y ≤ b := by linarith [hy.1]
            have hden : (1 / 16 : ℝ) ≤ 1 - (p + t) := by linarith [hq_ioo.2]
            have h1 : (b - y) / (1 - (p + t)) ≤ 16 * b := by
              rw [div_le_iff₀ h1q_pos]; nlinarith [hb_pos]
            nlinarith [div_nonneg (sub_nonneg.mpr hy.2.le) h1q_pos.le]
          have hz_lt1 : z < 1 := by linarith
          set u := z ^ (-1 / sukosdXi)
          have hu_pos : 0 < u := Real.rpow_pos_of_pos hz_pos _
          have hu_exp : u ^ (sukosdXi + 5) * Real.exp (-u) ≤ 721 := by
            by_cases hu1 : u ≤ 1
            · calc
                u ^ (sukosdXi + 5) * Real.exp (-u) ≤ 1 * 1 := by
                  gcongr
                  · exact Real.rpow_le_one hu_pos.le hu1 (by positivity [sukosdXi_pos5])
                  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)
                _ ≤ 721 := by norm_num
            · push Not at hu1
              have hpow6 : u ^ (sukosdXi + 5) ≤ u ^ (6 : ℕ) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num [sukosdXi_def])
              have hfac : u ^ (6 : ℕ) ≤ (720 : ℝ) * Real.exp u := by
                have h := Real.pow_div_factorial_le_exp u hu_pos.le 6
                have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
                rw [h6, div_le_iff₀ (by norm_num)] at h
                linarith [mul_comm (Real.exp u) (720 : ℝ)]
              have hexp_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
              calc
                u ^ (sukosdXi + 5) * Real.exp (-u) ≤ u ^ (6 : ℕ) * Real.exp (-u) := by gcongr
                _ ≤ (720 * Real.exp u) * Real.exp (-u) := by gcongr
                _ = 720 := by
                    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
                _ ≤ 721 := by norm_num
          have hfp_le : gevShapePDF sukosdXi sukosdSigma sukosdMu v ≤ 10 ^ 15 * b ^ 4 := by
            rw [gevShapePDF_def]; split_ifs with h_gev
            · have hpow_eq : z ^ (-1 - 1 / sukosdXi) = z ^ (4 / sukosdXi) * u ^ (sukosdXi + 5) := by
                dsimp only [u]
                rw [← Real.rpow_mul hz_pos.le, ← Real.rpow_add hz_pos]
                congr 1
                field_simp [sukosdXi_pos5.ne']
                ring
              have hz4 : z ^ (4 / sukosdXi) ≤ z ^ (4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hz_pos hz_lt1.le (by norm_num [sukosdXi_def])
              have hz4_b : z ^ (4 : ℝ) ≤ (256 * b) ^ 4 := by
                rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
                gcongr
              have hsig_le : 1 / sukosdSigma ≤ 25 := by norm_num [sukosdSigma_def]
              calc
                (1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)
                    = (1 / sukosdSigma) * z ^ (4 / sukosdXi) *
                        (u ^ (sukosdXi + 5) * Real.exp (-u)) := by rw [hpow_eq]; ring
                _ ≤ 25 * (256 * b) ^ 4 * 721 := by
                      have h1_nn : 0 ≤ (1 / sukosdSigma) * z ^ (4 / sukosdXi) :=
                        mul_nonneg (by positivity [sukosdSigma_pos5]) (Real.rpow_nonneg hz_pos.le _)
                      have h2_nn : 0 ≤ u ^ (sukosdXi + 5) * Real.exp (-u) :=
                        mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le
                      have h3_nn : 0 ≤ z ^ (4 / sukosdXi) := Real.rpow_nonneg hz_pos.le _
                      have h4_nn : 0 ≤ (256 * b) ^ 4 := by positivity
                      have hz_le4 : z ^ (4 / sukosdXi) ≤ (256 * b) ^ 4 := hz4.trans hz4_b
                      calc
                        (1 / sukosdSigma) * z ^ (4 / sukosdXi) *
                            (u ^ (sukosdXi + 5) * Real.exp (-u))
                            ≤ (25 * (256 * b) ^ 4) * 721 := by gcongr
                        _ = 25 * (256 * b) ^ 4 * 721 := by ring
                _ ≤ 10 ^ 15 * b ^ 4 := by
                      have hb4_nn : 0 ≤ b ^ 4 := by positivity
                      have : 25 * (256 * b) ^ 4 * 721 = (25 * 256 ^ 4 * 721) * b ^ 4 := by ring
                      rw [this]
                      gcongr
                      norm_num
            · exfalso; exact h_gev hz_pos
          have hpref_le : 1 / ((p + t) * (1 - (p + t))) ≤ 512 := by
            rw [div_le_iff₀ (mul_pos hq_01.1 h1q_pos)]
            nlinarith [hq_ioo.1, hq_ioo.2]
          have hexp_le : exponentialPDFReal sukosdLambda (y / (p + t)) ≤ 2 := by
            have hyq : 0 ≤ y / (p + t) := div_nonneg hy.1.le hq_01.1.le
            simp only [exponentialPDFReal, gammaPDFReal, hyq, ↓reduceIte, Real.rpow_one,
              Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, ge_iff_le]
            have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
            have he1 : Real.exp (-(sukosdLambda * (y / (p + t)))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos5.le hyq))
            nlinarith [sukosdLambda_pos5, hlam, he1]
          have h2_nn : 0 ≤ exponentialPDFReal sukosdLambda (y / (p + t)) :=
            exponentialPDFReal_nonneg sukosdLambda_pos5 _
          have h3_nn : 0 ≤ gevShapePDF sukosdXi sukosdSigma sukosdMu v :=
            gevShapePDF_nonneg sukosdSigma_pos5 _
          have hb4_le : b ^ 4 ≤ |t| ^ 4 := by gcongr
          calc
            (1 / ((p + t) * (1 - (p + t)))) *
                exponentialPDFReal sukosdLambda (y / (p + t)) *
                gevShapePDF sukosdXi sukosdSigma sukosdMu v
                ≤ 512 * 2 * (10 ^ 15 * b ^ 4) := by gcongr
            _ ≤ 10 ^ 20 * |t| ^ 4 := by
                  have h512 : (512 : ℝ) * 2 * 10 ^ 15 ≤ 10 ^ 20 := by norm_num
                  calc
                    512 * 2 * (10 ^ 15 * b ^ 4) = (512 * 2 * 10 ^ 15) * b ^ 4 := by ring
                    _ ≤ 10 ^ 20 * |t| ^ 4 := by gcongr
        have hiK : IntegrableOn (fun y ↦
            (1 / ((p + t) * (1 - (p + t)))) *
              exponentialPDFReal sukosdLambda (y / (p + t)) *
              gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - (p + t))))
            (Set.Ioo 0 b) := by
          refine (integrableOn_const (C := 10 ^ 20 * |t| ^ 4)
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
          · fun_prop
          · refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity [hq_01.1, h1q_pos_outer])
              (exponentialPDFReal_nonneg sukosdLambda_pos5 _))
              (gevShapePDF_nonneg sukosdSigma_pos5 _))]
            exact h_pt_le y hy
        calc
          ∫ y in Set.Ioo 0 b,
              (1 / ((p + t) * (1 - (p + t)))) *
                exponentialPDFReal sukosdLambda (y / (p + t)) *
                gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - (p + t)))
              ≤ ∫ _ in Set.Ioo 0 b, (10 ^ 20 * |t| ^ 4 : ℝ) :=
                setIntegral_mono_on hiK (integrableOn_const (C := 10 ^ 20 * |t| ^ 4)
                  (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo h_pt_le
          _ = b * (10 ^ 20 * |t| ^ 4) := by
                simp [Measure.real, Real.volume_Ioo, hb_pos.le]
          _ ≤ 1 * (10 ^ 20 * |t| ^ 4) :=
                mul_le_mul_of_nonneg_right (by linarith : b ≤ 1) (by positivity)
          _ = (10 ^ 10 * |t| ^ 2) ^ 2 := by ring
      have hsqrt_le : Real.sqrt (sukosdMixturePDF (p + t) x) ≤ 10 ^ 10 * |t| ^ 2 :=
        (Real.sqrt_le_sqrt hg_le).trans_eq (Real.sqrt_sq (by positivity))
      have h_div_le : Real.sqrt (sukosdMixturePDF (p + t) x) / |t| ≤ 10 ^ 10 * |t| := by
        rw [div_le_iff₀ (abs_pos.mpr ht_ne)]
        calc
          Real.sqrt (sukosdMixturePDF (p + t) x) ≤ 10 ^ 10 * |t| ^ 2 := hsqrt_le
          _ = (10 ^ 10 * |t|) * |t| := by ring
      have h10_lt : 10 ^ 10 * |t| < ε := by
        rw [lt_div_iff₀' (by positivity)] at ht_lt2
        exact ht_lt2
      exact lt_of_le_of_lt h_div_le h10_lt

/-- Quadratic-mean differentiability (`InformationTheory.HasScoreAt`) of the Sükösd SHAPE
mixture family `sukosdMixtureMeasure` at `p = 1 / 2` with score `shapeScoreLp`. -/
theorem hasScoreAt_sukosdMixtureMeasure_half :
    HasScoreAt sukosdMixtureMeasure (1 / 2) shapeScoreLp := by
  have hprob_half : IsProbabilityMeasure (sukosdMixtureMeasure (1 / 2)) :=
    isProbabilityMeasure_sukosdMixtureMeasure ⟨by norm_num, by norm_num⟩
  rw [hasScoreAt_iff]
  refine ⟨hprob_half, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)]
      with h hh
    exact isProbabilityMeasure_sukosdMixtureMeasure ⟨by linarith [hh.1], by linarith [hh.2]⟩
  let dom : ℝ → ℝ := fun x ↦
    if x ≤ (3 / 4) * sukosdLeftEndpoint then 0
    else if x ≤ 300 then 10 ^ 19 * Real.exp 2500
    else 10 ^ 30 * (x ^ (-23 / 10 : ℝ) + x ^ (-3 : ℝ))
  have hdom_nn : ∀ x : ℝ, 0 ≤ dom x := by
    intro x; dsimp only[dom]
    split_ifs with h1 h2
    · exact le_rfl
    · positivity
    · push Not at h2; positivity
  have hdom_int : Integrable dom := by
    have h_eq_ind : dom = fun x ↦
        (Set.Ioc ((3 / 4) * sukosdLeftEndpoint) 300).indicator (fun _ ↦ 10 ^ 19 * Real.exp 2500) x +
        (Set.Ioi (300 : ℝ)).indicator
          (fun y ↦ 10 ^ 30 * (y ^ (-23 / 10 : ℝ) + y ^ (-3 : ℝ))) x := by
      ext x
      dsimp only[dom]
      by_cases h1 : x ≤ (3 / 4) * sukosdLeftEndpoint
      · have hnot1 : x ∉ Set.Ioc ((3 / 4) * sukosdLeftEndpoint) 300 := fun hx ↦ by linarith [hx.1]
        have hnot2 : x ∉ Set.Ioi (300 : ℝ) := fun hx ↦ by
          have : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
          linarith [show (300 : ℝ) < x from hx]
        simp[h1, hnot1, hnot2]
      · push Not at h1
        by_cases h2 : x ≤ 300
        · have hmem1 : x ∈ Set.Ioc ((3 / 4) * sukosdLeftEndpoint) 300 := ⟨h1, h2⟩
          have hnot2 : x ∉ Set.Ioi (300 : ℝ) := fun hx ↦ by linarith [show (300 : ℝ) < x from hx]
          simp[not_le.mpr h1, h2, hmem1, hnot2]
        · push Not at h2
          have hnot1 : x ∉ Set.Ioc ((3 / 4) * sukosdLeftEndpoint) 300 := fun hx ↦ by linarith [hx.2]
          have hmem2 : x ∈ Set.Ioi (300 : ℝ) := h2
          simp[not_le.mpr h1, not_le.mpr h2, hnot1, hmem2]
    rw [h_eq_ind]
    refine Integrable.add ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · rw [integrable_indicator_iff measurableSet_Ioi]
      exact ((integrableOn_rpow_Ioi_300 (by norm_num)).add
        (integrableOn_rpow_Ioi_300 (by norm_num))).const_mul (10 ^ 30)
  have h_dqm_eq :
      (fun h : ℝ ↦ h⁻¹ ^ 2 *
        dqmRemainderSq (sukosdMixtureMeasure (1 / 2)) (sukosdMixtureMeasure (1 / 2 + h)) h
          shapeScoreLp) =ᶠ[𝓝[≠] 0]
      fun h : ℝ ↦ ∫ x : ℝ,
        ((Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) - Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h -
          (1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2 := by
    have hnhds : Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ)
      := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh hh_ne
    have hh_ne0 : h ≠ 0 := hh_ne
    have hp_ioo : (1 / 2 + h) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have : IsProbabilityMeasure (sukosdMixtureMeasure (1 / 2 + h)) :=
      isProbabilityMeasure_sukosdMixtureMeasure hp_ioo
    have hac1 : sukosdMixtureMeasure (1 / 2 + h) ≪ volume := withDensity_absolutelyContinuous _ _
    have hac2 : sukosdMixtureMeasure (1 / 2) ≪ volume := withDensity_absolutelyContinuous _ _
    have hrn1 : (sukosdMixtureMeasure (1 / 2 + h)).rnDeriv volume =ᵐ[volume]
        (fun x ↦ ENNReal.ofReal (sukosdMixturePDF (1 / 2 + h) x)) := by
      rw [sukosdMixtureMeasure_def]
      exact Measure.rnDeriv_withDensity volume
        (ENNReal.measurable_ofReal.comp (measurable_sukosdMixturePDF (1 / 2 + h)))
    have hrn2 : (sukosdMixtureMeasure (1 / 2)).rnDeriv volume =ᵐ[volume]
        (fun x ↦ ENNReal.ofReal (sukosdMixturePDF (1 / 2) x)) := by
      rw [sukosdMixtureMeasure_def]
      exact Measure.rnDeriv_withDensity volume
        (ENNReal.measurable_ofReal.comp (measurable_sukosdMixturePDF (1 / 2)))
    have hu_ae : ∀ᵐ x ∂volume,
        ENNReal.ofReal (sukosdMixturePDF (1 / 2) x) ≠ 0 →
          (shapeScoreLp : ℝ → ℝ) x = shapeScoreFun (1 / 2) x :=
      (ae_withDensity_iff
        (ENNReal.measurable_ofReal.comp (measurable_sukosdMixturePDF (1 / 2)))).mp
        shapeScoreLp_ae_eq
    rw [dqmRemainderSq_eq_integral_of_ac hac2 hac1 h shapeScoreLp]
    have h_int_congr :
        (∫ x : ℝ, (Real.sqrt (((sukosdMixtureMeasure (1 / 2 + h)).rnDeriv volume x).toReal) -
            Real.sqrt (((sukosdMixtureMeasure (1 / 2)).rnDeriv volume x).toReal) -
            (h / 2) * shapeScoreLp x *
              Real.sqrt (((sukosdMixtureMeasure (1 / 2)).rnDeriv volume x).toReal)) ^ 2) =
        h ^ 2 * ∫ x : ℝ,
          ((Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) -
              Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h -
            (1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hrn1, hrn2, hu_ae] with x hx1 hx2 hxu
      rw [hx1, hx2, ENNReal.toReal_ofReal (sukosdMixturePDF_nonneg hp_ioo x),
        ENNReal.toReal_ofReal (sukosdMixturePDF_nonneg ⟨by norm_num, by norm_num⟩ x)]
      by_cases hg0 : sukosdMixturePDF (1 / 2) x = 0
      · rw [hg0, Real.sqrt_zero, sub_zero, mul_zero, sub_zero, mul_zero, sub_zero]
        field_simp [hh_ne0]
      · have hne : ENNReal.ofReal (sukosdMixturePDF (1 / 2) x) ≠ 0 := by
          have hg_pos : 0 < sukosdMixturePDF (1 / 2) x :=
            lt_of_le_of_ne (sukosdMixturePDF_nonneg ⟨by norm_num, by norm_num⟩ x) (Ne.symm hg0)
          exact (ENNReal.ofReal_pos.mpr hg_pos).ne'
        rw [hxu hne]
        field_simp [hh_ne0]
    rw [h_int_congr]
    field_simp [hh_ne0]
  rw [tendsto_congr' h_dqm_eq]
  let F_h : ℝ → ℝ → ℝ := fun h x ↦
    ((Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) - Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h -
      (1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2
  have h_pt_tendsto : ∀ x : ℝ, Tendsto (fun h : ℝ ↦ F_h h x) (𝓝[≠] 0) (𝓝 0) := by
    intro x
    dsimp only[F_h]
    by_cases hx : (1 / 2) * sukosdLeftEndpoint < x
    · have hg0 : 0 < sukosdMixturePDF (1 / 2) x :=
        sukosdMixturePDF_pos_of_gt ⟨by norm_num, by norm_num⟩
          (by rw [← sukosdLeftEndpoint_def]; linarith)
      have hderiv_g : HasDerivAt (fun p : ℝ ↦ sukosdMixturePDF p x)
          (sukosdMixturePDFDeriv (1 / 2) x) (1 / 2) :=
        hasDerivAt_sukosdMixturePDF ⟨by norm_num, by norm_num⟩
          (by rw [← sukosdLeftEndpoint_def]; linarith)
      have hderiv_sqrt : HasDerivAt (fun p : ℝ ↦ Real.sqrt (sukosdMixturePDF p x))
          (sukosdMixturePDFDeriv (1 / 2) x / (2
            * Real.sqrt (sukosdMixturePDF (1 / 2) x))) (1 / 2) :=
        hderiv_g.sqrt hg0.ne'
      have hslope : Tendsto (fun h : ℝ ↦
          (Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) - Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h)
          (𝓝[≠] 0)
          (𝓝 (sukosdMixturePDFDeriv (1 / 2) x / (2 * Real.sqrt (sukosdMixturePDF (1 / 2) x)))) :=
        hderiv_sqrt.tendsto_slope_zero.congr fun h ↦ by rw [smul_eq_mul, inv_mul_eq_div]
      have hval_eq : sukosdMixturePDFDeriv (1 / 2) x / (2
        * Real.sqrt (sukosdMixturePDF (1 / 2) x)) =
          (1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x) := by
        rw [shapeScoreFun_def]; simp only[hg0, ↓reduceIte]
        have hsq : Real.sqrt (sukosdMixturePDF (1 / 2) x) ^ 2 = sukosdMixturePDF (1 / 2) x :=
          Real.sq_sqrt hg0.le
        have hsqrt_ne : Real.sqrt (sukosdMixturePDF (1 / 2) x) ≠ 0 := (Real.sqrt_pos.mpr hg0).ne'
        calc
          sukosdMixturePDFDeriv (1 / 2) x / (2 * Real.sqrt (sukosdMixturePDF (1 / 2) x))
              = (sukosdMixturePDFDeriv (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x)) /
                  (2 * Real.sqrt (sukosdMixturePDF (1 / 2) x) ^ 2) := by
                field_simp [hsqrt_ne]
          _ = (1 / 2) * (sukosdMixturePDFDeriv (1 / 2) x / sukosdMixturePDF (1 / 2) x) *
                Real.sqrt (sukosdMixturePDF (1 / 2) x) := by
                rw [hsq]; ring
      rw [hval_eq] at hslope
      have hsub := hslope.sub_const
        ((1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x))
      rw [sub_self] at hsub
      simpa using hsub.pow 2
    · push Not at hx
      have hderiv_sqrt := hasDerivAt_sqrt_sukosdMixturePDF (p := 1 / 2) (x := x)
        ⟨by norm_num, by norm_num⟩
      have hnot : ¬ (1 - (1 / 2 : ℝ)) * sukosdLeftEndpoint < x := by linarith
      simp only [hnot, ↓reduceIte] at hderiv_sqrt
      have hslope : Tendsto (fun h : ℝ ↦
          (Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) -
            Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h) (𝓝[≠] 0) (𝓝 0) :=
        hderiv_sqrt.tendsto_slope_zero.congr fun h ↦ by rw [smul_eq_mul, inv_mul_eq_div]
      have hg_0 : sukosdMixturePDF (1 / 2) x = 0 :=
        sukosdMixturePDF_eq_zero_of_le ⟨by norm_num, by norm_num⟩ (by linarith)
      have h_eq : (fun h : ℝ ↦
          ((Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) -
            Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h -
            (1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2) =
          (fun h : ℝ ↦
            ((Real.sqrt (sukosdMixturePDF (1 / 2 + h) x) -
              Real.sqrt (sukosdMixturePDF (1 / 2) x)) / h) ^ 2) := by
        ext h
        rw [hg_0, Real.sqrt_zero, mul_zero, sub_zero]
      rw [h_eq]
      simpa using hslope.pow 2
  have h_dom_bound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ x : ℝ, ‖F_h h x‖ ≤ dom x := by
    have hnhds : Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ)
      := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh hh_ne x
    have hh_ne0 : h ≠ 0 := hh_ne
    have hp_ioo : (1 / 2 + h) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
    dsimp only[F_h]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx_le : x ≤ (3 / 4) * sukosdLeftEndpoint
    · have hg_h : sukosdMixturePDF (1 / 2 + h) x = 0 :=
        sukosdMixturePDF_eq_zero_of_le hp_ioo (by nlinarith [hh.1, hv0_neg])
      have hg_0 : sukosdMixturePDF (1 / 2) x = 0 :=
        sukosdMixturePDF_eq_zero_of_le ⟨by norm_num, by norm_num⟩ (by nlinarith [hv0_neg])
      rw [hg_h, hg_0, Real.sqrt_zero, sub_self, zero_div, mul_zero, sub_zero,
        zero_pow (by norm_num)]
      exact hdom_nn x
    · push Not at hx_le
      let s : ℝ → ℝ := fun p ↦ Real.sqrt (sukosdMixturePDF p x)
      let s' : ℝ → ℝ := fun p ↦
        if (1 - p) * sukosdLeftEndpoint < x then
          sukosdMixturePDFDeriv p x / (2 * Real.sqrt (sukosdMixturePDF p x))
        else 0
      have hs_diff : ∀ c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), HasDerivAt s (s' c) c := fun c hc ↦
        hasDerivAt_sqrt_sukosdMixturePDF ⟨by linarith [hc.1], by linarith [hc.2]⟩
      obtain ⟨c, hc_icc, hc_ioo, hslope_eq⟩ : ∃ c, c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
          c ∈ Set.Ioo (0 : ℝ) 1 ∧ (s (1 / 2 + h) - s (1 / 2)) / h = s' c := by
        rcases lt_or_gt_of_ne hh_ne0 with hneg | hpos
        · obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope s s'
            (by linarith : (1 / 2 : ℝ) + h < 1 / 2)
            (fun c hc ↦ (hs_diff c ⟨by linarith [hc.1, hh.1],
              by linarith [hc.2]⟩).continuousAt.continuousWithinAt)
            (fun c hc ↦ hs_diff c ⟨by linarith [hc.1, hh.1], by linarith [hc.2]⟩)
          have hc_icc : c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
            ⟨by linarith [hc_mem.1, hh.1], by linarith [hc_mem.2]⟩
          refine ⟨c, hc_icc, ⟨by linarith [hc_icc.1], by linarith [hc_icc.2]⟩, ?_⟩
          rw [hc_mvt]
          have h1 : 1 / 2 - (1 / 2 + h) = -h := by ring
          rw [h1]
          field_simp [hh_ne0]
          ring
        · obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope s s'
            (by linarith : (1 / 2 : ℝ) < 1 / 2 + h)
            (fun c hc ↦ (hs_diff c ⟨by linarith [hc.1],
              by linarith [hc.2, hh.2]⟩).continuousAt.continuousWithinAt)
            (fun c hc ↦ hs_diff c ⟨by linarith [hc.1], by linarith [hc.2, hh.2]⟩)
          have hc_icc : c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
            ⟨by linarith [hc_mem.1], by linarith [hc_mem.2, hh.2]⟩
          refine ⟨c, hc_icc, ⟨by linarith [hc_icc.1], by linarith [hc_icc.2]⟩, ?_⟩
          rw [hc_mvt]
          have h1 : (1 / 2 + h) - (1 / 2 : ℝ) = h := by ring
          rw [h1]
      have hterm1_sq : ((s (1 / 2 + h) - s (1 / 2)) / h) ^ 2 ≤
          (1 / 4) * (sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x) := by
        rw [hslope_eq]
        dsimp only[s']
        split_ifs with hxc
        · have hgc_pos : 0 < sukosdMixturePDF c x := sukosdMixturePDF_pos_of_gt hc_ioo hxc
          rw [div_pow, mul_pow, Real.sq_sqrt hgc_pos.le]
          have : sukosdMixturePDFDeriv c x ^ 2 / (2 ^ 2 * sukosdMixturePDF c x) =
              (1 / 4) * (sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x) := by ring
          exact this.le
        · push Not at hxc
          have hgc0 : sukosdMixturePDF c x = 0 := sukosdMixturePDF_eq_zero_of_le hc_ioo hxc
          simp[hgc0]
      have hterm2_sq : ((1 / 2) * shapeScoreFun (1 / 2) x
        * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2 =
          (1 / 4) * (sukosdMixturePDFDeriv (1 / 2) x ^ 2 / sukosdMixturePDF (1 / 2) x) := by
        by_cases hx0 : (1 - (1 / 2 : ℝ)) * sukosdLeftEndpoint < x
        · have hg0_pos : 0 < sukosdMixturePDF (1 / 2) x :=
            sukosdMixturePDF_pos_of_gt ⟨by norm_num, by norm_num⟩ hx0
          rw [shapeScoreFun_def]; simp only[hg0_pos, ↓reduceIte]
          have hsq : Real.sqrt (sukosdMixturePDF (1 / 2) x) ^ 2 = sukosdMixturePDF (1 / 2) x :=
            Real.sq_sqrt hg0_pos.le
          have hg0_ne : sukosdMixturePDF (1 / 2) x ≠ 0 := hg0_pos.ne'
          calc
            ((1 / 2) * (sukosdMixturePDFDeriv (1 / 2) x / sukosdMixturePDF (1 / 2) x) *
                Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2
                = (1 / 4) * (sukosdMixturePDFDeriv (1 / 2) x ^ 2 / sukosdMixturePDF (1 / 2) x ^ 2) *
                    Real.sqrt (sukosdMixturePDF (1 / 2) x) ^ 2 := by ring
            _ = (1 / 4) * (sukosdMixturePDFDeriv (1 / 2) x ^ 2 / sukosdMixturePDF (1 / 2) x) := by
                  rw [hsq]; field_simp [hg0_ne]
        · push Not at hx0
          have hg00 : sukosdMixturePDF (1 / 2) x = 0 :=
            sukosdMixturePDF_eq_zero_of_le ⟨by norm_num, by norm_num⟩ hx0
          rw [hg00, Real.sqrt_zero, mul_zero, zero_pow (by norm_num), div_zero, mul_zero]
      have h_ab : ((s (1 / 2 + h) - s (1 / 2)) / h -
          (1 / 2) * shapeScoreFun (1 / 2) x * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2 ≤
          (1 / 2) * (sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x) +
            (1 / 2) * (sukosdMixturePDFDeriv (1 / 2) x ^ 2 / sukosdMixturePDF (1 / 2) x) := by
        have h1 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
          nlinarith [sq_nonneg (a + b)]
        calc
          _ ≤ 2 * ((s (1 / 2 + h) - s (1 / 2)) / h) ^ 2 +
                2 * ((1 / 2) * shapeScoreFun (1 / 2) x
                  * Real.sqrt (sukosdMixturePDF (1 / 2) x)) ^ 2 :=
              h1 _ _
          _ ≤ (1 / 2) * (sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x) +
                (1 / 2) * (sukosdMixturePDFDeriv (1 / 2) x ^ 2 / sukosdMixturePDF (1 / 2) x) := by
              linarith [hterm1_sq, hterm2_sq]
      have hhalf_icc : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4) (3 / 4) := ⟨by norm_num, by norm_num⟩
      dsimp only[dom]
      simp only[not_le.mpr hx_le, ↓reduceIte]
      by_cases hx300 : x ≤ 300
      · simp only[hx300, ↓reduceIte]
        have hb1 := sukosdMixturePDF_local_ratio_le hc_icc hx300
        have hb2 := sukosdMixturePDF_local_ratio_le hhalf_icc hx300
        linarith
      · push Not at hx300
        simp only[not_le.mpr hx300, ↓reduceIte]
        have hb1 := sukosdMixturePDF_tail_ratio_le hc_icc hx300
        have hb2 := sukosdMixturePDF_tail_ratio_le hhalf_icc hx300
        linarith
  have h_meas_F : ∀ᶠ h : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (F_h h) volume := by
    have hnhds : Set.Ioo (-1 / 4 : ℝ) (1 / 4) ∈ 𝓝 (0 : ℝ)
      := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds] with h _
    dsimp only[F_h]
    exact (((((measurable_sukosdMixturePDF (1 / 2 + h)).sqrt.sub
      (measurable_sukosdMixturePDF (1 / 2)).sqrt).div_const h).sub
      ((measurable_const.mul (measurable_shapeScoreFun (1 / 2))).mul
        (measurable_sukosdMixturePDF (1 / 2)).sqrt)).pow_const 2).aestronglyMeasurable
  have htend := tendsto_integral_filter_of_dominated_convergence (F := F_h) (bound := dom)
    (f := fun _ ↦ (0 : ℝ)) h_meas_F (h_dom_bound.mono fun _ hx ↦ ae_of_all _ hx) hdom_int
    (ae_of_all _ h_pt_tendsto)
  rw [integral_zero] at htend
  exact htend

/-- Exact identification `(fisherInfo sukosdMixtureMeasure (1 / 2)).toReal
  = shapeFisherInfo (1 / 2)`. -/
theorem toReal_fisherInfo_sukosdMixtureMeasure_half :
    (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal = shapeFisherInfo (1 / 2) := by
  have hscore := hasScoreAt_sukosdMixtureMeasure_half
  have h_sq_eq :
      (∫ x : ℝ, (shapeScoreLp x) ^ 2 ∂(sukosdMixtureMeasure (1 / 2))) =
        ∫ x : ℝ, shapeScoreFun (1 / 2) x ^ 2 ∂(sukosdMixtureMeasure (1 / 2)) :=
    integral_congr_ae (shapeScoreLp_ae_eq.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rw [hscore.toReal_fisherInfo_eq_integral_sq, h_sq_eq,
    shapeFisherInfo_def, sukosdMixtureMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (μ := volume)
      (f := fun x ↦ ENNReal.ofReal (sukosdMixturePDF (1 / 2) x))
      (ENNReal.measurable_ofReal.comp (measurable_sukosdMixturePDF (1 / 2)))
      (ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sukosdMixturePDF_nonneg ⟨by norm_num, by norm_num⟩ x), smul_eq_mul]
  ring

end QuadraticMeanScoreAtHalf

end Papers.arxiv_1801_03055
