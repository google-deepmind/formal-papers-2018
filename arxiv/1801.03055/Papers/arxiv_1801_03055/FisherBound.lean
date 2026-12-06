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

public import Papers.arxiv_1801_03055.FisherScore
public import Papers.arxiv_1801_03055.FisherTail200
public import Papers.arxiv_1801_03055.FisherNumericStep
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Certified Upper Bound on SHAPE Fisher Information and Lemma 4

Combines the analytic left-tail bound (`leftTail_fisherInfo_le`), the narrow left-gap bound
on `(-247/10000, -19/1000]` (`leftGap_fisherInfo_le`), the certified numerical interval/ODE
integration bound on `(-19/1000, 200]` (`midInterval_fisherInfo_le`), and the analytic
right-tail bound on `(200, ∞)` (`rightTail200_fisherInfo_le`) to prove:
- `shapeFisherInfo_half_le`: `shapeFisherInfo (1 / 2) ≤ 215 / 100` (`I(0.5) ≤ 2.15`, line 517);
- `lemma4_cramerRao_half`: Lemma 4 (lines 460–462),
  `1 / ((215 / 100 : ℝ) * n) ≤ variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2))`
  for any locally unbiased estimator `T` around `p = 1 / 2`;
- `cramerRao_sukosd_half_general`: the general Cramér–Rao variance lower bound at `p = 1 / 2`
  for any estimator `T` with local expectation function `g`, together with a concrete bounded
  indicator witness `exists_sukosd_cramerRao_witness` having strictly nonzero sensitivity
  `0 < deriv g (1 / 2) ^ 2`;
- `sample_size_ge_47_of_std_le_one_tenth`: the sample-size lower bound `47 ≤ n` when the standard
  deviation of an unbiased estimator is at most `1 / 10 = 0.1` (line 517).

## Main declarations

- `rightTail200_fisherInfo_le`: $\int_{200}^{\infty} I_{1\mathrm{D}}(t)\,dt \le 10^{-3}$.
- `shapeFisherInfo_half_le`, `fisherInfo_sukosdMixtureMeasure_half_le`: $I(1/2) \le 2.15$.
- `shapeFisherInfo_half_pos`, `fisherInfo_sukosdMixtureMeasure_half_pos`: $0 < I(1/2)$.
- `lemma4_cramerRao_half`: Lemma 4.
- `cramerRao_sukosd_half_general`, `exists_sukosd_cramerRao_witness`: general Cramér–Rao bound at
  $p = 1/2$ and non-vacuity witness with strictly positive Fisher sensitivity.
- `sample_size_ge_47_of_std_le_one_tenth`, `sample_size_ge_47_of_variance_le`: $n \ge 47$ threshold
  at standard deviation $\le 0.1$.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2:
  Lemma 4 (lines 460–462) and numerical Fisher information bound $I(0.5) = 2.15$,
  sample-size threshold $n \ge 47$ for $\mathrm{SD}(\hat{p}) \le 0.1$ (line 517).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section CertifiedFisherBoundAndLemma4

private lemma sukosdLambda_posB : 0 < sukosdLambda := by norm_num [sukosdLambda_def]
private lemma sukosdXi_posB : 0 < sukosdXi := by norm_num [sukosdXi_def]
private lemma sukosdSigma_posB : 0 < sukosdSigma := by norm_num [sukosdSigma_def]

private lemma pairedShapePDF_nonnegB (v : ℝ) : 0 ≤ pairedShapePDF v :=
  gevShapePDF_nonneg sukosdSigma_posB v

private lemma exp_neg_one_le_four_ninthsB : Real.exp (-1) ≤ 4 / 9 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (1 / 2 : ℝ) ^ 2 := by gcongr
      _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)

private lemma zVal_eqB (v : ℝ) :
    1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) =
      (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
  rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]
  field_simp [sukosdXi_posB.ne', sukosdSigma_posB.ne']
  ring

private lemma zVal_posB {v : ℝ} (hv : sukosdLeftEndpoint < v) :
    0 < 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) := by
  rw [zVal_eqB]
  exact mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (sub_pos.mpr hv)

private lemma integral_Ioi_gev_tail_190 :
    IntegrableOn (fun v : ℝ ↦ (1 / sukosdSigma) *
        ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi))
      (Set.Ioi 190) ∧
      (∫ v in Set.Ioi (190 : ℝ), (1 / sukosdSigma) *
        ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) =
      ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
  have hv0_lt : sukosdLeftEndpoint < 190 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  let F : ℝ → ℝ := fun v ↦
    -(((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 / sukosdXi))
  have hF_deriv : ∀ v ∈ Set.Ioi (190 : ℝ),
      HasDerivAt F ((1 / sukosdSigma) *
        ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) v := by
    intro v hv
    have hv_gt : sukosdLeftEndpoint < v := lt_trans hv0_lt hv.out
    have h_lin : HasDerivAt (fun x : ℝ ↦ (sukosdXi / sukosdSigma) * (x - sukosdLeftEndpoint))
        (sukosdXi / sukosdSigma) v := by
      simpa using ((hasDerivAt_id v).sub_const sukosdLeftEndpoint).const_mul
        (sukosdXi / sukosdSigma)
    have hpos : 0 < (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
      mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (sub_pos.mpr hv_gt)
    refine (h_lin.rpow_const (p := -1 / sukosdXi) (Or.inl hpos.ne')).neg.congr_deriv ?_
    rw [show -1 / sukosdXi - 1 = -1 - 1 / sukosdXi by ring]
    field_simp [sukosdXi_posB.ne', sukosdSigma_posB.ne']
  have hF_nonneg : ∀ v ∈ Set.Ioi (190 : ℝ),
      0 ≤ (1 / sukosdSigma) *
        ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) := fun v hv ↦
    mul_nonneg (by positivity [sukosdSigma_posB])
      (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
        (by linarith [hv.out])) _)
  have hF_cont : ContinuousWithinAt F (Set.Ici 190) 190 := by
    have hpos : 0 < (sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint) :=
      mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (sub_pos.mpr hv0_lt)
    exact ((((continuous_id.sub continuous_const).const_mul
      (sukosdXi / sukosdSigma)).continuousAt.rpow_const
      (Or.inl hpos.ne')).neg).continuousWithinAt
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have harg : Tendsto (fun v : ℝ ↦ (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint))
        atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-sukosdLeftEndpoint) tendsto_id).const_mul_atTop
        (div_pos sukosdXi_posB sukosdSigma_posB)
    have hrpow : Tendsto (fun u : ℝ ↦ u ^ (-1 / sukosdXi)) atTop (𝓝 0) := by
      simpa [show (-1 / sukosdXi : ℝ) = -(1 / sukosdXi) by ring] using
        tendsto_rpow_neg_atTop (one_div_pos.mpr sukosdXi_posB)
    simpa [F] using (hrpow.comp harg).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hF_nonneg hF_tendsto, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hF_nonneg hF_tendsto]
  simp [F]

private lemma sukosdM0_integral_Ioi_200_le :
    IntegrableOn sukosdM0 (Set.Ioi 200) ∧
      ∫ t in Set.Ioi 200, sukosdM0 t ≤
        (1 / sukosdLambda) *
          (Real.exp (-(10 * sukosdLambda)) +
            ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi)) := by
  have hv0_lt_b : sukosdLeftEndpoint < 190 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have h_pt : ∀ t ∈ Set.Ioi (200 : ℝ),
      sukosdM0 t ≤ Real.exp (-(sukosdLambda * (t - 190))) +
        ∫ v in Set.Ioc 190 t, Real.exp (-(sukosdLambda * (t - v))) *
          ((1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) := by
    intro t ht
    have ht_gt : 200 < t := ht.out
    have hdisj_t : Disjoint (Set.Ioc sukosdLeftEndpoint 190) (Set.Ioc 190 t) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have hunion : Set.Ioc sukosdLeftEndpoint t =
        Set.Ioc sukosdLeftEndpoint 190 ∪ Set.Ioc 190 t :=
      (Set.Ioc_union_Ioc_eq_Ioc hv0_lt_b.le (by linarith)).symm
    rw [sukosdM0_def, hunion, setIntegral_union hdisj_t measurableSet_Ioc
      ((integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      ((integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_left hv0_lt_b.le))]
    have hA : (∫ v in Set.Ioc sukosdLeftEndpoint 190,
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
        Real.exp (-(sukosdLambda * (t - 190))) := by
      have h1 : (∫ v in Set.Ioc sukosdLeftEndpoint 190,
          Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
          ∫ v in Set.Ioc sukosdLeftEndpoint 190,
            Real.exp (-(sukosdLambda * (t - 190))) * pairedShapePDF v := by
        refine setIntegral_mono_on
          ((integrableOn_exp_mul_pairedShapePDF' t).mono_set
            (Set.Ioc_subset_Ioc_right (by linarith)))
          (integrable_pairedShapePDF'.const_mul _).integrableOn measurableSet_Ioc fun v hv ↦ ?_
        have hfp := pairedShapePDF_nonnegB v
        have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤
            Real.exp (-(sukosdLambda * (t - 190))) :=
          Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hv.2])
        gcongr
      rw [integral_const_mul] at h1
      have h2 : (∫ v in Set.Ioc sukosdLeftEndpoint 190, pairedShapePDF v) ≤ 1 := by
        calc (∫ v in Set.Ioc sukosdLeftEndpoint 190, pairedShapePDF v)
            ≤ ∫ v, pairedShapePDF v :=
              setIntegral_le_integral integrable_pairedShapePDF'
                (ae_of_all _ fun v ↦ pairedShapePDF_nonnegB v)
          _ = 1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_posB sukosdSigma_posB
      nlinarith [Real.exp_pos (-(sukosdLambda * (t - 190)))]
    have hB : (∫ v in Set.Ioc 190 t,
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
        ∫ v in Set.Ioc 190 t, Real.exp (-(sukosdLambda * (t - v))) *
          ((1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) := by
      refine setIntegral_mono_on
        ((integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_left hv0_lt_b.le))
        ?_ measurableSet_Ioc fun v hv ↦ ?_
      · refine (integrableOn_const (C := (1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi))
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
        · exact ((Real.measurable_exp.comp (by fun_prop)).mul
            (measurable_const.mul
              ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)))
            |>.aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
          have hz_v : 0 < (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
            mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (by linarith [hv.1])
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity [sukosdSigma_posB]) (Real.rpow_nonneg hz_v.le _)))]
          have hexp1 : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le (sub_nonneg.mpr hv.2)))
          have hpow : ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) ≤
              ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) :=
            Real.rpow_le_rpow_of_nonpos
              (mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (by linarith))
              (mul_le_mul_of_nonneg_left (by linarith [hv.1])
                (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le))
              (by norm_num [sukosdXi_def])
          have h_nn : 0 ≤ (1 / sukosdSigma) *
              ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) :=
            mul_nonneg (by positivity [sukosdSigma_posB]) (Real.rpow_nonneg hz_v.le _)
          have hsig_nn : 0 ≤ (1 / sukosdSigma : ℝ) := by positivity [sukosdSigma_posB]
          calc Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
                ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi))
              ≤ 1 * ((1 / sukosdSigma) *
                  ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^
                    (-1 - 1 / sukosdXi)) := by gcongr
            _ = (1 / sukosdSigma) *
                  ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^
                    (-1 - 1 / sukosdXi) := by ring
      · have hv_gt : sukosdLeftEndpoint < v := by linarith [hv.1]
        have hz_eq := zVal_eqB v
        have hz_pos := zVal_posB hv_gt
        rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs; simp_rw [hz_eq]
        have hexp_u : Real.exp (-(((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^
            (-1 / sukosdXi))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
            (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
              (sub_nonneg.mpr hv_gt.le)) _))
        have h_nn : 0 ≤ Real.exp (-(sukosdLambda * (t - v))) := (Real.exp_pos _).le
        have h_nn2 : 0 ≤ (1 / sukosdSigma) *
            ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) :=
          mul_nonneg (by positivity [sukosdSigma_posB]) (Real.rpow_nonneg
            (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
              (sub_nonneg.mpr hv_gt.le)) _)
        calc Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
              ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi) *
              Real.exp (-(((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^
                (-1 / sukosdXi))))
            ≤ Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
                ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^
                  (-1 - 1 / sukosdXi) * 1) := by gcongr
          _ = Real.exp (-(sukosdLambda * (t - v))) * ((1 / sukosdSigma) *
                ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)) := by
              ring
    linarith
  let g_tail : ℝ → ℝ := fun v ↦ (1 / sukosdSigma) *
    ((sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / sukosdXi)
  let hB_fn : ℝ → ℝ := fun t ↦
    ∫ v in Set.Ioc 190 t, Real.exp (-(sukosdLambda * (t - v))) * g_tail v
  have hB_lint :
      (∫⁻ t in Set.Ioi (200 : ℝ), ENNReal.ofReal (hB_fn t)) ≤
      ENNReal.ofReal ((1 / sukosdLambda) * ∫ v in Set.Ioi 190, g_tail v) := by
    let μt : Measure ℝ := volume.restrict (Set.Ioi 200)
    let μv : Measure ℝ := volume.restrict (Set.Ioi 190)
    let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
      (if p.2 ≤ p.1 then Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2 else 0)
    have hK_meas : Measurable K := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2) :=
        (Real.measurable_exp.comp (by fun_prop)).mul
          ((measurable_const.mul
            ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)).comp
            measurable_snd)
      exact (h1.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const).ennreal_ofReal
    have h_lhs_eq : (∫⁻ t in Set.Ioi (200 : ℝ), ENNReal.ofReal (hB_fn t)) =
        ∫⁻ t, ∫⁻ v, K (t, v) ∂μv ∂μt := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have h_int_v : IntegrableOn (fun v ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v)
          (Set.Ioc 190 t) := by
        refine (integrableOn_const (C := g_tail 190)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
        · exact ((Real.measurable_exp.comp (by fun_prop)).mul
            (measurable_const.mul
              ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)))
            |>.aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
          have hz_v : 0 < (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
            mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (by linarith [hv.1])
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (by positivity [sukosdSigma_posB]) (Real.rpow_nonneg hz_v.le _)))]
          have hexp1 : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le (sub_nonneg.mpr hv.2)))
          have hg_le : g_tail v ≤ g_tail 190 := by
            dsimp only [g_tail]
            have h1 : 0 ≤ (1 / sukosdSigma : ℝ) := by positivity [sukosdSigma_posB]
            have h2 : 0 < (sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint) :=
              mul_pos (div_pos sukosdXi_posB sukosdSigma_posB) (by linarith)
            have h3 : (sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint) ≤
                (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) :=
              mul_le_mul_of_nonneg_left (by linarith [hv.1])
                (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
            have h4 : -1 - 1 / sukosdXi ≤ 0 := by
              have : 0 < 1 / sukosdXi := by positivity [sukosdXi_posB]
              linarith
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 h3 h4) h1
          have hg_nn : 0 ≤ g_tail v :=
            mul_nonneg (by positivity [sukosdSigma_posB]) (Real.rpow_nonneg hz_v.le _)
          calc Real.exp (-(sukosdLambda * (t - v))) * g_tail v ≤ 1 * g_tail 190 := by gcongr
            _ = g_tail 190 := one_mul _
      dsimp only [hB_fn, μv]
      rw [ofReal_integral_eq_lintegral_ofReal h_int_v
        (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (by positivity [sukosdSigma_posB])
            (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
              (by linarith [hv.1])) _)))]
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun v ↦ ?_
      by_cases hv1 : 190 < v
      · by_cases hv2 : v ≤ t
        · rw [Set.indicator_of_mem (show v ∈ Set.Ioc 190 t from ⟨hv1, hv2⟩),
            Set.indicator_of_mem (show v ∈ Set.Ioi 190 from hv1)]
          dsimp only [K]; simp only [hv2, ↓reduceIte]
        · rw [Set.indicator_of_notMem (fun h : v ∈ Set.Ioc 190 t ↦ hv2 h.2),
            Set.indicator_of_mem (show v ∈ Set.Ioi 190 from hv1)]
          dsimp only [K]; simp only [hv2, ↓reduceIte, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem (fun h : v ∈ Set.Ioc 190 t ↦ hv1 h.1),
          Set.indicator_of_notMem (fun h : v ∈ Set.Ioi 190 ↦ hv1 h)]
    have h_inner_v : ∀ v ∈ Set.Ioi (190 : ℝ),
        (∫⁻ t, K (t, v) ∂μt) ≤ ENNReal.ofReal (1 / sukosdLambda) * ENNReal.ofReal (g_tail v) := by
      intro v hv
      have hv_gt : 190 < v := hv.out
      have hg_nn : 0 ≤ g_tail v :=
        mul_nonneg (by positivity [sukosdSigma_posB])
          (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
            (by linarith)) _)
      have h_le_Ici : (∫⁻ t, K (t, v) ∂μt) ≤
          ∫⁻ t in Set.Ici v, ENNReal.ofReal (Real.exp (-(sukosdLambda * (t - v))) * g_tail v) := by
        dsimp only [μt]
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_mono fun t ↦ ?_
        by_cases ht1 : 200 < t
        · rw [Set.indicator_of_mem ht1]; dsimp only [K]
          split_ifs with hv2
          · rw [Set.indicator_of_mem hv2]
          · simp
        · rw [Set.indicator_of_notMem ht1]; simp
      have h_ici_ioi :
          (∫⁻ t in Set.Ici v, ENNReal.ofReal (Real.exp (-(sukosdLambda * (t - v))) * g_tail v)) =
          ∫⁻ t in Set.Ioi v, ENNReal.ofReal (Real.exp (-(sukosdLambda * (t - v))) * g_tail v) :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
      rw [h_ici_ioi] at h_le_Ici
      have hint_t : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v)
          (Set.Ioi v) := by
        have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v) =
            fun t ↦ (Real.exp (sukosdLambda * v) * g_tail v) * Real.exp (-(sukosdLambda * t)) := by
          ext t
          rw [show -(sukosdLambda * (t - v)) = sukosdLambda * v + -(sukosdLambda * t) by ring,
            Real.exp_add]
          ring
        rw [h_eq]; exact (integral_Ioi_exp_neg_mul sukosdLambda_posB).1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le hg_nn)] at h_le_Ici
      have h_eval : (∫ t in Set.Ioi v, Real.exp (-(sukosdLambda * (t - v))) * g_tail v) =
          (1 / sukosdLambda) * g_tail v := by
        have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - v))) * g_tail v) =
            fun t ↦ (Real.exp (sukosdLambda * v) * g_tail v) * Real.exp (-(sukosdLambda * t)) := by
          ext t
          rw [show -(sukosdLambda * (t - v)) = sukosdLambda * v + -(sukosdLambda * t) by ring,
            Real.exp_add]
          ring
        rw [h_eq, integral_const_mul, (integral_Ioi_exp_neg_mul sukosdLambda_posB).2]
        have h_exp_cancel : Real.exp (sukosdLambda * v) * Real.exp (-(sukosdLambda * v)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc Real.exp (sukosdLambda * v) * g_tail v *
              ((1 / sukosdLambda) * Real.exp (-(sukosdLambda * v)))
            = (Real.exp (sukosdLambda * v) * Real.exp (-(sukosdLambda * v))) *
                ((1 / sukosdLambda) * g_tail v) := by ring
          _ = (1 / sukosdLambda) * g_tail v := by rw [h_exp_cancel, one_mul]
      rw [h_eval, ENNReal.ofReal_mul (by positivity [sukosdLambda_posB])] at h_le_Ici
      exact h_le_Ici
    calc (∫⁻ t in Set.Ioi (200 : ℝ), ENNReal.ofReal (hB_fn t))
        = ∫⁻ t, ∫⁻ v, K (t, v) ∂μv ∂μt := h_lhs_eq
      _ = ∫⁻ v, ∫⁻ t, K (t, v) ∂μt ∂μv := lintegral_lintegral_swap hK_meas.aemeasurable
      _ ≤ ∫⁻ v in Set.Ioi (190 : ℝ),
            ENNReal.ofReal (1 / sukosdLambda) * ENNReal.ofReal (g_tail v) :=
          setLIntegral_mono' measurableSet_Ioi h_inner_v
      _ = ENNReal.ofReal (1 / sukosdLambda) *
            ∫⁻ v in Set.Ioi (190 : ℝ), ENNReal.ofReal (g_tail v) :=
          lintegral_const_mul _
            ((measurable_const.mul
              ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _))
              |>.ennreal_ofReal)
      _ = ENNReal.ofReal ((1 / sukosdLambda) * ∫ v in Set.Ioi 190, g_tail v) := by
          rw [← ofReal_integral_eq_lintegral_ofReal integral_Ioi_gev_tail_190.1
            (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
              mul_nonneg (by positivity [sukosdSigma_posB])
                (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
                  (by linarith [hv.out])) _)),
            ENNReal.ofReal_mul (by positivity [sukosdLambda_posB])]
  have hB_int : IntegrableOn hB_fn (Set.Ioi 200) := by
    let G_ind : ℝ → ℝ → ℝ := fun t v ↦
      (Set.Ioc 190 t).indicator
        (fun w ↦ Real.exp (-(sukosdLambda * (t - w))) * g_tail w) v
    have hB_meas : Measurable hB_fn := by
      have hsub : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2) :=
        (Real.measurable_exp.comp (by fun_prop)).mul
          ((measurable_const.mul
            ((measurable_const.mul (measurable_id.sub measurable_const)).pow_const _)).comp
            measurable_snd)
      have h_ind : Measurable (Function.uncurry G_ind) := by
        have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc 190 p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        rw [show Function.uncurry G_ind = fun p : ℝ × ℝ ↦
          if p.2 ∈ Set.Ioc 190 p.1 then
            Real.exp (-(sukosdLambda * (p.1 - p.2))) * g_tail p.2
          else 0 by ext p; simp only [Function.uncurry, G_ind, Set.indicator_apply]]
        exact hsub.ite hs measurable_const
      have hint_meas : Measurable (fun t : ℝ ↦ ∫ v, G_ind t v) :=
        (StronglyMeasurable.integral_prod_right h_ind.stronglyMeasurable).measurable
      simpa [hB_fn, G_ind, integral_indicator measurableSet_Ioc] using hint_meas
    have hB_nn : ∀ t : ℝ, 0 ≤ hB_fn t := fun t ↦
      setIntegral_nonneg measurableSet_Ioc fun v hv ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity [sukosdSigma_posB])
          (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
            (by linarith [hv.1])) _))
    refine ⟨hB_meas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have h_enorm : (∫⁻ t in Set.Ioi (200 : ℝ), ‖hB_fn t‖ₑ) =
        ∫⁻ t in Set.Ioi (200 : ℝ), ENNReal.ofReal (hB_fn t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hB_nn t)]
    rw [h_enorm]
    exact lt_of_le_of_lt hB_lint ENNReal.ofReal_lt_top
  have hB_real_le : (∫ t in Set.Ioi 200, hB_fn t) ≤
      (1 / sukosdLambda) *
        ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
    have hB_nn : ∀ t : ℝ, 0 ≤ hB_fn t := fun t ↦
      setIntegral_nonneg measurableSet_Ioc fun v hv ↦ mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity [sukosdSigma_posB])
          (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
            (by linarith [hv.1])) _))
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hB_nn t) hB_int.1]
    have h_rhs_nn : 0 ≤ (1 / sukosdLambda) * ∫ v in Set.Ioi 190, g_tail v :=
      mul_nonneg (by positivity [sukosdLambda_posB])
        (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
          mul_nonneg (by positivity [sukosdSigma_posB])
            (Real.rpow_nonneg (mul_nonneg (div_nonneg sukosdXi_posB.le sukosdSigma_posB.le)
              (by linarith [hv.out])) _))
    calc (∫⁻ t in Set.Ioi (200 : ℝ), ENNReal.ofReal (hB_fn t)).toReal
        ≤ (ENNReal.ofReal ((1 / sukosdLambda) * ∫ v in Set.Ioi 190, g_tail v)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_lint
      _ = (1 / sukosdLambda) * ∫ v in Set.Ioi 190, g_tail v := ENNReal.toReal_ofReal h_rhs_nn
      _ = (1 / sukosdLambda) *
            ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
          rw [integral_Ioi_gev_tail_190.2]
  have hA_int : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * (t - 190)))) (Set.Ioi 200) := by
    have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - 190)))) =
        fun t ↦ Real.exp (190 * sukosdLambda) * Real.exp (-(sukosdLambda * t)) := by
      ext t
      rw [show -(sukosdLambda * (t - 190)) = 190 * sukosdLambda + -(sukosdLambda * t) by ring,
        Real.exp_add]
    rw [h_eq]; exact (integral_Ioi_exp_neg_mul sukosdLambda_posB).1.const_mul _
  have hA_real : (∫ t in Set.Ioi 200, Real.exp (-(sukosdLambda * (t - 190)))) =
      (1 / sukosdLambda) * Real.exp (-(10 * sukosdLambda)) := by
    have h_eq : (fun t ↦ Real.exp (-(sukosdLambda * (t - 190)))) =
        fun t ↦ Real.exp (190 * sukosdLambda) * Real.exp (-(sukosdLambda * t)) := by
      ext t
      rw [show -(sukosdLambda * (t - 190)) = 190 * sukosdLambda + -(sukosdLambda * t) by ring,
        Real.exp_add]
    rw [h_eq, integral_const_mul, (integral_Ioi_exp_neg_mul sukosdLambda_posB).2,
      ← mul_assoc, mul_comm (Real.exp (190 * sukosdLambda)) (1 / sukosdLambda), mul_assoc,
      ← Real.exp_add]
    congr 2; ring
  have hm0_meas : Measurable sukosdM0 := by
    have h_eq : sukosdM0 =
        fun t ↦ (1 / (2 * sukosdLambda)) * sukosdMixturePDF (1 / 2) (t / 2) := by
      ext t
      rw [sukosdMixturePDF_half_eq_sukosdM0]
      have hlam : sukosdLambda ≠ 0 := sukosdLambda_posB.ne'
      field_simp [hlam]
    rw [h_eq]; exact measurable_const.mul ((measurable_sukosdMixturePDF (1 / 2)).comp (by fun_prop))
  have hm0_int : IntegrableOn sukosdM0 (Set.Ioi 200) :=
    (hA_int.add hB_int).mono' hm0_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_of_nonneg (sukosdM0_nonneg t)]; exact h_pt t ht)
  refine ⟨hm0_int, ?_⟩
  calc ∫ t in Set.Ioi 200, sukosdM0 t
      ≤ ∫ t in Set.Ioi 200, (Real.exp (-(sukosdLambda * (t - 190))) + hB_fn t) :=
        setIntegral_mono_on hm0_int (hA_int.add hB_int) measurableSet_Ioi h_pt
    _ = (∫ t in Set.Ioi 200, Real.exp (-(sukosdLambda * (t - 190)))) +
          (∫ t in Set.Ioi 200, hB_fn t) := integral_add hA_int hB_int
    _ ≤ (1 / sukosdLambda) * Real.exp (-(10 * sukosdLambda)) +
          (1 / sukosdLambda) *
            ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) := by
        linarith [hA_real, hB_real_le]
    _ = (1 / sukosdLambda) *
          (Real.exp (-(10 * sukosdLambda)) +
            ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi)) := by ring

/-- Tight analytic upper bound on the right tail `(200, ∞)`:
$\int_{200}^{\infty} I_{1\mathrm{D}}(t)\,dt \le 10^{-3}$. -/
theorem rightTail200_fisherInfo_le :
    ∫ t in Set.Ioi (200 : ℝ), sukosdFisherIntegrand1D t ≤ 1 / 1000 := by
  have hexp4_int := integral_Ioi_exp_neg_mul (α := sukosdLambda / 4) (a := 200)
    (by positivity [sukosdLambda_posB])
  have hm0_int := sukosdM0_integral_Ioi_200_le
  have hexp4' : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * t / 4))) (Set.Ioi 200) := by
    convert hexp4_int.1 using 2 with t; ring_nf
  have h_dom_int : IntegrableOn
      (fun t ↦ (10 ^ 20 : ℝ) * Real.exp (-(sukosdLambda * t / 4)) + 39 * sukosdM0 t)
      (Set.Ioi 200) :=
    (hexp4'.const_mul (10 ^ 20 : ℝ)).add (hm0_int.1.const_mul 39)
  have h_exp4_val : (∫ t in Set.Ioi (200 : ℝ), Real.exp (-(sukosdLambda * t / 4))) =
      (4 / sukosdLambda) * Real.exp (-50 * sukosdLambda) := by
    have h1 : (fun t ↦ Real.exp (-(sukosdLambda * t / 4))) =
        fun t ↦ Real.exp (-(sukosdLambda / 4 * t)) := by ext t; ring_nf
    rw [h1, hexp4_int.2]
    congr 1
    · ring
    · congr 1; ring
  have he_inv := exp_neg_one_le_four_ninthsB
  have h_exp_tiny :
      (10 ^ 20 : ℝ) * ((4 / sukosdLambda) * Real.exp (-50 * sukosdLambda)) ≤ 1 / 10000 := by
    have hpow : Real.exp (-73) ≤ (4 / 9 : ℝ) ^ 73 := by
      rw [show (-73 : ℝ) = (73 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he_inv 73
    have h49_73 : (4 / 9 : ℝ) ^ 73 ≤ 1 / 10 ^ 25 := by norm_num
    have hexp_le : Real.exp (-50 * sukosdLambda) ≤ 1 / 10 ^ 25 := by
      have : -50 * sukosdLambda ≤ -73 := by norm_num [sukosdLambda_def]
      exact (Real.exp_le_exp.mpr this).trans (hpow.trans h49_73)
    have h4lam : 4 / sukosdLambda ≤ 4 := by
      rw [div_le_iff₀ sukosdLambda_posB]
      have : 1 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
      linarith
    calc (10 ^ 20 : ℝ) * ((4 / sukosdLambda) * Real.exp (-50 * sukosdLambda))
        ≤ 10 ^ 20 * (4 * (1 / 10 ^ 25)) := by
          have h1 : 0 ≤ (4 / sukosdLambda) * Real.exp (-50 * sukosdLambda) := by
            positivity [sukosdLambda_posB]
          have h2 : 0 ≤ Real.exp (-50 * sukosdLambda) := (Real.exp_pos _).le
          gcongr
      _ ≤ 1 / 10000 := by norm_num
  have h_m0_part : 39 * (∫ t in Set.Ioi 200, sukosdM0 t) ≤ 9 / 10000 := by
    have hexp10 : Real.exp (-(10 * sukosdLambda)) ≤ 1 / 10 ^ 6 := by
      have he_2465 : Real.exp (-1) ≤ 24 / 65 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        have h65 : (65 / 24 : ℝ) ≤ Real.exp 1 := by norm_num at hsum; linarith
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num) h65).trans (by norm_num)
      have hpow14 : Real.exp (-14) ≤ (24 / 65 : ℝ) ^ 14 := by
        rw [show (-14 : ℝ) = (14 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he_2465 14
      have h10 : -(10 * sukosdLambda) ≤ -14 := by norm_num [sukosdLambda_def]
      exact (Real.exp_le_exp.mpr h10).trans (hpow14.trans (by norm_num))
    have hgev_tail :
        ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) ≤
        1 / 31500 := by
      have hv0_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
      have hA_ge : (2900 : ℝ) ≤ (sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint) := by
        have hξσ : 1548 / 100 ≤ sukosdXi / sukosdSigma := by
          norm_num [sukosdXi_def, sukosdSigma_def]
        nlinarith
      have hA_pos : 0 < (sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint) := by linarith
      have hinv_le : ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint))⁻¹ ≤ 1 / 2900 :=
        (inv_anti₀ (by norm_num) hA_ge).trans (by norm_num)
      have h1 : ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) ≤
          (1 / 2900 : ℝ) ^ (13 / 10 : ℝ) := by
        rw [show (-1 / sukosdXi : ℝ) = -(1 / sukosdXi) by ring, Real.rpow_neg hA_pos.le,
          ← Real.inv_rpow hA_pos.le]
        calc (((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint))⁻¹) ^ (1 / sukosdXi)
            ≤ (1 / 2900 : ℝ) ^ (1 / sukosdXi) :=
              Real.rpow_le_rpow (inv_nonneg.mpr hA_pos.le) hinv_le
                (by positivity [sukosdXi_posB])
          _ ≤ (1 / 2900 : ℝ) ^ (13 / 10 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
                (by norm_num [sukosdXi_def])
      have h2 : (1 / 2900 : ℝ) ^ (13 / 10 : ℝ) ≤ 1 / 31500 := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 10 ≠ 0 by decide),
          ← Real.rpow_natCast ((1 / 2900 : ℝ) ^ (13 / 10 : ℝ)) 10,
          ← Real.rpow_mul (by norm_num),
          show (13 / 10 : ℝ) * (10 : ℕ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h1.trans h2
    have hlam_inv : 1 / sukosdLambda ≤ 682 / 1000 := by norm_num [sukosdLambda_def]
    calc 39 * (∫ t in Set.Ioi 200, sukosdM0 t)
        ≤ 39 * ((1 / sukosdLambda) *
            (Real.exp (-(10 * sukosdLambda)) +
              ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi))) := by
          gcongr
          exact hm0_int.2
      _ ≤ 39 * ((682 / 1000) * (1 / 10 ^ 6 + 1 / 31500)) := by
          have h1 : 0 ≤ Real.exp (-(10 * sukosdLambda)) +
              ((sukosdXi / sukosdSigma) * (190 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) :=
            add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by
              have := sukosdLeftEndpoint_mem_Ioo.2
              have : 0 < sukosdXi / sukosdSigma := by positivity [sukosdXi_posB, sukosdSigma_posB]
              nlinarith) _)
          gcongr
      _ ≤ 9 / 10000 := by norm_num
  have h_fish_int : IntegrableOn sukosdFisherIntegrand1D (Set.Ioi 200) :=
    integrableOn_sukosdFisherIntegrand1D_Ioi.mono_set
      (Set.Ioi_subset_Ioi (sukosdLeftEndpoint_mem_Ioo.2.le.trans (by norm_num)))
  calc ∫ t in Set.Ioi (200 : ℝ), sukosdFisherIntegrand1D t
      ≤ ∫ t in Set.Ioi (200 : ℝ),
          ((10 ^ 20 : ℝ) * Real.exp (-(sukosdLambda * t / 4)) + 39 * sukosdM0 t) :=
        setIntegral_mono_on h_fish_int h_dom_int measurableSet_Ioi fun _ ht ↦
          tail200_pointwise_le ht
    _ = (10 ^ 20 : ℝ) * (∫ t in Set.Ioi (200 : ℝ), Real.exp (-(sukosdLambda * t / 4))) +
          39 * (∫ t in Set.Ioi 200, sukosdM0 t) := by
        rw [integral_add (hexp4'.const_mul _) (hm0_int.1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = (10 ^ 20 : ℝ) * ((4 / sukosdLambda) * Real.exp (-50 * sukosdLambda)) +
          39 * (∫ t in Set.Ioi 200, sukosdM0 t) := by rw [h_exp4_val]
    _ ≤ 1 / 10000 + 9 / 10000 := by linarith
    _ = 1 / 1000 := by norm_num

/-- Certified numerical upper bound `shapeFisherInfo (1 / 2) ≤ 215 / 100` (`I(0.5) ≤ 2.15`, line 517
of `DeconvolvingRNA.tex`). -/
theorem shapeFisherInfo_half_le : shapeFisherInfo (1 / 2) ≤ 215 / 100 := by
  have hv0_lt : sukosdLeftEndpoint < -247 / 10000 := by
    norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  have h1 : (-247 / 10000 : ℝ) ≤ -19 / 1000 := by norm_num
  have h2 : (-19 / 1000 : ℝ) ≤ 200 := by norm_num
  have hint_all := integrableOn_sukosdFisherIntegrand1D_Ioi
  have hint_tail : IntegrableOn sukosdFisherIntegrand1D (Set.Ioi (-247 / 10000 : ℝ)) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi hv0_lt.le)
  have hint_tail2 : IntegrableOn sukosdFisherIntegrand1D (Set.Ioi (-19 / 1000 : ℝ)) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi (hv0_lt.le.trans h1))
  have hint_tail3 : IntegrableOn sukosdFisherIntegrand1D (Set.Ioi (200 : ℝ)) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi ((hv0_lt.le.trans h1).trans h2))
  have hint_a := integrableOn_sukosdFisherIntegrand1D_Ioc hv0_lt h1
  have hint_b := integrableOn_sukosdFisherIntegrand1D_Ioc (hv0_lt.trans_le h1) h2
  have hunion1 : Set.Ioi sukosdLeftEndpoint =
      Set.Ioc sukosdLeftEndpoint (-247 / 10000) ∪ Set.Ioi (-247 / 10000) :=
    (Set.Ioc_union_Ioi_eq_Ioi hv0_lt.le).symm
  have hunion2 : Set.Ioi (-247 / 10000 : ℝ) =
      Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000) ∪ Set.Ioi (-19 / 1000) :=
    (Set.Ioc_union_Ioi_eq_Ioi h1).symm
  have hunion3 : Set.Ioi (-19 / 1000 : ℝ) =
      Set.Ioc (-19 / 1000 : ℝ) 200 ∪ Set.Ioi 200 :=
    (Set.Ioc_union_Ioi_eq_Ioi h2).symm
  have hd1 : Disjoint (Set.Ioc sukosdLeftEndpoint (-247 / 10000)) (Set.Ioi (-247 / 10000)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  have hd2 : Disjoint (Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000)) (Set.Ioi (-19 / 1000)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  have hd3 : Disjoint (Set.Ioc (-19 / 1000 : ℝ) 200) (Set.Ioi (200 : ℝ)) :=
    Set.Ioc_disjoint_Ioi le_rfl
  rw [shapeFisherInfo_half_eq_integral_Ioi,
    hunion1, setIntegral_union hd1 measurableSet_Ioi integrableOn_sukosdFisherIntegrand1D_leftTail
      hint_tail,
    hunion2, setIntegral_union hd2 measurableSet_Ioi hint_a hint_tail2,
    hunion3, setIntegral_union hd3 measurableSet_Ioi hint_b hint_tail3]
  linarith [leftTail_fisherInfo_le, leftGap_fisherInfo_le, midInterval_fisherInfo_le,
    rightTail200_fisherInfo_le]

/-- Certified numerical upper bound `(fisherInfo sukosdMixtureMeasure (1 / 2)).toReal ≤ 215 / 100`
(`I(0.5) ≤ 2.15`, line 517 of `DeconvolvingRNA.tex`). -/
theorem fisherInfo_sukosdMixtureMeasure_half_le :
    (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal ≤ 215 / 100 := by
  rw [toReal_fisherInfo_sukosdMixtureMeasure_half]
  exact shapeFisherInfo_half_le

/-- Strict positivity of `shapeFisherInfo (1 / 2)` (so `1 / I(0.5)` is non-degenerate). -/
theorem shapeFisherInfo_half_pos : 0 < shapeFisherInfo (1 / 2) := by
  have hv0_lt : sukosdLeftEndpoint < -1 / 100 := by
    norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  have h1 : (-1 / 100 : ℝ) < 0 := by norm_num
  have hpt_pos : ∀ t ∈ Set.Ioc (-1 / 100 : ℝ) 0, 0 < sukosdFisherIntegrand1D t := by
    intro t ht
    have ht_gt : sukosdLeftEndpoint < t := hv0_lt.trans ht.1
    have hm0_pos : 0 < sukosdM0 t := sukosdM0_pos_of_gt ht_gt
    rw [sukosdFisherIntegrand1D_def]
    simp only [hm0_pos, ↓reduceIte]
    have hD_neg : sukosdD t < 0 := by
      have h_integrand_neg : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t,
          (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
            Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v < 0 := by
        intro v hv
        have hfp_pos : 0 < pairedShapePDF v :=
          gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_posB sukosdSigma_posB hv.1
        have hexp_pos : 0 < Real.exp (-(sukosdLambda * (t - v))) := Real.exp_pos _
        have hlin_neg : 4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t < 0 := by
          have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
          have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by linarith [sukosdLeftEndpoint_mem_Ioo.1]
          nlinarith [hv.1, hv.2, ht.1, ht.2, sukosdLambda_posB]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlin_neg hexp_pos) hfp_pos
      have hint_D : IntegrableOn (fun v ↦
          (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
            Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v)
          (Set.Ioc sukosdLeftEndpoint t) := by
        let C : ℝ :=
          4 * sukosdLambda * (2 * |t| + |sukosdLeftEndpoint|) + 2 + 2 * sukosdLambda * |t|
        refine ((integrable_pairedShapePDF'.const_mul C).integrableOn).mono' ?_ ?_
        · rw [pairedShapePDF_def]
          exact (((by fun_prop : Measurable fun v : ℝ ↦
              4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t).mul
            (Real.measurable_exp.comp (by fun_prop))).mul
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
          have hfp := pairedShapePDF_nonnegB v
          have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le (sub_nonneg.mpr hv.2)))
          have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := by
            rw [abs_le]
            constructor <;> linarith [hv.1, hv.2, neg_abs_le t, le_abs_self t,
              neg_abs_le sukosdLeftEndpoint, le_abs_self sukosdLeftEndpoint]
          have htv : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
            have hsub0 : |t - v| ≤ |t| + |v| := by simpa [zero_sub, abs_neg] using abs_sub_le t 0 v
            linarith
          have hc_le : |4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t| ≤ C := by
            calc |4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t|
                ≤ |4 * sukosdLambda * (t - v) - 2| + |2 * sukosdLambda * t| := abs_sub _ _
              _ ≤ (|4 * sukosdLambda * (t - v)| + |(2 : ℝ)|) + |2 * sukosdLambda * t| := by
                  gcongr; exact abs_sub _ _
              _ = 4 * sukosdLambda * |t - v| + 2 + 2 * sukosdLambda * |t| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 4),
                    abs_of_pos (by norm_num : (0 : ℝ) < 2),
                    abs_of_pos sukosdLambda_posB]
              _ ≤ C := by dsimp only [C]; nlinarith [sukosdLambda_posB]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hfp]
          have hC_nn : 0 ≤ C := by dsimp [C]; positivity [sukosdLambda_posB]
          calc |4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t| *
                Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v
              ≤ C * 1 * pairedShapePDF v := by gcongr
            _ = C * pairedShapePDF v := by ring
      have hpos_neg : 0 < ∫ v in Set.Ioc sukosdLeftEndpoint t,
          -((4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
            Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦
            neg_nonneg.mpr (h_integrand_neg v hv).le) hint_D.neg]
        refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc sukosdLeftEndpoint t) fun v hv ↦ ?_)
        · rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht_gt)
        · exact ⟨Function.mem_support.mpr (neg_pos.mpr (h_integrand_neg v hv)).ne', hv⟩
      rw [sukosdD_def]
      rw [integral_neg] at hpos_neg
      linarith
    have h2tfp : 2 * t * pairedShapePDF t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (pairedShapePDF_nonnegB t)
    have hN_neg : sukosdN t < 0 := by rw [sukosdN_def]; linarith
    exact div_pos (mul_pos sukosdLambda_posB (sq_pos_of_neg hN_neg)) hm0_pos
  have hint_sub : IntegrableOn sukosdFisherIntegrand1D (Set.Ioc (-1 / 100 : ℝ) 0) :=
    integrableOn_sukosdFisherIntegrand1D_Ioc hv0_lt h1.le
  have hsub_pos : 0 < ∫ t in Set.Ioc (-1 / 100 : ℝ) 0, sukosdFisherIntegrand1D t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ sukosdFisherIntegrand1D_nonneg t)
      hint_sub]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioc (-1 / 100 : ℝ) 0) fun t ht ↦ ?_)
    · rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (by norm_num)
    · exact ⟨Function.mem_support.mpr (hpt_pos t ht).ne', ht⟩
  have hsub_le : (∫ t in Set.Ioc (-1 / 100 : ℝ) 0, sukosdFisherIntegrand1D t) ≤
      ∫ t in Set.Ioi sukosdLeftEndpoint, sukosdFisherIntegrand1D t :=
    setIntegral_mono_set integrableOn_sukosdFisherIntegrand1D_Ioi
      (ae_of_all _ sukosdFisherIntegrand1D_nonneg)
      (Eventually.of_forall fun _ hx ↦ hv0_lt.trans hx.1)
  rw [shapeFisherInfo_half_eq_integral_Ioi]
  exact lt_of_lt_of_le hsub_pos hsub_le

/-- Strict positivity of `(fisherInfo sukosdMixtureMeasure (1 / 2)).toReal`. -/
theorem fisherInfo_sukosdMixtureMeasure_half_pos :
    0 < (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal := by
  rw [toReal_fisherInfo_sukosdMixtureMeasure_half]
  exact shapeFisherInfo_half_pos

/-- **Lemma 4**: Consider a sequence of $n$ simulated SHAPE values drawn i.i.d.
from the Sükösd et al. equal mixture `sukosdMixtureMeasure (1 / 2)` at $p = 1/2$, and let
$T : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$ be any locally unbiased estimator of $p$
around $p = 1/2$. Then
$$\mathrm{Var}(T) \ge \frac{1}{2.15\,n}.$$ -/
theorem lemma4_cramerRao_half (n : ℕ) {T : (Fin n → ℝ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), MemLp T 2 (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) (1 / 2))
    (hunb : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t) = t) :
    1 / ((215 / 100 : ℝ) * (n : ℝ)) ≤
      variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [variance_nonneg]
  · have hcr := cramerRao_iid hasScoreAt_sukosdMixtureMeasure_half n hT_meas hT_lp hT_cont hunb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfi_pos : 0 < (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal :=
      fisherInfo_sukosdMixtureMeasure_half_pos
    have hfi_le : (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal ≤ 215 / 100 :=
      fisherInfo_sukosdMixtureMeasure_half_le
    have hinv_le : 1 / ((215 / 100 : ℝ) * (n : ℝ)) ≤
        1 / ((n : ℝ) * (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal) := by
      rw [mul_comm (215 / 100 : ℝ) (n : ℝ)]
      exact one_div_le_one_div_of_le (mul_pos hn_pos hfi_pos)
        (mul_le_mul_of_nonneg_left hfi_le hn_pos.le)
    exact hinv_le.trans hcr

/-- Sample-size lower bound (line 517 of `DeconvolvingRNA.tex`): if an unbiased estimator $T$ of
$p = 1/2$ from $n$ i.i.d. Sükösd SHAPE observations has standard deviation at most $0.1 = 1/10$,
then $n \ge 47$. -/
theorem sample_size_ge_47_of_std_le_one_tenth (n : ℕ) (hn : 0 < n) {T : (Fin n → ℝ) → ℝ}
    (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), MemLp T 2 (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) (1 / 2))
    (hunb : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t) = t)
    (hsd : Real.sqrt (variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2))) ≤
      1 / 10) :
    47 ≤ n := by
  have hcr := lemma4_cramerRao_half n hT_meas hT_lp hT_cont hunb
  have hvar_nn : 0 ≤ variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) :=
    variance_nonneg _ _
  have hvar_le :
      variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) ≤ 1 / 100 := by
    calc variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2))
        = Real.sqrt (variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2))) ^ 2 :=
          (Real.sq_sqrt hvar_nn).symm
      _ ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
      _ = 1 / 100 := by norm_num
  have h1 : (1 : ℝ) / ((215 / 100 : ℝ) * (n : ℝ)) ≤ 1 / 100 := hcr.trans hvar_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < (215 / 100 : ℝ) * (n : ℝ) := by positivity
  have h2 : (100 : ℝ) ≤ (215 / 100 : ℝ) * (n : ℝ) := by
    rw [div_le_div_iff₀ hden_pos (by norm_num)] at h1
    linarith
  have hn_gt : (46 : ℝ) < n := by linarith
  exact_mod_cast hn_gt

/-- Variance-form sample-size lower bound (line 517 of `DeconvolvingRNA.tex`): if an unbiased
estimator $T$ from $n > 0$ i.i.d. Sükösd SHAPE observations satisfies $\mathrm{Var}(T) \le 1/100$,
then $n \ge 47$. -/
theorem sample_size_ge_47_of_variance_le (n : ℕ) (hn : 0 < n) {T : (Fin n → ℝ) → ℝ}
    (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), MemLp T 2 (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) (1 / 2))
    (hunb : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
      ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t) = t)
    (hvar : variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) ≤ 1 / 100) :
    47 ≤ n :=
  sample_size_ge_47_of_std_le_one_tenth n hn hT_meas hT_lp hT_cont hunb (by
    rw [show (1 / 10 : ℝ) = Real.sqrt (1 / 100) by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hvar)


/-- General Cramér–Rao variance lower bound at $p = 1/2$ for any $n$-sample estimator
$T : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$ with local expectation function $g$:
$$\frac{(g'(1/2))^2}{2.15\,n} \le \mathrm{Var}(T).$$
Specializing to $g = \mathrm{id}$ yields `lemma4_cramerRao_half`. -/
theorem cramerRao_sukosd_half_general (n : ℕ) (hn : 0 < n) {T : (Fin n → ℝ) → ℝ}
    (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), MemLp T 2 (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) (1 / 2))
    {g : ℝ → ℝ}
    (hg : (fun t ↦ ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) =ᶠ[𝓝 (1 / 2)]
      g) :
    deriv g (1 / 2) ^ 2 / ((215 / 100 : ℝ) * (n : ℝ)) ≤
      variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) := by
  have hcr :=
    (hasScoreAt_sukosdMixtureMeasure_half.pi (ι := Fin n)).sq_deriv_le_variance_mul_fisherInfo
      hT_meas hT_lp hT_cont hg
  rw [hasScoreAt_sukosdMixtureMeasure_half.fisherInfo_pi, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at hcr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfi_pos : 0 < (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal :=
    fisherInfo_sukosdMixtureMeasure_half_pos
  have hfi_le : (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal ≤ 215 / 100 :=
    fisherInfo_sukosdMixtureMeasure_half_le
  have hprod_le :
      (n : ℝ) * (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal ≤ (215 / 100 : ℝ) * (n : ℝ) := by
    rw [mul_comm (215 / 100 : ℝ) (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hfi_le hn_pos.le
  have hvar_nn : 0 ≤ variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) :=
    variance_nonneg _ _
  calc deriv g (1 / 2) ^ 2 / ((215 / 100 : ℝ) * (n : ℝ))
      ≤ (variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) *
          ((n : ℝ) * (fisherInfo sukosdMixtureMeasure (1 / 2)).toReal)) /
          ((215 / 100 : ℝ) * (n : ℝ)) := by gcongr
    _ ≤ (variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) *
          ((215 / 100 : ℝ) * (n : ℝ))) / ((215 / 100 : ℝ) * (n : ℝ)) := by gcongr
    _ = variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) :=
        mul_div_cancel_right₀ _ (by positivity)

private lemma sukosdN_neg_on_Icc {s : ℝ} (hs : s ∈ Set.Icc (19 / 40 : ℝ) (1 / 2)) :
    sukosdN s < 0 := by
  have hv0_lt : sukosdLeftEndpoint < 1 / 20 := by
    norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  have hs_gt_v0 : sukosdLeftEndpoint < s := hv0_lt.trans (by linarith [hs.1])
  have h_term1 : 2 * s * pairedShapePDF s ≤ 2031 / 11000 := by
    set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
    have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
    have hz_pos : 0 < 1 + ξ * ((s - μ) / σ) := zVal_posB hs_gt_v0
    set z := 1 + ξ * ((s - μ) / σ)
    have hz_ge : (774 / 100 : ℝ) ≤ z := by
      rw [show z = (ξ / σ) * (s - sukosdLeftEndpoint) from zVal_eqB s]
      have h19 : (774 / 100 : ℝ) ≤ (ξ / σ) * ((19 / 40 : ℝ) - sukosdLeftEndpoint) := by
        norm_num [ξ, σ, sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def,
          sukosdSigma_def, sukosdMu_def]
      have hξσ : 0 ≤ ξ / σ := div_nonneg hξ.le hσ.le
      nlinarith [hs.1]
    have hexp_le : Real.exp (-(z ^ (-1 / ξ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hz_pos.le _))
    have hexp_ord : -1 - 1 / ξ ≤ -(23 / 10 : ℝ) := by norm_num [ξ, sukosdXi_def]
    have hpow_le : z ^ (-1 - 1 / ξ) ≤ 1 / 110 := by
      have h1 : z ^ (-1 - 1 / ξ) ≤ z ^ (-(23 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ord
      have h2 : z ^ (-(23 / 10 : ℝ)) ≤ (774 / 100 : ℝ) ^ (-(23 / 10 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hz_ge (by norm_num)
      have h3 : (774 / 100 : ℝ) ^ (-(23 / 10 : ℝ)) ≤ 1 / 110 := by
        rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
        have h10 : (110 : ℝ) ^ (10 : ℕ) ≤ ((774 / 100 : ℝ) ^ (23 / 10 : ℝ)) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast ((774 / 100 : ℝ) ^ (23 / 10 : ℝ)) 10,
            ← Real.rpow_mul (by norm_num), show (23 / 10 : ℝ) * (10 : ℕ) = (23 : ℕ) by norm_num,
            Real.rpow_natCast]
          norm_num
        rw [show ((1 / 110 : ℝ))⁻¹ = 110 by norm_num]
        exact le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity) h10
      exact h1.trans (h2.trans h3)
    have hfp_le : pairedShapePDF s ≤ 2031 / 11000 := by
      rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
      · have hsig : 1 / σ ≤ 2031 / 100 := by norm_num [σ, sukosdSigma_def]
        have hpow_nn : 0 ≤ z ^ (-1 - 1 / ξ) := Real.rpow_nonneg hz_pos.le _
        have hexp_nn : 0 ≤ Real.exp (-(z ^ (-1 / ξ))) := (Real.exp_pos _).le
        calc (1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-(z ^ (-1 / ξ)))
            ≤ (2031 / 100) * (1 / 110) * 1 := by gcongr
          _ = 2031 / 11000 := by norm_num
      · exfalso; exact h hz_pos
    have h2s : 2 * s ≤ 1 := by linarith [hs.2]
    have hfp_nn := pairedShapePDF_nonnegB s
    nlinarith [hs.1]
  have h_negD : (41 / 50 : ℝ) * (29 / 30) ^ 20 * (4049 / 9072) ≤ -sukosdD s := by
    let g_d : ℝ → ℝ := fun v ↦
      -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s) *
        Real.exp (-(sukosdLambda * (s - v))) * pairedShapePDF v
    have hg_nonneg : ∀ v ∈ Set.Ioc sukosdLeftEndpoint s, 0 ≤ g_d v := by
      intro v hv
      have hfp := pairedShapePDF_nonnegB v
      have hexp := (Real.exp_pos (-(sukosdLambda * (s - v)))).le
      have hv0_lo : -3 / 100 ≤ sukosdLeftEndpoint := by
        norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
          sukosdMu_def]
      have hlam_lo : 146 / 100 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
      have hlam_hi : sukosdLambda ≤ 147 / 100 := by norm_num [sukosdLambda_def]
      have hc : 0 ≤ -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s) := by
        have : 4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s =
            2 * sukosdLambda * s - 2 - 4 * sukosdLambda * v := by ring
        rw [this]
        nlinarith [hs.2, hv.1]
      exact mul_nonneg (mul_nonneg hc hexp) hfp
    have hint_gd : IntegrableOn g_d (Set.Ioc sukosdLeftEndpoint s) := by
      let C : ℝ := 4 * sukosdLambda * (s - sukosdLeftEndpoint) + 2 + 2 * sukosdLambda * s
      refine ((integrable_pairedShapePDF'.const_mul C).integrableOn).mono' ?_ ?_
      · dsimp only [g_d]
        rw [pairedShapePDF_def]
        exact (((by fun_prop : Measurable fun v : ℝ ↦
            -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s)).mul
          (Real.measurable_exp.comp (by fun_prop))).mul
          (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
        rw [Real.norm_of_nonneg (hg_nonneg v hv)]
        have hfp := pairedShapePDF_nonnegB v
        have hexp : Real.exp (-(sukosdLambda * (s - v))) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le (sub_nonneg.mpr hv.2)))
        have hc_le : -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s) ≤ C := by
          dsimp only [C]
          nlinarith [sukosdLambda_posB, hv.1, hv.2, hs.1, hs_gt_v0]
        have hC_nn : 0 ≤ C := by dsimp [C]; nlinarith [sukosdLambda_posB, hs.1, hs_gt_v0]
        calc -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s) *
              Real.exp (-(sukosdLambda * (s - v))) * pairedShapePDF v
            ≤ C * 1 * pairedShapePDF v := by gcongr
          _ = C * pairedShapePDF v := by ring
    have hsub_ioc : Set.Ioc (1 / 20 : ℝ) (19 / 40) ⊆ Set.Ioc sukosdLeftEndpoint s :=
      Set.Ioc_subset_Ioc hv0_lt.le hs.1
    have h_cdf : (4049 / 9072 : ℝ) ≤ ∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), pairedShapePDF v := by
      have hu1 : (∫ v in Set.Ioc sukosdLeftEndpoint (19 / 40 : ℝ), pairedShapePDF v) =
          (∫ v in Set.Ioc sukosdLeftEndpoint (1 / 20 : ℝ), pairedShapePDF v) +
            (∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), pairedShapePDF v) := by
        have hd : Disjoint (Set.Ioc sukosdLeftEndpoint (1 / 20 : ℝ))
            (Set.Ioc (1 / 20 : ℝ) (19 / 40)) := by
          rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
        rw [← setIntegral_union hd measurableSet_Ioc
          (integrable_pairedShapePDF'.integrableOn) (integrable_pairedShapePDF'.integrableOn),
          Set.Ioc_union_Ioc_eq_Ioc hv0_lt.le (by norm_num)]
      have h_id : ∀ w : ℝ, sukosdLeftEndpoint < w →
          (∫ v in Set.Ioc sukosdLeftEndpoint w, pairedShapePDF v) =
            Real.exp (-((1 + sukosdXi * ((w - sukosdMu) / sukosdSigma)) ^ (-1 / sukosdXi))) := by
        intro w hw
        rw [pairedShapePDF_integral_Ioc_leftEndpoint hw]
        set z := 1 + sukosdXi * ((w - sukosdMu) / sukosdSigma)
        have hz_pos : 0 < z := zVal_posB hw
        rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
        · have hpow_cancel : z ^ (1 + 1 / sukosdXi) * z ^ (-1 - 1 / sukosdXi) = 1 := by
            rw [← Real.rpow_add hz_pos, show 1 + 1 / sukosdXi + (-1 - 1 / sukosdXi) = 0 by ring,
              Real.rpow_zero]
          have hsig_ne : sukosdSigma ≠ 0 := sukosdSigma_posB.ne'
          calc sukosdSigma * z ^ (1 + 1 / sukosdXi) *
                ((1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-(z ^ (-1 / sukosdXi))))
              = (sukosdSigma * (1 / sukosdSigma)) *
                  (z ^ (1 + 1 / sukosdXi) * z ^ (-1 - 1 / sukosdXi)) *
                  Real.exp (-(z ^ (-1 / sukosdXi))) := by ring
            _ = Real.exp (-(z ^ (-1 / sukosdXi))) := by
                  rw [mul_one_div_cancel hsig_ne, hpow_cancel]; ring
        · exfalso; exact h hz_pos
      have h_hi :
          (13 / 14 : ℝ) ≤ ∫ v in Set.Ioc sukosdLeftEndpoint (19 / 40 : ℝ), pairedShapePDF v := by
        rw [h_id (19 / 40) (hv0_lt.trans (by norm_num))]
        set z := 1 + sukosdXi * ((19 / 40 - sukosdMu) / sukosdSigma)
        have hz_ge : (77 / 10 : ℝ) ≤ z := by
          norm_num [z, sukosdXi_def, sukosdSigma_def, sukosdMu_def]
        have hu_le : z ^ (-1 / sukosdXi) ≤ 1 / 14 := by
          have h1 : z ^ (-1 / sukosdXi) ≤ (77 / 10 : ℝ) ^ (-1 / sukosdXi) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hz_ge (by norm_num [sukosdXi_def])
          have h2 : (77 / 10 : ℝ) ^ (-1 / sukosdXi) ≤ (77 / 10 : ℝ) ^ (-(13 / 10 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [sukosdXi_def])
          have h3 : (77 / 10 : ℝ) ^ (-(13 / 10 : ℝ)) ≤ 1 / 14 := by
            rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
            have h10 : (14 : ℝ) ^ (10 : ℕ) ≤ ((77 / 10 : ℝ) ^ (13 / 10 : ℝ)) ^ (10 : ℕ) := by
              rw [← Real.rpow_natCast ((77 / 10 : ℝ) ^ (13 / 10 : ℝ)) 10,
                ← Real.rpow_mul (by norm_num),
                show (13 / 10 : ℝ) * (10 : ℕ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
              norm_num
            norm_num
            exact le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity) h10
          exact h1.trans (h2.trans h3)
        have h_add := Real.add_one_le_exp (-(z ^ (-1 / sukosdXi)))
        linarith
      have h_lo :
          (∫ v in Set.Ioc sukosdLeftEndpoint (1 / 20 : ℝ), pairedShapePDF v) ≤ 625 / 1296 := by
        rw [h_id (1 / 20) hv0_lt]
        set z := 1 + sukosdXi * ((1 / 20 - sukosdMu) / sukosdSigma)
        have hz_pos : 0 < z := zVal_posB hv0_lt
        have hz_le : z ≤ 117 / 100 := by
          norm_num [z, sukosdXi_def, sukosdSigma_def, sukosdMu_def]
        have hu_ge : (4 / 5 : ℝ) ≤ z ^ (-1 / sukosdXi) := by
          have h1 : (117 / 100 : ℝ) ^ (-1 / sukosdXi) ≤ z ^ (-1 / sukosdXi) :=
            Real.rpow_le_rpow_of_nonpos hz_pos hz_le (by norm_num [sukosdXi_def])
          have h2 : (117 / 100 : ℝ) ^ (-(14 / 10 : ℝ)) ≤ (117 / 100 : ℝ) ^ (-1 / sukosdXi) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [sukosdXi_def])
          have h3 : (4 / 5 : ℝ) ≤ (117 / 100 : ℝ) ^ (-(14 / 10 : ℝ)) := by
            rw [Real.rpow_neg (by norm_num), le_inv_comm₀ (by norm_num) (by positivity)]
            have h10 : ((117 / 100 : ℝ) ^ (14 / 10 : ℝ)) ^ (10 : ℕ) ≤ (5 / 4 : ℝ) ^ (10 : ℕ) := by
              rw [← Real.rpow_natCast ((117 / 100 : ℝ) ^ (14 / 10 : ℝ)) 10,
                ← Real.rpow_mul (by norm_num),
                show (14 / 10 : ℝ) * (10 : ℕ) = (14 : ℕ) by norm_num, Real.rpow_natCast]
              norm_num
            rw [show ((4 / 5 : ℝ))⁻¹ = 5 / 4 by norm_num]
            exact le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity) h10
          exact h3.trans (h2.trans h1)
        have hexp45 : Real.exp (-(4 / 5 : ℝ)) ≤ 625 / 1296 := by
          have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
            linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
          have h4 : (6 / 5 : ℝ) ^ 4 ≤ Real.exp (4 / 5 : ℝ) := by
            rw [show (4 / 5 : ℝ) = (4 : ℕ) * (1 / 5 : ℝ) by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) h1 4
          rw [Real.exp_neg]
          exact (inv_anti₀ (by norm_num) h4).trans (by norm_num)
        exact (Real.exp_le_exp.mpr (neg_le_neg hu_ge)).trans hexp45
      linarith
    have hexp_2930 : (29 / 30 : ℝ) ^ 20 ≤ Real.exp (-(2 / 3 : ℝ)) := by
      have h1 : (29 / 30 : ℝ) ≤ Real.exp (-(1 / 30 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 30 : ℝ))]
      rw [show -(2 / 3 : ℝ) = (20 : ℕ) * (-(1 / 30 : ℝ)) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h1 20
    have hmono :
        ((41 / 50 : ℝ) * (29 / 30) ^ 20) *
          (∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), pairedShapePDF v) ≤
        ∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), g_d v := by
      calc ((41 / 50 : ℝ) * (29 / 30) ^ 20) *
            (∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), pairedShapePDF v)
          = ∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40),
              ((41 / 50 : ℝ) * (29 / 30) ^ 20) * pairedShapePDF v :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), g_d v := by
            refine setIntegral_mono_on
              (integrable_pairedShapePDF'.const_mul ((41 / 50 : ℝ) * (29 / 30) ^ 20)).integrableOn
              (hint_gd.mono_set hsub_ioc) measurableSet_Ioc fun v hv ↦ ?_
            have hfp := pairedShapePDF_nonnegB v
            have hlam_lo : 146 / 100 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
            have hlam_hi : sukosdLambda ≤ 147 / 100 := by norm_num [sukosdLambda_def]
            have hc : (41 / 50 : ℝ) ≤ -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s) := by
              have : -(4 * sukosdLambda * (s - v) - 2 - 2 * sukosdLambda * s) =
                  2 - 2 * sukosdLambda * s + 4 * sukosdLambda * v := by ring
              rw [this]
              nlinarith [hs.2, hv.1]
            have hexp_v : (29 / 30 : ℝ) ^ 20 ≤ Real.exp (-(sukosdLambda * (s - v))) := by
              refine hexp_2930.trans (Real.exp_le_exp.mpr ?_)
              nlinarith [hs.2, hv.1, hv.2]
            dsimp only [g_d]
            have h1_nn : (0 : ℝ) ≤ 41 / 50 := by norm_num
            have h2_nn : (0 : ℝ) ≤ (29 / 30) ^ 20 := by positivity
            gcongr
    have h_sub_le : (∫ v in Set.Ioc (1 / 20 : ℝ) (19 / 40), g_d v) ≤
        (∫ v in Set.Ioc sukosdLeftEndpoint s, g_d v) :=
      setIntegral_mono_set hint_gd (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg)
        (Eventually.of_forall hsub_ioc)
    have h_neg_eq : (∫ v in Set.Ioc sukosdLeftEndpoint s, g_d v) = -sukosdD s := by
      rw [sukosdD_def, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      dsimp only [g_d]; ring
    exact (mul_le_mul_of_nonneg_left h_cdf (by positivity)).trans
      (hmono.trans (h_sub_le.trans h_neg_eq.le))
  rw [sukosdN_def]
  linarith

/-- Non-vacuity witness for `cramerRao_sukosd_half_general` and
`hasScoreAt_sukosdMixtureMeasure_half`: for $n = 1$ and the bounded indicator
$T(x) = \mathbf{1}_{[19/80, 1/4]}(x_0)$, all Cramér–Rao regularity conditions hold at $p = 1/2$,
the local sensitivity is strictly nonzero ($0 < (g'(1/2))^2$), and the general Cramér–Rao
variance lower bound holds. -/
theorem exists_sukosd_cramerRao_witness :
    ∃ (n : ℕ) (T : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ),
      0 < n ∧ Measurable T ∧
      (∀ᶠ t in 𝓝 (1 / 2 : ℝ), MemLp T 2 (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) ∧
      ContinuousAt (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t))
        (1 / 2) ∧
      ((fun t ↦ ∫ x, T x ∂(Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure t)) =ᶠ[𝓝 (1 / 2)]
        g) ∧
      0 < deriv g (1 / 2) ^ 2 ∧
      deriv g (1 / 2) ^ 2 / ((215 / 100 : ℝ) * (n : ℝ)) ≤
        variance T (Measure.pi fun _ : Fin n ↦ sukosdMixtureMeasure (1 / 2)) := by
  have hv0_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  let ψ : ℝ → ℝ := Set.indicator (Set.Icc (19 / 80 : ℝ) (1 / 4)) (fun _ ↦ 1)
  have hψ_meas : Measurable ψ := measurable_const.indicator measurableSet_Icc
  have hψ_sq : ∀ x : ℝ, ψ x ^ 2 = ψ x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
    · simp only [ψ, Set.indicator_of_mem hx, one_pow]
    · simp only [ψ, Set.indicator_of_notMem hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
  let g : ℝ → ℝ := fun t ↦ ∫ x, ψ x ∂(sukosdMixtureMeasure t)
  have hg_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      g t = ∫ x in Set.Icc (19 / 80 : ℝ) (1 / 4), sukosdMixturePDF t x := fun t ht ↦ by
    rw [show g t = ∫ x, ψ x ∂(sukosdMixtureMeasure t) from rfl, sukosdMixtureMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (μ := volume)
        (f := fun x ↦ ENNReal.ofReal (sukosdMixturePDF t x))
        (ENNReal.measurable_ofReal.comp (measurable_sukosdMixturePDF t))
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
    · simp only [ψ, Set.indicator_of_mem hx, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (sukosdMixturePDF_nonneg ht x)]
    · simp only [ψ, Set.indicator_of_notMem hx, smul_zero]
  have hg_deriv_bound : ∃ C_m : ℝ, 0 < C_m ∧
      ∀ t ∈ Metric.ball (1 / 2 : ℝ) (1 / 4), ∀ x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4),
        |sukosdMixturePDFDeriv t x| ≤ C_m := by
    refine ⟨10 ^ 11 * Real.exp 1250 + 1, by positivity, fun t ht x hx ↦ ?_⟩
    have ht_icc : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
      exact ⟨by linarith, by linarith⟩
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩
    have hx_gt : (1 - t) * sukosdLeftEndpoint < x := by
      have h1t : 0 < 1 - t := sub_pos.mpr ht_ioo.2
      nlinarith [hx.1]
    have hg_pos : 0 < sukosdMixturePDF t x := sukosdMixturePDF_pos_of_gt ht_ioo hx_gt
    have hrat := sukosdMixturePDF_local_ratio_le ht_icc (by linarith [hx.2] : x ≤ 300)
    have hg_le : sukosdMixturePDF t x ≤ 400 := by
      rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def,
        shapeMixturePDF_eq_v_integral ht_ioo sukosdLambda_posB sukosdXi_posB sukosdSigma_posB]
      have h_pt_le : ∀ v ∈ Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          (1 / t) * exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu v ≤
          (4 * sukosdLambda) * pairedShapePDF v := fun v _ ↦ by
        have hexp_le : exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) ≤ sukosdLambda := by
          rw [exponentialPDFReal, gammaPDFReal]
          split_ifs with hnonneg
          · have h1 : Real.exp (-(sukosdLambda * ((x - (1 - t) * v) / t))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le hnonneg))
            simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]
            nlinarith [sukosdLambda_posB]
          · exact sukosdLambda_posB.le
        have h1t_le : (1 / t : ℝ) ≤ 4 := by
          rw [div_le_iff₀ ht_ioo.1]; linarith [ht_icc.1]
        have hfp_nn := pairedShapePDF_nonnegB v
        have hexp_nn : 0 ≤ exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) :=
          exponentialPDFReal_nonneg sukosdLambda_posB _
        rw [← pairedShapePDF_def]
        calc (1 / t) * exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) *
              pairedShapePDF v
            ≤ 4 * sukosdLambda * pairedShapePDF v := by gcongr
          _ = (4 * sukosdLambda) * pairedShapePDF v := by ring
      have hint_lhs : IntegrableOn (fun v ↦
          (1 / t) * exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu v)
          (Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu)) := by
        refine (integrable_pairedShapePDF'.const_mul (4 * sukosdLambda)).integrableOn.mono' ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          have h_if : Measurable fun v : ℝ ↦
              exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) := by
            unfold exponentialPDFReal gammaPDFReal
            exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
              (by fun_prop) measurable_const
          exact (measurable_const.mul h_if).mul
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
          have h_nn : 0 ≤ (1 / t) * exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) *
              gevShapePDF sukosdXi sukosdSigma sukosdMu v :=
            mul_nonneg (mul_nonneg (by positivity [ht_ioo.1])
              (exponentialPDFReal_nonneg sukosdLambda_posB _))
              (gevShapePDF_nonneg sukosdSigma_posB v)
          rw [Real.norm_of_nonneg h_nn]
          exact h_pt_le v hv
      have hmono := setIntegral_mono_on hint_lhs
        (integrable_pairedShapePDF'.const_mul (4 * sukosdLambda)).integrableOn
        measurableSet_Ioi h_pt_le
      rw [integral_const_mul] at hmono
      have h_int1 : (∫ v in Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          pairedShapePDF v) ≤ 1 := by
        calc (∫ v in Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu), pairedShapePDF v)
            ≤ ∫ v, pairedShapePDF v :=
              setIntegral_le_integral integrable_pairedShapePDF'
                (ae_of_all _ fun v ↦ pairedShapePDF_nonnegB v)
          _ = 1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_posB sukosdSigma_posB
      have h_int_nn : 0 ≤ ∫ v in Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
          pairedShapePDF v :=
        setIntegral_nonneg measurableSet_Ioi fun v _ ↦ pairedShapePDF_nonnegB v
      have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
      calc (∫ v in Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu),
            (1 / t) * exponentialPDFReal sukosdLambda ((x - (1 - t) * v) / t) *
              gevShapePDF sukosdXi sukosdSigma sukosdMu v)
          ≤ (4 * sukosdLambda) *
              (∫ v in Set.Ioi (gevLeftEndpoint sukosdXi sukosdSigma sukosdMu), pairedShapePDF v) :=
            hmono
        _ ≤ (4 * 2) * 1 := by gcongr
        _ ≤ 400 := by norm_num
    have hsq_le : sukosdMixturePDFDeriv t x ^ 2 ≤ 400 * (10 ^ 19 * Real.exp 2500) := by
      have h1 : sukosdMixturePDFDeriv t x ^ 2 =
          (sukosdMixturePDFDeriv t x ^ 2 / sukosdMixturePDF t x) * sukosdMixturePDF t x := by
        field_simp [hg_pos.ne']
      rw [h1]
      calc (sukosdMixturePDFDeriv t x ^ 2 / sukosdMixturePDF t x) * sukosdMixturePDF t x
          ≤ (10 ^ 19 * Real.exp 2500) * sukosdMixturePDF t x :=
            mul_le_mul_of_nonneg_right hrat hg_pos.le
        _ ≤ (10 ^ 19 * Real.exp 2500) * 400 :=
            mul_le_mul_of_nonneg_left hg_le (by positivity)
        _ = 400 * (10 ^ 19 * Real.exp 2500) := by ring
    have hsq_le2 : |sukosdMixturePDFDeriv t x| ^ 2 ≤ (10 ^ 11 * Real.exp 1250 + 1) ^ 2 := by
      rw [sq_abs]
      have hexp2 : Real.exp 2500 = (Real.exp 1250) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      have h_nn : 0 ≤ Real.exp 1250 := (Real.exp_pos _).le
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq_le2 (by positivity)).2
  rcases hg_deriv_bound with ⟨C_m, _, hC_m⟩
  let F_m : ℝ → ℝ → ℝ := fun t x ↦ (Set.Icc (19 / 80 : ℝ) (1 / 4)).indicator (sukosdMixturePDF t) x
  let F'_m : ℝ → ℝ → ℝ := fun t x ↦
    (Set.Icc (19 / 80 : ℝ) (1 / 4)).indicator (sukosdMixturePDFDeriv t) x
  have hF'_meas : AEStronglyMeasurable (F'_m (1 / 2)) volume := by
    have h_ae : F'_m (1 / 2) =
        (Set.Icc (19 / 80 : ℝ) (1 / 4)).indicator (fun x ↦ 2 * sukosdLambda * sukosdN (2 * x)) := by
      ext x
      by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
      · have hx_gt : (1 / 2) * sukosdLeftEndpoint < x := by nlinarith [hx.1]
        simp only [F'_m, Set.indicator_of_mem hx, sukosdMixturePDFDeriv_half_eq_sukosdN hx_gt]
      · simp only [F'_m, Set.indicator_of_notMem hx]
    rw [h_ae]
    have hn_meas : Measurable sukosdN := by
      have hN : sukosdN = fun t ↦ 2 * t * pairedShapePDF t + sukosdD t := funext sukosdN_def
      have hD : sukosdD = fun t ↦ ∫ v in Set.Ioc sukosdLeftEndpoint t,
          (4 * sukosdLambda * (t - v) - 2 - 2 * sukosdLambda * t) *
            Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := funext sukosdD_def
      rw [hN, hD, pairedShapePDF_def]
      refine ((measurable_const.mul measurable_id).mul
        (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add ?_
      let F_ind : ℝ → ℝ → ℝ := fun t v ↦
        (Set.Ioc sukosdLeftEndpoint t).indicator
          (fun w ↦ (4 * sukosdLambda * (t - w) - 2 - 2 * sukosdLambda * t) *
            Real.exp (-(sukosdLambda * (t - w))) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu w) v
      have hsub : Measurable (fun p : ℝ × ℝ ↦
          (4 * sukosdLambda * (p.1 - p.2) - 2 - 2 * sukosdLambda * p.1) *
            Real.exp (-(sukosdLambda * (p.1 - p.2))) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu p.2) :=
        (((by fun_prop : Measurable fun p : ℝ × ℝ ↦
            4 * sukosdLambda * (p.1 - p.2) - 2 - 2 * sukosdLambda * p.1).mul
          (Real.measurable_exp.comp (by fun_prop))).mul
          ((measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu).comp measurable_snd))
      have h_ind : Measurable (Function.uncurry F_ind) := by
        have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc sukosdLeftEndpoint p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst)
        rw [show Function.uncurry F_ind = fun p : ℝ × ℝ ↦
          if p.2 ∈ Set.Ioc sukosdLeftEndpoint p.1 then
            (4 * sukosdLambda * (p.1 - p.2) - 2 - 2 * sukosdLambda * p.1) *
              Real.exp (-(sukosdLambda * (p.1 - p.2))) *
              gevShapePDF sukosdXi sukosdSigma sukosdMu p.2
          else 0 by ext p; simp only [Function.uncurry, F_ind, Set.indicator_apply]]
        exact hsub.ite hs measurable_const
      have hint_meas : Measurable (fun t : ℝ ↦ ∫ v, F_ind t v) :=
        (StronglyMeasurable.integral_prod_right h_ind.stronglyMeasurable).measurable
      simpa [F_ind, integral_indicator measurableSet_Ioc] using hint_meas
    exact ((measurable_const.mul (hn_meas.comp (by fun_prop))).indicator
      measurableSet_Icc).aestronglyMeasurable
  have hg_hasDeriv : HasDerivAt g
      (∫ x in Set.Icc (19 / 80 : ℝ) (1 / 4), sukosdMixturePDFDeriv (1 / 2) x) (1 / 2) := by
    have h_ball : Metric.ball (1 / 2 : ℝ) (1 / 4) ∈ 𝓝 (1 / 2 : ℝ) :=
      Metric.ball_mem_nhds (1 / 2) (by norm_num)
    have hF_meas : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), AEStronglyMeasurable (F_m t) volume := by
      filter_upwards [h_ball] with t _
      exact ((measurable_sukosdMixturePDF t).indicator measurableSet_Icc).aestronglyMeasurable
    have hF_int : Integrable (F_m (1 / 2)) volume := by
      have hint_full : Integrable (sukosdMixturePDF (1 / 2)) volume := by
        by_contra hnot
        have hzero : (∫ x, sukosdMixturePDF (1 / 2) x) = 0 := integral_undef hnot
        have hone : (∫ x, sukosdMixturePDF (1 / 2) x) = 1 :=
          integral_sukosdMixturePDF_eq_one ⟨by norm_num, by norm_num⟩
        linarith
      exact hint_full.indicator measurableSet_Icc
    let bound_m : ℝ → ℝ := (Set.Icc (19 / 80 : ℝ) (1 / 4)).indicator (fun _ ↦ C_m)
    have h_bound_int : Integrable bound_m volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (C := C_m) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have h_bound_ae : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (1 / 2 : ℝ) (1 / 4),
        ‖F'_m t x‖ ≤ bound_m x := by
      filter_upwards with x t ht
      by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
      · simp only [F'_m, bound_m, Set.indicator_of_mem hx, Real.norm_eq_abs]
        exact hC_m t ht x hx
      · simp only [F'_m, bound_m, Set.indicator_of_notMem hx, norm_zero, le_refl]
    have h_deriv_ae : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (1 / 2 : ℝ) (1 / 4),
        HasDerivAt (fun q ↦ F_m q x) (F'_m t x) t := by
      filter_upwards with x t ht
      have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
        exact ⟨by linarith, by linarith⟩
      by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
      · simp only [F_m, F'_m, Set.indicator_of_mem hx]
        have hx_gt : (1 - t) * gevLeftEndpoint sukosdXi sukosdSigma sukosdMu < x := by
          have h1t : 0 < 1 - t := sub_pos.mpr ht_ioo.2
          rw [← sukosdLeftEndpoint_def]
          nlinarith [hx.1]
        exact hasDerivAt_sukosdMixturePDF ht_ioo hx_gt
      · simp only [F_m, F'_m, Set.indicator_of_notMem hx]
        exact hasDerivAt_const t 0
    obtain ⟨_, h_int_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      h_ball hF_meas hF_int hF'_meas h_bound_ae h_bound_int h_deriv_ae
    have hm_eq_ball : g =ᶠ[𝓝 (1 / 2 : ℝ)] fun t ↦ ∫ x, F_m t x := by
      filter_upwards [h_ball] with t ht
      have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
        exact ⟨by linarith, by linarith⟩
      rw [hg_eq t ht_ioo, integral_indicator measurableSet_Icc]
    rw [integral_indicator measurableSet_Icc] at h_int_deriv
    exact h_int_deriv.congr_of_eventuallyEq hm_eq_ball
  have hg'_neg : deriv g (1 / 2) < 0 := by
    rw [hg_hasDeriv.deriv]
    have h_pt_neg : ∀ x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4), 0 < -sukosdMixturePDFDeriv (1 / 2) x := by
      intro x hx
      have hx_gt : (1 / 2) * sukosdLeftEndpoint < x := by nlinarith [hx.1]
      rw [sukosdMixturePDFDeriv_half_eq_sukosdN hx_gt]
      have hs_icc : 2 * x ∈ Set.Icc (19 / 40 : ℝ) (1 / 2) :=
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hN := sukosdN_neg_on_Icc hs_icc
      nlinarith [sukosdLambda_posB]
    have hint_neg : IntegrableOn (fun x ↦ -sukosdMixturePDFDeriv (1 / 2) x)
        (Set.Icc (19 / 80 : ℝ) (1 / 4)) := by
      have hconst_ind : Integrable ((Set.Icc (19 / 80 : ℝ) (1 / 4)).indicator (fun _ ↦ C_m))
          volume :=
        (integrableOn_const (C := C_m)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Icc
      have h1 : Integrable (fun x ↦ -F'_m (1 / 2) x) volume :=
        hconst_ind.mono' hF'_meas.neg (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
          · simp only [F'_m, Set.indicator_of_mem hx, norm_neg, Real.norm_eq_abs]
            exact hC_m (1 / 2) (Metric.mem_ball_self (by norm_num)) x hx
          · simp only [F'_m, Set.indicator_of_notMem hx, neg_zero, norm_zero, le_refl])
      have h1' : Integrable
          ((Set.Icc (19 / 80 : ℝ) (1 / 4)).indicator (fun x ↦ -sukosdMixturePDFDeriv (1 / 2) x))
          volume := by
        convert h1 using 1
        ext x
        by_cases hx : x ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
        · simp only [F'_m, Set.indicator_of_mem hx]
        · simp only [F'_m, Set.indicator_of_notMem hx, neg_zero]
      exact (integrable_indicator_iff measurableSet_Icc).mp h1'
    have hpos : 0 < ∫ x in Set.Icc (19 / 80 : ℝ) (1 / 4), -sukosdMixturePDFDeriv (1 / 2) x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ (h_pt_neg x hx).le) hint_neg]
      refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Icc (19 / 80 : ℝ) (1 / 4)) fun x hx ↦ ?_)
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by norm_num)
      · exact ⟨Function.mem_support.mpr (h_pt_neg x hx).ne', hx⟩
    rw [integral_neg] at hpos
    linarith
  let T : (Fin 1 → ℝ) → ℝ := fun x ↦ ψ (x 0)
  have hT_meas : Measurable T := hψ_meas.comp (measurable_pi_apply 0)
  have hmp : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
        (Measure.pi fun _ : Fin 1 ↦ sukosdMixtureMeasure t) (sukosdMixtureMeasure t) := by
    intro t ht
    have : IsProbabilityMeasure (sukosdMixtureMeasure t) :=
      isProbabilityMeasure_sukosdMixtureMeasure ht
    exact measurePreserving_eval (fun _ : Fin 1 ↦ sukosdMixtureMeasure t) 0
  have hT_lp : ∀ᶠ t in 𝓝 (1 / 2 : ℝ),
      MemLp T 2 (Measure.pi fun _ : Fin 1 ↦ sukosdMixtureMeasure t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
      with t ht
    have : IsProbabilityMeasure (sukosdMixtureMeasure t) :=
      isProbabilityMeasure_sukosdMixtureMeasure ht
    have hψ_bdd : MemLp ψ 2 (sukosdMixtureMeasure t) :=
      MemLp.of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        by_cases hy : y ∈ Set.Icc (19 / 80 : ℝ) (1 / 4)
        · simp only [ψ, Set.indicator_of_mem hy, norm_one, le_refl]
        · simp only [ψ, Set.indicator_of_notMem hy, norm_zero, zero_le_one])
    exact hψ_bdd.comp_measurePreserving (hmp t ht)
  have hT_exp :
      (fun t ↦ ∫ x, T x ∂(Measure.pi fun _ : Fin 1 ↦ sukosdMixtureMeasure t)) =ᶠ[𝓝 (1 / 2)]
        g := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]
      with t ht
    simpa only [T, g] using
      (hmp t ht).integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding ψ
  have hT_sq :
      (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ sukosdMixtureMeasure t)) =ᶠ[𝓝 (1 / 2)]
        g := by
    filter_upwards [hT_exp] with t ht
    have heq : (fun x : Fin 1 → ℝ ↦ T x ^ 2) = T := by ext x; exact hψ_sq (x 0)
    rw [heq, ht]
  have hT_cont : ContinuousAt
      (fun t ↦ ∫ x, T x ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ sukosdMixtureMeasure t)) (1 / 2) :=
    hg_hasDeriv.continuousAt.congr_of_eventuallyEq hT_sq
  exact ⟨1, T, g, Nat.one_pos, hT_meas, hT_lp, hT_cont, hT_exp, sq_pos_of_neg hg'_neg,
    cramerRao_sukosd_half_general 1 Nat.one_pos hT_meas hT_lp hT_cont hT_exp⟩

end CertifiedFisherBoundAndLemma4

end Papers.arxiv_1801_03055
