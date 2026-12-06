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

public import Papers.arxiv_1801_03055.FisherRightTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Local Score Ratio Bounds for the Sükösd SHAPE Mixture near `p = 1/2`

Provides integration-by-parts for the mixture derivative and a uniform dominated-convergence
upper bound on $(\partial_p g(x, p))^2 / g(x, p)$ for $p \in [1/4, 3/4]$ on the compact support
region $x \in (\tfrac{3}{4} v_0, 300]$.

## Main declarations

- `pairedShapePDF_integral_Ioc_leftEndpoint`: exact antiderivative evaluation of
  $\int_{v_0}^w f_{\mathrm{pair}}(v)\,dv$.
- `sukosdMixturePDFDeriv_ibp`: integration by parts for the $f_{\mathrm{pair}}'$ term in
  $\partial_p g(x, c)$.
- `sukosdMixturePDF_local_ratio_le`: uniform bound
  $(\partial_p g(x, c))^2 / g(x, c) \le 10^{17} e^{2000}$ for $c \in [1/4, 3/4]$ and
  $\tfrac{3}{4} v_0 < x \le 300$.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2 (lines 470–520):
  regularity of the Sükösd mixture density for Cramér–Rao and Lemma 4.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section LocalScoreRatioBounds

private lemma sukosdLambda_pos4 : 0 < sukosdLambda := by norm_num[sukosdLambda_def]
private lemma sukosdXi_pos4 : 0 < sukosdXi := by norm_num[sukosdXi_def]
private lemma sukosdSigma_pos4 : 0 < sukosdSigma := by norm_num[sukosdSigma_def]

private lemma unpairedShapePDF_eq_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    unpairedShapePDF u = sukosdLambda * Real.exp (-(sukosdLambda * u)) := by
  rw [unpairedShapePDF_def]; unfold exponentialPDFReal gammaPDFReal; simp[hu, Real.Gamma_one]

private lemma unpairedShapePDF_le_two (u : ℝ) : unpairedShapePDF u ≤ 2 := by
  by_cases hu : 0 ≤ u
  · rw [unpairedShapePDF_eq_exp_of_nonneg hu]
    have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
    have hexp : Real.exp (-(sukosdLambda * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos4.le hu))
    nlinarith [sukosdLambda_pos4, hlam, hexp]
  · rw [unpairedShapePDF_def]
    simp[exponentialPDFReal, gammaPDFReal, hu]

theorem pairedShapePDF_integral_Ioc_leftEndpoint {w : ℝ} (hw : sukosdLeftEndpoint < w) :
    (∫ v in Set.Ioc sukosdLeftEndpoint w, pairedShapePDF v) =
      sukosdSigma * (1 + sukosdXi * ((w - sukosdMu) / sukosdSigma)) ^ (1 + 1 / sukosdXi) *
        pairedShapePDF w := by
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos4; have hσ : 0 < σ := sukosdSigma_pos4
  let zfn : ℝ → ℝ := fun v ↦ 1 + ξ * ((v - μ) / σ)
  have hz_eq : ∀ v : ℝ, zfn v = (ξ / σ) * (v - sukosdLeftEndpoint) := by
    intro v
    rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only[zfn, ξ, σ, μ]
    field_simp [sukosdXi_pos4.ne', sukosdSigma_pos4.ne']
    ring
  have hz_pos : ∀ v : ℝ, sukosdLeftEndpoint < v → 0 < zfn v := fun v hv ↦ by
    rw [hz_eq]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv)
  let G : ℝ → ℝ := fun v ↦ Real.exp (-((zfn v) ^ (-1 / ξ)))
  have hG_deriv : ∀ v ∈ Set.Ioo sukosdLeftEndpoint w, HasDerivAt G (pairedShapePDF v) v := by
    intro v hv
    have hzp := hz_pos v hv.1
    have hz_d : HasDerivAt zfn (ξ / σ) v := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + ξ * ((x - μ) / σ)) (0 + ξ * (1 / σ)) v :=
        (hasDerivAt_const v (1 : ℝ)).add (((hasDerivAt_id v).sub_const μ).div_const σ |>.const_mul
          ξ)
      exact h1.congr_deriv (by ring)
    have hu_d : HasDerivAt (fun x ↦ (zfn x) ^ (-1 / ξ))
        ((-1 / ξ) * (zfn v) ^ (-1 / ξ - 1) * (ξ / σ)) v :=
      (hz_d.rpow_const (Or.inl hzp.ne')).congr_deriv (by ring)
    have hG_d := hu_d.neg.exp
    refine hG_d.congr_deriv ?_
    rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with hpos
    · have hξ_ne : ξ ≠ 0 := hξ.ne'
      have h_exp_eq : -1 / ξ - 1 = -1 - 1 / ξ := by ring
      rw [h_exp_eq]
      calc
        Real.exp (-zfn v ^ (-1 / ξ)) * -(-1 / ξ * zfn v ^ (-1 - 1 / ξ) * (ξ / σ))
            = (ξ * (1 / ξ)) * (1 / σ) * zfn v ^ (-1 - 1 / ξ) * Real.exp (-zfn v ^ (-1 / ξ)) := by
              ring
        _ = (1 / σ) * zfn v ^ (-1 - 1 / ξ) * Real.exp (-zfn v ^ (-1 / ξ)) := by
              rw [mul_one_div_cancel hξ_ne, one_mul]
    · exfalso; exact hpos hzp
  have hG_tendsto_left : Tendsto G (𝓝[>] sukosdLeftEndpoint) (𝓝 0) := by
    have hz_tend : Tendsto zfn (𝓝[>] sukosdLeftEndpoint) (𝓝[>] 0) := by
      have hcont : Continuous zfn := by dsimp[zfn]; fun_prop
      have h0 : zfn sukosdLeftEndpoint = 0 := by rw [hz_eq, sub_self, mul_zero]
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h0 ▸ hcont.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hz_pos v hv
    have hu_tend : Tendsto (fun v ↦ (zfn v) ^ (-1 / ξ)) (𝓝[>] sukosdLeftEndpoint) atTop := by
      have h_inv : Tendsto (fun v ↦ (zfn v)⁻¹) (𝓝[>] sukosdLeftEndpoint) atTop :=
        tendsto_inv_nhdsGT_zero.comp hz_tend
      have h_rpow := (tendsto_rpow_atTop (one_div_pos.mpr hξ)).comp h_inv
      refine h_rpow.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hzp := hz_pos v hv
      simp only[Function.comp_apply]
      rw [Real.inv_rpow hzp.le, ← Real.rpow_neg hzp.le, neg_div]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu_tend)
  have hG_tendsto_right : Tendsto G (𝓝[<] w) (𝓝 (G w)) := by
    have hzp := hz_pos w hw
    have hcont_at : ContinuousAt G w := by
      have hz_c : ContinuousAt zfn w := (by dsimp[zfn]; fun_prop : Continuous zfn).continuousAt
      exact Real.continuous_exp.continuousAt.comp
        ((hz_c.rpow_const (Or.inl hzp.ne')).neg)
    exact hcont_at.continuousWithinAt
  rw [← intervalIntegral.integral_of_le hw.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hw hG_deriv
      integrable_pairedShapePDF'.intervalIntegrable hG_tendsto_left hG_tendsto_right, sub_zero]
  have hzw := hz_pos w hw
  rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with hpos
  · dsimp only[G, zfn, ξ, σ, μ]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hpow_add : (zfn w) ^ (1 + 1 / ξ) * (zfn w) ^ (-1 - 1 / ξ) = 1 := by
      rw [← Real.rpow_add hzw, show (1 + 1 / ξ) + (-1 - 1 / ξ) = 0 by ring, Real.rpow_zero]
    calc
      Real.exp (-(zfn w ^ (-1 / ξ))) =
          (σ * (1 / σ)) * ((zfn w) ^ (1 + 1 / ξ) * (zfn w) ^ (-1 - 1 / ξ)) *
            Real.exp (-(zfn w ^ (-1 / ξ))) := by
          rw [mul_one_div_cancel hσ_ne, hpow_add, one_mul, one_mul]
      _ = σ * (zfn w) ^ (1 + 1 / ξ) *
            ((1 / σ) * (zfn w) ^ (-1 - 1 / ξ) * Real.exp (-(zfn w ^ (-1 / ξ)))) := by ring
  · exfalso; exact hpos hzw

theorem sukosdMixturePDFDeriv_ibp {c x a : ℝ}
    (hc : c ∈ Set.Ioo 0 1) (ha_nn : 0 ≤ a)
    (ha_lt : a < x - (1 - c) * sukosdLeftEndpoint) :
    let b := x - (1 - c) * sukosdLeftEndpoint
    let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
      pairedShapePDF ((x - y) / (1 - c))
    let T₃ : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * (unpairedShapePDF (y / c) *
      (((x - y) / (1 - c) ^ 2) *
        gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))
    (∫ y in Set.Ioc a b, T₃ y) =
      ((x - a) / (c * (1 - c) ^ 2)) * unpairedShapePDF (a / c) *
        pairedShapePDF ((x - a) / (1 - c)) -
      ∫ y in Set.Ioc a b,
        (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y := by
  intro b K T₃
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  let F : ℝ → ℝ := fun y ↦
    ((x - y) / (c * (1 - c) ^ 2)) * unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))
  have hF_deriv : ∀ y ∈ Set.Ioo a b,
      HasDerivAt F (-(1 / (1 - c)) * K y -
        (sukosdLambda * (x - y) / (c * (1 - c))) * K y - T₃ y) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_le_of_lt ha_nn hy.1
    have hv_gt : sukosdLeftEndpoint < (x - y) / (1 - c) := by
      rw [lt_div_iff₀ h1c]; dsimp only[b] at hy; nlinarith [hy.2]
    have hd1 : HasDerivAt (fun u : ℝ ↦ (x - u) / (c * (1 - c) ^ 2))
        (-1 / (c * (1 - c) ^ 2)) y := by
      simpa using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).div_const (c * (1 - c) ^ 2)
    have hd2 : HasDerivAt (fun u : ℝ ↦ unpairedShapePDF (u / c))
        ((-sukosdLambda / c) * unpairedShapePDF (y / c)) y := by
      have hyc : 0 < y / c := div_pos hy_pos hc.1
      have h_lin : HasDerivAt (fun u : ℝ ↦ u / c) (1 / c) y := by
        simpa using (hasDerivAt_id y).div_const c
      have h_exp : HasDerivAt (fun t : ℝ ↦ sukosdLambda * Real.exp (-(sukosdLambda * t)))
          (sukosdLambda * (-sukosdLambda * Real.exp (-(sukosdLambda * (y / c))))) (y / c) :=
        ((((hasDerivAt_id (y / c)).const_mul sukosdLambda).neg.exp).const_mul
          sukosdLambda).congr_deriv
          (by dsimp; ring)
      have h_comp := h_exp.comp y h_lin
      have hev : (fun u : ℝ ↦ unpairedShapePDF (u / c)) =ᶠ[𝓝 y]
          fun u : ℝ ↦ sukosdLambda * Real.exp (-(sukosdLambda * (u / c))) := by
        filter_upwards [eventually_gt_nhds hy_pos] with u hu
        exact unpairedShapePDF_eq_exp_of_nonneg (div_nonneg hu.le hc.1.le)
      refine (h_comp.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [unpairedShapePDF_eq_exp_of_nonneg hyc.le]
      ring
    have hd3 : HasDerivAt (fun u : ℝ ↦ pairedShapePDF ((x - u) / (1 - c)))
        ((-1 / (1 - c)) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))) y := by
      have h_lin : HasDerivAt (fun u : ℝ ↦ (x - u) / (1 - c)) (-1 / (1 - c)) y := by
        simpa using ((hasDerivAt_const y x).sub (hasDerivAt_id y)).div_const (1 - c)
      have h_comp := (hasDerivAt_gevShapePDF_of_gt_leftEndpoint sukosdXi_pos4 sukosdSigma_pos4
        (μ := sukosdMu) hv_gt).comp y h_lin
      refine h_comp.congr_deriv ?_
      ring
    have h12 : HasDerivAt (fun u : ℝ ↦ ((x - u) / (c * (1 - c) ^ 2)) * unpairedShapePDF (u / c))
        ((-1 / (c * (1 - c) ^ 2)) * unpairedShapePDF (y / c) +
          ((x - y) / (c * (1 - c) ^ 2)) * ((-sukosdLambda / c) * unpairedShapePDF (y / c))) y :=
      hd1.mul hd2
    have hprod : HasDerivAt F
        (((-1 / (c * (1 - c) ^ 2)) * unpairedShapePDF (y / c) +
            ((x - y) / (c * (1 - c) ^ 2)) * ((-sukosdLambda / c) * unpairedShapePDF (y / c))) *
          pairedShapePDF ((x - y) / (1 - c)) +
          (((x - y) / (c * (1 - c) ^ 2)) * unpairedShapePDF (y / c)) *
            ((-1 / (1 - c)) * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))
        y :=
      h12.mul hd3
    refine hprod.congr_deriv ?_
    dsimp only[K, T₃]
    have hc_ne : c ≠ 0 := hc.1.ne'
    have h1c_ne : 1 - c ≠ 0 := h1c.ne'
    field_simp [hc_ne, h1c_ne]
    ring
  have hF_left : Tendsto F (𝓝[>] a) (𝓝 (F a)) := by
    have h1 : ContinuousAt (fun u : ℝ ↦ (x - u) / (c * (1 - c) ^ 2)) a := by fun_prop
    have h2 : ContinuousWithinAt (fun u : ℝ ↦ unpairedShapePDF (u / c)) (Set.Ioi a) a := by
      have hev : (fun u : ℝ ↦ unpairedShapePDF (u / c)) =ᶠ[𝓝[>] a]
          fun u : ℝ ↦ sukosdLambda * Real.exp (-(sukosdLambda * (u / c))) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact unpairedShapePDF_eq_exp_of_nonneg (div_nonneg (le_trans ha_nn hu.le) hc.1.le)
      have hlim : Tendsto (fun u : ℝ ↦ sukosdLambda * Real.exp (-(sukosdLambda * (u / c))))
          (𝓝[>] a) (𝓝 (unpairedShapePDF (a / c))) := by
        rw [unpairedShapePDF_eq_exp_of_nonneg (div_nonneg ha_nn hc.1.le)]
        exact (by fun_prop : Continuous fun u : ℝ ↦
          sukosdLambda * Real.exp (-(sukosdLambda * (u / c)))).continuousWithinAt
      exact hlim.congr' hev.symm
    have h3 : ContinuousAt (fun u : ℝ ↦ pairedShapePDF ((x - u) / (1 - c))) a := by
      have hv_gt : sukosdLeftEndpoint < (x - a) / (1 - c) := by
        rw [lt_div_iff₀ h1c]; nlinarith [ha_lt, h1c]
      have h_lin : ContinuousAt (fun u : ℝ ↦ (x - u) / (1 - c)) a := by fun_prop
      have h_gev : ContinuousAt (gevShapePDF sukosdXi sukosdSigma sukosdMu)
          ((x - a) / (1 - c)) :=
        (continuousOn_gevShapePDF_Ioi sukosdXi_pos4 sukosdSigma_pos4 (μ := sukosdMu)).continuousAt
          (Ioi_mem_nhds hv_gt)
      exact h_gev.comp (x := a) h_lin
    exact (h1.continuousWithinAt.mul h2).mul h3.continuousWithinAt
  have hF_right : Tendsto F (𝓝[<] b) (𝓝 0) := by
    have h_v_tend : Tendsto (fun u : ℝ ↦ (x - u) / (1 - c)) (𝓝[<] b)
        (𝓝[>] sukosdLeftEndpoint) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h_at : (x - b) / (1 - c) = sukosdLeftEndpoint := by
          dsimp only[b]; field_simp [h1c.ne']; ring
        rw [← h_at]
        exact (by fun_prop : Continuous fun u : ℝ ↦ (x - u) / (1 - c)).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with u hu
        rw [Set.mem_Ioi, lt_div_iff₀ h1c]; dsimp only[b] at hu; nlinarith [show u < b from hu]
    have h_fp_tend : Tendsto (fun u : ℝ ↦ pairedShapePDF ((x - u) / (1 - c))) (𝓝[<] b) (𝓝 0) := by
      have h_gev0 : Tendsto (gevShapePDF sukosdXi sukosdSigma sukosdMu)
          (𝓝[>] sukosdLeftEndpoint) (𝓝 0) := by
        let zfn : ℝ → ℝ := fun v ↦ 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)
        have hz_eq : ∀ v : ℝ, zfn v = (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
          intro v; dsimp only[zfn, sukosdLeftEndpoint_def, gevLeftEndpoint_def]
          field_simp [sukosdXi_pos4.ne', sukosdSigma_pos4.ne']; ring
        have hz_tend : Tendsto zfn (𝓝[>] sukosdLeftEndpoint) (𝓝[>] 0) := by
          have h0 : zfn sukosdLeftEndpoint = 0 := by rw [hz_eq, sub_self, mul_zero]
          rw [tendsto_nhdsWithin_iff]
          refine ⟨h0 ▸ (by dsimp[zfn]; fun_prop : Continuous zfn).continuousWithinAt, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with v hv
          rw [Set.mem_Ioi, hz_eq]
          exact mul_pos (div_pos sukosdXi_pos4 sukosdSigma_pos4) (sub_pos.mpr hv)
        have hu_tend : Tendsto (fun v ↦ (zfn v) ^ (-1 / sukosdXi))
            (𝓝[>] sukosdLeftEndpoint) atTop := by
          have h_inv : Tendsto (fun v ↦ (zfn v)⁻¹) (𝓝[>] sukosdLeftEndpoint) atTop :=
            tendsto_inv_nhdsGT_zero.comp hz_tend
          have h_rpow := (tendsto_rpow_atTop (one_div_pos.mpr sukosdXi_pos4)).comp h_inv
          refine h_rpow.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with v hv
          have hzp : 0 < zfn v := by
            rw [hz_eq]; exact mul_pos (div_pos sukosdXi_pos4 sukosdSigma_pos4) (sub_pos.mpr hv)
          simp only[Function.comp_apply]
          rw [Real.inv_rpow hzp.le, ← Real.rpow_neg hzp.le, neg_div]
        have h_u_prod : Tendsto (fun v ↦
            (1 / sukosdSigma) * ((zfn v) ^ (-1 / sukosdXi)) ^ (sukosdXi + 1) *
              Real.exp (-((zfn v) ^ (-1 / sukosdXi))))
            (𝓝[>] sukosdLeftEndpoint) (𝓝 0) := by
          have h_base : Tendsto (fun u : ℝ ↦
              (1 / sukosdSigma) * u ^ (sukosdXi + 1) * Real.exp (-u)) atTop (𝓝 0) := by
            have h_rhs : Tendsto (fun u : ℝ ↦ (1 / sukosdSigma) * (u ^ 2 * Real.exp (-u)))
                atTop (𝓝 0) := by
              simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul
                (1 / sukosdSigma)
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs ?_ ?_
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
              have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
              exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one sukosdSigma_pos4.le)
                (Real.rpow_nonneg hu_pos.le _)) (Real.exp_pos _).le
            · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
              have hpow : u ^ (sukosdXi + 1) ≤ u ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num[sukosdXi_def])
              have hsig_nn : 0 ≤ 1 / sukosdSigma := div_nonneg zero_le_one sukosdSigma_pos4.le
              have hexp_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
              calc
                (1 / sukosdSigma) * u ^ (sukosdXi + 1) * Real.exp (-u)
                    ≤ (1 / sukosdSigma) * u ^ (2 : ℕ) * Real.exp (-u) := by gcongr
                _ = (1 / sukosdSigma) * (u ^ 2 * Real.exp (-u)) := by ring
          exact h_base.comp hu_tend
        refine h_u_prod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        have hzp : 0 < zfn v := by
          rw [hz_eq]; exact mul_pos (div_pos sukosdXi_pos4 sukosdSigma_pos4) (sub_pos.mpr hv)
        rw [gevShapePDF_def]
        dsimp only[zfn] at hzp ⊢
        simp only[hzp, ↓reduceIte]
        have h_exp : (-1 / sukosdXi) * (sukosdXi + 1) = -1 - 1 / sukosdXi := by
          have hξ_ne : sukosdXi ≠ 0 := sukosdXi_pos4.ne'
          field_simp [hξ_ne]
          ring
        rw [← Real.rpow_mul hzp.le, h_exp]
      exact h_gev0.comp h_v_tend
    have h_pref_tend : Tendsto (fun u : ℝ ↦
        ((x - u) / (c * (1 - c) ^ 2)) * unpairedShapePDF (u / c)) (𝓝[<] b)
        (𝓝 (((x - b) / (c * (1 - c) ^ 2)) * (sukosdLambda * Real.exp (-(sukosdLambda
          * (b / c)))))) := by
      have hev : (fun u : ℝ ↦ ((x - u) / (c * (1 - c) ^ 2)) * unpairedShapePDF (u / c)) =ᶠ[𝓝[<] b]
          fun u : ℝ ↦ ((x - u) / (c * (1 - c) ^ 2)) *
            (sukosdLambda * Real.exp (-(sukosdLambda * (u / c)))) := by
        filter_upwards [Ioo_mem_nhdsLT ha_lt] with u hu
        rw [unpairedShapePDF_eq_exp_of_nonneg (div_nonneg (le_trans ha_nn hu.1.le) hc.1.le)]
      have hcont : Continuous fun u : ℝ ↦
          ((x - u) / (c * (1 - c) ^ 2)) * (sukosdLambda * Real.exp (-(sukosdLambda * (u / c))))
            := by
        fun_prop
      exact hcont.continuousWithinAt.congr' hev.symm
    simpa[F] using h_pref_tend.mul h_fp_tend
  have hi_T3 : IntegrableOn T₃ (Set.Ioc a b) := by
    let M : ℝ := (1 / (c * (1 - c))) * 2 * ((|x| + |b|) / (1 - c) ^ 2) * 10 ^ 8
    refine (integrableOn_const (C := M)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · dsimp only[T₃, unpairedShapePDF_def]
      exact (measurable_const.mul
        ((by fun_prop : Measurable fun y : ℝ ↦ exponentialPDFReal sukosdLambda (y / c)).mul
          ((by fun_prop : Measurable fun y : ℝ ↦ (x - y) / (1 - c) ^ 2).mul
            (measurable_gevShapePDFDeriv''.comp (by fun_prop))))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      dsimp only[T₃]
      have hu_nn : 0 ≤ unpairedShapePDF (y / c) := exponentialPDFReal_nonneg sukosdLambda_pos4 _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr (mul_pos hc.1 h1c)),
        abs_of_nonneg hu_nn]
      have hu := unpairedShapePDF_le_two (y / c)
      have hxy : |(x - y) / (1 - c) ^ 2| ≤ (|x| + |b|) / (1 - c) ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos h1c)]
        gcongr
        have hy_abs : |y| ≤ |b| := by
          rw [abs_of_nonneg (le_trans ha_nn hy.1.le), abs_of_nonneg (le_trans ha_nn ha_lt.le)]
          exact hy.2
        linarith [abs_sub_le x 0 y, show |x - 0| = |x| by simp, show |0 - y| = |y| by simp]
      have hdp := gevShapePDFDeriv_abs_le_const ((x - y) / (1 - c))
      have hpref_nn : 0 ≤ 1 / (c * (1 - c)) := div_nonneg zero_le_one (mul_nonneg hc.1.le h1c.le)
      have h2_nn : 0 ≤ |(x - y) / (1 - c) ^ 2| := abs_nonneg _
      have h3_nn : 0 ≤ |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))| :=
        abs_nonneg _
      have h_assoc : M = (1 / (c * (1 - c))) * (2 * (((|x| + |b|) / (1 - c) ^ 2) * 10 ^ 8)) := by
        dsimp only[M]; ring
      rw [h_assoc]
      gcongr
  have hi_K : IntegrableOn (fun y ↦ (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y)
      (Set.Ioc a b) := by
    let M : ℝ := (1 / (1 - c) + sukosdLambda * (|x| + |b|) / (c * (1 - c))) *
      (1 / (c * (1 - c))) * 2 * 100
    refine (integrableOn_const (C := M)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · dsimp only[K, unpairedShapePDF_def, pairedShapePDF_def]; fun_prop
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      dsimp only[K]
      have hlam_nn : 0 ≤ sukosdLambda := sukosdLambda_pos4.le
      have hc1c_nn : 0 ≤ c * (1 - c) := mul_nonneg hc.1.le h1c.le
      have h2_nn : 0 ≤ unpairedShapePDF (y / c) := exponentialPDFReal_nonneg sukosdLambda_pos4 _
      have h3_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) :=
        gevShapePDF_nonneg sukosdSigma_pos4 _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr (mul_pos hc.1 h1c)),
        abs_of_nonneg h2_nn, abs_of_nonneg h3_nn]
      have hu := unpairedShapePDF_le_two (y / c)
      have hfp := pairedShapePDF_le_100 ((x - y) / (1 - c))
      have hcoeff : |1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))| ≤
          1 / (1 - c) + sukosdLambda * (|x| + |b|) / (c * (1 - c)) := by
        have hy_abs : |y| ≤ |b| := by
          rw [abs_of_nonneg (le_trans ha_nn hy.1.le), abs_of_nonneg (le_trans ha_nn ha_lt.le)]
          exact hy.2
        have hxy : |x - y| ≤ |x| + |b| := by
          linarith [abs_sub_le x 0 y, show |x - 0| = |x| by simp, show |0 - y| = |y| by simp]
        calc
          |1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))|
              ≤ |1 / (1 - c)| + |sukosdLambda * (x - y) / (c * (1 - c))| := abs_add_le _ _
          _ = 1 / (1 - c) + sukosdLambda * |x - y| / (c * (1 - c)) := by
              rw [abs_of_pos (one_div_pos.mpr h1c), abs_div, abs_mul,
                abs_of_pos sukosdLambda_pos4, abs_of_pos (mul_pos hc.1 h1c)]
          _ ≤ 1 / (1 - c) + sukosdLambda * (|x| + |b|) / (c * (1 - c)) := by gcongr
      have h1_nn : 0 ≤ 1 / (c * (1 - c)) := div_nonneg zero_le_one hc1c_nn
      have hM_nn : 0 ≤ 1 / (1 - c) + sukosdLambda * (|x| + |b|) / (c * (1 - c)) :=
        add_nonneg (div_nonneg zero_le_one h1c.le)
          (div_nonneg (mul_nonneg hlam_nn (add_nonneg (abs_nonneg x) (abs_nonneg b))) hc1c_nn)
      dsimp only[M]
      calc
        |1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))| *
            (1 / (c * (1 - c)) * unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)))
            ≤ (1 / (1 - c) + sukosdLambda * (|x| + |b|) / (c * (1 - c))) *
                (1 / (c * (1 - c)) * 2 * 100) := by gcongr
        _ = M := by dsimp only[M]; ring
  have hi_sub : IntegrableOn (fun y ↦
      -(1 / (1 - c)) * K y - (sukosdLambda * (x - y) / (c * (1 - c))) * K y - T₃ y)
      (Set.Ioc a b) := by
    refine ((hi_K.neg).sub hi_T3).congr_fun (fun y _ ↦ ?_) measurableSet_Ioc
    dsimp[Pi.sub_apply, Pi.neg_apply]
    ring
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha_lt hF_deriv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt.le).mpr hi_sub)
    hF_left hF_right
  rw [intervalIntegral.integral_of_le ha_lt.le] at h_ftc
  have h_split :
      (∫ y in Set.Ioc a b,
        (-(1 / (1 - c)) * K y - (sukosdLambda * (x - y) / (c * (1 - c))) * K y - T₃ y)) =
      -(∫ y in Set.Ioc a b, (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y) -
        (∫ y in Set.Ioc a b, T₃ y) := by
    have h_rew :
        (∫ y in Set.Ioc a b,
          (-(1 / (1 - c)) * K y - (sukosdLambda * (x - y) / (c * (1 - c))) * K y - T₃ y)) =
        ∫ y in Set.Ioc a b,
          (-((1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y) - T₃ y) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
      ring
    have hi_K_neg : IntegrableOn
        (fun y ↦ -((1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y))
        (Set.Ioc a b) := hi_K.neg
    rw [h_rew, integral_sub hi_K_neg hi_T3]
    congr 1
    exact integral_neg (fun y ↦ (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y)
  rw [h_split] at h_ftc
  dsimp only[F] at h_ftc
  linarith

private lemma local_support_b_bounds {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx_gt : (1 - c) * sukosdLeftEndpoint < x)
    (hx_hi : x ≤ 300) :
    0 < x - (1 - c) * sukosdLeftEndpoint ∧ x - (1 - c) * sukosdLeftEndpoint ≤ 301 := by
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  refine ⟨sub_pos.mpr hx_gt, ?_⟩
  have h1 : (3 / 4 : ℝ) * (-1 / 10) ≤ (1 - c) * sukosdLeftEndpoint := by
    nlinarith [hc.1, hv0_neg, hv0_lo]
  linarith

private lemma integrableOn_mixKernel_local {c x b : ℝ}
    (hc : c ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    IntegrableOn (fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
      pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc 0 b) := by
  have hc_ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h1c : 0 < 1 - c := sub_pos.mpr hc_ioo.2
  refine (integrableOn_const (C := 16 * 2 * 100)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
  · rw [unpairedShapePDF_def, pairedShapePDF_def]; fun_prop
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
    have h2_nn : 0 ≤ unpairedShapePDF (y / c) := exponentialPDFReal_nonneg sukosdLambda_pos4 _
    have h3_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) :=
      gevShapePDF_nonneg sukosdSigma_pos4 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr (mul_pos hc_ioo.1 h1c)),
      abs_of_nonneg h2_nn, abs_of_nonneg h3_nn]
    have h1 : 1 / (c * (1 - c)) ≤ 16 := by
      rw [div_le_iff₀ (mul_pos hc_ioo.1 h1c)]; nlinarith [hc.1, hc.2]
    have h2 := unpairedShapePDF_le_two (y / c)
    have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
    gcongr

private lemma sukosdMixturePDFDeriv_eq_boundary_sub {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx_gt : (1 - c) * sukosdLeftEndpoint < x)
    (hx_hi : x ≤ 300) :
    let b := x - (1 - c) * sukosdLeftEndpoint
    let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
      pairedShapePDF ((x - y) / (1 - c))
    sukosdMixturePDFDeriv c x =
      (sukosdLambda * x / (c * (1 - c) ^ 2)) * pairedShapePDF (x / (1 - c)) +
      ∫ y in Set.Ioc 0 b,
        ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y := by
  intro b K
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h1c : 0 < 1 - c := sub_pos.mpr hc_ioo.2
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  obtain ⟨hb_pos, hb_le⟩ := local_support_b_bounds hc hx_gt hx_hi
  have hiK : IntegrableOn K (Set.Ioc 0 b) := integrableOn_mixKernel_local hc
  have hi1 : IntegrableOn (fun y ↦
      ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) *
        (unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)))) (Set.Ioc 0 b) := by
    refine (hiK.const_mul ((2 * c - 1) / (c * (1 - c)))).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only[K]
    field_simp [hc_ioo.1.ne', h1c.ne']
  have hi2 : IntegrableOn (fun y ↦
      (1 / (c * (1 - c))) *
        (((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
          pairedShapePDF ((x - y) / (1 - c)))) (Set.Ioc 0 b) := by
    refine (hiK.const_mul (sukosdLambda * b / c ^ 2)).mono' ?_ ?_
    · dsimp only[K, unpairedShapePDF_def, pairedShapePDF_def]; fun_prop
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hK_nn : 0 ≤ K y := mul_nonneg
        (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hc_ioo.1.le h1c.le))
          (exponentialPDFReal_nonneg sukosdLambda_pos4 _))
        (gevShapePDF_nonneg sukosdSigma_pos4 _)
      have h_eq : (1 / (c * (1 - c))) *
          (((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c))) = (sukosdLambda * y / c ^ 2) * K y := by
        dsimp only[K]; ring
      rw [h_eq, Real.norm_of_nonneg (mul_nonneg
        (div_nonneg (mul_nonneg sukosdLambda_pos4.le hy.1.le) (sq_nonneg c)) hK_nn)]
      have h1 : sukosdLambda * y / c ^ 2 ≤ sukosdLambda * b / c ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 sukosdLambda_pos4.le)
          (sq_nonneg c)
      exact mul_le_mul_of_nonneg_right h1 hK_nn
  have hi3 : IntegrableOn (fun y ↦
      (1 / (c * (1 - c))) * (unpairedShapePDF (y / c) *
        (((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))) (Set.Ioc 0 b) := by
    refine (integrableOn_const (C := 16 * 2 * (302 / (1 / 4) ^ 2) * 10 ^ 8)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · dsimp only[unpairedShapePDF_def]
      exact (measurable_const.mul
        ((by fun_prop : Measurable fun y : ℝ ↦ exponentialPDFReal sukosdLambda (y / c)).mul
          ((by fun_prop : Measurable fun y : ℝ ↦ (x - y) / (1 - c) ^ 2).mul
            (measurable_gevShapePDFDeriv''.comp (by fun_prop))))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hu_nn : 0 ≤ unpairedShapePDF (y / c) := exponentialPDFReal_nonneg sukosdLambda_pos4 _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr (mul_pos hc_ioo.1 h1c)),
        abs_of_nonneg hu_nn]
      have h1 : 1 / (c * (1 - c)) ≤ 16 := by
        rw [div_le_iff₀ (mul_pos hc_ioo.1 h1c)]; nlinarith [hc.1, hc.2]
      have h2 := unpairedShapePDF_le_two (y / c)
      have h3 : |(x - y) / (1 - c) ^ 2| ≤ 302 / (1 / 4) ^ 2 := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos h1c)]
        have h1c_v0 : (3 / 4 : ℝ) * (-1 / 10) ≤ (1 - c) * sukosdLeftEndpoint := by
          nlinarith [hc.1, hv0_neg, hv0_lo]
        have hxy : |x - y| ≤ 302 := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hb_le, hx_hi, hx_gt, h1c_v0]
        have hden : (1 / 4 : ℝ) ^ 2 ≤ (1 - c) ^ 2 := by gcongr; linarith [hc.2]
        exact div_le_div₀ (by positivity) hxy (by positivity) hden
      have h4 := gevShapePDFDeriv_abs_le_const ((x - y) / (1 - c))
      have ha1 : 0 ≤ 1 / (c * (1 - c)) := div_nonneg zero_le_one (mul_nonneg hc_ioo.1.le h1c.le)
      have ha2 : 0 ≤ |(x - y) / (1 - c) ^ 2| := abs_nonneg _
      have ha3 : 0 ≤ |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))| :=
        abs_nonneg _
      have h_assoc : (16 : ℝ) * 2 * (302 / (1 / 4) ^ 2) * 10 ^ 8 =
          16 * (2 * ((302 / (1 / 4) ^ 2) * 10 ^ 8)) := by ring
      rw [h_assoc]
      gcongr
  have hi_tail : IntegrableOn (fun y ↦
      (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y) (Set.Ioc 0 b) := by
    refine (hiK.const_mul 20000).mono' ?_ ?_
    · dsimp only[K, unpairedShapePDF_def, pairedShapePDF_def]; fun_prop
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hK_nn : 0 ≤ K y := mul_nonneg
        (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hc_ioo.1.le h1c.le))
          (exponentialPDFReal_nonneg sukosdLambda_pos4 _))
        (gevShapePDF_nonneg sukosdSigma_pos4 _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      have hc3 : 1 / (1 - c) ≤ 4 := by rw [div_le_iff₀ h1c]; linarith [hc.2]
      have hc4 : |sukosdLambda * (x - y) / (c * (1 - c))| ≤ 9996 := by
        rw [abs_div, abs_of_pos (mul_pos hc_ioo.1 h1c),
          div_le_iff₀ (mul_pos hc_ioo.1 h1c), abs_mul, abs_of_pos sukosdLambda_pos4]
        have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
        have h1c_v0 : (3 / 4 : ℝ) * (-1 / 10) ≤ (1 - c) * sukosdLeftEndpoint := by
          nlinarith [hc.1, hv0_neg, hv0_lo]
        have hxy : |x - y| ≤ 302 := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hb_le, hx_hi, hx_gt, h1c_v0]
        have hc_prod : (3 / 16 : ℝ) ≤ c * (1 - c) := by nlinarith [hc.1, hc.2]
        nlinarith [hlam, hxy, hc_prod, abs_nonneg (x - y)]
      have hsum : |1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))| ≤ 20000 :=
        (abs_add_le _ _).trans (by rw [abs_of_pos (one_div_pos.mpr h1c)]; linarith)
      gcongr
  have hibp := sukosdMixturePDFDeriv_ibp hc_ioo le_rfl hb_pos
  dsimp only at hibp
  change (∫ y in Set.Ioc 0 b,
      (1 / (c * (1 - c))) * (unpairedShapePDF (y / c) *
        (((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))) =
    ((x - 0) / (c * (1 - c) ^ 2)) * unpairedShapePDF (0 / c) *
      pairedShapePDF ((x - 0) / (1 - c)) -
    ∫ y in Set.Ioc 0 b,
      (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y at hibp
  have h0_un : unpairedShapePDF (0 / c) = sukosdLambda := by
    rw [unpairedShapePDF_eq_exp_of_nonneg (div_nonneg le_rfl hc_ioo.1.le)]; simp
  have h_bdry : ((x - 0) / (c * (1 - c) ^ 2)) * unpairedShapePDF (0 / c) *
      pairedShapePDF ((x - 0) / (1 - c)) =
      (sukosdLambda * x / (c * (1 - c) ^ 2)) * pairedShapePDF (x / (1 - c)) := by
    rw [h0_un]; simp only[sub_zero]; ring
  have h_unfold : sukosdMixturePDFDeriv c x =
      (∫ y in Set.Ioc 0 b,
        ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) *
          (unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)))) +
      (∫ y in Set.Ioc 0 b,
        (1 / (c * (1 - c))) *
          (((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c)))) +
      (∫ y in Set.Ioc 0 b,
        (1 / (c * (1 - c))) * (unpairedShapePDF (y / c) *
          (((x - y) / (1 - c) ^ 2) *
            gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))) := by
    rw [sukosdMixturePDFDeriv_def]; dsimp only[b, sukosdLeftEndpoint_def]
    simp only[← integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  have hi12 : IntegrableOn (fun y ↦
      ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) *
        (unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
      (1 / (c * (1 - c))) *
        (((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
          pairedShapePDF ((x - y) / (1 - c)))) (Set.Ioc 0 b) := hi1.add hi2
  rw [h_unfold, hibp, h_bdry, ← integral_add hi1 hi2, ← add_sub_assoc,
    add_comm (∫ y in Set.Ioc 0 b, _ + _), add_sub_assoc,
    ← integral_sub hi12 hi_tail]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
  dsimp only[K]
  field_simp [hc_ioo.1.ne', h1c.ne']
  ring

private lemma sukosdMixturePDFDeriv_local_abs_le {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx_gt : (1 - c) * sukosdLeftEndpoint < x)
    (hx_hi : x ≤ 300) :
    |sukosdMixturePDFDeriv c x| ≤
      10 ^ 6 * pairedShapePDF (x / (1 - c)) + 20000 * sukosdMixturePDF c x := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  let b : ℝ := x - (1 - c) * sukosdLeftEndpoint
  obtain ⟨hb_pos, hb_le⟩ := local_support_b_bounds hc hx_gt hx_hi
  let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
    pairedShapePDF ((x - y) / (1 - c))
  have hg_eq : sukosdMixturePDF c x = ∫ y in Set.Ioc 0 b, K y := by
    rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def];
      rw [shapeMixturePDF_eq_setIntegral_Ioo hc_ioo sukosdLambda_pos4 sukosdXi_pos4
      sukosdSigma_pos4,
      ← integral_Ioc_eq_integral_Ioo]
    rfl
  have hiK : IntegrableOn K (Set.Ioc 0 b) := integrableOn_mixKernel_local hc
  have h_pt : ∀ y ∈ Set.Ioc 0 b,
      |((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
        1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| ≤ 20000 * K y := by
    intro y hy
    have hK_nn : 0 ≤ K y := mul_nonneg
      (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hc_ioo.1.le (sub_pos.mpr hc_ioo.2).le))
        (exponentialPDFReal_nonneg sukosdLambda_pos4 _))
      (gevShapePDF_nonneg sukosdSigma_pos4 _)
    rw [abs_mul, abs_of_nonneg hK_nn]
    have hc1 : |(2 * c - 1) / (c * (1 - c))| ≤ 16 := by
      rw [abs_div, abs_of_pos (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)),
        div_le_iff₀ (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)), abs_le]
      constructor <;> nlinarith [hc.1, hc.2]
    have hc2 : |sukosdLambda * y / c ^ 2| ≤ 9984 := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg sukosdLambda_pos4.le hy.1.le) (sq_nonneg c)),
        div_le_iff₀ (sq_pos_of_pos hc_ioo.1)]
      have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
      have hc_sq : (1 / 16 : ℝ) ≤ c ^ 2 := by nlinarith [hc.1]
      nlinarith [hy.1, hy.2, hb_le, hc.1, hlam, hc_sq]
    have hc3 : 1 / (1 - c) ≤ 4 := by rw [div_le_iff₀ (sub_pos.mpr hc_ioo.2)]; linarith [hc.2]
    have hc4 : |sukosdLambda * (x - y) / (c * (1 - c))| ≤ 9996 := by
      rw [abs_div, abs_of_pos (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)),
        div_le_iff₀ (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)), abs_mul,
        abs_of_pos sukosdLambda_pos4]
      have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
      have h1c_v0 : (3 / 4 : ℝ) * (-1 / 10) ≤ (1 - c) * sukosdLeftEndpoint := by
        nlinarith [hc.1, hv0_neg, hv0_lo]
      have hxy : |x - y| ≤ 302 := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hb_le, hx_hi, hx_gt, h1c_v0]
      have hc_prod : (3 / 16 : ℝ) ≤ c * (1 - c) := by nlinarith [hc.1, hc.2]
      nlinarith [hlam, hxy, hc_prod, abs_nonneg (x - y)]
    have htot : |(2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
        1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))| ≤ 20000 := by
      calc
        |(2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
            1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))|
            ≤ |(2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 - 1 / (1 - c)| +
                |sukosdLambda * (x - y) / (c * (1 - c))| := abs_sub _ _
        _ ≤ |(2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2| +
              |1 / (1 - c)| + |sukosdLambda * (x - y) / (c * (1 - c))| := by
              gcongr; exact abs_sub _ _
        _ ≤ |(2 * c - 1) / (c * (1 - c))| + |sukosdLambda * y / c ^ 2| +
              |1 / (1 - c)| + |sukosdLambda * (x - y) / (c * (1 - c))| := by
              gcongr; exact abs_add_le _ _
        _ = |(2 * c - 1) / (c * (1 - c))| + |sukosdLambda * y / c ^ 2| +
              1 / (1 - c) + |sukosdLambda * (x - y) / (c * (1 - c))| := by
              rw [abs_of_pos (one_div_pos.mpr (sub_pos.mpr hc_ioo.2))]
        _ ≤ 20000 := by linarith
    gcongr
  have hi_comb : IntegrableOn (fun y ↦
      ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
        1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y) (Set.Ioc 0 b) := by
    refine (hiK.const_mul 20000).mono' ?_ ?_
    · dsimp only[K, unpairedShapePDF_def, pairedShapePDF_def]; fun_prop
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      rw [Real.norm_eq_abs]; exact h_pt y hy
  have hd_eq := sukosdMixturePDFDeriv_eq_boundary_sub hc hx_gt hx_hi
  dsimp only at hd_eq
  have hbnd1 : |(sukosdLambda * x / (c * (1 - c) ^ 2)) * pairedShapePDF (x / (1 - c))| ≤
      10 ^ 6 * pairedShapePDF (x / (1 - c)) := by
    rw [pairedShapePDF_def];
      have hfp_nn : 0 ≤ gevShapePDF sukosdXi sukosdSigma sukosdMu (x / (1 - c)) :=
      gevShapePDF_nonneg sukosdSigma_pos4 _
    rw [abs_mul, abs_of_nonneg hfp_nn]
    have hc1 : |sukosdLambda * x / (c * (1 - c) ^ 2)| ≤ 10 ^ 6 := by
      rw [abs_div,
        abs_of_pos (mul_pos hc_ioo.1 (sq_pos_of_pos (sub_pos.mpr hc_ioo.2))),
        div_le_iff₀ (mul_pos hc_ioo.1 (sq_pos_of_pos (sub_pos.mpr hc_ioo.2))),
        abs_mul, abs_of_pos sukosdLambda_pos4]
      have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
      have h1c_v0 : (3 / 4 : ℝ) * (-1 / 10) ≤ (1 - c) * sukosdLeftEndpoint := by
        nlinarith [hc.1, hv0_neg, hv0_lo]
      have hx_abs : |x| ≤ 300 := by rw [abs_le]; constructor <;> linarith [hx_gt, hx_hi, h1c_v0]
      have hden : (1 / 64 : ℝ) ≤ c * (1 - c) ^ 2 := by
        have hc2' : (1 / 16 : ℝ) ≤ (1 - c) ^ 2 := by nlinarith [hc.2]
        nlinarith [hc.1]
      nlinarith [hlam, hx_abs, hden, abs_nonneg x, sukosdLambda_pos4]
    gcongr
  have hbnd2 : |∫ y in Set.Ioc 0 b,
      ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
        1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| ≤
      20000 * sukosdMixturePDF c x := by
    rw [hg_eq]
    calc
      |∫ y in Set.Ioc 0 b,
          ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
            1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y|
          ≤ ∫ y in Set.Ioc 0 b,
              |((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
                1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| := by
            simp_rw[← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioc 0 b, 20000 * K y :=
            setIntegral_mono_on hi_comb.norm (hiK.const_mul 20000) measurableSet_Ioc h_pt
      _ = 20000 * ∫ y in Set.Ioc 0 b, K y := integral_const_mul _ _
  calc
    |sukosdMixturePDFDeriv c x|
        = |(sukosdLambda * x / (c * (1 - c) ^ 2)) * pairedShapePDF (x / (1 - c)) +
            ∫ y in Set.Ioc 0 b,
              ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
                1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| := by rw [hd_eq]
    _ ≤ |(sukosdLambda * x / (c * (1 - c) ^ 2)) * pairedShapePDF (x / (1 - c))| +
          |∫ y in Set.Ioc 0 b,
            ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
              1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| := abs_add_le _ _
    _ ≤ 10 ^ 6 * pairedShapePDF (x / (1 - c)) + 20000 * sukosdMixturePDF c x :=
          add_le_add hbnd1 hbnd2

private lemma sukosdMixturePDF_local_lower {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx_gt : (1 - c) * sukosdLeftEndpoint < x)
    (hx_hi : x ≤ 300) :
    Real.exp (-2500) * (1 - c) * sukosdSigma *
      (1 + sukosdXi * (((x / (1 - c)) - sukosdMu) / sukosdSigma)) ^ (1 + 1 / sukosdXi) *
      pairedShapePDF (x / (1 - c)) ≤ sukosdMixturePDF c x := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  let b : ℝ := x - (1 - c) * sukosdLeftEndpoint
  obtain ⟨hb_pos, hb_le⟩ := local_support_b_bounds hc hx_gt hx_hi
  let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
    pairedShapePDF ((x - y) / (1 - c))
  have hg_eq : sukosdMixturePDF c x = ∫ y in Set.Ioc 0 b, K y := by
    rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def];
      rw [shapeMixturePDF_eq_setIntegral_Ioo hc_ioo sukosdLambda_pos4 sukosdXi_pos4
      sukosdSigma_pos4,
      ← integral_Ioc_eq_integral_Ioo]
    rfl
  have h_pref_lo : ∀ y ∈ Set.Ioc 0 b,
      Real.exp (-2500) ≤ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) := by
    intro y hy
    rw [unpairedShapePDF_eq_exp_of_nonneg (div_nonneg hy.1.le hc_ioo.1.le)]
    have hexp_lo : Real.exp (-2500) ≤ Real.exp (-(sukosdLambda * (y / c))) := by
      refine Real.exp_le_exp.mpr ?_
      have : sukosdLambda * (y / c) ≤ 2500 := by
        rw [mul_div_assoc', div_le_iff₀ hc_ioo.1]
        have hlam : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
        have hy_le : y ≤ 301 := hy.2.trans hb_le
        calc
          sukosdLambda * y ≤ 2 * 301 := mul_le_mul hlam hy_le hy.1.le (by norm_num)
          _ ≤ 2500 * c := by linarith [hc.1]
      linarith
    have hlam_lo : 1 ≤ sukosdLambda := by norm_num[sukosdLambda_def]
    have h1c_ge : 1 ≤ 1 / (c * (1 - c)) := by
      rw [one_le_div (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))]
      nlinarith [hc.1, hc.2]
    have he_nn : 0 ≤ Real.exp (-2500) := (Real.exp_pos _).le
    calc
      Real.exp (-2500) = 1 * (1 * Real.exp (-2500)) := by ring
      _ ≤ (1 / (c * (1 - c))) * (sukosdLambda * Real.exp (-(sukosdLambda * (y / c)))) := by
        gcongr
  have hxb : (x - b) / (1 - c) = sukosdLeftEndpoint := by
    dsimp only[b]; field_simp [(sub_pos.mpr hc_ioo.2).ne']; ring
  have hw_gt0 : sukosdLeftEndpoint < x / (1 - c) :=
    (lt_div_iff₀ (sub_pos.mpr hc_ioo.2)).mpr (by nlinarith [hx_gt])
  have h_sub_v : (∫ y in Set.Ioc 0 b, pairedShapePDF ((x - y) / (1 - c))) =
      (1 - c) * ∫ v in Set.Ioc sukosdLeftEndpoint (x / (1 - c)), pairedShapePDF v := by
    rw [← intervalIntegral.integral_of_le hb_pos.le,
      ← intervalIntegral.integral_of_le hw_gt0.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ pairedShapePDF (u / (1 - c))) x (a := 0) (b := b)
    simp only[sub_zero] at hcomp
    rw [hcomp]
    have hdiv := intervalIntegral.integral_comp_div pairedShapePDF (sub_pos.mpr hc_ioo.2).ne'
      (a := x - b) (b := x)
    rw [hxb] at hdiv
    simpa[smul_eq_mul] using hdiv
  have hi_fp : IntegrableOn (fun y ↦ pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc 0 b) := by
    refine (integrableOn_const (C := 100)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · rw [pairedShapePDF_def]
      exact ((measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu).comp
        (by fun_prop)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
      rw [pairedShapePDF_def]; rw [Real.norm_of_nonneg (gevShapePDF_nonneg sukosdSigma_pos4 _)]
      exact pairedShapePDF_le_100 _
  have hiK : IntegrableOn K (Set.Ioc 0 b) := integrableOn_mixKernel_local hc
  rw [hg_eq]
  calc
    Real.exp (-2500) * (1 - c) * sukosdSigma *
        (1 + sukosdXi * (((x / (1 - c)) - sukosdMu) / sukosdSigma)) ^ (1 + 1 / sukosdXi) *
        pairedShapePDF (x / (1 - c))
        = Real.exp (-2500) *
            ((1 - c) * ∫ v in Set.Ioc sukosdLeftEndpoint (x / (1 - c)), pairedShapePDF v) := by
          rw [pairedShapePDF_integral_Ioc_leftEndpoint hw_gt0]; ring
    _ = ∫ y in Set.Ioc 0 b, Real.exp (-2500) * pairedShapePDF ((x - y) / (1 - c)) := by
          rw [← h_sub_v, integral_const_mul]
    _ ≤ ∫ y in Set.Ioc 0 b, K y := by
          refine setIntegral_mono_on (hi_fp.const_mul _) hiK measurableSet_Ioc fun y hy ↦ ?_
          dsimp only[K]
          have h3_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) :=
            gevShapePDF_nonneg sukosdSigma_pos4 _
          have hpref := h_pref_lo y hy
          gcongr

private lemma pairedShapePDF_sq_div_local_le {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx_gt : (1 - c) * sukosdLeftEndpoint < x)
    (hx_hi : x ≤ 300) :
    (10 ^ 6 * pairedShapePDF (x / (1 - c))) ^ 2 / sukosdMixturePDF c x ≤
      10 ^ 18 * Real.exp 2500 := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hg_lo_fp := sukosdMixturePDF_local_lower hc hx_gt hx_hi
  set w := x / (1 - c)
  have hw_gt : sukosdLeftEndpoint < w :=
    (lt_div_iff₀ (sub_pos.mpr hc_ioo.2)).mpr (by nlinarith [hx_gt])
  set z := 1 + sukosdXi * ((w - sukosdMu) / sukosdSigma)
  have hz_eq : z = (sukosdXi / sukosdSigma) * (w - sukosdLeftEndpoint) := by
    rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only[z]
    field_simp [sukosdXi_pos4.ne', sukosdSigma_pos4.ne']; ring
  have hz_pos : 0 < z := by
    rw [hz_eq]; exact mul_pos (div_pos sukosdXi_pos4 sukosdSigma_pos4) (sub_pos.mpr hw_gt)
  set u := z ^ (-1 / sukosdXi)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hz_pos _
  have hu_bound : u ^ (2 * sukosdXi + 2) * Real.exp (-u) ≤ 256 := by
    by_cases hu1 : u ≤ 1
    · calc
        u ^ (2 * sukosdXi + 2) * Real.exp (-u) ≤ 1 * 1 := by
          gcongr
          · exact Real.rpow_le_one hu_pos.le hu1 (by positivity [sukosdXi_pos4])
          · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)
        _ ≤ 256 := by norm_num
    · push Not at hu1
      have hpow4 : u ^ (2 * sukosdXi + 2) ≤ u ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num[sukosdXi_def])
      have hexp4 : u ^ (4 : ℝ) * Real.exp (-u) ≤ 256 := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        have hle := Real.add_one_le_exp (u / 4)
        have hcub : (u / 4) ^ 4 ≤ Real.exp u := by
          have h1 : (u / 4) ^ 4 ≤ Real.exp (u / 4) ^ 4 := by gcongr; linarith
          rw [← Real.exp_nat_mul] at h1
          exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
        have : (u / 4) ^ 4 = u ^ 4 / 256 := by ring
        linarith
      have hexp_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      calc
        u ^ (2 * sukosdXi + 2) * Real.exp (-u) ≤ u ^ (4 : ℝ) * Real.exp (-u) := by gcongr
        _ ≤ 256 := hexp4
  have hfp_def :
      pairedShapePDF w = (1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u) := by
    rw [pairedShapePDF_def, gevShapePDF_def]; dsimp only[z] at hz_pos
    simp only[hz_pos, ↓reduceIte]
    rfl
  have hdenom_pos : 0 < Real.exp (-2500) * (1 - c) * sukosdSigma * z ^ (1 + 1 / sukosdXi) *
      pairedShapePDF w :=
    mul_pos (mul_pos (mul_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hc_ioo.2)) sukosdSigma_pos4)
      (Real.rpow_pos_of_pos hz_pos _))
      (gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_pos4 sukosdSigma_pos4 hw_gt)
  calc
    (10 ^ 6 * pairedShapePDF w) ^ 2 / sukosdMixturePDF c x
        ≤ (10 ^ 6 * pairedShapePDF w) ^ 2 /
            (Real.exp (-2500) * (1 - c) * sukosdSigma * z ^ (1 + 1 / sukosdXi) *
              pairedShapePDF w) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hg_lo_fp
    _ = (10 ^ 12 * Real.exp 2500 / ((1 - c) * sukosdSigma)) *
          (pairedShapePDF w / z ^ (1 + 1 / sukosdXi)) := by
          have hfp_ne : pairedShapePDF w ≠ 0 :=
            (gevShapePDF_pos_of_gt_leftEndpoint sukosdXi_pos4 sukosdSigma_pos4 hw_gt).ne'
          have hz_ne : z ^ (1 + 1 / sukosdXi) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
          have h1c_ne : 1 - c ≠ 0 := (sub_pos.mpr hc_ioo.2).ne'
          have hsig_ne : sukosdSigma ≠ 0 := sukosdSigma_pos4.ne'
          have hexp_ne : Real.exp (-2500) ≠ 0 := (Real.exp_pos _).ne'
          rw [show (2500 : ℝ) = -(-2500 : ℝ) by norm_num, Real.exp_neg]
          field_simp [hfp_ne, hz_ne, h1c_ne, hsig_ne, hexp_ne]
    _ = (10 ^ 12 * Real.exp 2500 / ((1 - c) * sukosdSigma ^ 2)) *
          (u ^ (2 * sukosdXi + 2) * Real.exp (-u)) := by
          rw [hfp_def]
          have hz_u : z ^ (-1 - 1 / sukosdXi) / z ^ (1 + 1 / sukosdXi) =
              u ^ (2 * sukosdXi + 2) := by
            rw [← Real.rpow_sub hz_pos]
            dsimp only[u]
            rw [← Real.rpow_mul hz_pos.le]
            congr 1
            have hξ_ne : sukosdXi ≠ 0 := sukosdXi_pos4.ne'
            field_simp [hξ_ne]
            ring
          have h_alg : ((1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)) /
              z ^ (1 + 1 / sukosdXi) =
              (1 / sukosdSigma) * (z ^ (-1 - 1 / sukosdXi) / z ^ (1 + 1 / sukosdXi)) *
                Real.exp (-u) := by ring
          rw [h_alg, hz_u]
          have h1c_ne : 1 - c ≠ 0 := (sub_pos.mpr hc_ioo.2).ne'
          have hsig_ne : sukosdSigma ≠ 0 := sukosdSigma_pos4.ne'
          field_simp [h1c_ne, hsig_ne]
    _ ≤ 10 ^ 18 * Real.exp 2500 := by
          have he2500_nn : 0 ≤ Real.exp 2500 := (Real.exp_pos _).le
          have h1c_nn : 0 ≤ 1 - c := (sub_pos.mpr hc_ioo.2).le
          have h1c_ge : (1 / 4 : ℝ) ≤ 1 - c := by linarith [hc.2]
          have hpref_le : 10 ^ 12 * Real.exp 2500 / ((1 - c) * sukosdSigma ^ 2) ≤
              2 * 10 ^ 15 * Real.exp 2500 := by
            rw [div_le_iff₀ (mul_pos (sub_pos.mpr hc_ioo.2) (sq_pos_of_pos sukosdSigma_pos4))]
            have hsig2 : (49 / 1000 : ℝ) ≤ sukosdSigma := by norm_num[sukosdSigma_def]
            have hprod_ge : (1 / 4 : ℝ) * (49 / 1000) ^ 2 ≤ (1 - c) * sukosdSigma ^ 2 := by
              gcongr
            calc
              (10 : ℝ) ^ 12 * Real.exp 2500
                  ≤ (2 * 10 ^ 15 * ((1 / 4 : ℝ) * (49 / 1000) ^ 2)) * Real.exp 2500 := by
                    gcongr; norm_num
              _ = (2 * 10 ^ 15 * Real.exp 2500) * ((1 / 4 : ℝ) * (49 / 1000) ^ 2) := by ring
              _ ≤ (2 * 10 ^ 15 * Real.exp 2500) * ((1 - c) * sukosdSigma ^ 2) := by gcongr
          have h1_nn : 0 ≤ 10 ^ 12 * Real.exp 2500 / ((1 - c) * sukosdSigma ^ 2) :=
            div_nonneg (mul_nonneg (by positivity) he2500_nn) (mul_nonneg h1c_nn (sq_nonneg _))
          have h2_nn : 0 ≤ u ^ (2 * sukosdXi + 2) * Real.exp (-u) :=
            mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.exp_pos _).le
          calc
            (10 ^ 12 * Real.exp 2500 / ((1 - c) * sukosdSigma ^ 2)) *
                (u ^ (2 * sukosdXi + 2) * Real.exp (-u))
                ≤ (2 * 10 ^ 15 * Real.exp 2500) * 256 := by gcongr
            _ = (512 * 10 ^ 15) * Real.exp 2500 := by ring
            _ ≤ 10 ^ 18 * Real.exp 2500 := by nlinarith [he2500_nn]

/-- Uniform ratio bound $(\partial_p g(x, c))^2 / g(x, c) \le 10^{19} e^{2500}$ for
$c \in [1/4, 3/4]$ and $x \le 300$. -/
theorem sukosdMixturePDF_local_ratio_le {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx_hi : x ≤ 300) :
    sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x ≤ 10 ^ 19 * Real.exp 2500 := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  by_cases hx_gt : (1 - c) * sukosdLeftEndpoint < x
  · have hg_pos : 0 < sukosdMixturePDF c x := sukosdMixturePDF_pos_of_gt hc_ioo hx_gt
    have hd_abs := sukosdMixturePDFDeriv_local_abs_le hc hx_gt hx_hi
    have hfp_term := pairedShapePDF_sq_div_local_le hc hx_gt hx_hi
    have hg_hi : sukosdMixturePDF c x ≤ 301 * 16 * 2 * 100 := by
      let b : ℝ := x - (1 - c) * sukosdLeftEndpoint
      obtain ⟨hb_pos, hb_le⟩ := local_support_b_bounds hc hx_gt hx_hi
      rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def];
        rw [shapeMixturePDF_eq_setIntegral_Ioo hc_ioo sukosdLambda_pos4 sukosdXi_pos4
        sukosdSigma_pos4, ← integral_Ioc_eq_integral_Ioo]
      have hconst : (∫ _ in Set.Ioc 0 b, (16 * 2 * 100 : ℝ)) = b * (16 * 2 * 100) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hb_pos.le, smul_eq_mul]
      have hiK : IntegrableOn (fun y ↦ (1 / (c * (1 - c))) *
          exponentialPDFReal sukosdLambda (y / c) *
          gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))) (Set.Ioc 0 b) := by
        refine (integrableOn_const (C := 16 * 2 * 100)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
        · fun_prop
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
          have h2_nn : 0 ≤ exponentialPDFReal sukosdLambda (y / c) :=
            exponentialPDFReal_nonneg sukosdLambda_pos4 _
          have h3_nn : 0 ≤ gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)) :=
            gevShapePDF_nonneg sukosdSigma_pos4 _
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_pos (one_div_pos.mpr (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))),
            abs_of_nonneg h2_nn, abs_of_nonneg h3_nn]
          have h1 : 1 / (c * (1 - c)) ≤ 16 := by
            rw [div_le_iff₀ (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))]; nlinarith [hc.1, hc.2]
          have h2 : exponentialPDFReal sukosdLambda (y / c) ≤ 2 :=
            unpairedShapePDF_le_two (y / c)
          have h3 : gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)) ≤ 100 :=
            pairedShapePDF_le_100 ((x - y) / (1 - c))
          gcongr
      calc
        ∫ y in Set.Ioc 0 b, (1 / (c * (1 - c))) *
            exponentialPDFReal sukosdLambda (y / c) *
            gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))
            ≤ ∫ _ in Set.Ioc 0 b, (16 * 2 * 100 : ℝ) :=
              setIntegral_mono_on hiK (integrableOn_const (C := 16 * 2 * 100)
                (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ioc fun y _ ↦ by
                  have h2_nn : 0 ≤ exponentialPDFReal sukosdLambda (y / c) :=
                    exponentialPDFReal_nonneg sukosdLambda_pos4 _
                  have h3_nn :
                      0 ≤ gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)) :=
                    gevShapePDF_nonneg sukosdSigma_pos4 _
                  have h1 : 1 / (c * (1 - c)) ≤ 16 := by
                    rw [div_le_iff₀ (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))]
                    nlinarith [hc.1, hc.2]
                  have h2 : exponentialPDFReal sukosdLambda (y / c) ≤ 2 :=
                    unpairedShapePDF_le_two (y / c)
                  have h3 : gevShapePDF sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)) ≤ 100 :=
                    pairedShapePDF_le_100 ((x - y) / (1 - c))
                  gcongr
        _ = b * (16 * 2 * 100) := hconst
        _ ≤ 301 * 16 * 2 * 100 := by nlinarith
    have hsq_d : sukosdMixturePDFDeriv c x ^ 2 ≤
        2 * (10 ^ 6 * pairedShapePDF (x / (1 - c))) ^ 2 +
          2 * (20000 * sukosdMixturePDF c x) ^ 2 := by
      rw [← sq_abs (sukosdMixturePDFDeriv c x)]
      calc
        |sukosdMixturePDFDeriv c x| ^ 2
            ≤ (10 ^ 6 * pairedShapePDF (x / (1 - c)) + 20000 * sukosdMixturePDF c x) ^ 2 := by
              gcongr
        _ ≤ 2 * (10 ^ 6 * pairedShapePDF (x / (1 - c))) ^ 2 +
              2 * (20000 * sukosdMixturePDF c x) ^ 2 := by
              nlinarith [sq_nonneg (10 ^ 6 * pairedShapePDF (x / (1 - c)) -
                20000 * sukosdMixturePDF c x)]
    have he2500_ge1 : (1 : ℝ) ≤ Real.exp 2500 := Real.one_le_exp (by norm_num)
    calc
      sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x
          ≤ (2 * (10 ^ 6 * pairedShapePDF (x / (1 - c))) ^ 2 +
              2 * (20000 * sukosdMixturePDF c x) ^ 2) / sukosdMixturePDF c x := by
            gcongr
      _ = 2 * ((10 ^ 6 * pairedShapePDF (x / (1 - c))) ^ 2 / sukosdMixturePDF c x) +
            8 * 10 ^ 8 * sukosdMixturePDF c x := by
            field_simp [hg_pos.ne']
            ring
      _ ≤ 2 * (10 ^ 18 * Real.exp 2500) + 8 * 10 ^ 8 * (301 * 16 * 2 * 100) := by gcongr
      _ ≤ 2 * (10 ^ 18 * Real.exp 2500) +
            (8 * 10 ^ 8 * (301 * 16 * 2 * 100)) * Real.exp 2500 := by
            nlinarith [he2500_ge1]
      _ = (2 * 10 ^ 18 + 8 * 10 ^ 8 * (301 * 16 * 2 * 100)) * Real.exp 2500 := by ring
      _ ≤ 10 ^ 19 * Real.exp 2500 := by gcongr; norm_num
  · push Not at hx_gt
    have hg0 : sukosdMixturePDF c x = 0 := by
      rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def];
        rw [shapeMixturePDF_eq_setIntegral_Ioo hc_ioo sukosdLambda_pos4 sukosdXi_pos4
        sukosdSigma_pos4,
        Set.Ioo_eq_empty_of_le (by dsimp[sukosdLeftEndpoint_def] at hx_gt; linarith),
        setIntegral_empty]
    rw [hg0, div_zero]
    positivity

end LocalScoreRatioBounds

end Papers.arxiv_1801_03055
