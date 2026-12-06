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

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytic Left-Gap and Right-Tail Pointwise Bounds for SHAPE Fisher Information

Proves two analytic ingredients used in `FisherBound.lean` to certify $I(1/2) \le 2.15$:
- `leftGap_fisherInfo_le`: $\int_{-0.0247}^{-0.019} I_{1\mathrm{D}}(t)\,dt \le 10^{-4}$ via the
  Cauchy–Schwarz integrand upper bound on $(-247/10000, -19/1000]$;
- `tail200_pointwise_le`: the pointwise asymptotic bound
  $I_{1\mathrm{D}}(t) \le 10^{20}\,e^{-\lambda t / 4} + 39\,M_0(t)$ for all $t > 200$.

## Main declarations

- `leftGap_fisherInfo_le`: $\int_{-0.0247}^{-0.019} I_{1\mathrm{D}}(t)\,dt \le 10^{-4}$.
- `tail200_pointwise_le`: pointwise upper bound on `sukosdFisherIntegrand1D t` for $t > 200$.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2, Lemma 4 (lines 460–462 & 517).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section LeftGapAndRightTailPointwise

private lemma sukosdLambda_posB : 0 < sukosdLambda := by norm_num [sukosdLambda_def]
private lemma sukosdXi_posB : 0 < sukosdXi := by norm_num [sukosdXi_def]
private lemma sukosdSigma_posB : 0 < sukosdSigma := by norm_num [sukosdSigma_def]

private lemma pairedShapePDF_nonnegB (v : ℝ) : 0 ≤ pairedShapePDF v :=
  gevShapePDF_nonneg sukosdSigma_posB v

private lemma exp_one_le_fourB : Real.exp 1 ≤ 4 := by
  have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) h1
  calc Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
    _ ≤ 2 ^ 2 := by gcongr
    _ = 4 := by norm_num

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

/-- Upper bound `u^6 * exp(-u) ≤ 1 / 25` for `u > 22` (covering `v ≤ -19/1000`). -/
private lemma leftGap_u_exp_bound {u : ℝ} (hu : 22 < u) :
    u ^ 6 * Real.exp (-u) ≤ 1 / 25 := by
  have hu_pos : 0 < u := by linarith
  have h_ratio : u / 22 ≤ Real.exp ((u - 22) / 22) := by
    have h1 := Real.add_one_le_exp ((u - 22) / 22)
    have h2 : (u - 22) / 22 + 1 = u / 22 := by ring
    linarith
  have h_pow6 : (u / 22) ^ 6 ≤ Real.exp (u - 22) := by
    calc (u / 22) ^ 6 ≤ Real.exp ((u - 22) / 22) ^ 6 :=
          pow_le_pow_left₀ (by positivity) h_ratio 6
      _ = Real.exp (6 * ((u - 22) / 22)) := (Real.exp_nat_mul _ 6).symm
      _ ≤ Real.exp (u - 22) := Real.exp_le_exp.mpr (by linarith)
  have hexp_22 : Real.exp (-22) ≤ (100 / 271 : ℝ) ^ 22 := by
    have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he22 : (271 / 100 : ℝ) ^ 22 ≤ Real.exp 22 := by
      rw [show (22 : ℝ) = (22 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he1 22
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) he22).trans (by norm_num)
  calc u ^ 6 * Real.exp (-u)
      = 22 ^ 6 * ((u / 22) ^ 6 * Real.exp (-u)) := by ring
    _ ≤ 22 ^ 6 * (Real.exp (u - 22) * Real.exp (-u)) := by gcongr
    _ = 22 ^ 6 * Real.exp (-22) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ 22 ^ 6 * (100 / 271 : ℝ) ^ 22 := by gcongr
    _ ≤ 1 / 25 := by norm_num

private lemma leftGap_pointwise_le {t : ℝ} (ht : t ∈ Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000)) :
    sukosdFisherIntegrand1D t ≤ 3 / 100 := by
  have hv0_lt : sukosdLeftEndpoint < t := lt_trans (by
    norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]) ht.1
  have hv0_lo : -26 / 1000 ≤ sukosdLeftEndpoint := by
    norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  refine (sukosdFisherIntegrand1D_le_of_gt hv0_lt).trans ?_
  have hv_bound : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t,
      8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
        8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) ≤
      5 / 2 := by
    intro v hv
    set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
    have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
    have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := zVal_eqB v
    have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := zVal_posB hv.1
    have hz_lt : 1 + ξ * ((v - μ) / σ) < 93 / 1000 := by
      have hv_le : v ≤ -19 / 1000 := hv.2.trans ht.2
      have h1 : 1 + ξ * ((v - μ) / σ) ≤ 1 + ξ * ((-19 / 1000 - μ) / σ) := by
        have hξσ : 0 ≤ ξ / σ := div_nonneg hξ.le hσ.le
        have heq1 : 1 + ξ * ((v - μ) / σ) = 1 + (ξ / σ) * (v - μ) := by ring
        have heq2 : 1 + ξ * ((-19 / 1000 - μ) / σ) = 1 + (ξ / σ) * (-19 / 1000 - μ) := by ring
        rw [heq1, heq2]; gcongr
      have h2 : 1 + ξ * ((-19 / 1000 - μ) / σ) < 93 / 1000 := by
        norm_num [ξ, σ, μ, sukosdXi_def, sukosdSigma_def, sukosdMu_def]
      exact lt_of_le_of_lt h1 h2
    set z := 1 + ξ * ((v - μ) / σ)
    set u := z ^ (-1 / ξ)
    have hu_gt : 22 < u := by
      have hz_inv : 1000 / 93 < z⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hz_pos]
        linarith
      have h1_lt : (131 / 100 : ℝ) ≤ 1 / ξ := by norm_num [ξ, sukosdXi_def]
      have h22_pow : ((22 : ℝ) ^ (100 : ℕ)) ≤ ((1000 / 93 : ℝ) ^ (131 : ℕ)) := by norm_num
      have h22_eq : (22 : ℝ) = (((22 : ℝ) ^ (100 : ℕ)) : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have h131_eq : (1000 / 93 : ℝ) ^ (131 / 100 : ℝ) =
          (((1000 / 93 : ℝ) ^ (131 : ℕ)) : ℝ) ^ (1 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      calc (22 : ℝ) ≤ (1000 / 93 : ℝ) ^ (131 / 100 : ℝ) := by
            rw [h22_eq, h131_eq]
            exact Real.rpow_le_rpow (by positivity) h22_pow (by positivity)
        _ ≤ (1000 / 93 : ℝ) ^ (1 / ξ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1_lt
        _ < z⁻¹ ^ (1 / ξ) := Real.rpow_lt_rpow (by norm_num) hz_inv (by positivity)
        _ = u := by
            dsimp only [u]
            rw [Real.inv_rpow hz_pos.le, show (-1 / ξ : ℝ) = -(1 / ξ) by ring,
              Real.rpow_neg hz_pos.le]
    have hu_exp := leftGap_u_exp_bound hu_gt
    have hu_gt1 : 1 < u := by linarith
    have hfp_le : pairedShapePDF v ≤ 1 := by
      rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
      · have hpow_eq : z ^ (-1 - 1 / ξ) = u ^ (ξ + 1) := by
          dsimp only [u]; rw [← Real.rpow_mul hz_pos.le]
          congr 1; field_simp [hξ.ne']; ring
        rw [hpow_eq, mul_assoc]
        have hle_u6 : u ^ (ξ + 1) ≤ u ^ 6 := by
          rw [← Real.rpow_natCast u 6]
          exact Real.rpow_le_rpow_of_exponent_le hu_gt1.le (by norm_num [ξ, sukosdXi_def])
        calc (1 / σ) * (u ^ (ξ + 1) * Real.exp (-u))
            ≤ (1 / σ) * (u ^ 6 * Real.exp (-u)) := by gcongr
          _ ≤ (1 / σ) * (1 / 25) := by gcongr
          _ ≤ 1 := by norm_num [σ, sukosdSigma_def]
      · exfalso; exact h hz_pos
    have hrat_le :
        gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v ≤ 336 := by
      rw [pairedShapePDF_def, gevShapePDFDeriv_def, gevShapePDF_def]; split_ifs with h
      · have hpow : z ^ (-1 - 1 / ξ) / z ^ 2 = u ^ (3 * ξ + 1) := by
          dsimp only [u]
          rw [← Real.rpow_natCast z 2, ← Real.rpow_sub hz_pos, ← Real.rpow_mul hz_pos.le]
          congr 1; field_simp [hξ.ne']; ring
        have hexp_ne : Real.exp (-u) ≠ 0 := (Real.exp_pos _).ne'
        have hzp_ne : z ^ (-1 - 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
        have hexpr :
            (((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z))) ^ 2 /
              ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) =
            (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)) := by
          calc (((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) * ((u - (ξ + 1)) / (σ * z))) ^ 2 /
                ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u))
              = (1 / σ ^ 3) *
                  ((u - (ξ + 1)) ^ 2 * (z ^ (-1 - 1 / ξ) / z ^ 2) * Real.exp (-u)) := by
                field_simp [hσ.ne', hz_pos.ne', hexp_ne, hzp_ne]
            _ = (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u)) := by
                rw [hpow]
        rw [hexpr]
        have hsq : (u - (ξ + 1)) ^ 2 ≤ u ^ 2 := by
          have hxi2 : ξ + 1 ≤ 2 := by norm_num [ξ, sukosdXi_def]
          nlinarith [show 0 < ξ + 1 by positivity]
        have hle_u4 : u ^ (3 * ξ + 1) ≤ u ^ 4 := by
          rw [← Real.rpow_natCast u 4]
          exact Real.rpow_le_rpow_of_exponent_le hu_gt1.le (by norm_num [ξ, sukosdXi_def])
        calc (1 / σ ^ 3) * ((u - (ξ + 1)) ^ 2 * u ^ (3 * ξ + 1) * Real.exp (-u))
            ≤ (1 / σ ^ 3) * (u ^ 2 * u ^ 4 * Real.exp (-u)) := by gcongr
          _ = (1 / σ ^ 3) * (u ^ 6 * Real.exp (-u)) := by ring
          _ ≤ (1 / σ ^ 3) * (1 / 25) := by gcongr
          _ ≤ 336 := by norm_num [σ, sukosdSigma_def]
      · exfalso; exact h hz_pos
    have htv2 : (t - v) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      have h1 : 0 ≤ t - v := sub_nonneg.mpr hv.2
      have h2 : t - v ≤ 1 / 100 := by linarith [hv.1, ht.2]
      nlinarith
    have hv2 : v ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by nlinarith [hv.1, hv.2, ht.2]
    have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have hlam_sq : sukosdLambda ^ 2 ≤ 4 := by nlinarith [sukosdLambda_posB]
    have hterm1 : 8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v ≤
        8 * 4 * (1 / 100 : ℝ) ^ 2 * 1 := by
      have hfp := pairedShapePDF_nonnegB v
      have h1 : 0 ≤ 8 * sukosdLambda ^ 2 := by positivity [sukosdLambda_posB]
      gcongr
    have hterm2 :
        8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) ≤
        8 * (3 / 100 : ℝ) ^ 2 * 336 := by
      have hrat0 := (pairedShapePDF_fisher_ratio_le v).1
      gcongr
    linarith
  have h_int_le :
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
          8 * v ^ 2 *
            (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v))) ≤
      (t - sukosdLeftEndpoint) * (5 / 2) := by
    have hconst := setIntegral_const (μ := volume) (c := (5 / 2 : ℝ))
      (s := Set.Ioc sukosdLeftEndpoint t)
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv0_lt.le),
      smul_eq_mul] at hconst
    rw [← hconst]
    refine setIntegral_mono_on ?_
      (integrableOn_const (C := 5 / 2) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc hv_bound
    let C₁ : ℝ := 8 * sukosdLambda ^ 2 * (2 * |t| + |sukosdLeftEndpoint|) ^ 2
    let C₂ : ℝ := 8 * (|t| + |sukosdLeftEndpoint|) ^ 2 * 10 ^ 7
    refine ((integrable_pairedShapePDF'.const_mul C₁).integrableOn.add
      (integrableOn_const (C := C₂)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).mono' ?_ ?_
    · dsimp only [pairedShapePDF_def]
      exact (((by fun_prop : Measurable fun v : ℝ ↦ 8 * sukosdLambda ^ 2 * (t - v) ^ 2).mul
          (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add
        ((by fun_prop : Measurable fun v : ℝ ↦ 8 * v ^ 2).mul
          ((measurable_gevShapePDFDeriv''.pow_const 2).div
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      have hfp := pairedShapePDF_nonnegB v
      rw [Real.norm_of_nonneg
        (add_nonneg (by positivity [sukosdLambda_posB])
          (mul_nonneg (by positivity) (pairedShapePDF_fisher_ratio_le v).1))]
      have hv_abs : |v| ≤ |t| + |sukosdLeftEndpoint| := by
        rw [abs_le]
        constructor <;> linarith [hv.1, hv.2, neg_abs_le t, le_abs_self t,
          neg_abs_le sukosdLeftEndpoint, le_abs_self sukosdLeftEndpoint]
      have htv_abs : |t - v| ≤ 2 * |t| + |sukosdLeftEndpoint| := by
        have hsub0 : |t - v| ≤ |t| + |v| := by simpa [zero_sub, abs_neg] using abs_sub_le t 0 v
        linarith
      have hv2 : v ^ 2 ≤ (|t| + |sukosdLeftEndpoint|) ^ 2 := by rw [← sq_abs v]; gcongr
      have htv2 : (t - v) ^ 2 ≤ (2 * |t| + |sukosdLeftEndpoint|) ^ 2 := by
        rw [← sq_abs (t - v)]; gcongr
      dsimp only [C₁, C₂, Pi.add_apply]
      have h8l : 0 ≤ 8 * sukosdLambda ^ 2 := by positivity [sukosdLambda_posB]
      gcongr
      exact (pairedShapePDF_fisher_ratio_le v).2
  have hlen : t - sukosdLeftEndpoint ≤ 7 / 1000 := by linarith [ht.2]
  have hlam : sukosdLambda ≤ 3 / 2 := by norm_num [sukosdLambda_def]
  nlinarith [sukosdLambda_posB]

/-- Analytic Cauchy–Schwarz bound on the narrow left gap `(-247/10000, -19/1000]`:
$\int_{-0.0247}^{-0.019} I_{1\mathrm{D}}(t)\,dt \le 2 \cdot 10^{-4}$. -/
theorem leftGap_fisherInfo_le :
    ∫ t in Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000), sukosdFisherIntegrand1D t ≤ 2 / 10000 := by
  have hv0_lt : sukosdLeftEndpoint < -247 / 10000 := by
    norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  have hint := integrableOn_sukosdFisherIntegrand1D_Ioc hv0_lt
    (by norm_num : (-247 / 10000 : ℝ) ≤ -19 / 1000)
  have hconst := setIntegral_const (μ := volume) (c := (3 / 100 : ℝ))
    (s := Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000))
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hconst
  calc ∫ t in Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000), sukosdFisherIntegrand1D t
      ≤ ∫ _ in Set.Ioc (-247 / 10000 : ℝ) (-19 / 1000), (3 / 100 : ℝ) :=
        setIntegral_mono_on hint
          (integrableOn_const (C := 3 / 100)
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc fun _ ht ↦ leftGap_pointwise_le ht
    _ = (-19 / 1000 - (-247 / 10000 : ℝ)) * (3 / 100) := hconst
    _ ≤ 2 / 10000 := by norm_num

private noncomputable def tail200K1 : ℝ :=
  2 * sukosdLambda * (2 + |sukosdLeftEndpoint|) * 100 +
    2 * (1 + |sukosdLeftEndpoint|) * 10 ^ 8

private noncomputable def tail200GIbp (t v : ℝ) : ℝ :=
  (2 * sukosdLambda * (t - v) * pairedShapePDF v +
    2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
    Real.exp (-(sukosdLambda * (t - v)))

private lemma tail200_deriv_bound {v : ℝ} (hv1 : 1 < v) :
    -5 * pairedShapePDF v ≤ 2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ∧
      2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ≤ 0 := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have hv_gt_v0 : sukosdLeftEndpoint < v := hv0_lt_neg.trans (by linarith)
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
  have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := zVal_eqB v
  have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := zVal_posB hv_gt_v0
  set z := 1 + ξ * ((v - μ) / σ)
  set u := z ^ (-1 / ξ)
  have hz_gt1 : 1 < z := by
    rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
    have hξσ : 15 ≤ ξ / σ := by norm_num [ξ, σ, sukosdXi_def, sukosdSigma_def]
    nlinarith [hv0_lt_neg]
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hz_pos _
  have hu_lt1 : u < 1 := by
    dsimp only [u]
    rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hz_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hz_gt1 (one_div_pos.mpr hξ))
  rw [pairedShapePDF_def, gevShapePDFDeriv_def, gevShapePDF_def]; split_ifs with hpos
  · set fp0 := (1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)
    have hfp0_pos : 0 < fp0 := by positivity
    have hnum_neg : u - (ξ + 1) ≤ 0 := by linarith
    have hden_pos : 0 < σ * z := mul_pos hσ hz_pos
    have hright : 2 * v * (fp0 * ((u - (ξ + 1)) / (σ * z))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos hfp0_pos.le
          (div_nonpos_of_nonpos_of_nonneg hnum_neg hden_pos.le))
    have hz_ge : (ξ / σ) * v ≤ z := by
      rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
      nlinarith [div_pos hξ hσ, hv0_lt_neg]
    have hratio : 2 * v * ((ξ + 1) - u) / (σ * z) ≤ 5 := by
      rw [div_le_iff₀ hden_pos]
      have hξ_rat : 2 * (ξ + 1) ≤ 5 * ξ := by norm_num [ξ, sukosdXi_def]
      calc 2 * v * ((ξ + 1) - u) ≤ 2 * v * (ξ + 1) := by nlinarith
        _ = v * (2 * (ξ + 1)) := by ring
        _ ≤ v * (5 * ξ) := by gcongr
        _ = 5 * (σ * ((ξ / σ) * v)) := by field_simp [hσ.ne']
        _ ≤ 5 * (σ * z) := by gcongr
    have hleft : -5 * fp0 ≤ 2 * v * (fp0 * ((u - (ξ + 1)) / (σ * z))) := by
      have heq : 2 * v * (fp0 * ((u - (ξ + 1)) / (σ * z))) =
          -(fp0 * (2 * v * ((ξ + 1) - u) / (σ * z))) := by ring
      rw [heq]
      nlinarith
    exact ⟨hleft, hright⟩
  · exfalso; exact hpos hz_pos

private lemma pairedShapePDF_antitone_gt_one {v₁ v₂ : ℝ} (hv1 : 1 < v₁) (hv12 : v₁ ≤ v₂) :
    pairedShapePDF v₂ ≤ pairedShapePDF v₁ := by
  have hv0_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have hv0_lt : sukosdLeftEndpoint < v₁ := hv0_neg.trans (by linarith)
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
  have hz1_pos : 0 < 1 + ξ * ((v₁ - μ) / σ) := zVal_posB hv0_lt
  have hz2_pos : 0 < 1 + ξ * ((v₂ - μ) / σ) := zVal_posB (lt_of_lt_of_le hv0_lt hv12)
  set z₁ := 1 + ξ * ((v₁ - μ) / σ)
  set z₂ := 1 + ξ * ((v₂ - μ) / σ)
  have hz1_gt1 : 1 < z₁ := by
    rw [show z₁ = (ξ / σ) * (v₁ - sukosdLeftEndpoint) from zVal_eqB v₁]
    have hξσ : 15 ≤ ξ / σ := by norm_num [ξ, σ, sukosdXi_def, sukosdSigma_def]
    nlinarith
  have hz12 : z₁ ≤ z₂ := by
    rw [show z₁ = (ξ / σ) * (v₁ - sukosdLeftEndpoint) from zVal_eqB v₁,
      show z₂ = (ξ / σ) * (v₂ - sukosdLeftEndpoint) from zVal_eqB v₂]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hv12 _) (div_nonneg hξ.le hσ.le)
  set u₁ := z₁ ^ (-1 / ξ)
  set u₂ := z₂ ^ (-1 / ξ)
  have hu2_pos : 0 < u₂ := Real.rpow_pos_of_pos hz2_pos _
  have hu1_pos : 0 < u₁ := Real.rpow_pos_of_pos hz1_pos _
  have hu2_le_u1 : u₂ ≤ u₁ :=
    Real.rpow_le_rpow_of_nonpos hz1_pos hz12 (by norm_num [ξ, sukosdXi_def])
  have hu1_le_1 : u₁ ≤ 1 := by
    dsimp only [u₁]
    rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hz1_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1_gt1.le (one_div_nonneg.mpr hξ.le))
  have h_prod_le : u₂ ^ (ξ + 1) * Real.exp (-u₂) ≤ u₁ ^ (ξ + 1) * Real.exp (-u₁) := by
    have h_u_exp : u₂ * Real.exp (-u₂) ≤ u₁ * Real.exp (-u₁) := by
      have h_div : u₂ / u₁ ≤ Real.exp (-(u₁ - u₂)) := by
        have h1 : (u₁ - u₂) ≤ (u₁ - u₂) / u₁ := by
          rw [le_div_iff₀ hu1_pos]
          nlinarith
        have h2 : u₂ / u₁ = 1 - (u₁ - u₂) / u₁ := by field_simp [hu1_pos.ne']; ring
        have h3 := Real.add_one_le_exp (-(u₁ - u₂))
        linarith
      have h_mul : u₂ ≤ u₁ * Real.exp (-(u₁ - u₂)) := by
        rw [mul_comm]; exact (div_le_iff₀ hu1_pos).mp h_div
      calc u₂ * Real.exp (-u₂) ≤ (u₁ * Real.exp (-(u₁ - u₂))) * Real.exp (-u₂) := by gcongr
        _ = u₁ * (Real.exp (-(u₁ - u₂)) * Real.exp (-u₂)) := by ring
        _ = u₁ * Real.exp (-u₁) := by rw [← Real.exp_add]; congr 2; ring
    have h_xi_pow : u₂ ^ ξ ≤ u₁ ^ ξ := Real.rpow_le_rpow hu2_pos.le hu2_le_u1 hξ.le
    rw [Real.rpow_add_one hu2_pos.ne', Real.rpow_add_one hu1_pos.ne']
    have h_ue_nn : 0 ≤ u₂ * Real.exp (-u₂) := mul_nonneg hu2_pos.le (Real.exp_pos _).le
    have h_ux_nn : 0 ≤ u₁ ^ ξ := Real.rpow_nonneg hu1_pos.le _
    calc (u₂ ^ ξ * u₂) * Real.exp (-u₂) = (u₂ * Real.exp (-u₂)) * u₂ ^ ξ := by ring
      _ ≤ (u₁ * Real.exp (-u₁)) * u₁ ^ ξ := by gcongr
      _ = (u₁ ^ ξ * u₁) * Real.exp (-u₁) := by ring
  rw [pairedShapePDF_def, gevShapePDF_def]
  rw [gevShapePDF_def]
  dsimp only [z₁, z₂, ξ, σ, μ] at hz1_pos hz2_pos; simp only [hz2_pos, hz1_pos, ↓reduceIte]
  have hpow1 : z₁ ^ (-1 - 1 / ξ) = u₁ ^ (ξ + 1) := by
    dsimp only [u₁]; rw [← Real.rpow_mul hz1_pos.le]
    congr 1; field_simp [hξ.ne']; ring
  have hpow2 : z₂ ^ (-1 - 1 / ξ) = u₂ ^ (ξ + 1) := by
    dsimp only [u₂]; rw [← Real.rpow_mul hz2_pos.le]
    congr 1; field_simp [hξ.ne']; ring
  change (1 / σ) * z₂ ^ (-1 - 1 / ξ) * Real.exp (-u₂) ≤
    (1 / σ) * z₁ ^ (-1 - 1 / ξ) * Real.exp (-u₁)
  rw [hpow1, hpow2, mul_assoc, mul_assoc]
  have hsig_nn : 0 ≤ (1 / σ : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left h_prod_le hsig_nn

private lemma pairedShapePDF_sub_30_ratio_le {t v : ℝ} (ht : 200 < t)
    (hv : v ∈ Set.Ioc (t - 30) t) :
    pairedShapePDF v ≤ (7 / 4) * pairedShapePDF t := by
  have hv0_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have hv0_lt : sukosdLeftEndpoint < v := hv0_neg.trans (by linarith [hv.1, ht])
  have ht0_lt : sukosdLeftEndpoint < t := hv0_lt.trans_le hv.2
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
  have hzv_pos : 0 < 1 + ξ * ((v - μ) / σ) := zVal_posB hv0_lt
  have hzt_pos : 0 < 1 + ξ * ((t - μ) / σ) := zVal_posB ht0_lt
  set zv := 1 + ξ * ((v - μ) / σ)
  set zt := 1 + ξ * ((t - μ) / σ)
  have hzv_gt1 : 1 < zv := by
    rw [show zv = (ξ / σ) * (v - sukosdLeftEndpoint) from zVal_eqB v]
    have hξσ : 15 ≤ ξ / σ := by norm_num [ξ, σ, sukosdXi_def, sukosdSigma_def]
    nlinarith [hv.1, ht]
  have hzv_le_zt : zv ≤ zt := by
    rw [show zv = (ξ / σ) * (v - sukosdLeftEndpoint) from zVal_eqB v,
      show zt = (ξ / σ) * (t - sukosdLeftEndpoint) from zVal_eqB t]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 _) (div_nonneg hξ.le hσ.le)
  have hzt_ratio : zt / zv ≤ 6 / 5 := by
    rw [div_le_iff₀ hzv_pos]
    rw [show zv = (ξ / σ) * (v - sukosdLeftEndpoint) from zVal_eqB v,
      show zt = (ξ / σ) * (t - sukosdLeftEndpoint) from zVal_eqB t]
    have hξσ_pos : 0 < ξ / σ := div_pos hξ hσ
    have hdiff : t - sukosdLeftEndpoint ≤ (6 / 5) * (v - sukosdLeftEndpoint) := by
      linarith [hv.1, hv0_neg]
    calc (ξ / σ) * (t - sukosdLeftEndpoint)
        ≤ (ξ / σ) * ((6 / 5) * (v - sukosdLeftEndpoint)) := by gcongr
      _ = (6 / 5) * ((ξ / σ) * (v - sukosdLeftEndpoint)) := by ring
  have huv_pos : 0 < zv ^ (-1 / ξ) := Real.rpow_pos_of_pos hzv_pos _
  have hut_le_uv : zt ^ (-1 / ξ) ≤ zv ^ (-1 / ξ) :=
    Real.rpow_le_rpow_of_nonpos hzv_pos hzv_le_zt (by norm_num [ξ, sukosdXi_def])
  have hexp_ratio : Real.exp (-(zv ^ (-1 / ξ))) ≤ Real.exp (-(zt ^ (-1 / ξ))) :=
    Real.exp_le_exp.mpr (neg_le_neg hut_le_uv)
  have hpow_ratio : zv ^ (-1 - 1 / ξ) ≤ (7 / 4) * zt ^ (-1 - 1 / ξ) := by
    have h1 : (zt / zv) ^ (1 + 1 / ξ) ≤ (6 / 5 : ℝ) ^ (5 / 2 : ℝ) := by
      calc (zt / zv) ^ (1 + 1 / ξ)
          ≤ (6 / 5 : ℝ) ^ (1 + 1 / ξ) :=
            Real.rpow_le_rpow (div_nonneg hzt_pos.le hzv_pos.le) hzt_ratio (by positivity)
        _ ≤ (6 / 5 : ℝ) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [ξ, sukosdXi_def])
    have h65 : (6 / 5 : ℝ) ^ (5 / 2 : ℝ) ≤ 7 / 4 := by
      rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_mul (by norm_num), show (5 / 2 : ℝ) * 2 = (5 : ℕ) by norm_num,
        Real.rpow_natCast]
      norm_num
    have h2 : (zt / zv) ^ (1 + 1 / ξ) ≤ 7 / 4 := h1.trans h65
    have heq : (zt / zv) ^ (1 + 1 / ξ) * zt ^ (-1 - 1 / ξ) = zv ^ (-1 - 1 / ξ) := by
      rw [Real.div_rpow hzt_pos.le hzv_pos.le]
      have hzt_ne : zt ^ (1 + 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hzt_pos _).ne'
      have hzv_ne : zv ^ (1 + 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hzv_pos _).ne'
      rw [show (-1 - 1 / ξ : ℝ) = -(1 + 1 / ξ) by ring, Real.rpow_neg hzt_pos.le,
        Real.rpow_neg hzv_pos.le]
      field_simp [hzt_ne, hzv_ne]
    calc zv ^ (-1 - 1 / ξ) = (zt / zv) ^ (1 + 1 / ξ) * zt ^ (-1 - 1 / ξ) := heq.symm
      _ ≤ (7 / 4) * zt ^ (-1 - 1 / ξ) := by
          gcongr
  rw [pairedShapePDF_def, gevShapePDF_def]
  rw [gevShapePDF_def]
  dsimp only [zv, zt, ξ, σ, μ] at hzv_pos hzt_pos; simp only [hzv_pos, hzt_pos, ↓reduceIte]
  change (1 / σ) * zv ^ (-1 - 1 / ξ) * Real.exp (-(zv ^ (-1 / ξ))) ≤
    (7 / 4) * ((1 / σ) * zt ^ (-1 - 1 / ξ) * Real.exp (-(zt ^ (-1 / ξ))))
  have hsig_nn : 0 ≤ (1 / σ : ℝ) := by positivity
  have hpow_nn : 0 ≤ zt ^ (-1 - 1 / ξ) := Real.rpow_nonneg hzt_pos.le _
  have hexp_nn : 0 ≤ Real.exp (-(zv ^ (-1 / ξ))) := (Real.exp_pos _).le
  calc (1 / σ) * zv ^ (-1 - 1 / ξ) * Real.exp (-(zv ^ (-1 / ξ)))
      ≤ (1 / σ) * ((7 / 4) * zt ^ (-1 - 1 / ξ)) * Real.exp (-(zt ^ (-1 / ξ))) := by gcongr
    _ = (7 / 4) * ((1 / σ) * zt ^ (-1 - 1 / ξ) * Real.exp (-(zt ^ (-1 / ξ)))) := by ring

private lemma pairedShapePDF_half_ratio_le {t v : ℝ} (ht : 200 < t)
    (hv_lo : t / 2 < v) (hv_hi : v ≤ t) :
    pairedShapePDF v ≤ 64 * pairedShapePDF t := by
  have hv0_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have hv0_lt : sukosdLeftEndpoint < v := hv0_neg.trans (by linarith)
  have ht0_lt : sukosdLeftEndpoint < t := hv0_lt.trans_le hv_hi
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
  have hzv_pos : 0 < 1 + ξ * ((v - μ) / σ) := zVal_posB hv0_lt
  have hzt_pos : 0 < 1 + ξ * ((t - μ) / σ) := zVal_posB ht0_lt
  set zv := 1 + ξ * ((v - μ) / σ)
  set zt := 1 + ξ * ((t - μ) / σ)
  have hzt_gt1 : 1 < zt := by
    rw [show zt = (ξ / σ) * (t - sukosdLeftEndpoint) from zVal_eqB t]
    have hξσ : 15 ≤ ξ / σ := by norm_num [ξ, σ, sukosdXi_def, sukosdSigma_def]
    nlinarith
  have hzt_ratio : zt / zv ≤ 3 := by
    rw [div_le_iff₀ hzv_pos]
    rw [show zv = (ξ / σ) * (v - sukosdLeftEndpoint) from zVal_eqB v,
      show zt = (ξ / σ) * (t - sukosdLeftEndpoint) from zVal_eqB t]
    have hξσ_pos : 0 < ξ / σ := div_pos hξ hσ
    have hdiff : t - sukosdLeftEndpoint ≤ 3 * (v - sukosdLeftEndpoint) := by
      have hv0_lo : -1 ≤ sukosdLeftEndpoint := by linarith [sukosdLeftEndpoint_mem_Ioo.1]
      linarith
    calc (ξ / σ) * (t - sukosdLeftEndpoint)
        ≤ (ξ / σ) * (3 * (v - sukosdLeftEndpoint)) := by gcongr
      _ = 3 * ((ξ / σ) * (v - sukosdLeftEndpoint)) := by ring
  have hexp_v : Real.exp (-(zv ^ (-1 / ξ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hzv_pos.le _))
  have hexp_t : 1 / 4 ≤ Real.exp (-(zt ^ (-1 / ξ))) := by
    have hut : zt ^ (-1 / ξ) ≤ 1 := by
      rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hzt_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hzt_gt1.le (one_div_nonneg.mpr hξ.le))
    have he1 : Real.exp 1 ≤ 4 := exp_one_le_fourB
    have he_inv : 1 / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      exact (by norm_num : (1 / 4 : ℝ) ≤ (4 : ℝ)⁻¹).trans (inv_anti₀ (Real.exp_pos 1) he1)
    exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
  have hpow_ratio : zv ^ (-1 - 1 / ξ) ≤ 16 * zt ^ (-1 - 1 / ξ) := by
    have h1 : (zt / zv) ^ (1 + 1 / ξ) ≤ (3 : ℝ) ^ (5 / 2 : ℝ) := by
      calc (zt / zv) ^ (1 + 1 / ξ)
          ≤ (3 : ℝ) ^ (1 + 1 / ξ) :=
            Real.rpow_le_rpow (div_nonneg hzt_pos.le hzv_pos.le) hzt_ratio (by positivity)
        _ ≤ (3 : ℝ) ^ (5 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [ξ, sukosdXi_def])
    have h316 : (3 : ℝ) ^ (5 / 2 : ℝ) ≤ 16 := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 2 ≠ 0 by decide),
        ← Real.rpow_natCast ((3 : ℝ) ^ (5 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num), show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num,
        Real.rpow_natCast]
      norm_num
    have h2 : (zt / zv) ^ (1 + 1 / ξ) ≤ 16 := h1.trans h316
    have heq : (zt / zv) ^ (1 + 1 / ξ) * zt ^ (-1 - 1 / ξ) = zv ^ (-1 - 1 / ξ) := by
      rw [Real.div_rpow hzt_pos.le hzv_pos.le]
      have hzt_ne : zt ^ (1 + 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hzt_pos _).ne'
      have hzv_ne : zv ^ (1 + 1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hzv_pos _).ne'
      rw [show (-1 - 1 / ξ : ℝ) = -(1 + 1 / ξ) by ring, Real.rpow_neg hzt_pos.le,
        Real.rpow_neg hzv_pos.le]
      field_simp [hzt_ne, hzv_ne]
    calc zv ^ (-1 - 1 / ξ) = (zt / zv) ^ (1 + 1 / ξ) * zt ^ (-1 - 1 / ξ) := heq.symm
      _ ≤ 16 * zt ^ (-1 - 1 / ξ) := by gcongr
  rw [pairedShapePDF_def, gevShapePDF_def]
  rw [gevShapePDF_def]
  dsimp only [zv, zt, ξ, σ, μ] at hzv_pos hzt_pos; simp only [hzv_pos, hzt_pos, ↓reduceIte]
  change (1 / σ) * zv ^ (-1 - 1 / ξ) * Real.exp (-(zv ^ (-1 / ξ))) ≤
    64 * ((1 / σ) * zt ^ (-1 - 1 / ξ) * Real.exp (-(zt ^ (-1 / ξ))))
  have hsig_nn : 0 ≤ (1 / σ : ℝ) := by positivity
  have hpow_nn : 0 ≤ zt ^ (-1 - 1 / ξ) := Real.rpow_nonneg hzt_pos.le _
  have hexp_nn : 0 ≤ Real.exp (-(zv ^ (-1 / ξ))) := (Real.exp_pos _).le
  calc (1 / σ) * zv ^ (-1 - 1 / ξ) * Real.exp (-(zv ^ (-1 / ξ)))
      ≤ (1 / σ) * (16 * zt ^ (-1 - 1 / ξ)) * (4 * Real.exp (-(zt ^ (-1 / ξ)))) := by
        have h4 : Real.exp (-(zv ^ (-1 / ξ))) ≤ 4 * Real.exp (-(zt ^ (-1 / ξ))) := by linarith
        gcongr
    _ = 64 * ((1 / σ) * zt ^ (-1 - 1 / ξ) * Real.exp (-(zt ^ (-1 / ξ)))) := by ring

private lemma tail200_N1_abs_le {t : ℝ} (ht_gt : 200 < t) :
    |∫ v in Set.Ioc sukosdLeftEndpoint 1, tail200GIbp t v| ≤
      2 * tail200K1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)) := by
  have hv0_lt_1 : sukosdLeftEndpoint < 1 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have h_pt_n1 : ∀ v ∈ Set.Ioc sukosdLeftEndpoint 1,
      |tail200GIbp t v| ≤ tail200K1 * (t + 1) * Real.exp sukosdLambda *
        Real.exp (-(sukosdLambda * t)) := by
    intro v hv
    dsimp only [tail200GIbp]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hv_abs : |v| ≤ 1 + |sukosdLeftEndpoint| := by
      rw [abs_le]
      constructor <;> linarith [hv.1, hv.2, neg_abs_le sukosdLeftEndpoint,
        le_abs_self sukosdLeftEndpoint]
    have htv_abs : |t - v| ≤ (t + 1) * (2 + |sukosdLeftEndpoint|) := by
      rw [abs_of_nonneg (by linarith [hv.2])]
      have hv_lo : -|sukosdLeftEndpoint| ≤ v := by linarith [hv.1, neg_abs_le sukosdLeftEndpoint]
      nlinarith [abs_nonneg sukosdLeftEndpoint]
    have hexp_le : Real.exp (-(sukosdLambda * (t - v))) ≤
        Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hv.2])
    have hfp := pairedShapePDF_nonnegB v
    have hfp100 := pairedShapePDF_le_100 v
    have hdp := gevShapePDFDeriv_abs_le_const v
    have hmain : |2 * sukosdLambda * (t - v) * pairedShapePDF v +
        2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤ tail200K1 * (t + 1) := by
      calc |2 * sukosdLambda * (t - v) * pairedShapePDF v +
            2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|
          ≤ |2 * sukosdLambda * (t - v) * pairedShapePDF v| +
              |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| := abs_add_le _ _
        _ = 2 * sukosdLambda * |t - v| * pairedShapePDF v +
              2 * |v| * |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos sukosdLambda_posB,
              abs_of_nonneg hfp]
        _ ≤ 2 * sukosdLambda * ((t + 1) * (2 + |sukosdLeftEndpoint|)) * 100 +
              2 * (1 + |sukosdLeftEndpoint|) * 10 ^ 8 := by
            have h2l : 0 ≤ 2 * sukosdLambda := by positivity [sukosdLambda_posB]
            gcongr
        _ ≤ tail200K1 * (t + 1) := by
          dsimp only [tail200K1]; nlinarith [abs_nonneg sukosdLeftEndpoint]
    have hK1_nn : 0 ≤ tail200K1 * (t + 1) := by dsimp [tail200K1]; positivity [sukosdLambda_posB]
    calc |2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
          Real.exp (-(sukosdLambda * (t - v)))
        ≤ (tail200K1 * (t + 1)) * (Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t))) := by
          gcongr
      _ = tail200K1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)) := by ring
  have hconst1 := setIntegral_const (μ := volume)
    (c := tail200K1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)))
    (s := Set.Ioc sukosdLeftEndpoint 1)
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv0_lt_1.le),
    smul_eq_mul] at hconst1
  have hlen1 : 1 - sukosdLeftEndpoint ≤ 2 := by linarith [sukosdLeftEndpoint_mem_Ioo.1]
  have hmono1 := setIntegral_mono_on
    ((integrableOn_preIBP_num t).mono_set (Set.Ioc_subset_Ioc_right (by linarith))).norm
    (integrableOn_const
      (C := tail200K1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioc h_pt_n1
  rw [hconst1] at hmono1
  have h_rhs_nn :
      0 ≤ tail200K1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)) := by
    dsimp [tail200K1]; positivity [sukosdLambda_posB]
  exact (norm_integral_le_integral_norm _).trans (hmono1.trans (by nlinarith))

private lemma tail200_N2a_abs_le {t : ℝ} (ht_gt : 200 < t) :
    |∫ v in Set.Ioc 1 (t / 2), tail200GIbp t v| ≤ 13 * Real.exp (-(sukosdLambda * t / 3)) := by
  have hv0_lt_1 : sukosdLeftEndpoint < 1 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have h_pt_n2a : ∀ v ∈ Set.Ioc 1 (t / 2),
      |tail200GIbp t v| ≤ (13 * Real.exp (-(sukosdLambda * t / 3))) * pairedShapePDF v := by
    intro v hv
    dsimp only [tail200GIbp]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hfp := pairedShapePDF_nonnegB v
    have hy_ge : t / 2 ≤ t - v := by linarith [hv.2]
    have hexp_38 : Real.exp (-(3 * sukosdLambda * (t - v) / 4)) ≤
        Real.exp (-(sukosdLambda * t / 3)) :=
      Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hy_ge])
    have hexp_full : Real.exp (-(sukosdLambda * (t - v))) ≤
        Real.exp (-(sukosdLambda * t / 3)) :=
      Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hy_ge])
    have hlin_exp : 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))) ≤
        8 * Real.exp (-(sukosdLambda * t / 3)) := by
      have hy4 : 0 ≤ sukosdLambda * (t - v) / 4 :=
        div_nonneg (mul_nonneg sukosdLambda_posB.le (by linarith [hv.2])) (by norm_num)
      have hle := Real.add_one_le_exp (sukosdLambda * (t - v) / 4)
      have hprod : (sukosdLambda * (t - v) / 4) *
          Real.exp (-(sukosdLambda * (t - v) / 4)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have hsplit_e : Real.exp (-(sukosdLambda * (t - v))) =
          Real.exp (-(sukosdLambda * (t - v) / 4)) *
            Real.exp (-(3 * sukosdLambda * (t - v) / 4)) := by
        rw [← Real.exp_add]; congr 2; ring
      rw [hsplit_e]
      have h1 : 2 * sukosdLambda * (t - v) *
          (Real.exp (-(sukosdLambda * (t - v) / 4)) *
            Real.exp (-(3 * sukosdLambda * (t - v) / 4))) =
          8 * ((sukosdLambda * (t - v) / 4) * Real.exp (-(sukosdLambda * (t - v) / 4))) *
            Real.exp (-(3 * sukosdLambda * (t - v) / 4)) := by ring
      rw [h1]
      nlinarith [Real.exp_pos (-(3 * sukosdLambda * (t - v) / 4))]
    have hdp : |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤
        5 * pairedShapePDF v := by
      have hd := tail200_deriv_bound hv.1
      exact abs_le.mpr ⟨by linarith [hd.1], hd.2.trans (by positivity [pairedShapePDF_nonnegB v])⟩
    calc |2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
          Real.exp (-(sukosdLambda * (t - v)))
        ≤ (|2 * sukosdLambda * (t - v) * pairedShapePDF v| +
            |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|) *
            Real.exp (-(sukosdLambda * (t - v))) := by gcongr; exact abs_add_le _ _
      _ = (2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) * pairedShapePDF v +
            |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
            Real.exp (-(sukosdLambda * (t - v))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos sukosdLambda_posB, abs_of_nonneg (by linarith [hv.2]),
            abs_of_nonneg hfp]
          ring
      _ ≤ (8 * Real.exp (-(sukosdLambda * t / 3))) * pairedShapePDF v +
            (5 * pairedShapePDF v) * Real.exp (-(sukosdLambda * t / 3)) := by gcongr
      _ = (13 * Real.exp (-(sukosdLambda * t / 3))) * pairedShapePDF v := by ring
  have hmono2a := setIntegral_mono_on
    ((integrableOn_preIBP_num t).mono_set (Set.Ioc_subset_Ioc hv0_lt_1.le (by linarith))).norm
    (integrable_pairedShapePDF'.const_mul _).integrableOn measurableSet_Ioc h_pt_n2a
  rw [integral_const_mul] at hmono2a
  have h_int1 : (∫ v in Set.Ioc 1 (t / 2), pairedShapePDF v) ≤ 1 := by
    calc (∫ v in Set.Ioc 1 (t / 2), pairedShapePDF v) ≤ ∫ v, pairedShapePDF v :=
          setIntegral_le_integral integrable_pairedShapePDF'
            (ae_of_all _ fun v ↦ pairedShapePDF_nonnegB v)
      _ = 1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_posB sukosdSigma_posB
  exact (norm_integral_le_integral_norm _).trans
    (hmono2a.trans (by nlinarith [Real.exp_pos (-(sukosdLambda * t / 3))]))

/-- Tight sign-separated bound on `(t / 2, t]` for `t > 200`:
`|∫_{t/2}^t tail200GIbp t v dv| ≤ 5 * sukosdM0 t`. -/
private lemma tail200_N2bc_abs_le {t : ℝ} (ht_gt : 200 < t) :
    |∫ v in Set.Ioc (t / 2) t, tail200GIbp t v| ≤ 5 * sukosdM0 t := by
  have hv0_lt : sukosdLeftEndpoint < t / 2 := sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith)
  let A : ℝ → ℝ := fun v ↦ 2 * sukosdLambda * (t - v) * pairedShapePDF v *
    Real.exp (-(sukosdLambda * (t - v)))
  let B : ℝ → ℝ := fun v ↦ 2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v *
    Real.exp (-(sukosdLambda * (t - v)))
  have hA_int : IntegrableOn A (Set.Ioc (t / 2) t) := by
    refine ((integrable_pairedShapePDF'.const_mul (2 * sukosdLambda * (t / 2))).integrableOn).mono'
      ?_ ?_
    · dsimp only [A]; rw [pairedShapePDF_def]
      exact (((by fun_prop : Measurable fun v : ℝ ↦ 2 * sukosdLambda * (t - v)).mul
          (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).mul
        (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      have hfp := pairedShapePDF_nonnegB v
      have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le (sub_nonneg.mpr hv.2)))
      have hnn : 0 ≤ A v := mul_nonneg (mul_nonneg (mul_nonneg (by positivity [sukosdLambda_posB])
        (sub_nonneg.mpr hv.2)) hfp) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have htv : t - v ≤ t / 2 := by linarith [hv.1]
      dsimp only [A]
      calc 2 * sukosdLambda * (t - v) * pairedShapePDF v * Real.exp (-(sukosdLambda * (t - v)))
          ≤ 2 * sukosdLambda * (t / 2) * pairedShapePDF v * 1 := by
            have h2l : 0 ≤ 2 * sukosdLambda := by positivity [sukosdLambda_posB]
            gcongr
        _ = 2 * sukosdLambda * (t / 2) * pairedShapePDF v := by ring
  have hB_int : IntegrableOn B (Set.Ioc (t / 2) t) := by
    refine (integrableOn_const (C := 2 * t * 10 ^ 8)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact (((by fun_prop : Measurable fun v : ℝ ↦ 2 * v).mul
        measurable_gevShapePDFDeriv'').mul
        (Real.measurable_exp.comp (by fun_prop))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
      have hexp : Real.exp (-(sukosdLambda * (t - v))) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg sukosdLambda_posB.le (sub_nonneg.mpr hv.2)))
      have hdp := gevShapePDFDeriv_abs_le_const v
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith [hv.1])]
      calc 2 * v * |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
            Real.exp (-(sukosdLambda * (t - v)))
          ≤ 2 * t * 10 ^ 8 * 1 := by gcongr; exact hv.2
        _ = 2 * t * 10 ^ 8 := by ring
  have hAB_eq : (∫ v in Set.Ioc (t / 2) t, tail200GIbp t v) =
      (∫ v in Set.Ioc (t / 2) t, A v) + (∫ v in Set.Ioc (t / 2) t, B v) := by
    rw [← integral_add hA_int hB_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
    dsimp only [tail200GIbp, A, B]; ring
  have hm0_sub : IntegrableOn
      (fun v ↦ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) (Set.Ioc (t / 2) t) :=
    (integrableOn_exp_mul_pairedShapePDF' t).mono_set (Set.Ioc_subset_Ioc_left hv0_lt.le)
  have hm0_le : (∫ v in Set.Ioc (t / 2) t,
      Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤ sukosdM0 t :=
    setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
      (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonnegB v))
      (Eventually.of_forall (Set.Ioc_subset_Ioc_left hv0_lt.le))
  have hB_bounds : -5 * sukosdM0 t ≤ (∫ v in Set.Ioc (t / 2) t, B v) ∧
      (∫ v in Set.Ioc (t / 2) t, B v) ≤ 0 := by
    refine ⟨?_, ?_⟩
    · have hmono := setIntegral_mono_on (hm0_sub.const_mul (-5)) hB_int measurableSet_Ioc
        fun v hv ↦ by
          have hd := tail200_deriv_bound (v := v) (by linarith [hv.1])
          have hexp_nn : 0 ≤ Real.exp (-(sukosdLambda * (t - v))) := (Real.exp_pos _).le
          dsimp only [B]
          nlinarith
      rw [integral_const_mul] at hmono
      linarith
    · refine setIntegral_nonpos measurableSet_Ioc fun v hv ↦ ?_
      have hd := tail200_deriv_bound (v := v) (by linarith [hv.1])
      exact mul_nonpos_of_nonpos_of_nonneg hd.2 (Real.exp_pos _).le
  have hA_nonneg : 0 ≤ ∫ v in Set.Ioc (t / 2) t, A v :=
    setIntegral_nonneg measurableSet_Ioc fun v hv ↦
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity [sukosdLambda_posB])
        (sub_nonneg.mpr hv.2)) (pairedShapePDF_nonnegB v)) (Real.exp_pos _).le
  have hA_le : (∫ v in Set.Ioc (t / 2) t, A v) ≤ 5 * sukosdM0 t := by
    have hdisj : Disjoint (Set.Ioc (t / 2) (t - 30)) (Set.Ioc (t - 30) t) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have hunion : Set.Ioc (t / 2) t = Set.Ioc (t / 2) (t - 30) ∪ Set.Ioc (t - 30) t :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hA1_int := hA_int.mono_set (Set.Ioc_subset_Ioc_right (by linarith : t - 30 ≤ t))
    have hA2_int := hA_int.mono_set (Set.Ioc_subset_Ioc_left (by linarith : t / 2 ≤ t - 30))
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hA1_int hA2_int]
    have hA1_le : (∫ v in Set.Ioc (t / 2) (t - 30), A v) ≤ sukosdM0 t := by
      have hm0_lb : Real.exp (-sukosdLambda) * pairedShapePDF t ≤ sukosdM0 t := by
        have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc sukosdLeftEndpoint t :=
          Set.Ioc_subset_Ioc (by linarith) le_rfl
        have hpt : ∀ v ∈ Set.Ioc (t - 1) t,
            Real.exp (-sukosdLambda) * pairedShapePDF t ≤
              Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
          intro v hv
          have hexp : Real.exp (-sukosdLambda) ≤ Real.exp (-(sukosdLambda * (t - v))) :=
            Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hv.1])
          have hfp := pairedShapePDF_antitone_gt_one (by linarith [hv.1]) hv.2
          have hfp_nn := pairedShapePDF_nonnegB t
          have hexp_nn : 0 ≤ Real.exp (-sukosdLambda) := (Real.exp_pos _).le
          gcongr
        have hconst := setIntegral_const (μ := volume)
          (c := Real.exp (-sukosdLambda) * pairedShapePDF t) (s := Set.Ioc (t - 1) t)
        rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
          sub_sub_cancel, one_mul] at hconst
        have hmono := setIntegral_mono_on
          (integrableOn_const (C := Real.exp (-sukosdLambda) * pairedShapePDF t)
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc hpt
        have hsub_m0 : (∫ v in Set.Ioc (t - 1) t,
            Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤ sukosdM0 t :=
          setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
            (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonnegB v))
            (Eventually.of_forall hsub)
        linarith
      have h_pt_a1 : ∀ v ∈ Set.Ioc (t / 2) (t - 30),
          A v ≤ (512 * Real.exp (-14 * sukosdLambda) * pairedShapePDF t) *
            Real.exp (-(sukosdLambda / 4 * (t - v))) := by
        intro v hv
        have hy_ge : 30 ≤ t - v := by linarith [hv.2]
        have hy4 : 0 ≤ sukosdLambda * (t - v) / 4 :=
          div_nonneg (mul_nonneg sukosdLambda_posB.le (by linarith [hv.2])) (by norm_num)
        have hle := Real.add_one_le_exp (sukosdLambda * (t - v) / 4)
        have hprod : (sukosdLambda * (t - v) / 4) *
            Real.exp (-(sukosdLambda * (t - v) / 4)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith
        have hsplit : Real.exp (-(sukosdLambda * (t - v))) =
            Real.exp (-(sukosdLambda * (t - v) / 4)) *
              Real.exp (-(3 * sukosdLambda * (t - v) / 4)) := by
          rw [← Real.exp_add]; congr 2; ring
        have hexp_q : Real.exp (-(3 * sukosdLambda * (t - v) / 4)) ≤
            Real.exp (-14 * sukosdLambda) *
              Real.exp (-(sukosdLambda / 4 * (t - v))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hy_ge])
        have hlin_e : 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))) ≤
            8 * Real.exp (-14 * sukosdLambda) *
              Real.exp (-(sukosdLambda / 4 * (t - v))) := by
          rw [hsplit]
          have h1 : 2 * sukosdLambda * (t - v) *
              (Real.exp (-(sukosdLambda * (t - v) / 4)) *
                Real.exp (-(3 * sukosdLambda * (t - v) / 4))) =
              8 * ((sukosdLambda * (t - v) / 4) *
                Real.exp (-(sukosdLambda * (t - v) / 4))) *
                Real.exp (-(3 * sukosdLambda * (t - v) / 4)) := by ring
          rw [h1]
          nlinarith [Real.exp_pos (-(3 * sukosdLambda * (t - v) / 4))]
        have hv_le_t : v ≤ t := by linarith [hv.2]
        have hfp_le := pairedShapePDF_half_ratio_le ht_gt hv.1 hv_le_t
        have hfp_nn := pairedShapePDF_nonnegB v
        have hlin_nn : 0 ≤ 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))) :=
          mul_nonneg (mul_nonneg (by positivity [sukosdLambda_posB]) (sub_nonneg.mpr hv_le_t))
            (Real.exp_pos _).le
        dsimp only [A]
        calc 2 * sukosdLambda * (t - v) * pairedShapePDF v * Real.exp (-(sukosdLambda * (t - v)))
            = (2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) *
                pairedShapePDF v := by ring
          _ ≤ (8 * Real.exp (-14 * sukosdLambda) *
                Real.exp (-(sukosdLambda / 4 * (t - v)))) * (64 * pairedShapePDF t) := by gcongr
          _ = (512 * Real.exp (-14 * sukosdLambda) * pairedShapePDF t) *
                Real.exp (-(sukosdLambda / 4 * (t - v))) := by ring
      have h_int_exp4 :
          (∫ v in Set.Ioc (t / 2) (t - 30), Real.exp (-(sukosdLambda / 4 * (t - v)))) ≤
          4 / sukosdLambda := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun y ↦ Real.exp (-(sukosdLambda / 4 * y))) t (a := t / 2) (b := t - 30)
        simp only [sub_sub_cancel] at hcomp
        rw [hcomp, intervalIntegral.integral_of_le (by linarith)]
        calc ∫ y in Set.Ioc (30 : ℝ) (t - t / 2), Real.exp (-(sukosdLambda / 4 * y))
            ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(sukosdLambda / 4 * y)) :=
              setIntegral_mono_set
                (integral_Ioi_exp_neg_mul (α := sukosdLambda / 4)
                  (by positivity [sukosdLambda_posB])).1
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                (Eventually.of_forall fun _ hx ↦ lt_trans (by norm_num : (0 : ℝ) < 30) hx.1)
          _ = 4 / sukosdLambda := by
              rw [(integral_Ioi_exp_neg_mul (α := sukosdLambda / 4)
                (by positivity [sukosdLambda_posB])).2]
              simp
      have h_exp4_int : IntegrableOn
          (fun v ↦ Real.exp (-(sukosdLambda / 4 * (t - v)))) (Set.Ioc (t / 2) (t - 30)) :=
        (Real.continuous_exp.comp (by fun_prop)).integrableOn_Ioc
      have hmono := setIntegral_mono_on hA1_int (h_exp4_int.const_mul _) measurableSet_Ioc h_pt_a1
      rw [integral_const_mul] at hmono
      have h2048_le : 2048 / sukosdLambda ≤ 1410 := by
        rw [div_le_iff₀ sukosdLambda_posB]
        norm_num [sukosdLambda_def]
      have h1410_exp : 1410 * Real.exp (-14 * sukosdLambda) ≤ Real.exp (-sukosdLambda) := by
        have hsplit : Real.exp (-14 * sukosdLambda) =
            Real.exp (-13 * sukosdLambda) * Real.exp (-sukosdLambda) := by
          rw [← Real.exp_add]; congr 1; ring
        have h19 : -13 * sukosdLambda ≤ -19 := by norm_num [sukosdLambda_def]
        have hpow19 : Real.exp (-19) ≤ (4 / 9 : ℝ) ^ 19 := by
          rw [show (-19 : ℝ) = (19 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_four_ninthsB 19
        have hle_1410 : 1410 * Real.exp (-13 * sukosdLambda) ≤ 1 := by
          have hnum : 1410 * ((4 / 9 : ℝ) ^ 19) ≤ 1 := by norm_num
          nlinarith [Real.exp_le_exp.mpr h19]
        rw [hsplit]
        calc 1410 * (Real.exp (-13 * sukosdLambda) * Real.exp (-sukosdLambda))
            = (1410 * Real.exp (-13 * sukosdLambda)) * Real.exp (-sukosdLambda) := by ring
          _ ≤ 1 * Real.exp (-sukosdLambda) := by gcongr
          _ = Real.exp (-sukosdLambda) := one_mul _
      have hfp_nn := pairedShapePDF_nonnegB t
      have hcoeff_nn : 0 ≤ 512 * Real.exp (-14 * sukosdLambda) * pairedShapePDF t := by positivity
      calc ∫ v in Set.Ioc (t / 2) (t - 30), A v
          ≤ (512 * Real.exp (-14 * sukosdLambda) * pairedShapePDF t) * (4 / sukosdLambda) :=
            hmono.trans (mul_le_mul_of_nonneg_left h_int_exp4 hcoeff_nn)
        _ = (2048 / sukosdLambda) * Real.exp (-14 * sukosdLambda) * pairedShapePDF t := by
            ring
        _ ≤ 1410 * Real.exp (-14 * sukosdLambda) * pairedShapePDF t := by
            gcongr
        _ ≤ Real.exp (-sukosdLambda) * pairedShapePDF t := by
            gcongr
        _ ≤ sukosdM0 t := hm0_lb
    have hA2_le : (∫ v in Set.Ioc (t - 30) t, A v) ≤ 4 * sukosdM0 t := by
      have hm0_lower_30 : (1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda * pairedShapePDF t ≤
          sukosdM0 t := by
        have hsub : Set.Ioc (t - 30) t ⊆ Set.Ioc sukosdLeftEndpoint t :=
          Set.Ioc_subset_Ioc (by linarith) le_rfl
        have h_exp30 : (1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda =
            ∫ v in Set.Ioc (t - 30) t, Real.exp (-(sukosdLambda * (t - v))) := by
          rw [← intervalIntegral.integral_of_le (by linarith)]
          have hcomp := intervalIntegral.integral_comp_sub_left
            (fun y ↦ Real.exp (-(sukosdLambda * y))) t (a := t - 30) (b := t)
          simp only [sub_self, sub_sub_cancel] at hcomp
          rw [hcomp]
          have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 30,
              HasDerivAt (fun r ↦ -(1 / sukosdLambda) * Real.exp (-(sukosdLambda * r)))
                (Real.exp (-(sukosdLambda * y))) y := by
            intro y _
            have ha : HasDerivAt (fun r : ℝ ↦ -(sukosdLambda * r)) (-sukosdLambda) y := by
              simpa using ((hasDerivAt_id y).const_mul sukosdLambda).fun_neg
            refine (ha.exp.const_mul (-(1 / sukosdLambda))).congr_deriv ?_
            have hlam : sukosdLambda ≠ 0 := sukosdLambda_posB.ne'
            field_simp [hlam]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((Real.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 30)]
          simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
          ring
        have h_exp_int : IntegrableOn (fun v ↦ Real.exp (-(sukosdLambda * (t - v))))
            (Set.Ioc (t - 30) t) :=
          (Real.continuous_exp.comp (by fun_prop)).integrableOn_Ioc
        have hmono := setIntegral_mono_on (h_exp_int.const_mul (pairedShapePDF t))
          ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc
          fun v hv ↦ by
            have hexp_nn : 0 ≤ Real.exp (-(sukosdLambda * (t - v))) := (Real.exp_pos _).le
            have hfp := pairedShapePDF_antitone_gt_one (by linarith [hv.1]) hv.2
            calc pairedShapePDF t * Real.exp (-(sukosdLambda * (t - v)))
                = Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF t := mul_comm _ _
              _ ≤ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by gcongr
        rw [integral_const_mul, ← h_exp30] at hmono
        have hsub_m0 : (∫ v in Set.Ioc (t - 30) t,
            Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤ sukosdM0 t :=
          setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
            (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonnegB v))
            (Eventually.of_forall hsub)
        nlinarith
      have h_int_lin :
          (∫ v in Set.Ioc (t - 30) t,
            2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) ≤
          2 * (1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda := by
        rw [← intervalIntegral.integral_of_le (by linarith)]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun y ↦ 2 * sukosdLambda * y * Real.exp (-(sukosdLambda * y))) t (a := t - 30) (b := t)
        simp only [sub_self, sub_sub_cancel] at hcomp
        rw [hcomp]
        have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 30,
            HasDerivAt (fun r ↦ (-2 * r - 2 / sukosdLambda) * Real.exp (-(sukosdLambda * r)))
              (2 * sukosdLambda * y * Real.exp (-(sukosdLambda * y))) y := by
          intro y _
          have h1 : HasDerivAt (fun r : ℝ ↦ -2 * r - 2 / sukosdLambda) (-2) y := by
            simpa using ((hasDerivAt_id y).const_mul (-2 : ℝ)).sub_const (2 / sukosdLambda)
          have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(sukosdLambda * r)))
              (-sukosdLambda * Real.exp (-(sukosdLambda * y))) y := by
            have ha : HasDerivAt (fun r : ℝ ↦ -(sukosdLambda * r)) (-sukosdLambda) y := by
              simpa using ((hasDerivAt_id y).const_mul sukosdLambda).fun_neg
            exact ha.exp.congr_deriv (by ring)
          refine (h1.mul h2).congr_deriv ?_
          have hlam : sukosdLambda ≠ 0 := sukosdLambda_posB.ne'
          field_simp [hlam]; ring
        have hint_lin : IntervalIntegrable
            (fun y ↦ 2 * sukosdLambda * y * Real.exp (-(sukosdLambda * y))) volume 0 30 :=
          (by fun_prop : Continuous
              fun y : ℝ ↦ 2 * sukosdLambda * y * Real.exp (-(sukosdLambda * y))).intervalIntegrable
            0 30
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin]
        simp only [mul_zero, zero_sub, neg_zero, Real.exp_zero, mul_one]
        have hneg : (-2 * (30 : ℝ)) * Real.exp (-(sukosdLambda * 30)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
        have hlam : sukosdLambda ≠ 0 := sukosdLambda_posB.ne'
        have hrw : (-2 * (30 : ℝ) - 2 / sukosdLambda) * Real.exp (-(sukosdLambda * 30)) -
            -(2 / sukosdLambda) =
            2 * (1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda +
              (-2 * (30 : ℝ)) * Real.exp (-(sukosdLambda * 30)) := by
          rw [show sukosdLambda * (30 : ℝ) = 30 * sukosdLambda by ring]
          field_simp [hlam]; ring
        linarith
      have h_lin_int : IntegrableOn
          (fun v ↦ 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))))
          (Set.Ioc (t - 30) t) :=
        (by fun_prop : Continuous fun v : ℝ ↦
          2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))).integrableOn_Ioc
      have hmono := setIntegral_mono_on hA2_int (h_lin_int.const_mul ((7 / 4) * pairedShapePDF t))
        measurableSet_Ioc fun v hv ↦ by
          have hlin_nn : 0 ≤ 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))) :=
            mul_nonneg (mul_nonneg (by positivity [sukosdLambda_posB]) (sub_nonneg.mpr hv.2))
              (Real.exp_pos _).le
          have hrat := pairedShapePDF_sub_30_ratio_le ht_gt hv
          dsimp only [A]
          calc 2 * sukosdLambda * (t - v) * pairedShapePDF v * Real.exp (-(sukosdLambda * (t - v)))
              = pairedShapePDF v *
                  (2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) := by ring
            _ ≤ ((7 / 4) * pairedShapePDF t) *
                  (2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) := by gcongr
      rw [integral_const_mul] at hmono
      have hfp_nn := pairedShapePDF_nonnegB t
      have h_one_sub_nn : 0 ≤ 1 - Real.exp (-(30 * sukosdLambda)) := by
        have : Real.exp (-(30 * sukosdLambda)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sukosdLambda_posB])
        linarith
      have heq_scale : ((7 / 4) * pairedShapePDF t) *
          (2 * (1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda) =
          (7 / 2) * ((1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda * pairedShapePDF t) := by
        ring
      calc ∫ v in Set.Ioc (t - 30) t, A v
          ≤ ((7 / 4) * pairedShapePDF t) *
              (2 * (1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda) :=
            hmono.trans (mul_le_mul_of_nonneg_left h_int_lin (by positivity))
        _ = (7 / 2) *
              ((1 - Real.exp (-(30 * sukosdLambda))) / sukosdLambda * pairedShapePDF t) :=
            heq_scale
        _ ≤ (7 / 2) * sukosdM0 t := by gcongr
        _ ≤ 4 * sukosdM0 t := by linarith [sukosdM0_nonneg t]
    linarith
  have hm0_nn := sukosdM0_nonneg t
  rw [hAB_eq, abs_le]
  constructor <;> linarith

private lemma tail200_hm0_exp_lo {t : ℝ} (ht_gt : 200 < t) :
    (1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t)) ≤ sukosdM0 t := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc sukosdLeftEndpoint t :=
    Set.Ioc_subset_Ioc hv0_lt_neg.le (by linarith)
  have h1 :
      (∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(sukosdLambda * t)) * pairedShapePDF v) ≤
      ∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
    refine setIntegral_mono_on
      (integrable_pairedShapePDF'.const_mul _).integrableOn
      ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc fun v hv ↦ ?_
    have hfp := pairedShapePDF_nonnegB v
    have hexp : Real.exp (-(sukosdLambda * t)) ≤ Real.exp (-(sukosdLambda * (t - v))) :=
      Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB, hv.1])
    gcongr
  have h2 :
      (∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
      sukosdM0 t :=
    setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
      (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonnegB v))
      (Eventually.of_forall hsub)
  rw [integral_const_mul] at h1
  have hc01 := sukosdM0_Ioc_01_ge
  nlinarith [Real.exp_pos (-(sukosdLambda * t))]

private lemma tail200_exp_quarter_le {t : ℝ} (ht_gt : 200 < t) :
    Real.exp (-(sukosdLambda * t / 4)) ≤ 1 / 10 ^ 25 := by
  have hpow : Real.exp (-73) ≤ (4 / 9 : ℝ) ^ 73 := by
    rw [show (-73 : ℝ) = (73 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_four_ninthsB 73
  have h49_73 : (4 / 9 : ℝ) ^ 73 ≤ 1 / 10 ^ 25 := by norm_num
  have hlt : -(sukosdLambda * t / 4) ≤ -73 := by
    have hlam : 73 / 50 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
    nlinarith
  exact (Real.exp_le_exp.mpr hlt).trans (hpow.trans h49_73)

private lemma tail200_term1_le {t N₁ : ℝ} (ht_gt : 200 < t)
    (hN1_abs : |N₁| ≤ 2 * tail200K1 * (t + 1) * Real.exp sukosdLambda *
      Real.exp (-(sukosdLambda * t)))
    (hm0_exp_lo : (1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t)) ≤ sukosdM0 t) :
    102 * sukosdLambda * N₁ ^ 2 / sukosdM0 t ≤
      Real.exp (-(sukosdLambda * t / 4)) := by
  have hm0_pos : 0 < sukosdM0 t :=
    sukosdM0_pos_of_gt (sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith))
  have hN1_sq : N₁ ^ 2 ≤
      4 * (tail200K1 * Real.exp sukosdLambda) ^ 2 * (t + 1) ^ 2 *
        Real.exp (-(sukosdLambda * t)) ^ 2 := by
    rw [← sq_abs N₁]
    calc |N₁| ^ 2 ≤ (2 * tail200K1 * (t + 1) * Real.exp sukosdLambda *
          Real.exp (-(sukosdLambda * t))) ^ 2 := by gcongr
      _ = 4 * (tail200K1 * Real.exp sukosdLambda) ^ 2 * (t + 1) ^ 2 *
            Real.exp (-(sukosdLambda * t)) ^ 2 := by ring
  have hpoly_exp : (t + 1) ^ 2 * Real.exp (-(sukosdLambda * t / 4)) ≤
      256 / sukosdLambda ^ 2 := by
    have hy : 0 ≤ sukosdLambda * (t + 1) / 16 :=
      div_nonneg (mul_nonneg sukosdLambda_posB.le (by linarith)) (by norm_num)
    have hle := Real.add_one_le_exp (sukosdLambda * (t + 1) / 16)
    have hsq_exp : (sukosdLambda * (t + 1) / 16) ^ 2 ≤ Real.exp (sukosdLambda * t / 4) := by
      have h1 : (sukosdLambda * (t + 1) / 16) ^ 2 ≤
          Real.exp (sukosdLambda * (t + 1) / 16) ^ 2 := by gcongr; linarith
      rw [← Real.exp_nat_mul] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB]))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos sukosdLambda_posB)]
    have h256 : (sukosdLambda * (t + 1)) ^ 2 ≤ 256 * Real.exp (sukosdLambda * t / 4) := by
      have : (sukosdLambda * (t + 1) / 16) ^ 2 = (sukosdLambda * (t + 1)) ^ 2 / 256 := by ring
      linarith
    nlinarith [sq_nonneg (sukosdLambda * (t + 1))]
  have hexp_split4 : Real.exp (-(sukosdLambda * t)) ^ 2 =
      Real.exp (-(sukosdLambda * t / 4)) *
        (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4))) *
        Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hq_25 := tail200_exp_quarter_le ht_gt
  have hcoeff_le : (408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
      (256 / sukosdLambda ^ 2)) *
      (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4))) ≤ 1 := by
    have hv0_abs : |sukosdLeftEndpoint| ≤ 1 := by
      norm_num [sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
        sukosdMu_def]
    have hlam_lo : 1 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
    have hlam_hi : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have hK1_le : tail200K1 ≤ 10 ^ 9 := by
      dsimp only [tail200K1]
      nlinarith [abs_nonneg sukosdLeftEndpoint]
    have hexp_lam : Real.exp sukosdLambda ≤ 16 := by
      have he4 : Real.exp 1 ≤ 4 := exp_one_le_fourB
      have he2 : Real.exp 2 ≤ 16 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le he4 2).trans (by norm_num)
      exact (Real.exp_le_exp.mpr hlam_hi).trans he2
    have hK1_exp_sq : (tail200K1 * Real.exp sukosdLambda) ^ 2 ≤ 10 ^ 21 := by
      have h1 : 0 ≤ tail200K1 := by dsimp [tail200K1]; positivity [sukosdLambda_posB]
      have h2 : tail200K1 * Real.exp sukosdLambda ≤ 16 * 10 ^ 9 := by nlinarith
      nlinarith [mul_nonneg h1 (Real.exp_pos sukosdLambda).le]
    have h256 : 256 / sukosdLambda ^ 2 ≤ 256 := by
      rw [div_le_iff₀ (sq_pos_of_pos sukosdLambda_posB)]
      nlinarith
    have hpre : 408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
        (256 / sukosdLambda ^ 2) ≤ 10 ^ 35 := by
      have h1 : 0 ≤ 408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 := by
        positivity [sukosdLambda_posB]
      have h2 : 0 ≤ 256 / sukosdLambda ^ 2 := by positivity [sukosdLambda_posB]
      calc 408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
            (256 / sukosdLambda ^ 2)
          ≤ 408 * 2 * (10 ^ 21) * 10 ^ 8 * 256 := by gcongr
        _ ≤ 10 ^ 35 := by norm_num
    have hq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
    have hqq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)) :=
      mul_nonneg hq_nn hq_nn
    calc (408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
          (256 / sukosdLambda ^ 2)) *
          (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)))
        ≤ (10 ^ 35 : ℝ) * ((1 / 10 ^ 25) * (1 / 10 ^ 25)) := by gcongr
      _ ≤ 1 := by norm_num
  rw [div_le_iff₀ hm0_pos]
  calc 102 * sukosdLambda * N₁ ^ 2
      ≤ 102 * sukosdLambda * (4 * (tail200K1 * Real.exp sukosdLambda) ^ 2 * (t + 1) ^ 2 *
          Real.exp (-(sukosdLambda * t)) ^ 2) := by
        have : 0 ≤ 102 * sukosdLambda := by positivity [sukosdLambda_posB]
        gcongr
    _ = ((408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8) *
          ((t + 1) ^ 2 * Real.exp (-(sukosdLambda * t / 4)))) *
          (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4))) *
          Real.exp (-(sukosdLambda * t / 4)) *
          ((1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t))) := by
        rw [hexp_split4]; ring
    _ ≤ ((408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
          (256 / sukosdLambda ^ 2)) *
          (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)))) *
          Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
        have h1 : 0 ≤ 408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 := by
          positivity [sukosdLambda_posB]
        have hq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
        have hqq_nn :
            0 ≤ Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)) :=
          mul_nonneg hq_nn hq_nn
        have h2 : 0 ≤ (1 / 10 ^ 8 : ℝ) * Real.exp (-(sukosdLambda * t)) := by positivity
        have h256_nn : 0 ≤ 256 / sukosdLambda ^ 2 := by positivity [sukosdLambda_posB]
        have hs1 : ((408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8) *
            ((t + 1) ^ 2 * Real.exp (-(sukosdLambda * t / 4)))) *
            (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4))) *
            Real.exp (-(sukosdLambda * t / 4)) *
            ((1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t))) ≤
            ((408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
              (256 / sukosdLambda ^ 2)) *
              (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)))) *
            Real.exp (-(sukosdLambda * t / 4)) *
            ((1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t))) := by
          have hs0 : (408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8) *
              ((t + 1) ^ 2 * Real.exp (-(sukosdLambda * t / 4))) ≤
              408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
              (256 / sukosdLambda ^ 2) := by gcongr
          gcongr
        have hs2 : ((408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
              (256 / sukosdLambda ^ 2)) *
              (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)))) *
            Real.exp (-(sukosdLambda * t / 4)) *
            ((1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t))) ≤
            ((408 * sukosdLambda * (tail200K1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
              (256 / sukosdLambda ^ 2)) *
              (Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)))) *
            Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
          gcongr
        exact hs1.trans hs2
    _ ≤ 1 * Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
        have hq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
        have hm0_nn := sukosdM0_nonneg t
        gcongr
    _ = Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by ring

private lemma tail200_hm0_poly_lo {t : ℝ} (ht_gt : 200 < t) :
    (1 / 10 ^ 6) * t ^ (-3 : ℝ) ≤ sukosdM0 t := by
  have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc sukosdLeftEndpoint t :=
    Set.Ioc_subset_Ioc (sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith)).le le_rfl
  have hpt : ∀ v ∈ Set.Ioc (t - 1) t,
      (1 / 10 ^ 6) * t ^ (-3 : ℝ) ≤
        Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
    intro v hv
    set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
    have hξ : 0 < ξ := sukosdXi_posB; have hσ : 0 < σ := sukosdSigma_posB
    have hv_gt : sukosdLeftEndpoint < v := sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith [hv.1])
    have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := zVal_eqB v
    have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := zVal_posB hv_gt
    set z := 1 + ξ * ((v - μ) / σ)
    set u := z ^ (-1 / ξ)
    have hz_lo : 1 < z := by
      rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
      have hξσ : 15 ≤ ξ / σ := by norm_num [ξ, σ, sukosdXi_def, sukosdSigma_def]
      nlinarith [hv.1, sukosdLeftEndpoint_mem_Ioo.2]
    have hz_hi : z ≤ 16 * t := by
      rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
      have hξσ : ξ / σ ≤ 155 / 10 := by norm_num [ξ, σ, sukosdXi_def, sukosdSigma_def]
      have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by linarith [sukosdLeftEndpoint_mem_Ioo.1]
      nlinarith [hv.2]
    have hz_pow : (16 * t) ^ (-3 : ℝ) ≤ z ^ (-1 - 1 / ξ) := by
      calc (16 * t) ^ (-3 : ℝ) ≤ (16 * t) ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [ξ, sukosdXi_def])
        _ ≤ z ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_nonpos hz_pos hz_hi (by norm_num [ξ, sukosdXi_def])
    have hu_le : u ≤ 1 := by
      dsimp only [u]
      rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hz_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz_lo.le (one_div_nonneg.mpr hξ.le))
    have hexp_u : 1 / 4 ≤ Real.exp (-u) := by
      have he1 : Real.exp 1 ≤ 4 := exp_one_le_fourB
      have he_inv : 1 / 4 ≤ Real.exp (-1) := by
        rw [Real.exp_neg]
        exact (by norm_num : (1 / 4 : ℝ) ≤ (4 : ℝ)⁻¹).trans (inv_anti₀ (Real.exp_pos 1) he1)
      exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
    have hexp_tv : 1 / 8 ≤ Real.exp (-(sukosdLambda * (t - v))) := by
      have hlam_tv : sukosdLambda * (t - v) ≤ 3 / 2 := by
        have hlam : sukosdLambda ≤ 3 / 2 := by norm_num [sukosdLambda_def]
        nlinarith [hv.1, hv.2]
      have he1 : Real.exp 1 ≤ 4 := exp_one_le_fourB
      have he2 : Real.exp (3 / 2 : ℝ) ≤ 8 := by
        have hsq : Real.exp (3 / 2 : ℝ) ^ 2 ≤ 64 := by
          rw [sq, ← Real.exp_add, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) * (1 : ℝ) by norm_num,
            Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 3).trans (by norm_num)
        nlinarith [Real.exp_pos (3 / 2 : ℝ)]
      have he_inv : 1 / 8 ≤ Real.exp (-(3 / 2 : ℝ)) := by
        rw [Real.exp_neg]
        exact (by norm_num : (1 / 8 : ℝ) ≤ (8 : ℝ)⁻¹).trans
          (inv_anti₀ (Real.exp_pos (3 / 2 : ℝ)) he2)
      exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
    rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with h
    · have h16t : (16 * t) ^ (-3 : ℝ) = (1 / 4096) * t ^ (-3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]; norm_num
      rw [h16t] at hz_pow
      have h2_nn : 0 ≤ (1 / σ) * ((1 / 4096) * t ^ (-3 : ℝ)) * (1 / 4) :=
        mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))) (by norm_num)
      calc (1 / 10 ^ 6) * t ^ (-3 : ℝ) ≤
            (1 / 8) * ((1 / σ) * ((1 / 4096) * t ^ (-3 : ℝ)) * (1 / 4)) := by
            have : 0 ≤ t ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
            have hsig : 20 ≤ 1 / σ := by norm_num [σ, sukosdSigma_def]
            nlinarith
        _ ≤ Real.exp (-(sukosdLambda * (t - v))) *
              ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) := by gcongr
    · exfalso; exact h hz_pos
  have hconst := setIntegral_const (μ := volume) (c := (1 / 10 ^ 6) * t ^ (-3 : ℝ))
    (s := Set.Ioc (t - 1) t)
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    sub_sub_cancel, one_mul] at hconst
  calc (1 / 10 ^ 6) * t ^ (-3 : ℝ)
      = ∫ _ in Set.Ioc (t - 1) t, (1 / 10 ^ 6) * t ^ (-3 : ℝ) := hconst.symm
    _ ≤ ∫ v in Set.Ioc (t - 1) t, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v :=
          setIntegral_mono_on
            (integrableOn_const (C := (1 / 10 ^ 6) * t ^ (-3 : ℝ))
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc hpt
    _ ≤ sukosdM0 t :=
          setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
            (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonnegB v))
            (Eventually.of_forall hsub)

private lemma tail200_term2a_le {t N₂a : ℝ} (ht_gt : 200 < t)
    (hN2a_abs : |N₂a| ≤ 13 * Real.exp (-(sukosdLambda * t / 3))) :
    102 * sukosdLambda * N₂a ^ 2 / sukosdM0 t ≤
      Real.exp (-(sukosdLambda * t / 4)) := by
  have hm0_pos : 0 < sukosdM0 t :=
    sukosdM0_pos_of_gt (sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith))
  have hm0_poly := tail200_hm0_poly_lo ht_gt
  have hN2a_sq : N₂a ^ 2 ≤ 169 * Real.exp (-(2 * sukosdLambda * t / 3)) := by
    rw [← sq_abs N₂a]
    calc |N₂a| ^ 2 ≤ (13 * Real.exp (-(sukosdLambda * t / 3))) ^ 2 := by gcongr
      _ = 169 * (Real.exp (-(sukosdLambda * t / 3)) * Real.exp (-(sukosdLambda * t / 3))) := by
        ring
      _ = 169 * Real.exp (-(2 * sukosdLambda * t / 3)) := by
        rw [← Real.exp_add]; congr 2; ring
  have hpoly3 : t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 6)) ≤ 5832 / sukosdLambda ^ 3 := by
    have hy : 0 ≤ sukosdLambda * t / 18 := by positivity [sukosdLambda_posB]
    have hle := Real.add_one_le_exp (sukosdLambda * t / 18)
    have hcub : (sukosdLambda * t / 18) ^ 3 ≤ Real.exp (sukosdLambda * t / 6) := by
      have h1 : (sukosdLambda * t / 18) ^ 3 ≤ Real.exp (sukosdLambda * t / 18) ^ 3 := by
        gcongr; linarith
      rw [← Real.exp_nat_mul] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_posB]))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos sukosdLambda_posB 3)]
    have h5832 : (sukosdLambda * t) ^ 3 ≤ 5832 * Real.exp (sukosdLambda * t / 6) := by
      have : (sukosdLambda * t / 18) ^ 3 = (sukosdLambda * t) ^ 3 / 5832 := by ring
      linarith
    rw [mul_pow, mul_comm] at h5832
    simpa [Real.rpow_natCast] using h5832
  have hexp_split2 : Real.exp (-(2 * sukosdLambda * t / 3)) =
      Real.exp (-(sukosdLambda * t / 6)) * Real.exp (-(sukosdLambda * t / 4)) *
        Real.exp (-(sukosdLambda * t / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have ht_pow_cancel : t ^ (3 : ℝ) * t ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  have hq_25 := tail200_exp_quarter_le ht_gt
  have hcoeff_le : (102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)) *
      Real.exp (-(sukosdLambda * t / 4)) ≤ 1 := by
    have hlam_lo : 1 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
    have hlam_hi : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have h5832 : 5832 / sukosdLambda ^ 3 ≤ 5832 := by
      rw [div_le_iff₀ (pow_pos sukosdLambda_posB 3)]
      have : 1 ≤ sukosdLambda ^ 3 := one_le_pow₀ hlam_lo
      nlinarith
    have hpre : 102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3) ≤ 10 ^ 16 := by
      have h1 : 0 ≤ 102 * sukosdLambda * 169 * 10 ^ 6 := by positivity [sukosdLambda_posB]
      have h2 : 0 ≤ 5832 / sukosdLambda ^ 3 := by positivity [sukosdLambda_posB]
      calc 102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)
          ≤ 102 * 2 * 169 * 10 ^ 6 * 5832 := by gcongr
        _ ≤ 10 ^ 16 := by norm_num
    have hq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
    calc (102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)) *
          Real.exp (-(sukosdLambda * t / 4))
        ≤ (10 ^ 16 : ℝ) * (1 / 10 ^ 25) := by gcongr
      _ ≤ 1 := by norm_num
  rw [div_le_iff₀ hm0_pos]
  calc 102 * sukosdLambda * N₂a ^ 2
      ≤ 102 * sukosdLambda * (169 * Real.exp (-(2 * sukosdLambda * t / 3))) := by
        have : 0 ≤ 102 * sukosdLambda := by positivity [sukosdLambda_posB]
        gcongr
    _ = ((102 * sukosdLambda * 169 * 10 ^ 6) *
          (t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 6)))) *
          Real.exp (-(sukosdLambda * t / 4)) *
          ((1 / 10 ^ 6) * t ^ (-3 : ℝ)) *
          Real.exp (-(sukosdLambda * t / 4)) := by
        rw [hexp_split2]
        calc 102 * sukosdLambda * (169 * (Real.exp (-(sukosdLambda * t / 6)) *
              Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4))))
            = (102 * sukosdLambda * 169 * 10 ^ 6) *
                (t ^ (3 : ℝ) * t ^ (-3 : ℝ)) *
                Real.exp (-(sukosdLambda * t / 6)) *
                Real.exp (-(sukosdLambda * t / 4)) *
                Real.exp (-(sukosdLambda * t / 4)) * (1 / 10 ^ 6) := by
              rw [ht_pow_cancel]; ring
          _ = ((102 * sukosdLambda * 169 * 10 ^ 6) *
                (t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 6)))) *
                Real.exp (-(sukosdLambda * t / 4)) *
                ((1 / 10 ^ 6) * t ^ (-3 : ℝ)) *
                Real.exp (-(sukosdLambda * t / 4)) := by ring
    _ ≤ ((102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)) *
          Real.exp (-(sukosdLambda * t / 4))) *
          Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
        have h1_nn : 0 ≤ 102 * sukosdLambda * 169 * 10 ^ 6 := by positivity [sukosdLambda_posB]
        have hq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
        have h3_nn : 0 ≤ (1 / 10 ^ 6 : ℝ) * t ^ (-3 : ℝ) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
        have h4_nn : 0 ≤ 102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3) := by
          positivity [sukosdLambda_posB]
        have hs1 : ((102 * sukosdLambda * 169 * 10 ^ 6) *
            (t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 6)))) *
            Real.exp (-(sukosdLambda * t / 4)) * ((1 / 10 ^ 6) * t ^ (-3 : ℝ)) ≤
            ((102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)) *
            Real.exp (-(sukosdLambda * t / 4))) * sukosdM0 t := by
          gcongr
        calc ((102 * sukosdLambda * 169 * 10 ^ 6) *
              (t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 6)))) *
              Real.exp (-(sukosdLambda * t / 4)) *
              ((1 / 10 ^ 6) * t ^ (-3 : ℝ)) *
              Real.exp (-(sukosdLambda * t / 4))
            ≤ ((102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)) *
                Real.exp (-(sukosdLambda * t / 4))) * sukosdM0 t *
                Real.exp (-(sukosdLambda * t / 4)) := by gcongr
          _ = ((102 * sukosdLambda * 169 * 10 ^ 6 * (5832 / sukosdLambda ^ 3)) *
                Real.exp (-(sukosdLambda * t / 4))) *
                Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by ring
    _ ≤ 1 * Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
        have hq_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
        have hm0_nn := sukosdM0_nonneg t
        gcongr
    _ = Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by ring

/-- Pointwise asymptotic upper bound on `sukosdFisherIntegrand1D t` for $t > 200$:
$I_{1\mathrm{D}}(t) \le 10^{20}\,e^{-\lambda t / 4} + 39\,M_0(t)$. -/
theorem tail200_pointwise_le {t : ℝ} (ht : t ∈ Set.Ioi (200 : ℝ)) :
    sukosdFisherIntegrand1D t ≤
      (10 ^ 20 : ℝ) * Real.exp (-(sukosdLambda * t / 4)) + 39 * sukosdM0 t := by
  have hv0_lt_1 : sukosdLeftEndpoint < 1 := sukosdLeftEndpoint_mem_Ioo.2.trans (by norm_num)
  have ht_gt : 200 < t := ht.out
  have hm0_pos : 0 < sukosdM0 t :=
    sukosdM0_pos_of_gt (sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith))
  rw [sukosdFisherIntegrand1D_def]
  simp only [hm0_pos, ↓reduceIte]
  rw [sukosdN_eq_preIBP (sukosdLeftEndpoint_mem_Ioo.2.trans (by linarith))]
  change sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, tail200GIbp t v) ^ 2 /
      sukosdM0 t ≤ _
  set N₁ : ℝ := ∫ v in Set.Ioc sukosdLeftEndpoint 1, tail200GIbp t v
  set N₂a : ℝ := ∫ v in Set.Ioc 1 (t / 2), tail200GIbp t v
  set N₂bc : ℝ := ∫ v in Set.Ioc (t / 2) t, tail200GIbp t v
  have h_ip : ∀ a b : ℝ, sukosdLeftEndpoint ≤ a → b ≤ t →
      IntegrableOn (tail200GIbp t) (Set.Ioc a b) := fun a b ha hb ↦
    (integrableOn_preIBP_num t).mono_set (Set.Ioc_subset_Ioc ha hb)
  have h_split3 : (∫ v in Set.Ioc sukosdLeftEndpoint t, tail200GIbp t v) =
      (N₁ + N₂a) + N₂bc := by
    have hd1 : Disjoint (Set.Ioc sukosdLeftEndpoint (t / 2)) (Set.Ioc (t / 2) t) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have hd2 : Disjoint (Set.Ioc sukosdLeftEndpoint 1) (Set.Ioc 1 (t / 2)) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have u1 : Set.Ioc sukosdLeftEndpoint t =
        Set.Ioc sukosdLeftEndpoint (t / 2) ∪ Set.Ioc (t / 2) t :=
      (Set.Ioc_union_Ioc_eq_Ioc (hv0_lt_1.le.trans (by linarith)) (by linarith)).symm
    have u2 : Set.Ioc sukosdLeftEndpoint (t / 2) =
        Set.Ioc sukosdLeftEndpoint 1 ∪ Set.Ioc 1 (t / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc hv0_lt_1.le (by linarith)).symm
    rw [u1, setIntegral_union hd1 measurableSet_Ioc
        (h_ip sukosdLeftEndpoint (t / 2) le_rfl (by linarith [hv0_lt_1]))
        (h_ip (t / 2) t (by linarith [hv0_lt_1]) le_rfl),
      u2, setIntegral_union hd2 measurableSet_Ioc
        (h_ip sukosdLeftEndpoint 1 le_rfl (by linarith [hv0_lt_1]))
        (h_ip 1 (t / 2) hv0_lt_1.le (by linarith [hv0_lt_1]))]
  have h_term1 := tail200_term1_le ht_gt (tail200_N1_abs_le ht_gt) (tail200_hm0_exp_lo ht_gt)
  have h_term2a := tail200_term2a_le ht_gt (tail200_N2a_abs_le ht_gt)
  have hN2bc_abs := tail200_N2bc_abs_le ht_gt
  have h_term2bc : (51 / 50 : ℝ) * sukosdLambda * N₂bc ^ 2 / sukosdM0 t ≤ 39 * sukosdM0 t := by
    have hsq : N₂bc ^ 2 ≤ (5 * sukosdM0 t) ^ 2 := by
      rw [← sq_abs N₂bc]
      gcongr
    have hlam : sukosdLambda ≤ 3 / 2 := by norm_num [sukosdLambda_def]
    rw [div_le_iff₀ hm0_pos]
    have h1 : (51 / 50 : ℝ) * sukosdLambda * N₂bc ^ 2 ≤
        ((51 / 50 : ℝ) * (3 / 2) * 25) * sukosdM0 t * sukosdM0 t := by
      have hlam_nn : 0 ≤ sukosdLambda := sukosdLambda_posB.le
      calc (51 / 50 : ℝ) * sukosdLambda * N₂bc ^ 2
          ≤ (51 / 50 : ℝ) * (3 / 2) * (5 * sukosdM0 t) ^ 2 := by gcongr
        _ = ((51 / 50 : ℝ) * (3 / 2) * 25) * sukosdM0 t * sukosdM0 t := by ring
    nlinarith [sq_nonneg (sukosdM0 t)]
  have hsq_3 : ((N₁ + N₂a) + N₂bc) ^ 2 ≤
      102 * N₁ ^ 2 + 102 * N₂a ^ 2 + (51 / 50 : ℝ) * N₂bc ^ 2 := by
    nlinarith [sq_nonneg (10 * (N₁ + N₂a) - N₂bc / 5), sq_nonneg (N₁ - N₂a)]
  have hexp_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
  rw [h_split3]
  calc sukosdLambda * ((N₁ + N₂a) + N₂bc) ^ 2 / sukosdM0 t
      ≤ sukosdLambda * (102 * N₁ ^ 2 + 102 * N₂a ^ 2 + (51 / 50 : ℝ) * N₂bc ^ 2) / sukosdM0 t := by
        have : 0 ≤ sukosdLambda := sukosdLambda_posB.le
        gcongr
    _ = (102 * sukosdLambda * N₁ ^ 2 / sukosdM0 t) +
          (102 * sukosdLambda * N₂a ^ 2 / sukosdM0 t) +
          ((51 / 50 : ℝ) * sukosdLambda * N₂bc ^ 2 / sukosdM0 t) := by ring
    _ ≤ Real.exp (-(sukosdLambda * t / 4)) + Real.exp (-(sukosdLambda * t / 4)) +
          39 * sukosdM0 t := by
        linarith
    _ ≤ (10 ^ 20 : ℝ) * Real.exp (-(sukosdLambda * t / 4)) + 39 * sukosdM0 t := by
        nlinarith

end LeftGapAndRightTailPointwise

end Papers.arxiv_1801_03055
