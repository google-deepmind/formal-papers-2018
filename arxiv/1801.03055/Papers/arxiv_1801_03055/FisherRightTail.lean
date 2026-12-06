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

public import Papers.arxiv_1801_03055.FisherTails

/-!
# Right-Tail Bound and Global Integrability for 1D SHAPE Fisher Information

Proves the analytic upper bound $\int_{15000}^{\infty} I_{1\mathrm{D}}(t)\,dt \le 3 \cdot 10^{-3}$
on the right tail via integration by parts and establishes global integrability of
`sukosdFisherIntegrand1D` on `(sukosdLeftEndpoint, ∞)`, supporting Section 5.2 (Eq. (7), line 517)
of Greenwood and Heitsch (`arXiv:1801.03055v2`).

## Main declarations

- `integrableOn_sukosdFisherIntegrand1D_rightTail`, `rightTail_fisherInfo_le`: integrability and
  analytic bound $\int_{15000}^{\infty} I_{1\mathrm{D}}(t)\,dt \le 3 \cdot 10^{-3}$ on the right
  tail.
- `integrableOn_sukosdFisherIntegrand1D_Ioc`, `integrableOn_sukosdFisherIntegrand1D_Ioi`:
  integrability of `sukosdFisherIntegrand1D` on bounded subintervals and on
  `(sukosdLeftEndpoint, ∞)`.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 5.2 (lines 468–518):
  Eq. (7) and line 517 (`rightTail_fisherInfo_le`).

## Formalization notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1801_03055

section RightTailAndGlobalIntegrability

private lemma sukosdLambda_pos''' : 0 < sukosdLambda := by norm_num[sukosdLambda_def]
private lemma sukosdXi_pos''' : 0 < sukosdXi := by norm_num[sukosdXi_def]
private lemma sukosdSigma_pos''' : 0 < sukosdSigma := by norm_num[sukosdSigma_def]

private lemma pairedShapePDF_nonneg''' (v : ℝ) : 0 ≤ pairedShapePDF v :=
  gevShapePDF_nonneg sukosdSigma_pos''' v

private lemma exp_one_le_four' : Real.exp 1 ≤ 4 := by
  have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) h1
    simpa[inv_inv] using h3
  calc
    Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
    _ ≤ 2 ^ 2 := by gcongr
    _ = 4 := by norm_num

private lemma exp_neg_one_le_four_ninths' : Real.exp (-1) ≤ 4 / 9 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    calc
      (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp (1 / 2 : ℝ) ^ 2 := by gcongr
      _ = Real.exp 1 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) h2).trans (by norm_num)

private noncomputable def rightTailK1 : ℝ :=
  2 * sukosdLambda * (2 + |sukosdLeftEndpoint|) * 100 +
    2 * (1 + |sukosdLeftEndpoint|) * 10 ^ 8

private noncomputable def rightTailBExp : ℝ :=
  16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
    (64 / sukosdLambda ^ 2) + 4 * sukosdLambda * 81 * 10 ^ 6 * (1728 / sukosdLambda ^ 3)

private lemma rightTail_gev_deriv_bound {v : ℝ} (hv1 : 1 < v) :
    |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤ 5 * pairedShapePDF v := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv_gt_v0 : sukosdLeftEndpoint < v := by linarith
  set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
  have hξ : 0 < ξ := sukosdXi_pos'''; have hσ : 0 < σ := sukosdSigma_pos'''
  have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := by
    rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only[ξ, σ, μ]
    field_simp [sukosdXi_pos'''.ne', sukosdSigma_pos'''.ne']
    ring
  have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := by
    rw [hz_eq]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv_gt_v0)
  set z := 1 + ξ * ((v - μ) / σ)
  set u := z ^ (-1 / ξ)
  have hz_gt1 : 1 < z := by
    rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
    have hξσ : 15 ≤ ξ / σ := by norm_num[ξ, σ, sukosdXi_def, sukosdSigma_def]
    nlinarith
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hz_pos _
  have hu_lt1 : u < 1 := by
    dsimp only[u]
    rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hz_pos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hz_gt1 (one_div_pos.mpr hξ))
  rw [pairedShapePDF_def, gevShapePDFDeriv_def, gevShapePDF_def]; split_ifs with hpos
  · set fp0 := (1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)
    have hfp0_pos : 0 < fp0 := by positivity
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith : 0 < v), abs_mul, abs_of_pos hfp0_pos,
      abs_div, abs_of_pos (mul_pos hσ hz_pos)]
    have hu_sub : |u - (ξ + 1)| ≤ ξ + 1 := by
      rw [abs_sub_comm, abs_of_pos (by linarith : 0 < (ξ + 1) - u)]
      linarith
    have hz_ge : (ξ / σ) * v ≤ z := by
      rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
      nlinarith [div_pos hξ hσ, hv0_lt_neg]
    have hratio : 2 * v * |u - (ξ + 1)| / (σ * z) ≤ 5 := by
      rw [div_le_iff₀ (mul_pos hσ hz_pos)]
      have hξ_rat : 2 * (ξ + 1) ≤ 5 * ξ := by norm_num[ξ, sukosdXi_def]
      calc
        2 * v * |u - (ξ + 1)| ≤ 2 * v * (ξ + 1) := by gcongr
        _ = v * (2 * (ξ + 1)) := by ring
        _ ≤ v * (5 * ξ) := by gcongr
        _ = 5 * (σ * ((ξ / σ) * v)) := by field_simp [hσ.ne']
        _ ≤ 5 * (σ * z) := by gcongr
    calc
      2 * v * (fp0 * (|u - (ξ + 1)| / (σ * z)))
          = fp0 * (2 * v * |u - (ξ + 1)| / (σ * z)) := by ring
      _ ≤ fp0 * 5 := by gcongr
      _ = 5 * fp0 := by ring
  · exfalso; exact hpos hz_pos

private noncomputable def rightTailGIbp (t v : ℝ) : ℝ :=
  (2 * sukosdLambda * (t - v) * pairedShapePDF v +
    2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v) *
    Real.exp (-(sukosdLambda * (t - v)))

private lemma rightTail_N1_abs_le {t : ℝ} (ht_gt : 15000 < t) :
    |∫ v in Set.Ioc sukosdLeftEndpoint 1, rightTailGIbp t v| ≤
      2 * rightTailK1 * (t + 1) * Real.exp sukosdLambda *
        Real.exp (-(sukosdLambda * t)) := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lt_1 : sukosdLeftEndpoint < 1 := by linarith
  have h_pt_n1 : ∀ v ∈ Set.Ioc sukosdLeftEndpoint 1,
      |rightTailGIbp t v| ≤ rightTailK1 * (t + 1) * Real.exp sukosdLambda *
        Real.exp (-(sukosdLambda * t)) := by
    intro v hv
    dsimp only[rightTailGIbp]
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
      exact Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''', hv.2])
    have hfp := pairedShapePDF_nonneg''' v
    have hfp100 := pairedShapePDF_le_100 v
    have hdp := gevShapePDFDeriv_abs_le_const v
    have hmain : |2 * sukosdLambda * (t - v) * pairedShapePDF v +
        2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤ rightTailK1 * (t + 1) := by
      calc
        |2 * sukosdLambda * (t - v) * pairedShapePDF v +
            2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|
            ≤ |2 * sukosdLambda * (t - v) * pairedShapePDF v| +
              |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| := abs_add_le _ _
        _ = 2 * sukosdLambda * |t - v| * pairedShapePDF v +
              2 * |v| * |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos sukosdLambda_pos''',
              abs_of_nonneg hfp]
        _ ≤ 2 * sukosdLambda * ((t + 1) * (2 + |sukosdLeftEndpoint|)) * 100 +
              2 * (1 + |sukosdLeftEndpoint|) * 10 ^ 8 := by
            have h2l : 0 ≤ 2 * sukosdLambda := by positivity [sukosdLambda_pos''']
            gcongr
        _ ≤ rightTailK1 * (t + 1) := by
            dsimp only[rightTailK1]
            nlinarith [abs_nonneg sukosdLeftEndpoint]
    have hK1_nn : 0 ≤ rightTailK1 * (t + 1) := by
      dsimp[rightTailK1]; positivity [sukosdLambda_pos''']
    calc
      |2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
          Real.exp (-(sukosdLambda * (t - v)))
          ≤ (rightTailK1 * (t + 1)) *
              (Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t))) := by
            gcongr
      _ = rightTailK1 * (t + 1) * Real.exp sukosdLambda *
            Real.exp (-(sukosdLambda * t)) := by ring
  have hconst1 := setIntegral_const (μ := volume)
    (c := rightTailK1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)))
    (s := Set.Ioc sukosdLeftEndpoint 1)
  rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv0_lt_1.le),
    smul_eq_mul] at hconst1
  have hlen1 : 1 - sukosdLeftEndpoint ≤ 2 := by
    have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  have hmono1 := setIntegral_mono_on
    ((integrableOn_preIBP_num t).mono_set (Set.Ioc_subset_Ioc_right (by linarith))).norm
    (integrableOn_const
      (C := rightTailK1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioc h_pt_n1
  rw [hconst1] at hmono1
  have h_rhs_nn :
      0 ≤ rightTailK1 * (t + 1) * Real.exp sukosdLambda * Real.exp (-(sukosdLambda * t)) := by
    dsimp[rightTailK1]; positivity [sukosdLambda_pos''']
  exact (norm_integral_le_integral_norm _).trans (hmono1.trans (by nlinarith))

private lemma rightTail_N2a_abs_le {t : ℝ} (ht_gt : 15000 < t) :
    |∫ v in Set.Ioc 1 (t / 2), rightTailGIbp t v| ≤ 9 * Real.exp (-(sukosdLambda * t / 4)) := by
  have hv0_lt_1 : sukosdLeftEndpoint < 1 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have h_pt_n2a : ∀ v ∈ Set.Ioc 1 (t / 2),
      |rightTailGIbp t v| ≤ (9 * Real.exp (-(sukosdLambda * t / 4))) * pairedShapePDF v := by
    intro v hv
    dsimp only[rightTailGIbp]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hfp := pairedShapePDF_nonneg''' v
    have hy_ge : t / 2 ≤ t - v := by linarith [hv.2]
    have hexp_half : Real.exp (-(sukosdLambda * (t - v) / 2)) ≤
        Real.exp (-(sukosdLambda * t / 4)) :=
      Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''', hy_ge])
    have hexp_full : Real.exp (-(sukosdLambda * (t - v))) ≤
        Real.exp (-(sukosdLambda * t / 4)) :=
      Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''', hy_ge])
    have hlin_exp : 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))) ≤
        4 * Real.exp (-(sukosdLambda * t / 4)) := by
      have hy2 : 0 ≤ sukosdLambda * (t - v) / 2 :=
        div_nonneg (mul_nonneg sukosdLambda_pos'''.le (by linarith [hv.2])) (by norm_num)
      have hle := Real.add_one_le_exp (sukosdLambda * (t - v) / 2)
      have hprod : (sukosdLambda * (t - v) / 2) *
          Real.exp (-(sukosdLambda * (t - v) / 2)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have hsplit_e : Real.exp (-(sukosdLambda * (t - v))) =
          Real.exp (-(sukosdLambda * (t - v) / 2)) *
            Real.exp (-(sukosdLambda * (t - v) / 2)) := by
        rw [← Real.exp_add]; congr 2; ring
      rw [hsplit_e]
      have h1 : 2 * sukosdLambda * (t - v) *
          (Real.exp (-(sukosdLambda * (t - v) / 2)) *
            Real.exp (-(sukosdLambda * (t - v) / 2))) =
          4 * ((sukosdLambda * (t - v) / 2) *
            Real.exp (-(sukosdLambda * (t - v) / 2))) *
            Real.exp (-(sukosdLambda * (t - v) / 2)) := by ring
      rw [h1]
      nlinarith [Real.exp_pos (-(sukosdLambda * (t - v) / 2))]
    have hdp := rightTail_gev_deriv_bound hv.1
    calc
      |2 * sukosdLambda * (t - v) * pairedShapePDF v +
          2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
          Real.exp (-(sukosdLambda * (t - v)))
          ≤ (|2 * sukosdLambda * (t - v) * pairedShapePDF v| +
              |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|) *
            Real.exp (-(sukosdLambda * (t - v))) := by gcongr; exact abs_add_le _ _
      _ = (2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) * pairedShapePDF v +
            |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
            Real.exp (-(sukosdLambda * (t - v))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos sukosdLambda_pos''', abs_of_nonneg (by linarith [hv.2]),
            abs_of_nonneg hfp]
          ring
      _ ≤ (4 * Real.exp (-(sukosdLambda * t / 4))) * pairedShapePDF v +
            (5 * pairedShapePDF v) * Real.exp (-(sukosdLambda * t / 4)) := by gcongr
      _ = (9 * Real.exp (-(sukosdLambda * t / 4))) * pairedShapePDF v := by ring
  have hmono2a := setIntegral_mono_on
    ((integrableOn_preIBP_num t).mono_set
      (Set.Ioc_subset_Ioc hv0_lt_1.le (by linarith))).norm
    (integrable_pairedShapePDF'.const_mul _).integrableOn measurableSet_Ioc h_pt_n2a
  rw [integral_const_mul] at hmono2a
  have h_int1 : (∫ v in Set.Ioc 1 (t / 2), pairedShapePDF v) ≤ 1 := by
    calc
      (∫ v in Set.Ioc 1 (t / 2), pairedShapePDF v) ≤ ∫ v, pairedShapePDF v :=
        setIntegral_le_integral integrable_pairedShapePDF'
          (ae_of_all _ fun v ↦ pairedShapePDF_nonneg''' v)
      _ = 1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_pos''' sukosdSigma_pos'''
  exact (norm_integral_le_integral_norm _).trans
    (hmono2a.trans (by nlinarith [Real.exp_pos (-(sukosdLambda * t / 4))]))

private lemma rightTail_N2bc_abs_le {t : ℝ} (ht_gt : 15000 < t) :
    |(∫ v in Set.Ioc (t / 2) (t - 20), rightTailGIbp t v) +
      ∫ v in Set.Ioc (t - 20) t, rightTailGIbp t v| ≤ 161 * sukosdM0 t := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  let U : ℝ := (1 / sukosdSigma) *
    ((sukosdXi / sukosdSigma) * (t / 2)) ^ (-1 - 1 / sukosdXi)
  have hU_pos : 0 < U := by positivity [sukosdSigma_pos''', sukosdXi_pos''']
  have hm0_ge_U : (1 / 1024) * U ≤ sukosdM0 t := by
    have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc sukosdLeftEndpoint t :=
      Set.Ioc_subset_Ioc (by linarith) le_rfl
    have hpt : ∀ v ∈ Set.Ioc (t - 1) t,
        (1 / 1024) * U ≤ Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
      intro v hv
      set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
      have hξ : 0 < ξ := sukosdXi_pos'''; have hσ : 0 < σ := sukosdSigma_pos'''
      have hv_gt : sukosdLeftEndpoint < v := by linarith [hv.1]
      have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := by
        rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]
        field_simp [sukosdXi_pos'''.ne', sukosdSigma_pos'''.ne']
        ring
      have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := by
        rw [hz_eq]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv_gt)
      set z := 1 + ξ * ((v - μ) / σ)
      set u := z ^ (-1 / ξ)
      have hz_lo : 1 < z := by
        rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
        have hξσ : 15 ≤ ξ / σ := by norm_num[ξ, σ, sukosdXi_def, sukosdSigma_def]
        nlinarith [hv.1]
      have hz_hi : z ≤ 4 * ((ξ / σ) * (t / 2)) := by
        rw [show z = (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
        have hv0_lo : -1 ≤ sukosdLeftEndpoint := by
          have := sukosdLeftEndpoint_mem_Ioo.1; linarith
        nlinarith [div_pos hξ hσ, hv.2]
      have hz_pow : (1 / 32) * ((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ) ≤ z ^ (-1 - 1 / ξ) := by
        have h4 : (4 : ℝ) ^ (-5 / 2 : ℝ) ≤ (4 : ℝ) ^ (-1 - 1 / ξ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num[ξ, sukosdXi_def])
        have h4_val : (4 : ℝ) ^ (-5 / 2 : ℝ) = 1 / 32 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            show (2 : ℝ) * (-5 / 2) = (-5 : ℤ) by norm_num, Real.rpow_intCast]
          norm_num
        rw [h4_val] at h4
        calc
          (1 / 32) * ((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ)
              ≤ (4 : ℝ) ^ (-1 - 1 / ξ) * ((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ) := by gcongr
          _ = (4 * ((ξ / σ) * (t / 2))) ^ (-1 - 1 / ξ) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity)]
          _ ≤ z ^ (-1 - 1 / ξ) :=
              Real.rpow_le_rpow_of_nonpos hz_pos hz_hi (by norm_num[ξ, sukosdXi_def])
      have hu_le : u ≤ 1 := by
        dsimp only[u]
        rw [show (-1 / ξ : ℝ) = -(1 / ξ) by ring, Real.rpow_neg hz_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz_lo.le (one_div_nonneg.mpr hξ.le))
      have hexp_u : 1 / 4 ≤ Real.exp (-u) := by
        have he1 : Real.exp 1 ≤ 4 := exp_one_le_four'
        have he_inv : 1 / 4 ≤ Real.exp (-1) := by
          rw [Real.exp_neg]
          exact (by norm_num : (1 / 4 : ℝ) ≤ (4 : ℝ)⁻¹).trans (inv_anti₀ (Real.exp_pos 1) he1)
        exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
      have hexp_tv : 1 / 8 ≤ Real.exp (-(sukosdLambda * (t - v))) := by
        have hlam_tv : sukosdLambda * (t - v) ≤ 3 / 2 := by
          have hlam : sukosdLambda ≤ 3 / 2 := by norm_num[sukosdLambda_def]
          nlinarith [hv.1, hv.2]
        have he1 : Real.exp 1 ≤ 4 := exp_one_le_four'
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
      rw [pairedShapePDF_def, gevShapePDF_def]
      split_ifs with hpos
      · have h1_nn : 0 ≤ (1 / 8 : ℝ) := by norm_num
        have h2_nn : 0 ≤ (1 / σ) * ((1 / 32) * ((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ)) *
            (1 / 4) := by
          exact mul_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))) (by norm_num)
        calc
          (1 / 1024) * U ≤ (1 / 8) * ((1 / σ) *
              ((1 / 32) * ((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ)) * (1 / 4)) := by
              dsimp only[U, ξ, σ]; ring_nf; exact le_rfl
          _ ≤ Real.exp (-(sukosdLambda * (t - v))) *
                ((1 / σ) * z ^ (-1 - 1 / ξ) * Real.exp (-u)) := by gcongr
      · exfalso; exact hpos hz_pos
    have hconst := setIntegral_const (μ := volume) (c := (1 / 1024) * U)
      (s := Set.Ioc (t - 1) t)
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
      sub_sub_cancel, one_mul] at hconst
    calc
      (1 / 1024) * U = ∫ _ in Set.Ioc (t - 1) t, (1 / 1024) * U := hconst.symm
      _ ≤ ∫ v in Set.Ioc (t - 1) t, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v :=
            setIntegral_mono_on
              (integrableOn_const (C := (1 / 1024) * U)
                (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc hpt
      _ ≤ sukosdM0 t :=
            setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
              (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonneg''' v))
              (Eventually.of_forall hsub)
  have hN2b_le : |∫ v in Set.Ioc (t / 2) (t - 20), rightTailGIbp t v| ≤ 96 * sukosdM0 t := by
    have h_pt_n2b : ∀ v ∈ Set.Ioc (t / 2) (t - 20),
        |rightTailGIbp t v| ≤ (9 * Real.exp (-5 * sukosdLambda) * U) *
          Real.exp (-(sukosdLambda / 4 * (t - v))) := by
      intro v hv
      dsimp only[rightTailGIbp]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hv_gt_v0 : sukosdLeftEndpoint < v := by linarith [hv.1]
      have hfp := pairedShapePDF_nonneg''' v
      have hfp_le_U : pairedShapePDF v ≤ U := by
        set ξ := sukosdXi; set σ := sukosdSigma; set μ := sukosdMu
        have hξ : 0 < ξ := sukosdXi_pos'''; have hσ : 0 < σ := sukosdSigma_pos'''
        have hz_eq : 1 + ξ * ((v - μ) / σ) = (ξ / σ) * (v - sukosdLeftEndpoint) := by
          rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]
          field_simp [sukosdXi_pos'''.ne', sukosdSigma_pos'''.ne']
          ring
        have hz_pos : 0 < 1 + ξ * ((v - μ) / σ) := by
          rw [hz_eq]; exact mul_pos (div_pos hξ hσ) (sub_pos.mpr hv_gt_v0)
        rw [pairedShapePDF_def, gevShapePDF_def]
        split_ifs with hpos
        · rw [show 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) =
              (ξ / σ) * (v - sukosdLeftEndpoint) from hz_eq]
          have hexp_u : Real.exp (-(((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 / ξ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
              (mul_nonneg (div_nonneg hξ.le hσ.le) (sub_nonneg.mpr hv_gt_v0.le)) _))
          have hpow : ((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / ξ) ≤
              ((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hξ hσ) (by linarith))
              (mul_le_mul_of_nonneg_left (by linarith [hv.1]) (div_nonneg hξ.le hσ.le))
              (by norm_num[ξ, sukosdXi_def])
          have h_nn : 0 ≤ ((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / ξ) :=
            Real.rpow_nonneg
              (mul_nonneg (div_nonneg hξ.le hσ.le) (sub_nonneg.mpr hv_gt_v0.le)) _
          have hsig_nn : 0 ≤ (1 / σ : ℝ) := by positivity
          calc
            (1 / σ) * ((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 - 1 / ξ) *
                Real.exp (-(((ξ / σ) * (v - sukosdLeftEndpoint)) ^ (-1 / ξ)))
                ≤ (1 / σ) * (((ξ / σ) * (t / 2)) ^ (-1 - 1 / ξ)) * 1 := by gcongr
            _ = U := by dsimp only[U, ξ, σ]; ring
        · exfalso; exact hpos hz_pos
      have hy_ge : 20 ≤ t - v := by linarith [hv.2]
      have hlin_e : 2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v))) ≤
          4 * Real.exp (-5 * sukosdLambda) * Real.exp (-(sukosdLambda / 4 * (t - v))) := by
        have hy2 : 0 ≤ sukosdLambda * (t - v) / 2 :=
          div_nonneg (mul_nonneg sukosdLambda_pos'''.le (by linarith [hv.2])) (by norm_num)
        have hle := Real.add_one_le_exp (sukosdLambda * (t - v) / 2)
        have hprod : (sukosdLambda * (t - v) / 2) *
            Real.exp (-(sukosdLambda * (t - v) / 2)) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          linarith
        have hsplit : Real.exp (-(sukosdLambda * (t - v))) =
            Real.exp (-(sukosdLambda * (t - v) / 2)) *
              Real.exp (-(sukosdLambda * (t - v) / 2)) := by
          rw [← Real.exp_add]; congr 2; ring
        have hexp_q : Real.exp (-(sukosdLambda * (t - v) / 2)) ≤
            Real.exp (-5 * sukosdLambda) * Real.exp (-(sukosdLambda / 4 * (t - v))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''', hy_ge])
        rw [hsplit]
        have h1 : 2 * sukosdLambda * (t - v) *
            (Real.exp (-(sukosdLambda * (t - v) / 2)) *
              Real.exp (-(sukosdLambda * (t - v) / 2))) =
            4 * ((sukosdLambda * (t - v) / 2) *
              Real.exp (-(sukosdLambda * (t - v) / 2))) *
              Real.exp (-(sukosdLambda * (t - v) / 2)) := by ring
        rw [h1]
        nlinarith [Real.exp_pos (-(sukosdLambda * (t - v) / 2))]
      have hexp_5 : Real.exp (-(sukosdLambda * (t - v))) ≤
          Real.exp (-5 * sukosdLambda) * Real.exp (-(sukosdLambda / 4 * (t - v))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''', hy_ge])
      have hdp := rightTail_gev_deriv_bound (v := v) (by linarith [hv.1])
      calc
        |2 * sukosdLambda * (t - v) * pairedShapePDF v +
            2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
            Real.exp (-(sukosdLambda * (t - v)))
            ≤ (|2 * sukosdLambda * (t - v) * pairedShapePDF v| +
                |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|) *
              Real.exp (-(sukosdLambda * (t - v))) := by gcongr; exact abs_add_le _ _
        _ = (2 * sukosdLambda * (t - v) * Real.exp (-(sukosdLambda * (t - v)))) *
              pairedShapePDF v +
              |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
              Real.exp (-(sukosdLambda * (t - v))) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos sukosdLambda_pos''', abs_of_nonneg (by linarith [hv.2]),
              abs_of_nonneg hfp]
            ring
        _ ≤ (4 * Real.exp (-5 * sukosdLambda) * Real.exp (-(sukosdLambda / 4 * (t - v)))) * U +
              (5 * U) * (Real.exp (-5 * sukosdLambda) *
                Real.exp (-(sukosdLambda / 4 * (t - v)))) := by
            gcongr
            exact hdp.trans (by gcongr)
        _ = (9 * Real.exp (-5 * sukosdLambda) * U) *
              Real.exp (-(sukosdLambda / 4 * (t - v))) := by ring
    have h_int_exp4 :
        (∫ v in Set.Ioc (t / 2) (t - 20), Real.exp (-(sukosdLambda / 4 * (t - v)))) ≤
        4 / sukosdLambda := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun y ↦ Real.exp (-(sukosdLambda / 4 * y))) t (a := t / 2) (b := t - 20)
      simp only[sub_sub_cancel] at hcomp
      rw [hcomp, intervalIntegral.integral_of_le (by linarith)]
      calc
        ∫ y in Set.Ioc (20 : ℝ) (t - t / 2), Real.exp (-(sukosdLambda / 4 * y))
            ≤ ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(sukosdLambda / 4 * y)) :=
              setIntegral_mono_set
                (integral_Ioi_exp_neg_mul (α := sukosdLambda / 4)
                  (by positivity [sukosdLambda_pos'''])).1
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                (Eventually.of_forall fun _ hx ↦ lt_trans (by norm_num : (0 : ℝ) < 20) hx.1)
        _ = (1 / (sukosdLambda / 4)) * Real.exp (-(sukosdLambda / 4 * 0)) :=
              (integral_Ioi_exp_neg_mul (α := sukosdLambda / 4)
                (by positivity [sukosdLambda_pos'''])).2
        _ = 4 / sukosdLambda := by simp
    have h_int_exp4_int : IntegrableOn
        (fun v ↦ Real.exp (-(sukosdLambda / 4 * (t - v)))) (Set.Ioc (t / 2) (t - 20)) :=
      (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(sukosdLambda / 4 * (t - v))))
        |>.integrableOn_Ioc
    have hmono2b := setIntegral_mono_on
      ((integrableOn_preIBP_num t).mono_set
        (Set.Ioc_subset_Ioc (by linarith) (by linarith))).norm
      (h_int_exp4_int.const_mul _) measurableSet_Ioc h_pt_n2b
    rw [integral_const_mul] at hmono2b
    have hexp5_le : Real.exp (-5 * sukosdLambda) ≤ 1 / 291 := by
      have he_inv := exp_neg_one_le_four_ninths'
      have hpow7 : Real.exp (-7) ≤ (4 / 9 : ℝ) ^ 7 := by
        rw [show (-7 : ℝ) = (7 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he_inv 7
      have hlam7 : -5 * sukosdLambda ≤ -7 := by norm_num[sukosdLambda_def]
      exact (Real.exp_le_exp.mpr hlam7).trans (hpow7.trans (by norm_num))
    have h_coeff_le : (9 * Real.exp (-5 * sukosdLambda) * U) * (4 / sukosdLambda) ≤
        (96 / 1024) * U := by
      have hlam_lo : 14 / 10 ≤ sukosdLambda := by norm_num[sukosdLambda_def]
      have h1 : 9 * Real.exp (-5 * sukosdLambda) * (4 / sukosdLambda) ≤ 96 / 1024 := by
        have h4lam : 4 / sukosdLambda ≤ 3 := by
          rw [div_le_iff₀ sukosdLambda_pos''']
          linarith
        nlinarith [Real.exp_pos (-5 * sukosdLambda)]
      nlinarith
    have h_b1 :
        9 * Real.exp (-5 * sukosdLambda) * U *
            (∫ a in Set.Ioc (t / 2) (t - 20), Real.exp (-(sukosdLambda / 4 * (t - a)))) ≤
          (9 * Real.exp (-5 * sukosdLambda) * U) * (4 / sukosdLambda) :=
      mul_le_mul_of_nonneg_left h_int_exp4 (by positivity)
    exact (norm_integral_le_integral_norm _).trans (hmono2b.trans (by linarith))
  have hN2c_le : |∫ v in Set.Ioc (t - 20) t, rightTailGIbp t v| ≤ 65 * sukosdM0 t := by
    have h_pt_n2c : ∀ v ∈ Set.Ioc (t - 20) t,
        |rightTailGIbp t v| ≤ 65 * (Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) := by
      intro v hv
      dsimp only[rightTailGIbp]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfp := pairedShapePDF_nonneg''' v
      have hdp := rightTail_gev_deriv_bound (v := v) (by linarith [hv.1])
      have hlam : sukosdLambda ≤ 3 / 2 := by norm_num[sukosdLambda_def]
      have hlin60 : 2 * sukosdLambda * (t - v) ≤ 60 := by nlinarith [hv.1, hv.2]
      calc
        |2 * sukosdLambda * (t - v) * pairedShapePDF v +
            2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| *
            Real.exp (-(sukosdLambda * (t - v)))
            ≤ (|2 * sukosdLambda * (t - v) * pairedShapePDF v| +
                |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|) *
              Real.exp (-(sukosdLambda * (t - v))) := by gcongr; exact abs_add_le _ _
        _ = (2 * sukosdLambda * (t - v) * pairedShapePDF v +
              |2 * v * gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|) *
            Real.exp (-(sukosdLambda * (t - v))) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos sukosdLambda_pos''', abs_of_nonneg (by linarith [hv.2]),
              abs_of_nonneg hfp]
        _ ≤ (60 * pairedShapePDF v + 5 * pairedShapePDF v) *
              Real.exp (-(sukosdLambda * (t - v))) := by gcongr
        _ = 65 * (Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) := by ring
    have hmono2c := setIntegral_mono_on
      ((integrableOn_preIBP_num t).mono_set
        (Set.Ioc_subset_Ioc_left (by linarith))).norm
      (((integrableOn_exp_mul_pairedShapePDF' t).mono_set
        (Set.Ioc_subset_Ioc_left (by linarith))).const_mul 65)
      measurableSet_Ioc h_pt_n2c
    rw [integral_const_mul] at hmono2c
    have hsub_m0 :
        (∫ v in Set.Ioc (t - 20) t, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
        sukosdM0 t :=
      setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
        (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonneg''' v))
        (Eventually.of_forall (Set.Ioc_subset_Ioc_left (by linarith)))
    exact (norm_integral_le_integral_norm _).trans
      (hmono2c.trans (mul_le_mul_of_nonneg_left hsub_m0 (by norm_num)))
  exact (abs_add_le _ _).trans (by linarith)

private lemma rightTail_hm0_exp_lo {t : ℝ} (ht_gt : 15000 < t) :
    (1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t)) ≤ sukosdM0 t := by
  have hv0_lt_neg : sukosdLeftEndpoint < 0 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc sukosdLeftEndpoint t :=
    Set.Ioc_subset_Ioc hv0_lt_neg.le (by linarith)
  have h1 :
      (∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(sukosdLambda * t)) * pairedShapePDF v) ≤
      ∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v := by
    refine setIntegral_mono_on
      (integrable_pairedShapePDF'.const_mul _).integrableOn
      ((integrableOn_exp_mul_pairedShapePDF' t).mono_set hsub) measurableSet_Ioc fun v hv ↦ ?_
    have hfp := pairedShapePDF_nonneg''' v
    have hexp : Real.exp (-(sukosdLambda * t)) ≤ Real.exp (-(sukosdLambda * (t - v))) :=
      Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''', hv.1])
    gcongr
  have h2 :
      (∫ v in Set.Ioc (0 : ℝ) 1, Real.exp (-(sukosdLambda * (t - v))) * pairedShapePDF v) ≤
      sukosdM0 t :=
    setIntegral_mono_set (integrableOn_exp_mul_pairedShapePDF' t)
      (ae_of_all _ fun v ↦ mul_nonneg (Real.exp_pos _).le (pairedShapePDF_nonneg''' v))
      (Eventually.of_forall hsub)
  rw [integral_const_mul] at h1
  have hc01 := sukosdM0_Ioc_01_ge
  nlinarith [Real.exp_pos (-(sukosdLambda * t))]

-- Four-subinterval integration-by-parts decomposition with exponential/polynomial envelope bounds
private lemma rightTail_pointwise_le {t : ℝ} (ht : t ∈ Set.Ioi (15000 : ℝ)) :
    sukosdFisherIntegrand1D t ≤
      rightTailBExp * Real.exp (-(sukosdLambda * t / 4)) + 78000 * sukosdM0 t := by
  have hv0_lt_1 : sukosdLeftEndpoint < 1 := by
    have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have ht_gt : 15000 < t := ht.out
  have hm0_pos : 0 < sukosdM0 t := sukosdM0_pos_of_gt (by linarith)
  rw [sukosdFisherIntegrand1D_def]
  simp only [hm0_pos, ↓reduceIte]
  rw [sukosdN_eq_preIBP (by linarith)]
  change sukosdLambda * (∫ v in Set.Ioc sukosdLeftEndpoint t, rightTailGIbp t v) ^ 2 /
      sukosdM0 t ≤ _
  set N₁ : ℝ := ∫ v in Set.Ioc sukosdLeftEndpoint 1, rightTailGIbp t v
  set N₂a : ℝ := ∫ v in Set.Ioc 1 (t / 2), rightTailGIbp t v
  set N₂b : ℝ := ∫ v in Set.Ioc (t / 2) (t - 20), rightTailGIbp t v
  set N₂c : ℝ := ∫ v in Set.Ioc (t - 20) t, rightTailGIbp t v
  have h_ip : ∀ a b : ℝ, sukosdLeftEndpoint ≤ a → b ≤ t →
      IntegrableOn (rightTailGIbp t) (Set.Ioc a b) := fun a b ha hb ↦
    (integrableOn_preIBP_num t).mono_set (Set.Ioc_subset_Ioc ha hb)
  have h_split4 : (∫ v in Set.Ioc sukosdLeftEndpoint t, rightTailGIbp t v) =
      (N₁ + N₂a) + (N₂b + N₂c) := by
    have hd1 : Disjoint (Set.Ioc sukosdLeftEndpoint (t - 20)) (Set.Ioc (t - 20) t) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have hd2 : Disjoint (Set.Ioc sukosdLeftEndpoint (t / 2)) (Set.Ioc (t / 2) (t - 20)) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have hd3 : Disjoint (Set.Ioc sukosdLeftEndpoint 1) (Set.Ioc 1 (t / 2)) := by
      rw [Set.disjoint_iff]; intro x hx; linarith [hx.1.2, hx.2.1]
    have u1 : Set.Ioc sukosdLeftEndpoint t =
        Set.Ioc sukosdLeftEndpoint (t - 20) ∪ Set.Ioc (t - 20) t :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have u2 : Set.Ioc sukosdLeftEndpoint (t - 20) =
        Set.Ioc sukosdLeftEndpoint (t / 2) ∪ Set.Ioc (t / 2) (t - 20) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have u3 : Set.Ioc sukosdLeftEndpoint (t / 2) =
        Set.Ioc sukosdLeftEndpoint 1 ∪ Set.Ioc 1 (t / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc hv0_lt_1.le (by linarith)).symm
    rw [u1, setIntegral_union hd1 measurableSet_Ioc
        (h_ip sukosdLeftEndpoint (t - 20) le_rfl (by linarith))
        (h_ip (t - 20) t (by linarith) le_rfl),
      u2, setIntegral_union hd2 measurableSet_Ioc
        (h_ip sukosdLeftEndpoint (t / 2) le_rfl (by linarith))
        (h_ip (t / 2) (t - 20) (by linarith) (by linarith)),
      u3, setIntegral_union hd3 measurableSet_Ioc
        (h_ip sukosdLeftEndpoint 1 le_rfl (by linarith))
        (h_ip 1 (t / 2) hv0_lt_1.le (by linarith))]
    ring
  have hN1_abs := rightTail_N1_abs_le ht_gt
  have hN2a_abs := rightTail_N2a_abs_le ht_gt
  have hN2bc_abs := rightTail_N2bc_abs_le ht_gt
  have hm0_exp_lo := rightTail_hm0_exp_lo ht_gt
  have h_term1 : 4 * sukosdLambda * N₁ ^ 2 / sukosdM0 t ≤
      (16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
        (64 / sukosdLambda ^ 2)) * Real.exp (-(sukosdLambda * t / 4)) := by
    have hN1_sq : N₁ ^ 2 ≤
        4 * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * (t + 1) ^ 2 *
          Real.exp (-(sukosdLambda * t)) ^ 2 := by
      rw [← sq_abs N₁]
      calc
        |N₁| ^ 2 ≤ (2 * rightTailK1 * (t + 1) * Real.exp sukosdLambda *
            Real.exp (-(sukosdLambda * t))) ^ 2 := by gcongr
        _ = 4 * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * (t + 1) ^ 2 *
              Real.exp (-(sukosdLambda * t)) ^ 2 := by ring
    have hpoly_exp : (t + 1) ^ 2 * Real.exp (-(sukosdLambda * t)) ≤
        (64 / sukosdLambda ^ 2) * Real.exp (-(sukosdLambda * t / 4)) := by
      have hy : 0 ≤ sukosdLambda * (t + 1) / 8 :=
        div_nonneg (mul_nonneg sukosdLambda_pos'''.le (by linarith)) (by norm_num)
      have hle := Real.add_one_le_exp (sukosdLambda * (t + 1) / 8)
      have hsq_exp : (sukosdLambda * (t + 1) / 8) ^ 2 ≤ Real.exp (sukosdLambda * t / 2) := by
        have h1 : (sukosdLambda * (t + 1) / 8) ^ 2 ≤
            Real.exp (sukosdLambda * (t + 1) / 8) ^ 2 := by gcongr; linarith
        rw [← Real.exp_nat_mul] at h1
        exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''']))
      have hexp_split : Real.exp (-(sukosdLambda * t)) =
          Real.exp (-(sukosdLambda * t / 2)) * Real.exp (-(sukosdLambda * t / 2)) := by
        rw [← Real.exp_add]; congr 2; ring
      have hexp_half_le : Real.exp (-(sukosdLambda * t / 2)) ≤
          Real.exp (-(sukosdLambda * t / 4)) :=
        Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos'''])
      have h_t1 : (t + 1) ^ 2 * Real.exp (-(sukosdLambda * t / 2)) ≤ 64 / sukosdLambda ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
          div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos sukosdLambda_pos''')]
        have h64 : (sukosdLambda * (t + 1)) ^ 2 ≤ 64 * Real.exp (sukosdLambda * t / 2) := by
          have : (sukosdLambda * (t + 1) / 8) ^ 2 = (sukosdLambda * (t + 1)) ^ 2 / 64 := by ring
          linarith
        nlinarith [sq_nonneg (sukosdLambda * (t + 1))]
      rw [hexp_split]
      calc
        (t + 1) ^ 2 * (Real.exp (-(sukosdLambda * t / 2)) *
            Real.exp (-(sukosdLambda * t / 2)))
            = ((t + 1) ^ 2 * Real.exp (-(sukosdLambda * t / 2))) *
                Real.exp (-(sukosdLambda * t / 2)) := by ring
        _ ≤ (64 / sukosdLambda ^ 2) * Real.exp (-(sukosdLambda * t / 4)) := by gcongr
    rw [div_le_iff₀ hm0_pos]
    have hexp_pos : 0 < Real.exp (-(sukosdLambda * t)) := Real.exp_pos _
    calc
      4 * sukosdLambda * N₁ ^ 2
          ≤ 4 * sukosdLambda * (4 * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * (t + 1) ^ 2 *
              Real.exp (-(sukosdLambda * t)) ^ 2) := by
            have : 0 ≤ 4 * sukosdLambda := by positivity [sukosdLambda_pos''']
            gcongr
      _ = (16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8) *
            ((t + 1) ^ 2 * Real.exp (-(sukosdLambda * t))) *
            ((1 / 10 ^ 8) * Real.exp (-(sukosdLambda * t))) := by ring
      _ ≤ (16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8) *
            ((64 / sukosdLambda ^ 2) * Real.exp (-(sukosdLambda * t / 4))) *
            sukosdM0 t := by
            have h1 :
                0 ≤ 16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 := by
              positivity [sukosdLambda_pos''']
            have h2 : 0 ≤ (1 / 10 ^ 8 : ℝ) * Real.exp (-(sukosdLambda * t)) := by positivity
            gcongr
      _ = (16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
            (64 / sukosdLambda ^ 2)) * Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
          ring
  have h_term2a : 4 * sukosdLambda * N₂a ^ 2 / sukosdM0 t ≤
      (4 * sukosdLambda * 81 * 10 ^ 6 * (1728 / sukosdLambda ^ 3)) *
        Real.exp (-(sukosdLambda * t / 4)) := by
    have hm0_poly := sukosdM0_poly_lower (t := t) (by linarith)
    have hN2a_sq : N₂a ^ 2 ≤ 81 * Real.exp (-(sukosdLambda * t / 2)) := by
      rw [← sq_abs N₂a]
      calc
        |N₂a| ^ 2 ≤ (9 * Real.exp (-(sukosdLambda * t / 4))) ^ 2 := by gcongr
        _ = 81 * (Real.exp (-(sukosdLambda * t / 4)) *
              Real.exp (-(sukosdLambda * t / 4))) := by ring
        _ = 81 * Real.exp (-(sukosdLambda * t / 2)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hpoly3 : t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 4)) ≤ 1728 / sukosdLambda ^ 3 := by
      have ht_nn : 0 ≤ t := by linarith
      have hy : 0 ≤ sukosdLambda * t / 12 := by positivity [sukosdLambda_pos''']
      have hle := Real.add_one_le_exp (sukosdLambda * t / 12)
      have hcub : (sukosdLambda * t / 12) ^ 3 ≤ Real.exp (sukosdLambda * t / 4) := by
        have h1 : (sukosdLambda * t / 12) ^ 3 ≤ Real.exp (sukosdLambda * t / 12) ^ 3 := by
          gcongr; linarith
        rw [← Real.exp_nat_mul] at h1
        exact h1.trans (Real.exp_le_exp.mpr (by nlinarith [sukosdLambda_pos''']))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        div_mul_eq_mul_div, le_div_iff₀ (pow_pos sukosdLambda_pos''' 3)]
      have h1728 : (sukosdLambda * t) ^ 3 ≤ 1728 * Real.exp (sukosdLambda * t / 4) := by
        have : (sukosdLambda * t / 12) ^ 3 = (sukosdLambda * t) ^ 3 / 1728 := by ring
        linarith
      rw [mul_pow, mul_comm] at h1728
      simpa[Real.rpow_natCast] using h1728
    have hexp_split2 : Real.exp (-(sukosdLambda * t / 2)) =
        Real.exp (-(sukosdLambda * t / 4)) * Real.exp (-(sukosdLambda * t / 4)) := by
      rw [← Real.exp_add]; congr 2; ring
    have ht_pow_cancel : t ^ (3 : ℝ) * t ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    rw [div_le_iff₀ hm0_pos]
    calc
      4 * sukosdLambda * N₂a ^ 2
          ≤ 4 * sukosdLambda * (81 * Real.exp (-(sukosdLambda * t / 2))) := by
            have : 0 ≤ 4 * sukosdLambda := by positivity [sukosdLambda_pos''']
            gcongr
      _ = (4 * sukosdLambda * 81 * 10 ^ 6) *
            (t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 4))) *
            Real.exp (-(sukosdLambda * t / 4)) *
            ((1 / 10 ^ 6) * t ^ (-3 : ℝ)) := by
          rw [hexp_split2]
          calc
            4 * sukosdLambda * (81 * (Real.exp (-(sukosdLambda * t / 4)) *
                Real.exp (-(sukosdLambda * t / 4))))
                = (4 * sukosdLambda * 81 * 10 ^ 6) *
                    (t ^ (3 : ℝ) * t ^ (-3 : ℝ)) *
                    Real.exp (-(sukosdLambda * t / 4)) *
                    Real.exp (-(sukosdLambda * t / 4)) * (1 / 10 ^ 6) := by
                  rw [ht_pow_cancel]; ring
            _ = (4 * sukosdLambda * 81 * 10 ^ 6) *
                  (t ^ (3 : ℝ) * Real.exp (-(sukosdLambda * t / 4))) *
                  Real.exp (-(sukosdLambda * t / 4)) *
                  ((1 / 10 ^ 6) * t ^ (-3 : ℝ)) := by ring
      _ ≤ (4 * sukosdLambda * 81 * 10 ^ 6) * (1728 / sukosdLambda ^ 3) *
            Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by
          have h1_nn : 0 ≤ 4 * sukosdLambda * 81 * 10 ^ 6 := by positivity [sukosdLambda_pos''']
          have h2_nn : 0 ≤ Real.exp (-(sukosdLambda * t / 4)) := (Real.exp_pos _).le
          have h3_nn : 0 ≤ (1 / 10 ^ 6 : ℝ) * t ^ (-3 : ℝ) :=
            mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
          have h4_nn : 0 ≤ 4 * sukosdLambda * 81 * 10 ^ 6 * (1728 / sukosdLambda ^ 3) *
              Real.exp (-(sukosdLambda * t / 4)) := by positivity [sukosdLambda_pos''']
          gcongr
      _ = (4 * sukosdLambda * 81 * 10 ^ 6 * (1728 / sukosdLambda ^ 3)) *
            Real.exp (-(sukosdLambda * t / 4)) * sukosdM0 t := by ring
  have h_term2bc : 2 * sukosdLambda * (N₂b + N₂c) ^ 2 / sukosdM0 t ≤ 78000 * sukosdM0 t := by
    have hsq : (N₂b + N₂c) ^ 2 ≤ (161 * sukosdM0 t) ^ 2 := by
      rw [← sq_abs (N₂b + N₂c)]
      gcongr
    have hlam : sukosdLambda ≤ 3 / 2 := by norm_num[sukosdLambda_def]
    rw [div_le_iff₀ hm0_pos]
    have h1 : 2 * sukosdLambda * (N₂b + N₂c) ^ 2 ≤
        (2 * (3 / 2) * 161 ^ 2) * sukosdM0 t * sukosdM0 t := by
      calc
        2 * sukosdLambda * (N₂b + N₂c) ^ 2
            ≤ 2 * (3 / 2) * (161 * sukosdM0 t) ^ 2 := by gcongr
        _ = (2 * (3 / 2) * 161 ^ 2) * sukosdM0 t * sukosdM0 t := by ring
    nlinarith [sq_nonneg (sukosdM0 t)]
  have hsq_4 : ((N₁ + N₂a) + (N₂b + N₂c)) ^ 2 ≤
      4 * N₁ ^ 2 + 4 * N₂a ^ 2 + 2 * (N₂b + N₂c) ^ 2 := by
    nlinarith [sq_nonneg ((N₁ + N₂a) - (N₂b + N₂c)), sq_nonneg (N₁ - N₂a)]
  rw [h_split4]
  calc
    sukosdLambda * ((N₁ + N₂a) + (N₂b + N₂c)) ^ 2 / sukosdM0 t
        ≤ sukosdLambda * (4 * N₁ ^ 2 + 4 * N₂a ^ 2 + 2 * (N₂b + N₂c) ^ 2) / sukosdM0 t := by
          have : 0 ≤ sukosdLambda := sukosdLambda_pos'''.le
          gcongr
    _ = (4 * sukosdLambda * N₁ ^ 2 / sukosdM0 t) +
          (4 * sukosdLambda * N₂a ^ 2 / sukosdM0 t) +
          (2 * sukosdLambda * (N₂b + N₂c) ^ 2 / sukosdM0 t) := by ring
    _ ≤ rightTailBExp * Real.exp (-(sukosdLambda * t / 4)) + 78000 * sukosdM0 t := by
          dsimp only[rightTailBExp]
          linarith

/-- Integrability of `sukosdFisherIntegrand1D` on the right tail `(15000, ∞)`. -/
theorem integrableOn_sukosdFisherIntegrand1D_rightTail :
    IntegrableOn sukosdFisherIntegrand1D (Set.Ioi 15000) := by
  have hexp4_int := integral_Ioi_exp_neg_mul (α := sukosdLambda / 4) (a := 15000)
    (by positivity [sukosdLambda_pos'''])
  have hm0_int := sukosdM0_integral_Ioi_15000_le
  have hexp4' : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * t / 4))) (Set.Ioi 15000) := by
    convert hexp4_int.1 using 2 with t; ring_nf
  have h_dom_int : IntegrableOn
      (fun t ↦ rightTailBExp * Real.exp (-(sukosdLambda * t / 4)) + 78000 * sukosdM0 t)
      (Set.Ioi 15000) :=
    (hexp4'.const_mul rightTailBExp).add (hm0_int.1.const_mul 78000)
  exact h_dom_int.mono' measurable_sukosdFisherIntegrand1D.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_of_nonneg (sukosdFisherIntegrand1D_nonneg t)]
      exact rightTail_pointwise_le ht)

/-- Analytic upper bound on the right tail `(15000, ∞)`:
$\int_{15000}^{\infty} I_{1\mathrm{D}}(t)\,dt \le \frac{3}{250}$. -/
theorem rightTail_fisherInfo_le :
    ∫ t in Set.Ioi 15000, sukosdFisherIntegrand1D t ≤ 3 / 250 := by
  have hexp4_int := integral_Ioi_exp_neg_mul (α := sukosdLambda / 4) (a := 15000)
    (by positivity [sukosdLambda_pos'''])
  have hm0_int := sukosdM0_integral_Ioi_15000_le
  have hexp4' : IntegrableOn (fun t ↦ Real.exp (-(sukosdLambda * t / 4))) (Set.Ioi 15000) := by
    convert hexp4_int.1 using 2 with t; ring_nf
  have h_dom_int : IntegrableOn
      (fun t ↦ rightTailBExp * Real.exp (-(sukosdLambda * t / 4)) + 78000 * sukosdM0 t)
      (Set.Ioi 15000) :=
    (hexp4'.const_mul rightTailBExp).add (hm0_int.1.const_mul 78000)
  have h_exp4_val : (∫ t in Set.Ioi (15000 : ℝ), Real.exp (-(sukosdLambda * t / 4))) =
      (4 / sukosdLambda) * Real.exp (-3750 * sukosdLambda) := by
    have h1 : (fun t ↦ Real.exp (-(sukosdLambda * t / 4))) =
        fun t ↦ Real.exp (-(sukosdLambda / 4 * t)) := by ext t; ring_nf
    rw [h1, hexp4_int.2]
    congr 1
    · ring
    · congr 1; ring
  have he_inv := exp_neg_one_le_four_ninths'
  have h_exp_tiny :
      rightTailBExp * ((4 / sukosdLambda) * Real.exp (-3750 * sukosdLambda)) ≤ 1 / 10000 := by
    have hpow : Real.exp (-5000) ≤ (4 / 9 : ℝ) ^ 5000 := by
      rw [show (-5000 : ℝ) = (5000 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he_inv 5000
    have h49_5000 : (4 / 9 : ℝ) ^ 5000 ≤ 1 / 10 ^ 40 := by
      rw [show (5000 : ℕ) = 5 * 40 + 4800 by norm_num, pow_add, pow_mul,
        show (1 / 10 ^ 40 : ℝ) = (1 / 10) ^ 40 * 1 by rw [one_div_pow, mul_one]]
      refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) 40)
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by positivity)
    have hexp_le : Real.exp (-3750 * sukosdLambda) ≤ 1 / 10 ^ 40 := by
      have : -3750 * sukosdLambda ≤ -5000 := by norm_num[sukosdLambda_def]
      exact (Real.exp_le_exp.mpr this).trans (hpow.trans h49_5000)
    have hB_le : rightTailBExp ≤ 10 ^ 33 := by
      have hv0_abs : |sukosdLeftEndpoint| ≤ 1 := by
        norm_num[sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
          sukosdMu_def]
      have hlam_lo : 1 ≤ sukosdLambda := by norm_num[sukosdLambda_def]
      have hlam_hi : sukosdLambda ≤ 2 := by norm_num[sukosdLambda_def]
      have hK1_le : rightTailK1 ≤ 10 ^ 9 := by
        dsimp only[rightTailK1]
        nlinarith [abs_nonneg sukosdLeftEndpoint]
      have hexp_lam : Real.exp sukosdLambda ≤ 16 := by
        have he4 : Real.exp 1 ≤ 4 := exp_one_le_four'
        have he2 : Real.exp 2 ≤ 16 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos _).le he4 2).trans (by norm_num)
        exact (Real.exp_le_exp.mpr hlam_hi).trans he2
      have hK1_exp_sq : (rightTailK1 * Real.exp sukosdLambda) ^ 2 ≤ 10 ^ 21 := by
        have h1 : 0 ≤ rightTailK1 := by dsimp[rightTailK1]; positivity [sukosdLambda_pos''']
        have h2 : rightTailK1 * Real.exp sukosdLambda ≤ 16 * 10 ^ 9 := by nlinarith
        nlinarith [mul_nonneg h1 (Real.exp_pos sukosdLambda).le]
      have h64 : 64 / sukosdLambda ^ 2 ≤ 64 := by
        rw [div_le_iff₀ (sq_pos_of_pos sukosdLambda_pos''')]
        nlinarith
      have h1728 : 1728 / sukosdLambda ^ 3 ≤ 1728 := by
        rw [div_le_iff₀ (pow_pos sukosdLambda_pos''' 3)]
        have : 1 ≤ sukosdLambda ^ 3 := by nlinarith
        nlinarith
      have hterm1 : 16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 *
          (64 / sukosdLambda ^ 2) ≤ 16 * 2 * (10 ^ 21) * 10 ^ 8 * 64 := by
        have h1 : 0 ≤ 16 * sukosdLambda * (rightTailK1 * Real.exp sukosdLambda) ^ 2 * 10 ^ 8 := by
          positivity [sukosdLambda_pos''']
        have h2 : 0 ≤ 64 / sukosdLambda ^ 2 := by positivity [sukosdLambda_pos''']
        gcongr
      have hterm2 : 4 * sukosdLambda * 81 * 10 ^ 6 * (1728 / sukosdLambda ^ 3) ≤
          4 * 2 * 81 * 10 ^ 6 * 1728 := by
        have h1 : 0 ≤ 4 * sukosdLambda * 81 * 10 ^ 6 := by positivity [sukosdLambda_pos''']
        have h2 : 0 ≤ 1728 / sukosdLambda ^ 3 := by positivity [sukosdLambda_pos''']
        gcongr
      dsimp only[rightTailBExp]
      linarith
    have h4lam : 4 / sukosdLambda ≤ 4 := by
      rw [div_le_iff₀ sukosdLambda_pos''']
      have : 1 ≤ sukosdLambda := by norm_num[sukosdLambda_def]
      linarith
    have hB_nn : 0 ≤ rightTailBExp := by dsimp[rightTailBExp]; positivity [sukosdLambda_pos''']
    calc
      rightTailBExp * ((4 / sukosdLambda) * Real.exp (-3750 * sukosdLambda))
          ≤ 10 ^ 33 * (4 * (1 / 10 ^ 40)) := by
            have h1 : 0 ≤ (4 / sukosdLambda) * Real.exp (-3750 * sukosdLambda) := by
              positivity [sukosdLambda_pos''']
            have h2 : 0 ≤ Real.exp (-3750 * sukosdLambda) := (Real.exp_pos _).le
            gcongr
      _ ≤ 1 / 10000 := by norm_num
  have h_m0_part : 78000 * (∫ t in Set.Ioi 15000, sukosdM0 t) ≤ 119 / 10000 := by
    have hexp15 : Real.exp (-(15 * sukosdLambda)) ≤ 1 / 10 ^ 7 := by
      have hpow22 : Real.exp (-22) ≤ (4 / 9 : ℝ) ^ 22 := by
        rw [show (-22 : ℝ) = (22 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he_inv 22
      have h15 : -(15 * sukosdLambda) ≤ -22 := by norm_num[sukosdLambda_def]
      exact (Real.exp_le_exp.mpr h15).trans (hpow22.trans (by norm_num))
    have hgev_tail :
        ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) ≤
        1 / 9000000 := by
      have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
      have hA_ge : (224775 : ℝ) ≤ (sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint) := by
        have hξσ : 15 ≤ sukosdXi / sukosdSigma := by norm_num[sukosdXi_def, sukosdSigma_def]
        nlinarith
      have hA_pos : 0 < (sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint) := by linarith
      have hinv_le : ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint))⁻¹ ≤ 1 / 224775 :=
        (inv_anti₀ (by norm_num) hA_ge).trans (by norm_num)
      have h1 : ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) ≤
          (1 / 224775 : ℝ) ^ (13 / 10 : ℝ) := by
        rw [show (-1 / sukosdXi : ℝ) = -(1 / sukosdXi) by ring, Real.rpow_neg hA_pos.le,
          ← Real.inv_rpow hA_pos.le]
        calc
          (((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint))⁻¹) ^ (1 / sukosdXi)
              ≤ (1 / 224775 : ℝ) ^ (1 / sukosdXi) :=
                Real.rpow_le_rpow (inv_nonneg.mpr hA_pos.le) hinv_le
                  (by positivity [sukosdXi_pos'''])
          _ ≤ (1 / 224775 : ℝ) ^ (13 / 10 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
                  (by norm_num[sukosdXi_def])
      have h2 : (1 / 224775 : ℝ) ^ (13 / 10 : ℝ) ≤ 1 / 9000000 := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 10 ≠ 0 by decide),
          ← Real.rpow_natCast ((1 / 224775 : ℝ) ^ (13 / 10 : ℝ)) 10,
          ← Real.rpow_mul (by norm_num),
          show (13 / 10 : ℝ) * (10 : ℕ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h1.trans h2
    have hlam_inv : 1 / sukosdLambda ≤ 682 / 1000 := by norm_num[sukosdLambda_def]
    calc
      78000 * (∫ t in Set.Ioi 15000, sukosdM0 t)
          ≤ 78000 * ((1 / sukosdLambda) *
              (Real.exp (-(15 * sukosdLambda)) +
                ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi))) := by
            gcongr
            exact hm0_int.2
      _ ≤ 78000 * ((682 / 1000) * (1 / 10 ^ 7 + 1 / 9000000)) := by
            have h1 : 0 ≤ Real.exp (-(15 * sukosdLambda)) +
                ((sukosdXi / sukosdSigma) * (14985 - sukosdLeftEndpoint)) ^ (-1 / sukosdXi) :=
              add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by
                have := sukosdLeftEndpoint_mem_Ioo.2
                have : 0 < sukosdXi / sukosdSigma := by
                  positivity [sukosdXi_pos''', sukosdSigma_pos''']
                nlinarith) _)
            gcongr
      _ ≤ 119 / 10000 := by norm_num
  have h_fish_int := integrableOn_sukosdFisherIntegrand1D_rightTail
  calc
    ∫ t in Set.Ioi 15000, sukosdFisherIntegrand1D t
        ≤ ∫ t in Set.Ioi 15000,
            (rightTailBExp * Real.exp (-(sukosdLambda * t / 4)) + 78000 * sukosdM0 t) :=
          setIntegral_mono_on h_fish_int h_dom_int measurableSet_Ioi fun _ ht ↦
            rightTail_pointwise_le ht
    _ = rightTailBExp * (∫ t in Set.Ioi (15000 : ℝ), Real.exp (-(sukosdLambda * t / 4))) +
          78000 * (∫ t in Set.Ioi 15000, sukosdM0 t) := by
          rw [integral_add (hexp4'.const_mul _) (hm0_int.1.const_mul _),
            integral_const_mul, integral_const_mul]
    _ = rightTailBExp * ((4 / sukosdLambda) * Real.exp (-3750 * sukosdLambda)) +
          78000 * (∫ t in Set.Ioi 15000, sukosdM0 t) := by rw [h_exp4_val]
    _ ≤ 1 / 10000 + 119 / 10000 := by linarith
    _ = 3 / 250 := by norm_num

/-- Integrability of `sukosdFisherIntegrand1D` on any bounded subinterval `(a, b]` with
$a > v_0$. -/
theorem integrableOn_sukosdFisherIntegrand1D_Ioc {a b : ℝ}
    (ha : sukosdLeftEndpoint < a) (_hb : a ≤ b) :
    IntegrableOn sukosdFisherIntegrand1D (Set.Ioc a b) := by
  let M : ℝ := max (|a|) (|b|)
  let C₁ : ℝ := 8 * sukosdLambda ^ 2 * (2 * M + |sukosdLeftEndpoint|) ^ 2
  let C₂ : ℝ := 8 * (M + |sukosdLeftEndpoint|) ^ 2 * 10 ^ 7
  let K : ℝ := sukosdLambda * (C₁ * 1 + C₂ * (b - sukosdLeftEndpoint))
  refine (integrableOn_const (C := K)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    measurable_sukosdFisherIntegrand1D.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (sukosdFisherIntegrand1D_nonneg t)]
  have ht_gt : sukosdLeftEndpoint < t := lt_trans ha ht.1
  have ht_abs : |t| ≤ M := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) ht.1.le)
    · exact le_trans ht.2 (le_trans (le_abs_self b) (le_max_right _ _))
  refine (sukosdFisherIntegrand1D_le_of_gt ht_gt).trans ?_
  have hv_bound : ∀ v ∈ Set.Ioc sukosdLeftEndpoint t,
      8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
        8 * v ^ 2 * (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) ≤
      C₁ * pairedShapePDF v + C₂ := by
    intro v hv
    have hv_abs : |v| ≤ M + |sukosdLeftEndpoint| := by
      rw [abs_le]
      constructor <;> linarith [hv.1, hv.2, neg_abs_le t, le_abs_self t,
        neg_abs_le sukosdLeftEndpoint, le_abs_self sukosdLeftEndpoint]
    have htv_abs : |t - v| ≤ 2 * M + |sukosdLeftEndpoint| := by
      have hsub0 : |t - v| ≤ |t| + |v| := by simpa[zero_sub, abs_neg] using abs_sub_le t 0 v
      linarith
    have hv2 : v ^ 2 ≤ (M + |sukosdLeftEndpoint|) ^ 2 := by rw [← sq_abs v]; gcongr
    have htv2 : (t - v) ^ 2 ≤ (2 * M + |sukosdLeftEndpoint|) ^ 2 := by
      rw [← sq_abs (t - v)]; gcongr
    have hfp := pairedShapePDF_nonneg''' v
    have hrat := pairedShapePDF_fisher_ratio_le v
    dsimp only[C₁, C₂, Pi.add_apply]
    have h8l : 0 ≤ 8 * sukosdLambda ^ 2 := by positivity [sukosdLambda_pos''']
    gcongr
    exact hrat.2
  have h_int_le :
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
        (8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
          8 * v ^ 2 *
            (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v))) ≤
      C₁ * 1 + C₂ * (b - sukosdLeftEndpoint) := by
    have h_dom : IntegrableOn (fun v ↦ C₁ * pairedShapePDF v + C₂)
        (Set.Ioc sukosdLeftEndpoint t) :=
      (integrable_pairedShapePDF'.const_mul C₁).integrableOn.add
        (integrableOn_const (C := C₂) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    have h_lhs_int : IntegrableOn (fun v ↦
        8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
          8 * v ^ 2 *
            (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v))
        (Set.Ioc sukosdLeftEndpoint t) := by
      refine h_dom.mono' ?_ ?_
      · dsimp only[pairedShapePDF_def]
        exact (((by fun_prop : Measurable fun v : ℝ ↦ 8 * sukosdLambda ^ 2 * (t - v) ^ 2).mul
            (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)).add
          ((by fun_prop : Measurable fun v : ℝ ↦ 8 * v ^ 2).mul
            ((measurable_gevShapePDFDeriv''.pow_const 2).div
              (measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu)))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun v hv ↦ ?_
        have hnn_term :
            0 ≤ 8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
              8 * v ^ 2 *
                (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v) :=
          add_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg sukosdLambda))
              (sq_nonneg (t - v))) (pairedShapePDF_nonneg''' v))
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg v))
              (pairedShapePDF_fisher_ratio_le v).1)
        rw [Real.norm_of_nonneg hnn_term]
        exact hv_bound v hv
    have hconst := setIntegral_const (μ := volume) (c := C₂) (s := Set.Ioc sukosdLeftEndpoint t)
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht_gt.le),
      smul_eq_mul] at hconst
    have hfp1 : (∫ v in Set.Ioc sukosdLeftEndpoint t, pairedShapePDF v) ≤ 1 := by
      calc
        (∫ v in Set.Ioc sukosdLeftEndpoint t, pairedShapePDF v) ≤ ∫ v, pairedShapePDF v :=
          setIntegral_le_integral integrable_pairedShapePDF'
            (ae_of_all _ fun v ↦ pairedShapePDF_nonneg''' v)
        _ = 1 := integral_gevShapePDF_eq_one (μ := sukosdMu) sukosdXi_pos''' sukosdSigma_pos'''
    calc
      (∫ v in Set.Ioc sukosdLeftEndpoint t,
          (8 * sukosdLambda ^ 2 * (t - v) ^ 2 * pairedShapePDF v +
            8 * v ^ 2 *
              (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v ^ 2 / pairedShapePDF v)))
          ≤ ∫ v in Set.Ioc sukosdLeftEndpoint t, (C₁ * pairedShapePDF v + C₂) :=
            setIntegral_mono_on h_lhs_int h_dom measurableSet_Ioc hv_bound
      _ = C₁ * (∫ v in Set.Ioc sukosdLeftEndpoint t, pairedShapePDF v) +
            (t - sukosdLeftEndpoint) * C₂ := by
            rw [integral_add (integrable_pairedShapePDF'.const_mul C₁).integrableOn
              (integrableOn_const (C := C₂) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)),
              integral_const_mul, hconst]
      _ ≤ C₁ * 1 + C₂ * (b - sukosdLeftEndpoint) := by
            have hC1_nn : 0 ≤ C₁ := by dsimp[C₁]; positivity [sukosdLambda_pos''']
            have hC2_nn : 0 ≤ C₂ := by dsimp[C₂]; positivity
            nlinarith [ht.2]
  dsimp only[K]
  exact mul_le_mul_of_nonneg_left h_int_le sukosdLambda_pos'''.le

/-- Global integrability of `sukosdFisherIntegrand1D` on `(sukosdLeftEndpoint, ∞)`. -/
theorem integrableOn_sukosdFisherIntegrand1D_Ioi :
    IntegrableOn sukosdFisherIntegrand1D (Set.Ioi sukosdLeftEndpoint) := by
  have hv0_lt : sukosdLeftEndpoint < -247 / 10000 := by
    norm_num[sukosdLeftEndpoint_def, gevLeftEndpoint_def, sukosdXi_def, sukosdSigma_def,
      sukosdMu_def]
  have hunion : Set.Ioi sukosdLeftEndpoint =
      Set.Ioc sukosdLeftEndpoint (-247 / 10000) ∪
        (Set.Ioc (-247 / 10000) 15000 ∪ Set.Ioi 15000) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num), Set.Ioc_union_Ioi_eq_Ioi hv0_lt.le]
  rw [hunion]
  exact integrableOn_sukosdFisherIntegrand1D_leftTail.union
    ((integrableOn_sukosdFisherIntegrand1D_Ioc hv0_lt (by norm_num)).union
      integrableOn_sukosdFisherIntegrand1D_rightTail)

end RightTailAndGlobalIntegrability

end Papers.arxiv_1801_03055
