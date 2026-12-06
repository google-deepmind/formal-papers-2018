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

public import Papers.arxiv_1801_03055.FisherUniformBound

/-!
# Uniform Tail Score Ratio Bound for the Sükösd SHAPE Mixture near `p = 1/2`

Provides the uniform polynomial tail bound
$(\partial_p g(x, c))^2 / g(x, c) \le 10^{30} (x^{-23/10} + x^{-3})$ for $c \in [1/4, 3/4]$ and
$x > 300$, used by `Papers.arxiv_1801_03055.FisherScore` for dominated convergence in `HasScoreAt`.

## Main declarations

- `sukosdMixturePDF_tail_ratio_le`: uniform polynomial tail bound for $c \in [1/4, 3/4]$ and
  $x > 300$.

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

section TailScoreRatioBound

private lemma sukosdLambda_pos6 : 0 < sukosdLambda := by norm_num[sukosdLambda_def]
private lemma sukosdXi_pos6 : 0 < sukosdXi := by norm_num[sukosdXi_def]
private lemma sukosdSigma_pos6 : 0 < sukosdSigma := by norm_num[sukosdSigma_def]

private lemma unpairedShapePDF_nonneg6 (u : ℝ) : 0 ≤ unpairedShapePDF u :=
  exponentialPDFReal_nonneg sukosdLambda_pos6 u

private lemma pairedShapePDF_nonneg6 (v : ℝ) : 0 ≤ pairedShapePDF v :=
  gevShapePDF_nonneg sukosdSigma_pos6 v

private lemma unpairedShapePDF_eq_exp_of_nonneg6 {u : ℝ} (hu : 0 ≤ u) :
    unpairedShapePDF u = sukosdLambda * Real.exp (-(sukosdLambda * u)) := by
  rw [unpairedShapePDF_def]; unfold exponentialPDFReal gammaPDFReal; simp [hu, Real.Gamma_one]

private lemma unpairedShapePDF_le_two6 (u : ℝ) : unpairedShapePDF u ≤ 2 := by
  by_cases hu : 0 ≤ u
  · rw [unpairedShapePDF_eq_exp_of_nonneg6 hu]
    have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have hexp : Real.exp (-(sukosdLambda * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg sukosdLambda_pos6.le hu))
    nlinarith [sukosdLambda_pos6, hlam, hexp]
  · rw [unpairedShapePDF_def]
    simp [exponentialPDFReal, gammaPDFReal, hu]

private lemma exp_one_le_four6 : Real.exp 1 ≤ 4 := by
  have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 2⁻¹) h1
  calc
    Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
    _ ≤ 2 ^ 2 := by gcongr
    _ = 4 := by norm_num

private lemma measurable_unpairedShapePDF6 : Measurable unpairedShapePDF := by
  rw [unpairedShapePDF_def]; exact measurable_exponentialPDFReal sukosdLambda

private lemma measurable_pairedShapePDF6 : Measurable pairedShapePDF := by
  rw [pairedShapePDF_def]; exact measurable_gevShapePDF sukosdXi sukosdSigma sukosdMu

private lemma sukosdMixturePDF_tail_lower {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) :
    (1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ) ≤ sukosdMixturePDF c x := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  have h1c_v0_neg : (1 - c) * sukosdLeftEndpoint < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hc_ioo.2) hv0_neg
  have hx_gt : (1 - c) * sukosdLeftEndpoint < x := by linarith
  let b : ℝ := x - (1 - c) * sukosdLeftEndpoint
  have hb_gt : x < b := by dsimp only [b]; linarith
  let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
    pairedShapePDF ((x - y) / (1 - c))
  have hg_eq : sukosdMixturePDF c x = ∫ y in Set.Ioc 0 b, K y := by
    rw [sukosdMixturePDF_def, unpairedShapePDF_def, pairedShapePDF_def]
    rw [shapeMixturePDF_eq_setIntegral_Ioo hc_ioo sukosdLambda_pos6 sukosdXi_pos6
      sukosdSigma_pos6, ← integral_Ioc_eq_integral_Ioo]
    rfl
  have hiK_b : IntegrableOn K (Set.Ioc 0 b) := by
    refine (integrableOn_const (C := 16 * 2 * 100)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
        (measurable_pairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
      dsimp only [K]
      have h2_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
      have h3_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) := pairedShapePDF_nonneg6 _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))),
        abs_of_nonneg h2_nn, abs_of_nonneg h3_nn]
      have h1 : 1 / (c * (1 - c)) ≤ 16 := by
        rw [div_le_iff₀ (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))]; nlinarith [hc.1, hc.2]
      have h2 : unpairedShapePDF (y / c) ≤ 2 := unpairedShapePDF_le_two6 _
      have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
      gcongr
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioc 0 b := Set.Ioc_subset_Ioc_right (by linarith)
  have hpt : ∀ y ∈ Set.Ioc (0 : ℝ) 1, (1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ) ≤ K y := by
    intro y hy
    set v := (x - y) / (1 - c)
    have hv_lo : x ≤ v := by
      dsimp only [v]
      rw [le_div_iff₀ (sub_pos.mpr hc_ioo.2)]
      nlinarith [hy.2, hc.1, hx]
    have hv_hi : v ≤ 4 * x := by
      dsimp only [v]
      rw [div_le_iff₀ (sub_pos.mpr hc_ioo.2)]
      nlinarith [hy.1, hc.2, hx]
    set z := 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)
    have hz_eq : z = (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
      rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only [z]
      field_simp [sukosdXi_pos6.ne', sukosdSigma_pos6.ne']; ring
    have hz_pos : 0 < z := by
      rw [hz_eq]
      exact mul_pos (div_pos sukosdXi_pos6 sukosdSigma_pos6) (by linarith)
    have hz_gt1 : 1 < z := by
      rw [hz_eq]; have : 15 ≤ sukosdXi / sukosdSigma := by norm_num [sukosdXi_def, sukosdSigma_def]
      nlinarith
    have hz_hi : z ≤ 80 * x := by
      rw [hz_eq]
      have hξσ : sukosdXi / sukosdSigma ≤ 16 := by norm_num [sukosdXi_def, sukosdSigma_def]
      have hv_sub : v - sukosdLeftEndpoint ≤ 5 * x := by linarith
      have hv_sub_nn : 0 ≤ v - sukosdLeftEndpoint := by linarith
      calc
        (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) ≤ 16 * (5 * x) :=
          mul_le_mul hξσ hv_sub hv_sub_nn (by norm_num)
        _ = 80 * x := by ring
    have hu_le : z ^ (-1 / sukosdXi) ≤ 1 := by
      rw [show (-1 / sukosdXi : ℝ) = -(1 / sukosdXi) by ring, Real.rpow_neg hz_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_lt_rpow hz_gt1 (one_div_pos.mpr sukosdXi_pos6)).le
    have hexp_u : 1 / 4 ≤ Real.exp (-(z ^ (-1 / sukosdXi))) := by
      rw [Real.exp_neg]
      exact (by norm_num : (1 / 4 : ℝ) ≤ (4 : ℝ)⁻¹).trans
        ((inv_anti₀ (Real.exp_pos 1) exp_one_le_four6).trans
          (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hu_le)))
    have hpow_z : (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ) ≤ z ^ (-1 - 1 / sukosdXi) := by
      have h80_half : (1 / 100000 : ℝ) ≤ (80 : ℝ) ^ (-5 / 2 : ℝ) := by
        rw [show (-5 / 2 : ℝ) = -(5 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
          one_div, inv_le_inv₀ (by norm_num) (by positivity)]
        rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 2 ≠ 0 by decide),
          ← Real.rpow_natCast ((80 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
          show (5 / 2 : ℝ) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
      have h80 : (1 / 100000 : ℝ) ≤ (80 : ℝ) ^ (-232 / 100 : ℝ) :=
        h80_half.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      calc
        (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ)
            ≤ (80 : ℝ) ^ (-232 / 100 : ℝ) * x ^ (-232 / 100 : ℝ) := by gcongr
        _ = (80 * x) ^ (-232 / 100 : ℝ) := by
              rw [← Real.mul_rpow (by norm_num) (by linarith)]
        _ ≤ (80 * x) ^ (-1 - 1 / sukosdXi) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [sukosdXi_def])
        _ ≤ z ^ (-1 - 1 / sukosdXi) :=
              Real.rpow_le_rpow_of_nonpos hz_pos hz_hi (by norm_num [sukosdXi_def])
    have hfp_lo : (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ) ≤ pairedShapePDF v := by
      rw [pairedShapePDF_def, gevShapePDF_def]; split_ifs with hpos
      · have h1_nn : 0 ≤ (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ) := by positivity
        calc
          (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ)
              ≤ (20 : ℝ) * ((1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ)) * (1 / 4) := by
                have : 0 ≤ x ^ (-232 / 100 : ℝ) := Real.rpow_nonneg (by linarith) _
                nlinarith
          _ ≤ (1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-(z ^ (-1 / sukosdXi))) := by
                have hsig : 20 ≤ 1 / sukosdSigma := by norm_num [sukosdSigma_def]
                have h2_nn : 0 ≤ (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ) := by positivity
                gcongr
      · exfalso; exact hpos hz_pos
    have hu_lo : 1 / 65536 ≤ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) := by
      have hyc : 0 ≤ y / c := div_nonneg hy.1.le hc_ioo.1.le
      rw [unpairedShapePDF_eq_exp_of_nonneg6 hyc]
      have hexp8 : 1 / 65536 ≤ Real.exp (-(sukosdLambda * (y / c))) := by
        have hpow8 : Real.exp 8 ≤ 65536 := by
          rw [show (8 : ℝ) = (8 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four6 8).trans (by norm_num)
        have h1 : sukosdLambda * (y / c) ≤ 8 := by
          rw [mul_div_assoc', div_le_iff₀ hc_ioo.1]
          have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
          have h2 : sukosdLambda * y ≤ 2 :=
            mul_le_mul hlam hy.2 hy.1.le (by norm_num) |>.trans_eq (by ring)
          linarith [hc.1]
        rw [Real.exp_neg]
        exact (by norm_num : (1 / 65536 : ℝ) ≤ 65536⁻¹).trans
          ((inv_anti₀ (Real.exp_pos 8) hpow8).trans
            (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h1)))
      have hlam_lo : 1 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
      have h1c_ge : 1 ≤ 1 / (c * (1 - c)) := by
        rw [one_le_div (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))]
        nlinarith [hc.1, hc.2]
      calc
        (1 / 65536 : ℝ) ≤ 1 * (1 * (1 / 65536)) := by norm_num
        _ ≤ (1 / (c * (1 - c))) * (sukosdLambda * Real.exp (-(sukosdLambda * (y / c)))) := by
          gcongr
    dsimp only [K]
    have hfp_nn : 0 ≤ (1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ) := by positivity
    calc
      (1 / 10 ^ 12 : ℝ) * x ^ (-232 / 100 : ℝ)
          ≤ (1 / 65536 : ℝ) * ((1 / 100000 : ℝ) * x ^ (-232 / 100 : ℝ)) := by
            have : 0 ≤ x ^ (-232 / 100 : ℝ) := Real.rpow_nonneg (by linarith) _
            nlinarith
      _ ≤ ((1 / (c * (1 - c))) * unpairedShapePDF (y / c)) * pairedShapePDF v := by
            gcongr
  have hconst := setIntegral_const (μ := volume)
    (c := (1 / 10 ^ 12 : ℝ) * x ^ (-232 / 100 : ℝ)) (s := Set.Ioc (0 : ℝ) 1)
  rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    at hconst
  rw [hg_eq]
  have hi_c1 : IntegrableOn (fun _ : ℝ ↦ (1 / 10 ^ 12 : ℝ) * x ^ (-232 / 100 : ℝ))
      (Set.Ioc 0 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  calc
    (1 / 10 ^ 12 : ℝ) * x ^ (-232 / 100 : ℝ)
        = ∫ _ in Set.Ioc (0 : ℝ) 1, (1 / 10 ^ 12 : ℝ) * x ^ (-232 / 100 : ℝ) := hconst.symm
    _ ≤ ∫ y in Set.Ioc (0 : ℝ) 1, K y :=
          setIntegral_mono_on hi_c1 (hiK_b.mono_set hsub) measurableSet_Ioc hpt
    _ ≤ ∫ y in Set.Ioc 0 b, K y :=
          setIntegral_mono_set hiK_b
            (ae_of_all _ fun y ↦ mul_nonneg (mul_nonneg
              (one_div_pos.mpr (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))).le
              (unpairedShapePDF_nonneg6 _)) (pairedShapePDF_nonneg6 _))
            hsub.eventuallySubset

private lemma pairedShapePDF_tail_left_pointwise {c x y : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) (hy : y ∈ Set.Ioc 0 (x / 2)) :
    pairedShapePDF ((x - y) / (1 - c)) ≤ 25 * x ^ (-231 / 100 : ℝ) ∧
    |((x - y) / (1 - c) ^ 2) *
      gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))| ≤
      64 * pairedShapePDF ((x - y) / (1 - c)) := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  set v := (x - y) / (1 - c)
  have hv_lo : (2 / 3) * x ≤ v := by
    dsimp only [v]; rw [le_div_iff₀ (sub_pos.mpr hc_ioo.2)]; nlinarith [hy.2, hc.1, hx]
  set z := 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma)
  have hz_eq : z = (sukosdXi / sukosdSigma) * (v - sukosdLeftEndpoint) := by
    rw [sukosdLeftEndpoint_def, gevLeftEndpoint_def]; dsimp only [z]
    field_simp [sukosdXi_pos6.ne', sukosdSigma_pos6.ne']; ring
  have hz_lo : 10 * x ≤ z := by
    rw [hz_eq]; have : 15 ≤ sukosdXi / sukosdSigma := by norm_num [sukosdXi_def, sukosdSigma_def]
    nlinarith
  have hz_pos : 0 < z := by linarith
  have hz_gt1 : 1 < z := by linarith
  set u := z ^ (-1 / sukosdXi)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hz_pos _
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]
    rw [show (-1 / sukosdXi : ℝ) = -(1 / sukosdXi) by ring, Real.rpow_neg hz_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_lt_rpow hz_gt1 (one_div_pos.mpr sukosdXi_pos6)).le
  have hz_pos' : 0 < 1 + sukosdXi * ((v - sukosdMu) / sukosdSigma) := hz_pos
  have hfp_val : pairedShapePDF v = (1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u) :=
    by rw [pairedShapePDF_def, gevShapePDF_def]; simp only [hz_pos', ↓reduceIte]; rfl
  refine ⟨?_, ?_⟩
  · rw [hfp_val]
    have hpow_le : z ^ (-1 - 1 / sukosdXi) ≤ x ^ (-231 / 100 : ℝ) := by
      calc
        z ^ (-1 - 1 / sukosdXi)
            ≤ (10 * x) ^ (-1 - 1 / sukosdXi) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hz_lo (by norm_num [sukosdXi_def])
        _ ≤ (10 * x) ^ (-231 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [sukosdXi_def])
        _ ≤ x ^ (-231 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    have hsig_le : 1 / sukosdSigma ≤ 25 := by norm_num [sukosdSigma_def]
    have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)
    have hp_nn : 0 ≤ z ^ (-1 - 1 / sukosdXi) := Real.rpow_nonneg hz_pos.le _
    have he_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
    calc
      (1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)
          ≤ 25 * x ^ (-231 / 100 : ℝ) * 1 := by gcongr
      _ = 25 * x ^ (-231 / 100 : ℝ) := mul_one _
  · have hd_val : gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v =
        (-1 / sukosdSigma ^ 2) * z ^ (-1 - 1 / sukosdXi - 1) * Real.exp (-u) *
          ((sukosdXi + 1) - u) := by
      rw [gevShapePDFDeriv_def, gevShapePDF_def]; simp only [hz_pos', ↓reduceIte]
      change (1 / sukosdSigma * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)) *
          ((u - (sukosdXi + 1)) / (sukosdSigma * z)) = _
      have h_sub : -1 - 1 / sukosdXi - 1 = (-1 - 1 / sukosdXi) + (-1) := by ring
      rw [h_sub, Real.rpow_add hz_pos, Real.rpow_neg_one]
      have hσ_ne : sukosdSigma ≠ 0 := sukosdSigma_pos6.ne'
      have hz_ne : z ≠ 0 := hz_pos.ne'
      field_simp [hσ_ne, hz_ne]; ring
    have hz_split : z ^ (-1 - 1 / sukosdXi - 1) = z ^ (-1 - 1 / sukosdXi) * z⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hz_pos, Real.rpow_neg_one]
    have hd_abs : |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v| ≤
        (4 / x) * pairedShapePDF v := by
      have hneg_sig : -1 / sukosdSigma ^ 2 < 0 := by
        rw [neg_div, neg_lt_zero]
        exact one_div_pos.mpr (sq_pos_of_pos sukosdSigma_pos6)
      rw [hd_val, hfp_val, hz_split, abs_mul, abs_mul, abs_mul,
        abs_of_neg hneg_sig,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hz_pos _) (inv_pos.mpr hz_pos)),
        abs_of_pos (Real.exp_pos _),
        show -(-1 / sukosdSigma ^ 2) = (1 / sukosdSigma) * (1 / sukosdSigma) by ring]
      have hfac : |(sukosdXi + 1) - u| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith [sukosdXi_pos6, show sukosdXi ≤ 1 by norm_num [sukosdXi_def]]
      have hσz_lo : x / 2 ≤ sukosdSigma * z := by
        have h1 : sukosdSigma * z = sukosdXi * (v - sukosdLeftEndpoint) := by
          rw [hz_eq]; field_simp [sukosdSigma_pos6.ne']
        have hξ_lo : (3 / 4 : ℝ) ≤ sukosdXi := by norm_num [sukosdXi_def]
        have hv_sub : (2 / 3) * x ≤ v - sukosdLeftEndpoint := by linarith
        rw [h1]
        nlinarith
      have hσz_inv : (sukosdSigma * z)⁻¹ ≤ 2 / x :=
        (inv_anti₀ (by linarith) hσz_lo).trans (by ring_nf; exact le_rfl)
      have h1_nn : 0 ≤ (1 / sukosdSigma) * (z ^ (-1 - 1 / sukosdXi) * z⁻¹) * Real.exp (-u) := by
        positivity [sukosdSigma_pos6, hz_pos]
      have hsig_nn : 0 ≤ 1 / sukosdSigma := by positivity [sukosdSigma_pos6]
      have hzp_nn : 0 ≤ z ^ (-1 - 1 / sukosdXi) := Real.rpow_nonneg hz_pos.le _
      have hexp_nn : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
      calc
        ((1 / sukosdSigma) * (1 / sukosdSigma)) *
            (z ^ (-1 - 1 / sukosdXi) * z⁻¹) * Real.exp (-u) * |(sukosdXi + 1) - u|
            ≤ ((1 / sukosdSigma) * (1 / sukosdSigma)) *
                (z ^ (-1 - 1 / sukosdXi) * z⁻¹) * Real.exp (-u) * 2 :=
              mul_le_mul_of_nonneg_left hfac (mul_nonneg (mul_nonneg (mul_nonneg hsig_nn hsig_nn)
                (mul_nonneg hzp_nn (inv_nonneg.mpr hz_pos.le))) hexp_nn)
        _ = (2 * (sukosdSigma * z)⁻¹) *
              ((1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)) := by
              have hσ_ne : sukosdSigma ≠ 0 := sukosdSigma_pos6.ne'
              have hz_ne : z ≠ 0 := hz_pos.ne'
              field_simp [hσ_ne, hz_ne]
        _ ≤ (2 * (2 / x)) * ((1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)) := by
              gcongr
        _ = (4 / x) * ((1 / sukosdSigma) * z ^ (-1 - 1 / sukosdXi) * Real.exp (-u)) := by ring
    have hv_hi : |(x - y) / (1 - c) ^ 2| ≤ 16 * x := by
      have h1c_sq : (1 / 16 : ℝ) ≤ (1 - c) ^ 2 := by nlinarith [hc.2]
      rw [abs_of_nonneg (div_nonneg (by linarith [hy.2]) (sq_nonneg _)),
        div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hc_ioo.2))]
      nlinarith [hy.1, hx, h1c_sq]
    rw [abs_mul]
    have hfp_nn : 0 ≤ pairedShapePDF v := pairedShapePDF_nonneg6 v
    calc
      |(x - y) / (1 - c) ^ 2| * |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu v|
          ≤ (16 * x) * ((4 / x) * pairedShapePDF v) := by gcongr
      _ = 64 * pairedShapePDF v := by
          have hx_ne : x ≠ 0 := by linarith
          field_simp [hx_ne]
          ring

private lemma sukosdMixturePDFDeriv_tail_left_le {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) :
    |((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioc 0 (x / 2),
        unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
      (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
        ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
          pairedShapePDF ((x - y) / (1 - c))) +
      (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
        unpairedShapePDF (y / c) *
          (((x - y) / (1 - c) ^ 2) *
            gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))| ≤
    200000 * x ^ (-231 / 100 : ℝ) := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h_un_int : (∫ y in Set.Ioc 0 (x / 2), unpairedShapePDF (y / c)) ≤ 1 := by
    have hi_ioi : IntegrableOn (fun y : ℝ ↦ sukosdLambda * Real.exp (-(sukosdLambda / c * y)))
        (Set.Ioi 0) :=
      (integral_Ioi_exp_neg_mul (div_pos sukosdLambda_pos6 hc_ioo.1)).1.const_mul sukosdLambda
    have h_eq_u : ∀ y ∈ Set.Ioc 0 (x / 2),
        unpairedShapePDF (y / c) = sukosdLambda * Real.exp (-(sukosdLambda / c * y)) := by
      intro y hy
      have hyc : 0 ≤ y / c := div_nonneg hy.1.le hc_ioo.1.le
      rw [unpairedShapePDF_eq_exp_of_nonneg6 hyc]
      congr 2; ring
    have h_val : (∫ y in Set.Ioi (0 : ℝ),
        sukosdLambda * Real.exp (-(sukosdLambda / c * y))) = c := by
      rw [integral_const_mul,
        (integral_Ioi_exp_neg_mul (α := sukosdLambda / c)
          (div_pos sukosdLambda_pos6 hc_ioo.1) (a := 0)).2]
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
      field_simp [sukosdLambda_pos6.ne', hc_ioo.1.ne']
    calc
      ∫ y in Set.Ioc 0 (x / 2), unpairedShapePDF (y / c)
          = ∫ y in Set.Ioc 0 (x / 2), sukosdLambda * Real.exp (-(sukosdLambda / c * y)) :=
            setIntegral_congr_fun measurableSet_Ioc h_eq_u
      _ ≤ ∫ y in Set.Ioi (0 : ℝ), sukosdLambda * Real.exp (-(sukosdLambda / c * y)) :=
            setIntegral_mono_set hi_ioi (ae_of_all _ fun y ↦ by positivity [sukosdLambda_pos6])
              Set.Ioc_subset_Ioi_self.eventuallySubset
      _ = c := h_val
      _ ≤ 1 := hc_ioo.2.le
  have h_yun_int :
      (∫ y in Set.Ioc 0 (x / 2), (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) ≤ 16 := by
    have ha_pos : 0 < sukosdLambda / (2 * c) := div_pos sukosdLambda_pos6 (by linarith [hc_ioo.1])
    have hi_ioi : IntegrableOn (fun y : ℝ ↦ (4 / c) * Real.exp (-(sukosdLambda / (2 * c) * y)))
        (Set.Ioi 0) :=
      (integral_Ioi_exp_neg_mul ha_pos).1.const_mul (4 / c)
    have h_pt_y : ∀ y ∈ Set.Ioc 0 (x / 2),
        (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c) ≤
          (4 / c) * Real.exp (-(sukosdLambda / (2 * c) * y)) := by
      intro y hy
      have hyc : 0 ≤ y / c := div_nonneg hy.1.le hc_ioo.1.le
      rw [unpairedShapePDF_eq_exp_of_nonneg6 hyc]
      set t := sukosdLambda * y / (2 * c)
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity [sukosdLambda_pos6, hc_ioo.1, hy.1]
      have ht_exp : t ≤ Real.exp t := (by linarith : t ≤ t + 1).trans (Real.add_one_le_exp t)
      have h_alg : (sukosdLambda * y / c ^ 2) *
          (sukosdLambda * Real.exp (-(sukosdLambda * (y / c)))) =
          (2 * sukosdLambda / c) * (t * Real.exp (-t)) * Real.exp (-t) := by
        have h_exp_split :
            Real.exp (-(sukosdLambda * (y / c))) = Real.exp (-t) * Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
        rw [h_exp_split]; dsimp only [t]; field_simp [hc_ioo.1.ne']
      rw [h_alg]
      have hte1 : t * Real.exp (-t) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]; exact ht_exp
      have hlam2 : 2 * sukosdLambda / c ≤ 4 / c := by
        have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
        exact div_le_div_of_nonneg_right (by linarith) hc_ioo.1.le
      have he_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have hte_nn : 0 ≤ t * Real.exp (-t) := mul_nonneg ht_nn he_nn
      have h4c_nn : 0 ≤ 4 / c := div_nonneg (by norm_num) hc_ioo.1.le
      calc
        (2 * sukosdLambda / c) * (t * Real.exp (-t)) * Real.exp (-t)
            ≤ (4 / c) * 1 * Real.exp (-t) := by gcongr
        _ = (4 / c) * Real.exp (-(sukosdLambda / (2 * c) * y)) := by
            dsimp only [t]; ring_nf
    have hi_lhs : IntegrableOn (fun y : ℝ ↦ (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c))
        (Set.Ioc 0 (x / 2)) := by
      refine (hi_ioi.mono_set Set.Ioc_subset_Ioi_self).mono' ?_ ?_
      · exact ((by fun_prop : Measurable fun y : ℝ ↦ sukosdLambda * y / c ^ 2).mul
          (measurable_unpairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity [sukosdLambda_pos6, hy.1])
          (unpairedShapePDF_nonneg6 _))]
        exact h_pt_y y hy
    have h_val : (∫ y in Set.Ioi (0 : ℝ), (4 / c) * Real.exp (-(sukosdLambda / (2 * c) * y))) =
        8 / sukosdLambda := by
      rw [integral_const_mul,
        (integral_Ioi_exp_neg_mul (α := sukosdLambda / (2 * c)) ha_pos (a := 0)).2]
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
      field_simp [sukosdLambda_pos6.ne', hc_ioo.1.ne']; ring
    calc
      ∫ y in Set.Ioc 0 (x / 2), (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)
          ≤ ∫ y in Set.Ioc 0 (x / 2), (4 / c) * Real.exp (-(sukosdLambda / (2 * c) * y)) :=
            setIntegral_mono_on hi_lhs (hi_ioi.mono_set Set.Ioc_subset_Ioi_self)
              measurableSet_Ioc h_pt_y
      _ ≤ ∫ y in Set.Ioi (0 : ℝ), (4 / c) * Real.exp (-(sukosdLambda / (2 * c) * y)) :=
            setIntegral_mono_set hi_ioi (ae_of_all _ fun y ↦ by positivity [hc_ioo.1])
              Set.Ioc_subset_Ioi_self.eventuallySubset
      _ = 8 / sukosdLambda := h_val
      _ ≤ 16 := by
            rw [div_le_iff₀ sukosdLambda_pos6]
            norm_num [sukosdLambda_def]
  have hi_u : IntegrableOn (fun y : ℝ ↦ unpairedShapePDF (y / c)) (Set.Ioc 0 (x / 2)) := by
    refine (integrableOn_const (C := (2 : ℝ))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact (measurable_unpairedShapePDF6.comp (by fun_prop)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (unpairedShapePDF_nonneg6 _)]
      exact unpairedShapePDF_le_two6 (y / c)
  have hi_yu : IntegrableOn (fun y : ℝ ↦ (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c))
      (Set.Ioc 0 (x / 2)) := by
    refine (hi_u.const_mul (sukosdLambda * (x / 2) / c ^ 2)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun y : ℝ ↦ sukosdLambda * y / c ^ 2).mul
        (measurable_unpairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity [sukosdLambda_pos6, hy.1])
        (unpairedShapePDF_nonneg6 _))]
      have h1 : sukosdLambda * y / c ^ 2 ≤ sukosdLambda * (x / 2) / c ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 sukosdLambda_pos6.le)
          (sq_nonneg c)
      exact mul_le_mul_of_nonneg_right h1 (unpairedShapePDF_nonneg6 _)
  have hi1 : IntegrableOn (fun y : ℝ ↦
      unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc 0 (x / 2)) := by
    refine (hi_u.const_mul 100).mono' ?_ ?_
    · exact ((measurable_unpairedShapePDF6.comp (by fun_prop)).mul
        (measurable_pairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
      have hu_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu_nn (pairedShapePDF_nonneg6 _))]
      have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
      linarith [mul_le_mul_of_nonneg_left h3 hu_nn]
  have hi2 : IntegrableOn (fun y : ℝ ↦
      ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
        pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc 0 (x / 2)) := by
    refine (hi_yu.const_mul 100).mono' ?_ ?_
    · exact (((by fun_prop : Measurable fun y : ℝ ↦ sukosdLambda * y / c ^ 2).mul
        (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
        (measurable_pairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hyu_nn : 0 ≤ (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c) :=
        mul_nonneg (by positivity [sukosdLambda_pos6, hy.1]) (unpairedShapePDF_nonneg6 _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hyu_nn (pairedShapePDF_nonneg6 _))]
      have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
      linarith [mul_le_mul_of_nonneg_left h3 hyu_nn]
  have hi3 : IntegrableOn (fun y : ℝ ↦
      unpairedShapePDF (y / c) *
        (((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))
      (Set.Ioc 0 (x / 2)) := by
    refine (hi_u.const_mul (64 * 100)).mono' ?_ ?_
    · exact ((measurable_unpairedShapePDF6.comp (by fun_prop)).mul
        ((by fun_prop : Measurable fun y : ℝ ↦ (x - y) / (1 - c) ^ 2).mul
          (measurable_gevShapePDFDeriv''.comp (by fun_prop)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hu_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn]
      have h3 : |((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))| ≤ 64 * 100 := by
        have hpt := pairedShapePDF_tail_left_pointwise hc hx hy
        calc
          _ ≤ 64 * pairedShapePDF ((x - y) / (1 - c)) := hpt.2
          _ ≤ 64 * 100 := mul_le_mul_of_nonneg_left (pairedShapePDF_le_100 _) (by norm_num)
      exact (mul_le_mul_of_nonneg_left h3 hu_nn).trans_eq (mul_comm _ _)
  have h_int1 : (∫ y in Set.Ioc 0 (x / 2),
      unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) ≤
      25 * x ^ (-231 / 100 : ℝ) := by
    calc
      ∫ y in Set.Ioc 0 (x / 2), unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))
          ≤ ∫ y in Set.Ioc 0 (x / 2), (25 * x ^ (-231 / 100 : ℝ)) * unpairedShapePDF (y / c) := by
            refine setIntegral_mono_on hi1 (hi_u.const_mul _) measurableSet_Ioc fun y hy ↦ ?_
            have hu_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
            linarith [mul_le_mul_of_nonneg_left (pairedShapePDF_tail_left_pointwise hc hx hy).1
              hu_nn]
      _ = (25 * x ^ (-231 / 100 : ℝ)) * ∫ y in Set.Ioc 0 (x / 2), unpairedShapePDF (y / c) :=
            integral_const_mul _ _
      _ ≤ (25 * x ^ (-231 / 100 : ℝ)) * 1 := by
            have : 0 ≤ 25 * x ^ (-231 / 100 : ℝ) := by positivity
            gcongr
      _ = 25 * x ^ (-231 / 100 : ℝ) := mul_one _
  have h_int2 : (∫ y in Set.Ioc 0 (x / 2),
      ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
        pairedShapePDF ((x - y) / (1 - c))) ≤
      400 * x ^ (-231 / 100 : ℝ) := by
    calc
      ∫ y in Set.Ioc 0 (x / 2),
          ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c))
          ≤ ∫ y in Set.Ioc 0 (x / 2),
              (25 * x ^ (-231 / 100 : ℝ)) *
                ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) := by
            refine setIntegral_mono_on hi2 (hi_yu.const_mul _) measurableSet_Ioc fun y hy ↦ ?_
            have hyu_nn : 0 ≤ (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c) :=
              mul_nonneg (by positivity [sukosdLambda_pos6, hy.1]) (unpairedShapePDF_nonneg6 _)
            linarith [mul_le_mul_of_nonneg_left (pairedShapePDF_tail_left_pointwise hc hx hy).1
              hyu_nn]
      _ = (25 * x ^ (-231 / 100 : ℝ)) *
            ∫ y in Set.Ioc 0 (x / 2), (sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c) :=
            integral_const_mul _ _
      _ ≤ (25 * x ^ (-231 / 100 : ℝ)) * 16 := by
            have : 0 ≤ 25 * x ^ (-231 / 100 : ℝ) := by positivity
            gcongr
      _ = 400 * x ^ (-231 / 100 : ℝ) := by ring
  have h_int3 : |∫ y in Set.Ioc 0 (x / 2),
      unpairedShapePDF (y / c) *
        (((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))| ≤
      1600 * x ^ (-231 / 100 : ℝ) := by
    have hnorm_le :
        |∫ y in Set.Ioc 0 (x / 2),
            unpairedShapePDF (y / c) *
              (((x - y) / (1 - c) ^ 2) *
                gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))| ≤
          ∫ y in Set.Ioc 0 (x / 2),
            |unpairedShapePDF (y / c) *
              (((x - y) / (1 - c) ^ 2) *
                gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))| := by
      have h1 := norm_integral_le_integral_norm
        (fun y ↦ unpairedShapePDF (y / c) *
          (((x - y) / (1 - c) ^ 2) *
            gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))
        (μ := volume.restrict (Set.Ioc 0 (x / 2)))
      simp only [Real.norm_eq_abs] at h1
      exact h1
    calc
      |∫ y in Set.Ioc 0 (x / 2),
          unpairedShapePDF (y / c) *
            (((x - y) / (1 - c) ^ 2) *
              gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))|
          ≤ ∫ y in Set.Ioc 0 (x / 2),
              |unpairedShapePDF (y / c) *
                (((x - y) / (1 - c) ^ 2) *
                  gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))| :=
            hnorm_le
      _ ≤ ∫ y in Set.Ioc 0 (x / 2),
            (1600 * x ^ (-231 / 100 : ℝ)) * unpairedShapePDF (y / c) := by
            refine setIntegral_mono_on hi3.norm
              (hi_u.const_mul (1600 * x ^ (-231 / 100 : ℝ))) measurableSet_Ioc fun y hy ↦ ?_
            have hu_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
            rw [abs_mul, abs_of_nonneg hu_nn]
            have h3 : |((x - y) / (1 - c) ^ 2) *
                gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))| ≤
                1600 * x ^ (-231 / 100 : ℝ) := by
              have hpt := pairedShapePDF_tail_left_pointwise hc hx hy
              calc
                _ ≤ 64 * pairedShapePDF ((x - y) / (1 - c)) := hpt.2
                _ ≤ 64 * (25 * x ^ (-231 / 100 : ℝ)) :=
                      mul_le_mul_of_nonneg_left hpt.1 (by norm_num)
                _ = 1600 * x ^ (-231 / 100 : ℝ) := by ring
            exact (mul_le_mul_of_nonneg_left h3 hu_nn).trans_eq (mul_comm _ _)
      _ = (1600 * x ^ (-231 / 100 : ℝ)) * ∫ y in Set.Ioc 0 (x / 2), unpairedShapePDF (y / c) :=
            integral_const_mul _ _
      _ ≤ (1600 * x ^ (-231 / 100 : ℝ)) * 1 := by
            have : 0 ≤ 1600 * x ^ (-231 / 100 : ℝ) := by positivity
            gcongr
      _ = 1600 * x ^ (-231 / 100 : ℝ) := mul_one _
  have hc1 : |(2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)| ≤ 256 := by
    have hc1c : (3 / 16 : ℝ) ≤ c * (1 - c) := by nlinarith [hc.1, hc.2]
    have hc1c_sq : (9 / 256 : ℝ) ≤ c ^ 2 * (1 - c) ^ 2 := by nlinarith
    rw [abs_div,
      abs_of_pos (mul_pos (sq_pos_of_pos hc_ioo.1) (sq_pos_of_pos (sub_pos.mpr hc_ioo.2))),
      div_le_iff₀ (mul_pos (sq_pos_of_pos hc_ioo.1) (sq_pos_of_pos (sub_pos.mpr hc_ioo.2))), abs_le]
    constructor <;> linarith [hc.1, hc.2, hc1c_sq]
  have hc2 : |1 / (c * (1 - c))| ≤ 16 := by
    rw [abs_of_pos (one_div_pos.mpr (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))),
      div_le_iff₀ (mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2))]
    nlinarith [hc.1, hc.2]
  have hi1_nn : 0 ≤ ∫ y in Set.Ioc 0 (x / 2),
      unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)) :=
    setIntegral_nonneg measurableSet_Ioc fun y _ ↦
      mul_nonneg (unpairedShapePDF_nonneg6 _) (pairedShapePDF_nonneg6 _)
  have hi2_nn : 0 ≤ ∫ y in Set.Ioc 0 (x / 2),
      ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
        pairedShapePDF ((x - y) / (1 - c)) :=
    setIntegral_nonneg measurableSet_Ioc fun y hy ↦
      mul_nonneg (mul_nonneg (by positivity [sukosdLambda_pos6, hy.1]) (unpairedShapePDF_nonneg6 _))
        (pairedShapePDF_nonneg6 _)
  let A1 := ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioc 0 (x / 2),
      unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)))
  let A2 := (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
      ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
        pairedShapePDF ((x - y) / (1 - c)))
  let A3 := (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
      unpairedShapePDF (y / c) *
        (((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))
  have h_tri : |A1 + A2 + A3| ≤ |A1| + |A2| + |A3| :=
    (abs_add_le (A1 + A2) A3).trans (add_le_add (abs_add_le A1 A2) le_rfl)
  dsimp only [A1, A2, A3] at h_tri
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hi1_nn, abs_of_nonneg hi2_nn] at h_tri
  have hx_nn : 0 ≤ x ^ (-231 / 100 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc
    |((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioc 0 (x / 2),
          unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
        (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
          ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c))) +
        (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
          unpairedShapePDF (y / c) *
            (((x - y) / (1 - c) ^ 2) *
              gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))|
        ≤ |(2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)| * (∫ y in Set.Ioc 0 (x / 2),
            unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
          |1 / (c * (1 - c))| * (∫ y in Set.Ioc 0 (x / 2),
            ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
              pairedShapePDF ((x - y) / (1 - c))) +
          |1 / (c * (1 - c))| * |∫ y in Set.Ioc 0 (x / 2),
            unpairedShapePDF (y / c) *
              (((x - y) / (1 - c) ^ 2) *
                gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))| := h_tri
    _ ≤ 256 * (25 * x ^ (-231 / 100 : ℝ)) + 16 * (400 * x ^ (-231 / 100 : ℝ)) +
          16 * (1600 * x ^ (-231 / 100 : ℝ)) := by gcongr
    _ = 38400 * x ^ (-231 / 100 : ℝ) := by ring
    _ ≤ 200000 * x ^ (-231 / 100 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hx_nn

private lemma tail_right_K_integrable {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) :
    let b := x - (1 - c) * sukosdLeftEndpoint
    IntegrableOn (fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
      pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc (x / 2) b) := by
  intro b
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hc1c_pos : 0 < c * (1 - c) := mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)
  refine (integrableOn_const (C := 16 * 2 * 100)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
  · exact ((measurable_const.mul (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
      (measurable_pairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
    have h2_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
    have h3_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) := pairedShapePDF_nonneg6 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc1c_pos),
      abs_of_nonneg h2_nn, abs_of_nonneg h3_nn]
    have h1 : 1 / (c * (1 - c)) ≤ 16 := by
      rw [div_le_iff₀ hc1c_pos]; nlinarith [hc.1, hc.2]
    have h2 : unpairedShapePDF (y / c) ≤ 2 := unpairedShapePDF_le_two6 _
    have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
    have h1_nn : 0 ≤ 1 / (c * (1 - c)) := (one_div_pos.mpr hc1c_pos).le
    gcongr

private lemma tail_right_K_exp_bound {c x y : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x)
    (hy : y ∈ Set.Ioc (x / 2) (x - (1 - c) * sukosdLeftEndpoint)) :
    (1 / (c * (1 - c))) * unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)) ≤
      3200 * Real.exp (-(2 / 3) * x) := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hc1c_pos : 0 < c * (1 - c) := mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)
  have hyc : 0 ≤ y / c := div_nonneg (by linarith [hy.1]) hc_ioo.1.le
  have h1 : 1 / (c * (1 - c)) ≤ 16 := by
    rw [div_le_iff₀ hc1c_pos]; nlinarith [hc.1, hc.2]
  have h2 : unpairedShapePDF (y / c) ≤ 2 * Real.exp (-(2 / 3) * x) := by
    rw [unpairedShapePDF_eq_exp_of_nonneg6 hyc]
    have hlam_lo : 1 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
    have hlam_hi : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have hexp : -(sukosdLambda * (y / c)) ≤ -(2 / 3) * x := by
      have : (2 / 3) * x ≤ sukosdLambda * (y / c) := by
        rw [mul_div_assoc', le_div_iff₀ hc_ioo.1]
        nlinarith [hy.1, hc.2, hlam_lo]
      linarith
    have h_le := Real.exp_le_exp.mpr hexp
    have he_nn : 0 ≤ Real.exp (-(sukosdLambda * (y / c))) := (Real.exp_pos _).le
    gcongr
  have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
  have h1_nn : 0 ≤ 1 / (c * (1 - c)) := (one_div_pos.mpr hc1c_pos).le
  have h2_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
  have h3_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) := pairedShapePDF_nonneg6 _
  have he23_nn : 0 ≤ Real.exp (-(2 / 3) * x) := (Real.exp_pos _).le
  calc
    (1 / (c * (1 - c))) * unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))
        ≤ 16 * (2 * Real.exp (-(2 / 3) * x)) * 100 := by gcongr
    _ = 3200 * Real.exp (-(2 / 3) * x) := by ring

private lemma tail_right_coeff_parts {c x y : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x)
    (hy : y ∈ Set.Ioc (x / 2) (x - (1 - c) * sukosdLeftEndpoint)) :
    |(2 * c - 1) / (c * (1 - c))| ≤ 16 ∧
      |sukosdLambda * y / c ^ 2| ≤ 40 * x ∧
      |1 / (1 - c)| ≤ 4 ∧
      |sukosdLambda * (x - y) / (c * (1 - c))| ≤ 40 * x := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hc1c_pos : 0 < c * (1 - c) := mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  have hb_le : x - (1 - c) * sukosdLeftEndpoint ≤ x + 1 := by nlinarith [hc.1, hc.2, hv0_lo]
  have hc1 : |(2 * c - 1) / (c * (1 - c))| ≤ 16 := by
    rw [abs_div, abs_of_pos hc1c_pos, div_le_iff₀ hc1c_pos, abs_le]
    constructor <;> nlinarith [hc.1, hc.2]
  have hc2 : |sukosdLambda * y / c ^ 2| ≤ 40 * x := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg sukosdLambda_pos6.le (by linarith [hy.1]))
      (sq_nonneg c)), div_le_iff₀ (sq_pos_of_pos hc_ioo.1)]
    have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have hc2_lo : (1 / 16 : ℝ) ≤ c ^ 2 := by nlinarith [hc.1]
    have hy_le : y ≤ (5 / 4) * x := by linarith [hy.2, hb_le, hx]
    have h2x : sukosdLambda * y ≤ (5 / 2) * x := by
      calc
        sukosdLambda * y ≤ 2 * ((5 / 4) * x) :=
          mul_le_mul hlam hy_le (by linarith [hy.1]) (by norm_num)
        _ = (5 / 2) * x := by ring
    nlinarith [hc2_lo, hx]
  have hc3 : |1 / (1 - c)| ≤ 4 := by
    rw [abs_of_pos (one_div_pos.mpr (sub_pos.mpr hc_ioo.2)),
      div_le_iff₀ (sub_pos.mpr hc_ioo.2)]
    linarith [hc.2]
  have hc4 : |sukosdLambda * (x - y) / (c * (1 - c))| ≤ 40 * x := by
    have hc1c : (1 / 16 : ℝ) ≤ c * (1 - c) := by nlinarith [hc.1, hc.2]
    have hxy : |x - y| ≤ x := abs_le.mpr ⟨by linarith [hy.2, hb_le], by linarith [hy.1]⟩
    have hlam : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    rw [abs_div, abs_of_pos hc1c_pos, div_le_iff₀ hc1c_pos, abs_mul,
      abs_of_pos sukosdLambda_pos6]
    have h2x : sukosdLambda * |x - y| ≤ 2 * x :=
      (mul_le_mul hlam hxy (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    nlinarith [hc1c, hx]
  exact ⟨hc1, hc2, hc3, hc4⟩

private noncomputable def tailRightDeriv (c x : ℝ) : ℝ :=
  let b := x - (1 - c) * sukosdLeftEndpoint
  ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioc (x / 2) b,
      unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
    (1 / (c * (1 - c))) * (∫ y in Set.Ioc (x / 2) b,
      ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
        pairedShapePDF ((x - y) / (1 - c))) +
    (1 / (c * (1 - c))) * (∫ y in Set.Ioc (x / 2) b,
      unpairedShapePDF (y / c) *
        (((x - y) / (1 - c) ^ 2) *
          gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))

private lemma tail_right_split_eq {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) :
    let b := x - (1 - c) * sukosdLeftEndpoint
    let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
      pairedShapePDF ((x - y) / (1 - c))
    IntegrableOn (fun y ↦ ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2) * K y)
        (Set.Ioc (x / 2) b) ∧
      IntegrableOn (fun y ↦ (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y)
        (Set.Ioc (x / 2) b) ∧
      tailRightDeriv c x =
      ((x - x / 2) / (c * (1 - c) ^ 2)) *
        unpairedShapePDF ((x / 2) / c) * pairedShapePDF ((x - x / 2) / (1 - c)) +
      ∫ y in Set.Ioc (x / 2) b,
        ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y := by
  intro b K
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_ioo.2
  have hc1c_pos : 0 < c * (1 - c) := mul_pos hc_ioo.1 h1c_pos
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hm_lt_b : x / 2 < b := by dsimp only [b]; nlinarith [hc.2, hv0_neg]
  have hiK_mb : IntegrableOn K (Set.Ioc (x / 2) b) := tail_right_K_integrable hc
  have h100x_nn : 0 ≤ 100 * x := by linarith
  have hi_lin : IntegrableOn (fun y ↦
      ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2) * K y) (Set.Ioc (x / 2) b) := by
    refine (hiK_mb.const_mul (100 * x)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun y : ℝ ↦
        (2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2).mul
        ((measurable_const.mul (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
          (measurable_pairedShapePDF6.comp (by fun_prop)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hK_nn : 0 ≤ K y := mul_nonneg (mul_nonneg (one_div_pos.mpr hc1c_pos).le
        (unpairedShapePDF_nonneg6 _)) (pairedShapePDF_nonneg6 _)
      obtain ⟨hc1, hc2, _, _⟩ := tail_right_coeff_parts hc hx hy
      have hsum : |(2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2| ≤ 100 * x :=
        (abs_add_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_right hsum hK_nn
  have hi_sub : IntegrableOn (fun y ↦
      (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y) (Set.Ioc (x / 2) b) := by
    refine (hiK_mb.const_mul (100 * x)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun y : ℝ ↦
        1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))).mul
        ((measurable_const.mul (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
          (measurable_pairedShapePDF6.comp (by fun_prop)))).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hK_nn : 0 ≤ K y := mul_nonneg (mul_nonneg (one_div_pos.mpr hc1c_pos).le
        (unpairedShapePDF_nonneg6 _)) (pairedShapePDF_nonneg6 _)
      obtain ⟨_, _, hc3, hc4⟩ := tail_right_coeff_parts hc hx hy
      have hsum : |1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))| ≤ 100 * x :=
        (abs_add_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn]
      exact mul_le_mul_of_nonneg_right hsum hK_nn
  have h_t12 :
      ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioc (x / 2) b,
        unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
      (1 / (c * (1 - c))) * (∫ y in Set.Ioc (x / 2) b,
        ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
          pairedShapePDF ((x - y) / (1 - c))) =
      ∫ y in Set.Ioc (x / 2) b, ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2) * K y :=
    by
    have h1c_ne : 1 - c ≠ 0 := h1c_pos.ne'
    have hi1 : IntegrableOn (fun y ↦
        ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) *
          (unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))))
        (Set.Ioc (x / 2) b) := by
      refine (hiK_mb.const_mul ((2 * c - 1) / (c * (1 - c)))).congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [K]; field_simp [hc_ioo.1.ne', h1c_ne]
    have hi2 : IntegrableOn (fun y ↦
        (1 / (c * (1 - c))) *
          (((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c)))) (Set.Ioc (x / 2) b) := by
      refine (hiK_mb.const_mul (sukosdLambda * b / c ^ 2)).mono' ?_ ?_
      · exact (measurable_const.mul
          (((by fun_prop : Measurable fun y : ℝ ↦ sukosdLambda * y / c ^ 2).mul
            (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
            (measurable_pairedShapePDF6.comp (by fun_prop)))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
        have hK_nn : 0 ≤ K y := mul_nonneg (mul_nonneg (one_div_pos.mpr hc1c_pos).le
          (unpairedShapePDF_nonneg6 _)) (pairedShapePDF_nonneg6 _)
        have heq : (1 / (c * (1 - c))) *
            (((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
              pairedShapePDF ((x - y) / (1 - c))) = (sukosdLambda * y / c ^ 2) * K y := by
          dsimp only [K]; ring
        rw [heq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (div_nonneg (mul_nonneg sukosdLambda_pos6.le (by linarith [hy.1])) (sq_nonneg c)) hK_nn)]
        have hle : sukosdLambda * y / c ^ 2 ≤ sukosdLambda * b / c ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 sukosdLambda_pos6.le)
            (sq_nonneg c)
        exact mul_le_mul_of_nonneg_right hle hK_nn
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    dsimp only [K]; field_simp [hc_ioo.1.ne', h1c_ne]
  have hibp := sukosdMixturePDFDeriv_ibp hc_ioo (by positivity : (0 : ℝ) ≤ x / 2) hm_lt_b
  dsimp only at hibp
  have h_t3 :
      (1 / (c * (1 - c))) * (∫ y in Set.Ioc (x / 2) b,
        unpairedShapePDF (y / c) *
          (((x - y) / (1 - c) ^ 2) *
            gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))) =
      ((x - x / 2) / (c * (1 - c) ^ 2)) *
        unpairedShapePDF ((x / 2) / c) * pairedShapePDF ((x - x / 2) / (1 - c)) -
      ∫ y in Set.Ioc (x / 2) b, (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y := by
    rw [← integral_const_mul]
    exact hibp
  have h_comb :
      (∫ y in Set.Ioc (x / 2) b, ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2) * K y) -
      (∫ y in Set.Ioc (x / 2) b, (1 / (1 - c) + sukosdLambda * (x - y) / (c * (1 - c))) * K y) =
      ∫ y in Set.Ioc (x / 2) b,
        ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y := by
    rw [← integral_sub hi_lin hi_sub]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    ring
  refine ⟨hi_lin, hi_sub, ?_⟩
  dsimp only [tailRightDeriv]
  rw [h_t12, h_t3, ← h_comb]; ring

private lemma tail_right_m_bound {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) :
    |((x - x / 2) / (c * (1 - c) ^ 2)) *
      unpairedShapePDF ((x / 2) / c) * pairedShapePDF ((x - x / 2) / (1 - c))| ≤
      100000 * x ^ 2 * Real.exp (-(2 / 3) * x) := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hu_nn : 0 ≤ unpairedShapePDF ((x / 2) / c) := unpairedShapePDF_nonneg6 _
  have hfp_nn : 0 ≤ pairedShapePDF ((x - x / 2) / (1 - c)) := pairedShapePDF_nonneg6 _
  rw [abs_mul, abs_mul, abs_of_nonneg hu_nn, abs_of_nonneg hfp_nn]
  have hc1 : |(x - x / 2) / (c * (1 - c) ^ 2)| ≤ 500 * x := by
    have hc1c2 : (1 / 64 : ℝ) ≤ c * (1 - c) ^ 2 := by nlinarith [hc.1, hc.2]
    rw [abs_of_nonneg (div_nonneg (by linarith)
      (mul_pos hc_ioo.1 (sq_pos_of_pos (sub_pos.mpr hc_ioo.2))).le),
      div_le_iff₀ (mul_pos hc_ioo.1 (sq_pos_of_pos (sub_pos.mpr hc_ioo.2)))]
    nlinarith [hx, hc1c2]
  have hu_m : unpairedShapePDF ((x / 2) / c) ≤ 2 * Real.exp (-(2 / 3) * x) := by
    have hmc : 0 ≤ (x / 2) / c := div_nonneg (by linarith) hc_ioo.1.le
    rw [unpairedShapePDF_eq_exp_of_nonneg6 hmc]
    have hlam_lo : 1 ≤ sukosdLambda := by norm_num [sukosdLambda_def]
    have hlam_hi : sukosdLambda ≤ 2 := by norm_num [sukosdLambda_def]
    have hexp : -(sukosdLambda * ((x / 2) / c)) ≤ -(2 / 3) * x := by
      have : (2 / 3) * x ≤ sukosdLambda * ((x / 2) / c) := by
        rw [mul_div_assoc', le_div_iff₀ hc_ioo.1]
        nlinarith [hc.2, hlam_lo, hx]
      linarith
    have h_le := Real.exp_le_exp.mpr hexp
    have he_nn : 0 ≤ Real.exp (-(sukosdLambda * ((x / 2) / c))) := (Real.exp_pos _).le
    gcongr
  have hfp_m := pairedShapePDF_le_100 ((x - x / 2) / (1 - c))
  have hx_sq : x ≤ x ^ 2 := by nlinarith [hx]
  have he_nn : 0 ≤ Real.exp (-(2 / 3) * x) := (Real.exp_pos _).le
  calc
    |(x - x / 2) / (c * (1 - c) ^ 2)| *
        unpairedShapePDF ((x / 2) / c) * pairedShapePDF ((x - x / 2) / (1 - c))
        ≤ (500 * x) * (2 * Real.exp (-(2 / 3) * x)) * 100 := by gcongr
    _ = 100000 * x * Real.exp (-(2 / 3) * x) := by ring
    _ ≤ 100000 * x ^ 2 * Real.exp (-(2 / 3) * x) := by gcongr

private lemma sukosdMixturePDFDeriv_tail_right_le {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) :
    |tailRightDeriv c x| ≤ 10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x) := by
  let b := x - (1 - c) * sukosdLeftEndpoint
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hc1c_pos : 0 < c * (1 - c) := mul_pos hc_ioo.1 (sub_pos.mpr hc_ioo.2)
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  have hb_le : b ≤ x + 1 := by dsimp only [b]; nlinarith [hc.1, hc.2, hv0_lo]
  have hm_lt_b : x / 2 < b := by dsimp only [b]; nlinarith [hc.2, hv0_neg]
  let K : ℝ → ℝ := fun y ↦ (1 / (c * (1 - c))) * unpairedShapePDF (y / c) *
    pairedShapePDF ((x - y) / (1 - c))
  obtain ⟨hi_lin, hi_sub, h_total_eq⟩ := tail_right_split_eq hc hx
  have hbnd_m := tail_right_m_bound hc hx
  have hbnd_int :
      |∫ y in Set.Ioc (x / 2) b,
        ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| ≤
      640000 * x ^ 2 * Real.exp (-(2 / 3) * x) := by
    have hconst := setIntegral_const (μ := volume)
      (c := (100 * x) * (3200 * Real.exp (-(2 / 3) * x))) (s := Set.Ioc (x / 2) b)
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hm_lt_b.le),
      smul_eq_mul] at hconst
    have hnorm_le :
        |∫ y in Set.Ioc (x / 2) b,
            ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
              1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| ≤
          ∫ y in Set.Ioc (x / 2) b,
            |((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
              1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| := by
      have h1 := norm_integral_le_integral_norm
        (fun y ↦ ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y)
        (μ := volume.restrict (Set.Ioc (x / 2) b))
      simp only [Real.norm_eq_abs] at h1
      exact h1
    have hi_abs : IntegrableOn (fun y ↦
        |((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y|)
        (Set.Ioc (x / 2) b) := by
      refine (hi_lin.sub hi_sub).norm.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [Real.norm_eq_abs, ← sub_mul]
      congr 2; ring
    calc
      |∫ y in Set.Ioc (x / 2) b,
          ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
            1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y|
          ≤ ∫ y in Set.Ioc (x / 2) b,
              |((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
                1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| :=
            hnorm_le
      _ ≤ ∫ _ in Set.Ioc (x / 2) b, (100 * x) * (3200 * Real.exp (-(2 / 3) * x)) := by
            refine setIntegral_mono_on hi_abs
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioc fun y hy ↦ ?_
            have hK_nn : 0 ≤ K y := mul_nonneg (mul_nonneg (one_div_pos.mpr hc1c_pos).le
              (unpairedShapePDF_nonneg6 _)) (pairedShapePDF_nonneg6 _)
            rw [abs_mul, abs_of_nonneg hK_nn]
            obtain ⟨hc1, hc2, hc3, hc4⟩ := tail_right_coeff_parts hc hx hy
            have hc_y :
                |(2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
                  1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))| ≤ 100 * x := by
              have h1 := abs_sub ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
                1 / (1 - c)) (sukosdLambda * (x - y) / (c * (1 - c)))
              have h2 := abs_sub ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2)
                (1 / (1 - c))
              have h3 := abs_add_le ((2 * c - 1) / (c * (1 - c))) (sukosdLambda * y / c ^ 2)
              linarith
            have hk_y : K y ≤ 3200 * Real.exp (-(2 / 3) * x) := tail_right_K_exp_bound hc hx hy
            gcongr
      _ = (b - x / 2) * ((100 * x) * (3200 * Real.exp (-(2 / 3) * x))) := hconst
      _ ≤ (2 * x) * ((100 * x) * (3200 * Real.exp (-(2 / 3) * x))) := by
            have : 0 ≤ (100 * x) * (3200 * Real.exp (-(2 / 3) * x)) := by positivity
            have hbm : b - x / 2 ≤ 2 * x := by linarith
            gcongr
      _ = 640000 * x ^ 2 * Real.exp (-(2 / 3) * x) := by ring
  rw [h_total_eq]
  calc
    |((x - x / 2) / (c * (1 - c) ^ 2)) *
        unpairedShapePDF ((x / 2) / c) * pairedShapePDF ((x - x / 2) / (1 - c)) +
      ∫ y in Set.Ioc (x / 2) b,
        ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
          1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y|
        ≤ |((x - x / 2) / (c * (1 - c) ^ 2)) *
            unpairedShapePDF ((x / 2) / c) * pairedShapePDF ((x - x / 2) / (1 - c))| +
          |∫ y in Set.Ioc (x / 2) b,
            ((2 * c - 1) / (c * (1 - c)) + sukosdLambda * y / c ^ 2 -
              1 / (1 - c) - sukosdLambda * (x - y) / (c * (1 - c))) * K y| :=
          abs_add_le _ _
    _ ≤ 100000 * x ^ 2 * Real.exp (-(2 / 3) * x) +
          640000 * x ^ 2 * Real.exp (-(2 / 3) * x) := add_le_add hbnd_m hbnd_int
    _ ≤ 10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x) := by
          have : 0 ≤ x ^ 2 * Real.exp (-(2 / 3) * x) := by positivity
          nlinarith only [this]

/-- Uniform polynomial tail bound $(\partial_p g(x, c))^2 / g(x, c) \le
10^{30} (x^{-23/10} + x^{-3})$ for $c \in [1/4, 3/4]$ and $x > 300$. -/
theorem sukosdMixturePDF_tail_ratio_le {c x : ℝ}
    (hc : c ∈ Set.Icc (1 / 4) (3 / 4)) (hx : 300 < x) :
    sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x ≤
      10 ^ 30 * (x ^ (-23 / 10 : ℝ) + x ^ (-3 : ℝ)) := by
  have hc_ioo : c ∈ Set.Ioo 0 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_ioo.2
  have hc1c_pos : 0 < c * (1 - c) := mul_pos hc_ioo.1 h1c_pos
  have hv0_neg : sukosdLeftEndpoint < 0 := by have := sukosdLeftEndpoint_mem_Ioo.2; linarith
  have hv0_lo : -1 / 10 ≤ sukosdLeftEndpoint := by have := sukosdLeftEndpoint_mem_Ioo.1; linarith
  let b : ℝ := x - (1 - c) * sukosdLeftEndpoint
  have hb_gt : x < b := by dsimp only [b]; nlinarith [hc.2, hv0_neg]
  have hb_le : b ≤ x + 1 := by dsimp only [b]; nlinarith [hc.1, hc.2, hv0_lo]
  have hm_lt_b : x / 2 < b := by linarith
  have hg_lo := sukosdMixturePDF_tail_lower hc hx
  have hd_total : |sukosdMixturePDFDeriv c x| ≤
      200000 * x ^ (-231 / 100 : ℝ) + 10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x) := by
    have hi_f1 : IntegrableOn (fun y : ℝ ↦
        unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc 0 b) := by
      refine (integrableOn_const (C := 2 * 100)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
      · exact ((measurable_unpairedShapePDF6.comp (by fun_prop)).mul
          (measurable_pairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦ ?_
        have hu_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
        have hp_nn : 0 ≤ pairedShapePDF ((x - y) / (1 - c)) := pairedShapePDF_nonneg6 _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu_nn hp_nn)]
        have hu_le : unpairedShapePDF (y / c) ≤ 2 := unpairedShapePDF_le_two6 _
        have h3 := pairedShapePDF_le_100 ((x - y) / (1 - c))
        gcongr
    have hi_f2 : IntegrableOn (fun y : ℝ ↦
        ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
          pairedShapePDF ((x - y) / (1 - c))) (Set.Ioc 0 b) := by
      refine (hi_f1.const_mul (sukosdLambda * b / c ^ 2)).mono' ?_ ?_
      · exact (((by fun_prop : Measurable fun y : ℝ ↦ sukosdLambda * y / c ^ 2).mul
          (measurable_unpairedShapePDF6.comp (by fun_prop))).mul
          (measurable_pairedShapePDF6.comp (by fun_prop))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
        have h1_nn : 0 ≤ unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c)) :=
          mul_nonneg (unpairedShapePDF_nonneg6 _) (pairedShapePDF_nonneg6 _)
        have h_assoc : ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c)) =
            (sukosdLambda * y / c ^ 2) *
              (unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) := by ring
        rw [h_assoc, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by positivity [sukosdLambda_pos6, hy.1]) h1_nn)]
        have h1 : sukosdLambda * y / c ^ 2 ≤ sukosdLambda * b / c ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 sukosdLambda_pos6.le)
            (sq_nonneg c)
        exact mul_le_mul_of_nonneg_right h1 h1_nn
    have hi_f3 : IntegrableOn (fun y : ℝ ↦
        unpairedShapePDF (y / c) *
          (((x - y) / (1 - c) ^ 2) *
            gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))) (Set.Ioc 0 b) := by
      refine (integrableOn_const (C := 2 * ((16 * x) * 10 ^ 8))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
      · have hdp : Measurable (gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu) :=
          measurable_gevShapePDFDeriv''
        exact ((measurable_unpairedShapePDF6.comp (by fun_prop)).mul
          ((by fun_prop : Measurable fun y : ℝ ↦ (x - y) / (1 - c) ^ 2).mul
            (hdp.comp (by fun_prop)))).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
        have hu_nn : 0 ≤ unpairedShapePDF (y / c) := unpairedShapePDF_nonneg6 _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu_nn]
        have hu_le : unpairedShapePDF (y / c) ≤ 2 := unpairedShapePDF_le_two6 _
        have hv_le : |(x - y) / (1 - c) ^ 2| ≤ 16 * x := by
          have h1c_sq : (1 / 16 : ℝ) ≤ (1 - c) ^ 2 := by nlinarith [hc.2]
          rw [abs_div, abs_of_pos (sq_pos_of_pos h1c_pos),
            div_le_iff₀ (sq_pos_of_pos h1c_pos), abs_le]
          constructor <;> nlinarith [hy.1, hy.2, hx, hb_le, h1c_sq]
        have hd_le := gevShapePDFDeriv_abs_le_const ((x - y) / (1 - c))
        have hvd_le : |(x - y) / (1 - c) ^ 2| *
            |gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))| ≤
            (16 * x) * 10 ^ 8 := mul_le_mul hv_le hd_le (abs_nonneg _) (by linarith)
        exact mul_le_mul hu_le hvd_le (by positivity) (by norm_num)
    have hm_pos : 0 < x / 2 := by linarith
    have h_split_all : sukosdMixturePDFDeriv c x =
        (((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioc 0 (x / 2),
            unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
          (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
            ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
              pairedShapePDF ((x - y) / (1 - c))) +
          (1 / (c * (1 - c))) * (∫ y in Set.Ioc 0 (x / 2),
            unpairedShapePDF (y / c) *
              (((x - y) / (1 - c) ^ 2) *
                gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c))))) +
        tailRightDeriv c x := by
      rw [sukosdMixturePDFDeriv_def]
      dsimp only [tailRightDeriv]
      rw [← sukosdLeftEndpoint_def]
      change ((2 * c - 1) / (c ^ 2 * (1 - c) ^ 2)) * (∫ y in Set.Ioo 0 b,
          unpairedShapePDF (y / c) * pairedShapePDF ((x - y) / (1 - c))) +
        (1 / (c * (1 - c))) * (∫ y in Set.Ioo 0 b,
          ((sukosdLambda * y / c ^ 2) * unpairedShapePDF (y / c)) *
            pairedShapePDF ((x - y) / (1 - c))) +
        (1 / (c * (1 - c))) * (∫ y in Set.Ioo 0 b,
          unpairedShapePDF (y / c) *
            (((x - y) / (1 - c) ^ 2) *
              gevShapePDFDeriv sukosdXi sukosdSigma sukosdMu ((x - y) / (1 - c)))) = _
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← Set.Ioc_union_Ioc_eq_Ioc hm_pos.le hm_lt_b.le,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi_f1.mono_set (Set.Ioc_subset_Ioc_right hm_lt_b.le))
          (hi_f1.mono_set (Set.Ioc_subset_Ioc_left hm_pos.le)),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi_f2.mono_set (Set.Ioc_subset_Ioc_right hm_lt_b.le))
          (hi_f2.mono_set (Set.Ioc_subset_Ioc_left hm_pos.le)),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi_f3.mono_set (Set.Ioc_subset_Ioc_right hm_lt_b.le))
          (hi_f3.mono_set (Set.Ioc_subset_Ioc_left hm_pos.le))]
      ring
    rw [h_split_all]
    exact (abs_add_le _ _).trans
      (add_le_add (sukosdMixturePDFDeriv_tail_left_le hc hx)
        (sukosdMixturePDFDeriv_tail_right_le hc hx))
  have hsq_d : sukosdMixturePDFDeriv c x ^ 2 ≤
      2 * (200000 * x ^ (-231 / 100 : ℝ)) ^ 2 +
        2 * (10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2 := by
    rw [← sq_abs (sukosdMixturePDFDeriv c x)]
    calc
      |sukosdMixturePDFDeriv c x| ^ 2
          ≤ (200000 * x ^ (-231 / 100 : ℝ) + 10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2 := by
            gcongr
      _ ≤ 2 * (200000 * x ^ (-231 / 100 : ℝ)) ^ 2 +
            2 * (10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2 := by
            nlinarith [sq_nonneg (200000 * x ^ (-231 / 100 : ℝ) -
              10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x))]
  have h_term1 :
      (200000 * x ^ (-231 / 100 : ℝ)) ^ 2 / ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ)) ≤
      4 * 10 ^ 22 * x ^ (-23 / 10 : ℝ) := by
    have hpow_alg : (x ^ (-231 / 100 : ℝ)) ^ 2 / x ^ (-232 / 100 : ℝ) = x ^ (-23 / 10 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (-231 / 100 : ℝ)) 2, ← Real.rpow_mul (by linarith),
        ← Real.rpow_sub (by linarith)]
      congr 1; norm_num
    exact le_of_eq (calc
      (200000 * x ^ (-231 / 100 : ℝ)) ^ 2 / ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ))
          = (4 * 10 ^ 22) * ((x ^ (-231 / 100 : ℝ)) ^ 2 / x ^ (-232 / 100 : ℝ)) := by ring
      _ = 4 * 10 ^ 22 * x ^ (-23 / 10 : ℝ) := by rw [hpow_alg])
  have h_term2 :
      (10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2 / ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ)) ≤
      10 ^ 28 * x ^ (-3 : ℝ) := by
    have hexp_10 : x ^ (10 : ℕ) * Real.exp (-x) ≤ 10 ^ 10 := by
      have h1 : (x / 10) ^ (10 : ℕ) ≤ Real.exp x := by
        have h2 : (x / 10) ^ (10 : ℕ) ≤ Real.exp (x / 10) ^ (10 : ℕ) := by
          gcongr; linarith [Real.add_one_le_exp (x / 10)]
        rw [← Real.exp_nat_mul] at h2
        exact h2.trans (Real.exp_le_exp.mpr (by nlinarith))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
      have h_alg : (x / 10) ^ (10 : ℕ) = x ^ (10 : ℕ) / 10 ^ 10 := by ring
      linarith
    have hx_pow : (x ^ 2) ^ 2 / x ^ (-232 / 100 : ℝ) ≤ x ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast (x ^ 2) 2, ← Real.rpow_natCast x 2, ← Real.rpow_mul (by linarith),
        ← Real.rpow_sub (by linarith), ← Real.rpow_natCast x 7]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hexp_third : Real.exp (-x / 3) ≤ 1 / 10 ^ 20 := by
      have he1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2)
          (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans (by norm_num)
      have h100 : Real.exp (-x / 3) ≤ Real.exp (-1) ^ 100 := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact h100.trans ((pow_le_pow_left₀ (Real.exp_pos _).le he1 100).trans (by norm_num))
    have hexp_sq : (Real.exp (-(2 / 3) * x)) ^ 2 = Real.exp (-x) * Real.exp (-x / 3) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hpow_split : x ^ (7 : ℕ) = x ^ (10 : ℕ) * x ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast x 7, ← Real.rpow_natCast x 10, ← Real.rpow_add (by linarith)]
      congr 1; norm_num
    have hx3_nn : 0 ≤ x ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc
      (10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2 / ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ))
          = 10 ^ 24 * ((x ^ 2) ^ 2 / x ^ (-232 / 100 : ℝ)) *
              (Real.exp (-x) * Real.exp (-x / 3)) := by rw [mul_pow, mul_pow, hexp_sq]; ring
      _ ≤ 10 ^ 24 * x ^ (7 : ℕ) * (Real.exp (-x) * (1 / 10 ^ 20)) := by gcongr
      _ = 10 ^ 4 * (x ^ (10 : ℕ) * Real.exp (-x)) * x ^ (-3 : ℝ) := by rw [hpow_split]; ring
      _ ≤ 10 ^ 4 * 10 ^ 10 * x ^ (-3 : ℝ) := by gcongr
      _ ≤ 10 ^ 28 * x ^ (-3 : ℝ) := by nlinarith
  have hdenom_pos : 0 < (1 / 10 ^ 12 : ℝ) * x ^ (-232 / 100 : ℝ) := by positivity
  have hx1_nn : 0 ≤ x ^ (-23 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hx2_nn : 0 ≤ x ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc
    sukosdMixturePDFDeriv c x ^ 2 / sukosdMixturePDF c x
        ≤ (2 * (200000 * x ^ (-231 / 100 : ℝ)) ^ 2 +
            2 * (10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2) /
          ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ)) :=
          (div_le_div_of_nonneg_right hsq_d (le_trans hdenom_pos.le hg_lo)).trans
            (div_le_div_of_nonneg_left (by positivity) hdenom_pos hg_lo)
    _ = 2 * ((200000 * x ^ (-231 / 100 : ℝ)) ^ 2 / ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ))) +
          2 * ((10 ^ 6 * x ^ 2 * Real.exp (-(2 / 3) * x)) ^ 2 /
            ((1 / 10 ^ 12) * x ^ (-232 / 100 : ℝ))) := by ring
    _ ≤ 2 * (4 * 10 ^ 22 * x ^ (-23 / 10 : ℝ)) + 2 * (10 ^ 28 * x ^ (-3 : ℝ)) := by gcongr
    _ ≤ 10 ^ 30 * (x ^ (-23 / 10 : ℝ) + x ^ (-3 : ℝ)) := by nlinarith

end TailScoreRatioBound

end Papers.arxiv_1801_03055
