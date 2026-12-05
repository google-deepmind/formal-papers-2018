module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "Improved results on the
   oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle",
   arXiv:1802.02906, https://arxiv.org/abs/1802.02906, DOI: https://doi.org/10.1090/proc/14490.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1802_02906.CircleMeans

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# Hardy–Littlewood–Pólya Circle-Mean Limit ($q \to 0^+$) and Non-Polynomial Witnesses

This module proves the Hardy–Littlewood–Pólya inequality $M_0(f) \le M_q(f)$ ($q > 0$) and
the limit $M_0(f) = \lim_{q \to 0^+} M_q(f)$ for all bounded measurable functions on the unit
circle from Section 1 (`main.tex`, lines 63–69) of Tamás Erdélyi, *Improved results on the
oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle*
(`arXiv:1802.02906`), proved from standard Lean axioms:
- `circleMahlerMeasure_le_circleLqMean`, `tendsto_circleLqMean_nhdsGT_zero_circleMahlerMeasure`,
  and sphere forms `circleMahlerMeasure_le_circleLqMean_of_measurableOn_sphere`,
  `tendsto_circleLqMean_nhdsGT_zero_of_measurableOn_sphere`.
- Polynomial limits and unit-circle witnesses `upperHalfCircleStep` ($M_0 = \sqrt{2}$) and
  `upperArcIndicator` ($M_1 = 1/2$, $M_0 = 0$).
-/

public section

namespace Papers.arxiv_1802_02906

open MeasureTheory Polynomial Set
open scoped ENNReal Real

private noncomputable abbrev expCircle (t : ℝ) : ℂ := Complex.exp (Complex.I * t)
private noncomputable abbrev circleMeas : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
private lemma circleMap_zero_one_eq_exp (t : ℝ) : circleMap 0 1 t = expCircle t := by
  simp [expCircle, circleMap, mul_comm]
private lemma exp_I_mul_mem_sphere (t : ℝ) : expCircle t ∈ Metric.sphere (0 : ℂ) 1 :=
  circleMap_zero_one_eq_exp t ▸ circleMap_mem_sphere 0 zero_le_one t
private lemma continuous_exp_I_mul : Continuous expCircle :=
  (continuous_circleMap 0 1).congr circleMap_zero_one_eq_exp
private lemma im_exp_I_mul (t : ℝ) : (expCircle t).im = Real.sin t := by
  rw [expCircle, mul_comm]; exact Complex.exp_ofReal_mul_I_im t
private lemma ofReal_two_pi_ne_zero : ENNReal.ofReal (2 * π) ≠ 0 := by simp [Real.pi_pos]
private lemma inv_ofReal_two_pi_ne_zero : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
private lemma inv_ofReal_two_pi_ne_top : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr ofReal_two_pi_ne_zero
private lemma measurable_posLog_inv : Measurable fun r : ℝ ↦ Real.posLog r⁻¹ :=
  Real.continuous_posLog.measurable.comp measurable_inv

private lemma posLogLint_lt_top_of_bdd {f : ℂ → ℂ}
    (hbdd : ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (2 * π), ‖f (expCircle t)‖ ≤ B) : posLogLint f < ⊤ := by
  obtain ⟨B, hB⟩ := hbdd
  have hle : ∫⁻ t, ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖) ∂circleMeas ≤
      ∫⁻ _t, ENNReal.ofReal (Real.posLog (max B 1)) ∂circleMeas :=
    setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
      (Real.posLog_le_posLog (by linarith [norm_nonneg (f (expCircle t))])
        ((hB t ht).trans (le_max_left B 1)))
  rw [posLogLint_def]; refine ENNReal.mul_lt_top inv_ofReal_two_pi_ne_top.lt_top (hle.trans_lt ?_)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma abs_rpow_sub_one_div_le {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hq1 : q ≤ 1) :
    |(r ^ q - 1) / q| ≤ r + |Real.log r| := by
  have h1 : Real.log r ≤ (r ^ q - 1) / q := by
    rw [le_div_iff₀ hq]; have h := Real.add_one_le_exp (Real.log r * q)
    rw [← Real.rpow_def_of_pos hr q] at h; linarith
  have h2 : (r ^ q - 1) / q ≤ r - 1 := by
    rw [div_le_iff₀ hq]; have h := Real.geom_mean_le_arith_mean2_weighted hq.le
      (sub_nonneg.mpr hq1) hr.le zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one] at h; linarith
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log r)], by linarith [abs_nonneg (Real.log r)]⟩

private lemma integrable_of_bdd_on_Ioc {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g circleMeas)
    (M : ℝ) (hM : ∀ t ∈ Ioc (0 : ℝ) (2 * π), ‖g t‖ ≤ M) : Integrable g circleMeas :=
  MeasureTheory.Integrable.of_bound hg_meas M
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hM))

private lemma integrable_rpow_of_bdd {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g circleMeas)
    {M : ℝ} (hg_nn : ∀ t ∈ Ioc (0 : ℝ) (2 * π), 0 ≤ g t)
    (hg_bdd : ∀ t ∈ Ioc (0 : ℝ) (2 * π), g t ≤ M) {q : ℝ} (hq : 0 < q) :
    Integrable (fun t ↦ g t ^ q) circleMeas :=
  integrable_of_bdd_on_Ioc ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hg_meas)
    (max M 0 ^ q) fun t ht ↦ (Real.norm_eq_abs _).trans_le ((abs_of_nonneg
      (Real.rpow_nonneg (hg_nn t ht) q)).le.trans
      (Real.rpow_le_rpow (hg_nn t ht) ((hg_bdd t ht).trans (le_max_left M 0)) hq.le))

private lemma exp_avg_log_le_and_tendsto_of_log_integrable {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g circleMeas) {M : ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) (2 * π), 0 ≤ g t) (hg_bdd : ∀ t ∈ Ioc (0 : ℝ) (2 * π), g t ≤ M)
    (hg_pos : ∀ᵐ t ∂circleMeas, 0 < g t)
    (hlog_int : Integrable (fun t : ℝ ↦ Real.log (g t)) circleMeas) :
    (∀ {q : ℝ}, 0 < q → Real.exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Real.log (g t)) ≤
        ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), g t ^ q) ^ q⁻¹) ∧
      Filter.Tendsto (fun q : ℝ ↦ ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), g t ^ q) ^ q⁻¹)
        (nhdsWithin 0 (Ioi 0))
        (nhds (Real.exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Real.log (g t)))) := by
  have hne : NeZero circleMeas := ⟨fun h0 ↦ by
    have hvol : circleMeas univ = ENNReal.ofReal (2 * π) := by simp [circleMeas, Real.volume_Ioc]
    rw [h0] at hvol; simp at hvol; linarith [Real.pi_pos]⟩
  have hmu_real : circleMeas.real univ = 2 * π := by
    simp [Measure.real, circleMeas, Real.volume_Ioc, Real.pi_pos.le]
  have hg_int : Integrable g circleMeas := integrable_of_bdd_on_Ioc hg_meas M fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn t ht)]; exact hg_bdd t ht
  set L : ℝ := (2 * π)⁻¹ * ∫ t, Real.log (g t) ∂circleMeas
  have hL_eq : L = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Real.log (g t) := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hjensen : ∀ {q : ℝ}, 0 < q → Real.exp (q * L) ≤ (2 * π)⁻¹ * ∫ t, g t ^ q ∂circleMeas :=
    fun {q} hq ↦ by
      have hrpow_ae : ∀ᵐ t ∂circleMeas, Real.exp (q * Real.log (g t)) = g t ^ q :=
        hg_pos.mono fun t ht ↦ by rw [Real.rpow_def_of_pos ht, mul_comm]
      have havg_lhs : ⨍ t, q * Real.log (g t) ∂circleMeas = q * L := by
        rw [MeasureTheory.average_eq, hmu_real, smul_eq_mul, integral_const_mul]; ring
      have havg_rhs : ⨍ t, g t ^ q ∂circleMeas = (2 * π)⁻¹ * ∫ t, g t ^ q ∂circleMeas := by
        rw [MeasureTheory.average_eq, hmu_real, smul_eq_mul]
      rw [← havg_lhs, ← havg_rhs]
      exact (convexOn_exp.map_average_le Real.continuousOn_exp isClosed_univ (by simp)
        (hlog_int.const_mul q)
        ((integrable_congr hrpow_ae).mpr (integrable_rpow_of_bdd hg_meas hg_nn hg_bdd hq))).trans_eq
        (MeasureTheory.average_congr hrpow_ae)
  refine ⟨fun {q} hq ↦ ?_, ?_⟩
  · rw [← hL_eq, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← Real.rpow_rpow_inv (Real.exp_pos L).le hq.ne']
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Real.exp_pos L).le q)
      (by rw [← Real.exp_mul, mul_comm]; exact hjensen hq) (inv_nonneg.mpr hq.le)
  · have hint_lim : Filter.Tendsto (fun q : ℝ ↦ ∫ t, (g t ^ q - 1) / q ∂circleMeas)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ t, Real.log (g t) ∂circleMeas)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ g t + |Real.log (g t)|) ?_ ?_ (hg_int.add hlog_int.norm) ?_
      · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
        exact (((continuous_id.sub continuous_const).div_const q).comp
          (Real.continuous_rpow_const hq.le)).comp_aestronglyMeasurable hg_meas
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
        exact hg_pos.mono fun _ ht ↦ by
          simpa only [Real.norm_eq_abs] using abs_rpow_sub_one_div_le ht hq.1 hq.2.le
      · exact hg_pos.mono fun _ ht ↦ by
          simpa only [zero_add, Real.rpow_zero, one_mul, smul_eq_mul, inv_mul_eq_div] using
            (Real.hasStrictDerivAt_const_rpow ht 0).hasDerivAt.tendsto_slope_zero_right
    have hlog_lim : Filter.Tendsto
        (fun q : ℝ ↦ q⁻¹ * Real.log ((2 * π)⁻¹ * ∫ t, g t ^ q ∂circleMeas))
        (nhdsWithin 0 (Ioi 0)) (nhds L) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hint_lim.const_mul (2 * π)⁻¹) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
        have hle := Real.log_le_log (Real.exp_pos _) (hjensen hq)
        rw [Real.log_exp] at hle; exact (le_inv_mul_iff₀ hq).mpr hle
      · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
        have hA_pos : 0 < (2 * π)⁻¹ * ∫ t, g t ^ q ∂circleMeas :=
          (Real.exp_pos _).trans_le (hjensen hq)
        have hlin : (2 * π)⁻¹ * ∫ t, (g t ^ q - 1) / q ∂circleMeas =
            q⁻¹ * ((2 * π)⁻¹ * (∫ t, g t ^ q ∂circleMeas) - 1) := by
          rw [show (fun t : ℝ ↦ (g t ^ q - 1) / q) = fun t ↦ q⁻¹ * (g t ^ q - 1) by ext; ring,
            integral_const_mul, integral_sub (integrable_rpow_of_bdd hg_meas hg_nn hg_bdd hq)
              (integrable_const 1), integral_const, smul_eq_mul, mul_one, hmu_real]
          field_simp [Real.two_pi_pos.ne']
        rw [hlin]
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hA_pos) (inv_nonneg.mpr hq.le)
    rw [← hL_eq]; refine ((Real.continuous_exp.tendsto L).comp hlog_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    dsimp only [Function.comp_def]; rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      Real.rpow_def_of_pos ((Real.exp_pos _).trans_le (hjensen hq)), mul_comm]

private lemma ofReal_posLog_inv_max_exp_neg (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ENNReal.ofReal (Real.posLog (max r (Real.exp (-(n : ℝ))))⁻¹) =
      min (if r = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (Real.posLog r⁻¹)) (n : ℝ≥0∞) := by
  have hexp_pos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hposLog_exp : Real.posLog (Real.exp (n : ℝ)) = (n : ℝ) := by
    rw [Real.posLog_apply, Real.log_exp, max_eq_right (Nat.cast_nonneg n)]
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, min_top_left]
    rw [max_eq_right hexp_pos.le, ← Real.exp_neg, neg_neg, hposLog_exp, ENNReal.ofReal_natCast]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hinv : (max r (Real.exp (-(n : ℝ))))⁻¹ = min r⁻¹ (Real.exp (n : ℝ)) := by
      rcases le_total r (Real.exp (-(n : ℝ))) with hle | hge
      · rw [max_eq_right hle, ← Real.exp_neg, neg_neg, min_eq_right]
        calc Real.exp (n : ℝ) = (Real.exp (-(n : ℝ)))⁻¹ := by rw [← Real.exp_neg, neg_neg]
          _ ≤ r⁻¹ := (inv_le_inv₀ hexp_pos hr_pos).mpr hle
      · rw [max_eq_left hge, min_eq_left]
        simpa only [← Real.exp_neg, neg_neg] using (inv_le_inv₀ hr_pos hexp_pos).mpr hge
    simp only [hr0, ↓reduceIte, hinv, Real.monotoneOn_posLog.map_min
      (show -1 ≤ r⁻¹ by linarith [inv_nonneg.mpr hr])
      (show -1 ≤ Real.exp (n : ℝ) by linarith [Real.exp_pos (n : ℝ)]), hposLog_exp,
      ENNReal.ofReal_min, ENNReal.ofReal_natCast]

private lemma iSup_min_natCast (x : ℝ≥0∞) : (⨆ n : ℕ, min x (n : ℝ≥0∞)) = x := by
  refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
  by_cases hx : x = ⊤
  · subst hx; simp only [min_top_left, ENNReal.iSup_natCast, le_rfl]
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx; exact le_iSup_of_le n (by rw [min_eq_left hn.le])

/-- For every bounded a.e.-strongly-measurable circle function $f$ and every $q > 0$,
$M_0(f) \le M_q(f)$. -/
theorem circleMahlerMeasure_le_circleLqMean {f : ℂ → ℂ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f (Complex.exp (Complex.I * t)))
      (volume.restrict (Ioc 0 (2 * π))))
    (hbdd : ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (2 * π), ‖f (Complex.exp (Complex.I * t))‖ ≤ B)
    {q : ℝ} (hq : 0 < q) : circleMahlerMeasure f ≤ circleLqMean q f := by
  by_cases hneg : negLogLint f < ⊤
  · have hpos := posLogLint_lt_top_of_bdd hbdd; obtain ⟨B, hB⟩ := hbdd
    obtain ⟨hae_ne, hlog_int, hcm_eq⟩ :=
      circleMahlerMeasure_eq_exp_integral_of_lint_lt_top hmeas hpos hneg
    rw [hcm_eq, circleLqMean_def]
    exact (exp_avg_log_le_and_tendsto_of_log_integrable hmeas.norm (fun _ _ ↦ norm_nonneg _) hB
      (hae_ne.mono fun _ ↦ norm_pos_iff.mpr) hlog_int).1 hq
  · rw [circleMahlerMeasure_def, ite_eq_right_iff.mpr fun h ↦ (hneg h.2).elim]
    exact circleLqMean_nonneg q f

/-- **Hardy–Littlewood–Pólya circle-mean limit**: for every bounded a.e.-strongly-measurable
function $f$ on the unit circle, $\lim_{q \to 0^+} M_q(f) = M_0(f)$. -/
theorem tendsto_circleLqMean_nhdsGT_zero_circleMahlerMeasure {f : ℂ → ℂ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f (Complex.exp (Complex.I * t)))
      (volume.restrict (Ioc 0 (2 * π))))
    (hbdd : ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (2 * π), ‖f (Complex.exp (Complex.I * t))‖ ≤ B) :
    Filter.Tendsto (fun q : ℝ ↦ circleLqMean q f)
      (nhdsWithin 0 (Ioi 0)) (nhds (circleMahlerMeasure f)) := by
  obtain ⟨B, hB⟩ := hbdd
  by_cases hneg : negLogLint f < ⊤
  · have hpos := posLogLint_lt_top_of_bdd ⟨B, hB⟩
    obtain ⟨hae_ne, hlog_int, hcm_eq⟩ :=
      circleMahlerMeasure_eq_exp_integral_of_lint_lt_top hmeas hpos hneg
    rw [hcm_eq]; simp_rw [circleLqMean_def]
    exact (exp_avg_log_le_and_tendsto_of_log_integrable hmeas.norm (fun _ _ ↦ norm_nonneg _) hB
      (hae_ne.mono fun _ ↦ norm_pos_iff.mpr) hlog_int).2
  · rw [circleMahlerMeasure_def, ite_eq_right_iff.mpr fun h ↦ (hneg h.2).elim]
    rw [not_lt_top_iff] at hneg
    have hneg_top : ∫⁻ t, (if f (expCircle t) = 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖⁻¹)) ∂circleMeas = ⊤ := by
      by_contra hlt
      have hprod := ENNReal.mul_lt_top inv_ofReal_two_pi_ne_top.lt_top (lt_top_iff_ne_top.mpr hlt)
      rw [← negLogLint_def, hneg] at hprod; exact lt_irrefl ⊤ hprod
    set M : ℝ := max B 1
    let g : ℝ → ℝ := fun t ↦ ‖f (expCircle t)‖
    let gn : ℕ → ℝ → ℝ := fun n t ↦ max (g t) (Real.exp (-(n : ℝ)))
    have hgn_meas : ∀ n : ℕ, AEStronglyMeasurable (gn n) circleMeas := fun _ ↦
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hmeas.norm
    have hgn_bdd : ∀ n : ℕ, ∀ t ∈ Ioc (0 : ℝ) (2 * π), gn n t ≤ M := fun n t ht ↦
      max_le ((hB t ht).trans (le_max_left B 1))
        ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))).trans (le_max_right B 1))
    have hgn_pos : ∀ n : ℕ, ∀ t : ℝ, 0 < gn n t := fun _ _ ↦
      (Real.exp_pos _).trans_le (le_max_right _ _)
    have hu_pos_int : ∀ n : ℕ, Integrable (fun t ↦ Real.posLog (gn n t)) circleMeas := fun n ↦
      integrable_of_bdd_on_Ioc (Real.continuous_posLog.comp_aestronglyMeasurable (hgn_meas n))
        (Real.posLog M) fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
          exact Real.posLog_le_posLog (by linarith [hgn_pos n t]) (hgn_bdd n t ht)
    have hu_neg_int : ∀ n : ℕ, Integrable (fun t ↦ Real.posLog (gn n t)⁻¹) circleMeas := fun n ↦
      integrable_of_bdd_on_Ioc
        (measurable_posLog_inv.comp_aemeasurable (hgn_meas n).aemeasurable).aestronglyMeasurable
        (n : ℝ) fun t _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg]
          have hle : (gn n t)⁻¹ ≤ Real.exp (n : ℝ) := by
            rw [← inv_inv (Real.exp (n : ℝ)), ← Real.exp_neg]
            exact (inv_le_inv₀ (hgn_pos n t) (Real.exp_pos _)).mpr (le_max_right _ _)
          simpa [Real.posLog_apply, Real.log_exp, max_eq_right (Nat.cast_nonneg (α := ℝ) n)] using
            Real.posLog_le_posLog (by linarith [inv_nonneg.mpr (hgn_pos n t).le]) hle
    let φ : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.posLog (gn n t)⁻¹)
    have hφ_m : ∀ n : ℕ, AEMeasurable (φ n) circleMeas := fun n ↦
      (ENNReal.measurable_ofReal.comp measurable_posLog_inv).comp_aemeasurable
        (hgn_meas n).aemeasurable
    have hiSup : (⨆ n : ℕ, ∫⁻ t, φ n t ∂circleMeas) = ⊤ := by
      rw [← MeasureTheory.lintegral_iSup' hφ_m (Filter.Eventually.of_forall fun t _ _ hij ↦ by
        simp only [φ, gn, ofReal_posLog_inv_max_exp_neg (g t) (norm_nonneg _)]
        exact min_le_min_left _ (Nat.cast_le.mpr hij))]
      have hpt : ∀ t : ℝ, (⨆ n : ℕ, φ n t) = if f (expCircle t) = 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (Real.posLog ‖f (expCircle t)‖⁻¹) := fun t ↦ by
        simp only [φ, gn, g, ofReal_posLog_inv_max_exp_neg _ (norm_nonneg _), norm_eq_zero,
          iSup_min_natCast]
      simp_rw [hpt]; exact hneg_top
    refine tendsto_order.mpr ⟨fun a ha ↦
      Filter.Eventually.of_forall fun q ↦ ha.trans_le (circleLqMean_nonneg q f), fun b hb ↦ ?_⟩
    set K : ℝ := 2 * π * Real.posLog M - 2 * π * Real.log (b / 2) + 1
    have hex_n : ∃ n : ℕ, ENNReal.ofReal (max K 0 + 1) < ∫⁻ t, φ n t ∂circleMeas := by
      by_contra! hall; exact ENNReal.ofReal_ne_top (top_le_iff.mp (hiSup ▸ iSup_le hall))
    obtain ⟨n, hn_gt⟩ := hex_n
    have hneg_fin : ∫⁻ t, φ n t ∂circleMeas < ⊤ := by
      simpa only [φ, HasFiniteIntegral, Real.eNorm_eq_ofReal Real.posLog_nonneg]
        using (hu_neg_int n).2
    have hK_lt_int : K < ∫ t, Real.posLog (gn n t)⁻¹ ∂circleMeas := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.posLog_nonneg) (hu_neg_int n).1]
      have htoReal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hneg_fin.ne_top).mpr hn_gt
      rw [ENNReal.toReal_ofReal (by positivity)] at htoReal; linarith [le_max_left K 0]
    have hpos_le : ∫ t, Real.posLog (gn n t) ∂circleMeas ≤ 2 * π * Real.posLog M := by
      simpa [integral_const, Measure.real, circleMeas, Real.volume_Ioc, Real.pi_pos.le,
        mul_comm] using integral_mono_ae (hu_pos_int n) (integrable_const (Real.posLog M))
          ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
            (Filter.Eventually.of_forall fun t ht ↦
              Real.posLog_le_posLog (by linarith [hgn_pos n t]) (hgn_bdd n t ht)))
    have hlog_eq : (fun t ↦ Real.log (gn n t)) =
        fun t ↦ Real.posLog (gn n t) - Real.posLog (gn n t)⁻¹ := by
      ext; exact Real.posLog_sub_posLog_inv.symm
    have hexp_lt : Real.exp ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), Real.log (gn n t)) < b := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, hlog_eq,
        integral_sub (hu_pos_int n) (hu_neg_int n)]
      have hlt_log : (2 * π)⁻¹ * ((∫ t, Real.posLog (gn n t) ∂circleMeas) -
          ∫ t, Real.posLog (gn n t)⁻¹ ∂circleMeas) < Real.log (b / 2) := by
        rw [inv_mul_lt_iff₀ Real.two_pi_pos]; dsimp only [K] at hK_lt_int; linarith
      exact (Real.exp_lt_exp.mpr hlt_log).trans_le
        ((Real.exp_log (half_pos hb)).trans_lt (half_lt_self hb)).le
    have hgn_tendsto := (exp_avg_log_le_and_tendsto_of_log_integrable (hgn_meas n)
      (fun t _ ↦ (hgn_pos n t).le) (hgn_bdd n) (Filter.Eventually.of_forall (hgn_pos n))
      (hlog_eq ▸ (hu_pos_int n).sub (hu_neg_int n))).2
    filter_upwards [self_mem_nhdsWithin, hgn_tendsto.eventually (gt_mem_nhds hexp_lt)]
      with q (hq : 0 < q) hq_lt
    refine lt_of_le_of_lt ?_ hq_lt; rw [circleLqMean_def]
    have hgq_ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      (integrable_rpow_of_bdd hmeas.norm (fun _ _ ↦ norm_nonneg _) hB hq)
    have hgnq_ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      (integrable_rpow_of_bdd (hgn_meas n) (fun t _ ↦ (hgn_pos n t).le) (hgn_bdd n) hq)
    exact Real.rpow_le_rpow
      (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (intervalIntegral.integral_nonneg
        Real.two_pi_pos.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q))
      (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.two_pi_pos.le
        hgq_ii hgnq_ii fun _ _ ↦ Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hq.le)
        (inv_nonneg.mpr Real.two_pi_pos.le)) (inv_nonneg.mpr hq.le)

private lemma sphere_to_circle {f : ℂ → ℂ}
    (hf_meas : Measurable (fun z : Metric.sphere (0 : ℂ) 1 ↦ f z))
    (hf_bdd : Bornology.IsBounded (f '' Metric.sphere (0 : ℂ) 1)) :
    AEStronglyMeasurable (fun t : ℝ ↦ f (expCircle t)) circleMeas ∧
      ∃ B : ℝ, ∀ t ∈ Ioc (0 : ℝ) (2 * π), ‖f (expCircle t)‖ ≤ B := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  exact ⟨(hf_meas.comp (continuous_exp_I_mul.subtype_mk exp_I_mul_mem_sphere).measurable
    |>.aestronglyMeasurable), B, fun t _ ↦ hB _ ⟨expCircle t, exp_I_mul_mem_sphere t, rfl⟩⟩

/-- Intrinsic unit-sphere formulation of $M_0(f) \le M_q(f)$ for bounded Borel-measurable
functions on `Metric.sphere (0 : ℂ) 1`. -/
theorem circleMahlerMeasure_le_circleLqMean_of_measurableOn_sphere {f : ℂ → ℂ}
    (hf_meas : Measurable (fun z : Metric.sphere (0 : ℂ) 1 ↦ f z))
    (hf_bdd : Bornology.IsBounded (f '' Metric.sphere (0 : ℂ) 1)) {q : ℝ} (hq : 0 < q) :
    circleMahlerMeasure f ≤ circleLqMean q f :=
  let ⟨hm, hb⟩ := sphere_to_circle hf_meas hf_bdd; circleMahlerMeasure_le_circleLqMean hm hb hq

/-- Intrinsic unit-sphere formulation of the Hardy–Littlewood–Pólya limit: if the restriction of
$f : \mathbb{C} \to \mathbb{C}$ to `Metric.sphere (0 : ℂ) 1` is Borel measurable and bounded, then
$\lim_{q \to 0^+} M_q(f) = M_0(f)$. -/
theorem tendsto_circleLqMean_nhdsGT_zero_of_measurableOn_sphere {f : ℂ → ℂ}
    (hf_meas : Measurable (fun z : Metric.sphere (0 : ℂ) 1 ↦ f z))
    (hf_bdd : Bornology.IsBounded (f '' Metric.sphere (0 : ℂ) 1)) :
    Filter.Tendsto (fun q : ℝ ↦ circleLqMean q f)
      (nhdsWithin 0 (Ioi 0)) (nhds (circleMahlerMeasure f)) :=
  let ⟨hm, hb⟩ := sphere_to_circle hf_meas hf_bdd
  tendsto_circleLqMean_nhdsGT_zero_circleMahlerMeasure hm hb

/-- For every complex polynomial $p \in \mathbb{C}[X]$ and every $q > 0$, $M_0(p) \le M_q(p)$. -/
theorem mahlerMeasure_le_circleLpNorm (p : ℂ[X]) {q : ℝ} (hq : 0 < q) :
    p.mahlerMeasure ≤ p.circleLpNorm q := by
  simpa only [circleMahlerMeasure_polynomial_eval, circleLqMean_polynomial_eval] using
    circleMahlerMeasure_le_circleLqMean_of_measurableOn_sphere
      (p.continuous.comp continuous_subtype_val).measurable
      ((isCompact_sphere (0 : ℂ) 1).image p.continuous).isBounded hq

/-- For every complex polynomial $p \in \mathbb{C}[X]$, $\lim_{q \to 0^+} M_q(p) = M_0(p)$. -/
theorem tendsto_circleLpNorm_nhdsGT_zero_mahlerMeasure (p : ℂ[X]) :
    Filter.Tendsto (fun q : ℝ ↦ p.circleLpNorm q)
      (nhdsWithin 0 (Ioi 0)) (nhds p.mahlerMeasure) := by
  simpa only [circleLqMean_polynomial_eval, circleMahlerMeasure_polynomial_eval] using
    tendsto_circleLqMean_nhdsGT_zero_of_measurableOn_sphere
      (p.continuous.comp continuous_subtype_val).measurable
      ((isCompact_sphere (0 : ℂ) 1).image p.continuous).isBounded

/-! ### Concrete Non-Polynomial Witnesses on the Unit Circle -/

private lemma sin_neg_of_mem_Ioo_pi_two_pi {t : ℝ} (h1 : π < t) (h2 : t < 2 * π) :
    Real.sin t < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (by linarith)
  rw [Real.sin_sub_pi] at h; linarith
private lemma sin_nonpos_of_mem_Ioc_pi_two_pi {t : ℝ} (ht : t ∈ Ioc π (2 * π)) :
    Real.sin t ≤ 0 := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt; · simp
  · exact (sin_neg_of_mem_Ioo_pi_two_pi ht.1 hlt).le

private lemma intervalIntegral_eq_of_ae_two_subintervals {h : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h1 : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc 0 π → h t = c₁)
    (h2 : ∀ᵐ (t : ℝ) ∂volume, t ∈ uIoc π (2 * π) → h t = c₂) :
    IntervalIntegrable h volume 0 (2 * π) ∧ ∫ t in (0 : ℝ)..(2 * π), h t = π * c₁ + π * c₂ := by
  have hi1 : IntervalIntegrable h volume 0 π := (intervalIntegrable_const (c := c₁)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (h1.mono fun _ ht hm ↦ (ht hm).symm))
  have hi2 : IntervalIntegrable h volume π (2 * π) := (intervalIntegrable_const (c := c₂)).congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (h2.mono fun _ ht hm ↦ (ht hm).symm))
  refine ⟨hi1.trans hi2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_congr_ae h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Discontinuous step function on the unit circle taking value $1$ for $\mathrm{Im}\, z \ge 0$
and $2$ for $\mathrm{Im}\, z < 0$. -/
noncomputable def upperHalfCircleStep (z : ℂ) : ℂ := if 0 ≤ z.im then 1 else 2
/-- Explicit formula for `upperHalfCircleStep`. -/
theorem upperHalfCircleStep_def (z : ℂ) :
    upperHalfCircleStep z = if 0 ≤ z.im then 1 else 2 := by rfl

/-- The step function `upperHalfCircleStep` is discontinuous on the unit circle. -/
theorem not_continuousOn_upperHalfCircleStep :
    ¬ ContinuousOn upperHalfCircleStep (Metric.sphere (0 : ℂ) 1) := by
  intro hcont; have h_real := hcont.comp_continuous continuous_exp_I_mul exp_I_mul_mem_sphere
  let u : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa only [u, neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hneg : ∀ n : ℕ, upperHalfCircleStep (expCircle (u n)) = 2 := fun n ↦ by
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hlt_pi : 1 / ((n : ℝ) + 1) < π := by linarith [Real.two_le_pi]
    have hsin_neg : (expCircle (u n)).im < 0 := by
      rw [im_exp_I_mul]; dsimp only [u]; rw [Real.sin_neg]
      linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi]
    rw [upperHalfCircleStep_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hsin_neg h).elim]
  have hconst2 : Filter.Tendsto (fun n ↦ upperHalfCircleStep (expCircle (u n)))
      Filter.atTop (nhds (2 : ℂ)) := by simp_rw [hneg]; exact tendsto_const_nhds
  have h_lim : Filter.Tendsto (fun n ↦ upperHalfCircleStep (expCircle (u n)))
      Filter.atTop (nhds (1 : ℂ)) := by
    have h0 : upperHalfCircleStep (expCircle 0) = 1 := by simp [upperHalfCircleStep_def, expCircle]
    rw [← h0]; exact (h_real.continuousAt (x := 0)).tendsto.comp hu_tendsto
  exact absurd (tendsto_nhds_unique hconst2 h_lim) (by norm_num)

/-- The Mahler measure of `upperHalfCircleStep` is $\sqrt{2}$ and equals $\lim_{q \to 0^+} M_q$. -/
theorem circleMahlerMeasure_upperHalfCircleStep :
    circleMahlerMeasure upperHalfCircleStep = √2 ∧
      Filter.Tendsto (fun q : ℝ ↦ circleLqMean q upperHalfCircleStep)
        (nhdsWithin 0 (Ioi 0)) (nhds √2) := by
  have hmeas_s : Measurable (fun z : Metric.sphere (0 : ℂ) 1 ↦ upperHalfCircleStep z) :=
    Measurable.ite (isClosed_le continuous_const
      (Complex.continuous_im.comp continuous_subtype_val)).measurableSet
      measurable_const measurable_const
  have hbdd_s : Bornology.IsBounded (upperHalfCircleStep '' Metric.sphere (0 : ℂ) 1) :=
    isBounded_iff_forall_norm_le.mpr ⟨2, by
      rintro _ ⟨_, _, rfl⟩; rw [upperHalfCircleStep_def]; split_ifs <;> norm_num⟩
  have hne : ∀ᵐ (t : ℝ) ∂circleMeas, upperHalfCircleStep (expCircle t) ≠ 0 :=
    Filter.Eventually.of_forall fun _ ↦ by rw [upperHalfCircleStep_def]; split_ifs <;> norm_num
  obtain ⟨hint, hint_val⟩ := intervalIntegral_eq_of_ae_two_subintervals
    (h := fun t ↦ Real.log ‖upperHalfCircleStep (expCircle t)‖) (c₁ := 0) (c₂ := Real.log 2)
    (Filter.Eventually.of_forall fun t ht ↦ by rw [uIoc_of_le Real.pi_pos.le] at ht; simp
      [upperHalfCircleStep_def, im_exp_I_mul, Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, ht.2⟩])
    (by filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 * π))] with t ht_ne ht
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
        have hneg := sin_neg_of_mem_Ioo_pi_two_pi ht.1 (lt_of_le_of_ne ht.2 ht_ne)
        rw [upperHalfCircleStep_def, im_exp_I_mul,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hneg h).elim]; norm_num)
  have hcm : circleMahlerMeasure upperHalfCircleStep = √2 := by
    rw [circleMahlerMeasure_eq_exp_integral (sphere_to_circle hmeas_s hbdd_s).1 hne hint,
      hint_val, mul_zero, zero_add, show (2 * π)⁻¹ * (π * Real.log 2) = Real.log 2 / 2 by
        field_simp [Real.pi_pos.ne'], Real.sqrt_eq_rpow, Real.rpow_def_of_pos zero_lt_two]; ring_nf
  exact ⟨hcm, hcm ▸ tendsto_circleLqMean_nhdsGT_zero_of_measurableOn_sphere hmeas_s hbdd_s⟩

/-- Indicator function of the open upper unit semicircle ($\mathrm{Im}\, z > 0$), which is
nontrivial ($M_1 = 1/2$) yet vanishes on the lower semicircle so $M_0 = 0$. -/
noncomputable def upperArcIndicator (z : ℂ) : ℂ := if 0 < z.im then 1 else 0
/-- Explicit formula for `upperArcIndicator`. -/
theorem upperArcIndicator_def (z : ℂ) :
    upperArcIndicator z = if 0 < z.im then 1 else 0 := by rfl

/-- The arc indicator `upperArcIndicator` has $M_1 = 1/2$, $M_0 = 0$, and
$\lim_{q \to 0^+} M_q = 0$. -/
theorem circleMahlerMeasure_upperArcIndicator :
    circleLqMean 1 upperArcIndicator = 1 / 2 ∧ circleMahlerMeasure upperArcIndicator = 0 ∧
      Filter.Tendsto (fun q : ℝ ↦ circleLqMean q upperArcIndicator)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hmeas_s : Measurable (fun z : Metric.sphere (0 : ℂ) 1 ↦ upperArcIndicator z) :=
    Measurable.ite (isOpen_lt continuous_const
      (Complex.continuous_im.comp continuous_subtype_val)).measurableSet
      measurable_const measurable_const
  have hbdd_s : Bornology.IsBounded (upperArcIndicator '' Metric.sphere (0 : ℂ) 1) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨_, _, rfl⟩; rw [upperArcIndicator_def]; split_ifs <;> norm_num⟩
  have hneg : negLogLint upperArcIndicator = ⊤ := by
    have hle : ∫⁻ _t in Ioc π (2 * π), (⊤ : ℝ≥0∞) ≤ ∫⁻ t,
        (if upperArcIndicator (expCircle t) = 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (Real.posLog ‖upperArcIndicator (expCircle t)‖⁻¹)) ∂circleMeas :=
      (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ by simp [upperArcIndicator_def,
        im_exp_I_mul, not_lt.mpr (sin_nonpos_of_mem_Ioc_pi_two_pi ht)]).trans
        (lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_left Real.pi_pos.le) le_rfl) le_rfl)
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
      show 2 * π - π = π by ring, ENNReal.top_mul (by simp [Real.pi_pos])] at hle
    rw [negLogLint_def, top_le_iff.mp hle, ENNReal.mul_top inv_ofReal_two_pi_ne_zero]
  have hcm : circleMahlerMeasure upperArcIndicator = 0 := by
    rw [circleMahlerMeasure_def, hneg]; simp
  obtain ⟨_, hm1_val⟩ := intervalIntegral_eq_of_ae_two_subintervals
    (h := fun t ↦ ‖upperArcIndicator (expCircle t)‖ ^ (1 : ℝ)) (c₁ := 1) (c₂ := 0)
    (by filter_upwards [compl_mem_ae_iff.mpr (measure_singleton π)] with t ht_ne ht
        rw [uIoc_of_le Real.pi_pos.le] at ht; simp [upperArcIndicator_def, im_exp_I_mul,
          Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_ne ht.2 ht_ne)])
    (Filter.Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at ht
      simp [upperArcIndicator_def, im_exp_I_mul, not_lt.mpr (sin_nonpos_of_mem_Ioc_pi_two_pi ht)])
  have hm1 : circleLqMean 1 upperArcIndicator = 1 / 2 := by
    rw [circleLqMean_def, inv_one, Real.rpow_one, hm1_val]; field_simp [Real.pi_pos.ne']; ring
  exact ⟨hm1, hcm, hcm ▸ tendsto_circleLqMean_nhdsGT_zero_of_measurableOn_sphere hmeas_s hbdd_s⟩

end Papers.arxiv_1802_02906
