module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.DyadicLift
public import PaperLib.Probability.RoughPath.GaussianAreaMoments
public import Papers.arxiv_1803_11039.ItoRoughPath
public import Papers.arxiv_1803_11039.SamplePathRegularity

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Fourth-Moment Remainder Estimate for Stationary fOU Dyadic Lift

This module proves the uniform $L^4(P)$ remainder bound for the dyadic Stratonovich area of the
stationary diagonal fractional Ornstein–Uhlenbeck process `fouStationaryCont` relative to
`σ ^ 2` times the driving fBM dyadic area (`arXiv:1803.11039v3`, Section 3.1.3), together with
the supporting $L^4$-to-$L^2$ convergence and Fatou limit helpers used in
`Papers.arxiv_1803_11039.StationaryLevyArea`.

## Main results

* `dyadicAnchoredStratMatrix_fouProcess_sub_smul_sq`: algebraic decomposition of the dyadic
  Stratonovich area difference for `fouProcess`.
* `dyadicTrap_summation_by_parts`: discrete summation by parts for anchored dyadic trapezoidal
  sums.
* `integral_pow_four_fouStationaryCont_sub_smul_le`: uniform $L^4(P)$ bound on the dyadic
  Stratonovich remainder for `fouStationaryCont` vs `σ ^ 2` times `B`.
* `tendsto_eLpNorm_two_of_ae_tendsto_of_integral_pow_four_le`,
  `integral_pow_four_lim_le_of_ae_tendsto`: uniform $L^4$ domination and Fatou limit lemmas.
-/

public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

lemma dyadicAnchoredStratMatrix_fouProcess_sub_smul_sq {d : ℕ}
    (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (x₀ : Fin d → ℝ) (b : ℝ → (Fin d → ℝ))
    (s t : ℝ) (N : ℕ) (i j : Fin d) :
    let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
    let x : ℝ → (Fin d → ℝ) := fun r ↦ fouProcess Γ S x₀ (fun u _ ↦ b u) r ()
    let D : ℝ → (Fin d → ℝ) := fun r ↦ x r - S.mulVec (b r)
    dyadicAnchoredStratMatrix d x s t N i j - σ ^ 2 * dyadicAnchoredStratMatrix d b s t N i j =
      σ * ∑ k ∈ Finset.range (2 ^ N),
        (((b (dyadicPt s t N k) i - b s i) + (b (dyadicPt s t N (k + 1)) i - b s i)) / 2) *
          (D (dyadicPt s t N (k + 1)) j - D (dyadicPt s t N k) j) +
      σ * ∑ k ∈ Finset.range (2 ^ N),
        (((D (dyadicPt s t N k) i - D s i) + (D (dyadicPt s t N (k + 1)) i - D s i)) / 2) *
          (b (dyadicPt s t N (k + 1)) j - b (dyadicPt s t N k) j) +
      ∑ k ∈ Finset.range (2 ^ N),
        (((D (dyadicPt s t N k) i - D s i) + (D (dyadicPt s t N (k + 1)) i - D s i)) / 2) *
          (D (dyadicPt s t N (k + 1)) j - D (dyadicPt s t N k) j) := by
  intro S x D
  have hx_eq : ∀ (r : ℝ) (q : Fin d), x r q = σ * b r q + D r q := fun r q ↦ by
    have hS : (S.mulVec (b r)) q = σ * b r q := by
      simp [S, Matrix.smul_mulVec, Matrix.one_mulVec]
    dsimp only [D]; simp only [Pi.sub_apply, hS]; ring
  simp only [dyadicAnchoredStratMatrix_apply, hx_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

lemma dyadicTrap_summation_by_parts (f h : ℝ → ℝ) (s t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range (2 ^ N),
        (((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2) *
          (h (dyadicPt s t N (k + 1)) - h (dyadicPt s t N k))) =
      (f t - f s) * (h t - h s) -
      (∑ k ∈ Finset.range (2 ^ N),
        (((h (dyadicPt s t N k) - h s) + (h (dyadicPt s t N (k + 1)) - h s)) / 2) *
          (f (dyadicPt s t N (k + 1)) - f (dyadicPt s t N k))) := by
  have htel : (∑ k ∈ Finset.range (2 ^ N),
        (((f (dyadicPt s t N k) - f s) + (f (dyadicPt s t N (k + 1)) - f s)) / 2) *
          (h (dyadicPt s t N (k + 1)) - h (dyadicPt s t N k))) +
      (∑ k ∈ Finset.range (2 ^ N),
        (((h (dyadicPt s t N k) - h s) + (h (dyadicPt s t N (k + 1)) - h s)) / 2) *
          (f (dyadicPt s t N (k + 1)) - f (dyadicPt s t N k))) =
      (f t - f s) * (h t - h s) := by
    rw [← Finset.sum_add_distrib]
    let Y : ℕ → ℝ := fun k ↦ (f (dyadicPt s t N k) - f s) * (h (dyadicPt s t N k) - h s)
    rw [Finset.sum_congr rfl (fun k _ ↦ show _ = Y (k + 1) - Y k by dsimp only [Y]; ring),
      Finset.sum_range_sub]
    simp [Y, dyadicPt_two_pow, dyadicPt_zero]
  linarith

private lemma norm_rpow_four (x : ℝ) : ‖x‖ ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    Even.pow_abs (by decide : Even 4)]

private lemma memLp_four_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hm : Measurable f) (hi : Integrable (fun ω ↦ (f ω) ^ 4) P) : MemLp f 4 P := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      Even.pow_abs (by decide : Even 4),
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

private lemma integrable_pow_four_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (h4 : eLpNorm f 4 P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ (f ω) ^ 4) P ∧ ∫ ω, (f ω) ^ 4 ∂P ≤ C ^ 4 := by
  have hmem : MemLp f 4 P := h4.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable (fun ω ↦ (f ω) ^ 4) P := by
    have h := hmem.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, norm_rpow_four] at h; exact h
  refine ⟨hi, ?_⟩
  have heq := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, norm_rpow_four] at heq
  have hle := (ENNReal.ofReal_le_ofReal_iff hC0).mp (heq ▸ h4)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _) hle
    (by norm_num : (0 : ℝ) ≤ 4)
  rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    show (4 : ℝ)⁻¹ * 4 = 1 by norm_num, Real.rpow_one,
    show C ^ (4 : ℝ) = C ^ 4 by norm_cast] at hpow

private lemma integral_pow_eight_le_of_centered_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ}
    (hY_gp : IsGaussianProcess Y P) (hY_meas : ∀ u : ℝ, Measurable (Y u))
    (hY_mean : ∀ u : ℝ, ∫ ω, Y u ω ∂P = 0) {s t V : ℝ}
    (hvar : ∀ u ∈ Icc s t, ∫ ω, (Y u ω) ^ 2 ∂P ≤ V) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc s t,
      Integrable (fun ω ↦ (Y u ω) ^ 8) P ∧ ∫ ω, (Y u ω) ^ 8 ∂P ≤ M ^ 8 := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let C₈ : ℝ := ∫ x : ℝ, x ^ 8 ∂γ₁
  have hC₈0 : 0 ≤ C₈ := integral_nonneg fun _ ↦ by positivity
  refine ⟨(V ^ 4 * C₈) ^ ((1 : ℝ) / 8), by positivity, fun u hu ↦ ?_⟩
  have hmem : MemLp (Y u) 8 P := (hY_gp.hasGaussianLaw_eval u).memLp ENNReal.ofNat_ne_top
  refine ⟨by simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs,
      show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast,
      Even.pow_abs (by decide : Even 8)] using
      hmem.integrable_norm_rpow (by norm_num : (8 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top, ?_⟩
  have hlaw : P.map (Y u) = gaussianReal 0 Var[Y u; P].toNNReal := by
    have h := (hY_gp.hasGaussianLaw_eval u).map_eq_gaussianReal; rwa [hY_mean u] at h
  have hv_le : Var[Y u; P] ≤ V := by
    rw [variance_eq_integral (hY_meas u).aemeasurable, hY_mean u]
    simpa only [sub_zero] using hvar u hu
  have hv_nn : 0 ≤ Var[Y u; P] := variance_nonneg (Y u) P
  let c : ℝ := Real.sqrt Var[Y u; P]
  have hscale : γ₁.map (fun x : ℝ ↦ c * x) = gaussianReal 0 Var[Y u; P].toNNReal := by
    have h := (gaussianReal_const_mul (HasLaw.id (μ := γ₁)) c).map_eq
    simp only [id_def, mul_zero] at h
    exact h.trans (congrArg (gaussianReal 0)
      (Subtype.ext (by simp [c, Real.sq_sqrt hv_nn, Real.coe_toNNReal _ hv_nn])))
  have hint8 : ∫ ω, (Y u ω) ^ 8 ∂P = Var[Y u; P] ^ 4 * C₈ := by
    rw [← integral_map (hY_meas u).aemeasurable
          (by fun_prop : Measurable fun x : ℝ ↦ x ^ 8).aestronglyMeasurable,
      hlaw, ← hscale, integral_map (by fun_prop : Measurable fun x : ℝ ↦ c * x).aemeasurable
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 8).aestronglyMeasurable]
    rw [show (fun x : ℝ ↦ (c * x) ^ 8) = fun x : ℝ ↦ Var[Y u; P] ^ 4 * x ^ 8 from funext fun x ↦
      by calc (c * x) ^ 8 = (c ^ 2) ^ 4 * x ^ 8 := by ring
        _ = Var[Y u; P] ^ 4 * x ^ 8 := by rw [Real.sq_sqrt hv_nn], integral_const_mul]
  calc ∫ ω, (Y u ω) ^ 8 ∂P = Var[Y u; P] ^ 4 * C₈ := hint8
    _ ≤ V ^ 4 * C₈ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv_nn hv_le 4) hC₈0
    _ = ((V ^ 4 * C₈) ^ ((1 : ℝ) / 8)) ^ 8 := by
        rw [← Real.rpow_natCast _ 8, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
          show (1 / 8 : ℝ) * 8 = 1 by norm_num, Real.rpow_one]

private lemma eLpNorm_four_le_of_integral_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hm : Measurable f)
    (hi : Integrable (fun ω ↦ (f ω) ^ 4) P) {D : ℝ} (hD0 : 0 ≤ D)
    (hbd : ∫ ω, (f ω) ^ 4 ∂P ≤ D ^ 4) :
    eLpNorm f 4 P ≤ ENNReal.ofReal D := by
  have heq := (memLp_four_of_integrable_pow_four hm hi).eLpNorm_eq_integral_rpow_norm
    (by norm_num) ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, norm_rpow_four] at heq
  rw [heq]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
    hbd (by norm_num)).trans_eq ?_)
  rw [← Real.rpow_natCast D 4, Nat.cast_ofNat, ← Real.rpow_mul hD0,
    show (4 : ℝ) * 4⁻¹ = 1 by norm_num, Real.rpow_one]

private lemma integral_pow_four_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hfi : Integrable (fun ω ↦ (f ω) ^ 8) P) (hgi : Integrable (fun ω ↦ (g ω) ^ 8) P) :
    Integrable (fun ω ↦ (f ω * g ω) ^ 4) P ∧
      ∫ ω, (f ω * g ω) ^ 4 ∂P ≤ ∫ ω, (f ω) ^ 8 ∂P + ∫ ω, (g ω) ^ 8 ∂P := by
  have hpt : ∀ ω : Ω, (f ω * g ω) ^ 4 ≤ (f ω) ^ 8 + (g ω) ^ 8 := fun ω ↦ by
    have hnn : 0 ≤ (f ω * g ω) ^ 4 := by positivity
    nlinarith [sq_nonneg ((f ω) ^ 4 - (g ω) ^ 4),
      show ((f ω) ^ 4 - (g ω) ^ 4) ^ 2 = (f ω) ^ 8 + (g ω) ^ 8 - 2 * (f ω * g ω) ^ 4 by ring]
  have hint : Integrable (fun ω ↦ (f ω * g ω) ^ 4) P :=
    (hfi.add hgi).mono' ((hf_m.mul hg_m).pow_const 4).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
  exact ⟨hint, (integral_mono hint (hfi.add hgi) hpt).trans_eq (integral_add hfi hgi)⟩

private lemma integral_intervalIntegral_pow_eight_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ}
    (hZ_meas : Measurable (Function.uncurry Z)) (hZ_cont : ∀ ω : Ω, Continuous (fun u ↦ Z u ω))
    {a c M : ℝ} (hac : a ≤ c)
    (hZ8 : ∀ u ∈ Icc a c, Integrable (fun ω ↦ (Z u ω) ^ 8) P ∧ ∫ ω, (Z u ω) ^ 8 ∂P ≤ M ^ 8) :
    Integrable (fun ω ↦ (∫ u in a..c, Z u ω) ^ 8) P ∧
      ∫ ω, (∫ u in a..c, Z u ω) ^ 8 ∂P ≤ (M * (c - a)) ^ 8 := by
  rcases hac.eq_or_lt with rfl | hlt
  · simp [intervalIntegral.integral_same]
  have hca : 0 < c - a := sub_pos.mpr hlt
  have hcs_int : ∀ {g : ℝ → ℝ}, Continuous g →
      (∫ u in a..c, g u) ^ 2 ≤ (c - a) * ∫ u in a..c, (g u) ^ 2 := fun {g} hg ↦ by
    have hfin : IsFiniteMeasure (volume.restrict (Ioc a c)) := ⟨by simp [Real.volume_Ioc]⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc a c))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_const (μ := volume.restrict (Ioc a c)) (1 : ℝ))
      (MemLp.of_bound hg.aestronglyMeasurable B
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ hB u (Ioc_subset_Icc_self hu)))
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hca.le] at hcs
    rwa [intervalIntegral.integral_of_le hac, intervalIntegral.integral_of_le hac]
  have hpow8 : ∀ ω : Ω, (∫ u in a..c, Z u ω) ^ 8 ≤ (c - a) ^ 7 * ∫ u in a..c, (Z u ω) ^ 8 :=
    fun ω ↦ by
      have h2 := hcs_int (hZ_cont ω)
      have h4 := hcs_int ((hZ_cont ω).pow 2)
      have h8 := hcs_int ((hZ_cont ω).pow 4)
      simp only [Pi.pow_apply] at h4 h8
      rw [intervalIntegral.integral_congr fun _ _ ↦ show ((Z _ ω) ^ 2) ^ 2 = (Z _ ω) ^ 4 by ring]
        at h4
      rw [intervalIntegral.integral_congr fun _ _ ↦ show ((Z _ ω) ^ 4) ^ 2 = (Z _ ω) ^ 8 by ring]
        at h8
      calc (∫ u in a..c, Z u ω) ^ 8 = ((∫ u in a..c, Z u ω) ^ 2) ^ 4 := by ring
        _ ≤ ((c - a) * ∫ u in a..c, (Z u ω) ^ 2) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) h2 4
        _ = (c - a) ^ 4 * ((∫ u in a..c, (Z u ω) ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ (c - a) ^ 4 * ((c - a) * ∫ u in a..c, (Z u ω) ^ 4) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h4 2) (by positivity)
        _ = (c - a) ^ 6 * (∫ u in a..c, (Z u ω) ^ 4) ^ 2 := by ring
        _ ≤ (c - a) ^ 6 * ((c - a) * ∫ u in a..c, (Z u ω) ^ 8) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (c - a) ^ 7 * ∫ u in a..c, (Z u ω) ^ 8 := by ring
  have hprod_int : Integrable (Function.uncurry fun u ω ↦ (Z u ω) ^ 8)
      ((volume.restrict (Ioc a c)).prod P) := by
    have hm : Measurable (Function.uncurry fun u ω ↦ (Z u ω) ^ 8) :=
      (measurable_id.pow_const 8).comp hZ_meas
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable]
    have hinner : ∀ u ∈ Ioc a c, ∫⁻ ω, ‖(Z u ω) ^ 8‖ₑ ∂P ≤ ENNReal.ofReal (M ^ 8) := fun u hu ↦ by
      obtain ⟨hi, hbd⟩ := hZ8 u (Ioc_subset_Icc_self hu)
      simp_rw [fun ω ↦ Real.eNorm_eq_ofReal (by positivity : 0 ≤ (Z u ω) ^ 8)]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal hbd
    calc ∫⁻ u in Ioc a c, ∫⁻ ω, ‖(Z u ω) ^ 8‖ₑ ∂P
        ≤ ∫⁻ _ in Ioc a c, ENNReal.ofReal (M ^ 8) := setLIntegral_mono' measurableSet_Ioc hinner
      _ = ENNReal.ofReal (M ^ 8) * volume (Ioc a c) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioc])
  have hI_meas : Measurable (fun ω ↦ ∫ u in a..c, Z u ω) := by
    simp_rw [intervalIntegral.integral_of_le hac]
    exact hZ_meas.stronglyMeasurable.integral_prod_left.measurable
  have hprod_swap : Integrable (Function.uncurry fun ω u ↦ (Z u ω) ^ 8)
      (P.prod (volume.restrict (Ioc a c))) := hprod_int.swap
  have hI8_dom : Integrable (fun ω ↦ (c - a) ^ 7 * ∫ u in a..c, (Z u ω) ^ 8) P := by
    simpa only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le hac] using
      hprod_swap.integral_prod_left.const_mul ((c - a) ^ 7)
  have hI8_int : Integrable (fun ω ↦ (∫ u in a..c, Z u ω) ^ 8) P :=
    hI8_dom.mono' (hI_meas.pow_const 8).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpow8 ω)
  refine ⟨hI8_int, ?_⟩
  have hinner_int : IntegrableOn (fun u ↦ ∫ ω, (Z u ω) ^ 8 ∂P) (Ioc a c) volume := by
    simpa only [IntegrableOn, Function.uncurry_apply_pair] using hprod_swap.integral_prod_right
  have hinner_le : ∫ u in Ioc a c, ∫ ω, (Z u ω) ^ 8 ∂P ≤ ∫ _ in Ioc a c, M ^ 8 :=
    setIntegral_mono_on hinner_int (integrableOn_const (by simp [Real.volume_Ioc]))
      measurableSet_Ioc fun u hu ↦ (hZ8 u (Ioc_subset_Icc_self hu)).2
  have hI8_eq : (fun ω ↦ ∫ u in a..c, (Z u ω) ^ 8) = fun ω ↦ ∫ u in Ioc a c, (Z u ω) ^ 8 :=
    funext fun ω ↦ intervalIntegral.integral_of_le hac
  have hswap_int : (∫ ω : Ω, (∫ u in Ioc a c, (Z u ω) ^ 8) ∂P) =
      ∫ u in Ioc a c, (∫ ω : Ω, (Z u ω) ^ 8 ∂P) := integral_integral_swap hprod_swap
  calc ∫ ω, (∫ u in a..c, Z u ω) ^ 8 ∂P
      ≤ ∫ ω, ((c - a) ^ 7 * ∫ u in a..c, (Z u ω) ^ 8) ∂P := integral_mono hI8_int hI8_dom hpow8
    _ = (c - a) ^ 7 * ∫ u in Ioc a c, (∫ ω, (Z u ω) ^ 8 ∂P) := by
        rw [integral_const_mul, hI8_eq, hswap_int]
    _ ≤ (c - a) ^ 7 * ∫ _ in Ioc a c, M ^ 8 := mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = (M * (c - a)) ^ 8 := by simp [sub_nonneg.mpr hac]; ring

private lemma eLpNorm_four_dyadicTrapInt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ℝ → Ω → ℝ}
    (hU_meas : ∀ u : ℝ, Measurable (U u))
    (hV_meas : Measurable (Function.uncurry V)) (hV_cont : ∀ ω : Ω, Continuous (fun u ↦ V u ω))
    {s t MU MV : ℝ} (hst : s ≤ t)
    (hU8 : ∀ u ∈ Icc s t, Integrable (fun ω ↦ (U u ω) ^ 8) P ∧ ∫ ω, (U u ω) ^ 8 ∂P ≤ MU ^ 8)
    (hV8 : ∀ u ∈ Icc s t, Integrable (fun ω ↦ (V u ω) ^ 8) P ∧ ∫ ω, (V u ω) ^ 8 ∂P ≤ MV ^ 8)
    (N : ℕ) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (2 ^ N),
      (((U (dyadicPt s t N k) ω - U s ω) + (U (dyadicPt s t N (k + 1)) ω - U s ω)) / 2) *
        (-(∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), V u ω))) 4 P ≤
      ENNReal.ofReal (((4 * MU) ^ 8 + MV ^ 8) ^ ((1 : ℝ) / 4) * (t - s)) := by
  let C : ℝ := ((4 * MU) ^ 8 + MV ^ 8) ^ ((1 : ℝ) / 4)
  let term : ℕ → Ω → ℝ := fun k ω ↦
    (((U (dyadicPt s t N k) ω - U s ω) + (U (dyadicPt s t N (k + 1)) ω - U s ω)) / 2) *
      (-(∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), V u ω))
  rw [show (fun ω ↦ ∑ k ∈ Finset.range (2 ^ N), term k ω) = ∑ k ∈ Finset.range (2 ^ N), term k by
    ext ω; simp]
  calc eLpNorm (∑ k ∈ Finset.range (2 ^ N), term k) 4 P
      ≤ ∑ k ∈ Finset.range (2 ^ N), eLpNorm (term k) 4 P := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k ∈ Finset.range (2 ^ N),
          ENNReal.ofReal (C * (dyadicPt s t N (k + 1) - dyadicPt s t N k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt := Finset.mem_range.mp hk
        let a_k := dyadicPt s t N k; let b_k := dyadicPt s t N (k + 1)
        have ha_mem := dyadicPt_mem_Icc hst N hk_lt.le; have hb_mem := dyadicPt_mem_Icc hst N hk_lt
        have hab : a_k ≤ b_k := monotone_dyadicPt hst N (Nat.le_succ k)
        rcases hab.eq_or_lt with heq_ab | hlt_ab
        · dsimp only [term]
          rw [show dyadicPt s t N k = dyadicPt s t N (k + 1) from heq_ab]
          simp [intervalIntegral.integral_same]
        have hΔ : 0 < b_k - a_k := sub_pos.mpr hlt_ab
        let L : Ω → ℝ := fun ω ↦ ((U a_k ω - U s ω) + (U b_k ω - U s ω)) / 2
        let R : Ω → ℝ := fun ω ↦ -(∫ u in a_k..b_k, V u ω) / (b_k - a_k)
        have hL_meas : Measurable L :=
          (((hU_meas a_k).sub (hU_meas s)).add ((hU_meas b_k).sub (hU_meas s))).div_const 2
        have hR_meas : Measurable R := by
          dsimp only [R]; simp_rw [intervalIntegral.integral_of_le hab]
          exact (hV_meas.stronglyMeasurable.integral_prod_left.measurable.neg).div_const _
        have hL_pt : ∀ ω : Ω, (L ω) ^ 8 ≤ (4 : ℝ) ^ 7 * ((U a_k ω) ^ 8 + (U b_k ω) ^ 8 +
            2 * (U s ω) ^ 8) := fun ω ↦ by
          have h1 : (L ω) ^ 2 ≤ (U a_k ω) ^ 2 + (U b_k ω) ^ 2 + 2 * (U s ω) ^ 2 := by
            have ha1 : (L ω) ^ 2 ≤ ((U a_k ω - U s ω) ^ 2 + (U b_k ω - U s ω) ^ 2) / 2 := by
              dsimp only [L]; nlinarith [sq_nonneg (U a_k ω - U b_k ω)]
            nlinarith [sq_nonneg (U a_k ω + U s ω), sq_nonneg (U b_k ω + U s ω)]
          have h2 : ((U a_k ω) ^ 2 + (U b_k ω) ^ 2 + 2 * (U s ω) ^ 2) ^ 4 ≤
              (4 : ℝ) ^ 3 * ((U a_k ω) ^ 8 + (U b_k ω) ^ 8 + 2 * (U s ω) ^ 8) := by
            nlinarith [sq_nonneg ((U a_k ω) ^ 2 - (U b_k ω) ^ 2),
              sq_nonneg ((U a_k ω) ^ 2 - (U s ω) ^ 2), sq_nonneg ((U b_k ω) ^ 2 - (U s ω) ^ 2),
              sq_nonneg ((U a_k ω) ^ 4 - (U b_k ω) ^ 4), sq_nonneg ((U a_k ω) ^ 4 - (U s ω) ^ 4),
              sq_nonneg ((U b_k ω) ^ 4 - (U s ω) ^ 4),
              sq_nonneg ((U a_k ω) ^ 2 + (U b_k ω) ^ 2 + 2 * (U s ω) ^ 2)]
          have hnn : 0 ≤ (U a_k ω) ^ 8 + (U b_k ω) ^ 8 + 2 * (U s ω) ^ 8 := by positivity
          calc (L ω) ^ 8 = ((L ω) ^ 2) ^ 4 := by ring
            _ ≤ ((U a_k ω) ^ 2 + (U b_k ω) ^ 2 + 2 * (U s ω) ^ 2) ^ 4 :=
                pow_le_pow_left₀ (sq_nonneg _) h1 4
            _ ≤ (4 : ℝ) ^ 7 * ((U a_k ω) ^ 8 + (U b_k ω) ^ 8 + 2 * (U s ω) ^ 8) := by linarith
        obtain ⟨hi_a, bd_a⟩ := hU8 a_k ha_mem; obtain ⟨hi_b, bd_b⟩ := hU8 b_k hb_mem
        obtain ⟨hi_s, bd_s⟩ := hU8 s (left_mem_Icc.mpr hst)
        have hL8_dom := ((hi_a.add hi_b).add (hi_s.const_mul 2)).const_mul ((4 : ℝ) ^ 7)
        have hL8_i : Integrable (fun ω ↦ (L ω) ^ 8) P := hL8_dom.mono'
          (hL_meas.pow_const 8).aestronglyMeasurable (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hL_pt ω)
        have hL8_bd : ∫ ω, (L ω) ^ 8 ∂P ≤ (4 * MU) ^ 8 := by
          have hadd1 := integral_add (hi_a.add hi_b) (hi_s.const_mul 2)
          have hadd2 := integral_add hi_a hi_b
          simp only [Pi.add_apply] at hadd1 hadd2
          calc ∫ ω, (L ω) ^ 8 ∂P
              ≤ ∫ ω, (4 : ℝ) ^ 7 * (U a_k ω ^ 8 + U b_k ω ^ 8 + 2 * U s ω ^ 8) ∂P :=
                integral_mono hL8_i hL8_dom hL_pt
            _ = (4 : ℝ) ^ 7 * (∫ ω, U a_k ω ^ 8 ∂P + ∫ ω, U b_k ω ^ 8 ∂P +
                  2 * ∫ ω, U s ω ^ 8 ∂P) := by
                rw [integral_const_mul, hadd1, hadd2, integral_const_mul]
            _ ≤ (4 : ℝ) ^ 7 * (MU ^ 8 + MU ^ 8 + 2 * MU ^ 8) := by gcongr
            _ = (4 * MU) ^ 8 := by ring
        obtain ⟨hi_I, bd_I⟩ := integral_intervalIntegral_pow_eight_le hV_meas hV_cont hab
          fun u hu ↦ hV8 u (Icc_subset_Icc ha_mem.1 hb_mem.2 hu)
        have hR_eq : (fun ω ↦ (R ω) ^ 8) = fun ω ↦ (∫ u in a_k..b_k, V u ω) ^ 8 / (b_k - a_k) ^ 8 :=
          funext fun ω ↦ by dsimp only [R]; rw [div_pow, Even.neg_pow (by decide : Even 8)]
        have hR8_bd : ∫ ω, (R ω) ^ 8 ∂P ≤ MV ^ 8 := by
          rw [hR_eq, integral_div, div_le_iff₀ (by positivity)]; exact bd_I.trans_eq (by ring)
        obtain ⟨hi_LR, bd_LR⟩ :=
          integral_pow_four_mul_le hL_meas hR_meas hL8_i (hR_eq ▸ hi_I.div_const _)
        have hterm_pt : ∀ ω : Ω, term k ω = (b_k - a_k) * (L ω * R ω) := fun ω ↦ by
          dsimp only [term, L, R]; rw [mul_comm (b_k - a_k), mul_assoc, div_mul_cancel₀ _ hΔ.ne']
        have hterm_eq : (fun ω ↦ (term k ω) ^ 4) = fun ω ↦ (b_k - a_k) ^ 4 * (L ω * R ω) ^ 4 :=
          funext fun ω ↦ by rw [hterm_pt ω, mul_pow]
        refine eLpNorm_four_le_of_integral_pow_four
          ((show term k = fun ω ↦ (b_k - a_k) * (L ω * R ω) from funext hterm_pt) ▸
            measurable_const.mul (hL_meas.mul hR_meas)) (hterm_eq ▸ hi_LR.const_mul _)
          (by positivity) ?_
        rw [hterm_eq, integral_const_mul]
        calc (b_k - a_k) ^ 4 * ∫ ω, (L ω * R ω) ^ 4 ∂P
              ≤ (b_k - a_k) ^ 4 * ((4 * MU) ^ 8 + MV ^ 8) :=
                mul_le_mul_of_nonneg_left (bd_LR.trans (add_le_add hL8_bd hR8_bd)) (by positivity)
            _ = (C * (b_k - a_k)) ^ 4 := by
                have hCpow : C ^ 4 = (4 * MU) ^ 8 + MV ^ 8 := by
                  dsimp only [C]; rw [← Real.rpow_natCast _ 4, Nat.cast_ofNat,
                    ← Real.rpow_mul (by positivity), show (1 / 4 : ℝ) * 4 = 1 by norm_num,
                    Real.rpow_one]
                rw [mul_pow C (b_k - a_k) 4, hCpow, mul_comm]
    _ = ENNReal.ofReal (C * (t - s)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (sub_nonneg.mpr (monotone_dyadicPt hst N (Nat.le_succ k))),
          ← Finset.mul_sum, Finset.sum_range_sub, dyadicPt_two_pow, dyadicPt_zero]

lemma tendsto_eLpNorm_two_of_ae_tendsto_of_integral_pow_four_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ N : ℕ, Measurable (f N))
    (hf_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ f N ω) atTop (𝓝 0))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hf4 : ∀ N : ℕ, Integrable (fun ω ↦ (f N ω) ^ 4) P ∧ ∫ ω, (f N ω) ^ 4 ∂P ≤ M) :
    Tendsto (fun N : ℕ ↦ eLpNorm (f N) 2 P) atTop (𝓝 0) := by
  have hmem2 : ∀ N : ℕ, MemLp (f N) 2 P := fun N ↦
    (memLp_four_of_integrable_pow_four (hf_meas N) (hf4 N).1).mono_exponent (by norm_num)
  have hint2_tend : Tendsto (fun N : ℕ ↦ ∫ ω, (f N ω) ^ 2 ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := Real.sqrt (ε / 2)
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr (half_pos hε)
    let A : ℕ → Set Ω := fun N ↦ {ω | δ < |f N ω|}
    have hA_meas : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hf_meas N))
    have hA_tend : Tendsto (fun N ↦ ∫ ω, (A N).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) atTop (𝓝 0) := by
      rw [← integral_zero Ω ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ ((integrable_const (1 : ℝ)).indicator (hA_meas N)).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun N ↦ .of_forall fun ω ↦ by by_cases hω : ω ∈ A N <;> simp [hω]) ?_
      filter_upwards [hf_ae] with ω hω
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hω) δ hδ0)
      exact tendsto_atTop_nhds.mpr fun U h0U _ ↦ ⟨N₀, fun N hN ↦ by
        have hnot : ω ∉ A N := by
          simp only [A, Set.mem_ofPred_eq, not_lt]
          have h := hN₀ N hN; rw [Real.dist_eq, sub_zero] at h; exact h.le
        simpa [Set.indicator_of_notMem hnot] using h0U⟩
    let η : ℝ := (ε / (3 * (M + 1))) ^ 2
    filter_upwards [(tendsto_order.mp hA_tend).2 η (by positivity)] with N hN
    have hint_f2 : Integrable (fun ω ↦ (f N ω) ^ 2) P := (hmem2 N).integrable_sq
    have hint_ind : Integrable (fun ω ↦ (f N ω) ^ 2 * (A N).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      (hint_f2.indicator (hA_meas N)).congr (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ A N <;> simp [hω])
    have h1 : MemLp (fun ω ↦ (f N ω) ^ 2) 2 P := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
        ENNReal.ofNat_ne_top ((hf_meas N).pow_const 2).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      have heq : (∫⁻ ω, ‖(f N ω) ^ 2‖ₑ ^ (2 : ℝ) ∂P) = ENNReal.ofReal (∫ ω, (f N ω) ^ 4 ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hf4 N).1 (.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun ω ↦ by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            Real.eNorm_eq_ofReal (sq_nonneg _), ← ENNReal.ofReal_pow (sq_nonneg _)]
          congr 1; ring
      rw [heq]; exact ENNReal.ofReal_lt_top
    have hmul := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1
      ((memLp_const (1 : ℝ)).indicator (hA_meas N).nullMeasurableSet)
    rw [integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring :
        (fun ω ↦ ((f N ω) ^ 2) ^ 2) =ᵐ[P] fun ω ↦ (f N ω) ^ 4),
      integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A N <;> simp [hω] :
        (fun ω ↦ ((A N).indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =ᵐ[P]
          fun ω ↦ (A N).indicator (fun _ ↦ (1 : ℝ)) ω)] at hmul
    have hcs : ∫ ω, (f N ω) ^ 2 * (A N).indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
        Real.sqrt (∫ ω, (f N ω) ^ 4 ∂P) * Real.sqrt (∫ ω, (A N).indicator (fun _ ↦ 1) ω ∂P) :=
      (Real.le_sqrt_of_sq_le hmul).trans_eq
        (Real.sqrt_mul (integral_nonneg fun _ ↦ by positivity) _)
    have h_f4_sqrt : Real.sqrt (∫ ω, (f N ω) ^ 4 ∂P) ≤ M + 1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (hf4 N).2.trans (by nlinarith [sq_nonneg M])⟩
    have h_ind_sqrt : Real.sqrt (∫ ω, (A N).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) ≤
        ε / (3 * (M + 1)) := Real.sqrt_le_iff.mpr ⟨by positivity, hN.le⟩
    have hmul_le := mul_le_mul h_f4_sqrt h_ind_sqrt (Real.sqrt_nonneg _) (by positivity)
    have hpt_bd : ∀ ω : Ω, (f N ω) ^ 2 ≤ δ ^ 2 + (f N ω) ^ 2 * (A N).indicator (fun _ ↦ 1) ω :=
      fun ω ↦ by
        by_cases hω : ω ∈ A N
        · simp only [Set.indicator_of_mem hω, mul_one]; linarith [sq_nonneg δ]
        · have hle : |f N ω| ≤ δ := by simpa only [A, Set.mem_ofPred_eq, not_lt] using hω
          rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
          exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hle 2)
    have hfrac : (M + 1) * (ε / (3 * (M + 1))) = ε / 3 := by field_simp
    have hδ_sq : δ ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
    have hsum_bd : ∫ ω, (f N ω) ^ 2 ∂P < ε := by
      calc ∫ ω, (f N ω) ^ 2 ∂P
          ≤ ∫ ω, (δ ^ 2 + (f N ω) ^ 2 * (A N).indicator (fun _ ↦ (1 : ℝ)) ω) ∂P :=
            integral_mono hint_f2 ((integrable_const (δ ^ 2)).add hint_ind) hpt_bd
        _ = δ ^ 2 + ∫ ω, (f N ω) ^ 2 * (A N).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
            rw [integral_add (integrable_const _) hint_ind, integral_const, probReal_univ, one_smul]
        _ ≤ 5 / 6 * ε := by linarith
        _ < ε := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hsum_bd
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  rcases eq_top_or_lt_top η with rfl | hη_top
  · exact .of_forall fun _ ↦ le_top
  let r : ℝ := η.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hη.ne' hη_top.ne
  filter_upwards [(tendsto_order.mp hint2_tend).2 (r ^ 2) (sq_pos_of_pos hr_pos)] with N hN
  have hsq : (eLpNorm (f N) 2 P).toReal ^ 2 ≤ r ^ 2 :=
    (RoughPath.eLpNorm_two_toReal_sq (hmem2 N)).trans_le hN.le
  rw [← ENNReal.ofReal_toReal (hmem2 N).eLpNorm_ne_top]
  exact (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ ENNReal.toReal_nonneg hr_pos.le).mp hsq)).trans_eq
    (ENNReal.ofReal_toReal hη_top.ne)

lemma integral_pow_four_lim_le_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf_meas : ∀ N : ℕ, Measurable (f N))
    (hg_meas : AEStronglyMeasurable g P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ f N ω) atTop (𝓝 (g ω)))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hf : ∀ N : ℕ, Integrable (fun ω ↦ (f N ω) ^ 4) P ∧ ∫ ω, (f N ω) ^ 4 ∂P ≤ B) :
    Integrable (fun ω ↦ (g ω) ^ 4) P ∧ ∫ ω, (g ω) ^ 4 ∂P ≤ B := by
  have hae_liminf : (fun ω ↦ ‖(g ω) ^ 4‖ₑ) =ᵐ[P]
      fun ω ↦ Filter.liminf (fun N ↦ ‖(f N ω) ^ 4‖ₑ) atTop := by
    filter_upwards [hlim] with ω hω
    exact (((continuous_eNorm.comp (continuous_pow 4)).tendsto (g ω)).comp hω).liminf_eq.symm
  have hfatou : (∫⁻ ω, ‖(g ω) ^ 4‖ₑ ∂P) ≤
      Filter.liminf (fun N ↦ ∫⁻ ω, ‖(f N ω) ^ 4‖ₑ ∂P) atTop := by
    rw [lintegral_congr_ae hae_liminf]
    exact lintegral_liminf_le' fun N ↦ ((hf_meas N).pow_const 4).eNorm.aemeasurable
  have hN_bd : ∀ N : ℕ, (∫⁻ ω, ‖(f N ω) ^ 4‖ₑ ∂P) ≤ ENNReal.ofReal B := fun N ↦ by
    simp_rw [fun ω ↦ Real.eNorm_eq_ofReal (by positivity : 0 ≤ (f N ω) ^ 4)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hf N).1 (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (hf N).2
  have hlim_bd : Filter.liminf (fun N ↦ ∫⁻ ω, ‖(f N ω) ^ 4‖ₑ ∂P) atTop ≤ ENNReal.ofReal B :=
    Filter.liminf_le_of_frequently_le' (Eventually.of_forall hN_bd).frequently
  have hlint_le := hfatou.trans hlim_bd
  have hgi : Integrable (fun ω ↦ (g ω) ^ 4) P :=
    ⟨hg_meas.pow 4, hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hgi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB0,
    ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun _ ↦ by positivity)]
  simpa only [fun ω ↦ Real.eNorm_eq_ofReal (by positivity : 0 ≤ (g ω) ^ 4)] using hlint_le

private lemma pow_eight_add_le (a b : ℝ) : (a + b) ^ 8 ≤ (2 : ℝ) ^ 7 * (a ^ 8 + b ^ 8) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 4 ≤ 8 * (a ^ 8 + b ^ 8) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 4 - b ^ 4), sq_nonneg (a ^ 2 + b ^ 2)]
  have hnn : 0 ≤ a ^ 8 + b ^ 8 := by positivity
  calc (a + b) ^ 8 = ((a + b) ^ 2) ^ 4 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) h1 4
    _ ≤ (2 : ℝ) ^ 7 * (a ^ 8 + b ^ 8) := by linarith

private lemma pow_eight_sub_le (a b : ℝ) : (a - b) ^ 8 ≤ (2 : ℝ) ^ 7 * (a ^ 8 + b ^ 8) := by
  simpa only [sub_eq_add_neg, Even.neg_pow (by decide : Even 8)] using pow_eight_add_le a (-b)

private lemma fouStationaryCont_ae_fouProcess {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∀ u : ℝ, 0 ≤ u →
      fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω =
        fouProcess (Matrix.diagonal lam) (σ • 1)
          (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ 0 ω) (fun r _ ↦ B r ω) u () := by
  have hint0_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun r ↦ (Matrix.diagonal lam * NormedSpace.exp (r • Matrix.diagonal lam) *
        (σ • 1)).mulVec (B r ω)) (Iic 0) := by
    filter_upwards [hB.ae_integrableOn_fouStationary_Iic hΓ σ] with ω hω
    exact (hω 0).congr_fun (fun r _ ↦ by dsimp only; simp only [zero_sub, neg_neg])
      measurableSet_Iic
  filter_upwards [ae_fouStationaryCont_eq hB (Matrix.diagonal lam) hΓ σ, hint0_ae] with
    ω hstat hint0 u hu
  rw [hstat u, hstat 0]
  exact fouStationary_eq_fouProcess_of_nonneg (Matrix.diagonal lam) (σ • 1)
    (hB.continuous_paths ω) (hB.eval_zero ω) hint0 hu

private lemma fouStationaryCont_sub_smul_ae_decomp {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i j : Fin d) (N : ℕ) :
    let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
    let D : ℝ → Ω → Fin d → ℝ :=
      fun r ω ↦ Xbar r ω - (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (B r ω)
    (fun ω ↦ dyadicAnchoredStratMatrix d (Xbar · ω) s t N i j -
        σ ^ 2 * dyadicAnchoredStratMatrix d (B · ω) s t N i j) =ᵐ[P]
      fun ω ↦
        σ * (∑ k ∈ Finset.range (2 ^ N),
          (((B (dyadicPt s t N k) ω i - B s ω i) +
              (B (dyadicPt s t N (k + 1)) ω i - B s ω i)) / 2) *
            (-(∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), lam j * Xbar u ω j))) +
        σ * ((D t ω i - D s ω i) * (B t ω j - B s ω j) -
          ∑ k ∈ Finset.range (2 ^ N),
            (((B (dyadicPt s t N k) ω j - B s ω j) +
                (B (dyadicPt s t N (k + 1)) ω j - B s ω j)) / 2) *
              (-(∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), lam i * Xbar u ω i))) +
        ∑ k ∈ Finset.range (2 ^ N),
          (((D (dyadicPt s t N k) ω i - D s ω i) +
              (D (dyadicPt s t N (k + 1)) ω i - D s ω i)) / 2) *
            (-(∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), lam j * Xbar u ω j)) := by
  intro Xbar D
  let Γ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
  let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
  filter_upwards [fouStationaryCont_ae_fouProcess hB hΓ σ] with ω hω
  let x : ℝ → (Fin d → ℝ) := fun r ↦ fouProcess Γ S (Xbar 0 ω) (fun u _ ↦ B u ω) r ()
  have hD_sub : ∀ r ∈ Icc s t, ∀ q : Fin d, (x r - S.mulVec (B r ω)) q = D r ω q :=
    fun r hr q ↦ by dsimp only [x, D]; rw [← hω r (hs.trans hr.1)]
  have hftc_q : ∀ (q : Fin d) (k : ℕ), k < 2 ^ N →
      (x (dyadicPt s t N (k + 1)) - S.mulVec (B (dyadicPt s t N (k + 1)) ω)) q -
        (x (dyadicPt s t N k) - S.mulVec (B (dyadicPt s t N k) ω)) q =
      -(∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), lam q * Xbar u ω q) :=
    fun q k hk_lt ↦ by
      have ha_m := dyadicPt_mem_Icc hst N hk_lt.le; have hab :=
        monotone_dyadicPt hst N (Nat.le_succ k)
      let gq : ℝ → ℝ := fun u ↦ (Γ.mulVec (x u)) q
      have hgq_c : Continuous gq := (continuous_apply q).comp
        ((Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp
          (continuous_fouProcess Γ S (Xbar 0 ω) (B := fun u _ ↦ B u ω) (ω := ())
            (hB.continuous_paths ω)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := dyadicPt s t N k) (b := dyadicPt s t N (k + 1))
        (f := fun u ↦ (x u - S.mulVec (B u ω)) q) (f' := fun u ↦ -gq u)
        (fun u _ ↦ hasDerivAt_fouProcess_sub_mulVec Γ S (Xbar 0 ω)
          (B := fun r (_ : Unit) ↦ B r ω) (ω := ()) (hB.continuous_paths ω) u q)
        (hgq_c.neg.intervalIntegrable (dyadicPt s t N k) (dyadicPt s t N (k + 1)))
      rw [intervalIntegral.integral_neg] at hftc
      have hcongr : (∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), gq u) =
          ∫ u in (dyadicPt s t N k)..(dyadicPt s t N (k + 1)), lam q * Xbar u ω q :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hab] at hu
          dsimp only [gq, x, Γ]; rw [Matrix.mulVec_diagonal, ← hω u (hs.trans (ha_m.1.trans hu.1))]
      rw [← hcongr]; linarith
  have hfX_eq : dyadicAnchoredStratMatrix d (Xbar · ω) s t N i j =
      dyadicAnchoredStratMatrix d x s t N i j := by
    simp only [dyadicAnchoredStratMatrix_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk; dsimp only [Xbar]
    rw [hω _ (hs.trans (dyadicPt_mem_Icc hst N hk_lt.le).1),
      hω _ (hs.trans (dyadicPt_mem_Icc hst N hk_lt).1), hω _ hs]
  have halg := dyadicAnchoredStratMatrix_fouProcess_sub_smul_sq Γ σ (Xbar 0 ω) (B · ω) s t N i j
  dsimp only at halg; rw [hfX_eq, halg]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (σ * ·) (Finset.sum_congr rfl fun k hk ↦ by rw [hftc_q j k (Finset.mem_range.mp hk)]))
    (congrArg (σ * ·) ?_)) ?_
  · rw [Finset.sum_congr rfl fun k hk ↦ by
        have hk_lt := Finset.mem_range.mp hk
        rw [hD_sub _ (dyadicPt_mem_Icc hst N hk_lt.le) i,
          hD_sub _ (dyadicPt_mem_Icc hst N hk_lt) i, hD_sub s (left_mem_Icc.mpr hst) i],
      dyadicTrap_summation_by_parts (fun r ↦ D r ω i) (fun r ↦ B r ω j) s t N]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [← hD_sub _ (dyadicPt_mem_Icc hst N hk_lt) i,
      ← hD_sub _ (dyadicPt_mem_Icc hst N hk_lt.le) i, hftc_q i k hk_lt]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [hD_sub _ (dyadicPt_mem_Icc hst N hk_lt.le) i, hD_sub _ (dyadicPt_mem_Icc hst N hk_lt) i,
      hD_sub s (left_mem_Icc.mpr hst) i, hftc_q j k hk_lt]

private lemma fouStationaryCont_coord_pow_eight_bounds {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H)
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P)
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {s t : ℝ} (q : Fin d) :
    (∃ MB : ℝ, 0 ≤ MB ∧ ∀ u ∈ Icc s t,
      Integrable (fun ω ↦ (B u ω q) ^ 8) P ∧ ∫ ω, (B u ω q) ^ 8 ∂P ≤ MB ^ 8) ∧
    (∃ MX : ℝ, 0 ≤ MX ∧ ∀ u ∈ Icc s t,
      Integrable (fun ω ↦ (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω q) ^ 8) P ∧
        ∫ ω, (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω q) ^ 8 ∂P ≤ MX ^ 8) := by
  refine ⟨?_, ?_⟩
  · refine integral_pow_eight_le_of_centered_gaussian (hB.coord q).isGaussianProcess
      (fun u ↦ (measurable_pi_apply q).comp (hB.measurable_eval u))
      (fun u ↦ hB.integral_eval u q) (V := (max |s| |t|) ^ (2 * H)) fun u hu ↦ ?_
    rw [(hB.coord q).integral_sq u]
    have hu_le : |u| ≤ max |s| |t| := abs_le.mpr ⟨by
      have := neg_abs_le s; have := le_max_left |s| |t|; linarith [hu.1], by
      have := le_abs_self t; have := le_max_right |s| |t|; linarith [hu.2]⟩
    exact Real.rpow_le_rpow (abs_nonneg _) hu_le (by positivity)
  · obtain ⟨M, hM0, hM⟩ := integral_pow_eight_le_of_centered_gaussian
      (isGaussianProcess_fouStationary1DCont (hB.coord q) σ (hlam q))
      (fun u ↦ measurable_fouStationary1DCont (hB.coord q) σ (hlam q) u)
      (fun u ↦ integral_fouStationary1DCont (hB.coord q) σ (hlam q) u)
      (V := fouStationaryCov H σ (lam q) 0)
      (fun u _ ↦ (integral_sq_fouStationary1DCont_eq (hB.coord q) σ (hlam q) u).le)
    refine ⟨M, hM0, fun u hu ↦ ?_⟩
    have hae8 : (fun ω ↦ (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω q) ^ 8) =ᵐ[P]
        fun ω ↦ (fouStationary1DCont (hB.coord q) σ (hlam q) u ω) ^ 8 :=
      (ae_fouStationaryCont_diagonal_apply hB hlam hΓ σ).mono fun ω hω ↦ by
        dsimp only; rw [hω u q]
    exact ⟨(hM u hu).1.congr hae8.symm, (integral_congr_ae hae8).trans_le (hM u hu).2⟩

private lemma fouStationaryCont_drift_pow_eight_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {lam : Fin d → ℝ}
    (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ) {s t MX MB : ℝ} (hMX0 : 0 ≤ MX) (hMB0 : 0 ≤ MB)
    (i : Fin d)
    (hXi8 : ∀ u ∈ Icc s t,
      Integrable (fun ω ↦ (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω i) ^ 8) P ∧
        ∫ ω, (fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω i) ^ 8 ∂P ≤ MX ^ 8)
    (hBi8 : ∀ u ∈ Icc s t, Integrable (fun ω ↦ (B u ω i) ^ 8) P ∧
      ∫ ω, (B u ω i) ^ 8 ∂P ≤ MB ^ 8) :
    ∀ u ∈ Icc s t,
      Integrable (fun ω ↦ ((fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω -
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (B u ω)) i) ^ 8) P ∧
        ∫ ω, ((fouStationaryCont hB (Matrix.diagonal lam) hΓ σ u ω -
          (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (B u ω)) i) ^ 8 ∂P ≤
          (2 * max MX (|σ| * MB)) ^ 8 := fun u hu ↦ by
  let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  let S : Matrix (Fin d) (Fin d) ℝ := σ • 1
  have hD_meas : Measurable (fun ω ↦ Xbar u ω - S.mulVec (B u ω)) :=
    (measurable_fouStationaryCont hB _ hΓ σ u).sub
      ((Matrix.mulVecLin S).toContinuousLinearMap.continuous.measurable.comp (hB.measurable_eval u))
  have hDeq : ∀ ω : Ω, (Xbar u ω - S.mulVec (B u ω)) i = Xbar u ω i - σ * B u ω i := fun ω ↦ by
    simp [S, Matrix.smul_mulVec, Matrix.one_mulVec]
  obtain ⟨hXi, bdX⟩ := hXi8 u hu; obtain ⟨hBi, bdB⟩ := hBi8 u hu
  have hBi' : Integrable (fun ω ↦ (σ * B u ω i) ^ 8) P :=
    (hBi.const_mul (σ ^ 8)).congr (.of_forall fun ω ↦ by dsimp only; ring)
  have hdom := (hXi.add hBi').const_mul ((2 : ℝ) ^ 7)
  have hint : Integrable (fun ω ↦ ((Xbar u ω - S.mulVec (B u ω)) i) ^ 8) P :=
    hdom.mono' (((measurable_pi_apply i).comp hD_meas).pow_const 8).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hDeq]; exact pow_eight_sub_le _ _)
  refine ⟨hint, ?_⟩
  have hBin : ∫ ω, (σ * B u ω i) ^ 8 ∂P ≤ (|σ| * MB) ^ 8 := by
    rw [show (fun ω ↦ (σ * B u ω i) ^ 8) = fun ω ↦ σ ^ 8 * (B u ω i) ^ 8 from
      funext fun _ ↦ by ring, integral_const_mul, mul_pow, ← Even.pow_abs (by decide : Even 8)]
    exact mul_le_mul_of_nonneg_left bdB (by positivity)
  have hX_le := pow_le_pow_left₀ hMX0 (le_max_left MX (|σ| * MB)) 8
  have hB_le := pow_le_pow_left₀ (mul_nonneg (abs_nonneg σ) hMB0) (le_max_right MX (|σ| * MB)) 8
  calc ∫ ω, ((Xbar u ω - S.mulVec (B u ω)) i) ^ 8 ∂P
      ≤ ∫ ω, (2 : ℝ) ^ 7 * ((Xbar u ω i) ^ 8 + (σ * B u ω i) ^ 8) ∂P :=
        integral_mono hint hdom fun ω ↦ by rw [hDeq]; exact pow_eight_sub_le _ _
    _ = (2 : ℝ) ^ 7 * (∫ ω, (Xbar u ω i) ^ 8 ∂P + ∫ ω, (σ * B u ω i) ^ 8 ∂P) := by
        rw [integral_const_mul, integral_add hXi hBi']
    _ ≤ (2 : ℝ) ^ 7 * (MX ^ 8 + (|σ| * MB) ^ 8) := by gcongr
    _ ≤ (2 : ℝ) ^ 7 * ((max MX (|σ| * MB)) ^ 8 + (max MX (|σ| * MB)) ^ 8) := by gcongr
    _ = (2 * max MX (|σ| * MB)) ^ 8 := by ring

private lemma eLpNorm_four_end_sub_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : ℝ → Ω → ℝ} (hU_meas : ∀ u, Measurable (U u)) (hV_meas : ∀ u, Measurable (V u))
    {s t MU MV : ℝ} (hst : s ≤ t) (hMU0 : 0 ≤ MU) (hMV0 : 0 ≤ MV)
    (hU8 : ∀ u ∈ Icc s t, Integrable (fun ω ↦ (U u ω) ^ 8) P ∧ ∫ ω, (U u ω) ^ 8 ∂P ≤ MU ^ 8)
    (hV8 : ∀ u ∈ Icc s t, Integrable (fun ω ↦ (V u ω) ^ 8) P ∧ ∫ ω, (V u ω) ^ 8 ∂P ≤ MV ^ 8) :
    eLpNorm (fun ω ↦ (U t ω - U s ω) * (V t ω - V s ω)) 4 P ≤
      ENNReal.ofReal (((2 * MU) ^ 8 + (2 * MV) ^ 8) ^ ((1 : ℝ) / 4)) := by
  have hsub8 : ∀ {W : ℝ → Ω → ℝ} {MW : ℝ}, (∀ u, Measurable (W u)) → 0 ≤ MW →
      (∀ u ∈ Icc s t, Integrable (fun ω ↦ (W u ω) ^ 8) P ∧ ∫ ω, (W u ω) ^ 8 ∂P ≤ MW ^ 8) →
      Integrable (fun ω ↦ (W t ω - W s ω) ^ 8) P ∧
        ∫ ω, (W t ω - W s ω) ^ 8 ∂P ≤ (2 * MW) ^ 8 := fun {W MW} hWm hMW0 hW8 ↦ by
    obtain ⟨ht, bdt⟩ := hW8 t (right_mem_Icc.mpr hst)
    obtain ⟨hs', bds⟩ := hW8 s (left_mem_Icc.mpr hst)
    have hdom := (ht.add hs').const_mul ((2 : ℝ) ^ 7)
    have hi := hdom.mono' (((hWm t).sub (hWm s)).pow_const 8).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_eight_sub_le _ _)
    have hadd : ∫ ω, (W t ω ^ 8 + W s ω ^ 8) ∂P =
        ∫ ω, W t ω ^ 8 ∂P + ∫ ω, W s ω ^ 8 ∂P := integral_add ht hs'
    refine ⟨hi, (integral_mono hi hdom fun _ ↦ pow_eight_sub_le _ _).trans ?_⟩
    rw [integral_const_mul]; change (2 : ℝ) ^ 7 * ∫ ω, (W t ω ^ 8 + W s ω ^ 8) ∂P ≤ _
    rw [hadd]
    calc (2 : ℝ) ^ 7 * (∫ ω, (W t ω) ^ 8 ∂P + ∫ ω, (W s ω) ^ 8 ∂P)
        ≤ (2 : ℝ) ^ 7 * (MW ^ 8 + MW ^ 8) := by gcongr
      _ = (2 * MW) ^ 8 := by ring
  obtain ⟨hU8', bdU'⟩ := hsub8 hU_meas hMU0 hU8; obtain ⟨hV8', bdV'⟩ := hsub8 hV_meas hMV0 hV8
  obtain ⟨hi_p, bdp⟩ := integral_pow_four_mul_le
    ((hU_meas t).sub (hU_meas s)) ((hV_meas t).sub (hV_meas s)) hU8' hV8'
  refine eLpNorm_four_le_of_integral_pow_four
    (((hU_meas t).sub (hU_meas s)).mul ((hV_meas t).sub (hV_meas s))) hi_p (by positivity)
    ((bdp.trans (add_le_add bdU' bdV')).trans_eq ?_)
  rw [← Real.rpow_natCast _ 4, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
    show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]

private lemma eLpNorm_four_comb_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (σ : ℝ)
    {S1 S2 Bnd S3 : Ω → ℝ} {C1 C2 CB : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCB : 0 ≤ CB)
    (hS1 : eLpNorm S1 4 P ≤ ENNReal.ofReal C1) (hS2 : eLpNorm S2 4 P ≤ ENNReal.ofReal C1)
    (hBnd : eLpNorm Bnd 4 P ≤ ENNReal.ofReal CB) (hS3 : eLpNorm S3 4 P ≤ ENNReal.ofReal C2) :
    eLpNorm (fun ω ↦ σ * S1 ω + σ * (Bnd ω - S2 ω) + S3 ω) 4 P ≤
      ENNReal.ofReal (|σ| * C1 + |σ| * (CB + C1) + C2) := by
  have hsmul : ∀ {T : Ω → ℝ} {C : ℝ}, eLpNorm T 4 P ≤ ENNReal.ofReal C →
      eLpNorm (σ • T) 4 P ≤ ENNReal.ofReal (|σ| * C) := fun hT ↦ by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg σ)]
    exact mul_le_mul_of_nonneg_left hT zero_le
  have hBndS2 : eLpNorm (fun ω ↦ Bnd ω - S2 ω) 4 P ≤ ENNReal.ofReal (CB + C1) :=
    (eLpNorm_sub_le (by norm_num)).trans
      ((add_le_add hBnd hS2).trans_eq (by rw [← ENNReal.ofReal_add hCB hC1]))
  have h12 : eLpNorm (fun ω ↦ σ * S1 ω + σ * (Bnd ω - S2 ω)) 4 P ≤
      ENNReal.ofReal (|σ| * C1 + |σ| * (CB + C1)) :=
    (eLpNorm_add_le (by norm_num)).trans ((add_le_add (hsmul hS1) (hsmul hBndS2)).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]))
  exact (eLpNorm_add_le (by norm_num)).trans
    ((add_le_add h12 hS3).trans_eq (by rw [← ENNReal.ofReal_add (by positivity) hC2]))

private lemma fouStationaryCont_eLpNorm_sub_smul_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H)
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin d) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ N : ℕ,
      eLpNorm (fun ω ↦
        dyadicAnchoredStratMatrix d
            (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω) s t N i j -
          σ ^ 2 * dyadicAnchoredStratMatrix d (B · ω) s t N i j) 4 P ≤
        ENNReal.ofReal C_rem := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Xbar := fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  have hX_meas := measurable_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  have hX_cont := continuous_fouStationaryCont hB (Matrix.diagonal lam) hΓ σ
  have hX_unc := measurable_uncurry_of_continuous_of_measurable hX_cont hX_meas
  have hB_m (r : ℝ) (q : Fin d) : Measurable (fun ω ↦ B r ω q) :=
    (measurable_pi_apply q).comp (hB.measurable_eval r)
  obtain ⟨⟨MBi, hMBi0, hMBi⟩, ⟨MXi, hMXi0, hMXi⟩⟩ :=
    fouStationaryCont_coord_pow_eight_bounds hH0 hB hlam hΓ σ i (s := s) (t := t)
  obtain ⟨⟨MBj, hMBj0, hMBj⟩, ⟨MXj, hMXj0, hMXj⟩⟩ :=
    fouStationaryCont_coord_pow_eight_bounds hH0 hB hlam hΓ σ j (s := s) (t := t)
  let MB : ℝ := max MBi MBj; let MX : ℝ := max MXi MXj
  have hMB0 : 0 ≤ MB := le_max_of_le_left hMBi0; have hMX0 : 0 ≤ MX := le_max_of_le_left hMXi0
  have hmono : ∀ {W : ℝ → Ω → ℝ} {M₀ M : ℝ}, 0 ≤ M₀ → M₀ ≤ M →
      (∀ u ∈ Icc s t, Integrable (fun ω ↦ (W u ω) ^ 8) P ∧ ∫ ω, (W u ω) ^ 8 ∂P ≤ M₀ ^ 8) →
      ∀ u ∈ Icc s t, Integrable (fun ω ↦ (W u ω) ^ 8) P ∧ ∫ ω, (W u ω) ^ 8 ∂P ≤ M ^ 8 :=
    fun hM₀ hle hW u hu ↦ ⟨(hW u hu).1, (hW u hu).2.trans (pow_le_pow_left₀ hM₀ hle 8)⟩
  have hBi8 := hmono (M := MB) hMBi0 (le_max_left _ _) hMBi
  have hBj8 := hmono (M := MB) hMBj0 (le_max_right _ _) hMBj
  have hXi8 := hmono (M := MX) hMXi0 (le_max_left _ _) hMXi
  have hXj8 := hmono (M := MX) hMXj0 (le_max_right _ _) hMXj
  let S_mat : Matrix (Fin d) (Fin d) ℝ := σ • 1
  let D : ℝ → Ω → Fin d → ℝ := fun r ω ↦ Xbar r ω - S_mat.mulVec (B r ω)
  have hD_meas : ∀ u : ℝ, Measurable (D u) := fun u ↦ (hX_meas u).sub
    ((Matrix.mulVecLin S_mat).toContinuousLinearMap.continuous.measurable.comp
      (hB.measurable_eval u))
  let MD : ℝ := 2 * max MX (|σ| * MB); have hMD0 : 0 ≤ MD := by positivity
  have hDi8 := fouStationaryCont_drift_pow_eight_le hB hΓ σ hMX0 hMB0 i hXi8 hBi8
  let lamMax : ℝ := max (lam i) (lam j)
  have hlamMax0 : 0 ≤ lamMax := le_max_of_le_left (hlam i).le
  have hlamX : ∀ (q : Fin d), lam q ≤ lamMax →
      (∀ u ∈ Icc s t, Integrable (fun ω ↦ (Xbar u ω q) ^ 8) P ∧
        ∫ ω, (Xbar u ω q) ^ 8 ∂P ≤ MX ^ 8) →
      ∀ u ∈ Icc s t, Integrable (fun ω ↦ (lam q * Xbar u ω q) ^ 8) P ∧
        ∫ ω, (lam q * Xbar u ω q) ^ 8 ∂P ≤ (lamMax * MX) ^ 8 := fun q hq hXq8 u hu ↦ by
    rw [show (fun ω ↦ (lam q * Xbar u ω q) ^ 8) = fun ω ↦ (lam q) ^ 8 * (Xbar u ω q) ^ 8 from
      funext fun _ ↦ by ring]
    refine ⟨(hXq8 u hu).1.const_mul _, ?_⟩; rw [integral_const_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (hlam q).le hq 8) (hXq8 u hu).2
      (integral_nonneg fun _ ↦ by positivity) (by positivity)
  let C1 : ℝ := ((4 * MB) ^ 8 + (lamMax * MX) ^ 8) ^ ((1 : ℝ) / 4) * (t - s)
  let C2 : ℝ := ((4 * MD) ^ 8 + (lamMax * MX) ^ 8) ^ ((1 : ℝ) / 4) * (t - s)
  let CB : ℝ := ((2 * MD) ^ 8 + (2 * MB) ^ 8) ^ ((1 : ℝ) / 4)
  refine ⟨|σ| * C1 + |σ| * (CB + C1) + C2, by dsimp only [C1, C2, CB]; positivity, fun N ↦ ?_⟩
  have hlamXi_m : Measurable (Function.uncurry fun u ω ↦ lam i * Xbar u ω i) :=
    measurable_const.mul ((measurable_pi_apply i).comp hX_unc)
  have hlamXj_m : Measurable (Function.uncurry fun u ω ↦ lam j * Xbar u ω j) :=
    measurable_const.mul ((measurable_pi_apply j).comp hX_unc)
  have hS1_4 := eLpNorm_four_dyadicTrapInt_le (hB_m · i) hlamXj_m (fun ω ↦ continuous_const.mul
    ((continuous_apply j).comp (hX_cont ω))) hst hBi8 (hlamX j (le_max_right _ _) hXj8) N
  have hS2_4 := eLpNorm_four_dyadicTrapInt_le (hB_m · j) hlamXi_m (fun ω ↦ continuous_const.mul
    ((continuous_apply i).comp (hX_cont ω))) hst hBj8 (hlamX i (le_max_left _ _) hXi8) N
  have hS3_4 := eLpNorm_four_dyadicTrapInt_le (fun u ↦ (measurable_pi_apply i).comp (hD_meas u))
    hlamXj_m (fun ω ↦ continuous_const.mul ((continuous_apply j).comp (hX_cont ω))) hst
    hDi8 (hlamX j (le_max_right _ _) hXj8) N
  have hBnd_4 := eLpNorm_four_end_sub_mul_le
    (fun u ↦ (measurable_pi_apply i).comp (hD_meas u)) (hB_m · j) hst hMD0 hMB0 hDi8 hBj8
  rw [eLpNorm_congr_ae (fouStationaryCont_sub_smul_ae_decomp hB hΓ σ hs hst i j N)]
  exact eLpNorm_four_comb_le σ (by positivity) (by positivity) (by positivity)
    hS1_4 hS2_4 hBnd_4 hS3_4

/-- **Uniform $L^4(P)$ remainder bound for stationary fOU dyadic Stratonovich area**
(`arXiv:1803.11039v3`, Section 3.1.3): for `0 ≤ s ≤ t`, the 4th moment of the difference between
the dyadic Stratonovich area of `fouStationaryCont` and `σ ^ 2` times that of `B` is bounded
uniformly in the dyadic level `N : ℕ`. -/
theorem integral_pow_four_fouStationaryCont_sub_smul_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (hH0 : 0 < H)
    {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) (hΓ : (Matrix.diagonal lam).PosDef) (σ : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (i j : Fin d) :
    ∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ N : ℕ, Integrable (fun ω ↦ (dyadicAnchoredStratMatrix d
      (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω) s t N i j -
      σ ^ 2 * dyadicAnchoredStratMatrix d (B · ω) s t N i j) ^ 4) P ∧
      ∫ ω, (dyadicAnchoredStratMatrix d
        (fun r ↦ fouStationaryCont hB (Matrix.diagonal lam) hΓ σ r ω) s t N i j -
        σ ^ 2 * dyadicAnchoredStratMatrix d (B · ω) s t N i j) ^ 4 ∂P ≤ C_rem ^ 4 := by
  obtain ⟨C_rem, hC0, h4_bd⟩ := fouStationaryCont_eLpNorm_sub_smul_le hH0 hB hlam hΓ σ hs hst i j
  exact ⟨C_rem, hC0, fun N ↦ integrable_pow_four_of_eLpNorm_le hC0 (h4_bd N)⟩

end Papers.arxiv_1803_11039
