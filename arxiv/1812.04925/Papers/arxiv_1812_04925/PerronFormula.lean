module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import Papers.arxiv_1812_04925.RieszSummation

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace Representation and Perron–Riesz Formula ($k > 0$)

Formalization of the Laplace representation, Cauchy vertical-line contour shift, and
Perron–Riesz formula for $k > 0$ (Lemma 3.6, Eq. (11), `main.tex:370–375` and `403–421`) of Ingo
Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v2`):

* **Laplace representation (`main.tex:405`)**: `extFun_eq_laplace_rieszSum_zero` and
  `extFun_eq_laplace_rieszSum`, expressing $D.\mathrm{extFun}(s)$ as
  $\frac{s^{k+1}}{\Gamma(k+1)} \int_0^\infty e^{-st} A^k(t)\,dt$ for all $k \ge 0$ and
  $\mathrm{Re}(s) > \max(0, \mathrm{Re}(s_0))$.
* **Cauchy vertical shift (`main.tex:418`)**: `perron_riesz_rect_diff_tendsto`,
  `verticalIntegrable_perron_riesz_integrand`, and `perron_riesz_vertical_shift`.
* **Perron–Riesz formula (Lemma 3.6, Eq. (11), $k > 0$)**: `perron_riesz_sum_formula` and
  `perron_riesz_formula`, proved via Fourier inversion on $L^1(\mathbb{R})$ (Lemma 3.7).

## Main declarations

- `verticalLineIntegral`, `verticalLineIntegral_def`
- `norm_vertical_line_ge_max`, `norm_cpow_vertical_line_ge`, `integrable_one_div_max_rpow`
- `extFun_eq_laplace_rieszSum_zero`, `extFun_eq_laplace_rieszSum`
- `perron_riesz_rect_diff_tendsto`, `verticalIntegrable_perron_riesz_integrand`
- `perron_riesz_vertical_shift`, `perron_riesz_sum_formula`, `perron_riesz_formula`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 3 (Lemma 3.6, Eq. (11), lines 370–375 and 403–421).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology FourierTransform

/-! ### Vertical-line contour integral, Laplace representation, and Lemma 3.6 ($k > 0$) -/

/-- The normalized vertical-line integral $\frac{1}{2\pi i} \int_{a - i\infty}^{a + i\infty}
f(s)\,ds = \frac{1}{2\pi} \int_{-\infty}^\infty f(a + i y)\,dy$. -/
noncomputable def verticalLineIntegral (a : ℝ) (f : ℂ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, f (a + y * Complex.I)

lemma verticalLineIntegral_def (a : ℝ) (f : ℂ → ℂ) :
    verticalLineIntegral a f =
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, f (a + y * Complex.I) := rfl

lemma norm_vertical_line_ge_max {ε y : ℝ} (hε : 0 < ε) :
    max ε |y| ≤ ‖(ε : ℂ) + (y : ℂ) * Complex.I‖ :=
  max_le (by simpa [abs_of_pos hε] using Complex.abs_re_le_norm ((ε : ℂ) + (y : ℂ) * Complex.I))
    (by simpa using Complex.abs_im_le_norm ((ε : ℂ) + (y : ℂ) * Complex.I))

lemma norm_cpow_vertical_line_ge {ε y k : ℝ} (hε : 0 < ε) (hk : 0 ≤ k) :
    (max ε |y|) ^ (1 + k) ≤ ‖((ε : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))‖ := by
  have heq : (1 : ℂ) + (k : ℂ) = ((1 + k : ℝ) : ℂ) := by push_cast; rfl
  rw [heq, norm_cpow_of_re_pos (by simp [hε])]
  exact Real.rpow_le_rpow (lt_of_lt_of_le hε (le_max_left _ _)).le
    (norm_vertical_line_ge_max hε) (by linarith)

lemma integrable_one_div_max_rpow {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    Integrable (fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹) volume := by
  have hcont : Continuous (fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹) :=
    Continuous.inv₀ ((continuous_const.max continuous_abs).rpow_const fun _ ↦
      Or.inl (lt_of_lt_of_le hε (le_max_left _ _)).ne') fun _ ↦
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hε (le_max_left _ _)) _).ne'
  have htop : IntegrableOn (fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹) (Ioi ε) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + k) < -1) hε).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_pos : 0 < y := hε.trans hy.out
    rw [abs_of_pos hy_pos, max_eq_right hy.out.le, Real.rpow_neg hy_pos.le]
  have hbot : IntegrableOn (fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹) (Iio (-ε)) volume := by
    have hmap := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi ε)
      (f := fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹)
    have hcomp : IntegrableOn ((fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹) ∘ Neg.neg)
        (Neg.neg ⁻¹' Ioi ε) volume := by rw [hmap]; exact htop
    have hcomp' : IntegrableOn (fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹)
        (Neg.neg ⁻¹' Ioi ε) volume :=
      hcomp.congr_fun (fun y _ ↦ by simp [abs_neg]) (measurableSet_Ioi.preimage measurable_neg)
    have hset : Neg.neg ⁻¹' Ioi ε = Iio (-ε) := by
      ext y; simp only [mem_preimage, mem_Ioi, mem_Iio]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rwa [hset] at hcomp'
  have hunion : (Iio (-ε) ∪ Icc (-ε) ε) ∪ Ioi ε = univ := by
    rw [Iio_union_Icc_eq_Iic (by linarith), Iic_union_Ioi]
  rw [← integrableOn_univ, ← hunion]
  exact (hbot.union hcont.integrableOn_Icc).union htop

lemma integral_Ioi_cexp_neg_mul_rpow {k : ℝ} (hk : 0 < k) {s : ℂ} (hs : 0 < s.re) :
    (∫ v in Ioi (0 : ℝ), Complex.exp (-s * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ)) =
      Complex.Gamma (k : ℂ) / s ^ (k : ℂ) := by
  let F : ℂ → ℂ := fun z ↦
    ∫ v in Ioi (0 : ℝ), Complex.exp (-z * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ)
  let G : ℂ → ℂ := fun z ↦ Complex.Gamma (k : ℂ) / z ^ (k : ℂ)
  have hF_diff : DifferentiableOn ℂ F rightHalfPlane := by
    intro z₀ hz₀
    rw [mem_rightHalfPlane] at hz₀
    let r : ℝ := z₀.re / 2
    have hr_pos : 0 < r := half_pos hz₀
    have hball : ∀ z ∈ Metric.ball z₀ r, r < z.re := by
      intro z hz; rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre : z₀.re - z.re ≤ ‖z - z₀‖ := by
        rw [norm_sub_rev]; simpa [sub_re] using Complex.re_le_norm (z₀ - z)
      dsimp [r] at hz ⊢; linarith
    have hbound_ball : ∀ z ∈ Metric.ball z₀ r, ∀ v ∈ Ioi (0 : ℝ),
        ‖(-(v : ℂ) * Complex.exp (-z * (v : ℂ))) * ((v ^ (k - 1) : ℝ) : ℂ)‖ ≤
          Real.exp (-r * v) * v ^ ((k + 1) - 1) := by
      intro z hz v hv
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hv.le,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _), Complex.norm_exp]
      have hre : (-z * (v : ℂ)).re = -z.re * v := by simp
      rw [hre, add_sub_cancel_right, Real.rpow_sub_one hv.ne']
      have hz_re : r < z.re := hball z hz
      have hv_pow : 0 ≤ v ^ k := Real.rpow_nonneg hv.le k
      calc v * Real.exp (-z.re * v) * (v ^ k / v)
          = Real.exp (-z.re * v) * v ^ k := by field_simp [hv.ne']
        _ ≤ Real.exp (-r * v) * v ^ k := by
            have : -z.re * v ≤ -r * v := by nlinarith [hv.out]
            gcongr
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr_pos)
      (F' := fun z v ↦ (-(v : ℂ) * Complex.exp (-z * (v : ℂ))) * ((v ^ (k - 1) : ℝ) : ℂ))
      (bound := fun v : ℝ ↦ Real.exp (-r * v) * v ^ ((k + 1) - 1))
      ?_ ?_ ?_ ?_ (integrableOn_exp_neg_mul_rpow_Ioi hr_pos (by linarith))
      ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z _
      refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioi
      exact ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))).continuousAt.mul
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_id (x := v)).rpow_const (Or.inl hv.ne')))).continuousWithinAt
    · refine (integrableOn_exp_neg_mul_rpow_Ioi hr_pos hk).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioi
        exact ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-z₀ * (u : ℂ))).continuousAt.mul
          (Complex.continuous_ofReal.continuousAt.comp
            ((continuousAt_id (x := v)).rpow_const (Or.inl hv.ne')))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hv.le _)]
        have hre : (-z₀ * (v : ℂ)).re = -z₀.re * v := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by dsimp [r]; nlinarith [hv.out]))
          (Real.rpow_nonneg hv.le _)
    · refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioi
      exact (((by fun_prop :
        Continuous fun u : ℝ ↦ -(u : ℂ) * Complex.exp (-z₀ * (u : ℂ))).continuousAt).mul
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_id (x := v)).rpow_const (Or.inl hv.ne')))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact fun z hz ↦ hbound_ball z hz v hv
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ z _
      have hd : HasDerivAt (fun w : ℂ ↦ -w * (v : ℂ)) (-(v : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const (v : ℂ))
      simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
        ((Complex.hasDerivAt_exp (-z * (v : ℂ))).comp z hd).mul_const (((v ^ (k - 1) : ℝ) : ℂ))
  have hG_diff : DifferentiableOn ℂ G rightHalfPlane := fun z hz ↦ by
    rw [mem_rightHalfPlane] at hz
    refine ((differentiableAt_const _).div
      ((hasDerivAt_id z).cpow_const (Or.inl (by simpa using hz))).differentiableAt
      ?_).differentiableWithinAt
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨rfl, _⟩; simp at hz
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    have hreal_eq : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := by
      intro r hr; dsimp [F, G]
      rw [Complex.Gamma_ofReal, ← Complex.ofReal_cpow hr.le, ← Complex.ofReal_div]
      have hcongr : ∀ v ∈ Ioi (0 : ℝ),
          Complex.exp (-(r : ℂ) * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ) =
            ((Real.exp (-r * v) * v ^ (k - 1) : ℝ) : ℂ) := fun v _ ↦ by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      refine integral_ofReal.trans (congr_arg Complex.ofReal ?_)
      have hcomp := Measure.integral_comp_mul_left
        ((Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u) * u ^ (k - 1))) r
      have h_ind_eq : (fun x : ℝ ↦ (Ioi (0 : ℝ)).indicator
          (fun u : ℝ ↦ Real.exp (-u) * u ^ (k - 1)) (r * x)) =
          (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-(r * x)) * (r * x) ^ (k - 1)) := by
        ext x; by_cases hx : 0 < x
        · have hrx : r * x ∈ Ioi (0 : ℝ) := mul_pos hr hx
          simp [hx, hrx]
        · have hrx : r * x ∉ Ioi (0 : ℝ) := by simp [mul_pos_iff_of_pos_left hr, hx]
          simp [hx, hrx]
      rw [h_ind_eq, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
        ← Real.Gamma_eq_integral hk, abs_of_pos (inv_pos.mpr hr)] at hcomp
      have hscale : (∫ v in Ioi (0 : ℝ), Real.exp (-r * v) * v ^ (k - 1)) =
          (r ^ (k - 1))⁻¹ * ∫ v in Ioi (0 : ℝ), Real.exp (-(r * v)) * (r * v) ^ (k - 1) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
        rw [Real.mul_rpow hr.le hv.out.le, neg_mul]
        field_simp [(Real.rpow_pos_of_pos hr _).ne']
      change (∫ v in Ioi (0 : ℝ), Real.exp (-r * v) * v ^ (k - 1)) = Real.Gamma k / r ^ k
      rw [hscale, hcomp, smul_eq_mul, ← mul_assoc, ← mul_inv,
        ← Real.rpow_add_one hr.ne', sub_add_cancel, div_eq_inv_mul, mul_comm]
    have h3 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hr ↦ ofReal_ne_one.mpr hr)⟩
    refine h3.frequently (((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently)
    filter_upwards [eventually_gt_nhds zero_lt_one] with r hr; exact hreal_eq r hr
  exact (hF_diff.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
    (by simp : (1 : ℂ) ∈ rightHalfPlane) hfreq hs

lemma integrableOn_cexp_neg_mul_rieszSum_Ioi {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {σ₁ k : ℝ} (hσ₁ : 0 ≤ σ₁) (hconv₁ : ConvergesAt lam a (σ₁ : ℂ))
    (hk : 0 ≤ k) {z : ℂ} (hz : σ₁ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * rieszSum lam a k t) (Ioi 0) volume := by
  obtain ⟨C, _, hbound⟩ := norm_rieszSum_le_of_convergesAt hlam a hσ₁ hconv₁
  let δ : ℝ := z.re - σ₁
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * rieszSum lam a k t) (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).aestronglyMeasurable).mul
      (aestronglyMeasurable_rieszSum hlam a k).restrict
  refine ((integrableOn_exp_neg_mul_rpow_Ioi (sub_pos.mpr hz)
    (by linarith : 0 < k + 1)).const_mul (2 * C)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, add_sub_cancel_right]; simp only [mul_re, neg_re, neg_im,
    ofReal_re, ofReal_im, mul_zero, sub_zero]
  calc Real.exp (-z.re * t) * ‖rieszSum lam a k t‖
      ≤ Real.exp (-z.re * t) * (2 * C * t ^ k * Real.exp (σ₁ * t)) :=
        mul_le_mul_of_nonneg_left (hbound k hk t ht.out) (Real.exp_pos _).le
    _ = 2 * C * ((Real.exp (-z.re * t) * Real.exp (σ₁ * t)) * t ^ k) := by ring
    _ = 2 * C * (Real.exp (-δ * t) * t ^ k) := by rw [← Real.exp_add]; congr 3; ring

lemma extFun_eq_laplace_rieszSum_zero {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {s₀ : ℂ} (hconv : ConvergesAt lam D.1 s₀) {s : ℂ} (hs : max 0 s₀.re < s.re) :
    D.extFun s = s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * rieszSum lam D.1 0 t := by
  classical
  let σ_base : ℝ := max 0 s₀.re
  let σ₁ : ℝ := σ_base + 1
  have hσ₁_nonneg : 0 ≤ σ₁ := (le_max_left 0 s₀.re).trans (by dsimp [σ₁]; linarith)
  have hconv₁ : ConvergesAt lam D.1 (σ₁ : ℂ) := by
    apply convergesOnRightHalfPlane_of_convergesAt hlam D.1 hconv
    simp only [mem_shiftedRightHalfPlane, ofReal_re, σ₁, σ_base]
    linarith [le_max_right (0 : ℝ) s₀.re]
  obtain ⟨C, _, hbound⟩ := norm_rieszSum_le_of_convergesAt hlam D.1 hσ₁_nonneg hconv₁
  obtain ⟨_, σ_ext, _, hsum_ext⟩ := D.hasBoundedHolomorphicExtOn_extFun
  let L₀ : ℂ → ℂ := fun z ↦
    z * ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * rieszSum lam D.1 0 t
  have hL₀_diff : DifferentiableOn ℂ L₀ (shiftedRightHalfPlane σ_base) := by
    intro z₀ hz₀
    have hz₀' : σ_base < z₀.re := hz₀
    let r : ℝ := (z₀.re - σ_base) / 3
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let σ₂ : ℝ := σ_base + r
    have hσ₂_nonneg : 0 ≤ σ₂ := (le_max_left _ _).trans (by dsimp [σ₂]; linarith)
    have hconv₂ : ConvergesAt lam D.1 (σ₂ : ℂ) := by
      apply convergesOnRightHalfPlane_of_convergesAt hlam D.1 hconv
      simp only [mem_shiftedRightHalfPlane, ofReal_re, σ₂, σ_base]
      linarith [le_max_right (0 : ℝ) s₀.re]
    obtain ⟨C₂, _, hbound₂⟩ := norm_rieszSum_le_of_convergesAt hlam D.1 hσ₂_nonneg hconv₂
    let δ : ℝ := r
    have hδ : 0 < δ := hr_pos
    have hbound_ball : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Ioi (0 : ℝ),
        ‖(-(t : ℂ) * Complex.exp (-z * (t : ℂ))) * rieszSum lam D.1 0 t‖ ≤
          2 * C₂ * (Real.exp (-δ * t) * t ^ ((2 : ℝ) - 1)) := by
      intro z hz t ht
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre_diff : z₀.re - z.re ≤ ‖z - z₀‖ := by
        rw [norm_sub_rev]; simpa [sub_re] using Complex.re_le_norm (z₀ - z)
      have hz_re_gt : σ₂ + δ < z.re := by dsimp [δ, σ₂, r] at *; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Complex.norm_exp, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hA0 : ‖rieszSum lam D.1 0 t‖ ≤ 2 * C₂ * Real.exp (σ₂ * t) := by
        simpa using hbound₂ 0 le_rfl t ht
      calc t * Real.exp (-z.re * t) * ‖rieszSum lam D.1 0 t‖
          ≤ t * Real.exp (-z.re * t) * (2 * C₂ * Real.exp (σ₂ * t)) :=
            mul_le_mul_of_nonneg_left hA0 (mul_nonneg ht.out.le (Real.exp_pos _).le)
        _ = 2 * C₂ * ((Real.exp (-z.re * t) * Real.exp (σ₂ * t)) * t) := by ring
        _ ≤ 2 * C₂ * (Real.exp (-δ * t) * t) := by
            rw [← Real.exp_add]
            have hexp : Real.exp (-z.re * t + σ₂ * t) ≤ Real.exp (-δ * t) :=
              Real.exp_le_exp.mpr (by nlinarith [ht.out])
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp ht.out.le) (by positivity)
    have hint_diff : DifferentiableAt ℂ
        (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * rieszSum lam D.1 0 t) z₀ := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr_pos)
        (F' := fun z t ↦ (-(t : ℂ) * Complex.exp (-z * (t : ℂ))) * rieszSum lam D.1 0 t)
        (bound := fun t : ℝ ↦ 2 * C₂ * (Real.exp (-δ * t) * t ^ ((2 : ℝ) - 1)))
        ?_ ?_ ?_ ?_
        ((integrableOn_exp_neg_mul_rpow_Ioi hδ (by norm_num)).const_mul (2 * C₂))
        ?_).2.differentiableAt
      · filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z _
        exact ((by fun_prop :
          Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).aestronglyMeasurable).mul
          (aestronglyMeasurable_rieszSum hlam D.1 0).restrict
      · exact integrableOn_cexp_neg_mul_rieszSum_Ioi hlam D.1 hσ₂_nonneg hconv₂ le_rfl
          (by dsimp [σ₂, r]; linarith)
      · exact ((by fun_prop :
          Continuous fun t : ℝ ↦ -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ))).aestronglyMeasurable).mul
          (aestronglyMeasurable_rieszSum hlam D.1 0).restrict
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact fun z hz ↦ hbound_ball z hz t ht
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
        have hd : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
          simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
        simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
          ((Complex.hasDerivAt_exp (-z * (t : ℂ))).comp z hd).mul_const (rieszSum lam D.1 0 t)
    exact ((differentiableAt_id).mul hint_diff).differentiableWithinAt
  have hD_diff : DifferentiableOn ℂ D.extFun (shiftedRightHalfPlane σ_base) :=
    D.isBoundedHolomorphicOn_extFun.1.mono fun z hz ↦ (le_max_left 0 s₀.re).trans_lt hz
  let σ_hi : ℝ := max σ₁ σ_ext
  have heq_hi : EqOn D.extFun L₀ (shiftedRightHalfPlane σ_hi) := by
    intro z hz
    have hz1 : σ₁ < z.re := lt_of_le_of_lt (le_max_left _ _) hz
    have hz_ext : z ∈ shiftedRightHalfPlane σ_ext := by
      rw [mem_shiftedRightHalfPlane]; exact lt_of_le_of_lt (le_max_right _ _) hz
    have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz1; linarith
    have hint_z := integrableOn_cexp_neg_mul_rieszSum_Ioi hlam D.1 hσ₁_nonneg hconv₁ le_rfl hz1
    have ht_lim : Tendsto (fun N : ℕ ↦
        z * ∫ t in (0 : ℝ)..lam (N + 1), Complex.exp (-z * (t : ℂ)) * rieszSum lam D.1 0 t)
        atTop (𝓝 (L₀ z)) :=
      ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_z
        (hlam.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).const_mul z).congr fun _ ↦ rfl
    have h_eval_N : ∀ N : ℕ,
        z * ∫ t in (0 : ℝ)..lam (N + 1), Complex.exp (-z * (t : ℂ)) * rieszSum lam D.1 0 t =
          partialSum lam D.1 N z -
            rieszSum lam D.1 0 (lam (N + 1)) * Complex.exp (-z * (lam (N + 1) : ℂ)) := by
      intro N
      have hlam_pos : 0 < lam (N + 1) := hlam.succ_pos N
      have h_inner : ∀ t ∈ uIcc (0 : ℝ) (lam (N + 1)),
          Complex.exp (-z * (t : ℂ)) * rieszSum lam D.1 0 t =
            ∑ n ∈ Finset.range (N + 1),
              D.1 n * (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))) t := by
        intro t ht; rw [uIcc_of_le hlam_pos.le] at ht
        rw [rieszSum_zero_eq_sum_of_le hlam D.1 t (fun n hn ↦
          ht.2.trans (hlam.strictMono.monotone (Nat.succ_le_of_lt hn))), Finset.mul_sum,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases hnt : lam n < t <;> simp [hnt, mul_comm]
      have hsum_int :
          (∫ t in (0 : ℝ)..lam (N + 1), ∑ n ∈ Finset.range (N + 1),
            D.1 n * (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))) t) =
          ∑ n ∈ Finset.range (N + 1), ∫ t in (0 : ℝ)..lam (N + 1),
            D.1 n * (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))) t := by
        refine intervalIntegral_finset_sum (Finset.range (N + 1)) fun n _ ↦
          IntervalIntegrable.const_mul ?_ _
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlam_pos.le]
        exact (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ioi
      rw [intervalIntegral.integral_congr h_inner, hsum_int]
      simp only [intervalIntegral.integral_const_mul]
      have h_term : ∀ n ∈ Finset.range (N + 1),
          z * (D.1 n * ∫ t in (0 : ℝ)..lam (N + 1),
            (Set.Ioi (lam n)).indicator (fun u : ℝ ↦ Complex.exp (-z * (u : ℂ))) t) =
          dirichletTerm lam D.1 n z - D.1 n * Complex.exp (-z * (lam (N + 1) : ℂ)) := by
        intro n hn
        have hlt : lam n < lam (N + 1) := hlam.strictMono (Finset.mem_range.mp hn)
        rw [integral_indicator_Ioi_of_le (hlam.nonneg n) hlt,
          integral_cexp_mul_ofReal_sub (neg_ne_zero.mpr hz_ne), dirichletTerm_def]
        have hmul1 : -(lam n : ℂ) * z = -z * (lam n : ℂ) := by ring
        rw [hmul1]; field_simp [hz_ne]; ring
      have hA0_lam : rieszSum lam D.1 0 (lam (N + 1)) = ∑ n ∈ Finset.range (N + 1), D.1 n := by
        rw [rieszSum_zero_eq_sum_of_le hlam D.1 (lam (N + 1)) (fun n hn ↦
          hlam.strictMono.monotone hn), Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp [hlam.strictMono (Finset.mem_range.mp hn)]
      rw [Finset.mul_sum, Finset.sum_congr rfl h_term, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← hA0_lam]; rfl
    have htail_lim : Tendsto (fun N : ℕ ↦
        rieszSum lam D.1 0 (lam (N + 1)) * Complex.exp (-z * (lam (N + 1) : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ ↦ 2 * C * Real.exp (-(z.re - σ₁) * lam (N + 1)))
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · rw [norm_mul, Complex.norm_exp]; simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im,
          mul_zero, sub_zero]
        have hA0 : ‖rieszSum lam D.1 0 (lam (N + 1))‖ ≤ 2 * C * Real.exp (σ₁ * lam (N + 1)) := by
          simpa using hbound 0 le_rfl (lam (N + 1)) (hlam.succ_pos N)
        calc ‖rieszSum lam D.1 0 (lam (N + 1))‖ * Real.exp (-z.re * lam (N + 1))
            ≤ (2 * C * Real.exp (σ₁ * lam (N + 1))) * Real.exp (-z.re * lam (N + 1)) :=
              mul_le_mul_of_nonneg_right hA0 (Real.exp_pos _).le
          _ = 2 * C * (Real.exp (σ₁ * lam (N + 1)) * Real.exp (-z.re * lam (N + 1))) := by ring
          _ = 2 * C * Real.exp (-(z.re - σ₁) * lam (N + 1)) := by rw [← Real.exp_add]; congr 3; ring
      · have hT : Tendsto (fun N : ℕ ↦ lam (N + 1)) atTop atTop :=
          hlam.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
        have hlin : Tendsto (fun N : ℕ ↦ lam (N + 1) * (-(z.re - σ₁))) atTop atBot :=
          hT.atTop_mul_const_of_neg (by linarith : -(z.re - σ₁) < 0)
        simpa using (Real.tendsto_exp_atBot.comp (hlin.congr fun N ↦ by ring)).const_mul (2 * C)
    have hps_lim := (hsum_ext z hz_ext).sub htail_lim
    rw [sub_zero] at hps_lim
    exact tendsto_nhds_unique hps_lim (ht_lim.congr h_eval_N)
  let w₀ : ℂ := ((max σ_base σ_hi + 1 : ℝ) : ℂ)
  have hw₀_base : w₀ ∈ shiftedRightHalfPlane σ_base := by
    simp only [w₀, mem_shiftedRightHalfPlane, ofReal_re]; linarith [le_max_left σ_base σ_hi]
  have hw₀_hi : w₀ ∈ shiftedRightHalfPlane σ_hi := by
    simp only [w₀, mem_shiftedRightHalfPlane, ofReal_re]; linarith [le_max_right σ_base σ_hi]
  have hfreq : ∃ᶠ z in 𝓝[≠] w₀, D.extFun z = L₀ z := by
    have h1 : ∀ᶠ z in 𝓝 w₀, z ∈ shiftedRightHalfPlane σ_hi :=
      (isOpen_shiftedRightHalfPlane σ_hi).mem_nhds hw₀_hi
    exact (h1.filter_mono nhdsWithin_le_nhds).frequently.mono fun z hz ↦ heq_hi hz
  exact
    (hD_diff.analyticOnNhd
      (isOpen_shiftedRightHalfPlane σ_base)).eqOn_of_preconnected_of_frequently_eq
      (hL₀_diff.analyticOnNhd (isOpen_shiftedRightHalfPlane σ_base))
      (isPreconnected_shiftedRightHalfPlane σ_base) hw₀_base hfreq hs

/-- **Laplace representation** (`main.tex:405`): For $D \in \mathcal{D}_\infty^{ext}(\lambda)$
converging at $s_0$, $k \ge 0$, and $\mathrm{Re}(s) > \max(0, \mathrm{Re}(s_0))$,
$$D.\mathrm{extFun}(s) = \frac{s^{k+1}}{\Gamma(k+1)} \int_0^\infty e^{-s t} A^k(t)\,dt.$$ -/
theorem extFun_eq_laplace_rieszSum {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {s₀ : ℂ} (hconv : ConvergesAt lam D.1 s₀) {k : ℝ} (hk : 0 ≤ k) {s : ℂ}
    (hs : max 0 s₀.re < s.re) :
    D.extFun s = (s ^ (1 + (k : ℂ)) / Complex.Gamma ((k : ℂ) + 1)) *
      ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * rieszSum lam D.1 k t := by
  rcases hk.eq_or_lt with rfl | hk_pos
  · simp [extFun_eq_laplace_rieszSum_zero hlam D hconv hs]
  have hs_pos : 0 < s.re := (le_max_left _ _).trans_lt hs
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
  let σ : ℝ := (max 0 s₀.re + s.re) / 2
  have hσ_gt : max 0 s₀.re < σ := by dsimp [σ]; linarith
  have hσ_lt : σ < s.re := by dsimp [σ]; linarith
  have hconv_σ : ConvergesAt lam D.1 (σ : ℂ) := by
    apply convergesOnRightHalfPlane_of_convergesAt hlam D.1 hconv
    simp only [mem_shiftedRightHalfPlane, ofReal_re]; exact lt_of_le_of_lt (le_max_right _ _) hσ_gt
  obtain ⟨C, _, hbound⟩ := norm_rieszSum_le_of_convergesAt hlam D.1
    ((le_max_left _ _).trans hσ_gt.le) hconv_σ
  let G : ℝ × ℝ → ℂ := fun p ↦
    if 0 < p.1 ∧ p.1 < p.2 then
      Complex.exp (-s * (p.2 : ℂ)) * (((p.2 - p.1) ^ (k - 1) : ℝ) : ℂ) * rieszSum lam D.1 0 p.1
    else 0
  have h_inner_u : ∀ u ∈ Ioi (0 : ℝ),
      (∫ t : ℝ, G (u, t)) =
        (Complex.exp (-s * (u : ℂ)) * rieszSum lam D.1 0 u) *
          ∫ v in Ioi (0 : ℝ), Complex.exp (-s * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ) := by
    intro u hu; have hu_pos : 0 < u := hu
    have hG_u : (fun t : ℝ ↦ G (u, t)) = (Set.Ioi u).indicator (fun t : ℝ ↦
        Complex.exp (-s * (t : ℂ)) * (((t - u) ^ (k - 1) : ℝ) : ℂ) * rieszSum lam D.1 0 u) := by
      ext t; simp [G, hu_pos, Set.indicator_apply]
    rw [hG_u, integral_indicator measurableSet_Ioi]
    have hshift :
        (∫ t in Ioi u, Complex.exp (-s * (t : ℂ)) * (((t - u) ^ (k - 1) : ℝ) : ℂ) *
          rieszSum lam D.1 0 u) =
        ∫ v in Ioi (0 : ℝ), Complex.exp (-s * ((v + u : ℝ) : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ) *
          rieszSum lam D.1 0 u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self _ u]
      congr 1 with v; by_cases hv : 0 < v <;> simp [hv, add_sub_cancel_right]
    rw [hshift]
    have hcongr : ∀ v ∈ Ioi (0 : ℝ),
        Complex.exp (-s * ((v + u : ℝ) : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ) * rieszSum lam D.1 0 u =
          (Complex.exp (-s * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ)) *
            (Complex.exp (-s * (u : ℂ)) * rieszSum lam D.1 0 u) := fun v _ ↦ by
      push_cast; rw [mul_add, Complex.exp_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, mul_comm]
  have h_inner_t : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * rieszSum lam D.1 k t = (k : ℂ) * ∫ u : ℝ, G (u, t) := by
    intro t ht; have ht_pos : 0 < t := ht
    rw [rieszSum_eq_integral_rieszSum_zero hlam D.1 hk_pos ht_pos.le,
      intervalIntegral.integral_of_le ht_pos.le, ← mul_assoc, mul_comm (Complex.exp _) (k : ℂ),
      mul_assoc, ← integral_const_mul, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    congr 1; refine integral_congr_ae (f := fun _ : ℝ ↦ (_ : ℂ)) (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ioo 0 t
    · simp [G, hu.1, hu.2, mul_assoc]
    · simp [G, Set.mem_Ioo.not.mp hu]
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}
    have hopen : IsOpen S := (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_snd)
    have heq : G = S.indicator (fun p : ℝ × ℝ ↦
        Complex.exp (-s * (p.2 : ℂ)) * (((p.2 - p.1) ^ (k - 1) : ℝ) : ℂ) *
          rieszSum lam D.1 0 p.1) := by
      ext ⟨u, t⟩; simp [G, S, Set.indicator_apply]
    rw [heq, aestronglyMeasurable_indicator_iff hopen.measurableSet]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        Complex.exp (-s * (p.2 : ℂ)) * (((p.2 - p.1) ^ (k - 1) : ℝ) : ℂ)) S := fun p hp ↦
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ Complex.exp (-s * (q.2 : ℂ))).continuousAt.mul
        (Complex.continuous_ofReal.continuousAt.comp
          ((continuous_snd.continuousAt.sub continuous_fst.continuousAt).rpow_const
            (Or.inl (sub_pos.mpr hp.2).ne')))).continuousWithinAt
    exact (hcont.aestronglyMeasurable hopen.measurableSet).mul
      ((aestronglyMeasurable_rieszSum hlam D.1 0).comp_fst).restrict
  have hG_int_u : ∀ u : ℝ, Integrable (fun t : ℝ ↦ G (u, t)) volume := by
    intro u
    by_cases hu : 0 < u
    · have hG_u : (fun t : ℝ ↦ G (u, t)) = (Set.Ioi u).indicator (fun t : ℝ ↦
          Complex.exp (-s * (t : ℂ)) * (((t - u) ^ (k - 1) : ℝ) : ℂ) * rieszSum lam D.1 0 u) := by
        ext t; simp [G, hu, Set.indicator_apply]
      rw [hG_u, integrable_indicator_iff measurableSet_Ioi]
      have h1 : IntegrableOn (fun v : ℝ ↦
          (Complex.exp (-s * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ)) *
            (Complex.exp (-s * (u : ℂ)) * rieszSum lam D.1 0 u)) (Ioi 0) volume := by
        refine ((integrableOn_exp_neg_mul_rpow_Ioi hs_pos hk_pos).const_mul
          ‖Complex.exp (-s * (u : ℂ)) * rieszSum lam D.1 0 u‖).mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable (fun v hv ↦ ?_) measurableSet_Ioi
          exact (((by fun_prop : Continuous fun w : ℝ ↦ Complex.exp (-s * (w : ℂ))).continuousAt.mul
            (Complex.continuous_ofReal.continuousAt.comp
              ((continuousAt_id (x := v)).rpow_const (Or.inl hv.ne')))).mul
            continuousAt_const).continuousWithinAt
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hv.le _)]
          simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero]
          ring_nf; exact le_rfl
      rw [← integrable_indicator_iff measurableSet_Ioi] at h1 ⊢
      refine (h1.comp_sub_right u).congr (Eventually.of_forall fun t ↦ ?_)
      simp only [Set.indicator_apply, mem_Ioi, sub_pos]
      split_ifs with h1'
      · push_cast
        have hexp_cancel : Complex.exp (-(s * (t : ℂ))) * Complex.exp (s * (u : ℂ)) *
            Complex.exp (-(s * (u : ℂ))) = Complex.exp (-(s * (t : ℂ))) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        calc Complex.exp (-s * ((t : ℂ) - (u : ℂ))) * (((t - u) ^ (k - 1) : ℝ) : ℂ) *
              (Complex.exp (-s * (u : ℂ)) * rieszSum lam D.1 0 u)
            = (Complex.exp (-(s * (t : ℂ))) * Complex.exp (s * (u : ℂ)) *
                Complex.exp (-(s * (u : ℂ)))) * (((t - u) ^ (k - 1) : ℝ) : ℂ) *
                rieszSum lam D.1 0 u := by
              rw [sub_eq_add_neg, mul_add, Complex.exp_add]
              rw [show Complex.exp (-s * (t : ℂ)) = Complex.exp (-(s * (t : ℂ))) by congr 1; ring,
                show Complex.exp (-s * -(u : ℂ)) = Complex.exp (s * (u : ℂ)) by congr 1; ring,
                show Complex.exp (-s * (u : ℂ)) = Complex.exp (-(s * (u : ℂ))) by congr 1; ring]
              ring
          _ = Complex.exp (-s * (t : ℂ)) * (((t - u) ^ (k - 1) : ℝ) : ℂ) *
                rieszSum lam D.1 0 u := by
              rw [hexp_cancel, show -(s * (t : ℂ)) = -s * (t : ℂ) by ring]
      · rfl
    · have : (fun t : ℝ ↦ G (u, t)) = 0 := by ext t; simp [G, hu]
      rw [this]; exact integrable_zero _ _ _
  let I_rpow : ℝ := ∫ v in Ioi (0 : ℝ), Real.exp (-s.re * v) * v ^ (k - 1)
  have hI_rpow_nonneg : 0 ≤ I_rpow :=
    setIntegral_nonneg measurableSet_Ioi fun v hv ↦ mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hv.le _)
  have h_norm_u : ∀ u : ℝ, (∫ t : ℝ, ‖G (u, t)‖) ≤
      (Set.Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ 2 * C * I_rpow * Real.exp (-(s.re - σ) * w)) u := by
    intro u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem hu]
      have hG_u : (fun t : ℝ ↦ ‖G (u, t)‖) = (Set.Ioi u).indicator (fun t : ℝ ↦
          Real.exp (-s.re * t) * (t - u) ^ (k - 1) * ‖rieszSum lam D.1 0 u‖) := by
        ext t; by_cases ht : u < t
        · simp [G, hu, ht, Complex.norm_exp,
            Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _)]
        · simp [G, hu, ht]
      rw [hG_u, integral_indicator measurableSet_Ioi]
      have hshift :
          (∫ t in Ioi u, Real.exp (-s.re * t) * (t - u) ^ (k - 1) * ‖rieszSum lam D.1 0 u‖) =
          ∫ v in Ioi (0 : ℝ),
            Real.exp (-s.re * (v + u)) * v ^ (k - 1) * ‖rieszSum lam D.1 0 u‖ := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self _ u]
        congr 1 with v; by_cases hv : 0 < v <;> simp [hv, add_sub_cancel_right]
      rw [hshift]
      have hcongr : ∀ v ∈ Ioi (0 : ℝ),
          Real.exp (-s.re * (v + u)) * v ^ (k - 1) * ‖rieszSum lam D.1 0 u‖ =
            (Real.exp (-s.re * v) * v ^ (k - 1)) *
              (Real.exp (-s.re * u) * ‖rieszSum lam D.1 0 u‖) := fun v _ ↦ by
        rw [mul_add, Real.exp_add]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, mul_comm]
      have hA0 : ‖rieszSum lam D.1 0 u‖ ≤ 2 * C * Real.exp (σ * u) := by
        simpa using hbound 0 le_rfl u hu
      calc (Real.exp (-s.re * u) * ‖rieszSum lam D.1 0 u‖) * I_rpow
          ≤ (Real.exp (-s.re * u) * (2 * C * Real.exp (σ * u))) * I_rpow :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hA0 (Real.exp_pos _).le) hI_rpow_nonneg
        _ = 2 * C * I_rpow * (Real.exp (-s.re * u) * Real.exp (σ * u)) := by ring
        _ = 2 * C * I_rpow * Real.exp (-(s.re - σ) * u) := by rw [← Real.exp_add]; congr 3; ring
    · have : (fun t : ℝ ↦ ‖G (u, t)‖) = 0 := by ext t; simp [G, hu]
      simp [this, hu]
  have hG_prod_int : Integrable G (volume.prod volume) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨Eventually.of_forall hG_int_u, ?_⟩
    have hdom_on : IntegrableOn
        (fun w : ℝ ↦ 2 * C * I_rpow * Real.exp (-(s.re - σ) * w)) (Ioi 0) volume := by
      have h0 := (integrableOn_exp_neg_mul_rpow_Ioi (sub_pos.mpr hσ_lt) zero_lt_one).const_mul
        (2 * C * I_rpow)
      exact IntegrableOn.congr_fun h0 (fun w _ ↦ by simp) measurableSet_Ioi
    have hdom : Integrable ((Set.Ioi (0 : ℝ)).indicator
        (fun w : ℝ ↦ 2 * C * I_rpow * Real.exp (-(s.re - σ) * w))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hdom_on
    refine hdom.mono' (AEStronglyMeasurable.integral_prod_right' hG_meas.norm) ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact h_norm_u u
  have h_swap :
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * rieszSum lam D.1 k t) =
        (k : ℂ) *
          (∫ u in Ioi (0 : ℝ), Complex.exp (-s * (u : ℂ)) * rieszSum lam D.1 0 u) *
            ∫ v in Ioi (0 : ℝ), Complex.exp (-s * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ) := by
    have h_ind_t : ∀ t : ℝ, (∫ u : ℝ, G (u, t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun a : ℝ ↦ ∫ u : ℝ, G (u, a)) t := by
      intro t; by_cases ht : 0 < t
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        have : (fun u : ℝ ↦ G (u, t)) = 0 := by
          ext u; dsimp [G]; rw [ite_eq_right_iff]; rintro ⟨hu0, hut⟩
          exact absurd (hu0.trans hut) ht
        simp [this]
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner_t, integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    simp_rw [← h_ind_t]
    rw [(integral_integral_swap (f := fun u t ↦ G (u, t)) hG_prod_int).symm,
      ← integral_indicator measurableSet_Ioi]
    have h_ind_u : ∀ u : ℝ, (∫ t : ℝ, G (u, t)) =
        (Set.Ioi (0 : ℝ)).indicator (fun w : ℝ ↦
          (Complex.exp (-s * (w : ℂ)) * rieszSum lam D.1 0 w) *
            ∫ v in Ioi (0 : ℝ), Complex.exp (-s * (v : ℂ)) * ((v ^ (k - 1) : ℝ) : ℂ)) u := by
      intro u; by_cases hu : 0 < u
      · rw [Set.indicator_of_mem hu]; exact h_inner_u u hu
      · have : (fun t : ℝ ↦ G (u, t)) = 0 := by ext t; simp [G, hu]
        simp [this, hu]
    simp_rw [h_ind_u]
    rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
      integral_mul_const, mul_assoc]
  rw [h_swap, integral_Ioi_cexp_neg_mul_rpow hk_pos hs_pos]
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  have hgam_ne : Complex.Gamma (k : ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hk_pos).ne'
  have hpow_ne : s ^ (k : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨rfl, _⟩; simp at hs_pos
  have hpow_add : s ^ (1 + (k : ℂ)) = s * s ^ (k : ℂ) := by
    rw [Complex.cpow_add _ _ hs_ne, Complex.cpow_one]
  have hgam_add : Complex.Gamma ((k : ℂ) + 1) = (k : ℂ) * Complex.Gamma (k : ℂ) :=
    Complex.Gamma_add_one (k : ℂ) hk_ne
  rw [hpow_add, hgam_add, extFun_eq_laplace_rieszSum_zero hlam D hconv hs]
  field_simp [hk_ne, hgam_ne, hpow_ne]

lemma perron_riesz_rect_diff_tendsto {lam : ℕ → ℝ} (D : DInftyExt lam)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    Tendsto (fun T : ℝ ↦
      (∫ y in (-T)..T,
        D.extFun ((ε₂ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) /
          ((ε₂ : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))) -
      (∫ y in (-T)..T,
        D.extFun ((ε₁ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((x : ℂ) * ((ε₁ : ℂ) + (y : ℂ) * Complex.I)) /
          ((ε₁ : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))))
      atTop (𝓝 0) := by
  let g : ℂ → ℂ := fun s ↦ D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))
  have hg_diff : DifferentiableOn ℂ g rightHalfPlane := by
    intro s hs; have hs' : 0 < s.re := hs
    have h1 : DifferentiableAt ℂ D.extFun s :=
      (D.isBoundedHolomorphicOn_extFun.1 s hs).differentiableAt (isOpen_rightHalfPlane.mem_nhds hs)
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (1 + (k : ℂ))) s :=
      ((hasDerivAt_id s).cpow_const (Or.inl (by simpa using hs'))).differentiableAt
    have h3_ne : s ^ (1 + (k : ℂ)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨rfl, _⟩; simp at hs'
    exact ((h1.mul (by fun_prop)).div h3 h3_ne).differentiableWithinAt
  have h_horiz_bound : ∀ T : ℝ, 1 ≤ T → ∀ σ_sign : ℝ, |σ_sign| = 1 →
      ‖∫ u in ε₁..ε₂, g ((u : ℂ) + (σ_sign * T : ℝ) * Complex.I)‖ ≤
        (ε₂ - ε₁) * (D.norm * Real.exp (|x| * ε₂) / T) := by
    intro T hT σ_sign hsign
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ : ℝ ↦ D.norm * Real.exp (|x| * ε₂) / T) hε₁₂ ?_
      intervalIntegrable_const).trans ?_
    · filter_upwards with u hu
      have hu_pos : 0 < u := hε₁.trans hu.1
      have hD : ‖D.extFun ((u : ℂ) + (σ_sign * T : ℝ) * Complex.I)‖ ≤ D.norm :=
        D.norm_extFun_apply_le (by simp [hu_pos])
      have hexp : ‖Complex.exp ((x : ℂ) * ((u : ℂ) + (σ_sign * T : ℝ) * Complex.I))‖ ≤
          Real.exp (|x| * ε₂) := by
        rw [Complex.norm_exp]; simp only [mul_re, ofReal_re, add_re, mul_im, ofReal_im, add_im,
          I_re, I_im, mul_zero, mul_one, zero_mul, sub_self, add_zero, sub_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self x, hu.2, abs_nonneg x])
      have hpow : T ≤ ‖((u : ℂ) + (σ_sign * T : ℝ) * Complex.I) ^ (1 + (k : ℂ))‖ := by
        have h1 := norm_cpow_vertical_line_ge (y := σ_sign * T) hu_pos hk
        have habs : |σ_sign * T| = T := by
          rw [abs_mul, hsign, one_mul, abs_of_pos (by linarith)]
        rw [habs] at h1
        calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
          _ ≤ T ^ (1 + k) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
          _ ≤ (max u T) ^ (1 + k) :=
              Real.rpow_le_rpow (by linarith) (le_max_right u T) (by linarith)
          _ ≤ _ := h1
      dsimp only [g]; rw [norm_div, norm_mul]
      exact div_le_div₀ (mul_nonneg D.norm_nonneg (Real.exp_pos _).le)
        (mul_le_mul hD hexp (norm_nonneg _) D.norm_nonneg) (by linarith) hpow
    · rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun T : ℝ ↦
      2 * ((ε₂ - ε₁) * (D.norm * Real.exp (|x| * ε₂) / T))) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simp only [norm_norm]
    have hrect : (uIcc ((ε₁ : ℂ) + (-T : ℝ) * Complex.I).re
        ((ε₂ : ℂ) + (T : ℝ) * Complex.I).re) ×ℂ
        (uIcc ((ε₁ : ℂ) + (-T : ℝ) * Complex.I).im
        ((ε₂ : ℂ) + (T : ℝ) * Complex.I).im) ⊆ rightHalfPlane := by
      rintro w ⟨hw_re, _⟩
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hw_re
      rw [uIcc_of_le hε₁₂] at hw_re
      exact lt_of_lt_of_le hε₁ hw_re.1
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((ε₁ : ℂ) + (-T : ℝ) * Complex.I) ((ε₂ : ℂ) + (T : ℝ) * Complex.I) (hg_diff.mono hrect)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, zero_add, mul_im] at hcauchy
    have hdiff_eq :
        (∫ y in (-T)..T, g ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (-T)..T, g ((ε₁ : ℂ) + (y : ℂ) * Complex.I)) =
        Complex.I * ((∫ u in ε₁..ε₂, g ((u : ℂ) + (-T : ℝ) * Complex.I)) -
          (∫ u in ε₁..ε₂, g ((u : ℂ) + (T : ℝ) * Complex.I))) := by
      have h1 : Complex.I • ((∫ y in (-T)..T, g ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) -
          (∫ y in (-T)..T, g ((ε₁ : ℂ) + (y : ℂ) * Complex.I))) =
          -((∫ u in ε₁..ε₂, g ((u : ℂ) + (-T : ℝ) * Complex.I)) -
            (∫ u in ε₁..ε₂, g ((u : ℂ) + (T : ℝ) * Complex.I))) := by
        rw [smul_sub]; linear_combination hcauchy
      have h2 := congr_arg (fun z : ℂ ↦ -Complex.I * z) h1
      simp only [smul_eq_mul] at h2
      have hnegI : -Complex.I * Complex.I = 1 := by simp
      calc (∫ y in (-T)..T, g ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) -
            (∫ y in (-T)..T, g ((ε₁ : ℂ) + (y : ℂ) * Complex.I))
          = (-Complex.I * Complex.I) * ((∫ y in (-T)..T, g ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) -
              (∫ y in (-T)..T, g ((ε₁ : ℂ) + (y : ℂ) * Complex.I))) := by rw [hnegI, one_mul]
        _ = -Complex.I * (Complex.I * ((∫ y in (-T)..T, g ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) -
              (∫ y in (-T)..T, g ((ε₁ : ℂ) + (y : ℂ) * Complex.I)))) := by ring
        _ = Complex.I * ((∫ u in ε₁..ε₂, g ((u : ℂ) + (-T : ℝ) * Complex.I)) -
              (∫ u in ε₁..ε₂, g ((u : ℂ) + (T : ℝ) * Complex.I))) := by rw [h2]; ring
    change ‖(∫ y in (-T)..T, g ((ε₂ : ℂ) + (y : ℂ) * Complex.I)) -
      (∫ y in (-T)..T, g ((ε₁ : ℂ) + (y : ℂ) * Complex.I))‖ ≤ _
    rw [hdiff_eq, norm_mul, Complex.norm_I, one_mul]
    have hb1 := h_horiz_bound T hT (-1) (by norm_num)
    have hb2 := h_horiz_bound T hT 1 (by norm_num)
    simp only [neg_one_mul, one_mul] at hb1 hb2
    linarith [norm_sub_le (∫ u in ε₁..ε₂, g ((u : ℂ) + (-T : ℝ) * Complex.I))
      (∫ u in ε₁..ε₂, g ((u : ℂ) + (T : ℝ) * Complex.I))]
  · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul
      (2 * ((ε₂ - ε₁) * (D.norm * Real.exp (|x| * ε₂))))).congr fun T ↦ by ring

lemma verticalIntegrable_perron_riesz_integrand {lam : ℕ → ℝ} (D : DInftyExt lam)
    {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) (x : ℝ) :
    Complex.VerticalIntegrable (fun s ↦
      D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) ε := by
  change Integrable (fun y : ℝ ↦
    D.extFun ((ε : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp ((x : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) /
      ((ε : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))) volume
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
      D.extFun ((ε : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp ((x : ℂ) * ((ε : ℂ) + (y : ℂ) * Complex.I)) /
        ((ε : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))) volume := by
    refine Continuous.aestronglyMeasurable (Continuous.div (Continuous.mul ?_ (by fun_prop)) ?_ ?_)
    · exact D.isBoundedHolomorphicOn_extFun.1.continuousOn.comp_continuous
        (by fun_prop) fun _ ↦ by simp [hε]
    · exact Continuous.cpow (by fun_prop) continuous_const fun _ ↦ by
        left; simp [hε]
    · intro y; rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩
      have := congr_arg Complex.re h; simp at this; linarith
  refine ((integrable_one_div_max_rpow hε hk).const_mul (D.norm * Real.exp (x * ε))).mono' hmeas ?_
  filter_upwards with y
  rw [norm_div, norm_mul, Complex.norm_exp]; simp only [mul_re, ofReal_re, add_re, mul_im,
    ofReal_im, add_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_self, add_zero, sub_zero]
  have hnonneg : 0 ≤ D.norm * Real.exp (x * ε) := mul_nonneg D.norm_nonneg (Real.exp_pos _).le
  calc ‖D.extFun _‖ * Real.exp (x * ε) / ‖_ ^ (1 + (k : ℂ))‖
      ≤ D.norm * Real.exp (x * ε) / (max ε |y|) ^ (1 + k) :=
        div_le_div₀ hnonneg
          (mul_le_mul_of_nonneg_right (D.norm_extFun_apply_le (by simp [hε]))
            (Real.exp_pos _).le)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le hε (le_max_left _ _)) _)
          (norm_cpow_vertical_line_ge (y := y) hε hk.le)
    _ = D.norm * Real.exp (x * ε) * ((max ε |y|) ^ (1 + k))⁻¹ := div_eq_mul_inv _ _

theorem perron_riesz_vertical_shift {lam : ℕ → ℝ} (D : DInftyExt lam)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {k : ℝ} (hk : 0 < k) (x : ℝ) :
    verticalLineIntegral ε₁ (fun s ↦
        D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) =
      verticalLineIntegral ε₂ (fun s ↦
        D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) := by
  suffices hle : ∀ a b : ℝ, 0 < a → a ≤ b →
      verticalLineIntegral a (fun s ↦
          D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) =
        verticalLineIntegral b (fun s ↦
          D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) by
    rcases le_total ε₁ ε₂ with h | h
    · exact hle ε₁ ε₂ hε₁ h
    · exact (hle ε₂ ε₁ hε₂ h).symm
  intro a b ha hab
  have hlim_a := intervalIntegral_tendsto_integral
    (verticalIntegrable_perron_riesz_integrand D ha hk x) tendsto_neg_atTop_atBot tendsto_id
  have hlim_b := intervalIntegral_tendsto_integral
    (verticalIntegrable_perron_riesz_integrand D (lt_of_lt_of_le ha hab) hk x)
    tendsto_neg_atTop_atBot tendsto_id
  have heq := tendsto_nhds_unique (hlim_b.sub hlim_a)
    (perron_riesz_rect_diff_tendsto D ha hab hk.le x)
  simp only [verticalLineIntegral_def]; rw [sub_eq_zero.mp heq]

/-- **Perron–Riesz summatory formula for $k > 0$** (Lemma 3.6, Eq. (11), `main.tex:372`):
for $D \in \mathcal{D}_\infty^{ext}(\lambda)$, $\varepsilon > 0$, $k > 0$, and $x \in \mathbb{R}$,
$$A^k(x) = \frac{\Gamma(k+1)}{2\pi i}
  \int_{\varepsilon - i\infty}^{\varepsilon + i\infty} \frac{D.\mathrm{extFun}(s) e^{x
    s}}{s^{1+k}}\,ds.$$ -/
theorem perron_riesz_sum_formula {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {ε : ℝ} (hε : 0 < ε) {k : ℝ} (hk : 0 < k) (x : ℝ) :
    rieszSum lam D.1 k x =
      Complex.Gamma ((k : ℂ) + 1) *
        verticalLineIntegral ε (fun s ↦
          D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) := by
  obtain ⟨s₀, hconv⟩ := D.2.1
  let α : ℝ := max ε (max 0 s₀.re) + 1
  have hα_pos : 0 < α := by dsimp [α]; linarith [le_max_left ε (max 0 s₀.re)]
  have hα_gt : max 0 s₀.re < α := by dsimp [α]; linarith [le_max_right ε (max 0 s₀.re)]
  let φ : ℝ → ℂ := fun t ↦ ((Real.exp (-α * t) : ℝ) : ℂ) * rieszSum lam D.1 k t
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]; intro t₀
    obtain ⟨N, _⟩ := (tendsto_atTop.mp hlam.tendsto_atTop (t₀ + 1)).exists
    have hM : ∀ t < lam N, ∀ n, N ≤ n → t ≤ lam n := fun t ht n hn ↦
      ht.le.trans (hlam.strictMono.monotone hn)
    have hev : φ =ᶠ[𝓝 t₀] fun t : ℝ ↦ ((Real.exp (-α * t) : ℝ) : ℂ) *
        ∑ n ∈ Finset.range N, D.1 n * (((max (t - lam n) 0) ^ k : ℝ) : ℂ) := by
      filter_upwards [eventually_lt_nhds (by linarith : t₀ < lam N)] with t ht
      dsimp only [φ]
      rw [rieszSum_eq_sum_of_le hlam D.1 k t (hM t ht), Finset.sum_filter]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hnt : lam n < t
      · simp [hnt, max_eq_left (sub_nonneg.mpr hnt.le)]
      · simp [hnt, max_eq_right (sub_nonpos.mpr (not_lt.mp hnt)), Real.zero_rpow hk.ne']
    refine ContinuousAt.congr ?_ hev.symm
    have hterm : ∀ n ∈ Finset.range N,
        Continuous (fun t : ℝ ↦ D.1 n * (((max (t - lam n) 0) ^ k : ℝ) : ℂ)) := fun n _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_id.sub continuous_const).max continuous_const).rpow_const
          fun _ ↦ Or.inr hk.le))
    exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)).continuousAt
  have hφ_int : Integrable φ volume := by
    have h1 : max 0 (abscissaConv lam D.1) ≤ ((max 0 s₀.re : ℝ) : EReal) :=
      max_le (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
        ((abscissaConv_le_of_convergesAt hlam D.1 hconv).trans
          (EReal.coe_le_coe_iff.mpr (le_max_right _ _)))
    exact integrable_exp_neg_mul_rieszSum hlam D.1
      (lt_of_le_of_lt h1 (EReal.coe_lt_coe_iff.mpr hα_gt)) hk.le
  have h𝓕_eval : ∀ w : ℝ,
      (𝓕 φ) w = (Complex.Gamma ((k : ℂ) + 1) /
          ((α : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) ^ (1 + (k : ℂ))) *
        D.extFun ((α : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul]
    rw [← integral_add_compl measurableSet_Iic,
      setIntegral_eq_zero_of_forall_eq_zero
        (fun t ht ↦ by simp [φ, rieszSum_of_nonpos hlam D.1 k ht]),
      zero_add, compl_Iic]
    · have hcongr : ∀ t ∈ Ioi (0 : ℝ),
          Complex.exp (((-2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I) * φ t =
            Complex.exp (-((α : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * (t : ℂ)) *
              rieszSum lam D.1 k t := fun t _ ↦ by
        dsimp only [φ]
        rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      let z : ℂ := (α : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
      have hz_re : max 0 s₀.re < z.re := by simpa [z] using hα_gt
      have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
      have hpow_ne : z ^ (1 + (k : ℂ)) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h0, _⟩; exact hz_ne h0
      have hgam_ne : Complex.Gamma ((k : ℂ) + 1) ≠ 0 := by
        have : (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.Gamma_ofReal]
        exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [extFun_eq_laplace_rieszSum hlam D hconv hk.le hz_re]
      have hpow_ne' : ((α : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) ^ (1 + (k : ℂ)) ≠ 0 :=
        hpow_ne
      dsimp only [z]
      field_simp [hpow_ne', hgam_ne]
    · refine hφ_int.norm.mono' ((by fun_prop : Continuous fun v : ℝ ↦
          Complex.exp (((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.mul
        hφ_int.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
      rw [norm_mul, Complex.norm_exp]; simp
  have h2π : 0 < 2 * Real.pi := by positivity
  have h𝓕_int : Integrable (𝓕 φ) volume := by
    have hmeas : AEStronglyMeasurable (𝓕 φ) volume := by
      have hcont : Continuous (𝓕 φ) := by
        rw [funext h𝓕_eval]
        refine Continuous.mul (continuous_const.div
          (Continuous.cpow (by fun_prop) continuous_const fun _ ↦ by left; simp [hα_pos])
          fun w ↦ by rw [Ne, Complex.cpow_eq_zero_iff]; rintro ⟨h, _⟩
                     have := congr_arg Complex.re h; simp at this; linarith)
          (D.isBoundedHolomorphicOn_extFun.1.continuousOn.comp_continuous
            (by fun_prop) fun _ ↦ by simp [hα_pos])
      exact hcont.aestronglyMeasurable
    refine (((integrable_one_div_max_rpow hα_pos hk).comp_mul_left' h2π.ne').const_mul
      (Real.Gamma (k + 1) * D.norm)).mono' hmeas ?_
    filter_upwards with w
    rw [h𝓕_eval w, norm_mul, norm_div]
    have hgam_pos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hgam_norm : ‖Complex.Gamma ((k : ℂ) + 1)‖ = Real.Gamma (k + 1) := by
      have : (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hgam_pos.le]
    rw [hgam_norm]
    calc Real.Gamma (k + 1) / ‖_ ^ (1 + (k : ℂ))‖ * ‖D.extFun _‖
        ≤ (Real.Gamma (k + 1) / (max α |2 * Real.pi * w|) ^ (1 + k)) * D.norm :=
          mul_le_mul
            (div_le_div_of_nonneg_left hgam_pos.le
              (Real.rpow_pos_of_pos (lt_of_lt_of_le hα_pos (le_max_left _ _)) _)
              (norm_cpow_vertical_line_ge (y := 2 * Real.pi * w) hα_pos hk.le))
            (D.norm_extFun_apply_le (by simp [hα_pos])) (norm_nonneg _) (by positivity)
      _ = Real.Gamma (k + 1) * D.norm * ((max α |2 * Real.pi * w|) ^ (1 + k))⁻¹ := by ring
  have hinv : (𝓕⁻ (𝓕 φ)) x = φ x := hφ_int.fourierInv_fourier_eq h𝓕_int hφ_cont.continuousAt
  rw [Real.fourierInv_eq] at hinv
  have hinv' : (∫ w : ℝ, Complex.exp (2 * Real.pi * Complex.I * w * x) * (𝓕 φ) w) = φ x := by
    refine Eq.trans ?_ hinv
    congr 1 with w
    simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  have hsub_y :
      (∫ w : ℝ, Complex.exp (2 * Real.pi * Complex.I * w * x) * (𝓕 φ) w) =
        ((2 * Real.pi)⁻¹ : ℂ) *
          ∫ y : ℝ, Complex.exp ((y : ℂ) * Complex.I * x) * (𝓕 φ) ((2 * Real.pi)⁻¹ * y) := by
    have hc := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I * x) * (𝓕 φ) ((2 * Real.pi)⁻¹ * y))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr h2π), Complex.real_smul, Complex.ofReal_inv] at hc
    push_cast at hc
    refine Eq.trans ?_ hc
    congr 1 with w; rw [inv_mul_cancel_left₀ h2π.ne']; congr 2; ring
  rw [hsub_y] at hinv'
  have h_sum_eq : rieszSum lam D.1 k x =
      Complex.Gamma ((k : ℂ) + 1) *
        verticalLineIntegral α (fun s ↦
          D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) := by
    have hexp_mul := congr_arg (fun z : ℂ ↦ ((Real.exp (α * x) : ℝ) : ℂ) * z) hinv'
    have hφ_cancel : ((Real.exp (α * x) : ℝ) : ℂ) * φ x = rieszSum lam D.1 k x := by
      dsimp only [φ]; rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have : α * x + -α * x = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
    rw [hφ_cancel] at hexp_mul
    rw [← hexp_mul, verticalLineIntegral_def, ← mul_assoc, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    congr 1 with y
    rw [h𝓕_eval ((2 * Real.pi)⁻¹ * y), mul_inv_cancel_left₀ h2π.ne' y]
    have hexp_comb : ((Real.exp (α * x) : ℝ) : ℂ) * Complex.exp ((y : ℂ) * Complex.I * x) =
        Complex.exp ((x : ℂ) * ((α : ℂ) + (y : ℂ) * Complex.I)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((Real.exp (α * x) : ℝ) : ℂ) * ((2 * Real.pi)⁻¹ : ℂ) *
          (Complex.exp ((y : ℂ) * Complex.I * x) *
            ((Complex.Gamma ((k : ℂ) + 1) / ((α : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))) *
              D.extFun ((α : ℂ) + (y : ℂ) * Complex.I)))
        = Complex.Gamma ((k : ℂ) + 1) * (1 / (2 * (Real.pi : ℂ))) *
            (D.extFun ((α : ℂ) + (y : ℂ) * Complex.I) *
              (((Real.exp (α * x) : ℝ) : ℂ) * Complex.exp ((y : ℂ) * Complex.I * x)) /
              ((α : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))) := by push_cast; ring
      _ = _ := by rw [hexp_comb]
  rw [h_sum_eq, perron_riesz_vertical_shift D hα_pos hε hk x]

/-- **Perron–Riesz formula for $k > 0$** (Lemma 3.6, Eq. (11), `main.tex:372`):
for $D \in \mathcal{D}_\infty^{ext}(\lambda)$, $\varepsilon > 0$, $k > 0$, and $x > 0$,
$$R_x^k(D)(0) = \frac{\Gamma(k+1)}{2\pi i} \frac{1}{x^k}
  \int_{\varepsilon - i\infty}^{\varepsilon + i\infty}
  \frac{D.\mathrm{extFun}(s) e^{x s}}{s^{1+k}}\,ds.$$ -/
theorem perron_riesz_formula {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {ε : ℝ} (hε : 0 < ε) {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    rieszMean lam D.1 k x 0 =
      (Complex.Gamma ((k : ℂ) + 1) / ((x ^ k : ℝ) : ℂ)) *
        verticalLineIntegral ε (fun s ↦
          D.extFun s * Complex.exp ((x : ℂ) * s) / s ^ (1 + (k : ℂ))) := by
  rw [rieszMean_eq_div_rpow _ _ hx, show (fun n ↦ dirichletTerm lam D.1 n 0) = D.1 by
    ext n; simp [dirichletTerm_def], perron_riesz_sum_formula hlam D hε hk x,
    Real.rpow_neg hx.le, Complex.ofReal_inv]
  ring

end Papers.arxiv_1812_04925
