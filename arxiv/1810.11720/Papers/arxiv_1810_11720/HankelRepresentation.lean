module

/- Source paper attribution (adapted work):
   Adapted from: Dimiter Prodanov, "Regularized integral representations of the
   reciprocal Gamma function", arXiv:1810.11720 (v1), https://arxiv.org/abs/1810.11720.
   Copyright (c) 2018 Dimiter Prodanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_1810_11720.HankelContour
public import Papers.arxiv_1810_11720.Preliminaries

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Regularized Complex Hankel Representations of the Reciprocal Gamma Function

This module formalizes Heine's complex contour representation of $1 / \Gamma(z)$ on angled Hankel
contours $\Gamma_{\delta, \kappa}$ ($\delta \in (\pi / 2, \pi)$), the regularized Hankel contour
representations of the reciprocal Gamma function on angled contours and slit-lip keyhole contours
($\delta = \pi$), and their equivalence with the real hypersingular integral as the loop radius
shrinks to $0^+$ for Dimiter Prodanov, *Regularized integral representations of the reciprocal
$\Gamma$ function* (`arXiv:1810.11720v1`).

## Main declarations

- `Papers.arxiv_1810_11720.Complex.regHankelKernel`,
  `Papers.arxiv_1810_11720.Complex.regHankelKernel_def`,
  `Papers.arxiv_1810_11720.Complex.regHankelKernel_zero_left`,
  `Papers.arxiv_1810_11720.Complex.differentiableOn_regHankelKernel_slitPlane`: regularized kernel
  $\mathrm{Ker}(\tau) = (e^\tau - e_{n - 1}(\tau)) / \tau^z$ and its holomorphy on
  $\mathbb{C} \setminus (-\infty, 0]$.
- `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_cpow_of_re_lt_neg_one`,
  `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_cpow_eq_zero`,
  `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_truncExpPoly_div_cpow`,
  `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_truncExpPoly_div_cpow_eq_zero`:
  integrability and vanishing of power and polynomial terms along $\Gamma_{\delta, \kappa}$.
- `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_exp_div_cpow`,
  `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_exp_div_cpow`: Heine's reciprocal Gamma
  contour integral $(2 \pi i)^{-1} \int_{\Gamma_{\delta, \kappa}} e^\tau / \tau^w \, d\tau =
  1 / \Gamma(w)$.
- `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_regHankelKernel`,
  `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_regHankelKernel_eq_inv_Gamma`,
  `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_regHankelKernel_eq_sin_mul_integral`:
  angled regularized Hankel representation of $1 / \Gamma(z)$ and correspondence with the real
  integral representation.
- `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral`,
  `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_def`,
  `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_zero_eq_hankelIntegral`,
  `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_sin_add_circle`,
  `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_inv_Gamma`,
  `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_sin_mul_integral`,
  `Papers.arxiv_1810_11720.Complex.tendsto_cpow_one_sub_mul_exp_sub_truncExpPoly_zero`,
  `Papers.arxiv_1810_11720.Complex.tendsto_regHankelArcIntegral_zero`: slit-lip keyhole contour
  representation at $\delta = \pi$, residue/arc vanishing as $r \to 0^+$, and real-integral
  equivalence.

## Source correspondence

- `gammarep.tex` (`arXiv:1810.11720v1`):
  - Section 2 (Heine complex representation, line 203):
    `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_exp_div_cpow`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_exp_div_cpow`.
  - Section 3, Theorem 2 (lines 377–435): `Papers.arxiv_1810_11720.Complex.regHankelKernel`,
    `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_cpow_of_re_lt_neg_one`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_cpow_eq_zero`,
    `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_truncExpPoly_div_cpow`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_truncExpPoly_div_cpow_eq_zero`,
    `Papers.arxiv_1810_11720.Complex.isHankelContourIntegrable_regHankelKernel`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_regHankelKernel_eq_inv_Gamma`,
    `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral`,
    `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_sin_add_circle`,
    `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_inv_Gamma`,
    `Papers.arxiv_1810_11720.Complex.tendsto_cpow_one_sub_mul_exp_sub_truncExpPoly_zero`,
    `Papers.arxiv_1810_11720.Complex.tendsto_regHankelArcIntegral_zero`,
    `Papers.arxiv_1810_11720.Complex.regKeyholeIntegral_eq_sin_mul_integral`,
    `Papers.arxiv_1810_11720.Complex.hankelContourIntegral_regHankelKernel_eq_sin_mul_integral`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_1810_11720

namespace Complex

open _root_.Complex

/-! ### Regularized Hankel kernel -/

/-- The regularized Hankel kernel $\mathrm{Ker}(\tau) = (e^\tau - e_{n - 1}(\tau)) / \tau^z$
associated with integer truncation order $n \in \mathbb{Z}$ and complex exponent
$z \in \mathbb{C}$. -/
noncomputable def regHankelKernel (n : ℤ) (z : ℂ) (τ : ℂ) : ℂ :=
  (Complex.exp τ - Ring.truncExpPoly (n - 1) τ) / τ ^ z

/-- Unfolded quotient formula for `Complex.regHankelKernel`. -/
theorem regHankelKernel_def (n : ℤ) (z τ : ℂ) :
    regHankelKernel n z τ = (Complex.exp τ - Ring.truncExpPoly (n - 1) τ) / τ ^ z := by
  rfl

@[simp, grind =]
theorem regHankelKernel_zero_left (z τ : ℂ) :
    regHankelKernel 0 z τ = Complex.exp τ / τ ^ z := by
  simp [regHankelKernel_def]

/-- For every $n \in \mathbb{Z}$ and $z \in \mathbb{C}$, the regularized Hankel kernel
`Complex.regHankelKernel n z` is holomorphic on $\mathbb{C} \setminus (-\infty, 0]$. -/
theorem differentiableOn_regHankelKernel_slitPlane (n : ℤ) (z : ℂ) :
    DifferentiableOn ℂ (regHankelKernel n z) Complex.slitPlane := by
  intro τ hτ
  have hnum := Complex.differentiable_exp.differentiableAt.sub
    (Complex.differentiable_truncExpPoly (n - 1)).differentiableAt (x := τ)
  have hne : τ ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hτ)]
    exact Complex.exp_ne_zero _
  exact (hnum.div (differentiableAt_id.cpow_const hτ) hne).differentiableWithinAt

/-! ### Vanishing of power and polynomial terms along $\Gamma_{\delta, \kappa}$ -/

private lemma hankelRayPoint_ne_zero {φ r : ℝ} (hr : 0 < r) : hankelRayPoint φ r ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [norm_hankelRayPoint φ hr.le, norm_zero] at hn
  linarith

private lemma hankelArcPoint_eq_hankelRayPoint (κ φ : ℝ) :
    hankelArcPoint κ φ = hankelRayPoint φ κ := by
  rw [hankelArcPoint_def, hankelRayPoint_def]

private lemma hankelRayPoint_mem_slitPlane {φ r : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) : hankelRayPoint φ r ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg, arg_hankelRayPoint hr ⟨hφ.1, hφ.2.le⟩]
  exact ⟨hφ.2.ne, hankelRayPoint_ne_zero hr⟩

private lemma hankelArcPoint_mem_slitPlane {κ φ : ℝ} (hκ : 0 < κ)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) : hankelArcPoint κ φ ∈ Complex.slitPlane :=
  hankelArcPoint_eq_hankelRayPoint κ φ ▸ hankelRayPoint_mem_slitPlane hκ hφ

private lemma hankelRayPoint_cpow {φ r : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi)
    (w : ℂ) :
    (hankelRayPoint φ r) ^ w = (r : ℂ) ^ w * Complex.exp (Complex.I * (φ : ℂ) * w) := by
  have hlog : Complex.log (hankelRayPoint φ r) = (Real.log r : ℂ) + (φ : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [Complex.log_re, Complex.log_im, norm_hankelRayPoint φ hr.le, arg_hankelRayPoint hr hφ]
  rw [Complex.cpow_def_of_ne_zero (hankelRayPoint_ne_zero hr),
    Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le,
    hlog, add_mul, Complex.exp_add]
  congr 2; ring

private lemma norm_hankelRayPoint_cpow {φ r : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) (w : ℂ) :
    ‖(hankelRayPoint φ r) ^ w‖ = r ^ w.re * Real.exp (-φ * w.im) := by
  rw [hankelRayPoint_cpow hr hφ w, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
    Complex.norm_exp]
  congr 2; simp [Complex.mul_re]

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt

private lemma hasDerivAt_hankelRayPoint (φ r : ℝ) :
    HasDerivAt (hankelRayPoint φ) (hankelRayTangent φ) r := by
  rw [funext (hankelRayPoint_def φ), hankelRayTangent_def]
  simpa only [one_mul] using (hasDerivAt_ofReal r).mul_const (Complex.exp (Complex.I * (φ : ℂ)))

private lemma hasDerivAt_hankelArcPoint (κ φ : ℝ) :
    HasDerivAt (hankelArcPoint κ) (hankelArcTangent κ φ) φ := by
  have hd := (((hasDerivAt_ofReal φ).const_mul Complex.I).cexp).const_mul (κ : ℂ)
  rw [funext (hankelArcPoint_def κ), hankelArcTangent_def]
  exact hd.congr_deriv (by ring)

private lemma isHankelContourIntegrable_smul_left {δ κ : ℝ} (c : ℂ) {F : ℂ → ℂ}
    (hF : IsHankelContourIntegrable δ κ F) :
    IsHankelContourIntegrable δ κ (fun τ ↦ c * F τ) :=
  isHankelContourIntegrable_smul c hF

/-- For $0 < \delta < \pi$, $\kappa > 0$, and $w \in \mathbb{C}$ with $\mathrm{Re}(w) < -1$, the
complex power $\tau \mapsto \tau^w$ is Bochner integrable along the Hankel contour
$\Gamma_{\delta, \kappa}$. -/
theorem isHankelContourIntegrable_cpow_of_re_lt_neg_one {δ κ : ℝ} {w : ℂ}
    (hδ_pos : 0 < δ) (hδ_pi : δ < Real.pi) (hκ : 0 < κ) (hw : w.re < -1) :
    IsHankelContourIntegrable δ κ (fun τ ↦ τ ^ w) := by
  have h_ray : ∀ (φ : ℝ) (c : ℂ), φ ∈ Set.Ioo (-Real.pi) Real.pi → ‖c‖ = 1 →
      IntegrableOn (fun r ↦ c • (hankelRayPoint φ r) ^ w) (Set.Ici κ) := by
    intro φ c hφ hc
    have hcont : ContinuousOn (fun r ↦ c • (hankelRayPoint φ r) ^ w) (Set.Ici κ) :=
      (continuousOn_const (s := Set.Ici κ) (c := c)).smul fun r hr ↦
        ((continuousAt_cpow_const (hankelRayPoint_mem_slitPlane (hκ.trans_le hr) hφ)).comp
          (hasDerivAt_hankelRayPoint φ r).continuousAt).continuousWithinAt
    have hdom : IntegrableOn (fun r : ℝ ↦ r ^ w.re * Real.exp (-φ * w.im)) (Set.Ici κ) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        ((integrableOn_Ioi_rpow_of_lt hw hκ).mul_const (Real.exp (-φ * w.im)))
    rw [IntegrableOn, ← integrable_norm_iff (hcont.aestronglyMeasurable measurableSet_Ici)]
    refine hdom.congr_fun (fun r hr ↦ ?_) measurableSet_Ici
    dsimp only
    rw [norm_smul, hc, one_mul, norm_hankelRayPoint_cpow (hκ.trans_le hr) ⟨hφ.1, hφ.2.le⟩]
  have hneg_mem : -δ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hpos_mem : δ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, hδ_pi⟩
  have harc_cont : ContinuousOn
      (fun φ ↦ hankelArcTangent κ φ • (hankelArcPoint κ φ) ^ w) (Set.Icc (-δ) δ) := by
    intro φ hφ
    have hφ_ioo : φ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_of_lt_of_le hneg_mem.1 hφ.1, lt_of_le_of_lt hφ.2 hδ_pi⟩
    have h1 : ContinuousAt (hankelArcTangent κ) φ := by
      rw [funext (hankelArcTangent_def κ)]; fun_prop
    exact (h1.smul ((continuousAt_cpow_const (hankelArcPoint_mem_slitPlane hκ hφ_ioo)).comp
      (hasDerivAt_hankelArcPoint κ φ).continuousAt)).continuousWithinAt
  rw [isHankelContourIntegrable_iff]
  exact ⟨h_ray (-δ) (-hankelRayTangent (-δ)) hneg_mem (by rw [norm_neg, norm_hankelRayTangent]),
    harc_cont.integrableOn_Icc,
    h_ray δ (hankelRayTangent δ) hpos_mem (norm_hankelRayTangent δ)⟩

/-- For $0 < \delta < \pi$, $\kappa > 0$, and $w \in \mathbb{C}$ with $\mathrm{Re}(w) < -1$, the
oriented Hankel contour integral of $\tau \mapsto \tau^w$ along $\Gamma_{\delta, \kappa}$ vanishes
identically. -/
theorem hankelContourIntegral_cpow_eq_zero {δ κ : ℝ} {w : ℂ}
    (hδ_pos : 0 < δ) (hδ_pi : δ < Real.pi) (hκ : 0 < κ) (hw : w.re < -1) :
    hankelContourIntegral δ κ (fun τ ↦ τ ^ w) = 0 := by
  have hw1_re : (w + 1).re < 0 := by simp only [add_re, one_re]; linarith
  have hw1_ne : w + 1 ≠ 0 := fun h ↦ by simp [h] at hw1_re
  let G : ℂ → ℂ := fun τ ↦ τ ^ (w + 1) / (w + 1)
  have hG_deriv : ∀ {τ : ℂ}, τ ∈ Complex.slitPlane → HasDerivAt G (τ ^ w) τ := by
    intro τ hτ
    exact (((hasDerivAt_id _).cpow_const hτ (c := w + 1)).div_const (w + 1)).congr_deriv
      (by rw [id_eq, add_sub_cancel_right, mul_one, mul_div_cancel_left₀ _ hw1_ne])
  obtain ⟨hlo_int', harc_int, hhi_int⟩ :=
    (isHankelContourIntegrable_iff _ _ _).mp
      (isHankelContourIntegrable_cpow_of_re_lt_neg_one hδ_pos hδ_pi hκ hw)
  have h_ray_eval : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
      IntegrableOn (fun r ↦ hankelRayTangent φ • (hankelRayPoint φ r) ^ w) (Set.Ici κ) →
      (∫ r in Set.Ici κ, hankelRayTangent φ • (hankelRayPoint φ r) ^ w) =
        -G (hankelArcPoint κ φ) := by
    intro φ hφ hint_ici
    rw [integral_Ici_eq_integral_Ioi]
    have hderiv_r : ∀ r ∈ Set.Ici κ,
        HasDerivAt (fun u : ℝ ↦ G (hankelRayPoint φ u))
          (hankelRayTangent φ • (hankelRayPoint φ r) ^ w) r := fun r hr ↦
      HasDerivAt.scomp r (hG_deriv (hankelRayPoint_mem_slitPlane (hκ.trans_le hr) hφ))
        (hasDerivAt_hankelRayPoint φ r)
    have hlim : Tendsto (fun r : ℝ ↦ G (hankelRayPoint φ r)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmaj : Tendsto
          (fun r : ℝ ↦ (Real.exp (-φ * (w + 1).im) / ‖w + 1‖) * r ^ (- (-(w + 1).re)))
          atTop (nhds 0) := by
        simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hw1_re)).const_mul
          (Real.exp (-φ * (w + 1).im) / ‖w + 1‖)
      refine hmaj.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      dsimp only [G]
      rw [norm_div, norm_hankelRayPoint_cpow hr ⟨hφ.1, hφ.2.le⟩ (w + 1), neg_neg]; ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_r
      (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hint_ici) hlim, zero_sub,
      hankelArcPoint_eq_hankelRayPoint]
  have hneg_mem : -δ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hpos_mem : δ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith, hδ_pi⟩
  have hlo_int :
      IntegrableOn (fun r ↦ hankelRayTangent (-δ) • (hankelRayPoint (-δ) r) ^ w)
        (Set.Ici κ) :=
    IntegrableOn.congr_fun hlo_int'.neg (fun _ _ ↦ by simp) measurableSet_Ici
  have hlo :
      (∫ r in Set.Ici κ, (-hankelRayTangent (-δ)) • (hankelRayPoint (-δ) r) ^ w) =
        G (hankelArcPoint κ (-δ)) := by
    rw [show (fun r ↦ (-hankelRayTangent (-δ)) • (hankelRayPoint (-δ) r) ^ w) =
      fun r ↦ -(hankelRayTangent (-δ) • (hankelRayPoint (-δ) r) ^ w) from
        funext fun _ ↦ neg_smul _ _, integral_neg, h_ray_eval (-δ) hneg_mem hlo_int, neg_neg]
  have harc :
      (∫ φ in Set.Icc (-δ) δ, hankelArcTangent κ φ • (hankelArcPoint κ φ) ^ w) =
        G (hankelArcPoint κ δ) - G (hankelArcPoint κ (-δ)) := by
    have hle : -δ ≤ δ := by linarith
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ G (hankelArcPoint κ u)) (fun φ hφ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr harc_int)
    rw [Set.uIcc_of_le hle] at hφ
    exact HasDerivAt.scomp φ (hG_deriv (hankelArcPoint_mem_slitPlane hκ
      ⟨lt_of_lt_of_le hneg_mem.1 hφ.1, lt_of_le_of_lt hφ.2 hδ_pi⟩))
      (hasDerivAt_hankelArcPoint κ φ)
  rw [hankelContourIntegral_def, hlo, harc, h_ray_eval δ hpos_mem hhi_int]
  abel

private lemma isHankelContourIntegrable_sum_range {δ κ : ℝ} (m : ℕ) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k < m, IsHankelContourIntegrable δ κ (f k)) :
    IsHankelContourIntegrable δ κ (fun τ ↦ ∑ k ∈ Finset.range m, f k τ) := by
  induction m with
  | zero => simp [isHankelContourIntegrable_iff]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact isHankelContourIntegrable_add
      (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) (hf m (Nat.lt_succ_self m))

private lemma hankelContourIntegral_sum_range_eq_zero {δ κ : ℝ} (m : ℕ)
    {f : ℕ → ℂ → ℂ}
    (hint : ∀ k < m, IsHankelContourIntegrable δ κ (f k))
    (hzero : ∀ k < m, hankelContourIntegral δ κ (f k) = 0) :
    hankelContourIntegral δ κ (fun τ ↦ ∑ k ∈ Finset.range m, f k τ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [hankelContourIntegral_add
      (isHankelContourIntegrable_sum_range m fun k hk ↦ hint k (Nat.lt_succ_of_lt hk))
      (hint m (Nat.lt_succ_self m)),
      ih (fun k hk ↦ hint k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hzero k (Nat.lt_succ_of_lt hk)),
      hzero m (Nat.lt_succ_self m), add_zero]

/-- For $0 < \delta < \pi$, $\kappa > 0$, an integer $n \ge 0$, and $z \in \mathbb{R}$ with
$n < z$, the truncated exponential quotient $\tau \mapsto e_{n - 1}(\tau) / \tau^z$ is Bochner
integrable along the Hankel contour $\Gamma_{\delta, \kappa}$. -/
theorem isHankelContourIntegrable_truncExpPoly_div_cpow {δ κ : ℝ} {n : ℤ} {z : ℝ}
    (hδ_pos : 0 < δ) (hδ_pi : δ < Real.pi) (hκ : 0 < κ) (hn : 0 ≤ n) (hz : (n : ℝ) < z) :
    IsHankelContourIntegrable δ κ
      (fun τ ↦ Ring.truncExpPoly (n - 1) τ / τ ^ (z : ℂ)) := by
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  refine isHankelContourIntegrable_congr_ne_zero hκ (fun τ hτ ↦ ?_)
    (isHankelContourIntegrable_sum_range n.toNat
      (f := fun k τ ↦ (k.factorial : ℂ)⁻¹ * τ ^ ((k : ℂ) - (z : ℂ))) fun k hk ↦ ?_)
  · rw [Ring.truncExpPoly_sub_one_of_nonneg hn, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.cpow_sub _ _ hτ, Complex.cpow_natCast]; ring
  · have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by
      rw [← hcast]; exact_mod_cast Nat.succ_le_of_lt hk
    have hw : ((k : ℂ) - (z : ℂ)).re < -1 := by
      simp only [sub_re, natCast_re, ofReal_re]; linarith
    exact isHankelContourIntegrable_smul_left (k.factorial : ℂ)⁻¹
      (isHankelContourIntegrable_cpow_of_re_lt_neg_one hδ_pos hδ_pi hκ hw)

/-- For $0 < \delta < \pi$, $\kappa > 0$, an integer $n \ge 0$, and $z \in \mathbb{R}$ with
$n < z$, the oriented Hankel contour integral of $\tau \mapsto e_{n - 1}(\tau) / \tau^z$ along
$\Gamma_{\delta, \kappa}$ vanishes identically. -/
theorem hankelContourIntegral_truncExpPoly_div_cpow_eq_zero {δ κ : ℝ} {n : ℤ} {z : ℝ}
    (hδ_pos : 0 < δ) (hδ_pi : δ < Real.pi) (hκ : 0 < κ) (hn : 0 ≤ n) (hz : (n : ℝ) < z) :
    hankelContourIntegral δ κ (fun τ ↦ Ring.truncExpPoly (n - 1) τ / τ ^ (z : ℂ)) = 0 := by
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  have hre_lt : ∀ k ∈ Finset.range n.toNat, ((k : ℂ) - (z : ℂ)).re < -1 := fun k hk ↦ by
    have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by
      rw [← hcast]; exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    simp only [sub_re, natCast_re, ofReal_re]; linarith
  rw [hankelContourIntegral_congr_ne_zero hκ
    (F₂ := fun τ ↦
      ∑ k ∈ Finset.range n.toNat, (k.factorial : ℂ)⁻¹ * τ ^ ((k : ℂ) - (z : ℂ)))
    fun τ hτ ↦ by
      rw [Ring.truncExpPoly_sub_one_of_nonneg hn, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.cpow_sub _ _ hτ, Complex.cpow_natCast]; ring]
  refine hankelContourIntegral_sum_range_eq_zero n.toNat
    (fun k hk ↦ isHankelContourIntegrable_smul_left (k.factorial : ℂ)⁻¹
      (isHankelContourIntegrable_cpow_of_re_lt_neg_one hδ_pos hδ_pi hκ
        (hre_lt k (Finset.mem_range.mpr hk)))) (fun k hk ↦ ?_)
  have hsmul := hankelContourIntegral_smul δ κ (k.factorial : ℂ)⁻¹
    (fun τ : ℂ ↦ τ ^ ((k : ℂ) - (z : ℂ)))
  simp only [smul_eq_mul] at hsmul
  rw [hsmul, hankelContourIntegral_cpow_eq_zero hδ_pos hδ_pi hκ
    (hre_lt k (Finset.mem_range.mpr hk)), mul_zero]

/-! ### Heine's complex contour integral on $\Gamma_{\delta, \kappa}$ -/

private lemma integrableOn_exp_neg_mul_rpow_Ici_of_pos {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (s : ℝ) : IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r) * r ^ s) (Set.Ici κ) := by
  have hc := (integrableOn_exp_neg_mul_cpow_Ici (mul_pos ha hκ) (-(s : ℂ))).norm
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ s) (Set.Ioi (a * κ)) :=
    Iff.mp integrableOn_Ici_iff_integrableOn_Ioi (IntegrableOn.congr_fun hc (fun t ht ↦ by
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
        Complex.norm_cpow_eq_rpow_re_of_pos ((mul_pos ha hκ).trans_le ht), neg_neg, ofReal_re])
      measurableSet_Ici)
  have hscaled := ((integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ ↦ Real.exp (-t) * t ^ s) κ ha).mpr h1).const_mul ((a ^ s)⁻¹)
  refine Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (IntegrableOn.congr_fun hscaled (fun r (hr : κ < r) ↦ ?_) measurableSet_Ioi)
  rw [Real.mul_rpow ha.le (hκ.trans hr).le, neg_mul]
  have ha_ne : a ^ s ≠ 0 := (Real.rpow_pos_of_pos ha s).ne'
  field_simp

/-- For $\delta \in (\pi / 2, \pi)$, $\kappa > 0$, and $w \in \mathbb{C}$, the Heine kernel
$\tau \mapsto e^\tau / \tau^w$ is Bochner integrable along $\Gamma_{\delta, \kappa}$. -/
theorem isHankelContourIntegrable_exp_div_cpow {δ κ : ℝ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (w : ℂ) :
    IsHankelContourIntegrable δ κ (fun τ ↦ Complex.exp τ / τ ^ w) := by
  have hδ_pos : 0 < δ := lt_trans (half_pos Real.pi_pos) hδ.1
  have ha : 0 < -Real.cos δ := neg_pos.mpr
    (Real.cos_neg_of_pi_div_two_lt_of_lt hδ.1 (by linarith [hδ.2, Real.pi_pos]))
  have h_ray : ∀ (φ : ℝ) (c : ℂ), φ ∈ Set.Ioo (-Real.pi) Real.pi →
      Real.cos φ = Real.cos δ → ‖c‖ = 1 →
      IntegrableOn
        (fun r ↦ c • (Complex.exp (hankelRayPoint φ r) / (hankelRayPoint φ r) ^ w))
        (Set.Ici κ) := by
    intro φ c hφ hcosφ hc
    have hcont : ContinuousOn
        (fun r ↦ c • (Complex.exp (hankelRayPoint φ r) / (hankelRayPoint φ r) ^ w))
        (Set.Ici κ) :=
      (continuousOn_const (s := Set.Ici κ) (c := c)).smul (ContinuousOn.div
        (Complex.continuous_exp.comp (continuous_iff_continuousAt.mpr fun r ↦
          (hasDerivAt_hankelRayPoint φ r).continuousAt)).continuousOn
        (fun r hr ↦ ((continuousAt_cpow_const
          (hankelRayPoint_mem_slitPlane (hκ.trans_le hr) hφ)).comp
          (hasDerivAt_hankelRayPoint φ r).continuousAt).continuousWithinAt)
        fun r hr ↦ by
          rw [Complex.cpow_def_of_ne_zero (hankelRayPoint_ne_zero (hκ.trans_le hr))]
          exact Complex.exp_ne_zero _)
    have hdom := (integrableOn_exp_neg_mul_rpow_Ici_of_pos ha hκ (-w.re)).const_mul
      (Real.exp (φ * w.im))
    rw [IntegrableOn, ← integrable_norm_iff (hcont.aestronglyMeasurable measurableSet_Ici)]
    refine IntegrableOn.congr_fun hdom (fun r hr ↦ ?_) measurableSet_Ici
    have hr_pos : 0 < r := hκ.trans_le hr
    rw [norm_smul, hc, one_mul, norm_div, Complex.norm_exp, re_hankelRayPoint, hcosφ,
      norm_hankelRayPoint_cpow hr_pos ⟨hφ.1, hφ.2.le⟩ w, Real.rpow_neg hr_pos.le,
      neg_mul φ w.im, Real.exp_neg, show - -Real.cos δ * r = r * Real.cos δ by ring]
    field_simp
  have hneg_mem : -δ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [hδ.2], by linarith [hδ_pos, hδ.2]⟩
  have hpos_mem : δ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hδ_pos, hδ.2], hδ.2⟩
  have harc_cont : ContinuousOn
      (fun φ ↦ hankelArcTangent κ φ •
        (Complex.exp (hankelArcPoint κ φ) / (hankelArcPoint κ φ) ^ w)) (Set.Icc (-δ) δ) := by
    intro φ hφ
    have hφ_ioo : φ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨lt_of_lt_of_le hneg_mem.1 hφ.1, lt_of_le_of_lt hφ.2 hδ.2⟩
    have h1 : ContinuousAt (hankelArcTangent κ) φ := by
      rw [funext (hankelArcTangent_def κ)]; fun_prop
    have h2 : ContinuousAt (fun u : ℝ ↦ Complex.exp (hankelArcPoint κ u)) φ :=
      Complex.continuous_exp.continuousAt.comp (hasDerivAt_hankelArcPoint κ φ).continuousAt
    have h3 : ContinuousAt (fun u : ℝ ↦ (hankelArcPoint κ u) ^ w) φ :=
      (continuousAt_cpow_const (hankelArcPoint_mem_slitPlane hκ hφ_ioo)).comp
        (hasDerivAt_hankelArcPoint κ φ).continuousAt
    have hne : (hankelArcPoint κ φ) ^ w ≠ 0 := by
      rw [hankelArcPoint_eq_hankelRayPoint,
        Complex.cpow_def_of_ne_zero (hankelRayPoint_ne_zero hκ)]
      exact Complex.exp_ne_zero _
    exact (h1.smul (h2.div h3 hne)).continuousWithinAt
  rw [isHankelContourIntegrable_iff]
  exact ⟨h_ray (-δ) (-hankelRayTangent (-δ)) hneg_mem (Real.cos_neg δ)
      (by rw [norm_neg, norm_hankelRayTangent]),
    harc_cont.integrableOn_Icc,
    h_ray δ (hankelRayTangent δ) hpos_mem rfl (norm_hankelRayTangent δ)⟩

private noncomputable def heineRayIntegrand (w : ℂ) (φ r : ℝ) : ℂ :=
  (r : ℂ) ^ (-w) *
    Complex.exp
      ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) + Complex.I * (1 - w) * (φ : ℂ))

private noncomputable def heineRayDeriv (w : ℂ) (φ r : ℝ) : ℂ :=
  (r : ℂ) ^ (-w) *
    (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) + Complex.I * (1 - w)) *
    Complex.exp
      ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) + Complex.I * (1 - w) * (φ : ℂ))

private noncomputable def heineDeformIntegral (κ : ℝ) (w : ℂ) (θ : ℝ) : ℂ :=
  (∫ r in Set.Ici κ, -heineRayIntegrand w (-θ) r) +
    (∫ φ in (-θ)..θ, hankelCircleIntegrand κ w φ) +
    (∫ r in Set.Ici κ, heineRayIntegrand w θ r)

private lemma continuousOn_heineRayIntegrand {κ : ℝ} (hκ : 0 < κ) (w : ℂ) (φ : ℝ) :
    ContinuousOn (heineRayIntegrand w φ) (Set.Ici κ) :=
  (Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
    Complex.ofReal_mem_slitPlane.mpr (hκ.trans_le hr)).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).add continuous_const)).continuousOn

private lemma continuousOn_heineRayDeriv {κ : ℝ} (hκ : 0 < κ) (w : ℂ) (φ : ℝ) :
    ContinuousOn (heineRayDeriv w φ) (Set.Ici κ) :=
  ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ hr ↦
      Complex.ofReal_mem_slitPlane.mpr (hκ.trans_le hr)).mul
    (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).add
      continuous_const).continuousOn).mul
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.mul continuous_const).add continuous_const)).continuousOn

private lemma integrableOn_heineRayIntegrand {κ : ℝ} (hκ : 0 < κ) (w : ℂ) {φ : ℝ}
    (hcos : Real.cos φ < 0) :
    IntegrableOn (heineRayIntegrand w φ) (Set.Ici κ) := by
  have hdom := (integrableOn_exp_neg_mul_rpow_Ici_of_pos (neg_pos.mpr hcos) hκ (-w.re)).const_mul
    (Real.exp (w.im * φ))
  rw [IntegrableOn, ← integrable_norm_iff
    ((continuousOn_heineRayIntegrand hκ w φ).aestronglyMeasurable measurableSet_Ici)]
  refine IntegrableOn.congr_fun hdom (fun r hr ↦ ?_) measurableSet_Ici
  have hr_pos : 0 < r := hκ.trans_le hr
  dsimp only [heineRayIntegrand]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, neg_re, Complex.norm_exp,
    Complex.add_re, ← hankelRayPoint_def, re_hankelRayPoint,
    show (Complex.I * (1 - w) * (φ : ℂ)).re = w.im * φ by simp [Complex.mul_re],
    Real.exp_add, show r * Real.cos φ = - -Real.cos φ * r by ring]
  ring

private lemma norm_heineRayDeriv_mid_le {r : ℝ} (hr : 0 ≤ r) (w : ℂ) (φ : ℝ) :
    ‖Complex.I * (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) + Complex.I * (1 - w)‖ ≤
      r + ‖1 - w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hr,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_I, one_mul]

private lemma integral_heineRayDeriv_eq_neg_circle {κ : ℝ} (hκ : 0 < κ) (w : ℂ) {φ₀ : ℝ}
    (hcos₀ : Real.cos φ₀ < 0) :
    (∫ r in Set.Ici κ, heineRayDeriv w φ₀ r) = -hankelCircleIntegrand κ w φ₀ := by
  let H : ℝ → ℂ := fun r ↦ Complex.I * (r : ℂ) ^ (1 - w) *
    Complex.exp
      ((r : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) + Complex.I * (1 - w) * (φ₀ : ℂ))
  have hH_deriv : ∀ r ∈ Set.Ici κ, HasDerivAt H (heineRayDeriv w φ₀ r) r := by
    intro r hr
    have hr_pos : 0 < r := hκ.trans_le hr
    have ht := (hasDerivAt_id (r : ℂ)).cpow_const (c := 1 - w)
      (Complex.ofReal_mem_slitPlane.mpr hr_pos)
    rw [id_eq, show (1 - w) - 1 = -w by ring, mul_one] at ht
    have hd2 :=
      (((hasDerivAt_ofReal r).mul_const (Complex.exp (Complex.I * (φ₀ : ℂ)))).add_const
        (Complex.I * (1 - w) * (φ₀ : ℂ))).cexp
    have hr_pow : (r : ℂ) ^ (1 - w) = (r : ℂ) ^ (-w) * (r : ℂ) := by
      rw [show (1 - w : ℂ) = -w + 1 by ring,
        Complex.cpow_add _ _ (ofReal_ne_zero.mpr hr_pos.ne'), Complex.cpow_one]
    exact ((ht.comp_ofReal.const_mul Complex.I).mul hd2).congr_deriv
      (by dsimp only [heineRayDeriv, id_eq]; rw [hr_pow]; ring)
  have ha₀ : 0 < -Real.cos φ₀ := neg_pos.mpr hcos₀
  have hH_int : IntegrableOn (heineRayDeriv w φ₀) (Set.Ioi κ) := by
    have hdom₀ := (((integrableOn_exp_neg_mul_rpow_Ici_of_pos ha₀ hκ (1 - w.re)).add
      ((integrableOn_exp_neg_mul_rpow_Ici_of_pos ha₀ hκ (-w.re)).const_mul
        ‖1 - w‖)).const_mul (Real.exp (w.im * φ₀)))
    refine Iff.mp integrableOn_Ici_iff_integrableOn_Ioi
      (hdom₀.mono'
        ((continuousOn_heineRayDeriv hκ w φ₀).aestronglyMeasurable measurableSet_Ici) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hr_pos : 0 < r := hκ.trans_le hr
    dsimp only [heineRayDeriv]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, neg_re,
      Complex.norm_exp, Complex.add_re, ← hankelRayPoint_def, re_hankelRayPoint,
      show (Complex.I * (1 - w) * (φ₀ : ℂ)).re = w.im * φ₀ by simp [Complex.mul_re],
      Real.exp_add]
    have hmid := norm_heineRayDeriv_mid_le hr_pos.le w φ₀
    have hr_rpow : r ^ (-w.re) * r = r ^ (1 - w.re) := by
      rw [sub_eq_add_neg, add_comm, Real.rpow_add hr_pos, Real.rpow_one]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid
      (Real.rpow_nonneg hr_pos.le _)) (by positivity)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [← hr_rpow, show r * Real.cos φ₀ = -(-Real.cos φ₀) * r by ring]; ring
  have hH_lim : Tendsto H atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - w.re) (-Real.cos φ₀)
      ha₀).const_mul (Real.exp (w.im * φ₀))
    rw [mul_zero] at hmaj
    refine hmaj.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr,
      sub_re, one_re, Complex.norm_exp, Complex.add_re, ← hankelRayPoint_def, re_hankelRayPoint,
      show (Complex.I * (1 - w) * (φ₀ : ℂ)).re = w.im * φ₀ by simp [Complex.mul_re],
      Real.exp_add, show r * Real.cos φ₀ = -(-Real.cos φ₀) * r by ring]; ring
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hH_int hH_lim, zero_sub]
  dsimp only [H]; rw [hankelCircleIntegrand_def, Complex.exp_add]; ring

private lemma hasDerivAt_integral_heineRayIntegrand {κ : ℝ} (hκ : 0 < κ) (w : ℂ)
    {φ₀ : ℝ} (hcos₀ : Real.cos φ₀ < 0) :
    HasDerivAt (fun φ : ℝ ↦ ∫ r in Set.Ici κ, heineRayIntegrand w φ r)
      (-hankelCircleIntegrand κ w φ₀) φ₀ := by
  let c : ℝ := -Real.cos φ₀ / 2
  have hc_def : c = -Real.cos φ₀ / 2 := rfl
  have hc : 0 < c := by linarith [hc_def, hcos₀]
  let U : Set ℝ := {φ : ℝ | Real.cos φ < -c} ∩ Set.Ioo (φ₀ - 1) (φ₀ + 1)
  have hU : U ∈ 𝓝 φ₀ := Filter.inter_mem
    ((isOpen_lt Real.continuous_cos continuous_const).mem_nhds
      (show Real.cos φ₀ < -c by linarith [hc_def, hcos₀]))
    (Ioo_mem_nhds (by linarith) (by linarith))
  let K : ℝ := Real.exp (‖1 - w‖ * (|φ₀| + 1))
  let bound : ℝ → ℝ := fun r ↦
    K * (Real.exp (-c * r) * r ^ (1 - w.re) + ‖1 - w‖ * (Real.exp (-c * r) * r ^ (-w.re)))
  have hb_int : IntegrableOn bound (Set.Ici κ) :=
    ((integrableOn_exp_neg_mul_rpow_Ici_of_pos hc hκ (1 - w.re)).add
      ((integrableOn_exp_neg_mul_rpow_Ici_of_pos hc hκ (-w.re)).const_mul ‖1 - w‖)).const_mul K
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall fun φ ↦
      (continuousOn_heineRayIntegrand hκ w φ).aestronglyMeasurable measurableSet_Ici)
    (integrableOn_heineRayIntegrand hκ w hcos₀)
    ((continuousOn_heineRayDeriv hκ w φ₀).aestronglyMeasurable measurableSet_Ici) ?_
    hb_int ?_).2).congr_deriv (integral_heineRayDeriv_eq_neg_circle hκ w hcos₀)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr φ hφ
    have hr_pos : 0 < r := hκ.trans_le hr
    have hφ_cos : Real.cos φ < -c := hφ.1
    have hφ_abs : |φ| ≤ |φ₀| + 1 := abs_le.mpr
      ⟨by linarith [hφ.2.1, neg_le_abs φ₀], by linarith [hφ.2.2, le_abs_self φ₀]⟩
    dsimp only [heineRayDeriv, bound, K]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, neg_re,
      Complex.norm_exp, Complex.add_re]
    have hmid := norm_heineRayDeriv_mid_le hr_pos.le w φ
    have hexp_le : Real.exp (((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))).re +
        (Complex.I * (1 - w) * (φ : ℂ)).re) ≤
        Real.exp (-c * r) * Real.exp (‖1 - w‖ * (|φ₀| + 1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
      · rw [← hankelRayPoint_def, re_hankelRayPoint]; nlinarith
      · refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hφ_abs (norm_nonneg _)
    have hr_rpow : r ^ (-w.re) * r = r ^ (1 - w.re) := by
      rw [sub_eq_add_neg, add_comm, Real.rpow_add hr_pos, Real.rpow_one]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg hr_pos.le _))
      hexp_le (by positivity) (by positivity)).trans_eq ?_
    rw [← hr_rpow]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with r _ φ _
    have hd_e1 := (((hasDerivAt_ofReal φ).const_mul Complex.I).cexp).const_mul (r : ℂ)
    have hd_e2 := (hasDerivAt_ofReal φ).const_mul (Complex.I * (1 - w))
    exact (((hd_e1.fun_add hd_e2).cexp).const_mul ((r : ℂ) ^ (-w))).congr_deriv
      (by dsimp only [heineRayDeriv]; ring)

private lemma hasDerivAt_heineDeformIntegral {κ : ℝ} (hκ : 0 < κ) (w : ℂ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) :
    HasDerivAt (heineDeformIntegral κ w) 0 θ := by
  have hcos : Real.cos θ < 0 := by
    rw [show θ = (θ - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    exact neg_lt_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2]))
  have hcos_neg : Real.cos (-θ) < 0 := by rwa [Real.cos_neg]
  have hd_hi := hasDerivAt_integral_heineRayIntegrand hκ w hcos
  have hd_lo :
      HasDerivAt (fun u : ℝ ↦ ∫ r in Set.Ici κ, -heineRayIntegrand w (-u) r)
        (-hankelCircleIntegrand κ w (-θ)) θ := by
    refine ((HasDerivAt.scomp θ (hasDerivAt_integral_heineRayIntegrand hκ w hcos_neg)
      (hasDerivAt_neg' θ)).neg.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)).congr_deriv (by simp)
    dsimp only [Function.comp_apply, Pi.neg_apply]
    exact integral_neg (heineRayIntegrand w (-u))
  have hcont_circ : Continuous (hankelCircleIntegrand κ w) := by
    rw [funext (hankelCircleIntegrand_def κ w)]; fun_prop
  have hd_right : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ ↦ ∫ φ in (0 : ℝ)..u, hankelCircleIntegrand κ w φ)
      (hankelCircleIntegrand κ w x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_circ.intervalIntegrable 0 x)
      (hcont_circ.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_circ.continuousAt
  have hd_arc :
      HasDerivAt (fun u : ℝ ↦ ∫ φ in (-u)..u, hankelCircleIntegrand κ w φ)
        (hankelCircleIntegrand κ w (-θ) + hankelCircleIntegrand κ w θ) θ := by
    refine (((hd_right θ).sub (HasDerivAt.scomp θ (hd_right (-θ))
      (hasDerivAt_neg' θ))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)).congr_deriv (by simp [add_comm])
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [sub_eq_add_neg, ← intervalIntegral.integral_symm 0 (-u), add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_circ.intervalIntegrable (-u) 0) (hcont_circ.intervalIntegrable 0 u)).symm
  exact ((hd_lo.add hd_arc).add hd_hi).congr_deriv (by abel)

private lemma heineDeformIntegral_eq_hankelContourIntegral {δ κ : ℝ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (w : ℂ) :
    heineDeformIntegral κ w δ =
      hankelContourIntegral δ κ (fun τ ↦ Complex.exp τ / τ ^ w) := by
  have hδ_pos : 0 < δ := lt_trans (half_pos Real.pi_pos) hδ.1
  have hle : -δ ≤ δ := by linarith
  have hneg_ioc : -δ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [hδ.2], by linarith [hδ_pos, hδ.2]⟩
  have hpos_ioc : δ ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [hδ_pos, hδ.2], hδ.2.le⟩
  rw [heineDeformIntegral, hankelContourIntegral_def]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
    dsimp only [heineRayIntegrand, smul_eq_mul]
    rw [hankelRayPoint_cpow (hκ.trans_le hr) hneg_ioc w, hankelRayTangent_def, hankelRayPoint_def,
      div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.exp_neg,
      show (r : ℂ) * Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) +
        Complex.I * (1 - w) * ((-δ : ℝ) : ℂ) =
        (r : ℂ) * Complex.exp (Complex.I * ((-δ : ℝ) : ℂ)) +
        Complex.I * ((-δ : ℝ) : ℂ) +
        -(Complex.I * ((-δ : ℝ) : ℂ) * w) by ring, Complex.exp_add, Complex.exp_add]
    ring
  · rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun φ hφ ↦ ?_
    dsimp only [smul_eq_mul]
    rw [hankelCircleIntegrand_def, hankelArcTangent_def, hankelArcPoint_eq_hankelRayPoint,
      hankelRayPoint_cpow hκ ⟨lt_trans hneg_ioc.1 hφ.1, le_trans hφ.2 hδ.2.le⟩ w,
      hankelRayPoint_def, show (1 - w : ℂ) = 1 + -w by ring,
      Complex.cpow_add _ _ (ofReal_ne_zero.mpr hκ.ne'), Complex.cpow_one,
      div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.exp_neg,
      show Complex.I * (1 + -w) * (φ : ℂ) =
        Complex.I * (φ : ℂ) + -(Complex.I * (φ : ℂ) * w) by ring, Complex.exp_add]
    ring
  · refine setIntegral_congr_fun measurableSet_Ici fun r hr ↦ ?_
    dsimp only [heineRayIntegrand, smul_eq_mul]
    rw [hankelRayPoint_cpow (hκ.trans_le hr) hpos_ioc w, hankelRayTangent_def, hankelRayPoint_def,
      div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.exp_neg,
      show (r : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) + Complex.I * (1 - w) * (δ : ℂ) =
        (r : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) + Complex.I * (δ : ℂ) +
        -(Complex.I * (δ : ℂ) * w) by ring, Complex.exp_add, Complex.exp_add]
    ring

private lemma heineDeformIntegral_pi_eq_hankelIntegral (κ : ℝ) (w : ℂ) :
    (2 * Real.pi * Complex.I)⁻¹ * heineDeformIntegral κ w Real.pi = hankelIntegral κ w := by
  have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have hexp_neg_pi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [ofReal_neg, mul_neg, Complex.exp_neg, hexp_pi, inv_neg, inv_one]
  rw [heineDeformIntegral, hankelIntegral_def]
  congr 1
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · refine setIntegral_congr_fun measurableSet_Ici fun r _ ↦ ?_
    dsimp only [heineRayIntegrand]
    rw [hankelLowerRayIntegrand_def, Complex.exp_add, hexp_neg_pi, ofReal_neg,
      show Complex.I * (1 - w) * -(Real.pi : ℂ) =
        -(Complex.I * (Real.pi : ℂ)) + Complex.I * (Real.pi : ℂ) * w by ring,
      Complex.exp_add, Complex.exp_neg, hexp_pi, inv_neg, inv_one, neg_one_mul,
      mul_neg_one, ← ofReal_neg, ← ofReal_exp]
    ring
  · refine setIntegral_congr_fun measurableSet_Ici fun r _ ↦ ?_
    dsimp only [heineRayIntegrand]
    rw [hankelUpperRayIntegrand_def, Complex.exp_add, hexp_pi,
      show Complex.I * (1 - w) * (Real.pi : ℂ) =
        Complex.I * (Real.pi : ℂ) + -(Complex.I * (Real.pi : ℂ) * w) by ring,
      Complex.exp_add, hexp_pi, neg_one_mul, mul_neg_one, ← ofReal_neg, ← ofReal_exp]
    ring

/-- Heine's complex contour representation of the reciprocal Gamma function on the angled Hankel
contour $\Gamma_{\delta, \kappa}$: for every $\delta \in (\pi / 2, \pi)$, $\kappa > 0$, and
$w \in \mathbb{C}$,
$(2 \pi i)^{-1} \int_{\Gamma_{\delta, \kappa}} e^\tau / \tau^w \, d\tau = \Gamma(w)^{-1}$. -/
theorem hankelContourIntegral_exp_div_cpow {δ κ : ℝ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (w : ℂ) :
    (2 * Real.pi * Complex.I)⁻¹ *
      hankelContourIntegral δ κ (fun τ ↦ Complex.exp τ / τ ^ w) =
      (Complex.Gamma w)⁻¹ := by
  have hδ_mem : δ ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨hδ.1, by linarith [Real.pi_pos, hδ.2]⟩
  have hpi_mem : Real.pi ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨half_lt_self Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hconst : heineDeformIntegral κ w δ = heineDeformIntegral κ w Real.pi := by
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo _ _)
      (fun _ hθ ↦
        (hasDerivAt_heineDeformIntegral hκ w hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ ?_) hδ_mem hpi_mem
    have hd := hasDerivAt_heineDeformIntegral hκ w hθ
    rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hθ) hd.differentiableAt,
      hd.hasFDerivAt.fderiv]
    ext; simp
  rw [← heineDeformIntegral_eq_hankelContourIntegral hδ hκ w, hconst,
    heineDeformIntegral_pi_eq_hankelIntegral, hankelIntegral_eq_inv_Gamma hκ w]

/-! ### Regularized complex reciprocal Gamma representations -/

/-- For $\delta \in (\pi / 2, \pi)$, $\kappa > 0$, non-integer $z > 0$, and $n = \lfloor z \rfloor$,
the regularized Hankel kernel `Complex.regHankelKernel n (z : ℂ)` is Bochner integrable along
$\Gamma_{\delta, \kappa}$. -/
theorem isHankelContourIntegrable_regHankelKernel {δ κ z : ℝ} {n : ℤ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    IsHankelContourIntegrable δ κ (regHankelKernel n (z : ℂ)) := by
  subst hn
  have hδ_pos : 0 < δ := lt_trans (half_pos Real.pi_pos) hδ.1
  have hn_nn : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz_pos.le
  have hz_gt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm
  exact isHankelContourIntegrable_congr_ne_zero hκ (fun _ _ ↦ (sub_div _ _ _).symm)
    (isHankelContourIntegrable_sub (isHankelContourIntegrable_exp_div_cpow hδ hκ (z : ℂ))
      (isHankelContourIntegrable_truncExpPoly_div_cpow hδ_pos hδ.2 hκ hn_nn hz_gt))

/-- Regularized complex reciprocal Gamma representation along the angled Hankel contour
$\Gamma_{\delta, \kappa}$: for $\delta \in (\pi / 2, \pi)$, $\kappa > 0$, non-integer $z > 0$,
and $n = \lfloor z \rfloor$,
$(2 \pi i)^{-1} \int_{\Gamma_{\delta, \kappa}} (e^\tau - e_{n - 1}(\tau)) / \tau^z \, d\tau =
\Gamma(z)^{-1}$. -/
theorem hankelContourIntegral_regHankelKernel_eq_inv_Gamma {δ κ z : ℝ} {n : ℤ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (2 * Real.pi * Complex.I)⁻¹ *
      hankelContourIntegral δ κ (regHankelKernel n (z : ℂ)) =
      ((Real.Gamma z)⁻¹ : ℂ) := by
  subst hn
  have hδ_pos : 0 < δ := lt_trans (half_pos Real.pi_pos) hδ.1
  have hn_nn : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz_pos.le
  have hz_gt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm
  rw [show regHankelKernel ⌊z⌋ (z : ℂ) = fun τ ↦ Complex.exp τ / τ ^ (z : ℂ) -
        Ring.truncExpPoly (⌊z⌋ - 1) τ / τ ^ (z : ℂ) from funext fun _ ↦ sub_div _ _ _,
    hankelContourIntegral_sub (isHankelContourIntegrable_exp_div_cpow hδ hκ (z : ℂ))
      (isHankelContourIntegrable_truncExpPoly_div_cpow hδ_pos hδ.2 hκ hn_nn hz_gt),
    hankelContourIntegral_truncExpPoly_div_cpow_eq_zero hδ_pos hδ.2 hκ hn_nn hz_gt,
    sub_zero, hankelContourIntegral_exp_div_cpow hδ hκ (z : ℂ), Complex.Gamma_ofReal]

private lemma norm_cpow_le_exp_pi_mul_rpow {τ : ℂ} (hτ : τ ≠ 0) (w : ℂ) :
    ‖τ ^ w‖ ≤ Real.exp (Real.pi * |w.im|) * ‖τ‖ ^ w.re := by
  rw [Complex.cpow_def_of_ne_zero hτ, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.log_im, Real.rpow_def_of_pos (norm_pos_iff.mpr hτ), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have harg : -τ.arg * w.im ≤ Real.pi * |w.im| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (by
      rw [abs_neg]
      exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi τ) (abs_nonneg _)))
  linarith

/-- Residue-order vanishing at $\tau = 0$: for every $n \in \mathbb{Z}$ and $z \in \mathbb{C}$
with $\mathrm{Re}(z) < n + 1$,
$\lim_{\tau \to 0, \, \tau \ne 0} \tau^{1 - z} (e^\tau - e_{n - 1}(\tau)) = 0$. -/
theorem tendsto_cpow_one_sub_mul_exp_sub_truncExpPoly_zero {n : ℤ} {z : ℂ}
    (hz : z.re < (n : ℝ) + 1) :
    Filter.Tendsto
      (fun τ : ℂ ↦ τ ^ (1 - z) * (Complex.exp τ - Ring.truncExpPoly (n - 1) τ))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
  let m : ℕ := (max n 0).toNat
  have htrunc_eq : ∀ τ : ℂ,
      Ring.truncExpPoly (n - 1) τ = Ring.truncExpPoly ((m : ℤ) - 1) τ := fun τ ↦ by
    rcases lt_or_ge n 0 with hn | hn
    · simp [m, max_eq_right hn.le, Ring.truncExpPoly_of_neg (by omega : n - 1 < 0)]
    · rw [show (m : ℤ) = n by dsimp only [m]; rw [max_eq_left hn, Int.toNat_of_nonneg hn] ]
  have hm_gt : 0 < (m : ℝ) + 1 - z.re := by
    rcases lt_or_ge n 0 with hn | hn
    · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hm0 : (m : ℝ) = 0 := by simp [m, max_eq_right hn.le]
      linarith
    · have hm : (m : ℝ) = (n : ℝ) := by
        exact_mod_cast (show (m : ℤ) = n by
          dsimp only [m]; rw [max_eq_left hn, Int.toNat_of_nonneg hn])
      linarith
  let C : ℝ := Real.exp (Real.pi * |(1 - z).im|) * (Real.exp 1 / (m.factorial : ℝ))
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ ((m : ℝ) + 1 - z.re)) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow hm_gt.ne'] using
      (Real.continuousAt_rpow_const 0 ((m : ℝ) + 1 - z.re) (Or.inr hm_gt.le)).tendsto
  have hmaj : Tendsto (fun τ : ℂ ↦ C * ‖τ‖ ^ ((m : ℝ) + 1 - z.re))
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((hrpow.comp (tendsto_zero_iff_norm_tendsto_zero.mp tendsto_id)).const_mul C)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with τ hne hτ_ball
  have hnorm_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hne
  have hnorm_lt : ‖τ‖ ≤ 1 := (dist_zero_right τ ▸ Metric.mem_ball.mp hτ_ball).le
  rw [htrunc_eq τ, norm_mul]
  have h2 := (norm_exp_sub_truncExpPoly_natCast_sub_one_le m τ).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hnorm_lt) (Nat.cast_nonneg _))
      (pow_nonneg hnorm_pos.le m))
  refine (mul_le_mul (norm_cpow_le_exp_pi_mul_rpow hne (1 - z)) h2 (norm_nonneg _)
    (by positivity)).trans_eq ?_
  have hp : ‖τ‖ ^ (1 - z).re * ‖τ‖ ^ m = ‖τ‖ ^ ((m : ℝ) + 1 - z.re) := by
    rw [← Real.rpow_natCast ‖τ‖ m, ← Real.rpow_add hnorm_pos, sub_re, one_re]
    congr 1; ring
  dsimp only [C]
  linear_combination Real.exp (Real.pi * |(1 - z).im|) * (Real.exp 1 / (m.factorial : ℝ)) * hp

/-- Vanishing of the circular arc integral of `Complex.regHankelKernel` as $r \to 0^+$ for all
$\delta \in \mathbb{R}$, $n \in \mathbb{Z}$, and $z \in \mathbb{C}$ with
$\mathrm{Re}(z) < n + 1$. -/
theorem tendsto_regHankelArcIntegral_zero (δ : ℝ) {n : ℤ} {z : ℂ}
    (hz : z.re < (n : ℝ) + 1) :
    Filter.Tendsto
      (fun r : ℝ ↦ ∫ φ in Set.Icc (-δ) δ,
        hankelArcTangent r φ * regHankelKernel n z (hankelArcPoint r φ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rcases lt_or_ge δ 0 with hδ_neg | hδ_nn
  · exact tendsto_const_nhds.congr fun _ ↦ by
      rw [Set.Icc_eq_empty (by linarith : ¬ -δ ≤ δ), setIntegral_empty]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let L : ℝ := 2 * δ + 1
    have hL : 0 < L := by dsimp only [L]; positivity
    have hres := Metric.tendsto_nhds.mp
      (tendsto_cpow_one_sub_mul_exp_sub_truncExpPoly_zero hz) (ε / L) (div_pos hε hL)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hres ⊢
    rcases hres with ⟨η, hη, hη_bound⟩
    refine ⟨η, hη, fun r hr_lt (hr_pos : 0 < r) ↦ ?_⟩
    rw [dist_zero_right] at hr_lt ⊢; rw [Real.norm_of_nonneg hr_pos.le] at hr_lt
    have hpt_le : ∀ φ ∈ Set.Icc (-δ) δ,
        ‖hankelArcTangent r φ * regHankelKernel n z (hankelArcPoint r φ)‖ ≤ ε / L := by
      intro φ _
      let τ : ℂ := hankelArcPoint r φ
      have hτ_norm : ‖τ‖ = r := norm_hankelArcPoint φ hr_pos.le
      have hτ_ne : τ ≠ 0 := norm_pos_iff.mp (hτ_norm.symm ▸ hr_pos)
      have hspec := hη_bound (by rwa [dist_zero_right, hτ_norm]) hτ_ne
      rw [dist_zero_right] at hspec
      have heq_norm : ‖hankelArcTangent r φ * regHankelKernel n z τ‖ =
          ‖τ ^ (1 - z) * (Complex.exp τ - Ring.truncExpPoly (n - 1) τ)‖ := by
        rw [regHankelKernel_def, norm_mul, norm_div, norm_hankelArcTangent φ hr_pos.le,
          norm_mul, Complex.cpow_sub _ _ hτ_ne, Complex.cpow_one, norm_div, hτ_norm]; ring
      exact (heq_norm ▸ hspec).le
    refine ((norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hpt_le).trans_eq ?_)
      |>.trans_lt ((mul_lt_mul_of_pos_left (by dsimp only [L]; linarith : 2 * δ < L)
        (div_pos hε hL)).trans_eq (div_mul_cancel₀ ε hL.ne'))
    rw [Real.volume_real_Icc_of_le (by linarith : -δ ≤ δ)]; ring

/-- The regularized Hankel keyhole contour integral of loop radius $r$ on the $\delta = \pi$
slit-lip contour around $(-\infty, 0]$, normalized by $(2 \pi i)^{-1}$. -/
noncomputable def regKeyholeIntegral (r : ℝ) (n : ℤ) (z : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ((∫ t in Set.Ici r, ((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
        (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (Complex.I * Real.pi * (z : ℂ))) +
      (∫ θ in (-Real.pi)..Real.pi, Complex.I * (r : ℂ) ^ (1 - (z : ℂ)) *
        (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) -
          Ring.truncExpPoly (n - 1) ((r : ℂ) * Complex.exp (Complex.I * θ))) *
        Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) +
      (∫ t in Set.Ici r, -(((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
        (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (-(Complex.I * Real.pi * (z : ℂ))))))

/-- Unfolded three-branch formula for `Complex.regKeyholeIntegral`. -/
theorem regKeyholeIntegral_def (r : ℝ) (n : ℤ) (z : ℝ) :
    regKeyholeIntegral r n z =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ t in Set.Ici r, ((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
            (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (Complex.I * Real.pi * (z : ℂ))) +
          (∫ θ in (-Real.pi)..Real.pi, Complex.I * (r : ℂ) ^ (1 - (z : ℂ)) *
            (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) -
              Ring.truncExpPoly (n - 1) ((r : ℂ) * Complex.exp (Complex.I * θ))) *
            Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) +
          (∫ t in Set.Ici r, -(((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
            (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (-(Complex.I * Real.pi * (z : ℂ)))))) := by
  rfl

@[simp, grind =]
theorem regKeyholeIntegral_zero_eq_hankelIntegral (r z : ℝ) :
    regKeyholeIntegral r 0 z = hankelIntegral r (z : ℂ) := by
  rw [regKeyholeIntegral_def, hankelIntegral_def, funext (hankelLowerRayIntegrand_def (z : ℂ)),
    funext (hankelCircleIntegrand_def r (z : ℂ)), funext (hankelUpperRayIntegrand_def (z : ℂ))]
  simp

private lemma integrableOn_sum_range_Ici {r : ℝ} {f : ℕ → ℝ → ℝ} (m : ℕ)
    (hf : ∀ k < m, IntegrableOn (f k) (Set.Ici r)) :
    IntegrableOn (fun t ↦ ∑ k ∈ Finset.range m, f k t) (Set.Ici r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    exact IntegrableOn.congr_fun
      ((ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m)))
      (fun _ _ ↦ (Finset.sum_range_succ _ m).symm) measurableSet_Ici

private lemma integrableOn_monomial_div_rpow_Ici {r z : ℝ} (hr : 0 < r) {k : ℕ}
    (hkz : (k : ℝ) - z < -1) :
    IntegrableOn (fun t : ℝ ↦ ((-t) ^ k / (k.factorial : ℝ)) / t ^ z) (Set.Ici r) := by
  refine IntegrableOn.congr_fun (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    ((integrableOn_Ioi_rpow_of_lt hkz hr).const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ))))
    (fun t ht ↦ ?_) measurableSet_Ici
  rw [show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow, neg_one_mul],
    Real.rpow_sub (hr.trans_le ht), Real.rpow_natCast]
  ring

private lemma integrableOn_truncExpPoly_div_rpow_Ici {r z : ℝ} {n : ℤ}
    (hr : 0 < r) (hn : 0 ≤ n) (hz : (n : ℝ) < z) :
    IntegrableOn (fun t : ℝ ↦ Ring.truncExpPoly (n - 1) (-t) / t ^ z) (Set.Ici r) := by
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  refine (integrableOn_sum_range_Ici n.toNat
    (f := fun k t ↦ ((-t) ^ k / (k.factorial : ℝ)) / t ^ z) fun k hk ↦ ?_).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ici
  · have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by
      rw [← hcast]; exact_mod_cast Nat.succ_le_of_lt hk
    exact integrableOn_monomial_div_rpow_Ici hr (by linarith)
  · rw [Ring.truncExpPoly_sub_one_of_nonneg hn, Finset.sum_div]

private lemma integrableOn_truncExpPoly_neg_mul_cpow_Ici {r z : ℝ} {n : ℤ}
    (hr : 0 < r) (hn : 0 ≤ n) (hz : (n : ℝ) < z) :
    IntegrableOn (fun t : ℝ ↦ (Ring.truncExpPoly (n - 1) (-t) : ℂ) * (t : ℂ) ^ (-(z : ℂ)))
      (Set.Ici r) := by
  refine IntegrableOn.congr_fun
    (Complex.ofRealCLM.integrable_comp (integrableOn_truncExpPoly_div_rpow_Ici hr hn hz))
    (fun t ht ↦ ?_) measurableSet_Ici
  have ht_pos : 0 < t := hr.trans_le ht
  rw [Complex.ofRealCLM_apply, ofReal_div, ofReal_truncExpPoly, ofReal_neg,
    div_eq_mul_inv, ofReal_cpow ht_pos.le z, ← Complex.cpow_neg]

private lemma ofReal_setIntegral_Ici (r : ℝ) (f : ℝ → ℝ) :
    (((∫ t in Set.Ici r, f t : ℝ) : ℂ)) = ∫ t in Set.Ici r, (f t : ℂ) := by
  simpa using (_root_.integral_ofReal (𝕜 := ℂ)).symm

/-- Branch-jump sine and circle decomposition of `Complex.regKeyholeIntegral` for $r > 0$,
$n \ge 0$, and $n < z$. -/
theorem regKeyholeIntegral_eq_sin_add_circle {r z : ℝ} {n : ℤ}
    (hr : 0 < r) (hn : 0 ≤ n) (hz : (n : ℝ) < z) :
    regKeyholeIntegral r n z =
      ((Real.sin (Real.pi * z) / Real.pi : ℝ) : ℂ) *
        ((∫ t in Set.Ici r,
            (Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t)) / t ^ z : ℝ) : ℂ) +
      (r : ℂ) ^ (1 - (z : ℂ)) / (2 * Real.pi) *
        (∫ θ in (-Real.pi)..Real.pi,
          (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) -
            Ring.truncExpPoly (n - 1) ((r : ℂ) * Complex.exp (Complex.I * θ))) *
          Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) := by
  have hint_base : IntegrableOn
      (fun t : ℝ ↦ ((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
        (t : ℂ) ^ (-(z : ℂ))) (Set.Ici r) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_cpow_Ici hr (z : ℂ)).sub
      (integrableOn_truncExpPoly_neg_mul_cpow_Ici hr hn hz)) (fun t _ ↦ ?_) measurableSet_Ici
    dsimp only [Pi.sub_apply]; rw [ofReal_sub, ofReal_exp, ofReal_truncExpPoly, ofReal_neg]; ring
  have h1 : IntegrableOn
      (fun t : ℝ ↦ ((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
        (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (Complex.I * Real.pi * (z : ℂ)))
      (Set.Ici r) := hint_base.mul_const _
  have h2 : IntegrableOn
      (fun t : ℝ ↦ -(((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
        (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (-(Complex.I * Real.pi * (z : ℂ)))))
      (Set.Ici r) := (hint_base.mul_const _).neg
  rw [regKeyholeIntegral_def, add_right_comm, ← integral_add h1 h2]
  have hexp_sin : Complex.exp (Complex.I * Real.pi * (z : ℂ)) -
      Complex.exp (-(Complex.I * Real.pi * (z : ℂ))) =
      2 * Complex.I * Complex.sin (Real.pi * (z : ℂ)) := by
    rw [Complex.sin, show -(Real.pi * (z : ℂ)) * Complex.I =
        -(Complex.I * Real.pi * (z : ℂ)) by ring,
      show Real.pi * (z : ℂ) * Complex.I = Complex.I * Real.pi * (z : ℂ) by ring]
    linear_combination -(Complex.exp (-(Complex.I * Real.pi * (z : ℂ))) -
      Complex.exp (Complex.I * Real.pi * (z : ℂ))) * Complex.I_mul_I
  have hray_comb :
      (∫ t in Set.Ici r,
        (((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
          (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (Complex.I * Real.pi * (z : ℂ)) +
        -(((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
          (t : ℂ) ^ (-(z : ℂ)) * Complex.exp (-(Complex.I * Real.pi * (z : ℂ)))))) =
      2 * Complex.I * Complex.sin (Real.pi * (z : ℂ)) *
        ((∫ t in Set.Ici r,
            (Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t)) / t ^ z : ℝ) : ℂ) := by
    rw [ofReal_setIntegral_Ici, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    have ht_pos : 0 < t := hr.trans_le ht
    rw [show (t : ℂ) ^ (-(z : ℂ)) = (((t ^ z)⁻¹ : ℝ) : ℂ) by
        rw [← Real.rpow_neg ht_pos.le, ofReal_cpow ht_pos.le (-z), ofReal_neg],
      ofReal_div, ofReal_inv, div_eq_mul_inv]
    linear_combination (((Real.exp (-t) - Ring.truncExpPoly (n - 1) (-t) : ℝ) : ℂ) *
      (((t ^ z : ℝ) : ℂ)⁻¹)) * hexp_sin
  rw [hray_comb, show (∫ θ in (-Real.pi)..Real.pi,
      Complex.I * (r : ℂ) ^ (1 - (z : ℂ)) *
        (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) -
          Ring.truncExpPoly (n - 1) ((r : ℂ) * Complex.exp (Complex.I * θ))) *
        Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) =
    Complex.I * (r : ℂ) ^ (1 - (z : ℂ)) *
      (∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) -
          Ring.truncExpPoly (n - 1) ((r : ℂ) * Complex.exp (Complex.I * θ))) *
        Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
    ofReal_div, ofReal_sin, ofReal_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp

private lemma keyhole_monomial_ray_add_circle_eq_zero {r z : ℝ} (hr : 0 < r) (k : ℕ)
    (hkz : (k : ℝ) - z < -1) :
    ((Real.sin (Real.pi * z) / Real.pi : ℝ) : ℂ) *
        ((∫ t in Set.Ici r, ((-t) ^ k / (k.factorial : ℝ)) / t ^ z : ℝ) : ℂ) +
      (r : ℂ) ^ (1 - (z : ℂ)) / (2 * Real.pi) *
        (∫ θ in (-Real.pi)..Real.pi,
          (((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k / (k.factorial : ℂ)) *
            Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) = 0 := by
  set α : ℝ := 1 + (k : ℝ) - z
  have hαc_ne : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith : α < 0).ne
  have hray_eval : (∫ t in Set.Ici r, ((-t) ^ k / (k.factorial : ℝ)) / t ^ z) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * (-(r ^ α / α)) := by
    rw [integral_Ici_eq_integral_Ioi, show (∫ t in Set.Ioi r,
        ((-t) ^ k / (k.factorial : ℝ)) / t ^ z) =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * ∫ t in Set.Ioi r, t ^ ((k : ℝ) - z) by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) ↦ ?_
        rw [show (-t) ^ k = (-1 : ℝ) ^ k * t ^ k by rw [← mul_pow, neg_one_mul],
          Real.rpow_sub (hr.trans ht), Real.rpow_natCast]; ring,
      integral_Ioi_rpow_of_lt hkz hr, show (k : ℝ) - z + 1 = α by dsimp only [α]; ring, neg_div]
  have hcirc_eval :
      (∫ θ in (-Real.pi)..Real.pi,
        (((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k / (k.factorial : ℂ)) *
          Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) =
      ((r : ℂ) ^ k / (k.factorial : ℂ)) *
        ((2 : ℂ) * (Real.sin (Real.pi * α) : ℂ) / (α : ℂ)) := by
    have hd : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt
          (fun u : ℝ ↦
            Complex.exp (Complex.I * (α : ℂ) * (u : ℂ)) / (Complex.I * (α : ℂ)))
          (Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ))) θ := fun θ _ ↦
      ((((hasDerivAt_ofReal θ).const_mul
        (Complex.I * (α : ℂ))).cexp).div_const (Complex.I * (α : ℂ))).congr_deriv
        (by rw [mul_one, mul_div_cancel_right₀ _ (mul_ne_zero Complex.I_ne_zero hαc_ne)])
    rw [show (∫ θ in (-Real.pi)..Real.pi,
          (((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k / (k.factorial : ℂ)) *
            Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) =
        ((r : ℂ) ^ k / (k.factorial : ℂ)) *
          (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ))) by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp : Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (1 - (z : ℂ)) * (θ : ℂ)) =
            Complex.exp (Complex.I * (α : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp only [α]; push_cast; ring
        linear_combination ((r : ℂ) ^ k / (k.factorial : ℂ)) * hexp,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _), ← sub_div]
    congr 1
    rw [ofReal_sin, ofReal_mul, Complex.sin, ofReal_neg,
      show -(Real.pi * (α : ℂ)) * Complex.I =
        -(Complex.I * (α : ℂ) * (Real.pi : ℂ)) by ring,
      show (Real.pi : ℂ) * (α : ℂ) * Complex.I =
        Complex.I * (α : ℂ) * (Real.pi : ℂ) by ring,
      mul_neg]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
    linear_combination -(Complex.exp (-(Complex.I * (α : ℂ) * (Real.pi : ℂ))) -
      Complex.exp (Complex.I * (α : ℂ) * (Real.pi : ℂ))) * Complex.I_mul_I
  have hsin_id : Real.sin (Real.pi * α) = (-1 : ℝ) ^ k * Real.sin (Real.pi * z) := by
    have hind : ∀ m : ℕ,
        Real.sin (Real.pi * (1 + (m : ℝ) - z)) = (-1 : ℝ) ^ m * Real.sin (Real.pi * z) := by
      intro m; induction m with
      | zero =>
        simp only [Nat.cast_zero, add_zero, pow_zero, one_mul]
        rw [show Real.pi * (1 - z) = Real.pi - Real.pi * z by ring, Real.sin_pi_sub]
      | succ m ih =>
        rw [show Real.pi * (1 + ((m + 1 : ℕ) : ℝ) - z) =
            Real.pi * (1 + (m : ℝ) - z) + Real.pi by push_cast; ring,
          Real.sin_add_pi, ih, pow_succ]; ring
    exact hind k
  have hr_pow : (r : ℂ) ^ (1 - (z : ℂ)) * (r : ℂ) ^ k = ((r ^ α : ℝ) : ℂ) := by
    rw [← Complex.cpow_natCast (r : ℂ) k, ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'),
      ofReal_cpow hr.le α]; congr 1; dsimp only [α]; push_cast; ring
  rw [hray_eval, hcirc_eval, hsin_id, ofReal_div, ofReal_mul, ofReal_div, ofReal_pow,
    ofReal_neg, ofReal_one, ofReal_natCast, ofReal_neg, ofReal_div, ofReal_mul, ofReal_pow,
    ofReal_neg, ofReal_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show (Real.sin (Real.pi * z) : ℂ) / Real.pi *
        ((-1 : ℂ) ^ k / (k.factorial : ℂ) * -(((r ^ α : ℝ) : ℂ) / (α : ℂ))) +
      (r : ℂ) ^ (1 - (z : ℂ)) / (2 * Real.pi) * ((r : ℂ) ^ k / (k.factorial : ℂ) *
        (2 * ((-1 : ℂ) ^ k * (Real.sin (Real.pi * z) : ℂ)) / (α : ℂ))) =
      (-((Real.sin (Real.pi * z) : ℂ) * (-1 : ℂ) ^ k * ((r ^ α : ℝ) : ℂ)) +
        (Real.sin (Real.pi * z) : ℂ) * (-1 : ℂ) ^ k *
          ((r : ℂ) ^ (1 - (z : ℂ)) * (r : ℂ) ^ k)) /
        ((Real.pi : ℂ) * (k.factorial : ℂ) * (α : ℂ)) by field_simp,
    hr_pow, neg_add_cancel, zero_div]

/-- Regularized Hankel keyhole contour representation at $\delta = \pi$: for every loop radius
$r > 0$, non-integer $z > 0$, and $n = \lfloor z \rfloor$,
`Complex.regKeyholeIntegral r n z = ((Real.Gamma z)⁻¹ : ℂ)`. -/
theorem regKeyholeIntegral_eq_inv_Gamma {r z : ℝ} {n : ℤ}
    (hr : 0 < r) (hz_pos : 0 < z) (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    regKeyholeIntegral r n z = ((Real.Gamma z)⁻¹ : ℂ) := by
  subst hn
  have hn_nn : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz_pos.le
  have hz_gt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm
  have hcast : ((⌊z⌋.toNat : ℕ) : ℝ) = (⌊z⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn_nn
  rw [regKeyholeIntegral_eq_sin_add_circle hr hn_nn hz_gt, ← Complex.Gamma_ofReal,
    ← hankelIntegral_eq_inv_Gamma hr (z : ℂ), hankelIntegral_eq_sin_add_circle hr (z : ℂ)]
  have hexp_ray_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) / t ^ z) (Set.Ici r) := by
    refine IntegrableOn.congr_fun (integrableOn_exp_neg_mul_cpow_Ici hr (z : ℂ)).norm
      (fun t ht ↦ ?_) measurableSet_Ici
    have ht_pos : 0 < t := hr.trans_le ht
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re, ofReal_re, Real.rpow_neg ht_pos.le,
      div_eq_mul_inv]
  have hray_split :
      (∫ t in Set.Ici r, (Real.exp (-t) - Ring.truncExpPoly (⌊z⌋ - 1) (-t)) / t ^ z) =
        (∫ t in Set.Ici r, Real.exp (-t) / t ^ z) -
          (∫ t in Set.Ici r, Ring.truncExpPoly (⌊z⌋ - 1) (-t) / t ^ z) := by
    rw [← integral_sub hexp_ray_int (integrableOn_truncExpPoly_div_rpow_Ici hr hn_nn hz_gt)]
    exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ sub_div _ _ _
  have hray_exp_cast : (((∫ t in Set.Ici r, Real.exp (-t) / t ^ z : ℝ) : ℂ)) =
      ∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-(z : ℂ)) := by
    rw [ofReal_setIntegral_Ici]
    exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      rw [ofReal_div, div_eq_mul_inv, ofReal_cpow (hr.trans_le ht).le z, ← Complex.cpow_neg]
  have hcirc_split :
      (∫ θ in (-Real.pi)..Real.pi,
        (Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) -
          Ring.truncExpPoly (⌊z⌋ - 1) ((r : ℂ) * Complex.exp (Complex.I * θ))) *
        Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) =
      (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) -
      (∫ θ in (-Real.pi)..Real.pi,
        Ring.truncExpPoly (⌊z⌋ - 1) ((r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((((Complex.differentiable_truncExpPoly (⌊z⌋ - 1)).continuous.comp
        (by fun_prop)).mul (by fun_prop)).intervalIntegrable _ _)
  have hpoly_vanish :
      ((Real.sin (Real.pi * z) / Real.pi : ℝ) : ℂ) *
          ((∫ t in Set.Ici r, Ring.truncExpPoly (⌊z⌋ - 1) (-t) / t ^ z : ℝ) : ℂ) +
        (r : ℂ) ^ (1 - (z : ℂ)) / (2 * Real.pi) *
          (∫ θ in (-Real.pi)..Real.pi,
            Ring.truncExpPoly (⌊z⌋ - 1) ((r : ℂ) * Complex.exp (Complex.I * θ)) *
              Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) = 0 := by
    have hind : ∀ m : ℕ, (m : ℝ) ≤ (⌊z⌋ : ℝ) →
        ((Real.sin (Real.pi * z) / Real.pi : ℝ) : ℂ) *
            ((∫ t in Set.Ici r,
                (∑ k ∈ Finset.range m, ((-t) ^ k / (k.factorial : ℝ)) / t ^ z) : ℝ) : ℂ) +
          (r : ℂ) ^ (1 - (z : ℂ)) / (2 * Real.pi) *
            (∫ θ in (-Real.pi)..Real.pi,
              (∑ k ∈ Finset.range m,
                (((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k / (k.factorial : ℂ)) *
                  Complex.exp (Complex.I * (1 - (z : ℂ)) * θ))) = 0 := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        have hm_le : (m : ℝ) ≤ (⌊z⌋ : ℝ) := by push_cast at hm; linarith
        have hkz : (m : ℝ) - z < -1 := by push_cast at hm; linarith
        have hsum_int := integrableOn_sum_range_Ici m
          (f := fun j t ↦ ((-t) ^ j / (j.factorial : ℝ)) / t ^ z) fun j hj ↦ by
            have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj.le
            exact integrableOn_monomial_div_rpow_Ici (z := z) (k := j) hr (by linarith)
        simp_rw [Finset.sum_range_succ]
        rw [integral_add hsum_int (integrableOn_monomial_div_rpow_Ici hr hkz),
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _), ofReal_add]
        linear_combination ih hm_le + keyhole_monomial_ray_add_circle_eq_zero hr m hkz
    rw [setIntegral_congr_fun measurableSet_Ici
        (g := fun t ↦
          ∑ k ∈ Finset.range ⌊z⌋.toNat, ((-t) ^ k / (k.factorial : ℝ)) / t ^ z)
        fun _ _ ↦ by rw [Ring.truncExpPoly_sub_one_of_nonneg hn_nn, Finset.sum_div],
      intervalIntegral.integral_congr
        (g := fun θ ↦ ∑ k ∈ Finset.range ⌊z⌋.toNat,
          (((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k / (k.factorial : ℂ)) *
            Complex.exp (Complex.I * (1 - (z : ℂ)) * θ))
        fun _ _ ↦ by rw [Ring.truncExpPoly_sub_one_of_nonneg hn_nn, Finset.sum_mul] ]
    exact hind ⌊z⌋.toNat hcast.le
  rw [hray_split, ofReal_sub, hray_exp_cast, hcirc_split, ofReal_div, ofReal_sin, ofReal_mul]
  rw [ofReal_div, ofReal_sin, ofReal_mul] at hpoly_vanish
  linear_combination -hpoly_vanish

/-- Equivalence of `Complex.regKeyholeIntegral` with the real regularized integral representation
by shrinking the keyhole radius to $0^+$: for $r > 0$, non-integer $z > 0$, and
$n = \lfloor z \rfloor$,
`regKeyholeIntegral r n z =
  ((sin (π z) / π * ∫ τ in Ioi 0, (e^{-τ} - e_{n-1}(-τ)) / τ^z : ℝ) : ℂ)`. -/
theorem regKeyholeIntegral_eq_sin_mul_integral {r z : ℝ} {n : ℤ}
    (hr : 0 < r) (hz_pos : 0 < z) (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    regKeyholeIntegral r n z =
      (((Real.sin (Real.pi * z) / Real.pi) *
        ∫ τ in Set.Ioi (0 : ℝ),
          (Real.exp (-τ) - Ring.truncExpPoly (n - 1) (-τ)) / τ ^ z : ℝ) : ℂ) := by
  subst hn
  have hn_nn : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz_pos.le
  have hz_gt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm
  have hz_lt : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
  let g : ℝ → ℝ := fun τ ↦
    (Real.exp (-τ) - Ring.truncExpPoly (⌊z⌋ - 1) (-τ)) / τ ^ z
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    Real.integrableOn_regRecipGammaIntegrand hz_pos hz_int
  have hray_lim : Tendsto (fun ε : ℝ ↦ ∫ τ in Set.Ici ε, g τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ τ in Set.Ioi (0 : ℝ), g τ)) := by
    refine Tendsto.congr'
      (f₁ := fun ε : ℝ ↦ ∫ τ in Set.Ioi (0 : ℝ), (Set.Ici ε).indicator g τ)
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hε)])
      (tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖g τ‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun τ ↦
          norm_indicator_le_norm_self g τ)
        hg_int.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hτ)] with ε hε
    exact (indicator_of_mem hε.le g).symm
  have hcirc_lim : Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) ^ (1 - (z : ℂ)) / (2 * Real.pi) *
        (∫ θ in (-Real.pi)..Real.pi,
          (Complex.exp ((ε : ℂ) * Complex.exp (Complex.I * θ)) -
            Ring.truncExpPoly (⌊z⌋ - 1) ((ε : ℂ) * Complex.exp (Complex.I * θ))) *
          Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have harc := (tendsto_regHankelArcIntegral_zero Real.pi
      (n := ⌊z⌋) (z := (z : ℂ)) (by simp [hz_lt])).const_mul ((2 * Real.pi * Complex.I)⁻¹)
    rw [mul_zero] at harc
    refine harc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      show (∫ θ in (-Real.pi)..Real.pi,
          hankelArcTangent ε θ * regHankelKernel ⌊z⌋ (z : ℂ) (hankelArcPoint ε θ)) =
        Complex.I * (ε : ℂ) ^ (1 - (z : ℂ)) *
          (∫ θ in (-Real.pi)..Real.pi,
            (Complex.exp ((ε : ℂ) * Complex.exp (Complex.I * θ)) -
              Ring.truncExpPoly (⌊z⌋ - 1) ((ε : ℂ) * Complex.exp (Complex.I * θ))) *
            Complex.exp (Complex.I * (1 - (z : ℂ)) * θ)) by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
          intervalIntegral.integral_of_le hle]
        refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
        rw [regHankelKernel_def, hankelArcTangent_def, hankelArcPoint_eq_hankelRayPoint,
          hankelRayPoint_cpow hε hθ (z : ℂ), hankelRayPoint_def,
          show (1 - (z : ℂ)) = 1 + -(z : ℂ) by ring,
          Complex.cpow_add _ _ (ofReal_ne_zero.mpr hε.ne'), Complex.cpow_one,
          div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv,
          ← Complex.cpow_neg, ← Complex.exp_neg,
          show Complex.I * (1 + -(z : ℂ)) * (θ : ℂ) =
            Complex.I * (θ : ℂ) + -(Complex.I * (θ : ℂ) * (z : ℂ)) by ring, Complex.exp_add]
        ring]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp
  have h1 := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hray_lim).const_mul
    ((Real.sin (Real.pi * z) / Real.pi : ℝ) : ℂ)).add hcirc_lim
  rw [add_zero, Function.comp_def, ← ofReal_mul] at h1
  refine tendsto_nhds_unique (f := fun ε : ℝ ↦ regKeyholeIntegral ε ⌊z⌋ z)
    (tendsto_const_nhds.congr' ?_) (h1.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [regKeyholeIntegral_eq_inv_Gamma hr hz_pos hz_int rfl,
      regKeyholeIntegral_eq_inv_Gamma hε hz_pos hz_int rfl]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (regKeyholeIntegral_eq_sin_add_circle hε hn_nn hz_gt).symm

/-- Equivalence between the angled regularized Hankel contour integral on $\Gamma_{\delta, \kappa}$
and the real hypersingular reciprocal Gamma integral: for $\delta \in (\pi / 2, \pi)$,
$\kappa > 0$, non-integer $z > 0$, and $n = \lfloor z \rfloor$,
$(2 \pi i)^{-1} \int_{\Gamma_{\delta, \kappa}} (e^\tau - e_{n - 1}(\tau)) / \tau^z \, d\tau =
(\sin(\pi z) / \pi) \int_0^\infty (e^{-\tau} - e_{n - 1}(-\tau)) / \tau^z \, d\tau$. -/
theorem hankelContourIntegral_regHankelKernel_eq_sin_mul_integral {δ κ z : ℝ} {n : ℤ}
    (hδ : δ ∈ Set.Ioo (Real.pi / 2) Real.pi) (hκ : 0 < κ) (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) (hn : n = ⌊z⌋) :
    (2 * Real.pi * Complex.I)⁻¹ *
      hankelContourIntegral δ κ (regHankelKernel n (z : ℂ)) =
      (((Real.sin (Real.pi * z) / Real.pi) *
        ∫ τ in Set.Ioi (0 : ℝ),
          (Real.exp (-τ) - Ring.truncExpPoly (n - 1) (-τ)) / τ ^ z : ℝ) : ℂ) := by
  rw [hankelContourIntegral_regHankelKernel_eq_inv_Gamma hδ hκ hz_pos hz_int hn,
    ← regKeyholeIntegral_eq_inv_Gamma hκ hz_pos hz_int hn,
    regKeyholeIntegral_eq_sin_mul_integral hκ hz_pos hz_int hn]

end Complex

end Papers.arxiv_1810_11720
