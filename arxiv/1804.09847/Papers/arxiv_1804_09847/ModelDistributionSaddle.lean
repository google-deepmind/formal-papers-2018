module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.ModelDistributionCore

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Distribution of the Random Model: Saddle-Point Asymptotics (`Theorem 4.1`)

This module proves the saddle-point asymptotic formulas for $\Phi_{\mathbb{X}}(\tau)$ and
$\Psi_{\mathbb{X}}(\tau)$ (`Theorem 4.1`, `Eq. (4.4)`) together with strict
positivity of $\Phi_{\mathbb{X}}(\tau)$ and $\Psi_{\mathbb{X}}(\tau)$ for all $\tau > 0$, for
Allysa Lumley, *Complex Moments and the distribution of Values of $L(1, \chi_D)$ over Function
Fields with Applications to Class Numbers* (`arXiv:1804.09847`, Section 4.1).

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Real

section SaddlePointAsymp

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma one_le_log_of_three_le {r : ℝ} (hr : 3 ≤ r) : 1 ≤ Real.log r := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (exp_one_le_three.trans hr)

private lemma rpow_one_sixth_bound_regime1 {r t b₂ : ℝ} (hr : 3 ≤ r) (hb₂ : 0 < b₂)
    (ht : r ^ ((3 : ℝ) / 5) < |t|) :
    Real.exp (-b₂ * t ^ 2 / (r * Real.log r)) ≤
      Real.exp (-(b₂ / 30) * r ^ ((1 : ℝ) / 6)) := by
  have hrpos : 0 < r := by linarith
  have hlog_pos : 0 < Real.log r := by linarith [one_le_log_of_three_le hr]
  have hlog_le : Real.log r ≤ 30 * r ^ ((1 : ℝ) / 30) := by
    have h := real_log_le_mul_rpow hrpos (by norm_num : (0 : ℝ) < 1 / 30)
    norm_num at h; exact h
  have ht2 : r ^ ((6 : ℝ) / 5) ≤ t ^ 2 := by
    have hpow : (r ^ ((3 : ℝ) / 5)) ^ (2 : ℕ) ≤ |t| ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hrpos.le _) ht.le 2
    rw [sq_abs, ← Real.rpow_natCast (r ^ ((3 : ℝ) / 5)) 2, ← Real.rpow_mul hrpos.le] at hpow
    norm_num at hpow; exact hpow
  have hden : r * Real.log r ≤ 30 * r ^ ((31 : ℝ) / 30) := by
    have h1 : r * Real.log r ≤ r * (30 * r ^ ((1 : ℝ) / 30)) :=
      mul_le_mul_of_nonneg_left hlog_le hrpos.le
    have h2 : r * (30 * r ^ ((1 : ℝ) / 30)) = 30 * (r ^ (1 : ℝ) * r ^ ((1 : ℝ) / 30)) := by
      rw [Real.rpow_one]; ring
    rw [h2, ← Real.rpow_add hrpos] at h1
    norm_num at h1; exact h1
  have hquot : (1 / 30 : ℝ) * r ^ ((1 : ℝ) / 6) ≤ t ^ 2 / (r * Real.log r) := by
    rw [le_div_iff₀ (mul_pos hrpos hlog_pos)]
    calc (1 / 30 : ℝ) * r ^ ((1 : ℝ) / 6) * (r * Real.log r)
        ≤ (1 / 30 : ℝ) * r ^ ((1 : ℝ) / 6) * (30 * r ^ ((31 : ℝ) / 30)) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
      _ = r ^ ((1 : ℝ) / 6) * r ^ ((31 : ℝ) / 30) := by ring
      _ = r ^ ((6 : ℝ) / 5) := by rw [← Real.rpow_add hrpos]; norm_num
      _ ≤ t ^ 2 := ht2
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hquot hb₂.le
  linarith [show -b₂ * t ^ 2 / (r * Real.log r) = -(b₂ * (t ^ 2 / (r * Real.log r))) by ring]

private lemma rpow_one_sixth_bound_regime2 {r t b₂ : ℝ} (hr : 3 ≤ r) (hb₂ : 0 < b₂)
    (ht : r ^ ((3 : ℝ) / 5) < |t|) :
    Real.exp (-b₂ * |t| / Real.log |t|) ≤
      Real.exp (-(b₂ / 30) * r ^ ((1 : ℝ) / 6)) := by
  have hrpos : 0 < r := by linarith
  have ht1 : 1 < |t| := lt_trans (Real.one_lt_rpow (by linarith) (by norm_num)) ht
  have htpos : 0 < |t| := by linarith
  have hlogt_pos : 0 < Real.log |t| := Real.log_pos ht1
  have hlogt_le : Real.log |t| ≤ 6 * |t| ^ ((1 : ℝ) / 6) := by
    have h := real_log_le_mul_rpow htpos (by norm_num : (0 : ℝ) < 1 / 6)
    have hinv : ((1 : ℝ) / 6)⁻¹ = 6 := by norm_num
    rwa [hinv] at h
  have hquot : (1 / 6 : ℝ) * r ^ ((1 : ℝ) / 6) ≤ |t| / Real.log |t| := by
    rw [le_div_iff₀ hlogt_pos]
    have hpow1 : r ^ ((1 : ℝ) / 6) ≤ r ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpow2 : r ^ ((1 : ℝ) / 2) ≤ |t| ^ ((5 : ℝ) / 6) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hrpos.le _) ht.le
        (by norm_num : (0 : ℝ) ≤ 5 / 6)
      rw [← Real.rpow_mul hrpos.le] at h; norm_num at h; exact h
    calc (1 / 6 : ℝ) * r ^ ((1 : ℝ) / 6) * Real.log |t|
        ≤ (1 / 6 : ℝ) * |t| ^ ((5 : ℝ) / 6) * (6 * |t| ^ ((1 : ℝ) / 6)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (by positivity))
            hlogt_le hlogt_pos.le (by positivity)
      _ = |t| ^ ((5 : ℝ) / 6) * |t| ^ ((1 : ℝ) / 6) := by ring
      _ = |t| := by rw [← Real.rpow_add htpos]; norm_num
  have hquot' : (1 / 30 : ℝ) * r ^ ((1 : ℝ) / 6) ≤ |t| / Real.log |t| :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hrpos.le _)) hquot
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_left hquot' hb₂.le
  linarith [show -b₂ * |t| / Real.log |t| = -(b₂ * (|t| / Real.log |t|)) by ring]

private lemma norm_saddle_weight_bounds {r t α : ℝ} (hr : 3 ≤ r) (ht : |t| ≤ r ^ ((3 : ℝ) / 5))
    (hα_lo : 1 ≤ α) (hα_hi : α ≤ Real.exp (r ^ 2)⁻¹) :
    let lam : ℝ := (r ^ 2)⁻¹
    let s : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
    let W : ℂ := Complex.exp (-((Real.log α : ℝ) : ℂ) * s) *
      ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s))
    ‖W - 1‖ ≤ 6 / r ∧ ‖W‖ ≤ 4 := by
  intro lam s W
  have hrpos : 0 < r := by linarith
  have hlam_pos : 0 < lam := by positivity
  have hs_ne : s ≠ 0 := fun h => hrpos.ne' (by simpa [s] using congrArg Complex.re h)
  have hlams_ne : (lam : ℂ) * s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_pos.ne') hs_ne
  have hs_le : ‖s‖ ≤ 2 * r := by
    have h1 : ‖s‖ ≤ ‖(r : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs] at h1
    have ht_le_r : r ^ ((3 : ℝ) / 5) ≤ r := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ r)
        (by norm_num : ((3 : ℝ) / 5) ≤ 1)
    linarith
  have hlams_le : ‖(lam : ℂ) * s‖ ≤ 2 / r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    calc lam * ‖s‖ ≤ (r ^ 2)⁻¹ * (2 * r) := mul_le_mul_of_nonneg_left hs_le hlam_pos.le
      _ = 2 / r := by field_simp [hrpos.ne']
  have hlams_le1 : ‖(lam : ℂ) * s‖ ≤ 1 := hlams_le.trans (by rw [div_le_one hrpos]; linarith)
  have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα_lo
  have hlogα_le : Real.log α ≤ lam := by
    have h := Real.log_le_log (by linarith) hα_hi
    rwa [Real.log_exp] at h
  have hαs_le : ‖-((Real.log α : ℝ) : ℂ) * s‖ ≤ 2 / r := by
    rw [neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogα_nn]
    calc Real.log α * ‖s‖ ≤ lam * (2 * r) :=
          mul_le_mul hlogα_le hs_le (norm_nonneg _) hlam_pos.le
      _ = 2 / r := by dsimp only [lam]; field_simp [hrpos.ne']
  have hαs_le1 : ‖-((Real.log α : ℝ) : ℂ) * s‖ ≤ 1 :=
    hαs_le.trans (by rw [div_le_one hrpos]; linarith)
  have hE_sub : ‖Complex.exp (-((Real.log α : ℝ) : ℂ) * s) - 1‖ ≤ 4 / r := by
    calc ‖Complex.exp (-((Real.log α : ℝ) : ℂ) * s) - 1‖
        ≤ 2 * ‖-((Real.log α : ℝ) : ℂ) * s‖ := Complex.norm_exp_sub_one_le hαs_le1
      _ ≤ 2 * (2 / r) := by linarith
      _ = 4 / r := by ring
  have hE_norm : ‖Complex.exp (-((Real.log α : ℝ) : ℂ) * s)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (-((Real.log α : ℝ) : ℂ) * s).re = -(Real.log α * r) := by simp [s]
    rw [hre]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hQ_sub : ‖(Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) - 1‖ ≤ 2 / r := by
    have hrew : (Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) - 1 =
        (Complex.exp ((lam : ℂ) * s) - 1 - (lam : ℂ) * s) / ((lam : ℂ) * s) :=
      div_sub_one hlams_ne
    rw [hrew, norm_div]
    calc ‖Complex.exp ((lam : ℂ) * s) - 1 - (lam : ℂ) * s‖ / ‖(lam : ℂ) * s‖
        ≤ ‖(lam : ℂ) * s‖ ^ 2 / ‖(lam : ℂ) * s‖ :=
          div_le_div_of_nonneg_right (Complex.norm_exp_sub_one_sub_id_le hlams_le1) (norm_nonneg _)
      _ = ‖(lam : ℂ) * s‖ := by field_simp [(norm_pos_iff.mpr hlams_ne).ne']
      _ ≤ 2 / r := hlams_le
  have hW_sub : ‖W - 1‖ ≤ 6 / r := by
    have hrew : W - 1 = Complex.exp (-((Real.log α : ℝ) : ℂ) * s) *
        ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) - 1) +
        (Complex.exp (-((Real.log α : ℝ) : ℂ) * s) - 1) := by dsimp only [W]; ring
    rw [hrew]
    calc ‖Complex.exp (-((Real.log α : ℝ) : ℂ) * s) *
            ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) - 1) +
            (Complex.exp (-((Real.log α : ℝ) : ℂ) * s) - 1)‖
        ≤ ‖Complex.exp (-((Real.log α : ℝ) : ℂ) * s)‖ *
            ‖(Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) - 1‖ +
            ‖Complex.exp (-((Real.log α : ℝ) : ℂ) * s) - 1‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ 1 * (2 / r) + 4 / r := add_le_add
          (mul_le_mul hE_norm hQ_sub (norm_nonneg _) zero_le_one) hE_sub
      _ = 6 / r := by ring
  refine ⟨hW_sub, ?_⟩
  calc ‖W‖ = ‖(W - 1) + 1‖ := by ring_nf
    _ ≤ ‖W - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 6 / r + 1 := by rw [norm_one]; linarith
    _ ≤ 4 := by
        have : 6 / r ≤ 2 := by rw [div_le_iff₀ hrpos]; linarith
        linarith

private lemma saddle_window_integrand_bound {r t A L1 L2 α CT Mr : ℝ} {Mval R : ℂ}
    (hr : 3 ≤ r) (hA : 0 < A) (hMr : 0 ≤ Mr) (hL1 : L1 = Real.log A)
    (ht : |t| ≤ r ^ ((3 : ℝ) / 5)) (hα_lo : 1 ≤ α) (hα_hi : α ≤ Real.exp (r ^ 2)⁻¹)
    (hR_le : ‖R‖ ≤ CT * (|t| ^ 3 / (r ^ 2 * Real.log r)))
    (hR1 : ‖R‖ ≤ 1)
    (hMval : Mval = (Mr : ℂ) * Complex.exp
      (Complex.I * (t : ℂ) * (L1 : ℂ) - ((t ^ 2 / 2 * L2 : ℝ) : ℂ) + R)) :
    let lam : ℝ := (r ^ 2)⁻¹
    let s : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
    let F : ℝ := (Mval * (((α * A : ℝ) : ℂ) ^ (-s)) *
      ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) / s).re
    let G : ℝ := (Mr * A ^ (-r) / r) * Real.exp (-(L2 / 2) * t ^ 2)
    |F - G| ≤ (Mr * A ^ (-r) / r) * Real.exp (-(L2 / 2) * t ^ 2) *
      (6 / r + t ^ 2 / r ^ 2 + 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r))) := by
  intro lam s F G
  have hrpos : 0 < r := by linarith
  have hαpos : 0 < α := by linarith
  have hαA : 0 < α * A := mul_pos hαpos hA
  set W : ℂ := Complex.exp (-((Real.log α : ℝ) : ℂ) * s) *
    ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s))
  obtain ⟨hW_sub, hW_norm⟩ := norm_saddle_weight_bounds hr ht hα_lo hα_hi
  set u : ℂ := ((t / r : ℝ) : ℂ) * Complex.I
  have hs_fac : s = (r : ℂ) * (1 + u) := by
    dsimp only [s, u]; push_cast; field_simp [hrpos.ne']
  have h1u_ge1 : (1 : ℝ) ≤ ‖(1 : ℂ) + u‖ := by
    have hre : ((1 : ℂ) + u).re = 1 := by simp [u]
    simpa [hre] using Complex.re_le_norm ((1 : ℂ) + u)
  have h1u_ne : (1 : ℂ) + u ≠ 0 := fun h => by
    have := h1u_ge1; rw [h, norm_zero] at this; linarith
  have hcpow : ((α * A : ℝ) : ℂ) ^ (-s) =
      ((A ^ (-r) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log A : ℂ)) *
        Complex.exp (-((Real.log α : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hαA.ne'),
      ← Complex.ofReal_log hαA.le, Real.log_mul hαpos.ne' hA.ne',
      Real.rpow_def_of_pos hA, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [s]; push_cast; ring
  set Cscale : ℝ := Mr * A ^ (-r) / r * Real.exp (-(L2 / 2) * t ^ 2)
  have hCscale_nn : 0 ≤ Cscale := by positivity
  have hphase : Mval * (((α * A : ℝ) : ℂ) ^ (-s)) *
      ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) / s =
      (Cscale : ℂ) * (Complex.exp R * W / (1 + u)) := by
    have hexp_cancel : Complex.exp (Complex.I * (t : ℂ) * (Real.log A : ℂ) -
          ((t ^ 2 / 2 * L2 : ℝ) : ℂ) + R) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log A : ℂ)) =
        ((Real.exp (-(L2 / 2) * t ^ 2) : ℝ) : ℂ) * Complex.exp R := by
      rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hCs : (Cscale : ℂ) = (Mr : ℂ) * ((A ^ (-r) : ℝ) : ℂ) / (r : ℂ) *
        ((Real.exp (-(L2 / 2) * t ^ 2) : ℝ) : ℂ) := by
      simp only [Cscale, Complex.ofReal_mul, Complex.ofReal_div]
    rw [hMval, hcpow, hL1, hCs]
    calc ((Mr : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log A : ℂ) -
            ((t ^ 2 / 2 * L2 : ℝ) : ℂ) + R)) *
          (((A ^ (-r) : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log A : ℂ)) *
            Complex.exp (-((Real.log α : ℝ) : ℂ) * s)) *
          ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) / s
        = (Mr : ℂ) * ((A ^ (-r) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t : ℂ) * (Real.log A : ℂ) -
                ((t ^ 2 / 2 * L2 : ℝ) : ℂ) + R) *
              Complex.exp (-Complex.I * (t : ℂ) * (Real.log A : ℂ))) * W / ((r : ℂ) * (1 + u)) := by
            conv_lhs => rhs; rw [hs_fac]
            dsimp only [W]; ring
      _ = (Mr : ℂ) * ((A ^ (-r) : ℝ) : ℂ) *
            (((Real.exp (-(L2 / 2) * t ^ 2) : ℝ) : ℂ) * Complex.exp R) * W /
            ((r : ℂ) * (1 + u)) := by rw [hexp_cancel]
      _ = (Mr : ℂ) * ((A ^ (-r) : ℝ) : ℂ) / (r : ℂ) * ((Real.exp (-(L2 / 2) * t ^ 2) : ℝ) : ℂ) *
            (Complex.exp R * W / (1 + u)) := by field_simp [hrC, h1u_ne]
  have hGre : G = ((Cscale : ℂ) * (1 - u)).re := by
    rw [Complex.mul_re]; simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.one_re, u, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      zero_mul, mul_one]; rfl
  have hFG : |F - G| ≤ Cscale * ‖Complex.exp R * W / (1 + u) - (1 - u)‖ := by
    dsimp only [F]
    rw [hphase, hGre, ← Complex.sub_re, ← mul_sub]
    calc |((Cscale : ℂ) * (Complex.exp R * W / (1 + u) - (1 - u))).re|
        ≤ ‖(Cscale : ℂ) * (Complex.exp R * W / (1 + u) - (1 - u))‖ := Complex.abs_re_le_norm _
      _ = Cscale * ‖Complex.exp R * W / (1 + u) - (1 - u)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCscale_nn]
  have hdecomp : Complex.exp R * W / (1 + u) - (1 - u) =
      (Complex.exp R - 1) * W / (1 + u) + (W - 1) / (1 + u) + (1 / (1 + u) - (1 - u)) := by
    ring
  have hterm3 : ‖1 / (1 + u) - (1 - u)‖ ≤ t ^ 2 / r ^ 2 := by
    have hrew : 1 / (1 + u) - (1 - u) = u ^ 2 / (1 + u) := by field_simp [h1u_ne]; ring
    rw [hrew, norm_div, norm_pow]
    have hu_norm : ‖u‖ = |t| / r := by
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_div,
        abs_of_pos hrpos]
    rw [hu_norm, div_pow, sq_abs]
    exact div_le_self (by positivity) h1u_ge1
  have hterm2 : ‖(W - 1) / (1 + u)‖ ≤ 6 / r := by
    rw [norm_div]; exact (div_le_self (norm_nonneg _) h1u_ge1).trans hW_sub
  have hterm1 : ‖(Complex.exp R - 1) * W / (1 + u)‖ ≤
      8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)) := by
    rw [norm_div, norm_mul]
    calc ‖Complex.exp R - 1‖ * ‖W‖ / ‖1 + u‖
        ≤ ‖Complex.exp R - 1‖ * ‖W‖ := div_le_self (by positivity) h1u_ge1
      _ ≤ (2 * ‖R‖) * 4 := mul_le_mul (Complex.norm_exp_sub_one_le hR1) hW_norm
            (norm_nonneg _) (by positivity)
      _ = 8 * ‖R‖ := by ring
      _ ≤ 8 * (CT * (|t| ^ 3 / (r ^ 2 * Real.log r))) := by linarith
      _ = 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)) := by ring
  have htot : ‖Complex.exp R * W / (1 + u) - (1 - u)‖ ≤
      6 / r + t ^ 2 / r ^ 2 + 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)) := by
    rw [hdecomp]
    calc ‖(Complex.exp R - 1) * W / (1 + u) + (W - 1) / (1 + u) + (1 / (1 + u) - (1 - u))‖
        ≤ ‖(Complex.exp R - 1) * W / (1 + u)‖ + ‖(W - 1) / (1 + u)‖ + ‖1 / (1 + u) - (1 - u)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)) + 6 / r + t ^ 2 / r ^ 2 := by linarith
      _ = 6 / r + t ^ 2 / r ^ 2 + 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)) := by ring
  exact hFG.trans (mul_le_mul_of_nonneg_left htot hCscale_nn)

private lemma saddle_piece1_bound {r a c1 CT C_M : ℝ}
    (hr : 3 ≤ r) (hc1 : 0 < c1) (hCT : 0 < CT) (hCM : 0 ≤ C_M)
    (ha_ge : c1 / (2 * r * Real.log r) ≤ a) {F G : ℝ → ℝ}
    (hFG_int : Integrable (fun t => F t - G t) volume) {S : Set ℝ} (hS : MeasurableSet S)
    (hpt : ∀ t ∈ Sᶜ, |F t - G t| ≤ C_M * Real.exp (-a * t ^ 2) *
      (6 / r + t ^ 2 / r ^ 2 + 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)))) :
    ∫ t in Sᶜ, |F t - G t| ≤
      C_M * Real.sqrt (Real.pi / a) * (6 + 4 * Real.sqrt 2 / c1 +
        40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1)) * Real.sqrt (Real.log r / r) := by
  have hrpos : 0 < r := by linarith
  have hlog_ge1 : 1 ≤ Real.log r := one_le_log_of_three_le hr
  have hlog_pos : 0 < Real.log r := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  set I_G : ℝ := Real.sqrt (Real.pi / a)
  have hIG_pos : 0 < I_G := Real.sqrt_pos.mpr (div_pos Real.pi_pos ha_pos)
  set errFn : ℝ → ℝ := fun t =>
    C_M * Real.exp (-a * t ^ 2) *
      (6 / r + t ^ 2 / r ^ 2 + 8 * CT * (|t| ^ 3 / (r ^ 2 * Real.log r)))
  have hga := integrable_exp_neg_mul_sq ha_pos
  have hga_sq := integrable_sq_mul_exp_neg_mul_sq ha_pos
  have hga_cube := integrable_abs_cube_mul_exp_neg_mul_sq ha_pos
  have herr_eq : errFn = fun t =>
      (C_M * (6 / r)) * Real.exp (-a * t ^ 2) +
      (C_M / r ^ 2) * (t ^ 2 * Real.exp (-a * t ^ 2)) +
      (C_M * (8 * CT / (r ^ 2 * Real.log r))) * (|t| ^ 3 * Real.exp (-a * t ^ 2)) := by
    ext t; dsimp only [errFn]; ring
  have herr_int : Integrable errFn volume := by
    rw [herr_eq]
    exact ((hga.const_mul _).add (hga_sq.const_mul _)).add (hga_cube.const_mul _)
  have h1 : ∫ t in Sᶜ, |F t - G t| ≤ ∫ t in Sᶜ, errFn t :=
    setIntegral_mono_on hFG_int.norm.integrableOn herr_int.integrableOn hS.compl hpt
  have h2 : ∫ t in Sᶜ, errFn t ≤ ∫ t : ℝ, errFn t :=
    setIntegral_le_integral herr_int (Filter.Eventually.of_forall fun t => by
      dsimp only [errFn]; positivity)
  have h3 : ∫ t : ℝ, errFn t ≤
      C_M * I_G * (6 / r + 2 * Real.sqrt 2 / (a * r ^ 2) +
        40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r * (a * Real.sqrt a))) := by
    rw [herr_eq]
    have hadd1 := integral_add
      (f := fun t : ℝ => C_M * (6 / r) * Real.exp (-a * t ^ 2) +
        C_M / r ^ 2 * (t ^ 2 * Real.exp (-a * t ^ 2)))
      (g := fun t : ℝ => C_M * (8 * CT / (r ^ 2 * Real.log r)) *
        (|t| ^ 3 * Real.exp (-a * t ^ 2)))
      ((hga.const_mul (C_M * (6 / r))).add (hga_sq.const_mul (C_M / r ^ 2)))
      (hga_cube.const_mul (C_M * (8 * CT / (r ^ 2 * Real.log r))))
    have hadd2 := integral_add
      (f := fun t : ℝ => C_M * (6 / r) * Real.exp (-a * t ^ 2))
      (g := fun t : ℝ => C_M / r ^ 2 * (t ^ 2 * Real.exp (-a * t ^ 2)))
      (hga.const_mul (C_M * (6 / r)))
      (hga_sq.const_mul (C_M / r ^ 2))
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_gaussian a]
    have hsub1 : (C_M / r ^ 2) * ∫ t : ℝ, t ^ 2 * Real.exp (-a * t ^ 2) ≤
        (C_M / r ^ 2) * ((2 * Real.sqrt 2 / a) * I_G) :=
      mul_le_mul_of_nonneg_left (gaussian_sq_moment_le ha_pos) (by positivity)
    have hsub2 : (C_M * (8 * CT / (r ^ 2 * Real.log r))) *
          ∫ t : ℝ, |t| ^ 3 * Real.exp (-a * t ^ 2) ≤
        (C_M * (8 * CT / (r ^ 2 * Real.log r))) *
          ((5 * Real.sqrt 2 / (a * Real.sqrt a)) * I_G) :=
      mul_le_mul_of_nonneg_left (gaussian_cube_moment_le ha_pos) (by positivity)
    have halg : C_M * (6 / r) * I_G + (C_M / r ^ 2) * ((2 * Real.sqrt 2 / a) * I_G) +
        (C_M * (8 * CT / (r ^ 2 * Real.log r))) *
          ((5 * Real.sqrt 2 / (a * Real.sqrt a)) * I_G) =
        C_M * I_G * (6 / r + 2 * Real.sqrt 2 / (a * r ^ 2) +
          40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r * (a * Real.sqrt a))) := by ring
    dsimp only [I_G] at halg hsub1 hsub2 ⊢
    linarith
  have hinv_r_le : 1 / r ≤ Real.sqrt (Real.log r / r) := by
    exact Real.le_sqrt_of_sq_le (by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hrpos]; nlinarith)
  have hlog_div_r_le_sqrt : Real.log r / r ≤ Real.sqrt (Real.log r / r) := by
    have hle1 : Real.log r / r ≤ 1 := by
      rw [div_le_one hrpos]; linarith [Real.log_le_sub_one_of_pos hrpos]
    exact Real.le_sqrt_of_sq_le (by nlinarith [div_nonneg hlog_pos.le hrpos.le])
  have hp1_t2 : 2 * Real.sqrt 2 / (a * r ^ 2) ≤
      (4 * Real.sqrt 2 / c1) * Real.sqrt (Real.log r / r) := by
    have ha_inv : (a * r ^ 2)⁻¹ ≤ (2 / c1) * (Real.log r / r) := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      calc ((2 / c1) * (Real.log r / r))⁻¹ = c1 / (2 * r * Real.log r) * r ^ 2 := by
            field_simp [hc1.ne', hrpos.ne', hlog_pos.ne']
        _ ≤ a * r ^ 2 := mul_le_mul_of_nonneg_right ha_ge (by positivity)
    calc 2 * Real.sqrt 2 / (a * r ^ 2) = 2 * Real.sqrt 2 * (a * r ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ 2 * Real.sqrt 2 * ((2 / c1) * (Real.log r / r)) :=
          mul_le_mul_of_nonneg_left ha_inv (by positivity)
      _ ≤ 2 * Real.sqrt 2 * ((2 / c1) * Real.sqrt (Real.log r / r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_div_r_le_sqrt (by positivity))
            (by positivity)
      _ = (4 * Real.sqrt 2 / c1) * Real.sqrt (Real.log r / r) := by ring
  have hp1_t3 : 40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r * (a * Real.sqrt a)) ≤
      (40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1)) * Real.sqrt (Real.log r / r) := by
    have ha_inv : a⁻¹ ≤ (2 / c1) * (r * Real.log r) := by
      rw [inv_le_comm₀ ha_pos (by positivity)]
      calc ((2 / c1) * (r * Real.log r))⁻¹ = c1 / (2 * r * Real.log r) := by
            field_simp [hc1.ne', hrpos.ne', hlog_pos.ne']
        _ ≤ a := ha_ge
    have hsqa_inv : (Real.sqrt a)⁻¹ ≤ Real.sqrt (2 / c1) * Real.sqrt (r * Real.log r) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt ha_inv
    have hprod : (a * Real.sqrt a)⁻¹ ≤
        (2 / c1) * Real.sqrt (2 / c1) * (r * Real.log r * Real.sqrt (r * Real.log r)) := by
      rw [mul_inv]
      calc a⁻¹ * (Real.sqrt a)⁻¹
          ≤ ((2 / c1) * (r * Real.log r)) * (Real.sqrt (2 / c1) * Real.sqrt (r * Real.log r)) :=
            mul_le_mul ha_inv hsqa_inv (by positivity) (by positivity)
        _ = (2 / c1) * Real.sqrt (2 / c1) * (r * Real.log r * Real.sqrt (r * Real.log r)) := by ring
    have hratio : r * Real.log r * Real.sqrt (r * Real.log r) / (r ^ 2 * Real.log r) =
        Real.sqrt (Real.log r / r) := by
      have hsq_r : Real.sqrt (r * Real.log r) / r = Real.sqrt (Real.log r / r) := by
        rw [Real.sqrt_mul hrpos.le, Real.sqrt_div hlog_pos.le]
        have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
        field_simp [hsr]; nlinarith [Real.mul_self_sqrt hrpos.le]
      rw [← hsq_r]; field_simp [hrpos.ne', hlog_pos.ne']
    calc 40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r * (a * Real.sqrt a))
        = (40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r)) * (a * Real.sqrt a)⁻¹ := by ring
      _ ≤ (40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r)) *
            ((2 / c1) * Real.sqrt (2 / c1) * (r * Real.log r * Real.sqrt (r * Real.log r))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1)) *
            (r * Real.log r * Real.sqrt (r * Real.log r) / (r ^ 2 * Real.log r)) := by ring
      _ = (40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1)) * Real.sqrt (Real.log r / r) := by
          rw [hratio]
  have hsum : 6 / r + 2 * Real.sqrt 2 / (a * r ^ 2) +
        40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r * (a * Real.sqrt a)) ≤
      (6 + 4 * Real.sqrt 2 / c1 +
        40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1)) * Real.sqrt (Real.log r / r) := by
    have h6 : 6 / r ≤ 6 * Real.sqrt (Real.log r / r) := by
      rw [show 6 / r = 6 * (1 / r) by ring]; linarith
    linarith
  exact ((h1.trans h2).trans h3).trans (by
    calc C_M * I_G * (6 / r + 2 * Real.sqrt 2 / (a * r ^ 2) +
            40 * Real.sqrt 2 * CT / (r ^ 2 * Real.log r * (a * Real.sqrt a)))
        ≤ C_M * I_G * ((6 + 4 * Real.sqrt 2 / c1 +
            40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1)) *
            Real.sqrt (Real.log r / r)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring)

private lemma saddle_piece3_bound {r a c1 C_M : ℝ}
    (hr : 3 ≤ r) (hc1 : 0 < c1) (hCM : 0 ≤ C_M)
    (ha_ge : c1 / (2 * r * Real.log r) ≤ a) :
    ∫ t in {t : ℝ | r ^ ((3 : ℝ) / 5) < |t|}, C_M * Real.exp (-a * t ^ 2) ≤
      C_M * Real.sqrt (Real.pi / a) * (6 * Real.sqrt 2 * (120 / c1) ^ 3) *
        Real.sqrt (Real.log r / r) := by
  have hrpos : 0 < r := by linarith
  have hlog_ge1 : 1 ≤ Real.log r := one_le_log_of_three_le hr
  have hlog_pos : 0 < Real.log r := by linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  set T : ℝ := r ^ ((3 : ℝ) / 5)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hrpos _
  set I_G : ℝ := Real.sqrt (Real.pi / a)
  have hIG_pos : 0 < I_G := Real.sqrt_pos.mpr (div_pos Real.pi_pos ha_pos)
  have hgt : ∫ t in {t : ℝ | T < |t|}, C_M * Real.exp (-a * t ^ 2) ≤
      C_M * (Real.sqrt 2 * Real.exp (-(a / 2) * T ^ 2) * I_G) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (gaussian_tail_le ha_pos hT_pos) hCM
  have hlog_le30 : Real.log r ≤ 30 * r ^ ((1 : ℝ) / 30) := by
    have h := real_log_le_mul_rpow hrpos (by norm_num : (0 : ℝ) < 1 / 30)
    norm_num at h; exact h
  have hexp_arg : (c1 / 120) * r ^ ((1 : ℝ) / 6) ≤ (a / 2) * T ^ 2 := by
    have hT2 : T ^ 2 = r ^ ((6 : ℝ) / 5) := by
      dsimp only [T]; rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; norm_num
    rw [hT2]
    have ha2 : c1 / (4 * r * Real.log r) ≤ a / 2 := by
      have : c1 / (4 * r * Real.log r) = c1 / (2 * r * Real.log r) / 2 := by ring
      linarith
    have hden : 4 * r * Real.log r ≤ 120 * r ^ ((31 : ℝ) / 30) := by
      have h1 : 4 * r * Real.log r ≤ 4 * r * (30 * r ^ ((1 : ℝ) / 30)) :=
        mul_le_mul_of_nonneg_left hlog_le30 (by positivity)
      have h2 : 4 * r * (30 * r ^ ((1 : ℝ) / 30)) =
          120 * (r ^ (1 : ℝ) * r ^ ((1 : ℝ) / 30)) := by rw [Real.rpow_one]; ring
      rw [h2, ← Real.rpow_add hrpos] at h1; norm_num at h1; exact h1
    have hsum_exp : r ^ ((1 : ℝ) / 6) * r ^ ((31 : ℝ) / 30) = r ^ ((6 : ℝ) / 5) := by
      rw [← Real.rpow_add hrpos]; norm_num
    have hstep1 : (c1 / 120) * r ^ ((1 : ℝ) / 6) =
        c1 / (120 * r ^ ((31 : ℝ) / 30)) * r ^ ((6 : ℝ) / 5) := by
      have hpos : 0 < 120 * r ^ ((31 : ℝ) / 30) := by positivity
      calc (c1 / 120) * r ^ ((1 : ℝ) / 6)
          = (c1 * (r ^ ((1 : ℝ) / 6) * r ^ ((31 : ℝ) / 30))) / (120 * r ^ ((31 : ℝ) / 30)) := by
            field_simp [hpos.ne']
        _ = c1 * r ^ ((6 : ℝ) / 5) / (120 * r ^ ((31 : ℝ) / 30)) := by rw [hsum_exp]
        _ = c1 / (120 * r ^ ((31 : ℝ) / 30)) * r ^ ((6 : ℝ) / 5) := by ring
    rw [hstep1]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hc1.le (by positivity) hden) (by positivity)).trans
      (mul_le_mul_of_nonneg_right ha2 (by positivity))
  have hexp_bd : Real.exp (-(a / 2) * T ^ 2) ≤
      6 * (120 / c1) ^ 3 * Real.sqrt (Real.log r / r) := by
    have h1 : Real.exp (-(a / 2) * T ^ 2) ≤ Real.exp (-((c1 / 120) * r ^ ((1 : ℝ) / 6))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 := exp_neg_mul_pow_le (by positivity : 0 ≤ (c1 / 120) * r ^ ((1 : ℝ) / 6)) 3
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf3, mul_pow, ← Real.rpow_natCast (r ^ ((1 : ℝ) / 6)) 3, ← Real.rpow_mul hrpos.le] at h2
    norm_num at h2
    have h3 : Real.exp (-((c1 / 120) * r ^ ((1 : ℝ) / 6))) ≤
        6 * (120 / c1) ^ 3 / r ^ ((1 : ℝ) / 2) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hrpos _)]
      have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (120 / c1) ^ 3 by positivity)
      have hcancel : (120 / c1) ^ 3 * ((c1 / 120) ^ 3 * r ^ ((1 : ℝ) / 2) *
          Real.exp (-(c1 / 120 * r ^ ((1 : ℝ) / 6)))) =
          r ^ ((1 : ℝ) / 2) * Real.exp (-(c1 / 120 * r ^ ((1 : ℝ) / 6))) := by
        field_simp [hc1.ne']
      linarith
    have h4 : 1 / r ^ ((1 : ℝ) / 2) ≤ Real.sqrt (Real.log r / r) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hlog_pos.le]
      exact div_le_div_of_nonneg_right
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1) (Real.sqrt_nonneg r)
    calc Real.exp (-(a / 2) * T ^ 2)
        ≤ 6 * (120 / c1) ^ 3 / r ^ ((1 : ℝ) / 2) := h1.trans h3
      _ = 6 * (120 / c1) ^ 3 * (1 / r ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ 6 * (120 / c1) ^ 3 * Real.sqrt (Real.log r / r) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  calc ∫ t in {t : ℝ | T < |t|}, C_M * Real.exp (-a * t ^ 2)
      ≤ C_M * (Real.sqrt 2 * Real.exp (-(a / 2) * T ^ 2) * I_G) := hgt
    _ ≤ C_M * (Real.sqrt 2 * (6 * (120 / c1) ^ 3 * Real.sqrt (Real.log r / r)) * I_G) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bd (by positivity))
            hIG_pos.le) hCM
    _ = C_M * I_G * (6 * Real.sqrt 2 * (120 / c1) ^ 3) * Real.sqrt (Real.log r / r) := by ring

private lemma saddle_piece2_bound {r A a c2 b₃ Mr : ℝ}
    (hr : 3 ≤ r) (hA : 0 < A) (ha_pos : 0 < a) (hc2 : 0 < c2) (hb₃ : 0 < b₃) (hMr : 0 ≤ Mr)
    (ha_le : a ≤ c2 / (r * Real.log r)) {F : ℝ → ℝ} (hF_int : Integrable F volume)
    (hpt : ∀ t ∈ {t : ℝ | r ^ ((3 : ℝ) / 5) < |t|},
      |F t| ≤ (Mr * A ^ (-r) * Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * (4 * r ^ 2)) * (t ^ 2)⁻¹) :
    ∫ t in {t : ℝ | r ^ ((3 : ℝ) / 5) < |t|}, |F t| ≤
      (Mr * A ^ (-r) / r) * Real.sqrt (Real.pi / a) *
        (8 * Real.sqrt c2 * ((Nat.factorial 21 : ℝ) / b₃ ^ 21)) *
        Real.sqrt (Real.log r / r) := by
  have hrpos : 0 < r := by linarith
  have hlog_ge1 : 1 ≤ Real.log r := one_le_log_of_three_le hr
  have hlog_pos : 0 < Real.log r := by linarith
  set T : ℝ := r ^ ((3 : ℝ) / 5)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hrpos _
  have hT_ge1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by norm_num)
  set C_M : ℝ := Mr * A ^ (-r) / r
  have hCM_nn : 0 ≤ C_M := by positivity
  set I_G : ℝ := Real.sqrt (Real.pi / a)
  have hS_meas : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hint_tail : ∫ t in {t : ℝ | T < |t|}, |F t| ≤
      Mr * A ^ (-r) * Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * (8 * r ^ 2 * T⁻¹) := by
    have h1 := setIntegral_mono_on hF_int.norm.integrableOn
      ((integrableOn_inv_sq_abs_gt hT_pos).const_mul _) hS_meas hpt
    rw [integral_const_mul, setIntegral_inv_sq_abs_gt hT_pos] at h1
    simp only [Real.norm_eq_abs] at h1
    linarith
  have hIG_ge : 1 / Real.sqrt c2 * Real.sqrt r ≤ I_G := by
    have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h1 : r / c2 ≤ Real.pi / a := by
      calc r / c2 ≤ (1 * (r * Real.log r)) / c2 := by
            refine div_le_div_of_nonneg_right ?_ hc2.le; nlinarith
        _ = 1 / (c2 / (r * Real.log r)) := by field_simp [hc2.ne', hrpos.ne', hlog_pos.ne']
        _ ≤ Real.pi / a := div_le_div₀ (by positivity) hpi_ge1 ha_pos ha_le
    calc 1 / Real.sqrt c2 * Real.sqrt r = Real.sqrt (r / c2) := by
          rw [Real.sqrt_div hrpos.le]; ring
      _ ≤ Real.sqrt (Real.pi / a) := Real.sqrt_le_sqrt h1
  have hMrA_le : Mr * A ^ (-r) * (8 * r ^ 2 * T⁻¹) ≤
      C_M * I_G * (8 * Real.sqrt c2 * r ^ (3 : ℝ)) := by
    have hcomp : r * (8 * r ^ 2 * T⁻¹) ≤ I_G * (8 * Real.sqrt c2 * r ^ (3 : ℝ)) := by
      have hsqrtc2_pos : 0 < Real.sqrt c2 := Real.sqrt_pos.mpr hc2
      have hTinv : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hT_ge1
      have hsr_ge1 : 1 ≤ Real.sqrt r := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      have h1 : 8 * r ^ 3 * T⁻¹ ≤ 8 * r ^ 3 * Real.sqrt r := by
        have : T⁻¹ ≤ Real.sqrt r := hTinv.trans hsr_ge1
        nlinarith [pow_nonneg hrpos.le 3]
      have h2 : 8 * r ^ 3 * Real.sqrt r =
          (1 / Real.sqrt c2 * Real.sqrt r) * (8 * Real.sqrt c2 * r ^ (3 : ℝ)) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hsqrtc2_pos.ne']
      calc r * (8 * r ^ 2 * T⁻¹) = 8 * r ^ 3 * T⁻¹ := by ring
        _ ≤ 8 * r ^ 3 * Real.sqrt r := h1
        _ = (1 / Real.sqrt c2 * Real.sqrt r) * (8 * Real.sqrt c2 * r ^ (3 : ℝ)) := h2
        _ ≤ I_G * (8 * Real.sqrt c2 * r ^ (3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hIG_ge (by positivity)
    calc Mr * A ^ (-r) * (8 * r ^ 2 * T⁻¹)
        = C_M * (r * (8 * r ^ 2 * T⁻¹)) := by dsimp only [C_M]; field_simp [hrpos.ne']
      _ ≤ C_M * (I_G * (8 * Real.sqrt c2 * r ^ (3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hcomp hCM_nn
      _ = C_M * I_G * (8 * Real.sqrt c2 * r ^ (3 : ℝ)) := by ring
  have hexp21 : Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * r ^ (3 : ℝ) ≤
      ((Nat.factorial 21 : ℝ) / b₃ ^ 21) * Real.sqrt (Real.log r / r) := by
    have h21 := exp_neg_mul_pow_le (by positivity : 0 ≤ b₃ * r ^ ((1 : ℝ) / 6)) 21
    rw [mul_pow, ← Real.rpow_natCast (r ^ ((1 : ℝ) / 6)) 21, ← Real.rpow_mul hrpos.le] at h21
    norm_num at h21
    have hsplit21 : r ^ ((7 : ℝ) / 2) = r ^ (3 : ℝ) * r ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hrpos]; norm_num
    rw [hsplit21] at h21
    have h1 : Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * r ^ (3 : ℝ) ≤
        ((Nat.factorial 21 : ℝ) / b₃ ^ 21) * (1 / r ^ ((1 : ℝ) / 2)) := by
      rw [mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hrpos _),
        le_div_iff₀ (pow_pos hb₃ 21),
        show -b₃ * r ^ ((1 : ℝ) / 6) = -(b₃ * r ^ ((1 : ℝ) / 6)) by ring]
      have hrew : Real.exp (-(b₃ * r ^ ((1 : ℝ) / 6))) * r ^ (3 : ℝ) *
          r ^ ((1 : ℝ) / 2) * b₃ ^ 21 =
          b₃ ^ 21 * (r ^ (3 : ℝ) * r ^ ((1 : ℝ) / 2)) *
            Real.exp (-(b₃ * r ^ ((1 : ℝ) / 6))) := by ring
      have hfact21 : (Nat.factorial 21 : ℝ) = 51090942171709440000 := by
        norm_num [Nat.factorial]
      linarith
    have h2 : 1 / r ^ ((1 : ℝ) / 2) ≤ Real.sqrt (Real.log r / r) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hlog_pos.le]
      exact div_le_div_of_nonneg_right
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlog_ge1) (Real.sqrt_nonneg r)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc ∫ t in {t : ℝ | T < |t|}, |F t|
      ≤ Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * (Mr * A ^ (-r) * (8 * r ^ 2 * T⁻¹)) := by linarith
    _ ≤ Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * (C_M * I_G * (8 * Real.sqrt c2 * r ^ (3 : ℝ))) :=
        mul_le_mul_of_nonneg_left hMrA_le (Real.exp_pos _).le
    _ = C_M * I_G * (8 * Real.sqrt c2) *
          (Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * r ^ (3 : ℝ)) := by ring
    _ ≤ C_M * I_G * (8 * Real.sqrt c2) *
          (((Nat.factorial 21 : ℝ) / b₃ ^ 21) * Real.sqrt (Real.log r / r)) :=
        mul_le_mul_of_nonneg_left hexp21 (by positivity)
    _ = C_M * I_G * (8 * Real.sqrt c2 * ((Nat.factorial 21 : ℝ) / b₃ ^ 21)) *
          Real.sqrt (Real.log r / r) := by ring

private lemma saddle_smoothPerron_eval {Fq : Type*} [Field Fq]
    {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {r A L1 L2 c1 c2 CT b₃ α : ℝ}
    (hr : 3 ≤ r) (hA : 0 < A) (hc1 : 0 < c1) (hc2 : c1 ≤ c2) (hCT : 0 < CT) (hb₃ : 0 < b₃)
    (hY_int : Integrable (fun ω => Y ω ^ r) (randSpaceMeasure Fq))
    (hL1 : L1 = Real.log A)
    (hL2_lo : c1 / (r * Real.log r) ≤ L2) (hL2_hi : L2 ≤ c2 / (r * Real.log r))
    (hR_le_one : CT * r ^ (-(1 : ℝ) / 5) / Real.log r ≤ 1)
    (hTaylor : ∀ t : ℝ, |t| ≤ r ^ ((3 : ℝ) / 5) →
      ∃ R : ℂ, ‖R‖ ≤ CT * (|t| ^ 3 / (r ^ 2 * Real.log r)) ∧
        ∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq) =
          ((∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (L1 : ℂ) -
              ((t ^ 2 / 2 * L2 : ℝ) : ℂ) + R))
    (hTail : ∀ t : ℝ, r ^ ((3 : ℝ) / 5) < |t| →
      ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        (∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)) * Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)))
    (hα_lo : 1 ≤ α) (hα_hi : α ≤ Real.exp (r ^ 2)⁻¹) :
    let lam : ℝ := (r ^ 2)⁻¹
    let Mr : ℝ := ∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)
    let M : ℝ := Mr * A ^ (-r) / (r * Real.sqrt (2 * Real.pi * L2))
    let K : ℝ := 6 + 4 * Real.sqrt 2 / c1 +
      40 * Real.sqrt 2 * CT * (2 / c1) * Real.sqrt (2 / c1) +
      6 * Real.sqrt 2 * (120 / c1) ^ 3 +
      8 * Real.sqrt c2 * ((Nat.factorial 21 : ℝ) / b₃ ^ 21)
    |((1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((α * A : ℝ) : ℂ) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I))) ^ (1 : ℕ) /
          ((r : ℂ) + (t : ℂ) * Complex.I)).re) - M| ≤
      K * Real.sqrt (Real.log r / r) * M := by
  intro lam Mr M K
  have hrpos : 0 < r := by linarith
  have hlog_pos : 0 < Real.log r := by linarith [one_le_log_of_three_le hr]
  have hαpos : 0 < α := by linarith
  have hαA : 0 < α * A := mul_pos hαpos hA
  have hlam_pos : 0 < lam := by positivity
  have hL2_pos : 0 < L2 := lt_of_lt_of_le (by positivity) hL2_lo
  have hMr_nn : 0 ≤ Mr := integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le r
  set a : ℝ := L2 / 2
  have ha_pos : 0 < a := by positivity
  have ha_ge : c1 / (2 * r * Real.log r) ≤ a := by
    dsimp only [a]; linarith [show c1 / (2 * r * Real.log r) = c1 / (r * Real.log r) / 2 by ring]
  have ha_le : a ≤ c2 / (r * Real.log r) := by dsimp only [a]; linarith
  set T : ℝ := r ^ ((3 : ℝ) / 5)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hrpos _
  set C_M : ℝ := Mr * A ^ (-r) / r
  have hCM_nn : 0 ≤ C_M := by positivity
  set I_G : ℝ := Real.sqrt (Real.pi / a)
  have hM_eq : M = (1 / (2 * Real.pi)) * (C_M * I_G) := by
    dsimp only [M, C_M, I_G, a]
    rw [show Real.pi / (L2 / 2) = 2 * Real.pi / L2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsqL2_ne : Real.sqrt L2 ≠ 0 := (Real.sqrt_pos.mpr hL2_pos).ne'
    field_simp [hrpos.ne', h2pi_ne, hsq2pi_ne, hsqL2_ne]; nlinarith [hsq]
  set F : ℝ → ℝ := fun t =>
    ((∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
      (((α * A : ℝ) : ℂ) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))) *
      ((Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) - 1) /
        ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I))) ^ (1 : ℕ) /
      ((r : ℂ) + (t : ℂ) * Complex.I)).re
  set G : ℝ → ℝ := fun t => C_M * Real.exp (-a * t ^ 2)
  have hF_int : Integrable F volume :=
    integrable_smoothPerron_moment_re hY_meas hY_pos hrpos hlam_pos le_rfl hαA hY_int
  have hG_int : Integrable G volume := (integrable_exp_neg_mul_sq ha_pos).const_mul C_M
  have hG_eval : ∫ t : ℝ, G t = C_M * I_G := by
    dsimp only [G, I_G]; rw [integral_const_mul, integral_gaussian a]
  set S : Set ℝ := {t : ℝ | T < |t|}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hSc_eq : Sᶜ = {t : ℝ | |t| ≤ T} := by ext t; simp [S]
  have hsplit : (∫ t : ℝ, F t) - C_M * I_G =
      (∫ t in Sᶜ, (F t - G t)) + (∫ t in S, F t) - (∫ t in S, G t) := by
    rw [← hG_eval, ← integral_add_compl hS_meas hF_int, ← integral_add_compl hS_meas hG_int,
      integral_sub hF_int.integrableOn hG_int.integrableOn]
    ring
  have hpiece1 := saddle_piece1_bound hr hc1 hCT hCM_nn ha_ge (hF_int.sub hG_int) hS_meas
    (fun t ht => by
      have ht' : |t| ≤ T := by rwa [hSc_eq] at ht
      obtain ⟨R, hR_bd, hMval⟩ := hTaylor t ht'
      have hR1 : ‖R‖ ≤ 1 := by
        refine hR_bd.trans (le_trans ?_ hR_le_one)
        have ht3 : |t| ^ 3 ≤ r ^ ((9 : ℝ) / 5) := by
          have h := pow_le_pow_left₀ (abs_nonneg t) ht' 3
          rw [← Real.rpow_natCast T 3, ← Real.rpow_mul hrpos.le] at h; norm_num at h; exact h
        calc CT * (|t| ^ 3 / (r ^ 2 * Real.log r))
            ≤ CT * (r ^ ((9 : ℝ) / 5) / (r ^ 2 * Real.log r)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht3 (by positivity)) hCT.le
          _ = CT * r ^ (-(1 : ℝ) / 5) / Real.log r := by
              have hpow : r ^ ((9 : ℝ) / 5) / r ^ 2 = r ^ (-(1 : ℝ) / 5) := by
                rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hrpos]; norm_num
              rw [div_mul_eq_div_div, hpow, mul_div_assoc]
      simpa only [F, G, C_M, a, pow_one] using
        saddle_window_integrand_bound hr hA hMr_nn hL1 ht' hα_lo hα_hi hR_bd hR1 hMval)
  have hpiece3 := saddle_piece3_bound hr hc1 hCM_nn ha_ge
  have hpiece2 := saddle_piece2_bound hr hA ha_pos (lt_of_lt_of_le hc1 hc2) hb₃ hMr_nn ha_le hF_int
    (fun t ht => by
      have ht_gt : T < |t| := ht
      have ht_pos : 0 < |t| := lt_trans hT_pos ht_gt
      set s : ℂ := (r : ℂ) + (t : ℂ) * Complex.I
      have hs_ge_t : |t| ≤ ‖s‖ := by
        have him : s.im = t := by simp [s]
        simpa [him] using Complex.abs_im_le_norm s
      have hαA_norm : ‖((α * A : ℝ) : ℂ) ^ (-s)‖ ≤ A ^ (-r) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hαA]
        have hre_neg : (-s).re = -r := by simp [s]
        rw [hre_neg, Real.mul_rpow hαpos.le hA.le]
        have hα_neg : α ^ (-r) ≤ 1 := by
          rw [Real.rpow_neg hαpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hαpos r)]
          exact Real.one_le_rpow hα_lo hrpos.le
        simpa using mul_le_mul_of_nonneg_right hα_neg (Real.rpow_nonneg hA.le (-r))
      have hexp_lam_le : ‖Complex.exp ((lam : ℂ) * s) - 1‖ ≤ 4 := by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp, norm_one]
        have hre : ((lam : ℂ) * s).re = r⁻¹ := by
          simp only [lam, s, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
          field_simp [hrpos.ne']
        rw [hre]
        have h1 : Real.exp r⁻¹ ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by rw [inv_le_one₀ hrpos]; linarith)
        linarith [exp_one_le_three]
      have hker_le : ‖(Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) / s‖ ≤
          4 * r ^ 2 * (t ^ 2)⁻¹ := by
        rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
        have ht2_pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
        have hden : lam * t ^ 2 ≤ lam * ‖s‖ * ‖s‖ := by
          have hsq : t ^ 2 ≤ ‖s‖ * ‖s‖ := by
            rw [← sq_abs t, sq]; exact mul_le_mul hs_ge_t hs_ge_t ht_pos.le (norm_nonneg _)
          calc lam * t ^ 2 ≤ lam * (‖s‖ * ‖s‖) := mul_le_mul_of_nonneg_left hsq hlam_pos.le
            _ = lam * ‖s‖ * ‖s‖ := by ring
        calc ‖Complex.exp ((lam : ℂ) * s) - 1‖ / (lam * ‖s‖) / ‖s‖
            = ‖Complex.exp ((lam : ℂ) * s) - 1‖ / (lam * ‖s‖ * ‖s‖) := by rw [div_div]
          _ ≤ 4 / (lam * t ^ 2) := div_le_div₀ (by positivity) hexp_lam_le (by positivity) hden
          _ = 4 * r ^ 2 * (t ^ 2)⁻¹ := by dsimp only [lam]; field_simp [hrpos.ne', ht2_pos.ne']
      calc |F t| ≤ ‖(∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)) *
              (((α * A : ℝ) : ℂ) ^ (-s)) *
              ((Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s)) / s‖ := by
            simpa only [F, pow_one] using Complex.abs_re_le_norm _
        _ = ‖∫ ω, (Y ω : ℂ) ^ s ∂(randSpaceMeasure Fq)‖ *
              ‖((α * A : ℝ) : ℂ) ^ (-s)‖ *
              ‖(Complex.exp ((lam : ℂ) * s) - 1) / ((lam : ℂ) * s) / s‖ := by
            rw [mul_div_assoc, norm_mul, norm_mul]
        _ ≤ (Mr * Real.exp (-b₃ * r ^ ((1 : ℝ) / 6))) * A ^ (-r) *
              (4 * r ^ 2 * (t ^ 2)⁻¹) :=
            mul_le_mul (mul_le_mul (hTail t ht_gt) hαA_norm (norm_nonneg _) (by positivity))
              hker_le (norm_nonneg _) (by positivity)
        _ = (Mr * A ^ (-r) * Real.exp (-b₃ * r ^ ((1 : ℝ) / 6)) * (4 * r ^ 2)) * (t ^ 2)⁻¹ := by
            ring)
  have hcomb : |(∫ t : ℝ, F t) - C_M * I_G| ≤ C_M * I_G * K * Real.sqrt (Real.log r / r) := by
    rw [hsplit]
    have hA1 : |∫ t in Sᶜ, (F t - G t)| ≤ ∫ t in Sᶜ, |F t - G t| :=
      abs_integral_le_integral_abs
    have hA2 : |∫ t in S, F t| ≤ ∫ t in S, |F t| := abs_integral_le_integral_abs
    have hA3 : |∫ t in S, G t| = ∫ t in S, G t :=
      abs_of_nonneg (setIntegral_nonneg hS_meas fun t _ => by dsimp only [G]; positivity)
    have htri : |(∫ t in Sᶜ, (F t - G t)) + (∫ t in S, F t) - (∫ t in S, G t)| ≤
        |∫ t in Sᶜ, (F t - G t)| + |∫ t in S, F t| + |∫ t in S, G t| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [K, S, G, C_M, I_G] at hpiece1 hpiece2 hpiece3 hA1 hA2 hA3 htri ⊢
    linarith
  have hFeq : (∫ t : ℝ,
      ((∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
        (((α * A : ℝ) : ℂ) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))) *
        ((Complex.exp ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I)) - 1) /
          ((lam : ℂ) * ((r : ℂ) + (t : ℂ) * Complex.I))) ^ (1 : ℕ) /
        ((r : ℂ) + (t : ℂ) * Complex.I)).re) = ∫ t : ℝ, F t := rfl
  rw [hFeq, hM_eq, ← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (2 * Real.pi) by positivity)]
  calc (1 / (2 * Real.pi)) * |(∫ t : ℝ, F t) - C_M * I_G|
      ≤ (1 / (2 * Real.pi)) * (C_M * I_G * K * Real.sqrt (Real.log r / r)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = K * Real.sqrt (Real.log r / r) * ((1 / (2 * Real.pi)) * (C_M * I_G)) := by ring

private lemma tailProb_saddle_asymp {Fq : Type*} [Field Fq] [Finite Fq]
    {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    {kfun L1 L2 : ℝ → ℝ}
    (hk_eq : ∀ τ : ℝ, L1 (kfun τ) = Real.log τ + Real.eulerMascheroniConstant)
    (hk_top : Tendsto kfun atTop atTop)
    (hY_int : ∀ r : ℝ, Integrable (fun ω => Y ω ^ r) (randSpaceMeasure Fq))
    (hL2_asymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      c₁ / (|y| * Real.log |y|) ≤ L2 y ∧ L2 y ≤ c₂ / (|y| * Real.log |y|))
    (hTaylor : ∃ r₀ C : ℝ, 3 ≤ r₀ ∧ 0 < C ∧ ∀ {r t : ℝ}, r₀ ≤ r → |t| ≤ r ^ ((3 : ℝ) / 5) →
      ∃ R : ℂ, ‖R‖ ≤ C * (|t| ^ 3 / (r ^ 2 * Real.log r)) ∧
        ∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq) =
          ((∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (L1 r : ℂ) -
              ((t ^ 2 / 2 * L2 r : ℝ) : ℂ) + R))
    (hDecay : ∃ c_q r₀ b₂ : ℝ, (Nat.card Fq : ℝ) ≤ c_q ∧ 0 < r₀ ∧ 0 < b₂ ∧
      ∀ {r : ℝ} (t : ℝ), r₀ ≤ r →
        (|t| ≤ r / c_q →
          ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * t ^ 2 / (r * Real.log r))) ∧
        (r / c_q < |t| →
          ‖∫ ω, (Y ω : ℂ) ^ ((r : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
            (∫ ω, Y ω ^ r ∂(randSpaceMeasure Fq)) *
              Real.exp (-b₂ * |t| / Real.log |t|))) :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      let κ := kfun τ
      let M := (∫ ω, Y ω ^ κ ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ) /
        (κ * Real.sqrt (2 * Real.pi * L2 κ))
      |(randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω} - M| ≤
        C * Real.sqrt (logQ Fq κ / κ) * M := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hL2⟩ := hL2_asymp
  obtain ⟨rT, CT, hrT, hCT, hTay⟩ := hTaylor
  obtain ⟨c_q, rD, b₂, _, hrD, hb₂, hDec⟩ := hDecay
  set b₃ : ℝ := b₂ / 30
  have hb₃ : 0 < b₃ := by positivity
  set r₁ : ℝ := max (max rT rD) (max 3 (CT ^ 5))
  obtain ⟨τ₁, hτ₁⟩ := Filter.eventually_atTop.mp (hk_top.eventually (Filter.eventually_ge_atTop r₁))
  set τ₀ : ℝ := max 2 τ₁
  have hq_ge2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  have hlogq_pos : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  set K : ℝ := 6 + 4 * Real.sqrt 2 / c₁ +
    40 * Real.sqrt 2 * CT * (2 / c₁) * Real.sqrt (2 / c₁) +
    6 * Real.sqrt 2 * (120 / c₁) ^ 3 +
    8 * Real.sqrt c₂ * ((Nat.factorial 21 : ℝ) / b₃ ^ 21)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨τ₀, K * Real.sqrt (Real.log (Nat.card Fq : ℝ)),
    lt_of_lt_of_le (by norm_num) (le_max_left 2 τ₁), by positivity, fun {τ} hτ => ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) ((le_max_left 2 τ₁).trans hτ)
  have hκ_ge : r₁ ≤ kfun τ := hτ₁ τ ((le_max_right 2 τ₁).trans hτ)
  set κ := kfun τ
  have hκ3 : 3 ≤ κ := (le_max_left 3 (CT ^ 5)).trans ((le_max_right _ _).trans hκ_ge)
  have hκ_pos : 0 < κ := by linarith
  have hκT : rT ≤ κ := (le_max_left rT rD).trans ((le_max_left _ _).trans hκ_ge)
  have hκD : rD ≤ κ := (le_max_right rT rD).trans ((le_max_left _ _).trans hκ_ge)
  have hκCT : CT ^ 5 ≤ κ := (le_max_right 3 (CT ^ 5)).trans ((le_max_right _ _).trans hκ_ge)
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ := mul_pos (Real.exp_pos _) hτ_pos
  have hL1_eq : L1 κ = Real.log (Real.exp Real.eulerMascheroniConstant * τ) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hτ_pos.ne', Real.log_exp, hk_eq τ]; ring
  have hL2_κ := hL2 κ (by rwa [abs_of_pos hκ_pos])
  rw [abs_of_pos hκ_pos] at hL2_κ
  have hR1 : CT * κ ^ (-(1 : ℝ) / 5) / Real.log κ ≤ 1 := by
    have hlog_ge1 : 1 ≤ Real.log κ := one_le_log_of_three_le hκ3
    have hCT_le : CT ≤ κ ^ ((1 : ℝ) / 5) := by
      have h := Real.rpow_le_rpow (by positivity) hκCT (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast CT 5, ← Real.rpow_mul hCT.le] at h; norm_num at h; exact h
    have hprod : CT * κ ^ (-(1 : ℝ) / 5) ≤ 1 := by
      rw [show -(1 : ℝ) / 5 = -((1 : ℝ) / 5) by ring, Real.rpow_neg hκ_pos.le,
        ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hκ_pos _)]
      exact hCT_le
    exact (div_le_self (by positivity) hlog_ge1).trans hprod
  have hTail : ∀ t : ℝ, κ ^ ((3 : ℝ) / 5) < |t| →
      ‖∫ ω, (Y ω : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)‖ ≤
        (∫ ω, Y ω ^ κ ∂(randSpaceMeasure Fq)) * Real.exp (-b₃ * κ ^ ((1 : ℝ) / 6)) := by
    intro t ht
    have hMr_nn : 0 ≤ ∫ ω, Y ω ^ κ ∂(randSpaceMeasure Fq) :=
      integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le κ
    rcases le_or_gt |t| (κ / c_q) with hle | hgt
    · exact ((hDec t hκD).1 hle).trans
        (mul_le_mul_of_nonneg_left (rpow_one_sixth_bound_regime1 hκ3 hb₂ ht) hMr_nn)
    · exact ((hDec t hκD).2 hgt).trans
        (mul_le_mul_of_nonneg_left (rpow_one_sixth_bound_regime2 hκ3 hb₂ ht) hMr_nn)
  set lam : ℝ := (κ ^ 2)⁻¹
  have hlam_pos : 0 < lam := by positivity
  have hEval_hi := saddle_smoothPerron_eval hY_meas hY_pos hκ3 hA hc₁ hc₂ hCT hb₃ (hY_int κ)
    hL1_eq hL2_κ.1 hL2_κ.2 hR1 (fun t ht => hTay hκT ht) hTail le_rfl
    (Real.one_le_exp hlam_pos.le)
  have hEval_lo := saddle_smoothPerron_eval hY_meas hY_pos hκ3 hA hc₁ hc₂ hCT hb₃ (hY_int κ)
    hL1_eq hL2_κ.1 hL2_κ.2 hR1 (fun t ht => hTay hκT ht) hTail
    (Real.one_le_exp hlam_pos.le) le_rfl
  have hP_le : (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω} ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((1 * (Real.exp Real.eulerMascheroniConstant * τ) : ℝ) : ℂ) ^
            (-((κ : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((κ : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((κ : ℂ) + (t : ℂ) * Complex.I))) ^ (1 : ℕ) /
          ((κ : ℂ) + (t : ℂ) * Complex.I)).re := by
    simpa only [one_mul] using
      tailProb_le_smoothPerron_integral hY_meas hY_pos hκ_pos hlam_pos le_rfl hA (hY_int κ)
  have hP_ge : (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((κ : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((Real.exp lam * (Real.exp Real.eulerMascheroniConstant * τ) : ℝ) : ℂ) ^
            (-((κ : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((κ : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((κ : ℂ) + (t : ℂ) * Complex.I))) ^ (1 : ℕ) /
          ((κ : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (randSpaceMeasure Fq).real {ω | Real.exp Real.eulerMascheroniConstant * τ < Y ω} := by
    have h := smoothPerron_integral_le_tailProb hY_meas hY_pos hκ_pos hlam_pos le_rfl
      (mul_pos (Real.exp_pos lam) hA) (hY_int κ)
    refine h.trans_eq ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_one, mul_one]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hlog_eq : Real.sqrt (Real.log κ / κ) =
      Real.sqrt (Real.log (Nat.card Fq : ℝ)) * Real.sqrt (logQ Fq κ / κ) := by
    rw [← Real.sqrt_mul hlogq_pos.le, logQ_def]
    congr 1; field_simp [hlogq_pos.ne']
  dsimp only [lam] at hEval_hi hEval_lo hP_le hP_ge ⊢
  rw [hlog_eq] at hEval_hi hEval_lo
  have hKeq : (6 + 4 * Real.sqrt 2 / c₁ +
        40 * Real.sqrt 2 * CT * (2 / c₁) * Real.sqrt (2 / c₁) +
        6 * Real.sqrt 2 * (120 / c₁) ^ 3 +
        8 * Real.sqrt c₂ * ((Nat.factorial 21 : ℝ) / b₃ ^ 21)) *
      (Real.sqrt (Real.log (Nat.card Fq : ℝ)) * Real.sqrt (logQ Fq κ / κ)) =
      K * Real.sqrt (Real.log (Nat.card Fq : ℝ)) * Real.sqrt (logQ Fq κ / κ) := by
    dsimp only [K]; ring
  rw [hKeq] at hEval_hi hEval_lo
  rw [abs_le] at hEval_hi hEval_lo ⊢
  exact ⟨hEval_lo.1.trans (sub_le_sub_right hP_ge _),
    (sub_le_sub_right hP_le _).trans hEval_hi.2⟩

private lemma mul_sqrt_logQ_div_le_half {Fq : Type*} [Field Fq] [Finite Fq]
    {C κ : ℝ} (hC : 0 < C)
    (hκ : max 4 ((8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2) ≤ κ) :
    C * Real.sqrt (logQ Fq κ / κ) ≤ 1 / 2 := by
  have hq_ge2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  have hlogq_pos : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  have hκ4 : 4 ≤ κ := (le_max_left 4 _).trans hκ
  have hκ_pos : 0 < κ := by linarith
  have hlog_le : Real.log κ ≤ 2 * κ ^ ((1 : ℝ) / 2) := by
    have h := real_log_le_mul_rpow hκ_pos (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num at h; exact h
  have hlogQ_div : logQ Fq κ / κ ≤ 2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ) := by
    rw [logQ_def, div_div, mul_comm (Real.log (Nat.card Fq : ℝ)) κ]
    calc Real.log κ / (κ * Real.log (Nat.card Fq : ℝ))
        ≤ (2 * κ ^ ((1 : ℝ) / 2)) / (κ * Real.log (Nat.card Fq : ℝ)) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ) := by
          rw [← Real.sqrt_eq_rpow]
          have hsr : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ_pos).ne'
          field_simp [hsr, hlogq_pos.ne']; nlinarith [Real.mul_self_sqrt hκ_pos.le]
  have hκ_sq : 8 * C ^ 2 / Real.log (Nat.card Fq : ℝ) ≤ Real.sqrt κ :=
    Real.le_sqrt_of_sq_le ((le_max_right 4 _).trans hκ)
  have hsq_le : C ^ 2 * (logQ Fq κ / κ) ≤ (1 / 2 : ℝ) ^ 2 := by
    calc C ^ 2 * (logQ Fq κ / κ)
        ≤ C ^ 2 * (2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ)) :=
          mul_le_mul_of_nonneg_left hlogQ_div (by positivity)
      _ ≤ C ^ 2 * (2 / (Real.log (Nat.card Fq : ℝ) *
            (8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hκ_sq hlogq_pos.le)) (by positivity)
      _ = (1 / 2 : ℝ) ^ 2 := by field_simp [hC.ne', hlogq_pos.ne']; norm_num
  have hlogQ_nn : 0 ≤ logQ Fq κ / κ := by
    rw [logQ_def]; exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlogq_pos.le)
      hκ_pos.le
  nlinarith [Real.sq_sqrt hlogQ_nn, Real.sqrt_nonneg (logQ Fq κ / κ)]

end SaddlePointAsymp

/-- `Theorem 4.1`, upper-tail asymptotic `Eq. (4.4)`:
for large `τ` and `κ = kappa Fq τ`,
`\Phi_X(τ) = E[L(1, X)^κ] (e^γ τ)^{-κ} / (κ √(2π L''(κ))) · (1 + O(√(log_q κ / κ)))`. -/
theorem distnsig1X_PhiX (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      let κ := kappa Fq τ
      let M := (∫ ω, L1Model (Fq := Fq) ω ^ κ ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ) /
        (κ * Real.sqrt (2 * Real.pi * curlyLRealDeriv2 Fq κ))
      |PhiX Fq τ - M| ≤ C * Real.sqrt (logQ Fq κ / κ) * M := by
  obtain ⟨τ₀, C, hτ₀, hC, hmain⟩ := tailProb_saddle_asymp (Fq := Fq)
    measurable_L1Model L1Model_pos (curlyLRealDeriv1_kappa Fq) tendsto_kappa_atTop
    integrable_L1Model_rpow (curlyLRealDeriv2_asymp Fq) (moment_saddle_taylor Fq)
    (norm_moment_div_real_decay Fq)
  refine ⟨τ₀, C, hτ₀, hC, fun {τ} hτ => ?_⟩
  rw [PhiX_def]
  exact hmain hτ

/-- `Theorem 4.1`, lower-tail asymptotic analogue for `PsiX Fq τ`
with saddle-point parameter `kappaPsi Fq τ`. -/
theorem distnsig1X_PsiX (Fq : Type*) [Field Fq] [Finite Fq] :
    ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      let κ := kappaPsi Fq τ
      let M := (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ κ ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ) /
        (κ * Real.sqrt (2 * Real.pi * curlyLPsiRealDeriv2 Fq κ))
      |PsiX Fq τ - M| ≤ C * Real.sqrt (logQ Fq κ / κ) * M := by
  obtain ⟨τ₀, C, hτ₀, hC, hmain⟩ := tailProb_saddle_asymp (Fq := Fq)
    (Y := fun ω => zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω)
    (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω))
    (curlyLPsiRealDeriv1_kappaPsi Fq) tendsto_kappaPsi_atTop
    integrable_zetaPolyAtTwo_div_L1Model_rpow (curlyLPsiRealDeriv2_asymp Fq)
    (momentPsi_saddle_taylor Fq) (norm_momentPsi_div_real_decay Fq)
  refine ⟨τ₀, C, hτ₀, hC, fun {τ} hτ => ?_⟩
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ :=
    mul_pos (Real.exp_pos _) (by linarith)
  have hset : {ω : RandOmega Fq | L1Model ω < zetaPolyAtTwo Fq /
        (Real.exp Real.eulerMascheroniConstant * τ)} =
      {ω : RandOmega Fq | Real.exp Real.eulerMascheroniConstant * τ <
        zetaPolyAtTwo Fq / L1Model ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hA, lt_div_iff₀ (L1Model_pos ω)]
    rw [mul_comm]
  rw [PsiX_def, hset]
  exact hmain hτ

/-- Strict positivity of `PhiX Fq τ` for all `τ > 0`. -/
theorem PhiX_pos (Fq : Type*) [Field Fq] [Finite Fq] {τ : ℝ} (hτ : 0 < τ) :
    0 < PhiX Fq τ := by
  obtain ⟨τ₀, C, _, hC, hasymp⟩ := distnsig1X_PhiX Fq
  set r_big : ℝ := max 4 ((8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2)
  obtain ⟨τ₁, hτ₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_kappa_atTop (Fq := Fq)).eventually (Filter.eventually_ge_atTop r_big))
  set τ_big : ℝ := max (max τ τ₀) τ₁
  have hτ_le : τ ≤ τ_big := (le_max_left τ τ₀).trans (le_max_left _ τ₁)
  have hτ₀_le : τ₀ ≤ τ_big := (le_max_right τ τ₀).trans (le_max_left _ τ₁)
  have hκ_ge : r_big ≤ kappa Fq τ_big := hτ₁ τ_big (le_max_right _ τ₁)
  set κ := kappa Fq τ_big
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) ((le_max_left 4 _).trans hκ_ge)
  have hM_pos : 0 < (∫ ω, L1Model (Fq := Fq) ω ^ κ ∂(randSpaceMeasure Fq)) *
      (Real.exp Real.eulerMascheroniConstant * τ_big) ^ (-κ) /
      (κ * Real.sqrt (2 * Real.pi * curlyLRealDeriv2 Fq κ)) := by
    rw [← exp_curlyLReal_eq_integral_real]
    have hL2_pos : 0 < curlyLRealDeriv2 Fq κ := curlyLRealDeriv2_pos κ
    have hτb_pos : 0 < τ_big := lt_of_lt_of_le hτ hτ_le
    positivity
  have herr_le : C * Real.sqrt (logQ Fq κ / κ) ≤ 1 / 2 := mul_sqrt_logQ_div_le_half hC hκ_ge
  have hpos_big : 0 < PhiX Fq τ_big := by
    have h := (abs_le.mp (hasymp hτ₀_le)).1; nlinarith
  exact lt_of_lt_of_le hpos_big (PhiX_antitone hτ_le)

/-- Strict positivity of `PsiX Fq τ` for all `τ > 0`. -/
theorem PsiX_pos (Fq : Type*) [Field Fq] [Finite Fq] {τ : ℝ} (hτ : 0 < τ) :
    0 < PsiX Fq τ := by
  obtain ⟨τ₀, C, _, hC, hasymp⟩ := distnsig1X_PsiX Fq
  set r_big : ℝ := max 4 ((8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2)
  obtain ⟨τ₁, hτ₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_kappaPsi_atTop (Fq := Fq)).eventually (Filter.eventually_ge_atTop r_big))
  set τ_big : ℝ := max (max τ τ₀) τ₁
  have hτ_le : τ ≤ τ_big := (le_max_left τ τ₀).trans (le_max_left _ τ₁)
  have hτ₀_le : τ₀ ≤ τ_big := (le_max_right τ τ₀).trans (le_max_left _ τ₁)
  have hκ_ge : r_big ≤ kappaPsi Fq τ_big := hτ₁ τ_big (le_max_right _ τ₁)
  set κ := kappaPsi Fq τ_big
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) ((le_max_left 4 _).trans hκ_ge)
  have hM_pos : 0 < (∫ ω, (zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω) ^ κ ∂(randSpaceMeasure Fq)) *
      (Real.exp Real.eulerMascheroniConstant * τ_big) ^ (-κ) /
      (κ * Real.sqrt (2 * Real.pi * curlyLPsiRealDeriv2 Fq κ)) := by
    rw [← exp_curlyLPsiReal_eq_integral_real]
    have hL2_pos : 0 < curlyLPsiRealDeriv2 Fq κ := curlyLPsiRealDeriv2_pos κ
    have hτb_pos : 0 < τ_big := lt_of_lt_of_le hτ hτ_le
    positivity
  have herr_le : C * Real.sqrt (logQ Fq κ / κ) ≤ 1 / 2 := mul_sqrt_logQ_div_le_half hC hκ_ge
  have hpos_big : 0 < PsiX Fq τ_big := by
    have h := (abs_le.mp (hasymp hτ₀_le)).1; nlinarith
  exact lt_of_lt_of_le hpos_big
    (PsiX_antitoneOn (Set.mem_Ioi.mpr hτ) (Set.mem_Ioi.mpr (lt_of_lt_of_le hτ hτ_le)) hτ_le)

end Papers.arxiv_1804_09847
