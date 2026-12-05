module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Stenger, "Indefinite Integration
   Operators Identities and their Approximations", arXiv:1809.05607v2,
   https://arxiv.org/abs/1809.05607. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.NumericalAnalysis.Collocation.LegendreIndefiniteIntegration

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Collocation Applications: Optimal Control via Bessel-Kernel Fourier Transforms

This module formalizes Subsection 4.3(iii) (Equations (4.8)–(4.15)) of Frank Stenger, *Indefinite
Integration Operators Identities and their Approximations* (`arXiv:1809.05607v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1809_05607.integral_Ioi_cexp_neg_mul_besselJ_zero`,
  `Papers.arxiv_1809_05607.integral_Ioi_cexp_neg_alpha_add_I_mul_besselJ_zero`: exact half-line
  Laplace/Fourier transform $\int_0^\infty e^{-s t} J_0(t)\,dt = (1 + s^2)^{-1/2}$ on
  $\{\mathrm{Re}\,s > 0\}$.
- `Papers.arxiv_1809_05607.counterexample_eq_4_12_extra_factor`: explicit counterexample at
  $\alpha = 2, y = 0$ disproving the extraneous $(\alpha + i y)^{-1}$ factor printed in Eq. (4.12).
- `Papers.arxiv_1809_05607.analyticCalc_besselKernel_eq`: matrix operational identity
  $\left(1 + (\alpha + i(-i C_{\mathbb{C}}^{-1}))^2\right)^{-1/2} = C_{\mathbb{C}}\,Q^{-1/2}$
  (Eq. 4.13).
- `Papers.arxiv_1809_05607.optimalControl_bessel_colloc`,
  `Papers.arxiv_1809_05607.optimalControl_bessel_recover_eq`,
  `Papers.arxiv_1809_05607.counterexample_eq_4_14_control_inversion`,
  `Papers.arxiv_1809_05607.optimalControl_bessel_diagonalizable`: invertibility of $I + \alpha
  C_{\mathbb{C}}$ and $Q = (1 + \alpha^2) C_{\mathbb{C}}^2 + 2\alpha C_{\mathbb{C}} + I$,
  operational response $u = C_{\mathbb{C}}\,Q^{-1/2} g_v$, exact recovered control
  $g_v = Q^{1/2} C_{\mathbb{C}}^{-1} u$, and complex-eigenvector diagonalization $X^{-1} Q^{1/2} X
  = \mathrm{diag}(d_j)$ (Eqs. 4.13–4.15).

## Source correspondence

- Subsection 4.3(iii), Equations (4.8)–(4.15): `integral_Ioi_cexp_neg_mul_besselJ_zero` through
  `optimalControl_bessel_diagonalizable`.

## Formalization notes

1. **Extraneous $(\alpha + i y)^{-1}$ factor in Equation (4.12) (`arXiv:1809.05607v2`, line 1108)**:
   $\int_0^\infty e^{-(\alpha + i y) t} J_0(t)\,dt = (1 + (\alpha + i y)^2)^{-1/2}$ without the
   leading factor $(\alpha + i y)^{-1}$ (`integral_Ioi_cexp_neg_mul_besselJ_zero`,
   `counterexample_eq_4_12_extra_factor`).
2. **Omitted $C^{-1}$ and inverted exponent in Equation (4.14) (`arXiv:1809.05607v2`, line 1137)**:
   Inverting $\mathbf{p} = C Q^{-1/2} \mathbf{g}$ yields $\mathbf{g} = Q^{1/2} C^{-1} \mathbf{p}$
   rather than $Q^{-1/2} \mathbf{p}$ (`optimalControl_bessel_recover_eq`,
   `counterexample_eq_4_14_control_inversion`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix PaperLib Polynomial Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1809_05607

/-! ### Optimal Control via Fourier Transforms — Bessel Kernel (§4.3(iii), Eqs. 4.8–4.15) -/

section OptimalControlBessel

private lemma isUnit_one_add_of_hasPositiveRealSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Collocation.HasPositiveRealSpectrum A) :
    let AC := A.map Complex.ofReal
    IsUnit (1 + AC) ∧ IsUnit (1 + AC⁻¹) := by
  intro AC
  have hdetA : IsUnit AC.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Collocation.isUnit_of_hasPositiveRealSpectrum hA).1
  have h1A : IsUnit (1 + AC) := by
    refine (spectrum.zero_notMem_iff (R := ℂ) (a := 1 + AC)).mp fun h0 ↦ ?_
    have hmem : (-1 : ℂ) ∈ spectrum ℂ AC := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at h0
      obtain ⟨v, hv, hv0⟩ := h0
      refine ⟨v, hv, ?_⟩
      rw [Matrix.add_mulVec, Matrix.one_mulVec, zero_smul] at hv0
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right hv0
    have hre := hA (-1) hmem
    norm_num at hre
  have h1Ainv : IsUnit (1 + AC⁻¹) := by
    have hmul : 1 + AC⁻¹ = AC⁻¹ * (1 + AC) := by
      rw [mul_add, mul_one, Matrix.nonsing_inv_mul _ hdetA, add_comm]
    rw [hmul]
    have hinv_det : IsUnit (AC⁻¹).det := by
      rw [Matrix.det_nonsing_inv]
      exact hdetA.ringInverse
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul]
      exact hinv_det.mul ((Matrix.isUnit_iff_isUnit_det _).mp h1A))
  exact ⟨h1A, h1Ainv⟩

private lemma one_add_sq_mem_slitPlane {s : ℂ} (hs : 0 < s.re) :
    1 + s ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : s.im = 0
  · left
    have hre : (1 + s ^ 2).re = 1 + (s.re ^ 2 - s.im ^ 2) := by
      simp [sq, Complex.mul_re]
    rw [hre, him]
    nlinarith [sq_nonneg s.re]
  · right
    have him2 : (1 + s ^ 2).im = 2 * s.re * s.im := by
      simp [sq, Complex.mul_im]; ring
    rw [him2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') him

private lemma one_add_sq_cpow_neg_half_analyticAt {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z : ℂ ↦ (1 + z ^ 2) ^ (-(1 / 2 : ℂ))) s :=
  (analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const
    (one_add_sq_mem_slitPlane hs)

private lemma integrableOn_cexp_neg_mul_pow_Ioi (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ k) (Ioi 0) volume := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := s)
    (by linarith) zero_lt_one hs
  refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  simp [Real.rpow_one, Real.rpow_natCast, mul_comm]

private lemma integral_Ioi_cexp_neg_mul_pow_even (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (2 * k) =
      ((2 * k).factorial : ℝ) / s ^ (2 * k + 1) := by
  have hpow : ∀ m : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ m =
      (m.factorial : ℝ) / s ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
      simp [div_eq_mul_inv]
    | succ m ih =>
      have hint_m : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ m) (Ioi 0) :=
        integrableOn_cexp_neg_mul_pow_Ioi m hs
      have hint_succ : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ (m + 1)) (Ioi 0) :=
        integrableOn_cexp_neg_mul_pow_Ioi (m + 1) hs
      have hu_deriv : ∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun u : ℝ ↦ -(s⁻¹) * Real.exp (-s * u) * u ^ (m + 1))
            (Real.exp (-s * t) * t ^ (m + 1) -
              ((m + 1 : ℝ) / s) * (Real.exp (-s * t) * t ^ m)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ -(s⁻¹) * Real.exp (-s * u)) (Real.exp (-s * t)) t := by
          have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * t)) t := by
            simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
          refine (hexp.const_mul (-(s⁻¹))).congr_deriv ?_
          field_simp [hs.ne']
        have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
          simpa using hasDerivAt_pow (m + 1) t
        refine (h1.mul h2).congr_deriv ?_
        field_simp [hs.ne']
        ring
      have hint_diff : IntegrableOn (fun t : ℝ ↦
          Real.exp (-s * t) * t ^ (m + 1) -
            ((m + 1 : ℝ) / s) * (Real.exp (-s * t) * t ^ m)) (Ioi 0) :=
        hint_succ.sub (hint_m.const_mul _)
      have htend : Tendsto (fun t : ℝ ↦ -(s⁻¹) * Real.exp (-s * t) * t ^ (m + 1))
          atTop (𝓝 0) := by
        have ht0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
          (tendsto_id.const_mul_atTop hs)).const_mul (-(s⁻¹ ^ (m + 2)))
        rw [mul_zero] at ht0
        refine ht0.congr' (.of_forall fun t ↦ ?_)
        dsimp only [Function.comp_apply]
        have hpow : (s * t) ^ (m + 1) = s ^ (m + 1) * t ^ (m + 1) := mul_pow _ _ _
        have hne : s ≠ 0 := hs.ne'
        rw [show id t = t from rfl, hpow, show -(s * t) = -s * t by ring,
          show m + 2 = 1 + (m + 1) by ring, pow_add, pow_one, inv_pow]
        field_simp [hne]
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hu_deriv hint_diff htend
      have hsub : ∫ t in Ioi (0 : ℝ),
          (Real.exp (-s * t) * t ^ (m + 1) - ((m + 1 : ℝ) / s) * (Real.exp (-s * t) * t ^ m)) =
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ (m + 1)) -
            ((m + 1 : ℝ) / s) * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * t ^ m := by
        rw [integral_sub hint_succ (hint_m.const_mul _), integral_const_mul]
      rw [hsub, ih] at hftc
      simp only [zero_pow (Nat.succ_ne_zero m), mul_zero, zero_sub, neg_zero] at hftc
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hpow_ne : s ^ (m + 1) ≠ 0 := pow_ne_zero _ hs.ne'
      linear_combination hftc
  exact hpow (2 * k)

private lemma choose_half_sub_one_eq (k : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + k - 1) k =
      ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2) := by
  have hk_fac : (k.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (k.factorial : ℝ) * Ring.choose ((1 / 2 : ℝ) + k - 1) k =
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := by
    rw [← Ring.multichoose_eq (1 / 2 : ℝ) k]
    have := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) k
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at this
    exact this
  have h2 : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) =
      Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (1 / 2 : ℝ) := by
    have h := Real.Gamma_add_nat_div_Gamma_eq (n := k) (1 / 2 : ℝ) (fun m hm ↦ by linarith)
    rw [add_comm (1 / 2 : ℝ) k] at h
    exact h.symm
  rw [h2, Real.Gamma_nat_add_half_eq_factorial k, Real.Gamma_one_half_eq] at h1
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hk_fac, hsqrt, h4] at h1 ⊢
  linarith

private lemma integral_Ioi_exp_neg_mul_besselJ_zero_ofReal {s : ℝ} (hs : 1 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.besselJ 0 t = (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    Real.exp (-s * t) * (((-1 : ℝ) ^ k / (4 ^ k * (k.factorial : ℝ) ^ 2)) * t ^ (2 * k))
  let bound : ℕ → ℝ → ℝ := fun k t ↦
    (1 / (4 ^ k * (k.factorial : ℝ) ^ 2)) * (Real.exp (-s * t) * t ^ (2 * k))
  let r : ℝ := s⁻¹ ^ 2
  have hs0 : 0 < s := by linarith
  have hr_lt : |r| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _), sq_lt_one_iff₀ (inv_nonneg.mpr hs0.le)]
    exact inv_lt_one_of_one_lt₀ hs
  have hbin_pos_raw := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum_sub
    (y := r) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs]
      exact hr_lt)
  have hbin_pos : HasSum (fun k : ℕ ↦ Ring.choose ((1 / 2 : ℝ) + k - 1) k * r ^ k)
      (1 / (1 - r) ^ (1 / 2 : ℝ)) := by
    refine hbin_pos_raw.congr_fun fun k ↦ ?_
    simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
  have hbin_neg_raw := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum_sub
    (y := -r) (by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs, abs_neg]
      exact hr_lt)
  have hbin_neg : HasSum (fun k : ℕ ↦ Ring.choose ((1 / 2 : ℝ) + k - 1) k * (-r) ^ k)
      (1 / (1 - (-r)) ^ (1 / 2 : ℝ)) := by
    refine hbin_neg_raw.congr_fun fun k ↦ ?_
    simp [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm]
  have hbound_int : ∀ k : ℕ, Integrable (bound k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    (integrableOn_cexp_neg_mul_pow_Ioi (2 * k) hs0).const_mul _
  have hbound_norm : Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖bound k t‖ := by
    have heq : (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖bound k t‖) =
        fun k : ℕ ↦ s⁻¹ * (Ring.choose ((1 / 2 : ℝ) + k - 1) k * r ^ k) := by
      ext k
      have hpos_b : ∀ t ∈ Ioi (0 : ℝ), ‖bound k t‖ = bound k t := fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg]
        dsimp [bound]
        have ht0 : 0 < t := ht
        positivity
      rw [setIntegral_congr_fun measurableSet_Ioi hpos_b]
      dsimp [bound]
      rw [integral_const_mul, integral_Ioi_cexp_neg_mul_pow_even k hs0, choose_half_sub_one_eq]
      dsimp [r]
      rw [pow_add, pow_one, inv_pow, pow_mul, inv_pow]
      have hden : s ^ (2 * k) * s ≠ 0 := by positivity
      have hden2 : 4 ^ k * (k.factorial : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [hden, hden2]
    rw [heq]
    exact hbin_pos.summable.mul_left s⁻¹
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hF_le : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖F k t‖ ≤ bound k t := by
    intro k
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    change |F k t| ≤ bound k t
    dsimp [F, bound]
    rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_pow, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < 4 ^ k * _),
      abs_of_pos ht0]
    ring_nf; rfl
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasSum (fun k ↦ F k t) (Real.exp (-s * t) * Real.besselJ 0 t) := by
    filter_upwards with t
    have hbj := (Real.hasSum_besselJ_natCast 0 t).mul_left (Real.exp (-s * t))
    refine (by simpa using hbj : HasSum _ (Real.exp (-s * t) * Real.besselJ 0 t)).congr_fun
      fun k ↦ ?_
    dsimp [F]
    rw [div_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num, neg_mul]
    ring
  have hdom : HasSum (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), F k t)
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.besselJ 0 t) := by
    have hsum_F := MeasureTheory.hasSum_integral_of_summable_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ))) (fun k ↦ (hbound_int k).mono' (hF_meas k) (hF_le k))
      (by
        refine hbound_norm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          fun k ↦ ?_
        refine integral_mono_ae (Integrable.norm ((hbound_int k).mono' (hF_meas k) (hF_le k)))
          (hbound_int k).norm (hF_le k |>.mono fun t ht ↦ ?_)
        have ht_nn : 0 ≤ bound k t := le_trans (norm_nonneg _) ht
        simpa [Real.norm_eq_abs, abs_of_nonneg ht_nn] using ht)
    have hrhs : (∫ t in Ioi (0 : ℝ), ∑' i, F i t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * Real.besselJ 0 t := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hF_lim] with t ht_lim ht_mem
      exact (ht_lim ht_mem).tsum_eq
    rw [hrhs] at hsum_F
    exact hsum_F
  have hsum_val :
      HasSum (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), F k t) ((1 + s ^ 2) ^ (-(1 / 2 : ℝ))) := by
    have hlim : s⁻¹ * (1 / (1 - (-r)) ^ (1 / 2 : ℝ)) = (1 + s ^ 2) ^ (-(1 / 2 : ℝ)) := by
      have h1r : 1 - (-r) = (1 + s ^ 2) / s ^ 2 := by
        dsimp [r]; field_simp [hs0.ne']; ring
      have hpos1 : 0 < 1 + s ^ 2 := by positivity
      have hpos2 : 0 < s ^ 2 := by positivity
      rw [h1r, Real.div_rpow hpos1.le hpos2.le, Real.rpow_neg hpos1.le, one_div, inv_div]
      have hsq : (s ^ 2) ^ (1 / 2 : ℝ) = s := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs0.le]
      rw [hsq]
      field_simp [hs0.ne']
    rw [← hlim]
    refine (hbin_neg.mul_left s⁻¹).congr_fun fun k ↦ ?_
    dsimp [F]
    rw [show (fun t : ℝ ↦ Real.exp (-s * t) * ((-1) ^ k / (4 ^ k * (k.factorial : ℝ) ^ 2) *
        t ^ (2 * k))) = fun t : ℝ ↦
        ((-1) ^ k / (4 ^ k * (k.factorial : ℝ) ^ 2)) * (Real.exp (-s * t) * t ^ (2 * k))
      from funext fun t ↦ by ring,
      integral_const_mul, integral_Ioi_cexp_neg_mul_pow_even k hs0, choose_half_sub_one_eq]
    dsimp [r]
    rw [neg_pow, pow_add, pow_one, pow_mul, inv_pow,
      show (-1 : ℝ) ^ k * 1 ^ k = (-1 : ℝ) ^ k by rw [one_pow, mul_one]]
    have hden : (s ^ 2) ^ k * s ≠ 0 := by positivity
    have hden2 : 4 ^ k * (k.factorial : ℝ) ^ 2 ≠ 0 := by positivity
    have hneg_pow : (-((s ^ 2)⁻¹)) ^ k = (-1 : ℝ) ^ k * ((s ^ 2) ^ k)⁻¹ := by
      rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
    rw [hneg_pow]
    field_simp [hden, hden2]
  exact hdom.unique hsum_val

/-- **Exact half-line Laplace/Fourier transform of $J_0(t)$**: for every $s \in \mathbb{C}$ with
$\mathrm{Re}\,s > 0$,
$$\int_0^\infty e^{-s t}\,J_0(t)\,dt = (1 + s^2)^{-1/2}.$$ -/
theorem integral_Ioi_cexp_neg_mul_besselJ_zero {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (Real.besselJ 0 t : ℂ) =
      (1 + s ^ 2) ^ (-(1 / 2 : ℂ)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_convex : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]; exact hy
    · have hx_re : 0 < x.re := hx
      have hy_re : 0 < y.re := hy
      have h1 : 0 < a * x.re := mul_pos ha_pos hx_re
      have h2 : 0 ≤ b * y.re := mul_nonneg hb hy_re.le
      linarith
  have hU_conn : IsPreconnected U := hU_convex.isPreconnected
  let L : ℂ → ℂ := fun z ↦ ∫ t in Ici (0 : ℝ), (Real.besselJ 0 t : ℂ) * Complex.exp (-z * t)
  let R : ℂ → ℂ := fun z ↦ (1 + z ^ 2) ^ (-(1 / 2 : ℂ))
  have hL_diff : DifferentiableOn ℂ L U := by
    refine TauCeti.differentiableOn_integral_mul_cexp_neg_mul (M := 1) fun t _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa using Real.abs_besselJ_int_le_one 0 t
  have hL_an : AnalyticOnNhd ℂ L U := hL_diff.analyticOnNhd hU_open
  have hR_an : AnalyticOnNhd ℂ R U := fun z hz ↦ one_add_sq_cpow_neg_half_analyticAt hz
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), L z = R z := by
    have hev_re : ∀ x : ℝ, 1 < x → L (x : ℂ) = R (x : ℂ) := fun x hx ↦ by
      dsimp [L, R]
      rw [integral_Ici_eq_integral_Ioi]
      have hreal := integral_Ioi_exp_neg_mul_besselJ_zero_ofReal hx
      have hc := congrArg Complex.ofReal hreal
      have hLHS : ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * Real.besselJ 0 t : ℝ) : ℂ) =
          ∫ t in Ioi (0 : ℝ), (Real.besselJ 0 t : ℂ) * Complex.exp (-(x : ℂ) * t) := by
        have h1 : ((∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * Real.besselJ 0 t : ℝ) : ℂ) =
            ∫ t in Ioi (0 : ℝ), ((Real.exp (-x * t) * Real.besselJ 0 t : ℝ) : ℂ) :=
          (integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))).symm
        rw [h1]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]
        congr 2; push_cast; ring
      have hRHS : (((1 + x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
          (1 + (x : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.ofReal_cpow (by positivity)]
        push_cast; rfl
      exact hLHS.symm.trans (hc.trans hRHS)
    rw [frequently_iff]
    intro V hV
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hV
    obtain ⟨W, hW, hWV⟩ := hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
    let d : ℝ := min (1 / 2 : ℝ) (ε / 2)
    have hd_pos : 0 < d := lt_min (by norm_num) (half_pos hε)
    let x : ℝ := 2 + d
    have hx_gt : 1 < x := by dsimp [x]; linarith
    have hx_ne : (x : ℂ) ≠ 2 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [x, Complex.ofReal_re, Complex.re_ofNat] at this
      linarith
    have hx_ball : (x : ℂ) ∈ Metric.ball (2 : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (x : ℂ) - 2 = (d : ℂ) := by
        dsimp [x]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
    exact ⟨(x : ℂ), hWV ⟨hball hx_ball, hx_ne⟩, hev_re x hx_gt⟩
  have heq_U := hL_an.eqOn_of_preconnected_of_frequently_eq hR_an hU_conn (by simp [U]) hfreq
  have hLs := heq_U hs
  dsimp [L, R] at hLs
  rw [integral_Ici_eq_integral_Ioi] at hLs
  simpa [mul_comm] using hLs

/-- Specialization of `integral_Ioi_cexp_neg_mul_besselJ_zero` to $s = \alpha + i y$ ($\alpha > 0$,
$y \in \mathbb{R}$). -/
theorem integral_Ioi_cexp_neg_alpha_add_I_mul_besselJ_zero {α : ℝ} (hα : 0 < α) (y : ℝ) :
    ∫ t in Ioi (0 : ℝ),
        Complex.exp (-((α : ℂ) + Complex.I * y) * t) * (Real.besselJ 0 t : ℂ) =
      (1 + ((α : ℂ) + Complex.I * y) ^ 2) ^ (-(1 / 2 : ℂ)) :=
  integral_Ioi_cexp_neg_mul_besselJ_zero (by simp [hα])

/-- **Counterexample to an extraneous $(\alpha + i y)^{-1}$ factor in the damped $J_0$ Fourier
transform**: at $\alpha = 2$, $y = 0$, the exact integral equals
$1 / \sqrt{5} \ne 1 / (2 \sqrt{5})$. -/
theorem counterexample_eq_4_12_extra_factor :
    let α : ℝ := 2
    let y : ℝ := 0
    (∫ t in Ioi (0 : ℝ),
        Complex.exp (-((α : ℂ) + Complex.I * y) * t) * (Real.besselJ 0 t : ℂ)) =
      (1 / Real.sqrt 5 : ℝ) ∧
    (1 / Real.sqrt 5 : ℂ) ≠ ((α : ℂ) + Complex.I * y)⁻¹ *
      (1 + ((α : ℂ) + Complex.I * y) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  intro α y
  have hint := integral_Ioi_cexp_neg_alpha_add_I_mul_besselJ_zero (α := 2) (by norm_num) 0
  have hval : (1 + ((2 : ℂ) + Complex.I * (0 : ℝ)) ^ 2) ^ (-(1 / 2 : ℂ)) =
      ((1 / Real.sqrt 5 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    rw [show (1 : ℂ) + (2 : ℂ) ^ 2 = ((5 : ℝ) : ℂ) by norm_num]
    have hpow : (((5 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((5 : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) :=
      Complex.ofReal_cpow (by norm_num) _
    have hrhs : ((5 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((5 : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [show ((5 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) = ((5 : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) from hrhs,
      ← hpow]
    congr 1
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  refine ⟨by simpa [α, y] using hint.trans hval, ?_⟩
  simp only [α, y, Complex.ofReal_zero, mul_zero, add_zero]
  have hval2 : (1 + ((2 : ℝ) : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) = ((1 / Real.sqrt 5 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_zero, mul_zero, add_zero] using hval
  have hgoal_rw : (1 : ℂ) / (Real.sqrt 5 : ℂ) = ((1 / Real.sqrt 5 : ℝ) : ℂ) := by push_cast; rfl
  rw [hgoal_rw, hval2]
  intro h0
  have hsqrt : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 : (1 : ℂ) = (2 : ℂ)⁻¹ := by
    have := congrArg (· * (Real.sqrt 5 : ℂ)) h0
    simp [hsqrt] at this
  norm_num at h1

private lemma quadratic_mem_slitPlane_of_re_nonneg {α : ℝ} (hα : 0 < α) {lam : ℂ}
    (hlam : 0 ≤ lam.re) :
    ((1 + α ^ 2 : ℝ) : ℂ) * lam ^ 2 + ((2 * α : ℝ) : ℂ) * lam + 1 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : lam.im = 0
  · left
    have hre : (((1 + α ^ 2 : ℝ) : ℂ) * lam ^ 2 + ((2 * α : ℝ) : ℂ) * lam + 1).re =
        (1 + α ^ 2) * (lam.re ^ 2 - lam.im ^ 2) + 2 * α * lam.re + 1 := by
      simp [sq, Complex.mul_re]
    rw [hre, him]
    nlinarith [sq_nonneg α, sq_nonneg lam.re]
  · right
    have him_eq : (((1 + α ^ 2 : ℝ) : ℂ) * lam ^ 2 + ((2 * α : ℝ) : ℂ) * lam + 1).im =
        2 * lam.im * ((1 + α ^ 2) * lam.re + α) := by
      simp [sq, Complex.mul_im]; ring
    rw [him_eq]
    have hfac : (1 + α ^ 2) * lam.re + α > 0 := by nlinarith [sq_nonneg α]
    exact mul_ne_zero (mul_ne_zero two_ne_zero him) hfac.ne'

private lemma spectrum_quadratic_subset_slitPlane {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Collocation.HasPositiveRealSpectrum C) {α : ℝ} (hα : 0 < α) :
    let CC := C.map Complex.ofReal
    let Q : Matrix (Fin n) (Fin n) ℂ :=
      ((1 + α ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * α : ℝ) : ℂ) • CC + 1
    (∀ w ∈ spectrum ℂ Q, w ∈ Complex.slitPlane) ∧ IsUnit Q := by
  intro CC Q
  let P : ℂ[X] := Polynomial.C ((1 + α ^ 2 : ℝ) : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C ((2 * α : ℝ) : ℂ) * Polynomial.X + 1
  have hQ_eq : Q = Matrix.analyticCalc (fun z ↦ P.eval z) CC := by
    rw [Matrix.analyticCalc_polynomial P CC]
    simp only [P, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      map_pow, map_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  have hP_an : ∀ μ ∈ spectrum ℂ CC, AnalyticAt ℂ (fun z ↦ P.eval z) μ := fun μ _ ↦ by
    have hc1 : AnalyticAt ℂ (fun _ : ℂ ↦ ((1 + α ^ 2 : ℝ) : ℂ)) μ := analyticAt_const
    have hc2 : AnalyticAt ℂ (fun _ : ℂ ↦ ((2 * α : ℝ) : ℂ)) μ := analyticAt_const
    have hid : AnalyticAt ℂ (fun z : ℂ ↦ z) μ := analyticAt_id
    have h1 : AnalyticAt ℂ (fun z : ℂ ↦
        ((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 + ((2 * α : ℝ) : ℂ) * z + 1) μ :=
      ((hc1.mul (hid.pow 2)).add (hc2.mul hid)).add analyticAt_const
    refine h1.congr (.of_forall fun z ↦ ?_)
    simp [P]
  have hspecQ : spectrum ℂ Q ⊆ Complex.slitPlane := by
    rw [hQ_eq, Matrix.spectrum_analyticCalc hP_an]
    rintro _ ⟨μ, hμ, rfl⟩
    simpa [P] using quadratic_mem_slitPlane_of_re_nonneg hα (hC μ hμ).le
  have h0_not : (0 : ℂ) ∉ spectrum ℂ Q := fun h0 ↦ Complex.zero_notMem_slitPlane (hspecQ h0)
  exact ⟨hspecQ, (spectrum.zero_notMem_iff (R := ℂ) (a := Q)).mp h0_not⟩

private lemma besselKernel_scalar_eq {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) :
    (1 + ((α : ℂ) + Complex.I * (-Complex.I * z⁻¹)) ^ 2) ^ (-(1 / 2 : ℂ)) =
      z * ((((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 + ((2 * α : ℝ) : ℂ) * z + 1) ^ (-(1 / 2 : ℂ))) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
  let u : ℂ := (α : ℂ) + z⁻¹
  let w : ℂ := 1 + u ^ 2
  let q : ℂ := ((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 + ((2 * α : ℝ) : ℂ) * z + 1
  have hIψ : Complex.I * (-Complex.I * z⁻¹) = z⁻¹ := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hu_re : 0 < u.re := by
    change 0 < ((α : ℂ) + z⁻¹).re
    rw [Complex.add_re, Complex.ofReal_re, Complex.inv_re]
    have hinv : 0 < z.re / Complex.normSq z := div_pos hz (Complex.normSq_pos.mpr hz0)
    linarith
  have hw_slit : w ∈ Complex.slitPlane := one_add_sq_mem_slitPlane hu_re
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hq_eq : q = w * z ^ 2 := by
    dsimp [q, w, u]
    push_cast
    field_simp [hz0]
    ring
  have hz_abs_arg : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hz2_arg : (z ^ 2).arg = 2 * z.arg := by
    have hmem : z.arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hz_abs_arg
      exact ⟨by linarith, by linarith⟩
    rw [sq, Complex.arg_mul hz0 hz0 hmem, two_mul]
  have hsum_arg : w.arg + (z ^ 2).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [hz2_arg]
    obtain ⟨hz1, hz2⟩ := abs_lt.mp hz_abs_arg
    have hu_im : u.im = -z.im / Complex.normSq z := by
      change ((α : ℂ) + z⁻¹).im = -z.im / Complex.normSq z
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.inv_im]
    have hw_im : w.im = 2 * u.re * (-z.im / Complex.normSq z) := by
      change (1 + u ^ 2).im = _
      rw [Complex.add_im, Complex.one_im, zero_add, sq, Complex.mul_im, hu_im]; ring
    have harg_pos_of_im_pos : ∀ {c : ℂ}, 0 < c.im → 0 < c.arg := fun {c} hc ↦ by
      have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hc; exact lt_irrefl 0 hc
      have hnn := Complex.arg_nonneg_iff.mpr hc.le
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have h0' := (Complex.arg_eq_zero_iff.mp h0.symm).2
      linarith
    rcases lt_trichotomy z.im 0 with hym | hym | hym
    · have hw_im_pos : 0 < w.im := by
        rw [hw_im]
        have hns : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hz0
        have hneg : 0 < -z.im / Complex.normSq z := div_pos (neg_pos.mpr hym) hns
        positivity
      have hw_arg : w.arg ∈ Set.Ioo 0 Real.pi :=
        ⟨harg_pos_of_im_pos hw_im_pos, Complex.arg_lt_pi_iff.mpr (Or.inr hw_im_pos.ne')⟩
      have hz_arg_neg : z.arg ∈ Set.Ioo (-(Real.pi / 2)) 0 :=
        ⟨hz1, Complex.arg_neg_iff.mpr hym⟩
      exact ⟨by linarith [hw_arg.1, hz_arg_neg.1], by linarith [hw_arg.2, hz_arg_neg.2]⟩
    · have hw_re_pos : 0 < w.re := by
        change 0 < (1 + u ^ 2).re
        rw [Complex.add_re, Complex.one_re, sq, Complex.mul_re]
        have him0 : u.im = 0 := by rw [hu_im, hym, neg_zero, zero_div]
        rw [him0]
        nlinarith [sq_nonneg u.re]
      have hw_arg0 : w.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hw_re_pos.le, by
        rw [hw_im, hym]; ring⟩
      have hz_arg0 : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hz.le, hym⟩
      rw [hw_arg0, hz_arg0, mul_zero, add_zero]
      exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    · have hw_im_neg : w.im < 0 := by
        rw [hw_im]
        have hns : (0 : ℝ) < Complex.normSq z := Complex.normSq_pos.mpr hz0
        have h1 : 0 < 2 * u.re := by linarith
        have h2 : -z.im / Complex.normSq z < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hym) hns
        exact mul_neg_of_pos_of_neg h1 h2
      have hw_arg : w.arg ∈ Set.Ioo (-Real.pi) 0 :=
        ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr hw_im_neg⟩
      have hz_arg_pos : z.arg ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨harg_pos_of_im_pos hym, hz2⟩
      exact ⟨by linarith [hw_arg.1, hz_arg_pos.1], by linarith [hw_arg.2, hz_arg_pos.2]⟩
  have hlog_mul : Complex.log q = Complex.log w + Complex.log (z ^ 2) := by
    rw [hq_eq]
    exact Complex.log_mul hw0 (pow_ne_zero 2 hz0) hsum_arg
  have hlog_sq : Complex.log (z ^ 2) = 2 * Complex.log z := by
    rw [sq, Complex.log_mul hz0 hz0 (by
      obtain ⟨h1, h2⟩ := abs_lt.mp hz_abs_arg
      exact ⟨by linarith, by linarith⟩), two_mul]
  have hq_cpow : q ^ (-(1 / 2 : ℂ)) = w ^ (-(1 / 2 : ℂ)) * z⁻¹ := by
    have hq0 : q ≠ 0 := by rw [hq_eq]; exact mul_ne_zero hw0 (pow_ne_zero 2 hz0)
    rw [Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hw0, hlog_mul, hlog_sq,
      add_mul, Complex.exp_add]
    congr 1
    have hexp : Complex.exp (2 * Complex.log z * -(1 / 2 : ℂ)) =
        Complex.exp (-Complex.log z) := by congr 1; ring
    rw [hexp, Complex.exp_neg, Complex.exp_log hz0]
  change (1 + ((α : ℂ) + Complex.I * (-Complex.I * z⁻¹)) ^ 2) ^ (-(1 / 2 : ℂ)) =
    z * q ^ (-(1 / 2 : ℂ))
  have harg_eq : 1 + ((α : ℂ) + Complex.I * (-Complex.I * z⁻¹)) ^ 2 = w := by rw [hIψ]
  rw [harg_eq, hq_cpow]
  calc w ^ (-(1 / 2 : ℂ))
      = w ^ (-(1 / 2 : ℂ)) * (z * z⁻¹) := by rw [mul_inv_cancel₀ hz0, mul_one]
    _ = z * (w ^ (-(1 / 2 : ℂ)) * z⁻¹) := by ring

/-- **Collocation Bessel-kernel operational identity**: for any $\alpha > 0$ and any real matrix
$C$ with strictly positive real spectrum, letting
$Q = (1 + \alpha^2) C_{\mathbb{C}}^2 + 2 \alpha C_{\mathbb{C}} + I$,
$$\left(1 + (\alpha + i(-i C_{\mathbb{C}}^{-1}))^2\right)^{-1/2} = C_{\mathbb{C}}\,Q^{-1/2}.$$ -/
theorem analyticCalc_besselKernel_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Collocation.HasPositiveRealSpectrum C) {α : ℝ} (hα : 0 < α) :
    let CC := C.map Complex.ofReal
    let Q : Matrix (Fin n) (Fin n) ℂ :=
      ((1 + α ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * α : ℝ) : ℂ) • CC + 1
    Matrix.analyticCalc (fun z ↦ (1 + ((α : ℂ) + Complex.I * z) ^ 2) ^ (-(1 / 2 : ℂ)))
        ((-Complex.I) • CC⁻¹) =
      CC * Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q := by
  intro CC Q
  let M : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • CC⁻¹
  let φ : ℂ → ℂ := fun z ↦ (1 + ((α : ℂ) + Complex.I * z) ^ 2) ^ (-(1 / 2 : ℂ))
  let ψ : ℂ → ℂ := fun z ↦ (-Complex.I) * z⁻¹
  let R : ℂ → ℂ := fun z ↦ z * ((((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 +
    ((2 * α : ℝ) : ℂ) * z + 1) ^ (-(1 / 2 : ℂ)))
  let W : Set ℂ := {z : ℂ | 0 < z.re}
  have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hCC_W : spectrum ℂ CC ⊆ W := fun μ hμ ↦ hC μ hμ
  have hψ_an : ∀ μ ∈ spectrum ℂ CC, AnalyticAt ℂ ψ μ := fun μ hμ ↦ by
    have hμ0 : μ ≠ 0 := fun h0 ↦ by have hre := hC μ hμ; rw [h0, Complex.zero_re] at hre; linarith
    exact analyticAt_const.mul (analyticAt_id.inv hμ0)
  have hφ_an : ∀ μ ∈ spectrum ℂ CC, AnalyticAt ℂ φ (ψ μ) := fun μ hμ ↦ by
    have hμ_re : 0 < μ.re := hC μ hμ
    have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hμ_re; linarith
    have hre : 0 < ((α : ℂ) + Complex.I * ψ μ).re := by
      have hmul : Complex.I * ψ μ = μ⁻¹ := by
        dsimp [ψ]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [hmul, Complex.add_re, Complex.ofReal_re, Complex.inv_re]
      have hinv : 0 < μ.re / Complex.normSq μ := div_pos hμ_re (Complex.normSq_pos.mpr hμ0)
      linarith
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (α : ℂ) + Complex.I * w) (ψ μ) :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    exact (one_add_sq_cpow_neg_half_analyticAt hre).comp (f := fun w : ℂ ↦ (α : ℂ) + Complex.I * w)
      hlin
  have hψ_CC : Matrix.analyticCalc ψ CC = M := by
    have hU0 : IsOpen ({(0 : ℂ)}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hMU0 : spectrum ℂ CC ⊆ {(0 : ℂ)}ᶜ := fun μ hμ h0 ↦ by
      have := hC μ hμ; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (-Complex.I) * z⁻¹) {(0 : ℂ)}ᶜ :=
      (differentiableOn_const _).mul (differentiableOn_id.fun_inv fun _ h ↦ h)
    change Matrix.analyticCalc (fun z : ℂ ↦ (-Complex.I) * z⁻¹) CC = M
    rw [Matrix.analyticCalc_eq_holoCalc hU0 hMU0 hdiff,
      Matrix.holoCalc_smul {(0 : ℂ)}ᶜ (-Complex.I) Inv.inv CC,
      (Matrix.holoCalc_inv hU0 hMU0 (by simp)).2]
  have hcomp := Matrix.analyticCalc_comp hψ_an hφ_an
  rw [hψ_CC] at hcomp
  have hcongr : Matrix.analyticCalc (φ ∘ ψ) CC = Matrix.analyticCalc R CC := by
    refine Matrix.analyticCalc_congr hW_open hCC_W ?_ ?_
    · intro z hz
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; simp [W] at hz
      have hre : 0 < ((α : ℂ) + Complex.I * ψ z).re := by
        have hmul : Complex.I * ψ z = z⁻¹ := by
          dsimp [ψ]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        rw [hmul, Complex.add_re, Complex.ofReal_re, Complex.inv_re]
        have hinv : 0 < z.re / Complex.normSq z := div_pos hz (Complex.normSq_pos.mpr hz0)
        linarith
      have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (α : ℂ) + Complex.I * w) (ψ z) :=
        analyticAt_const.add (analyticAt_const.mul analyticAt_id)
      have hψz : AnalyticAt ℂ ψ z := analyticAt_const.mul (analyticAt_id.inv hz0)
      exact (((one_add_sq_cpow_neg_half_analyticAt hre).comp
        (f := fun w : ℂ ↦ (α : ℂ) + Complex.I * w) hlin).comp
        hψz).differentiableAt.differentiableWithinAt
    · intro z hz
      exact besselKernel_scalar_eq hα hz
  rw [← hcomp, hcongr]
  let g1 : ℂ → ℂ := id
  let P : ℂ → ℂ := fun z ↦ ((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 + ((2 * α : ℝ) : ℂ) * z + 1
  let g2 : ℂ → ℂ := fun z ↦ P z ^ (-(1 / 2 : ℂ))
  have hg1_diff : DifferentiableOn ℂ g1 W := differentiableOn_id
  have hg2_diff : DifferentiableOn ℂ g2 W := fun z hz ↦ by
    have hP_diff : DifferentiableAt ℂ P z :=
      ((differentiableAt_const _).mul (differentiableAt_id.pow 2)).add
        ((differentiableAt_const _).mul differentiableAt_id) |>.add (differentiableAt_const _)
    have hc : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ))) (P z) :=
      (analyticAt_id.cpow analyticAt_const
        (quadratic_mem_slitPlane_of_re_nonneg hα hz.le)).differentiableAt
    exact (hc.comp z hP_diff).differentiableWithinAt
  have hmul : Matrix.analyticCalc R CC =
      Matrix.analyticCalc g1 CC * Matrix.analyticCalc g2 CC := by
    have hR_diff : DifferentiableOn ℂ R W := hg1_diff.mul hg2_diff
    rw [Matrix.analyticCalc_eq_holoCalc hW_open hCC_W hR_diff]
    have hmul' : Matrix.holoCalc W (fun z ↦ g1 z * g2 z) CC =
        Matrix.holoCalc W g1 CC * Matrix.holoCalc W g2 CC :=
      Matrix.holoCalc_mul hW_open hCC_W hg1_diff hg2_diff
    change Matrix.holoCalc W (fun z ↦ g1 z * g2 z) CC = _
    rw [hmul', ← Matrix.analyticCalc_eq_holoCalc hW_open hCC_W hg1_diff,
      ← Matrix.analyticCalc_eq_holoCalc hW_open hCC_W hg2_diff]
  have hg1_eq : Matrix.analyticCalc g1 CC = CC :=
    (Matrix.analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _)
      differentiableOn_id).trans (Matrix.holoCalc_id isOpen_univ (Set.subset_univ _))
  have hP_an : ∀ μ ∈ spectrum ℂ CC, AnalyticAt ℂ P μ := fun μ _ ↦
    ((analyticAt_const.mul (analyticAt_id.pow 2)).add
      (analyticAt_const.mul analyticAt_id) |>.add analyticAt_const)
  have hp_an : ∀ μ ∈ spectrum ℂ CC, AnalyticAt ℂ (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ))) (P μ) :=
    fun μ hμ ↦ analyticAt_id.cpow analyticAt_const
      (quadratic_mem_slitPlane_of_re_nonneg hα (hC μ hμ).le)
  have hP_CC : Matrix.analyticCalc P CC = Q := by
    have hP_diff : DifferentiableOn ℂ P univ := fun z _ ↦
      (((differentiableAt_const _).mul (differentiableAt_id.pow 2)).add
        ((differentiableAt_const _).mul differentiableAt_id) |>.add
        (differentiableAt_const _)).differentiableWithinAt
    rw [Matrix.analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _) hP_diff]
    have h1 : Matrix.holoCalc univ (fun z : ℂ ↦ ((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 +
        ((2 * α : ℝ) : ℂ) * z) CC + Matrix.holoCalc univ (fun _ : ℂ ↦ (1 : ℂ)) CC =
        Matrix.holoCalc univ P CC :=
      (Matrix.holoCalc_add isOpen_univ (Set.subset_univ _)
        (((differentiableOn_const _).mul (differentiableOn_id.pow 2)).add
          ((differentiableOn_const _).mul differentiableOn_id))
        (differentiableOn_const 1)).symm
    have h2 : Matrix.holoCalc univ (fun z : ℂ ↦ ((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2) CC +
        Matrix.holoCalc univ (fun z : ℂ ↦ ((2 * α : ℝ) : ℂ) * z) CC =
        Matrix.holoCalc univ (fun z : ℂ ↦ ((1 + α ^ 2 : ℝ) : ℂ) * z ^ 2 +
          ((2 * α : ℝ) : ℂ) * z) CC :=
      (Matrix.holoCalc_add isOpen_univ (Set.subset_univ _)
        ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
        ((differentiableOn_const _).mul differentiableOn_id)).symm
    have hid' : (fun z : ℂ ↦ z) = id := rfl
    rw [← h1, ← h2,
      Matrix.holoCalc_smul univ ((1 + α ^ 2 : ℝ) : ℂ) (fun z : ℂ ↦ z ^ 2) CC,
      Matrix.holoCalc_smul univ ((2 * α : ℝ) : ℂ) (fun z : ℂ ↦ z) CC,
      Matrix.holoCalc_pow isOpen_univ (Set.subset_univ _) 2,
      hid', Matrix.holoCalc_id isOpen_univ (Set.subset_univ _),
      Matrix.holoCalc_one isOpen_univ (Set.subset_univ _)]
  have hg2_eq : Matrix.analyticCalc g2 CC = Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q := by
    have hg2_comp : g2 = (fun w ↦ w ^ (-(1 / 2 : ℂ))) ∘ P := rfl
    rw [hg2_comp, ← hP_CC]
    exact Matrix.analyticCalc_comp hP_an hp_an
  rw [hmul, hg1_eq, hg2_eq]

/-- **Optimal control collocation response and control vectors**: for any $\alpha > 0$, any real
backward integration matrix $C$ with strictly positive real spectrum, and any complex nodal vector
$g_v : \mathrm{Fin}\,n \to \mathbb{C}$, letting
$$Q = (1 + \alpha^2) C_{\mathbb{C}}^2 + 2 \alpha C_{\mathbb{C}} + I, \qquad
  S = I + \alpha C_{\mathbb{C}},$$
both $S$ and $Q$ are invertible, the half-line Bessel operational response satisfies
$$u = \widehat{f^-}(-i C_{\mathbb{C}}^{-1}) g_v = C_{\mathbb{C}}\,Q^{-1/2}\,g_v,$$
and the recovered control vector satisfies $C_{\mathbb{C}}^{-1} u = Q^{-1/2}\,g_v$. -/
theorem optimalControl_bessel_colloc {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Collocation.HasPositiveRealSpectrum C) {α : ℝ} (hα : 0 < α)
    (gv : Fin n → ℂ) :
    let CC := C.map Complex.ofReal
    let Q : Matrix (Fin n) (Fin n) ℂ :=
      ((1 + α ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * α : ℝ) : ℂ) • CC + 1
    let S : Matrix (Fin n) (Fin n) ℂ := 1 + (α : ℂ) • CC
    let u := Matrix.analyticCalc
      (fun z ↦ (1 + ((α : ℂ) + Complex.I * z) ^ 2) ^ (-(1 / 2 : ℂ)))
      ((-Complex.I) • CC⁻¹) *ᵥ gv
    IsUnit S ∧ IsUnit Q ∧
      u = (CC * Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q) *ᵥ gv ∧
      CC⁻¹ *ᵥ u = Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *ᵥ gv := by
  intro CC Q S u
  have hCC_unit : IsUnit CC := (Collocation.isUnit_of_hasPositiveRealSpectrum hC).1
  have hdetC : IsUnit CC.det := (Matrix.isUnit_iff_isUnit_det _).mp hCC_unit
  have hS_unit : IsUnit S := by
    have hαC : Collocation.HasPositiveRealSpectrum (α • C) := by
      intro z hz
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hz
      obtain ⟨v, hv, hzv⟩ := hz
      have hsmul : (α • C).map (algebraMap ℝ ℂ) = (α : ℂ) • CC := by ext i j; simp [CC]
      rw [hsmul, Matrix.smul_mulVec] at hzv
      have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
      have heig : CC *ᵥ v = ((α : ℂ)⁻¹ * z) • v := by
        have h1 := congrArg ((α : ℂ)⁻¹ • ·) hzv
        rwa [smul_smul, inv_mul_cancel₀ hα_ne, one_smul, smul_smul] at h1
      have hre := hC _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩)
      have hcre : ((α : ℂ)⁻¹ * z).re = α⁻¹ * z.re := by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      rw [hcre] at hre
      exact pos_of_mul_pos_right hre (inv_pos.mpr hα).le
    simpa [S, CC, Matrix.map_smul] using (isUnit_one_add_of_hasPositiveRealSpectrum hαC).1
  have hQ_unit := (spectrum_quadratic_subset_slitPlane hC hα).2
  have hu : u = (CC * Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q) *ᵥ gv := by
    dsimp [u]
    rw [analyticCalc_besselKernel_eq hC hα]
  have hctrl : CC⁻¹ *ᵥ u = Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *ᵥ gv := by
    rw [hu, Matrix.mulVec_mulVec, ← mul_assoc, Matrix.nonsing_inv_mul _ hdetC, one_mul]
  exact ⟨hS_unit, hQ_unit, hu, hctrl⟩

private lemma mem_spectrum_of_diagonalizable_bessel {n : ℕ} {M X : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℂ} (hX : IsUnit X.det) (hM : M = X * Matrix.diagonal lam * X⁻¹) (j : Fin n) :
    lam j ∈ spectrum ℂ M := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  let ej : Fin n → ℂ := Pi.single j 1
  have hej_ne : ej ≠ 0 := fun h0 ↦ by simpa [ej] using congrFun h0 j
  have hXej_ne : X *ᵥ ej ≠ 0 := fun h0 ↦ hej_ne <| by
    have h1 := congrArg (X⁻¹ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
  refine ⟨X *ᵥ ej, hXej_ne, ?_⟩
  calc M *ᵥ (X *ᵥ ej)
      = (X * Matrix.diagonal lam * X⁻¹) *ᵥ (X *ᵥ ej) := by rw [hM]
    _ = ((X * Matrix.diagonal lam) * (X⁻¹ * X)) *ᵥ ej := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = X *ᵥ (Matrix.diagonal lam *ᵥ ej) := by
        rw [Matrix.nonsing_inv_mul _ hX, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = X *ᵥ (lam j • ej) := by
        congr 1; ext k; by_cases hkj : k = j <;> simp [ej, hkj]
    _ = lam j • (X *ᵥ ej) := Matrix.mulVec_smul X (lam j) ej

/-- **Diagonalized square-root matrix $D = X^{-1} Q^{1/2} X$**: when $C$ has strictly positive real
spectrum and complex diagonalization $C_{\mathbb{C}} = X\,\mathrm{diag}(\lambda)\,X^{-1}$, letting
$Q = (1 + \alpha^2) C_{\mathbb{C}}^2 + 2 \alpha C_{\mathbb{C}} + I$ and
$d_j = ((1 + \alpha^2)\lambda_j^2 + 2 \alpha \lambda_j + 1)^{1/2}$ ($\alpha > 0$), every $d_j$ is
nonzero, $X^{-1} Q^{1/2} X = \mathrm{diag}(d_j)$ is nonsingular, and
$Q^{-1/2} = X\,\mathrm{diag}(d_j^{-1})\,X^{-1}$. -/
theorem optimalControl_bessel_diagonalizable {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Collocation.HasPositiveRealSpectrum C) {α : ℝ} (hα : 0 < α)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsUnit X.det) {lam : Fin n → ℂ}
    (hdiag : C.map Complex.ofReal = X * Matrix.diagonal lam * X⁻¹) :
    let CC := C.map Complex.ofReal
    let Q : Matrix (Fin n) (Fin n) ℂ :=
      ((1 + α ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * α : ℝ) : ℂ) • CC + 1
    let q : Fin n → ℂ := fun j ↦
      ((1 + α ^ 2 : ℝ) : ℂ) * lam j ^ 2 + ((2 * α : ℝ) : ℂ) * lam j + 1
    let d : Fin n → ℂ := fun j ↦ (q j) ^ (1 / 2 : ℂ)
    (∀ j : Fin n, d j ≠ 0) ∧
      IsUnit (Matrix.diagonal d) ∧
      X⁻¹ * Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q * X = Matrix.diagonal d ∧
      Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q =
        X * Matrix.diagonal (fun j ↦ (d j)⁻¹) * X⁻¹ := by
  intro CC Q q d
  have hlam_re : ∀ j : Fin n, 0 < (lam j).re := fun j ↦
    hC (lam j) (mem_spectrum_of_diagonalizable_bessel hX hdiag j)
  have hq_slit : ∀ j : Fin n, q j ∈ Complex.slitPlane := fun j ↦
    quadratic_mem_slitPlane_of_re_nonneg hα (hlam_re j).le
  have hq_ne : ∀ j : Fin n, q j ≠ 0 := fun j ↦ Complex.slitPlane_ne_zero (hq_slit j)
  have hd_ne : ∀ j : Fin n, d j ≠ 0 := fun j ↦ by
    dsimp [d]
    rw [Complex.cpow_def_of_ne_zero (hq_ne j)]
    exact Complex.exp_ne_zero _
  have hd_unit : IsUnit (Matrix.diagonal d) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne j
  have hCC_sq : CC ^ 2 = X * Matrix.diagonal (fun j ↦ lam j ^ 2) * X⁻¹ := by
    rw [sq, show CC = X * Matrix.diagonal lam * X⁻¹ from hdiag]
    calc X * Matrix.diagonal lam * X⁻¹ * (X * Matrix.diagonal lam * X⁻¹)
        = X * Matrix.diagonal lam * (X⁻¹ * X) * Matrix.diagonal lam * X⁻¹ := by
            simp only [mul_assoc]
      _ = X * (Matrix.diagonal lam * Matrix.diagonal lam) * X⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hX, mul_one, mul_assoc X]
      _ = X * Matrix.diagonal (fun j ↦ lam j ^ 2) * X⁻¹ := by
            rw [Matrix.diagonal_mul_diagonal]; simp_rw [sq]
  have hQ_diag : Q = X * Matrix.diagonal q * X⁻¹ := by
    rw [show Q = ((1 + α ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * α : ℝ) : ℂ) • CC + 1 from rfl]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = X * Matrix.diagonal (fun _ ↦ 1) * X⁻¹ := by
      rw [Matrix.diagonal_one, mul_one, Matrix.mul_nonsing_inv _ hX]
    rw [hCC_sq, show CC = X * Matrix.diagonal lam * X⁻¹ from hdiag, h1]
    have hsmul1 : ((1 + α ^ 2 : ℝ) : ℂ) • (X * Matrix.diagonal (fun j ↦ lam j ^ 2) * X⁻¹) =
        X * Matrix.diagonal (fun j ↦ ((1 + α ^ 2 : ℝ) : ℂ) * lam j ^ 2) * X⁻¹ := by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
    have hsmul2 : ((2 * α : ℝ) : ℂ) • (X * Matrix.diagonal lam * X⁻¹) =
        X * Matrix.diagonal (fun j ↦ ((2 * α : ℝ) : ℂ) * lam j) * X⁻¹ := by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
    rw [hsmul1, hsmul2]
    simp only [← Matrix.add_mul, ← Matrix.mul_add]
    rw [← Matrix.diagonal_add, ← Matrix.diagonal_add]
  have hQ_pos : Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q = X * Matrix.diagonal d * X⁻¹ :=
    Matrix.analyticCalc_eq_of_diagonalizable hX hQ_diag fun j ↦
      analyticAt_id.cpow analyticAt_const (hq_slit j)
  have hD_eq : X⁻¹ * Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q * X = Matrix.diagonal d := by
    rw [hQ_pos]
    calc X⁻¹ * (X * Matrix.diagonal d * X⁻¹) * X
        = (X⁻¹ * X) * Matrix.diagonal d * (X⁻¹ * X) := by simp only [mul_assoc]
      _ = Matrix.diagonal d := by rw [Matrix.nonsing_inv_mul _ hX, one_mul, mul_one]
  have hQ_neg : Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q =
      X * Matrix.diagonal (fun j ↦ (d j)⁻¹) * X⁻¹ := by
    refine (Matrix.analyticCalc_eq_of_diagonalizable hX hQ_diag fun j ↦
      analyticAt_id.cpow analyticAt_const (hq_slit j)).trans ?_
    refine congrArg (fun M ↦ X * M * X⁻¹) (congrArg Matrix.diagonal (funext fun j ↦ ?_))
    dsimp [d]
    exact Complex.cpow_neg (q j) (1 / 2 : ℂ)
  exact ⟨hd_ne, hd_unit, hD_eq, hQ_neg⟩

/-- Exact control recovery identity: for any $\alpha > 0$ and real matrix $C$ with strictly
positive real spectrum, the operational response $u = C_{\mathbb{C}}\,Q^{-1/2}\,g_v$ recovers the
nodal control vector uniquely via $g_v = (Q^{1/2}\,C_{\mathbb{C}}^{-1}) u$. -/
theorem optimalControl_bessel_recover_eq {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Collocation.HasPositiveRealSpectrum C) {α : ℝ} (hα : 0 < α)
    (gv : Fin n → ℂ) :
    let CC := C.map Complex.ofReal
    let Q : Matrix (Fin n) (Fin n) ℂ :=
      ((1 + α ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * α : ℝ) : ℂ) • CC + 1
    let u := Matrix.analyticCalc
      (fun z ↦ (1 + ((α : ℂ) + Complex.I * z) ^ 2) ^ (-(1 / 2 : ℂ)))
      ((-Complex.I) • CC⁻¹) *ᵥ gv
    gv = (Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q * CC⁻¹) *ᵥ u := by
  intro CC Q u
  have hQ_slit := (spectrum_quadratic_subset_slitPlane hC hα).1
  have hctrl := (optimalControl_bessel_colloc hC hα gv).2.2.2
  have hpos_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (1 / 2 : ℂ)) Complex.slitPlane :=
    fun w hw ↦ (analyticAt_id.cpow analyticAt_const hw).differentiableAt.differentiableWithinAt
  have hneg_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ))) Complex.slitPlane :=
    fun w hw ↦ (analyticAt_id.cpow analyticAt_const hw).differentiableAt.differentiableWithinAt
  have hmul_id : Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q *
      Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q = 1 := by
    rw [Matrix.analyticCalc_eq_holoCalc Complex.isOpen_slitPlane hQ_slit hpos_diff,
      Matrix.analyticCalc_eq_holoCalc Complex.isOpen_slitPlane hQ_slit hneg_diff,
      ← Matrix.holoCalc_mul Complex.isOpen_slitPlane hQ_slit hpos_diff hneg_diff]
    have hcongr : Matrix.holoCalc Complex.slitPlane
        (fun w ↦ w ^ (1 / 2 : ℂ) * w ^ (-(1 / 2 : ℂ))) Q =
        Matrix.holoCalc Complex.slitPlane (fun _ ↦ (1 : ℂ)) Q := by
      refine Matrix.holoCalc_congr Complex.isOpen_slitPlane hQ_slit fun w hw ↦ ?_
      rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hw), add_neg_cancel, Complex.cpow_zero]
    rw [hcongr, Matrix.holoCalc_one Complex.isOpen_slitPlane hQ_slit]
  calc gv = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ gv := (Matrix.one_mulVec gv).symm
    _ = (Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q *
          Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q) *ᵥ gv := by rw [hmul_id]
    _ = Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q *ᵥ
          (Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *ᵥ gv) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q *ᵥ (CC⁻¹ *ᵥ u) := by rw [← hctrl]
    _ = (Matrix.analyticCalc (fun w ↦ w ^ (1 / 2 : ℂ)) Q * CC⁻¹) *ᵥ u :=
        Matrix.mulVec_mulVec _ _ _

/-- On $(0, 3)$ at rank $n = 1$ with backward integration matrix $C = \frac{3}{2} A_1^- = [3 / 2]$,
$\alpha = 1$, and unit nodal vector $g_v = (1)$, the quadratic matrix is $Q = [17 / 2]$ and the
uninverted product $Q^{-1/2} u$ equals $(3 / 17) \ne g_v$. -/
theorem counterexample_eq_4_14_control_inversion :
    let x : Fin 1 → ℝ := ![0]
    let C : Matrix (Fin 1) (Fin 1) ℝ :=
      (3 / 2 : ℝ) • Collocation.indefIntMatrixNeg 1 x (fun _ ↦ 1)
    let CC := C.map Complex.ofReal
    let Q : Matrix (Fin 1) (Fin 1) ℂ :=
      ((1 + (1 : ℝ) ^ 2 : ℝ) : ℂ) • CC ^ 2 + ((2 * (1 : ℝ) : ℝ) : ℂ) • CC + 1
    let gv : Fin 1 → ℂ := ![1]
    let u := Matrix.analyticCalc
      (fun z ↦ (1 + (((1 : ℝ) : ℂ) + Complex.I * z) ^ 2) ^ (-(1 / 2 : ℂ)))
      ((-Complex.I) • CC⁻¹) *ᵥ gv
    Collocation.HasPositiveRealSpectrum C ∧
      (Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *ᵥ u) 0 = 3 / 17 ∧
      Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *ᵥ u ≠ gv := by
  intro x C CC Q gv u
  have hC00 : C 0 0 = 3 / 2 := by
    change (3 / 2 : ℝ) * Collocation.indefIntMatrixNeg 1 x (fun _ ↦ 1) 0 0 = 3 / 2
    rw [Collocation.indefIntMatrixNeg_apply]
    have hb : Lagrange.basis Finset.univ x 0 = 1 := by
      simp [Lagrange.basis_singleton (0 : Fin 1) (v := x)]
    rw [hb]; simp [x]
  have hC_pos : Collocation.HasPositiveRealSpectrum C := by
    rw [Collocation.hasPositiveRealSpectrum_fin_one_iff, hC00]; norm_num
  have hCC_diag : CC = 1 * Matrix.diagonal (fun _ ↦ (3 / 2 : ℂ)) * 1⁻¹ := by
    ext i j; fin_cases i; fin_cases j
    simp [CC, hC00]
  have hdiag := (optimalControl_bessel_diagonalizable hC_pos zero_lt_one
    (by simp : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℂ).det) hCC_diag).2.2.2
  simp only [inv_one, one_mul, mul_one] at hdiag
  have hQ_eq : Q = ((1 + (1 : ℝ) ^ 2 : ℝ) : ℂ) • C.map Complex.ofReal ^ 2 +
      ((2 : ℝ) : ℂ) • C.map Complex.ofReal + 1 := by
    simp only [Q, CC, mul_one]
  have hu := (optimalControl_bessel_colloc hC_pos zero_lt_one gv).2.2.1
  have heval : (Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *ᵥ u) 0 = 3 / 17 := by
    dsimp only [u, CC]
    rw [hu, Matrix.mulVec_mulVec]
    change ((Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q *
      (CC * Matrix.analyticCalc (fun w ↦ w ^ (-(1 / 2 : ℂ))) Q)) *ᵥ gv) 0 = 3 / 17
    rw [hQ_eq, hdiag, show CC = Matrix.diagonal (fun _ ↦ (3 / 2 : ℂ)) by simpa using hCC_diag]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq, gv, Matrix.cons_val_zero, mul_one]
    set q0 : ℂ := ((1 + (1 : ℝ) ^ 2 : ℝ) : ℂ) * (3 / 2 : ℂ) ^ 2 +
      ((2 : ℝ) : ℂ) * (3 / 2 : ℂ) + 1
    have hq0 : q0 = 17 / 2 := by dsimp [q0]; push_cast; ring
    have hsq : ((q0 ^ (1 / 2 : ℂ))⁻¹ * ((3 / 2 : ℂ) * (q0 ^ (1 / 2 : ℂ))⁻¹)) =
        (3 / 2 : ℂ) * ((q0 ^ (1 / 2 : ℂ) * q0 ^ (1 / 2 : ℂ)))⁻¹ := by ring
    rw [hsq, ← Complex.cpow_add _ _ (by rw [hq0]; norm_num)]
    have h1 : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by ring
    rw [h1, Complex.cpow_one, hq0]
    norm_num
  refine ⟨hC_pos, heval, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  rw [heval] at h0
  simp [gv] at h0
  norm_num at h0

end OptimalControlBessel

end Papers.arxiv_1809_05607

end
