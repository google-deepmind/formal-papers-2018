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

public import Papers.arxiv_1804_09847.ModelSaddleCrit
public import Papers.arxiv_1804_09847.RandomModelMoments

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Local Euler Expectation Factors, `\zeta_q(2)` Product, and Real Log-MGF Definitions

This module sets up the local Euler expectation factors and the real and lower-tail log moment
generating functions for the random model $L(1, \mathbb{X})$:
* `EPReal`, `EPPsi`, `EPPsiReal`, exact hyperbolic shift representations `EP_eq_mu_delta_cosh`,
  `EPReal_eq_mu_delta_cosh`, `EPPsiReal_eq_mu_delta_cosh`, non-vanishing on $\mathrm{Re}(z) \ge 2$,
  and vertical perturbation bounds;
* the Euler-product identity $\prod_P (1 - |P|^{-2})^{-1} = \zeta_q(2)$ and the resulting
  lower-tail Euler product
  $\mathbb{E}[(\zeta_q(2) / L(1, \mathbb{X}))^z] = \prod_P \widetilde{E}_P(z)$;
* the real log-MGF `curlyLReal` ($\mathcal{L}(r)$), `curlyLPsiReal` ($\mathcal{L}_{\Psi}(r)$),
  their termwise derivatives `curlyLRealDeriv1`, `curlyLRealDeriv2`, `curlyLRealDeriv3` (and
  `curlyLPsiRealDeriv1/2/3`), local differentiability, and strict local convexity
  `logEPRealDeriv2_pos`.

## Main declarations

* `Papers.arxiv_1804_09847.EPReal`, `Papers.arxiv_1804_09847.EPPsi`,
  `Papers.arxiv_1804_09847.EPPsiReal`: real and lower-tail local Euler factors.
* `Papers.arxiv_1804_09847.epMu`, `Papers.arxiv_1804_09847.epDelta`,
  `Papers.arxiv_1804_09847.EP_eq_mu_delta_cosh`: hyperbolic shift parameters and identity.
* `Papers.arxiv_1804_09847.tprod_one_sub_inv_sq_eq_zetaPolyAtTwo`,
  `Papers.arxiv_1804_09847.integral_zetaPolyAtTwo_div_L1Model_cpow_eq_tprod`: Euler product for
  $\zeta_q(2)$ and lower-tail moments.
* `Papers.arxiv_1804_09847.curlyLReal`, `Papers.arxiv_1804_09847.curlyLRealDeriv1`,
  `Papers.arxiv_1804_09847.curlyLRealDeriv2`, `Papers.arxiv_1804_09847.curlyLRealDeriv3`,
  `Papers.arxiv_1804_09847.curlyLPsiReal`, `Papers.arxiv_1804_09847.logEPRealDeriv2_pos`:
  real and lower-tail log-MGF definitions and local derivative positivity.

## Source correspondence

* Section 3.2 & Section 4 (`Eq. (4.1)`): `EPReal`, `EPPsi`, `curlyLReal`, `curlyLPsiReal`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Local Euler Factors, Hyperbolic Shift, and Lower-Tail Factorization -/

section LocalFactors

variable (Fq : Type*) [Field Fq]

/-- Real local Euler expectation factor
`EPReal Fq r P = 1/(|P|+1) + (|P|/(2*(|P|+1))) * ((1 - |P|⁻¹)^(-r) + (1 + |P|⁻¹)^(-r))`. -/
@[expose] noncomputable def EPReal (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  1 / ((polyNorm P.1 : ℝ) + 1) +
    ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
      ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))

/-- Lower-tail local Euler expectation factor
`EPPsi Fq z P = (1 - |P|⁻²)^(-z) * EP Fq (-z) P` for `\mathbb{E}[(\zeta_q(2) / L(1, X))^z]`. -/
@[expose] noncomputable def EPPsi (z : ℂ) (P : MonicIrred Fq) : ℂ :=
  (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) * EP Fq (-z) P

/-- Real lower-tail local Euler expectation factor
`EPPsiReal Fq r P = (1 - |P|⁻²)^(-r) * EPReal Fq (-r) P`. -/
@[expose] noncomputable def EPPsiReal (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ (-r) * EPReal Fq (-r) P

variable {Fq}

/-- Hyperbolic-shift parameter `\mu_P = -(1/2) \log(1 - |P|⁻²)`. -/
@[expose] noncomputable def epMu (P : MonicIrred Fq) : ℝ :=
  -(1 / 2) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)

/-- Hyperbolic-frequency parameter `\delta_P = (1/2) \log((1 + |P|⁻¹)/(1 - |P|⁻¹))`. -/
@[expose] noncomputable def epDelta (P : MonicIrred Fq) : ℝ :=
  (1 / 2) * Real.log ((1 + (polyNorm P.1 : ℝ)⁻¹) / (1 - (polyNorm P.1 : ℝ)⁻¹))

/-- Definitional unfolding of `EPReal`. -/
theorem EPReal_def (r : ℝ) (P : MonicIrred Fq) :
    EPReal Fq r P =
      1 / ((polyNorm P.1 : ℝ) + 1) +
        ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
          ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) := rfl

/-- Definitional unfolding of `EPPsi`. -/
theorem EPPsi_def (z : ℂ) (P : MonicIrred Fq) :
    EPPsi Fq z P = (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) * EP Fq (-z) P := rfl

/-- Definitional unfolding of `EPPsiReal`. -/
theorem EPPsiReal_def (r : ℝ) (P : MonicIrred Fq) :
    EPPsiReal Fq r P = (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ (-r) * EPReal Fq (-r) P := rfl

/-- Definitional unfolding of `epMu`. -/
theorem epMu_def (P : MonicIrred Fq) :
    epMu P = -(1 / 2) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := rfl

/-- Definitional unfolding of `epDelta`. -/
theorem epDelta_def (P : MonicIrred Fq) :
    epDelta P =
      (1 / 2) * Real.log ((1 + (polyNorm P.1 : ℝ)⁻¹) / (1 - (polyNorm P.1 : ℝ)⁻¹)) := rfl

section BasicLocalBounds

variable [Finite Fq]

theorem inv_polyNorm_pos_and_le_half (P : MonicIrred Fq) :
    0 < (polyNorm P.1 : ℝ)⁻¹ ∧ (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  exact ⟨inv_pos.mpr (by linarith), by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hP2⟩

theorem one_sub_inv_polyNorm_pos (P : MonicIrred Fq) :
    0 < 1 - (polyNorm P.1 : ℝ)⁻¹ := by
  linarith [(inv_polyNorm_pos_and_le_half P).2]

theorem one_add_inv_polyNorm_pos (P : MonicIrred Fq) :
    0 < 1 + (polyNorm P.1 : ℝ)⁻¹ := by
  linarith [(inv_polyNorm_pos_and_le_half P).1]

theorem one_sub_inv_sq_polyNorm_pos (P : MonicIrred Fq) :
    0 < 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  have h := inv_polyNorm_pos_and_le_half P
  nlinarith

theorem EP_ofReal (r : ℝ) (P : MonicIrred Fq) :
    EP Fq (r : ℂ) P = (EPReal Fq r P : ℂ) := by
  have h1 := (one_sub_inv_polyNorm_pos P).le
  have h2 := (one_add_inv_polyNorm_pos P).le
  have h1c : (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have h2c : (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [EP_def, EPReal_def, h1c, h2c, show (-(r : ℂ)) = ((-r : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow h1 (-r), ← Complex.ofReal_cpow h2 (-r)]
  push_cast; rfl

theorem EPPsi_ofReal (r : ℝ) (P : MonicIrred Fq) :
    EPPsi Fq (r : ℂ) P = (EPPsiReal Fq r P : ℂ) := by
  have hsq := (one_sub_inv_sq_polyNorm_pos P).le
  have hsqc : (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) = ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [EPPsi_def, EPPsiReal_def, hsqc, show (-(r : ℂ)) = ((-r : ℝ) : ℂ) by push_cast; rfl,
    EP_ofReal (-r) P, ← Complex.ofReal_cpow hsq (-r)]
  push_cast; rfl

theorem EPReal_pos (r : ℝ) (P : MonicIrred Fq) : 0 < EPReal Fq r P := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have h1 := Real.rpow_pos_of_pos (one_sub_inv_polyNorm_pos P) (-r)
  have h2 := Real.rpow_pos_of_pos (one_add_inv_polyNorm_pos P) (-r)
  rw [EPReal_def]
  positivity

theorem EPPsiReal_pos (r : ℝ) (P : MonicIrred Fq) : 0 < EPPsiReal Fq r P :=
  mul_pos (Real.rpow_pos_of_pos (one_sub_inv_sq_polyNorm_pos P) (-r)) (EPReal_pos (-r) P)

theorem epMu_pos (P : MonicIrred Fq) : 0 < epMu P := by
  have h := inv_polyNorm_pos_and_le_half P
  have hlt : 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 < 1 := by nlinarith
  have hlog : Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) < 0 :=
    Real.log_neg (one_sub_inv_sq_polyNorm_pos P) hlt
  rw [epMu_def]; linarith

theorem epMu_le (P : MonicIrred Fq) : epMu P ≤ (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  have h := inv_polyNorm_pos_and_le_half P
  have hs := one_sub_inv_sq_polyNorm_pos P
  have hinv : -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ≤
      (polyNorm P.1 : ℝ)⁻¹ ^ 2 / (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
    rw [← Real.log_inv]
    calc Real.log ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
        ≤ (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
      _ = (polyNorm P.1 : ℝ)⁻¹ ^ 2 / (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
          rw [inv_eq_one_div, div_sub_one hs.ne']; ring
  have hden : 3 / 4 ≤ 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by nlinarith
  have hdiv : (polyNorm P.1 : ℝ)⁻¹ ^ 2 / (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ≤
      2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
    rw [div_le_iff₀ hs]; nlinarith [sq_nonneg (polyNorm P.1 : ℝ)⁻¹]
  rw [epMu_def]; linarith

private lemma half_log_ratio_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ≤ (1 / 2) * Real.log ((1 + x) / (1 - x)) := by
  have hcont : ContinuousOn (fun t : ℝ => (1 / 2) * Real.log ((1 + t) / (1 - t)) - t)
      (Set.Icc 0 (1 / 2)) := by
    have hdiv : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Set.Icc 0 (1 / 2)) :=
      (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun t ht => by linarith [ht.2]
    exact ((hdiv.log fun t ht => (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne').const_mul
      (1 / 2)).sub continuousOn_id
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt
      (fun u : ℝ => (1 / 2) * Real.log ((1 + u) / (1 - u)) - u)
      (t ^ 2 / (1 - t ^ 2)) t := fun t ht => by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hq : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).neg.const_add 1) ht2.ne'
    have hl := (Real.hasDerivAt_log (div_pos ht1 ht2).ne').comp t hq
    refine ((hl.const_mul (1 / 2)).sub (hasDerivAt_id t)).congr_deriv ?_
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht1.ne', ht2.ne', hsq]; ring
  have hm : MonotoneOn (fun t : ℝ => (1 / 2) * Real.log ((1 + t) / (1 - t)) - t)
      (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
      (fun t ht =>
        (hd t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using ht
        rw [(hd t ht').deriv]
        exact div_nonneg (sq_nonneg t) (by nlinarith [ht'.1, ht'.2])
  have h0 := hm (by simp : (0 : ℝ) ∈ Set.Icc 0 (1 / 2)) ⟨hx0, hx1⟩ hx0
  norm_num at h0
  linarith

private lemma half_log_ratio_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 / 2) * Real.log ((1 + x) / (1 - x)) ≤ x + x ^ 3 := by
  have hcont : ContinuousOn (fun t : ℝ => (1 / 2) * Real.log ((1 + t) / (1 - t)) - (t + t ^ 3))
      (Set.Icc 0 (1 / 2)) := by
    have hdiv : ContinuousOn (fun t : ℝ => (1 + t) / (1 - t)) (Set.Icc 0 (1 / 2)) :=
      (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
        fun t ht => by linarith [ht.2]
    exact ((hdiv.log fun t ht => (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne').const_mul
      (1 / 2)).sub (continuousOn_id.add (continuousOn_id.pow 3))
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt
      (fun u : ℝ => (1 / 2) * Real.log ((1 + u) / (1 - u)) - (u + u ^ 3))
      (t ^ 2 * (3 * t ^ 2 - 2) / (1 - t ^ 2)) t := fun t ht => by
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hq : HasDerivAt (fun u : ℝ => (1 + u) / (1 - u))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).neg.const_add 1) ht2.ne'
    have hl := (Real.hasDerivAt_log (div_pos ht1 ht2).ne').comp t hq
    have hp := (hasDerivAt_id t).add (hasDerivAt_pow 3 t)
    refine ((hl.const_mul (1 / 2)).sub hp).congr_deriv ?_
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht1.ne', ht2.ne', hsq]; ring
  have hm : AntitoneOn (fun t : ℝ => (1 / 2) * Real.log ((1 + t) / (1 - t)) - (t + t ^ 3))
      (Set.Icc 0 (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hcont
      (fun t ht =>
        (hd t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht' : t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using ht
        rw [(hd t ht').deriv]
        have hnum : t ^ 2 * (3 * t ^ 2 - 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by nlinarith [ht'.1, ht'.2])
        exact div_nonpos_of_nonpos_of_nonneg hnum (by nlinarith [ht'.1, ht'.2])
  have h0 := hm (by simp : (0 : ℝ) ∈ Set.Icc 0 (1 / 2)) ⟨hx0, hx1⟩ hx0
  norm_num at h0
  linarith

theorem inv_polyNorm_le_epDelta (P : MonicIrred Fq) : (polyNorm P.1 : ℝ)⁻¹ ≤ epDelta P :=
  half_log_ratio_ge (inv_polyNorm_pos_and_le_half P).1.le (inv_polyNorm_pos_and_le_half P).2

theorem epDelta_pos (P : MonicIrred Fq) : 0 < epDelta P :=
  (inv_polyNorm_pos_and_le_half P).1.trans_le (inv_polyNorm_le_epDelta P)

theorem epDelta_le (P : MonicIrred Fq) :
    epDelta P ≤ (polyNorm P.1 : ℝ)⁻¹ + (polyNorm P.1 : ℝ)⁻¹ ^ 3 :=
  half_log_ratio_le (inv_polyNorm_pos_and_le_half P).1.le (inv_polyNorm_pos_and_le_half P).2

theorem epDelta_le_two_inv (P : MonicIrred Fq) :
    epDelta P ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ := by
  have h := inv_polyNorm_pos_and_le_half P
  have h1 := epDelta_le P
  have hsq : (polyNorm P.1 : ℝ)⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hcube : (polyNorm P.1 : ℝ)⁻¹ ^ 3 ≤ (polyNorm P.1 : ℝ)⁻¹ := by nlinarith
  linarith

theorem abs_log_one_sub_inv_le (P : MonicIrred Fq) :
    (polyNorm P.1 : ℝ)⁻¹ ≤ -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) ∧
      -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ := by
  have h := inv_polyNorm_pos_and_le_half P
  have hs := one_sub_inv_polyNorm_pos P
  refine ⟨?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos hs]
  · rw [← Real.log_inv]
    calc Real.log ((1 - (polyNorm P.1 : ℝ)⁻¹)⁻¹)
        ≤ (1 - (polyNorm P.1 : ℝ)⁻¹)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
      _ = (polyNorm P.1 : ℝ)⁻¹ / (1 - (polyNorm P.1 : ℝ)⁻¹) := by field_simp [hs.ne']; ring
      _ ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ := by rw [div_le_iff₀ hs]; nlinarith

theorem epMu_add_epDelta (P : MonicIrred Fq) :
    epMu P + epDelta P = -Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hsq : 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 =
      (1 - (polyNorm P.1 : ℝ)⁻¹) * (1 + (polyNorm P.1 : ℝ)⁻¹) := by ring
  rw [epMu_def, epDelta_def, hsq, Real.log_mul h1.ne' h2.ne', Real.log_div h2.ne' h1.ne']
  ring

theorem epMu_sub_epDelta (P : MonicIrred Fq) :
    epMu P - epDelta P = -Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hsq : 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 =
      (1 - (polyNorm P.1 : ℝ)⁻¹) * (1 + (polyNorm P.1 : ℝ)⁻¹) := by ring
  rw [epMu_def, epDelta_def, hsq, Real.log_mul h1.ne' h2.ne', Real.log_div h2.ne' h1.ne']
  ring

theorem EP_eq_mu_delta_cosh (z : ℂ) (P : MonicIrred Fq) :
    EP Fq z P = 1 / ((polyNorm P.1 : ℂ) + 1) +
      ((polyNorm P.1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) *
        Complex.exp ((epMu P : ℂ) * z) * Complex.cosh ((epDelta P : ℂ) * z) := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have h1c : (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have h2c : (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hcp1 : (1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z) =
      Complex.exp (((epMu P : ℂ) + (epDelta P : ℂ)) * z) := by
    have hlog1 : Complex.log ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) =
        (Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) : ℂ) := (Complex.ofReal_log h1.le).symm
    rw [h1c, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'), hlog1,
      show (Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) : ℂ) * (-z) =
        ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) : ℝ) : ℂ) * z by push_cast; ring,
      ← epMu_add_epDelta]
    push_cast; rfl
  have hcp2 : (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z) =
      Complex.exp (((epMu P : ℂ) - (epDelta P : ℂ)) * z) := by
    have hlog2 : Complex.log ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) =
        (Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) : ℂ) := (Complex.ofReal_log h2.le).symm
    rw [h2c, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'), hlog2,
      show (Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) : ℂ) * (-z) =
        ((-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) : ℝ) : ℂ) * z by push_cast; ring,
      ← epMu_sub_epDelta]
    push_cast; rfl
  rw [EP_def, hcp1, hcp2, Complex.cosh]
  have hexp1 : Complex.exp (((epMu P : ℂ) + (epDelta P : ℂ)) * z) =
      Complex.exp ((epMu P : ℂ) * z) * Complex.exp ((epDelta P : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp2 : Complex.exp (((epMu P : ℂ) - (epDelta P : ℂ)) * z) =
      Complex.exp ((epMu P : ℂ) * z) * Complex.exp (-((epDelta P : ℂ) * z)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp1, hexp2]
  have hp1 : (polyNorm P.1 : ℂ) + 1 ≠ 0 := by
    rw [show (polyNorm P.1 : ℂ) + 1 = (((polyNorm P.1 : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (by linarith [two_le_polyNorm_monicIrred_real P])
  field_simp [hp1]

theorem EPReal_eq_mu_delta_cosh (r : ℝ) (P : MonicIrred Fq) :
    EPReal Fq r P = 1 / ((polyNorm P.1 : ℝ) + 1) +
      ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
        Real.exp (epMu P * r) * Real.cosh (epDelta P * r) := by
  have h := congrArg Complex.re (EP_eq_mu_delta_cosh (r : ℂ) P)
  rw [EP_ofReal, Complex.ofReal_re] at h
  refine h.trans ?_
  have hr : ((1 / ((polyNorm P.1 : ℝ) + 1) +
        ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
          Real.exp (epMu P * r) * Real.cosh (epDelta P * r) : ℝ) : ℂ) =
      1 / ((polyNorm P.1 : ℂ) + 1) +
        ((polyNorm P.1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) *
          Complex.exp ((epMu P : ℂ) * (r : ℂ)) * Complex.cosh ((epDelta P : ℂ) * (r : ℂ)) := by
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_exp, Complex.ofReal_cosh]
  rw [← hr, Complex.ofReal_re]

theorem EPPsiReal_eq_mu_delta_cosh (r : ℝ) (P : MonicIrred Fq) :
    EPPsiReal Fq r P = Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) +
      ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
        Real.exp (epMu P * r) * Real.cosh (epDelta P * r) := by
  have hsq := one_sub_inv_sq_polyNorm_pos P
  have hexp : (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ (-r) = Real.exp (2 * epMu P * r) := by
    rw [Real.rpow_def_of_pos hsq, epMu_def]
    congr 1; ring
  rw [EPPsiReal_def, hexp, EPReal_eq_mu_delta_cosh (-r) P, mul_neg (epDelta P) r, Real.cosh_neg]
  have hp1 : 0 < (polyNorm P.1 : ℝ) + 1 := by linarith [two_le_polyNorm_monicIrred_real P]
  have hmul : Real.exp (2 * epMu P * r) * Real.exp (epMu P * (-r)) = Real.exp (epMu P * r) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (2 * epMu P * r) *
        (1 / ((polyNorm P.1 : ℝ) + 1) +
          ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
            Real.exp (epMu P * (-r)) * Real.cosh (epDelta P * r))
      = Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) +
          ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
            (Real.exp (2 * epMu P * r) * Real.exp (epMu P * (-r))) * Real.cosh (epDelta P * r) := by
          ring
    _ = _ := by rw [hmul]

theorem one_le_EPReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : MonicIrred Fq) :
    1 ≤ EPReal Fq r P := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hmu : 1 ≤ Real.exp (epMu P * r) := Real.one_le_exp (mul_nonneg (epMu_pos P).le hr)
  have hcosh : 1 ≤ Real.cosh (epDelta P * r) := Real.one_le_cosh _
  rw [EPReal_eq_mu_delta_cosh]
  have hp1 : 0 < (polyNorm P.1 : ℝ) + 1 := by linarith
  have hprod : 1 ≤ Real.exp (epMu P * r) * Real.cosh (epDelta P * r) :=
    one_le_mul_of_one_le_of_one_le hmu hcosh
  calc (1 : ℝ) = 1 / ((polyNorm P.1 : ℝ) + 1) +
        ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * 1 := by field_simp [hp1.ne']; ring
    _ ≤ 1 / ((polyNorm P.1 : ℝ) + 1) +
        ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
          (Real.exp (epMu P * r) * Real.cosh (epDelta P * r)) := by gcongr
    _ = _ := by ring

theorem one_le_EPPsiReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) (P : MonicIrred Fq) :
    1 ≤ EPPsiReal Fq r P := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hmu2 : 1 ≤ Real.exp (2 * epMu P * r) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg two_pos.le (epMu_pos P).le) hr)
  have hmu : 1 ≤ Real.exp (epMu P * r) := Real.one_le_exp (mul_nonneg (epMu_pos P).le hr)
  have hcosh : 1 ≤ Real.cosh (epDelta P * r) := Real.one_le_cosh _
  rw [EPPsiReal_eq_mu_delta_cosh]
  have hp1 : 0 < (polyNorm P.1 : ℝ) + 1 := by linarith
  have hprod : 1 ≤ Real.exp (epMu P * r) * Real.cosh (epDelta P * r) :=
    one_le_mul_of_one_le_of_one_le hmu hcosh
  calc (1 : ℝ) = 1 / ((polyNorm P.1 : ℝ) + 1) +
        ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) * 1 := by field_simp [hp1.ne']; ring
    _ ≤ Real.exp (2 * epMu P * r) / ((polyNorm P.1 : ℝ) + 1) +
        ((polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)) *
          (Real.exp (epMu P * r) * Real.cosh (epDelta P * r)) := by gcongr
    _ = _ := by ring

theorem norm_EP_le_EPReal (r t : ℝ) (P : MonicIrred Fq) :
    ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ ≤ EPReal Fq r P := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hn1 : ‖(1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖ =
      (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) := by
    have heq : (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos h1]; simp
  have hn2 : ‖(1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖ =
      (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) := by
    have heq : (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos h2]; simp
  have hp1 : 0 < (polyNorm P.1 : ℝ) + 1 := by linarith [two_le_polyNorm_monicIrred_real P]
  have hw0 : ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ = 1 / ((polyNorm P.1 : ℝ) + 1) := by
    rw [show (1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) =
        ((1 / ((polyNorm P.1 : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw : ‖(polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))‖ =
      (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) := by
    rw [show (polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1)) =
        (((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [EP_def, EPReal_def]
  calc ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) +
        ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
          ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) +
            (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)))‖
      ≤ ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ +
          ‖((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
            ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) +
              (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)))‖ :=
        norm_add_le _ _
    _ = ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ +
          ‖(polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))‖ *
            ‖(1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) +
              (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖ := by
        rw [norm_mul]
    _ ≤ ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ +
          ‖(polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))‖ *
            (‖(1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖ +
              ‖(1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖) := by
        gcongr; exact norm_add_le _ _
    _ = _ := by rw [hw0, hw, hn1, hn2]

theorem norm_EPPsi_le_EPPsiReal (r t : ℝ) (P : MonicIrred Fq) :
    ‖EPPsi Fq ((r : ℂ) + (t : ℂ) * Complex.I) P‖ ≤ EPPsiReal Fq r P := by
  have hsq := one_sub_inv_sq_polyNorm_pos P
  have heq : (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) = ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hn : ‖(1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-((r : ℂ) + (t : ℂ) * Complex.I))‖ =
      (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ (-r) := by
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos hsq]; simp
  have hneg : -((r : ℂ) + (t : ℂ) * Complex.I) = ((-r : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [EPPsi_def, EPPsiReal_def, norm_mul, hn, hneg]
  exact mul_le_mul_of_nonneg_left (norm_EP_le_EPReal (-r) (-t) P)
    (Real.rpow_nonneg hsq.le _)

theorem norm_EP_div_EP_sub_one_le (r t : ℝ) (P : MonicIrred Fq) :
    ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P / EP Fq (r : ℂ) P - 1‖ ≤
      2 * |t| / (polyNorm P.1 : ℝ) := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hEP_pos : 0 < EPReal Fq r P := EPReal_pos r P
  have hEP_ne : EP Fq (r : ℂ) P ≠ 0 := by
    rw [EP_ofReal]; exact Complex.ofReal_ne_zero.mpr hEP_pos.ne'
  rw [div_sub_one hEP_ne, norm_div, EP_ofReal, Complex.norm_real, Real.norm_of_nonneg hEP_pos.le]
  have hdiff : EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P - (EPReal Fq r P : ℂ) =
      ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
        (((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) *
            (Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) - 1) +
          ((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) *
            (Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) - 1)) := by
    have h1c : (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    have h2c : (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    have hcp1 : (1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) =
        (((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) *
          Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) := by
      have hlog1 : Complex.log ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) =
          (Real.log (1 - (polyNorm P.1 : ℝ)⁻¹) : ℂ) := (Complex.ofReal_log h1.le).symm
      rw [h1c, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'), hlog1,
        Real.rpow_def_of_pos h1, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hcp2 : (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-((r : ℂ) + (t : ℂ) * Complex.I)) =
        (((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) *
          Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) := by
      have hlog2 : Complex.log ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) =
          (Real.log (1 + (polyNorm P.1 : ℝ)⁻¹) : ℂ) := (Complex.ofReal_log h2.le).symm
      rw [h2c, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2.ne'), hlog2,
        Real.rpow_def_of_pos h2, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [EP_def, EPReal_def, hcp1, hcp2]
    push_cast
    ring
  have hexp_bound : ∀ a : ℝ, ‖Complex.exp (-((t : ℂ) * Complex.I) * (a : ℂ)) - 1‖ ≤ |t| * |a| :=
    fun a => by
      let g : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * Complex.I)
      have hderiv : ∀ u : ℝ, HasDerivAt g (Complex.I * Complex.exp ((u : ℂ) * Complex.I)) u :=
        fun u => by
          have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I u := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I
          simpa [g] using h1.cexp.congr_deriv (by ring)
      have hbound : ∀ u ∈ (Set.univ : Set ℝ), ‖Complex.I * Complex.exp ((u : ℂ) * Complex.I)‖ ≤ 1 :=
        fun u _ => by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
          simp
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ => (hderiv u).hasDerivWithinAt) hbound (convex_univ : Convex ℝ (Set.univ : Set ℝ))
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t * a))
      have hg0 : g 0 = 1 := by simp [g]
      have hgm : g (-t * a) = Complex.exp (-((t : ℂ) * Complex.I) * (a : ℂ)) := by
        dsimp only [g]; congr 1; push_cast; ring
      rw [hg0, hgm, sub_zero, Real.norm_eq_abs, one_mul] at hmvt
      exact hmvt.trans_eq (by rw [neg_mul, abs_neg, abs_mul])
  have ha1 : |Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)| ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ := by
    have hpos := (abs_log_one_sub_inv_le P).1
    have hp := (inv_polyNorm_pos_and_le_half P).1
    rw [abs_of_neg (by linarith)]
    exact (abs_log_one_sub_inv_le P).2
  have ha2 : |Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)| ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ := by
    have hpos := (inv_polyNorm_pos_and_le_half P).1
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact (Real.log_le_sub_one_of_pos h2).trans (by linarith)
  have hw_norm : ‖(polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))‖ =
      (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) := by
    rw [show (polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1)) =
        (((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1r : 0 ≤ (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) := Real.rpow_nonneg h1.le _
  have h2r : 0 ≤ (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) := Real.rpow_nonneg h2.le _
  have hnum_le : ‖EP Fq ((r : ℂ) + (t : ℂ) * Complex.I) P - (EPReal Fq r P : ℂ)‖ ≤
      EPReal Fq r P * (2 * |t| / (polyNorm P.1 : ℝ)) := by
    rw [hdiff, norm_mul, hw_norm]
    have hbr : ‖(((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) *
          (Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) - 1) +
        (((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) *
          (Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) - 1)‖ ≤
        ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) *
          (2 * |t| / (polyNorm P.1 : ℝ)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h1r, Real.norm_of_nonneg h2r]
      have hb1 := hexp_bound (Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))
      have hb2 := hexp_bound (Real.log (1 + (polyNorm P.1 : ℝ)⁻¹))
      have hbd1 : |t| * |Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)| ≤
          2 * |t| / (polyNorm P.1 : ℝ) := by
        calc |t| * |Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)| ≤ |t| * (2 * (polyNorm P.1 : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left ha1 (abs_nonneg t)
          _ = 2 * |t| / (polyNorm P.1 : ℝ) := by rw [div_eq_mul_inv]; ring
      have hbd2 : |t| * |Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)| ≤
          2 * |t| / (polyNorm P.1 : ℝ) := by
        calc |t| * |Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)| ≤ |t| * (2 * (polyNorm P.1 : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left ha2 (abs_nonneg t)
          _ = 2 * |t| / (polyNorm P.1 : ℝ) := by rw [div_eq_mul_inv]; ring
      nlinarith
    have hcoeff : ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
        ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) ≤
          EPReal Fq r P := by
      rw [EPReal_def]
      linarith [show (0 : ℝ) ≤ 1 / ((polyNorm P.1 : ℝ) + 1) by positivity]
    calc ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
          ‖(((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) *
              (Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) - 1) +
            (((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) *
              (Complex.exp (-((t : ℂ) * Complex.I) * Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) - 1)‖
        ≤ ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
            (((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) *
              (2 * |t| / (polyNorm P.1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = (((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
            ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))) *
              (2 * |t| / (polyNorm P.1 : ℝ)) := by ring
      _ ≤ EPReal Fq r P * (2 * |t| / (polyNorm P.1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  exact (div_le_iff₀ hEP_pos).mpr (hnum_le.trans_eq (mul_comm _ _))

theorem norm_EP_ge_sub_one_div {z : ℂ} (hz : 2 ≤ z.re) (P : MonicIrred Fq) :
    (z.re - 1) / ((polyNorm P.1 : ℝ) + 1) ≤ ‖EP Fq z P‖ := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hp1 : 0 < (polyNorm P.1 : ℝ) + 1 := by linarith
  have hn1 : ‖(1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z)‖ = (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) := by
    have heq : (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos h1, Complex.neg_re]
  have hn2 : ‖(1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z)‖ = (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) := by
    have heq : (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq, Complex.norm_cpow_eq_rpow_re_of_pos h2, Complex.neg_re]
  have hdiff_rpow : 2 * z.re * (polyNorm P.1 : ℝ)⁻¹ ≤
      (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) - (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) := by
    have hcont : ContinuousOn
        (fun x : ℝ => (1 - x) ^ (-z.re) - (1 + x) ^ (-z.re) - 2 * z.re * x)
        (Set.Icc 0 (1 / 2)) := by
      intro x hx
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hx2 : 0 < 1 + x := by linarith [hx.1]
      exact (((Real.continuousAt_rpow_const (1 - x) (-z.re) (Or.inl hx1.ne')).comp
        (continuousAt_id.neg.const_add 1)).sub
        ((Real.continuousAt_rpow_const (1 + x) (-z.re) (Or.inl hx2.ne')).comp
          (continuousAt_id.const_add 1))).sub
        (continuousAt_id.const_mul (2 * z.re)) |>.continuousWithinAt
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt
        (fun u : ℝ => (1 - u) ^ (-z.re) - (1 + u) ^ (-z.re) - 2 * z.re * u)
        (z.re * ((1 - x) ^ (-z.re - 1) + (1 + x) ^ (-z.re - 1) - 2)) x := fun x hx => by
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      have hx2 : 0 < 1 + x := by linarith [hx.1]
      have hd1 : HasDerivAt (fun u : ℝ => (1 - u) ^ (-z.re))
          ((-1) * (-z.re) * (1 - x) ^ (-z.re - 1)) x :=
        ((hasDerivAt_id x).neg.const_add 1).rpow_const (Or.inl hx1.ne')
      have hd2 : HasDerivAt (fun u : ℝ => (1 + u) ^ (-z.re))
          (1 * (-z.re) * (1 + x) ^ (-z.re - 1)) x :=
        ((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hx2.ne')
      refine ((hd1.sub hd2).sub ((hasDerivAt_id x).const_mul (2 * z.re))).congr_deriv ?_
      ring
    have hm : MonotoneOn
        (fun u : ℝ => (1 - u) ^ (-z.re) - (1 + u) ^ (-z.re) - 2 * z.re * u)
        (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
        (fun x hx => (hd x (by simpa [interior_Icc] using hx)).differentiableAt
          |>.differentiableWithinAt)
        fun x hx => by
          have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
          rw [(hd x hx').deriv]
          have h1x : 0 < 1 - x := by linarith [hx'.2]
          have h2x : 0 < 1 + x := by linarith [hx'.1]
          have hprod : (1 - x) * (1 + x) ≤ 1 := by nlinarith [hx'.1, hx'.2]
          have hmul : 1 ≤ (1 - x) ^ (-z.re - 1) * (1 + x) ^ (-z.re - 1) := by
            rw [← Real.mul_rpow h1x.le h2x.le]
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos h1x h2x) hprod (by linarith)
          have ha : 0 ≤ (1 - x) ^ (-z.re - 1) := Real.rpow_nonneg h1x.le _
          have hb : 0 ≤ (1 + x) ^ (-z.re - 1) := Real.rpow_nonneg h2x.le _
          have hsq : (2 : ℝ) ^ 2 ≤ ((1 - x) ^ (-z.re - 1) + (1 + x) ^ (-z.re - 1)) ^ 2 := by
            nlinarith [sq_nonneg ((1 - x) ^ (-z.re - 1) - (1 + x) ^ (-z.re - 1))]
          have hge2 : 2 ≤ (1 - x) ^ (-z.re - 1) + (1 + x) ^ (-z.re - 1) :=
            le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
          exact mul_nonneg (by linarith) (by linarith)
    have h0 := hm (by simp : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
      ⟨(inv_polyNorm_pos_and_le_half P).1.le, (inv_polyNorm_pos_and_le_half P).2⟩
      (inv_polyNorm_pos_and_le_half P).1.le
    norm_num at h0
    linarith
  have hw0 : ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ = 1 / ((polyNorm P.1 : ℝ) + 1) := by
    rw [show (1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) =
        ((1 / ((polyNorm P.1 : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw : ‖(polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))‖ =
      (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) := by
    rw [show (polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1)) =
        (((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hmain : (z.re - 1) / ((polyNorm P.1 : ℝ) + 1) ≤
      ‖((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
          (((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z)) + ((1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z)))‖ -
        ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ := by
    have htri : (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) - (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) ≤
        ‖(1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z) + (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z)‖ := by
      rw [← hn1, ← hn2]
      have := abs_norm_sub_norm_le ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z))
        (-((1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z)))
      rw [norm_neg, sub_neg_eq_add] at this
      exact (le_abs_self _).trans this
    rw [norm_mul, hw, hw0]
    calc (z.re - 1) / ((polyNorm P.1 : ℝ) + 1)
        = ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
            (2 * z.re * (polyNorm P.1 : ℝ)⁻¹) - 1 / ((polyNorm P.1 : ℝ) + 1) := by
          have hp0 : (polyNorm P.1 : ℝ) ≠ 0 := by linarith
          field_simp [hp0, hp1.ne']
      _ ≤ ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
            ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re) - (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-z.re)) -
          1 / ((polyNorm P.1 : ℝ) + 1) := by gcongr
      _ ≤ _ := by gcongr
  rw [EP_def]
  calc (z.re - 1) / ((polyNorm P.1 : ℝ) + 1)
      ≤ ‖((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
            ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z) + (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z))‖ -
          ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)‖ := hmain
    _ ≤ ‖(1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) +
          ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
            ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z) + (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z))‖ := by
        have := norm_add_le
          ((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) +
            ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
              ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z) + (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z)))
          (-((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)))
        simp only [add_neg_cancel_comm, norm_neg] at this
        linarith

theorem EP_ne_zero_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) (P : MonicIrred Fq) :
    EP Fq z P ≠ 0 := by
  intro h0
  have h := norm_EP_ge_sub_one_div hz P
  rw [h0, norm_zero] at h
  have hp1 : 0 < (polyNorm P.1 : ℝ) + 1 := by linarith [two_le_polyNorm_monicIrred_real P]
  have hpos : 0 < (z.re - 1) / ((polyNorm P.1 : ℝ) + 1) := div_pos (by linarith) hp1
  linarith

end BasicLocalBounds

end LocalFactors

/-! ### 2. Euler Product for `\zeta_q(2)` and Lower-Tail Moment Formula -/

section ZetaTwoProduct

variable {Fq : Type*} [Field Fq] [Finite Fq]

private lemma inv_one_sub_inv_sq_eq_tsum (P : MonicIrred Fq) :
    (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ = ∑' k : ℕ, ((polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ k := by
  have hlt : (polyNorm P.1 : ℝ)⁻¹ ^ 2 < 1 := by
    have h := inv_polyNorm_pos_and_le_half P; nlinarith
  exact (hasSum_geometric_of_lt_one (sq_nonneg _) hlt).tsum_eq.symm

private lemma summable_inv_one_sub_inv_sq_sub_one :
    Summable (fun P : MonicIrred Fq => |(1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1|) := by
  have hle : ∀ P : MonicIrred Fq,
      |(1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1| ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := fun P => by
    have h := inv_polyNorm_pos_and_le_half P
    have hs := one_sub_inv_sq_polyNorm_pos P
    have hnn : 0 ≤ (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1 := by
      rw [sub_nonneg, one_le_inv₀ hs]; nlinarith
    rw [abs_of_nonneg hnn]
    have h34 : 3 / 4 ≤ 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by nlinarith
    have heq : (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1 =
        (polyNorm P.1 : ℝ)⁻¹ ^ 2 / (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
      rw [inv_eq_one_div, div_sub_one hs.ne']; ring
    rw [heq, div_le_iff₀ hs]
    nlinarith [sq_nonneg (polyNorm P.1 : ℝ)⁻¹]
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle
    ((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left 2)

theorem multipliable_inv_one_sub_inv_sq :
    Multipliable (fun P : MonicIrred Fq => (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹) := by
  have h : (fun P : MonicIrred Fq => (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹) =
      fun P => 1 + ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1) := funext fun P => by ring
  rw [h]
  exact multipliable_one_add_of_summable summable_inv_one_sub_inv_sq_sub_one

private noncomputable def monicFactorsSupported [DecidableEq Fq]
    (s : Finset (MonicIrred Fq)) : Set {f : Fq[X] // f.Monic} :=
  {f | ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors f.1).toFinset,
    ∃ hP : P.Monic ∧ Irreducible P, ⟨P, hP⟩ ∈ s}

private noncomputable def invSqTerm (f : {f : Fq[X] // f.Monic}) : ℝ :=
  (polyNorm f.1 : ℝ)⁻¹ ^ 2

private lemma summable_invSqTerm : Summable (invSqTerm (Fq := Fq)) := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
  have hq_inv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable (fun d : ℕ => q⁻¹ ^ d) :=
    summable_geometric_of_lt_one (by positivity) hq_inv
  refine summable_of_sum_le (c := ∑' d : ℕ, q⁻¹ ^ d) (fun _ => by
    dsimp only [invSqTerm]; positivity) fun s => ?_
  let M : ℕ := s.sup (fun f => f.1.natDegree)
  let S0 : Finset Fq[X] := (Finset.range (M + 1)).biUnion (monicPolysOfNatDegree Fq)
  let T : Finset {f : Fq[X] // f.Monic} := S0.subtype (fun f : Fq[X] => f.Monic)
  have hsT : s ⊆ T := by
    intro f hf
    rw [Finset.mem_subtype]
    exact Finset.mem_biUnion.mpr ⟨f.1.natDegree, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun g : {f : Fq[X] // f.Monic} => g.1.natDegree) hf)),
      (mem_monicPolysOfNatDegree _).mpr ⟨f.2, rfl⟩⟩
  have hT_le : ∑ f ∈ T, invSqTerm f ≤ ∑ d ∈ Finset.range (M + 1), q⁻¹ ^ d := by
    have hbij : ∑ f ∈ T, invSqTerm f =
        ∑ d ∈ Finset.range (M + 1), ∑ f ∈ monicPolysOfNatDegree Fq d, (polyNorm f : ℝ)⁻¹ ^ 2 := by
      have hdisj : (Finset.range (M + 1) : Set ℕ).PairwiseDisjoint (monicPolysOfNatDegree Fq) := by
        intro a _ b _ hab
        change Disjoint (monicPolysOfNatDegree Fq a) (monicPolysOfNatDegree Fq b)
        rw [Finset.disjoint_left]
        intro f hfa hfb
        exact hab (((mem_monicPolysOfNatDegree a).mp hfa).2.symm.trans
          ((mem_monicPolysOfNatDegree b).mp hfb).2)
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_bij (fun f _ => f.1) (fun f hf => (Finset.mem_subtype.mp hf))
        (fun a _ b _ hab => Subtype.ext hab)
        (fun p hp => ⟨⟨p, by
          obtain ⟨d, _, hpd⟩ := Finset.mem_biUnion.mp hp
          exact ((mem_monicPolysOfNatDegree d).mp hpd).1⟩,
          Finset.mem_subtype.mpr hp, rfl⟩) (fun _ _ => rfl)
    rw [hbij]
    refine Finset.sum_le_sum fun d _ => ?_
    have hterm : ∀ f ∈ monicPolysOfNatDegree Fq d,
        (polyNorm f : ℝ)⁻¹ ^ 2 = (q ^ d)⁻¹ ^ 2 := fun f hf => by
      obtain ⟨hfmon, hfd⟩ := (mem_monicPolysOfNatDegree d).mp hf
      rw [polyNorm_of_ne_zero hfmon.ne_zero, hfd]
      push_cast; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicPolysOfNatDegree, nsmul_eq_mul]
    push_cast
    have hqd : q ^ d ≠ 0 := by positivity
    rw [inv_pow, inv_pow, ← pow_mul, show d * 2 = d + d by omega, pow_add]
    field_simp [hqd]; exact le_rfl
  calc ∑ f ∈ s, invSqTerm f ≤ ∑ f ∈ T, invSqTerm f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsT fun _ _ _ => by
          dsimp only [invSqTerm]; positivity
    _ ≤ ∑ d ∈ Finset.range (M + 1), q⁻¹ ^ d := hT_le
    _ ≤ ∑' d : ℕ, q⁻¹ ^ d := hgeom.sum_le_tsum _ fun _ _ => by positivity

private lemma prod_monicIrredUpTo_inv_one_sub_inv_sq [DecidableEq Fq] (M : ℕ) :
    ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ =
      ∑' f : monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M), invSqTerm f.1 := by
  classical
  have hind : ∀ s : Finset (MonicIrred Fq),
      ∏ P ∈ s, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ =
        ∑' f : monicFactorsSupported (Fq := Fq) s, invSqTerm f.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hsub : monicFactorsSupported (Fq := Fq) ∅ = {⟨1, monic_one⟩} := by
        ext ⟨f, hf⟩
        simp only [monicFactorsSupported, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Subtype.mk.injEq, Finset.notMem_empty, exists_false, imp_false]
        constructor
        · intro h
          have hnf : UniqueFactorizationMonoid.normalizedFactors f = 0 := by
            by_contra hne
            obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hne
            exact h P (Multiset.mem_toFinset.mpr hP)
          have hassoc : Associated (1 : Fq[X]) f := by
            have hp := UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
            rwa [hnf, Multiset.prod_zero] at hp
          exact (eq_of_monic_of_associated monic_one hf hassoc).symm
        · rintro rfl P hP; simp at hP
      have h1_mem : (⟨1, monic_one⟩ : {f : Fq[X] // f.Monic}) ∈
          monicFactorsSupported (Fq := Fq) ∅ := by rw [hsub]; rfl
      have hss : Subsingleton (monicFactorsSupported (Fq := Fq) ∅) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
        rw [hsub, Set.mem_singleton_iff] at ha hb
        exact Subtype.ext (ha.trans hb.symm)⟩
      rw [Finset.prod_empty, tsum_eq_single ⟨⟨1, monic_one⟩, h1_mem⟩
        (fun b hb => absurd (Subsingleton.elim b _) hb)]
      simp [invSqTerm]
    | @insert P s hPs ih =>
      rw [Finset.prod_insert hPs, ih, inv_one_sub_inv_sq_eq_tsum P]
      have hs1 : Summable (fun k : ℕ => ((polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ k) :=
        summable_geometric_of_lt_one (sq_nonneg _) (by
          have h := inv_polyNorm_pos_and_le_half P; nlinarith)
      have hs2 : Summable (fun f : monicFactorsSupported (Fq := Fq) s => invSqTerm f.1) :=
        summable_invSqTerm.subtype _
      let e : ℕ × monicFactorsSupported (Fq := Fq) s ≃
          monicFactorsSupported (Fq := Fq) (insert P s) := by
        refine Equiv.ofBijective (fun ⟨k, ⟨g, hg⟩⟩ => ⟨⟨P.1 ^ k * g.1, (P.2.1.pow k).mul g.2⟩,
          fun Q hQ => ?_⟩) ⟨?_, ?_⟩
        · rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero g.2.ne_zero,
            Multiset.toFinset_add, Finset.mem_union] at hQ
          rcases hQ with hQk | hQg
          · cases k with
            | zero => simp at hQk
            | succ k =>
              have hnf : UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1)) =
                  (k + 1) • ({P.1} : Multiset Fq[X]) := by
                rw [UniqueFactorizationMonoid.normalizedFactors_pow,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
                  P.2.1.normalize_eq_self]
              rw [hnf, Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k),
                Multiset.toFinset_singleton, Finset.mem_singleton] at hQk
              subst hQk; exact ⟨P.2, Finset.mem_insert_self P s⟩
          · obtain ⟨hQ, hQs⟩ := hg Q hQg
            exact ⟨hQ, Finset.mem_insert_of_mem hQs⟩
        · rintro ⟨k₁, ⟨g₁, hg₁⟩⟩ ⟨k₂, ⟨g₂, hg₂⟩⟩ heq
          have hmul : P.1 ^ k₁ * g₁.1 = P.1 ^ k₂ * g₂.1 := congrArg (fun x => x.1.1) heq
          have hP_not : ∀ {g : {f : Fq[X] // f.Monic}}, g ∈ monicFactorsSupported (Fq := Fq) s →
              P.1 ∉ UniqueFactorizationMonoid.normalizedFactors g.1 := fun {g} hg hPg => by
            obtain ⟨hP', hPs'⟩ := hg P.1 (Multiset.mem_toFinset.mpr hPg)
            exact hPs ((show (⟨P.1, hP'⟩ : MonicIrred Fq) = P from Subtype.ext rfl) ▸ hPs')
          have hcnt : ∀ k (g : {f : Fq[X] // f.Monic}),
              g ∈ monicFactorsSupported (Fq := Fq) s →
              (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ k * g.1)).count P.1 = k :=
            fun k g hg => by
              rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero
                g.2.ne_zero, Multiset.count_add, Multiset.count_eq_zero.mpr (hP_not hg), add_zero,
                UniqueFactorizationMonoid.normalizedFactors_pow,
                UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
                P.2.1.normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton_self,
                mul_one]
          have hk : k₁ = k₂ := by
            have hc := congrArg (fun p : Fq[X] =>
              (UniqueFactorizationMonoid.normalizedFactors p).count P.1) hmul
            rwa [hcnt k₁ g₁ hg₁, hcnt k₂ g₂ hg₂] at hc
          subst hk
          have hg_eq : g₁ = g₂ := Subtype.ext (mul_left_cancel₀ (P.2.1.pow k₁).ne_zero hmul)
          subst hg_eq; rfl
        · rintro ⟨⟨f, hf⟩, hf_mem⟩
          let k := (UniqueFactorizationMonoid.normalizedFactors f).count P.1
          have hdvd : P.1 ^ k ∣ f := by
            have h1 : P.1 ^ k ∣ (UniqueFactorizationMonoid.normalizedFactors f).prod := by
              rw [← Multiset.prod_replicate]
              exact Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr fun a => by
                rw [Multiset.count_replicate]; split_ifs with h
                · subst h; exact le_rfl
                · exact Nat.zero_le _)
            exact h1.trans (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero).dvd
          obtain ⟨g, hfg⟩ := hdvd
          have hg_mon : g.Monic := (P.2.1.pow k).of_mul_monic_left (hfg ▸ hf)
          have hg_mem : (⟨g, hg_mon⟩ : {f : Fq[X] // f.Monic}) ∈
              monicFactorsSupported (Fq := Fq) s := by
            intro Q hQ
            have hQf : Q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
              rw [hfg, UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero
                hg_mon.ne_zero, Multiset.toFinset_add, Finset.mem_union]
              exact Or.inr hQ
            obtain ⟨hQ', hQ_ins⟩ := hf_mem Q hQf
            rcases Finset.mem_insert.mp hQ_ins with hQP | hQs
            · have hQP1 : Q = P.1 := congrArg Subtype.val hQP
              subst hQP1
              have hc : (UniqueFactorizationMonoid.normalizedFactors f).count P.1 =
                  k + (UniqueFactorizationMonoid.normalizedFactors g).count P.1 := by
                nth_rw 1 [hfg]
                rw [UniqueFactorizationMonoid.normalizedFactors_mul (P.2.1.pow k).ne_zero
                  hg_mon.ne_zero, Multiset.count_add,
                  UniqueFactorizationMonoid.normalizedFactors_pow,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2,
                  P.2.1.normalize_eq_self, Multiset.count_nsmul, Multiset.count_singleton_self,
                  mul_one]
              have hzero : (UniqueFactorizationMonoid.normalizedFactors g).count P.1 = 0 := by omega
              exact absurd (Multiset.mem_toFinset.mp hQ) (Multiset.count_eq_zero.mp hzero)
            · exact ⟨hQ', hQs⟩
          exact ⟨⟨k, ⟨⟨g, hg_mon⟩, hg_mem⟩⟩, Subtype.ext (Subtype.ext hfg.symm)⟩
      have he_eq : ∀ x : ℕ × monicFactorsSupported (Fq := Fq) s,
          ((polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ x.1 * invSqTerm x.2.1 = invSqTerm (e x).1 := by
        rintro ⟨k, ⟨g, hg⟩⟩
        have he1 : (e (k, ⟨g, hg⟩)).1.1 = P.1 ^ k * g.1 := rfl
        rw [invSqTerm, invSqTerm, he1, polyNorm_mul, polyNorm_pow]
        push_cast; ring
      have hsprod : Summable (fun x : ℕ × monicFactorsSupported (Fq := Fq) s =>
          ((polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ x.1 * invSqTerm x.2.1) := by
        rw [show (fun x : ℕ × monicFactorsSupported (Fq := Fq) s =>
            ((polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ x.1 * invSqTerm x.2.1) =
            fun x => invSqTerm (e x).1 from funext he_eq]
        exact e.summable_iff.mpr (summable_invSqTerm.subtype _)
      rw [hs1.tsum_mul_tsum hs2 hsprod, show (fun x : ℕ × monicFactorsSupported (Fq := Fq) s =>
          ((polyNorm P.1 : ℝ)⁻¹ ^ 2) ^ x.1 * invSqTerm x.2.1) =
          fun x => invSqTerm (e x).1 from funext he_eq]
      exact e.tsum_eq (fun y => invSqTerm y.1)
  exact hind (monicIrredUpTo Fq M)

theorem tprod_one_sub_inv_sq_eq_zetaPolyAtTwo :
    ∏' P : MonicIrred Fq, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ = zetaPolyAtTwo Fq := by
  classical
  have h1 : Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
      atTop (𝓝 (∏' P : MonicIrred Fq, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)) :=
    multipliable_inv_one_sub_inv_sq.hasProd.comp tendsto_monicIrredUpTo
  have h2 : Tendsto (fun M => ∑' f : monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M),
      invSqTerm f.1) atTop (𝓝 (∑' f : {f : Fq[X] // f.Monic}, invSqTerm f)) := by
    have hev : ∀ M : ℕ, (∑' f : monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M),
        invSqTerm f.1) =
        ∑' f : {f : Fq[X] // f.Monic},
          (monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M)).indicator invSqTerm f :=
      fun M => tsum_subtype (monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M)) invSqTerm
    simp_rw [hev]
    refine tendsto_tsum_of_dominated_convergence summable_invSqTerm (fun f => ?_)
      (Eventually.of_forall fun M f => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop f.1.natDegree] with M hM
      have hf_mem : f ∈ monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M) := by
        intro P hP
        have hm := Multiset.mem_toFinset.mp hP
        have hPm : P.Monic := (normalize_eq_self_iff_monic
          (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hm)).mp
          (UniqueFactorizationMonoid.normalize_normalized_factor P hm)
        have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hm
        have hdvd : P ∣ f.1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm
        have hdeg : P.natDegree ≤ f.1.natDegree := natDegree_le_of_dvd hdvd f.2.ne_zero
        exact ⟨⟨hPm, hPi⟩, (mem_monicIrredUpTo M).mpr (hdeg.trans hM)⟩
      exact (Set.indicator_of_mem hf_mem _).symm
    · rw [Real.norm_of_nonneg (Set.indicator_apply_nonneg fun _ => by
        dsimp only [invSqTerm]; positivity)]
      by_cases hmem : f ∈ monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M)
      · simp [hmem]
      · simp only [hmem, not_false_eq_true, Set.indicator_of_notMem]
        dsimp only [invSqTerm]; positivity
  have htsum_eq : ∑' f : {f : Fq[X] // f.Monic}, invSqTerm f = zetaPolyAtTwo Fq := by
    set q : ℝ := (Nat.card Fq : ℝ)
    have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real
    have hq_inv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hdecomp : ∑' f : {f : Fq[X] // f.Monic}, invSqTerm f =
        ∑' d : ℕ, q⁻¹ ^ d := by
      let deg : {f : Fq[X] // f.Monic} → ℕ := fun f => f.1.natDegree
      have hfib : ∑' f : {f : Fq[X] // f.Monic}, invSqTerm f =
          ∑' d : ℕ, ∑' f : {f : {f : Fq[X] // f.Monic} // f.1.natDegree = d}, invSqTerm f.1 :=
        (summable_invSqTerm.hasSum.tsum_fiberwise deg).tsum_eq.symm
      rw [hfib]
      refine tsum_congr fun d => ?_
      let F : {f : {f : Fq[X] // f.Monic} // f.1.natDegree = d} ≃
          monicPolysOfNatDegree Fq d :=
        { toFun := fun f => ⟨f.1.1, (mem_monicPolysOfNatDegree d).mpr ⟨f.1.2, f.2⟩⟩
          invFun := fun f => ⟨⟨f.1, ((mem_monicPolysOfNatDegree d).mp f.2).1⟩,
            ((mem_monicPolysOfNatDegree d).mp f.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← F.symm.tsum_eq (fun f : {f : {f : Fq[X] // f.Monic} // f.1.natDegree = d} =>
        invSqTerm f.1), tsum_fintype]
      have hterm : ∀ f : monicPolysOfNatDegree Fq d, invSqTerm (F.symm f).1 = (q ^ d)⁻¹ ^ 2 :=
        fun f => by
          obtain ⟨hmon, hd⟩ := (mem_monicPolysOfNatDegree d).mp f.2
          have hval : (F.symm f).1.1 = f.1 := rfl
          dsimp only [invSqTerm]
          rw [hval, polyNorm_of_ne_zero hmon.ne_zero, hd]
          push_cast; rfl
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        card_monicPolysOfNatDegree, nsmul_eq_mul]
      dsimp only [q]; push_cast
      have hqd : (Nat.card Fq : ℝ) ^ d ≠ 0 := by positivity
      rw [inv_pow, inv_pow, ← pow_mul, show d * 2 = d + d by omega, pow_add]
      field_simp [hqd]
    rw [hdecomp, (hasSum_geometric_of_lt_one (by positivity) hq_inv).tsum_eq, zetaPolyAtTwo_def]
  have h12 : Tendsto (fun M => ∑' f : monicFactorsSupported (Fq := Fq) (monicIrredUpTo Fq M),
      invSqTerm f.1) atTop (𝓝 (∏' P : MonicIrred Fq, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)) := by
    refine h1.congr fun M => ?_
    exact prod_monicIrredUpTo_inv_one_sub_inv_sq M
  exact (tendsto_nhds_unique h12 h2).trans htsum_eq

theorem zetaPolyAtTwo_pos : 0 < zetaPolyAtTwo Fq := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real
  rw [zetaPolyAtTwo_def]
  have h1 : (0 : ℝ) < 1 - (Nat.card Fq : ℝ)⁻¹ := by
    have : (Nat.card Fq : ℝ)⁻¹ ≤ 1 / 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq2
    linarith
  positivity

private lemma multipliable_one_sub_inv_sq_cpow (z : ℂ) :
    Multipliable (fun P : MonicIrred Fq => (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z)) := by
  have hnorm : Summable (fun P : MonicIrred Fq =>
      ‖(1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) - 1‖) := by
    let C : ℝ := max (4 * ‖z‖) (2 * ‖z‖ * (Real.exp (|z.re| / 2) + 1))
    have hle : ∀ P : MonicIrred Fq,
        ‖(1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) - 1‖ ≤ C * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := fun P => by
      have hs := one_sub_inv_sq_polyNorm_pos P
      have heq : (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) = ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [heq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
        ← Complex.ofReal_log hs.le]
      set w : ℂ := -z * (Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) : ℂ)
      have h := inv_polyNorm_pos_and_le_half P
      have hlt : 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 < 1 := by nlinarith
      have hden : 3 / 4 ≤ 1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by nlinarith
      have hlog_le : |Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)| ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
        rw [abs_of_neg (Real.log_neg hs hlt), ← Real.log_inv]
        calc Real.log ((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹)
            ≤ (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
          _ = (polyNorm P.1 : ℝ)⁻¹ ^ 2 / (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
              rw [inv_eq_one_div, div_sub_one hs.ne']; ring
          _ ≤ 2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
              rw [div_le_iff₀ hs]; nlinarith [sq_nonneg (polyNorm P.1 : ℝ)⁻¹]
      have hw_norm : ‖w‖ ≤ ‖z‖ * (2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hlog_le (norm_nonneg z)
      rw [show (Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) : ℂ) * (-z) = w by dsimp only [w]; ring]
      by_cases hw1 : ‖w‖ ≤ 1
      · calc ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
          _ ≤ 2 * (‖z‖ * (2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2)) := by gcongr
          _ = (4 * ‖z‖) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
          _ ≤ C * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by gcongr; exact le_max_left _ _
      · have hw_gt : 1 < ‖w‖ := lt_of_not_ge hw1
        have hp_gt : 1 ≤ 2 * ‖z‖ * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by linarith
        have hre : w.re ≤ |z.re| / 2 := by
          have hw_eq : w.re = -z.re * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
            simp [w]
          rw [hw_eq]
          calc -z.re * Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)
              ≤ |z.re| * |Real.log (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)| := by
                rw [← abs_neg z.re]; exact le_abs_self _ |>.trans (by rw [abs_mul])
            _ ≤ |z.re| * (2 * (polyNorm P.1 : ℝ)⁻¹ ^ 2) :=
                mul_le_mul_of_nonneg_left hlog_le (abs_nonneg _)
            _ ≤ |z.re| * (1 / 2) := by
                gcongr; nlinarith
            _ = |z.re| / 2 := by ring
        calc ‖Complex.exp w - 1‖ ≤ ‖Complex.exp w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp w.re + 1 := by rw [Complex.norm_exp, norm_one]
          _ ≤ Real.exp (|z.re| / 2) + 1 := by gcongr
          _ = 1 * (Real.exp (|z.re| / 2) + 1) := (one_mul _).symm
          _ ≤ (2 * ‖z‖ * (polyNorm P.1 : ℝ)⁻¹ ^ 2) * (Real.exp (|z.re| / 2) + 1) := by gcongr
          _ = (2 * ‖z‖ * (Real.exp (|z.re| / 2) + 1)) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring
          _ ≤ C * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by gcongr; exact le_max_right _ _
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
      ((summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left C)
  rw [show (fun P : MonicIrred Fq => (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z)) =
      fun P => 1 + ((1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) - 1) from funext fun P => by ring]
  exact multipliable_one_add_of_summable hnorm

theorem tprod_one_sub_inv_sq_cpow_eq (z : ℂ) :
    ∏' P : MonicIrred Fq, (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) =
      (zetaPolyAtTwo Fq : ℂ) ^ z := by
  classical
  have hmulti := multipliable_one_sub_inv_sq_cpow (Fq := Fq) z
  have ht1 : Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z))
      atTop (𝓝 (∏' P : MonicIrred Fq, (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z))) :=
    hmulti.hasProd.comp tendsto_monicIrredUpTo
  have ht2 : Tendsto (fun M =>
      ((∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ : ℝ) : ℂ) ^ z)
      atTop (𝓝 ((zetaPolyAtTwo Fq : ℂ) ^ z)) := by
    have hbase : Tendsto (fun M =>
        ((∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 (zetaPolyAtTwo Fq : ℂ)) := by
      rw [← tprod_one_sub_inv_sq_eq_zetaPolyAtTwo (Fq := Fq)]
      exact (Complex.continuous_ofReal.continuousAt.tendsto).comp
        ((multipliable_inv_one_sub_inv_sq (Fq := Fq)).hasProd.comp tendsto_monicIrredUpTo)
    have hc : ContinuousAt (fun w : ℂ => w ^ z) (zetaPolyAtTwo Fq : ℂ) :=
      continuousAt_cpow_const (Or.inl (by
        have := zetaPolyAtTwo_pos (Fq := Fq); exact_mod_cast this))
    exact hc.tendsto.comp hbase
  have heq : ∀ M : ℕ, ∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℂ)⁻¹ ^ 2) ^ (-z) =
      ((∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ : ℝ) : ℂ) ^ z := fun M => by
    have hprod : ((∏ P ∈ monicIrredUpTo Fq M, (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ : ℝ) : ℂ) ^ z =
        ∏ P ∈ monicIrredUpTo Fq M, (((1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ : ℝ) : ℂ) ^ z := by
      induction (monicIrredUpTo Fq M) using Finset.induction_on with
      | empty => simp
      | @insert P s hPs ih =>
        rw [Finset.prod_insert hPs, Finset.prod_insert hPs, Complex.ofReal_mul]
        have hp1 : 0 ≤ (1 - (polyNorm P.1 : ℝ)⁻¹ ^ 2)⁻¹ :=
          inv_nonneg.mpr (one_sub_inv_sq_polyNorm_pos P).le
        have hps : 0 ≤ ∏ Q ∈ s, (1 - (polyNorm Q.1 : ℝ)⁻¹ ^ 2)⁻¹ :=
          Finset.prod_nonneg fun Q _ => inv_nonneg.mpr (one_sub_inv_sq_polyNorm_pos Q).le
        rw [Complex.mul_cpow_ofReal_nonneg hp1 hps, ih]
    rw [hprod]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hs := one_sub_inv_sq_polyNorm_pos P
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hs.le, Complex.cpow_neg]
    push_cast; rfl
  refine tendsto_nhds_unique ht1 (ht2.congr fun M => (heq M).symm)

theorem integral_zetaPolyAtTwo_div_L1Model_cpow_eq_tprod (z : ℂ) :
    ∫ ω, ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z ∂(randSpaceMeasure Fq) =
      ∏' P : MonicIrred Fq, EPPsi Fq z P := by
  have hfun : (fun ω : RandOmega Fq => ((zetaPolyAtTwo Fq / L1Model (Fq := Fq) ω : ℝ) : ℂ) ^ z) =
      fun ω => (zetaPolyAtTwo Fq : ℂ) ^ z * (L1Model (Fq := Fq) ω : ℂ) ^ (-z) := funext fun ω => by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      zetaPolyAtTwo_pos.le (inv_nonneg.mpr (L1Model_pos ω).le), Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg (L1Model_pos ω).le, Complex.cpow_neg]
  rw [hfun, integral_const_mul, integral_L1Model_cpow_eq_tprod (-z),
    ← tprod_one_sub_inv_sq_cpow_eq z]
  exact ((multipliable_one_sub_inv_sq_cpow (Fq := Fq) z).tprod_mul
    (multipliable_EP (-z))).symm

end ZetaTwoProduct

/-! ### 3. Real Log-MGF `curlyLReal`, `curlyLPsiReal`, and Smooth Derivatives -/

section CurlyLRealSection

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- First derivative of `r ↦ EPReal Fq r P`. -/
@[expose] noncomputable def epRealDeriv1 (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
    ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
      (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))

/-- Second derivative of `r ↦ EPReal Fq r P`. -/
@[expose] noncomputable def epRealDeriv2 (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
    ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) ^ 2 * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
      (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) ^ 2 * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))

/-- Third derivative of `r ↦ EPReal Fq r P`. -/
@[expose] noncomputable def epRealDeriv3 (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
    ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) ^ 3 * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
      (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) ^ 3 * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))

/-- First derivative of `r ↦ Real.log (EPReal Fq r P)`. -/
@[expose] noncomputable def logEPRealDeriv1 (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  epRealDeriv1 Fq r P / EPReal Fq r P

/-- Second derivative of `r ↦ Real.log (EPReal Fq r P)`. -/
@[expose] noncomputable def logEPRealDeriv2 (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  (epRealDeriv2 Fq r P * EPReal Fq r P - epRealDeriv1 Fq r P ^ 2) / EPReal Fq r P ^ 2

/-- Third derivative of `r ↦ Real.log (EPReal Fq r P)`. -/
@[expose] noncomputable def logEPRealDeriv3 (r : ℝ) (P : MonicIrred Fq) : ℝ :=
  (epRealDeriv3 Fq r P * EPReal Fq r P ^ 2 -
      3 * epRealDeriv1 Fq r P * epRealDeriv2 Fq r P * EPReal Fq r P +
      2 * epRealDeriv1 Fq r P ^ 3) / EPReal Fq r P ^ 3

/-- Real log moment generating function
`\mathcal{L}(r) = \sum_P \ln E_P(r) = \ln \mathbb{E}[L(1, \mathbb{X})^r]`. -/
@[expose] noncomputable def curlyLReal (r : ℝ) : ℝ :=
  ∑' P : MonicIrred Fq, Real.log (EPReal Fq r P)

/-- First derivative `\mathcal{L}'(r) = \sum_P (E_P'/E_P)(r)`. -/
@[expose] noncomputable def curlyLRealDeriv1 (r : ℝ) : ℝ :=
  ∑' P : MonicIrred Fq, logEPRealDeriv1 Fq r P

/-- Second derivative `\mathcal{L}''(r) = \sum_P (\ln E_P)''(r)`. -/
@[expose] noncomputable def curlyLRealDeriv2 (r : ℝ) : ℝ :=
  ∑' P : MonicIrred Fq, logEPRealDeriv2 Fq r P

/-- Third derivative `\mathcal{L}'''(r) = \sum_P (\ln E_P)'''(r)`. -/
@[expose] noncomputable def curlyLRealDeriv3 (r : ℝ) : ℝ :=
  ∑' P : MonicIrred Fq, logEPRealDeriv3 Fq r P

/-- Real lower-tail log moment generating function
`\mathcal{L}_{\Psi}(r) = \ln \mathbb{E}[(\zeta_q(2) / L(1, \mathbb{X}))^r]`. -/
@[expose] noncomputable def curlyLPsiReal (r : ℝ) : ℝ :=
  r * Real.log (zetaPolyAtTwo Fq) + curlyLReal Fq (-r)

/-- First derivative `\mathcal{L}_{\Psi}'(r) = \ln \zeta_q(2) - \mathcal{L}'(-r)`. -/
@[expose] noncomputable def curlyLPsiRealDeriv1 (r : ℝ) : ℝ :=
  Real.log (zetaPolyAtTwo Fq) - curlyLRealDeriv1 Fq (-r)

/-- Second derivative `\mathcal{L}_{\Psi}''(r) = \mathcal{L}''(-r)`. -/
@[expose] noncomputable def curlyLPsiRealDeriv2 (r : ℝ) : ℝ :=
  curlyLRealDeriv2 Fq (-r)

/-- Third derivative `\mathcal{L}_{\Psi}'''(r) = -\mathcal{L}'''(-r)`. -/
@[expose] noncomputable def curlyLPsiRealDeriv3 (r : ℝ) : ℝ :=
  -curlyLRealDeriv3 Fq (-r)

variable {Fq}

omit [Finite Fq] in
/-- Definitional unfolding of `epRealDeriv1`. -/
theorem epRealDeriv1_def (r : ℝ) (P : MonicIrred Fq) :
    epRealDeriv1 Fq r P =
      ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
        ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
          (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) := rfl

omit [Finite Fq] in
/-- Definitional unfolding of `epRealDeriv2`. -/
theorem epRealDeriv2_def (r : ℝ) (P : MonicIrred Fq) :
    epRealDeriv2 Fq r P =
      ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
        ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) ^ 2 * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
          (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) ^ 2 * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) := rfl

omit [Finite Fq] in
/-- Definitional unfolding of `epRealDeriv3`. -/
theorem epRealDeriv3_def (r : ℝ) (P : MonicIrred Fq) :
    epRealDeriv3 Fq r P =
      ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) *
        ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) ^ 3 * (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) +
          (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) ^ 3 * (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) := rfl

omit [Finite Fq] in
/-- Definitional unfolding of `logEPRealDeriv1`. -/
theorem logEPRealDeriv1_def (r : ℝ) (P : MonicIrred Fq) :
    logEPRealDeriv1 Fq r P = epRealDeriv1 Fq r P / EPReal Fq r P := rfl

omit [Finite Fq] in
/-- Definitional unfolding of `logEPRealDeriv2`. -/
theorem logEPRealDeriv2_def (r : ℝ) (P : MonicIrred Fq) :
    logEPRealDeriv2 Fq r P =
      (epRealDeriv2 Fq r P * EPReal Fq r P - epRealDeriv1 Fq r P ^ 2) / EPReal Fq r P ^ 2 := rfl

omit [Finite Fq] in
/-- Definitional unfolding of `logEPRealDeriv3`. -/
theorem logEPRealDeriv3_def (r : ℝ) (P : MonicIrred Fq) :
    logEPRealDeriv3 Fq r P =
      (epRealDeriv3 Fq r P * EPReal Fq r P ^ 2 -
          3 * epRealDeriv1 Fq r P * epRealDeriv2 Fq r P * EPReal Fq r P +
          2 * epRealDeriv1 Fq r P ^ 3) / EPReal Fq r P ^ 3 := rfl

omit [Finite Fq] in
theorem curlyLReal_def (r : ℝ) :
    curlyLReal Fq r = ∑' P : MonicIrred Fq, Real.log (EPReal Fq r P) := rfl

omit [Finite Fq] in
theorem curlyLRealDeriv1_def (r : ℝ) :
    curlyLRealDeriv1 Fq r = ∑' P : MonicIrred Fq, logEPRealDeriv1 Fq r P := rfl

omit [Finite Fq] in
theorem curlyLRealDeriv2_def (r : ℝ) :
    curlyLRealDeriv2 Fq r = ∑' P : MonicIrred Fq, logEPRealDeriv2 Fq r P := rfl

omit [Finite Fq] in
theorem curlyLRealDeriv3_def (r : ℝ) :
    curlyLRealDeriv3 Fq r = ∑' P : MonicIrred Fq, logEPRealDeriv3 Fq r P := rfl

omit [Finite Fq] in
theorem curlyLPsiReal_def (r : ℝ) :
    curlyLPsiReal Fq r = r * Real.log (zetaPolyAtTwo Fq) + curlyLReal Fq (-r) := rfl

omit [Finite Fq] in
theorem curlyLPsiRealDeriv1_def (r : ℝ) :
    curlyLPsiRealDeriv1 Fq r = Real.log (zetaPolyAtTwo Fq) - curlyLRealDeriv1 Fq (-r) := rfl

omit [Finite Fq] in
theorem curlyLPsiRealDeriv2_def (r : ℝ) :
    curlyLPsiRealDeriv2 Fq r = curlyLRealDeriv2 Fq (-r) := rfl

omit [Finite Fq] in
theorem curlyLPsiRealDeriv3_def (r : ℝ) :
    curlyLPsiRealDeriv3 Fq r = -curlyLRealDeriv3 Fq (-r) := rfl

theorem hasDerivAt_EPReal (r : ℝ) (P : MonicIrred Fq) :
    HasDerivAt (fun x : ℝ => EPReal Fq x P) (epRealDeriv1 Fq r P) r := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hd1 : HasDerivAt (fun x : ℝ => (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-x))
      ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) * (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))) r := by
    have h := (hasDerivAt_neg r).const_rpow h1
    refine h.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-x))
      ((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) * (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹))) r := by
    have h := (hasDerivAt_neg r).const_rpow h2
    refine h.congr_deriv (by ring)
  have hsum := ((hasDerivAt_const r (1 / ((polyNorm P.1 : ℝ) + 1))).add
    ((hd1.add hd2).const_mul ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)))))
  refine hsum.congr_deriv ?_
  rw [epRealDeriv1]; ring

theorem hasDerivAt_epRealDeriv1 (r : ℝ) (P : MonicIrred Fq) :
    HasDerivAt (fun x : ℝ => epRealDeriv1 Fq x P) (epRealDeriv2 Fq r P) r := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hd1 : HasDerivAt (fun x : ℝ => (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-x))
      ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) * (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))) r :=
    ((hasDerivAt_neg r).const_rpow h1).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-x))
      ((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) * (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹))) r :=
    ((hasDerivAt_neg r).const_rpow h2).congr_deriv (by ring)
  have htot := ((hd1.const_mul (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))).add
    (hd2.const_mul (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)))).const_mul
    ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)))
  refine htot.congr_deriv ?_
  rw [epRealDeriv2]; ring

theorem hasDerivAt_epRealDeriv2 (r : ℝ) (P : MonicIrred Fq) :
    HasDerivAt (fun x : ℝ => epRealDeriv2 Fq x P) (epRealDeriv3 Fq r P) r := by
  have h1 := one_sub_inv_polyNorm_pos P
  have h2 := one_add_inv_polyNorm_pos P
  have hd1 : HasDerivAt (fun x : ℝ => (1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-x))
      ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) * (-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹))) r :=
    ((hasDerivAt_neg r).const_rpow h1).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-x))
      ((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) * (-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹))) r :=
    ((hasDerivAt_neg r).const_rpow h2).congr_deriv (by ring)
  have htot := ((hd1.const_mul ((-Real.log (1 - (polyNorm P.1 : ℝ)⁻¹)) ^ 2)).add
    (hd2.const_mul ((-Real.log (1 + (polyNorm P.1 : ℝ)⁻¹)) ^ 2))).const_mul
    ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)))
  refine htot.congr_deriv ?_
  rw [epRealDeriv3]; ring

theorem hasDerivAt_log_EPReal (r : ℝ) (P : MonicIrred Fq) :
    HasDerivAt (fun x : ℝ => Real.log (EPReal Fq x P)) (logEPRealDeriv1 Fq r P) r := by
  have h := (hasDerivAt_EPReal r P).log (EPReal_pos r P).ne'
  exact h.congr_deriv rfl

theorem hasDerivAt_logEPRealDeriv1 (r : ℝ) (P : MonicIrred Fq) :
    HasDerivAt (fun x : ℝ => logEPRealDeriv1 Fq x P) (logEPRealDeriv2 Fq r P) r := by
  have h := (hasDerivAt_epRealDeriv1 r P).div (hasDerivAt_EPReal r P) (EPReal_pos r P).ne'
  refine h.congr_deriv ?_
  rw [logEPRealDeriv2]; ring

theorem hasDerivAt_logEPRealDeriv2 (r : ℝ) (P : MonicIrred Fq) :
    HasDerivAt (fun x : ℝ => logEPRealDeriv2 Fq x P) (logEPRealDeriv3 Fq r P) r := by
  have hE := hasDerivAt_EPReal r P
  have h1 := hasDerivAt_epRealDeriv1 r P
  have h2 := hasDerivAt_epRealDeriv2 r P
  have hnum : HasDerivAt (fun x => epRealDeriv2 Fq x P * EPReal Fq x P - epRealDeriv1 Fq x P ^ 2)
      (epRealDeriv3 Fq r P * EPReal Fq r P + epRealDeriv2 Fq r P * epRealDeriv1 Fq r P -
        2 * epRealDeriv1 Fq r P * epRealDeriv2 Fq r P) r := by
    have hpow : HasDerivAt (fun x => epRealDeriv1 Fq x P ^ 2)
        (2 * epRealDeriv1 Fq r P * epRealDeriv2 Fq r P) r := by
      have h := (h1.pow 2)
      refine h.congr_deriv (by ring)
    exact (h2.mul hE).sub hpow
  have hden : HasDerivAt (fun x => EPReal Fq x P ^ 2)
      (2 * EPReal Fq r P * epRealDeriv1 Fq r P) r := by
    have h := hE.pow 2
    refine h.congr_deriv (by ring)
  have hdiv := hnum.div hden (pow_ne_zero 2 (EPReal_pos r P).ne')
  refine hdiv.congr_deriv ?_
  rw [logEPRealDeriv3]
  have hpos := (EPReal_pos r P).ne'
  field_simp [hpos]; ring

theorem logEPRealDeriv2_pos (r : ℝ) (P : MonicIrred Fq) : 0 < logEPRealDeriv2 Fq r P := by
  set p := (polyNorm P.1 : ℝ)
  have hp2 : 2 ≤ p := two_le_polyNorm_monicIrred_real P
  set w0 := 1 / (p + 1)
  set w := p / (2 * (p + 1))
  set a := -Real.log (1 - p⁻¹)
  set b := -Real.log (1 + p⁻¹)
  set ea := (1 - p⁻¹) ^ (-r)
  set eb := (1 + p⁻¹) ^ (-r)
  have hw0 : 0 < w0 := by positivity
  have hw : 0 < w := by positivity
  have hea : 0 < ea := Real.rpow_pos_of_pos (one_sub_inv_polyNorm_pos P) (-r)
  have heb : 0 < eb := Real.rpow_pos_of_pos (one_add_inv_polyNorm_pos P) (-r)
  have ha : 0 < a := (inv_polyNorm_pos_and_le_half P).1.trans_le (abs_log_one_sub_inv_le P).1
  have hab : a - b ≠ 0 := by
    have hb : b < 0 := by
      dsimp only [b]
      linarith [Real.log_pos (by linarith [(inv_polyNorm_pos_and_le_half P).1] : 1 < 1 + p⁻¹)]
    linarith
  have hnum : epRealDeriv2 Fq r P * EPReal Fq r P - epRealDeriv1 Fq r P ^ 2 =
      w0 * w * (a ^ 2 * ea + b ^ 2 * eb) + w ^ 2 * (a - b) ^ 2 * (ea * eb) := by
    rw [epRealDeriv2, epRealDeriv1, EPReal_def]
    change (w * (a ^ 2 * ea + b ^ 2 * eb)) * (w0 + w * (ea + eb)) -
        (w * (a * ea + b * eb)) ^ 2 =
      w0 * w * (a ^ 2 * ea + b ^ 2 * eb) + w ^ 2 * (a - b) ^ 2 * (ea * eb)
    ring
  have hnum_pos : 0 < epRealDeriv2 Fq r P * EPReal Fq r P - epRealDeriv1 Fq r P ^ 2 := by
    rw [hnum]
    have h1 : 0 < w0 * w * (a ^ 2 * ea + b ^ 2 * eb) := by positivity
    have h2 : 0 < w ^ 2 * (a - b) ^ 2 * (ea * eb) := by positivity
    linarith
  rw [logEPRealDeriv2]
  exact div_pos hnum_pos (sq_pos_of_pos (EPReal_pos r P))

end CurlyLRealSection

end Papers.arxiv_1804_09847
