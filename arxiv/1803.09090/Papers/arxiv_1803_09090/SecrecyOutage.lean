module

/- Source paper attribution (adapted work):
   Authors: Dimitrios S. Karas, Alexandros-Apostolos A. Boulogeorgos,
     George K. Karagiannidis, Arumugam Nallanathan
   Title: "Physical Layer Security in the Presence of Interference"
   Source: arXiv:1803.09090 (v1), https://arxiv.org/abs/1803.09090
     IEEE Wireless Communications Letters, vol. 6, no. 6, Dec. 2017,
     DOI: 10.1109/LWC.2017.2743716
   Copyright: Copyright (c) 2017 Dimitrios S. Karas, Alexandros-Apostolos A. Boulogeorgos,
     George K. Karagiannidis, Arumugam Nallanathan.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
     https://creativecommons.org/licenses/by/4.0/
     https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Adaptation: This Lean 4 module is an AI-generated formalization adapted from the
     source paper above.
   Non-endorsement: The original authors and licensors do not endorse this adaptation. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_1803_09090.SignalModel
import TauCeti.Probability.Cdf.Density

/-!
# Closed-Form Secrecy Outage Probability (Section III, Theorem 1 & Appendix Equations (15)–(20))

This module formalizes Section III (Theorem 1, Equations (5)–(8)) and the second half of the
Appendix (Equations (15)–(20)) of Dimitrios S. Karas, Alexandros-Apostolos A. Boulogeorgos,
George K. Karagiannidis, and Arumugam Nallanathan,
*"Physical Layer Security in the Presence of Interference"* (`arXiv:1803.09090v1`):

1. **Theorem 1 auxiliary parameters (Equations (6)–(8))**:
   - `averageSNR`: noise-only reference SNR
     $\tilde{\gamma}_{\mathcal{X}} = \frac{E_s}{(1 + d_{\mathcal{X}}^\alpha) N_0}$.
   - `secrecyExponent`: the combined exponential decay rate
     $K = \frac{1}{\tilde{\gamma}_B} 2^{r_s} + \frac{1}{\tilde{\gamma}_E}$ arising from
     substituting Equations (13)–(14) into Equation (15), together with `secrecyExponentPaper`
     ($\frac{1}{\tilde{\gamma}_B} 2^{-r_s} + \frac{1}{\tilde{\gamma}_E}$, printed Eq. (6)).
   - `bobShiftParam` ($L_{Bi}$, Eq. (7)) and `eveShiftParam` ($L_{Ej}$, Eq. (8)).
2. **Improper exponential-rational integrals via $\mathcal{E}i$ (`Real.cauchyExpIntegral`)**:
   - `integral_Ioi_exp_neg_mul_div_add`:
     $\int_1^\infty \frac{e^{-K y}}{a + y}\,dy = -e^{K a} \mathcal{E}i(-(1 + a)K)$ for $K > 0$ and
     $a + 1 > 0$.
   - `integral_Ioi_exp_neg_mul_div_sq_add`:
     $\int_1^\infty \frac{e^{-K y}}{(a + y)^2}\,dy = \frac{e^{-K}}{a + 1} +
     K e^{K a} \mathcal{E}i(-(1 + a)K)$ for $K > 0$ and $a + 1 > 0$.
3. **Appendix integrals $\mathcal{I}_1$ and $\mathcal{I}_2$ (Equations (17)–(20))**:
   - `integralI1`, `integralI1ClosedForm`, `integralI1_eq_integralI1ClosedForm`.
   - `integralI2`, `integralI2ClosedForm`, `integralI2_eq_integralI2ClosedForm`.
4. **Appendix Equations (15)–(16) and Theorem 1 Equation (5)**:
   - `secrecyOutageIntegralDecomposition` (Appendix Eq. (16)).
   - `secrecyOutageClosedForm` and
     `integral_shiftedSinrCDF_mul_shiftedSinrPDF_eq_secrecyOutageClosedForm`.
   - `hasLaw_shiftedSinr_withDensity`, `secrecyOutageProb_eq_integral_Ioi` (Appendix Eq. (15) on
     $(\Omega, \mathcal{F}, P)$), and `secrecyOutageProb_eq_secrecyOutageClosedForm` (Theorem 1 on
     $(\Omega, \mathcal{F}, P)$).
5. **Counterexamples for printed typos in Equations (6), (19), (20), and (5)**:
   - `integralI2ClosedFormPaper_eq_neg`, `integralI2ClosedFormPaper_ne_integralI2`.
   - `integralI1ClosedFormPaper_eq_neg_at_one_zero`, `integralI1ClosedFormPaper_ne_integralI1`.
   - `gt_one_secrecyOutageClosedFormPaper_example`.
   - `secrecyOutageIntegralDecomposition_lt_of_secrecyExponentPaper`.
-/

@[expose] public section

namespace Papers.arxiv_1803_09090

open Filter MeasureTheory ProbabilityTheory Set
open Finset (univ sum_congr sum_neg_distrib mul_sum sum_mul)
open scoped Topology

/-! ### Section III Theorem 1 Auxiliary Parameters (Equations (6)–(8)) -/

/-- The noise-only reference average SNR
$\tilde{\gamma}_{\mathcal{X}} = \frac{E_s}{(1 + d_{\mathcal{X}}^\alpha) N_0}$ for node
$\mathcal{X} \in \{B, E\}$ (`manuscript.tex` lines 192–194). -/
noncomputable def averageSNR (E_s d α N_0 : ℝ) : ℝ :=
  E_s / ((1 + d ^ α) * N_0)

/-- Definitional unfolding lemma for `averageSNR`. -/
lemma averageSNR_def :
    averageSNR = fun E_s d α N_0 : ℝ ↦ E_s / ((1 + d ^ α) * N_0) := rfl

/-- Pointwise evaluation of `averageSNR`. -/
@[simp, grind =]
lemma averageSNR_apply (E_s d α N_0 : ℝ) :
    averageSNR E_s d α N_0 = E_s / ((1 + d ^ α) * N_0) := rfl

/-- Positivity of `averageSNR` when $E_s > 0$, $1 + d^\alpha > 0$, and $N_0 > 0$. -/
lemma averageSNR_pos {E_s d α N_0 : ℝ} (hEs : 0 < E_s) (hd : 0 < 1 + d ^ α) (hN0 : 0 < N_0) :
    0 < averageSNR E_s d α N_0 :=
  div_pos hEs (mul_pos hd hN0)

/-- Reciprocal identity $\frac{1}{\tilde{\gamma}_{\mathcal{X}}} =
\frac{(1 + d_{\mathcal{X}}^\alpha) N_0}{E_s}$. -/
lemma one_div_averageSNR (E_s d α N_0 : ℝ) :
    1 / averageSNR E_s d α N_0 = (1 + d ^ α) * N_0 / E_s := by
  rw [averageSNR_apply, one_div_div]

/-- The exponential decay coefficient
$K = \frac{1}{\tilde{\gamma}_B} 2^{r_s} + \frac{1}{\tilde{\gamma}_E}$ arising from substituting
$F_X(2^{r_s} x)$ (Eq. (13)) and $f_Y(x)$ (Eq. (14)) into $\int_1^\infty F_X(2^{r_s} x) f_Y(x)\,dx$
(Eq. (15)) to obtain Appendix Equation (16). -/
noncomputable def secrecyExponent (γ_tilde_B γ_tilde_E r_s : ℝ) : ℝ :=
  1 / γ_tilde_B * (2 : ℝ) ^ r_s + 1 / γ_tilde_E

/-- Definitional unfolding lemma for `secrecyExponent`. -/
lemma secrecyExponent_def :
    secrecyExponent = fun γ_tilde_B γ_tilde_E r_s : ℝ ↦
      1 / γ_tilde_B * (2 : ℝ) ^ r_s + 1 / γ_tilde_E := rfl

/-- Pointwise evaluation of `secrecyExponent`. -/
@[simp, grind =]
lemma secrecyExponent_apply (γ_tilde_B γ_tilde_E r_s : ℝ) :
    secrecyExponent γ_tilde_B γ_tilde_E r_s =
      1 / γ_tilde_B * (2 : ℝ) ^ r_s + 1 / γ_tilde_E := rfl

/-- Positivity of `secrecyExponent` for $\tilde{\gamma}_B > 0$ and $\tilde{\gamma}_E > 0$. -/
lemma secrecyExponent_pos {γ_tilde_B γ_tilde_E r_s : ℝ}
    (hB : 0 < γ_tilde_B) (hE : 0 < γ_tilde_E) :
    0 < secrecyExponent γ_tilde_B γ_tilde_E r_s := by
  rw [secrecyExponent_apply]
  exact add_pos (mul_pos (one_div_pos.mpr hB) (Real.rpow_pos_of_pos two_pos r_s))
    (one_div_pos.mpr hE)

/-- The verbatim printed Equation (6) (`manuscript.tex` line 183)
$K_{\mathrm{paper}} = \frac{1}{\tilde{\gamma}_B} 2^{-r_s} + \frac{1}{\tilde{\gamma}_E}$, which has
a negative exponent $-r_s$ in place of $+r_s$. -/
noncomputable def secrecyExponentPaper (γ_tilde_B γ_tilde_E r_s : ℝ) : ℝ :=
  1 / γ_tilde_B * (2 : ℝ) ^ (-r_s) + 1 / γ_tilde_E

/-- Definitional unfolding lemma for `secrecyExponentPaper`. -/
lemma secrecyExponentPaper_def :
    secrecyExponentPaper = fun γ_tilde_B γ_tilde_E r_s : ℝ ↦
      1 / γ_tilde_B * (2 : ℝ) ^ (-r_s) + 1 / γ_tilde_E := rfl

/-- Pointwise evaluation of `secrecyExponentPaper`. -/
@[simp, grind =]
lemma secrecyExponentPaper_apply (γ_tilde_B γ_tilde_E r_s : ℝ) :
    secrecyExponentPaper γ_tilde_B γ_tilde_E r_s =
      1 / γ_tilde_B * (2 : ℝ) ^ (-r_s) + 1 / γ_tilde_E := rfl

/-- Positivity of `secrecyExponentPaper` for $\tilde{\gamma}_B > 0$ and $\tilde{\gamma}_E > 0$. -/
lemma secrecyExponentPaper_pos {γ_tilde_B γ_tilde_E r_s : ℝ}
    (hB : 0 < γ_tilde_B) (hE : 0 < γ_tilde_E) :
    0 < secrecyExponentPaper γ_tilde_B γ_tilde_E r_s := by
  rw [secrecyExponentPaper_apply]
  exact add_pos (mul_pos (one_div_pos.mpr hB) (Real.rpow_pos_of_pos two_pos (-r_s)))
    (one_div_pos.mpr hE)

/-- For every target secrecy rate $r_s > 0$ and reference SNR $\tilde{\gamma}_B > 0$, the printed
coefficient `secrecyExponentPaper` is strictly smaller than the true coefficient
`secrecyExponent`. -/
theorem secrecyExponentPaper_lt_secrecyExponent {γ_tilde_B γ_tilde_E r_s : ℝ}
    (hB : 0 < γ_tilde_B) (hrs : 0 < r_s) :
    secrecyExponentPaper γ_tilde_B γ_tilde_E r_s <
      secrecyExponent γ_tilde_B γ_tilde_E r_s := by
  rw [secrecyExponentPaper_apply, secrecyExponent_apply]
  have hpow : (2 : ℝ) ^ (-r_s) < (2 : ℝ) ^ r_s :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  exact add_lt_add_left (mul_lt_mul_of_pos_left hpow (one_div_pos.mpr hB)) _

/-- Bob's shift parameter
$L_{Bi} = \frac{E_s - (1 + d_B^\alpha) b_{Bi}}{(1 + d_B^\alpha) 2^{r_s} b_{Bi}}$ in Theorem 1
Equation (7) (`manuscript.tex` line 185). -/
noncomputable def bobShiftParam (E_s d_B α r_s b_Bi : ℝ) : ℝ :=
  (E_s - (1 + d_B ^ α) * b_Bi) / ((1 + d_B ^ α) * (2 : ℝ) ^ r_s * b_Bi)

/-- Definitional unfolding lemma for `bobShiftParam`. -/
lemma bobShiftParam_def :
    bobShiftParam = fun E_s d_B α r_s b_Bi : ℝ ↦
      (E_s - (1 + d_B ^ α) * b_Bi) / ((1 + d_B ^ α) * (2 : ℝ) ^ r_s * b_Bi) := rfl

/-- Pointwise evaluation of `bobShiftParam`. -/
@[simp, grind =]
lemma bobShiftParam_apply (E_s d_B α r_s b_Bi : ℝ) :
    bobShiftParam E_s d_B α r_s b_Bi =
      (E_s - (1 + d_B ^ α) * b_Bi) / ((1 + d_B ^ α) * (2 : ℝ) ^ r_s * b_Bi) := rfl

/-- Algebraic factorization of the denominator in $F_X(2^{r_s} y)$ (Appendix Eq. (13)):
$E_s + (1 + d_B^\alpha) b_{Bi} (2^{r_s} y - 1) =
(1 + d_B^\alpha) 2^{r_s} b_{Bi} (L_{Bi} + y)$. -/
lemma bobDenominator_eq_mul_bobShiftParam_add {E_s d_B α r_s b_Bi : ℝ}
    (hd : 1 + d_B ^ α ≠ 0) (hb : b_Bi ≠ 0) (y : ℝ) :
    E_s + (1 + d_B ^ α) * b_Bi * ((2 : ℝ) ^ r_s * y - 1) =
      (1 + d_B ^ α) * (2 : ℝ) ^ r_s * b_Bi * (bobShiftParam E_s d_B α r_s b_Bi + y) := by
  have h2 : (2 : ℝ) ^ r_s ≠ 0 := (Real.rpow_pos_of_pos two_pos r_s).ne'
  rw [bobShiftParam_apply]
  field_simp [hd, hb, h2]
  ring

/-- Positivity of $L_{Bi} + 1$ when $E_s > 0$, $1 + d_B^\alpha > 0$, $b_{Bi} > 0$, and
$r_s \ge 0$. -/
lemma bobShiftParam_add_one_pos {E_s d_B α r_s b_Bi : ℝ}
    (hEs : 0 < E_s) (hd : 0 < 1 + d_B ^ α) (hb : 0 < b_Bi) (hrs : 0 ≤ r_s) :
    0 < bobShiftParam E_s d_B α r_s b_Bi + 1 := by
  have h2pos : 0 < (2 : ℝ) ^ r_s := Real.rpow_pos_of_pos two_pos r_s
  have h2ge : 1 ≤ (2 : ℝ) ^ r_s := Real.one_le_rpow one_le_two hrs
  have hfac := bobDenominator_eq_mul_bobShiftParam_add (E_s := E_s) (r_s := r_s) hd.ne' hb.ne' 1
  rw [mul_one] at hfac
  have hLHS : 0 < E_s + (1 + d_B ^ α) * b_Bi * ((2 : ℝ) ^ r_s - 1) :=
    add_pos_of_pos_of_nonneg hEs (mul_nonneg (mul_nonneg hd.le hb.le) (sub_nonneg.mpr h2ge))
  rw [hfac] at hLHS
  exact pos_of_mul_pos_right hLHS (mul_pos (mul_pos hd h2pos) hb).le

/-- Eve's shift parameter
$L_{Ej} = \frac{E_s - (1 + d_E^\alpha) b_{Ej}}{(1 + d_E^\alpha) b_{Ej}}$ in Theorem 1 Equation (8)
(`manuscript.tex` line 189). -/
noncomputable def eveShiftParam (E_s d_E α b_Ej : ℝ) : ℝ :=
  (E_s - (1 + d_E ^ α) * b_Ej) / ((1 + d_E ^ α) * b_Ej)

/-- Definitional unfolding lemma for `eveShiftParam`. -/
lemma eveShiftParam_def :
    eveShiftParam = fun E_s d_E α b_Ej : ℝ ↦
      (E_s - (1 + d_E ^ α) * b_Ej) / ((1 + d_E ^ α) * b_Ej) := rfl

/-- Pointwise evaluation of `eveShiftParam`. -/
@[simp, grind =]
lemma eveShiftParam_apply (E_s d_E α b_Ej : ℝ) :
    eveShiftParam E_s d_E α b_Ej =
      (E_s - (1 + d_E ^ α) * b_Ej) / ((1 + d_E ^ α) * b_Ej) := rfl

/-- Exact simplification $L_{Ej} + 1 = \frac{E_s}{(1 + d_E^\alpha) b_{Ej}}$. -/
lemma eveShiftParam_add_one {E_s d_E α b_Ej : ℝ} (hd : 1 + d_E ^ α ≠ 0) (hb : b_Ej ≠ 0) :
    eveShiftParam E_s d_E α b_Ej + 1 = E_s / ((1 + d_E ^ α) * b_Ej) := by
  rw [eveShiftParam_apply]
  field_simp [hd, hb]
  ring

/-- Positivity of $L_{Ej} + 1$ for $E_s > 0$, $1 + d_E^\alpha > 0$, and $b_{Ej} > 0$. -/
lemma eveShiftParam_add_one_pos {E_s d_E α b_Ej : ℝ}
    (hEs : 0 < E_s) (hd : 0 < 1 + d_E ^ α) (hb : 0 < b_Ej) :
    0 < eveShiftParam E_s d_E α b_Ej + 1 := by
  rw [eveShiftParam_add_one hd.ne' hb.ne']
  exact div_pos hEs (mul_pos hd hb)

/-- Algebraic factorization of the denominator in $f_Y(y)$ (Appendix Eq. (14)):
$E_s + b_{Ej} (1 + d_E^\alpha) (y - 1) = (1 + d_E^\alpha) b_{Ej} (L_{Ej} + y)$. -/
lemma eveDenominator_eq_mul_eveShiftParam_add {E_s d_E α b_Ej : ℝ}
    (hd : 1 + d_E ^ α ≠ 0) (hb : b_Ej ≠ 0) (y : ℝ) :
    E_s + b_Ej * (1 + d_E ^ α) * (y - 1) =
      (1 + d_E ^ α) * b_Ej * (eveShiftParam E_s d_E α b_Ej + y) := by
  rw [eveShiftParam_apply]
  field_simp [hd, hb]
  ring

/-! ### Improper Exponential-Rational Integrals via `Real.cauchyExpIntegral` -/

private lemma hasDerivAt_exp_mul_cauchyExpIntegral {K a y : ℝ}
    (hK : 0 < K) (hay : 0 < a + y) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (K * a) * Real.cauchyExpIntegral (-(a + t) * K))
      (Real.exp (-K * y) / (a + y)) y := by
  have harg_ne : -(a + y) * K ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hay.ne') hK.ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ -(a + t) * K) (-K) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a + t) 1 y := (hasDerivAt_id y).const_add a
    simpa using h1.neg.mul_const K
  have hcomp := (Real.hasDerivAt_cauchyExpIntegral harg_ne).comp y hlin
  refine (hcomp.const_mul (Real.exp (K * a))).congr_deriv ?_
  have hexp : Real.exp (K * a) * Real.exp (-(a + y) * K) = Real.exp (-K * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (K * a) * (Real.exp (-(a + y) * K) / (-(a + y) * K) * -K)
    _ = (Real.exp (K * a) * Real.exp (-(a + y) * K)) * (-K) / (-(a + y) * K) := by ring
    _ = Real.exp (-K * y) * (-K) / (-(a + y) * K) := by rw [hexp]
    _ = Real.exp (-K * y) / (a + y) := by
      have hnegK : -K ≠ 0 := neg_ne_zero.mpr hK.ne'
      have hrew : -(a + y) * K = (a + y) * (-K) := by ring
      rw [hrew, mul_div_mul_right _ _ hnegK]

private lemma tendsto_exp_neg_mul_div_add_atTop {K a : ℝ} (hK : 0 < K) :
    Tendsto (fun y : ℝ ↦ Real.exp (-K * y) / (a + y)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-K * y)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun y : ℝ ↦ K * y) atTop atTop :=
      Tendsto.const_mul_atTop hK tendsto_id
    have hrew : (fun y : ℝ ↦ Real.exp (-K * y)) = fun y : ℝ ↦ Real.exp (-(K * y)) := by
      ext y; ring_nf
    rw [hrew]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hinv : Tendsto (fun y : ℝ ↦ (a + y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  simpa [div_eq_mul_inv] using hexp.mul hinv

private lemma tendsto_exp_mul_cauchyExpIntegral_atTop {K a : ℝ} (hK : 0 < K) :
    Tendsto (fun y : ℝ ↦ Real.exp (K * a) * Real.cauchyExpIntegral (-(a + y) * K))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun y : ℝ ↦ Real.exp (-K * y) / ((a + y) * K)) atTop (𝓝 0) := by
    simpa [div_div] using (tendsto_exp_neg_mul_div_add_atTop (a := a) hK).div_const K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (-a)] with y (hy : -a < y)
  have hay : 0 < a + y := by linarith
  have harg : 0 < (a + y) * K := mul_pos hay hK
  have hrew : -(a + y) * K = -((a + y) * K) := by ring
  rw [hrew, Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 harg, mul_neg, norm_neg,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.expIntegralE1_pos harg).le)]
  calc Real.exp (K * a) * Real.expIntegralE1 ((a + y) * K)
    _ ≤ Real.exp (K * a) * (Real.exp (-((a + y) * K)) / ((a + y) * K)) :=
      mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div harg) (Real.exp_nonneg _)
    _ = (Real.exp (K * a) * Real.exp (-((a + y) * K))) / ((a + y) * K) := by ring
    _ = Real.exp (-K * y) / ((a + y) * K) := by
      rw [← Real.exp_add]
      congr 2
      ring

/-- Integrability of $y \mapsto \frac{e^{-K y}}{a + y}$ on $(1, \infty)$ for $K > 0$ and
$a + 1 > 0$. -/
theorem integrableOn_exp_neg_mul_div_add_Ioi {K a : ℝ} (hK : 0 < K) (ha : 0 < a + 1) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-K * y) / (a + y)) (Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun y (hy : 1 ≤ y) ↦ hasDerivAt_exp_mul_cauchyExpIntegral hK (by linarith))
    (fun y (hy : 1 < y) ↦ div_nonneg (Real.exp_nonneg _) (by linarith))
    (tendsto_exp_mul_cauchyExpIntegral_atTop hK)

/-- **First fundamental exponential-rational integral**
(Gradshteyn & Ryzhik [17, Eqs. 3.352.2 / 8.359.1]): for $K > 0$ and $a + 1 > 0$,
$$\int_1^\infty \frac{e^{-K y}}{a + y}\,dy = -e^{K a}\,\mathcal{E}i(-(1 + a)K).$$ -/
theorem integral_Ioi_exp_neg_mul_div_add {K a : ℝ} (hK : 0 < K) (ha : 0 < a + 1) :
    (∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / (a + y)) =
      -Real.exp (K * a) * Real.cauchyExpIntegral (-(1 + a) * K) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun y (hy : 1 ≤ y) ↦ hasDerivAt_exp_mul_cauchyExpIntegral hK (by linarith))
    (fun y (hy : 1 < y) ↦ div_nonneg (Real.exp_nonneg _) (by linarith))
    (tendsto_exp_mul_cauchyExpIntegral_atTop hK)
  rw [hftc, add_comm a 1]
  ring

private lemma hasDerivAt_secondOrder_antideriv {K a y : ℝ}
    (hK : 0 < K) (hay : 0 < a + y) :
    HasDerivAt
      (fun t : ℝ ↦ -Real.exp (-K * t) / (a + t) -
        K * (Real.exp (K * a) * Real.cauchyExpIntegral (-(a + t) * K)))
      (Real.exp (-K * y) / (a + y) ^ 2) y := by
  have hnum : HasDerivAt (fun t : ℝ ↦ -Real.exp (-K * t)) (K * Real.exp (-K * y)) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -K * t) (-K) y := by
      simpa using (hasDerivAt_id y).const_mul (-K)
    refine h1.exp.neg.congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ a + t) 1 y := (hasDerivAt_id y).const_add a
  have hquot := hnum.div hden hay.ne'
  have hterm2 := (hasDerivAt_exp_mul_cauchyExpIntegral hK hay).const_mul K
  refine (hquot.sub hterm2).congr_deriv ?_
  have hay_ne : a + y ≠ 0 := hay.ne'
  field_simp [hay_ne]
  ring

private lemma tendsto_secondOrder_antideriv_atTop {K a : ℝ} (hK : 0 < K) :
    Tendsto
      (fun t : ℝ ↦ -Real.exp (-K * t) / (a + t) -
        K * (Real.exp (K * a) * Real.cauchyExpIntegral (-(a + t) * K)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ -Real.exp (-K * t) / (a + t)) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_exp_neg_mul_div_add_atTop (a := a) hK).neg
  have h2 : Tendsto
      (fun t : ℝ ↦ K * (Real.exp (K * a) * Real.cauchyExpIntegral (-(a + t) * K)))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_mul_cauchyExpIntegral_atTop (a := a) hK).const_mul K
  simpa using h1.sub h2

/-- Integrability of $y \mapsto \frac{e^{-K y}}{(a + y)^2}$ on $(1, \infty)$ for $K > 0$ and
$a + 1 > 0$. -/
theorem integrableOn_exp_neg_mul_div_sq_add_Ioi {K a : ℝ} (hK : 0 < K) (ha : 0 < a + 1) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-K * y) / (a + y) ^ 2) (Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun y (hy : 1 ≤ y) ↦ hasDerivAt_secondOrder_antideriv hK (by linarith))
    (fun y (_ : 1 < y) ↦ div_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    (tendsto_secondOrder_antideriv_atTop hK)

/-- **Second fundamental exponential-rational integral**: for $K > 0$ and $a + 1 > 0$,
$$\int_1^\infty \frac{e^{-K y}}{(a + y)^2}\,dy =
  \frac{e^{-K}}{a + 1} + K e^{K a}\,\mathcal{E}i(-(a + 1)K).$$ -/
theorem integral_Ioi_exp_neg_mul_div_sq_add {K a : ℝ} (hK : 0 < K) (ha : 0 < a + 1) :
    (∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / (a + y) ^ 2) =
      Real.exp (-K) / (a + 1) + K * Real.exp (K * a) * Real.cauchyExpIntegral (-(a + 1) * K) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun y (hy : 1 ≤ y) ↦ hasDerivAt_secondOrder_antideriv hK (by linarith))
    (fun y (_ : 1 < y) ↦ div_nonneg (Real.exp_nonneg _) (sq_nonneg _))
    (tendsto_secondOrder_antideriv_atTop hK)
  rw [hftc, mul_one]
  ring

/-! ### Appendix Integrals $\mathcal{I}_1$ and $\mathcal{I}_2$ (Equations (17)–(20)) -/

/-- The improper integral
$\mathcal{I}_1(K, L_{Bi}, L_{Ej}) = \int_1^\infty \frac{e^{-K y}}{(L_{Bi} + y)(L_{Ej} + y)^2}\,dy$
in Appendix Equation (17) (`manuscript.tex` line 363). -/
noncomputable def integralI1 (K L_Bi L_Ej : ℝ) : ℝ :=
  ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2)

/-- Definitional unfolding lemma for `integralI1`. -/
lemma integralI1_def :
    integralI1 = fun K L_Bi L_Ej : ℝ ↦
      ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2) := rfl

/-- Pointwise evaluation of `integralI1`. -/
@[simp, grind =]
lemma integralI1_apply (K L_Bi L_Ej : ℝ) :
    integralI1 K L_Bi L_Ej =
      ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2) := rfl

/-- The improper integral
$\mathcal{I}_2(K, L_{Bi}, L_{Ej}) = \int_1^\infty \frac{e^{-K y}}{(L_{Bi} + y)(L_{Ej} + y)}\,dy$
in Appendix Equation (18) (`manuscript.tex` line 368). -/
noncomputable def integralI2 (K L_Bi L_Ej : ℝ) : ℝ :=
  ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y))

/-- Definitional unfolding lemma for `integralI2`. -/
lemma integralI2_def :
    integralI2 = fun K L_Bi L_Ej : ℝ ↦
      ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y)) := rfl

/-- Pointwise evaluation of `integralI2`. -/
@[simp, grind =]
lemma integralI2_apply (K L_Bi L_Ej : ℝ) :
    integralI2 K L_Bi L_Ej =
      ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y)) := rfl

private lemma partial_fraction_I2 {L_Bi L_Ej y : ℝ}
    (hne : L_Bi ≠ L_Ej) (hB : L_Bi + y ≠ 0) (hE : L_Ej + y ≠ 0) (num : ℝ) :
    num / ((L_Bi + y) * (L_Ej + y)) =
      (1 / (L_Bi - L_Ej)) * (num / (L_Ej + y)) -
        (1 / (L_Bi - L_Ej)) * (num / (L_Bi + y)) := by
  have hsub : L_Bi - L_Ej ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub, hB, hE]
  ring

private lemma partial_fraction_I1 {L_Bi L_Ej y : ℝ}
    (hne : L_Bi ≠ L_Ej) (hB : L_Bi + y ≠ 0) (hE : L_Ej + y ≠ 0) (num : ℝ) :
    num / ((L_Bi + y) * (L_Ej + y) ^ 2) =
      (1 / (L_Bi - L_Ej)) * (num / (L_Ej + y) ^ 2) +
        (1 / (L_Bi - L_Ej) ^ 2) * (num / (L_Bi + y)) -
        (1 / (L_Bi - L_Ej) ^ 2) * (num / (L_Ej + y)) := by
  have hsub : L_Bi - L_Ej ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hsub, hB, hE]
  ring

/-- Integrability of the integrand of $\mathcal{I}_2$ on $(1, \infty)$ for $K > 0$,
$L_{Bi} + 1 > 0$, and $L_{Ej} + 1 > 0$. -/
theorem integrableOn_integralI2_integrand {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y))) (Ioi (1 : ℝ)) := by
  refine ((integrableOn_exp_neg_mul_div_add_Ioi hK hB).div_const (L_Ej + 1)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
  have hBy : 0 < L_Bi + y := by linarith
  have hEy : L_Ej + 1 ≤ L_Ej + y := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (mul_pos hBy (hE.trans_le hEy)).le),
    div_div]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos hBy hE)
    (mul_le_mul_of_nonneg_left hEy hBy.le)

/-- Integrability of the integrand of $\mathcal{I}_1$ on $(1, \infty)$ for $K > 0$,
$L_{Bi} + 1 > 0$, and $L_{Ej} + 1 > 0$. -/
theorem integrableOn_integralI1_integrand {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2))
      (Ioi (1 : ℝ)) := by
  refine ((integrableOn_integralI2_integrand hK hB hE).div_const (L_Ej + 1)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
  have hBy : 0 < L_Bi + y := by linarith
  have hEy : L_Ej + 1 ≤ L_Ej + y := by linarith
  have hEy_pos : 0 < L_Ej + y := hE.trans_le hEy
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (mul_pos hBy (sq_pos_of_pos hEy_pos)).le),
    div_div]
  refine div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos (mul_pos hBy hEy_pos) hE) ?_
  calc (L_Bi + y) * (L_Ej + y) * (L_Ej + 1)
    _ ≤ (L_Bi + y) * (L_Ej + y) * (L_Ej + y) :=
      mul_le_mul_of_nonneg_left hEy (mul_pos hBy hEy_pos).le
    _ = (L_Bi + y) * (L_Ej + y) ^ 2 := by ring

/-- Strict positivity $\mathcal{I}_2(K, L_{Bi}, L_{Ej}) > 0$ for $K > 0$, $L_{Bi} + 1 > 0$, and
$L_{Ej} + 1 > 0$. -/
theorem integralI2_pos {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) :
    0 < integralI2 K L_Bi L_Ej := by
  rw [integralI2_apply]
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 1 := fun _ hy ↦ hy.1
  have hle : (∫ y in Ioo (1 : ℝ) 2, Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y))) ≤
      ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y)) :=
    setIntegral_mono_set (integrableOn_integralI2_integrand hK hB hE)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦
        div_nonneg (Real.exp_nonneg _) (mul_pos (by linarith) (by linarith)).le)
      (Eventually.of_forall hsub)
  let c : ℝ := Real.exp (-K * 2) / ((L_Bi + 2) * (L_Ej + 2))
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) (mul_pos (by linarith) (by linarith))
  have hconst : (∫ _ in Ioo (1 : ℝ) 2, c) ≤
      ∫ y in Ioo (1 : ℝ) 2, Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y)) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((integrableOn_integralI2_integrand hK hB hE).mono_set hsub) measurableSet_Ioo
      fun y hy ↦ ?_
    refine div_le_div₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr (by nlinarith [hy.2]))
      (mul_pos (by linarith [hy.1]) (by linarith [hy.1]))
      (mul_le_mul (by linarith [hy.2]) (by linarith [hy.2])
        (by linarith [hy.1]) (by linarith))
  have hval : (∫ _ in Ioo (1 : ℝ) 2, c) = c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  linarith

/-- Strict positivity $\mathcal{I}_1(K, L_{Bi}, L_{Ej}) > 0$ for $K > 0$, $L_{Bi} + 1 > 0$, and
$L_{Ej} + 1 > 0$. -/
theorem integralI1_pos {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) :
    0 < integralI1 K L_Bi L_Ej := by
  rw [integralI1_apply]
  have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 1 := fun _ hy ↦ hy.1
  have hle : (∫ y in Ioo (1 : ℝ) 2, Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2)) ≤
      ∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2) :=
    setIntegral_mono_set (integrableOn_integralI1_integrand hK hB hE)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦
        div_nonneg (Real.exp_nonneg _) (mul_pos (by linarith) (sq_pos_of_pos (by linarith))).le)
      (Eventually.of_forall hsub)
  let c : ℝ := Real.exp (-K * 2) / ((L_Bi + 2) * (L_Ej + 2) ^ 2)
  have hc_pos : 0 < c := div_pos (Real.exp_pos _)
    (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
  have hconst : (∫ _ in Ioo (1 : ℝ) 2, c) ≤
      ∫ y in Ioo (1 : ℝ) 2, Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((integrableOn_integralI1_integrand hK hB hE).mono_set hsub) measurableSet_Ioo
      fun y hy ↦ ?_
    have hEy_pos : 0 < L_Ej + y := by linarith [hy.1]
    have hsq : (L_Ej + y) ^ 2 ≤ (L_Ej + 2) ^ 2 :=
      pow_le_pow_left₀ hEy_pos.le (by linarith [hy.2]) 2
    refine div_le_div₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr (by nlinarith [hy.2]))
      (mul_pos (by linarith [hy.1]) (sq_pos_of_pos hEy_pos))
      (mul_le_mul (by linarith [hy.2]) hsq (sq_nonneg _) (by linarith))
  have hval : (∫ _ in Ioo (1 : ℝ) 2, c) = c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num)]
    ring
  linarith

/-- Closed-form expression for $\mathcal{I}_2(K, L_{Bi}, L_{Ej})$ (repaired Appendix Equation (20),
`manuscript.tex` lines 404–407):
$$\mathcal{I}_2 =
  \frac{e^{K L_{Bi}}\,\mathcal{E}i(-(1 + L_{Bi})K)}{L_{Bi} - L_{Ej}} -
  \frac{e^{K L_{Ej}}\,\mathcal{E}i(-(1 + L_{Ej})K)}{L_{Bi} - L_{Ej}}.$$ -/
noncomputable def integralI2ClosedForm (K L_Bi L_Ej : ℝ) : ℝ :=
  Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Bi - L_Ej) -
    Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Bi - L_Ej)

/-- Definitional unfolding lemma for `integralI2ClosedForm`. -/
lemma integralI2ClosedForm_def :
    integralI2ClosedForm = fun K L_Bi L_Ej : ℝ ↦
      Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Bi - L_Ej) -
        Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Bi - L_Ej) := rfl

/-- Pointwise evaluation of `integralI2ClosedForm`. -/
@[simp, grind =]
lemma integralI2ClosedForm_apply (K L_Bi L_Ej : ℝ) :
    integralI2ClosedForm K L_Bi L_Ej =
      Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Bi - L_Ej) -
        Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Bi - L_Ej) := rfl

/-- **Appendix Equation (20) (repaired)**: for $K > 0$, $L_{Bi} + 1 > 0$,
$L_{Ej} + 1 > 0$, and $L_{Bi} \ne L_{Ej}$, the improper integral `integralI2 K L_Bi L_Ej` equals
`integralI2ClosedForm K L_Bi L_Ej`. -/
theorem integralI2_eq_integralI2ClosedForm {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) (hne : L_Bi ≠ L_Ej) :
    integralI2 K L_Bi L_Ej = integralI2ClosedForm K L_Bi L_Ej := by
  rw [integralI2_apply, integralI2ClosedForm_apply]
  have hcongr :
      (∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y))) =
        ∫ y in Ioi (1 : ℝ),
          ((1 / (L_Bi - L_Ej)) * (Real.exp (-K * y) / (L_Ej + y)) -
            (1 / (L_Bi - L_Ej)) * (Real.exp (-K * y) / (L_Bi + y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    exact partial_fraction_I2 hne (by linarith) (by linarith) (Real.exp (-K * y))
  rw [hcongr, integral_sub
    ((integrableOn_exp_neg_mul_div_add_Ioi hK hE).const_mul _)
    ((integrableOn_exp_neg_mul_div_add_Ioi hK hB).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_Ioi_exp_neg_mul_div_add hK hE, integral_Ioi_exp_neg_mul_div_add hK hB]
  ring

/-- Closed-form expression for $\mathcal{I}_1(K, L_{Bi}, L_{Ej})$ (repaired Appendix Equation (19),
`manuscript.tex` lines 389–396):
$$\mathcal{I}_1 =
  \frac{e^{-K}}{(L_{Ej} + 1)(L_{Bi} - L_{Ej})} +
  \frac{K e^{L_{Ej} K}\,\mathcal{E}i(-(L_{Ej} + 1)K)}{L_{Bi} - L_{Ej}} -
  \frac{e^{L_{Bi} K}\,\mathcal{E}i(-(L_{Bi} + 1)K)}{(L_{Bi} - L_{Ej})^2} +
  \frac{e^{L_{Ej} K}\,\mathcal{E}i(-(L_{Ej} + 1)K)}{(L_{Bi} - L_{Ej})^2}.$$ -/
noncomputable def integralI1ClosedForm (K L_Bi L_Ej : ℝ) : ℝ :=
  Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) +
    K * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) -
    Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) ^ 2 +
    Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) ^ 2

/-- Definitional unfolding lemma for `integralI1ClosedForm`. -/
lemma integralI1ClosedForm_def :
    integralI1ClosedForm = fun K L_Bi L_Ej : ℝ ↦
      Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) +
        K * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) -
        Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) ^ 2 +
        Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) ^ 2 := rfl

/-- Pointwise evaluation of `integralI1ClosedForm`. -/
@[simp, grind =]
lemma integralI1ClosedForm_apply (K L_Bi L_Ej : ℝ) :
    integralI1ClosedForm K L_Bi L_Ej =
      Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) +
        K * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) -
        Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) ^ 2 +
        Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) ^ 2 := rfl

/-- **Appendix Equation (19) (repaired)**: for $K > 0$, $L_{Bi} + 1 > 0$,
$L_{Ej} + 1 > 0$, and $L_{Bi} \ne L_{Ej}$, the improper integral `integralI1 K L_Bi L_Ej` equals
`integralI1ClosedForm K L_Bi L_Ej`. -/
theorem integralI1_eq_integralI1ClosedForm {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) (hne : L_Bi ≠ L_Ej) :
    integralI1 K L_Bi L_Ej = integralI1ClosedForm K L_Bi L_Ej := by
  rw [integralI1_apply, integralI1ClosedForm_apply]
  have hcongr :
      (∫ y in Ioi (1 : ℝ), Real.exp (-K * y) / ((L_Bi + y) * (L_Ej + y) ^ 2)) =
        ∫ y in Ioi (1 : ℝ),
          (((1 / (L_Bi - L_Ej)) * (Real.exp (-K * y) / (L_Ej + y) ^ 2) +
              (1 / (L_Bi - L_Ej) ^ 2) * (Real.exp (-K * y) / (L_Bi + y))) -
            (1 / (L_Bi - L_Ej) ^ 2) * (Real.exp (-K * y) / (L_Ej + y))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    exact partial_fraction_I1 hne (by linarith) (by linarith) (Real.exp (-K * y))
  have hint_sq : IntegrableOn
      (fun y : ℝ ↦ (1 / (L_Bi - L_Ej)) * (Real.exp (-K * y) / (L_Ej + y) ^ 2)) (Ioi 1) :=
    (integrableOn_exp_neg_mul_div_sq_add_Ioi hK hE).const_mul (1 / (L_Bi - L_Ej))
  have hint_B : IntegrableOn
      (fun y : ℝ ↦ (1 / (L_Bi - L_Ej) ^ 2) * (Real.exp (-K * y) / (L_Bi + y))) (Ioi 1) :=
    (integrableOn_exp_neg_mul_div_add_Ioi hK hB).const_mul (1 / (L_Bi - L_Ej) ^ 2)
  have hint_AB : IntegrableOn
      (fun y : ℝ ↦ (1 / (L_Bi - L_Ej)) * (Real.exp (-K * y) / (L_Ej + y) ^ 2) +
        (1 / (L_Bi - L_Ej) ^ 2) * (Real.exp (-K * y) / (L_Bi + y))) (Ioi 1) :=
    hint_sq.add hint_B
  have hint_E : IntegrableOn
      (fun y : ℝ ↦ (1 / (L_Bi - L_Ej) ^ 2) * (Real.exp (-K * y) / (L_Ej + y))) (Ioi 1) :=
    (integrableOn_exp_neg_mul_div_add_Ioi hK hE).const_mul (1 / (L_Bi - L_Ej) ^ 2)
  rw [hcongr, integral_sub hint_AB hint_E, integral_add hint_sq hint_B,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_exp_neg_mul_div_sq_add hK hE,
    integral_Ioi_exp_neg_mul_div_add hK hB,
    integral_Ioi_exp_neg_mul_div_add hK hE]
  have hcommB : K * L_Bi = L_Bi * K := mul_comm K L_Bi
  have hcommE : K * L_Ej = L_Ej * K := mul_comm K L_Ej
  have haddB : -(1 + L_Bi) * K = -(L_Bi + 1) * K := by ring
  have haddE : -(1 + L_Ej) * K = -(L_Ej + 1) * K := by ring
  have hdiv1 : (1 / (L_Bi - L_Ej)) * (Real.exp (-K) / (L_Ej + 1)) =
      Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) := by
    rw [div_mul_div_comm, one_mul, mul_comm (L_Bi - L_Ej)]
  rw [mul_add, hdiv1, hcommB, hcommE, haddB, haddE]
  ring

/-! ### Appendix Equations (15)–(16) and Theorem 1 Closed-Form Secrecy Outage Probability -/

private lemma pairwise_integrand_eq {E_s N_0 d_B d_E α r_s b_Bi b_Ej y : ℝ}
    (hEs : E_s ≠ 0) (hN0 : N_0 ≠ 0) (hdB : 1 + d_B ^ α ≠ 0) (hdE : 1 + d_E ^ α ≠ 0)
    (hbB : b_Bi ≠ 0) (hbE : b_Ej ≠ 0)
    (hLBi : bobShiftParam E_s d_B α r_s b_Bi + y ≠ 0)
    (hLEj : eveShiftParam E_s d_E α b_Ej + y ≠ 0) :
    (E_s * Real.exp (-((1 + d_B ^ α) * N_0 * ((2 : ℝ) ^ r_s * y - 1) / E_s)) /
        (E_s + (1 + d_B ^ α) * b_Bi * ((2 : ℝ) ^ r_s * y - 1))) *
      ((1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) *
        (E_s * b_Ej / (E_s + b_Ej * (1 + d_E ^ α) * (y - 1)) ^ 2 +
          N_0 / (E_s + b_Ej * (1 + d_E ^ α) * (y - 1)))) =
      (E_s * N_0 *
          Real.exp (1 / averageSNR E_s d_B α N_0 + 1 / averageSNR E_s d_E α N_0) /
          ((2 : ℝ) ^ r_s * b_Bi * b_Ej * (1 + d_B ^ α))) *
        (averageSNR E_s d_E α N_0 *
            (Real.exp (-secrecyExponent (averageSNR E_s d_B α N_0)
                (averageSNR E_s d_E α N_0) r_s * y) /
              ((bobShiftParam E_s d_B α r_s b_Bi + y) *
                (eveShiftParam E_s d_E α b_Ej + y) ^ 2)) +
          Real.exp (-secrecyExponent (averageSNR E_s d_B α N_0)
              (averageSNR E_s d_E α N_0) r_s * y) /
            ((bobShiftParam E_s d_B α r_s b_Bi + y) *
              (eveShiftParam E_s d_E α b_Ej + y))) := by
  have h2 : (2 : ℝ) ^ r_s ≠ 0 := (Real.rpow_pos_of_pos two_pos r_s).ne'
  rw [bobDenominator_eq_mul_bobShiftParam_add hdB hbB y,
    eveDenominator_eq_mul_eveShiftParam_add hdE hbE y]
  have hexp :
      Real.exp (-((1 + d_B ^ α) * N_0 * ((2 : ℝ) ^ r_s * y - 1) / E_s)) *
        Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) =
      Real.exp (1 / averageSNR E_s d_B α N_0 + 1 / averageSNR E_s d_E α N_0) *
        Real.exp (-secrecyExponent (averageSNR E_s d_B α N_0)
          (averageSNR E_s d_E α N_0) r_s * y) := by
    rw [secrecyExponent_apply, one_div_averageSNR, one_div_averageSNR,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  set EB := Real.exp (-((1 + d_B ^ α) * N_0 * ((2 : ℝ) ^ r_s * y - 1) / E_s))
  set EE := Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s))
  set E0 := Real.exp (1 / averageSNR E_s d_B α N_0 + 1 / averageSNR E_s d_E α N_0)
  set EK := Real.exp (-secrecyExponent (averageSNR E_s d_B α N_0)
    (averageSNR E_s d_E α N_0) r_s * y)
  set LB := bobShiftParam E_s d_B α r_s b_Bi + y
  set LE := eveShiftParam E_s d_E α b_Ej + y
  have hLHS :
      (E_s * EB / ((1 + d_B ^ α) * (2 : ℝ) ^ r_s * b_Bi * LB)) *
        ((1 + d_E ^ α) * EE *
          (E_s * b_Ej / ((1 + d_E ^ α) * b_Ej * LE) ^ 2 +
            N_0 / ((1 + d_E ^ α) * b_Ej * LE))) =
      (EB * EE) *
        ((E_s / ((1 + d_B ^ α) * (2 : ℝ) ^ r_s * b_Bi * LB)) *
          ((1 + d_E ^ α) *
            (E_s * b_Ej / ((1 + d_E ^ α) * b_Ej * LE) ^ 2 +
              N_0 / ((1 + d_E ^ α) * b_Ej * LE)))) := by ring
  rw [hLHS, hexp, averageSNR_apply]
  field_simp [hEs, hN0, hdB, hdE, hbB, hbE, h2, hLBi, hLEj]

/-- **Appendix Equation (16) (`manuscript.tex` lines 353–358)**:
for $M \ge 1$, $E_s > 0$, $N_0 > 0$, $1 + d_B^\alpha > 0$, $1 + d_E^\alpha > 0$, $r_s \ge 0$,
and pairwise distinct positive interferer scales $b_{Bi}, b_{Ej} > 0$, substituting
$F_X(2^{r_s} x)$ (Eq. (13)) and $f_Y(x)$ (Eq. (14)) into $\int_1^\infty F_X(2^{r_s} x) f_Y(x)\,dx$
(Eq. (15)) yields
$$1 - \sum_{i=1}^M \sum_{j=1}^M
  \frac{E_s N_0 \Xi_B(i) \Xi_E(j) e^{\frac{1}{\tilde{\gamma}_B} + \frac{1}{\tilde{\gamma}_E}}}
       {2^{r_s} b_{Bi} b_{Ej} (1 + d_B^\alpha)}
  \left(\tilde{\gamma}_E \mathcal{I}_1(K, L_{Bi}, L_{Ej}) +
    \mathcal{I}_2(K, L_{Bi}, L_{Ej})\right)$$
with $K = \text{secrecyExponent}(\tilde{\gamma}_B, \tilde{\gamma}_E, r_s) =
\frac{1}{\tilde{\gamma}_B} 2^{r_s} + \frac{1}{\tilde{\gamma}_E}$. -/
theorem secrecyOutageIntegralDecomposition {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjE : Function.Injective b_E) :
    (∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y) =
      1 - ∑ i : Fin M, ∑ j : Fin M,
        (E_s * N_0 * partialFractionWeight b_B i * partialFractionWeight b_E j *
          Real.exp (1 / averageSNR E_s d_B α N_0 + 1 / averageSNR E_s d_E α N_0) /
          ((2 : ℝ) ^ r_s * b_B i * b_E j * (1 + d_B ^ α))) *
        (averageSNR E_s d_E α N_0 *
          integralI1
            (secrecyExponent (averageSNR E_s d_B α N_0) (averageSNR E_s d_E α N_0) r_s)
            (bobShiftParam E_s d_B α r_s (b_B i))
            (eveShiftParam E_s d_E α (b_E j)) +
          integralI2
            (secrecyExponent (averageSNR E_s d_B α N_0) (averageSNR E_s d_E α N_0) r_s)
            (bobShiftParam E_s d_B α r_s (b_B i))
            (eveShiftParam E_s d_E α (b_E j))) := by
  let γB := averageSNR E_s d_B α N_0
  let γE := averageSNR E_s d_E α N_0
  let K := secrecyExponent γB γE r_s
  have hγB : 0 < γB := averageSNR_pos hEs hdB hN0
  have hγE : 0 < γE := averageSNR_pos hEs hdE hN0
  have hK : 0 < K := secrecyExponent_pos hγB hγE
  have hLBi_pos : ∀ i, 0 < bobShiftParam E_s d_B α r_s (b_B i) + 1 :=
    fun i ↦ bobShiftParam_add_one_pos hEs hdB (hbB i) hrs
  have hLEj_pos : ∀ j, 0 < eveShiftParam E_s d_E α (b_E j) + 1 :=
    fun j ↦ eveShiftParam_add_one_pos hEs hdE (hbE j)
  let term : Fin M → Fin M → ℝ → ℝ := fun i j y ↦
    (E_s * N_0 * partialFractionWeight b_B i * partialFractionWeight b_E j *
      Real.exp (1 / γB + 1 / γE) / ((2 : ℝ) ^ r_s * b_B i * b_E j * (1 + d_B ^ α))) *
    (γE * (Real.exp (-K * y) /
        ((bobShiftParam E_s d_B α r_s (b_B i) + y) * (eveShiftParam E_s d_E α (b_E j) + y) ^ 2)) +
      Real.exp (-K * y) /
        ((bobShiftParam E_s d_B α r_s (b_B i) + y) * (eveShiftParam E_s d_E α (b_E j) + y)))
  have hcongr :
      (∫ y in Ioi (1 : ℝ),
          shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
            shiftedSinrPDF E_s N_0 d_E α b_E y) =
        ∫ y in Ioi (1 : ℝ),
          (shiftedSinrPDF E_s N_0 d_E α b_E y - ∑ i : Fin M, ∑ j : Fin M, term i j y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    rw [shiftedSinrCDF_eq_sum, sub_mul, one_mul, shiftedSinrPDF_apply, mul_sum, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hLBi_y : bobShiftParam E_s d_B α r_s (b_B i) + y ≠ 0 := by linarith [hLBi_pos i]
    have hLEj_y : eveShiftParam E_s d_E α (b_E j) + y ≠ 0 := by linarith [hLEj_pos j]
    have hterm := pairwise_integrand_eq hEs.ne' hN0.ne' hdB.ne' hdE.ne'
      (hbB i).ne' (hbE j).ne' hLBi_y hLEj_y
    dsimp only [term]
    calc (partialFractionWeight b_B i * E_s *
          Real.exp (-((1 + d_B ^ α) * N_0 * ((2 : ℝ) ^ r_s * y - 1) / E_s)) /
          (E_s + (1 + d_B ^ α) * b_B i * ((2 : ℝ) ^ r_s * y - 1))) *
        ((1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) *
          (partialFractionWeight b_E j *
            (E_s * b_E j / (E_s + b_E j * (1 + d_E ^ α) * (y - 1)) ^ 2 +
              N_0 / (E_s + b_E j * (1 + d_E ^ α) * (y - 1)))))
      _ = partialFractionWeight b_B i * partialFractionWeight b_E j *
          ((E_s * Real.exp (-((1 + d_B ^ α) * N_0 * ((2 : ℝ) ^ r_s * y - 1) / E_s)) /
            (E_s + (1 + d_B ^ α) * b_B i * ((2 : ℝ) ^ r_s * y - 1))) *
          ((1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) *
            (E_s * b_E j / (E_s + b_E j * (1 + d_E ^ α) * (y - 1)) ^ 2 +
              N_0 / (E_s + b_E j * (1 + d_E ^ α) * (y - 1))))) := by ring
      _ = term i j y := by dsimp only [term]; rw [hterm]; ring
  have hint_pair : ∀ i j, IntegrableOn (term i j) (Ioi (1 : ℝ)) := fun i j ↦
    (((integrableOn_integralI1_integrand hK (hLBi_pos i) (hLEj_pos j)).const_mul γE).add
      (integrableOn_integralI2_integrand hK (hLBi_pos i) (hLEj_pos j))).const_mul _
  have hint_double :
      IntegrableOn (fun y : ℝ ↦ ∑ i : Fin M, ∑ j : Fin M, term i j y) (Ioi (1 : ℝ)) :=
    integrable_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hint_pair i j
  rw [hcongr, integral_sub (integrableOn_shiftedSinrPDF_Ioi hEs hN0 hdE hbE) hint_double,
    integral_Ioi_shiftedSinrPDF_eq_one hEs hN0 hdE hbE hinjE,
    integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun j _ ↦ hint_pair i j]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum univ fun j _ ↦ hint_pair i j]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [term]
  rw [integral_const_mul,
    integral_add ((integrableOn_integralI1_integrand hK (hLBi_pos i) (hLEj_pos j)).const_mul γE)
      (integrableOn_integralI2_integrand hK (hLBi_pos i) (hLEj_pos j)),
    integral_const_mul, ← integralI1_apply, ← integralI2_apply]

/-- Closed-form secrecy outage probability $P_o(r_s)$ of Theorem 1 Equation (5)
(`manuscript.tex` lines 151–176, repaired
by substituting the exact evaluations of $\mathcal{I}_1$ and $\mathcal{I}_2$ into Equation (16)
with $K = \frac{1}{\tilde{\gamma}_B} 2^{r_s} + \frac{1}{\tilde{\gamma}_E}$). -/
noncomputable def secrecyOutageClosedForm {M : ℕ}
    (E_s N_0 d_B d_E α r_s : ℝ) (b_B b_E : Fin M → ℝ) : ℝ :=
  let γB := averageSNR E_s d_B α N_0
  let γE := averageSNR E_s d_E α N_0
  let K := secrecyExponent γB γE r_s
  1 - (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) * Real.exp (1 / γB + 1 / γE) *
    ∑ i : Fin M, ∑ j : Fin M,
      let L_Bi := bobShiftParam E_s d_B α r_s (b_B i)
      let L_Ej := eveShiftParam E_s d_E α (b_E j)
      (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) *
        (γE * Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) +
          K * γE * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) -
          γE * Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) ^ 2 +
          γE * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) ^ 2 +
          Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Bi - L_Ej) -
          Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Bi - L_Ej))

/-- Definitional unfolding lemma for `secrecyOutageClosedForm`. -/
lemma secrecyOutageClosedForm_def {M : ℕ} :
    secrecyOutageClosedForm (M := M) =
      fun E_s N_0 d_B d_E α r_s b_B b_E ↦
        let γB := averageSNR E_s d_B α N_0
        let γE := averageSNR E_s d_E α N_0
        let K := secrecyExponent γB γE r_s
        1 - (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) * Real.exp (1 / γB + 1 / γE) *
          ∑ i : Fin M, ∑ j : Fin M,
            let L_Bi := bobShiftParam E_s d_B α r_s (b_B i)
            let L_Ej := eveShiftParam E_s d_E α (b_E j)
            (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) *
              (γE * Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) +
                K * γE * Real.exp (L_Ej * K) *
                  Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) -
                γE * Real.exp (L_Bi * K) *
                  Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) ^ 2 +
                γE * Real.exp (L_Ej * K) *
                  Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) ^ 2 +
                Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Bi - L_Ej) -
                Real.exp (K * L_Ej) *
                  Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Bi - L_Ej)) := rfl

/-- Pointwise evaluation of `secrecyOutageClosedForm`. -/
@[simp, grind =]
lemma secrecyOutageClosedForm_apply {M : ℕ}
    (E_s N_0 d_B d_E α r_s : ℝ) (b_B b_E : Fin M → ℝ) :
    secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E =
      let γB := averageSNR E_s d_B α N_0
      let γE := averageSNR E_s d_E α N_0
      let K := secrecyExponent γB γE r_s
      1 - (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) * Real.exp (1 / γB + 1 / γE) *
        ∑ i : Fin M, ∑ j : Fin M,
          let L_Bi := bobShiftParam E_s d_B α r_s (b_B i)
          let L_Ej := eveShiftParam E_s d_E α (b_E j)
          (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) *
            (γE * Real.exp (-K) / ((L_Ej + 1) * (L_Bi - L_Ej)) +
              K * γE * Real.exp (L_Ej * K) *
                Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) -
              γE * Real.exp (L_Bi * K) *
                Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) ^ 2 +
              γE * Real.exp (L_Ej * K) *
                Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) ^ 2 +
              Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Bi - L_Ej) -
              Real.exp (K * L_Ej) *
                Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Bi - L_Ej)) := rfl

/-- **Theorem 1 analytic integral identity (Equation (5))**: for $M \ge 1$, $E_s > 0$, $N_0 > 0$,
$1 + d_B^\alpha > 0$, $1 + d_E^\alpha > 0$, $r_s \ge 0$, positive interferer scales
$b_{Bi}, b_{Ej} > 0$ with $b_E$ injective, and $L_{Bi} \ne L_{Ej}$ for all $i, j$, the SOP
integral $\int_1^\infty F_X(2^{r_s} x) f_Y(x)\,dx$ equals
`secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E`. -/
theorem integral_shiftedSinrCDF_mul_shiftedSinrPDF_eq_secrecyOutageClosedForm
    {M : ℕ} [Nonempty (Fin M)] {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjE : Function.Injective b_E)
    (hneL : ∀ i j, bobShiftParam E_s d_B α r_s (b_B i) ≠ eveShiftParam E_s d_E α (b_E j)) :
    (∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y) =
      secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E := by
  rw [secrecyOutageIntegralDecomposition hEs hN0 hdB hdE hrs hbB hbE hinjE,
    secrecyOutageClosedForm_apply]
  dsimp only
  have hK : 0 < secrecyExponent (averageSNR E_s d_B α N_0) (averageSNR E_s d_E α N_0) r_s :=
    secrecyExponent_pos (averageSNR_pos hEs hdB hN0) (averageSNR_pos hEs hdE hN0)
  rw [mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hLBi : 0 < bobShiftParam E_s d_B α r_s (b_B i) + 1 :=
    bobShiftParam_add_one_pos hEs hdB (hbB i) hrs
  have hLEj : 0 < eveShiftParam E_s d_E α (b_E j) + 1 :=
    eveShiftParam_add_one_pos hEs hdE (hbE j)
  have hpref_split :
      E_s * N_0 * partialFractionWeight b_B i * partialFractionWeight b_E j *
        Real.exp (1 / averageSNR E_s d_B α N_0 + 1 / averageSNR E_s d_E α N_0) /
        ((2 : ℝ) ^ r_s * b_B i * b_E j * (1 + d_B ^ α)) =
      (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) *
        Real.exp (1 / averageSNR E_s d_B α N_0 + 1 / averageSNR E_s d_E α N_0) *
        (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) := by
    have hden : (2 : ℝ) ^ r_s * b_B i * b_E j * (1 + d_B ^ α) =
        ((2 : ℝ) ^ r_s * (1 + d_B ^ α)) * (b_B i * b_E j) := by ring
    rw [hden, ← div_mul_div_comm]
    ring
  rw [hpref_split,
    integralI1_eq_integralI1ClosedForm hK hLBi hLEj (hneL i j),
    integralI2_eq_integralI2ClosedForm hK hLBi hLEj (hneL i j),
    integralI1ClosedForm_apply, integralI2ClosedForm_apply]
  ring

/-! ### Measure-Theoretic Probability-Space Bridge for Appendix Equation (15) and Theorem 1 -/

private lemma ae_nonneg_of_hasLaw_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hA : HasLaw A (expMeasure r) P) :
    ∀ᵐ ω ∂P, 0 ≤ A ω := by
  have _ : IsProbabilityMeasure (expMeasure r) := hA.isProbabilityMeasure_iff.mp ‹_›
  have hexp_nn : ∀ᵐ u ∂expMeasure r, 0 ≤ u := by
    rw [ae_iff]
    have hset : {u : ℝ | ¬ 0 ≤ u} = Set.Iio 0 := by ext u; simp
    rw [hset]
    exact measure_mono_null Iio_subset_Iic_self (by
      rw [← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_left le_rfl, mul_zero, neg_zero,
        Real.exp_zero, sub_self, ENNReal.ofReal_zero])
  exact (hA.ae_iff measurableSet_Ici.mem).mpr hexp_nn

private lemma ae_gt_of_hasLaw_add_hypoexponentialMeasure {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I_X : Ω → ℝ} (N_0 : ℝ) {b : Fin M → ℝ}
    (hb : ∀ j, 0 < b j) (hinj : Function.Injective b)
    (hI : HasLaw I_X (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b j)⁻¹)) P) :
    ∀ᵐ ω ∂P, N_0 < N_0 + I_X ω := by
  have hB := hasLaw_add_hypoexponentialMeasure_withDensity N_0 hb hinj hI
  have hgt : ∀ᵐ y ∂volume.withDensity (fun y ↦
      ENNReal.ofReal (if N_0 < y then interferencePlusNoisePDF N_0 b y else 0)),
      N_0 < y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ N_0 < y} = Set.Iic N_0 := by ext y; simp
    rw [hset, withDensity_apply _ measurableSet_Iic]
    have h0 : ∀ y ∈ Set.Iic N_0,
        ENNReal.ofReal (if N_0 < y then interferencePlusNoisePDF N_0 b y else 0) = 0 :=
      fun y hy ↦ by simp [not_lt.mpr hy]
    rw [setLIntegral_congr_fun measurableSet_Iic h0, lintegral_zero]
  exact (hB.ae_iff measurableSet_Ioi.mem).mpr hgt

private lemma shiftedSinrPDF_nonneg_of_hasLaw {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_E I_E : Ω → ℝ} {E_s N_0 d_E α : ℝ} {b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdE : 0 < 1 + d_E ^ α)
    (hbE : ∀ j, 0 < b_E j) (hinjE : Function.Injective b_E)
    (hindepE : IndepFun A_E I_E P)
    (hAE : HasLaw A_E (expMeasure ((1 + d_E ^ α) / E_s)) P)
    (hIE : HasLaw I_E (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)) P)
    {y : ℝ} (hy : 1 < y) :
    0 ≤ shiftedSinrPDF E_s N_0 d_E α b_E y := by
  have hmono : MonotoneOn (shiftedSinrCDF E_s N_0 d_E α b_E) (Set.Ici 1) := by
    intro u (hu : 1 ≤ u) v (hv : 1 ≤ v) huv
    rw [shiftedSinrCDF_apply, shiftedSinrCDF_apply,
      ← sinr_measureReal_le_eq_sinrCDF hEs hN0 hdE hbE hinjE (sub_nonneg.mpr hu) hindepE hAE hIE,
      ← sinr_measureReal_le_eq_sinrCDF hEs hN0 hdE hbE hinjE (sub_nonneg.mpr hv) hindepE hAE hIE]
    exact measureReal_mono (fun _ hω ↦ le_trans hω (sub_le_sub_right huv 1))
  have hderiv := hasDerivAt_shiftedSinrCDF (N_0 := N_0) hEs.ne' fun j ↦
    (add_pos_of_pos_of_nonneg hEs
      (mul_nonneg (mul_nonneg hdE.le (hbE j).le) (sub_pos.mpr hy).le)).ne'
  refine ge_of_tendsto hderiv.tendsto_slope_zero_right
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hy1 : y ∈ Set.Ici (1 : ℝ) := hy.le
  have hyt1 : y + t ∈ Set.Ici (1 : ℝ) := show (1 : ℝ) ≤ y + t by linarith
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (hmono hy1 hyt1 (by linarith)))

/-- For independent desired-signal power $A_E \sim \mathrm{Exp}((1 + d_E^\alpha) / E_s)$ and
total interferer power $I_E \sim \mathrm{Hypoexponential}(b_{Ej}^{-1})$ on a probability space
$(\Omega, \mathcal{F}, P)$, the shifted SINR $Y = A_E / (N_0 + I_E) + 1$ has Lebesgue density
equal to `shiftedSinrPDF E_s N_0 d_E α b_E` on $(1, \infty)$ and $0$ on $(-\infty, 1]$. -/
theorem hasLaw_shiftedSinr_withDensity {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_E I_E : Ω → ℝ} {E_s N_0 d_E α : ℝ} {b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdE : 0 < 1 + d_E ^ α)
    (hbE : ∀ j, 0 < b_E j) (hinjE : Function.Injective b_E)
    (hindepE : IndepFun A_E I_E P)
    (hAE : HasLaw A_E (expMeasure ((1 + d_E ^ α) / E_s)) P)
    (hIE : HasLaw I_E (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)) P) :
    HasLaw (fun ω ↦ A_E ω / (N_0 + I_E ω) + 1)
      (volume.withDensity (fun y ↦
        ENNReal.ofReal (if 1 < y then shiftedSinrPDF E_s N_0 d_E α b_E y else 0))) P := by
  let Y : Ω → ℝ := fun ω ↦ A_E ω / (N_0 + I_E ω) + 1
  let fY : ℝ → ℝ := fun y ↦ if 1 < y then shiftedSinrPDF E_s N_0 d_E α b_E y else 0
  let μY : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))
  have hY_aemeas : AEMeasurable Y P :=
    (hAE.aemeasurable.div (hIE.aemeasurable.const_add N_0)).add_const 1
  have hfY_meas : Measurable fY :=
    Measurable.ite measurableSet_Ioi (by rw [shiftedSinrPDF_def]; fun_prop) measurable_const
  have hfY_nn : ∀ y, 0 ≤ fY y := fun y ↦ by
    dsimp [fY]
    split_ifs with hy
    · exact shiftedSinrPDF_nonneg_of_hasLaw hEs hN0 hdE hbE hinjE hindepE hAE hIE hy
    · exact le_rfl
  have hrew : fY = (Set.Ioi (1 : ℝ)).indicator (shiftedSinrPDF E_s N_0 d_E α b_E) := by
    ext y; simp [fY, indicator_apply]
  have hint_fY : Integrable fY volume := by
    rw [hrew, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_shiftedSinrPDF_Ioi hEs hN0 hdE hbE
  have hint_eq_one : ∫ y, fY y = 1 := by
    rw [hrew, integral_indicator measurableSet_Ioi]
    exact integral_Ioi_shiftedSinrPDF_eq_one hEs hN0 hdE hbE hinjE
  have _ : IsProbabilityMeasure μY := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_fY (ae_of_all _ hfY_nn),
      hint_eq_one, ENNReal.ofReal_one]⟩
  have hY_law : HasLaw Y (P.map Y) P := ⟨hY_aemeas, rfl⟩
  have _ : IsProbabilityMeasure (P.map Y) := hY_law.isProbabilityMeasure_iff.mp ‹_›
  refine ⟨hY_aemeas, Measure.eq_of_cdf (P.map Y) μY ?_⟩
  ext x
  rw [Measure.cdf_map P Y hY_aemeas x]
  by_cases hx : 1 ≤ x
  · have hpre : Y ⁻¹' Set.Iic x = {ω | A_E ω / (N_0 + I_E ω) ≤ x - 1} := by
      ext ω; simp [Y, le_sub_iff_add_le]
    rw [hpre, sinr_measureReal_le_eq_sinrCDF hEs hN0 hdE hbE hinjE (sub_nonneg.mpr hx)
      hindepE hAE hIE, ← shiftedSinrCDF_apply]
    have hcdf1 : cdf μY 1 = 0 := by
      rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic]
      have h0 : ∀ y ∈ Set.Iic (1 : ℝ), ENNReal.ofReal (fY y) = 0 := fun y hy ↦ by
        simp [fY, not_lt.mpr hy]
      rw [setLIntegral_congr_fun measurableSet_Iic h0, lintegral_zero, ENNReal.toReal_zero]
    have hinc := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
      (μ := μY) (f := fY) rfl hfY_meas.aemeasurable (ae_of_all _ hfY_nn) 1 x
    rw [hcdf1, sub_zero, intervalIntegral.integral_of_le hx] at hinc
    rw [hinc]
    have hcongr_Ioc : (∫ t in Set.Ioc 1 x, fY t) =
        ∫ t in Set.Ioc 1 x, shiftedSinrPDF E_s N_0 d_E α b_E t :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [fY, ht.1]
    rw [hcongr_Ioc, ← intervalIntegral.integral_of_le hx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := shiftedSinrCDF E_s N_0 d_E α b_E)
      (f' := shiftedSinrPDF E_s N_0 d_E α b_E)
      (fun t ht ↦ by
        rw [uIcc_of_le hx] at ht
        exact hasDerivAt_shiftedSinrCDF hEs.ne' fun j ↦
          (add_pos_of_pos_of_nonneg hEs
            (mul_nonneg (mul_nonneg hdE.le (hbE j).le) (sub_nonneg.mpr ht.1))).ne')
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        ((integrableOn_shiftedSinrPDF_Ioi hEs hN0 hdE hbE).mono_set Ioc_subset_Ioi_self))
    have h1 : shiftedSinrCDF E_s N_0 d_E α b_E 1 = 0 := by
      rw [shiftedSinrCDF_apply, sub_self, sinrCDF_zero hEs.ne' (fun j ↦ (hbE j).ne') hinjE]
    rw [hftc, h1, sub_zero]
  · have hx' : x < 1 := not_le.mp hx
    have hcdf_x : cdf μY x = 0 := by
      rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic]
      have h0 : ∀ y ∈ Set.Iic x, ENNReal.ofReal (fY y) = 0 := fun y hy ↦ by
        have hy1 : ¬ (1 < y) := not_lt.mpr (hy.trans hx'.le)
        simp [fY, hy1]
      rw [setLIntegral_congr_fun measurableSet_Iic h0, lintegral_zero, ENNReal.toReal_zero]
    rw [hcdf_x]
    have hae_empty : (Y ⁻¹' Set.Iic x : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [ae_nonneg_of_hasLaw_expMeasure (div_pos hdE hEs) hAE,
        ae_gt_of_hasLaw_add_hypoexponentialMeasure N_0 hbE hinjE hIE] with ω hA0 hB0
      have hq : 0 ≤ A_E ω / (N_0 + I_E ω) := div_nonneg hA0 (hN0.trans hB0).le
      exact ⟨fun (h : A_E ω / (N_0 + I_E ω) + 1 ≤ x) ↦ by linarith, False.elim⟩
    rw [measureReal_congr hae_empty, measureReal_empty]

/-- **Appendix Equation (15) (`manuscript.tex` line 348) on a
probability space**: for independent Bob and Eve SINRs $\gamma_B = A_B / (N_0 + I_B)$ and
$\gamma_E = A_E / (N_0 + I_E)$ with
$A_{\mathcal{X}} \sim \mathrm{Exp}((1 + d_{\mathcal{X}}^\alpha)/E_s)$ and
$I_{\mathcal{X}} \sim \mathrm{Hypoexponential}(b_{\mathcal{X}i}^{-1})$, the secrecy outage
probability `secrecyOutageProb P γ_B γ_E r_s` for $r_s \ge 0$ equals
$$\int_1^\infty F_X(2^{r_s} x) f_Y(x)\,dx.$$ -/
theorem secrecyOutageProb_eq_integral_Ioi {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_B I_B A_E I_E : Ω → ℝ} {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E)
    (hindepB : IndepFun A_B I_B P) (hindepE : IndepFun A_E I_E P)
    (hindepBE : IndepFun (fun ω ↦ A_B ω / (N_0 + I_B ω)) (fun ω ↦ A_E ω / (N_0 + I_E ω)) P)
    (hAB : HasLaw A_B (expMeasure ((1 + d_B ^ α) / E_s)) P)
    (hIB : HasLaw I_B (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b_B i)⁻¹)) P)
    (hAE : HasLaw A_E (expMeasure ((1 + d_E ^ α) / E_s)) P)
    (hIE : HasLaw I_E (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)) P) :
    secrecyOutageProb P (fun ω ↦ A_B ω / (N_0 + I_B ω)) (fun ω ↦ A_E ω / (N_0 + I_E ω)) r_s =
      ∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y := by
  let γ_B : Ω → ℝ := fun ω ↦ A_B ω / (N_0 + I_B ω)
  let γ_E : Ω → ℝ := fun ω ↦ A_E ω / (N_0 + I_E ω)
  let X : Ω → ℝ := fun ω ↦ γ_B ω + 1
  let Y : Ω → ℝ := fun ω ↦ γ_E ω + 1
  have hγB_gt : ∀ᵐ ω ∂P, -1 < γ_B ω := by
    filter_upwards [ae_nonneg_of_hasLaw_expMeasure (div_pos hdB hEs) hAB,
      ae_gt_of_hasLaw_add_hypoexponentialMeasure N_0 hbB hinjB hIB] with ω h1 h2
    have : 0 ≤ γ_B ω := div_nonneg h1 (hN0.trans h2).le
    linarith
  have hγE_gt : ∀ᵐ ω ∂P, -1 < γ_E ω := by
    filter_upwards [ae_nonneg_of_hasLaw_expMeasure (div_pos hdE hEs) hAE,
      ae_gt_of_hasLaw_add_hypoexponentialMeasure N_0 hbE hinjE hIE] with ω h1 h2
    have : 0 ≤ γ_E ω := div_nonneg h1 (hN0.trans h2).le
    linarith
  rw [secrecyOutageProb_eq_ratio_le_rpow P r_s hγB_gt hγE_gt]
  have hindepXY : IndepFun X Y P :=
    hindepBE.comp (measurable_add_const 1) (measurable_add_const 1)
  have hX_aemeas : AEMeasurable X P :=
    (hAB.aemeasurable.div (hIB.aemeasurable.const_add N_0)).add_const 1
  have hX_law : HasLaw X (P.map X) P := ⟨hX_aemeas, rfl⟩
  have hY_law := hasLaw_shiftedSinr_withDensity hEs hN0 hdE hbE hinjE hindepE hAE hIE
  let fY : ℝ → ℝ := fun y ↦ if 1 < y then shiftedSinrPDF E_s N_0 d_E α b_E y else 0
  have hfY_meas : Measurable fY :=
    Measurable.ite measurableSet_Ioi (by rw [shiftedSinrPDF_def]; fun_prop) measurable_const
  have hfY_nn : ∀ y, 0 ≤ fY y := fun y ↦ by
    dsimp [fY]
    split_ifs with hy
    · exact shiftedSinrPDF_nonneg_of_hasLaw hEs hN0 hdE hbE hinjE hindepE hAE hIE hy
    · exact le_rfl
  have hfY_supp : ∀ y ≤ (1 : ℝ), fY y = 0 := fun y hy ↦ ite_eq_right (not_lt.mpr hy)
  rw [measureReal_div_le_eq_integral_Ioi zero_lt_one hindepXY hX_law hY_law
    hfY_meas hfY_nn hfY_supp ((2 : ℝ) ^ r_s)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
  have _ : IsProbabilityMeasure (P.map X) := hX_law.isProbabilityMeasure_iff.mp ‹_›
  rw [Measure.cdf_map P X hX_aemeas (y * (2 : ℝ) ^ r_s)]
  have h2ge : 1 ≤ (2 : ℝ) ^ r_s := Real.one_le_rpow one_le_two hrs
  have hy2 : 1 ≤ y * (2 : ℝ) ^ r_s := by nlinarith
  have hpre : X ⁻¹' Set.Iic (y * (2 : ℝ) ^ r_s) =
      {ω | A_B ω / (N_0 + I_B ω) ≤ (2 : ℝ) ^ r_s * y - 1} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, X, γ_B]
    constructor <;> intro h <;> linarith
  rw [hpre, sinr_measureReal_le_eq_sinrCDF hEs hN0 hdB hbB hinjB (by linarith)
    hindepB hAB hIB, ← shiftedSinrCDF_apply]
  simp [hy]

/-- **Section III Theorem 1 (Equation (5))
on a probability space**: under the Rayleigh/hypoexponential fading model of Section II with
pairwise distinct $b_{Bi} > 0$, pairwise distinct $b_{Ej} > 0$, and $L_{Bi} \ne L_{Ej}$, the
secrecy outage probability `secrecyOutageProb P γ_B γ_E r_s` for $r_s \ge 0$ equals the closed-form
expression `secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E`. -/
theorem secrecyOutageProb_eq_secrecyOutageClosedForm {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_B I_B A_E I_E : Ω → ℝ} {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E)
    (hneL : ∀ i j, bobShiftParam E_s d_B α r_s (b_B i) ≠ eveShiftParam E_s d_E α (b_E j))
    (hindepB : IndepFun A_B I_B P) (hindepE : IndepFun A_E I_E P)
    (hindepBE : IndepFun (fun ω ↦ A_B ω / (N_0 + I_B ω)) (fun ω ↦ A_E ω / (N_0 + I_E ω)) P)
    (hAB : HasLaw A_B (expMeasure ((1 + d_B ^ α) / E_s)) P)
    (hIB : HasLaw I_B (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b_B i)⁻¹)) P)
    (hAE : HasLaw A_E (expMeasure ((1 + d_E ^ α) / E_s)) P)
    (hIE : HasLaw I_E (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)) P) :
    secrecyOutageProb P (fun ω ↦ A_B ω / (N_0 + I_B ω)) (fun ω ↦ A_E ω / (N_0 + I_E ω)) r_s =
      secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E := by
  rw [secrecyOutageProb_eq_integral_Ioi hEs hN0 hdB hdE hrs hbB hbE hinjB hinjE
    hindepB hindepE hindepBE hAB hIB hAE hIE,
    integral_shiftedSinrCDF_mul_shiftedSinrPDF_eq_secrecyOutageClosedForm
      hEs hN0 hdB hdE hrs hbB hbE hinjE hneL]

/-! ### Source Discrepancy Witnesses for Printed Equations (6), (19), (20), and (5) -/

/-- The verbatim printed formula for $\mathcal{I}_2$ in Appendix Equation (20)
(`manuscript.tex` lines 404–407), which has denominator $L_{Ej} - L_{Bi}$
instead of $L_{Bi} - L_{Ej}$. -/
noncomputable def integralI2ClosedFormPaper (K L_Bi L_Ej : ℝ) : ℝ :=
  Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Ej - L_Bi) -
    Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Ej - L_Bi)

/-- Definitional unfolding lemma for `integralI2ClosedFormPaper`. -/
lemma integralI2ClosedFormPaper_def :
    integralI2ClosedFormPaper = fun K L_Bi L_Ej : ℝ ↦
      Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Ej - L_Bi) -
        Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Ej - L_Bi) := rfl

/-- Pointwise evaluation of `integralI2ClosedFormPaper`. -/
@[simp, grind =]
lemma integralI2ClosedFormPaper_apply (K L_Bi L_Ej : ℝ) :
    integralI2ClosedFormPaper K L_Bi L_Ej =
      Real.exp (K * L_Bi) * Real.cauchyExpIntegral (-(1 + L_Bi) * K) / (L_Ej - L_Bi) -
        Real.exp (K * L_Ej) * Real.cauchyExpIntegral (-(1 + L_Ej) * K) / (L_Ej - L_Bi) := rfl

/-- Verbatim printed Equation (20) (`integralI2ClosedFormPaper`) is the exact negative of
`integralI2ClosedForm`. -/
theorem integralI2ClosedFormPaper_eq_neg (K L_Bi L_Ej : ℝ) :
    integralI2ClosedFormPaper K L_Bi L_Ej = -integralI2ClosedForm K L_Bi L_Ej := by
  rw [integralI2ClosedFormPaper_apply, integralI2ClosedForm_apply]
  have hden : L_Ej - L_Bi = -(L_Bi - L_Ej) := by ring
  rw [hden, div_neg, div_neg]
  ring

/-- **Counterexample to verbatim Appendix Equation (20)**: for every
$K > 0$, $L_{Bi} + 1 > 0$, $L_{Ej} + 1 > 0$, and $L_{Bi} \ne L_{Ej}$, the printed formula
`integralI2ClosedFormPaper K L_Bi L_Ej` is strictly negative (equal to
$-`integralI2 K L_Bi L_Ej` < 0$) and therefore never equals the positive integral
`integralI2 K L_Bi L_Ej`. -/
theorem integralI2ClosedFormPaper_ne_integralI2 {K L_Bi L_Ej : ℝ}
    (hK : 0 < K) (hB : 0 < L_Bi + 1) (hE : 0 < L_Ej + 1) (hne : L_Bi ≠ L_Ej) :
    integralI2ClosedFormPaper K L_Bi L_Ej ≠ integralI2 K L_Bi L_Ej := by
  have hpos := integralI2_pos hK hB hE
  have heq := integralI2_eq_integralI2ClosedForm hK hB hE hne
  rw [integralI2ClosedFormPaper_eq_neg, ← heq]
  linarith

/-- The verbatim printed formula for $\mathcal{I}_1$ in Appendix Equation (19)
(`manuscript.tex` lines 389–396), which prints $(L_{Ej} - 1)$ instead of
$(L_{Ej} + 1)$ in the first denominator, $(L_{Bi} - L_{Ej})$ instead of $(L_{Bi} - L_{Ej})^2$ in
the third and fourth denominators, and opposite signs on all three $\mathcal{E}i$ terms. -/
noncomputable def integralI1ClosedFormPaper (K L_Bi L_Ej : ℝ) : ℝ :=
  Real.exp (-K) / ((L_Ej - 1) * (L_Bi - L_Ej)) -
    K * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) +
    Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) -
    Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej)

/-- Definitional unfolding lemma for `integralI1ClosedFormPaper`. -/
lemma integralI1ClosedFormPaper_def :
    integralI1ClosedFormPaper = fun K L_Bi L_Ej : ℝ ↦
      Real.exp (-K) / ((L_Ej - 1) * (L_Bi - L_Ej)) -
        K * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) +
        Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) -
        Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) := rfl

/-- Pointwise evaluation of `integralI1ClosedFormPaper`. -/
@[simp, grind =]
lemma integralI1ClosedFormPaper_apply (K L_Bi L_Ej : ℝ) :
    integralI1ClosedFormPaper K L_Bi L_Ej =
      Real.exp (-K) / ((L_Ej - 1) * (L_Bi - L_Ej)) -
        K * Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) +
        Real.exp (L_Bi * K) * Real.cauchyExpIntegral (-(L_Bi + 1) * K) / (L_Bi - L_Ej) -
        Real.exp (L_Ej * K) * Real.cauchyExpIntegral (-(L_Ej + 1) * K) / (L_Bi - L_Ej) := rfl

/-- At $(L_{Bi}, L_{Ej}) = (1, 0)$, verbatim Appendix Equation (19) evaluates to the exact negative
of `integralI1ClosedForm K 1 0`. -/
theorem integralI1ClosedFormPaper_eq_neg_at_one_zero (K : ℝ) :
    integralI1ClosedFormPaper K 1 0 = -integralI1ClosedForm K 1 0 := by
  rw [integralI1ClosedFormPaper_apply, integralI1ClosedForm_apply]
  ring

/-- **Counterexample to verbatim Appendix Equation (19)**: for every
$K > 0$ at $(L_{Bi}, L_{Ej}) = (1, 0)$ (realized by positive physical parameters $E_s = 2$,
$N_0 = 1$, $d_B = 1$, $d_E = 1$, $\alpha = 2$, $r_s = 2$, $d_{B1} = 3$, $d_{E1} = 1$,
$E_{s1} = 4$), `integralI1ClosedFormPaper K 1 0` is strictly negative and therefore unequal to the
positive integral `integralI1 K 1 0`. -/
theorem integralI1ClosedFormPaper_ne_integralI1 {K : ℝ} (hK : 0 < K) :
    integralI1ClosedFormPaper K 1 0 ≠ integralI1 K 1 0 := by
  have hB : 0 < (1 : ℝ) + 1 := by norm_num
  have hE : 0 < (0 : ℝ) + 1 := by norm_num
  have hne : (1 : ℝ) ≠ 0 := one_ne_zero
  have hpos := integralI1_pos hK hB hE
  have heq := integralI1_eq_integralI1ClosedForm hK hB hE hne
  rw [integralI1ClosedFormPaper_eq_neg_at_one_zero, ← heq]
  linarith

/-- The verbatim printed closed-form SOP expression in Theorem 1 Equation (5)
(`manuscript.tex` lines 151–176), parameterized by the exponent
coefficient $K$ (either `secrecyExponentPaper` as printed in Eq. (6) or `secrecyExponent`). -/
noncomputable def secrecyOutageClosedFormPaper {M : ℕ}
    (E_s N_0 d_B d_E α r_s K : ℝ) (b_B b_E : Fin M → ℝ) : ℝ :=
  let γB := averageSNR E_s d_B α N_0
  let γE := averageSNR E_s d_E α N_0
  1 - (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) * Real.exp (1 / γB + 1 / γE) *
    ∑ i : Fin M, ∑ j : Fin M,
      (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) *
        (γE * integralI1ClosedFormPaper K
            (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j)) +
          integralI2ClosedFormPaper K
            (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j)))

/-- Definitional unfolding lemma for `secrecyOutageClosedFormPaper`. -/
lemma secrecyOutageClosedFormPaper_def {M : ℕ} :
    secrecyOutageClosedFormPaper (M := M) =
      fun E_s N_0 d_B d_E α r_s K b_B b_E ↦
        let γB := averageSNR E_s d_B α N_0
        let γE := averageSNR E_s d_E α N_0
        1 - (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) * Real.exp (1 / γB + 1 / γE) *
          ∑ i : Fin M, ∑ j : Fin M,
            (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) *
              (γE * integralI1ClosedFormPaper K
                  (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j)) +
                integralI2ClosedFormPaper K
                  (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j))) := rfl

/-- Pointwise evaluation of `secrecyOutageClosedFormPaper`. -/
@[simp, grind =]
lemma secrecyOutageClosedFormPaper_apply {M : ℕ}
    (E_s N_0 d_B d_E α r_s K : ℝ) (b_B b_E : Fin M → ℝ) :
    secrecyOutageClosedFormPaper E_s N_0 d_B d_E α r_s K b_B b_E =
      let γB := averageSNR E_s d_B α N_0
      let γE := averageSNR E_s d_E α N_0
      1 - (E_s * N_0 / ((2 : ℝ) ^ r_s * (1 + d_B ^ α))) * Real.exp (1 / γB + 1 / γE) *
        ∑ i : Fin M, ∑ j : Fin M,
          (partialFractionWeight b_B i * partialFractionWeight b_E j / (b_B i * b_E j)) *
            (γE * integralI1ClosedFormPaper K
                (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j)) +
              integralI2ClosedFormPaper K
                (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j))) := rfl

/-- **Counterexample to verbatim Theorem 1 Equation (5)**: on the
genuine physical parameter tuple $M = 1$, $E_s = 2$, $N_0 = 1$, $d_B = 1$, $d_E = 1$, $\alpha = 2$,
$r_s = 2$, $d_{B1} = 3$, $d_{E1} = 1$, $E_{s1} = 4$ (so $b_{B1} = 1/5$, $b_{E1} = 1$,
$L_{B1} = 1$, $L_{E1} = 0$), for any $K > 0$ (including both `secrecyExponentPaper` and
`secrecyExponent`), verbatim Equation (5) evaluates to a number strictly greater than $1$, and
therefore cannot equal any probability in $[0, 1]$. -/
theorem gt_one_secrecyOutageClosedFormPaper_example {K : ℝ} (hK : 0 < K) :
    1 < secrecyOutageClosedFormPaper (M := 1) 2 1 1 1 2 2 K
      (fun _ ↦ interfererScale 4 3 2) (fun _ ↦ interfererScale 4 1 2) := by
  rw [secrecyOutageClosedFormPaper_apply]
  dsimp only
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hbB : interfererScale 4 3 2 = 1 / 5 := by rw [interfererScale_apply]; norm_num
  have hbE : interfererScale 4 1 2 = 1 := by rw [interfererScale_apply]; norm_num
  have hLB : bobShiftParam 2 1 2 2 (interfererScale 4 3 2) = 1 := by
    rw [hbB, bobShiftParam_apply]; norm_num
  have hLE : eveShiftParam 2 1 2 (interfererScale 4 1 2) = 0 := by
    rw [hbE, eveShiftParam_apply]; norm_num
  have hXiB : partialFractionWeight (fun _ : Fin 1 ↦ interfererScale 4 3 2) 0 = 1 := by
    rw [partialFractionWeight_apply]; simp
  have hXiE : partialFractionWeight (fun _ : Fin 1 ↦ interfererScale 4 1 2) 0 = 1 := by
    rw [partialFractionWeight_apply]; simp
  have hγE : averageSNR 2 1 2 1 = 1 := by rw [averageSNR_apply]; norm_num
  rw [hXiB, hXiE, hLB, hLE, hbB, hbE, hγE,
    integralI1ClosedFormPaper_eq_neg_at_one_zero,
    integralI2ClosedFormPaper_eq_neg,
    ← integralI1_eq_integralI1ClosedForm hK (by norm_num) (by norm_num) one_ne_zero,
    ← integralI2_eq_integralI2ClosedForm hK (by norm_num) (by norm_num) one_ne_zero]
  have hI1 : 0 < integralI1 K 1 0 := integralI1_pos hK (by norm_num) (by norm_num)
  have hI2 : 0 < integralI2 K 1 0 := integralI2_pos hK (by norm_num) (by norm_num)
  have hexp : 0 < Real.exp (1 / (1 : ℝ) + 1 / 1) := Real.exp_pos _
  have hpref : 0 < (2 * 1 / ((2 : ℝ) ^ (2 : ℝ) * (1 + (1 : ℝ) ^ (2 : ℝ)))) := by norm_num
  have hweight : 0 < (1 * 1 / ((1 / 5 : ℝ) * 1)) := by norm_num
  have hneg : 1 * -integralI1 K 1 0 + -integralI2 K 1 0 < 0 := by linarith
  have hprod :
      (2 * 1 / ((2 : ℝ) ^ (2 : ℝ) * (1 + (1 : ℝ) ^ (2 : ℝ)))) *
        Real.exp (1 / (1 : ℝ) + 1 / 1) *
        ((1 * 1 / ((1 / 5 : ℝ) * 1)) * (1 * -integralI1 K 1 0 + -integralI2 K 1 0)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hpref hexp) (mul_neg_of_pos_of_neg hweight hneg)
  linarith

/-- **Counterexample to verbatim Equation (6) in Appendix Equation (16)**:
for $M = 1$ and any positive parameters $E_s, N_0 > 0$, $1 + d_B^\alpha > 0$, $1 + d_E^\alpha > 0$,
$b_{B1}, b_{E1} > 0$, and $r_s > 0$, substituting the printed coefficient
`secrecyExponentPaper` ($\frac{1}{\tilde{\gamma}_B} 2^{-r_s} + \frac{1}{\tilde{\gamma}_E}$) into
Appendix Equation (16) yields a value strictly smaller than the true SOP integral
$\int_1^\infty F_X(2^{r_s} x) f_Y(x)\,dx$. -/
theorem secrecyOutageIntegralDecomposition_lt_of_secrecyExponentPaper
    {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin 1 → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 < r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j) :
    let γB := averageSNR E_s d_B α N_0
    let γE := averageSNR E_s d_E α N_0
    let K_paper := secrecyExponentPaper γB γE r_s
    1 - ∑ i : Fin 1, ∑ j : Fin 1,
        (E_s * N_0 * partialFractionWeight b_B i * partialFractionWeight b_E j *
          Real.exp (1 / γB + 1 / γE) /
          ((2 : ℝ) ^ r_s * b_B i * b_E j * (1 + d_B ^ α))) *
        (γE * integralI1 K_paper
            (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j)) +
          integralI2 K_paper
            (bobShiftParam E_s d_B α r_s (b_B i)) (eveShiftParam E_s d_E α (b_E j))) <
      ∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y := by
  dsimp only
  have hinjE : Function.Injective b_E := fun i j _ ↦ Subsingleton.elim i j
  rw [secrecyOutageIntegralDecomposition hEs hN0 hdB hdE hrs.le hbB hbE hinjE,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  let γB := averageSNR E_s d_B α N_0
  let γE := averageSNR E_s d_E α N_0
  let K := secrecyExponent γB γE r_s
  let Kp := secrecyExponentPaper γB γE r_s
  let LB := bobShiftParam E_s d_B α r_s (b_B 0)
  let LE := eveShiftParam E_s d_E α (b_E 0)
  have hγB : 0 < γB := averageSNR_pos hEs hdB hN0
  have hγE : 0 < γE := averageSNR_pos hEs hdE hN0
  have hKp_lt_K : Kp < K := secrecyExponentPaper_lt_secrecyExponent hγB hrs
  have hKp_pos : 0 < Kp := secrecyExponentPaper_pos hγB hγE
  have hK_pos : 0 < K := secrecyExponent_pos hγB hγE
  have hLB : 0 < LB + 1 := bobShiftParam_add_one_pos hEs hdB (hbB 0) hrs.le
  have hLE : 0 < LE + 1 := eveShiftParam_add_one_pos hEs hdE (hbE 0)
  have hXiB : partialFractionWeight b_B 0 = 1 := by rw [partialFractionWeight_apply]; simp
  have hXiE : partialFractionWeight b_E 0 = 1 := by rw [partialFractionWeight_apply]; simp
  rw [hXiB, hXiE]
  have hI1_lt : integralI1 K LB LE < integralI1 Kp LB LE := by
    rw [integralI1_apply, integralI1_apply]
    have hdiff_pos :
        0 < ∫ y in Ioi (1 : ℝ),
          (Real.exp (-Kp * y) / ((LB + y) * (LE + y) ^ 2) -
            Real.exp (-K * y) / ((LB + y) * (LE + y) ^ 2)) := by
      have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi 1 := fun _ hy ↦ hy.1
      have hint_diff := (integrableOn_integralI1_integrand hKp_pos hLB hLE).sub
        (integrableOn_integralI1_integrand hK_pos hLB hLE)
      have hle :
          (∫ y in Ioo (1 : ℝ) 2,
            (Real.exp (-Kp * y) / ((LB + y) * (LE + y) ^ 2) -
              Real.exp (-K * y) / ((LB + y) * (LE + y) ^ 2))) ≤
          ∫ y in Ioi (1 : ℝ),
            (Real.exp (-Kp * y) / ((LB + y) * (LE + y) ^ 2) -
              Real.exp (-K * y) / ((LB + y) * (LE + y) ^ 2)) :=
        setIntegral_mono_set hint_diff
          (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦
            sub_nonneg.mpr (div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr (by nlinarith))
              (mul_pos (by linarith) (sq_pos_of_pos (by linarith))).le))
          (Eventually.of_forall hsub)
      let c₀ : ℝ := Real.exp (-Kp * 2) * (1 - Real.exp (-(K - Kp))) / ((LB + 2) * (LE + 2) ^ 2)
      have hc₀_pos : 0 < c₀ := by
        refine div_pos (mul_pos (Real.exp_pos _) ?_)
          (mul_pos (by linarith) (sq_pos_of_pos (by linarith)))
        rw [sub_pos, Real.exp_lt_one_iff]
        linarith
      have hconst : (∫ _ in Ioo (1 : ℝ) 2, c₀) ≤
          ∫ y in Ioo (1 : ℝ) 2,
            (Real.exp (-Kp * y) / ((LB + y) * (LE + y) ^ 2) -
              Real.exp (-K * y) / ((LB + y) * (LE + y) ^ 2)) := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hint_diff.mono_set hsub) measurableSet_Ioo fun y hy ↦ ?_
        rw [← sub_div]
        have hnum : Real.exp (-Kp * 2) * (1 - Real.exp (-(K - Kp))) ≤
            Real.exp (-Kp * y) - Real.exp (-K * y) := by
          have hfac : Real.exp (-Kp * y) - Real.exp (-K * y) =
              Real.exp (-Kp * y) * (1 - Real.exp (-(K - Kp) * y)) := by
            rw [mul_sub, mul_one, ← Real.exp_add]
            congr 2
            ring
          rw [hfac]
          refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hy.2])) ?_
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_nonneg _)
          refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
          nlinarith [hy.1]
        have hEy_pos : 0 < LE + y := by linarith [hy.1]
        have hden : (LB + y) * (LE + y) ^ 2 ≤ (LB + 2) * (LE + 2) ^ 2 :=
          mul_le_mul (by linarith [hy.2])
            (pow_le_pow_left₀ hEy_pos.le (by linarith [hy.2]) 2)
            (sq_nonneg _) (by linarith)
        exact div_le_div₀
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hy.1])))
          hnum (mul_pos (by linarith [hy.1]) (sq_pos_of_pos hEy_pos)) hden
      have hval : (∫ _ in Ioo (1 : ℝ) 2, c₀) = c₀ := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num)]
        ring
      linarith
    rw [integral_sub (integrableOn_integralI1_integrand hKp_pos hLB hLE)
      (integrableOn_integralI1_integrand hK_pos hLB hLE)] at hdiff_pos
    linarith
  have hI2_le : integralI2 K LB LE ≤ integralI2 Kp LB LE := by
    rw [integralI2_apply, integralI2_apply]
    refine setIntegral_mono_on (integrableOn_integralI2_integrand hK_pos hLB hLE)
      (integrableOn_integralI2_integrand hKp_pos hLB hLE) measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
      (mul_pos (by linarith) (by linarith)).le
  have hpref :
      0 < E_s * N_0 * 1 * 1 * Real.exp (1 / γB + 1 / γE) /
        ((2 : ℝ) ^ r_s * b_B 0 * b_E 0 * (1 + d_B ^ α)) := by
    refine div_pos (mul_pos (mul_pos (mul_pos (mul_pos hEs hN0) one_pos) one_pos) (Real.exp_pos _))
      (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos r_s) (hbB 0)) (hbE 0)) hdB)
  have hsum_lt : γE * integralI1 K LB LE + integralI2 K LB LE <
      γE * integralI1 Kp LB LE + integralI2 Kp LB LE :=
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hI1_lt hγE) hI2_le
  have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hpref
  linarith

end Papers.arxiv_1803_09090
