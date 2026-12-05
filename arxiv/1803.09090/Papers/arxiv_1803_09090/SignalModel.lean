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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Hypoexponential.PDF

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Hypoexponential.Cdf

/-!
# Wireless Signal Model, Interference-Plus-Noise Density, and SINR Distribution

This module formalizes Section II, the secrecy capacity and secrecy outage
probability definitions at the opening of Section III (Equation (4)), and the first stage
of the Appendix derivation (Equations (1)–(4) and (9)–(14)) of Dimitrios S. Karas,
Alexandros-Apostolos A. Boulogeorgos, George K. Karagiannidis, and Arumugam Nallanathan,
*Physical Layer Security in the Presence of Interference* (`arXiv:1803.09090v1`):

1. **Baseband channel and received signal model** (Equations (1)–(3)): path-loss attenuated channel
   gain `Papers.arxiv_1803_09090.channelGain`, baseband received signal
   `Papers.arxiv_1803_09090.receivedSignal`, desired signal power
   `Papers.arxiv_1803_09090.signalPower` and `Papers.arxiv_1803_09090.signalPowerReal`,
   interference-plus-noise power `Papers.arxiv_1803_09090.interferencePlusNoisePower` and
   `Papers.arxiv_1803_09090.interferencePlusNoiseReal`, and instantaneous SINR
   `Papers.arxiv_1803_09090.instantaneousSINR` and
   `Papers.arxiv_1803_09090.instantaneousSINRReal`.
2. **Secrecy capacity and secrecy outage probability** (Section III, Equation (4)): link capacity
   `Papers.arxiv_1803_09090.linkCapacity`, secrecy capacity
   `Papers.arxiv_1803_09090.secrecyCapacity`, and measure-theoretic secrecy outage probability
   `Papers.arxiv_1803_09090.secrecyOutageProb` with its logarithmic-ratio and exponential-ratio
   characterizations `Papers.arxiv_1803_09090.secrecyOutageProb_eq_logb_div` and
   `Papers.arxiv_1803_09090.secrecyOutageProb_eq_ratio_le_rpow`.
3. **Hypoexponential interference-plus-noise density and SINR distribution**
   (Appendix Equations (9)–(14)): interferer scale parameters
   `Papers.arxiv_1803_09090.interfererScale`, partial-fraction weights
   `Papers.arxiv_1803_09090.partialFractionWeight` bridged to
   `TauCeti.Probability.hypoexponentialPDFReal`, desired-signal CDF
   `Papers.arxiv_1803_09090.signalPowerCDF`, interference-plus-noise PDF
   `Papers.arxiv_1803_09090.interferencePlusNoisePDF` (and the non-integrable verbatim
   typographical variant `Papers.arxiv_1803_09090.interferencePlusNoisePDFPaper`), closed-form
   SINR CDF `Papers.arxiv_1803_09090.sinrCDF`, shifted SINR CDF
   `Papers.arxiv_1803_09090.shiftedSinrCDF`, shifted SINR PDF
   `Papers.arxiv_1803_09090.shiftedSinrPDF`, and the measure-theoretic independent-quotient CDF
   bridge `Papers.arxiv_1803_09090.measureReal_div_le_eq_integral_Ioi`.

## Main declarations

- `Papers.arxiv_1803_09090.channelGain`, `Papers.arxiv_1803_09090.receivedSignal`,
  `Papers.arxiv_1803_09090.signalPower`, `Papers.arxiv_1803_09090.signalPowerReal`,
  `Papers.arxiv_1803_09090.interferencePlusNoisePower`,
  `Papers.arxiv_1803_09090.interferencePlusNoiseReal`,
  `Papers.arxiv_1803_09090.instantaneousSINR`,
  `Papers.arxiv_1803_09090.instantaneousSINRReal`: baseband signal and SINR model.
- `Papers.arxiv_1803_09090.linkCapacity`, `Papers.arxiv_1803_09090.secrecyCapacity`,
  `Papers.arxiv_1803_09090.secrecyOutageProb`,
  `Papers.arxiv_1803_09090.secrecyOutageProb_eq_logb_div`,
  `Papers.arxiv_1803_09090.secrecyOutageProb_eq_ratio_le_rpow`: link capacity, secrecy capacity,
  and secrecy outage probability characterizations.
- `Papers.arxiv_1803_09090.interfererScale`,
  `Papers.arxiv_1803_09090.partialFractionWeight`,
  `Papers.arxiv_1803_09090.sum_partialFractionWeight_eq_one`,
  `Papers.arxiv_1803_09090.signalPowerCDF`,
  `Papers.arxiv_1803_09090.interferencePlusNoisePDF`,
  `Papers.arxiv_1803_09090.interferencePlusNoisePDF_eq_hypoexponentialPDFReal`,
  `Papers.arxiv_1803_09090.not_integrableOn_interferencePlusNoisePDFPaper`: hypoexponential
  partial-fraction expansion of the interference-plus-noise density.
- `Papers.arxiv_1803_09090.sinrCDF`,
  `Papers.arxiv_1803_09090.integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sub`,
  `Papers.arxiv_1803_09090.integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF`,
  `Papers.arxiv_1803_09090.shiftedSinrCDF`, `Papers.arxiv_1803_09090.shiftedSinrPDF`,
  `Papers.arxiv_1803_09090.hasDerivAt_shiftedSinrCDF`,
  `Papers.arxiv_1803_09090.integrableOn_shiftedSinrPDF_Ioi`,
  `Papers.arxiv_1803_09090.integral_Ioi_shiftedSinrPDF_eq_one`,
  `Papers.arxiv_1803_09090.measureReal_div_le_eq_integral_Ioi`,
  `Papers.arxiv_1803_09090.sinr_measureReal_le_eq_sinrCDF`: closed-form SINR and shifted-SINR
  distributions.

## Source correspondence

- `manuscript.tex` (`arXiv:1803.09090v1`):
  - Section II, Equations (1), (2), and (3):
    `Papers.arxiv_1803_09090.channelGain`, `Papers.arxiv_1803_09090.receivedSignal`,
    `Papers.arxiv_1803_09090.instantaneousSINR`,
    `Papers.arxiv_1803_09090.instantaneousSINRReal`.
  - Section III, Equation (4) (lines 134–144) and Appendix lines 273–284:
    `Papers.arxiv_1803_09090.linkCapacity`, `Papers.arxiv_1803_09090.secrecyCapacity`,
    `Papers.arxiv_1803_09090.secrecyOutageProb`,
    `Papers.arxiv_1803_09090.secrecyOutageProb_eq_logb_div`,
    `Papers.arxiv_1803_09090.secrecyOutageProb_eq_ratio_le_rpow`.
  - Appendix Equation (9):
    `Papers.arxiv_1803_09090.measureReal_div_le_eq_integral_Ioi`,
    `Papers.arxiv_1803_09090.sinr_measureReal_le_eq_integral_Ioi`.
  - Appendix Equation (10):
    `Papers.arxiv_1803_09090.interferencePlusNoisePDF`,
    `Papers.arxiv_1803_09090.interferencePlusNoisePDF_eq_hypoexponentialPDFReal`,
    `Papers.arxiv_1803_09090.interferencePlusNoisePDFPaper`,
    `Papers.arxiv_1803_09090.not_integrableOn_interferencePlusNoisePDFPaper`.
  - Appendix Equations (11) and (12) (lines 310–318):
    `Papers.arxiv_1803_09090.sinrCDF`,
    `Papers.arxiv_1803_09090.integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sub`,
    `Papers.arxiv_1803_09090.integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF`,
    `Papers.arxiv_1803_09090.sinr_measureReal_le_eq_sinrCDF`.
  - Appendix Equations (13) and (14):
    `Papers.arxiv_1803_09090.shiftedSinrCDF`, `Papers.arxiv_1803_09090.shiftedSinrPDF`,
    `Papers.arxiv_1803_09090.hasDerivAt_shiftedSinrCDF`,
    `Papers.arxiv_1803_09090.integrableOn_shiftedSinrPDF_Ioi`,
    `Papers.arxiv_1803_09090.integral_Ioi_shiftedSinrPDF_eq_one`.

## Formalization notes

- In Appendix Equation (10) (`manuscript.tex` line 303), the exponent in
  the interference-plus-noise density is printed with a positive sign as
  $\exp((x - N_0)/b_{\mathcal{X}i})$, whereas the next display Equation (11)
  (line 311) uses the negative exponent
  $\exp(-(y - N_0)/b_{\mathcal{X}i})$. For $b_{\mathcal{X}i} > 0$, the positive-exponent expression
  is not integrable on $(N_0, \infty)$
  (`Papers.arxiv_1803_09090.not_integrableOn_interferencePlusNoisePDFPaper`), while the
  negative-exponent expression `Papers.arxiv_1803_09090.interferencePlusNoisePDF` agrees with the
  shifted hypoexponential density and integrates to $1$ on $(N_0, \infty)$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_1803_09090

/-! ### Section II: Baseband Channel, Received Signal, and Instantaneous SINR Model -/

/-- Baseband channel gain $h_{\mathcal{X}} = g_{\mathcal{X}} / \sqrt{1 + d_{\mathcal{X}}^\alpha}$
between a transmitter at distance $d$ with path-loss exponent $\alpha$ and fading coefficient
$g \in \mathbb{C}$. -/
def channelGain (g : ℂ) (d α : ℝ) : ℂ :=
  g / (Real.sqrt (1 + d ^ α) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_1803_09090.channelGain`. -/
lemma channelGain_def :
    channelGain = fun (g : ℂ) (d α : ℝ) ↦ g / (Real.sqrt (1 + d ^ α) : ℂ) := rfl

@[simp, grind =]
lemma channelGain_apply (g : ℂ) (d α : ℝ) :
    channelGain g d α = g / (Real.sqrt (1 + d ^ α) : ℂ) := rfl

/-- When $1 + d^\alpha \ge 0$, the squared complex norm of `channelGain g d α` equals
$|g|^2 / (1 + d^\alpha)$. -/
theorem normSq_channelGain (g : ℂ) {d α : ℝ} (hd : 0 ≤ 1 + d ^ α) :
    Complex.normSq (channelGain g d α) = Complex.normSq g / (1 + d ^ α) := by
  rw [channelGain_apply, map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt hd]

/-- Baseband equivalent received signal $y_{\mathcal{X}} = h_{\mathcal{X}} x +
\sum_{i=1}^M h_{\mathcal{X}i} x_i + n_{\mathcal{X}}$ at receiver $\mathcal{X} \in \{B, E\}$ in the
presence of $M$ co-channel interferers and additive noise $n$. -/
def receivedSignal {M : ℕ} (h x : ℂ) (hI xI : Fin M → ℂ) (n : ℂ) : ℂ :=
  h * x + (∑ i, hI i * xI i) + n

/-- Definitional unfolding of `Papers.arxiv_1803_09090.receivedSignal`. -/
lemma receivedSignal_def {M : ℕ} :
    receivedSignal (M := M) =
      fun (h x : ℂ) (hI xI : Fin M → ℂ) (n : ℂ) ↦ h * x + (∑ i, hI i * xI i) + n := rfl

@[simp, grind =]
lemma receivedSignal_apply {M : ℕ} (h x : ℂ) (hI xI : Fin M → ℂ) (n : ℂ) :
    receivedSignal h x hI xI n = h * x + (∑ i, hI i * xI i) + n := rfl

/-- Instantaneous received desired-signal power $A_{\mathcal{X}} =
\frac{E_s}{1 + d_{\mathcal{X}}^\alpha} |g_{\mathcal{X}}|^2$ for complex fading gain
$g \in \mathbb{C}$. -/
def signalPower (E_s d α : ℝ) (g : ℂ) : ℝ :=
  E_s / (1 + d ^ α) * Complex.normSq g

/-- Definitional unfolding of `Papers.arxiv_1803_09090.signalPower`. -/
lemma signalPower_def :
    signalPower = fun (E_s d α : ℝ) (g : ℂ) ↦ E_s / (1 + d ^ α) * Complex.normSq g := rfl

@[simp, grind =]
lemma signalPower_apply (E_s d α : ℝ) (g : ℂ) :
    signalPower E_s d α g = E_s / (1 + d ^ α) * Complex.normSq g := rfl

/-- Instantaneous received desired-signal power $A_{\mathcal{X}} =
\frac{E_s}{1 + d_{\mathcal{X}}^\alpha} \gamma_0$ parameterized directly by the real squared fading
gain $\gamma_0 = |g_{\mathcal{X}}|^2 \in \mathbb{R}$. -/
def signalPowerReal (E_s d α γ0 : ℝ) : ℝ :=
  E_s / (1 + d ^ α) * γ0

/-- Definitional unfolding of `Papers.arxiv_1803_09090.signalPowerReal`. -/
lemma signalPowerReal_def :
    signalPowerReal = fun (E_s d α γ0 : ℝ) ↦ E_s / (1 + d ^ α) * γ0 := rfl

@[simp, grind =]
lemma signalPowerReal_apply (E_s d α γ0 : ℝ) :
    signalPowerReal E_s d α γ0 = E_s / (1 + d ^ α) * γ0 := rfl

/-- Compatibility between `signalPower` and `signalPowerReal` at $\gamma_0 = |g|^2$. -/
theorem signalPower_eq_signalPowerReal (E_s d α : ℝ) (g : ℂ) :
    signalPower E_s d α g = signalPowerReal E_s d α (Complex.normSq g) := rfl

/-- Expressing `signalPower` via the squared norm of the attenuated channel gain `channelGain`. -/
theorem signalPower_eq_mul_normSq_channelGain (E_s : ℝ) (g : ℂ) {d α : ℝ} (hd : 0 ≤ 1 + d ^ α) :
    signalPower E_s d α g = E_s * Complex.normSq (channelGain g d α) := by
  rw [signalPower_apply, normSq_channelGain g hd]
  ring

/-- Instantaneous interference-plus-noise power
$B_{\mathcal{X}} = N_0 + \sum_{i=1}^M |g_{\mathcal{X}i}|^2
\frac{E_{si}}{1 + d_{\mathcal{X}i}^\alpha}$
for complex fading coefficients $g_i : \mathrm{Fin}\,M \to \mathbb{C}$. -/
def interferencePlusNoisePower {M : ℕ} (N_0 α : ℝ) (E_si d_i : Fin M → ℝ) (g_i : Fin M → ℂ) : ℝ :=
  N_0 + ∑ i, Complex.normSq (g_i i) * (E_si i / (1 + d_i i ^ α))

/-- Definitional unfolding of `Papers.arxiv_1803_09090.interferencePlusNoisePower`. -/
lemma interferencePlusNoisePower_def {M : ℕ} :
    interferencePlusNoisePower (M := M) =
      fun (N_0 α : ℝ) (E_si d_i : Fin M → ℝ) (g_i : Fin M → ℂ) ↦
        N_0 + ∑ i, Complex.normSq (g_i i) * (E_si i / (1 + d_i i ^ α)) := rfl

@[simp, grind =]
lemma interferencePlusNoisePower_apply {M : ℕ} (N_0 α : ℝ) (E_si d_i : Fin M → ℝ)
    (g_i : Fin M → ℂ) :
    interferencePlusNoisePower N_0 α E_si d_i g_i =
      N_0 + ∑ i, Complex.normSq (g_i i) * (E_si i / (1 + d_i i ^ α)) := rfl

/-- Instantaneous interference-plus-noise power $B_{\mathcal{X}} = N_0 + \sum_{i=1}^M w_i$
parameterized directly by the real received interferer powers $w_i \in \mathbb{R}$. -/
def interferencePlusNoiseReal {M : ℕ} (N_0 : ℝ) (w : Fin M → ℝ) : ℝ :=
  N_0 + ∑ i, w i

/-- Definitional unfolding of `Papers.arxiv_1803_09090.interferencePlusNoiseReal`. -/
lemma interferencePlusNoiseReal_def {M : ℕ} :
    interferencePlusNoiseReal (M := M) = fun (N_0 : ℝ) (w : Fin M → ℝ) ↦ N_0 + ∑ i, w i := rfl

@[simp, grind =]
lemma interferencePlusNoiseReal_apply {M : ℕ} (N_0 : ℝ) (w : Fin M → ℝ) :
    interferencePlusNoiseReal N_0 w = N_0 + ∑ i, w i := rfl

/-- Compatibility between `interferencePlusNoisePower` and `interferencePlusNoiseReal`. -/
theorem interferencePlusNoisePower_eq_interferencePlusNoiseReal {M : ℕ} (N_0 α : ℝ)
    (E_si d_i : Fin M → ℝ) (g_i : Fin M → ℂ) :
    interferencePlusNoisePower N_0 α E_si d_i g_i =
      interferencePlusNoiseReal N_0
        (fun i ↦ Complex.normSq (g_i i) * (E_si i / (1 + d_i i ^ α))) := rfl

/-- Instantaneous signal-to-interference-and-noise ratio (SINR)
$\gamma_{\mathcal{X}} = \frac{\frac{E_s}{1 + d_{\mathcal{X}}^\alpha} |g_{\mathcal{X}}|^2}
{N_0 + \sum_{i=1}^M |g_{\mathcal{X}i}|^2 \frac{E_{si}}{1 + d_{\mathcal{X}i}^\alpha}}$ at receiver
$\mathcal{X} \in \{B, E\}$. -/
def instantaneousSINR {M : ℕ} (E_s N_0 d α : ℝ) (E_si d_i : Fin M → ℝ) (g : ℂ)
    (g_i : Fin M → ℂ) : ℝ :=
  signalPower E_s d α g / interferencePlusNoisePower N_0 α E_si d_i g_i

/-- Definitional unfolding of `Papers.arxiv_1803_09090.instantaneousSINR`. -/
lemma instantaneousSINR_def {M : ℕ} :
    instantaneousSINR (M := M) =
      fun (E_s N_0 d α : ℝ) (E_si d_i : Fin M → ℝ) (g : ℂ) (g_i : Fin M → ℂ) ↦
        signalPower E_s d α g / interferencePlusNoisePower N_0 α E_si d_i g_i := rfl

@[simp, grind =]
lemma instantaneousSINR_apply {M : ℕ} (E_s N_0 d α : ℝ) (E_si d_i : Fin M → ℝ) (g : ℂ)
    (g_i : Fin M → ℂ) :
    instantaneousSINR E_s N_0 d α E_si d_i g g_i =
      signalPower E_s d α g / interferencePlusNoisePower N_0 α E_si d_i g_i := rfl

/-- Instantaneous SINR $\gamma_{\mathcal{X}} = A_{\mathcal{X}} / B_{\mathcal{X}}$ parameterized by
the real desired-fading power $\gamma_0 \in \mathbb{R}$ and real interferer powers
$w : \mathrm{Fin}\,M \to \mathbb{R}$. -/
def instantaneousSINRReal {M : ℕ} (E_s N_0 d α : ℝ) (γ0 : ℝ) (w : Fin M → ℝ) : ℝ :=
  signalPowerReal E_s d α γ0 / interferencePlusNoiseReal N_0 w

/-- Definitional unfolding of `Papers.arxiv_1803_09090.instantaneousSINRReal`. -/
lemma instantaneousSINRReal_def {M : ℕ} :
    instantaneousSINRReal (M := M) =
      fun (E_s N_0 d α : ℝ) (γ0 : ℝ) (w : Fin M → ℝ) ↦
        signalPowerReal E_s d α γ0 / interferencePlusNoiseReal N_0 w := rfl

@[simp, grind =]
lemma instantaneousSINRReal_apply {M : ℕ} (E_s N_0 d α : ℝ) (γ0 : ℝ) (w : Fin M → ℝ) :
    instantaneousSINRReal E_s N_0 d α γ0 w =
      signalPowerReal E_s d α γ0 / interferencePlusNoiseReal N_0 w := rfl

/-- Nonnegativity of `instantaneousSINRReal` for nonnegative signal energy, noise power, path-loss
denominator, and fading powers. -/
theorem instantaneousSINRReal_nonneg {M : ℕ} {E_s N_0 d α γ0 : ℝ} {w : Fin M → ℝ}
    (hEs : 0 ≤ E_s) (hN0 : 0 ≤ N_0) (hd : 0 ≤ 1 + d ^ α) (hγ0 : 0 ≤ γ0)
    (hw : ∀ i, 0 ≤ w i) :
    0 ≤ instantaneousSINRReal E_s N_0 d α γ0 w := by
  rw [instantaneousSINRReal_apply, signalPowerReal_apply, interferencePlusNoiseReal_apply]
  exact div_nonneg (mul_nonneg (div_nonneg hEs hd) hγ0)
    (add_nonneg hN0 (sum_nonneg fun i _ ↦ hw i))

/-! ### Section III: Link Capacity, Secrecy Capacity, and Secrecy Outage Probability -/

/-- Instantaneous Shannon link capacity $C_{\mathcal{X}} = \log_2(\gamma_{\mathcal{X}} + 1)$ in
bits/s/Hz as a function of the instantaneous SINR $\gamma_{\mathcal{X}}$. -/
def linkCapacity (γ : ℝ) : ℝ :=
  Real.logb 2 (γ + 1)

/-- Definitional unfolding of `Papers.arxiv_1803_09090.linkCapacity`. -/
lemma linkCapacity_def : linkCapacity = fun γ : ℝ ↦ Real.logb 2 (γ + 1) := rfl

@[simp, grind =]
lemma linkCapacity_apply (γ : ℝ) : linkCapacity γ = Real.logb 2 (γ + 1) := rfl

/-- Instantaneous secrecy capacity difference $C_B - C_E = \log_2(\gamma_B + 1) -
\log_2(\gamma_E + 1)$ between the legitimate Alice–Bob link and the Alice–Eve link. -/
def secrecyCapacity (γ_B γ_E : ℝ) : ℝ :=
  linkCapacity γ_B - linkCapacity γ_E

/-- Definitional unfolding of `Papers.arxiv_1803_09090.secrecyCapacity`. -/
lemma secrecyCapacity_def :
    secrecyCapacity = fun γ_B γ_E : ℝ ↦ linkCapacity γ_B - linkCapacity γ_E := rfl

@[simp, grind =]
lemma secrecyCapacity_apply (γ_B γ_E : ℝ) :
    secrecyCapacity γ_B γ_E = linkCapacity γ_B - linkCapacity γ_E := rfl

/-- When $\gamma_B > -1$ and $\gamma_E > -1$, the secrecy capacity $C_B - C_E$ equals
$\log_2\left(\frac{\gamma_B + 1}{\gamma_E + 1}\right)$. -/
theorem secrecyCapacity_eq_logb_div {γ_B γ_E : ℝ} (hB : -1 < γ_B) (hE : -1 < γ_E) :
    secrecyCapacity γ_B γ_E = Real.logb 2 ((γ_B + 1) / (γ_E + 1)) := by
  rw [secrecyCapacity_apply, linkCapacity_apply, linkCapacity_apply,
    Real.logb_div (by linarith) (by linarith)]

/-- When $\gamma_B > -1$ and $\gamma_E > -1$, the secrecy outage condition $C_B - C_E \le r_s$ is
equivalent to $\frac{\gamma_B + 1}{\gamma_E + 1} \le 2^{r_s}$. -/
theorem secrecyCapacity_le_iff_div_le_rpow {γ_B γ_E r_s : ℝ} (hB : -1 < γ_B) (hE : -1 < γ_E) :
    secrecyCapacity γ_B γ_E ≤ r_s ↔ (γ_B + 1) / (γ_E + 1) ≤ (2 : ℝ) ^ r_s := by
  have hB1 : 0 < γ_B + 1 := by linarith
  have hE1 : 0 < γ_E + 1 := by linarith
  rw [secrecyCapacity_eq_logb_div hB hE,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos hB1 hE1)]

/-- Secrecy outage probability $P_o(r_s) = \mathbb{P}(C_B - C_E \le r_s)$ on a probability space
$(\Omega, \mathcal{F}, P)$ for SINR random variables $\gamma_B, \gamma_E : \Omega \to \mathbb{R}$
and target secrecy rate $r_s \in \mathbb{R}$. -/
def secrecyOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ_B γ_E : Ω → ℝ)
    (r_s : ℝ) : ℝ :=
  P.real {ω | secrecyCapacity (γ_B ω) (γ_E ω) ≤ r_s}

/-- Definitional unfolding of `Papers.arxiv_1803_09090.secrecyOutageProb`. -/
lemma secrecyOutageProb_def {Ω : Type*} [MeasurableSpace Ω] :
    secrecyOutageProb (Ω := Ω) =
      fun (P : Measure Ω) (γ_B γ_E : Ω → ℝ) (r_s : ℝ) ↦
        P.real {ω | secrecyCapacity (γ_B ω) (γ_E ω) ≤ r_s} := rfl

@[simp, grind =]
lemma secrecyOutageProb_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ_B γ_E : Ω → ℝ)
    (r_s : ℝ) :
    secrecyOutageProb P γ_B γ_E r_s = P.real {ω | secrecyCapacity (γ_B ω) (γ_E ω) ≤ r_s} := rfl

/-- Logarithmic-ratio form of the secrecy outage probability:
$P_o(r_s) = \mathbb{P}\left(\log_2\left(\frac{\gamma_B + 1}{\gamma_E + 1}\right) \le r_s\right)$
whenever $\gamma_B > -1$ and $\gamma_E > -1$ almost surely. -/
theorem secrecyOutageProb_eq_logb_div {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {γ_B γ_E : Ω → ℝ} (r_s : ℝ) (hB : ∀ᵐ ω ∂P, -1 < γ_B ω) (hE : ∀ᵐ ω ∂P, -1 < γ_E ω) :
    secrecyOutageProb P γ_B γ_E r_s =
      P.real {ω | Real.logb 2 ((γ_B ω + 1) / (γ_E ω + 1)) ≤ r_s} := by
  rw [secrecyOutageProb_apply, measureReal_def, measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hB, hE] with ω hBω hEω
  simp only [secrecyCapacity_eq_logb_div hBω hEω]

/-- Shifted-SINR ratio form of the secrecy outage probability:
$P_o(r_s) = \mathbb{P}\left(\frac{\gamma_B + 1}{\gamma_E + 1} \le 2^{r_s}\right)$ whenever
$\gamma_B > -1$ and $\gamma_E > -1$ almost surely. -/
theorem secrecyOutageProb_eq_ratio_le_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {γ_B γ_E : Ω → ℝ} (r_s : ℝ) (hB : ∀ᵐ ω ∂P, -1 < γ_B ω) (hE : ∀ᵐ ω ∂P, -1 < γ_E ω) :
    secrecyOutageProb P γ_B γ_E r_s =
      P.real {ω | (γ_B ω + 1) / (γ_E ω + 1) ≤ (2 : ℝ) ^ r_s} := by
  rw [secrecyOutageProb_apply, measureReal_def, measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hB, hE] with ω hBω hEω
  exact secrecyCapacity_le_iff_div_le_rpow hBω hEω

/-! ### Appendix: Hypoexponential Partial-Fraction Weights and Fading Distributions -/

/-- Interferer scale parameter $b_{\mathcal{X}i} = \frac{E_{si}}{2(1 + d_{\mathcal{X}i}^\alpha)}$
for the $i$-th interferer at distance $d_i$ from receiver $\mathcal{X}$ with transmit energy
$E_{si}$ and path-loss exponent $\alpha$. -/
def interfererScale (E_si d_i α : ℝ) : ℝ :=
  E_si / (2 * (1 + d_i ^ α))

/-- Definitional unfolding of `Papers.arxiv_1803_09090.interfererScale`. -/
lemma interfererScale_def :
    interfererScale = fun E_si d_i α : ℝ ↦ E_si / (2 * (1 + d_i ^ α)) := rfl

@[simp, grind =]
lemma interfererScale_apply (E_si d_i α : ℝ) :
    interfererScale E_si d_i α = E_si / (2 * (1 + d_i ^ α)) := rfl

/-- Strict positivity of `interfererScale E_si d_i α` for $E_{si} > 0$ and $1 + d_i^\alpha > 0$. -/
theorem interfererScale_pos {E_si d_i α : ℝ} (hE : 0 < E_si) (hd : 0 < 1 + d_i ^ α) :
    0 < interfererScale E_si d_i α :=
  div_pos hE (mul_pos two_pos hd)

/-- Partial-fraction weight
$\Xi_{\mathcal{X}}(i) = \prod_{j \ne i}
\frac{b_{\mathcal{X}i}}{b_{\mathcal{X}i} - b_{\mathcal{X}j}}$
in the hypoexponential expansion of the sum of $M$ independent exponential interferer powers with
scale parameters $b : \mathrm{Fin}\,M \to \mathbb{R}$. -/
def partialFractionWeight {M : ℕ} (b : Fin M → ℝ) (i : Fin M) : ℝ :=
  ∏ j ∈ univ.erase i, (b i / (b i - b j))

/-- Definitional unfolding of `Papers.arxiv_1803_09090.partialFractionWeight`. -/
lemma partialFractionWeight_def {M : ℕ} :
    partialFractionWeight (M := M) =
      fun (b : Fin M → ℝ) (i : Fin M) ↦ ∏ j ∈ univ.erase i, (b i / (b i - b j)) := rfl

@[simp, grind =]
lemma partialFractionWeight_apply {M : ℕ} (b : Fin M → ℝ) (i : Fin M) :
    partialFractionWeight b i = ∏ j ∈ univ.erase i, (b i / (b i - b j)) := rfl

/-- Rewriting `partialFractionWeight b i` in terms of the reciprocal exponential rates
$r_j = b_j^{-1}$: for nonzero scales $b_j \ne 0$,
$\prod_{j \ne i} \frac{b_i}{b_i - b_j} = \prod_{j \ne i} \frac{b_j^{-1}}{b_j^{-1} - b_i^{-1}}$. -/
theorem partialFractionWeight_eq_inv_sub {M : ℕ} {b : Fin M → ℝ} (hb : ∀ j, b j ≠ 0)
    (i : Fin M) :
    partialFractionWeight b i =
      ∏ j ∈ univ.erase i, ((b j)⁻¹ / ((b j)⁻¹ - (b i)⁻¹)) := by
  rw [partialFractionWeight_apply]
  refine prod_congr rfl fun j _ ↦ ?_
  have hbi := hb i
  have hbj := hb j
  field_simp

/-- For $M \ge 1$ and pairwise distinct nonzero scale parameters $b_1, \dots, b_M$, the
partial-fraction weights sum to unity: $\sum_{i=1}^M \Xi_{\mathcal{X}}(i) = 1$. -/
theorem sum_partialFractionWeight_eq_one {M : ℕ} [Nonempty (Fin M)] {b : Fin M → ℝ}
    (hb : ∀ i, b i ≠ 0) (hinj : Function.Injective b) :
    ∑ i, partialFractionWeight b i = 1 := by
  let r : Fin M → ℝ := fun i ↦ (b i)⁻¹
  have hr : ∀ i, r i ≠ 0 := fun i ↦ inv_ne_zero (hb i)
  have hrinj : Function.Injective r := fun i j hij ↦ hinj (inv_injective hij)
  have hsum := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow (r := r) hr
  rw [sum_image fun i _ j _ h ↦ hrinj h] at hsum
  rw [← hsum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow_mul_of_injective
    hrinj (hr i) (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1, partialFractionWeight_eq_inv_sub hb i]

/-- Desired-signal power cumulative distribution function
$F_{A_{\mathcal{X}}}(x) = 1 - \exp\left(-\frac{1 + d_{\mathcal{X}}^\alpha}{E_s} x\right)$
from Appendix line 301. -/
def signalPowerCDF (E_s d α x : ℝ) : ℝ :=
  1 - Real.exp (-((1 + d ^ α) / E_s * x))

/-- Definitional unfolding of `Papers.arxiv_1803_09090.signalPowerCDF`. -/
lemma signalPowerCDF_def :
    signalPowerCDF = fun E_s d α x : ℝ ↦ 1 - Real.exp (-((1 + d ^ α) / E_s * x)) := rfl

@[simp, grind =]
lemma signalPowerCDF_apply (E_s d α x : ℝ) :
    signalPowerCDF E_s d α x = 1 - Real.exp (-((1 + d ^ α) / E_s * x)) := rfl

/-- For $x \ge 0$, $E_s > 0$, and $1 + d^\alpha > 0$, `signalPowerCDF E_s d α x` coincides with
the cumulative distribution function of `expMeasure ((1 + d ^ α) / E_s)`. -/
theorem signalPowerCDF_eq_cdf_expMeasure {E_s d α x : ℝ} (hEs : 0 < E_s) (hd : 0 < 1 + d ^ α)
    (hx : 0 ≤ x) :
    signalPowerCDF E_s d α x = cdf (expMeasure ((1 + d ^ α) / E_s)) x := by
  rw [cdf_expMeasure_eq (div_pos hd hEs), ite_eq_left hx, signalPowerCDF_apply]

/-- Repaired interference-plus-noise probability density function
$f_{B_{\mathcal{X}}}(x) = \sum_{i=1}^M \frac{\Xi_{\mathcal{X}}(i)}{b_{\mathcal{X}i}}
\exp\left(-\frac{x - N_0}{b_{\mathcal{X}i}}\right)$ on $(N_0, \infty)$ corresponding to Appendix
Equations (10) and (11). -/
def interferencePlusNoisePDF {M : ℕ} (N_0 : ℝ) (b : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ i, partialFractionWeight b i / b i * Real.exp (-((x - N_0) / b i))

/-- Definitional unfolding of `Papers.arxiv_1803_09090.interferencePlusNoisePDF`. -/
lemma interferencePlusNoisePDF_def {M : ℕ} :
    interferencePlusNoisePDF (M := M) =
      fun (N_0 : ℝ) (b : Fin M → ℝ) (x : ℝ) ↦
        ∑ i, partialFractionWeight b i / b i * Real.exp (-((x - N_0) / b i)) := rfl

@[simp, grind =]
lemma interferencePlusNoisePDF_apply {M : ℕ} (N_0 : ℝ) (b : Fin M → ℝ) (x : ℝ) :
    interferencePlusNoisePDF N_0 b x =
      ∑ i, partialFractionWeight b i / b i * Real.exp (-((x - N_0) / b i)) := rfl

/-- Verbatim typographical expression from Appendix Equation (10) (
`manuscript.tex` line 303) with a positive exponent $\exp((x - N_0) / b_{\mathcal{X}i})$. -/
def interferencePlusNoisePDFPaper {M : ℕ} (N_0 : ℝ) (b : Fin M → ℝ) (x : ℝ) : ℝ :=
  ∑ i, partialFractionWeight b i / b i * Real.exp ((x - N_0) / b i)

/-- Definitional unfolding of `Papers.arxiv_1803_09090.interferencePlusNoisePDFPaper`. -/
lemma interferencePlusNoisePDFPaper_def {M : ℕ} :
    interferencePlusNoisePDFPaper (M := M) =
      fun (N_0 : ℝ) (b : Fin M → ℝ) (x : ℝ) ↦
        ∑ i, partialFractionWeight b i / b i * Real.exp ((x - N_0) / b i) := rfl

@[simp, grind =]
lemma interferencePlusNoisePDFPaper_apply {M : ℕ} (N_0 : ℝ) (b : Fin M → ℝ) (x : ℝ) :
    interferencePlusNoisePDFPaper N_0 b x =
      ∑ i, partialFractionWeight b i / b i * Real.exp ((x - N_0) / b i) := rfl

/-- On $(N_0, \infty)$, `interferencePlusNoisePDF N_0 b x` is the shifted hypoexponential density
`TauCeti.Probability.hypoexponentialPDFReal (fun i ↦ (b i)⁻¹) (x - N_0)` for pairwise distinct
positive scale parameters $b_i > 0$. -/
theorem interferencePlusNoisePDF_eq_hypoexponentialPDFReal {M : ℕ} {N_0 : ℝ} {b : Fin M → ℝ}
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) {x : ℝ} (hx : N_0 < x) :
    interferencePlusNoisePDF N_0 b x =
      TauCeti.Probability.hypoexponentialPDFReal (fun i ↦ (b i)⁻¹) (x - N_0) := by
  have hr : ∀ i, 0 < (b i)⁻¹ := fun i ↦ inv_pos.mpr (hb i)
  have hrinj : Function.Injective (fun i ↦ (b i)⁻¹) := fun i j hij ↦ hinj (inv_injective hij)
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hr hrinj (sub_pos.mpr hx),
    interferencePlusNoisePDF_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [partialFractionWeight_eq_inv_sub (fun j ↦ (hb j).ne') i]
  have hexp : Real.exp (-((x - N_0) / b i)) = Real.exp (-((b i)⁻¹ * (x - N_0))) := by
    congr 1; ring
  rw [hexp, div_eq_mul_inv]
  ring

/-- Nonnegativity of `interferencePlusNoisePDF N_0 b x` for $x > N_0$ and pairwise distinct
positive scale parameters $b_i > 0$. -/
theorem interferencePlusNoisePDF_nonneg {M : ℕ} {N_0 : ℝ} {b : Fin M → ℝ}
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) {x : ℝ} (hx : N_0 < x) :
    0 ≤ interferencePlusNoisePDF N_0 b x := by
  rw [interferencePlusNoisePDF_eq_hypoexponentialPDFReal hb hinj hx]
  exact TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _

private lemma integrableOn_exp_neg_sub_div_Ioi {N_0 b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-((y - N_0) / b))) (Ioi N_0) := by
  have hrew : (fun y : ℝ ↦ Real.exp (-((y - N_0) / b))) =
      fun y : ℝ ↦ Real.exp (N_0 / b) * Real.exp (-b⁻¹ * y) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) N_0).const_mul _

private lemma integral_Ioi_exp_neg_sub_div {N_0 b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi N_0, Real.exp (-((y - N_0) / b)) = b := by
  have hrew : (fun y : ℝ ↦ Real.exp (-((y - N_0) / b))) =
      fun y : ℝ ↦ Real.exp (N_0 / b) * Real.exp (-b⁻¹ * y) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hb)) N_0]
  have hexp : Real.exp (N_0 / b) * Real.exp (-b⁻¹ * N_0) = 1 := by
    rw [← Real.exp_add]
    have h0 : N_0 / b + -b⁻¹ * N_0 = 0 := by ring
    rw [h0, Real.exp_zero]
  have hb0 : b ≠ 0 := hb.ne'
  calc Real.exp (N_0 / b) * (-Real.exp (-b⁻¹ * N_0) / -b⁻¹)
    _ = (Real.exp (N_0 / b) * Real.exp (-b⁻¹ * N_0)) * b := by field_simp
    _ = b := by rw [hexp, one_mul]

/-- Integrability of `interferencePlusNoisePDF N_0 b` on $(N_0, \infty)$ for positive scale
parameters $b_i > 0$. -/
theorem integrableOn_interferencePlusNoisePDF_Ioi {M : ℕ} (N_0 : ℝ) {b : Fin M → ℝ}
    (hb : ∀ i, 0 < b i) :
    IntegrableOn (interferencePlusNoisePDF N_0 b) (Ioi N_0) := by
  have hdef : interferencePlusNoisePDF N_0 b =
      fun x : ℝ ↦ ∑ i, partialFractionWeight b i / b i * Real.exp (-((x - N_0) / b i)) := rfl
  rw [hdef]
  exact integrable_finsetSum univ fun i _ ↦
    (integrableOn_exp_neg_sub_div_Ioi (hb i)).const_mul _

/-- For $M \ge 1$ and pairwise distinct positive scale parameters $b_i > 0$, the
interference-plus-noise density integrates to $1$ on $(N_0, \infty)$. -/
theorem integral_Ioi_interferencePlusNoisePDF_eq_one {M : ℕ} [Nonempty (Fin M)] (N_0 : ℝ)
    {b : Fin M → ℝ} (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) :
    ∫ y in Ioi N_0, interferencePlusNoisePDF N_0 b y = 1 := by
  simp_rw [interferencePlusNoisePDF_apply]
  rw [integral_finsetSum univ fun i _ ↦ (integrableOn_exp_neg_sub_div_Ioi (hb i)).const_mul _]
  have hterm : ∀ i ∈ (univ : Finset (Fin M)),
      (∫ y in Ioi N_0, partialFractionWeight b i / b i * Real.exp (-((y - N_0) / b i))) =
        partialFractionWeight b i := by
    intro i _
    rw [integral_const_mul, integral_Ioi_exp_neg_sub_div (hb i),
      div_mul_cancel₀ _ (hb i).ne']
  rw [sum_congr rfl hterm]
  exact sum_partialFractionWeight_eq_one (fun i ↦ (hb i).ne') hinj

/-- **Discrepancy counterexample for Appendix Equation (10)**: the verbatim positive-exponent
density `interferencePlusNoisePDFPaper N_0 b` is not integrable on $(N_0, \infty)$ even for
$M = 1$, $N_0 = 1$, and $b_0 = 1$. -/
theorem not_integrableOn_interferencePlusNoisePDFPaper :
    ¬ IntegrableOn (interferencePlusNoisePDFPaper 1 (fun _ : Fin 1 ↦ (1 : ℝ))) (Ioi (1 : ℝ)) := by
  have heq : interferencePlusNoisePDFPaper 1 (fun _ : Fin 1 ↦ (1 : ℝ)) =
      fun x : ℝ ↦ Real.exp (x - 1) := by
    ext x
    simp [interferencePlusNoisePDFPaper_apply, partialFractionWeight_apply]
  rw [heq]
  intro hint
  have hnonint : ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (1 : ℝ)) := by
    rw [integrableOn_const_iff]
    simp
  apply hnonint
  refine hint.mono' measurable_const.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
  rw [Real.norm_of_nonneg zero_le_one]
  exact (Real.one_lt_exp_iff.mpr (sub_pos.mpr hx)).le

/-! ### Appendix Equations (11)–(14): Closed-Form SINR CDF and Shifted SINR Distribution -/

/-- Closed-form cumulative distribution function of the instantaneous SINR $\gamma_{\mathcal{X}}$
from Appendix Equation (12) (`manuscript.tex` lines 315–317):
$F_{\gamma_{\mathcal{X}}}(x) = 1 - \sum_{i=1}^M \frac{E_s \Xi_{\mathcal{X}}(i)
\exp\left(-\frac{(1 + d_{\mathcal{X}}^\alpha) N_0 x}{E_s}\right)}
{E_s + (1 + d_{\mathcal{X}}^\alpha) b_{\mathcal{X}i} x}$. -/
def sinrCDF {M : ℕ} (E_s N_0 d α : ℝ) (b : Fin M → ℝ) (x : ℝ) : ℝ :=
  1 - ∑ i, E_s * partialFractionWeight b i *
    Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) / (E_s + (1 + d ^ α) * b i * x)

/-- Definitional unfolding of `Papers.arxiv_1803_09090.sinrCDF`. -/
lemma sinrCDF_def {M : ℕ} :
    sinrCDF (M := M) =
      fun (E_s N_0 d α : ℝ) (b : Fin M → ℝ) (x : ℝ) ↦
        1 - ∑ i, E_s * partialFractionWeight b i *
          Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) / (E_s + (1 + d ^ α) * b i * x) := rfl

@[simp, grind =]
lemma sinrCDF_apply {M : ℕ} (E_s N_0 d α : ℝ) (b : Fin M → ℝ) (x : ℝ) :
    sinrCDF E_s N_0 d α b x =
      1 - ∑ i, E_s * partialFractionWeight b i *
        Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) / (E_s + (1 + d ^ α) * b i * x) := rfl

/-- At $x = 0$, the closed-form SINR CDF `sinrCDF E_s N_0 d α b 0` vanishes for $M \ge 1$,
$E_s \ne 0$, and pairwise distinct nonzero scale parameters $b_i$. -/
theorem sinrCDF_zero {M : ℕ} [Nonempty (Fin M)] {E_s N_0 d α : ℝ} {b : Fin M → ℝ}
    (hEs : E_s ≠ 0) (hb : ∀ i, b i ≠ 0) (hinj : Function.Injective b) :
    sinrCDF E_s N_0 d α b 0 = 0 := by
  rw [sinrCDF_apply]
  have hsum : (∑ i, E_s * partialFractionWeight b i *
      Real.exp (-((1 + d ^ α) * N_0 * 0 / E_s)) / (E_s + (1 + d ^ α) * b i * 0)) =
      ∑ i, partialFractionWeight b i := by
    refine sum_congr rfl fun i _ ↦ ?_
    simp [hEs]
  rw [hsum, sum_partialFractionWeight_eq_one hb hinj, sub_self]

private lemma integrableOn_laplace_term_Ioi {E_s N_0 d α b x : ℝ} (hEs : 0 < E_s)
    (hd : 0 < 1 + d ^ α) (hb : 0 < b) (hx : 0 ≤ x) :
    IntegrableOn
      (fun y : ℝ ↦ Real.exp (-((1 + d ^ α) / E_s * (y * x) + (y - N_0) / b)))
      (Ioi N_0) := by
  let c : ℝ := (1 + d ^ α) * x / E_s + b⁻¹
  have hc : 0 < c := add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hd.le hx) hEs.le)
    (inv_pos.mpr hb)
  have hrew : (fun y : ℝ ↦ Real.exp (-((1 + d ^ α) / E_s * (y * x) + (y - N_0) / b))) =
      fun y : ℝ ↦ Real.exp (N_0 / b) * Real.exp (-c * y) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  rw [hrew]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) N_0).const_mul _

private lemma integral_Ioi_laplace_term {E_s N_0 d α b x : ℝ} (hEs : 0 < E_s)
    (hd : 0 < 1 + d ^ α) (hb : 0 < b) (hx : 0 ≤ x) :
    ∫ y in Ioi N_0, Real.exp (-((1 + d ^ α) / E_s * (y * x) + (y - N_0) / b)) =
      E_s * b * Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) / (E_s + (1 + d ^ α) * b * x) := by
  let c : ℝ := (1 + d ^ α) * x / E_s + b⁻¹
  have hc : 0 < c := add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hd.le hx) hEs.le)
    (inv_pos.mpr hb)
  have hrew : (fun y : ℝ ↦ Real.exp (-((1 + d ^ α) / E_s * (y * x) + (y - N_0) / b))) =
      fun y : ℝ ↦ Real.exp (N_0 / b) * Real.exp (-c * y) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  rw [hrew, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) N_0]
  have hexp : Real.exp (N_0 / b) * Real.exp (-c * N_0) =
      Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hc_eq : c = (E_s + (1 + d ^ α) * b * x) / (E_s * b) := by
    dsimp [c]
    have hEs0 := hEs.ne'
    have hb0 := hb.ne'
    field_simp
    ring
  calc Real.exp (N_0 / b) * (-Real.exp (-c * N_0) / -c)
    _ = (Real.exp (N_0 / b) * Real.exp (-c * N_0)) / c := by
        rw [neg_div_neg_eq, mul_div_assoc']
    _ = Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) / c := by rw [hexp]
    _ = Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) /
          ((E_s + (1 + d ^ α) * b * x) / (E_s * b)) := by rw [hc_eq]
    _ = E_s * b * Real.exp (-((1 + d ^ α) * N_0 * x / E_s)) /
          (E_s + (1 + d ^ α) * b * x) := by
        rw [div_div_eq_mul_div]
        ring

/-- **Appendix Equation (11)**: substituting `signalPowerCDF` and
`interferencePlusNoisePDF` into the SINR conditioning integral
$\int_{N_0}^\infty F_{A_{\mathcal{X}}}(y x) f_{B_{\mathcal{X}}}(y)\,dy$ expands it into
$1 - \sum_{i=1}^M \frac{\Xi_{\mathcal{X}}(i)}{b_{\mathcal{X}i}} \int_{N_0}^\infty
\exp\left(-\frac{1 + d_{\mathcal{X}}^\alpha}{E_s} y x -
\frac{y - N_0}{b_{\mathcal{X}i}}\right)\,dy$. -/
theorem integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sub {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d α x : ℝ} {b : Fin M → ℝ} (hEs : 0 < E_s) (hd : 0 < 1 + d ^ α)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (hx : 0 ≤ x) :
    (∫ y in Ioi N_0, signalPowerCDF E_s d α (y * x) * interferencePlusNoisePDF N_0 b y) =
      1 - ∑ i, partialFractionWeight b i / b i *
        ∫ y in Ioi N_0, Real.exp (-((1 + d ^ α) / E_s * (y * x) + (y - N_0) / b i)) := by
  have hint1 : IntegrableOn (interferencePlusNoisePDF N_0 b) (Ioi N_0) :=
    integrableOn_interferencePlusNoisePDF_Ioi N_0 hb
  have hrew : (fun y : ℝ ↦ Real.exp (-((1 + d ^ α) / E_s * (y * x))) *
      interferencePlusNoisePDF N_0 b y) =
      fun y : ℝ ↦ ∑ i, partialFractionWeight b i / b i *
        Real.exp (-((1 + d ^ α) / E_s * (y * x) + (y - N_0) / b i)) := by
    ext y
    rw [interferencePlusNoisePDF_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-((1 + d ^ α) / E_s * (y * x))) * interferencePlusNoisePDF N_0 b y)
      (Ioi N_0) := by
    rw [hrew]
    exact integrable_finsetSum univ fun i _ ↦
      (integrableOn_laplace_term_Ioi hEs hd (hb i) hx).const_mul _
  have hsub : (fun y : ℝ ↦ signalPowerCDF E_s d α (y * x) * interferencePlusNoisePDF N_0 b y) =
      fun y : ℝ ↦ interferencePlusNoisePDF N_0 b y -
        Real.exp (-((1 + d ^ α) / E_s * (y * x))) * interferencePlusNoisePDF N_0 b y := by
    ext y
    rw [signalPowerCDF_apply, sub_mul, one_mul]
  rw [hsub, integral_sub hint1 hint2, integral_Ioi_interferencePlusNoisePDF_eq_one N_0 hb hinj]
  congr 1
  rw [hrew, integral_finsetSum univ fun i _ ↦
    (integrableOn_laplace_term_Ioi hEs hd (hb i) hx).const_mul _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

/-- **Appendix Equation (12) (`manuscript.tex` lines 315–317)**: evaluating the conditioning
integral $\int_{N_0}^\infty F_{A_{\mathcal{X}}}(y x) f_{B_{\mathcal{X}}}(y)\,dy$ yields the
closed-form SINR cumulative distribution function `sinrCDF E_s N_0 d α b x`. -/
theorem integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d α x : ℝ} {b : Fin M → ℝ} (hEs : 0 < E_s) (hd : 0 < 1 + d ^ α)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (hx : 0 ≤ x) :
    (∫ y in Ioi N_0, signalPowerCDF E_s d α (y * x) * interferencePlusNoisePDF N_0 b y) =
      sinrCDF E_s N_0 d α b x := by
  rw [integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sub hEs hd hb hinj hx, sinrCDF_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_Ioi_laplace_term hEs hd (hb i) hx]
  have hbi : b i ≠ 0 := (hb i).ne'
  field_simp

/-- Shifted SINR cumulative distribution function $F_X(x) = F_{\gamma_B}(x - 1)$ for
$X = \gamma_B + 1$ from Appendix Equation (13) (
`manuscript.tex` lines 321–328). -/
def shiftedSinrCDF {M : ℕ} (E_s N_0 d_B α : ℝ) (b_B : Fin M → ℝ) (x : ℝ) : ℝ :=
  sinrCDF E_s N_0 d_B α b_B (x - 1)

/-- Definitional unfolding of `Papers.arxiv_1803_09090.shiftedSinrCDF`. -/
lemma shiftedSinrCDF_def {M : ℕ} :
    shiftedSinrCDF (M := M) =
      fun (E_s N_0 d_B α : ℝ) (b_B : Fin M → ℝ) (x : ℝ) ↦
        sinrCDF E_s N_0 d_B α b_B (x - 1) := rfl

@[simp, grind =]
lemma shiftedSinrCDF_apply {M : ℕ} (E_s N_0 d_B α : ℝ) (b_B : Fin M → ℝ) (x : ℝ) :
    shiftedSinrCDF E_s N_0 d_B α b_B x = sinrCDF E_s N_0 d_B α b_B (x - 1) := rfl

/-- Explicit sum representation of `shiftedSinrCDF` matching Appendix Equation (13). -/
theorem shiftedSinrCDF_eq_sum {M : ℕ} (E_s N_0 d_B α : ℝ) (b_B : Fin M → ℝ) (x : ℝ) :
    shiftedSinrCDF E_s N_0 d_B α b_B x =
      1 - ∑ i, partialFractionWeight b_B i * E_s *
        Real.exp (-((1 + d_B ^ α) * N_0 * (x - 1) / E_s)) /
          (E_s + (1 + d_B ^ α) * b_B i * (x - 1)) := by
  rw [shiftedSinrCDF_apply, sinrCDF_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- Shifted SINR probability density function $f_Y(x) = \frac{d}{dx} F_{\gamma_E}(x - 1)$ for
$Y = \gamma_E + 1$ on $[1, \infty)$ from Appendix Equation (14) (`manuscript.tex`
lines 331–342). -/
def shiftedSinrPDF {M : ℕ} (E_s N_0 d_E α : ℝ) (b_E : Fin M → ℝ) (x : ℝ) : ℝ :=
  (1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
    ∑ i, partialFractionWeight b_E i *
      (E_s * b_E i / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)) ^ 2 +
        N_0 / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)))

/-- Definitional unfolding of `Papers.arxiv_1803_09090.shiftedSinrPDF`. -/
lemma shiftedSinrPDF_def {M : ℕ} :
    shiftedSinrPDF (M := M) =
      fun (E_s N_0 d_E α : ℝ) (b_E : Fin M → ℝ) (x : ℝ) ↦
        (1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
          ∑ i, partialFractionWeight b_E i *
            (E_s * b_E i / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)) ^ 2 +
              N_0 / (E_s + b_E i * (1 + d_E ^ α) * (x - 1))) := rfl

@[simp, grind =]
lemma shiftedSinrPDF_apply {M : ℕ} (E_s N_0 d_E α : ℝ) (b_E : Fin M → ℝ) (x : ℝ) :
    shiftedSinrPDF E_s N_0 d_E α b_E x =
      (1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
        ∑ i, partialFractionWeight b_E i *
          (E_s * b_E i / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)) ^ 2 +
            N_0 / (E_s + b_E i * (1 + d_E ^ α) * (x - 1))) := rfl

private lemma hasDerivAt_shiftedSinrBranch {E_s N_0 d_E α b x : ℝ}
    (hEs : E_s ≠ 0) (hden : E_s + (1 + d_E ^ α) * b * (x - 1) ≠ 0) :
    HasDerivAt
      (fun y : ℝ ↦ -(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
        (E_s + (1 + d_E ^ α) * b * (y - 1))))
      ((1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
        (E_s * b / (E_s + b * (1 + d_E ^ α) * (x - 1)) ^ 2 +
          N_0 / (E_s + b * (1 + d_E ^ α) * (x - 1)))) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)))
      (Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) * (-((1 + d_E ^ α) * N_0 / E_s))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ -((1 + d_E ^ α) * N_0 * (y - 1) / E_s))
        (-((1 + d_E ^ α) * N_0 / E_s)) x := by
      have h1 := ((hsub.const_mul ((1 + d_E ^ α) * N_0)).div_const E_s).neg
      exact h1.congr_deriv (by ring)
    exact hlin.exp
  have hnum := hexp.const_mul E_s
  have hden_d : HasDerivAt (fun y : ℝ ↦ E_s + (1 + d_E ^ α) * b * (y - 1))
      ((1 + d_E ^ α) * b) x := by
    have h1 := (hsub.const_mul ((1 + d_E ^ α) * b)).const_add E_s
    exact h1.congr_deriv (by ring)
  have hdiv := (hnum.div hden_d hden).neg
  refine hdiv.congr_deriv ?_
  have hden' : E_s + b * (1 + d_E ^ α) * (x - 1) ≠ 0 := by
    convert hden using 1; ring
  have hden_eq : E_s + (1 + d_E ^ α) * b * (x - 1) =
      E_s + b * (1 + d_E ^ α) * (x - 1) := by ring
  rw [hden_eq]
  field_simp [hEs, hden']
  ring

/-- **Appendix Equation (14)**: for every $x \in \mathbb{R}$ where the
denominators $E_s + (1 + d_E^\alpha) b_{Ei} (x - 1)$ are nonvanishing and $E_s \ne 0$, the
derivative of `shiftedSinrCDF E_s N_0 d_E α b_E` at $x$ is `shiftedSinrPDF E_s N_0 d_E α b_E x`. -/
theorem hasDerivAt_shiftedSinrCDF {M : ℕ} {E_s N_0 d_E α x : ℝ} {b_E : Fin M → ℝ}
    (hEs : E_s ≠ 0) (hden : ∀ i, E_s + (1 + d_E ^ α) * b_E i * (x - 1) ≠ 0) :
    HasDerivAt (shiftedSinrCDF E_s N_0 d_E α b_E) (shiftedSinrPDF E_s N_0 d_E α b_E x) x := by
  have hfun : shiftedSinrCDF E_s N_0 d_E α b_E =
      fun y : ℝ ↦ 1 + ∑ i, partialFractionWeight b_E i *
        (-(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
          (E_s + (1 + d_E ^ α) * b_E i * (y - 1)))) := by
    ext y
    rw [shiftedSinrCDF_apply, sinrCDF_apply, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun, shiftedSinrPDF_apply]
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ i, partialFractionWeight b_E i *
        (-(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
          (E_s + (1 + d_E ^ α) * b_E i * (y - 1)))))
      (∑ i, partialFractionWeight b_E i *
        ((1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
          (E_s * b_E i / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)) ^ 2 +
            N_0 / (E_s + b_E i * (1 + d_E ^ α) * (x - 1))))) x := by
    have hraw := HasDerivAt.sum (u := (univ : Finset (Fin M)))
      (A := fun (i : Fin M) (y : ℝ) ↦ partialFractionWeight b_E i *
        (-(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
          (E_s + (1 + d_E ^ α) * b_E i * (y - 1)))))
      fun i _ ↦ (hasDerivAt_shiftedSinrBranch (N_0 := N_0) hEs (hden i)).const_mul
        (partialFractionWeight b_E i)
    convert hraw using 1
    ext y
    simp
  refine ((hasDerivAt_const x (1 : ℝ)).add hsum).congr_deriv ?_
  rw [zero_add, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

private lemma tendsto_shiftedSinrBranch_atTop {E_s N_0 d_E α b : ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d_E ^ α) (hb : 0 < b) :
    Tendsto
      (fun y : ℝ ↦ -(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
        (E_s + (1 + d_E ^ α) * b * (y - 1))))
      atTop (𝓝 0) := by
  have hc : 0 < (1 + d_E ^ α) * N_0 / E_s := div_pos (mul_pos hd hN0) hEs
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun x : ℝ ↦ (1 + d_E ^ α) * N_0 * (x - 1) / E_s) atTop atTop := by
      have h1 : (fun x : ℝ ↦ (1 + d_E ^ α) * N_0 * (x - 1) / E_s) =
          fun x : ℝ ↦ ((1 + d_E ^ α) * N_0 / E_s) * (x - 1) := by ext x; ring
      rw [h1]
      exact Tendsto.const_mul_atTop hc (tendsto_id.atTop_add tendsto_const_nhds)
    exact tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hnum0 : Tendsto (fun x : ℝ ↦ E_s *
      Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s))) atTop (𝓝 0) := by
    simpa using hexp0.const_mul E_s
  have hden_top : Tendsto (fun x : ℝ ↦ (E_s + (1 + d_E ^ α) * b * (x - 1))⁻¹)
      atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_const_nhds.add_atTop
      (Tendsto.const_mul_atTop (mul_pos hd hb)
        (tendsto_id.atTop_add tendsto_const_nhds))
  simpa [div_eq_mul_inv] using (hnum0.mul hden_top).neg

/-- Limit of `shiftedSinrCDF E_s N_0 d_E α b_E x` as $x \to +\infty$ is $1$ when $E_s > 0$,
$N_0 > 0$, $1 + d_E^\alpha > 0$, and $b_{Ei} > 0$. -/
theorem tendsto_shiftedSinrCDF_atTop {M : ℕ} {E_s N_0 d_E α : ℝ} {b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d_E ^ α) (hb : ∀ i, 0 < b_E i) :
    Tendsto (shiftedSinrCDF E_s N_0 d_E α b_E) atTop (𝓝 1) := by
  have hfun : shiftedSinrCDF E_s N_0 d_E α b_E =
      fun y : ℝ ↦ 1 + ∑ i, partialFractionWeight b_E i *
        (-(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
          (E_s + (1 + d_E ^ α) * b_E i * (y - 1)))) := by
    ext y
    rw [shiftedSinrCDF_apply, sinrCDF_apply, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun]
  have hsum0 : Tendsto
      (fun y : ℝ ↦ ∑ i, partialFractionWeight b_E i *
        (-(E_s * Real.exp (-((1 + d_E ^ α) * N_0 * (y - 1) / E_s)) /
          (E_s + (1 + d_E ^ α) * b_E i * (y - 1)))))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦
      (tendsto_shiftedSinrBranch_atTop hEs hN0 hd (hb i)).const_mul (partialFractionWeight b_E i)
  simpa using tendsto_const_nhds.add hsum0

private lemma integrableOn_shiftedSinrBranch_deriv_Ioi {E_s N_0 d_E α b : ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d_E ^ α) (hb : 0 < b) :
    IntegrableOn
      (fun x : ℝ ↦ (1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
        (E_s * b / (E_s + b * (1 + d_E ^ α) * (x - 1)) ^ 2 +
          N_0 / (E_s + b * (1 + d_E ^ α) * (x - 1))))
      (Ioi (1 : ℝ)) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun x (hx : 1 ≤ x) ↦ hasDerivAt_shiftedSinrBranch hEs.ne'
      (add_pos_of_pos_of_nonneg hEs
        (mul_nonneg (mul_nonneg hd.le hb.le) (sub_nonneg.mpr hx))).ne')
    (fun x (hx : 1 < x) ↦ ?_)
    (tendsto_shiftedSinrBranch_atTop hEs hN0 hd hb)
  have hden : 0 < E_s + b * (1 + d_E ^ α) * (x - 1) :=
    add_pos_of_pos_of_nonneg hEs (mul_nonneg (mul_nonneg hb.le hd.le) (sub_pos.mpr hx).le)
  exact mul_nonneg (mul_nonneg hd.le (Real.exp_nonneg _))
    (add_nonneg (div_nonneg (mul_nonneg hEs.le hb.le) (sq_nonneg _))
      (div_nonneg hN0.le hden.le))

/-- Integrability of `shiftedSinrPDF E_s N_0 d_E α b_E` on $(1, \infty)$ for $E_s > 0$, $N_0 > 0$,
$1 + d_E^\alpha > 0$, and $b_{Ei} > 0$. -/
theorem integrableOn_shiftedSinrPDF_Ioi {M : ℕ} {E_s N_0 d_E α : ℝ} {b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d_E ^ α) (hb : ∀ i, 0 < b_E i) :
    IntegrableOn (shiftedSinrPDF E_s N_0 d_E α b_E) (Ioi (1 : ℝ)) := by
  have hrew : shiftedSinrPDF E_s N_0 d_E α b_E =
      fun x : ℝ ↦ ∑ i, partialFractionWeight b_E i *
        ((1 + d_E ^ α) * Real.exp (-((1 + d_E ^ α) * N_0 * (x - 1) / E_s)) *
          (E_s * b_E i / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)) ^ 2 +
            N_0 / (E_s + b_E i * (1 + d_E ^ α) * (x - 1)))) := by
    ext x
    rw [shiftedSinrPDF_apply, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew]
  exact integrable_finsetSum univ fun i _ ↦
    (integrableOn_shiftedSinrBranch_deriv_Ioi hEs hN0 hd (hb i)).const_mul _

/-- For $M \ge 1$, $E_s > 0$, $N_0 > 0$, $1 + d_E^\alpha > 0$, and pairwise distinct $b_{Ei} > 0$,
the shifted SINR density `shiftedSinrPDF E_s N_0 d_E α b_E` integrates to $1$ over
$(1, \infty)$. -/
theorem integral_Ioi_shiftedSinrPDF_eq_one {M : ℕ} [Nonempty (Fin M)] {E_s N_0 d_E α : ℝ}
    {b_E : Fin M → ℝ} (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d_E ^ α)
    (hb : ∀ i, 0 < b_E i) (hinj : Function.Injective b_E) :
    ∫ x in Ioi (1 : ℝ), shiftedSinrPDF E_s N_0 d_E α b_E x = 1 := by
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt (shiftedSinrCDF E_s N_0 d_E α b_E) (shiftedSinrPDF E_s N_0 d_E α b_E x) x := by
    intro x (hx : 1 ≤ x)
    refine hasDerivAt_shiftedSinrCDF hEs.ne' fun i ↦ ?_
    exact (add_pos_of_pos_of_nonneg hEs
      (mul_nonneg (mul_nonneg hd.le (hb i).le) (sub_nonneg.mpr hx))).ne'
  have h1 : shiftedSinrCDF E_s N_0 d_E α b_E 1 = 0 := by
    rw [shiftedSinrCDF_apply, sub_self, sinrCDF_zero hEs.ne' (fun i ↦ (hb i).ne') hinj]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_shiftedSinrPDF_Ioi hEs hN0 hd hb)
    (tendsto_shiftedSinrCDF_atTop hEs hN0 hd hb)
  rw [hftc, h1, sub_zero]

/-! ### Measure-Theoretic Independent-Quotient Bridge (Appendix Equations (9), (12), and (15)) -/

/-- **General measure-theoretic CDF of a ratio of independent random variables**: if
$U, V : \Omega \to \mathbb{R}$ are independent random variables on a probability space
$(\Omega, \mathcal{F}, P)$ such that $U$ has law $\mu_U$ and $V$ has law
$\mathrm{volume.withDensity}(\mathrm{ENNReal.ofReal} \circ f_V)$ with a measurable density
$f_V \ge 0$ vanishing on $(-\infty, c]$ for $c > 0$, then for every $x \in \mathbb{R}$,
$\mathbb{P}(U / V \le x) = \int_c^\infty F_U(y x) f_V(y)\,dy$. -/
theorem measureReal_div_le_eq_integral_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} {μ_U : Measure ℝ} {f_V : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hindep : IndepFun U V P) (hU : HasLaw U μ_U P)
    (hV : HasLaw V (volume.withDensity (fun y ↦ ENNReal.ofReal (f_V y))) P)
    (hf_meas : Measurable f_V) (hf_nonneg : ∀ y, 0 ≤ f_V y)
    (hf_supp : ∀ y ≤ c, f_V y = 0) (x : ℝ) :
    P.real {ω | U ω / V ω ≤ x} = ∫ y in Ioi c, cdf μ_U (y * x) * f_V y := by
  let μ_V : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (f_V y))
  have _ : IsProbabilityMeasure μ_U := hU.isProbabilityMeasure_iff.mp ‹_›
  have _ : IsProbabilityMeasure μ_V := hV.isProbabilityMeasure_iff.mp ‹_›
  have hprod : HasLaw (fun ω ↦ (U ω, V ω)) (μ_U.prod μ_V) P := hindep.hasLaw_prod hU hV
  have hV_gt : ∀ᵐ y ∂μ_V, c < y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ c < y} = Iic c := by ext y; simp [not_lt]
    have hzero : ∀ y ∈ Iic c, ENNReal.ofReal (f_V y) = 0 := fun y hy ↦ by simp [hf_supp y hy]
    rw [hset, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic hzero, lintegral_zero]
  have hV_gt_P : ∀ᵐ ω ∂P, c < V ω := (hV.ae_iff measurableSet_Ioi.mem).mpr hV_gt
  have hset_congr : {ω | U ω / V ω ≤ x} =ᵐ[P] {ω | c < V ω ∧ U ω ≤ V ω * x} := by
    filter_upwards [hV_gt_P] with ω hω
    have hVpos : 0 < V ω := hc.trans hω
    exact ⟨fun h ↦ ⟨hω, by linarith [(div_le_iff₀ hVpos).mp h]⟩,
      fun h ↦ (div_le_iff₀ hVpos).mpr (by linarith [h.2])⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | c < p.2 ∧ p.1 ≤ p.2 * x}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.preimage measurable_snd).inter
      (measurableSet_le measurable_fst (measurable_snd.mul_const x))
  have hP_eq : P.real {ω | U ω / V ω ≤ x} = (μ_U.prod μ_V).real S := by
    rw [measureReal_def, measure_congr hset_congr, ← measureReal_def]
    exact hprod.measureReal_eq (p := fun p : ℝ × ℝ ↦ c < p.2 ∧ p.1 ≤ p.2 * x) hS_meas
  rw [hP_eq, measureReal_def, Measure.prod_apply_symm hS_meas]
  have hslice : ∀ y : ℝ, μ_U ((fun u : ℝ ↦ (u, y)) ⁻¹' S) =
      if c < y then ENNReal.ofReal (cdf μ_U (y * x)) else 0 := by
    intro y
    by_cases hy : c < y
    · have hpre : ((fun u : ℝ ↦ (u, y)) ⁻¹' S) = Iic (y * x) := by ext u; simp [S, hy]
      rw [ite_eq_left hy, hpre, cdf_eq_real, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ_U _)]
    · have hpre : ((fun u : ℝ ↦ (u, y)) ⁻¹' S) = ∅ := by ext u; simp [S, hy]
      rw [ite_eq_right hy, hpre, measure_empty]
  simp_rw [hslice]
  have h_integrand_meas : Measurable (fun y : ℝ ↦
      if c < y then ENNReal.ofReal (cdf μ_U (y * x)) else 0) :=
    Measurable.ite measurableSet_Ioi
      (((monotone_cdf μ_U).measurable.comp (measurable_id.mul_const x)).ennreal_ofReal)
      measurable_const
  rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal h_integrand_meas]
  simp only [Pi.mul_apply]
  have hrestrict : (∫⁻ y, ENNReal.ofReal (f_V y) *
      (if c < y then ENNReal.ofReal (cdf μ_U (y * x)) else 0)) =
      ∫⁻ y in Ioi c, ENNReal.ofReal (cdf μ_U (y * x) * f_V y) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : c < y
    · rw [indicator_of_mem hy, ite_eq_left hy,
        ← ENNReal.ofReal_mul (hf_nonneg y), mul_comm (f_V y)]
    · rw [indicator_of_notMem hy, ite_eq_right hy, mul_zero]
  rw [hrestrict]
  have hint_fV : Integrable f_V volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (ν := μ_V) rfl hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)
  have hint_prod : IntegrableOn (fun y : ℝ ↦ cdf μ_U (y * x) * f_V y) (Ioi c) := by
    refine hint_fV.integrableOn.bdd_mul (c := 1)
      (((monotone_cdf μ_U).measurable.comp
        (measurable_id.mul_const x)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg μ_U _)]
    exact cdf_le_one μ_U _
  have hnn_prod : 0 ≤ᵐ[volume.restrict (Ioi c)] fun y : ℝ ↦ cdf μ_U (y * x) * f_V y :=
    ae_of_all _ fun y ↦ mul_nonneg (cdf_nonneg μ_U _) (hf_nonneg y)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_prod)]

/-- The shifted hypoexponential random variable $B_{\mathcal{X}} = N_0 + I_{\mathcal{X}}$ (where
$I_{\mathcal{X}}$ has law `hypoexponentialMeasure (fun i ↦ (b i)⁻¹)`) has Lebesgue density
equal to `interferencePlusNoisePDF N_0 b` on $(N_0, \infty)$ and $0$ on $(-\infty, N_0]$. -/
theorem hasLaw_add_hypoexponentialMeasure_withDensity {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I_X : Ω → ℝ} (N_0 : ℝ) {b : Fin M → ℝ}
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b)
    (hI : HasLaw I_X (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b i)⁻¹)) P) :
    HasLaw (fun ω ↦ N_0 + I_X ω)
      (volume.withDensity (fun y ↦
        ENNReal.ofReal (if N_0 < y then interferencePlusNoisePDF N_0 b y else 0))) P := by
  have hmap : HasLaw (fun ω ↦ N_0 + 1 * I_X ω)
      ((TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b i)⁻¹)).map
        (fun x ↦ N_0 + 1 * x)) P :=
    (hasLaw_map (by fun_prop : Measurable fun x : ℝ ↦ N_0 + 1 * x).aemeasurable).comp hI
  rw [TauCeti.Probability.hypoexponentialMeasure_eq_withDensity (fun i ↦ (b i)⁻¹),
    TauCeti.Probability.map_affine_withDensity_volume _ one_ne_zero] at hmap
  simp only [one_mul] at hmap
  refine ⟨hmap.aemeasurable, hmap.map_eq.trans ?_⟩
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.affineDensity_apply, abs_one, inv_one, ENNReal.ofReal_one, one_mul,
    div_one, TauCeti.Probability.hypoexponentialPDF_eq_ofReal]
  by_cases hy : N_0 < y
  · rw [ite_eq_left hy, interferencePlusNoisePDF_eq_hypoexponentialPDFReal hb hinj hy]
  · rw [ite_eq_right hy, TauCeti.Probability.hypoexponentialPDFReal_of_nonpos _ (by linarith)]

/-- **Appendix Equation (9)**: for independent desired-signal power
$A_{\mathcal{X}} \sim \mathrm{Exp}((1 + d_{\mathcal{X}}^\alpha) / E_s)$ and total interferer power
$I_{\mathcal{X}} \sim \mathrm{Hypoexponential}(b_{\mathcal{X}i}^{-1})$, the cumulative distribution
function of $\gamma_{\mathcal{X}} = A_{\mathcal{X}} / (N_0 + I_{\mathcal{X}})$ at $x \ge 0$ equals
$\int_{N_0}^\infty F_{A_{\mathcal{X}}}(y x) f_{B_{\mathcal{X}}}(y)\,dy$. -/
theorem sinr_measureReal_le_eq_integral_Ioi {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_X I_X : Ω → ℝ} {E_s N_0 d α x : ℝ} {b : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α) (hb : ∀ i, 0 < b i)
    (hinj : Function.Injective b) (hx : 0 ≤ x) (hindep : IndepFun A_X I_X P)
    (hA : HasLaw A_X (expMeasure ((1 + d ^ α) / E_s)) P)
    (hI : HasLaw I_X (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b i)⁻¹)) P) :
    P.real {ω | A_X ω / (N_0 + I_X ω) ≤ x} =
      ∫ y in Ioi N_0, signalPowerCDF E_s d α (y * x) * interferencePlusNoisePDF N_0 b y := by
  have hindepB : IndepFun A_X (fun ω ↦ N_0 + I_X ω) P :=
    hindep.comp measurable_id (measurable_const_add N_0)
  have hB := hasLaw_add_hypoexponentialMeasure_withDensity N_0 hb hinj hI
  let fB : ℝ → ℝ := fun y ↦ if N_0 < y then interferencePlusNoisePDF N_0 b y else 0
  have hfB_meas : Measurable fB :=
    Measurable.ite measurableSet_Ioi (by unfold interferencePlusNoisePDF; fun_prop) measurable_const
  have hfB_nn : ∀ y, 0 ≤ fB y := fun y ↦ by
    dsimp [fB]
    split_ifs with hy
    · exact interferencePlusNoisePDF_nonneg hb hinj hy
    · exact le_rfl
  have hfB_supp : ∀ y ≤ N_0, fB y = 0 := fun y hy ↦ ite_eq_right (not_lt.mpr hy)
  rw [measureReal_div_le_eq_integral_Ioi hN0 hindepB hA hB hfB_meas hfB_nn hfB_supp x]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : N_0 < y) ↦ ?_
  have hy0 : 0 ≤ y * x := mul_nonneg (hN0.trans hy).le hx
  rw [← signalPowerCDF_eq_cdf_expMeasure hEs hd hy0]
  simp [hy]

/-- **Appendix Equation (12) (`manuscript.tex` lines 315–317) on a probability space**: under the
hypotheses of `sinr_measureReal_le_eq_integral_Ioi`, the lower-tail probability
$\mathbb{P}(A_{\mathcal{X}} / (N_0 + I_{\mathcal{X}}) \le x)$ equals the closed-form SINR CDF
`sinrCDF E_s N_0 d α b x`. -/
theorem sinr_measureReal_le_eq_sinrCDF {M : ℕ} [Nonempty (Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A_X I_X : Ω → ℝ} {E_s N_0 d α x : ℝ} {b : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α) (hb : ∀ i, 0 < b i)
    (hinj : Function.Injective b) (hx : 0 ≤ x) (hindep : IndepFun A_X I_X P)
    (hA : HasLaw A_X (expMeasure ((1 + d ^ α) / E_s)) P)
    (hI : HasLaw I_X (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b i)⁻¹)) P) :
    P.real {ω | A_X ω / (N_0 + I_X ω) ≤ x} = sinrCDF E_s N_0 d α b x := by
  rw [sinr_measureReal_le_eq_integral_Ioi hEs hN0 hd hb hinj hx hindep hA hI,
    integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hEs hd hb hinj hx]

end Papers.arxiv_1803_09090
