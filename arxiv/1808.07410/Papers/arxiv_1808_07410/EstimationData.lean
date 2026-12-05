module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameesa Jan, T. R. Jan, and Peer Bilal
   Ahmad, "Exponentiated Inverse Power Lindley Distribution and its Applications",
   arXiv:1808.07410v1, https://arxiv.org/abs/1808.07410. Original paper copyright (c) 2018 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1808_07410.Distributions
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Maximum Likelihood Estimation and Real Data Analysis for EIPLD

Formalization of Sections 9 and 10 of Rameesa Jan, T. R. Jan, and Peer Bilal Ahmad,
*Exponentiated Inverse Power Lindley Distribution and its Applications* (`arXiv:1808.07410v1`).

## Main declarations

- **Likelihood, log-likelihood, and score equations (Section 9)**:
  - `Papers.arxiv_1808_07410.eipldLikelihood`, `Papers.arxiv_1808_07410.eipldLikelihood_def`,
    `Papers.arxiv_1808_07410.eipldLikelihood_nonneg`,
    `Papers.arxiv_1808_07410.eipldLikelihood_pos`.
  - `Papers.arxiv_1808_07410.eipldLogLikelihood`,
    `Papers.arxiv_1808_07410.eipldLogLikelihood_def`,
    `Papers.arxiv_1808_07410.log_eipldLikelihood_eq_eipldLogLikelihood`,
    `Papers.arxiv_1808_07410.eipldLogLikelihood_eq_expanded`.
  - `Papers.arxiv_1808_07410.eipldScoreAlpha`, `Papers.arxiv_1808_07410.eipldScoreBeta`,
    `Papers.arxiv_1808_07410.eipldScoreTheta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldLogLikelihood_alpha`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldLogLikelihood_beta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldLogLikelihood_theta`.
- **Hessian, observed Fisher information, and asymptotic confidence intervals (Section 9)**:
  - `Papers.arxiv_1808_07410.eipldHessAA`, `Papers.arxiv_1808_07410.eipldHessBB`,
    `Papers.arxiv_1808_07410.eipldHessTT`, `Papers.arxiv_1808_07410.eipldHessAT`,
    `Papers.arxiv_1808_07410.eipldHessBT`, `Papers.arxiv_1808_07410.eipldHessBA`, and `HasDerivAt`
    lemmas `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreAlpha_alpha`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreBeta_beta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreTheta_theta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreTheta_alpha`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreTheta_beta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreAlpha_beta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreBeta_alpha`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreAlpha_theta`,
    `Papers.arxiv_1808_07410.hasDerivAt_eipldScoreBeta_theta`.
  - `Papers.arxiv_1808_07410.eipldHessianMatrix`, `Papers.arxiv_1808_07410.eipldObservedInfo`,
    `Papers.arxiv_1808_07410.eipldObservedInfo_transpose`,
    `Papers.arxiv_1808_07410.asympCILower`, `Papers.arxiv_1808_07410.asympCIUpper`.
- **Section 9 discrepancy counterexamples** (witnessed on `![(2 : ℝ)]` at `(α, β, θ) = (1, 1, 2)`):
  - `Papers.arxiv_1808_07410.eipldScoreBeta_paper_ne`,
    `Papers.arxiv_1808_07410.eipldHessAA_paper_ne`,
    `Papers.arxiv_1808_07410.eipldHessBB_paper_ne`,
    `Papers.arxiv_1808_07410.eipldHessBT_paper_ne`.
- **Table 1 data, information criteria, and Table 2/3 verification (Section 10)**:
  - `Papers.arxiv_1808_07410.transceiverRepairTimes`,
    `Papers.arxiv_1808_07410.transceiverRepairTimes_pos`.
  - `Papers.arxiv_1808_07410.aic`, `Papers.arxiv_1808_07410.bic`,
    `Papers.arxiv_1808_07410.eipldTable3Alpha`, `Papers.arxiv_1808_07410.eipldTable3Beta`,
    `Papers.arxiv_1808_07410.eipldTable3Theta`.
  - `Papers.arxiv_1808_07410.neg_eipldLogLikelihood_table1_bounds`,
    `Papers.arxiv_1808_07410.aic_eipld_table1_bounds`,
    `Papers.arxiv_1808_07410.bic_eipld_table1_bounds`,
    `Papers.arxiv_1808_07410.aic_eipld_lt_competitors`,
    `Papers.arxiv_1808_07410.bic_eipld_lt_competitors`.

## Source correspondence

- Section 9 (`eipldnew.tex` lines 320--368): log-likelihood (lines 323--324), score functions
  (lines 328--332), observed Fisher information matrix (lines 338--353), second-order partial
  derivatives (lines 356--363), asymptotic confidence interval endpoints (line 367).
- Section 10 (`eipldnew.tex` lines 370--431): Table 1 airborne communication transceiver repair
  times (`transceiverRepairTimes`, lines 384--388), `aic` and `bic` (line 396), Table 2 comparison
  criteria (lines 405--411), Table 3 EIPLD MLEs (line 422).

## Formalization notes

- Lines 323--324 omit the `+` sign between `-\theta\beta \sum_{i=1}^n z_i^{-\alpha}` and
  `(\theta - 1) \sum_{i=1}^n \log[1 + (\beta / (1 + \beta)) z_i^{-\alpha}]`;
  `eipldLogLikelihood_eq_expanded` restores `+`.
- Line 329 typesets `1/z_i^\alpha` with the exponent outside the fraction (`\frac{1}{z_i}^\alpha`).
- Line 331 writes `1/(1 + \beta^2)` instead of `1/(1 + \beta)^2` (`eipldScoreBeta_paper_ne`).
- Lines 338--353 identify `\Delta` both with the Hessian matrix of second-order derivatives (whose
  negation `-H` is the observed Fisher information matrix `eipldObservedInfo`) and with the
  asymptotic variance-covariance matrix `\Delta^{-1}` (also printing `\widehat{Cov(\alpha.\theta)}`
  with a period on line 348).
- Line 357 omits the square on `\log z_i` in `-\theta\beta \sum z_i^{-\alpha} (\log z_i)^2`
  (`eipldHessAA_paper_ne`).
- Line 359 prints `(3 + 2\beta(1 + z_i))` instead of `1 + 2\beta + 2(1 + \beta) z_i^\alpha`
  (`eipldHessBB_paper_ne`).
- Line 362 prints `-\frac{\beta}{(1+\beta)^3} \sum (1/z_i^\alpha)^2` for
  `\partial^2 L / \partial \beta \partial \theta` instead of
  `-\sum z_i^{-\alpha} + \sum z_i^{-\alpha} / ((1 + \beta)^2 (1 + (\beta/(1+\beta))z_i^{-\alpha}))`
  (`eipldHessBT_paper_ne`).
- Line 367 prints only the upper endpoint `+ Z_{\alpha/2} \sqrt{\widehat{\mathrm{Var}}(\cdot)}`
  instead of `\pm` and reuses `\alpha` in the critical-value subscript `Z_{\alpha/2}`.
- Table 2 (lines 405, 409) reports `EIPLD` rounded (`-Logl = 89.45`, `AIC = 184.91`,
  `BIC = 189.97`, matching our verified bounds around `89.453158`, `184.906317`, `189.972955`)
  and lists `LD` with identical values to `GLD` (`199.8218`, `203.1995`, `97.9109`).
-/

public section
noncomputable section

open Filter Finset Set
open scoped Matrix Topology

namespace Papers.arxiv_1808_07410

/-! ### Section 9: Likelihood, Log-Likelihood, and Score Equations -/

/-- Sample likelihood `∏ i, g_θ(z_i)` of an i.i.d. EIPLD sample `z : Fin n → ℝ`. -/
def eipldLikelihood {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  ∏ i, eipldPDFReal α β θ (z i)

/-- Definitional expansion of `eipldLikelihood`. -/
theorem eipldLikelihood_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldLikelihood z α β θ = ∏ i, eipldPDFReal α β θ (z i) := by rfl

/-- Nonnegativity of `eipldLikelihood`. -/
theorem eipldLikelihood_nonneg {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    0 ≤ eipldLikelihood z α β θ := by
  rw [eipldLikelihood_def]
  exact Finset.prod_nonneg fun i _ ↦ eipldPDFReal_nonneg α β θ (z i)

/-- Strict positivity of `eipldLikelihood` at positive parameters and positive observations. -/
theorem eipldLikelihood_pos {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : ∀ i, 0 < z i) :
    0 < eipldLikelihood z α β θ := by
  rw [eipldLikelihood_def]
  exact Finset.prod_pos fun i _ ↦ eipldPDFReal_pos hα hβ hθ (hz i)

/-- Sample log-likelihood `∑ i, log (g_θ(z_i))` of an i.i.d. EIPLD sample `z : Fin n → ℝ`. -/
def eipldLogLikelihood {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  ∑ i, Real.log (eipldPDFReal α β θ (z i))

/-- Definitional expansion of `eipldLogLikelihood`. -/
theorem eipldLogLikelihood_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldLogLikelihood z α β θ = ∑ i, Real.log (eipldPDFReal α β θ (z i)) := by rfl

/-- Logarithm of the likelihood equals `eipldLogLikelihood` when all parameters and samples are
strictly positive. -/
theorem log_eipldLikelihood_eq_eipldLogLikelihood {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : ∀ i, 0 < z i) :
    Real.log (eipldLikelihood z α β θ) = eipldLogLikelihood z α β θ := by
  rw [eipldLikelihood_def, eipldLogLikelihood_def,
    Real.log_prod fun i _ ↦ (eipldPDFReal_pos hα hβ hθ (hz i)).ne']

/-- Expanded EIPLD log-likelihood (`eipldnew.tex` lines 323--324 with the missing `+` before
`(θ - 1)` restored). -/
theorem eipldLogLikelihood_eq_expanded {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : ∀ i, 0 < z i) :
    eipldLogLikelihood z α β θ =
      (n : ℝ) * (Real.log α + 2 * Real.log β + Real.log θ - Real.log (1 + β)) +
        ∑ i, Real.log (1 + (z i) ^ α) - (2 * α + 1) * ∑ i, Real.log (z i) -
        θ * β * ∑ i, (z i) ^ (-α) +
        (θ - 1) * ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-α)) := by
  rw [eipldLogLikelihood_def]
  have hterm (i : Fin n) :
      Real.log (eipldPDFReal α β θ (z i)) =
        (Real.log α + 2 * Real.log β + Real.log θ - Real.log (1 + β)) +
          Real.log (1 + (z i) ^ α) - (2 * α + 1) * Real.log (z i) -
          θ * β * (z i) ^ (-α) +
          (θ - 1) * Real.log (1 + (β / (1 + β)) * (z i) ^ (-α)) := by
    have hzi := hz i
    have h1b : 0 < 1 + β := by positivity
    have h1z : 0 < 1 + (z i) ^ α := by positivity
    have hzpow : 0 < (z i) ^ (2 * α + 1) := by positivity
    have hA : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
    have hc : 0 < α * β ^ 2 * θ / (1 + β) := by positivity
    have hq : 0 < (1 + (z i) ^ α) / (z i) ^ (2 * α + 1) := by positivity
    have he : 0 < Real.exp (-(θ * β) / (z i) ^ α) := Real.exp_pos _
    have hAp : 0 < (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ (θ - 1) := by positivity
    rw [eipldPDFReal_of_pos hα hβ hθ hzi, Real.log_mul (by positivity) hAp.ne',
      Real.log_mul (by positivity) he.ne', Real.log_mul hc.ne' hq.ne',
      Real.log_div (by positivity) h1b.ne', Real.log_mul (by positivity) hθ.ne',
      Real.log_mul hα.ne' (pow_pos hβ 2).ne', Real.log_pow, Nat.cast_ofNat,
      Real.log_div h1z.ne' hzpow.ne', Real.log_rpow hzi, Real.log_exp,
      Real.log_rpow hA, Real.rpow_neg hzi.le, div_eq_mul_inv]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- First-order partial derivative of the EIPLD log-likelihood with respect to `α` (lines
328--329). -/
def eipldScoreAlpha {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  (n : ℝ) / α + ∑ i, (z i) ^ α * Real.log (z i) / (1 + (z i) ^ α) -
    2 * ∑ i, Real.log (z i) + θ * β * ∑ i, (z i) ^ (-α) * Real.log (z i) -
    (θ - 1) * ∑ i, ((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
      (1 + (β / (1 + β)) * (z i) ^ (-α))

/-- Definitional expansion of `eipldScoreAlpha`. -/
theorem eipldScoreAlpha_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldScoreAlpha z α β θ =
      (n : ℝ) / α + ∑ i, (z i) ^ α * Real.log (z i) / (1 + (z i) ^ α) -
        2 * ∑ i, Real.log (z i) + θ * β * ∑ i, (z i) ^ (-α) * Real.log (z i) -
        (θ - 1) * ∑ i, ((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
          (1 + (β / (1 + β)) * (z i) ^ (-α)) := by rfl

/-- First-order partial derivative of the EIPLD log-likelihood with respect to `β` (lines
330--331, repairing `(1 + β^2)` to `(1 + β)^2`). -/
def eipldScoreBeta {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  (n : ℝ) * (2 + β) / (β * (1 + β)) - θ * ∑ i, (z i) ^ (-α) +
    (θ - 1) * ∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) *
      ((1 / (z i) ^ α) * (1 / (1 + β) ^ 2))

/-- Definitional expansion of `eipldScoreBeta`. -/
theorem eipldScoreBeta_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldScoreBeta z α β θ =
      (n : ℝ) * (2 + β) / (β * (1 + β)) - θ * ∑ i, (z i) ^ (-α) +
        (θ - 1) * ∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) *
          ((1 / (z i) ^ α) * (1 / (1 + β) ^ 2)) := by rfl

/-- First-order partial derivative of the EIPLD log-likelihood with respect to `θ` (line 332). -/
def eipldScoreTheta {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  (n : ℝ) / θ - β * ∑ i, (z i) ^ (-α) +
    ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-α))

/-- Definitional expansion of `eipldScoreTheta`. -/
theorem eipldScoreTheta_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldScoreTheta z α β θ =
      (n : ℝ) / θ - β * ∑ i, (z i) ^ (-α) +
        ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-α)) := by rfl

/-! ### Private derivative helpers -/

private lemma hasDerivAt_const_rpow_id {c x : ℝ} (hc : 0 < c) :
    HasDerivAt (fun a ↦ c ^ a) (c ^ x * Real.log c) x :=
  (Real.hasStrictDerivAt_const_rpow hc x).hasDerivAt

private lemma hasDerivAt_const_rpow_neg {c x : ℝ} (hc : 0 < c) :
    HasDerivAt (fun a ↦ c ^ (-a)) (-(c ^ (-x) * Real.log c)) x :=
  ((Real.hasStrictDerivAt_const_rpow hc (-x)).hasDerivAt.comp x
    (hasDerivAt_neg x)).congr_deriv (by ring)

private lemma hasDerivAt_div_one_add {β : ℝ} (h1b : 1 + β ≠ 0) :
    HasDerivAt (fun b : ℝ ↦ b / (1 + b)) (1 / (1 + β) ^ 2) β := by
  refine ((hasDerivAt_id β).div ((hasDerivAt_id β).const_add 1) h1b).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [h1b]
  ring

private lemma hasDerivAt_one_add_ratio_alpha {β z α : ℝ} (hz : 0 < z) :
    HasDerivAt (fun a ↦ 1 + (β / (1 + β)) * z ^ (-a))
      (-((β / (1 + β)) * (z ^ (-α) * Real.log z))) α := by
  simpa only [mul_neg] using
    (((hasDerivAt_const_rpow_neg hz).const_mul (β / (1 + β))).const_add 1)

private lemma hasDerivAt_one_add_ratio_beta {α β z : ℝ} (h1b : 1 + β ≠ 0) :
    HasDerivAt (fun b ↦ 1 + (b / (1 + b)) * z ^ (-α)) (z ^ (-α) / (1 + β) ^ 2) β := by
  simpa only [one_div, inv_mul_eq_div] using
    (((hasDerivAt_div_one_add h1b).mul_const (z ^ (-α))).const_add 1)

private lemma hasDerivAt_inv_one_add_ratio_sq_alpha {β z α : ℝ}
    (hβ : 0 < β) (hz : 0 < z) :
    HasDerivAt (fun a ↦ (β / (1 + β)) * z ^ (-a) * Real.log z /
        (1 + (β / (1 + β)) * z ^ (-a)))
      (-((β / (1 + β)) * z ^ (-α) * (Real.log z) ^ 2 /
        (1 + (β / (1 + β)) * z ^ (-α)) ^ 2)) α := by
  have h1b : 1 + β ≠ 0 := by linarith
  have hD : 0 < 1 + (β / (1 + β)) * z ^ (-α) := by positivity
  have hnum :=
    ((hasDerivAt_const_rpow_neg (x := α) hz).const_mul (β / (1 + β))).mul_const (Real.log z)
  refine (hnum.div (hasDerivAt_one_add_ratio_alpha hz) hD.ne').congr_deriv ?_
  field_simp [h1b, hD.ne']
  ring

private lemma hasDerivAt_inv_one_add_ratio_sq_beta {α β z : ℝ}
    (hβ : 0 < β) (hz : 0 < z) :
    HasDerivAt (fun b ↦ ((b / (1 + b)) * z ^ (-α) * Real.log z) /
        (1 + (b / (1 + b)) * z ^ (-α)))
      (z ^ (-α) * Real.log z / ((1 + β) ^ 2 * (1 + (β / (1 + β)) * z ^ (-α)) ^ 2)) β := by
  have h1b : 1 + β ≠ 0 := by linarith
  have hD : 0 < 1 + (β / (1 + β)) * z ^ (-α) := by positivity
  have hnum := ((hasDerivAt_div_one_add h1b).mul_const (z ^ (-α))).mul_const (Real.log z)
  refine (hnum.div (hasDerivAt_one_add_ratio_beta h1b) hD.ne').congr_deriv ?_
  field_simp [h1b, hD.ne']
  ring

/-! ### First-order partial derivatives of the log-likelihood -/

/-- Partial derivative of `eipldLogLikelihood` with respect to `α` equals `eipldScoreAlpha`. -/
theorem hasDerivAt_eipldLogLikelihood_alpha {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun a ↦ eipldLogLikelihood z a β θ) (eipldScoreAlpha z α β θ) α := by
  have heq : (fun a ↦ eipldLogLikelihood z a β θ) =ᶠ[𝓝 α] fun a ↦
      (n : ℝ) * (Real.log a + 2 * Real.log β + Real.log θ - Real.log (1 + β)) +
        ∑ i, Real.log (1 + (z i) ^ a) - (2 * a + 1) * ∑ i, Real.log (z i) -
        θ * β * ∑ i, (z i) ^ (-a) +
        (θ - 1) * ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-a)) := by
    filter_upwards [Ioi_mem_nhds hα] with a ha
    exact eipldLogLikelihood_eq_expanded ha hβ hθ hz
  have hd1 : HasDerivAt (fun a ↦ (n : ℝ) *
      (Real.log a + 2 * Real.log β + Real.log θ - Real.log (1 + β))) ((n : ℝ) / α) α := by
    have hlog := ((Real.hasDerivAt_log hα.ne').add_const (2 * Real.log β)).add_const
      (Real.log θ - Real.log (1 + β))
    refine (hlog.const_mul (n : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
      dsimp only; ring) |>.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun a ↦ ∑ i, Real.log (1 + (z i) ^ a))
      (∑ i, (z i) ^ α * Real.log (z i) / (1 + (z i) ^ α)) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hzi := hz i
    have hpos : 0 < 1 + (z i) ^ α := by positivity
    exact ((hasDerivAt_const_rpow_id hzi).const_add 1).log hpos.ne'
  have hd3 : HasDerivAt (fun a ↦ (2 * a + 1) * ∑ i, Real.log (z i))
      (2 * ∑ i, Real.log (z i)) α := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id α).const_mul 2).add_const 1).mul_const _
  have hd4 : HasDerivAt (fun a ↦ θ * β * ∑ i, (z i) ^ (-a))
      (-(θ * β * ∑ i, (z i) ^ (-α) * Real.log (z i))) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, (z i) ^ (-a))
        (∑ i, -((z i) ^ (-α) * Real.log (z i))) α :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_const_rpow_neg (hz i)
    simpa only [Finset.sum_neg_distrib, mul_neg] using hsum.const_mul (θ * β)
  have hd5 : HasDerivAt (fun a ↦ (θ - 1) * ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-a)))
      (-((θ - 1) * ∑ i, ((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
        (1 + (β / (1 + β)) * (z i) ^ (-α)))) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-a)))
        (∑ i, -(((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
          (1 + (β / (1 + β)) * (z i) ^ (-α)))) α := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hzi := hz i
      have hpos : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
      refine ((hasDerivAt_one_add_ratio_alpha hzi).log hpos.ne').congr_deriv ?_
      ring
    simpa only [Finset.sum_neg_distrib, mul_neg] using hsum.const_mul (θ - 1)
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  refine ((((hd1.add hd2).sub hd3).sub hd4).add hd5).congr_deriv ?_
  rw [eipldScoreAlpha_def]
  ring

/-- Partial derivative of `eipldLogLikelihood` with respect to `β` equals `eipldScoreBeta`. -/
theorem hasDerivAt_eipldLogLikelihood_beta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun b ↦ eipldLogLikelihood z α b θ) (eipldScoreBeta z α β θ) β := by
  have h1b : 1 + β ≠ 0 := by linarith
  have heq : (fun b ↦ eipldLogLikelihood z α b θ) =ᶠ[𝓝 β] fun b ↦
      (n : ℝ) * (Real.log α + 2 * Real.log b + Real.log θ - Real.log (1 + b)) +
        ∑ i, Real.log (1 + (z i) ^ α) - (2 * α + 1) * ∑ i, Real.log (z i) -
        θ * b * ∑ i, (z i) ^ (-α) +
        (θ - 1) * ∑ i, Real.log (1 + (b / (1 + b)) * (z i) ^ (-α)) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    exact eipldLogLikelihood_eq_expanded hα hb hθ hz
  have hd1 : HasDerivAt (fun b ↦ (n : ℝ) *
      (Real.log α + 2 * Real.log b + Real.log θ - Real.log (1 + b)))
      ((n : ℝ) * (2 + β) / (β * (1 + β))) β := by
    have hlog2 := (Real.hasDerivAt_log hβ.ne').const_mul 2
    have hlog1b := ((hasDerivAt_id β).const_add 1).log h1b
    have hinner := ((hlog2.const_add (Real.log α)).add_const (Real.log θ)).sub hlog1b
    refine (hinner.const_mul (n : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ by
      dsimp only [Pi.sub_apply, id_eq]) |>.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [hβ.ne', h1b]
    ring
  have hd4 : HasDerivAt (fun b ↦ θ * b * ∑ i, (z i) ^ (-α)) (θ * ∑ i, (z i) ^ (-α)) β := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id β).const_mul θ).mul_const (∑ i, (z i) ^ (-α))
  have hd5 : HasDerivAt (fun b ↦ (θ - 1) * ∑ i, Real.log (1 + (b / (1 + b)) * (z i) ^ (-α)))
      ((θ - 1) * ∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) *
        ((1 / (z i) ^ α) * (1 / (1 + β) ^ 2))) β := by
    refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (θ - 1)
    have hzi := hz i
    have hpos : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
    refine ((hasDerivAt_one_add_ratio_beta h1b).log hpos.ne').congr_deriv ?_
    rw [Real.rpow_neg hzi.le]
    field_simp [h1b, hpos.ne', (Real.rpow_pos_of_pos hzi α).ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  refine ((((hd1.add_const (∑ i, Real.log (1 + (z i) ^ α))).sub_const
    ((2 * α + 1) * ∑ i, Real.log (z i))).sub hd4).add hd5).congr_deriv ?_
  rw [eipldScoreBeta_def]

/-- Partial derivative of `eipldLogLikelihood` with respect to `θ` equals `eipldScoreTheta`. -/
theorem hasDerivAt_eipldLogLikelihood_theta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun t ↦ eipldLogLikelihood z α β t) (eipldScoreTheta z α β θ) θ := by
  have heq : (fun t ↦ eipldLogLikelihood z α β t) =ᶠ[𝓝 θ] fun t ↦
      (n : ℝ) * (Real.log α + 2 * Real.log β + Real.log t - Real.log (1 + β)) +
        ∑ i, Real.log (1 + (z i) ^ α) - (2 * α + 1) * ∑ i, Real.log (z i) -
        t * β * ∑ i, (z i) ^ (-α) +
        (t - 1) * ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-α)) := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    exact eipldLogLikelihood_eq_expanded hα hβ ht hz
  have hd1 : HasDerivAt (fun t ↦ (n : ℝ) *
      (Real.log α + 2 * Real.log β + Real.log t - Real.log (1 + β))) ((n : ℝ) / θ) θ := by
    have hlog := ((Real.hasDerivAt_log hθ.ne').const_add
      (Real.log α + 2 * Real.log β)).sub_const (Real.log (1 + β))
    refine (hlog.const_mul (n : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only) |>.congr_deriv ?_
    ring
  have hd4 : HasDerivAt (fun t ↦ t * β * ∑ i, (z i) ^ (-α))
      (β * ∑ i, (z i) ^ (-α)) θ := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id θ).mul_const β).mul_const (∑ i, (z i) ^ (-α)))
  have hd5 : HasDerivAt (fun t ↦ (t - 1) * ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-α)))
      (∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-α))) θ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id θ).sub_const 1).mul_const _
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  refine ((((hd1.add_const (∑ i, Real.log (1 + (z i) ^ α))).sub_const
    ((2 * α + 1) * ∑ i, Real.log (z i))).sub hd4).add hd5).congr_deriv ?_
  rw [eipldScoreTheta_def]

/-! ### Section 9: Second-order partial derivatives and observed Fisher information -/

/-- Second-order partial derivative `∂²L / ∂α²` (line 357, repairing `(log z_i)` to
`(log z_i)^2` in `-θ β ∑ z_i^{-α} (log z_i)^2`). -/
def eipldHessAA {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  -(n : ℝ) / α ^ 2 + ∑ i, (z i) ^ α * (Real.log (z i)) ^ 2 / (1 + (z i) ^ α) ^ 2 -
    θ * β * ∑ i, (z i) ^ (-α) * (Real.log (z i)) ^ 2 +
    (θ - 1) * (β / (1 + β)) *
      ∑ i, (z i) ^ (-α) * (Real.log (z i)) ^ 2 / (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2

/-- Definitional expansion of `eipldHessAA`. -/
theorem eipldHessAA_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessAA z α β θ =
      -(n : ℝ) / α ^ 2 + ∑ i, (z i) ^ α * (Real.log (z i)) ^ 2 / (1 + (z i) ^ α) ^ 2 -
        θ * β * ∑ i, (z i) ^ (-α) * (Real.log (z i)) ^ 2 +
        (θ - 1) * (β / (1 + β)) *
          ∑ i, (z i) ^ (-α) * (Real.log (z i)) ^ 2 /
            (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2 := by rfl

/-- Second-order partial derivative `∂²L / ∂β²` (lines 358--359, repairing `(3 + 2β(1 + z_i))`
to `1 + 2β + 2(1 + β) z_i^α`). -/
def eipldHessBB {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  -2 * (n : ℝ) / β ^ 2 + (n : ℝ) / (1 + β) ^ 2 -
    ((θ - 1) / (1 + β) ^ 4) *
      ∑ i, ((1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) * (1 / (z i) ^ α)) ^ 2 *
        (1 + 2 * β + 2 * (1 + β) * (z i) ^ α)

/-- Definitional expansion of `eipldHessBB`. -/
theorem eipldHessBB_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessBB z α β θ =
      -2 * (n : ℝ) / β ^ 2 + (n : ℝ) / (1 + β) ^ 2 -
        ((θ - 1) / (1 + β) ^ 4) *
          ∑ i, ((1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) * (1 / (z i) ^ α)) ^ 2 *
            (1 + 2 * β + 2 * (1 + β) * (z i) ^ α) := by rfl

/-- Second-order partial derivative `∂²L / ∂θ²` (line 360). -/
def eipldHessTT {n : ℕ} (_ : Fin n → ℝ) (_ _ θ : ℝ) : ℝ := -(n : ℝ) / θ ^ 2

/-- Definitional expansion of `eipldHessTT`. -/
theorem eipldHessTT_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessTT z α β θ = -(n : ℝ) / θ ^ 2 := by rfl

/-- Mixed second-order partial derivative `∂²L / (∂α ∂θ)` (line 361). -/
def eipldHessAT {n : ℕ} (z : Fin n → ℝ) (α β _ : ℝ) : ℝ :=
  β * ∑ i, (z i) ^ (-α) * Real.log (z i) -
    (β / (1 + β)) * ∑ i, (z i) ^ (-α) * Real.log (z i) /
      (1 + (β / (1 + β)) * (z i) ^ (-α))

/-- Definitional expansion of `eipldHessAT`. -/
theorem eipldHessAT_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessAT z α β θ =
      β * ∑ i, (z i) ^ (-α) * Real.log (z i) -
        (β / (1 + β)) * ∑ i, (z i) ^ (-α) * Real.log (z i) /
          (1 + (β / (1 + β)) * (z i) ^ (-α)) := by rfl

/-- Mixed second-order partial derivative `∂²L / (∂β ∂θ)` (repaired from line 362). -/
def eipldHessBT {n : ℕ} (z : Fin n → ℝ) (α β _ : ℝ) : ℝ :=
  -∑ i, (z i) ^ (-α) +
    ∑ i, (z i) ^ (-α) / ((1 + β) ^ 2 * (1 + (β / (1 + β)) * (z i) ^ (-α)))

/-- Definitional expansion of `eipldHessBT`. -/
theorem eipldHessBT_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessBT z α β θ =
      -∑ i, (z i) ^ (-α) +
        ∑ i, (z i) ^ (-α) / ((1 + β) ^ 2 * (1 + (β / (1 + β)) * (z i) ^ (-α))) := by rfl

/-- Mixed second-order partial derivative `∂²L / (∂β ∂α)` (line 362). -/
def eipldHessBA {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : ℝ :=
  θ * ∑ i, (z i) ^ (-α) * Real.log (z i) -
    ((θ - 1) / (1 + β) ^ 2) *
      ∑ i, (z i) ^ (-α) * Real.log (z i) / (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2

/-- Definitional expansion of `eipldHessBA`. -/
theorem eipldHessBA_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessBA z α β θ =
      θ * ∑ i, (z i) ^ (-α) * Real.log (z i) -
        ((θ - 1) / (1 + β) ^ 2) *
          ∑ i, (z i) ^ (-α) * Real.log (z i) / (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2 := by rfl

/-- Second-order partial derivative of `eipldScoreAlpha` with respect to `α` equals
`eipldHessAA`. -/
theorem hasDerivAt_eipldScoreAlpha_alpha {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun a ↦ eipldScoreAlpha z a β θ) (eipldHessAA z α β θ) α := by
  have hd1 : HasDerivAt (fun a ↦ (n : ℝ) / a) (-(n : ℝ) / α ^ 2) α := by
    simpa only [div_eq_mul_inv, neg_div, one_div] using
      ((hasDerivAt_inv hα.ne').const_mul (n : ℝ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun a ↦ ∑ i, (z i) ^ a * Real.log (z i) / (1 + (z i) ^ a))
      (∑ i, (z i) ^ α * (Real.log (z i)) ^ 2 / (1 + (z i) ^ α) ^ 2) α := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hzi := hz i
    have hpos : 0 < 1 + (z i) ^ α := by positivity
    have hnum := (hasDerivAt_const_rpow_id (x := α) hzi).mul_const (Real.log (z i))
    have hden := (hasDerivAt_const_rpow_id (x := α) hzi).const_add 1
    refine (hnum.div hden hpos.ne').congr_deriv ?_
    field_simp [hpos.ne']
    ring
  have hd4 : HasDerivAt (fun a ↦ θ * β * ∑ i, (z i) ^ (-a) * Real.log (z i))
      (-(θ * β * ∑ i, (z i) ^ (-α) * (Real.log (z i)) ^ 2)) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, (z i) ^ (-a) * Real.log (z i))
        (∑ i, -((z i) ^ (-α) * (Real.log (z i)) ^ 2)) α := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      refine ((hasDerivAt_const_rpow_neg (hz i)).mul_const (Real.log (z i))).congr_deriv ?_
      ring
    simpa only [Finset.sum_neg_distrib, mul_neg] using hsum.const_mul (θ * β)
  have hd5 : HasDerivAt (fun a ↦ (θ - 1) *
        ∑ i, ((β / (1 + β)) * (z i) ^ (-a) * Real.log (z i)) /
          (1 + (β / (1 + β)) * (z i) ^ (-a)))
      (-((θ - 1) * (β / (1 + β)) * ∑ i, (z i) ^ (-α) * (Real.log (z i)) ^ 2 /
        (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2)) α := by
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_inv_one_add_ratio_sq_alpha (α := α) hβ (hz i)
    refine (hsum.const_mul (θ - 1)).congr_deriv ?_
    simp only [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ((((hd1.add hd2).sub_const _).add hd4).sub hd5).congr_deriv ?_
  rw [eipldHessAA_def]
  ring

/-- Second-order partial derivative of `eipldScoreBeta` with respect to `β` equals
`eipldHessBB`. -/
theorem hasDerivAt_eipldScoreBeta_beta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun b ↦ eipldScoreBeta z α b θ) (eipldHessBB z α β θ) β := by
  have h1b : 1 + β ≠ 0 := by linarith
  have hden0 : β * (1 + β) ≠ 0 := mul_ne_zero hβ.ne' h1b
  have hd1 : HasDerivAt (fun b ↦ (n : ℝ) * (2 + b) / (b * (1 + b)))
      (-2 * (n : ℝ) / β ^ 2 + (n : ℝ) / (1 + β) ^ 2) β := by
    have hnum : HasDerivAt (fun b ↦ (n : ℝ) * (2 + b)) (n : ℝ) β := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id β).const_add 2).const_mul (n : ℝ))
    have hden : HasDerivAt (fun b ↦ b * (1 + b)) (1 * (1 + β) + β * 1) β :=
      (hasDerivAt_id β).mul ((hasDerivAt_id β).const_add 1)
    refine (hnum.div hden hden0).congr_deriv ?_
    field_simp [hβ.ne', h1b]
    ring
  have hd3 : HasDerivAt (fun b ↦ (θ - 1) *
        ∑ i, (1 / (1 + (b / (1 + b)) * (z i) ^ (-α))) *
          ((1 / (z i) ^ α) * (1 / (1 + b) ^ 2)))
      (-(((θ - 1) / (1 + β) ^ 4) *
        ∑ i, ((1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) * (1 / (z i) ^ α)) ^ 2 *
          (1 + 2 * β + 2 * (1 + β) * (z i) ^ α))) β := by
    have hsum : HasDerivAt (fun b ↦ ∑ i, (1 / (1 + (b / (1 + b)) * (z i) ^ (-α))) *
          ((1 / (z i) ^ α) * (1 / (1 + b) ^ 2)))
        (∑ i, -(1 / (1 + β) ^ 4) *
          (((1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) * (1 / (z i) ^ α)) ^ 2 *
            (1 + 2 * β + 2 * (1 + β) * (z i) ^ α))) β := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hzi := hz i
      have hposD : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
      have hposZ : 0 < (z i) ^ α := Real.rpow_pos_of_pos hzi α
      have hD := (hasDerivAt_const β 1).div (hasDerivAt_one_add_ratio_beta h1b) hposD.ne'
      have hB : HasDerivAt (fun b : ℝ ↦ (1 + b) ^ 2) (2 * (1 + β)) β := by
        have h1 : HasDerivAt (fun b : ℝ ↦ 1 + b) 1 β := by
          simpa only [id_eq] using (hasDerivAt_id β).const_add 1
        exact (h1.pow 2).congr_deriv (by norm_num)
      have hBinv := (hasDerivAt_const β 1).div hB (pow_ne_zero 2 h1b)
      refine (hD.mul (hBinv.const_mul (1 / (z i) ^ α))).congr_deriv ?_
      dsimp only [Pi.div_apply]
      rw [Real.rpow_neg hzi.le]
      field_simp [h1b, hposD.ne', hposZ.ne']
      ring
    refine (hsum.const_mul (θ - 1)).congr_deriv ?_
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ((hd1.sub_const _).add hd3).congr_deriv ?_
  rw [eipldHessBB_def]
  ring

/-- Second-order partial derivative of `eipldScoreTheta` with respect to `θ` equals
`eipldHessTT`. -/
theorem hasDerivAt_eipldScoreTheta_theta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun t ↦ eipldScoreTheta z α β t) (eipldHessTT z α β θ) θ := by
  have hd : HasDerivAt (fun t ↦ (n : ℝ) / t) (-(n : ℝ) / θ ^ 2) θ := by
    simpa only [div_eq_mul_inv, neg_div, one_div] using
      ((hasDerivAt_inv hθ.ne').const_mul (n : ℝ)).congr_deriv (by ring)
  simpa only [eipldScoreTheta_def, eipldHessTT_def] using (hd.sub_const _).add_const _

/-- Mixed partial derivative of `eipldScoreTheta` with respect to `α` equals `eipldHessAT`. -/
theorem hasDerivAt_eipldScoreTheta_alpha {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun a ↦ eipldScoreTheta z a β θ) (eipldHessAT z α β θ) α := by
  have hd2 : HasDerivAt (fun a ↦ β * ∑ i, (z i) ^ (-a))
      (-(β * ∑ i, (z i) ^ (-α) * Real.log (z i))) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, (z i) ^ (-a))
        (∑ i, -((z i) ^ (-α) * Real.log (z i))) α :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_const_rpow_neg (hz i)
    simpa only [Finset.sum_neg_distrib, mul_neg] using hsum.const_mul β
  have hd3 : HasDerivAt (fun a ↦ ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-a)))
      (-((β / (1 + β)) * ∑ i, (z i) ^ (-α) * Real.log (z i) /
        (1 + (β / (1 + β)) * (z i) ^ (-α)))) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, Real.log (1 + (β / (1 + β)) * (z i) ^ (-a)))
        (∑ i, -(((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
          (1 + (β / (1 + β)) * (z i) ^ (-α)))) α := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hzi := hz i
      have hpos : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
      refine ((hasDerivAt_one_add_ratio_alpha hzi).log hpos.ne').congr_deriv ?_
      ring
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_neg_distrib, Finset.mul_sum]
    refine neg_inj.mpr (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  refine (((hasDerivAt_const α ((n : ℝ) / θ)).sub hd2).add hd3).congr_deriv ?_
  rw [eipldHessAT_def]
  ring

/-- Mixed partial derivative of `eipldScoreTheta` with respect to `β` equals `eipldHessBT`. -/
theorem hasDerivAt_eipldScoreTheta_beta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun b ↦ eipldScoreTheta z α b θ) (eipldHessBT z α β θ) β := by
  have h1b : 1 + β ≠ 0 := by linarith
  have hd2 : HasDerivAt (fun b ↦ b * ∑ i, (z i) ^ (-α)) (∑ i, (z i) ^ (-α)) β := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id β).mul_const (∑ i, (z i) ^ (-α))
  have hd3 : HasDerivAt (fun b ↦ ∑ i, Real.log (1 + (b / (1 + b)) * (z i) ^ (-α)))
      (∑ i, (z i) ^ (-α) / ((1 + β) ^ 2 * (1 + (β / (1 + β)) * (z i) ^ (-α)))) β := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hzi := hz i
    have hpos : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
    refine ((hasDerivAt_one_add_ratio_beta h1b).log hpos.ne').congr_deriv ?_
    rw [div_div]
  refine (((hasDerivAt_const β ((n : ℝ) / θ)).sub hd2).add hd3).congr_deriv ?_
  rw [eipldHessBT_def]
  ring

/-- Mixed partial derivative of `eipldScoreAlpha` with respect to `β` equals `eipldHessBA`. -/
theorem hasDerivAt_eipldScoreAlpha_beta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun b ↦ eipldScoreAlpha z α b θ) (eipldHessBA z α β θ) β := by
  have hd4 : HasDerivAt (fun b ↦ θ * b * ∑ i, (z i) ^ (-α) * Real.log (z i))
      (θ * ∑ i, (z i) ^ (-α) * Real.log (z i)) β := by
    simpa only [id_eq, mul_one, mul_assoc] using
      (((hasDerivAt_id β).const_mul θ).mul_const (∑ i, (z i) ^ (-α) * Real.log (z i)))
  have hd5 : HasDerivAt (fun b ↦ (θ - 1) *
        ∑ i, ((b / (1 + b)) * (z i) ^ (-α) * Real.log (z i)) /
          (1 + (b / (1 + b)) * (z i) ^ (-α)))
      (((θ - 1) / (1 + β) ^ 2) *
        ∑ i, (z i) ^ (-α) * Real.log (z i) / (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2) β := by
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasDerivAt_inv_one_add_ratio_sq_beta (α := α) hβ (hz i)
    refine (hsum.const_mul (θ - 1)).congr_deriv ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1b : 1 + β ≠ 0 := by linarith
    have hzi := hz i
    have hposD : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
    field_simp [h1b, hposD.ne']
  refine (((((hasDerivAt_const β _).add_const _).sub_const _).add hd4).sub hd5).congr_deriv ?_
  rw [eipldHessBA_def]
  ring

/-- Mixed partial derivative of `eipldScoreBeta` with respect to `α` equals `eipldHessBA`,
establishing symmetry with `hasDerivAt_eipldScoreAlpha_beta`. -/
theorem hasDerivAt_eipldScoreBeta_alpha {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun a ↦ eipldScoreBeta z a β θ) (eipldHessBA z α β θ) α := by
  have h1b : 1 + β ≠ 0 := by linarith
  have hd2 : HasDerivAt (fun a ↦ θ * ∑ i, (z i) ^ (-a))
      (-(θ * ∑ i, (z i) ^ (-α) * Real.log (z i))) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, (z i) ^ (-a))
        (∑ i, -((z i) ^ (-α) * Real.log (z i))) α :=
      HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_const_rpow_neg (hz i)
    simpa only [Finset.sum_neg_distrib, mul_neg] using hsum.const_mul θ
  have hd3 : HasDerivAt (fun a ↦ (θ - 1) *
        ∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-a))) *
          ((1 / (z i) ^ a) * (1 / (1 + β) ^ 2)))
      (-(((θ - 1) / (1 + β) ^ 2) *
        ∑ i, (z i) ^ (-α) * Real.log (z i) / (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2)) α := by
    have hsum : HasDerivAt (fun a ↦ ∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-a))) *
          ((1 / (z i) ^ a) * (1 / (1 + β) ^ 2)))
        (∑ i, -(1 / (1 + β) ^ 2) *
          ((z i) ^ (-α) * Real.log (z i) / (1 + (β / (1 + β)) * (z i) ^ (-α)) ^ 2)) α := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hzi := hz i
      have hposD : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
      have hposZ : 0 < (z i) ^ α := Real.rpow_pos_of_pos hzi α
      have hD := (hasDerivAt_const α 1).div (hasDerivAt_one_add_ratio_alpha hzi) hposD.ne'
      have hZ : HasDerivAt (fun a ↦ 1 / (z i) ^ a) (-(z i) ^ (-α) * Real.log (z i)) α := by
        refine (hasDerivAt_const_rpow_neg (x := α) hzi).congr_of_eventuallyEq
          (Eventually.of_forall fun a ↦ ?_) |>.congr_deriv (by ring)
        dsimp only
        rw [one_div, ← Real.rpow_neg hzi.le]
      refine ((hD.mul (hZ.mul_const (1 / (1 + β) ^ 2)))).congr_deriv ?_
      dsimp only [Pi.div_apply]
      rw [Real.rpow_neg hzi.le]
      field_simp [h1b, hposD.ne', hposZ.ne']
      ring
    refine (hsum.const_mul (θ - 1)).congr_deriv ?_
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine (((hasDerivAt_const α _).sub hd2).add hd3).congr_deriv ?_
  rw [eipldHessBA_def]
  ring

/-- Mixed partial derivative of `eipldScoreAlpha` with respect to `θ` equals `eipldHessAT`. -/
theorem hasDerivAt_eipldScoreAlpha_theta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ} :
    HasDerivAt (fun t ↦ eipldScoreAlpha z α β t) (eipldHessAT z α β θ) θ := by
  have hd4 : HasDerivAt (fun t ↦ t * β * ∑ i, (z i) ^ (-α) * Real.log (z i))
      (β * ∑ i, (z i) ^ (-α) * Real.log (z i)) θ := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id θ).mul_const β).mul_const (∑ i, (z i) ^ (-α) * Real.log (z i)))
  have hd5 : HasDerivAt (fun t ↦ (t - 1) *
        ∑ i, ((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
          (1 + (β / (1 + β)) * (z i) ^ (-α)))
      (∑ i, ((β / (1 + β)) * (z i) ^ (-α) * Real.log (z i)) /
        (1 + (β / (1 + β)) * (z i) ^ (-α))) θ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id θ).sub_const 1).mul_const _
  refine (((((hasDerivAt_const θ _).add_const _).sub_const _).add hd4).sub hd5).congr_deriv ?_
  rw [eipldHessAT_def]
  simp only [zero_add, Finset.mul_sum, mul_div_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Mixed partial derivative of `eipldScoreBeta` with respect to `θ` equals `eipldHessBT`. -/
theorem hasDerivAt_eipldScoreBeta_theta {n : ℕ} {z : Fin n → ℝ} {α β θ : ℝ}
    (hβ : 0 < β) (hz : ∀ i, 0 < z i) :
    HasDerivAt (fun t ↦ eipldScoreBeta z α β t) (eipldHessBT z α β θ) θ := by
  have h1b : 1 + β ≠ 0 := by linarith
  have hd2 : HasDerivAt (fun t ↦ t * ∑ i, (z i) ^ (-α)) (∑ i, (z i) ^ (-α)) θ := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id θ).mul_const (∑ i, (z i) ^ (-α))
  have hd3 : HasDerivAt (fun t ↦ (t - 1) *
        ∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) *
          ((1 / (z i) ^ α) * (1 / (1 + β) ^ 2)))
      (∑ i, (1 / (1 + (β / (1 + β)) * (z i) ^ (-α))) *
        ((1 / (z i) ^ α) * (1 / (1 + β) ^ 2))) θ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id θ).sub_const 1).mul_const _
  refine (((hasDerivAt_const θ _).sub hd2).add hd3).congr_deriv ?_
  rw [eipldHessBT_def, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hzi := hz i
  have hposD : 0 < 1 + (β / (1 + β)) * (z i) ^ (-α) := by positivity
  have hposZ : 0 < (z i) ^ α := Real.rpow_pos_of_pos hzi α
  rw [Real.rpow_neg hzi.le]
  field_simp [h1b, hposD.ne', hposZ.ne']

/-- Symmetric `3 × 3` Hessian matrix `H` of the EIPLD log-likelihood with parameter order
`(α, β, θ)`. -/
def eipldHessianMatrix {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => eipldHessAA z α β θ
    | 0, 1 => eipldHessBA z α β θ
    | 0, 2 => eipldHessAT z α β θ
    | 1, 0 => eipldHessBA z α β θ
    | 1, 1 => eipldHessBB z α β θ
    | 1, 2 => eipldHessBT z α β θ
    | 2, 0 => eipldHessAT z α β θ
    | 2, 1 => eipldHessBT z α β θ
    | 2, 2 => eipldHessTT z α β θ

/-- Definitional expansion of `eipldHessianMatrix`. -/
theorem eipldHessianMatrix_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldHessianMatrix z α β θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => eipldHessAA z α β θ
      | 0, 1 => eipldHessBA z α β θ
      | 0, 2 => eipldHessAT z α β θ
      | 1, 0 => eipldHessBA z α β θ
      | 1, 1 => eipldHessBB z α β θ
      | 1, 2 => eipldHessBT z α β θ
      | 2, 0 => eipldHessAT z α β θ
      | 2, 1 => eipldHessBT z α β θ
      | 2, 2 => eipldHessTT z α β θ := by rfl

/-- The Hessian matrix `eipldHessianMatrix` is symmetric. -/
@[simp] theorem eipldHessianMatrix_transpose {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    (eipldHessianMatrix z α β θ)ᵀ = eipldHessianMatrix z α β θ := by
  ext i j
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _ | _, hj⟩ <;>
    first | omega | rfl

/-- Observed Fisher information matrix `I(α, β, θ) = -H(α, β, θ)`. -/
def eipldObservedInfo {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -eipldHessianMatrix z α β θ

/-- Definitional expansion of `eipldObservedInfo`. -/
theorem eipldObservedInfo_def {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    eipldObservedInfo z α β θ = -eipldHessianMatrix z α β θ := by rfl

/-- The observed Fisher information matrix `eipldObservedInfo` is symmetric. -/
@[simp] theorem eipldObservedInfo_transpose {n : ℕ} (z : Fin n → ℝ) (α β θ : ℝ) :
    (eipldObservedInfo z α β θ)ᵀ = eipldObservedInfo z α β θ := by
  rw [eipldObservedInfo_def, Matrix.transpose_neg, eipldHessianMatrix_transpose]

/-- Lower endpoint `est - zCrit * √var` of a two-sided asymptotic Wald confidence interval. -/
def asympCILower (est zCrit var : ℝ) : ℝ := est - zCrit * Real.sqrt var

/-- Definitional expansion of `asympCILower`. -/
@[simp, grind =] theorem asympCILower_def (est zCrit var : ℝ) :
    asympCILower est zCrit var = est - zCrit * Real.sqrt var := by rfl

/-- Upper endpoint `est + zCrit * √var` of a two-sided asymptotic Wald confidence interval. -/
def asympCIUpper (est zCrit var : ℝ) : ℝ := est + zCrit * Real.sqrt var

/-- Definitional expansion of `asympCIUpper`. -/
@[simp, grind =] theorem asympCIUpper_def (est zCrit var : ℝ) :
    asympCIUpper est zCrit var = est + zCrit * Real.sqrt var := by rfl

/-- When the critical value `zCrit` is nonnegative, `asympCILower ≤ asympCIUpper`. -/
theorem asympCILower_le_asympCIUpper {est zCrit var : ℝ} (hz : 0 ≤ zCrit) :
    asympCILower est zCrit var ≤ asympCIUpper est zCrit var := by
  rw [asympCILower_def, asympCIUpper_def]
  have hsqrt : 0 ≤ Real.sqrt var := Real.sqrt_nonneg var
  linarith [mul_nonneg hz hsqrt]

/-- Width of the asymptotic confidence interval is `2 * zCrit * √var`. -/
theorem asympCIUpper_sub_asympCILower (est zCrit var : ℝ) :
    asympCIUpper est zCrit var - asympCILower est zCrit var = 2 * zCrit * Real.sqrt var := by
  rw [asympCIUpper_def, asympCILower_def]
  ring

/-! ### Section 9 discrepancy counterexamples on sample `![2]` at `(α, β, θ) = (1, 1, 2)` -/

/-- Counterexample to the printed denominator `(1 + β^2)` in `eipldnew.tex` line 331 (should be
`(1 + β)^2`). -/
theorem eipldScoreBeta_paper_ne :
    (1 : ℝ) * (2 + 1) / (1 * (1 + 1)) - 2 * ∑ i : Fin 1, (![(2 : ℝ)] i) ^ (-(1 : ℝ)) +
        (2 - 1) * ∑ i : Fin 1, (1 / (1 + (1 / (1 + 1)) * (![(2 : ℝ)] i) ^ (-(1 : ℝ)))) *
          ((1 / (![(2 : ℝ)] i) ^ (1 : ℝ)) * (1 / (1 + (1 : ℝ) ^ 2))) ≠
      eipldScoreBeta ![(2 : ℝ)] 1 1 2 := by
  rw [eipldScoreBeta_def]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one,
    Real.rpow_neg_one, Real.rpow_one]
  norm_num

/-- Counterexample to the missing square on `log z_i` in the third term of `∂²L / ∂α²`
(`eipldnew.tex` line 357). -/
theorem eipldHessAA_paper_ne :
    (-(1 : ℝ) / 1 ^ 2 +
        ∑ i : Fin 1, (![(2 : ℝ)] i) ^ (1 : ℝ) * (Real.log (![(2 : ℝ)] i)) ^ 2 /
          (1 + (![(2 : ℝ)] i) ^ (1 : ℝ)) ^ 2 -
        2 * 1 * ∑ i : Fin 1, (![(2 : ℝ)] i) ^ (-(1 : ℝ)) * Real.log (![(2 : ℝ)] i) +
        (2 - 1) * (1 / (1 + 1)) * ∑ i : Fin 1,
          (![(2 : ℝ)] i) ^ (-(1 : ℝ)) * (Real.log (![(2 : ℝ)] i)) ^ 2 /
            (1 + (1 / (1 + 1)) * (![(2 : ℝ)] i) ^ (-(1 : ℝ))) ^ 2) ≠
      eipldHessAA ![(2 : ℝ)] 1 1 2 := by
  rw [eipldHessAA_def]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one,
    Real.rpow_neg_one, Real.rpow_one]
  intro h
  have h1 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  nlinarith

/-- Counterexample to the printed factor `(3 + 2β(1 + z_i))` in `∂²L / ∂β²` (`eipldnew.tex` line
359; should be `1 + 2β + 2(1 + β) z_i^α`). -/
theorem eipldHessBB_paper_ne :
    (-2 * (1 : ℝ) / 1 ^ 2 + (1 : ℝ) / (1 + 1) ^ 2 -
        ((2 - 1 : ℝ) / (1 + 1) ^ 4) *
          ∑ i : Fin 1, ((1 / (1 + (1 / (1 + 1)) * (![(2 : ℝ)] i) ^ (-(1 : ℝ)))) *
            (1 / (![(2 : ℝ)] i) ^ (1 : ℝ))) ^ 2 *
              (3 + 2 * 1 * (1 + ![(2 : ℝ)] i))) ≠
      eipldHessBB ![(2 : ℝ)] 1 1 2 := by
  rw [eipldHessBB_def]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one,
    Real.rpow_neg_one, Real.rpow_one]
  norm_num

/-- Counterexample to the printed formula for `∂²L / (∂β ∂θ)` in `eipldnew.tex` line 362. -/
theorem eipldHessBT_paper_ne :
    (-(1 : ℝ) / (1 + 1) ^ 3 * ∑ i : Fin 1, (1 / (![(2 : ℝ)] i) ^ (1 : ℝ)) ^ 2) ≠
      eipldHessBT ![(2 : ℝ)] 1 1 2 := by
  rw [eipldHessBT_def]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Real.rpow_neg_one, Real.rpow_one]
  norm_num

/-! ### Section 10: Real Data Analysis, Information Criteria, and Table 2/3 Verification -/

/-- The 40 active repair times (in hours) for an airborne communication transceiver (Table 1,
`eipldnew.tex` lines 384--388). -/
def transceiverRepairTimes : Fin 40 → ℝ :=
  ![1 / 2, 3 / 5, 3 / 5, 7 / 10, 7 / 10, 7 / 10, 4 / 5, 4 / 5,
    1, 1, 1, 1, 11 / 10, 13 / 10, 3 / 2, 3 / 2,
    3 / 2, 3 / 2, 2, 2, 11 / 5, 5 / 2, 27 / 10, 3,
    3, 33 / 10, 4, 4, 9 / 2, 47 / 10, 5, 27 / 5,
    27 / 5, 7, 15 / 2, 44 / 5, 9, 51 / 5, 22, 49 / 2]

/-- Definitional expansion of `transceiverRepairTimes`. -/
theorem transceiverRepairTimes_def :
    transceiverRepairTimes =
      ![1 / 2, 3 / 5, 3 / 5, 7 / 10, 7 / 10, 7 / 10, 4 / 5, 4 / 5,
        1, 1, 1, 1, 11 / 10, 13 / 10, 3 / 2, 3 / 2,
        3 / 2, 3 / 2, 2, 2, 11 / 5, 5 / 2, 27 / 10, 3,
        3, 33 / 10, 4, 4, 9 / 2, 47 / 10, 5, 27 / 5,
        27 / 5, 7, 15 / 2, 44 / 5, 9, 51 / 5, 22, 49 / 2] := by rfl

private lemma forall_vecCons_pos {m : ℕ} {a : ℝ} {v : Fin m → ℝ} :
    (∀ i : Fin (m + 1), 0 < Matrix.vecCons a v i) ↔ 0 < a ∧ ∀ i : Fin m, 0 < v i :=
  ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨ha, hv⟩ i ↦ Fin.cases ha hv i⟩

/-- Every observation in `transceiverRepairTimes` is strictly positive. -/
theorem transceiverRepairTimes_pos : ∀ i, 0 < transceiverRepairTimes i := by
  rw [transceiverRepairTimes_def]
  iterate 39 (rw [forall_vecCons_pos]; refine ⟨by norm_num, ?_⟩)
  rw [Fin.forall_fin_one]
  simp only [Fin.isValue, Matrix.cons_val_zero]
  norm_num

/-- Akaike information criterion `AIC = -2 log L + 2 q` (line 396). -/
def aic (logL : ℝ) (q : ℕ) : ℝ := -2 * logL + 2 * (q : ℝ)

/-- Definitional expansion of `aic`. -/
@[simp, grind =] theorem aic_def (logL : ℝ) (q : ℕ) :
    aic logL q = -2 * logL + 2 * (q : ℝ) := by rfl

/-- Bayesian information criterion `BIC = -2 log L + q log n` (line 396). -/
def bic (logL : ℝ) (q n : ℕ) : ℝ := -2 * logL + (q : ℝ) * Real.log (n : ℝ)

/-- Definitional expansion of `bic`. -/
@[simp, grind =] theorem bic_def (logL : ℝ) (q n : ℕ) :
    bic logL q n = -2 * logL + (q : ℝ) * Real.log (n : ℝ) := by rfl

/-- Reported Table 3 EIPLD MLE for shape parameter `α` (`1.20167`, line 422). -/
def eipldTable3Alpha : ℝ := 120167 / 100000

/-- Definitional expansion of `eipldTable3Alpha`. -/
theorem eipldTable3Alpha_def : eipldTable3Alpha = 120167 / 100000 := by rfl

/-- Reported Table 3 EIPLD MLE for rate parameter `β` (`25.94112`, line 422). -/
def eipldTable3Beta : ℝ := 2594112 / 100000

/-- Definitional expansion of `eipldTable3Beta`. -/
theorem eipldTable3Beta_def : eipldTable3Beta = 2594112 / 100000 := by rfl

/-- Reported Table 3 EIPLD MLE for exponentiation parameter `θ` (`0.06205`, line 422). -/
def eipldTable3Theta : ℝ := 6205 / 100000

/-- Definitional expansion of `eipldTable3Theta`. -/
theorem eipldTable3Theta_def : eipldTable3Theta = 6205 / 100000 := by rfl

/-! ### Private interval-arithmetic helpers for Table 2/3 numerical verification -/

private lemma sum_vecCons {m : ℕ} (a : ℝ) (v : Fin m → ℝ) (f : ℝ → ℝ) :
    (∑ i : Fin (m + 1), f (Matrix.vecCons a v i)) = f a + ∑ i : Fin m, f (v i) := by
  simp [Fin.sum_univ_succ]

private lemma sum_transceiverRepairTimes (f : ℝ → ℝ) :
    ∑ i : Fin 40, f (transceiverRepairTimes i) =
      f (1 / 2) + 2 * f (3 / 5) + 3 * f (7 / 10) + 2 * f (4 / 5) + 4 * f 1 +
      f (11 / 10) + f (13 / 10) + 4 * f (3 / 2) + 2 * f 2 + f (11 / 5) +
      f (5 / 2) + f (27 / 10) + 2 * f 3 + f (33 / 10) + 2 * f 4 + f (9 / 2) +
      f (47 / 10) + f 5 + 2 * f (27 / 5) + f 7 + f (15 / 2) + f (44 / 5) +
      f 9 + f (51 / 5) + f 22 + f (49 / 2) := by
  rw [transceiverRepairTimes_def]
  iterate 39 rw [sum_vecCons]
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
  ring

private def logScaleLo (a b c : ℤ) (y : ℝ) : ℝ :=
  let r := y * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) * (5 : ℝ) ^ (-c)
  (a : ℝ) * (if 0 ≤ a then 6931471803 / 10 ^ 10 else 6931471808 / 10 ^ 10) +
    (b : ℝ) * (if 0 ≤ b then 10986122885 / 10 ^ 10 else 10986122888 / 10 ^ 10) +
    (c : ℝ) * (if 0 ≤ c then 16094379123 / 10 ^ 10 else 16094379126 / 10 ^ 10) +
    (2 * (r - 1) / (r + 1) - |r - 1| ^ 3 / (2 * r * (r + 1)))

private def logScaleHi (a b c : ℤ) (y : ℝ) : ℝ :=
  let r := y * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) * (5 : ℝ) ^ (-c)
  (a : ℝ) * (if 0 ≤ a then 6931471808 / 10 ^ 10 else 6931471803 / 10 ^ 10) +
    (b : ℝ) * (if 0 ≤ b then 10986122888 / 10 ^ 10 else 10986122885 / 10 ^ 10) +
    (c : ℝ) * (if 0 ≤ c then 16094379126 / 10 ^ 10 else 16094379123 / 10 ^ 10) +
    (2 * (r - 1) / (r + 1) + |r - 1| ^ 3 / (2 * r * (r + 1)))

private lemma zcast_mul_log_bounds (k : ℤ) {x lo hi : ℝ} (hlo : lo ≤ Real.log x)
    (hhi : Real.log x ≤ hi) :
    (k : ℝ) * (if 0 ≤ k then lo else hi) ≤ (k : ℝ) * Real.log x ∧
      (k : ℝ) * Real.log x ≤ (k : ℝ) * (if 0 ≤ k then hi else lo) := by
  split_ifs with hk
  · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨mul_le_mul_of_nonneg_left hlo hk0, mul_le_mul_of_nonneg_left hhi hk0⟩
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hk
    exact ⟨mul_le_mul_of_nonpos_left hhi hk0, mul_le_mul_of_nonpos_left hlo hk0⟩

private lemma log_r_bounds {r : ℝ} (hr : 0 < r) :
    2 * (r - 1) / (r + 1) - |r - 1| ^ 3 / (2 * r * (r + 1)) ≤ Real.log r ∧
      Real.log r ≤ 2 * (r - 1) / (r + 1) + |r - 1| ^ 3 / (2 * r * (r + 1)) := by
  set x : ℝ := (r - 1) / (r + 1)
  have hr1 : 0 < r + 1 := by linarith
  have hx_lt : |x| < 1 := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hr1, div_lt_one hr1, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have h1mx : 1 - x = 2 / (r + 1) := by dsimp only [x]; field_simp [hr1.ne']; ring
  have hr_eq : (1 + x) / (1 - x) = r := by dsimp only [x]; field_simp [hr1.ne']; ring
  have hseries := Real.sum_range_sub_log_div_le hx_lt 1
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one,
    Nat.cast_zero, mul_one, hr_eq] at hseries
  rw [div_one] at hseries
  have h1mx2 : 1 - x ^ 2 = 4 * r / (r + 1) ^ 2 := by
    dsimp only [x]; field_simp [hr1.ne']; ring
  have herr : 2 * (|x| ^ 3 / (1 - x ^ 2)) = |r - 1| ^ 3 / (2 * r * (r + 1)) := by
    dsimp only [x]
    rw [abs_div, abs_of_pos hr1, h1mx2]
    field_simp [hr.ne', hr1.ne']
    ring
  have habs2 : |Real.log r - 2 * x| = 2 * |1 / 2 * Real.log r - x| := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1; ring
  have hbound : |Real.log r - 2 * x| ≤ |r - 1| ^ 3 / (2 * r * (r + 1)) := by
    rw [habs2, ← herr]
    exact mul_le_mul_of_nonneg_left hseries (by norm_num)
  have hpair := abs_sub_le_iff.mp hbound
  dsimp only [x] at hpair
  rw [mul_div_assoc'] at hpair
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

private lemma log_scale_bounds (a b c : ℤ) {y : ℝ} (hy : 0 < y) :
    logScaleLo a b c y ≤ Real.log y ∧ Real.log y ≤ logScaleHi a b c y := by
  set r : ℝ := y * (2 : ℝ) ^ (-a) * (3 : ℝ) ^ (-b) * (5 : ℝ) ^ (-c)
  have hr : 0 < r := by positivity
  have h2z : (2 : ℝ) ^ (-a) * (2 : ℝ) ^ a = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have h3z : (3 : ℝ) ^ (-b) * (3 : ℝ) ^ b = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have h5z : (5 : ℝ) ^ (-c) * (5 : ℝ) ^ c = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have hy_eq : y = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * r := by
    dsimp only [r]
    calc y = y * ((2 : ℝ) ^ (-a) * (2 : ℝ) ^ a) * ((3 : ℝ) ^ (-b) * (3 : ℝ) ^ b) *
            ((5 : ℝ) ^ (-c) * (5 : ℝ) ^ c) := by
          rw [h2z, h3z, h5z, mul_one, mul_one, mul_one]
      _ = _ := by ring
  have hlog : Real.log y = (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
      (c : ℝ) * Real.log 5 + Real.log r := by
    conv_lhs => rw [hy_eq]
    rw [Real.log_mul (by positivity) hr.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have h2 := zcast_mul_log_bounds a Real.log_two_gt_d9.le Real.log_two_lt_d9.le
  have h3 := zcast_mul_log_bounds b Real.log_three_gt_d9.le Real.log_three_lt_d9.le
  have h5 := zcast_mul_log_bounds c Real.log_five_gt_d9.le Real.log_five_lt_d9.le
  have hrb := log_r_bounds hr
  rw [hlog, logScaleLo, logScaleHi]
  exact ⟨by linarith [h2.1, h3.1, h5.1, hrb.1], by linarith [h2.2, h3.2, h5.2, hrb.2]⟩

private lemma log_rat_bounds {y lo hi : ℝ} (a b c : ℤ) (hy : 0 < y)
    (hlo : lo ≤ logScaleLo a b c y) (hhi : logScaleHi a b c y ≤ hi) :
    lo ≤ Real.log y ∧ Real.log y ≤ hi :=
  have h := log_scale_bounds a b c hy
  ⟨hlo.trans h.1, h.2.trans hhi⟩

private lemma exp_le_inv_one_sub {t : ℝ} (ht : t < 1) : Real.exp t ≤ (1 - t)⁻¹ := by
  rw [← inv_inv (Real.exp t), ← Real.exp_neg]
  exact inv_anti₀ (sub_pos.mpr ht) (by linarith [Real.add_one_le_exp (-t)])

private lemma log_le_log_add_sub_div {L U v : ℝ} (hL : 0 < L) (hLv : L ≤ v) (hvU : v ≤ U) :
    Real.log v ≤ Real.log L + (U - L) / L := by
  have hU : 0 < U := hL.trans_le (hLv.trans hvU)
  have h1 : Real.log v ≤ Real.log U := Real.log_le_log (hL.trans_le hLv) hvU
  have h2 : Real.log U - Real.log L = Real.log (U / L) := (Real.log_div hU.ne' hL.ne').symm
  have h3 : Real.log (U / L) ≤ U / L - 1 := Real.log_le_sub_one_of_pos (div_pos hU hL)
  have h4 : U / L - 1 = (U - L) / L := by field_simp [hL.ne']
  linarith

private def sampleTerm (z : ℝ) : ℝ :=
  Real.log (1 + z ^ eipldTable3Alpha) -
    (2 * eipldTable3Alpha + 1) * Real.log z -
    eipldTable3Theta * eipldTable3Beta * z ^ (-eipldTable3Alpha) +
    (eipldTable3Theta - 1) *
      Real.log (1 + (eipldTable3Beta / (1 + eipldTable3Beta)) * z ^ (-eipldTable3Alpha))

private lemma sampleTerm_of_witness (z : ℝ) (az bz cz : ℤ)
    (lz_lo lz_hi lo65 hi65 q1 : ℝ) (a1 b1 c1 : ℤ) (l1_lo q2 : ℝ) (a2 b2 c2 : ℤ)
    (l2_lo term_lo term_hi : ℝ)
    (h :
      0 < z ∧ 0 < lo65 ∧ lo65 ^ 5 ≤ z ^ 6 ∧ z ^ 6 ≤ hi65 ^ 5 ∧
      lz_lo ≤ logScaleLo az bz cz z ∧ logScaleHi az bz cz z ≤ lz_hi ∧
      (167 / 100000 : ℝ) * lz_hi < 1 ∧ 0 < 1 + (167 / 100000 : ℝ) * lz_lo ∧
      0 < q1 ∧ q1 ≤ 1 + lo65 * (1 + (167 / 100000 : ℝ) * lz_lo) ∧
      l1_lo ≤ logScaleLo a1 b1 c1 q1 ∧ logScaleHi a1 b1 c1 q1 ≤ l1_lo + 1 / 50000 ∧
      0 < q2 ∧
      q2 ≤ 1 + (2594112 / 2694112 : ℝ) * ((1 - (167 / 100000 : ℝ) * lz_hi) / hi65) ∧
      l2_lo ≤ logScaleLo a2 b2 c2 q2 ∧ logScaleHi a2 b2 c2 q2 ≤ l2_lo + 1 / 50000 ∧
      term_lo ≤ l1_lo - (2 * (120167 / 100000) + 1) * lz_hi -
        (6205 / 100000) * (2594112 / 100000) / (lo65 * (1 + (167 / 100000) * lz_lo)) +
        (6205 / 100000 - 1) * (l2_lo + 1 / 50000 +
          (1 + (2594112 / 2694112) / (lo65 * (1 + (167 / 100000) * lz_lo)) - q2) / q2) ∧
      l1_lo + 1 / 50000 + (1 + hi65 / (1 - (167 / 100000) * lz_hi) - q1) / q1 -
        (2 * (120167 / 100000) + 1) * lz_lo -
        (6205 / 100000) * (2594112 / 100000) * ((1 - (167 / 100000) * lz_hi) / hi65) +
        (6205 / 100000 - 1) * l2_lo ≤ term_hi) :
    term_lo ≤ sampleTerm z ∧ sampleTerm z ≤ term_hi := by
  rcases h with ⟨hz, hlo65, hpow_lo, hpow_hi, hlz_lo, hlz_hi, ht_hi, ht_lo,
    hq1_pos, hq1_le, hl1_lo, hl1_hi, hq2_pos, hq2_le, hl2_lo, hl2_hi, hterm_lo, hterm_hi⟩
  have hlogz := log_rat_bounds az bz cz hz hlz_lo hlz_hi
  have hhi65 : 0 < hi65 := by
    by_contra! hle
    have hodd : hi65 ^ 5 ≤ 0 := Odd.pow_nonpos ⟨2, rfl⟩ hle
    have hz6 : (0 : ℝ) < z ^ 6 := by positivity
    linarith
  have hz65_lo : lo65 ≤ (z ^ 6) ^ (1 / 5 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos hlo65.le (by positivity) (by norm_num)]
    exact_mod_cast hpow_lo
  have hz65_hi : (z ^ 6) ^ (1 / 5 : ℝ) ≤ hi65 := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hhi65.le (by norm_num)]
    exact_mod_cast hpow_hi
  have hexp_lo : 1 + (167 / 100000 : ℝ) * lz_lo ≤ Real.exp ((167 / 100000 : ℝ) * Real.log z) :=
    le_trans (by linarith [hlogz.1]) (Real.add_one_le_exp _)
  have hexp_hi : Real.exp ((167 / 100000 : ℝ) * Real.log z) ≤
      (1 - (167 / 100000 : ℝ) * lz_hi)⁻¹ :=
    le_trans (Real.exp_le_exp.mpr (by linarith [hlogz.2])) (exp_le_inv_one_sub ht_hi)
  have hza_eq : z ^ eipldTable3Alpha =
      (z ^ 6) ^ (1 / 5 : ℝ) * Real.exp ((167 / 100000 : ℝ) * Real.log z) := by
    rw [eipldTable3Alpha_def, Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (by positivity),
      Real.log_pow, Nat.cast_ofNat, ← Real.exp_add]
    congr 1; ring
  set za_lo : ℝ := lo65 * (1 + (167 / 100000 : ℝ) * lz_lo)
  set za_hi : ℝ := hi65 / (1 - (167 / 100000 : ℝ) * lz_hi)
  have hza_lo_pos : 0 < za_lo := mul_pos hlo65 ht_lo
  have hza_bounds : za_lo ≤ z ^ eipldTable3Alpha ∧ z ^ eipldTable3Alpha ≤ za_hi := by
    rw [hza_eq]
    refine ⟨mul_le_mul hz65_lo hexp_lo ht_lo.le (by positivity), ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul hz65_hi hexp_hi (Real.exp_pos _).le hhi65.le
  have hzma_eq : z ^ (-eipldTable3Alpha) = (z ^ eipldTable3Alpha)⁻¹ :=
    Real.rpow_neg hz.le eipldTable3Alpha
  set zma_lo : ℝ := (1 - (167 / 100000 : ℝ) * lz_hi) / hi65
  set zma_hi : ℝ := 1 / za_lo
  have hzma_lo_eq : zma_lo = za_hi⁻¹ := by dsimp only [zma_lo, za_hi]; rw [inv_div]
  have hzma_bounds : zma_lo ≤ z ^ (-eipldTable3Alpha) ∧ z ^ (-eipldTable3Alpha) ≤ zma_hi := by
    rw [hzma_eq]
    refine ⟨?_, ?_⟩
    · rw [hzma_lo_eq]
      exact inv_anti₀ (hza_lo_pos.trans_le hza_bounds.1) hza_bounds.2
    · dsimp only [zma_hi]; rw [one_div]
      exact inv_anti₀ hza_lo_pos hza_bounds.1
  have hl1q := log_rat_bounds a1 b1 c1 hq1_pos hl1_lo hl1_hi
  have hl2q := log_rat_bounds a2 b2 c2 hq2_pos hl2_lo hl2_hi
  have hlog1_lo : l1_lo ≤ Real.log (1 + z ^ eipldTable3Alpha) :=
    hl1q.1.trans (Real.log_le_log hq1_pos (hq1_le.trans (by linarith [hza_bounds.1])))
  have hlog1_hi : Real.log (1 + z ^ eipldTable3Alpha) ≤
      l1_lo + 1 / 50000 + (1 + za_hi - q1) / q1 := by
    have hlogU := log_le_log_add_sub_div (v := 1 + z ^ eipldTable3Alpha) (U := 1 + za_hi)
      hq1_pos (hq1_le.trans (by linarith [hza_bounds.1])) (by linarith [hza_bounds.2])
    linarith [hl1q.2]
  have hbrat_eq : eipldTable3Beta / (1 + eipldTable3Beta) = (2594112 / 2694112 : ℝ) := by
    rw [eipldTable3Beta_def]; norm_num
  have harg_lo : q2 ≤ 1 + (eipldTable3Beta / (1 + eipldTable3Beta)) * z ^ (-eipldTable3Alpha) := by
    rw [hbrat_eq]
    have hmul := mul_le_mul_of_nonneg_left hzma_bounds.1 (by norm_num : (0 : ℝ) ≤ 2594112 / 2694112)
    linarith
  have harg_hi : 1 + (eipldTable3Beta / (1 + eipldTable3Beta)) * z ^ (-eipldTable3Alpha) ≤
      1 + (2594112 / 2694112 : ℝ) / za_lo := by
    rw [hbrat_eq]
    have hmul := mul_le_mul_of_nonneg_left hzma_bounds.2 (by norm_num : (0 : ℝ) ≤ 2594112 / 2694112)
    dsimp only [zma_hi] at hmul
    rw [mul_one_div] at hmul
    linarith
  have hlog2_lo : l2_lo ≤ Real.log (1 + (eipldTable3Beta / (1 + eipldTable3Beta)) *
      z ^ (-eipldTable3Alpha)) :=
    hl2q.1.trans (Real.log_le_log hq2_pos harg_lo)
  have hlog2_hi : Real.log (1 + (eipldTable3Beta / (1 + eipldTable3Beta)) *
      z ^ (-eipldTable3Alpha)) ≤
      l2_lo + 1 / 50000 + (1 + (2594112 / 2694112 : ℝ) / za_lo - q2) / q2 := by
    have hlogU := log_le_log_add_sub_div
      (v := 1 + (eipldTable3Beta / (1 + eipldTable3Beta)) * z ^ (-eipldTable3Alpha))
      (U := 1 + (2594112 / 2694112 : ℝ) / za_lo) hq2_pos harg_lo harg_hi
    linarith [hl2q.2]
  unfold sampleTerm
  rw [eipldTable3Alpha_def, eipldTable3Beta_def, eipldTable3Theta_def]
  have hA : (2 * (120167 / 100000 : ℝ) + 1) * lz_lo ≤
      (2 * (120167 / 100000 : ℝ) + 1) * Real.log z ∧
      (2 * (120167 / 100000 : ℝ) + 1) * Real.log z ≤
        (2 * (120167 / 100000 : ℝ) + 1) * lz_hi :=
    ⟨mul_le_mul_of_nonneg_left hlogz.1 (by norm_num),
     mul_le_mul_of_nonneg_left hlogz.2 (by norm_num)⟩
  have hB : (6205 / 100000 : ℝ) * (2594112 / 100000) * zma_lo ≤
      (6205 / 100000 : ℝ) * (2594112 / 100000) * z ^ (-(120167 / 100000 : ℝ)) ∧
      (6205 / 100000 : ℝ) * (2594112 / 100000) * z ^ (-(120167 / 100000 : ℝ)) ≤
        (6205 / 100000 : ℝ) * (2594112 / 100000) / za_lo := by
    rw [← eipldTable3Alpha_def]
    refine ⟨mul_le_mul_of_nonneg_left hzma_bounds.1 (by norm_num), ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hzma_bounds.2
      (by norm_num : (0 : ℝ) ≤ (6205 / 100000) * (2594112 / 100000))
    dsimp only [zma_hi] at hmul
    rwa [mul_one_div] at hmul
  have hC : (6205 / 100000 - 1 : ℝ) *
      (l2_lo + 1 / 50000 + (1 + (2594112 / 2694112 : ℝ) / za_lo - q2) / q2) ≤
      (6205 / 100000 - 1 : ℝ) * Real.log (1 + (2594112 / 100000 : ℝ) /
        (1 + (2594112 / 100000 : ℝ)) * z ^ (-(120167 / 100000 : ℝ))) ∧
      (6205 / 100000 - 1 : ℝ) * Real.log (1 + (2594112 / 100000 : ℝ) /
        (1 + (2594112 / 100000 : ℝ)) * z ^ (-(120167 / 100000 : ℝ))) ≤
        (6205 / 100000 - 1 : ℝ) * l2_lo := by
    rw [← eipldTable3Alpha_def, ← eipldTable3Beta_def]
    exact ⟨mul_le_mul_of_nonpos_left hlog2_hi (by norm_num),
      mul_le_mul_of_nonpos_left hlog2_lo (by norm_num)⟩
  rw [← eipldTable3Alpha_def, ← eipldTable3Beta_def] at *
  exact ⟨by linarith [hlog1_lo, hA.2, hB.2, hC.1, hterm_lo],
    by linarith [hlog1_hi, hA.1, hB.1, hC.2, hterm_hi]⟩

private lemma neg_eipldLogLikelihood_table1_interval :
    8944 / 100 < -eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta ∧
      -eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta < 8947 / 100 := by
  have hα : 0 < eipldTable3Alpha := by rw [eipldTable3Alpha_def]; norm_num
  have hβ : 0 < eipldTable3Beta := by rw [eipldTable3Beta_def]; norm_num
  have hθ : 0 < eipldTable3Theta := by rw [eipldTable3Theta_def]; norm_num
  have hll := eipldLogLikelihood_eq_expanded hα hβ hθ transceiverRepairTimes_pos
  have hll_eq : eipldLogLikelihood transceiverRepairTimes
      eipldTable3Alpha eipldTable3Beta eipldTable3Theta =
      40 * (Real.log eipldTable3Alpha + 2 * Real.log eipldTable3Beta +
        Real.log eipldTable3Theta - Real.log (1 + eipldTable3Beta)) +
      ∑ i : Fin 40, sampleTerm (transceiverRepairTimes i) := by
    rw [hll]
    simp only [sampleTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Nat.cast_ofNat]
    ring
  have ha0 := log_rat_bounds 1 1 (-1) (lo := 5741 / 31250) (hi := 183713 / 1000000) hα
    (by rw [eipldTable3Alpha_def]; norm_num [logScaleLo])
    (by rw [eipldTable3Alpha_def]; norm_num [logScaleHi])
  have hb0 := log_rat_bounds 3 4 (-2) (lo := 3255829 / 1000000) (hi := 325583 / 100000) hβ
    (by rw [eipldTable3Beta_def]; norm_num [logScaleLo])
    (by rw [eipldTable3Beta_def]; norm_num [logScaleHi])
  have ht0 := log_rat_bounds 0 (-4) 1 (lo := -555963 / 200000) (hi := -1389907 / 500000) hθ
    (by rw [eipldTable3Theta_def]; norm_num [logScaleLo])
    (by rw [eipldTable3Theta_def]; norm_num [logScaleHi])
  have h1b0 := log_rat_bounds 0 3 0 (lo := 3293653 / 1000000) (hi := 1646827 / 500000)
    (by positivity : 0 < 1 + eipldTable3Beta)
    (by rw [eipldTable3Beta_def]; norm_num [logScaleLo])
    (by rw [eipldTable3Beta_def]; norm_num [logScaleHi])
  have hconst_lo : (183712 / 1000000 : ℝ) ≤ Real.log eipldTable3Alpha := by linarith [ha0.1]
  have hz_one : (-15491 / 10000 : ℝ) ≤ sampleTerm 1 ∧ sampleTerm 1 ≤ -1549 / 1000 := by
    have hq2_eq : 1 + (eipldTable3Beta / (1 + eipldTable3Beta)) * (1 : ℝ) ^ (-eipldTable3Alpha) =
        5288224 / 2694112 := by
      rw [eipldTable3Beta_def, Real.one_rpow]; norm_num
    have hl2q := log_rat_bounds (-6) 0 3 (lo := 67441 / 100000) (hi := 33721 / 50000)
      (by norm_num : (0 : ℝ) < 5288224 / 2694112)
      (by norm_num [logScaleLo]) (by norm_num [logScaleHi])
    have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808 :=
      ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩
    unfold sampleTerm
    rw [hq2_eq, Real.one_rpow, Real.one_rpow, Real.log_one, show (1 + 1 : ℝ) = 2 by norm_num,
      eipldTable3Beta_def, eipldTable3Theta_def]
    constructor <;> linarith [hl2.1, hl2.2, hl2q.1, hl2q.2]
  have h1 :=
    sampleTerm_of_witness (1 / 2) (-1) 0 0 (-13863 / 20000) (-34657 / 50000)
      (272 / 625) (4353 / 10000) (7173 / 5000) 2 2 (-2) (4511 / 12500)
      (6429 / 2000) 4 0 (-1) (116767 / 100000) (-4157 / 2000) (-5193 / 2500)
      (by norm_num [logScaleLo, logScaleHi])
  have h2 :=
    sampleTerm_of_witness (3 / 5) 0 1 (-1) (-51083 / 100000) (-25541 / 50000)
      (5417 / 10000) (2709 / 5000) (3853 / 2500) 0 (-4) 3 (5407 / 12500)
      (27787 / 10000) 0 (-2) 2 (51099 / 50000) (-17617 / 10000) (-2201 / 1250)
      (by norm_num [logScaleLo, logScaleHi])
  have h3 :=
    sampleTerm_of_witness (7 / 10) (-6) 2 1 (-8917 / 25000) (-35667 / 100000)
      (3259 / 5000) (6519 / 10000) (8257 / 5000) 0 (-1) 1 (25081 / 50000)
      (24779 / 10000) 3 (-4) 2 (90741 / 100000) (-4017 / 2500) (-16061 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h4 :=
    sampleTerm_of_witness (4 / 5) 2 0 (-1) (-4463 / 20000) (-11157 / 50000)
      (153 / 200) (7651 / 10000) (17647 / 10000) 4 (-2) 0 (28399 / 50000)
      (22589 / 10000) (-2) 2 0 (81487 / 100000) (-771 / 500) (-7707 / 5000)
      (by norm_num [logScaleLo, logScaleHi])
  have h5 :=
    sampleTerm_of_witness (11 / 10) 1 (-2) 1 (9531 / 100000) (2383 / 25000)
      (11211 / 10000) (2803 / 2500) (5303 / 2500) (-6) 3 1 (37599 / 50000)
      (9293 / 5000) 1 (-3) 2 (30991 / 50000) (-3179 / 2000) (-1589 / 1000)
      (by norm_num [logScaleLo, logScaleHi])
  have h6 :=
    sampleTerm_of_witness (13 / 10) (-5) (-1) 3 (6559 / 25000) (26237 / 100000)
      (137 / 100) (13701 / 10000) (11853 / 5000) 6 (-3) 0 (43157 / 50000)
      (1064 / 625) 7 (-1) (-2) (53203 / 100000) (-8517 / 5000) (-1703 / 1000)
      (by norm_num [logScaleLo, logScaleHi])
  have h7 :=
    sampleTerm_of_witness (3 / 2) (-1) 1 0 (20273 / 50000) (40547 / 100000)
      (16267 / 10000) (4067 / 2500) (13139 / 5000) (-4) (-1) 3 (48307 / 50000)
      (7957 / 5000) 3 0 (-1) (46461 / 100000) (-9193 / 5000) (-9191 / 5000)
      (by norm_num [logScaleLo, logScaleHi])
  have h8 :=
    sampleTerm_of_witness 2 1 0 0 (34657 / 50000) (13863 / 20000)
      (22973 / 10000) (11487 / 5000) (32999 / 10000) 1 (-1) 1 (119389 / 100000)
      (7093 / 5000) 6 (-2) (-1) (34967 / 100000) (-21931 / 10000) (-2741 / 1250)
      (by norm_num [logScaleLo, logScaleHi])
  have h9 :=
    sampleTerm_of_witness (11 / 5) 2 (-2) 1 (15769 / 20000) (39423 / 50000)
      (25757 / 10000) (12879 / 5000) (3579 / 1000) 1 2 (-1) (31877 / 25000)
      (13733 / 10000) (-1) (-2) 2 (31721 / 100000) (-23301 / 10000) (-11649 / 5000)
      (by norm_num [logScaleLo, logScaleHi])
  have h10 :=
    sampleTerm_of_witness (5 / 2) (-1) 0 1 (91629 / 100000) (9163 / 10000)
      (7507 / 2500) (30029 / 10000) (40073 / 10000) 2 0 0 (138811 / 100000)
      (13201 / 10000) 2 (-1) 0 (2777 / 10000) (-12631 / 5000) (-25259 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h11 :=
    sampleTerm_of_witness (27 / 10) (-1) 3 (-1) (3973 / 4000) (49663 / 50000)
      (32933 / 10000) (16467 / 5000) (42987 / 10000) 2 3 (-2) (145831 / 100000)
      (6459 / 5000) 1 4 (-3) (25603 / 100000) (-26503 / 10000) (-53 / 20)
      (by norm_num [logScaleLo, logScaleHi])
  have h12 :=
    sampleTerm_of_witness 3 0 1 0 (109861 / 100000) (54931 / 50000)
      (37371 / 10000) (9343 / 2500) (47439 / 10000) 7 (-3) 0 (31137 / 20000)
      (12571 / 10000) (-2) 0 1 (143 / 625) (-7067 / 2500) (-5653 / 2000)
      (by norm_num [logScaleLo, logScaleHi])
  have h13 :=
    sampleTerm_of_witness (33 / 10) 1 (-1) 1 (3731 / 3125) (119393 / 100000)
      (419 / 100) (41901 / 10000) (51983 / 10000) (-3) (-1) 3 (164833 / 100000)
      (12293 / 10000) 2 (-4) 2 (5161 / 25000) (-14961 / 5000) (-29919 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h14 :=
    sampleTerm_of_witness 4 2 0 0 (138629 / 100000) (13863 / 10000)
      (2639 / 500) (52781 / 10000) (31451 / 5000) (-2) 0 2 (183899 / 100000)
      (591 / 500) 5 (-3) 0 (209 / 1250) (-16701 / 5000) (-167 / 50)
      (by norm_num [logScaleLo, logScaleHi])
  have h15 :=
    sampleTerm_of_witness (9 / 2) (-1) 2 0 (150407 / 100000) (18801 / 12500)
      (60793 / 10000) (30397 / 5000) (14189 / 2000) 6 (-2) 0 (195931 / 100000)
      (11579 / 10000) (-2) (-3) 3 (733 / 5000) (-35613 / 10000) (-35611 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h16 :=
    sampleTerm_of_witness (47 / 10) (-4) 1 2 (38689 / 25000) (154757 / 100000)
      (64049 / 10000) (1281 / 200) (37107 / 5000) 3 (-3) 2 (50109 / 25000)
      (11499 / 10000) 4 2 (-3) (13967 / 100000) (-36443 / 10000) (-36441 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h17 :=
    sampleTerm_of_witness 5 0 0 1 (160943 / 100000) (10059 / 6250)
      (34493 / 5000) (68987 / 10000) (79171 / 10000) 3 0 0 (103451 / 50000)
      (11391 / 10000) 4 2 (-3) (13023 / 100000) (-7527 / 2000) (-2352 / 625)
      (by norm_num [logScaleLo, logScaleHi])
  have h18 :=
    sampleTerm_of_witness (27 / 5) 0 3 (-1) (168639 / 100000) (1054 / 625)
      (75661 / 10000) (37831 / 5000) (42937 / 5000) 3 3 (-2) (215029 / 100000)
      (11269 / 10000) (-3) 2 0 (11947 / 100000) (-19567 / 5000) (-9783 / 2500)
      (by norm_num [logScaleLo, logScaleHi])
  have h19 :=
    sampleTerm_of_witness 7 (-5) 2 2 (194591 / 100000) (6081 / 3125)
      (12913 / 1250) (20661 / 2000) (113639 / 10000) (-2) 2 1 (60761 / 25000)
      (10929 / 10000) 0 3 (-2) (8883 / 100000) (-44309 / 10000) (-44307 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h20 :=
    sampleTerm_of_witness (15 / 2) (-1) 1 1 (20149 / 10000) (201491 / 100000)
      (5611 / 500) (112221 / 10000) (122597 / 10000) 3 (-4) 3 (250631 / 100000)
      (2171 / 2000) 0 3 (-2) (2051 / 25000) (-45711 / 10000) (-45709 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h21 :=
    sampleTerm_of_witness (44 / 5) 4 (-2) 1 (8699 / 4000) (54369 / 25000)
      (135949 / 10000) (2719 / 200) (73221 / 5000) 4 (-3) 2 (67101 / 25000)
      (2141 / 2000) 4 (-1) (-1) (1703 / 25000) (-24497 / 5000) (-48991 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  have h22 :=
    sampleTerm_of_witness 9 0 2 0 (109861 / 50000) (219723 / 100000)
      (69833 / 5000) (139667 / 10000) (75089 / 5000) 0 1 1 (270923 / 100000)
      (5343 / 5000) 4 (-1) (-1) (3317 / 50000) (-49459 / 10000) (-3091 / 625)
      (by norm_num [logScaleLo, logScaleHi])
  have h23 :=
    sampleTerm_of_witness (51 / 5) (-3) 4 0 (116119 / 50000) (232239 / 100000)
      (1623 / 100) (162301 / 10000) (172929 / 10000) 4 3 (-2) (285029 / 100000)
      (1059 / 1000) 4 (-1) (-1) (1433 / 25000) (-52063 / 10000) (-2603 / 500)
      (by norm_num [logScaleLo, logScaleHi])
  have h24 :=
    sampleTerm_of_witness 22 3 (-2) 2 (19319 / 6250) (61821 / 20000)
      (51029 / 1250) (408233 / 10000) (420339 / 10000) (-4) 3 2 (373847 / 100000)
      (5117 / 5000) 7 0 (-3) (2313 / 100000) (-2737 / 400) (-34211 / 5000)
      (by norm_num [logScaleLo, logScaleHi])
  have h25 :=
    sampleTerm_of_witness (49 / 2) (-1) 5 (-1) (319867 / 100000) (79967 / 25000)
      (232257 / 5000) (92903 / 2000) (95399 / 2000) 4 1 0 (96623 / 25000)
      (5103 / 5000) 7 0 (-3) (2039 / 100000) (-283 / 40) (-70747 / 10000)
      (by norm_num [logScaleLo, logScaleHi])
  rw [hll_eq, sum_transceiverRepairTimes]
  constructor <;> linarith [hconst_lo, ha0.1, ha0.2, hb0.1, hb0.2, ht0.1, ht0.2, h1b0.1, h1b0.2,
    hz_one.1, hz_one.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2,
    h13.1, h13.2, h14.1, h14.2, h15.1, h15.2, h16.1, h16.2, h17.1, h17.2, h18.1, h18.2,
    h19.1, h19.2, h20.1, h20.2, h21.1, h21.2, h22.1, h22.2, h23.1, h23.2, h24.1, h24.2,
    h25.1, h25.2]

/-- Verified Table 2 negative log-likelihood bounds for EIPLD on the Table 1 transceiver dataset
at the Table 3 MLEs (true `-log L ≈ 89.453158`, reported rounded as `89.45`). -/
theorem neg_eipldLogLikelihood_table1_bounds :
    89.44 < -eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta ∧
      -eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta < 89.47 := by
  simpa only [show (89.44 : ℝ) = 8944 / 100 by norm_num,
    show (89.47 : ℝ) = 8947 / 100 by norm_num] using neg_eipldLogLikelihood_table1_interval

/-- Verified Table 2 AIC bounds for EIPLD on the Table 1 transceiver dataset (`q = 3`; true
`AIC ≈ 184.906317`, reported rounded as `184.91`). -/
theorem aic_eipld_table1_bounds :
    184.88 < aic (eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta) 3 ∧
      aic (eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta) 3 < 184.94 := by
  have h := neg_eipldLogLikelihood_table1_bounds
  rw [aic_def]
  norm_num
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma log_forty_bounds : (3.6888 : ℝ) < Real.log 40 ∧ Real.log 40 < 3.6889 := by
  have h40 : (40 : ℝ) = 2 ^ 3 * 5 := by norm_num
  rw [h40, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat]
  exact ⟨by linarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
    by linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

/-- Verified Table 2 BIC bounds for EIPLD on the Table 1 transceiver dataset (`q = 3, n = 40`;
true `BIC ≈ 189.972955`, reported rounded as `189.97`). -/
theorem bic_eipld_table1_bounds :
    189.94 < bic (eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta) 3 40 ∧
      bic (eipldLogLikelihood transceiverRepairTimes
        eipldTable3Alpha eipldTable3Beta eipldTable3Theta) 3 40 < 190.01 := by
  have h := neg_eipldLogLikelihood_table1_bounds
  have hl := log_forty_bounds
  rw [bic_def]
  norm_num
  exact ⟨by linarith [h.1, hl.1], by linarith [h.2, hl.2]⟩

/-- Verified Table 2 comparison: EIPLD attains strictly lower AIC than EPLD (`186.5721`) and
hence all six competing models listed in Table 2. -/
theorem aic_eipld_lt_competitors :
    aic (eipldLogLikelihood transceiverRepairTimes
      eipldTable3Alpha eipldTable3Beta eipldTable3Theta) 3 < 186.5721 :=
  aic_eipld_table1_bounds.2.trans (by norm_num)

/-- Verified Table 2 comparison: EIPLD attains strictly lower BIC than EPLD (`191.6387`) and
hence all six competing models listed in Table 2. -/
theorem bic_eipld_lt_competitors :
    bic (eipldLogLikelihood transceiverRepairTimes
      eipldTable3Alpha eipldTable3Beta eipldTable3Theta) 3 40 < 191.6387 :=
  bic_eipld_table1_bounds.2.trans (by norm_num)

end Papers.arxiv_1808_07410
end
end
