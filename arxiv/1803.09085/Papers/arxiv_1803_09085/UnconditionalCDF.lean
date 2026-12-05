module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros-Apostolos A. Boulogeorgos,
   Nestor D. Chatzidiamantis, George K. Karagiannidis, "Spectrum Sensing with Multiple Primary
   Users over Fading Channels", arXiv:1803.09085 (v1), https://arxiv.org/abs/1803.09085, DOI:
   https://doi.org/10.1109/LCOMM.2016.2554545. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExtendedIncompleteGamma
public import Papers.arxiv_1803_09085.NakagamiSum

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Unconditional Energy Detector Law, CDF, and Rayleigh / Single-PU Special Cases

This module formalizes the unconditional probability distribution and cumulative distribution
function (CDF) of the classical energy detector test statistic over Nakagami-$m$ flat-fading
channels with multiple primary users (Theorem 1 and every intermediate step in its proof), together
with Special Case 1 (Rayleigh fading) and Special Case 2 (single primary user scenario) from
`arXiv:1803.09085v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_09085.unconditionalEnergyMeasure`,
  `Papers.arxiv_1803_09085.cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF`,
  `Papers.arxiv_1803_09085.unconditionalEnergyMeasure_real_Ioi_eq_one_sub_unconditionalEnergyCDF`:
  the unconditional probability law of the energy test statistic obtained by mixing
  `condEnergyMeasure N_s` against `nakagamiSumShiftedMeasure a b c`, and its CDF and strict-tail
  identities with `unconditionalEnergyCDF`.
* `Papers.arxiv_1803_09085.unconditionalEnergyCDF`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDFClosedForm`:
  the unconditional energy test statistic CDF
  $F_T(x \mid \Theta) = \int_c^\infty F_T(x \mid \sigma^2 = y) f_{\sigma^2}(y)\,\mathrm{d}y$ and
  its closed-form expression in terms of `nakagamiSumWeight` and `Real.extendedIncompleteGamma`.
* `Papers.arxiv_1803_09085.unconditionalEnergyCDF_eq_integral_sub_sum`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDF_eq_step1`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDF_eq_step2`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDF_eq_closedForm`,
  `Papers.arxiv_1803_09085.hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure`,
  `Papers.arxiv_1803_09085.cdf_receivedEnergyTestStatistic_unconditional_eq_closedForm`:
  Theorem 1 (`\label{thm:CDF_MPU}`, Eq. (6) `\label{CDF_theta_M_MU}`), its intermediate proof
  steps Eqs. (8), (9), and (10), and its end-to-end law and CDF on the composed test statistic
  `receivedEnergyTestStatistic` with physical `puChannelScale` and `noiseHalfVariance` parameters.
* `Papers.arxiv_1803_09085.rayleighEnergyCDFClosedForm`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDFClosedForm_rayleigh`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDF_rayleigh_eq_closedForm`:
  Special Case 1 (Rayleigh fading, $a_i = 1$, Eq. (14) `\label{CDF_theta_M_MU_Rayleigh}`).
* `Papers.arxiv_1803_09085.singlePUEnergyCDFClosedForm`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDFClosedForm_single`,
  `Papers.arxiv_1803_09085.unconditionalEnergyCDF_single_eq_closedForm`,
  `Papers.arxiv_1803_09085.singlePUDetectionProb`,
  `Papers.arxiv_1803_09085.singlePUFalseAlarmProb`:
  Special Case 2 (single active primary user, $L = 1$, $a = \{m\}$, Eqs. (15)–(17), including
  direct strict-tail event probability identities $\mathbb{P}(T > \gamma)$ via
  `probReal_gt_receivedEnergyTestStatistic_single_eq_singlePUDetectionProb` and
  `probReal_gt_receivedEnergyTestStatistic_allIdle_eq_singlePUFalseAlarmProb`).

## Source correspondence

* `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`
  (`arXiv:1803.09085v1`):
  - Theorem 1 (`\label{thm:CDF_MPU}`, Eq. (6) `\label{CDF_theta_M_MU}`, lines 176–199):
    `unconditionalEnergyMeasure`, `unconditionalEnergyCDF`, `unconditionalEnergyCDFClosedForm`,
    `cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF`,
    `unconditionalEnergyCDF_eq_closedForm`,
    `hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure`,
    `cdf_receivedEnergyTestStatistic_unconditional_eq_closedForm`.
  - Proof of Theorem 1 (lines 201–236):
    - Eq. (8) (`\label{Eq:CDF_generalized_step_1}`, lines 209–215):
      `unconditionalEnergyCDF_eq_integral_sub_sum`.
    - Eq. (9) (`\label{Eq:CDF_theta_1_MU_s1}`, lines 218–221):
      `unconditionalEnergyCDF_eq_step1`.
    - Eq. (10) (`\label{Eq:CDF_theta_1_MU_s2}`, lines 225–233):
      `unconditionalEnergyCDF_eq_step2`.
  - Special Case 1 (Rayleigh fading, lines 272–282):
    - Eq. (14) (`\label{CDF_theta_M_MU_Rayleigh}`, line 276): `rayleighEnergyCDFClosedForm`,
      `unconditionalEnergyCDFClosedForm_rayleigh`, `unconditionalEnergyCDF_rayleigh_eq_closedForm`.
  - Special Case 2 (single PU scenario, lines 286–321):
    - Eq. (15) (`\label{CDF_theta_1_ideal}`, line 293): `singlePUEnergyCDFClosedForm`,
      `unconditionalEnergyCDFClosedForm_single`, `unconditionalEnergyCDF_single_eq_closedForm`.
    - Eq. (16) (`\label{Eq:P_d_Ideal_RF}`, line 307): `singlePUDetectionProb`,
      `singlePUDetectionProb_eq_one_sub_singlePUEnergyCDFClosedForm`,
      `singlePUDetectionProb_eq_one_sub_unconditionalEnergyCDF`,
      `probReal_gt_receivedEnergyTestStatistic_single_eq_singlePUDetectionProb`.
    - Eq. (17) (`\label{Eq:P_fa_Ideal_RF}`, line 319): `singlePUFalseAlarmProb`,
      `singlePUFalseAlarmProb_eq_one_sub_allIdleEnergyCDF`,
      `probReal_gt_receivedEnergyTestStatistic_allIdle_eq_singlePUFalseAlarmProb`,
      `singlePUFalseAlarmProb_pos`, `singlePUFalseAlarmProb_le_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_1803_09085

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### Section 1: Unconditional Energy Law, CDF, and Theorem 1 Proof Steps -/

/-- Unconditional probability distribution of the energy test statistic $T$ over `N_s` complex
samples for `L` active primary users with Nakagami shape vector `a : Fin L → ℕ`, Gamma scale vector
`b : Fin L → ℝ`, and noise half-variance `c = σ_w^2 / 2`, obtained by mixing the conditional
chi-squared law `condEnergyMeasure N_s` against `nakagamiSumShiftedMeasure a b c`. -/
def unconditionalEnergyMeasure {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ)
    (c : ℝ) : Measure ℝ :=
  (nakagamiSumShiftedMeasure a b c).bind (condEnergyMeasure N_s)

/-- Unfolding lemma for `unconditionalEnergyMeasure`. -/
theorem unconditionalEnergyMeasure_def {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ)
    (c : ℝ) :
    unconditionalEnergyMeasure N_s a b c =
      (nakagamiSumShiftedMeasure a b c).bind (condEnergyMeasure N_s) := by
  rfl

/-- For positive fading scales `∀ i, 0 < b i`, `unconditionalEnergyMeasure N_s a b c` is a
probability measure. -/
theorem isProbabilityMeasure_unconditionalEnergyMeasure {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ)
    {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) (c : ℝ) :
    IsProbabilityMeasure (unconditionalEnergyMeasure N_s a b c) := by
  have : IsProbabilityMeasure (nakagamiSumShiftedMeasure a b c) :=
    isProbabilityMeasure_nakagamiSumShiftedMeasure a hb c
  exact isProbabilityMeasure_bind (measurable_condEnergyMeasure N_s).aemeasurable
    (Eventually.of_forall fun y ↦ isProbabilityMeasure_condEnergyMeasure N_s y)

/-- Unconditional cumulative distribution function
$F_T(x \mid \Theta) = \int_c^\infty F_T(x \mid \sigma^2 = y) f_{\sigma^2}(y)\,\mathrm{d}y$ of the
energy test statistic over `N_s` complex samples for `L` active primary users with Nakagami shape
vector `a : Fin L → ℕ`, Gamma scale vector `b : Fin L → ℝ`, and noise half-variance `c = σ_w^2 / 2`.
-/
def unconditionalEnergyCDF {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ) (c x : ℝ) : ℝ :=
  ∫ y in Ioi c, condEnergyCDF N_s y x * nakagamiSumShiftedPDF a b c y

/-- Unfolding lemma for `unconditionalEnergyCDF`. -/
theorem unconditionalEnergyCDF_def {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ) (b : Fin L → ℝ)
    (c x : ℝ) :
    unconditionalEnergyCDF N_s a b c x =
      ∫ y in Ioi c, condEnergyCDF N_s y x * nakagamiSumShiftedPDF a b c y := by
  rfl

/-- Measure-theoretic identification of `unconditionalEnergyCDF`: for `0 < L`, `∀ i, 1 ≤ a i`,
pairwise distinct `0 < b i`, `1 ≤ N_s`, and `0 < c`, the cumulative distribution function
`ProbabilityTheory.cdf` of `unconditionalEnergyMeasure N_s a b c` equals
`unconditionalEnergyCDF N_s a b c x` at every threshold `x : ℝ`. -/
theorem cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF {L : ℕ} (hL : 0 < L)
    {N_s : ℕ} (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c : ℝ} (hc : 0 < c)
    (x : ℝ) :
    cdf (unconditionalEnergyMeasure N_s a b c) x = unconditionalEnergyCDF N_s a b c x := by
  have : IsProbabilityMeasure (nakagamiSumShiftedMeasure a b c) :=
    isProbabilityMeasure_nakagamiSumShiftedMeasure a hb c
  rw [unconditionalEnergyMeasure_def,
    Measure.cdf_bind (nakagamiSumShiftedMeasure a b c) (condEnergyMeasure N_s)
      (measurable_condEnergyMeasure N_s).aemeasurable
      (Eventually.of_forall fun y ↦ isProbabilityMeasure_condEnergyMeasure N_s y) x,
    nakagamiSumShiftedMeasure_eq_withDensity hL ha hb hdist c]
  have hmeas_ind :
      Measurable
        (fun y : ℝ ↦ ENNReal.ofReal ((Ioi c).indicator (nakagamiSumShiftedPDF a b c) y)) := by
    have hpdf : Measurable (nakagamiSumShiftedPDF a b c) := by
      rw [show nakagamiSumShiftedPDF a b c = fun y ↦ nakagamiSumShiftedPDF a b c y from rfl]
      simp_rw [nakagamiSumShiftedPDF_def]
      fun_prop
    exact (hpdf.indicator measurableSet_Ioi).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_ind
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hset :
      (∫ y : ℝ,
        (ENNReal.ofReal ((Ioi c).indicator (nakagamiSumShiftedPDF a b c) y)).toReal •
          cdf (condEnergyMeasure N_s y) x) =
      ∫ y in Ioi c,
        (ENNReal.ofReal ((Ioi c).indicator (nakagamiSumShiftedPDF a b c) y)).toReal •
          cdf (condEnergyMeasure N_s y) x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp [indicator_of_notMem hy]
  rw [hset, unconditionalEnergyCDF_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦ ?_
  have hnonneg : 0 ≤ nakagamiSumShiftedPDF a b c y :=
    nakagamiSumShiftedPDF_nonneg ha hb hdist hy.le
  rw [indicator_of_mem hy, ENNReal.toReal_ofReal hnonneg, smul_eq_mul,
    cdf_condEnergyMeasure_eq_condEnergyCDF hN (hc.trans hy) x, mul_comm]

/-- Strict-tail probability `(Ioi γ)` of `unconditionalEnergyMeasure` equals
`1 - unconditionalEnergyCDF`. -/
theorem unconditionalEnergyMeasure_real_Ioi_eq_one_sub_unconditionalEnergyCDF {L : ℕ}
    (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c : ℝ} (hc : 0 < c)
    (γ : ℝ) :
    (unconditionalEnergyMeasure N_s a b c).real (Ioi γ) =
      1 - unconditionalEnergyCDF N_s a b c γ := by
  have : IsProbabilityMeasure (unconditionalEnergyMeasure N_s a b c) :=
    isProbabilityMeasure_unconditionalEnergyMeasure N_s a hb c
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF hL hN ha hb hdist hc γ]

/-- Closed-form expression for the unconditional cumulative distribution function of the energy
test statistic from Theorem 1 (`\label{CDF_theta_M_MU}`, Eq. (6)). -/
def unconditionalEnergyCDFClosedForm {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ)
    (b : Fin L → ℝ) (c x : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.range N_s, ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
    ∑ j ∈ Finset.range k,
      ((-c) ^ (k - 1 - j) * nakagamiSumWeight a b i k /
        ((n.factorial : ℝ) * b i ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
        ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
        Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
          (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1

/-- Unfolding lemma for `unconditionalEnergyCDFClosedForm`. -/
theorem unconditionalEnergyCDFClosedForm_def {L : ℕ} (N_s : ℕ) (a : Fin L → ℕ)
    (b : Fin L → ℝ) (c x : ℝ) :
    unconditionalEnergyCDFClosedForm N_s a b c x =
      1 - ∑ n ∈ Finset.range N_s, ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        ∑ j ∈ Finset.range k,
          ((-c) ^ (k - 1 - j) * nakagamiSumWeight a b i k /
            ((n.factorial : ℝ) * b i ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
            ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
            Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
              (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1 := by
  rfl

private lemma inv_pow_mul_exp_mul_shiftedGammaModePDF_eq (n : ℕ) (b_i c A y : ℝ) (k : ℕ) :
    (y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF b_i c k y =
      (b_i ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / b_i - A / y)) := by
  rw [shiftedGammaModePDF_def]
  have hexp :
      Real.exp (-A / y) * Real.exp (-(y - c) / b_i) =
        Real.exp (-(y - c) / b_i - A / y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (y ^ n)⁻¹ * Real.exp (-A / y) *
        ((y - c) ^ (k - 1) / (b_i ^ k * ((k - 1).factorial : ℝ)) *
          Real.exp (-(y - c) / b_i)) =
      (b_i ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        ((y ^ n)⁻¹ * (y - c) ^ (k - 1) *
          (Real.exp (-A / y) * Real.exp (-(y - c) / b_i))) := by
      ring
    _ = (b_i ^ k * ((k - 1).factorial : ℝ))⁻¹ *
        ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / b_i - A / y)) := by
      rw [hexp]

/-- For `n : ℕ`, `1 ≤ k`, `0 < c`, `0 < b_i`, and `0 ≤ A`, the conditional chi-square mode kernel
`y ↦ (y ^ n)⁻¹ * exp (-A / y) * shiftedGammaModePDF b_i c k y` is integrable on `Set.Ioi c`. -/
theorem integrableOn_inv_pow_mul_exp_mul_shiftedGammaModePDF (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {c b_i A : ℝ} (hc : 0 < c) (hb : 0 < b_i) (hA : 0 ≤ A) :
    IntegrableOn
      (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF b_i c k y)
      (Ioi c) := by
  have hint :=
    (Real.integrableOn_inv_pow_mul_sub_pow_exp n hk hc hb hA).const_mul
      (b_i ^ k * ((k - 1).factorial : ℝ))⁻¹
  exact IntegrableOn.congr_fun hint
    (fun y _ ↦ (inv_pow_mul_exp_mul_shiftedGammaModePDF_eq n b_i c A y k).symm)
    measurableSet_Ioi

/-- For `n : ℕ`, `0 < c`, `∀ i, 0 < b i`, and `0 ≤ A`, the conditional chi-square tail term
`y ↦ (y ^ n)⁻¹ * exp (-A / y) * nakagamiSumShiftedPDF a b c y` is integrable on `Set.Ioi c`. -/
theorem integrableOn_inv_pow_mul_exp_mul_nakagamiSumShiftedPDF {L : ℕ} (n : ℕ)
    (a : Fin L → ℕ) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    IntegrableOn
      (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumShiftedPDF a b c y)
      (Ioi c) := by
  have hfun :
      (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumShiftedPDF a b c y) =
        fun y : ℝ ↦
          ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
            nakagamiSumWeight a b i k *
              ((y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF (b i) c k y) := by
    ext y
    rw [nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k hk ↦ ?_
  exact (integrableOn_inv_pow_mul_exp_mul_shiftedGammaModePDF n (Finset.mem_Icc.mp hk).1
    hc (hb i) hA).const_mul _

/-- Integral of `(y ^ n)⁻¹ * exp (-A / y) * nakagamiSumShiftedPDF a b c y` over `Set.Ioi c`
expanded across the active primary users and Erlang mode orders. -/
theorem integral_Ioi_inv_pow_mul_exp_mul_nakagamiSumShiftedPDF {L : ℕ} (n : ℕ)
    (a : Fin L → ℕ) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    (∫ y in Ioi c, (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumShiftedPDF a b c y) =
      ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        (nakagamiSumWeight a b i k / (b i ^ k * ((k - 1).factorial : ℝ))) *
          ∫ y in Ioi c,
            (y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / b i - A / y) := by
  have hfun :
      (fun y : ℝ ↦ (y ^ n)⁻¹ * Real.exp (-A / y) * nakagamiSumShiftedPDF a b c y) =
        fun y : ℝ ↦
          ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
            (nakagamiSumWeight a b i k / (b i ^ k * ((k - 1).factorial : ℝ))) *
              ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / b i - A / y)) := by
    ext y
    rw [nakagamiSumShiftedPDF_eq_sum_shiftedGammaModePDF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmode := inv_pow_mul_exp_mul_shiftedGammaModePDF_eq n (b i) c A y k
    calc
      (y ^ n)⁻¹ * Real.exp (-A / y) *
          (nakagamiSumWeight a b i k * shiftedGammaModePDF (b i) c k y) =
        nakagamiSumWeight a b i k *
          ((y ^ n)⁻¹ * Real.exp (-A / y) * shiftedGammaModePDF (b i) c k y) := by ring
      _ = (nakagamiSumWeight a b i k / (b i ^ k * ((k - 1).factorial : ℝ))) *
          ((y ^ n)⁻¹ * (y - c) ^ (k - 1) * Real.exp (-(y - c) / b i - A / y)) := by
        rw [hmode]; ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
    · intro k hk
      exact (Real.integrableOn_inv_pow_mul_sub_pow_exp n (Finset.mem_Icc.mp hk).1 hc
        (hb i) hA).const_mul _
  · intro i _
    refine integrable_finsetSum _ fun k hk ↦ ?_
    exact (Real.integrableOn_inv_pow_mul_sub_pow_exp n (Finset.mem_Icc.mp hk).1 hc
      (hb i) hA).const_mul _

private lemma condEnergyCDF_mul_nakagamiSumShiftedPDF_eq {L : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (a : Fin L → ℕ) (b : Fin L → ℝ) {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : c < y) :
    condEnergyCDF N_s y x * nakagamiSumShiftedPDF a b c y =
      nakagamiSumShiftedPDF a b c y -
        ∑ n ∈ Finset.range N_s,
          ((n.factorial : ℝ)⁻¹ * ((N_s : ℝ) * x / 2) ^ n) *
            ((y ^ n)⁻¹ * Real.exp (-((N_s : ℝ) * x / 2) / y) *
              nakagamiSumShiftedPDF a b c y) := by
  have hy_pos : 0 < y := hc.trans hy
  rw [condEnergyCDF_eq_one_sub_sum hN hy_pos hx, sub_mul, one_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hdiv : (N_s : ℝ) * x / (2 * y) = ((N_s : ℝ) * x / 2) / y := by ring
  have hpow : (((N_s : ℝ) * x / 2) / y) ^ n = ((N_s : ℝ) * x / 2) ^ n * (y ^ n)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, inv_pow]
  have hexp : -(((N_s : ℝ) * x / 2) / y) = -((N_s : ℝ) * x / 2) / y := by ring
  rw [hdiv, hpow, hexp]
  ring

/-- Step 1 of the proof of Theorem 1 (`\label{Eq:CDF_generalized_step_1}`, Eq. (8)):
for integer sample count `1 ≤ N_s`, positive noise half-variance `0 < c`, positive fading scales
`∀ i, 0 < b i`, and `0 ≤ x`, the unconditional CDF decomposes as the total integral of
$f_{\sigma^2}$ minus the finite sum of conditional chi-square tail integrals. -/
theorem unconditionalEnergyCDF_eq_integral_sub_sum {L : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (a : Fin L → ℕ) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unconditionalEnergyCDF N_s a b c x =
      (∫ y in Ioi c, nakagamiSumShiftedPDF a b c y) -
        ∑ n ∈ Finset.range N_s,
          (n.factorial : ℝ)⁻¹ * ((N_s : ℝ) * x / 2) ^ n *
            ∫ y in Ioi c,
              (y ^ n)⁻¹ * Real.exp (-((N_s : ℝ) * x / 2) / y) *
                nakagamiSumShiftedPDF a b c y := by
  have hA : 0 ≤ (N_s : ℝ) * x / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hx) zero_le_two
  have hint_pdf : IntegrableOn (nakagamiSumShiftedPDF a b c) (Ioi c) :=
    integrableOn_nakagamiSumShiftedPDF a hb c
  have hint_sum :
      IntegrableOn
        (fun y : ℝ ↦ ∑ n ∈ Finset.range N_s,
          ((n.factorial : ℝ)⁻¹ * ((N_s : ℝ) * x / 2) ^ n) *
            ((y ^ n)⁻¹ * Real.exp (-((N_s : ℝ) * x / 2) / y) *
              nakagamiSumShiftedPDF a b c y))
        (Ioi c) :=
    integrable_finsetSum _ fun n _ ↦
      (integrableOn_inv_pow_mul_exp_mul_nakagamiSumShiftedPDF n a hb hc hA).const_mul _
  rw [unconditionalEnergyCDF_def]
  have hcongr :
      (∫ y in Ioi c, condEnergyCDF N_s y x * nakagamiSumShiftedPDF a b c y) =
        ∫ y in Ioi c,
          (nakagamiSumShiftedPDF a b c y -
            ∑ n ∈ Finset.range N_s,
              ((n.factorial : ℝ)⁻¹ * ((N_s : ℝ) * x / 2) ^ n) *
                ((y ^ n)⁻¹ * Real.exp (-((N_s : ℝ) * x / 2) / y) *
                  nakagamiSumShiftedPDF a b c y)) :=
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : c < y) ↦
      condEnergyCDF_mul_nakagamiSumShiftedPDF_eq hN a b hc hx hy
  rw [hcongr, integral_sub hint_pdf hint_sum, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, mul_assoc]
  · intro n _
    exact (integrableOn_inv_pow_mul_exp_mul_nakagamiSumShiftedPDF n a hb hc hA).const_mul _

/-- Step 2 of the proof of Theorem 1 (`\label{Eq:CDF_theta_1_MU_s1}`, Eq. (9)):
substituting the shifted sum-of-squared-Nakagami density Eq. (7) and the normalization
$\int_c^\infty f_{\sigma^2}(y)\,\mathrm{d}y = 1$ into Eq. (8) expands the unconditional CDF into a
triple sum of shifted power-exponential integrals. -/
theorem unconditionalEnergyCDF_eq_step1 {L : ℕ} (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unconditionalEnergyCDF N_s a b c x =
      1 - ∑ n ∈ Finset.range N_s, ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        (nakagamiSumWeight a b i k /
          (b i ^ k * ((k - 1).factorial : ℝ) * (n.factorial : ℝ))) *
          ((N_s : ℝ) * x / 2) ^ n *
          ∫ y in Ioi c,
            (y ^ n)⁻¹ * (y - c) ^ (k - 1) *
              Real.exp (-(y - c) / b i - ((N_s : ℝ) * x / 2) / y) := by
  have hA : 0 ≤ (N_s : ℝ) * x / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hx) zero_le_two
  rw [unconditionalEnergyCDF_eq_integral_sub_sum hN a hb hc hx,
    integral_Ioi_nakagamiSumShiftedPDF hL ha hb hdist c]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_Ioi_inv_pow_mul_exp_mul_nakagamiSumShiftedPDF n a hb hc hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Step 3 of the proof of Theorem 1 (`\label{Eq:CDF_theta_1_MU_s2}`, Eq. (10)):
applying the binomial expansion of $(y - c)^{k - 1}$ inside each integral of Eq. (9) expresses the
unconditional CDF as a four-fold finite sum of power-exponential integrals over `(c, ∞)`. -/
theorem unconditionalEnergyCDF_eq_step2 {L : ℕ} (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unconditionalEnergyCDF N_s a b c x =
      1 - ∑ n ∈ Finset.range N_s, ∑ i : Fin L, ∑ k ∈ Finset.Icc 1 (a i),
        ∑ j ∈ Finset.range k,
          (nakagamiSumWeight a b i k /
            ((n.factorial : ℝ) * b i ^ k * ((k - 1).factorial : ℝ))) *
            ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n *
            (-c) ^ (k - 1 - j) * Real.exp (c / b i) *
            ∫ y in Ioi c,
              y ^ (-(n : ℤ) + (j : ℤ)) *
                Real.exp (-((N_s : ℝ) * x / 2) / y - y / b i) := by
  have hA : 0 ≤ (N_s : ℝ) * x / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hx) zero_le_two
  rw [unconditionalEnergyCDF_eq_step1 hL hN ha hb hdist hc hx]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Real.integral_Ioi_inv_pow_mul_sub_pow_exp_eq_sum_integral n (Finset.mem_Icc.mp hk).1
    hc (hb i) hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma zpow_div_pow_eq_inv_pow {b_i : ℝ} (hb : b_i ≠ 0) (n : ℕ) {k j : ℕ}
    (hj : j < k) :
    b_i ^ (-(n : ℤ) + (j : ℤ) + 1) / b_i ^ k = (b_i ^ (k + n - 1 - j))⁻¹ := by
  have hexp :
      (-(n : ℤ) + (j : ℤ) + 1) - (k : ℤ) = -((k + n - 1 - j : ℕ) : ℤ) := by
    omega
  rw [← zpow_natCast b_i k, ← zpow_sub₀ hb, hexp, zpow_neg, zpow_natCast]

/-- **Theorem 1** (`\label{thm:CDF_MPU}`, Eq. (6) `\label{CDF_theta_M_MU}`):
for `0 < L` active primary users, integer sample count `1 ≤ N_s`, integer Nakagami shape factors
`∀ i, 1 ≤ a i`, pairwise distinct positive fading scales `∀ i, 0 < b i`, positive noise
half-variance `0 < c`, and `0 ≤ x`, the unconditional CDF of the energy test statistic equals
`unconditionalEnergyCDFClosedForm N_s a b c x`. -/
theorem unconditionalEnergyCDF_eq_closedForm {L : ℕ} (hL : 0 < L) {N_s : ℕ} (hN : 1 ≤ N_s)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unconditionalEnergyCDF N_s a b c x =
      unconditionalEnergyCDFClosedForm N_s a b c x := by
  have hA : 0 ≤ (N_s : ℝ) * x / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hx) zero_le_two
  rw [unconditionalEnergyCDF_eq_step2 hL hN ha hb hdist hc hx,
    unconditionalEnergyCDFClosedForm_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [Real.integral_Ioi_zpow_mul_exp_neg_div_sub_div n j hc (hb i) hA]
  have hdiv : ((N_s : ℝ) * x / 2) / b i = (N_s : ℝ) * x / (2 * b i) := by ring
  have hbpow := zpow_div_pow_eq_inv_pow (hb i).ne' n hjk
  rw [hdiv]
  calc
    (nakagamiSumWeight a b i k / ((n.factorial : ℝ) * b i ^ k * ((k - 1).factorial : ℝ))) *
        ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * (-c) ^ (k - 1 - j) *
        Real.exp (c / b i) *
        (b i ^ (-(n : ℤ) + (j : ℤ) + 1) *
          Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
            (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1) =
      ((-c) ^ (k - 1 - j) * nakagamiSumWeight a b i k *
        (b i ^ (-(n : ℤ) + (j : ℤ) + 1) / b i ^ k) /
          ((n.factorial : ℝ) * ((k - 1).factorial : ℝ))) *
        ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
        Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
          (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1 := by
      ring
    _ = ((-c) ^ (k - 1 - j) * nakagamiSumWeight a b i k /
          ((n.factorial : ℝ) * b i ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
          ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
          Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
            (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1 := by
      rw [hbpow]
      ring

/-- Measure-theoretic form of Theorem 1: for `0 < L`, `1 ≤ N_s`, `∀ i, 1 ≤ a i`, pairwise distinct
`0 < b i`, `0 < c`, and `0 ≤ x`, the CDF of `unconditionalEnergyMeasure N_s a b c` at `x` equals
`unconditionalEnergyCDFClosedForm N_s a b c x`. -/
theorem cdf_unconditionalEnergyMeasure_eq_closedForm {L : ℕ} (hL : 0 < L) {N_s : ℕ}
    (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    cdf (unconditionalEnergyMeasure N_s a b c) x =
      unconditionalEnergyCDFClosedForm N_s a b c x := by
  rw [cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDF hL hN ha hb hdist hc x,
    unconditionalEnergyCDF_eq_closedForm hL hN ha hb hdist hc hx]

/-- Strict-tail probability `(Ioi γ)` of `unconditionalEnergyMeasure` in closed form via
Theorem 1. -/
theorem unconditionalEnergyMeasure_real_Ioi_eq_one_sub_closedForm {L : ℕ} (hL : 0 < L)
    {N_s : ℕ} (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ}
    (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c γ : ℝ} (hc : 0 < c)
    (hγ : 0 ≤ γ) :
    (unconditionalEnergyMeasure N_s a b c).real (Ioi γ) =
      1 - unconditionalEnergyCDFClosedForm N_s a b c γ := by
  rw [unconditionalEnergyMeasure_real_Ioi_eq_one_sub_unconditionalEnergyCDF hL hN ha hb hdist hc γ,
    unconditionalEnergyCDF_eq_closedForm hL hN ha hb hdist hc hγ]

private lemma map_prod_eq_bind {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α → β → γ} (hf : Measurable (Function.uncurry f)) :
    (μ.prod ν).map (Function.uncurry f) = μ.bind (fun a ↦ ν.map (f a)) := by
  have hker : Measurable (fun a : α ↦ ν.map (f a)) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp_rw [Measure.map_apply hf.of_uncurry_left hs]
      exact measurable_measure_prodMk_left (ν := ν) (hf hs)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs),
    Measure.bind_apply hs hker.aemeasurable]
  exact lintegral_congr fun a ↦ (Measure.map_apply hf.of_uncurry_left hs).symm

/-- **End-to-end unconditional law of `receivedEnergyTestStatistic` (Eqs. (1)–(4), (7), &
Theorem 1)**: if the primary-user channel gains `h i` have mutually independent Nakagami-`m i`
envelopes `‖h i ·‖ ~ nakagamiMeasure (m i) (σ_h_sq i)`, the transmitted signal samples `s n i` and
AWGN samples `w n` are mutually independent zero-mean proper complex Gaussian random variables, and
the fading tuple `h` is independent of the signal/noise sample process `(s, w)`, then the composed
energy test statistic `receivedEnergyTestStatistic` has unconditional law
`unconditionalEnergyMeasure N_s (activePUParam Θ m)
(activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq)) (noiseHalfVariance σ_w_sq)` (for every
occupancy configuration `Θ : OccupancyConfig M`, including `allIdleConfig M` via
`nakagamiSumShiftedMeasure_allIdleConfig`). -/
theorem hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ}
    (Θ : OccupancyConfig M) {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i)
    {d : Fin M → ℝ} (ξ : Fin M → ℝ) {σ_h_sq σ_s_sq : Fin M → ℝ}
    (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i) (hσs : ∀ i, 0 < σ_s_sq i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) {h : Fin M → Ω → ℂ}
    (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin M ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P) :
    HasLaw
      (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))
      (unconditionalEnergyMeasure N_s (activePUParam Θ m)
        (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
        (noiseHalfVariance σ_w_sq)) P := by
  let H : Ω → Fin M → ℂ := fun ω i ↦ h i ω
  let SW : Ω → Fin N_s × (Fin M ⊕ Unit) → Unit → ℂ :=
    fun ω p ↦ Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω
  let Φ : (Fin M → ℂ) → (Fin N_s × (Fin M ⊕ Unit) → Unit → ℂ) → ℝ :=
    fun h₀ sw₀ ↦ receivedEnergyTestStatistic N_s Θ d ξ h₀
      (fun n i ↦ sw₀ (n, .inl i) ()) (fun n ↦ sw₀ (n, .inr ()) ())
  have hH_meas : AEMeasurable H P := AEMeasurable.of_eval hh_meas
  have hSW_meas : AEMeasurable SW P := AEMeasurable.of_eval fun p ↦ by
    rcases p with ⟨n, i | ⟨⟩⟩
    · exact (hs_law n i).aemeasurable
    · exact (hw_law n).aemeasurable
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    dsimp only [Function.uncurry, Φ]
    simp_rw [receivedEnergyTestStatistic_def, energyTestStatistic_def, receivedSignalSample_def]
    fun_prop
  have hpair_meas : AEMeasurable (fun ω ↦ (H ω, SW ω)) P := hH_meas.prodMk hSW_meas
  have hT_meas : AEMeasurable (fun ω ↦ Φ (H ω) (SW ω)) P :=
    hΦ_meas.comp_aemeasurable hpair_meas
  refine ⟨hT_meas, ?_⟩
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hH_meas hSW_meas).mp h_indep_sw
  have _ : IsProbabilityMeasure (P.map SW) :=
    (Measure.isProbabilityMeasure_map_iff hSW_meas).mpr inferInstance
  have hcond (h₀ : Fin M → ℂ) :
      (P.map SW).map (Φ h₀) =
        condEnergyMeasure N_s (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h₀) := by
    rw [AEMeasurable.map_map_of_aemeasurable hΦ_meas.of_uncurry_left.aemeasurable hSW_meas]
    exact (hasLaw_receivedEnergyTestStatistic_condEnergyMeasure Θ
      (fun i ↦ (hd i).le) (fun i ↦ (hσs i).le) hσw h₀ hsw_indep hs_law hw_law).map_eq
  have hvar_meas : Measurable (condComponentVariance Θ d ξ σ_s_sq σ_w_sq) := by
    rw [show condComponentVariance Θ d ξ σ_s_sq σ_w_sq =
      fun h₀ ↦ condComponentVariance Θ d ξ σ_s_sq σ_w_sq h₀ from rfl]
    simp_rw [condComponentVariance_def]
    fun_prop
  have hvar_law := hasLaw_condComponentVariance_nakagamiSumShiftedMeasure Θ hm ξ hd hσh hσs σ_w_sq
    hh_indep hh_law
  have hH_var_map :
      (P.map H).map (condComponentVariance Θ d ξ σ_s_sq σ_w_sq) =
        nakagamiSumShiftedMeasure (activePUParam Θ m)
          (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
          (noiseHalfVariance σ_w_sq) := by
    rw [AEMeasurable.map_map_of_aemeasurable hvar_meas.aemeasurable hH_meas]
    exact hvar_law.map_eq
  calc
    P.map (fun ω ↦ Φ (H ω) (SW ω)) =
        (P.map (fun ω ↦ (H ω, SW ω))).map (Function.uncurry Φ) := by
      rw [AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable hpair_meas]
      rfl
    _ = (P.map H).bind (fun h₀ ↦ (P.map SW).map (Φ h₀)) := by
      rw [hprod, map_prod_eq_bind (P.map H) (P.map SW) hΦ_meas]
    _ = (P.map H).bind
          (fun h₀ ↦ condEnergyMeasure N_s (condComponentVariance Θ d ξ σ_s_sq σ_w_sq h₀)) := by
      congr 1; funext h₀; exact hcond h₀
    _ = ((P.map H).map (condComponentVariance Θ d ξ σ_s_sq σ_w_sq)).bind
          (condEnergyMeasure N_s) := by
      symm
      exact Measure.bind_map hvar_meas.aemeasurable (measurable_condEnergyMeasure N_s).aemeasurable
    _ = unconditionalEnergyMeasure N_s (activePUParam Θ m)
          (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
          (noiseHalfVariance σ_w_sq) := by
      rw [hH_var_map, unconditionalEnergyMeasure_def]

/-- **Theorem 1 end-to-end on `receivedEnergyTestStatistic`** (`\label{thm:CDF_MPU}`, Eq. (6)
`\label{CDF_theta_M_MU}`): for any non-idle occupancy configuration `Θ ≠ allIdleConfig M` (`L > 0`
active primary users) with integer sample count `1 ≤ N_s`, integer Nakagami shapes `1 ≤ m i`,
positive link/signal/noise parameters, and pairwise distinct active-PU Gamma scales
`activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq)`, the unconditional cumulative distribution
function of the composed random test statistic `receivedEnergyTestStatistic` equals
`unconditionalEnergyCDFClosedForm`. -/
theorem cdf_receivedEnergyTestStatistic_unconditional_eq_closedForm {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    {Θ : OccupancyConfig M} (hΘ : Θ ≠ allIdleConfig M) {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin M → ℝ} (ξ : Fin M → ℝ)
    {σ_h_sq σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    (hdist : Pairwise (fun i j ↦
      activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq) i ≠
        activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq) j))
    {h : Fin M → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin M ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (fun ω ↦ receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ()))) x =
      unconditionalEnergyCDFClosedForm N_s (activePUParam Θ m)
        (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
        (noiseHalfVariance σ_w_sq) x := by
  rw [(hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure Θ hm ξ hd hσh hσs hσw
      hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw).map_eq,
    cdf_unconditionalEnergyMeasure_eq_closedForm (activePUCount_pos_iff.mpr hΘ) hN
      (one_le_activePUParam Θ hm) (activePUParam_pos Θ (puChannelScale_pos hm ξ hd hσh hσs))
      hdist (noiseHalfVariance_pos hσw) hx]

/-! ### Section 2: Special Case 1 (Rayleigh Fading, Eq. (14)) -/

/-- Closed-form expression for the unconditional cumulative distribution function of the energy
test statistic under Rayleigh fading ($a_i = 1$ for all $i \in \{1, \dots, L\}$, Eq. (14)
`\label{CDF_theta_M_MU_Rayleigh}`). -/
def rayleighEnergyCDFClosedForm {L : ℕ} (N_s : ℕ) (b : Fin L → ℝ) (c x : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.range N_s, ∑ i : Fin L,
    (nakagamiSumWeight (fun _ ↦ 1) b i 1 / ((n.factorial : ℝ) * b i ^ n)) *
      ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
      Real.extendedIncompleteGamma (-(n : ℝ) + 1) (c / b i) ((N_s : ℝ) * x / (2 * b i)) 1

/-- Unfolding lemma for `rayleighEnergyCDFClosedForm`. -/
theorem rayleighEnergyCDFClosedForm_def {L : ℕ} (N_s : ℕ) (b : Fin L → ℝ) (c x : ℝ) :
    rayleighEnergyCDFClosedForm N_s b c x =
      1 - ∑ n ∈ Finset.range N_s, ∑ i : Fin L,
        (nakagamiSumWeight (fun _ ↦ 1) b i 1 / ((n.factorial : ℝ) * b i ^ n)) *
          ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b i) *
          Real.extendedIncompleteGamma (-(n : ℝ) + 1) (c / b i)
            ((N_s : ℝ) * x / (2 * b i)) 1 := by
  rfl

/-- Setting $a = \{1, 1, \dots, 1\}$ in the Theorem 1 closed form Eq. (6) yields the Rayleigh
closed form Eq. (14) (`\label{CDF_theta_M_MU_Rayleigh}`). -/
theorem unconditionalEnergyCDFClosedForm_rayleigh {L : ℕ} (N_s : ℕ) (b : Fin L → ℝ) (c x : ℝ) :
    unconditionalEnergyCDFClosedForm N_s (fun _ ↦ 1) b c x =
      rayleighEnergyCDFClosedForm N_s b c x := by
  rw [unconditionalEnergyCDFClosedForm_def, rayleighEnergyCDFClosedForm_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := rfl
  rw [hIcc, Finset.sum_singleton, Finset.range_one, Finset.sum_singleton]
  have hpow : 1 + n - 1 - 0 = n := by omega
  rw [hpow]
  simp [mul_one]

/-- **Special Case 1** (Rayleigh fading, Eq. (14) `\label{CDF_theta_M_MU_Rayleigh}`):
when all `L > 0` active primary-user links experience Rayleigh fading ($a_i = 1$) with pairwise
distinct positive scales `b i`, the unconditional energy CDF equals
`rayleighEnergyCDFClosedForm N_s b c x`. -/
theorem unconditionalEnergyCDF_rayleigh_eq_closedForm {L : ℕ} (hL : 0 < L) {N_s : ℕ}
    (hN : 1 ≤ N_s) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    unconditionalEnergyCDF N_s (fun _ ↦ 1) b c x =
      rayleighEnergyCDFClosedForm N_s b c x := by
  rw [unconditionalEnergyCDF_eq_closedForm hL hN (fun _ ↦ le_rfl) hb hdist hc hx,
    unconditionalEnergyCDFClosedForm_rayleigh]

/-! ### Section 3: Special Case 2 (Single PU Scenario, Eqs. (15), (16), and (17)) -/

/-- Closed-form expression for the unconditional cumulative distribution function of the energy
test statistic in the single-PU scenario ($L = 1$, $a = \{m\}$, Eq. (15)
`\label{CDF_theta_1_ideal}`). -/
def singlePUEnergyCDFClosedForm (N_s m : ℕ) (d ξ σ_h_sq σ_s_sq σ_w_sq x : ℝ) : ℝ :=
  let Ω := σ_h_sq * d ^ (-ξ) * σ_s_sq
  1 - (2 * (m : ℝ) ^ m / (Ω ^ m * Real.Gamma (m : ℝ))) *
    Real.exp ((m : ℝ) * σ_w_sq / Ω) *
    ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range N_s,
      ((m - 1).choose k : ℝ) * ((2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / (n.factorial : ℝ)) *
        (-σ_w_sq) ^ (m - 1 - k) * ((N_s : ℝ) * x) ^ n *
        (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
        Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
          ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * x / Ω) 1

/-- Unfolding lemma for `singlePUEnergyCDFClosedForm`. -/
theorem singlePUEnergyCDFClosedForm_def (N_s m : ℕ) (d ξ σ_h_sq σ_s_sq σ_w_sq x : ℝ) :
    singlePUEnergyCDFClosedForm N_s m d ξ σ_h_sq σ_s_sq σ_w_sq x =
      let Ω := σ_h_sq * d ^ (-ξ) * σ_s_sq
      1 - (2 * (m : ℝ) ^ m / (Ω ^ m * Real.Gamma (m : ℝ))) *
        Real.exp ((m : ℝ) * σ_w_sq / Ω) *
        ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range N_s,
          ((m - 1).choose k : ℝ) * ((2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / (n.factorial : ℝ)) *
            (-σ_w_sq) ^ (m - 1 - k) * ((N_s : ℝ) * x) ^ n *
            (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
            Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
              ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * x / Ω) 1 := by
  rfl

private lemma singlePU_summand_eq {N_s m k n : ℕ} (hm : 1 ≤ m) (hk : k < m)
    {d ξ σ_h_sq σ_s_sq : ℝ} (hd : 0 < d) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq)
    (σ_w_sq x : ℝ) :
    let Ω := σ_h_sq * d ^ (-ξ) * σ_s_sq
    let b₀ := activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq
    let c := noiseHalfVariance σ_w_sq
    ((-c) ^ (m - 1 - k) * 1 /
      ((n.factorial : ℝ) * b₀ ^ (m + n - 1 - k) * ((m - 1).factorial : ℝ))) *
      ((m - 1).choose k : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b₀) *
      Real.extendedIncompleteGamma (-(n : ℝ) + (k : ℝ) + 1)
        (c / b₀) ((N_s : ℝ) * x / (2 * b₀)) 1 =
    (2 * (m : ℝ) ^ m / (Ω ^ m * Real.Gamma (m : ℝ))) *
      Real.exp ((m : ℝ) * σ_w_sq / Ω) *
      (((m - 1).choose k : ℝ) * ((2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / (n.factorial : ℝ)) *
        (-σ_w_sq) ^ (m - 1 - k) * ((N_s : ℝ) * x) ^ n *
        (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
        Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
          ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * x / Ω) 1) := by
  intro Ω b₀ c
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hΩ_pos : 0 < Ω :=
    mul_pos (mul_pos hσh (Real.rpow_pos_of_pos hd (-ξ))) hσs
  have hΩ_ne : Ω ≠ 0 := hΩ_pos.ne'
  have hb₀_eq : b₀ = Ω / (2 * (m : ℝ)) := by
    dsimp only [b₀, Ω]
    rw [activePUScale_def]
    ring
  have hb₀_pos : 0 < b₀ := by rw [hb₀_eq]; positivity
  have hb₀_ne : b₀ ≠ 0 := hb₀_pos.ne'
  have hc_eq : c = σ_w_sq / 2 := noiseHalfVariance_def σ_w_sq
  have hgamma : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial, Nat.add_sub_cancel]
  have hcb : c / b₀ = (m : ℝ) * σ_w_sq / Ω := by
    rw [hc_eq, hb₀_eq]
    field_simp [hm_ne, hΩ_ne]
  have hxb : (N_s : ℝ) * x / (2 * b₀) = (m : ℝ) * (N_s : ℝ) * x / Ω := by
    rw [hb₀_eq]
    field_simp [hm_ne, hΩ_ne]
  have halpha : -(n : ℝ) + (k : ℝ) + 1 = (k : ℝ) - (n : ℝ) + 1 := by ring
  have hbpow :
      (b₀ ^ (m + n - 1 - k))⁻¹ =
        (2 * (m : ℝ)) ^ m / Ω ^ m * b₀ ^ ((k : ℤ) - (n : ℤ) + 1) := by
    have hexp :
        -((m + n - 1 - k : ℕ) : ℤ) = -(m : ℤ) + ((k : ℤ) - (n : ℤ) + 1) := by
      omega
    have hbm : (b₀ ^ m)⁻¹ = (2 * (m : ℝ)) ^ m / Ω ^ m := by
      rw [hb₀_eq, div_pow, inv_div]
    rw [← zpow_natCast b₀ (m + n - 1 - k), ← zpow_neg, hexp, zpow_add₀ hb₀_ne,
      zpow_neg, zpow_natCast, hbm]
  have htwo :
      ((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 * (m : ℝ)) ^ m =
        2 * (m : ℝ) ^ m * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by
    rw [mul_pow]
    have h2exp :
        -((m - 1 - k : ℕ) : ℤ) + -(n : ℤ) + (m : ℤ) = 1 + ((k : ℤ) - (n : ℤ)) := by
      omega
    have h2z :
        ((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ m =
          2 * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (m - 1 - k), ← zpow_natCast (2 : ℝ) n,
        ← zpow_natCast (2 : ℝ) m, ← zpow_neg, ← zpow_neg,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h2exp,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    calc
      ((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ m * (m : ℝ) ^ m) =
        (((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ m) * (m : ℝ) ^ m := by
        ring
      _ = 2 * (m : ℝ) ^ m * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) := by
        rw [h2z]; ring
  have hc_pow : (-c) ^ (m - 1 - k) = (-σ_w_sq) ^ (m - 1 - k) * ((2 : ℝ) ^ (m - 1 - k))⁻¹ := by
    rw [hc_eq, ← neg_div, div_eq_mul_inv, mul_pow, inv_pow]
  have hx_pow : ((N_s : ℝ) * x / 2) ^ n = ((N_s : ℝ) * x) ^ n * ((2 : ℝ) ^ n)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, inv_pow]
  rw [hcb, hxb, halpha, hgamma, hc_pow, hx_pow]
  have h1 :
      ((-σ_w_sq) ^ (m - 1 - k) * ((2 : ℝ) ^ (m - 1 - k))⁻¹ * 1 /
        ((n.factorial : ℝ) * b₀ ^ (m + n - 1 - k) * ((m - 1).factorial : ℝ))) *
        ((m - 1).choose k : ℝ) * (((N_s : ℝ) * x) ^ n * ((2 : ℝ) ^ n)⁻¹) =
      (b₀ ^ (m + n - 1 - k))⁻¹ *
        (((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
        ((-σ_w_sq) ^ (m - 1 - k) * ((m - 1).choose k : ℝ) * ((N_s : ℝ) * x) ^ n /
          ((n.factorial : ℝ) * ((m - 1).factorial : ℝ))) := by
    ring
  rw [h1, hbpow, hb₀_eq]
  calc
    (2 * (m : ℝ)) ^ m / Ω ^ m * (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
        (((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹) *
        ((-σ_w_sq) ^ (m - 1 - k) * ((m - 1).choose k : ℝ) * ((N_s : ℝ) * x) ^ n /
          ((n.factorial : ℝ) * ((m - 1).factorial : ℝ))) *
        Real.exp ((m : ℝ) * σ_w_sq / Ω) *
        Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
          ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * x / Ω) 1 =
      (((2 : ℝ) ^ (m - 1 - k))⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (2 * (m : ℝ)) ^ m) *
        ((Ω ^ m)⁻¹ * (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
          ((-σ_w_sq) ^ (m - 1 - k) * ((m - 1).choose k : ℝ) * ((N_s : ℝ) * x) ^ n /
            ((n.factorial : ℝ) * ((m - 1).factorial : ℝ))) *
          Real.exp ((m : ℝ) * σ_w_sq / Ω) *
          Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
            ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * x / Ω) 1) := by
      ring
    _ = (2 * (m : ℝ) ^ m / (Ω ^ m * ((m - 1).factorial : ℝ))) *
        Real.exp ((m : ℝ) * σ_w_sq / Ω) *
        (((m - 1).choose k : ℝ) * ((2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / (n.factorial : ℝ)) *
          (-σ_w_sq) ^ (m - 1 - k) * ((N_s : ℝ) * x) ^ n *
          (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
          Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
            ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * x / Ω) 1) := by
      rw [htwo]
      ring

/-- Setting $L = 1$, $a = \{m\}$, $b = \{\frac{\sigma_h^2 d^{-\xi} \sigma_s^2}{2 m}\}$, and
$c = \frac{\sigma_w^2}{2}$ in Theorem 1 (Eq. (6)) yields the single-PU closed-form CDF Eq. (15)
(`\label{CDF_theta_1_ideal}`). -/
theorem unconditionalEnergyCDFClosedForm_single (N_s : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {d : ℝ} (ξ : ℝ) {σ_h_sq σ_s_sq : ℝ} (hd : 0 < d) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq)
    (σ_w_sq x : ℝ) :
    unconditionalEnergyCDFClosedForm N_s (fun _ : Fin 1 ↦ m)
      (fun _ ↦ activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq)
      (noiseHalfVariance σ_w_sq) x =
      singlePUEnergyCDFClosedForm N_s m d ξ σ_h_sq σ_s_sq σ_w_sq x := by
  let b₀ := activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq
  let c := noiseHalfVariance σ_w_sq
  rw [unconditionalEnergyCDFClosedForm_def, singlePUEnergyCDFClosedForm_def]
  dsimp only
  congr 1
  have hcollapse :
      (∑ n ∈ Finset.range N_s, ∑ i : Fin 1, ∑ k ∈ Finset.Icc 1 m,
        ∑ j ∈ Finset.range k,
          ((-c) ^ (k - 1 - j) * nakagamiSumWeight (fun _ ↦ m) (fun _ ↦ b₀) i k /
            ((n.factorial : ℝ) * b₀ ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
            ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b₀) *
            Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
              (c / b₀) ((N_s : ℝ) * x / (2 * b₀)) 1) =
      ∑ n ∈ Finset.range N_s, ∑ k ∈ Finset.range m,
        ((-c) ^ (m - 1 - k) * 1 /
          ((n.factorial : ℝ) * b₀ ^ (m + n - 1 - k) * ((m - 1).factorial : ℝ))) *
          ((m - 1).choose k : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b₀) *
          Real.extendedIncompleteGamma (-(n : ℝ) + (k : ℝ) + 1)
            (c / b₀) ((N_s : ℝ) * x / (2 * b₀)) 1 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Fin.sum_univ_one]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), nakagamiSumWeight_single_top hm]
    have hzero :
        (∑ k ∈ Finset.Ico 1 m, ∑ j ∈ Finset.range k,
          ((-c) ^ (k - 1 - j) * nakagamiSumWeight (fun _ : Fin 1 ↦ m) (fun _ ↦ b₀) 0 k /
            ((n.factorial : ℝ) * b₀ ^ (k + n - 1 - j) * ((k - 1).factorial : ℝ))) *
            ((k - 1).choose j : ℝ) * ((N_s : ℝ) * x / 2) ^ n * Real.exp (c / b₀) *
            Real.extendedIncompleteGamma (-(n : ℝ) + (j : ℝ) + 1)
              (c / b₀) ((N_s : ℝ) * x / (2 * b₀)) 1) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [nakagamiSumWeight_single_of_lt hk.1 hk.2]
      simp
    rw [hzero, add_zero]
  rw [hcollapse, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact singlePU_summand_eq hm (Finset.mem_range.mp hk) hd hσh hσs σ_w_sq x

/-- **Special Case 2** (Single active PU CDF, Eq. (15) `\label{CDF_theta_1_ideal}`):
for `1 ≤ N_s`, `1 ≤ m`, `0 < d`, `0 < σ_h_sq`, `0 < σ_s_sq`, `0 < σ_w_sq`, and `0 ≤ x`, the
unconditional CDF of the energy test statistic with a single active primary user equals
`singlePUEnergyCDFClosedForm N_s m d ξ σ_h_sq σ_s_sq σ_w_sq x`. -/
theorem unconditionalEnergyCDF_single_eq_closedForm {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (ξ : ℝ) {σ_h_sq σ_s_sq σ_w_sq x : ℝ}
    (hd : 0 < d) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) (hσw : 0 < σ_w_sq) (hx : 0 ≤ x) :
    unconditionalEnergyCDF N_s (fun _ : Fin 1 ↦ m)
      (fun _ ↦ activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq)
      (noiseHalfVariance σ_w_sq) x =
      singlePUEnergyCDFClosedForm N_s m d ξ σ_h_sq σ_s_sq σ_w_sq x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb : ∀ _ : Fin 1, 0 < activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq :=
    fun _ ↦ activePUScale_pos ξ hm_pos hd hσh hσs
  have hdist : Pairwise (fun i j : Fin 1 ↦
      activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq ≠ activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq) :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  rw [unconditionalEnergyCDF_eq_closedForm zero_lt_one hN (fun _ ↦ hm) hb hdist
    (noiseHalfVariance_pos hσw) hx,
    unconditionalEnergyCDFClosedForm_single N_s hm ξ hd hσh hσs σ_w_sq x]

/-- Closed-form detection probability $P_{\mathbf{d}}(\gamma)$ in the single-PU scenario (Eq. (16),
`\label{Eq:P_d_Ideal_RF}`). -/
def singlePUDetectionProb (N_s m : ℕ) (d ξ σ_h_sq σ_s_sq σ_w_sq γ : ℝ) : ℝ :=
  let Ω := σ_h_sq * d ^ (-ξ) * σ_s_sq
  (2 * (m : ℝ) ^ m / (Ω ^ m * Real.Gamma (m : ℝ))) *
    Real.exp ((m : ℝ) * σ_w_sq / Ω) *
    ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range N_s,
      ((m - 1).choose k : ℝ) * ((2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / (n.factorial : ℝ)) *
        (-σ_w_sq) ^ (m - 1 - k) * ((N_s : ℝ) * γ) ^ n *
        (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
        Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
          ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * γ / Ω) 1

/-- Unfolding lemma for `singlePUDetectionProb`. -/
theorem singlePUDetectionProb_def (N_s m : ℕ) (d ξ σ_h_sq σ_s_sq σ_w_sq γ : ℝ) :
    singlePUDetectionProb N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ =
      let Ω := σ_h_sq * d ^ (-ξ) * σ_s_sq
      (2 * (m : ℝ) ^ m / (Ω ^ m * Real.Gamma (m : ℝ))) *
        Real.exp ((m : ℝ) * σ_w_sq / Ω) *
        ∑ k ∈ Finset.range m, ∑ n ∈ Finset.range N_s,
          ((m - 1).choose k : ℝ) * ((2 : ℝ) ^ ((k : ℤ) - (n : ℤ)) / (n.factorial : ℝ)) *
            (-σ_w_sq) ^ (m - 1 - k) * ((N_s : ℝ) * γ) ^ n *
            (Ω / (2 * (m : ℝ))) ^ ((k : ℤ) - (n : ℤ) + 1) *
            Real.extendedIncompleteGamma ((k : ℝ) - (n : ℝ) + 1)
              ((m : ℝ) * σ_w_sq / Ω) ((m : ℝ) * (N_s : ℝ) * γ / Ω) 1 := by
  rfl

/-- The single-PU detection probability Eq. (16) (`\label{Eq:P_d_Ideal_RF}`) is the complementary
CDF $1 - F_T(\gamma \mid \theta = 1)$ of Eq. (15) (`\label{CDF_theta_1_ideal}`). -/
theorem singlePUDetectionProb_eq_one_sub_singlePUEnergyCDFClosedForm
    (N_s m : ℕ) (d ξ σ_h_sq σ_s_sq σ_w_sq γ : ℝ) :
    singlePUDetectionProb N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ =
      1 - singlePUEnergyCDFClosedForm N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ := by
  rw [singlePUDetectionProb_def, singlePUEnergyCDFClosedForm_def]
  ring

/-- For `1 ≤ N_s`, `1 ≤ m`, `0 < d`, `0 < σ_h_sq`, `0 < σ_s_sq`, `0 < σ_w_sq`, and `0 ≤ γ`, the
single-PU detection probability Eq. (16) equals `1 - unconditionalEnergyCDF`. -/
theorem singlePUDetectionProb_eq_one_sub_unconditionalEnergyCDF {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (ξ : ℝ) {σ_h_sq σ_s_sq σ_w_sq γ : ℝ}
    (hd : 0 < d) (hσh : 0 < σ_h_sq) (hσs : 0 < σ_s_sq) (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    singlePUDetectionProb N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ =
      1 - unconditionalEnergyCDF N_s (fun _ : Fin 1 ↦ m)
        (fun _ ↦ activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) γ := by
  rw [singlePUDetectionProb_eq_one_sub_singlePUEnergyCDFClosedForm,
    unconditionalEnergyCDF_single_eq_closedForm hN hm ξ hd hσh hσs hσw hγ]

private lemma unconditionalEnergyMeasure_congr_fin {L₁ L₂ : ℕ} (hL : L₁ = L₂) (N_s : ℕ)
    (a₁ : Fin L₁ → ℕ) (a₂ : Fin L₂ → ℕ) (b₁ : Fin L₁ → ℝ) (b₂ : Fin L₂ → ℝ)
    (ha : ∀ i, a₁ i = a₂ (i.cast hL)) (hb : ∀ i, b₁ i = b₂ (i.cast hL)) (c : ℝ) :
    unconditionalEnergyMeasure N_s a₁ b₁ c = unconditionalEnergyMeasure N_s a₂ b₂ c := by
  subst hL
  have ha_eq : a₁ = a₂ := funext ha
  have hb_eq : b₁ = b₂ := funext hb
  rw [ha_eq, hb_eq]

/-- **End-to-end single-PU detection probability (Eq. (16), `\label{Eq:P_d_Ideal_RF}`, line 307)**:
in the single-primary-user scenario (`M = 1`, active configuration `Θ = fun _ ↦ true`), the event
probability `P.real {ω | γ < T ω}` that `receivedEnergyTestStatistic` exceeds threshold `γ ≥ 0`
equals `singlePUDetectionProb N_s (m 0) (d 0) (ξ 0) (σ_h_sq 0) (σ_s_sq 0) σ_w_sq γ`. -/
theorem probReal_gt_receivedEnergyTestStatistic_single_eq_singlePUDetectionProb {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin 1 → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin 1 → ℝ} (ξ : Fin 1 → ℝ)
    {σ_h_sq σ_s_sq : Fin 1 → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {h : Fin 1 → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin 1 → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin 1 ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin 1 ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | γ < receivedEnergyTestStatistic N_s (onlyFirstPUActiveConfig 0) d ξ
        (fun i ↦ h i ω) (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} =
      singlePUDetectionProb N_s (m 0) (d 0) (ξ 0) (σ_h_sq 0) (σ_s_sq 0) σ_w_sq γ := by
  let Θ₁ : OccupancyConfig 1 := onlyFirstPUActiveConfig 0
  have hlaw := hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure Θ₁ hm ξ hd hσh hσs
    hσw hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw
  have hprob := hlaw.measureReal_eq (p := fun u : ℝ ↦ γ < u) measurableSet_Ioi
  change P.real {ω | γ < receivedEnergyTestStatistic N_s Θ₁ d ξ
      (fun i ↦ h i ω) (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} = _
  rw [hprob]
  have hcast :=
    unconditionalEnergyMeasure_congr_fin (activePUCount_onlyFirstPUActiveConfig 0) N_s
      (activePUParam Θ₁ m) (fun _ : Fin 1 ↦ m 0)
      (activePUParam Θ₁ (puChannelScale m d ξ σ_h_sq σ_s_sq))
      (fun _ : Fin 1 ↦ activePUScale (m 0 : ℝ) (d 0) (ξ 0) (σ_h_sq 0) (σ_s_sq 0))
      (fun i ↦ activePUParam_onlyFirstPUActiveConfig m i)
      (fun i ↦ (activePUParam_onlyFirstPUActiveConfig (puChannelScale m d ξ σ_h_sq σ_s_sq) i).trans
        (puChannelScale_def m d ξ σ_h_sq σ_s_sq 0))
      (noiseHalfVariance σ_w_sq)
  have hb0 : ∀ _ : Fin 1, 0 < activePUScale (m 0 : ℝ) (d 0) (ξ 0) (σ_h_sq 0) (σ_s_sq 0) :=
    fun _ ↦ activePUScale_pos (ξ 0) (Nat.cast_pos.mpr (hm 0)) (hd 0) (hσh 0) (hσs 0)
  have hdist0 : Pairwise (fun i j : Fin 1 ↦
      activePUScale (m 0 : ℝ) (d 0) (ξ 0) (σ_h_sq 0) (σ_s_sq 0) ≠
        activePUScale (m 0 : ℝ) (d 0) (ξ 0) (σ_h_sq 0) (σ_s_sq 0)) :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  change (unconditionalEnergyMeasure N_s (activePUParam Θ₁ m)
      (activePUParam Θ₁ (puChannelScale m d ξ σ_h_sq σ_s_sq))
      (noiseHalfVariance σ_w_sq)).real (Ioi γ) = _
  rw [hcast, unconditionalEnergyMeasure_real_Ioi_eq_one_sub_unconditionalEnergyCDF zero_lt_one hN
      (fun _ ↦ hm 0) hb0 hdist0 (noiseHalfVariance_pos hσw) γ,
    ← singlePUDetectionProb_eq_one_sub_unconditionalEnergyCDF hN (hm 0) (ξ 0) (hd 0) (hσh 0)
      (hσs 0) hσw hγ]

/-- Closed-form false-alarm probability $P_{\mathbf{fa}}(\gamma)$ in the single-PU scenario
(Eq. (17), `\label{Eq:P_fa_Ideal_RF}`). -/
def singlePUFalseAlarmProb (N_s : ℕ) (σ_w_sq γ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N_s,
    ((n.factorial : ℝ)⁻¹) * ((N_s : ℝ) * γ / σ_w_sq) ^ n *
      Real.exp (-((N_s : ℝ) * γ / σ_w_sq))

/-- Unfolding lemma for `singlePUFalseAlarmProb`. -/
theorem singlePUFalseAlarmProb_def (N_s : ℕ) (σ_w_sq γ : ℝ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ =
      ∑ n ∈ Finset.range N_s,
        ((n.factorial : ℝ)⁻¹) * ((N_s : ℝ) * γ / σ_w_sq) ^ n *
          Real.exp (-((N_s : ℝ) * γ / σ_w_sq)) := by
  rfl

/-- For `1 ≤ N_s`, `0 < σ_w_sq`, and `0 ≤ γ`, the single-PU false-alarm probability Eq. (17)
(`\label{Eq:P_fa_Ideal_RF}`) equals $1 - F_T(\gamma \mid \Theta_0)$ from Lemma 1
(`\label{Eq:CDF_FA_MPU_all_idle}`). -/
theorem singlePUFalseAlarmProb_eq_one_sub_allIdleEnergyCDF {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (d ξ σ_s_sq : Fin M → ℝ) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ =
      1 - allIdleEnergyCDF N_s d ξ σ_s_sq σ_w_sq h γ := by
  rw [allIdleEnergyCDF_eq_one_sub_sum hN d ξ σ_s_sq hσw h hγ, singlePUFalseAlarmProb_def]
  ring

/-- For `1 ≤ N_s`, `0 < σ_w_sq`, and `0 ≤ γ`, `singlePUFalseAlarmProb N_s σ_w_sq γ` equals
`1 - condEnergyCDF N_s (noiseHalfVariance σ_w_sq) γ`. -/
theorem singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF {N_s : ℕ} (hN : 1 ≤ N_s)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) {γ : ℝ} (hγ : 0 ≤ γ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ =
      1 - condEnergyCDF N_s (noiseHalfVariance σ_w_sq) γ := by
  have h1 := singlePUFalseAlarmProb_eq_one_sub_allIdleEnergyCDF (M := 1) hN
    (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) hσw (fun _ ↦ 0) hγ
  simpa [noiseHalfVariance_def] using h1

/-- **End-to-end all-idle / single-PU false-alarm probability (Eq. (17),
`\label{Eq:P_fa_Ideal_RF}`)**: under `allIdleConfig M`, the event probability
`P.real {ω | γ < T ω}` that `receivedEnergyTestStatistic` exceeds threshold `γ ≥ 0` equals
`singlePUFalseAlarmProb N_s σ_w_sq γ`. -/
theorem probReal_gt_receivedEnergyTestStatistic_allIdle_eq_singlePUFalseAlarmProb {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {d : Fin M → ℝ} (ξ : Fin M → ℝ) {σ_s_sq : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hσs : ∀ i, 0 ≤ σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) (h : Fin M → ℂ)
    {s : Fin N_s → Fin M → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hindep : iIndepFun
      (fun (p : Fin N_s × (Fin M ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    P.real {ω | γ < receivedEnergyTestStatistic N_s (allIdleConfig M) d ξ h
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} =
      singlePUFalseAlarmProb N_s σ_w_sq γ := by
  have hlaw := hasLaw_receivedEnergyTestStatistic_condEnergyMeasure (allIdleConfig M) (ξ := ξ)
    hd hσs hσw h hindep hs_law hw_law
  have : IsProbabilityMeasure
      (condEnergyMeasure N_s (condComponentVariance (allIdleConfig M) d ξ σ_s_sq σ_w_sq h)) :=
    isProbabilityMeasure_condEnergyMeasure N_s _
  rw [hlaw.measureReal_eq (p := fun u : ℝ ↦ γ < u) measurableSet_Ioi]
  change (condEnergyMeasure N_s
      (condComponentVariance (allIdleConfig M) d ξ σ_s_sq σ_w_sq h)).real (Ioi γ) = _
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_condEnergyMeasure_eq_condEnergyCDF hN
      (condComponentVariance_pos (allIdleConfig M) hd hσs hσw h) γ,
    ← allIdleEnergyCDF_def,
    ← singlePUFalseAlarmProb_eq_one_sub_allIdleEnergyCDF hN d ξ σ_s_sq hσw h hγ]

/-- For `1 ≤ N_s`, `0 < σ_w_sq`, and `0 ≤ γ`, the single-PU false-alarm probability is strictly
positive. -/
theorem singlePUFalseAlarmProb_pos {N_s : ℕ} (hN : 1 ≤ N_s) {σ_w_sq γ : ℝ}
    (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    0 < singlePUFalseAlarmProb N_s σ_w_sq γ := by
  rw [singlePUFalseAlarmProb_def]
  have h0_mem : (0 : ℕ) ∈ Finset.range N_s := Finset.mem_range.mpr hN
  have h0_pos :
      0 < ((0 : ℕ).factorial : ℝ)⁻¹ * ((N_s : ℝ) * γ / σ_w_sq) ^ (0 : ℕ) *
        Real.exp (-((N_s : ℝ) * γ / σ_w_sq)) := by
    simp [Real.exp_pos]
  refine Finset.sum_pos' (fun n _ ↦ ?_) ⟨0, h0_mem, h0_pos⟩
  have harg : 0 ≤ (N_s : ℝ) * γ / σ_w_sq :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg N_s) hγ) hσw.le
  positivity

/-- For `1 ≤ N_s`, `0 < σ_w_sq`, and `0 ≤ γ`, the single-PU false-alarm probability is at most
`1`. -/
theorem singlePUFalseAlarmProb_le_one {N_s : ℕ} (hN : 1 ≤ N_s) {σ_w_sq γ : ℝ}
    (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ ≤ 1 := by
  rw [singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hγ]
  linarith [condEnergyCDF_nonneg N_s (noiseHalfVariance σ_w_sq) γ]

end Papers.arxiv_1803_09085

end
