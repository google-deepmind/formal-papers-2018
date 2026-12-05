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

public import Papers.arxiv_1803_09085.GroupedCDF

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import TauCeti.Probability.Cdf

/-!
# Multi-PU Detection and False-Alarm Probabilities, Joint Conditioning, and Section IV Benchmarks

This module formalizes the occupancy-indexed unconditional energy test statistic law and cumulative
distribution function $F_T(x \mid \Theta)$, the multiple-primary-user (multi-PU) detection
probability $P_{\mathbf{d}}(\gamma)$ and false-alarm probability $P_{\mathbf{fa}}(\gamma)$ together
with their end-to-end random-variable strict-tail probability characterizations, joint conditional
probability identities $\mathbb{P}(T > \gamma \mid \theta_0 = 1)$ and
$\mathbb{P}(T > \gamma \mid \theta_0 = 0)$, closed-form evaluations for general integer Nakagami-$m$
fading (both with and without scale distinctness) as well as Rayleigh fading, the Eq. (13) free
variable discrepancy witness, and Section IV analytical benchmark reductions from
`arXiv:1803.09085v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1803_09085.occupancyEnergyMeasure`,
  `Papers.arxiv_1803_09085.occupancyEnergyMeasure_eq_unconditionalEnergyMeasure`,
  `Papers.arxiv_1803_09085.hasLaw_receivedEnergyTestStatistic_occupancyEnergyMeasure`,
  `Papers.arxiv_1803_09085.occupancyEnergyCDF`,
  `Papers.arxiv_1803_09085.cdf_occupancyEnergyMeasure_eq_occupancyEnergyCDF`:
  canonical probability law, cumulative distribution function $F_T(x \mid \Theta)$, and strict-tail
  probability $\mathbb{P}(T > \gamma \mid \Theta) = 1 - F_T(\gamma \mid \Theta)$
  (`probReal_gt_receivedEnergyTestStatistic_eq_one_sub_occupancyEnergyCDF`) of the composed test
  statistic `receivedEnergyTestStatistic` under any occupancy configuration $\Theta \in \{0, 1\}^M$
  without distinct-scale restrictions.
* `Papers.arxiv_1803_09085.multiPUDetectionProb`,
  `Papers.arxiv_1803_09085.multiPUFalseAlarmProb`,
  `Papers.arxiv_1803_09085.multiPUDetectionProb_eq_groupedClosedForm`,
  `Papers.arxiv_1803_09085.multiPUDetectionProb_eq_closedForm`,
  `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_eq_groupedClosedForm`,
  `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_eq_closedForm`,
  `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_ne_printed_eq13_of_ne`:
  multi-PU detection and false-alarm probabilities (Eqs. (12) and (13)), grouped and ungrouped
  closed-form evaluations, Rayleigh specializations, end-to-end strict-tail sums, and the Eq. (13)
  unbound-variable counterexample.
* `Papers.arxiv_1803_09085.condProbReal_gt_receivedEnergyTestStatistic_detection`,
  `Papers.arxiv_1803_09085.condProbReal_gt_receivedEnergyTestStatistic_falseAlarm`,
  `Papers.arxiv_1803_09085.condProbReal_gt_receivedEnergyTestStatistic_detection_bernoulli`,
  `Papers.arxiv_1803_09085.condProbReal_gt_receivedEnergyTestStatistic_falseAlarm_bernoulli`:
  joint probability-space conditional detection and false-alarm identities for random occupancy
  `Θ_rv` independent of `(h, s, w)`.
* `Papers.arxiv_1803_09085.multiPUDetectionProb_zero_interferer_eq_singlePUDetectionProb`,
  `Papers.arxiv_1803_09085.multiPUFalseAlarmProb_zero_interferer_eq_singlePUFalseAlarmProb`,
  `Papers.arxiv_1803_09085.sectionIV_sixPU_rayleigh_benchmark`:
  Section IV reduction to the single-PU benchmark when $p = 0$ and baseline parameter witnesses.

## Source correspondence

* `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`
  (`arXiv:1803.09085v1`):
  - Multi-PU detection and false-alarm probabilities (lines 251–265):
    - Eq. (12) (`\label{Eq:Detection_Probability_M_PU}`, line 253): `multiPUDetectionProb`,
      `multiPUDetectionProb_eq_groupedClosedForm`, `multiPUDetectionProb_eq_closedForm`,
      `multiPUDetectionProb_puChannelScale_eq_closedForm`,
      `multiPUDetectionProb_rayleigh_eq_closedForm`,
      `multiPUDetectionProb_eq_sum_probReal_gt_receivedEnergyTestStatistic`,
      `condProbReal_gt_receivedEnergyTestStatistic_detection`.
    - Eq. (13) (`\label{Eq:False_Alarm_Probability_M_PU}`, line 259): `multiPUFalseAlarmProb`,
      `multiPUFalseAlarmProb_eq_sum_idleFirst`, `multiPUFalseAlarmProb_eq_groupedClosedForm`,
      `multiPUFalseAlarmProb_eq_closedForm`,
      `multiPUFalseAlarmProb_puChannelScale_eq_closedForm`,
      `multiPUFalseAlarmProb_rayleigh_eq_closedForm`,
      `multiPUFalseAlarmProb_eq_sum_probReal_gt_receivedEnergyTestStatistic`,
      `multiPUFalseAlarmProb_ne_printed_eq13_of_ne`,
      `multiPUFalseAlarmProb_ne_printed_eq13_at_one`,
      `condProbReal_gt_receivedEnergyTestStatistic_falseAlarm`.
  - Section IV (`\label{sec:Numerical_Results}`, lines 331–377):
    `multiPUDetectionProb_zero_interferer_eq_singlePUDetectionProb`,
    `multiPUFalseAlarmProb_zero_interferer_eq_singlePUFalseAlarmProb`,
    `sectionIV_sixPU_rayleigh_benchmark`.

## Formalization notes

* In Eq. (13) (`\label{Eq:False_Alarm_Probability_M_PU}`, line 262 of `arXiv:1803.09085v1`), the
  all-idle tail sum multiplying $P_r(\Theta_0)$ prints the dummy symbol `x` instead of the
  detector threshold `\gamma`, whereas both the left-hand side $P_{\mathbf{fa}}(\gamma)$ and the
  first sum evaluate at `\gamma`. Theorems `multiPUFalseAlarmProb_ne_printed_eq13_of_ne` and
  `multiPUFalseAlarmProb_ne_printed_eq13_at_one` formalize concrete counterexamples whenever
  $P_r(\Theta_0) \ne 0$ and $x \ne \gamma$, and `multiPUFalseAlarmProb` evaluates both terms at
  $\gamma$.
-/

public section

noncomputable section

namespace Papers.arxiv_1803_09085

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-! ### Section 1: Occupancy-Indexed Energy Law and Cumulative Distribution Function -/

/-- Unconditional probability law of the energy test statistic $T$ given occupancy configuration
`Θ : OccupancyConfig M`: equals `condEnergyMeasure N_s c` when `Θ = allIdleConfig M`, and
`unconditionalEnergyMeasure` on the active subset `activePUs Θ` otherwise. -/
def occupancyEnergyMeasure {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ) (b : Fin M → ℝ) (c : ℝ)
    (Θ : OccupancyConfig M) : Measure ℝ :=
  if Θ = allIdleConfig M then
    condEnergyMeasure N_s c
  else
    unconditionalEnergyMeasure N_s (activePUParam Θ m) (activePUParam Θ b) c

/-- Unfolding lemma for `occupancyEnergyMeasure`. -/
theorem occupancyEnergyMeasure_def {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ) (b : Fin M → ℝ) (c : ℝ)
    (Θ : OccupancyConfig M) :
    occupancyEnergyMeasure N_s m b c Θ =
      if Θ = allIdleConfig M then
        condEnergyMeasure N_s c
      else
        unconditionalEnergyMeasure N_s (activePUParam Θ m) (activePUParam Θ b) c := by
  rfl

/-- Unified Giry-mixture representation: for **every** occupancy configuration
`Θ : OccupancyConfig M` (including `allIdleConfig M`), `occupancyEnergyMeasure N_s m b c Θ`
coincides with `unconditionalEnergyMeasure N_s (activePUParam Θ m) (activePUParam Θ b) c`. -/
theorem occupancyEnergyMeasure_eq_unconditionalEnergyMeasure {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ)
    (b : Fin M → ℝ) (c : ℝ) (Θ : OccupancyConfig M) :
    occupancyEnergyMeasure N_s m b c Θ =
      unconditionalEnergyMeasure N_s (activePUParam Θ m) (activePUParam Θ b) c := by
  rw [occupancyEnergyMeasure_def]
  split_ifs with hΘ
  · subst hΘ
    rw [unconditionalEnergyMeasure_def, nakagamiSumShiftedMeasure_allIdleConfig,
      Measure.dirac_bind (measurable_condEnergyMeasure N_s)]
  · rfl

/-- For positive fading scales `∀ i, 0 < b i`, `occupancyEnergyMeasure N_s m b c Θ` is a
probability measure for every occupancy configuration `Θ`. -/
theorem isProbabilityMeasure_occupancyEnergyMeasure {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ)
    {b : Fin M → ℝ} (hb : ∀ i, 0 < b i) (c : ℝ) (Θ : OccupancyConfig M) :
    IsProbabilityMeasure (occupancyEnergyMeasure N_s m b c Θ) := by
  rw [occupancyEnergyMeasure_def]
  split_ifs
  · exact isProbabilityMeasure_condEnergyMeasure N_s c
  · exact isProbabilityMeasure_unconditionalEnergyMeasure N_s (activePUParam Θ m)
      (activePUParam_pos Θ hb) c

/-- **End-to-end law of `receivedEnergyTestStatistic` under any occupancy configuration `Θ`**:
under independent Nakagami-`m i` fading `h` and independent proper complex Gaussian signals `s` and
AWGN `w` (jointly independent of `h`), `receivedEnergyTestStatistic N_s Θ ...` has law
`occupancyEnergyMeasure N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) (noiseHalfVariance σ_w_sq) Θ`. -/
theorem hasLaw_receivedEnergyTestStatistic_occupancyEnergyMeasure {Ω : Type*}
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
      (occupancyEnergyMeasure N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) Θ) P := by
  rw [occupancyEnergyMeasure_eq_unconditionalEnergyMeasure]
  exact hasLaw_receivedEnergyTestStatistic_unconditionalEnergyMeasure Θ hm ξ hd hσh hσs hσw
    hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw

/-- Cumulative distribution function $F_T(x \mid \Theta)$ of the energy test statistic under any
occupancy configuration `Θ : OccupancyConfig M`: equals the all-idle CDF `condEnergyCDF N_s c x`
when `Θ = allIdleConfig M`, and `unconditionalEnergyCDFGrouped` on the active subset `activePUs Θ`
otherwise (agreeing with `unconditionalEnergyCDF` whenever active scales are distinct). -/
def occupancyEnergyCDF {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ) (b : Fin M → ℝ) (c : ℝ)
    (Θ : OccupancyConfig M) (x : ℝ) : ℝ :=
  if Θ = allIdleConfig M then
    condEnergyCDF N_s c x
  else
    unconditionalEnergyCDFGrouped N_s (activePUParam Θ m) (activePUParam Θ b) c x

/-- Unfolding lemma for `occupancyEnergyCDF`. -/
theorem occupancyEnergyCDF_def {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ) (b : Fin M → ℝ) (c : ℝ)
    (Θ : OccupancyConfig M) (x : ℝ) :
    occupancyEnergyCDF N_s m b c Θ x =
      if Θ = allIdleConfig M then
        condEnergyCDF N_s c x
      else
        unconditionalEnergyCDFGrouped N_s (activePUParam Θ m) (activePUParam Θ b) c x := by
  rfl

/-- Under the all-idle configuration $\Theta_0$, `occupancyEnergyCDF` reduces to
`condEnergyCDF N_s c x`. -/
@[simp]
theorem occupancyEnergyCDF_allIdleConfig {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ) (b : Fin M → ℝ)
    (c x : ℝ) :
    occupancyEnergyCDF N_s m b c (allIdleConfig M) x = condEnergyCDF N_s c x := by
  simp [occupancyEnergyCDF]

/-- For any non-idle occupancy configuration $\Theta \ne \Theta_0$, `occupancyEnergyCDF` is the
grouped unconditional energy CDF over the active primary users `activePUs Θ`. -/
theorem occupancyEnergyCDF_of_ne_allIdleConfig {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ)
    (b : Fin M → ℝ) (c : ℝ) {Θ : OccupancyConfig M} (hΘ : Θ ≠ allIdleConfig M) (x : ℝ) :
    occupancyEnergyCDF N_s m b c Θ x =
      unconditionalEnergyCDFGrouped N_s (activePUParam Θ m) (activePUParam Θ b) c x := by
  simp [occupancyEnergyCDF, hΘ]

/-- Under pairwise distinct positive scales `b`, `occupancyEnergyCDF` at any non-idle configuration
equals `unconditionalEnergyCDF`. -/
theorem occupancyEnergyCDF_of_ne_allIdleConfig_distinct {M : ℕ} (N_s : ℕ) (m : Fin M → ℕ)
    {b : Fin M → ℝ} (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j)) (c : ℝ)
    {Θ : OccupancyConfig M} (hΘ : Θ ≠ allIdleConfig M) (x : ℝ) :
    occupancyEnergyCDF N_s m b c Θ x =
      unconditionalEnergyCDF N_s (activePUParam Θ m) (activePUParam Θ b) c x := by
  rw [occupancyEnergyCDF_of_ne_allIdleConfig N_s m b c hΘ x,
    unconditionalEnergyCDFGrouped_eq_unconditionalEnergyCDF N_s (activePUParam Θ m)
      (activePUParam_pos Θ hb) (activePUParam_pairwise_ne Θ hdist)]

/-- Measure-theoretic identification of `occupancyEnergyCDF` without distinct-scale restrictions:
for `1 ≤ N_s`, `∀ i, 1 ≤ m i`, `∀ i, 0 < b i`, and `0 < c`, `ProbabilityTheory.cdf` of
`occupancyEnergyMeasure N_s m b c Θ` equals `occupancyEnergyCDF N_s m b c Θ x`. -/
theorem cdf_occupancyEnergyMeasure_eq_occupancyEnergyCDF {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin M → ℝ} (hb : ∀ i, 0 < b i)
    {c : ℝ} (hc : 0 < c) (Θ : OccupancyConfig M) (x : ℝ) :
    cdf (occupancyEnergyMeasure N_s m b c Θ) x = occupancyEnergyCDF N_s m b c Θ x := by
  rw [occupancyEnergyMeasure_def, occupancyEnergyCDF_def]
  split_ifs with hΘ
  · exact cdf_condEnergyMeasure_eq_condEnergyCDF hN hc x
  · exact cdf_unconditionalEnergyMeasure_eq_unconditionalEnergyCDFGrouped
      (activePUCount_pos_iff.mpr hΘ) hN (one_le_activePUParam Θ hm)
      (activePUParam_pos Θ hb) hc x

/-- Strict-tail probability `(Ioi γ)` of `occupancyEnergyMeasure` equals
`1 - occupancyEnergyCDF N_s m b c Θ γ` for every configuration `Θ : OccupancyConfig M` without
distinct-scale restrictions. -/
theorem occupancyEnergyMeasure_real_Ioi_eq_one_sub_occupancyEnergyCDF {M : ℕ} {N_s : ℕ}
    (hN : 1 ≤ N_s) {m : Fin M → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin M → ℝ} (hb : ∀ i, 0 < b i)
    {c : ℝ} (hc : 0 < c) (Θ : OccupancyConfig M) (γ : ℝ) :
    (occupancyEnergyMeasure N_s m b c Θ).real (Ioi γ) =
      1 - occupancyEnergyCDF N_s m b c Θ γ := by
  have : IsProbabilityMeasure (occupancyEnergyMeasure N_s m b c Θ) :=
    isProbabilityMeasure_occupancyEnergyMeasure N_s m hb c Θ
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_occupancyEnergyMeasure_eq_occupancyEnergyCDF hN hm hb hc Θ γ]

/-- **End-to-end strict-tail event probability under any occupancy configuration `Θ`**:
`P.real {ω | γ < receivedEnergyTestStatistic N_s Θ ...} =
1 - occupancyEnergyCDF N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) (noiseHalfVariance σ_w_sq) Θ γ`
without distinct-scale hypotheses. -/
theorem probReal_gt_receivedEnergyTestStatistic_eq_one_sub_occupancyEnergyCDF {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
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
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P) (γ : ℝ) :
    P.real {ω | γ < receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
        (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} =
      1 - occupancyEnergyCDF N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) Θ γ := by
  have hlaw := hasLaw_receivedEnergyTestStatistic_occupancyEnergyMeasure Θ hm ξ hd hσh hσs hσw
    hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw
  rw [hlaw.measureReal_eq (p := fun u : ℝ ↦ γ < u) measurableSet_Ioi]
  exact occupancyEnergyMeasure_real_Ioi_eq_one_sub_occupancyEnergyCDF hN hm
    (puChannelScale_pos hm ξ hd hσh hσs) (noiseHalfVariance_pos hσw) Θ γ

/-- For every $\Theta \in \Theta_1$ (`firstPUActiveConfigs M`), `occupancyEnergyCDF` is given by
`unconditionalEnergyCDFGrouped` on `activePUs Θ`. -/
theorem occupancyEnergyCDF_of_mem_firstPUActiveConfigs {M : ℕ} (N_s : ℕ)
    (m : Fin (M + 1) → ℕ) (b : Fin (M + 1) → ℝ) (c : ℝ)
    {Θ : OccupancyConfig (M + 1)} (hΘ : Θ ∈ firstPUActiveConfigs M) (x : ℝ) :
    occupancyEnergyCDF N_s m b c Θ x =
      unconditionalEnergyCDFGrouped N_s (activePUParam Θ m) (activePUParam Θ b) c x :=
  occupancyEnergyCDF_of_ne_allIdleConfig N_s m b c
    (activePUs_nonempty_iff.mp (activePUs_nonempty_of_mem_firstPUActiveConfigs hΘ)) x

/-- For every $\Theta \in \Theta_{0,1}$ (`interfererOnlyConfigs M`), `occupancyEnergyCDF` is given
by `unconditionalEnergyCDFGrouped` on `activePUs Θ`. -/
theorem occupancyEnergyCDF_of_mem_interfererOnlyConfigs {M : ℕ} (N_s : ℕ)
    (m : Fin (M + 1) → ℕ) (b : Fin (M + 1) → ℝ) (c : ℝ)
    {Θ : OccupancyConfig (M + 1)} (hΘ : Θ ∈ interfererOnlyConfigs M) (x : ℝ) :
    occupancyEnergyCDF N_s m b c Θ x =
      unconditionalEnergyCDFGrouped N_s (activePUParam Θ m) (activePUParam Θ b) c x :=
  occupancyEnergyCDF_of_ne_allIdleConfig N_s m b c
    (activePUs_nonempty_iff.mp (activePUs_nonempty_of_mem_interfererOnlyConfigs hΘ)) x

/-! ### Section 2: Multi-PU Detection and False-Alarm Probabilities (Eqs. (12) and (13)) -/

/-- Multi-PU detection probability (Eq. (12), `\label{Eq:Detection_Probability_M_PU}`):
$$P_{\mathbf{d}}(\gamma) = \sum_{\Theta \in \Theta_1} P_r(\Theta)
  \left(1 - F_T(\gamma \mid \tilde{\Theta})\right).$$ -/
def multiPUDetectionProb {M : ℕ} (N_s : ℕ) (m : Fin (M + 1) → ℕ)
    (b : Fin (M + 1) → ℝ) (c : ℝ) (Pr : OccupancyConfig (M + 1) → ℝ) (γ : ℝ) : ℝ :=
  ∑ Θ ∈ firstPUActiveConfigs M, Pr Θ * (1 - occupancyEnergyCDF N_s m b c Θ γ)

/-- Unfolding lemma for `multiPUDetectionProb`. -/
theorem multiPUDetectionProb_def {M : ℕ} (N_s : ℕ) (m : Fin (M + 1) → ℕ)
    (b : Fin (M + 1) → ℝ) (c : ℝ) (Pr : OccupancyConfig (M + 1) → ℝ) (γ : ℝ) :
    multiPUDetectionProb N_s m b c Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M, Pr Θ * (1 - occupancyEnergyCDF N_s m b c Θ γ) := by
  rfl

/-- Multi-PU false-alarm probability (Eq. (13), `\label{Eq:False_Alarm_Probability_M_PU}`):
$$P_{\mathbf{fa}}(\gamma) = \sum_{\Theta \in \Theta_{0,1}} P_r(\Theta)
  \left(1 - F_T(\gamma \mid \tilde{\Theta})\right) +
  P_r(\Theta_0) \sum_{n=0}^{N_s - 1} \frac{1}{n!} \left(\frac{N_s \gamma}{\sigma_w^2}\right)^n
  \exp\left(-\frac{N_s \gamma}{\sigma_w^2}\right).$$
Note that the all-idle term evaluates at the threshold argument $\gamma$ rather than the free
symbol `x` printed on line 262 of `arXiv:1803.09085v1`. -/
def multiPUFalseAlarmProb {M : ℕ} (N_s : ℕ) (m : Fin (M + 1) → ℕ)
    (b : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) (Pr : OccupancyConfig (M + 1) → ℝ) (γ : ℝ) : ℝ :=
  (∑ Θ ∈ interfererOnlyConfigs M,
    Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ γ)) +
    Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ

/-- Unfolding lemma for `multiPUFalseAlarmProb`. -/
theorem multiPUFalseAlarmProb_def {M : ℕ} (N_s : ℕ) (m : Fin (M + 1) → ℕ)
    (b : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) (Pr : OccupancyConfig (M + 1) → ℝ) (γ : ℝ) :
    multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ =
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ := by
  rfl

/-- By Lemma 1 and the partition
$\{\Theta \mid \Theta(0) = \text{false}\} = \Theta_{0,1} \cup \{\Theta_0\}$, the multi-PU
false-alarm probability Eq. (13) equals the total complementary CDF sum over all configurations in
which the first primary user is idle. -/
theorem multiPUFalseAlarmProb_eq_sum_idleFirst {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (m : Fin (M + 1) → ℕ) (b : Fin (M + 1) → ℝ) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    (Pr : OccupancyConfig (M + 1) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ =
      ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
        Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ γ) := by
  rw [← union_interfererOnlyConfigs_singleton_allIdleConfig M,
    Finset.sum_union (Finset.disjoint_singleton_right.mpr
      (allIdleConfig_notMem_interfererOnlyConfigs M)),
    Finset.sum_singleton, occupancyEnergyCDF_allIdleConfig,
    multiPUFalseAlarmProb_def,
    singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hγ]

/-- **General grouped-scale closed form for `multiPUDetectionProb`** (Eq. (12) + Theorem 1,
without distinctness hypotheses on `b`). -/
theorem multiPUDetectionProb_eq_groupedClosedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i)
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUDetectionProb N_s m b c Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
            (activePUParam Θ b) c γ) := by
  rw [multiPUDetectionProb_def]
  refine Finset.sum_congr rfl fun Θ hΘ ↦ ?_
  rw [occupancyEnergyCDF_of_mem_firstPUActiveConfigs N_s m b c hΘ γ,
    unconditionalEnergyCDFGrouped_eq_closedForm
      (one_le_activePUCount_of_mem_firstPUActiveConfigs hΘ) hN
      (one_le_activePUParam Θ hm) (activePUParam_pos Θ hb) hc hγ]

/-- **Physical grouped-scale closed form for `multiPUDetectionProb`** instantiated on
`puChannelScale m d ξ σ_h_sq σ_s_sq` without distinctness restrictions. -/
theorem multiPUDetectionProb_puChannelScale_eq_groupedClosedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ)
    (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUDetectionProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
            (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
            (noiseHalfVariance σ_w_sq) γ) :=
  multiPUDetectionProb_eq_groupedClosedForm hN hm (puChannelScale_pos hm ξ hd hσh hσs)
    (noiseHalfVariance_pos hσw) hγ Pr

/-- **General Nakagami-$m$ closed form for `multiPUDetectionProb` (Eq. (12) + Theorem 1)**:
for integer Nakagami shapes `∀ i, 1 ≤ m i` and pairwise distinct positive scales `b i`, every term
in the multi-PU detection probability Eq. (12) is given in closed form by
`unconditionalEnergyCDFClosedForm`. -/
theorem multiPUDetectionProb_eq_closedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ)
    (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUDetectionProb N_s m b c Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFClosedForm N_s (activePUParam Θ m) (activePUParam Θ b) c γ) :=
  by
  rw [multiPUDetectionProb_eq_groupedClosedForm hN hm hb hc hγ Pr]
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  rw [unconditionalEnergyCDFGroupedClosedForm_eq_closedForm N_s (activePUParam Θ m)
    (activePUParam_pos Θ hb) (activePUParam_pairwise_ne Θ hdist) c γ]

/-- **Physical-scale closed form for `multiPUDetectionProb` (Eq. (12) + Theorem 1)** instantiated on
`puChannelScale m d ξ σ_h_sq σ_s_sq` and `noiseHalfVariance σ_w_sq`. -/
theorem multiPUDetectionProb_puChannelScale_eq_closedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i)
    (hdist : Pairwise (fun i j ↦
      puChannelScale m d ξ σ_h_sq σ_s_sq i ≠ puChannelScale m d ξ σ_h_sq σ_s_sq j))
    {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUDetectionProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFClosedForm N_s (activePUParam Θ m)
            (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
            (noiseHalfVariance σ_w_sq) γ) :=
  multiPUDetectionProb_eq_closedForm hN hm (puChannelScale_pos hm ξ hd hσh hσs) hdist
    (noiseHalfVariance_pos hσw) hγ Pr

/-- **End-to-end event-probability characterization of `multiPUDetectionProb` (Eq. (12))** without
distinct-scale restrictions: `multiPUDetectionProb` equals the occupancy-weighted sum over
`Θ ∈ firstPUActiveConfigs M` of the strict-tail probabilities
`P.real {ω | γ < receivedEnergyTestStatistic N_s Θ ...}`. -/
theorem multiPUDetectionProb_eq_sum_probReal_gt_receivedEnergyTestStatistic {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) {h : Fin (M + 1) → Ω → ℂ}
    (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (Pr : OccupancyConfig (M + 1) → ℝ) (γ : ℝ) :
    multiPUDetectionProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M,
        Pr Θ * P.real {ω | γ < receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
          (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} := by
  rw [multiPUDetectionProb_def]
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  rw [probReal_gt_receivedEnergyTestStatistic_eq_one_sub_occupancyEnergyCDF hN Θ hm ξ hd hσh hσs
    hσw hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw γ]

/-- **General grouped-scale closed form for `multiPUFalseAlarmProb`** (Eq. (13) + Theorem 1,
without distinctness hypotheses on `b`). -/
theorem multiPUFalseAlarmProb_eq_groupedClosedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i)
    {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ =
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
            (activePUParam Θ b) (noiseHalfVariance σ_w_sq) γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ := by
  rw [multiPUFalseAlarmProb_def]
  congr 1
  refine Finset.sum_congr rfl fun Θ hΘ ↦ ?_
  rw [occupancyEnergyCDF_of_mem_interfererOnlyConfigs N_s m b
      (noiseHalfVariance σ_w_sq) hΘ γ,
    unconditionalEnergyCDFGrouped_eq_closedForm
      (one_le_activePUCount_of_mem_interfererOnlyConfigs hΘ) hN
      (one_le_activePUParam Θ hm) (activePUParam_pos Θ hb)
      (noiseHalfVariance_pos hσw) hγ]

/-- **Physical grouped-scale closed form for `multiPUFalseAlarmProb`** instantiated on
`puChannelScale m d ξ σ_h_sq σ_s_sq` without distinctness restrictions. -/
theorem multiPUFalseAlarmProb_puChannelScale_eq_groupedClosedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ)
    (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUFalseAlarmProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) σ_w_sq Pr γ =
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
            (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
            (noiseHalfVariance σ_w_sq) γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ :=
  multiPUFalseAlarmProb_eq_groupedClosedForm hN hm (puChannelScale_pos hm ξ hd hσh hσs) hσw hγ Pr

/-- **General Nakagami-$m$ closed form for `multiPUFalseAlarmProb` (Eq. (13) + Theorem 1)**:
for integer Nakagami shapes `∀ i, 1 ≤ m i` and pairwise distinct positive scales `b i`, every term
in the multi-PU false-alarm probability Eq. (13) is given in closed form by
`unconditionalEnergyCDFClosedForm` and `singlePUFalseAlarmProb`. -/
theorem multiPUFalseAlarmProb_eq_closedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i)
    (hdist : Pairwise (fun i j ↦ b i ≠ b j)) {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ)
    (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ =
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFClosedForm N_s (activePUParam Θ m) (activePUParam Θ b)
            (noiseHalfVariance σ_w_sq) γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ := by
  rw [multiPUFalseAlarmProb_eq_groupedClosedForm hN hm hb hσw hγ Pr]
  congr 1
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  rw [unconditionalEnergyCDFGroupedClosedForm_eq_closedForm N_s (activePUParam Θ m)
    (activePUParam_pos Θ hb) (activePUParam_pairwise_ne Θ hdist)
    (noiseHalfVariance σ_w_sq) γ]

/-- **Physical-scale closed form for `multiPUFalseAlarmProb` (Eq. (13) + Theorem 1)** instantiated
on `puChannelScale m d ξ σ_h_sq σ_s_sq`. -/
theorem multiPUFalseAlarmProb_puChannelScale_eq_closedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i)
    (hdist : Pairwise (fun i j ↦
      puChannelScale m d ξ σ_h_sq σ_s_sq i ≠ puChannelScale m d ξ σ_h_sq σ_s_sq j))
    {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUFalseAlarmProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) σ_w_sq Pr γ =
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ *
          (1 - unconditionalEnergyCDFClosedForm N_s (activePUParam Θ m)
            (activePUParam Θ (puChannelScale m d ξ σ_h_sq σ_s_sq))
            (noiseHalfVariance σ_w_sq) γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ :=
  multiPUFalseAlarmProb_eq_closedForm hN hm (puChannelScale_pos hm ξ hd hσh hσs) hdist hσw hγ Pr

/-- **End-to-end event-probability characterization of `multiPUFalseAlarmProb` (Eq. (13))** without
distinct-scale restrictions: `multiPUFalseAlarmProb` equals the occupancy-weighted sum over all
idle-home-PU configurations `Θ 0 = false` (`Θ_{0,1} ∪ {Θ_0}`) of the strict-tail probabilities
`P.real {ω | γ < receivedEnergyTestStatistic N_s Θ ...}`. -/
theorem multiPUFalseAlarmProb_eq_sum_probReal_gt_receivedEnergyTestStatistic {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) {h : Fin (M + 1) → Ω → ℂ}
    (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (Pr : OccupancyConfig (M + 1) → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    multiPUFalseAlarmProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) σ_w_sq Pr γ =
      ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
        Pr Θ * P.real {ω | γ < receivedEnergyTestStatistic N_s Θ d ξ (fun i ↦ h i ω)
          (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} := by
  rw [multiPUFalseAlarmProb_eq_sum_idleFirst hN m (puChannelScale m d ξ σ_h_sq σ_s_sq) hσw Pr hγ]
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  rw [probReal_gt_receivedEnergyTestStatistic_eq_one_sub_occupancyEnergyCDF hN Θ hm ξ hd hσh hσs
    hσw hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw γ]

/-- Under Rayleigh fading ($m_i = 1$) with pairwise distinct positive scales `b i`, every term in
the multi-PU detection probability Eq. (12) is given in closed form by
`rayleighEnergyCDFClosedForm`. -/
theorem multiPUDetectionProb_rayleigh_eq_closedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j))
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUDetectionProb N_s (fun _ ↦ 1) b c Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs M,
        Pr Θ * (1 - rayleighEnergyCDFClosedForm N_s (activePUParam Θ b) c γ) := by
  rw [multiPUDetectionProb_eq_closedForm hN (fun _ ↦ le_rfl) hb hdist hc hγ Pr]
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  rw [activePUParam_const, unconditionalEnergyCDFClosedForm_rayleigh]

/-- Under Rayleigh fading ($m_i = 1$) with pairwise distinct positive scales `b i`, every term in
the multi-PU false-alarm probability Eq. (13) is given in closed form by
`rayleighEnergyCDFClosedForm` and `singlePUFalseAlarmProb`. -/
theorem multiPUFalseAlarmProb_rayleigh_eq_closedForm {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i) (hdist : Pairwise (fun i j ↦ b i ≠ b j))
    {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) (Pr : OccupancyConfig (M + 1) → ℝ) :
    multiPUFalseAlarmProb N_s (fun _ ↦ 1) b σ_w_sq Pr γ =
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ * (1 - rayleighEnergyCDFClosedForm N_s (activePUParam Θ b)
          (noiseHalfVariance σ_w_sq) γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ := by
  rw [multiPUFalseAlarmProb_eq_closedForm hN (fun _ ↦ le_rfl) hb hdist hσw hγ Pr]
  congr 1
  refine Finset.sum_congr rfl fun Θ _ ↦ ?_
  rw [activePUParam_const, unconditionalEnergyCDFClosedForm_rayleigh]

private lemma singlePUFalseAlarmProb_strictAntiOn {N_s : ℕ} (hN : 1 ≤ N_s)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) :
    StrictAntiOn (singlePUFalseAlarmProb N_s σ_w_sq) (Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hx,
    singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hy,
    condEnergyCDF_eq_regularizedGamma, condEnergyCDF_eq_regularizedGamma,
    ← Real.regularizedUpperGamma_eq_one_sub (Nat.cast_pos.mpr hN),
    ← Real.regularizedUpperGamma_eq_one_sub (Nat.cast_pos.mpr hN),
    noiseHalfVariance_def]
  have h1 :
      (N_s : ℝ) * x / (2 * (σ_w_sq / 2)) = (N_s : ℝ) * x / σ_w_sq := by ring
  have h2 :
      (N_s : ℝ) * y / (2 * (σ_w_sq / 2)) = (N_s : ℝ) * y / σ_w_sq := by ring
  rw [h1, h2]
  have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  exact Real.strictAntiOn_regularizedUpperGamma hNpos
    (div_nonneg (mul_nonneg hNpos.le hx) hσw.le)
    (div_nonneg (mul_nonneg hNpos.le hy) hσw.le)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hNpos) hσw)

/-- **Formalization discrepancy witness for Eq. (13)**
(`\label{Eq:False_Alarm_Probability_M_PU}`, line 262):
whenever $P_r(\Theta_0) \ne 0$ and the free symbol `x ≥ 0` differs from the threshold `γ ≥ 0`,
`multiPUFalseAlarmProb` disagrees with the literal printed RHS of Eq. (13) in which the
all-idle tail sum evaluates at `x` instead of `γ`. -/
theorem multiPUFalseAlarmProb_ne_printed_eq13_of_ne {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (m : Fin (M + 1) → ℕ) (b : Fin (M + 1) → ℝ) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {Pr : OccupancyConfig (M + 1) → ℝ} (hPr0 : Pr (allIdleConfig (M + 1)) ≠ 0)
    {γ x : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hne : x ≠ γ) :
    multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ ≠
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ γ)) +
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq x := by
  rw [multiPUFalseAlarmProb_def]
  intro hEq
  have hmul :
      Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq γ =
        Pr (allIdleConfig (M + 1)) * singlePUFalseAlarmProb N_s σ_w_sq x :=
    add_left_cancel hEq
  have hfa : singlePUFalseAlarmProb N_s σ_w_sq γ = singlePUFalseAlarmProb N_s σ_w_sq x :=
    mul_left_cancel₀ hPr0 hmul
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (singlePUFalseAlarmProb_strictAntiOn hN hσw hx hγ hlt).ne hfa
  · exact (singlePUFalseAlarmProb_strictAntiOn hN hσw hγ hx hgt).ne hfa.symm

/-- Concrete counterexample to the printed Eq. (13) (`N_s = 1`, `σ_w_sq = 1`, `γ = 1`, `x = 0`,
all-idle occupancy): `multiPUFalseAlarmProb` equals `Real.exp (-1)` while the printed RHS with
`x = 0` evaluates to `1`. -/
theorem multiPUFalseAlarmProb_ne_printed_eq13_at_one :
    multiPUFalseAlarmProb (M := 0) 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 (fun _ ↦ 1) 1 ≠
      (∑ Θ ∈ interfererOnlyConfigs 0,
        (1 : ℝ) * (1 - occupancyEnergyCDF 1 (fun _ ↦ 1) (fun _ ↦ 1)
          (noiseHalfVariance 1) Θ 1)) +
        (1 : ℝ) *
          ∑ n ∈ Finset.range 1,
            ((n.factorial : ℝ)⁻¹) * ((1 : ℝ) * 0 / 1) ^ n *
              Real.exp (-((1 : ℝ) * 0 / 1)) := by
  simpa [singlePUFalseAlarmProb_def] using
    multiPUFalseAlarmProb_ne_printed_eq13_of_ne (M := 0) (N_s := 1) le_rfl
      (fun _ ↦ 1) (fun _ ↦ 1) zero_lt_one (Pr := fun _ ↦ 1) one_ne_zero
      zero_le_one le_rfl zero_ne_one

/-! ### Section 3: Joint Random-Occupancy Conditional Probabilities -/

private lemma joint_event_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ}
    (d ξ : Fin (M + 1) → ℝ)
    {h : Fin (M + 1) → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hs_meas : ∀ n i, AEMeasurable (s n i) P) (hw_meas : ∀ n, AEMeasurable (w n) P)
    {Θ_rv : Ω → OccupancyConfig (M + 1)} (hΘ_meas : AEMeasurable Θ_rv P)
    (hΘ_indep : IndepFun Θ_rv
      (fun ω ↦ (fun i ↦ h i ω,
        fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω)) P)
    (S : Finset (OccupancyConfig (M + 1))) (γ : ℝ) :
    P.real
        ({ω | γ < receivedEnergyTestStatistic N_s (Θ_rv ω) d ξ (fun i ↦ h i ω)
            (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} ∩
          Θ_rv ⁻¹' ↑S) =
      ∑ c ∈ S, P.real {ω | Θ_rv ω = c} *
        P.real {ω | γ < receivedEnergyTestStatistic N_s c d ξ (fun i ↦ h i ω)
          (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} := by
  let HSW : Ω → (Fin (M + 1) → ℂ) × (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ) :=
    fun ω ↦ (fun i ↦ h i ω,
      fun p ↦ Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω)
  let Φ (c : OccupancyConfig (M + 1)) :
      ((Fin (M + 1) → ℂ) × (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ)) → ℝ :=
    fun z ↦ receivedEnergyTestStatistic N_s c d ξ z.1
      (fun n i ↦ z.2 (n, .inl i) ()) (fun n ↦ z.2 (n, .inr ()) ())
  have hΦ_meas (c : OccupancyConfig (M + 1)) : Measurable (Φ c) := by
    dsimp only [Φ]
    simp_rw [receivedEnergyTestStatistic_def, energyTestStatistic_def, receivedSignalSample_def]
    fun_prop
  have hHSW_meas : AEMeasurable HSW P :=
    (AEMeasurable.of_eval hh_meas).prodMk (AEMeasurable.of_eval fun p ↦ by
      rcases p with ⟨n, i | ⟨⟩⟩
      · exact hs_meas n i
      · exact hw_meas n)
  have hunion :
      ({ω | γ < receivedEnergyTestStatistic N_s (Θ_rv ω) d ξ (fun i ↦ h i ω)
          (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())} ∩
        Θ_rv ⁻¹' ↑S) =
        ⋃ c ∈ S, ({ω | Θ_rv ω = c} ∩
          {ω | γ < receivedEnergyTestStatistic N_s c d ξ (fun i ↦ h i ω)
            (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe,
      Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hT, hS⟩ ↦ ⟨Θ_rv ω, hS, rfl, hT⟩, ?_⟩
    rintro ⟨c, hcS, rfl, hT⟩
    exact ⟨hT, hcS⟩
  have hdisj :
      Set.Pairwise (↑S : Set (OccupancyConfig (M + 1)))
        (Function.onFun (AEDisjoint P) fun c ↦ {ω | Θ_rv ω = c} ∩
          {ω | γ < receivedEnergyTestStatistic N_s c d ξ (fun i ↦ h i ω)
            (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())}) := by
    intro c₁ _ c₂ _ hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hnull (c : OccupancyConfig (M + 1)) (_ : c ∈ S) :
      NullMeasurableSet
        ({ω | Θ_rv ω = c} ∩
          {ω | γ < receivedEnergyTestStatistic N_s c d ξ (fun i ↦ h i ω)
            (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())}) P := by
    have h1 : NullMeasurableSet (Θ_rv ⁻¹' {c}) P :=
      hΘ_meas.nullMeasurable (measurableSet_singleton c)
    have h2 : NullMeasurableSet (HSW ⁻¹' ((Φ c) ⁻¹' Ioi γ)) P :=
      hHSW_meas.nullMeasurable (hΦ_meas c measurableSet_Ioi)
    exact h1.inter h2
  rw [hunion, measureReal_biUnion_finset₀ hdisj hnull]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hinter :
      P (Θ_rv ⁻¹' {c} ∩ HSW ⁻¹' ((Φ c) ⁻¹' Ioi γ)) =
        P (Θ_rv ⁻¹' {c}) * P (HSW ⁻¹' ((Φ c) ⁻¹' Ioi γ)) :=
    hΘ_indep.measure_inter_preimage_eq_mul {c} ((Φ c) ⁻¹' Ioi γ)
      (measurableSet_singleton c) (hΦ_meas c measurableSet_Ioi)
  change P.real (Θ_rv ⁻¹' {c} ∩ HSW ⁻¹' ((Φ c) ⁻¹' Ioi γ)) =
    P.real (Θ_rv ⁻¹' {c}) * P.real (HSW ⁻¹' ((Φ c) ⁻¹' Ioi γ))
  simp only [Measure.real, hinter, ENNReal.toReal_mul]

/-- **End-to-end joint-space conditional detection probability (Eq. (12))**:
when random occupancy `Θ_rv : Ω → OccupancyConfig (M + 1)` is independent of `(h, s, w)` and
`P.real {ω | Θ_rv ω 0 = true} > 0`, the conditional probability
`P.real ({ω | γ < T_rv ω} ∩ {ω | Θ_rv ω 0 = true}) / P.real {ω | Θ_rv ω 0 = true}` equals
`multiPUDetectionProb` with weights `Pr c = P.real {ω | Θ_rv ω = c} / P.real {ω | Θ_rv ω 0 = true}`
(matching `multiPUDetectionProb_puChannelScale_eq_groupedClosedForm` unconditionally). -/
theorem condProbReal_gt_receivedEnergyTestStatistic_detection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {h : Fin (M + 1) → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {Θ_rv : Ω → OccupancyConfig (M + 1)} (hΘ_meas : AEMeasurable Θ_rv P)
    (hΘ_indep : IndepFun Θ_rv
      (fun ω ↦ (fun i ↦ h i ω,
        fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω)) P)
    (γ : ℝ) :
    let T_rv := fun ω ↦ receivedEnergyTestStatistic N_s (Θ_rv ω) d ξ (fun i ↦ h i ω)
      (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())
    let Pr_cond := fun c ↦ P.real {ω | Θ_rv ω = c} / P.real {ω | Θ_rv ω 0 = true}
    P.real ({ω | γ < T_rv ω} ∩ {ω | Θ_rv ω 0 = true}) / P.real {ω | Θ_rv ω 0 = true} =
      multiPUDetectionProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) Pr_cond γ := by
  intro T_rv Pr_cond
  have hpre : {ω | Θ_rv ω 0 = true} = Θ_rv ⁻¹' ↑(firstPUActiveConfigs M) := by
    ext ω
    simp [mem_firstPUActiveConfigs]
  rw [hpre, joint_event_decomposition d ξ hh_meas (fun n i ↦ (hs_law n i).aemeasurable)
      (fun n ↦ (hw_law n).aemeasurable) hΘ_meas hΘ_indep (firstPUActiveConfigs M) γ,
    ← hpre, Finset.sum_div,
    multiPUDetectionProb_eq_sum_probReal_gt_receivedEnergyTestStatistic hN hm ξ hd hσh hσs hσw
      hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw Pr_cond γ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [Pr_cond]
  ring

/-- **End-to-end joint-space conditional false-alarm probability (Eq. (13))**:
when random occupancy `Θ_rv : Ω → OccupancyConfig (M + 1)` is independent of `(h, s, w)`, the
conditional probability
`P.real ({ω | γ < T_rv ω} ∩ {ω | Θ_rv ω 0 = false}) / P.real {ω | Θ_rv ω 0 = false}` equals
`multiPUFalseAlarmProb` with weights
`Pr c = P.real {ω | Θ_rv ω = c} / P.real {ω | Θ_rv ω 0 = false}`. -/
theorem condProbReal_gt_receivedEnergyTestStatistic_falseAlarm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {h : Fin (M + 1) → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {Θ_rv : Ω → OccupancyConfig (M + 1)} (hΘ_meas : AEMeasurable Θ_rv P)
    (hΘ_indep : IndepFun Θ_rv
      (fun ω ↦ (fun i ↦ h i ω,
        fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω)) P)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let T_rv := fun ω ↦ receivedEnergyTestStatistic N_s (Θ_rv ω) d ξ (fun i ↦ h i ω)
      (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())
    let Pr_cond := fun c ↦ P.real {ω | Θ_rv ω = c} / P.real {ω | Θ_rv ω 0 = false}
    P.real ({ω | γ < T_rv ω} ∩ {ω | Θ_rv ω 0 = false}) / P.real {ω | Θ_rv ω 0 = false} =
      multiPUFalseAlarmProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) σ_w_sq Pr_cond γ := by
  intro T_rv Pr_cond
  let S₀ : Finset (OccupancyConfig (M + 1)) :=
    Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false)
  have hpre : {ω | Θ_rv ω 0 = false} = Θ_rv ⁻¹' ↑S₀ := by
    ext ω
    simp [S₀]
  rw [hpre, joint_event_decomposition d ξ hh_meas (fun n i ↦ (hs_law n i).aemeasurable)
      (fun n ↦ (hw_law n).aemeasurable) hΘ_meas hΘ_indep S₀ γ,
    ← hpre, Finset.sum_div,
    multiPUFalseAlarmProb_eq_sum_probReal_gt_receivedEnergyTestStatistic hN hm ξ hd hσh hσs hσw
      hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw Pr_cond hγ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [Pr_cond]
  ring

/-- Joint conditional detection probability specialized to `jointOccupancyProb M q p` (`0 < q ≤ 1`),
recovering `bernoulliInterfererProb M p` directly inside `multiPUDetectionProb`. -/
theorem condProbReal_gt_receivedEnergyTestStatistic_detection_bernoulli {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {h : Fin (M + 1) → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {Θ_rv : Ω → OccupancyConfig (M + 1)} (hΘ_meas : AEMeasurable Θ_rv P)
    (hΘ_indep : IndepFun Θ_rv
      (fun ω ↦ (fun i ↦ h i ω,
        fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω)) P)
    {q p : ℝ} (hq : q ≠ 0) (hPr : ∀ c, P.real {ω | Θ_rv ω = c} = jointOccupancyProb M q p c)
    (γ : ℝ) :
    let T_rv := fun ω ↦ receivedEnergyTestStatistic N_s (Θ_rv ω) d ξ (fun i ↦ h i ω)
      (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())
    P.real ({ω | γ < T_rv ω} ∩ {ω | Θ_rv ω 0 = true}) / P.real {ω | Θ_rv ω 0 = true} =
      multiPUDetectionProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq)
        (noiseHalfVariance σ_w_sq) (bernoulliInterfererProb M p) γ := by
  intro T_rv
  have h1 : P.real {ω | Θ_rv ω 0 = true} = q := by
    have hunion :
        {ω | Θ_rv ω 0 = true} = ⋃ c ∈ firstPUActiveConfigs M, Θ_rv ⁻¹' {c} := by
      ext ω
      simp [mem_firstPUActiveConfigs]
    have hdisj :
        Set.Pairwise (↑(firstPUActiveConfigs M) : Set (OccupancyConfig (M + 1)))
          (Function.onFun (AEDisjoint P) fun c ↦ Θ_rv ⁻¹' {c}) := by
      intro c₁ _ c₂ _ hne
      refine Disjoint.aedisjoint ?_
      exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    rw [hunion, measureReal_biUnion_finset₀ hdisj
      fun c _ ↦ hΘ_meas.nullMeasurable (measurableSet_singleton c)]
    have hPr' : ∀ c, P.real (Θ_rv ⁻¹' {c}) = jointOccupancyProb M q p c := hPr
    simp_rw [hPr']
    exact sum_firstPUActiveConfigs_jointOccupancyProb M q p
  rw [condProbReal_gt_receivedEnergyTestStatistic_detection hN hm ξ hd hσh hσs hσw hh_meas
    hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw hΘ_meas hΘ_indep γ,
    multiPUDetectionProb_def, multiPUDetectionProb_def]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [hPr c, h1,
    jointOccupancyProb_div_eq_bernoulliInterfererProb_of_true
      M hq p (mem_firstPUActiveConfigs.mp hc)]

/-- Joint conditional false-alarm probability specialized to `jointOccupancyProb M q p` (`q ≠ 1`),
recovering `bernoulliInterfererProb M p` directly inside `multiPUFalseAlarmProb`. -/
theorem condProbReal_gt_receivedEnergyTestStatistic_falseAlarm_bernoulli {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq)
    {h : Fin (M + 1) → Ω → ℂ} (hh_meas : ∀ i, AEMeasurable (h i) P)
    (hh_indep : iIndepFun (fun i ω ↦ ‖h i ω‖) P)
    (hh_law : ∀ i, HasLaw (fun ω ↦ ‖h i ω‖)
      (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P)
    {s : Fin N_s → Fin (M + 1) → Ω → Unit → ℂ} {w : Fin N_s → Ω → Unit → ℂ}
    (hsw_indep : iIndepFun
      (fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    (hs_law : ∀ n i, HasLaw (s n i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : ∀ n, HasLaw (w n)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P)
    (h_indep_sw : IndepFun (fun ω i ↦ h i ω)
      (fun ω (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω) P)
    {Θ_rv : Ω → OccupancyConfig (M + 1)} (hΘ_meas : AEMeasurable Θ_rv P)
    (hΘ_indep : IndepFun Θ_rv
      (fun ω ↦ (fun i ↦ h i ω,
        fun (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (s p.1) (fun _ : Unit ↦ w p.1) p.2 ω)) P)
    {q p : ℝ} (hq : 1 - q ≠ 0) (hPr : ∀ c, P.real {ω | Θ_rv ω = c} = jointOccupancyProb M q p c)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let T_rv := fun ω ↦ receivedEnergyTestStatistic N_s (Θ_rv ω) d ξ (fun i ↦ h i ω)
      (fun n i ↦ s n i ω ()) (fun n ↦ w n ω ())
    P.real ({ω | γ < T_rv ω} ∩ {ω | Θ_rv ω 0 = false}) / P.real {ω | Θ_rv ω 0 = false} =
      multiPUFalseAlarmProb N_s m (puChannelScale m d ξ σ_h_sq σ_s_sq) σ_w_sq
        (bernoulliInterfererProb M p) γ := by
  intro T_rv
  let S₀ : Finset (OccupancyConfig (M + 1)) :=
    Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false)
  have h0 : P.real {ω | Θ_rv ω 0 = false} = 1 - q := by
    have hunion : {ω | Θ_rv ω 0 = false} = ⋃ c ∈ S₀, Θ_rv ⁻¹' {c} := by
      ext ω
      simp [S₀]
    have hdisj :
        Set.Pairwise (↑S₀ : Set (OccupancyConfig (M + 1)))
          (Function.onFun (AEDisjoint P) fun c ↦ Θ_rv ⁻¹' {c}) := by
      intro c₁ _ c₂ _ hne
      refine Disjoint.aedisjoint ?_
      exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    rw [hunion, measureReal_biUnion_finset₀ hdisj
      fun c _ ↦ hΘ_meas.nullMeasurable (measurableSet_singleton c)]
    have hPr' : ∀ c, P.real (Θ_rv ⁻¹' {c}) = jointOccupancyProb M q p c := hPr
    simp_rw [hPr']
    exact sum_idleFirst_jointOccupancyProb M q p
  rw [condProbReal_gt_receivedEnergyTestStatistic_falseAlarm hN hm ξ hd hσh hσs hσw hh_meas
    hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw hΘ_meas hΘ_indep hγ,
    multiPUFalseAlarmProb_def, multiPUFalseAlarmProb_def]
  congr 1
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hPr c, h0, jointOccupancyProb_div_eq_bernoulliInterfererProb_of_false M hq p
      (mem_interfererOnlyConfigs.mp hc).1]
  · rw [hPr _, h0,
      jointOccupancyProb_div_eq_bernoulliInterfererProb_of_false M hq p (allIdleConfig_apply _ 0)]

/-! ### Section 4: Section IV Reduction to Single-PU Scenario ($p = 0$) and Benchmarks -/

private lemma unconditionalEnergyCDF_congr_fin {L₁ L₂ : ℕ} (hL : L₁ = L₂) (N_s : ℕ)
    (a₁ : Fin L₁ → ℕ) (a₂ : Fin L₂ → ℕ) (b₁ : Fin L₁ → ℝ) (b₂ : Fin L₂ → ℝ)
    (ha : ∀ i, a₁ i = a₂ (i.cast hL)) (hb : ∀ i, b₁ i = b₂ (i.cast hL)) (c x : ℝ) :
    unconditionalEnergyCDF N_s a₁ b₁ c x = unconditionalEnergyCDF N_s a₂ b₂ c x := by
  subst hL
  have ha_eq : a₁ = a₂ := funext ha
  have hb_eq : b₁ = b₂ := funext hb
  rw [ha_eq, hb_eq]

/-- Under `onlyFirstPUActiveConfig M` with first-PU parameters
`b 0 = activePUScale (m 0) d₀ ξ₀ σ_h_sq₀ σ_s_sq₀`, `occupancyEnergyCDF` coincides with the
single-PU closed-form CDF Eq. (15). -/
theorem occupancyEnergyCDF_onlyFirstPUActiveConfig_eq_singlePU {M : ℕ} {N_s : ℕ} (hN : 1 ≤ N_s)
    (m : Fin (M + 1) → ℕ) (hm0 : 1 ≤ m 0) (b : Fin (M + 1) → ℝ)
    {d₀ : ℝ} (ξ₀ : ℝ) {σ_h_sq₀ σ_s_sq₀ σ_w_sq γ : ℝ}
    (hb0 : b 0 = activePUScale (m 0 : ℝ) d₀ ξ₀ σ_h_sq₀ σ_s_sq₀)
    (hd : 0 < d₀) (hσh : 0 < σ_h_sq₀) (hσs : 0 < σ_s_sq₀) (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) (onlyFirstPUActiveConfig M) γ =
      singlePUEnergyCDFClosedForm N_s (m 0) d₀ ξ₀ σ_h_sq₀ σ_s_sq₀ σ_w_sq γ := by
  have hb_act : ∀ i : Fin (activePUCount (onlyFirstPUActiveConfig M)),
      0 < activePUParam (onlyFirstPUActiveConfig M) b i := by
    intro i
    rw [activePUParam_onlyFirstPUActiveConfig, hb0]
    exact activePUScale_pos ξ₀ (Nat.cast_pos.mpr hm0) hd hσh hσs
  have hdist_act : Pairwise (fun i j : Fin (activePUCount (onlyFirstPUActiveConfig M)) ↦
      activePUParam (onlyFirstPUActiveConfig M) b i ≠
        activePUParam (onlyFirstPUActiveConfig M) b j) := by
    intro i j hij
    exfalso
    apply hij
    have hi : i.1 < 1 := Nat.lt_of_lt_of_eq i.isLt (activePUCount_onlyFirstPUActiveConfig M)
    have hj : j.1 < 1 := Nat.lt_of_lt_of_eq j.isLt (activePUCount_onlyFirstPUActiveConfig M)
    exact Fin.ext (by omega)
  rw [occupancyEnergyCDF_of_mem_firstPUActiveConfigs N_s m b (noiseHalfVariance σ_w_sq)
      (onlyFirstPUActiveConfig_mem_firstPUActiveConfigs M) γ,
    unconditionalEnergyCDFGrouped_eq_unconditionalEnergyCDF N_s
      (activePUParam (onlyFirstPUActiveConfig M) m) hb_act hdist_act]
  have hcast :=
    unconditionalEnergyCDF_congr_fin (activePUCount_onlyFirstPUActiveConfig M) N_s
      (activePUParam (onlyFirstPUActiveConfig M) m) (fun _ : Fin 1 ↦ m 0)
      (activePUParam (onlyFirstPUActiveConfig M) b)
      (fun _ : Fin 1 ↦ activePUScale (m 0 : ℝ) d₀ ξ₀ σ_h_sq₀ σ_s_sq₀)
      (fun i ↦ activePUParam_onlyFirstPUActiveConfig m i)
      (fun i ↦ (activePUParam_onlyFirstPUActiveConfig b i).trans hb0)
      (noiseHalfVariance σ_w_sq) γ
  rw [hcast, unconditionalEnergyCDF_single_eq_closedForm hN hm0 ξ₀ hd hσh hσs hσw hγ]

/-- Section IV benchmark reduction ($p = 0$, line 358): when the interfering primary users have
zero activity probability ($P_r([1, 0, \dots, 0]) = 1$ and $P_r(\Theta) = 0$ for all other
$\Theta \in \Theta_1$), the multi-PU detection probability Eq. (12) reduces identically to the
single-PU detection probability Eq. (16). -/
theorem multiPUDetectionProb_zero_interferer_eq_singlePUDetectionProb {M : ℕ} {N_s : ℕ}
    (hN : 1 ≤ N_s) (m : Fin (M + 1) → ℕ) (hm0 : 1 ≤ m 0) (b : Fin (M + 1) → ℝ)
    {d₀ : ℝ} (ξ₀ : ℝ) {σ_h_sq₀ σ_s_sq₀ σ_w_sq γ : ℝ}
    (hb0 : b 0 = activePUScale (m 0 : ℝ) d₀ ξ₀ σ_h_sq₀ σ_s_sq₀)
    (hd : 0 < d₀) (hσh : 0 < σ_h_sq₀) (hσs : 0 < σ_s_sq₀) (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ)
    {Pr : OccupancyConfig (M + 1) → ℝ}
    (hPr1 : Pr (onlyFirstPUActiveConfig M) = 1)
    (hPr0 : ∀ Θ ∈ firstPUActiveConfigs M, Θ ≠ onlyFirstPUActiveConfig M → Pr Θ = 0) :
    multiPUDetectionProb N_s m b (noiseHalfVariance σ_w_sq) Pr γ =
      singlePUDetectionProb N_s (m 0) d₀ ξ₀ σ_h_sq₀ σ_s_sq₀ σ_w_sq γ := by
  rw [multiPUDetectionProb_def,
    Finset.sum_eq_single (onlyFirstPUActiveConfig M)
      (fun Θ hΘ hne ↦ by rw [hPr0 Θ hΘ hne, zero_mul])
      (fun hnotMem ↦ (hnotMem (onlyFirstPUActiveConfig_mem_firstPUActiveConfigs M)).elim),
    hPr1, one_mul,
    occupancyEnergyCDF_onlyFirstPUActiveConfig_eq_singlePU hN m hm0 b ξ₀ hb0 hd hσh hσs hσw hγ,
    singlePUDetectionProb_eq_one_sub_singlePUEnergyCDFClosedForm]

/-- Section IV benchmark reduction ($p = 0$, line 358): when the interfering primary users have
zero activity probability ($P_r(\Theta) = 0$ for all $\Theta \in \Theta_{0,1}$ and
$P_r(\Theta_0) = 1$), the multi-PU false-alarm probability Eq. (13) reduces identically to the
single-PU false-alarm probability Eq. (17). -/
theorem multiPUFalseAlarmProb_zero_interferer_eq_singlePUFalseAlarmProb {M : ℕ} (N_s : ℕ)
    (m : Fin (M + 1) → ℕ) (b : Fin (M + 1) → ℝ) (σ_w_sq γ : ℝ)
    {Pr : OccupancyConfig (M + 1) → ℝ}
    (hPr_idle : Pr (allIdleConfig (M + 1)) = 1)
    (hPr_int : ∀ Θ ∈ interfererOnlyConfigs M, Pr Θ = 0) :
    multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ =
      singlePUFalseAlarmProb N_s σ_w_sq γ := by
  rw [multiPUFalseAlarmProb_def, hPr_idle, one_mul]
  have hzero :
      (∑ Θ ∈ interfererOnlyConfigs M,
        Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ γ)) = 0 := by
    refine Finset.sum_eq_zero fun Θ hΘ ↦ ?_
    rw [hPr_int Θ hΘ, zero_mul]
  rw [hzero, zero_add]

/-- Concrete Section IV 6-PU Rayleigh sensing scenario ($N_s = 5$, $M + 1 = 6$, $m_i = 1$,
$\sigma_w^2 = 1$, distinct positive scales $b_i > 0$): joint non-vacuity verification that the
32 first-PU-active configurations and 31 interferer-only configurations satisfy all hypotheses of
Theorem 1, Special Case 1, and Eqs. (12)–(13) simultaneously. -/
theorem sectionIV_sixPU_rayleigh_benchmark (Pr : OccupancyConfig 6 → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    let b : Fin 6 → ℝ := fun i ↦ ((i.1 : ℝ) + 1)⁻¹
    (firstPUActiveConfigs 5).card = 32 ∧
      (interfererOnlyConfigs 5).card = 31 ∧
      0 < singlePUFalseAlarmProb 5 1 γ ∧
      singlePUFalseAlarmProb 5 1 γ ≤ 1 ∧
      multiPUDetectionProb 5 (fun _ ↦ 1) b (noiseHalfVariance 1) Pr γ =
        ∑ Θ ∈ firstPUActiveConfigs 5,
          Pr Θ * (1 - rayleighEnergyCDFClosedForm 5 (activePUParam Θ b)
            (noiseHalfVariance 1) γ) := by
  intro b
  have hb : ∀ i : Fin 6, 0 < b i := fun i ↦ inv_pos.mpr (by positivity)
  have hdist : Pairwise (fun i j : Fin 6 ↦ b i ≠ b j) := by
    intro i j hij hEq
    have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := inv_injective hEq
    have h2 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact hij (Fin.ext (Nat.cast_injective h2))
  refine ⟨by simp, by simp,
    singlePUFalseAlarmProb_pos (by decide) zero_lt_one hγ,
    singlePUFalseAlarmProb_le_one (by decide) zero_lt_one hγ,
    multiPUDetectionProb_rayleigh_eq_closedForm (by decide) hb hdist
      (noiseHalfVariance_pos zero_lt_one) hγ Pr⟩

/-- Concrete non-Rayleigh 3-PU Nakagami-$m$ sensing benchmark ($N_s = 5$, $M + 1 = 3$,
$m = [2, 3, 1]$, $\sigma_w^2 = 1$, distinct positive scales $b_i > 0$): joint non-vacuity
verification of `multiPUDetectionProb_eq_closedForm` and `multiPUFalseAlarmProb_eq_closedForm`
with heterogeneous higher-order integer Nakagami shape factors $m_i > 1$. -/
theorem sectionIII_threePU_nakagami_benchmark (Pr : OccupancyConfig 3 → ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    let m : Fin 3 → ℕ := ![2, 3, 1]
    let b : Fin 3 → ℝ := fun i ↦ ((i.1 : ℝ) + 1)⁻¹
    multiPUDetectionProb 5 m b (noiseHalfVariance 1) Pr γ =
      ∑ Θ ∈ firstPUActiveConfigs 2,
        Pr Θ *
          (1 - unconditionalEnergyCDFClosedForm 5 (activePUParam Θ m) (activePUParam Θ b)
            (noiseHalfVariance 1) γ) := by
  intro m b
  have hm : ∀ i : Fin 3, 1 ≤ m i := by
    intro i
    fin_cases i <;> decide
  have hb : ∀ i : Fin 3, 0 < b i := fun i ↦ inv_pos.mpr (by positivity)
  have hdist : Pairwise (fun i j : Fin 3 ↦ b i ≠ b j) := by
    intro i j hij hEq
    have h1 : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := inv_injective hEq
    have h2 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
    exact hij (Fin.ext (Nat.cast_injective h2))
  exact multiPUDetectionProb_eq_closedForm (by decide) hm hb hdist
    (noiseHalfVariance_pos zero_lt_one) hγ Pr

end Papers.arxiv_1803_09085

end
