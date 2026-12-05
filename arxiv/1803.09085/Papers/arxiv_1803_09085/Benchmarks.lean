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

public import Papers.arxiv_1803_09085.DetectionProbabilities

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Nakagami.Moments
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Stochastic Realizations, Section IV Numerical Benchmarks, and Monotonicity

This module completes the end-to-end probabilistic verification and Section IV benchmark
validation for `arXiv:1803.09085v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Proper complex Gaussian and Nakagami-$m$ moment bridges**:
  derives the zero-mean circular-symmetric second-moment identities for
  `receivedSignalSample` directly from `TauCeti.Probability.properComplexGaussianMeasure`
  (`second_moments_receivedSignalSample_of_properComplexGaussian`), connects proper complex
  Gaussian channel gains to Rayleigh fading (`nakagamiMeasure 1 σ_sq`) via
  `hasLaw_norm_nakagamiMeasure_one_of_properComplexGaussian`, and extracts exact second moments
  `∫ ω, ‖h ω‖ ^ 2 ∂P = σ_h_sq` from `nakagamiMeasure`
  (`integral_norm_sq_eq_sigma_of_hasLaw_nakagami`).
* **Universal joint product probability space (`SensingOmega`, `sensingMeasure`)**:
  constructs an explicit joint probability space supporting random occupancy `sensingTheta`
  (`jointOccupancyProb M q p`), independent zero-mean complex Nakagami-$m$ fading channels
  `sensingChannel` (`∫ h_i = 0`, `∫ ‖h_i‖^2 = σ_{h_i}^2`,
  `‖h_i‖ ~ nakagamiMeasure (m i) (σ_{h_i}^2)`),
  and independent proper complex Gaussian signals `sensingSignal` and noise `sensingNoise`.
* **Joint non-vacuity and Section IV Fig. 2 6-PU Rayleigh benchmark**:
  jointly inhabits all hypotheses of Theorem 1, Eqs. (12)–(13), and Bernoulli interferer
  conditioning for both a heterogeneous 3-PU Nakagami-$m$ configuration (`m = ![2, 3, 1]`) and
  the exact Section IV Fig. 2 6-PU Rayleigh scenario (`N_s = 5`, `m_i = 1`, `σ_{h_i}^2 = σ_w^2 = 1`,
  `SNR = 0 dB`, `INR = [0, -1, -2, -3, -5] dB` with tied scales `b 0 = b 1 = 1 / 2`) including
  the $p = 0$ single-PU benchmark reduction.
* **Section IV analytical monotonicity**:
  proves strict monotonicity of `singlePUDetectionProb` in signal power $\Omega$ (equivalently SNR
  at fixed $N_s, m, \sigma_w^2, \gamma > 0$), strict antitonicity of `multiPUFalseAlarmProb` in the
  detector threshold $\gamma \ge 0$, and strict false-alarm inflation
  `singlePUFalseAlarmProb < multiPUFalseAlarmProb` whenever at least one interfering primary user
  is active with positive probability.

## Source correspondence

* `Spectrum_Sensing_Nakagami_m_multiple_PUs.tex`
  (`arXiv:1803.09085v1`):
  - Section II signal model assumptions (lines 132–134):
    `second_moments_receivedSignalSample_of_properComplexGaussian`,
    `hasLaw_norm_nakagamiMeasure_one_of_properComplexGaussian`,
    `integral_norm_sq_eq_sigma_of_hasLaw_nakagami`,
    `sensingMeasure`, `sensingChannel_properties`, `sensingSignalNoise_properties`.
  - Section IV Fig. 1 (`\label{fig:ROC_1PU}`, lines 348–351):
    `singlePUDetectionProb_lt_strictMono_power`.
  - Section IV Fig. 2 & Fig. 3 (`\label{fig:ROC_6PU}`, `\label{fig:ROC_NPU}`, lines 354–376):
    `sectionIV_fig2_sixPU_rayleigh_joint_benchmark`,
    `multiPUFalseAlarmProb_strictAntiOn`,
    `singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb`,
    `singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb_bernoulli`.
-/

public section

noncomputable section

namespace Papers.arxiv_1803_09085

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### Section 1: Proper Complex Gaussian and Nakagami-$m$ Moment Bridges -/

private lemma diag_unit_posSemidef {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) :
    (Matrix.diagonal fun _ : Unit ↦ (σ_sq : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun _ ↦ ?_
  rw [Pi.zero_apply, RCLike.nonneg_iff]
  exact ⟨hσ, rfl⟩

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable,
    measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  change (μ.prod ν).map id = μ.prod ν
  rw [Measure.map_id]

/-- If a complex channel `h : Ω → Unit → ℂ` has proper complex Gaussian law with variance
`σ_h_sq > 0`, then its envelope `ω ↦ ‖h ω ()‖` follows the Rayleigh (`m = 1`) Nakagami
distribution `TauCeti.Probability.nakagamiMeasure 1 σ_h_sq`. -/
theorem hasLaw_norm_nakagamiMeasure_one_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ_h_sq : ℝ} (hσ : 0 < σ_h_sq) {h : Ω → Unit → ℂ}
    (hh : HasLaw h
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_h_sq : ℂ))) P) :
    HasLaw (fun ω ↦ ‖h ω ()‖) (TauCeti.Probability.nakagamiMeasure 1 σ_h_sq) P := by
  have hnorm := hh.norm_sub_eval_properComplexGaussianMeasure (diag_unit_posSemidef hσ.le) ()
    (by simp [hσ])
  have hlaw_eq :
      TauCeti.Probability.chiMeasure 2 √(((Matrix.diagonal fun _ : Unit ↦ (σ_h_sq : ℂ)) () ()).re /
          2) =
        TauCeti.Probability.nakagamiMeasure 1 σ_h_sq := by
    rw [TauCeti.Probability.nakagamiMeasure_eq_chiMeasure]
    simp
  rw [hlaw_eq] at hnorm
  exact hnorm.congr (Filter.Eventually.of_forall fun ω ↦ by simp)

/-- Every coordinate evaluation `ω ↦ Z ω ()` of a proper complex Gaussian random variable is
square-integrable (`MemLp · 2`). -/
theorem memLp_eval_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ_sq : ℝ} {Z : Ω → Unit → ℂ}
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_sq : ℂ))) P) :
    MemLp (fun ω ↦ Z ω ()) 2 P := by
  have hbase :
      MemLp (fun z : Unit → ℂ ↦ z ()) 2
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal fun _ : Unit ↦ (σ_sq : ℂ))) :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure _ _ () 2
      (by simp : (2 : ℝ≥0∞) ≠ ∞)
  rw [← hZ.map_eq] at hbase
  exact (memLp_map_measure_iff (measurable_pi_apply ()).aestronglyMeasurable
    hZ.aemeasurable).mp hbase

private lemma hasLaw_re_im_of_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) {Z : Ω → Unit → ℂ}
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_sq : ℂ))) P) :
    HasLaw (fun ω ↦ ((Z ω ()).re, (Z ω ()).im))
      ((gaussianReal 0 (σ_sq / 2).toNNReal).prod (gaussianReal 0 (σ_sq / 2).toNNReal)) P := by
  have h := hZ.re_im_sub_eval_properComplexGaussianMeasure (diag_unit_posSemidef hσ) ()
  simpa using h

/-- A zero-mean proper complex Gaussian coordinate `ω ↦ Z ω ()` (`σ_sq ≥ 0`) has zero expectation
and uncorrelated real and imaginary parts each with second moment `σ_sq / 2`. -/
theorem moments_eval_of_hasLaw_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) {Z : Ω → Unit → ℂ}
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_sq : ℂ))) P) :
    (∫ ω, Z ω () ∂P = 0) ∧
      (∫ ω, (Z ω ()).re ^ 2 ∂P = σ_sq / 2) ∧
      (∫ ω, (Z ω ()).im ^ 2 ∂P = σ_sq / 2) ∧
      (∫ ω, (Z ω ()).re * (Z ω ()).im ∂P = 0) ∧
      (∫ ω, ‖Z ω ()‖ ^ 2 ∂P = σ_sq) := by
  have hmem := memLp_eval_of_hasLaw_properComplexGaussian hZ
  have hre_im := hasLaw_re_im_of_properComplexGaussian hσ hZ
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (σ_sq / 2).toNNReal)
      ((gaussianReal 0 (σ_sq / 2).toNNReal).prod (gaussianReal 0 (σ_sq / 2).toNNReal)) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (σ_sq / 2).toNNReal)
      ((gaussianReal 0 (σ_sq / 2).toNNReal).prod (gaussianReal 0 (σ_sq / 2).toNNReal)) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hre_law : HasLaw (fun ω ↦ (Z ω ()).re) (gaussianReal 0 (σ_sq / 2).toNNReal) P :=
    hfst.comp hre_im
  have him_law : HasLaw (fun ω ↦ (Z ω ()).im) (gaussianReal 0 (σ_sq / 2).toNNReal) P :=
    hsnd.comp hre_im
  have hre_mean : ∫ ω, (Z ω ()).re ∂P = 0 := by
    rw [hre_law.integral_eq, integral_id_gaussianReal]
  have him_mean : ∫ ω, (Z ω ()).im ∂P = 0 := by
    rw [him_law.integral_eq, integral_id_gaussianReal]
  have hZ_mean : ∫ ω, Z ω () ∂P = 0 := by
    rw [← integral_re_add_im (hmem.integrable one_le_two)]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex]
    rw [hre_mean, him_mean]
    simp
  have hre_sq : ∫ ω, (Z ω ()).re ^ 2 ∂P = σ_sq / 2 := by
    rw [← variance_of_integral_eq_zero hre_law.aemeasurable hre_mean,
      ← variance_id_map hre_law.aemeasurable, hre_law.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (div_nonneg hσ zero_le_two)]
  have him_sq : ∫ ω, (Z ω ()).im ^ 2 ∂P = σ_sq / 2 := by
    rw [← variance_of_integral_eq_zero him_law.aemeasurable him_mean,
      ← variance_id_map him_law.aemeasurable, him_law.map_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (div_nonneg hσ zero_le_two)]
  have hindep : IndepFun (fun ω ↦ (Z ω ()).re) (fun ω ↦ (Z ω ()).im) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hre_law.aemeasurable him_law.aemeasurable,
      hre_im.map_eq, hre_law.map_eq, him_law.map_eq]
  have hcross : ∫ ω, (Z ω ()).re * (Z ω ()).im ∂P = 0 := by
    change ∫ ω, ((fun ω ↦ (Z ω ()).re) * (fun ω ↦ (Z ω ()).im)) ω ∂P = 0
    rw [hindep.integral_mul_eq_mul_integral hre_law.aemeasurable.aestronglyMeasurable
      him_law.aemeasurable.aestronglyMeasurable, hre_mean, zero_mul]
  have hre_sq_int : Integrable (fun ω ↦ (Z ω ()).re ^ 2) P := by
    have hmul := (Complex.reCLM.comp_memLp' hmem).integrable_mul (Complex.reCLM.comp_memLp' hmem)
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ (sq (Z ω ()).re).symm)
  have him_sq_int : Integrable (fun ω ↦ (Z ω ()).im ^ 2) P := by
    have hmul := (Complex.imCLM.comp_memLp' hmem).integrable_mul (Complex.imCLM.comp_memLp' hmem)
    exact hmul.congr (Filter.Eventually.of_forall fun ω ↦ (sq (Z ω ()).im).symm)
  have hnorm_sq : ∫ ω, ‖Z ω ()‖ ^ 2 ∂P = σ_sq := by
    have heq : (fun ω ↦ ‖Z ω ()‖ ^ 2) = fun ω ↦ (Z ω ()).re ^ 2 + (Z ω ()).im ^ 2 := by
      ext ω
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [heq, integral_add hre_sq_int him_sq_int, hre_sq, him_sq]
    ring
  exact ⟨hZ_mean, hre_sq, him_sq, hcross, hnorm_sq⟩

/-- **Equation (3) directly from proper complex Gaussian laws**: derives the second-moment
identities of `second_moments_receivedSignalSample_of_iIndepFun` from
`TauCeti.Probability.properComplexGaussianMeasure` hypotheses without raw moment assumptions. -/
theorem second_moments_receivedSignalSample_of_properComplexGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ}
    (Θ : OccupancyConfig M) {d : Fin M → ℝ} (hd : ∀ i, 0 ≤ d i) (ξ : Fin M → ℝ)
    {σ_s_sq : Fin M → ℝ} (hσs : ∀ i, 0 ≤ σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 ≤ σ_w_sq)
    (h : Fin M → ℂ) {s : Fin M → Ω → Unit → ℂ} {w : Ω → Unit → ℂ}
    (hindep : iIndepFun (Sum.elim s (fun _ : Unit ↦ w)) P)
    (hs_law : ∀ i, HasLaw (s i)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P)
    (hw_law : HasLaw w
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P) :
    (∫ ω, (receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ())).re ^ 2 ∂P =
        condComponentVariance Θ d ξ σ_s_sq σ_w_sq h) ∧
      (∫ ω, (receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ())).im ^ 2 ∂P =
        condComponentVariance Θ d ξ σ_s_sq σ_w_sq h) ∧
      (∫ ω, (receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ())).re *
        (receivedSignalSample Θ d ξ h (fun i ↦ s i ω ()) (w ω ())).im ∂P = 0) := by
  have hindep' :
      iIndepFun (Sum.elim (fun i ω ↦ s i ω ()) (fun _ : Unit ↦ fun ω ↦ w ω ())) P := by
    have hcomp := hindep.comp (fun _ (z : Unit → ℂ) ↦ z ()) fun _ ↦ measurable_pi_apply ()
    refine hcomp.congr' fun k ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    cases k <;> rfl
  have hs_mom := fun i ↦ moments_eval_of_hasLaw_properComplexGaussian (hσs i) (hs_law i)
  have hw_mom := moments_eval_of_hasLaw_properComplexGaussian hσw hw_law
  exact second_moments_receivedSignalSample_of_iIndepFun Θ hd ξ σ_s_sq σ_w_sq h hindep'
    (fun i ↦ (measurable_pi_apply ()).aemeasurable.comp_aemeasurable (hs_law i).aemeasurable)
    ((measurable_pi_apply ()).aemeasurable.comp_aemeasurable hw_law.aemeasurable)
    (fun i ↦ memLp_eval_of_hasLaw_properComplexGaussian (hs_law i))
    (memLp_eval_of_hasLaw_properComplexGaussian hw_law)
    (fun i ↦ (hs_mom i).1) hw_mom.1
    (fun i ↦ (hs_mom i).2.1) (fun i ↦ (hs_mom i).2.2.1) (fun i ↦ (hs_mom i).2.2.2.1)
    hw_mom.2.1 hw_mom.2.2.1 hw_mom.2.2.2.1

/-- Second moment of a Nakagami-$m$ fading envelope: if `‖h ·‖` has law `nakagamiMeasure m σ_h_sq`
(`0 < m`, `0 < σ_h_sq`), then `∫ ω, ‖h ω‖ ^ 2 ∂P = σ_h_sq`. -/
theorem integral_norm_sq_eq_sigma_of_hasLaw_nakagami {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m σ_h_sq : ℝ} (hm : 0 < m) (hσh : 0 < σ_h_sq) {h : Ω → ℂ}
    (hh_law : HasLaw (fun ω ↦ ‖h ω‖) (TauCeti.Probability.nakagamiMeasure m σ_h_sq) P) :
    ∫ ω, ‖h ω‖ ^ 2 ∂P = σ_h_sq := by
  rw [← integral_map hh_law.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
    hh_law.map_eq, TauCeti.Probability.integral_sq_nakagamiMeasure hm hσh]

/-! ### Section 2: Universal Joint Product Probability Space (`SensingOmega`, `sensingMeasure`) -/

/-- Joint occupancy probability measure on `OccupancyConfig (M + 1)` with home-PU prior `q` and
independent Bernoulli-`p` interfering primary users. -/
def occupancyMeasure (M : ℕ) (q p : ℝ) : Measure (OccupancyConfig (M + 1)) :=
  Measure.sum fun c : OccupancyConfig (M + 1) ↦
    ENNReal.ofReal (jointOccupancyProb M q p c) • Measure.dirac c

/-- Unfolding lemma for `occupancyMeasure`. -/
theorem occupancyMeasure_def (M : ℕ) (q p : ℝ) :
    occupancyMeasure M q p =
      Measure.sum fun c : OccupancyConfig (M + 1) ↦
        ENNReal.ofReal (jointOccupancyProb M q p c) • Measure.dirac c := by
  rfl

/-- For `0 ≤ q ≤ 1` and `0 ≤ p ≤ 1`, `occupancyMeasure M q p` is a probability measure. -/
theorem isProbabilityMeasure_occupancyMeasure (M : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (occupancyMeasure M q p) := by
  refine ⟨?_⟩
  rw [occupancyMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ jointOccupancyProb_nonneg M hq0 hq1 hp0 hp1 c),
    sum_univ_jointOccupancyProb, ENNReal.ofReal_one]

/-- Singleton probability mass of `occupancyMeasure M q p` equals `jointOccupancyProb M q p`. -/
theorem occupancyMeasure_real_singleton (M : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : OccupancyConfig (M + 1)) :
    (occupancyMeasure M q p).real {c} = jointOccupancyProb M q p c := by
  have huniv :
      occupancyMeasure M q p {c} = ENNReal.ofReal (jointOccupancyProb M q p c) := by
    rw [occupancyMeasure_def, Measure.sum_apply _ (measurableSet_singleton c), tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton c),
      Set.indicator_singleton]
    rw [Finset.sum_eq_single c
      (fun d _ hd ↦ by simp [hd.symm])
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)]
    simp
  rw [Measure.real, huniv, ENNReal.toReal_ofReal (jointOccupancyProb_nonneg M hq0 hq1 hp0 hp1 c)]

/-- Canonical joint sample space for `M + 1` primary users and `N_s` complex samples, carrying
occupancy configurations `Θ`, Rademacher-signed Nakagami-$m$ fading channels `h`, and independent
proper complex Gaussian transmitted signals `s` and additive noise `w`. -/
abbrev SensingOmega (M N_s : ℕ) : Type :=
  OccupancyConfig (M + 1) ×
    ((Fin (M + 1) → ℝ × ℝ) × (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ))

private def channelCoordMeasure (m_i σ_h_sq_i : ℝ) : Measure (ℝ × ℝ) :=
  TauCeti.Probability.rademacherMeasure.prod (TauCeti.Probability.nakagamiMeasure m_i σ_h_sq_i)

private def channelLaw {M : ℕ} (m : Fin (M + 1) → ℕ) (σ_h_sq : Fin (M + 1) → ℝ) :
    Measure (Fin (M + 1) → ℝ × ℝ) :=
  Measure.pi fun i ↦ channelCoordMeasure (m i : ℝ) (σ_h_sq i)

private def swCoordMeasure {M N_s : ℕ} (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ)
    (p : Fin N_s × (Fin (M + 1) ⊕ Unit)) : Measure (Unit → ℂ) :=
  match p.2 with
  | .inl i => TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))
  | .inr _ => TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))

private def swLaw {M : ℕ} (N_s : ℕ) (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    Measure (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ) :=
  Measure.pi (swCoordMeasure σ_s_sq σ_w_sq)

/-- Joint product probability measure on `SensingOmega M N_s`. -/
def sensingMeasure (M N_s : ℕ) (q p : ℝ) (m : Fin (M + 1) → ℕ)
    (σ_h_sq σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) : Measure (SensingOmega M N_s) :=
  (occupancyMeasure M q p).prod ((channelLaw m σ_h_sq).prod (swLaw N_s σ_s_sq σ_w_sq))

/-- Random primary-user occupancy configuration `Θ_rv` on `SensingOmega M N_s`. -/
def sensingTheta {M N_s : ℕ} (ω : SensingOmega M N_s) : OccupancyConfig (M + 1) :=
  ω.1

/-- Random complex Nakagami-$m$ fading channel gain `h_i` (`ε_i * r_i`) on `SensingOmega M N_s`. -/
def sensingChannel {M N_s : ℕ} (ω : SensingOmega M N_s) (i : Fin (M + 1)) : ℂ :=
  ((ω.2.1 i).1 : ℂ) * ((ω.2.1 i).2 : ℂ)

/-- Random complex Gaussian transmitted signal `s n i` on `SensingOmega M N_s`. -/
def sensingSignal {M N_s : ℕ} (n : Fin N_s) (i : Fin (M + 1)) (ω : SensingOmega M N_s) :
    Unit → ℂ :=
  ω.2.2 (n, .inl i)

/-- Random complex AWGN sample `w n` on `SensingOmega M N_s`. -/
def sensingNoise {M N_s : ℕ} (n : Fin N_s) (ω : SensingOmega M N_s) : Unit → ℂ :=
  ω.2.2 (n, .inr ())

private lemma isProbabilityMeasure_channelCoord {m_i σ_h_sq_i : ℝ} (hm : 0 < m_i)
    (hσh : 0 < σ_h_sq_i) :
    IsProbabilityMeasure (channelCoordMeasure m_i σ_h_sq_i) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m_i σ_h_sq_i) :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hσh
  exact Measure.prod.instIsProbabilityMeasure _ _

private lemma isProbabilityMeasure_channelLaw {M : ℕ} {m : Fin (M + 1) → ℕ}
    (hm : ∀ i, 1 ≤ m i) {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i) :
    IsProbabilityMeasure (channelLaw m σ_h_sq) := by
  have (i : Fin (M + 1)) : IsProbabilityMeasure (channelCoordMeasure (m i : ℝ) (σ_h_sq i)) :=
    isProbabilityMeasure_channelCoord (Nat.cast_pos.mpr (hm i)) (hσh i)
  unfold channelLaw
  infer_instance

private lemma isProbabilityMeasure_swCoord {M N_s : ℕ} (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ)
    (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) :
    IsProbabilityMeasure (swCoordMeasure σ_s_sq σ_w_sq k) := by
  rcases k with ⟨n, i | ⟨⟩⟩ <;> dsimp [swCoordMeasure] <;> infer_instance

private lemma isProbabilityMeasure_swLaw {M : ℕ} (N_s : ℕ) (σ_s_sq : Fin (M + 1) → ℝ)
    (σ_w_sq : ℝ) :
    IsProbabilityMeasure (swLaw N_s σ_s_sq σ_w_sq) := by
  have := isProbabilityMeasure_swCoord (N_s := N_s) σ_s_sq σ_w_sq
  unfold swLaw
  infer_instance

private lemma measurePreserving_sensingComponents (M N_s : ℕ) {q p : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    IsProbabilityMeasure (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) ∧
      MeasurePreserving (sensingTheta (M := M) (N_s := N_s))
        (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) (occupancyMeasure M q p) ∧
      MeasurePreserving (fun ω : SensingOmega M N_s ↦ ω.2.1)
        (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) (channelLaw m σ_h_sq) ∧
      MeasurePreserving (fun ω : SensingOmega M N_s ↦ ω.2.2)
        (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) (swLaw N_s σ_s_sq σ_w_sq) := by
  have : IsProbabilityMeasure (occupancyMeasure M q p) :=
    isProbabilityMeasure_occupancyMeasure M hq0 hq1 hp0 hp1
  have : IsProbabilityMeasure (channelLaw m σ_h_sq) := isProbabilityMeasure_channelLaw hm hσh
  have : IsProbabilityMeasure (swLaw N_s σ_s_sq σ_w_sq) :=
    isProbabilityMeasure_swLaw N_s σ_s_sq σ_w_sq
  exact ⟨by unfold sensingMeasure; infer_instance,
    measurePreserving_fst,
    (measurePreserving_fst (μ := channelLaw m σ_h_sq) (ν := swLaw N_s σ_s_sq σ_w_sq)).comp
      (measurePreserving_snd (μ := occupancyMeasure M q p)),
    (measurePreserving_snd (μ := channelLaw m σ_h_sq) (ν := swLaw N_s σ_s_sq σ_w_sq)).comp
      (measurePreserving_snd (μ := occupancyMeasure M q p))⟩

/-- Under valid model parameters (`0 ≤ q, p ≤ 1`, `1 ≤ m i`, `0 < σ_h_sq i`), `sensingMeasure`
is a probability measure. -/
theorem isProbabilityMeasure_sensingMeasure (M N_s : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    IsProbabilityMeasure (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) :=
  (measurePreserving_sensingComponents M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq).1

private lemma measurePreserving_sensingTheta (M N_s : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    MeasurePreserving (sensingTheta (M := M) (N_s := N_s))
      (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) (occupancyMeasure M q p) :=
  (measurePreserving_sensingComponents M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq).2.1

private lemma measurePreserving_channelVec {M N_s : ℕ} {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    MeasurePreserving (fun ω : SensingOmega M N_s ↦ ω.2.1)
      (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) (channelLaw m σ_h_sq) :=
  (measurePreserving_sensingComponents M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq).2.2.1

private lemma measurePreserving_swVec {M N_s : ℕ} {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    MeasurePreserving (fun ω : SensingOmega M N_s ↦ ω.2.2)
      (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq) (swLaw N_s σ_s_sq σ_w_sq) :=
  (measurePreserving_sensingComponents M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq).2.2.2

private lemma measurePreserving_channelCoord {M N_s : ℕ} {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) (i : Fin (M + 1)) :
    MeasurePreserving (fun ω : SensingOmega M N_s ↦ ω.2.1 i)
      (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq)
      (channelCoordMeasure (m i : ℝ) (σ_h_sq i)) := by
  have (j : Fin (M + 1)) : IsProbabilityMeasure (channelCoordMeasure (m j : ℝ) (σ_h_sq j)) :=
    isProbabilityMeasure_channelCoord (Nat.cast_pos.mpr (hm j)) (hσh j)
  exact (measurePreserving_eval _ i).comp
    (measurePreserving_channelVec hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq)

/-- Exact occupancy probability mass under `sensingMeasure`:
`P.real {ω | sensingTheta ω = c} = jointOccupancyProb M q p c`. -/
theorem sensingMeasure_real_sensingTheta_eq (M N_s : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) (c : OccupancyConfig (M + 1)) :
    (sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq).real
        {ω | sensingTheta ω = c} =
      jointOccupancyProb M q p c := by
  have hmp := measurePreserving_sensingTheta M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq
  have hpre : {ω : SensingOmega M N_s | sensingTheta ω = c} = sensingTheta ⁻¹' {c} := rfl
  rw [hpre, Measure.real, hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet]
  exact occupancyMeasure_real_singleton M hq0 hq1 hp0 hp1 c

/-- Under `sensingMeasure`, each complex fading channel `sensingChannel · i` is measurable,
zero-mean (`∫ ω, sensingChannel ω i ∂P = 0`), has variance `σ_h_sq i`, has mutually independent
envelopes across `i`, and `‖sensingChannel · i‖` follows `nakagamiMeasure (m i) (σ_h_sq i)`. -/
theorem sensingChannel_properties (M N_s : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    let P := sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq
    (∀ i, AEMeasurable (fun ω ↦ sensingChannel ω i) P) ∧
      (iIndepFun (fun i ω ↦ ‖sensingChannel ω i‖) P) ∧
      (∀ i, HasLaw (fun ω ↦ ‖sensingChannel ω i‖)
        (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P) ∧
      (∀ i, ∫ ω, sensingChannel ω i ∂P = 0) ∧
      (∀ i, ∫ ω, ‖sensingChannel ω i‖ ^ 2 ∂P = σ_h_sq i) := by
  intro P
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_sensingMeasure M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq
  have : IsProbabilityMeasure (channelLaw m σ_h_sq) := isProbabilityMeasure_channelLaw hm hσh
  have hmeas_ch (i : Fin (M + 1)) :
      Measurable (fun ω : SensingOmega M N_s ↦ sensingChannel ω i) := by
    unfold sensingChannel
    fun_prop
  have hmp_vec := measurePreserving_channelVec (M := M) (N_s := N_s)
    hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq
  have hpi_indep :
      iIndepFun (fun i ω ↦ ‖((ω i).1 : ℂ) * ((ω i).2 : ℂ)‖) (channelLaw m σ_h_sq) := by
    have (j : Fin (M + 1)) : IsProbabilityMeasure (channelCoordMeasure (m j : ℝ) (σ_h_sq j)) :=
      isProbabilityMeasure_channelCoord (Nat.cast_pos.mpr (hm j)) (hσh j)
    refine iIndepFun_pi (X := fun _ (z : ℝ × ℝ) ↦ ‖(z.1 : ℂ) * (z.2 : ℂ)‖) fun _ ↦ ?_
    fun_prop
  have hindep_norm : iIndepFun (fun i ω ↦ ‖sensingChannel ω i‖) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hmeas_ch i).norm.aemeasurable)]
    have hmap_comp :
        P.map (fun ω i ↦ ‖sensingChannel ω i‖) =
          (channelLaw m σ_h_sq).map (fun x i ↦ ‖((x i).1 : ℂ) * ((x i).2 : ℂ)‖) := by
      rw [← hmp_vec.map_eq, Measure.map_map (by fun_prop) hmp_vec.measurable]
      rfl
    have hmap_each (i : Fin (M + 1)) :
        P.map (fun ω ↦ ‖sensingChannel ω i‖) =
          (channelLaw m σ_h_sq).map (fun x ↦ ‖((x i).1 : ℂ) * ((x i).2 : ℂ)‖) := by
      rw [← hmp_vec.map_eq, Measure.map_map (by fun_prop) hmp_vec.measurable]
      rfl
    rw [hmap_comp, (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ by fun_prop).mp hpi_indep]
    congr 1
    funext i
    exact (hmap_each i).symm
  have hcoord (i : Fin (M + 1)) :=
    measurePreserving_channelCoord (M := M) (N_s := N_s) hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq i
  have hε_law (i : Fin (M + 1)) :
      HasLaw (fun ω : SensingOmega M N_s ↦ (ω.2.1 i).1)
        TauCeti.Probability.rademacherMeasure P := by
    have : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (Nat.cast_pos.mpr (hm i)) (hσh i)
    have hfst : MeasurePreserving Prod.fst (channelCoordMeasure (m i : ℝ) (σ_h_sq i))
        TauCeti.Probability.rademacherMeasure :=
      measurePreserving_fst
    exact (hfst.comp (hcoord i)).hasLaw
  have hr_law (i : Fin (M + 1)) :
      HasLaw (fun ω : SensingOmega M N_s ↦ (ω.2.1 i).2)
        (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P := by
    have : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (Nat.cast_pos.mpr (hm i)) (hσh i)
    have hsnd : MeasurePreserving Prod.snd (channelCoordMeasure (m i : ℝ) (σ_h_sq i))
        (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) :=
      measurePreserving_snd
    exact (hsnd.comp (hcoord i)).hasLaw
  have hnorm_law (i : Fin (M + 1)) :
      HasLaw (fun ω ↦ ‖sensingChannel ω i‖)
        (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) P := by
    have hae_eps : ∀ᵐ ω ∂P, (ω.2.1 i).1 = 1 ∨ (ω.2.1 i).1 = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε_law i).map_eq
    have hae_r_base : ∀ᵐ x ∂TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i), 0 < x :=
      TauCeti.Probability.ae_pos_nakagamiMeasure _ _
    have hae_r : ∀ᵐ ω ∂P, 0 < (ω.2.1 i).2 := by
      have h0 :
          TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i) (Ioi (0 : ℝ))ᶜ = 0 :=
        ae_iff.mp hae_r_base
      have hr_meas : Measurable (fun ω : SensingOmega M N_s ↦ (ω.2.1 i).2) := by fun_prop
      have hpre :
          (fun ω : SensingOmega M N_s ↦ (ω.2.1 i).2) ⁻¹' (Ioi (0 : ℝ))ᶜ =
            {ω : SensingOmega M N_s | ¬ 0 < (ω.2.1 i).2} := rfl
      rw [← (hr_law i).map_eq, Measure.map_apply hr_meas measurableSet_Ioi.compl, hpre] at h0
      exact ae_iff.mpr h0
    refine (hr_law i).congr ?_
    filter_upwards [hae_eps, hae_r] with ω hε hr
    simp only [sensingChannel, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(ω.2.1 i).1| = 1 := by
      rcases hε with hε | hε <;> simp [hε]
    rw [h1, one_mul, abs_of_pos hr]
  have hzero (i : Fin (M + 1)) : ∫ ω, sensingChannel ω i ∂P = 0 := by
    have : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i : ℝ) (σ_h_sq i)) :=
      TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (Nat.cast_pos.mpr (hm i)) (hσh i)
    have hcoord_indep :
        IndepFun (fun ω : SensingOmega M N_s ↦ ((ω.2.1 i).1 : ℂ))
          (fun ω : SensingOmega M N_s ↦ ((ω.2.1 i).2 : ℂ)) P := by
      have hind_real :
          IndepFun (fun ω : SensingOmega M N_s ↦ (ω.2.1 i).1)
            (fun ω : SensingOmega M N_s ↦ (ω.2.1 i).2) P := by
        rw [indepFun_iff_map_prod_eq_prod_map_map (hε_law i).aemeasurable (hr_law i).aemeasurable,
          (hcoord i).map_eq, (hε_law i).map_eq, (hr_law i).map_eq]
        rfl
      exact hind_real.comp Complex.continuous_ofReal.measurable Complex.continuous_ofReal.measurable
    have hprod_eq :
        (fun ω : SensingOmega M N_s ↦ sensingChannel ω i) =
          (fun ω : SensingOmega M N_s ↦ ((ω.2.1 i).1 : ℂ)) *
            (fun ω : SensingOmega M N_s ↦ ((ω.2.1 i).2 : ℂ)) := rfl
    rw [hprod_eq, hcoord_indep.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop)]
    have hε_mean : ∫ ω : SensingOmega M N_s, ((ω.2.1 i).1 : ℂ) ∂P = 0 := by
      rw [← integral_map (f := fun x : ℝ ↦ (x : ℂ)) (hε_law i).aemeasurable
          Complex.continuous_ofReal.aestronglyMeasurable,
        (hε_law i).map_eq, TauCeti.Probability.integral_rademacherMeasure]
      norm_num
    rw [hε_mean, zero_mul]
  have hvar (i : Fin (M + 1)) : ∫ ω, ‖sensingChannel ω i‖ ^ 2 ∂P = σ_h_sq i :=
    integral_norm_sq_eq_sigma_of_hasLaw_nakagami (Nat.cast_pos.mpr (hm i)) (hσh i) (hnorm_law i)
  exact ⟨fun i ↦ (hmeas_ch i).aemeasurable, hindep_norm, hnorm_law, hzero, hvar⟩

/-- Under `sensingMeasure`, the transmitted signals `sensingSignal`, additive noise `sensingNoise`,
fading channels `sensingChannel`, and random occupancy `sensingTheta` satisfy all independence and
law hypotheses of `condProbReal_gt_receivedEnergyTestStatistic_{detection,falseAlarm}_bernoulli`. -/
theorem sensingSignalNoise_properties (M N_s : ℕ) {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i)
    {σ_h_sq : Fin (M + 1) → ℝ} (hσh : ∀ i, 0 < σ_h_sq i)
    (σ_s_sq : Fin (M + 1) → ℝ) (σ_w_sq : ℝ) :
    let P := sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq
    iIndepFun
        (fun (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ω ↦
          Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω) P ∧
      (∀ n i, HasLaw (sensingSignal n i)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P) ∧
      (∀ n, HasLaw (sensingNoise n)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P) ∧
      IndepFun (fun ω i ↦ sensingChannel ω i)
        (fun ω (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω) P ∧
      AEMeasurable (sensingTheta (M := M) (N_s := N_s)) P ∧
      IndepFun (sensingTheta (M := M) (N_s := N_s))
        (fun ω ↦ (fun i ↦ sensingChannel ω i,
          fun (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
            Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω)) P := by
  intro P
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_sensingMeasure M N_s hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq
  have : IsProbabilityMeasure (occupancyMeasure M q p) :=
    isProbabilityMeasure_occupancyMeasure M hq0 hq1 hp0 hp1
  have : IsProbabilityMeasure (channelLaw m σ_h_sq) := isProbabilityMeasure_channelLaw hm hσh
  have := isProbabilityMeasure_swCoord (N_s := N_s) σ_s_sq σ_w_sq
  have : IsProbabilityMeasure (swLaw N_s σ_s_sq σ_w_sq) :=
    isProbabilityMeasure_swLaw N_s σ_s_sq σ_w_sq
  have hmp_sw := measurePreserving_swVec (M := M) (N_s := N_s) hq0 hq1 hp0 hp1 hm hσh σ_s_sq σ_w_sq
  have hsw_eq :
      (fun (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) (ω : SensingOmega M N_s) ↦
        Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω) =
      fun k ω ↦ ω.2.2 k := by
    funext k ω
    rcases k with ⟨n, i | ⟨⟩⟩ <;> rfl
  have hsw_indep :
      iIndepFun
        (fun (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) (ω : SensingOmega M N_s) ↦
          Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω) P := by
    rw [hsw_eq, iIndepFun_iff_map_fun_eq_pi_map fun k ↦ by fun_prop]
    have hmap_sw :
        P.map (fun (ω : SensingOmega M N_s) k ↦ ω.2.2 k) = swLaw N_s σ_s_sq σ_w_sq := by
      simpa using hmp_sw.map_eq
    have hmap_eval (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) :
        P.map (fun (ω : SensingOmega M N_s) ↦ ω.2.2 k) = swCoordMeasure σ_s_sq σ_w_sq k := by
      have hev := (measurePreserving_eval (swCoordMeasure σ_s_sq σ_w_sq) k).comp hmp_sw
      exact hev.map_eq
    rw [hmap_sw]
    unfold swLaw
    congr 1
    funext k
    exact (hmap_eval k).symm
  have hs_law (n : Fin N_s) (i : Fin (M + 1)) :
      HasLaw (sensingSignal n i)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal fun _ : Unit ↦ (σ_s_sq i : ℂ))) P :=
    ((measurePreserving_eval (swCoordMeasure σ_s_sq σ_w_sq) (n, .inl i)).comp hmp_sw).hasLaw
  have hw_law (n : Fin N_s) :
      HasLaw (sensingNoise n)
        (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.diagonal fun _ : Unit ↦ (σ_w_sq : ℂ))) P :=
    ((measurePreserving_eval (swCoordMeasure σ_s_sq σ_w_sq) (n, .inr ())).comp hmp_sw).hasLaw
  have hpair_eq :
      (fun (ω : SensingOmega M N_s) (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
        Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω) =
      fun ω ↦ ω.2.2 := by
    funext ω k
    rcases k with ⟨n, i | ⟨⟩⟩ <;> rfl
  have h_indep_sw :
      IndepFun (fun ω i ↦ sensingChannel ω i)
        (fun ω (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
          Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω) P := by
    rw [hpair_eq]
    have hprod_indep :
        IndepFun (Prod.fst : (Fin (M + 1) → ℝ × ℝ) ×
            (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ) → Fin (M + 1) → ℝ × ℝ)
          Prod.snd ((channelLaw m σ_h_sq).prod (swLaw N_s σ_s_sq σ_w_sq)) :=
      indepFun_fst_snd_prod
    have hch_meas :
        Measurable (fun (x : Fin (M + 1) → ℝ × ℝ) i ↦ ((x i).1 : ℂ) * ((x i).2 : ℂ)) := by
      fun_prop
    have hind_on_snd := hprod_indep.comp hch_meas measurable_id
    have hmp_snd : MeasurePreserving (Prod.snd : SensingOmega M N_s → _)
        P ((channelLaw m σ_h_sq).prod (swLaw N_s σ_s_sq σ_w_sq)) :=
      measurePreserving_snd
    have hch_aem : AEMeasurable (fun ω i ↦ sensingChannel ω i) P := by
      unfold sensingChannel
      fun_prop
    rw [indepFun_iff_map_prod_eq_prod_map_map hch_aem (by fun_prop)]
    have hmap_prod :
        P.map (fun ω : SensingOmega M N_s ↦ (fun i ↦ sensingChannel ω i, ω.2.2)) =
          ((channelLaw m σ_h_sq).prod (swLaw N_s σ_s_sq σ_w_sq)).map
            (fun y ↦ (fun i ↦ ((y.1 i).1 : ℂ) * ((y.1 i).2 : ℂ), y.2)) := by
      rw [← hmp_snd.map_eq, Measure.map_map (by fun_prop) hmp_snd.measurable]
      rfl
    have hmap_l :
        P.map (fun ω : SensingOmega M N_s ↦ fun i ↦ sensingChannel ω i) =
          ((channelLaw m σ_h_sq).prod (swLaw N_s σ_s_sq σ_w_sq)).map
            (fun y ↦ fun i ↦ ((y.1 i).1 : ℂ) * ((y.1 i).2 : ℂ)) := by
      rw [← hmp_snd.map_eq, Measure.map_map (by fun_prop) hmp_snd.measurable]
      rfl
    have hmap_r :
        P.map (fun ω : SensingOmega M N_s ↦ ω.2.2) =
          ((channelLaw m σ_h_sq).prod (swLaw N_s σ_s_sq σ_w_sq)).map Prod.snd := by
      rw [← hmp_snd.map_eq, Measure.map_map measurable_snd hmp_snd.measurable]
      rfl
    rw [hmap_prod, hmap_l, hmap_r]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) measurable_snd.aemeasurable).mp
      hind_on_snd
  have hΘ_meas : AEMeasurable (sensingTheta (M := M) (N_s := N_s)) P :=
    measurable_fst.aemeasurable
  have hΘ_indep :
      IndepFun (sensingTheta (M := M) (N_s := N_s))
        (fun ω ↦ (fun i ↦ sensingChannel ω i,
          fun (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
            Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω)) P := by
    have hbase : IndepFun (Prod.fst : SensingOmega M N_s → OccupancyConfig (M + 1)) Prod.snd P :=
      indepFun_fst_snd_prod
    let G : ((Fin (M + 1) → ℝ × ℝ) × (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ)) →
        (Fin (M + 1) → ℂ) × (Fin N_s × (Fin (M + 1) ⊕ Unit) → Unit → ℂ) :=
      fun y ↦ (fun i ↦ ((y.1 i).1 : ℂ) * ((y.1 i).2 : ℂ), fun k ↦ y.2 k)
    have hG_meas : Measurable G := by
      dsimp only [G]
      fun_prop
    have hG_comp :
        (fun (ω : SensingOmega M N_s) ↦ (fun i ↦ sensingChannel ω i,
          fun (k : Fin N_s × (Fin (M + 1) ⊕ Unit)) ↦
            Sum.elim (sensingSignal k.1) (fun _ : Unit ↦ sensingNoise k.1) k.2 ω)) =
          G ∘ Prod.snd := by
      funext ω
      refine Prod.ext rfl ?_
      funext k
      rcases k with ⟨n, i | ⟨⟩⟩ <;> rfl
    rw [hG_comp]
    exact hbase.comp measurable_id hG_meas
  exact ⟨hsw_indep, hs_law, hw_law, h_indep_sw, hΘ_meas, hΘ_indep⟩

/-! ### Section 3: End-to-End Benchmarks on `sensingMeasure` -/

/-- **Universal joint-space Theorem 1 + Eqs. (12)–(13) instantiation**: for any valid parameter
tuple `(M, N_s, q, p, m, d, ξ, σ_h_sq, σ_s_sq, σ_w_sq)` (`0 < q < 1`, `0 ≤ p ≤ 1`), the
canonical joint product space `(SensingOmega M N_s, sensingMeasure ...)` simultaneously realizes
Eqs. (12) and (13) unconditionally in grouped closed form (including tied scales). -/
theorem sensingMeasure_detection_falseAlarm_eq_bernoulli {M N_s : ℕ} (hN : 1 ≤ N_s)
    {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin (M + 1) → ℝ} (ξ : Fin (M + 1) → ℝ)
    {σ_h_sq σ_s_sq : Fin (M + 1) → ℝ} (hd : ∀ i, 0 < d i) (hσh : ∀ i, 0 < σ_h_sq i)
    (hσs : ∀ i, 0 < σ_s_sq i) {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) {γ : ℝ} (hγ : 0 ≤ γ) :
    let P := sensingMeasure M N_s q p m σ_h_sq σ_s_sq σ_w_sq
    let T_rv := fun ω ↦ receivedEnergyTestStatistic N_s (sensingTheta ω) d ξ
      (fun i ↦ sensingChannel ω i) (fun n i ↦ sensingSignal n i ω ())
      (fun n ↦ sensingNoise n ω ())
    let b := puChannelScale m d ξ σ_h_sq σ_s_sq
    (P.real ({ω | γ < T_rv ω} ∩ {ω | sensingTheta ω 0 = true}) /
        P.real {ω | sensingTheta ω 0 = true} =
      multiPUDetectionProb N_s m b (noiseHalfVariance σ_w_sq)
        (bernoulliInterfererProb M p) γ) ∧
      (multiPUDetectionProb N_s m b (noiseHalfVariance σ_w_sq)
          (bernoulliInterfererProb M p) γ =
        ∑ Θ ∈ firstPUActiveConfigs M,
          bernoulliInterfererProb M p Θ *
            (1 - unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
              (activePUParam Θ b) (noiseHalfVariance σ_w_sq) γ)) ∧
      (P.real ({ω | γ < T_rv ω} ∩ {ω | sensingTheta ω 0 = false}) /
          P.real {ω | sensingTheta ω 0 = false} =
        multiPUFalseAlarmProb N_s m b σ_w_sq (bernoulliInterfererProb M p) γ) ∧
      (multiPUFalseAlarmProb N_s m b σ_w_sq (bernoulliInterfererProb M p) γ =
        (∑ Θ ∈ interfererOnlyConfigs M,
          bernoulliInterfererProb M p Θ *
            (1 - unconditionalEnergyCDFGroupedClosedForm N_s (activePUParam Θ m)
              (activePUParam Θ b) (noiseHalfVariance σ_w_sq) γ)) +
          bernoulliInterfererProb M p (allIdleConfig (M + 1)) *
            singlePUFalseAlarmProb N_s σ_w_sq γ) := by
  intro P T_rv b
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_sensingMeasure M N_s hq0.le hq1.le hp0 hp1 hm hσh σ_s_sq σ_w_sq
  obtain ⟨hh_meas, hh_indep, hh_law, _, _⟩ :=
    sensingChannel_properties M N_s hq0.le hq1.le hp0 hp1 hm hσh σ_s_sq σ_w_sq
  obtain ⟨hsw_indep, hs_law, hw_law, h_indep_sw, hΘ_meas, hΘ_indep⟩ :=
    sensingSignalNoise_properties M N_s hq0.le hq1.le hp0 hp1 hm hσh σ_s_sq σ_w_sq
  have hPr (c : OccupancyConfig (M + 1)) :
      P.real {ω | sensingTheta ω = c} = jointOccupancyProb M q p c :=
    sensingMeasure_real_sensingTheta_eq M N_s hq0.le hq1.le hp0 hp1 hm hσh σ_s_sq σ_w_sq c
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact condProbReal_gt_receivedEnergyTestStatistic_detection_bernoulli hN hm ξ hd hσh hσs hσw
      hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw hΘ_meas hΘ_indep
      hq0.ne' hPr γ
  · exact multiPUDetectionProb_puChannelScale_eq_groupedClosedForm hN hm ξ hd hσh hσs hσw hγ _
  · exact condProbReal_gt_receivedEnergyTestStatistic_falseAlarm_bernoulli hN hm ξ hd hσh hσs hσw
      hh_meas hh_indep hh_law hsw_indep hs_law hw_law h_indep_sw hΘ_meas hΘ_indep
      (sub_ne_zero.mpr hq1.ne') hPr hγ
  · exact multiPUFalseAlarmProb_puChannelScale_eq_groupedClosedForm hN hm ξ hd hσh hσs hσw hγ _

/-- **Concrete heterogeneous 3-PU non-Rayleigh joint witness**:
`M = 2` (`3` PUs), `N_s = 5`, `m = ![2, 3, 1]`, `d = 1`, `ξ = 2`, `σ_h_sq = 1`,
`σ_s_sq = ![4, 9, 4]` (yielding pairwise distinct scales `b = ![1, 3 / 2, 2]`), `σ_w_sq = 1`,
`q = 1 / 2`, `p = 1 / 2`. Jointly proves non-vacuity of all channel, signal, and closed-form
hypotheses of Theorem 1 and Eqs. (12)–(13). -/
theorem sectionIII_threePU_nakagami_joint_benchmark {γ : ℝ} (hγ : 0 ≤ γ) :
    let m : Fin 3 → ℕ := ![2, 3, 1]
    let d : Fin 3 → ℝ := fun _ ↦ 1
    let ξ : Fin 3 → ℝ := fun _ ↦ 2
    let σ_h_sq : Fin 3 → ℝ := fun _ ↦ 1
    let σ_s_sq : Fin 3 → ℝ := ![4, 9, 4]
    let b := puChannelScale m d ξ σ_h_sq σ_s_sq
    let P := sensingMeasure 2 5 (1 / 2) (1 / 2) m σ_h_sq σ_s_sq 1
    let T_rv := fun ω ↦ receivedEnergyTestStatistic 5 (sensingTheta ω) d ξ
      (fun i ↦ sensingChannel ω i) (fun n i ↦ sensingSignal n i ω ())
      (fun n ↦ sensingNoise n ω ())
    IsProbabilityMeasure P ∧
      (∀ i, ∫ ω, sensingChannel ω i ∂P = 0) ∧
      (∀ i, ∫ ω, ‖sensingChannel ω i‖ ^ 2 ∂P = 1) ∧
      (P.real ({ω | γ < T_rv ω} ∩ {ω | sensingTheta ω 0 = true}) /
          P.real {ω | sensingTheta ω 0 = true} =
        ∑ Θ ∈ firstPUActiveConfigs 2,
          bernoulliInterfererProb 2 (1 / 2) Θ *
            (1 - unconditionalEnergyCDFClosedForm 5 (activePUParam Θ m)
              (activePUParam Θ b) (noiseHalfVariance 1) γ)) ∧
      (P.real ({ω | γ < T_rv ω} ∩ {ω | sensingTheta ω 0 = false}) /
          P.real {ω | sensingTheta ω 0 = false} =
        (∑ Θ ∈ interfererOnlyConfigs 2,
          bernoulliInterfererProb 2 (1 / 2) Θ *
            (1 - unconditionalEnergyCDFClosedForm 5 (activePUParam Θ m)
              (activePUParam Θ b) (noiseHalfVariance 1) γ)) +
          bernoulliInterfererProb 2 (1 / 2) (allIdleConfig 3) *
            singlePUFalseAlarmProb 5 1 γ) := by
  intro m d ξ σ_h_sq σ_s_sq b P T_rv
  have hm : ∀ i : Fin 3, 1 ≤ m i := fun i ↦ by fin_cases i <;> decide
  have hd : ∀ i : Fin 3, 0 < d i := fun _ ↦ zero_lt_one
  have hσh : ∀ i : Fin 3, 0 < σ_h_sq i := fun _ ↦ zero_lt_one
  have hσs : ∀ i : Fin 3, 0 < σ_s_sq i := fun i ↦ by fin_cases i <;> norm_num [σ_s_sq]
  have hb0 : b 0 = 1 := by
    simp [b, puChannelScale_def, activePUScale_def, m, d, ξ, σ_h_sq, σ_s_sq]
    norm_num
  have hb1 : b 1 = 3 / 2 := by
    simp [b, puChannelScale_def, activePUScale_def, m, d, ξ, σ_h_sq, σ_s_sq]
    norm_num
  have hb2 : b 2 = 2 := by
    simp [b, puChannelScale_def, activePUScale_def, m, d, ξ, σ_h_sq, σ_s_sq]
    norm_num
  have hdist : Pairwise (fun i j : Fin 3 ↦ b i ≠ b j) := by
    intro i j hij hEq
    have hvals : ∀ k : Fin 3, b k = ![1, (3 / 2 : ℝ), 2] k := fun k ↦ by
      fin_cases k
      · exact hb0
      · exact hb1
      · exact hb2
    rw [hvals i, hvals j] at hEq
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp at hEq; done)
      | (simp at hEq; norm_num at hEq)
  have hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_sensingMeasure 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hm hσh σ_s_sq 1
  have hch := sensingChannel_properties 2 5 (q := 1 / 2) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hσh σ_s_sq 1
  have hmain := sensingMeasure_detection_falseAlarm_eq_bernoulli (M := 2) (N_s := 5) (by decide)
    (q := 1 / 2) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hm ξ hd hσh hσs zero_lt_one hγ
  refine ⟨hprob, hch.2.2.2.1, hch.2.2.2.2, ?_, ?_⟩
  · rw [hmain.1, multiPUDetectionProb_puChannelScale_eq_closedForm (by decide) hm ξ hd hσh hσs
      hdist zero_lt_one hγ]
  · rw [hmain.2.2.1, multiPUFalseAlarmProb_puChannelScale_eq_closedForm (by decide) hm ξ hd hσh hσs
      hdist zero_lt_one hγ]

/-- Linear power ratio converted from decibels: `snrFromDB dB = 10 ^ (dB / 10)`. -/
def snrFromDB (dB : ℝ) : ℝ :=
  (10 : ℝ) ^ (dB / 10)

/-- Unfolding lemma for `snrFromDB`. -/
theorem snrFromDB_def (dB : ℝ) : snrFromDB dB = (10 : ℝ) ^ (dB / 10) := by
  rfl

/-- `snrFromDB dB` is strictly positive for all `dB : ℝ`. -/
theorem snrFromDB_pos (dB : ℝ) : 0 < snrFromDB dB :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Decibel values in Section IV, Fig. 2 (`SNR = 0 dB` for the first PU and
`INR = [0, -1, -2, -3, -5] dB` for the 5 interfering PUs). -/
def fig2SNRDB : Fin 6 → ℝ :=
  ![0, 0, -1, -2, -3, -5]

/-- **Exact Section IV Fig. 2 6-PU Rayleigh sensing benchmark** (`N_s = 5`, `M + 1 = 6`,
Rayleigh fading `m_i = 1`, `σ_{h_i}^2 = σ_w^2 = 1`, `SNR = 0 dB`,
`INR = [0, -1, -2, -3, -5] dB` with tied scale `b 0 = b 1 = 1 / 2`):
jointly verifies all joint-space signal/channel laws, exact grouped closed-form detection and
false-alarm evaluation for every `p ∈ [0, 1]`, and the `p = 0` single-PU reduction (line 358). -/
theorem sectionIV_fig2_sixPU_rayleigh_joint_benchmark {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    let m : Fin 6 → ℕ := fun _ ↦ 1
    let d : Fin 6 → ℝ := fun _ ↦ 1
    let ξ : Fin 6 → ℝ := fun _ ↦ 2
    let σ_h_sq : Fin 6 → ℝ := fun _ ↦ 1
    let σ_s_sq : Fin 6 → ℝ := fun i ↦ snrFromDB (fig2SNRDB i)
    let b := puChannelScale m d ξ σ_h_sq σ_s_sq
    let P := sensingMeasure 5 5 q p m σ_h_sq σ_s_sq 1
    let T_rv := fun ω ↦ receivedEnergyTestStatistic 5 (sensingTheta ω) d ξ
      (fun i ↦ sensingChannel ω i) (fun n i ↦ sensingSignal n i ω ())
      (fun n ↦ sensingNoise n ω ())
    b 0 = 1 / 2 ∧ b 1 = 1 / 2 ∧
      (∀ i, ∫ ω, sensingChannel ω i ∂P = 0) ∧
      (∀ i, ∫ ω, ‖sensingChannel ω i‖ ^ 2 ∂P = 1) ∧
      (P.real ({ω | γ < T_rv ω} ∩ {ω | sensingTheta ω 0 = true}) /
          P.real {ω | sensingTheta ω 0 = true} =
        ∑ Θ ∈ firstPUActiveConfigs 5,
          bernoulliInterfererProb 5 p Θ *
            (1 - unconditionalEnergyCDFGroupedClosedForm 5 (activePUParam Θ m)
              (activePUParam Θ b) (noiseHalfVariance 1) γ)) ∧
      (P.real ({ω | γ < T_rv ω} ∩ {ω | sensingTheta ω 0 = false}) /
          P.real {ω | sensingTheta ω 0 = false} =
        (∑ Θ ∈ interfererOnlyConfigs 5,
          bernoulliInterfererProb 5 p Θ *
            (1 - unconditionalEnergyCDFGroupedClosedForm 5 (activePUParam Θ m)
              (activePUParam Θ b) (noiseHalfVariance 1) γ)) +
          bernoulliInterfererProb 5 p (allIdleConfig 6) *
            singlePUFalseAlarmProb 5 1 γ) ∧
      (multiPUDetectionProb 5 m b (noiseHalfVariance 1) (bernoulliInterfererProb 5 0) γ =
        singlePUDetectionProb 5 1 1 2 1 (snrFromDB 0) 1 γ) ∧
      (multiPUFalseAlarmProb 5 m b 1 (bernoulliInterfererProb 5 0) γ =
        singlePUFalseAlarmProb 5 1 γ) := by
  intro m d ξ σ_h_sq σ_s_sq b P T_rv
  have hm : ∀ i : Fin 6, 1 ≤ m i := fun _ ↦ le_rfl
  have hd : ∀ i : Fin 6, 0 < d i := fun _ ↦ zero_lt_one
  have hσh : ∀ i : Fin 6, 0 < σ_h_sq i := fun _ ↦ zero_lt_one
  have hσs : ∀ i : Fin 6, 0 < σ_s_sq i := fun i ↦ snrFromDB_pos (fig2SNRDB i)
  have hb0_val : b 0 = 1 / 2 := by
    simp [b, puChannelScale_def, activePUScale_def, m, d, ξ, σ_h_sq, σ_s_sq,
      snrFromDB_def, fig2SNRDB]
  have hb1_val : b 1 = 1 / 2 := by
    simp [b, puChannelScale_def, activePUScale_def, m, d, ξ, σ_h_sq, σ_s_sq,
      snrFromDB_def, fig2SNRDB]
  have hb0_phys : b 0 = activePUScale (m 0 : ℝ) 1 2 1 (snrFromDB 0) := by
    simp [b, puChannelScale_def, m, d, ξ, σ_h_sq, σ_s_sq, fig2SNRDB]
  have hch := sensingChannel_properties 5 5 hq0.le hq1.le hp0 hp1 hm hσh σ_s_sq 1
  have hmain := sensingMeasure_detection_falseAlarm_eq_bernoulli (M := 5) (N_s := 5) (by decide)
    hq0 hq1 hp0 hp1 hm ξ hd hσh hσs zero_lt_one hγ
  refine ⟨hb0_val, hb1_val, hch.2.2.2.1, hch.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [hmain.1, hmain.2.1]
  · rw [hmain.2.2.1, hmain.2.2.2]
  · exact multiPUDetectionProb_zero_interferer_eq_singlePUDetectionProb (M := 5) (N_s := 5)
      (by decide) m le_rfl b 2 hb0_phys zero_lt_one zero_lt_one (snrFromDB_pos 0) zero_lt_one hγ
      (bernoulliInterfererProb_zero_onlyFirstPUActiveConfig 5)
      (fun Θ hΘ hne ↦ bernoulliInterfererProb_zero_of_mem_firstPUActiveConfigs_ne hΘ hne)
  · exact multiPUFalseAlarmProb_zero_interferer_eq_singlePUFalseAlarmProb 5 m b 1 γ
      (bernoulliInterfererProb_zero_allIdleConfig 5)
      (fun Θ hΘ ↦ bernoulliInterfererProb_zero_of_mem_interfererOnlyConfigs hΘ)

/-! ### Section 4: Section IV Analytical Monotonicity and Interference Degradation -/

private lemma condEnergyCDF_strictAntiOn_var {N_s : ℕ} (hN : 1 ≤ N_s) {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (fun y : ℝ ↦ condEnergyCDF N_s y γ) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  dsimp only
  have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
  rw [condEnergyCDF_eq_regularizedGamma, condEnergyCDF_eq_regularizedGamma]
  refine TauCeti.strictMonoOn_regularizedGamma hNpos
    (div_nonneg (mul_nonneg hNpos.le hγ.le) (by linarith [hy₂.out]))
    (div_nonneg (mul_nonneg hNpos.le hγ.le) (by linarith [hy₁.out])) ?_
  exact div_lt_div_of_pos_left (mul_pos hNpos hγ) (by linarith [hy₁.out]) (by linarith [hy₁.out])

private lemma shiftedGammaModePDF_rescale_eq (b c t : ℝ) {m : ℕ} (hm : 1 ≤ m) (hb : 0 < b) :
    shiftedGammaModePDF b c m (b * t + c) * b =
      t ^ (m - 1) / ((m - 1).factorial : ℝ) * Real.exp (-t) := by
  rw [shiftedGammaModePDF_def, add_sub_cancel_right, mul_pow,
    show -(b * t) / b = -t by field_simp [hb.ne']]
  have hpow : b ^ (m - 1) * b = b ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, pow_succ]
  rw [← hpow]
  field_simp [hb.ne']

private lemma singlePUDetectionProb_eq_unit_integral {N_s m : ℕ} (hN : 1 ≤ N_s) (hm : 1 ≤ m)
    {d : ℝ} (ξ : ℝ) {σ_h_sq σ_s_sq σ_w_sq γ : ℝ} (hd : 0 < d) (hσh : 0 < σ_h_sq)
    (hσs : 0 < σ_s_sq) (hσw : 0 < σ_w_sq) (hγ : 0 ≤ γ) :
    let b₀ := activePUScale (m : ℝ) d ξ σ_h_sq σ_s_sq
    let c := noiseHalfVariance σ_w_sq
    singlePUDetectionProb N_s m d ξ σ_h_sq σ_s_sq σ_w_sq γ =
      1 - ∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₀ * t + c) γ *
        shiftedGammaModePDF 1 0 m t := by
  intro b₀ c
  have hb₀ : 0 < b₀ := activePUScale_pos ξ (Nat.cast_pos.mpr hm) hd hσh hσs
  have hsingle := singlePUDetectionProb_eq_one_sub_unconditionalEnergyCDF hN hm ξ hd hσh hσs hσw hγ
  rw [hsingle, unconditionalEnergyCDF_def]
  congr 1
  simp_rw [nakagamiSumShiftedPDF_single hm]
  have hshift :
      (∫ y in Ioi c, condEnergyCDF N_s y γ * shiftedGammaModePDF b₀ c m y) =
        ∫ u in Ioi (0 : ℝ), condEnergyCDF N_s (u + c) γ * shiftedGammaModePDF b₀ c m (u + c) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hind :
        (Ioi (0 : ℝ)).indicator
            (fun u ↦ condEnergyCDF N_s (u + c) γ * shiftedGammaModePDF b₀ c m (u + c)) =
          fun u ↦ (Ioi c).indicator
            (fun y ↦ condEnergyCDF N_s y γ * shiftedGammaModePDF b₀ c m y) (u + c) := by
      ext u
      by_cases hu : (0 : ℝ) < u
      · rw [indicator_of_mem (mem_Ioi.mpr hu), indicator_of_mem (mem_Ioi.mpr (by linarith))]
      · rw [indicator_of_notMem hu, indicator_of_notMem (by simp [mem_Ioi]; linarith)]
    rw [hind]
    exact (integral_add_right_eq_self _ c).symm
  rw [hshift]
  have hscale :
      (∫ u in Ioi (0 : ℝ), condEnergyCDF N_s (u + c) γ * shiftedGammaModePDF b₀ c m (u + c)) =
        b₀ * ∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₀ * t + c) γ *
          shiftedGammaModePDF b₀ c m (b₀ * t + c) := by
    have hcomp := integral_comp_mul_left_Ioi'
      (fun u ↦ condEnergyCDF N_s (u + c) γ * shiftedGammaModePDF b₀ c m (u + c)) 0 hb₀
    simpa [smul_eq_mul, mul_zero] using hcomp.symm
  rw [hscale, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hpdf1 : shiftedGammaModePDF 1 0 m t =
      t ^ (m - 1) / ((m - 1).factorial : ℝ) * Real.exp (-t) := by
    rw [shiftedGammaModePDF_def]
    simp
  rw [hpdf1, ← shiftedGammaModePDF_rescale_eq b₀ c t hm hb₀]
  ring

/-- **Section IV Fig. 1 SNR monotonicity**: for fixed integer sample count `1 ≤ N_s`, Nakagami
shape factor `1 ≤ m`, noise variance `0 < σ_w_sq`, and strictly positive detector threshold
`0 < γ` (equivalently, fixed false-alarm probability `singlePUFalseAlarmProb N_s σ_w_sq γ`),
`singlePUDetectionProb` strictly increases with the average received PU power
`σ_h_sq * d ^ (-ξ) * σ_s_sq` (hence with SNR). -/
theorem singlePUDetectionProb_lt_strictMono_power {N_s m : ℕ} (hN : 1 ≤ N_s) (hm : 1 ≤ m)
    {d₁ d₂ : ℝ} (ξ₁ ξ₂ : ℝ) {σ_h_sq₁ σ_h_sq₂ σ_s_sq₁ σ_s_sq₂ σ_w_sq γ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hσh₁ : 0 < σ_h_sq₁) (hσh₂ : 0 < σ_h_sq₂)
    (hσs₁ : 0 < σ_s_sq₁) (hσs₂ : 0 < σ_s_sq₂) (hσw : 0 < σ_w_sq) (hγ : 0 < γ)
    (hpower : σ_h_sq₁ * d₁ ^ (-ξ₁) * σ_s_sq₁ < σ_h_sq₂ * d₂ ^ (-ξ₂) * σ_s_sq₂) :
    singlePUDetectionProb N_s m d₁ ξ₁ σ_h_sq₁ σ_s_sq₁ σ_w_sq γ <
      singlePUDetectionProb N_s m d₂ ξ₂ σ_h_sq₂ σ_s_sq₂ σ_w_sq γ := by
  let b₁ := activePUScale (m : ℝ) d₁ ξ₁ σ_h_sq₁ σ_s_sq₁
  let b₂ := activePUScale (m : ℝ) d₂ ξ₂ σ_h_sq₂ σ_s_sq₂
  let c := noiseHalfVariance σ_w_sq
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb₁ : 0 < b₁ := activePUScale_pos ξ₁ hm_pos hd₁ hσh₁ hσs₁
  have hb₂ : 0 < b₂ := activePUScale_pos ξ₂ hm_pos hd₂ hσh₂ hσs₂
  have hb_lt : b₁ < b₂ := by
    dsimp only [b₁, b₂]
    rw [activePUScale_def, activePUScale_def]
    have hmul :
        d₁ ^ (-ξ₁) * σ_h_sq₁ * σ_s_sq₁ < d₂ ^ (-ξ₂) * σ_h_sq₂ * σ_s_sq₂ := by
      linarith
    exact div_lt_div_of_pos_right hmul (by positivity)
  have hc_pos : 0 < c := noiseHalfVariance_pos hσw
  rw [singlePUDetectionProb_eq_unit_integral hN hm ξ₁ hd₁ hσh₁ hσs₁ hσw hγ.le,
    singlePUDetectionProb_eq_unit_integral hN hm ξ₂ hd₂ hσh₂ hσs₂ hσw hγ.le]
  have hint_pdf : IntegrableOn (shiftedGammaModePDF 1 0 m) (Ioi 0) :=
    integrableOn_shiftedGammaModePDF hm zero_lt_one
  have hint_prod (b : ℝ) :
      IntegrableOn (fun t : ℝ ↦ condEnergyCDF N_s (b * t + c) γ * shiftedGammaModePDF 1 0 m t)
        (Ioi 0) := by
    refine hint_pdf.mono' ?_ ?_
    · have hmeas_cdf : Measurable (fun t : ℝ ↦ condEnergyCDF N_s (b * t + c) γ) := by
        simp_rw [condEnergyCDF_def]
        exact (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk (measurable_const.div
            (measurable_const.mul ((measurable_const.mul measurable_id).add measurable_const)))))
          |>.div_const _
      have hmeas_pdf : Measurable (shiftedGammaModePDF 1 0 m) := by
        rw [show shiftedGammaModePDF 1 0 m = fun t ↦ shiftedGammaModePDF 1 0 m t from rfl]
        simp_rw [shiftedGammaModePDF_def]
        fun_prop
      exact (hmeas_cdf.mul hmeas_pdf).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hpdf := shiftedGammaModePDF_nonneg zero_lt_one ht.le m
      rw [Real.norm_of_nonneg (mul_nonneg (condEnergyCDF_nonneg N_s _ γ) hpdf)]
      calc
        condEnergyCDF N_s (b * t + c) γ * shiftedGammaModePDF 1 0 m t ≤
            1 * shiftedGammaModePDF 1 0 m t :=
          mul_le_mul_of_nonneg_right (condEnergyCDF_le_one N_s _ γ) hpdf
        _ = shiftedGammaModePDF 1 0 m t := one_mul _
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      condEnergyCDF N_s (b₂ * t + c) γ < condEnergyCDF N_s (b₁ * t + c) γ :=
    condEnergyCDF_strictAntiOn_var hN hγ
      (add_pos (mul_pos hb₁ ht) hc_pos) (add_pos (mul_pos hb₂ ht) hc_pos)
      (by nlinarith [ht.out])
  let g : ℝ → ℝ := fun t ↦
    (condEnergyCDF N_s (b₁ * t + c) γ - condEnergyCDF N_s (b₂ * t + c) γ) *
      shiftedGammaModePDF 1 0 m t
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hsub : g = (fun t ↦ condEnergyCDF N_s (b₁ * t + c) γ * shiftedGammaModePDF 1 0 m t) -
        fun t ↦ condEnergyCDF N_s (b₂ * t + c) γ * shiftedGammaModePDF 1 0 m t := by
      ext t; dsimp [g]; ring
    rw [hsub]
    exact (hint_prod b₁).sub (hint_prod b₂)
  have hg_eq :
      (∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₁ * t + c) γ * shiftedGammaModePDF 1 0 m t) -
        (∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₂ * t + c) γ * shiftedGammaModePDF 1 0 m t) =
          ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_sub (hint_prod b₁) (hint_prod b₂)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g]; ring
  have hnonneg :
      0 ≤ (∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₁ * t + c) γ * shiftedGammaModePDF 1 0 m t) -
        ∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₂ * t + c) γ * shiftedGammaModePDF 1 0 m t := by
    rw [hg_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (sub_nonneg.mpr (hpoint t ht).le) (shiftedGammaModePDF_nonneg zero_lt_one ht.le m)
  have hne :
      (∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₁ * t + c) γ * shiftedGammaModePDF 1 0 m t) -
        (∫ t in Ioi (0 : ℝ), condEnergyCDF N_s (b₂ * t + c) γ * shiftedGammaModePDF 1 0 m t) ≠
          0 := by
    intro h0
    rw [hg_eq] at h0
    rw [integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (sub_nonneg.mpr (hpoint t ht).le)
          (shiftedGammaModePDF_nonneg zero_lt_one ht.le m))
      hg_int] at h0
    have hpdf_ae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), shiftedGammaModePDF 1 0 m t = 0 := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with t ht_eq ht_mem
      dsimp only [Pi.zero_apply, g] at ht_eq
      exact (mul_eq_zero.mp ht_eq).resolve_left (sub_pos.mpr (hpoint t ht_mem)).ne'
    have h1 := integral_Ioi_shiftedGammaModePDF (b_i := 1) (c := 0) hm zero_lt_one
    rw [integral_eq_zero_of_ae hpdf_ae] at h1
    norm_num at h1
  linarith [lt_of_le_of_ne hnonneg hne.symm]

private lemma one_sub_groupedCDF_gt_singlePUFalseAlarmProb {L N_s : ℕ} (hL : 0 < L)
    (hN : 1 ≤ N_s) {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 < γ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ <
      1 - unconditionalEnergyCDFGrouped N_s a b (noiseHalfVariance σ_w_sq) γ := by
  let c := noiseHalfVariance σ_w_sq
  have hc : 0 < c := noiseHalfVariance_pos hσw
  rw [singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hγ.le]
  have hint1 : IntegrableOn (nakagamiSumGroupedPDF a b c) (Ioi c) :=
    integrableOn_nakagamiSumGroupedPDF a hb c
  have hint2 :
      IntegrableOn (fun y : ℝ ↦ condEnergyCDF N_s y γ * nakagamiSumGroupedPDF a b c y) (Ioi c) := by
    refine hint1.mono' ?_ ?_
    · have hmeas_cdf : Measurable (fun y : ℝ ↦ condEnergyCDF N_s y γ) := by
        simp_rw [condEnergyCDF_def]
        exact (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk
            (measurable_const.div (measurable_const.mul measurable_id)))).div_const _
      have hmeas_pdf : Measurable (nakagamiSumGroupedPDF a b c) := by
        rw [show nakagamiSumGroupedPDF a b c = fun y ↦ nakagamiSumGroupedPDF a b c y from rfl]
        simp_rw [nakagamiSumGroupedPDF_def, shiftedGammaModePDF_def]
        fun_prop
      exact (hmeas_cdf.mul hmeas_pdf).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : c < y)
      have hpdf := nakagamiSumGroupedPDF_nonneg ha hb hy.le
      rw [Real.norm_of_nonneg (mul_nonneg (condEnergyCDF_nonneg N_s y γ) hpdf)]
      calc
        condEnergyCDF N_s y γ * nakagamiSumGroupedPDF a b c y ≤
            1 * nakagamiSumGroupedPDF a b c y :=
          mul_le_mul_of_nonneg_right (condEnergyCDF_le_one N_s y γ) hpdf
        _ = nakagamiSumGroupedPDF a b c y := one_mul _
  have hpoint (y : ℝ) (hy : y ∈ Ioi c) : condEnergyCDF N_s y γ < condEnergyCDF N_s c γ :=
    condEnergyCDF_strictAntiOn_var hN hγ hc (hc.trans hy.out) hy.out
  let g : ℝ → ℝ := fun y ↦
    (condEnergyCDF N_s c γ - condEnergyCDF N_s y γ) * nakagamiSumGroupedPDF a b c y
  have hg_int : IntegrableOn g (Ioi c) := by
    have hsub : g = (fun y ↦ nakagamiSumGroupedPDF a b c y * condEnergyCDF N_s c γ) -
        fun y ↦ condEnergyCDF N_s y γ * nakagamiSumGroupedPDF a b c y := by
      ext y; dsimp [g]; ring
    rw [hsub]
    exact (hint1.mul_const _).sub hint2
  have hdiff_eq :
      condEnergyCDF N_s c γ - unconditionalEnergyCDFGrouped N_s a b c γ =
        ∫ y in Ioi c, g y := by
    rw [← one_mul (condEnergyCDF N_s c γ), ← integral_Ioi_nakagamiSumGroupedPDF hL ha hb c,
      ← integral_mul_const, unconditionalEnergyCDFGrouped_def,
      ← integral_sub (hint1.mul_const _) hint2]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [g]; ring
  have hsub_nonneg :
      0 ≤ condEnergyCDF N_s c γ - unconditionalEnergyCDFGrouped N_s a b c γ := by
    rw [hdiff_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (sub_nonneg.mpr (hpoint y hy).le) (nakagamiSumGroupedPDF_nonneg ha hb hy.out.le)
  have hne : condEnergyCDF N_s c γ - unconditionalEnergyCDFGrouped N_s a b c γ ≠ 0 := by
    intro h0
    rw [hdiff_eq] at h0
    rw [integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (hpoint y hy).le)
          (nakagamiSumGroupedPDF_nonneg ha hb hy.out.le))
      hg_int] at h0
    have hpdf_ae : ∀ᵐ y ∂volume.restrict (Ioi c), nakagamiSumGroupedPDF a b c y = 0 := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with y hy_eq hy_mem
      dsimp only [Pi.zero_apply, g] at hy_eq
      exact (mul_eq_zero.mp hy_eq).resolve_left (sub_pos.mpr (hpoint y hy_mem)).ne'
    have h1 := integral_Ioi_nakagamiSumGroupedPDF hL ha hb c
    rw [integral_eq_zero_of_ae hpdf_ae] at h1
    norm_num at h1
  linarith [lt_of_le_of_ne hsub_nonneg hne.symm]

private lemma groupedCDF_strictMonoOn_threshold {L N_s : ℕ} (hL : 0 < L) (hN : 1 ≤ N_s)
    {a : Fin L → ℕ} (ha : ∀ i, 1 ≤ a i) {b : Fin L → ℝ} (hb : ∀ i, 0 < b i)
    {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (unconditionalEnergyCDFGrouped N_s a b c) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hint (x : ℝ) :
      IntegrableOn (fun y : ℝ ↦ condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y) (Ioi c) := by
    refine (integrableOn_nakagamiSumGroupedPDF a hb c).mono' ?_ ?_
    · have hmeas_cdf : Measurable (fun y : ℝ ↦ condEnergyCDF N_s y x) := by
        simp_rw [condEnergyCDF_def]
        exact (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk
            (measurable_const.div (measurable_const.mul measurable_id)))).div_const _
      have hmeas_pdf : Measurable (nakagamiSumGroupedPDF a b c) := by
        rw [show nakagamiSumGroupedPDF a b c = fun y ↦ nakagamiSumGroupedPDF a b c y from rfl]
        simp_rw [nakagamiSumGroupedPDF_def, shiftedGammaModePDF_def]
        fun_prop
      exact (hmeas_cdf.mul hmeas_pdf).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : c < y)
      have hpdf := nakagamiSumGroupedPDF_nonneg ha hb hy.le
      rw [Real.norm_of_nonneg (mul_nonneg (condEnergyCDF_nonneg N_s y x) hpdf)]
      calc
        condEnergyCDF N_s y x * nakagamiSumGroupedPDF a b c y ≤
            1 * nakagamiSumGroupedPDF a b c y :=
          mul_le_mul_of_nonneg_right (condEnergyCDF_le_one N_s y x) hpdf
        _ = nakagamiSumGroupedPDF a b c y := one_mul _
  have hpoint (y : ℝ) (hy : y ∈ Ioi c) : condEnergyCDF N_s y x₁ < condEnergyCDF N_s y x₂ := by
    have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
    have hypos := hc.trans hy.out
    rw [condEnergyCDF_eq_regularizedGamma, condEnergyCDF_eq_regularizedGamma]
    exact TauCeti.strictMonoOn_regularizedGamma hNpos
      (div_nonneg (mul_nonneg hNpos.le hx₁) (by linarith))
      (div_nonneg (mul_nonneg hNpos.le hx₂) (by linarith))
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hNpos) (by linarith))
  let g : ℝ → ℝ := fun y ↦
    (condEnergyCDF N_s y x₂ - condEnergyCDF N_s y x₁) * nakagamiSumGroupedPDF a b c y
  have hg_int : IntegrableOn g (Ioi c) := by
    have hsub : g = (fun y ↦ condEnergyCDF N_s y x₂ * nakagamiSumGroupedPDF a b c y) -
        fun y ↦ condEnergyCDF N_s y x₁ * nakagamiSumGroupedPDF a b c y := by
      ext y; dsimp [g]; ring
    rw [hsub]
    exact (hint x₂).sub (hint x₁)
  have hdiff_eq :
      unconditionalEnergyCDFGrouped N_s a b c x₂ - unconditionalEnergyCDFGrouped N_s a b c x₁ =
        ∫ y in Ioi c, g y := by
    rw [unconditionalEnergyCDFGrouped_def, unconditionalEnergyCDFGrouped_def,
      ← integral_sub (hint x₂) (hint x₁)]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp [g]; ring
  have hnonneg :
      0 ≤ unconditionalEnergyCDFGrouped N_s a b c x₂ -
        unconditionalEnergyCDFGrouped N_s a b c x₁ := by
    rw [hdiff_eq]
    exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (sub_nonneg.mpr (hpoint y hy).le) (nakagamiSumGroupedPDF_nonneg ha hb hy.out.le)
  have hne :
      unconditionalEnergyCDFGrouped N_s a b c x₂ -
        unconditionalEnergyCDFGrouped N_s a b c x₁ ≠ 0 := by
    intro h0
    rw [hdiff_eq] at h0
    rw [integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (sub_nonneg.mpr (hpoint y hy).le)
          (nakagamiSumGroupedPDF_nonneg ha hb hy.out.le))
      hg_int] at h0
    have hpdf_ae : ∀ᵐ y ∂volume.restrict (Ioi c), nakagamiSumGroupedPDF a b c y = 0 := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioi] with y hy_eq hy_mem
      dsimp only [Pi.zero_apply, g] at hy_eq
      exact (mul_eq_zero.mp hy_eq).resolve_left (sub_pos.mpr (hpoint y hy_mem)).ne'
    have h1 := integral_Ioi_nakagamiSumGroupedPDF hL ha hb c
    rw [integral_eq_zero_of_ae hpdf_ae] at h1
    norm_num at h1
  exact lt_of_sub_pos (lt_of_le_of_ne hnonneg hne.symm)

/-- **Threshold monotonicity of `multiPUFalseAlarmProb`**: for `1 ≤ N_s`, `∀ i, 1 ≤ m i`,
`∀ i, 0 < b i`, `0 < σ_w_sq`, and any nonnegative weights `Pr` positive on at least one idle-PU-0
configuration, `γ ↦ multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ` is strictly decreasing on
`[0, ∞)`. -/
theorem multiPUFalseAlarmProb_strictAntiOn {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i)
    {σ_w_sq : ℝ} (hσw : 0 < σ_w_sq) {Pr : OccupancyConfig (M + 1) → ℝ}
    (hPr_nn : ∀ Θ, 0 ≤ Pr Θ) (hPr_pos : ∃ Θ : OccupancyConfig (M + 1), Θ 0 = false ∧ 0 < Pr Θ) :
    StrictAntiOn (multiPUFalseAlarmProb N_s m b σ_w_sq Pr) (Ici 0) := by
  intro x hx y hy hlt
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  rw [multiPUFalseAlarmProb_eq_sum_idleFirst hN m b hσw Pr hy0,
    multiPUFalseAlarmProb_eq_sum_idleFirst hN m b hσw Pr hx0]
  obtain ⟨Θ₀, hΘ₀_false, hΘ₀_pos⟩ := hPr_pos
  have hmem : Θ₀ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΘ₀_false⟩
  have hterm_le (Θ : OccupancyConfig (M + 1)) :
      Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ y) ≤
        Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ x) := by
    refine mul_le_mul_of_nonneg_left ?_ (hPr_nn Θ)
    by_cases hidle : Θ = allIdleConfig (M + 1)
    · subst hidle
      simp only [occupancyEnergyCDF_allIdleConfig]
      rw [← singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hx0,
        ← singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hy0]
      have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
      rw [singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hx0,
        singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw hy0,
        condEnergyCDF_eq_regularizedGamma, condEnergyCDF_eq_regularizedGamma,
        ← Real.regularizedUpperGamma_eq_one_sub hNpos,
        ← Real.regularizedUpperGamma_eq_one_sub hNpos, noiseHalfVariance_def,
        show (N_s : ℝ) * x / (2 * (σ_w_sq / 2)) = (N_s : ℝ) * x / σ_w_sq by ring,
        show (N_s : ℝ) * y / (2 * (σ_w_sq / 2)) = (N_s : ℝ) * y / σ_w_sq by ring]
      exact (Real.strictAntiOn_regularizedUpperGamma hNpos
        (div_nonneg (mul_nonneg hNpos.le hx0) hσw.le)
        (div_nonneg (mul_nonneg hNpos.le hy0) hσw.le)
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hNpos) hσw)).le
    · rw [occupancyEnergyCDF_of_ne_allIdleConfig _ _ _ _ hidle,
        occupancyEnergyCDF_of_ne_allIdleConfig _ _ _ _ hidle]
      exact sub_le_sub_left
        (groupedCDF_strictMonoOn_threshold (activePUCount_pos_iff.mpr hidle) hN
          (one_le_activePUParam Θ hm) (activePUParam_pos Θ hb)
          (noiseHalfVariance_pos hσw) hx hy hlt).le 1
  refine Finset.sum_lt_sum (fun Θ _ ↦ hterm_le Θ) ⟨Θ₀, hmem, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ hΘ₀_pos
  by_cases hidle : Θ₀ = allIdleConfig (M + 1)
  · subst hidle
    simp only [occupancyEnergyCDF_allIdleConfig]
    have hNpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hN
    rw [condEnergyCDF_eq_regularizedGamma, condEnergyCDF_eq_regularizedGamma]
    have hlt_gam := TauCeti.strictMonoOn_regularizedGamma hNpos
      (div_nonneg (mul_nonneg hNpos.le hx0)
        (mul_pos zero_lt_two (noiseHalfVariance_pos hσw)).le)
      (div_nonneg (mul_nonneg hNpos.le hy0)
        (mul_pos zero_lt_two (noiseHalfVariance_pos hσw)).le)
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hNpos)
        (mul_pos zero_lt_two (noiseHalfVariance_pos hσw)))
    linarith
  · rw [occupancyEnergyCDF_of_ne_allIdleConfig _ _ _ _ hidle,
      occupancyEnergyCDF_of_ne_allIdleConfig _ _ _ _ hidle]
    exact sub_lt_sub_left
      (groupedCDF_strictMonoOn_threshold (activePUCount_pos_iff.mpr hidle) hN
        (one_le_activePUParam Θ₀ hm) (activePUParam_pos Θ₀ hb)
        (noiseHalfVariance_pos hσw) hx hy hlt) 1

/-- **Section IV false-alarm inflation by interfering primary users**: at any positive threshold
`0 < γ`, if `Pr` is a conditional occupancy distribution over `{Θ | Θ 0 = false}` placing strictly
positive weight on at least one interferer-active configuration `Θ ∈ interfererOnlyConfigs M`, then
`singlePUFalseAlarmProb N_s σ_w_sq γ < multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ`. -/
theorem singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb {M N_s : ℕ} (hN : 1 ≤ N_s)
    {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ} (hb : ∀ i, 0 < b i)
    {σ_w_sq γ : ℝ} (hσw : 0 < σ_w_sq) (hγ : 0 < γ) {Pr : OccupancyConfig (M + 1) → ℝ}
    (hPr_nn : ∀ Θ, 0 ≤ Pr Θ)
    (hPr_sum : ∑ Θ ∈ Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false),
      Pr Θ = 1)
    (hPr_int : ∃ Θ ∈ interfererOnlyConfigs M, 0 < Pr Θ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ < multiPUFalseAlarmProb N_s m b σ_w_sq Pr γ := by
  let S₀ := Finset.univ.filter (fun Θ : OccupancyConfig (M + 1) ↦ Θ 0 = false)
  have hsingle :
      singlePUFalseAlarmProb N_s σ_w_sq γ =
        ∑ Θ ∈ S₀, Pr Θ * singlePUFalseAlarmProb N_s σ_w_sq γ := by
    rw [← Finset.sum_mul, hPr_sum, one_mul]
  rw [hsingle, multiPUFalseAlarmProb_eq_sum_idleFirst hN m b hσw Pr hγ.le]
  obtain ⟨Θ₀, hΘ₀_mem, hΘ₀_pos⟩ := hPr_int
  have hΘ₀_S₀ : Θ₀ ∈ S₀ := by
    dsimp only [S₀]
    rw [← union_interfererOnlyConfigs_singleton_allIdleConfig M]
    exact Finset.mem_union_left _ hΘ₀_mem
  have hle (Θ : OccupancyConfig (M + 1)) (hΘ : Θ ∈ S₀) :
      Pr Θ * singlePUFalseAlarmProb N_s σ_w_sq γ ≤
        Pr Θ * (1 - occupancyEnergyCDF N_s m b (noiseHalfVariance σ_w_sq) Θ γ) := by
    refine mul_le_mul_of_nonneg_left ?_ (hPr_nn Θ)
    by_cases hidle : Θ = allIdleConfig (M + 1)
    · subst hidle
      rw [occupancyEnergyCDF_allIdleConfig, singlePUFalseAlarmProb_eq_one_sub_condEnergyCDF hN hσw
        hγ.le]
    · rw [occupancyEnergyCDF_of_ne_allIdleConfig _ _ _ _ hidle]
      exact (one_sub_groupedCDF_gt_singlePUFalseAlarmProb (activePUCount_pos_iff.mpr hidle) hN
        (one_le_activePUParam Θ hm) (activePUParam_pos Θ hb) hσw hγ).le
  refine Finset.sum_lt_sum hle ⟨Θ₀, hΘ₀_S₀, ?_⟩
  refine mul_lt_mul_of_pos_left ?_ hΘ₀_pos
  have hne_idle : Θ₀ ≠ allIdleConfig (M + 1) :=
    activePUs_nonempty_iff.mp (activePUs_nonempty_of_mem_interfererOnlyConfigs hΘ₀_mem)
  rw [occupancyEnergyCDF_of_ne_allIdleConfig _ _ _ _ hne_idle]
  exact one_sub_groupedCDF_gt_singlePUFalseAlarmProb (activePUCount_pos_iff.mpr hne_idle) hN
    (one_le_activePUParam Θ₀ hm) (activePUParam_pos Θ₀ hb) hσw hγ

/-- **Section IV Bernoulli-$p$ false-alarm inflation**: for `1 ≤ M` interfering primary users with
strictly positive Bernoulli activity probability `0 < p ≤ 1` and `0 < γ`,
`singlePUFalseAlarmProb N_s σ_w_sq γ <
multiPUFalseAlarmProb N_s m b σ_w_sq (bernoulliInterfererProb M p) γ`. -/
theorem singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb_bernoulli {M N_s : ℕ} (hM : 1 ≤ M)
    (hN : 1 ≤ N_s) {m : Fin (M + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) {b : Fin (M + 1) → ℝ}
    (hb : ∀ i, 0 < b i) {σ_w_sq p γ : ℝ} (hσw : 0 < σ_w_sq) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hγ : 0 < γ) :
    singlePUFalseAlarmProb N_s σ_w_sq γ <
      multiPUFalseAlarmProb N_s m b σ_w_sq (bernoulliInterfererProb M p) γ := by
  let Θ₁ : OccupancyConfig (M + 1) := fun i ↦ decide (i ≠ 0)
  have h0 : Θ₁ 0 = false := by simp [Θ₁]
  have h1 : (⟨1, Nat.succ_lt_succ hM⟩ : Fin (M + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have h1_true : Θ₁ ⟨1, Nat.succ_lt_succ hM⟩ = true := by
    simp [Θ₁, h1]
  have hΘ₁_int : Θ₁ ∈ interfererOnlyConfigs M :=
    mem_interfererOnlyConfigs_iff_exists.mpr ⟨h0, ⟨1, Nat.succ_lt_succ hM⟩, h1, h1_true⟩
  have hcnt : activeInterfererCount Θ₁ = M := by
    rw [activeInterfererCount_def]
    have hfilt : (Finset.univ.filter fun j : Fin M ↦ Θ₁ j.succ = true) = Finset.univ := by
      ext j
      simp [Θ₁, Fin.succ_ne_zero]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < bernoulliInterfererProb M p Θ₁ := by
    rw [bernoulliInterfererProb_def, hcnt, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos hp0 M
  exact singlePUFalseAlarmProb_lt_multiPUFalseAlarmProb hN hm hb hσw hγ
    (bernoulliInterfererProb_nonneg M hp0.le hp1) (sum_idleFirst_bernoulliInterfererProb M p)
    ⟨Θ₁, hΘ₁_int, hpos⟩

end Papers.arxiv_1803_09085

end
