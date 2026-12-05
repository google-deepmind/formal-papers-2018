module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mutaz Y. Melhem, Laszlo B. Kish, "A
   Static-Loop-Current Attack against the KLJN Secure Key Exchange System", arXiv:1806.05596,
   https://arxiv.org/abs/1806.05596. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_1806_05596.Defs
public import Papers.arxiv_1806_05596.IdealKLJN
public import Papers.arxiv_1806_05596.LoopCurrentCircuit
public import Papers.arxiv_1806_05596.ThresholdAttack
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Johnson-Noise Scaling, Perfect-Security Asymptotics, Defenses, and Physical Witnesses

This module formalizes Sections 3 and 4 (Equation (18) and Defense Techniques i–iii) of
`arXiv:1806.05596`, together with concrete non-degenerate joint non-vacuity witnesses:

* **Equation (18) (`wireEffectiveNoise_eq_const_mul_sqrt_temp_bandwidth`)**: Johnson-noise effective
  voltage scaling `U_eff ∝ √(T * Δf)` with explicit dependence on temperature `T` and bandwidth
  `B_W`.
* **High-temperature security limit (Section 3 and Section 4(ii))**: as `T → ∞`, `exceedanceProb`,
  odd-sample `bitGuessSuccessProb`, and tie-broken `bitGuessSuccessProbTieBreak` all converge to the
  perfect-security limit `1 / 2` (`tendsto_exceedanceProb_temperature`,
  `tendsto_bitGuessSuccessProbTieBreak_temperature`, `tendsto_bitGuessSuccessProb_odd_temperature`).
* **High-bandwidth security limit (Section 4(iii))**: analogous convergence to `1 / 2` as
  `B_W → ∞` (`tendsto_exceedanceProb_bandwidth`, `tendsto_bitGuessSuccessProbTieBreak_bandwidth`,
  `tendsto_bitGuessSuccessProb_odd_bandwidth`).
* **DC-cancellation defense (Section 4(i))**: `wireVoltageDC_LH_eq_HL_iff` proves that Bob's
  compensating DC source eliminates the `LH`/`HL` wire DC gap if and only if `uB_DC = uA_DC`,
  inducing exact equality of the `LH` and `HL` Gaussian wire-voltage laws
  (`wireVoltage_LH_eq_HL_law_of_compensated`), zero statistical distance between Eve's discrete
  threshold samples (`dist_iid_coin_zero_eq_zero`), and exact `1 / 2` guessing probability
  under `uDC = 0`.
* **Joint non-vacuity witnesses**: `section3Params`, `nonvacuity_circuit_realization` on
  `ℝ × ℝ` with independent Gaussian thermal sources, and `nonvacuity_infinite_round_attack` on
  `Measure.infinitePi` realizing Equation (15) with strict attack advantage `> 1 / 2` at Section 3's
  physical values (`R_L = 1 kΩ`, `R_H = 10 kΩ`, `U_DC = 0.1 V`, `Δf = 1 MHz`, `T = 10^9 K`,
  `N = 201`).
-/

public section

noncomputable section

namespace Papers.arxiv_1806_05596

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Function NNReal Topology unitInterval

/-! ### Equation (18): Johnson-Nyquist temperature and bandwidth scaling -/

/-- Johnson-Nyquist RMS wire-noise scaling `U_ACw = C * √(T * B_W)`. -/
theorem wireNoiseRMS_eq_const_mul_sqrt_temp_bandwidth (p : KLJNParams) :
    p.wireNoiseRMS =
      √(4 * p.boltzmannK * (p.rL * p.rH / (p.rL + p.rH))) *
        √(p.temperature * p.bandwidth) := by
  have hK := p.boltzmannK_pos.le
  have hL := p.rL_pos.le
  have hH := p.rH_pos.le
  have hsum := p.rL_add_rH_pos.le
  rw [p.wireNoiseRMS_eq, ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

/-- Equation (18): Gaussian tail scale `U_eff = √2 * U_ACw` satisfies `U_eff ∝ √(T * Δf)` with an
explicit temperature- and bandwidth-independent proportionality constant. -/
theorem wireEffectiveNoise_eq_const_mul_sqrt_temp_bandwidth (p : KLJNParams) :
    p.wireEffectiveNoise =
      √(8 * p.boltzmannK * (p.rL * p.rH / (p.rL + p.rH))) *
        √(p.temperature * p.bandwidth) := by
  have hK := p.boltzmannK_pos.le
  have hL := p.rL_pos.le
  have hH := p.rH_pos.le
  have hsum := p.rL_add_rH_pos.le
  rw [p.wireEffectiveNoise_eq, p.wireNoiseRMS_eq, ← Real.sqrt_mul zero_le_two,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  ring

theorem wireEffectiveNoise_withTemperature (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemperature T hT).wireEffectiveNoise =
      √(8 * p.boltzmannK * p.bandwidth * (p.rL * p.rH / (p.rL + p.rH))) * √T := by
  have hK := p.boltzmannK_pos.le
  have hB := p.bandwidth_pos.le
  have hL := p.rL_pos.le
  have hH := p.rH_pos.le
  have hsum := p.rL_add_rH_pos.le
  rw [wireEffectiveNoise_eq_const_mul_sqrt_temp_bandwidth,
    KLJNParams.withTemperature_boltzmannK, KLJNParams.withTemperature_rL,
    KLJNParams.withTemperature_rH, KLJNParams.withTemperature_temperature,
    KLJNParams.withTemperature_bandwidth, Real.sqrt_mul hT.le]
  have hsplit : √(8 * p.boltzmannK * p.bandwidth * (p.rL * p.rH / (p.rL + p.rH))) =
      √(8 * p.boltzmannK * (p.rL * p.rH / (p.rL + p.rH))) * √p.bandwidth := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hsplit]
  ring

theorem wireEffectiveNoise_withBandwidth (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) :
    (p.withBandwidth bw hbw).wireEffectiveNoise =
      √(8 * p.boltzmannK * p.temperature * (p.rL * p.rH / (p.rL + p.rH))) * √bw := by
  have hK := p.boltzmannK_pos.le
  have hT := p.temperature_pos.le
  have hL := p.rL_pos.le
  have hH := p.rH_pos.le
  have hsum := p.rL_add_rH_pos.le
  rw [wireEffectiveNoise_eq_const_mul_sqrt_temp_bandwidth,
    KLJNParams.withBandwidth_boltzmannK, KLJNParams.withBandwidth_rL,
    KLJNParams.withBandwidth_rH, KLJNParams.withBandwidth_temperature,
    KLJNParams.withBandwidth_bandwidth, Real.sqrt_mul hT]
  have hsplit : √(8 * p.boltzmannK * p.temperature * (p.rL * p.rH / (p.rL + p.rH))) =
      √(8 * p.boltzmannK * (p.rL * p.rH / (p.rL + p.rH))) * √p.temperature := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hsplit]
  ring

/-! ### High-temperature and high-bandwidth perfect-security limits (Sections 3 & 4(ii)–(iii)) -/

private def majorityPoly (N : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1) with N / 2 < k, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)

private def tiePoly (N : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1) with 2 * k = N, (N.choose k : ℝ) * q ^ k * (1 - q) ^ (N - k)

private theorem continuous_majorityPoly (N : ℕ) : Continuous (majorityPoly N) := by
  unfold majorityPoly
  fun_prop

private theorem continuous_tiePoly (N : ℕ) : Continuous (tiePoly N) := by
  unfold tiePoly
  fun_prop

private theorem bitGuessSuccessProb_eq_majorityPoly (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProb p uDC N = majorityPoly N (exceedanceProb p uDC .LH) :=
  bitGuessSuccessProb_eq_binomialSum p uDC N

private theorem bitGuessSuccessProbTieBreak_eq_poly (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProbTieBreak p uDC N =
      majorityPoly N (exceedanceProb p uDC .LH) +
        tiePoly N (exceedanceProb p uDC .LH) / 2 := by
  rw [bitGuessSuccessProbTieBreak_eq, bitGuessSuccessProb_eq_binomialSum,
    bitGuessTieProbAt_LH_eq_binomialSum]
  rfl

private theorem majorityPoly_half_odd (m : ℕ) (p : KLJNParams) :
    majorityPoly (2 * m + 1) (1 / 2) = 1 / 2 := by
  conv_lhs => rw [← exceedanceProb_zero p .LH, ← bitGuessSuccessProb_eq_majorityPoly]
  exact bitGuessSuccessProb_zero_odd p m

private theorem tieBreakPoly_half (N : ℕ) (p : KLJNParams) :
    majorityPoly N (1 / 2) + tiePoly N (1 / 2) / 2 = 1 / 2 := by
  conv_lhs => rw [← exceedanceProb_zero p .LH, ← bitGuessSuccessProbTieBreak_eq_poly]
  exact bitGuessSuccessProbTieBreak_zero p N

private theorem tendsto_sqrt_atTop_local : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(max b 0) ^ 2, fun x hx => ?_⟩
  exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)

private theorem tendsto_max_one_atTop : Tendsto (fun x : ℝ => max x 1) atTop atTop :=
  tendsto_atTop_mono (fun x => le_max_left x 1) tendsto_id

private theorem tendsto_erf_scale_atTop (Δ c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => 0.5 * (1 - TauCeti.Real.erf (Δ / (c * √(max x 1)))))
      atTop (𝓝 (1 / 2)) := by
  have hden : Tendsto (fun x : ℝ => c * √(max x 1)) atTop atTop :=
    (tendsto_sqrt_atTop_local.comp tendsto_max_one_atTop).const_mul_atTop hc
  have hquot : Tendsto (fun x : ℝ => Δ / (c * √(max x 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have herf :
      Tendsto (fun x : ℝ => TauCeti.Real.erf (Δ / (c * √(max x 1)))) atTop (𝓝 0) := by
    have hcomp := (TauCeti.Real.continuous_erf.continuousAt.tendsto).comp hquot
    simpa only [Function.comp_def, TauCeti.Real.erf_zero] using hcomp
  have hlim :
      Tendsto (fun x : ℝ => 0.5 * (1 - TauCeti.Real.erf (Δ / (c * √(max x 1)))))
        atTop (𝓝 (0.5 * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub herf)
  simpa only [show (0.5 : ℝ) * (1 - 0) = 1 / 2 by norm_num] using hlim

private theorem tendsto_tieBreak_of_tendsto_half (p : KLJNParams) (N : ℕ) {f : ℝ → KLJNParams}
    (uDC : ℝ)
    (hf : Tendsto (fun x : ℝ => exceedanceProb (f x) uDC .LH) atTop (𝓝 (1 / 2))) :
    Tendsto (fun x : ℝ => bitGuessSuccessProbTieBreak (f x) uDC N) atTop (𝓝 (1 / 2)) := by
  have hpoly : Continuous fun q : ℝ => majorityPoly N q + tiePoly N q / 2 :=
    (continuous_majorityPoly N).add ((continuous_tiePoly N).div_const 2)
  have hlim := (hpoly.continuousAt.tendsto).comp hf
  have hval : majorityPoly N (1 / 2) + tiePoly N (1 / 2) / 2 = 1 / 2 :=
    tieBreakPoly_half N p
  rw [hval] at hlim
  exact hlim.congr fun x => (bitGuessSuccessProbTieBreak_eq_poly (f x) uDC N).symm

private theorem tendsto_odd_of_tendsto_half (p : KLJNParams) (m : ℕ) {f : ℝ → KLJNParams}
    (uDC : ℝ)
    (hf : Tendsto (fun x : ℝ => exceedanceProb (f x) uDC .LH) atTop (𝓝 (1 / 2))) :
    Tendsto (fun x : ℝ => bitGuessSuccessProb (f x) uDC (2 * m + 1)) atTop (𝓝 (1 / 2)) := by
  have hlim := ((continuous_majorityPoly (2 * m + 1)).continuousAt.tendsto).comp hf
  rw [show majorityPoly (2 * m + 1) (1 / 2) = 1 / 2 from majorityPoly_half_odd m p] at hlim
  exact hlim.congr fun x => (bitGuessSuccessProb_eq_majorityPoly (f x) uDC (2 * m + 1)).symm

/-- High-temperature security limit (Section 3, line 211; Section 4(ii)): as temperature `T → ∞`,
the single-sample threshold exceedance probability converges to `1 / 2` for both `LH` and `HL`. -/
theorem tendsto_exceedanceProb_temperature (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    Tendsto
      (fun T : ℝ =>
        exceedanceProb
          (p.withTemperature (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right T 1)))
          uDC b)
      atTop (𝓝 (1 / 2)) := by
  let c : ℝ := √(8 * p.boltzmannK * p.bandwidth * (p.rL * p.rH / (p.rL + p.rH)))
  have hc : 0 < c := by
    have hK := p.boltzmannK_pos
    have hB := p.bandwidth_pos
    have hL := p.rL_pos
    have hH := p.rH_pos
    have hsum := p.rL_add_rH_pos
    exact Real.sqrt_pos.mpr (by positivity)
  have heq (T : ℝ) :
      exceedanceProb
          (p.withTemperature (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right T 1)))
          uDC b =
        0.5 * (1 - TauCeti.Real.erf
          ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / (c * √(max T 1)))) := by
    rw [exceedanceProb_eq_effectiveNoise, wireEffectiveNoise_withTemperature]
    have hDC :
        (p.withTemperature (max T 1)
          (lt_of_lt_of_le zero_lt_one (le_max_right T 1))).exchangeVoltageDC uDC b =
          p.exchangeVoltageDC uDC b := by
      cases b <;> simp [KLJNParams.uLH_eq, KLJNParams.uHL_eq]
    rw [hDC]
  exact (tendsto_erf_scale_atTop (KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) c hc).congr
    fun T => (heq T).symm

/-- As temperature `T → ∞`, Eve's tie-broken guessing probability converges to `1 / 2` for every
sample count `N`. -/
theorem tendsto_bitGuessSuccessProbTieBreak_temperature (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    Tendsto
      (fun T : ℝ =>
        bitGuessSuccessProbTieBreak
          (p.withTemperature (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right T 1)))
          uDC N)
      atTop (𝓝 (1 / 2)) :=
  tendsto_tieBreak_of_tendsto_half p N uDC (tendsto_exceedanceProb_temperature p uDC .LH)

/-- As temperature `T → ∞`, Eve's guessing probability at any odd sample count `2 * m + 1` converges
to `1 / 2`. -/
theorem tendsto_bitGuessSuccessProb_odd_temperature (p : KLJNParams) (uDC : ℝ) (m : ℕ) :
    Tendsto
      (fun T : ℝ =>
        bitGuessSuccessProb
          (p.withTemperature (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right T 1)))
          uDC (2 * m + 1))
      atTop (𝓝 (1 / 2)) :=
  tendsto_odd_of_tendsto_half p m uDC (tendsto_exceedanceProb_temperature p uDC .LH)

/-- Arbitrary positive temperature form of `tendsto_bitGuessSuccessProbTieBreak_temperature`:
for every tolerance `0 < ε`, sufficiently high temperature keeps Eve's tie-broken guessing
probability within `ε` of `1 / 2`. -/
theorem bitGuessSuccessProbTieBreak_close_to_half_of_large_temperature (p : KLJNParams)
    (uDC : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ (T : ℝ) (hT : 0 < T), T₀ ≤ T →
      |bitGuessSuccessProbTieBreak (p.withTemperature T hT) uDC N - 1 / 2| < ε := by
  have hev : ∀ᶠ T : ℝ in atTop,
      |bitGuessSuccessProbTieBreak
          (p.withTemperature (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right T 1)))
          uDC N - 1 / 2| < ε :=
    (Metric.tendsto_nhds.mp (tendsto_bitGuessSuccessProbTieBreak_temperature p uDC N)) ε hε
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  refine ⟨max T₁ 1, le_max_right _ _, fun T hT hTT => ?_⟩
  have h1 : 1 ≤ T := (le_max_right T₁ 1).trans hTT
  have hT_ge : T₁ ≤ T := (le_max_left T₁ 1).trans hTT
  have hbound := hT₁ T hT_ge
  have hparam : p.withTemperature (max T 1) (lt_of_lt_of_le zero_lt_one (le_max_right T 1)) =
      p.withTemperature T hT := by
    ext <;> simp [max_eq_left h1]
  rwa [hparam] at hbound

/-- High-bandwidth security limit (Section 4(iii)): as noise bandwidth `B_W → ∞`, the single-sample
threshold exceedance probability converges to `1 / 2` for both `LH` and `HL`. -/
theorem tendsto_exceedanceProb_bandwidth (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    Tendsto
      (fun bw : ℝ =>
        exceedanceProb
          (p.withBandwidth (max bw 1) (lt_of_lt_of_le zero_lt_one (le_max_right bw 1)))
          uDC b)
      atTop (𝓝 (1 / 2)) := by
  let c : ℝ := √(8 * p.boltzmannK * p.temperature * (p.rL * p.rH / (p.rL + p.rH)))
  have hc : 0 < c := by
    have hK := p.boltzmannK_pos
    have hT := p.temperature_pos
    have hL := p.rL_pos
    have hH := p.rH_pos
    have hsum := p.rL_add_rH_pos
    exact Real.sqrt_pos.mpr (by positivity)
  have heq (bw : ℝ) :
      exceedanceProb
          (p.withBandwidth (max bw 1) (lt_of_lt_of_le zero_lt_one (le_max_right bw 1)))
          uDC b =
        0.5 * (1 - TauCeti.Real.erf
          ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / (c * √(max bw 1)))) := by
    rw [exceedanceProb_eq_effectiveNoise, wireEffectiveNoise_withBandwidth]
    have hDC :
        (p.withBandwidth (max bw 1)
          (lt_of_lt_of_le zero_lt_one (le_max_right bw 1))).exchangeVoltageDC uDC b =
          p.exchangeVoltageDC uDC b := by
      cases b <;> simp [KLJNParams.uLH_eq, KLJNParams.uHL_eq]
    rw [hDC]
  exact (tendsto_erf_scale_atTop (KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) c hc).congr
    fun bw => (heq bw).symm

/-- As noise bandwidth `B_W → ∞`, Eve's tie-broken guessing probability converges to `1 / 2` for
every sample count `N`. -/
theorem tendsto_bitGuessSuccessProbTieBreak_bandwidth (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    Tendsto
      (fun bw : ℝ =>
        bitGuessSuccessProbTieBreak
          (p.withBandwidth (max bw 1) (lt_of_lt_of_le zero_lt_one (le_max_right bw 1)))
          uDC N)
      atTop (𝓝 (1 / 2)) :=
  tendsto_tieBreak_of_tendsto_half p N uDC (tendsto_exceedanceProb_bandwidth p uDC .LH)

/-- As noise bandwidth `B_W → ∞`, Eve's guessing probability at any odd sample count `2 * m + 1`
converges to `1 / 2`. -/
theorem tendsto_bitGuessSuccessProb_odd_bandwidth (p : KLJNParams) (uDC : ℝ) (m : ℕ) :
    Tendsto
      (fun bw : ℝ =>
        bitGuessSuccessProb
          (p.withBandwidth (max bw 1) (lt_of_lt_of_le zero_lt_one (le_max_right bw 1)))
          uDC (2 * m + 1))
      atTop (𝓝 (1 / 2)) :=
  tendsto_odd_of_tendsto_half p m uDC (tendsto_exceedanceProb_bandwidth p uDC .LH)

/-- Arbitrary positive bandwidth form of `tendsto_bitGuessSuccessProbTieBreak_bandwidth`. -/
theorem bitGuessSuccessProbTieBreak_close_to_half_of_large_bandwidth (p : KLJNParams)
    (uDC : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (bw : ℝ) (hbw : 0 < bw), B₀ ≤ bw →
      |bitGuessSuccessProbTieBreak (p.withBandwidth bw hbw) uDC N - 1 / 2| < ε := by
  have hev : ∀ᶠ bw : ℝ in atTop,
      |bitGuessSuccessProbTieBreak
          (p.withBandwidth (max bw 1) (lt_of_lt_of_le zero_lt_one (le_max_right bw 1)))
          uDC N - 1 / 2| < ε :=
    (Metric.tendsto_nhds.mp (tendsto_bitGuessSuccessProbTieBreak_bandwidth p uDC N)) ε hε
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp hev
  refine ⟨max B₁ 1, le_max_right _ _, fun bw hbw hBB => ?_⟩
  have h1 : 1 ≤ bw := (le_max_right B₁ 1).trans hBB
  have hB_ge : B₁ ≤ bw := (le_max_left B₁ 1).trans hBB
  have hbound := hB₁ bw hB_ge
  have hparam : p.withBandwidth (max bw 1) (lt_of_lt_of_le zero_lt_one (le_max_right bw 1)) =
      p.withBandwidth bw hbw := by
    ext <;> simp [max_eq_left h1]
  rwa [hparam] at hbound

/-! ### DC-cancellation defense (Section 4(i)) -/

/-- Exact DC-cancellation criterion (Section 4(i)): Bob's variable compensating DC source
equalizes the `LH` and `HL` wire DC voltages if and only if `uB_DC = uA_DC`. -/
theorem wireVoltageDC_LH_eq_HL_iff (p : KLJNParams) (uA_DC uB_DC : ℝ) :
    p.wireVoltageDC .L .H uA_DC uB_DC = p.wireVoltageDC .H .L uA_DC uB_DC ↔ uA_DC = uB_DC := by
  rw [p.wireVoltageDC_eq, p.wireVoltageDC_eq, KLJNParams.resistance_L, KLJNParams.resistance_H]
  have hsum1 : p.rL + p.rH ≠ 0 := p.rL_add_rH_pos.ne'
  have hsum2 : p.rH + p.rL ≠ 0 := p.rH_add_rL_pos.ne'
  have hdiff : p.rH - p.rL ≠ 0 := sub_ne_zero.mpr p.rL_lt_rH.ne'
  constructor
  · intro heq
    rw [add_comm p.rH p.rL] at heq
    have hnum : uA_DC * p.rH + uB_DC * p.rL = uA_DC * p.rL + uB_DC * p.rH :=
      (div_left_inj₀ hsum1).mp heq
    have hprod : (uA_DC - uB_DC) * (p.rH - p.rL) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hs | hd
    · exact sub_eq_zero.mp hs
    · exact False.elim (hdiff hd)
  · rintro rfl
    rw [add_comm p.rH p.rL, add_comm (uA_DC * p.rL)]

theorem loopCurrentDC_eq_zero_of_eq (p : KLJNParams) (a b : ResistorChoice) (uDC : ℝ) :
    p.loopCurrentDC a b uDC uDC = 0 := by
  rw [p.loopCurrentDC_eq, sub_self, zero_div]

theorem wireVoltageDC_eq_of_eq (p : KLJNParams) (a b : ResistorChoice) (uDC : ℝ) :
    p.wireVoltageDC a b uDC uDC = uDC := by
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  rw [p.wireVoltageDC_eq]
  field_simp
  ring

/-- Under Bob's compensating DC source `uB_DC = uA_DC`, the full Gaussian wire-voltage
distributions in `LH` and `HL` become identical, completely eliminating information leakage. -/
theorem wireVoltage_LH_eq_HL_law_of_compensated (p : KLJNParams) (uDC : ℝ)
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {uAn₁ uBn₁ : Ω₁ → ℝ} {uAn₂ uBn₂ : Ω₂ → ℝ}
    (hInd₁ : uAn₁ ⟂ᵢ[P₁] uBn₁)
    (hA₁ : HasLaw uAn₁ (gaussianReal 0 (p.thermalVariance .L)) P₁)
    (hB₁ : HasLaw uBn₁ (gaussianReal 0 (p.thermalVariance .H)) P₁)
    (hInd₂ : uAn₂ ⟂ᵢ[P₂] uBn₂)
    (hA₂ : HasLaw uAn₂ (gaussianReal 0 (p.thermalVariance .H)) P₂)
    (hB₂ : HasLaw uBn₂ (gaussianReal 0 (p.thermalVariance .L)) P₂) :
    P₁.map (wireVoltage p .L .H uDC uDC uAn₁ uBn₁) =
      P₂.map (wireVoltage p .H .L uDC uDC uAn₂ uBn₂) := by
  rw [(hasLaw_wireVoltage p .L .H uDC uDC hInd₁ hA₁ hB₁).map_eq,
    (hasLaw_wireVoltage p .H .L uDC uDC hInd₂ hA₂ hB₂).map_eq,
    wireVoltageDC_eq_of_eq, wireVoltageDC_eq_of_eq, p.wireVoltageVariance_symm .L .H]

section StatisticalDistance

open scoped Cslib.Probability.PMF

/-- Eliminating the ground-loop DC source (`uDC = 0`) equates Eve's `LH` and `HL` discrete coin
vectors (`dist = 0`) and reduces each sample vector to uniform random coins. -/
theorem dist_iid_coin_zero_eq_zero (p : KLJNParams) (N : ℕ) :
    dist
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p 0 .LH)) N)
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p 0 .HL)) N) =
      0 := by
  have heq : exceedanceUnit p 0 .LH = exceedanceUnit p 0 .HL := by
    ext
    rw [coe_exceedanceUnit, coe_exceedanceUnit, exceedanceProb_zero, exceedanceProb_zero]
  rw [heq, dist_self]

end StatisticalDistance

theorem iid_coin_zero_eq_iid_uniform (p : KLJNParams) (b : ExchangeBit) (N : ℕ) :
    Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p 0 b)) N =
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Bool) N := by
  have hfair :
      Cslib.Probability.PMF.coin (exceedanceUnit p 0 b) =
        Cslib.Probability.PMF.uniformOfFintype Bool :=
    Cslib.Probability.PMF.coin_eq_uniformOfFintype
      (by rw [coe_exceedanceUnit, exceedanceProb_zero])
  rw [hfair]

/-! ### Non-degenerate joint non-vacuity witnesses (Section 3 parameters) -/

/-- Concrete physical KLJN parameter configuration from Section 3 of `arXiv:1806.05596`:
`R_L = 1 kΩ = 1000 Ω`, `R_H = 10 kΩ = 10000 Ω`, `k = 1.380649 × 10⁻²³ J/K`,
`T = 10⁹ K ∈ (10⁸, 10¹⁸) K`, `Δf = 1 MHz = 10⁶ Hz`. -/
def section3Params : KLJNParams where
  rL := 1000
  rH := 10000
  boltzmannK := 1380649 / 10 ^ 29
  temperature := 10 ^ 9
  bandwidth := 10 ^ 6
  rL_pos := by norm_num
  rL_lt_rH := by norm_num
  boltzmannK_pos := by norm_num
  temperature_pos := by norm_num
  bandwidth_pos := by norm_num

/-- Unconditional joint non-vacuity witness for ideal KLJN equations (Equations (1)–(2), zero net
power flow, wire/current independence, joint `LH`/`HL` indistinguishability) and the static-loop
DC attack wire distribution at Section 3's parameters (`U_DC = 0.1 V`). -/
theorem nonvacuity_circuit_realization :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (uAn uBn : Ω → ℝ),
      uAn ⟂ᵢ[P] uBn ∧
      HasLaw uAn (gaussianReal 0 (section3Params.thermalVariance .L)) P ∧
      HasLaw uBn (gaussianReal 0 (section3Params.thermalVariance .H)) P ∧
      P[fun ω =>
        idealWireVoltage section3Params .L .H uAn uBn ω *
          idealLoopCurrent section3Params .L .H uAn uBn ω] = 0 ∧
      idealWireVoltage section3Params .L .H uAn uBn ⟂ᵢ[P]
        idealLoopCurrent section3Params .L .H uAn uBn ∧
      1 / 2 < P.real {ω | KLJNParams.uTh (1 / 10) ≤
        wireVoltage section3Params .L .H (1 / 10) 0 uAn uBn ω} ∧
      1 / 2 < bitGuessSuccessProb section3Params (1 / 10) 201 ∧
      1 / 2 < bitGuessSuccessProbTieBreak section3Params (1 / 10) 200 := by
  let μA := gaussianReal 0 (section3Params.thermalVariance .L)
  let μB := gaussianReal 0 (section3Params.thermalVariance .H)
  let P : Measure (ℝ × ℝ) := μA.prod μB
  have hFst : HasLaw Prod.fst μA P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hSnd : HasLaw Prod.snd μB P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hInd : Prod.fst ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_hasLaw_prodMk_prod hFst hSnd).mpr HasLaw.id
  have hFst' :
      HasLaw Prod.fst (gaussianReal 0 (section3Params.thermalVariance ExchangeBit.LH.toPair.1)) P :=
    by simpa using hFst
  have hSnd' :
      HasLaw Prod.snd (gaussianReal 0 (section3Params.thermalVariance ExchangeBit.LH.toPair.2)) P :=
    by simpa using hSnd
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd,
    hInd, hFst, hSnd, ?_, ?_, ?_, ?_, ?_⟩
  · exact expected_power_flow_eq_zero section3Params .L .H hInd hFst hSnd
  · exact indepFun_idealWireVoltage_idealLoopCurrent section3Params .L .H hInd hFst hSnd
  · have hLH := exceedanceProb_eq_wireVoltage_prob section3Params (1 / 10) .LH hInd hFst' hSnd'
    simp only [ExchangeBit.toPair_LH] at hLH
    rw [hLH]
    exact half_lt_exceedanceProb_LH section3Params (by norm_num)
  · exact half_lt_bitGuessSuccessProb_odd section3Params (by norm_num) 100
  · exact half_lt_bitGuessSuccessProbTieBreak section3Params (by norm_num) (by positivity)

/-- Unconditional joint non-vacuity witness for the Equation (15) repeated-exchange strong law of
large numbers at Section 3's parameters (`U_DC = 0.1 V`, `N = 201` samples/bit) with strict
adversarial advantage `bitGuessSuccessProb > 1 / 2`. -/
theorem nonvacuity_infinite_round_attack :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ExchangeBit × (Fin 201 → ℝ)),
      Pairwise ((· ⟂ᵢ[P] ·) on X) ∧
      (∀ k, HasLaw (X k)
        (bitExchangeRoundMeasure section3Params (1 / 10) 201
          (Cslib.Probability.PMF.uniformOfFintype ExchangeBit)) P) ∧
      1 / 2 < bitGuessSuccessProb section3Params (1 / 10) 201 ∧
      ∀ᵐ ω ∂P,
        Tendsto
          (fun nTot : ℕ =>
            (∑ i ∈ range nTot,
              if isCorrectGuess (KLJNParams.uTh (1 / 10)) (X i ω) = true then (1 : ℝ) else 0) /
                nTot)
          atTop (𝓝 (bitGuessSuccessProb section3Params (1 / 10) 201)) := by
  let prior := Cslib.Probability.PMF.uniformOfFintype ExchangeBit
  let μ := bitExchangeRoundMeasure section3Params (1 / 10) 201 prior
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X : ℕ → (ℕ → ExchangeBit × (Fin 201 → ℝ)) → ExchangeBit × (Fin 201 → ℝ) :=
    fun k ω => ω k
  have hInd : Pairwise ((· ⟂ᵢ[P] ·) on X) := fun i j hij =>
    (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ =>
      measurable_id).indepFun hij
  have hLaw : ∀ k, HasLaw (X k) μ P := fun k =>
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  refine ⟨ℕ → ExchangeBit × (Fin 201 → ℝ), inferInstance, P, inferInstance, X, hInd, hLaw, ?_, ?_⟩
  · exact half_lt_bitGuessSuccessProb_odd section3Params (by norm_num) 100
  · exact strong_law_guessing_probability section3Params (1 / 10) 201 prior X hInd hLaw

end Papers.arxiv_1806_05596
