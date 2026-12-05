module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Mohammad
   Shikh-Bahaei, Wei Xu, Ming Chen, Maged Elkashlan, Arumugam Nallanathan, "Joint Altitude,
   Beamwidth, Location and Bandwidth Optimization for UAV-Enabled Communications",
   arXiv:1806.02221 (v1), https://arxiv.org/abs/1806.02221. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Uplink UAV Communication System Model and Power Minimization Formulation

This module formalizes Section II of Yang et al., *Joint Altitude, Beamwidth, Location and
Bandwidth Optimization for UAV-Enabled Communications* (`arXiv:1806.02221v1`), setting up the
parameters of an uplink single-UAV communication system serving $K$ ground terminals (GTs),
directional antenna gain, line-of-sight (LoS) channel gain, achievable rate, power-rate inversion,
and the joint sum-power minimization problem.

## Main declarations

- `Papers.arxiv_1806_02221.UavSystem`: system parameters and physical positivity/bound hypotheses.
- `Papers.arxiv_1806_02221.UavSystem.normNoiseFactor`: normalized noise-to-gain constant
  $a = \sigma^2 / (g_0 G_0)$.
- `Papers.arxiv_1806_02221.UavSystem.antennaGain`: directional antenna gain model.
- `Papers.arxiv_1806_02221.UavSystem.losChannelGain`: LoS uplink channel power gain $g_k$.
- `Papers.arxiv_1806_02221.UavSystem.achievableRate`: uplink achievable rate $r_k$.
- `Papers.arxiv_1806_02221.UavSystem.minReqPower`: minimum transmit power $p_k$ achieving $R_k$.
- `Papers.arxiv_1806_02221.UavSystem.sumPower`: total uplink transmit power objective.
- `Papers.arxiv_1806_02221.UavSystem.IsJointFeasible`: joint feasibility predicate.
- `Papers.arxiv_1806_02221.UavSystem.achievableRate_ge_iff_minReqPower_le`: equivalence between
  minimal rate satisfaction $r_k \ge R_k$ and required transmit power $p_k^{\min} \le p_k$.
- `Papers.arxiv_1806_02221.UavSystem.sampleSystem`: non-degenerate intended-domain system
  inhabitation witness.

## Source correspondence

- `UavSystem.antennaGain`: Section II, Eq. (1).
- `UavSystem.losChannelGain`: Section II, Eq. (2).
- `UavSystem.achievableRate`: Section II, Eq. (3).
- `UavSystem.minReqPower`: Section II, Eq. (4).
- `UavSystem.sumPower`, `UavSystem.IsJointFeasible`: Section II, Problem (5).
-/

public section

namespace Papers.arxiv_1806_02221

/-- Parameters of an uplink UAV-enabled wireless communication system serving `K` ground
terminals (GTs) located on the horizontal plane `EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure UavSystem (K : ℕ) where
  /-- Horizontal coordinates `x_k ∈ ℝ²` of the `K` ground terminals. -/
  gtLoc : Fin K → EuclideanSpace ℝ (Fin 2)
  /-- Channel power gain `g_0 > 0` at the reference distance of `1` meter. -/
  refChannelGain : ℝ
  /-- Directional antenna gain constant `G_0 > 0`. -/
  antennaGainConst : ℝ
  /-- Additive white Gaussian noise power spectral density `σ² > 0`. -/
  noiseDensity : ℝ
  /-- Pathloss exponent `α ≥ 2`. -/
  pathLossExp : ℝ
  /-- Minimal uplink data rate demand `R_k > 0` for each ground terminal `k`. -/
  rateDemand : Fin K → ℝ
  /-- Maximum uplink transmit power budget `P_k > 0` for each ground terminal `k`. -/
  maxPower : Fin K → ℝ
  /-- Total available system uplink bandwidth `B > 0`. -/
  maxBandwidth : ℝ
  /-- Minimum allowed UAV flying altitude `H_{\min} > 0`. -/
  hMin : ℝ
  /-- Maximum allowed UAV flying altitude `H_{\max} ≥ H_{\min}`. -/
  hMax : ℝ
  /-- Minimum allowed half-beamwidth `\Theta_{\min} > 0`. -/
  thetaMin : ℝ
  /-- Maximum allowed half-beamwidth `\Theta_{\max} ∈ [\Theta_{\min}, \pi / 2)`. -/
  thetaMax : ℝ
  /-- At least one ground terminal is served. -/
  hK : 0 < K
  /-- Reference channel gain is strictly positive. -/
  hg0 : 0 < refChannelGain
  /-- Antenna gain constant is strictly positive. -/
  hG0 : 0 < antennaGainConst
  /-- Noise power spectral density is strictly positive. -/
  hSigma : 0 < noiseDensity
  /-- Pathloss exponent satisfies `\alpha \ge 2`. -/
  hAlpha : 2 ≤ pathLossExp
  /-- Each ground terminal has strictly positive minimal rate demand. -/
  hR : ∀ k, 0 < rateDemand k
  /-- Each ground terminal has strictly positive maximum power budget. -/
  hP : ∀ k, 0 < maxPower k
  /-- Total system bandwidth is strictly positive. -/
  hB : 0 < maxBandwidth
  /-- Minimum flying altitude is strictly positive. -/
  hHMin : 0 < hMin
  /-- Altitude bounds satisfy `H_{\min} \le H_{\max}`. -/
  hHBounds : hMin ≤ hMax
  /-- Minimum half-beamwidth is strictly positive. -/
  hThetaMin : 0 < thetaMin
  /-- Half-beamwidth bounds satisfy `\Theta_{\min} \le \Theta_{\max}`. -/
  hThetaBounds : thetaMin ≤ thetaMax
  /-- Maximum half-beamwidth is strictly less than `\pi / 2`. -/
  hThetaMax : thetaMax < Real.pi / 2

namespace UavSystem

variable {K : ℕ} (sys : UavSystem K)

/-- Normalized noise-to-gain factor `a = \sigma^2 / (g_0 G_0)`. -/
noncomputable def normNoiseFactor : ℝ :=
  sys.noiseDensity / (sys.refChannelGain * sys.antennaGainConst)

theorem normNoiseFactor_def :
    sys.normNoiseFactor = sys.noiseDensity / (sys.refChannelGain * sys.antennaGainConst) := by
  unfold normNoiseFactor
  rfl

theorem normNoiseFactor_pos : 0 < sys.normNoiseFactor := by
  rw [normNoiseFactor_def]
  exact div_pos sys.hSigma (mul_pos sys.hg0 sys.hG0)

/-- Directional antenna gain `G` at azimuth angle `\theta` and elevation angle `\phi` for
half-power beamwidth `2\Theta`, with sidelobe gain idealized to `0`. -/
noncomputable def antennaGain (Θ θ φ : ℝ) : ℝ := by
  classical
  exact if 0 ≤ θ ∧ θ ≤ Θ ∧ 0 ≤ φ ∧ φ ≤ Θ then sys.antennaGainConst / Θ ^ 2 else 0

theorem antennaGain_def (Θ θ φ : ℝ) :
    sys.antennaGain Θ θ φ =
      by
        classical
        exact if 0 ≤ θ ∧ θ ≤ Θ ∧ 0 ≤ φ ∧ φ ≤ Θ then sys.antennaGainConst / Θ ^ 2 else 0 := by
  unfold antennaGain
  rfl

@[simp]
theorem antennaGain_of_mem {Θ θ φ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ Θ) (hφ0 : 0 ≤ φ) (hφ : φ ≤ Θ) :
    sys.antennaGain Θ θ φ = sys.antennaGainConst / Θ ^ 2 := by
  rw [antennaGain_def]
  simp [hθ0, hθ, hφ0, hφ]

/-- Line-of-sight uplink channel power gain `g_k` between ground terminal `k` and the UAV at
horizontal position `y` and altitude `H`. -/
noncomputable def losChannelGain (y : EuclideanSpace ℝ (Fin 2)) (H : ℝ) (k : Fin K) : ℝ :=
  sys.refChannelGain / (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)

theorem losChannelGain_def (y : EuclideanSpace ℝ (Fin 2)) (H : ℝ) (k : Fin K) :
    sys.losChannelGain y H k =
      sys.refChannelGain / (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) := by
  unfold losChannelGain
  rfl

theorem losChannelGain_pos (y : EuclideanSpace ℝ (Fin 2)) {H : ℝ} (hH : 0 < H) (k : Fin K) :
    0 < sys.losChannelGain y H k := by
  rw [losChannelGain_def]
  refine div_pos sys.hg0 (Real.rpow_pos_of_pos ?_ _)
  positivity

/-- Uplink achievable rate `r_k` of ground terminal `k` inside the UAV coverage cone. -/
noncomputable def achievableRate (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (w p : Fin K → ℝ) (k : Fin K) : ℝ :=
  w k * Real.logb 2 (1 + p k * sys.refChannelGain * sys.antennaGainConst /
    (w k * sys.noiseDensity * Θ ^ 2 * (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)))

theorem achievableRate_def (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (w p : Fin K → ℝ) (k : Fin K) :
    sys.achievableRate H Θ y w p k =
      w k * Real.logb 2 (1 + p k * sys.refChannelGain * sys.antennaGainConst /
        (w k * sys.noiseDensity * Θ ^ 2 *
          (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2))) := by
  unfold achievableRate
  rfl

/-- Minimum transmit power `p_k` needed by ground terminal `k` to satisfy `r_k \ge R_k` for
given `(H, \Theta, y, w)`. -/
noncomputable def minReqPower (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  sys.normNoiseFactor * w k * ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) *
    Θ ^ 2 * (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)

theorem minReqPower_def (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (w : Fin K → ℝ) (k : Fin K) :
    sys.minReqPower H Θ y w k =
      sys.normNoiseFactor * w k * ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) *
        Θ ^ 2 * (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) := by
  unfold minReqPower
  rfl

theorem minReqPower_pos {H Θ : ℝ} (hH : 0 < H) (hΘ : 0 < Θ)
    (y : EuclideanSpace ℝ (Fin 2)) {w : Fin K → ℝ} {k : Fin K} (hw : 0 < w k) :
    0 < sys.minReqPower H Θ y w k := by
  rw [minReqPower_def]
  have ha : 0 < sys.normNoiseFactor := sys.normNoiseFactor_pos
  have hpow : 1 < (2 : ℝ) ^ (sys.rateDemand k / w k) :=
    Real.one_lt_rpow one_lt_two (div_pos (sys.hR k) hw)
  have hdist : 0 < (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hsub : 0 < (2 : ℝ) ^ (sys.rateDemand k / w k) - 1 := sub_pos.mpr hpow
  positivity

/-- Equivalence between the minimal rate constraint `r_k \ge R_k` and the transmit power lower
bound `p_k^{\min} \le p_k` for positive bandwidth, beamwidth, and altitude. -/
theorem achievableRate_ge_iff_minReqPower_le {H Θ : ℝ} (hH : 0 < H) (hΘ : 0 < Θ)
    (y : EuclideanSpace ℝ (Fin 2)) {w p : Fin K → ℝ} {k : Fin K} (hw : 0 < w k) (hp : 0 ≤ p k) :
    sys.rateDemand k ≤ sys.achievableRate H Θ y w p k ↔ sys.minReqPower H Θ y w k ≤ p k := by
  rw [achievableRate_def, minReqPower_def, normNoiseFactor_def]
  set D : ℝ := (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)
  have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
  have hg0 : 0 < sys.refChannelGain := sys.hg0
  have hG0 : 0 < sys.antennaGainConst := sys.hG0
  have hSigma : 0 < sys.noiseDensity := sys.hSigma
  set denom : ℝ := w k * sys.noiseDensity * Θ ^ 2 * D
  have hdenom : 0 < denom := by positivity
  have hsnr_nn : 0 ≤ p k * sys.refChannelGain * sys.antennaGainConst / denom := by positivity
  have h1_pos : 0 < 1 + p k * sys.refChannelGain * sys.antennaGainConst / denom := by linarith
  rw [← div_le_iff₀' hw, Real.le_logb_iff_rpow_le one_lt_two h1_pos, add_comm 1,
    ← sub_le_iff_le_add, le_div_iff₀ hdenom]
  have hident :
      ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * denom =
        (sys.noiseDensity / (sys.refChannelGain * sys.antennaGainConst) * w k *
          ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * Θ ^ 2 * D) *
          (sys.refChannelGain * sys.antennaGainConst) := by
    dsimp [denom]
    have hg : sys.refChannelGain * sys.antennaGainConst ≠ 0 := (mul_pos hg0 hG0).ne'
    field_simp [hg]
  rw [hident, mul_assoc _ sys.refChannelGain sys.antennaGainConst]
  exact mul_le_mul_iff_of_pos_right (mul_pos hg0 hG0)

/-- Equality characterization: `r_k = R_k` if and only if `p_k = p_k^{\min}` for `w_k > 0`,
`\Theta > 0`, `H > 0`, and `p_k \ge 0`. -/
theorem achievableRate_eq_iff_minReqPower_eq {H Θ : ℝ} (hH : 0 < H) (hΘ : 0 < Θ)
    (y : EuclideanSpace ℝ (Fin 2)) {w p : Fin K → ℝ} {k : Fin K} (hw : 0 < w k) (hp : 0 ≤ p k) :
    sys.achievableRate H Θ y w p k = sys.rateDemand k ↔ p k = sys.minReqPower H Θ y w k := by
  have hpmin_nn : 0 ≤ sys.minReqPower H Θ y w k := (sys.minReqPower_pos hH hΘ y hw).le
  have hg0 : 0 < sys.refChannelGain := sys.hg0
  have hG0 : 0 < sys.antennaGainConst := sys.hG0
  have hSigma : 0 < sys.noiseDensity := sys.hSigma
  constructor
  · intro heq
    have hge : sys.rateDemand k ≤ sys.achievableRate H Θ y w p k := heq.ge
    have hp_ge : sys.minReqPower H Θ y w k ≤ p k :=
      (sys.achievableRate_ge_iff_minReqPower_le hH hΘ y hw hp).mp hge
    have hp_le : p k ≤ sys.minReqPower H Θ y w k := by
      by_contra hlt
      push Not at hlt
      rw [achievableRate_def] at heq
      rw [minReqPower_def, normNoiseFactor_def] at hlt
      set D : ℝ := (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)
      have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
      set denom : ℝ := w k * sys.noiseDensity * Θ ^ 2 * D
      have hdenom : 0 < denom := by positivity
      have h1_pos : 0 < 1 + p k * sys.refChannelGain * sys.antennaGainConst / denom := by
        positivity
      have hlog_eq : Real.logb 2 (1 + p k * sys.refChannelGain * sys.antennaGainConst / denom) =
          sys.rateDemand k / w k := by
        rw [mul_comm, ← eq_div_iff hw.ne'] at heq
        exact heq
      have hrpow_eq : (2 : ℝ) ^ (sys.rateDemand k / w k) =
          1 + p k * sys.refChannelGain * sys.antennaGainConst / denom := by
        rw [← hlog_eq, Real.rpow_logb zero_lt_two (by norm_num) h1_pos]
      have hdiff :
          ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * denom =
            p k * sys.refChannelGain * sys.antennaGainConst := by
        rw [hrpow_eq, add_sub_cancel_left, div_mul_cancel₀ _ hdenom.ne']
      have hident :
          ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * denom =
            (sys.noiseDensity / (sys.refChannelGain * sys.antennaGainConst) * w k *
              ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * Θ ^ 2 * D) *
              (sys.refChannelGain * sys.antennaGainConst) := by
        dsimp [denom]
        have hg : sys.refChannelGain * sys.antennaGainConst ≠ 0 := (mul_pos hg0 hG0).ne'
        field_simp [hg]
      rw [hident, mul_assoc _ sys.refChannelGain sys.antennaGainConst] at hdiff
      have heq_p :
          sys.noiseDensity / (sys.refChannelGain * sys.antennaGainConst) * w k *
            ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * Θ ^ 2 * D = p k :=
        mul_right_cancel₀ (mul_pos hg0 hG0).ne' hdiff
      linarith
    exact le_antisymm hp_le hp_ge
  · intro heq
    have hge : sys.rateDemand k ≤ sys.achievableRate H Θ y w p k :=
      (sys.achievableRate_ge_iff_minReqPower_le hH hΘ y hw hp).mpr heq.ge
    have hle : sys.achievableRate H Θ y w p k ≤ sys.rateDemand k := by
      rw [achievableRate_def, heq, minReqPower_def, normNoiseFactor_def]
      set D : ℝ := (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)
      have hD : 0 < D := Real.rpow_pos_of_pos (by positivity) _
      set denom : ℝ := w k * sys.noiseDensity * Θ ^ 2 * D
      have hdenom : 0 < denom := by positivity
      have hsimp :
          1 + (sys.noiseDensity / (sys.refChannelGain * sys.antennaGainConst) * w k *
            ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * Θ ^ 2 * D) *
            sys.refChannelGain * sys.antennaGainConst / denom =
            (2 : ℝ) ^ (sys.rateDemand k / w k) := by
        dsimp [denom]
        field_simp [hg0.ne', hG0.ne', hw.ne', hSigma.ne', hΘ.ne', hD.ne']
        ring
      rw [hsimp, Real.logb_rpow zero_lt_two (by norm_num)]
      exact (mul_div_cancel₀ _ hw.ne').le
    exact le_antisymm hle hge

/-- Total uplink transmit power `\sum_{k=1}^K p_k^{\min}` of all ground terminals. -/
noncomputable def sumPower (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, sys.minReqPower H Θ y w k

theorem sumPower_def (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) :
    sys.sumPower H Θ y w = ∑ k : Fin K, sys.minReqPower H Θ y w k := by
  unfold sumPower
  rfl

/-- Joint feasibility predicate for the sum-power minimization Problem (5):
individual transmit power limits, cone coverage constraints, total bandwidth budget, altitude and
beamwidth bounds, and strictly positive terminal bandwidth allocations. -/
def IsJointFeasible (H Θ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) : Prop :=
  (∀ k, sys.minReqPower H Θ y w k ≤ sys.maxPower k) ∧
  (∀ k, ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2) ∧
  (∑ k : Fin K, w k ≤ sys.maxBandwidth) ∧
  (sys.hMin ≤ H ∧ H ≤ sys.hMax) ∧
  (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax) ∧
  (∀ k, 0 < w k)

theorem isJointFeasible_iff {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} :
    sys.IsJointFeasible H Θ y w ↔
      (∀ k, sys.minReqPower H Θ y w k ≤ sys.maxPower k) ∧
      (∀ k, ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2) ∧
      (∑ k : Fin K, w k ≤ sys.maxBandwidth) ∧
      (sys.hMin ≤ H ∧ H ≤ sys.hMax) ∧
      (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax) ∧
      (∀ k, 0 < w k) := by
  unfold IsJointFeasible
  rfl

theorem IsJointFeasible.altitude_pos {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hf : sys.IsJointFeasible H Θ y w) : 0 < H :=
  lt_of_lt_of_le sys.hHMin hf.2.2.2.1.1

theorem IsJointFeasible.theta_pos {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hf : sys.IsJointFeasible H Θ y w) : 0 < Θ :=
  lt_of_lt_of_le sys.hThetaMin hf.2.2.2.2.1.1

theorem IsJointFeasible.theta_lt_pi_div_two {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    {w : Fin K → ℝ} (hf : sys.IsJointFeasible H Θ y w) : Θ < Real.pi / 2 :=
  lt_of_le_of_lt hf.2.2.2.2.1.2 sys.hThetaMax

theorem sumPower_pos_of_feasible {H Θ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hf : sys.IsJointFeasible H Θ y w) : 0 < sys.sumPower H Θ y w := by
  rw [sumPower_def]
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩
  exact Finset.sum_pos
    (fun k _ ↦ sys.minReqPower_pos hf.altitude_pos hf.theta_pos y (hf.2.2.2.2.2 k))
    hne

/-- Non-degenerate two-terminal intended-domain system witness. -/
noncomputable def sampleSystem : UavSystem 2 where
  gtLoc := fun _ ↦ 0
  refChannelGain := 1
  antennaGainConst := 2
  noiseDensity := 1
  pathLossExp := 2
  rateDemand := fun _ ↦ 1
  maxPower := fun _ ↦ 100
  maxBandwidth := 10
  hMin := 1
  hMax := 10
  thetaMin := 1 / 4
  thetaMax := 1 / 2
  hK := by norm_num
  hg0 := by norm_num
  hG0 := by norm_num
  hSigma := by norm_num
  hAlpha := by norm_num
  hR := fun _ ↦ by norm_num
  hP := fun _ ↦ by norm_num
  hB := by norm_num
  hHMin := by norm_num
  hHBounds := by norm_num
  hThetaMin := by norm_num
  hThetaBounds := by norm_num
  hThetaMax := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith

/-- Joint feasibility witness on `sampleSystem` confirming intended-domain non-vacuity. -/
theorem sampleSystem_feasible :
    sampleSystem.IsJointFeasible 2 (1 / 2) 0 (fun _ ↦ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [minReqPower_def, normNoiseFactor_def]
    dsimp [sampleSystem]
    norm_num
    have hpow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    rw [Real.rpow_one] at hpow
    linarith
  · intro k
    dsimp [sampleSystem]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · dsimp [sampleSystem]
    norm_num
  · dsimp [sampleSystem]
    norm_num
  · dsimp [sampleSystem]
    norm_num
  · intro _
    norm_num

end UavSystem

end Papers.arxiv_1806_02221
