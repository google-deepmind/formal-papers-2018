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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_1806_05596.Defs
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal KLJN System: Johnson–Nyquist Spectra, Thermal Equilibrium, and Key Indistinguishability

This module formalizes Section 1.2 of `arXiv:1806.05596` (Equations (1)–(2)) for the ideal
Kirchhoff-Law-Johnson-Noise (KLJN) key-exchange system with zero parasitic DC voltage:

* Affine combinations of independent real Gaussian random variables (`hasLaw_affine_gaussianReal`).
* The unique Kirchhoff solution for the ideal thermal-noise loop (`idealLoopCurrent`,
  `idealWireVoltage`, `isKirchhoffSolution_ideal`).
* Exact Gaussian laws and variance–PSD identities matching Equations (1)–(2).
* The Second Law of Thermodynamics / zero net power-flow identity at thermal equilibrium
  (`expected_power_flow_eq`, `expected_power_flow_eq_zero`), implying independence of wire
  voltage and loop current (`indepFun_idealWireVoltage_idealLoopCurrent`).
* Exact equality of the joint Gaussian law of `(U(t), I(t))` in `LH` and `HL`
  (`idealJoint_LH_eq_HL`), together with unique key recovery for Alice and Bob from
  Equations (1)–(2) (`bob_resistor_unique_of_alice_and_voltagePSD`,
  `bob_resistor_unique_of_alice_and_currentPSD`).
-/

public section

noncomputable section

namespace Papers.arxiv_1806_05596

open MeasureTheory ProbabilityTheory
open scoped NNReal

section GaussianHelpers

/-- An affine combination `c₁ * X + c₂ * Y + d` of two independent real Gaussian random
variables `X ∼ N(m₁, v₁)` and `Y ∼ N(m₂, v₂)` is Gaussian with mean `c₁ * m₁ + c₂ * m₂ + d` and
variance `c₁² * v₁ + c₂² * v₂`. -/
theorem hasLaw_affine_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hXY : X ⟂ᵢ[P] Y) (hX : HasLaw X (gaussianReal m₁ v₁) P)
    (hY : HasLaw Y (gaussianReal m₂ v₂) P) (c₁ c₂ d : ℝ) :
    HasLaw (fun ω ↦ c₁ * X ω + c₂ * Y ω + d)
      (gaussianReal (c₁ * m₁ + c₂ * m₂ + d)
        (NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * v₁ + NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * v₂)) P := by
  have hX1 := gaussianReal_const_mul hX c₁
  have hY1 := gaussianReal_const_mul hY c₂
  have hInd : (fun ω ↦ c₁ * X ω) ⟂ᵢ[P] (fun ω ↦ c₂ * Y ω) :=
    hXY.comp₀ hX.aemeasurable hY.aemeasurable
      (measurable_const.mul measurable_id).aemeasurable
      (measurable_const.mul measurable_id).aemeasurable
  have hSum : HasLaw (fun ω ↦ c₁ * X ω + c₂ * Y ω)
      (gaussianReal (c₁ * m₁ + c₂ * m₂)
        (NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * v₁ + NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * v₂)) P :=
    ⟨hX1.aemeasurable.add hY1.aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun hInd hX1 hY1⟩
  exact gaussianReal_add_const hSum d

end GaussianHelpers

section IdealCircuit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Loop thermal-noise current `I_n(ω) = (U_An(ω) - U_Bn(ω)) / (R_A + R_B)` in the ideal
KLJN circuit (Equation (5) with `U_DC = 0`). -/
def idealLoopCurrent (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : Ω → ℝ) (ω : Ω) : ℝ :=
  p.loopCurrentNoise a b (uAn ω) (uBn ω)

/-- Wire thermal-noise voltage `U_n(ω) = (R_B U_An(ω) + R_A U_Bn(ω)) / (R_A + R_B)` in the ideal
KLJN circuit. -/
def idealWireVoltage (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : Ω → ℝ) (ω : Ω) : ℝ :=
  p.wireVoltageNoise a b (uAn ω) (uBn ω)

theorem idealLoopCurrent_apply (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : Ω → ℝ)
    (ω : Ω) :
    idealLoopCurrent p a b uAn uBn ω = (uAn ω - uBn ω) / (p.resistance a + p.resistance b) := by
  rw [idealLoopCurrent, KLJNParams.loopCurrentNoise_eq]

theorem idealWireVoltage_apply (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : Ω → ℝ)
    (ω : Ω) :
    idealWireVoltage p a b uAn uBn ω =
      (p.resistance b * uAn ω + p.resistance a * uBn ω) /
        (p.resistance a + p.resistance b) := by
  rw [idealWireVoltage, KLJNParams.wireVoltageNoise_eq]

/-- Pointwise verification that `(idealWireVoltage, idealLoopCurrent)` satisfies Kirchhoff's
balance laws with zero DC offsets. -/
theorem isKirchhoffSolution_ideal (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : Ω → ℝ)
    (ω : Ω) :
    IsKirchhoffSolution (p.resistance a) (p.resistance b) 0 0 (uAn ω) (uBn ω)
      (idealWireVoltage p a b uAn uBn ω) (idealLoopCurrent p a b uAn uBn ω) := by
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  rw [isKirchhoffSolution_iff, idealWireVoltage_apply, idealLoopCurrent_apply]
  constructor <;> · field_simp; ring

/-- The ideal KLJN wire voltage has centered Gaussian law `N(0, S_u * B_W)` (Equation (1)). -/
theorem hasLaw_idealWireVoltage (p : KLJNParams) (a b : ResistorChoice) {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn) (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    HasLaw (idealWireVoltage p a b uAn uBn) (gaussianReal 0 (p.wireVoltageVariance a b)) P := by
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  let c₁ := p.resistance b / (p.resistance a + p.resistance b)
  let c₂ := p.resistance a / (p.resistance a + p.resistance b)
  have hAff := hasLaw_affine_gaussianReal hInd hA hB c₁ c₂ 0
  have hfun : idealWireVoltage p a b uAn uBn = fun ω ↦ c₁ * uAn ω + c₂ * uBn ω + 0 := by
    funext ω
    rw [idealWireVoltage_apply]
    dsimp [c₁, c₂]
    ring
  have hm : c₁ * 0 + c₂ * 0 + 0 = 0 := by ring
  have hv : NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * p.thermalVariance a +
      NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * p.thermalVariance b = p.wireVoltageVariance a b := by
    rw [← NNReal.coe_inj]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, KLJNParams.coe_thermalVariance,
      KLJNParams.coe_wireVoltageVariance, KLJNParams.voltagePSD_eq]
    dsimp [c₁, c₂]
    field_simp
    ring
  rw [← hfun, hm, hv] at hAff
  exact hAff

/-- The ideal KLJN loop current has centered Gaussian law `N(0, S_i * B_W)` (Equation (2)). -/
theorem hasLaw_idealLoopCurrent (p : KLJNParams) (a b : ResistorChoice) {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn) (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    HasLaw (idealLoopCurrent p a b uAn uBn) (gaussianReal 0 (p.loopCurrentVariance a b)) P := by
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  let c₁ := (p.resistance a + p.resistance b)⁻¹
  let c₂ := -(p.resistance a + p.resistance b)⁻¹
  have hAff := hasLaw_affine_gaussianReal hInd hA hB c₁ c₂ 0
  have hfun : idealLoopCurrent p a b uAn uBn = fun ω ↦ c₁ * uAn ω + c₂ * uBn ω + 0 := by
    funext ω
    rw [idealLoopCurrent_apply]
    dsimp [c₁, c₂]
    ring
  have hm : c₁ * 0 + c₂ * 0 + 0 = 0 := by ring
  have hv : NNReal.mk (c₁ ^ 2) (sq_nonneg c₁) * p.thermalVariance a +
      NNReal.mk (c₂ ^ 2) (sq_nonneg c₂) * p.thermalVariance b = p.loopCurrentVariance a b := by
    rw [← NNReal.coe_inj]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, KLJNParams.coe_thermalVariance,
      KLJNParams.coe_loopCurrentVariance, KLJNParams.currentPSD_eq]
    dsimp [c₁, c₂]
    field_simp
  rw [← hfun, hm, hv] at hAff
  exact hAff

/-- Equation (1): `Var(U_n) / B_W = S_u(f)`. -/
theorem variance_idealWireVoltage_div_bandwidth (p : KLJNParams) (a b : ResistorChoice)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    Var[idealWireVoltage p a b uAn uBn; P] / p.bandwidth = p.voltagePSD a b := by
  have hU := hasLaw_idealWireVoltage p a b hInd hA hB
  rw [hU.variance_eq, variance_id_gaussianReal, KLJNParams.coe_wireVoltageVariance]
  have hbw : p.bandwidth ≠ 0 := p.bandwidth_pos.ne'
  field_simp

/-- Equation (2): `Var(I_n) / B_W = S_i(f)`. -/
theorem variance_idealLoopCurrent_div_bandwidth (p : KLJNParams) (a b : ResistorChoice)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    Var[idealLoopCurrent p a b uAn uBn; P] / p.bandwidth = p.currentPSD a b := by
  have hI := hasLaw_idealLoopCurrent p a b hInd hA hB
  rw [hI.variance_eq, variance_id_gaussianReal, KLJNParams.coe_loopCurrentVariance]
  have hbw : p.bandwidth ≠ 0 := p.bandwidth_pos.ne'
  field_simp

/-- General thermal power-flow formula for two resistors at temperatures `T_A, T_B ≥ 0`:
`E[U_n I_n] = 4 k B_W R_A R_B (T_A - T_B) / (R_A + R_B)^2`. -/
theorem expected_power_flow_eq (p : KLJNParams) (a b : ResistorChoice)
    {T_A T_B : ℝ} (hTA : 0 ≤ T_A) (hTB : 0 ≤ T_B) {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVarianceAt T_A hTA a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVarianceAt T_B hTB b)) P) :
    P[fun ω ↦ idealWireVoltage p a b uAn uBn ω * idealLoopCurrent p a b uAn uBn ω] =
      4 * p.boltzmannK * p.bandwidth * p.resistance a * p.resistance b * (T_A - T_B) /
        (p.resistance a + p.resistance b) ^ 2 := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hA2 : MemLp uAn 2 P := hA.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hB2 : MemLp uBn 2 P := hB.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hAm := hA.aemeasurable.aestronglyMeasurable
  have hBm := hB.aemeasurable.aestronglyMeasurable
  have hAsq : Integrable (fun ω ↦ uAn ω ^ 2) P := hA2.integrable_sq
  have hBsq : Integrable (fun ω ↦ uBn ω ^ 2) P := hB2.integrable_sq
  have hAB : Integrable (fun ω ↦ uAn ω * uBn ω) P :=
    hInd.integrable_mul (hA2.integrable (by norm_num)) (hB2.integrable (by norm_num))
  have hEA : P[uAn] = 0 := by rw [hA.integral_eq, integral_id_gaussianReal]
  have hEB : P[uBn] = 0 := by rw [hB.integral_eq, integral_id_gaussianReal]
  have hEAB : P[fun ω ↦ uAn ω * uBn ω] = 0 := by
    rw [hInd.integral_fun_mul_eq_mul_integral hAm hBm, hEA, hEB, mul_zero]
  have hEA2 : P[fun ω ↦ uAn ω ^ 2] = (p.thermalVarianceAt T_A hTA a : ℝ) := by
    have hv : Var[uAn; P] = P[fun ω ↦ uAn ω ^ 2] - P[uAn] ^ 2 :=
      variance_eq_sub hA2
    rw [hA.variance_eq, variance_id_gaussianReal, hEA] at hv
    linarith
  have hEB2 : P[fun ω ↦ uBn ω ^ 2] = (p.thermalVarianceAt T_B hTB b : ℝ) := by
    have hv : Var[uBn; P] = P[fun ω ↦ uBn ω ^ 2] - P[uBn] ^ 2 :=
      variance_eq_sub hB2
    rw [hB.variance_eq, variance_id_gaussianReal, hEB] at hv
    linarith
  let rA := p.resistance a
  let rB := p.resistance b
  let d := (rA + rB) ^ 2
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  have hexpand : (fun ω ↦ idealWireVoltage p a b uAn uBn ω * idealLoopCurrent p a b uAn uBn ω) =
      fun ω ↦ (rB / d) * uAn ω ^ 2 + ((rA - rB) / d) * (uAn ω * uBn ω) +
        (-(rA / d)) * uBn ω ^ 2 := by
    funext ω
    rw [idealWireVoltage_apply, idealLoopCurrent_apply]
    dsimp [rA, rB, d]
    field_simp
    ring
  have hint1 := integral_add
    ((hAsq.const_mul (rB / d)).add (hAB.const_mul ((rA - rB) / d)))
    (hBsq.const_mul (-(rA / d)))
  have hint2 := integral_add (hAsq.const_mul (rB / d)) (hAB.const_mul ((rA - rB) / d))
  dsimp only [Pi.add_apply] at hint1 hint2
  rw [hexpand, hint1, hint2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hEA2, hEAB, hEB2]
  simp only [KLJNParams.coe_thermalVarianceAt, mul_zero, add_zero]
  dsimp [rA, rB, d]
  ring

/-- Second Law of Thermodynamics in ideal KLJN (Section 1.2): at common temperature `T_A = T_B`,
the net expected power flow between Alice and Bob is zero. -/
theorem expected_power_flow_eq_zero (p : KLJNParams) (a b : ResistorChoice) {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn) (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    P[fun ω ↦ idealWireVoltage p a b uAn uBn ω * idealLoopCurrent p a b uAn uBn ω] = 0 := by
  have hA' : HasLaw uAn (gaussianReal 0 (p.thermalVarianceAt p.temperature p.temperature_pos.le a))
      P := by
    simpa only [show p.thermalVariance a =
      p.thermalVarianceAt p.temperature p.temperature_pos.le a from NNReal.eq (by simp)] using hA
  have hB' : HasLaw uBn (gaussianReal 0 (p.thermalVarianceAt p.temperature p.temperature_pos.le b))
      P := by
    simpa only [show p.thermalVariance b =
      p.thermalVarianceAt p.temperature p.temperature_pos.le b from NNReal.eq (by simp)] using hB
  have h := expected_power_flow_eq p a b p.temperature_pos.le p.temperature_pos.le hInd hA' hB'
  simpa only [sub_self, mul_zero, zero_div] using h

/-- In the ideal KLJN system, wire voltage and loop current have zero covariance. -/
theorem covariance_idealWireVoltage_idealLoopCurrent (p : KLJNParams) (a b : ResistorChoice)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    cov[idealWireVoltage p a b uAn uBn, idealLoopCurrent p a b uAn uBn; P] = 0 := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hU := hasLaw_idealWireVoltage p a b hInd hA hB
  have hI := hasLaw_idealLoopCurrent p a b hInd hA hB
  have hU2 : MemLp (idealWireVoltage p a b uAn uBn) 2 P :=
    hU.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hI2 : MemLp (idealLoopCurrent p a b uAn uBn) 2 P :=
    hI.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  rw [covariance_eq_sub hU2 hI2]
  have hEU : P[idealWireVoltage p a b uAn uBn] = 0 := by
    rw [hU.integral_eq, integral_id_gaussianReal]
  have hEI : P[idealLoopCurrent p a b uAn uBn] = 0 := by
    rw [hI.integral_eq, integral_id_gaussianReal]
  have hEUI : P[idealWireVoltage p a b uAn uBn * idealLoopCurrent p a b uAn uBn] = 0 :=
    expected_power_flow_eq_zero p a b hInd hA hB
  rw [hEUI, hEU, hEI]
  ring

/-- In the ideal KLJN system, the Gaussian wire voltage `U_n` and loop current `I_n` are
independent. -/
theorem indepFun_idealWireVoltage_idealLoopCurrent (p : KLJNParams) (a b : ResistorChoice)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    idealWireVoltage p a b uAn uBn ⟂ᵢ[P] idealLoopCurrent p a b uAn uBn := by
  have hGA : HasGaussianLaw uAn P := hA.hasGaussianLaw
  have hGB : HasGaussianLaw uBn P := hB.hasGaussianLaw
  have hGAB : HasGaussianLaw (fun ω ↦ (uAn ω, uBn ω)) P := hInd.hasGaussianLaw hGA hGB
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((p.resistance b / (p.resistance a + p.resistance b)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (p.resistance a / (p.resistance a + p.resistance b)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (((p.resistance a + p.resistance b)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      ((p.resistance a + p.resistance b)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hGUI : HasGaussianLaw
      (fun ω ↦ (idealWireVoltage p a b uAn uBn ω, idealLoopCurrent p a b uAn uBn ω)) P := by
    convert hGAB.map_fun L using 1
    funext ω
    dsimp only [L]
    refine Prod.ext ?_ ?_
    · simp only [ContinuousLinearMap.prod_apply, add_apply,
        FunLike.coe_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Pi.smul_apply, smul_eq_mul, idealWireVoltage_apply]
      ring
    · simp only [ContinuousLinearMap.prod_apply, sub_apply,
        FunLike.coe_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Pi.smul_apply, smul_eq_mul, idealLoopCurrent_apply]
      ring
  exact hGUI.indepFun_of_covariance_eq_zero
    (covariance_idealWireVoltage_idealLoopCurrent p a b hInd hA hB)

/-- Exact joint Gaussian law of `(U_n, I_n)` in the ideal KLJN protocol. -/
theorem hasLaw_idealJoint (p : KLJNParams) (a b : ResistorChoice) {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn) (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    HasLaw (fun ω ↦ (idealWireVoltage p a b uAn uBn ω, idealLoopCurrent p a b uAn uBn ω))
      ((gaussianReal 0 (p.wireVoltageVariance a b)).prod
        (gaussianReal 0 (p.loopCurrentVariance a b))) P := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hU := hasLaw_idealWireVoltage p a b hInd hA hB
  have hI := hasLaw_idealLoopCurrent p a b hInd hA hB
  exact (indepFun_iff_hasLaw_prodMk_prod hU hI).mp
    (indepFun_idealWireVoltage_idealLoopCurrent p a b hInd hA hB)

/-- Information-theoretic security of the ideal KLJN system: Eve's entire joint Gaussian
distribution of `(U_n, I_n)` is identical in the `LH` and `HL` key-exchange states. -/
theorem idealJoint_LH_eq_HL (p : KLJNParams)
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {uAn₁ uBn₁ : Ω₁ → ℝ} {uAn₂ uBn₂ : Ω₂ → ℝ}
    (hInd₁ : uAn₁ ⟂ᵢ[P₁] uBn₁)
    (hA₁ : HasLaw uAn₁ (gaussianReal 0 (p.thermalVariance .L)) P₁)
    (hB₁ : HasLaw uBn₁ (gaussianReal 0 (p.thermalVariance .H)) P₁)
    (hInd₂ : uAn₂ ⟂ᵢ[P₂] uBn₂)
    (hA₂ : HasLaw uAn₂ (gaussianReal 0 (p.thermalVariance .H)) P₂)
    (hB₂ : HasLaw uBn₂ (gaussianReal 0 (p.thermalVariance .L)) P₂) :
    P₁.map (fun ω ↦ (idealWireVoltage p .L .H uAn₁ uBn₁ ω, idealLoopCurrent p .L .H uAn₁ uBn₁ ω)) =
      P₂.map (fun ω ↦
        (idealWireVoltage p .H .L uAn₂ uBn₂ ω, idealLoopCurrent p .H .L uAn₂ uBn₂ ω)) := by
  rw [(hasLaw_idealJoint p .L .H hInd₁ hA₁ hB₁).map_eq,
    (hasLaw_idealJoint p .H .L hInd₂ hA₂ hB₂).map_eq,
    p.wireVoltageVariance_symm .L .H, p.loopCurrentVariance_symm .L .H]

end IdealCircuit

section SpectralRecovery

/-- In the ideal KLJN system, the pair `(S_u, S_i)` of Johnson–Nyquist spectra uniquely identifies
the unordered pair `{R_A, R_B}` (hence identifies `LL` and `HH`, while leaving `LH` and `HL`
indistinguishable; Section 1.2). -/
theorem psd_eq_iff_pair (p : KLJNParams) (a b a' b' : ResistorChoice) :
    (p.voltagePSD a' b' = p.voltagePSD a b ∧ p.currentPSD a' b' = p.currentPSD a b) ↔
      (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) := by
  constructor
  · rintro ⟨hSu, hSi⟩
    have hkt' : p.boltzmannK * p.temperature ≠ 0 :=
      (mul_pos p.boltzmannK_pos p.temperature_pos).ne'
    have hsum_pos : p.resistance a + p.resistance b ≠ 0 :=
      (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
    have hsum'_pos : p.resistance a' + p.resistance b' ≠ 0 :=
      (add_pos (p.resistance_pos a') (p.resistance_pos b')).ne'
    have hsum_eq : p.resistance a' + p.resistance b' = p.resistance a + p.resistance b := by
      rw [KLJNParams.currentPSD_eq, KLJNParams.currentPSD_eq] at hSi
      field_simp at hSi
      exact mul_left_cancel₀ hkt' hSi.symm
    have hprod_eq : p.resistance a' * p.resistance b' = p.resistance a * p.resistance b := by
      calc p.resistance a' * p.resistance b'
          = p.voltagePSD a' b' / p.currentPSD a' b' := (p.voltagePSD_div_currentPSD a' b').symm
        _ = p.voltagePSD a b / p.currentPSD a b := by rw [hSu, hSi]
        _ = p.resistance a * p.resistance b := p.voltagePSD_div_currentPSD a b
    have hsq : (p.resistance a' - p.resistance b') ^ 2 = (p.resistance a - p.resistance b) ^ 2 := by
      calc (p.resistance a' - p.resistance b') ^ 2
          = (p.resistance a' + p.resistance b') ^ 2 - 4 * (p.resistance a' * p.resistance b') := by
            ring
        _ = (p.resistance a + p.resistance b) ^ 2 - 4 * (p.resistance a * p.resistance b) := by
            rw [hsum_eq, hprod_eq]
        _ = (p.resistance a - p.resistance b) ^ 2 := by ring
    have hdiff : p.resistance a' - p.resistance b' = p.resistance a - p.resistance b ∨
        p.resistance a' - p.resistance b' = -(p.resistance a - p.resistance b) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hne : p.rL ≠ p.rH := p.rL_lt_rH.ne
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp only [KLJNParams.resistance_L, KLJNParams.resistance_H] at hsum_eq hdiff <;>
      first | left; exact ⟨rfl, rfl⟩ | right; exact ⟨rfl, rfl⟩ |
        (rcases hdiff with hd | hd <;> exfalso <;> apply hne <;> linarith)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨p.voltagePSD_symm _ _, p.currentPSD_symm _ _⟩

/-- Strict ordering of the wire-voltage power spectral density across `LL`, `{LH, HL}`, and `HH`. -/
theorem voltagePSD_strict_order (p : KLJNParams) :
    p.voltagePSD .L .L < p.voltagePSD .L .H ∧ p.voltagePSD .L .H < p.voltagePSD .H .H := by
  have hkt : 0 < 4 * p.boltzmannK * p.temperature :=
    mul_pos (mul_pos (by norm_num) p.boltzmannK_pos) p.temperature_pos
  have hL : 0 < p.rL := p.rL_pos
  have hH : 0 < p.rH := p.rH_pos
  have hLH : p.rL < p.rH := p.rL_lt_rH
  have hsum : 0 < p.rL + p.rH := p.rL_add_rH_pos
  rw [KLJNParams.voltagePSD_eq, KLJNParams.voltagePSD_eq, KLJNParams.voltagePSD_eq]
  simp only [KLJNParams.resistance_L, KLJNParams.resistance_H]
  constructor
  · apply mul_lt_mul_of_pos_left _ hkt
    rw [div_lt_div_iff₀ (by positivity) hsum]
    nlinarith [mul_pos (sq_pos_of_pos hL) (sub_pos.mpr hLH)]
  · apply mul_lt_mul_of_pos_left _ hkt
    rw [div_lt_div_iff₀ hsum (by positivity)]
    nlinarith [mul_pos (sq_pos_of_pos hH) (sub_pos.mpr hLH)]

/-- Strict ordering of the loop-current power spectral density across `HH`, `{LH, HL}`, and `LL`. -/
theorem currentPSD_strict_order (p : KLJNParams) :
    p.currentPSD .H .H < p.currentPSD .L .H ∧ p.currentPSD .L .H < p.currentPSD .L .L := by
  have hkt : 0 < 4 * p.boltzmannK * p.temperature :=
    mul_pos (mul_pos (by norm_num) p.boltzmannK_pos) p.temperature_pos
  have hLH : p.rL < p.rH := p.rL_lt_rH
  rw [KLJNParams.currentPSD_eq, KLJNParams.currentPSD_eq, KLJNParams.currentPSD_eq]
  simp only [KLJNParams.resistance_L, KLJNParams.resistance_H]
  constructor
  · exact div_lt_div_of_pos_left hkt p.rL_add_rH_pos (by linarith)
  · exact div_lt_div_of_pos_left hkt (by linarith [p.rL_pos]) (by linarith)

/-- Knowing Alice's resistor `a` and the wire-voltage PSD `S_u` uniquely determines Bob's
resistor `b` (Section 1.2, Equation (1)). -/
theorem bob_resistor_unique_of_alice_and_voltagePSD (p : KLJNParams) (a b b' : ResistorChoice)
    (h : p.voltagePSD a b = p.voltagePSD a b') : b = b' := by
  have hkt : 4 * p.boltzmannK * p.temperature ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) p.boltzmannK_pos) p.temperature_pos).ne'
  rw [KLJNParams.voltagePSD_eq, KLJNParams.voltagePSD_eq] at h
  have hdiv : p.resistance a * p.resistance b / (p.resistance a + p.resistance b) =
      p.resistance a * p.resistance b' / (p.resistance a + p.resistance b') :=
    mul_left_cancel₀ hkt h
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  have hsum' : p.resistance a + p.resistance b' ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b')).ne'
  have hcross : p.resistance a * p.resistance b * (p.resistance a + p.resistance b') =
      p.resistance a * p.resistance b' * (p.resistance a + p.resistance b) :=
    (div_eq_div_iff hsum hsum').mp hdiv
  have hres : p.resistance a ^ 2 * (p.resistance b - p.resistance b') = 0 := by linarith
  have ha0 : p.resistance a ^ 2 ≠ 0 := pow_ne_zero 2 (p.resistance_pos a).ne'
  have hrb : p.resistance b = p.resistance b' :=
    sub_eq_zero.mp ((mul_eq_zero.mp hres).resolve_left ha0)
  cases b <;> cases b' <;> simp only [KLJNParams.resistance_L, KLJNParams.resistance_H] at hrb
  · rfl
  · exact absurd hrb p.rL_lt_rH.ne
  · exact absurd hrb.symm p.rL_lt_rH.ne
  · rfl

/-- Knowing Alice's resistor `a` and the loop-current PSD `S_i` uniquely determines Bob's
resistor `b` (Section 1.2, Equation (2)). -/
theorem bob_resistor_unique_of_alice_and_currentPSD (p : KLJNParams) (a b b' : ResistorChoice)
    (h : p.currentPSD a b = p.currentPSD a b') : b = b' := by
  have hkt' : p.boltzmannK * p.temperature ≠ 0 :=
    (mul_pos p.boltzmannK_pos p.temperature_pos).ne'
  rw [KLJNParams.currentPSD_eq, KLJNParams.currentPSD_eq] at h
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  have hsum' : p.resistance a + p.resistance b' ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b')).ne'
  field_simp at h
  have hsum_eq : p.resistance a + p.resistance b = p.resistance a + p.resistance b' :=
    mul_left_cancel₀ hkt' h.symm
  have hrb : p.resistance b = p.resistance b' := add_left_cancel hsum_eq
  cases b <;> cases b' <;> simp only [KLJNParams.resistance_L, KLJNParams.resistance_H] at hrb
  · rfl
  · exact absurd hrb p.rL_lt_rH.ne
  · exact absurd hrb.symm p.rL_lt_rH.ne
  · rfl

end SpectralRecovery

end Papers.arxiv_1806_05596
