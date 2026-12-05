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

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_1806_05596.Defs
public import Papers.arxiv_1806_05596.LoopCurrentCircuit
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Eve's Threshold Detector, Error-Function Formula, and Binomial Amplification

This module formalizes Sections 2.2 and 3 (Equations (14)–(17)) of `arXiv:1806.05596`:

* Equation (17): `erf_eq_one_div_sqrt_pi_integral` expresses `TauCeti.Real.erf` as the symmetric
  integral `(1 / √π) * ∫ y in (-x)..x, exp (-y ^ 2)`.
* Equation (16): `exceedanceProb` computes the Gaussian exceedance probability
  `P(U ≥ U_th) = 0.5 * (1 - erf ((U_th - U_DCw) / U_eff))` where `U_eff = √2 * U_ACw`
  (`exceedanceProb_eq_erf`, `exceedanceProb_eq_effectiveNoise`), and proves that replacing `U_eff`
  by unscaled RMS `U_ACw` fails whenever `U_DC ≠ 0` (`exceedanceProb_unscaled_rms_ne`).
* Wire-voltage probability laws: `exceedanceProb_eq_wireVoltage_prob`,
  `exceedanceUnit_HL_eq_symm` (`q_HL = 1 - q_LH`), and `half_lt_exceedanceProb_LH` (`0 < U_DC`).
* Equations (14)–(15): `EveDecision`, `aboveFraction`, `eveGuess`, equivalence with
  `Cslib.strictMajority` (`decisionOfBits_eq_guessLH_iff_strictMajority`), continuous-to-discrete
  pushforward `map_thresholdBits_sampleMeasure` to `iid (coin (exceedanceUnit p uDC b)) N`, strict
  advantage above `1 / 2` for odd `N` (`half_lt_bitGuessSuccessProb_odd`) and tie-broken general
  `N > 0` (`half_lt_bitGuessSuccessProbTieBreak`), Hoeffding amplification to `1` as `N → ∞`
  (`one_sub_exp_le_bitGuessSuccessProb`, `tendsto_bitGuessSuccessProb_atTop_one`), and Equation (15)
  via the strong law of large numbers (`strong_law_guessing_probability`).
-/

public section

noncomputable section

namespace Papers.arxiv_1806_05596

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Function NNReal Topology unitInterval

/-! ### Error function integral and Gaussian exceedance probability (Equations (16)–(17)) -/

/-- Equation (17): symmetric integral representation
`erf x = (1 / √π) * ∫ y in (-x)..x, exp (-y ^ 2)`. -/
theorem erf_eq_one_div_sqrt_pi_integral (x : ℝ) :
    TauCeti.Real.erf x = 1 / √Real.pi * ∫ y in (-x)..x, Real.exp (-y ^ 2) := by
  have hneg : (∫ y in (-x)..(0 : ℝ), Real.exp (-y ^ 2)) =
      ∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
      fun t : ℝ => Real.exp (-t ^ 2)
    simp only [neg_sq, neg_zero] at hcomp
    exact hcomp.symm
  have hcont : Continuous fun y : ℝ => Real.exp (-y ^ 2) := by fun_prop
  have hadd :
      (∫ y in (-x)..x, Real.exp (-y ^ 2)) =
        (∫ y in (-x)..(0 : ℝ), Real.exp (-y ^ 2)) +
          ∫ y in (0 : ℝ)..x, Real.exp (-y ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-x) 0) (hcont.intervalIntegrable 0 x)).symm
  rw [hadd, hneg, TauCeti.Real.erf_def]
  ring

/-- Single-sample threshold exceedance probability `p(U(t) ≥ U_th)` for bit state `b` under
Alice DC offset `uDC`. -/
def exceedanceProb (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) : ℝ :=
  (gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance).real (Set.Ici (KLJNParams.uTh uDC))

/-- Exact Gaussian exceedance probability in terms of `TauCeti.Real.erf` and RMS noise `U_ACw`. -/
theorem exceedanceProb_eq_erf (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    exceedanceProb p uDC b =
      0.5 * (1 - TauCeti.Real.erf
        ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / (√2 * p.wireNoiseRMS))) := by
  rw [exceedanceProb,
    TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf _ p.wireNoiseVariance_ne_zero,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have harg :
      (p.exchangeVoltageDC uDC b - KLJNParams.uTh uDC) / √(p.wireNoiseVariance : ℝ) / √2 =
        -((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / (√2 * p.wireNoiseRMS)) := by
    rw [p.wireNoiseRMS_eq_sqrt_variance]
    field_simp
    ring
  rw [harg, TauCeti.Real.erf_neg]
  ring

/-- Equation (16): `p(U(t) ≥ U_th) = 0.5 * (1 - erf ((U_th - U_DCw) / U_eff))` with
`U_eff = √2 * U_ACw`. -/
theorem exceedanceProb_eq_effectiveNoise (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    exceedanceProb p uDC b =
      0.5 * (1 - TauCeti.Real.erf
        ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / p.wireEffectiveNoise)) := by
  rw [exceedanceProb_eq_erf, p.wireEffectiveNoise_eq]

/-- When `uDC ≠ 0`, replacing `U_eff = √2 * U_ACw` in Equation (16) by the unscaled RMS
`U_ACw` of Equation (13) yields a strictly different probability from `P(U ≥ U_th)`. -/
theorem exceedanceProb_unscaled_rms_ne (p : KLJNParams) {uDC : ℝ} (hu : uDC ≠ 0)
    (b : ExchangeBit) :
    exceedanceProb p uDC b ≠
      0.5 * (1 - TauCeti.Real.erf
        ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / p.wireNoiseRMS)) := by
  rw [exceedanceProb_eq_erf]
  intro heq
  have herf :
      TauCeti.Real.erf
          ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / (√2 * p.wireNoiseRMS)) =
        TauCeti.Real.erf
          ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / p.wireNoiseRMS) := by
    linarith
  have harg := TauCeti.Real.strictMono_erf.injective herf
  have hdiff : KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b ≠ 0 := by
    cases b with
    | LH =>
      have heq_sub : KLJNParams.uTh uDC - p.exchangeVoltageDC uDC .LH =
          -(uDC * (p.rH - p.rL) / (2 * (p.rH + p.rL))) := by
        rw [KLJNParams.exchangeVoltageDC_LH, ← p.uLH_sub_uTh uDC]
        ring
      rw [heq_sub]
      intro hz
      have hmul0 : uDC * (p.rH - p.rL) = 0 :=
        (div_eq_zero_iff.mp (neg_eq_zero.mp hz)).resolve_right
          (mul_ne_zero two_ne_zero p.rH_add_rL_pos.ne')
      rcases mul_eq_zero.mp hmul0 with h0 | h0
      · exact hu h0
      · exact (sub_ne_zero.mpr p.rL_lt_rH.ne') h0
    | HL =>
      have heq_sub : KLJNParams.uTh uDC - p.exchangeVoltageDC uDC .HL =
          uDC * (p.rH - p.rL) / (2 * (p.rH + p.rL)) := by
        rw [KLJNParams.exchangeVoltageDC_HL, p.uTh_sub_uHL uDC]
      rw [heq_sub]
      intro hz
      have hmul0 : uDC * (p.rH - p.rL) = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (mul_ne_zero two_ne_zero p.rH_add_rL_pos.ne')
      rcases mul_eq_zero.mp hmul0 with h0 | h0
      · exact hu h0
      · exact (sub_ne_zero.mpr p.rL_lt_rH.ne') h0
  have hrms : p.wireNoiseRMS ≠ 0 := p.wireNoiseRMS_pos.ne'
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsqrt2_ne_one : √2 ≠ 1 := by
    intro hsq
    have hpow : (√2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt zero_le_two, one_pow] at hpow
    norm_num at hpow
  field_simp at harg
  exact absurd harg.symm hsqrt2_ne_one

/-- Connection to physical wire-voltage realizations: under independent Gaussian thermal noises,
`P(U ≥ U_th)` equals `exceedanceProb`. -/
theorem exceedanceProb_eq_wireVoltage_prob (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance b.toPair.1)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b.toPair.2)) P) :
    P.real {ω | KLJNParams.uTh uDC ≤ wireVoltage p b.toPair.1 b.toPair.2 uDC 0 uAn uBn ω} =
      exceedanceProb p uDC b :=
  (hasLaw_wireVoltage_exchangeBit p uDC b hInd hA hB).measureReal_eq
    (p := fun y : ℝ => KLJNParams.uTh uDC ≤ y) measurableSet_Ici

/-- Since the Gaussian wire voltage is atomless, strict exceedance `P(U > U_th)` also equals
`exceedanceProb`. -/
theorem exceedanceProb_eq_wireVoltage_gt_prob (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {uAn uBn : Ω → ℝ}
    (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance b.toPair.1)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b.toPair.2)) P) :
    P.real {ω | KLJNParams.uTh uDC < wireVoltage p b.toPair.1 b.toPair.2 uDC 0 uAn uBn ω} =
      exceedanceProb p uDC b := by
  have hstrict :
      P.real {ω | KLJNParams.uTh uDC < wireVoltage p b.toPair.1 b.toPair.2 uDC 0 uAn uBn ω} =
        (gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance).real
          (Set.Ioi (KLJNParams.uTh uDC)) :=
    (hasLaw_wireVoltage_exchangeBit p uDC b hInd hA hB).measureReal_eq
      (p := fun y : ℝ => KLJNParams.uTh uDC < y) measurableSet_Ioi
  rw [hstrict,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ p.wireNoiseVariance_ne_zero,
    exceedanceProb,
    TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf _ p.wireNoiseVariance_ne_zero]

/-- `exceedanceProb` always lies strictly inside `(0, 1)`. -/
theorem exceedanceProb_mem_Ioo (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    exceedanceProb p uDC b ∈ Set.Ioo 0 1 := by
  rw [exceedanceProb_eq_erf]
  have habs : |TauCeti.Real.erf
      ((KLJNParams.uTh uDC - p.exchangeVoltageDC uDC b) / (√2 * p.wireNoiseRMS))| < 1 :=
    TauCeti.Real.abs_erf_lt_one _
  rcases abs_lt.mp habs with ⟨h1, h2⟩
  constructor <;> linarith

theorem exceedanceProb_pos (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    0 < exceedanceProb p uDC b :=
  (exceedanceProb_mem_Ioo p uDC b).1

theorem exceedanceProb_lt_one (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    exceedanceProb p uDC b < 1 :=
  (exceedanceProb_mem_Ioo p uDC b).2

/-- At zero DC bias (`U_DC = 0`), the single-sample exceedance probability is `1 / 2`. -/
theorem exceedanceProb_zero (p : KLJNParams) (b : ExchangeBit) :
    exceedanceProb p 0 b = 1 / 2 := by
  rw [exceedanceProb_eq_erf]
  have hmean : p.exchangeVoltageDC 0 b = 0 := by
    cases b <;> simp [KLJNParams.uLH_eq, KLJNParams.uHL_eq]
  rw [KLJNParams.uTh_eq, hmean, zero_div, sub_self, zero_div, TauCeti.Real.erf_zero]
  norm_num

/-- Symmetry between `LH` and `HL`: `p(U ≥ U_th | HL) = 1 - p(U ≥ U_th | LH)`. -/
theorem exceedanceProb_HL_eq_one_sub_LH (p : KLJNParams) (uDC : ℝ) :
    exceedanceProb p uDC .HL = 1 - exceedanceProb p uDC .LH := by
  rw [exceedanceProb_eq_erf, exceedanceProb_eq_erf, KLJNParams.exchangeVoltageDC_LH,
    KLJNParams.exchangeVoltageDC_HL]
  have hmid : KLJNParams.uTh uDC - p.uHL uDC = -(KLJNParams.uTh uDC - p.uLH uDC) := by
    linarith [p.uTh_eq_midpoint uDC]
  rw [hmid, neg_div, TauCeti.Real.erf_neg]
  ring

/-- For `0 < uDC`, single-sample exceedance in `LH` strictly exceeds `1 / 2`. -/
theorem half_lt_exceedanceProb_LH (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) :
    1 / 2 < exceedanceProb p uDC .LH := by
  rw [exceedanceProb_eq_erf, KLJNParams.exchangeVoltageDC_LH]
  have hden : 0 < √2 * p.wireNoiseRMS :=
    mul_pos (Real.sqrt_pos.mpr zero_lt_two) p.wireNoiseRMS_pos
  have harg : (p.uLH uDC - KLJNParams.uTh uDC) / (√2 * p.wireNoiseRMS) > 0 :=
    div_pos (sub_pos.mpr (p.uTh_lt_uLH hu)) hden
  have herf :
      TauCeti.Real.erf ((KLJNParams.uTh uDC - p.uLH uDC) / (√2 * p.wireNoiseRMS)) < 0 := by
    have hsw : (KLJNParams.uTh uDC - p.uLH uDC) / (√2 * p.wireNoiseRMS) =
        -((p.uLH uDC - KLJNParams.uTh uDC) / (√2 * p.wireNoiseRMS)) := by
      ring
    rw [hsw, TauCeti.Real.erf_neg]
    linarith [TauCeti.Real.erf_pos harg]
  linarith

/-- For `0 < uDC`, single-sample exceedance in `HL` is strictly below `1 / 2`. -/
theorem exceedanceProb_HL_lt_half (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) :
    exceedanceProb p uDC .HL < 1 / 2 := by
  rw [exceedanceProb_HL_eq_one_sub_LH]
  linarith [half_lt_exceedanceProb_LH p hu]

/-- Single-sample exceedance probability packaged as a `unitInterval` coin bias. -/
def exceedanceUnit (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) : I :=
  ⟨exceedanceProb p uDC b, (exceedanceProb_mem_Ioo p uDC b).1.le,
    (exceedanceProb_mem_Ioo p uDC b).2.le⟩

@[simp] theorem coe_exceedanceUnit (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    ((exceedanceUnit p uDC b : I) : ℝ) = exceedanceProb p uDC b := by
  rfl

theorem exceedanceUnit_HL_eq_symm (p : KLJNParams) (uDC : ℝ) :
    exceedanceUnit p uDC .HL = σ (exceedanceUnit p uDC .LH) := by
  ext
  rw [coe_exceedanceUnit, unitInterval.coe_symm_eq, coe_exceedanceUnit,
    exceedanceProb_HL_eq_one_sub_LH]

/-! ### Threshold detector and majority decision rule (Equation (14)) -/

/-- Eve's three-way decision on a single exchanged bit: `guessLH` (`γ > 0.5`), `guessHL`
(`γ < 0.5`), or `undetermined` (`γ = 0.5`). -/
inductive EveDecision : Type
  | guessLH
  | guessHL
  | undetermined
  deriving DecidableEq, Inhabited

namespace EveDecision

/-- Target decision matching an actual `ExchangeBit`. -/
def ofExchangeBit : ExchangeBit → EveDecision
  | .LH => .guessLH
  | .HL => .guessHL

@[simp] theorem ofExchangeBit_LH : ofExchangeBit .LH = .guessLH := by rfl
@[simp] theorem ofExchangeBit_HL : ofExchangeBit .HL = .guessHL := by rfl

/-- Equivalence with `Option Bool` (`none ↦ undetermined`, `some true ↦ guessLH`,
`some false ↦ guessHL`). -/
def equivOptionBool : EveDecision ≃ Option Bool where
  toFun
    | .guessLH => some true
    | .guessHL => some false
    | .undetermined => none
  invFun
    | some true => .guessLH
    | some false => .guessHL
    | none => .undetermined
  left_inv d := by cases d <;> rfl
  right_inv o := by rcases o with _ | (_ | _) <;> rfl

instance instFintype : Fintype EveDecision :=
  Fintype.ofEquiv (Option Bool) equivOptionBool.symm

instance instMeasurableSpace : MeasurableSpace EveDecision := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace EveDecision :=
  ⟨fun _ => trivial⟩

end EveDecision

/-- Fraction `γ = N⁺ / N` of threshold-exceeding Boolean indicators (Equation (14)). -/
def aboveFractionBits {N : ℕ} (bits : Fin N → Bool) : ℝ :=
  (Cslib.BitString.weight bits : ℝ) / N

/-- Threshold indicators `decide (th ≤ samples i)` for `N` wire-voltage samples. -/
def thresholdBits (th : ℝ) {N : ℕ} (samples : Fin N → ℝ) : Fin N → Bool :=
  fun i => decide (th ≤ samples i)

/-- Count `N⁺` of samples satisfying `th ≤ samples i`. -/
def aboveCount (th : ℝ) {N : ℕ} (samples : Fin N → ℝ) : ℕ :=
  Cslib.BitString.weight (thresholdBits th samples)

/-- Empirical exceedance fraction `γ = N⁺ / N` (Equation (14)) on real-valued voltage samples. -/
def aboveFraction (th : ℝ) {N : ℕ} (samples : Fin N → ℝ) : ℝ :=
  aboveFractionBits (thresholdBits th samples)

/-- Eve's guessing rule on thresholded bits (`LH` for `> 1/2`, `HL` for `< 1/2`, `undetermined`
on an exact tie). -/
def decisionOfBits {N : ℕ} (bits : Fin N → Bool) : EveDecision :=
  let w := Cslib.BitString.weight bits
  if N < 2 * w then .guessLH
  else if 2 * w < N then .guessHL
  else .undetermined

/-- Eve's end-to-end decision from `N` wire-voltage samples using threshold `th`
(Section 2.2 steps i–iii). -/
def eveGuess (th : ℝ) {N : ℕ} (samples : Fin N → ℝ) : EveDecision :=
  decisionOfBits (thresholdBits th samples)

theorem decisionOfBits_eq_guessLH_iff_strictMajority {N : ℕ} (bits : Fin N → Bool) :
    decisionOfBits bits = .guessLH ↔ Cslib.strictMajority N bits = true := by
  rw [decisionOfBits, Cslib.strictMajority_eq_true_iff]
  split_ifs with h1 h2
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [false_iff]
    omega
  · simp only [false_iff]
    omega

theorem decisionOfBits_eq_guessHL_iff_strictMajority_not {N : ℕ} (bits : Fin N → Bool) :
    decisionOfBits bits = .guessHL ↔ Cslib.strictMajority N (fun i => !bits i) = true := by
  rw [decisionOfBits, Cslib.strictMajority_eq_true_iff, Cslib.BitString.weight_not,
    Fintype.card_fin]
  have hle : Cslib.BitString.weight bits ≤ N := Cslib.BitString.weight_le_length bits
  split_ifs with h1 h2
  · simp only [false_iff]
    omega
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [false_iff]
    omega

theorem decisionOfBits_eq_undetermined_iff {N : ℕ} (bits : Fin N → Bool) :
    decisionOfBits bits = .undetermined ↔ 2 * Cslib.BitString.weight bits = N := by
  rw [decisionOfBits]
  split_ifs with h1 h2
  · simp only [false_iff]
    omega
  · simp only [false_iff]
    omega
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem decisionOfBits_ne_undetermined_of_odd {m : ℕ} (bits : Fin (2 * m + 1) → Bool) :
    decisionOfBits bits ≠ .undetermined := by
  rw [ne_eq, decisionOfBits_eq_undetermined_iff]
  omega

theorem decisionOfBits_eq_guessLH_iff_half_lt_fraction {N : ℕ} (hN : 0 < N)
    (bits : Fin N → Bool) :
    decisionOfBits bits = .guessLH ↔ 1 / 2 < aboveFractionBits bits := by
  rw [decisionOfBits_eq_guessLH_iff_strictMajority, Cslib.strictMajority_eq_true_iff,
    aboveFractionBits]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [lt_div_iff₀ hNr, div_mul_eq_mul_div, one_mul, div_lt_iff₀ zero_lt_two]
  norm_cast
  omega

theorem decisionOfBits_eq_guessHL_iff_fraction_lt_half {N : ℕ} (hN : 0 < N)
    (bits : Fin N → Bool) :
    decisionOfBits bits = .guessHL ↔ aboveFractionBits bits < 1 / 2 := by
  rw [decisionOfBits_eq_guessHL_iff_strictMajority_not, Cslib.strictMajority_eq_true_iff,
    Cslib.BitString.weight_not, Fintype.card_fin, aboveFractionBits]
  have hle : Cslib.BitString.weight bits ≤ N := Cslib.BitString.weight_le_length bits
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_lt_iff₀ hNr, div_mul_eq_mul_div, one_mul, lt_div_iff₀ zero_lt_two]
  norm_cast
  omega

theorem decisionOfBits_eq_undetermined_iff_fraction_eq_half {N : ℕ} (hN : 0 < N)
    (bits : Fin N → Bool) :
    decisionOfBits bits = .undetermined ↔ aboveFractionBits bits = 1 / 2 := by
  rw [decisionOfBits_eq_undetermined_iff, aboveFractionBits]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [div_eq_iff hNr, div_mul_eq_mul_div, one_mul, eq_div_iff zero_lt_two.ne']
  norm_cast
  omega

/-! ### Private binomial majority helpers over `iid (coin q) N` -/

private theorem iid_coin_toReal_eq_bernoulliWeight (q : I) (N : ℕ) (v : Fin N → Bool) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N) v).toReal =
      Cslib.BitString.bernoulliWeight (q : ℝ) v := by
  rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod, Cslib.BitString.bernoulliWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Cslib.Probability.PMF.coin_apply_toReal q (v i)

private theorem iid_coin_weight_toReal (q : I) (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
      {v | P (Cslib.BitString.weight v)}).toReal =
        ∑ k ∈ range (N + 1) with P k,
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  have havg :
      ∑ v : Fin N → Bool,
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N) v).toReal *
            (if v ∈ {v | P (Cslib.BitString.weight v)} then 1 else 0) =
        Cslib.BitString.bernoulliAverage (q : ℝ)
          (fun v : Fin N → Bool => if P (Cslib.BitString.weight v) then (1 : ℝ) else 0) := by
    rw [Cslib.BitString.bernoulliAverage]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [iid_coin_toReal_eq_bernoulliWeight]
    simp only [Set.mem_ofPred_eq]
  rw [havg, Cslib.BitString.bernoulliAverage_comp_weight (q : ℝ)
    (fun k => if P k then (1 : ℝ) else 0), Fintype.card_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

private theorem iid_coin_strictMajority_toReal (q : I) (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
      {v | Cslib.strictMajority N v = true}).toReal =
        ∑ k ∈ range (N + 1) with N / 2 < k,
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) := by
  have hev : {v : Fin N → Bool | Cslib.strictMajority N v = true} =
      {v : Fin N → Bool | N / 2 < Cslib.BitString.weight v} := by
    ext v
    exact Cslib.strictMajority_eq_true_iff
  rw [hev]
  exact iid_coin_weight_toReal q N (fun k => N / 2 < k)

private theorem iid_coin_strictMinority_toReal (q : I) (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
      {v | 2 * Cslib.BitString.weight v < N}).toReal =
        ∑ k ∈ range (N + 1) with 2 * k < N,
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) :=
  iid_coin_weight_toReal q N (fun k => 2 * k < N)

private theorem iid_coin_tie_toReal (q : I) (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
      {v | 2 * Cslib.BitString.weight v = N}).toReal =
        ∑ k ∈ range (N + 1) with 2 * k = N,
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) :=
  iid_coin_weight_toReal q N (fun k => 2 * k = N)

private theorem map_not_coin (q : I) :
    (Cslib.Probability.PMF.coin q).map Bool.not = Cslib.Probability.PMF.coin (σ q) := by
  apply Cslib.Probability.PMF.ext_bool
  rw [_root_.PMF.map_apply, Cslib.Probability.PMF.coin_apply, tsum_bool]
  simp [unitInterval.coe_symm_eq, Cslib.Probability.PMF.coin_apply]

private theorem map_not_iid_coin (q : I) (N : ℕ) :
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).map (fun v i => !v i) =
      Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (σ q)) N := by
  rw [← Cslib.Probability.PMF.iid_map, map_not_coin]

private theorem sum_strictMajority_add_tie_add_strictMinority (q : I) (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
        {v | Cslib.strictMajority N v = true}).toReal +
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
        {v | 2 * Cslib.BitString.weight v = N}).toReal +
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
        {v | 2 * Cslib.BitString.weight v < N}).toReal = 1 := by
  rw [iid_coin_strictMajority_toReal, iid_coin_tie_toReal, iid_coin_strictMinority_toReal]
  let f : ℕ → ℝ := fun k => (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k)
  change (∑ k ∈ range (N + 1) with N / 2 < k, f k) +
      (∑ k ∈ range (N + 1) with 2 * k = N, f k) +
      (∑ k ∈ range (N + 1) with 2 * k < N, f k) = 1
  have hdisj1 : Disjoint (range (N + 1) |>.filter fun k => N / 2 < k)
      (range (N + 1) |>.filter fun k => 2 * k = N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter] at hk1 hk2
    omega
  have hdisj2 : Disjoint ((range (N + 1) |>.filter fun k => N / 2 < k) ∪
      (range (N + 1) |>.filter fun k => 2 * k = N))
      (range (N + 1) |>.filter fun k => 2 * k < N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk1
    rw [Finset.mem_filter] at hk2
    rcases hk1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hunion : ((range (N + 1) |>.filter fun k => N / 2 < k) ∪
      (range (N + 1) |>.filter fun k => 2 * k = N)) ∪
      (range (N + 1) |>.filter fun k => 2 * k < N) = range (N + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases lt_trichotomy (2 * k) N with hlt | heq | hgt
      · exact Or.inr ⟨hk, hlt⟩
      · exact Or.inl (Or.inr ⟨hk, heq⟩)
      · exact Or.inl (Or.inl ⟨hk, by omega⟩)
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
  exact Cslib.sum_choose_mul_pow_eq_one N (q : ℝ)

private theorem strictMinority_eq_reflected_sum (q : I) (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
      {v | 2 * Cslib.BitString.weight v < N}).toReal =
        ∑ k ∈ range (N + 1) with N / 2 < k,
          (N.choose k : ℝ) * (q : ℝ) ^ (N - k) * (1 - q) ^ k := by
  rw [iid_coin_strictMinority_toReal]
  refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨N - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp hk.1
    rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]

private theorem iid_coin_strictMinority_lt_strictMajority {q : I} (hq : 1 / 2 < (q : ℝ))
    {N : ℕ} (hN : 0 < N) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
        {v | 2 * Cslib.BitString.weight v < N}).toReal <
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
        {v | Cslib.strictMajority N v = true}).toReal := by
  rw [strictMinority_eq_reflected_sum, iid_coin_strictMajority_toReal]
  have h1mq : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have hlt : 1 - (q : ℝ) < (q : ℝ) := by linarith
  have hle : ∀ k ∈ (range (N + 1) |>.filter fun k => N / 2 < k),
      (N.choose k : ℝ) * (q : ℝ) ^ (N - k) * (1 - q) ^ k ≤
        (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hexp : N - k + (2 * k - N) = k := by omega
    have hpow : (1 - (q : ℝ)) ^ (2 * k - N) ≤ (q : ℝ) ^ (2 * k - N) :=
      pow_le_pow_left₀ h1mq hlt.le _
    have hLHS : (N.choose k : ℝ) * (q : ℝ) ^ (N - k) * (1 - q) ^ k =
        ((N.choose k : ℝ) * (q : ℝ) ^ (N - k) * (1 - q) ^ (N - k)) *
          (1 - (q : ℝ)) ^ (2 * k - N) := by
      have h1mk : (1 - (q : ℝ)) ^ k =
          (1 - (q : ℝ)) ^ (N - k) * (1 - (q : ℝ)) ^ (2 * k - N) := by
        rw [← pow_add, hexp]
      rw [h1mk]
      ring
    have hRHS : (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) =
        ((N.choose k : ℝ) * (q : ℝ) ^ (N - k) * (1 - q) ^ (N - k)) *
          (q : ℝ) ^ (2 * k - N) := by
      have hkpow : (q : ℝ) ^ k = (q : ℝ) ^ (N - k) * (q : ℝ) ^ (2 * k - N) := by
        rw [← pow_add, hexp]
      rw [hkpow]
      ring
    rw [hLHS, hRHS]
    refine mul_le_mul_of_nonneg_left hpow ?_
    have hq0 : 0 ≤ (q : ℝ) := q.2.1
    positivity
  refine Finset.sum_lt_sum hle ⟨N, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), by omega⟩
  · have hpow : (1 - (q : ℝ)) ^ N < (q : ℝ) ^ N := pow_lt_pow_left₀ hlt h1mq hN.ne'
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul]
    exact hpow

private theorem one_sub_exp_le_iid_coin_strictMajority {q : I} (hq : 1 / 2 ≤ (q : ℝ))
    {N : ℕ} (hN : 0 < N) :
    1 - Real.exp (-2 * (N : ℝ) * ((q : ℝ) - 1 / 2) ^ 2) ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
        {v | Cslib.strictMajority N v = true}).toReal := by
  have hcompl :
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
          {v | Cslib.strictMajority N v = true}).toReal +
        ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
          {v | Cslib.strictMajority N v = false}).toReal = 1 := by
    have heq : {v : Fin N → Bool | Cslib.strictMajority N v = true}ᶜ =
        {v : Fin N → Bool | Cslib.strictMajority N v = false} := by
      ext v
      simp
    rw [← heq]
    exact Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl _ _
  have hfail :
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin q) N).toOuterMeasure
          {v | Cslib.strictMajority N v = false}).toReal =
        ∑ k ∈ range (N + 1) with k ≤ N / 2,
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) := by
    have hev : {v : Fin N → Bool | Cslib.strictMajority N v = false} =
        {v : Fin N → Bool | Cslib.BitString.weight v ≤ N / 2} := by
      ext v
      exact Cslib.strictMajority_eq_false_iff
    rw [hev]
    exact iid_coin_weight_toReal q N (fun k => k ≤ N / 2)
  let t : ℝ := (N : ℝ) * ((q : ℝ) - 1 / 2)
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hq)
  have hsub :
      ∑ k ∈ range (N + 1) with k ≤ N / 2,
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) ≤
        ∑ k ∈ range (N + 1) with t ≤ (N : ℝ) * (q : ℝ) - ((k : ℕ) : ℝ),
          (N.choose k : ℝ) * (q : ℝ) ^ k * (1 - q) ^ (N - k) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => ?_)
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hk_real : (k : ℝ) ≤ (N : ℝ) / 2 :=
        (le_div_iff₀ zero_lt_two).mpr (by exact_mod_cast (by omega : k * 2 ≤ N))
      dsimp only [t]
      linarith
    · have hq0 : 0 ≤ (q : ℝ) := q.2.1
      have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
      positivity
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le N q.2.1 q.2.2 ht0
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp_eq : -2 * t ^ 2 / (N : ℝ) = -2 * (N : ℝ) * ((q : ℝ) - 1 / 2) ^ 2 := by
    dsimp only [t]
    field_simp
  rw [hexp_eq] at hhoeff
  linarith

/-! ### Continuous-to-discrete Gaussian-to-coin pushforward -/

/-- Joint probability measure of `N` independent wire-voltage samples in exchange state `b` under
parameters `p` and Alice DC offset `uDC`. -/
def sampleMeasure (p : KLJNParams) (uDC : ℝ) (N : ℕ) (b : ExchangeBit) :
    Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance

instance isProbabilityMeasure_sampleMeasure (p : KLJNParams) (uDC : ℝ) (N : ℕ)
    (b : ExchangeBit) : IsProbabilityMeasure (sampleMeasure p uDC N b) := by
  rw [sampleMeasure]
  infer_instance

private theorem measurable_threshold_single (c : ℝ) :
    Measurable fun x : ℝ => decide (c ≤ x) := by
  classical
  intro s _
  have hpre :
      (fun x : ℝ => decide (c ≤ x)) ⁻¹' s =
        (if true ∈ s then Set.Ici c else ∅) ∪ (if false ∈ s then Set.Iio c else ∅) := by
    ext x
    by_cases hx : c ≤ x
    · simp [hx]
    · simp [hx, lt_of_not_ge hx]
  rw [hpre]
  apply MeasurableSet.union <;> split_ifs
  · exact measurableSet_Ici
  · exact MeasurableSet.empty
  · exact measurableSet_Iio
  · exact MeasurableSet.empty

theorem measurable_thresholdBits (th : ℝ) (N : ℕ) :
    Measurable (thresholdBits th : (Fin N → ℝ) → (Fin N → Bool)) :=
  measurable_pi_iff.mpr fun i => (measurable_threshold_single th).comp (measurable_pi_apply i)

private theorem measurable_eveGuess (th : ℝ) (N : ℕ) :
    Measurable (eveGuess th : (Fin N → ℝ) → EveDecision) :=
  Measurable.of_discrete.comp (measurable_thresholdBits th N)

/-- Pushing the `N`-sample Gaussian wire-voltage measure forward along thresholding at `U_th`
produces the exact discrete `iid (coin (exceedanceUnit p uDC b)) N` law. -/
theorem map_thresholdBits_sampleMeasure (p : KLJNParams) (uDC : ℝ) (N : ℕ)
    (b : ExchangeBit) :
    (sampleMeasure p uDC N b).map (thresholdBits (KLJNParams.uTh uDC)) =
      (Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.coin (exceedanceUnit p uDC b)) N).toMeasure := by
  have hmeas_one : Measurable fun x : ℝ => decide (KLJNParams.uTh uDC ≤ x) :=
    measurable_threshold_single (KLJNParams.uTh uDC)
  have hcoord :
      MeasurePreserving (fun x : ℝ => decide (KLJNParams.uTh uDC ≤ x))
        (gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance)
        (Cslib.Probability.PMF.coin (exceedanceUnit p uDC b)).toMeasure := by
    refine ⟨hmeas_one, Measure.ext_of_singleton fun c => ?_⟩
    rw [Measure.map_apply hmeas_one (measurableSet_singleton c),
      _root_.PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
      Cslib.Probability.PMF.coin_apply, coe_exceedanceUnit]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpre : (fun x : ℝ => decide (KLJNParams.uTh uDC ≤ x)) ⁻¹' {false} =
          (Set.Ici (KLJNParams.uTh uDC))ᶜ := by
        ext x
        simp
      rw [hpre, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ]
      have hq :
          (gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance)
              (Set.Ici (KLJNParams.uTh uDC)) =
            ENNReal.ofReal (exceedanceProb p uDC b) := by
        rw [exceedanceProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hq, ENNReal.ofReal_sub _ (exceedanceProb_pos p uDC b).le, ENNReal.ofReal_one]
    · simp only [↓reduceIte]
      have hpre : (fun x : ℝ => decide (KLJNParams.uTh uDC ≤ x)) ⁻¹' {true} =
          Set.Ici (KLJNParams.uTh uDC) := by
        ext x
        simp
      rw [hpre, exceedanceProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpi := (MeasureTheory.measurePreserving_pi
    (fun _ : Fin N => gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance)
    (fun _ : Fin N => (Cslib.Probability.PMF.coin (exceedanceUnit p uDC b)).toMeasure)
    (fun _ => hcoord)).map_eq
  rw [sampleMeasure]
  change (Measure.pi _).map (thresholdBits (KLJNParams.uTh uDC)) = _
  rw [show (thresholdBits (KLJNParams.uTh uDC) : (Fin N → ℝ) → (Fin N → Bool)) =
      fun x i => decide (KLJNParams.uTh uDC ≤ x i) from rfl, hpi,
    ← Cslib.Probability.PMF.toMeasure_pi, ← Cslib.Probability.PMF.iid_eq_pi]

/-- On any probability space `(Ω, P)` with `N` independent Gaussian wire-voltage samples
`U : Fin N → Ω → ℝ`, the thresholded bit vector has exact law
`iid (coin (exceedanceUnit p uDC b)) N`. -/
theorem hasLaw_thresholdBits_of_iIndepFun (p : KLJNParams) (uDC : ℝ) {N : ℕ}
    (b : ExchangeBit) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {U : Fin N → Ω → ℝ} (hInd : iIndepFun U P)
    (hLaw : ∀ i, HasLaw (U i)
      (gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance) P) :
    HasLaw (fun ω => thresholdBits (KLJNParams.uTh uDC) (fun i => U i ω))
      (Cslib.Probability.PMF.iid
        (Cslib.Probability.PMF.coin (exceedanceUnit p uDC b)) N).toMeasure P := by
  have hpi := hInd.hasLaw_pi hLaw
  have hcomp := (hasLaw_map (measurable_thresholdBits (KLJNParams.uTh uDC) N).aemeasurable).comp hpi
  have heq : (thresholdBits (KLJNParams.uTh uDC) ∘ fun ω i => U i ω) =
      fun ω => thresholdBits (KLJNParams.uTh uDC) (fun i => U i ω) := rfl
  rw [heq, ← sampleMeasure, map_thresholdBits_sampleMeasure] at hcomp
  exact hcomp

/-! ### Attack success probability and Equation (15) strong law -/

private theorem sum_exchangeBit_prior_eq_one (prior : PMF ExchangeBit) :
    prior .LH + prior .HL = 1 := by
  have hts := prior.tsum_coe
  rw [tsum_fintype, Fintype.sum_equiv ExchangeBit.equivBool
    (fun b => prior b) (fun b => prior (ExchangeBit.ofBool b)) (fun b => by cases b <;> simp),
    Fintype.sum_bool, ExchangeBit.ofBool_true, ExchangeBit.ofBool_false] at hts
  exact hts

/-- Joint probability distribution of a single KLJN bit exchange round `(b, samples)` where the bit
`b : ExchangeBit` is drawn from `prior` and `N` independent wire-voltage samples are observed. -/
def bitExchangeRoundMeasure (p : KLJNParams) (uDC : ℝ) (N : ℕ) (prior : PMF ExchangeBit) :
    Measure (ExchangeBit × (Fin N → ℝ)) :=
  prior .LH • (Measure.dirac .LH).prod (sampleMeasure p uDC N .LH) +
    prior .HL • (Measure.dirac .HL).prod (sampleMeasure p uDC N .HL)

instance isProbabilityMeasure_bitExchangeRoundMeasure (p : KLJNParams) (uDC : ℝ) (N : ℕ)
    (prior : PMF ExchangeBit) :
    IsProbabilityMeasure (bitExchangeRoundMeasure p uDC N prior) := by
  refine ⟨?_⟩
  simp only [bitExchangeRoundMeasure, add_apply, smul_apply, ← Set.univ_prod_univ,
    Measure.prod_prod, measure_univ, mul_one, smul_eq_mul, sum_exchangeBit_prior_eq_one]

/-- Boolean indicator of whether Eve's decision correctly matches the exchanged bit `z.1`. -/
def isCorrectGuess (th : ℝ) {N : ℕ} (z : ExchangeBit × (Fin N → ℝ)) : Bool :=
  decide (eveGuess th z.2 = EveDecision.ofExchangeBit z.1)

private theorem measurableSet_isCorrectGuess (th : ℝ) (N : ℕ) :
    MeasurableSet {z : ExchangeBit × (Fin N → ℝ) | isCorrectGuess th z = true} := by
  have heve := measurable_eveGuess th N
  have hLH : MeasurableSet {s : Fin N → ℝ | eveGuess th s = .guessLH} :=
    heve (measurableSet_singleton EveDecision.guessLH)
  have hHL : MeasurableSet {s : Fin N → ℝ | eveGuess th s = .guessHL} :=
    heve (measurableSet_singleton EveDecision.guessHL)
  have hS : {z : ExchangeBit × (Fin N → ℝ) | isCorrectGuess th z = true} =
      (({ExchangeBit.LH} ×ˢ {s | eveGuess th s = .guessLH}) ∪
        ({ExchangeBit.HL} ×ˢ {s | eveGuess th s = .guessHL})) := by
    ext ⟨b, s⟩
    cases b <;> simp [isCorrectGuess]
  rw [hS]
  exact ((measurableSet_singleton ExchangeBit.LH).prod hLH).union
    ((measurableSet_singleton ExchangeBit.HL).prod hHL)

theorem measurable_isCorrectGuess (th : ℝ) (N : ℕ) :
    Measurable (fun z : ExchangeBit × (Fin N → ℝ) =>
      if isCorrectGuess th z = true then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_isCorrectGuess th N) measurable_const measurable_const

/-- Conditional probability that Eve's detector outputs the correct guess given exchanged bit `b`
with `N` samples. -/
def bitGuessSuccessProbAt (p : KLJNParams) (uDC : ℝ) (N : ℕ) (b : ExchangeBit) : ℝ :=
  (sampleMeasure p uDC N b).real
    {s | eveGuess (KLJNParams.uTh uDC) s = EveDecision.ofExchangeBit b}

/-- Conditional probability that Eve's detector is undetermined (exact `50/50` tie) given bit `b`
with `N` samples. -/
def bitGuessTieProbAt (p : KLJNParams) (uDC : ℝ) (N : ℕ) (b : ExchangeBit) : ℝ :=
  (sampleMeasure p uDC N b).real {s | eveGuess (KLJNParams.uTh uDC) s = .undetermined}

/-- Conditional probability that Eve's detector outputs the wrong definite guess given `LH` with
`N` samples. -/
def bitGuessWrongProbLH (p : KLJNParams) (uDC : ℝ) (N : ℕ) : ℝ :=
  (sampleMeasure p uDC N .LH).real {s | eveGuess (KLJNParams.uTh uDC) s = .guessHL}

/-- Eve's bit-guessing success probability (identical across `LH`, `HL`, and arbitrary priors). -/
def bitGuessSuccessProb (p : KLJNParams) (uDC : ℝ) (N : ℕ) : ℝ :=
  bitGuessSuccessProbAt p uDC N .LH

/-- Eve's success probability when exact ties (`γ = 0.5`) are broken by a fair coin flip. -/
def bitGuessSuccessProbTieBreak (p : KLJNParams) (uDC : ℝ) (N : ℕ) : ℝ :=
  bitGuessSuccessProb p uDC N + bitGuessTieProbAt p uDC N .LH / 2

private theorem sampleMeasure_preimage_eq (p : KLJNParams) (uDC : ℝ) (N : ℕ) (b : ExchangeBit)
    (S : Set (Fin N → ℝ)) (T : Set (Fin N → Bool))
    (hpre : S = thresholdBits (KLJNParams.uTh uDC) ⁻¹' T) :
    (sampleMeasure p uDC N b).real S =
      (_root_.PMF.toOuterMeasure
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p uDC b)) N)
        T).toReal := by
  have hm : MeasurableSet T := (Set.to_countable T).measurableSet
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_thresholdBits (KLJNParams.uTh uDC) N) hm,
    map_thresholdBits_sampleMeasure,
    _root_.PMF.toMeasure_apply _ hm, ← _root_.PMF.toOuterMeasure_apply]

theorem bitGuessSuccessProbAt_LH_eq_strictMajority (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProbAt p uDC N .LH =
      (_root_.PMF.toOuterMeasure
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p uDC .LH)) N)
        {v | Cslib.strictMajority N v = true}).toReal := by
  rw [bitGuessSuccessProbAt, EveDecision.ofExchangeBit_LH]
  refine sampleMeasure_preimage_eq p uDC N .LH _ _ ?_
  ext s
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, eveGuess,
    decisionOfBits_eq_guessLH_iff_strictMajority]

theorem bitGuessSuccessProbAt_HL_eq_LH (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProbAt p uDC N .HL = bitGuessSuccessProb p uDC N := by
  rw [bitGuessSuccessProbAt, EveDecision.ofExchangeBit_HL, bitGuessSuccessProb,
    bitGuessSuccessProbAt_LH_eq_strictMajority]
  have hpre : {s : Fin N → ℝ | eveGuess (KLJNParams.uTh uDC) s = .guessHL} =
      (thresholdBits (KLJNParams.uTh uDC)) ⁻¹'
        ((fun v : Fin N → Bool => fun i => !v i) ⁻¹'
          {w : Fin N → Bool | Cslib.strictMajority N w = true}) := by
    ext s
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, eveGuess,
      decisionOfBits_eq_guessHL_iff_strictMajority_not]
  rw [sampleMeasure_preimage_eq p uDC N .HL _ _ hpre, ← _root_.PMF.toOuterMeasure_map_apply,
    map_not_iid_coin]
  have hsym : σ (exceedanceUnit p uDC .HL) = exceedanceUnit p uDC .LH := by
    rw [exceedanceUnit_HL_eq_symm]
    ext
    simp
  rw [hsym]

theorem bitGuessTieProbAt_LH_eq_coin (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessTieProbAt p uDC N .LH =
      (_root_.PMF.toOuterMeasure
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p uDC .LH)) N)
        {v | 2 * Cslib.BitString.weight v = N}).toReal := by
  rw [bitGuessTieProbAt]
  refine sampleMeasure_preimage_eq p uDC N .LH _ _ ?_
  ext s
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, eveGuess,
    decisionOfBits_eq_undetermined_iff]

theorem bitGuessWrongProbLH_eq_coin (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessWrongProbLH p uDC N =
      (_root_.PMF.toOuterMeasure
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin (exceedanceUnit p uDC .LH)) N)
        {v | 2 * Cslib.BitString.weight v < N}).toReal := by
  rw [bitGuessWrongProbLH]
  refine sampleMeasure_preimage_eq p uDC N .LH _ _ ?_
  ext s
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, eveGuess,
    decisionOfBits_eq_guessHL_iff_strictMajority_not, Cslib.strictMajority_eq_true_iff,
    Cslib.BitString.weight_not, Fintype.card_fin]
  have hle : Cslib.BitString.weight (thresholdBits (KLJNParams.uTh uDC) s) ≤ N :=
    Cslib.BitString.weight_le_length _
  omega

theorem bitGuessSuccessProb_add_tie_add_wrong (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProb p uDC N + bitGuessTieProbAt p uDC N .LH +
        bitGuessWrongProbLH p uDC N = 1 := by
  rw [bitGuessSuccessProb, bitGuessSuccessProbAt_LH_eq_strictMajority,
    bitGuessTieProbAt_LH_eq_coin, bitGuessWrongProbLH_eq_coin]
  exact sum_strictMajority_add_tie_add_strictMinority _ N

/-- For any prior distribution over `LH` and `HL`, the round-level guessing probability equals
`bitGuessSuccessProb p uDC N`. -/
theorem bitGuessSuccessProb_roundMeasure (p : KLJNParams) (uDC : ℝ) (N : ℕ)
    (prior : PMF ExchangeBit) :
    (bitExchangeRoundMeasure p uDC N prior).real
        {z | isCorrectGuess (KLJNParams.uTh uDC) z = true} =
      bitGuessSuccessProb p uDC N := by
  let S : Set (ExchangeBit × (Fin N → ℝ)) :=
    {z | isCorrectGuess (KLJNParams.uTh uDC) z = true}
  have hmS : MeasurableSet S := measurableSet_isCorrectGuess (KLJNParams.uTh uDC) N
  have hprod_eval (b : ExchangeBit) :
      ((Measure.dirac b).prod (sampleMeasure p uDC N b)) S =
        sampleMeasure p uDC N b
          {s | eveGuess (KLJNParams.uTh uDC) s = EveDecision.ofExchangeBit b} := by
    rw [Measure.prod_apply hmS, lintegral_dirac' _ (measurable_measure_prodMk_left hmS)]
    congr 1
    ext s
    simp [S, isCorrectGuess]
  rw [measureReal_def, bitExchangeRoundMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, hprod_eval .LH, hprod_eval .HL]
  have hLH_eq :
      sampleMeasure p uDC N .LH
          {s | eveGuess (KLJNParams.uTh uDC) s = EveDecision.ofExchangeBit .LH} =
        sampleMeasure p uDC N .HL
          {s | eveGuess (KLJNParams.uTh uDC) s = EveDecision.ofExchangeBit .HL} := by
    have hreal := bitGuessSuccessProbAt_HL_eq_LH p uDC N
    rw [bitGuessSuccessProbAt, bitGuessSuccessProb, bitGuessSuccessProbAt,
      measureReal_def, measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal.symm
  rw [← hLH_eq, ← add_mul, sum_exchangeBit_prior_eq_one prior, one_mul, ← measureReal_def]
  rfl

/-- Strict wrong-guess < right-guess dominance for every sample count `0 < N` when `0 < uDC`. -/
theorem bitGuessWrongProbLH_lt_bitGuessSuccessProb (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC)
    {N : ℕ} (hN : 0 < N) :
    bitGuessWrongProbLH p uDC N < bitGuessSuccessProb p uDC N := by
  rw [bitGuessWrongProbLH_eq_coin, bitGuessSuccessProb, bitGuessSuccessProbAt_LH_eq_strictMajority]
  exact iid_coin_strictMinority_lt_strictMajority (half_lt_exceedanceProb_LH p hu) hN

/-- With fair coin-flip tie-breaking, Eve succeeds with probability strictly above `1 / 2` for every
`0 < N` whenever `0 < uDC`. -/
theorem half_lt_bitGuessSuccessProbTieBreak (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC)
    {N : ℕ} (hN : 0 < N) :
    1 / 2 < bitGuessSuccessProbTieBreak p uDC N := by
  have hsum := bitGuessSuccessProb_add_tie_add_wrong p uDC N
  have hlt := bitGuessWrongProbLH_lt_bitGuessSuccessProb p hu hN
  rw [bitGuessSuccessProbTieBreak]
  linarith

/-- For any odd sample count `2 * m + 1`, exact ties cannot occur and Eve's guessing probability
strictly exceeds `1 / 2` whenever `0 < uDC`. -/
theorem half_lt_bitGuessSuccessProb_odd (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) (m : ℕ) :
    1 / 2 < bitGuessSuccessProb p uDC (2 * m + 1) := by
  have htie : bitGuessTieProbAt p uDC (2 * m + 1) .LH = 0 := by
    rw [bitGuessTieProbAt_LH_eq_coin, iid_coin_tie_toReal]
    exact Finset.sum_eq_zero fun k hk => by
      rw [Finset.mem_filter] at hk
      omega
  have h := half_lt_bitGuessSuccessProbTieBreak p hu (Nat.succ_pos (2 * m))
  rw [bitGuessSuccessProbTieBreak, htie, zero_div, add_zero] at h
  exact h

/-- Conditioned on a determined (non-tie) outcome, Eve guesses correctly with probability strictly
above `1 / 2` for every `0 < N` when `0 < uDC`. -/
theorem half_lt_bitGuessCorrectGivenDetermined (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC)
    {N : ℕ} (hN : 0 < N) :
    1 / 2 < bitGuessSuccessProb p uDC N / (1 - bitGuessTieProbAt p uDC N .LH) := by
  have hsum := bitGuessSuccessProb_add_tie_add_wrong p uDC N
  have hlt := bitGuessWrongProbLH_lt_bitGuessSuccessProb p hu hN
  have hwnn : 0 ≤ bitGuessWrongProbLH p uDC N := measureReal_nonneg
  have hden : 0 < 1 - bitGuessTieProbAt p uDC N .LH := by linarith
  rw [div_lt_div_iff₀ zero_lt_two hden]
  linarith

/-- Explicit Hoeffding exponential lower bound on Eve's bit-guessing probability for `0 ≤ uDC` and
`0 < N`: `1 - exp (-2 * N * (exceedanceProb p uDC .LH - 1 / 2) ^ 2) ≤ bitGuessSuccessProb`. -/
theorem one_sub_exp_le_bitGuessSuccessProb (p : KLJNParams) {uDC : ℝ} (hu : 0 ≤ uDC)
    {N : ℕ} (hN : 0 < N) :
    1 - Real.exp (-2 * (N : ℝ) * (exceedanceProb p uDC .LH - 1 / 2) ^ 2) ≤
      bitGuessSuccessProb p uDC N := by
  have hq : 1 / 2 ≤ ((exceedanceUnit p uDC .LH : I) : ℝ) := by
    rcases hu.eq_or_lt with rfl | hpos
    · rw [coe_exceedanceUnit, exceedanceProb_zero]
    · exact (half_lt_exceedanceProb_LH p hpos).le
  rw [bitGuessSuccessProb, bitGuessSuccessProbAt_LH_eq_strictMajority]
  simpa only [coe_exceedanceUnit] using one_sub_exp_le_iid_coin_strictMajority hq hN

/-- As the number of independent wire-voltage samples `N → ∞`, Eve's bit-guessing success
probability converges to `1` for any positive parasitic DC bias `0 < uDC`. -/
theorem tendsto_bitGuessSuccessProb_atTop_one (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) :
    Tendsto (fun N : ℕ => bitGuessSuccessProb p uDC N) atTop (𝓝 1) := by
  let q := exceedanceProb p uDC .LH
  have hq : 1 / 2 < q := half_lt_exceedanceProb_LH p hu
  let r : ℝ := Real.exp (-2 * (q - 1 / 2) ^ 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr <| by
    have hsq : 0 < (q - 1 / 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq)
    linarith
  have hlim : Tendsto (fun N : ℕ => 1 - r ^ N) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    cases N with
    | zero =>
      simp only [pow_zero, sub_self]
      exact measureReal_nonneg
    | succ N =>
      have hbound := one_sub_exp_le_bitGuessSuccessProb p hu.le (Nat.succ_pos N)
      have hexp : Real.exp (-2 * ((N + 1 : ℕ) : ℝ) * (q - 1 / 2) ^ 2) = r ^ (N + 1) := by
        dsimp only [r]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rwa [hexp] at hbound
  · exact Eventually.of_forall fun N => by
      rw [bitGuessSuccessProb, bitGuessSuccessProbAt]
      exact measureReal_le_one

/-- Equation (15): along any pairwise independent sequence of i.i.d. bit-exchange rounds with
round law `bitExchangeRoundMeasure p uDC N prior`, the empirical correct-guess ratio
`n_cor / n_tot` converges almost surely to `bitGuessSuccessProb p uDC N`. -/
theorem strong_law_guessing_probability (p : KLJNParams) (uDC : ℝ) (N : ℕ)
    (prior : PMF ExchangeBit) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (X : ℕ → Ω → ExchangeBit × (Fin N → ℝ))
    (hInd : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hLaw : ∀ k, HasLaw (X k) (bitExchangeRoundMeasure p uDC N prior) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun nTot : ℕ =>
          (∑ i ∈ range nTot,
            if isCorrectGuess (KLJNParams.uTh uDC) (X i ω) = true then (1 : ℝ) else 0) / nTot)
        atTop (𝓝 (bitGuessSuccessProb p uDC N)) := by
  let g : ExchangeBit × (Fin N → ℝ) → ℝ :=
    fun z => if isCorrectGuess (KLJNParams.uTh uDC) z = true then (1 : ℝ) else 0
  have hg : Measurable g := measurable_isCorrectGuess (KLJNParams.uTh uDC) N
  have hg_int : Integrable g (bitExchangeRoundMeasure p uDC N prior) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 <|
      Eventually.of_forall fun z => by
        dsimp only [g]
        split_ifs <;> norm_num
  let Y : ℕ → Ω → ℝ := fun i => g ∘ X i
  have hint : Integrable (Y 0) P := (hLaw 0).integrable_comp hg_int
  have hYInd : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun i j hij => (hInd hij).comp hg hg
  have hYIdent : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i =>
    ((hLaw i).identDistrib (hLaw 0)).comp hg
  have hslln := ProbabilityTheory.strong_law_ae Y hint hYInd hYIdent
  have hexp : P[Y 0] = bitGuessSuccessProb p uDC N := by
    rw [(hLaw 0).integral_comp hg.aestronglyMeasurable]
    have hge : g = {z | isCorrectGuess (KLJNParams.uTh uDC) z = true}.indicator
        (1 : ExchangeBit × (Fin N → ℝ) → ℝ) := by
      funext z
      by_cases hz : isCorrectGuess (KLJNParams.uTh uDC) z = true <;> simp [g, hz]
    rw [hge, integral_indicator_one (measurableSet_isCorrectGuess (KLJNParams.uTh uDC) N)]
    exact bitGuessSuccessProb_roundMeasure p uDC N prior
  rw [hexp] at hslln
  filter_upwards [hslln] with ω hω
  simpa only [Y, Function.comp_apply, g, smul_eq_mul, inv_mul_eq_div] using hω

/-- Explicit binomial-sum expansion for `bitGuessSuccessProb p uDC N`. -/
theorem bitGuessSuccessProb_eq_binomialSum (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProb p uDC N =
      ∑ k ∈ range (N + 1) with N / 2 < k,
        (N.choose k : ℝ) * (exceedanceProb p uDC .LH) ^ k *
          (1 - exceedanceProb p uDC .LH) ^ (N - k) := by
  rw [bitGuessSuccessProb, bitGuessSuccessProbAt_LH_eq_strictMajority,
    iid_coin_strictMajority_toReal]
  rfl

theorem bitGuessSuccessProbTieBreak_eq (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessSuccessProbTieBreak p uDC N =
      bitGuessSuccessProb p uDC N + bitGuessTieProbAt p uDC N .LH / 2 := by
  rfl

/-- Explicit binomial-sum expansion for `bitGuessTieProbAt p uDC N .LH`. -/
theorem bitGuessTieProbAt_LH_eq_binomialSum (p : KLJNParams) (uDC : ℝ) (N : ℕ) :
    bitGuessTieProbAt p uDC N .LH =
      ∑ k ∈ range (N + 1) with 2 * k = N,
        (N.choose k : ℝ) * (exceedanceProb p uDC .LH) ^ k *
          (1 - exceedanceProb p uDC .LH) ^ (N - k) := by
  rw [bitGuessTieProbAt_LH_eq_coin, iid_coin_tie_toReal]
  rfl

/-- At zero DC bias (`uDC = 0`), fair tie-breaking gives exact guessing probability `1 / 2` for
every sample count `N`. -/
theorem bitGuessSuccessProbTieBreak_zero (p : KLJNParams) (N : ℕ) :
    bitGuessSuccessProbTieBreak p 0 N = 1 / 2 := by
  have hmin : bitGuessWrongProbLH p 0 N = bitGuessSuccessProb p 0 N := by
    rw [bitGuessWrongProbLH_eq_coin, bitGuessSuccessProb,
      bitGuessSuccessProbAt_LH_eq_strictMajority,
      strictMinority_eq_reflected_sum, iid_coin_strictMajority_toReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq : ((exceedanceUnit p 0 .LH : I) : ℝ) = 1 / 2 := by
      rw [coe_exceedanceUnit, exceedanceProb_zero]
    have hsym : 1 - ((exceedanceUnit p 0 .LH : I) : ℝ) =
        ((exceedanceUnit p 0 .LH : I) : ℝ) := by
      rw [hq]
      norm_num
    rw [hsym, mul_assoc,
      mul_comm (((exceedanceUnit p 0 .LH : I) : ℝ) ^ (N - k))
        (((exceedanceUnit p 0 .LH : I) : ℝ) ^ k), ← mul_assoc]
  have hsum := bitGuessSuccessProb_add_tie_add_wrong p 0 N
  rw [bitGuessSuccessProbTieBreak]
  linarith

/-- At zero DC bias (`uDC = 0`), Eve's guessing probability without tie-breaking is at most
`1 / 2`. -/
theorem bitGuessSuccessProb_zero_le_half (p : KLJNParams) (N : ℕ) :
    bitGuessSuccessProb p 0 N ≤ 1 / 2 := by
  have htb := bitGuessSuccessProbTieBreak_zero p N
  rw [bitGuessSuccessProbTieBreak] at htb
  have hnn : 0 ≤ bitGuessTieProbAt p 0 N .LH := measureReal_nonneg
  linarith

/-- At zero DC bias (`uDC = 0`) and odd sample count `2 * m + 1`, Eve's guessing probability is
exactly `1 / 2`. -/
theorem bitGuessSuccessProb_zero_odd (p : KLJNParams) (m : ℕ) :
    bitGuessSuccessProb p 0 (2 * m + 1) = 1 / 2 := by
  have htie : bitGuessTieProbAt p 0 (2 * m + 1) .LH = 0 := by
    rw [bitGuessTieProbAt_LH_eq_coin, iid_coin_tie_toReal]
    exact Finset.sum_eq_zero fun k hk => by
      rw [Finset.mem_filter] at hk
      omega
  have htb := bitGuessSuccessProbTieBreak_zero p (2 * m + 1)
  rw [bitGuessSuccessProbTieBreak, htie, zero_div, add_zero] at htb
  exact htb

end Papers.arxiv_1806_05596
