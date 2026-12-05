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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core KLJN Parameters, Resistor States, and Kirchhoff Circuit Quantities

This module defines the physical parameter carrier `KLJNParams`, the binary resistor states
(`ResistorChoice`, `ExchangeBit`), Kirchhoff loop-voltage/current balance equations, and the
algebraic DC, AC, and spectral quantities for the Kirchhoff-Law-Johnson-Noise (KLJN) secure key
exchange system with a parasitic DC ground-loop voltage (`arXiv:1806.05596`, Sections 1.2 and 2.1,
Equations (1)–(13)).

## Main definitions

* `Papers.arxiv_1806_05596.ResistorChoice`: Alice's or Bob's choice of low (`L`) or high (`H`)
  resistor.
* `Papers.arxiv_1806_05596.ExchangeBit`: the two valid key-exchange configurations `LH` and `HL`.
* `Papers.arxiv_1806_05596.KLJNParams`: physical parameters `0 < rL < rH`, `0 < boltzmannK`,
  `0 < temperature`, `0 < bandwidth`.
* `Papers.arxiv_1806_05596.IsKirchhoffSolution`: the lossless-wire Kirchhoff voltage/current
  balance relation between Alice's and Bob's branches.
* `Papers.arxiv_1806_05596.KLJNParams.voltagePSD`,
  `Papers.arxiv_1806_05596.KLJNParams.currentPSD`: Johnson–Nyquist power spectral densities
  (Equations (1)–(2)).
* `Papers.arxiv_1806_05596.KLJNParams.loopCurrentDC`,
  `Papers.arxiv_1806_05596.KLJNParams.wireVoltageDC`,
  `Papers.arxiv_1806_05596.KLJNParams.uLH`, `Papers.arxiv_1806_05596.KLJNParams.uHL`,
  `Papers.arxiv_1806_05596.uTh`, `Papers.arxiv_1806_05596.KLJNParams.wireNoiseRMS`: loop
  DC/AC and threshold quantities (Equations (4), (8)–(13)).
-/

public section

noncomputable section

namespace Papers.arxiv_1806_05596

/-- Choice of resistor at Alice's or Bob's terminal (`L` for `R_L`, `H` for `R_H`). -/
inductive ResistorChoice : Type
  | L
  | H
  deriving DecidableEq, Inhabited

/-- The two opposite-resistor configurations `LH` and `HL` used to exchange a key bit. -/
inductive ExchangeBit : Type
  | LH
  | HL
  deriving DecidableEq, Inhabited

namespace ResistorChoice

/-- Equivalence between `ResistorChoice` and `Bool`. -/
def equivBool : ResistorChoice ≃ Bool where
  toFun
    | .L => false
    | .H => true
  invFun
    | false => .L
    | true => .H
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintype : Fintype ResistorChoice :=
  Fintype.ofEquiv Bool equivBool.symm

end ResistorChoice

namespace ExchangeBit

/-- Map an exchanged bit configuration to the ordered pair `(R_A, R_B)` of resistor choices. -/
def toPair : ExchangeBit → ResistorChoice × ResistorChoice
  | .LH => (.L, .H)
  | .HL => (.H, .L)

/-- Map an exchanged bit configuration to `Bool` (`LH ↦ true`, `HL ↦ false`). -/
def toBool : ExchangeBit → Bool
  | .LH => true
  | .HL => false

/-- Map `Bool` back to `ExchangeBit` (`true ↦ LH`, `false ↦ HL`). -/
def ofBool : Bool → ExchangeBit
  | true => .LH
  | false => .HL

/-- Equivalence between `ExchangeBit` and `Bool`. -/
def equivBool : ExchangeBit ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintype : Fintype ExchangeBit :=
  Fintype.ofEquiv Bool equivBool.symm

instance instMeasurableSpace : MeasurableSpace ExchangeBit := ⊤

instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace ExchangeBit :=
  ⟨fun _ => trivial⟩

@[simp] theorem toPair_LH : toPair .LH = (.L, .H) := by rfl
@[simp] theorem toPair_HL : toPair .HL = (.H, .L) := by rfl
@[simp] theorem toBool_LH : toBool .LH = true := by rfl
@[simp] theorem toBool_HL : toBool .HL = false := by rfl
@[simp] theorem ofBool_true : ofBool true = .LH := by rfl
@[simp] theorem ofBool_false : ofBool false = .HL := by rfl
@[simp] theorem equivBool_apply (b : ExchangeBit) : equivBool b = b.toBool := by rfl
@[simp] theorem equivBool_symm_apply (b : Bool) : equivBool.symm b = ofBool b := by rfl

end ExchangeBit

/-- Physical parameters of a KLJN key-exchange channel: low and high resistances `0 < rL < rH`,
Boltzmann constant `k > 0`, common noise temperature `T > 0`, and noise bandwidth `B_W > 0`. -/
@[ext]
structure KLJNParams : Type where
  /-- Low resistor value `R_L` (in ohms). -/
  rL : ℝ
  /-- High resistor value `R_H` (in ohms). -/
  rH : ℝ
  /-- Boltzmann constant `k` (in joules per kelvin). -/
  boltzmannK : ℝ
  /-- Common Johnson–Nyquist noise temperature `T` (in kelvins). -/
  temperature : ℝ
  /-- Effective noise bandwidth `B_W = Δf` (in hertz). -/
  bandwidth : ℝ
  rL_pos : 0 < rL
  rL_lt_rH : rL < rH
  boltzmannK_pos : 0 < boltzmannK
  temperature_pos : 0 < temperature
  bandwidth_pos : 0 < bandwidth

namespace KLJNParams

/-- Construct a `KLJNParams` instance with an updated positive noise temperature `T`. -/
def withTemperature (p : KLJNParams) (T : ℝ) (hT : 0 < T) : KLJNParams where
  rL := p.rL
  rH := p.rH
  boltzmannK := p.boltzmannK
  temperature := T
  bandwidth := p.bandwidth
  rL_pos := p.rL_pos
  rL_lt_rH := p.rL_lt_rH
  boltzmannK_pos := p.boltzmannK_pos
  temperature_pos := hT
  bandwidth_pos := p.bandwidth_pos

/-- Construct a `KLJNParams` instance with an updated positive noise bandwidth `B_W`. -/
def withBandwidth (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) : KLJNParams where
  rL := p.rL
  rH := p.rH
  boltzmannK := p.boltzmannK
  temperature := p.temperature
  bandwidth := bw
  rL_pos := p.rL_pos
  rL_lt_rH := p.rL_lt_rH
  boltzmannK_pos := p.boltzmannK_pos
  temperature_pos := p.temperature_pos
  bandwidth_pos := hbw

@[simp] theorem withTemperature_rL (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemperature T hT).rL = p.rL := by rfl

@[simp] theorem withTemperature_rH (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemperature T hT).rH = p.rH := by rfl

@[simp] theorem withTemperature_boltzmannK (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemperature T hT).boltzmannK = p.boltzmannK := by rfl

@[simp] theorem withTemperature_temperature (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemperature T hT).temperature = T := by rfl

@[simp] theorem withTemperature_bandwidth (p : KLJNParams) (T : ℝ) (hT : 0 < T) :
    (p.withTemperature T hT).bandwidth = p.bandwidth := by rfl

@[simp] theorem withBandwidth_rL (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) :
    (p.withBandwidth bw hbw).rL = p.rL := by rfl

@[simp] theorem withBandwidth_rH (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) :
    (p.withBandwidth bw hbw).rH = p.rH := by rfl

@[simp] theorem withBandwidth_boltzmannK (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) :
    (p.withBandwidth bw hbw).boltzmannK = p.boltzmannK := by rfl

@[simp] theorem withBandwidth_temperature (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) :
    (p.withBandwidth bw hbw).temperature = p.temperature := by rfl

@[simp] theorem withBandwidth_bandwidth (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw) :
    (p.withBandwidth bw hbw).bandwidth = bw := by rfl

theorem rH_pos (p : KLJNParams) : 0 < p.rH := p.rL_pos.trans p.rL_lt_rH

theorem rL_add_rH_pos (p : KLJNParams) : 0 < p.rL + p.rH :=
  add_pos p.rL_pos p.rH_pos

theorem rH_add_rL_pos (p : KLJNParams) : 0 < p.rH + p.rL :=
  add_pos p.rH_pos p.rL_pos

/-- Connected resistance value for a `ResistorChoice`. -/
def resistance (p : KLJNParams) : ResistorChoice → ℝ
  | .L => p.rL
  | .H => p.rH

@[simp] theorem resistance_L (p : KLJNParams) : p.resistance .L = p.rL := by rfl
@[simp] theorem resistance_H (p : KLJNParams) : p.resistance .H = p.rH := by rfl

@[simp] theorem withTemperature_resistance (p : KLJNParams) (T : ℝ) (hT : 0 < T)
    (c : ResistorChoice) :
    (p.withTemperature T hT).resistance c = p.resistance c := by
  cases c <;> simp

@[simp] theorem withBandwidth_resistance (p : KLJNParams) (bw : ℝ) (hbw : 0 < bw)
    (c : ResistorChoice) :
    (p.withBandwidth bw hbw).resistance c = p.resistance c := by
  cases c <;> simp

theorem resistance_pos (p : KLJNParams) (c : ResistorChoice) : 0 < p.resistance c := by
  cases c <;> [exact p.rL_pos; exact p.rH_pos]

/-- Series loop resistance `R_A + R_B`. -/
def totalResistance (p : KLJNParams) (a b : ResistorChoice) : ℝ :=
  p.resistance a + p.resistance b

theorem totalResistance_eq (p : KLJNParams) (a b : ResistorChoice) :
    p.totalResistance a b = p.resistance a + p.resistance b := by rfl

theorem totalResistance_pos (p : KLJNParams) (a b : ResistorChoice) :
    0 < p.totalResistance a b :=
  add_pos (p.resistance_pos a) (p.resistance_pos b)

theorem totalResistance_symm (p : KLJNParams) (a b : ResistorChoice) :
    p.totalResistance a b = p.totalResistance b a := by
  rw [totalResistance_eq, totalResistance_eq, add_comm]

@[simp] theorem totalResistance_LH (p : KLJNParams) :
    p.totalResistance .L .H = p.rL + p.rH := by
  rw [totalResistance_eq, resistance_L, resistance_H]

@[simp] theorem totalResistance_HL (p : KLJNParams) :
    p.totalResistance .H .L = p.rH + p.rL := by
  rw [totalResistance_eq, resistance_L, resistance_H]

@[simp] theorem totalResistance_LL (p : KLJNParams) :
    p.totalResistance .L .L = 2 * p.rL := by
  rw [totalResistance_eq, resistance_L]; ring

@[simp] theorem totalResistance_HH (p : KLJNParams) :
    p.totalResistance .H .H = 2 * p.rH := by
  rw [totalResistance_eq, resistance_H]; ring

/-- Parallel resistance `R_A R_B / (R_A + R_B)`. -/
def parallelResistance (p : KLJNParams) (a b : ResistorChoice) : ℝ :=
  p.resistance a * p.resistance b / (p.resistance a + p.resistance b)

theorem parallelResistance_eq (p : KLJNParams) (a b : ResistorChoice) :
    p.parallelResistance a b =
      p.resistance a * p.resistance b / (p.resistance a + p.resistance b) := by rfl

theorem parallelResistance_pos (p : KLJNParams) (a b : ResistorChoice) :
    0 < p.parallelResistance a b := by
  rw [parallelResistance_eq]
  exact div_pos (mul_pos (p.resistance_pos a) (p.resistance_pos b)) (p.totalResistance_pos a b)

theorem parallelResistance_symm (p : KLJNParams) (a b : ResistorChoice) :
    p.parallelResistance a b = p.parallelResistance b a := by
  simp only [parallelResistance_eq, mul_comm, add_comm]

@[simp] theorem parallelResistance_LH (p : KLJNParams) :
    p.parallelResistance .L .H = p.rL * p.rH / (p.rL + p.rH) := by
  rw [parallelResistance_eq, resistance_L, resistance_H]

@[simp] theorem parallelResistance_HL (p : KLJNParams) :
    p.parallelResistance .H .L = p.rL * p.rH / (p.rL + p.rH) := by
  rw [parallelResistance_symm, parallelResistance_LH]

@[simp] theorem parallelResistance_LL (p : KLJNParams) :
    p.parallelResistance .L .L = p.rL / 2 := by
  have hL : p.rL ≠ 0 := p.rL_pos.ne'
  rw [parallelResistance_eq, resistance_L]
  field_simp
  ring

@[simp] theorem parallelResistance_HH (p : KLJNParams) :
    p.parallelResistance .H .H = p.rH / 2 := by
  have hH : p.rH ≠ 0 := p.rH_pos.ne'
  rw [parallelResistance_eq, resistance_H]
  field_simp
  ring

/-- Johnson–Nyquist wire-voltage power spectral density `S_u = 4 k T R_A R_B / (R_A + R_B)`
(Equation (1)). -/
def voltagePSD (p : KLJNParams) (a b : ResistorChoice) : ℝ :=
  4 * p.boltzmannK * p.temperature * p.parallelResistance a b

/-- Johnson–Nyquist loop-current power spectral density `S_i = 4 k T / (R_A + R_B)`
(Equation (2)). -/
def currentPSD (p : KLJNParams) (a b : ResistorChoice) : ℝ :=
  4 * p.boltzmannK * p.temperature / p.totalResistance a b

theorem voltagePSD_eq (p : KLJNParams) (a b : ResistorChoice) :
    p.voltagePSD a b = 4 * p.boltzmannK * p.temperature *
      (p.resistance a * p.resistance b / (p.resistance a + p.resistance b)) := by
  rw [voltagePSD, parallelResistance_eq]

theorem currentPSD_eq (p : KLJNParams) (a b : ResistorChoice) :
    p.currentPSD a b = 4 * p.boltzmannK * p.temperature / (p.resistance a + p.resistance b) := by
  rw [currentPSD, totalResistance_eq]

theorem voltagePSD_pos (p : KLJNParams) (a b : ResistorChoice) : 0 < p.voltagePSD a b := by
  rw [voltagePSD_eq]
  have hK := p.boltzmannK_pos
  have hT := p.temperature_pos
  have hA := p.resistance_pos a
  have hB := p.resistance_pos b
  positivity

theorem currentPSD_pos (p : KLJNParams) (a b : ResistorChoice) : 0 < p.currentPSD a b := by
  rw [currentPSD_eq]
  have hK := p.boltzmannK_pos
  have hT := p.temperature_pos
  have hA := p.resistance_pos a
  have hB := p.resistance_pos b
  positivity

theorem voltagePSD_symm (p : KLJNParams) (a b : ResistorChoice) :
    p.voltagePSD a b = p.voltagePSD b a := by
  simp only [voltagePSD_eq, mul_comm, add_comm]

theorem currentPSD_symm (p : KLJNParams) (a b : ResistorChoice) :
    p.currentPSD a b = p.currentPSD b a := by
  simp only [currentPSD_eq, add_comm]

theorem voltagePSD_div_currentPSD (p : KLJNParams) (a b : ResistorChoice) :
    p.voltagePSD a b / p.currentPSD a b = p.resistance a * p.resistance b := by
  have hk : p.boltzmannK ≠ 0 := p.boltzmannK_pos.ne'
  have ht : p.temperature ≠ 0 := p.temperature_pos.ne'
  have hsum : p.resistance a + p.resistance b ≠ 0 := (p.totalResistance_pos a b).ne'
  rw [voltagePSD_eq, currentPSD_eq]
  field_simp

/-- Thermal noise voltage variance `4 k T B_W R` of a resistor `c` at temperature `T ≥ 0`. -/
def thermalVarianceAt (p : KLJNParams) (T : ℝ) (hT : 0 ≤ T) (c : ResistorChoice) : NNReal :=
  ⟨4 * p.boltzmannK * T * p.bandwidth * p.resistance c, by
    have hK := p.boltzmannK_pos.le
    have hB := p.bandwidth_pos.le
    have hR := (p.resistance_pos c).le
    positivity⟩

/-- Thermal noise voltage variance `4 k T B_W R` of resistor `c` at the common temperature `p.T`. -/
def thermalVariance (p : KLJNParams) (c : ResistorChoice) : NNReal :=
  p.thermalVarianceAt p.temperature p.temperature_pos.le c

@[simp] theorem coe_thermalVarianceAt (p : KLJNParams) (T : ℝ) (hT : 0 ≤ T)
    (c : ResistorChoice) :
    ((p.thermalVarianceAt T hT c : NNReal) : ℝ) =
      4 * p.boltzmannK * T * p.bandwidth * p.resistance c := by rfl

@[simp] theorem coe_thermalVariance (p : KLJNParams) (c : ResistorChoice) :
    ((p.thermalVariance c : NNReal) : ℝ) =
      4 * p.boltzmannK * p.temperature * p.bandwidth * p.resistance c := by
  rw [thermalVariance, coe_thermalVarianceAt]

theorem thermalVariance_pos (p : KLJNParams) (c : ResistorChoice) :
    0 < (p.thermalVariance c : ℝ) := by
  rw [coe_thermalVariance]
  have hK := p.boltzmannK_pos
  have hT := p.temperature_pos
  have hB := p.bandwidth_pos
  have hR := p.resistance_pos c
  positivity

theorem thermalVariance_ne_zero (p : KLJNParams) (c : ResistorChoice) :
    p.thermalVariance c ≠ 0 :=
  NNReal.coe_ne_zero.mp (p.thermalVariance_pos c).ne'

/-- Variance of the wire noise voltage `U_ACw` for connected resistors `(a, b)`. -/
def wireVoltageVariance (p : KLJNParams) (a b : ResistorChoice) : NNReal :=
  ⟨p.voltagePSD a b * p.bandwidth, mul_nonneg (p.voltagePSD_pos a b).le p.bandwidth_pos.le⟩

/-- Variance of the loop noise current `I_n` for connected resistors `(a, b)`. -/
def loopCurrentVariance (p : KLJNParams) (a b : ResistorChoice) : NNReal :=
  ⟨p.currentPSD a b * p.bandwidth, mul_nonneg (p.currentPSD_pos a b).le p.bandwidth_pos.le⟩

@[simp] theorem coe_wireVoltageVariance (p : KLJNParams) (a b : ResistorChoice) :
    ((p.wireVoltageVariance a b : NNReal) : ℝ) = p.voltagePSD a b * p.bandwidth := by rfl

@[simp] theorem coe_loopCurrentVariance (p : KLJNParams) (a b : ResistorChoice) :
    ((p.loopCurrentVariance a b : NNReal) : ℝ) = p.currentPSD a b * p.bandwidth := by rfl

theorem wireVoltageVariance_pos (p : KLJNParams) (a b : ResistorChoice) :
    0 < (p.wireVoltageVariance a b : ℝ) := by
  rw [coe_wireVoltageVariance]
  exact mul_pos (p.voltagePSD_pos a b) p.bandwidth_pos

theorem wireVoltageVariance_ne_zero (p : KLJNParams) (a b : ResistorChoice) :
    p.wireVoltageVariance a b ≠ 0 :=
  NNReal.coe_ne_zero.mp (p.wireVoltageVariance_pos a b).ne'

theorem loopCurrentVariance_pos (p : KLJNParams) (a b : ResistorChoice) :
    0 < (p.loopCurrentVariance a b : ℝ) := by
  rw [coe_loopCurrentVariance]
  exact mul_pos (p.currentPSD_pos a b) p.bandwidth_pos

theorem loopCurrentVariance_ne_zero (p : KLJNParams) (a b : ResistorChoice) :
    p.loopCurrentVariance a b ≠ 0 :=
  NNReal.coe_ne_zero.mp (p.loopCurrentVariance_pos a b).ne'

theorem wireVoltageVariance_symm (p : KLJNParams) (a b : ResistorChoice) :
    p.wireVoltageVariance a b = p.wireVoltageVariance b a :=
  NNReal.eq (by simp only [coe_wireVoltageVariance, voltagePSD_symm])

theorem loopCurrentVariance_symm (p : KLJNParams) (a b : ResistorChoice) :
    p.loopCurrentVariance a b = p.loopCurrentVariance b a :=
  NNReal.eq (by simp only [coe_loopCurrentVariance, currentPSD_symm])

/-- Common wire noise variance in both `LH` and `HL` exchange situations. -/
def wireNoiseVariance (p : KLJNParams) : NNReal :=
  p.wireVoltageVariance .L .H

@[simp] theorem coe_wireNoiseVariance (p : KLJNParams) :
    ((p.wireNoiseVariance : NNReal) : ℝ) =
      4 * p.boltzmannK * p.temperature * p.bandwidth * (p.rL * p.rH / (p.rL + p.rH)) := by
  rw [wireNoiseVariance, coe_wireVoltageVariance, voltagePSD_eq, resistance_L, resistance_H]
  ring

@[simp] theorem wireVoltageVariance_LH (p : KLJNParams) :
    p.wireVoltageVariance .L .H = p.wireNoiseVariance := by rfl

@[simp] theorem wireVoltageVariance_HL (p : KLJNParams) :
    p.wireVoltageVariance .H .L = p.wireNoiseVariance :=
  p.wireVoltageVariance_symm .H .L

theorem wireNoiseVariance_pos (p : KLJNParams) : 0 < (p.wireNoiseVariance : ℝ) :=
  p.wireVoltageVariance_pos .L .H

theorem wireNoiseVariance_ne_zero (p : KLJNParams) : p.wireNoiseVariance ≠ 0 :=
  p.wireVoltageVariance_ne_zero .L .H

/-- Effective (RMS) amplitude `U_ACw = √(4 k T B_W R_L R_H / (R_L + R_H))` of the wire noise
voltage in both `LH` and `HL` states (Equation (13)). -/
def wireNoiseRMS (p : KLJNParams) : ℝ :=
  √(4 * p.boltzmannK * p.temperature * p.bandwidth * (p.rL * p.rH / (p.rL + p.rH)))

/-- Gaussian tail scale `U_eff = √2 * U_ACw` aligning the error-function formula (Equation (16))
with the Johnson-noise scaling `U_eff ∝ √(T Δf)` (Equation (18)). -/
def wireEffectiveNoise (p : KLJNParams) : ℝ :=
  √2 * p.wireNoiseRMS

theorem wireNoiseRMS_eq (p : KLJNParams) :
    p.wireNoiseRMS =
      √(4 * p.boltzmannK * p.temperature * p.bandwidth * (p.rL * p.rH / (p.rL + p.rH))) := by
  rfl

theorem wireEffectiveNoise_eq (p : KLJNParams) :
    p.wireEffectiveNoise = √2 * p.wireNoiseRMS := by rfl

theorem wireNoiseRMS_eq_sqrt_variance (p : KLJNParams) :
    p.wireNoiseRMS = √(p.wireNoiseVariance : ℝ) := by
  rw [wireNoiseRMS_eq, coe_wireNoiseVariance]

theorem wireNoiseRMS_pos (p : KLJNParams) : 0 < p.wireNoiseRMS := by
  rw [wireNoiseRMS_eq_sqrt_variance]
  exact Real.sqrt_pos.mpr p.wireNoiseVariance_pos

theorem wireNoiseRMS_sq (p : KLJNParams) :
    p.wireNoiseRMS ^ 2 = (p.wireNoiseVariance : ℝ) := by
  rw [wireNoiseRMS_eq_sqrt_variance]
  exact Real.sq_sqrt p.wireNoiseVariance_pos.le

theorem wireEffectiveNoise_pos (p : KLJNParams) : 0 < p.wireEffectiveNoise := by
  rw [wireEffectiveNoise_eq]
  exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) p.wireNoiseRMS_pos

theorem wireEffectiveNoise_sq (p : KLJNParams) :
    p.wireEffectiveNoise ^ 2 = 2 * (p.wireNoiseVariance : ℝ) := by
  rw [wireEffectiveNoise_eq, mul_pow, Real.sq_sqrt zero_le_two, wireNoiseRMS_sq]

/-- DC component `I_DC = (U_A_DC - U_B_DC) / (R_A + R_B)` of the loop current (Equation (4) when
`uB_DC = 0`). -/
def loopCurrentDC (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ) : ℝ :=
  (uA_DC - uB_DC) / p.totalResistance a b

/-- AC (noise) component `I_n = (uAn - uBn) / (R_A + R_B)` of the loop current (Equation (5)). -/
def loopCurrentNoise (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : ℝ) : ℝ :=
  (uAn - uBn) / p.totalResistance a b

/-- DC component `U_DCw = (U_A_DC * R_B + U_B_DC * R_A) / (R_A + R_B)` of the wire voltage
(Equation (8) when `uB_DC = 0`). -/
def wireVoltageDC (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ) : ℝ :=
  (uA_DC * p.resistance b + uB_DC * p.resistance a) / p.totalResistance a b

/-- AC (noise) component `U_ACw = (R_B * uAn + R_A * uBn) / (R_A + R_B)` of the wire voltage. -/
def wireVoltageNoise (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : ℝ) : ℝ :=
  (p.resistance b * uAn + p.resistance a * uBn) / p.totalResistance a b

theorem loopCurrentDC_eq (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ) :
    p.loopCurrentDC a b uA_DC uB_DC = (uA_DC - uB_DC) / (p.resistance a + p.resistance b) := by
  rw [loopCurrentDC, totalResistance_eq]

theorem loopCurrentNoise_eq (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : ℝ) :
    p.loopCurrentNoise a b uAn uBn = (uAn - uBn) / (p.resistance a + p.resistance b) := by
  rw [loopCurrentNoise, totalResistance_eq]

theorem wireVoltageDC_eq (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ) :
    p.wireVoltageDC a b uA_DC uB_DC =
      (uA_DC * p.resistance b + uB_DC * p.resistance a) / (p.resistance a + p.resistance b) := by
  rw [wireVoltageDC, totalResistance_eq]

theorem wireVoltageNoise_eq (p : KLJNParams) (a b : ResistorChoice) (uAn uBn : ℝ) :
    p.wireVoltageNoise a b uAn uBn =
      (p.resistance b * uAn + p.resistance a * uBn) / (p.resistance a + p.resistance b) := by
  rw [wireVoltageNoise, totalResistance_eq]

theorem wireVoltageDC_eq_loopCurrentDC_mul_add (p : KLJNParams) (a b : ResistorChoice)
    (uA_DC uB_DC : ℝ) :
    p.wireVoltageDC a b uA_DC uB_DC =
      p.loopCurrentDC a b uA_DC uB_DC * p.resistance b + uB_DC := by
  have hsum : p.resistance a + p.resistance b ≠ 0 := (p.totalResistance_pos a b).ne'
  rw [wireVoltageDC_eq, loopCurrentDC_eq]
  field_simp
  ring

theorem wireVoltageNoise_eq_loopCurrentNoise_mul_add (p : KLJNParams) (a b : ResistorChoice)
    (uAn uBn : ℝ) :
    p.wireVoltageNoise a b uAn uBn =
      p.loopCurrentNoise a b uAn uBn * p.resistance b + uBn := by
  have hsum : p.resistance a + p.resistance b ≠ 0 := (p.totalResistance_pos a b).ne'
  rw [wireVoltageNoise_eq, loopCurrentNoise_eq]
  field_simp
  ring

/-- Wire DC voltage in the `LH` state (`R_A = R_L`, `R_B = R_H`) with parasitic Alice DC source
`uDC` (Equation (9)). -/
def uLH (p : KLJNParams) (uDC : ℝ) : ℝ :=
  uDC * p.rH / (p.rH + p.rL)

/-- Wire DC voltage in the `HL` state (`R_A = R_H`, `R_B = R_L`) with parasitic Alice DC source
`uDC` (Equation (10)). -/
def uHL (p : KLJNParams) (uDC : ℝ) : ℝ :=
  uDC * p.rL / (p.rH + p.rL)

/-- Eve's threshold voltage `U_th = (U_LH + U_HL) / 2 = U_DC / 2` (Equation (12)). -/
def uTh (uDC : ℝ) : ℝ :=
  uDC / 2

theorem uLH_eq (p : KLJNParams) (uDC : ℝ) :
    p.uLH uDC = uDC * p.rH / (p.rH + p.rL) := by rfl

theorem uHL_eq (p : KLJNParams) (uDC : ℝ) :
    p.uHL uDC = uDC * p.rL / (p.rH + p.rL) := by rfl

theorem uTh_eq (uDC : ℝ) : uTh uDC = uDC / 2 := by rfl

@[simp] theorem wireVoltageDC_LH_zero (p : KLJNParams) (uDC : ℝ) :
    p.wireVoltageDC .L .H uDC 0 = p.uLH uDC := by
  rw [wireVoltageDC_eq, resistance_L, resistance_H, uLH_eq, zero_mul, add_zero, add_comm p.rL]

@[simp] theorem wireVoltageDC_HL_zero (p : KLJNParams) (uDC : ℝ) :
    p.wireVoltageDC .H .L uDC 0 = p.uHL uDC := by
  rw [wireVoltageDC_eq, resistance_L, resistance_H, uHL_eq, zero_mul, add_zero]

/-- Wire DC voltage corresponding to an `ExchangeBit` when Alice carries parasitic `uDC`. -/
def exchangeVoltageDC (p : KLJNParams) (uDC : ℝ) : ExchangeBit → ℝ
  | .LH => p.uLH uDC
  | .HL => p.uHL uDC

@[simp] theorem exchangeVoltageDC_LH (p : KLJNParams) (uDC : ℝ) :
    p.exchangeVoltageDC uDC .LH = p.uLH uDC := by rfl

@[simp] theorem exchangeVoltageDC_HL (p : KLJNParams) (uDC : ℝ) :
    p.exchangeVoltageDC uDC .HL = p.uHL uDC := by rfl

@[simp] theorem wireVoltageDC_toPair_zero (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit) :
    p.wireVoltageDC b.toPair.1 b.toPair.2 uDC 0 = p.exchangeVoltageDC uDC b := by
  cases b <;> simp

theorem uLH_add_uHL (p : KLJNParams) (uDC : ℝ) :
    p.uLH uDC + p.uHL uDC = uDC := by
  have hsum : p.rH + p.rL ≠ 0 := p.rH_add_rL_pos.ne'
  rw [uLH_eq, uHL_eq]
  field_simp

/-- Equation (12): `U_th = (U_LH + U_HL) / 2 = U_DC / 2`. -/
theorem uTh_eq_midpoint (p : KLJNParams) (uDC : ℝ) :
    (p.uLH uDC + p.uHL uDC) / 2 = uTh uDC := by
  rw [p.uLH_add_uHL uDC, uTh_eq]

/-- Equation (11): for `0 < uDC` and `R_L < R_H`, `U_HL < U_LH`. -/
theorem uHL_lt_uLH (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) :
    p.uHL uDC < p.uLH uDC := by
  rw [uHL_eq, uLH_eq]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left p.rL_lt_rH hu) p.rH_add_rL_pos

theorem uLH_sub_uTh (p : KLJNParams) (uDC : ℝ) :
    p.uLH uDC - uTh uDC = uDC * (p.rH - p.rL) / (2 * (p.rH + p.rL)) := by
  have hsum : p.rH + p.rL ≠ 0 := p.rH_add_rL_pos.ne'
  rw [uLH_eq, uTh_eq]
  field_simp
  ring

theorem uTh_sub_uHL (p : KLJNParams) (uDC : ℝ) :
    uTh uDC - p.uHL uDC = uDC * (p.rH - p.rL) / (2 * (p.rH + p.rL)) := by
  have hsum : p.rH + p.rL ≠ 0 := p.rH_add_rL_pos.ne'
  rw [uHL_eq, uTh_eq]
  field_simp
  ring

theorem uTh_lt_uLH (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) :
    uTh uDC < p.uLH uDC := by
  linarith [p.uHL_lt_uLH hu, p.uTh_eq_midpoint uDC]

theorem uHL_lt_uTh (p : KLJNParams) {uDC : ℝ} (hu : 0 < uDC) :
    p.uHL uDC < uTh uDC := by
  linarith [p.uHL_lt_uLH hu, p.uTh_eq_midpoint uDC]

end KLJNParams

/-- Kirchhoff branch laws for a lossless KLJN loop with Alice resistance `rA`, Bob resistance `rB`,
Alice/Bob DC offsets `uADC, uBDC`, noise EMFs `uAn, uBn`, wire potential `uWire`, and loop current
`iWire` flowing from Alice to Bob. -/
def IsKirchhoffSolution (rA rB uADC uBDC uAn uBn uWire iWire : ℝ) : Prop :=
  uWire = uADC + uAn - iWire * rA ∧ uWire = uBDC + uBn + iWire * rB

theorem isKirchhoffSolution_iff {rA rB uADC uBDC uAn uBn uWire iWire : ℝ} :
    IsKirchhoffSolution rA rB uADC uBDC uAn uBn uWire iWire ↔
      uWire = uADC + uAn - iWire * rA ∧ uWire = uBDC + uBn + iWire * rB := by
  rfl

/-- On any lossless loop with `0 < rA + rB`, Kirchhoff's equations uniquely determine the loop
current and wire voltage (Equations (3)–(8)). -/
theorem existsUnique_kirchhoffSolution {rA rB : ℝ} (hr : 0 < rA + rB)
    (uADC uBDC uAn uBn : ℝ) :
    ∃! p : ℝ × ℝ, IsKirchhoffSolution rA rB uADC uBDC uAn uBn p.1 p.2 := by
  have hrne : rA + rB ≠ 0 := hr.ne'
  let i0 := (uADC - uBDC + (uAn - uBn)) / (rA + rB)
  let u0 := i0 * rB + uBDC + uBn
  refine ⟨(u0, i0), ⟨?_, ?_⟩, ?_⟩
  · dsimp [u0, i0]
    field_simp
    ring
  · dsimp [u0, i0]
    ring
  · rintro ⟨u, i⟩ ⟨hA, hB⟩
    dsimp only at hA hB
    have hi : i * (rA + rB) = uADC - uBDC + (uAn - uBn) := by linarith
    have hi0 : i = i0 := by
      dsimp [i0]
      field_simp
      linarith
    have hu0 : u = u0 := by
      dsimp [u0]
      rw [hB, hi0]
      ring
    exact Prod.ext hu0 hi0

end Papers.arxiv_1806_05596
