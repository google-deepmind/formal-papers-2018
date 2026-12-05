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
public import Papers.arxiv_1806_05596.Defs
public import Papers.arxiv_1806_05596.IdealKLJN
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Static-Loop-Current Circuit Analysis (Section 2.1, Equations (3)–(13))

This module formalizes Section 2.1 of `arXiv:1806.05596`:

* Loop current decomposition `I = I_DC + I_n` (`wireCurrent`, Equations (3)–(5)) and wire voltage
  decomposition `U = U_DCw + U_ACw` (`wireVoltage`, Equations (6)–(8)), derived directly from
  Kirchhoff's branch equations (`isKirchhoffSolution_dc`).
* Terminal invariance along the lossless wire: Alice's and Bob's local current/voltage
  measurements are identical, and the full Gaussian law of `I` is identical in `LH` and `HL`
  (`wireCurrent_LH_eq_HL_law`), explaining why current/voltage comparison fails to detect the
  ground-loop voltage.
* Asymmetric Gaussian wire-voltage law (`hasLaw_wireVoltage`, `hasLaw_wireVoltage_exchangeBit`),
  mean separation `U_HL < U_LH` around `U_th = U_DC / 2` (Equations (9)–(12)), and identical
  wire-noise RMS amplitude `U_ACw` (Equation (13)).
-/

public section

noncomputable section

namespace Papers.arxiv_1806_05596

open MeasureTheory ProbabilityTheory

section LoopCurrentCircuit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Total wire current `I(ω) = I_DC + I_n(ω)` in the KLJN loop with Alice/Bob DC offsets
`uA_DC, uB_DC` (Equations (3)–(5)). -/
def wireCurrent (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    (uAn uBn : Ω → ℝ) (ω : Ω) : ℝ :=
  p.loopCurrentDC a b uA_DC uB_DC + p.loopCurrentNoise a b (uAn ω) (uBn ω)

/-- Total wire voltage `U(ω) = U_DCw + U_ACw(ω)` in the KLJN loop with Alice/Bob DC offsets
`uA_DC, uB_DC` (Equations (6)–(8)). -/
def wireVoltage (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    (uAn uBn : Ω → ℝ) (ω : Ω) : ℝ :=
  p.wireVoltageDC a b uA_DC uB_DC + p.wireVoltageNoise a b (uAn ω) (uBn ω)

theorem wireCurrent_apply (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    (uAn uBn : Ω → ℝ) (ω : Ω) :
    wireCurrent p a b uA_DC uB_DC uAn uBn ω =
      p.loopCurrentDC a b uA_DC uB_DC + p.loopCurrentNoise a b (uAn ω) (uBn ω) := by
  rfl

theorem wireVoltage_apply (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    (uAn uBn : Ω → ℝ) (ω : Ω) :
    wireVoltage p a b uA_DC uB_DC uAn uBn ω =
      p.wireVoltageDC a b uA_DC uB_DC + p.wireVoltageNoise a b (uAn ω) (uBn ω) := by
  rfl

/-- Equation (6): `U(ω) = I(ω) R_B + U_Bn(ω) + U_B_DC` (`= I(ω) R_B + U_Bn(ω)` when
`U_B_DC = 0`). -/
theorem wireVoltage_eq_wireCurrent_mul_add (p : KLJNParams) (a b : ResistorChoice)
    (uA_DC uB_DC : ℝ) (uAn uBn : Ω → ℝ) (ω : Ω) :
    wireVoltage p a b uA_DC uB_DC uAn uBn ω =
      wireCurrent p a b uA_DC uB_DC uAn uBn ω * p.resistance b + uBn ω + uB_DC := by
  rw [wireVoltage_apply, wireCurrent_apply,
    p.wireVoltageDC_eq_loopCurrentDC_mul_add a b uA_DC uB_DC,
    p.wireVoltageNoise_eq_loopCurrentNoise_mul_add a b (uAn ω) (uBn ω)]
  ring

/-- Pointwise verification of Kirchhoff's branch laws at both Alice's and Bob's terminals. Because
both sides share the exact same wire voltage `U` and current `I`, current/voltage comparison cannot
expose a ground-loop DC source on a lossless wire. -/
theorem isKirchhoffSolution_dc (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    (uAn uBn : Ω → ℝ) (ω : Ω) :
    IsKirchhoffSolution (p.resistance a) (p.resistance b) uA_DC uB_DC (uAn ω) (uBn ω)
      (wireVoltage p a b uA_DC uB_DC uAn uBn ω) (wireCurrent p a b uA_DC uB_DC uAn uBn ω) := by
  have hsum : p.resistance a + p.resistance b ≠ 0 :=
    (add_pos (p.resistance_pos a) (p.resistance_pos b)).ne'
  rw [isKirchhoffSolution_iff, wireVoltage_apply, wireCurrent_apply,
    p.wireVoltageDC_eq, p.wireVoltageNoise_eq, p.loopCurrentDC_eq, p.loopCurrentNoise_eq]
  constructor <;> · field_simp; ring

/-- The loop current `I = I_DC + I_n` has Gaussian law `N(I_DC, S_i * B_W)`. -/
theorem hasLaw_wireCurrent (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    HasLaw (wireCurrent p a b uA_DC uB_DC uAn uBn)
      (gaussianReal (p.loopCurrentDC a b uA_DC uB_DC) (p.loopCurrentVariance a b)) P := by
  have hIn := hasLaw_idealLoopCurrent p a b hInd hA hB
  have hEq : wireCurrent p a b uA_DC uB_DC uAn uBn =
      fun ω ↦ p.loopCurrentDC a b uA_DC uB_DC + idealLoopCurrent p a b uAn uBn ω := by
    funext ω
    rw [wireCurrent_apply, idealLoopCurrent_apply, p.loopCurrentNoise_eq]
  rw [hEq]
  simpa only [zero_add] using gaussianReal_const_add hIn (p.loopCurrentDC a b uA_DC uB_DC)

/-- Invariance of the loop current distribution across `LH` and `HL`: both `I_DC` and the noise
variance of `I` are identical in `LH` and `HL`, so loop current measurements alone leak no bit
information. -/
theorem wireCurrent_LH_eq_HL_law (p : KLJNParams) (uA_DC uB_DC : ℝ)
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {uAn₁ uBn₁ : Ω₁ → ℝ} {uAn₂ uBn₂ : Ω₂ → ℝ}
    (hInd₁ : uAn₁ ⟂ᵢ[P₁] uBn₁)
    (hA₁ : HasLaw uAn₁ (gaussianReal 0 (p.thermalVariance .L)) P₁)
    (hB₁ : HasLaw uBn₁ (gaussianReal 0 (p.thermalVariance .H)) P₁)
    (hInd₂ : uAn₂ ⟂ᵢ[P₂] uBn₂)
    (hA₂ : HasLaw uAn₂ (gaussianReal 0 (p.thermalVariance .H)) P₂)
    (hB₂ : HasLaw uBn₂ (gaussianReal 0 (p.thermalVariance .L)) P₂) :
    P₁.map (wireCurrent p .L .H uA_DC uB_DC uAn₁ uBn₁) =
      P₂.map (wireCurrent p .H .L uA_DC uB_DC uAn₂ uBn₂) := by
  have hDC : p.loopCurrentDC .L .H uA_DC uB_DC = p.loopCurrentDC .H .L uA_DC uB_DC := by
    rw [p.loopCurrentDC_eq, p.loopCurrentDC_eq, add_comm]
  rw [(hasLaw_wireCurrent p .L .H uA_DC uB_DC hInd₁ hA₁ hB₁).map_eq,
    (hasLaw_wireCurrent p .H .L uA_DC uB_DC hInd₂ hA₂ hB₂).map_eq,
    hDC, p.loopCurrentVariance_symm .L .H]

/-- The wire voltage `U = U_DCw + U_ACw` has Gaussian law `N(U_DCw, S_u * B_W)`
(Section 2.1, line 149). -/
theorem hasLaw_wireVoltage (p : KLJNParams) (a b : ResistorChoice) (uA_DC uB_DC : ℝ)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance a)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b)) P) :
    HasLaw (wireVoltage p a b uA_DC uB_DC uAn uBn)
      (gaussianReal (p.wireVoltageDC a b uA_DC uB_DC) (p.wireVoltageVariance a b)) P := by
  have hUn := hasLaw_idealWireVoltage p a b hInd hA hB
  have hEq : wireVoltage p a b uA_DC uB_DC uAn uBn =
      fun ω ↦ p.wireVoltageDC a b uA_DC uB_DC + idealWireVoltage p a b uAn uBn ω := by
    funext ω
    rw [wireVoltage_apply, idealWireVoltage_apply, p.wireVoltageNoise_eq]
  rw [hEq]
  simpa only [zero_add] using gaussianReal_const_add hUn (p.wireVoltageDC a b uA_DC uB_DC)

/-- Wire voltage Gaussian law in the `LH` or `HL` key-exchange state with Alice DC offset `uDC`:
`U ∼ N(U_LH, U_ACw²)` for `LH` and `U ∼ N(U_HL, U_ACw²)` for `HL` (Equations (9), (10), (13)). -/
theorem hasLaw_wireVoltage_exchangeBit (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance b.toPair.1)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b.toPair.2)) P) :
    HasLaw (wireVoltage p b.toPair.1 b.toPair.2 uDC 0 uAn uBn)
      (gaussianReal (p.exchangeVoltageDC uDC b) p.wireNoiseVariance) P := by
  have hU := hasLaw_wireVoltage p b.toPair.1 b.toPair.2 uDC 0 hInd hA hB
  cases b <;> simpa using hU

/-- Expectation of the wire voltage equals `U_LH` in `LH` (Equation (9)) and `U_HL` in `HL`
(Equation (10)). -/
theorem mean_wireVoltage_exchangeBit (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance b.toPair.1)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b.toPair.2)) P) :
    P[wireVoltage p b.toPair.1 b.toPair.2 uDC 0 uAn uBn] = p.exchangeVoltageDC uDC b := by
  rw [(hasLaw_wireVoltage_exchangeBit p uDC b hInd hA hB).integral_eq, integral_id_gaussianReal]

/-- Equation (13): the wire noise variance in both `LH` and `HL` equals `U_ACw ^ 2`. -/
theorem variance_wireVoltage_exchangeBit (p : KLJNParams) (uDC : ℝ) (b : ExchangeBit)
    {uAn uBn : Ω → ℝ} (hInd : uAn ⟂ᵢ[P] uBn)
    (hA : HasLaw uAn (gaussianReal 0 (p.thermalVariance b.toPair.1)) P)
    (hB : HasLaw uBn (gaussianReal 0 (p.thermalVariance b.toPair.2)) P) :
    Var[wireVoltage p b.toPair.1 b.toPair.2 uDC 0 uAn uBn; P] = p.wireNoiseRMS ^ 2 := by
  rw [(hasLaw_wireVoltage_exchangeBit p uDC b hInd hA hB).variance_eq, variance_id_gaussianReal,
    p.wireNoiseRMS_sq]

end LoopCurrentCircuit

end Papers.arxiv_1806_05596
