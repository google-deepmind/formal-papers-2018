module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Faudzi Umar, Nurisya Mohd Shah,
   Hishamuddin Zainuddin, "Two Dimensional Plane, Modified Symplectic Structure and
   Quantization", arXiv:1802.02330 (v1), https://arxiv.org/abs/1802.02330. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_1802_02330.Defs

import PaperLib.Analysis.Fourier.PaleyWienerConvex
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Hilbert Space Representation, Irreducibility, and Noncommutative CCR

Schrödinger–Bopp unitary representation of `H²_θ` on `L²(ℝ², ℂ)` (`arXiv:1802.02330v1`, lines 58,
76, 156, 168–198): five Weyl relations (Eq. (19)), topological irreducibility (`θᵀ = -θ`,
`ħ ≠ 0`), quantization map, conventional & NCQM CCR (Eqs. (1), (20)) on `𝓢(ℝ², ℂ)` and
`C²`, Stone-generator links, and Gaussian Schwartz counterexamples for Eqs. (23)–(24).

## Main declarations

- `Papers.«arxiv-1802.02330».WaveSpace`: `L²(ℝ², ℂ)` Hilbert space.
- `Papers.«arxiv-1802.02330».positionShiftUnitary`,
  `Papers.«arxiv-1802.02330».boppModulationUnitary`,
  `Papers.«arxiv-1802.02330».centralPhaseUnitary`: unitary operators `U`, `V`, `W` (Eqs. (21),
  (22), line 168) satisfying all five Weyl relations (Eq. (19)).
- `Papers.«arxiv-1802.02330».deformedHeisenbergRep`,
  `Papers.«arxiv-1802.02330».isIrreducible_deformedHeisenbergRep`: full unitary representation of
  `H²_θ` and proof of topological irreducibility (`θᵀ = -θ`, `ħ ≠ 0`).
- `Papers.«arxiv-1802.02330».quantumBoppPosOp`, `Papers.«arxiv-1802.02330».momentumOp`,
  `Papers.«arxiv-1802.02330».quantizeObservable`,
  `Papers.«arxiv-1802.02330».commutator_quantumBoppPosOp`: Schwartz/C² differential operators,
  quantization map, and conventional/NCQM CCR (Eqs. (1), (20)).
- `Papers.«arxiv-1802.02330».discrepancy_E4_eq23_sign`,
  `Papers.«arxiv-1802.02330».discrepancy_E4_eq24_index`: Gaussian Schwartz counterexamples.

## Source correspondence

- Conventional CCR (Eq. (1), line 58), representation & Weyl relations (Eq. (19), lines
  168–175), NCQM CCR & quantization map (Eq. (20), lines 176–179), `L²(ℝ²)` realization &
  differential operators (Eqs. (21)–(24), lines 180–192):
  `Two_Dimensional_Plane,_Modified_Symplectic_Structure_and_Quantization_v2.tex`.

## Formalization Notes

- Literal Eq. (23) (`q^i - (i/2) θ^{ij} ∂_{q^j}`) yields `[q̂'^i, q̂'^j] = -i θ^{ij}`
  (`discrepancy_E4_eq23_sign`), and literal Eq. (24) (`-i ħ ∂_{q^j}`) has a free/mismatched
  derivative index (`discrepancy_E4_eq24_index`).
-/

public section
namespace Papers.arxiv_1802_02330
open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace Matrix ComplexConjugate FourierTransform LineDeriv SchwartzMap ENNReal

/-- The quantum Hilbert space `L²(ℝ², ℂ)` with respect to Lebesgue measure on `ConfigPlane`. -/
abbrev WaveSpace : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ConfigPlane)
private lemma mp_sub (a : ConfigPlane) :
    MeasurePreserving (fun q : ConfigPlane ↦ q - a) volume volume := by
  simpa only [sub_eq_add_neg] using
    MeasureTheory.measurePreserving_add_right (volume : Measure ConfigPlane) (-a)
private lemma skew_entries {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) :
    θ 0 0 = 0 ∧ θ 1 1 = 0 ∧ θ 1 0 = -θ 0 1 := by
  have h00 := congr_fun (congr_fun hθ 0) 0; have h11 := congr_fun (congr_fun hθ 1) 1
  have h01 := congr_fun (congr_fun hθ 0) 1
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00 h11 h01
  exact ⟨by linarith, by linarith, h01⟩
private lemma exp_I_real_mul (a b : ℝ) (z : ℂ) :
    Complex.exp (Complex.I * (a : ℂ)) * (Complex.exp (Complex.I * (b : ℂ)) * z) =
      Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) * z := by
  rw [← mul_assoc, ← Complex.exp_add, ← mul_add, Complex.ofReal_add]

/-- Position-shift unitary operator `U(a)` (Eq. (21)), acting a.e. by `ψ(q - a)`. -/
noncomputable def positionShiftUnitary (a : ConfigPlane) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (mp_sub a) (mp_sub (-a)) (.of_eq (funext fun q ↦ by simp))
/-- Almost-everywhere pointwise action of `positionShiftUnitary a` (Eq. (21)). -/
theorem coeFn_positionShiftUnitary (a : ConfigPlane) (ψ : WaveSpace) :
    ∀ᵐ q ∂(volume : Measure ConfigPlane), positionShiftUnitary a ψ q = ψ (q - a) :=
  (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (mp_sub a) (mp_sub (-a)) _ ψ).mono fun _ h ↦ h
@[simp] theorem positionShiftUnitary_zero :
    positionShiftUnitary (0 : ConfigPlane) = LinearIsometryEquiv.refl ℂ WaveSpace := by
  ext1 ψ; exact Lp.ext ((coeFn_positionShiftUnitary 0 ψ).mono fun q hq ↦ by simpa using hq)
/-- Additive group law for `positionShiftUnitary`: `U(a + a') = U(a) U(a')`. -/
theorem positionShiftUnitary_add (a a' : ConfigPlane) :
    positionShiftUnitary (a + a') = positionShiftUnitary a * positionShiftUnitary a' := by
  ext1 ψ; refine Lp.ext ?_
  filter_upwards [coeFn_positionShiftUnitary (a + a') ψ,
    coeFn_positionShiftUnitary a (positionShiftUnitary a' ψ),
    (mp_sub a).quasiMeasurePreserving.ae_eq_comp (coeFn_positionShiftUnitary a' ψ)] with q h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  change positionShiftUnitary (a + a') ψ q = positionShiftUnitary a (positionShiftUnitary a' ψ) q
  rw [h1, h2, h3, sub_sub]
@[simp] theorem positionShiftUnitary_symm (a : ConfigPlane) :
    (positionShiftUnitary a).symm = positionShiftUnitary (-a) := by
  ext1 ψ; refine (LinearIsometryEquiv.symm_apply_eq _).2 (Eq.symm ?_)
  change (positionShiftUnitary a * positionShiftUnitary (-a)) ψ = ψ
  rw [← positionShiftUnitary_add, add_neg_cancel, positionShiftUnitary_zero]; rfl

private noncomputable def phaseMulFn (b : ConfigPlane) (ψ : WaveSpace) : ConfigPlane → ℂ :=
  fun q ↦ Complex.exp (Complex.I * (⟪b, q⟫_ℝ : ℂ)) * ψ q
private lemma memLp_phaseMulFn (b : ConfigPlane) (ψ : WaveSpace) :
    MemLp (phaseMulFn b ψ) 2 (volume : Measure ConfigPlane) :=
  (Lp.memLp ψ).mono (((by fun_prop : Continuous fun q : ConfigPlane ↦
    Complex.exp (Complex.I * (⟪b, q⟫_ℝ : ℂ))).aestronglyMeasurable).mul (Lp.aestronglyMeasurable ψ))
    (.of_forall fun q ↦ by simp [phaseMulFn, Complex.norm_exp_I_mul_ofReal])
/-- Pure phase-modulation unitary operator `(M(b) ψ)(q) = exp(i ⟪b, q⟫) ψ(q)` on `WaveSpace`. -/
noncomputable def phaseModulationUnitary (b : ConfigPlane) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace where
  toFun ψ := (memLp_phaseMulFn b ψ).toLp (phaseMulFn b ψ)
  invFun ψ := (memLp_phaseMulFn (-b) ψ).toLp (phaseMulFn (-b) ψ)
  map_add' ψ₁ ψ₂ := by
    rw [← MemLp.toLp_add (memLp_phaseMulFn b ψ₁) (memLp_phaseMulFn b ψ₂)]
    exact MemLp.toLp_congr _ _ ((Lp.coeFn_add ψ₁ ψ₂).mono fun q hq ↦ by
      change Complex.exp (Complex.I * (⟪b, q⟫_ℝ : ℂ)) * (ψ₁ + ψ₂) q = _ + _
      rw [hq, Pi.add_apply, mul_add]; rfl)
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_phaseMulFn b ψ)]
    exact MemLp.toLp_congr _ _ ((Lp.coeFn_smul c ψ).mono fun q hq ↦ by
      simp only [phaseMulFn, hq, Pi.smul_apply, smul_eq_mul]; ring)
  left_inv ψ := Lp.ext <| by
    filter_upwards [(memLp_phaseMulFn (-b) _).coeFn_toLp, (memLp_phaseMulFn b ψ).coeFn_toLp] with
      q h1 h2
    rw [h1, phaseMulFn, h2, phaseMulFn, exp_I_real_mul, inner_neg_left, neg_add_cancel]; simp
  right_inv ψ := Lp.ext <| by
    filter_upwards [(memLp_phaseMulFn b _).coeFn_toLp, (memLp_phaseMulFn (-b) ψ).coeFn_toLp] with
      q h1 h2
    rw [h1, phaseMulFn, h2, phaseMulFn, exp_I_real_mul, inner_neg_left, add_neg_cancel]; simp
  norm_map' ψ := by
    change ‖(memLp_phaseMulFn b ψ).toLp (phaseMulFn b ψ)‖ = ‖ψ‖; rw [Lp.norm_def, Lp.norm_def]
    exact congrArg _ (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable ψ)
      ((memLp_phaseMulFn b ψ).coeFn_toLp.mono fun q hq ↦ by
        rw [hq, phaseMulFn, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]))
/-- Almost-everywhere pointwise action of `phaseModulationUnitary b`. -/
theorem coeFn_phaseModulationUnitary (b : ConfigPlane) (ψ : WaveSpace) :
    ∀ᵐ q ∂(volume : Measure ConfigPlane),
      phaseModulationUnitary b ψ q = Complex.exp (Complex.I * (⟪b, q⟫_ℝ : ℂ)) * ψ q :=
  (memLp_phaseMulFn b ψ).coeFn_toLp.mono fun _ h ↦ h
@[simp] theorem phaseModulationUnitary_zero :
    phaseModulationUnitary (0 : ConfigPlane) = LinearIsometryEquiv.refl ℂ WaveSpace := by
  ext1 ψ; exact Lp.ext ((coeFn_phaseModulationUnitary 0 ψ).mono fun q hq ↦ by simpa using hq)
/-- Additive group law for `phaseModulationUnitary`: `M(b + b') = M(b) M(b')`. -/
theorem phaseModulationUnitary_add (b b' : ConfigPlane) :
    phaseModulationUnitary (b + b') = phaseModulationUnitary b * phaseModulationUnitary b' := by
  ext1 ψ; refine Lp.ext ?_
  filter_upwards [coeFn_phaseModulationUnitary (b + b') ψ,
    coeFn_phaseModulationUnitary b (phaseModulationUnitary b' ψ),
    coeFn_phaseModulationUnitary b' ψ] with q h12 h1 h2
  change _ = phaseModulationUnitary b (phaseModulationUnitary b' ψ) q
  rw [h12, h1, h2, exp_I_real_mul, inner_add_left]
@[simp] theorem phaseModulationUnitary_symm (b : ConfigPlane) :
    (phaseModulationUnitary b).symm = phaseModulationUnitary (-b) := by ext1 ψ; rfl
/-- Bopp-shifted unitary operator `V(b)` (Eq. (22)): `exp(i ⟪b, q⟫) ψ(q - (1/2) θ b)`. -/
noncomputable def boppModulationUnitary (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (b : ConfigPlane) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  phaseModulationUnitary b * positionShiftUnitary ((1 / 2 : ℝ) • thetaShift θ b)
/-- Almost-everywhere pointwise action of `boppModulationUnitary θ b` (Eq. (22)). -/
theorem coeFn_boppModulationUnitary (θ : Matrix (Fin 2) (Fin 2) ℝ) (b : ConfigPlane)
    (ψ : WaveSpace) : ∀ᵐ q ∂(volume : Measure ConfigPlane), boppModulationUnitary θ b ψ q =
      Complex.exp (Complex.I * (⟪b, q⟫_ℝ : ℂ)) * ψ (q - (1 / 2 : ℝ) • thetaShift θ b) := by
  filter_upwards [coeFn_phaseModulationUnitary b
    (positionShiftUnitary ((1 / 2 : ℝ) • thetaShift θ b) ψ),
    coeFn_positionShiftUnitary ((1 / 2 : ℝ) • thetaShift θ b) ψ] with q hp hs
  exact hp.trans (by rw [hs])
@[simp] theorem boppModulationUnitary_zero (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    boppModulationUnitary θ 0 = LinearIsometryEquiv.refl ℂ WaveSpace := by
  simp [boppModulationUnitary]
private noncomputable def scalarPhaseUnitary (r : ℝ) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace where
  toFun ψ := Complex.exp (Complex.I * (r : ℂ)) • ψ
  invFun ψ := Complex.exp (Complex.I * ((-r : ℝ) : ℂ)) • ψ
  map_add' _ _ := smul_add _ _ _
  map_smul' _ ψ := by dsimp; rw [smul_comm]
  left_inv ψ := by dsimp; rw [← mul_smul, ← Complex.exp_add]; simp [neg_add_cancel]
  right_inv ψ := by dsimp; rw [← mul_smul, ← Complex.exp_add]; simp [add_neg_cancel]
  norm_map' ψ := by simp [norm_smul, Complex.norm_exp_I_mul_ofReal]
private lemma scalarPhaseUnitary_zero :
    scalarPhaseUnitary 0 = LinearIsometryEquiv.refl ℂ WaveSpace := by
  ext1 ψ; change Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • ψ = ψ; simp
/-- Central-phase unitary operator `W(c, d) = e^{-i(c ħ + d ϑ)}` (line 168). -/
noncomputable def centralPhaseUnitary (ħ ϑ c d : ℝ) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  scalarPhaseUnitary (-(c * ħ + d * ϑ))
/-- Action of `centralPhaseUnitary` on a state `ψ : WaveSpace`. -/
theorem centralPhaseUnitary_apply (ħ ϑ c d : ℝ) (ψ : WaveSpace) :
    centralPhaseUnitary ħ ϑ c d ψ =
      Complex.exp (-Complex.I * ((c * ħ + d * ϑ : ℝ) : ℂ)) • ψ := by
  change Complex.exp (Complex.I * ((-(c * ħ + d * ϑ) : ℝ) : ℂ)) • ψ = _; congr 2; push_cast; ring
/-- Unitary operator element for `positionShiftUnitary`. -/
noncomputable def positionShiftOp (a : ConfigPlane) : unitary (WaveSpace →L[ℂ] WaveSpace) :=
  Unitary.linearIsometryEquiv.symm (positionShiftUnitary a)
/-- Unitary operator element for `boppModulationUnitary`. -/
noncomputable def boppModulationOp (θ : Matrix (Fin 2) (Fin 2) ℝ) (b : ConfigPlane) :
    unitary (WaveSpace →L[ℂ] WaveSpace) :=
  Unitary.linearIsometryEquiv.symm (boppModulationUnitary θ b)
/-- Unitary operator element for `centralPhaseUnitary`. -/
noncomputable def centralPhaseOp (ħ ϑ c d : ℝ) : unitary (WaveSpace →L[ℂ] WaveSpace) :=
  Unitary.linearIsometryEquiv.symm (centralPhaseUnitary ħ ϑ c d)
@[simp] theorem coe_positionShiftOp (a : ConfigPlane) :
    (positionShiftOp a : WaveSpace →L[ℂ] WaveSpace) = positionShiftUnitary a := by rfl
@[simp] theorem coe_boppModulationOp (θ : Matrix (Fin 2) (Fin 2) ℝ) (b : ConfigPlane) :
    (boppModulationOp θ b : WaveSpace →L[ℂ] WaveSpace) = boppModulationUnitary θ b := by rfl
@[simp] theorem coe_centralPhaseOp (ħ ϑ c d : ℝ) :
    (centralPhaseOp ħ ϑ c d : WaveSpace →L[ℂ] WaveSpace) = centralPhaseUnitary ħ ϑ c d := by rfl
private lemma boppModulation_ae (θ : Matrix (Fin 2) (Fin 2) ℝ) (B B' : ConfigPlane)
    (ψ : WaveSpace) : ∀ᵐ q ∂(volume : Measure ConfigPlane),
      (boppModulationUnitary θ B * boppModulationUnitary θ B') ψ q =
        Complex.exp (Complex.I * ((⟪B + B', q⟫_ℝ -
          (1 / 2 : ℝ) * ⟪B', thetaShift θ B⟫_ℝ : ℝ) : ℂ)) *
          ψ (q - (1 / 2 : ℝ) • thetaShift θ (B + B')) := by
  filter_upwards [coeFn_boppModulationUnitary θ B (boppModulationUnitary θ B' ψ),
    (mp_sub ((1 / 2 : ℝ) • thetaShift θ B)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_boppModulationUnitary θ B' ψ)] with q hB hB'
  dsimp only [Function.comp_apply] at hB'
  change boppModulationUnitary θ B (boppModulationUnitary θ B' ψ) q = _
  rw [hB, hB', exp_I_real_mul]; congr 2
  · congr 2; simp only [inner_add_left, inner_sub_right, real_inner_smul_right]; ring
  · rw [sub_sub]; congr 1; simp only [map_add, smul_add]
/-- First Weyl relation (Eq. (19)): position shifts commute. -/
theorem positionShiftUnitary_comm (a a' : ConfigPlane) :
    positionShiftUnitary a * positionShiftUnitary a' =
      positionShiftUnitary a' * positionShiftUnitary a := by
  rw [← positionShiftUnitary_add, add_comm, positionShiftUnitary_add]
/-- Second Weyl relation (Eq. (19), vector form). -/
theorem boppModulationUnitary_mul_comm {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (B B' : ConfigPlane) (ψ : WaveSpace) :
    (boppModulationUnitary θ B * boppModulationUnitary θ B') ψ =
      Complex.exp (Complex.I * ((∑ i, ∑ j, θ i j * B'.ofLp j * B.ofLp i : ℝ) : ℂ)) •
        (boppModulationUnitary θ B' * boppModulationUnitary θ B) ψ := Lp.ext <| by
  filter_upwards [boppModulation_ae θ B B' ψ, boppModulation_ae θ B' B ψ,
    Lp.coeFn_smul (Complex.exp (Complex.I * ((∑ i, ∑ j, θ i j * B'.ofLp j * B.ofLp i : ℝ) : ℂ)))
      ((boppModulationUnitary θ B' * boppModulationUnitary θ B) ψ)] with q h1 h2 hs
  rw [h1, hs, Pi.smul_apply, smul_eq_mul, h2, exp_I_real_mul]; congr 2
  · congr 2
    have hsum : (∑ i, ∑ j, θ i j * B'.ofLp j * B.ofLp i) = ⟪B, thetaShift θ B'⟫_ℝ := by
      rw [inner_thetaShift_eq_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, inner_thetaShift_skew hθ B' B, add_comm B' B]; ring
  · rw [add_comm B' B]
/-- Second Weyl relation (Eq. (19), operator form). -/
theorem boppModulationUnitary_clm_comm {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (B B' : ConfigPlane) :
    ((boppModulationUnitary θ B * boppModulationUnitary θ B' :
        WaveSpace ≃ₗᵢ[ℂ] WaveSpace) : WaveSpace →L[ℂ] WaveSpace) =
      Complex.exp (Complex.I * ((∑ i, ∑ j, θ i j * B'.ofLp j * B.ofLp i : ℝ) : ℂ)) •
        ((boppModulationUnitary θ B' * boppModulationUnitary θ B :
          WaveSpace ≃ₗᵢ[ℂ] WaveSpace) : WaveSpace →L[ℂ] WaveSpace) :=
  ContinuousLinearMap.ext (boppModulationUnitary_mul_comm hθ B B')
/-- Third Weyl relation (Eq. (19), vector form): `V(B) U(ħ A) = e^{i ħ ⟪B, A⟫} U(ħ A) V(B)`. -/
theorem boppModulationUnitary_mul_positionShiftUnitary (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (ħ : ℝ) (B A : ConfigPlane) (ψ : WaveSpace) :
    (boppModulationUnitary θ B * positionShiftUnitary (ħ • A)) ψ =
      Complex.exp (Complex.I * ((ħ * ⟪B, A⟫_ℝ : ℝ) : ℂ)) •
        (positionShiftUnitary (ħ • A) * boppModulationUnitary θ B) ψ := Lp.ext <| by
  filter_upwards [coeFn_boppModulationUnitary θ B (positionShiftUnitary (ħ • A) ψ),
    (mp_sub ((1 / 2 : ℝ) • thetaShift θ B)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_positionShiftUnitary (ħ • A) ψ),
    Lp.coeFn_smul (Complex.exp (Complex.I * ((ħ * ⟪B, A⟫_ℝ : ℝ) : ℂ)))
      ((positionShiftUnitary (ħ • A) * boppModulationUnitary θ B) ψ),
    coeFn_positionShiftUnitary (ħ • A) (boppModulationUnitary θ B ψ),
    (mp_sub (ħ • A)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_boppModulationUnitary θ B ψ)] with q hb ha hsm hu hb'
  dsimp only [Function.comp_apply] at ha hb'
  change boppModulationUnitary θ B (positionShiftUnitary (ħ • A) ψ) q = _
  rw [hb, ha, hsm, Pi.smul_apply, smul_eq_mul]
  change _ = _ * positionShiftUnitary (ħ • A) (boppModulationUnitary θ B ψ) q
  rw [hu, hb', exp_I_real_mul]; congr 2
  · congr 2; simp only [inner_sub_right, real_inner_smul_right]; ring
  · rw [sub_right_comm]
/-- Third Weyl relation (Eq. (19), operator form). -/
theorem boppModulationUnitary_clm_positionShiftUnitary (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (ħ : ℝ) (B A : ConfigPlane) :
    ((boppModulationUnitary θ B * positionShiftUnitary (ħ • A) :
        WaveSpace ≃ₗᵢ[ℂ] WaveSpace) : WaveSpace →L[ℂ] WaveSpace) =
      Complex.exp (Complex.I * ((ħ * ⟪B, A⟫_ℝ : ℝ) : ℂ)) •
        ((positionShiftUnitary (ħ • A) * boppModulationUnitary θ B :
          WaveSpace ≃ₗᵢ[ℂ] WaveSpace) : WaveSpace →L[ℂ] WaveSpace) :=
  ContinuousLinearMap.ext (boppModulationUnitary_mul_positionShiftUnitary θ ħ B A)
private lemma lie_comm_scalarPhase (e : WaveSpace ≃ₗᵢ[ℂ] WaveSpace) (r : ℝ) :
    e * scalarPhaseUnitary r = scalarPhaseUnitary r * e := by
  ext1 ψ; change e (Complex.exp (Complex.I * (r : ℂ)) • ψ) = _; exact map_smul e _ ψ
/-- Fourth Weyl relation (Eq. (19)): `U(a)` commutes with `W(c, d)`. -/
theorem positionShiftUnitary_mul_centralPhaseUnitary (a : ConfigPlane) (ħ ϑ c d : ℝ) :
    positionShiftUnitary a * centralPhaseUnitary ħ ϑ c d =
      centralPhaseUnitary ħ ϑ c d * positionShiftUnitary a := lie_comm_scalarPhase _ _
/-- Fifth Weyl relation (Eq. (19)): `V(b)` commutes with `W(c, d)`. -/
theorem boppModulationUnitary_mul_centralPhaseUnitary (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (b : ConfigPlane) (ħ ϑ c d : ℝ) :
    boppModulationUnitary θ b * centralPhaseUnitary ħ ϑ c d =
      centralPhaseUnitary ħ ϑ c d * boppModulationUnitary θ b := lie_comm_scalarPhase _ _
private noncomputable def repEquiv (θ : Matrix (Fin 2) (Fin 2) ℝ) (ħ : ℝ)
    (g : DeformedHeisenbergGroup θ) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace :=
  scalarPhaseUnitary (g.c * ħ + g.d - (1 / 2 : ℝ) * ħ * ⟪g.b, g.a⟫_ℝ) *
    (boppModulationUnitary θ g.b * positionShiftUnitary (ħ • g.a))
private lemma coeFn_repEquiv (θ : Matrix (Fin 2) (Fin 2) ℝ) (ħ : ℝ)
    (g : DeformedHeisenbergGroup θ) (ψ : WaveSpace) :
    ∀ᵐ q ∂(volume : Measure ConfigPlane), repEquiv θ ħ g ψ q =
      Complex.exp (Complex.I * ((g.c * ħ + g.d - (1 / 2 : ℝ) * ħ * ⟪g.b, g.a⟫_ℝ +
        ⟪g.b, q⟫_ℝ : ℝ) : ℂ)) * ψ (q - (1 / 2 : ℝ) • thetaShift θ g.b - ħ • g.a) := by
  let α : ℂ := Complex.exp (Complex.I * ((g.c * ħ + g.d - (1 / 2 : ℝ) * ħ * ⟪g.b, g.a⟫_ℝ : ℝ) : ℂ))
  change ∀ᵐ q ∂volume, (α • boppModulationUnitary θ g.b (positionShiftUnitary (ħ • g.a) ψ)) q = _
  filter_upwards [Lp.coeFn_smul α (boppModulationUnitary θ g.b (positionShiftUnitary (ħ • g.a) ψ)),
    coeFn_boppModulationUnitary θ g.b (positionShiftUnitary (ħ • g.a) ψ),
    (mp_sub ((1 / 2 : ℝ) • thetaShift θ g.b)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_positionShiftUnitary (ħ • g.a) ψ)] with q hsm hb hsh
  dsimp only [Function.comp_apply] at hsh
  rw [hsm, Pi.smul_apply, smul_eq_mul, hb, hsh, exp_I_real_mul]
/-- Unitary group representation `T : H²_θ →* U(L²(ℝ², ℂ))` for `θᵀ = -θ` and `ħ : ℝ`. -/
noncomputable def deformedHeisenbergRep (θ : Matrix (Fin 2) (Fin 2) ℝ) (hθ : θᵀ = -θ)
    (ħ : ℝ) : DeformedHeisenbergGroup θ →* (WaveSpace ≃ₗᵢ[ℂ] WaveSpace) where
  toFun := repEquiv θ ħ
  map_one' := by ext1 ψ; change repEquiv θ ħ 1 ψ = ψ; simp [repEquiv, scalarPhaseUnitary_zero]
  map_mul' g g' := by
    ext1 ψ; refine Lp.ext ?_
    filter_upwards [coeFn_repEquiv θ ħ (g * g') ψ, coeFn_repEquiv θ ħ g (repEquiv θ ħ g' ψ),
      (mp_sub ((1 / 2 : ℝ) • thetaShift θ g.b + ħ • g.a)).quasiMeasurePreserving.ae_eq_comp
        (coeFn_repEquiv θ ħ g' ψ)] with q hmul h1 h2
    dsimp only [Function.comp_apply] at h2
    change repEquiv θ ħ (g * g') ψ q = repEquiv θ ħ g (repEquiv θ ħ g' ψ) q
    rw [hmul, h1, show q - (1 / 2 : ℝ) • thetaShift θ g.b - ħ • g.a =
      q - ((1 / 2 : ℝ) • thetaShift θ g.b + ħ • g.a) by abel, h2, exp_I_real_mul]; congr 2
    · congr 2
      rw [DeformedHeisenbergGroup.mul_a, DeformedHeisenbergGroup.mul_b,
        DeformedHeisenbergGroup.mul_c, DeformedHeisenbergGroup.mul_d_of_transpose_eq_neg hθ]
      simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_right]
      rw [inner_thetaShift_skew hθ g'.b g.b]; ring
    · simp only [DeformedHeisenbergGroup.mul_a, DeformedHeisenbergGroup.mul_b, map_add, smul_add]
      abel
/-- Companion homomorphism of `deformedHeisenbergRep` into `unitary (WaveSpace →L[ℂ] WaveSpace)`. -/
noncomputable def deformedHeisenbergUnitaryRep (θ : Matrix (Fin 2) (Fin 2) ℝ) (hθ : θᵀ = -θ)
    (ħ : ℝ) : DeformedHeisenbergGroup θ →* unitary (WaveSpace →L[ℂ] WaveSpace) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp (deformedHeisenbergRep θ hθ ħ)
/-- Almost-everywhere evaluation of `deformedHeisenbergRep θ hθ ħ g ψ`. -/
theorem coeFn_deformedHeisenbergRep {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (ħ : ℝ)
    (g : DeformedHeisenbergGroup θ) (ψ : WaveSpace) :
    ∀ᵐ q ∂(volume : Measure ConfigPlane), deformedHeisenbergRep θ hθ ħ g ψ q =
      Complex.exp (Complex.I * ((g.c * ħ + g.d - (1 / 2 : ℝ) * ħ * ⟪g.b, g.a⟫_ℝ +
        ⟪g.b, q⟫_ℝ : ℝ) : ℂ)) * ψ (q - (1 / 2 : ℝ) • thetaShift θ g.b - ħ • g.a) :=
  coeFn_repEquiv θ ħ g ψ
@[simp] theorem deformedHeisenbergRep_position {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (ħ : ℝ) (a : ConfigPlane) :
    deformedHeisenbergRep θ hθ ħ ⟨a, 0, 0, 0⟩ = positionShiftUnitary (ħ • a) := by
  ext1 ψ; change repEquiv θ ħ ⟨a, 0, 0, 0⟩ ψ = _; simp [repEquiv, scalarPhaseUnitary_zero]
@[simp] theorem deformedHeisenbergRep_bopp {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (ħ : ℝ)
    (b : ConfigPlane) :
    deformedHeisenbergRep θ hθ ħ ⟨0, b, 0, 0⟩ = boppModulationUnitary θ b := by
  ext1 ψ; change repEquiv θ ħ ⟨0, b, 0, 0⟩ ψ = _; simp [repEquiv, scalarPhaseUnitary_zero]
@[simp] theorem deformedHeisenbergRep_central {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (ħ c d : ℝ) : deformedHeisenbergRep θ hθ ħ ⟨0, 0, -c, -d⟩ = centralPhaseUnitary ħ 1 c d := by
  ext1 ψ; change repEquiv θ ħ ⟨0, 0, -c, -d⟩ ψ = _
  simp only [repEquiv, smul_zero, positionShiftUnitary_zero, boppModulationUnitary_zero,
    centralPhaseUnitary]
  change scalarPhaseUnitary ((-c) * ħ + (-d) - (1 / 2 : ℝ) * ħ * ⟪(0 : ConfigPlane), 0⟫_ℝ) ψ = _
  congr 2; simp; ring
private lemma lintegral_enorm_sq_eq_zero_iff (f : WaveSpace) :
    ∫⁻ q, ‖f q‖ₑ ^ 2 ∂(volume : Measure ConfigPlane) = 0 ↔ f = 0 := by
  rw [lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable f).eNorm.pow_const 2)]
  refine ⟨fun hz ↦ Lp.ext ?_, fun hf ↦ ?_⟩
  · filter_upwards [hz, Lp.coeFn_zero ℂ 2 (volume : Measure ConfigPlane)] with _ hq hz0
    simpa [hz0] using hq
  · subst hf; filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ConfigPlane)] with q hq
    change ‖(0 : WaveSpace) q‖ₑ ^ 2 = 0; rw [hq]; simp
/-- **Topological irreducibility of `deformedHeisenbergRep`** (lines 76, 156, 198):
for `θᵀ = -θ` and `ħ ≠ 0`, any closed `ℂ`-submodule of `WaveSpace` invariant under
`deformedHeisenbergRep θ hθ ħ` is either `⊥` or `⊤`. -/
theorem isIrreducible_deformedHeisenbergRep {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    {ħ : ℝ} (hħ : ħ ≠ 0) (K : Submodule ℂ WaveSpace) (hK_closed : IsClosed (K : Set WaveSpace))
    (hK_inv : ∀ g : DeformedHeisenbergGroup θ, ∀ ψ ∈ K, deformedHeisenbergRep θ hθ ħ g ψ ∈ K) :
    K = ⊥ ∨ K = ⊤ := by
  by_cases hK : K = ⊥; · exact Or.inl hK
  right; have : CompleteSpace K := hK_closed.completeSpace_coe
  have hpos : ∀ u, ∀ φ ∈ K, positionShiftUnitary u φ ∈ K := fun u φ hφ ↦ by
    simpa [deformedHeisenbergRep_position, smul_inv_smul₀ hħ] using hK_inv ⟨ħ⁻¹ • u, 0, 0, 0⟩ φ hφ
  have hphase : ∀ b, ∀ φ ∈ K, phaseModulationUnitary b φ ∈ K := fun b φ hφ ↦ by
    have hb := hK_inv ⟨0, b, 0, 0⟩ _ (hpos (-((1 / 2 : ℝ) • thetaShift θ b)) φ hφ)
    have heq : boppModulationUnitary θ b
        (positionShiftUnitary (-((1 / 2 : ℝ) • thetaShift θ b)) φ) =
        phaseModulationUnitary b φ := by
      change (phaseModulationUnitary b * positionShiftUnitary ((1 / 2 : ℝ) • thetaShift θ b) *
        positionShiftUnitary (-((1 / 2 : ℝ) • thetaShift θ b))) φ = _
      rw [mul_assoc, ← positionShiftUnitary_add, add_neg_cancel, positionShiftUnitary_zero]; rfl
    rwa [deformedHeisenbergRep_bopp, heq] at hb
  obtain ⟨ψ, hψK, hψne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro χ hχK
  have h_ae : ∀ u, ∀ᵐ q ∂(volume : Measure ConfigPlane), star (χ q) * ψ (q - u) = 0 := fun u ↦ by
    let f : ConfigPlane → ℂ := fun q ↦ star (χ q) * positionShiftUnitary u ψ q
    have hF : ∀ ξ : ConfigPlane, 𝓕 f ξ = 0 := fun ξ ↦ by
      have hi : ⟪χ, phaseModulationUnitary ((-2 * Real.pi) • ξ) (positionShiftUnitary u ψ)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' K χ).mp hχK _ (hphase _ _ (hpos u ψ hψK))
      rw [L2.inner_def] at hi; rw [Real.fourier_eq', ← hi]; refine integral_congr_ae ?_
      filter_upwards [coeFn_phaseModulationUnitary ((-2 * Real.pi) • ξ)
        (positionShiftUnitary u ψ)] with q hq
      dsimp only [f]; rw [hq, RCLike.inner_apply, real_inner_smul_left, real_inner_comm q ξ]
      simp [Complex.ofReal_mul, Complex.ofReal_neg]; ring_nf
    filter_upwards [((Lp.memLp χ).star.integrable_mul
      (Lp.memLp (positionShiftUnitary u ψ))).ae_eq_zero_of_fourier_ae_eq_zero (.of_forall hF),
      coeFn_positionShiftUnitary u ψ] with q hfq hsq
    dsimp only [f, Pi.zero_apply] at hfq; rwa [← hsq]
  let χ₀ := (Lp.aestronglyMeasurable χ).mk χ; let ψ₀ := (Lp.aestronglyMeasurable ψ).mk ψ
  have hχ₀_ae : (⇑χ : ConfigPlane → ℂ) =ᵐ[volume] χ₀ := (Lp.aestronglyMeasurable χ).ae_eq_mk
  have hψ₀_ae : (⇑ψ : ConfigPlane → ℂ) =ᵐ[volume] ψ₀ := (Lp.aestronglyMeasurable ψ).ae_eq_mk
  have hχ_m : Measurable χ₀ := (Lp.aestronglyMeasurable χ).stronglyMeasurable_mk.measurable
  have hψ_m : Measurable ψ₀ := (Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.measurable
  have hprod_m : Measurable fun p : ConfigPlane × ConfigPlane ↦
      ‖χ₀ p.1‖ₑ ^ 2 * ‖ψ₀ (p.1 - p.2)‖ₑ ^ 2 :=
    ((hχ_m.comp measurable_fst).eNorm.pow_const 2).mul
      ((hψ_m.comp (measurable_fst.sub measurable_snd)).eNorm.pow_const 2)
  have hslice : ∀ u, ∫⁻ q, ‖χ₀ q‖ₑ ^ 2 * ‖ψ₀ (q - u)‖ₑ ^ 2 ∂(volume : Measure ConfigPlane) = 0 :=
    fun u ↦ lintegral_eq_zero_of_ae_eq_zero <| by
      filter_upwards [h_ae u, hχ₀_ae, (mp_sub u).quasiMeasurePreserving.ae_eq_comp hψ₀_ae] with
        q h0 hc hp
      dsimp only [Function.comp_apply] at hp
      rcases mul_eq_zero.mp (by rwa [← hc, ← hp] : star (χ₀ q) * ψ₀ (q - u) = 0) with hc0 | hp0
      · simp [star_eq_zero.mp hc0]
      · simp [hp0]
  have h1 : ∫⁻ u, ∫⁻ q, ‖χ₀ q‖ₑ ^ 2 * ‖ψ₀ (q - u)‖ₑ ^ 2 ∂volume ∂volume = 0 := by simp [hslice]
  rw [← lintegral_prod_symm' _ hprod_m, lintegral_prod _ hprod_m.aemeasurable] at h1
  have hinner : ∀ q : ConfigPlane, ∫⁻ u, ‖χ₀ q‖ₑ ^ 2 * ‖ψ₀ (q - u)‖ₑ ^ 2 ∂volume =
      ‖χ₀ q‖ₑ ^ 2 * ∫⁻ y, ‖ψ₀ y‖ₑ ^ 2 ∂volume := fun q ↦ by
    have hm : Measurable fun u : ConfigPlane ↦ ‖ψ₀ (q - u)‖ₑ ^ 2 :=
      (hψ_m.comp (measurable_const.sub measurable_id)).eNorm.pow_const 2
    rw [lintegral_const_mul _ hm]; congr 1
    simp_rw [show ∀ u, q - u = -u + q from fun _ ↦ (neg_add_eq_sub _ _).symm]
    rw [lintegral_neg_eq_self (μ := (volume : Measure ConfigPlane)) (fun v ↦ ‖ψ₀ (v + q)‖ₑ ^ 2)]
    exact lintegral_add_right_eq_self (μ := (volume : Measure ConfigPlane)) (fun y ↦ ‖ψ₀ y‖ₑ ^ 2) q
  simp_rw [hinner] at h1; rw [lintegral_mul_const _ (hχ_m.eNorm.pow_const 2)] at h1
  have hψ_pos : ∫⁻ y, ‖ψ₀ y‖ₑ ^ 2 ∂(volume : Measure ConfigPlane) ≠ 0 := by
    have hc : ∫⁻ y, ‖ψ₀ y‖ₑ ^ 2 ∂volume = ∫⁻ y, ‖ψ y‖ₑ ^ 2 ∂volume :=
      lintegral_congr_ae (hψ₀_ae.symm.mono fun _ hy ↦ by dsimp only; rw [hy])
    rw [hc]; exact mt (lintegral_enorm_sq_eq_zero_iff ψ).mp hψne
  have hcχ : ∫⁻ q, ‖χ q‖ₑ ^ 2 ∂volume = ∫⁻ q, ‖χ₀ q‖ₑ ^ 2 ∂volume :=
    lintegral_congr_ae (hχ₀_ae.mono fun _ hq ↦ by dsimp only; rw [hq])
  exact (lintegral_enorm_sq_eq_zero_iff χ).mp (hcχ.trans ((mul_eq_zero.mp h1).resolve_right hψ_pos))
/-- Pointwise coordinate partial derivative `∂_{q^i} ψ(q)` on `ConfigPlane → ℂ`. -/
noncomputable def c2PartialDeriv (i : Fin 2) (ψ : ConfigPlane → ℂ) (q : ConfigPlane) : ℂ :=
  fderiv ℝ ψ q (stdBasisVec i)
/-- Pointwise momentum operator `p̂_i ψ(q) = -i ħ ∂_{q^i} ψ(q)` on `ConfigPlane → ℂ`. -/
noncomputable def c2MomentumOp (ħ : ℝ) (i : Fin 2) (ψ : ConfigPlane → ℂ) (q : ConfigPlane) : ℂ :=
  -Complex.I * (ħ : ℂ) * c2PartialDeriv i ψ q
/-- Pointwise Bopp position operator `(q̂'^i ψ)(q)` on `ConfigPlane → ℂ`. -/
noncomputable def c2BoppPosOp (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (ψ : ConfigPlane → ℂ) (q : ConfigPlane) : ℂ :=
  (q.ofLp i : ℂ) * ψ q + (Complex.I / 2) * ∑ j : Fin 2, (θ i j : ℂ) * c2PartialDeriv j ψ q
private lemma diff_c2PartialDeriv {ψ : ConfigPlane → ℂ} (hψ : ContDiff ℝ 2 ψ) (j : Fin 2) :
    Differentiable ℝ (c2PartialDeriv j ψ) :=
  ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).clm_apply
    (differentiable_const (stdBasisVec j))
private lemma c2PartialDeriv_comm {ψ : ConfigPlane → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (i j : Fin 2) (q : ConfigPlane) :
    c2PartialDeriv i (c2PartialDeriv j ψ) q = c2PartialDeriv j (c2PartialDeriv i ψ) q := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) q :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) q
  have h1 : ∀ a b, c2PartialDeriv a (c2PartialDeriv b ψ) q =
      fderiv ℝ (fderiv ℝ ψ) q (stdBasisVec a) (stdBasisVec b) := fun a b ↦ by
    change fderiv ℝ (fun y ↦ fderiv ℝ ψ y (stdBasisVec b)) q (stdBasisVec a) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [h1 i j, h1 j i]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (stdBasisVec i) (stdBasisVec j)
private lemma c2PartialDeriv_const_mul {ψ : ConfigPlane → ℂ} (hψ : Differentiable ℝ ψ)
    (c : ℂ) (i : Fin 2) (q : ConfigPlane) :
    c2PartialDeriv i (fun y ↦ c * ψ y) q = c * c2PartialDeriv i ψ q := by
  change fderiv ℝ (fun y ↦ c * ψ y) q (stdBasisVec i) = _; rw [fderiv_const_mul (hψ q)]; rfl
private lemma c2PartialDeriv_bopp {ψ : ConfigPlane → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (θ : Matrix (Fin 2) (Fin 2) ℝ) (b k : Fin 2) (q : ConfigPlane) :
    c2PartialDeriv k (c2BoppPosOp θ b ψ) q =
      (if b = k then 1 else 0) * ψ q + (q.ofLp b : ℂ) * c2PartialDeriv k ψ q +
        (Complex.I / 2) * ∑ l : Fin 2, (θ b l : ℂ) * c2PartialDeriv k (c2PartialDeriv l ψ) q := by
  let projC := Complex.ofRealCLM.comp (EuclideanSpace.proj b : ConfigPlane →L[ℝ] ℝ)
  have hdc : HasFDerivAt (fun y : ConfigPlane ↦ (y.ofLp b : ℂ)) projC q :=
    Complex.ofRealCLM.hasFDerivAt.comp q (EuclideanSpace.proj b : ConfigPlane →L[ℝ] ℝ).hasFDerivAt
  have hmul : HasFDerivAt (fun y : ConfigPlane ↦ (y.ofLp b : ℂ) * ψ y)
      ((q.ofLp b : ℂ) • fderiv ℝ ψ q + (ψ q) • projC) q := by
    convert hdc.mul (hψ.differentiable (by norm_num) q).hasFDerivAt using 1
  have hsum_d : Differentiable ℝ (fun y ↦ ∑ l : Fin 2, (θ b l : ℂ) * c2PartialDeriv l ψ y) :=
    Differentiable.fun_sum fun l _ ↦ (diff_c2PartialDeriv hψ l).const_mul _
  have hadd : fderiv ℝ (c2BoppPosOp θ b ψ) q = ((q.ofLp b : ℂ) • fderiv ℝ ψ q + (ψ q) • projC) +
      fderiv ℝ (fun y ↦ (Complex.I / 2) * ∑ l : Fin 2, (θ b l : ℂ) * c2PartialDeriv l ψ y) q :=
    (hmul.add ((hsum_d.const_mul (Complex.I / 2)) q).hasFDerivAt).fderiv
  change fderiv ℝ (c2BoppPosOp θ b ψ) q (stdBasisVec k) = _; rw [hadd, add_apply]
  have hcoord : ((q.ofLp b : ℂ) • fderiv ℝ ψ q + (ψ q) • projC) (stdBasisVec k) =
      (if b = k then 1 else 0) * ψ q + (q.ofLp b : ℂ) * c2PartialDeriv k ψ q := by
    simp only [projC, add_apply, smul_apply, comp_apply, EuclideanSpace.proj, PiLp.proj_apply,
      stdBasisVec_apply, Complex.ofRealCLM_apply, smul_eq_mul, c2PartialDeriv]
    by_cases hbk : b = k <;> simp [hbk, add_comm]
  rw [hcoord]; congr 1
  change c2PartialDeriv k (fun y ↦ (Complex.I / 2) * ∑ l, (θ b l : ℂ) * c2PartialDeriv l ψ y) q = _
  rw [c2PartialDeriv_const_mul hsum_d]; congr 1
  change fderiv ℝ (fun y ↦ ∑ l : Fin 2, (θ b l : ℂ) * c2PartialDeriv l ψ y) q (stdBasisVec k) = _
  rw [fderiv_fun_sum fun l _ ↦ ((diff_c2PartialDeriv hψ l).const_mul _ q), sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ c2PartialDeriv_const_mul (diff_c2PartialDeriv hψ l) _ k q
/-- Pointwise NCQM position-position commutator (Eq. (20)) on any `C²` function. -/
theorem c2BoppPosOp_commutator_apply {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    {ψ : ConfigPlane → ℂ} (hψ : ContDiff ℝ 2 ψ) (i j : Fin 2) (q : ConfigPlane) :
    c2BoppPosOp θ i (c2BoppPosOp θ j ψ) q - c2BoppPosOp θ j (c2BoppPosOp θ i ψ) q =
      Complex.I * (θ i j : ℂ) * ψ q := by
  have ⟨h00, h11, h10⟩ := skew_entries hθ
  simp only [c2BoppPosOp, c2PartialDeriv_bopp hψ, Fin.sum_univ_two, c2PartialDeriv_comm hψ 0 1 q]
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h10] <;> ring
/-- Pointwise momentum commutator (Eq. (20)) on any `C²` function. -/
theorem c2MomentumOp_commutator_apply (ħ : ℝ) {ψ : ConfigPlane → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (i j : Fin 2) (q : ConfigPlane) :
    c2MomentumOp ħ i (c2MomentumOp ħ j ψ) q - c2MomentumOp ħ j (c2MomentumOp ħ i ψ) q = 0 := by
  have hcm : ∀ a b, c2PartialDeriv a (c2MomentumOp ħ b ψ) q =
      -Complex.I * (ħ : ℂ) * c2PartialDeriv a (c2PartialDeriv b ψ) q := fun a b ↦
    c2PartialDeriv_const_mul (diff_c2PartialDeriv hψ b) _ a q
  dsimp only [c2MomentumOp]; rw [hcm i j, hcm j i, c2PartialDeriv_comm hψ i j]; ring
/-- Pointwise mixed NCQM commutator (Eq. (20)) on any `C²` function. -/
theorem c2BoppPosOp_c2MomentumOp_commutator_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (ħ : ℝ)
    {ψ : ConfigPlane → ℂ} (hψ : ContDiff ℝ 2 ψ) (i j : Fin 2) (q : ConfigPlane) :
    c2BoppPosOp θ i (c2MomentumOp ħ j ψ) q - c2MomentumOp ħ j (c2BoppPosOp θ i ψ) q =
      (if i = j then Complex.I * (ħ : ℂ) else 0) * ψ q := by
  have hlhs : ∀ l, c2PartialDeriv l (c2MomentumOp ħ j ψ) q =
      -Complex.I * (ħ : ℂ) * c2PartialDeriv l (c2PartialDeriv j ψ) q := fun l ↦
    c2PartialDeriv_const_mul (diff_c2PartialDeriv hψ j) _ l q
  dsimp only [c2BoppPosOp]
  change _ - (-Complex.I * (ħ : ℂ) * c2PartialDeriv j (c2BoppPosOp θ i ψ) q) = _
  rw [c2PartialDeriv_bopp hψ]; simp only [c2MomentumOp, Fin.sum_univ_two, hlhs]
  fin_cases i <;> fin_cases j <;> simp [c2PartialDeriv_comm hψ 0 1 q] <;> ring
/-- Dense Schwartz core `𝓢(ℝ², ℂ)` in `WaveSpace`. -/
abbrev SchwartzCore : Type := 𝓢(ConfigPlane, ℂ)
private def coordComplex (i : Fin 2) : ConfigPlane → ℂ := fun q ↦ (q.ofLp i : ℂ)
/-- Commuting coordinate multiplication operator `q^i` on `SchwartzCore`. -/
noncomputable def commutingPosOp (i : Fin 2) : SchwartzCore →L[ℂ] SchwartzCore :=
  SchwartzMap.smulLeftCLM ℂ (coordComplex i)
@[simp] theorem commutingPosOp_apply (i : Fin 2) (ψ : SchwartzCore) (q : ConfigPlane) :
    commutingPosOp i ψ q = (q.ofLp i : ℂ) * ψ q := by
  have htg : (coordComplex i).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (EuclideanSpace.proj i).hasTemperateGrowth
  rw [commutingPosOp, SchwartzMap.smulLeftCLM_apply htg]; rfl
/-- Partial derivative operator `∂_{q^i}` on `SchwartzCore`. -/
noncomputable def partialDerivOp (i : Fin 2) : SchwartzCore →L[ℂ] SchwartzCore :=
  LineDeriv.lineDerivOpCLM ℂ SchwartzCore (stdBasisVec i)
@[simp] theorem partialDerivOp_apply (i : Fin 2) (ψ : SchwartzCore) (q : ConfigPlane) :
    partialDerivOp i ψ q = ∂_{stdBasisVec i} ψ q := by rfl
private lemma partialDerivOp_eq_c2 (i : Fin 2) (ψ : SchwartzCore) :
    (partialDerivOp i ψ : ConfigPlane → ℂ) = c2PartialDeriv i ψ :=
  funext fun q ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv (stdBasisVec i) ψ q
/-- Momentum operator `p̂_i = -i ħ ∂_{q^i}` on `SchwartzCore` (repaired Eq. (24)). -/
noncomputable def momentumOp (ħ : ℝ) (i : Fin 2) : SchwartzCore →L[ℂ] SchwartzCore :=
  (-Complex.I * (ħ : ℂ)) • partialDerivOp i
@[simp] theorem momentumOp_apply (ħ : ℝ) (i : Fin 2) (ψ : SchwartzCore) (q : ConfigPlane) :
    momentumOp ħ i ψ q = -Complex.I * (ħ : ℂ) * ∂_{stdBasisVec i} ψ q := by
  simp [momentumOp, mul_assoc]
private lemma momentumOp_eq_c2 (ħ : ℝ) (i : Fin 2) (ψ : SchwartzCore) :
    (momentumOp ħ i ψ : ConfigPlane → ℂ) = c2MomentumOp ħ i ψ := by
  ext q; simp [c2MomentumOp, ← partialDerivOp_eq_c2]
/-- Sign-repaired Bopp position operator `q̂'^i = q^i + (i/2) ∑_j θ_{ij} ∂_{q^j}` (Eq. (23)). -/
noncomputable def quantumBoppPosOp (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    SchwartzCore →L[ℂ] SchwartzCore :=
  commutingPosOp i + (Complex.I / 2) • ∑ j : Fin 2, (θ i j : ℂ) • partialDerivOp j
private lemma quantumBoppPosOp_eq_c2 (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (ψ : SchwartzCore) : (quantumBoppPosOp θ i ψ : ConfigPlane → ℂ) = c2BoppPosOp θ i ψ := by
  ext q; simp [quantumBoppPosOp, c2BoppPosOp, Fin.sum_univ_two, ← partialDerivOp_eq_c2, mul_add]
/-- Literal Eq. (23) position operator `q^i - (i/2) ∑_j θ_{ij} ∂_{q^j}` on `SchwartzCore`. -/
noncomputable def paperPosOpEq23 (θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    SchwartzCore →L[ℂ] SchwartzCore :=
  commutingPosOp i - (Complex.I / 2) • ∑ j : Fin 2, (θ i j : ℂ) • partialDerivOp j
/-- Literal Eq. (24) momentum operator `-i ħ ∂_{q^j}` with free index `j`. -/
noncomputable def paperMomentumOpEq24 (ħ : ℝ) (j : Fin 2) : SchwartzCore →L[ℂ] SchwartzCore :=
  (-Complex.I * (ħ : ℂ)) • partialDerivOp j
/-- Relation between `quantumBoppPosOp` and the Bopp shift Eq. (11) via `momentumOp`. -/
theorem quantumBoppPosOp_eq_boppShift_momentumOp (θ : Matrix (Fin 2) (Fin 2) ℝ) {ħ : ℝ}
    (hħ : ħ ≠ 0) (i : Fin 2) : quantumBoppPosOp θ i =
      commutingPosOp i - (1 / (2 * (ħ : ℂ))) • ∑ j : Fin 2, (θ i j : ℂ) • momentumOp ħ j := by
  ext1 ψ; ext q
  simp only [quantumBoppPosOp, momentumOp, sub_apply, add_apply, smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  field_simp [Complex.ofReal_ne_zero.mpr hħ]; ring
private lemma clm_lie_apply (A B : SchwartzCore →L[ℂ] SchwartzCore) (ψ : SchwartzCore)
    (q : ConfigPlane) : (⁅A, B⁆ ψ) q = A (B ψ) q - B (A ψ) q := by rw [Ring.lie_def]; rfl
/-- Conventional CCR (Eq. (1), line 58): `[q^i, q^j] = 0` on `SchwartzCore`. -/
theorem commutator_commutingPosOp (i j : Fin 2) : ⁅commutingPosOp i, commutingPosOp j⁆ = 0 := by
  ext1 ψ; ext q; rw [clm_lie_apply]; simp only [commutingPosOp_apply, zero_apply]; ring
/-- Conventional & NCQM CCR (Eqs. (1), (20)): `[p̂_i, p̂_j] = 0` on `SchwartzCore`. -/
theorem commutator_momentumOp (ħ : ℝ) (i j : Fin 2) : ⁅momentumOp ħ i, momentumOp ħ j⁆ = 0 := by
  ext1 ψ; ext q; rw [clm_lie_apply, momentumOp_eq_c2, momentumOp_eq_c2, momentumOp_eq_c2,
    momentumOp_eq_c2]; exact c2MomentumOp_commutator_apply ħ (ψ.smooth 2) i j q
/-- NCQM CCR (Eq. (20), line 178): `[q̂'^i, q̂'^j] = i θ^{ij}` on `SchwartzCore`. -/
theorem commutator_quantumBoppPosOp {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (i j : Fin 2) :
    ⁅quantumBoppPosOp θ i, quantumBoppPosOp θ j⁆ =
      (Complex.I * (θ i j : ℂ)) • ContinuousLinearMap.id ℂ SchwartzCore := by
  ext1 ψ; ext q; rw [clm_lie_apply, quantumBoppPosOp_eq_c2, quantumBoppPosOp_eq_c2,
    quantumBoppPosOp_eq_c2, quantumBoppPosOp_eq_c2]
  simpa using c2BoppPosOp_commutator_apply hθ (ψ.smooth 2) i j q
/-- NCQM CCR (Eq. (20), line 178): `[q̂'^i, p̂'_j] = i ħ δ^i_j` on `SchwartzCore`. -/
theorem commutator_quantumBoppPosOp_momentumOp (θ : Matrix (Fin 2) (Fin 2) ℝ) (ħ : ℝ)
    (i j : Fin 2) : ⁅quantumBoppPosOp θ i, momentumOp ħ j⁆ =
      (if i = j then Complex.I * (ħ : ℂ) else 0) • ContinuousLinearMap.id ℂ SchwartzCore := by
  ext1 ψ; ext q; rw [clm_lie_apply, momentumOp_eq_c2, quantumBoppPosOp_eq_c2,
    quantumBoppPosOp_eq_c2, momentumOp_eq_c2]
  rw [c2BoppPosOp_c2MomentumOp_commutator_apply θ ħ (ψ.smooth 2) i j q]
  by_cases hij : i = j <;> simp [hij]
/-- Conventional CCR (Eq. (1), line 58): `[q^i, p̂_j] = i ħ δ^i_j` on `SchwartzCore`. -/
theorem commutator_commutingPosOp_momentumOp (ħ : ℝ) (i j : Fin 2) :
    ⁅commutingPosOp i, momentumOp ħ j⁆ =
      (if i = j then Complex.I * (ħ : ℂ) else 0) • ContinuousLinearMap.id ℂ SchwartzCore := by
  have hz : commutingPosOp i = quantumBoppPosOp 0 i := by ext1 ψ; ext q; simp [quantumBoppPosOp]
  rw [hz, commutator_quantumBoppPosOp_momentumOp]
/-- Quantization map `P̂` (line 176): `(A, B, C, D) ↦ ∑ A^i p̂_i + ∑ B_i q̂'^i + (C ħ + D ϑ) I`. -/
noncomputable def quantizeObservable (θ : Matrix (Fin 2) (Fin 2) ℝ) (ħ ϑ : ℝ) :
    DeformedHeisenbergLieAlgebra θ →ₗ[ℝ] (SchwartzCore →L[ℂ] SchwartzCore) where
  toFun X := ∑ i : Fin 2, (X.a.ofLp i : ℂ) • momentumOp ħ i +
    ∑ i : Fin 2, (X.b.ofLp i : ℂ) • quantumBoppPosOp θ i +
    ((X.c * ħ + X.d * ϑ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ SchwartzCore
  map_add' X Y := by
    ext1 ψ; ext q
    simp only [DeformedHeisenbergLieAlgebra.add_a, DeformedHeisenbergLieAlgebra.add_b,
      DeformedHeisenbergLieAlgebra.add_c, DeformedHeisenbergLieAlgebra.add_d, PiLp.add_apply,
      add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_two, Complex.ofReal_add, add_mul]; ring
  map_smul' r X := by
    ext1 ψ; ext q
    simp only [DeformedHeisenbergLieAlgebra.smul_a, DeformedHeisenbergLieAlgebra.smul_b,
      DeformedHeisenbergLieAlgebra.smul_c, DeformedHeisenbergLieAlgebra.smul_d, PiLp.smul_apply,
      smul_apply, add_apply, smul_eq_mul, RingHom.id_apply, Fin.sum_univ_two,
      Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]; ring
private lemma lie_add_clm (A B C : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel
private lemma add_lie_clm (A B C : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel
private lemma smul_lie_clm (c : ℂ) (A B : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅c • A, B⁆ = c • ⁅A, B⁆ := by simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma lie_smul_clm (c : ℂ) (A B : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private lemma neg_lie_clm (A B : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅A, B⁆ = -⁅B, A⁆ := by simp only [Ring.lie_def, neg_sub]
private lemma lie_smul_id_right (r : ℂ) (T : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅T, r • ContinuousLinearMap.id ℂ SchwartzCore⁆ = 0 := by
  rw [Ring.lie_def]; ext1 ψ; change T (r • ψ) - r • T ψ = 0; simp [map_smul]
private lemma lie_smul_id_left (r : ℂ) (T : SchwartzCore →L[ℂ] SchwartzCore) :
    ⁅r • ContinuousLinearMap.id ℂ SchwartzCore, T⁆ = 0 := by
  rw [neg_lie_clm, lie_smul_id_right, neg_zero]
/-- Dirac correspondence (Eqs. (17), (20)): `[P̂(X), P̂(Y)] = i P̂([X, Y])` (`ϑ = 1`). -/
theorem quantizeObservable_bracket {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (ħ : ℝ)
    (X Y : DeformedHeisenbergLieAlgebra θ) :
    ⁅quantizeObservable θ ħ 1 X, quantizeObservable θ ħ 1 Y⁆ =
      Complex.I • quantizeObservable θ ħ 1 ⁅X, Y⁆ := by
  let PX := ∑ i : Fin 2, (X.a.ofLp i : ℂ) • momentumOp ħ i
  let QX := ∑ i : Fin 2, (X.b.ofLp i : ℂ) • quantumBoppPosOp θ i
  let PY := ∑ i : Fin 2, (Y.a.ofLp i : ℂ) • momentumOp ħ i
  let QY := ∑ i : Fin 2, (Y.b.ofLp i : ℂ) • quantumBoppPosOp θ i
  have hPP : ⁅PX, PY⁆ = 0 := by
    simp only [PX, PY, Fin.sum_univ_two, lie_add_clm, add_lie_clm, smul_lie_clm, lie_smul_clm,
      commutator_momentumOp, smul_zero, add_zero]
  have hQP : ∀ u v : ConfigPlane, ⁅∑ i, (u.ofLp i : ℂ) • quantumBoppPosOp θ i,
        ∑ j, (v.ofLp j : ℂ) • momentumOp ħ j⁆ =
        (Complex.I * ((ħ * ⟪u, v⟫_ℝ : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ SchwartzCore :=
    fun u v ↦ by
      simp only [Fin.sum_univ_two, lie_add_clm, add_lie_clm, smul_lie_clm, lie_smul_clm,
        commutator_quantumBoppPosOp_momentumOp, Fin.isValue, zero_ne_one, ↓reduceIte,
        one_ne_zero, zero_smul, smul_zero, add_zero, zero_add, smul_smul, inner_configPlane_eq]
      rw [← add_smul]; congr 1; push_cast; ring
  have hQQ : ⁅QX, QY⁆ = (Complex.I * ((skewThetaPairing θ X.b Y.b : ℝ) : ℂ)) •
      ContinuousLinearMap.id ℂ SchwartzCore := by
    have h0 := skew_entries hθ
    simp only [QX, QY, Fin.sum_univ_two, lie_add_clm, add_lie_clm, smul_lie_clm, lie_smul_clm,
      commutator_quantumBoppPosOp hθ, h0.1, h0.2.1, Complex.ofReal_zero, mul_zero,
      zero_smul, smul_zero, zero_add, add_zero, smul_smul, ← add_smul]
    congr 1; rw [skewThetaPairing_eq_inner hθ, inner_thetaShift_eq_sum]
    simp only [Fin.sum_univ_two, h0.1, h0.2.1, h0.2.2]; push_cast; ring
  change ⁅PX + QX + ((X.c * ħ + X.d * 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ SchwartzCore,
    PY + QY + ((Y.c * ħ + Y.d * 1 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ SchwartzCore⁆ = _
  rw [add_lie_clm, lie_smul_id_right, add_zero, lie_add_clm, lie_smul_id_left, add_zero,
    lie_add_clm, add_lie_clm, add_lie_clm, hPP, zero_add, neg_lie_clm PX QY, hQP X.b Y.a,
    hQP Y.b X.a, hQQ, ← neg_smul]
  simp only [quantizeObservable, LinearMap.coe_mk, AddHom.coe_mk,
    DeformedHeisenbergLieAlgebra.bracket_a, DeformedHeisenbergLieAlgebra.bracket_b,
    DeformedHeisenbergLieAlgebra.bracket_c, DeformedHeisenbergLieAlgebra.bracket_d,
    PiLp.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add, mul_one]
  rw [← add_smul, ← add_smul, smul_smul]; congr 1; push_cast; ring
/-- Skew-adjoint Lie-representation map `X ↦ -i P̂(X)` into `End(SchwartzCore)`. -/
noncomputable def skewQuantizeMap (θ : Matrix (Fin 2) (Fin 2) ℝ) (ħ : ℝ) :
    DeformedHeisenbergLieAlgebra θ →ₗ[ℝ] (SchwartzCore →L[ℂ] SchwartzCore) where
  toFun X := (-Complex.I) • quantizeObservable θ ħ 1 X
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' r X := by
    rw [map_smul, RingHom.id_apply]; exact smul_comm (-Complex.I) (r : ℂ) _
/-- `skewQuantizeMap` preserves the Lie bracket: `[ρ(X), ρ(Y)] = ρ([X, Y])`. -/
theorem skewQuantizeMap_bracket {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (ħ : ℝ)
    (X Y : DeformedHeisenbergLieAlgebra θ) :
    ⁅skewQuantizeMap θ ħ X, skewQuantizeMap θ ħ Y⁆ = skewQuantizeMap θ ħ ⁅X, Y⁆ := by
  change ⁅(-Complex.I) • quantizeObservable θ ħ 1 X, (-Complex.I) • quantizeObservable θ ħ 1 Y⁆ = _
  rw [smul_lie_clm, lie_smul_clm, quantizeObservable_bracket hθ ħ X Y, smul_smul, smul_smul]
  congr 1; ring_nf; simp
private lemma hasDerivAt_shift_schwartz (v : ConfigPlane) (ψ : SchwartzCore) (q : ConfigPlane) :
    HasDerivAt (fun t : ℝ ↦ (ψ : ConfigPlane → ℂ) (q - t • v))
      (fderiv ℝ (ψ : ConfigPlane → ℂ) q (-v)) 0 := by
  have ht : HasDerivAt (fun t : ℝ ↦ t * 1) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const 1
  have hpath : HasDerivAt (fun t : ℝ ↦ q - t • v) (-v) 0 := by
    convert (ht.smul_const v).const_sub q using 2 <;> simp
  have hdψ : HasFDerivAt (ψ : ConfigPlane → ℂ) (fderiv ℝ (ψ : ConfigPlane → ℂ) q)
      (q - (0 : ℝ) • v) := by simpa using ψ.hasFDerivAt q
  exact hdψ.comp_hasDerivAt 0 hpath
private lemma fderiv_schwartz_eq (v : ConfigPlane) (ψ : SchwartzCore) (q : ConfigPlane) :
    fderiv ℝ (ψ : ConfigPlane → ℂ) q (-v) =
      -((v.ofLp 0 : ℂ) * ∂_{stdBasisVec 0} ψ q + (v.ofLp 1 : ℂ) * ∂_{stdBasisVec 1} ψ q) := by
  conv_lhs => rw [show v = v.ofLp 0 • stdBasisVec 0 + v.ofLp 1 • stdBasisVec 1 by
    ext i; fin_cases i <;> simp]
  simp only [map_neg, map_add, map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
    Complex.real_smul]
/-- Stone-generator derivative at `t = 0` linking `U(t ħ A)` (Eq. (21)) to `momentumOp`. -/
theorem hasDerivAt_positionShift_schwartz (ħ : ℝ) (A : ConfigPlane) (ψ : SchwartzCore)
    (q : ConfigPlane) : HasDerivAt (fun t : ℝ ↦ (ψ : ConfigPlane → ℂ) (q - (t * ħ) • A))
      (-Complex.I * ∑ i : Fin 2, (A.ofLp i : ℂ) * momentumOp ħ i ψ q) 0 := by
  convert hasDerivAt_shift_schwartz (ħ • A) ψ q using 2; · rw [mul_smul]
  rw [fderiv_schwartz_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, momentumOp_apply, Fin.sum_univ_two, Complex.ofReal_mul]
  ring_nf; simp [Complex.I_sq]; ring
private lemma hasDerivAt_boppShift_aux {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (s : ℝ) (B : ConfigPlane) (ψ : SchwartzCore) (q : ConfigPlane) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I * ((t * ⟪B, q⟫_ℝ : ℝ) : ℂ)) *
        ψ (q - (t / 2 : ℝ) • thetaShift θ B))
      ((s : ℂ) * Complex.I * (⟪B, q⟫_ℝ : ℂ) * ψ q +
        ((1 / 2 : ℂ) * ((B.ofLp 0 : ℂ) * (θ 0 1 : ℂ) * ∂_{stdBasisVec 1} ψ q -
          (B.ofLp 1 : ℂ) * (θ 0 1 : ℂ) * ∂_{stdBasisVec 0} ψ q))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * ⟪B, q⟫_ℝ) ⟪B, q⟫_ℝ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I * ((t * ⟪B, q⟫_ℝ : ℝ) : ℂ)))
      ((s : ℂ) * Complex.I * (⟪B, q⟫_ℝ : ℂ)) 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1).const_mul _).cexp
  have hshift : HasDerivAt (fun t : ℝ ↦ (ψ : ConfigPlane → ℂ) (q - (t / 2 : ℝ) • thetaShift θ B))
      (fderiv ℝ (ψ : ConfigPlane → ℂ) q (-((1 / 2 : ℝ) • thetaShift θ B))) 0 := by
    convert hasDerivAt_shift_schwartz ((1 / 2 : ℝ) • thetaShift θ B) ψ q using 2
    rw [div_eq_mul_one_div, mul_smul]
  have ⟨h00, h11, h10⟩ := skew_entries hθ
  have hprod : HasDerivAt (fun t ↦
        Complex.exp ((s : ℂ) * Complex.I * ((t * ⟪B, q⟫_ℝ : ℝ) : ℂ)) *
          ψ (q - (t / 2 : ℝ) • thetaShift θ B))
      ((s : ℂ) * Complex.I * (⟪B, q⟫_ℝ : ℂ) * ψ q +
        fderiv ℝ (ψ : ConfigPlane → ℂ) q (-((1 / 2 : ℝ) • thetaShift θ B))) 0 := by
    convert hexp.mul hshift using 1; simp
  convert hprod using 1; rw [fderiv_schwartz_eq]
  simp only [PiLp.smul_apply, thetaShift_apply, Fin.sum_univ_two, h00, h11, h10, smul_eq_mul]
  push_cast; ring
/-- Stone-generator derivative at `t = 0` linking `V(t B)` (Eq. (22)) to `paperPosOpEq23`. -/
theorem hasDerivAt_boppModulation_schwartz {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (B : ConfigPlane) (ψ : SchwartzCore) (q : ConfigPlane) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t * ⟪B, q⟫_ℝ : ℝ) : ℂ)) *
        ψ (q - (t / 2 : ℝ) • thetaShift θ B))
      (Complex.I * ∑ i : Fin 2, (B.ofLp i : ℂ) * paperPosOpEq23 θ i ψ q) 0 := by
  have ⟨h00, h11, h10⟩ := skew_entries hθ
  convert hasDerivAt_boppShift_aux hθ 1 B ψ q using 2; · simp
  rw [inner_configPlane_eq]
  simp only [paperPosOpEq23, sub_apply, add_apply, smul_apply, commutingPosOp_apply,
    partialDerivOp_apply, smul_eq_mul, Fin.sum_univ_two, h00, h11, h10]
  push_cast; ring_nf; simp [Complex.I_sq]; ring
/-- Stone-generator derivative at `t = 0` for `e^{-i t ⟪B, q⟫} ψ(q - (t/2) θ B)`. -/
theorem hasDerivAt_signedBoppModulation_schwartz {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (B : ConfigPlane) (ψ : SchwartzCore) (q : ConfigPlane) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t * ⟪B, q⟫_ℝ : ℝ) : ℂ)) *
        ψ (q - (t / 2 : ℝ) • thetaShift θ B))
      (-Complex.I * ∑ i : Fin 2, (B.ofLp i : ℂ) * quantumBoppPosOp θ i ψ q) 0 := by
  have ⟨h00, h11, h10⟩ := skew_entries hθ
  convert hasDerivAt_boppShift_aux hθ (-1) B ψ q using 2; · simp
  rw [inner_configPlane_eq]
  simp only [quantumBoppPosOp, add_apply, smul_apply, commutingPosOp_apply,
    partialDerivOp_apply, smul_eq_mul, Fin.sum_univ_two, h00, h11, h10]
  push_cast; ring_nf; simp [Complex.I_sq]; ring
/-- Concrete unit Gaussian `exp(-‖q‖²)` in `SchwartzCore`. -/
noncomputable def gaussianSchwartz : SchwartzCore :=
  SchwartzMap.gaussian (V := ConfigPlane) (b := (1 : ℂ)) (by norm_num)
@[simp] theorem gaussianSchwartz_apply (q : ConfigPlane) :
    gaussianSchwartz q = Complex.exp (-(‖q‖ : ℂ) ^ 2) := by
  simp [gaussianSchwartz, SchwartzMap.gaussian_apply]
/-- Value of `gaussianSchwartz` at the origin. -/
theorem gaussianSchwartz_zero : gaussianSchwartz 0 = 1 := by simp
/-- Commutator of literal Eq. (23) position operators has reversed sign `-i θ^{ij}`. -/
theorem commutator_paperPosOpEq23 {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) (i j : Fin 2) :
    ⁅paperPosOpEq23 θ i, paperPosOpEq23 θ j⁆ =
      (-Complex.I * (θ i j : ℂ)) • ContinuousLinearMap.id ℂ SchwartzCore := by
  have hrev : ∀ k, paperPosOpEq23 θ k = quantumBoppPosOp (-θ) k := fun k ↦ by
    ext1 ψ; ext q
    simp [paperPosOpEq23, quantumBoppPosOp, sub_eq_add_neg, smul_neg, Finset.sum_neg_distrib]
  rw [hrev i, hrev j, commutator_quantumBoppPosOp (by simp [Matrix.transpose_neg, hθ]) i j]
  simp [mul_neg, neg_mul]
/-- Discrepancy E4 counterexample (Eq. (23)): literal Eq. (23) gives `-i ≠ +i` at `0`. -/
theorem discrepancy_E4_eq23_sign :
    ⁅paperPosOpEq23 (skewMatrix2D 1) 0, paperPosOpEq23 (skewMatrix2D 1) 1⁆ gaussianSchwartz 0 ≠
      (Complex.I * (skewMatrix2D 1 0 1 : ℂ)) * gaussianSchwartz 0 := by
  rw [commutator_paperPosOpEq23 (transpose_skewMatrix2D 1) 0 1]
  simp only [smul_apply, ContinuousLinearMap.id_apply, skewMatrix2D_zero_one, Complex.ofReal_one,
    mul_one, gaussianSchwartz_zero, smul_eq_mul]
  intro h; have him := congrArg Complex.im h; norm_num at him
/-- Commutator of `quantumBoppPosOp` with literal Eq. (24) (free index `j`). -/
theorem commutator_quantumBoppPosOp_paperMomentumOpEq24 (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (ħ : ℝ) (i j : Fin 2) : ⁅quantumBoppPosOp θ i, paperMomentumOpEq24 ħ j⁆ =
      (if i = j then Complex.I * (ħ : ℂ) else 0) • ContinuousLinearMap.id ℂ SchwartzCore :=
  commutator_quantumBoppPosOp_momentumOp θ ħ i j
/-- Discrepancy E4 counterexample (Eq. (24)): `i = 0, j = 1` gives `0 ≠ i` at `0`. -/
theorem discrepancy_E4_eq24_index :
    ⁅quantumBoppPosOp (skewMatrix2D 1) 0, paperMomentumOpEq24 1 1⁆ gaussianSchwartz 0 ≠
      (Complex.I * (1 : ℂ)) * gaussianSchwartz 0 := by
  rw [commutator_quantumBoppPosOp_paperMomentumOpEq24]
  simp only [Fin.reduceEq, ↓reduceIte, smul_apply, ContinuousLinearMap.id_apply,
    gaussianSchwartz_zero, smul_eq_mul, mul_one]; exact Complex.I_ne_zero.symm
end Papers.arxiv_1802_02330
