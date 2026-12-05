module

public import PaperLib.Analysis.Fourier.BernsteinHolder
public import PaperLib.NumberTheory.ModularForms.EpsteinZeta
public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_1810_00382.Basic
public import Papers.arxiv_1810_00382.PerronPointCount

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v1 (2018-09-30), https://arxiv.org/abs/1810.00382v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Eisenstein Series Expansion, Circle Continuation, and Rotational Symmetries

This module formalizes Section 3 ("Formula as a sum over Eisenstein Series") and the first half
of Section 4 ("Some Observations and First Calculations", through quarter-turn rotational
symmetries) of Michael Montoro's *The Hlawka Zeta Function as a Respectable Object*
(`arXiv:1810.00382v1`), using only standard Lean axioms.

## Main declarations

- `gammaInftyGL`, `realAnalyticCharGLQuot`, `realAnalyticChar_SL_polar`:
  $\Gamma^\infty_+ \backslash \mathrm{GL}(2,\mathbb{R})^+$ descent to $\mathbb{C}^\times$,
  polar formula, and smoothness.
- `realAnalyticEisensteinOne_one_eq_coprime_tsum`,
  `sharpRealAnalyticEisensteinOne_one_eq_lattice_tsum`: coprime and nonzero lattice sums at $I$.
- `radialPower`, `hlawkaZeta_eq_eisenstein_preliminary`: radial power $r(\theta)^s$ and
  preliminary Eisenstein series expansion for $\alpha$-Hölder profiles ($\alpha > 1/2$).
- `cosineSeriesCoeff`, `hlawkaZeta_eq_eisenstein_even`, `cosineCoeff_erratum_factor_two`:
  even-profile cosine formula and factor-of-$2$ normalization check.
- `scaleRadius`, `hlawkaZeta_scaleRadius`, `tSummatoryHalf_scaleRadius`: scaling laws $R = c r$.
- `constRadius`, `classicalEisenstein`, `circleHlawkaZetaCont`,
  `circleHlawkaZetaCont_functional_equation`: circle zeta formula, continuation, residue $\pi c^2$,
  and functional equation.
- `hlawkaZeta_eq_eisenstein_simplified`, `hlawkaZeta_eq_eisenstein_simplified_even`,
  `simplified_even_erratum_zero_index`: simplified four-fold formulas and zero-index check for
  Corollary 23, Eq. (6).
- `rotateRadius`, `fourierCoeff_translate`, `hlawkaZeta_rotateRadius_eq_eisenstein`,
  `hlawkaZeta_rotateRadius_quarterTurn`: angular shifts and quarter-turn invariance of $Z_r(s)$.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 3 (lines 290–432):
  - Lemma 12 (lines 292–360): `realAnalyticChar_of_iwasawa`, `gammaInftyGL`,
    `realAnalyticCharGLQuot`, `existsUnique_lift_gammaInftyGLCosets`,
    `realAnalyticChar_SL_polar`, `smooth_realAnalyticCharQuot_SL`.
  - Def 13 & lattice series (lines 362–374): `realAnalyticEisenstein_SL_eq_one_slice`,
    `realAnalyticEisensteinOne_one_eq_coprime_tsum`,
    `sharpRealAnalyticEisensteinOne_one_eq_lattice_tsum`.
  - Def 14, Lemma 15, Thm 16, Cor 17 (lines 375–431): `radialPower`, `exists_holder_radialPower`,
    `hlawkaZeta_eq_eisenstein_preliminary`, `cosineSeriesCoeff`, `hlawkaZeta_eq_eisenstein_even`.
- `HlawkaZetaFunction.tex`, Section 4 first half (lines 434–590):
  - Lemma 18, Prop 19 (lines 439–481): `scaleRadius`, `hlawkaZeta_scaleRadius`,
    `tSummatoryHalf_scaleRadius`, `constRadius`, `classicalEisenstein`, `circleHlawkaZetaCont`,
    `hlawkaZeta_constRadius_eq_classicalEisenstein`, `circleHlawkaZetaCont_functional_equation`.
  - Lemma 20, Prop 21 (lines 487–548): `sharpRealAnalyticEisensteinOne_mul_rotation`,
    `sharpRealAnalyticEisensteinOne_eq_zero_of_odd`, `quarterTurnSL`,
    `sharpRealAnalyticEisensteinOne_rotation_pi_div_two`.
  - Cors 22–23, Eq. (6) (lines 552–565): `summable_norm_eisenstein_simplified`,
    `hlawkaZeta_eq_eisenstein_simplified`, `hlawkaZeta_eq_eisenstein_simplified_even`.
  - Lemma 24, Prop 25 (lines 569–589): `rotateRadius`, `fourierCoeff_translate`,
    `hlawkaZeta_rotateRadius_eq_eisenstein`, `hlawkaZeta_rotateRadius_quarterTurn`.

See `README.md` (`## Formalization Notes`) for the cosine normalization (line 419) and Corollary 23
Eq. (6) zero-index notes (`cosineCoeff_erratum_factor_two`, `simplified_even_erratum_zero_index`).
-/

public section

namespace Papers.arxiv_1810_00382

open Filter MeasureTheory Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real NNReal

local instance instFactTwoPiPosEisensteinFormula : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Iwasawa Characters, Quotient Descent, and Polar Lattice Formula -/

section IwasawaAndLemma12

/-- Evaluation of `ModularForm.realAnalyticChar q s₁ s₂` on an Iwasawa-decomposed matrix. -/
theorem realAnalyticChar_of_iwasawa (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺)
    {u x y θ : ℝ} (hu : 0 < u) (hy : 0 < y) (hθ : θ ∈ Set.Ico 0 (2 * Real.pi))
    (hg : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * ModularForm.upperTri x y *
        (Matrix.SpecialLinearGroup.rotation θ : Matrix (Fin 2) (Fin 2) ℝ)) :
    ModularForm.realAnalyticChar q s₁ s₂ g =
      (u : ℂ) ^ (s₁ + s₂) * (y : ℂ) ^ ((s₁ - s₂ + 1) / 2) *
        Complex.exp (q * θ * Complex.I) := by
  obtain ⟨rfl, _, rfl, hrot⟩ := ModularForm.iwasawa_unique g hu hy hθ hg
  rw [ModularForm.realAnalyticChar_def, ← hrot, mul_assoc (q : ℂ), Complex.exp_int_mul]

/-- For every `q : ℤ` and `φ : ℝ`, `fourier q (φ : Real.Angle) = exp (q * φ * I)`. -/
theorem fourier_coe_angle (q : ℤ) (φ : ℝ) :
    fourier (T := 2 * Real.pi) q (φ : Real.Angle) = Complex.exp (q * φ * Complex.I) := by
  change fourier (T := 2 * Real.pi) q (φ : AddCircle (2 * Real.pi)) = _
  rw [fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

private theorem norm_fourier_angle (q : ℤ) (θ : Real.Angle) :
    ‖fourier (T := 2 * Real.pi) q θ‖ = 1 := by
  let x : AddCircle (2 * Real.pi) := θ
  change ‖fourier (T := 2 * Real.pi) q x‖ = 1
  rw [fourier_apply, Circle.norm_coe]

/-- Evaluation of `fourier 1` on `Real.Angle` via `Real.Angle.cos` and `Real.Angle.sin`. -/
theorem fourier_one_angle (θ : Real.Angle) :
    fourier (T := 2 * Real.pi) 1 θ =
      (Real.Angle.cos θ : ℂ) + (Real.Angle.sin θ : ℂ) * Complex.I := by
  conv_lhs => rw [← Real.Angle.coe_toReal θ]
  rw [fourier_coe_angle, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Real.Angle.cos_coe, ← Real.Angle.sin_coe, Real.Angle.coe_toReal]

/-- Integer-power law `fourier q θ = (fourier 1 θ) ^ q` on `Real.Angle`. -/
theorem fourier_zpow_angle (q : ℤ) (θ : Real.Angle) :
    fourier (T := 2 * Real.pi) q θ = (fourier (T := 2 * Real.pi) 1 θ) ^ q := by
  conv_lhs => rw [← Real.Angle.coe_toReal θ]
  conv_rhs => rw [← Real.Angle.coe_toReal θ]
  rw [fourier_coe_angle, fourier_coe_angle, Int.cast_one, one_mul, mul_assoc, Complex.exp_int_mul]

/-- For `p ≠ 0`, `fourier q (polarAngle2 (latticeVec p)) = ((p.1 + I * p.2) / ‖p‖) ^ q`. -/
theorem fourier_polarAngle2_latticeVec {p : ℤ × ℤ} (hp : p ≠ 0) (q : ℤ) :
    fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p)) =
      ((((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) /
        (Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) : ℂ)) ^ q) := by
  have hn : 0 < ‖latticeVec p‖ := norm_pos_iff.mpr fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h)
  have hcos : Real.Angle.cos (polarAngle2 (latticeVec p)) =
      (p.1 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    rw [← norm_latticeVec, eq_div_iff hn.ne', mul_comm, norm_mul_cos_polarAngle2,
      latticeVec_apply_zero]
  have hsin : Real.Angle.sin (polarAngle2 (latticeVec p)) =
      (p.2 : ℝ) / Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
    rw [← norm_latticeVec, eq_div_iff hn.ne', mul_comm, norm_mul_sin_polarAngle2,
      latticeVec_apply_one]
  rw [fourier_zpow_angle, fourier_one_angle, hcos, hsin]; congr 1; push_cast; ring

private theorem latticeRow_ne_zero (γ : SL(2, ℤ)) : (γ 1 0, γ 1 1) ≠ (0 : ℤ × ℤ) := by
  intro h0; have hdet := γ.prop
  have hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := congr_arg Prod.fst h0
  have hd : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := congr_arg Prod.snd h0
  rw [Matrix.det_fin_two, hc, hd] at hdet; norm_num at hdet

/-- On `SL(2, ℤ)`, `iwasawaRotFactor` agrees with `-I * fourier 1 (polarAngle2 (γ 1 0, γ 1 1))`. -/
theorem iwasawaRotFactor_SL_eq_polarAngle2 (γ : SL(2, ℤ)) :
    ModularForm.iwasawaRotFactor (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) =
      -Complex.I * fourier (T := 2 * Real.pi) 1 (polarAngle2 (latticeVec (γ 1 0, γ 1 1))) := by
  have hfourier := fourier_polarAngle2_latticeVec (latticeRow_ne_zero γ) 1
  rw [zpow_one] at hfourier
  rw [ModularForm.iwasawaRotFactor_def, hfourier]
  simp only [Matrix.SpecialLinearGroup.coe_GLPos_coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_matrix_coe, Matrix.map_apply, Int.coe_castRingHom,
    Complex.ofReal_intCast]
  rw [mul_div_assoc']; congr 1; ring_nf; simp only [Complex.I_sq]; ring

private theorem ofReal_cpow_ne_zero {x : ℝ} (hx : 0 < x) (z : ℂ) : (x : ℂ) ^ z ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))

/-- Nonvanishing of `ModularForm.realAnalyticChar q s₁ s₂ g` for every `g : GL(2, ℝ)⁺`. -/
theorem realAnalyticChar_ne_zero (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    ModularForm.realAnalyticChar q s₁ s₂ g ≠ 0 := by
  rw [ModularForm.realAnalyticChar_def]
  exact mul_ne_zero (mul_ne_zero (ofReal_cpow_ne_zero (ModularForm.iwasawaScale_pos g) _)
    (ofReal_cpow_ne_zero (ModularForm.iwasawaY_pos g) _))
    (zpow_ne_zero q (ModularForm.iwasawaRotFactor_ne_zero g))

/-- Nonvanishing of `ModularForm.realAnalyticCharQuot q s₁ s₂ c g`. -/
theorem realAnalyticCharQuot_ne_zero (q : ℤ) (s₁ s₂ : ℂ) (c : ModularForm.gammaInftyCosets)
    (g : GL(2, ℝ)⁺) : ModularForm.realAnalyticCharQuot q s₁ s₂ c g ≠ 0 :=
  Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) c fun _ ↦ by
    rw [ModularForm.realAnalyticCharQuot_mk]; exact realAnalyticChar_ne_zero q s₁ s₂ _

private noncomputable def sl2IntToGLPos : SL(2, ℤ) →* GL(2, ℝ)⁺ :=
  (Matrix.SpecialLinearGroup.toGLPos).comp (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

/-- Image of the positive parabolic subgroup `Γ^∞₊ = ⟨T⟩` inside `GL(2, ℝ)⁺`. -/
noncomputable def gammaInftyGL : Subgroup GL(2, ℝ)⁺ :=
  ModularForm.gammaInftySL.map sl2IntToGLPos

/-- Membership characterization for `gammaInftyGL`. -/
@[simp] theorem mem_gammaInftyGL_iff (u : GL(2, ℝ)⁺) :
    u ∈ gammaInftyGL ↔ ∃ γ : SL(2, ℤ), γ ∈ ModularForm.gammaInftySL ∧
      (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) = u := by rfl

/-- Left quotient space `Γ^∞₊ \ GL(2, ℝ)⁺` of right cosets `Γ^∞₊ g`. -/
abbrev gammaInftyGLCosets : Type := Quotient (MulAction.orbitRel gammaInftyGL GL(2, ℝ)⁺)

/-- Right-coset invariance of `ModularForm.realAnalyticChar` under `gammaInftyGL`. -/
theorem realAnalyticChar_mul_left_gammaInftyGL (q : ℤ) (s₁ s₂ : ℂ) {u : GL(2, ℝ)⁺}
    (hu : u ∈ gammaInftyGL) (g : GL(2, ℝ)⁺) :
    ModularForm.realAnalyticChar q s₁ s₂ (u * g) = ModularForm.realAnalyticChar q s₁ s₂ g := by
  obtain ⟨_, hγ, rfl⟩ := (mem_gammaInftyGL_iff u).mp hu
  exact ModularForm.realAnalyticChar_mul_left_gammaInfty q s₁ s₂ hγ g

/-- Canonical descent `Γ^∞₊ \ GL(2, ℝ)⁺ → ℂˣ` of `ModularForm.realAnalyticChar q s₁ s₂`. -/
noncomputable def realAnalyticCharGLQuot (q : ℤ) (s₁ s₂ : ℂ) (x : gammaInftyGLCosets) : ℂˣ :=
  Quotient.liftOn x (fun g ↦ Units.mk0 _ (realAnalyticChar_ne_zero q s₁ s₂ g))
    fun _ g₂ ⟨⟨u, hu⟩, hmul⟩ ↦ by
      have hmul' : u * g₂ = _ := hmul
      ext; dsimp only [Units.val_mk0]
      rw [← hmul', realAnalyticChar_mul_left_gammaInftyGL q s₁ s₂ hu g₂]

/-- Evaluation of `realAnalyticCharGLQuot` on a coset representative `g : GL(2, ℝ)⁺`. -/
@[simp] theorem coe_realAnalyticCharGLQuot_mk (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    ((realAnalyticCharGLQuot q s₁ s₂
      (Quotient.mk (MulAction.orbitRel gammaInftyGL GL(2, ℝ)⁺) g) : ℂˣ) : ℂ) =
      ModularForm.realAnalyticChar q s₁ s₂ g := by rfl

/-- Existence and uniqueness of the `ℂˣ`-valued descent of `realAnalyticChar q s₁ s₂` to
`Γ^∞₊ \ GL(2, ℝ)⁺`. -/
theorem existsUnique_lift_gammaInftyGLCosets (q : ℤ) (s₁ s₂ : ℂ) :
    ∃! F : gammaInftyGLCosets → ℂˣ, ∀ g : GL(2, ℝ)⁺,
      ((F (Quotient.mk (MulAction.orbitRel gammaInftyGL GL(2, ℝ)⁺) g) : ℂˣ) : ℂ) =
        ModularForm.realAnalyticChar q s₁ s₂ g :=
  ⟨realAnalyticCharGLQuot q s₁ s₂, coe_realAnalyticCharGLQuot_mk q s₁ s₂, fun _ hF ↦
    funext fun x ↦ Quotient.inductionOn (s := MulAction.orbitRel gammaInftyGL GL(2, ℝ)⁺) x
      fun g ↦ Units.ext (by rw [hF g, coe_realAnalyticCharGLQuot_mk])⟩

/-- Explicit polar formula for `ModularForm.realAnalyticChar` on `SL(2, ℤ)`. -/
theorem realAnalyticChar_SL_polar (q : ℤ) (s₁ s₂ : ℂ) (γ : SL(2, ℤ)) :
    ModularForm.realAnalyticChar q s₁ s₂ (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) =
      (-Complex.I) ^ q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec (γ 1 0, γ 1 1))) /
        (((γ 1 0 : ℂ) ^ 2 + (γ 1 1 : ℂ) ^ 2) ^ ((s₁ - s₂ + 1) / 2)) := by
  rw [ModularForm.realAnalyticChar_SL,
    ← fourier_polarAngle2_latticeVec (latticeRow_ne_zero γ) q, Complex.cpow_neg, div_eq_mul_inv]
  ring

private theorem realAnalyticCharQuot_slice_eq_exp (q : ℤ) (w : ℂ) (γ : SL(2, ℤ)) (g : GL(2, ℝ)⁺) :
    (fun s : ℂ ↦ ModularForm.realAnalyticCharQuot q (s + (w - 1) / 2) (-s + (w + 1) / 2)
        (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ) g) =
      let h : GL(2, ℝ)⁺ := (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g
      fun s : ℂ ↦ ((ModularForm.iwasawaScale h : ℂ) ^ w * (ModularForm.iwasawaRotFactor h) ^ q) *
        Complex.exp (Complex.log (ModularForm.iwasawaY h : ℂ) * s) := funext fun s ↦ by
  set h : GL(2, ℝ)⁺ := (↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g
  have hy : (ModularForm.iwasawaY h : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ModularForm.iwasawaY_pos h).ne'
  rw [ModularForm.realAnalyticCharQuot_mk, ModularForm.realAnalyticChar_def,
    show (s + (w - 1) / 2) + (-s + (w + 1) / 2) = w by ring,
    show ((s + (w - 1) / 2) - (-s + (w + 1) / 2) + 1) / 2 = s by ring,
    Complex.cpow_def_of_ne_zero hy]; ring

/-- Holomorphy in `s` of `realAnalyticCharQuot` with `s₁ + s₂ = w` fixed. -/
theorem differentiable_realAnalyticCharQuot_slice (q : ℤ) (w : ℂ)
    (c : ModularForm.gammaInftyCosets) (g : GL(2, ℝ)⁺) :
    Differentiable ℂ fun s : ℂ ↦
      ModularForm.realAnalyticCharQuot q (s + (w - 1) / 2) (-s + (w + 1) / 2) c g :=
  Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) c fun γ ↦ by
    rw [realAnalyticCharQuot_slice_eq_exp]; exact ((differentiable_id.const_mul _).cexp).const_mul _

/-- Real `C^∞` smoothness in `s` of `realAnalyticCharQuot` with `s₁ + s₂ = w` fixed. -/
theorem contDiff_realAnalyticCharQuot_slice (q : ℤ) (w : ℂ)
    (c : ModularForm.gammaInftyCosets) (g : GL(2, ℝ)⁺) :
    ContDiff ℝ (⊤ : ℕ∞) fun s : ℂ ↦
      ModularForm.realAnalyticCharQuot q (s + (w - 1) / 2) (-s + (w + 1) / 2) c g :=
  Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) c fun γ ↦ by
    rw [realAnalyticCharQuot_slice_eq_exp]
    exact contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- Holomorphy and `C^∞` smoothness of `s ↦ realAnalyticCharQuot q (s - 1/2) (-s + 1/2) c 1`. -/
theorem smooth_realAnalyticCharQuot_SL (q : ℤ) (c : ModularForm.gammaInftyCosets) :
    Differentiable ℂ
        (fun s : ℂ ↦ ModularForm.realAnalyticCharQuot q (s - 1 / 2) (-s + 1 / 2) c 1) ∧
      ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℂ ↦ ModularForm.realAnalyticCharQuot q (s - 1 / 2) (-s + 1 / 2) c 1) := by
  have heq : (fun s : ℂ ↦
      ModularForm.realAnalyticCharQuot q (s + (0 - 1) / 2) (-s + (0 + 1) / 2) c 1) =
      fun s : ℂ ↦ ModularForm.realAnalyticCharQuot q (s - 1 / 2) (-s + 1 / 2) c 1 :=
    funext fun _ ↦ by congr 2 <;> ring
  exact ⟨heq ▸ differentiable_realAnalyticCharQuot_slice q 0 c 1,
    heq ▸ contDiff_realAnalyticCharQuot_slice q 0 c 1⟩

end IwasawaAndLemma12

/-! ### 2. Real-Analytic Eisenstein Series at the Identity and Lattice Series -/

section EisensteinSeriesDefs

/-- For `g ∈ SL(2, ℤ)`, `realAnalyticEisenstein q s₁ s₂ ↑g` reduces to
`realAnalyticEisensteinOne q ↑g ((s₁ - s₂ + 1) / 2)`. -/
theorem realAnalyticEisenstein_SL_eq_one_slice (q : ℤ) (s₁ s₂ : ℂ) (g : SL(2, ℤ)) :
    ModularForm.realAnalyticEisenstein q s₁ s₂ (↑(g : SL(2, ℝ)) : GL(2, ℝ)⁺) =
      ModularForm.realAnalyticEisensteinOne q (↑(g : SL(2, ℝ)) : GL(2, ℝ)⁺)
        ((s₁ - s₂ + 1) / 2) := by
  set s : ℂ := (s₁ - s₂ + 1) / 2
  rw [ModularForm.realAnalyticEisensteinOne_def, ModularForm.realAnalyticEisenstein_def,
    ModularForm.realAnalyticEisenstein_def]
  refine tsum_congr fun c ↦
    Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
  rw [ModularForm.realAnalyticCharQuot_mk, ModularForm.realAnalyticCharQuot_mk,
    ModularForm.realAnalyticChar_def, ModularForm.realAnalyticChar_def]
  have hs : ModularForm.iwasawaScale
      ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * (↑(g : SL(2, ℝ)) : GL(2, ℝ)⁺)) = 1 := by
    rw [ModularForm.iwasawaScale_def]; simp [map_mul]
  rw [hs, Complex.ofReal_one, Complex.one_cpow, Complex.one_cpow,
    show ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = (s₁ - s₂ + 1) / 2 by ring]

/-- Relation `(E^♯.f_q)(g, s) = ζ(2s) (E.f_q)(g, s)` for single-variable slices. -/
theorem sharpRealAnalyticEisensteinOne_eq_zeta_mul (q : ℤ) (g : GL(2, ℝ)⁺) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q g s =
      riemannZeta (2 * s) * ModularForm.realAnalyticEisensteinOne q g s := by
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def, ModularForm.sharpRealAnalyticEisenstein_def,
    ModularForm.realAnalyticEisensteinOne_def]; congr 2; ring

/-- Positive integer scaling of a lattice point preserves `polarAngle2`. -/
theorem polarAngle2_latticeVec_mul_pos {k : ℤ} (hk : 0 < k) (p : ℤ × ℤ) :
    polarAngle2 (latticeVec (k * p.1, k * p.2)) = polarAngle2 (latticeVec p) := by
  have hsmul : latticeVec (k * p.1, k * p.2) = (k : ℝ) • latticeVec p := by
    ext i; fin_cases i <;> simp
  rw [hsmul, polarAngle2_smul_pos (Int.cast_pos.mpr hk)]

private theorem realAnalyticCharQuot_symm_one (q : ℤ) (s : ℂ)
    (v : _root_.EisensteinSeries.gammaSet 1 1 0) :
    ModularForm.realAnalyticCharQuot q (s - 1 / 2) (-s + 1 / 2)
        (ModularForm.gammaInftyCosetEquivGammaSet.symm v) 1 =
      (-Complex.I) ^ q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec (v.1 0, v.1 1))) /
        (((v.1 0 : ℂ) ^ 2 + (v.1 1 : ℂ) ^ 2) ^ s) := by
  set c := ModularForm.gammaInftyCosetEquivGammaSet.symm v
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep c; rw [← hγ]
  have hrow := ModularForm.gammaInftyCosetEquivGammaSet_mk γ
  have hv : ModularForm.gammaInftyCosetEquivGammaSet
      (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ) = v := by
    rw [hγ]; exact ModularForm.gammaInftyCosetEquivGammaSet.apply_symm_apply v
  rw [hv] at hrow
  rw [ModularForm.realAnalyticCharQuot_mk, mul_one, realAnalyticChar_SL_polar,
    congr_fun hrow 0, congr_fun hrow 1]; congr 3; ring

/-- Coprime lattice-pair series representation of `(E.f_q)(I, s)` at `1 : GL(2, ℝ)⁺`. -/
theorem realAnalyticEisensteinOne_one_eq_coprime_tsum (q : ℤ) (s : ℂ) :
    ModularForm.realAnalyticEisensteinOne q 1 s =
      ∑' v : _root_.EisensteinSeries.gammaSet 1 1 0, (-Complex.I) ^ q *
        fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec (v.1 0, v.1 1))) /
          (((v.1 0 : ℂ) ^ 2 + (v.1 1 : ℂ) ^ 2) ^ s) := by
  rw [ModularForm.realAnalyticEisensteinOne_def, ModularForm.realAnalyticEisenstein_def,
    ← ModularForm.gammaInftyCosetEquivGammaSet.symm.tsum_eq]
  exact tsum_congr (realAnalyticCharQuot_symm_one q s)

/-- Absolute summability of the coprime series for `(E.f_q)(I, s)` when `1 < s.re`. -/
theorem summable_norm_coprime_eisenstein (q : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun v : _root_.EisensteinSeries.gammaSet 1 1 0 ↦ ‖(-Complex.I) ^ q *
      fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec (v.1 0, v.1 1))) /
        (((v.1 0 : ℂ) ^ 2 + (v.1 1 : ℂ) ^ 2) ^ s)‖ := by
  have hs' : 1 < (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2).re := by
    rwa [show (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 : ℂ) = s by ring]
  exact ((ModularForm.gammaInftyCosetEquivGammaSet.symm.summable_iff).mpr
    (ModularForm.summable_norm_realAnalyticEisenstein q hs' 1)).congr fun v ↦
      congrArg norm (realAnalyticCharQuot_symm_one q s v)

private def finTwoNeZeroEquivProdNeZero :
    {v : Fin 2 → ℤ // v ≠ 0} ≃ {p : ℤ × ℤ // p ≠ 0} where
  toFun v := ⟨(v.1 0, v.1 1), fun h ↦ v.2 <| by
    ext i; fin_cases i <;> [exact congr_arg Prod.fst h; exact congr_arg Prod.snd h]⟩
  invFun p := ⟨![p.1.1, p.1.2], fun h ↦ p.2 <| Prod.ext (congr_fun h 0) (congr_fun h 1)⟩
  left_inv v := Subtype.ext <| by ext i; fin_cases i <;> rfl
  right_inv _ := Subtype.ext rfl

private theorem latticeSq_pos {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  rw [← norm_latticeVec_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hp ((latticeVec_eq_zero_iff p).mp h))

private theorem norm_lattice_eisenstein_term (q : ℤ) (s : ℂ) (p : {p : ℤ × ℤ // p ≠ 0}) :
    ‖(-Complex.I) ^ q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1)) /
      (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s)‖ =
      ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (-s.re) := by
  have hp := latticeSq_pos p.2
  have hc : (p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 =
      (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, norm_mul, norm_zpow, norm_neg, Complex.norm_I, _root_.one_zpow, one_mul,
    norm_fourier_angle, hc, Complex.norm_cpow_eq_rpow_re_of_pos hp, one_div, Real.rpow_neg hp.le]

/-- Absolute summability of the full `ℤ² \ {0}` lattice series for `(E^♯.f_q)(I, s)`. -/
theorem summable_norm_lattice_eisenstein (q : ℤ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      ‖(-Complex.I) ^ q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1)) /
        (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s)‖ := by
  refine (summable_hlawkaZeta_subtype unitCircleRadius hs).norm.congr fun p ↦ ?_
  have hp := latticeSq_pos p.2
  rw [norm_lattice_eisenstein_term, rayParam_unitCircleRadius,
    Complex.norm_cpow_eq_rpow_re_of_pos (Real.sqrt_pos.mpr hp),
    show (-2 * s).re = -2 * s.re by simp, Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
  congr 1; ring

/-- Full `ℤ² \ {0}` lattice-sum representation of `(E^♯.f_q)(I, s)` for `1 < s.re`. -/
theorem sharpRealAnalyticEisensteinOne_one_eq_lattice_tsum (q : ℤ) {s : ℂ} (hs : 1 < s.re) :
    ModularForm.sharpRealAnalyticEisensteinOne q 1 s =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        (-Complex.I) ^ q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1)) /
          (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s) := by
  have hs' : 1 < (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2).re := by
    rwa [show (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 : ℂ) = s by ring]
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def,
    ModularForm.sharpRealAnalyticEisenstein_eq_tsum q hs' 1]
  simp only [OneMemClass.coe_one, map_one, Units.val_one, Complex.ofReal_one, Complex.one_cpow,
    ModularForm.iwasawaY_one, ModularForm.iwasawaRotFactor_one, mul_one, one_mul, one_smul,
    UpperHalfPlane.coe_I, Complex.star_def, Complex.conj_I, _root_.one_zpow]
  rw [← finTwoNeZeroEquivProdNeZero.symm.tsum_eq fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
    (((v.1 0 : ℂ) * -Complex.I + (v.1 1 : ℂ)) / (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ)) ^
      q * (‖(v.1 0 : ℂ) * Complex.I + (v.1 1 : ℂ)‖ : ℂ) ^ (-((s - 1 / 2) - (-s + 1 / 2) + 1))]
  refine tsum_congr fun p ↦ ?_
  dsimp only [finTwoNeZeroEquivProdNeZero, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hp := latticeSq_pos p.2; have hsp := Real.sqrt_pos.mpr hp
  have hn : ‖(p.1.1 : ℂ) * Complex.I + (p.1.2 : ℂ)‖ =
      Real.sqrt ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) := by
    rw [show (p.1.1 : ℂ) * Complex.I + (p.1.2 : ℂ) =
      ((p.1.2 : ℝ) : ℂ) + ((p.1.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_add_mul_I]; congr 1; ring
  have hpow : (Real.sqrt ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) : ℂ) ^
      (-((s - 1 / 2) - (-s + 1 / 2) + 1)) = (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s)⁻¹ := by
    rw [show -((s - 1 / 2) - (-s + 1 / 2) + 1) = -2 * s by ring,
      show (p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 =
        (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hsp.ne'), ← Complex.cpow_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
      ← Complex.ofReal_log hsp.le, ← Complex.ofReal_log hp.le, Real.log_sqrt hp.le]
    congr 1; push_cast; ring
  rw [hn, show (p.1.1 : ℂ) * -Complex.I + (p.1.2 : ℂ) =
      (-Complex.I) * ((p.1.1 : ℂ) + Complex.I * (p.1.2 : ℂ)) by
        ring_nf; simp only [Complex.I_sq]; ring,
    mul_div_assoc, mul_zpow, ← fourier_polarAngle2_latticeVec p.2 q, hpow, div_eq_mul_inv]

end EisensteinSeriesDefs

/-! ### 3. Radial Powers, Hölder Continuity, and Preliminary Eisenstein Formula -/

section PreliminaryEisensteinFormula

/-- Complex power `(r θ) ^ s` of a positive continuous radial profile `r` on `Real.Angle`. -/
noncomputable def radialPower (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ)
    (θ : Real.Angle) : ℂ := ((r θ : ℝ) : ℂ) ^ s

/-- Unapplied definitional equation for `radialPower`. -/
theorem radialPower_def (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    radialPower r s = fun θ : Real.Angle ↦ ((r θ : ℝ) : ℂ) ^ s := by rfl

/-- Pointwise evaluation formula for `radialPower`. -/
@[simp, grind =]
theorem radialPower_apply (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) (θ : Real.Angle) :
    radialPower r s θ = ((r θ : ℝ) : ℂ) ^ s := by rfl

/-- Polar decomposition `r(θ)^s = r(θ)^{Re s} * exp(I * ln(r(θ)) * Im s)`. -/
theorem radialPower_eq_rpow_mul_exp (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) (θ : Real.Angle) :
    radialPower r s θ = (((r θ : ℝ) ^ s.re : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.log (r θ : ℝ) : ℂ) * (s.im : ℂ)) := by
  have hr : 0 < (r θ : ℝ) := (r θ).2
  rw [radialPower_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, Real.rpow_def_of_pos hr, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; conv_lhs => rw [← Complex.re_add_im s]
  push_cast; ring

/-- Continuity of `radialPower r s : Real.Angle → ℂ`. -/
theorem continuous_radialPower (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    Continuous (radialPower r s) := by
  rw [show radialPower r s = fun θ : Real.Angle ↦ Complex.exp ((Real.log (r θ : ℝ) : ℂ) * s) from
    funext fun θ ↦ by
      rw [radialPower_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (r θ).2.ne'),
        ← Complex.ofReal_log (r θ).2.le]]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((continuous_subtype_val.comp r.continuous).log fun θ ↦ (r θ).2.ne')).mul continuous_const)

/-- Interval-integral formula for the `q`-th Fourier coefficient of `radialPower r s`. -/
theorem fourierCoeff_radialPower_eq_intervalIntegral (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (s : ℂ) (q : ℤ) :
    fourierCoeff (radialPower r s) q = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        radialPower r s (θ : Real.Angle) * Complex.exp (-Complex.I * (q : ℂ) * (θ : ℂ)) := by
  have hc := fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi)
    (radialPower r s : AddCircle (2 * Real.pi) → ℂ) q 0
  rw [zero_add, Complex.real_smul] at hc
  change fourierCoeff (radialPower r s : AddCircle (2 * Real.pi) → ℂ) q = _
  rw [hc, show (((1 / (2 * Real.pi) : ℝ) : ℂ)) = (2 * Real.pi : ℂ)⁻¹ by push_cast; ring]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  change fourier (T := 2 * Real.pi) (-q) (θ : Real.Angle) • radialPower r s (θ : Real.Angle) = _
  rw [smul_eq_mul, fourier_coe_angle,
    show ((-q : ℤ) : ℂ) * (θ : ℂ) * Complex.I = -Complex.I * (q : ℂ) * (θ : ℂ) by push_cast; ring,
    mul_comm]

/-- Preservation of `α`-Hölder continuity under `radialPower r s`. -/
theorem exists_holder_radialPower (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α) (s : ℂ) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ x y : Real.Angle, ‖radialPower r s x - radialPower r s y‖ ≤ C' * dist x y ^ α :=
  AddCircle.exists_norm_ofReal_cpow_sub_le_of_holder
    (continuous_subtype_val.comp r.continuous) (fun θ ↦ (r θ).2) hH s

/-- `HolderWith` preservation for `radialPower r s`. -/
theorem holderWith_radialPower (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ≥0} (hα : 0 < α)
    (hr : HolderWith C α (fun θ : Real.Angle ↦ (r θ : ℝ))) (s : ℂ) :
    ∃ C' : ℝ≥0, HolderWith C' α (radialPower r s) :=
  AddCircle.holderWith_ofReal_cpow hα hr (fun θ ↦ (r θ).2) s

/-- Bernstein's theorem on `Real.Angle`: `α`-Hölder (`α > 1/2`) implies absolute Fourier
summability and pointwise Fourier convergence. -/
theorem summable_norm_fourierCoeff_of_holder {f : Real.Angle → ℂ} {C α : ℝ} (hα : 1 / 2 < α)
    (hH : ∀ x y : Real.Angle, ‖f x - f y‖ ≤ C * dist x y ^ α) :
    Summable (fun q : ℤ ↦ ‖fourierCoeff f q‖) ∧ ∀ θ : Real.Angle,
      HasSum (fun q : ℤ ↦ fourierCoeff f q * fourier (T := 2 * Real.pi) q θ) (f θ) :=
  ⟨(AddCircle.hasAbsSummableFourier_iff f).mp (AddCircle.hasAbsSummableFourier_of_holder hα hH),
    fun θ ↦ by simpa only [smul_eq_mul] using AddCircle.hasSum_fourier_of_holder hα hH θ⟩

/-- `HolderWith` form of Bernstein's theorem on `Real.Angle`. -/
theorem summable_norm_fourierCoeff_of_holderWith {f : Real.Angle → ℂ} {C α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) (hf : HolderWith C α f) :
    Summable (fun q : ℤ ↦ ‖fourierCoeff f q‖) ∧ ∀ θ : Real.Angle,
      HasSum (fun q : ℤ ↦ fourierCoeff f q * fourier (T := 2 * Real.pi) q θ) (f θ) :=
  ⟨(AddCircle.hasAbsSummableFourier_iff f).mp (AddCircle.hasAbsSummableFourier_of_holderWith hα hf),
    fun θ ↦ by simpa only [smul_eq_mul] using AddCircle.hasSum_fourier_of_holderWith hα hf θ⟩

private theorem I_zpow_mul_neg_I_zpow (q : ℤ) : Complex.I ^ q * (-Complex.I) ^ q = 1 := by
  rw [← mul_zpow, mul_neg, Complex.I_mul_I, neg_neg, _root_.one_zpow]

/-- Absolute convergence of the preliminary Eisenstein series expansion of `hlawkaZeta r s`. -/
theorem summable_norm_eisenstein_preliminary (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun q : ℤ ↦ ‖Complex.I ^ q * fourierCoeff (radialPower r (2 * s)) q *
        ModularForm.sharpRealAnalyticEisensteinOne q 1 s‖ := by
  obtain ⟨_, _, hH'⟩ := exists_holder_radialPower r hH (2 * s)
  have hf := (summable_norm_fourierCoeff_of_holder hα hH').1
  set M : ℝ := ∑' p : {p : ℤ × ℤ // p ≠ 0}, ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (-s.re)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) (hf.mul_right M)
  rw [norm_mul, norm_mul, norm_zpow, Complex.norm_I, _root_.one_zpow, one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [sharpRealAnalyticEisensteinOne_one_eq_lattice_tsum q hs]
  exact (norm_tsum_le_tsum_norm (summable_norm_lattice_eisenstein q hs)).trans_eq
    (tsum_congr fun p ↦ norm_lattice_eisenstein_term q s p)

/-- **Theorem 16 (Preliminary Eisenstein Series Formula)**: for `α`-Hölder `r` (`α > 1/2`) and
`1 < s.re`,
`hlawkaZeta r s = ∑' q : ℤ, I ^ q * fourierCoeff (radialPower r (2 * s)) q * (E^♯.f_q)(I, s)`. -/
theorem hlawkaZeta_eq_eisenstein_preliminary (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta r s = ∑' q : ℤ, Complex.I ^ q * fourierCoeff (radialPower r (2 * s)) q *
        ModularForm.sharpRealAnalyticEisensteinOne q 1 s := by
  obtain ⟨_, _, hH'⟩ := exists_holder_radialPower r hH (2 * s)
  obtain ⟨hf_sum, hf_has⟩ := summable_norm_fourierCoeff_of_holder hα hH'
  let c : ℤ → ℂ := fun q ↦ fourierCoeff (radialPower r (2 * s)) q
  let F : ℤ → {p : ℤ × ℤ // p ≠ 0} → ℂ := fun q p ↦ c q *
    fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1)) /
      (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s)
  have hlat : Summable fun p : {p : ℤ × ℤ // p ≠ 0} ↦
      ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) ^ (-s.re) :=
    (summable_norm_lattice_eisenstein 0 hs).congr fun p ↦ norm_lattice_eisenstein_term 0 s p
  have hprod : Summable (Function.uncurry F) := by
    refine (Summable.mul_of_nonneg hf_sum hlat (fun _ ↦ norm_nonneg _)
      (fun p ↦ Real.rpow_nonneg (latticeSq_pos p.2).le _)).congr (fun ⟨q, p⟩ ↦ ?_) |>.of_norm
    have hp := latticeSq_pos p.2; dsimp only [Function.uncurry, F]
    rw [norm_div, norm_mul, norm_fourier_angle, mul_one, show (p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 =
        (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, div_eq_mul_inv, Real.rpow_neg hp.le]
  have hq (q : ℤ) : Complex.I ^ q * c q * ModularForm.sharpRealAnalyticEisensteinOne q 1 s =
      ∑' p : {p : ℤ × ℤ // p ≠ 0}, F q p := by
    rw [sharpRealAnalyticEisensteinOne_one_eq_lattice_tsum q hs, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_; dsimp only [F]
    rw [show Complex.I ^ q * c q * ((-Complex.I) ^ q *
        fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1)) /
          (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s)) = (Complex.I ^ q * (-Complex.I) ^ q) *
        (c q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1)) /
          (((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) ^ s)) by ring, I_zpow_mul_neg_I_zpow, one_mul]
  have hp (p : {p : ℤ × ℤ // p ≠ 0}) : (∑' q : ℤ, F q p) =
      ((r (polarAngle2 (latticeVec p.1)) : ℝ) : ℂ) ^ (2 * s) /
        (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ s := by
    have hsum : (∑' q : ℤ, c q * fourier (T := 2 * Real.pi) q (polarAngle2 (latticeVec p.1))) =
        ((r (polarAngle2 (latticeVec p.1)) : ℝ) : ℂ) ^ (2 * s) := by
      simpa only [c, radialPower_apply] using (hf_has (polarAngle2 (latticeVec p.1))).tsum_eq
    dsimp only [F]; simp_rw [div_eq_mul_inv, show (p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2 =
      (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
    rw [tsum_mul_right, hsum]
  rw [hlawkaZeta_eq_polar_tsum, tsum_congr fun p ↦ (hp p).symm, hprod.tsum_comm]
  exact tsum_congr fun q ↦ (hq q).symm

/-- `HolderWith` version of `hlawkaZeta_eq_eisenstein_preliminary`. -/
theorem hlawkaZeta_eq_eisenstein_preliminary_of_holderWith
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ≥0} (hα : (1 / 2 : ℝ) < α)
    (hr : HolderWith C α (fun θ : Real.Angle ↦ (r θ : ℝ))) {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta r s = ∑' q : ℤ, Complex.I ^ q * fourierCoeff (radialPower r (2 * s)) q *
        ModularForm.sharpRealAnalyticEisensteinOne q 1 s :=
  hlawkaZeta_eq_eisenstein_preliminary r (C := (C : ℝ)) hα
    (fun x y ↦ by simpa only [Real.dist_eq] using hr.dist_le x y) hs

end PreliminaryEisensteinFormula

/-! ### 4. Cosine Series for Even Profiles, Corollary 17, and Normalization Erratum -/

section EvenProfilesAndCosineErratum

/-- Cosine-series coefficient of `f : Real.Angle → ℂ`: `fourierCoeff f 0` for `q = 0` and
`2 * fourierCoeff f q` for `q ≥ 1`. -/
noncomputable def cosineSeriesCoeff (f : Real.Angle → ℂ) (q : ℕ) : ℂ :=
  if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f (q : ℤ)

/-- Unapplied definitional formula for `cosineSeriesCoeff`. -/
theorem cosineSeriesCoeff_def (f : Real.Angle → ℂ) :
    cosineSeriesCoeff f = fun q : ℕ ↦
      if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f (q : ℤ) := by rfl

/-- Pointwise evaluation formula for `cosineSeriesCoeff`. -/
@[simp, grind =]
theorem cosineSeriesCoeff_apply (f : Real.Angle → ℂ) (q : ℕ) :
    cosineSeriesCoeff f q =
      if q = 0 then fourierCoeff f 0 else 2 * fourierCoeff f (q : ℤ) := by rfl

/-- The zeroth cosine coefficient equals `fourierCoeff f 0`. -/
theorem cosineSeriesCoeff_zero (f : Real.Angle → ℂ) :
    cosineSeriesCoeff f 0 = fourierCoeff f 0 := by simp [cosineSeriesCoeff_apply]

/-- For `q ≠ 0`, `cosineSeriesCoeff f q = 2 * fourierCoeff f q`. -/
theorem cosineSeriesCoeff_of_ne_zero (f : Real.Angle → ℂ) {q : ℕ} (hq : q ≠ 0) :
    cosineSeriesCoeff f q = 2 * fourierCoeff f (q : ℤ) := by
  rw [cosineSeriesCoeff_apply, ite_eq_right_iff.mpr fun h ↦ (hq h).elim]

/-- For even continuous `f`, `cosineSeriesCoeff f 0 = (2 * π)⁻¹ * ∫ θ in 0..2π, f θ`. -/
theorem cosineSeriesCoeff_zero_eq_integral {f : Real.Angle → ℂ} (hf : Continuous f)
    (heven : ∀ θ : Real.Angle, f (-θ) = f θ) :
    cosineSeriesCoeff f 0 =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle) := by
  rw [cosineSeriesCoeff_zero, AddCircle.fourierCoeff_eq_integral_cos_of_even hf heven 0]
  congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ ?_
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one]; rfl

/-- For even continuous `f` and `q ≠ 0`,
`cosineSeriesCoeff f q = π⁻¹ * ∫ θ in 0..2π, f θ * Real.cos (q * θ)`. -/
theorem cosineSeriesCoeff_eq_integral_of_ne_zero {f : Real.Angle → ℂ} (hf : Continuous f)
    (heven : ∀ θ : Real.Angle, f (-θ) = f θ) {q : ℕ} (hq : q ≠ 0) :
    cosineSeriesCoeff f q = (Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle) * (Real.cos ((q : ℝ) * θ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [cosineSeriesCoeff_of_ne_zero f hq,
    AddCircle.fourierCoeff_eq_integral_cos_of_even hf heven (q : ℤ), ← mul_assoc,
    show (2 : ℂ) * (2 * Real.pi : ℂ)⁻¹ = (Real.pi : ℂ)⁻¹ by field_simp [hpi]]
  rfl

/-- For even `f` and `q ≠ 0`, `fourierCoeff f q = cosineSeriesCoeff f q.natAbs / 2`. -/
theorem fourierCoeff_eq_cosineSeriesCoeff_of_ne_zero {f : Real.Angle → ℂ}
    (heven : ∀ θ : Real.Angle, f (-θ) = f θ) {q : ℤ} (hq : q ≠ 0) :
    fourierCoeff f q = cosineSeriesCoeff f q.natAbs / 2 := by
  rw [cosineSeriesCoeff_of_ne_zero f (Int.natAbs_ne_zero.mpr hq)]
  have hc : fourierCoeff f (q.natAbs : ℤ) = fourierCoeff f q := by
    rcases le_or_gt 0 q with h | h
    · rw [Int.natAbs_of_nonneg h]
    · rw [show (q.natAbs : ℤ) = -q by omega, AddCircle.fourierCoeff_neg_of_even heven q]
  rw [hc]; ring

/-- Cosine series convergence for even `α`-Hölder functions (`α > 1/2`) on `Real.Angle`. -/
theorem hasSum_cosineSeriesCoeff {f : Real.Angle → ℂ} {C α : ℝ} (hα : 1 / 2 < α)
    (hH : ∀ x y : Real.Angle, ‖f x - f y‖ ≤ C * dist x y ^ α)
    (heven : ∀ θ : Real.Angle, f (-θ) = f θ) (t : ℝ) :
    HasSum (fun q : ℕ ↦ cosineSeriesCoeff f q * (Real.cos ((q : ℝ) * t) : ℂ))
      (f (t : Real.Angle)) :=
  (AddCircle.hasSum_cos_of_even_of_holder hα hH heven t).congr_fun fun q ↦ by
    by_cases hq : q = 0 <;> simp [cosineSeriesCoeff_apply, hq]

private theorem tsum_int_eq_zero_add_nat {g : ℤ → ℂ} (hg : Summable g) :
    (∑' q : ℤ, g q) = g 0 + ∑' q : ℕ, (g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ))) := by
  have hp : Summable fun q : ℕ ↦ g ((q + 1 : ℕ) : ℤ) := hg.comp_injective fun _ _ h ↦ by omega
  have hn : Summable fun q : ℕ ↦ g (-((q + 1 : ℕ) : ℤ)) := hg.comp_injective fun _ _ h ↦ by omega
  rw [(hp.hasSum.of_add_one_of_neg_add_one hn.hasSum).tsum_eq, hp.tsum_add hn]; ring

/-- **Corollary 17 (Even-Profile Eisenstein Series Formula)**: for even `α`-Hölder `r`
(`α > 1/2`) and `1 < s.re`, grouping `±q` terms expresses `hlawkaZeta r s` in terms of
`cosineSeriesCoeff (radialPower r (2 * s))`. -/
theorem hlawkaZeta_eq_eisenstein_even (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    (heven : ∀ θ : Real.Angle, (r (-θ) : ℝ) = (r θ : ℝ)) {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta r s = cosineSeriesCoeff (radialPower r (2 * s)) 0 *
          ModularForm.sharpRealAnalyticEisensteinOne 0 1 s +
        (1 / 2 : ℂ) * ∑' q : ℕ, Complex.I ^ (q + 1) *
          cosineSeriesCoeff (radialPower r (2 * s)) (q + 1) *
          (ModularForm.sharpRealAnalyticEisensteinOne (q + 1 : ℤ) 1 s + (-1 : ℂ) ^ (q + 1) *
            ModularForm.sharpRealAnalyticEisensteinOne (-(q + 1 : ℤ)) 1 s) := by
  let g : ℤ → ℂ := fun q ↦ Complex.I ^ q * fourierCoeff (radialPower r (2 * s)) q *
    ModularForm.sharpRealAnalyticEisensteinOne q 1 s
  have hev : ∀ θ : Real.Angle, radialPower r (2 * s) (-θ) = radialPower r (2 * s) θ :=
    fun θ ↦ by simp [radialPower_apply, heven θ]
  have hterm (q : ℕ) : g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ)) = (1 / 2 : ℂ) *
      (Complex.I ^ (q + 1) * cosineSeriesCoeff (radialPower r (2 * s)) (q + 1) *
        (ModularForm.sharpRealAnalyticEisensteinOne (q + 1 : ℤ) 1 s + (-1 : ℂ) ^ (q + 1) *
          ModularForm.sharpRealAnalyticEisensteinOne (-(q + 1 : ℤ)) 1 s)) := by
    have hneg : Complex.I ^ (-((q + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (q + 1) * Complex.I ^ (q + 1) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_I, ← mul_pow]; congr 1; ring
    dsimp only [g]
    rw [hneg, AddCircle.fourierCoeff_neg_of_even hev ((q + 1 : ℕ) : ℤ),
      cosineSeriesCoeff_of_ne_zero _ (Nat.succ_ne_zero q), zpow_natCast]; push_cast; ring
  rw [hlawkaZeta_eq_eisenstein_preliminary r hα hH hs]
  change (∑' q : ℤ, g q) = _
  rw [tsum_int_eq_zero_add_nat (summable_norm_eisenstein_preliminary r hα hH hs).of_norm,
    tsum_congr hterm, tsum_mul_left]
  simp only [zpow_zero, one_mul, cosineSeriesCoeff_zero]

/-- Literal cosine-coefficient integral `(2π)⁻¹ ∫₀^{2π} f(θ) cos(q θ) dθ` printed in the source
(missing a factor of `2` for `q ≥ 1`). -/
noncomputable def literalCosineCoeff (f : Real.Angle → ℂ) (q : ℕ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle) * (Real.cos ((q : ℝ) * θ) : ℂ)

/-- Unapplied definitional formula for `literalCosineCoeff`. -/
theorem literalCosineCoeff_def (f : Real.Angle → ℂ) :
    literalCosineCoeff f = fun q : ℕ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle) * (Real.cos ((q : ℝ) * θ) : ℂ) := by rfl

/-- Pointwise evaluation formula for `literalCosineCoeff`. -/
@[simp, grind =]
theorem literalCosineCoeff_apply (f : Real.Angle → ℂ) (q : ℕ) :
    literalCosineCoeff f q = (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle) * (Real.cos ((q : ℝ) * θ) : ℂ) := by rfl

/-- Smooth positive even radial profile `θ ↦ 2 + cos θ` on `Real.Angle`. -/
noncomputable def twoAddCosRadius : C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ⟨fun θ ↦ ⟨2 + Real.Angle.cos θ, Set.mem_Ioi.mpr <| by
      have hle : -1 ≤ Real.Angle.cos θ := by
        rw [← Real.Angle.coe_toReal θ, Real.Angle.cos_coe]; exact Real.neg_one_le_cos θ.toReal
      linarith⟩,
    Continuous.subtype_mk (continuous_const.add Real.Angle.continuous_cos) _⟩

/-- Pointwise evaluation of `twoAddCosRadius`. -/
@[simp, grind =]
theorem twoAddCosRadius_apply (θ : Real.Angle) :
    (twoAddCosRadius θ : ℝ) = 2 + Real.Angle.cos θ := by rfl

/-- **Erratum counterexample (Section 3, cosine-series normalization)**: for `r(θ) = 2 + cos θ`,
`fourierCoeff r 1 = 1 / 2` and `literalCosineCoeff r 1 = 1 / 2`, so
`fourierCoeff r 1 ≠ literalCosineCoeff r 1 / 2`, and the literal cosine series at `0` sums to
`5 / 2 ≠ 3 = r 0`. -/
theorem cosineCoeff_erratum_factor_two :
    let f : Real.Angle → ℂ := fun θ ↦ ((twoAddCosRadius θ : ℝ) : ℂ)
    (∀ θ : Real.Angle, f (-θ) = f θ) ∧ fourierCoeff f 1 = (1 / 2 : ℂ) ∧
      literalCosineCoeff f 1 = (1 / 2 : ℂ) ∧ fourierCoeff f 1 ≠ literalCosineCoeff f 1 / 2 ∧
      (∑' q : ℕ, literalCosineCoeff f q * (Real.cos ((q : ℝ) * 0) : ℂ)) = (5 / 2 : ℂ) ∧
      (∑' q : ℕ, literalCosineCoeff f q * (Real.cos ((q : ℝ) * 0) : ℂ)) ≠ f 0 := by
  intro f
  have hval (θ : Real.Angle) : f θ = (2 : ℂ) + (Real.Angle.cos θ : ℂ) := by
    simp only [f, twoAddCosRadius_apply, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hcont : Continuous f :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp twoAddCosRadius.continuous)
  have heven : ∀ θ : Real.Angle, f (-θ) = f θ :=
    fun θ ↦ by rw [hval (-θ), hval θ, Real.Angle.cos_neg]
  have hdec (θ : Real.Angle) : f θ = (2 : ℂ) + (1 / 2 : ℂ) * fourier (T := 2 * Real.pi) 1 θ +
      (1 / 2 : ℂ) * fourier (T := 2 * Real.pi) (-1) θ := by
    have hn1 : fourier (T := 2 * Real.pi) (-1) θ =
        (Real.Angle.cos θ : ℂ) - (Real.Angle.sin θ : ℂ) * Complex.I := by
      conv_lhs => rw [← Real.Angle.coe_toReal θ]
      rw [fourier_coe_angle, show ((-1 : ℤ) : ℂ) * (θ.toReal : ℂ) * Complex.I =
        -(θ.toReal : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Real.Angle.cos_coe,
        ← Real.Angle.sin_coe, Real.Angle.coe_toReal]; ring
    rw [hval, fourier_one_angle, hn1]; ring
  have hfc (n : ℤ) : fourierCoeff f n = (if n = 0 then (2 : ℂ) else 0) +
      (if n = 1 then (1 / 2 : ℂ) else 0) + (if n = -1 then (1 / 2 : ℂ) else 0) := by
    have hi (m : ℤ) : Integrable ((1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) m))
        (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
      ((fourier (T := 2 * Real.pi) m).continuous.const_smul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hm (m : ℤ) : fourierCoeff ((1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) m)) n =
        if n = m then (1 / 2 : ℂ) else 0 := by
      simpa [congrFun (fourierCoeff_fourier (T := 2 * Real.pi) m) n, Pi.single_apply] using
        fourierCoeff.const_smul (T := 2 * Real.pi) (⇑(fourier (T := 2 * Real.pi) m)) (1 / 2 : ℂ) n
    have h0 : fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (2 : ℂ)) n =
        if n = 0 then (2 : ℂ) else 0 := by
      simpa [Pi.single_apply] using congrFun (fourierCoeff_const (T := 2 * Real.pi) (2 : ℂ)) n
    let g0 : AddCircle (2 * Real.pi) → ℂ := fun _ ↦ (2 : ℂ)
    let g1 : AddCircle (2 * Real.pi) → ℂ := (1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) 1)
    let g2 : AddCircle (2 * Real.pi) → ℂ := (1 / 2 : ℂ) • ⇑(fourier (T := 2 * Real.pi) (-1))
    have heqf : (f : AddCircle (2 * Real.pi) → ℂ) = (g0 + g1) + g2 := funext fun x ↦ hdec x
    have hadd1 := congrFun (fourierCoeff.add ((integrable_const (2 : ℂ)).add (hi 1)) (hi (-1))) n
    have hadd2 := congrFun (fourierCoeff.add (integrable_const (2 : ℂ)) (hi 1)) n
    change fourierCoeff (f : AddCircle (2 * Real.pi) → ℂ) n = _
    rw [heqf]; change fourierCoeff ((g0 + g1) + g2) n = _
    rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, h0, hm 1, hm (-1)]
  have hlit (q : ℕ) : literalCosineCoeff f q = fourierCoeff f (q : ℤ) := by
    rw [literalCosineCoeff_apply, AddCircle.fourierCoeff_eq_integral_cos_of_even hcont heven q]; rfl
  have hc1 : fourierCoeff f 1 = (1 / 2 : ℂ) := by rw [hfc 1]; norm_num
  have hlit1 : literalCosineCoeff f 1 = (1 / 2 : ℂ) := by rw [hlit 1, Nat.cast_one, hc1]
  have htsum : (∑' q : ℕ, literalCosineCoeff f q * (Real.cos ((q : ℝ) * 0) : ℂ)) = (5 / 2 : ℂ) := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hlit 0, hlit 1, Nat.cast_zero,
        Nat.cast_one, hfc 0, hfc 1]; norm_num
    · intro q hq; rw [hlit q, hfc q]
      have : q ≠ 0 ∧ q ≠ 1 := ⟨fun h ↦ hq (by simp [h]), fun h ↦ hq (by simp [h])⟩
      simp [this.1, this.2]
  exact ⟨heven, hc1, hlit1, by rw [hc1, hlit1]; norm_num, htsum,
    by rw [htsum, hval 0, Real.Angle.cos_zero]; norm_num⟩

end EvenProfilesAndCosineErratum

/-! ### 5. Radial Scaling Laws (Lemma 18) -/

section RadialScaling

/-- Positive radial scaling `R(θ) = c * r(θ)` for `c > 0`. -/
noncomputable def scaleRadius (c : ℝ) (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ⟨fun θ ↦ ⟨c * (r θ : ℝ), mul_pos hc (r θ).2⟩,
    Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp r.continuous)) _⟩

/-- Unapplied definitional formula for the real value of `scaleRadius`. -/
theorem scaleRadius_def (c : ℝ) (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    (fun θ : Real.Angle ↦ (scaleRadius c hc r θ : ℝ)) = fun θ ↦ c * (r θ : ℝ) := by rfl

/-- Pointwise evaluation formula for `scaleRadius`. -/
@[simp, grind =]
theorem scaleRadius_apply (c : ℝ) (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (θ : Real.Angle) : (scaleRadius c hc r θ : ℝ) = c * (r θ : ℝ) := by rfl

/-- Ray parameter scaling: `rayParam (scaleRadius c hc r) p = rayParam r p / c`. -/
theorem rayParam_scaleRadius {c : ℝ} (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (p : ℤ × ℤ) : rayParam (scaleRadius c hc r) p = rayParam r p / c := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [rayParam_eq_norm_div _ hp, rayParam_eq_norm_div _ hp, scaleRadius_apply, div_div, mul_comm]

/-- **Lemma 18**: scaling `r` by `c > 0` multiplies `hlawkaZeta r s` by `c ^ (2 * s)`. -/
theorem hlawkaZeta_scaleRadius {c : ℝ} (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    hlawkaZeta (scaleRadius c hc r) s = (c : ℂ) ^ (2 * s) * hlawkaZeta r s := by
  rw [hlawkaZeta_eq_polar_tsum, hlawkaZeta_eq_polar_tsum, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [scaleRadius_apply, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le (r _).2.le,
    mul_div_assoc]

/-- Scaling of the ordered frequency sequence: `tSeq (scaleRadius c hc r) k = tSeq r k / c`. -/
theorem tSeq_scaleRadius {c : ℝ} (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) :
    tSeq (scaleRadius c hc r) k = tSeq r k / c := by
  have hst : StrictMono fun n : ℕ ↦ tSeq r n / c :=
    fun _ _ hab ↦ div_lt_div_of_pos_right (tSeq_strictMono r hab) hc
  have hrng : Set.range (tSeq (scaleRadius c hc r)) = Set.range fun n : ℕ ↦ tSeq r n / c := by
    ext x; constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (aSeq_pos (scaleRadius c hc r) m)
      obtain ⟨hp0, hray⟩ := (mem_boundaryLatticeFinset_iff_rayParam_eq _ (tSeq_pos _ m)).mp hp
      have hm : rayParam r p ∈ Set.range (tSeq r) := by rw [range_tSeq]; exact ⟨⟨p, hp0⟩, rfl⟩
      obtain ⟨n, hn⟩ := hm; exact ⟨n, by dsimp only; rw [hn, ← rayParam_scaleRadius hc r p, hray]⟩
    · rintro ⟨n, rfl⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (aSeq_pos r n)
      obtain ⟨hp0, hray⟩ := (mem_boundaryLatticeFinset_iff_rayParam_eq r (tSeq_pos r n)).mp hp
      have hm : rayParam (scaleRadius c hc r) p ∈ Set.range (tSeq (scaleRadius c hc r)) := by
        rw [range_tSeq]; exact ⟨⟨p, hp0⟩, rfl⟩
      rwa [rayParam_scaleRadius hc r p, hray] at hm
  exact congrFun (Real.eq_of_strictMono_range_eq (tSeq_strictMono _) hst hrng) k

/-- Scaling preserves boundary lattice multiplicities: `aSeq (scaleRadius c hc r) k = aSeq r k`. -/
theorem aSeq_scaleRadius {c : ℝ} (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℕ) :
    aSeq (scaleRadius c hc r) k = aSeq r k := by
  rw [aSeq_apply, aSeq_apply]; congr 1; ext p
  rw [mem_boundaryLatticeFinset_iff_rayParam_eq _ (tSeq_pos _ k),
    mem_boundaryLatticeFinset_iff_rayParam_eq _ (tSeq_pos _ k),
    rayParam_scaleRadius hc r p, tSeq_scaleRadius hc r k, div_left_inj₀ hc.ne']

/-- Sharp point-count scaling: `A_r(c * x) = A_R(x)` for `R = c * r`. -/
theorem tSummatory_scaleRadius {c : ℝ} (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (x : ℝ) :
    LSeries.tSummatory (fun k ↦ (aSeq r k : ℂ)) (tSeq r) (c * x) =
      LSeries.tSummatory (fun k ↦ (aSeq (scaleRadius c hc r) k : ℂ))
        (tSeq (scaleRadius c hc r)) x := by
  rw [LSeries.tSummatory_apply, LSeries.tSummatory_apply]
  exact tsum_congr fun k ↦ by
    simp only [tSeq_scaleRadius hc r k, aSeq_scaleRadius hc r k, div_le_iff₀ hc, mul_comm x c]

/-- Half-weighted point-count scaling (lines 448–450): `A'_r(c * x) = A'_R(x)` for `R = c * r`. -/
theorem tSummatoryHalf_scaleRadius {c : ℝ} (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (x : ℝ) :
    LSeries.tSummatoryHalf (fun k ↦ (aSeq r k : ℂ)) (tSeq r) (c * x) =
      LSeries.tSummatoryHalf (fun k ↦ (aSeq (scaleRadius c hc r) k : ℂ))
        (tSeq (scaleRadius c hc r)) x := by
  rw [LSeries.tSummatoryHalf_apply, LSeries.tSummatoryHalf_apply]
  exact tsum_congr fun k ↦ by
    simp only [tSeq_scaleRadius hc r k, aSeq_scaleRadius hc r k, div_lt_iff₀ hc, div_eq_iff hc.ne',
      mul_comm x c]

end RadialScaling

/-! ### 6. The Case of the Circle (Proposition 19) -/

section CircleCase

/-- Constant positive radius profile `θ ↦ c` for a circle of radius `c > 0`. -/
noncomputable def constRadius (c : ℝ) (hc : 0 < c) : C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ContinuousMap.const Real.Angle ⟨c, hc⟩

/-- Unapplied definitional formula for `constRadius`. -/
theorem constRadius_def (c : ℝ) (hc : 0 < c) :
    (fun θ : Real.Angle ↦ (constRadius c hc θ : ℝ)) = fun _ ↦ c := by rfl

/-- Pointwise evaluation formula for `constRadius`. -/
@[simp, grind =]
theorem constRadius_apply (c : ℝ) (hc : 0 < c) (θ : Real.Angle) :
    (constRadius c hc θ : ℝ) = c := by rfl

/-- `constRadius c hc` is the scaling of `unitCircleRadius` by `c`. -/
theorem constRadius_eq_scaleRadius (c : ℝ) (hc : 0 < c) :
    constRadius c hc = scaleRadius c hc unitCircleRadius := by
  ext θ; simp [constRadius_apply, scaleRadius_apply, unitCircleRadius_apply]

/-- Classical non-holomorphic Eisenstein series on the upper half-plane:
`E(z, s) = (1 / 2) * ∑_{γ ∈ Γ^∞₊ \ SL(2, ℤ)} Im(γ • z)^s`. -/
noncomputable def classicalEisenstein (z : ℍ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑' c : ModularForm.gammaInftyCosets,
    ((z.im / ‖((ModularForm.gammaInftyCosetEquivGammaSet c).1 0 : ℂ) * (z : ℂ) +
      ((ModularForm.gammaInftyCosetEquivGammaSet c).1 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s

/-- Unapplied definitional formula for `classicalEisenstein`. -/
theorem classicalEisenstein_def (z : ℍ) :
    classicalEisenstein z = fun s : ℂ ↦ (1 / 2 : ℂ) * ∑' c : ModularForm.gammaInftyCosets,
      ((z.im / ‖((ModularForm.gammaInftyCosetEquivGammaSet c).1 0 : ℂ) * (z : ℂ) +
        ((ModularForm.gammaInftyCosetEquivGammaSet c).1 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s := by rfl

/-- Pointwise evaluation formula for `classicalEisenstein`. -/
@[simp]
theorem classicalEisenstein_apply (z : ℍ) (s : ℂ) :
    classicalEisenstein z s = (1 / 2 : ℂ) * ∑' c : ModularForm.gammaInftyCosets,
      ((z.im / ‖((ModularForm.gammaInftyCosetEquivGammaSet c).1 0 : ℂ) * (z : ℂ) +
        ((ModularForm.gammaInftyCosetEquivGammaSet c).1 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s := by rfl

/-- Each coset summand in `classicalEisenstein z s` equals `((γ • z).im : ℂ) ^ s`. -/
theorem classicalEisenstein_summand_eq_im_smul (γ : SL(2, ℤ)) (z : ℍ) (s : ℂ) :
    ((z.im / ‖((ModularForm.gammaInftyCosetEquivGammaSet
        (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ)).1 0 : ℂ) *
        (z : ℂ) + ((ModularForm.gammaInftyCosetEquivGammaSet
          (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ)).1 1 : ℂ)‖ ^
        2 : ℝ) : ℂ) ^ s = (((γ • z).im : ℝ) : ℂ) ^ s := by
  congr 2; have hr := ModularForm.gammaInftyCosetEquivGammaSet_mk γ
  rw [congr_fun hr 0, congr_fun hr 1]
  have him := UpperHalfPlane.im_smul_eq_div_normSq (↑(γ : SL(2, ℝ)) : GL (Fin 2) ℝ) z
  change _ = ((↑(γ : SL(2, ℝ)) : GL (Fin 2) ℝ) • z).im
  rw [him]; simp [UpperHalfPlane.denom, Complex.normSq_eq_norm_sq]

private noncomputable def upperHalfPlaneGLPos (z : ℍ) : GL(2, ℝ)⁺ :=
  let M := ModularForm.upperTri z.re z.im
  have hd : M.det = 1 := ModularForm.det_upperTri z.im_pos z.re
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hd]; exact one_ne_zero), by
    change 0 < M.det; rw [hd]; exact zero_lt_one⟩

private theorem upperHalfPlaneGLPos_smul_I (z : ℍ) :
    upperHalfPlaneGLPos z • UpperHalfPlane.I = z := by
  apply UpperHalfPlane.ext
  change (((upperHalfPlaneGLPos z).1 • UpperHalfPlane.I : ℍ) : ℂ) = (z : ℂ)
  rw [UpperHalfPlane.coe_smul_of_det_pos (upperHalfPlaneGLPos z).prop]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.coe_I,
    show ((upperHalfPlaneGLPos z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      Real.sqrt z.im from ModularForm.upperTri_apply_zero_zero z.re z.im,
    show ((upperHalfPlaneGLPos z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      z.re / Real.sqrt z.im from ModularForm.upperTri_apply_zero_one z.re z.im,
    show ((upperHalfPlaneGLPos z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      0 from ModularForm.upperTri_apply_one_zero z.re z.im,
    show ((upperHalfPlaneGLPos z : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      1 / Real.sqrt z.im from ModularForm.upperTri_apply_one_one z.re z.im]
  have hs : (Real.sqrt z.im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z.im_pos).ne'
  push_cast; field_simp [hs]
  rw [show (Real.sqrt z.im : ℂ) ^ 2 = (z.im : ℂ) by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt z.im_pos.le]]
  apply Complex.ext <;> simp

private theorem linear_int_ne_zero (z : ℍ) {a b : ℤ} (hab : (a, b) ≠ (0 : ℤ × ℤ)) :
    (a : ℂ) * (z : ℂ) + (b : ℂ) ≠ 0 := by
  have hl : (fun i : Fin 2 ↦ if i = 0 then (a : ℝ) else (b : ℝ)) ≠ 0 := fun h0 ↦ hab <|
    Prod.ext (by simpa using congrArg (· 0) h0) (by simpa using congrArg (· 1) h0)
  simpa using UpperHalfPlane.linear_ne_zero z hl

private theorem classicalEisenstein_eq_half_realAnalyticEisensteinOne (z : ℍ) (s : ℂ) :
    classicalEisenstein z s =
      (1 / 2 : ℂ) * ModularForm.realAnalyticEisensteinOne 0 (upperHalfPlaneGLPos z) s := by
  set g := upperHalfPlaneGLPos z
  have hgI := upperHalfPlaneGLPos_smul_I z
  have hd : (g.1.det : ℝ) = 1 := ModularForm.det_upperTri z.im_pos z.re
  have hy : ModularForm.iwasawaY g = z.im := by rw [ModularForm.iwasawaY_def, hgI]
  rw [classicalEisenstein_apply, ModularForm.realAnalyticEisensteinOne_def,
    ModularForm.realAnalyticEisenstein_def]
  congr 1; refine tsum_congr fun c ↦
    Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) c fun γ ↦ ?_
  rw [ModularForm.realAnalyticCharQuot_mk, ModularForm.realAnalyticChar_SL_mul, hgI, hd, hy]
  have hr := ModularForm.gammaInftyCosetEquivGammaSet_mk γ
  have hr0 : ((ModularForm.gammaInftyCosetEquivGammaSet
      (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ)).1 0 : ℤ) =
      γ 1 0 := by rw [hr]; rfl
  have hr1 : ((ModularForm.gammaInftyCosetEquivGammaSet
      (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ)).1 1 : ℤ) =
      γ 1 1 := by rw [hr]; rfl
  have hw := norm_pos_iff.mpr (linear_int_ne_zero z (latticeRow_ne_zero γ))
  have hdv : 0 < z.im / ‖(γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)‖ ^ 2 :=
    div_pos z.im_pos (sq_pos_of_pos hw)
  rw [hr0, hr1, show ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = s by ring,
    show -((s - 1 / 2) - (-s + 1 / 2) + 1) = -(2 * s) by ring]
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, zpow_zero, mul_one]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdv.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr z.im_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log hdv.le, ← Complex.ofReal_log z.im_pos.le, ← Complex.ofReal_log hw.le,
    Real.log_div z.im_pos.ne' (sq_pos_of_pos hw).ne', Real.log_pow]
  congr 1; push_cast; ring

/-- Lattice-sum identity (line 456) for `classicalEisenstein z s` when `1 < s.re`. -/
theorem classicalEisenstein_eq_lattice_tsum (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    classicalEisenstein z s = (2 * riemannZeta (2 * s))⁻¹ * ∑' p : {p : ℤ × ℤ // p ≠ 0},
        (z.im : ℂ) ^ s / (((‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s) := by
  have hz : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  set g := upperHalfPlaneGLPos z
  have hgI := upperHalfPlaneGLPos_smul_I z
  have hd : (g.1.det : ℝ) = 1 := ModularForm.det_upperTri z.im_pos z.re
  have hy : ModularForm.iwasawaY g = z.im := by rw [ModularForm.iwasawaY_def, hgI]
  have hs' : 1 < (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2).re := by
    rwa [show (((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 : ℂ) = s by ring]
  have hsh := ModularForm.sharpRealAnalyticEisenstein_eq_tsum 0 hs' g
  rw [← ModularForm.sharpRealAnalyticEisensteinOne_def,
    sharpRealAnalyticEisensteinOne_eq_zeta_mul, hgI, hd, hy,
    show ((s - 1 / 2) - (-s + 1 / 2) + 1) / 2 = s by ring,
    show -((s - 1 / 2) - (-s + 1 / 2) + 1) = -(2 * s) by ring] at hsh
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul, zpow_zero, mul_one] at hsh
  have hts : (z.im : ℂ) ^ s * ∑' v : {v : Fin 2 → ℤ // v ≠ 0},
        (‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ : ℂ) ^ (-(2 * s)) =
      ∑' p : {p : ℤ × ℤ // p ≠ 0},
        (z.im : ℂ) ^ s / (((‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s) := by
    rw [← tsum_mul_left, ← finTwoNeZeroEquivProdNeZero.symm.tsum_eq
      fun v : {v : Fin 2 → ℤ // v ≠ 0} ↦
        (z.im : ℂ) ^ s * (‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ : ℂ) ^ (-(2 * s))]
    refine tsum_congr fun p ↦ ?_
    dsimp only [finTwoNeZeroEquivProdNeZero, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hw := norm_pos_iff.mpr (linear_int_ne_zero z p.2)
    rw [div_eq_mul_inv]; congr 1
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hw.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hw).ne'),
      ← Complex.ofReal_log hw.le, ← Complex.ofReal_log (sq_pos_of_pos hw).le, Real.log_pow]
    congr 1; push_cast; ring
  rw [hts] at hsh
  rw [classicalEisenstein_eq_half_realAnalyticEisensteinOne,
    show ModularForm.realAnalyticEisensteinOne 0 g s = (riemannZeta (2 * s))⁻¹ *
      ∑' p : {p : ℤ × ℤ // p ≠ 0}, (z.im : ℂ) ^ s /
        (((‖(p.1.1 : ℂ) * (z : ℂ) + (p.1.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s) by
      rw [← hsh, inv_mul_cancel_left₀ hz],
    ← mul_assoc, show (1 / 2 : ℂ) * (riemannZeta (2 * s))⁻¹ = (2 * riemannZeta (2 * s))⁻¹ by
      field_simp [hz]]

/-- **Proposition 19 (Part 1)**: for a circle of radius `c > 0` and `1 < s.re`,
`hlawkaZeta (constRadius c hc) s = 2 * c ^ (2 * s) * ζ(2 * s) * E(i, s)`. -/
theorem hlawkaZeta_constRadius_eq_classicalEisenstein {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta (constRadius c hc) s =
      2 * (c : ℂ) ^ (2 * s) * riemannZeta (2 * s) * classicalEisenstein UpperHalfPlane.I s := by
  have hz : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  rw [constRadius_eq_scaleRadius c hc, hlawkaZeta_scaleRadius hc, hlawkaZeta_unitCircleRadius,
    classicalEisenstein_eq_lattice_tsum UpperHalfPlane.I hs]
  have hsum : (∑' p : {p : ℤ × ℤ // p ≠ 0},
        (((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s)) =
      ∑' p : {p : ℤ × ℤ // p ≠ 0}, (UpperHalfPlane.I.im : ℂ) ^ s /
        (((‖(p.1.1 : ℂ) * (UpperHalfPlane.I : ℂ) + (p.1.2 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s) := by
    refine tsum_congr fun p ↦ ?_
    have hn : ‖(p.1.1 : ℂ) * Complex.I + (p.1.2 : ℂ)‖ ^ 2 = (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 := by
      rw [show (p.1.1 : ℂ) * Complex.I + (p.1.2 : ℂ) =
        ((p.1.2 : ℝ) : ℂ) + ((p.1.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]; ring
    simp only [UpperHalfPlane.I_im, Complex.ofReal_one, Complex.one_cpow, UpperHalfPlane.coe_I,
      hn, one_div, Complex.cpow_neg]
  rw [hsum, ← mul_assoc, show 2 * (c : ℂ) ^ (2 * s) * riemannZeta (2 * s) *
      (2 * riemannZeta (2 * s))⁻¹ = (c : ℂ) ^ (2 * s) by field_simp [hz]]

/-- Verification via the Eisenstein series formula (lines 472–481): for `r(θ) = c`, only `q = 0`
is nonzero, giving `hlawkaZeta (constRadius c hc) s = c ^ (2 * s) * (E^♯.f_0)(I, s)`. -/
theorem hlawkaZeta_constRadius_eq_sharpEisenstein_zero {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : 1 < s.re) :
    cosineSeriesCoeff (radialPower (constRadius c hc) (2 * s)) 0 = (c : ℂ) ^ (2 * s) ∧
      (∀ q : ℕ, q ≠ 0 → cosineSeriesCoeff (radialPower (constRadius c hc) (2 * s)) q = 0) ∧
      hlawkaZeta (constRadius c hc) s =
        (c : ℂ) ^ (2 * s) * ModularForm.sharpRealAnalyticEisensteinOne 0 1 s := by
  have hconst : (radialPower (constRadius c hc) (2 * s) : AddCircle (2 * Real.pi) → ℂ) =
      fun _ ↦ (c : ℂ) ^ (2 * s) := funext fun _ ↦ by simp [radialPower_apply, constRadius_apply]
  have hfc (n : ℤ) : fourierCoeff (radialPower (constRadius c hc) (2 * s)) n =
      if n = 0 then (c : ℂ) ^ (2 * s) else 0 := by
    have hg : fourierCoeff (fun _ : AddCircle (2 * Real.pi) ↦ (c : ℂ) ^ (2 * s)) n =
        if n = 0 then (c : ℂ) ^ (2 * s) else 0 := by
      simpa [Pi.single_apply] using
        congrFun (fourierCoeff_const (T := 2 * Real.pi) ((c : ℂ) ^ (2 * s))) n
    change fourierCoeff (radialPower (constRadius c hc) (2 * s) : AddCircle (2 * Real.pi) → ℂ) n = _
    rwa [hconst]
  refine ⟨by rw [cosineSeriesCoeff_zero, hfc 0, ite_eq_left_iff.mpr (by simp)], fun q hq ↦ by
      rw [cosineSeriesCoeff_of_ne_zero _ hq, hfc (q : ℤ),
        ite_eq_right_iff.mpr (fun h ↦ (Int.natCast_ne_zero.mpr hq h).elim), mul_zero], ?_⟩
  rw [hlawkaZeta_eq_eisenstein_preliminary (constRadius c hc) (C := (0 : ℝ)) (α := (1 : ℝ))
      (by norm_num) (fun _ _ ↦ by simp [constRadius_apply]) hs, tsum_eq_single (0 : ℤ)]
  · rw [zpow_zero, one_mul, hfc 0, ite_eq_left_iff.mpr (by simp)]
  · intro q hq; rw [hfc q, ite_eq_right_iff.mpr (fun h ↦ (hq h).elim), mul_zero, zero_mul]

/-- Meromorphic continuation of `hlawkaZeta (constRadius c hc)` via `Matrix.epsteinZetaCont 1`. -/
noncomputable def circleHlawkaZetaCont (c : ℝ) (s : ℂ) : ℂ :=
  (c : ℂ) ^ (2 * s) * Matrix.epsteinZetaCont (1 : Matrix (Fin 2) (Fin 2) ℝ) s

/-- Unapplied definitional formula for `circleHlawkaZetaCont`. -/
theorem circleHlawkaZetaCont_def (c : ℝ) :
    circleHlawkaZetaCont c = fun s : ℂ ↦
      (c : ℂ) ^ (2 * s) * Matrix.epsteinZetaCont (1 : Matrix (Fin 2) (Fin 2) ℝ) s := by rfl

/-- Pointwise evaluation formula for `circleHlawkaZetaCont`. -/
@[simp, grind =]
theorem circleHlawkaZetaCont_apply (c : ℝ) (s : ℂ) :
    circleHlawkaZetaCont c s =
      (c : ℂ) ^ (2 * s) * Matrix.epsteinZetaCont (1 : Matrix (Fin 2) (Fin 2) ℝ) s := by rfl

private theorem epsteinZeta_one_eq_hlawkaZeta_unitCircle (s : ℂ) :
    Matrix.epsteinZeta (1 : Matrix (Fin 2) (Fin 2) ℝ) s = hlawkaZeta unitCircleRadius s := by
  rw [Matrix.epsteinZeta_apply, hlawkaZeta_unitCircleRadius,
    ← finTwoNeZeroEquivProdNeZero.symm.tsum_eq fun x : {x : Fin 2 → ℤ // x ≠ 0} ↦
      ((dotProduct (fun i ↦ ((x : Fin 2 → ℤ) i : ℝ)) (Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ)
        fun i ↦ ((x : Fin 2 → ℤ) i : ℝ)) : ℝ) : ℂ) ^ (-s)]
  refine tsum_congr fun p ↦ ?_; dsimp only [finTwoNeZeroEquivProdNeZero, Equiv.coe_fn_symm_mk]
  congr 2; rw [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]; simp [sq]

/-- Agreement of `circleHlawkaZetaCont c s` with `hlawkaZeta (constRadius c hc) s` on `1 < s.re`. -/
theorem circleHlawkaZetaCont_eq_hlawkaZeta {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 1 < s.re) :
    circleHlawkaZetaCont c s = hlawkaZeta (constRadius c hc) s := by
  rw [circleHlawkaZetaCont_apply,
    Matrix.epsteinZetaCont_eq_epsteinZeta Matrix.PosDef.one (by simpa using hs),
    epsteinZeta_one_eq_hlawkaZeta_unitCircle, constRadius_eq_scaleRadius c hc,
    hlawkaZeta_scaleRadius hc]

/-- Holomorphy of `circleHlawkaZetaCont c` on `ℂ \ {1}` (hence also on `ℂ \ {0, 1}`). -/
theorem differentiableAt_circleHlawkaZetaCont {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (circleHlawkaZetaCont c) s := by
  have hc_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (c : ℂ) ^ (2 * z)) s := by
    rw [show (fun z : ℂ ↦ (c : ℂ) ^ (2 * z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (c : ℂ) * (2 * z)) from
      funext fun z ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (2 * z)]
    exact ((differentiableAt_id.const_mul 2).const_mul _).cexp
  exact hc_diff.mul (Matrix.differentiableAt_epsteinZetaCont Matrix.PosDef.one (by simpa using hs))

/-- Value at `s = 0`: `circleHlawkaZetaCont c 0 = -1`. -/
theorem circleHlawkaZetaCont_zero (c : ℝ) : circleHlawkaZetaCont c 0 = -1 := by
  rw [circleHlawkaZetaCont_apply, mul_zero, Complex.cpow_zero, one_mul,
    Matrix.epsteinZetaCont_zero Matrix.PosDef.one]

/-- Simple pole residue of `circleHlawkaZetaCont c` at `s = 1`, equal to `π * c^2`. -/
theorem tendsto_circleHlawkaZetaCont_residue_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℂ ↦ (s - 1) * circleHlawkaZetaCont c s)
      (𝓝[≠] (1 : ℂ)) (𝓝 ((Real.pi : ℂ) * (c : ℂ) ^ 2)) := by
  have hres := Matrix.epsteinZetaCont_residue
    (u := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one
  have h2 : ((2 : ℕ) : ℂ) / 2 = (1 : ℂ) := by norm_num
  rw [h2, Complex.cpow_one, Complex.Gamma_one, Matrix.det_one, Real.sqrt_one,
    Complex.ofReal_one, mul_one, div_one] at hres
  have hlim : Tendsto (fun s : ℂ ↦ (c : ℂ) ^ (2 * s)) (𝓝[≠] (1 : ℂ)) (𝓝 ((c : ℂ) ^ 2)) := by
    have hct : ContinuousAt (fun s : ℂ ↦ (c : ℂ) ^ (2 * s)) 1 := by
      rw [show (fun z : ℂ ↦ (c : ℂ) ^ (2 * z)) =
        fun z : ℂ ↦ Complex.exp (Complex.log (c : ℂ) * (2 * z)) from
        funext fun z ↦ Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (2 * z)]
      exact (continuous_const.mul (continuous_const.mul continuous_id)).cexp.continuousAt
    rw [← show (c : ℂ) ^ (2 * (1 : ℂ)) = (c : ℂ) ^ 2 by
      rw [mul_one, show (2 : ℂ) = ((2 : ℕ) : ℂ) from rfl, Complex.cpow_natCast]]
    exact hct.tendsto.mono_left nhdsWithin_le_nhds
  have hp := hlim.mul hres; rw [mul_comm ((c : ℂ) ^ 2) (Real.pi : ℂ)] at hp
  exact hp.congr fun s ↦ by rw [circleHlawkaZetaCont_apply]; ring

/-- **Proposition 19 (Part 2, Functional Equation for the Circle)**:
`c^(-2s) * Γ(s) * π^(-s) * Z_c(s) = c^(-2(1-s)) * Γ(1-s) * π^(-(1-s)) * Z_c(1-s)`. -/
theorem circleHlawkaZetaCont_functional_equation {c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs₁ : ∀ m : ℕ, s ≠ -(m : ℂ)) (hs₂ : ∀ m : ℕ, 1 - s ≠ -(m : ℂ)) :
    ((c : ℂ) ^ (2 * s))⁻¹ * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * circleHlawkaZetaCont c s =
      ((c : ℂ) ^ (2 * (1 - s)))⁻¹ * Complex.Gamma (1 - s) * (Real.pi : ℂ) ^ (-(1 - s)) *
        circleHlawkaZetaCont c (1 - s) := by
  have h2 : ((2 : ℕ) : ℂ) / 2 = (1 : ℂ) := by norm_num
  have hfe := Matrix.mul_Gamma_mul_epsteinZetaCont_functional_equation
    (u := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosDef.one hs₁ (by simpa only [h2] using hs₂)
  rw [h2, Matrix.det_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, inv_one] at hfe
  have hcancel (z : ℂ) : ((c : ℂ) ^ (2 * z))⁻¹ * Complex.Gamma z * (Real.pi : ℂ) ^ (-z) *
        circleHlawkaZetaCont c z =
      (Real.pi : ℂ) ^ (-z) * Complex.Gamma z *
        Matrix.epsteinZetaCont (1 : Matrix (Fin 2) (Fin 2) ℝ) z := by
    rw [circleHlawkaZetaCont_apply]
    linear_combination (inv_mul_cancel₀ (ofReal_cpow_ne_zero hc (2 * z))) *
      ((Real.pi : ℂ) ^ (-z) * Complex.Gamma z *
        Matrix.epsteinZetaCont (1 : Matrix (Fin 2) (Fin 2) ℝ) z)
  rw [hcancel s, hcancel (1 - s), hfe]

end CircleCase

/-! ### 7. Symmetries of Eisenstein Series, Simplified Formulas, and Zero-Index Erratum -/

section SymmetriesAndSimplifiedFormulas

/-- **Lemma 20 (right-rotation equivariance)**:
`(E^♯.f_q)(g * κ_φ, s) = exp(i * q * φ) * (E^♯.f_q)(g, s)`. -/
theorem sharpRealAnalyticEisensteinOne_mul_rotation (q : ℤ) (g : GL(2, ℝ)⁺) (φ : ℝ) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q
        (g * (↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺)) s =
      Complex.exp (q * φ * Complex.I) * ModularForm.sharpRealAnalyticEisensteinOne q g s := by
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def,
    ModularForm.sharpRealAnalyticEisensteinOne_def,
    ModularForm.sharpRealAnalyticEisenstein_mul_rotation]

/-- **Lemma 20 (at the identity)**: `(E^♯.f_q)(κ_φ, s) = exp(i * q * φ) * (E^♯.f_q)(I, s)`. -/
theorem sharpRealAnalyticEisensteinOne_rotation (q : ℤ) (φ : ℝ) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q
        (↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) s =
      Complex.exp (q * φ * Complex.I) * ModularForm.sharpRealAnalyticEisensteinOne q 1 s := by
  simpa only [one_mul] using sharpRealAnalyticEisensteinOne_mul_rotation q 1 φ s

/-- **Proposition 21 (Part 1)**: `(E^♯.f_q)(I, s) = 0` whenever `q` is odd. -/
theorem sharpRealAnalyticEisensteinOne_eq_zero_of_odd {q : ℤ} (hq : Odd q) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q 1 s = 0 := by
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def]
  exact ModularForm.sharpRealAnalyticEisenstein_eq_zero_of_odd hq _ _ 1

/-- **Proposition 21 (Part 2)**: `(E^♯.f_q)(I, s) = 0` whenever `q % 4 = 2`. -/
theorem sharpRealAnalyticEisensteinOne_eq_zero_of_emod_four_eq_two {q : ℤ} (hq : q % 4 = 2)
    (s : ℂ) : ModularForm.sharpRealAnalyticEisensteinOne q 1 s = 0 := by
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def]
  exact ModularForm.sharpRealAnalyticEisenstein_one_eq_zero_of_not_four_dvd
    (fun ⟨k, hk⟩ ↦ by omega) _ _

/-- Combined vanishing of `(E^♯.f_q)(I, s)` whenever `¬ (4 ∣ q)`. -/
theorem sharpRealAnalyticEisensteinOne_eq_zero_of_not_four_dvd {q : ℤ} (hq : ¬ (4 ∣ q)) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q 1 s = 0 := by
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def]
  exact ModularForm.sharpRealAnalyticEisenstein_one_eq_zero_of_not_four_dvd hq _ _

/-- **Proposition 21 (Part 3a)**: `(E^♯.f_q)(I, s) = (E^♯.f_q)(g, s)` for all `g : SL(2, ℤ)`. -/
theorem sharpRealAnalyticEisensteinOne_SL_eq_one (q : ℤ) (g : SL(2, ℤ)) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q 1 s =
      ModularForm.sharpRealAnalyticEisensteinOne q (↑(g : SL(2, ℝ)) : GL(2, ℝ)⁺) s := by
  rw [ModularForm.sharpRealAnalyticEisensteinOne_def,
    ModularForm.sharpRealAnalyticEisensteinOne_def]
  exact (ModularForm.sharpRealAnalyticEisenstein_SL_eq_one q _ _ g).symm

/-- Quarter-turn matrix `κ_{kπ/2} = S ^ (-k)` inside `SL(2, ℤ)`. -/
def quarterTurnSL (k : ℤ) : SL(2, ℤ) := ModularGroup.S ^ (-k)

/-- Unapplied definitional formula for `quarterTurnSL`. -/
theorem quarterTurnSL_def : quarterTurnSL = fun k : ℤ ↦ ModularGroup.S ^ (-k) := by rfl

/-- Pointwise evaluation formula for `quarterTurnSL`. -/
@[simp, grind =]
theorem quarterTurnSL_apply (k : ℤ) : quarterTurnSL k = ModularGroup.S ^ (-k) := by rfl

/-- The integer matrix `quarterTurnSL k` embeds as `rotation (k * π / 2)` in `GL(2, ℝ)⁺`. -/
theorem coe_quarterTurnSL_eq_rotation (k : ℤ) :
    (↑(quarterTurnSL k : SL(2, ℝ)) : GL(2, ℝ)⁺) =
      (↑(Matrix.SpecialLinearGroup.rotation (k * Real.pi / 2)) : GL(2, ℝ)⁺) := by
  have hSi : (ModularGroup.S⁻¹ : SL(2, ℝ)) = Matrix.SpecialLinearGroup.rotation (Real.pi / 2) := by
    ext i j
    rw [← map_inv, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.S, Matrix.adjugate_fin_two,
        Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hrot (n : ℤ) : (Matrix.SpecialLinearGroup.rotation (Real.pi / 2)) ^ n =
      Matrix.SpecialLinearGroup.rotation (n * Real.pi / 2) := by
    induction n using Int.induction_on with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [zpow_add, zpow_one, ih, ← Matrix.SpecialLinearGroup.rotation_add]
      congr 1; push_cast; ring
    | pred n ih =>
      rw [zpow_sub, zpow_one, ih, mul_inv_eq_iff_eq_mul, ← Matrix.SpecialLinearGroup.rotation_add,
        ← show ((-(n : ℤ) : ℤ) : ℝ) * Real.pi / 2 =
          (((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi / 2) + Real.pi / 2 by push_cast; ring]
  have hSL : (quarterTurnSL k : SL(2, ℝ)) =
      Matrix.SpecialLinearGroup.rotation (k * Real.pi / 2) := by
    rw [quarterTurnSL_apply, zpow_neg, ← inv_zpow, map_zpow, map_inv, hSi, hrot]
  rw [hSL]

/-- **Proposition 21 (Part 3b)**: `(E^♯.f_q)(I, s) = (E^♯.f_q)(κ_{kπ/2}, s)` for all `k : ℤ`. -/
theorem sharpRealAnalyticEisensteinOne_rotation_pi_div_two (q k : ℤ) (s : ℂ) :
    ModularForm.sharpRealAnalyticEisensteinOne q 1 s =
      ModularForm.sharpRealAnalyticEisensteinOne q
        (↑(Matrix.SpecialLinearGroup.rotation (k * Real.pi / 2)) : GL(2, ℝ)⁺) s := by
  rw [← coe_quarterTurnSL_eq_rotation k]
  exact sharpRealAnalyticEisensteinOne_SL_eq_one q (quarterTurnSL k) s

private theorem I_zpow_four_mul (q : ℤ) : Complex.I ^ (4 * q) = 1 := by
  rw [_root_.zpow_mul, show Complex.I ^ (4 : ℤ) = 1 by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]; norm_num [pow_succ], _root_.one_zpow]

/-- Absolute convergence of the simplified four-fold Eisenstein series formula (Corollary 22). -/
theorem summable_norm_eisenstein_simplified (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    {s : ℂ} (hs : 1 < s.re) :
    Summable fun q : ℤ ↦ ‖fourierCoeff (radialPower r (2 * s)) (4 * q) *
        ModularForm.sharpRealAnalyticEisensteinOne (4 * q) 1 s‖ := by
  have hi : Function.Injective fun q : ℤ ↦ (4 : ℤ) * q := fun _ _ h ↦ by dsimp only at h; omega
  refine ((summable_norm_eisenstein_preliminary r hα hH hs).comp_injective hi).congr fun q ↦ ?_
  dsimp only [Function.comp_def]; rw [I_zpow_four_mul, one_mul]

/-- **Corollary 22 (Simplified Eisenstein Series Formula)**: under Theorem 16 hypotheses and
`1 < s.re`, only multiples of `4` survive. -/
theorem hlawkaZeta_eq_eisenstein_simplified (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta r s = ∑' q : ℤ, fourierCoeff (radialPower r (2 * s)) (4 * q) *
        ModularForm.sharpRealAnalyticEisensteinOne (4 * q) 1 s := by
  let F : ℤ → ℂ := fun n ↦ Complex.I ^ n * fourierCoeff (radialPower r (2 * s)) n *
    ModularForm.sharpRealAnalyticEisensteinOne n 1 s
  have hi : Function.Injective (fun q : ℤ ↦ (4 : ℤ) * q) := fun _ _ h ↦ by dsimp only at h; omega
  have hsp : Function.support F ⊆ Set.range (fun q : ℤ ↦ (4 : ℤ) * q) := by
    intro n hn; by_contra hno
    exact hn (by simp [F, sharpRealAnalyticEisensteinOne_eq_zero_of_not_four_dvd
      (fun ⟨q, hq⟩ ↦ hno ⟨q, hq.symm⟩)])
  rw [hlawkaZeta_eq_eisenstein_preliminary r hα hH hs]; change (∑' n : ℤ, F n) = _
  rw [← hi.tsum_eq hsp]; exact tsum_congr fun q ↦ by simp [F, I_zpow_four_mul]

/-- **Corollary 23 (Repaired Simplified Even-Profile Formula)**: starting the sum at `q = 1`
(via `q + 1`), `hlawkaZeta r s` equals the `q = 0` term plus half the sum over `4(q + 1)`. -/
theorem hlawkaZeta_eq_eisenstein_simplified_even (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    (heven : ∀ θ : Real.Angle, (r (-θ) : ℝ) = (r θ : ℝ)) {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta r s = cosineSeriesCoeff (radialPower r (2 * s)) 0 *
          ModularForm.sharpRealAnalyticEisensteinOne 0 1 s +
        (1 / 2 : ℂ) * ∑' q : ℕ, cosineSeriesCoeff (radialPower r (2 * s)) (4 * (q + 1)) *
          (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q + 1) : ℤ) 1 s +
            ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q + 1) : ℤ)) 1 s) := by
  let g : ℤ → ℂ := fun q ↦ fourierCoeff (radialPower r (2 * s)) (4 * q) *
    ModularForm.sharpRealAnalyticEisensteinOne (4 * q) 1 s
  have hev : ∀ θ : Real.Angle, radialPower r (2 * s) (-θ) = radialPower r (2 * s) θ :=
    fun θ ↦ by simp [radialPower_apply, heven θ]
  have hterm (q : ℕ) : g ((q + 1 : ℕ) : ℤ) + g (-((q + 1 : ℕ) : ℤ)) = (1 / 2 : ℂ) *
      (cosineSeriesCoeff (radialPower r (2 * s)) (4 * (q + 1)) *
        (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q + 1) : ℤ) 1 s +
          ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q + 1) : ℤ)) 1 s)) := by
    have hnc : fourierCoeff (radialPower r (2 * s)) (4 * -((q + 1 : ℕ) : ℤ)) =
        fourierCoeff (radialPower r (2 * s)) ((4 * (q + 1) : ℕ) : ℤ) := by
      rw [show (4 : ℤ) * -((q + 1 : ℕ) : ℤ) = -((4 * (q + 1) : ℕ) : ℤ) by push_cast; ring,
        AddCircle.fourierCoeff_neg_of_even hev]
    dsimp only [g]
    rw [hnc, show (4 : ℤ) * ((q + 1 : ℕ) : ℤ) = ((4 * (q + 1) : ℕ) : ℤ) by push_cast; ring,
      cosineSeriesCoeff_of_ne_zero _ (by omega),
      show ((4 * (q + 1) : ℕ) : ℤ) = (4 * (q + 1) : ℤ) by push_cast; ring,
      show (4 : ℤ) * -((q + 1 : ℕ) : ℤ) = -(4 * (q + 1) : ℤ) by push_cast; ring]; ring
  rw [hlawkaZeta_eq_eisenstein_simplified r hα hH hs]; change (∑' q : ℤ, g q) = _
  rw [tsum_int_eq_zero_add_nat (summable_norm_eisenstein_simplified r hα hH hs).of_norm,
    tsum_congr hterm, tsum_mul_left]; simp only [mul_zero, cosineSeriesCoeff_zero]

/-- **Erratum counterexample (Section 4, Corollary 23 zero lower index)**: starting the sum at
`q = 0` as printed gives `2 * hlawkaZeta unitCircleRadius 2 ≠ hlawkaZeta unitCircleRadius 2`
at `s = 2`, since `(hlawkaZeta unitCircleRadius 2).re ≥ 4`. -/
theorem simplified_even_erratum_zero_index :
    let printedRHS : ℂ := cosineSeriesCoeff (radialPower unitCircleRadius (2 * (2 : ℂ))) 0 *
          ModularForm.sharpRealAnalyticEisensteinOne 0 1 2 +
        (1 / 2 : ℂ) * ∑' q : ℕ, cosineSeriesCoeff (radialPower unitCircleRadius (2 * (2 : ℂ)))
            (4 * q) * (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q : ℤ)) 1 2 +
              ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q : ℤ))) 1 2)
    printedRHS = 2 * hlawkaZeta unitCircleRadius 2 ∧
      (4 : ℝ) ≤ (hlawkaZeta unitCircleRadius 2).re ∧
      printedRHS ≠ hlawkaZeta unitCircleRadius 2 := by
  intro printedRHS
  have hs2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hc := hlawkaZeta_constRadius_eq_sharpEisenstein_zero zero_lt_one hs2
  rw [show constRadius 1 zero_lt_one = unitCircleRadius from
    ContinuousMap.ext fun _ ↦ Subtype.ext rfl, Complex.ofReal_one, Complex.one_cpow, one_mul] at hc
  have hsum0 : (∑' q : ℕ, cosineSeriesCoeff (radialPower unitCircleRadius (2 * (2 : ℂ))) (4 * q) *
      (ModularForm.sharpRealAnalyticEisensteinOne (4 * (q : ℤ)) 1 2 +
        ModularForm.sharpRealAnalyticEisensteinOne (-(4 * (q : ℤ))) 1 2)) =
      2 * ModularForm.sharpRealAnalyticEisensteinOne 0 1 2 := by
    rw [tsum_eq_single (0 : ℕ)]
    · rw [mul_zero, hc.1, Nat.cast_zero, mul_zero, neg_zero]; ring
    · intro q hq; rw [hc.2.1 (4 * q) (by omega), zero_mul]
  have hpr : printedRHS = 2 * hlawkaZeta unitCircleRadius 2 := by
    dsimp only [printedRHS]; rw [hc.1, hsum0, hc.2.2]; ring
  have hre : (4 : ℝ) ≤ (hlawkaZeta unitCircleRadius 2).re := by
    rw [hlawkaZeta_eq_tDirichletSeries unitCircleRadius hs2, LSeries.tDirichletSeries_apply]
    have hsm := summable_tDirichletSeries_hlawkaZeta unitCircleRadius hs2
    have hreq := Complex.reCLM.map_tsum hsm
    change (∑' k : ℕ, (aSeq unitCircleRadius k : ℂ) *
      ((tSeq unitCircleRadius k : ℝ) : ℂ) ^ (-(2 * (2 : ℂ)))).re = _ at hreq
    rw [hreq]
    have hle := (Complex.reCLM.summable hsm).le_tsum (0 : ℕ) fun k _ ↦ by
      have ht := tSeq_pos unitCircleRadius k
      rw [show ((tSeq unitCircleRadius k : ℝ) : ℂ) ^ (-(2 * (2 : ℂ))) =
            (((tSeq unitCircleRadius k) ^ (-(4 : ℝ)) : ℝ) : ℂ) by
          rw [show -(2 * (2 : ℂ)) = ((-(4 : ℝ) : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow ht.le],
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg ht.le _)
    have h0 : Complex.reCLM ((aSeq unitCircleRadius 0 : ℂ) *
        ((tSeq unitCircleRadius 0 : ℝ) : ℂ) ^ (-(2 * (2 : ℂ)))) = 4 := by
      simp [aSeq_unitCircleRadius_zero, tSeq_unitCircleRadius_zero]
    linarith
  refine ⟨hpr, hre, fun heq ↦ ?_⟩
  rw [hpr] at heq; have h0 : hlawkaZeta unitCircleRadius 2 = 0 := by linear_combination heq
  linarith [show (hlawkaZeta unitCircleRadius 2).re = 0 by rw [h0]; simp]

end SymmetriesAndSimplifiedFormulas

/-! ### 8. Angular Shifts, Fourier Translation, and Quarter-Turn Invariance -/

section RotationsAndProposition25

/-- Angularly shifted radial profile `r_φ(θ) = r(θ + φ)` on `Real.Angle`. -/
noncomputable def rotateRadius (φ : Real.Angle) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ⟨fun θ ↦ r (θ + φ), r.continuous.comp (continuous_id.add continuous_const)⟩

/-- Unapplied definitional formula for `rotateRadius`. -/
theorem rotateRadius_def (φ : Real.Angle) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    (fun θ : Real.Angle ↦ (rotateRadius φ r θ : ℝ)) = fun θ ↦ (r (θ + φ) : ℝ) := by rfl

/-- Pointwise evaluation formula for `rotateRadius`. -/
@[simp, grind =]
theorem rotateRadius_apply (φ : Real.Angle) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (θ : Real.Angle) :
    (rotateRadius φ r θ : ℝ) = (r (θ + φ) : ℝ) := by rfl

/-- **Lemma 24 (Fourier shift on `Real.Angle`)**: translating `f` by `+ φ` multiplies its `q`-th
Fourier coefficient by `exp (q * φ * I)`. -/
theorem fourierCoeff_translate (f : Real.Angle → ℂ) (φ : ℝ) (q : ℤ) :
    fourierCoeff (fun θ : Real.Angle ↦ f (θ + (φ : Real.Angle))) q =
      Complex.exp (q * φ * Complex.I) * fourierCoeff f q := by
  let g : AddCircle (2 * Real.pi) → ℂ := f
  let y : AddCircle (2 * Real.pi) := (φ : AddCircle (2 * Real.pi))
  change fourierCoeff (T := 2 * Real.pi) (fun θ : AddCircle (2 * Real.pi) ↦ g (θ + y)) q = _
  rw [AddCircle.fourierCoeff_comp_add_right g y q, smul_eq_mul]
  congr 1; exact fourier_coe_angle q φ

/-- **Proposition 25 (Part 1, Rotated Eisenstein Formula)**: rotating `r` by `φ : ℝ` corresponds
to evaluating `(E^♯.f_{4q})` at `κ_φ`. -/
theorem hlawkaZeta_rotateRadius_eq_eisenstein (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {C α : ℝ}
    (hα : 1 / 2 < α) (hH : ∀ x y : Real.Angle, |(r x : ℝ) - (r y : ℝ)| ≤ C * dist x y ^ α)
    (φ : ℝ) {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta (rotateRadius (φ : Real.Angle) r) s =
      ∑' q : ℤ, fourierCoeff (radialPower r (2 * s)) (4 * q) *
        ModularForm.sharpRealAnalyticEisensteinOne (4 * q)
          (↑(Matrix.SpecialLinearGroup.rotation φ) : GL(2, ℝ)⁺) s := by
  have hHr : ∀ x y : Real.Angle,
      |(rotateRadius (φ : Real.Angle) r x : ℝ) - (rotateRadius (φ : Real.Angle) r y : ℝ)| ≤
        C * dist x y ^ α := fun x y ↦ by
    rw [rotateRadius_apply, rotateRadius_apply, ← dist_add_right x y (φ : Real.Angle)]
    exact hH (x + (φ : Real.Angle)) (y + (φ : Real.Angle))
  rw [hlawkaZeta_eq_eisenstein_simplified (rotateRadius (φ : Real.Angle) r) hα hHr hs]
  refine tsum_congr fun q ↦ ?_
  rw [show radialPower (rotateRadius (φ : Real.Angle) r) (2 * s) =
      fun θ : Real.Angle ↦ radialPower r (2 * s) (θ + (φ : Real.Angle)) from
      funext fun _ ↦ by simp [radialPower_apply, rotateRadius_apply],
    fourierCoeff_translate, sharpRealAnalyticEisensteinOne_rotation]; ring

private def quarterTurnLatticeEquiv :
    {p : ℤ × ℤ // p ≠ 0} ≃ {p : ℤ × ℤ // p ≠ 0} where
  toFun p := ⟨(-p.1.2, p.1.1), fun h ↦ p.2 <| Prod.ext (congr_arg Prod.snd h)
    (neg_eq_zero.mp (congr_arg Prod.fst h))⟩
  invFun p := ⟨(p.1.2, -p.1.1), fun h ↦ p.2 <| Prod.ext (neg_eq_zero.mp (congr_arg Prod.snd h))
    (congr_arg Prod.fst h)⟩
  left_inv _ := Subtype.ext <| Prod.ext (by simp) (by simp)
  right_inv _ := Subtype.ext <| Prod.ext (by simp) (by simp)

private theorem polarAngle2_quarterTurnLattice {p : ℤ × ℤ} (hp : p ≠ 0) :
    polarAngle2 (latticeVec (-p.2, p.1)) =
      polarAngle2 (latticeVec p) + ((Real.pi / 2 : ℝ) : Real.Angle) := by
  have hz : (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) ≠ 0 := fun h0 ↦ hp <|
    Prod.ext (Int.cast_eq_zero.mp (congr_arg Complex.re h0))
      (Int.cast_eq_zero.mp (congr_arg Complex.im h0))
  have hm : (⟨((-p.2 : ℤ) : ℝ), (p.1 : ℝ)⟩ : ℂ) =
      Complex.I * (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ) := by apply Complex.ext <;> simp
  rw [polarAngle2_def, polarAngle2_def]; simp only [latticeVec_apply_zero, latticeVec_apply_one, hm]
  rw [Complex.arg_mul_coe_angle Complex.I_ne_zero hz, Complex.arg_I, add_comm]

private theorem hlawkaZeta_rotateRadius_pi_div_two (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (s : ℂ) :
    hlawkaZeta (rotateRadius ((Real.pi / 2 : ℝ) : Real.Angle) r) s = hlawkaZeta r s := by
  rw [hlawkaZeta_eq_polar_tsum, hlawkaZeta_eq_polar_tsum, ← quarterTurnLatticeEquiv.symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_; dsimp only [quarterTurnLatticeEquiv, Equiv.coe_fn_symm_mk]
  have ha : polarAngle2 (latticeVec (p.1.2, -p.1.1)) + ((Real.pi / 2 : ℝ) : Real.Angle) =
      polarAngle2 (latticeVec p.1) := by
    simpa only [neg_neg] using (polarAngle2_quarterTurnLattice (p := (p.1.2, -p.1.1))
      (quarterTurnLatticeEquiv.symm p).2).symm
  rw [rotateRadius_apply, ha]; congr 2; push_cast; ring

/-- **Proposition 25 (Part 2, Quarter-Turn Invariance)**: for every `k : ℤ`, every continuous
positive profile `r`, and every `s : ℂ`, rotating `r` by `k * π / 2` leaves `hlawkaZeta r s`
unchanged. -/
theorem hlawkaZeta_rotateRadius_quarterTurn (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (k : ℤ) (s : ℂ) :
    hlawkaZeta (rotateRadius ((k * Real.pi / 2 : ℝ) : Real.Angle) r) s = hlawkaZeta r s := by
  have hcomp (a b : ℝ) : rotateRadius (((a + b : ℝ) : Real.Angle)) r =
      rotateRadius (a : Real.Angle) (rotateRadius (b : Real.Angle) r) := by
    ext θ; simp [rotateRadius_apply, Real.Angle.coe_add, add_assoc]
  induction k using Int.induction_on with
  | zero => exact congrArg (fun x ↦ hlawkaZeta x s) (by ext θ; simp [rotateRadius_apply])
  | succ n ih =>
    rw [show ((((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi / 2 : ℝ) =
        Real.pi / 2 + ((n : ℤ) : ℝ) * Real.pi / 2 by push_cast; ring,
      hcomp, hlawkaZeta_rotateRadius_pi_div_two, ih]
  | pred n ih =>
    rw [← ih, show (((-(n : ℤ) : ℤ) : ℝ) * Real.pi / 2 : ℝ) =
        Real.pi / 2 + (((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi / 2) by push_cast; ring,
      hcomp, hlawkaZeta_rotateRadius_pi_div_two]

end RotationsAndProposition25

end Papers.arxiv_1810_00382
