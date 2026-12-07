module

public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.Basic
public import PaperLib.NumberTheory.ModularForms.RealAnalyticEisenstein.FunctionalEquation
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_1810_00382.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v2 (2018-09-30), https://arxiv.org/abs/1810.00382v2.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# $\mathrm{GL}(2, \mathbb{R})$ Action, Cartan Decomposition, and Eisenstein Functional Equation

This module formalizes the second half of Section 4 ("Action of $\mathrm{GL}(2, \mathbb{R})$ on
Functions" and "Functional Equation for the Eisenstein Series in Question") and the open
conjectures in Sections 4 and 7 of Michael Montoro's *The Hlawka Zeta Function as a Respectable
Object* (`arXiv:1810.00382v2`), using standard Lean axioms only.

## Main declarations

- `Papers.arxiv_1810_00382.polarMap`, `Papers.arxiv_1810_00382.polarHomeomorph`: planar polar
  map $X(c, \varphi)$ and homeomorphism onto punctured Euclidean 2-space.
- `Papers.arxiv_1810_00382.gl2Action`, `Papers.arxiv_1810_00382.gl2AngleMap`,
  `Papers.arxiv_1810_00382.gl2AngleDiffeomorph`, `Papers.arxiv_1810_00382.gl2AngleMap_comp`:
  linear $\mathrm{GL}(2, \mathbb{R})$ action, circle diffeomorphism $\theta_{g,\gamma}$, and
  composition law.
- `Papers.arxiv_1810_00382.gl2ActRadius`, `Papers.arxiv_1810_00382.existsUnique_gl2ActRadius`,
  `Papers.arxiv_1810_00382.instMulActionGL2Radius`,
  `Papers.arxiv_1810_00382.starDomain_gl2ActRadius`: $\mathrm{GL}(2, \mathbb{R})$ action on
  continuous positive radial profiles and star-domain covariance.
- `Papers.arxiv_1810_00382.rotGL`, `Papers.arxiv_1810_00382.scalarGL`,
  `Papers.arxiv_1810_00382.diagGL`, `Papers.arxiv_1810_00382.gl2ActRadius_rotGL`,
  `Papers.arxiv_1810_00382.gl2ActRadius_diagGL_one`: rotation, scalar, and diagonal stretch
  actions.
- `Papers.arxiv_1810_00382.cartan_decomposition_GLPos`,
  `Papers.arxiv_1810_00382.cartan_doubleCoset_GLPos`,
  `Papers.arxiv_1810_00382.cartan_decomposition_GL`,
  `Papers.arxiv_1810_00382.cartan_doubleCoset_GL`: Cartan decomposition and double-coset
  uniqueness for $(\mathrm{GL}(2, \mathbb{R})^+, \mathrm{SO}(2, \mathbb{R}))$ and
  $(\mathrm{GL}(2, \mathbb{R}), \mathrm{O}(2, \mathbb{R}))$.
- `Papers.arxiv_1810_00382.gammaInftyFullSL`,
  `Papers.arxiv_1810_00382.eisensteinFullParabolic`,
  `Papers.arxiv_1810_00382.eisensteinFullParabolic_eq_realAnalyticEisenstein`,
  `Papers.arxiv_1810_00382.sharpEisenstein_functional_equation`: full parabolic Eisenstein
  series bridge and Gamma-ratio functional equation.
- `Papers.arxiv_1810_00382.gl2StabilizerConjecture`,
  `Papers.arxiv_1810_00382.c1OrbitConjecture`: open conjectures on $\mathrm{GL}(2, \mathbb{R})$
  stabilizers and $C^1$ orbits of Hlawka zeta fibers.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 4 second half (lines 595–762):
  - Polar map $X$, angle $\theta$, observations (1)–(3) (lines 597–611): `polarMap`,
    `polarAngle2_polarMap`, `polarMap_polarAngle2`, `polarHomeomorph`, `gl2Action`,
    `polarAngle2_gl2Action_eq_iff`, `gl2AngleMap`, `gl2AngleMap_eq_unitCircle`.
  - Lemma 26 & Lemma 27 (lines 613–632): `contMDiff_gl2AngleMap`, `gl2AngleDiffeomorph`,
    `gl2AngleHomeomorph`, `gl2AngleMap_comp`, `gl2AngleMap_one`.
  - Proposition 28 & explicit actions (lines 594, 635–650, 681–695): `gl2ActRadius`,
    `existsUnique_gl2ActRadius`, `gl2ActRadius_one`, `gl2ActRadius_mul`, `instMulActionGL2Radius`,
    `starDomain_gl2ActRadius`, `rotGL`, `gl2AngleMap_rotGL`, `gl2ActRadius_rotGL`,
    `rotGL_erratum_nonconst`, `scalarGL`, `gl2ActRadius_scalarGL`, `diagGL`,
    `gl2AngleMap_diagGL_one_coe_pos`, `gl2AngleMap_diagGL_one_coe_neg`, `gl2ActRadius_diagGL_one`,
    `gl2ActRadius_diagGL_one_unitCircle`, `gl2ActRadius_diagGL_one_arctan_pos`,
    `gl2ActRadius_diagGL_one_arctan_neg`.
  - Proposition 29 & factorization (lines 654–681): `diagMat`, `cartan_decomposition_GLPos`,
    `cartan_doubleCoset_GLPos`, `cartan_factorization_GLPos`, `cartan_decomposition_GL`,
    `cartan_doubleCoset_GL`.
  - Conjecture 30, Definition 31, & Theorem 32 / Eq. (7) (lines 698–761):
    `gl2StabilizerConjecture`, `upperTriPosGL`, `realAnalyticChar_upperTriPosGL_mul`,
    `gammaInftyFullSL`, `eisensteinFullParabolic`,
    `eisensteinFullParabolic_eq_realAnalyticEisenstein`, `sharpEisenstein_functional_equation`,
    `sharpEisenstein_zero_functional_equation`.
- `HlawkaZetaFunction.tex`, Section 7 (lines 964–966):
  - Conjecture 41: `c1OrbitConjecture`.

See `README.md` (`## Formalization Notes`) for the rotation sign and action note at line 650
(`rotGL_erratum_nonconst`).
-/

public section

open Complex Filter Matrix Topology
open scoped ContDiff Manifold MatrixGroups Pointwise Real

namespace Papers.arxiv_1810_00382

local instance instFactTwoPiPosGroupAction : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Polar Parametrization, $\mathrm{GL}(2, \mathbb{R})$ Angle Map, and Diffeomorphism -/

section PolarAndAngleMap

/-- Planar polar parametrization $X(c, \varphi) = (c \cos \varphi, c \sin \varphi)$. -/
@[expose] noncomputable def polarMap (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c.1 * Real.Angle.cos φ, c.1 * Real.Angle.sin φ]
/-- Definitional unfolding of `polarMap`. -/
theorem polarMap_def (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    polarMap c φ = WithLp.toLp 2 ![c.1 * Real.Angle.cos φ, c.1 * Real.Angle.sin φ] := rfl
/-- First coordinate of `polarMap c φ`. -/
@[simp, grind =] theorem polarMap_apply_zero (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    polarMap c φ 0 = c.1 * Real.Angle.cos φ := rfl
/-- Second coordinate of `polarMap c φ`. -/
@[simp, grind =] theorem polarMap_apply_one (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    polarMap c φ 1 = c.1 * Real.Angle.sin φ := rfl
/-- Squared Euclidean norm of `polarMap c φ`. -/
theorem norm_polarMap_sq (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    ‖polarMap c φ‖ ^ 2 = c.1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [polarMap_apply_zero,
    polarMap_apply_one]; linear_combination c.1 ^ 2 * Real.Angle.cos_sq_add_sin_sq φ
/-- Euclidean norm of `polarMap c φ` equals `c`. -/
@[simp] theorem norm_polarMap (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) : ‖polarMap c φ‖ = c.1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_polarMap_sq, Real.sqrt_sq c.2.le]
/-- For every `c > 0` and `φ`, `polarMap c φ` is nonzero. -/
theorem polarMap_ne_zero (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) : polarMap c φ ≠ 0 :=
  fun h0 ↦ c.2.ne' (by simpa [h0] using (norm_polarMap c φ).symm)
/-- Scaling `polarMap c φ` by `t > 0` scales the radial coordinate by `t`. -/
theorem smul_polarMap {t : ℝ} (ht : 0 < t) (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    t • polarMap c φ = polarMap ⟨t * c.1, mul_pos ht c.2⟩ φ := by
  ext i; fin_cases i <;> simp [mul_assoc]
/-- **Observation (1)**: `polarAngle2` undoes `polarMap` on the angular coordinate. -/
@[simp] theorem polarAngle2_polarMap (c : Set.Ioi (0 : ℝ)) (φ : Real.Angle) :
    polarAngle2 (polarMap c φ) = φ := by
  have hc : (⟨polarMap c φ 0, polarMap c φ 1⟩ : ℂ) =
      (c.1 : ℂ) * ((Real.Angle.cos φ : ℂ) + (Real.Angle.sin φ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp
  rw [polarAngle2_def, hc]; exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle c.2 φ
/-- **Observation (2a)**: `polarAngle2` is surjective onto `Real.Angle` on punctured 2-space. -/
theorem polarAngle2_surjective :
    Function.Surjective (fun v : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} ↦ polarAngle2 v.1) :=
  fun φ ↦ ⟨⟨polarMap ⟨1, zero_lt_one⟩ φ, polarMap_ne_zero _ φ⟩, polarAngle2_polarMap _ φ⟩
/-- **Observation (2b)**: Nonzero vectors in `ℝ²` are reconstructed from norm and `polarAngle2`. -/
theorem polarMap_polarAngle2 {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    polarMap ⟨‖v‖, norm_pos_iff.mpr hv⟩ (polarAngle2 v) = v := by
  ext i; fin_cases i; exacts [norm_mul_cos_polarAngle2 v, norm_mul_sin_polarAngle2 v]
/-- Continuity of `polarMap` on `Set.Ioi (0 : ℝ) × Real.Angle`. -/
theorem continuous_polarMap :
    Continuous (fun p : Set.Ioi (0 : ℝ) × Real.Angle ↦ polarMap p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fin_cases i
  · exact (continuous_subtype_val.comp continuous_fst).mul (Real.Angle.continuous_cos.comp
      continuous_snd)
  · exact (continuous_subtype_val.comp continuous_fst).mul (Real.Angle.continuous_sin.comp
      continuous_snd)
/-- **Observation (2c)**: Homeomorphism `(0, ∞) × ℝ/2πℤ ≃ₜ ℝ² \ {0}` via `polarMap`. -/
noncomputable def polarHomeomorph :
    (Set.Ioi (0 : ℝ) × Real.Angle) ≃ₜ {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0} where
  toFun p := ⟨polarMap p.1 p.2, polarMap_ne_zero p.1 p.2⟩
  invFun v := (⟨‖v.1‖, norm_pos_iff.mpr v.2⟩, polarAngle2 v.1)
  left_inv p := by ext <;> simp
  right_inv v := Subtype.ext (polarMap_polarAngle2 v.2)
  continuous_toFun := continuous_polarMap.subtype_mk _
  continuous_invFun := Continuous.prodMk ((continuous_norm.comp
    continuous_subtype_val).subtype_mk _) (continuous_iff_continuousAt.mpr fun v ↦
    (continuousAt_polarAngle2 v.2).comp continuous_subtype_val.continuousAt)
/-- Linear action of `GL (Fin 2) ℝ` on `EuclideanSpace ℝ (Fin 2)` by matrix-vector product. -/
@[expose] def gl2Action (g : GL (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (g.1 *ᵥ v.ofLp)
/-- Definitional unfolding of `gl2Action`. -/
theorem gl2Action_def (g : GL (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    gl2Action g v = WithLp.toLp 2 (g.1 *ᵥ v.ofLp) := rfl
/-- Coordinate formula for `gl2Action`. -/
@[simp, grind =] theorem gl2Action_apply (g : GL (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : gl2Action g v i = (g.1 *ᵥ v.ofLp) i := rfl
/-- Identity action law `gl2Action 1 v = v`. -/
@[simp] theorem gl2Action_one (v : EuclideanSpace ℝ (Fin 2)) : gl2Action 1 v = v := by
  ext i; simp [gl2Action_apply]
/-- Associativity law `gl2Action (g * h) v = gl2Action g (gl2Action h v)`. -/
theorem gl2Action_mul (g h : GL (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    gl2Action (g * h) v = gl2Action g (gl2Action h v) := by
  rw [gl2Action_def, gl2Action_def, gl2Action_def]; simp [Matrix.mulVec_mulVec]
/-- Zero preservation `gl2Action g 0 = 0`. -/
@[simp] theorem gl2Action_zero (g : GL (Fin 2) ℝ) : gl2Action g 0 = 0 := by
  ext i; simp [gl2Action_apply]
/-- Scalar linearity `gl2Action g (t • v) = t • gl2Action g v`. -/
theorem gl2Action_smul (g : GL (Fin 2) ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    gl2Action g (t • v) = t • gl2Action g v := by
  ext i; simp [gl2Action_apply, Matrix.mulVec_smul]
/-- Left-inverse cancellation `gl2Action g⁻¹ (gl2Action g v) = v`. -/
@[simp] theorem gl2Action_inv_self (g : GL (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    gl2Action g⁻¹ (gl2Action g v) = v := by rw [← gl2Action_mul, inv_mul_cancel, gl2Action_one]
/-- Right-inverse cancellation `gl2Action g (gl2Action g⁻¹ v) = v`. -/
@[simp] theorem gl2Action_self_inv (g : GL (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    gl2Action g (gl2Action g⁻¹ v) = v := by rw [← gl2Action_mul, mul_inv_cancel, gl2Action_one]
/-- Invertibility preserves nonzero vectors: `gl2Action g v ≠ 0` iff `v ≠ 0`. -/
@[simp] theorem gl2Action_ne_zero_iff (g : GL (Fin 2) ℝ) {v : EuclideanSpace ℝ (Fin 2)} :
    gl2Action g v ≠ 0 ↔ v ≠ 0 :=
  ⟨fun h hv ↦ h (hv ▸ gl2Action_zero g),
   fun hv h ↦ hv (by rw [← gl2Action_inv_self g v, h, gl2Action_zero])⟩
/-- For nonzero `v`, `gl2Action g v ≠ 0`. -/
theorem gl2Action_ne_zero (g : GL (Fin 2) ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    gl2Action g v ≠ 0 := (gl2Action_ne_zero_iff g).mpr hv
/-- Continuity of `v ↦ gl2Action g v`. -/
theorem continuous_gl2Action (g : GL (Fin 2) ℝ) : Continuous (gl2Action g) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
    (continuous_const.mul (PiLp.continuous_apply 2 _ 1))
private theorem eq_pos_smul_of_polarAngle2_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) (hθ : polarAngle2 v = polarAngle2 u) : v = (‖v‖ / ‖u‖) • u := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ht_pos : 0 < ‖v‖ / ‖u‖ := div_pos (norm_pos_iff.mpr hv) hu_pos
  calc v = polarMap ⟨‖v‖, norm_pos_iff.mpr hv⟩ (polarAngle2 u) := by
        rw [← hθ, polarMap_polarAngle2 hv]
    _ = (‖v‖ / ‖u‖) • polarMap ⟨‖u‖, hu_pos⟩ (polarAngle2 u) := by
        rw [smul_polarMap ht_pos]; congr 1; ext; exact (div_mul_cancel₀ ‖v‖ hu_pos.ne').symm
    _ = (‖v‖ / ‖u‖) • u := by rw [polarMap_polarAngle2 hu]
/-- **Observation (3)**: `polarAngle2 v = polarAngle2 u` iff `polarAngle2 (gl2Action g v) =
polarAngle2 (gl2Action g u)` for nonzero `u, v`. -/
theorem polarAngle2_gl2Action_eq_iff (g : GL (Fin 2) ℝ) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    polarAngle2 v = polarAngle2 u ↔
      polarAngle2 (gl2Action g v) = polarAngle2 (gl2Action g u) := by
  have fwd : ∀ (h : GL (Fin 2) ℝ) {a b : EuclideanSpace ℝ (Fin 2)}, a ≠ 0 → b ≠ 0 →
      polarAngle2 b = polarAngle2 a → polarAngle2 (gl2Action h b) = polarAngle2 (gl2Action h a) :=
    fun h _ _ ha hb hab ↦ by rw [eq_pos_smul_of_polarAngle2_eq ha hb hab, gl2Action_smul,
      polarAngle2_smul_pos (div_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr ha))]
  exact ⟨fwd g hu hv, fun h ↦ by
    simpa using fwd g⁻¹ (gl2Action_ne_zero g hu) (gl2Action_ne_zero g hv) h⟩

/-- Induced angular map $\theta_{g,\gamma}(\varphi) = \theta(g X(\gamma(\varphi), \varphi))$. -/
@[expose] noncomputable def gl2AngleMap (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (φ : Real.Angle) : Real.Angle :=
  polarAngle2 (gl2Action g (polarMap (γ φ) φ))
/-- Definitional unfolding of `gl2AngleMap` as a function of `φ`. -/
theorem gl2AngleMap_def (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    gl2AngleMap g γ = fun φ ↦ polarAngle2 (gl2Action g (polarMap (γ φ) φ)) := rfl
/-- Pointwise evaluation formula for `gl2AngleMap`. -/
theorem gl2AngleMap_apply (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (φ : Real.Angle) :
    gl2AngleMap g γ φ = polarAngle2 (gl2Action g (polarMap (γ φ) φ)) := rfl
/-- `gl2AngleMap g γ` is independent of the positive radial profile `γ`:
$\theta_{g,\gamma} = \theta_{g,1}$. -/
theorem gl2AngleMap_eq_unitCircle (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    gl2AngleMap g γ = gl2AngleMap g unitCircleRadius := by
  ext φ
  have hsmul : polarMap (γ φ) φ = (γ φ).1 • polarMap (unitCircleRadius φ) φ := by
    rw [smul_polarMap (γ φ).2]; congr 1; ext; simp [unitCircleRadius_apply]
  rw [gl2AngleMap_apply, gl2AngleMap_apply, hsmul, gl2Action_smul, polarAngle2_smul_pos (γ φ).2]
/-- Identity law $\theta_{I, \gamma}(\varphi) = \varphi$. -/
@[simp] theorem gl2AngleMap_one (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) (φ : Real.Angle) :
    gl2AngleMap 1 γ φ = φ := by rw [gl2AngleMap_apply, gl2Action_one, polarAngle2_polarMap]
/-- **Lemma 27**: Composition law $\theta_{g,1} \circ \theta_{h,1} = \theta_{gh,1}$. -/
theorem gl2AngleMap_comp (g h : GL (Fin 2) ℝ) :
    gl2AngleMap g unitCircleRadius ∘ gl2AngleMap h unitCircleRadius =
      gl2AngleMap (g * h) unitCircleRadius := by
  ext φ; simp only [Function.comp_apply, gl2AngleMap_apply]
  set v := gl2Action h (polarMap (unitCircleRadius φ) φ)
  have hv : v ≠ 0 := gl2Action_ne_zero h (polarMap_ne_zero _ φ)
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsmul : v = ‖v‖ • polarMap (unitCircleRadius (polarAngle2 v)) (polarAngle2 v) := by
    calc v = polarMap ⟨‖v‖, hpos⟩ (polarAngle2 v) := (polarMap_polarAngle2 hv).symm
      _ = ‖v‖ • polarMap (unitCircleRadius (polarAngle2 v)) (polarAngle2 v) := by
          rw [smul_polarMap hpos]; congr 1; ext; simp [unitCircleRadius_apply]
  rw [gl2Action_mul, show gl2Action h (polarMap (unitCircleRadius φ) φ) = v from rfl,
    congr_arg (gl2Action g) hsmul, gl2Action_smul, polarAngle2_smul_pos hpos]
/-- Pointwise form of Lemma 27. -/
theorem gl2AngleMap_comp_apply (g h : GL (Fin 2) ℝ) (φ : Real.Angle) :
    gl2AngleMap g unitCircleRadius (gl2AngleMap h unitCircleRadius φ) =
      gl2AngleMap (g * h) unitCircleRadius φ := congr_fun (gl2AngleMap_comp g h) φ
/-- Left inverse law $\theta_{g^{-1}, 1}(\theta_{g, 1}(\varphi)) = \varphi$. -/
@[simp] theorem gl2AngleMap_inv_comp_apply (g : GL (Fin 2) ℝ) (φ : Real.Angle) :
    gl2AngleMap g⁻¹ unitCircleRadius (gl2AngleMap g unitCircleRadius φ) = φ := by
  rw [gl2AngleMap_comp_apply, inv_mul_cancel, gl2AngleMap_one]
/-- Right inverse law $\theta_{g, 1}(\theta_{g^{-1}, 1}(\varphi)) = \varphi$. -/
@[simp] theorem gl2AngleMap_comp_inv_apply (g : GL (Fin 2) ℝ) (φ : Real.Angle) :
    gl2AngleMap g unitCircleRadius (gl2AngleMap g⁻¹ unitCircleRadius φ) = φ := by
  rw [gl2AngleMap_comp_apply, mul_inv_cancel, gl2AngleMap_one]
private noncomputable def gl2ComplexRay (g : GL (Fin 2) ℝ) (t : ℝ) : ℂ :=
  ((g.1 0 0 * Real.cos t + g.1 0 1 * Real.sin t : ℝ) : ℂ) +
    ((g.1 1 0 * Real.cos t + g.1 1 1 * Real.sin t : ℝ) : ℂ) * Complex.I
private theorem gl2ComplexRay_eq_mk (g : GL (Fin 2) ℝ) (t : ℝ) :
    gl2ComplexRay g t =
      ⟨(gl2Action g (polarMap (unitCircleRadius (t : Real.Angle)) (t : Real.Angle))) 0,
        (gl2Action g (polarMap (unitCircleRadius (t : Real.Angle)) (t : Real.Angle))) 1⟩ := by
  have hcos : Real.Angle.cos (t : Real.Angle) = Real.cos t := Real.Angle.cos_coe t
  have hsin : Real.Angle.sin (t : Real.Angle) = Real.sin t := Real.Angle.sin_coe t
  apply Complex.ext <;>
    simp only [gl2ComplexRay, gl2Action_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      polarMap_apply_zero, polarMap_apply_one, unitCircleRadius_apply, one_mul, hcos, hsin,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_add]
private theorem gl2ComplexRay_ne_zero (g : GL (Fin 2) ℝ) (t : ℝ) : gl2ComplexRay g t ≠ 0 := by
  rw [gl2ComplexRay_eq_mk]; intro h0
  apply gl2Action_ne_zero g (polarMap_ne_zero (unitCircleRadius (t : Real.Angle)) (t : Real.Angle))
  ext i; fin_cases i; exacts [congr_arg Complex.re h0, congr_arg Complex.im h0]
private theorem contDiff_gl2ComplexRay (g : GL (Fin 2) ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (gl2ComplexRay g) :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).add
    (contDiff_const.mul Real.contDiff_sin))).add ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin))).mul
    contDiff_const)
private theorem gl2AngleMap_comp_coe (g : GL (Fin 2) ℝ) (t : ℝ) :
    gl2AngleMap g unitCircleRadius (t : Real.Angle) =
      ((Complex.arg (gl2ComplexRay g t) : ℝ) : Real.Angle) := by
  rw [gl2AngleMap_apply, polarAngle2_def, gl2ComplexRay_eq_mk]
/-- Smoothness (`C^∞`) of `gl2AngleMap g γ` on `AddCircle (2 * Real.pi)` (`Real.Angle`). -/
theorem contMDiff_gl2AngleMap (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    ContMDiff (M := AddCircle (2 * Real.pi)) (M' := AddCircle (2 * Real.pi)) 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun φ : AddCircle (2 * Real.pi) ↦ (gl2AngleMap g γ φ : AddCircle (2 * Real.pi))) := by
  rw [gl2AngleMap_eq_unitCircle g γ]
  let F : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) := gl2AngleMap g unitCircleRadius
  change ContMDiff (M := AddCircle (2 * Real.pi)) (M' := AddCircle (2 * Real.pi)) 𝓘(ℝ) 𝓘(ℝ) ∞ F
  rw [← (AddCircle.isLocalDiffeomorph_coe (2 * Real.pi) ∞).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl, ← contMDiffOn_univ]
  intro t _; refine ContMDiffAt.contMDiffWithinAt ?_
  have hF : ContDiff ℝ ∞ (gl2ComplexRay g) := contDiff_gl2ComplexRay g
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane (gl2ComplexRay_ne_zero g t) with hslit | hns
  · exact ((AddCircle.contMDiff_coe (2 * Real.pi) ∞).contMDiffAt.comp t
      ((Complex.contDiffAt_arg hslit).comp t hF.contDiffAt).contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ gl2AngleMap_comp_coe g s)
  · refine ((AddCircle.contMDiff_coe (2 * Real.pi) ∞).contMDiffAt.comp t
      (((Complex.contDiffAt_arg hns).comp t hF.neg.contDiffAt).add
        (contDiffAt_const (c := Real.pi))).contMDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    change F (s : Real.Angle) = ((Complex.arg (-gl2ComplexRay g s) + Real.pi : ℝ) : Real.Angle)
    dsimp only [F]; rw [gl2AngleMap_comp_coe g s, Real.Angle.coe_add]
    have harg := Complex.arg_neg_coe_angle (neg_ne_zero.mpr (gl2ComplexRay_ne_zero g s))
    rwa [neg_neg] at harg
/-- **Lemma 26**: $\theta_{g,\gamma}$ is a smooth (`C^∞`) diffeomorphism of `Real.Angle`. -/
@[expose] noncomputable def gl2AngleDiffeomorph (g : GL (Fin 2) ℝ)
    (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    AddCircle (2 * Real.pi) ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (2 * Real.pi) where
  toFun := gl2AngleMap g γ
  invFun := gl2AngleMap g⁻¹ unitCircleRadius
  left_inv φ := by rw [gl2AngleMap_eq_unitCircle g γ]; exact gl2AngleMap_inv_comp_apply g φ
  right_inv φ := by rw [gl2AngleMap_eq_unitCircle g γ]; exact gl2AngleMap_comp_inv_apply g φ
  contMDiff_toFun := contMDiff_gl2AngleMap g γ
  contMDiff_invFun := contMDiff_gl2AngleMap g⁻¹ unitCircleRadius
/-- Underlying forward function of `gl2AngleDiffeomorph`. -/
@[simp] theorem gl2AngleDiffeomorph_apply (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (φ : Real.Angle) : gl2AngleDiffeomorph g γ φ = gl2AngleMap g γ φ := rfl
/-- Underlying inverse function of `gl2AngleDiffeomorph`. -/
@[simp] theorem gl2AngleDiffeomorph_symm_apply (g : GL (Fin 2) ℝ)
    (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) (φ : Real.Angle) :
    (gl2AngleDiffeomorph g γ).symm φ = gl2AngleMap g⁻¹ unitCircleRadius φ := rfl
/-- Underlying homeomorphism of `gl2AngleDiffeomorph` on `Real.Angle`. -/
noncomputable def gl2AngleHomeomorph (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    Real.Angle ≃ₜ Real.Angle := (gl2AngleDiffeomorph g γ).toHomeomorph
/-- Continuity of `gl2AngleMap g γ` on `Real.Angle`. -/
theorem continuous_gl2AngleMap (g : GL (Fin 2) ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    Continuous (gl2AngleMap g γ) := (gl2AngleDiffeomorph g γ).continuous

end PolarAndAngleMap

/-! ### 2. Group Action of $\mathrm{GL}(2, \mathbb{R})$ on Radial Profiles (Proposition 28) -/

section GroupActionOnProfiles

/-- Action $(g \cdot r)(\psi) = \|g X(r(\theta_{g^{-1}}(\psi)), \theta_{g^{-1}}(\psi))\|$ of
$g \in \mathrm{GL}(2, \mathbb{R})$ on $C(\mathbb{R}/2\pi\mathbb{Z}, (0, \infty))$. -/
@[expose] noncomputable def gl2ActRadius (g : GL (Fin 2) ℝ)
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    C(Real.Angle, Set.Ioi (0 : ℝ)) where
  toFun ψ := ⟨‖gl2Action g (polarMap (r (gl2AngleMap g⁻¹ unitCircleRadius ψ))
      (gl2AngleMap g⁻¹ unitCircleRadius ψ))‖,
    norm_pos_iff.mpr (gl2Action_ne_zero g (polarMap_ne_zero _ _))⟩
  continuous_toFun :=
    (continuous_norm.comp ((continuous_gl2Action g).comp (continuous_polarMap.comp
      ((r.continuous.comp (continuous_gl2AngleMap g⁻¹ unitCircleRadius)).prodMk
        (continuous_gl2AngleMap g⁻¹ unitCircleRadius))))).subtype_mk _
/-- Definitional formula for `gl2ActRadius` as a real-valued function on `Real.Angle`. -/
theorem gl2ActRadius_def (g : GL (Fin 2) ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    (fun ψ : Real.Angle ↦ (gl2ActRadius g r ψ : ℝ)) =
      fun ψ ↦ ‖gl2Action g (polarMap (r (gl2AngleMap g⁻¹ unitCircleRadius ψ))
        (gl2AngleMap g⁻¹ unitCircleRadius ψ))‖ := rfl
/-- Pointwise evaluation formula for `gl2ActRadius`. -/
theorem gl2ActRadius_apply (g : GL (Fin 2) ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (ψ : Real.Angle) :
    (gl2ActRadius g r ψ : ℝ) = ‖gl2Action g (polarMap (r (gl2AngleMap g⁻¹ unitCircleRadius ψ))
      (gl2AngleMap g⁻¹ unitCircleRadius ψ))‖ := rfl
/-- Evaluating `gl2ActRadius g r` at `gl2AngleMap g unitCircleRadius φ`. -/
@[simp] theorem gl2ActRadius_apply_gl2AngleMap (g : GL (Fin 2) ℝ)
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (φ : Real.Angle) :
    (gl2ActRadius g r (gl2AngleMap g unitCircleRadius φ) : ℝ) =
      ‖gl2Action g (polarMap (r φ) φ)‖ := by rw [gl2ActRadius_apply, gl2AngleMap_inv_comp_apply]
/-- Defining equivariance equation $g X(r(\varphi), \varphi) =
X((g \cdot r)(\theta_g(\varphi)), \theta_g(\varphi))$. -/
theorem gl2Action_polarMap_eq (g : GL (Fin 2) ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (φ : Real.Angle) :
    gl2Action g (polarMap (r φ) φ) =
      polarMap (gl2ActRadius g r (gl2AngleMap g unitCircleRadius φ))
        (gl2AngleMap g unitCircleRadius φ) := by
  have hv := gl2Action_ne_zero g (polarMap_ne_zero (r φ) φ)
  have hang : polarAngle2 (gl2Action g (polarMap (r φ) φ)) =
      gl2AngleMap g unitCircleRadius φ := by
    rw [← gl2AngleMap_eq_unitCircle g r, gl2AngleMap_apply]
  have hrec := polarMap_polarAngle2 hv
  rw [hang] at hrec; rw [← hrec]; congr 1; ext; exact (gl2ActRadius_apply_gl2AngleMap g r φ).symm
/-- **Proposition 28 (Part 1)**: `gl2ActRadius g r` is the unique profile $r'$ satisfying
$g X(r(\varphi), \varphi) = X(r'(\theta_g(\varphi)), \theta_g(\varphi))$. -/
theorem existsUnique_gl2ActRadius (g : GL (Fin 2) ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    ∃! r' : C(Real.Angle, Set.Ioi (0 : ℝ)), ∀ φ : Real.Angle,
      gl2Action g (polarMap (r φ) φ) =
        polarMap (r' (gl2AngleMap g unitCircleRadius φ)) (gl2AngleMap g unitCircleRadius φ) := by
  refine ⟨gl2ActRadius g r, gl2Action_polarMap_eq g r, fun r' hr' ↦ ?_⟩
  ext ψ; have hspec := hr' (gl2AngleMap g⁻¹ unitCircleRadius ψ)
  rw [gl2AngleMap_comp_inv_apply] at hspec
  have hnorm := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) hspec
  rw [norm_polarMap] at hnorm; rw [gl2ActRadius_apply]; exact hnorm.symm
/-- **Proposition 28 (Part 2a)**: `gl2ActRadius 1 r = r`. -/
@[simp] theorem gl2ActRadius_one (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : gl2ActRadius 1 r = r := by
  ext ψ; simp [gl2ActRadius_apply]
/-- **Proposition 28 (Part 2b)**: `gl2ActRadius (g * h) r = gl2ActRadius g (gl2ActRadius h r)`. -/
theorem gl2ActRadius_mul (g h : GL (Fin 2) ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    gl2ActRadius (g * h) r = gl2ActRadius g (gl2ActRadius h r) := by
  refine (existsUnique_gl2ActRadius (g * h) r).unique (gl2Action_polarMap_eq (g * h) r) fun φ ↦ ?_
  rw [gl2Action_mul, gl2Action_polarMap_eq h r φ,
    gl2Action_polarMap_eq g (gl2ActRadius h r) (gl2AngleMap h unitCircleRadius φ),
    gl2AngleMap_comp_apply]
/-- Scoped `MulAction` of `GL (Fin 2) ℝ` on `C(Real.Angle, Set.Ioi (0 : ℝ))` via `gl2ActRadius`. -/
noncomputable scoped instance instMulActionGL2Radius :
    MulAction (GL (Fin 2) ℝ) C(Real.Angle, Set.Ioi (0 : ℝ)) where
  smul := gl2ActRadius
  one_smul := gl2ActRadius_one
  mul_smul := gl2ActRadius_mul
/-- Unfolding `g • r` for the scoped `GL (Fin 2) ℝ` action on radial profiles. -/
@[simp] theorem smul_radius_eq_gl2ActRadius (g : GL (Fin 2) ℝ)
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) : g • r = gl2ActRadius g r := rfl
private theorem norm_gl2Action_le_act_of_mem_starDomain {g : GL (Fin 2) ℝ}
    {r : C(Real.Angle, Set.Ioi (0 : ℝ))} {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ starDomain r) :
    gl2Action g u ∈ starDomain (gl2ActRadius g r) := by
  by_cases hu0 : u = 0
  · subst hu0; rw [gl2Action_zero]; exact zero_mem_starDomain _
  · rw [mem_starDomain_iff] at hu ⊢
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set φ := polarAngle2 u; set t : ℝ := ‖u‖ / (r φ : ℝ)
    have ht_pos : 0 < t := div_pos hu_pos (r φ).2
    have hgu : gl2Action g u = t • gl2Action g (polarMap (r φ) φ) := by
      have hu_eq : u = t • polarMap (r φ) φ := by
        calc u = polarMap ⟨‖u‖, hu_pos⟩ φ := (polarMap_polarAngle2 hu0).symm
          _ = t • polarMap (r φ) φ := by
              rw [smul_polarMap ht_pos]; congr 1; ext; exact (div_mul_cancel₀ ‖u‖ (r φ).2.ne').symm
      rw [← gl2Action_smul, ← hu_eq]
    have hang : polarAngle2 (gl2Action g u) = gl2AngleMap g unitCircleRadius φ := by
      rw [hgu, polarAngle2_smul_pos ht_pos, ← gl2AngleMap_eq_unitCircle g r, gl2AngleMap_apply]
    rw [hang, hgu, norm_smul, Real.norm_of_nonneg ht_pos.le, ← gl2ActRadius_apply_gl2AngleMap]
    exact mul_le_of_le_one_left (gl2ActRadius g r _).2.le ((div_le_one (r φ).2).mpr hu)
/-- Star-domain covariance: `starDomain (gl2ActRadius g r) = gl2Action g '' starDomain r`. -/
theorem starDomain_gl2ActRadius (g : GL (Fin 2) ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) :
    starDomain (gl2ActRadius g r) = gl2Action g '' starDomain r := by
  ext w; constructor
  · intro hw; refine ⟨gl2Action g⁻¹ w, ?_, gl2Action_self_inv g w⟩
    have hmem := norm_gl2Action_le_act_of_mem_starDomain (g := g⁻¹) hw
    rwa [← gl2ActRadius_mul, inv_mul_cancel, gl2ActRadius_one] at hmem
  · rintro ⟨u, hu, rfl⟩; exact norm_gl2Action_le_act_of_mem_starDomain hu

end GroupActionOnProfiles

/-! ### 3. Explicit Rotation, Scalar, and Diagonal Stretch Actions -/

section ExplicitActions

/-- Rotation matrix $\kappa_\varphi = \begin{pmatrix} \cos\varphi & \sin\varphi \\ -\sin\varphi &
\cos\varphi \end{pmatrix}$ in `GL (Fin 2) ℝ`. -/
@[expose] noncomputable def rotGL (φ : ℝ) : GL (Fin 2) ℝ :=
  (Matrix.SpecialLinearGroup.rotation φ : GL (Fin 2) ℝ)

/-- Definitional unfolding of `rotGL`. -/
theorem rotGL_def (φ : ℝ) :
    rotGL φ = (Matrix.SpecialLinearGroup.rotation φ : GL (Fin 2) ℝ) := rfl
/-- Underlying $2 \times 2$ matrix of `rotGL φ`. -/
@[simp] theorem coe_rotGL (φ : ℝ) :
    (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ] := by
  rw [rotGL_def, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.SpecialLinearGroup.coe_rotation]
/-- `rotGL 0 = 1`. -/
@[simp] theorem rotGL_zero : rotGL 0 = 1 := by
  rw [rotGL_def, Matrix.SpecialLinearGroup.rotation_zero, map_one]
/-- Homomorphism law `rotGL (φ + ψ) = rotGL φ * rotGL ψ`. -/
theorem rotGL_add (φ ψ : ℝ) : rotGL (φ + ψ) = rotGL φ * rotGL ψ := by
  rw [rotGL_def, rotGL_def, rotGL_def, Matrix.SpecialLinearGroup.rotation_add, map_mul]
/-- Inverse law `(rotGL φ)⁻¹ = rotGL (-φ)`. -/
@[simp] theorem rotGL_inv (φ : ℝ) : (rotGL φ)⁻¹ = rotGL (-φ) := by
  rw [rotGL_def, rotGL_def, ← map_inv, Matrix.SpecialLinearGroup.rotation_inv]

/-- `rotGL φ` lies in `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rotGL_mem_specialOrthogonalGroup (φ : ℝ) :
    (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]; constructor
  · rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ]; ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_rotGL, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Real.cos_sq_add_sin_sq φ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq φ
  · rw [coe_rotGL, Matrix.det_fin_two_of]; linear_combination Real.cos_sq_add_sin_sq φ

/-- Linear action of `rotGL φ` on polar coordinates shifts the angle by `-φ`. -/
theorem gl2Action_rotGL_polarMap (φ : ℝ) (c : Set.Ioi (0 : ℝ)) (θ : Real.Angle) :
    gl2Action (rotGL φ) (polarMap c θ) = polarMap c (θ - (φ : Real.Angle)) := by
  rcases QuotientAddGroup.mk_surjective θ with ⟨t, rfl⟩
  have hsub : (t : Real.Angle) - (φ : Real.Angle) = ((t - φ : ℝ) : Real.Angle) :=
    (Real.Angle.coe_sub t φ).symm
  ext i; fin_cases i
  · rw [gl2Action_apply, coe_rotGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change Real.cos φ * (c.1 * Real.Angle.cos (t : Real.Angle)) + Real.sin φ *
      (c.1 * Real.Angle.sin (t : Real.Angle)) = c.1 * Real.Angle.cos ((t : Real.Angle) -
      (φ : Real.Angle))
    rw [hsub, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.Angle.cos_coe, Real.cos_sub]; ring
  · rw [gl2Action_apply, coe_rotGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change -Real.sin φ * (c.1 * Real.Angle.cos (t : Real.Angle)) + Real.cos φ *
      (c.1 * Real.Angle.sin (t : Real.Angle)) = c.1 * Real.Angle.sin ((t : Real.Angle) -
      (φ : Real.Angle))
    rw [hsub, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.Angle.sin_coe, Real.sin_sub]; ring

/-- Angle map of `rotGL φ`: $\theta_{\kappa_\varphi}(\theta) = \theta - \varphi$. -/
@[simp] theorem gl2AngleMap_rotGL (φ : ℝ) (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) (θ : Real.Angle) :
    gl2AngleMap (rotGL φ) γ θ = θ - (φ : Real.Angle) := by
  rw [gl2AngleMap_apply, gl2Action_rotGL_polarMap, polarAngle2_polarMap]
/-- Profile action of `rotGL φ`: $(\kappa_\varphi \cdot r)(\theta) = r(\theta + \varphi)$. -/
@[simp] theorem gl2ActRadius_rotGL (φ : ℝ) (r : C(Real.Angle, Set.Ioi (0 : ℝ))) (θ : Real.Angle) :
    (gl2ActRadius (rotGL φ) r θ : ℝ) = (r (θ + (φ : Real.Angle)) : ℝ) := by
  rw [gl2ActRadius_apply, rotGL_inv, gl2AngleMap_rotGL, Real.Angle.coe_neg, sub_neg_eq_add,
    gl2Action_rotGL_polarMap, norm_polarMap]
/-- `rotGL φ` fixes the constant unit-circle profile `unitCircleRadius`. -/
@[simp] theorem gl2ActRadius_rotGL_unitCircle (φ : ℝ) :
    gl2ActRadius (rotGL φ) unitCircleRadius = unitCircleRadius := by
  ext θ; simp [unitCircleRadius_apply]

/-- **Erratum counterexample (Section 4, line 650)**: for $r(\theta) = 2 + \cos\theta$ and
$\varphi = \pi/2$, $\theta_{\kappa_{\pi/2}}(0) = -\pi/2 \neq \pi/2$ and
$\kappa_{\pi/2} \cdot r \neq r$. -/
theorem rotGL_erratum_nonconst :
    let r : C(Real.Angle, Set.Ioi (0 : ℝ)) :=
      ⟨fun θ ↦ ⟨2 + Real.Angle.cos θ, by
        rcases QuotientAddGroup.mk_surjective θ with ⟨t, rfl⟩
        change 0 < 2 + Real.Angle.cos (t : Real.Angle)
        rw [Real.Angle.cos_coe]; linarith [Real.neg_one_le_cos t]⟩,
        (continuous_const.add Real.Angle.continuous_cos).subtype_mk fun θ ↦ by
          rcases QuotientAddGroup.mk_surjective θ with ⟨t, rfl⟩
          change 0 < 2 + Real.Angle.cos (t : Real.Angle)
          rw [Real.Angle.cos_coe]; linarith [Real.neg_one_le_cos t]⟩
    gl2AngleMap (rotGL (Real.pi / 2)) unitCircleRadius 0 ≠ ((Real.pi / 2 : ℝ) : Real.Angle) ∧
      gl2ActRadius (rotGL (Real.pi / 2)) r ≠ r := by
  intro r; constructor
  · rw [gl2AngleMap_rotGL, zero_sub, ← Real.Angle.coe_neg, ne_eq,
      Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    rintro ⟨k, hk⟩
    have hpi := Real.pi_pos
    have hk_eq : (2 : ℝ) * k = -1 := by
      have h1 : -(Real.pi / 2) - Real.pi / 2 = -Real.pi := by ring
      rw [h1] at hk; nlinarith
    have hkz : 2 * k = -1 := by exact_mod_cast hk_eq
    omega
  · intro heq
    have h0 := congr_arg (fun f : C(Real.Angle, Set.Ioi (0 : ℝ)) ↦ (f 0 : ℝ)) heq
    rw [gl2ActRadius_rotGL, zero_add] at h0
    have hlhs : (r ((Real.pi / 2 : ℝ) : Real.Angle) : ℝ) = 2 := by
      change 2 + Real.Angle.cos ((Real.pi / 2 : ℝ) : Real.Angle) = 2
      rw [Real.Angle.cos_coe, Real.cos_pi_div_two, add_zero]
    have hrhs : (r 0 : ℝ) = 3 := by
      change 2 + Real.Angle.cos (0 : Real.Angle) = 3
      rw [← Real.Angle.coe_zero, Real.Angle.cos_coe, Real.cos_zero]; norm_num
    linarith

/-- Positive diagonal matrix $\mathrm{diag}(a, b) \in \mathrm{GL}(2, \mathbb{R})$ for $a, b > 0$. -/
@[expose] noncomputable def diagGL (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![a, b]) (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_ne_zero ha.ne' hb.ne')
/-- Underlying $2 \times 2$ matrix of `diagGL a b ha hb`. -/
@[simp] theorem coe_diagGL (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (diagGL a b ha hb : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b] := rfl
/-- Inverse of `diagGL a b ha hb` is `diagGL a⁻¹ b⁻¹`. -/
@[simp] theorem diagGL_inv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (diagGL a b ha hb)⁻¹ = diagGL a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  change (diagGL a b ha hb : Matrix (Fin 2) (Fin 2) ℝ) *
    (diagGL a⁻¹ b⁻¹ (inv_pos.mpr ha) (inv_pos.mpr hb) : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [coe_diagGL, coe_diagGL, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha.ne', hb.ne']

/-- Scalar matrix $c I_2 \in \mathrm{GL}(2, \mathbb{R})$ for $c > 0$. -/
noncomputable def scalarGL (c : ℝ) (hc : 0 < c) : GL (Fin 2) ℝ := diagGL c c hc hc
/-- Underlying $2 \times 2$ matrix of `scalarGL c hc`. -/
@[simp] theorem coe_scalarGL (c : ℝ) (hc : 0 < c) :
    (scalarGL c hc : Matrix (Fin 2) (Fin 2) ℝ) = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, coe_diagGL]
/-- Linear action of `scalarGL c hc` scales vectors by `c`. -/
@[simp] theorem gl2Action_scalarGL (c : ℝ) (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 2)) :
    gl2Action (scalarGL c hc) v = c • v := by
  ext i; fin_cases i <;>
    simp [gl2Action_apply, coe_scalarGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- `scalarGL c hc` acts as the identity on `Real.Angle`. -/
@[simp] theorem gl2AngleMap_scalarGL (c : ℝ) (hc : 0 < c) (γ : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (θ : Real.Angle) : gl2AngleMap (scalarGL c hc) γ θ = θ := by
  rw [gl2AngleMap_apply, gl2Action_scalarGL, polarAngle2_smul_pos hc, polarAngle2_polarMap]
/-- `scalarGL c hc` scales radial profiles by `c`. -/
@[simp] theorem gl2ActRadius_scalarGL (c : ℝ) (hc : 0 < c) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (θ : Real.Angle) : (gl2ActRadius (scalarGL c hc) r θ : ℝ) = c * (r θ : ℝ) := by
  have hinv : (scalarGL c hc)⁻¹ = scalarGL c⁻¹ (inv_pos.mpr hc) := by simp [scalarGL]
  rw [gl2ActRadius_apply, hinv, gl2AngleMap_scalarGL, gl2Action_scalarGL, norm_smul,
    Real.norm_of_nonneg hc.le, norm_polarMap]

private theorem complex_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hbounds := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg z, Real.arctan_tan hbounds.1 hbounds.2]

private theorem complex_arg_coe_eq_arctan_add_pi_of_re_neg {z : ℂ} (hz : z.re < 0) :
    ((Complex.arg z : ℝ) : Real.Angle) =
      ((Real.arctan (z.im / z.re) + Real.pi : ℝ) : Real.Angle) := by
  have hneg_re : 0 < (-z).re := by simp [hz]
  have harg_neg : Complex.arg (-z) = Real.arctan (z.im / z.re) := by
    rw [complex_arg_eq_arctan_of_re_pos hneg_re]; simp [neg_div_neg_eq]
  have hz0 : -z ≠ 0 := fun h ↦ by rw [h] at hneg_re; exact lt_irrefl 0 hneg_re
  have hcoe := Complex.arg_neg_coe_angle hz0
  rw [neg_neg] at hcoe; rw [hcoe, harg_neg, Real.Angle.coe_add]

private theorem gl2ComplexRay_diagGL_one_re {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (gl2ComplexRay (diagGL a 1 ha zero_lt_one) t).re = a * Real.cos t := by
  dsimp only [gl2ComplexRay]; rw [coe_diagGL, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; simp

private theorem gl2ComplexRay_diagGL_one_im {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (gl2ComplexRay (diagGL a 1 ha zero_lt_one) t).im = Real.sin t := by
  dsimp only [gl2ComplexRay]; rw [coe_diagGL, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; simp

/-- Explicit arctan formula for $\theta_{\bar{a}}(\varphi)$ on $\cos\varphi > 0$ (lines 684–685). -/
theorem gl2AngleMap_diagGL_one_coe_pos {a : ℝ} (ha : 0 < a)
    (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (hcos : 0 < Real.cos t) :
    gl2AngleMap (diagGL a 1 ha zero_lt_one) γ (t : Real.Angle) =
      ((Real.arctan (Real.sin t / (a * Real.cos t)) : ℝ) : Real.Angle) := by
  rw [congr_fun (gl2AngleMap_eq_unitCircle _ γ) (t : Real.Angle), gl2AngleMap_comp_coe]
  have hre := gl2ComplexRay_diagGL_one_re ha t
  rw [complex_arg_eq_arctan_of_re_pos (by rw [hre]; exact mul_pos ha hcos), hre,
    gl2ComplexRay_diagGL_one_im ha t]

/-- Explicit arctan formula for $\theta_{\bar{a}}(\varphi)$ on $\cos\varphi < 0$ (lines 686–687). -/
theorem gl2AngleMap_diagGL_one_coe_neg {a : ℝ} (ha : 0 < a)
    (γ : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (hcos : Real.cos t < 0) :
    gl2AngleMap (diagGL a 1 ha zero_lt_one) γ (t : Real.Angle) =
      ((Real.pi + Real.arctan (Real.sin t / (a * Real.cos t)) : ℝ) : Real.Angle) := by
  rw [congr_fun (gl2AngleMap_eq_unitCircle _ γ) (t : Real.Angle), gl2AngleMap_comp_coe]
  have hre := gl2ComplexRay_diagGL_one_re ha t
  rw [complex_arg_coe_eq_arctan_add_pi_of_re_neg
      (by rw [hre]; exact mul_neg_of_pos_of_neg ha hcos),
    hre, gl2ComplexRay_diagGL_one_im ha t, add_comm]

/-- Norm of $\bar{a} X(r(\varphi), \varphi)$ for $\bar{a} = \mathrm{diag}(a, 1)$ (line 688). -/
theorem norm_gl2Action_diagGL_one_polarMap {a : ℝ} (ha : 0 < a) (c : Set.Ioi (0 : ℝ))
    (φ : Real.Angle) :
    ‖gl2Action (diagGL a 1 ha zero_lt_one) (polarMap c φ)‖ =
      c.1 * Real.sqrt (a ^ 2 * Real.Angle.cos φ ^ 2 + Real.Angle.sin φ ^ 2) := by
  have hsq : ‖gl2Action (diagGL a 1 ha zero_lt_one) (polarMap c φ)‖ ^ 2 =
      c.1 ^ 2 * (a ^ 2 * Real.Angle.cos φ ^ 2 + Real.Angle.sin φ ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [gl2Action_apply, coe_diagGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (sq_nonneg c.1), Real.sqrt_sq c.2.le]

private theorem diagGL_one_stretch_factor {a : ℝ} (ha : 0 < a) (ψ : Real.Angle) :
    ‖gl2Action (diagGL a 1 ha zero_lt_one)
        (polarMap ⟨1, zero_lt_one⟩
          (gl2AngleMap (diagGL a 1 ha zero_lt_one)⁻¹ unitCircleRadius ψ))‖ =
      Real.sqrt (a ^ 2 / (a ^ 2 + (1 - a ^ 2) * Real.Angle.cos ψ ^ 2)) := by
  set g := diagGL a 1 ha zero_lt_one; set φ := gl2AngleMap g⁻¹ unitCircleRadius ψ
  set v := gl2Action g (polarMap ⟨1, zero_lt_one⟩ φ)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (gl2Action_ne_zero g (polarMap_ne_zero _ φ))
  have hv0 : v 0 = a * Real.Angle.cos φ := by
    simp [v, g, gl2Action_apply, coe_diagGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : v 1 = Real.Angle.sin φ := by
    simp [v, g, gl2Action_apply, coe_diagGL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hang_v : polarAngle2 v = ψ := by
    have hψ : ψ = gl2AngleMap g unitCircleRadius φ := (gl2AngleMap_comp_inv_apply g ψ).symm
    have hu : polarMap (unitCircleRadius φ) φ = polarMap ⟨1, zero_lt_one⟩ φ := by
      ext i; fin_cases i <;> simp [unitCircleRadius_apply]
    rw [hψ, gl2AngleMap_apply, hu]
  have hcos_ψ : ‖v‖ * Real.Angle.cos ψ = a * Real.Angle.cos φ := by
    rw [← hang_v, norm_mul_cos_polarAngle2, hv0]
  have hsin_ψ : ‖v‖ * Real.Angle.sin ψ = Real.Angle.sin φ := by
    rw [← hang_v, norm_mul_sin_polarAngle2, hv1]
  have hc2 : ‖v‖ ^ 2 * Real.Angle.cos ψ ^ 2 = a ^ 2 * Real.Angle.cos φ ^ 2 := by
    linear_combination (‖v‖ * Real.Angle.cos ψ + a * Real.Angle.cos φ) * hcos_ψ
  have hs2 : ‖v‖ ^ 2 * Real.Angle.sin ψ ^ 2 = Real.Angle.sin φ ^ 2 := by
    linear_combination (‖v‖ * Real.Angle.sin ψ + Real.Angle.sin φ) * hsin_ψ
  have hrel : ‖v‖ ^ 2 * (a ^ 2 + (1 - a ^ 2) * Real.Angle.cos ψ ^ 2) = a ^ 2 := by
    linear_combination hc2 + a ^ 2 * hs2 + a ^ 2 * Real.Angle.cos_sq_add_sin_sq φ -
      a ^ 2 * ‖v‖ ^ 2 * Real.Angle.cos_sq_add_sin_sq ψ
  have hden_pos : 0 < a ^ 2 + (1 - a ^ 2) * Real.Angle.cos ψ ^ 2 := by
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha; have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    nlinarith
  rw [← Real.sqrt_sq hv_pos.le, (eq_div_iff hden_pos.ne').mpr hrel]

/-- General formula for $(\bar{a} \cdot r)(\varphi')$ across `Real.Angle`:
$(\bar{a} \cdot r)(\varphi') = r(\theta_{\bar{a}^{-1}}(\varphi'))
\sqrt{a^2 / (a^2 + (1 - a^2) \cos^2 \varphi')}$. -/
theorem gl2ActRadius_diagGL_one {a : ℝ} (ha : 0 < a) (r : C(Real.Angle, Set.Ioi (0 : ℝ)))
    (ψ : Real.Angle) :
    (gl2ActRadius (diagGL a 1 ha zero_lt_one) r ψ : ℝ) =
      (r (gl2AngleMap (diagGL a 1 ha zero_lt_one)⁻¹ unitCircleRadius ψ) : ℝ) *
        Real.sqrt (a ^ 2 / (a ^ 2 + (1 - a ^ 2) * Real.Angle.cos ψ ^ 2)) := by
  set g := diagGL a 1 ha zero_lt_one; set φ := gl2AngleMap g⁻¹ unitCircleRadius ψ
  have hsmul : polarMap (r φ) φ = (r φ : ℝ) • polarMap ⟨1, zero_lt_one⟩ φ := by
    rw [smul_polarMap (r φ).2]; congr 1; ext; simp
  rw [gl2ActRadius_apply]
  change ‖gl2Action g (polarMap (r φ) φ)‖ = _
  rw [hsmul, gl2Action_smul, norm_smul, Real.norm_of_nonneg (r φ).2.le,
    diagGL_one_stretch_factor ha ψ]

/-- Stretched unit circle $(\bar{a} \cdot 1)(\varphi')$ (line 695 of the paper). -/
theorem gl2ActRadius_diagGL_one_unitCircle {a : ℝ} (ha : 0 < a) (ψ : Real.Angle) :
    (gl2ActRadius (diagGL a 1 ha zero_lt_one) unitCircleRadius ψ : ℝ) =
      Real.sqrt (a ^ 2 / (a ^ 2 + (1 - a ^ 2) * Real.Angle.cos ψ ^ 2)) := by
  rw [gl2ActRadius_diagGL_one ha unitCircleRadius ψ, unitCircleRadius_apply, one_mul]

/-- Right-half-circle arctan formula for $(\bar{a} \cdot r)(\varphi')$ when $\cos \varphi' > 0$
(line 692 of the paper). -/
theorem gl2ActRadius_diagGL_one_arctan_pos {a : ℝ} (ha : 0 < a)
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (hcos : 0 < Real.cos t) :
    (gl2ActRadius (diagGL a 1 ha zero_lt_one) r (t : Real.Angle) : ℝ) =
      (r ((Real.arctan (a * Real.sin t / Real.cos t) : ℝ) : Real.Angle) : ℝ) *
        Real.sqrt (a ^ 2 / (a ^ 2 + (1 - a ^ 2) * Real.cos t ^ 2)) := by
  have hinv : (diagGL a 1 ha zero_lt_one)⁻¹ = diagGL a⁻¹ 1 (inv_pos.mpr ha) zero_lt_one := by
    rw [diagGL_inv]; simp
  rw [gl2ActRadius_diagGL_one ha r (t : Real.Angle), Real.Angle.cos_coe, hinv,
    gl2AngleMap_diagGL_one_coe_pos (inv_pos.mpr ha) unitCircleRadius hcos,
    show Real.sin t / (a⁻¹ * Real.cos t) = a * Real.sin t / Real.cos t by
      field_simp [ha.ne', hcos.ne']]

/-- Left-half-circle arctan formula for $(\bar{a} \cdot r)(\varphi')$ when $\cos \varphi' < 0$
(line 693 of the paper). -/
theorem gl2ActRadius_diagGL_one_arctan_neg {a : ℝ} (ha : 0 < a)
    (r : C(Real.Angle, Set.Ioi (0 : ℝ))) {t : ℝ} (hcos : Real.cos t < 0) :
    (gl2ActRadius (diagGL a 1 ha zero_lt_one) r (t : Real.Angle) : ℝ) =
      (r ((Real.arctan (a * Real.sin t / Real.cos t) + Real.pi : ℝ) : Real.Angle) : ℝ) *
        Real.sqrt (a ^ 2 / (a ^ 2 + (1 - a ^ 2) * Real.cos t ^ 2)) := by
  have hinv : (diagGL a 1 ha zero_lt_one)⁻¹ = diagGL a⁻¹ 1 (inv_pos.mpr ha) zero_lt_one := by
    rw [diagGL_inv]; simp
  rw [gl2ActRadius_diagGL_one ha r (t : Real.Angle), Real.Angle.cos_coe, hinv,
    gl2AngleMap_diagGL_one_coe_neg (inv_pos.mpr ha) unitCircleRadius hcos,
    show Real.sin t / (a⁻¹ * Real.cos t) = a * Real.sin t / Real.cos t by
      field_simp [ha.ne', hcos.ne'], add_comm]

end ExplicitActions

/-! ### 4. Two-Dimensional Cartan Decomposition (Proposition 29) -/

section CartanDecomposition

/-- $2 \times 2$ real diagonal matrix $\mathrm{diag}(d_1, d_2)$. -/
@[expose] def diagMat (d₁ d₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![d₁, d₂]
/-- Definitional unfolding of `diagMat`. -/
theorem diagMat_def (d₁ d₂ : ℝ) : diagMat d₁ d₂ = Matrix.diagonal ![d₁, d₂] := rfl
/-- Top-left entry of `diagMat d₁ d₂`. -/
@[simp, grind =] theorem diagMat_zero_zero (d₁ d₂ : ℝ) : diagMat d₁ d₂ 0 0 = d₁ := rfl
/-- Bottom-right entry of `diagMat d₁ d₂`. -/
@[simp, grind =] theorem diagMat_one_one (d₁ d₂ : ℝ) : diagMat d₁ d₂ 1 1 = d₂ := rfl
/-- Top-right entry of `diagMat d₁ d₂`. -/
@[simp, grind =] theorem diagMat_zero_one (d₁ d₂ : ℝ) : diagMat d₁ d₂ 0 1 = 0 := rfl
/-- Bottom-left entry of `diagMat d₁ d₂`. -/
@[simp, grind =] theorem diagMat_one_zero (d₁ d₂ : ℝ) : diagMat d₁ d₂ 1 0 = 0 := rfl
/-- Determinant of `diagMat d₁ d₂` is `d₁ * d₂`. -/
@[simp] theorem det_diagMat (d₁ d₂ : ℝ) : (diagMat d₁ d₂).det = d₁ * d₂ := by
  rw [diagMat_def, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
/-- Transpose of `diagMat d₁ d₂` is `diagMat d₁ d₂`. -/
@[simp] theorem transpose_diagMat (d₁ d₂ : ℝ) : (diagMat d₁ d₂)ᵀ = diagMat d₁ d₂ := by
  rw [diagMat_def, Matrix.diagonal_transpose]
/-- Product of two $2 \times 2$ diagonal matrices. -/
theorem diagMat_mul_diagMat (a₁ a₂ b₁ b₂ : ℝ) :
    diagMat a₁ a₂ * diagMat b₁ b₂ = diagMat (a₁ * b₁) (a₂ * b₂) := by
  rw [diagMat_def, diagMat_def, diagMat_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem sym2_diag_by_rot (p q r : ℝ) :
    ∃ φ : ℝ, ∃ μ₁ μ₂ : ℝ, μ₂ ≤ μ₁ ∧
      (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![p, q; q, r] *
        (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ) = diagMat μ₁ μ₂ := by
  set D : ℝ := Real.sqrt ((p - r) ^ 2 + (2 * q) ^ 2)
  have hD_sq : D ^ 2 = (p - r) ^ 2 + (2 * q) ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hD0 : D = 0
  · refine ⟨0, p, p, le_rfl, ?_⟩
    have hp_eq : p = r := by nlinarith
    have hq_eq : q = 0 := by nlinarith
    subst hp_eq hq_eq
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hD_pos : 0 < D := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD0)
    set α : ℝ := Complex.arg ⟨p - r, 2 * q⟩
    have hz_ne : (⟨p - r, 2 * q⟩ : ℂ) ≠ 0 := fun h0 ↦ by
      have : p - r = 0 := congr_arg Complex.re h0
      have : 2 * q = 0 := congr_arg Complex.im h0
      nlinarith
    have hnorm_z : ‖(⟨p - r, 2 * q⟩ : ℂ)‖ = D := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [D]; congr 1; ring
    have hpr : p - r = D * Real.cos α := by
      rw [Complex.cos_arg hz_ne, hnorm_z, mul_div_cancel₀ _ hD_pos.ne']
    have hq' : q = D * Real.sin α / 2 := by
      have h2q : 2 * q = D * Real.sin α := by
        rw [Complex.sin_arg, hnorm_z, mul_div_cancel₀ _ hD_pos.ne']
      linarith
    set φ : ℝ := -(α / 2)
    have hcos2 : Real.cos φ ^ 2 - Real.sin φ ^ 2 = Real.cos α := by
      rw [← Real.cos_two_mul', show 2 * φ = -α by dsimp [φ]; ring, Real.cos_neg]
    have hsin2 : 2 * Real.sin φ * Real.cos φ = -Real.sin α := by
      rw [← Real.sin_two_mul, show 2 * φ = -α by dsimp [φ]; ring, Real.sin_neg]
    have hpyth := Real.cos_sq_add_sin_sq φ; have ha_pyth := Real.cos_sq_add_sin_sq α
    refine ⟨φ, (p + r + D) / 2, (p + r - D) / 2, by linarith, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, coe_rotGL, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
        diagMat_zero_zero, diagMat_zero_one, diagMat_one_zero, diagMat_one_one, Fin.zero_eta,
        Fin.isValue, Fin.mk_one]
    · rw [show (Real.cos φ * p + -Real.sin φ * q) * Real.cos φ +
          (Real.cos φ * q + -Real.sin φ * r) * -Real.sin φ =
          ((p + r) / 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + ((p - r) / 2) *
          (Real.cos φ ^ 2 - Real.sin φ ^ 2) - q * (2 * Real.sin φ * Real.cos φ) by ring,
        hpyth, hcos2, hsin2, hpr, hq']
      linear_combination (D / 2) * ha_pyth
    · rw [show (Real.cos φ * p + -Real.sin φ * q) * Real.sin φ +
          (Real.cos φ * q + -Real.sin φ * r) * Real.cos φ =
          ((p - r) / 2) * (2 * Real.sin φ * Real.cos φ) + q * (Real.cos φ ^ 2 -
          Real.sin φ ^ 2) by ring, hsin2, hcos2, hpr, hq']; ring
    · rw [show (Real.sin φ * p + Real.cos φ * q) * Real.cos φ +
          (Real.sin φ * q + Real.cos φ * r) * -Real.sin φ =
          ((p - r) / 2) * (2 * Real.sin φ * Real.cos φ) + q * (Real.cos φ ^ 2 -
          Real.sin φ ^ 2) by ring, hsin2, hcos2, hpr, hq']; ring
    · rw [show (Real.sin φ * p + Real.cos φ * q) * Real.sin φ +
          (Real.sin φ * q + Real.cos φ * r) * Real.cos φ =
          ((p + r) / 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) - ((p - r) / 2) *
          (Real.cos φ ^ 2 - Real.sin φ ^ 2) + q * (2 * Real.sin φ * Real.cos φ) by ring,
        hpyth, hcos2, hsin2, hpr, hq']
      linear_combination -(D / 2) * ha_pyth

private theorem cartan_singular_values_unique {k₁ k₂ k₁' k₂' : Matrix (Fin 2) (Fin 2) ℝ}
    (hk₁ : k₁ ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hk₂ : k₂ ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hk₁' : k₁' ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hk₂' : k₂' ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    {d₁ d₂ d₁' d₂' : ℝ} (hd₂ : 0 < d₂) (hd : d₂ ≤ d₁) (hd₂' : 0 < d₂') (hd' : d₂' ≤ d₁')
    (heq : k₁ * diagMat d₁ d₂ * k₂ = k₁' * diagMat d₁' d₂' * k₂') : d₁ = d₁' ∧ d₂ = d₂' := by
  have hgram : ∀ (u v : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ),
      u ∈ Matrix.orthogonalGroup (Fin 2) ℝ → v ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
      ((u * diagMat a b * v)ᵀ * (u * diagMat a b * v)).trace = a ^ 2 + b ^ 2 ∧
        ((u * diagMat a b * v)ᵀ * (u * diagMat a b * v)).det = a ^ 2 * b ^ 2 := by
    intro u v a b hu hv
    have hu' : uᵀ * u = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hu
    have hv_tr : v * vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hv
    have hprod : (u * diagMat a b * v)ᵀ * (u * diagMat a b * v) =
        vᵀ * diagMat (a ^ 2) (b ^ 2) * v := by
      calc (u * diagMat a b * v)ᵀ * (u * diagMat a b * v)
          = vᵀ * (diagMat a b)ᵀ * (uᵀ * u) * diagMat a b * v := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = vᵀ * diagMat (a ^ 2) (b ^ 2) * v := by
              rw [hu', transpose_diagMat]; simp [Matrix.mul_assoc, diagMat_mul_diagMat, sq]
    rw [hprod]; constructor
    · rw [Matrix.trace_mul_cycle, hv_tr, Matrix.one_mul, diagMat_def, Matrix.trace_diagonal,
        Fin.sum_univ_two]; rfl
    · have hdet_v : vᵀ.det * v.det = 1 := by
        rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hv, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, det_diagMat]; linear_combination (a ^ 2 * b ^ 2) * hdet_v
  obtain ⟨htr1, hdet1⟩ := hgram k₁ k₂ d₁ d₂ hk₁ hk₂
  obtain ⟨htr2, hdet2⟩ := hgram k₁' k₂' d₁' d₂' hk₁' hk₂'
  rw [heq] at htr1 hdet1
  have hsum_sq : d₁ ^ 2 + d₂ ^ 2 = d₁' ^ 2 + d₂' ^ 2 := htr1.symm.trans htr2
  have hprod_sq : d₁ ^ 2 * d₂ ^ 2 = d₁' ^ 2 * d₂' ^ 2 := hdet1.symm.trans hdet2
  have hd₁ := hd₂.trans_le hd; have hd₁' := hd₂'.trans_le hd'
  have hprod : d₁ * d₂ = d₁' * d₂' := by
    rw [← Real.sqrt_sq (mul_nonneg hd₁.le hd₂.le),
      show (d₁ * d₂) ^ 2 = (d₁' * d₂') ^ 2 by linear_combination hprod_sq,
      Real.sqrt_sq (mul_nonneg hd₁'.le hd₂'.le)]
  have hadd : d₁ + d₂ = d₁' + d₂' := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ d₁ + d₂),
      show (d₁ + d₂) ^ 2 = (d₁' + d₂') ^ 2 by linear_combination hsum_sq + 2 * hprod,
      Real.sqrt_sq (by linarith : 0 ≤ d₁' + d₂')]
  have hsub : d₁ - d₂ = d₁' - d₂' := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hd),
      show (d₁ - d₂) ^ 2 = (d₁' - d₂') ^ 2 by linear_combination hsum_sq - 2 * hprod,
      Real.sqrt_sq (sub_nonneg.mpr hd')]
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 29a (Cartan Decomposition for $\mathrm{GL}(2, \mathbb{R})$ /
$\mathrm{O}(2, \mathbb{R})$)**: every $g \in \mathrm{GL}(2, \mathbb{R})$ factors as
$k_1 \mathrm{diag}(d_1, d_2) k_2$ with $k_1, k_2 \in \mathrm{O}(2, \mathbb{R})$ and unique
$d_1 \ge d_2 > 0$. -/
theorem cartan_decomposition_GL (g : GL (Fin 2) ℝ) :
    ∃ d₁ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ d₁ ∧
      (∃ k₁ k₂ : Matrix.orthogonalGroup (Fin 2) ℝ,
        (g : Matrix (Fin 2) (Fin 2) ℝ) = k₁.1 * diagMat d₁ d₂ * k₂.1) ∧
      ∀ d₁' d₂' : ℝ, 0 < d₂' → d₂' ≤ d₁' →
        (∃ k₁' k₂' : Matrix.orthogonalGroup (Fin 2) ℝ,
          (g : Matrix (Fin 2) (Fin 2) ℝ) = k₁'.1 * diagMat d₁' d₂' * k₂'.1) →
        d₁ = d₁' ∧ d₂ = d₂' := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ)
  set S : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * M
  have hS_sym : S 0 1 = S 1 0 := by simp [S, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hS_eq : S = !![S 0 0, S 0 1; S 0 1, S 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hS_sym]
  obtain ⟨φ, μ₁, μ₂, hμ_le, hdiag⟩ := sym2_diag_by_rot (S 0 0) (S 0 1) (S 1 1)
  rw [← hS_eq] at hdiag
  set R : Matrix (Fin 2) (Fin 2) ℝ := (rotGL φ : Matrix (Fin 2) (Fin 2) ℝ)
  have hR_SO := rotGL_mem_specialOrthogonalGroup φ
  have hR_O : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ := hR_SO.1
  have hM_det_ne : M.det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact g.det.ne_zero
  have hdet_diag : (Rᵀ * S * R).det = S.det := by
    have hRdet : R.det = 1 := hR_SO.2
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hRdet, one_mul, mul_one]
  rw [hdiag, det_diagMat, show S.det = M.det ^ 2 by rw [Matrix.det_mul, Matrix.det_transpose, sq]]
    at hdet_diag
  have hprod_pos : 0 < μ₁ * μ₂ := by rw [hdet_diag]; exact sq_pos_of_ne_zero hM_det_ne
  have htr_diag : (Rᵀ * S * R).trace = S.trace := by
    rw [Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hR_O, Matrix.one_mul]
  have hS_tr_pos : 0 ≤ S.trace := by
    rw [Matrix.trace, Fin.sum_univ_two]; change 0 ≤ S 0 0 + S 1 1
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hsum_nonneg : 0 ≤ μ₁ + μ₂ := by
    have htr : (diagMat μ₁ μ₂).trace = μ₁ + μ₂ := by
      rw [diagMat_def, Matrix.trace_diagonal, Fin.sum_univ_two]; rfl
    linarith [hdiag ▸ htr_diag]
  have hμ₂_pos : 0 < μ₂ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hneg
    · simp at hprod_pos
    · have : μ₁ < 0 := by nlinarith
      linarith
  have hμ₁_pos : 0 < μ₁ := hμ₂_pos.trans_le hμ_le
  set d₁ := Real.sqrt μ₁; set d₂ := Real.sqrt μ₂
  have hd₂_pos : 0 < d₂ := Real.sqrt_pos.mpr hμ₂_pos
  have hd₁_pos : 0 < d₁ := Real.sqrt_pos.mpr hμ₁_pos
  set Dinv := diagMat d₁⁻¹ d₂⁻¹; set k₁_mat := M * R * Dinv
  have hk₁_O : k₁_mat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ]
    calc k₁_matᵀ * k₁_mat
        = Dinvᵀ * (Rᵀ * S * R) * Dinv := by simp [k₁_mat, S, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = diagMat (d₁⁻¹ * μ₁ * d₁⁻¹) (d₂⁻¹ * μ₂ * d₂⁻¹) := by
            rw [transpose_diagMat, hdiag, diagMat_mul_diagMat, diagMat_mul_diagMat]
      _ = 1 := by
            have h1 : d₁⁻¹ * μ₁ * d₁⁻¹ = 1 := by
              rw [show μ₁ = d₁ ^ 2 from (Real.sq_sqrt hμ₁_pos.le).symm]; field_simp [hd₁_pos.ne']
            have h2 : d₂⁻¹ * μ₂ * d₂⁻¹ = 1 := by
              rw [show μ₂ = d₂ ^ 2 from (Real.sq_sqrt hμ₂_pos.le).symm]; field_simp [hd₂_pos.ne']
            rw [h1, h2, diagMat_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hk₂_O : Rᵀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hR_O
  have hM_eq : M = k₁_mat * diagMat d₁ d₂ * Rᵀ := by
    calc M = M * (R * Rᵀ) := by
            rw [(Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hR_O, Matrix.mul_one]
      _ = M * R * (Dinv * diagMat d₁ d₂) * Rᵀ := by
            rw [diagMat_mul_diagMat, inv_mul_cancel₀ hd₁_pos.ne', inv_mul_cancel₀ hd₂_pos.ne',
              show diagMat 1 1 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp,
              Matrix.mul_one, Matrix.mul_assoc]
      _ = k₁_mat * diagMat d₁ d₂ * Rᵀ := by simp [k₁_mat, Matrix.mul_assoc]
  refine ⟨d₁, d₂, hd₂_pos, Real.sqrt_le_sqrt hμ_le, ⟨⟨k₁_mat, hk₁_O⟩, ⟨Rᵀ, hk₂_O⟩, hM_eq⟩, ?_⟩
  rintro d₁' d₂' hd₂' hd' ⟨k₁', k₂', hM_eq'⟩
  exact cartan_singular_values_unique hk₁_O hk₂_O k₁'.2 k₂'.2 hd₂_pos (Real.sqrt_le_sqrt hμ_le)
    hd₂' hd' (hM_eq.symm.trans hM_eq')

/-- **Proposition 29b (Cartan Decomposition for $\mathrm{GL}(2, \mathbb{R})^+$ /
$\mathrm{SO}(2, \mathbb{R})$)**: every $g \in \mathrm{GL}(2, \mathbb{R})^+$ factors as
$k_1 \mathrm{diag}(d_1, d_2) k_2$ with $k_1, k_2 \in \mathrm{SO}(2, \mathbb{R})$ and unique
$d_1 \ge d_2 > 0$. -/
theorem cartan_decomposition_GLPos (g : GL(2, ℝ)⁺) :
    ∃ d₁ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ d₁ ∧
      (∃ k₁ k₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = k₁.1 * diagMat d₁ d₂ * k₂.1) ∧
      ∀ d₁' d₂' : ℝ, 0 < d₂' → d₂' ≤ d₁' →
        (∃ k₁' k₂' : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
          ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = k₁'.1 * diagMat d₁' d₂' * k₂'.1) →
        d₁ = d₁' ∧ d₂ = d₂' := by
  obtain ⟨d₁, d₂, hd₂, hd_le, ⟨k₁, k₂, hg_eq⟩, huniq⟩ := cartan_decomposition_GL g.1
  set J : Matrix (Fin 2) (Fin 2) ℝ := diagMat 1 (-1)
  have hJ_O : J ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ, transpose_diagMat, diagMat_mul_diagMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdet_pos : 0 < ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact g.2
  have hprod_det : k₁.1.det * (d₁ * d₂) * k₂.1.det =
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [hg_eq, Matrix.det_mul, Matrix.det_mul, det_diagMat]
  have hd_pos : 0 < d₁ * d₂ := mul_pos (hd₂.trans_le hd_le) hd₂
  have hexists_SO : ∃ u₁ u₂ : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = u₁.1 * diagMat d₁ d₂ * u₂.1 := by
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup k₁.2 with h1 | h1 <;>
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup k₂.2 with h2 | h2
    · exact ⟨⟨k₁.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨k₁.2, h1⟩⟩,
        ⟨k₂.1, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨k₂.2, h2⟩⟩, hg_eq⟩
    · exfalso; rw [h1, h2] at hprod_det; linarith
    · exfalso; rw [h1, h2] at hprod_det; linarith
    · refine ⟨⟨k₁.1 * J, Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨Submonoid.mul_mem _ k₁.2 hJ_O, by rw [Matrix.det_mul, h1]; simp [J]⟩⟩,
        ⟨J * k₂.1, Matrix.mem_specialOrthogonalGroup_iff.mpr
          ⟨Submonoid.mul_mem _ hJ_O k₂.2, by rw [Matrix.det_mul, h2]; simp [J]⟩⟩, ?_⟩
      have hJc : J * diagMat d₁ d₂ * J = diagMat d₁ d₂ := by
        rw [diagMat_mul_diagMat, diagMat_mul_diagMat]; ring_nf
      calc ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
          = k₁.1 * (J * diagMat d₁ d₂ * J) * k₂.1 := by rw [hJc, hg_eq]
        _ = (k₁.1 * J) * diagMat d₁ d₂ * (J * k₂.1) := by simp [Matrix.mul_assoc]
  refine ⟨d₁, d₂, hd₂, hd_le, hexists_SO, fun d₁' d₂' hd₂' hd' ⟨u₁, u₂, hu_eq⟩ ↦
    huniq d₁' d₂' hd₂' hd' ⟨⟨u₁.1, u₁.2.1⟩, ⟨u₂.1, u₂.2.1⟩, hu_eq⟩⟩

/-- Subgroup $\mathrm{SO}(2, \mathbb{R}) \le \mathrm{GL}(2, \mathbb{R})^+$ of determinant-$1$
orthogonal $2 \times 2$ real matrices. -/
def so2SubgroupGLPos : Subgroup GL(2, ℝ)⁺ where
  carrier := {k : GL(2, ℝ)⁺ | (k.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
    Matrix.specialOrthogonalGroup (Fin 2) ℝ}
  mul_mem' {a b} ha hb := Submonoid.mul_mem (Matrix.specialOrthogonalGroup (Fin 2) ℝ) ha hb
  one_mem' := by
    change ((1 : GL(2, ℝ)⁺).1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ
    simp
  inv_mem' {a} ha := by
    have haSO : (a.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := ha
    have hO : ((a⁻¹ : GL(2, ℝ)⁺).1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
        Matrix.orthogonalGroup (Fin 2) ℝ := by
      have haO : (a.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := haSO.1
      rw [← Matrix.GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup] at haO ⊢
      exact Subgroup.inv_mem _ haO
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO, ?_⟩
    have hdet : ((a⁻¹ : GL(2, ℝ)⁺).1 : Matrix (Fin 2) (Fin 2) ℝ).det *
        (a.1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [← Matrix.det_mul]
      change (((a⁻¹ * a : GL(2, ℝ)⁺) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1; simp
    rw [(Matrix.mem_specialOrthogonalGroup_iff.mp haSO).2] at hdet; linarith

private noncomputable def orthogonalToGL (k : Matrix.orthogonalGroup (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero k.1 (by
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup k.2 with h | h <;> simp [h])

/-- Positive-determinant diagonal matrix `diag(d₁, d₂)` in `GL(2, ℝ)⁺`. -/
noncomputable def diagGLPos (d₁ d₂ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) : GL(2, ℝ)⁺ :=
  ⟨diagGL d₁ d₂ hd₁ hd₂, by
    change 0 < (diagGL d₁ d₂ hd₁ hd₂ : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [coe_diagGL, Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_pos hd₁ hd₂⟩

/-- **Proposition 29 (Double-coset uniqueness on $\mathrm{GL}(2, \mathbb{R})$ /
$\mathrm{O}(2, \mathbb{R})$)**. -/
theorem cartan_doubleCoset_GL (c : DoubleCoset.Quotient
    (unitarySubgroup (GL (Fin 2) ℝ) : Set (GL (Fin 2) ℝ)) (unitarySubgroup (GL (Fin 2) ℝ))) :
    ∃! p : {p : ℝ × ℝ // 0 < p.2 ∧ p.2 ≤ p.1},
      DoubleCoset.mk (unitarySubgroup (GL (Fin 2) ℝ)) (unitarySubgroup (GL (Fin 2) ℝ))
        (diagGL p.1.1 p.1.2 (p.2.1.trans_le p.2.2) p.2.1) = c := by
  refine Quotient.inductionOn c fun g ↦ ?_
  obtain ⟨d₁, d₂, hd₂, hd_le, ⟨k₁, k₂, hg_eq⟩, huniq⟩ := cartan_decomposition_GL g
  have hd₁ := hd₂.trans_le hd_le
  have hk₁_mem : orthogonalToGL k₁ ∈ unitarySubgroup (GL (Fin 2) ℝ) :=
    Matrix.GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.mpr k₁.2
  have hk₂_mem : orthogonalToGL k₂ ∈ unitarySubgroup (GL (Fin 2) ℝ) :=
    Matrix.GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup.mpr k₂.2
  refine ⟨⟨(d₁, d₂), hd₂, hd_le⟩, DoubleCoset.eq.mpr ⟨_, hk₁_mem, _, hk₂_mem,
    Units.ext (by simpa [orthogonalToGL, coe_diagGL, diagMat_def] using hg_eq)⟩, ?_⟩
  rintro ⟨⟨d₁', d₂'⟩, hd₂', hd'⟩ hmk
  obtain ⟨u₁, hu₁, u₂, hu₂, hge⟩ := DoubleCoset.eq.mp hmk
  rw [Matrix.GeneralLinearGroup.mem_unitarySubgroup_iff_mem_orthogonalGroup] at hu₁ hu₂
  obtain ⟨e1, e2⟩ := huniq d₁' d₂' hd₂' hd' ⟨⟨u₁.1, hu₁⟩, ⟨u₂.1, hu₂⟩, by
    simpa [coe_diagGL, diagMat_def] using
      congr_arg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ)) hge⟩
  exact Subtype.ext (Prod.ext e1.symm e2.symm)

/-- **Proposition 29 (Double-coset uniqueness on $\mathrm{GL}(2, \mathbb{R})^+$ /
$\mathrm{SO}(2, \mathbb{R})$)**. -/
theorem cartan_doubleCoset_GLPos (c : DoubleCoset.Quotient
    (so2SubgroupGLPos : Set GL(2, ℝ)⁺) so2SubgroupGLPos) :
    ∃! p : {p : ℝ × ℝ // 0 < p.2 ∧ p.2 ≤ p.1},
      DoubleCoset.mk so2SubgroupGLPos so2SubgroupGLPos
        (diagGLPos p.1.1 p.1.2 (p.2.1.trans_le p.2.2) p.2.1) = c := by
  refine Quotient.inductionOn c fun g ↦ ?_
  obtain ⟨d₁, d₂, hd₂, hd_le, ⟨k₁, k₂, hg_eq⟩, huniq⟩ := cartan_decomposition_GLPos g
  have hd₁ := hd₂.trans_le hd_le
  set u₁ : GL(2, ℝ)⁺ := ⟨orthogonalToGL ⟨k₁.1, k₁.2.1⟩, by
    change 0 < (k₁.1 : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [(Matrix.mem_specialOrthogonalGroup_iff.mp k₁.2).2]; exact zero_lt_one⟩
  set u₂ : GL(2, ℝ)⁺ := ⟨orthogonalToGL ⟨k₂.1, k₂.2.1⟩, by
    change 0 < (k₂.1 : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [(Matrix.mem_specialOrthogonalGroup_iff.mp k₂.2).2]; exact zero_lt_one⟩
  refine ⟨⟨(d₁, d₂), hd₂, hd_le⟩, DoubleCoset.eq.mpr ⟨u₁, k₁.2, u₂, k₂.2, Subtype.ext (Units.ext
    (by simpa [u₁, u₂, orthogonalToGL, diagGLPos, coe_diagGL, diagMat_def] using hg_eq))⟩, ?_⟩
  rintro ⟨⟨d₁', d₂'⟩, hd₂', hd'⟩ hmk
  obtain ⟨v₁, hv₁, v₂, hv₂, hge⟩ := DoubleCoset.eq.mp hmk
  obtain ⟨e1, e2⟩ := huniq d₁' d₂' hd₂' hd'
    ⟨⟨((v₁.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ), hv₁⟩,
      ⟨((v₂.1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ), hv₂⟩, by
        simpa [diagGLPos, coe_diagGL, diagMat_def] using
          congr_arg (fun x : GL(2, ℝ)⁺ ↦ (x.1 : Matrix (Fin 2) (Fin 2) ℝ)) hge⟩
  exact Subtype.ext (Prod.ext e1.symm e2.symm)

private theorem mem_SO2_iff_exists_rotGL (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔ ∃ φ : ℝ, A = rotGL φ := by
  constructor
  · intro hA
    obtain ⟨hO, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hA
    have hrow := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hO
    have h00 : A 0 0 ^ 2 + A 0 1 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congr_fun (congr_fun hrow 0) 0
    have h01 : A 0 0 * A 1 0 + A 0 1 * A 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hrow 0) 1
    have hdet2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
    have hA10 : A 1 0 = -A 0 1 := by linear_combination A 0 0 * h01 - A 0 1 * hdet2 - A 1 0 * h00
    have hA11 : A 1 1 = A 0 0 := by linear_combination A 0 1 * h01 + A 0 0 * hdet2 - A 1 1 * h00
    set φ : ℝ := Complex.arg ⟨A 0 0, A 0 1⟩
    have hz_norm : ‖(⟨A 0 0, A 0 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only
      rw [show A 0 0 * A 0 0 + A 0 1 * A 0 1 = A 0 0 ^ 2 + A 0 1 ^ 2 by ring, h00, Real.sqrt_one]
    have hz_ne : (⟨A 0 0, A 0 1⟩ : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz_norm; exact zero_ne_one hz_norm
    exact ⟨φ, by ext i j; fin_cases i <;> fin_cases j <;> simp [coe_rotGL,
      show Real.cos φ = A 0 0 by rw [Complex.cos_arg hz_ne, hz_norm, div_one],
      show Real.sin φ = A 0 1 by rw [Complex.sin_arg, hz_norm, div_one], hA10, hA11]⟩
  · rintro ⟨φ, rfl⟩; exact rotGL_mem_specialOrthogonalGroup φ

/-- Scalar-rotation-stretch factorization $g = d_2 \kappa_{\varphi_1} \mathrm{diag}(a, 1)
\kappa_{\varphi_2}$ on $\mathrm{GL}(2, \mathbb{R})^+$ with $d_2 > 0, a = d_1 / d_2 \ge 1$. -/
theorem cartan_factorization_GLPos (g : GL(2, ℝ)⁺) :
    ∃ (d₂ a φ₁ φ₂ : ℝ) (hd₂ : 0 < d₂) (ha : 1 ≤ a),
      g.1 = scalarGL d₂ hd₂ * rotGL φ₁ * diagGL a 1 (zero_lt_one.trans_le ha) zero_lt_one *
        rotGL φ₂ := by
  obtain ⟨d₁, d₂, hd₂, hd_le, ⟨k₁, k₂, hg_eq⟩, _⟩ := cartan_decomposition_GLPos g
  obtain ⟨φ₁, hk₁⟩ := (mem_SO2_iff_exists_rotGL k₁.1).mp k₁.2
  obtain ⟨φ₂, hk₂⟩ := (mem_SO2_iff_exists_rotGL k₂.1).mp k₂.2
  set a : ℝ := d₁ / d₂; have ha_ge : 1 ≤ a := (one_le_div hd₂).mpr hd_le
  have ha_pos : 0 < a := zero_lt_one.trans_le ha_ge
  refine ⟨d₂, a, φ₁, φ₂, hd₂, ha_ge, Units.ext ?_⟩
  change ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
    (scalarGL d₂ hd₂ : Matrix (Fin 2) (Fin 2) ℝ) * (rotGL φ₁ : Matrix (Fin 2) (Fin 2) ℝ) *
      (diagGL a 1 ha_pos zero_lt_one : Matrix (Fin 2) (Fin 2) ℝ) *
      (rotGL φ₂ : Matrix (Fin 2) (Fin 2) ℝ)
  rw [hg_eq, hk₁, hk₂, coe_scalarGL, coe_diagGL,
    show diagMat d₁ d₂ = (d₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Matrix.diagonal ![a, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, mul_div_cancel₀ _ hd₂.ne'],
    ← Matrix.mul_assoc]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm]

end CartanDecomposition

/-! ### 5. Parabolic Eisenstein Series and Functional Equation (Definition 31 & Theorem 32) -/

section EisensteinAndFunctionalEquation

/-- Positive-diagonal upper-triangular matrix $\begin{pmatrix} y_1 & x \\ 0 & y_2 \end{pmatrix}
\in \mathrm{GL}(2, \mathbb{R})^+$ for $y_1, y_2 > 0$. -/
noncomputable def upperTriPosGL (y₁ y₂ x : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) : GL(2, ℝ)⁺ :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![y₁, x; 0, y₂] (by
    rw [Matrix.det_fin_two_of]; simp [mul_ne_zero hy₁.ne' hy₂.ne']), by
    change 0 < (!![y₁, x; 0, y₂] : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [Matrix.det_fin_two_of]; simp [mul_pos hy₁ hy₂]⟩

/-- Underlying matrix of `upperTriPosGL y₁ y₂ x hy₁ hy₂`. -/
@[simp] theorem coe_upperTriPosGL (y₁ y₂ x : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ((upperTriPosGL y₁ y₂ x hy₁ hy₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![y₁, x; 0, y₂] := by rfl

/-- Left upper-triangular transformation law for `ModularForm.realAnalyticChar` on `GL(2, ℝ)⁺`. -/
theorem realAnalyticChar_upperTriPosGL_mul (q : ℤ) (s₁ s₂ : ℂ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) (x : ℝ) (g : GL(2, ℝ)⁺) :
    ModularForm.realAnalyticChar q s₁ s₂ (upperTriPosGL y₁ y₂ x hy₁ hy₂ * g) =
      (y₁ : ℂ) ^ (s₁ + 1 / 2) * (y₂ : ℂ) ^ (s₂ - 1 / 2) *
        ModularForm.realAnalyticChar q s₁ s₂ g := by
  set b := upperTriPosGL y₁ y₂ x hy₁ hy₂
  have hbg_det : ((b * g : GL(2, ℝ)⁺).1 : Matrix (Fin 2) (Fin 2) ℝ).det =
      (y₁ * y₂) * (g.1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
    change ((b.1 : Matrix (Fin 2) (Fin 2) ℝ) * (g.1 : Matrix (Fin 2) (Fin 2) ℝ)).det = _
    rw [Matrix.det_mul, coe_upperTriPosGL, Matrix.det_fin_two_of]; ring
  have hrow1 : ∀ j : Fin 2, ((b * g : GL(2, ℝ)⁺).1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j =
      y₂ * ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 j := fun j ↦ by
    change ((b.1 : Matrix (Fin 2) (Fin 2) ℝ) * (g.1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 j = _
    rw [coe_upperTriPosGL]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hy_eq : ModularForm.iwasawaY (b * g) = (y₁ / y₂) * ModularForm.iwasawaY g := by
    rw [ModularForm.iwasawaY_eq_det_div, ModularForm.iwasawaY_eq_det_div,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
      hbg_det, hrow1 0, hrow1 1]
    have hden : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 ≠ 0 := fun h0 ↦ by
      have hgY := (ModularForm.iwasawaY_pos g).ne'
      rw [ModularForm.iwasawaY_eq_det_div, h0, div_zero] at hgY; exact hgY rfl
    field_simp [hy₂.ne', hden]
  have hrot_eq : ModularForm.iwasawaRotFactor (b * g) = ModularForm.iwasawaRotFactor g := by
    rw [ModularForm.iwasawaRotFactor_def, ModularForm.iwasawaRotFactor_def]
    set g10 := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    set g11 := ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    rw [hrow1 0, hrow1 1, show (y₂ * g10) ^ 2 + (y₂ * g11) ^ 2 = y₂ ^ 2 * (g10 ^ 2 + g11 ^ 2) by
      ring, Real.sqrt_mul (sq_nonneg y₂), Real.sqrt_sq hy₂.le]; push_cast
    have hy2c : (y₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy₂.ne'
    calc ((y₂ : ℂ) * (g11 : ℂ) - Complex.I * ((y₂ : ℂ) * (g10 : ℂ))) /
          ((y₂ : ℂ) * ↑(Real.sqrt (g10 ^ 2 + g11 ^ 2)))
        = ((y₂ : ℂ) * ((g11 : ℂ) - Complex.I * (g10 : ℂ))) /
            ((y₂ : ℂ) * ↑(Real.sqrt (g10 ^ 2 + g11 ^ 2))) := by ring
      _ = ((g11 : ℂ) - Complex.I * (g10 : ℂ)) / ↑(Real.sqrt (g10 ^ 2 + g11 ^ 2)) :=
            mul_div_mul_left _ _ hy2c
  have hscale : (ModularForm.iwasawaScale (b * g) : ℂ) ^ (s₁ + s₂) =
      (y₁ : ℂ) ^ ((s₁ + s₂) / 2) * (y₂ : ℂ) ^ ((s₁ + s₂) / 2) *
        (ModularForm.iwasawaScale g : ℂ) ^ (s₁ + s₂) := by
    have hsc_real : ModularForm.iwasawaScale (b * g) =
        (Real.sqrt y₁ * Real.sqrt y₂) * ModularForm.iwasawaScale g := by
      rw [ModularForm.iwasawaScale_def, ModularForm.iwasawaScale_def,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply, hbg_det,
        Real.sqrt_mul (mul_pos hy₁ hy₂).le, Real.sqrt_mul hy₁.le]
    rw [hsc_real, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_nonneg
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (ModularForm.iwasawaScale_pos g).le,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
      show (Real.sqrt y₁ : ℂ) = ↑((y₁ : ℝ) ^ (1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, one_div],
      show (Real.sqrt y₂ : ℂ) = ↑((y₂ : ℝ) ^ (1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, one_div],
      ← Complex.cpow_mul_ofReal_nonneg hy₁.le (1 / 2) (s₁ + s₂),
      ← Complex.cpow_mul_ofReal_nonneg hy₂.le (1 / 2) (s₁ + s₂),
      show ((1 / 2 : ℝ) : ℂ) * (s₁ + s₂) = (s₁ + s₂) / 2 by push_cast; ring]
  have hy_cpow : (ModularForm.iwasawaY (b * g) : ℂ) ^ ((s₁ - s₂ + 1) / 2) =
      (y₁ : ℂ) ^ ((s₁ - s₂ + 1) / 2) * (y₂ : ℂ) ^ (-((s₁ - s₂ + 1) / 2)) *
        (ModularForm.iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) := by
    rw [hy_eq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (div_pos hy₁ hy₂).le
        (ModularForm.iwasawaY_pos g).le, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hy₁.le hy₂.le, div_eq_mul_inv, ← Complex.cpow_neg (y₂ : ℂ)]
  rw [ModularForm.realAnalyticChar_def, ModularForm.realAnalyticChar_def, hscale, hy_cpow, hrot_eq]
  have hy1_comb : (y₁ : ℂ) ^ ((s₁ + s₂) / 2) * (y₁ : ℂ) ^ ((s₁ - s₂ + 1) / 2) =
      (y₁ : ℂ) ^ (s₁ + 1 / 2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy₁.ne'),
      show (s₁ + s₂) / 2 + (s₁ - s₂ + 1) / 2 = s₁ + 1 / 2 by ring]
  have hy2_comb : (y₂ : ℂ) ^ ((s₁ + s₂) / 2) * (y₂ : ℂ) ^ (-((s₁ - s₂ + 1) / 2)) =
      (y₂ : ℂ) ^ (s₂ - 1 / 2) := by
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy₂.ne'),
      show (s₁ + s₂) / 2 + -((s₁ - s₂ + 1) / 2) = s₂ - 1 / 2 by ring]
  rw [show (y₁ : ℂ) ^ ((s₁ + s₂) / 2) * (y₂ : ℂ) ^ ((s₁ + s₂) / 2) *
      (ModularForm.iwasawaScale g : ℂ) ^ (s₁ + s₂) * ((y₁ : ℂ) ^ ((s₁ - s₂ + 1) / 2) *
      (y₂ : ℂ) ^ (-((s₁ - s₂ + 1) / 2)) * (ModularForm.iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2)) *
      (ModularForm.iwasawaRotFactor g) ^ q = ((y₁ : ℂ) ^ ((s₁ + s₂) / 2) *
      (y₁ : ℂ) ^ ((s₁ - s₂ + 1) / 2)) * ((y₂ : ℂ) ^ ((s₁ + s₂) / 2) *
      (y₂ : ℂ) ^ (-((s₁ - s₂ + 1) / 2))) * ((ModularForm.iwasawaScale g : ℂ) ^ (s₁ + s₂) *
      (ModularForm.iwasawaY g : ℂ) ^ ((s₁ - s₂ + 1) / 2) *
      (ModularForm.iwasawaRotFactor g) ^ q) by ring, hy1_comb, hy2_comb]

/-- Full parabolic subgroup $\Gamma^\infty = \mathrm{SL}(2, \mathbb{Z}) \cap B(\mathbb{Q}) =
\{\gamma \in \mathrm{SL}(2, \mathbb{Z}) : \gamma_{1,0} = 0\}$. -/
def gammaInftyFullSL : Subgroup SL(2, ℤ) where
  carrier := {γ : SL(2, ℤ) | γ 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change (a * b) 1 0 = 0; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two]; rw [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb]; ring
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a⁻¹ 1 0 = 0
    rw [Matrix.SpecialLinearGroup.inv_apply_one_zero, show a 1 0 = 0 from ha, neg_zero]

/-- Characterization of $\Gamma^\infty$: $\gamma \in \Gamma^\infty$ iff $\gamma = \pm T^n$. -/
theorem mem_gammaInftyFullSL_iff (γ : SL(2, ℤ)) :
    γ ∈ gammaInftyFullSL ↔ ∃ (b : Bool) (n : ℤ), γ = (if b then (-1 : SL(2, ℤ)) else 1) *
      ModularGroup.T ^ n := by
  constructor
  · intro hγ; have h10 : γ 1 0 = 0 := hγ
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
    rw [h10, mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · exact ⟨false, γ 0 1, by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_T_zpow, h00, h10, h11]⟩
    · exact ⟨true, -(γ 0 1), by ext i j; fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_T_zpow, h00, h10, h11]⟩
  · rintro ⟨b, n, rfl⟩
    change ((if b then (-1 : SL(2, ℤ)) else 1) * ModularGroup.T ^ n) 1 0 = 0
    cases b <;> simp [ModularGroup.coe_T_zpow]

/-- Right coset space $\Gamma^\infty \backslash \mathrm{SL}(2, \mathbb{Z})$. -/
abbrev gammaInftyFullCosets : Type := Quotient (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ))

private theorem orbitRel_gammaInftyFullSL_iff (γ₁ γ₂ : SL(2, ℤ)) :
    (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) γ₁ γ₂ ↔
      (γ₁ 1 0 = γ₂ 1 0 ∧ γ₁ 1 1 = γ₂ 1 1) ∨ (γ₁ 1 0 = -(γ₂ 1 0) ∧ γ₁ 1 1 = -(γ₂ 1 1)) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; constructor
  · rintro ⟨⟨h, hh⟩, hmul⟩; obtain ⟨b, n, rfl⟩ := (mem_gammaInftyFullSL_iff h).mp hh
    have h1 : (if b then (-1 : SL(2, ℤ)) else 1) * ModularGroup.T ^ n * γ₂ = γ₁ := hmul
    rw [← h1]; cases b
    · left; simp
    · right; simp only [↓reduceIte, neg_mul, one_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.neg_apply, ModularGroup.coe_T_zpow,
        Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · rintro (h | h)
    · have horb := (ModularForm.orbitRel_gammaInftySL_iff γ₁ γ₂).mpr h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horb
      obtain ⟨⟨k, hk⟩, hmul⟩ := horb; obtain ⟨n, rfl⟩ := (ModularForm.mem_gammaInftySL_iff k).mp hk
      exact ⟨⟨ModularGroup.T ^ n, (mem_gammaInftyFullSL_iff _).mpr ⟨false, n, by simp⟩⟩, hmul⟩
    · have hneg := (ModularForm.orbitRel_gammaInftySL_iff γ₁ (-γ₂)).mpr
        ⟨by simpa using h.1, by simpa using h.2⟩
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hneg
      obtain ⟨⟨k, hk⟩, hmul⟩ := hneg; obtain ⟨n, rfl⟩ := (ModularForm.mem_gammaInftySL_iff k).mp hk
      refine ⟨⟨(-1 : SL(2, ℤ)) * ModularGroup.T ^ n,
        (mem_gammaInftyFullSL_iff _).mpr ⟨true, n, by simp⟩⟩, ?_⟩
      change ((-1 : SL(2, ℤ)) * ModularGroup.T ^ n) * γ₂ = γ₁
      calc ((-1 : SL(2, ℤ)) * ModularGroup.T ^ n) * γ₂
          = ModularGroup.T ^ n * (-γ₂) := by ext i j; fin_cases i <;> fin_cases j <;> simp
        _ = γ₁ := hmul

/-- Left invariance of `ModularForm.realAnalyticChar` under `gammaInftyFullSL` for even `q`. -/
theorem realAnalyticChar_gammaInftyFull_well_def {q : ℤ} (hq : Even q) (s₁ s₂ : ℂ)
    (g : GL(2, ℝ)⁺) (γ₁ γ₂ : SL(2, ℤ))
    (h : (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) γ₁ γ₂) :
    ModularForm.realAnalyticChar q s₁ s₂ ((↑(γ₁ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) =
      ModularForm.realAnalyticChar q s₁ s₂ ((↑(γ₂ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) := by
  rw [orbitRel_gammaInftyFullSL_iff] at h; rcases h with hpos | hneg
  · simpa [ModularForm.realAnalyticCharQuot_mk] using congr_arg
      (fun x ↦ ModularForm.realAnalyticCharQuot q s₁ s₂ x g)
      (Quotient.sound ((ModularForm.orbitRel_gammaInftySL_iff γ₁ γ₂).mpr hpos))
  · have h1 := congr_arg (fun x ↦ ModularForm.realAnalyticCharQuot q s₁ s₂ x g)
      (Quotient.sound ((ModularForm.orbitRel_gammaInftySL_iff γ₁ (-γ₂)).mpr
        ⟨by simpa using hneg.1, by simpa using hneg.2⟩))
    simp only [ModularForm.realAnalyticCharQuot_mk] at h1
    have hcast : (↑((-γ₂ : SL(2, ℤ)) : SL(2, ℝ)) : GL(2, ℝ)⁺) * g =
        -((↑(γ₂ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g) := by
      ext i j; simp [Matrix.SpecialLinearGroup.coe_neg]
    rw [h1, hcast, ModularForm.realAnalyticChar_neg, hq.neg_one_zpow, one_mul]

/-- **Definition 31**: Parabolic Eisenstein series $(E.f_q)(g, s_1, s_2) =
2 \sum_{\gamma \in \Gamma^\infty \backslash \mathrm{SL}(2, \mathbb{Z})} f_q(\gamma g, s_1, s_2)$
for even weight $q$ (vanishing for odd $q$). -/
noncomputable def eisensteinFullParabolic (q : ℤ) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) : ℂ :=
  by classical
  exact if hq : Even q then 2 * ∑' c : gammaInftyFullCosets,
    Quotient.liftOn (s := MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) c
      (fun γ ↦ ModularForm.realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g))
      (fun γ₁ γ₂ h ↦ realAnalyticChar_gammaInftyFull_well_def hq s₁ s₂ g γ₁ γ₂ h) else 0

/-- Definitional unfolding of `eisensteinFullParabolic` for even `q`. -/
theorem eisensteinFullParabolic_eq_of_even {q : ℤ} (hq : Even q) (s₁ s₂ : ℂ) (g : GL(2, ℝ)⁺) :
    eisensteinFullParabolic q s₁ s₂ g = 2 * ∑' c : gammaInftyFullCosets,
      Quotient.liftOn (s := MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) c
        (fun γ ↦ ModularForm.realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g))
        (fun γ₁ γ₂ h ↦ realAnalyticChar_gammaInftyFull_well_def hq s₁ s₂ g γ₁ γ₂ h) := by
  classical exact dite_eq_left hq

/-- **Definition 31 bridge**: for even `q` and `1 < ((s₁ - s₂ + 1) / 2).re`,
`eisensteinFullParabolic q s₁ s₂ g = ModularForm.realAnalyticEisenstein q s₁ s₂ g`. -/
theorem eisensteinFullParabolic_eq_realAnalyticEisenstein {q : ℤ} (hq : Even q) {s₁ s₂ : ℂ}
    (hs : 1 < ((s₁ - s₂ + 1) / 2).re) (g : GL(2, ℝ)⁺) :
    eisensteinFullParabolic q s₁ s₂ g = ModularForm.realAnalyticEisenstein q s₁ s₂ g := by
  classical
  let proj : ModularForm.gammaInftyCosets → gammaInftyFullCosets :=
    Quotient.map id (fun γ₁ γ₂ h ↦ by
      change (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ₁ γ₂ at h
      rw [ModularForm.orbitRel_gammaInftySL_iff] at h
      exact (orbitRel_gammaInftyFullSL_iff γ₁ γ₂).mpr (Or.inl h))
  let term : gammaInftyFullCosets → ℂ := fun c ↦
    Quotient.liftOn (s := MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) c
      (fun γ ↦ ModularForm.realAnalyticChar q s₁ s₂ ((↑(γ : SL(2, ℝ)) : GL(2, ℝ)⁺) * g))
      (fun γ₁ γ₂ h ↦ realAnalyticChar_gammaInftyFull_well_def hq s₁ s₂ g γ₁ γ₂ h)
  have hterm_proj : ∀ c : ModularForm.gammaInftyCosets,
      ModularForm.realAnalyticCharQuot q s₁ s₂ c g = term (proj c) := fun c ↦
    Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) c fun γ ↦ by
      change ModularForm.realAnalyticCharQuot q s₁ s₂
        (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ) g =
        term (Quotient.mk (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) γ)
      rw [ModularForm.realAnalyticCharQuot_mk]; rfl
  have hfib_card : ∀ d : gammaInftyFullCosets, Nat.card (proj ⁻¹' {d}) = 2 := fun d ↦
    Quotient.inductionOn (s := MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) d fun γ ↦ by
      let c₁ := Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ
      let c₂ := Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) (-γ)
      have hc_ne : c₁ ≠ c₂ := fun h ↦ by
        have h' : (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) γ (-γ) := Quotient.exact h
        rw [ModularForm.orbitRel_gammaInftySL_iff] at h'
        have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
        have h10 : γ 1 0 = 0 := by have := h'.1; simp at this; omega
        have h11 : γ 1 1 = 0 := by have := h'.2; simp at this; omega
        rw [h10, h11] at hdet; omega
      have hpre : (proj ⁻¹' {Quotient.mk (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) γ}) =
          ({c₁, c₂} : Set ModularForm.gammaInftyCosets) := by
        ext c; refine Quotient.inductionOn (s := MulAction.orbitRel ModularForm.gammaInftySL
          SL(2, ℤ)) c fun σ ↦ ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
        change proj (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) σ) =
            Quotient.mk (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) γ ↔
          Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) σ = c₁ ∨
            Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) σ = c₂
        have hL : proj (Quotient.mk (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) σ) =
            Quotient.mk (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) σ := rfl
        rw [hL, Quotient.eq, Quotient.eq, Quotient.eq]
        change (MulAction.orbitRel gammaInftyFullSL SL(2, ℤ)) σ γ ↔
          (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) σ γ ∨
            (MulAction.orbitRel ModularForm.gammaInftySL SL(2, ℤ)) σ (-γ)
        rw [orbitRel_gammaInftyFullSL_iff, ModularForm.orbitRel_gammaInftySL_iff,
          ModularForm.orbitRel_gammaInftySL_iff]; simp [Matrix.SpecialLinearGroup.coe_neg]
      rw [hpre]
      have hEquiv : (({c₁, c₂} : Set ModularForm.gammaInftyCosets)) ≃ Bool :=
        { toFun := fun x ↦ if x.1 = c₁ then false else true
          invFun := fun b ↦ match b with | false => ⟨c₁, by simp⟩ | true => ⟨c₂, by simp⟩
          left_inv := by rintro ⟨x, hx | hx⟩; · simp [hx]
                         · have hxs : x = c₂ := hx; subst hxs; simp [hc_ne.symm]
          right_inv := by intro b; cases b <;> simp [hc_ne.symm] }
      rw [Nat.card_congr hEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hfib := (ModularForm.summable_realAnalyticEisenstein q hs g).hasSum.tsum_fiberwise proj
  rw [ModularForm.realAnalyticEisenstein_def, ← hfib.tsum_eq, eisensteinFullParabolic_eq_of_even hq]
  have hcongr : ∀ d : gammaInftyFullCosets,
      (∑' c : proj ⁻¹' {d}, ModularForm.realAnalyticCharQuot q s₁ s₂ c.1 g) =
        2 * term d := fun d ↦ by
    rw [tsum_congr (fun c : proj ⁻¹' {d} ↦ by rw [hterm_proj c.1, Set.mem_singleton_iff.mp c.2]),
      tsum_const, nsmul_eq_mul, hfib_card d]; norm_cast
  have hsum_term : Summable term := by
    simpa using ((hfib.summable).congr fun d ↦ hcongr d).mul_left ((2 : ℂ)⁻¹)
  rw [tsum_congr hcongr, hsum_term.tsum_mul_left]

/-- **Theorem 32**: Functional equation of the completed real-analytic Eisenstein series
$(E^\sharp.f_q)(g, s)$ for every $q \in \mathbb{Z}$, $g \in \mathrm{GL}(2, \mathbb{R})^+$,
and $s \in \mathbb{C} \setminus \mathbb{Z}$ (lines 734–760). -/
theorem sharpEisenstein_functional_equation (q : ℤ) (g : GL(2, ℝ)⁺) {s : ℂ}
    (hs : ∀ n : ℤ, s ≠ n) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ModularForm.sharpRealAnalyticEisensteinCont q g s =
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        (Complex.Gamma s ^ 2 * (-Complex.I) ^ q /
          (Complex.Gamma (s + (q : ℂ) / 2) * Complex.Gamma (s - (q : ℂ) / 2))) *
        ModularForm.sharpRealAnalyticEisensteinCont q g (1 - s) :=
  ModularForm.sharpRealAnalyticEisensteinCont_functional_equation q g hs

/-- Classical $q = 0$ specialization of Theorem 32 (line 761):
$\pi^{-s}\Gamma(s)(E^\sharp.f_0)(g, s) = \pi^{-(1-s)}\Gamma(1-s)(E^\sharp.f_0)(g, 1 - s)$. -/
theorem sharpEisenstein_zero_functional_equation (g : GL(2, ℝ)⁺) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ModularForm.sharpRealAnalyticEisensteinCont 0 g s =
      (Real.pi : ℂ) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        ModularForm.sharpRealAnalyticEisensteinCont 0 g (1 - s) := by
  have h := sharpEisenstein_functional_equation 0 g hs
  have hs0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m ↦ by simpa using hs (-(m : ℤ))
  have hratio : Complex.Gamma s ^ 2 * (-Complex.I) ^ (0 : ℤ) /
      (Complex.Gamma (s + ((0 : ℤ) : ℂ) / 2) * Complex.Gamma (s - ((0 : ℤ) : ℂ) / 2)) = 1 := by
    simp only [Int.cast_zero, zero_div, add_zero, sub_zero, zpow_zero, mul_one, sq]
    exact div_self (mul_ne_zero hs0 hs0)
  rwa [hratio, mul_one] at h

end EisensteinAndFunctionalEquation

/-! ### 6. Open Conjectures (Conjecture 30 and Conjecture 41) -/

section OpenConjectures

/-- **Conjecture 30** (Section 4, lines 698–700): if $r \in C(\mathbb{R}/2\pi\mathbb{Z},
(0, \infty))$ is non-constant with infinitely many nonzero Fourier coefficients $\hat{r}(n)$,
then $Z_r(s) = Z_{g \cdot r}(s)$ (for $\mathrm{Re}(s) > 1$) holds iff
$g \in \mathrm{O}(2, \mathbb{Z})$. -/
def gl2StabilizerConjecture : Prop :=
  ∀ r : C(Real.Angle, Set.Ioi (0 : ℝ)), (∃ θ₁ θ₂ : Real.Angle, r θ₁ ≠ r θ₂) →
    {n : ℤ | fourierCoeff (fun θ : Real.Angle ↦ ((r θ : ℝ) : ℂ)) n ≠ 0}.Infinite →
    ∀ g : GL (Fin 2) ℝ, (∀ s : ℂ, 1 < s.re → hlawkaZeta r s = hlawkaZeta (gl2ActRadius g r) s) ↔
      (g.1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ ∀ i j : Fin 2, ∃ z : ℤ, g.1 i j = (z : ℝ))

/-- Definitional unfolding of `gl2StabilizerConjecture`. -/
theorem gl2StabilizerConjecture_def :
    gl2StabilizerConjecture ↔
      ∀ r : C(Real.Angle, Set.Ioi (0 : ℝ)), (∃ θ₁ θ₂ : Real.Angle, r θ₁ ≠ r θ₂) →
        {n : ℤ | fourierCoeff (fun θ : Real.Angle ↦ ((r θ : ℝ) : ℂ)) n ≠ 0}.Infinite →
        ∀ g : GL (Fin 2) ℝ,
          (∀ s : ℂ, 1 < s.re → hlawkaZeta r s = hlawkaZeta (gl2ActRadius g r) s) ↔
            (g.1 ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ ∀ i j : Fin 2, ∃ z : ℤ, g.1 i j = (z : ℝ)) :=
  Iff.rfl

/-- **Conjecture 41** (Section 7, lines 964–966): if $r \in C^1(\mathbb{R}/2\pi\mathbb{Z},
(0, \infty))$ and $Z_r(s) = Z_{r^\ast}(s)$ (for $\mathrm{Re}(s) > 1$), then $r^\ast$ lies in
the $\mathrm{GL}(2, \mathbb{R})$-orbit of $r$. -/
def c1OrbitConjecture : Prop :=
  ∀ r r_star : C(Real.Angle, Set.Ioi (0 : ℝ)),
    ContDiff ℝ 1 (fun t : ℝ ↦ (r (t : Real.Angle) : ℝ)) →
    (∀ s : ℂ, 1 < s.re → hlawkaZeta r s = hlawkaZeta r_star s) →
    ∃ g : GL (Fin 2) ℝ, r_star = gl2ActRadius g r

/-- Definitional unfolding of `c1OrbitConjecture`. -/
theorem c1OrbitConjecture_def :
    c1OrbitConjecture ↔
      ∀ r r_star : C(Real.Angle, Set.Ioi (0 : ℝ)),
        ContDiff ℝ 1 (fun t : ℝ ↦ (r (t : Real.Angle) : ℝ)) →
        (∀ s : ℂ, 1 < s.re → hlawkaZeta r s = hlawkaZeta r_star s) →
        ∃ g : GL (Fin 2) ℝ, r_star = gl2ActRadius g r :=
  Iff.rfl

end OpenConjectures

end Papers.arxiv_1810_00382
