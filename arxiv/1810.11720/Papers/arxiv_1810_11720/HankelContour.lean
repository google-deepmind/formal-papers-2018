module

/- Source paper attribution (adapted work):
   Adapted from: Dimiter Prodanov, "Regularized integral representations of the
   reciprocal Gamma function", arXiv:1810.11720 (v1), https://arxiv.org/abs/1810.11720.
   Copyright (c) 2018 Dimiter Prodanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Hankel Contour Parameterizations and Heine's Keyhole Reciprocal Gamma Integral

This module defines the angled Hankel contour parameterization $\Gamma_{\theta, \kappa}$ and
oriented contour integrals, together with the slit-lip keyhole Hankel integral for the reciprocal
Gamma function $1 / \Gamma(z)$ (Section 2 of Dimiter Prodanov, *Regularized integral
representations of the reciprocal $\Gamma$ function*, `arXiv:1810.11720v1`).

## Main declarations

- **Angled Hankel contour parameterization and integrals**:
  - `Papers.arxiv_1810_11720.Complex.hankelRayPoint`,
    `Papers.arxiv_1810_11720.Complex.hankelArcPoint`,
    `Papers.arxiv_1810_11720.Complex.hankelRayTangent`,
    `Papers.arxiv_1810_11720.Complex.hankelArcTangent`: ray and circular-arc points and tangents
    along $\Gamma_{\theta, \kappa}$.
  - `Papers.arxiv_1810_11720.Complex.hankelContourIntegral`,
    `Papers.arxiv_1810_11720.Complex.IsHankelContourIntegrable`: oriented Bochner contour integral
    and branchwise integrability along $\Gamma_{\theta, \kappa}$, with linearity and congruence API.
- **Heine's slit-lip keyhole contour integral for $1 / \Gamma(z)$**:
  - `Papers.arxiv_1810_11720.Complex.hankelLowerRayIntegrand`,
    `Papers.arxiv_1810_11720.Complex.hankelCircleIntegrand`,
    `Papers.arxiv_1810_11720.Complex.hankelUpperRayIntegrand`,
    `Papers.arxiv_1810_11720.Complex.hankelIntegral`: slit-lip keyhole branch integrands and
    improper integral around $(-\infty, 0]$.
  - `Papers.arxiv_1810_11720.Complex.integrableOn_exp_neg_mul_cpow_Ici`,
    `Papers.arxiv_1810_11720.Complex.hankelIntegral_eq_sin_add_circle`,
    `Papers.arxiv_1810_11720.Complex.differentiable_hankelIntegral`,
    `Papers.arxiv_1810_11720.Complex.hankelIntegral_eq_of_pos`,
    `Papers.arxiv_1810_11720.Complex.hankelIntegral_eq_inv_Gamma`: branch-jump sine identity,
    entirety, radius invariance, and Heine's formula `hankelIntegral r z = (Complex.Gamma z)⁻¹`.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_1810_11720

namespace Complex

open _root_.Complex

/-! ### Angled Hankel contour parameterization -/

/-- Ray point $r e^{i \theta}$ on a Hankel contour ray at angle $\theta$. -/
noncomputable def hankelRayPoint (θ r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

/-- Explicit formula for `hankelRayPoint`. -/
theorem hankelRayPoint_def (θ r : ℝ) :
    hankelRayPoint θ r = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- Circular arc point $\kappa e^{i \varphi}$ of radius $\kappa$ and angle $\varphi$. -/
noncomputable def hankelArcPoint (κ φ : ℝ) : ℂ :=
  (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Explicit formula for `hankelArcPoint`. -/
theorem hankelArcPoint_def (κ φ : ℝ) :
    hankelArcPoint κ φ = (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  rfl

/-- Unit tangent vector $e^{i \theta}$ along a Hankel contour ray at angle $\theta$. -/
noncomputable def hankelRayTangent (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

/-- Explicit formula for `hankelRayTangent`. -/
theorem hankelRayTangent_def (θ : ℝ) :
    hankelRayTangent θ = Complex.exp (Complex.I * (θ : ℂ)) := by
  rfl

/-- Tangent vector $i \kappa e^{i \varphi}$ along the circular arc of radius $\kappa$. -/
noncomputable def hankelArcTangent (κ φ : ℝ) : ℂ :=
  Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Explicit formula for `hankelArcTangent`. -/
theorem hankelArcTangent_def (κ φ : ℝ) :
    hankelArcTangent κ φ = Complex.I * (κ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  rfl

/-- Norm of `hankelRayPoint θ r` for $r \ge 0$. -/
@[simp, grind =]
theorem norm_hankelRayPoint (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖hankelRayPoint θ r‖ = r := by
  rw [hankelRayPoint_def, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]

/-- Real part of `hankelRayPoint θ r`. -/
@[simp, grind =]
theorem re_hankelRayPoint (θ r : ℝ) :
    (hankelRayPoint θ r).re = r * Real.cos θ := by
  rw [hankelRayPoint_def, mul_comm Complex.I]
  simp [Complex.exp_ofReal_mul_I_re]

/-- Norm of `hankelArcPoint κ φ` for $\kappa \ge 0$. -/
@[simp, grind =]
theorem norm_hankelArcPoint {κ : ℝ} (φ : ℝ) (hκ : 0 ≤ κ) :
    ‖hankelArcPoint κ φ‖ = κ :=
  norm_hankelRayPoint φ hκ

/-- Real part of `hankelArcPoint κ φ`. -/
@[simp, grind =]
theorem re_hankelArcPoint (κ φ : ℝ) :
    (hankelArcPoint κ φ).re = κ * Real.cos φ :=
  re_hankelRayPoint φ κ

/-- Unit norm of `hankelRayTangent θ`. -/
@[simp, grind =]
theorem norm_hankelRayTangent (θ : ℝ) : ‖hankelRayTangent θ‖ = 1 := by
  rw [hankelRayTangent_def, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Norm of `hankelArcTangent κ φ` for $\kappa \ge 0$. -/
@[simp, grind =]
theorem norm_hankelArcTangent {κ : ℝ} (φ : ℝ) (hκ : 0 ≤ κ) :
    ‖hankelArcTangent κ φ‖ = κ := by
  rw [hankelArcTangent_def, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hκ]

/-- Principal argument of `hankelRayPoint θ r` for $r > 0$ and $\theta \in (-\pi, \pi]$. -/
theorem arg_hankelRayPoint {θ r : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (hankelRayPoint θ r).arg = θ := by
  rw [hankelRayPoint_def, mul_comm Complex.I, Complex.exp_mul_I,
    Complex.arg_mul_cos_add_sin_mul_I hr hθ]

/-- Principal argument of `hankelArcPoint κ φ` for $\kappa > 0$ and $\varphi \in (-\pi, \pi]$. -/
theorem arg_hankelArcPoint {κ φ : ℝ} (hκ : 0 < κ) (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (hankelArcPoint κ φ).arg = φ :=
  arg_hankelRayPoint hκ hφ

/-! ### Oriented Hankel contour integrals and integrability -/

section ContourIntegrals

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Oriented contour integral $\int_{\Gamma_{\theta, \kappa}} F(z) \, dz$ along the lower ray
$\arg z = -\theta$ (from $\infty$ to $\kappa$), the circular arc $|z| = \kappa$
($\varphi \in [-\theta, \theta]$), and the upper ray $\arg z = \theta$ (from $\kappa$ to
$\infty$). -/
noncomputable def hankelContourIntegral (θ κ : ℝ) (F : ℂ → H) : H :=
  (∫ r in Set.Ici κ, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
    (∫ φ in Set.Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)) +
    (∫ r in Set.Ici κ, hankelRayTangent θ • F (hankelRayPoint θ r))

/-- Explicit sum-of-branches formula for `hankelContourIntegral`. -/
theorem hankelContourIntegral_def (θ κ : ℝ) (F : ℂ → H) :
    hankelContourIntegral θ κ F =
      (∫ r in Set.Ici κ, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
        (∫ φ in Set.Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)) +
        (∫ r in Set.Ici κ, hankelRayTangent θ • F (hankelRayPoint θ r)) := by
  rfl

/-- Branchwise Bochner integrability of $F$ along the angled Hankel contour
$\Gamma_{\theta, \kappa}$. -/
def IsHankelContourIntegrable (θ κ : ℝ) (F : ℂ → H) : Prop :=
  IntegrableOn (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Set.Ici κ) ∧
    IntegrableOn (fun φ ↦ hankelArcTangent κ φ • F (hankelArcPoint κ φ))
      (Set.Icc (-θ) θ) ∧
    IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Set.Ici κ)

/-- Definitional branchwise characterization of `IsHankelContourIntegrable`. -/
theorem isHankelContourIntegrable_iff (θ κ : ℝ) (F : ℂ → H) :
    IsHankelContourIntegrable θ κ F ↔
      IntegrableOn
        (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Set.Ici κ) ∧
      IntegrableOn
        (fun φ ↦ hankelArcTangent κ φ • F (hankelArcPoint κ φ)) (Set.Icc (-θ) θ) ∧
      IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Set.Ici κ) := by
  rfl

/-- The Hankel contour integral of the zero function vanishes. -/
@[simp]
theorem hankelContourIntegral_zero (θ κ : ℝ) :
    hankelContourIntegral θ κ (fun _ : ℂ ↦ (0 : H)) = 0 := by
  simp [hankelContourIntegral_def]

/-- Scalar homogeneity of `hankelContourIntegral`. -/
theorem hankelContourIntegral_smul (θ κ : ℝ) (c : ℂ) (F : ℂ → H) :
    hankelContourIntegral θ κ (fun z ↦ c • F z) = c • hankelContourIntegral θ κ F := by
  simp only [hankelContourIntegral_def, smul_comm _ c, integral_smul, smul_add]

/-- Additivity of `hankelContourIntegral` for contour-integrable integrands. -/
theorem hankelContourIntegral_add {θ κ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsHankelContourIntegrable θ κ F₁) (h₂ : IsHankelContourIntegrable θ κ F₂) :
    hankelContourIntegral θ κ (fun z ↦ F₁ z + F₂ z) =
      hankelContourIntegral θ κ F₁ + hankelContourIntegral θ κ F₂ := by
  simp only [hankelContourIntegral_def, smul_add, integral_add h₁.1 h₂.1,
    integral_add h₁.2.1 h₂.2.1, integral_add h₁.2.2 h₂.2.2]
  abel

/-- Subtraction law for `hankelContourIntegral` on contour-integrable integrands. -/
theorem hankelContourIntegral_sub {θ κ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsHankelContourIntegrable θ κ F₁) (h₂ : IsHankelContourIntegrable θ κ F₂) :
    hankelContourIntegral θ κ (fun z ↦ F₁ z - F₂ z) =
      hankelContourIntegral θ κ F₁ - hankelContourIntegral θ κ F₂ := by
  simp only [hankelContourIntegral_def, smul_sub, integral_sub h₁.1 h₂.1,
    integral_sub h₁.2.1 h₂.2.1, integral_sub h₁.2.2 h₂.2.2]
  abel

/-- Scalar scaling preserves `IsHankelContourIntegrable`. -/
theorem isHankelContourIntegrable_smul {θ κ : ℝ} (c : ℂ) {F : ℂ → H}
    (hF : IsHankelContourIntegrable θ κ F) :
    IsHankelContourIntegrable θ κ (fun z ↦ c • F z) := by
  rw [isHankelContourIntegrable_iff] at hF ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact IntegrableOn.congr_fun (hF.1.smul c)
      (fun _ _ ↦ smul_comm c _ _) measurableSet_Ici
  · exact IntegrableOn.congr_fun (hF.2.1.smul c)
      (fun _ _ ↦ smul_comm c _ _) measurableSet_Icc
  · exact IntegrableOn.congr_fun (hF.2.2.smul c)
      (fun _ _ ↦ smul_comm c _ _) measurableSet_Ici

/-- Sum of two contour-integrable integrands is contour-integrable. -/
theorem isHankelContourIntegrable_add {θ κ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsHankelContourIntegrable θ κ F₁) (h₂ : IsHankelContourIntegrable θ κ F₂) :
    IsHankelContourIntegrable θ κ (fun z ↦ F₁ z + F₂ z) := by
  rw [isHankelContourIntegrable_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact (h₁.1.add h₂.1).congr_fun (fun _ _ ↦ (smul_add ..).symm) measurableSet_Ici
  · exact (h₁.2.1.add h₂.2.1).congr_fun (fun _ _ ↦ (smul_add ..).symm) measurableSet_Icc
  · exact (h₁.2.2.add h₂.2.2).congr_fun (fun _ _ ↦ (smul_add ..).symm) measurableSet_Ici

/-- Difference of two contour-integrable integrands is contour-integrable. -/
theorem isHankelContourIntegrable_sub {θ κ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsHankelContourIntegrable θ κ F₁) (h₂ : IsHankelContourIntegrable θ κ F₂) :
    IsHankelContourIntegrable θ κ (fun z ↦ F₁ z - F₂ z) := by
  rw [isHankelContourIntegrable_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact (h₁.1.sub h₂.1).congr_fun (fun _ _ ↦ (smul_sub ..).symm) measurableSet_Ici
  · exact (h₁.2.1.sub h₂.2.1).congr_fun (fun _ _ ↦ (smul_sub ..).symm) measurableSet_Icc
  · exact (h₁.2.2.sub h₂.2.2).congr_fun (fun _ _ ↦ (smul_sub ..).symm) measurableSet_Ici

private lemma hankelRayPoint_ne_zero_of_pos {φ r : ℝ} (hr : 0 < r) :
    hankelRayPoint φ r ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [norm_hankelRayPoint φ hr.le, norm_zero] at hn
  linarith

/-- Congruence of `IsHankelContourIntegrable` for integrands agreeing on $\mathbb{C} \setminus
\{0\}$ when $\kappa > 0$. -/
theorem isHankelContourIntegrable_congr_ne_zero {θ κ : ℝ} (hκ : 0 < κ) {F₁ F₂ : ℂ → H}
    (h : ∀ τ ≠ 0, F₁ τ = F₂ τ) (h₁ : IsHankelContourIntegrable θ κ F₁) :
    IsHankelContourIntegrable θ κ F₂ := by
  rw [isHankelContourIntegrable_iff] at h₁ ⊢
  refine ⟨h₁.1.congr_fun (fun r hr ↦ congrArg _ (h _ (hankelRayPoint_ne_zero_of_pos
      (hκ.trans_le hr)))) measurableSet_Ici,
    h₁.2.1.congr_fun (fun φ _ ↦ congrArg _ (h _ (by
      rw [hankelArcPoint_def, ← hankelRayPoint_def]
      exact hankelRayPoint_ne_zero_of_pos hκ))) measurableSet_Icc,
    h₁.2.2.congr_fun (fun r hr ↦ congrArg _ (h _ (hankelRayPoint_ne_zero_of_pos
      (hκ.trans_le hr)))) measurableSet_Ici⟩

/-- Congruence of `hankelContourIntegral` for integrands agreeing on $\mathbb{C} \setminus \{0\}$
when $\kappa > 0$. -/
theorem hankelContourIntegral_congr_ne_zero {θ κ : ℝ} (hκ : 0 < κ) {F₁ F₂ : ℂ → H}
    (h : ∀ τ ≠ 0, F₁ τ = F₂ τ) :
    hankelContourIntegral θ κ F₁ = hankelContourIntegral θ κ F₂ := by
  rw [hankelContourIntegral_def, hankelContourIntegral_def]
  congr 1
  · congr 1
    · exact setIntegral_congr_fun measurableSet_Ici fun r hr ↦
        congrArg _ (h _ (hankelRayPoint_ne_zero_of_pos (hκ.trans_le hr)))
    · exact setIntegral_congr_fun measurableSet_Icc fun φ _ ↦
        congrArg _ (h _ (by
          rw [hankelArcPoint_def, ← hankelRayPoint_def]
          exact hankelRayPoint_ne_zero_of_pos hκ))
  · exact setIntegral_congr_fun measurableSet_Ici fun r hr ↦
      congrArg _ (h _ (hankelRayPoint_ne_zero_of_pos (hκ.trans_le hr)))

end ContourIntegrals

/-! ### Heine's slit-lip keyhole contour integral for $1 / \Gamma(z)$ -/

/-- Lower-ray integrand $K_{-}(z; t) = e^{-t} t^{-z} e^{i \pi z}$ on the keyhole contour. -/
noncomputable def hankelLowerRayIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  Real.exp (-t) * (t : ℂ) ^ (-z) * exp (I * π * z)

/-- Arc integrand $K_{\circ}(r, z; \theta) = i r^{1 - z} e^{r e^{i \theta}} e^{i(1 - z) \theta}$.
-/
noncomputable def hankelCircleIntegrand (r : ℝ) (z : ℂ) (θ : ℝ) : ℂ :=
  I * (r : ℂ) ^ (1 - z) * exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)

/-- Upper-ray integrand $K_{+}(z; t) = -e^{-t} t^{-z} e^{-i \pi z}$ on the keyhole contour. -/
noncomputable def hankelUpperRayIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  -(Real.exp (-t) * (t : ℂ) ^ (-z) * exp (-(I * π * z)))

/-- Full improper slit-lip Hankel keyhole contour integral $I_{\mathcal{H}}(r; z)$ of loop radius
$r$. -/
noncomputable def hankelIntegral (r : ℝ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ t in Set.Ici r, hankelLowerRayIntegrand z t) +
    (∫ θ in -π..π, hankelCircleIntegrand r z θ) +
    (∫ t in Set.Ici r, hankelUpperRayIntegrand z t))

/-- Explicit formula for `hankelLowerRayIntegrand`. -/
theorem hankelLowerRayIntegrand_def (z : ℂ) (t : ℝ) :
    hankelLowerRayIntegrand z t = Real.exp (-t) * (t : ℂ) ^ (-z) * exp (I * π * z) := by
  rfl

/-- Explicit formula for `hankelCircleIntegrand`. -/
theorem hankelCircleIntegrand_def (r : ℝ) (z : ℂ) (θ : ℝ) :
    hankelCircleIntegrand r z θ =
      I * (r : ℂ) ^ (1 - z) * exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ) := by
  rfl

/-- Explicit formula for `hankelUpperRayIntegrand`. -/
theorem hankelUpperRayIntegrand_def (z : ℂ) (t : ℝ) :
    hankelUpperRayIntegrand z t = -(Real.exp (-t) * (t : ℂ) ^ (-z) * exp (-(I * π * z))) := by
  rfl

/-- Explicit formula for `hankelIntegral`. -/
theorem hankelIntegral_def (r : ℝ) (z : ℂ) :
    hankelIntegral r z = (2 * π * I)⁻¹ * ((∫ t in Set.Ici r, hankelLowerRayIntegrand z t) +
      (∫ θ in -π..π, hankelCircleIntegrand r z θ) +
      (∫ t in Set.Ici r, hankelUpperRayIntegrand z t)) := by
  rfl

private lemma exp_I_mul_sub_exp_neg_I_mul (w : ℂ) :
    exp (I * w) - exp (-(I * w)) = 2 * I * sin w := by
  rw [Complex.sin, show -w * I = -(I * w) by ring, show w * I = I * w by ring]
  linear_combination -(exp (-(I * w)) - exp (I * w)) * I_mul_I

private lemma hankelLowerRayIntegrand_add_upper (z : ℂ) (t : ℝ) :
    hankelLowerRayIntegrand z t + hankelUpperRayIntegrand z t =
      2 * I * sin (π * z) * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) := by
  rw [hankelLowerRayIntegrand, hankelUpperRayIntegrand, mul_assoc I, ← sub_eq_add_neg,
    ← mul_sub, exp_I_mul_sub_exp_neg_I_mul]
  ring

private lemma continuousOn_exp_neg_mul_cpow_Ici {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ici r) :=
  (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
    (continuous_ofReal.continuousOn.cpow_const fun _ ht ↦
      ofReal_mem_slitPlane.mpr (hr.trans_le ht))

private lemma integrableOn_exp_neg_mul_rpow_Ici {r : ℝ} (hr : 0 < r) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ s) (Set.Ici r) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <| integrable_of_isBigO_exp_neg one_half_pos
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hr.trans_le ht).ne'))
    (Real.Gamma_integrand_isLittleO s).isBigO

/-- For $r > 0$ and $z \in \mathbb{C}$, $t \mapsto e^{-t} t^{-z}$ is integrable on $[r, \infty)$.
-/
theorem integrableOn_exp_neg_mul_cpow_Ici {r : ℝ} (hr : 0 < r) (z : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) (Set.Ici r) := by
  have hmeas : AEStronglyMeasurable _ (volume.restrict (Set.Ici r)) :=
    (continuousOn_exp_neg_mul_cpow_Ici hr z).aestronglyMeasurable measurableSet_Ici
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  refine (integrableOn_exp_neg_mul_rpow_Ici hr (-z.re)).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ici
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-t)).le,
    norm_cpow_eq_rpow_re_of_pos (hr.trans_le ht), neg_re]

private lemma branch_jump_algebra (r : ℝ) (z A B : ℂ) :
    (2 * (π : ℂ) * I)⁻¹ * (2 * I * sin (π * z) * A + I * (r : ℂ) ^ (1 - z) * B) =
      sin (π * z) / π * A + (r : ℂ) ^ (1 - z) / (2 * π) * B := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp

private lemma hankelCircleIntegrand_integral (r : ℝ) (z : ℂ) :
    (∫ θ in -π..π, hankelCircleIntegrand r z θ) = I * (r : ℂ) ^ (1 - z) *
      ∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [hankelCircleIntegrand]; ring

/-- Branch-jump sine representation for `hankelIntegral` ($r > 0$, $z \in \mathbb{C}$). -/
theorem hankelIntegral_eq_sin_add_circle {r : ℝ} (hr : 0 < r) (z : ℂ) :
    hankelIntegral r z =
      sin (π * z) / π * (∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) +
        (r : ℂ) ^ (1 - z) / (2 * π) *
          (∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) := by
  have hint := integrableOn_exp_neg_mul_cpow_Ici hr z
  have h1 : IntegrableOn (hankelLowerRayIntegrand z) (Set.Ici r) := hint.mul_const _
  have h2 : IntegrableOn (hankelUpperRayIntegrand z) (Set.Ici r) := (hint.mul_const _).neg
  rw [hankelIntegral, add_right_comm, ← integral_add h1 h2]
  simp_rw [hankelLowerRayIntegrand_add_upper, integral_const_mul, hankelCircleIntegrand_integral]
  exact branch_jump_algebra r z _ _

private lemma norm_exp_mul_exp_I_le {r θ : ℝ} (hθ : θ ∈ Ι (-π) π) (w : ℂ) :
    ‖exp ((r : ℂ) * exp (I * θ)) * exp (I * w * θ)‖ ≤ Real.exp (|r| + ‖w‖ * π) := by
  rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ
  rw [norm_mul, norm_exp, norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr (add_le_add ((re_le_norm _).trans ?_) ((re_le_norm _).trans ?_))
  · rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm I, norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hθ.1.le, hθ.2⟩) (norm_nonneg w)

private lemma differentiable_hankelRayIntegral {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ
      (fun z : ℂ ↦ ∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)) := by
  intro z₀
  let A : ℝ := |z₀.re| + 1
  let F : ℂ → ℝ → ℂ := fun z t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -(Real.log t : ℂ) * F z t
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-t) * (|Real.log r| + t) * (t ^ (-A) + t ^ A)
  have hb_int : IntegrableOn bound (Set.Ici r) := by
    refine IntegrableOn.congr_fun
      (((((integrableOn_exp_neg_mul_rpow_Ici hr (-A)).const_mul |Real.log r|).add
        ((integrableOn_exp_neg_mul_rpow_Ici hr A).const_mul |Real.log r|)).add
        (integrableOn_exp_neg_mul_rpow_Ici hr (1 - A))).add
        (integrableOn_exp_neg_mul_rpow_Ici hr (1 + A))) (fun t ht ↦ ?_) measurableSet_Ici
    have ht_pos : 0 < t := hr.trans_le ht
    have hp1 : t * t ^ (-A) = t ^ (1 - A) := by
      rw [sub_eq_add_neg, Real.rpow_add ht_pos 1 (-A), Real.rpow_one]
    have hp2 : t * t ^ A = t ^ (1 + A) := by rw [Real.rpow_add ht_pos 1 A, Real.rpow_one]
    dsimp only [bound, Pi.add_apply]
    linear_combination -Real.exp (-t) * hp1 - Real.exp (-t) * hp2
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ici r)) :=
    (((continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun _ ht ↦ (hr.trans_le ht).ne')).neg).mul
      (continuousOn_exp_neg_mul_cpow_Ici hr z₀)).aestronglyMeasurable measurableSet_Ici
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦
      (continuousOn_exp_neg_mul_cpow_Ici hr z).aestronglyMeasurable measurableSet_Ici)
    (integrableOn_exp_neg_mul_cpow_Ici hr z₀) hF'_meas ?_ hb_int ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht z hz
    have ht_pos : 0 < t := hr.trans_le ht
    have hz_dist : |z.re - z₀.re| ≤ 1 := by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [sub_re] using abs_re_le_norm (z - z₀)
      exact h1.trans (dist_eq_norm z z₀ ▸ (Metric.mem_ball.mp hz).le)
    have hlog : |Real.log t| ≤ |Real.log r| + t := by
      rcases le_or_gt t 1 with ht1 | ht1
      · have hlt := Real.log_nonpos ht_pos.le ht1
        have hlrt := Real.log_le_log hr ht
        rw [abs_of_nonpos hlt, abs_of_nonpos (hlrt.trans hlt)]
        linarith
      · rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
        linarith [Real.log_le_sub_one_of_pos ht_pos, abs_nonneg (Real.log r)]
    have hrpow : t ^ (-z.re) ≤ t ^ (-A) + t ^ A := by
      rcases le_or_gt t 1 with ht1 | ht1
      · refine le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 ?_)
          (Real.rpow_nonneg ht_pos.le A)
        dsimp only [A]
        linarith [abs_le.mp hz_dist, le_abs_self z₀.re, neg_le_abs z₀.re]
      · refine le_add_of_nonneg_of_le (Real.rpow_nonneg ht_pos.le (-A))
          (Real.rpow_le_rpow_of_exponent_le ht1.le ?_)
        dsimp only [A]
        linarith [abs_le.mp hz_dist, le_abs_self z₀.re, neg_le_abs z₀.re]
    dsimp only [F', F, bound]
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos (-t)).le, norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re,
      show |Real.log t| * (Real.exp (-t) * t ^ (-z.re)) =
        Real.exp (-t) * |Real.log t| * t ^ (-z.re) by ring]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht z _
    have ht_pos : 0 < t := hr.trans_le ht
    have hd1 := (hasStrictDerivAt_const_cpow
      (Or.inl (ofReal_ne_zero.mpr ht_pos.ne'))).hasDerivAt.comp z (hasDerivAt_neg z)
    rw [← ofReal_log ht_pos.le] at hd1
    exact (hd1.const_mul (Real.exp (-t) : ℂ)).congr_deriv (by dsimp only [F', F]; ring)

private lemma differentiable_hankelCircleFactor (r : ℝ) : Differentiable ℂ
    (fun z : ℂ ↦
      ∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z θ ↦
    exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  let F' : ℂ → ℝ → ℂ := fun z θ ↦ (-I * θ) * F z θ
  let B : ℝ := π * Real.exp (|r| + (‖1 - z₀‖ + 1) * π)
  have hcontF : ∀ z : ℂ, Continuous (F z) := fun _ ↦ by dsimp only [F]; fun_prop
  have hcontF' : Continuous (F' z₀) := by dsimp only [F', F]; fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hcontF z).aestronglyMeasurable)
    ((hcontF z₀).intervalIntegrable (-π) π) hcontF'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2.differentiableAt
  · refine Eventually.of_forall fun θ hθ z hz ↦ ?_
    have hθ_abs : |θ| ≤ π := by
      have hθ' := hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ'
      exact abs_le.mpr ⟨hθ'.1.le, hθ'.2⟩
    have hz_norm : ‖1 - z‖ ≤ ‖1 - z₀‖ + 1 := by
      have hsub := norm_sub_le (1 - z₀) (z - z₀)
      rw [show (1 - z₀) - (z - z₀) = 1 - z by ring] at hsub
      linarith [dist_eq_norm z z₀ ▸ Metric.mem_ball.mp hz]
    have hF_le : ‖F z θ‖ ≤ Real.exp (|r| + (‖1 - z₀‖ + 1) * π) :=
      (norm_exp_mul_exp_I_le hθ (1 - z)).trans (Real.exp_le_exp.mpr (by gcongr))
    dsimp only [F', B]
    rw [norm_mul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    gcongr
  · refine Eventually.of_forall fun θ _ z _ ↦ ?_
    have hd_lin : HasDerivAt (fun w : ℂ ↦ I * (1 - w) * (θ : ℂ)) (-I * θ) z := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)).const_mul I).mul_const (θ : ℂ)
    exact ((hd_lin.cexp).const_mul _).congr_deriv (by dsimp only [F', F]; ring)

/-- For every fixed loop radius $r > 0$, `hankelIntegral r` is entire on $\mathbb{C}$. -/
theorem differentiable_hankelIntegral {r : ℝ} (hr : 0 < r) :
    Differentiable ℂ (hankelIntegral r) := by
  rw [funext (hankelIntegral_eq_sin_add_circle hr)]
  exact (((differentiable_id.const_mul (π : ℂ)).csin.div_const (π : ℂ)).mul
    (differentiable_hankelRayIntegral hr)).add
    ((((differentiable_const (1 : ℂ)).sub differentiable_id).const_cpow
      (Or.inl (ofReal_ne_zero.mpr hr.ne'))).div_const (2 * π) |>.mul
      (differentiable_hankelCircleFactor r))

private lemma integral_Ioc_add_Ici {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ici a)) :
    (∫ t in a..b, g t) + (∫ t in Set.Ici b, g t) = ∫ t in Set.Ici a, g t := by
  have hg_ioi : IntegrableOn g (Set.Ioi a) := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg
  rw [intervalIntegral.integral_of_le hab, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi,
    ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hg_ioi.mono_set Ioc_subset_Ioi_self) (hg_ioi.mono_set (Ioi_subset_Ioi hab)),
    Ioc_union_Ioi_eq_Ioi hab]

private lemma hasDerivAt_hankelRayIntegral_radius {r₀ : ℝ} (hr₀ : 0 < r₀) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ ∫ t in Set.Ici r, (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z))
      (-((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z))) r₀ := by
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)
  let a : ℝ := r₀ / 2
  have har₀ : a < r₀ := half_lt_self hr₀
  have hg_int : IntegrableOn g (Set.Ici a) := integrableOn_exp_neg_mul_cpow_Ici (half_pos hr₀) z
  have hg_ioi : IntegrableOn g (Set.Ioi a) := Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hg_int
  have hcont_at : ContinuousAt g r₀ :=
    (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.mul
      ((continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hr₀)).comp
        continuous_ofReal.continuousAt)
  have hd_int : HasDerivAt (fun r : ℝ ↦ ∫ t in a..r, g t) (g r₀) r₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le har₀.le).mpr
        (hg_ioi.mono_set Ioc_subset_Ioi_self))
      ⟨Set.Ioi a, Ioi_mem_nhds har₀, hg_ioi.aestronglyMeasurable⟩ hcont_at
  refine (hd_int.const_sub (∫ t in Set.Ici a, g t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds har₀] with r hr
  exact eq_sub_iff_add_eq'.mpr (integral_Ioc_add_Ici hr.le hg_int)

private lemma hasDerivAt_hankelCircle_radius {r₀ : ℝ} (hr₀ : 0 < r₀) (z : ℂ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) ^ (1 - z) / (2 * π) *
        ∫ θ in -π..π, exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))
      (sin (π * z) / π * ((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z))) r₀ := by
  let Φ : ℝ → ℝ → ℂ := fun r θ ↦
    (r : ℂ) ^ (1 - z) * exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  let Φ' : ℝ → ℝ → ℂ := fun r θ ↦
    ((1 - z) * (r : ℂ) ^ (-z) + (r : ℂ) ^ (1 - z) * exp (I * θ)) *
      exp ((r : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)
  suffices HasDerivAt (fun r : ℝ ↦ (2 * (π : ℂ))⁻¹ * ∫ θ in -π..π, Φ r θ)
      (sin (π * z) / π * ((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z))) r₀ from
    this.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      dsimp only [Φ]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring)
  let s : Set ℝ := Set.Icc (r₀ / 2) (2 * r₀)
  have hs_nhds : s ∈ 𝓝 r₀ :=
    Icc_mem_nhds (half_lt_self hr₀) (by linarith : r₀ < 2 * r₀)
  have hΦ_cont : ∀ r > 0, Continuous (Φ r) := fun _ _ ↦ by dsimp only [Φ]; fun_prop
  have hΦ'_cont_prod :
      ContinuousOn (fun p : ℝ × ℝ ↦ ‖Φ' p.1 p.2‖) (s ×ˢ uIcc (-π) π) := by
    have h_slit : ∀ p ∈ s ×ˢ uIcc (-π) π, (p.1 : ℂ) ∈ slitPlane := fun p hp ↦
      ofReal_mem_slitPlane.mpr ((half_pos hr₀).trans_le hp.1.1)
    have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (s ×ˢ uIcc (-π) π) :=
      (continuous_ofReal.comp continuous_fst).continuousOn
    exact ContinuousOn.norm ((((continuousOn_const.mul (hcp.cpow_const h_slit)).add
      ((hcp.cpow_const h_slit).mul (by fun_prop))).mul (by fun_prop)).mul (by fun_prop))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image hΦ'_cont_prod
  have hΦ_meas :
      ∀ᶠ r in 𝓝 r₀, AEStronglyMeasurable (Φ r) (volume.restrict (Ι (-π) π)) := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr; exact (hΦ_cont r hr).aestronglyMeasurable
  have hΦ'_cont_r₀ : Continuous (Φ' r₀) := by dsimp only [Φ']; fun_prop
  let Ψ : ℝ → ℂ := fun θ ↦
    -I * (r₀ : ℂ) ^ (-z) * (exp ((r₀ : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))
  have hdΨ : ∀ θ : ℝ, HasDerivAt Ψ (Φ' r₀ θ) θ := fun θ ↦ by
    have hd_e1 := ((((hasDerivAt_id (θ : ℂ)).const_mul I).comp_ofReal.congr_deriv
      (mul_one I)).cexp.const_mul (r₀ : ℂ)).cexp
    have hd_e2 := (((hasDerivAt_id (θ : ℂ)).const_mul (I * (1 - z))).comp_ofReal.congr_deriv
      (mul_one _)).cexp
    have hr₀_cpow : (r₀ : ℂ) ^ (-z) * (r₀ : ℂ) = (r₀ : ℂ) ^ (1 - z) := by
      nth_rw 2 [← cpow_one (r₀ : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr hr₀.ne')]
      congr 1; ring
    refine ((hd_e1.mul hd_e2).const_mul (-I * (r₀ : ℂ) ^ (-z))).congr_deriv ?_
    dsimp only [Φ', id_eq]; rw [← hr₀_cpow]
    linear_combination -((r₀ : ℂ) ^ (-z) * ((r₀ : ℂ) * exp (I * θ) + (1 - z)) *
      exp ((r₀ : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ)) * I_mul_I
  have hFTC : (∫ θ in -π..π, Φ' r₀ θ) = Ψ π - Ψ (-π) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hdΨ θ)
      (hΦ'_cont_r₀.intervalIntegrable (-π) π)
  have hexp_pi : exp (I * π) = -1 := by rw [mul_comm, exp_pi_mul_I]
  have hΨ_diff : (2 * (π : ℂ))⁻¹ * (Ψ π - Ψ (-π)) =
      sin (π * z) / π * ((Real.exp (-r₀) : ℂ) * (r₀ : ℂ) ^ (-z)) := by
    dsimp only [Ψ]
    have hexp_neg_pi : exp (I * (-π : ℝ)) = -1 := by
      rw [ofReal_neg, mul_neg, exp_neg, hexp_pi, inv_neg, inv_one]
    have he1 : exp (I * (1 - z) * π) = -exp (-(I * (π * z))) := by
      rw [show I * (1 - z) * π = I * π + -(I * (π * z)) by ring, exp_add, hexp_pi, neg_one_mul]
    have he2 : exp (I * (1 - z) * (-π : ℝ)) = -exp (I * (π * z)) := by
      rw [ofReal_neg, show I * (1 - z) * -(π : ℂ) = -(I * π) + I * (π * z) by ring, exp_add,
        exp_neg, hexp_pi, inv_neg, inv_one, neg_one_mul]
    rw [hexp_pi, hexp_neg_pi, he1, he2, mul_neg_one, ← ofReal_neg, ← ofReal_exp,
      show -I * (r₀ : ℂ) ^ (-z) * ((Real.exp (-r₀) : ℂ) * -exp (-(I * (π * z)))) -
          -I * (r₀ : ℂ) ^ (-z) * ((Real.exp (-r₀) : ℂ) * -exp (I * (π * z))) =
        -I * (r₀ : ℂ) ^ (-z) * (Real.exp (-r₀) : ℂ) *
          (exp (I * (π * z)) - exp (-(I * (π * z)))) by ring, exp_I_mul_sub_exp_neg_I_mul]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp; rw [I_sq]; ring
  rw [← hΨ_diff, ← hFTC]
  refine HasDerivAt.const_mul (2 * (π : ℂ))⁻¹
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ B)
      hs_nhds hΦ_meas ((hΦ_cont r₀ hr₀).intervalIntegrable (-π) π)
      hΦ'_cont_r₀.aestronglyMeasurable
      (Eventually.of_forall fun θ hθ r hr ↦
        hB ⟨(r, θ), ⟨hr, uIoc_subset_uIcc hθ⟩, rfl⟩)
      intervalIntegrable_const ?_).2
  refine Eventually.of_forall fun θ _ r hr ↦ ?_
  have hd1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - z)) ((1 - z) * (r : ℂ) ^ (-z)) r := by
    have ht := (hasDerivAt_id (r : ℂ)).cpow_const (c := 1 - z)
      (ofReal_mem_slitPlane.mpr ((half_pos hr₀).trans_le hr.1))
    rw [show (1 - z) - 1 = -z by ring, mul_one] at ht
    exact ht.comp_ofReal
  have hd2 : HasDerivAt (fun u : ℝ ↦ exp ((u : ℂ) * exp (I * θ)))
      (exp ((r : ℂ) * exp (I * θ)) * exp (I * θ)) r := by
    simpa [one_mul] using (((hasDerivAt_id (r : ℂ)).mul_const (exp (I * θ))).cexp).comp_ofReal
  exact ((hd1.mul hd2).mul_const _).congr_deriv (by dsimp only [Φ']; ring)

/-- The improper Hankel keyhole contour integral `hankelIntegral r z` is independent of $r > 0$.
-/
theorem hankelIntegral_eq_of_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (z : ℂ) :
    hankelIntegral r₁ z = hankelIntegral r₂ z := by
  have hd : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u : ℝ ↦ hankelIntegral u z) 0 r := by
    intro r hr
    have hd_sum := ((hasDerivAt_hankelRayIntegral_radius hr z).const_mul (sin (π * z) / π)).add
      (hasDerivAt_hankelCircle_radius hr z)
    rw [mul_neg, neg_add_cancel] at hd_sum
    exact hd_sum.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with u hu; exact hankelIntegral_eq_sin_add_circle hu z)
  refine Convex.is_const_of_fderivWithin_eq_zero (convex_Ioi (0 : ℝ))
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr ↦ ?_) hr₁ hr₂
  rw [fderivWithin_eq_fderiv (isOpen_Ioi.uniqueDiffWithinAt hr) (hd r hr).differentiableAt,
    (hd r hr).hasFDerivAt.fderiv]
  ext; simp

private lemma norm_circle_factor_le {r B : ℝ} (hr : 0 < r) (z : ℂ) {f : ℝ → ℂ}
    (hf : ∀ θ ∈ Ι (-π) π, ‖f θ‖ ≤ B) :
    ‖(r : ℂ) ^ (1 - z) / (2 * π) * ∫ θ in -π..π, f θ‖ ≤ r ^ (1 - z).re * B := by
  have hint : ‖∫ θ in -π..π, f θ‖ ≤ B * (2 * π) :=
    (intervalIntegral.norm_integral_le_of_norm_le_const hf).trans_eq
      (by rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ π - -π)]; ring)
  rw [norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hr, norm_mul, norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp)

private lemma sin_pi_div_pi_mul_Gamma_one_sub_eq_inv_Gamma {z : ℂ} (hz : z.re < 1) :
    sin (π * z) / π * Gamma (1 - z) = (Gamma z)⁻¹ := by
  by_cases hneg : ∃ n : ℕ, z = -(n : ℂ)
  · rcases hneg with ⟨n, rfl⟩
    rw [Gamma_neg_nat_eq_zero, inv_zero, mul_neg, sin_neg, mul_comm (π : ℂ), sin_nat_mul_pi,
      neg_zero, zero_div, zero_mul]
  · push Not at hneg
    have hGamma_ne : Gamma z ≠ 0 := Gamma_ne_zero hneg
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin_ne : sin (π * z) ≠ 0 := fun hsin ↦ by
      rcases (mul_comm (π : ℂ) z ▸ hsin : sin (z * π) = 0)
        |> sin_eq_zero_iff.mp with ⟨k, hk⟩
      have hzk : z = (k : ℂ) := mul_right_cancel₀ hpi hk
      have hk_int : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < 1 by simpa [hzk] using hz)
      exact hneg (-k).toNat (by
        rw [hzk]; exact_mod_cast (show -((-k).toNat : ℤ) = k by omega).symm)
    rw [show sin (π * z) / π * Gamma (1 - z) =
        (Gamma z * Gamma (1 - z) * sin (π * z)) / (π * Gamma z) by field_simp,
      (eq_div_iff hsin_ne).mp (Gamma_mul_Gamma_one_sub z)]
    field_simp

private lemma hankelIntegral_eq_inv_Gamma_of_re_lt_one {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z.re < 1) : hankelIntegral r z = (Gamma z)⁻¹ := by
  have h1z : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith
  let g : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (-z)
  have hg_eq : g = fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ ((1 - z) - 1) := by
    ext t; dsimp only [g]; rw [show (1 - z) - 1 = -z by ring]
  have hg_int : IntegrableOn g (Set.Ioi 0) := hg_eq ▸ GammaIntegral_convergent h1z
  have hray_lim :
      Tendsto (fun ε : ℝ ↦ ∫ t in Set.Ici ε, g t) (𝓝[>] 0) (𝓝 (Gamma (1 - z))) := by
    rw [Gamma_eq_integral h1z, GammaIntegral, ← hg_eq]
    have h_ind : (fun ε : ℝ ↦ ∫ t in Set.Ici ε, g t) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (Set.Ici ε).indicator g t := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hε)]
    refine Tendsto.congr' h_ind.symm
      (tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
        (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦
          norm_indicator_le_norm_self g t)
        hg_int.norm ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with ε hε
    exact (indicator_of_mem hε.le g).symm
  have hcirc_lim : Tendsto (fun ε : ℝ ↦ (ε : ℂ) ^ (1 - z) / (2 * π) *
      ∫ θ in -π..π, exp ((ε : ℂ) * exp (I * θ)) * exp (I * (1 - z) * θ))
      (𝓝[>] 0) (𝓝 0) := by
    have hrpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (1 - z).re) (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot h1z)).congr'
        (by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hε, mul_comm])
    refine squeeze_zero_norm' ?_
      (by simpa using hrpow_lim.mul_const (Real.exp (1 + ‖1 - z‖ * π)))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact norm_circle_factor_le hε.1 z fun θ hθ ↦ (norm_exp_mul_exp_I_le hθ (1 - z)).trans
      (Real.exp_le_exp.mpr (by rw [abs_of_pos hε.1]; linarith [hε.2]))
  have h_comb := (hray_lim.const_mul (sin (π * z) / π)).add hcirc_lim
  rw [add_zero] at h_comb
  rw [tendsto_nhds_unique
    ((tendsto_const_nhds (x := hankelIntegral r z)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact hankelIntegral_eq_of_pos hr hε z))
    (h_comb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hankelIntegral_eq_sin_add_circle hε z).symm))]
  exact sin_pi_div_pi_mul_Gamma_one_sub_eq_inv_Gamma hz

/-- Heine's Hankel keyhole formula: for every loop radius $r > 0$ and every $z \in \mathbb{C}$,
`hankelIntegral r z = (Complex.Gamma z)⁻¹`. -/
theorem hankelIntegral_eq_inv_Gamma {r : ℝ} (hr : 0 < r) (z : ℂ) :
    hankelIntegral r z = (Gamma z)⁻¹ := by
  refine ((differentiable_hankelIntegral hr).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_one_div_Gamma.differentiableOn.analyticOnNhd isOpen_univ)
    isPreconnected_univ (mem_univ (0 : ℂ)) ?_ (mem_univ z)
  filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
    (by simp : (0 : ℂ).re < 1)] with w hw
  exact hankelIntegral_eq_inv_Gamma_of_re_lt_one hr hw

end Complex

end Papers.arxiv_1810_11720
