module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Doyle, Shikhin Sethi, "Conway's
   doughnuts", arXiv:1804.04024 (v1), https://arxiv.org/abs/1804.04024. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   the companion `README.md`.
-/

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Oriented Triangle Shapes and Smillie's Holonomy Method

This module formalizes the foundational Euclidean geometry framework for Peter Doyle and
Shikhin Sethi, *Conway's doughnuts* (`arXiv:1804.04024v1`): positively oriented (counter-clockwise)
Euclidean triangle similarity classes `\Delta(A, B, C)` in any oriented two-dimensional Euclidean
affine plane `(V, P)`, vector-rotation triangle gluing, direct Euclidean similarity invariance,
and Smillie's holonomy criterion together with the EZ Holonomy Lemma.

Throughout, `\tau = 2\pi` denotes the full circle angle, so `\tau / 2 = \pi`.

## Main declarations

- `IsValidTriangleAngles`: positive real angle triple summing to `\pi`.
- `HasTriangleShape`: predicate asserting that `(p₁, p₂, p₃)` is a counter-clockwise Euclidean
  triangle with interior angles `A, B, C` at `p₁, p₂, p₃` respectively.
- `glueVertex`: unique third vertex completing a triangle of prescribed shape on a directed edge.
- `directSim`: direct (orientation-preserving) Euclidean similarity map on `P`.
- `holonomyScale`, `holonomyAngle`, `ringPoint`: dilation factor, angle sum, and glued vertices
  of a triangle ring around a common center vertex.
- `ringPoint_last_eq_iff`: exact holonomy closure criterion for a ring of triangle shapes.
- `ez_holonomy`: EZ Holonomy Lemma — trivial holonomy when central angles sum to `2\pi` and
  trailing angles are a permutation of leading angles.
- `hasTriangleShape_closing_of_holonomy`, `hasTriangleShape_closing_of_ez_holonomy`: closing-sector
  lemmas for already-constructed rings.
- `hasTriangleShape_of_fan`: outer triangle shape of a fan of triangles sharing a vertex.

## Source correspondence

- `dough.tex` Section 2 (lines 158--165, 214--225): definition of `\Delta(A, B, C)` and
  Lemma 2 (EZ Holonomy).
-/

public section

namespace Papers.arxiv_1804_04024

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

/-! ### Valid Triangle Angles -/

/-- A triple of real numbers `(A, B, C)` forms valid Euclidean triangle angles if all three are
strictly positive and sum to `\pi = \tau / 2`. -/
def IsValidTriangleAngles (A B C : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ A + B + C = Real.pi

@[simp]
theorem isValidTriangleAngles_iff (A B C : ℝ) :
    IsValidTriangleAngles A B C ↔ 0 < A ∧ 0 < B ∧ 0 < C ∧ A + B + C = Real.pi :=
  Iff.rfl

namespace IsValidTriangleAngles

variable {A B C : ℝ}

theorem pos₁ (h : IsValidTriangleAngles A B C) : 0 < A := h.1
theorem pos₂ (h : IsValidTriangleAngles A B C) : 0 < B := h.2.1
theorem pos₃ (h : IsValidTriangleAngles A B C) : 0 < C := h.2.2.1
theorem sum_eq_pi (h : IsValidTriangleAngles A B C) : A + B + C = Real.pi := h.2.2.2

theorem lt_pi₁ (h : IsValidTriangleAngles A B C) : A < Real.pi := by
  linarith [h.pos₂, h.pos₃, h.sum_eq_pi]

theorem lt_pi₂ (h : IsValidTriangleAngles A B C) : B < Real.pi := by
  linarith [h.pos₁, h.pos₃, h.sum_eq_pi]

theorem lt_pi₃ (h : IsValidTriangleAngles A B C) : C < Real.pi := by
  linarith [h.pos₁, h.pos₂, h.sum_eq_pi]

theorem sin_pos₁ (h : IsValidTriangleAngles A B C) : 0 < Real.sin A :=
  Real.sin_pos_of_pos_of_lt_pi h.pos₁ h.lt_pi₁

theorem sin_pos₂ (h : IsValidTriangleAngles A B C) : 0 < Real.sin B :=
  Real.sin_pos_of_pos_of_lt_pi h.pos₂ h.lt_pi₂

theorem sin_pos₃ (h : IsValidTriangleAngles A B C) : 0 < Real.sin C :=
  Real.sin_pos_of_pos_of_lt_pi h.pos₃ h.lt_pi₃

theorem sin_ne_zero₁ (h : IsValidTriangleAngles A B C) : Real.sin A ≠ 0 := h.sin_pos₁.ne'
theorem sin_ne_zero₂ (h : IsValidTriangleAngles A B C) : Real.sin B ≠ 0 := h.sin_pos₂.ne'
theorem sin_ne_zero₃ (h : IsValidTriangleAngles A B C) : Real.sin C ≠ 0 := h.sin_pos₃.ne'

/-- Cyclic permutation of valid triangle angles preserves validity. -/
theorem cyclic (h : IsValidTriangleAngles A B C) : IsValidTriangleAngles B C A :=
  ⟨h.pos₂, h.pos₃, h.pos₁, by linarith [h.sum_eq_pi]⟩

theorem cyclic_iff : IsValidTriangleAngles A B C ↔ IsValidTriangleAngles B C A :=
  ⟨fun h ↦ h.cyclic, fun h ↦ h.cyclic.cyclic⟩

end IsValidTriangleAngles

/-! ### Oriented Triangle Similarity Classes `\Delta(A, B, C)` -/

section PlaneGeometry

variable {V : Type*} {P : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]
  [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)]

private lemma real_angle_sign_eq_one_of_pos_lt_pi {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    (θ : Real.Angle).sign = 1 := by
  rw [Real.Angle.sign, Real.Angle.sin_coe]
  exact sign_pos (Real.sin_pos_of_pos_of_lt_pi h0 hpi)

/-- An ordered triple of points `(p₁, p₂, p₃)` in an oriented Euclidean plane has triangle shape
`\Delta(A, B, C)` if `(A, B, C)` are valid Euclidean triangle angles and the counter-clockwise
oriented interior angles at `p₁, p₂, p₃` are `A, B, C` respectively. -/
def HasTriangleShape (p₁ p₂ p₃ : P) (A B C : ℝ) : Prop :=
  IsValidTriangleAngles A B C ∧
  ∡ p₂ p₁ p₃ = (A : Real.Angle) ∧
  ∡ p₃ p₂ p₁ = (B : Real.Angle) ∧
  ∡ p₁ p₃ p₂ = (C : Real.Angle)

theorem hasTriangleShape_iff (p₁ p₂ p₃ : P) (A B C : ℝ) :
    HasTriangleShape p₁ p₂ p₃ A B C ↔
      IsValidTriangleAngles A B C ∧
      ∡ p₂ p₁ p₃ = (A : Real.Angle) ∧
      ∡ p₃ p₂ p₁ = (B : Real.Angle) ∧
      ∡ p₁ p₃ p₂ = (C : Real.Angle) := by
  rfl

namespace HasTriangleShape

variable {p₁ p₂ p₃ : P} {A B C : ℝ}

theorem valid (h : HasTriangleShape p₁ p₂ p₃ A B C) : IsValidTriangleAngles A B C := h.1
theorem oangle₁ (h : HasTriangleShape p₁ p₂ p₃ A B C) : ∡ p₂ p₁ p₃ = (A : Real.Angle) := h.2.1
theorem oangle₂ (h : HasTriangleShape p₁ p₂ p₃ A B C) : ∡ p₃ p₂ p₁ = (B : Real.Angle) := h.2.2.1
theorem oangle₃ (h : HasTriangleShape p₁ p₂ p₃ A B C) : ∡ p₁ p₃ p₂ = (C : Real.Angle) := h.2.2.2

theorem oangle₁_sign (h : HasTriangleShape p₁ p₂ p₃ A B C) : (∡ p₂ p₁ p₃).sign = 1 := by
  rw [h.oangle₁]
  exact real_angle_sign_eq_one_of_pos_lt_pi h.valid.pos₁ h.valid.lt_pi₁

theorem oangle₂_sign (h : HasTriangleShape p₁ p₂ p₃ A B C) : (∡ p₃ p₂ p₁).sign = 1 := by
  rw [h.oangle₂]
  exact real_angle_sign_eq_one_of_pos_lt_pi h.valid.pos₂ h.valid.lt_pi₂

theorem oangle₃_sign (h : HasTriangleShape p₁ p₂ p₃ A B C) : (∡ p₁ p₃ p₂).sign = 1 := by
  rw [h.oangle₃]
  exact real_angle_sign_eq_one_of_pos_lt_pi h.valid.pos₃ h.valid.lt_pi₃

/-- Cyclic permutation of vertices and angles preserves `HasTriangleShape`. -/
theorem cyclic (h : HasTriangleShape p₁ p₂ p₃ A B C) : HasTriangleShape p₂ p₃ p₁ B C A :=
  ⟨h.valid.cyclic, h.oangle₂, h.oangle₃, h.oangle₁⟩

theorem cyclic_iff : HasTriangleShape p₁ p₂ p₃ A B C ↔ HasTriangleShape p₂ p₃ p₁ B C A :=
  ⟨fun h ↦ h.cyclic, fun h ↦ h.cyclic.cyclic⟩

theorem not_collinear (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    ¬ Collinear ℝ ({p₁, p₂, p₃} : Set P) := by
  have hnc : ¬ Collinear ℝ ({p₂, p₁, p₃} : Set P) := by
    rw [← oangle_sign_eq_zero_iff_collinear, h.oangle₁_sign]
    decide
  have hset : ({p₂, p₁, p₃} : Set P) = {p₁, p₂, p₃} := by
    ext x; simp [or_left_comm]
  rwa [hset] at hnc

theorem affineIndependent (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    AffineIndependent ℝ ![p₁, p₂, p₃] := by
  rw [← oangle_ne_zero_and_ne_pi_iff_affineIndependent]
  have hs : (∡ p₁ p₂ p₃).sign = -1 := by
    rw [← oangle_swap₁₃_sign, h.oangle₂_sign]
  constructor
  · intro hz; simp [hz] at hs
  · intro hpi; simp [hpi] at hs

theorem ne₁₂ (h : HasTriangleShape p₁ p₂ p₃ A B C) : p₁ ≠ p₂ :=
  (h.affineIndependent.injective.ne (by decide : (0 : Fin 3) ≠ 1))

theorem ne₂₃ (h : HasTriangleShape p₁ p₂ p₃ A B C) : p₂ ≠ p₃ :=
  (h.affineIndependent.injective.ne (by decide : (1 : Fin 3) ≠ 2))

theorem ne₃₁ (h : HasTriangleShape p₁ p₂ p₃ A B C) : p₃ ≠ p₁ :=
  (h.affineIndependent.injective.ne (by decide : (2 : Fin 3) ≠ 0))

theorem ne₂₁ (h : HasTriangleShape p₁ p₂ p₃ A B C) : p₂ ≠ p₁ := h.ne₁₂.symm
theorem ne₃₂ (h : HasTriangleShape p₁ p₂ p₃ A B C) : p₃ ≠ p₂ := h.ne₂₃.symm
theorem ne₁₃ (h : HasTriangleShape p₁ p₂ p₃ A B C) : p₁ ≠ p₃ := h.ne₃₁.symm

theorem angle₁ (h : HasTriangleShape p₁ p₂ p₃ A B C) : ∠ p₂ p₁ p₃ = A := by
  rw [angle_eq_abs_oangle_toReal h.ne₂₁ h.ne₃₁, h.oangle₁,
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [h.valid.pos₁, Real.pi_pos],
      h.valid.lt_pi₁.le⟩, abs_of_pos h.valid.pos₁]

theorem angle₂ (h : HasTriangleShape p₁ p₂ p₃ A B C) : ∠ p₃ p₂ p₁ = B := h.cyclic.angle₁
theorem angle₃ (h : HasTriangleShape p₁ p₂ p₃ A B C) : ∠ p₁ p₃ p₂ = C := h.cyclic.cyclic.angle₁

/-- The canonical Mathlib `Affine.Triangle` associated to a shaped triangle `(p₁, p₂, p₃)`. -/
def toTriangle (h : HasTriangleShape p₁ p₂ p₃ A B C) : Affine.Triangle ℝ P :=
  ⟨![p₁, p₂, p₃], h.affineIndependent⟩

@[simp]
theorem toTriangle_points_zero (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    h.toTriangle.points 0 = p₁ := by
  rfl

@[simp]
theorem toTriangle_points_one (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    h.toTriangle.points 1 = p₂ := by
  rfl

@[simp]
theorem toTriangle_points_two (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    h.toTriangle.points 2 = p₃ := by
  rfl

/-- Law of sines relating side `p₂ p₃` (opposite `A`) and side `p₁ p₃` (opposite `B`). -/
theorem dist_mul_sin₂ (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    Real.sin B * dist p₂ p₃ = Real.sin A * dist p₁ p₃ := by
  have hlaw := EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist p₁ p₂ p₃
  rw [angle_comm p₁ p₂ p₃, h.angle₂, angle_comm p₃ p₁ p₂, h.angle₁, dist_comm p₃ p₁] at hlaw
  exact hlaw

theorem dist_eq_mul_sin_div_sin (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    dist p₂ p₃ = (Real.sin A / Real.sin B) * dist p₁ p₃ := by
  have hmul := h.dist_mul_sin₂
  have hB : Real.sin B ≠ 0 := h.valid.sin_ne_zero₂
  field_simp [hB]
  linarith

theorem dist_div_sin_eq_dist_div_sin (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    dist p₂ p₃ / Real.sin A = dist p₁ p₃ / Real.sin B := by
  have hmul := h.dist_mul_sin₂
  have hA := h.valid.sin_ne_zero₁
  have hB := h.valid.sin_ne_zero₂
  field_simp [hA, hB]
  linarith

/-- Vector-rotation characterization of a shaped triangle from its third vertex `p₃`. -/
theorem vsub_eq_smul_rotation (h : HasTriangleShape p₁ p₂ p₃ A B C) :
    p₂ -ᵥ p₃ = (Real.sin A / Real.sin B) •
      (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
        (C : Real.Angle) (p₁ -ᵥ p₃) := by
  set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
  have h13 : p₁ -ᵥ p₃ ≠ 0 := vsub_ne_zero.mpr h.ne₁₃
  have h23 : p₂ -ᵥ p₃ ≠ 0 := vsub_ne_zero.mpr h.ne₂₃
  have ho := (o.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
    h13 h23 (C : Real.Angle)).mp h.oangle₃
  have hratio : ‖p₂ -ᵥ p₃‖ / ‖p₁ -ᵥ p₃‖ = Real.sin A / Real.sin B := by
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub, h.dist_eq_mul_sin_div_sin]
    have hd : dist p₁ p₃ ≠ 0 := dist_ne_zero.mpr h.ne₁₃
    field_simp [hd]
  rw [hratio] at ho
  exact ho

end HasTriangleShape

/-- Converse of `HasTriangleShape.vsub_eq_smul_rotation`: if `p₂ -ᵥ p₃` is obtained from
`p₁ -ᵥ p₃` by rotating by `C` and scaling by `sin A / sin B`, then `(p₁, p₂, p₃)` has shape
`\Delta(A, B, C)`. -/
theorem hasTriangleShape_of_vsub_eq {p₁ p₂ p₃ : P} {A B C : ℝ}
    (hvalid : IsValidTriangleAngles A B C) (h13 : p₁ ≠ p₃)
    (hv : p₂ -ᵥ p₃ = (Real.sin A / Real.sin B) •
      (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
        (C : Real.Angle) (p₁ -ᵥ p₃)) :
    HasTriangleShape p₁ p₂ p₃ A B C := by
  set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
  set u : V := p₁ -ᵥ p₃
  have hu : u ≠ 0 := vsub_ne_zero.mpr h13
  have hr_pos : 0 < Real.sin A / Real.sin B := div_pos hvalid.sin_pos₁ hvalid.sin_pos₂
  have h23 : p₂ -ᵥ p₃ ≠ 0 := by
    rw [hv]
    exact smul_ne_zero hr_pos.ne' (by simpa [u] using hu)
  have hp23 : p₂ ≠ p₃ := vsub_ne_zero.mp h23
  have hC : ∡ p₁ p₃ p₂ = (C : Real.Angle) := by
    change o.oangle u (p₂ -ᵥ p₃) = (C : Real.Angle)
    rw [o.oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero hu h23]
    exact ⟨Real.sin A / Real.sin B, hr_pos, hv⟩
  have h_sin_id : Real.sin A * Real.cos C - Real.sin B = -(Real.cos A * Real.sin C) := by
    have hB_eq : B = Real.pi - (A + C) := by linarith [hvalid.sum_eq_pi]
    rw [hB_eq, Real.sin_pi_sub, Real.sin_add]
    ring
  have h_vec : p₂ -ᵥ p₁ = (Real.sin C / Real.sin B) •
      o.rotation ((-A : ℝ) : Real.Angle) (p₃ -ᵥ p₁) := by
    have hsub : p₂ -ᵥ p₁ = (p₂ -ᵥ p₃) - u := by simp [u]
    have hneg : p₃ -ᵥ p₁ = -u := by simp [u]
    rw [hsub, hv, hneg, o.rotation_apply, o.rotation_apply]
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_neg, Real.sin_neg, map_neg,
      smul_neg, neg_smul, smul_add, smul_smul]
    have hB : Real.sin B ≠ 0 := hvalid.sin_ne_zero₂
    have hcoef₁ : Real.sin A / Real.sin B * Real.cos C - 1 =
        -(Real.sin C / Real.sin B * Real.cos A) := by
      field_simp [hB]
      linarith [h_sin_id]
    have hcoef₂ : Real.sin A / Real.sin B * Real.sin C =
        Real.sin C / Real.sin B * Real.sin A := by ring
    calc
      (Real.sin A / Real.sin B * Real.cos C) • u +
          (Real.sin A / Real.sin B * Real.sin C) • o.rightAngleRotation u - u
        = (Real.sin A / Real.sin B * Real.cos C - 1) • u +
          (Real.sin A / Real.sin B * Real.sin C) • o.rightAngleRotation u := by
            rw [sub_smul, one_smul]; abel
      _ = (-(Real.sin C / Real.sin B * Real.cos A)) • u +
          (Real.sin C / Real.sin B * Real.sin A) • o.rightAngleRotation u := by
            rw [hcoef₁, hcoef₂]
      _ = -((Real.sin C / Real.sin B * Real.cos A) • u) +
          - -((Real.sin C / Real.sin B * Real.sin A) • o.rightAngleRotation u) := by
            simp [neg_smul]
  have h_sin_cb : 0 < Real.sin C / Real.sin B := div_pos hvalid.sin_pos₃ hvalid.sin_pos₂
  have h31 : p₃ -ᵥ p₁ ≠ 0 := vsub_ne_zero.mpr h13.symm
  have h21 : p₂ -ᵥ p₁ ≠ 0 := by
    rw [h_vec]
    exact smul_ne_zero h_sin_cb.ne' (by simp [h31])
  have hp21 : p₂ ≠ p₁ := vsub_ne_zero.mp h21
  have hA_neg : ∡ p₃ p₁ p₂ = ((-A : ℝ) : Real.Angle) := by
    change o.oangle (p₃ -ᵥ p₁) (p₂ -ᵥ p₁) = ((-A : ℝ) : Real.Angle)
    rw [o.oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero h31 h21]
    exact ⟨Real.sin C / Real.sin B, h_sin_cb, h_vec⟩
  have hA : ∡ p₂ p₁ p₃ = (A : Real.Angle) := by
    rw [oangle_rev, hA_neg, Real.Angle.coe_neg, neg_neg]
  have hB : ∡ p₃ p₂ p₁ = (B : Real.Angle) := by
    have hsum := EuclideanGeometry.oangle_add_oangle_add_oangle_eq_pi hp23 hp21.symm h13.symm
    rw [hA, hC, ← hvalid.sum_eq_pi, Real.Angle.coe_add, Real.Angle.coe_add] at hsum
    have h1 : (A : Real.Angle) + ∡ p₃ p₂ p₁ + (C : Real.Angle) =
        (A : Real.Angle) + (B : Real.Angle) + (C : Real.Angle) := by
      rwa [add_comm (A : Real.Angle) (∡ p₃ p₂ p₁)]
    exact add_left_cancel (add_right_cancel h1)
  exact ⟨hvalid, hA, hB, hC⟩

/-- Exact vector-rotation characterization of `HasTriangleShape`. -/
theorem hasTriangleShape_iff_vsub_eq {p₁ p₂ p₃ : P} {A B C : ℝ}
    (hvalid : IsValidTriangleAngles A B C) (h13 : p₁ ≠ p₃) :
    HasTriangleShape p₁ p₂ p₃ A B C ↔
      p₂ -ᵥ p₃ = (Real.sin A / Real.sin B) •
        (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
          (C : Real.Angle) (p₁ -ᵥ p₃) :=
  ⟨HasTriangleShape.vsub_eq_smul_rotation, hasTriangleShape_of_vsub_eq hvalid h13⟩

/-- Knowing the first and third vertices and shape uniquely determines the second vertex. -/
theorem hasTriangleShape_unique₂ {p₁ p₂ p₂' p₃ : P} {A B C : ℝ}
    (h : HasTriangleShape p₁ p₂ p₃ A B C) (h' : HasTriangleShape p₁ p₂' p₃ A B C) :
    p₂ = p₂' := by
  have hv := h.vsub_eq_smul_rotation
  have hv' := h'.vsub_eq_smul_rotation
  exact vsub_left_cancel (hv.trans hv'.symm)

/-- Knowing the first and second vertices and shape uniquely determines the third vertex. -/
theorem hasTriangleShape_unique₃ {p₁ p₂ p₃ p₃' : P} {A B C : ℝ}
    (h : HasTriangleShape p₁ p₂ p₃ A B C) (h' : HasTriangleShape p₁ p₂ p₃' A B C) :
    p₃ = p₃' :=
  hasTriangleShape_unique₂ h.cyclic h'.cyclic

/-- Knowing the second and third vertices and shape uniquely determines the first vertex. -/
theorem hasTriangleShape_unique₁ {p₁ p₁' p₂ p₃ : P} {A B C : ℝ}
    (h : HasTriangleShape p₁ p₂ p₃ A B C) (h' : HasTriangleShape p₁' p₂ p₃ A B C) :
    p₁ = p₁' :=
  hasTriangleShape_unique₂ h.cyclic.cyclic h'.cyclic.cyclic

/-! ### Triangle Gluing and Direct Similarities -/

/-- The unique vertex `P₂` such that `(P₁, P₂, O)` has shape `\Delta(a, b, c)` (assuming
`P₁ ≠ O` and `IsValidTriangleAngles a b c`). -/
noncomputable def glueVertex (O P₁ : P) (a b c : ℝ) : P :=
  ((Real.sin a / Real.sin b) •
    (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
      (c : Real.Angle) (P₁ -ᵥ O)) +ᵥ O

theorem glueVertex_def (O P₁ : P) (a b c : ℝ) :
    glueVertex O P₁ a b c =
      ((Real.sin a / Real.sin b) •
        (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
          (c : Real.Angle) (P₁ -ᵥ O)) +ᵥ O := by
  rfl

@[simp]
theorem glueVertex_vsub (O P₁ : P) (a b c : ℝ) :
    glueVertex O P₁ a b c -ᵥ O =
      (Real.sin a / Real.sin b) •
        (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
          (c : Real.Angle) (P₁ -ᵥ O) :=
  vadd_vsub _ _

/-- Gluing a valid triangle shape `\Delta(a, b, c)` onto a nondegenerate spoke `(O, P₁)` produces
a triangle of shape `\Delta(a, b, c)`. -/
theorem hasTriangleShape_glueVertex {O P₁ : P} {a b c : ℝ}
    (hvalid : IsValidTriangleAngles a b c) (h1 : P₁ ≠ O) :
    HasTriangleShape P₁ (glueVertex O P₁ a b c) O a b c :=
  hasTriangleShape_of_vsub_eq hvalid h1 (glueVertex_vsub O P₁ a b c)

theorem glueVertex_ne {O P₁ : P} {a b c : ℝ}
    (hvalid : IsValidTriangleAngles a b c) (h1 : P₁ ≠ O) :
    glueVertex O P₁ a b c ≠ O :=
  (hasTriangleShape_glueVertex hvalid h1).ne₂₃

theorem eq_glueVertex_of_hasTriangleShape {O P₁ P₂ : P} {a b c : ℝ}
    (h : HasTriangleShape P₁ P₂ O a b c) :
    P₂ = glueVertex O P₁ a b c :=
  hasTriangleShape_unique₂ h (hasTriangleShape_glueVertex h.valid h.ne₁₃)

/-- A direct (orientation-preserving) Euclidean similarity of the plane `P`, scaling by `r`,
rotating by `θ`, and mapping `p₀` to `q₀`. -/
noncomputable def directSim (r : ℝ) (θ : Real.Angle) (p₀ q₀ : P) (x : P) : P :=
  (r • (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation θ (x -ᵥ p₀)) +ᵥ q₀

theorem directSim_def (r : ℝ) (θ : Real.Angle) (p₀ q₀ x : P) :
    directSim r θ p₀ q₀ x =
      (r • (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation θ (x -ᵥ p₀)) +ᵥ q₀ := by
  rfl

@[simp]
theorem directSim_self (r : ℝ) (θ : Real.Angle) (p₀ q₀ : P) :
    directSim r θ p₀ q₀ p₀ = q₀ := by
  simp [directSim]

theorem directSim_vsub (r : ℝ) (θ : Real.Angle) (p₀ q₀ x y : P) :
    directSim r θ p₀ q₀ x -ᵥ directSim r θ p₀ q₀ y =
      r • (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation θ (x -ᵥ y) := by
  simp only [directSim, vadd_vsub_vadd_cancel_right, ← smul_sub, ← map_sub,
    vsub_sub_vsub_cancel_right]

theorem directSim_dist {r : ℝ} (hr : 0 < r) (θ : Real.Angle) (p₀ q₀ x y : P) :
    dist (directSim r θ p₀ q₀ x) (directSim r θ p₀ q₀ y) = r * dist x y := by
  rw [dist_eq_norm_vsub, directSim_vsub, norm_smul, Real.norm_of_nonneg hr.le,
    LinearIsometryEquiv.norm_map, ← dist_eq_norm_vsub]

theorem directSim_oangle {r : ℝ} (hr : 0 < r) (θ : Real.Angle) (p₀ q₀ x y z : P) :
    ∡ (directSim r θ p₀ q₀ x) (directSim r θ p₀ q₀ y) (directSim r θ p₀ q₀ z) = ∡ x y z := by
  change (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).oangle _ _ =
    (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).oangle _ _
  rw [directSim_vsub, directSim_vsub, Orientation.oangle_smul_left_of_pos _ _ _ hr,
    Orientation.oangle_smul_right_of_pos _ _ _ hr, Orientation.oangle_rotation]

/-- Direct Euclidean similarities preserve `HasTriangleShape`. -/
theorem directSim_hasTriangleShape {r : ℝ} (hr : 0 < r) (θ : Real.Angle) (p₀ q₀ : P)
    {x y z : P} {A B C : ℝ} (h : HasTriangleShape x y z A B C) :
    HasTriangleShape (directSim r θ p₀ q₀ x) (directSim r θ p₀ q₀ y)
      (directSim r θ p₀ q₀ z) A B C := by
  refine ⟨h.valid, ?_, ?_, ?_⟩
  · rw [directSim_oangle hr, h.oangle₁]
  · rw [directSim_oangle hr, h.oangle₂]
  · rw [directSim_oangle hr, h.oangle₃]

theorem directSim_midpoint (r : ℝ) (θ : Real.Angle) (p₀ q₀ x y : P) :
    directSim r θ p₀ q₀ (midpoint ℝ x y) =
      midpoint ℝ (directSim r θ p₀ q₀ x) (directSim r θ p₀ q₀ y) := by
  apply vsub_left_cancel (p := directSim r θ p₀ q₀ y)
  rw [directSim_vsub, midpoint_vsub_right, midpoint_vsub_right, invOf_eq_inv,
    map_smul, smul_comm, directSim_vsub]

/-- Any two triangles with the same shape `\Delta(A, B, C)` are related by a direct Euclidean
similarity. -/
theorem exists_directSim_of_hasTriangleShape {p₁ p₂ p₃ q₁ q₂ q₃ : P} {A B C : ℝ}
    (hp : HasTriangleShape p₁ p₂ p₃ A B C) (hq : HasTriangleShape q₁ q₂ q₃ A B C) :
    ∃ r > 0, ∃ θ : Real.Angle,
      directSim r θ p₁ q₁ p₁ = q₁ ∧
      directSim r θ p₁ q₁ p₂ = q₂ ∧
      directSim r θ p₁ q₁ p₃ = q₃ := by
  set o : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation
  set r : ℝ := dist q₂ q₁ / dist p₂ p₁
  have hr : 0 < r := div_pos (dist_pos.mpr hq.ne₂₁) (dist_pos.mpr hp.ne₂₁)
  set θ : Real.Angle := o.oangle (p₂ -ᵥ p₁) (q₂ -ᵥ q₁)
  have h2 : directSim r θ p₁ q₁ p₂ = q₂ := by
    have hrot := (o.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
      (vsub_ne_zero.mpr hp.ne₂₁) (vsub_ne_zero.mpr hq.ne₂₁) θ).mp rfl
    apply vsub_left_cancel (p := q₁)
    rw [directSim_def, vadd_vsub]
    rw [← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at hrot
    exact hrot.symm
  refine ⟨r, hr, θ, directSim_self r θ p₁ q₁, h2, ?_⟩
  have hmap := directSim_hasTriangleShape hr θ p₁ q₁ hp
  rw [directSim_self, h2] at hmap
  exact hasTriangleShape_unique₃ hmap hq

/-- Every valid angle triple `\Delta(A, B, C)` is realized by a triangle in `P` (assuming `P` is
nonempty). -/
theorem exists_hasTriangleShape [Nonempty P] {A B C : ℝ} (hvalid : IsValidTriangleAngles A B C) :
    ∃ p₁ p₂ p₃ : P, HasTriangleShape p₁ p₂ p₃ A B C := by
  have hnt : Nontrivial V := by
    have hdim : 0 < Module.finrank ℝ V := by
      rw [Fact.out (p := Module.finrank ℝ V = 2)]
      omega
    exact Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨p₃⟩ := ‹Nonempty P›
  refine ⟨v +ᵥ p₃, glueVertex p₃ (v +ᵥ p₃) A B C, p₃, ?_⟩
  exact hasTriangleShape_glueVertex hvalid fun heq ↦ hv (by simpa using congrArg (· -ᵥ p₃) heq)

/-! ### Triangle Ring Holonomy and the EZ Holonomy Lemma -/

/-- The dilation (size) holonomy factor `\prod_i \sin(a_i) / \sin(b_i)` of a ring of triangle
shapes `\Delta(a_i, b_i, c_i)` arranged around their `c_i` vertices. -/
noncomputable def holonomyScale {m : ℕ} (a b : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, Real.sin (a i) / Real.sin (b i)

theorem holonomyScale_def {m : ℕ} (a b : Fin m → ℝ) :
    holonomyScale a b = ∏ i : Fin m, Real.sin (a i) / Real.sin (b i) := by
  rfl

/-- The angular holonomy `\sum_i c_i` around the central vertex of a ring of triangle shapes. -/
def holonomyAngle {m : ℕ} (c : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, c i

theorem holonomyAngle_def {m : ℕ} (c : Fin m → ℝ) :
    holonomyAngle c = ∑ i : Fin m, c i := by
  rfl

theorem holonomyScale_eq_div_prod {m : ℕ} (a b : Fin m → ℝ) :
    holonomyScale a b = (∏ i : Fin m, Real.sin (a i)) / ∏ i : Fin m, Real.sin (b i) := by
  rw [holonomyScale, Finset.prod_div_distrib]

theorem holonomyScale_eq_one_iff {m : ℕ} {a b : Fin m → ℝ}
    (hb : ∀ i : Fin m, Real.sin (b i) ≠ 0) :
    holonomyScale a b = 1 ↔ ∏ i : Fin m, Real.sin (a i) = ∏ i : Fin m, Real.sin (b i) := by
  rw [holonomyScale_eq_div_prod, div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb i)]

/-- **EZ Holonomy scaling**: if the trailing angles `a` are a permutation of the leading angles
`b` (with nonzero sines), the holonomy scale factor is `1`. -/
theorem holonomyScale_eq_one_of_perm {m : ℕ} {a b : Fin m → ℝ}
    (hb : ∀ i : Fin m, Real.sin (b i) ≠ 0)
    (hperm : ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, a i = b (σ i)) :
    holonomyScale a b = 1 := by
  rw [holonomyScale_eq_one_iff hb]
  rcases hperm with ⟨σ, hσ⟩
  simp_rw [hσ]
  exact Fintype.prod_equiv σ (fun i ↦ Real.sin (b (σ i))) (fun i ↦ Real.sin (b i)) (fun _ ↦ rfl)

private noncomputable def ringPointAux (O P₀ : P) {m : ℕ} (a b c : Fin m → ℝ) : ℕ → P
  | 0 => P₀
  | k + 1 =>
    if hk : k < m then
      glueVertex O (ringPointAux O P₀ a b c k) (a ⟨k, hk⟩) (b ⟨k, hk⟩) (c ⟨k, hk⟩)
    else
      ringPointAux O P₀ a b c k

/-- The sequence of `m + 1` vertices obtained by sequentially gluing triangles
`\Delta(a_i, b_i, c_i)` around `O` starting from `P₀`. -/
noncomputable def ringPoint (O P₀ : P) {m : ℕ} (a b c : Fin m → ℝ) (k : Fin (m + 1)) : P :=
  ringPointAux O P₀ a b c k.1

@[simp]
theorem ringPoint_zero (O P₀ : P) {m : ℕ} (a b c : Fin m → ℝ) :
    ringPoint O P₀ a b c 0 = P₀ := by
  rfl

theorem ringPoint_succ (O P₀ : P) {m : ℕ} (a b c : Fin m → ℝ) (i : Fin m) :
    ringPoint O P₀ a b c i.succ =
      glueVertex O (ringPoint O P₀ a b c i.castSucc) (a i) (b i) (c i) := by
  simp only [ringPoint, Fin.val_succ, Fin.val_castSucc, ringPointAux, i.isLt, dite_true, Fin.eta]

private lemma ringPointAux_vsub_eq (O P₀ : P) {m : ℕ} (a b c : Fin m → ℝ) :
    ∀ k, k ≤ m →
      ringPointAux O P₀ a b c k -ᵥ O =
        (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k),
            Real.sin (a j) / Real.sin (b j)) •
          (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
            ((∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < k), c j : ℝ) : Real.Angle)
            (P₀ -ᵥ O)
  | 0, _ => by
      simp [ringPointAux]
  | k + 1, hk => by
      have hlt : k < m := Nat.lt_of_succ_le hk
      have ih := ringPointAux_vsub_eq O P₀ a b c k hlt.le
      simp only [ringPointAux, hlt, dite_true, glueVertex_vsub]
      rw [ih, map_smul, Orientation.rotation_rotation, smul_smul]
      set S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < k)
      set S' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < k + 1)
      have hmem : (⟨k, hlt⟩ : Fin m) ∉ S := by simp [S]
      have hS' : S' = insert ⟨k, hlt⟩ S := by
        ext j
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      rw [hS', Finset.prod_insert hmem, Finset.sum_insert hmem, Real.Angle.coe_add]

/-- The final spoke vector `ringPoint (Fin.last m) -ᵥ O` equals the initial spoke vector scaled
by `holonomyScale a b` and rotated by `holonomyAngle c`. -/
theorem ringPoint_last_vsub (O P₀ : P) {m : ℕ} (a b c : Fin m → ℝ) :
    ringPoint O P₀ a b c (Fin.last m) -ᵥ O =
      holonomyScale a b •
        (Module.Oriented.positiveOrientation (R := ℝ) (M := V)).rotation
          (holonomyAngle c : Real.Angle) (P₀ -ᵥ O) := by
  have h := ringPointAux_vsub_eq O P₀ a b c m le_rfl
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.1 < m) = Finset.univ := by
    ext j; simp
  simpa [ringPoint, holonomyScale, holonomyAngle, hfilt] using h

theorem ringPoint_ne {O P₀ : P} {m : ℕ} {a b c : Fin m → ℝ}
    (h0 : P₀ ≠ O) (hvalid : ∀ i : Fin m, IsValidTriangleAngles (a i) (b i) (c i))
    (k : Fin (m + 1)) : ringPoint O P₀ a b c k ≠ O := by
  induction k using Fin.induction with
  | zero => simpa using h0
  | succ i ih =>
    rw [ringPoint_succ]
    exact glueVertex_ne (hvalid i) ih

theorem ringPoint_hasTriangleShape {O P₀ : P} {m : ℕ} {a b c : Fin m → ℝ}
    (h0 : P₀ ≠ O) (hvalid : ∀ i : Fin m, IsValidTriangleAngles (a i) (b i) (c i))
    (i : Fin m) :
    HasTriangleShape (ringPoint O P₀ a b c i.castSucc) (ringPoint O P₀ a b c i.succ)
      O (a i) (b i) (c i) := by
  rw [ringPoint_succ]
  exact hasTriangleShape_glueVertex (hvalid i) (ringPoint_ne h0 hvalid i.castSucc)

/-- **Smillie's holonomy closure criterion**: when the central angles sum to `2\pi = \tau`, the
glued triangle ring closes up (`ringPoint (Fin.last m) = P₀`) if and only if
`holonomyScale a b = 1`. -/
theorem ringPoint_last_eq_iff {O P₀ : P} {m : ℕ} {a b c : Fin m → ℝ}
    (h0 : P₀ ≠ O) (hsum : holonomyAngle c = 2 * Real.pi) :
    ringPoint O P₀ a b c (Fin.last m) = P₀ ↔ holonomyScale a b = 1 := by
  have hv0 : P₀ -ᵥ O ≠ 0 := vsub_ne_zero.mpr h0
  have hlast := ringPoint_last_vsub O P₀ a b c
  rw [hsum, Real.Angle.coe_two_pi, Orientation.rotation_zero,
    LinearIsometryEquiv.coe_refl, id_eq] at hlast
  constructor
  · intro heq
    rw [heq] at hlast
    have hsub : (holonomyScale a b - 1) • (P₀ -ᵥ O) = 0 := by
      rw [sub_smul, one_smul, ← hlast, sub_self]
    rcases smul_eq_zero.mp hsub with hsc | hv
    · linarith
    · exact absurd hv hv0
  · intro hsc
    rw [hsc, one_smul] at hlast
    exact vsub_left_cancel hlast

/-- Existence and uniqueness of a closed triangle ring around `O` starting at `P₀` whenever the
holonomy is trivial (`holonomyAngle c = 2\pi` and `holonomyScale a b = 1`). -/
theorem exists_unique_triangle_ring_of_holonomy {O P₀ : P} {m : ℕ} (hm : 0 < m)
    {a b c : Fin m → ℝ} (h0 : P₀ ≠ O)
    (hvalid : ∀ i : Fin m, IsValidTriangleAngles (a i) (b i) (c i))
    (hsum : holonomyAngle c = 2 * Real.pi) (hscale : holonomyScale a b = 1) :
    ∃! Q : Fin m → P, Q ⟨0, hm⟩ = P₀ ∧
      ∀ i : Fin m, HasTriangleShape (Q i)
        (Q ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) O (a i) (b i) (c i) := by
  refine ⟨fun i ↦ ringPoint O P₀ a b c i.castSucc, ⟨rfl, ?_⟩, ?_⟩
  · intro i
    dsimp only
    have hshape := ringPoint_hasTriangleShape h0 hvalid i
    by_cases hlt : i.1 + 1 < m
    · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have heq : ringPoint O P₀ a b c (Fin.castSucc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) =
          ringPoint O P₀ a b c i.succ := by
        congr 1; ext; simpa using hmod
      rwa [heq]
    · have hi : i.1 + 1 = m := by omega
      have hmod : (i.1 + 1) % m = 0 := by rw [hi, Nat.mod_self]
      have hlast : ringPoint O P₀ a b c i.succ = P₀ := by
        have hs : i.succ = Fin.last m := by ext; exact hi
        rw [hs, (ringPoint_last_eq_iff h0 hsum).mpr hscale]
      have hq : ringPoint O P₀ a b c (Fin.castSucc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) = P₀ := by
        have hzero : Fin.castSucc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩ = 0 := by
          ext; simpa using hmod
        rw [hzero, ringPoint_zero]
      have heq : ringPoint O P₀ a b c (Fin.castSucc ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) =
          ringPoint O P₀ a b c i.succ := hq.trans hlast.symm
      rwa [heq]
  · rintro Q ⟨hQ0, hQ⟩
    funext i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => exact hQ0
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have hstep := hQ ⟨k, hk'⟩
      have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      have hstep' : HasTriangleShape (Q ⟨k, hk'⟩) (Q ⟨k + 1, hk⟩) O (a ⟨k, hk'⟩)
          (b ⟨k, hk'⟩) (c ⟨k, hk'⟩) := by
        convert hstep using 2
        ext; exact hmod.symm
      rw [ih hk'] at hstep'
      have hring := ringPoint_hasTriangleShape h0 hvalid ⟨k, hk'⟩
      exact hasTriangleShape_unique₂ hstep' hring

/-- **EZ Holonomy Lemma** (Doyle--Sethi, Section 2): a collection of triangle shapes
`\Delta(a_i, b_i, c_i)` arranged in a ring around their `c_i` vertices has trivial holonomy and
closes up uniquely around any center `O` and initial spoke `P₀ ≠ O` if `\sum c_i = 2\pi` and
the trailing angles `a` are a permutation of the leading angles `b`. -/
theorem ez_holonomy {O P₀ : P} {m : ℕ} (hm : 0 < m)
    {a b c : Fin m → ℝ} (h0 : P₀ ≠ O)
    (hvalid : ∀ i : Fin m, IsValidTriangleAngles (a i) (b i) (c i))
    (hsum : holonomyAngle c = 2 * Real.pi)
    (hperm : ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, a i = b (σ i)) :
    holonomyScale a b = 1 ∧
    ringPoint O P₀ a b c (Fin.last m) = P₀ ∧
    ∃! Q : Fin m → P, Q ⟨0, hm⟩ = P₀ ∧
      ∀ i : Fin m, HasTriangleShape (Q i)
        (Q ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) O (a i) (b i) (c i) := by
  have hscale := holonomyScale_eq_one_of_perm (fun i ↦ (hvalid i).sin_ne_zero₂) hperm
  exact ⟨hscale, (ringPoint_last_eq_iff h0 hsum).mpr hscale,
    exists_unique_triangle_ring_of_holonomy hm h0 hvalid hsum hscale⟩

/-- **Closing-sector holonomy lemma**: if `m - 1` consecutive triangles around `O` already have
shapes `\Delta(a_i, b_i, c_i)` (`0 ≤ i < m - 1`) and the full `m`-triangle ring has trivial
holonomy (`holonomyAngle c = 2\pi`, `holonomyScale a b = 1`), then the closing triangle
`(Q_{m-1}, Q_0, O)` automatically has shape `\Delta(a_{m-1}, b_{m-1}, c_{m-1})`. -/
theorem hasTriangleShape_closing_of_holonomy {O : P} {m : ℕ} (hm : 0 < m)
    {Q : Fin m → P} {a b c : Fin m → ℝ}
    (h0 : Q ⟨0, hm⟩ ≠ O)
    (hvalid : ∀ i : Fin m, IsValidTriangleAngles (a i) (b i) (c i))
    (hsum : holonomyAngle c = 2 * Real.pi) (hscale : holonomyScale a b = 1)
    (hprev : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      HasTriangleShape (Q i) (Q ⟨i.1 + 1, hi⟩) O (a i) (b i) (c i)) :
    HasTriangleShape (Q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (Q ⟨0, hm⟩) O
      (a ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      (c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  have hQ_eq : ∀ k (hk : k < m),
      Q ⟨k, hk⟩ = ringPoint O (Q ⟨0, hm⟩) a b c ⟨k, Nat.lt_succ_of_lt hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 := hprev ⟨k, hk'⟩ hk
      rw [ih hk'] at h1
      have h2 := ringPoint_hasTriangleShape h0 hvalid ⟨k, hk'⟩
      exact hasTriangleShape_unique₂ h1 h2
  have hlast_idx : m - 1 < m := Nat.sub_lt hm zero_lt_one
  have hlast_shape := ringPoint_hasTriangleShape h0 hvalid ⟨m - 1, hlast_idx⟩
  have hsucc_eq : (⟨m - 1, hlast_idx⟩ : Fin m).succ = Fin.last m := by
    ext; simp; omega
  rw [hsucc_eq, (ringPoint_last_eq_iff h0 hsum).mpr hscale] at hlast_shape
  rwa [hQ_eq (m - 1) hlast_idx]

/-- EZ Holonomy specialization of `hasTriangleShape_closing_of_holonomy`. -/
theorem hasTriangleShape_closing_of_ez_holonomy {O : P} {m : ℕ} (hm : 0 < m)
    {Q : Fin m → P} {a b c : Fin m → ℝ}
    (h0 : Q ⟨0, hm⟩ ≠ O)
    (hvalid : ∀ i : Fin m, IsValidTriangleAngles (a i) (b i) (c i))
    (hsum : holonomyAngle c = 2 * Real.pi)
    (hperm : ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, a i = b (σ i))
    (hprev : ∀ (i : Fin m) (hi : i.1 + 1 < m),
      HasTriangleShape (Q i) (Q ⟨i.1 + 1, hi⟩) O (a i) (b i) (c i)) :
    HasTriangleShape (Q ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (Q ⟨0, hm⟩) O
      (a ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) (b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
      (c ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :=
  hasTriangleShape_closing_of_holonomy hm h0 hvalid hsum
    (holonomyScale_eq_one_of_perm (fun i ↦ (hvalid i).sin_ne_zero₂) hperm) hprev

/-! ### Gluing Helpers: Straight Edges and Corner Fans -/

/-- If two adjacent triangles `(p₁, p₂, O)` and `(p₂, p₃, O)` share edge `(O, p₂)` and their
interior angles at `p₂` sum to `\pi`, then `p₂` lies strictly between `p₁` and `p₃`. -/
theorem sbtw_of_adjacent_shapes {O p₁ p₂ p₃ : P} {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : HasTriangleShape p₁ p₂ O a₁ b₁ c₁) (h₂ : HasTriangleShape p₂ p₃ O a₂ b₂ c₂)
    (hsum : b₁ + a₂ = Real.pi) :
    Sbtw ℝ p₁ p₂ p₃ := by
  rw [← EuclideanGeometry.oangle_eq_pi_iff_sbtw]
  have h1 : ∡ O p₂ p₁ = (b₁ : Real.Angle) := h₁.oangle₂
  have h2 : ∡ p₃ p₂ O = (a₂ : Real.Angle) := h₂.oangle₁
  have htotal : ∡ p₃ p₂ p₁ = (Real.pi : Real.Angle) := by
    rw [← EuclideanGeometry.oangle_add h₂.ne₂₁ h₁.ne₃₂ h₁.ne₁₂, h2, h1,
      ← Real.Angle.coe_add, add_comm, hsum]
  rw [oangle_rev, htotal, Real.Angle.neg_coe_pi]

/-- A fan of `n` triangles `(V, Q_k, Q_{k+1})` sharing vertex `V` with shapes
`\Delta(a_k, b_k, c_k)` (`0 ≤ k < n`) determines the outer triangle `(V, Q_0, Q_n)` of shape
`\Delta(A, B, C)` whenever `A = \sum a_k` and
`\prod (\sin b_k / \sin c_k) = \sin B / \sin C`. -/
theorem hasTriangleShape_of_fan {V₀ : P} {n : ℕ} {Q : Fin (n + 1) → P}
    {a b c : Fin n → ℝ} {A B C : ℝ}
    (hQ0 : Q 0 ≠ V₀)
    (hfan : ∀ k : Fin n, HasTriangleShape V₀ (Q k.castSucc) (Q k.succ) (a k) (b k) (c k))
    (hvalid : IsValidTriangleAngles A B C)
    (hA : ∑ k : Fin n, a k = A)
    (hprod : ∏ k : Fin n, Real.sin (b k) / Real.sin (c k) = Real.sin B / Real.sin C) :
    HasTriangleShape V₀ (Q 0) (Q (Fin.last n)) A B C := by
  have hQ_eq : ∀ k : Fin (n + 1), Q k = ringPoint V₀ (Q 0) b c a k := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hcyc := (hfan i).cyclic
      rw [ih] at hcyc
      have hring := ringPoint_hasTriangleShape hQ0 (fun j ↦ (hfan j).valid.cyclic) i
      exact hasTriangleShape_unique₂ hcyc hring
  have hv := ringPoint_last_vsub V₀ (Q 0) b c a
  rw [← hQ_eq (Fin.last n), holonomyScale_def, holonomyAngle_def, hA, hprod] at hv
  exact (hasTriangleShape_of_vsub_eq hvalid.cyclic hQ0 hv).cyclic.cyclic

end PlaneGeometry

end Papers.arxiv_1804_04024
