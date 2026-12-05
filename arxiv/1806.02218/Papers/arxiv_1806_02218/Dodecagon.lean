module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "Another (wrong)
   construction of $\pi$", arXiv:1806.02218 (v1), https://arxiv.org/abs/1806.02218. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Canonical Unit Regular Dodecagon and Planar Line Incidence

This module defines the planar regular dodecagon $A_0 A_1 \dots A_{11}$ of unit side length
with $A_0 = (0, 0)$ and $A_1 = (1, 0)$ in `EuclideanSpace ℝ (Fin 2)` used in Section 2 of
Zoltán Kovács, *"Another (wrong) construction of $\pi$"* (`arXiv:1806.02218v1`), proves that it
coincides with `Polygon.regular 12 dodecagonCenter dodecagonRadius (-7 * Real.pi / 12)`, and
establishes exact Cartesian equations for affine lines `line[ℝ, P, Q]`.

## Main declarations

- `Papers.arxiv_1806_02218.dodecagonCenter` and `Papers.arxiv_1806_02218.dodecagonRadius`:
  circumcenter `(1 / 2, 1 + √3 / 2)` and circumradius `√(2 + √3)` of the unit regular dodecagon.
- `Papers.arxiv_1806_02218.dodecagon`: the positively oriented unit regular 12-gon
  $A_0 A_1 \dots A_{11}$ with $A_0 = (0, 0)$ and $A_1 = (1, 0)$.
- `Papers.arxiv_1806_02218.dodecagon_eq_regular`,
  `Papers.arxiv_1806_02218.dodecagon_isPosRegular`, and
  `Papers.arxiv_1806_02218.dodecagon_edgeLength`: regularity and unit-edge properties of
  `dodecagon`.
- `Papers.arxiv_1806_02218.mem_line_iff_linear_eq` and
  `Papers.arxiv_1806_02218.unique_line_intersection`: exact Cartesian equation criterion and
  uniqueness of intersections for planar affine lines `line[ℝ, P, Q]`.

## Source correspondence

- Coordinates of $A_0, A_1, A_3, A_6, A_7, A_8, A_9, A_{11}$: Section 2 (`pi.tex`, lines 61–65)
  and Figure 2 (`\label{fig2}`, `pi.tex`, lines 67–72).
-/

public section

namespace Papers.arxiv_1806_02218

open Polygon
open scoped EuclideanGeometry

/-- Circumcenter `(1 / 2, 1 + √3 / 2)` of the unit regular dodecagon with $A_0 = (0, 0)$ and
$A_1 = (1, 0)$. -/
@[expose] noncomputable def dodecagonCenter : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 2, 1 + Real.sqrt 3 / 2]

/-- Definitional expansion of `dodecagonCenter`. -/
theorem dodecagonCenter_def :
    dodecagonCenter = !₂[1 / 2, 1 + Real.sqrt 3 / 2] := rfl

/-- First coordinate of `dodecagonCenter`. -/
@[simp]
theorem dodecagonCenter_zero : dodecagonCenter 0 = 1 / 2 := rfl

/-- Second coordinate of `dodecagonCenter`. -/
@[simp]
theorem dodecagonCenter_one : dodecagonCenter 1 = 1 + Real.sqrt 3 / 2 := rfl

/-- Circumradius `√(2 + √3)` of a regular dodecagon of side length `1`. -/
@[expose] noncomputable def dodecagonRadius : ℝ :=
  Real.sqrt (2 + Real.sqrt 3)

/-- Definitional expansion of `dodecagonRadius`. -/
theorem dodecagonRadius_def :
    dodecagonRadius = Real.sqrt (2 + Real.sqrt 3) := rfl

/-- Positivity of `dodecagonRadius`. -/
theorem dodecagonRadius_pos : 0 < dodecagonRadius := by
  rw [dodecagonRadius_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma dodecagonRadius_sq : dodecagonRadius ^ 2 = 2 + Real.sqrt 3 := by
  rw [dodecagonRadius_def, Real.sq_sqrt (by positivity)]

private lemma dodecagonRadius_mul_sqrt_two :
    dodecagonRadius * Real.sqrt 2 = 1 + Real.sqrt 3 := by
  have h1 : 0 ≤ dodecagonRadius := le_of_lt dodecagonRadius_pos
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : 0 ≤ 1 + Real.sqrt 3 := by positivity
  have hsq : (dodecagonRadius * Real.sqrt 2) ^ 2 = (1 + Real.sqrt 3) ^ 2 := by
    calc
      (dodecagonRadius * Real.sqrt 2) ^ 2
          = dodecagonRadius ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = (2 + Real.sqrt 3) * 2 := by rw [dodecagonRadius_sq, Real.sq_sqrt (by norm_num)]
      _ = 4 + 2 * Real.sqrt 3 := by ring
      _ = 1 + 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; ring
      _ = (1 + Real.sqrt 3) ^ 2 := by ring
  exact (sq_eq_sq₀ (mul_nonneg h1 h2) h3).mp hsq

/-- The unit regular dodecagon $A_0 A_1 \dots A_{11}$ in the upper half-plane with $A_0 = (0, 0)$
and $A_1 = (1, 0)$, ordered counterclockwise. -/
@[expose] noncomputable def dodecagon : Polygon (EuclideanSpace ℝ (Fin 2)) 12 :=
  ⟨![
    !₂[0, 0],
    !₂[1, 0],
    !₂[1 + Real.sqrt 3 / 2, 1 / 2],
    !₂[3 / 2 + Real.sqrt 3 / 2, 1 / 2 + Real.sqrt 3 / 2],
    !₂[3 / 2 + Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3 / 2],
    !₂[1 + Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3],
    !₂[1, 2 + Real.sqrt 3],
    !₂[0, 2 + Real.sqrt 3],
    !₂[-Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3],
    !₂[-1 / 2 - Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3 / 2],
    !₂[-1 / 2 - Real.sqrt 3 / 2, 1 / 2 + Real.sqrt 3 / 2],
    !₂[-Real.sqrt 3 / 2, 1 / 2]
  ]⟩

/-- Vertex $A_0 = (0, 0)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_zero : dodecagon 0 = !₂[0, 0] := rfl

/-- Vertex $A_1 = (1, 0)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_one : dodecagon 1 = !₂[1, 0] := rfl

/-- Vertex $A_2 = (1 + \sqrt{3}/2, 1/2)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_two : dodecagon 2 = !₂[1 + Real.sqrt 3 / 2, 1 / 2] := rfl

/-- Vertex $A_3 = (3/2 + \sqrt{3}/2, 1/2 + \sqrt{3}/2)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_three :
    dodecagon 3 = !₂[3 / 2 + Real.sqrt 3 / 2, 1 / 2 + Real.sqrt 3 / 2] := rfl

/-- Vertex $A_4 = (3/2 + \sqrt{3}/2, 3/2 + \sqrt{3}/2)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_four :
    dodecagon 4 = !₂[3 / 2 + Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3 / 2] := rfl

/-- Vertex $A_5 = (1 + \sqrt{3}/2, 3/2 + \sqrt{3})$ of `dodecagon`. -/
@[simp]
theorem dodecagon_five :
    dodecagon 5 = !₂[1 + Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3] := rfl

/-- Vertex $A_6 = (1, 2 + \sqrt{3})$ of `dodecagon`. -/
@[simp]
theorem dodecagon_six : dodecagon 6 = !₂[1, 2 + Real.sqrt 3] := rfl

/-- Vertex $A_7 = (0, 2 + \sqrt{3})$ of `dodecagon`. -/
@[simp]
theorem dodecagon_seven : dodecagon 7 = !₂[0, 2 + Real.sqrt 3] := rfl

/-- Vertex $A_8 = (-\sqrt{3}/2, 3/2 + \sqrt{3})$ of `dodecagon`. -/
@[simp]
theorem dodecagon_eight : dodecagon 8 = !₂[-Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3] := rfl

/-- Vertex $A_9 = (-1/2 - \sqrt{3}/2, 3/2 + \sqrt{3}/2)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_nine :
    dodecagon 9 = !₂[-1 / 2 - Real.sqrt 3 / 2, 3 / 2 + Real.sqrt 3 / 2] := rfl

/-- Vertex $A_{10} = (-1/2 - \sqrt{3}/2, 1/2 + \sqrt{3}/2)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_ten :
    dodecagon 10 = !₂[-1 / 2 - Real.sqrt 3 / 2, 1 / 2 + Real.sqrt 3 / 2] := rfl

/-- Vertex $A_{11} = (-\sqrt{3}/2, 1/2)$ of `dodecagon`. -/
@[simp]
theorem dodecagon_eleven : dodecagon 11 = !₂[-Real.sqrt 3 / 2, 1 / 2] := rfl

private lemma cos_pi_div_twelve :
    Real.cos (Real.pi / 12) = Real.sqrt 2 * (1 + Real.sqrt 3) / 4 := by
  have h : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [h, Real.cos_sub, Real.cos_pi_div_three, Real.cos_pi_div_four,
    Real.sin_pi_div_three, Real.sin_pi_div_four]
  ring

private lemma sin_pi_div_twelve :
    Real.sin (Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
  have h : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
  rw [h, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_four,
    Real.cos_pi_div_three, Real.sin_pi_div_four]
  ring

private lemma radius_mul_cos_pi_div_twelve :
    dodecagonRadius * Real.cos (Real.pi / 12) = 1 + Real.sqrt 3 / 2 := by
  rw [cos_pi_div_twelve]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    dodecagonRadius * (Real.sqrt 2 * (1 + Real.sqrt 3) / 4)
        = (dodecagonRadius * Real.sqrt 2) * (1 + Real.sqrt 3) / 4 := by ring
    _ = (1 + Real.sqrt 3) * (1 + Real.sqrt 3) / 4 := by rw [dodecagonRadius_mul_sqrt_two]
    _ = (1 + 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2) / 4 := by ring
    _ = 1 + Real.sqrt 3 / 2 := by rw [hsq]; ring

private lemma radius_mul_sin_pi_div_twelve :
    dodecagonRadius * Real.sin (Real.pi / 12) = 1 / 2 := by
  rw [sin_pi_div_twelve]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    dodecagonRadius * (Real.sqrt 2 * (Real.sqrt 3 - 1) / 4)
        = (dodecagonRadius * Real.sqrt 2) * (Real.sqrt 3 - 1) / 4 := by ring
    _ = (1 + Real.sqrt 3) * (Real.sqrt 3 - 1) / 4 := by rw [dodecagonRadius_mul_sqrt_two]
    _ = (Real.sqrt 3 ^ 2 - 1) / 4 := by ring
    _ = 1 / 2 := by rw [hsq]; ring

private lemma radius_mul_cos_pi_div_four :
    dodecagonRadius * Real.cos (Real.pi / 4) = (1 + Real.sqrt 3) / 2 := by
  rw [Real.cos_pi_div_four]
  calc
    dodecagonRadius * (Real.sqrt 2 / 2) = (dodecagonRadius * Real.sqrt 2) / 2 := by ring
    _ = (1 + Real.sqrt 3) / 2 := by rw [dodecagonRadius_mul_sqrt_two]

private lemma radius_mul_sin_pi_div_four :
    dodecagonRadius * Real.sin (Real.pi / 4) = (1 + Real.sqrt 3) / 2 := by
  rw [Real.sin_pi_div_four]
  calc
    dodecagonRadius * (Real.sqrt 2 / 2) = (dodecagonRadius * Real.sqrt 2) / 2 := by ring
    _ = (1 + Real.sqrt 3) / 2 := by rw [dodecagonRadius_mul_sqrt_two]

private noncomputable abbrev canonRegular : Polygon (EuclideanSpace ℝ (Fin 2)) 12 :=
  Polygon.regular 12 dodecagonCenter dodecagonRadius (-7 * Real.pi / 12)

private lemma canonRegular_zero : canonRegular 0 = dodecagon 0 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 = -(Real.pi / 12 + Real.pi / 2) := by ring
  rw [h1, Real.cos_neg, Real.sin_neg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  fin_cases i
  · simp [radius_mul_sin_pi_div_twelve]
  · simp [radius_mul_cos_pi_div_twelve]

private lemma canonRegular_one : canonRegular 1 = dodecagon 1 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi / 12 = -(Real.pi / 2 - Real.pi / 12) := by ring
  rw [h1, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  fin_cases i
  · simp [radius_mul_sin_pi_div_twelve]; norm_num
  · simp [radius_mul_cos_pi_div_twelve]

private lemma canonRegular_two : canonRegular 2 = dodecagon 2 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 2 / 12 = -(Real.pi / 4) := by ring
  rw [h1, Real.cos_neg, Real.sin_neg]
  fin_cases i
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring

private lemma canonRegular_three : canonRegular 3 = dodecagon 3 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 3 / 12 = -(Real.pi / 12) := by ring
  rw [h1, Real.cos_neg, Real.sin_neg]
  fin_cases i
  · simp [radius_mul_cos_pi_div_twelve]; ring
  · simp [radius_mul_sin_pi_div_twelve]; ring

private lemma canonRegular_four : canonRegular 4 = dodecagon 4 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 4 / 12 = Real.pi / 12 := by ring
  rw [h1]
  fin_cases i
  · simp [radius_mul_cos_pi_div_twelve]; ring
  · simp [radius_mul_sin_pi_div_twelve]; ring

private lemma canonRegular_five : canonRegular 5 = dodecagon 5 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 5 / 12 = Real.pi / 4 := by ring
  rw [h1]
  fin_cases i
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring

private lemma canonRegular_six : canonRegular 6 = dodecagon 6 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 6 / 12 = Real.pi / 2 - Real.pi / 12 := by ring
  rw [h1, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  fin_cases i
  · simp [radius_mul_sin_pi_div_twelve]; ring
  · simp [radius_mul_cos_pi_div_twelve]; ring

private lemma canonRegular_seven : canonRegular 7 = dodecagon 7 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 7 / 12 = Real.pi / 12 + Real.pi / 2 := by ring
  rw [h1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  fin_cases i
  · simp [radius_mul_sin_pi_div_twelve]
  · simp [radius_mul_cos_pi_div_twelve]; ring

private lemma canonRegular_eight : canonRegular 8 = dodecagon 8 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 8 / 12 = Real.pi - Real.pi / 4 := by ring
  rw [h1, Real.cos_pi_sub, Real.sin_pi_sub]
  fin_cases i
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring

private lemma canonRegular_nine : canonRegular 9 = dodecagon 9 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 9 / 12 = Real.pi - Real.pi / 12 := by ring
  rw [h1, Real.cos_pi_sub, Real.sin_pi_sub]
  fin_cases i
  · simp [radius_mul_cos_pi_div_twelve]; ring
  · simp [radius_mul_sin_pi_div_twelve]; ring

private lemma canonRegular_ten : canonRegular 10 = dodecagon 10 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 10 / 12 = Real.pi / 12 + Real.pi := by ring
  rw [h1, Real.cos_add_pi, Real.sin_add_pi]
  fin_cases i
  · simp [radius_mul_cos_pi_div_twelve]; ring
  · simp [radius_mul_sin_pi_div_twelve]; ring

private lemma canonRegular_eleven : canonRegular 11 = dodecagon 11 := by
  ext i
  rw [Polygon.regular_apply]
  norm_num [Nat.cast_ofNat]
  have h1 : -(7 * Real.pi) / 12 + 2 * Real.pi * 11 / 12 = Real.pi / 4 + Real.pi := by ring
  rw [h1, Real.cos_add_pi, Real.sin_add_pi]
  fin_cases i
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring
  · simp [← mul_div_assoc, dodecagonRadius_mul_sqrt_two]; ring

/-- `dodecagon` equals `Polygon.regular 12 dodecagonCenter dodecagonRadius (-7 * Real.pi / 12)`. -/
theorem dodecagon_eq_regular :
    dodecagon = Polygon.regular 12 dodecagonCenter dodecagonRadius (-7 * Real.pi / 12) := by
  apply Polygon.ext
  intro k
  fin_cases k
  · exact canonRegular_zero.symm
  · exact canonRegular_one.symm
  · exact canonRegular_two.symm
  · exact canonRegular_three.symm
  · exact canonRegular_four.symm
  · exact canonRegular_five.symm
  · exact canonRegular_six.symm
  · exact canonRegular_seven.symm
  · exact canonRegular_eight.symm
  · exact canonRegular_nine.symm
  · exact canonRegular_ten.symm
  · exact canonRegular_eleven.symm

/-- `dodecagon` is positively oriented regular with respect to `stdPlaneOrientation`. -/
theorem dodecagon_isPosRegular :
    dodecagon.IsPosRegular EuclideanGeometry.stdPlaneOrientation := by
  rw [dodecagon_eq_regular]
  exact Polygon.isPosRegular_regular 12 dodecagonCenter
    (le_of_lt dodecagonRadius_pos) (-7 * Real.pi / 12)

/-- `dodecagon` is regular with respect to `stdPlaneOrientation`. -/
theorem dodecagon_isRegular :
    dodecagon.IsRegular EuclideanGeometry.stdPlaneOrientation :=
  dodecagon_isPosRegular.isRegular

/-- Every side of `dodecagon` has unit Euclidean length `1`. -/
theorem dodecagon_edgeLength (k : Fin 12) : dodecagon.edgeLength k = 1 := by
  rw [dodecagon_eq_regular, Polygon.edgeLength_regular (by norm_num) dodecagonCenter
    (le_of_lt dodecagonRadius_pos) (-7 * Real.pi / 12) k]
  norm_num [Nat.cast_ofNat]
  rw [show 2 * dodecagonRadius * Real.sin (Real.pi / 12) =
    2 * (dodecagonRadius * Real.sin (Real.pi / 12)) by ring, radius_mul_sin_pi_div_twelve]
  norm_num

/-- Every vertex of `dodecagon` lies at distance `dodecagonRadius` from `dodecagonCenter`. -/
theorem dodecagon_dist_center (k : Fin 12) :
    dist (dodecagon k) dodecagonCenter = dodecagonRadius := by
  rw [dodecagon_eq_regular]
  exact Polygon.dist_regular_center 12 dodecagonCenter
    (le_of_lt dodecagonRadius_pos) (-7 * Real.pi / 12) k

private lemma mem_line_iff_exists_smul {P Q X : EuclideanSpace ℝ (Fin 2)} :
    X ∈ line[ℝ, P, Q] ↔ ∃ t : ℝ, P + t • (Q - P) = X := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    simp
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    simp
    ring

private lemma mem_line_iff_det {P Q X : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) :
    X ∈ line[ℝ, P, Q] ↔
      (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0) = 0 := by
  rw [mem_line_iff_exists_smul]
  constructor
  · rintro ⟨t, rfl⟩
    simp
    ring
  · intro hdet
    have hne : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hPQ
      ext i
      fin_cases i <;> simp at h ⊢ <;> linarith
    rcases hne with hx | hy
    · refine ⟨(X 0 - P 0) / (Q 0 - P 0), ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp [hx]
        ring
      · simp
        field_simp [hx]
        linarith
    · refine ⟨(X 1 - P 1) / (Q 1 - P 1), ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp [hy]
        linarith
      · simp
        field_simp [hy]
        ring

/-- Cartesian equation criterion for membership in `line[ℝ, P, Q]`. If `P ≠ Q`, `(a, b) ≠ (0, 0)`,
and both `P` and `Q` satisfy `a * X 0 + b * X 1 = c`, then `X ∈ line[ℝ, P, Q]` holds if and only
if `a * X 0 + b * X 1 = c`. -/
theorem mem_line_iff_linear_eq {P Q X : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q)
    {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hP : a * P 0 + b * P 1 = c) (hQ : a * Q 0 + b * Q 1 = c) :
    X ∈ line[ℝ, P, Q] ↔ a * X 0 + b * X 1 = c := by
  have hdir : a * (Q 0 - P 0) + b * (Q 1 - P 1) = 0 := by linarith
  constructor
  · intro hX
    rcases (mem_line_iff_exists_smul).mp hX with ⟨t, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc
      a * (P 0 + t * (Q 0 - P 0)) + b * (P 1 + t * (Q 1 - P 1))
          = (a * P 0 + b * P 1) + t * (a * (Q 0 - P 0) + b * (Q 1 - P 1)) := by ring
      _ = c := by rw [hP, hdir]; ring
  · intro hX
    rw [mem_line_iff_det hPQ]
    have hX0 : a * (X 0 - P 0) + b * (X 1 - P 1) = 0 := by linarith
    rcases hab with ha | hb
    · have hmul : a * ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)) = 0 := by
        calc
          a * ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0))
              = (a * (Q 0 - P 0) + b * (Q 1 - P 1)) * (X 1 - P 1) -
                  (Q 1 - P 1) * (a * (X 0 - P 0) + b * (X 1 - P 1)) := by ring
          _ = 0 := by rw [hdir, hX0]; ring
      exact (mul_eq_zero.mp hmul).resolve_left ha
    · have hmul : b * ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)) = 0 := by
        calc
          b * ((Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0))
              = (Q 0 - P 0) * (a * (X 0 - P 0) + b * (X 1 - P 1)) -
                  (a * (Q 0 - P 0) + b * (Q 1 - P 1)) * (X 0 - P 0) := by ring
          _ = 0 := by rw [hdir, hX0]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hb

/-- Uniqueness of the intersection point of two non-parallel lines given by linear equations
`a₁ * x + b₁ * y = c₁` and `a₂ * x + b₂ * y = c₂` with `a₁ * b₂ - a₂ * b₁ ≠ 0`. -/
theorem unique_line_intersection {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0) {X Y : EuclideanSpace ℝ (Fin 2)}
    (hX1 : a₁ * X 0 + b₁ * X 1 = c₁) (hX2 : a₂ * X 0 + b₂ * X 1 = c₂)
    (hY1 : a₁ * Y 0 + b₁ * Y 1 = c₁) (hY2 : a₂ * Y 0 + b₂ * Y 1 = c₂) :
    X = Y := by
  ext i
  fin_cases i
  · have h0 : (a₁ * b₂ - a₂ * b₁) * (X 0 - Y 0) = 0 := by
      calc
        (a₁ * b₂ - a₂ * b₁) * (X 0 - Y 0)
            = b₂ * ((a₁ * X 0 + b₁ * X 1) - (a₁ * Y 0 + b₁ * Y 1)) -
                b₁ * ((a₂ * X 0 + b₂ * X 1) - (a₂ * Y 0 + b₂ * Y 1)) := by ring
        _ = 0 := by rw [hX1, hY1, hX2, hY2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdet)
  · have h1 : (a₁ * b₂ - a₂ * b₁) * (X 1 - Y 1) = 0 := by
      calc
        (a₁ * b₂ - a₂ * b₁) * (X 1 - Y 1)
            = a₁ * ((a₂ * X 0 + b₂ * X 1) - (a₂ * Y 0 + b₂ * Y 1)) -
                a₂ * ((a₁ * X 0 + b₁ * X 1) - (a₁ * Y 0 + b₁ * Y 1)) := by ring
        _ = 0 := by rw [hX1, hY1, hX2, hY2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet)

end Papers.arxiv_1806_02218
