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

public import Papers.arxiv_1806_02218.Dodecagon
public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Dodecagon Diagonal Construction Approximating $\pi$

This module formalizes the complete construction, intermediate equations, geometric angle proof,
exact segment length computation, four-digit approximation to $\pi$, and similarity invariance
for any positively oriented regular dodecagon in Zoltán Kovács, *"Another (wrong) construction
of $\pi$"* (`arXiv:1806.02218v1`).

## Main declarations

- `Papers.arxiv_1806_02218.pointR` and `Papers.arxiv_1806_02218.pointS`:
  the intersection points $R = (-2/\sqrt{3}, 0)$ of $A_{11} A_6$ with $A_0 A_1$ and
  $S = ((\sqrt{3}-3)/2, (3\sqrt{3}+1)/2)$ of $A_3 A_8$ with $A_7 A_9$.
- `Papers.arxiv_1806_02218.mem_line_A11_A6_iff`, `Papers.arxiv_1806_02218.mem_line_A0_A1_iff`,
  `Papers.arxiv_1806_02218.mem_line_A3_A8_iff`, `Papers.arxiv_1806_02218.mem_line_A7_A9_iff`:
  exact Cartesian equations of the four construction lines.
- `Papers.arxiv_1806_02218.angle_pointR_A1_A6`,
  `Papers.arxiv_1806_02218.angle_A1_A6_A11`, and
  `Papers.arxiv_1806_02218.dist_A1_pointR_eq_mul_tan`:
  the alternative $30^\circ$-$60^\circ$-$90^\circ$ inscribed-angle derivation of $|A_1 R|$.
- `Papers.arxiv_1806_02218.dist_pointR_pointS`:
  exact length $|RS| = \sqrt{40/3 - 2\sqrt{3}}$.
- `Papers.arxiv_1806_02218.abs_dist_pointR_pointS_sub_pi_lt` and
  `Papers.arxiv_1806_02218.dist_pointR_pointS_ne_pi`:
  four-digit accuracy $| |RS| - \pi | < 10^{-4}$ and strict inequality $|RS| \ne \pi$.
- `Papers.arxiv_1806_02218.exists_unique_intersections_and_dist_eq`:
  coordinate-free theorem for any positively oriented regular dodecagon `poly`.

## Source correspondence

- Line $A_{11} A_6$ equation and coordinates of $R$: Section 2 (`pi.tex`, lines 74–77).
- Alternative angle proof for $|A_1 R| = 1 + 2/\sqrt{3}$: Section 2 (`pi.tex`, lines 78–81).
- Orthogonality $A_3 A_8 \perp A_6 A_{11}$ and equations of $A_3 A_8$, $A_7 A_9$:
  Section 2 (`pi.tex`, lines 83–87).
- Linear system for $S$ and length $|RS| = \sqrt{40/3 - 2\sqrt{3}}$:
  Section 2 (`pi.tex`, lines 89–97).
- Four-digit approximation to $\pi$: Abstract (`pi.tex`, lines 27–31), Section 1
  (`pi.tex`, line 41), and Figure 1 (`\label{fig1}`, `pi.tex`, lines 53–58).
-/

public section

namespace Papers.arxiv_1806_02218

open Polygon
open scoped EuclideanGeometry

/-- Intersection point $R = (-2 / \sqrt{3}, 0)$ of the diagonal line $A_{11} A_6$ with the
baseline $A_0 A_1$. -/
@[expose] noncomputable def pointR : EuclideanSpace ℝ (Fin 2) :=
  !₂[-2 / Real.sqrt 3, 0]

/-- Definitional expansion of `pointR`. -/
theorem pointR_def : pointR = !₂[-2 / Real.sqrt 3, 0] := rfl

/-- First coordinate of `pointR`. -/
@[simp]
theorem pointR_zero : pointR 0 = -2 / Real.sqrt 3 := rfl

/-- Second coordinate of `pointR`. -/
@[simp]
theorem pointR_one : pointR 1 = 0 := rfl

/-- Intersection point $S = ((\sqrt{3} - 3) / 2, (3\sqrt{3} + 1) / 2)$ of the diagonal lines
$A_3 A_8$ and $A_7 A_9$. -/
@[expose] noncomputable def pointS : EuclideanSpace ℝ (Fin 2) :=
  !₂[(Real.sqrt 3 - 3) / 2, (3 * Real.sqrt 3 + 1) / 2]

/-- Definitional expansion of `pointS`. -/
theorem pointS_def :
    pointS = !₂[(Real.sqrt 3 - 3) / 2, (3 * Real.sqrt 3 + 1) / 2] := rfl

/-- First coordinate of `pointS`. -/
@[simp]
theorem pointS_zero : pointS 0 = (Real.sqrt 3 - 3) / 2 := rfl

/-- Second coordinate of `pointS`. -/
@[simp]
theorem pointS_one : pointS 1 = (3 * Real.sqrt 3 + 1) / 2 := rfl

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_three_ne_zero : Real.sqrt 3 ≠ 0 := by
  positivity

private lemma norm_eq_sqrt_sq_add_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dodecagon_eleven_ne_six : dodecagon 11 ≠ dodecagon 6 := by
  intro h
  have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [dodecagon_eleven, dodecagon_six, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have : 0 < Real.sqrt 3 := by positivity
  linarith

private lemma dodecagon_zero_ne_one : dodecagon 0 ≠ dodecagon 1 := by
  intro h
  have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  simp only [dodecagon_zero, dodecagon_one, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma dodecagon_three_ne_eight : dodecagon 3 ≠ dodecagon 8 := by
  intro h
  have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  simp only [dodecagon_three, dodecagon_eight, Matrix.cons_val_zero] at h0
  have : 0 < Real.sqrt 3 := by positivity
  linarith

private lemma dodecagon_seven_ne_nine : dodecagon 7 ≠ dodecagon 9 := by
  intro h
  have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  simp only [dodecagon_seven, dodecagon_nine, Matrix.cons_val_zero] at h0
  have : 0 < Real.sqrt 3 := by positivity
  linarith

/-- Exact Cartesian equation `(3 / 2 + √3) * x - (1 + √3 / 2) * y = -2 - √3` for the diagonal
line $A_{11} A_6$. -/
theorem mem_line_A11_A6_iff (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ line[ℝ, dodecagon 11, dodecagon 6] ↔
      (3 / 2 + Real.sqrt 3) * X 0 - (1 + Real.sqrt 3 / 2) * X 1 = -2 - Real.sqrt 3 := by
  have h := mem_line_iff_linear_eq (X := X) dodecagon_eleven_ne_six
    (a := 3 / 2 + Real.sqrt 3) (b := -(1 + Real.sqrt 3 / 2)) (c := -2 - Real.sqrt 3)
    (Or.inl (by positivity))
    (by
      simp only [dodecagon_eleven, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq := sqrt_three_sq
      calc
        (3 / 2 + Real.sqrt 3) * (-Real.sqrt 3 / 2) + -(1 + Real.sqrt 3 / 2) * (1 / 2)
            = -3 / 4 * Real.sqrt 3 - 1 / 2 * Real.sqrt 3 ^ 2 - 1 / 2 - 1 / 4 * Real.sqrt 3 := by
                ring
        _ = -2 - Real.sqrt 3 := by rw [hsq]; ring)
    (by
      simp only [dodecagon_six, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq := sqrt_three_sq
      calc
        (3 / 2 + Real.sqrt 3) * 1 + -(1 + Real.sqrt 3 / 2) * (2 + Real.sqrt 3)
            = 3 / 2 + Real.sqrt 3 - (2 + Real.sqrt 3 + Real.sqrt 3 + 1 / 2 * Real.sqrt 3 ^ 2) := by
                ring
        _ = -2 - Real.sqrt 3 := by rw [hsq]; ring)
  rw [h]
  constructor <;> intro h1 <;> linarith

/-- Exact Cartesian equation `y = 0` for the baseline $A_0 A_1$. -/
theorem mem_line_A0_A1_iff (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ line[ℝ, dodecagon 0, dodecagon 1] ↔ X 1 = 0 := by
  have h := mem_line_iff_linear_eq (X := X) dodecagon_zero_ne_one
    (a := 0) (b := 1) (c := 0) (Or.inr one_ne_zero)
    (by simp) (by simp)
  simpa using h

/-- The point $R = (-2 / \sqrt{3}, 0)$ lies on the diagonal line $A_{11} A_6$. -/
theorem pointR_mem_line_A11_A6 : pointR ∈ line[ℝ, dodecagon 11, dodecagon 6] := by
  rw [mem_line_A11_A6_iff]
  simp only [pointR_zero, pointR_one, mul_zero, sub_zero]
  have hsq := sqrt_three_sq
  have hne := sqrt_three_ne_zero
  field_simp [hne]
  calc
    -(3 + 2 * Real.sqrt 3) = -Real.sqrt 3 ^ 2 - 2 * Real.sqrt 3 := by rw [hsq]; ring
    _ = Real.sqrt 3 * (-2 - Real.sqrt 3) := by ring

/-- The point $R = (-2 / \sqrt{3}, 0)$ lies on the baseline $A_0 A_1$. -/
theorem pointR_mem_line_A0_A1 : pointR ∈ line[ℝ, dodecagon 0, dodecagon 1] := by
  rw [mem_line_A0_A1_iff, pointR_one]

/-- Any point lying on both lines $A_{11} A_6$ and $A_0 A_1$ is equal to $R$. -/
theorem eq_pointR_of_mem_lines {X : EuclideanSpace ℝ (Fin 2)}
    (h1 : X ∈ line[ℝ, dodecagon 11, dodecagon 6])
    (h2 : X ∈ line[ℝ, dodecagon 0, dodecagon 1]) :
    X = pointR := by
  have hX1 : (3 / 2 + Real.sqrt 3) * X 0 + -(1 + Real.sqrt 3 / 2) * X 1 = -2 - Real.sqrt 3 := by
    linarith [(mem_line_A11_A6_iff X).mp h1]
  have hX2 : 0 * X 0 + 1 * X 1 = 0 := by
    simp [(mem_line_A0_A1_iff X).mp h2]
  have hR1 : (3 / 2 + Real.sqrt 3) * pointR 0 + -(1 + Real.sqrt 3 / 2) * pointR 1 =
      -2 - Real.sqrt 3 := by
    linarith [(mem_line_A11_A6_iff pointR).mp pointR_mem_line_A11_A6]
  have hR2 : 0 * pointR 0 + 1 * pointR 1 = 0 := by
    simp [pointR_one]
  have hdet : (3 / 2 + Real.sqrt 3) * 1 - 0 * -(1 + Real.sqrt 3 / 2) ≠ 0 := by
    have : 0 < Real.sqrt 3 := by positivity
    linarith
  exact unique_line_intersection hdet hX1 hX2 hR1 hR2

/-- Euclidean length $|A_1 R| = 1 + 2 / \sqrt{3}$. -/
theorem dist_A1_pointR : dist (dodecagon 1) pointR = 1 + 2 / Real.sqrt 3 := by
  rw [dist_eq_norm, norm_eq_sqrt_sq_add_sq]
  simp only [PiLp.sub_apply, dodecagon_one, pointR_zero, pointR_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [show (1 - -2 / Real.sqrt 3) ^ 2 = (1 + 2 / Real.sqrt 3) ^ 2 by ring,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + 2 / Real.sqrt 3)]

/-- Right angle $\angle R A_1 A_6 = \pi / 2$ ($90^\circ$) at vertex $A_1$. -/
theorem angle_pointR_A1_A6 :
    EuclideanGeometry.angle pointR (dodecagon 1) (dodecagon 6) = Real.pi / 2 := by
  have hcos : Real.cos (EuclideanGeometry.angle pointR (dodecagon 1) (dodecagon 6)) =
      Real.cos (Real.pi / 2) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, Real.cos_pi_div_two,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [vsub_eq_sub, PiLp.sub_apply, dodecagon_one, dodecagon_six,
      pointR_zero, pointR_one, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    simp
  exact Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    hcos

/-- Inscribed angle $\angle A_1 A_6 A_{11} = \pi / 6$ ($30^\circ$) in the circumcircle of the
regular dodecagon. -/
theorem angle_A1_A6_A11 :
    EuclideanGeometry.angle (dodecagon 1) (dodecagon 6) (dodecagon 11) = Real.pi / 6 := by
  have hsq := sqrt_three_sq
  have hpos : 0 < 2 + Real.sqrt 3 := by positivity
  have hn1 : ‖dodecagon 1 -ᵥ dodecagon 6‖ = 2 + Real.sqrt 3 := by
    rw [vsub_eq_sub, norm_eq_sqrt_sq_add_sq]
    simp only [PiLp.sub_apply, dodecagon_one, dodecagon_six,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 - 1) ^ 2 + (0 - (2 + Real.sqrt 3)) ^ 2 = (2 + Real.sqrt 3) ^ 2 by ring,
      Real.sqrt_sq (le_of_lt hpos)]
  have hn2 : ‖dodecagon 11 -ᵥ dodecagon 6‖ = 2 + Real.sqrt 3 := by
    rw [vsub_eq_sub, norm_eq_sqrt_sq_add_sq]
    simp only [PiLp.sub_apply, dodecagon_eleven, dodecagon_six,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4 : (-Real.sqrt 3 / 2 - 1) ^ 2 + (1 / 2 - (2 + Real.sqrt 3)) ^ 2 =
        (2 + Real.sqrt 3) ^ 2 := by
      calc
        (-Real.sqrt 3 / 2 - 1) ^ 2 + (1 / 2 - (2 + Real.sqrt 3)) ^ 2
            = 13 / 4 + 4 * Real.sqrt 3 + 5 / 4 * Real.sqrt 3 ^ 2 := by ring
        _ = 7 + 4 * Real.sqrt 3 := by rw [hsq]; ring
        _ = 4 + 4 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by rw [hsq]; ring
        _ = (2 + Real.sqrt 3) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (le_of_lt hpos)]
  have hcos : Real.cos (EuclideanGeometry.angle (dodecagon 1) (dodecagon 6) (dodecagon 11)) =
      Real.cos (Real.pi / 6) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, hn1, hn2,
      Real.cos_pi_div_six, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [vsub_eq_sub, PiLp.sub_apply, dodecagon_one, dodecagon_six, dodecagon_eleven,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    have hcube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc
        Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [hsq]
    have hnum : (-Real.sqrt 3 / 2 - 1) * (1 - 1) +
        (1 / 2 - (2 + Real.sqrt 3)) * (0 - (2 + Real.sqrt 3)) =
        (2 + Real.sqrt 3) * (2 + Real.sqrt 3) * (Real.sqrt 3 / 2) := by
      calc
        (-Real.sqrt 3 / 2 - 1) * (1 - 1) +
            (1 / 2 - (2 + Real.sqrt 3)) * (0 - (2 + Real.sqrt 3))
            = 3 + 7 / 2 * Real.sqrt 3 + Real.sqrt 3 ^ 2 := by ring
        _ = 6 + 7 / 2 * Real.sqrt 3 := by rw [hsq]; ring
        _ = 2 * Real.sqrt 3 + 2 * Real.sqrt 3 ^ 2 + 1 / 2 * Real.sqrt 3 ^ 3 := by
            rw [hsq, hcube]; ring
        _ = (2 + Real.sqrt 3) * (2 + Real.sqrt 3) * (Real.sqrt 3 / 2) := by ring
    rw [hnum]
    field_simp [ne_of_gt hpos]
  exact Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    hcos

/-- Half-equilateral triangle relation $|A_1 R| = |A_1 A_6| \tan(\pi / 6)$ in
$\triangle R A_1 A_6$. -/
theorem dist_A1_pointR_eq_mul_tan :
    dist (dodecagon 1) pointR = dist (dodecagon 1) (dodecagon 6) * Real.tan (Real.pi / 6) := by
  have hd : dist (dodecagon 1) (dodecagon 6) = 2 + Real.sqrt 3 := by
    rw [dist_eq_norm, norm_eq_sqrt_sq_add_sq]
    simp only [PiLp.sub_apply, dodecagon_one, dodecagon_six,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 - 1) ^ 2 + (0 - (2 + Real.sqrt 3)) ^ 2 = (2 + Real.sqrt 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [dist_A1_pointR, hd, Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hne := sqrt_three_ne_zero
  field_simp [hne]
  ring

/-- Orthogonality $A_3 A_8 \perp A_6 A_{11}$ of the two main construction diagonals. -/
theorem inner_A8_sub_A3_A6_sub_A11 :
    inner ℝ (dodecagon 8 - dodecagon 3) (dodecagon 6 - dodecagon 11) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, dodecagon_three, dodecagon_eight, dodecagon_six, dodecagon_eleven,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  ring

/-- Exact Cartesian equation `(1 + √3 / 2) * x + (3 / 2 + √3) * y = (9 + 5 * √3) / 2` for the
diagonal line $A_3 A_8$. -/
theorem mem_line_A3_A8_iff (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ line[ℝ, dodecagon 3, dodecagon 8] ↔
      (1 + Real.sqrt 3 / 2) * X 0 + (3 / 2 + Real.sqrt 3) * X 1 = (9 + 5 * Real.sqrt 3) / 2 := by
  exact mem_line_iff_linear_eq dodecagon_three_ne_eight
    (a := 1 + Real.sqrt 3 / 2) (b := 3 / 2 + Real.sqrt 3) (c := (9 + 5 * Real.sqrt 3) / 2)
    (Or.inl (by positivity))
    (by
      simp only [dodecagon_three, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq := sqrt_three_sq
      calc
        (1 + Real.sqrt 3 / 2) * (3 / 2 + Real.sqrt 3 / 2) +
            (3 / 2 + Real.sqrt 3) * (1 / 2 + Real.sqrt 3 / 2)
            = 9 / 4 + 5 / 2 * Real.sqrt 3 + 3 / 4 * Real.sqrt 3 ^ 2 := by ring
        _ = (9 + 5 * Real.sqrt 3) / 2 := by rw [hsq]; ring)
    (by
      simp only [dodecagon_eight, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq := sqrt_three_sq
      calc
        (1 + Real.sqrt 3 / 2) * (-Real.sqrt 3 / 2) +
            (3 / 2 + Real.sqrt 3) * (3 / 2 + Real.sqrt 3)
            = 9 / 4 + 5 / 2 * Real.sqrt 3 + 3 / 4 * Real.sqrt 3 ^ 2 := by ring
        _ = (9 + 5 * Real.sqrt 3) / 2 := by rw [hsq]; ring)

/-- Exact Cartesian equation `y = x + 2 + √3` for the diagonal line $A_7 A_9$. -/
theorem mem_line_A7_A9_iff (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ line[ℝ, dodecagon 7, dodecagon 9] ↔ X 1 = X 0 + 2 + Real.sqrt 3 := by
  have h := mem_line_iff_linear_eq (X := X) dodecagon_seven_ne_nine
    (a := -1) (b := 1) (c := 2 + Real.sqrt 3) (Or.inr one_ne_zero)
    (by simp)
    (by
      simp only [dodecagon_nine, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring)
  constructor
  · intro hX
    linarith [h.mp hX]
  · intro hX
    apply h.mpr
    linarith

/-- The point $S = ((\sqrt{3} - 3) / 2, (3\sqrt{3} + 1) / 2)$ lies on line $A_3 A_8$. -/
theorem pointS_mem_line_A3_A8 : pointS ∈ line[ℝ, dodecagon 3, dodecagon 8] := by
  rw [mem_line_A3_A8_iff]
  simp only [pointS_zero, pointS_one]
  have hsq := sqrt_three_sq
  calc
    (1 + Real.sqrt 3 / 2) * ((Real.sqrt 3 - 3) / 2) +
        (3 / 2 + Real.sqrt 3) * ((3 * Real.sqrt 3 + 1) / 2)
        = -3 / 4 + 5 / 2 * Real.sqrt 3 + 7 / 4 * Real.sqrt 3 ^ 2 := by ring
    _ = (9 + 5 * Real.sqrt 3) / 2 := by rw [hsq]; ring

/-- The point $S = ((\sqrt{3} - 3) / 2, (3\sqrt{3} + 1) / 2)$ lies on line $A_7 A_9$. -/
theorem pointS_mem_line_A7_A9 : pointS ∈ line[ℝ, dodecagon 7, dodecagon 9] := by
  rw [mem_line_A7_A9_iff]
  simp only [pointS_zero, pointS_one]
  ring

/-- Any point lying on both lines $A_3 A_8$ and $A_7 A_9$ is equal to $S$. -/
theorem eq_pointS_of_mem_lines {X : EuclideanSpace ℝ (Fin 2)}
    (h1 : X ∈ line[ℝ, dodecagon 3, dodecagon 8])
    (h2 : X ∈ line[ℝ, dodecagon 7, dodecagon 9]) :
    X = pointS := by
  have hX1 := (mem_line_A3_A8_iff X).mp h1
  have hX2 : (-1) * X 0 + 1 * X 1 = 2 + Real.sqrt 3 := by
    linarith [(mem_line_A7_A9_iff X).mp h2]
  have hS1 := (mem_line_A3_A8_iff pointS).mp pointS_mem_line_A3_A8
  have hS2 : (-1) * pointS 0 + 1 * pointS 1 = 2 + Real.sqrt 3 := by
    linarith [(mem_line_A7_A9_iff pointS).mp pointS_mem_line_A7_A9]
  have hdet : (1 + Real.sqrt 3 / 2) * 1 - (-1) * (3 / 2 + Real.sqrt 3) ≠ 0 := by
    have : 0 < Real.sqrt 3 := by positivity
    linarith
  exact unique_line_intersection hdet hX1 hX2 hS1 hS2

/-- Main exact length theorem: $|RS| = \sqrt{40/3 - 2\sqrt{3}}$. -/
theorem dist_pointR_pointS :
    dist pointR pointS = Real.sqrt (40 / 3 - 2 * Real.sqrt 3) := by
  rw [dist_eq_norm, norm_eq_sqrt_sq_add_sq]
  congr 1
  simp only [PiLp.sub_apply, pointR_zero, pointR_one, pointS_zero, pointS_one]
  have hsq := sqrt_three_sq
  have hne := sqrt_three_ne_zero
  have h0 : (-2 / Real.sqrt 3 - (Real.sqrt 3 - 3) / 2) ^ 2 = (38 - 21 * Real.sqrt 3) / 6 := by
    have hlin : -2 / Real.sqrt 3 - (Real.sqrt 3 - 3) / 2 =
        (-4 - Real.sqrt 3 ^ 2 + 3 * Real.sqrt 3) / (2 * Real.sqrt 3) := by
      field_simp [hne]
      ring
    rw [hlin, hsq, div_pow, mul_pow, hsq]
    have hnum : (-4 - 3 + 3 * Real.sqrt 3) ^ 2 = 49 - 42 * Real.sqrt 3 + 9 * Real.sqrt 3 ^ 2 := by
      ring
    rw [hnum, hsq]
    ring
  have h1 : (0 - (3 * Real.sqrt 3 + 1) / 2) ^ 2 = (14 + 3 * Real.sqrt 3) / 2 := by
    calc
      (0 - (3 * Real.sqrt 3 + 1) / 2) ^ 2
          = (9 * Real.sqrt 3 ^ 2 + 6 * Real.sqrt 3 + 1) / 4 := by ring
      _ = (14 + 3 * Real.sqrt 3) / 2 := by rw [hsq]; ring
  rw [h0, h1]
  ring

private lemma sqrt_three_bounds : 1.73205 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.73206 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73205)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.73206)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Lower bound `3.1415 < |RS|` showing four-digit agreement with `\pi`. -/
theorem dist_pointR_pointS_gt : 3.1415 < dist pointR pointS := by
  rw [dist_pointR_pointS, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.1415)]
  apply Real.sqrt_lt_sqrt (by norm_num)
  linarith [sqrt_three_bounds.2]

/-- Upper bound `|RS| < 3.14154` (hence `|RS| < 3.1416`). -/
theorem dist_pointR_pointS_lt : dist pointR pointS < 3.14154 := by
  have hpos : 0 ≤ 40 / 3 - 2 * Real.sqrt 3 := by linarith [sqrt_three_bounds.2]
  rw [dist_pointR_pointS, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.14154)]
  exact Real.sqrt_lt_sqrt hpos (by linarith [sqrt_three_bounds.1])

/-- Four-digit approximation error bound `| |RS| - \pi | < 10^{-4}`. -/
theorem abs_dist_pointR_pointS_sub_pi_lt : |dist pointR pointS - Real.pi| < 1e-4 := by
  have h1 := dist_pointR_pointS_gt
  have h2 := dist_pointR_pointS_lt
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  rw [abs_lt]
  constructor <;> linarith

/-- The constructed segment length `|RS|` is strictly less than `\pi`, confirming that the
construction is an approximation rather than an exact ruler-and-compass quadrature of `\pi`. -/
theorem dist_pointR_pointS_ne_pi : dist pointR pointS ≠ Real.pi := by
  have h1 := dist_pointR_pointS_lt
  have h2 := Real.pi_gt_d6
  linarith

private noncomputable def planeSim (c : EuclideanSpace ℝ (Fin 2)) (s φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let dx := x 0 - dodecagonCenter 0
  let dy := x 1 - dodecagonCenter 1
  !₂[c 0 + s * (Real.cos φ * dx - Real.sin φ * dy),
     c 1 + s * (Real.sin φ * dx + Real.cos φ * dy)]

private noncomputable def planeSimInv (c : EuclideanSpace ℝ (Fin 2)) (s φ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let ux := (y 0 - c 0) / s
  let uy := (y 1 - c 1) / s
  !₂[dodecagonCenter 0 + (Real.cos φ * ux + Real.sin φ * uy),
     dodecagonCenter 1 + (-Real.sin φ * ux + Real.cos φ * uy)]

private lemma planeSim_left_inv {c : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : s ≠ 0) (φ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planeSimInv c s φ (planeSim c s φ x) = x := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  ext i
  fin_cases i
  · simp only [planeSimInv, planeSim, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (c 0 + s * (Real.cos φ * (x 0 - dodecagonCenter 0) -
        Real.sin φ * (x 1 - dodecagonCenter 1)) - c 0) / s =
        Real.cos φ * (x 0 - dodecagonCenter 0) - Real.sin φ * (x 1 - dodecagonCenter 1) := by
      field_simp [hs]
      ring
    have h1 : (c 1 + s * (Real.sin φ * (x 0 - dodecagonCenter 0) +
        Real.cos φ * (x 1 - dodecagonCenter 1)) - c 1) / s =
        Real.sin φ * (x 0 - dodecagonCenter 0) + Real.cos φ * (x 1 - dodecagonCenter 1) := by
      field_simp [hs]
      ring
    rw [h0, h1]
    calc
      dodecagonCenter 0 + (Real.cos φ * (Real.cos φ * (x 0 - dodecagonCenter 0) -
          Real.sin φ * (x 1 - dodecagonCenter 1)) +
          Real.sin φ * (Real.sin φ * (x 0 - dodecagonCenter 0) +
          Real.cos φ * (x 1 - dodecagonCenter 1)))
          = dodecagonCenter 0 + (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (x 0 - dodecagonCenter 0) := by
              ring
      _ = x 0 := by rw [hcs]; ring
  · simp only [planeSimInv, planeSim, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (c 0 + s * (Real.cos φ * (x 0 - dodecagonCenter 0) -
        Real.sin φ * (x 1 - dodecagonCenter 1)) - c 0) / s =
        Real.cos φ * (x 0 - dodecagonCenter 0) - Real.sin φ * (x 1 - dodecagonCenter 1) := by
      field_simp [hs]
      ring
    have h1 : (c 1 + s * (Real.sin φ * (x 0 - dodecagonCenter 0) +
        Real.cos φ * (x 1 - dodecagonCenter 1)) - c 1) / s =
        Real.sin φ * (x 0 - dodecagonCenter 0) + Real.cos φ * (x 1 - dodecagonCenter 1) := by
      field_simp [hs]
      ring
    rw [h0, h1]
    calc
      dodecagonCenter 1 + (-Real.sin φ * (Real.cos φ * (x 0 - dodecagonCenter 0) -
          Real.sin φ * (x 1 - dodecagonCenter 1)) +
          Real.cos φ * (Real.sin φ * (x 0 - dodecagonCenter 0) +
          Real.cos φ * (x 1 - dodecagonCenter 1)))
          = dodecagonCenter 1 + (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (x 1 - dodecagonCenter 1) := by
              ring
      _ = x 1 := by rw [hcs]; ring

private lemma planeSim_right_inv {c : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : s ≠ 0) (φ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : planeSim c s φ (planeSimInv c s φ y) = y := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  ext i
  fin_cases i
  · simp only [planeSim, planeSimInv, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_left]
    calc
      c 0 + s * (Real.cos φ * (Real.cos φ * ((y 0 - c 0) / s) + Real.sin φ * ((y 1 - c 1) / s)) -
          Real.sin φ * (-Real.sin φ * ((y 0 - c 0) / s) + Real.cos φ * ((y 1 - c 1) / s)))
          = c 0 + (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (s * ((y 0 - c 0) / s)) := by ring
      _ = y 0 := by rw [hcs, mul_div_cancel₀ _ hs]; ring
  · simp only [planeSim, planeSimInv, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_left]
    calc
      c 1 + s * (Real.sin φ * (Real.cos φ * ((y 0 - c 0) / s) + Real.sin φ * ((y 1 - c 1) / s)) +
          Real.cos φ * (-Real.sin φ * ((y 0 - c 0) / s) + Real.cos φ * ((y 1 - c 1) / s)))
          = c 1 + (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (s * ((y 1 - c 1) / s)) := by ring
      _ = y 1 := by rw [hcs, mul_div_cancel₀ _ hs]; ring

private lemma mem_line_planeSim_iff {c : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : s ≠ 0) (φ : ℝ)
    (P Q Y : EuclideanSpace ℝ (Fin 2)) :
    Y ∈ line[ℝ, planeSim c s φ P, planeSim c s φ Q] ↔
      planeSimInv c s φ Y ∈ line[ℝ, P, Q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
  have haff : ∀ t : ℝ,
      planeSim c s φ (AffineMap.lineMap P Q t) =
        AffineMap.lineMap (planeSim c s φ P) (planeSim c s φ Q) t := by
    intro t
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · simp only [planeSim, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      ring
    · simp only [planeSim, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    rw [← haff t, planeSim_left_inv hs]
  · rintro ⟨t, hY⟩
    refine ⟨t, ?_⟩
    rw [← haff t, hY, planeSim_right_inv hs]

private lemma dist_planeSim (c : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s) (φ : ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (planeSim c s φ x) (planeSim c s φ y) = s * dist x y := by
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsq : dist (planeSim c s φ x) (planeSim c s φ y) ^ 2 = (s * dist x y) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, norm_eq_sqrt_sq_add_sq, norm_eq_sqrt_sq_add_sq,
      mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [planeSim, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (c 0 + s * (Real.cos φ * (x 0 - dodecagonCenter 0) -
          Real.sin φ * (x 1 - dodecagonCenter 1)) -
          (c 0 + s * (Real.cos φ * (y 0 - dodecagonCenter 0) -
          Real.sin φ * (y 1 - dodecagonCenter 1)))) ^ 2 +
        (c 1 + s * (Real.sin φ * (x 0 - dodecagonCenter 0) +
          Real.cos φ * (x 1 - dodecagonCenter 1)) -
          (c 1 + s * (Real.sin φ * (y 0 - dodecagonCenter 0) +
          Real.cos φ * (y 1 - dodecagonCenter 1)))) ^ 2
          = s ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) *
              ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
      _ = s ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by rw [hcs]; ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hs dist_nonneg)).mp hsq

private lemma planeSim_dodecagon {c : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (k : Fin 12) :
    planeSim c (r / dodecagonRadius) (θ₀ + 7 * Real.pi / 12) (dodecagon k) =
      Polygon.regular 12 c r θ₀ k := by
  have hr : dodecagonRadius ≠ 0 := ne_of_gt dodecagonRadius_pos
  have hd : dodecagon k =
      Polygon.regular 12 dodecagonCenter dodecagonRadius (-7 * Real.pi / 12) k := by
    rw [← dodecagon_eq_regular]
  have hang : (θ₀ + 7 * Real.pi / 12) + (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12) =
      θ₀ + 2 * Real.pi * (k : ℕ) / 12 := by ring
  have hcos := Real.cos_add (θ₀ + 7 * Real.pi / 12) (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)
  have hsin := Real.sin_add (θ₀ + 7 * Real.pi / 12) (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)
  rw [hang] at hcos hsin
  ext i
  rw [hd]
  fin_cases i
  · simp only [planeSim, Polygon.regular_apply, Matrix.cons_val_zero,
      ↓reduceIte, Fin.zero_eta, Fin.isValue, add_sub_cancel_left]
    calc
      c 0 + r / dodecagonRadius * (Real.cos (θ₀ + 7 * Real.pi / 12) *
          (dodecagonRadius * Real.cos (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)) -
          Real.sin (θ₀ + 7 * Real.pi / 12) *
          (dodecagonRadius * Real.sin (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)))
          = c 0 + (r / dodecagonRadius * dodecagonRadius) *
              (Real.cos (θ₀ + 7 * Real.pi / 12) *
                Real.cos (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12) -
              Real.sin (θ₀ + 7 * Real.pi / 12) *
                Real.sin (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)) := by ring
      _ = c 0 + r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / 12) := by
              rw [div_mul_cancel₀ _ hr, ← hcos]
  · simp only [planeSim, Polygon.regular_apply, Matrix.cons_val_one,
      Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, add_sub_cancel_left]
    calc
      c 1 + r / dodecagonRadius * (Real.sin (θ₀ + 7 * Real.pi / 12) *
          (dodecagonRadius * Real.cos (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)) +
          Real.cos (θ₀ + 7 * Real.pi / 12) *
          (dodecagonRadius * Real.sin (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)))
          = c 1 + (r / dodecagonRadius * dodecagonRadius) *
              (Real.sin (θ₀ + 7 * Real.pi / 12) *
                Real.cos (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12) +
              Real.cos (θ₀ + 7 * Real.pi / 12) *
                Real.sin (-7 * Real.pi / 12 + 2 * Real.pi * (k : ℕ) / 12)) := by ring
      _ = c 1 + r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / 12) := by
              rw [div_mul_cancel₀ _ hr, ← hsin]

/-- Coordinate-free main theorem: for any non-degenerate positively oriented regular dodecagon
$A_0 A_1 \dots A_{11}$ in `EuclideanSpace ℝ (Fin 2)`, the line $A_{11} A_6$ meets the line
$A_0 A_1$ at a unique point $R$, the line $A_3 A_8$ meets the line $A_7 A_9$ at a unique point
$S$, and $|RS| = \sqrt{40/3 - 2\sqrt{3}} \cdot |A_0 A_1|$. -/
theorem exists_unique_intersections_and_dist_eq
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 12)
    (hpoly : poly.IsPosRegular EuclideanGeometry.stdPlaneOrientation)
    (hne : poly 0 ≠ poly 1) :
    ∃! R : EuclideanSpace ℝ (Fin 2),
      R ∈ line[ℝ, poly 11, poly 6] ∧ R ∈ line[ℝ, poly 0, poly 1] ∧
      ∃! S : EuclideanSpace ℝ (Fin 2),
        S ∈ line[ℝ, poly 3, poly 8] ∧ S ∈ line[ℝ, poly 7, poly 9] ∧
        dist R S = Real.sqrt (40 / 3 - 2 * Real.sqrt 3) * dist (poly 0) (poly 1) := by
  rcases Polygon.isPosRegular_iff_exists_regular.mp hpoly with ⟨c, r, θ₀, hr0, rfl⟩
  have hrpos : 0 < r := by
    refine lt_of_le_of_ne hr0 (fun h0 ↦ hne ?_)
    subst h0
    ext i
    simp [Polygon.regular_apply]
  set s := r / dodecagonRadius
  set φ := θ₀ + 7 * Real.pi / 12
  have hspos : 0 < s := div_pos hrpos dodecagonRadius_pos
  have hsne : s ≠ 0 := ne_of_gt hspos
  have hv : ∀ k : Fin 12, planeSim c s φ (dodecagon k) = Polygon.regular 12 c r θ₀ k :=
    planeSim_dodecagon
  refine ⟨planeSim c s φ pointR, ?_, ?_⟩
  · refine ⟨?_, ?_, planeSim c s φ pointS, ?_, ?_⟩
    · rw [← hv 11, ← hv 6, mem_line_planeSim_iff hsne, planeSim_left_inv hsne]
      exact pointR_mem_line_A11_A6
    · rw [← hv 0, ← hv 1, mem_line_planeSim_iff hsne, planeSim_left_inv hsne]
      exact pointR_mem_line_A0_A1
    · refine ⟨?_, ?_, ?_⟩
      · rw [← hv 3, ← hv 8, mem_line_planeSim_iff hsne, planeSim_left_inv hsne]
        exact pointS_mem_line_A3_A8
      · rw [← hv 7, ← hv 9, mem_line_planeSim_iff hsne, planeSim_left_inv hsne]
        exact pointS_mem_line_A7_A9
      · rw [← hv 0, ← hv 1, dist_planeSim c (le_of_lt hspos) φ pointR pointS,
          dist_planeSim c (le_of_lt hspos) φ (dodecagon 0) (dodecagon 1),
          dist_pointR_pointS]
        have hd01 : dist (dodecagon 0) (dodecagon 1) = 1 := by
          simpa [Polygon.edgeLength_def] using dodecagon_edgeLength 0
        rw [hd01]
        ring
    · rintro S' ⟨hS1, hS2, _⟩
      rw [← hv 3, ← hv 8, mem_line_planeSim_iff hsne] at hS1
      rw [← hv 7, ← hv 9, mem_line_planeSim_iff hsne] at hS2
      have hinv := eq_pointS_of_mem_lines hS1 hS2
      rw [← planeSim_right_inv hsne φ S', hinv]
  · rintro R' ⟨hR1, hR2, _⟩
    rw [← hv 11, ← hv 6, mem_line_planeSim_iff hsne] at hR1
    rw [← hv 0, ← hv 1, mem_line_planeSim_iff hsne] at hR2
    have hinv := eq_pointR_of_mem_lines hR1 hR2
    rw [← planeSim_right_inv hsne φ R', hinv]

end Papers.arxiv_1806_02218
