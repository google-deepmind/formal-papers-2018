module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1810_00382.SquareNoFE

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Montoro, "The Hlawka Zeta Function
   as a Respectable Object", arXiv:1810.00382v1 (2018-09-30), https://arxiv.org/abs/1810.00382v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# An Odd Shape Isospectral to the Square Outside Its $GL(2, \mathbb{R})$-Orbit

This module formalizes the second part ("An Odd Shape") of Section 6 of Michael Montoro's
*The Hlawka Zeta Function as a Respectable Object* (`arXiv:1810.00382v1`). We construct the 7-edge
star-shaped polygon $O$ bounded by segments $L_1, \dots, L_7$ (using the corrected segment $L_6$
interval $1 \le x \le 2$; see `README.md`), prove that its radial profile is continuous and
positive, show that $O$ has the exact same ray-parameter sequence $t_k = k + 1$ and lattice-point
multiplicities $a_k = 8(k + 1)$ as the centered square $Q = [-1, 1]^2$, deduce $Z(O, s) = Z(Q, s)$,
and prove that $O$ does not lie in the $GL(2, \mathbb{R})$-orbit of $Q$.

## Main declarations

- `Papers.arxiv_1810_00382.oddGauge`: positively homogeneous piecewise-linear gauge function of
  the 7-edge polygon $O$, continuous on $\mathbb{R}^2$, positive away from the origin, and
  integer-valued on $\mathbb{Z}^2$.
- `Papers.arxiv_1810_00382.oddShapeRadius`: continuous positive radial profile
  `θ ↦ (oddGauge (cos θ) (sin θ))⁻¹` of $O$.
- `Papers.arxiv_1810_00382.starDomain_oddShapeRadius`,
  `Papers.arxiv_1810_00382.oddShapeSegment`,
  `Papers.arxiv_1810_00382.frontier_starDomain_oddShapeRadius`: identification of
  `starDomain oddShapeRadius` with `{v | oddGauge (v 0) (v 1) ≤ 1}` and of its frontier with the
  union of the 7 explicit boundary segments $L_1, \dots, L_7$.
- `Papers.arxiv_1810_00382.rayParam_oddShapeRadius`,
  `Papers.arxiv_1810_00382.tSeq_oddShapeRadius`,
  `Papers.arxiv_1810_00382.aSeq_oddShapeRadius`,
  `Papers.arxiv_1810_00382.hlawkaZeta_oddShapeRadius_eq_square`,
  `Papers.arxiv_1810_00382.hlawkaZeta_oddShapeRadius`: Proposition 40 ($t_k = k + 1$,
  $a_k = 8(k + 1)$, and $Z(O, s) = Z(Q, s) = 8\zeta(2s - 1)$).
- `Papers.arxiv_1810_00382.oddShape_not_gl2_orbit_square`,
  `Papers.arxiv_1810_00382.oddShape_not_gl2_orbit_radius`: non-equivalence of $O$ and $Q$ under
  the linear action of $GL(2, \mathbb{R})$.
- `Papers.arxiv_1810_00382.oddShape_L6_literal_empty`: verification that the literal printed
  domain $1 \le x \le 0$ for segment $L_6$ defines the empty set.

## Source correspondence

- `HlawkaZetaFunction.tex`, Section 6 (lines 861, 936–956):
  - Boundary segments $L_1, \dots, L_7$ and star-shapedness of $O$ (lines 938–946): `oddGauge`,
    `oddShapeRadius`, `starDomain_oddShapeRadius`, `oddShapeSegment`,
    `frontier_starDomain_oddShapeRadius`.
  - Proposition 40 (lines 947–953): `rayParam_oddShapeRadius`, `tSeq_oddShapeRadius`,
    `aSeq_oddShapeRadius`, `hlawkaZeta_oddShapeRadius_eq_square`, `hlawkaZeta_oddShapeRadius`.
  - Counterexample to $GL(2, \mathbb{R})$-orbit determination by $Z_r(s)$ (lines 861, 955):
    `oddShape_not_gl2_orbit_square`, `oddShape_not_gl2_orbit_radius`.

See `README.md` (`## Formalization Notes`) for the segment $L_6$ domain note at line 944
(`oddShape_L6_literal_empty`).
-/

public section

open Complex Filter Topology
open scoped Pointwise Real

namespace Papers.arxiv_1810_00382

/-! ### 1. Piecewise-Linear Gauge and Boundary Segments of the Odd Shape $O$ -/

section OddGaugeAndPolygon

/-- Literal domain check for the printed inequality `1 ≤ x ≤ 0` in segment `L_6` (line 944). -/
theorem oddShape_L6_literal_empty :
    {p : ℝ × ℝ | 1 ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = p.1 - 1} = ∅ := by
  ext ⟨x, y⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx0, _⟩
  linarith

/-- Piecewise-linear positively homogeneous gauge of the 7-edge star polygon `O`, taking
explicit linear forms on the 7 radial sectors corresponding to `L_1, ..., L_7`:
`-y` on `L_1`, `-x` on `L_2`, `2y + x` on `L_3` (`-y ≤ x ≤ 0`), `2y - x` on `L_4` (`0 ≤ x ≤ y`),
`y` on `L_5` (`y ≤ x ≤ 2y`), `x - y` on `L_6` (`0 ≤ 2y ≤ x`), and `x` on `L_7` (`-x ≤ y ≤ 0`). -/
noncomputable def oddGauge (x y : ℝ) : ℝ :=
  if y ≤ 0 then
    max |x| (-y)
  else if x ≤ 0 then
    max (-x) (2 * y + x)
  else
    max (2 * y - x) (max y (x - y))

/-- Unapplied defining equation of `oddGauge`. -/
theorem oddGauge_def :
    oddGauge = fun x y : ℝ ↦
      if y ≤ 0 then
        max |x| (-y)
      else if x ≤ 0 then
        max (-x) (2 * y + x)
      else
        max (2 * y - x) (max y (x - y)) := by
  rfl

/-- Pointwise defining equation of `oddGauge`. -/
@[simp]
theorem oddGauge_apply (x y : ℝ) :
    oddGauge x y =
      if y ≤ 0 then
        max |x| (-y)
      else if x ≤ 0 then
        max (-x) (2 * y + x)
      else
        max (2 * y - x) (max y (x - y)) := by
  rfl

/-- `oddGauge` vanishes at the origin. -/
theorem oddGauge_zero : oddGauge 0 0 = 0 := by
  simp [oddGauge_apply]

/-- `oddGauge` is continuous on `ℝ × ℝ`. -/
theorem continuous_oddGauge : Continuous fun p : ℝ × ℝ ↦ oddGauge p.1 p.2 := by
  have hx : Continuous fun p : ℝ × ℝ ↦ p.1 := continuous_fst
  have hy : Continuous fun p : ℝ × ℝ ↦ p.2 := continuous_snd
  have hy_pos : Continuous fun p : ℝ × ℝ ↦ max p.2 0 := hy.max continuous_const
  have hlow : Continuous fun p : ℝ × ℝ ↦ max |p.1| (-p.2) := hx.abs.max hy.neg
  have hupL : Continuous fun p : ℝ × ℝ ↦ max (-p.1) (2 * max p.2 0 + p.1) :=
    hx.neg.max ((continuous_const.mul hy_pos).add hx)
  have hupR : Continuous fun p : ℝ × ℝ ↦
      max (2 * max p.2 0 - p.1) (max (max p.2 0) (p.1 - max p.2 0)) :=
    ((continuous_const.mul hy_pos).sub hx).max (hy_pos.max (hx.sub hy_pos))
  have hup : Continuous fun p : ℝ × ℝ ↦
      if p.1 ≤ 0 then max (-p.1) (2 * max p.2 0 + p.1)
      else max (2 * max p.2 0 - p.1) (max (max p.2 0) (p.1 - max p.2 0)) := by
    refine Continuous.if_le hupL hupR hx continuous_const fun p hp ↦ ?_
    rw [hp]
    let m : ℝ := max p.2 0
    have hnn : 0 ≤ m := le_max_right _ _
    have h1 : max m (0 - m) = m := max_eq_left (by linarith)
    have h2 : max (2 * m - 0) m = 2 * m - 0 := max_eq_left (by linarith)
    have h3 : max (-(0 : ℝ)) (2 * m + 0) = 2 * m + 0 := max_eq_right (by linarith)
    change max (-(0 : ℝ)) (2 * m + 0) = max (2 * m - 0) (max m (0 - m))
    rw [h1, h2, h3]
    ring
  have heq : (fun p : ℝ × ℝ ↦ oddGauge p.1 p.2) = fun p : ℝ × ℝ ↦
      if p.2 ≤ 0 then max |p.1| (-p.2)
      else if p.1 ≤ 0 then max (-p.1) (2 * max p.2 0 + p.1)
      else max (2 * max p.2 0 - p.1) (max (max p.2 0) (p.1 - max p.2 0)) := by
    ext ⟨x, y⟩
    rw [oddGauge_apply]
    by_cases hy0 : y ≤ 0
    · simp [hy0]
    · have hy_nn : 0 ≤ y := le_of_not_ge hy0
      simp [hy0, max_eq_left hy_nn]
  rw [heq]
  refine Continuous.if_le hlow hup hy continuous_const fun p hp ↦ ?_
  rw [hp, max_self]
  split_ifs with hx0
  · rw [abs_of_nonpos hx0, max_eq_left (by linarith), max_eq_left (by linarith)]
  · push Not at hx0
    rw [abs_of_pos hx0, max_eq_left (by linarith)]
    have h1 : max (0 : ℝ) (p.1 - 0) = p.1 := by rw [sub_zero]; exact max_eq_right hx0.le
    rw [h1, max_eq_right (by linarith)]

/-- `oddGauge` is positively homogeneous of degree `1`. -/
theorem oddGauge_smul {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    oddGauge (t * x) (t * y) = t * oddGauge x y := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [oddGauge_apply]
  · rw [oddGauge_apply, oddGauge_apply]
    have hiffy : t * y ≤ 0 ↔ y ≤ 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ht_pos.le h⟩
    have hiffx : t * x ≤ 0 ↔ x ≤ 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ht_pos.le h⟩
    have habs : |t * x| = t * |x| := by rw [abs_mul, abs_of_pos ht_pos]
    by_cases hy0 : y ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiffy.mpr hy0) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, habs, mul_max_of_nonneg _ _ ht_pos.le]
      ring_nf
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiffy.mp h) hy0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
      by_cases hx0 : x ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiffx.mpr hx0) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hx0 h, mul_max_of_nonneg _ _ ht_pos.le]
        ring_nf
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiffx.mp h) hx0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hx0,
          mul_max_of_nonneg _ _ ht_pos.le, mul_max_of_nonneg _ _ ht_pos.le]
        ring_nf

/-- Explicit lower bound `max |x| |y| / 2 ≤ oddGauge x y`, proving strict positivity off
`(0, 0)`. -/
theorem half_max_abs_le_oddGauge (x y : ℝ) :
    max |x| |y| / 2 ≤ oddGauge x y := by
  rw [oddGauge_apply]
  split_ifs with hy0 hx0
  · have habsy : |y| = -y := abs_of_nonpos hy0
    rw [habsy]
    have hnn : 0 ≤ max |x| (-y) := le_max_of_le_left (abs_nonneg x)
    linarith
  · push Not at hy0
    rw [abs_of_pos hy0, abs_of_nonpos hx0, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), max_le_iff]
    have h1 : -x ≤ max (-x) (2 * y + x) := le_max_left _ _
    have h2 : 2 * y + x ≤ max (-x) (2 * y + x) := le_max_right _ _
    exact ⟨by linarith, by linarith⟩
  · push Not at hy0 hx0
    rw [abs_of_pos hy0, abs_of_pos hx0, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), max_le_iff]
    have h1 : y ≤ max (2 * y - x) (max y (x - y)) :=
      le_max_of_le_right (le_max_left _ _)
    have h2 : x - y ≤ max (2 * y - x) (max y (x - y)) :=
      le_max_of_le_right (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩

/-- `oddGauge x y` is nonnegative for all `(x, y) ∈ ℝ²`. -/
theorem oddGauge_nonneg (x y : ℝ) : 0 ≤ oddGauge x y :=
  le_trans (by positivity) (half_max_abs_le_oddGauge x y)

/-- `oddGauge x y` is strictly positive whenever `(x, y) ≠ (0, 0)`. -/
theorem oddGauge_pos {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < oddGauge x y := by
  have hmax : 0 < max |x| |y| := by
    rcases hxy with hx | hy
    · exact lt_of_lt_of_le (abs_pos.mpr hx) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr hy) (le_max_right _ _)
  exact lt_of_lt_of_le (half_pos hmax) (half_max_abs_le_oddGauge x y)

private theorem oddGauge_cos_sin_pos (θ : Real.Angle) :
    0 < oddGauge (Real.Angle.cos θ) (Real.Angle.sin θ) := by
  refine oddGauge_pos ?_
  by_contra h0
  push Not at h0
  have hsq := Real.Angle.cos_sq_add_sin_sq θ
  rw [h0.1, h0.2] at hsq
  norm_num at hsq

/-- Continuous positive radial profile `θ ↦ (oddGauge (cos θ) (sin θ))⁻¹` of the Odd Shape `O`. -/
noncomputable def oddShapeRadius : C(Real.Angle, Set.Ioi (0 : ℝ)) :=
  ⟨fun θ ↦ ⟨(oddGauge (Real.Angle.cos θ) (Real.Angle.sin θ))⁻¹,
      inv_pos.mpr (oddGauge_cos_sin_pos θ)⟩,
    Continuous.subtype_mk
      ((continuous_oddGauge.comp
        (Real.Angle.continuous_cos.prodMk Real.Angle.continuous_sin)).inv₀
        fun θ ↦ (oddGauge_cos_sin_pos θ).ne') _⟩

/-- Unapplied real-valued unfolding of `oddShapeRadius`. -/
theorem oddShapeRadius_def :
    (fun θ : Real.Angle ↦ (oddShapeRadius θ : ℝ)) =
      fun θ ↦ (oddGauge (Real.Angle.cos θ) (Real.Angle.sin θ))⁻¹ := by
  rfl

/-- Real value of `oddShapeRadius` at angle `θ`. -/
@[simp]
theorem oddShapeRadius_apply (θ : Real.Angle) :
    (oddShapeRadius θ : ℝ) = (oddGauge (Real.Angle.cos θ) (Real.Angle.sin θ))⁻¹ := by
  rfl

private theorem norm_div_oddShapeRadius (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ / (oddShapeRadius (polarAngle2 v) : ℝ) = oddGauge (v 0) (v 1) := by
  rw [oddShapeRadius_apply, div_inv_eq_mul, ← oddGauge_smul (norm_nonneg v),
    norm_mul_cos_polarAngle2, norm_mul_sin_polarAngle2]

/-- The star domain of `oddShapeRadius` is the unit sublevel
`{v ∈ ℝ² | oddGauge (v 0) (v 1) ≤ 1}`. -/
@[simp]
theorem starDomain_oddShapeRadius (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ starDomain oddShapeRadius ↔ oddGauge (v 0) (v 1) ≤ 1 := by
  have hrpos : 0 < (oddShapeRadius (polarAngle2 v) : ℝ) := (oddShapeRadius (polarAngle2 v)).2
  rw [mem_starDomain_iff, ← div_le_one hrpos, norm_div_oddShapeRadius]

/-- The 7 boundary line segments `L_1, ..., L_7` (indexed by `Fin 7`, with `L_6` repaired to
`1 ≤ x ≤ 2`) bounding the Odd Shape `O`. -/
def oddShapeSegment : Fin 7 → Set (EuclideanSpace ℝ (Fin 2))
  | ⟨0, _⟩ => {v | -1 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = -1}
  | ⟨1, _⟩ => {v | -1 ≤ v 1 ∧ v 1 ≤ 1 ∧ v 0 = -1}
  | ⟨2, _⟩ => {v | -1 ≤ v 0 ∧ v 0 ≤ 0 ∧ v 1 = 1 / 2 - v 0 / 2}
  | ⟨3, _⟩ => {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = 1 / 2 + v 0 / 2}
  | ⟨4, _⟩ => {v | 1 ≤ v 0 ∧ v 0 ≤ 2 ∧ v 1 = 1}
  | ⟨5, _⟩ => {v | 1 ≤ v 0 ∧ v 0 ≤ 2 ∧ v 1 = v 0 - 1}
  | ⟨6, _⟩ => {v | -1 ≤ v 1 ∧ v 1 ≤ 0 ∧ v 0 = 1}

/-- Unapplied defining equation of `oddShapeSegment`. -/
theorem oddShapeSegment_def :
    oddShapeSegment = fun
      | ⟨0, _⟩ => {v | -1 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = -1}
      | ⟨1, _⟩ => {v | -1 ≤ v 1 ∧ v 1 ≤ 1 ∧ v 0 = -1}
      | ⟨2, _⟩ => {v | -1 ≤ v 0 ∧ v 0 ≤ 0 ∧ v 1 = 1 / 2 - v 0 / 2}
      | ⟨3, _⟩ => {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = 1 / 2 + v 0 / 2}
      | ⟨4, _⟩ => {v | 1 ≤ v 0 ∧ v 0 ≤ 2 ∧ v 1 = 1}
      | ⟨5, _⟩ => {v | 1 ≤ v 0 ∧ v 0 ≤ 2 ∧ v 1 = v 0 - 1}
      | ⟨6, _⟩ => {v | -1 ≤ v 1 ∧ v 1 ≤ 0 ∧ v 0 = 1} := by
  rfl

/-- Membership characterization for each of the 7 boundary segments `oddShapeSegment i`. -/
@[simp]
theorem mem_oddShapeSegment_iff (i : Fin 7) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ oddShapeSegment i ↔
      match i with
      | ⟨0, _⟩ => -1 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = -1
      | ⟨1, _⟩ => -1 ≤ v 1 ∧ v 1 ≤ 1 ∧ v 0 = -1
      | ⟨2, _⟩ => -1 ≤ v 0 ∧ v 0 ≤ 0 ∧ v 1 = 1 / 2 - v 0 / 2
      | ⟨3, _⟩ => 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ v 1 = 1 / 2 + v 0 / 2
      | ⟨4, _⟩ => 1 ≤ v 0 ∧ v 0 ≤ 2 ∧ v 1 = 1
      | ⟨5, _⟩ => 1 ≤ v 0 ∧ v 0 ≤ 2 ∧ v 1 = v 0 - 1
      | ⟨6, _⟩ => -1 ≤ v 1 ∧ v 1 ≤ 0 ∧ v 0 = 1 := by
  fin_cases i <;> rfl

/-- Frontier characterization: `frontier (starDomain oddShapeRadius)` is the exact union of the
7 polygon segments `L_1, ..., L_7`. -/
theorem frontier_starDomain_oddShapeRadius :
    frontier (starDomain oddShapeRadius) = ⋃ i : Fin 7, oddShapeSegment i := by
  ext v
  have hfr : v ∈ frontier (starDomain oddShapeRadius) ↔ oddGauge (v 0) (v 1) = 1 := by
    have hsmul : (1 : ℝ) • starDomain oddShapeRadius = starDomain oddShapeRadius := one_smul _ _
    rw [← hsmul, mem_frontier_smul_starDomain_iff oddShapeRadius zero_lt_one, one_mul,
      ← div_eq_one_iff_eq (oddShapeRadius (polarAngle2 v)).2.ne', norm_div_oddShapeRadius]
  rw [hfr, Set.mem_iUnion]
  constructor
  · intro hg
    rw [oddGauge_apply] at hg
    split_ifs at hg with hy0 hx0
    · rcases le_or_gt (|v 0|) (-v 1) with hmax | hmax
      · rw [max_eq_right hmax] at hg
        have hy1 : v 1 = -1 := by linarith
        have hx_abs : |v 0| ≤ 1 := by linarith
        obtain ⟨hx1, hx2⟩ := abs_le.mp hx_abs
        exact ⟨⟨0, by decide⟩, hx1, hx2, hy1⟩
      · rw [max_eq_left hmax.le] at hg
        have hy_ge : -1 ≤ v 1 := by linarith
        rcases le_or_gt 0 (v 0) with hx_nn | hx_neg
        · rw [abs_of_nonneg hx_nn] at hg
          exact ⟨⟨6, by decide⟩, hy_ge, hy0, hg⟩
        · rw [abs_of_neg hx_neg] at hg
          exact ⟨⟨1, by decide⟩, hy_ge, hy0.trans (by norm_num), by linarith⟩
    · push Not at hy0
      rcases le_or_gt (2 * v 1 + v 0) (-v 0) with hm1 | hm1
      · rw [max_eq_left hm1] at hg
        exact ⟨⟨1, by decide⟩, by linarith, by linarith, by linarith⟩
      · rw [max_eq_right hm1.le] at hg
        exact ⟨⟨2, by decide⟩, by linarith, hx0, by linarith⟩
    · push Not at hy0 hx0
      rcases le_or_gt (max (v 1) (v 0 - v 1)) (2 * v 1 - v 0) with hm2 | hm2
      · rw [max_eq_left hm2] at hg
        have hvy : v 1 ≤ 2 * v 1 - v 0 := (le_max_left _ _).trans hm2
        exact ⟨⟨3, by decide⟩, hx0.le, by linarith, by linarith⟩
      · rw [max_eq_right hm2.le] at hg
        have hm2' : 2 * v 1 - v 0 < 1 := hm2.trans_eq hg
        rcases le_or_gt (v 1) (v 0 - v 1) with hm3 | hm3
        · rw [max_eq_right hm3] at hg
          exact ⟨⟨5, by decide⟩, by linarith, by linarith, by linarith⟩
        · rw [max_eq_left hm3.le] at hg
          exact ⟨⟨4, by decide⟩, by linarith, by linarith, hg⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · rcases hi with ⟨hx1, hx2, hy⟩
      rw [oddGauge_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : v 1 ≤ 0) h]
      have habs : |v 0| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
      rw [hy, neg_neg]
      exact max_eq_right habs
    · rcases hi with ⟨hy1, hy2, hx⟩
      rw [oddGauge_apply]
      by_cases hy0 : v 1 ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy0 h, hx]
        have habs : |(-1 : ℝ)| = 1 := by norm_num
        rw [habs]
        exact max_eq_left (by linarith)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : v 0 ≤ 0) h, hx, neg_neg]
        exact max_eq_left (by linarith)
    · rcases hi with ⟨hx1, hx2, hy⟩
      rw [oddGauge_apply,
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
      have h2y : 2 * v 1 + v 0 = 1 := by linarith
      rw [h2y]
      exact max_eq_right (by linarith)
    · rcases hi with ⟨hx1, hx2, hy⟩
      rw [oddGauge_apply, ite_eq_right_iff.mpr fun h ↦ by linarith]
      by_cases hx0 : v 0 ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
        have hx_eq : v 0 = 0 := by linarith
        have hy_eq : v 1 = 1 / 2 := by linarith
        rw [hx_eq, hy_eq]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
        have h1 : max (v 1) (v 0 - v 1) ≤ 1 := max_le (by linarith) (by linarith)
        have h2 : 2 * v 1 - v 0 = 1 := by linarith
        rw [h2]
        exact max_eq_left h1
    · rcases hi with ⟨hx1, hx2, hy⟩
      rw [oddGauge_apply,
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith,
        hy, max_eq_left (by linarith : v 0 - 1 ≤ 1)]
      exact max_eq_right (by linarith)
    · rcases hi with ⟨hx1, hx2, hy⟩
      rw [oddGauge_apply]
      by_cases hy0 : v 1 ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy0 h]
        have hx_eq : v 0 = 1 := by linarith
        have hy_eq : v 1 = 0 := by linarith
        rw [hx_eq, hy_eq]
        norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy0,
          ite_eq_right_iff.mpr fun h ↦ by linarith]
        have hsub : v 0 - v 1 = 1 := by linarith
        rw [hsub, max_eq_right (by linarith : v 1 ≤ 1)]
        exact max_eq_right (by linarith)
    · rcases hi with ⟨hy1, hy2, hx⟩
      rw [oddGauge_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy2 h, hx]
      have habs : |(1 : ℝ)| = 1 := by norm_num
      rw [habs]
      exact max_eq_left (by linarith)

end OddGaugeAndPolygon

/-! ### 2. Lattice-Point Multiplicities and Proposition 40 -/

section Proposition40

private def oddGaugeInt (m n : ℤ) : ℤ :=
  if n ≤ 0 then
    max |m| (-n)
  else if m ≤ 0 then
    max (-m) (2 * n + m)
  else
    max (2 * n - m) (max n (m - n))

private theorem cast_oddGaugeInt (m n : ℤ) :
    (oddGaugeInt m n : ℝ) = oddGauge (m : ℝ) (n : ℝ) := by
  rw [oddGauge_apply]
  dsimp only [oddGaugeInt]
  by_cases hn : n ≤ 0
  · have hnr : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn
    simp [hn, hnr]
  · have hnr : ¬ ((n : ℝ) ≤ 0) := fun h ↦ hn (Int.cast_nonpos.mp h)
    by_cases hm : m ≤ 0
    · have hmr : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
      simp [hn, hnr, hm, hmr]
    · have hmr : ¬ ((m : ℝ) ≤ 0) := fun h ↦ hm (Int.cast_nonpos.mp h)
      simp [hn, hnr, hm, hmr]

private theorem oddGaugeInt_pos {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < oddGaugeInt p.1 p.2 := by
  have hne : (p.1 : ℝ) ≠ 0 ∨ (p.2 : ℝ) ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hp (Prod.ext (by exact_mod_cast h0.1) (by exact_mod_cast h0.2))
  have h : (0 : ℝ) < (oddGaugeInt p.1 p.2 : ℝ) := by
    rw [cast_oddGaugeInt]
    exact oddGauge_pos hne
  exact_mod_cast h

/-- For every integer lattice point `p ∈ ℤ × ℤ`, `rayParam oddShapeRadius p` equals
`oddGauge p.1 p.2`. -/
@[simp]
theorem rayParam_oddShapeRadius (p : ℤ × ℤ) :
    rayParam oddShapeRadius p = oddGauge (p.1 : ℝ) (p.2 : ℝ) := by
  by_cases hp : p = 0
  · subst hp
    simp [rayParam_zero]
  · rw [rayParam_eq_norm_div oddShapeRadius hp, norm_div_oddShapeRadius,
      latticeVec_apply_zero, latticeVec_apply_one]

/-- **Proposition 40 (`t_k = k`)**: for the Odd Shape `O`, `tSeq oddShapeRadius k = k + 1`
(0-indexed, corresponding to `t_k = k` for `k ≥ 1`). -/
@[simp]
theorem tSeq_oddShapeRadius (k : ℕ) : tSeq oddShapeRadius k = (k + 1 : ℝ) := by
  have hfun : tSeq oddShapeRadius = fun n : ℕ ↦ (n + 1 : ℝ) := by
    refine Real.eq_of_strictMono_range_eq (tSeq_strictMono oddShapeRadius)
      (fun a b hab ↦ by linarith [Nat.cast_lt (α := ℝ).mpr hab]) ?_
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (aSeq_pos oddShapeRadius n)
      obtain ⟨hp0, hray⟩ :=
        (mem_boundaryLatticeFinset_iff_rayParam_eq oddShapeRadius (tSeq_pos oddShapeRadius n)).mp hp
      rw [← hray, rayParam_oddShapeRadius, ← cast_oddGaugeInt]
      have hpos : 1 ≤ oddGaugeInt p.1 p.2 := oddGaugeInt_pos hp0
      refine ⟨(oddGaugeInt p.1 p.2 - 1).toNat, ?_⟩
      have hnat : ((oddGaugeInt p.1 p.2 - 1).toNat : ℤ) + 1 = oddGaugeInt p.1 p.2 := by
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      dsimp only
      exact_mod_cast hnat
    · rintro ⟨n, rfl⟩
      rw [range_tSeq]
      have hp0 : (((n + 1 : ℤ), (0 : ℤ)) : ℤ × ℤ) ≠ 0 := by
        intro h
        have h1 : (n : ℤ) + 1 = 0 := congr_arg Prod.fst h
        omega
      have hmem : rayParam oddShapeRadius ((n + 1 : ℤ), 0) ∈ rayParamRange oddShapeRadius :=
        ⟨⟨((n + 1 : ℤ), 0), hp0⟩, rfl⟩
      have heq : rayParam oddShapeRadius ((n + 1 : ℤ), 0) = (n + 1 : ℝ) := by
        rw [rayParam_oddShapeRadius, oddGauge_apply]
        simp only [Int.cast_zero, le_refl, ↓reduceIte, neg_zero]
        have hpos : (0 : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; positivity
        rw [abs_of_nonneg hpos, max_eq_left hpos]
        push_cast
        rfl
      rwa [heq] at hmem
  exact congr_fun hfun k

private def oddShellBottom (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)).map
    ⟨fun x : ℤ ↦ (x, -(M : ℤ)), fun _ _ h ↦ congr_arg Prod.fst h⟩

private def oddShellRight (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (-1 : ℤ)).map
    ⟨fun y : ℤ ↦ ((M : ℤ), y), fun _ _ h ↦ congr_arg Prod.snd h⟩

private def oddShellSlantR (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) ((M : ℤ) - 1)).map
    ⟨fun y : ℤ ↦ ((M : ℤ) + y, y), fun _ _ h ↦ congr_arg Prod.snd h⟩

private def oddShellTopFlat (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ((M : ℤ) + 1) (2 * (M : ℤ))).map
    ⟨fun x : ℤ ↦ (x, (M : ℤ)), fun _ _ h ↦ congr_arg Prod.fst h⟩

private def oddShellLeft (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)).map
    ⟨fun y : ℤ ↦ (-(M : ℤ), y), fun _ _ h ↦ congr_arg Prod.snd h⟩

private def oddShellRoof (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (((M : ℤ) + 1) / 2) ((2 * (M : ℤ) - 1) / 2)).map
    ⟨fun y : ℤ ↦ ((M : ℤ) - 2 * y, y), fun _ _ h ↦ congr_arg Prod.snd h⟩ ∪
  (Finset.Icc ((M : ℤ) / 2 + 1) (M : ℤ)).map
    ⟨fun y : ℤ ↦ (2 * y - (M : ℤ), y), fun _ _ h ↦ congr_arg Prod.snd h⟩

private theorem mem_boundary_oddShape_iff_int {M : ℕ} (hM : 1 ≤ M) (p : ℤ × ℤ) :
    p ∈ boundaryLatticeFinset oddShapeRadius (M : ℝ) ↔ oddGaugeInt p.1 p.2 = (M : ℤ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [mem_boundaryLatticeFinset_iff_rayParam_eq oddShapeRadius hMpos,
    rayParam_oddShapeRadius, ← cast_oddGaugeInt]
  constructor
  · rintro ⟨_, h⟩
    exact_mod_cast h
  · intro h
    refine ⟨?_, by exact_mod_cast h⟩
    rintro rfl
    have h0 : oddGaugeInt 0 0 = 0 := by simp [oddGaugeInt]
    change oddGaugeInt 0 0 = (M : ℤ) at h
    omega

private theorem oddGaugeInt_eq_iff {M : ℕ} (hM : 1 ≤ M) (x y : ℤ) :
    oddGaugeInt x y = (M : ℤ) ↔
      (-(M : ℤ) ≤ x ∧ x < (M : ℤ) ∧ y = -(M : ℤ)) ∨
      (-(M : ℤ) ≤ y ∧ y ≤ -1 ∧ x = (M : ℤ)) ∨
      (0 ≤ y ∧ y < (M : ℤ) ∧ x = (M : ℤ) + y) ∨
      ((M : ℤ) + 1 ≤ x ∧ x ≤ 2 * (M : ℤ) ∧ y = (M : ℤ)) ∨
      (-(M : ℤ) < y ∧ y ≤ (M : ℤ) ∧ x = -(M : ℤ)) ∨
      ((-(M : ℤ) < x ∧ x ≤ 0 ∧ 2 * y + x = (M : ℤ)) ∨
        (1 ≤ x ∧ x ≤ (M : ℤ) ∧ 2 * y - x = (M : ℤ))) := by
  dsimp only [oddGaugeInt]
  split_ifs with hy0 hx0
  · rcases le_or_gt 0 x with hx_nn | hx_neg
    · rw [abs_of_nonneg hx_nn]
      omega
    · rw [abs_of_neg hx_neg]
      omega
  · push Not at hy0
    rcases le_or_gt (-x) (2 * y + x) with hm | hm
    · rw [max_eq_right hm]
      omega
    · rw [max_eq_left hm.le]
      omega
  · push Not at hy0 hx0
    rcases le_or_gt y (x - y) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_or_gt (2 * y - x) (x - y) with h2 | h2
      · rw [max_eq_right h2]
        omega
      · rw [max_eq_left h2.le]
        omega
    · rw [max_eq_left h1.le]
      rcases le_or_gt (2 * y - x) y with h2 | h2
      · rw [max_eq_right h2]
        omega
      · rw [max_eq_left h2.le]
        omega

private theorem mem_oddShellRoof_iff (M : ℕ) (p : ℤ × ℤ) :
    p ∈ oddShellRoof M ↔
      (-(M : ℤ) < p.1 ∧ p.1 ≤ 0 ∧ 2 * p.2 + p.1 = (M : ℤ)) ∨
      (1 ≤ p.1 ∧ p.1 ≤ (M : ℤ) ∧ 2 * p.2 - p.1 = (M : ℤ)) := by
  rcases p with ⟨x, y⟩
  simp only [oddShellRoof, Finset.mem_union, Finset.mem_map, Finset.mem_Icc]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, hpair⟩
      have hx : (M : ℤ) - 2 * t = x := congr_arg Prod.fst hpair
      have hy : t = y := congr_arg Prod.snd hpair
      omega
    · rintro ⟨hx1, hx0, h2y⟩
      refine ⟨y, ⟨by omega, by omega⟩, ?_⟩
      apply Prod.ext
      · change (M : ℤ) - 2 * y = x
        omega
      · rfl
  · constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, hpair⟩
      have hx : 2 * t - (M : ℤ) = x := congr_arg Prod.fst hpair
      have hy : t = y := congr_arg Prod.snd hpair
      omega
    · rintro ⟨hx1, hxM, h2y⟩
      refine ⟨y, ⟨by omega, by omega⟩, ?_⟩
      apply Prod.ext
      · change 2 * y - (M : ℤ) = x
        omega
      · rfl

private theorem card_oddShellRoof {M : ℕ} (hM : 1 ≤ M) :
    (oddShellRoof M).card = M := by
  let A : Finset (ℤ × ℤ) := (Finset.Icc (((M : ℤ) + 1) / 2) ((2 * (M : ℤ) - 1) / 2)).map
    ⟨fun y : ℤ ↦ ((M : ℤ) - 2 * y, y), fun _ _ h ↦ congr_arg Prod.snd h⟩
  let B : Finset (ℤ × ℤ) := (Finset.Icc ((M : ℤ) / 2 + 1) (M : ℤ)).map
    ⟨fun y : ℤ ↦ (2 * y - (M : ℤ), y), fun _ _ h ↦ congr_arg Prod.snd h⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_map, Finset.mem_Icc] at hpA hpB
    obtain ⟨t₁, ⟨ht₁, _⟩, hp1⟩ := hpA
    obtain ⟨t₂, ⟨ht₂, _⟩, hp2⟩ := hpB
    have hx : (M : ℤ) - 2 * t₁ = 2 * t₂ - (M : ℤ) :=
      (congr_arg Prod.fst hp1).trans (congr_arg Prod.fst hp2).symm
    omega
  have hA : A.card = M / 2 := by
    simp only [A, Finset.card_map, Int.card_Icc]
    omega
  have hB : B.card = M - M / 2 := by
    simp only [B, Finset.card_map, Int.card_Icc]
    omega
  have hroof : (oddShellRoof M).card = A.card + B.card := by
    change (A ∪ B).card = A.card + B.card
    exact Finset.card_union_of_disjoint hdisj
  rw [hroof, hA, hB, Nat.add_sub_of_le (Nat.div_le_self M 2)]

/-- **Proposition 40 (`a_k = 8k`)**: for the Odd Shape `O`, `aSeq oddShapeRadius k = 8 * (k + 1)`
(0-indexed, corresponding to `a_k = 8 * k` for `k ≥ 1`). -/
@[simp]
theorem aSeq_oddShapeRadius (k : ℕ) : aSeq oddShapeRadius k = 8 * (k + 1) := by
  let M : ℕ := k + 1
  have hM : 1 ≤ M := Nat.succ_pos k
  let P : Fin 6 → Finset (ℤ × ℤ)
    | ⟨0, _⟩ => oddShellBottom M
    | ⟨1, _⟩ => oddShellRight M
    | ⟨2, _⟩ => oddShellSlantR M
    | ⟨3, _⟩ => oddShellTopFlat M
    | ⟨4, _⟩ => oddShellLeft M
    | ⟨5, _⟩ => oddShellRoof M
  have hmemP : ∀ (i : Fin 6) (p : ℤ × ℤ), p ∈ P i ↔
      match i with
      | ⟨0, _⟩ => -(M : ℤ) ≤ p.1 ∧ p.1 < (M : ℤ) ∧ p.2 = -(M : ℤ)
      | ⟨1, _⟩ => -(M : ℤ) ≤ p.2 ∧ p.2 ≤ -1 ∧ p.1 = (M : ℤ)
      | ⟨2, _⟩ => 0 ≤ p.2 ∧ p.2 < (M : ℤ) ∧ p.1 = (M : ℤ) + p.2
      | ⟨3, _⟩ => (M : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ 2 * (M : ℤ) ∧ p.2 = (M : ℤ)
      | ⟨4, _⟩ => -(M : ℤ) < p.2 ∧ p.2 ≤ (M : ℤ) ∧ p.1 = -(M : ℤ)
      | ⟨5, _⟩ => (-(M : ℤ) < p.1 ∧ p.1 ≤ 0 ∧ 2 * p.2 + p.1 = (M : ℤ)) ∨
          (1 ≤ p.1 ∧ p.1 ≤ (M : ℤ) ∧ 2 * p.2 - p.1 = (M : ℤ)) := by
    intro i ⟨x, y⟩
    fin_cases i
    · simp only [P, oddShellBottom, Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, h⟩
        have hx : t = x := congr_arg Prod.fst h
        have hy : -(M : ℤ) = y := congr_arg Prod.snd h
        omega
      · rintro ⟨hx1, hx2, rfl⟩
        exact ⟨x, ⟨hx1, by omega⟩, rfl⟩
    · simp only [P, oddShellRight, Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, h⟩
        have hx : (M : ℤ) = x := congr_arg Prod.fst h
        have hy : t = y := congr_arg Prod.snd h
        omega
      · rintro ⟨hy1, hy2, rfl⟩
        exact ⟨y, ⟨hy1, hy2⟩, rfl⟩
    · simp only [P, oddShellSlantR, Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht0, htM⟩, h⟩
        have hx : (M : ℤ) + t = x := congr_arg Prod.fst h
        have hy : t = y := congr_arg Prod.snd h
        omega
      · rintro ⟨hy0, hyM, rfl⟩
        exact ⟨y, ⟨hy0, by omega⟩, rfl⟩
    · simp only [P, oddShellTopFlat, Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, h⟩
        have hx : t = x := congr_arg Prod.fst h
        have hy : (M : ℤ) = y := congr_arg Prod.snd h
        omega
      · rintro ⟨hx1, hx2, rfl⟩
        exact ⟨x, ⟨hx1, hx2⟩, rfl⟩
    · simp only [P, oddShellLeft, Finset.mem_map, Finset.mem_Icc]
      constructor
      · rintro ⟨t, ⟨ht1, ht2⟩, h⟩
        have hx : -(M : ℤ) = x := congr_arg Prod.fst h
        have hy : t = y := congr_arg Prod.snd h
        omega
      · rintro ⟨hy1, hy2, rfl⟩
        exact ⟨y, ⟨by omega, hy2⟩, rfl⟩
    · exact mem_oddShellRoof_iff M (x, y)
  have hpart : boundaryLatticeFinset oddShapeRadius (tSeq oddShapeRadius k) =
      Finset.univ.biUnion P := by
    ext ⟨x, y⟩
    rw [tSeq_oddShapeRadius, show (k + 1 : ℝ) = (M : ℝ) by push_cast [M]; rfl,
      mem_boundary_oddShape_iff_int hM, oddGaugeInt_eq_iff hM, Finset.mem_biUnion]
    constructor
    · rintro (h0 | h1 | h2 | h3 | h4 | h5)
      · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, (hmemP ⟨0, by decide⟩ (x, y)).mpr h0⟩
      · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, (hmemP ⟨1, by decide⟩ (x, y)).mpr h1⟩
      · exact ⟨⟨2, by decide⟩, Finset.mem_univ _, (hmemP ⟨2, by decide⟩ (x, y)).mpr h2⟩
      · exact ⟨⟨3, by decide⟩, Finset.mem_univ _, (hmemP ⟨3, by decide⟩ (x, y)).mpr h3⟩
      · exact ⟨⟨4, by decide⟩, Finset.mem_univ _, (hmemP ⟨4, by decide⟩ (x, y)).mpr h4⟩
      · exact ⟨⟨5, by decide⟩, Finset.mem_univ _, (hmemP ⟨5, by decide⟩ (x, y)).mpr h5⟩
    · rintro ⟨i, -, hi⟩
      have hi' := (hmemP i (x, y)).mp hi
      fin_cases i
      · exact Or.inl hi'
      · exact Or.inr (Or.inl hi')
      · exact Or.inr (Or.inr (Or.inl hi'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi'))))
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ∀ j ∈ (Finset.univ : Finset (Fin 6)),
      i ≠ j → Disjoint (P i) (P j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ hpi hpj
    have hi' := (hmemP i (x, y)).mp hpi
    have hj' := (hmemP j (x, y)).mp hpj
    have hM_int : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    fin_cases i <;> fin_cases j
    all_goals try exact hij rfl
    all_goals dsimp only at hi' hj'
    all_goals omega
  have hcards :
      (P ⟨0, by decide⟩).card = 2 * M ∧
      (P ⟨1, by decide⟩).card = M ∧
      (P ⟨2, by decide⟩).card = M ∧
      (P ⟨3, by decide⟩).card = M ∧
      (P ⟨4, by decide⟩).card = 2 * M ∧
      (P ⟨5, by decide⟩).card = M := by
    refine ⟨?_, ?_, ?_, ?_, ?_, card_oddShellRoof hM⟩
    · simp only [P, oddShellBottom, Finset.card_map, Int.card_Icc]
      have hsub : ((M : ℤ) - 1) + 1 - -(M : ℤ) = ((2 * M : ℕ) : ℤ) := by push_cast; omega
      rw [hsub, Int.toNat_natCast]
    · simp only [P, oddShellRight, Finset.card_map, Int.card_Icc]
      have hsub : (-1 : ℤ) + 1 - -(M : ℤ) = (M : ℤ) := by omega
      rw [hsub, Int.toNat_natCast]
    · simp only [P, oddShellSlantR, Finset.card_map, Int.card_Icc]
      have hsub : ((M : ℤ) - 1) + 1 - 0 = (M : ℤ) := by omega
      rw [hsub, Int.toNat_natCast]
    · simp only [P, oddShellTopFlat, Finset.card_map, Int.card_Icc]
      have hsub : 2 * (M : ℤ) + 1 - ((M : ℤ) + 1) = (M : ℤ) := by omega
      rw [hsub, Int.toNat_natCast]
    · simp only [P, oddShellLeft, Finset.card_map, Int.card_Icc]
      have hsub : (M : ℤ) + 1 - (-(M : ℤ) + 1) = ((2 * M : ℕ) : ℤ) := by push_cast; omega
      rw [hsub, Int.toNat_natCast]
  rw [aSeq_apply, hpart, Finset.card_biUnion hdisj]
  have huniv : (∑ i : Fin 6, (P i).card) =
      (P ⟨0, by decide⟩).card + (P ⟨1, by decide⟩).card + (P ⟨2, by decide⟩).card +
        (P ⟨3, by decide⟩).card + (P ⟨4, by decide⟩).card + (P ⟨5, by decide⟩).card := by
    simp [Fin.sum_univ_six]
  rw [huniv, hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2.1, hcards.2.2.2.2.1,
    hcards.2.2.2.2.2]
  dsimp [M]
  ring

/-- **Proposition 40 (`Z(O, s) = Z(Q, s)`)**: for `Re(s) > 1`, the Hlawka zeta function of the Odd
Shape `O` is identical to the Hlawka zeta function of the centered square `Q`. -/
theorem hlawkaZeta_oddShapeRadius_eq_square {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta oddShapeRadius s = hlawkaZeta squareRadius s := by
  rw [hlawkaZeta_eq_tDirichletSeries oddShapeRadius hs,
    hlawkaZeta_eq_tDirichletSeries squareRadius hs,
    LSeries.tDirichletSeries_apply, LSeries.tDirichletSeries_apply]
  refine tsum_congr fun k ↦ ?_
  rw [aSeq_oddShapeRadius, aSeq_squareRadius, tSeq_oddShapeRadius, tSeq_squareRadius]

/-- **Proposition 40 (`Z(O, s) = 8 * ζ(2s - 1)`)**: for `Re(s) > 1`,
`hlawkaZeta oddShapeRadius s = 8 * riemannZeta (2 * s - 1)`. -/
theorem hlawkaZeta_oddShapeRadius {s : ℂ} (hs : 1 < s.re) :
    hlawkaZeta oddShapeRadius s = 8 * riemannZeta (2 * s - 1) := by
  rw [hlawkaZeta_oddShapeRadius_eq_square hs, hlawkaZeta_squareRadius hs]

/-- Global equality `hlawkaZeta oddShapeRadius s = hlawkaZeta squareRadius s` for all `s ∈ ℂ`,
proved via a bijection on `ℤ × ℤ` preserving `rayParam` (since both domains have `t_k = k + 1`
and `a_k = 8 * (k + 1)`). -/
theorem hlawkaZeta_oddShapeRadius_eq_square_all (s : ℂ) :
    hlawkaZeta oddShapeRadius s = hlawkaZeta squareRadius s := by
  have hcard : ∀ n : ℕ,
      (boundaryLatticeFinset oddShapeRadius (n + 1 : ℝ)).card =
        (boundaryLatticeFinset squareRadius (n + 1 : ℝ)).card := by
    intro n
    have h1 := aSeq_oddShapeRadius n
    have h2 := aSeq_squareRadius n
    rw [aSeq_apply, tSeq_oddShapeRadius] at h1
    rw [aSeq_apply, tSeq_squareRadius] at h2
    exact h1.trans h2.symm
  let eShell : ∀ n : ℕ,
      {p : ℤ × ℤ // p ∈ boundaryLatticeFinset oddShapeRadius (n + 1 : ℝ)} ≃
        {p : ℤ × ℤ // p ∈ boundaryLatticeFinset squareRadius (n + 1 : ℝ)} :=
    fun n ↦ Fintype.equivOfCardEq (by simpa using hcard n)
  let levelOdd : {p : ℤ × ℤ // p ≠ 0} → ℕ :=
    fun p ↦ (oddGaugeInt p.1.1 p.1.2 - 1).toNat
  let levelSq : {p : ℤ × ℤ // p ≠ 0} → ℕ :=
    fun p ↦ max p.1.1.natAbs p.1.2.natAbs - 1
  have hmemOdd : ∀ p : {p : ℤ × ℤ // p ≠ 0},
      p.1 ∈ boundaryLatticeFinset oddShapeRadius (levelOdd p + 1 : ℝ) := by
    intro p
    have hpos : 1 ≤ oddGaugeInt p.1.1 p.1.2 := oddGaugeInt_pos p.2
    have hcast : (levelOdd p + 1 : ℝ) = ((levelOdd p + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, mem_boundary_oddShape_iff_int (Nat.succ_pos _)]
    dsimp [levelOdd]
    have hto : ((oddGaugeInt p.1.1 p.1.2 - 1).toNat : ℤ) = oddGaugeInt p.1.1 p.1.2 - 1 :=
      Int.toNat_of_nonneg (by omega)
    omega
  have hmemSq : ∀ q : {p : ℤ × ℤ // p ≠ 0},
      q.1 ∈ boundaryLatticeFinset squareRadius (levelSq q + 1 : ℝ) := by
    intro q
    have hpos : 0 < max q.1.1.natAbs q.1.2.natAbs := by
      by_contra h0
      push Not at h0
      have h1 : q.1.1 = 0 :=
        Int.natAbs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans h0) (Nat.zero_le _))
      have h2 : q.1.2 = 0 :=
        Int.natAbs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans h0) (Nat.zero_le _))
      exact q.2 (Prod.ext h1 h2)
    rw [mem_boundaryLatticeFinset_iff_rayParam_eq squareRadius (by positivity),
      rayParam_squareRadius]
    refine ⟨q.2, ?_⟩
    have hsub : levelSq q + 1 = max q.1.1.natAbs q.1.2.natAbs := Nat.sub_add_cancel hpos
    exact_mod_cast hsub.symm
  let fwd : {p : ℤ × ℤ // p ≠ 0} → {p : ℤ × ℤ // p ≠ 0} := fun p ↦
    let q := eShell (levelOdd p) ⟨p.1, hmemOdd p⟩
    ⟨q.1, ((mem_boundaryLatticeFinset_iff_rayParam_eq squareRadius (by positivity)).mp q.2).1⟩
  let bwd : {p : ℤ × ℤ // p ≠ 0} → {p : ℤ × ℤ // p ≠ 0} := fun q ↦
    let p := (eShell (levelSq q)).symm ⟨q.1, hmemSq q⟩
    ⟨p.1, ((mem_boundaryLatticeFinset_iff_rayParam_eq oddShapeRadius (by positivity)).mp p.2).1⟩
  have hlevel_fwd : ∀ p : {p : ℤ × ℤ // p ≠ 0}, levelSq (fwd p) = levelOdd p := by
    intro p
    have hq_ray : rayParam squareRadius (fwd p).1 = (levelOdd p + 1 : ℝ) :=
      ((mem_boundaryLatticeFinset_iff_rayParam_eq squareRadius (by positivity)).mp
        (eShell (levelOdd p) ⟨p.1, hmemOdd p⟩).2).2
    rw [rayParam_squareRadius] at hq_ray
    have hmax : max (fwd p).1.1.natAbs (fwd p).1.2.natAbs = levelOdd p + 1 := by
      exact_mod_cast hq_ray
    dsimp [levelSq]
    omega
  have hlevel_bwd : ∀ q : {p : ℤ × ℤ // p ≠ 0}, levelOdd (bwd q) = levelSq q := by
    intro q
    have hp_ray : rayParam oddShapeRadius (bwd q).1 = (levelSq q + 1 : ℝ) :=
      ((mem_boundaryLatticeFinset_iff_rayParam_eq oddShapeRadius (by positivity)).mp
        ((eShell (levelSq q)).symm ⟨q.1, hmemSq q⟩).2).2
    rw [rayParam_oddShapeRadius, ← cast_oddGaugeInt] at hp_ray
    have hg : oddGaugeInt (bwd q).1.1 (bwd q).1.2 = (levelSq q : ℤ) + 1 := by
      exact_mod_cast hp_ray
    dsimp [levelOdd]
    rw [hg]
    simp
  let bij : {p : ℤ × ℤ // p ≠ 0} ≃ {p : ℤ × ℤ // p ≠ 0} :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p ↦ by
        ext1
        have hl := hlevel_fwd p
        dsimp [bwd]
        have hsub_eq : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
            (x : {q : ℤ × ℤ // q ∈ boundaryLatticeFinset squareRadius (n₁ + 1 : ℝ)}),
            ((eShell n₁).symm x).1 =
              ((eShell n₂).symm ⟨x.1, hn ▸ x.2⟩).1 := by
          rintro n _ rfl x
          rfl
        rw [hsub_eq (levelSq (fwd p)) (levelOdd p) hl ⟨(fwd p).1, hmemSq (fwd p)⟩]
        have harg : (⟨(fwd p).1, hl ▸ hmemSq (fwd p)⟩ :
            {q : ℤ × ℤ // q ∈ boundaryLatticeFinset squareRadius (levelOdd p + 1 : ℝ)}) =
            eShell (levelOdd p) ⟨p.1, hmemOdd p⟩ := by
          ext1
          rfl
        rw [harg, Equiv.symm_apply_apply]
      right_inv := fun q ↦ by
        ext1
        have hl := hlevel_bwd q
        dsimp [fwd]
        have hsub_eq : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
            (x : {p : ℤ × ℤ // p ∈ boundaryLatticeFinset oddShapeRadius (n₁ + 1 : ℝ)}),
            (eShell n₁ x).1 = (eShell n₂ ⟨x.1, hn ▸ x.2⟩).1 := by
          rintro n _ rfl x
          rfl
        rw [hsub_eq (levelOdd (bwd q)) (levelSq q) hl ⟨(bwd q).1, hmemOdd (bwd q)⟩]
        have harg : (⟨(bwd q).1, hl ▸ hmemOdd (bwd q)⟩ :
            {p : ℤ × ℤ // p ∈ boundaryLatticeFinset oddShapeRadius (levelSq q + 1 : ℝ)}) =
            (eShell (levelSq q)).symm ⟨q.1, hmemSq q⟩ := by
          ext1
          rfl
        rw [harg, Equiv.apply_symm_apply] }
  rw [hlawkaZeta_eq_subtype, hlawkaZeta_eq_subtype, ← bij.symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hray_p : rayParam oddShapeRadius (bij.symm p).1 = (levelSq p + 1 : ℝ) :=
    ((mem_boundaryLatticeFinset_iff_rayParam_eq oddShapeRadius (by positivity)).mp
      ((eShell (levelSq p)).symm ⟨p.1, hmemSq p⟩).2).2
  have hray_q : rayParam squareRadius p.1 = (levelSq p + 1 : ℝ) :=
    ((mem_boundaryLatticeFinset_iff_rayParam_eq squareRadius (by positivity)).mp (hmemSq p)).2
  rw [hray_p, hray_q]

end Proposition40

/-! ### 3. Non-$GL(2, \mathbb{R})$-Equivalence of $O$ and $Q$ -/

section NotGL2Equivalent

/-- The centered square `starDomain squareRadius` is centrally symmetric (`v ∈ Q → -v ∈ Q`),
whereas `(2, 1) ∈ starDomain oddShapeRadius` and `(-2, -1) ∉ starDomain oddShapeRadius`; hence
for every `g ∈ GL(2, ℝ)`, the linear image of `starDomain squareRadius` under `g` is distinct
from `starDomain oddShapeRadius`. -/
theorem oddShape_not_gl2_orbit_square (g : GL (Fin 2) ℝ) :
    Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℝ) '' starDomain squareRadius ≠
      starDomain oddShapeRadius := by
  intro heq
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hw_in : w ∈ starDomain oddShapeRadius := by
    rw [starDomain_oddShapeRadius, oddGauge_apply]
    simp [w]
    norm_num
  have hw_neg_out : -w ∉ starDomain oddShapeRadius := by
    rw [starDomain_oddShapeRadius, oddGauge_apply]
    simp [w]
  rw [← heq] at hw_in
  obtain ⟨u, hu_sq, hgu⟩ := hw_in
  have hneg_u_sq : -u ∈ starDomain squareRadius := by
    rw [starDomain_squareRadius] at hu_sq ⊢
    simpa using hu_sq
  have hneg_w_in : -w ∈
      Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℝ) '' starDomain squareRadius :=
    ⟨-u, hneg_u_sq, by rw [map_neg, hgu]⟩
  rw [heq] at hneg_w_in
  exact hw_neg_out hneg_w_in

/-- Graph-level non-equivalence under `GL(2, ℝ)`: there is no `g ∈ GL(2, ℝ)` mapping the radial
boundary `{r(φ)(cos φ, sin φ) | φ ∈ ℝ/2πℤ}` of `squareRadius` onto that of `oddShapeRadius`. -/
theorem oddShape_not_gl2_orbit_radius (g : GL (Fin 2) ℝ) :
    Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℝ) ''
        (Set.range fun φ : Real.Angle ↦
          WithLp.toLp 2 ![(squareRadius φ : ℝ) * Real.Angle.cos φ,
            (squareRadius φ : ℝ) * Real.Angle.sin φ]) ≠
      Set.range fun φ : Real.Angle ↦
        WithLp.toLp 2 ![(oddShapeRadius φ : ℝ) * Real.Angle.cos φ,
          (oddShapeRadius φ : ℝ) * Real.Angle.sin φ] := by
  have hboundary_eq : ∀ r : C(Real.Angle, Set.Ioi (0 : ℝ)),
      (Set.range fun φ : Real.Angle ↦
        WithLp.toLp 2 ![(r φ : ℝ) * Real.Angle.cos φ, (r φ : ℝ) * Real.Angle.sin φ]) =
      frontier (starDomain r) := by
    intro r
    ext v
    have hsmul1 : (1 : ℝ) • starDomain r = starDomain r := one_smul _ _
    rw [← hsmul1, mem_frontier_smul_starDomain_iff r zero_lt_one, one_mul]
    constructor
    · rintro ⟨φ, rfl⟩
      dsimp only
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.Angle.cos φ, Real.Angle.sin φ]
      have hsmul_u :
          (WithLp.toLp 2 ![(r φ : ℝ) * Real.Angle.cos φ, (r φ : ℝ) * Real.Angle.sin φ] :
            EuclideanSpace ℝ (Fin 2)) = (r φ : ℝ) • u := by
        ext i
        fin_cases i <;> simp [u]
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [u]
        nlinarith [norm_nonneg u]
      have hu_ang : polarAngle2 u = φ := by
        rw [polarAngle2_def]
        have hc : (⟨u 0, u 1⟩ : ℂ) =
            ((Real.Angle.cos φ : ℝ) : ℂ) + ((Real.Angle.sin φ : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [u]
        rw [hc, Complex.arg_cos_add_sin_mul_I_coe_angle]
      rw [hsmul_u, norm_smul, Real.norm_of_nonneg (r φ).2.le, hu_norm, mul_one,
        polarAngle2_smul_pos (r φ).2, hu_ang]
    · intro hv
      refine ⟨polarAngle2 v, ?_⟩
      ext i
      fin_cases i
      · simp [← hv, norm_mul_cos_polarAngle2]
      · simp [← hv, norm_mul_sin_polarAngle2]
  rw [hboundary_eq squareRadius, hboundary_eq oddShapeRadius]
  intro hfr_eq
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hw_fr : w ∈ frontier (starDomain oddShapeRadius) := by
    rw [frontier_starDomain_oddShapeRadius, Set.mem_iUnion]
    refine ⟨⟨4, by decide⟩, ?_⟩
    simp [oddShapeSegment_def, w]
  have hw_neg_nfr : -w ∉ frontier (starDomain oddShapeRadius) := by
    have hsmul1 : (1 : ℝ) • starDomain oddShapeRadius = starDomain oddShapeRadius := one_smul _ _
    rw [← hsmul1, mem_frontier_smul_starDomain_iff oddShapeRadius zero_lt_one, one_mul,
      ← div_eq_one_iff_eq (oddShapeRadius (polarAngle2 (-w))).2.ne', norm_div_oddShapeRadius,
      oddGauge_apply]
    simp [w]
  rw [← hfr_eq] at hw_fr
  obtain ⟨u, hu_fr, hgu⟩ := hw_fr
  have hsq_fr : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ frontier (starDomain squareRadius) ↔ max |z 0| |z 1| = 1 := by
    intro z
    have hsmul1 : (1 : ℝ) • starDomain squareRadius = starDomain squareRadius := one_smul _ _
    have hinv_pos : 0 < (squareRadius (polarAngle2 z) : ℝ) := (squareRadius (polarAngle2 z)).2
    rw [← hsmul1, mem_frontier_smul_starDomain_iff squareRadius zero_lt_one, one_mul,
      ← div_eq_one_iff_eq hinv_pos.ne', squareRadius_apply, div_inv_eq_mul,
      mul_max_of_nonneg _ _ (norm_nonneg z)]
    have h0 : ‖z‖ * |Real.Angle.cos (polarAngle2 z)| = |z 0| := by
      rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul, norm_mul_cos_polarAngle2]
    have h1 : ‖z‖ * |Real.Angle.sin (polarAngle2 z)| = |z 1| := by
      rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul, norm_mul_sin_polarAngle2]
    rw [h0, h1]
  have hneg_u_fr : -u ∈ frontier (starDomain squareRadius) := by
    rw [hsq_fr] at hu_fr ⊢
    simpa using hu_fr
  have hneg_w_fr : -w ∈
      Matrix.toEuclideanLin (g : Matrix (Fin 2) (Fin 2) ℝ) '' frontier (starDomain squareRadius) :=
    ⟨-u, hneg_u_fr, by rw [map_neg, hgu]⟩
  rw [hfr_eq] at hneg_w_fr
  exact hw_neg_nfr hneg_w_fr

end NotGL2Equivalent

end Papers.arxiv_1810_00382
