module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Halbeisen, Norbert Hungerbühler, "A
   Theorem of Fermat on Congruent Number Curves", arXiv:1803.09604v1,
   https://arxiv.org/abs/1803.09604v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_1803_09604.CongruentNumber
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# The Group Law, Torsion Structure, and Mordell–Weil Subgroup on Congruent Number Curves

This module formalizes the geometric and algebraic group law on congruent number curves
`C_A : y^2 = x^3 - A^2 x` from Section 1 (lines 183–257) of Lorenz Halbeisen and Norbert
Hungerbühler, *A Theorem of Fermat on Congruent Number Curves* (`arXiv:1803.09604v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_1803_09604.projectiveEquation_congruentNumberCurve_iff` and
  `Papers.arxiv_1803_09604.projectiveToAffineAddEquiv`: homogeneous plane model
  `y^2 z = x^3 - A^2 x z^2` in projective space, neutral element `[0 : 1 : 0]` at infinity, and
  canonical additive group isomorphism between projective and affine nonsingular points.
* `Papers.arxiv_1803_09604.thirdIntersection`: the chord-and-tangent third-intersection binary
  operation `P # Q := -(P + Q)` on `C_A`, satisfying `P + Q = 𝓞 # (P # Q)`, vertical reflection
  `𝓞 # R = (x, -y)`, and collinearity with the secant or tangent line through `P` and `Q`,
  together with a concrete rational secant-and-reflection configuration (`c5PointP`, `c5PointQ`) on
  `C_5`.
* `Papers.arxiv_1803_09604.xCoord_add_of_xCoord_ne`,
  `Papers.arxiv_1803_09604.yCoord_add_of_xCoord_ne`,
  `Papers.arxiv_1803_09604.doublingSlope`,
  `Papers.arxiv_1803_09604.xCoord_two_nsmul`,
  `Papers.arxiv_1803_09604.yCoord_two_nsmul`, and
  `Papers.arxiv_1803_09604.add_eq_zero_of_xCoord_eq_of_yCoord_eq_neg`: explicit secant,
  tangent-doubling, and vertical-inverse coordinate formulas on `C_A`.
* `Papers.arxiv_1803_09604.ratToRealPointHom`,
  `Papers.arxiv_1803_09604.ratPointSubgroup`, and
  `Papers.arxiv_1803_09604.fg_ratPoints`: injective additive homomorphism
  `C_A(ℚ) →+ C_A(ℝ)`, rational subgroup `C_A(ℚ) ≤ C_A(ℝ)`, and Mordell–Weil finite generation of
  `C_A(ℚ)` when `A ≠ 0`.
* `Papers.arxiv_1803_09604.pointZero`, `Papers.arxiv_1803_09604.pointPos`,
  `Papers.arxiv_1803_09604.pointNeg`, and `Papers.arxiv_1803_09604.addOrderOf_eq_two_iff`:
  classification of the order-`2` points `(0, 0)`, `(A, 0)`, `(-A, 0)` on `C_A`.
* `Papers.arxiv_1803_09604.realPointOrderFour` and
  `Papers.arxiv_1803_09604.addOrderOf_realPointOrderFour`: explicit real point on `C_A(ℝ)` with
  `x`-coordinate `(1 + √2) A` of exact order `4` (doubling to `(A, 0)`), witnessing finite-order
  points of order `> 2` over `ℝ` that are irrational for integer `A > 0`.

## Source correspondence

* Section 1, lines 183–191: projective plane model `C_A : y^2 z = x^3 - A^2 x z^2`, abelian group
  structure, and neutral element `𝓞 = [0 : 1 : 0]`.
* Section 1, lines 191–221: geometric third-intersection operation `P # Q`, reflection `𝓞 # R`
  across the `x`-axis, addition rule `P + Q := 𝓞 # (P # Q)`, and PSTricks secant-and-reflection
  diagram on `C_5`.
* Section 1, lines 223–245, Eqs. (3) and (4): explicit secant,
  doubling (`2 * P`), inverse, and identity formulas.
* Section 1, lines 246–255: subgroup `C_A(ℚ) ≤ C_A(ℝ)`, Mordell–Weil finite generation of
  `C_A(ℚ)`, complete classification of points of order `2` as `(0, 0)` and `(±A, 0)`, and
  existence of higher-order real torsion points on `C_A`.
-/

public section

namespace Papers.arxiv_1803_09604

open Polynomial WeierstrassCurve

/-! ### Projective plane model `C_A : y^2 z = x^3 - A^2 x z^2` -/

/-- Homogeneous projective equation for `congruentNumberCurve R A`: a triple `![x, y, z]` lies on
the projective closure of `C_A` if and only if `y^2 * z = x^3 - A^2 * x * z^2`. -/
@[simp]
theorem projectiveEquation_congruentNumberCurve_iff {R : Type*} [CommRing R] (A x y z : R) :
    (congruentNumberCurve R A).toProjective.Equation ![x, y, z] ↔
      y ^ 2 * z = x ^ 3 - A ^ 2 * x * z ^ 2 := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [WeierstrassCurve.Projective.fin3_def_ext, congruentNumberCurve_a₁,
    congruentNumberCurve_a₂, congruentNumberCurve_a₃, congruentNumberCurve_a₄,
    congruentNumberCurve_a₆]
  constructor <;> intro h <;> linear_combination h

/-- The point at infinity `![0, 1, 0]` satisfies the homogeneous projective equation of
`congruentNumberCurve R A`. -/
theorem projectiveEquation_congruentNumberCurve_zero {R : Type*} [CommRing R] (A : R) :
    (congruentNumberCurve R A).toProjective.Equation ![0, 1, 0] :=
  WeierstrassCurve.Projective.equation_zero

/-- Over any nontrivial commutative ring, the point at infinity `![0, 1, 0]` on
`congruentNumberCurve R A` is nonsingular in projective coordinates. -/
theorem projectiveNonsingular_congruentNumberCurve_zero {R : Type*} [CommRing R] [Nontrivial R]
    (A : R) : (congruentNumberCurve R A).toProjective.Nonsingular ![0, 1, 0] :=
  WeierstrassCurve.Projective.nonsingular_zero

/-- The neutral element `0` of `(congruentNumberCurve R A).toProjective.Point` is represented by
the homogeneous coordinates `![0, 1, 0]` at infinity. -/
theorem zero_projectivePoint_congruentNumberCurve {R : Type*} [CommRing R] [Nontrivial R]
    (A : R) :
    (0 : (congruentNumberCurve R A).toProjective.Point).point = ⟦![0, 1, 0]⟧ :=
  WeierstrassCurve.Projective.Point.zero_point

/-- The canonical additive group isomorphism between nonsingular projective points and nonsingular
affine points (with `0` at infinity) on `congruentNumberCurve F A`. -/
noncomputable def projectiveToAffineAddEquiv {F : Type*} [Field F] [DecidableEq F] (A : F) :
    (congruentNumberCurve F A).toProjective.Point ≃+
      (congruentNumberCurve F A).toAffine.Point :=
  WeierstrassCurve.Projective.Point.toAffineAddEquiv (congruentNumberCurve F A).toProjective

/-- Definitional unfolding of `projectiveToAffineAddEquiv`. -/
theorem projectiveToAffineAddEquiv_def {F : Type*} [Field F] [DecidableEq F] (A : F) :
    projectiveToAffineAddEquiv A =
      WeierstrassCurve.Projective.Point.toAffineAddEquiv (congruentNumberCurve F A).toProjective :=
  (rfl)

/-- `projectiveToAffineAddEquiv` maps the projective point at infinity `0` (`⟦![0, 1, 0]⟧`) to the
affine identity element `0`. -/
@[simp]
theorem projectiveToAffineAddEquiv_zero {F : Type*} [Field F] [DecidableEq F] (A : F) :
    projectiveToAffineAddEquiv A 0 = 0 :=
  map_zero (projectiveToAffineAddEquiv A)

/-- The inverse of `projectiveToAffineAddEquiv` sends the affine identity `0` to the projective
point at infinity `0` (`⟦![0, 1, 0]⟧`). -/
@[simp]
theorem projectiveToAffineAddEquiv_symm_zero {F : Type*} [Field F] [DecidableEq F] (A : F) :
    (projectiveToAffineAddEquiv A).symm 0 = 0 :=
  map_zero (projectiveToAffineAddEquiv A).symm

/-- The inverse of `projectiveToAffineAddEquiv` sends an affine point `(x, y)` to the projective
equivalence class `⟦![x, y, 1]⟧`. -/
@[simp]
theorem projectiveToAffineAddEquiv_symm_some_point {F : Type*} [Field F] [DecidableEq F] (A : F)
    {x y : F} (h : (congruentNumberCurve F A).toAffine.Nonsingular x y) :
    ((projectiveToAffineAddEquiv A).symm (.some x y h)).point = ⟦![x, y, 1]⟧ :=
  (rfl)

/-! ### Chord-and-tangent third intersection `P # Q` and the `C_5` configuration -/

/-- On `congruentNumberCurve R A`, negating any point (including the point at infinity `0`) negates
its `y`-coordinate. -/
@[simp, grind =]
theorem yCoord_neg_congruentNumberCurve {R : Type*} [CommRing R] {A : R}
    (P : (congruentNumberCurve R A).toAffine.Point) :
    (-P).yCoord = -P.yCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← WeierstrassCurve.Affine.Point.zero_def]
  · simp

/-- If an affine point on `congruentNumberCurve R A` has nonzero `y`-coordinate, it is not the
point at infinity `0`. -/
theorem ne_zero_of_yCoord_ne_zero {R : Type*} [CommRing R] {A : R}
    {P : (congruentNumberCurve R A).toAffine.Point} (hPy : P.yCoord ≠ 0) : P ≠ 0 := by
  intro h0
  rw [h0, WeierstrassCurve.Affine.Point.yCoord_zero] at hPy
  exact hPy rfl

/-- The geometric third-intersection operation `P # Q` on `congruentNumberCurve F A`, returning the
third point of intersection (counted with multiplicity) of the line through `P` and `Q` with `C_A`,
which equals `-(P + Q)` in the group law. -/
def thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    (P Q : (congruentNumberCurve F A).toAffine.Point) :
    (congruentNumberCurve F A).toAffine.Point :=
  -(P + Q)

/-- Definitional unfolding of `thirdIntersection`. -/
theorem thirdIntersection_def {F : Type*} [Field F] [DecidableEq F] {A : F}
    (P Q : (congruentNumberCurve F A).toAffine.Point) :
    thirdIntersection P Q = -(P + Q) :=
  (rfl)

/-- `thirdIntersection P Q` equals `-(P + Q)`. -/
@[simp, grind =]
theorem thirdIntersection_eq_neg_add {F : Type*} [Field F] [DecidableEq F] {A : F}
    (P Q : (congruentNumberCurve F A).toAffine.Point) :
    thirdIntersection P Q = -(P + Q) :=
  (rfl)

/-- Symmetry of the third-intersection operation `P # Q = Q # P`. -/
theorem thirdIntersection_comm {F : Type*} [Field F] [DecidableEq F] {A : F}
    (P Q : (congruentNumberCurve F A).toAffine.Point) :
    thirdIntersection P Q = thirdIntersection Q P := by
  rw [thirdIntersection_def, thirdIntersection_def, add_comm]

/-- Intersecting the line through `𝓞` (`0`) and `R` with `C_A` yields `-R` (`𝓞 # R = -R`; `simp`
reduces this automatically via `thirdIntersection_eq_neg_add`). -/
@[grind =]
theorem zero_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    (R : (congruentNumberCurve F A).toAffine.Point) :
    thirdIntersection 0 R = -R := by
  simp

/-- Intersecting the line through `R` and `𝓞` (`0`) with `C_A` yields `-R` (`R # 𝓞 = -R`). -/
@[grind =]
theorem thirdIntersection_zero {F : Type*} [Field F] [DecidableEq F] {A : F}
    (R : (congruentNumberCurve F A).toAffine.Point) :
    thirdIntersection R 0 = -R := by
  simp

/-- `𝓞 # R` preserves the `x`-coordinate (`(x, y) ↦ (x, -y)`). -/
theorem xCoord_zero_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    (R : (congruentNumberCurve F A).toAffine.Point) :
    (thirdIntersection 0 R).xCoord = R.xCoord := by
  simp

/-- `𝓞 # R` negates the `y`-coordinate, reflecting `R` across the `x`-axis (`(x, y) ↦ (x, -y)`). -/
theorem yCoord_zero_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    (R : (congruentNumberCurve F A).toAffine.Point) :
    (thirdIntersection 0 R).yCoord = -R.yCoord := by
  simp

/-- Geometric definition of group addition on `C_A`: `𝓞 # (P # Q) = P + Q` (`simp` reduces this
automatically via `thirdIntersection_eq_neg_add`). -/
@[grind =]
theorem zero_thirdIntersection_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    (P Q : (congruentNumberCurve F A).toAffine.Point) :
    thirdIntersection 0 (thirdIntersection P Q) = P + Q := by
  simp

/-- Three points `P`, `Q`, and `P # Q` always sum to `0` in the group law of `C_A`. -/
theorem add_add_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    (P Q : (congruentNumberCurve F A).toAffine.Point) :
    P + Q + thirdIntersection P Q = 0 := by
  simp

/-- `thirdIntersection P Q` is the point at infinity `0` if and only if `P = -Q`. -/
theorem thirdIntersection_eq_zero_iff {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} :
    thirdIntersection P Q = 0 ↔ P = -Q := by
  rw [thirdIntersection_def, neg_eq_zero, add_eq_zero_iff_eq_neg]

/-- When `P ≠ -Q`, the third intersection `P # Q` is an affine point (`≠ 0`). -/
theorem thirdIntersection_ne_zero {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hPQ : P ≠ -Q) :
    thirdIntersection P Q ≠ 0 :=
  mt thirdIntersection_eq_zero_iff.mp hPQ

private theorem not_xCoord_eq_and_yCoord_eq_negY {F : Type*} [Field F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ -Q) :
    ¬(P.xCoord = Q.xCoord ∧
      P.yCoord = (congruentNumberCurve F A).toAffine.negY Q.xCoord Q.yCoord) := by
  classical
  rintro ⟨hx, hy⟩
  apply hPQ
  rw [← add_eq_zero_iff_eq_neg, ← P.some_coords hP, ← Q.some_coords hQ]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy

/-- For affine points `P, Q ≠ 0` with `P ≠ -Q`, the `x`-coordinate of `P # Q` is `addX` evaluated at
the secant/tangent slope through `P` and `Q`. -/
theorem xCoord_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ -Q) :
    (thirdIntersection P Q).xCoord =
      (congruentNumberCurve F A).toAffine.addX P.xCoord Q.xCoord
        ((congruentNumberCurve F A).toAffine.slope P.xCoord Q.xCoord P.yCoord Q.yCoord) := by
  have hxy := not_xCoord_eq_and_yCoord_eq_negY hP hQ hPQ
  rw [thirdIntersection_def, WeierstrassCurve.Affine.Point.xCoord_neg]
  conv_lhs => rw [← P.some_coords hP, ← Q.some_coords hQ]
  rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.xCoord_some]

/-- Collinearity of `P # Q` with the secant or tangent line through `P` and `Q`: for nonzero affine
points `P, Q` with `P ≠ -Q`, `(thirdIntersection P Q).yCoord` equals `linePolynomial` at slope
`slope P.xCoord Q.xCoord P.yCoord Q.yCoord` evaluated at `(thirdIntersection P Q).xCoord`. -/
theorem yCoord_thirdIntersection_eq_eval_linePolynomial {F : Type*} [Field F] [DecidableEq F]
    {A : F} {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : P ≠ -Q) :
    (thirdIntersection P Q).yCoord =
      (WeierstrassCurve.Affine.linePolynomial P.xCoord P.yCoord
        ((congruentNumberCurve F A).toAffine.slope P.xCoord Q.xCoord P.yCoord Q.yCoord)).eval
        (thirdIntersection P Q).xCoord := by
  have hxy := not_xCoord_eq_and_yCoord_eq_negY hP hQ hPQ
  rw [xCoord_thirdIntersection hP hQ hPQ, thirdIntersection_def, yCoord_neg_congruentNumberCurve]
  conv_lhs => rw [← P.some_coords hP, ← Q.some_coords hQ]
  rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.yCoord_some,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.linePolynomial]
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
    congruentNumberCurve_a₁, congruentNumberCurve_a₃, eval_add, eval_mul, eval_sub, eval_C, eval_X]
  ring

/-- For points `P, Q` with `P ≠ -Q`, `thirdIntersection P Q` satisfies the affine curve equation of
`C_A`. -/
theorem equation_thirdIntersection_coords {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hPQ : P ≠ -Q) :
    (congruentNumberCurve F A).toAffine.Equation
      (thirdIntersection P Q).xCoord (thirdIntersection P Q).yCoord :=
  ((thirdIntersection P Q).nonsingular_coords (thirdIntersection_ne_zero hPQ)).1

/-- Substituting the secant/tangent line through nonzero affine points `P, Q` (`P ≠ -Q`) into the
curve polynomial of `C_A` yields the monic cubic with roots `P.xCoord`, `Q.xCoord`, and
`(thirdIntersection P Q).xCoord` (up to sign). -/
theorem addPolynomial_eq_neg_mul_thirdIntersection {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ -Q) :
    (congruentNumberCurve F A).toAffine.addPolynomial P.xCoord P.yCoord
        ((congruentNumberCurve F A).toAffine.slope P.xCoord Q.xCoord P.yCoord Q.yCoord) =
      -((X - C P.xCoord) * (X - C Q.xCoord) * (X - C (thirdIntersection P Q).xCoord)) := by
  have hxy := not_xCoord_eq_and_yCoord_eq_negY hP hQ hPQ
  rw [xCoord_thirdIntersection hP hQ hPQ]
  exact WeierstrassCurve.Affine.addPolynomial_slope
    (P.nonsingular_coords hP).1 (Q.nonsingular_coords hQ).1 hxy

/-- Nonsingularity of `(-4, 6)` on `congruentNumberCurve ℚ 5`. -/
theorem nonsingular_c5PointP :
    (congruentNumberCurve ℚ 5).toAffine.Nonsingular (-4) 6 := by
  rw [nonsingular_congruentNumberCurve_iff (by norm_num : (5 : ℚ) ≠ 0)]
  norm_num

/-- Nonsingularity of `(25 / 4, 75 / 8)` on `congruentNumberCurve ℚ 5`. -/
theorem nonsingular_c5PointQ :
    (congruentNumberCurve ℚ 5).toAffine.Nonsingular (25 / 4) (75 / 8) := by
  rw [nonsingular_congruentNumberCurve_iff (by norm_num : (5 : ℚ) ≠ 0)]
  norm_num

/-- Concrete rational point `P = (-4, 6)` on the bounded oval `[-5, 0]` of `C_5 : y^2 = x^3 - 25 x`
with positive `y`-coordinate, matching the secant-and-reflection configuration on `C_5`. -/
def c5PointP : (congruentNumberCurve ℚ 5).toAffine.Point :=
  .some (-4) 6 nonsingular_c5PointP

/-- Concrete rational point `Q = (25 / 4, 75 / 8)` on the unbounded branch `[5, ∞)` of
`C_5 : y^2 = x^3 - 25 x` with positive `y`-coordinate, matching the secant-and-reflection
configuration on `C_5`. -/
def c5PointQ : (congruentNumberCurve ℚ 5).toAffine.Point :=
  .some (25 / 4) (75 / 8) nonsingular_c5PointQ

/-- Definitional unfolding of `c5PointP`. -/
theorem c5PointP_def : c5PointP = .some (-4) 6 nonsingular_c5PointP :=
  (rfl)

/-- Definitional unfolding of `c5PointQ`. -/
theorem c5PointQ_def : c5PointQ = .some (25 / 4) (75 / 8) nonsingular_c5PointQ :=
  (rfl)

/-- `x`-coordinate of `c5PointP`. -/
@[simp, grind =]
theorem xCoord_c5PointP : c5PointP.xCoord = -4 := by
  simp [c5PointP_def]

/-- `y`-coordinate of `c5PointP`. -/
@[simp, grind =]
theorem yCoord_c5PointP : c5PointP.yCoord = 6 := by
  simp [c5PointP_def]

/-- `x`-coordinate of `c5PointQ`. -/
@[simp, grind =]
theorem xCoord_c5PointQ : c5PointQ.xCoord = 25 / 4 := by
  simp [c5PointQ_def]

/-- `y`-coordinate of `c5PointQ`. -/
@[simp, grind =]
theorem yCoord_c5PointQ : c5PointQ.yCoord = 75 / 8 := by
  simp [c5PointQ_def]

/-- `c5PointP` and `c5PointQ` have distinct `x`-coordinates and nonzero `y`-coordinates. -/
theorem c5PointP_xCoord_ne_c5PointQ_xCoord :
    c5PointP.xCoord ≠ c5PointQ.xCoord ∧ c5PointP.yCoord ≠ 0 ∧ c5PointQ.yCoord ≠ 0 := by
  norm_num

/-- Explicit coordinates of the third intersection `P # Q = (-3600 / 1681, 455700 / 68921)` and its
reflection `P + Q = 𝓞 # (P # Q) = (-3600 / 1681, -455700 / 68921)` across the `x`-axis on `C_5`. -/
theorem c5_secant_reflection_coords :
    (thirdIntersection c5PointP c5PointQ).xCoord = -3600 / 1681 ∧
      (thirdIntersection c5PointP c5PointQ).yCoord = 455700 / 68921 ∧
      (c5PointP + c5PointQ).xCoord = -3600 / 1681 ∧
      (c5PointP + c5PointQ).yCoord = -455700 / 68921 ∧
      (c5PointP + c5PointQ).yCoord ≠ 0 ∧
      c5PointP + c5PointQ = thirdIntersection 0 (thirdIntersection c5PointP c5PointQ) := by
  have hx : (-4 : ℚ) ≠ 25 / 4 := by norm_num
  have hadd :
      c5PointP + c5PointQ =
        .some _ _ (WeierstrassCurve.Affine.nonsingular_add
          nonsingular_c5PointP nonsingular_c5PointQ fun h => hx h.1) := by
    rw [c5PointP_def, c5PointQ_def, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hx_sum : (c5PointP + c5PointQ).xCoord = -3600 / 1681 := by
    rw [hadd, WeierstrassCurve.Affine.Point.xCoord_some,
      WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.addX]
    simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂]
    norm_num
  have hy_sum : (c5PointP + c5PointQ).yCoord = -455700 / 68921 := by
    rw [hadd, WeierstrassCurve.Affine.Point.yCoord_some,
      WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂, congruentNumberCurve_a₃]
    norm_num
  refine ⟨?_, ?_, hx_sum, hy_sum, ?_, (zero_thirdIntersection_thirdIntersection _ _).symm⟩
  · rw [thirdIntersection_def, WeierstrassCurve.Affine.Point.xCoord_neg, hx_sum]
  · rw [thirdIntersection_def, yCoord_neg_congruentNumberCurve, hy_sum]
    norm_num
  · rw [hy_sum]
    norm_num

/-! ### Explicit chord-and-tangent, doubling, and inverse coordinate formulas -/

/-- Two points on `congruentNumberCurve F A` with distinct `x`-coordinates do not sum to `0`. -/
theorem add_ne_zero_of_xCoord_ne {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hx : P.xCoord ≠ Q.xCoord) :
    P + Q ≠ 0 := by
  intro h0
  apply hx
  rw [add_eq_zero_iff_eq_neg.mp h0, WeierstrassCurve.Affine.Point.xCoord_neg]

/-- Secant `x`-coordinate formula on `congruentNumberCurve F A`: for nonzero affine points
`P = (x₀, y₀)` and `Q = (x₁, y₁)` with `x₀ ≠ x₁`, `(P + Q).xCoord = λ^2 - x₀ - x₁` where
`λ = (y₁ - y₀) / (x₁ - x₀)`. -/
theorem xCoord_add_of_xCoord_ne {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord ≠ Q.xCoord) :
    (P + Q).xCoord =
      ((Q.yCoord - P.yCoord) / (Q.xCoord - P.xCoord)) ^ 2 - P.xCoord - Q.xCoord := by
  have hslope :
      (P.yCoord - Q.yCoord) / (P.xCoord - Q.xCoord) =
        (Q.yCoord - P.yCoord) / (Q.xCoord - P.xCoord) := by
    rw [← neg_sub Q.yCoord, ← neg_sub Q.xCoord, neg_div_neg_eq]
  conv_lhs => rw [← P.some_coords hP, ← Q.some_coords hQ]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, WeierstrassCurve.Affine.Point.xCoord_some,
    WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.addX, hslope]
  simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂]
  ring

/-- Secant `y`-coordinate formula on `congruentNumberCurve F A`: for nonzero affine points
`P = (x₀, y₀)` and `Q = (x₁, y₁)` with `x₀ ≠ x₁`, `(P + Q).yCoord = λ * (x₀ - (P + Q).xCoord) - y₀`
where `λ = (y₁ - y₀) / (x₁ - x₀)`. -/
theorem yCoord_add_of_xCoord_ne {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord ≠ Q.xCoord) :
    (P + Q).yCoord =
      ((Q.yCoord - P.yCoord) / (Q.xCoord - P.xCoord)) *
        (P.xCoord - (P + Q).xCoord) - P.yCoord := by
  have hslope :
      (congruentNumberCurve F A).toAffine.slope P.xCoord Q.xCoord P.yCoord Q.yCoord =
        (Q.yCoord - P.yCoord) / (Q.xCoord - P.xCoord) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, ← neg_sub Q.yCoord, ← neg_sub Q.xCoord,
      neg_div_neg_eq]
  rw [xCoord_add_of_xCoord_ne hP hQ hx]
  conv_lhs => rw [← P.some_coords hP, ← Q.some_coords hQ]
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx, WeierstrassCurve.Affine.Point.yCoord_some,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX, hslope]
  simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂, congruentNumberCurve_a₃]
  ring

/-- The tangent doubling slope `λ = (3 x₀^2 - A^2) / (2 y₀)` at an affine point `(x₀, y₀)` on
`congruentNumberCurve F A`. -/
def doublingSlope {F : Type*} [Field F] (A x₀ y₀ : F) : F :=
  (3 * x₀ ^ 2 - A ^ 2) / (2 * y₀)

/-- Definitional unfolding of `doublingSlope`. -/
theorem doublingSlope_def {F : Type*} [Field F] (A x₀ y₀ : F) :
    doublingSlope A x₀ y₀ = (3 * x₀ ^ 2 - A ^ 2) / (2 * y₀) :=
  (rfl)

/-- Explicit formula for `doublingSlope A x₀ y₀`. -/
@[simp, grind =]
theorem doublingSlope_apply {F : Type*} [Field F] (A x₀ y₀ : F) :
    doublingSlope A x₀ y₀ = (3 * x₀ ^ 2 - A ^ 2) / (2 * y₀) :=
  (rfl)

private theorem y_ne_negY_of_ne_zero {F : Type*} [Field F] [NeZero (2 : F)] (A x₀ : F) {y₀ : F}
    (hy₀ : y₀ ≠ 0) :
    y₀ ≠ (congruentNumberCurve F A).toAffine.negY x₀ y₀ := by
  rw [WeierstrassCurve.Affine.negY, congruentNumberCurve_a₁, congruentNumberCurve_a₃]
  intro h
  have h2y : (2 : F) * y₀ = 0 := by linear_combination h
  exact mul_ne_zero (NeZero.ne (2 : F)) hy₀ h2y

/-- When `2 ≠ 0` and `y₀ ≠ 0`, the tangent slope of `congruentNumberCurve F A` at `(x₀, y₀)` equals
`doublingSlope A x₀ y₀`. -/
theorem slope_self_eq_doublingSlope {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)]
    (A x₀ : F) {y₀ : F} (hy₀ : y₀ ≠ 0) :
    (congruentNumberCurve F A).toAffine.slope x₀ x₀ y₀ y₀ = doublingSlope A x₀ y₀ := by
  have hy' := y_ne_negY_of_ne_zero A x₀ hy₀
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy', doublingSlope_def,
    WeierstrassCurve.Affine.negY]
  simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂, congruentNumberCurve_a₃,
    congruentNumberCurve_a₄]
  congr 1 <;> ring

/-- Over a field of characteristic different from `2`, doubling an affine point `P` with
`P.yCoord ≠ 0` on `congruentNumberCurve F A` produces an affine point (`2 • P ≠ 0`). -/
theorem two_nsmul_ne_zero_of_yCoord_ne_zero {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)]
    {A : F} {P : (congruentNumberCurve F A).toAffine.Point} (hPy : P.yCoord ≠ 0) :
    2 • P ≠ 0 := by
  have hP : P ≠ 0 := ne_zero_of_yCoord_ne_zero hPy
  have hy' := y_ne_negY_of_ne_zero A P.xCoord hPy
  rw [two_nsmul, ← P.some_coords hP, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- Tangent doubling `x`-coordinate formula on `congruentNumberCurve F A`: when `2 ≠ 0` and
`P.yCoord ≠ 0`, `(2 • P).xCoord = λ^2 - 2 * P.xCoord` with `λ = doublingSlope A P.xCoord P.yCoord`.
-/
theorem xCoord_two_nsmul {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)] {A : F}
    {P : (congruentNumberCurve F A).toAffine.Point} (hPy : P.yCoord ≠ 0) :
    (2 • P).xCoord = (doublingSlope A P.xCoord P.yCoord) ^ 2 - 2 * P.xCoord := by
  have hP : P ≠ 0 := ne_zero_of_yCoord_ne_zero hPy
  have hy' := y_ne_negY_of_ne_zero A P.xCoord hPy
  rw [two_nsmul]
  conv_lhs => rw [← P.some_coords hP]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy',
    WeierstrassCurve.Affine.Point.xCoord_some, slope_self_eq_doublingSlope A P.xCoord hPy,
    WeierstrassCurve.Affine.addX]
  simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂]
  ring

/-- Tangent doubling `y`-coordinate formula on `congruentNumberCurve F A`: when `2 ≠ 0` and
`P.yCoord ≠ 0`, `(2 • P).yCoord = 3 * P.xCoord * λ - λ^3 - P.yCoord` with
`λ = doublingSlope A P.xCoord P.yCoord`. -/
theorem yCoord_two_nsmul {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)] {A : F}
    {P : (congruentNumberCurve F A).toAffine.Point} (hPy : P.yCoord ≠ 0) :
    (2 • P).yCoord =
      3 * P.xCoord * doublingSlope A P.xCoord P.yCoord -
        (doublingSlope A P.xCoord P.yCoord) ^ 3 - P.yCoord := by
  have hP : P ≠ 0 := ne_zero_of_yCoord_ne_zero hPy
  have hy' := y_ne_negY_of_ne_zero A P.xCoord hPy
  rw [two_nsmul]
  conv_lhs => rw [← P.some_coords hP]
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy',
    WeierstrassCurve.Affine.Point.yCoord_some, slope_self_eq_doublingSlope A P.xCoord hPy,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX]
  simp only [congruentNumberCurve_a₁, congruentNumberCurve_a₂, congruentNumberCurve_a₃]
  ring

/-- Vertical secant / inverse formula on `congruentNumberCurve F A`: two nonzero affine points
`P = (x₀, y₀)` and `Q = (x₁, y₁)` with `x₀ = x₁` and `y₀ = -y₁` sum to `0` (`𝓞`). -/
theorem add_eq_zero_of_xCoord_eq_of_yCoord_eq_neg {F : Type*} [Field F] [DecidableEq F] {A : F}
    {P Q : (congruentNumberCurve F A).toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : P.xCoord = Q.xCoord) (hy : P.yCoord = -Q.yCoord) :
    P + Q = 0 := by
  rw [← P.some_coords hP, ← Q.some_coords hQ]
  refine WeierstrassCurve.Affine.Point.add_of_Y_eq hx ?_
  simp [hy]

/-! ### Rational subgroup `C_A(ℚ) ≤ C_A(ℝ)` and Mordell–Weil finite generation -/

/-- Base change of `congruentNumberCurve ℚ (A : ℚ)` to `ℝ` equals `congruentNumberCurve ℝ (A : ℝ)`.
-/
theorem baseChange_real_congruentNumberCurve (A : ℤ) :
    (congruentNumberCurve ℚ (A : ℚ)).baseChange ℝ = congruentNumberCurve ℝ (A : ℝ) := by
  rw [baseChange_congruentNumberCurve]
  simp

/-- The canonical injective group homomorphism `C_A(ℚ) →+ C_A(ℝ)` induced by the field embedding
`ℚ ↪ ℝ`. -/
noncomputable def ratToRealPointHom (A : ℤ) :
    (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point →+
      (congruentNumberCurve ℝ (A : ℝ)).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve ℝ => V.toAffine.Point)
    (baseChange_real_congruentNumberCurve A)).toAddMonoidHom.comp
    ((WeierstrassCurve.Affine.Point.map (W' := congruentNumberCurve ℚ (A : ℚ))
      (Algebra.ofId ℚ ℝ)).comp
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (congruentNumberCurve ℚ (A : ℚ)).toAffine).toAddMonoidHom)

/-- Definitional unfolding of `ratToRealPointHom`. -/
theorem ratToRealPointHom_def (A : ℤ) :
    ratToRealPointHom A =
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℝ => V.toAffine.Point)
        (baseChange_real_congruentNumberCurve A)).toAddMonoidHom.comp
        ((WeierstrassCurve.Affine.Point.map (W' := congruentNumberCurve ℚ (A : ℚ))
          (Algebra.ofId ℚ ℝ)).comp
          (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
            (congruentNumberCurve ℚ (A : ℚ)).toAffine).toAddMonoidHom) :=
  (rfl)

/-- `ratToRealPointHom A` casts the `x`-coordinate from `ℚ` to `ℝ` (including `0 ↦ 0` at `𝓞`). -/
@[simp, grind =]
theorem xCoord_ratToRealPointHom (A : ℤ)
    (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    (ratToRealPointHom A P).xCoord = (P.xCoord : ℝ) := by
  rw [ratToRealPointHom_def, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom, AddEquiv.cast_apply,
    WeierstrassCurve.Affine.Point.xCoord_cast (baseChange_real_congruentNumberCurve A),
    WeierstrassCurve.Affine.Point.xCoord_map,
    WeierstrassCurve.Affine.Point.xCoord_equivBaseChangeSelf]
  rfl

/-- `ratToRealPointHom A` casts the `y`-coordinate from `ℚ` to `ℝ` (including `0 ↦ 0` at `𝓞`). -/
@[simp, grind =]
theorem yCoord_ratToRealPointHom (A : ℤ)
    (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    (ratToRealPointHom A P).yCoord = (P.yCoord : ℝ) := by
  rw [ratToRealPointHom_def, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom, AddEquiv.cast_apply,
    WeierstrassCurve.Affine.Point.yCoord_cast (baseChange_real_congruentNumberCurve A),
    WeierstrassCurve.Affine.Point.yCoord_map,
    WeierstrassCurve.Affine.Point.yCoord_equivBaseChangeSelf]
  rfl

/-- `ratToRealPointHom A` is injective: `C_A(ℚ)` embeds faithfully into `C_A(ℝ)`. -/
theorem ratToRealPointHom_injective (A : ℤ) :
    Function.Injective (ratToRealPointHom A) := by
  rw [ratToRealPointHom_def, AddMonoidHom.coe_comp, AddMonoidHom.coe_comp]
  exact (AddEquiv.injective _).comp
    ((WeierstrassCurve.Affine.Point.map_injective (Algebra.ofId ℚ ℝ)).comp
      (AddEquiv.injective _))

/-- The subgroup `C_A(ℚ) ≤ C_A(ℝ)` of rational points (together with `𝓞`) inside the real point
group of `congruentNumberCurve ℝ (A : ℝ)`. -/
noncomputable def ratPointSubgroup (A : ℤ) :
    AddSubgroup (congruentNumberCurve ℝ (A : ℝ)).toAffine.Point :=
  (ratToRealPointHom A).range

/-- Definitional unfolding of `ratPointSubgroup`. -/
theorem ratPointSubgroup_def (A : ℤ) :
    ratPointSubgroup A = (ratToRealPointHom A).range :=
  (rfl)

/-- Membership in `ratPointSubgroup A` is equivalent to lying in the image of `ratToRealPointHom A`.
-/
@[simp, grind =]
theorem mem_ratPointSubgroup_iff {A : ℤ}
    {P : (congruentNumberCurve ℝ (A : ℝ)).toAffine.Point} :
    P ∈ ratPointSubgroup A ↔
      ∃ Q : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point, ratToRealPointHom A Q = P :=
  Iff.rfl

/-- A real point `P` on `C_A(ℝ)` belongs to `ratPointSubgroup A` if and only if both `P.xCoord` and
`P.yCoord` are rational (which also holds at `0 = 𝓞`, whose coordinate accessors are `0`). -/
theorem mem_ratPointSubgroup_iff_coords {A : ℤ}
    (P : (congruentNumberCurve ℝ (A : ℝ)).toAffine.Point) :
    P ∈ ratPointSubgroup A ↔
      P.xCoord ∈ Set.range ((↑) : ℚ → ℝ) ∧ P.yCoord ∈ Set.range ((↑) : ℚ → ℝ) := by
  rw [mem_ratPointSubgroup_iff]
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨⟨Q.xCoord, (xCoord_ratToRealPointHom A Q).symm⟩,
      ⟨Q.yCoord, (yCoord_ratToRealPointHom A Q).symm⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    by_cases hP : P = 0
    · subst hP
      exact ⟨0, map_zero _⟩
    · have hnsR : (congruentNumberCurve ℝ (A : ℝ)).toAffine.Nonsingular (x : ℝ) (y : ℝ) := by
        rw [hx, hy]
        exact P.nonsingular_coords hP
      have hmap :
          (congruentNumberCurve ℚ (A : ℚ)).map (Rat.castHom ℝ) =
            congruentNumberCurve ℝ (A : ℝ) := by
        rw [map_congruentNumberCurve]
        simp
      have hnsQ : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Nonsingular x y :=
        ((congruentNumberCurve ℚ (A : ℚ)).toAffine.map_nonsingular
          (f := Rat.castHom ℝ) Rat.cast_injective x y).mp (by simpa [hmap] using hnsR)
      let Q : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point := .some x y hnsQ
      have hQ0 : Q ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero _
      have hRQ0 : ratToRealPointHom A Q ≠ 0 := by
        intro h0
        apply hQ0
        exact ratToRealPointHom_injective A (h0.trans (map_zero _).symm)
      refine ⟨Q, WeierstrassCurve.Affine.Point.eq_of_coords hRQ0 hP ?_ ?_⟩
      · rw [xCoord_ratToRealPointHom, WeierstrassCurve.Affine.Point.xCoord_some, hx]
      · rw [yCoord_ratToRealPointHom, WeierstrassCurve.Affine.Point.yCoord_some, hy]

/-- Mordell–Weil theorem for congruent number curves: for every nonzero integer `A`, the abelian
group `C_A(ℚ)` is finitely generated. -/
theorem fg_ratPoints {A : ℤ} (hA : A ≠ 0) :
    AddGroup.FG (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point := by
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have : (congruentNumberCurve ℚ (A : ℚ)).IsElliptic := isElliptic_congruentNumberCurve hAq
  exact WeierstrassCurve.Affine.fg_point_of_numberField

/-- For every nonzero integer `A`, the subgroup `ratPointSubgroup A` of `C_A(ℝ)` is finitely
generated. -/
theorem fg_ratPointSubgroup {A : ℤ} (hA : A ≠ 0) :
    AddGroup.FG (ratPointSubgroup A) := by
  have : AddGroup.FG (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point := fg_ratPoints hA
  rw [ratPointSubgroup_def]
  exact AddGroup.fg_of_surjective (ratToRealPointHom A).rangeRestrict_surjective

/-! ### Classification of `2`-torsion points `(0, 0)` and `(±A, 0)` -/

/-- Nonsingularity of `(0, 0)` on `congruentNumberCurve K A` when `2 ≠ 0` and `A ≠ 0`. -/
theorem nonsingular_pointZero {K : Type*} [Field K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : (congruentNumberCurve K A).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_congruentNumberCurve_iff hA]
  ring

/-- Nonsingularity of `(A, 0)` on `congruentNumberCurve K A` when `2 ≠ 0` and `A ≠ 0`. -/
theorem nonsingular_pointPos {K : Type*} [Field K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : (congruentNumberCurve K A).toAffine.Nonsingular A 0 := by
  rw [nonsingular_congruentNumberCurve_iff hA]
  ring

/-- Nonsingularity of `(-A, 0)` on `congruentNumberCurve K A` when `2 ≠ 0` and `A ≠ 0`. -/
theorem nonsingular_pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : (congruentNumberCurve K A).toAffine.Nonsingular (-A) 0 := by
  rw [nonsingular_congruentNumberCurve_iff hA]
  ring

/-- The affine `2`-torsion point `(0, 0)` on `congruentNumberCurve K A` for `A ≠ 0`. -/
def pointZero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (congruentNumberCurve K A).toAffine.Point :=
  .some 0 0 (nonsingular_pointZero hA)

/-- The affine `2`-torsion point `(A, 0)` on `congruentNumberCurve K A` for `A ≠ 0`. -/
def pointPos {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (congruentNumberCurve K A).toAffine.Point :=
  .some A 0 (nonsingular_pointPos hA)

/-- The affine `2`-torsion point `(-A, 0)` on `congruentNumberCurve K A` for `A ≠ 0`. -/
def pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (congruentNumberCurve K A).toAffine.Point :=
  .some (-A) 0 (nonsingular_pointNeg hA)

/-- Definitional unfolding of `pointZero`. -/
theorem pointZero_def {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointZero hA = .some 0 0 (nonsingular_pointZero hA) :=
  (rfl)

/-- Definitional unfolding of `pointPos`. -/
theorem pointPos_def {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointPos hA = .some A 0 (nonsingular_pointPos hA) :=
  (rfl)

/-- Definitional unfolding of `pointNeg`. -/
theorem pointNeg_def {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointNeg hA = .some (-A) 0 (nonsingular_pointNeg hA) :=
  (rfl)

/-- `x`-coordinate of `pointZero hA`. -/
@[simp, grind =]
theorem xCoord_pointZero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (pointZero hA).xCoord = 0 := by
  simp [pointZero_def]

/-- `y`-coordinate of `pointZero hA`. -/
@[simp, grind =]
theorem yCoord_pointZero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (pointZero hA).yCoord = 0 := by
  simp [pointZero_def]

/-- `x`-coordinate of `pointPos hA`. -/
@[simp, grind =]
theorem xCoord_pointPos {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (pointPos hA).xCoord = A := by
  simp [pointPos_def]

/-- `y`-coordinate of `pointPos hA`. -/
@[simp, grind =]
theorem yCoord_pointPos {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (pointPos hA).yCoord = 0 := by
  simp [pointPos_def]

/-- `x`-coordinate of `pointNeg hA`. -/
@[simp, grind =]
theorem xCoord_pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (pointNeg hA).xCoord = -A := by
  simp [pointNeg_def]

/-- `y`-coordinate of `pointNeg hA`. -/
@[simp, grind =]
theorem yCoord_pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    (pointNeg hA).yCoord = 0 := by
  simp [pointNeg_def]

/-- `pointZero hA` is not the point at infinity `0`. -/
@[simp]
theorem pointZero_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointZero hA ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- `pointPos hA` is not the point at infinity `0`. -/
@[simp]
theorem pointPos_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointPos hA ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- `pointNeg hA` is not the point at infinity `0`. -/
@[simp]
theorem pointNeg_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointNeg hA ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- `(0, 0)` and `(A, 0)` are distinct whenever `A ≠ 0`. -/
theorem pointZero_ne_pointPos {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointZero hA ≠ pointPos hA := by
  intro h
  have hx := congrArg WeierstrassCurve.Affine.Point.xCoord h
  simp only [xCoord_pointZero, xCoord_pointPos] at hx
  exact hA hx.symm

/-- `(0, 0)` and `(-A, 0)` are distinct whenever `A ≠ 0`. -/
theorem pointZero_ne_pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointZero hA ≠ pointNeg hA := by
  intro h
  have hx := congrArg WeierstrassCurve.Affine.Point.xCoord h
  simp only [xCoord_pointZero, xCoord_pointNeg, zero_eq_neg] at hx
  exact hA hx

/-- `(A, 0)` and `(-A, 0)` are distinct whenever `2 ≠ 0` and `A ≠ 0`. -/
theorem pointPos_ne_pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    pointPos hA ≠ pointNeg hA := by
  intro h
  have hx := congrArg WeierstrassCurve.Affine.Point.xCoord h
  simp only [xCoord_pointPos, xCoord_pointNeg] at hx
  have h2A : (2 : K) * A = 0 := by linear_combination hx
  exact mul_ne_zero (NeZero.ne (2 : K)) hA h2A

/-- Negation fixes `pointZero hA`. -/
@[simp]
theorem neg_pointZero {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    -pointZero hA = pointZero hA := by
  simp [pointZero_def]

/-- Negation fixes `pointPos hA`. -/
@[simp]
theorem neg_pointPos {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    -pointPos hA = pointPos hA := by
  simp [pointPos_def]

/-- Negation fixes `pointNeg hA`. -/
@[simp]
theorem neg_pointNeg {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    -pointNeg hA = pointNeg hA := by
  simp [pointNeg_def]

/-- `(0, 0) + (0, 0) = 𝓞`. -/
@[simp]
theorem add_self_pointZero {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : pointZero hA + pointZero hA = 0 :=
  add_eq_zero_of_xCoord_eq_of_yCoord_eq_neg (pointZero_ne_zero hA) (pointZero_ne_zero hA)
    rfl (by simp)

/-- `(A, 0) + (A, 0) = 𝓞`. -/
@[simp]
theorem add_self_pointPos {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : pointPos hA + pointPos hA = 0 :=
  add_eq_zero_of_xCoord_eq_of_yCoord_eq_neg (pointPos_ne_zero hA) (pointPos_ne_zero hA)
    rfl (by simp)

/-- `(-A, 0) + (-A, 0) = 𝓞`. -/
@[simp]
theorem add_self_pointNeg {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : pointNeg hA + pointNeg hA = 0 :=
  add_eq_zero_of_xCoord_eq_of_yCoord_eq_neg (pointNeg_ne_zero hA) (pointNeg_ne_zero hA)
    rfl (by simp)

/-- `2 • (0, 0) = 𝓞`. -/
@[simp]
theorem two_nsmul_pointZero {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : 2 • pointZero hA = 0 := by
  rw [two_nsmul, add_self_pointZero]

/-- `2 • (A, 0) = 𝓞`. -/
@[simp]
theorem two_nsmul_pointPos {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : 2 • pointPos hA = 0 := by
  rw [two_nsmul, add_self_pointPos]

/-- `2 • (-A, 0) = 𝓞`. -/
@[simp]
theorem two_nsmul_pointNeg {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : 2 • pointNeg hA = 0 := by
  rw [two_nsmul, add_self_pointNeg]

/-- A point `P` on `congruentNumberCurve K A` (`2 ≠ 0`, `A ≠ 0`) has `P.yCoord = 0` if and only if
`P` is one of `0` (`𝓞`), `(0, 0)`, `(A, 0)`, or `(-A, 0)`. -/
theorem yCoord_eq_zero_iff {K : Type*} [Field K] [NeZero (2 : K)] {A : K} (hA : A ≠ 0)
    (P : (congruentNumberCurve K A).toAffine.Point) :
    P.yCoord = 0 ↔ P = 0 ∨ P = pointZero hA ∨ P = pointPos hA ∨ P = pointNeg hA := by
  constructor
  · rcases P with _ | ⟨x, y, hns⟩
    · intro _
      exact Or.inl rfl
    · intro hy
      simp only [WeierstrassCurve.Affine.Point.yCoord_some] at hy
      subst hy
      have heq := (equation_congruentNumberCurve_iff A x 0).mp hns.1
      have hfac : x * (x - A) * (x + A) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp hfac with h1 | h3
      · rcases mul_eq_zero.mp h1 with hx0 | hxA
        · subst hx0
          exact Or.inr (Or.inl rfl)
        · have hx : x = A := sub_eq_zero.mp hxA
          subst hx
          exact Or.inr (Or.inr (Or.inl rfl))
      · have hx : x = -A := eq_neg_of_add_eq_zero_left h3
        subst hx
        exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Complete `2`-torsion classification on `congruentNumberCurve K A` (`2 ≠ 0`, `A ≠ 0`):
`2 • P = 0` if and only if `P ∈ {0, (0, 0), (A, 0), (-A, 0)}`. -/
theorem two_nsmul_eq_zero_iff {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) (P : (congruentNumberCurve K A).toAffine.Point) :
    2 • P = 0 ↔ P = 0 ∨ P = pointZero hA ∨ P = pointPos hA ∨ P = pointNeg hA := by
  rw [← yCoord_eq_zero_iff hA P]
  constructor
  · intro h2P
    by_contra hPy
    exact two_nsmul_ne_zero_of_yCoord_ne_zero hPy h2P
  · rw [yCoord_eq_zero_iff hA P]
    rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Classification of points of exact order `2` on `congruentNumberCurve K A` (`2 ≠ 0`, `A ≠ 0`):
`(0, 0)`, `(A, 0)`, and `(-A, 0)` are the unique points of order `2` on `C_A`. -/
theorem addOrderOf_eq_two_iff {K : Type*} [Field K] [DecidableEq K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) (P : (congruentNumberCurve K A).toAffine.Point) :
    addOrderOf P = 2 ↔ P = pointZero hA ∨ P = pointPos hA ∨ P = pointNeg hA := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [addOrderOf_eq_prime_iff, two_nsmul_eq_zero_iff hA P]
  constructor
  · rintro ⟨rfl | h, hne⟩
    · exact absurd rfl hne
    · exact h
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), pointZero_ne_zero hA⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), pointPos_ne_zero hA⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), pointNeg_ne_zero hA⟩

/-! ### Real torsion point of order `4` on `C_A(ℝ)` -/

private theorem realPointOrderFour_cubic_pos {A : ℝ} (hA : 0 < A) :
    0 < ((1 + Real.sqrt 2) * A) ^ 3 - A ^ 2 * ((1 + Real.sqrt 2) * A) := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid :
      ((1 + Real.sqrt 2) * A) ^ 3 - A ^ 2 * ((1 + Real.sqrt 2) * A) =
        (6 + 4 * Real.sqrt 2) * A ^ 3 := by
    linear_combination ((Real.sqrt 2 + 3) * A ^ 3) * hs2
  rw [hid]
  exact mul_pos (by linarith) (pow_pos hA 3)

/-- Nonsingularity of the real point with abscissa `(1 + √2) A` on `congruentNumberCurve ℝ A`
(`0 < A`). -/
theorem nonsingular_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    (congruentNumberCurve ℝ A).toAffine.Nonsingular
      ((1 + Real.sqrt 2) * A)
      (Real.sqrt (((1 + Real.sqrt 2) * A) ^ 3 - A ^ 2 * ((1 + Real.sqrt 2) * A))) := by
  rw [nonsingular_congruentNumberCurve_iff hA.ne']
  exact Real.sq_sqrt (realPointOrderFour_cubic_pos hA).le

/-- Explicit real affine point `((1 + √2) A, √(((1 + √2) A)^3 - A^2 (1 + √2) A))` on
`congruentNumberCurve ℝ A` (`0 < A`), which has exact additive order `4` in `C_A(ℝ)`. -/
noncomputable def realPointOrderFour {A : ℝ} (hA : 0 < A) :
    (congruentNumberCurve ℝ A).toAffine.Point :=
  .some ((1 + Real.sqrt 2) * A)
    (Real.sqrt (((1 + Real.sqrt 2) * A) ^ 3 - A ^ 2 * ((1 + Real.sqrt 2) * A)))
    (nonsingular_realPointOrderFour hA)

/-- Definitional unfolding of `realPointOrderFour`. -/
theorem realPointOrderFour_def {A : ℝ} (hA : 0 < A) :
    realPointOrderFour hA =
      .some ((1 + Real.sqrt 2) * A)
        (Real.sqrt (((1 + Real.sqrt 2) * A) ^ 3 - A ^ 2 * ((1 + Real.sqrt 2) * A)))
        (nonsingular_realPointOrderFour hA) :=
  (rfl)

/-- `x`-coordinate of `realPointOrderFour hA`. -/
@[simp, grind =]
theorem xCoord_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    (realPointOrderFour hA).xCoord = (1 + Real.sqrt 2) * A := by
  simp [realPointOrderFour_def]

/-- `y`-coordinate of `realPointOrderFour hA`. -/
@[simp, grind =]
theorem yCoord_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    (realPointOrderFour hA).yCoord =
      Real.sqrt (((1 + Real.sqrt 2) * A) ^ 3 - A ^ 2 * ((1 + Real.sqrt 2) * A)) := by
  simp [realPointOrderFour_def]

/-- `realPointOrderFour hA` is not the point at infinity `0`. -/
@[simp]
theorem realPointOrderFour_ne_zero {A : ℝ} (hA : 0 < A) :
    realPointOrderFour hA ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The `y`-coordinate of `realPointOrderFour hA` is strictly positive. -/
theorem yCoord_realPointOrderFour_pos {A : ℝ} (hA : 0 < A) :
    0 < (realPointOrderFour hA).yCoord := by
  rw [yCoord_realPointOrderFour]
  exact Real.sqrt_pos.mpr (realPointOrderFour_cubic_pos hA)

/-- Doubling `realPointOrderFour hA` yields the `2`-torsion point `(A, 0)` (`pointPos hA.ne'`). -/
@[simp]
theorem two_nsmul_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    2 • realPointOrderFour hA = pointPos hA.ne' := by
  have hy_pos : 0 < (realPointOrderFour hA).yCoord := yCoord_realPointOrderFour_pos hA
  have hy_ne : (realPointOrderFour hA).yCoord ≠ 0 := hy_pos.ne'
  set x₀ : ℝ := (1 + Real.sqrt 2) * A
  set y₀ : ℝ := Real.sqrt (x₀ ^ 3 - A ^ 2 * x₀)
  have hy₀_ne : y₀ ≠ 0 := (Real.sqrt_pos.mpr (realPointOrderFour_cubic_pos hA)).ne'
  have hy_sq : y₀ ^ 2 = x₀ ^ 3 - A ^ 2 * x₀ :=
    Real.sq_sqrt (realPointOrderFour_cubic_pos hA).le
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hquad : x₀ ^ 2 - 2 * A * x₀ - A ^ 2 = 0 := by
    dsimp [x₀]
    linear_combination A ^ 2 * hs2
  have hx2 : (2 • realPointOrderFour hA).xCoord = (pointPos hA.ne').xCoord := by
    rw [xCoord_two_nsmul hy_ne, xCoord_realPointOrderFour, yCoord_realPointOrderFour,
      xCoord_pointPos, doublingSlope_apply]
    change ((3 * x₀ ^ 2 - A ^ 2) / (2 * y₀)) ^ 2 - 2 * x₀ = A
    field_simp
    linear_combination -4 * (2 * x₀ + A) * hy_sq + (x₀ ^ 2 - 2 * A * x₀ - A ^ 2) * hquad
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq
      (two_nsmul_ne_zero_of_yCoord_ne_zero hy_ne) (pointPos_ne_zero hA.ne') hx2 with h | h
  · exact h
  · rwa [neg_pointPos] at h

/-- `4 • realPointOrderFour hA = 0`. -/
@[simp]
theorem four_nsmul_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    4 • realPointOrderFour hA = 0 := by
  change (2 * 2) • realPointOrderFour hA = 0
  rw [mul_nsmul', two_nsmul_realPointOrderFour, two_nsmul_pointPos]

/-- `realPointOrderFour hA` has exact additive order `4` on `congruentNumberCurve ℝ A`. -/
@[simp]
theorem addOrderOf_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    addOrderOf (realPointOrderFour hA) = 4 := by
  rw [addOrderOf_eq_iff (by norm_num : 0 < 4)]
  refine ⟨four_nsmul_realPointOrderFour hA, ?_⟩
  intro m hm4 hm0
  interval_cases m
  · rw [one_nsmul]
    exact realPointOrderFour_ne_zero hA
  · rw [two_nsmul_realPointOrderFour]
    exact pointPos_ne_zero hA.ne'
  · intro h3
    have h4 := four_nsmul_realPointOrderFour hA
    have h1 : realPointOrderFour hA = 0 := by
      calc
        realPointOrderFour hA = 4 • realPointOrderFour hA - 3 • realPointOrderFour hA := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul, add_sub_cancel_left]
        _ = 0 := by rw [h4, h3, sub_zero]
    exact realPointOrderFour_ne_zero hA h1

/-- `realPointOrderFour hA` is a point of finite order on `congruentNumberCurve ℝ A`. -/
theorem isOfFinAddOrder_realPointOrderFour {A : ℝ} (hA : 0 < A) :
    IsOfFinAddOrder (realPointOrderFour hA) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num, four_nsmul_realPointOrderFour hA⟩

/-- For any positive integer `A`, the real order-`4` point `realPointOrderFour` does not belong to
the rational subgroup `ratPointSubgroup A` because its `x`-coordinate `(1 + √2) A` is irrational. -/
theorem realPointOrderFour_notMem_ratPointSubgroup {A : ℤ} (hA : 0 < A) :
    realPointOrderFour (Int.cast_pos.mpr hA) ∉ ratPointSubgroup A := by
  rintro ⟨Q, hQ⟩
  have hx := congrArg WeierstrassCurve.Affine.Point.xCoord hQ
  rw [xCoord_ratToRealPointHom, xCoord_realPointOrderFour] at hx
  have hAr : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA.ne'
  have hs_eq : Real.sqrt 2 = (Q.xCoord : ℝ) / (A : ℝ) - 1 := by
    field_simp
    linarith
  have hs2_real : (((Q.xCoord / (A : ℚ) - 1) ^ 2 : ℚ) : ℝ) = ((2 : ℚ) : ℝ) := by
    push_cast
    rw [← hs_eq]
    exact Real.sq_sqrt (by norm_num)
  have hq2 : (Q.xCoord / (A : ℚ) - 1) ^ 2 = 2 := Rat.cast_injective hs2_real
  set q : ℚ := Q.xCoord / (A : ℚ) - 1
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have hdiv := Rat.num_div_den q
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by rwa [hdiv]
    have h2 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      field_simp at h1
      linarith
    have h3 : ((q.num.natAbs : ℤ) : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
      norm_cast
      exact Int.natAbs_sq q.num
    exact_mod_cast h3.trans h2
  have hu2 : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  rcases hu2 with ⟨k, hk⟩
  have hv2 : 2 ∣ q.den := by
    have h4 : 2 * q.den ^ 2 = 2 * (2 * k ^ 2) := by
      calc
        2 * q.den ^ 2 = q.num.natAbs ^ 2 := hnat.symm
        _ = (2 * k) ^ 2 := by rw [hk]
        _ = 2 * (2 * k ^ 2) := by ring
    exact Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, Nat.mul_left_cancel Nat.zero_lt_two h4⟩
  have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ hv2
  rw [q.reduced] at hgcd
  omega

end Papers.arxiv_1803_09604
