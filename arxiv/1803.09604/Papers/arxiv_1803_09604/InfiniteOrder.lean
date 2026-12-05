module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Halbeisen, Norbert Hungerbühler, "A
   Theorem of Fermat on Congruent Number Curves", arXiv:1803.09604v1,
   https://arxiv.org/abs/1803.09604v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_1803_09604.CongruentNumber
public import Papers.arxiv_1803_09604.FermatAlgorithm
public import Papers.arxiv_1803_09604.GroupLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Doubling Points with Fermat's Algorithm and Infinite Order on Congruent Number Curves

This module formalizes Section 3 and the main theorem of Lorenz Halbeisen and Norbert Hungerbühler,
*A Theorem of Fermat on Congruent Number Curves* (`arXiv:1803.09604v1`), in Lean with standard
axioms.

We show that applying one step of Fermat's algorithm to a rational Pythagorean `A`-triple
`(a₀, b₀, c₀)` sends its associated affine point `P₀ = (x₀, y₀)` on the congruent number curve
`C_A : y^2 = x^3 - A^2 x` to `-2 • P₀ = (x₁, -y₁)`. Combining this group-law doubling relation with
Fermat's 2-adic descent on the hypotenuses `|cₙ|` yields pairwise distinctness of all iterated
points `((-2)^n) • P₀`, proving that every rational point on `C_A` with `y₀ ≠ 0` has infinite
additive order and that the rational torsion subgroup of `C_A(ℚ)` consists purely of the four
`2`-torsion points `{𝓞, (0, 0), (A, 0), (-A, 0)}`.

## Main declarations

* `Papers.arxiv_1803_09604.xCoord_tripleToPoint_fermatStep`,
  `Papers.arxiv_1803_09604.yCoord_tripleToPoint_fermatStep`,
  `Papers.arxiv_1803_09604.doublingSlope_tripleToPoint`,
  `Papers.arxiv_1803_09604.xCoord_two_nsmul_tripleToPoint`, and
  `Papers.arxiv_1803_09604.yCoord_two_nsmul_tripleToPoint`: explicit coordinate identities
  relating Fermat's algorithm and tangent doubling on `C_A`.
* `Papers.arxiv_1803_09604.two_nsmul_tripleToPoint`,
  `Papers.arxiv_1803_09604.two_nsmul_tripleToPoint'`,
  `Papers.arxiv_1803_09604.two_nsmul_tripleToPoint_coords`, and
  `Papers.arxiv_1803_09604.two_nsmul_psiMap_coords`: the doubling identity
  `2 • (x₀, y₀) = (x₁, -y₁)` for Fermat's algorithm on `C_A`.
* `Papers.arxiv_1803_09604.fermatPointIter`,
  `Papers.arxiv_1803_09604.fermatPointIter_eq_zsmul`,
  `Papers.arxiv_1803_09604.injective_fermatPointIter`, and
  `Papers.arxiv_1803_09604.fermatPointIter_ne`: the iterated rational point sequence
  `(xₙ, yₙ) = ((-2)^n) • (x₀, y₀)` on `C_A(ℚ)` and its pairwise distinctness.
* `Papers.arxiv_1803_09604.not_isOfFinAddOrder_of_yCoord_ne_zero`,
  `Papers.arxiv_1803_09604.addOrderOf_eq_zero_of_yCoord_ne_zero`,
  `Papers.arxiv_1803_09604.not_isOfFinAddOrder_some_of_ne_zero`,
  `Papers.arxiv_1803_09604.not_isOfFinAddOrder_of_equation_ne_zero`,
  `Papers.arxiv_1803_09604.not_isOfFinAddOrder_ratToRealPointHom_of_yCoord_ne_zero`, and
  `Papers.arxiv_1803_09604.not_isOfFinAddOrder_of_yCoord_ne_zero_of_ne_zero`: infinite additive
  order of every rational point `(x₀, y₀)` on `C_A` with `y₀ ≠ 0`.
* `Papers.arxiv_1803_09604.infinite_ratPythagoreanTriples`,
  `Papers.arxiv_1803_09604.infinite_ratRightTriangles_of_isCongruentNumber`, and
  `Papers.arxiv_1803_09604.infinite_ratRightTriangle_hypotenuses`: infinitude of rational
  Pythagorean `A`-triples, positive rational right-angled triangles of area `A`, and their
  hypotenuses.
* `Papers.arxiv_1803_09604.isOfFinAddOrder_ratPoint_iff`,
  `Papers.arxiv_1803_09604.isOfFinAddOrder_ratPoint_iff_two_nsmul_eq_zero`,
  `Papers.arxiv_1803_09604.mem_torsion_congruentNumberCurve_iff`, and
  `Papers.arxiv_1803_09604.card_torsion_congruentNumberCurve`: complete determination of the
  rational torsion subgroup of `C_A(ℚ)` of cardinality `4`.
* `Papers.arxiv_1803_09604.pointSeven`, `Papers.arxiv_1803_09604.pointSix`, and concrete
  infinite-order witnesses for `A = 5, 6, 7`.

## Source correspondence

* Abstract (lines 99–101), Section 1, Theorem 1 (lines 258–263), and Section 3
  (lines 487–514): infinite order of rational points `(x₀, y₀)` on `C_A` with `y₀ ≠ 0`, absence of
  other finite-order rational points beyond `{𝓞, (0, 0), (±A, 0)}`, and infinitude of rational
  Pythagorean `A`-triples.
* Section 3, Lemma 5 (lines 414–478): doubling relation
  `2 * (x₀, y₀) = (x₁, -y₁)` between the group law on `C_A` and Fermat's algorithm.
-/

public section

namespace Papers.arxiv_1803_09604

open WeierstrassCurve

/-! ### Doubling points with Fermat's algorithm -/

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, the `x`-coordinate of the rational point
associated to `fermatStep (a₀, b₀, c₀)` on `congruentNumberCurve ℚ (A : ℚ)` is `c₀^2 / 4`. -/
theorem xCoord_tripleToPoint_fermatStep {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (tripleToPoint ht.fermatStep).xCoord = c₀ ^ 2 / 4 := by
  have hc : c₀ ≠ 0 := ht.c_ne_zero
  have hsub : a₀ ^ 2 - b₀ ^ 2 ≠ 0 := ht.sq_sub_sq_ne_zero
  rw [xCoord_tripleToPoint, fermatStep_add_snd_eq ht, snd_fst_fermatStep,
    pow_four_sub_four_mul_sq_eq ht]
  field_simp
  ring

/-- For a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, the `y`-coordinate of the rational point
associated to `fermatStep (a₀, b₀, c₀)` on `congruentNumberCurve ℚ (A : ℚ)` is
`(a₀^2 - b₀^2) * c₀ / 8`. -/
theorem yCoord_tripleToPoint_fermatStep {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (tripleToPoint ht.fermatStep).yCoord = (a₀ ^ 2 - b₀ ^ 2) * c₀ / 8 := by
  have hc : c₀ ≠ 0 := ht.c_ne_zero
  have hsub : a₀ ^ 2 - b₀ ^ 2 ≠ 0 := ht.sq_sub_sq_ne_zero
  rw [yCoord_tripleToPoint, fermatStep_add_snd_eq ht, snd_fst_fermatStep,
    pow_four_sub_four_mul_sq_eq ht]
  field_simp
  ring

/-- At the affine point `tripleToPoint ht` associated to a rational Pythagorean `A`-triple
`(a₀, b₀, c₀)`, the tangent doubling slope `λ = (3 x₀^2 - A^2) / (2 y₀)` simplifies to
`(2 * b₀ + c₀) / 2`. -/
theorem doublingSlope_tripleToPoint {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    doublingSlope (A : ℚ) (tripleToPoint ht).xCoord (tripleToPoint ht).yCoord =
      (2 * b₀ + c₀) / 2 := by
  have hb : b₀ ≠ 0 := ht.b_ne_zero
  have hbc : b₀ + c₀ ≠ 0 := ht.add_ne_zero
  rw [doublingSlope_apply, xCoord_tripleToPoint, yCoord_tripleToPoint]
  field_simp
  linear_combination ht.sq_mul_sq_eq - b₀ ^ 2 * ht.sq_add_sq

/-- Doubling `tripleToPoint ht` in the group law of `congruentNumberCurve ℚ (A : ℚ)` yields
`x`-coordinate `c₀^2 / 4`. -/
theorem xCoord_two_nsmul_tripleToPoint {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (2 • tripleToPoint ht).xCoord = c₀ ^ 2 / 4 := by
  rw [xCoord_two_nsmul (yCoord_tripleToPoint_ne_zero ht), doublingSlope_tripleToPoint ht,
    xCoord_tripleToPoint]
  ring

/-- Doubling `tripleToPoint ht` in the group law of `congruentNumberCurve ℚ (A : ℚ)` yields
`y`-coordinate `(b₀^2 - a₀^2) * c₀ / 8`. -/
theorem yCoord_two_nsmul_tripleToPoint {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    (2 • tripleToPoint ht).yCoord = (b₀ ^ 2 - a₀ ^ 2) * c₀ / 8 := by
  rw [yCoord_two_nsmul (yCoord_tripleToPoint_ne_zero ht), doublingSlope_tripleToPoint ht,
    xCoord_tripleToPoint, yCoord_tripleToPoint]
  linear_combination (c₀ / 8) * ht.sq_add_sq

/-- Doubling the affine point associated to a rational Pythagorean `A`-triple `(a₀, b₀, c₀)` yields
the additive inverse of the point associated to its Fermat-algorithm successor. -/
theorem two_nsmul_tripleToPoint' {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    2 • tripleToPoint ht = -tripleToPoint ht.fermatStep := by
  have h2_ne : 2 • tripleToPoint ht ≠ 0 :=
    two_nsmul_ne_zero_of_yCoord_ne_zero (yCoord_tripleToPoint_ne_zero ht)
  have hneg_ne : -tripleToPoint ht.fermatStep ≠ 0 :=
    neg_ne_zero.mpr (tripleToPoint_ne_zero ht.fermatStep)
  refine WeierstrassCurve.Affine.Point.eq_of_coords h2_ne hneg_ne ?_ ?_
  · rw [xCoord_two_nsmul_tripleToPoint ht, WeierstrassCurve.Affine.Point.xCoord_neg,
      xCoord_tripleToPoint_fermatStep ht]
  · rw [yCoord_two_nsmul_tripleToPoint ht, yCoord_neg_congruentNumberCurve,
      yCoord_tripleToPoint_fermatStep ht]
    ring

/-- For a congruent number `A` and a rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, doubling the
corresponding rational point `(x₀, y₀)` on `C_A` yields the negation `(x₁, -y₁)` of the rational
point `(x₁, y₁)` corresponding to the Fermat-algorithm successor `(a₁, b₁, c₁)`. -/
theorem two_nsmul_tripleToPoint {A : ℤ} (hA : IsCongruentNumber A) {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    2 • tripleToPoint ht = -tripleToPoint (fermatStep_isRatPythagoreanTriple hA ht) :=
  two_nsmul_tripleToPoint' ht

/-- Coordinate-pair form of the doubling relation `2 • (x₀, y₀) = (x₁, -y₁)` between the group law
on `congruentNumberCurve ℚ (A : ℚ)` and Fermat's algorithm. -/
theorem two_nsmul_tripleToPoint_coords {A : ℤ} (hA : IsCongruentNumber A) {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    ((2 • tripleToPoint ht).xCoord, (2 • tripleToPoint ht).yCoord) =
      ((tripleToPoint (fermatStep_isRatPythagoreanTriple hA ht)).xCoord,
       -(tripleToPoint (fermatStep_isRatPythagoreanTriple hA ht)).yCoord) := by
  rw [two_nsmul_tripleToPoint hA ht, WeierstrassCurve.Affine.Point.xCoord_neg,
    yCoord_neg_congruentNumberCurve]

/-- For `(a₀, b₀, c₀, A) ∈ pythagoreanAreaSet`, the `x`- and `y`-coordinates of
`psiMap (a₀, b₀, c₀, A)` define a nonsingular affine point on `congruentNumberCurve ℚ (A : ℚ)`. -/
theorem nonsingular_psiMap_of_mem_pythagoreanAreaSet {a₀ b₀ c₀ : ℚ} {A : ℤ}
    (hq : (a₀, b₀, c₀, A) ∈ pythagoreanAreaSet) :
    (congruentNumberCurve ℚ (A : ℚ)).toAffine.Nonsingular
      (psiMap (a₀, b₀, c₀, A)).1 (psiMap (a₀, b₀, c₀, A)).2.1 := by
  obtain ⟨_, hA_ne, heq⟩ := mem_curvePointSet_iff.mp (psiMap_mem_curvePointSet hq)
  have hpsi3 : (psiMap (a₀, b₀, c₀, A)).2.2 = A := by rw [psiMap_mk]
  rw [hpsi3] at hA_ne heq
  rw [nonsingular_congruentNumberCurve_iff (Int.cast_ne_zero.mpr hA_ne)]
  exact heq

/-- Explicit `psiMap` / `pythagoreanAreaSet` version of the Fermat doubling relation: for `0 < A`
and `(a₀, b₀, c₀, A) ∈ pythagoreanAreaSet`, if `(x₀, y₀, A) = psiMap (a₀, b₀, c₀, A)` and
`(x₁, y₁, A) = psiMap (a₁, b₁, c₁, A)` for `(a₁, b₁, c₁) = fermatStep (a₀, b₀, c₀)`, then doubling
`(x₀, y₀)` on `congruentNumberCurve ℚ (A : ℚ)` produces coordinates `(x₁, -y₁)`. -/
theorem two_nsmul_psiMap_coords {a₀ b₀ c₀ : ℚ} {A : ℤ} (hA : 0 < A)
    (hq : (a₀, b₀, c₀, A) ∈ pythagoreanAreaSet) :
    let P₀ : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point :=
      .some (psiMap (a₀, b₀, c₀, A)).1 (psiMap (a₀, b₀, c₀, A)).2.1
        (nonsingular_psiMap_of_mem_pythagoreanAreaSet hq)
    let p₁ := psiMap ((fermatStep (a₀, b₀, c₀)).1, (fermatStep (a₀, b₀, c₀)).2.1,
      (fermatStep (a₀, b₀, c₀)).2.2, A)
    ((2 • P₀).xCoord, (2 • P₀).yCoord) = (p₁.1, -p₁.2.1) := by
  obtain ⟨_, hpyth, hab⟩ := mem_pythagoreanAreaSet_iff.mp hq
  have ha : a₀ ≠ 0 := a_ne_zero_of_mem_pythagoreanAreaSet hq
  have hb : b₀ ≠ 0 := b_ne_zero_of_mem_pythagoreanAreaSet hq
  have hc : c₀ ≠ 0 := c_ne_zero_of_mem_pythagoreanAreaSet hq
  have hab_div : a₀ * b₀ / 2 = (A : ℚ) := by linarith
  have ht : IsRatPythagoreanTriple A a₀ b₀ c₀ :=
    isRatPythagoreanTriple_iff.mpr
      ⟨hA, ha, hb, hc, hpyth, by rw [hab_div, abs_of_pos (Int.cast_pos.mpr hA)]⟩
  dsimp only
  set P₀ : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point :=
    .some (psiMap (a₀, b₀, c₀, A)).1 (psiMap (a₀, b₀, c₀, A)).2.1
      (nonsingular_psiMap_of_mem_pythagoreanAreaSet hq)
  have hP₀_eq : P₀ = tripleToPoint ht := by
    refine WeierstrassCurve.Affine.Point.eq_of_coords
      (WeierstrassCurve.Affine.Point.some_ne_zero _) (tripleToPoint_ne_zero ht) ?_ ?_
    · simpa [P₀] using (xCoord_tripleToPoint_of_mul_eq ht hab).symm
    · simpa [P₀] using (yCoord_tripleToPoint_of_mul_eq ht hab).symm
  have hab₁ : (fermatStep (a₀, b₀, c₀)).1 * (fermatStep (a₀, b₀, c₀)).2.1 = 2 * (A : ℚ) :=
    (fermatStep_mul_eq ht).trans hab
  rw [hP₀_eq, two_nsmul_tripleToPoint' ht, WeierstrassCurve.Affine.Point.xCoord_neg,
    yCoord_neg_congruentNumberCurve, xCoord_tripleToPoint_of_mul_eq ht.fermatStep hab₁,
    yCoord_tripleToPoint_of_mul_eq ht.fermatStep hab₁]

/-! ### Iterated point sequence and infinite order on `C_A(ℚ)` -/

private theorem tripleToPoint_congr {A : ℤ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℚ}
    (ht₁ : IsRatPythagoreanTriple A a₁ b₁ c₁) (ht₂ : IsRatPythagoreanTriple A a₂ b₂ c₂)
    (hb : b₁ = b₂) (hc : c₁ = c₂) :
    tripleToPoint ht₁ = tripleToPoint ht₂ := by
  refine WeierstrassCurve.Affine.Point.eq_of_coords
    (tripleToPoint_ne_zero ht₁) (tripleToPoint_ne_zero ht₂) ?_ ?_
  · rw [xCoord_tripleToPoint, xCoord_tripleToPoint, hb, hc]
  · rw [yCoord_tripleToPoint, yCoord_tripleToPoint, hb, hc]

/-- The sequence of rational affine points `(xₙ, yₙ)` on `congruentNumberCurve ℚ (A : ℚ)` associated
to the Fermat-algorithm iterates `fermatIter (a₀, b₀, c₀) n` of a rational Pythagorean `A`-triple.
-/
def fermatPointIter {A : ℤ} {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point :=
  tripleToPoint (ht.fermatIter n)

/-- Definitional unfolding of `fermatPointIter`. -/
theorem fermatPointIter_def {A : ℤ} {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀)
    (n : ℕ) :
    fermatPointIter ht n = tripleToPoint (ht.fermatIter n) :=
  (rfl)

/-- At `n = 0`, `fermatPointIter ht 0` is the initial point `tripleToPoint ht`. -/
@[simp, grind =]
theorem fermatPointIter_zero {A : ℤ} {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    fermatPointIter ht 0 = tripleToPoint ht := by
  rw [fermatPointIter_def]
  exact tripleToPoint_congr _ _ (by simp) (by simp)

/-- Each step of `fermatPointIter` applies `P ↦ -(2 • P)` in the group law of `C_A(ℚ)`. -/
theorem fermatPointIter_succ {A : ℤ} {a₀ b₀ c₀ : ℚ} (ht : IsRatPythagoreanTriple A a₀ b₀ c₀)
    (n : ℕ) :
    fermatPointIter ht (n + 1) = -(2 • fermatPointIter ht n) := by
  rw [fermatPointIter_def, fermatPointIter_def]
  have hcongr : tripleToPoint (ht.fermatIter (n + 1)) =
      tripleToPoint (ht.fermatIter n).fermatStep :=
    tripleToPoint_congr _ _ (by simp) (by simp)
  rw [hcongr]
  exact (neg_eq_iff_eq_neg.mpr (two_nsmul_tripleToPoint' (ht.fermatIter n))).symm

/-- Closed-form scalar-multiple formula for `fermatPointIter`: the `n`-th point `(xₙ, yₙ)` equals
`((-2 : ℤ) ^ n) • tripleToPoint ht` in `C_A(ℚ)`. -/
theorem fermatPointIter_eq_zsmul {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    fermatPointIter ht n = ((-2 : ℤ) ^ n) • tripleToPoint ht := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fermatPointIter_succ, ih, pow_succ', mul_zsmul, neg_zsmul, two_nsmul, two_zsmul]

/-- Doubling `fermatPointIter ht n` yields `x`-coordinate `cₙ^2 / 4`. -/
theorem xCoord_two_nsmul_fermatPointIter {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    (2 • fermatPointIter ht n).xCoord = (fermatIter (a₀, b₀, c₀) n).2.2 ^ 2 / 4 := by
  rw [fermatPointIter_def, xCoord_two_nsmul_tripleToPoint (ht.fermatIter n)]

/-- The `x`-coordinate of `fermatPointIter ht (n + 1)` equals `cₙ^2 / 4`. -/
theorem xCoord_fermatPointIter_succ {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) (n : ℕ) :
    (fermatPointIter ht (n + 1)).xCoord = (fermatIter (a₀, b₀, c₀) n).2.2 ^ 2 / 4 := by
  rw [fermatPointIter_succ, WeierstrassCurve.Affine.Point.xCoord_neg,
    xCoord_two_nsmul_fermatPointIter]

private theorem abs_eq_abs_of_sq_eq_sq {x y : ℚ} (h : x ^ 2 = y ^ 2) : |x| = |y| := by
  have hfac : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · rw [sub_eq_zero.mp hsub]
  · rw [eq_neg_of_add_eq_zero_left hadd, abs_neg]

/-- All points `(xₙ, yₙ) = fermatPointIter ht n` generated by Fermat's algorithm on `C_A(ℚ)` are
pairwise distinct (`Function.Injective (fermatPointIter ht)`). -/
theorem injective_fermatPointIter {A : ℤ} {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) :
    Function.Injective (fermatPointIter ht) := by
  intro n n' heq
  have hx : (2 • fermatPointIter ht n).xCoord = (2 • fermatPointIter ht n').xCoord :=
    congrArg (fun P => (2 • P).xCoord) heq
  rw [xCoord_two_nsmul_fermatPointIter, xCoord_two_nsmul_fermatPointIter] at hx
  have hsq : (fermatIter (a₀, b₀, c₀) n).2.2 ^ 2 = (fermatIter (a₀, b₀, c₀) n').2.2 ^ 2 := by
    linarith
  exact injective_abs_hypotenuse_fermatIter ht (abs_eq_abs_of_sq_eq_sq hsq)

/-- For a congruent number `A`, any rational Pythagorean `A`-triple `(a₀, b₀, c₀)`, and any distinct
`n, n' : ℕ`, the iterated rational points `(xₙ, yₙ)` and `(xₙ', yₙ')` on `C_A(ℚ)` are distinct. -/
theorem fermatPointIter_ne {A : ℤ} (hA : IsCongruentNumber A) {a₀ b₀ c₀ : ℚ}
    (ht : IsRatPythagoreanTriple A a₀ b₀ c₀) {n n' : ℕ} (hnn' : n ≠ n') :
    fermatPointIter ht n ≠ fermatPointIter ht n' := by
  intro heq
  have hx : (2 • fermatPointIter ht n).xCoord = (2 • fermatPointIter ht n').xCoord :=
    congrArg (fun P => (2 • P).xCoord) heq
  rw [xCoord_two_nsmul_fermatPointIter, xCoord_two_nsmul_fermatPointIter] at hx
  have hsq : (fermatIter (a₀, b₀, c₀) n).2.2 ^ 2 = (fermatIter (a₀, b₀, c₀) n').2.2 ^ 2 := by
    linarith
  exact abs_hypotenuse_fermatIter_ne hA ht hnn' (abs_eq_abs_of_sq_eq_sq hsq)

/-- Main theorem (infinite-order part): if `A` is a congruent number and `P` is a rational point on
`congruentNumberCurve ℚ (A : ℚ)` with `P.yCoord ≠ 0`, then `P` has infinite additive order
(`¬ IsOfFinAddOrder P`). -/
theorem not_isOfFinAddOrder_of_yCoord_ne_zero {A : ℤ} (hA : IsCongruentNumber A)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hPy : P.yCoord ≠ 0) :
    ¬ IsOfFinAddOrder P := by
  let ht := isRatPythagoreanTriple_pointToTriple hA.pos hPy
  have hP : tripleToPoint ht = P := tripleToPoint_pointToTriple hA.pos hPy
  have hinj : Function.Injective (fermatPointIter ht) := injective_fermatPointIter ht
  have hmem : ∀ n : ℕ, fermatPointIter ht n ∈ (AddSubgroup.zmultiples P : Set _) := by
    intro n
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    exact ⟨(-2 : ℤ) ^ n, by rw [fermatPointIter_eq_zsmul, hP]⟩
  have hinf : (AddSubgroup.zmultiples P : Set _).Infinite :=
    Set.infinite_of_injective_forall_mem hinj hmem
  intro hfin
  exact hinf (hfin.multiples_eq_zmultiples ▸ hfin.finite_multiples)

/-- If `A` is a congruent number and `P` is a rational point on `congruentNumberCurve ℚ (A : ℚ)`
with `P.yCoord ≠ 0`, then `addOrderOf P = 0`. -/
theorem addOrderOf_eq_zero_of_yCoord_ne_zero {A : ℤ} (hA : IsCongruentNumber A)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hPy : P.yCoord ≠ 0) :
    addOrderOf P = 0 :=
  addOrderOf_eq_zero_iff.mpr (not_isOfFinAddOrder_of_yCoord_ne_zero hA hPy)

/-- Explicit coordinate `(x₀, y₀)` form of the main theorem: if `A` is a congruent number and
`(x₀, y₀)` is a nonsingular rational point on `C_A` with `y₀ ≠ 0`, then `(x₀, y₀)` does not have
finite additive order. -/
theorem not_isOfFinAddOrder_some_of_ne_zero {A : ℤ} (hA : IsCongruentNumber A) {x₀ y₀ : ℚ}
    (hns : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Nonsingular x₀ y₀) (hy₀ : y₀ ≠ 0) :
    ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x₀ y₀ hns) :=
  not_isOfFinAddOrder_of_yCoord_ne_zero hA (by simpa using hy₀)

/-- Curve-equation `(x₀, y₀)` form of the main theorem: if `A` is a congruent number and
`(x₀, y₀) ∈ ℚ²` satisfies `(congruentNumberCurve ℚ (A : ℚ)).toAffine.Equation x₀ y₀` with `y₀ ≠ 0`,
then the corresponding affine point on `C_A(ℚ)` has infinite additive order. -/
theorem not_isOfFinAddOrder_of_equation_ne_zero {A : ℤ} (hA : IsCongruentNumber A) {x₀ y₀ : ℚ}
    (heq : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Equation x₀ y₀) (hy₀ : y₀ ≠ 0) :
    ¬ IsOfFinAddOrder
      (WeierstrassCurve.Affine.Point.some x₀ y₀
        ((nonsingular_congruentNumberCurve_iff (Int.cast_ne_zero.mpr hA.pos.ne') x₀ y₀).mpr
          ((equation_congruentNumberCurve_iff (A : ℚ) x₀ y₀).mp heq))) :=
  not_isOfFinAddOrder_some_of_ne_zero hA _ hy₀

/-- Subgroup-in-`C_A(ℝ)` form of the main theorem: for a congruent number `A` and `P` on `C_A(ℚ)`
with `P.yCoord ≠ 0`, the embedded point `ratToRealPointHom A P` in `C_A(ℝ)` has infinite additive
order. -/
theorem not_isOfFinAddOrder_ratToRealPointHom_of_yCoord_ne_zero {A : ℤ}
    (hA : IsCongruentNumber A) {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point}
    (hPy : P.yCoord ≠ 0) :
    ¬ IsOfFinAddOrder (ratToRealPointHom A P) := by
  rw [(ratToRealPointHom_injective A).isOfFinAddOrder_iff]
  exact not_isOfFinAddOrder_of_yCoord_ne_zero hA hPy

/-- Sign-independent generalization to every nonzero integer `A ≠ 0` without pre-assuming
`IsCongruentNumber A`: any rational point `P` on `congruentNumberCurve ℚ (A : ℚ)` with
`P.yCoord ≠ 0` automatically witnesses `IsCongruentNumber |A|` and has infinite additive order. -/
theorem not_isOfFinAddOrder_of_yCoord_ne_zero_of_ne_zero {A : ℤ} (hA : A ≠ 0)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hPy : P.yCoord ≠ 0) :
    ¬ IsOfFinAddOrder P := by
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · have hpos' : 0 < -A := neg_pos.mpr hneg
    have hcurve :
        congruentNumberCurve ℚ (A : ℚ) = congruentNumberCurve ℚ ((-A : ℤ) : ℚ) := by
      rw [Int.cast_neg, congruentNumberCurve_neg]
    let e := AddEquiv.cast (M := fun V : WeierstrassCurve ℚ => V.toAffine.Point) hcurve
    have hePy : (e P).yCoord ≠ 0 := by
      dsimp only [e]
      rw [AddEquiv.cast_apply, WeierstrassCurve.Affine.Point.yCoord_cast hcurve]
      exact hPy
    have hCong : IsCongruentNumber (-A) :=
      (isCongruentNumber_iff_exists_affinePoint hpos').mpr ⟨e P, hePy⟩
    have he_inj : Function.Injective e.toAddMonoidHom := e.injective
    rw [← he_inj.isOfFinAddOrder_iff]
    exact not_isOfFinAddOrder_of_yCoord_ne_zero hCong hePy
  · have hCong : IsCongruentNumber A :=
      (isCongruentNumber_iff_exists_affinePoint hpos).mpr ⟨P, hPy⟩
    exact not_isOfFinAddOrder_of_yCoord_ne_zero hCong hPy

/-! ### Infinitude of rational Pythagorean `A`-triples and rational right triangles -/

/-- Main theorem (triple-infinitude part): for a positive integer `A`, if there exists one rational
Pythagorean `A`-triple, then there exist infinitely many rational Pythagorean `A`-triples. -/
theorem infinite_ratPythagoreanTriples {A : ℤ} (hA : 0 < A)
    (hex : ∃ a₀ b₀ c₀ : ℚ, IsRatPythagoreanTriple A a₀ b₀ c₀) :
    {t : ℚ × ℚ × ℚ | IsRatPythagoreanTriple A t.1 t.2.1 t.2.2}.Infinite := by
  rcases hex with ⟨a₀, b₀, c₀, ht⟩
  have hCong : IsCongruentNumber A :=
    isCongruentNumber_iff.mpr ⟨hA, |a₀|, |b₀|, |c₀|, ht.abs_isRatRightTriangleArea⟩
  have hinj : Function.Injective (fermatIter (a₀, b₀, c₀)) := by
    intro n n' heq
    by_contra hne
    have hhyp : |(fermatIter (a₀, b₀, c₀) n).2.2| = |(fermatIter (a₀, b₀, c₀) n').2.2| := by
      rw [heq]
    exact abs_hypotenuse_fermatIter_ne hCong ht hne hhyp
  refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_)
  rw [Set.mem_ofPred_eq]
  exact ht.fermatIter n

/-- Every congruent number `A` is the area of infinitely many pairwise distinct right-angled
triangles with positive rational side lengths `(a, b, c)`. -/
theorem infinite_ratRightTriangles_of_isCongruentNumber {A : ℤ} (hA : IsCongruentNumber A) :
    {t : ℚ × ℚ × ℚ | IsRatRightTriangleArea A t.1 t.2.1 t.2.2}.Infinite := by
  obtain ⟨a₀, b₀, c₀, ht⟩ := isCongruentNumber_iff_exists_ratPythagoreanTriple.mp hA
  let f : ℕ → ℚ × ℚ × ℚ := fun n =>
    (|(fermatIter (a₀, b₀, c₀) n).1|,
     |(fermatIter (a₀, b₀, c₀) n).2.1|,
     |(fermatIter (a₀, b₀, c₀) n).2.2|)
  have hinj : Function.Injective f := by
    intro n n' heq
    exact injective_abs_hypotenuse_fermatIter ht (congrArg (fun t => t.2.2) heq)
  exact Set.infinite_of_injective_forall_mem hinj
    (fun n => (ht.fermatIter n).abs_isRatRightTriangleArea)

/-- Every congruent number `A` admits infinitely many distinct rational hypotenuses `c` of
right-angled rational triangles of area `A`. -/
theorem infinite_ratRightTriangle_hypotenuses {A : ℤ} (hA : IsCongruentNumber A) :
    {c : ℚ | ∃ a b : ℚ, IsRatRightTriangleArea A a b c}.Infinite := by
  obtain ⟨a₀, b₀, c₀, ht⟩ := isCongruentNumber_iff_exists_ratPythagoreanTriple.mp hA
  exact Set.infinite_of_injective_forall_mem (injective_abs_hypotenuse_fermatIter ht)
    (fun n => ⟨|(fermatIter (a₀, b₀, c₀) n).1|, |(fermatIter (a₀, b₀, c₀) n).2.1|,
      (ht.fermatIter n).abs_isRatRightTriangleArea⟩)

/-! ### Full rational torsion subgroup characterization of `C_A(ℚ)` -/

/-- Complete classification of finite-order rational points on `congruentNumberCurve ℚ (A : ℚ)` for
`A ≠ 0`: the only rational points of finite additive order are the point at infinity `0` (`𝓞`) and
the three `2`-torsion points `(0, 0)`, `(A, 0)`, and `(-A, 0)`. -/
theorem isOfFinAddOrder_ratPoint_iff {A : ℤ} (hA : A ≠ 0)
    (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    IsOfFinAddOrder P ↔
      P = 0 ∨ P = pointZero (Int.cast_ne_zero.mpr hA) ∨
        P = pointPos (Int.cast_ne_zero.mpr hA) ∨ P = pointNeg (Int.cast_ne_zero.mpr hA) := by
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  rw [← yCoord_eq_zero_iff hAq P]
  constructor
  · intro hfin
    by_contra hPy
    exact not_isOfFinAddOrder_of_yCoord_ne_zero_of_ne_zero hA hPy hfin
  · intro hy
    have h2P : 2 • P = 0 :=
      (two_nsmul_eq_zero_iff hAq P).mpr ((yCoord_eq_zero_iff hAq P).mp hy)
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h2P⟩

/-- Every rational point of finite order on `congruentNumberCurve ℚ (A : ℚ)` (`A ≠ 0`) has exponent
dividing `2`: `IsOfFinAddOrder P ↔ 2 • P = 0`. -/
theorem isOfFinAddOrder_ratPoint_iff_two_nsmul_eq_zero {A : ℤ} (hA : A ≠ 0)
    (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    IsOfFinAddOrder P ↔ 2 • P = 0 := by
  rw [isOfFinAddOrder_ratPoint_iff hA P, two_nsmul_eq_zero_iff (Int.cast_ne_zero.mpr hA) P]

/-- Membership characterization of the torsion subgroup
`AddCommGroup.torsion (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point` for `A ≠ 0`. -/
theorem mem_torsion_congruentNumberCurve_iff {A : ℤ} (hA : A ≠ 0)
    (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    P ∈ AddCommGroup.torsion (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point ↔
      P = 0 ∨ P = pointZero (Int.cast_ne_zero.mpr hA) ∨
        P = pointPos (Int.cast_ne_zero.mpr hA) ∨ P = pointNeg (Int.cast_ne_zero.mpr hA) := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_ratPoint_iff hA P]

/-- For every nonzero integer `A ≠ 0`, the rational torsion subgroup of
`congruentNumberCurve ℚ (A : ℚ)` has cardinality `4`. -/
theorem card_torsion_congruentNumberCurve {A : ℤ} (hA : A ≠ 0) :
    Nat.card (AddCommGroup.torsion (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) = 4 := by
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  let T := AddCommGroup.torsion (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point
  let t₀ : T := ⟨0, (mem_torsion_congruentNumberCurve_iff hA 0).mpr (Or.inl rfl)⟩
  let t₁ : T := ⟨pointZero hAq,
    (mem_torsion_congruentNumberCurve_iff hA _).mpr (Or.inr (Or.inl rfl))⟩
  let t₂ : T := ⟨pointPos hAq,
    (mem_torsion_congruentNumberCurve_iff hA _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let t₃ : T := ⟨pointNeg hAq,
    (mem_torsion_congruentNumberCurve_iff hA _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let f : Fin 4 → T
    | ⟨0, _⟩ => t₀
    | ⟨1, _⟩ => t₁
    | ⟨2, _⟩ => t₂
    | ⟨3, _⟩ => t₃
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : (f i : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) = f j :=
      congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hval.symm (pointZero_ne_zero hAq)
    · exact absurd hval.symm (pointPos_ne_zero hAq)
    · exact absurd hval.symm (pointNeg_ne_zero hAq)
    · exact absurd hval (pointZero_ne_zero hAq)
    · rfl
    · exact absurd hval (pointZero_ne_pointPos hAq)
    · exact absurd hval (pointZero_ne_pointNeg hAq)
    · exact absurd hval (pointPos_ne_zero hAq)
    · exact absurd hval.symm (pointZero_ne_pointPos hAq)
    · rfl
    · exact absurd hval (pointPos_ne_pointNeg hAq)
    · exact absurd hval (pointNeg_ne_zero hAq)
    · exact absurd hval.symm (pointZero_ne_pointNeg hAq)
    · exact absurd hval.symm (pointPos_ne_pointNeg hAq)
    · rfl
  have hf_surj : Function.Surjective f := by
    rintro ⟨P, hP⟩
    rcases (mem_torsion_congruentNumberCurve_iff hA P).mp hP with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm).trans (by simp)

/-! ### Concrete intended-domain witnesses (`A = 5, 6, 7`) -/

/-- The affine rational point `(112 / 9, 980 / 27)` on `congruentNumberCurve ℚ 7` associated via
`tripleToPoint` to the rational Pythagorean `7`-triple `(24 / 5, 35 / 12, 337 / 60)`. -/
def pointSeven : (congruentNumberCurve ℚ 7).toAffine.Point :=
  tripleToPoint isRatPythagoreanTriple_seven_example

/-- Definitional unfolding of `pointSeven`. -/
theorem pointSeven_def :
    pointSeven = tripleToPoint isRatPythagoreanTriple_seven_example :=
  (rfl)

/-- `x`-coordinate of `pointSeven`. -/
@[simp, grind =]
theorem xCoord_pointSeven : pointSeven.xCoord = 112 / 9 := by
  rw [pointSeven_def, xCoord_tripleToPoint]
  norm_num

/-- `y`-coordinate of `pointSeven`. -/
@[simp, grind =]
theorem yCoord_pointSeven : pointSeven.yCoord = 980 / 27 := by
  rw [pointSeven_def, yCoord_tripleToPoint]
  norm_num

/-- Coordinates `(113569 / 14400, 17631503 / 1728000)` of the first Fermat-algorithm point iterate
`fermatPointIter isRatPythagoreanTriple_seven_example 1 = -(2 • pointSeven)` on `C_7(ℚ)`, together
with `2 • pointSeven = (113569 / 14400, -17631503 / 1728000)`. -/
theorem fermatPointIter_one_seven_coords :
    (fermatPointIter isRatPythagoreanTriple_seven_example 1).xCoord = 113569 / 14400 ∧
      (fermatPointIter isRatPythagoreanTriple_seven_example 1).yCoord = 17631503 / 1728000 ∧
      (2 • pointSeven).xCoord = 113569 / 14400 ∧
      (2 • pointSeven).yCoord = -17631503 / 1728000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [xCoord_fermatPointIter_succ, fermatIter_zero]
    norm_num
  · rw [fermatPointIter_succ, yCoord_neg_congruentNumberCurve, fermatPointIter_zero,
      yCoord_two_nsmul_tripleToPoint]
    norm_num
  · rw [pointSeven_def, xCoord_two_nsmul_tripleToPoint]
    norm_num
  · rw [pointSeven_def, yCoord_two_nsmul_tripleToPoint]
    norm_num

/-- `pointSeven` has infinite additive order on `congruentNumberCurve ℚ 7`. -/
theorem not_isOfFinAddOrder_pointSeven : ¬ IsOfFinAddOrder pointSeven :=
  not_isOfFinAddOrder_of_yCoord_ne_zero isCongruentNumber_seven (by simp)

/-- The first Fermat-algorithm point `(113569 / 14400, 17631503 / 1728000)` on `C_7(ℚ)` has
infinite additive order. -/
theorem not_isOfFinAddOrder_fermatPointIter_one_seven :
    ¬ IsOfFinAddOrder (fermatPointIter isRatPythagoreanTriple_seven_example 1) :=
  not_isOfFinAddOrder_of_yCoord_ne_zero isCongruentNumber_seven
    (yCoord_tripleToPoint_ne_zero (isRatPythagoreanTriple_seven_example.fermatIter 1))

/-- There exist infinitely many rational Pythagorean `7`-triples. -/
theorem infinite_ratPythagoreanTriples_seven :
    {t : ℚ × ℚ × ℚ | IsRatPythagoreanTriple 7 t.1 t.2.1 t.2.2}.Infinite :=
  infinite_ratPythagoreanTriples (by decide) ⟨24 / 5, 35 / 12, 337 / 60,
    isRatPythagoreanTriple_seven_example⟩

/-- The classical rational Pythagorean `6`-triple `(3, 4, 5)`. -/
theorem isRatPythagoreanTriple_six_example : IsRatPythagoreanTriple 6 3 4 5 := by
  rw [isRatPythagoreanTriple_iff]
  norm_num

/-- The affine rational point `(18, 72)` on `congruentNumberCurve ℚ 6` associated to `(3, 4, 5)`. -/
def pointSix : (congruentNumberCurve ℚ 6).toAffine.Point :=
  tripleToPoint isRatPythagoreanTriple_six_example

/-- Definitional unfolding of `pointSix`. -/
theorem pointSix_def : pointSix = tripleToPoint isRatPythagoreanTriple_six_example :=
  (rfl)

/-- Coordinates `(18, 72)` of `pointSix` on `congruentNumberCurve ℚ 6`. -/
theorem pointSix_coords : pointSix.xCoord = 18 ∧ pointSix.yCoord = 72 := by
  rw [pointSix_def, xCoord_tripleToPoint, yCoord_tripleToPoint]
  norm_num

/-- `pointSix` has infinite additive order on `congruentNumberCurve ℚ 6`. -/
theorem not_isOfFinAddOrder_pointSix : ¬ IsOfFinAddOrder pointSix :=
  not_isOfFinAddOrder_of_yCoord_ne_zero isCongruentNumber_six
    (by rw [pointSix_coords.2]; norm_num)

/-- There exist infinitely many rational Pythagorean `6`-triples. -/
theorem infinite_ratPythagoreanTriples_six :
    {t : ℚ × ℚ × ℚ | IsRatPythagoreanTriple 6 t.1 t.2.1 t.2.2}.Infinite :=
  infinite_ratPythagoreanTriples (by decide) ⟨3, 4, 5, isRatPythagoreanTriple_six_example⟩

/-- The point `c5PointP = (-4, 6)` on `congruentNumberCurve ℚ 5` has infinite additive order. -/
theorem not_isOfFinAddOrder_c5PointP : ¬ IsOfFinAddOrder c5PointP :=
  not_isOfFinAddOrder_of_yCoord_ne_zero isCongruentNumber_five (by simp)

/-- The point `c5PointQ = (25 / 4, 75 / 8)` on `congruentNumberCurve ℚ 5` has infinite additive
order. -/
theorem not_isOfFinAddOrder_c5PointQ : ¬ IsOfFinAddOrder c5PointQ :=
  not_isOfFinAddOrder_of_yCoord_ne_zero isCongruentNumber_five (by simp)

end Papers.arxiv_1803_09604
