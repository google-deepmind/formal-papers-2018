module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Halbeisen, Norbert Hungerbühler, "A
   Theorem of Fermat on Congruent Number Curves", arXiv:1803.09604v1,
   https://arxiv.org/abs/1803.09604v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Set.Function
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Congruent Numbers, Rational Pythagorean Triples, and Congruent Number Curves

This module formalizes Section 1 of Lorenz Halbeisen and Norbert Hungerbühler, *A Theorem of
Fermat on Congruent Number Curves* (`arXiv:1803.09604v1`), under standard Lean axioms, together
with the explicit coordinate bridge between rational Pythagorean `A`-triples and affine rational
points on the congruent number curve `C_A : y^2 = x^3 - A^2 x` used in Section 3.

## Main declarations

* `Papers.arxiv_1803_09604.IsRatRightTriangleArea`: positive rational side lengths `(a, b, c)`
  satisfying `a^2 + b^2 = c^2` and `a * b / 2 = A`.
* `Papers.arxiv_1803_09604.IsCongruentNumber`: positive integers `A` that are the area of a
  rational right-angled triangle, with concrete witnesses for `A = 5, 6, 7`.
* `Papers.arxiv_1803_09604.IsRatPythagoreanTriple`: signed rational Pythagorean `A`-triples
  `(a, b, c)` of nonzero rationals with `a^2 + b^2 = c^2` and `|a * b / 2| = A`.
* `Papers.arxiv_1803_09604.congruentNumberCurve`: the short Weierstrass curve
  `C_A : y^2 = x^3 - A^2 x` (`WeierstrassCurve.shortCurve (-A ^ 2) 0`), its discriminant `64 A^6`,
  ellipticity away from characteristic `2` when `A ≠ 0`, and affine nonsingularity criterion.
* `Papers.arxiv_1803_09604.pythagoreanAreaSet`, `Papers.arxiv_1803_09604.curvePointSet`,
  `Papers.arxiv_1803_09604.psiMap`, `Papers.arxiv_1803_09604.psiInvMap`, and
  `Papers.arxiv_1803_09604.psiEquiv`: the explicit bijection `ψ : P(ℚ) ≃ C(ℚ)` and the resulting
  curve criterion `isCongruentNumber_iff_exists_curve_point` /
  `isCongruentNumber_iff_exists_affinePoint`.
* `Papers.arxiv_1803_09604.tripleToPoint` and `Papers.arxiv_1803_09604.pointToTriple`: the
  point-triple correspondence between `IsRatPythagoreanTriple A a b c` and affine points `P` on
  `C_A(ℚ)` with `P.yCoord ≠ 0`.

## Source correspondence

* Section 1, lines 110–124: definition of congruent numbers, equivalence with rational Pythagorean
  triples of area `A`, and examples (`A = 5, 6, 7`, including `(24/5, 35/12, 337/60)` for `A = 7`).
* Section 1, lines 126–171, Eqs. (1) and (2): congruent number curves
  `C_A : y^2 = x^3 - A^2 x`, the sets `C(ℚ)` and `P(ℚ)`, and the mutually inverse maps `ψ` and
  `ψ⁻¹`.
* Section 1, lines 173–181: signed rational Pythagorean `A`-triples (`|a * b / 2| = A`) and passage
  to positive side lengths `(|a|, |b|, |c|)`.
* Section 3, lines 441–454 and 495–503: specialization of `ψ` to rational Pythagorean `A`-triples
  via `(b (b + c) / 2, b^2 (b + c) / 2)` and inverse extraction via `ψ⁻¹`.
-/

public section

namespace Papers.arxiv_1803_09604

open WeierstrassCurve

/-! ### Congruent numbers and rational Pythagorean `A`-triples -/

/-- The predicate that positive rational numbers `a`, `b`, `c` are the side lengths of a
right-angled triangle with hypotenuse `c` and integer area `A`, namely `a^2 + b^2 = c^2` and
`a * b / 2 = A`. -/
def IsRatRightTriangleArea (A : ℤ) (a b c : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (A : ℚ)

/-- Definitional unfolding of `IsRatRightTriangleArea`. -/
theorem isRatRightTriangleArea_def (A : ℤ) (a b c : ℚ) :
    IsRatRightTriangleArea A a b c =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (A : ℚ)) :=
  (rfl)

/-- Logical unfolding characterization of `IsRatRightTriangleArea`. -/
@[simp, grind =]
theorem isRatRightTriangleArea_iff {A : ℤ} {a b c : ℚ} :
    IsRatRightTriangleArea A a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = (A : ℚ) :=
  Iff.rfl

/-- A positive integer `A` is a *congruent number* if `A` is the area of a right-angled triangle
with three rational sides. -/
def IsCongruentNumber (A : ℤ) : Prop :=
  0 < A ∧ ∃ a b c : ℚ, IsRatRightTriangleArea A a b c

/-- Definitional unfolding of `IsCongruentNumber`. -/
theorem isCongruentNumber_def (A : ℤ) :
    IsCongruentNumber A = (0 < A ∧ ∃ a b c : ℚ, IsRatRightTriangleArea A a b c) :=
  (rfl)

/-- Logical unfolding characterization of `IsCongruentNumber`. -/
@[simp, grind =]
theorem isCongruentNumber_iff {A : ℤ} :
    IsCongruentNumber A ↔ 0 < A ∧ ∃ a b c : ℚ, IsRatRightTriangleArea A a b c :=
  Iff.rfl

/-- Every congruent number is strictly positive. -/
theorem IsCongruentNumber.pos {A : ℤ} (h : IsCongruentNumber A) : 0 < A :=
  h.1

/-- Nonpositive integers are not congruent numbers. -/
theorem not_isCongruentNumber_of_nonpos {A : ℤ} (hA : A ≤ 0) : ¬ IsCongruentNumber A :=
  fun h => not_lt_of_ge hA h.pos

/-- Characterization of congruent numbers via arbitrary (possibly negative) rational Pythagorean
triples `(a, b, c)` with `a * b ≠ 0` and `a * b / 2 = A`. -/
theorem isCongruentNumber_iff_exists_rat_pythagorean {A : ℤ} :
    IsCongruentNumber A ↔
      0 < A ∧ ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b ≠ 0 ∧ a * b / 2 = (A : ℚ) := by
  constructor
  · rintro ⟨hA, a, b, c, ha, hb, _, hpyth, harea⟩
    exact ⟨hA, a, b, c, hpyth, mul_ne_zero ha.ne' hb.ne', harea⟩
  · rintro ⟨hA, a, b, c, hpyth, hab_ne, harea⟩
    have ha : a ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb : b ≠ 0 := right_ne_zero_of_mul hab_ne
    have hc : c ≠ 0 := by
      intro hc0
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      rw [hc0] at hpyth
      linarith
    have hA_pos : (0 : ℚ) < (A : ℚ) := Int.cast_pos.mpr hA
    have hab_pos : 0 < a * b := by linarith
    refine ⟨hA, |a|, |b|, |c|, abs_pos.mpr ha, abs_pos.mpr hb, abs_pos.mpr hc, ?_, ?_⟩
    · simpa [sq_abs] using hpyth
    · rw [← abs_mul, abs_of_pos hab_pos, harea]

/-- For a positive integer `A`, a triple `(a, b, c)` of nonzero rational numbers is a *rational
Pythagorean `A`-triple* if `a^2 + b^2 = c^2` and `|a * b / 2| = A`. -/
def IsRatPythagoreanTriple (A : ℤ) (a b c : ℚ) : Prop :=
  0 < A ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ |a * b / 2| = (A : ℚ)

/-- Definitional unfolding of `IsRatPythagoreanTriple`. -/
theorem isRatPythagoreanTriple_def (A : ℤ) (a b c : ℚ) :
    IsRatPythagoreanTriple A a b c =
      (0 < A ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ |a * b / 2| = (A : ℚ)) :=
  (rfl)

/-- Logical unfolding characterization of `IsRatPythagoreanTriple`. -/
@[simp, grind =]
theorem isRatPythagoreanTriple_iff {A : ℤ} {a b c : ℚ} :
    IsRatPythagoreanTriple A a b c ↔
      0 < A ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ |a * b / 2| = (A : ℚ) :=
  Iff.rfl

namespace IsRatPythagoreanTriple

/-- Positivity of `A` for a rational Pythagorean `A`-triple. -/
theorem pos {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) : 0 < A :=
  h.1

/-- First leg `a` of a rational Pythagorean `A`-triple is nonzero. -/
theorem a_ne_zero {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) : a ≠ 0 :=
  h.2.1

/-- Second leg `b` of a rational Pythagorean `A`-triple is nonzero. -/
theorem b_ne_zero {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) : b ≠ 0 :=
  h.2.2.1

/-- Hypotenuse `c` of a rational Pythagorean `A`-triple is nonzero. -/
theorem c_ne_zero {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) : c ≠ 0 :=
  h.2.2.2.1

/-- Pythagorean relation `a^2 + b^2 = c^2` for a rational Pythagorean `A`-triple. -/
theorem sq_add_sq {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    a ^ 2 + b ^ 2 = c ^ 2 :=
  h.2.2.2.2.1

/-- Signed area relation `|a * b / 2| = A` for a rational Pythagorean `A`-triple. -/
theorem abs_area_eq {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    |a * b / 2| = (A : ℚ) :=
  h.2.2.2.2.2

/-- In a rational Pythagorean `A`-triple, `a * b` equals either `2 * A` or `-(2 * A)`. -/
theorem mul_eq_two_mul_or_neg {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    a * b = 2 * (A : ℚ) ∨ a * b = -(2 * (A : ℚ)) := by
  rcases eq_or_eq_neg_of_abs_eq h.abs_area_eq with hab | hab
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Squaring `|a * b / 2| = A` yields `a^2 * b^2 = 4 * A^2`. -/
theorem sq_mul_sq_eq {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    a ^ 2 * b ^ 2 = 4 * (A : ℚ) ^ 2 := by
  rcases h.mul_eq_two_mul_or_neg with hab | hab <;>
    calc
      a ^ 2 * b ^ 2 = (a * b) ^ 2 := by ring
      _ = 4 * (A : ℚ) ^ 2 := by rw [hab]; ring

/-- In a rational Pythagorean `A`-triple, `b + c ≠ 0` since `a ≠ 0` and `a^2 + b^2 = c^2`. -/
theorem add_ne_zero {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    b + c ≠ 0 := by
  intro hbc
  have hc : c = -b := by linarith
  have ha2 : a ^ 2 = 0 := by
    have hp := h.sq_add_sq
    rw [hc] at hp
    linarith
  exact h.a_ne_zero (sq_eq_zero_iff.mp ha2)

private theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hnum : (q.num.natAbs : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have hdiv := Rat.num_div_den q
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 2 := by rwa [hdiv]
    have h2 : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
      field_simp at h1
      linarith
    have h3 : ((q.num.natAbs : ℤ) : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
      norm_cast
      exact Int.natAbs_sq q.num
    exact h3.trans h2
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by exact_mod_cast hnum
  have hu2 : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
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

/-- The squares of the two legs of a rational Pythagorean `A`-triple are distinct. -/
theorem a_sq_ne_b_sq {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    a ^ 2 ≠ b ^ 2 := by
  intro hab
  have ha : a ≠ 0 := h.a_ne_zero
  have hq : (c / a) ^ 2 = 2 := by
    rw [div_pow, ← h.sq_add_sq, ← hab]
    field_simp
    ring
  exact rat_sq_ne_two (c / a) hq

/-- For a rational Pythagorean `A`-triple, `a^2 - b^2 ≠ 0`. -/
theorem sq_sub_sq_ne_zero {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    a ^ 2 - b ^ 2 ≠ 0 :=
  sub_ne_zero.mpr h.a_sq_ne_b_sq

/-- Taking absolute values of a rational Pythagorean `A`-triple produces positive side lengths of a
rational right-angled triangle of area `A`. -/
theorem abs_isRatRightTriangleArea {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    IsRatRightTriangleArea A |a| |b| |c| := by
  refine ⟨abs_pos.mpr h.a_ne_zero, abs_pos.mpr h.b_ne_zero, abs_pos.mpr h.c_ne_zero, ?_, ?_⟩
  · simpa [sq_abs] using h.sq_add_sq
  · calc
      |a| * |b| / 2 = |a * b| / 2 := by rw [abs_mul]
      _ = |a * b / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
      _ = (A : ℚ) := h.abs_area_eq

/-- Every rational Pythagorean `A`-triple witnesses that `A` is a congruent number. -/
theorem isCongruentNumber {A : ℤ} {a b c : ℚ} (h : IsRatPythagoreanTriple A a b c) :
    IsCongruentNumber A :=
  ⟨h.pos, |a|, |b|, |c|, h.abs_isRatRightTriangleArea⟩

end IsRatPythagoreanTriple

/-- An integer `A` is a congruent number if and only if there exists a rational Pythagorean
`A`-triple. -/
theorem isCongruentNumber_iff_exists_ratPythagoreanTriple {A : ℤ} :
    IsCongruentNumber A ↔ ∃ a b c : ℚ, IsRatPythagoreanTriple A a b c := by
  constructor
  · rintro ⟨hA, a, b, c, ha, hb, hc, hpyth, harea⟩
    refine ⟨a, b, c, hA, ha.ne', hb.ne', hc.ne', hpyth, ?_⟩
    rw [harea, abs_of_pos (Int.cast_pos.mpr hA)]
  · rintro ⟨a, b, c, h⟩
    exact h.isCongruentNumber

/-- The rational Pythagorean `7`-triple `(24 / 5, 35 / 12, 337 / 60)`. -/
theorem isRatPythagoreanTriple_seven_example :
    IsRatPythagoreanTriple 7 (24 / 5) (35 / 12) (337 / 60) := by
  rw [isRatPythagoreanTriple_iff]
  norm_num

/-- `7` is a congruent number, witnessed by `(24 / 5, 35 / 12, 337 / 60)`. -/
theorem isCongruentNumber_seven : IsCongruentNumber 7 :=
  isRatPythagoreanTriple_seven_example.isCongruentNumber

/-- `5` is a congruent number, witnessed by `(3 / 2, 20 / 3, 41 / 6)`. -/
theorem isCongruentNumber_five : IsCongruentNumber 5 := by
  rw [isCongruentNumber_iff_exists_ratPythagoreanTriple]
  refine ⟨3 / 2, 20 / 3, 41 / 6, ?_⟩
  rw [isRatPythagoreanTriple_iff]
  norm_num

/-- `6` is a congruent number, witnessed by `(3, 4, 5)`. -/
theorem isCongruentNumber_six : IsCongruentNumber 6 := by
  rw [isCongruentNumber_iff_exists_ratPythagoreanTriple]
  refine ⟨3, 4, 5, ?_⟩
  rw [isRatPythagoreanTriple_iff]
  norm_num

/-! ### The congruent number curve `C_A : y^2 = x^3 - A^2 x` -/

/-- The *congruent number curve* `C_A : y^2 = x^3 - A^2 x` over a commutative ring `R`, defined as
`WeierstrassCurve.shortCurve (-A ^ 2) 0`. -/
def congruentNumberCurve (R : Type*) [CommRing R] (A : R) : WeierstrassCurve R :=
  WeierstrassCurve.shortCurve (-A ^ 2) 0

/-- Definitional unfolding of `congruentNumberCurve` in terms of `WeierstrassCurve.shortCurve`. -/
theorem congruentNumberCurve_def (R : Type*) [CommRing R] (A : R) :
    congruentNumberCurve R A = WeierstrassCurve.shortCurve (-A ^ 2) 0 :=
  (rfl)

/-- The coefficient `a₁` of `congruentNumberCurve R A` is `0`. -/
@[simp high]
theorem congruentNumberCurve_a₁ (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).a₁ = 0 := by
  simp [congruentNumberCurve_def]

/-- The coefficient `a₂` of `congruentNumberCurve R A` is `0`. -/
@[simp high]
theorem congruentNumberCurve_a₂ (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).a₂ = 0 := by
  simp [congruentNumberCurve_def]

/-- The coefficient `a₃` of `congruentNumberCurve R A` is `0`. -/
@[simp high]
theorem congruentNumberCurve_a₃ (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).a₃ = 0 := by
  simp [congruentNumberCurve_def]

/-- The coefficient `a₄` of `congruentNumberCurve R A` is `-A ^ 2`. -/
@[simp]
theorem congruentNumberCurve_a₄ (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).a₄ = -A ^ 2 := by
  simp [congruentNumberCurve_def]

/-- The coefficient `a₆` of `congruentNumberCurve R A` is `0`. -/
@[simp]
theorem congruentNumberCurve_a₆ (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).a₆ = 0 := by
  simp [congruentNumberCurve_def]

/-- `congruentNumberCurve R A` is in short Weierstrass normal form. -/
instance instIsShortNFCongruentNumberCurve (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).IsShortNF :=
  WeierstrassCurve.instIsShortNFShortCurve (-A ^ 2) 0

/-- The discriminant of `congruentNumberCurve R A` is `64 * A ^ 6`. -/
@[simp high]
theorem Δ_congruentNumberCurve (R : Type*) [CommRing R] (A : R) :
    (congruentNumberCurve R A).Δ = 64 * A ^ 6 := by
  rw [congruentNumberCurve_def, WeierstrassCurve.Δ_of_isShortNF]
  simp only [WeierstrassCurve.shortCurve_a₄, WeierstrassCurve.shortCurve_a₆]
  ring

/-- Mapping `congruentNumberCurve R A` along a ring homomorphism sends `A` to `f A`. -/
@[simp]
theorem map_congruentNumberCurve {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : R) :
    (congruentNumberCurve R A).map f = congruentNumberCurve S (f A) := by
  simp [congruentNumberCurve_def]

/-- Base-changing `congruentNumberCurve R A` to an `R`-algebra `S` sends `A` to
`algebraMap R S A`. -/
@[simp]
theorem baseChange_congruentNumberCurve {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (A : R) :
    (congruentNumberCurve R A).baseChange S = congruentNumberCurve S (algebraMap R S A) :=
  map_congruentNumberCurve (algebraMap R S) A

/-- Negating `A` leaves `congruentNumberCurve R A` unchanged because only `A ^ 2` appears. -/
@[simp]
theorem congruentNumberCurve_neg (R : Type*) [CommRing R] (A : R) :
    congruentNumberCurve R (-A) = congruentNumberCurve R A := by
  simp [congruentNumberCurve_def]

/-- Affine points on `congruentNumberCurve R A` satisfy `y^2 = x^3 - A^2 * x`. -/
@[simp]
theorem equation_congruentNumberCurve_iff {R : Type*} [CommRing R] (A x y : R) :
    (congruentNumberCurve R A).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - A ^ 2 * x := by
  rw [congruentNumberCurve_def, WeierstrassCurve.shortCurve_equation_iff]
  constructor <;> intro h <;> linear_combination h

/-- On `congruentNumberCurve R A`, vertical reflection `negY x y` is `-y` (which `simp` also
reduces automatically via `WeierstrassCurve.Affine.negY`). -/
@[grind =]
theorem negY_congruentNumberCurve {R : Type*} [CommRing R] (A x y : R) :
    (congruentNumberCurve R A).toAffine.negY x y = -y := by
  simp

/-- Over a field of characteristic different from `2`, `congruentNumberCurve K A` is an elliptic
curve whenever `A ≠ 0`. -/
theorem isElliptic_congruentNumberCurve {K : Type*} [Field K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) : (congruentNumberCurve K A).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_congruentNumberCurve]
  have h64 : (64 : K) ≠ 0 := by
    have h2 : (2 : K) ^ 6 ≠ 0 := pow_ne_zero 6 (NeZero.ne (2 : K))
    norm_num at h2
    exact h2
  exact IsUnit.mk0 _ (mul_ne_zero h64 (pow_ne_zero 6 hA))

/-- Over a field of characteristic different from `2` with `A ≠ 0`, an affine point `(x, y)` on
`congruentNumberCurve K A` is nonsingular if and only if `y^2 = x^3 - A^2 * x`. -/
theorem nonsingular_congruentNumberCurve_iff {K : Type*} [Field K] [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) (x y : K) :
    (congruentNumberCurve K A).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - A ^ 2 * x := by
  have : (congruentNumberCurve K A).IsElliptic := isElliptic_congruentNumberCurve hA
  rw [← (congruentNumberCurve K A).toAffine.equation_iff_nonsingular,
    equation_congruentNumberCurve_iff]

/-! ### Explicit bijection `ψ : P(ℚ) ≃ C(ℚ)` -/

/-- The set `C(ℚ) = {(x, y, A) ∈ ℚ × ℚ* × ℤ* : y^2 = x^3 - A^2 x}` of affine rational points with
nonzero `y`-coordinate on congruent number curves indexed by nonzero integers `A`. -/
def curvePointSet : Set (ℚ × ℚ × ℤ) :=
  {p | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.2.1 ^ 2 = p.1 ^ 3 - (p.2.2 : ℚ) ^ 2 * p.1}

/-- Definitional unfolding of `curvePointSet`. -/
theorem curvePointSet_def :
    curvePointSet =
      {p : ℚ × ℚ × ℤ | p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.2.1 ^ 2 = p.1 ^ 3 - (p.2.2 : ℚ) ^ 2 * p.1} :=
  (rfl)

/-- Membership characterization for `curvePointSet`. -/
@[simp, grind =]
theorem mem_curvePointSet_iff {p : ℚ × ℚ × ℤ} :
    p ∈ curvePointSet ↔
      p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.2.1 ^ 2 = p.1 ^ 3 - (p.2.2 : ℚ) ^ 2 * p.1 :=
  Iff.rfl

/-- The set `P(ℚ) = {(a, b, c, A) ∈ ℚ^3 × ℤ* : a^2 + b^2 = c^2 ∧ a * b = 2 * A}` of rational
Pythagorean triples paired with their nonzero signed integer area `A = a * b / 2`. -/
def pythagoreanAreaSet : Set (ℚ × ℚ × ℚ × ℤ) :=
  {q | q.2.2.2 ≠ 0 ∧ q.1 ^ 2 + q.2.1 ^ 2 = q.2.2.1 ^ 2 ∧ q.1 * q.2.1 = 2 * (q.2.2.2 : ℚ)}

/-- Definitional unfolding of `pythagoreanAreaSet`. -/
theorem pythagoreanAreaSet_def :
    pythagoreanAreaSet =
      {q : ℚ × ℚ × ℚ × ℤ |
        q.2.2.2 ≠ 0 ∧ q.1 ^ 2 + q.2.1 ^ 2 = q.2.2.1 ^ 2 ∧ q.1 * q.2.1 = 2 * (q.2.2.2 : ℚ)} :=
  (rfl)

/-- Membership characterization for `pythagoreanAreaSet`. -/
@[simp, grind =]
theorem mem_pythagoreanAreaSet_iff {q : ℚ × ℚ × ℚ × ℤ} :
    q ∈ pythagoreanAreaSet ↔
      q.2.2.2 ≠ 0 ∧ q.1 ^ 2 + q.2.1 ^ 2 = q.2.2.1 ^ 2 ∧ q.1 * q.2.1 = 2 * (q.2.2.2 : ℚ) :=
  Iff.rfl

/-- For `(a, b, c, A) ∈ pythagoreanAreaSet`, the first coordinate `a` is nonzero. -/
theorem a_ne_zero_of_mem_pythagoreanAreaSet {a b c : ℚ} {A : ℤ}
    (hq : (a, b, c, A) ∈ pythagoreanAreaSet) : a ≠ 0 := by
  obtain ⟨hA, _, hab⟩ : A ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (A : ℚ) := hq
  have hAq : (2 : ℚ) * (A : ℚ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hA)
  exact left_ne_zero_of_mul (hab.symm ▸ hAq)

/-- For `(a, b, c, A) ∈ pythagoreanAreaSet`, the second coordinate `b` is nonzero. -/
theorem b_ne_zero_of_mem_pythagoreanAreaSet {a b c : ℚ} {A : ℤ}
    (hq : (a, b, c, A) ∈ pythagoreanAreaSet) : b ≠ 0 := by
  obtain ⟨hA, _, hab⟩ : A ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (A : ℚ) := hq
  have hAq : (2 : ℚ) * (A : ℚ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hA)
  exact right_ne_zero_of_mul (hab.symm ▸ hAq)

/-- For `(a, b, c, A) ∈ pythagoreanAreaSet`, the hypotenuse coordinate `c` is nonzero. -/
theorem c_ne_zero_of_mem_pythagoreanAreaSet {a b c : ℚ} {A : ℤ}
    (hq : (a, b, c, A) ∈ pythagoreanAreaSet) : c ≠ 0 := by
  have ha : a ≠ 0 := a_ne_zero_of_mem_pythagoreanAreaSet hq
  obtain ⟨_, hpyth, _⟩ : A ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (A : ℚ) := hq
  intro hc
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  rw [hc] at hpyth
  linarith

/-- For `(a, b, c, A) ∈ pythagoreanAreaSet`, `b + c ≠ 0`. -/
theorem add_ne_zero_of_mem_pythagoreanAreaSet {a b c : ℚ} {A : ℤ}
    (hq : (a, b, c, A) ∈ pythagoreanAreaSet) : b + c ≠ 0 := by
  have ha : a ≠ 0 := a_ne_zero_of_mem_pythagoreanAreaSet hq
  obtain ⟨_, hpyth, _⟩ : A ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (A : ℚ) := hq
  intro hbc
  have hc : c = -b := by linarith
  rw [hc] at hpyth
  have ha2 : a ^ 2 = 0 := by linarith
  exact ha (sq_eq_zero_iff.mp ha2)

/-- For `(x, y, A) ∈ curvePointSet`, the `x`-coordinate is nonzero. -/
theorem x_ne_zero_of_mem_curvePointSet {x y : ℚ} {A : ℤ}
    (hp : (x, y, A) ∈ curvePointSet) : x ≠ 0 := by
  obtain ⟨hy, _, heq⟩ : y ≠ 0 ∧ A ≠ 0 ∧ y ^ 2 = x ^ 3 - (A : ℚ) ^ 2 * x := hp
  intro hx
  rw [hx] at heq
  have hy2 : y ^ 2 = 0 := by linarith
  exact hy (sq_eq_zero_iff.mp hy2)

/-- For `(x, y, A) ∈ curvePointSet`, the `y`-coordinate is nonzero. -/
theorem y_ne_zero_of_mem_curvePointSet {x y : ℚ} {A : ℤ}
    (hp : (x, y, A) ∈ curvePointSet) : y ≠ 0 :=
  hp.1

/-- For `(x, y, A) ∈ curvePointSet`, `x^2 - A^2 ≠ 0`. -/
theorem sq_sub_sq_ne_zero_of_mem_curvePointSet {x y : ℚ} {A : ℤ}
    (hp : (x, y, A) ∈ curvePointSet) : x ^ 2 - (A : ℚ) ^ 2 ≠ 0 := by
  obtain ⟨hy, _, heq⟩ : y ≠ 0 ∧ A ≠ 0 ∧ y ^ 2 = x ^ 3 - (A : ℚ) ^ 2 * x := hp
  intro hsub
  have hy2 : y ^ 2 = 0 := by linear_combination heq + x * hsub
  exact hy (sq_eq_zero_iff.mp hy2)

/-- The forward correspondence `ψ : P(ℚ) → C(ℚ)` sending `(a, b, c, A)` to
`(A (b + c) / a, 2 A^2 (b + c) / a^2, A)`. -/
def psiMap (q : ℚ × ℚ × ℚ × ℤ) : ℚ × ℚ × ℤ :=
  ((q.2.2.2 : ℚ) * (q.2.1 + q.2.2.1) / q.1,
   2 * (q.2.2.2 : ℚ) ^ 2 * (q.2.1 + q.2.2.1) / q.1 ^ 2,
   q.2.2.2)

/-- Definitional unfolding of `psiMap`. -/
theorem psiMap_def (q : ℚ × ℚ × ℚ × ℤ) :
    psiMap q =
      ((q.2.2.2 : ℚ) * (q.2.1 + q.2.2.1) / q.1,
       2 * (q.2.2.2 : ℚ) ^ 2 * (q.2.1 + q.2.2.1) / q.1 ^ 2,
       q.2.2.2) :=
  (rfl)

/-- Evaluation of `psiMap` on an explicit quadruple `(a, b, c, A)`. -/
@[simp, grind =]
theorem psiMap_mk (a b c : ℚ) (A : ℤ) :
    psiMap (a, b, c, A) =
      ((A : ℚ) * (b + c) / a, 2 * (A : ℚ) ^ 2 * (b + c) / a ^ 2, A) :=
  (rfl)

/-- The inverse correspondence `ψ⁻¹ : C(ℚ) → P(ℚ)` sending `(x, y, A)` to
`(2 x A / y, (x^2 - A^2) / y, (x^2 + A^2) / y, A)`. -/
def psiInvMap (p : ℚ × ℚ × ℤ) : ℚ × ℚ × ℚ × ℤ :=
  (2 * p.1 * (p.2.2 : ℚ) / p.2.1,
   (p.1 ^ 2 - (p.2.2 : ℚ) ^ 2) / p.2.1,
   (p.1 ^ 2 + (p.2.2 : ℚ) ^ 2) / p.2.1,
   p.2.2)

/-- Definitional unfolding of `psiInvMap`. -/
theorem psiInvMap_def (p : ℚ × ℚ × ℤ) :
    psiInvMap p =
      (2 * p.1 * (p.2.2 : ℚ) / p.2.1,
       (p.1 ^ 2 - (p.2.2 : ℚ) ^ 2) / p.2.1,
       (p.1 ^ 2 + (p.2.2 : ℚ) ^ 2) / p.2.1,
       p.2.2) :=
  (rfl)

/-- Evaluation of `psiInvMap` on an explicit triple `(x, y, A)`. -/
@[simp, grind =]
theorem psiInvMap_mk (x y : ℚ) (A : ℤ) :
    psiInvMap (x, y, A) =
      (2 * x * (A : ℚ) / y, (x ^ 2 - (A : ℚ) ^ 2) / y, (x ^ 2 + (A : ℚ) ^ 2) / y, A) :=
  (rfl)

/-- `psiMap` maps `pythagoreanAreaSet` into `curvePointSet`. -/
theorem psiMap_mem_curvePointSet {q : ℚ × ℚ × ℚ × ℤ} (hq : q ∈ pythagoreanAreaSet) :
    psiMap q ∈ curvePointSet := by
  rcases q with ⟨a, b, c, A⟩
  have ha : a ≠ 0 := a_ne_zero_of_mem_pythagoreanAreaSet hq
  have hbc : b + c ≠ 0 := add_ne_zero_of_mem_pythagoreanAreaSet hq
  obtain ⟨hA, hpyth, hab⟩ : A ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (A : ℚ) := hq
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have hA_eq : (A : ℚ) = a * b / 2 := by linarith
  rw [psiMap_mk, mem_curvePointSet_iff]
  refine ⟨?_, hA, ?_⟩
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hAq)) hbc)
      (pow_ne_zero 2 ha)
  · dsimp only
    rw [hA_eq]
    have hx : a * b / 2 * (b + c) / a = b * (b + c) / 2 := by field_simp
    have hy : 2 * (a * b / 2) ^ 2 * (b + c) / a ^ 2 = b ^ 2 * (b + c) / 2 := by field_simp
    rw [hx, hy]
    linear_combination (b ^ 3 * (b + c) / 8) * hpyth

/-- `psiInvMap` maps `curvePointSet` into `pythagoreanAreaSet`. -/
theorem psiInvMap_mem_pythagoreanAreaSet {p : ℚ × ℚ × ℤ} (hp : p ∈ curvePointSet) :
    psiInvMap p ∈ pythagoreanAreaSet := by
  rcases p with ⟨x, y, A⟩
  obtain ⟨hy, hA, heq⟩ : y ≠ 0 ∧ A ≠ 0 ∧ y ^ 2 = x ^ 3 - (A : ℚ) ^ 2 * x := hp
  rw [psiInvMap_mk, mem_pythagoreanAreaSet_iff]
  dsimp only
  refine ⟨hA, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    rw [heq]
    ring

/-- `psiInvMap` is a left inverse to `psiMap` on `pythagoreanAreaSet`. -/
theorem psiInvMap_psiMap {q : ℚ × ℚ × ℚ × ℤ} (hq : q ∈ pythagoreanAreaSet) :
    psiInvMap (psiMap q) = q := by
  rcases q with ⟨a, b, c, A⟩
  have ha : a ≠ 0 := a_ne_zero_of_mem_pythagoreanAreaSet hq
  have hb : b ≠ 0 := b_ne_zero_of_mem_pythagoreanAreaSet hq
  have hbc : b + c ≠ 0 := add_ne_zero_of_mem_pythagoreanAreaSet hq
  obtain ⟨_, hpyth, hab⟩ : A ≠ 0 ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (A : ℚ) := hq
  have hA_eq : (A : ℚ) = a * b / 2 := by linarith
  have ha2 : a ^ 2 = c ^ 2 - b ^ 2 := by linarith
  have hy_ne : b ^ 2 * (b + c) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) hbc) two_ne_zero
  rw [psiMap_mk, hA_eq]
  have hx : a * b / 2 * (b + c) / a = b * (b + c) / 2 := by field_simp
  have hy : 2 * (a * b / 2) ^ 2 * (b + c) / a ^ 2 = b ^ 2 * (b + c) / 2 := by field_simp
  rw [hx, hy, psiInvMap_mk, hA_eq]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · field_simp
  · field_simp
    rw [ha2]
    ring
  · field_simp
    rw [ha2]
    ring

/-- `psiInvMap` is a right inverse to `psiMap` on `curvePointSet`. -/
theorem psiMap_psiInvMap {p : ℚ × ℚ × ℤ} (hp : p ∈ curvePointSet) :
    psiMap (psiInvMap p) = p := by
  rcases p with ⟨x, y, A⟩
  have hx : x ≠ 0 := x_ne_zero_of_mem_curvePointSet hp
  obtain ⟨hy, hA, _⟩ : y ≠ 0 ∧ A ≠ 0 ∧ y ^ 2 = x ^ 3 - (A : ℚ) ^ 2 * x := hp
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA
  have ha_ne : 2 * x * (A : ℚ) / y ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) hAq) hy
  rw [psiInvMap_mk, psiMap_mk]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · field_simp
    ring
  · field_simp
    ring

/-- `psiMap` restricts to a bijection between `pythagoreanAreaSet` and `curvePointSet`. -/
theorem bijOn_psiMap : Set.BijOn psiMap pythagoreanAreaSet curvePointSet := by
  refine ⟨fun _ hq => psiMap_mem_curvePointSet hq, ?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ h
    rw [← psiInvMap_psiMap hq₁, ← psiInvMap_psiMap hq₂, h]
  · intro p hp
    exact ⟨psiInvMap p, psiInvMap_mem_pythagoreanAreaSet hp, psiMap_psiInvMap hp⟩

/-- The explicit equivalence `ψ : P(ℚ) ≃ C(ℚ)` between `pythagoreanAreaSet` and `curvePointSet`. -/
def psiEquiv : pythagoreanAreaSet ≃ curvePointSet where
  toFun q := ⟨psiMap q.1, psiMap_mem_curvePointSet q.2⟩
  invFun p := ⟨psiInvMap p.1, psiInvMap_mem_pythagoreanAreaSet p.2⟩
  left_inv q := Subtype.ext (psiInvMap_psiMap q.2)
  right_inv p := Subtype.ext (psiMap_psiInvMap p.2)

/-- Coercing `psiEquiv q` gives `psiMap q.1`. -/
@[simp]
theorem psiEquiv_apply (q : pythagoreanAreaSet) :
    (psiEquiv q : ℚ × ℚ × ℤ) = psiMap q.1 :=
  (rfl)

/-- Coercing `psiEquiv.symm p` gives `psiInvMap p.1`. -/
@[simp]
theorem psiEquiv_symm_apply (p : curvePointSet) :
    (psiEquiv.symm p : ℚ × ℚ × ℚ × ℤ) = psiInvMap p.1 :=
  (rfl)

/-- Curve criterion for congruent numbers: a positive integer `A` is congruent if and only if
`C_A : y^2 = x^3 - A^2 x` admits a rational solution `(x₀, y₀)` with `y₀ ≠ 0`. -/
theorem isCongruentNumber_iff_exists_curve_point {A : ℤ} (hA : 0 < A) :
    IsCongruentNumber A ↔
      ∃ x₀ y₀ : ℚ, (congruentNumberCurve ℚ (A : ℚ)).toAffine.Equation x₀ y₀ ∧ y₀ ≠ 0 := by
  rw [isCongruentNumber_iff_exists_rat_pythagorean]
  have hA_ne : A ≠ 0 := hA.ne'
  constructor
  · rintro ⟨_, a, b, c, hpyth, _, harea⟩
    have hq : (a, b, c, A) ∈ pythagoreanAreaSet :=
      ⟨hA_ne, hpyth, by linarith⟩
    have hp := psiMap_mem_curvePointSet hq
    refine ⟨(psiMap (a, b, c, A)).1, (psiMap (a, b, c, A)).2.1, ?_, hp.1⟩
    rw [equation_congruentNumberCurve_iff]
    exact hp.2.2
  · rintro ⟨x₀, y₀, heq, hy₀⟩
    rw [equation_congruentNumberCurve_iff] at heq
    have hp : (x₀, y₀, A) ∈ curvePointSet := ⟨hy₀, hA_ne, heq⟩
    have hq := psiInvMap_mem_pythagoreanAreaSet hp
    have hab_ne : (psiInvMap (x₀, y₀, A)).1 * (psiInvMap (x₀, y₀, A)).2.1 ≠ 0 :=
      mul_ne_zero (a_ne_zero_of_mem_pythagoreanAreaSet hq)
        (b_ne_zero_of_mem_pythagoreanAreaSet hq)
    refine ⟨hA, (psiInvMap (x₀, y₀, A)).1, (psiInvMap (x₀, y₀, A)).2.1,
      (psiInvMap (x₀, y₀, A)).2.2.1, hq.2.1, hab_ne, ?_⟩
    have hab := hq.2.2
    simp only [psiInvMap_mk] at hab ⊢
    linarith

/-- Point criterion for congruent numbers: a positive integer `A` is congruent if and only if
`congruentNumberCurve ℚ (A : ℚ)` has an affine rational point with nonzero `y`-coordinate. -/
theorem isCongruentNumber_iff_exists_affinePoint {A : ℤ} (hA : 0 < A) :
    IsCongruentNumber A ↔
      ∃ P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point, P.yCoord ≠ 0 := by
  rw [isCongruentNumber_iff_exists_curve_point hA]
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA.ne'
  constructor
  · rintro ⟨x₀, y₀, heq, hy₀⟩
    have hns : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Nonsingular x₀ y₀ := by
      rwa [nonsingular_congruentNumberCurve_iff hAq, ← equation_congruentNumberCurve_iff]
    exact ⟨.some x₀ y₀ hns, by simpa using hy₀⟩
  · rintro ⟨P, hPy⟩
    have hP0 : P ≠ 0 := by
      intro h0
      rw [h0, WeierstrassCurve.Affine.Point.yCoord_zero] at hPy
      exact hPy rfl
    exact ⟨P.xCoord, P.yCoord, (P.nonsingular_coords hP0).1, hPy⟩

/-! ### Point-triple bridge (`tripleToPoint` and `pointToTriple`) -/

/-- For a rational Pythagorean `A`-triple `(a, b, c)`, the identity
`2 * A^2 * (b + c) / a^2 = b^2 * (b + c) / 2` holds regardless of the sign of `a * b`. -/
theorem two_mul_sq_mul_add_div_sq {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    2 * (A : ℚ) ^ 2 * (b + c) / a ^ 2 = b ^ 2 * (b + c) / 2 := by
  have ha : a ≠ 0 := ht.a_ne_zero
  have hsq := ht.sq_mul_sq_eq
  field_simp
  linear_combination -(b + c) * hsq

/-- For a rational Pythagorean `A`-triple `(a, b, c)`, `(b * (b + c) / 2, b^2 * (b + c) / 2)` is a
nonsingular affine point on `congruentNumberCurve ℚ (A : ℚ)`. -/
theorem nonsingular_tripleToPoint_coords {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) :
    (congruentNumberCurve ℚ (A : ℚ)).toAffine.Nonsingular
      (b * (b + c) / 2) (b ^ 2 * (b + c) / 2) := by
  have hAq : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht.pos.ne'
  rw [nonsingular_congruentNumberCurve_iff hAq]
  linear_combination
    (-(b + c) * b / 8) * ht.sq_mul_sq_eq + (b ^ 3 * (b + c) / 8) * ht.sq_add_sq

/-- The affine rational point `(b * (b + c) / 2, b^2 * (b + c) / 2)` on
`congruentNumberCurve ℚ (A : ℚ)` associated to a rational Pythagorean `A`-triple `(a, b, c)`. -/
def tripleToPoint {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point :=
  .some (b * (b + c) / 2) (b ^ 2 * (b + c) / 2) (nonsingular_tripleToPoint_coords ht)

/-- Definitional unfolding of `tripleToPoint`. -/
theorem tripleToPoint_def {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    tripleToPoint ht =
      .some (b * (b + c) / 2) (b ^ 2 * (b + c) / 2) (nonsingular_tripleToPoint_coords ht) :=
  (rfl)

/-- The `x`-coordinate of `tripleToPoint ht` is `b * (b + c) / 2`. -/
@[simp, grind =]
theorem xCoord_tripleToPoint {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    (tripleToPoint ht).xCoord = b * (b + c) / 2 := by
  simp [tripleToPoint_def]

/-- The `y`-coordinate of `tripleToPoint ht` is `b^2 * (b + c) / 2`. -/
@[simp, grind =]
theorem yCoord_tripleToPoint {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    (tripleToPoint ht).yCoord = b ^ 2 * (b + c) / 2 := by
  simp [tripleToPoint_def]

/-- `tripleToPoint ht` is never the point at infinity `0`. -/
@[simp]
theorem tripleToPoint_ne_zero {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    tripleToPoint ht ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The `x`-coordinate of `tripleToPoint ht` is nonzero. -/
theorem xCoord_tripleToPoint_ne_zero {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    (tripleToPoint ht).xCoord ≠ 0 := by
  rw [xCoord_tripleToPoint]
  exact div_ne_zero (mul_ne_zero ht.b_ne_zero ht.add_ne_zero) two_ne_zero

/-- The `y`-coordinate of `tripleToPoint ht` is nonzero. -/
theorem yCoord_tripleToPoint_ne_zero {A : ℤ} {a b c : ℚ} (ht : IsRatPythagoreanTriple A a b c) :
    (tripleToPoint ht).yCoord ≠ 0 := by
  rw [yCoord_tripleToPoint]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ht.b_ne_zero) ht.add_ne_zero) two_ne_zero

/-- Uniform `ψ`-formula for `(tripleToPoint ht).xCoord` using the signed area `a * b / 2`. -/
theorem xCoord_tripleToPoint_eq_area_div {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) :
    (tripleToPoint ht).xCoord = (a * b / 2) * (b + c) / a := by
  have ha : a ≠ 0 := ht.a_ne_zero
  rw [xCoord_tripleToPoint]
  field_simp

/-- Uniform `ψ`-formula for `(tripleToPoint ht).yCoord` in terms of `A^2`:
`(tripleToPoint ht).yCoord = 2 * A^2 * (b + c) / a^2` regardless of the sign of `a * b`. -/
theorem yCoord_tripleToPoint_eq_two_mul_sq_div {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) :
    (tripleToPoint ht).yCoord = 2 * (A : ℚ) ^ 2 * (b + c) / a ^ 2 := by
  rw [yCoord_tripleToPoint, two_mul_sq_mul_add_div_sq ht]

/-- When `a * b = 2 * A`, `(tripleToPoint ht).xCoord` agrees with `(psiMap (a, b, c, A)).1`. -/
theorem xCoord_tripleToPoint_of_mul_eq {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) (hab : a * b = 2 * (A : ℚ)) :
    (tripleToPoint ht).xCoord = (psiMap (a, b, c, A)).1 := by
  have ha : a ≠ 0 := ht.a_ne_zero
  rw [xCoord_tripleToPoint, psiMap_mk]
  field_simp
  linear_combination (b + c) * hab

/-- When `a * b = 2 * A`, `(tripleToPoint ht).yCoord` agrees with `(psiMap (a, b, c, A)).2.1`. -/
theorem yCoord_tripleToPoint_of_mul_eq {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) (_hab : a * b = 2 * (A : ℚ)) :
    (tripleToPoint ht).yCoord = (psiMap (a, b, c, A)).2.1 :=
  yCoord_tripleToPoint_eq_two_mul_sq_div ht

/-- When `a * b = -(2 * A)`, `(tripleToPoint ht).xCoord` agrees with `(psiMap (a, b, c, -A)).1`. -/
theorem xCoord_tripleToPoint_of_mul_eq_neg {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) (hab : a * b = -(2 * (A : ℚ))) :
    (tripleToPoint ht).xCoord = (psiMap (a, b, c, -A)).1 := by
  have ha : a ≠ 0 := ht.a_ne_zero
  rw [xCoord_tripleToPoint, psiMap_mk, Int.cast_neg]
  field_simp
  linear_combination (b + c) * hab

/-- When `a * b = -(2 * A)`, `(tripleToPoint ht).yCoord` agrees with
`(psiMap (a, b, c, -A)).2.1`. -/
theorem yCoord_tripleToPoint_of_mul_eq_neg {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) (_hab : a * b = -(2 * (A : ℚ))) :
    (tripleToPoint ht).yCoord = (psiMap (a, b, c, -A)).2.1 := by
  rw [psiMap_mk, Int.cast_neg, neg_sq]
  exact yCoord_tripleToPoint_eq_two_mul_sq_div ht

/-- Extracts the rational triple `(a, b, c)` from an affine rational point `P` on
`congruentNumberCurve ℚ (A : ℚ)` via `psiInvMap (P.xCoord, P.yCoord, A)`. -/
def pointToTriple {A : ℤ} (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) : ℚ × ℚ × ℚ :=
  let q := psiInvMap (P.xCoord, P.yCoord, A)
  (q.1, q.2.1, q.2.2.1)

/-- Definitional unfolding of `pointToTriple`. -/
theorem pointToTriple_def {A : ℤ} (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    pointToTriple P =
      let q := psiInvMap (P.xCoord, P.yCoord, A)
      (q.1, q.2.1, q.2.2.1) :=
  (rfl)

/-- First coordinate of `pointToTriple P`. -/
@[simp, grind =]
theorem fst_pointToTriple {A : ℤ} (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    (pointToTriple P).1 = 2 * P.xCoord * (A : ℚ) / P.yCoord :=
  (rfl)

/-- Second coordinate of `pointToTriple P`. -/
@[simp, grind =]
theorem snd_fst_pointToTriple {A : ℤ} (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    (pointToTriple P).2.1 = (P.xCoord ^ 2 - (A : ℚ) ^ 2) / P.yCoord :=
  (rfl)

/-- Third coordinate of `pointToTriple P`. -/
@[simp, grind =]
theorem snd_snd_pointToTriple {A : ℤ} (P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point) :
    (pointToTriple P).2.2 = (P.xCoord ^ 2 + (A : ℚ) ^ 2) / P.yCoord :=
  (rfl)

/-- For `A ≠ 0` and an affine point `P` on `C_A(ℚ)` with `P.yCoord ≠ 0`,
`(P.xCoord, P.yCoord, A)` belongs to `curvePointSet`. -/
theorem coords_mem_curvePointSet {A : ℤ} (hA : A ≠ 0)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hP : P.yCoord ≠ 0) :
    (P.xCoord, P.yCoord, A) ∈ curvePointSet := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, WeierstrassCurve.Affine.Point.yCoord_zero] at hP
    exact hP rfl
  have heq := (equation_congruentNumberCurve_iff (A : ℚ) P.xCoord P.yCoord).mp
    (P.nonsingular_coords hP0).1
  exact ⟨hP, hA, heq⟩

/-- For `A ≠ 0` and `P.yCoord ≠ 0`, `pointToTriple P` paired with `A` lies in
`pythagoreanAreaSet`. -/
theorem pointToTriple_mem_pythagoreanAreaSet {A : ℤ} (hA : A ≠ 0)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hP : P.yCoord ≠ 0) :
    ((pointToTriple P).1, (pointToTriple P).2.1, (pointToTriple P).2.2, A) ∈ pythagoreanAreaSet :=
  psiInvMap_mem_pythagoreanAreaSet (coords_mem_curvePointSet hA hP)

/-- For `0 < A` and an affine point `P` on `C_A(ℚ)` with `P.yCoord ≠ 0`, `pointToTriple P` is a
rational Pythagorean `A`-triple. -/
theorem isRatPythagoreanTriple_pointToTriple {A : ℤ} (hA : 0 < A)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hP : P.yCoord ≠ 0) :
    IsRatPythagoreanTriple A (pointToTriple P).1 (pointToTriple P).2.1 (pointToTriple P).2.2 := by
  have hq := pointToTriple_mem_pythagoreanAreaSet hA.ne' hP
  refine ⟨hA, a_ne_zero_of_mem_pythagoreanAreaSet hq, b_ne_zero_of_mem_pythagoreanAreaSet hq,
    c_ne_zero_of_mem_pythagoreanAreaSet hq, hq.2.1, ?_⟩
  have hab : (pointToTriple P).1 * (pointToTriple P).2.1 / 2 = (A : ℚ) := by
    have hmul : (pointToTriple P).1 * (pointToTriple P).2.1 = 2 * (A : ℚ) := hq.2.2
    linarith
  rw [hab, abs_of_pos (Int.cast_pos.mpr hA)]

/-- Reconstructing the affine point from `pointToTriple P` recovers `P` whenever `0 < A` and
`P.yCoord ≠ 0`. -/
@[simp]
theorem tripleToPoint_pointToTriple {A : ℤ} (hA : 0 < A)
    {P : (congruentNumberCurve ℚ (A : ℚ)).toAffine.Point} (hP : P.yCoord ≠ 0) :
    tripleToPoint (isRatPythagoreanTriple_pointToTriple hA hP) = P := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, WeierstrassCurve.Affine.Point.yCoord_zero] at hP
    exact hP rfl
  have hp := coords_mem_curvePointSet hA.ne' hP
  have hq := pointToTriple_mem_pythagoreanAreaSet hA.ne' hP
  have hinv := psiMap_psiInvMap hp
  have hx : (tripleToPoint (isRatPythagoreanTriple_pointToTriple hA hP)).xCoord = P.xCoord := by
    rw [xCoord_tripleToPoint_of_mul_eq _ hq.2.2]
    exact congrArg Prod.fst hinv
  have hy : (tripleToPoint (isRatPythagoreanTriple_pointToTriple hA hP)).yCoord = P.yCoord := by
    rw [yCoord_tripleToPoint_of_mul_eq _ hq.2.2]
    exact congrArg (fun t => t.2.1) hinv
  exact WeierstrassCurve.Affine.Point.eq_of_coords (tripleToPoint_ne_zero _) hP0 hx hy

/-- Conversely, when `a * b = 2 * A`, `pointToTriple (tripleToPoint ht)` recovers `(a, b, c)`. -/
theorem pointToTriple_tripleToPoint_of_mul_eq {A : ℤ} {a b c : ℚ}
    (ht : IsRatPythagoreanTriple A a b c) (hab : a * b = 2 * (A : ℚ)) :
    pointToTriple (tripleToPoint ht) = (a, b, c) := by
  have hq : (a, b, c, A) ∈ pythagoreanAreaSet := ⟨ht.pos.ne', ht.sq_add_sq, hab⟩
  have hpsi : ((tripleToPoint ht).xCoord, (tripleToPoint ht).yCoord, A) = psiMap (a, b, c, A) :=
    Prod.ext (xCoord_tripleToPoint_of_mul_eq ht hab)
      (Prod.ext (yCoord_tripleToPoint_of_mul_eq ht hab) rfl)
  have hinv := psiInvMap_psiMap hq
  rw [pointToTriple_def, hpsi, hinv]

end Papers.arxiv_1803_09604
