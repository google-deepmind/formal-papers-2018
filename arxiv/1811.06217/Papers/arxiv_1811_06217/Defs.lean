module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Won Bae, Arpita Baral, Priya Ranjan
   Sinha Mahapatra, "Maximum-Width Empty Square and Rectangular Annulus", arXiv:1811.06217,
   https://arxiv.org/abs/1811.06217. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

public import Papers.arxiv_1811_06217.RectDefs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric Definitions for Empty Square and Rectangular Annuli

This module formalizes Section 2 (`sec:problemdef`) of Sang Won Bae, Arpita Baral, and
Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"*
(`arXiv:1811.06217`).

## Main definitions

* `Square`, `SquareAnnulus`: axis-parallel squares and concentric square annuli in `ℝ × ℝ`,
  using the canonical Mathlib `L∞` distance `dist p c = max |p.1 - c.1| |p.2 - c.2|`.
* `AxisStrip`, `Quadrant`, `AxisLCorridor`, `ExtSquareAnnulus`: axis-parallel empty strips,
  L-shaped corridors, and extended square annuli allowing outer sides at infinity.
* `Rect`, `RectAnnulus`, `ExtRect`, `ExtRectAnnulus`: finite and extended axis-parallel
  rectangles and rectangular annuli (including uniformity and side-anchoring predicates).
* `IsMaxWidthSquareAnnulus`, `IsMaxWidthRectAnnulus`: optimality predicates for MaxESA and MaxERA.

## Main results

* `AxisStrip.exists_finite_squareAnnulus`, `AxisLCorridor.exists_finite_squareAnnulus`,
  `ExtSquareAnnulus.exists_finite_squareAnnulus`: every valid empty extended square annulus
  is realized by a finite valid empty `SquareAnnulus` of the exact same width.
* `ExtRectAnnulus.exists_finite_rectAnnulus`: every valid empty extended rectangular annulus
  is realized by a finite valid empty `RectAnnulus` of the exact same width.
* `SquareAnnulus.width_le_diam`, `RectAnnulus.width_le_diam`: upper bounds on valid widths.
* `exists_pos_width_squareAnnulus`, `exists_pos_width_rectAnnulus`: for `2 ≤ P.card`,
  strictly positive valid empty square and rectangular annuli exist.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Helper lemma for `L∞` distance on `ℝ × ℝ` -/
/-! ### Axis-parallel squares and square annuli -/

/-- An axis-parallel square in `ℝ²` specified by its center and nonnegative radius
(half its side length). -/
@[ext]
structure Square where
  /-- Center of the square. -/
  center : ℝ × ℝ
  /-- Radius (half side length) of the square. -/
  radius : ℝ
  /-- The radius is nonnegative. -/
  radius_nonneg : 0 ≤ radius

namespace Square

/-- The closed square `{p | ‖p - c‖∞ ≤ r}`. -/
@[expose] def closedSet (S : Square) : Set (ℝ × ℝ) :=
  {p | dist p S.center ≤ S.radius}

/-- The open interior `{p | ‖p - c‖∞ < r}` of the square. -/
@[expose] def openSet (S : Square) : Set (ℝ × ℝ) :=
  {p | dist p S.center < S.radius}

/-- Closed top side of the square (including endpoints). -/
@[expose] def topSide (S : Square) : Set (ℝ × ℝ) :=
  {p | p.2 = S.center.2 + S.radius ∧ |p.1 - S.center.1| ≤ S.radius}

/-- Closed bottom side of the square (including endpoints). -/
@[expose] def bottomSide (S : Square) : Set (ℝ × ℝ) :=
  {p | p.2 = S.center.2 - S.radius ∧ |p.1 - S.center.1| ≤ S.radius}

/-- Closed left side of the square (including endpoints). -/
@[expose] def leftSide (S : Square) : Set (ℝ × ℝ) :=
  {p | p.1 = S.center.1 - S.radius ∧ |p.2 - S.center.2| ≤ S.radius}

/-- Closed right side of the square (including endpoints). -/
@[expose] def rightSide (S : Square) : Set (ℝ × ℝ) :=
  {p | p.1 = S.center.1 + S.radius ∧ |p.2 - S.center.2| ≤ S.radius}

/-- Membership in `S.closedSet` in terms of coordinates. -/
theorem mem_closedSet_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.closedSet ↔ |p.1 - S.center.1| ≤ S.radius ∧ |p.2 - S.center.2| ≤ S.radius := by
  simp only [closedSet, Set.mem_ofPred_eq, dist_prod_eq_max_abs, max_le_iff]

/-- Membership in `S.openSet` in terms of coordinates. -/
theorem mem_openSet_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.openSet ↔ |p.1 - S.center.1| < S.radius ∧ |p.2 - S.center.2| < S.radius := by
  simp only [openSet, Set.mem_ofPred_eq, dist_prod_eq_max_abs, max_lt_iff]

/-- Every point in the open square lies in the closed square. -/
theorem openSet_subset_closedSet (S : Square) : S.openSet ⊆ S.closedSet :=
  fun _ hp => le_of_lt (show dist _ _ < _ from hp)

/-- Membership on the boundary of `S` (in `closedSet \ openSet`) means lying on one of
its four closed sides. -/
theorem mem_boundary_iff {S : Square} {p : ℝ × ℝ} :
    (p ∈ S.closedSet ∧ p ∉ S.openSet) ↔
      p ∈ S.topSide ∨ p ∈ S.bottomSide ∨ p ∈ S.leftSide ∨ p ∈ S.rightSide := by
  simp only [mem_closedSet_iff, mem_openSet_iff, topSide, bottomSide, leftSide, rightSide,
    Set.mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨hx, hy⟩, hgx | hgy⟩
    · have hxeq : |p.1 - S.center.1| = S.radius := le_antisymm hx hgx
      rcases eq_or_eq_neg_of_abs_eq hxeq with hpos | hneg
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hy⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hy⟩))
    · have hyeq : |p.2 - S.center.2| = S.radius := le_antisymm hy hgy
      rcases eq_or_eq_neg_of_abs_eq hyeq with hpos | hneg
      · exact Or.inl ⟨by linarith, hx⟩
      · exact Or.inr (Or.inl ⟨by linarith, hx⟩)
  · rintro (⟨hy, hx⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    · have h1 : p.2 - S.center.2 = S.radius := by linarith
      rw [h1, abs_of_nonneg S.radius_nonneg]
      exact ⟨⟨hx, le_rfl⟩, Or.inr le_rfl⟩
    · have h1 : p.2 - S.center.2 = -S.radius := by linarith
      rw [h1, abs_neg, abs_of_nonneg S.radius_nonneg]
      exact ⟨⟨hx, le_rfl⟩, Or.inr le_rfl⟩
    · have h1 : p.1 - S.center.1 = -S.radius := by linarith
      rw [h1, abs_neg, abs_of_nonneg S.radius_nonneg]
      exact ⟨⟨le_rfl, hy⟩, Or.inl le_rfl⟩
    · have h1 : p.1 - S.center.1 = S.radius := by linarith
      rw [h1, abs_of_nonneg S.radius_nonneg]
      exact ⟨⟨le_rfl, hy⟩, Or.inl le_rfl⟩

/-- A square has a point of `P` on at least one of its four sides. -/
@[expose] def HasBoundaryPoint (S : Square) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ p ∈ P, p ∈ S.topSide ∨ p ∈ S.bottomSide ∨ p ∈ S.leftSide ∨ p ∈ S.rightSide

end Square

/-- A finite concentric axis-parallel square annulus in `ℝ²`. -/
@[ext]
structure SquareAnnulus where
  /-- Common center of the outer and inner squares. -/
  center : ℝ × ℝ
  /-- Radius of the inner square. -/
  innerRadius : ℝ
  /-- Radius of the outer square. -/
  outerRadius : ℝ
  /-- The inner radius is nonnegative. -/
  innerRadius_nonneg : 0 ≤ innerRadius
  /-- The inner square is contained in the outer square. -/
  inner_le_outer : innerRadius ≤ outerRadius

namespace SquareAnnulus

/-- The outer square of the annulus. -/
@[expose] def outerSquare (A : SquareAnnulus) : Square :=
  ⟨A.center, A.outerRadius, le_trans A.innerRadius_nonneg A.inner_le_outer⟩

/-- The inner square of the annulus. -/
@[expose] def innerSquare (A : SquareAnnulus) : Square :=
  ⟨A.center, A.innerRadius, A.innerRadius_nonneg⟩

/-- The width of a square annulus: difference of outer and inner radii. -/
@[expose] def width (A : SquareAnnulus) : ℝ :=
  A.outerRadius - A.innerRadius

/-- The width of a square annulus is nonnegative. -/
theorem width_nonneg (A : SquareAnnulus) : 0 ≤ A.width :=
  sub_nonneg.mpr A.inner_le_outer

/-- A square annulus is empty of `P` if no point of `P` lies strictly inside its outer square
and outside its closed inner square. -/
@[expose] def IsEmpty (A : SquareAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, p ∈ A.outerSquare.openSet → p ∈ A.innerSquare.closedSet

/-- A square annulus is valid for `P` if both `P_in = P ∩ S'` and `P_out = P \ S'` are
nonempty. -/
@[expose] def IsValid (A : SquareAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.innerSquare.closedSet) ∧ (∃ p ∈ P, p ∉ A.innerSquare.closedSet)

/-- Combined validity and emptiness predicate for a square annulus. -/
@[expose] def IsValidEmpty (A : SquareAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  A.IsEmpty P ∧ A.IsValid P

/-- Optimality predicate for the MaxESA problem: `A` is a valid empty square annulus of
maximum width for `P`. -/
@[expose] def IsMaxWidth (A : SquareAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  A.IsValidEmpty P ∧ ∀ B : SquareAnnulus, B.IsValidEmpty P → B.width ≤ A.width

/-- Every valid empty square annulus has width at most the `L∞` distance between some pair of
points in `P`. -/
theorem width_le_exists_dist {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    ∃ p ∈ P, ∃ q ∈ P, A.width ≤ dist p q := by
  obtain ⟨hEmpty, ⟨p, hpP, hpIn⟩, ⟨q, hqP, hqOut⟩⟩ := hA
  refine ⟨p, hpP, q, hqP, ?_⟩
  have hqNotOpen : q ∉ A.outerSquare.openSet := fun h => hqOut (hEmpty q hqP h)
  have hqGe : A.outerRadius ≤ dist q A.center := not_lt.mp hqNotOpen
  have hpLe : dist p A.center ≤ A.innerRadius := hpIn
  have htri : dist q A.center ≤ dist q p + dist p A.center := dist_triangle q p A.center
  rw [dist_comm q p] at htri
  change A.outerRadius - A.innerRadius ≤ dist p q
  linarith

end SquareAnnulus

/-! ### Axis-parallel strips, L-shaped corridors, and extended square annuli -/

/-- Orientation of an axis-parallel strip. -/
inductive StripOrientation
  /-- Horizontal strip `yBot < y < yTop`. -/
  | horizontal
  /-- Vertical strip `xLeft < x < xRight`. -/
  | vertical
  deriving DecidableEq

/-- An axis-parallel strip (square annulus with three outer sides at infinity). -/
@[ext]
structure AxisStrip where
  /-- Horizontal or vertical orientation. -/
  orientation : StripOrientation
  /-- Lower coordinate (`yBot` for horizontal, `xLeft` for vertical). -/
  lo : ℝ
  /-- Upper coordinate (`yTop` for horizontal, `xRight` for vertical). -/
  hi : ℝ
  /-- Lower bound does not exceed upper bound. -/
  lo_le_hi : lo ≤ hi

namespace AxisStrip

/-- Coordinate projected perpendicular to the strip. -/
@[expose] def coord (ori : StripOrientation) (p : ℝ × ℝ) : ℝ :=
  match ori with
  | .horizontal => p.2
  | .vertical => p.1

/-- Width of the strip. -/
@[expose] def width (S : AxisStrip) : ℝ := S.hi - S.lo

/-- Width of a strip is nonnegative. -/
theorem width_nonneg (S : AxisStrip) : 0 ≤ S.width := sub_nonneg.mpr S.lo_le_hi

/-- A strip is empty of `P` if no point of `P` lies strictly between `lo` and `hi`. -/
@[expose] def IsEmpty (S : AxisStrip) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ¬ (S.lo < coord S.orientation p ∧ coord S.orientation p < S.hi)

/-- A strip is valid for `P` if there are points on or below `lo` and on or above `hi`
(and at least one strictly separated when `lo = hi` via distinctness of sides). -/
@[expose] def IsValid (S : AxisStrip) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, coord S.orientation p ≤ S.lo) ∧ (∃ q ∈ P, S.hi ≤ coord S.orientation q) ∧
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q

/-- Combined validity and emptiness for an axis-parallel strip. -/
@[expose] def IsValidEmpty (S : AxisStrip) (P : Finset (ℝ × ℝ)) : Prop :=
  S.IsEmpty P ∧ S.IsValid P

/-- Both boundary lines of the strip contain a point of `P`. -/
@[expose] def IsTight (S : AxisStrip) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, coord S.orientation p = S.lo) ∧ (∃ q ∈ P, coord S.orientation q = S.hi)

/-- Every valid empty axis-parallel strip is realized by a finite valid empty `SquareAnnulus`
of the exact same width. -/
theorem exists_finite_squareAnnulus {S : AxisStrip} {P : Finset (ℝ × ℝ)}
    (hS : S.IsValidEmpty P) :
    ∃ A : SquareAnnulus, A.IsValidEmpty P ∧ A.width = S.width := by
  obtain ⟨hEmpty, ⟨p0, hp0P, hp0⟩, ⟨q0, hq0P, hq0⟩, ⟨u, huP, v, hvP, huv⟩⟩ := hS
  by_cases hpos : S.lo < S.hi
  · -- Choose M strictly larger than all point coordinates and |S.lo| + |S.hi| + 1
    have hPne : P.Nonempty := ⟨p0, hp0P⟩
    let B : ℝ := (P.image (fun p => max |p.1| |p.2|)).max' (hPne.image _)
    let M : ℝ := max (B + |S.lo| + 1) 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMB : ∀ p ∈ P, |p.1| ≤ B ∧ |p.2| ≤ B := fun p hp => by
      have hmem : max |p.1| |p.2| ∈ P.image (fun p => max |p.1| |p.2|) :=
        Finset.mem_image_of_mem _ hp
      exact max_le_iff.mp (Finset.le_max' _ _ hmem)
    have hBM : B + |S.lo| + 1 ≤ M := le_max_left _ _
    cases hOri : S.orientation with
    | horizontal =>
      simp only [AxisStrip.IsEmpty, hOri] at hEmpty
      rw [hOri] at hp0 hq0
      let A : SquareAnnulus :=
        ⟨(0, S.lo - M), M, M + (S.hi - S.lo), le_of_lt hMpos, by linarith⟩
      refine ⟨A, ⟨?_, ?_, ?_⟩, by simp [A, SquareAnnulus.width, AxisStrip.width]⟩
      · intro p hp hOpen
        rw [Square.mem_openSet_iff] at hOpen
        rw [Square.mem_closedSet_iff]
        have ⟨hxB, hyB⟩ := hMB p hp
        have hlo : p.2 ≤ S.lo := by
          by_contra hgt
          push Not at hgt
          have hlt : p.2 < S.hi := by
            have := hOpen.2
            simp only [A, SquareAnnulus.outerSquare] at this
            rw [abs_lt] at this
            linarith
          exact hEmpty p hp ⟨hgt, hlt⟩
        have h1 : |p.1 - 0| ≤ M := by
          rw [sub_zero]
          have : 0 ≤ |S.lo| := abs_nonneg _
          linarith
        have h2 : |p.2 - (S.lo - M)| ≤ M := by
          rw [abs_le]
          have hloB : -B ≤ p.2 := (abs_le.mp hyB).1
          have hslo : S.lo ≤ |S.lo| := le_abs_self S.lo
          constructor <;> linarith
        exact ⟨h1, h2⟩
      · refine ⟨p0, hp0P, ?_⟩
        rw [Square.mem_closedSet_iff]
        have ⟨hxB, hyB⟩ := hMB p0 hp0P
        have h1 : |p0.1 - 0| ≤ M := by
          rw [sub_zero]; have := abs_nonneg S.lo; linarith
        have h2 : |p0.2 - (S.lo - M)| ≤ M := by
          rw [abs_le]
          have hloB : -B ≤ p0.2 := (abs_le.mp hyB).1
          have hslo : S.lo ≤ |S.lo| := le_abs_self S.lo
          have hp0' : p0.2 ≤ S.lo := hp0
          constructor <;> linarith
        exact ⟨h1, h2⟩
      · refine ⟨q0, hq0P, ?_⟩
        rw [Square.mem_closedSet_iff]
        intro ⟨_, h2⟩
        simp only [A, SquareAnnulus.innerSquare] at h2
        rw [abs_le] at h2
        have hq0' : S.hi ≤ q0.2 := hq0
        linarith
    | vertical =>
      simp only [AxisStrip.IsEmpty, hOri] at hEmpty
      rw [hOri] at hp0 hq0
      let A : SquareAnnulus :=
        ⟨(S.lo - M, 0), M, M + (S.hi - S.lo), le_of_lt hMpos, by linarith⟩
      refine ⟨A, ⟨?_, ?_, ?_⟩, by simp [A, SquareAnnulus.width, AxisStrip.width]⟩
      · intro p hp hOpen
        rw [Square.mem_openSet_iff] at hOpen
        rw [Square.mem_closedSet_iff]
        have ⟨hxB, hyB⟩ := hMB p hp
        have hlo : p.1 ≤ S.lo := by
          by_contra hgt
          push Not at hgt
          have hlt : p.1 < S.hi := by
            have := hOpen.1
            simp only [A, SquareAnnulus.outerSquare] at this
            rw [abs_lt] at this
            linarith
          exact hEmpty p hp ⟨hgt, hlt⟩
        have h1 : |p.1 - (S.lo - M)| ≤ M := by
          rw [abs_le]
          have hloB : -B ≤ p.1 := (abs_le.mp hxB).1
          have hslo : S.lo ≤ |S.lo| := le_abs_self S.lo
          constructor <;> linarith
        have h2 : |p.2 - 0| ≤ M := by
          rw [sub_zero]; have := abs_nonneg S.lo; linarith
        exact ⟨h1, h2⟩
      · refine ⟨p0, hp0P, ?_⟩
        rw [Square.mem_closedSet_iff]
        have ⟨hxB, hyB⟩ := hMB p0 hp0P
        have h1 : |p0.1 - (S.lo - M)| ≤ M := by
          rw [abs_le]
          have hloB : -B ≤ p0.1 := (abs_le.mp hxB).1
          have hslo : S.lo ≤ |S.lo| := le_abs_self S.lo
          have hp0' : p0.1 ≤ S.lo := hp0
          constructor <;> linarith
        have h2 : |p0.2 - 0| ≤ M := by
          rw [sub_zero]; have := abs_nonneg S.lo; linarith
        exact ⟨h1, h2⟩
      · refine ⟨q0, hq0P, ?_⟩
        rw [Square.mem_closedSet_iff]
        intro ⟨h1, _⟩
        simp only [A, SquareAnnulus.innerSquare] at h1
        rw [abs_le] at h1
        have hq0' : S.hi ≤ q0.1 := hq0
        linarith
  · -- Zero-width strip: realized by degenerate square annulus centered at `u` with radius 0.
    have heq : S.lo = S.hi := le_antisymm S.lo_le_hi (not_lt.mp hpos)
    let A : SquareAnnulus := ⟨u, 0, 0, le_rfl, le_rfl⟩
    refine ⟨A, ⟨?_, ?_, ?_⟩, by simp [A, SquareAnnulus.width, AxisStrip.width, heq]⟩
    · intro p _ hOpen
      exfalso
      have : dist p u < 0 := hOpen
      linarith [dist_nonneg (x := p) (y := u)]
    · exact ⟨u, huP, by simp [A, SquareAnnulus.innerSquare, Square.closedSet]⟩
    · refine ⟨v, hvP, ?_⟩
      simp only [A, SquareAnnulus.innerSquare, Square.closedSet, Set.mem_ofPred_eq,
        dist_prod_eq_max_abs, max_le_iff]
      intro ⟨h1, h2⟩
      exact huv (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h1)).symm
        (sub_eq_zero.mp (abs_nonpos_iff.mp h2)).symm)

end AxisStrip

/-- The four quadrants at a corner point, corresponding to the four orientations of an
axis-parallel L-shaped corridor. -/
inductive Quadrant
  /-- Top-right quadrant: inner region `[x₀ + w, ∞) × [y₀ + w, ∞)`. -/
  | topRight
  /-- Top-left quadrant: inner region `(-∞, x₀ - w] × [y₀ + w, ∞)`. -/
  | topLeft
  /-- Bottom-left quadrant: inner region `(-∞, x₀ - w] × (-∞, y₀ - w]`. -/
  | bottomLeft
  /-- Bottom-right quadrant: inner region `[x₀ + w, ∞) × (-∞, y₀ - w]`. -/
  | bottomRight
  deriving DecidableEq

namespace Quadrant

/-- Horizontal direction sign (`1` for right, `-1` for left). -/
@[expose] def sx : Quadrant → ℝ
  | .topRight => 1
  | .topLeft => -1
  | .bottomLeft => -1
  | .bottomRight => 1

/-- Vertical direction sign (`1` for top, `-1` for bottom). -/
@[expose] def sy : Quadrant → ℝ
  | .topRight => 1
  | .topLeft => 1
  | .bottomLeft => -1
  | .bottomRight => -1

/-- `sx q` has absolute value 1. -/
theorem abs_sx (q : Quadrant) : |q.sx| = 1 := by cases q <;> norm_num [sx]

/-- `sy q` has absolute value 1. -/
theorem abs_sy (q : Quadrant) : |q.sy| = 1 := by cases q <;> norm_num [sy]

/-- `sx q * sx q = 1`. -/
theorem sx_mul_sx (q : Quadrant) : q.sx * q.sx = 1 := by cases q <;> norm_num [sx]

/-- `sy q * sy q = 1`. -/
theorem sy_mul_sy (q : Quadrant) : q.sy * q.sy = 1 := by cases q <;> norm_num [sy]

end Quadrant

/-- An axis-parallel L-shaped corridor (square annulus with two adjacent outer sides at
infinity). -/
@[ext]
structure AxisLCorridor where
  /-- Which quadrant the corridor opens into. -/
  quadrant : Quadrant
  /-- Outer corner point `(x₀, y₀)` of the L-shaped corridor. -/
  corner : ℝ × ℝ
  /-- Width `w ≥ 0` of the corridor. -/
  width : ℝ
  /-- Width is nonnegative. -/
  width_nonneg : 0 ≤ width

namespace AxisLCorridor

/-- Open outer quadrant of the L-shaped corridor. -/
@[expose] def openOuter (L : AxisLCorridor) : Set (ℝ × ℝ) :=
  {p | 0 < L.quadrant.sx * (p.1 - L.corner.1) ∧ 0 < L.quadrant.sy * (p.2 - L.corner.2)}

/-- Closed inner quadrant of the L-shaped corridor. -/
@[expose] def closedInner (L : AxisLCorridor) : Set (ℝ × ℝ) :=
  {p | L.width ≤ L.quadrant.sx * (p.1 - L.corner.1) ∧
       L.width ≤ L.quadrant.sy * (p.2 - L.corner.2)}

/-- Horizontal finite outer ray of the L-shaped corridor (including the corner). -/
@[expose] def outerHorizRay (L : AxisLCorridor) : Set (ℝ × ℝ) :=
  {p | p.2 = L.corner.2 ∧ 0 ≤ L.quadrant.sx * (p.1 - L.corner.1)}

/-- Vertical finite outer ray of the L-shaped corridor (including the corner). -/
@[expose] def outerVertRay (L : AxisLCorridor) : Set (ℝ × ℝ) :=
  {p | p.1 = L.corner.1 ∧ 0 ≤ L.quadrant.sy * (p.2 - L.corner.2)}

/-- Horizontal finite inner ray of the L-shaped corridor. -/
@[expose] def innerHorizRay (L : AxisLCorridor) : Set (ℝ × ℝ) :=
  {p | L.quadrant.sy * (p.2 - L.corner.2) = L.width ∧
       L.width ≤ L.quadrant.sx * (p.1 - L.corner.1)}

/-- Vertical finite inner ray of the L-shaped corridor. -/
@[expose] def innerVertRay (L : AxisLCorridor) : Set (ℝ × ℝ) :=
  {p | L.quadrant.sx * (p.1 - L.corner.1) = L.width ∧
       L.width ≤ L.quadrant.sy * (p.2 - L.corner.2)}

/-- Emptiness of an L-shaped corridor with respect to `P`. -/
@[expose] def IsEmpty (L : AxisLCorridor) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, p ∈ L.openOuter → p ∈ L.closedInner

/-- Validity of an L-shaped corridor: nonempty inner and outer subsets of `P`. -/
@[expose] def IsValid (L : AxisLCorridor) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ L.closedInner) ∧ (∃ p ∈ P, p ∉ L.closedInner)

/-- Combined validity and emptiness for an L-shaped corridor. -/
@[expose] def IsValidEmpty (L : AxisLCorridor) (P : Finset (ℝ × ℝ)) : Prop :=
  L.IsEmpty P ∧ L.IsValid P

/-- Tightness condition matching Observation 1(ii): both finite outer rays and at least one
inner ray contain a point of `P`. -/
@[expose] def IsTight (L : AxisLCorridor) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ L.outerHorizRay) ∧ (∃ p ∈ P, p ∈ L.outerVertRay) ∧
    (∃ p ∈ P, p ∈ L.innerHorizRay ∨ p ∈ L.innerVertRay)

/-- Every valid empty axis-parallel L-shaped corridor is realized by a finite valid empty
`SquareAnnulus` of the exact same width. -/
theorem exists_finite_squareAnnulus {L : AxisLCorridor} {P : Finset (ℝ × ℝ)}
    (hL : L.IsValidEmpty P) :
    ∃ A : SquareAnnulus, A.IsValidEmpty P ∧ A.width = L.width := by
  obtain ⟨hEmpty, ⟨p0, hp0P, hp0In⟩, ⟨q0, hq0P, hq0Out⟩⟩ := hL
  by_cases hpos : 0 < L.width
  · have hPne : P.Nonempty := ⟨p0, hp0P⟩
    let B : ℝ := (P.image (fun p => max |p.1 - L.corner.1| |p.2 - L.corner.2|)).max'
      (hPne.image _)
    let M : ℝ := max (B + L.width + 1) 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMB : ∀ p ∈ P, |p.1 - L.corner.1| ≤ B ∧ |p.2 - L.corner.2| ≤ B := fun p hp => by
      have hmem : max |p.1 - L.corner.1| |p.2 - L.corner.2| ∈
          P.image (fun p => max |p.1 - L.corner.1| |p.2 - L.corner.2|) :=
        Finset.mem_image_of_mem _ hp
      exact max_le_iff.mp (Finset.le_max' _ _ hmem)
    have hBM : B + L.width + 1 ≤ M := le_max_left _ _
    let sx := L.quadrant.sx
    let sy := L.quadrant.sy
    let c : ℝ × ℝ := (L.corner.1 + sx * (L.width + M), L.corner.2 + sy * (L.width + M))
    let A : SquareAnnulus := ⟨c, M, M + L.width, le_of_lt hMpos, by linarith⟩
    have hCoord : ∀ p : ℝ × ℝ,
        |p.1 - c.1| = |sx * (p.1 - L.corner.1) - (L.width + M)| ∧
        |p.2 - c.2| = |sy * (p.2 - L.corner.2) - (L.width + M)| := fun p => by
      have hsx1 : |sx| = 1 := L.quadrant.abs_sx
      have hsy1 : |sy| = 1 := L.quadrant.abs_sy
      have hsx2 : sx * sx = 1 := L.quadrant.sx_mul_sx
      have hsy2 : sy * sy = 1 := L.quadrant.sy_mul_sy
      constructor
      · calc |p.1 - c.1| = |sx| * |p.1 - c.1| := by rw [hsx1, one_mul]
          _ = |sx * (p.1 - c.1)| := (abs_mul _ _).symm
          _ = |sx * (p.1 - L.corner.1) - (L.width + M)| := by
            congr 1; simp only [c]; ring_nf; rw [sq, hsx2]; ring
      · calc |p.2 - c.2| = |sy| * |p.2 - c.2| := by rw [hsy1, one_mul]
          _ = |sy * (p.2 - c.2)| := (abs_mul _ _).symm
          _ = |sy * (p.2 - L.corner.2) - (L.width + M)| := by
            congr 1; simp only [c]; ring_nf; rw [sq, hsy2]; ring
    have hInMem : ∀ p ∈ P, p ∈ L.closedInner → p ∈ A.innerSquare.closedSet := fun p hp hIn => by
      rw [Square.mem_closedSet_iff]
      simp only [A, SquareAnnulus.innerSquare]
      rw [(hCoord p).1, (hCoord p).2, abs_le, abs_le]
      have ⟨hxB, hyB⟩ := hMB p hp
      have hsx1 : sx * (p.1 - L.corner.1) ≤ B := by
        have := le_abs_self (sx * (p.1 - L.corner.1))
        rw [abs_mul, L.quadrant.abs_sx, one_mul] at this
        linarith
      have hsy1 : sy * (p.2 - L.corner.2) ≤ B := by
        have := le_abs_self (sy * (p.2 - L.corner.2))
        rw [abs_mul, L.quadrant.abs_sy, one_mul] at this
        linarith
      exact ⟨⟨by linarith [hIn.1], by linarith⟩, ⟨by linarith [hIn.2], by linarith⟩⟩
    refine ⟨A, ⟨?_, ?_, ?_⟩, by simp [A, SquareAnnulus.width]⟩
    · intro p hp hOpen
      rw [Square.mem_openSet_iff] at hOpen
      simp only [A, SquareAnnulus.outerSquare] at hOpen
      rw [(hCoord p).1, (hCoord p).2, abs_lt, abs_lt] at hOpen
      have hpOuter : p ∈ L.openOuter := ⟨by linarith [hOpen.1.1], by linarith [hOpen.2.1]⟩
      exact hInMem p hp (hEmpty p hp hpOuter)
    · exact ⟨p0, hp0P, hInMem p0 hp0P hp0In⟩
    · refine ⟨q0, hq0P, ?_⟩
      rw [Square.mem_closedSet_iff]
      simp only [A, SquareAnnulus.innerSquare]
      rw [(hCoord q0).1, (hCoord q0).2, abs_le, abs_le]
      intro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
      exact hq0Out ⟨by linarith, by linarith⟩
  · have hw0 : L.width = 0 := le_antisymm (not_lt.mp hpos) L.width_nonneg
    have hne : p0 ≠ q0 := fun h => hq0Out (h ▸ hp0In)
    let A : SquareAnnulus := ⟨p0, 0, 0, le_rfl, le_rfl⟩
    refine ⟨A, ⟨?_, ?_, ?_⟩, by simp [A, SquareAnnulus.width, hw0]⟩
    · intro p _ hOpen
      exfalso
      have : dist p p0 < 0 := hOpen
      linarith [dist_nonneg (x := p) (y := p0)]
    · exact ⟨p0, hp0P, by simp [A, SquareAnnulus.innerSquare, Square.closedSet]⟩
    · refine ⟨q0, hq0P, ?_⟩
      simp only [A, SquareAnnulus.innerSquare, Square.closedSet, Set.mem_ofPred_eq,
        dist_prod_eq_max_abs, max_le_iff]
      intro ⟨h1, h2⟩
      exact hne (Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h1)).symm
        (sub_eq_zero.mp (abs_nonpos_iff.mp h2)).symm)

end AxisLCorridor

/-- An extended square annulus allowing zero, two adjacent, or three outer sides at infinity,
corresponding to cases (i), (ii), and (iii) of Observation 1 (`obs:sq_conf`). -/
inductive ExtSquareAnnulus
  /-- A finite square annulus. -/
  | finite (A : SquareAnnulus)
  /-- An axis-parallel L-shaped corridor (two adjacent outer sides at infinity). -/
  | lCorridor (L : AxisLCorridor)
  /-- An axis-parallel strip (three outer sides at infinity). -/
  | strip (S : AxisStrip)

namespace ExtSquareAnnulus

/-- Width of an extended square annulus. -/
@[expose] def width : ExtSquareAnnulus → ℝ
  | .finite A => A.width
  | .lCorridor L => L.width
  | .strip S => S.width

/-- Validity and emptiness of an extended square annulus with respect to `P`. -/
@[expose] def IsValidEmpty (E : ExtSquareAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  match E with
  | .finite A => A.IsValidEmpty P
  | .lCorridor L => L.IsValidEmpty P
  | .strip S => S.IsValidEmpty P

/-- Optimality over all valid empty extended square annuli. -/
@[expose] def IsMaxWidth (E : ExtSquareAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  E.IsValidEmpty P ∧ ∀ F : ExtSquareAnnulus, F.IsValidEmpty P → F.width ≤ E.width

/-- Every valid empty extended square annulus is realized by a finite `SquareAnnulus` of the
exact same width. -/
theorem exists_finite_squareAnnulus {E : ExtSquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hE : E.IsValidEmpty P) :
    ∃ A : SquareAnnulus, A.IsValidEmpty P ∧ A.width = E.width := by
  cases E with
  | finite A => exact ⟨A, hE, rfl⟩
  | lCorridor L => exact L.exists_finite_squareAnnulus hE
  | strip S => exact S.exists_finite_squareAnnulus hE

end ExtSquareAnnulus


/-! ### Existence of strictly positive valid empty annuli when `2 ≤ P.card` -/

/-- Whenever `P` contains at least two distinct points, there exists a valid empty axis-parallel
strip of strictly positive width. -/
theorem exists_pos_width_strip {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ S : AxisStrip, S.IsValidEmpty P ∧ 0 < S.width := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  by_cases hx : p.1 ≠ q.1
  · -- Take the minimum x-coordinate in P and the smallest x-coordinate strictly larger than it.
    let xs : Finset ℝ := P.image Prod.fst
    have hxsNe : xs.Nonempty := ⟨p.1, Finset.mem_image_of_mem _ hp⟩
    let xMin : ℝ := xs.min' hxsNe
    have hgtNe : (xs.filter (xMin < ·)).Nonempty := by
      have hpLe : xMin ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
      have hqLe : xMin ≤ q.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
      by_cases h1 : xMin < p.1
      · exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, h1⟩⟩
      · have hpeq : xMin = p.1 := le_antisymm hpLe (not_lt.mp h1)
        exact ⟨q.1, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hq, lt_of_le_of_ne hqLe (by rw [hpeq]; exact hx)⟩⟩
    let xNext : ℝ := (xs.filter (xMin < ·)).min' hgtNe
    have hlt : xMin < xNext := (Finset.mem_filter.mp (Finset.min'_mem _ hgtNe)).2
    have hMinMem : ∃ r ∈ P, r.1 = xMin :=
      Finset.mem_image.mp (Finset.min'_mem _ hxsNe)
    have hNextMem : ∃ r ∈ P, r.1 = xNext :=
      Finset.mem_image.mp (Finset.mem_filter.mp (Finset.min'_mem _ hgtNe)).1
    let S : AxisStrip := ⟨.vertical, xMin, xNext, le_of_lt hlt⟩
    refine ⟨S, ⟨?_, ?_, ?_, p, hp, q, hq, hpq⟩, sub_pos.mpr hlt⟩
    · intro r hr ⟨hr1, hr2⟩
      have hmem : r.1 ∈ xs.filter (xMin < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr, hr1⟩
      exact not_le_of_gt hr2 (Finset.min'_le _ _ hmem)
    · obtain ⟨r, hr, hrx⟩ := hMinMem; exact ⟨r, hr, le_of_eq hrx⟩
    · obtain ⟨r, hr, hrx⟩ := hNextMem; exact ⟨r, hr, le_of_eq hrx.symm⟩
  · push Not at hx
    have hy : p.2 ≠ q.2 := fun h => hpq (Prod.ext hx h)
    let ys : Finset ℝ := P.image Prod.snd
    have hysNe : ys.Nonempty := ⟨p.2, Finset.mem_image_of_mem _ hp⟩
    let yMin : ℝ := ys.min' hysNe
    have hgtNe : (ys.filter (yMin < ·)).Nonempty := by
      have hpLe : yMin ≤ p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
      have hqLe : yMin ≤ q.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
      by_cases h1 : yMin < p.2
      · exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, h1⟩⟩
      · have hpeq : yMin = p.2 := le_antisymm hpLe (not_lt.mp h1)
        exact ⟨q.2, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hq, lt_of_le_of_ne hqLe (by rw [hpeq]; exact hy)⟩⟩
    let yNext : ℝ := (ys.filter (yMin < ·)).min' hgtNe
    have hlt : yMin < yNext := (Finset.mem_filter.mp (Finset.min'_mem _ hgtNe)).2
    have hMinMem : ∃ r ∈ P, r.2 = yMin :=
      Finset.mem_image.mp (Finset.min'_mem _ hysNe)
    have hNextMem : ∃ r ∈ P, r.2 = yNext :=
      Finset.mem_image.mp (Finset.mem_filter.mp (Finset.min'_mem _ hgtNe)).1
    let S : AxisStrip := ⟨.horizontal, yMin, yNext, le_of_lt hlt⟩
    refine ⟨S, ⟨?_, ?_, ?_, p, hp, q, hq, hpq⟩, sub_pos.mpr hlt⟩
    · intro r hr ⟨hr1, hr2⟩
      have hmem : r.2 ∈ ys.filter (yMin < ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hr, hr1⟩
      exact not_le_of_gt hr2 (Finset.min'_le _ _ hmem)
    · obtain ⟨r, hr, hry⟩ := hMinMem; exact ⟨r, hr, le_of_eq hry⟩
    · obtain ⟨r, hr, hry⟩ := hNextMem; exact ⟨r, hr, le_of_eq hry.symm⟩

/-- Every valid empty `SquareAnnulus` is also a valid empty `RectAnnulus` of the same width. -/
def SquareAnnulus.toRectAnnulus (A : SquareAnnulus) : RectAnnulus where
  outer := ⟨A.center.1 - A.outerRadius, A.center.1 + A.outerRadius,
    A.center.2 - A.outerRadius, A.center.2 + A.outerRadius,
    by linarith [A.innerRadius_nonneg, A.inner_le_outer],
    by linarith [A.innerRadius_nonneg, A.inner_le_outer]⟩
  inner := ⟨A.center.1 - A.innerRadius, A.center.1 + A.innerRadius,
    A.center.2 - A.innerRadius, A.center.2 + A.innerRadius,
    by linarith [A.innerRadius_nonneg], by linarith [A.innerRadius_nonneg]⟩
  left_le := by linarith [A.inner_le_outer]
  right_le := by linarith [A.inner_le_outer]
  bottom_le := by linarith [A.inner_le_outer]
  top_le := by linarith [A.inner_le_outer]

/-- `SquareAnnulus.toRectAnnulus` preserves width. -/
@[simp]
theorem SquareAnnulus.width_toRectAnnulus (A : SquareAnnulus) :
    A.toRectAnnulus.width = A.width := by
  simp [toRectAnnulus, RectAnnulus.width_eq_min, RectAnnulus.topWidth_eq_sub,
    RectAnnulus.bottomWidth_eq_sub, RectAnnulus.leftWidth_eq_sub,
    RectAnnulus.rightWidth_eq_sub, width]

/-- `SquareAnnulus.toRectAnnulus` preserves `IsValidEmpty`. -/
theorem SquareAnnulus.isValidEmpty_toRectAnnulus {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : A.toRectAnnulus.IsValidEmpty P := by
  have hIn : ∀ p : ℝ × ℝ, p ∈ A.toRectAnnulus.inner.closedSet ↔ p ∈ A.innerSquare.closedSet :=
    fun p => by
      simp only [toRectAnnulus, Rect.mem_closedSet_iff, Square.mem_closedSet_iff, innerSquare,
        abs_le]
      constructor
      · intro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hOut : ∀ p : ℝ × ℝ, p ∈ A.toRectAnnulus.outer.openSet ↔ p ∈ A.outerSquare.openSet :=
    fun p => by
      simp only [toRectAnnulus, Rect.mem_openSet_iff, Square.mem_openSet_iff, outerSquare,
        abs_lt]
      constructor
      · intro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨fun p hp ho => (hIn p).mpr (hA.1 p hp ((hOut p).mp ho)), ?_, ?_⟩
  · obtain ⟨p, hp, hin⟩ := hA.2.1; exact ⟨p, hp, (hIn p).mpr hin⟩
  · obtain ⟨q, hq, hout⟩ := hA.2.2; exact ⟨q, hq, fun h => hout ((hIn q).mp h)⟩

/-- For `2 ≤ P.card`, there exists a valid empty finite `SquareAnnulus` of strictly positive
width. -/
theorem exists_pos_width_squareAnnulus {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ A : SquareAnnulus, A.IsValidEmpty P ∧ 0 < A.width := by
  obtain ⟨S, hS, hpos⟩ := exists_pos_width_strip hP
  obtain ⟨A, hA, hw⟩ := S.exists_finite_squareAnnulus hS
  exact ⟨A, hA, hw.symm ▸ hpos⟩

/-- For `2 ≤ P.card`, there exists a valid empty finite `RectAnnulus` of strictly positive
width. -/
theorem exists_pos_width_rectAnnulus {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    ∃ A : RectAnnulus, A.IsValidEmpty P ∧ 0 < A.width := by
  obtain ⟨S, hS, hpos⟩ := exists_pos_width_squareAnnulus hP
  exact ⟨S.toRectAnnulus, S.isValidEmpty_toRectAnnulus hS, by simpa using hpos⟩


/-! ### Semantic API lemmas for square, strip, and L-corridor carriers -/

namespace Square

/-- Distance characterization for `Square.closedSet`. -/
theorem mem_closedSet_dist_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.closedSet ↔ dist p S.center ≤ S.radius :=
  Iff.rfl

/-- Distance characterization for `Square.openSet`. -/
theorem mem_openSet_dist_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.openSet ↔ dist p S.center < S.radius :=
  Iff.rfl

/-- Membership characterization for `Square.topSide`. -/
theorem mem_topSide_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.topSide ↔ p.2 = S.center.2 + S.radius ∧ |p.1 - S.center.1| ≤ S.radius :=
  Iff.rfl

/-- Membership characterization for `Square.bottomSide`. -/
theorem mem_bottomSide_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.bottomSide ↔ p.2 = S.center.2 - S.radius ∧ |p.1 - S.center.1| ≤ S.radius :=
  Iff.rfl

/-- Membership characterization for `Square.leftSide`. -/
theorem mem_leftSide_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.leftSide ↔ p.1 = S.center.1 - S.radius ∧ |p.2 - S.center.2| ≤ S.radius :=
  Iff.rfl

/-- Membership characterization for `Square.rightSide`. -/
theorem mem_rightSide_iff {S : Square} {p : ℝ × ℝ} :
    p ∈ S.rightSide ↔ p.1 = S.center.1 + S.radius ∧ |p.2 - S.center.2| ≤ S.radius :=
  Iff.rfl

end Square

namespace SquareAnnulus

@[simp] theorem outerSquare_center (A : SquareAnnulus) : A.outerSquare.center = A.center := rfl
@[simp] theorem outerSquare_radius (A : SquareAnnulus) :
    A.outerSquare.radius = A.outerRadius := rfl
@[simp] theorem innerSquare_center (A : SquareAnnulus) : A.innerSquare.center = A.center := rfl
@[simp] theorem innerSquare_radius (A : SquareAnnulus) :
    A.innerSquare.radius = A.innerRadius := rfl

/-- Width of a square annulus equals `outerRadius - innerRadius`. -/
theorem width_eq_sub (A : SquareAnnulus) : A.width = A.outerRadius - A.innerRadius := rfl

end SquareAnnulus

namespace AxisStrip

@[simp] theorem coord_horizontal (p : ℝ × ℝ) : coord .horizontal p = p.2 := rfl
@[simp] theorem coord_vertical (p : ℝ × ℝ) : coord .vertical p = p.1 := rfl

/-- Width of a strip equals `hi - lo`. -/
theorem width_eq_sub (S : AxisStrip) : S.width = S.hi - S.lo := rfl

/-- Emptiness characterization for an axis-parallel strip. -/
theorem isEmpty_iff {S : AxisStrip} {P : Finset (ℝ × ℝ)} :
    S.IsEmpty P ↔ ∀ p ∈ P, ¬ (S.lo < coord S.orientation p ∧ coord S.orientation p < S.hi) :=
  Iff.rfl

/-- Validity characterization for an axis-parallel strip. -/
theorem isValid_iff {S : AxisStrip} {P : Finset (ℝ × ℝ)} :
    S.IsValid P ↔
      (∃ p ∈ P, coord S.orientation p ≤ S.lo) ∧ (∃ q ∈ P, S.hi ≤ coord S.orientation q) ∧
        ∃ p ∈ P, ∃ q ∈ P, p ≠ q :=
  Iff.rfl

/-- Combined validity-and-emptiness characterization for an axis-parallel strip. -/
theorem isValidEmpty_iff {S : AxisStrip} {P : Finset (ℝ × ℝ)} :
    S.IsValidEmpty P ↔ S.IsEmpty P ∧ S.IsValid P :=
  Iff.rfl

/-- Tightness characterization for an axis-parallel strip. -/
theorem isTight_iff {S : AxisStrip} {P : Finset (ℝ × ℝ)} :
    S.IsTight P ↔
      (∃ p ∈ P, coord S.orientation p = S.lo) ∧ (∃ q ∈ P, coord S.orientation q = S.hi) :=
  Iff.rfl

end AxisStrip

namespace Quadrant

@[simp] theorem sx_topRight : Quadrant.topRight.sx = 1 := rfl
@[simp] theorem sx_topLeft : Quadrant.topLeft.sx = -1 := rfl
@[simp] theorem sx_bottomLeft : Quadrant.bottomLeft.sx = -1 := rfl
@[simp] theorem sx_bottomRight : Quadrant.bottomRight.sx = 1 := rfl

@[simp] theorem sy_topRight : Quadrant.topRight.sy = 1 := rfl
@[simp] theorem sy_topLeft : Quadrant.topLeft.sy = 1 := rfl
@[simp] theorem sy_bottomLeft : Quadrant.bottomLeft.sy = -1 := rfl
@[simp] theorem sy_bottomRight : Quadrant.bottomRight.sy = -1 := rfl

end Quadrant

namespace AxisLCorridor

/-- Membership characterization for `AxisLCorridor.openOuter`. -/
theorem mem_openOuter_iff {L : AxisLCorridor} {p : ℝ × ℝ} :
    p ∈ L.openOuter ↔
      0 < L.quadrant.sx * (p.1 - L.corner.1) ∧ 0 < L.quadrant.sy * (p.2 - L.corner.2) :=
  Iff.rfl

/-- Membership characterization for `AxisLCorridor.closedInner`. -/
theorem mem_closedInner_iff {L : AxisLCorridor} {p : ℝ × ℝ} :
    p ∈ L.closedInner ↔
      L.width ≤ L.quadrant.sx * (p.1 - L.corner.1) ∧
      L.width ≤ L.quadrant.sy * (p.2 - L.corner.2) :=
  Iff.rfl

/-- Membership characterization for `AxisLCorridor.outerHorizRay`. -/
theorem mem_outerHorizRay_iff {L : AxisLCorridor} {p : ℝ × ℝ} :
    p ∈ L.outerHorizRay ↔ p.2 = L.corner.2 ∧ 0 ≤ L.quadrant.sx * (p.1 - L.corner.1) :=
  Iff.rfl

/-- Membership characterization for `AxisLCorridor.outerVertRay`. -/
theorem mem_outerVertRay_iff {L : AxisLCorridor} {p : ℝ × ℝ} :
    p ∈ L.outerVertRay ↔ p.1 = L.corner.1 ∧ 0 ≤ L.quadrant.sy * (p.2 - L.corner.2) :=
  Iff.rfl

/-- Membership characterization for `AxisLCorridor.innerHorizRay`. -/
theorem mem_innerHorizRay_iff {L : AxisLCorridor} {p : ℝ × ℝ} :
    p ∈ L.innerHorizRay ↔
      L.quadrant.sy * (p.2 - L.corner.2) = L.width ∧
      L.width ≤ L.quadrant.sx * (p.1 - L.corner.1) :=
  Iff.rfl

/-- Membership characterization for `AxisLCorridor.innerVertRay`. -/
theorem mem_innerVertRay_iff {L : AxisLCorridor} {p : ℝ × ℝ} :
    p ∈ L.innerVertRay ↔
      L.quadrant.sx * (p.1 - L.corner.1) = L.width ∧
      L.width ≤ L.quadrant.sy * (p.2 - L.corner.2) :=
  Iff.rfl

end AxisLCorridor

namespace ExtSquareAnnulus

@[simp] theorem width_finite (A : SquareAnnulus) : (finite A).width = A.width := rfl
@[simp] theorem width_lCorridor (L : AxisLCorridor) : (lCorridor L).width = L.width := rfl
@[simp] theorem width_strip (S : AxisStrip) : (strip S).width = S.width := rfl

/-- Validity-and-emptiness for a finite extended square annulus. -/
theorem isValidEmpty_finite_iff (A : SquareAnnulus) (P : Finset (ℝ × ℝ)) :
    (finite A).IsValidEmpty P ↔ A.IsValidEmpty P := Iff.rfl

/-- Validity-and-emptiness for an L-corridor extended square annulus. -/
theorem isValidEmpty_lCorridor_iff (L : AxisLCorridor) (P : Finset (ℝ × ℝ)) :
    (lCorridor L).IsValidEmpty P ↔ L.IsValidEmpty P := Iff.rfl

/-- Validity-and-emptiness for a strip extended square annulus. -/
theorem isValidEmpty_strip_iff (S : AxisStrip) (P : Finset (ℝ × ℝ)) :
    (strip S).IsValidEmpty P ↔ S.IsValidEmpty P := Iff.rfl

end ExtSquareAnnulus

end Papers.arxiv_1811_06217
