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

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric Definitions for Empty Rectangular Annuli

This module formalizes the finite and extended axis-parallel rectangle and rectangular annulus
definitions from Section 2 (`sec:problemdef`) of Sang Won Bae, Arpita Baral, and Priya Ranjan
Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular Annulus"* (`arXiv:1811.06217`),
together with `dist_prod_eq_max_abs` and semantic projection/membership API lemmas.

## Main definitions

* `Rect`, `RectAnnulus`: finite axis-parallel rectangles and rectangular annuli.
* `ExtRect`, `upperSideWidth`, `lowerSideWidth`, `ExtRectAnnulus`: extended axis-parallel
  rectangles and rectangular annuli allowing outer sides at infinity.

## Main results

* `dist_prod_eq_max_abs`: `L∞` distance formula on `ℝ × ℝ`.
* `RectAnnulus.width_le_exists_dist`: width upper bound via pairwise `L∞` distance.
* `ExtRectAnnulus.exists_finite_rectAnnulus`: finite realization preserving width.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Helper lemma for `L∞` distance on `ℝ × ℝ` -/

/-- The Mathlib metric `dist` on `ℝ × ℝ` is the `L∞` distance `max |p.1 - q.1| |p.2 - q.2|`. -/
theorem dist_prod_eq_max_abs (p q : ℝ × ℝ) :
    dist p q = max |p.1 - q.1| |p.2 - q.2| := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]

/-! ### Axis-parallel finite and extended rectangles and rectangular annuli -/

/-- A finite closed axis-parallel rectangle `[left, right] × [bottom, top]` in `ℝ²`. -/
@[ext]
structure Rect where
  /-- Left `x`-coordinate. -/
  left : ℝ
  /-- Right `x`-coordinate. -/
  right : ℝ
  /-- Bottom `y`-coordinate. -/
  bottom : ℝ
  /-- Top `y`-coordinate. -/
  top : ℝ
  /-- Left does not exceed right. -/
  left_le_right : left ≤ right
  /-- Bottom does not exceed top. -/
  bottom_le_top : bottom ≤ top

namespace Rect

/-- Closed rectangle region `[left, right] × [bottom, top]`. -/
@[expose] def closedSet (R : Rect) : Set (ℝ × ℝ) :=
  {p | R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top}

/-- Open interior `(left, right) × (bottom, top)` of the rectangle. -/
@[expose] def openSet (R : Rect) : Set (ℝ × ℝ) :=
  {p | R.left < p.1 ∧ p.1 < R.right ∧ R.bottom < p.2 ∧ p.2 < R.top}

/-- Closed top side of `R` (including endpoints). -/
@[expose] def topSide (R : Rect) : Set (ℝ × ℝ) :=
  {p | p.2 = R.top ∧ R.left ≤ p.1 ∧ p.1 ≤ R.right}

/-- Closed bottom side of `R` (including endpoints). -/
@[expose] def bottomSide (R : Rect) : Set (ℝ × ℝ) :=
  {p | p.2 = R.bottom ∧ R.left ≤ p.1 ∧ p.1 ≤ R.right}

/-- Closed left side of `R` (including endpoints). -/
@[expose] def leftSide (R : Rect) : Set (ℝ × ℝ) :=
  {p | p.1 = R.left ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top}

/-- Closed right side of `R` (including endpoints). -/
@[expose] def rightSide (R : Rect) : Set (ℝ × ℝ) :=
  {p | p.1 = R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top}

end Rect

/-- A finite axis-parallel rectangular annulus defined by an outer rectangle `outer` and an
inner rectangle `inner ⊆ outer`. -/
@[ext]
structure RectAnnulus where
  /-- Outer axis-parallel rectangle. -/
  outer : Rect
  /-- Inner axis-parallel rectangle. -/
  inner : Rect
  /-- `outer.left ≤ inner.left`. -/
  left_le : outer.left ≤ inner.left
  /-- `inner.right ≤ outer.right`. -/
  right_le : inner.right ≤ outer.right
  /-- `outer.bottom ≤ inner.bottom`. -/
  bottom_le : outer.bottom ≤ inner.bottom
  /-- `inner.top ≤ outer.top`. -/
  top_le : inner.top ≤ outer.top

namespace RectAnnulus

/-- Top-width: vertical distance between top sides of `outer` and `inner`. -/
@[expose] def topWidth (A : RectAnnulus) : ℝ := A.outer.top - A.inner.top

/-- Bottom-width: vertical distance between bottom sides of `outer` and `inner`. -/
@[expose] def bottomWidth (A : RectAnnulus) : ℝ := A.inner.bottom - A.outer.bottom

/-- Left-width: horizontal distance between left sides of `outer` and `inner`. -/
@[expose] def leftWidth (A : RectAnnulus) : ℝ := A.inner.left - A.outer.left

/-- Right-width: horizontal distance between right sides of `outer` and `inner`. -/
@[expose] def rightWidth (A : RectAnnulus) : ℝ := A.outer.right - A.inner.right

/-- Width of a rectangular annulus: minimum of its four directional widths. -/
@[expose] def width (A : RectAnnulus) : ℝ :=
  min (min A.topWidth A.bottomWidth) (min A.leftWidth A.rightWidth)

/-- Width of a rectangular annulus is nonnegative. -/
theorem width_nonneg (A : RectAnnulus) : 0 ≤ A.width := by
  simp only [width, topWidth, bottomWidth, leftWidth, rightWidth, le_min_iff, sub_nonneg]
  exact ⟨⟨A.top_le, A.bottom_le⟩, ⟨A.left_le, A.right_le⟩⟩

/-- Width-uniformity predicate: all four directional widths equal `A.width`. -/
@[expose] def IsUniform (A : RectAnnulus) : Prop :=
  A.topWidth = A.width ∧ A.bottomWidth = A.width ∧
    A.leftWidth = A.width ∧ A.rightWidth = A.width

/-- Emptiness of a rectangular annulus with respect to `P`. -/
@[expose] def IsEmpty (A : RectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, p ∈ A.outer.openSet → p ∈ A.inner.closedSet

/-- Validity of a rectangular annulus: both `P_in` and `P_out` are nonempty. -/
@[expose] def IsValid (A : RectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.inner.closedSet) ∧ (∃ p ∈ P, p ∉ A.inner.closedSet)

/-- Combined validity and emptiness predicate for a finite rectangular annulus. -/
@[expose] def IsValidEmpty (A : RectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  A.IsEmpty P ∧ A.IsValid P

/-- Optimality predicate for the MaxERA problem. -/
@[expose] def IsMaxWidth (A : RectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  A.IsValidEmpty P ∧ ∀ B : RectAnnulus, B.IsValidEmpty P → B.width ≤ A.width

/-- Every valid empty rectangular annulus has width bounded by the `L∞` distance between
some pair of points in `P`. -/
theorem width_le_exists_dist {A : RectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    ∃ p ∈ P, ∃ q ∈ P, A.width ≤ dist p q := by
  obtain ⟨hEmpty, ⟨p, hpP, hpIn⟩, ⟨q, hqP, hqOut⟩⟩ := hA
  refine ⟨p, hpP, q, hqP, ?_⟩
  have hqNotOpen : q ∉ A.outer.openSet := fun h => hqOut (hEmpty q hqP h)
  simp only [Rect.openSet, Set.mem_ofPred_eq, not_and_or, not_lt] at hqNotOpen
  have hwT : A.width ≤ A.outer.top - A.inner.top :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hwB : A.width ≤ A.inner.bottom - A.outer.bottom :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hwL : A.width ≤ A.inner.left - A.outer.left :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hwR : A.width ≤ A.outer.right - A.inner.right :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  rw [dist_prod_eq_max_abs, le_max_iff]
  rcases hqNotOpen with hqL | hqR | hqB | hqT
  · left; exact le_trans (by linarith [hpIn.1, hwL]) (le_abs_self (p.1 - q.1))
  · left; rw [abs_sub_comm]; exact le_trans (by linarith [hpIn.2.1, hwR]) (le_abs_self (q.1 - p.1))
  · right; exact le_trans (by linarith [hpIn.2.2.1, hwB]) (le_abs_self (p.2 - q.2))
  · right; rw [abs_sub_comm]
    exact le_trans (by linarith [hpIn.2.2.2, hwT]) (le_abs_self (q.2 - p.2))

end RectAnnulus

/-- An extended axis-parallel rectangle whose left/bottom sides may lie at `-∞` (`⊥`) and
whose right/top sides may lie at `+∞` (`⊤`). -/
@[ext]
structure ExtRect where
  /-- Left `x`-coordinate (`⊥` denotes `-∞`). -/
  left : WithBot ℝ
  /-- Right `x`-coordinate (`⊤` denotes `+∞`). -/
  right : WithTop ℝ
  /-- Bottom `y`-coordinate (`⊥` denotes `-∞`). -/
  bottom : WithBot ℝ
  /-- Top `y`-coordinate (`⊤` denotes `+∞`). -/
  top : WithTop ℝ
  /-- Any finite left bound does not exceed any finite right bound. -/
  left_le_right : ∀ l r : ℝ, left = (l : WithBot ℝ) → right = (r : WithTop ℝ) → l ≤ r
  /-- Any finite bottom bound does not exceed any finite top bound. -/
  bottom_le_top : ∀ b t : ℝ, bottom = (b : WithBot ℝ) → top = (t : WithTop ℝ) → b ≤ t

namespace ExtRect

/-- Coerce a finite `Rect` into an `ExtRect`. -/
@[expose] def ofRect (R : Rect) : ExtRect where
  left := (R.left : WithBot ℝ)
  right := (R.right : WithTop ℝ)
  bottom := (R.bottom : WithBot ℝ)
  top := (R.top : WithTop ℝ)
  left_le_right _ _ hl hr := by
    cases WithBot.coe_injective hl
    cases WithTop.coe_injective hr
    exact R.left_le_right
  bottom_le_top _ _ hb ht := by
    cases WithBot.coe_injective hb
    cases WithTop.coe_injective ht
    exact R.bottom_le_top

/-- Closed region of an extended rectangle. -/
@[expose] def closedSet (R : ExtRect) : Set (ℝ × ℝ) :=
  {p | R.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ R.right ∧
       R.bottom ≤ (p.2 : WithBot ℝ) ∧ (p.2 : WithTop ℝ) ≤ R.top}

/-- Open interior of an extended rectangle. -/
@[expose] def openSet (R : ExtRect) : Set (ℝ × ℝ) :=
  {p | R.left < (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) < R.right ∧
       R.bottom < (p.2 : WithBot ℝ) ∧ (p.2 : WithTop ℝ) < R.top}

/-- Finite closed top side of `R` (empty if `R.top = ⊤`). -/
@[expose] def topSide (R : ExtRect) : Set (ℝ × ℝ) :=
  {p | R.top = (p.2 : WithTop ℝ) ∧ R.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ R.right}

/-- Finite closed bottom side of `R` (empty if `R.bottom = ⊥`). -/
@[expose] def bottomSide (R : ExtRect) : Set (ℝ × ℝ) :=
  {p | R.bottom = (p.2 : WithBot ℝ) ∧ R.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ R.right}

/-- Finite closed left side of `R` (empty if `R.left = ⊥`). -/
@[expose] def leftSide (R : ExtRect) : Set (ℝ × ℝ) :=
  {p | R.left = (p.1 : WithBot ℝ) ∧ R.bottom ≤ (p.2 : WithBot ℝ) ∧ (p.2 : WithTop ℝ) ≤ R.top}

/-- Finite closed right side of `R` (empty if `R.right = ⊤`). -/
@[expose] def rightSide (R : ExtRect) : Set (ℝ × ℝ) :=
  {p | R.right = (p.1 : WithTop ℝ) ∧ R.bottom ≤ (p.2 : WithBot ℝ) ∧ (p.2 : WithTop ℝ) ≤ R.top}

/-- Every side of `R` either contains a point of `P` or lies at infinity. -/
@[expose] def SidesHitOrInf (R : ExtRect) (P : Finset (ℝ × ℝ)) : Prop :=
  (R.top = ⊤ ∨ ∃ p ∈ P, p ∈ R.topSide) ∧
  (R.bottom = ⊥ ∨ ∃ p ∈ P, p ∈ R.bottomSide) ∧
  (R.left = ⊥ ∨ ∃ p ∈ P, p ∈ R.leftSide) ∧
  (R.right = ⊤ ∨ ∃ p ∈ P, p ∈ R.rightSide)

/-- Every side of `R` is finite and contains a point of `P`. -/
@[expose] def AllSidesHit (R : ExtRect) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ R.topSide) ∧
  (∃ p ∈ P, p ∈ R.bottomSide) ∧
  (∃ p ∈ P, p ∈ R.leftSide) ∧
  (∃ p ∈ P, p ∈ R.rightSide)

/-- At least one finite side of `R` contains a point of `P`. -/
@[expose] def SomeSideHit (R : ExtRect) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ R.topSide) ∨
  (∃ p ∈ P, p ∈ R.bottomSide) ∨
  (∃ p ∈ P, p ∈ R.leftSide) ∨
  (∃ p ∈ P, p ∈ R.rightSide)

@[simp]
theorem mem_closedSet_ofRect {R : Rect} {p : ℝ × ℝ} :
    p ∈ (ofRect R).closedSet ↔ p ∈ R.closedSet := by
  simp [closedSet, ofRect, Rect.closedSet]

@[simp]
theorem mem_openSet_ofRect {R : Rect} {p : ℝ × ℝ} :
    p ∈ (ofRect R).openSet ↔ p ∈ R.openSet := by
  simp [openSet, ofRect, Rect.openSet]

end ExtRect

/-- Directional width between an outer upper side `o : WithTop ℝ` and inner upper side
`i : WithTop ℝ` (returns `⊤` when `o = ⊤`). -/
@[expose] def upperSideWidth (o i : WithTop ℝ) : WithTop ℝ :=
  match o, i with
  | ⊤, _ => ⊤
  | (a : ℝ), (b : ℝ) => ((a - b : ℝ) : WithTop ℝ)
  | (_ : ℝ), ⊤ => 0

/-- Directional width between an outer lower side `o : WithBot ℝ` and inner lower side
`i : WithBot ℝ` (returns `⊤` when `o = ⊥`). -/
@[expose] def lowerSideWidth (o i : WithBot ℝ) : WithTop ℝ :=
  match o, i with
  | ⊥, _ => ⊤
  | (a : ℝ), (b : ℝ) => ((b - a : ℝ) : WithTop ℝ)
  | (_ : ℝ), ⊥ => 0

/-- An extended axis-parallel rectangular annulus allowing outer (and matching uniform inner)
sides at infinity. -/
@[ext]
structure ExtRectAnnulus where
  /-- Outer extended rectangle. -/
  outer : ExtRect
  /-- Inner extended rectangle. -/
  inner : ExtRect
  /-- `outer.left ≤ inner.left`. -/
  left_le : outer.left ≤ inner.left
  /-- `inner.right ≤ outer.right`. -/
  right_le : inner.right ≤ outer.right
  /-- `outer.bottom ≤ inner.bottom`. -/
  bottom_le : outer.bottom ≤ inner.bottom
  /-- `inner.top ≤ outer.top`. -/
  top_le : inner.top ≤ outer.top

namespace ExtRectAnnulus

/-- Coerce a finite `RectAnnulus` into an `ExtRectAnnulus`. -/
@[expose] def ofRectAnnulus (A : RectAnnulus) : ExtRectAnnulus where
  outer := ExtRect.ofRect A.outer
  inner := ExtRect.ofRect A.inner
  left_le := WithBot.coe_le_coe.mpr A.left_le
  right_le := WithTop.coe_le_coe.mpr A.right_le
  bottom_le := WithBot.coe_le_coe.mpr A.bottom_le
  top_le := WithTop.coe_le_coe.mpr A.top_le

/-- Top-width in `WithTop ℝ`. -/
@[expose] def topWidth (A : ExtRectAnnulus) : WithTop ℝ := upperSideWidth A.outer.top A.inner.top

/-- Bottom-width in `WithTop ℝ`. -/
@[expose] def bottomWidth (A : ExtRectAnnulus) : WithTop ℝ :=
  lowerSideWidth A.outer.bottom A.inner.bottom

/-- Left-width in `WithTop ℝ`. -/
@[expose] def leftWidth (A : ExtRectAnnulus) : WithTop ℝ := lowerSideWidth A.outer.left A.inner.left

/-- Right-width in `WithTop ℝ`. -/
@[expose] def rightWidth (A : ExtRectAnnulus) : WithTop ℝ :=
  upperSideWidth A.outer.right A.inner.right

/-- Extended width in `WithTop ℝ`: minimum of the four directional widths. -/
@[expose] def extWidth (A : ExtRectAnnulus) : WithTop ℝ :=
  min (min A.topWidth A.bottomWidth) (min A.leftWidth A.rightWidth)

/-- Real width (exact whenever `A.extWidth ≠ ⊤`, e.g., for every valid empty annulus). -/
@[expose] def width (A : ExtRectAnnulus) : ℝ := A.extWidth.untopD 0

/-- Emptiness of an extended rectangular annulus with respect to `P`. -/
@[expose] def IsEmpty (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, p ∈ A.outer.openSet → p ∈ A.inner.closedSet

/-- Validity of an extended rectangular annulus with respect to `P`. -/
@[expose] def IsValid (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.inner.closedSet) ∧ (∃ p ∈ P, p ∉ A.inner.closedSet)

/-- Combined validity and emptiness predicate. -/
@[expose] def IsValidEmpty (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  A.IsEmpty P ∧ A.IsValid P

/-- Width-uniformity for an extended rectangular annulus: every finite side is inset by
`A.width` and every infinite outer side has a matching infinite inner side. -/
@[expose] def IsUniform (A : ExtRectAnnulus) : Prop :=
  A.inner.left = A.outer.left.map (· + A.width) ∧
  A.inner.right = A.outer.right.map (· - A.width) ∧
  A.inner.bottom = A.outer.bottom.map (· + A.width) ∧
  A.inner.top = A.outer.top.map (· - A.width)

/-- Top-anchored rectangular annulus: both outer and inner top sides contain a point of `P`. -/
@[expose] def IsTopAnchored (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.outer.topSide) ∧ (∃ p ∈ P, p ∈ A.inner.topSide)

/-- Bottom-anchored rectangular annulus. -/
@[expose] def IsBottomAnchored (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.outer.bottomSide) ∧ (∃ p ∈ P, p ∈ A.inner.bottomSide)

/-- Left-anchored rectangular annulus. -/
@[expose] def IsLeftAnchored (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.outer.leftSide) ∧ (∃ p ∈ P, p ∈ A.inner.leftSide)

/-- Right-anchored rectangular annulus. -/
@[expose] def IsRightAnchored (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  (∃ p ∈ P, p ∈ A.outer.rightSide) ∧ (∃ p ∈ P, p ∈ A.inner.rightSide)

/-- Optimality predicate over all valid empty extended rectangular annuli. -/
@[expose] def IsMaxWidth (A : ExtRectAnnulus) (P : Finset (ℝ × ℝ)) : Prop :=
  A.IsValidEmpty P ∧ ∀ B : ExtRectAnnulus, B.IsValidEmpty P → B.width ≤ A.width

/-- Every valid empty extended rectangular annulus has finite `extWidth`. -/
theorem extWidth_ne_top {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : A.extWidth ≠ ⊤ := by
  obtain ⟨hEmpty, _, ⟨q, hqP, hqOut⟩⟩ := hA
  have hqNotOpen : q ∉ A.outer.openSet := fun h => hqOut (hEmpty q hqP h)
  simp only [ExtRect.openSet, Set.mem_ofPred_eq, not_and_or, not_lt] at hqNotOpen
  intro htop
  have h1 : A.topWidth = ⊤ := by
    have : A.extWidth ≤ A.topWidth := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [htop] at this; exact top_le_iff.mp this
  have h2 : A.bottomWidth = ⊤ := by
    have : A.extWidth ≤ A.bottomWidth := le_trans (min_le_left _ _) (min_le_right _ _)
    rw [htop] at this; exact top_le_iff.mp this
  have h3 : A.leftWidth = ⊤ := by
    have : A.extWidth ≤ A.leftWidth := le_trans (min_le_right _ _) (min_le_left _ _)
    rw [htop] at this; exact top_le_iff.mp this
  have h4 : A.rightWidth = ⊤ := by
    have : A.extWidth ≤ A.rightWidth := le_trans (min_le_right _ _) (min_le_right _ _)
    rw [htop] at this; exact top_le_iff.mp this
  rcases hqNotOpen with hL | hR | hB | hT
  · cases hOL : A.outer.left with
    | bot => exact not_lt_of_ge hL (by rw [hOL]; exact WithBot.bot_lt_coe q.1)
    | coe a =>
      cases hIL : A.inner.left with
      | bot =>
        have := A.left_le
        rw [hOL, hIL] at this
        exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe b => simp [leftWidth, lowerSideWidth, hOL, hIL] at h3
  · cases hOR : A.outer.right with
    | top => exact not_lt_of_ge hR (by rw [hOR]; exact WithTop.coe_lt_top q.1)
    | coe a =>
      cases hIR : A.inner.right with
      | top =>
        have := A.right_le
        rw [hOR, hIR] at this
        exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
      | coe b => simp [rightWidth, upperSideWidth, hOR, hIR] at h4
  · cases hOB : A.outer.bottom with
    | bot => exact not_lt_of_ge hB (by rw [hOB]; exact WithBot.bot_lt_coe q.2)
    | coe a =>
      cases hIB : A.inner.bottom with
      | bot =>
        have := A.bottom_le
        rw [hOB, hIB] at this
        exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe b => simp [bottomWidth, lowerSideWidth, hOB, hIB] at h2
  · cases hOT : A.outer.top with
    | top => exact not_lt_of_ge hT (by rw [hOT]; exact WithTop.coe_lt_top q.2)
    | coe a =>
      cases hIT : A.inner.top with
      | top =>
        have := A.top_le
        rw [hOT, hIT] at this
        exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
      | coe b => simp [topWidth, upperSideWidth, hOT, hIT] at h1

/-- For a valid empty `ExtRectAnnulus`, `(A.width : WithTop ℝ) = A.extWidth`. -/
theorem coe_width {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : (A.width : WithTop ℝ) = A.extWidth := by
  cases h : A.extWidth with
  | top => exact absurd h (A.extWidth_ne_top hA)
  | coe w => simp [width, h]

/-- Directional width bounds for a valid empty `ExtRectAnnulus`. -/
theorem width_nonneg {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : 0 ≤ A.width := by
  have hcoe := A.coe_width hA
  rw [← WithTop.coe_le_coe, hcoe]
  simp only [extWidth, le_min_iff]
  have hUp : ∀ (o i : WithTop ℝ), i ≤ o → ((0 : ℝ) : WithTop ℝ) ≤ upperSideWidth o i := by
    intro o i hio
    cases o with
    | top => simp [upperSideWidth]
    | coe a =>
      cases i with
      | top => exact absurd hio (not_le_of_gt (WithTop.coe_lt_top a))
      | coe b =>
        exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (WithTop.coe_le_coe.mp hio))
  have hLo : ∀ (o i : WithBot ℝ), o ≤ i → ((0 : ℝ) : WithTop ℝ) ≤ lowerSideWidth o i := by
    intro o i hoi
    cases o with
    | bot => simp [lowerSideWidth]
    | coe a =>
      cases i with
      | bot => exact absurd hoi (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe b =>
        exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (WithBot.coe_le_coe.mp hoi))
  exact ⟨⟨hUp _ _ A.top_le, hLo _ _ A.bottom_le⟩, ⟨hLo _ _ A.left_le, hUp _ _ A.right_le⟩⟩

/-- `ofRectAnnulus` preserves `width`. -/
@[simp]
theorem width_ofRectAnnulus (A : RectAnnulus) : (ofRectAnnulus A).width = A.width := by
  have h : (ofRectAnnulus A).extWidth = (A.width : WithTop ℝ) := by
    simp [extWidth, topWidth, bottomWidth, leftWidth, rightWidth, upperSideWidth, lowerSideWidth,
      ofRectAnnulus, ExtRect.ofRect, RectAnnulus.width, RectAnnulus.topWidth,
      RectAnnulus.bottomWidth, RectAnnulus.leftWidth, RectAnnulus.rightWidth]
  simp [width, h]

/-- `ofRectAnnulus` preserves `IsValidEmpty`. -/
theorem isValidEmpty_ofRectAnnulus_iff (A : RectAnnulus) (P : Finset (ℝ × ℝ)) :
    (ofRectAnnulus A).IsValidEmpty P ↔ A.IsValidEmpty P := by
  simp [IsValidEmpty, IsEmpty, IsValid, RectAnnulus.IsValidEmpty, RectAnnulus.IsEmpty,
    RectAnnulus.IsValid, ofRectAnnulus]

/-- Every valid empty extended rectangular annulus is realized by a finite valid empty
`RectAnnulus` of the exact same width (preserving uniformity when `A.IsUniform`). -/
theorem exists_finite_rectAnnulus {A : ExtRectAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) :
    ∃ B : RectAnnulus, B.IsValidEmpty P ∧ B.width = A.width := by
  have hcoe := A.coe_width hA
  have hw0 := A.width_nonneg hA
  have hPne : P.Nonempty := let ⟨_, ⟨p, hp, _⟩, _⟩ := hA; ⟨p, hp⟩
  let fMax : ℝ × ℝ → ℝ := fun p => max |p.1| |p.2|
  let Pmax : ℝ := (P.image fMax).max' (hPne.image _)
  have hPM : ∀ p ∈ P, |p.1| ≤ Pmax ∧ |p.2| ≤ Pmax := fun p hp =>
    max_le_iff.mp (Finset.le_max' (P.image fMax) (fMax p) (Finset.mem_image_of_mem fMax hp))
  let optAbsTop : WithTop ℝ → ℝ := fun x => match x with | ⊤ => 0 | (a : ℝ) => |a|
  let optAbsBot : WithBot ℝ → ℝ := fun x => match x with | ⊥ => 0 | (a : ℝ) => |a|
  let Kout : ℝ := max (max (optAbsBot A.outer.left) (optAbsTop A.outer.right))
    (max (optAbsBot A.outer.bottom) (optAbsTop A.outer.top))
  let Kin : ℝ := max (max (optAbsBot A.inner.left) (optAbsTop A.inner.right))
    (max (optAbsBot A.inner.bottom) (optAbsTop A.inner.top))
  let K : ℝ := max (Pmax + A.width + 1) (max Kout Kin)
  have hKpos : Pmax + A.width + 1 ≤ K := le_max_left _ _
  let M : ℝ := K + A.width + 1
  let oL : ℝ := match A.outer.left with | ⊥ => -(M + A.width) | (a : ℝ) => a
  let oR : ℝ := match A.outer.right with | ⊤ => M + A.width | (a : ℝ) => a
  let oB : ℝ := match A.outer.bottom with | ⊥ => -(M + A.width) | (a : ℝ) => a
  let oT : ℝ := match A.outer.top with | ⊤ => M + A.width | (a : ℝ) => a
  let iL : ℝ := match A.inner.left with | ⊥ => -M | (a : ℝ) => a
  let iR : ℝ := match A.inner.right with | ⊤ => M | (a : ℝ) => a
  let iB : ℝ := match A.inner.bottom with | ⊥ => -M | (a : ℝ) => a
  let iT : ℝ := match A.inner.top with | ⊤ => M | (a : ℝ) => a
  have hPmax0 : 0 ≤ Pmax := by
    obtain ⟨p, hp⟩ := hPne; exact le_trans (abs_nonneg p.1) (hPM p hp).1
  have hAbsLeK : ∀ a : ℝ, |a| ≤ K → -M < a ∧ a < M := fun a ha => by
    have := abs_le.mp ha; constructor <;> linarith
  have hILK : ∀ a : ℝ, A.inner.left = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsBot A.inner.left ≤ Kin := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hIRK : ∀ a : ℝ, A.inner.right = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsTop A.inner.right ≤ Kin := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hIBK : ∀ a : ℝ, A.inner.bottom = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsBot A.inner.bottom ≤ Kin := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hITK : ∀ a : ℝ, A.inner.top = ↑a → |a| ≤ K := fun a ha => by
    have h1 : optAbsTop A.inner.top ≤ Kin := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : Kin ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    rw [ha] at h1; exact le_trans h1 h2
  have hIL_le_IR : iL ≤ iR := by
    cases h1 : A.inner.left with
    | bot =>
      cases h2 : A.inner.right with
      | top => simp only [iL, iR, h1, h2]; linarith
      | coe r =>
        simp only [iL, iR, h1, h2]
        linarith [(hAbsLeK r (hIRK r h2)).1]
    | coe l =>
      cases h2 : A.inner.right with
      | top =>
        simp only [iL, iR, h1, h2]
        linarith [(hAbsLeK l (hILK l h1)).2]
      | coe r =>
        simp only [iL, iR, h1, h2]
        exact A.inner.left_le_right l r h1 h2
  have hIB_le_IT : iB ≤ iT := by
    cases h1 : A.inner.bottom with
    | bot =>
      cases h2 : A.inner.top with
      | top => simp only [iB, iT, h1, h2]; linarith
      | coe t =>
        simp only [iB, iT, h1, h2]
        linarith [(hAbsLeK t (hITK t h2)).1]
    | coe b =>
      cases h2 : A.inner.top with
      | top =>
        simp only [iB, iT, h1, h2]
        linarith [(hAbsLeK b (hIBK b h1)).2]
      | coe t =>
        simp only [iB, iT, h1, h2]
        exact A.inner.bottom_le_top b t h1 h2
  have hOL_le_IL : oL + A.width ≤ iL := by
    cases h1 : A.outer.left with
    | bot =>
      cases h2 : A.inner.left with
      | bot => simp only [oL, iL, h1, h2]; linarith
      | coe l =>
        simp only [oL, iL, h1, h2]
        linarith [(hAbsLeK l (hILK l h2)).1]
    | coe a =>
      cases h2 : A.inner.left with
      | bot =>
        have := A.left_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe l =>
        simp only [oL, iL, h1, h2]
        have hle : (A.width : WithTop ℝ) ≤ A.leftWidth := by
          rw [hcoe]; exact le_trans (min_le_right _ _) (min_le_left _ _)
        simp only [leftWidth, lowerSideWidth, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hIR_le_OR : iR + A.width ≤ oR := by
    cases h1 : A.outer.right with
    | top =>
      cases h2 : A.inner.right with
      | top => simp only [oR, iR, h1, h2]; linarith
      | coe r =>
        simp only [oR, iR, h1, h2]
        linarith [(hAbsLeK r (hIRK r h2)).2]
    | coe a =>
      cases h2 : A.inner.right with
      | top =>
        have := A.right_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
      | coe r =>
        simp only [oR, iR, h1, h2]
        have hle : (A.width : WithTop ℝ) ≤ A.rightWidth := by
          rw [hcoe]; exact le_trans (min_le_right _ _) (min_le_right _ _)
        simp only [rightWidth, upperSideWidth, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hOB_le_IB : oB + A.width ≤ iB := by
    cases h1 : A.outer.bottom with
    | bot =>
      cases h2 : A.inner.bottom with
      | bot => simp only [oB, iB, h1, h2]; linarith
      | coe b =>
        simp only [oB, iB, h1, h2]
        linarith [(hAbsLeK b (hIBK b h2)).1]
    | coe a =>
      cases h2 : A.inner.bottom with
      | bot =>
        have := A.bottom_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe b =>
        simp only [oB, iB, h1, h2]
        have hle : (A.width : WithTop ℝ) ≤ A.bottomWidth := by
          rw [hcoe]; exact le_trans (min_le_left _ _) (min_le_right _ _)
        simp only [bottomWidth, lowerSideWidth, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  have hIT_le_OT : iT + A.width ≤ oT := by
    cases h1 : A.outer.top with
    | top =>
      cases h2 : A.inner.top with
      | top => simp only [oT, iT, h1, h2]; linarith
      | coe t =>
        simp only [oT, iT, h1, h2]
        linarith [(hAbsLeK t (hITK t h2)).2]
    | coe a =>
      cases h2 : A.inner.top with
      | top =>
        have := A.top_le; rw [h1, h2] at this
        exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
      | coe t =>
        simp only [oT, iT, h1, h2]
        have hle : (A.width : WithTop ℝ) ≤ A.topWidth := by
          rw [hcoe]; exact le_trans (min_le_left _ _) (min_le_left _ _)
        simp only [topWidth, upperSideWidth, h1, h2, WithTop.coe_le_coe] at hle
        linarith
  let B : RectAnnulus :=
    ⟨⟨oL, oR, oB, oT, by linarith, by linarith⟩,
     ⟨iL, iR, iB, iT, hIL_le_IR, hIB_le_IT⟩,
     by linarith, by linarith, by linarith, by linarith⟩
  have hInEq : ∀ p ∈ P, p ∈ B.inner.closedSet ↔ p ∈ A.inner.closedSet := fun p hp => by
    have ⟨hxP, hyP⟩ := hPM p hp
    have hxM : -M < p.1 ∧ p.1 < M := hAbsLeK p.1 (le_trans hxP (by linarith))
    have hyM : -M < p.2 ∧ p.2 < M := hAbsLeK p.2 (le_trans hyP (by linarith))
    simp only [B, Rect.closedSet, ExtRect.closedSet, Set.mem_ofPred_eq]
    have hL : iL ≤ p.1 ↔ A.inner.left ≤ (p.1 : WithBot ℝ) := by
      cases h : A.inner.left with
      | bot => simp only [iL, h, bot_le, iff_true]; linarith
      | coe a => simp [iL, h]
    have hR : p.1 ≤ iR ↔ (p.1 : WithTop ℝ) ≤ A.inner.right := by
      cases h : A.inner.right with
      | top => simp only [iR, h, le_top, iff_true]; linarith
      | coe a => simp [iR, h]
    have hB : iB ≤ p.2 ↔ A.inner.bottom ≤ (p.2 : WithBot ℝ) := by
      cases h : A.inner.bottom with
      | bot => simp only [iB, h, bot_le, iff_true]; linarith
      | coe a => simp [iB, h]
    have hT : p.2 ≤ iT ↔ (p.2 : WithTop ℝ) ≤ A.inner.top := by
      cases h : A.inner.top with
      | top => simp only [iT, h, le_top, iff_true]; linarith
      | coe a => simp [iT, h]
    tauto
  have hOutEq : ∀ p ∈ P, p ∈ B.outer.openSet ↔ p ∈ A.outer.openSet := fun p hp => by
    have ⟨hxP, hyP⟩ := hPM p hp
    have hxM : -(M + A.width) < p.1 ∧ p.1 < M + A.width := by
      have := hAbsLeK p.1 (le_trans hxP (by linarith))
      constructor <;> linarith
    have hyM : -(M + A.width) < p.2 ∧ p.2 < M + A.width := by
      have := hAbsLeK p.2 (le_trans hyP (by linarith))
      constructor <;> linarith
    simp only [B, Rect.openSet, ExtRect.openSet, Set.mem_ofPred_eq]
    have hL : oL < p.1 ↔ A.outer.left < (p.1 : WithBot ℝ) := by
      cases h : A.outer.left with
      | bot => simp only [oL, h, WithBot.bot_lt_coe, iff_true]; exact hxM.1
      | coe a => simp [oL, h]
    have hR : p.1 < oR ↔ (p.1 : WithTop ℝ) < A.outer.right := by
      cases h : A.outer.right with
      | top => simp only [oR, h, WithTop.coe_lt_top, iff_true]; exact hxM.2
      | coe a => simp [oR, h]
    have hB : oB < p.2 ↔ A.outer.bottom < (p.2 : WithBot ℝ) := by
      cases h : A.outer.bottom with
      | bot => simp only [oB, h, WithBot.bot_lt_coe, iff_true]; exact hyM.1
      | coe a => simp [oB, h]
    have hT : p.2 < oT ↔ (p.2 : WithTop ℝ) < A.outer.top := by
      cases h : A.outer.top with
      | top => simp only [oT, h, WithTop.coe_lt_top, iff_true]; exact hyM.2
      | coe a => simp [oT, h]
    tauto
  refine ⟨B, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp hOpen
    exact (hInEq p hp).mpr (hA.1 p hp ((hOutEq p hp).mp hOpen))
  · obtain ⟨p, hp, hIn⟩ := hA.2.1
    exact ⟨p, hp, (hInEq p hp).mpr hIn⟩
  · obtain ⟨q, hq, hOut⟩ := hA.2.2
    exact ⟨q, hq, fun h => hOut ((hInEq q hq).mp h)⟩
  · apply le_antisymm
    · -- B.width ≤ A.width: since extWidth = min of 4 widths, one of the 4 achieves A.width
      have hmin : A.topWidth = (A.width : WithTop ℝ) ∨ A.bottomWidth = (A.width : WithTop ℝ) ∨
          A.leftWidth = (A.width : WithTop ℝ) ∨ A.rightWidth = (A.width : WithTop ℝ) := by
        rcases min_choice (min A.topWidth A.bottomWidth) (min A.leftWidth A.rightWidth) with
          h1 | h1
        · rcases min_choice A.topWidth A.bottomWidth with h2 | h2
          · exact Or.inl (by rw [← h2, ← h1]; exact hcoe.symm)
          · exact Or.inr (Or.inl (by rw [← h2, ← h1]; exact hcoe.symm))
        · rcases min_choice A.leftWidth A.rightWidth with h2 | h2
          · exact Or.inr (Or.inr (Or.inl (by rw [← h2, ← h1]; exact hcoe.symm)))
          · exact Or.inr (Or.inr (Or.inr (by rw [← h2, ← h1]; exact hcoe.symm)))
      rcases hmin with h | h | h | h
      · cases h1 : A.outer.top with
        | top => simp [topWidth, upperSideWidth, h1] at h
        | coe a =>
          cases h2 : A.inner.top with
          | top =>
            have := A.top_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
          | coe b =>
            simp only [topWidth, upperSideWidth, h1, h2, WithTop.coe_eq_coe] at h
            calc B.width ≤ B.topWidth := le_trans (min_le_left _ _) (min_le_left _ _)
              _ = A.width := by simp [B, RectAnnulus.topWidth, oT, iT, h1, h2, h]
      · cases h1 : A.outer.bottom with
        | bot => simp [bottomWidth, lowerSideWidth, h1] at h
        | coe a =>
          cases h2 : A.inner.bottom with
          | bot =>
            have := A.bottom_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
          | coe b =>
            simp only [bottomWidth, lowerSideWidth, h1, h2, WithTop.coe_eq_coe] at h
            calc B.width ≤ B.bottomWidth := le_trans (min_le_left _ _) (min_le_right _ _)
              _ = A.width := by simp [B, RectAnnulus.bottomWidth, oB, iB, h1, h2, h]
      · cases h1 : A.outer.left with
        | bot => simp [leftWidth, lowerSideWidth, h1] at h
        | coe a =>
          cases h2 : A.inner.left with
          | bot =>
            have := A.left_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithBot.bot_lt_coe a))
          | coe b =>
            simp only [leftWidth, lowerSideWidth, h1, h2, WithTop.coe_eq_coe] at h
            calc B.width ≤ B.leftWidth := le_trans (min_le_right _ _) (min_le_left _ _)
              _ = A.width := by simp [B, RectAnnulus.leftWidth, oL, iL, h1, h2, h]
      · cases h1 : A.outer.right with
        | top => simp [rightWidth, upperSideWidth, h1] at h
        | coe a =>
          cases h2 : A.inner.right with
          | top =>
            have := A.right_le; rw [h1, h2] at this
            exact absurd this (not_le_of_gt (WithTop.coe_lt_top a))
          | coe b =>
            simp only [rightWidth, upperSideWidth, h1, h2, WithTop.coe_eq_coe] at h
            calc B.width ≤ B.rightWidth := le_trans (min_le_right _ _) (min_le_right _ _)
              _ = A.width := by simp [B, RectAnnulus.rightWidth, oR, iR, h1, h2, h]
    · simp only [B, RectAnnulus.width, RectAnnulus.topWidth, RectAnnulus.bottomWidth,
        RectAnnulus.leftWidth, RectAnnulus.rightWidth, le_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end ExtRectAnnulus

/-! ### Semantic API lemmas for rectangular carriers -/

namespace Rect

/-- Membership characterization for `Rect.closedSet`. -/
theorem mem_closedSet_iff {R : Rect} {p : ℝ × ℝ} :
    p ∈ R.closedSet ↔ R.left ≤ p.1 ∧ p.1 ≤ R.right ∧ R.bottom ≤ p.2 ∧ p.2 ≤ R.top :=
  Iff.rfl

/-- Membership characterization for `Rect.openSet`. -/
theorem mem_openSet_iff {R : Rect} {p : ℝ × ℝ} :
    p ∈ R.openSet ↔ R.left < p.1 ∧ p.1 < R.right ∧ R.bottom < p.2 ∧ p.2 < R.top :=
  Iff.rfl

end Rect

namespace RectAnnulus

/-- Top width equals `outer.top - inner.top`. -/
theorem topWidth_eq_sub (A : RectAnnulus) : A.topWidth = A.outer.top - A.inner.top := rfl

/-- Bottom width equals `inner.bottom - outer.bottom`. -/
theorem bottomWidth_eq_sub (A : RectAnnulus) : A.bottomWidth = A.inner.bottom - A.outer.bottom :=
  rfl

/-- Left width equals `inner.left - outer.left`. -/
theorem leftWidth_eq_sub (A : RectAnnulus) : A.leftWidth = A.inner.left - A.outer.left := rfl

/-- Right width equals `outer.right - inner.right`. -/
theorem rightWidth_eq_sub (A : RectAnnulus) : A.rightWidth = A.outer.right - A.inner.right := rfl

/-- Width equals the minimum of the four directional widths. -/
theorem width_eq_min (A : RectAnnulus) :
    A.width = min (min A.topWidth A.bottomWidth) (min A.leftWidth A.rightWidth) := rfl

end RectAnnulus

namespace ExtRect

/-- Membership characterization for `ExtRect.closedSet`. -/
theorem mem_closedSet_iff {R : ExtRect} {p : ℝ × ℝ} :
    p ∈ R.closedSet ↔
      R.left ≤ (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) ≤ R.right ∧
      R.bottom ≤ (p.2 : WithBot ℝ) ∧ (p.2 : WithTop ℝ) ≤ R.top :=
  Iff.rfl

/-- Membership characterization for `ExtRect.openSet`. -/
theorem mem_openSet_iff {R : ExtRect} {p : ℝ × ℝ} :
    p ∈ R.openSet ↔
      R.left < (p.1 : WithBot ℝ) ∧ (p.1 : WithTop ℝ) < R.right ∧
      R.bottom < (p.2 : WithBot ℝ) ∧ (p.2 : WithTop ℝ) < R.top :=
  Iff.rfl

@[simp] theorem ofRect_left (R : Rect) : (ofRect R).left = (R.left : WithBot ℝ) := rfl
@[simp] theorem ofRect_right (R : Rect) : (ofRect R).right = (R.right : WithTop ℝ) := rfl
@[simp] theorem ofRect_bottom (R : Rect) : (ofRect R).bottom = (R.bottom : WithBot ℝ) := rfl
@[simp] theorem ofRect_top (R : Rect) : (ofRect R).top = (R.top : WithTop ℝ) := rfl

end ExtRect

@[simp] theorem upperSideWidth_top (i : WithTop ℝ) : upperSideWidth ⊤ i = ⊤ := rfl

@[simp] theorem upperSideWidth_coe_top (a : ℝ) :
    upperSideWidth (a : WithTop ℝ) ⊤ = 0 := rfl

@[simp] theorem upperSideWidth_coe_coe (a b : ℝ) :
    upperSideWidth (a : WithTop ℝ) (b : WithTop ℝ) = ((a - b : ℝ) : WithTop ℝ) := rfl

@[simp] theorem lowerSideWidth_bot (i : WithBot ℝ) : lowerSideWidth ⊥ i = ⊤ := rfl

@[simp] theorem lowerSideWidth_coe_bot (a : ℝ) :
    lowerSideWidth (a : WithBot ℝ) ⊥ = 0 := rfl

@[simp] theorem lowerSideWidth_coe_coe (a b : ℝ) :
    lowerSideWidth (a : WithBot ℝ) (b : WithBot ℝ) = ((b - a : ℝ) : WithTop ℝ) := rfl

namespace ExtRectAnnulus

/-- Top width in `WithTop ℝ`. -/
theorem topWidth_eq_upper (A : ExtRectAnnulus) :
    A.topWidth = upperSideWidth A.outer.top A.inner.top := rfl

/-- Bottom width in `WithTop ℝ`. -/
theorem bottomWidth_eq_lower (A : ExtRectAnnulus) :
    A.bottomWidth = lowerSideWidth A.outer.bottom A.inner.bottom := rfl

/-- Left width in `WithTop ℝ`. -/
theorem leftWidth_eq_lower (A : ExtRectAnnulus) :
    A.leftWidth = lowerSideWidth A.outer.left A.inner.left := rfl

/-- Right width in `WithTop ℝ`. -/
theorem rightWidth_eq_upper (A : ExtRectAnnulus) :
    A.rightWidth = upperSideWidth A.outer.right A.inner.right := rfl

/-- Extended width equals the minimum of the four directional widths. -/
theorem extWidth_eq_min (A : ExtRectAnnulus) :
    A.extWidth = min (min A.topWidth A.bottomWidth) (min A.leftWidth A.rightWidth) := rfl

/-- Real width equals `A.extWidth.untopD 0`. -/
theorem width_eq_untopD (A : ExtRectAnnulus) : A.width = A.extWidth.untopD 0 := rfl

/-- When `A.extWidth = (w : WithTop ℝ)`, the real width equals `w`. -/
theorem width_eq_of_extWidth {A : ExtRectAnnulus} {w : ℝ}
    (h : A.extWidth = (w : WithTop ℝ)) : A.width = w := by
  rw [width, h]; rfl

/-- Uniformity characterization for `ExtRectAnnulus`. -/
theorem isUniform_iff {A : ExtRectAnnulus} :
    A.IsUniform ↔
      A.inner.left = A.outer.left.map (· + A.width) ∧
      A.inner.right = A.outer.right.map (· - A.width) ∧
      A.inner.bottom = A.outer.bottom.map (· + A.width) ∧
      A.inner.top = A.outer.top.map (· - A.width) :=
  Iff.rfl

end ExtRectAnnulus

end Papers.arxiv_1811_06217
