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

public import Papers.arxiv_1811_06217.CostModel
public import Papers.arxiv_1811_06217.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empty Square Annulus Configurations and Axis-Parallel Strips

This module formalizes Observation 1 (`obs:sq_conf`, `main.tex:317–337`) and Case (iii)
(`main.tex:381–385`) of Sang Won Bae, Arpita Baral, and Priya Ranjan Sinha Mahapatra,
*"Maximum-Width Empty Square and Rectangular Annulus"* (`arXiv:1811.06217`):

* The constructive tightening reduction for Observation 1 (`exists_canonical_extSquareAnnulus_ge`),
  showing that every valid empty square annulus has width bounded above by a canonical extended
  square annulus in Case (i) (opposite outer sides + inner boundary hit), Case (ii) (tight
  axis-parallel L-shaped corridor), or Case (iii) (tight axis-parallel strip).
* Case (iii): `O(n)`-time widest empty axis-parallel strip given sorted point lists
  (`computeWidestStripGivenSorted`).

## Main definitions

* `SquareAnnulus.HasOppositeOuterPoints`, `ExtSquareAnnulus.IsCanonicalConfig`: the three
  canonical configurations of Observation 1.
* `maxGapScan`, `computeWidestStripGivenSorted`: Case (iii) widest empty strip.

## Main results

* `exists_canonical_extSquareAnnulus_ge`: constructive tightening reduction for Observation 1.
* `obs_sq_conf_of_exists`: Observation 1 (`obs:sq_conf`) given existence of a maximum-width
  square annulus (existence is proved unconditionally in `SquareAnnulus.lean`).
* `computeWidestStripGivenSorted_spec`, `computeWidestStripGivenSorted_time`,
  `computeWidestStripGivenSorted_space`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Canonical Configurations (Observation 1) -/

/-- A pair of opposite sides of `A.outerSquare` (top & bottom, or left & right) each contain a
point of `P`. -/
@[expose] def SquareAnnulus.HasOppositeOuterPoints (A : SquareAnnulus)
    (P : Finset (ℝ × ℝ)) : Prop :=
  ((∃ p ∈ P, p ∈ A.outerSquare.topSide) ∧ (∃ q ∈ P, q ∈ A.outerSquare.bottomSide)) ∨
  ((∃ p ∈ P, p ∈ A.outerSquare.leftSide) ∧ (∃ q ∈ P, q ∈ A.outerSquare.rightSide))

/-- An extended square annulus satisfies one of the three canonical configurations (i), (ii), (iii)
of Observation 1 (`obs:sq_conf`). -/
@[expose] def ExtSquareAnnulus.IsCanonicalConfig (E : ExtSquareAnnulus)
    (P : Finset (ℝ × ℝ)) : Prop :=
  match E with
  | .finite A => A.innerSquare.HasBoundaryPoint P ∧ A.HasOppositeOuterPoints P
  | .lCorridor L => L.IsTight P
  | .strip S => S.IsTight P

/-! ### Coordinate Symmetries for Square Annuli -/

private def reflectXPt (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

private def reflectYPt (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

private def reflectXSq (A : SquareAnnulus) : SquareAnnulus :=
  ⟨reflectXPt A.center, A.innerRadius, A.outerRadius, A.innerRadius_nonneg, A.inner_le_outer⟩

private def reflectYSq (A : SquareAnnulus) : SquareAnnulus :=
  ⟨reflectYPt A.center, A.innerRadius, A.outerRadius, A.innerRadius_nonneg, A.inner_le_outer⟩

private def swapSq (A : SquareAnnulus) : SquareAnnulus :=
  ⟨A.center.swap, A.innerRadius, A.outerRadius, A.innerRadius_nonneg, A.inner_le_outer⟩

private def Quadrant.reflectX : Quadrant → Quadrant
  | .topRight => .topLeft
  | .topLeft => .topRight
  | .bottomLeft => .bottomRight
  | .bottomRight => .bottomLeft

private def Quadrant.reflectY : Quadrant → Quadrant
  | .topRight => .bottomRight
  | .topLeft => .bottomLeft
  | .bottomLeft => .topLeft
  | .bottomRight => .topRight

private def Quadrant.swapAxes : Quadrant → Quadrant
  | .topRight => .topRight
  | .topLeft => .bottomRight
  | .bottomLeft => .bottomLeft
  | .bottomRight => .topLeft

private def StripOrientation.swap : StripOrientation → StripOrientation
  | .horizontal => .vertical
  | .vertical => .horizontal

private def reflectXExt : ExtSquareAnnulus → ExtSquareAnnulus
  | .finite A => .finite (reflectXSq A)
  | .lCorridor L => .lCorridor ⟨L.quadrant.reflectX, reflectXPt L.corner, L.width, L.width_nonneg⟩
  | .strip S =>
    match S.orientation with
    | .horizontal => .strip S
    | .vertical => .strip ⟨.vertical, -S.hi, -S.lo, by linarith [S.lo_le_hi]⟩

private def reflectYExt : ExtSquareAnnulus → ExtSquareAnnulus
  | .finite A => .finite (reflectYSq A)
  | .lCorridor L => .lCorridor ⟨L.quadrant.reflectY, reflectYPt L.corner, L.width, L.width_nonneg⟩
  | .strip S =>
    match S.orientation with
    | .horizontal => .strip ⟨.horizontal, -S.hi, -S.lo, by linarith [S.lo_le_hi]⟩
    | .vertical => .strip S

private def swapExt : ExtSquareAnnulus → ExtSquareAnnulus
  | .finite A => .finite (swapSq A)
  | .lCorridor L => .lCorridor ⟨L.quadrant.swapAxes, L.corner.swap, L.width, L.width_nonneg⟩
  | .strip S => .strip ⟨S.orientation.swap, S.lo, S.hi, S.lo_le_hi⟩

private theorem reflectXPt_invol (p : ℝ × ℝ) : reflectXPt (reflectXPt p) = p := by
  ext <;> simp [reflectXPt]

private theorem reflectYPt_invol (p : ℝ × ℝ) : reflectYPt (reflectYPt p) = p := by
  ext <;> simp [reflectYPt]

private theorem dist_reflectXPt (p q : ℝ × ℝ) : dist (reflectXPt p) (reflectXPt q) = dist p q := by
  simp only [dist_prod_eq_max_abs, reflectXPt]
  congr 1
  rw [show -p.1 - -q.1 = -(p.1 - q.1) by ring, abs_neg]

private theorem dist_reflectYPt (p q : ℝ × ℝ) : dist (reflectYPt p) (reflectYPt q) = dist p q := by
  simp only [dist_prod_eq_max_abs, reflectYPt]
  congr 1
  rw [show -p.2 - -q.2 = -(p.2 - q.2) by ring, abs_neg]

private theorem dist_swapPt (p q : ℝ × ℝ) : dist p.swap q.swap = dist p q := by
  simp only [dist_prod_eq_max_abs, Prod.swap, max_comm]

private theorem sx_reflectX (q : Quadrant) : q.reflectX.sx = -q.sx := by
  cases q <;> norm_num [Quadrant.reflectX, Quadrant.sx_topRight, Quadrant.sx_topLeft,
    Quadrant.sx_bottomLeft, Quadrant.sx_bottomRight]

private theorem sy_reflectX (q : Quadrant) : q.reflectX.sy = q.sy := by
  cases q <;> rfl

private theorem sx_reflectY (q : Quadrant) : q.reflectY.sx = q.sx := by
  cases q <;> rfl

private theorem sy_reflectY (q : Quadrant) : q.reflectY.sy = -q.sy := by
  cases q <;> norm_num [Quadrant.reflectY, Quadrant.sy_topRight, Quadrant.sy_topLeft,
    Quadrant.sy_bottomLeft, Quadrant.sy_bottomRight]

private theorem sx_swapAxes (q : Quadrant) : q.swapAxes.sx = q.sy := by
  cases q <;> rfl

private theorem sy_swapAxes (q : Quadrant) : q.swapAxes.sy = q.sx := by
  cases q <;> rfl

private theorem width_reflectXExt (E : ExtSquareAnnulus) : (reflectXExt E).width = E.width := by
  cases E with
  | finite A => rfl
  | lCorridor L => rfl
  | strip S => cases h : S.orientation <;> simp [reflectXExt, AxisStrip.width_eq_sub, h]; ring

private theorem width_reflectYExt (E : ExtSquareAnnulus) : (reflectYExt E).width = E.width := by
  cases E with
  | finite A => rfl
  | lCorridor L => rfl
  | strip S => cases h : S.orientation <;> simp [reflectYExt, AxisStrip.width_eq_sub, h]; ring

private theorem width_swapExt (E : ExtSquareAnnulus) : (swapExt E).width = E.width := by
  cases E <;> rfl

private theorem reflectXSq_validEmpty {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : (reflectXSq A).IsValidEmpty (P.image reflectXPt) := by
  refine ⟨fun q hq hOpen => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have : dist p A.center < A.outerRadius := by simpa [reflectXSq, Square.mem_openSet_dist_iff,
      dist_reflectXPt] using hOpen
    have hIn := hA.1 p hp this
    simpa [reflectXSq, Square.mem_closedSet_dist_iff, dist_reflectXPt] using hIn
  · obtain ⟨p, hp, hIn⟩ := hA.2.1
    exact ⟨reflectXPt p, Finset.mem_image_of_mem _ hp, by
      simpa [reflectXSq, Square.mem_closedSet_dist_iff, dist_reflectXPt] using hIn⟩
  · obtain ⟨p, hp, hOut⟩ := hA.2.2
    exact ⟨reflectXPt p, Finset.mem_image_of_mem _ hp, fun h => hOut (by
      simpa [reflectXSq, Square.mem_closedSet_dist_iff, dist_reflectXPt] using h)⟩

private theorem reflectYSq_validEmpty {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : (reflectYSq A).IsValidEmpty (P.image reflectYPt) := by
  refine ⟨fun q hq hOpen => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have : dist p A.center < A.outerRadius := by simpa [reflectYSq, Square.mem_openSet_dist_iff,
      dist_reflectYPt] using hOpen
    have hIn := hA.1 p hp this
    simpa [reflectYSq, Square.mem_closedSet_dist_iff, dist_reflectYPt] using hIn
  · obtain ⟨p, hp, hIn⟩ := hA.2.1
    exact ⟨reflectYPt p, Finset.mem_image_of_mem _ hp, by
      simpa [reflectYSq, Square.mem_closedSet_dist_iff, dist_reflectYPt] using hIn⟩
  · obtain ⟨p, hp, hOut⟩ := hA.2.2
    exact ⟨reflectYPt p, Finset.mem_image_of_mem _ hp, fun h => hOut (by
      simpa [reflectYSq, Square.mem_closedSet_dist_iff, dist_reflectYPt] using h)⟩

private theorem swapSq_validEmpty {A : SquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hA : A.IsValidEmpty P) : (swapSq A).IsValidEmpty (P.image Prod.swap) := by
  refine ⟨fun q hq hOpen => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have : dist p A.center < A.outerRadius := by simpa [swapSq, Square.mem_openSet_dist_iff,
      dist_swapPt] using hOpen
    have hIn := hA.1 p hp this
    simpa [swapSq, Square.mem_closedSet_dist_iff, dist_swapPt] using hIn
  · obtain ⟨p, hp, hIn⟩ := hA.2.1
    exact ⟨p.swap, Finset.mem_image_of_mem _ hp, by
      simpa [swapSq, Square.mem_closedSet_dist_iff, dist_swapPt] using hIn⟩
  · obtain ⟨p, hp, hOut⟩ := hA.2.2
    exact ⟨p.swap, Finset.mem_image_of_mem _ hp, fun h => hOut (by
      simpa [swapSq, Square.mem_closedSet_dist_iff, dist_swapPt] using h)⟩

private theorem reflectXExt_preserves {E : ExtSquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hE : E.IsValidEmpty (P.image reflectXPt))
    (hC : E.IsCanonicalConfig (P.image reflectXPt)) :
    (reflectXExt E).IsValidEmpty P ∧ (reflectXExt E).IsCanonicalConfig P := by
  have hImg : (P.image reflectXPt).image reflectXPt = P := by
    ext p; simp only [Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; rwa [reflectXPt_invol]
    · intro hp; exact ⟨reflectXPt p, ⟨p, hp, rfl⟩, reflectXPt_invol p⟩
  cases E with
  | finite A =>
    have hVE : (reflectXSq A).IsValidEmpty P := by
      rw [← hImg]; exact reflectXSq_validEmpty hE
    refine ⟨hVE, ?_, ?_⟩
    · obtain ⟨q, hq, hbd⟩ := hC.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      simp only [reflectXSq, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius,
        Square.mem_topSide_iff, Square.mem_bottomSide_iff, Square.mem_leftSide_iff,
        Square.mem_rightSide_iff, reflectXPt] at hbd ⊢
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by
          rw [show p.1 - -A.center.1 = -(-p.1 - A.center.1) by ring, abs_neg]; exact h2⟩
      · exact Or.inr (Or.inl ⟨h1, by
          rw [show p.1 - -A.center.1 = -(-p.1 - A.center.1) by ring, abs_neg]; exact h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h2⟩))
    · rcases hC.2 with ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩ | ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      · obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        left
        refine ⟨⟨p1, hp1, ?_⟩, ⟨p2, hp2, ?_⟩⟩
        · simp only [reflectXSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff, reflectXPt] at h1 ⊢
          exact ⟨h1.1, by
            rw [show p1.1 - -A.center.1 = -(-p1.1 - A.center.1) by ring, abs_neg]; exact h1.2⟩
        · simp only [reflectXSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_bottomSide_iff, reflectXPt] at h2 ⊢
          exact ⟨h2.1, by
            rw [show p2.1 - -A.center.1 = -(-p2.1 - A.center.1) by ring, abs_neg]; exact h2.2⟩
      · obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        right
        refine ⟨⟨p2, hp2, ?_⟩, ⟨p1, hp1, ?_⟩⟩
        · simp only [reflectXSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_leftSide_iff, Square.mem_rightSide_iff, reflectXPt] at h2 ⊢
          exact ⟨by linarith, h2.2⟩
        · simp only [reflectXSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_leftSide_iff, Square.mem_rightSide_iff, reflectXPt] at h1 ⊢
          exact ⟨by linarith, h1.2⟩
  | lCorridor L =>
    have hmulX : ∀ p : ℝ × ℝ,
        L.quadrant.reflectX.sx * (p.1 - (reflectXPt L.corner).1) =
          L.quadrant.sx * ((reflectXPt p).1 - L.corner.1) := fun p => by
      simp only [sx_reflectX, reflectXPt]; ring
    have hmulY : ∀ p : ℝ × ℝ,
        L.quadrant.reflectX.sy * (p.2 - (reflectXPt L.corner).2) =
          L.quadrant.sy * ((reflectXPt p).2 - L.corner.2) := fun p => by
      simp only [sy_reflectX, reflectXPt]
    refine ⟨⟨fun p hp ho => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hIn := hE.1 (reflectXPt p) (Finset.mem_image_of_mem _ hp)
        ⟨by simpa [hmulX] using ho.1, by simpa [hmulY] using ho.2⟩
      exact ⟨by simpa [hmulX] using hIn.1, by simpa [hmulY] using hIn.2⟩
    · obtain ⟨q, hq, hIn⟩ := hE.2.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [hmulX] using hIn.1, by simpa [hmulY] using hIn.2⟩
    · obtain ⟨q, hq, hOut⟩ := hE.2.2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, fun h => hOut ⟨by simpa [hmulX] using h.1, by simpa [hmulY] using h.2⟩⟩
    · obtain ⟨q, hq, hr⟩ := hC.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, hr.1, by simpa [hmulX] using hr.2⟩
    · obtain ⟨q, hq, hr⟩ := hC.2.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simp only [reflectXPt] at hr ⊢; linarith [hr.1], by simpa [hmulY] using hr.2⟩
    · obtain ⟨q, hq, hr⟩ := hC.2.2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      rcases hr with h1 | h2
      · exact Or.inl ⟨by simpa [hmulY] using h1.1, by simpa [hmulX] using h1.2⟩
      · exact Or.inr ⟨by simpa [hmulX] using h2.1, by simpa [hmulY] using h2.2⟩
  | strip S =>
    cases hOri : S.orientation with
    | horizontal =>
      simp only [reflectXExt, hOri,
        ExtSquareAnnulus.isValidEmpty_strip_iff,
        ExtSquareAnnulus.IsCanonicalConfig, AxisStrip.isValidEmpty_iff, AxisStrip.isEmpty_iff,
        AxisStrip.isValid_iff, AxisStrip.isTight_iff, AxisStrip.coord_horizontal] at hE hC ⊢
      refine ⟨⟨fun p hp => hE.1 (reflectXPt p) (Finset.mem_image_of_mem _ hp), ?_, ?_, ?_⟩, ?_, ?_⟩
      · obtain ⟨q, hq, h⟩ := hE.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, h⟩
      · obtain ⟨q, hq, h⟩ := hE.2.2.1
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, h⟩
      · obtain ⟨q1, hq1, q2, hq2, hne⟩ := hE.2.2.2
        obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        exact ⟨p1, hp1, p2, hp2, fun h => hne (by rw [h])⟩
      · obtain ⟨q, hq, h⟩ := hC.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, h⟩
      · obtain ⟨q, hq, h⟩ := hC.2; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, h⟩
    | vertical =>
      simp only [reflectXExt, hOri,
        ExtSquareAnnulus.isValidEmpty_strip_iff,
        ExtSquareAnnulus.IsCanonicalConfig, AxisStrip.isValidEmpty_iff, AxisStrip.isEmpty_iff,
        AxisStrip.isValid_iff, AxisStrip.isTight_iff,
        AxisStrip.coord_vertical] at hE hC ⊢
      refine ⟨⟨fun p hp ⟨h1, h2⟩ => hE.1 (reflectXPt p) (Finset.mem_image_of_mem _ hp)
        ⟨by simp [reflectXPt]; linarith, by simp [reflectXPt]; linarith⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
      · obtain ⟨q, hq, h⟩ := hE.2.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectXPt] at h; linarith⟩
      · obtain ⟨q, hq, h⟩ := hE.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectXPt] at h; linarith⟩
      · obtain ⟨q1, hq1, q2, hq2, hne⟩ := hE.2.2.2
        obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        exact ⟨p1, hp1, p2, hp2, fun h => hne (by rw [h])⟩
      · obtain ⟨q, hq, h⟩ := hC.2; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectXPt] at h; linarith⟩
      · obtain ⟨q, hq, h⟩ := hC.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectXPt] at h; linarith⟩

private theorem reflectYExt_preserves {E : ExtSquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hE : E.IsValidEmpty (P.image reflectYPt))
    (hC : E.IsCanonicalConfig (P.image reflectYPt)) :
    (reflectYExt E).IsValidEmpty P ∧ (reflectYExt E).IsCanonicalConfig P := by
  have hImg : (P.image reflectYPt).image reflectYPt = P := by
    ext p; simp only [Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; rwa [reflectYPt_invol]
    · intro hp; exact ⟨reflectYPt p, ⟨p, hp, rfl⟩, reflectYPt_invol p⟩
  cases E with
  | finite A =>
    have hVE : (reflectYSq A).IsValidEmpty P := by
      rw [← hImg]; exact reflectYSq_validEmpty hE
    refine ⟨hVE, ?_, ?_⟩
    · obtain ⟨q, hq, hbd⟩ := hC.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      simp only [reflectYSq, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius,
        Square.mem_topSide_iff, Square.mem_bottomSide_iff, Square.mem_leftSide_iff,
        Square.mem_rightSide_iff, reflectYPt] at hbd ⊢
      rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, by
          rw [show p.2 - -A.center.2 = -(-p.2 - A.center.2) by ring, abs_neg]; exact h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, by
          rw [show p.2 - -A.center.2 = -(-p.2 - A.center.2) by ring, abs_neg]; exact h2⟩))
    · rcases hC.2 with ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩ | ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      · obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        left
        refine ⟨⟨p2, hp2, ?_⟩, ⟨p1, hp1, ?_⟩⟩
        · simp only [reflectYSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff, Square.mem_bottomSide_iff, reflectYPt] at h2 ⊢
          exact ⟨by linarith, h2.2⟩
        · simp only [reflectYSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff, Square.mem_bottomSide_iff, reflectYPt] at h1 ⊢
          exact ⟨by linarith, h1.2⟩
      · obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        right
        refine ⟨⟨p1, hp1, ?_⟩, ⟨p2, hp2, ?_⟩⟩
        · simp only [reflectYSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_leftSide_iff, reflectYPt] at h1 ⊢
          exact ⟨h1.1, by
            rw [show p1.2 - -A.center.2 = -(-p1.2 - A.center.2) by ring, abs_neg]; exact h1.2⟩
        · simp only [reflectYSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_rightSide_iff, reflectYPt] at h2 ⊢
          exact ⟨h2.1, by
            rw [show p2.2 - -A.center.2 = -(-p2.2 - A.center.2) by ring, abs_neg]; exact h2.2⟩
  | lCorridor L =>
    have hmulX : ∀ p : ℝ × ℝ,
        L.quadrant.reflectY.sx * (p.1 - (reflectYPt L.corner).1) =
          L.quadrant.sx * ((reflectYPt p).1 - L.corner.1) := fun p => by
      simp only [sx_reflectY, reflectYPt]
    have hmulY : ∀ p : ℝ × ℝ,
        L.quadrant.reflectY.sy * (p.2 - (reflectYPt L.corner).2) =
          L.quadrant.sy * ((reflectYPt p).2 - L.corner.2) := fun p => by
      simp only [sy_reflectY, reflectYPt]; ring
    refine ⟨⟨fun p hp ho => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hIn := hE.1 (reflectYPt p) (Finset.mem_image_of_mem _ hp)
        ⟨by simpa [hmulX] using ho.1, by simpa [hmulY] using ho.2⟩
      exact ⟨by simpa [hmulX] using hIn.1, by simpa [hmulY] using hIn.2⟩
    · obtain ⟨q, hq, hIn⟩ := hE.2.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [hmulX] using hIn.1, by simpa [hmulY] using hIn.2⟩
    · obtain ⟨q, hq, hOut⟩ := hE.2.2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, fun h => hOut ⟨by simpa [hmulX] using h.1, by simpa [hmulY] using h.2⟩⟩
    · obtain ⟨q, hq, hr⟩ := hC.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simp only [reflectYPt] at hr ⊢; linarith [hr.1], by simpa [hmulX] using hr.2⟩
    · obtain ⟨q, hq, hr⟩ := hC.2.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, hr.1, by simpa [hmulY] using hr.2⟩
    · obtain ⟨q, hq, hr⟩ := hC.2.2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      rcases hr with h1 | h2
      · exact Or.inl ⟨by simpa [hmulY] using h1.1, by simpa [hmulX] using h1.2⟩
      · exact Or.inr ⟨by simpa [hmulX] using h2.1, by simpa [hmulY] using h2.2⟩
  | strip S =>
    cases hOri : S.orientation with
    | vertical =>
      simp only [reflectYExt, hOri,
        ExtSquareAnnulus.isValidEmpty_strip_iff,
        ExtSquareAnnulus.IsCanonicalConfig, AxisStrip.isValidEmpty_iff, AxisStrip.isEmpty_iff,
        AxisStrip.isValid_iff, AxisStrip.isTight_iff,
        AxisStrip.coord_vertical] at hE hC ⊢
      refine ⟨⟨fun p hp => hE.1 (reflectYPt p) (Finset.mem_image_of_mem _ hp), ?_, ?_, ?_⟩, ?_, ?_⟩
      · obtain ⟨q, hq, h⟩ := hE.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, h⟩
      · obtain ⟨q, hq, h⟩ := hE.2.2.1
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, h⟩
      · obtain ⟨q1, hq1, q2, hq2, hne⟩ := hE.2.2.2
        obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        exact ⟨p1, hp1, p2, hp2, fun h => hne (by rw [h])⟩
      · obtain ⟨q, hq, h⟩ := hC.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, h⟩
      · obtain ⟨q, hq, h⟩ := hC.2; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq; exact ⟨p, hp, h⟩
    | horizontal =>
      simp only [reflectYExt, hOri,
        ExtSquareAnnulus.isValidEmpty_strip_iff,
        ExtSquareAnnulus.IsCanonicalConfig, AxisStrip.isValidEmpty_iff, AxisStrip.isEmpty_iff,
        AxisStrip.isValid_iff, AxisStrip.isTight_iff, AxisStrip.coord_horizontal] at hE hC ⊢
      refine ⟨⟨fun p hp ⟨h1, h2⟩ => hE.1 (reflectYPt p) (Finset.mem_image_of_mem _ hp)
        ⟨by simp [reflectYPt]; linarith, by simp [reflectYPt]; linarith⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
      · obtain ⟨q, hq, h⟩ := hE.2.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectYPt] at h; linarith⟩
      · obtain ⟨q, hq, h⟩ := hE.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectYPt] at h; linarith⟩
      · obtain ⟨q1, hq1, q2, hq2, hne⟩ := hE.2.2.2
        obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        exact ⟨p1, hp1, p2, hp2, fun h => hne (by rw [h])⟩
      · obtain ⟨q, hq, h⟩ := hC.2; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectYPt] at h; linarith⟩
      · obtain ⟨q, hq, h⟩ := hC.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨p, hp, by simp only [reflectYPt] at h; linarith⟩

private theorem swapExt_preserves {E : ExtSquareAnnulus} {P : Finset (ℝ × ℝ)}
    (hE : E.IsValidEmpty (P.image Prod.swap))
    (hC : E.IsCanonicalConfig (P.image Prod.swap)) :
    (swapExt E).IsValidEmpty P ∧ (swapExt E).IsCanonicalConfig P := by
  have hImg : (P.image Prod.swap).image Prod.swap = P := by
    ext p; simp only [Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩; simpa [Prod.swap] using hr
    · intro hp; exact ⟨p.swap, ⟨p, hp, rfl⟩, by simp [Prod.swap]⟩
  cases E with
  | finite A =>
    have hVE : (swapSq A).IsValidEmpty P := by
      rw [← hImg]; exact swapSq_validEmpty hE
    refine ⟨hVE, ?_, ?_⟩
    · obtain ⟨q, hq, hbd⟩ := hC.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      simp only [swapSq, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius,
        Square.mem_topSide_iff, Square.mem_bottomSide_iff, Square.mem_leftSide_iff,
        Square.mem_rightSide_iff, Prod.swap] at hbd ⊢
      rcases hbd with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases hC.2 with ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩ | ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
      · obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        right
        exact ⟨⟨p2, hp2, h2⟩, ⟨p1, hp1, h1⟩⟩
      · obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
        obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
        left
        exact ⟨⟨p2, hp2, h2⟩, ⟨p1, hp1, h1⟩⟩
  | lCorridor L =>
    refine ⟨⟨fun p hp ho => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hIn := hE.1 p.swap (Finset.mem_image_of_mem _ hp)
        ⟨by simpa [sy_swapAxes, Prod.swap] using ho.2,
         by simpa [sx_swapAxes, Prod.swap] using ho.1⟩
      exact ⟨by simpa [sx_swapAxes, Prod.swap] using hIn.2,
             by simpa [sy_swapAxes, Prod.swap] using hIn.1⟩
    · obtain ⟨q, hq, hIn⟩ := hE.2.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [sx_swapAxes, Prod.swap] using hIn.2,
        by simpa [sy_swapAxes, Prod.swap] using hIn.1⟩
    · obtain ⟨q, hq, hOut⟩ := hE.2.2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, fun h => hOut
        ⟨by simpa [sy_swapAxes, Prod.swap] using h.2,
         by simpa [sx_swapAxes, Prod.swap] using h.1⟩⟩
    · obtain ⟨q, hq, hr⟩ := hC.2.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, hr.1, by simpa [sx_swapAxes, Prod.swap] using hr.2⟩
    · obtain ⟨q, hq, hr⟩ := hC.1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, hr.1, by simpa [sy_swapAxes, Prod.swap] using hr.2⟩
    · obtain ⟨q, hq, hr⟩ := hC.2.2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨p, hp, ?_⟩
      rcases hr with h1 | h2
      · exact Or.inr ⟨by simpa [sx_swapAxes, Prod.swap] using h1.1,
          by simpa [sy_swapAxes, Prod.swap] using h1.2⟩
      · exact Or.inl ⟨by simpa [sy_swapAxes, Prod.swap] using h2.1,
          by simpa [sx_swapAxes, Prod.swap] using h2.2⟩
  | strip S =>
    have hcoord : ∀ p : ℝ × ℝ,
        AxisStrip.coord S.orientation.swap p = AxisStrip.coord S.orientation p.swap := fun p => by
      cases S.orientation <;> rfl
    refine ⟨⟨fun p hp => by simpa [hcoord] using hE.1 p.swap (Finset.mem_image_of_mem _ hp),
      ?_, ?_, ?_⟩, ?_, ?_⟩
    · obtain ⟨q, hq, h⟩ := hE.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [hcoord] using h⟩
    · obtain ⟨q, hq, h⟩ := hE.2.2.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [hcoord] using h⟩
    · obtain ⟨q1, hq1, q2, hq2, hne⟩ := hE.2.2.2
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
      obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hq2
      exact ⟨p1, hp1, p2, hp2, fun h => hne (by rw [h])⟩
    · obtain ⟨q, hq, h⟩ := hC.1; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [hcoord] using h⟩
    · obtain ⟨q, hq, h⟩ := hC.2; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, by simpa [hcoord] using h⟩

/-! ### Constructive Tightening Steps for Observation 1 -/

/-- Shrink `innerRadius` of a valid empty `SquareAnnulus` to touch a point of `P`, keeping
`center` and `outerRadius` fixed and weakly increasing `width`. -/
private theorem shrink_inner_radius {P : Finset (ℝ × ℝ)} {A : SquareAnnulus}
    (hA : A.IsValidEmpty P) :
    ∃ A' : SquareAnnulus, A'.center = A.center ∧ A'.outerRadius = A.outerRadius ∧
      A'.IsValidEmpty P ∧ A'.innerSquare.HasBoundaryPoint P ∧ A.width ≤ A'.width := by
  classical
  let Pin : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ A.innerSquare.closedSet)
  have hPinNe : Pin.Nonempty := by
    obtain ⟨p, hp, hIn⟩ := hA.2.1
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hIn⟩⟩
  let rIn : ℝ := (Pin.image (fun p => dist p A.center)).max' (hPinNe.image _)
  obtain ⟨pMax, hpMaxMem, hpMaxDist⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (hPinNe.image (fun p => dist p A.center)))
  have hpMaxP : pMax ∈ P := (Finset.mem_filter.mp hpMaxMem).1
  have hrIn_nonneg : 0 ≤ rIn := by dsimp only [rIn]; rw [← hpMaxDist]; exact dist_nonneg
  have hrIn_le : rIn ≤ A.innerRadius := by
    dsimp only [rIn]; rw [← hpMaxDist]
    exact (Finset.mem_filter.mp hpMaxMem).2
  let A' : SquareAnnulus :=
    ⟨A.center, rIn, A.outerRadius, hrIn_nonneg, le_trans hrIn_le A.inner_le_outer⟩
  refine ⟨A', rfl, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp hOpen
    have hIn : p ∈ A.innerSquare.closedSet := hA.1 p hp hOpen
    have hmem : p ∈ Pin := Finset.mem_filter.mpr ⟨hp, hIn⟩
    exact Finset.le_max' (Pin.image (fun p => dist p A.center)) _ (Finset.mem_image_of_mem _ hmem)
  · exact ⟨pMax, hpMaxP, le_of_eq hpMaxDist⟩
  · obtain ⟨q, hq, hqOut⟩ := hA.2.2
    refine ⟨q, hq, fun h => hqOut (le_trans h hrIn_le)⟩
  · refine ⟨pMax, hpMaxP, ?_⟩
    rw [← Square.mem_boundary_iff]
    exact ⟨le_of_eq hpMaxDist, not_lt.mpr (le_of_eq hpMaxDist.symm)⟩
  · simp only [A', SquareAnnulus.width_eq_sub]; linarith

/-- Step 2 of Observation 1: given a valid empty positive-width `SquareAnnulus` with points of `P`
on both its top and left outer sides, slide diagonally down-right to reach Case (i) or Case (ii). -/
private theorem slide_top_left {P : Finset (ℝ × ℝ)} {B : SquareAnnulus}
    (hB : B.IsValidEmpty P) (hwpos : 0 < B.width)
    (hTop : ∃ q ∈ P, q ∈ B.outerSquare.topSide)
    (hLeft : ∃ q ∈ P, q ∈ B.outerSquare.leftSide) :
    ∃ E : ExtSquareAnnulus, E.IsValidEmpty P ∧ E.IsCanonicalConfig P ∧ B.width ≤ E.width := by
  classical
  let c := B.center
  let rIn := B.innerRadius
  let rOut := B.outerRadius
  let w := B.width
  let xL := c.1 - rOut
  let yT := c.2 + rOut
  let Pin : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ B.innerSquare.closedSet)
  let Pout : Finset (ℝ × ℝ) := P.filter (fun p => p ∉ B.innerSquare.closedSet)
  have hPinNe : Pin.Nonempty := by
    obtain ⟨p, hp, hIn⟩ := hB.2.1; exact ⟨p, Finset.mem_filter.mpr ⟨hp, hIn⟩⟩
  let Q2 : Finset (ℝ × ℝ) := Pout.filter (fun q => xL < q.1 ∧ q.2 < yT)
  by_cases hQ2 : Q2.Nonempty
  · -- Case 2B: diagonal slide hits bottom or right side at minimum hitting time `sStar`.
    let sHit : ℝ × ℝ → ℝ := fun q => max ((c.2 - rOut - q.2) / 2) ((q.1 - (c.1 + rOut)) / 2)
    let sStar : ℝ := (Q2.image sHit).min' (hQ2.image _)
    obtain ⟨q2, hq2Mem, hq2Eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hQ2.image sHit))
    have hq2Pout : q2 ∈ Pout := (Finset.mem_filter.mp hq2Mem).1
    have hq2P : q2 ∈ P := (Finset.mem_filter.mp hq2Pout).1
    have hq2XY : xL < q2.1 ∧ q2.2 < yT := (Finset.mem_filter.mp hq2Mem).2
    have hq2NotOpen : q2 ∉ B.outerSquare.openSet := fun h =>
      (Finset.mem_filter.mp hq2Pout).2 (hB.1 q2 hq2P h)
    have hsStar_nonneg : 0 ≤ sStar := by
      dsimp only [sStar]
      rw [← hq2Eq]
      rw [Square.mem_openSet_iff] at hq2NotOpen
      simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius, abs_lt,
        not_and_or, not_lt] at hq2NotOpen
      rw [le_max_iff]
      rcases hq2NotOpen with (h1 | h2) | (h3 | h4)
      · exfalso; linarith [hq2XY.1]
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exfalso; linarith [hq2XY.2]
    let Bs : SquareAnnulus :=
      ⟨(c.1 + sStar, c.2 - sStar), rIn + sStar, rOut + sStar,
       by linarith [B.innerRadius_nonneg], by linarith [B.inner_le_outer]⟩
    have hPinInBs : ∀ p ∈ Pin, p ∈ Bs.innerSquare.closedSet := fun p hp => by
      have hIn := (Finset.mem_filter.mp hp).2
      rw [Square.mem_closedSet_iff] at hIn ⊢
      simp only [Bs, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius, abs_le]
        at hIn ⊢
      exact ⟨⟨by linarith [hIn.1.1], by linarith [hIn.1.2]⟩,
             ⟨by linarith [hIn.2.1], by linarith [hIn.2.2]⟩⟩
    have hBsVE : Bs.IsValidEmpty P := by
      refine ⟨fun p hp hOpen => ?_, ?_, ?_⟩
      · by_cases hpIn : p ∈ B.innerSquare.closedSet
        · exact hPinInBs p (Finset.mem_filter.mpr ⟨hp, hpIn⟩)
        · exfalso
          rw [Square.mem_openSet_iff] at hOpen
          simp only [Bs, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius, abs_lt]
            at hOpen
          have hpQ2 : p ∈ Q2 := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hp, hpIn⟩, by linarith [hOpen.1.1], by linarith [hOpen.2.2]⟩
          have hsLe : sStar ≤ sHit p := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpQ2)
          rcases le_max_iff.mp hsLe with h1 | h2
          · linarith [hOpen.2.1]
          · linarith [hOpen.1.2]
      · obtain ⟨p0, hp0⟩ := hPinNe
        exact ⟨p0, (Finset.mem_filter.mp hp0).1, hPinInBs p0 hp0⟩
      · obtain ⟨qt, hqtP, hqt⟩ := hTop
        refine ⟨qt, hqtP, ?_⟩
        rw [Square.mem_closedSet_iff]
        simp only [Bs, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius, abs_le]
        intro ⟨_, _, h2⟩
        simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff] at hqt
        have : rIn < rOut := sub_pos.mp hwpos
        linarith [hqt.1]
    have hTopBs : ∃ q ∈ P, q ∈ Bs.outerSquare.topSide := by
      obtain ⟨qt, hqtP, hqt⟩ := hTop
      refine ⟨qt, hqtP, ?_⟩
      simp only [Bs, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_topSide_iff, abs_le] at hqt ⊢
      exact ⟨by linarith [hqt.1], by linarith [hqt.2.1], by linarith [hqt.2.2]⟩
    have hLeftBs : ∃ q ∈ P, q ∈ Bs.outerSquare.leftSide := by
      obtain ⟨ql, hqlP, hql⟩ := hLeft
      refine ⟨ql, hqlP, ?_⟩
      simp only [Bs, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_leftSide_iff, abs_le] at hql ⊢
      exact ⟨by linarith [hql.1], by linarith [hql.2.1], by linarith [hql.2.2]⟩
    have hOppBs : Bs.HasOppositeOuterPoints P := by
      have hmax : (c.2 - rOut - q2.2) / 2 ≤ sStar ∧ (q2.1 - (c.1 + rOut)) / 2 ≤ sStar :=
        max_le_iff.mp (le_of_eq hq2Eq)
      rcases max_choice ((c.2 - rOut - q2.2) / 2) ((q2.1 - (c.1 + rOut)) / 2) with hBot | hRight
      · left
        refine ⟨hTopBs, q2, hq2P, ?_⟩
        have hEq : (c.2 - rOut - q2.2) / 2 = sStar := by
          dsimp only [sStar]; rw [← hq2Eq]; exact hBot.symm
        simp only [Bs, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_bottomSide_iff, abs_le]
        exact ⟨by linarith, by linarith [hq2XY.1], by linarith [hmax.2]⟩
      · right
        refine ⟨hLeftBs, q2, hq2P, ?_⟩
        have hEq : (q2.1 - (c.1 + rOut)) / 2 = sStar := by
          dsimp only [sStar]; rw [← hq2Eq]; exact hRight.symm
        simp only [Bs, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_rightSide_iff, abs_le]
        exact ⟨by linarith, by linarith [hmax.1], by linarith [hq2XY.2]⟩
    obtain ⟨A', hAc, hAr, hA'VE, hA'Bd, hA'W⟩ := shrink_inner_radius hBsVE
    have hOuterEq : A'.outerSquare = Bs.outerSquare := by
      ext <;> simp [hAc, hAr]
    refine ⟨.finite A', hA'VE, ⟨hA'Bd, ?_⟩, ?_⟩
    · simpa only [SquareAnnulus.HasOppositeOuterPoints, hOuterEq] using hOppBs
    · have hBsW : Bs.width = B.width := by simp [Bs, SquareAnnulus.width_eq_sub, rIn, rOut]
      change B.width ≤ A'.width
      linarith
  · -- Case 2A: no outer point in `(xL, ∞) × (-∞, yT)` yields a tight `bottomRight` L-corridor.
    let gapFn : ℝ × ℝ → ℝ := fun p => min (p.1 - xL) (yT - p.2)
    let w' : ℝ := (Pin.image gapFn).min' (hPinNe.image _)
    obtain ⟨pMin, hpMinMem, hpMinEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hPinNe.image gapFn))
    have hpMinP : pMin ∈ P := (Finset.mem_filter.mp hpMinMem).1
    have hw_le_w' : w ≤ w' := by
      dsimp only [w']
      rw [← hpMinEq]
      have hIn := (Finset.mem_filter.mp hpMinMem).2
      rw [Square.mem_closedSet_iff] at hIn
      simp only [SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius, abs_le] at hIn
      exact le_min (by simp only [xL, w, SquareAnnulus.width_eq_sub]; linarith [hIn.1.1])
        (by simp only [yT, w, SquareAnnulus.width_eq_sub]; linarith [hIn.2.2])
    let L : AxisLCorridor := ⟨.bottomRight, (xL, yT), w', le_trans (le_of_lt hwpos) hw_le_w'⟩
    refine ⟨.lCorridor L, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hw_le_w'⟩
    · intro p hp hOpen
      by_cases hpIn : p ∈ B.innerSquare.closedSet
      · have hle : w' ≤ gapFn p :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpIn⟩))
        have ⟨h1, h2⟩ := le_min_iff.mp hle
        simp only [L, AxisLCorridor.mem_closedInner_iff,
          Quadrant.sx_bottomRight,
          Quadrant.sy_bottomRight]
        exact ⟨by linarith, by linarith⟩
      · exfalso
        simp only [L, AxisLCorridor.mem_openOuter_iff,
          Quadrant.sx_bottomRight,
          Quadrant.sy_bottomRight]
          at hOpen
        have hmem : p ∈ Q2 := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hp, hpIn⟩, by linarith [hOpen.1], by linarith [hOpen.2]⟩
        exact hQ2 ⟨p, hmem⟩
    · refine ⟨pMin, hpMinP, ?_⟩
      have ⟨h1, h2⟩ : w' ≤ pMin.1 - xL ∧ w' ≤ yT - pMin.2 :=
        le_min_iff.mp (le_of_eq hpMinEq.symm)
      simp only [L, AxisLCorridor.mem_closedInner_iff,
        Quadrant.sx_bottomRight,
        Quadrant.sy_bottomRight]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨qt, hqtP, hqt⟩ := hTop
      refine ⟨qt, hqtP, ?_⟩
      simp only [L, AxisLCorridor.mem_closedInner_iff,
        Quadrant.sx_bottomRight,
        Quadrant.sy_bottomRight]
      simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_topSide_iff] at hqt
      intro ⟨_, h2⟩
      linarith [hqt.1, hwpos, hw_le_w']
    · obtain ⟨qt, hqtP, hqt⟩ := hTop
      refine ⟨qt, hqtP, ?_⟩
      simp only [L, AxisLCorridor.mem_outerHorizRay_iff,
        Quadrant.sx_bottomRight]
      simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_topSide_iff, abs_le] at hqt
      exact ⟨hqt.1, by simp only [xL]; linarith [hqt.2.1]⟩
    · obtain ⟨ql, hqlP, hql⟩ := hLeft
      refine ⟨ql, hqlP, ?_⟩
      simp only [L, AxisLCorridor.mem_outerVertRay_iff,
        Quadrant.sy_bottomRight]
      simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_leftSide_iff, abs_le] at hql
      exact ⟨hql.1, by simp only [yT]; linarith [hql.2.2]⟩
    · refine ⟨pMin, hpMinP, ?_⟩
      have hle : w' ≤ pMin.1 - xL ∧ w' ≤ yT - pMin.2 := le_min_iff.mp (le_of_eq hpMinEq.symm)
      rcases min_choice (pMin.1 - xL) (yT - pMin.2) with hV | hH
      · right
        simp only [L, AxisLCorridor.mem_innerVertRay_iff,
          Quadrant.sx_bottomRight,
          Quadrant.sy_bottomRight]
        exact ⟨by linarith [hpMinEq, hV], by linarith [hle.2]⟩
      · left
        simp only [L, AxisLCorridor.mem_innerHorizRay_iff,
          Quadrant.sx_bottomRight,
          Quadrant.sy_bottomRight]
        exact ⟨by linarith [hpMinEq, hH], by linarith [hle.1]⟩

/-- Step 1 of Observation 1: given a valid empty positive-width `SquareAnnulus` with a point of
`P` on its top outer side, slide downwards to reach Case (iii) (tight strip), Case (ii), or
Case (i). -/
private theorem slide_top {P : Finset (ℝ × ℝ)} {A : SquareAnnulus}
    (hA : A.IsValidEmpty P) (hwpos : 0 < A.width)
    (hTop : ∃ q ∈ P, q ∈ A.outerSquare.topSide) :
    ∃ E : ExtSquareAnnulus, E.IsValidEmpty P ∧ E.IsCanonicalConfig P ∧ A.width ≤ E.width := by
  classical
  let c := A.center
  let rIn := A.innerRadius
  let rOut := A.outerRadius
  let yT := c.2 + rOut
  let Pin : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ A.innerSquare.closedSet)
  let Pout : Finset (ℝ × ℝ) := P.filter (fun p => p ∉ A.innerSquare.closedSet)
  have hPinNe : Pin.Nonempty := by
    obtain ⟨p, hp, hIn⟩ := hA.2.1; exact ⟨p, Finset.mem_filter.mpr ⟨hp, hIn⟩⟩
  have hPoutNe : Pout.Nonempty := by
    obtain ⟨q, hq, hOut⟩ := hA.2.2; exact ⟨q, Finset.mem_filter.mpr ⟨hq, hOut⟩⟩
  let Q1 : Finset (ℝ × ℝ) := Pout.filter (fun q => q.2 < yT)
  by_cases hQ1 : Q1.Nonempty
  · let tHit : ℝ × ℝ → ℝ := fun q =>
      max ((c.2 - rOut - q.2) / 2) (max (c.1 - rOut - q.1) (q.1 - (c.1 + rOut)))
    let tStar : ℝ := (Q1.image tHit).min' (hQ1.image _)
    obtain ⟨q1, hq1Mem, hq1Eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hQ1.image tHit))
    have hq1Pout : q1 ∈ Pout := (Finset.mem_filter.mp hq1Mem).1
    have hq1P : q1 ∈ P := (Finset.mem_filter.mp hq1Pout).1
    have hq1Y : q1.2 < yT := (Finset.mem_filter.mp hq1Mem).2
    have hq1NotOpen : q1 ∉ A.outerSquare.openSet := fun h =>
      (Finset.mem_filter.mp hq1Pout).2 (hA.1 q1 hq1P h)
    have htStar_nonneg : 0 ≤ tStar := by
      dsimp only [tStar]
      rw [← hq1Eq]
      rw [Square.mem_openSet_iff] at hq1NotOpen
      simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius, abs_lt,
        not_and_or, not_lt] at hq1NotOpen
      rw [le_max_iff, le_max_iff]
      rcases hq1NotOpen with (h1 | h2) | (h3 | h4)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inl (by linarith)
      · exfalso; linarith
    let At : SquareAnnulus :=
      ⟨(c.1, c.2 - tStar), rIn + tStar, rOut + tStar,
       by linarith [A.innerRadius_nonneg], by linarith [A.inner_le_outer]⟩
    have hAtW : At.width = A.width := by simp [At, SquareAnnulus.width_eq_sub, rIn, rOut]
    have hPinInAt : ∀ p ∈ Pin, p ∈ At.innerSquare.closedSet := fun p hp => by
      have hIn := (Finset.mem_filter.mp hp).2
      rw [Square.mem_closedSet_iff] at hIn ⊢
      simp only [At, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius, abs_le]
        at hIn ⊢
      exact ⟨⟨by linarith [hIn.1.1], by linarith [hIn.1.2]⟩,
             ⟨by linarith [hIn.2.1], by linarith [hIn.2.2]⟩⟩
    have hAtVE : At.IsValidEmpty P := by
      refine ⟨fun p hp hOpen => ?_, ?_, ?_⟩
      · by_cases hpIn : p ∈ A.innerSquare.closedSet
        · exact hPinInAt p (Finset.mem_filter.mpr ⟨hp, hpIn⟩)
        · exfalso
          rw [Square.mem_openSet_iff] at hOpen
          simp only [At, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius, abs_lt]
            at hOpen
          have hpQ1 : p ∈ Q1 := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hp, hpIn⟩, by linarith [hOpen.2.2]⟩
          have htLe : tStar ≤ tHit p := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpQ1)
          rcases le_max_iff.mp htLe with h1 | h2
          · linarith [hOpen.2.1]
          · rcases le_max_iff.mp h2 with hL | hR
            · linarith [hOpen.1.1]
            · linarith [hOpen.1.2]
      · obtain ⟨p0, hp0⟩ := hPinNe
        exact ⟨p0, (Finset.mem_filter.mp hp0).1, hPinInAt p0 hp0⟩
      · obtain ⟨qt, hqtP, hqt⟩ := hTop
        refine ⟨qt, hqtP, ?_⟩
        rw [Square.mem_closedSet_iff]
        simp only [At, SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius, abs_le]
        intro ⟨_, _, h2⟩
        simp only [SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff] at hqt
        have : rIn < rOut := sub_pos.mp hwpos
        linarith [hqt.1]
    have hTopAt : ∃ q ∈ P, q ∈ At.outerSquare.topSide := by
      obtain ⟨qt, hqtP, hqt⟩ := hTop
      refine ⟨qt, hqtP, ?_⟩
      simp only [At, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
        Square.mem_topSide_iff, abs_le] at hqt ⊢
      exact ⟨by linarith [hqt.1], by linarith [hqt.2.1], by linarith [hqt.2.2]⟩
    have hAllLe : (c.2 - rOut - q1.2) / 2 ≤ tStar ∧
        c.1 - rOut - q1.1 ≤ tStar ∧ q1.1 - (c.1 + rOut) ≤ tStar := by
      have h1 := max_le_iff.mp (le_of_eq hq1Eq)
      exact ⟨h1.1, max_le_iff.mp h1.2⟩
    rcases max_choice ((c.2 - rOut - q1.2) / 2)
        (max (c.1 - rOut - q1.1) (q1.1 - (c.1 + rOut))) with hBot | hLR
    · -- Hit bottom side: shrink inner radius for Case (i).
      have hBotEq : (c.2 - rOut - q1.2) / 2 = tStar := by
        dsimp only [tStar]; rw [← hq1Eq]; exact hBot.symm
      have hOpp : At.HasOppositeOuterPoints P := by
        left
        refine ⟨hTopAt, q1, hq1P, ?_⟩
        simp only [At, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_bottomSide_iff, abs_le]
        exact ⟨by linarith, by linarith [hAllLe.2.1], by linarith [hAllLe.2.2]⟩
      obtain ⟨A', hAc, hAr, hA'VE, hA'Bd, hA'W⟩ := shrink_inner_radius hAtVE
      have hOuterEq : A'.outerSquare = At.outerSquare := by
        ext <;> simp [hAc, hAr]
      refine ⟨.finite A', hA'VE, ⟨hA'Bd, ?_⟩, ?_⟩
      · simpa only [SquareAnnulus.HasOppositeOuterPoints, hOuterEq] using hOpp
      · change A.width ≤ A'.width; linarith
    · rcases max_choice (c.1 - rOut - q1.1) (q1.1 - (c.1 + rOut)) with hL | hR
      · -- Hit left side: invoke `slide_top_left`.
        have hLEq : c.1 - rOut - q1.1 = tStar := by
          dsimp only [tStar]; rw [← hq1Eq]; dsimp only [tHit]; rw [hLR]; exact hL.symm
        have hLeftAt : ∃ q ∈ P, q ∈ At.outerSquare.leftSide := by
          refine ⟨q1, hq1P, ?_⟩
          simp only [At, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
            Square.mem_leftSide_iff, abs_le]
          exact ⟨by linarith, by linarith [hAllLe.1], by linarith [hq1Y]⟩
        obtain ⟨E, hEVE, hEC, hEW⟩ := slide_top_left hAtVE (hAtW.symm ▸ hwpos) hTopAt hLeftAt
        exact ⟨E, hEVE, hEC, hAtW ▸ hEW⟩
      · -- Hit right side: reflect across x-axis and invoke `slide_top_left`.
        have hREq : q1.1 - (c.1 + rOut) = tStar := by
          dsimp only [tStar]; rw [← hq1Eq]; dsimp only [tHit]; rw [hLR]; exact hR.symm
        let P' := P.image reflectXPt
        let At' := reflectXSq At
        have hAt'VE : At'.IsValidEmpty P' := reflectXSq_validEmpty hAtVE
        have hTopAt' : ∃ q ∈ P', q ∈ At'.outerSquare.topSide := by
          obtain ⟨qt, hqtP, hqt⟩ := hTopAt
          refine ⟨reflectXPt qt, Finset.mem_image_of_mem _ hqtP, ?_⟩
          simp only [At', reflectXSq, SquareAnnulus.outerSquare_center,
            SquareAnnulus.outerSquare_radius, Square.mem_topSide_iff, reflectXPt]
            at hqt ⊢
          exact ⟨hqt.1, by
            rw [show -qt.1 - -At.center.1 = -(qt.1 - At.center.1) by ring, abs_neg]; exact hqt.2⟩
        have hLeftAt' : ∃ q ∈ P', q ∈ At'.outerSquare.leftSide := by
          refine ⟨reflectXPt q1, Finset.mem_image_of_mem _ hq1P, ?_⟩
          simp only [At', reflectXSq, At, SquareAnnulus.outerSquare_center,
            SquareAnnulus.outerSquare_radius, Square.mem_leftSide_iff, reflectXPt,
            abs_le]
          exact ⟨by linarith, by linarith [hAllLe.1], by linarith [hq1Y]⟩
        have hAt'W : At'.width = A.width := hAtW
        obtain ⟨E', hE'VE, hE'C, hE'W⟩ :=
          slide_top_left hAt'VE (hAt'W.symm ▸ hwpos) hTopAt' hLeftAt'
        obtain ⟨hVE, hC⟩ := reflectXExt_preserves hE'VE hE'C
        exact ⟨reflectXExt E', hVE, hC, by rw [width_reflectXExt]; linarith⟩
  · -- Case 1A: all points of `Pout` have `q.2 ≥ yT`, yielding a tight horizontal strip!
    let yLo : ℝ := (Pin.image Prod.snd).max' (hPinNe.image _)
    let yHi : ℝ := (Pout.image Prod.snd).min' (hPoutNe.image _)
    obtain ⟨pLo, hpLoMem, hpLoEq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hPinNe.image Prod.snd))
    obtain ⟨pHi, hpHiMem, hpHiEq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (hPoutNe.image Prod.snd))
    have hpLoP : pLo ∈ P := (Finset.mem_filter.mp hpLoMem).1
    have hpHiP : pHi ∈ P := (Finset.mem_filter.mp hpHiMem).1
    have hyLo_le : yLo ≤ c.2 + rIn := by
      dsimp only [yLo]
      rw [← hpLoEq]
      have hIn := (Finset.mem_filter.mp hpLoMem).2
      rw [Square.mem_closedSet_iff] at hIn
      simp only [SquareAnnulus.innerSquare_center, SquareAnnulus.innerSquare_radius, abs_le] at hIn
      linarith [hIn.2.2]
    have hyHi_ge : yT ≤ yHi := by
      dsimp only [yHi]
      rw [← hpHiEq]
      by_contra hlt
      push Not at hlt
      exact hQ1 ⟨pHi, Finset.mem_filter.mpr ⟨hpHiMem, hlt⟩⟩
    have hLoLeHi : yLo ≤ yHi := by
      have : rIn < rOut := sub_pos.mp hwpos
      linarith
    have hne : pLo ≠ pHi := by
      intro heq
      have h1 := (Finset.mem_filter.mp hpLoMem).2
      have h2 := (Finset.mem_filter.mp hpHiMem).2
      exact h2 (heq ▸ h1)
    let S : AxisStrip := ⟨.horizontal, yLo, yHi, hLoLeHi⟩
    refine ⟨.strip S, ⟨?_, ?_, ?_, pLo, hpLoP, pHi, hpHiP, hne⟩, ⟨?_, ?_⟩, ?_⟩
    · intro p hp ⟨h1, h2⟩
      simp only [S, AxisStrip.coord_horizontal] at h1 h2
      by_cases hpIn : p ∈ A.innerSquare.closedSet
      · have : p.2 ≤ yLo := Finset.le_max' (Pin.image Prod.snd) p.2
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpIn⟩))
        linarith
      · have : yHi ≤ p.2 := Finset.min'_le (Pout.image Prod.snd) p.2
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpIn⟩))
        linarith
    · exact ⟨pLo, hpLoP, le_of_eq hpLoEq⟩
    · exact ⟨pHi, hpHiP, le_of_eq hpHiEq.symm⟩
    · exact ⟨pLo, hpLoP, hpLoEq⟩
    · exact ⟨pHi, hpHiP, hpHiEq⟩
    · change A.width ≤ yHi - yLo
      simp only [SquareAnnulus.width_eq_sub, yT, rIn, rOut] at *
      linarith

/-- Tighten a valid empty `AxisStrip` into a tight valid empty `AxisStrip` of at least the same
width. -/
private theorem tighten_strip {P : Finset (ℝ × ℝ)} {S : AxisStrip} (hS : S.IsValidEmpty P) :
    ∃ S' : AxisStrip, S'.IsValidEmpty P ∧ S'.IsTight P ∧ S.width ≤ S'.width := by
  let Plo := P.filter (fun p => AxisStrip.coord S.orientation p ≤ S.lo)
  let Phi := P.filter (fun p => S.hi ≤ AxisStrip.coord S.orientation p)
  have hPloNe : Plo.Nonempty := by
    obtain ⟨p, hp, hle⟩ := hS.2.1; exact ⟨p, Finset.mem_filter.mpr ⟨hp, hle⟩⟩
  have hPhiNe : Phi.Nonempty := by
    obtain ⟨q, hq, hge⟩ := hS.2.2.1; exact ⟨q, Finset.mem_filter.mpr ⟨hq, hge⟩⟩
  let lo' := (Plo.image (AxisStrip.coord S.orientation)).max' (hPloNe.image _)
  let hi' := (Phi.image (AxisStrip.coord S.orientation)).min' (hPhiNe.image _)
  obtain ⟨pLo, hpLoMem, hpLoEq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (hPloNe.image (AxisStrip.coord S.orientation)))
  obtain ⟨pHi, hpHiMem, hpHiEq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (hPhiNe.image (AxisStrip.coord S.orientation)))
  have hlo'Le : lo' ≤ S.lo := by
    dsimp only [lo']; rw [← hpLoEq]; exact (Finset.mem_filter.mp hpLoMem).2
  have hhi'Ge : S.hi ≤ hi' := by
    dsimp only [hi']; rw [← hpHiEq]; exact (Finset.mem_filter.mp hpHiMem).2
  let S' : AxisStrip := ⟨S.orientation, lo', hi', by linarith [S.lo_le_hi]⟩
  refine ⟨S', ⟨?_, ?_, ?_, hS.2.2.2⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p hp ⟨h1, h2⟩
    by_cases hle : AxisStrip.coord S.orientation p ≤ S.lo
    · have := Finset.le_max' (Plo.image (AxisStrip.coord S.orientation)) _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hle⟩))
      linarith
    · by_cases hge : S.hi ≤ AxisStrip.coord S.orientation p
      · have := Finset.min'_le (Phi.image (AxisStrip.coord S.orientation)) _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hge⟩))
        linarith
      · exact hS.1 p hp ⟨not_le.mp hle, not_le.mp hge⟩
  · exact ⟨pLo, (Finset.mem_filter.mp hpLoMem).1, le_of_eq hpLoEq⟩
  · exact ⟨pHi, (Finset.mem_filter.mp hpHiMem).1, le_of_eq hpHiEq.symm⟩
  · exact ⟨pLo, (Finset.mem_filter.mp hpLoMem).1, hpLoEq⟩
  · exact ⟨pHi, (Finset.mem_filter.mp hpHiMem).1, hpHiEq⟩
  · simp only [S', AxisStrip.width_eq_sub]; linarith

/-- **Constructive Tightening Reduction (Observation 1 / `obs:sq_conf`)**: every valid empty finite
square annulus `A` for `P` has width bounded above by a valid empty extended square annulus `E`
in one of the three canonical configurations (i), (ii), or (iii). -/
theorem exists_canonical_extSquareAnnulus_ge {P : Finset (ℝ × ℝ)} {A : SquareAnnulus}
    (hA : A.IsValidEmpty P) :
    ∃ E : ExtSquareAnnulus, E.IsValidEmpty P ∧ E.IsCanonicalConfig P ∧ A.width ≤ E.width := by
  classical
  -- First tighten both inner and outer radii at fixed center `A.center`.
  let Pin : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ A.innerSquare.closedSet)
  let Pout : Finset (ℝ × ℝ) := P.filter (fun p => p ∉ A.innerSquare.closedSet)
  have hPinNe : Pin.Nonempty := by
    obtain ⟨p, hp, hIn⟩ := hA.2.1; exact ⟨p, Finset.mem_filter.mpr ⟨hp, hIn⟩⟩
  have hPoutNe : Pout.Nonempty := by
    obtain ⟨q, hq, hOut⟩ := hA.2.2; exact ⟨q, Finset.mem_filter.mpr ⟨hq, hOut⟩⟩
  have hP2 : 2 ≤ P.card := by
    obtain ⟨p, hp, hIn⟩ := hA.2.1
    obtain ⟨q, hq, hOut⟩ := hA.2.2
    exact Finset.one_lt_card.mpr ⟨p, hp, q, hq, fun h => hOut (h ▸ hIn)⟩
  let rIn : ℝ := (Pin.image (fun p => dist p A.center)).max' (hPinNe.image _)
  let rOut : ℝ := (Pout.image (fun q => dist q A.center)).min' (hPoutNe.image _)
  obtain ⟨pMax, hpMaxMem, hpMaxDist⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (hPinNe.image (fun p => dist p A.center)))
  obtain ⟨qMin, hqMinMem, hqMinDist⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (hPoutNe.image (fun q => dist q A.center)))
  have hrIn_nonneg : 0 ≤ rIn := by dsimp only [rIn]; rw [← hpMaxDist]; exact dist_nonneg
  have hrIn_le : rIn ≤ A.innerRadius := by
    dsimp only [rIn]; rw [← hpMaxDist]; exact (Finset.mem_filter.mp hpMaxMem).2
  have hrOut_ge : A.outerRadius ≤ rOut := by
    dsimp only [rOut]; rw [← hqMinDist]
    have hqP : qMin ∈ P := (Finset.mem_filter.mp hqMinMem).1
    have hqOut : qMin ∉ A.innerSquare.closedSet := (Finset.mem_filter.mp hqMinMem).2
    exact not_lt.mp (fun h => hqOut (hA.1 qMin hqP h))
  let A1 : SquareAnnulus :=
    ⟨A.center, rIn, rOut, hrIn_nonneg, le_trans hrIn_le (le_trans A.inner_le_outer hrOut_ge)⟩
  have hAW : A.width ≤ A1.width := by simp only [A1, SquareAnnulus.width_eq_sub]; linarith
  by_cases hwpos : 0 < A1.width
  · have hA1VE : A1.IsValidEmpty P := by
      refine ⟨fun p hp hOpen => ?_, ?_, ?_⟩
      · by_cases hpIn : p ∈ A.innerSquare.closedSet
        · have hmem : p ∈ Pin := Finset.mem_filter.mpr ⟨hp, hpIn⟩
          exact Finset.le_max' (Pin.image (fun p => dist p A.center)) _
            (Finset.mem_image_of_mem _ hmem)
        · exfalso
          have hmem : p ∈ Pout := Finset.mem_filter.mpr ⟨hp, hpIn⟩
          have hle := Finset.min'_le (Pout.image (fun q => dist q A.center)) _
            (Finset.mem_image_of_mem _ hmem)
          exact not_lt_of_ge hle hOpen
      · exact ⟨pMax, (Finset.mem_filter.mp hpMaxMem).1, le_of_eq hpMaxDist⟩
      · refine ⟨qMin, (Finset.mem_filter.mp hqMinMem).1, ?_⟩
        change ¬ (dist qMin A.center ≤ rIn)
        rw [hqMinDist]
        have : rIn < rOut := sub_pos.mp hwpos
        linarith
    have hqMinP : qMin ∈ P := (Finset.mem_filter.mp hqMinMem).1
    have hqBd : qMin ∈ A1.outerSquare.topSide ∨ qMin ∈ A1.outerSquare.bottomSide ∨
        qMin ∈ A1.outerSquare.leftSide ∨ qMin ∈ A1.outerSquare.rightSide := by
      rw [← Square.mem_boundary_iff]
      exact ⟨le_of_eq hqMinDist, not_lt.mpr (le_of_eq hqMinDist.symm)⟩
    rcases hqBd with hT | hB | hL | hR
    · obtain ⟨E, hEVE, hEC, hEW⟩ := slide_top hA1VE hwpos ⟨qMin, hqMinP, hT⟩
      exact ⟨E, hEVE, hEC, le_trans hAW hEW⟩
    · -- Bottom side: reflect across y-axis.
      let P' := P.image reflectYPt
      let A1' := reflectYSq A1
      have hTop' : ∃ q ∈ P', q ∈ A1'.outerSquare.topSide := by
        refine ⟨reflectYPt qMin, Finset.mem_image_of_mem _ hqMinP, ?_⟩
        simp only [A1', reflectYSq, SquareAnnulus.outerSquare_center,
          SquareAnnulus.outerSquare_radius, Square.mem_topSide_iff, Square.mem_bottomSide_iff,
          reflectYPt] at hB ⊢
        exact ⟨by linarith [hB.1], hB.2⟩
      obtain ⟨E', hE'VE, hE'C, hE'W⟩ := slide_top (reflectYSq_validEmpty hA1VE) hwpos hTop'
      obtain ⟨hVE, hC⟩ := reflectYExt_preserves hE'VE hE'C
      exact ⟨reflectYExt E', hVE, hC, by rw [width_reflectYExt]; exact le_trans hAW hE'W⟩
    · -- Left side: swap x and y (left becomes bottom), then reflect y (bottom becomes top).
      let P1 := P.image Prod.swap
      let A1s := swapSq A1
      let P2 := P1.image reflectYPt
      let A1sr := reflectYSq A1s
      have hTop' : ∃ q ∈ P2, q ∈ A1sr.outerSquare.topSide := by
        refine ⟨reflectYPt qMin.swap,
          Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hqMinP), ?_⟩
        simp only [A1sr, A1s, reflectYSq, swapSq, SquareAnnulus.outerSquare_center,
          SquareAnnulus.outerSquare_radius, Square.mem_topSide_iff, Square.mem_leftSide_iff,
          reflectYPt, Prod.swap] at hL ⊢
        exact ⟨by linarith [hL.1], hL.2⟩
      obtain ⟨E2, hE2VE, hE2C, hE2W⟩ :=
        slide_top (reflectYSq_validEmpty (swapSq_validEmpty hA1VE)) hwpos hTop'
      obtain ⟨h1VE, h1C⟩ := reflectYExt_preserves hE2VE hE2C
      obtain ⟨hVE, hC⟩ := swapExt_preserves h1VE h1C
      refine ⟨swapExt (reflectYExt E2), hVE, hC, ?_⟩
      rw [width_swapExt, width_reflectYExt]
      exact le_trans hAW hE2W
    · -- Right side: swap x and y (right becomes top).
      let P1 := P.image Prod.swap
      let A1s := swapSq A1
      have hTop' : ∃ q ∈ P1, q ∈ A1s.outerSquare.topSide := by
        refine ⟨qMin.swap, Finset.mem_image_of_mem _ hqMinP, ?_⟩
        simp only [A1s, swapSq, SquareAnnulus.outerSquare_center, SquareAnnulus.outerSquare_radius,
          Square.mem_topSide_iff, Square.mem_rightSide_iff, Prod.swap] at hR ⊢
        exact hR
      obtain ⟨E1, hE1VE, hE1C, hE1W⟩ := slide_top (swapSq_validEmpty hA1VE) hwpos hTop'
      obtain ⟨hVE, hC⟩ := swapExt_preserves hE1VE hE1C
      exact ⟨swapExt E1, hVE, hC, by rw [width_swapExt]; exact le_trans hAW hE1W⟩
  · -- Zero-width case: use a tight strip of strictly positive width.
    have hAw0 : A.width ≤ 0 := le_trans hAW (not_lt.mp hwpos)
    obtain ⟨S0, hS0VE, hS0pos⟩ := exists_pos_width_strip hP2
    obtain ⟨S, hSVE, hSTight, hSW⟩ := tighten_strip hS0VE
    exact ⟨.strip S, hSVE, hSTight, by change A.width ≤ S.width; linarith⟩

/-- **Observation 1 (`obs:sq_conf`, conditional on max-width existence)**: whenever a maximum-width
empty square annulus exists for `P`, there exists a maximum-width extended square annulus in one of
the three canonical configurations (i), (ii), or (iii). -/
theorem obs_sq_conf_of_exists {P : Finset (ℝ × ℝ)}
    (hEx : ∃ A : SquareAnnulus, A.IsMaxWidth P) :
    ∃ E : ExtSquareAnnulus, E.IsMaxWidth P ∧ E.IsCanonicalConfig P := by
  obtain ⟨A, hAVE, hAMax⟩ := hEx
  obtain ⟨E, hEVE, hEC, hAW⟩ := exists_canonical_extSquareAnnulus_ge hAVE
  refine ⟨E, ⟨hEVE, fun F hF => ?_⟩, hEC⟩
  obtain ⟨B, hBVE, hBW⟩ := F.exists_finite_squareAnnulus hF
  have := hAMax B hBVE
  linarith

/-! ### Case (iii): Widest Empty Axis-Parallel Strip (`O(n)` Given Sorted Lists) -/

/-- Linear-time scan over a list of points sorted along `ori`, returning the widest adjacent
strip. -/
noncomputable def maxGapScanLoop (ori : StripOrientation) (prev : ℝ × ℝ)
    (rest : List (ℝ × ℝ)) (best : AxisStrip) : TimeSpaceM AxisStrip :=
  match rest with
  | [] => return best
  | p :: ps => do
    TimeSpaceM.step 1 1
    let cPrev := AxisStrip.coord ori prev
    let cCur := AxisStrip.coord ori p
    let best' :=
      if h : cPrev ≤ cCur then
        if best.width < cCur - cPrev then ⟨ori, cPrev, cCur, h⟩ else best
      else best
    maxGapScanLoop ori p ps best'

/-- Compute the widest empty strip of orientation `ori` from a list sorted by `coord ori`. -/
noncomputable def maxGapScan (ori : StripOrientation) (sorted : List (ℝ × ℝ)) :
    TimeSpaceM AxisStrip :=
  match sorted with
  | [] => ⟨⟨ori, 0, 0, le_rfl⟩, 1, 1⟩
  | p :: ps => do
    TimeSpaceM.step 1 1
    maxGapScanLoop ori p ps ⟨ori, AxisStrip.coord ori p, AxisStrip.coord ori p, le_rfl⟩

private theorem maxGapScanLoop_time (ori : StripOrientation) (prev : ℝ × ℝ)
    (rest : List (ℝ × ℝ)) (best : AxisStrip) :
    (maxGapScanLoop ori prev rest best).time = rest.length := by
  induction rest generalizing prev best with
  | nil => rfl
  | cons p ps ih =>
    simp only [maxGapScanLoop, TimeSpaceM.time_bind,
      TimeSpaceM.time_step, List.length_cons]
    rw [ih]
    omega

private theorem maxGapScanLoop_space (ori : StripOrientation) (prev : ℝ × ℝ)
    (rest : List (ℝ × ℝ)) (best : AxisStrip) :
    (maxGapScanLoop ori prev rest best).space ≤ 1 := by
  induction rest generalizing prev best with
  | nil => simp [maxGapScanLoop]
  | cons p ps ih =>
    simp only [maxGapScanLoop, TimeSpaceM.space_bind,
      TimeSpaceM.space_step]
    exact max_le le_rfl (ih _ _)

private theorem maxGapScanLoop_inv (ori : StripOrientation) (prev : ℝ × ℝ)
    (rest : List (ℝ × ℝ)) (best : AxisStrip)
    (hSorted : List.Pairwise (fun a b => AxisStrip.coord ori a ≤ AxisStrip.coord ori b)
      (prev :: rest))
    (hBestOri : best.orientation = ori) :
    let res := (maxGapScanLoop ori prev rest best).ret
    res.orientation = ori ∧ best.width ≤ res.width ∧
    (∀ T : AxisStrip, T.orientation = ori →
      (∃ a ∈ prev :: rest, AxisStrip.coord ori a ≤ T.lo) →
      (∃ b ∈ prev :: rest, T.hi ≤ AxisStrip.coord ori b) →
      (∀ r ∈ prev :: rest, ¬ (T.lo < AxisStrip.coord ori r ∧ AxisStrip.coord ori r < T.hi)) →
      T.width ≤ res.width) := by
  induction rest generalizing prev best with
  | nil =>
    refine ⟨hBestOri, le_rfl, fun T hTori ⟨a, ha, haLe⟩ ⟨b, hb, hbGe⟩ _ => ?_⟩
    simp only [List.mem_singleton] at ha hb
    subst ha; subst hb
    have : T.width ≤ 0 := by simp only [AxisStrip.width_eq_sub]; linarith
    exact le_trans this best.width_nonneg
  | cons p ps ih =>
    have hHead : ∀ r ∈ p :: ps, AxisStrip.coord ori prev ≤ AxisStrip.coord ori r :=
      (List.pairwise_cons.mp hSorted).1
    have hTail : List.Pairwise (fun a b => AxisStrip.coord ori a ≤ AxisStrip.coord ori b)
        (p :: ps) := (List.pairwise_cons.mp hSorted).2
    have hprevLe : AxisStrip.coord ori prev ≤ AxisStrip.coord ori p := hHead p (by simp)
    let cand : AxisStrip := ⟨ori, AxisStrip.coord ori prev, AxisStrip.coord ori p, hprevLe⟩
    let best' : AxisStrip := if best.width < cand.width then cand else best
    have hBest'Ori : best'.orientation = ori := by
      dsimp only [best']; split_ifs <;> [rfl; exact hBestOri]
    have hRet : (maxGapScanLoop ori prev (p :: ps) best).ret =
        (maxGapScanLoop ori p ps best').ret := by
      simp only [maxGapScanLoop, TimeSpaceM.ret_bind, hprevLe, ↓reduceDIte]
      rfl
    have hih := ih p best' hTail hBest'Ori
    rw [hRet]
    refine ⟨hih.1, le_trans (by dsimp only [best']; split_ifs with h <;> linarith) hih.2.1,
      fun T hTori ⟨a, ha, haLe⟩ ⟨b, hb, hbGe⟩ hEmpty => ?_⟩
    by_cases hpLe : AxisStrip.coord ori p ≤ T.lo
    · exact hih.2.2 T hTori ⟨p, by simp, hpLe⟩ (by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨p, by simp, le_trans hbGe hprevLe⟩
        · exact ⟨b, hb', hbGe⟩)
        (fun r hr => hEmpty r (List.mem_cons_of_mem _ hr))
    · have hpGt : T.lo < AxisStrip.coord ori p := not_le.mp hpLe
      have hpGe : T.hi ≤ AxisStrip.coord ori p := by
        by_contra hlt; exact hEmpty p (by simp) ⟨hpGt, not_le.mp hlt⟩
      have hprevLeLo : AxisStrip.coord ori prev ≤ T.lo := by
        refine le_trans ?_ haLe
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact hHead a ha'
      have hTwLe : T.width ≤ cand.width := by
        simp only [AxisStrip.width_eq_sub, cand]; linarith
      have hCandLe : cand.width ≤ best'.width := by
        dsimp only [best']; split_ifs with h <;> linarith
      exact le_trans hTwLe (le_trans hCandLe hih.2.1)

private theorem maxGapScanLoop_validEmpty (ori : StripOrientation) (P : Finset (ℝ × ℝ))
    (prev : ℝ × ℝ) (rest : List (ℝ × ℝ)) (best : AxisStrip)
    (hSub : ∀ r ∈ prev :: rest, r ∈ P)
    (hSorted : List.Pairwise (fun a b => AxisStrip.coord ori a ≤ AxisStrip.coord ori b)
      (prev :: rest))
    (hAll : ∀ r ∈ P, AxisStrip.coord ori r ≤ AxisStrip.coord ori prev ∨ r ∈ prev :: rest)
    (hBest : best.IsValidEmpty P) :
    (maxGapScanLoop ori prev rest best).ret.IsValidEmpty P := by
  induction rest generalizing prev best with
  | nil => exact hBest
  | cons p ps ih =>
    have hHead : ∀ r ∈ p :: ps, AxisStrip.coord ori prev ≤ AxisStrip.coord ori r :=
      (List.pairwise_cons.mp hSorted).1
    have hTail : List.Pairwise (fun a b => AxisStrip.coord ori a ≤ AxisStrip.coord ori b)
        (p :: ps) := (List.pairwise_cons.mp hSorted).2
    have hprevLe : AxisStrip.coord ori prev ≤ AxisStrip.coord ori p := hHead p (by simp)
    have hSub' : ∀ r ∈ p :: ps, r ∈ P := fun r hr => hSub r (List.mem_cons_of_mem _ hr)
    have hAll' : ∀ r ∈ P, AxisStrip.coord ori r ≤ AxisStrip.coord ori p ∨ r ∈ p :: ps := by
      intro r hr
      rcases hAll r hr with hle | hmem
      · exact Or.inl (le_trans hle hprevLe)
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact Or.inl hprevLe
        · exact Or.inr hmem'
    let cand : AxisStrip := ⟨ori, AxisStrip.coord ori prev, AxisStrip.coord ori p, hprevLe⟩
    have hCandVE : cand.IsValidEmpty P := by
      refine ⟨fun r hr ⟨h1, h2⟩ => ?_,
        ⟨prev, hSub prev (by simp), le_rfl⟩,
        ⟨p, hSub p (by simp), le_rfl⟩, hBest.2.2.2⟩
      rcases hAll r hr with hle | hmem
      · linarith
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · linarith
        · rcases List.mem_cons.mp hmem' with rfl | hmem''
          · linarith
          · have := (List.pairwise_cons.mp hTail).1 r hmem''
            linarith
    let best' : AxisStrip := if best.width < cand.width then cand else best
    have hBest'VE : best'.IsValidEmpty P := by
      dsimp only [best']
      split_ifs
      · exact hCandVE
      · exact hBest
    have hRet : (maxGapScanLoop ori prev (p :: ps) best).ret =
        (maxGapScanLoop ori p ps best').ret := by
      simp only [maxGapScanLoop, TimeSpaceM.ret_bind, hprevLe, ↓reduceDIte]
      rfl
    rw [hRet]
    exact ih p best' hSub' hTail hAll' hBest'VE

/-- Correctness and optimality of `maxGapScan` on a sorted permutation of `pts`. -/
theorem maxGapScan_spec (ori : StripOrientation) (pts sorted : List (ℝ × ℝ))
    (hSort : List.Pairwise (fun a b => AxisStrip.coord ori a ≤ AxisStrip.coord ori b) sorted)
    (hPerm : List.Perm sorted pts) (hCard : 2 ≤ pts.toFinset.card) :
    (maxGapScan ori sorted).ret.IsValidEmpty pts.toFinset ∧
    (∀ T : AxisStrip, T.orientation = ori → T.IsValidEmpty pts.toFinset →
      T.width ≤ (maxGapScan ori sorted).ret.width) := by
  have hmem : ∀ r, r ∈ sorted ↔ r ∈ pts.toFinset := fun r => by
    rw [List.mem_toFinset]; exact hPerm.mem_iff
  cases sorted with
  | nil =>
    exfalso
    have : pts.toFinset = ∅ := by ext r; simp [← hmem]
    rw [this] at hCard; simp at hCard
  | cons p ps =>
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < pts.toFinset.card)
    let init : AxisStrip := ⟨ori, AxisStrip.coord ori p, AxisStrip.coord ori p, le_rfl⟩
    have hInitVE : init.IsValidEmpty pts.toFinset :=
      ⟨fun _ _ ⟨h1, h2⟩ => by linarith,
       ⟨p, (hmem p).mp (by simp), le_rfl⟩,
       ⟨p, (hmem p).mp (by simp), le_rfl⟩, u, hu, v, hv, huv⟩
    have hVE := maxGapScanLoop_validEmpty ori pts.toFinset p ps init
      (fun r hr => (hmem r).mp hr) hSort (fun r hr => Or.inr ((hmem r).mpr hr)) hInitVE
    have hInv := maxGapScanLoop_inv ori p ps init hSort rfl
    refine ⟨by simpa [maxGapScan] using hVE, fun T hTori hTVE => ?_⟩
    obtain ⟨hTEmpty, ⟨a, ha, haLe⟩, ⟨b, hb, hbGe⟩, _⟩ := hTVE
    rw [hTori] at haLe hbGe
    have hTEmpty' : ∀ r ∈ pts.toFinset,
        ¬ (T.lo < AxisStrip.coord ori r ∧ AxisStrip.coord ori r < T.hi) := by
      simpa [AxisStrip.isEmpty_iff, hTori] using hTEmpty
    have := hInv.2.2 T hTori ⟨a, (hmem a).mpr ha, haLe⟩ ⟨b, (hmem b).mpr hb, hbGe⟩
      (fun r hr => hTEmpty' r ((hmem r).mp hr))
    simpa [maxGapScan] using this

/-- Time bound for `maxGapScan`: `≤ sorted.length + 1`. -/
theorem maxGapScan_time (ori : StripOrientation) (sorted : List (ℝ × ℝ)) :
    (maxGapScan ori sorted).time ≤ sorted.length + 1 := by
  cases sorted with
  | nil => simp [maxGapScan]
  | cons p ps =>
    simp only [maxGapScan, TimeSpaceM.time_bind,
      TimeSpaceM.time_step, maxGapScanLoop_time, List.length_cons]
    omega

/-- Space bound for `maxGapScan`: `≤ 1`. -/
theorem maxGapScan_space (ori : StripOrientation) (sorted : List (ℝ × ℝ)) :
    (maxGapScan ori sorted).space ≤ 1 := by
  cases sorted with
  | nil => simp [maxGapScan]
  | cons p ps =>
    simp only [maxGapScan, TimeSpaceM.space_bind,
      TimeSpaceM.space_step]
    exact max_le le_rfl (maxGapScanLoop_space _ _ _ _)

/-- Compute a widest valid empty axis-parallel strip in `O(n)` time given `ptsX` (sorted by `x`)
and `ptsY` (sorted by `y`). -/
noncomputable def computeWidestStripGivenSorted (ptsX ptsY : List (ℝ × ℝ)) :
    TimeSpaceM AxisStrip := do
  let sv ← maxGapScan .vertical ptsX
  let sh ← maxGapScan .horizontal ptsY
  TimeSpaceM.step 1 1
  return if sv.width < sh.width then sh else sv

/-- Correctness and optimality of `computeWidestStripGivenSorted` over all valid empty
axis-parallel strips. -/
theorem computeWidestStripGivenSorted_spec (pts ptsX ptsY : List (ℝ × ℝ))
    (hSortX : List.Pairwise (fun a b => a.1 ≤ b.1) ptsX) (hPermX : List.Perm ptsX pts)
    (hSortY : List.Pairwise (fun a b => a.2 ≤ b.2) ptsY) (hPermY : List.Perm ptsY pts)
    (hCard : 2 ≤ pts.toFinset.card) :
    (computeWidestStripGivenSorted ptsX ptsY).ret.IsValidEmpty pts.toFinset ∧
    ∀ S : AxisStrip, S.IsValidEmpty pts.toFinset →
      S.width ≤ (computeWidestStripGivenSorted ptsX ptsY).ret.width := by
  have hv := maxGapScan_spec .vertical pts ptsX hSortX hPermX hCard
  have hh := maxGapScan_spec .horizontal pts ptsY hSortY hPermY hCard
  simp only [computeWidestStripGivenSorted, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]
  split_ifs with h
  · refine ⟨hh.1, fun S hS => ?_⟩
    cases hOri : S.orientation with
    | vertical => exact le_trans (hv.2 S hOri hS) (le_of_lt h)
    | horizontal => exact hh.2 S hOri hS
  · refine ⟨hv.1, fun S hS => ?_⟩
    cases hOri : S.orientation with
    | vertical => exact hv.2 S hOri hS
    | horizontal => exact le_trans (hh.2 S hOri hS) (not_lt.mp h)

/-- Time bound for `computeWidestStripGivenSorted`: `≤ ptsX.length + ptsY.length + 3`. -/
theorem computeWidestStripGivenSorted_time (ptsX ptsY : List (ℝ × ℝ)) :
    (computeWidestStripGivenSorted ptsX ptsY).time ≤ ptsX.length + ptsY.length + 3 := by
  have hv := maxGapScan_time .vertical ptsX
  have hh := maxGapScan_time .horizontal ptsY
  simp only [computeWidestStripGivenSorted, TimeSpaceM.time_bind,
    TimeSpaceM.time_pure, TimeSpaceM.time_step]
  omega

/-- Extra space bound for `computeWidestStripGivenSorted`: `≤ 1`. -/
theorem computeWidestStripGivenSorted_space (ptsX ptsY : List (ℝ × ℝ)) :
    (computeWidestStripGivenSorted ptsX ptsY).space ≤ 1 := by
  have hv := maxGapScan_space .vertical ptsX
  have hh := maxGapScan_space .horizontal ptsY
  simp only [computeWidestStripGivenSorted, TimeSpaceM.space_bind,
    TimeSpaceM.space_pure, TimeSpaceM.space_step]
  omega

end Papers.arxiv_1811_06217
