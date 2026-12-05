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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1811_06217.CostModel
public import Papers.arxiv_1811_06217.Defs
public import Papers.arxiv_1811_06217.SegmentDragging

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Widest Empty Axis-Parallel L-Shaped Corridor (Theorem 1)

This module formalizes Theorem 1 (`thm:L-corridor`, `main.tex:394–414`) of Sang Won Bae,
Arpita Baral, and Priya Ranjan Sinha Mahapatra, *"Maximum-Width Empty Square and Rectangular
Annulus"* (`arXiv:1811.06217`), corresponding to Case (ii) of Observation 1.

Using the verified 2D segment-dragging structure `SegDrag2D` (`O(n log n)` build, `O(n)` space,
`O(log n)` quadrant extreme queries), `computeWidestLCorridor` evaluates all `n²` point-induced
grid corners `x(P) × y(P)` together with `4n` boundary-sentinel corners so that both genuine
two-sided and degenerate strip-like valid empty L-shaped corridors are unconditionally covered.

## Main definitions

* `boundingBoxLoop`: `O(n)`-time, `O(1)`-space bounding box computation.
* `evalLCorridorQuad`, `bestLCorridorCorner`, `bestLCorridorOverGrid`: `O(log n)`-per-corner
  L-corridor candidate evaluation via `SegDrag2D`.
* `computeWidestLCorridor`: `O(n² log n)`-time, `O(n)`-space algorithm for Theorem 1.

## Main results

* `computeWidestLCorridor_correct`: exact validity, emptiness, and global optimality over all
  valid empty axis-parallel L-shaped corridors.
* `computeWidestLCorridor_time`, `computeWidestLCorridor_space`: explicit `ℕ` time and space
  bounds.
* `thm_L_corridor`: Theorem 1 (`thm:L-corridor`) with `Asymptotics.IsBigO` `O(n² log n)` time
  and `O(n)` space bounds.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Bounding Box Helper -/

/-- Compute bounding box `(xMin, xMax, yMin, yMax)` of a point list in `O(n)` time and `O(1)`
space. -/
noncomputable def boundingBoxLoop (rest : List (ℝ × ℝ)) (xMin xMax yMin yMax : ℝ) :
    TimeSpaceM (ℝ × ℝ × ℝ × ℝ) :=
  match rest with
  | [] => return (xMin, xMax, yMin, yMax)
  | p :: ps => do
    TimeSpaceM.step 1 1
    boundingBoxLoop ps (min xMin p.1) (max xMax p.1) (min yMin p.2) (max yMax p.2)

private theorem boundingBoxLoop_time (rest : List (ℝ × ℝ)) (a b c d : ℝ) :
    (boundingBoxLoop rest a b c d).time = rest.length := by
  induction rest generalizing a b c d with
  | nil => rfl
  | cons p ps ih =>
    simp only [boundingBoxLoop, TimeSpaceM.time_bind,
      TimeSpaceM.time_step, List.length_cons]
    rw [ih]; omega

private theorem boundingBoxLoop_space (rest : List (ℝ × ℝ)) (a b c d : ℝ) :
    (boundingBoxLoop rest a b c d).space ≤ 1 := by
  induction rest generalizing a b c d with
  | nil => simp [boundingBoxLoop]
  | cons p ps ih =>
    simp only [boundingBoxLoop, TimeSpaceM.space_bind,
      TimeSpaceM.space_step]
    exact max_le le_rfl (ih _ _ _ _)

private theorem boundingBoxLoop_spec (rest : List (ℝ × ℝ)) (a b c d : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) :
    let res := (boundingBoxLoop rest a b c d).ret
    res.1 ≤ a ∧ b ≤ res.2.1 ∧ res.2.2.1 ≤ c ∧ d ≤ res.2.2.2 ∧
    ∀ p ∈ rest, res.1 ≤ p.1 ∧ p.1 ≤ res.2.1 ∧ res.2.2.1 ≤ p.2 ∧ p.2 ≤ res.2.2.2 := by
  induction rest generalizing a b c d with
  | nil =>
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, fun _ h => by cases h⟩
  | cons q qs ih =>
    have h1 := ih (min a q.1) (max b q.1) (min c q.2) (max d q.2)
      (le_trans (min_le_left _ _) (le_trans hab (le_max_left _ _)))
      (le_trans (min_le_left _ _) (le_trans hcd (le_max_left _ _)))
    simp only [boundingBoxLoop, TimeSpaceM.ret_bind]
    refine ⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2.1,
      le_trans h1.2.2.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2.2.2.1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨le_trans h1.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2.1,
        le_trans h1.2.2.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2.2.2.1⟩
    · exact h1.2.2.2.2 p hp'

/-! ### Quadrant Evaluation and Grid Scan -/

/-- Query one quadrant at corner `o` using `D : SegDrag2D`, returning a candidate `AxisLCorridor`
if the open quadrant contains at least one point of `pts`. -/
noncomputable def evalLCorridorQuad (D : SegDrag2D) (live : ℕ) (q : Quadrant) (o : ℝ × ℝ) :
    TimeSpaceM (Option AxisLCorridor) := do
  let pxOpt ← TimeSpaceM.withSpace live (D.horiz.quadrantExtremeX q o)
  let pyOpt ← TimeSpaceM.withSpace live (D.quadrantExtremeY q o)
  TimeSpaceM.step 1 (live + 1)
  match pxOpt, pyOpt with
  | some px, some py =>
    let dx := q.sx * (px.1 - o.1)
    let dy := q.sy * (py.2 - o.2)
    let w := min dx dy
    if hw : 0 ≤ w then return some ⟨q, o, w, hw⟩ else return none
  | _, _ => return none

private theorem evalLCorridorQuad_time {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (q : Quadrant) (o : ℝ × ℝ) :
    (evalLCorridorQuad D live q o).time ≤ 10 * Nat.clog 2 (pts.length + 1) + 15 := by
  have hx := D.horiz.quadrantExtremeX_time hD.1 q o
  have hy := D.quadrantExtremeY_time hD q o
  simp only [evalLCorridorQuad, TimeSpaceM.time_bind, TimeSpaceM.ret_withSpace,
    TimeSpaceM.time_withSpace, TimeSpaceM.time_step]
  cases (D.horiz.quadrantExtremeX q o).ret <;> cases (D.quadrantExtremeY q o).ret
  all_goals dsimp only
  all_goals try split_ifs
  all_goals simp only [TimeSpaceM.time_pure]
  all_goals omega

private theorem evalLCorridorQuad_space (D : SegDrag2D) (live : ℕ) (q : Quadrant) (o : ℝ × ℝ) :
    (evalLCorridorQuad D live q o).space ≤ live + 1 := by
  have hx := D.horiz.quadrantExtremeX_space q o
  have hy := D.quadrantExtremeY_space q o
  simp only [evalLCorridorQuad, TimeSpaceM.space_bind,
    TimeSpaceM.ret_withSpace, TimeSpaceM.space_withSpace,
      TimeSpaceM.space_step]
  cases (D.horiz.quadrantExtremeX q o).ret <;> cases (D.quadrantExtremeY q o).ret
  all_goals dsimp only
  all_goals try split_ifs
  all_goals simp only [TimeSpaceM.space_pure]
  all_goals omega

private theorem evalLCorridorQuad_valid {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (q : Quadrant) (o : ℝ × ℝ)
    (hBound : (∃ p ∈ pts, p.1 = o.1) ∨ (∃ p ∈ pts, p.2 = o.2)) :
    ∀ L, (evalLCorridorQuad D live q o).ret = some L → L.IsValidEmpty pts.toFinset := by
  intro L hEq
  have hsx := D.horiz.quadrantExtremeX_spec hD.1 q o
  have hsy := D.quadrantExtremeY_spec hD q o
  simp only [evalLCorridorQuad, TimeSpaceM.ret_bind, TimeSpaceM.ret_withSpace]
    at hEq
  cases hox : (D.horiz.quadrantExtremeX q o).ret with
  | none => simp [hox] at hEq
  | some px =>
    cases hoy : (D.quadrantExtremeY q o).ret with
    | none => simp [hox, hoy] at hEq
    | some py =>
      simp only [hox, hoy] at hEq
      obtain ⟨hpxMem, hpxIn, hpxMin⟩ := hsx.1 px hox
      obtain ⟨hpyMem, hpyIn, hpyMin⟩ := hsy.1 py hoy
      have hwpos : 0 < min (q.sx * (px.1 - o.1)) (q.sy * (py.2 - o.2)) :=
        lt_min hpxIn.1 hpyIn.2
      have hwnn : 0 ≤ min (q.sx * (px.1 - o.1)) (q.sy * (py.2 - o.2)) := le_of_lt hwpos
      simp only [hwnn, ↓reduceDIte, TimeSpaceM.ret_pure, Option.some.injEq] at hEq
      subst hEq
      refine ⟨fun r hr hOpen => ?_, ?_, ?_⟩
      · have hrList : r ∈ pts := List.mem_toFinset.mp hr
        have hrQuad : SegDragStruct.inOpenQuadrant q o r := hOpen
        exact ⟨le_trans (min_le_left _ _) (hpxMin r hrList hrQuad),
               le_trans (min_le_right _ _) (hpyMin r hrList hrQuad)⟩
      · refine ⟨px, List.mem_toFinset.mpr hpxMem, ?_⟩
        exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (hpyMin px hpxMem hpxIn)⟩
      · rcases hBound with ⟨p0, hp0, hp0x⟩ | ⟨p0, hp0, hp0y⟩
        · refine ⟨p0, List.mem_toFinset.mpr hp0, fun ⟨h1, _⟩ => ?_⟩
          rw [hp0x, sub_self, mul_zero] at h1
          linarith
        · refine ⟨p0, List.mem_toFinset.mpr hp0, fun ⟨_, h2⟩ => ?_⟩
          rw [hp0y, sub_self, mul_zero] at h2
          linarith

private theorem evalLCorridorQuad_ge {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (q : Quadrant) (o : ℝ × ℝ) (w : ℝ) (hwpos : 0 < w)
    (hNonempty : ∃ p ∈ pts, SegDragStruct.inOpenQuadrant q o p)
    (hAll : ∀ r ∈ pts, SegDragStruct.inOpenQuadrant q o r →
      w ≤ q.sx * (r.1 - o.1) ∧ w ≤ q.sy * (r.2 - o.2)) :
    ∃ L, (evalLCorridorQuad D live q o).ret = some L ∧ w ≤ L.width := by
  have hsx := D.horiz.quadrantExtremeX_spec hD.1 q o
  have hsy := D.quadrantExtremeY_spec hD q o
  obtain ⟨p0, hp0, hp0In⟩ := hNonempty
  have hoxNe : (D.horiz.quadrantExtremeX q o).ret ≠ none := fun h => hsx.2.mp h p0 hp0 hp0In
  have hoyNe : (D.quadrantExtremeY q o).ret ≠ none := fun h => hsy.2.mp h p0 hp0 hp0In
  cases hox : (D.horiz.quadrantExtremeX q o).ret with
  | none => exact absurd hox hoxNe
  | some px =>
    cases hoy : (D.quadrantExtremeY q o).ret with
    | none => exact absurd hoy hoyNe
    | some py =>
      obtain ⟨hpxMem, hpxIn, _⟩ := hsx.1 px hox
      obtain ⟨hpyMem, hpyIn, _⟩ := hsy.1 py hoy
      have hw1 : w ≤ q.sx * (px.1 - o.1) := (hAll px hpxMem hpxIn).1
      have hw2 : w ≤ q.sy * (py.2 - o.2) := (hAll py hpyMem hpyIn).2
      have hwnn : 0 ≤ min (q.sx * (px.1 - o.1)) (q.sy * (py.2 - o.2)) :=
        le_trans (le_of_lt hwpos) (le_min hw1 hw2)
      refine ⟨⟨q, o, min (q.sx * (px.1 - o.1)) (q.sy * (py.2 - o.2)), hwnn⟩, ?_, le_min hw1 hw2⟩
      simp [evalLCorridorQuad, hox, hoy, le_min_iff.mp hwnn]

/-- Keep the wider of two optional `AxisLCorridor`s. -/
@[expose] noncomputable def pickBetterLCorridor (a b : Option AxisLCorridor) :
    Option AxisLCorridor :=
  match a, b with
  | none, y => y
  | x, none => x
  | some La, some Lb => if La.width < Lb.width then some Lb else some La

private theorem pickBetterLCorridor_valid {P : Finset (ℝ × ℝ)} {a b : Option AxisLCorridor}
    (ha : ∀ L, a = some L → L.IsValidEmpty P) (hb : ∀ L, b = some L → L.IsValidEmpty P) :
    ∀ L, pickBetterLCorridor a b = some L → L.IsValidEmpty P := by
  cases a with
  | none => exact hb
  | some La =>
    cases b with
    | none => exact ha
    | some Lb =>
      intro L hL
      simp only [pickBetterLCorridor] at hL
      split_ifs at hL with h
      · cases Option.some.inj hL; exact hb Lb rfl
      · cases Option.some.inj hL; exact ha La rfl

private theorem pickBetterLCorridor_ge_left {a b : Option AxisLCorridor} {La : AxisLCorridor}
    (ha : a = some La) :
    ∃ L, pickBetterLCorridor a b = some L ∧ La.width ≤ L.width := by
  subst ha
  cases b with
  | none => exact ⟨La, rfl, le_rfl⟩
  | some Lb =>
    simp only [pickBetterLCorridor]
    split_ifs with h
    · exact ⟨Lb, rfl, le_of_lt h⟩
    · exact ⟨La, rfl, le_rfl⟩

private theorem pickBetterLCorridor_ge_right {a b : Option AxisLCorridor} {Lb : AxisLCorridor}
    (hb : b = some Lb) :
    ∃ L, pickBetterLCorridor a b = some L ∧ Lb.width ≤ L.width := by
  subst hb
  cases a with
  | none => exact ⟨Lb, rfl, le_rfl⟩
  | some La =>
    simp only [pickBetterLCorridor]
    split_ifs with h
    · exact ⟨Lb, rfl, le_rfl⟩
    · exact ⟨La, rfl, not_lt.mp h⟩

/-- Evaluate all 4 quadrants at corner `o` and update `best`. -/
noncomputable def bestLCorridorCorner (D : SegDrag2D) (live : ℕ) (o : ℝ × ℝ)
    (best : Option AxisLCorridor) : TimeSpaceM (Option AxisLCorridor) := do
  let c1 ← evalLCorridorQuad D live .topRight o
  let b1 := pickBetterLCorridor best c1
  let c2 ← evalLCorridorQuad D live .topLeft o
  let b2 := pickBetterLCorridor b1 c2
  let c3 ← evalLCorridorQuad D live .bottomLeft o
  let b3 := pickBetterLCorridor b2 c3
  let c4 ← evalLCorridorQuad D live .bottomRight o
  return pickBetterLCorridor b3 c4

private theorem bestLCorridorCorner_time {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (o : ℝ × ℝ) (best : Option AxisLCorridor) :
    (bestLCorridorCorner D live o best).time ≤ 40 * Nat.clog 2 (pts.length + 1) + 60 := by
  have h1 := evalLCorridorQuad_time hD live .topRight o
  have h2 := evalLCorridorQuad_time hD live .topLeft o
  have h3 := evalLCorridorQuad_time hD live .bottomLeft o
  have h4 := evalLCorridorQuad_time hD live .bottomRight o
  simp only [bestLCorridorCorner, TimeSpaceM.time_bind,
    TimeSpaceM.time_pure]
  omega

private theorem bestLCorridorCorner_space (D : SegDrag2D) (live : ℕ) (o : ℝ × ℝ)
    (best : Option AxisLCorridor) :
    (bestLCorridorCorner D live o best).space ≤ live + 1 := by
  have h1 := evalLCorridorQuad_space D live .topRight o
  have h2 := evalLCorridorQuad_space D live .topLeft o
  have h3 := evalLCorridorQuad_space D live .bottomLeft o
  have h4 := evalLCorridorQuad_space D live .bottomRight o
  simp only [bestLCorridorCorner, TimeSpaceM.space_bind,
    TimeSpaceM.space_pure]
  omega

private theorem bestLCorridorCorner_spec {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (o : ℝ × ℝ) (best : Option AxisLCorridor)
    (hBound : (∃ p ∈ pts, p.1 = o.1) ∨ (∃ p ∈ pts, p.2 = o.2))
    (hBest : ∀ L, best = some L → L.IsValidEmpty pts.toFinset) :
    (∀ L, (bestLCorridorCorner D live o best).ret = some L → L.IsValidEmpty pts.toFinset) ∧
    (∀ L0, best = some L0 →
      ∃ L, (bestLCorridorCorner D live o best).ret = some L ∧ L0.width ≤ L.width) ∧
    (∀ q L0, (evalLCorridorQuad D live q o).ret = some L0 →
      ∃ L, (bestLCorridorCorner D live o best).ret = some L ∧ L0.width ≤ L.width) := by
  let c1 := (evalLCorridorQuad D live .topRight o).ret
  let c2 := (evalLCorridorQuad D live .topLeft o).ret
  let c3 := (evalLCorridorQuad D live .bottomLeft o).ret
  let c4 := (evalLCorridorQuad D live .bottomRight o).ret
  have hv1 := evalLCorridorQuad_valid hD live .topRight o hBound
  have hv2 := evalLCorridorQuad_valid hD live .topLeft o hBound
  have hv3 := evalLCorridorQuad_valid hD live .bottomLeft o hBound
  have hv4 := evalLCorridorQuad_valid hD live .bottomRight o hBound
  have hRet : (bestLCorridorCorner D live o best).ret =
      pickBetterLCorridor (pickBetterLCorridor (pickBetterLCorridor
        (pickBetterLCorridor best c1) c2) c3) c4 := rfl
  rw [hRet]
  refine ⟨?_, ?_, ?_⟩
  · exact pickBetterLCorridor_valid (pickBetterLCorridor_valid
      (pickBetterLCorridor_valid (pickBetterLCorridor_valid hBest hv1) hv2) hv3) hv4
  · intro L0 hL0
    obtain ⟨L1, h1, hw1⟩ := pickBetterLCorridor_ge_left (b := c1) hL0
    obtain ⟨L2, h2, hw2⟩ := pickBetterLCorridor_ge_left (b := c2) h1
    obtain ⟨L3, h3, hw3⟩ := pickBetterLCorridor_ge_left (b := c3) h2
    obtain ⟨L4, h4, hw4⟩ := pickBetterLCorridor_ge_left (b := c4) h3
    exact ⟨L4, h4, by linarith⟩
  · intro q L0 hL0
    cases q with
    | topRight =>
      obtain ⟨L1, h1, hw1⟩ := pickBetterLCorridor_ge_right (a := best) hL0
      obtain ⟨L2, h2, hw2⟩ := pickBetterLCorridor_ge_left (b := c2) h1
      obtain ⟨L3, h3, hw3⟩ := pickBetterLCorridor_ge_left (b := c3) h2
      obtain ⟨L4, h4, hw4⟩ := pickBetterLCorridor_ge_left (b := c4) h3
      exact ⟨L4, h4, by linarith⟩
    | topLeft =>
      obtain ⟨L2, h2, hw2⟩ := pickBetterLCorridor_ge_right
        (a := pickBetterLCorridor best c1) hL0
      obtain ⟨L3, h3, hw3⟩ := pickBetterLCorridor_ge_left (b := c3) h2
      obtain ⟨L4, h4, hw4⟩ := pickBetterLCorridor_ge_left (b := c4) h3
      exact ⟨L4, h4, by linarith⟩
    | bottomLeft =>
      obtain ⟨L3, h3, hw3⟩ := pickBetterLCorridor_ge_right
        (a := pickBetterLCorridor (pickBetterLCorridor best c1) c2) hL0
      obtain ⟨L4, h4, hw4⟩ := pickBetterLCorridor_ge_left (b := c4) h3
      exact ⟨L4, h4, by linarith⟩
    | bottomRight =>
      exact pickBetterLCorridor_ge_right
        (a := pickBetterLCorridor (pickBetterLCorridor (pickBetterLCorridor best c1) c2) c3) hL0

/-- Scan all corners `(x, y)` for `y ∈ ys` at fixed `x`. -/
noncomputable def bestLCorridorOverY (D : SegDrag2D) (live : ℕ) (x : ℝ) (ys : List ℝ)
    (best : Option AxisLCorridor) : TimeSpaceM (Option AxisLCorridor) :=
  match ys with
  | [] => return best
  | y :: ys' => do
    TimeSpaceM.step 1 (live + 1)
    let best' ← bestLCorridorCorner D live (x, y) best
    bestLCorridorOverY D live x ys' best'

/-- Scan all grid corners `(x, y) ∈ xs × ys` in `O(|xs| · |ys| · log n)` time and `O(1)` extra
space. -/
noncomputable def bestLCorridorOverGrid (D : SegDrag2D) (live : ℕ) (xs ys : List ℝ)
    (best : Option AxisLCorridor) : TimeSpaceM (Option AxisLCorridor) :=
  match xs with
  | [] => return best
  | x :: xs' => do
    TimeSpaceM.step 1 (live + 1)
    let best' ← bestLCorridorOverY D live x ys best
    bestLCorridorOverGrid D live xs' ys best'

private theorem bestLCorridorOverY_time {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (x : ℝ) (ys : List ℝ) (best : Option AxisLCorridor) :
    (bestLCorridorOverY D live x ys best).time ≤
      ys.length * (40 * Nat.clog 2 (pts.length + 1) + 61) := by
  induction ys generalizing best with
  | nil => simp [bestLCorridorOverY]
  | cons y ys' ih =>
    have hc := bestLCorridorCorner_time hD live (x, y) best
    have hr := ih (bestLCorridorCorner D live (x, y) best).ret
    simp only [bestLCorridorOverY, TimeSpaceM.time_bind,
      TimeSpaceM.time_step, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem bestLCorridorOverY_space (D : SegDrag2D) (live : ℕ) (x : ℝ) (ys : List ℝ)
    (best : Option AxisLCorridor) :
    (bestLCorridorOverY D live x ys best).space ≤ live + 1 := by
  induction ys generalizing best with
  | nil => simp [bestLCorridorOverY]
  | cons y ys' ih =>
    have hc := bestLCorridorCorner_space D live (x, y) best
    have hr := ih (bestLCorridorCorner D live (x, y) best).ret
    simp only [bestLCorridorOverY, TimeSpaceM.space_bind,
      TimeSpaceM.space_step]
    omega

private theorem bestLCorridorOverY_spec {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (x : ℝ) (ys : List ℝ) (best : Option AxisLCorridor)
    (hBound : ∀ y ∈ ys, (∃ p ∈ pts, p.1 = x) ∨ (∃ p ∈ pts, p.2 = y))
    (hBest : ∀ L, best = some L → L.IsValidEmpty pts.toFinset) :
    (∀ L, (bestLCorridorOverY D live x ys best).ret = some L → L.IsValidEmpty pts.toFinset) ∧
    (∀ L0, best = some L0 →
      ∃ L, (bestLCorridorOverY D live x ys best).ret = some L ∧ L0.width ≤ L.width) ∧
    (∀ y ∈ ys, ∀ q L0, (evalLCorridorQuad D live q (x, y)).ret = some L0 →
      ∃ L, (bestLCorridorOverY D live x ys best).ret = some L ∧ L0.width ≤ L.width) := by
  induction ys generalizing best with
  | nil =>
    exact ⟨hBest, fun L0 h => ⟨L0, h, le_rfl⟩, fun _ hy => by cases hy⟩
  | cons y ys' ih =>
    have hc := bestLCorridorCorner_spec hD live (x, y) best (hBound y (by simp)) hBest
    have hr := ih (bestLCorridorCorner D live (x, y) best).ret
      (fun y' hy' => hBound y' (List.mem_cons_of_mem _ hy')) hc.1
    refine ⟨hr.1, fun L0 hL0 => ?_, fun y' hy' q L0 hL0 => ?_⟩
    · obtain ⟨L1, h1, hw1⟩ := hc.2.1 L0 hL0
      obtain ⟨L2, h2, hw2⟩ := hr.2.1 L1 h1
      exact ⟨L2, h2, le_trans hw1 hw2⟩
    · rcases List.mem_cons.mp hy' with rfl | hy''
      · obtain ⟨L1, h1, hw1⟩ := hc.2.2 q L0 hL0
        obtain ⟨L2, h2, hw2⟩ := hr.2.1 L1 h1
        exact ⟨L2, h2, le_trans hw1 hw2⟩
      · exact hr.2.2 y' hy'' q L0 hL0

private theorem bestLCorridorOverGrid_time {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (xs ys : List ℝ) (best : Option AxisLCorridor) :
    (bestLCorridorOverGrid D live xs ys best).time ≤
      xs.length * (ys.length * (40 * Nat.clog 2 (pts.length + 1) + 61) + 1) := by
  induction xs generalizing best with
  | nil => simp [bestLCorridorOverGrid]
  | cons x xs' ih =>
    have hy := bestLCorridorOverY_time hD live x ys best
    have hr := ih (bestLCorridorOverY D live x ys best).ret
    simp only [bestLCorridorOverGrid, TimeSpaceM.time_bind,
      TimeSpaceM.time_step, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem bestLCorridorOverGrid_space (D : SegDrag2D) (live : ℕ) (xs ys : List ℝ)
    (best : Option AxisLCorridor) :
    (bestLCorridorOverGrid D live xs ys best).space ≤ live + 1 := by
  induction xs generalizing best with
  | nil => simp [bestLCorridorOverGrid]
  | cons x xs' ih =>
    have hy := bestLCorridorOverY_space D live x ys best
    have hr := ih (bestLCorridorOverY D live x ys best).ret
    simp only [bestLCorridorOverGrid, TimeSpaceM.space_bind,
      TimeSpaceM.space_step]
    omega

private theorem bestLCorridorOverGrid_spec {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (live : ℕ) (xs ys : List ℝ) (best : Option AxisLCorridor)
    (hBound : ∀ x ∈ xs, ∀ y ∈ ys, (∃ p ∈ pts, p.1 = x) ∨ (∃ p ∈ pts, p.2 = y))
    (hBest : ∀ L, best = some L → L.IsValidEmpty pts.toFinset) :
    (∀ L, (bestLCorridorOverGrid D live xs ys best).ret = some L → L.IsValidEmpty pts.toFinset) ∧
    (∀ L0, best = some L0 →
      ∃ L, (bestLCorridorOverGrid D live xs ys best).ret = some L ∧ L0.width ≤ L.width) ∧
    (∀ x ∈ xs, ∀ y ∈ ys, ∀ q L0, (evalLCorridorQuad D live q (x, y)).ret = some L0 →
      ∃ L, (bestLCorridorOverGrid D live xs ys best).ret = some L ∧ L0.width ≤ L.width) := by
  induction xs generalizing best with
  | nil =>
    exact ⟨hBest, fun L0 h => ⟨L0, h, le_rfl⟩, fun _ hx => by cases hx⟩
  | cons x xs' ih =>
    have hy := bestLCorridorOverY_spec hD live x ys best (hBound x (by simp)) hBest
    have hr := ih (bestLCorridorOverY D live x ys best).ret
      (fun x' hx' => hBound x' (List.mem_cons_of_mem _ hx')) hy.1
    refine ⟨hr.1, fun L0 hL0 => ?_, fun x' hx' y hy' q L0 hL0 => ?_⟩
    · obtain ⟨L1, h1, hw1⟩ := hy.2.1 L0 hL0
      obtain ⟨L2, h2, hw2⟩ := hr.2.1 L1 h1
      exact ⟨L2, h2, le_trans hw1 hw2⟩
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · obtain ⟨L1, h1, hw1⟩ := hy.2.2 y hy' q L0 hL0
        obtain ⟨L2, h2, hw2⟩ := hr.2.1 L1 h1
        exact ⟨L2, h2, le_trans hw1 hw2⟩
      · exact hr.2.2 x' hx'' y hy' q L0 hL0

/-! ### Main L-Corridor Algorithm and Theorem 1 (`thm:L-corridor`) -/

/-- Compute a widest valid empty axis-parallel L-shaped corridor (Theorem 1 / `thm:L-corridor`)
in `O(n² log n)` time and `O(n)` space using `SegDrag2D`. Queries all `n²` grid corners
`x(P) × y(P)` plus `4n` boundary-sentinel corners `{xLo, xHi} × y(P)` and `x(P) × {yLo, yHi}`
so that one-sided (strip-like) valid empty L-corridors are also unconditionally covered. -/
noncomputable def computeWidestLCorridor (pts : List (ℝ × ℝ)) : TimeSpaceM AxisLCorridor :=
  match pts with
  | [] => ⟨⟨.topRight, (0, 0), 0, le_rfl⟩, 1, 1⟩
  | p0 :: ps => do
    let D ← SegDrag2D.build (p0 :: ps)
    let live0 := D.wordSpace + 2 * (p0 :: ps).length + 4
    let (xMin, xMax, yMin, yMax) ←
      TimeSpaceM.withSpace live0 (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2)
    let diam := max (xMax - xMin) (yMax - yMin)
    let xLo := xMin - (diam + 1)
    let xHi := xMax + (diam + 1)
    let yLo := yMin - (diam + 1)
    let yHi := yMax + (diam + 1)
    let xs := (p0 :: ps).map Prod.fst
    let ys := (p0 :: ps).map Prod.snd
    TimeSpaceM.step (2 * (p0 :: ps).length + 4) (live0 + 2 * (p0 :: ps).length + 4)
    let live := live0 + 2 * (p0 :: ps).length + 4
    let b1 ← bestLCorridorOverGrid D live xs ys none
    let b2 ← bestLCorridorOverGrid D live [xLo, xHi] ys b1
    let b3 ← bestLCorridorOverGrid D live xs [yLo, yHi] b2
    return b3.getD ⟨.topRight, (0, 0), 0, le_rfl⟩

/-- Any valid empty `AxisLCorridor` of positive width is bounded above in width by one of the
`n² + 4n` queried grid/sentinel corners. -/
private theorem exists_grid_corner_ge_lCorridor {pts : List (ℝ × ℝ)}
    {xMin xMax yMin yMax : ℝ}
    (hBox : ∀ p ∈ pts, xMin ≤ p.1 ∧ p.1 ≤ xMax ∧ yMin ≤ p.2 ∧ p.2 ≤ yMax)
    {L : AxisLCorridor} (hL : L.IsValidEmpty pts.toFinset) (hwpos : 0 < L.width) :
    let diam := max (xMax - xMin) (yMax - yMin)
    let xLo := xMin - (diam + 1)
    let xHi := xMax + (diam + 1)
    let yLo := yMin - (diam + 1)
    let yHi := yMax + (diam + 1)
    let xs := pts.map Prod.fst
    let ys := pts.map Prod.snd
    ∃ x1 y1,
      ((x1 ∈ xs ∧ y1 ∈ ys) ∨ (x1 ∈ [xLo, xHi] ∧ y1 ∈ ys) ∨ (x1 ∈ xs ∧ y1 ∈ [yLo, yHi])) ∧
      (∃ p ∈ pts, SegDragStruct.inOpenQuadrant L.quadrant (x1, y1) p) ∧
      (∀ r ∈ pts, SegDragStruct.inOpenQuadrant L.quadrant (x1, y1) r →
        L.width ≤ L.quadrant.sx * (r.1 - x1) ∧ L.width ≤ L.quadrant.sy * (r.2 - y1)) := by
  classical
  intro diam xLo xHi yLo yHi xs ys
  let P := pts.toFinset
  let q := L.quadrant
  let x0 := L.corner.1
  let y0 := L.corner.2
  let w := L.width
  let Pin : Finset (ℝ × ℝ) := P.filter (fun p => p ∈ L.closedInner)
  let Pout : Finset (ℝ × ℝ) := P.filter (fun p => p ∉ L.closedInner)
  have hPinNe : Pin.Nonempty := by
    obtain ⟨p, hp, hIn⟩ := hL.2.1; exact ⟨p, Finset.mem_filter.mpr ⟨hp, hIn⟩⟩
  have hPoutNe : Pout.Nonempty := by
    obtain ⟨r, hr, hOut⟩ := hL.2.2; exact ⟨r, Finset.mem_filter.mpr ⟨hr, hOut⟩⟩
  have hwLeDiam : w ≤ diam := by
    obtain ⟨A, hAVE, hAW⟩ := L.exists_finite_squareAnnulus hL
    obtain ⟨p, hp, r, hr, hdist⟩ := A.width_le_exists_dist hAVE
    rw [hAW, dist_prod_eq_max_abs] at hdist
    have hpb := hBox p (List.mem_toFinset.mp hp)
    have hrb := hBox r (List.mem_toFinset.mp hr)
    have hx : |p.1 - r.1| ≤ xMax - xMin := abs_le.mpr ⟨by linarith, by linarith⟩
    have hy : |p.2 - r.2| ≤ yMax - yMin := abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_trans hdist (max_le_max hx hy)
  let Px : Finset (ℝ × ℝ) := Pout.filter (fun r => 0 < q.sy * (r.2 - y0))
  have hxChoice : ∃ x1 : ℝ,
      (x1 ∈ xs ∨ (x1 ∈ [xLo, xHi] ∧ ∀ r ∈ pts, diam + 1 ≤ q.sx * (r.1 - x1))) ∧
      (∀ p ∈ Pin, w ≤ q.sx * (p.1 - x1)) ∧
      (∀ r ∈ Pout, 0 < q.sy * (r.2 - y0) → q.sx * (r.1 - x1) ≤ 0) := by
    by_cases hPx : Px.Nonempty
    · obtain ⟨rx, hrxMem, hrxEq⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ (hPx.image (fun r => q.sx * r.1)))
      have hrxPout : rx ∈ Pout := (Finset.mem_filter.mp hrxMem).1
      have hrxP : rx ∈ P := (Finset.mem_filter.mp hrxPout).1
      have hrxY : 0 < q.sy * (rx.2 - y0) := (Finset.mem_filter.mp hrxMem).2
      have hrxX : q.sx * (rx.1 - x0) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact (Finset.mem_filter.mp hrxPout).2 (hL.1 rx hrxP ⟨hpos, hrxY⟩)
      refine ⟨rx.1, Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hrxP)), fun p hp => ?_,
        fun r hr hry => ?_⟩
      · have hpIn := (Finset.mem_filter.mp hp).2.1
        have : q.sx * (p.1 - rx.1) = q.sx * (p.1 - x0) - q.sx * (rx.1 - x0) := by ring
        linarith
      · have hle : q.sx * r.1 ≤ q.sx * rx.1 := by
          rw [hrxEq]
          have hmem : r ∈ Px := Finset.mem_filter.mpr ⟨hr, hry⟩
          exact Finset.le_max' (Px.image (fun r => q.sx * r.1)) _ (Finset.mem_image_of_mem _ hmem)
        linarith [show q.sx * (r.1 - rx.1) = q.sx * r.1 - q.sx * rx.1 by ring]
    · refine ⟨if q.sx = 1 then xLo else xHi, Or.inr ⟨?_, fun r hr => ?_⟩, fun p hp => ?_,
        fun r hr hry => absurd ⟨r, Finset.mem_filter.mpr ⟨hr, hry⟩⟩ hPx⟩
      · split_ifs <;> simp
      · have hrb := hBox r hr
        cases q <;> simp only [Quadrant.sx_topRight, Quadrant.sx_topLeft, Quadrant.sx_bottomLeft,
          Quadrant.sx_bottomRight, one_mul, neg_mul, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num, xLo,
          xHi] <;> linarith
      · have hpb := hBox p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
        cases q <;> simp only [Quadrant.sx_topRight, Quadrant.sx_topLeft, Quadrant.sx_bottomLeft,
          Quadrant.sx_bottomRight, one_mul, neg_mul, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num, xLo,
          xHi] <;> linarith
  obtain ⟨x1, hx1Mem, hx1In, hx1Out⟩ := hxChoice
  let Py : Finset (ℝ × ℝ) := Pout.filter (fun r => 0 < q.sx * (r.1 - x1))
  have hyChoice : ∃ y1 : ℝ,
      (y1 ∈ ys ∨ (y1 ∈ [yLo, yHi] ∧ x1 ∈ xs)) ∧
      (∀ p ∈ Pin, w ≤ q.sy * (p.2 - y1)) ∧
      (∀ r ∈ Pout, 0 < q.sx * (r.1 - x1) → q.sy * (r.2 - y1) ≤ 0) := by
    by_cases hPy : Py.Nonempty
    · obtain ⟨ry, hryMem, hryEq⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ (hPy.image (fun r => q.sy * r.2)))
      have hryPout : ry ∈ Pout := (Finset.mem_filter.mp hryMem).1
      have hryP : ry ∈ P := (Finset.mem_filter.mp hryPout).1
      have hryX : 0 < q.sx * (ry.1 - x1) := (Finset.mem_filter.mp hryMem).2
      have hryY : q.sy * (ry.2 - y0) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact not_le_of_gt hryX (hx1Out ry hryPout hpos)
      refine ⟨ry.2, Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hryP)), fun p hp => ?_,
        fun r hr hrx => ?_⟩
      · have hpIn := (Finset.mem_filter.mp hp).2.2
        have : q.sy * (p.2 - ry.2) = q.sy * (p.2 - y0) - q.sy * (ry.2 - y0) := by ring
        linarith
      · have hle : q.sy * r.2 ≤ q.sy * ry.2 := by
          rw [hryEq]
          have hmem : r ∈ Py := Finset.mem_filter.mpr ⟨hr, hrx⟩
          exact Finset.le_max' (Py.image (fun r => q.sy * r.2)) _ (Finset.mem_image_of_mem _ hmem)
        linarith [show q.sy * (r.2 - ry.2) = q.sy * r.2 - q.sy * ry.2 by ring]
    · have hx1xs : x1 ∈ xs := by
        rcases hx1Mem with h | ⟨_, hsent⟩
        · exact h
        · exfalso
          obtain ⟨r0, hr0⟩ := hPoutNe
          have hr0List : r0 ∈ pts := List.mem_toFinset.mp (Finset.mem_filter.mp hr0).1
          have hpos : 0 < q.sx * (r0.1 - x1) := by linarith [hsent r0 hr0List, hwLeDiam, hwpos]
          exact hPy ⟨r0, Finset.mem_filter.mpr ⟨hr0, hpos⟩⟩
      refine ⟨if q.sy = 1 then yLo else yHi, Or.inr ⟨by split_ifs <;> simp, hx1xs⟩,
        fun p hp => ?_, fun r hr hrx => absurd ⟨r, Finset.mem_filter.mpr ⟨hr, hrx⟩⟩ hPy⟩
      have hpb := hBox p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      cases q <;> simp only [Quadrant.sy_topRight, Quadrant.sy_topLeft, Quadrant.sy_bottomLeft,
        Quadrant.sy_bottomRight, one_mul, neg_mul, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num, yLo,
        yHi] <;> linarith
  obtain ⟨y1, hy1Mem, hy1In, hy1Out⟩ := hyChoice
  refine ⟨x1, y1, ?_, ?_, ?_⟩
  · rcases hx1Mem with hx | ⟨hx, _⟩
    · rcases hy1Mem with hy | ⟨hy, _⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · rcases hy1Mem with hy | ⟨hy, hx'⟩
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
      · exact Or.inr (Or.inr ⟨hx', hy⟩)
  · obtain ⟨p0, hp0⟩ := hPinNe
    exact ⟨p0, List.mem_toFinset.mp (Finset.mem_filter.mp hp0).1,
      lt_of_lt_of_le hwpos (hx1In p0 hp0), lt_of_lt_of_le hwpos (hy1In p0 hp0)⟩
  · intro r hr ⟨hrx, hry⟩
    have hrP : r ∈ P := List.mem_toFinset.mpr hr
    by_cases hrIn : r ∈ L.closedInner
    · have hmem : r ∈ Pin := Finset.mem_filter.mpr ⟨hrP, hrIn⟩
      exact ⟨hx1In r hmem, hy1In r hmem⟩
    · exfalso
      have hmem : r ∈ Pout := Finset.mem_filter.mpr ⟨hrP, hrIn⟩
      exact not_le_of_gt hry (hy1Out r hmem hrx)

/-- Any valid empty `AxisStrip` of positive width induces a valid empty `AxisLCorridor` of the same
width. -/
private theorem axisStrip_to_lCorridor {pts : List (ℝ × ℝ)} {xMin xMax yMin yMax : ℝ}
    (hBox : ∀ p ∈ pts, xMin ≤ p.1 ∧ p.1 ≤ xMax ∧ yMin ≤ p.2 ∧ p.2 ≤ yMax)
    {S : AxisStrip} (hS : S.IsValidEmpty pts.toFinset) (hwpos : 0 < S.width) :
    ∃ L : AxisLCorridor, L.IsValidEmpty pts.toFinset ∧ L.width = S.width := by
  let diam := max (xMax - xMin) (yMax - yMin)
  have hwLeDiam : S.hi - S.lo ≤ diam := by
    obtain ⟨A, hAVE, hAW⟩ := S.exists_finite_squareAnnulus hS
    obtain ⟨p, hp, r, hr, hdist⟩ := A.width_le_exists_dist hAVE
    rw [hAW, dist_prod_eq_max_abs] at hdist
    have hpb := hBox p (List.mem_toFinset.mp hp)
    have hrb := hBox r (List.mem_toFinset.mp hr)
    exact le_trans hdist (max_le_max (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩))
  cases hOri : S.orientation with
  | horizontal =>
    let L : AxisLCorridor := ⟨.topRight, (xMin - (diam + 1), S.lo), S.width, le_of_lt hwpos⟩
    refine ⟨L, ⟨fun p hp hOpen => ?_, ?_, ?_⟩, rfl⟩
    · have hpb := hBox p (List.mem_toFinset.mp hp)
      simp only [L, AxisLCorridor.mem_openOuter_iff, AxisLCorridor.mem_closedInner_iff,
        Quadrant.sx_topRight,
        Quadrant.sy_topRight,
        one_mul, AxisStrip.width_eq_sub] at hOpen ⊢
      have hge : S.hi ≤ p.2 := by
        by_contra hlt
        exact hS.1 p hp (by
          simp only [hOri, AxisStrip.coord_horizontal]
          exact ⟨by linarith, not_le.mp hlt⟩)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨q, hq, hqGe⟩ := hS.2.2.1
      have hqb := hBox q (List.mem_toFinset.mp hq)
      simp only [hOri, AxisStrip.coord_horizontal] at hqGe
      refine ⟨q, hq, ?_⟩
      simp only [L, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight,
        one_mul, AxisStrip.width_eq_sub]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨p, hp, hpLe⟩ := hS.2.1
      simp only [hOri, AxisStrip.coord_horizontal] at hpLe
      refine ⟨p, hp, fun ⟨_, h2⟩ => ?_⟩
      simp only [L, Quadrant.sy_topRight,
        one_mul] at h2
      linarith
  | vertical =>
    let L : AxisLCorridor := ⟨.topRight, (S.lo, yMin - (diam + 1)), S.width, le_of_lt hwpos⟩
    refine ⟨L, ⟨fun p hp hOpen => ?_, ?_, ?_⟩, rfl⟩
    · have hpb := hBox p (List.mem_toFinset.mp hp)
      simp only [L, AxisLCorridor.mem_openOuter_iff, AxisLCorridor.mem_closedInner_iff,
        Quadrant.sx_topRight,
        Quadrant.sy_topRight,
        one_mul, AxisStrip.width_eq_sub] at hOpen ⊢
      have hge : S.hi ≤ p.1 := by
        by_contra hlt
        exact hS.1 p hp (by
          simp only [hOri, AxisStrip.coord_vertical]
          exact ⟨by linarith, not_le.mp hlt⟩)
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨q, hq, hqGe⟩ := hS.2.2.1
      have hqb := hBox q (List.mem_toFinset.mp hq)
      simp only [hOri, AxisStrip.coord_vertical] at hqGe
      refine ⟨q, hq, ?_⟩
      simp only [L, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight,
        one_mul, AxisStrip.width_eq_sub]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨p, hp, hpLe⟩ := hS.2.1
      simp only [hOri, AxisStrip.coord_vertical] at hpLe
      refine ⟨p, hp, fun ⟨h1, _⟩ => ?_⟩
      simp only [L, Quadrant.sx_topRight,
        one_mul] at h1
      linarith

/-- Correctness and optimality of `computeWidestLCorridor` over ALL valid empty axis-parallel
L-shaped corridors for `pts.toFinset` whenever `2 ≤ pts.toFinset.card`. -/
theorem computeWidestLCorridor_correct (pts : List (ℝ × ℝ))
    (hCard : 2 ≤ pts.toFinset.card) :
    (computeWidestLCorridor pts).ret.IsValidEmpty pts.toFinset ∧
    ∀ L : AxisLCorridor, L.IsValidEmpty pts.toFinset →
      L.width ≤ (computeWidestLCorridor pts).ret.width := by
  cases pts with
  | nil => simp at hCard
  | cons p0 ps =>
    let P := (p0 :: ps).toFinset
    let D := (SegDrag2D.build (p0 :: ps)).ret
    have hD : D.WF (p0 :: ps) := SegDrag2D.build_wf (p0 :: ps)
    let live0 := D.wordSpace + 2 * (p0 :: ps).length + 4
    let live := live0 + 2 * (p0 :: ps).length + 4
    let bb := (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2).ret
    have hbb := boundingBoxLoop_spec ps p0.1 p0.1 p0.2 p0.2 le_rfl le_rfl
    have hBox : ∀ p ∈ p0 :: ps,
        bb.1 ≤ p.1 ∧ p.1 ≤ bb.2.1 ∧ bb.2.2.1 ≤ p.2 ∧ p.2 ≤ bb.2.2.2 := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hbb.1, hbb.2.1, hbb.2.2.1, hbb.2.2.2.1⟩
      · exact hbb.2.2.2.2 p hp'
    let diam := max (bb.2.1 - bb.1) (bb.2.2.2 - bb.2.2.1)
    let xLo := bb.1 - (diam + 1)
    let xHi := bb.2.1 + (diam + 1)
    let yLo := bb.2.2.1 - (diam + 1)
    let yHi := bb.2.2.2 + (diam + 1)
    let xs := (p0 :: ps).map Prod.fst
    let ys := (p0 :: ps).map Prod.snd
    let b1 := (bestLCorridorOverGrid D live xs ys none).ret
    let b2 := (bestLCorridorOverGrid D live [xLo, xHi] ys b1).ret
    let b3 := (bestLCorridorOverGrid D live xs [yLo, yHi] b2).ret
    have hRet : (computeWidestLCorridor (p0 :: ps)).ret =
        b3.getD ⟨.topRight, (0, 0), 0, le_rfl⟩ := by
      simp [computeWidestLCorridor, D, live0, live, bb, diam, xLo, xHi, yLo, yHi, xs, ys,
        b1, b2, b3]
    have hBndX : ∀ x ∈ xs, ∃ p ∈ p0 :: ps, p.1 = x := fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact ⟨p, hp, rfl⟩
    have hBndY : ∀ y ∈ ys, ∃ p ∈ p0 :: ps, p.2 = y := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact ⟨p, hp, rfl⟩
    have hs1 := bestLCorridorOverGrid_spec hD live xs ys none
      (fun x hx _ _ => Or.inl (hBndX x hx)) (fun _ h => by cases h)
    have hs2 := bestLCorridorOverGrid_spec hD live [xLo, xHi] ys b1
      (fun _ _ y hy => Or.inr (hBndY y hy)) hs1.1
    have hs3 := bestLCorridorOverGrid_spec hD live xs [yLo, yHi] b2
      (fun x hx _ _ => Or.inl (hBndX x hx)) hs2.1
    have hDominates : ∀ L : AxisLCorridor, L.IsValidEmpty P → 0 < L.width →
        ∃ L', b3 = some L' ∧ L.width ≤ L'.width := by
      intro L hL hwpos
      obtain ⟨x1, y1, hMem, hNe, hAll⟩ := exists_grid_corner_ge_lCorridor hBox hL hwpos
      obtain ⟨Lc, hLc, hLcW⟩ :=
        evalLCorridorQuad_ge hD live L.quadrant (x1, y1) L.width hwpos hNe hAll
      rcases hMem with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
      · obtain ⟨L1, h1, hw1⟩ := hs1.2.2 x1 hx1 y1 hy1 L.quadrant Lc hLc
        obtain ⟨L2, h2, hw2⟩ := hs2.2.1 L1 h1
        obtain ⟨L3, h3, hw3⟩ := hs3.2.1 L2 h2
        exact ⟨L3, h3, by linarith⟩
      · obtain ⟨L2, h2, hw2⟩ := hs2.2.2 x1 hx1 y1 hy1 L.quadrant Lc hLc
        obtain ⟨L3, h3, hw3⟩ := hs3.2.1 L2 h2
        exact ⟨L3, h3, by linarith⟩
      · obtain ⟨L3, h3, hw3⟩ := hs3.2.2 x1 hx1 y1 hy1 L.quadrant Lc hLc
        exact ⟨L3, h3, by linarith⟩
    obtain ⟨S0, hS0VE, hS0pos⟩ := exists_pos_width_strip hCard
    obtain ⟨L0, hL0VE, hL0W⟩ := axisStrip_to_lCorridor hBox hS0VE hS0pos
    obtain ⟨Lstar, hb3Eq, _⟩ := hDominates L0 hL0VE (hL0W.symm ▸ hS0pos)
    rw [hRet, hb3Eq]
    simp only [Option.getD_some]
    refine ⟨hs3.1 Lstar hb3Eq, fun L hL => ?_⟩
    by_cases hw : 0 < L.width
    · obtain ⟨L', hEq', hle'⟩ := hDominates L hL hw
      rw [hb3Eq, Option.some.injEq] at hEq'
      exact hEq' ▸ hle'
    · have hw0 : L.width ≤ 0 := not_lt.mp hw
      exact le_trans hw0 Lstar.width_nonneg

/-- Concrete `O(n² log n)` time bound for `computeWidestLCorridor`. -/
theorem computeWidestLCorridor_time (pts : List (ℝ × ℝ)) :
    (computeWidestLCorridor pts).time ≤
      206 * pts.length ^ 2 * Nat.clog 2 (pts.length + 1) + 325 * pts.length ^ 2 + 23 := by
  cases pts with
  | nil => simp [computeWidestLCorridor]
  | cons p0 ps =>
    set n := (p0 :: ps).length
    set k := Nat.clog 2 (n + 1)
    have hn1 : 1 ≤ n := by simp [n]
    let D := (SegDrag2D.build (p0 :: ps)).ret
    have hD : D.WF (p0 :: ps) := SegDrag2D.build_wf (p0 :: ps)
    have hBuild : (SegDrag2D.build (p0 :: ps)).time ≤ 6 * n * k + 15 * n + 17 :=
      SegDrag2D.build_time (p0 :: ps)
    have hBox : (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2).time ≤ n := by
      rw [boundingBoxLoop_time]; simp [n]
    let live := D.wordSpace + 2 * n + 4 + 2 * n + 4
    let bb := (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2).ret
    let diam := max (bb.2.1 - bb.1) (bb.2.2.2 - bb.2.2.1)
    let xs := (p0 :: ps).map Prod.fst
    let ys := (p0 :: ps).map Prod.snd
    let t1 := (bestLCorridorOverGrid D live xs ys none).time
    let b1 := (bestLCorridorOverGrid D live xs ys none).ret
    let t2 := (bestLCorridorOverGrid D live [bb.1 - (diam + 1), bb.2.1 + (diam + 1)] ys b1).time
    let b2 := (bestLCorridorOverGrid D live [bb.1 - (diam + 1), bb.2.1 + (diam + 1)] ys b1).ret
    let t3 := (bestLCorridorOverGrid D live xs
      [bb.2.2.1 - (diam + 1), bb.2.2.2 + (diam + 1)] b2).time
    have h1 : t1 ≤ n * (n * (40 * k + 61) + 1) := by
      simpa [t1, xs, ys, n, k] using bestLCorridorOverGrid_time hD live xs ys none
    have h2 : t2 ≤ 2 * (n * (40 * k + 61) + 1) := by
      simpa [t2, ys, n, k] using
        bestLCorridorOverGrid_time hD live [bb.1 - (diam + 1), bb.2.1 + (diam + 1)] ys b1
    have h3 : t3 ≤ n * (2 * (40 * k + 61) + 1) := by
      simpa [t3, xs, n, k] using
        bestLCorridorOverGrid_time hD live xs [bb.2.2.1 - (diam + 1), bb.2.2.2 + (diam + 1)] b2
    have hExpand : (computeWidestLCorridor (p0 :: ps)).time =
        (SegDrag2D.build (p0 :: ps)).time + (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2).time +
        (2 * n + 4) + t1 + t2 + t3 := by
      simp [computeWidestLCorridor, D, n, live, bb, diam, xs, ys, t1, b1, t2, b2, t3, Nat.add_assoc]
    set nk := n * k
    set n2 := n ^ 2
    set n2k := n2 * k
    have hnn : n ≤ n2 := by
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * n := Nat.mul_le_mul_left n hn1
        _ = n2 := (sq n).symm
    have hnk : nk ≤ n2k := Nat.mul_le_mul_right k hnn
    have h1' : t1 ≤ 40 * n2k + 61 * n2 + n := by
      have heq : n * (n * (40 * k + 61) + 1) = 40 * n2k + 61 * n2 + n := by
        simp only [n2k, n2]; ring
      omega
    have h2' : t2 ≤ 80 * nk + 122 * n + 2 := by
      have heq : 2 * (n * (40 * k + 61) + 1) = 80 * nk + 122 * n + 2 := by simp only [nk]; ring
      omega
    have h3' : t3 ≤ 80 * nk + 123 * n := by
      have heq : n * (2 * (40 * k + 61) + 1) = 80 * nk + 123 * n := by simp only [nk]; ring
      omega
    have hB' : (SegDrag2D.build (p0 :: ps)).time ≤ 6 * nk + 15 * n + 17 := by
      have : 6 * n * k = 6 * nk := by simp only [nk]; ring
      omega
    have hGoal : 206 * n ^ 2 * k + 325 * n ^ 2 + 23 = 206 * n2k + 325 * n2 + 23 := by
      simp only [n2k, n2]; ring
    rw [hExpand, hGoal]
    omega

/-- Concrete `O(n)` peak space bound for `computeWidestLCorridor`. -/
theorem computeWidestLCorridor_space (pts : List (ℝ × ℝ)) :
    (computeWidestLCorridor pts).space ≤ 56 * pts.length + 59 := by
  cases pts with
  | nil => simp [computeWidestLCorridor]
  | cons p0 ps =>
    let n := (p0 :: ps).length
    let D := (SegDrag2D.build (p0 :: ps)).ret
    have hBuildS := SegDrag2D.build_space (p0 :: ps)
    have hDw : D.wordSpace ≤ 52 * n + 50 := SegDrag2D.build_wordSpace (p0 :: ps)
    have hBoxS := boundingBoxLoop_space ps p0.1 p0.1 p0.2 p0.2
    let live0 := D.wordSpace + 2 * n + 4
    let live := live0 + 2 * n + 4
    let bb := (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2).ret
    let diam := max (bb.2.1 - bb.1) (bb.2.2.2 - bb.2.2.1)
    let xs := (p0 :: ps).map Prod.fst
    let ys := (p0 :: ps).map Prod.snd
    let b1 := (bestLCorridorOverGrid D live xs ys none).ret
    let b2 := (bestLCorridorOverGrid D live [bb.1 - (diam + 1), bb.2.1 + (diam + 1)] ys b1).ret
    have h1 := bestLCorridorOverGrid_space D live xs ys none
    have h2 := bestLCorridorOverGrid_space D live [bb.1 - (diam + 1), bb.2.1 + (diam + 1)] ys b1
    have h3 := bestLCorridorOverGrid_space D live xs
      [bb.2.2.1 - (diam + 1), bb.2.2.2 + (diam + 1)] b2
    have hExpand : (computeWidestLCorridor (p0 :: ps)).space =
        max (SegDrag2D.build (p0 :: ps)).space
          (max (live0 + (boundingBoxLoop ps p0.1 p0.1 p0.2 p0.2).space)
            (max live
              (max (bestLCorridorOverGrid D live xs ys none).space
                (max (bestLCorridorOverGrid D live
                    [bb.1 - (diam + 1), bb.2.1 + (diam + 1)] ys b1).space
                  (max (bestLCorridorOverGrid D live xs
                    [bb.2.2.1 - (diam + 1), bb.2.2.2 + (diam + 1)] b2).space 0))))) := by
      simp [computeWidestLCorridor, D, n, live0, live, bb, diam, xs, ys, b1, b2]
    rw [hExpand]
    omega

/-- **Theorem 1 (`thm:L-corridor`, `main.tex:394–414`)**: given `n` points in the plane (`≥ 2`
distinct points), `computeWidestLCorridor` computes a widest valid empty axis-parallel L-shaped
corridor in `O(n² log n)` time using `O(n)` space. -/
theorem thm_L_corridor :
    (∀ pts : List (ℝ × ℝ), 2 ≤ pts.toFinset.card →
      (computeWidestLCorridor pts).ret.IsValidEmpty pts.toFinset ∧
      ∀ L : AxisLCorridor, L.IsValidEmpty pts.toFinset →
        L.width ≤ (computeWidestLCorridor pts).ret.width) ∧
    (∃ f : ℕ → ℕ,
      (∀ pts : List (ℝ × ℝ), (computeWidestLCorridor pts).time ≤ f pts.length) ∧
      (fun n : ℕ => (f n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ => (n : ℝ) ^ 2 * Real.log (n : ℝ))) ∧
    (∃ g : ℕ → ℕ,
      (∀ pts : List (ℝ × ℝ), (computeWidestLCorridor pts).space ≤ g pts.length) ∧
      (fun n : ℕ => (g n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ))) := by
  refine ⟨computeWidestLCorridor_correct, ?_, ?_⟩
  · refine ⟨fun n => 206 * n ^ 2 * Nat.clog 2 (n + 1) + 325 * n ^ 2 + 23,
      computeWidestLCorridor_time, ?_⟩
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp isBigO_clog_log
    rw [Asymptotics.isBigO_iff]
    rw [Filter.eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    refine ⟨max (206 * C + 348 / Real.log 2) 1,
      Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2R
    have hlognPos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn
    have hnSqPos : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcl := hN n hnN
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (le_of_lt hlognPos)] at hcl
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hlognPos))]
    have h1 : (Nat.clog 2 (n + 1) : ℝ) ≤ C * Real.log (n : ℝ) := by
      have : (Nat.clog 2 (n + 1) : ℝ) ≤ ((Nat.clog 2 (n + 1) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      linarith
    have h2 : (325 * (n : ℝ) ^ 2 + 23) ≤
        (348 / Real.log 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      have hdiv : (348 : ℝ) ≤ 348 / Real.log 2 * Real.log (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        nlinarith
      nlinarith
    have hCge : 206 * C + 348 / Real.log 2 ≤ max (206 * C + 348 / Real.log 2) 1 := le_max_left _ _
    have hcast : ((206 * n ^ 2 * Nat.clog 2 (n + 1) + 325 * n ^ 2 + 23 : ℕ) : ℝ) =
        206 * (n : ℝ) ^ 2 * (Nat.clog 2 (n + 1) : ℝ) + (325 * (n : ℝ) ^ 2 + 23) := by
      push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (le_of_lt hlognPos)]
  · refine ⟨fun n => 56 * n + 59, computeWidestLCorridor_space, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨115, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    linarith

/-- Concrete 5-point general-position witness certifying joint non-vacuity and strictly positive
optimal width for `thm_L_corridor` on an intended-domain planar point set (all five `x`-coordinates
and all five `y`-coordinates pairwise distinct). -/
theorem lCorridor_nonvacuity_witness :
    let pts : List (ℝ × ℝ) := [(0, 0), (5, 1), (4, 6), (1, 5), (2, 3)]
    pts.toFinset.card = 5 ∧
    (pts.map Prod.fst).Nodup ∧
    (pts.map Prod.snd).Nodup ∧
    (computeWidestLCorridor pts).ret.IsValidEmpty pts.toFinset ∧
    (∀ L : AxisLCorridor, L.IsValidEmpty pts.toFinset →
      L.width ≤ (computeWidestLCorridor pts).ret.width) ∧
    0 < (computeWidestLCorridor pts).ret.width := by
  intro pts
  have hNodupX : (pts.map Prod.fst).Nodup := by
    simp only [pts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    norm_num
  have hNodupY : (pts.map Prod.snd).Nodup := by
    simp only [pts, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    norm_num
  have hCard : pts.toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hNodupX)]
    rfl
  have hCorr := computeWidestLCorridor_correct pts (by omega)
  let L0 : AxisLCorridor := ⟨Quadrant.topRight, (0, 0), 1, by norm_num⟩
  have hL0VE : L0.IsValidEmpty pts.toFinset := by
    refine ⟨fun p hp hO => ?_, ?_, ?_⟩
    · simp only [pts, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exfalso
        simp only [L0, AxisLCorridor.mem_openOuter_iff, Quadrant.sx_topRight,
          Quadrant.sy_topRight]
          at hO
        norm_num at hO
      · simp only [L0, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight]
        norm_num
      · simp only [L0, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight]
        norm_num
      · simp only [L0, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight]
        norm_num
      · simp only [L0, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight]
        norm_num
    · refine ⟨(5, 1), by simp [pts], ?_⟩
      simp only [L0, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight]
      norm_num
    · refine ⟨(0, 0), by simp [pts], ?_⟩
      simp only [L0, AxisLCorridor.mem_closedInner_iff, Quadrant.sx_topRight,
        Quadrant.sy_topRight]
      norm_num
  have hWpos : 0 < (computeWidestLCorridor pts).ret.width :=
    lt_of_lt_of_le (by norm_num [L0] : (0 : ℝ) < L0.width) (hCorr.2 L0 hL0VE)
  exact ⟨hCard, hNodupX, hNodupY, hCorr.1, hCorr.2, hWpos⟩

end Papers.arxiv_1811_06217
