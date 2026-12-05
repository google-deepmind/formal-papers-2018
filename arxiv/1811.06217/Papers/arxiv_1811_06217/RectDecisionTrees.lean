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

public import Papers.arxiv_1811_06217.RectDecision
public import Papers.arxiv_1811_06217.RangeGapTree

import Mathlib.Tactic.Linarith

/-!
# Tree-Backed `O(log n)` Rectangular Annulus Decision (Lemma 3)

This module instantiates the abstract decision oracle of `RectDecision.lean` with the verified
`SegDragStruct` (`𝒟`) and `RangeGapTree` (`𝒳_{ij}`), proving Lemma 3 (`lem:decision_with_trees`,
`main.tex:982–987`) in `O(log n)` time and `O(1)` extra working space.

## Main definitions

- `Papers.arxiv_1811_06217.mkTreeDecisionOracle`: Oracle built from `SegDragStruct` and
  `RangeGapTree`.
- `Papers.arxiv_1811_06217.decideRectAnnulusWithTrees`: Concrete `O(log n)` decision routine.

## Main results

- `Papers.arxiv_1811_06217.mkTreeDecisionOracle_wf`: Oracle well-formedness.
- `Papers.arxiv_1811_06217.lem_decision_with_trees`: Lemma 3 (`lem:decision_with_trees`,
  `main.tex:982–987`).
-/

namespace Papers.arxiv_1811_06217

public section

/-- Instantiate `RectDecisionOracle` from a horizontal segment-dragging structure `D` (`𝒟`) and an
augmented 1D range-gap tree `T` (`𝒳_{ij}`). -/
noncomputable def mkTreeDecisionOracle (D : SegDragStruct) (T : RangeGapTree) :
    RectDecisionOracle where
  dragLeft := D.dragLeft
  dragRight := D.dragRight
  leftmostValidLeft := T.leftmostValidLeft
  rightmostValidRight := T.rightmostValidRight
  xFloor := if h : 0 < D.xs.size then D.xs[0] - 1 else 0
  yFloor := if h : 0 < D.ys.size then D.ys[0] - 1 else 0
  timeBound := 7 * Nat.clog 2 (max D.ptsByX.size T.xs.size + 1) + 9
  spaceBound := 1

private theorem segDrag_xFloor_lt {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    {p : ℝ × ℝ} (hp : p ∈ pts) :
    (if h : 0 < D.xs.size then D.xs[0] - 1 else 0) < p.1 := by
  have hmem : p ∈ D.ptsByX.toList := hD.permX.mem_iff.mpr hp
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hmem
  obtain ⟨i, hi, hpEq⟩ := hmem
  have hix : i < D.xs.size := by rw [hD.xs_eq, Array.size_map]; exact hi
  have hpos : 0 < D.xs.size := by omega
  simp only [hpos, ↓reduceDIte]
  have hle := hD.sortedX 0 i hpos hix (Nat.zero_le i)
  have hxeq : D.xs[i]'hix = p.1 := by simp [hD.xs_eq, hpEq]
  linarith

private theorem segDrag_yFloor_lt {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    {p : ℝ × ℝ} (hp : p ∈ pts) :
    (if h : 0 < D.ys.size then D.ys[0] - 1 else 0) < p.2 := by
  have hmem : p ∈ D.ptsByY.toList := hD.permY.mem_iff.mpr hp
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hpEq⟩ := hmem
  have hjy : j < D.ys.size := by rw [hD.ys_eq, Array.size_map]; exact hj
  have hpos : 0 < D.ys.size := by omega
  simp only [hpos, ↓reduceDIte]
  have hle := hD.sortedY 0 j hpos hjy (Nat.zero_le j)
  have hyeq : D.ys[j]'hjy = p.2 := by simp [hD.ys_eq, hpEq]
  linarith

/-- Well-formedness of `mkTreeDecisionOracle D T` whenever `D.WF pts` and `T.WF S`. -/
theorem mkTreeDecisionOracle_wf {D : SegDragStruct} {T : RangeGapTree} {pts : List (ℝ × ℝ)}
    {S : Set ℝ} (hD : D.WF pts) (hT : T.WF S) :
    (mkTreeDecisionOracle D T).WF pts.toFinset S := by
  have hClogD : Nat.clog 2 (pts.length + 1) ≤
      Nat.clog 2 (max D.ptsByX.size T.xs.size + 1) :=
    Nat.clog_monotone 2 (by rw [hD.sizeX]; exact Nat.add_le_add_right (le_max_left _ _) 1)
  have hClogT : Nat.clog 2 (T.xs.size + 1) ≤
      Nat.clog 2 (max D.ptsByX.size T.xs.size + 1) :=
    Nat.clog_monotone 2 (Nat.add_le_add_right (le_max_right _ _) 1)
  refine
    { xFloor_lt := fun p hp => segDrag_xFloor_lt hD (List.mem_toFinset.mp hp)
      yFloor_lt := fun p hp => segDrag_yFloor_lt hD (List.mem_toFinset.mp hp)
      dragLeft_spec := fun x0 s y1 y2 o => by
        have hs := D.dragLeft_spec hD x0 s y1 y2 o
        refine ⟨fun p hp => ?_, ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hs.1 p hp
          exact ⟨List.mem_toFinset.mpr h1, h2, h3,
            fun q hq => h4 q (List.mem_toFinset.mp hq)⟩
        · dsimp only [mkTreeDecisionOracle]
          rw [hs.2]; exact ⟨fun h q hq => h q (List.mem_toFinset.mp hq),
            fun h q hq => h q (List.mem_toFinset.mpr hq)⟩
      dragRight_spec := fun x0 s y1 y2 o => by
        have hs := D.dragRight_spec hD x0 s y1 y2 o
        refine ⟨fun p hp => ?_, ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hs.1 p hp
          exact ⟨List.mem_toFinset.mpr h1, h2, h3,
            fun q hq => h4 q (List.mem_toFinset.mp hq)⟩
        · dsimp only [mkTreeDecisionOracle]
          rw [hs.2]; exact ⟨fun h q hq => h q (List.mem_toFinset.mp hq),
            fun h q hq => h q (List.mem_toFinset.mpr hq)⟩
      leftmost_bot := fun xMax w => T.leftmostValidLeft_bot xMax w
      leftmost_finite := fun hw hax => T.leftmostValidLeft_spec_finite hT hw hax
      rightmost_top := fun xMin w => T.rightmostValidRight_top xMin w
      rightmost_finite := fun hw hxb => T.rightmostValidRight_spec_finite hT hw hxb
      dragLeft_time := fun x0 s y1 y2 o => by
        have ht := D.dragLeft_time hD x0 s y1 y2 o
        dsimp only [mkTreeDecisionOracle]; omega
      dragRight_time := fun x0 s y1 y2 o => by
        have ht := D.dragRight_time hD x0 s y1 y2 o
        dsimp only [mkTreeDecisionOracle]; omega
      leftmost_time := fun xL xMax w => by
        have ht := T.leftmostValidLeft_time hT xL xMax w
        dsimp only [mkTreeDecisionOracle]; omega
      rightmost_time := fun xMin xR w => by
        have ht := T.rightmostValidRight_time hT xMin xR w
        dsimp only [mkTreeDecisionOracle]; omega
      dragLeft_space := fun x0 s y1 y2 o => D.dragLeft_space x0 s y1 y2 o
      dragRight_space := fun x0 s y1 y2 o => D.dragRight_space x0 s y1 y2 o
      leftmost_space := fun xL xMax w => T.leftmostValidLeft_space hT xL xMax w
      rightmost_space := fun xMin xR w => T.rightmostValidRight_space hT xMin xR w }

/-- Decision algorithm instantiated with `SegDragStruct` (`𝒟`) and `RangeGapTree` (`𝒳_{ij}`). -/
noncomputable def decideRectAnnulusWithTrees (D : SegDragStruct) (T : RangeGapTree)
    (pi : ℝ × ℝ) (jOpt : Option (ℝ × ℝ)) (w : ℝ) : TimeSpaceM (Option ExtRectAnnulus) :=
  decideRectAnnulus (mkTreeDecisionOracle D T) pi jOpt w

/-- Lemma 3 (`lem:decision_with_trees`, `main.tex:982–987`): given `𝒟` (`D.WF pts`) and `𝒳_{ij}`
(`T.WF (stripXSet pts.toFinset pi jOpt)` with `T.xs.size ≤ pts.length`), the decision algorithm
correctly computes `D_{ij}(w)` and returns an explicit uniform witness `ExtRectAnnulus` of width
`w` whenever `D_{ij}(w)` holds, in `O(log n)` time (`≤ 98 * Nat.clog 2 (n + 1) + 151`) and `O(1)`
extra working space (`≤ 4`). -/
theorem lem_decision_with_trees {D : SegDragStruct} {T : RangeGapTree} {pts : List (ℝ × ℝ)}
    {pi : ℝ × ℝ} (hpi : pi ∈ pts.toFinset) {jOpt : Option (ℝ × ℝ)}
    (hD : D.WF pts) (hT : T.WF (stripXSet pts.toFinset pi jOpt))
    (hTsize : T.xs.size ≤ pts.length) {w : ℝ} (hw : 0 < w) :
    (∀ A : ExtRectAnnulus, (decideRectAnnulusWithTrees D T pi jOpt w).ret = some A →
      A.IsValidEmpty pts.toFinset ∧ A.IsUniform ∧ A.width = w ∧ OuterTopBottom A.outer pi jOpt) ∧
    ((decideRectAnnulusWithTrees D T pi jOpt w).ret.isSome ↔
      RectDecisionPred pts.toFinset pi jOpt w) ∧
    (decideRectAnnulusWithTrees D T pi jOpt w).time ≤ 98 * Nat.clog 2 (pts.length + 1) + 151 ∧
    (decideRectAnnulusWithTrees D T pi jOpt w).space ≤ 4 := by
  have hO := mkTreeDecisionOracle_wf hD hT
  have hAlg := lem_correct_alg1 hpi hO hw
  have hMaxEq : max D.ptsByX.size T.xs.size = pts.length := by
    rw [hD.sizeX]; exact max_eq_left hTsize
  refine ⟨hAlg.1, hAlg.2.1, ?_, ?_⟩
  · have htb : (mkTreeDecisionOracle D T).timeBound =
        7 * Nat.clog 2 (pts.length + 1) + 9 := by
      dsimp only [mkTreeDecisionOracle]; rw [hMaxEq]
    have ht := hAlg.2.2.1
    rw [htb] at ht
    exact le_trans ht (by omega)
  · have hsb : (mkTreeDecisionOracle D T).spaceBound = 1 := rfl
    have hs := hAlg.2.2.2
    rw [hsb] at hs
    exact le_trans hs (by omega)

end

end Papers.arxiv_1811_06217
