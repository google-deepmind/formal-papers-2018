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
public import Papers.arxiv_1811_06217.WaveletTree

import Mathlib.Tactic.Linarith

/-!
# 2D Orthogonal Segment-Dragging Data Structure (`SegDragStruct` & `SegDrag2D`)

This module builds the `O(n)`-word-space, `O(n log n)`-build, `O(log n)`-query 2D orthogonal
segment-dragging structures `SegDragStruct` and `SegDrag2D` on top of `WaveletNode`
(realizing Chazelle's 1988 structure `𝒟` cited in `arXiv:1811.06217`).

## Main definitions

* `SegDragStruct`, `SegDragStruct.build`, `SegDragStruct.dragRight`, `SegDragStruct.dragLeft`,
  `SegDragStruct.quadrantExtremeX`.
* `SegDrag2D`, `SegDrag2D.build`, `SegDrag2D.quadrantExtremeY`.

## Main results

* `SegDragStruct.build_wf`, `SegDragStruct.build_time`, `SegDragStruct.build_space`,
  `SegDragStruct.build_wordSpace`.
* `SegDragStruct.dragRight_spec`, `SegDragStruct.dragRight_time`,
  `SegDragStruct.dragLeft_spec`, `SegDragStruct.dragLeft_time`,
  `SegDragStruct.quadrantExtremeX_spec`, `SegDrag2D.quadrantExtremeY_spec`.
-/

public section

namespace Papers.arxiv_1811_06217

/-! ### Horizontal Segment-Dragging Structure (`SegDragStruct`) -/

/-- Verified horizontal segment-dragging data structure (`𝒟`, Chazelle 1988), storing `x`-sorted
and `y`-sorted point arrays paired with a bit-packed wavelet tree in `O(n)` machine words. -/
structure SegDragStruct where
  /-- Points sorted in nondecreasing `x`-coordinate order. -/
  ptsByX : Array (ℝ × ℝ)
  /-- Points sorted in nondecreasing `y`-coordinate order. -/
  ptsByY : Array (ℝ × ℝ)
  /-- `x`-coordinates of `ptsByX` (for binary search). -/
  xs : Array ℝ
  /-- `y`-coordinates of `ptsByY` (for binary search). -/
  ys : Array ℝ
  /-- Wavelet tree of `x`-ranks ordered by `y`-rank. -/
  xTree : WaveletNode

namespace SegDragStruct

/-- Concrete word storage of a `SegDragStruct`. -/
def wordSpace (D : SegDragStruct) : ℕ :=
  2 * D.ptsByX.size + 2 * D.ptsByY.size + D.xs.size + D.ys.size + D.xTree.wordSpace + 5

/-- Well-formedness of `SegDragStruct` with respect to a point list `pts`. -/
structure WF (D : SegDragStruct) (pts : List (ℝ × ℝ)) : Prop where
  /-- Size matches `pts.length`. -/
  sizeX : D.ptsByX.size = pts.length
  /-- Size matches `pts.length`. -/
  sizeY : D.ptsByY.size = pts.length
  /-- `xs` matches `ptsByX.map Prod.fst`. -/
  xs_eq : D.xs = D.ptsByX.map Prod.fst
  /-- `ys` matches `ptsByY.map Prod.snd`. -/
  ys_eq : D.ys = D.ptsByY.map Prod.snd
  /-- `ptsByX` is a permutation of `pts`. -/
  permX : List.Perm D.ptsByX.toList pts
  /-- `ptsByY` is a permutation of `pts`. -/
  permY : List.Perm D.ptsByY.toList pts
  /-- `xs` is nondecreasing. -/
  sortedX : ∀ i j (hi : i < D.xs.size) (hj : j < D.xs.size), i ≤ j → D.xs[i] ≤ D.xs[j]
  /-- `ys` is nondecreasing. -/
  sortedY : ∀ i j (hi : i < D.ys.size) (hj : j < D.ys.size), i ≤ j → D.ys[i] ≤ D.ys[j]
  /-- Existence of rank sequence `xRanks` coupling `ptsByY` to `ptsByX` and backing `xTree`. -/
  xRanks_exists : ∃ (xRanks : List ℕ) (hlen : xRanks.length = pts.length),
    (∀ j (hj : j < pts.length),
      ∃ hi : xRanks[j]'(hlen.symm ▸ hj) < D.ptsByX.size,
        D.ptsByX[xRanks[j]'(hlen.symm ▸ hj)]'hi = D.ptsByY[j]'(sizeY.symm ▸ hj)) ∧
    List.Perm xRanks (List.range pts.length) ∧
    (0 < pts.length → D.xTree.WF 0 (pts.length - 1) xRanks)
  /-- Height bound on `xTree`. -/
  xTree_height : D.xTree.height ≤ Nat.clog 2 (pts.length + 1)

/-- Build `SegDragStruct` in `O(n log n)` time and `O(n)` word space. -/
noncomputable def build (pts : List (ℝ × ℝ)) : TimeSpaceM SegDragStruct := do
  let n := pts.length
  let w := max 1 (Nat.clog 2 (n + 2))
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let byXList ← sortByX pts
  let byXArr := byXList.toArray
  let xsArr := byXArr.map Prod.fst
  let taggedX : List ((ℝ ×ₗ ℝ) ×ₗ ℕ) :=
    (byXList.zipIdx).map (fun pi => toLex (toLex (pi.1.2, pi.1.1), pi.2))
  TimeSpaceM.step (n + 1) (5 * n + 4)
  let sortedYTagged ← TimeSpaceM.withSpace (4 * n + 4) (mergeSortTS taggedX)
  let byYList : List (ℝ × ℝ) := sortedYTagged.map (fun q => ((ofLex (ofLex q).1).2,
    (ofLex (ofLex q).1).1))
  let xRanks : List ℕ := sortedYTagged.map (fun q => (ofLex q).2)
  let byYArr := byYList.toArray
  let ysArr := byYArr.map Prod.snd
  let xTree ← TimeSpaceM.withSpace (6 * n + 4) (WaveletNode.buildNode w hw 0 (n - 1) xRanks)
  return ⟨byXArr, byYArr, xsArr, ysArr, xTree⟩

private theorem array_sorted_of_pairwise {α : Type*} [LinearOrder α] (l : List α)
    (hp : List.Pairwise (· ≤ ·) l) :
    ∀ i j (hi : i < l.toArray.size) (hj : j < l.toArray.size), i ≤ j →
      l.toArray[i] ≤ l.toArray[j] := by
  intro i j hi hj hij
  have hi' : i < l.length := by simpa using hi
  have hj' : j < l.length := by simpa using hj
  change l[i]'hi' ≤ l[j]'hj'
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi' hj' hlt

private theorem list_map_snd_zipIdx {α : Type*} (l : List α) :
    l.zipIdx.map Prod.snd = List.range l.length := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp

private theorem list_map_fst_zipIdx {α : Type*} (l : List α) :
    l.zipIdx.map Prod.fst = l := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp

private theorem list_mem_zipIdx {α : Type*} {l : List α} {p : α} {k : ℕ}
    (h : (p, k) ∈ l.zipIdx) : ∃ hk : k < l.length, l[k]'hk = p := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨i, hi, heq⟩ := h
  have hi' : i < l.length := by simpa using hi
  simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at heq
  exact ⟨heq.2 ▸ hi', heq.2 ▸ heq.1⟩

private theorem array_map_toArray_eq {α β : Type*} (f : α → β) (l : List α) :
    l.toArray.map f = (l.map f).toArray := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp

/-- Correctness of `SegDragStruct.build`. -/
theorem build_wf (pts : List (ℝ × ℝ)) : (build pts).ret.WF pts := by
  let n := pts.length
  let w := max 1 (Nat.clog 2 (n + 2))
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let byXList := (sortByX pts).ret
  have hbyX := sortByX_spec pts
  have hbyXLen : byXList.length = n := hbyX.2.length_eq
  let fX : (ℝ × ℝ) × ℕ → (ℝ ×ₗ ℝ) ×ₗ ℕ := fun pi => toLex (toLex (pi.1.2, pi.1.1), pi.2)
  let taggedX := byXList.zipIdx.map fX
  let sortedYTagged := (mergeSortTS taggedX).ret
  have hsortY := mergeSortTS_correct taggedX
  let gY : (ℝ ×ₗ ℝ) ×ₗ ℕ → ℝ × ℝ := fun q => ((ofLex (ofLex q).1).2, (ofLex (ofLex q).1).1)
  let byYList := sortedYTagged.map gY
  let xRanks := sortedYTagged.map (fun q => (ofLex q).2)
  have hret : (build pts).ret =
      ⟨byXList.toArray, byYList.toArray, byXList.toArray.map Prod.fst,
       byYList.toArray.map Prod.snd, (WaveletNode.buildNode w hw 0 (n - 1) xRanks).ret⟩ := by
    simp only [build, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
      TimeSpaceM.ret_withSpace]
    rfl
  have htagLen : taggedX.length = n := by simp [taggedX, hbyXLen]
  have hsortedYLen : sortedYTagged.length = n := by rw [hsortY.2.length_eq, htagLen]
  have hbyYLen : byYList.length = n := by simp [byYList, hsortedYLen]
  have hxRanksLen : xRanks.length = n := by simp [xRanks, hsortedYLen]
  have hxRanksPerm : List.Perm xRanks (List.range n) := by
    have h1 : List.Perm xRanks (taggedX.map (fun q => (ofLex q).2)) := hsortY.2.map _
    have h2 : taggedX.map (fun q => (ofLex q).2) = byXList.zipIdx.map Prod.snd := by
      simp [taggedX, fX, List.map_map, Function.comp_def]
    have h3 : byXList.zipIdx.map Prod.snd = List.range n := by
      rw [list_map_snd_zipIdx, hbyXLen]
    simpa [h2, h3] using h1
  have hbyYPerm : List.Perm byYList pts := by
    have h1 : List.Perm byYList (taggedX.map gY) := hsortY.2.map gY
    have h2 : taggedX.map gY = byXList := by
      simp only [taggedX, fX, gY, List.map_map, Function.comp_def, ofLex_toLex]
      exact list_map_fst_zipIdx _
    exact (h2 ▸ h1).trans hbyX.2
  have hbyXSize : byXList.toArray.size = n := by simp [hbyXLen]
  have hbyYSize : byYList.toArray.size = n := by simp [hbyYLen]
  have hxRanksBij : ∀ j (hj : j < n),
      ∃ hi : xRanks[j]'(hxRanksLen.symm ▸ hj) < byXList.toArray.size,
        byXList.toArray[xRanks[j]'(hxRanksLen.symm ▸ hj)]'hi =
          byYList.toArray[j]'(hbyYSize.symm ▸ hj) := by
    intro j hj
    have hjSorted : j < sortedYTagged.length := hsortedYLen ▸ hj
    have hmem : sortedYTagged[j]'hjSorted ∈ taggedX :=
      hsortY.2.subset (List.getElem_mem hjSorted)
    rw [List.mem_map] at hmem
    obtain ⟨⟨p, k⟩, hpkZip, hpkEq⟩ := hmem
    obtain ⟨hkLt, hbyXk⟩ := list_mem_zipIdx hpkZip
    have hxj : xRanks[j]'(hxRanksLen.symm ▸ hj) = k := by
      simp only [xRanks, List.getElem_map, ← hpkEq, fX, ofLex_toLex]
    have hyj : byYList[j]'(hbyYLen.symm ▸ hj) = p := by
      simp only [byYList, List.getElem_map, ← hpkEq, fX, gY, ofLex_toLex]
    refine ⟨by omega, ?_⟩
    change byXList[xRanks[j]'(hxRanksLen.symm ▸ hj)]'(by omega) = byYList[j]'(hbyYLen.symm ▸ hj)
    simp only [hxj, hyj, hbyXk]
  have hxsSorted : ∀ i j (hi : i < (byXList.toArray.map Prod.fst).size)
      (hj : j < (byXList.toArray.map Prod.fst).size), i ≤ j →
      (byXList.toArray.map Prod.fst)[i] ≤ (byXList.toArray.map Prod.fst)[j] := by
    have hp : List.Pairwise (· ≤ ·) (byXList.map Prod.fst) := by
      rw [List.pairwise_map]; exact hbyX.1
    have h := array_sorted_of_pairwise (byXList.map Prod.fst) hp
    intro i j hi hj hij
    have heq : byXList.toArray.map Prod.fst = (byXList.map Prod.fst).toArray :=
      array_map_toArray_eq Prod.fst byXList
    simp only [heq] at hi hj ⊢; exact h i j hi hj hij
  have hysSorted : ∀ i j (hi : i < (byYList.toArray.map Prod.snd).size)
      (hj : j < (byYList.toArray.map Prod.snd).size), i ≤ j →
      (byYList.toArray.map Prod.snd)[i] ≤ (byYList.toArray.map Prod.snd)[j] := by
    have hp : List.Pairwise (· ≤ ·) (byYList.map Prod.snd) := by
      simp only [byYList, List.map_map, Function.comp_def, gY]
      rw [List.pairwise_map]
      exact hsortY.1.imp (fun {a b} hab => by
        rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, _⟩
        · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
          · exact le_of_lt h1
          · exact le_of_eq h1
        · exact le_of_eq (congrArg (fun z => (ofLex z).1) heq))
    have h := array_sorted_of_pairwise (byYList.map Prod.snd) hp
    intro i j hi hj hij
    have heq : byYList.toArray.map Prod.snd = (byYList.map Prod.snd).toArray :=
      array_map_toArray_eq Prod.snd byYList
    simp only [heq] at hi hj ⊢; exact h i j hi hj hij
  rw [hret]
  exact
    { sizeX := hbyXSize
      sizeY := hbyYSize
      xs_eq := rfl
      ys_eq := rfl
      permX := by simpa using hbyX.2
      permY := by simpa using hbyYPerm
      sortedX := hxsSorted
      sortedY := hysSorted
      xRanks_exists := ⟨xRanks, hxRanksLen, hxRanksBij, hxRanksPerm, fun _ =>
        WaveletNode.buildNode_wf w hw 0 (n - 1) (Nat.zero_le _) xRanks (fun x hx => by
          have := List.mem_range.mp (hxRanksPerm.subset hx); omega)⟩
      xTree_height := le_trans (WaveletNode.buildNode_height w hw 0 (n - 1) xRanks)
        (Nat.clog_monotone 2 (by omega)) }

/-- Word space of the built `SegDragStruct` is `O(n)`: `≤ 26 * n + 25`. -/
theorem build_wordSpace (pts : List (ℝ × ℝ)) :
    (build pts).ret.wordSpace ≤ 26 * pts.length + 25 := by
  let n := pts.length
  let w := max 1 (Nat.clog 2 (n + 2))
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hwf := build_wf pts
  have hbyXLen : (sortByX pts).ret.length = n := (sortByX_spec pts).2.length_eq
  let taggedX : List ((ℝ ×ₗ ℝ) ×ₗ ℕ) :=
    ((sortByX pts).ret.zipIdx).map (fun pi => toLex (toLex (pi.1.2, pi.1.1), pi.2))
  have htagLen : taggedX.length = n := by simp [taggedX, hbyXLen]
  let xRanks := (mergeSortTS taggedX).ret.map (fun q => (ofLex q).2)
  have hxLen : xRanks.length = n := by
    simp [xRanks, (mergeSortTS_correct taggedX).2.length_eq, htagLen]
  have hclogLeW : Nat.clog 2 (n - 1 - 0 + 1) ≤ w :=
    le_trans (Nat.clog_monotone 2 (by omega)) (le_max_right _ _)
  have hspX := WaveletNode.buildNode_wordSpace w hw 0 (n - 1) xRanks
  have hdiv : xRanks.length * Nat.clog 2 (n - 1 - 0 + 1) / w ≤ xRanks.length := by
    calc xRanks.length * Nat.clog 2 (n - 1 - 0 + 1) / w
        ≤ xRanks.length * w / w := Nat.div_le_div_right (Nat.mul_le_mul_left _ hclogLeW)
      _ = xRanks.length := Nat.mul_div_cancel _ hw
  have hretX : (build pts).ret.xTree.wordSpace ≤ 20 * n + 20 := by
    have : (build pts).ret.xTree =
        (WaveletNode.buildNode w hw 0 (n - 1) xRanks).ret := by
      simp only [build, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
        TimeSpaceM.ret_withSpace]; rfl
    rw [this]; omega
  simp only [wordSpace, hwf.sizeX, hwf.sizeY, hwf.xs_eq, hwf.ys_eq, Array.size_map]; omega

/-- Build time of `SegDragStruct.build` is `O(n log n)`:
`≤ 3 * n * Nat.clog 2 (n + 1) + 7 * n + 8`. -/
theorem build_time (pts : List (ℝ × ℝ)) :
    (build pts).time ≤ 3 * pts.length * Nat.clog 2 (pts.length + 1) + 7 * pts.length + 8 := by
  let n := pts.length
  let w := max 1 (Nat.clog 2 (n + 2))
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 := sortByX_time pts
  change (sortByX pts).time ≤ n * Nat.clog 2 n + 3 * n + 3 at h1
  have hbyXLen : (sortByX pts).ret.length = n := (sortByX_spec pts).2.length_eq
  let taggedX : List ((ℝ ×ₗ ℝ) ×ₗ ℕ) :=
    ((sortByX pts).ret.zipIdx).map (fun pi => toLex (toLex (pi.1.2, pi.1.1), pi.2))
  have htagLen : taggedX.length = n := by simp [taggedX, hbyXLen]
  have h2 := mergeSortTS_time taggedX
  rw [htagLen] at h2
  let xRanks := (mergeSortTS taggedX).ret.map (fun q => (ofLex q).2)
  have hxLen : xRanks.length = n := by
    simp [xRanks, (mergeSortTS_correct taggedX).2.length_eq, htagLen]
  have h4 := WaveletNode.buildNode_time w hw 0 (n - 1) xRanks
  rw [hxLen] at h4
  have hm1 := Nat.mul_le_mul_left n (Nat.clog_monotone 2 (by omega : n ≤ n + 1))
  have hm2 := Nat.mul_le_mul_left n (Nat.clog_monotone 2 (by omega : n - 1 - 0 + 1 ≤ n + 1))
  have h3 : 3 * n * Nat.clog 2 (n + 1) =
      n * Nat.clog 2 (n + 1) + n * Nat.clog 2 (n + 1) + n * Nat.clog 2 (n + 1) := by ring
  simp only [build, TimeSpaceM.time_bind,
    TimeSpaceM.time_pure, TimeSpaceM.time_step, TimeSpaceM.ret_withSpace,
    TimeSpaceM.time_withSpace]
  change (sortByX pts).time + ((n + 1) + ((mergeSortTS taggedX).time +
    ((WaveletNode.buildNode w hw 0 (n - 1) xRanks).time + 0))) ≤
    3 * n * Nat.clog 2 (n + 1) + 7 * n + 8
  omega

/-- Peak working space of `SegDragStruct.build` is `O(n)`: `≤ 27 * n + 28`. -/
theorem build_space (pts : List (ℝ × ℝ)) :
    (build pts).space ≤ 27 * pts.length + 28 := by
  let n := pts.length
  let w := max 1 (Nat.clog 2 (n + 2))
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 := sortByX_space pts
  have hbyXLen : (sortByX pts).ret.length = n := (sortByX_spec pts).2.length_eq
  let taggedX : List ((ℝ ×ₗ ℝ) ×ₗ ℕ) :=
    ((sortByX pts).ret.zipIdx).map (fun pi => toLex (toLex (pi.1.2, pi.1.1), pi.2))
  have htagLen : taggedX.length = n := by simp [taggedX, hbyXLen]
  let xRanks := (mergeSortTS taggedX).ret.map (fun q => (ofLex q).2)
  have hxLen : xRanks.length = n := by
    simp [xRanks, (mergeSortTS_correct taggedX).2.length_eq, htagLen]
  have hspX := WaveletNode.buildNode_space w hw 0 (n - 1) xRanks
  have hwsX : (WaveletNode.buildNode w hw 0 (n - 1) xRanks).ret.wordSpace ≤ 20 * n + 20 := by
    have hws' := WaveletNode.buildNode_wordSpace w hw 0 (n - 1) xRanks
    have hclogLeW : Nat.clog 2 (n - 1 - 0 + 1) ≤ w :=
      le_trans (Nat.clog_monotone 2 (by omega)) (le_max_right _ _)
    have hdiv : xRanks.length * Nat.clog 2 (n - 1 - 0 + 1) / w ≤ xRanks.length := by
      calc xRanks.length * Nat.clog 2 (n - 1 - 0 + 1) / w
          ≤ xRanks.length * w / w := Nat.div_le_div_right (Nat.mul_le_mul_left _ hclogLeW)
        _ = xRanks.length := Nat.mul_div_cancel _ hw
    omega
  simp only [build, TimeSpaceM.space_bind,
    TimeSpaceM.space_pure, TimeSpaceM.space_step, TimeSpaceM.ret_withSpace,
    TimeSpaceM.space_withSpace]
  change max (sortByX pts).space
    (max (5 * n + 4) (max (4 * n + 4 + (mergeSortTS taggedX).space)
    (max (6 * n + 4 + (WaveletNode.buildNode w hw 0 (n - 1) xRanks).space) 0))) ≤ _
  rw [mergeSortTS_space, htagLen]; omega

/-! ### Verified `O(log n)` Horizontal Segment-Dragging Queries -/

/-- Horizontal rightward segment-dragging query: finds a point in `pts` with minimum `x`
subject to `x0 < p.1` (if `strictX`) or `x0 ≤ p.1`, and `y1 < p.2 < y2` (if `openY`) or
`y1 ≤ p.2 ≤ y2`. -/
noncomputable def dragRight (D : SegDragStruct) (x0 : ℝ) (strictX : Bool)
    (y1 y2 : ℝ) (openY : Bool) : TimeSpaceM (Option (ℝ × ℝ)) :=
  if D.ptsByX.size = 0 then
    do TimeSpaceM.step 1 1; return none
  else
    let qx := if strictX then upperBoundTS D.xs x0 else lowerBoundTS D.xs x0
    let qy1 := if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1
    let qy2 := if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2
    do
      let i0 ← qx
      let j1 ← qy1
      let j2 ← qy2
      let idxOpt ← D.xTree.rangeSucc i0 j1 j2
      TimeSpaceM.step 1 1
      return idxOpt.bind (fun i => D.ptsByX[i]?)

/-- Horizontal leftward segment-dragging query: finds a point in `pts` with maximum `x`
subject to `p.1 < x0` (if `strictX`) or `p.1 ≤ x0`, and `y1 < p.2 < y2` (if `openY`) or
`y1 ≤ p.2 ≤ y2`. -/
noncomputable def dragLeft (D : SegDragStruct) (x0 : ℝ) (strictX : Bool)
    (y1 y2 : ℝ) (openY : Bool) : TimeSpaceM (Option (ℝ × ℝ)) :=
  if D.ptsByX.size = 0 then
    do TimeSpaceM.step 1 1; return none
  else
    let qx := if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0
    let qy1 := if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1
    let qy2 := if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2
    do
      let i1 ← qx
      if i1 = 0 then
        TimeSpaceM.step 1 1; return none
      else
        let j1 ← qy1
        let j2 ← qy2
        let idxOpt ← D.xTree.rangePred (i1 - 1) j1 j2
        TimeSpaceM.step 1 1
        return idxOpt.bind (fun i => D.ptsByX[i]?)

/-- Rightward `x`-bound predicate. -/
@[expose] def satisfiesXRight (x0 : ℝ) (strictX : Bool) (x : ℝ) : Prop :=
  if strictX then x0 < x else x0 ≤ x

/-- Leftward `x`-bound predicate. -/
@[expose] def satisfiesXLeft (x0 : ℝ) (strictX : Bool) (x : ℝ) : Prop :=
  if strictX then x < x0 else x ≤ x0

/-- Vertical `y`-range predicate. -/
@[expose] def satisfiesYRange (y1 y2 : ℝ) (openY : Bool) (y : ℝ) : Prop :=
  if openY then y1 < y ∧ y < y2 else y1 ≤ y ∧ y ≤ y2

@[simp] theorem satisfiesXRight_true (x0 x : ℝ) :
    satisfiesXRight x0 true x ↔ x0 < x := Iff.rfl

@[simp] theorem satisfiesXRight_false (x0 x : ℝ) :
    satisfiesXRight x0 false x ↔ x0 ≤ x := Iff.rfl

@[simp] theorem satisfiesXLeft_true (x0 x : ℝ) :
    satisfiesXLeft x0 true x ↔ x < x0 := Iff.rfl

@[simp] theorem satisfiesXLeft_false (x0 x : ℝ) :
    satisfiesXLeft x0 false x ↔ x ≤ x0 := Iff.rfl

/-- Characterization of open vertical `y`-range predicate. -/
theorem satisfiesYRange_true_iff (y1 y2 y : ℝ) :
    satisfiesYRange y1 y2 true y ↔ y1 < y ∧ y < y2 := Iff.rfl

/-- Characterization of closed vertical `y`-range predicate. -/
theorem satisfiesYRange_false_iff (y1 y2 y : ℝ) :
    satisfiesYRange y1 y2 false y ↔ y1 ≤ y ∧ y ≤ y2 := Iff.rfl

private theorem yBounds_spec {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (y1 y2 : ℝ) (openY : Bool) :
    let j1 := (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).ret
    let j2 := (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).ret
    j1 ≤ pts.length ∧ j2 ≤ pts.length ∧
    ∀ j (hj : j < D.ptsByY.size),
      (j1 ≤ j ∧ j < j2) ↔ satisfiesYRange y1 y2 openY (D.ptsByY[j]'hj).2 := by
  have hysSize : D.ys.size = pts.length := by rw [hD.ys_eq, Array.size_map, hD.sizeY]
  cases openY
  · have h1 := lowerBoundTS_spec D.ys hD.sortedY y1
    have h2 := upperBoundTS_spec D.ys hD.sortedY y2
    refine ⟨hysSize ▸ h1.1, hysSize ▸ h2.1, fun j hj => ?_⟩
    have hjy : j < D.ys.size := by rw [hysSize, ← hD.sizeY]; exact hj
    have hyeq : D.ys[j]'hjy = (D.ptsByY[j]'hj).2 := by simp [hD.ys_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, satisfiesYRange]
    constructor
    · rintro ⟨hlo, hhi⟩; rw [← hyeq]; exact ⟨h1.2.2 j hjy hlo, h2.2.1 j hjy hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨by by_contra hlt; push Not at hlt; exact not_le_of_gt (hyeq ▸ h1.2.1 j hjy hlt) hlo,
        by by_contra hle; push Not at hle; exact not_lt_of_ge hhi (hyeq ▸ h2.2.2 j hjy hle)⟩
  · have h1 := upperBoundTS_spec D.ys hD.sortedY y1
    have h2 := lowerBoundTS_spec D.ys hD.sortedY y2
    refine ⟨hysSize ▸ h1.1, hysSize ▸ h2.1, fun j hj => ?_⟩
    have hjy : j < D.ys.size := by rw [hysSize, ← hD.sizeY]; exact hj
    have hyeq : D.ys[j]'hjy = (D.ptsByY[j]'hj).2 := by simp [hD.ys_eq]
    simp only [↓reduceIte, satisfiesYRange]
    constructor
    · rintro ⟨hlo, hhi⟩; rw [← hyeq]; exact ⟨h1.2.2 j hjy hlo, h2.2.1 j hjy hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨by by_contra hlt; push Not at hlt; exact not_lt_of_ge (hyeq ▸ h1.2.1 j hjy hlt) hlo,
        by by_contra hle; push Not at hle; exact not_le_of_gt hhi (hyeq ▸ h2.2.2 j hjy hle)⟩

/-- Correctness of `dragRight`. -/
theorem dragRight_spec {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (x0 : ℝ) (strictX : Bool) (y1 y2 : ℝ) (openY : Bool) :
    (∀ p, (D.dragRight x0 strictX y1 y2 openY).ret = some p →
      p ∈ pts ∧ satisfiesXRight x0 strictX p.1 ∧ satisfiesYRange y1 y2 openY p.2 ∧
      ∀ q ∈ pts, satisfiesXRight x0 strictX q.1 → satisfiesYRange y1 y2 openY q.2 → p.1 ≤ q.1) ∧
    ((D.dragRight x0 strictX y1 y2 openY).ret = none ↔
      ∀ q ∈ pts, satisfiesXRight x0 strictX q.1 → ¬satisfiesYRange y1 y2 openY q.2) := by
  by_cases h0 : D.ptsByX.size = 0
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by rw [← hD.sizeX, h0])
    subst hnil
    simp [dragRight, h0]
  · have hpos : 0 < pts.length := by rw [← hD.sizeX]; omega
    obtain ⟨xRanks, hxRanksLen, hxRanksBij, hxRanksPerm, hxTreeWf⟩ := hD.xRanks_exists
    let i0 := (if strictX then upperBoundTS D.xs x0 else lowerBoundTS D.xs x0).ret
    let j1 := (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).ret
    let j2 := (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).ret
    have hxsSize : D.xs.size = pts.length := by rw [hD.xs_eq, Array.size_map, hD.sizeX]
    have hi0Spec : i0 ≤ pts.length ∧
        (∀ i (hi : i < D.ptsByX.size), i0 ≤ i ↔ satisfiesXRight x0 strictX (D.ptsByX[i]'hi).1) := by
      cases strictX
      · have hs := lowerBoundTS_spec D.xs hD.sortedX x0
        refine ⟨hxsSize ▸ hs.1, fun i hi => ?_⟩
        have hix : i < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hi
        have hxeq : D.xs[i]'hix = (D.ptsByX[i]'hi).1 := by simp [hD.xs_eq]
        simp only [i0, Bool.false_eq_true, ↓reduceIte, satisfiesXRight]
        exact ⟨fun hle => hxeq ▸ hs.2.2 i hix hle, fun hle => by
          by_contra hlt; push Not at hlt; exact not_le_of_gt (hxeq ▸ hs.2.1 i hix hlt) hle⟩
      · have hs := upperBoundTS_spec D.xs hD.sortedX x0
        refine ⟨hxsSize ▸ hs.1, fun i hi => ?_⟩
        have hix : i < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hi
        have hxeq : D.xs[i]'hix = (D.ptsByX[i]'hi).1 := by simp [hD.xs_eq]
        simp only [i0, ↓reduceIte, satisfiesXRight]
        exact ⟨fun hle => hxeq ▸ hs.2.2 i hix hle, fun hlt => by
          by_contra hlt'; push Not at hlt'; exact not_lt_of_ge (hxeq ▸ hs.2.1 i hix hlt') hlt⟩
    have hjSpec := yBounds_spec hD y1 y2 openY
    have hret : (D.dragRight x0 strictX y1 y2 openY).ret =
        (D.xTree.rangeSucc i0 j1 j2).ret.bind (fun i => D.ptsByX[i]?) := by
      simp only [dragRight, h0, ↓reduceIte, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure]; rfl
    rw [hret]
    have hmemPts : ∀ q, q ∈ pts ↔ ∃ (j : ℕ) (hj : j < D.ptsByY.size), D.ptsByY[j]'hj = q :=
      fun q => by rw [← hD.permY.mem_iff, Array.mem_toList_iff, Array.mem_iff_getElem]
    by_cases hjle : j1 ≤ j2
    · have hspec := WaveletNode.rangeSucc_spec (hxTreeWf hpos) hjle
        (by rw [hxRanksLen]; exact hjSpec.2.1) (k := i0)
      constructor
      · intro p hp
        cases hopt : (D.xTree.rangeSucc i0 j1 j2).ret with
        | none => simp [hopt] at hp
        | some i =>
          simp only [hopt, Option.bind_some] at hp
          have ⟨hiMem, hi0Le, hiMin⟩ := hspec.1 i hopt
          rw [mem_slice_iff_exists_getElem _ j1 j2
            (by rw [hxRanksLen]; exact hjSpec.2.1)] at hiMem
          obtain ⟨j, hj1, hj2, hjLen, hxjEq⟩ := hiMem
          have hjLtN : j < pts.length := hxRanksLen ▸ hjLen
          obtain ⟨hiSize, hbij⟩ := hxRanksBij j hjLtN
          have hiSize' : i < D.ptsByX.size := hxjEq ▸ hiSize
          have hpEq : D.ptsByX[i]'hiSize' = p := by
            rw [Array.getElem?_eq_getElem hiSize', Option.some.injEq] at hp; exact hp
          have hpY : D.ptsByY[j]'(by rw [hD.sizeY]; exact hjLtN) = p := by
            rw [← hpEq, ← hbij]; congr 1
          refine ⟨(hmemPts p).mpr ⟨j, by rw [hD.sizeY]; exact hjLtN, hpY⟩,
            hpEq ▸ (hi0Spec.2 i hiSize').mp hi0Le,
            hpY ▸ (hjSpec.2.2 j (by rw [hD.sizeY]; exact hjLtN)).mp ⟨hj1, hj2⟩, ?_⟩
          intro q hq hqx hqy
          obtain ⟨jq, hjqSize, hqEq⟩ := (hmemPts q).mp hq
          have hjqN : jq < pts.length := hD.sizeY ▸ hjqSize
          have ⟨hjq1, hjq2⟩ := (hjSpec.2.2 jq hjqSize).mpr (hqEq.symm ▸ hqy)
          obtain ⟨hiqSize, hqBij⟩ := hxRanksBij jq hjqN
          let iq := xRanks[jq]'(hxRanksLen.symm ▸ hjqN)
          have hqXEq : D.ptsByX[iq]'hiqSize = q := hqBij.trans hqEq
          have hiLeIq : i ≤ iq :=
            hiMin iq ((mem_slice_iff_exists_getElem _ j1 j2
              (by rw [hxRanksLen]; exact hjSpec.2.1) iq).mpr
              ⟨jq, hjq1, hjq2, hxRanksLen.symm ▸ hjqN, rfl⟩)
              ((hi0Spec.2 iq hiqSize).mpr (hqXEq.symm ▸ hqx))
          have hiX : i < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hiSize'
          have hiqX : iq < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hiqSize
          have hle := hD.sortedX i iq hiX hiqX hiLeIq
          simpa [hD.xs_eq, hpEq, hqXEq] using hle
      · constructor
        · intro hnone q hq hqx hqy
          obtain ⟨jq, hjqSize, hqEq⟩ := (hmemPts q).mp hq
          have hjqN : jq < pts.length := hD.sizeY ▸ hjqSize
          have ⟨hjq1, hjq2⟩ := (hjSpec.2.2 jq hjqSize).mpr (hqEq.symm ▸ hqy)
          obtain ⟨hiqSize, hqBij⟩ := hxRanksBij jq hjqN
          let iq := xRanks[jq]'(hxRanksLen.symm ▸ hjqN)
          have hi0LeQ : i0 ≤ iq :=
            (hi0Spec.2 iq hiqSize).mpr ((hqBij.trans hqEq).symm ▸ hqx)
          cases hopt : (D.xTree.rangeSucc i0 j1 j2).ret with
          | some i =>
            have hiInRange := List.mem_range.mp (hxRanksPerm.subset
              (List.mem_of_mem_take (List.mem_of_mem_drop (hspec.1 i hopt).1)))
            simp [hopt, Array.getElem?_eq_getElem (by rw [hD.sizeX]; exact hiInRange)] at hnone
          | none =>
            have := hspec.2.mp hopt iq ((mem_slice_iff_exists_getElem _ j1 j2
              (by rw [hxRanksLen]; exact hjSpec.2.1) iq).mpr
              ⟨jq, hjq1, hjq2, hxRanksLen.symm ▸ hjqN, rfl⟩)
            omega
        · intro hall
          have hoptNone : (D.xTree.rangeSucc i0 j1 j2).ret = none := by
            rw [hspec.2]; intro r hr
            rw [mem_slice_iff_exists_getElem _ j1 j2
              (by rw [hxRanksLen]; exact hjSpec.2.1)] at hr
            obtain ⟨j, hj1, hj2, hjLen, hrEq⟩ := hr
            have hjN : j < pts.length := hxRanksLen ▸ hjLen
            obtain ⟨hrSize, hbij⟩ := hxRanksBij j hjN
            by_contra hge; push Not at hge
            have hrSize' : r < D.ptsByX.size := hrEq ▸ hrSize
            let q := D.ptsByY[j]'(by rw [hD.sizeY]; exact hjN)
            have hqEqX : D.ptsByX[r]'hrSize' = q := by
              simp only [q, ← hbij]; congr 1; exact hrEq.symm
            exact hall q ((hmemPts q).mpr ⟨j, by rw [hD.sizeY]; exact hjN, rfl⟩)
              (hqEqX ▸ (hi0Spec.2 r hrSize').mp hge)
              ((hjSpec.2.2 j (by rw [hD.sizeY]; exact hjN)).mp ⟨hj1, hj2⟩)
          simp [hoptNone]
    · have hnone : (D.xTree.rangeSucc i0 j1 j2).ret = none :=
        WaveletNode.rangeSucc_ret_of_ge D.xTree i0 (by omega)
      rw [hnone, Option.bind_none]
      refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
      intro q hq _ hqy
      obtain ⟨jq, hjq, hqEq⟩ := (hmemPts q).mp hq
      have := (hjSpec.2.2 jq hjq).mpr (hqEq.symm ▸ hqy); omega

/-- Time bound for `dragRight`: `≤ 5 * Nat.clog 2 (n + 1) + 7`. -/
theorem dragRight_time {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (x0 : ℝ) (strictX : Bool) (y1 y2 : ℝ) (openY : Bool) :
    (D.dragRight x0 strictX y1 y2 openY).time ≤ 5 * Nat.clog 2 (pts.length + 1) + 7 := by
  by_cases h0 : D.ptsByX.size = 0
  · simp [dragRight, h0]
  · have hpos : 0 < pts.length := by rw [← hD.sizeX]; omega
    obtain ⟨xRanks, hxRanksLen, _, _, hxTreeWf⟩ := hD.xRanks_exists
    have hxsSize : D.xs.size = pts.length := by rw [hD.xs_eq, Array.size_map, hD.sizeX]
    have hysSize : D.ys.size = pts.length := by rw [hD.ys_eq, Array.size_map, hD.sizeY]
    have ht1 : (if strictX then upperBoundTS D.xs x0 else lowerBoundTS D.xs x0).time ≤
        Nat.clog 2 (pts.length + 1) + 1 := by
      cases strictX
      · simpa [hxsSize] using lowerBoundTS_time D.xs x0
      · simpa [hxsSize] using upperBoundTS_time D.xs x0
    have ht2 : (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).time ≤
        Nat.clog 2 (pts.length + 1) + 1 := by
      cases openY
      · simpa [hysSize] using lowerBoundTS_time D.ys y1
      · simpa [hysSize] using upperBoundTS_time D.ys y1
    have ht3 : (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).time ≤
        Nat.clog 2 (pts.length + 1) + 1 := by
      cases openY
      · simpa [hysSize] using upperBoundTS_time D.ys y2
      · simpa [hysSize] using lowerBoundTS_time D.ys y2
    let i0 := (if strictX then upperBoundTS D.xs x0 else lowerBoundTS D.xs x0).ret
    let j1 := (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).ret
    let j2 := (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).ret
    have hj2Le : j2 ≤ xRanks.length := by
      rw [hxRanksLen]; exact (yBounds_spec hD y1 y2 openY).2.1
    have ht4 : (D.xTree.rangeSucc i0 j1 j2).time ≤ 2 * Nat.clog 2 (pts.length + 1) + 2 := by
      by_cases hjle : j1 ≤ j2
      · have := WaveletNode.rangeSucc_time (hxTreeWf hpos) hjle hj2Le (k := i0)
        have := hD.xTree_height; omega
      · rw [WaveletNode.rangeSucc_time_of_ge D.xTree i0 (by omega)]; omega
    simp only [dragRight, h0, ↓reduceIte, TimeSpaceM.time_bind,
      TimeSpaceM.time_pure, TimeSpaceM.time_step]
    change (if strictX then upperBoundTS D.xs x0 else lowerBoundTS D.xs x0).time +
      ((if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).time +
      ((if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).time +
      ((D.xTree.rangeSucc i0 j1 j2).time + (1 + 0)))) ≤ _
    omega

/-- Extra working space for `dragRight`: `≤ 1`. -/
theorem dragRight_space (D : SegDragStruct) (x0 : ℝ) (strictX : Bool)
    (y1 y2 : ℝ) (openY : Bool) : (D.dragRight x0 strictX y1 y2 openY).space ≤ 1 := by
  unfold dragRight
  by_cases h0 : D.ptsByX.size = 0
  · simp [h0]
  · cases strictX <;> cases openY <;>
      simp [h0, lowerBoundTS_space, upperBoundTS_space, WaveletNode.rangeSucc_space]

/-- Correctness of `dragLeft`. -/
theorem dragLeft_spec {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (x0 : ℝ) (strictX : Bool) (y1 y2 : ℝ) (openY : Bool) :
    (∀ p, (D.dragLeft x0 strictX y1 y2 openY).ret = some p →
      p ∈ pts ∧ satisfiesXLeft x0 strictX p.1 ∧ satisfiesYRange y1 y2 openY p.2 ∧
      ∀ q ∈ pts, satisfiesXLeft x0 strictX q.1 → satisfiesYRange y1 y2 openY q.2 → q.1 ≤ p.1) ∧
    ((D.dragLeft x0 strictX y1 y2 openY).ret = none ↔
      ∀ q ∈ pts, satisfiesXLeft x0 strictX q.1 → ¬satisfiesYRange y1 y2 openY q.2) := by
  by_cases h0 : D.ptsByX.size = 0
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by rw [← hD.sizeX, h0])
    subst hnil
    simp [dragLeft, h0]
  · have hpos : 0 < pts.length := by rw [← hD.sizeX]; omega
    obtain ⟨xRanks, hxRanksLen, hxRanksBij, hxRanksPerm, hxTreeWf⟩ := hD.xRanks_exists
    let i1 := (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).ret
    let j1 := (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).ret
    let j2 := (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).ret
    have hxsSize : D.xs.size = pts.length := by rw [hD.xs_eq, Array.size_map, hD.sizeX]
    have hi1Spec : i1 ≤ pts.length ∧
        (∀ i (hi : i < D.ptsByX.size), i < i1 ↔ satisfiesXLeft x0 strictX (D.ptsByX[i]'hi).1) := by
      cases strictX
      · have hs := upperBoundTS_spec D.xs hD.sortedX x0
        refine ⟨hxsSize ▸ hs.1, fun i hi => ?_⟩
        have hix : i < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hi
        have hxeq : D.xs[i]'hix = (D.ptsByX[i]'hi).1 := by simp [hD.xs_eq]
        simp only [i1, Bool.false_eq_true, ↓reduceIte, satisfiesXLeft]
        exact ⟨fun hlt => hxeq ▸ hs.2.1 i hix hlt, fun hle => by
          by_contra hge; push Not at hge; exact not_lt_of_ge hle (hxeq ▸ hs.2.2 i hix hge)⟩
      · have hs := lowerBoundTS_spec D.xs hD.sortedX x0
        refine ⟨hxsSize ▸ hs.1, fun i hi => ?_⟩
        have hix : i < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hi
        have hxeq : D.xs[i]'hix = (D.ptsByX[i]'hi).1 := by simp [hD.xs_eq]
        simp only [i1, ↓reduceIte, satisfiesXLeft]
        exact ⟨fun hlt => hxeq ▸ hs.2.1 i hix hlt, fun hlt => by
          by_contra hge; push Not at hge; exact not_le_of_gt hlt (hxeq ▸ hs.2.2 i hix hge)⟩
    have hmemPtsX : ∀ q, q ∈ pts ↔ ∃ (i : ℕ) (hi : i < D.ptsByX.size), D.ptsByX[i]'hi = q :=
      fun q => by rw [← hD.permX.mem_iff, Array.mem_toList_iff, Array.mem_iff_getElem]
    have hmemPtsY : ∀ q, q ∈ pts ↔ ∃ (j : ℕ) (hj : j < D.ptsByY.size), D.ptsByY[j]'hj = q :=
      fun q => by rw [← hD.permY.mem_iff, Array.mem_toList_iff, Array.mem_iff_getElem]
    by_cases hi1Zero : i1 = 0
    · have hret : (D.dragLeft x0 strictX y1 y2 openY).ret = none := by
        simp only [dragLeft, h0, ↓reduceIte, TimeSpaceM.ret_bind]
        have hi1Eq :
            (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).ret = i1 := rfl
        rw [hi1Eq, hi1Zero]; rfl
      rw [hret]
      refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
      intro q hq hqx _
      obtain ⟨iq, hiq, hqEq⟩ := (hmemPtsX q).mp hq
      have := (hi1Spec.2 iq hiq).mpr (hqEq.symm ▸ hqx); omega
    · have hjSpec := yBounds_spec hD y1 y2 openY
      have hret : (D.dragLeft x0 strictX y1 y2 openY).ret =
          (D.xTree.rangePred (i1 - 1) j1 j2).ret.bind (fun i => D.ptsByX[i]?) := by
        simp only [dragLeft, h0, ↓reduceIte, TimeSpaceM.ret_bind]
        have hi1Eq :
            (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).ret = i1 := rfl
        rw [hi1Eq]; simp only [hi1Zero, ↓reduceIte]; rfl
      rw [hret]
      by_cases hjle : j1 ≤ j2
      · have hspec := WaveletNode.rangePred_spec (hxTreeWf hpos) hjle
          (by rw [hxRanksLen]; exact hjSpec.2.1) (k := i1 - 1)
        constructor
        · intro p hp
          cases hopt : (D.xTree.rangePred (i1 - 1) j1 j2).ret with
          | none => simp [hopt] at hp
          | some i =>
            simp only [hopt, Option.bind_some] at hp
            have ⟨hiMem, hiLe, hiMax⟩ := hspec.1 i hopt
            rw [mem_slice_iff_exists_getElem _ j1 j2
              (by rw [hxRanksLen]; exact hjSpec.2.1)] at hiMem
            obtain ⟨j, hj1, hj2, hjLen, hxjEq⟩ := hiMem
            have hjLtN : j < pts.length := hxRanksLen ▸ hjLen
            obtain ⟨hiSize, hbij⟩ := hxRanksBij j hjLtN
            have hiSize' : i < D.ptsByX.size := hxjEq ▸ hiSize
            have hpEq : D.ptsByX[i]'hiSize' = p := by
              rw [Array.getElem?_eq_getElem hiSize', Option.some.injEq] at hp; exact hp
            have hpY : D.ptsByY[j]'(by rw [hD.sizeY]; exact hjLtN) = p := by
              rw [← hpEq, ← hbij]; congr 1
            refine ⟨(hmemPtsY p).mpr ⟨j, by rw [hD.sizeY]; exact hjLtN, hpY⟩,
              hpEq ▸ (hi1Spec.2 i hiSize').mp (by omega),
              hpY ▸ (hjSpec.2.2 j (by rw [hD.sizeY]; exact hjLtN)).mp ⟨hj1, hj2⟩, ?_⟩
            intro q hq hqx hqy
            obtain ⟨jq, hjqSize, hqEq⟩ := (hmemPtsY q).mp hq
            have hjqN : jq < pts.length := hD.sizeY ▸ hjqSize
            have ⟨hjq1, hjq2⟩ := (hjSpec.2.2 jq hjqSize).mpr (hqEq.symm ▸ hqy)
            obtain ⟨hiqSize, hqBij⟩ := hxRanksBij jq hjqN
            let iq := xRanks[jq]'(hxRanksLen.symm ▸ hjqN)
            have hqXEq : D.ptsByX[iq]'hiqSize = q := hqBij.trans hqEq
            have hiqLt := (hi1Spec.2 iq hiqSize).mpr (hqXEq.symm ▸ hqx)
            have hiqLeI : iq ≤ i :=
              hiMax iq ((mem_slice_iff_exists_getElem _ j1 j2
                (by rw [hxRanksLen]; exact hjSpec.2.1) iq).mpr
                ⟨jq, hjq1, hjq2, hxRanksLen.symm ▸ hjqN, rfl⟩) (by omega)
            have hiX : i < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hiSize'
            have hiqX : iq < D.xs.size := by rw [hxsSize, ← hD.sizeX]; exact hiqSize
            have hle := hD.sortedX iq i hiqX hiX hiqLeI
            simpa [hD.xs_eq, hpEq, hqXEq] using hle
        · constructor
          · intro hnone q hq hqx hqy
            obtain ⟨jq, hjqSize, hqEq⟩ := (hmemPtsY q).mp hq
            have hjqN : jq < pts.length := hD.sizeY ▸ hjqSize
            have ⟨hjq1, hjq2⟩ := (hjSpec.2.2 jq hjqSize).mpr (hqEq.symm ▸ hqy)
            obtain ⟨hiqSize, hqBij⟩ := hxRanksBij jq hjqN
            let iq := xRanks[jq]'(hxRanksLen.symm ▸ hjqN)
            have hiqLt := (hi1Spec.2 iq hiqSize).mpr ((hqBij.trans hqEq).symm ▸ hqx)
            cases hopt : (D.xTree.rangePred (i1 - 1) j1 j2).ret with
            | some i =>
              have hiInRange := List.mem_range.mp (hxRanksPerm.subset
                (List.mem_of_mem_take (List.mem_of_mem_drop (hspec.1 i hopt).1)))
              simp [hopt, Array.getElem?_eq_getElem (by rw [hD.sizeX]; exact hiInRange)] at hnone
            | none =>
              have := hspec.2.mp hopt iq ((mem_slice_iff_exists_getElem _ j1 j2
                (by rw [hxRanksLen]; exact hjSpec.2.1) iq).mpr
                ⟨jq, hjq1, hjq2, hxRanksLen.symm ▸ hjqN, rfl⟩)
              omega
          · intro hall
            have hoptNone : (D.xTree.rangePred (i1 - 1) j1 j2).ret = none := by
              rw [hspec.2]; intro r hr
              rw [mem_slice_iff_exists_getElem _ j1 j2
                (by rw [hxRanksLen]; exact hjSpec.2.1)] at hr
              obtain ⟨j, hj1, hj2, hjLen, hrEq⟩ := hr
              have hjN : j < pts.length := hxRanksLen ▸ hjLen
              obtain ⟨hrSize, hbij⟩ := hxRanksBij j hjN
              by_contra hle; push Not at hle
              have hrSize' : r < D.ptsByX.size := hrEq ▸ hrSize
              let q := D.ptsByY[j]'(by rw [hD.sizeY]; exact hjN)
              have hqEqX : D.ptsByX[r]'hrSize' = q := by
                simp only [q, ← hbij]; congr 1; exact hrEq.symm
              exact hall q ((hmemPtsY q).mpr ⟨j, by rw [hD.sizeY]; exact hjN, rfl⟩)
                (hqEqX ▸ (hi1Spec.2 r hrSize').mp (by omega))
                ((hjSpec.2.2 j (by rw [hD.sizeY]; exact hjN)).mp ⟨hj1, hj2⟩)
            simp [hoptNone]
      · have hnone : (D.xTree.rangePred (i1 - 1) j1 j2).ret = none :=
          WaveletNode.rangePred_ret_of_ge D.xTree (i1 - 1) (by omega)
        rw [hnone, Option.bind_none]
        refine ⟨fun _ h => by simp at h, iff_of_true rfl ?_⟩
        intro q hq _ hqy
        obtain ⟨jq, hjq, hqEq⟩ := (hmemPtsY q).mp hq
        have := (hjSpec.2.2 jq hjq).mpr (hqEq.symm ▸ hqy); omega

/-- Time bound for `dragLeft`: `≤ 5 * Nat.clog 2 (n + 1) + 7`. -/
theorem dragLeft_time {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (x0 : ℝ) (strictX : Bool) (y1 y2 : ℝ) (openY : Bool) :
    (D.dragLeft x0 strictX y1 y2 openY).time ≤ 5 * Nat.clog 2 (pts.length + 1) + 7 := by
  by_cases h0 : D.ptsByX.size = 0
  · simp [dragLeft, h0]
  · have hpos : 0 < pts.length := by rw [← hD.sizeX]; omega
    obtain ⟨xRanks, hxRanksLen, _, _, hxTreeWf⟩ := hD.xRanks_exists
    have hxsSize : D.xs.size = pts.length := by rw [hD.xs_eq, Array.size_map, hD.sizeX]
    have hysSize : D.ys.size = pts.length := by rw [hD.ys_eq, Array.size_map, hD.sizeY]
    have ht1 : (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).time ≤
        Nat.clog 2 (pts.length + 1) + 1 := by
      cases strictX
      · simpa [hxsSize] using upperBoundTS_time D.xs x0
      · simpa [hxsSize] using lowerBoundTS_time D.xs x0
    let i1 := (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).ret
    by_cases hi1Zero : i1 = 0
    · simp only [dragLeft, h0, ↓reduceIte, TimeSpaceM.time_bind]
      have hi1Eq :
          (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).ret = i1 := rfl
      rw [hi1Eq]
      simp only [hi1Zero, ↓reduceIte, TimeSpaceM.time_bind, TimeSpaceM.time_step,
        TimeSpaceM.time_pure]
      omega
    · have ht2 : (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).time ≤
          Nat.clog 2 (pts.length + 1) + 1 := by
        cases openY
        · simpa [hysSize] using lowerBoundTS_time D.ys y1
        · simpa [hysSize] using upperBoundTS_time D.ys y1
      have ht3 : (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).time ≤
          Nat.clog 2 (pts.length + 1) + 1 := by
        cases openY
        · simpa [hysSize] using upperBoundTS_time D.ys y2
        · simpa [hysSize] using lowerBoundTS_time D.ys y2
      let j1 := (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).ret
      let j2 := (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).ret
      have hj2Le : j2 ≤ xRanks.length := by
        rw [hxRanksLen]; exact (yBounds_spec hD y1 y2 openY).2.1
      have ht4 : (D.xTree.rangePred (i1 - 1) j1 j2).time ≤ 2 * Nat.clog 2 (pts.length + 1) + 2 := by
        by_cases hjle : j1 ≤ j2
        · have := WaveletNode.rangePred_time (hxTreeWf hpos) hjle hj2Le (k := i1 - 1)
          have := hD.xTree_height; omega
        · rw [WaveletNode.rangePred_time_of_ge D.xTree (i1 - 1) (by omega)]; omega
      simp only [dragLeft, h0, ↓reduceIte, TimeSpaceM.time_bind]
      have hi1Eq :
          (if strictX then lowerBoundTS D.xs x0 else upperBoundTS D.xs x0).ret = i1 := rfl
      have hj1Eq :
          (if openY then upperBoundTS D.ys y1 else lowerBoundTS D.ys y1).ret = j1 := rfl
      have hj2Eq :
          (if openY then lowerBoundTS D.ys y2 else upperBoundTS D.ys y2).ret = j2 := rfl
      rw [hi1Eq]; simp only [hi1Zero, ↓reduceIte, TimeSpaceM.time_bind, TimeSpaceM.time_pure,
        TimeSpaceM.time_step]; rw [hj1Eq, hj2Eq]; omega

/-- Extra working space for `dragLeft`: `≤ 1`. -/
theorem dragLeft_space (D : SegDragStruct) (x0 : ℝ) (strictX : Bool)
    (y1 y2 : ℝ) (openY : Bool) : (D.dragLeft x0 strictX y1 y2 openY).space ≤ 1 := by
  unfold dragLeft
  by_cases h0 : D.ptsByX.size = 0
  · simp [h0]
  · cases strictX <;> cases openY <;> (
      simp only [h0, Bool.false_eq_true, ↓reduceIte, TimeSpaceM.space_bind,
        lowerBoundTS_space, upperBoundTS_space]
      split_ifs <;> simp [WaveletNode.rangePred_space, lowerBoundTS_space, upperBoundTS_space])

/-- Open-quadrant membership predicate for corner `o` and quadrant `q`. -/
@[expose] def inOpenQuadrant (q : Quadrant) (o p : ℝ × ℝ) : Prop :=
  0 < q.sx * (p.1 - o.1) ∧ 0 < q.sy * (p.2 - o.2)

/-- Quadrant extreme-`x` query reduced directly to `dragRight` / `dragLeft`. -/
noncomputable def quadrantExtremeX (D : SegDragStruct) (q : Quadrant) (o : ℝ × ℝ) :
    TimeSpaceM (Option (ℝ × ℝ)) :=
  if h : 0 < D.ys.size then
    let yLo := D.ys[0] - 1
    let yHi := D.ys[D.ys.size - 1] + 1
    match q with
    | .topRight => D.dragRight o.1 true o.2 yHi true
    | .bottomRight => D.dragRight o.1 true yLo o.2 true
    | .topLeft => D.dragLeft o.1 true o.2 yHi true
    | .bottomLeft => D.dragLeft o.1 true yLo o.2 true
  else
    ⟨none, 1, 1⟩

private theorem mem_pts_ys_bounds {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (hpos : 0 < D.ys.size) {r : ℝ × ℝ} (hr : r ∈ pts) :
    D.ys[0] - 1 < r.2 ∧ r.2 < D.ys[D.ys.size - 1] + 1 := by
  have hmem : r ∈ D.ptsByY.toList := hD.permY.mem_iff.mpr hr
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hmem
  obtain ⟨j, hj, hreq⟩ := hmem
  have hjy : j < D.ys.size := by rw [hD.ys_eq, Array.size_map]; exact hj
  have hyeq : D.ys[j]'hjy = r.2 := by simp [hD.ys_eq, hreq]
  have h1 := hD.sortedY 0 j hpos hjy (Nat.zero_le j)
  have h2 := hD.sortedY j (D.ys.size - 1) hjy (by omega) (by omega)
  constructor <;> linarith

/-- Correctness of `quadrantExtremeX`. -/
theorem quadrantExtremeX_spec {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (q : Quadrant) (o : ℝ × ℝ) :
    (∀ p, (D.quadrantExtremeX q o).ret = some p →
      p ∈ pts ∧ inOpenQuadrant q o p ∧
      ∀ r ∈ pts, inOpenQuadrant q o r → q.sx * (p.1 - o.1) ≤ q.sx * (r.1 - o.1)) ∧
    ((D.quadrantExtremeX q o).ret = none ↔ ∀ r ∈ pts, ¬inOpenQuadrant q o r) := by
  unfold quadrantExtremeX
  by_cases hpos : 0 < D.ys.size
  · simp only [hpos, ↓reduceDIte]
    have hbd : ∀ r ∈ pts, D.ys[0] - 1 < r.2 ∧ r.2 < D.ys[D.ys.size - 1] + 1 :=
      fun r hr => mem_pts_ys_bounds hD hpos hr
    cases q with
    | topRight =>
      have hs := D.dragRight_spec hD o.1 true o.2 (D.ys[D.ys.size - 1] + 1) true
      refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨hpMem, hx, hy, hmin⟩ := hs.1 p hp
        simp only [satisfiesXRight, satisfiesYRange, ↓reduceIte] at hx hy
        refine ⟨hpMem, ⟨by simp; linarith, by simp; linarith⟩,
          fun r hr ⟨hrx, hry⟩ => ?_⟩
        simp only [Quadrant.sx_topRight,
          Quadrant.sy_topRight,
          one_mul] at hrx hry ⊢
        have := hmin r hr (by simp [satisfiesXRight]; linarith)
          (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨by linarith, (hbd r hr).2⟩)
        linarith
      · rw [hs.2]; constructor
        · intro hall r hr ⟨hrx, hry⟩
          simp only [Quadrant.sx_topRight,
            Quadrant.sy_topRight,
            one_mul] at hrx hry
          exact hall r hr (by simp [satisfiesXRight]; linarith)
            (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨by linarith, (hbd r hr).2⟩)
        · intro hall r hr hrx hry
          simp only [satisfiesXRight, satisfiesYRange, ↓reduceIte] at hrx hry
          exact hall r hr ⟨by simp; linarith, by simp; linarith⟩
    | bottomRight =>
      have hs := D.dragRight_spec hD o.1 true (D.ys[0] - 1) o.2 true
      refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨hpMem, hx, hy, hmin⟩ := hs.1 p hp
        simp only [satisfiesXRight, satisfiesYRange, ↓reduceIte] at hx hy
        refine ⟨hpMem, ⟨by simp; linarith, by simp; linarith⟩,
          fun r hr ⟨hrx, hry⟩ => ?_⟩
        simp only [
          Quadrant.sx_bottomRight,
          Quadrant.sy_bottomRight, one_mul, neg_mul] at hrx hry ⊢
        have := hmin r hr (by simp [satisfiesXRight]; linarith)
          (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨(hbd r hr).1, by linarith⟩)
        linarith
      · rw [hs.2]; constructor
        · intro hall r hr ⟨hrx, hry⟩
          simp only [
            Quadrant.sx_bottomRight,
            Quadrant.sy_bottomRight, one_mul, neg_mul] at hrx hry
          exact hall r hr (by simp [satisfiesXRight]; linarith)
            (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨(hbd r hr).1, by linarith⟩)
        · intro hall r hr hrx hry
          simp only [satisfiesXRight, satisfiesYRange, ↓reduceIte] at hrx hry
          exact hall r hr ⟨by simp; linarith, by simp; linarith⟩
    | topLeft =>
      have hs := D.dragLeft_spec hD o.1 true o.2 (D.ys[D.ys.size - 1] + 1) true
      refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨hpMem, hx, hy, hmax⟩ := hs.1 p hp
        simp only [satisfiesXLeft, satisfiesYRange, ↓reduceIte] at hx hy
        refine ⟨hpMem, ⟨by simp; linarith, by simp; linarith⟩,
          fun r hr ⟨hrx, hry⟩ => ?_⟩
        simp only [Quadrant.sx_topLeft,
          Quadrant.sy_topLeft,
          one_mul, neg_mul] at hrx hry ⊢
        have := hmax r hr (by simp [satisfiesXLeft]; linarith)
          (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨by linarith, (hbd r hr).2⟩)
        linarith
      · rw [hs.2]; constructor
        · intro hall r hr ⟨hrx, hry⟩
          simp only [Quadrant.sx_topLeft,
            Quadrant.sy_topLeft,
            one_mul, neg_mul] at hrx hry
          exact hall r hr (by simp [satisfiesXLeft]; linarith)
            (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨by linarith, (hbd r hr).2⟩)
        · intro hall r hr hrx hry
          simp only [satisfiesXLeft, satisfiesYRange, ↓reduceIte] at hrx hry
          exact hall r hr ⟨by simp; linarith, by simp; linarith⟩
    | bottomLeft =>
      have hs := D.dragLeft_spec hD o.1 true (D.ys[0] - 1) o.2 true
      refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨hpMem, hx, hy, hmax⟩ := hs.1 p hp
        simp only [satisfiesXLeft, satisfiesYRange, ↓reduceIte] at hx hy
        refine ⟨hpMem, ⟨by simp; linarith, by simp; linarith⟩,
          fun r hr ⟨hrx, hry⟩ => ?_⟩
        simp only [Quadrant.sx_bottomLeft,
          Quadrant.sy_bottomLeft, neg_mul] at hrx hry ⊢
        have := hmax r hr (by simp [satisfiesXLeft]; linarith)
          (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨(hbd r hr).1, by linarith⟩)
        linarith
      · rw [hs.2]; constructor
        · intro hall r hr ⟨hrx, hry⟩
          simp only [Quadrant.sx_bottomLeft,
            Quadrant.sy_bottomLeft, neg_mul] at hrx hry
          exact hall r hr (by simp [satisfiesXLeft]; linarith)
            (by simp only [satisfiesYRange, ↓reduceIte]; exact ⟨(hbd r hr).1, by linarith⟩)
        · intro hall r hr hrx hry
          simp only [satisfiesXLeft, satisfiesYRange, ↓reduceIte] at hrx hry
          exact hall r hr ⟨by simp; linarith, by simp; linarith⟩
  · have hnil : pts = [] := List.eq_nil_of_length_eq_zero (by
      have := hD.ys_eq; have := hD.sizeY; simp_all)
    subst hnil; simp [hpos]

/-- Time bound for `quadrantExtremeX`: `≤ 5 * Nat.clog 2 (n + 1) + 7`. -/
theorem quadrantExtremeX_time {D : SegDragStruct} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (q : Quadrant) (o : ℝ × ℝ) :
    (D.quadrantExtremeX q o).time ≤ 5 * Nat.clog 2 (pts.length + 1) + 7 := by
  unfold quadrantExtremeX
  by_cases hpos : 0 < D.ys.size
  · simp only [hpos, ↓reduceDIte]
    cases q <;> first | exact D.dragRight_time hD _ _ _ _ _ | exact D.dragLeft_time hD _ _ _ _ _
  · simp only [hpos, ↓reduceDIte]; omega

/-- Extra space bound for `quadrantExtremeX`: `≤ 1`. -/
theorem quadrantExtremeX_space (D : SegDragStruct) (q : Quadrant) (o : ℝ × ℝ) :
    (D.quadrantExtremeX q o).space ≤ 1 := by
  unfold quadrantExtremeX
  by_cases hpos : 0 < D.ys.size
  · simp only [hpos, ↓reduceDIte]
    cases q <;> first | exact D.dragRight_space _ _ _ _ _ | exact D.dragLeft_space _ _ _ _ _
  · simp [hpos]

end SegDragStruct

/-! ### Paired 2D Segment-Dragging Structure (`SegDrag2D`) -/

/-- Swap `x` and `y` axes on a `Quadrant`. -/
def Quadrant.swap : Quadrant → Quadrant
  | .topRight => .topRight
  | .topLeft => .bottomRight
  | .bottomLeft => .bottomLeft
  | .bottomRight => .topLeft

@[simp]
theorem Quadrant.sx_swap (q : Quadrant) : q.swap.sx = q.sy := by cases q <;> rfl

@[simp]
theorem Quadrant.sy_swap (q : Quadrant) : q.swap.sy = q.sx := by cases q <;> rfl

/-- Paired horizontal and vertical 2D segment-dragging structure (`SegDragStruct` on `pts` and
on `pts.map Prod.swap`), supporting both horizontal and vertical dragging in `O(log n)` time
and `O(n)` word space. -/
structure SegDrag2D where
  /-- Horizontal segment-dragging structure on `pts`. -/
  horiz : SegDragStruct
  /-- Horizontal segment-dragging structure on `pts.map Prod.swap` (for vertical queries). -/
  vert : SegDragStruct

namespace SegDrag2D

/-- Total word space of `SegDrag2D`. -/
def wordSpace (D : SegDrag2D) : ℕ := D.horiz.wordSpace + D.vert.wordSpace

/-- Well-formedness of `SegDrag2D`. -/
@[expose] def WF (D : SegDrag2D) (pts : List (ℝ × ℝ)) : Prop :=
  D.horiz.WF pts ∧ D.vert.WF (pts.map Prod.swap)

/-- Build `SegDrag2D` in `O(n log n)` time and `O(n)` word space. -/
noncomputable def build (pts : List (ℝ × ℝ)) : TimeSpaceM SegDrag2D := do
  let h ← SegDragStruct.build pts
  let swapped := pts.map Prod.swap
  TimeSpaceM.step (pts.length + 1) (h.wordSpace + 2 * pts.length + 1)
  let v ← TimeSpaceM.withSpace (h.wordSpace + 2 * pts.length + 1) (SegDragStruct.build swapped)
  return ⟨h, v⟩

/-- `SegDrag2D.build` is well-formed. -/
theorem build_wf (pts : List (ℝ × ℝ)) : (build pts).ret.WF pts := by
  simp only [build, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
    TimeSpaceM.ret_withSpace, WF]
  exact ⟨SegDragStruct.build_wf pts, SegDragStruct.build_wf (pts.map Prod.swap)⟩

/-- `SegDrag2D.build` word space is `O(n)`: `≤ 52 * n + 50`. -/
theorem build_wordSpace (pts : List (ℝ × ℝ)) :
    (build pts).ret.wordSpace ≤ 52 * pts.length + 50 := by
  have h1 := SegDragStruct.build_wordSpace pts
  have h2 := SegDragStruct.build_wordSpace (pts.map Prod.swap)
  simp only [List.length_map] at h2
  simp only [build, TimeSpaceM.ret_bind, TimeSpaceM.ret_pure,
    TimeSpaceM.ret_withSpace, wordSpace]
  omega

/-- `SegDrag2D.build` time is `O(n log n)`: `≤ 6 * n * Nat.clog 2 (n + 1) + 15 * n + 17`. -/
theorem build_time (pts : List (ℝ × ℝ)) :
    (build pts).time ≤ 6 * pts.length * Nat.clog 2 (pts.length + 1) + 15 * pts.length + 17 := by
  have h1 := SegDragStruct.build_time pts
  have h2 := SegDragStruct.build_time (pts.map Prod.swap)
  simp only [List.length_map] at h2
  have h6 : 6 * pts.length * Nat.clog 2 (pts.length + 1) =
      3 * pts.length * Nat.clog 2 (pts.length + 1) +
      3 * pts.length * Nat.clog 2 (pts.length + 1) := by ring
  simp only [build, TimeSpaceM.time_bind,
    TimeSpaceM.time_pure, TimeSpaceM.time_step, TimeSpaceM.ret_withSpace,
    TimeSpaceM.time_withSpace]
  omega

/-- `SegDrag2D.build` peak space is `O(n)`: `≤ 55 * n + 54`. -/
theorem build_space (pts : List (ℝ × ℝ)) :
    (build pts).space ≤ 55 * pts.length + 54 := by
  have h1 := SegDragStruct.build_space pts
  have h2 := SegDragStruct.build_space (pts.map Prod.swap)
  have hw1 := SegDragStruct.build_wordSpace pts
  simp only [List.length_map] at h2
  simp only [build, TimeSpaceM.space_bind,
    TimeSpaceM.space_pure, TimeSpaceM.space_step, TimeSpaceM.ret_withSpace,
    TimeSpaceM.space_withSpace]
  omega

/-- Quadrant extreme-`y` query via coordinate swap on `D.vert`. -/
noncomputable def quadrantExtremeY (D : SegDrag2D) (q : Quadrant) (o : ℝ × ℝ) :
    TimeSpaceM (Option (ℝ × ℝ)) :=
  (Option.map Prod.swap) <$> D.vert.quadrantExtremeX q.swap o.swap

/-- Correctness of `SegDrag2D.quadrantExtremeY`. -/
theorem quadrantExtremeY_spec {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (q : Quadrant) (o : ℝ × ℝ) :
    (∀ p, (D.quadrantExtremeY q o).ret = some p →
      p ∈ pts ∧ SegDragStruct.inOpenQuadrant q o p ∧
      ∀ r ∈ pts, SegDragStruct.inOpenQuadrant q o r → q.sy * (p.2 - o.2) ≤ q.sy * (r.2 - o.2)) ∧
    ((D.quadrantExtremeY q o).ret = none ↔
      ∀ r ∈ pts, ¬SegDragStruct.inOpenQuadrant q o r) := by
  have hs := D.vert.quadrantExtremeX_spec hD.2 q.swap o.swap
  have hswapIn : ∀ r : ℝ × ℝ,
      SegDragStruct.inOpenQuadrant q.swap o.swap r.swap ↔ SegDragStruct.inOpenQuadrant q o r :=
    fun r => by simp [SegDragStruct.inOpenQuadrant, Prod.swap, and_comm]
  simp only [quadrantExtremeY, TimeSpaceM.ret_map]
  constructor
  · intro p hp
    cases hopt : (D.vert.quadrantExtremeX q.swap o.swap).ret with
    | none => simp [hopt] at hp
    | some p' =>
      simp only [hopt, Option.map_some, Option.some.injEq] at hp
      obtain ⟨hpMem, hpIn, hpMin⟩ := hs.1 p' hopt
      rw [List.mem_map] at hpMem
      obtain ⟨p0, hp0, hp0Eq⟩ := hpMem
      have hpEq : p = p0 := by rw [← hp, ← hp0Eq]; simp [Prod.swap]
      subst hpEq
      refine ⟨hp0, (hswapIn p).mp (hp0Eq ▸ hpIn), fun r hr hrIn => ?_⟩
      have h := hpMin r.swap (List.mem_map_of_mem hr) ((hswapIn r).mpr hrIn)
      simpa [← hp0Eq, Prod.swap] using h
  · constructor
    · intro hnone r hr hrIn
      have hoptNone : (D.vert.quadrantExtremeX q.swap o.swap).ret = none := by
        cases hopt : (D.vert.quadrantExtremeX q.swap o.swap).ret <;> simp_all
      exact hs.2.mp hoptNone r.swap (List.mem_map_of_mem hr) ((hswapIn r).mpr hrIn)
    · intro hall
      have hoptNone : (D.vert.quadrantExtremeX q.swap o.swap).ret = none := by
        rw [hs.2]
        intro r' hr'
        rw [List.mem_map] at hr'
        obtain ⟨r, hr, rfl⟩ := hr'
        exact fun h => hall r hr ((hswapIn r).mp h)
      simp [hoptNone]

/-- Time bound for `SegDrag2D.quadrantExtremeY`: `≤ 5 * Nat.clog 2 (n + 1) + 7`. -/
theorem quadrantExtremeY_time {D : SegDrag2D} {pts : List (ℝ × ℝ)} (hD : D.WF pts)
    (q : Quadrant) (o : ℝ × ℝ) :
    (D.quadrantExtremeY q o).time ≤ 5 * Nat.clog 2 (pts.length + 1) + 7 := by
  simpa [quadrantExtremeY, List.length_map] using D.vert.quadrantExtremeX_time hD.2 q.swap o.swap

/-- Space bound for `SegDrag2D.quadrantExtremeY`: `≤ 1`. -/
theorem quadrantExtremeY_space (D : SegDrag2D) (q : Quadrant) (o : ℝ × ℝ) :
    (D.quadrantExtremeY q o).space ≤ 1 :=
  D.vert.quadrantExtremeX_space q.swap o.swap

end SegDrag2D

end Papers.arxiv_1811_06217
