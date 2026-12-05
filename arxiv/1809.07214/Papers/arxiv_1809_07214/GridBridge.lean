module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hanan Grid Bridge for Rectilinear Planar Subdivisions

Connects the continuous topological definition of bounded rectilinear faces in `ℝ × ℝ`
(`boundedOpenFaces`, `boundedFaces`, `rectFaces` from `Defs.lean`) to the discrete Hanan grid
induced by the distinct `x`- and `y`-coordinates of the input segments.

## Main definitions

* `xCoords`, `yCoords`, `xCount`, `yCount`, `GridCell`: sorted distinct coordinate arrays and
  elementary Hanan grid cells.
* `xInt`, `yInt`, `xAt`, `yAt`, `openCell`, `closedCell`, `cellCenter`: grid coordinates and cells.
* `vWall`, `hWall`, `gridStep`, `gridGraph`: wall occupancy predicates and the dual Hanan grid
  graph on `Option (GridCell segs)` (with `none` representing the unbounded exterior).
* `gridAnchor`, `compRegion`: local-constancy anchor map and open regions corresponding to
  connected components of `gridGraph segs`.

## Main results

* `rect_mem_rectFaces`: topological recognition criterion for explicit rectangular faces.
* `closure_injOn_boundedOpenFaces`: distinct bounded open faces have distinct closures.
* `boundedOpenFaces_eq_image_compRegion`: exact bijection between `boundedOpenFaces segs` and
  non-exterior connected components of `gridGraph segs`.
* `closure_compRegion_eq_biUnion_closedCell`: exact closed-cell union formula for every bounded
  rectilinear face.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Set

/-! ### 1. Basic Topological Lemmas for Segment Arrangements and Faces -/

private theorem isClosed_segment_real (a b : Point) : IsClosed (Cslib.Orthogonal.segment a b) := by
  have hcomp : IsCompact (Cslib.Orthogonal.segment a b) := by
    rw [Cslib.Orthogonal.segment, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact hcomp.isClosed

/-- The union of finitely many segments in `segs` is closed in `ℝ × ℝ`. -/
theorem isClosed_arrangement (segs : SubdivisionInput) : IsClosed (arrangement segs) := by
  have : arrangement segs = ⋃ s ∈ (segs.toFinset : Set SegmentInput),
      Cslib.Orthogonal.segment s.1 s.2 := by
    ext p; simp [mem_arrangement_iff]
  rw [this]
  exact segs.toFinset.finite_toSet.isClosed_biUnion fun s _ => isClosed_segment_real s.1 s.2

/-- The complement of `arrangement segs` is open in `ℝ × ℝ`. -/
theorem isOpen_compl_arrangement (segs : SubdivisionInput) : IsOpen (arrangement segs)ᶜ :=
  (isClosed_arrangement segs).isOpen_compl

/-- Every bounded open face is open and nonempty. -/
theorem isOpen_and_nonempty_of_mem_boundedOpenFaces {segs : SubdivisionInput}
    {U : Set (ℝ × ℝ)} (hU : U ∈ boundedOpenFaces segs) : IsOpen U ∧ U.Nonempty := by
  rcases hU with ⟨x, hx, rfl, -⟩
  exact ⟨(isOpen_compl_arrangement segs).connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩⟩

/-- Every bounded closed face is closed and nonempty. -/
theorem isClosed_and_nonempty_of_mem_boundedFaces {segs : SubdivisionInput}
    {f : Set (ℝ × ℝ)} (hf : f ∈ boundedFaces segs) : IsClosed f ∧ f.Nonempty := by
  rcases hf with ⟨U, hU, rfl⟩
  exact ⟨isClosed_closure, (isOpen_and_nonempty_of_mem_boundedOpenFaces hU).2.closure⟩

/-- Distinct bounded open faces are disjoint. -/
theorem disjoint_of_mem_boundedOpenFaces {segs : SubdivisionInput}
    {U₁ U₂ : Set (ℝ × ℝ)} (hU₁ : U₁ ∈ boundedOpenFaces segs) (hU₂ : U₂ ∈ boundedOpenFaces segs)
    (hne : U₁ ≠ U₂) : Disjoint U₁ U₂ := by
  rcases hU₁ with ⟨x₁, hx₁, rfl, -⟩
  rcases hU₂ with ⟨x₂, hx₂, rfl, -⟩
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)

/-- Taking closures is injective on `boundedOpenFaces segs`. -/
theorem closure_injOn_boundedOpenFaces (segs : SubdivisionInput) :
    Set.InjOn closure (boundedOpenFaces segs) := by
  intro U₁ hU₁ U₂ hU₂ hcl
  by_contra hne
  have hdisj := disjoint_of_mem_boundedOpenFaces hU₁ hU₂ hne
  obtain ⟨hopen₁, ⟨x, hx₁⟩⟩ := isOpen_and_nonempty_of_mem_boundedOpenFaces hU₁
  have hx₂ : x ∈ closure U₂ := hcl ▸ subset_closure hx₁
  obtain ⟨y, hy₁, hy₂⟩ := mem_closure_iff.mp hx₂ U₁ hopen₁ hx₁
  exact Set.disjoint_left.mp hdisj hy₁ hy₂

/-- General topological recognition criterion: an open, nonempty, connected, bounded set `U`
disjoint from `arrangement segs` whose frontier lies in `arrangement segs` is a bounded open face.
-/
theorem mem_boundedOpenFaces_of_frontier {segs : SubdivisionInput} {U : Set (ℝ × ℝ)}
    (hopen : IsOpen U) (hne : U.Nonempty) (hconn : IsConnected U) (hbdd : Bornology.IsBounded U)
    (hdisj : Disjoint U (arrangement segs)) (hfront : frontier U ⊆ arrangement segs) :
    U ∈ boundedOpenFaces segs := by
  obtain ⟨x, hx⟩ := hne
  have hsub : U ⊆ (arrangement segs)ᶜ := hdisj.subset_compl_right
  refine ⟨x, hsub hx, ?_, hbdd⟩
  have hle : U ⊆ connectedComponentIn (arrangement segs)ᶜ x :=
    hconn.isPreconnected.subset_connectedComponentIn hx hsub
  refine Set.Subset.antisymm hle ?_
  have hcomp_conn : IsPreconnected (connectedComponentIn (arrangement segs)ᶜ x) :=
    isPreconnected_connectedComponentIn
  have hcomp_sub : connectedComponentIn (arrangement segs)ᶜ x ⊆ (arrangement segs)ᶜ :=
    connectedComponentIn_subset _ _
  have hdisj_fr : Disjoint (connectedComponentIn (arrangement segs)ᶜ x) (frontier U) :=
    Set.disjoint_left.mpr fun z hz hzf => hcomp_sub hz (hfront hzf)
  have hsub' : connectedComponentIn (arrangement segs)ᶜ x ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases hzc : z ∈ closure U
    · left
      by_contra hzU
      exact Set.disjoint_left.mp hdisj_fr hz ⟨hzc, by rwa [hopen.interior_eq]⟩
    · exact Or.inr hzc
  rcases hcomp_conn.subset_or_subset hopen isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun z hzU hzc => hzc (subset_closure hzU)) hsub' with h | h
  · exact h
  · exact (h (mem_connectedComponentIn (hsub hx)) (subset_closure hx)).elim

/-- Recognition criterion for an explicit rectangular face `[x₁, x₂] × [y₁, y₂]`: if its open
interior is disjoint from `arrangement segs` and its four boundary sides lie in `arrangement segs`,
then `[x₁, x₂] × [y₁, y₂] ∈ rectFaces segs`. -/
theorem rect_mem_rectFaces {segs : SubdivisionInput} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hdisj : Disjoint (Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂) (arrangement segs))
    (hfront : frontier (Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂) ⊆ arrangement segs) :
    Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂ ∈ rectFaces segs := by
  have hmem : Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂ ∈ boundedOpenFaces segs :=
    mem_boundedOpenFaces_of_frontier (isOpen_Ioo.prod isOpen_Ioo)
      ((Set.nonempty_Ioo.mpr hx).prod (Set.nonempty_Ioo.mpr hy))
      ((isConnected_Ioo hx).prod (isConnected_Ioo hy))
      ((Metric.isBounded_Ioo x₁ x₂).prod (Metric.isBounded_Ioo y₁ y₂)) hdisj hfront
  exact ⟨⟨_, hmem, by rw [closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne]⟩,
    ⟨x₁, x₂, y₁, y₂, hx, hy, rfl⟩⟩

/-- Convenient characterization of the frontier of an open rectangle `Ioo x₁ x₂ ×ˢ Ioo y₁ y₂`. -/
theorem frontier_Ioo_prod_Ioo {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    frontier (Set.Ioo x₁ x₂ ×ˢ Set.Ioo y₁ y₂) =
      ({x₁, x₂} ×ˢ Set.Icc y₁ y₂) ∪ (Set.Icc x₁ x₂ ×ˢ {y₁, y₂}) := by
  rw [frontier_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne, frontier_Ioo hx, frontier_Ioo hy,
    Set.union_comm]

/-! ### 2. Sorted Coordinate Arrays and Elementary Hanan Grid Cells -/

/-- Sorted, strictly increasing list of all `x`-coordinates of segment endpoints in `segs`. -/
@[expose] def xCoords (segs : SubdivisionInput) : List ℤ :=
  (segs.flatMap fun s => [s.1.1, s.2.1]).toFinset.sort (· ≤ ·)

/-- Sorted, strictly increasing list of all `y`-coordinates of segment endpoints in `segs`. -/
@[expose] def yCoords (segs : SubdivisionInput) : List ℤ :=
  (segs.flatMap fun s => [s.1.2, s.2.2]).toFinset.sort (· ≤ ·)

/-- Strictly increasing property of `xCoords segs`. -/
theorem xCoords_pairwise_lt (segs : SubdivisionInput) : (xCoords segs).Pairwise (· < ·) := by
  have hle : (xCoords segs).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (xCoords segs).Nodup := Finset.sort_nodup _ _
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Strictly increasing property of `yCoords segs`. -/
theorem yCoords_pairwise_lt (segs : SubdivisionInput) : (yCoords segs).Pairwise (· < ·) := by
  have hle : (yCoords segs).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (yCoords segs).Nodup := Finset.sort_nodup _ _
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

/-- Membership characterization for `xCoords segs`. -/
theorem mem_xCoords_iff (segs : SubdivisionInput) (x : ℤ) :
    x ∈ xCoords segs ↔ ∃ s ∈ segs, x = s.1.1 ∨ x = s.2.1 := by
  simp [xCoords]

/-- Membership characterization for `yCoords segs`. -/
theorem mem_yCoords_iff (segs : SubdivisionInput) (y : ℤ) :
    y ∈ yCoords segs ↔ ∃ s ∈ segs, y = s.1.2 ∨ y = s.2.2 := by
  simp [yCoords]

/-- Number of elementary Hanan grid columns (`(xCoords segs).length - 1`). -/
abbrev xCount (segs : SubdivisionInput) : ℕ := (xCoords segs).length - 1
/-- Number of elementary Hanan grid rows (`(yCoords segs).length - 1`). -/
abbrev yCount (segs : SubdivisionInput) : ℕ := (yCoords segs).length - 1
theorem xCount_eq (segs : SubdivisionInput) : xCount segs = (xCoords segs).length - 1 := rfl
theorem yCount_eq (segs : SubdivisionInput) : yCount segs = (yCoords segs).length - 1 := rfl
theorem xCoords_len_eq {segs : SubdivisionInput} (hx : 0 < xCount segs) :
    (xCoords segs).length = xCount segs + 1 := by dsimp [xCount] at hx ⊢; omega
theorem yCoords_len_eq {segs : SubdivisionInput} (hy : 0 < yCount segs) :
    (yCoords segs).length = yCount segs + 1 := by dsimp [yCount] at hy ⊢; omega
theorem fin_x_succ_lt {segs : SubdivisionInput} (i : Fin (xCount segs)) :
    i.1 + 1 < (xCoords segs).length := by have hi := i.isLt; dsimp [xCount] at hi; omega
theorem fin_y_succ_lt {segs : SubdivisionInput} (j : Fin (yCount segs)) :
    j.1 + 1 < (yCoords segs).length := by have hj := j.isLt; dsimp [yCount] at hj; omega
/-- Integer `x`-coordinate at grid index `i` (with default `0`). -/
abbrev xInt (segs : SubdivisionInput) (i : ℕ) : ℤ := (xCoords segs).getD i 0
/-- Integer `y`-coordinate at grid index `j` (with default `0`). -/
abbrev yInt (segs : SubdivisionInput) (j : ℕ) : ℤ := (yCoords segs).getD j 0
/-- Real `x`-coordinate at grid index `i`. -/
abbrev xAt (segs : SubdivisionInput) (i : ℕ) : ℝ := (xInt segs i : ℝ)
/-- Real `y`-coordinate at grid index `j`. -/
abbrev yAt (segs : SubdivisionInput) (j : ℕ) : ℝ := (yInt segs j : ℝ)
theorem xInt_eq (segs : SubdivisionInput) (i : ℕ) : xInt segs i = (xCoords segs).getD i 0 := rfl
theorem yInt_eq (segs : SubdivisionInput) (j : ℕ) : yInt segs j = (yCoords segs).getD j 0 := rfl
theorem xAt_eq (segs : SubdivisionInput) (i : ℕ) : xAt segs i = (xInt segs i : ℝ) := rfl
theorem yAt_eq (segs : SubdivisionInput) (j : ℕ) : yAt segs j = (yInt segs j : ℝ) := rfl
theorem xInt_mem_xCoords {segs : SubdivisionInput} {k : ℕ} (hk : k < (xCoords segs).length) :
    xInt segs k ∈ xCoords segs := by
  rw [xInt, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
theorem yInt_mem_yCoords {segs : SubdivisionInput} {k : ℕ} (hk : k < (yCoords segs).length) :
    yInt segs k ∈ yCoords segs := by
  rw [yInt, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

/-- Strict monotonicity of `getD` along a strictly increasing integer list. -/
theorem getD_lt_getD_of_pairwise {l : List ℤ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hij : i < j) (hj : j < l.length) : l.getD i 0 < l.getD j 0 := by
  have hi : i < l.length := lt_trans hij hj
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hl i j hi hj hij

/-- Weak monotonicity of `getD` along a strictly increasing integer list. -/
theorem getD_le_getD_of_pairwise {l : List ℤ} (hl : l.Pairwise (· < ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) : l.getD i 0 ≤ l.getD j 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (getD_lt_getD_of_pairwise hl hlt hj).le

/-- No element of a strictly increasing list lies strictly between consecutive entries. -/
theorem mem_pairwise_not_between {l : List ℤ} (hl : l.Pairwise (· < ·))
    {i : ℕ} (hi : i + 1 < l.length) {z : ℤ} (hz : z ∈ l) :
    z ≤ l.getD i 0 ∨ l.getD (i + 1) 0 ≤ z := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  have hlt : k ≤ i ∨ i + 1 ≤ k := by omega
  rcases hlt with hki | hik
  · left
    rw [← List.getD_eq_getElem _ _ hk]
    exact getD_le_getD_of_pairwise hl hki (by omega)
  · right
    rw [← List.getD_eq_getElem _ _ hk]
    exact getD_le_getD_of_pairwise hl hik hk

/-- Every element of a nonempty strictly increasing list lies between its first and last entries. -/
theorem mem_pairwise_bounds {l : List ℤ} (hl : l.Pairwise (· < ·))
    (hne : 0 < l.length) {z : ℤ} (hz : z ∈ l) :
    l.getD 0 0 ≤ z ∧ z ≤ l.getD (l.length - 1) 0 := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [← List.getD_eq_getElem _ _ hk]
  exact ⟨getD_le_getD_of_pairwise hl (Nat.zero_le k) hk,
    getD_le_getD_of_pairwise hl (by omega) (by omega)⟩

/-- Strict monotonicity of `xInt`. -/
theorem xInt_lt_xInt {segs : SubdivisionInput} {i j : ℕ} (hij : i < j)
    (hj : j < (xCoords segs).length) : xInt segs i < xInt segs j :=
  getD_lt_getD_of_pairwise (xCoords_pairwise_lt segs) hij hj

/-- Strict monotonicity of `yInt`. -/
theorem yInt_lt_yInt {segs : SubdivisionInput} {i j : ℕ} (hij : i < j)
    (hj : j < (yCoords segs).length) : yInt segs i < yInt segs j :=
  getD_lt_getD_of_pairwise (yCoords_pairwise_lt segs) hij hj

/-- Strict monotonicity of `xAt`. -/
theorem xAt_lt_xAt {segs : SubdivisionInput} {i j : ℕ} (hij : i < j)
    (hj : j < (xCoords segs).length) : xAt segs i < xAt segs j := by
  exact_mod_cast xInt_lt_xInt hij hj

/-- Strict monotonicity of `yAt`. -/
theorem yAt_lt_yAt {segs : SubdivisionInput} {i j : ℕ} (hij : i < j)
    (hj : j < (yCoords segs).length) : yAt segs i < yAt segs j := by
  exact_mod_cast yInt_lt_yInt hij hj

/-- An elementary Hanan grid cell indexed by column and row. -/
abbrev GridCell (segs : SubdivisionInput) : Type :=
  Fin (xCount segs) × Fin (yCount segs)

/-- The open rectangle corresponding to Hanan grid cell `c`. -/
@[expose] def openCell (segs : SubdivisionInput) (c : GridCell segs) : Set (ℝ × ℝ) :=
  Set.Ioo (xAt segs c.1) (xAt segs (c.1 + 1)) ×ˢ Set.Ioo (yAt segs c.2) (yAt segs (c.2 + 1))
/-- The closed rectangle corresponding to Hanan grid cell `c`. -/
@[expose] def closedCell (segs : SubdivisionInput) (c : GridCell segs) : Set (ℝ × ℝ) :=
  Set.Icc (xAt segs c.1) (xAt segs (c.1 + 1)) ×ˢ Set.Icc (yAt segs c.2) (yAt segs (c.2 + 1))
/-- The midpoint of Hanan grid cell `c`. -/
@[expose] noncomputable def cellCenter (segs : SubdivisionInput) (c : GridCell segs) : ℝ × ℝ :=
  ((xAt segs c.1 + xAt segs (c.1 + 1)) / 2, (yAt segs c.2 + yAt segs (c.2 + 1)) / 2)
theorem mem_openCell_iff {segs : SubdivisionInput} {c : GridCell segs} {p : ℝ × ℝ} :
    p ∈ openCell segs c ↔
      (xAt segs c.1 < p.1 ∧ p.1 < xAt segs (c.1 + 1)) ∧
      (yAt segs c.2 < p.2 ∧ p.2 < yAt segs (c.2 + 1)) := Iff.rfl
theorem mem_closedCell_iff {segs : SubdivisionInput} {c : GridCell segs} {p : ℝ × ℝ} :
    p ∈ closedCell segs c ↔
      (xAt segs c.1 ≤ p.1 ∧ p.1 ≤ xAt segs (c.1 + 1)) ∧
      (yAt segs c.2 ≤ p.2 ∧ p.2 ≤ yAt segs (c.2 + 1)) := Iff.rfl
@[simp] theorem cellCenter_fst (segs : SubdivisionInput) (c : GridCell segs) :
    (cellCenter segs c).1 = (xAt segs c.1 + xAt segs (c.1 + 1)) / 2 := rfl
@[simp] theorem cellCenter_snd (segs : SubdivisionInput) (c : GridCell segs) :
    (cellCenter segs c).2 = (yAt segs c.2 + yAt segs (c.2 + 1)) / 2 := rfl

/-- Every cell has strictly ordered horizontal and vertical bounds. -/
theorem cell_bounds_lt {segs : SubdivisionInput} (c : GridCell segs) :
    xAt segs c.1 < xAt segs (c.1 + 1) ∧ yAt segs c.2 < yAt segs (c.2 + 1) :=
  ⟨xAt_lt_xAt (Nat.lt_succ_self _) (fin_x_succ_lt c.1),
   yAt_lt_yAt (Nat.lt_succ_self _) (fin_y_succ_lt c.2)⟩

/-- Every cell center lies in its open cell. -/
theorem cellCenter_mem_openCell {segs : SubdivisionInput} (c : GridCell segs) :
    cellCenter segs c ∈ openCell segs c := by
  obtain ⟨hx, hy⟩ := cell_bounds_lt c
  dsimp [cellCenter, openCell]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Closure of an elementary open cell equals its closed cell. -/
theorem closure_openCell (segs : SubdivisionInput) (c : GridCell segs) :
    closure (openCell segs c) = closedCell segs c := by
  obtain ⟨hx, hy⟩ := cell_bounds_lt c
  rw [openCell, closedCell, closure_prod_eq, closure_Ioo hx.ne, closure_Ioo hy.ne]

/-! ### 3. Wall Predicates and Segment-Grid Alignment -/

/-- Whether a vertical segment in `segs` covers the vertical grid edge at column `i`, row `j`. -/
@[expose] def vWall (segs : SubdivisionInput) (i j : ℕ) : Bool :=
  segs.any fun s =>
    decide (s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
      min s.1.2 s.2.2 ≤ yInt segs j ∧ yInt segs (j + 1) ≤ max s.1.2 s.2.2)

/-- Whether a horizontal segment in `segs` covers the horizontal grid edge at column `i`, row `j`.
-/
@[expose] def hWall (segs : SubdivisionInput) (i j : ℕ) : Bool :=
  segs.any fun s =>
    decide (s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
      min s.1.1 s.2.1 ≤ xInt segs i ∧ xInt segs (i + 1) ≤ max s.1.1 s.2.1)

theorem vWall_eq (segs : SubdivisionInput) (i j : ℕ) :
    vWall segs i j = segs.any fun s =>
      decide (s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
        min s.1.2 s.2.2 ≤ yInt segs j ∧ yInt segs (j + 1) ≤ max s.1.2 s.2.2) := rfl
theorem hWall_eq (segs : SubdivisionInput) (i j : ℕ) :
    hWall segs i j = segs.any fun s =>
      decide (s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
        min s.1.1 s.2.1 ≤ xInt segs i ∧ xInt segs (i + 1) ≤ max s.1.1 s.2.1) := rfl
theorem vWall_eq_true_iff {segs : SubdivisionInput} {i j : ℕ} :
    vWall segs i j = true ↔ ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
      min s.1.2 s.2.2 ≤ yInt segs j ∧ yInt segs (j + 1) ≤ max s.1.2 s.2.2 := by
  simp only [vWall, List.any_eq_true, decide_eq_true_eq]
theorem hWall_eq_true_iff {segs : SubdivisionInput} {i j : ℕ} :
    hWall segs i j = true ↔ ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
      min s.1.1 s.2.1 ≤ xInt segs i ∧ xInt segs (i + 1) ≤ max s.1.1 s.2.1 := by
  simp only [hWall, List.any_eq_true, decide_eq_true_eq]

/-- Coordinate characterization of membership in an axis-aligned integer segment. -/
theorem mem_segment_axisAligned_iff {s : SegmentInput} (hs : AxisAligned s.1 s.2)
    {p : ℝ × ℝ} :
    p ∈ Cslib.Orthogonal.segment s.1 s.2 ↔
      (s.1.1 = s.2.1 ∧ p.1 = (s.1.1 : ℝ) ∧
        ((min s.1.2 s.2.2 : ℤ) : ℝ) ≤ p.2 ∧ p.2 ≤ ((max s.1.2 s.2.2 : ℤ) : ℝ)) ∨
      (s.1.2 = s.2.2 ∧ p.2 = (s.1.2 : ℝ) ∧
        ((min s.1.1 s.2.1 : ℤ) : ℝ) ≤ p.1 ∧ p.1 ≤ ((max s.1.1 s.2.1 : ℤ) : ℝ)) := by
  rcases hs.1 with hv | hh
  · have hv' : Cslib.Orthogonal.segment s.1 s.2 =
        _root_.segment ℝ ((s.1.1 : ℝ), (s.1.2 : ℝ)) ((s.1.1 : ℝ), (s.2.2 : ℝ)) := by
      simp [Cslib.Orthogonal.segment, realPoint, hv]
    rw [hv', mem_vertical, Set.mem_uIcc]
    have hne : s.1.2 ≠ s.2.2 := fun h => hs.2 (Prod.ext hv h)
    constructor
    · rintro ⟨hx, hy⟩
      left
      refine ⟨hv, hx, ?_, ?_⟩
      · rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact le_trans (by exact_mod_cast min_le_left s.1.2 s.2.2) h1
        · exact le_trans (by exact_mod_cast min_le_right s.1.2 s.2.2) h1
      · rcases hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact le_trans h2 (by exact_mod_cast le_max_right s.1.2 s.2.2)
        · exact le_trans h2 (by exact_mod_cast le_max_left s.1.2 s.2.2)
    · rintro (⟨-, hx, h1, h2⟩ | ⟨hh', -⟩)
      · refine ⟨hx, ?_⟩
        rcases le_total s.1.2 s.2.2 with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at h1 h2; exact Or.inl ⟨h1, h2⟩
        · simp only [min_eq_right hle, max_eq_left hle] at h1 h2; exact Or.inr ⟨h1, h2⟩
      · exact absurd hh' hne
  · have hh' : Cslib.Orthogonal.segment s.1 s.2 =
        _root_.segment ℝ ((s.1.1 : ℝ), (s.1.2 : ℝ)) ((s.2.1 : ℝ), (s.1.2 : ℝ)) := by
      simp [Cslib.Orthogonal.segment, realPoint, hh]
    rw [hh', mem_horizontal, Set.mem_uIcc]
    have hne : s.1.1 ≠ s.2.1 := fun h => hs.2 (Prod.ext h hh)
    constructor
    · rintro ⟨hy, hx⟩
      right
      refine ⟨hh, hy, ?_, ?_⟩
      · rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact le_trans (by exact_mod_cast min_le_left s.1.1 s.2.1) h1
        · exact le_trans (by exact_mod_cast min_le_right s.1.1 s.2.1) h1
      · rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact le_trans h2 (by exact_mod_cast le_max_right s.1.1 s.2.1)
        · exact le_trans h2 (by exact_mod_cast le_max_left s.1.1 s.2.1)
    · rintro (⟨hv', -⟩ | ⟨-, hy, h1, h2⟩)
      · exact absurd hv' hne
      · refine ⟨hy, ?_⟩
        rcases le_total s.1.1 s.2.1 with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at h1 h2; exact Or.inl ⟨h1, h2⟩
        · simp only [min_eq_right hle, max_eq_left hle] at h1 h2; exact Or.inr ⟨h1, h2⟩

/-- Every open Hanan grid cell is disjoint from `arrangement segs`. -/
theorem openCell_disjoint_arrangement {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    (c : GridCell segs) : Disjoint (openCell segs c) (arrangement segs) := by
  rw [Set.disjoint_left]
  intro p hp harr
  rw [mem_arrangement_iff] at harr
  obtain ⟨s, hs, hps⟩ := harr
  have hxlen : c.1.1 + 1 < (xCoords segs).length := fin_x_succ_lt c.1
  have hylen : c.2.1 + 1 < (yCoords segs).length := fin_y_succ_lt c.2
  rcases (mem_segment_axisAligned_iff (hval s hs)).mp hps with
    ⟨-, hpx, -, -⟩ | ⟨-, hpy, -, -⟩
  · have hmem : s.1.1 ∈ xCoords segs := (mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
    rcases mem_pairwise_not_between (xCoords_pairwise_lt segs) hxlen hmem with hle | hge
    · have : (s.1.1 : ℝ) ≤ xAt segs c.1.1 := by exact_mod_cast hle
      linarith [hp.1.1]
    · have : xAt segs (c.1.1 + 1) ≤ (s.1.1 : ℝ) := by exact_mod_cast hge
      linarith [hp.1.2]
  · have hmem : s.1.2 ∈ yCoords segs := (mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
    rcases mem_pairwise_not_between (yCoords_pairwise_lt segs) hylen hmem with hle | hge
    · have : (s.1.2 : ℝ) ≤ yAt segs c.2.1 := by exact_mod_cast hle
      linarith [hp.2.1]
    · have : yAt segs (c.2.1 + 1) ≤ (s.1.2 : ℝ) := by exact_mod_cast hge
      linarith [hp.2.2]

/-- On an open vertical Hanan grid edge `{xAt i} × (yAt j, yAt (j+1))`, membership in
`arrangement segs` is completely determined by `vWall segs i j`. -/
theorem mem_arrangement_on_vEdge {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    {i j : ℕ} (hj : j + 1 < (yCoords segs).length) {y : ℝ}
    (hy : y ∈ Set.Ioo (yAt segs j) (yAt segs (j + 1))) :
    (xAt segs i, y) ∈ arrangement segs ↔ vWall segs i j = true := by
  rw [mem_arrangement_iff, vWall_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hps⟩
    rcases (mem_segment_axisAligned_iff (hval s hs)).mp hps with
      ⟨hvx, hpx, hlo, hhi⟩ | ⟨-, hpy, -, -⟩
    · dsimp only at hpx
      have hsx : s.1.1 = xInt segs i := by exact_mod_cast hpx.symm
      have hmin_mem : min s.1.2 s.2.2 ∈ yCoords segs := by
        rcases min_choice s.1.2 s.2.2 with h | h <;> rw [h]
        · exact (mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
        · exact (mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩
      have hmax_mem : max s.1.2 s.2.2 ∈ yCoords segs := by
        rcases max_choice s.1.2 s.2.2 with h | h <;> rw [h]
        · exact (mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
        · exact (mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩
      have hmin_le : min s.1.2 s.2.2 ≤ yInt segs j := by
        rcases mem_pairwise_not_between (yCoords_pairwise_lt segs) hj hmin_mem with h | h
        · exact h
        · exfalso
          have h' : yAt segs (j + 1) ≤ ((min s.1.2 s.2.2 : ℤ) : ℝ) := by exact_mod_cast h
          linarith [hy.2]
      have hmax_ge : yInt segs (j + 1) ≤ max s.1.2 s.2.2 := by
        rcases mem_pairwise_not_between (yCoords_pairwise_lt segs) hj hmax_mem with h | h
        · exfalso
          have h' : ((max s.1.2 s.2.2 : ℤ) : ℝ) ≤ yAt segs j := by exact_mod_cast h
          linarith [hy.1]
        · exact h
      exact ⟨s, hs, hvx, hsx, hmin_le, hmax_ge⟩
    · exfalso
      have hmem : s.1.2 ∈ yCoords segs := (mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
      rcases mem_pairwise_not_between (yCoords_pairwise_lt segs) hj hmem with hle | hge
      · have : (s.1.2 : ℝ) ≤ yAt segs j := by exact_mod_cast hle
        linarith [hy.1]
      · have : yAt segs (j + 1) ≤ (s.1.2 : ℝ) := by exact_mod_cast hge
        linarith [hy.2]
  · rintro ⟨s, hs, hvx, hsx, hlo, hhi⟩
    refine ⟨s, hs, (mem_segment_axisAligned_iff (hval s hs)).mpr (Or.inl ⟨hvx, ?_, ?_, ?_⟩)⟩
    · dsimp only; exact_mod_cast hsx.symm
    · exact le_trans (by exact_mod_cast hlo) hy.1.le
    · exact le_trans hy.2.le (by exact_mod_cast hhi)

/-- On an open horizontal Hanan grid edge `(xAt i, xAt (i+1)) × {yAt j}`, membership in
`arrangement segs` is completely determined by `hWall segs i j`. -/
theorem mem_arrangement_on_hEdge {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    {i j : ℕ} (hi : i + 1 < (xCoords segs).length) {x : ℝ}
    (hx : x ∈ Set.Ioo (xAt segs i) (xAt segs (i + 1))) :
    (x, yAt segs j) ∈ arrangement segs ↔ hWall segs i j = true := by
  rw [mem_arrangement_iff, hWall_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hps⟩
    rcases (mem_segment_axisAligned_iff (hval s hs)).mp hps with
      ⟨-, hpx, -, -⟩ | ⟨hhy, hpy, hlo, hhi⟩
    · exfalso
      have hmem : s.1.1 ∈ xCoords segs := (mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
      rcases mem_pairwise_not_between (xCoords_pairwise_lt segs) hi hmem with hle | hge
      · have : (s.1.1 : ℝ) ≤ xAt segs i := by exact_mod_cast hle
        linarith [hx.1]
      · have : xAt segs (i + 1) ≤ (s.1.1 : ℝ) := by exact_mod_cast hge
        linarith [hx.2]
    · dsimp only at hpy
      have hsy : s.1.2 = yInt segs j := by exact_mod_cast hpy.symm
      have hmin_mem : min s.1.1 s.2.1 ∈ xCoords segs := by
        rcases min_choice s.1.1 s.2.1 with h | h <;> rw [h]
        · exact (mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
        · exact (mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩
      have hmax_mem : max s.1.1 s.2.1 ∈ xCoords segs := by
        rcases max_choice s.1.1 s.2.1 with h | h <;> rw [h]
        · exact (mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩
        · exact (mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩
      have hmin_le : min s.1.1 s.2.1 ≤ xInt segs i := by
        rcases mem_pairwise_not_between (xCoords_pairwise_lt segs) hi hmin_mem with h | h
        · exact h
        · exfalso
          have h' : xAt segs (i + 1) ≤ ((min s.1.1 s.2.1 : ℤ) : ℝ) := by exact_mod_cast h
          linarith [hx.2]
      have hmax_ge : xInt segs (i + 1) ≤ max s.1.1 s.2.1 := by
        rcases mem_pairwise_not_between (xCoords_pairwise_lt segs) hi hmax_mem with h | h
        · exfalso
          have h' : ((max s.1.1 s.2.1 : ℤ) : ℝ) ≤ xAt segs i := by exact_mod_cast h
          linarith [hx.1]
        · exact h
      exact ⟨s, hs, hhy, hsy, hmin_le, hmax_ge⟩
  · rintro ⟨s, hs, hhy, hsy, hlo, hhi⟩
    refine ⟨s, hs, (mem_segment_axisAligned_iff (hval s hs)).mpr (Or.inr ⟨hhy, ?_, ?_, ?_⟩)⟩
    · dsimp only; exact_mod_cast hsy.symm
    · exact le_trans (by exact_mod_cast hlo) hx.1.le
    · exact le_trans hx.2.le (by exact_mod_cast hhi)

/-- The exterior region strictly outside the bounding box
`[xAt 0, xAt xCount] × [yAt 0, yAt yCount]`. -/
@[expose] def exteriorRegion (segs : SubdivisionInput) : Set (ℝ × ℝ) :=
  {p | p.1 < xAt segs 0 ∨ xAt segs (xCount segs) < p.1 ∨
    p.2 < yAt segs 0 ∨ yAt segs (yCount segs) < p.2}

/-- When `segs` is nonempty, `arrangement segs` is contained in the closed bounding box. -/
theorem arrangement_subset_boundingBox {segs : SubdivisionInput}
    (hxpos : 0 < (xCoords segs).length) (hypos : 0 < (yCoords segs).length) :
    arrangement segs ⊆
      Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
        Set.Icc (yAt segs 0) (yAt segs (yCount segs)) := by
  intro p hp
  rw [mem_arrangement_iff] at hp
  obtain ⟨s, hs, hps⟩ := hp
  obtain ⟨hpx, hpy⟩ := Cslib.Orthogonal.mem_segment_bounds hps
  have hb1x := mem_pairwise_bounds (xCoords_pairwise_lt segs) hxpos
    ((mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩)
  have hb2x := mem_pairwise_bounds (xCoords_pairwise_lt segs) hxpos
    ((mem_xCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩)
  have hb1y := mem_pairwise_bounds (yCoords_pairwise_lt segs) hypos
    ((mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inl rfl⟩)
  have hb2y := mem_pairwise_bounds (yCoords_pairwise_lt segs) hypos
    ((mem_yCoords_iff segs _).mpr ⟨s, hs, Or.inr rfl⟩)
  rw [Set.mem_uIcc] at hpx hpy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases hpx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans (by exact_mod_cast hb1x.1) h1
    · exact le_trans (by exact_mod_cast hb2x.1) h1
  · rcases hpx with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact le_trans h2 (by exact_mod_cast hb2x.2)
    · exact le_trans h2 (by exact_mod_cast hb1x.2)
  · rcases hpy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans (by exact_mod_cast hb1y.1) h1
    · exact le_trans (by exact_mod_cast hb2y.1) h1
  · rcases hpy with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact le_trans h2 (by exact_mod_cast hb2y.2)
    · exact le_trans h2 (by exact_mod_cast hb1y.2)

/-- The exterior region is disjoint from `arrangement segs`. -/
theorem exteriorRegion_disjoint_arrangement {segs : SubdivisionInput}
    (hxpos : 0 < (xCoords segs).length) (hypos : 0 < (yCoords segs).length) :
    Disjoint (exteriorRegion segs) (arrangement segs) := by
  rw [Set.disjoint_left]
  intro p hp harr
  have hbox := arrangement_subset_boundingBox hxpos hypos harr
  rcases hp with h | h | h | h <;> linarith [hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2]

private theorem isPathConnected_union {S T : Set (ℝ × ℝ)}
    (hS : IsPathConnected S) (hT : IsPathConnected T) (hST : (S ∩ T).Nonempty) :
    IsPathConnected (S ∪ T) := by
  obtain ⟨z, hzS, hzT⟩ := hST
  refine ⟨z, Or.inl hzS, fun y hy => ?_⟩
  rcases hy with hyS | hyT
  · exact (hS.joinedIn z hzS y hyS).mono Set.subset_union_left
  · exact (hT.joinedIn z hzT y hyT).mono Set.subset_union_right

/-- The exterior region is path-connected (union of four overlapping open half-planes). -/
theorem isPathConnected_exteriorRegion (segs : SubdivisionInput) :
    IsPathConnected (exteriorRegion segs) := by
  let a := xAt segs 0; let b := xAt segs (xCount segs)
  let c := yAt segs 0; let d := yAt segs (yCount segs)
  let H₁ : Set (ℝ × ℝ) := Set.Iio a ×ˢ Set.univ; let H₂ : Set (ℝ × ℝ) := Set.Ioi b ×ˢ Set.univ
  let H₃ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio c; let H₄ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi d
  have hH₁ : IsPathConnected H₁ :=
    ((convex_Iio a).prod convex_univ).isPathConnected ⟨(a - 1, 0), by simp [H₁]⟩
  have hH₂ : IsPathConnected H₂ :=
    ((convex_Ioi b).prod convex_univ).isPathConnected ⟨(b + 1, 0), by simp [H₂]⟩
  have hH₃ : IsPathConnected H₃ :=
    (convex_univ.prod (convex_Iio c)).isPathConnected ⟨(0, c - 1), by simp [H₃]⟩
  have hH₄ : IsPathConnected H₄ :=
    (convex_univ.prod (convex_Ioi d)).isPathConnected ⟨(0, d + 1), by simp [H₄]⟩
  have h13 := isPathConnected_union hH₁ hH₃ ⟨(a - 1, c - 1), by simp [H₁], by simp [H₃]⟩
  have h132 := isPathConnected_union h13 hH₂ ⟨(b + 1, c - 1), Or.inr (by simp [H₃]), by simp [H₂]⟩
  have h1324 := isPathConnected_union h132 hH₄
    ⟨(a - 1, d + 1), Or.inl (Or.inl (by simp [H₁])), by simp [H₄]⟩
  have heq : (((H₁ ∪ H₃) ∪ H₂) ∪ H₄) = exteriorRegion segs := by
    ext p
    simp only [H₁, H₂, H₃, H₄, exteriorRegion, Set.mem_union, Set.mem_prod, Set.mem_Iio,
      Set.mem_Ioi, Set.mem_univ, and_true, true_and, Set.mem_ofPred_eq]; tauto
  rwa [heq] at h1324

/-- The exterior region is unbounded. -/
theorem not_isBounded_exteriorRegion (segs : SubdivisionInput) :
    ¬ Bornology.IsBounded (exteriorRegion segs) := by
  intro hbdd
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  let x₁ : ℝ := xAt segs 0 - 1
  let x₂ : ℝ := x₁ - (max C 0 + 1)
  have h1 : (x₁, (0 : ℝ)) ∈ exteriorRegion segs := Or.inl (by linarith)
  have h2 : (x₂, (0 : ℝ)) ∈ exteriorRegion segs := Or.inl (by linarith [le_max_right C 0])
  have hdist := hC h1 h2
  have hge : max C 0 + 1 ≤ dist (x₁, (0 : ℝ)) (x₂, (0 : ℝ)) := by
    calc max C 0 + 1 ≤ |x₁ - x₂| := by
          rw [show x₁ - x₂ = max C 0 + 1 by ring, abs_of_nonneg (by linarith [le_max_right C 0])]
      _ = dist x₁ x₂ := (Real.dist_eq x₁ x₂).symm
      _ ≤ dist (x₁, (0 : ℝ)) (x₂, (0 : ℝ)) := le_max_left _ _
  linarith [le_max_left C 0]

/-! ### 4. Dual Hanan Grid Graph and Local-Constancy Anchor Map -/

/-- Oriented non-wall adjacency step on `Option (GridCell segs)` (`none` = exterior). -/
@[expose] def gridStep (segs : SubdivisionInput) :
    Option (GridCell segs) → Option (GridCell segs) → Prop
  | some (i, j), some (i', j') =>
      (i'.1 = i.1 + 1 ∧ j' = j ∧ vWall segs (i.1 + 1) j.1 = false) ∨
      (j'.1 = j.1 + 1 ∧ i' = i ∧ hWall segs i.1 (j.1 + 1) = false)
  | some (i, j), none =>
      (i.1 = 0 ∧ vWall segs 0 j.1 = false) ∨
      (i.1 + 1 = xCount segs ∧ vWall segs (xCount segs) j.1 = false) ∨
      (j.1 = 0 ∧ hWall segs i.1 0 = false) ∨
      (j.1 + 1 = yCount segs ∧ hWall segs i.1 (yCount segs) = false)
  | none, _ => False

instance (segs : SubdivisionInput) : DecidableRel (gridStep segs) := by
  intro u v
  cases u with
  | none => exact isFalse id
  | some c =>
    cases v with
    | none => unfold gridStep; infer_instance
    | some c' => unfold gridStep; infer_instance

/-- The undirected dual Hanan grid graph on `Option (GridCell segs)`. -/
@[expose] def gridGraph (segs : SubdivisionInput) : SimpleGraph (Option (GridCell segs)) :=
  SimpleGraph.fromRel (gridStep segs)
theorem gridStep_some_some (segs : SubdivisionInput) (c c' : GridCell segs) :
    gridStep segs (some c) (some c') ↔
      (c'.1.1 = c.1.1 + 1 ∧ c'.2 = c.2 ∧ vWall segs (c.1.1 + 1) c.2.1 = false) ∨
      (c'.2.1 = c.2.1 + 1 ∧ c'.1 = c.1 ∧ hWall segs c.1.1 (c.2.1 + 1) = false) := Iff.rfl
theorem gridStep_some_none (segs : SubdivisionInput) (c : GridCell segs) :
    gridStep segs (some c) none ↔
      (c.1.1 = 0 ∧ vWall segs 0 c.2.1 = false) ∨
      (c.1.1 + 1 = xCount segs ∧ vWall segs (xCount segs) c.2.1 = false) ∨
      (c.2.1 = 0 ∧ hWall segs c.1.1 0 = false) ∨
      (c.2.1 + 1 = yCount segs ∧ hWall segs c.1.1 (yCount segs) = false) := Iff.rfl
@[simp] theorem gridStep_none (segs : SubdivisionInput) (v : Option (GridCell segs)) :
    gridStep segs none v ↔ False := Iff.rfl
theorem gridGraph_adj_iff (segs : SubdivisionInput) (u v : Option (GridCell segs)) :
    (gridGraph segs).Adj u v ↔ u ≠ v ∧ (gridStep segs u v ∨ gridStep segs v u) := Iff.rfl

instance (segs : SubdivisionInput) : DecidableRel (gridGraph segs).Adj := by
  intro u v
  unfold gridGraph SimpleGraph.fromRel
  infer_instance

/-- Canonical column index containing `x ∈ [xAt 0, xAt xCount]`. -/
noncomputable def colIdx (segs : SubdivisionInput) (hx : 0 < xCount segs) (x : ℝ) :
    Fin (xCount segs) := by
  classical
  exact if h : ∃ i : Fin (xCount segs), xAt segs i.1 ≤ x ∧ x ≤ xAt segs (i.1 + 1) then
    h.choose
  else ⟨0, hx⟩

/-- Canonical row index containing `y ∈ [yAt 0, yAt yCount]`. -/
noncomputable def rowIdx (segs : SubdivisionInput) (hy : 0 < yCount segs) (y : ℝ) :
    Fin (yCount segs) := by
  classical
  exact if h : ∃ j : Fin (yCount segs), yAt segs j.1 ≤ y ∧ y ≤ yAt segs (j.1 + 1) then
    h.choose
  else ⟨0, hy⟩

private theorem exists_interval_idx {l : List ℤ} (hl : l.Pairwise (· < ·))
    (hlen : 0 < l.length - 1) {r : ℝ}
    (hlo : (l.getD 0 0 : ℝ) ≤ r) (hhi : r ≤ (l.getD (l.length - 1) 0 : ℝ)) :
    ∃ i : Fin (l.length - 1), (l.getD i.1 0 : ℝ) ≤ r ∧ r ≤ (l.getD (i.1 + 1) 0 : ℝ) := by
  have haux : ∀ k : ℕ, k ≤ l.length - 1 → r ≤ (l.getD k 0 : ℝ) →
      ∃ i : Fin (l.length - 1), (l.getD i.1 0 : ℝ) ≤ r ∧ r ≤ (l.getD (i.1 + 1) 0 : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _ hr0
      refine ⟨⟨0, hlen⟩, hlo, ?_⟩
      have h01 : (l.getD 0 0 : ℝ) ≤ (l.getD 1 0 : ℝ) := by
        exact_mod_cast getD_le_getD_of_pairwise hl (Nat.zero_le 1) (by omega)
      linarith
    | succ k ih =>
      intro hk hrk
      by_cases hle : r ≤ (l.getD k 0 : ℝ)
      · exact ih (by omega) hle
      · push Not at hle
        exact ⟨⟨k, by omega⟩, hle.le, hrk⟩
  exact haux (l.length - 1) le_rfl hhi

/-- Specification of `colIdx` on `[xAt 0, xAt xCount]`. -/
theorem colIdx_spec {segs : SubdivisionInput} (hx : 0 < xCount segs) {x : ℝ}
    (hlo : xAt segs 0 ≤ x) (hhi : x ≤ xAt segs (xCount segs)) :
    xAt segs (colIdx segs hx x).1 ≤ x ∧ x ≤ xAt segs ((colIdx segs hx x).1 + 1) := by
  have hex := exists_interval_idx (xCoords_pairwise_lt segs) hx hlo hhi
  simp only [colIdx, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Specification of `rowIdx` on `[yAt 0, yAt yCount]`. -/
theorem rowIdx_spec {segs : SubdivisionInput} (hy : 0 < yCount segs) {y : ℝ}
    (hlo : yAt segs 0 ≤ y) (hhi : y ≤ yAt segs (yCount segs)) :
    yAt segs (rowIdx segs hy y).1 ≤ y ∧ y ≤ yAt segs ((rowIdx segs hy y).1 + 1) := by
  have hex := exists_interval_idx (yCoords_pairwise_lt segs) hy hlo hhi
  simp only [rowIdx, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Canonical Hanan-grid anchor vertex in `Option (GridCell segs)` for any point `p ∈ ℝ × ℝ`. -/
noncomputable def gridAnchor (segs : SubdivisionInput) (hx : 0 < xCount segs)
    (hy : 0 < yCount segs) (p : ℝ × ℝ) : Option (GridCell segs) := by
  classical
  exact if p ∈ exteriorRegion segs then none
  else some (colIdx segs hx p.1, rowIdx segs hy p.2)

private theorem gridAnchor_of_mem_exterior {segs : SubdivisionInput} (hx : 0 < xCount segs)
    (hy : 0 < yCount segs) {p : ℝ × ℝ} (hp : p ∈ exteriorRegion segs) :
    gridAnchor segs hx hy p = none := by
  classical simp [gridAnchor, hp]

private theorem closedCell_subset_boundingBox {segs : SubdivisionInput}
    (hx : 0 < xCount segs) (hy : 0 < yCount segs) (c : GridCell segs) :
    closedCell segs c ⊆
      Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
        Set.Icc (yAt segs 0) (yAt segs (yCount segs)) := by
  intro p hp
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  have hx0 : xAt segs 0 ≤ xAt segs c.1.1 := by
    exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (Nat.zero_le _) (by omega)
  have hx1 : xAt segs (c.1.1 + 1) ≤ xAt segs (xCount segs) := by
    exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega) (by omega)
  have hy0 : yAt segs 0 ≤ yAt segs c.2.1 := by
    exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (Nat.zero_le _) (by omega)
  have hy1 : yAt segs (c.2.1 + 1) ≤ yAt segs (yCount segs) := by
    exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega) (by omega)
  exact ⟨⟨le_trans hx0 hp.1.1, le_trans hp.1.2 hx1⟩, ⟨le_trans hy0 hp.2.1, le_trans hp.2.2 hy1⟩⟩

private theorem gridAnchor_of_mem_openCell {segs : SubdivisionInput} (hx : 0 < xCount segs)
    (hy : 0 < yCount segs) {c : GridCell segs} {p : ℝ × ℝ} (hp : p ∈ openCell segs c) :
    gridAnchor segs hx hy p = some c := by
  classical
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  have hpc : p ∈ closedCell segs c := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hbox := closedCell_subset_boundingBox hx hy c hpc
  have hnotext : p ∉ exteriorRegion segs := fun hext => by
    rcases hext with h | h | h | h <;> linarith [hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2]
  simp only [gridAnchor, hnotext, ↓reduceIte, Option.some.injEq]
  have hcs := colIdx_spec hx hbox.1.1 hbox.1.2
  have hrs := rowIdx_spec hy hbox.2.1 hbox.2.2
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · dsimp only at hlt
      have hle : xAt segs ((colIdx segs hx p.1).1 + 1) ≤ xAt segs c.1.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega) (by omega)
      linarith [hcs.2, hp.1.1]
    · dsimp only at hgt
      have hle : xAt segs (c.1.1 + 1) ≤ xAt segs (colIdx segs hx p.1).1 := by
        exact_mod_cast getD_le_getD_of_pairwise (xCoords_pairwise_lt segs) (by omega) (by omega)
      linarith [hcs.1, hp.1.2]
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · dsimp only at hlt
      have hle : yAt segs ((rowIdx segs hy p.2).1 + 1) ≤ yAt segs c.2.1 := by
        exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega) (by omega)
      linarith [hrs.2, hp.2.1]
    · dsimp only at hgt
      have hle : yAt segs (c.2.1 + 1) ≤ yAt segs (rowIdx segs hy p.2).1 := by
        exact_mod_cast getD_le_getD_of_pairwise (yCoords_pairwise_lt segs) (by omega) (by omega)
      linarith [hrs.1, hp.2.2]

/-- The open region in `(arrangement segs)ᶜ` corresponding to a connected component `C` of
`gridGraph segs`. -/
noncomputable def compRegion (segs : SubdivisionInput) (hx : 0 < xCount segs)
    (hy : 0 < yCount segs) (C : (gridGraph segs).ConnectedComponent) : Set (ℝ × ℝ) :=
  {p ∈ (arrangement segs)ᶜ | (gridGraph segs).connectedComponentMk (gridAnchor segs hx hy p) = C}

/-- Characterization of membership in `compRegion segs hx hy C`. -/
theorem mem_compRegion_iff {segs : SubdivisionInput} {hx : 0 < xCount segs}
    {hy : 0 < yCount segs} {C : (gridGraph segs).ConnectedComponent} {p : ℝ × ℝ} :
    p ∈ compRegion segs hx hy C ↔
      p ∉ arrangement segs ∧
        (gridGraph segs).connectedComponentMk (gridAnchor segs hx hy p) = C :=
  Iff.rfl

/-- If `p ∉ arrangement segs` lies in `closedCell segs c`, then `gridAnchor p` is reachable from
`some c` in `gridGraph segs`. -/
theorem reachable_of_closedCell_mem {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {p : ℝ × ℝ} (hp : p ∉ arrangement segs)
    {c : GridCell segs} (hpc : p ∈ closedCell segs c) :
    (gridGraph segs).Reachable (gridAnchor segs hx hy p) (some c) := by
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  have hbox := closedCell_subset_boundingBox hx hy c hpc
  have hnotext : p ∉ exteriorRegion segs := fun hext => by
    rcases hext with h | h | h | h <;> linarith [hbox.1.1, hbox.1.2, hbox.2.1, hbox.2.2]
  have hanch : gridAnchor segs hx hy p = some (colIdx segs hx p.1, rowIdx segs hy p.2) := by
    classical simp [gridAnchor, hnotext]
  rw [hanch]
  set i₀ := colIdx segs hx p.1
  set j₀ := rowIdx segs hy p.2
  have hi₀ := colIdx_spec hx hbox.1.1 hbox.1.2
  have hj₀ := rowIdx_spec hy hbox.2.1 hbox.2.2
  have hstep_x : (gridGraph segs).Reachable (some (i₀, j₀)) (some (c.1, j₀)) := by
    by_cases heq : i₀ = c.1
    · rw [heq]
    · have hcase : (i₀.1 + 1 = c.1.1 ∧ p.1 = xAt segs c.1.1) ∨
          (c.1.1 + 1 = i₀.1 ∧ p.1 = xAt segs i₀.1) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
        · left
          by_cases hlt2 : i₀.1 + 1 < c.1.1
          · exfalso
            linarith [xAt_lt_xAt (segs := segs) hlt2 (by omega), hi₀.2, hpc.1.1]
          · have heq' : i₀.1 + 1 = c.1.1 := by omega
            exact ⟨heq', by rw [heq'] at hi₀; linarith [hi₀.2, hpc.1.1]⟩
        · right
          by_cases hlt2 : c.1.1 + 1 < i₀.1
          · exfalso
            linarith [xAt_lt_xAt (segs := segs) hlt2 (by omega), hi₀.1, hpc.1.2]
          · have heq' : c.1.1 + 1 = i₀.1 := by omega
            have hpc1 := hpc.1.2; rw [heq'] at hpc1
            exact ⟨heq', by linarith [hi₀.1, hpc1]⟩
      have hwf : ∀ k : ℕ, p.1 = xAt segs k → vWall segs k j₀.1 = false := by
        intro k hpk; by_contra hwt
        obtain ⟨s, hs, hvx, hsk, hslo, hshi⟩ :=
          vWall_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hwt)
        exact hp (mem_arrangement_iff.mpr ⟨s, hs, (mem_segment_axisAligned_iff (hval s hs)).mpr
          (Or.inl ⟨hvx, by rw [hpk]; exact_mod_cast hsk.symm,
            le_trans (by exact_mod_cast hslo) hj₀.1,
            le_trans hj₀.2 (by exact_mod_cast hshi)⟩)⟩)
      have hne_opt : (some (i₀, j₀) : Option (GridCell segs)) ≠ some (c.1, j₀) :=
        fun h => heq (congrArg Prod.fst (Option.some.inj h))
      rcases hcase with ⟨hsucc, hpk⟩ | ⟨hsucc, hpk⟩
      · exact (show (gridGraph segs).Adj (some (i₀, j₀)) (some (c.1, j₀)) from
          ⟨hne_opt, Or.inl (Or.inl ⟨hsucc.symm, rfl, hsucc.symm ▸ hwf c.1.1 hpk⟩)⟩).reachable
      · exact (show (gridGraph segs).Adj (some (i₀, j₀)) (some (c.1, j₀)) from
          ⟨hne_opt, Or.inr (Or.inl ⟨hsucc.symm, rfl, hsucc.symm ▸ hwf i₀.1 hpk⟩)⟩).reachable
  have hstep_y : (gridGraph segs).Reachable (some (c.1, j₀)) (some (c.1, c.2)) := by
    by_cases heq : j₀ = c.2
    · rw [heq]
    · have hcase : (j₀.1 + 1 = c.2.1 ∧ p.2 = yAt segs c.2.1) ∨
          (c.2.1 + 1 = j₀.1 ∧ p.2 = yAt segs j₀.1) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
        · left
          by_cases hlt2 : j₀.1 + 1 < c.2.1
          · exfalso
            linarith [yAt_lt_yAt (segs := segs) hlt2 (by omega), hj₀.2, hpc.2.1]
          · have heq' : j₀.1 + 1 = c.2.1 := by omega
            exact ⟨heq', by rw [heq'] at hj₀; linarith [hj₀.2, hpc.2.1]⟩
        · right
          by_cases hlt2 : c.2.1 + 1 < j₀.1
          · exfalso
            linarith [yAt_lt_yAt (segs := segs) hlt2 (by omega), hj₀.1, hpc.2.2]
          · have heq' : c.2.1 + 1 = j₀.1 := by omega
            have hpc2 := hpc.2.2; rw [heq'] at hpc2
            exact ⟨heq', by linarith [hj₀.1, hpc2]⟩
      have hwf : ∀ k : ℕ, p.2 = yAt segs k → hWall segs c.1.1 k = false := by
        intro k hpk; by_contra hwt
        obtain ⟨s, hs, hhy, hsk, hslo, hshi⟩ :=
          hWall_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hwt)
        exact hp (mem_arrangement_iff.mpr ⟨s, hs, (mem_segment_axisAligned_iff (hval s hs)).mpr
          (Or.inr ⟨hhy, by rw [hpk]; exact_mod_cast hsk.symm,
            le_trans (by exact_mod_cast hslo) hpc.1.1,
            le_trans hpc.1.2 (by exact_mod_cast hshi)⟩)⟩)
      have hne_opt : (some (c.1, j₀) : Option (GridCell segs)) ≠ some (c.1, c.2) :=
        fun h => heq (congrArg Prod.snd (Option.some.inj h))
      rcases hcase with ⟨hsucc, hpk⟩ | ⟨hsucc, hpk⟩
      · exact (show (gridGraph segs).Adj (some (c.1, j₀)) (some (c.1, c.2)) from
          ⟨hne_opt, Or.inl (Or.inr ⟨hsucc.symm, rfl, hsucc.symm ▸ hwf c.2.1 hpk⟩)⟩).reachable
      · exact (show (gridGraph segs).Adj (some (c.1, j₀)) (some (c.1, c.2)) from
          ⟨hne_opt, Or.inr (Or.inr ⟨hsucc.symm, rfl, hsucc.symm ▸ hwf j₀.1 hpk⟩)⟩).reachable
  exact hstep_x.trans hstep_y

private theorem reachable_none_of_boundary_mem {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {p : ℝ × ℝ} (hp : p ∉ arrangement segs)
    (hbox : p ∈ Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
      Set.Icc (yAt segs 0) (yAt segs (yCount segs)))
    (hbdy : p.1 = xAt segs 0 ∨ p.1 = xAt segs (xCount segs) ∨
      p.2 = yAt segs 0 ∨ p.2 = yAt segs (yCount segs)) :
    (gridGraph segs).Reachable (gridAnchor segs hx hy p) none := by
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  set i₀ := colIdx segs hx p.1
  set j₀ := rowIdx segs hy p.2
  have hi₀ := colIdx_spec hx hbox.1.1 hbox.1.2
  have hj₀ := rowIdx_spec hy hbox.2.1 hbox.2.2
  have hv_false : ∀ k : ℕ, p.1 = xAt segs k → vWall segs k j₀.1 = false := by
    intro k hpk; by_contra hwt
    obtain ⟨s, hs, hvx, hsk, hslo, hshi⟩ :=
      vWall_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hwt)
    exact hp (mem_arrangement_iff.mpr ⟨s, hs, (mem_segment_axisAligned_iff (hval s hs)).mpr
      (Or.inl ⟨hvx, by rw [hpk]; exact_mod_cast hsk.symm,
        le_trans (by exact_mod_cast hslo) hj₀.1, le_trans hj₀.2 (by exact_mod_cast hshi)⟩)⟩)
  have hh_false : ∀ k : ℕ, p.2 = yAt segs k → hWall segs i₀.1 k = false := by
    intro k hpk; by_contra hwt
    obtain ⟨s, hs, hhy, hsk, hslo, hshi⟩ :=
      hWall_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hwt)
    exact hp (mem_arrangement_iff.mpr ⟨s, hs, (mem_segment_axisAligned_iff (hval s hs)).mpr
      (Or.inr ⟨hhy, by rw [hpk]; exact_mod_cast hsk.symm,
        le_trans (by exact_mod_cast hslo) hi₀.1, le_trans hi₀.2 (by exact_mod_cast hshi)⟩)⟩)
  rcases hbdy with hx0 | hxp | hy0 | hyq
  · let c : GridCell segs := (⟨0, hx⟩, j₀)
    have hpc : p ∈ closedCell segs c :=
      ⟨⟨by rw [hx0], by rw [hx0]; exact (xAt_lt_xAt Nat.zero_lt_one (by omega)).le⟩, hj₀⟩
    exact (reachable_of_closedCell_mem hval hx hy hp hpc).trans
      (show (gridGraph segs).Adj (some c) none from
        ⟨by simp, Or.inl (Or.inl ⟨rfl, hv_false 0 hx0⟩)⟩).reachable
  · let c : GridCell segs := (⟨xCount segs - 1, by omega⟩, j₀)
    have hsucc : c.1.1 + 1 = xCount segs := by dsimp [c]; omega
    have hlt : xAt segs c.1.1 < xAt segs (c.1.1 + 1) := (cell_bounds_lt c).1
    have hle : xAt segs c.1.1 ≤ xAt segs (xCount segs) := by
      have h' := hlt.le; rwa [hsucc] at h'
    have hpc : p ∈ closedCell segs c :=
      ⟨⟨by rw [hxp]; exact hle, by rw [hxp, hsucc]⟩, hj₀⟩
    exact (reachable_of_closedCell_mem hval hx hy hp hpc).trans
      (show (gridGraph segs).Adj (some c) none from
        ⟨by simp, Or.inl (Or.inr (Or.inl ⟨hsucc, hv_false (xCount segs) hxp⟩))⟩).reachable
  · let c : GridCell segs := (i₀, ⟨0, hy⟩)
    have hpc : p ∈ closedCell segs c :=
      ⟨hi₀, by rw [hy0], by rw [hy0]; exact (yAt_lt_yAt Nat.zero_lt_one (by omega)).le⟩
    exact (reachable_of_closedCell_mem hval hx hy hp hpc).trans
      (show (gridGraph segs).Adj (some c) none from
        ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, hh_false 0 hy0⟩)))⟩).reachable
  · let c : GridCell segs := (i₀, ⟨yCount segs - 1, by omega⟩)
    have hsucc : c.2.1 + 1 = yCount segs := by dsimp [c]; omega
    have hlt : yAt segs c.2.1 < yAt segs (c.2.1 + 1) := (cell_bounds_lt c).2
    have hle : yAt segs c.2.1 ≤ yAt segs (yCount segs) := by
      have h' := hlt.le; rwa [hsucc] at h'
    have hpc : p ∈ closedCell segs c :=
      ⟨hi₀, by rw [hyq]; exact hle, by rw [hyq, hsucc]⟩
    exact (reachable_of_closedCell_mem hval hx hy hp hpc).trans
      (show (gridGraph segs).Adj (some c) none from
        ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inr ⟨hsucc, hh_false (yCount segs) hyq⟩)))⟩).reachable

/-- Local constancy of the Hanan-grid component map on `(arrangement segs)ᶜ`. -/
theorem exists_open_box_subset_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {p : ℝ × ℝ} (hp : p ∉ arrangement segs) :
    ∃ δ : ℝ, 0 < δ ∧
      Set.Ioo (p.1 - δ) (p.1 + δ) ×ˢ Set.Ioo (p.2 - δ) (p.2 + δ) ⊆
        compRegion segs hx hy
          ((gridGraph segs).connectedComponentMk (gridAnchor segs hx hy p)) := by
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp (isOpen_compl_arrangement segs) p hp
  let xDists : List ℝ := (xCoords segs).filterMap fun (z : ℤ) =>
    if (z : ℝ) = p.1 then none else some |(z : ℝ) - p.1|
  let yDists : List ℝ := (yCoords segs).filterMap fun (z : ℤ) =>
    if (z : ℝ) = p.2 then none else some |(z : ℝ) - p.2|
  let allDists : List ℝ := ε :: (1 / 4 : ℝ) :: (xDists ++ yDists)
  have hall_pos : ∀ d ∈ allDists, 0 < d := by
    intro d hd
    simp only [allDists, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | rfl | hd | hd
    · exact hεpos
    · norm_num
    · simp only [xDists, List.mem_filterMap] at hd
      obtain ⟨z, -, hz⟩ := hd
      split_ifs at hz with hzp
      cases hz; exact abs_pos.mpr (sub_ne_zero.mpr hzp)
    · simp only [yDists, List.mem_filterMap] at hd
      obtain ⟨z, -, hz⟩ := hd
      split_ifs at hz with hzp
      cases hz; exact abs_pos.mpr (sub_ne_zero.mpr hzp)
  let δ : ℝ := (allDists.foldr min (1 : ℝ)) / 2
  have hfold_pos : 0 < allDists.foldr min (1 : ℝ) := by
    have hgen : ∀ l : List ℝ, (∀ d ∈ l, 0 < d) → 0 < l.foldr min (1 : ℝ) := by
      intro l hl; induction l with
      | nil => norm_num
      | cons a l ih =>
        exact lt_min (hl a List.mem_cons_self) (ih fun d hd => hl d (List.mem_cons_of_mem a hd))
    exact hgen allDists hall_pos
  have hfold_le : ∀ d ∈ allDists, allDists.foldr min (1 : ℝ) ≤ d := by
    have hgen : ∀ l : List ℝ, ∀ d ∈ l, l.foldr min (1 : ℝ) ≤ d := by
      intro l; induction l with
      | nil => intro _ hd; simp at hd
      | cons a l ih =>
        intro d hd; rcases List.mem_cons.mp hd with rfl | hd
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih d hd)
    exact hgen allDists
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hδlt_ε : δ < ε := by have := hfold_le ε (by simp [allDists]); dsimp [δ]; linarith
  have hδlt_x : ∀ k < (xCoords segs).length, xAt segs k ≠ p.1 → δ < |xAt segs k - p.1| := by
    intro k hk hne
    have hmem : xInt segs k ∈ xCoords segs := by
      unfold xInt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hin : |xAt segs k - p.1| ∈ allDists := by
      simp only [allDists, List.mem_cons, List.mem_append, xDists, List.mem_filterMap]
      right; right; left; exact ⟨xInt segs k, hmem, by simp only [hne, ↓reduceIte]⟩
    have := hfold_le _ hin; dsimp [δ]; linarith
  have hδlt_y : ∀ k < (yCoords segs).length, yAt segs k ≠ p.2 → δ < |yAt segs k - p.2| := by
    intro k hk hne
    have hmem : yInt segs k ∈ yCoords segs := by
      unfold yInt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hin : |yAt segs k - p.2| ∈ allDists := by
      simp only [allDists, List.mem_cons, List.mem_append, yDists, List.mem_filterMap]
      right; right; right; exact ⟨yInt segs k, hmem, by simp only [hne, ↓reduceIte]⟩
    have := hfold_le _ hin; dsimp [δ]; linarith
  refine ⟨δ, hδpos, ?_⟩
  intro q hq
  have hq_compl : q ∉ arrangement segs := by
    apply hεball; rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2]
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.2.1, hq.2.2]
  refine ⟨hq_compl, SimpleGraph.ConnectedComponent.eq.mpr ?_⟩
  have hno_x : ∀ k < (xCoords segs).length,
      (q.1 < xAt segs k → p.1 ≤ xAt segs k) ∧ (xAt segs k < q.1 → xAt segs k ≤ p.1) ∧
      (xAt segs k ≤ q.1 → xAt segs k ≤ p.1) ∧ (q.1 ≤ xAt segs k → p.1 ≤ xAt segs k) := by
    intro k hk
    have h1 : q.1 ≤ xAt segs k → p.1 ≤ xAt segs k := fun hle => by
      by_contra hlt; push Not at hlt
      have := hδlt_x k hk (ne_of_lt hlt); rw [abs_of_neg (sub_neg.mpr hlt)] at this
      linarith [hq.1.1]
    have h2 : xAt segs k ≤ q.1 → xAt segs k ≤ p.1 := fun hle => by
      by_contra hlt; push Not at hlt
      have := hδlt_x k hk (ne_of_gt hlt); rw [abs_of_pos (sub_pos.mpr hlt)] at this
      linarith [hq.1.2]
    exact ⟨fun h => h1 h.le, fun h => h2 h.le, h2, h1⟩
  have hno_y : ∀ k < (yCoords segs).length,
      (q.2 < yAt segs k → p.2 ≤ yAt segs k) ∧ (yAt segs k < q.2 → yAt segs k ≤ p.2) ∧
      (yAt segs k ≤ q.2 → yAt segs k ≤ p.2) ∧ (q.2 ≤ yAt segs k → p.2 ≤ yAt segs k) := by
    intro k hk
    have h1 : q.2 ≤ yAt segs k → p.2 ≤ yAt segs k := fun hle => by
      by_contra hlt; push Not at hlt
      have := hδlt_y k hk (ne_of_lt hlt); rw [abs_of_neg (sub_neg.mpr hlt)] at this
      linarith [hq.2.1]
    have h2 : yAt segs k ≤ q.2 → yAt segs k ≤ p.2 := fun hle => by
      by_contra hlt; push Not at hlt
      have := hδlt_y k hk (ne_of_gt hlt); rw [abs_of_pos (sub_pos.mpr hlt)] at this
      linarith [hq.2.2]
    exact ⟨fun h => h1 h.le, fun h => h2 h.le, h2, h1⟩
  by_cases hqext : q ∈ exteriorRegion segs
  · rw [gridAnchor_of_mem_exterior hx hy hqext]
    by_cases hpext : p ∈ exteriorRegion segs
    · rw [gridAnchor_of_mem_exterior hx hy hpext]
    · have hpbox : p ∈ Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
          Set.Icc (yAt segs 0) (yAt segs (yCount segs)) := by
        simp only [exteriorRegion, Set.mem_ofPred_eq, not_or, not_lt] at hpext
        exact ⟨⟨hpext.1, hpext.2.1⟩, ⟨hpext.2.2.1, hpext.2.2.2⟩⟩
      have hpbdy : p.1 = xAt segs 0 ∨ p.1 = xAt segs (xCount segs) ∨
          p.2 = yAt segs 0 ∨ p.2 = yAt segs (yCount segs) := by
        rcases hqext with h | h | h | h
        · exact Or.inl (le_antisymm ((hno_x 0 (by omega)).1 h) hpbox.1.1)
        · exact Or.inr (Or.inl (le_antisymm hpbox.1.2 ((hno_x (xCount segs) (by omega)).2.1 h)))
        · exact Or.inr (Or.inr (Or.inl (le_antisymm ((hno_y 0 (by omega)).1 h) hpbox.2.1)))
        · exact Or.inr (Or.inr (Or.inr
            (le_antisymm hpbox.2.2 ((hno_y (yCount segs) (by omega)).2.1 h))))
      exact (reachable_none_of_boundary_mem hval hx hy hp hpbox hpbdy).symm
  · have hqbox : q ∈ Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
        Set.Icc (yAt segs 0) (yAt segs (yCount segs)) := by
      simp only [exteriorRegion, Set.mem_ofPred_eq, not_or, not_lt] at hqext
      exact ⟨⟨hqext.1, hqext.2.1⟩, ⟨hqext.2.2.1, hqext.2.2.2⟩⟩
    have hqanch : gridAnchor segs hx hy q = some (colIdx segs hx q.1, rowIdx segs hy q.2) := by
      classical simp [gridAnchor, hqext]
    rw [hqanch]
    set cq : GridCell segs := (colIdx segs hx q.1, rowIdx segs hy q.2)
    have hcqx := colIdx_spec hx hqbox.1.1 hqbox.1.2
    have hcqy := rowIdx_spec hy hqbox.2.1 hqbox.2.2
    have hpcq : p ∈ closedCell segs cq :=
      ⟨⟨(hno_x cq.1.1 (by omega)).2.2.1 hcqx.1, (hno_x (cq.1.1 + 1) (by omega)).2.2.2 hcqx.2⟩,
       ⟨(hno_y cq.2.1 (by omega)).2.2.1 hcqy.1, (hno_y (cq.2.1 + 1) (by omega)).2.2.2 hcqy.2⟩⟩
    exact (reachable_of_closedCell_mem hval hx hy hp hpcq).symm

/-- Every `compRegion segs hx hy C` is open in `ℝ × ℝ`. -/
theorem isOpen_compRegion {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    (hx : 0 < xCount segs) (hy : 0 < yCount segs) (C : (gridGraph segs).ConnectedComponent) :
    IsOpen (compRegion segs hx hy C) := by
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨δ, hδ, hsub⟩ := exists_open_box_subset_compRegion hval hx hy hp.1
  rw [hp.2] at hsub
  exact ⟨Set.Ioo (p.1 - δ) (p.1 + δ) ×ˢ Set.Ioo (p.2 - δ) (p.2 + δ), hsub,
    isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

private noncomputable def anchorRep (segs : SubdivisionInput) (u : Option (GridCell segs)) :
    ℝ × ℝ :=
  match u with
  | none => (xAt segs 0 - 1, yAt segs 0 - 1)
  | some c => cellCenter segs c

private theorem anchorRep_mem_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    (u : Option (GridCell segs)) :
    anchorRep segs u ∈ compRegion segs hx hy ((gridGraph segs).connectedComponentMk u) := by
  have hxpos : 0 < (xCoords segs).length := by have := xCoords_len_eq hx; omega
  have hypos : 0 < (yCoords segs).length := by have := yCoords_len_eq hy; omega
  cases u with
  | none =>
    have hext : anchorRep segs none ∈ exteriorRegion segs := Or.inl (by dsimp [anchorRep]; linarith)
    exact ⟨Set.disjoint_left.mp (exteriorRegion_disjoint_arrangement hxpos hypos) hext,
      by rw [gridAnchor_of_mem_exterior hx hy hext]⟩
  | some c =>
    have hc := cellCenter_mem_openCell c
    dsimp [anchorRep]
    exact ⟨Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hc,
      by rw [gridAnchor_of_mem_openCell hx hy hc]⟩

private theorem joinedIn_of_segment {S : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (hsub : _root_.segment ℝ a b ⊆ S) : JoinedIn S a b :=
  ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn
    a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) |>.mono hsub

private theorem convex_mid_mem_Ioo {l r m a b : ℝ} (hlr : l < r) (hm : m ∈ Set.Icc l r)
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * ((l + r) / 2) + b * m ∈ Set.Ioo l r := by
  have hlo : a * ((l + r) / 2) + b * m - l = a * ((r - l) / 2) + b * (m - l) := by
    calc a * ((l + r) / 2) + b * m - l = a * ((l + r) / 2) + b * m - (a + b) * l := by
          rw [hab, one_mul]
      _ = a * ((r - l) / 2) + b * (m - l) := by ring
  have hhi : r - (a * ((l + r) / 2) + b * m) = a * ((r - l) / 2) + b * (r - m) := by
    calc r - (a * ((l + r) / 2) + b * m) = (a + b) * r - (a * ((l + r) / 2) + b * m) := by
          rw [hab, one_mul]
      _ = a * ((r - l) / 2) + b * (r - m) := by ring
  have hpos : 0 < a * ((r - l) / 2) := mul_pos ha (by linarith)
  exact ⟨by linarith [mul_nonneg hb (sub_nonneg.mpr hm.1)],
    by linarith [mul_nonneg hb (sub_nonneg.mpr hm.2)]⟩

private theorem segment_cellCenter_to_closedCell {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    (c : GridCell segs) {m : ℝ × ℝ} (hmc : m ∈ closedCell segs c)
    (hmreg : m ∈ compRegion segs hx hy ((gridGraph segs).connectedComponentMk (some c))) :
    _root_.segment ℝ (cellCenter segs c) m ⊆
      compRegion segs hx hy ((gridGraph segs).connectedComponentMk (some c)) := by
  intro q hq
  by_cases hqm : q = m
  · exact hqm ▸ hmreg
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
    have ha0 : 0 < a := by
      by_contra ha'; push Not at ha'
      exact hqm (by simp [le_antisymm ha' ha, show b = 1 by linarith])
    obtain ⟨hxb, hyb⟩ := cell_bounds_lt c
    have hqopen : a • cellCenter segs c + b • m ∈ openCell segs c := by
      simp only [openCell, Set.mem_prod, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cellCenter]
      exact ⟨convex_mid_mem_Ioo hxb hmc.1 ha0 hb hab, convex_mid_mem_Ioo hyb hmc.2 ha0 hb hab⟩
    exact ⟨Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hqopen,
      by rw [gridAnchor_of_mem_openCell hx hy hqopen]⟩

private theorem joinedIn_compRegion_of_step {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {u v : Option (GridCell segs)} (hstep : gridStep segs u v) :
    JoinedIn (compRegion segs hx hy ((gridGraph segs).connectedComponentMk u))
      (anchorRep segs u) (anchorRep segs v) := by
  have hxlen := xCoords_len_eq hx; have hylen := yCoords_len_eq hy
  have hxpos : 0 < (xCoords segs).length := by omega
  have hypos : 0 < (yCoords segs).length := by omega
  have hext_sub : exteriorRegion segs ⊆
      compRegion segs hx hy ((gridGraph segs).connectedComponentMk none) :=
    fun p hp => ⟨Set.disjoint_left.mp (exteriorRegion_disjoint_arrangement hxpos hypos) hp,
      by rw [gridAnchor_of_mem_exterior hx hy hp]⟩
  cases u with
  | none => exact False.elim hstep
  | some c =>
    rcases c with ⟨i, j⟩
    obtain ⟨hxb, hyb⟩ := cell_bounds_lt (segs := segs) (i, j)
    cases v with
    | some c' =>
      rcases c' with ⟨i', j'⟩
      obtain ⟨hxb', hyb'⟩ := cell_bounds_lt (segs := segs) (i', j')
      have hCeq : (gridGraph segs).connectedComponentMk (some (i, j)) =
          (gridGraph segs).connectedComponentMk (some (i', j')) := by
        apply SimpleGraph.ConnectedComponent.eq.mpr
        by_cases heq : (some (i, j) : Option (GridCell segs)) = some (i', j')
        · rw [heq]
        · exact (show (gridGraph segs).Adj (some (i, j)) (some (i', j')) from
            ⟨heq, Or.inl hstep⟩).reachable
      rcases hstep with ⟨hi', rfl, hw⟩ | ⟨hj', rfl, hw⟩
      · let m : ℝ × ℝ := (xAt segs (i.1 + 1), (yAt segs j'.1 + yAt segs (j'.1 + 1)) / 2)
        have hm_y : m.2 ∈ Set.Ioo (yAt segs j'.1) (yAt segs (j'.1 + 1)) :=
          ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        have hm_compl : m ∉ arrangement segs := by
          rw [mem_arrangement_on_vEdge hval (fin_y_succ_lt j') hm_y, hw]; simp
        have hmc1 : m ∈ closedCell segs (i, j') := ⟨⟨hxb.le, le_rfl⟩, hm_y.1.le, hm_y.2.le⟩
        have hmc2 : m ∈ closedCell segs (i', j') :=
          ⟨⟨by dsimp only [m]; rw [hi'], by dsimp only [m]; rw [← hi']; exact hxb'.le⟩,
            hm_y.1.le, hm_y.2.le⟩
        have hm_reg : m ∈ compRegion segs hx hy
            ((gridGraph segs).connectedComponentMk (some (i, j'))) :=
          ⟨hm_compl, SimpleGraph.ConnectedComponent.eq.mpr
            (reachable_of_closedCell_mem hval hx hy hm_compl hmc1)⟩
        exact (joinedIn_of_segment
            (segment_cellCenter_to_closedCell hval hx hy (i, j') hmc1 hm_reg)).trans
          (hCeq ▸ (joinedIn_of_segment
            (segment_cellCenter_to_closedCell hval hx hy (i', j') hmc2 (hCeq ▸ hm_reg))).symm)
      · let m : ℝ × ℝ := ((xAt segs i'.1 + xAt segs (i'.1 + 1)) / 2, yAt segs (j.1 + 1))
        have hm_x : m.1 ∈ Set.Ioo (xAt segs i'.1) (xAt segs (i'.1 + 1)) :=
          ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        have hm_compl : m ∉ arrangement segs := by
          rw [mem_arrangement_on_hEdge hval (fin_x_succ_lt i') hm_x, hw]; simp
        have hmc1 : m ∈ closedCell segs (i', j) := ⟨⟨hm_x.1.le, hm_x.2.le⟩, hyb.le, le_rfl⟩
        have hmc2 : m ∈ closedCell segs (i', j') :=
          ⟨⟨hm_x.1.le, hm_x.2.le⟩, by dsimp only [m]; rw [hj'],
            by dsimp only [m]; rw [← hj']; exact hyb'.le⟩
        have hm_reg : m ∈ compRegion segs hx hy
            ((gridGraph segs).connectedComponentMk (some (i', j))) :=
          ⟨hm_compl, SimpleGraph.ConnectedComponent.eq.mpr
            (reachable_of_closedCell_mem hval hx hy hm_compl hmc1)⟩
        exact (joinedIn_of_segment
            (segment_cellCenter_to_closedCell hval hx hy (i', j) hmc1 hm_reg)).trans
          (hCeq ▸ (joinedIn_of_segment
            (segment_cellCenter_to_closedCell hval hx hy (i', j') hmc2 (hCeq ▸ hm_reg))).symm)
    | none =>
      have hCeq : (gridGraph segs).connectedComponentMk (some (i, j)) =
          (gridGraph segs).connectedComponentMk none :=
        SimpleGraph.ConnectedComponent.eq.mpr
          (show (gridGraph segs).Adj (some (i, j)) none from ⟨by simp, Or.inl hstep⟩).reachable
      have hext_via : ∀ (m out : ℝ × ℝ), m ∈ closedCell segs (i, j) →
          m ∉ arrangement segs → out ∈ exteriorRegion segs →
          (∀ q ∈ _root_.segment ℝ m out, q = m ∨ q ∈ exteriorRegion segs) →
          JoinedIn (compRegion segs hx hy ((gridGraph segs).connectedComponentMk (some (i, j))))
            (cellCenter segs (i, j)) (anchorRep segs none) := by
        intro m out hmc hm_compl hout hseg_out
        have hm_reg : m ∈ compRegion segs hx hy
            ((gridGraph segs).connectedComponentMk (some (i, j))) :=
          ⟨hm_compl, SimpleGraph.ConnectedComponent.eq.mpr
            (reachable_of_closedCell_mem hval hx hy hm_compl hmc)⟩
        have h1 := joinedIn_of_segment
          (segment_cellCenter_to_closedCell hval hx hy (i, j) hmc hm_reg)
        have h2 : JoinedIn (compRegion segs hx hy
            ((gridGraph segs).connectedComponentMk (some (i, j)))) m out :=
          joinedIn_of_segment fun q hq => by
            rcases hseg_out q hq with rfl | hqe
            · exact hm_reg
            · rw [hCeq]; exact hext_sub hqe
        have h3 : JoinedIn (compRegion segs hx hy
            ((gridGraph segs).connectedComponentMk (some (i, j)))) out (anchorRep segs none) := by
          rw [hCeq]
          exact ((isPathConnected_exteriorRegion segs).joinedIn out hout (anchorRep segs none)
            (Or.inl (by dsimp [anchorRep]; linarith))).mono hext_sub
        exact (h1.trans h2).trans h3
      have hseg_ray : ∀ (m out : ℝ × ℝ) (P : ℝ × ℝ → Prop),
          (∀ a b : ℝ, 0 ≤ a → 0 < b → a + b = 1 → P (a • m + b • out)) →
          ∀ q ∈ _root_.segment ℝ m out, q = m ∨ P q := by
        intro m out P hP q hq
        by_cases hqm : q = m; · exact Or.inl hqm
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
        have hb0 : 0 < b := by
          by_contra hb'; push Not at hb'
          exact hqm (by simp [le_antisymm hb' hb, show a = 1 by linarith])
        exact Or.inr (hP a b ha hb0 hab)
      rcases hstep with ⟨hi0, hw⟩ | ⟨hip, hw⟩ | ⟨hj0, hw⟩ | ⟨hjq, hw⟩
      · let m : ℝ × ℝ := (xAt segs 0, (yAt segs j.1 + yAt segs (j.1 + 1)) / 2)
        have hm_y : m.2 ∈ Set.Ioo (yAt segs j.1) (yAt segs (j.1 + 1)) :=
          ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        exact hext_via m (xAt segs 0 - 1, m.2)
          ⟨⟨by dsimp only [m]; rw [hi0], by dsimp only [m]; rw [← hi0]; exact hxb.le⟩,
            hm_y.1.le, hm_y.2.le⟩
          (by rw [mem_arrangement_on_vEdge hval (fin_y_succ_lt j) hm_y, hw]; simp)
          (Or.inl (by linarith))
          (hseg_ray _ _ _ fun a b _ hb0 hab => Or.inl (by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, m]
            have hlin : a * xAt segs 0 + b * (xAt segs 0 - 1) = (a + b) * xAt segs 0 - b := by ring
            rw [hlin, hab]; linarith))
      · let m : ℝ × ℝ := (xAt segs (xCount segs), (yAt segs j.1 + yAt segs (j.1 + 1)) / 2)
        have hm_y : m.2 ∈ Set.Ioo (yAt segs j.1) (yAt segs (j.1 + 1)) :=
          ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        have hle : xAt segs i.1 ≤ xAt segs (xCount segs) := by
          have h' := hxb.le; rwa [hip] at h'
        exact hext_via m (xAt segs (xCount segs) + 1, m.2)
          ⟨⟨hle, by dsimp only [m]; rw [hip]⟩, hm_y.1.le, hm_y.2.le⟩
          (by rw [mem_arrangement_on_vEdge hval (fin_y_succ_lt j) hm_y, hw]; simp)
          (Or.inr (Or.inl (by linarith)))
          (hseg_ray _ _ _ fun a b _ hb0 hab => Or.inr (Or.inl (by
            simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, m]
            have hlin : a * xAt segs (xCount segs) + b * (xAt segs (xCount segs) + 1) =
                (a + b) * xAt segs (xCount segs) + b := by ring
            rw [hlin, hab]; linarith)))
      · let m : ℝ × ℝ := ((xAt segs i.1 + xAt segs (i.1 + 1)) / 2, yAt segs 0)
        have hm_x : m.1 ∈ Set.Ioo (xAt segs i.1) (xAt segs (i.1 + 1)) :=
          ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        exact hext_via m (m.1, yAt segs 0 - 1)
          ⟨⟨hm_x.1.le, hm_x.2.le⟩, by dsimp only [m]; rw [hj0],
            by dsimp only [m]; rw [← hj0]; exact hyb.le⟩
          (by rw [mem_arrangement_on_hEdge hval (fin_x_succ_lt i) hm_x, hw]; simp)
          (Or.inr (Or.inr (Or.inl (by linarith))))
          (hseg_ray _ _ _ fun a b _ hb0 hab => Or.inr (Or.inr (Or.inl (by
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, m]
            have hlin : a * yAt segs 0 + b * (yAt segs 0 - 1) = (a + b) * yAt segs 0 - b := by ring
            rw [hlin, hab]; linarith))))
      · let m : ℝ × ℝ := ((xAt segs i.1 + xAt segs (i.1 + 1)) / 2, yAt segs (yCount segs))
        have hm_x : m.1 ∈ Set.Ioo (xAt segs i.1) (xAt segs (i.1 + 1)) :=
          ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        have hle : yAt segs j.1 ≤ yAt segs (yCount segs) := by
          have h' := hyb.le; rwa [hjq] at h'
        exact hext_via m (m.1, yAt segs (yCount segs) + 1)
          ⟨⟨hm_x.1.le, hm_x.2.le⟩, hle, by dsimp only [m]; rw [hjq]⟩
          (by rw [mem_arrangement_on_hEdge hval (fin_x_succ_lt i) hm_x, hw]; simp)
          (Or.inr (Or.inr (Or.inr (by linarith))))
          (hseg_ray _ _ _ fun a b _ hb0 hab => Or.inr (Or.inr (Or.inr (by
            simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, m]
            have hlin : a * yAt segs (yCount segs) + b * (yAt segs (yCount segs) + 1) =
                (a + b) * yAt segs (yCount segs) + b := by ring
            rw [hlin, hab]; linarith))))

private theorem joinedIn_compRegion_of_reachable {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {u v : Option (GridCell segs)} (hr : (gridGraph segs).Reachable u v) :
    JoinedIn (compRegion segs hx hy ((gridGraph segs).connectedComponentMk u))
      (anchorRep segs u) (anchorRep segs v) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact JoinedIn.refl (anchorRep_mem_compRegion hval hx hy _)
  | @cons a b d hab _ ih =>
    have hCeq : (gridGraph segs).connectedComponentMk a =
        (gridGraph segs).connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.eq.mpr hab.reachable
    have hstep_ab : JoinedIn (compRegion segs hx hy ((gridGraph segs).connectedComponentMk a))
        (anchorRep segs a) (anchorRep segs b) := by
      rcases hab.2 with h1 | h2
      · exact joinedIn_compRegion_of_step hval hx hy h1
      · rw [hCeq]; exact (joinedIn_compRegion_of_step hval hx hy h2).symm
    exact hstep_ab.trans (hCeq ▸ ih)

/-- Every `compRegion segs hx hy C` is path-connected (hence connected). -/
theorem isPathConnected_compRegion {segs : SubdivisionInput} (hval : IsValidSubdivision segs)
    (hx : 0 < xCount segs) (hy : 0 < yCount segs) (C : (gridGraph segs).ConnectedComponent) :
    IsPathConnected (compRegion segs hx hy C) := by
  have hxpos : 0 < (xCoords segs).length := by have := xCoords_len_eq hx; omega
  have hypos : 0 < (yCoords segs).length := by have := yCoords_len_eq hy; omega
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  have hC₀ : (gridGraph segs).connectedComponentMk u₀ = C := (C.mem_supp_iff u₀).mp hu₀
  refine ⟨anchorRep segs u₀, hC₀ ▸ anchorRep_mem_compRegion hval hx hy u₀, ?_⟩
  intro p hp
  have hreach : (gridGraph segs).Reachable u₀ (gridAnchor segs hx hy p) :=
    SimpleGraph.ConnectedComponent.exact (hC₀.trans hp.2.symm)
  have hjoin1 : JoinedIn (compRegion segs hx hy C)
      (anchorRep segs u₀) (anchorRep segs (gridAnchor segs hx hy p)) :=
    hC₀ ▸ joinedIn_compRegion_of_reachable hval hx hy hreach
  have hjoin2 : JoinedIn (compRegion segs hx hy C)
      (anchorRep segs (gridAnchor segs hx hy p)) p := by
    by_cases hpext : p ∈ exteriorRegion segs
    · rw [gridAnchor_of_mem_exterior hx hy hpext]
      have hCnone : (gridGraph segs).connectedComponentMk none = C := by
        rw [← gridAnchor_of_mem_exterior hx hy hpext]; exact hp.2
      have hext_sub : exteriorRegion segs ⊆ compRegion segs hx hy C := fun q hq =>
        ⟨Set.disjoint_left.mp (exteriorRegion_disjoint_arrangement hxpos hypos) hq,
          by rw [gridAnchor_of_mem_exterior hx hy hq, hCnone]⟩
      exact ((isPathConnected_exteriorRegion segs).joinedIn (anchorRep segs none)
        (Or.inl (by dsimp [anchorRep]; linarith)) p hpext).mono hext_sub
    · have hpbox : p ∈ Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
          Set.Icc (yAt segs 0) (yAt segs (yCount segs)) := by
        simp only [exteriorRegion, Set.mem_ofPred_eq, not_or, not_lt] at hpext
        exact ⟨⟨hpext.1, hpext.2.1⟩, ⟨hpext.2.2.1, hpext.2.2.2⟩⟩
      have hanch : gridAnchor segs hx hy p = some (colIdx segs hx p.1, rowIdx segs hy p.2) := by
        classical simp [gridAnchor, hpext]
      rw [hanch]
      set c : GridCell segs := (colIdx segs hx p.1, rowIdx segs hy p.2)
      have hpc : p ∈ closedCell segs c :=
        ⟨colIdx_spec hx hpbox.1.1 hpbox.1.2, rowIdx_spec hy hpbox.2.1 hpbox.2.2⟩
      have hCeq : (gridGraph segs).connectedComponentMk (some c) = C := by
        rw [← hanch]; exact hp.2
      exact hCeq ▸ joinedIn_of_segment
        (segment_cellCenter_to_closedCell hval hx hy c hpc (hCeq ▸ hp))
  exact hjoin1.trans hjoin2

/-! ### 5. Exact Characterization of Bounded Faces and Their Closures -/

private theorem connectedComponentIn_eq_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {p : ℝ × ℝ} (hp : p ∉ arrangement segs) :
    connectedComponentIn (arrangement segs)ᶜ p =
      compRegion segs hx hy ((gridGraph segs).connectedComponentMk (gridAnchor segs hx hy p)) := by
  set C := (gridGraph segs).connectedComponentMk (gridAnchor segs hx hy p)
  have hsub : compRegion segs hx hy C ⊆ (arrangement segs)ᶜ := fun _ h => h.1
  have hle : compRegion segs hx hy C ⊆ connectedComponentIn (arrangement segs)ᶜ p :=
    (isPathConnected_compRegion hval hx hy C).isConnected.isPreconnected.subset_connectedComponentIn
      ⟨hp, rfl⟩ hsub
  refine Set.Subset.antisymm ?_ hle
  have hother_open : IsOpen (⋃ C' ≠ C, compRegion segs hx hy C') :=
    isOpen_iUnion fun C' => isOpen_iUnion fun _ => isOpen_compRegion hval hx hy C'
  have hdisj : Disjoint (compRegion segs hx hy C) (⋃ C' ≠ C, compRegion segs hx hy C') := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    simp only [Set.mem_iUnion, exists_prop] at hz2
    obtain ⟨C', hne, hz2⟩ := hz2
    exact hne (hz2.2.symm.trans hz1.2)
  have hcov : connectedComponentIn (arrangement segs)ᶜ p ⊆
      compRegion segs hx hy C ∪ ⋃ C' ≠ C, compRegion segs hx hy C' := by
    intro z hz
    have hz' : z ∉ arrangement segs := connectedComponentIn_subset _ _ hz
    by_cases hEq : (gridGraph segs).connectedComponentMk (gridAnchor segs hx hy z) = C
    · exact Or.inl ⟨hz', hEq⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, hEq, hz', rfl⟩)
  rcases isPreconnected_connectedComponentIn.subset_or_subset
      (isOpen_compRegion hval hx hy C) hother_open hdisj hcov with h | h
  · exact h
  · exfalso
    exact Set.disjoint_left.mp hdisj ⟨hp, rfl⟩ (h (mem_connectedComponentIn hp))

/-- Exact characterization of `boundedOpenFaces segs` in the nondegenerate case: they are precisely
the regions `compRegion segs hx hy C` for connected components `C ≠ connectedComponentMk none` of
`gridGraph segs`. -/
theorem boundedOpenFaces_eq_image_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs) :
    boundedOpenFaces segs =
      compRegion segs hx hy '' {C | C ≠ (gridGraph segs).connectedComponentMk none} := by
  have hxpos : 0 < (xCoords segs).length := by have := xCoords_len_eq hx; omega
  have hypos : 0 < (yCoords segs).length := by have := yCoords_len_eq hy; omega
  have hnone_unbdd : ¬ Bornology.IsBounded
      (compRegion segs hx hy ((gridGraph segs).connectedComponentMk none)) := by
    intro hbdd
    apply not_isBounded_exteriorRegion segs
    refine hbdd.subset fun p hp => ?_
    exact ⟨Set.disjoint_left.mp (exteriorRegion_disjoint_arrangement hxpos hypos) hp,
      by rw [gridAnchor_of_mem_exterior hx hy hp]⟩
  have hne_bdd : ∀ C, C ≠ (gridGraph segs).connectedComponentMk none →
      Bornology.IsBounded (compRegion segs hx hy C) := by
    intro C hne
    refine ((Metric.isBounded_Icc (xAt segs 0) (xAt segs (xCount segs))).prod
      (Metric.isBounded_Icc (yAt segs 0) (yAt segs (yCount segs)))).subset ?_
    intro p hp
    by_contra hnot
    have hpext : p ∈ exteriorRegion segs := by
      simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with (h | h) | (h | h) <;>
        first | exact Or.inl h | exact Or.inr (Or.inl h)
              | exact Or.inr (Or.inr (Or.inl h)) | exact Or.inr (Or.inr (Or.inr h))
    have hEq := hp.2; rw [gridAnchor_of_mem_exterior hx hy hpext] at hEq; exact hne hEq.symm
  ext U
  constructor
  · rintro ⟨x, hx', rfl, hbdd⟩
    rw [connectedComponentIn_eq_compRegion hval hx hy hx'] at hbdd ⊢
    refine ⟨(gridGraph segs).connectedComponentMk (gridAnchor segs hx hy x), ?_, rfl⟩
    intro heq; rw [heq] at hbdd; exact hnone_unbdd hbdd
  · rintro ⟨C, hne, rfl⟩
    obtain ⟨u, hu⟩ := C.nonempty_supp
    have hCu : (gridGraph segs).connectedComponentMk u = C := (C.mem_supp_iff u).mp hu
    have hrep := hCu ▸ anchorRep_mem_compRegion hval hx hy u
    refine ⟨anchorRep segs u, hrep.1, ?_, hne_bdd C hne⟩
    rw [connectedComponentIn_eq_compRegion hval hx hy hrep.1, hrep.2]

/-- Exact closed-cell union formula for every bounded face `closure (compRegion segs hx hy C)`. -/
theorem closure_compRegion_eq_biUnion_closedCell {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hne : C ≠ (gridGraph segs).connectedComponentMk none) :
    closure (compRegion segs hx hy C) =
      ⋃ (c : GridCell segs) (_ : some c ∈ C.supp), closedCell segs c := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (⋃ (c : GridCell segs) (_ : some c ∈ C.supp), closedCell segs c) :=
      isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
        isClosed_Icc.prod isClosed_Icc
    refine closure_minimal ?_ hclosed
    intro p hp
    have hpnotext : p ∉ exteriorRegion segs := fun hext => by
      have := hp.2; rw [gridAnchor_of_mem_exterior hx hy hext] at this; exact hne this.symm
    have hpbox : p ∈ Set.Icc (xAt segs 0) (xAt segs (xCount segs)) ×ˢ
        Set.Icc (yAt segs 0) (yAt segs (yCount segs)) := by
      simp only [exteriorRegion, Set.mem_ofPred_eq, not_or, not_lt] at hpnotext
      exact ⟨⟨hpnotext.1, hpnotext.2.1⟩, ⟨hpnotext.2.2.1, hpnotext.2.2.2⟩⟩
    have hanch : gridAnchor segs hx hy p = some (colIdx segs hx p.1, rowIdx segs hy p.2) := by
      classical simp [gridAnchor, hpnotext]
    set c : GridCell segs := (colIdx segs hx p.1, rowIdx segs hy p.2)
    refine Set.mem_iUnion₂.mpr ⟨c, ?_, colIdx_spec hx hpbox.1.1 hpbox.1.2,
      rowIdx_spec hy hpbox.2.1 hpbox.2.2⟩
    rw [C.mem_supp_iff, ← hanch]; exact hp.2
  · intro p hp
    simp only [Set.mem_iUnion, exists_prop] at hp
    obtain ⟨c, hc, hpc⟩ := hp
    rw [← closure_openCell] at hpc
    have hsub : openCell segs c ⊆ compRegion segs hx hy C := fun q hq =>
      ⟨Set.disjoint_left.mp (openCell_disjoint_arrangement hval c) hq,
        by rw [gridAnchor_of_mem_openCell hx hy hq]; exact (C.mem_supp_iff (some c)).mp hc⟩
    exact closure_mono hsub hpc

end Papers.arxiv_1809_07214
