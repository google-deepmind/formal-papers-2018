module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Baswana, Shiv Kumar Gupta, Ayush
   Tulsyan, "Fault Tolerant and Fully Dynamic DFS in Undirected Graphs: Simple Yet Efficient",
   arXiv:1810.01726, https://arxiv.org/abs/1810.01726. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01726.HeavyFirstDfn
public import Papers.arxiv_1810_01726.FractionalCascading
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Ancestor Adjacency Data Structure `D`, Query `Q`, and Fractionally Cascaded `D`

This module formalizes Section 4.1.1 (Remark `main.tex:258-260`, Definition `def:D` at
`main.tex:268-271`, Theorem `thm:D` at `main.tex:276-279`) and the fractionally cascaded
descendant batch query (`main.tex:305-316`, fault-skipping scan `main.tex:386`) of
`arXiv:1810.01726`.

## Main definitions

- `Papers.arxiv_1810_01726.IsPathQueryAnswer`: exact specification of query `Q(u, (p_s, p_e))`
  (`main.tex:241-247`) returning the neighbor of `u` on `path(p_s, p_e)` closest to `p_e`.
- `Papers.arxiv_1810_01726.IsRangeScanAnswer`: specification of fault-aware extremal range scan.
- `Papers.arxiv_1810_01726.ancestorDfnArray`: **Definition `def:D`** (`main.tex:268-271`), the
  sorted array of `dfn` numbers of `T`-ancestors of `u` adjacent to `u` in `G`.
- `Papers.arxiv_1810_01726.buildAncestorArrays`: `O(m + n)` construction iterating in
  increasing `dfn` order (`main.tex:274-275`).
- `Papers.arxiv_1810_01726.scanValidFromIdx`: fault-aware range scan from a lower/upper bound
  index (`main.tex:386`), counting exact skipped disallowed entries.
- `Papers.arxiv_1810_01726.queryDSolid`, `Papers.arxiv_1810_01726.queryDGeneral`: `O(log n)`
  query answering on solid sub-paths and arbitrary ancestor-descendant paths.
- `Papers.arxiv_1810_01726.buildCascadedD`, `Papers.arxiv_1810_01726.queryDescendantBatch`:
  fractionally cascaded `D` and batch descendant query (`main.tex:305-316`).

## Main results

- `Papers.arxiv_1810_01726.untraversed_part_moving_down`,
  `Papers.arxiv_1810_01726.untraversed_part_moving_up`: **Remark (`main.tex:258-260`)**.
- `Papers.arxiv_1810_01726.sum_ancestorDfnArray_size`: exact `m`-word storage
  `∑ u, (D u).size = m` (`main.tex:278`).
- `Papers.arxiv_1810_01726.theorem_D`: **Theorem `thm:D`** (`main.tex:276-279`).
- `Papers.arxiv_1810_01726.queryDescendantBatch_spec`: correctness and
  `O(log m + #descendants + #skipped)` time bound for fractionally cascaded descendant queries.
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Remark (`main.tex:258-260`): Role of Untraversed Part of a Solid Path -/

section UntraversedRemark

variable {V : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree} {r : V}

/-- **Remark (`main.tex:258-260`), Case 1 (moving toward leaf)**: when entering solid sub-path
`path(lo, hi)` at `x` and traversing `path(x, hi)` downward, every vertex `w` in the untraversed
upper part `path(lo, treeParent x)` is a strict ancestor of every vertex `u ∈ path(x, hi)`. -/
theorem untraversed_part_moving_down (hld : HeavyLightDecomp hT r)
    {lo hi x : V} (hlo_hi : hT.IsAncestor r lo hi)
    (hsame : hld.pathTop lo = hld.pathTop hi)
    (hx : x ∈ (hT.uniquePath lo hi).support) (hne : x ≠ lo) :
    let px := hT.treeParent r x
    hT.IsAncestor r lo px ∧ hld.pathTop lo = hld.pathTop px ∧
      ∀ w ∈ (hT.uniquePath lo px).support, ∀ u ∈ (hT.uniquePath x hi).support,
        hT.IsAncestor r w u ∧ w ≠ u := by
  have hcat := hT.uniquePath_append_of_mem_support hlo_hi
  have hx_anc_hi : hT.IsAncestor r x hi := by
    rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]
    exact Or.inr hx
  have hlo_anc_x : hT.IsAncestor r lo x := by
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hlo_hi
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hx_anc_hi
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  have hx_ne_r : x ≠ r := by
    intro hxr; subst hxr; exact hne (hT.isAncestor_root_iff.mp hlo_anc_x).symm
  have hlo_px : hT.IsAncestor r lo (hT.treeParent r x) := by
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hx_ne_r).mp hlo_anc_x with hEq | h
    · exact (hne hEq.symm).elim
    · exact h
  have hpx_hi : hT.IsAncestor r (hT.treeParent r x) hi :=
    hT.isAncestor_trans (hT.treeParent_isAncestor hx_ne_r) hx_anc_hi
  have hsame_px : hld.pathTop lo = hld.pathTop (hT.treeParent r x) := by
    have htop := hT.isAncestor_trans (hld.pathTop_isAncestor_self lo) hlo_px
    rw [hsame] at htop ⊢
    exact (hld.pathTop_eq_of_isAncestor_of_pathTop_eq hpx_hi htop).symm
  refine ⟨hlo_px, hsame_px, fun w hw u hu ↦ ?_⟩
  have hcat_px := hT.uniquePath_append_of_mem_support hlo_px
  have hw_px : hT.IsAncestor r w (hT.treeParent r x) := by
    rw [IsTree.isAncestor_def, ← hcat_px, Walk.mem_support_append_iff]
    exact Or.inr hw
  have hcat_xhi := hT.uniquePath_append_of_mem_support hx_anc_hi
  have hu_hi : hT.IsAncestor r u hi := by
    rw [IsTree.isAncestor_def, ← hcat_xhi, Walk.mem_support_append_iff]
    exact Or.inr hu
  have hx_u : hT.IsAncestor r x u := by
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hx_anc_hi
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hu_hi
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  have hwu : hT.IsAncestor r w u :=
    hT.isAncestor_trans hw_px (hT.isAncestor_trans (hT.treeParent_isAncestor hx_ne_r) hx_u)
  have hne_wu : w ≠ u := by
    intro hEq; subst hEq
    have h1 := hT.vertexLength_le_of_isAncestor hw_px
    have h2 := hT.vertexLength_treeParent_add_one hx_ne_r
    have h3 := hT.vertexLength_le_of_isAncestor hx_u
    omega
  exact ⟨hwu, hne_wu⟩

/-- **Remark (`main.tex:258-260`), Case 2 (moving toward root)**: when entering solid sub-path
`path(lo, hi)` at `x` and traversing `path(x, lo)` upward, every vertex `w` in the untraversed
lower part (`dfn(x) < dfn(w) ≤ dfn(hi)`) is a strict descendant of `lo` outside `path(lo, x)`,
lying inside the contiguous descendant `dfn` range `[dfn(x) + 1, lastDfn(lo)]`. -/
theorem untraversed_part_moving_up (hld : HeavyLightDecomp hT r)
    {lo hi x : V} (hlo_hi : hT.IsAncestor r lo hi)
    (hsame : hld.pathTop lo = hld.pathTop hi)
    (hx : x ∈ (hT.uniquePath lo hi).support) :
    ∀ w ∈ (hT.uniquePath lo hi).support, hld.dfnVal x < hld.dfnVal w →
      hT.IsAncestor r lo w ∧ w ∉ (hT.uniquePath lo x).support ∧
        hld.dfnVal x + 1 ≤ hld.dfnVal w ∧ hld.dfnVal w ≤ hld.lastDfn lo := by
  have hcat := hT.uniquePath_append_of_mem_support hlo_hi
  have hx_anc_hi : hT.IsAncestor r x hi := by
    rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]
    exact Or.inr hx
  have hlo_x : hT.IsAncestor r lo x := by
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hlo_hi
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hx_anc_hi
    have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  have hsame_x : hld.pathTop lo = hld.pathTop x := by
    have htop := hT.isAncestor_trans (hld.pathTop_isAncestor_self lo) hlo_x
    rw [hsame] at htop ⊢
    exact (hld.pathTop_eq_of_isAncestor_of_pathTop_eq hx_anc_hi htop).symm
  intro w hw hgt
  have hw_dfn := (hld.dfn_solidPath_iff hlo_hi hsame w).mp hw
  have hhi_sub := (hld.dfn_subtree_iff lo hi).mp hlo_hi
  have hrange : hld.dfnVal x + 1 ≤ hld.dfnVal w ∧ hld.dfnVal w ≤ hld.lastDfn lo := by omega
  have hdesc := (hld.dfn_strict_descendants_of_solidPath_iff hlo_x hsame_x w).mpr hrange
  exact ⟨hdesc.1, hdesc.2, hrange.1, hrange.2⟩

end UntraversedRemark

/-! ### Query `Q(u, (p_s, p_e))` Specification -/

section QuerySpec

variable {V : Type*} {G T : SimpleGraph V}

/-- Specification of query `Q(u, (p_s, p_e))` (`main.tex:241-247`): returns `some w` where `w` is
the `G`-neighbor of `u` on `path(p_s, p_e)` closest to `p_e`, or `none` if none exists. -/
@[expose] def IsPathQueryAnswer (G : SimpleGraph V) (hT : T.IsTree) (u ps pe : V)
    (ans : Option V) : Prop :=
  match ans with
  | none => ∀ w ∈ (hT.uniquePath ps pe).support, ¬ G.Adj u w
  | some w =>
      w ∈ (hT.uniquePath ps pe).support ∧ G.Adj u w ∧
        ∀ w' ∈ (hT.uniquePath ps pe).support, G.Adj u w' → T.dist w pe ≤ T.dist w' pe

/-- `IsPathQueryAnswer` uniquely determines the answer `Option V`. -/
theorem IsPathQueryAnswer.unique {hT : T.IsTree} {u ps pe : V} {a b : Option V}
    (ha : IsPathQueryAnswer G hT u ps pe a) (hb : IsPathQueryAnswer G hT u ps pe b) :
    a = b := by
  classical
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some w => exact (ha w hb.1 hb.2.1).elim
  | some w₁ =>
    cases b with
    | none => exact (hb w₁ ha.1 ha.2.1).elim
    | some w₂ =>
      congr 1
      have h1 : T.dist w₁ pe ≤ T.dist w₂ pe := ha.2.2 w₂ hb.1 hb.2.1
      have h2 : T.dist w₂ pe ≤ T.dist w₁ pe := hb.2.2 w₁ ha.1 ha.2.1
      have heq : T.dist w₁ pe = T.dist w₂ pe := Nat.le_antisymm h1 h2
      have hrev := hT.uniquePath_reverse ps pe
      have hw₁ : w₁ ∈ (hT.uniquePath pe ps).support := by
        rw [← hrev, Walk.support_reverse, List.mem_reverse]; exact ha.1
      have hw₂ : w₂ ∈ (hT.uniquePath pe ps).support := by
        rw [← hrev, Walk.support_reverse, List.mem_reverse]; exact hb.1
      have hd1 : T.dist pe w₁ = T.dist w₁ pe := SimpleGraph.dist_comm
      have hd2 : T.dist pe w₂ = T.dist w₂ pe := SimpleGraph.dist_comm
      have htake1 : ((hT.uniquePath pe ps).takeUntil w₁ hw₁).length = T.dist pe w₁ := by
        have hEq := hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath pe ps).takeUntil hw₁)
        rw [hEq, hT.uniquePath_length_eq_dist]
      have htake2 : ((hT.uniquePath pe ps).takeUntil w₂ hw₂).length = T.dist pe w₂ := by
        have hEq := hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath pe ps).takeUntil hw₂)
        rw [hEq, hT.uniquePath_length_eq_dist]
      have hv1 : (hT.uniquePath pe ps).getVert (T.dist pe w₁) = w₁ := by
        rw [← htake1]
        exact Walk.getVert_length_takeUntil hw₁
      have hv2 : (hT.uniquePath pe ps).getVert (T.dist pe w₂) = w₂ := by
        rw [← htake2]
        exact Walk.getVert_length_takeUntil hw₂
      rw [← hv1, ← hv2, hd1, hd2, heq]

/-- Specification of a fault-aware extremal range scan on `Du` over `[lo, hi]`. -/
@[expose] def IsRangeScanAnswer (Du : Array ℕ) (isAllowed : ℕ → Bool) (lo hi : ℕ)
    (towardHi : Bool) (ans : Option ℕ) : Prop :=
  match ans with
  | none => ∀ k (hk : k < Du.size), lo ≤ Du[k] → Du[k] ≤ hi → isAllowed Du[k] = false
  | some d =>
      (∃ (k : ℕ) (hk : k < Du.size), Du[k] = d) ∧
      lo ≤ d ∧ d ≤ hi ∧ isAllowed d = true ∧
      (∀ k (hk : k < Du.size), lo ≤ Du[k] → Du[k] ≤ hi → isAllowed Du[k] = true →
        if towardHi then Du[k] ≤ d else d ≤ Du[k])

end QuerySpec

/-! ### Definition `def:D` and `O(m + n)` Construction -/

section AncestorArray

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

/-- **Definition `def:D`** (`main.tex:268-271`): array `D(u)` storing the `dfn` numbers of all
strict `T`-ancestors of `u` that are `G`-adjacent to `u`, in strictly increasing order of `dfn`
(equivalently, strictly increasing distance from root `r`). -/
noncomputable def ancestorDfnArray (G : SimpleGraph V) (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (u : V) : Array ℕ := by
  classical
  exact ((List.range (Fintype.card V)).filter (fun i ↦
    if hi : i < Fintype.card V then
      decide (G.Adj u (hld.vertexOfDfn ⟨i, hi⟩) ∧ i < hld.dfnVal u)
    else false)).toArray

theorem mem_ancestorDfnArray_iff (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (u : V) (i : ℕ) :
    i ∈ (ancestorDfnArray G hDFS hld u).toList ↔
      ∃ hi : i < Fintype.card V,
        G.Adj u (hld.vertexOfDfn ⟨i, hi⟩) ∧
        hDFS.isTree.IsAncestor r (hld.vertexOfDfn ⟨i, hi⟩) u := by
  classical
  have hNoCross := (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2
  unfold ancestorDfnArray
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hi, hfilt⟩
    simp only [hi, ↓reduceDIte, decide_eq_true_eq] at hfilt
    refine ⟨hi, hfilt.1, ?_⟩
    rcases hNoCross u (hld.vertexOfDfn ⟨i, hi⟩) hfilt.1 with huv | hvu
    · exfalso
      have hle := ((hld.dfn_subtree_iff u (hld.vertexOfDfn ⟨i, hi⟩)).mp huv).1
      rw [hld.dfnVal_vertexOfDfn] at hle
      dsimp only at hle
      omega
    · exact hvu
  · rintro ⟨hi, hadj, hanc⟩
    refine ⟨hi, ?_⟩
    simp only [hi, ↓reduceDIte, decide_eq_true_eq]
    refine ⟨hadj, ?_⟩
    have hne : hld.vertexOfDfn ⟨i, hi⟩ ≠ u := hadj.ne.symm
    have hlt := hld.dfnVal_lt_of_isAncestor_ne hanc hne
    rwa [hld.dfnVal_vertexOfDfn] at hlt

/-- Every element stored in `ancestorDfnArray G hDFS hld u` is `< Fintype.card V`. -/
theorem ancestorDfnArray_lt_card (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (u : V)
    {k : ℕ} (hk : k < (ancestorDfnArray G hDFS hld u).size) :
    (ancestorDfnArray G hDFS hld u)[k] < Fintype.card V := by
  have hmem : (ancestorDfnArray G hDFS hld u)[k] ∈ (ancestorDfnArray G hDFS hld u).toList := by
    rw [← Array.getElem_toList]
    exact List.getElem_mem (by simpa using hk)
  exact ((mem_ancestorDfnArray_iff hDFS hld u _).mp hmem).1

/-- `ancestorDfnArray` is strictly increasing (hence sorted by both `dfn` and root distance). -/
theorem ancestorDfnArray_strictly_increasing (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (u : V) :
    ∀ i j (hi : i < (ancestorDfnArray G hDFS hld u).size)
      (hj : j < (ancestorDfnArray G hDFS hld u).size),
      i < j → (ancestorDfnArray G hDFS hld u)[i] < (ancestorDfnArray G hDFS hld u)[j] := by
  classical
  have hpw : (ancestorDfnArray G hDFS hld u).toList.Pairwise (· < ·) := by
    unfold ancestorDfnArray
    rw [List.toList_toArray]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  intro i j hi hj hij
  have hget := List.pairwise_iff_getElem.mp hpw i j (by simpa using hi) (by simpa using hj) hij
  simpa using hget

/-- `ancestorDfnArray` is sorted (`IsSortedArray`). -/
theorem ancestorDfnArray_sorted (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (u : V) :
    IsSortedArray (ancestorDfnArray G hDFS hld u) := by
  intro i j hi hj hij
  by_cases hEq : i = j
  · subst hEq; exact le_rfl
  · exact Nat.le_of_lt (ancestorDfnArray_strictly_increasing hDFS hld u i j hi hj (by omega))

/-- `ancestorDfnArray` is also sorted in strictly increasing order of distance from root `r`
(`def:D`, `main.tex:270`). -/
theorem ancestorDfnArray_sorted_by_dist (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (u : V)
    {i j : ℕ} (hi : i < (ancestorDfnArray G hDFS hld u).size)
    (hj : j < (ancestorDfnArray G hDFS hld u).size) (hij : i < j) :
    let di := (ancestorDfnArray G hDFS hld u)[i]
    let dj := (ancestorDfnArray G hDFS hld u)[j]
    T.dist r (hld.vertexOfDfn ⟨di, ancestorDfnArray_lt_card hDFS hld u hi⟩) <
      T.dist r (hld.vertexOfDfn ⟨dj, ancestorDfnArray_lt_card hDFS hld u hj⟩) := by
  intro di dj
  have hmi : (ancestorDfnArray G hDFS hld u)[i] ∈ (ancestorDfnArray G hDFS hld u).toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem (by simpa using hi)
  have hmj : (ancestorDfnArray G hDFS hld u)[j] ∈ (ancestorDfnArray G hDFS hld u).toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem (by simpa using hj)
  obtain ⟨_, _, haci⟩ := (mem_ancestorDfnArray_iff hDFS hld u di).mp hmi
  obtain ⟨_, _, hacj⟩ := (mem_ancestorDfnArray_iff hDFS hld u dj).mp hmj
  have hlt : di < dj := ancestorDfnArray_strictly_increasing hDFS hld u i j hi hj hij
  rw [← hld.dfnVal_lt_iff_dist_lt_of_ancestors haci hacj,
    hld.dfnVal_vertexOfDfn, hld.dfnVal_vertexOfDfn]
  exact hlt

/-- **Exact `m`-word storage of `D`** (`thm:D`, `main.tex:278`): the sum of lengths of `D(u)` over
all vertices `u ∈ V` is **exactly** the number of edges `m = |E(G)|`. -/
theorem sum_ancestorDfnArray_size [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    ∑ u : V, (ancestorDfnArray G hDFS hld u).size = G.edgeFinset.card := by
  classical
  have hNoCross := (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2
  have hsize_eq : ∀ u : V, (ancestorDfnArray G hDFS hld u).size =
      (Finset.univ.filter (fun a : V ↦ G.Adj u a ∧ hld.dfnVal a < hld.dfnVal u)).card := by
    intro u
    have hnodup : (ancestorDfnArray G hDFS hld u).toList.Nodup :=
      List.Pairwise.imp (fun {a b} h ↦ Nat.ne_of_lt h)
        (by unfold ancestorDfnArray; rw [List.toList_toArray]
            exact List.Pairwise.filter _ List.pairwise_lt_range)
    have hlen : (ancestorDfnArray G hDFS hld u).size =
        (ancestorDfnArray G hDFS hld u).toList.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup]
      simp
    rw [hlen]
    refine Finset.card_bij (fun i hi ↦
      hld.vertexOfDfn ⟨i, ((mem_ancestorDfnArray_iff hDFS hld u i).mp
        (List.mem_toFinset.mp hi)).1⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hbound, hadj, hanc⟩ :=
        (mem_ancestorDfnArray_iff hDFS hld u i).mp (List.mem_toFinset.mp hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, ?_⟩
      exact hld.dfnVal_lt_of_isAncestor_ne hanc hadj.ne.symm
    · intro i₁ hi₁ i₂ hi₂ hEq
      have hfin := hld.vertexOfDfn.injective hEq
      exact congrArg Fin.val hfin
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨_, hadj, hlt⟩ := ha
      refine ⟨hld.dfnVal a, ?_, hld.vertexOfDfn_dfnVal a⟩
      rw [List.mem_toFinset, mem_ancestorDfnArray_iff]
      refine ⟨hld.dfnVal_lt_card a, ?_, ?_⟩
      · rw [hld.vertexOfDfn_dfnVal]; exact hadj
      · rw [hld.vertexOfDfn_dfnVal]
        rcases hNoCross u a hadj with hua | hau
        · exfalso
          have hle := ((hld.dfn_subtree_iff u a).mp hua).1
          omega
        · exact hau
  simp only [hsize_eq]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, a⟩ hp
    rw [Finset.mem_sigma, Finset.mem_filter] at hp
    exact mem_edgeFinset.mpr hp.2.2.1
  · rintro ⟨u₁, a₁⟩ hp₁ ⟨u₂, a₂⟩ hp₂ hEq
    rw [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
    dsimp only at hp₁ hp₂ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso; have h1 := hp₁.2.2.2; have h2 := hp₂.2.2.2; omega
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := mem_edgeFinset.mp he
      have hne : hld.dfnVal x ≠ hld.dfnVal y := fun h ↦ hadj.ne (hld.dfnVal_injective h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨y, x⟩, ?_, Sym2.eq_swap⟩
        rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨Finset.mem_univ y, Finset.mem_univ x, hadj.symm, hlt⟩
      · refine ⟨⟨x, y⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨Finset.mem_univ x, Finset.mem_univ y, hadj, hgt⟩

/-- Single step of `buildAncestorArrays`: processes vertex `v(i)` and appends `i` to `D(u)` for
every neighbor `u` with `i < dfn(u)`. -/
private noncomputable def buildDStep [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (i : ℕ)
    (st : (V → Array ℕ) × ℕ) : (V → Array ℕ) × ℕ := by
  classical
  exact if hi : i < Fintype.card V then
    let v := hld.vertexOfDfn ⟨i, hi⟩
    let nbrs := (G.neighborFinset v).toList
    let arr' := nbrs.foldl
      (fun (a : V → Array ℕ) u ↦
        if i < hld.dfnVal u then Function.update a u ((a u).push i) else a) st.1
    (arr', st.2 + nbrs.length + 1)
  else
    st

/-- Cost-instrumented `O(m + n)` preprocessing algorithm building `D` by visiting vertices in
increasing order of `dfn` (`main.tex:274-275`). Returns `(D_arrays, buildSteps)` where
`buildSteps = n + 2 * m`. -/
noncomputable def buildAncestorArrays [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) : (V → Array ℕ) × ℕ :=
  (List.range (Fintype.card V)).foldl (fun st i ↦ buildDStep hDFS hld i st) (fun _ ↦ #[], 0)

private lemma foldl_push_update {α β : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p : α → Bool) (a : α → Array β) (v : β) (u : α) :
    (l.foldl (fun (acc : α → Array β) w ↦
      if p w then Function.update acc w ((acc w).push v) else acc) a) u =
      if u ∈ l ∧ p u then (a u).push v else a u := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2]
    by_cases hux : u = x
    · subst hux
      simp only [List.mem_cons, true_or, true_and, hl.1, false_and, ↓reduceIte]
      cases hpx : p u <;> simp
    · simp only [List.mem_cons, hux, false_or]
      cases hpx : p x <;> simp [Function.update_of_ne hux]

/-- `buildAncestorArrays` produces the exact `ancestorDfnArray` for every vertex `u` in
`n + 2 * m` steps (`main.tex:274-275`). -/
theorem buildAncestorArrays_spec [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    (∀ u : V, (buildAncestorArrays hDFS hld).1 u = ancestorDfnArray G hDFS hld u) ∧
    (buildAncestorArrays hDFS hld).2 = Fintype.card V + 2 * G.edgeFinset.card := by
  classical
  have hprefix : ∀ k ≤ Fintype.card V,
      let res := (List.range k).foldl (fun st i ↦ buildDStep hDFS hld i st) (fun _ ↦ #[], 0)
      (∀ u : V, res.1 u = ((List.range k).filter (fun i ↦
        if hi : i < Fintype.card V then
          decide (G.Adj u (hld.vertexOfDfn ⟨i, hi⟩) ∧ i < hld.dfnVal u)
        else false)).toArray) ∧
      res.2 = k + ∑ i ∈ Finset.range k,
        if hi : i < Fintype.card V then G.degree (hld.vertexOfDfn ⟨i, hi⟩) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < Fintype.card V := by omega
      obtain ⟨harr, hsteps⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (fun st i ↦ buildDStep hDFS hld i st) (fun _ ↦ #[], 0)
      unfold buildDStep
      simp only [hk_lt, ↓reduceDIte]
      constructor
      · intro u
        have hup := foldl_push_update (G.neighborFinset (hld.vertexOfDfn ⟨k, hk_lt⟩)).toList
          (Finset.nodup_toList _) (fun w ↦ decide (k < hld.dfnVal w)) prev.1 k u
        have hEqf :
            (fun (a : V → Array ℕ) w ↦ if k < hld.dfnVal w then
              Function.update a w ((a w).push k) else a) =
            (fun (a : V → Array ℕ) w ↦ if decide (k < hld.dfnVal w) = true then
              Function.update a w ((a w).push k) else a) := by
          funext a w; simp
        rw [hEqf, hup, harr u, List.filter_append, List.filter_cons, List.filter_nil]
        simp only [hk_lt, ↓reduceDIte, Finset.mem_toList, mem_neighborFinset, decide_eq_true_eq]
        by_cases hcond : G.Adj u (hld.vertexOfDfn ⟨k, hk_lt⟩) ∧ k < hld.dfnVal u
        · have hsym : G.Adj (hld.vertexOfDfn ⟨k, hk_lt⟩) u ∧ k < hld.dfnVal u :=
            ⟨hcond.1.symm, hcond.2⟩
          simp [hcond, hsym]
        · have hnsym : ¬ (G.Adj (hld.vertexOfDfn ⟨k, hk_lt⟩) u ∧ k < hld.dfnVal u) :=
            fun h ↦ hcond ⟨h.1.symm, h.2⟩
          simp [hcond, hnsym]
      · rw [hsteps, Finset.sum_range_succ, Finset.length_toList]
        simp only [hk_lt, ↓reduceDIte, ← G.card_neighborFinset_eq_degree]
        omega
  obtain ⟨harr, hsteps⟩ := hprefix (Fintype.card V) le_rfl
  refine ⟨fun u ↦ ?_, ?_⟩
  · unfold buildAncestorArrays ancestorDfnArray
    rw [harr u]
    congr 1
    apply List.filter_congr
    intro i _
    by_cases hi : i < Fintype.card V
    · simp only [hi, ↓reduceDIte]
      exact decide_eq_decide.mpr Iff.rfl
    · simp [hi]
  · unfold buildAncestorArrays
    rw [hsteps]
    have hsum_deg :
        (∑ i ∈ Finset.range (Fintype.card V),
          if hi : i < Fintype.card V then G.degree (hld.vertexOfDfn ⟨i, hi⟩) else 0) =
          ∑ v : V, G.degree v := by
      rw [← Finset.sum_fin_eq_sum_range
        (fun i : Fin (Fintype.card V) ↦ G.degree (hld.vertexOfDfn i))]
      exact Fintype.sum_equiv hld.vertexOfDfn _ _ (fun _ ↦ rfl)
    rw [hsum_deg, SimpleGraph.sum_degrees_eq_twice_card_edges]

end AncestorArray

/-! ### Fault-Aware Range Scan, `queryDSolid`, `queryDGeneral`, and Theorem `thm:D` -/

section QueryD

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

/-- Scan downward from `idx - 1` toward `lo` in sorted `Du`, skipping entries where `isAllowed`
is `false` (`main.tex:386`). Returns `(firstAllowed?, steps)` where `steps = 1 + #skipped`. -/
def scanDown (Du : Array ℕ) (isAllowed : ℕ → Bool) (lo : ℕ) :
    (idx : ℕ) → idx ≤ Du.size → Option ℕ × ℕ
  | 0, _ => (none, 1)
  | j + 1, hj =>
    let d := Du[j]'(by omega)
    if lo ≤ d then
      if isAllowed d then (some d, 1)
      else
        let (res, st) := scanDown Du isAllowed lo j (by omega)
        (res, st + 1)
    else
      (none, 1)

/-- Scan upward from `idx` toward `hi` in sorted `Du`, skipping entries where `isAllowed` is
`false` (`main.tex:386`). Returns `(firstAllowed?, steps)` where `steps = 1 + #skipped`. -/
def scanUp (Du : Array ℕ) (isAllowed : ℕ → Bool) (hi : ℕ) (idx : ℕ) : Option ℕ × ℕ :=
  if h : idx < Du.size then
    let d := Du[idx]
    if d ≤ hi then
      if isAllowed d then (some d, 1)
      else
        let (res, st) := scanUp Du isAllowed hi (idx + 1)
        (res, st + 1)
    else
      (none, 1)
  else
    (none, 1)
termination_by Du.size - idx
decreasing_by omega

/-- Count of disallowed entries in `Du` falling inside `[lo, hi]`. -/
@[expose] def disallowedInRange (Du : Array ℕ) (isAllowed : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  (Du.toList.filter (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length

theorem disallowedInRange_eq_length (Du : Array ℕ) (isAllowed : ℕ → Bool) (lo hi : ℕ) :
    disallowedInRange Du isAllowed lo hi =
      (Du.toList.filter (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length := rfl

private lemma count_filter_take_le (l : List ℕ) (p : ℕ → Bool) (k : ℕ) :
    (l.take k).countP p ≤ l.countP p := by
  have h : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  conv_rhs => rw [h]
  rw [List.countP_append]
  omega

private lemma scanDown_spec (Du : Array ℕ) (hDu : IsSortedArray Du) (isAllowed : ℕ → Bool)
    (lo hi : ℕ) :
    ∀ idx (hidx : idx ≤ Du.size),
      (∀ t (ht : t < idx), Du[t]'(by omega) ≤ hi) →
      let res := scanDown Du isAllowed lo idx hidx
      (match res.1 with
      | none =>
          ∀ t (ht : t < idx), lo ≤ Du[t]'(by omega) → isAllowed (Du[t]'(by omega)) = false
      | some d =>
          (∃ (t : ℕ) (ht : t < idx), Du[t]'(by omega) = d) ∧
          lo ≤ d ∧ d ≤ hi ∧ isAllowed d = true ∧
          (∀ t (ht : t < idx), lo ≤ Du[t]'(by omega) → isAllowed (Du[t]'(by omega)) = true →
            Du[t]'(by omega) ≤ d)) ∧
      res.2 ≤ 1 + ((Du.toList.take idx).filter
        (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length := by
  intro idx
  induction idx with
  | zero =>
    intro _ _
    simp [scanDown]
  | succ j ih =>
    intro hj hle_hi
    have hprev_hi : ∀ t (ht : t < j), Du[t]'(by omega) ≤ hi :=
      fun t ht ↦ hle_hi t (Nat.lt_succ_of_lt ht)
    have htake : Du.toList.take (j + 1) = Du.toList.take j ++ [Du[j]'(by omega)] := by
      have hlt : j < Du.toList.length := by simpa using hj
      rw [List.take_succ_eq_append_getElem hlt]
      simp
    simp only [scanDown]
    by_cases hlo : lo ≤ Du[j]'(by omega)
    · simp only [hlo, ↓reduceIte]
      cases hall : isAllowed (Du[j]'(by omega))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hrec, hst⟩ := ih (by omega) hprev_hi
        have hd_hi : Du[j]'(by omega) ≤ hi := hle_hi j (Nat.lt_succ_self j)
        have hstep_cnt :
            ((Du.toList.take (j + 1)).filter
              (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length =
            ((Du.toList.take j).filter
              (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length + 1 := by
          rw [htake, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          simp [hlo, hd_hi, hall]
        refine ⟨?_, by omega⟩
        cases hres : (scanDown Du isAllowed lo j (by omega)).1 with
        | none =>
          rw [hres] at hrec
          intro t ht htlo
          by_cases htj : t < j
          · exact hrec t htj htlo
          · have hEq : t = j := by omega
            subst hEq; exact hall
        | some d =>
          rw [hres] at hrec
          obtain ⟨⟨t₀, ht₀, hdt₀⟩, hlo', hhi', hall', hmax⟩ := hrec
          refine ⟨⟨t₀, Nat.lt_succ_of_lt ht₀, hdt₀⟩, hlo', hhi', hall', fun t ht htlo hta ↦ ?_⟩
          by_cases htj : t < j
          · exact hmax t htj htlo hta
          · have hEq : t = j := by omega
            subst hEq; rw [hall] at hta; exact Bool.noConfusion hta
      · simp only [↓reduceIte]
        refine ⟨⟨⟨j, Nat.lt_succ_self j, rfl⟩, hlo, hle_hi j (Nat.lt_succ_self j), hall,
          fun t ht _ _ ↦ hDu t j (by omega) (by omega) (by omega)⟩, by omega⟩
    · simp only [hlo, ↓reduceIte]
      refine ⟨fun t ht htlo ↦ ?_, by omega⟩
      have hle := hDu t j (by omega) (by omega) (by omega)
      omega

private lemma scanUp_spec (Du : Array ℕ) (hDu : IsSortedArray Du) (isAllowed : ℕ → Bool)
    (lo hi : ℕ) :
    ∀ fuel idx, Du.size - idx = fuel → idx ≤ Du.size →
      (∀ t, idx ≤ t → ∀ (hsz : t < Du.size), lo ≤ Du[t]) →
      let res := scanUp Du isAllowed hi idx
      (match res.1 with
      | none => ∀ t, idx ≤ t → ∀ (hsz : t < Du.size), Du[t] ≤ hi → isAllowed Du[t] = false
      | some d =>
          (∃ (t : ℕ) (_ : idx ≤ t) (hsz : t < Du.size), Du[t] = d) ∧
          lo ≤ d ∧ d ≤ hi ∧ isAllowed d = true ∧
          (∀ t, idx ≤ t → ∀ (hsz : t < Du.size), Du[t] ≤ hi → isAllowed Du[t] = true →
            d ≤ Du[t])) ∧
      res.2 ≤ 1 + ((Du.toList.drop idx).filter
        (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hfuel hle _
    rw [scanUp]
    have hni : ¬ idx < Du.size := by omega
    simp only [hni, ↓reduceDIte]
    exact ⟨fun t ht hsz _ ↦ by omega, by omega⟩
  | succ f ih =>
    intro idx hfuel hle hge_lo
    have hlt : idx < Du.size := by omega
    have hdrop : Du.toList.drop idx = Du[idx] :: Du.toList.drop (idx + 1) := by
      have hlt' : idx < Du.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hlt']
      rfl
    rw [scanUp]
    simp only [hlt, ↓reduceDIte]
    by_cases hhi : Du[idx] ≤ hi
    · simp only [hhi, ↓reduceIte]
      cases hall : isAllowed Du[idx]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (idx + 1) (by omega) (by omega) (fun t ht hsz ↦ hge_lo t (by omega) hsz)
        have hd_lo : lo ≤ Du[idx] := hge_lo idx le_rfl hlt
        have hstep_cnt :
            ((Du.toList.drop idx).filter
              (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length =
            ((Du.toList.drop (idx + 1)).filter
              (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length + 1 := by
          rw [hdrop, List.filter_cons]
          simp [hd_lo, hhi, hall]
        refine ⟨?_, by have := hrec.2; omega⟩
        cases hres : (scanUp Du isAllowed hi (idx + 1)).1 with
        | none =>
          have h1 := hrec.1; rw [hres] at h1
          intro t ht hsz hthi
          by_cases hteq : t = idx
          · subst hteq; exact hall
          · exact h1 t (by omega) hsz hthi
        | some d =>
          have h1 := hrec.1; rw [hres] at h1
          obtain ⟨⟨t₀, ht₀, hsz₀, hdt₀⟩, hlo', hhi', hall', hmin⟩ := h1
          refine ⟨⟨t₀, by omega, hsz₀, hdt₀⟩, hlo', hhi', hall', fun t ht hsz hthi hta ↦ ?_⟩
          by_cases hteq : t = idx
          · subst hteq; rw [hall] at hta; exact Bool.noConfusion hta
          · exact hmin t (by omega) hsz hthi hta
      · simp only [↓reduceIte]
        refine ⟨⟨⟨idx, le_rfl, hlt, rfl⟩, hge_lo idx le_rfl hlt, hhi, hall,
          fun t ht hsz _ _ ↦ hDu idx t hlt hsz ht⟩, by omega⟩
    · simp only [hhi, ↓reduceIte]
      refine ⟨fun t ht hsz hthi ↦ ?_, by omega⟩
      have hle' := hDu idx t hlt hsz ht
      omega

/-- Unified range-query scanner given a precomputed upper-bound (if `towardHi = true`) or
lower-bound (if `towardHi = false`) index `idx` into `Du`. -/
@[expose] def scanValidFromIdx (Du : Array ℕ) (isAllowed : ℕ → Bool) (lo hi idx : ℕ)
    (hidx : idx ≤ Du.size) (towardHi : Bool) : Option ℕ × ℕ :=
  if towardHi then scanDown Du isAllowed lo idx hidx else scanUp Du isAllowed hi idx

/-- Correctness and exact skipped-entry step bound for `scanValidFromIdx`. -/
theorem scanValidFromIdx_spec (Du : Array ℕ) (hDu : IsSortedArray Du) (isAllowed : ℕ → Bool)
    (lo hi idx : ℕ) (hidx : idx ≤ Du.size) (towardHi : Bool)
    (hbound : if towardHi then IsUpperBound Du hi idx else IsLowerBound Du lo idx) :
    IsRangeScanAnswer Du isAllowed lo hi towardHi
      (scanValidFromIdx Du isAllowed lo hi idx hidx towardHi).1 ∧
    (scanValidFromIdx Du isAllowed lo hi idx hidx towardHi).2 ≤
      1 + disallowedInRange Du isAllowed lo hi := by
  unfold scanValidFromIdx disallowedInRange
  cases towardHi with
  | true =>
    simp only [↓reduceIte] at hbound ⊢
    obtain ⟨hspec, hst⟩ := scanDown_spec Du hDu isAllowed lo hi idx hidx
      (fun t ht ↦ hbound.2.1 t ht (by omega))
    have hcnt : ((Du.toList.take idx).filter
        (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length ≤
        (Du.toList.filter (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length := by
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
      exact count_filter_take_le Du.toList _ idx
    refine ⟨?_, by omega⟩
    unfold IsRangeScanAnswer
    cases hres : (scanDown Du isAllowed lo idx hidx).1 with
    | none =>
      rw [hres] at hspec
      intro k hk hklo hkhi
      have hkt : k < idx := by
        by_contra hge
        exact not_lt_of_ge hkhi (hbound.2.2 k (Nat.le_of_not_lt hge) hk)
      exact hspec k hkt hklo
    | some d =>
      rw [hres] at hspec
      obtain ⟨⟨t₀, ht₀, hdt₀⟩, hlo', hhi', hall', hmax⟩ := hspec
      refine ⟨⟨t₀, by omega, hdt₀⟩, hlo', hhi', hall', fun k hk hklo hkhi hka ↦ ?_⟩
      have hkt : k < idx := by
        by_contra hge
        exact not_lt_of_ge hkhi (hbound.2.2 k (Nat.le_of_not_lt hge) hk)
      exact hmax k hkt hklo hka
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hbound ⊢
    obtain ⟨hspec, hst⟩ := scanUp_spec Du hDu isAllowed lo hi (Du.size - idx) idx rfl hidx
      (fun t ht hsz ↦ hbound.2.2 t ht hsz)
    have hcnt : ((Du.toList.drop idx).filter
        (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length ≤
        (Du.toList.filter (fun d ↦ decide (lo ≤ d ∧ d ≤ hi) && !isAllowed d)).length := by
      have h := (List.take_append_drop idx Du.toList).symm
      conv_rhs => rw [h, List.filter_append, List.length_append]
      omega
    refine ⟨?_, by omega⟩
    unfold IsRangeScanAnswer
    cases hres : (scanUp Du isAllowed hi idx).1 with
    | none =>
      rw [hres] at hspec
      intro k hk hklo hkhi
      have hkt : idx ≤ k := by
        by_contra hlt
        exact not_lt_of_ge hklo (hbound.2.1 k (Nat.lt_of_not_ge hlt) hk)
      exact hspec k hkt hk hkhi
    | some d =>
      rw [hres] at hspec
      obtain ⟨⟨t₀, ht₀, hsz₀, hdt₀⟩, hlo', hhi', hall', hmin⟩ := hspec
      refine ⟨⟨t₀, hsz₀, hdt₀⟩, hlo', hhi', hall', fun k hk hklo hkhi hka ↦ ?_⟩
      have hkt : idx ≤ k := by
        by_contra hlt
        exact not_lt_of_ge hklo (hbound.2.1 k (Nat.lt_of_not_ge hlt) hk)
      exact hmin k hkt hk hkhi hka

/-- Range binary search + fault-aware scan directly on `Du`, returning `(Option ℕ, steps)`. -/
@[expose] def queryRangeOnD (Du : Array ℕ) (isAllowed : ℕ → Bool) (lo hi : ℕ)
    (towardHi : Bool) : Option ℕ × ℕ :=
  if towardHi then
    let (idx, bsSteps) := upperBound Du hi
    if hidx : idx ≤ Du.size then
      let (ans, scSteps) := scanValidFromIdx Du isAllowed lo hi idx hidx true
      (ans, bsSteps + scSteps)
    else (none, bsSteps + 1)
  else
    let (idx, bsSteps) := lowerBound Du lo
    if hidx : idx ≤ Du.size then
      let (ans, scSteps) := scanValidFromIdx Du isAllowed lo hi idx hidx false
      (ans, bsSteps + scSteps)
    else (none, bsSteps + 1)

theorem queryRangeOnD_spec {Du : Array ℕ} (hDu : IsSortedArray Du) (isAllowed : ℕ → Bool)
    (lo hi : ℕ) (towardHi : Bool) :
    IsRangeScanAnswer Du isAllowed lo hi towardHi (queryRangeOnD Du isAllowed lo hi towardHi).1 ∧
    (queryRangeOnD Du isAllowed lo hi towardHi).2 ≤
      Nat.log 2 Du.size + 2 + disallowedInRange Du isAllowed lo hi := by
  unfold queryRangeOnD
  cases towardHi with
  | true =>
    have hub := upperBound_spec hDu hi
    have hbs := upperBound_steps_le Du hi
    simp only [↓reduceIte, hub.1, ↓reduceDIte]
    have hsc := scanValidFromIdx_spec Du hDu isAllowed lo hi (upperBound Du hi).1 hub.1 true hub
    exact ⟨hsc.1, by omega⟩
  | false =>
    have hlb := lowerBound_spec hDu lo
    have hbs := lowerBound_steps_le Du lo
    simp only [Bool.false_eq_true, ↓reduceIte, hlb.1, ↓reduceDIte]
    have hsc := scanValidFromIdx_spec Du hDu isAllowed lo hi (lowerBound Du lo).1 hlb.1 false hlb
    exact ⟨hsc.1, by omega⟩

/-- Direct binary-search query `Q(u, (p_s, p_e))` on `D(u)` for any solid sub-path `path(p_s, p_e)`
(`main.tex:273`). -/
noncomputable def queryDSolid (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    (u ps pe : V) : Option V × ℕ :=
  let Du := ancestorDfnArray G hDFS hld u
  let lo := min (hld.dfnVal ps) (hld.dfnVal pe)
  let hi := max (hld.dfnVal ps) (hld.dfnVal pe)
  let towardHi := decide (hld.dfnVal ps ≤ hld.dfnVal pe)
  let (res, steps) := queryRangeOnD Du (fun _ ↦ true) lo hi towardHi
  let ans := res.bind fun d ↦
    if hd : d < Fintype.card V then some (hld.vertexOfDfn ⟨d, hd⟩) else none
  (ans, steps)

private lemma isPathQueryAnswer_of_rangeScan (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) {u ps pe : V}
    (had : hDFS.isTree.IsAncestor r ps pe ∨ hDFS.isTree.IsAncestor r pe ps)
    (hu_desc : hDFS.isTree.IsAncestor r (if T.dist r ps ≤ T.dist r pe then ps else pe) u)
    (hu_not : u ∉ (hDFS.isTree.uniquePath ps pe).support)
    {lo hi : ℕ}
    (hchar : ∀ a : V, hDFS.isTree.IsAncestor r a u →
      (a ∈ (hDFS.isTree.uniquePath ps pe).support ↔ lo ≤ hld.dfnVal a ∧ hld.dfnVal a ≤ hi))
    {res : Option ℕ}
    (hres : IsRangeScanAnswer (ancestorDfnArray G hDFS hld u) (fun _ ↦ true) lo hi
      (decide (T.dist r ps ≤ T.dist r pe)) res) :
    IsPathQueryAnswer G hDFS.isTree u ps pe
      (res.bind fun d ↦
        if hd : d < Fintype.card V then some (hld.vertexOfDfn ⟨d, hd⟩) else none) := by
  have hNoCross := (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2
  set p_top := if T.dist r ps ≤ T.dist r pe then ps else pe
  set p_bot := if T.dist r ps ≤ T.dist r pe then pe else ps
  have htb : hDFS.isTree.IsAncestor r p_top p_bot := by
    rcases had with h1 | h2
    · have hle := hDFS.isTree.vertexLength_le_of_isAncestor h1
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
      simp only [p_top, p_bot, hle, ↓reduceIte]; exact h1
    · by_cases hle : T.dist r ps ≤ T.dist r pe
      · have h2le := hDFS.isTree.vertexLength_le_of_isAncestor h2
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2le
        have hadd := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp h2
        have hEq : pe = ps := hDFS.isTree.connected.dist_eq_zero_iff.mp (by omega)
        subst hEq
        simp only [p_top, p_bot, le_rfl, ↓reduceIte]
        exact hDFS.isTree.isAncestor_refl r _
      · simp only [p_top, p_bot, hle, ↓reduceIte]; exact h2
  have hmem_tb_iff : ∀ x : V,
      x ∈ (hDFS.isTree.uniquePath ps pe).support ↔
        x ∈ (hDFS.isTree.uniquePath p_top p_bot).support := by
    intro x
    by_cases hle : T.dist r ps ≤ T.dist r pe
    · have h1 : p_top = ps := by simp [p_top, hle]
      have h2 : p_bot = pe := by simp [p_bot, hle]
      rw [h1, h2]
    · have h1 : p_top = pe := by simp [p_top, hle]
      have h2 : p_bot = ps := by simp [p_bot, hle]
      rw [h1, h2, ← hDFS.isTree.uniquePath_reverse pe ps, Walk.support_reverse, List.mem_reverse]
  have hnbr_anc : ∀ w ∈ (hDFS.isTree.uniquePath ps pe).support, G.Adj u w →
      hDFS.isTree.IsAncestor r w u := by
    intro w hw hadj
    rcases hNoCross u w hadj with huw | hwu
    · exfalso
      have hw_on_tb : w ∈ (hDFS.isTree.uniquePath p_top p_bot).support := (hmem_tb_iff w).mp hw
      have hw_bot : hDFS.isTree.IsAncestor r w p_bot := by
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support htb
        rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]
        exact Or.inr hw_on_tb
      have hu_bot : hDFS.isTree.IsAncestor r u p_bot := hDFS.isTree.isAncestor_trans huw hw_bot
      have hu_on_tb : u ∈ (hDFS.isTree.uniquePath p_top p_bot).support := by
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support htb
        have hm : u ∈ (hDFS.isTree.uniquePath r p_bot).support := hu_bot
        rw [← hcat, Walk.mem_support_append_iff] at hm
        rcases hm with hleft | hright
        · have hEq : u = p_top := hDFS.isTree.isAncestor_antisymm hleft hu_desc
          rw [hEq]
          exact (hDFS.isTree.uniquePath p_top p_bot).start_mem_support
        · exact hright
      exact hu_not ((hmem_tb_iff u).mpr hu_on_tb)
    · exact hwu
  cases res with
  | none =>
    simp only [Option.bind_none, IsPathQueryAnswer]
    intro w hw hadj
    have hanc := hnbr_anc w hw hadj
    have hrange := (hchar w hanc).mp hw
    have hmem : hld.dfnVal w ∈ (ancestorDfnArray G hDFS hld u).toList := by
      rw [mem_ancestorDfnArray_iff]
      refine ⟨hld.dfnVal_lt_card w, ?_, ?_⟩
      · rw [hld.vertexOfDfn_dfnVal]; exact hadj
      · rw [hld.vertexOfDfn_dfnVal]; exact hanc
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < (ancestorDfnArray G hDFS hld u).size := by simpa using hk
    have hget' : (ancestorDfnArray G hDFS hld u)[k]'hk' = hld.dfnVal w := by simpa using hget
    exact Bool.noConfusion (hres k hk' (by omega) (by omega))
  | some d =>
    obtain ⟨⟨k₀, hk₀, hdk₀⟩, hlo, hhi, _, hext⟩ := hres
    have hd_lt : d < Fintype.card V := hdk₀ ▸ ancestorDfnArray_lt_card hDFS hld u hk₀
    simp only [Option.bind_some, hd_lt, ↓reduceDIte, IsPathQueryAnswer]
    set w := hld.vertexOfDfn ⟨d, hd_lt⟩
    have hmem_d : d ∈ (ancestorDfnArray G hDFS hld u).toList := by
      rw [← hdk₀, ← Array.getElem_toList]
      exact List.getElem_mem (by simpa using hk₀)
    obtain ⟨_, hadj_w, hanc_w⟩ := (mem_ancestorDfnArray_iff hDFS hld u d).mp hmem_d
    have hdw : hld.dfnVal w = d := hld.dfnVal_vertexOfDfn ⟨d, hd_lt⟩
    have hw_on : w ∈ (hDFS.isTree.uniquePath ps pe).support :=
      (hchar w hanc_w).mpr ⟨by omega, by omega⟩
    refine ⟨hw_on, hadj_w, fun w' hw' hadj_w' ↦ ?_⟩
    have hanc_w' := hnbr_anc w' hw' hadj_w'
    have hr' := (hchar w' hanc_w').mp hw'
    have hmem_w' : hld.dfnVal w' ∈ (ancestorDfnArray G hDFS hld u).toList := by
      rw [mem_ancestorDfnArray_iff]
      refine ⟨hld.dfnVal_lt_card w', ?_, ?_⟩
      · rw [hld.vertexOfDfn_dfnVal]; exact hadj_w'
      · rw [hld.vertexOfDfn_dfnVal]; exact hanc_w'
    obtain ⟨k', hk', hget'⟩ := List.mem_iff_getElem.mp hmem_w'
    have hk'' : k' < (ancestorDfnArray G hDFS hld u).size := by simpa using hk'
    have hget'' : (ancestorDfnArray G hDFS hld u)[k']'hk'' = hld.dfnVal w' := by simpa using hget'
    have hcmp := hext k' hk'' (by omega) (by omega) rfl
    rw [hget'', ← hdw] at hcmp
    by_cases hdir : T.dist r ps ≤ T.dist r pe
    · simp only [hdir, decide_true, ↓reduceIte] at hcmp
      have hps_pe : hDFS.isTree.IsAncestor r ps pe := by
        simpa [p_top, p_bot, hdir] using htb
      have hw_pe : hDFS.isTree.IsAncestor r w pe := by
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support hps_pe
        rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr hw_on
      have hw'_pe : hDFS.isTree.IsAncestor r w' pe := by
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support hps_pe
        rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr hw'
      have hd1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hw_pe
      have hd2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hw'_pe
      have hdist_le : T.dist r w' ≤ T.dist r w := by
        by_contra hlt
        have hlt' : T.dist r w < T.dist r w' := by omega
        have hlt_dfn := (hld.dfnVal_lt_iff_dist_lt_of_ancestors hanc_w hanc_w').mpr hlt'
        exact not_lt_of_ge hcmp hlt_dfn
      omega
    · simp only [hdir, decide_false, Bool.false_eq_true, ↓reduceIte] at hcmp
      have hpe_ps : hDFS.isTree.IsAncestor r pe ps := by
        simpa [p_top, p_bot, hdir] using htb
      have hrev := hDFS.isTree.uniquePath_reverse ps pe
      have hpe_w : hDFS.isTree.IsAncestor r pe w := by
        have hw_r : w ∈ (hDFS.isTree.uniquePath pe ps).support := by
          rw [← hrev, Walk.support_reverse, List.mem_reverse]; exact hw_on
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support hpe_ps
        have hw_ps : hDFS.isTree.IsAncestor r w ps := by
          rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr hw_r
        have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hpe_ps
        have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hw_ps
        have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hw_r
        exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      have hpe_w' : hDFS.isTree.IsAncestor r pe w' := by
        have hw'_r : w' ∈ (hDFS.isTree.uniquePath pe ps).support := by
          rw [← hrev, Walk.support_reverse, List.mem_reverse]; exact hw'
        have hcat := hDFS.isTree.uniquePath_append_of_mem_support hpe_ps
        have hw'_ps : hDFS.isTree.IsAncestor r w' ps := by
          rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr hw'_r
        have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hpe_ps
        have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hw'_ps
        have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hw'_r
        exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      have hd1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hpe_w
      have hd2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hpe_w'
      have hdist_le : T.dist r w ≤ T.dist r w' := by
        by_contra hlt
        have hlt' : T.dist r w' < T.dist r w := by omega
        have hlt_dfn := (hld.dfnVal_lt_iff_dist_lt_of_ancestors hanc_w' hanc_w).mpr hlt'
        exact not_lt_of_ge hcmp hlt_dfn
      rw [SimpleGraph.dist_comm (u := w) (v := pe), SimpleGraph.dist_comm (u := w') (v := pe)]
      omega

/-- Exactness and `O(log n)` time bound for `queryDSolid` on any solid sub-path `path(ps, pe)`. -/
theorem queryDSolid_spec (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    {u ps pe : V}
    (hsame : hld.pathTop ps = hld.pathTop pe)
    (hu_desc : hDFS.isTree.IsAncestor r (if T.dist r ps ≤ T.dist r pe then ps else pe) u)
    (hu_not : u ∉ (hDFS.isTree.uniquePath ps pe).support) :
    IsPathQueryAnswer G hDFS.isTree u ps pe (queryDSolid hDFS hld u ps pe).1 ∧
    (queryDSolid hDFS hld u ps pe).2 ≤ Nat.log 2 (Fintype.card V) + 2 := by
  have had := hld.same_pathTop_comparable hsame
  have hdir_eq : decide (hld.dfnVal ps ≤ hld.dfnVal pe) = decide (T.dist r ps ≤ T.dist r pe) := by
    rcases had with h | h
    · have h1 := ((hld.dfn_subtree_iff ps pe).mp h).1
      have h2 := hDFS.isTree.vertexLength_le_of_isAncestor h
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
      simp [h1, h2]
    · by_cases hEq : ps = pe
      · subst hEq; simp
      · have h1 := hld.dfnVal_lt_of_isAncestor_ne h (Ne.symm hEq)
        have h2 := hDFS.isTree.vertexLength_lt_of_isAncestor_ne h (Ne.symm hEq)
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
        have hn1 : ¬ hld.dfnVal ps ≤ hld.dfnVal pe := by omega
        have hn2 : ¬ T.dist r ps ≤ T.dist r pe := by omega
        simp [hn1, hn2]
  have hqr := queryRangeOnD_spec (ancestorDfnArray_sorted hDFS hld u) (fun _ ↦ true)
    (min (hld.dfnVal ps) (hld.dfnVal pe)) (max (hld.dfnVal ps) (hld.dfnVal pe))
    (decide (hld.dfnVal ps ≤ hld.dfnVal pe))
  have hdis0 : disallowedInRange (ancestorDfnArray G hDFS hld u) (fun _ ↦ true)
      (min (hld.dfnVal ps) (hld.dfnVal pe)) (max (hld.dfnVal ps) (hld.dfnVal pe)) = 0 := by
    simp [disallowedInRange]
  have hsize_le : (ancestorDfnArray G hDFS hld u).size ≤ Fintype.card V := by
    unfold ancestorDfnArray
    simp only [List.size_toArray]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hlog_le : Nat.log 2 (ancestorDfnArray G hDFS hld u).size ≤ Nat.log 2 (Fintype.card V) :=
    Nat.log_mono_right hsize_le
  refine ⟨?_, ?_⟩
  · apply isPathQueryAnswer_of_rangeScan hDFS hld had hu_desc hu_not
      (lo := min (hld.dfnVal ps) (hld.dfnVal pe)) (hi := max (hld.dfnVal ps) (hld.dfnVal pe))
    · intro a _
      rcases had with h | h
      · have hle := ((hld.dfn_subtree_iff ps pe).mp h).1
        rw [min_eq_left hle, max_eq_right hle]
        exact hld.dfn_solidPath_iff h hsame a
      · have hle := ((hld.dfn_subtree_iff pe ps).mp h).1
        rw [min_eq_right hle, max_eq_left hle, ← hDFS.isTree.uniquePath_reverse pe ps,
          Walk.support_reverse, List.mem_reverse]
        exact hld.dfn_solidPath_iff h hsame.symm a
    · rw [← hdir_eq]
      exact hqr.1
  · unfold queryDSolid
    dsimp only
    have h2 := hqr.2
    omega

/-- General `O(log n)` query answering `Q(u, (p_s, p_e))` for ANY ancestor-descendant path
`path(p_s, p_e)` in `T` (`thm:D`, `main.tex:276-279`), via HLD-LCA + binary search on `D(u)`. -/
noncomputable def queryDGeneral (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    (u ps pe : V) : Option V × ℕ :=
  let towardBot := decide (T.dist r ps ≤ T.dist r pe)
  let p_top := if T.dist r ps ≤ T.dist r pe then ps else pe
  let p_bot := if T.dist r ps ≤ T.dist r pe then pe else ps
  let l := hld.lca u p_bot
  let lcaSt := hld.lcaSteps u p_bot
  let Du := ancestorDfnArray G hDFS hld u
  let q := queryRangeOnD Du (fun _ ↦ true) (hld.dfnVal p_top) (hld.dfnVal l) towardBot
  let ans := q.1.bind fun d ↦
    if hd : d < Fintype.card V then some (hld.vertexOfDfn ⟨d, hd⟩) else none
  (ans, lcaSt + q.2)

/-- Exactness and `O(log n)` time bound for `queryDGeneral` on ANY ancestor-descendant path. -/
theorem queryDGeneral_spec (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    {u ps pe : V}
    (had : hDFS.isTree.IsAncestor r ps pe ∨ hDFS.isTree.IsAncestor r pe ps)
    (hu_desc : hDFS.isTree.IsAncestor r (if T.dist r ps ≤ T.dist r pe then ps else pe) u)
    (hu_not : u ∉ (hDFS.isTree.uniquePath ps pe).support) :
    IsPathQueryAnswer G hDFS.isTree u ps pe (queryDGeneral hDFS hld u ps pe).1 ∧
    (queryDGeneral hDFS hld u ps pe).2 ≤ 3 * Nat.log 2 (Fintype.card V) + 3 := by
  set p_top := if T.dist r ps ≤ T.dist r pe then ps else pe
  set p_bot := if T.dist r ps ≤ T.dist r pe then pe else ps
  set l := hld.lca u p_bot
  have htb : hDFS.isTree.IsAncestor r p_top p_bot := by
    rcases had with h1 | h2
    · have hle := hDFS.isTree.vertexLength_le_of_isAncestor h1
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
      simp only [p_top, p_bot, hle, ↓reduceIte]; exact h1
    · by_cases hle : T.dist r ps ≤ T.dist r pe
      · have h2le := hDFS.isTree.vertexLength_le_of_isAncestor h2
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2le
        have hadd := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp h2
        have hEq : pe = ps := hDFS.isTree.connected.dist_eq_zero_iff.mp (by omega)
        subst hEq
        simp only [p_top, p_bot, le_rfl, ↓reduceIte]
        exact hDFS.isTree.isAncestor_refl r _
      · simp only [p_top, p_bot, hle, ↓reduceIte]; exact h2
  have hl_u : hDFS.isTree.IsAncestor r l u :=
    ((hld.isAncestor_lca_iff u p_bot l).mp (hDFS.isTree.isAncestor_refl r l)).1
  have hl_bot : hDFS.isTree.IsAncestor r l p_bot :=
    ((hld.isAncestor_lca_iff u p_bot l).mp (hDFS.isTree.isAncestor_refl r l)).2
  have hchar : ∀ a : V, hDFS.isTree.IsAncestor r a u →
      (a ∈ (hDFS.isTree.uniquePath ps pe).support ↔
        hld.dfnVal p_top ≤ hld.dfnVal a ∧ hld.dfnVal a ≤ hld.dfnVal l) := by
    intro a hau
    have hmem_iff : a ∈ (hDFS.isTree.uniquePath ps pe).support ↔
        a ∈ (hDFS.isTree.uniquePath p_top p_bot).support := by
      by_cases hle : T.dist r ps ≤ T.dist r pe
      · have h1 : p_top = ps := by simp [p_top, hle]
        have h2 : p_bot = pe := by simp [p_bot, hle]
        rw [h1, h2]
      · have h1 : p_top = pe := by simp [p_top, hle]
        have h2 : p_bot = ps := by simp [p_bot, hle]
        rw [h1, h2, ← hDFS.isTree.uniquePath_reverse pe ps, Walk.support_reverse, List.mem_reverse]
    rw [hmem_iff]
    constructor
    · intro ha_on
      have hcat := hDFS.isTree.uniquePath_append_of_mem_support htb
      have ha_bot : hDFS.isTree.IsAncestor r a p_bot := by
        rw [IsTree.isAncestor_def, ← hcat, Walk.mem_support_append_iff]; exact Or.inr ha_on
      have htop_a : hDFS.isTree.IsAncestor r p_top a := by
        have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp htb
        have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp ha_bot
        have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support ha_on
        exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      have ha_l : hDFS.isTree.IsAncestor r a l :=
        (hld.isAncestor_lca_iff u p_bot a).mpr ⟨hau, ha_bot⟩
      exact ⟨((hld.dfn_subtree_iff p_top a).mp htop_a).1, ((hld.dfn_subtree_iff a l).mp ha_l).1⟩
    · rintro ⟨hlo, hhi⟩
      have htop_a : hDFS.isTree.IsAncestor r p_top a := by
        by_contra hnot
        have hlin : hDFS.isTree.IsAncestor r p_top a ∨ hDFS.isTree.IsAncestor r a p_top := by
          have hcat := hDFS.isTree.uniquePath_append_of_mem_support hu_desc
          have ham : a ∈ (hDFS.isTree.uniquePath r u).support := hau
          rw [← hcat, Walk.mem_support_append_iff] at ham
          rcases ham with hleft | hright
          · exact Or.inr hleft
          · left
            have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hu_desc
            have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hau
            have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hright
            exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        rcases hlin with h | h
        · exact hnot h
        · have hne : a ≠ p_top := fun hEq ↦ hnot (hEq ▸ hDFS.isTree.isAncestor_refl r _)
          have := hld.dfnVal_lt_of_isAncestor_ne h hne
          omega
      have ha_l : hDFS.isTree.IsAncestor r a l := by
        by_contra hnot
        have hlin : hDFS.isTree.IsAncestor r a l ∨ hDFS.isTree.IsAncestor r l a := by
          have hcat := hDFS.isTree.uniquePath_append_of_mem_support hl_u
          have ham : a ∈ (hDFS.isTree.uniquePath r u).support := hau
          rw [← hcat, Walk.mem_support_append_iff] at ham
          rcases ham with hleft | hright
          · exact Or.inl hleft
          · right
            have h1 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hl_u
            have h2 := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hau
            have h3 := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hright
            exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        rcases hlin with h | h
        · exact hnot h
        · have hne : l ≠ a := fun hEq ↦ hnot (hEq ▸ hDFS.isTree.isAncestor_refl r _)
          have := hld.dfnVal_lt_of_isAncestor_ne h hne
          omega
      have ha_bot : hDFS.isTree.IsAncestor r a p_bot := hDFS.isTree.isAncestor_trans ha_l hl_bot
      have hcat := hDFS.isTree.uniquePath_append_of_mem_support htb
      have hm : a ∈ (hDFS.isTree.uniquePath r p_bot).support := ha_bot
      rw [← hcat, Walk.mem_support_append_iff] at hm
      rcases hm with hleft | hright
      · have hEq : a = p_top := hDFS.isTree.isAncestor_antisymm hleft htop_a
        rw [hEq]
        exact (hDFS.isTree.uniquePath p_top p_bot).start_mem_support
      · exact hright
  have hqr := queryRangeOnD_spec (ancestorDfnArray_sorted hDFS hld u) (fun _ ↦ true)
    (hld.dfnVal p_top) (hld.dfnVal l) (decide (T.dist r ps ≤ T.dist r pe))
  have hdis0 : disallowedInRange (ancestorDfnArray G hDFS hld u) (fun _ ↦ true)
      (hld.dfnVal p_top) (hld.dfnVal l) = 0 := by
    simp [disallowedInRange]
  have hsize_le : (ancestorDfnArray G hDFS hld u).size ≤ Fintype.card V := by
    unfold ancestorDfnArray
    simp only [List.size_toArray]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hlog_le : Nat.log 2 (ancestorDfnArray G hDFS hld u).size ≤ Nat.log 2 (Fintype.card V) :=
    Nat.log_mono_right hsize_le
  have hlca_st : hld.lcaSteps u p_bot ≤ 2 * Nat.log 2 (Fintype.card V) + 1 :=
    hld.lcaSteps_le u p_bot
  refine ⟨?_, ?_⟩
  · apply isPathQueryAnswer_of_rangeScan hDFS hld had hu_desc hu_not hchar
    exact hqr.1
  · unfold queryDGeneral
    dsimp only
    have h2 := hqr.2
    dsimp only [p_top, p_bot, l] at h2 hdis0 hlca_st
    omega

/-- **Theorem `thm:D`** (`main.tex:276-279`): Given a DFS tree `T` of an undirected graph `G`,
the ancestor-adjacency data structure `D` occupies **exactly `m` words** (`∑ u, |D(u)| = m`), is
constructed in `n + 2 * m = O(m + n)` steps, and answers `Q(u, (p_s, p_e))` in `O(log n)` steps
(directly on `D(u)` in `≤ log₂ n + 2` steps for any solid sub-path, and in `≤ 3 log₂ n + 3` steps
for any ancestor-descendant path in `T`). -/
theorem theorem_D [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    let (D, buildSteps) := buildAncestorArrays hDFS hld
    (∑ u : V, (D u).size = G.edgeFinset.card) ∧
    buildSteps = Fintype.card V + 2 * G.edgeFinset.card ∧
    (∀ u ps pe : V,
      (hDFS.isTree.IsAncestor r ps pe ∨ hDFS.isTree.IsAncestor r pe ps) →
      hDFS.isTree.IsAncestor r (if T.dist r ps ≤ T.dist r pe then ps else pe) u →
      u ∉ (hDFS.isTree.uniquePath ps pe).support →
      IsPathQueryAnswer G hDFS.isTree u ps pe (queryDGeneral hDFS hld u ps pe).1 ∧
      (queryDGeneral hDFS hld u ps pe).2 ≤ 3 * Nat.log 2 (Fintype.card V) + 3) ∧
    (∀ u ps pe : V,
      hld.pathTop ps = hld.pathTop pe →
      hDFS.isTree.IsAncestor r (if T.dist r ps ≤ T.dist r pe then ps else pe) u →
      u ∉ (hDFS.isTree.uniquePath ps pe).support →
      IsPathQueryAnswer G hDFS.isTree u ps pe (queryDSolid hDFS hld u ps pe).1 ∧
      (queryDSolid hDFS hld u ps pe).2 ≤ Nat.log 2 (Fintype.card V) + 2) := by
  obtain ⟨hD, hst⟩ := buildAncestorArrays_spec hDFS hld
  refine ⟨?_, hst, ?_, ?_⟩
  · change ∑ u : V, ((buildAncestorArrays hDFS hld).1 u).size = G.edgeFinset.card
    have hEq : (fun u ↦ ((buildAncestorArrays hDFS hld).1 u).size) =
        fun u ↦ (ancestorDfnArray G hDFS hld u).size := funext fun u ↦ congrArg Array.size (hD u)
    rw [hEq]
    exact sum_ancestorDfnArray_size hDFS hld
  · intro u ps pe had hdesc hnot
    exact queryDGeneral_spec hDFS hld had hdesc hnot
  · intro u ps pe hsame hdesc hnot
    exact queryDSolid_spec hDFS hld hsame hdesc hnot

end QueryD

/-! ### Fractionally Cascaded `D` and Descendant Batch Queries (`main.tex:305-316`) -/

section CascadedD

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {r : V}

/-- Indexed family of ancestor-adjacency arrays ordered by heavy-first `dfn`:
`dfnIndexedD i = D(v(i))`. -/
noncomputable def dfnIndexedD (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (i : Fin (Fintype.card V)) : Array ℕ :=
  ancestorDfnArray G hDFS hld (hld.vertexOfDfn i)

theorem dfnIndexedD_eq (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (i : Fin (Fintype.card V)) :
    dfnIndexedD hDFS hld i = ancestorDfnArray G hDFS hld (hld.vertexOfDfn i) := by
  rfl

theorem dfnIndexedD_size_le (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (i : Fin (Fintype.card V)) :
    (dfnIndexedD hDFS hld i).size ≤ Fintype.card V := by
  unfold dfnIndexedD ancestorDfnArray
  simp only [List.size_toArray]
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem dfnIndexedD_sorted (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (i : Fin (Fintype.card V)) :
    IsSortedArray (dfnIndexedD hDFS hld i) :=
  ancestorDfnArray_sorted hDFS hld (hld.vertexOfDfn i)

theorem cumulativeSize_dfnIndexedD [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    cumulativeSize (dfnIndexedD hDFS hld) = G.edgeFinset.card := by
  rw [cumulativeSize_eq_sum]
  unfold dfnIndexedD
  rw [Fintype.sum_equiv hld.vertexOfDfn _ (fun u ↦ (ancestorDfnArray G hDFS hld u).size)
    (fun _ ↦ rfl)]
  exact sum_ancestorDfnArray_size hDFS hld

/-- Build the fractionally cascaded `D` structure (`main.tex:313`). -/
noncomputable def buildCascadedD (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) : FractionalCascading ℕ (Fintype.card V) × ℕ :=
  buildFC (dfnIndexedD hDFS hld)

theorem buildCascadedD_bounds [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) :
    let (fc, steps) := buildCascadedD hDFS hld
    FCValid (dfnIndexedD hDFS hld) fc ∧
    fc.totalEntries ≤ 2 * G.edgeFinset.card ∧
    fc.wordSize ≤ 6 * G.edgeFinset.card + Fintype.card V ∧
    steps ≤ 13 * G.edgeFinset.card + Fintype.card V := by
  have hsort := dfnIndexedD_sorted hDFS hld
  have hcum := cumulativeSize_dfnIndexedD hDFS hld
  refine ⟨buildFC_valid hsort, ?_, ?_, ?_⟩
  · rw [← hcum]
    exact buildFC_totalEntries_le hsort
  · rw [← hcum]
    exact buildFC_wordSize_le hsort
  · rw [← hcum]
    exact buildFC_steps_le hsort

private noncomputable def queryDescendantBatchGo (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r) (isActiveVert : ℕ → Bool)
    (isAllowed : ℕ → ℕ → Bool) (loDfn hiDfn : ℕ) (towardHi : Bool) (startIdx : ℕ) :
    ℕ → List ℕ → List (Option ℕ) × ℕ
  | _, [] => ([], 0)
  | j, idx :: rest =>
    let (tailAns, tailSt) :=
      queryDescendantBatchGo hDFS hld isActiveVert isAllowed loDfn hiDfn towardHi startIdx
        (j + 1) rest
    if !isActiveVert (startIdx + j) then
      (none :: tailAns, 1 + tailSt)
    else if hj : startIdx + j < Fintype.card V then
      let Du := dfnIndexedD hDFS hld ⟨startIdx + j, hj⟩
      if hidx : idx ≤ Du.size then
        let (ans, scSt) := scanValidFromIdx Du (isAllowed (startIdx + j)) loDfn hiDfn
          idx hidx towardHi
        (ans :: tailAns, scSt + tailSt)
      else (none :: tailAns, 1 + tailSt)
    else (none :: tailAns, 1 + tailSt)

/-- Fault-aware batch descendant query over `dfn` range `[startIdx, startIdx + k]`
(`main.tex:309-316`, `386`) using fractionally cascaded `D`. Inactive (failed) vertices
(`isActiveVert d = false`) are skipped in `O(1)` without scanning `D(v(d))`; for active vertices,
`answers[j]` is the extremal allowed `dfn ∈ [loDfn, hiDfn]` in `D(v(startIdx + j))`. -/
noncomputable def queryDescendantBatch (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r)
    (fc : FractionalCascading ℕ (Fintype.card V))
    (isActiveVert : ℕ → Bool) (isAllowed : ℕ → ℕ → Bool)
    (loDfn hiDfn : ℕ) (towardHi : Bool)
    (startIdx k : ℕ) (hik : startIdx + k < Fintype.card V) :
    List (Option ℕ) × ℕ :=
  let (idxs, fcSteps) :=
    if towardHi then queryFCUpper fc hiDfn startIdx k hik
    else queryFCLower fc loDfn startIdx k hik
  let (ansList, scanSteps) :=
    queryDescendantBatchGo hDFS hld isActiveVert isAllowed loDfn hiDfn towardHi startIdx 0 idxs
  (ansList, fcSteps + scanSteps)

/-- Correctness and `O(log m + k + #skipped_active)` step bound for `queryDescendantBatch`. -/
theorem queryDescendantBatch_spec [DecidableRel G.Adj] (hDFS : G.IsDFSTreeAt T r)
    (hld : HeavyLightDecomp hDFS.isTree r)
    (isActiveVert : ℕ → Bool) (isAllowed : ℕ → ℕ → Bool)
    (loDfn hiDfn : ℕ) (towardHi : Bool)
    (startIdx k : ℕ) (hik : startIdx + k < Fintype.card V) :
    let fc := (buildCascadedD hDFS hld).1
    let res := queryDescendantBatch hDFS hld fc isActiveVert isAllowed loDfn hiDfn towardHi
      startIdx k hik
    res.1.length = k + 1 ∧
    (∀ j (hj : j ≤ k) (hjl : j < res.1.length),
      if isActiveVert (startIdx + j) then
        IsRangeScanAnswer (dfnIndexedD hDFS hld ⟨startIdx + j, by omega⟩)
          (isAllowed (startIdx + j)) loDfn hiDfn towardHi res.1[j]
      else res.1[j] = none) ∧
    res.2 ≤ Nat.log 2 (2 * G.edgeFinset.card) + 4 * k + 3 +
      ∑ j : Fin (k + 1),
        if isActiveVert (startIdx + j.val) then
          disallowedInRange (dfnIndexedD hDFS hld ⟨startIdx + j.val, by omega⟩)
            (isAllowed (startIdx + j.val)) loDfn hiDfn
        else 0 := by
  intro fc
  have hsort := dfnIndexedD_sorted hDFS hld
  have hcum := cumulativeSize_dfnIndexedD hDFS hld
  obtain ⟨_, _, _, hq⟩ := fractional_cascading_lemma (dfnIndexedD hDFS hld) hsort
  have hq' := hq (if towardHi then hiDfn else loDfn) startIdx k hik
  set idxs := (if towardHi then queryFCUpper fc hiDfn startIdx k hik
    else queryFCLower fc loDfn startIdx k hik).1
  set fcSteps := (if towardHi then queryFCUpper fc hiDfn startIdx k hik
    else queryFCLower fc loDfn startIdx k hik).2
  have hidxs_len : idxs.length = k + 1 := by
    dsimp only [idxs, fc, buildCascadedD]
    cases towardHi
    · exact hq'.1
    · exact hq'.2.1
  have hfcSteps_le : fcSteps ≤ Nat.log 2 (2 * G.edgeFinset.card) + 3 * k + 2 := by
    dsimp only [fcSteps, fc, buildCascadedD]
    rw [← hcum]
    cases towardHi
    · exact hq'.2.2.1
    · exact hq'.2.2.2.1
  have hidxs_spec : ∀ j (hj : j ≤ k) (hjl : j < idxs.length),
      if towardHi then IsUpperBound (dfnIndexedD hDFS hld ⟨startIdx + j, by omega⟩) hiDfn idxs[j]
      else IsLowerBound (dfnIndexedD hDFS hld ⟨startIdx + j, by omega⟩) loDfn idxs[j] := by
    intro j hj hjl
    cases towardHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hidxs_len hjl ⊢
      exact hq'.2.2.2.2.1 j hj hjl
    · simp only [↓reduceIte] at hidxs_len hjl ⊢
      exact hq'.2.2.2.2.2 j hj hjl
  let go := queryDescendantBatchGo hDFS hld isActiveVert isAllowed loDfn hiDfn towardHi startIdx
  have hgo : ∀ (l : List ℕ) (off : ℕ) (hoff : startIdx + off + l.length ≤ Fintype.card V),
      (∀ t (ht : t < l.length),
        if towardHi then
          IsUpperBound (dfnIndexedD hDFS hld ⟨startIdx + (off + t), by omega⟩) hiDfn l[t]
        else
          IsLowerBound (dfnIndexedD hDFS hld ⟨startIdx + (off + t), by omega⟩) loDfn l[t]) →
      (go off l).1.length = l.length ∧
      (∀ t (ht : t < l.length) (ht' : t < (go off l).1.length),
        if isActiveVert (startIdx + (off + t)) then
          IsRangeScanAnswer (dfnIndexedD hDFS hld ⟨startIdx + (off + t), by omega⟩)
            (isAllowed (startIdx + (off + t))) loDfn hiDfn towardHi (go off l).1[t]
        else (go off l).1[t] = none) ∧
      (go off l).2 ≤ l.length + ∑ t : Fin l.length,
        if isActiveVert (startIdx + (off + t.val)) then
          disallowedInRange (dfnIndexedD hDFS hld ⟨startIdx + (off + t.val), by omega⟩)
            (isAllowed (startIdx + (off + t.val))) loDfn hiDfn
        else 0 := by
    intro l
    induction l with
    | nil =>
      intro off _ _
      simp [go, queryDescendantBatchGo]
    | cons x xs ih =>
      intro off hoff hxs
      have hj : startIdx + off < Fintype.card V := by simp at hoff; omega
      have hx0 := hxs 0 (by simp)
      simp only [add_zero, List.getElem_cons_zero] at hx0
      have hidx_le : x ≤ (dfnIndexedD hDFS hld ⟨startIdx + off, hj⟩).size := by
        cases towardHi
        · exact hx0.1
        · exact hx0.1
      have htail := ih (off + 1) (by simp at hoff ⊢; omega) (fun t ht ↦ by
        have h := hxs (t + 1) (by simp; omega)
        have hEq : off + (t + 1) = off + 1 + t := by omega
        simpa [hEq] using h)
      have hoff' : startIdx + off + (xs.length + 1) ≤ Fintype.card V := by
        simpa [List.length_cons] using hoff
      have hsum_split :
          (∑ t : Fin (x :: xs).length,
            if isActiveVert (startIdx + (off + t.val)) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨startIdx + (off + t.val), by have := t.isLt; omega⟩)
                (isAllowed (startIdx + (off + t.val))) loDfn hiDfn
            else 0) =
          (if isActiveVert (startIdx + off) then
            disallowedInRange (dfnIndexedD hDFS hld ⟨startIdx + off, hj⟩)
              (isAllowed (startIdx + off)) loDfn hiDfn
          else 0) +
          ∑ t : Fin xs.length,
            if isActiveVert (startIdx + (off + 1 + t.val)) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨startIdx + (off + 1 + t.val), by have := t.isLt; omega⟩)
                (isAllowed (startIdx + (off + 1 + t.val))) loDfn hiDfn
            else 0 := by
        change (∑ t : Fin (xs.length + 1),
            if isActiveVert (startIdx + (off + t.val)) then
              disallowedInRange
                (dfnIndexedD hDFS hld ⟨startIdx + (off + t.val), by have := t.isLt; omega⟩)
                (isAllowed (startIdx + (off + t.val))) loDfn hiDfn
            else 0) = _
        rw [Fin.sum_univ_succ]
        congr 1
        apply Finset.sum_congr rfl
        intro t _
        have hEq : off + t.succ.val = off + 1 + t.val := by simp; omega
        simp only [hEq]
      cases hact : isActiveVert (startIdx + off) with
      | false =>
        have hgo_eq : go off (x :: xs) =
            (none :: (go (off + 1) xs).1, 1 + (go (off + 1) xs).2) := by
          simp [go, queryDescendantBatchGo, hact]
        rw [hgo_eq]
        refine ⟨by simp [htail.1], fun t ht ht' ↦ ?_, ?_⟩
        · cases t with
          | zero => simp [hact]
          | succ t' =>
            have ht'' : t' < xs.length := by simp at ht; omega
            have h1 := htail.2.1 t' ht'' (by simp [htail.1]; omega)
            have hEq : off + (t' + 1) = off + 1 + t' := by omega
            simpa only [List.getElem_cons_succ, hEq] using h1
        · dsimp only
          rw [hsum_split, List.length_cons]
          have h2 := htail.2.2
          omega
      | true =>
        have hsc := scanValidFromIdx_spec (dfnIndexedD hDFS hld ⟨startIdx + off, hj⟩)
          (hsort ⟨startIdx + off, hj⟩) (isAllowed (startIdx + off)) loDfn hiDfn x hidx_le
          towardHi hx0
        have hgo_eq : go off (x :: xs) =
            ((scanValidFromIdx (dfnIndexedD hDFS hld ⟨startIdx + off, hj⟩)
                (isAllowed (startIdx + off)) loDfn hiDfn x hidx_le towardHi).1 ::
                (go (off + 1) xs).1,
              (scanValidFromIdx (dfnIndexedD hDFS hld ⟨startIdx + off, hj⟩)
                (isAllowed (startIdx + off)) loDfn hiDfn x hidx_le towardHi).2 +
                (go (off + 1) xs).2) := by
          simp [go, queryDescendantBatchGo, hact, hj, hidx_le]
        rw [hgo_eq]
        refine ⟨by simp [htail.1], fun t ht ht' ↦ ?_, ?_⟩
        · cases t with
          | zero =>
            simp only [add_zero, List.getElem_cons_zero, hact, ↓reduceIte]
            exact hsc.1
          | succ t' =>
            have ht'' : t' < xs.length := by simp at ht; omega
            have h1 := htail.2.1 t' ht'' (by simp [htail.1]; omega)
            have hEq : off + (t' + 1) = off + 1 + t' := by omega
            simpa only [List.getElem_cons_succ, hEq] using h1
        · dsimp only
          rw [hsum_split, List.length_cons]
          simp only [hact, ↓reduceIte]
          have h1 := hsc.2
          have h2 := htail.2.2
          omega
  have hres := hgo idxs 0 (by omega) (fun t ht ↦ by
    have h := hidxs_spec t (by omega) ht
    simpa only [zero_add] using h)
  have hqb : queryDescendantBatch hDFS hld fc isActiveVert isAllowed loDfn hiDfn towardHi
      startIdx k hik = ((go 0 idxs).1, fcSteps + (go 0 idxs).2) := rfl
  rw [hqb]
  refine ⟨by rw [hres.1, hidxs_len], fun j hj hjl ↦ ?_, ?_⟩
  · have h := hres.2.1 j (by omega) hjl
    simpa only [zero_add] using h
  · have hsum_fin :
        (∑ t : Fin idxs.length,
          if isActiveVert (startIdx + (0 + t.val)) then
            disallowedInRange (dfnIndexedD hDFS hld ⟨startIdx + (0 + t.val), by omega⟩)
              (isAllowed (startIdx + (0 + t.val))) loDfn hiDfn
          else 0) =
        (∑ j : Fin (k + 1),
          if isActiveVert (startIdx + j.val) then
            disallowedInRange (dfnIndexedD hDFS hld ⟨startIdx + j.val, by omega⟩)
              (isAllowed (startIdx + j.val)) loDfn hiDfn
          else 0) := by
      refine Finset.sum_equiv (finCongr hidxs_len) (fun _ ↦ by simp) (fun t _ ↦ ?_)
      simp
    have h2 := hres.2.2
    rw [hsum_fin, hidxs_len] at h2
    omega

end CascadedD

end Papers.arxiv_1810_01726
