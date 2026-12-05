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

public import PaperLib.Combinatorics.SimpleGraph.DFSTree
public import Papers.arxiv_1810_01726.BinarySearch
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Super-Root Augmentation, Heavy-Light Decomposition, and Shallow Tree Representation

This module formalizes Sections 2.1, 2.2, and 3 of `arXiv:1810.01726`:

1. **Super-root augmentation (`main.tex:65-68`)**: adjoining a dummy vertex `none : Option V`
   connected to every vertex of `G : SimpleGraph V` produces a connected graph `augmentGraph G`
   whose DFS trees rooted at `none` restrict on each child subtree to a DFS tree of the
   corresponding connected component of `G`.
2. **Parent-map trees (`parentMapGraph`, `isTree_parentMapGraph`)**: reusable construction turning
   any well-founded ranked parent pointer map into a `SimpleGraph.IsTree`.
3. **Heavy-Light Decomposition (`main.tex:90-96`, `174-175`)**: `HeavyLightDecomp hT r`, subtree
   halving across dashed edges (`2 * subtreeSize z < subtreeSize y`), and the logarithmic dashed
   depth bound `≤ Nat.log 2 (Fintype.card V)`.
4. **Shallow Tree Representation (`def:shallow-tree`, `main.tex:156-162`) and Ancestor-Descendant
   Lemma (`lem:anc-des`, `main.tex:183-187`)**: collapsing each solid path into a super-vertex
   (`ShallowNode`), proving `shallowTree.IsTree`, depth bound `≤ Nat.log 2 n`, and Lemma
   `lem:anc-des` via `SimpleGraph.isDFSTreeAt_iff_no_cross_edges`.

## Main definitions

- `Papers.arxiv_1810_01726.augmentGraph`: super-root augmented graph on `Option V`.
- `Papers.arxiv_1810_01726.parentMapGraph`: rooted tree induced by a ranked parent map.
- `Papers.arxiv_1810_01726.subtreeSize`: rooted subtree cardinality `|T(v)|`.
- `Papers.arxiv_1810_01726.HeavyLightDecomp`: heavy-light decomposition of a finite rooted tree.
- `Papers.arxiv_1810_01726.HeavyLightDecomp.shallowTree`: shallow tree `S` (`def:shallow-tree`).

## Main results

- `Papers.arxiv_1810_01726.augmentGraph_connected`,
  `Papers.arxiv_1810_01726.augmentGraph_dfs_component_eq_reachable`,
  `Papers.arxiv_1810_01726.augmentGraph_dfs_component_isDFSTreeAt`: super-root DFS forest
  reduction (`main.tex:65-68`).
- `Papers.arxiv_1810_01726.isTree_parentMapGraph`,
  `Papers.arxiv_1810_01726.parentMapGraph_dist_eq_depth`: parent-map tree characterization.
- `Papers.arxiv_1810_01726.HeavyLightDecomp.shallowTree_isTree`,
  `Papers.arxiv_1810_01726.HeavyLightDecomp.shallowTree_dist_le_log`: shallow tree structure and
  depth bound `≤ Nat.log 2 n` (`main.tex:156-175`).
- `Papers.arxiv_1810_01726.shallow_anc_des_lemma`: **Lemma `lem:anc-des`** (`main.tex:183-187`).
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Super-Root Augmentation (`main.tex:65-68`) -/

section SuperRoot

variable {V : Type*}

/-- Super-root augmentation of an undirected graph `G` (`main.tex:65-68`): adds a dummy root
`none : Option V` connected to every vertex `some v`. -/
@[expose] def augmentGraph (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, some _ => True
    | some _, none => True
    | some u, some v => G.Adj u v
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

theorem augmentGraph_adj_none_none (G : SimpleGraph V) :
    ¬ (augmentGraph G).Adj none none := id

@[simp]
theorem augmentGraph_adj_none_some (G : SimpleGraph V) (v : V) :
    (augmentGraph G).Adj none (some v) := trivial

@[simp]
theorem augmentGraph_adj_some_none (G : SimpleGraph V) (u : V) :
    (augmentGraph G).Adj (some u) none := trivial

@[simp]
theorem augmentGraph_adj_some_some (G : SimpleGraph V) (u v : V) :
    (augmentGraph G).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

/-- The super-root augmented graph is always connected (`main.tex:67`). -/
theorem augmentGraph_connected (G : SimpleGraph V) : (augmentGraph G).Connected := by
  have hnone : ∀ x : Option V, (augmentGraph G).Reachable none x := by
    rintro (_ | x)
    · exact Reachable.refl none
    · exact Adj.reachable (by trivial)
  exact ⟨fun u v ↦ (hnone u).symm.trans (hnone v)⟩

private lemma walk_support_eq_cons_tail {α : Type*} {G : SimpleGraph α} {a b : α}
    (p : G.Walk a b) : p.support = a :: p.support.tail := by
  cases p <;> rfl

/-- Every vertex in a child subtree of the dummy root `none` in a DFS tree of `augmentGraph G`
belongs to the exact connected component of that child in `G` (`main.tex:67-68`). -/
theorem augmentGraph_dfs_component_eq_reachable [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph (Option V)} (hDFS : (augmentGraph G).IsDFSTreeAt T none)
    {c : V} (hc : hDFS.isTree.IsChild none none (some c)) (v : V) :
    hDFS.isTree.IsAncestor none (some c) (some v) ↔ G.Reachable c v := by
  have hNoCross := (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2
  constructor
  · intro hanc
    have hnotnone : none ∉ (hDFS.isTree.uniquePath (some c) (some v)).support := by
      intro hmem
      have hconcat := hDFS.isTree.uniquePath_append_of_mem_support hanc
      have hnodup := (hDFS.isTree.uniquePath_isPath none (some v)).support_nodup
      rw [← hconcat] at hnodup
      have hne : some c ≠ none := Option.some_ne_none c
      have hstart : none ∈ (hDFS.isTree.uniquePath none (some c)).support :=
        (hDFS.isTree.uniquePath none (some c)).start_mem_support
      have htail : none ∈ (hDFS.isTree.uniquePath (some c) (some v)).support.tail := by
        rw [walk_support_eq_cons_tail, List.mem_cons] at hmem
        rcases hmem with hEq | htl
        · exact False.elim (hne hEq.symm)
        · exact htl
      rw [Walk.support_append, List.nodup_append] at hnodup
      exact hnodup.2.2 none hstart none htail rfl
    have hreach : ∀ {a b : Option V} (p : T.Walk a b),
        (∀ x ∈ p.support, x ≠ none) →
        ∀ (u w : V), a = some u → b = some w → G.Reachable u w := by
      intro a b p
      induction p with
      | nil =>
        intro _ u w hu hw
        cases hu.symm.trans hw
        exact Reachable.refl u
      | @cons x y z hadj rest ih =>
        intro hne u w hx hz
        have hyne : y ≠ none := hne y (by simp)
        cases hy : y with
        | none => exact (hyne hy).elim
        | some y' =>
          have hadjG : G.Adj u y' := by
            have hle : (augmentGraph G).Adj x y := hDFS.le hadj
            rw [hx, hy] at hle
            exact hle
          have hrest : G.Reachable y' w :=
            ih (fun t ht ↦ hne t (List.mem_cons_of_mem x ht)) y' w hy hz
          exact hadjG.reachable.trans hrest
    exact hreach (hDFS.isTree.uniquePath (some c) (some v))
      (fun x hx hEq ↦ hnotnone (hEq ▸ hx)) c v rfl rfl
  · intro hreach
    obtain ⟨w⟩ := hreach
    have hstep : ∀ {a b : V} (p : G.Walk a b),
        hDFS.isTree.IsAncestor none (some c) (some a) →
        hDFS.isTree.IsAncestor none (some c) (some b) := by
      intro a b p
      induction p with
      | nil => intro h; exact h
      | @cons x y z hadj rest ih =>
        intro hcx
        apply ih
        have hadjAug : (augmentGraph G).Adj (some x) (some y) := hadj
        rcases hNoCross (some x) (some y) hadjAug with hxy | hyx
        · exact hDFS.isTree.isAncestor_trans hcx hxy
        · have hyne : some y ≠ none := Option.some_ne_none y
          have hdist_c : T.dist none (some c) = 1 := by
            have h := hc.vertexLength_eq
            simpa [SimpleGraph.vertexLength_def] using h
          have hdist_y : 1 ≤ T.dist none (some y) := by
            have hpos := hDFS.isTree.connected.pos_dist_of_ne hyne.symm
            omega
          have hconcat_x := hDFS.isTree.uniquePath_append_of_mem_support hcx
          have hy_mem : some y ∈ (hDFS.isTree.uniquePath none (some x)).support := hyx
          rw [← hconcat_x, Walk.mem_support_append_iff] at hy_mem
          rcases hy_mem with hcy | hcy
          · have hdist_le := hDFS.isTree.vertexLength_le_of_isAncestor hcy
            rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, hdist_c] at hdist_le
            have hadd := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hcy
            have hzero : T.dist (some y) (some c) = 0 := by omega
            have hEq : some y = some c := hDFS.isTree.connected.dist_eq_zero_iff.mp hzero
            rw [hEq]
            exact hDFS.isTree.isAncestor_refl none (some c)
          · have hc_on := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hcx
            have hy_on := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hyx
            have hcy_path := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hcy
            exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
    exact hstep w (hDFS.isTree.isAncestor_refl none (some c))

private lemma mem_support_induce_iff {α : Type*} {G : SimpleGraph α} {S : Set α}
    {a b : α} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S) (x : S) :
    x ∈ (p.induce S hp).support ↔ x.1 ∈ p.support := by
  induction p with
  | nil => simp [Walk.induce, Subtype.ext_iff]
  | cons _ rest ih =>
    simp only [Walk.induce, Walk.support_cons, List.mem_cons, Subtype.ext_iff]
    exact or_congr_right (ih (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)))

private lemma isPath_induce {α : Type*} {G : SimpleGraph α} {S : Set α}
    {a b : α} {p : G.Walk a b} (hp_path : p.IsPath) (hp : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hp).IsPath := by
  rw [Walk.isPath_def] at hp_path ⊢
  induction p with
  | nil => simp [Walk.induce]
  | cons _ rest ih =>
    simp only [Walk.induce, Walk.support_cons, List.nodup_cons] at hp_path ⊢
    refine ⟨fun hmem ↦ hp_path.1 ((mem_support_induce_iff rest _ _).mp hmem),
      ih hp_path.2 (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))⟩

/-- Restricting a DFS tree `T` of `augmentGraph G` rooted at `none` to any child subtree `T(some c)`
yields a DFS tree of the induced connected component of `c` in `G` (`main.tex:67-68`). -/
theorem augmentGraph_dfs_component_isDFSTreeAt [Finite V] {G : SimpleGraph V}
    {T : SimpleGraph (Option V)} (hDFS : (augmentGraph G).IsDFSTreeAt T none) (c : V) :
    let S : Set (Option V) := hDFS.isTree.sector none (some c)
    ((augmentGraph G).induce S).IsDFSTreeAt (T.induce S)
      ⟨some c, hDFS.isTree.self_mem_sector none (some c)⟩ := by
  intro S
  have hcS : some c ∈ S := hDFS.isTree.self_mem_sector none (some c)
  have hmemS_fn : ∀ (w : Option V), w ∈ S →
      ∀ z ∈ (hDFS.isTree.uniquePath (some c) w).support, z ∈ S := by
    intro w hw z hz
    have hconcat := hDFS.isTree.uniquePath_append_of_mem_support hw
    have hz_anc : hDFS.isTree.IsAncestor none z w := by
      rw [IsTree.isAncestor_def, ← hconcat, Walk.mem_support_append_iff]
      exact Or.inr hz
    have hdist_cx := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hw
    have hdist_zw := hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mp hz_anc
    have hdist_czw := hDFS.isTree.dist_add_dist_eq_of_mem_uniquePath_support hz
    exact hDFS.isTree.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  have : Nonempty S := ⟨⟨some c, hcS⟩⟩
  have hconn : (T.induce S).Connected := by
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    have hreach_c : ∀ (w : Option V) (hw : w ∈ S),
        (T.induce S).Reachable ⟨some c, hcS⟩ ⟨w, hw⟩ :=
      fun w hw ↦ ⟨(hDFS.isTree.uniquePath (some c) w).induce S (hmemS_fn w hw)⟩
    exact (hreach_c u hu).symm.trans (hreach_c v hv)
  have hTS : (T.induce S).IsTree := by
    refine ⟨hconn, fun v p hp ↦ ?_⟩
    let f : T.induce S →g T := ⟨Subtype.val, fun h ↦ h⟩
    have htrail : (p.map f).IsTrail :=
      ⟨by rw [Walk.edges_map]
          exact hp.edges_nodup.map (Sym2.map.injective Subtype.val_injective)⟩
    have hne : p.map f ≠ .nil := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons _ _ => simp
    have hnodup : (p.map f).support.tail.Nodup := by
      rw [Walk.support_map]
      have htail : (p.support.map f).tail = p.support.tail.map f := by
        cases p <;> rfl
      rw [htail]
      exact hp.support_nodup.map Subtype.val_injective
    exact hDFS.isTree.isAcyclic (p.map f) ⟨⟨htrail, hne⟩, hnodup⟩
  rw [isDFSTreeAt_iff_no_cross_edges]
  refine ⟨hTS, fun _ _ h ↦ hDFS.le h, ?_⟩
  have hanc_ind : ∀ u v : S, hDFS.isTree.IsAncestor none u.1 v.1 →
      hTS.IsAncestor ⟨some c, hcS⟩ u v := by
    intro u v huv
    let hpath := hDFS.isTree.uniquePath (some c) v.1
    have hp_path : (hpath.induce S (hmemS_fn v.1 v.2)).IsPath :=
      isPath_induce (hDFS.isTree.uniquePath_isPath (some c) v.1) _
    have hup_eq : hTS.uniquePath ⟨some c, hcS⟩ v = hpath.induce S (hmemS_fn v.1 v.2) :=
      (hTS.uniquePath_eq_of_isPath hp_path).symm
    rw [IsTree.isAncestor_def, hup_eq, mem_support_induce_iff]
    have hconcat := hDFS.isTree.uniquePath_append_of_mem_support v.2
    have hu_mem : u.1 ∈ (hDFS.isTree.uniquePath none v.1).support := huv
    rw [← hconcat, Walk.mem_support_append_iff] at hu_mem
    rcases hu_mem with hleft | hright
    · have hEq : u.1 = some c := hDFS.isTree.isAncestor_antisymm hleft u.2
      rw [hEq]
      exact hpath.start_mem_support
    · exact hright
  have hNoCross := (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2
  intro u v huv
  rcases hNoCross u.1 v.1 huv with h | h
  · exact Or.inl (hanc_ind u v h)
  · exact Or.inr (hanc_ind v u h)

end SuperRoot

/-! ### Trees Induced by Ranked Parent Maps -/

section ParentMapTree

variable {α : Type*}

/-- Undirected simple graph induced by a parent map `parent : α → α` with root `root`. -/
@[expose] def parentMapGraph (root : α) (parent : α → α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ((y ≠ root ∧ parent y = x) ∨ (x ≠ root ∧ parent x = y))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem parentMapGraph_adj_iff (root : α) (parent : α → α) (x y : α) :
    (parentMapGraph root parent).Adj x y ↔
      x ≠ y ∧ ((y ≠ root ∧ parent y = x) ∨ (x ≠ root ∧ parent x = y)) := Iff.rfl

/-- Depth of `x` under a strictly decreasing ranked parent map. -/
noncomputable def parentDepth (root : α) (parent : α → α) (rank : α → ℕ)
    (hrank : ∀ x, x ≠ root → rank (parent x) < rank x) (x : α) : ℕ := by
  classical
  exact if hx : x = root then 0 else parentDepth root parent rank hrank (parent x) + 1
termination_by rank x
decreasing_by exact hrank x hx

theorem parentDepth_root (root : α) (parent : α → α) (rank : α → ℕ)
    (hrank : ∀ x, x ≠ root → rank (parent x) < rank x) :
    parentDepth root parent rank hrank root = 0 := by
  classical
  rw [parentDepth]
  simp

theorem parentDepth_ne_root (root : α) (parent : α → α) (rank : α → ℕ)
    (hrank : ∀ x, x ≠ root → rank (parent x) < rank x) {x : α} (hx : x ≠ root) :
    parentDepth root parent rank hrank x =
      parentDepth root parent rank hrank (parent x) + 1 := by
  classical
  rw [parentDepth]
  simp [hx]

/-- Every strictly rank-decreasing parent map with a unique root induces a `SimpleGraph.IsTree`. -/
theorem isTree_parentMapGraph (root : α) (parent : α → α) (rank : α → ℕ)
    (hrank : ∀ x, x ≠ root → rank (parent x) < rank x) :
    (parentMapGraph root parent).IsTree := by
  classical
  have hneα : Nonempty α := ⟨root⟩
  have hreach_root : ∀ x : α, (parentMapGraph root parent).Reachable x root := by
    intro x
    induction h : rank x using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases hx : x = root
      · subst hx; exact Reachable.refl x
      · have hlt := hrank x hx
        have hne : x ≠ parent x := fun hEq ↦ by rw [← hEq] at hlt; omega
        have hadj : (parentMapGraph root parent).Adj x (parent x) :=
          ⟨hne, Or.inr ⟨hx, rfl⟩⟩
        exact hadj.reachable.trans (ih (rank (parent x)) (h ▸ hlt) (parent x) rfl)
  refine ⟨⟨fun u v ↦ (hreach_root u).trans (hreach_root v).symm⟩, ?_⟩
  intro u c hc
  have hsup_ne : c.support.toFinset.Nonempty :=
    ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image c.support.toFinset rank hsup_ne
  have hv_sup : v ∈ c.support := List.mem_toFinset.mp hv_mem
  let c' := c.rotate v hv_sup
  have hc' : c'.IsCycle := hc.rotate hv_sup
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  have hnotnil : ¬ c'.Nil := by
    rw [← Walk.length_eq_zero_iff]
    omega
  have hrev_notnil : ¬ c'.reverse.Nil := by
    rw [← Walk.length_eq_zero_iff, Walk.length_reverse]
    omega
  let a := c'.snd
  let b := c'.reverse.snd
  have hva : (parentMapGraph root parent).Adj v a := c'.adj_snd hnotnil
  have hvb : (parentMapGraph root parent).Adj v b := c'.reverse.adj_snd hrev_notnil
  have ha_mem : a ∈ c.support := by
    have : a ∈ c'.support := c'.getVert_mem_support 1
    exact (Walk.mem_support_rotate_iff c v hv_sup).mp this
  have hb_mem : b ∈ c.support := by
    have h1 : b ∈ c'.reverse.support := c'.reverse.getVert_mem_support 1
    rw [Walk.support_reverse, List.mem_reverse] at h1
    exact (Walk.mem_support_rotate_iff c v hv_sup).mp h1
  have hra : rank a ≤ rank v := hv_max a (List.mem_toFinset.mpr ha_mem)
  have hrb : rank b ≤ rank v := hv_max b (List.mem_toFinset.mpr hb_mem)
  have hpa : parent v = a := by
    rcases hva.2 with ⟨ha0, hEq⟩ | ⟨_, hEq⟩
    · have := hrank a ha0; rw [hEq] at this; omega
    · exact hEq
  have hpb : parent v = b := by
    rcases hvb.2 with ⟨hb0, hEq⟩ | ⟨_, hEq⟩
    · have := hrank b hb0; rw [hEq] at this; omega
    · exact hEq
  have hab : a = b := hpa.symm.trans hpb
  have hnodup : c'.support.tail.Nodup := hc'.support_nodup
  have hlen_tail : c'.support.tail.length = c'.length := by
    simp [Walk.length_support]
  have hget1 : c'.support.tail[0]'(by omega) = a := by
    rw [List.getElem_tail]
    exact (Walk.getVert_eq_support_getElem c' (by omega : 1 ≤ c'.length)).symm
  have hgetLast : c'.support.tail[c'.length - 2]'(by omega) = b := by
    have hrev : b = c'.getVert (c'.length - 1) := by
      change c'.reverse.getVert 1 = c'.getVert (c'.length - 1)
      rw [Walk.getVert_reverse]
    rw [List.getElem_tail, hrev]
    have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
    simp only [hidx]
    exact (Walk.getVert_eq_support_getElem c' (by omega : c'.length - 1 ≤ c'.length)).symm
  have hne_idx : (0 : ℕ) ≠ c'.length - 2 := by omega
  have hEq_get :
      c'.support.tail[(⟨0, by omega⟩ : Fin c'.support.tail.length).val] =
        c'.support.tail[(⟨c'.length - 2, by omega⟩ : Fin c'.support.tail.length).val] :=
    hget1.trans (hab.trans hgetLast.symm)
  have hfin : (⟨0, by omega⟩ : Fin c'.support.tail.length) = ⟨c'.length - 2, by omega⟩ :=
    (List.nodup_iff_injective_getElem.mp hnodup) hEq_get
  exact hne_idx (congrArg Fin.val hfin)

/-- Distance from `root` in `parentMapGraph` equals `parentDepth`. -/
theorem parentMapGraph_dist_eq_depth (root : α) (parent : α → α) (rank : α → ℕ)
    (hrank : ∀ x, x ≠ root → rank (parent x) < rank x) (x : α) :
    (parentMapGraph root parent).dist root x = parentDepth root parent rank hrank x := by
  have hT := isTree_parentMapGraph root parent rank hrank
  have hpath_le : ∀ y : α,
      ∃ p : (parentMapGraph root parent).Walk y root,
        p.IsPath ∧ p.length = parentDepth root parent rank hrank y ∧
        ∀ z ∈ p.support, rank z ≤ rank y := by
    intro y
    induction hy : rank y using Nat.strong_induction_on generalizing y with
    | ind m ihm =>
      by_cases hyr : y = root
      · subst hyr
        refine ⟨.nil, Walk.IsPath.nil, by simp [parentDepth_root], ?_⟩
        intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        omega
      · have hylt : rank (parent y) < rank y := hrank y hyr
        obtain ⟨q, hqp, hql, hqmax⟩ := ihm (rank (parent y)) (hy ▸ hylt) (parent y) rfl
        have hyne : y ≠ parent y := fun hEq ↦ by rw [← hEq] at hylt; omega
        have hyadj : (parentMapGraph root parent).Adj y (parent y) :=
          ⟨hyne, Or.inr ⟨hyr, rfl⟩⟩
        have hnotmem : y ∉ q.support := fun hm ↦ by
          have := hqmax y hm; omega
        refine ⟨Walk.cons hyadj q, Walk.IsPath.cons hqp hnotmem, ?_, ?_⟩
        · rw [Walk.length_cons, hql, parentDepth_ne_root root parent rank hrank hyr]
        · intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · omega
          · have hzm := hqmax z hz'; omega
  obtain ⟨p, hp, hplen, _⟩ := hpath_le x
  have hrev : p.reverse = hT.uniquePath root x := hT.uniquePath_eq_of_isPath hp.reverse
  rw [← hT.uniquePath_length_eq_dist root x, ← hrev, Walk.length_reverse, hplen]

/-- For every non-root `x`, `parent x` is the parent of `x` in `parentMapGraph`. -/
theorem parentMapGraph_isChild_parent (root : α) (parent : α → α) (rank : α → ℕ)
    (hrank : ∀ x, x ≠ root → rank (parent x) < rank x) {x : α} (hx : x ≠ root) :
    (isTree_parentMapGraph root parent rank hrank).IsChild root (parent x) x := by
  have hT := isTree_parentMapGraph root parent rank hrank
  have hlt := hrank x hx
  have hne : parent x ≠ x := fun hEq ↦ by rw [hEq] at hlt; omega
  have hadj : (parentMapGraph root parent).Adj (parent x) x := ⟨hne, Or.inl ⟨hx, rfl⟩⟩
  rw [hT.isChild_iff_adj_and_dist_eq]
  refine ⟨hadj, ?_⟩
  rw [parentMapGraph_dist_eq_depth root parent rank hrank x,
    parentMapGraph_dist_eq_depth root parent rank hrank (parent x),
    parentDepth_ne_root root parent rank hrank hx]

end ParentMapTree

/-! ### Heavy-Light Decomposition and Shallow Tree (`def:shallow-tree`, `lem:anc-des`) -/

section HeavyLight

variable {V : Type*} [Fintype V] {T : SimpleGraph V}

/-- Subtree size `|T(v)|` of vertex `v` in a finite rooted tree `(T, r)`. -/
noncomputable def subtreeSize (hT : T.IsTree) (r v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w ↦ hT.IsAncestor r v w).card

theorem subtreeSize_pos (hT : T.IsTree) (r v : V) : 0 < subtreeSize hT r v := by
  classical
  unfold subtreeSize
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hT.isAncestor_refl r v⟩⟩

/-- Any `Finset` whose membership equals `hT.IsAncestor r v` has cardinality
`subtreeSize hT r v`. -/
theorem card_eq_subtreeSize (hT : T.IsTree) (r v : V) {s : Finset V}
    (hs : ∀ w, w ∈ s ↔ hT.IsAncestor r v w) : s.card = subtreeSize hT r v := by
  classical
  unfold subtreeSize
  congr 1
  ext w
  simp [hs]

theorem subtreeSize_root (hT : T.IsTree) (r : V) : subtreeSize hT r r = Fintype.card V := by
  classical
  unfold subtreeSize
  have h : (Finset.univ.filter fun w ↦ hT.IsAncestor r r w) = Finset.univ := by
    ext w
    simp
  rw [h, Finset.card_univ]

/-- Subtree size decomposes as `1 + ∑ c ∈ children(y), |T(c)|`. -/
theorem subtreeSize_eq_one_add_sum_children (hT : T.IsTree) (r y : V)
    [DecidablePred (hT.IsChild r y)] :
    subtreeSize hT r y =
      1 + ∑ c ∈ Finset.univ.filter (hT.IsChild r y), subtreeSize hT r c := by
  classical
  unfold subtreeSize
  have hpart :
      Finset.univ.filter (fun w ↦ hT.IsAncestor r y w) =
        insert y ((Finset.univ.filter (hT.IsChild r y)).biUnion
          (fun c ↦ Finset.univ.filter (fun w ↦ hT.IsAncestor r c w))) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro hw
      by_cases hwy : w = y
      · exact Or.inl hwy
      · right
        obtain ⟨c, ⟨hc, hcw⟩, _⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hw, hwy⟩
        exact ⟨c, hc, hcw⟩
    · rintro (rfl | ⟨c, hc, hcw⟩)
      · exact hT.isAncestor_refl r w
      · exact hT.isAncestor_trans hc.isAncestor hcw
  have hnotmem : y ∉ (Finset.univ.filter (hT.IsChild r y)).biUnion
      (fun c ↦ Finset.univ.filter (fun w ↦ hT.IsAncestor r c w)) := by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro c hc hcy
    exact hT.notMem_sector_of_isChild hc hcy
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ.filter (hT.IsChild r y)) : Set V)
        (fun c ↦ Finset.univ.filter (fun w ↦ hT.IsAncestor r c w)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁.2 hc₂.2 hne) hw₁ hw₂
  rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_biUnion hdisj]
  omega

/-- Every child has strictly smaller subtree size than its parent. -/
theorem subtreeSize_lt_of_isChild (hT : T.IsTree) {r y z : V} (hz : hT.IsChild r y z) :
    subtreeSize hT r z < subtreeSize hT r y := by
  classical
  have hsum := subtreeSize_eq_one_add_sum_children hT r y
  have hle : subtreeSize hT r z ≤
      ∑ c ∈ Finset.univ.filter (hT.IsChild r y), subtreeSize hT r c :=
    Finset.single_le_sum (f := fun c ↦ subtreeSize hT r c) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
  omega

/-- If `z` and `w` are distinct children of `y` with `|T(z)| ≤ |T(w)|`, then
`2 * |T(z)| < |T(y)|`. -/
theorem two_mul_subtreeSize_lt_of_sibling (hT : T.IsTree) {r y z w : V}
    (hz : hT.IsChild r y z) (hw : hT.IsChild r y w) (hne : z ≠ w)
    (hle : subtreeSize hT r z ≤ subtreeSize hT r w) :
    2 * subtreeSize hT r z < subtreeSize hT r y := by
  classical
  have hsum := subtreeSize_eq_one_add_sum_children hT r y
  have hpair : ({z, w} : Finset V) ⊆ Finset.univ.filter (hT.IsChild r y) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hw⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun c ↦ subtreeSize hT r c)
    hpair (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne] at hsub
  omega

/-- Heavy-Light Decomposition (Sleator–Tarjan 1983, `main.tex:90-96`) of a finite rooted tree
`(T, r)`: chooses at most one heaviest child `heavyChild y` for each vertex `y`. -/
structure HeavyLightDecomp (hT : T.IsTree) (r : V) where
  /-- Chosen solid (heavy) child of `y`, or `none` if `y` is a leaf. -/
  heavyChild : V → Option V
  /-- Any chosen heavy child is a tree child. -/
  heavyChild_isChild : ∀ y z, heavyChild y = some z → hT.IsChild r y z
  /-- Every child has subtree size at most that of the chosen heavy child. -/
  heavyChild_max : ∀ y z, hT.IsChild r y z →
    ∃ w, heavyChild y = some w ∧ subtreeSize hT r z ≤ subtreeSize hT r w

/-- Every finite rooted tree admits a Heavy-Light Decomposition (`main.tex:93`). -/
theorem exists_heavyLightDecomp (hT : T.IsTree) (r : V) :
    Nonempty (HeavyLightDecomp hT r) := by
  classical
  let pick : ∀ y : V, Option V := fun y ↦
    let cs := Finset.univ.filter (hT.IsChild r y)
    if hne : cs.Nonempty then
      some (Classical.choose (Finset.exists_max_image cs (subtreeSize hT r) hne))
    else
      none
  refine ⟨⟨pick, ?_, ?_⟩⟩
  · intro y z hz
    dsimp only [pick] at hz
    split_ifs at hz with hne
    · have hspec := Classical.choose_spec (Finset.exists_max_image _ (subtreeSize hT r) hne)
      cases hz
      exact (Finset.mem_filter.mp hspec.1).2
  · intro y z hz
    have hne : (Finset.univ.filter (hT.IsChild r y)).Nonempty :=
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
    have hspec := Classical.choose_spec (Finset.exists_max_image _ (subtreeSize hT r) hne)
    refine ⟨Classical.choose (Finset.exists_max_image _ (subtreeSize hT r) hne), ?_, ?_⟩
    · simp only [pick, hne, ↓reduceDIte]
    · exact hspec.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)

namespace HeavyLightDecomp

variable {hT : T.IsTree} {r : V} (hld : HeavyLightDecomp hT r)

/-- Edge `(y, z)` is solid iff `z` is the chosen heavy child of `y`. -/
@[expose] def isSolidChild (y z : V) : Prop :=
  hld.heavyChild y = some z

theorem isSolidChild_iff {y z : V} : hld.isSolidChild y z ↔ hld.heavyChild y = some z :=
  Iff.rfl

/-- Edge `(y, z)` is dashed iff `z` is a child of `y` other than `heavyChild y`. -/
@[expose] def isDashedChild (y z : V) : Prop :=
  hT.IsChild r y z ∧ hld.heavyChild y ≠ some z

theorem isDashedChild_iff {y z : V} :
    hld.isDashedChild y z ↔ hT.IsChild r y z ∧ hld.heavyChild y ≠ some z := Iff.rfl

/-- Crossing a dashed edge strictly halves the subtree size (`2 * |T(z)| < |T(y)|`). -/
theorem two_mul_subtreeSize_lt_of_dashed {y z : V} (hd : hld.isDashedChild y z) :
    2 * subtreeSize hT r z < subtreeSize hT r y := by
  obtain ⟨w, hhw, hle⟩ := hld.heavyChild_max y z hd.1
  have hne : z ≠ w := fun hEq ↦ hd.2 (hEq ▸ hhw)
  exact two_mul_subtreeSize_lt_of_sibling hT hd.1 (hld.heavyChild_isChild y w hhw) hne hle

/-- A vertex `v` is the top vertex of a solid path in `P` iff `v = r` or its parent edge is
dashed. -/
@[expose] def isPathTop (v : V) : Prop :=
  v = r ∨ hld.isDashedChild (hT.treeParent r v) v

/-- Nodes (super-vertices) of the shallow tree `S` (`def:shallow-tree`, `main.tex:156-162`),
canonically represented by the unique highest vertex of each solid path in `P`. -/
abbrev ShallowNode := {v : V // hld.isPathTop v}

/-- The root node of the shallow tree `S` (the solid path containing `r`). -/
@[expose] def shallowRoot : hld.ShallowNode := ⟨r, Or.inl rfl⟩

/-- The shallow tree node (`node(v)`, `main.tex:166`) containing vertex `v`: walks up solid edges
from `v` until reaching a path top. -/
noncomputable def pathTop (v : V) : hld.ShallowNode := by
  classical
  exact if hv : hld.isPathTop v then ⟨v, hv⟩
  else pathTop (hT.treeParent r v)
termination_by T.dist r v
decreasing_by
  have hne : v ≠ r := fun hEq ↦ hv (Or.inl hEq)
  have h := hT.vertexLength_treeParent_add_one hne
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h
  omega

theorem pathTop_of_isPathTop {v : V} (hv : hld.isPathTop v) : hld.pathTop v = ⟨v, hv⟩ := by
  classical
  rw [pathTop]
  simp [hv]

theorem pathTop_root : hld.pathTop r = hld.shallowRoot :=
  hld.pathTop_of_isPathTop (Or.inl rfl)

theorem pathTop_of_solid {y z : V} (hs : hld.isSolidChild y z) :
    hld.pathTop z = hld.pathTop y := by
  classical
  have hc : hT.IsChild r y z := hld.heavyChild_isChild y z hs
  have hpar : hT.treeParent r z = y := hT.isAncestor_treeParent_of_isChild hc
  have hnot : ¬ hld.isPathTop z := by
    rintro (hzr | ⟨_, hnd⟩)
    · exact hc.ne_root hzr
    · rw [hpar] at hnd
      exact hnd hs
  rw [pathTop]
  simp only [hnot, ↓reduceDIte, hpar]

theorem pathTop_isAncestor_self (v : V) : hT.IsAncestor r (hld.pathTop v).val v := by
  classical
  induction hd : T.dist r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hv : hld.isPathTop v
    · rw [hld.pathTop_of_isPathTop hv]
      exact hT.isAncestor_refl r v
    · have hne : v ≠ r := fun hEq ↦ hv (Or.inl hEq)
      have hlen := hT.vertexLength_treeParent_add_one hne
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
      have hrec := ih (T.dist r (hT.treeParent r v)) (by omega) (hT.treeParent r v) rfl
      rw [pathTop]
      simp only [hv, ↓reduceDIte]
      exact hT.isAncestor_trans hrec (hT.treeParent_isAncestor hne)

theorem dist_pathTop_le (v : V) : T.dist r (hld.pathTop v).val ≤ T.dist r v := by
  have h := hT.vertexLength_le_of_isAncestor (hld.pathTop_isAncestor_self v)
  simpa [SimpleGraph.vertexLength_def] using h

/-- Every vertex on the path between `(pathTop v).val` and `v` shares the same `pathTop`. -/
theorem pathTop_eq_of_isAncestor_of_pathTop_eq {u v : V}
    (huv : hT.IsAncestor r u v) (htop : hT.IsAncestor r (hld.pathTop v).val u) :
    hld.pathTop u = hld.pathTop v := by
  classical
  induction hd : T.dist r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases huv_eq : u = v
    · subst huv_eq; rfl
    · have hv_ne : v ≠ r := by
        intro hvr; subst hvr
        exact huv_eq (hT.isAncestor_root_iff.mp huv)
      have hnot_top : ¬ hld.isPathTop v := by
        intro hvt
        rw [hld.pathTop_of_isPathTop hvt] at htop
        exact huv_eq (hT.isAncestor_antisymm huv htop)
      have htop_eq : hld.pathTop v = hld.pathTop (hT.treeParent r v) := by
        rw [pathTop]; simp [hnot_top]
      have hup : hT.IsAncestor r u (hT.treeParent r v) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp huv with rfl | h
        · exact (huv_eq rfl).elim
        · exact h
      have hlen := hT.vertexLength_treeParent_add_one hv_ne
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
      rw [htop_eq] at htop ⊢
      exact ih (T.dist r (hT.treeParent r v)) (by omega) hup htop rfl

/-- Parent of a shallow tree node `μ` (`def:shallow-tree`, `main.tex:158`): for `μ ≠ root`,
the node containing `parent(μ.val)` in `T`. -/
noncomputable def shallowParent (μ : hld.ShallowNode) : hld.ShallowNode := by
  classical
  exact if μ.val = r then hld.shallowRoot else hld.pathTop (hT.treeParent r μ.val)

theorem shallowParent_rank_lt (μ : hld.ShallowNode) (hμ : μ ≠ hld.shallowRoot) :
    T.dist r (hld.shallowParent μ).val < T.dist r μ.val := by
  classical
  have hne : μ.val ≠ r := fun hEq ↦ hμ (Subtype.ext hEq)
  simp only [shallowParent, hne, ↓reduceIte]
  have h1 := hld.dist_pathTop_le (hT.treeParent r μ.val)
  have h2 := hT.vertexLength_treeParent_add_one hne
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
  omega

/-- **Definition `def:shallow-tree`** (`main.tex:156-162`): the shallow tree `S` formed by
collapsing each heavy-light solid path into a single node and connecting each dashed edge
`(y, z)` as an edge between `node(y)` and `node(z)`. -/
noncomputable def shallowTree : SimpleGraph hld.ShallowNode :=
  parentMapGraph hld.shallowRoot hld.shallowParent

/-- The shallow tree `S` is a tree (`SimpleGraph.IsTree`). -/
theorem shallowTree_isTree : hld.shallowTree.IsTree :=
  isTree_parentMapGraph hld.shallowRoot hld.shallowParent (fun μ ↦ T.dist r μ.val)
    (fun μ hμ ↦ hld.shallowParent_rank_lt μ hμ)

/-- For any non-root shallow node `μ`, `shallowParent μ = pathTop (treeParent μ.val)`. -/
theorem shallowParent_eq_of_ne (μ : hld.ShallowNode) (hμ : μ.val ≠ r) :
    hld.shallowParent μ = hld.pathTop (hT.treeParent r μ.val) := by
  classical
  simp [shallowParent, hμ]

/-- Distance from `shallowRoot` drops by `1` on stepping to `shallowParent`. -/
theorem shallowTree_dist_eq_parent_add_one (μ : hld.ShallowNode) (hμ : μ ≠ hld.shallowRoot) :
    hld.shallowTree.dist hld.shallowRoot μ =
      hld.shallowTree.dist hld.shallowRoot (hld.shallowParent μ) + 1 := by
  have hc := parentMapGraph_isChild_parent hld.shallowRoot hld.shallowParent
    (fun ν ↦ T.dist r ν.val) (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) hμ
  exact (hld.shallowTree_isTree.isChild_iff_adj_and_dist_eq.mp hc).2

/-- Every non-root shallow node `μ` is a child of `shallowParent μ` in `shallowTree`. -/
theorem shallowTree_isChild_parent (μ : hld.ShallowNode) (hμ : μ ≠ hld.shallowRoot) :
    hld.shallowTree_isTree.IsChild hld.shallowRoot (hld.shallowParent μ) μ :=
  parentMapGraph_isChild_parent hld.shallowRoot hld.shallowParent
    (fun ν ↦ T.dist r ν.val) (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) hμ

/-- Subtree size strictly more than doubles when moving from a non-root shallow node `μ` to its
shallow parent `shallowParent μ`. -/
theorem two_mul_subtreeSize_lt_shallowParent (μ : hld.ShallowNode) (hμ : μ ≠ hld.shallowRoot) :
    2 * subtreeSize hT r μ.val < subtreeSize hT r (hld.shallowParent μ).val := by
  classical
  have hne : μ.val ≠ r := fun hEq ↦ hμ (Subtype.ext hEq)
  have hdash : hld.isDashedChild (hT.treeParent r μ.val) μ.val := by
    rcases μ.property with hEq | hd
    · exact (hne hEq).elim
    · exact hd
  have h1 := hld.two_mul_subtreeSize_lt_of_dashed hdash
  have h2 : subtreeSize hT r (hT.treeParent r μ.val) ≤
      subtreeSize hT r (hld.shallowParent μ).val := by
    simp only [shallowParent, hne, ↓reduceIte]
    have hanc := hld.pathTop_isAncestor_self (hT.treeParent r μ.val)
    unfold subtreeSize
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hT.isAncestor_trans hanc hw
  omega

/-- **Shallow tree depth bound** (`main.tex:174-175`): every node `μ` in the shallow tree `S` has
depth at most `Nat.log 2 (Fintype.card V)`. -/
theorem shallowTree_dist_le_log (μ : hld.ShallowNode) :
    hld.shallowTree.dist hld.shallowRoot μ ≤ Nat.log 2 (Fintype.card V) := by
  classical
  have hdepth := parentMapGraph_dist_eq_depth hld.shallowRoot hld.shallowParent
    (fun ν ↦ T.dist r ν.val) (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) μ
  change (parentMapGraph hld.shallowRoot hld.shallowParent).dist hld.shallowRoot μ ≤ _
  rw [hdepth]
  set d := parentDepth hld.shallowRoot hld.shallowParent (fun ν ↦ T.dist r ν.val)
    (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) μ
  let climb : ℕ → hld.ShallowNode := fun t ↦ hld.shallowParent^[d - t] μ
  have hclimb_depth : ∀ j ≤ d,
      parentDepth hld.shallowRoot hld.shallowParent (fun ν ↦ T.dist r ν.val)
        (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) (hld.shallowParent^[j] μ) = d - j := by
    intro j
    induction j with
    | zero => intro _; simp [d]
    | succ j ih =>
      intro hj
      have hj' : j ≤ d := Nat.le_of_succ_le hj
      have hprev := ih hj'
      have hne : hld.shallowParent^[j] μ ≠ hld.shallowRoot := by
        intro hEq
        rw [hEq, parentDepth_root] at hprev
        omega
      rw [Function.iterate_succ_apply']
      have hstep := parentDepth_ne_root hld.shallowRoot hld.shallowParent
        (fun ν ↦ T.dist r ν.val) (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) hne
      omega
  have hroot : climb 0 = hld.shallowRoot := by
    have h0 := hclimb_depth d le_rfl
    simp only [Nat.sub_self] at h0
    by_contra hne
    have hstep := parentDepth_ne_root hld.shallowRoot hld.shallowParent
      (fun ν ↦ T.dist r ν.val) (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) hne
    change parentDepth _ _ _ _ (hld.shallowParent^[d] μ) = _ at hstep
    omega
  apply strict_halving_depth_le (S := fun t ↦ subtreeSize hT r (climb t).val)
  · rw [hroot]; exact le_of_eq (subtreeSize_root hT r)
  · exact subtreeSize_pos hT r (climb d).val
  · intro t ht
    have hne : climb (t + 1) ≠ hld.shallowRoot := by
      intro hEq
      have hd' := hclimb_depth (d - (t + 1)) (by omega)
      change parentDepth _ _ _ _ (climb (t + 1)) = d - (d - (t + 1)) at hd'
      rw [hEq, parentDepth_root] at hd'
      omega
    have hstep_eq : climb t = hld.shallowParent (climb (t + 1)) := by
      dsimp only [climb]
      have hidx : d - t = (d - (t + 1)) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply']
    rw [hstep_eq]
    exact hld.two_mul_subtreeSize_lt_shallowParent (climb (t + 1)) hne

/-- Ancestor preservation from `T` to `S`: if `u` is an ancestor of `v` in `(T, r)`, then
`pathTop u` is an ancestor of `pathTop v` in `(S, shallowRoot)`. -/
theorem pathTop_isAncestor {u v : V} (huv : hT.IsAncestor r u v) :
    hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop u) (hld.pathTop v) := by
  classical
  induction hd : T.dist r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases hsame : hld.pathTop u = hld.pathTop v
    · rw [hsame]; exact hld.shallowTree_isTree.isAncestor_refl _ _
    · have htop_ne : hld.pathTop v ≠ hld.shallowRoot := by
        intro hEq
        have := hld.pathTop_eq_of_isAncestor_of_pathTop_eq huv (by
          rw [hEq]; exact hT.isAncestor_root r u)
        exact hsame this
      have htopv_ne_r : (hld.pathTop v).val ≠ r := fun hEq ↦ htop_ne (Subtype.ext hEq)
      have hu_anc_top : hT.IsAncestor r u (hld.pathTop v).val := by
        have h1 := hld.pathTop_isAncestor_self v
        have hcat := hT.uniquePath_append_of_mem_support h1
        have hu_mem : u ∈ (hT.uniquePath r v).support := huv
        rw [← hcat, Walk.mem_support_append_iff] at hu_mem
        rcases hu_mem with hleft | hright
        · exact hleft
        · exfalso
          have htop_u : hT.IsAncestor r (hld.pathTop v).val u := by
            have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp h1
            have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp huv
            have hd3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hright
            exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
          exact hsame (hld.pathTop_eq_of_isAncestor_of_pathTop_eq huv htop_u)
      have hu_ne_top : u ≠ (hld.pathTop v).val := by
        intro hEq; subst hEq
        exact hsame (hld.pathTop_of_isPathTop (hld.pathTop v).property)
      have hu_anc_par : hT.IsAncestor r u (hT.treeParent r (hld.pathTop v).val) := by
        rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent htopv_ne_r).mp hu_anc_top with
          rfl | h
        · exact (hu_ne_top rfl).elim
        · exact h
      have hdist_lt : T.dist r (hT.treeParent r (hld.pathTop v).val) < T.dist r v := by
        have h1 := hld.dist_pathTop_le v
        have h2 := hT.vertexLength_treeParent_add_one htopv_ne_r
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at h2
        omega
      have hrec := ih (T.dist r (hT.treeParent r (hld.pathTop v).val)) (by omega) hu_anc_par rfl
      have hchild : hld.shallowTree_isTree.IsChild hld.shallowRoot
          (hld.shallowParent (hld.pathTop v)) (hld.pathTop v) :=
        parentMapGraph_isChild_parent hld.shallowRoot hld.shallowParent (fun ν ↦ T.dist r ν.val)
          (fun ν hν ↦ hld.shallowParent_rank_lt ν hν) htop_ne
      have hpar_eq : hld.shallowParent (hld.pathTop v) =
          hld.pathTop (hT.treeParent r (hld.pathTop v).val) := by
        simp only [shallowParent, htopv_ne_r, ↓reduceIte]
      rw [← hpar_eq] at hrec
      exact hld.shallowTree_isTree.isAncestor_trans hrec hchild.isAncestor

end HeavyLightDecomp

/-- **Lemma `lem:anc-des`** (`main.tex:183-187`): For a DFS tree `T` of an undirected graph `G`
with shallow tree `S`, any vertex `v` lying in node `μ = pathTop v` can have `G`-edges only to
vertices lying in nodes that are ancestors or descendants of `μ` in `S`. -/
theorem shallow_anc_des_lemma {G : SimpleGraph V} {r : V}
    (hDFS : G.IsDFSTreeAt T r) (hld : HeavyLightDecomp hDFS.isTree r)
    {v u : V} (hadj : G.Adj v u) :
    hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop v) (hld.pathTop u) ∨
      hld.shallowTree_isTree.IsAncestor hld.shallowRoot (hld.pathTop u) (hld.pathTop v) := by
  have hNoCross := (isDFSTreeAt_iff_no_cross_edges.mp hDFS).2.2
  rcases hNoCross v u hadj with hvu | huv
  · exact Or.inl (hld.pathTop_isAncestor hvu)
  · exact Or.inr (hld.pathTop_isAncestor huv)

end HeavyLight

end Papers.arxiv_1810_01726
