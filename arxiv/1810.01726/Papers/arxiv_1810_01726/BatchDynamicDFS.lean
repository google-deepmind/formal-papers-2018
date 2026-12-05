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

public import Papers.arxiv_1810_01726.FaultTolerant

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Dynamic Graphs, Static Linear-Time DFS, and Mixed Batch-Update DFS

This module formalizes the dynamic graph model and mixed batch-update DFS construction in
Section 6 (`main.tex:399-410`) of `arXiv:1810.01726`:

1. **Dynamic graphs and updates**: `DynGraph U`, `GraphUpdate U` (vertex/edge insertions and
   deletions), `applyUpdate`, `applyUpdates`, and `augmentGraph_edgeFinset_card`.
2. **Static linear-time `O(m + n)` super-root DFS**: `staticDFSGraph` and `staticDFS`, proved via
   `rerootExec` with empty active base (`≤ 2 m + 3 n + 1` steps).
3. **Mixed batch-update DFS (`main.tex:405-409`)**: `DynamicBaseDS`, `buildDynamicBase`
   (`≤ 7 m + 8 n + 1` words, `≤ 17 m + 20 n + 3` steps), and `batchUpdateDFS`, returning a valid
   DFS tree of `augmentGraph (applyUpdates ds.G ops).toSimpleGraph` rooted at `none` in
   `≤ 12 (N + 1) (log₂ (N + 1) + 2)² + 16 |ops| (N + 1) (log₂ (N + 1) + 2)` steps.

## Main definitions

- `Papers.arxiv_1810_01726.DynGraph`: finite undirected graph on a dynamic vertex subset of `U`.
- `Papers.arxiv_1810_01726.GraphUpdate`: online edge/vertex insertion or deletion.
- `Papers.arxiv_1810_01726.staticDFS`: linear-time `O(m + n)` DFS tree of `augmentGraph G`.
- `Papers.arxiv_1810_01726.DynamicBaseDS`, `Papers.arxiv_1810_01726.buildDynamicBase`:
  `O(m + n)` preprocessed base structure on a dynamic graph snapshot.
- `Papers.arxiv_1810_01726.batchUpdateDFS`: mixed batch-update DFS (`main.tex:405-409`).

## Main results

- `Papers.arxiv_1810_01726.staticDFS_spec`: correctness and `≤ 2 m + 3 n + 1` step bound.
- `Papers.arxiv_1810_01726.buildDynamicBase_steps_le`: `≤ 17 m + 20 n + 3` build step bound.
- `Papers.arxiv_1810_01726.batchUpdateDFS_spec`: mixed batch DFS correctness and
  `O(N log² N + |ops| N log N)` step bound (`main.tex:405-409`).
-/

public section

namespace Papers.arxiv_1810_01726

open SimpleGraph

/-! ### Dynamic Graph Representation and Updates -/

section DynGraphDefs

variable {U : Type*}

/-- A finite undirected graph whose active vertex set is `verts : Finset U` and whose edges lie
entirely within `verts`. -/
@[ext] structure DynGraph (U : Type*) where
  /-- Current finite set of vertices. -/
  verts : Finset U
  /-- Undirected adjacency relation on the ambient vertex universe `U`. -/
  adj : SimpleGraph U
  /-- Every edge endpoint belongs to `verts`. -/
  adj_mem_left : ∀ {u v : U}, adj.Adj u v → u ∈ verts

theorem DynGraph.adj_mem_right (G : DynGraph U) {u v : U} (h : G.adj.Adj u v) : v ∈ G.verts :=
  G.adj_mem_left h.symm

/-- Induced `SimpleGraph` on the current vertex subtype `{v : U // v ∈ G.verts}`. -/
@[expose] def DynGraph.toSimpleGraph (G : DynGraph U) : SimpleGraph {v : U // v ∈ G.verts} :=
  G.adj.comap Subtype.val

/-- Number of undirected edges `m = |E(G)|` of a dynamic graph. -/
noncomputable def DynGraph.edgeCount (G : DynGraph U) : ℕ := by
  classical
  exact G.toSimpleGraph.edgeFinset.card

/-- Any simple graph on `n = G.verts.card` vertices has at most `n * (n - 1) / 2` edges. -/
theorem DynGraph.edgeCount_le (G : DynGraph U) :
    G.edgeCount ≤ G.verts.card * (G.verts.card - 1) / 2 := by
  classical
  unfold DynGraph.edgeCount
  have h1 : 2 * G.toSimpleGraph.edgeFinset.card =
      ∑ v : {v : U // v ∈ G.verts}, G.toSimpleGraph.degree v := by
    simpa [SimpleGraph.sum_degrees_eq_twice_card_edges] using
      (SimpleGraph.sum_degrees_eq_twice_card_edges G.toSimpleGraph).symm
  have hdeg : ∀ v : {v : U // v ∈ G.verts},
      G.toSimpleGraph.degree v ≤ G.verts.card - 1 := by
    intro v
    have hlt := G.toSimpleGraph.degree_lt_card_verts (v := v)
    rw [Fintype.card_coe] at hlt
    omega
  have hsum : ∑ v : {v : U // v ∈ G.verts}, G.toSimpleGraph.degree v ≤
      G.verts.card * (G.verts.card - 1) := by
    calc ∑ v : {v : U // v ∈ G.verts}, G.toSimpleGraph.degree v
        ≤ ∑ _v : {v : U // v ∈ G.verts}, (G.verts.card - 1) :=
          Finset.sum_le_sum (fun v _ ↦ hdeg v)
      _ = G.verts.card * (G.verts.card - 1) := by
          simp
  omega

/-- Edge count of `augmentGraph H` equals `|E(H)| + |V(H)|`. -/
theorem augmentGraph_edgeFinset_card {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (augmentGraph H).Adj] :
    (augmentGraph H).edgeFinset.card = H.edgeFinset.card + Fintype.card V := by
  classical
  let E_root : Finset (Sym2 (Option V)) :=
    Finset.univ.image (fun v : V ↦ s((none : Option V), some v))
  let E_body : Finset (Sym2 (Option V)) :=
    H.edgeFinset.image (Sym2.map Option.some)
  have hdisj : Disjoint E_root E_body := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [E_root, E_body, Finset.mem_image, Finset.mem_univ, true_and] at he1 he2
    obtain ⟨v, rfl⟩ := he1
    obtain ⟨e', _, he'⟩ := he2
    have hnone : (none : Option V) ∈ s((none : Option V), some v) := Sym2.mem_mk_left _ _
    rw [← he', Sym2.mem_map] at hnone
    obtain ⟨a, _, ha⟩ := hnone
    exact Option.some_ne_none a ha
  have hunion : (augmentGraph H).edgeFinset = E_body ∪ E_root := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        E_body, E_root, Finset.mem_image, Finset.mem_univ, true_and]
      cases x with
      | none =>
        cases y with
        | none =>
          simp only [augmentGraph_adj_none_none, false_iff, not_or, not_exists, not_and]
          refine ⟨fun e' _ he' ↦ ?_, fun v hv ↦ ?_⟩
          · have hnone : (none : Option V) ∈ s((none : Option V), none) := Sym2.mem_mk_left _ _
            rw [← he', Sym2.mem_map] at hnone
            obtain ⟨a, _, ha⟩ := hnone
            exact Option.some_ne_none a ha
          · have hs : some v ∈ s((none : Option V), none) := by
              rw [← hv]; exact Sym2.mem_mk_right _ _
            rw [Sym2.mem_iff] at hs
            rcases hs with h | h <;> exact Option.some_ne_none v h
        | some v =>
          simp only [augmentGraph_adj_none_some, true_iff]
          exact Or.inr ⟨v, rfl⟩
      | some u =>
        cases y with
        | none =>
          simp only [augmentGraph_adj_some_none, true_iff]
          exact Or.inr ⟨u, Sym2.eq_swap⟩
        | some v =>
          simp only [augmentGraph_adj_some_some]
          constructor
          · intro huv
            left
            exact ⟨s(u, v), huv, rfl⟩
          · rintro (⟨e', he', hmap⟩ | ⟨w, hw⟩)
            · induction e' using Sym2.ind with
              | _ a b =>
                change s(some a, some b) = s(some u, some v) at hmap
                simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
                  Prod.swap_prod_mk, Option.some.injEq] at hmap
                rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · have hnone : (none : Option V) ∈ s(some u, some v) := by
                rw [← hw]; exact Sym2.mem_mk_left _ _
              rw [Sym2.mem_iff] at hnone
              rcases hnone with h | h
              · exact (Option.some_ne_none u h.symm).elim
              · exact (Option.some_ne_none v h.symm).elim
  have hcard_root : E_root.card = Fintype.card V := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro a b hab
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Option.some.injEq,
        reduceCtorEq, and_false, or_false, true_and] at hab
      exact hab
  have hcard_body : E_body.card = H.edgeFinset.card := by
    rw [Finset.card_image_of_injective]
    intro a b hab
    exact Sym2.map.injective (Option.some_injective _) hab
  rw [hunion, Finset.card_union_of_disjoint hdisj.symm, hcard_body, hcard_root]

/-- An online dynamic graph update (`main.tex:405-409, 421`): insertion or deletion of an
undirected edge or of a vertex (together with its incident neighbor set on insertion). -/
inductive GraphUpdate (U : Type*) where
  | insertEdge (u v : U)
  | deleteEdge (u v : U)
  | insertVertex (v : U) (nbrs : Finset U)
  | deleteVertex (v : U)

/-- Apply a single dynamic graph update to `G`. -/
@[expose] def applyUpdate [DecidableEq U] (G : DynGraph U) : GraphUpdate U → DynGraph U
  | .insertEdge u v =>
      { verts := G.verts
        adj :=
          { Adj := fun x y ↦
              G.adj.Adj x y ∨
                (u ≠ v ∧ u ∈ G.verts ∧ v ∈ G.verts ∧ s(x, y) = s(u, v))
            symm := ⟨fun _ _ h ↦ by
              rcases h with h | ⟨hne, hu, hv, heq⟩
              · exact Or.inl h.symm
              · exact Or.inr ⟨hne, hu, hv, by rwa [Sym2.eq_swap]⟩⟩
            loopless := ⟨fun x h ↦ by
              rcases h with h | ⟨hne, _, _, heq⟩
              · exact G.adj.loopless.irrefl x h
              · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl⟩ }
        adj_mem_left := fun {x y} h ↦ by
          rcases h with h | ⟨_, hu, hv, heq⟩
          · exact G.adj_mem_left h
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hu
            · exact hv }
  | .deleteEdge u v =>
      { verts := G.verts
        adj :=
          { Adj := fun x y ↦ G.adj.Adj x y ∧ s(x, y) ≠ s(u, v)
            symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by have h2 := h.2; rwa [Sym2.eq_swap] at h2⟩⟩
            loopless := ⟨fun x h ↦ G.adj.loopless.irrefl x h.1⟩ }
        adj_mem_left := fun h ↦ G.adj_mem_left h.1 }
  | .insertVertex v nbrs =>
      { verts := insert v G.verts
        adj :=
          { Adj := fun x y ↦
              G.adj.Adj x y ∨
                (x = v ∧ y ∈ nbrs ∧ y ∈ G.verts ∧ y ≠ v) ∨
                (y = v ∧ x ∈ nbrs ∧ x ∈ G.verts ∧ x ≠ v)
            symm := ⟨fun _ _ h ↦ by
              rcases h with h | h | h
              · exact Or.inl h.symm
              · exact Or.inr (Or.inr h)
              · exact Or.inr (Or.inl h)⟩
            loopless := ⟨fun x h ↦ by
              rcases h with h | ⟨rfl, _, _, hne⟩ | ⟨rfl, _, _, hne⟩
              · exact G.adj.loopless.irrefl x h
              · exact hne rfl
              · exact hne rfl⟩ }
        adj_mem_left := fun {x y} h ↦ by
          rcases h with h | ⟨rfl, _, _, _⟩ | ⟨_, _, hx, _⟩
          · exact Finset.mem_insert_of_mem (G.adj_mem_left h)
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem hx }
  | .deleteVertex v =>
      { verts := G.verts.erase v
        adj :=
          { Adj := fun x y ↦ G.adj.Adj x y ∧ x ≠ v ∧ y ≠ v
            symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
            loopless := ⟨fun x h ↦ G.adj.loopless.irrefl x h.1⟩ }
        adj_mem_left := fun h ↦ Finset.mem_erase.mpr ⟨h.2.1, G.adj_mem_left h.1⟩ }

/-- Apply a batch `ops` of dynamic updates sequentially to `G`. -/
@[expose] def applyUpdates [DecidableEq U] (G : DynGraph U) (ops : List (GraphUpdate U)) :
    DynGraph U :=
  ops.foldl applyUpdate G

@[simp] theorem applyUpdates_nil [DecidableEq U] (G : DynGraph U) :
    applyUpdates G [] = G := rfl

@[simp] theorem applyUpdates_cons [DecidableEq U] (G : DynGraph U)
    (op : GraphUpdate U) (ops : List (GraphUpdate U)) :
    applyUpdates G (op :: ops) = applyUpdates (applyUpdate G op) ops := rfl

theorem applyUpdates_eq_foldl [DecidableEq U] (G : DynGraph U) (ops : List (GraphUpdate U)) :
    applyUpdates G ops = ops.foldl applyUpdate G := rfl

/-- Vertices touched by any `deleteVertex` or `insertVertex` operation in `ops`. -/
@[expose] def touchedVerts [DecidableEq U] (ops : List (GraphUpdate U)) : Finset U :=
  ops.foldr (fun op acc ↦
    match op with
    | .deleteVertex v => insert v acc
    | .insertVertex v _ => insert v acc
    | _ => acc) ∅

/-- Vertices explicitly passed to `insertVertex` in `ops`. -/
@[expose] def insertedVerts [DecidableEq U] (ops : List (GraphUpdate U)) : Finset U :=
  ops.foldr (fun op acc ↦
    match op with
    | .insertVertex v _ => insert v acc
    | _ => acc) ∅

/-- Edges explicitly passed to `deleteEdge` in `ops`. -/
@[expose] def deletedEdges [DecidableEq U] (ops : List (GraphUpdate U)) : Finset (Sym2 U) :=
  ops.foldr (fun op acc ↦
    match op with
    | .deleteEdge u v => insert s(u, v) acc
    | _ => acc) ∅

/-- Edges explicitly passed to `insertEdge` in `ops`. -/
@[expose] def insertedEdges [DecidableEq U] (ops : List (GraphUpdate U)) : Finset (Sym2 U) :=
  ops.foldr (fun op acc ↦
    match op with
    | .insertEdge u v => insert s(u, v) acc
    | _ => acc) ∅

private lemma touched_add_deletedEdges_le [DecidableEq U] (ops : List (GraphUpdate U)) :
    (touchedVerts ops).card + (deletedEdges ops).card ≤ ops.length := by
  induction ops with
  | nil => simp [touchedVerts, deletedEdges]
  | cons op rest ih =>
    cases op with
    | insertEdge u v =>
      change (touchedVerts rest).card + (deletedEdges rest).card ≤ rest.length + 1
      omega
    | deleteEdge u v =>
      change (touchedVerts rest).card + (insert s(u, v) (deletedEdges rest)).card ≤
        rest.length + 1
      have h := Finset.card_insert_le s(u, v) (deletedEdges rest)
      omega
    | insertVertex v nbrs =>
      change (insert v (touchedVerts rest)).card + (deletedEdges rest).card ≤ rest.length + 1
      have h := Finset.card_insert_le v (touchedVerts rest)
      omega
    | deleteVertex v =>
      change (insert v (touchedVerts rest)).card + (deletedEdges rest).card ≤ rest.length + 1
      have h := Finset.card_insert_le v (touchedVerts rest)
      omega

private lemma insertedVerts_card_le [DecidableEq U] (ops : List (GraphUpdate U)) :
    (insertedVerts ops).card ≤ ops.length := by
  induction ops with
  | nil => simp [insertedVerts]
  | cons op rest ih =>
    cases op with
    | insertVertex v nbrs =>
      change (insert v (insertedVerts rest)).card ≤ rest.length + 1
      have h := Finset.card_insert_le v (insertedVerts rest)
      omega
    | insertEdge _ _ | deleteEdge _ _ | deleteVertex _ =>
      change (insertedVerts rest).card ≤ rest.length + 1
      omega

private lemma mem_applyUpdates_verts_of_untouched [DecidableEq U]
    (G : DynGraph U) (ops : List (GraphUpdate U)) {x : U}
    (hxG : x ∈ G.verts) (hnt : x ∉ touchedVerts ops) :
    x ∈ (applyUpdates G ops).verts := by
  induction ops generalizing G with
  | nil => exact hxG
  | cons op rest ih =>
    simp only [applyUpdates, List.foldl_cons]
    cases op with
    | insertEdge u v =>
      exact ih (applyUpdate G (.insertEdge u v)) hxG hnt
    | deleteEdge u v =>
      exact ih (applyUpdate G (.deleteEdge u v)) hxG hnt
    | insertVertex v nbrs =>
      simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or] at hnt
      exact ih (applyUpdate G (.insertVertex v nbrs)) (Finset.mem_insert_of_mem hxG) hnt.2
    | deleteVertex v =>
      simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or] at hnt
      exact ih (applyUpdate G (.deleteVertex v))
        (Finset.mem_erase.mpr ⟨hnt.1, hxG⟩) hnt.2

private lemma mem_insertedVerts_of_new [DecidableEq U]
    (G : DynGraph U) (ops : List (GraphUpdate U)) {x : U}
    (hx' : x ∈ (applyUpdates G ops).verts)
    (hnot : x ∉ G.verts \ touchedVerts ops) :
    x ∈ insertedVerts ops := by
  induction ops generalizing G with
  | nil =>
    simp only [applyUpdates, List.foldl_nil, touchedVerts, List.foldr_nil,
      Finset.sdiff_empty] at hx' hnot
    exact (hnot hx').elim
  | cons op rest ih =>
    simp only [applyUpdates, List.foldl_cons] at hx'
    cases op with
    | insertEdge u v =>
      exact ih (applyUpdate G (.insertEdge u v)) hx' hnot
    | deleteEdge u v =>
      exact ih (applyUpdate G (.deleteEdge u v)) hx' hnot
    | insertVertex v nbrs =>
      by_cases hxv : x = v
      · subst hxv
        simp [insertedVerts]
      · simp only [insertedVerts, List.foldr_cons, Finset.mem_insert]
        right
        apply ih (applyUpdate G (.insertVertex v nbrs)) hx'
        intro hm
        rw [Finset.mem_sdiff] at hm
        apply hnot
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · simpa [applyUpdate, hxv] using hm.1
        · simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or]
          exact ⟨hxv, hm.2⟩
    | deleteVertex v =>
      by_cases hxv : x = v
      · subst hxv
        apply ih (applyUpdate G (.deleteVertex x)) hx'
        intro hm
        rw [Finset.mem_sdiff] at hm
        exact (Finset.notMem_erase x G.verts) hm.1
      · apply ih (applyUpdate G (.deleteVertex v)) hx'
        intro hm
        rw [Finset.mem_sdiff] at hm
        apply hnot
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_of_mem_erase hm.1, ?_⟩
        simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or]
        exact ⟨hxv, hm.2⟩

private lemma applyUpdates_adj_of_untouched_not_deleted [DecidableEq U]
    (G : DynGraph U) (ops : List (GraphUpdate U)) {x y : U}
    (hxy : G.adj.Adj x y)
    (hx : x ∉ touchedVerts ops) (hy : y ∉ touchedVerts ops)
    (hnd : s(x, y) ∉ deletedEdges ops) :
    (applyUpdates G ops).adj.Adj x y := by
  induction ops generalizing G with
  | nil => exact hxy
  | cons op rest ih =>
    simp only [applyUpdates, List.foldl_cons]
    cases op with
    | insertEdge u v =>
      exact ih (applyUpdate G (.insertEdge u v)) (Or.inl hxy) hx hy hnd
    | deleteEdge u v =>
      simp only [deletedEdges, List.foldr_cons, Finset.mem_insert, not_or] at hnd
      exact ih (applyUpdate G (.deleteEdge u v)) ⟨hxy, hnd.1⟩ hx hy hnd.2
    | insertVertex v nbrs =>
      simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or] at hx hy
      exact ih (applyUpdate G (.insertVertex v nbrs)) (Or.inl hxy) hx.2 hy.2 hnd
    | deleteVertex v =>
      simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or] at hx hy
      exact ih (applyUpdate G (.deleteVertex v)) ⟨hxy, hx.1, hy.1⟩ hx.2 hy.2 hnd

private lemma orig_adj_and_not_deleted_of_applyUpdates_adj [DecidableEq U]
    (G : DynGraph U) (ops : List (GraphUpdate U)) {x y : U}
    (hxy' : (applyUpdates G ops).adj.Adj x y)
    (hx : x ∉ touchedVerts ops) (hy : y ∉ touchedVerts ops)
    (hni : s(x, y) ∉ insertedEdges ops) :
    G.adj.Adj x y ∧ s(x, y) ∉ deletedEdges ops := by
  induction ops generalizing G with
  | nil =>
    exact ⟨hxy', by simp [deletedEdges]⟩
  | cons op rest ih =>
    simp only [applyUpdates, List.foldl_cons] at hxy'
    cases op with
    | insertEdge u v =>
      simp only [insertedEdges, List.foldr_cons, Finset.mem_insert, not_or] at hni
      obtain ⟨h1, h2⟩ := ih (applyUpdate G (.insertEdge u v)) hxy' hx hy hni.2
      rcases h1 with hG | ⟨_, _, _, heq⟩
      · exact ⟨hG, h2⟩
      · exact (hni.1 heq).elim
    | deleteEdge u v =>
      obtain ⟨h1, h2⟩ := ih (applyUpdate G (.deleteEdge u v)) hxy' hx hy hni
      refine ⟨h1.1, ?_⟩
      simp only [deletedEdges, List.foldr_cons, Finset.mem_insert, not_or]
      exact ⟨h1.2, h2⟩
    | insertVertex v nbrs =>
      simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or] at hx hy
      obtain ⟨h1, h2⟩ := ih (applyUpdate G (.insertVertex v nbrs)) hxy' hx.2 hy.2 hni
      rcases h1 with hG | ⟨hxv, _, _, _⟩ | ⟨hyv, _, _, _⟩
      · exact ⟨hG, h2⟩
      · exact (hx.1 hxv).elim
      · exact (hy.1 hyv).elim
    | deleteVertex v =>
      simp only [touchedVerts, List.foldr_cons, Finset.mem_insert, not_or] at hx hy
      obtain ⟨h1, h2⟩ := ih (applyUpdate G (.deleteVertex v)) hxy' hx.2 hy.2 hni
      exact ⟨h1.1, h2⟩

end DynGraphDefs

/-! ### Static Linear-Time `O(m + n)` Super-Root DFS -/

section StaticDFS

variable {U : Type*} [DecidableEq U]

private lemma dummy_unit_dfs :
    (⊥ : SimpleGraph Unit).IsDFSTreeAt (⊥ : SimpleGraph Unit) () :=
  isDFSTreeAt_subsingleton ⊥ ⊥ ()

private noncomputable def dummyUnitHLD :
    HeavyLightDecomp dummy_unit_dfs.isTree () :=
  Classical.choice (exists_heavyLightDecomp dummy_unit_dfs.isTree ())

private def allFailedUnit : FaultSet Unit :=
  { failedVerts := {()}, failedEdges := ∅ }

private lemma activeVerts_allFailedUnit : activeVerts allFailedUnit = ∅ := by
  ext x
  cases x
  simp [allFailedUnit]

private def emptySumEquiv (W : Type*) :
    W ≃ {x : Unit // x ∈ activeVerts allFailedUnit} ⊕ W where
  toFun := Sum.inr
  invFun
    | Sum.inl x => False.elim (by simpa [activeVerts_allFailedUnit] using x.2)
    | Sum.inr w => w
  left_inv _ := rfl
  right_inv
    | Sum.inl x => False.elim (by simpa [activeVerts_allFailedUnit] using x.2)
    | Sum.inr _ => rfl

private noncomputable def staticDFSRerootGraph {W : Type*} [Fintype W]
    (H : SimpleGraph W) :
    RerootGraph dummy_unit_dfs dummyUnitHLD (activeVerts allFailedUnit)
      (faultIsAllowed dummyUnitHLD allFailedUnit) W := by
  classical
  let e := emptySumEquiv W
  exact
    { G' := H.comap e.symm
      extraAdj := fun w ↦
        match w with
        | Sum.inl x => False.elim (by simpa [activeVerts_allFailedUnit] using x.2)
        | Sum.inr v => (H.neighborFinset v).toList.map Sum.inr
      isAllowed_symm := faultIsAllowed_symm dummyUnitHLD allFailedUnit
      extraAdj_adj := fun u v hv ↦ by
        cases u with
        | inl x => exact False.elim (by simpa [activeVerts_allFailedUnit] using x.2)
        | inr a =>
          simp only [List.mem_map] at hv
          obtain ⟨b, hb, rfl⟩ := hv
          simpa [e, emptySumEquiv] using
            (SimpleGraph.mem_neighborFinset H a b).mp (Finset.mem_toList.mp hb)
      orig_adj_of_allowed := fun u _ _ _ ↦
        False.elim (by simpa [activeVerts_allFailedUnit] using u.2)
      adj_cases_orig := fun u _ _ ↦
        False.elim (by simpa [activeVerts_allFailedUnit] using u.2)
      adj_extra_left := fun a w hadj ↦ by
        cases w with
        | inl x => exact False.elim (by simpa [activeVerts_allFailedUnit] using x.2)
        | inr b =>
          simp only [List.mem_map]
          exact ⟨b, Finset.mem_toList.mpr ((SimpleGraph.mem_neighborFinset H a b).mpr
            (by simpa [e, emptySumEquiv] using hadj)), rfl⟩
      adj_extra_right := fun u _ _ ↦
        False.elim (by simpa [activeVerts_allFailedUnit] using u.2) }

/-- Static iterative DFS tree computation on any finite connected graph `H : SimpleGraph W`
rooted at `r`, realized via `rerootExec` with empty active base (`active = ∅`, `E = W`). -/
noncomputable def staticDFSGraph {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (r : W) : SimpleGraph W × ℕ :=
  let spd := splitShallowDecomp dummy_unit_dfs dummyUnitHLD allFailedUnit
  let e := emptySumEquiv W
  let rg := staticDFSRerootGraph H
  let fc := (buildCascadedD dummy_unit_dfs dummyUnitHLD).1
  let stF := rerootExec spd rg false fc (Sum.inr r)
  ((rerootTree spd rg false fc (Sum.inr r)).map e.symm.toEmbedding, stF.steps)

/-- Exact correctness and `≤ 2 |E(H)| + |V(H)|` step bound of `staticDFSGraph`. -/
theorem staticDFSGraph_spec {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected) (r : W) :
    let (T, steps) := staticDFSGraph H r
    H.IsDFSTreeAt T r ∧ steps ≤ 2 * H.edgeFinset.card + Fintype.card W := by
  classical
  dsimp only [staticDFSGraph]
  set spd := splitShallowDecomp dummy_unit_dfs dummyUnitHLD allFailedUnit
  set e := emptySumEquiv W
  set rg := staticDFSRerootGraph H
  set fc := (buildCascadedD dummy_unit_dfs dummyUnitHLD).1
  set stF := rerootExec spd rg false fc (Sum.inr r)
  have hconn' : rg.G'.Connected := by
    have : Nonempty ({x : Unit // x ∈ activeVerts allFailedUnit} ⊕ W) := ⟨Sum.inr r⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    have hmap : ∀ {a b : W}, H.Walk a b → rg.G'.Walk (e a) (e b) := by
      intro a b q
      induction q with
      | nil => exact Walk.nil
      | @cons u v z hadj _ ih =>
        exact Walk.cons (by simpa [rg, staticDFSRerootGraph, e, emptySumEquiv] using hadj) ih
    exact ⟨by simpa only [Equiv.apply_symm_apply] using hmap p⟩
  have hDFS' := rerootExec_isDFSTreeAt spd rg false hconn' (Sum.inr r)
  have hDFS : H.IsDFSTreeAt ((rerootTree spd rg false fc (Sum.inr r)).map e.symm.toEmbedding) r :=
    isDFSTreeAt_of_equiv e.symm (G₁ := rg.G') (G₂ := H) (fun _ _ ↦ Iff.rfl) hDFS'
  obtain ⟨hinv, hbud⟩ := rerootExec_log_spec spd rg false (Sum.inr r)
  have hseg_nil : stF.segLog = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro rec hrec
    obtain ⟨hnd, _, _, _, _, _, _, _, _, _⟩ := hinv.2.2.2.2.2.1 rec hrec
    have hact := spd.mem_active_of_in_node rec.node hnd rec.node le_rfl (spd.hi_ge rec.node hnd)
      (spd.nodes_lt rec.node hnd)
    simp [activeVerts_allFailedUnit] at hact
  have hcard_vis : stF.visited.card ≤ Fintype.card W := by
    calc stF.visited.card
        ≤ Fintype.card ({x : Unit // x ∈ activeVerts allFailedUnit} ⊕ W) := Finset.card_le_univ _
      _ = Fintype.card W := by
          rw [Fintype.card_sum, Fintype.card_coe, activeVerts_allFailedUnit, Finset.card_empty,
            zero_add]
  have hsum_extra : ∑ w ∈ stF.visited, (rg.extraAdj w).length ≤ 2 * H.edgeFinset.card := by
    calc ∑ w ∈ stF.visited, (rg.extraAdj w).length
        ≤ ∑ w : {x : Unit // x ∈ activeVerts allFailedUnit} ⊕ W, (rg.extraAdj w).length :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = ∑ v : W, (H.neighborFinset v).card := by
          rw [Fintype.sum_sum_type]
          have h0 : (∑ x : {x : Unit // x ∈ activeVerts allFailedUnit},
              (rg.extraAdj (Sum.inl x)).length) = 0 := by
            apply Finset.sum_eq_zero
            intro x _
            exact False.elim (by simpa [activeVerts_allFailedUnit] using x.2)
          rw [h0, zero_add]
          apply Finset.sum_congr rfl
          intro v _
          simp only [rg, staticDFSRerootGraph, List.length_map, Finset.length_toList]
          congr 1
          ext x
          simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ v : W, H.degree v := by
          apply Finset.sum_congr rfl
          intro v _
          exact (SimpleGraph.card_neighborFinset_eq_degree (G := H) (v := v))
      _ = 2 * H.edgeFinset.card := by
          convert SimpleGraph.sum_degrees_eq_twice_card_edges H
  refine ⟨hDFS, ?_⟩
  have hbud' : stF.steps ≤ stateBudget rg stF := hbud
  rw [stateBudget_eq] at hbud'
  rw [hseg_nil] at hbud'
  simp only [List.map_nil, List.sum_nil, zero_add] at hbud'
  omega

/-- Linear-time static super-root DFS of `G : DynGraph U` (`≤ 2 m + 3 n + 1` steps). -/
noncomputable def staticDFS (G : DynGraph U) :
    SimpleGraph (Option {v : U // v ∈ G.verts}) × ℕ :=
  staticDFSGraph (augmentGraph G.toSimpleGraph) none

/-- `staticDFS G` produces a valid DFS tree of `augmentGraph G.toSimpleGraph` rooted at `none`
in `≤ 2 * G.edgeCount + 3 * G.verts.card + 1` steps. -/
theorem staticDFS_spec (G : DynGraph U) :
    let (T, steps) := staticDFS G
    (augmentGraph G.toSimpleGraph).IsDFSTreeAt T none ∧
    steps ≤ 2 * G.edgeCount + 3 * G.verts.card + 1 := by
  classical
  have h := staticDFSGraph_spec (augmentGraph G.toSimpleGraph)
    (augmentGraph_connected G.toSimpleGraph) none
  dsimp only [staticDFS] at h ⊢
  refine ⟨h.1, ?_⟩
  have he : (augmentGraph G.toSimpleGraph).edgeFinset.card =
      G.edgeCount + G.verts.card := by
    have h1 := augmentGraph_edgeFinset_card G.toSimpleGraph
    rw [Fintype.card_coe] at h1
    unfold DynGraph.edgeCount
    convert h1
  have hv : Fintype.card (Option {v : U // v ∈ G.verts}) = G.verts.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  omega

end StaticDFS

/-! ### Batch-Update DFS (`main.tex:405-409`) -/

/-- Preprocessed base structure on a dynamic graph snapshot `G` (`O(m + n)` space and build). -/
structure DynamicBaseDS (U : Type*) [DecidableEq U] where
  /-- Snapshot graph on which this data structure was built. -/
  G : DynGraph U
  /-- DFS tree of `augmentGraph G.toSimpleGraph` rooted at `none`. -/
  T : SimpleGraph (Option {v : U // v ∈ G.verts})
  /-- Proof that `T` is a DFS tree of `augmentGraph G.toSimpleGraph` rooted at `none`. -/
  hDFS : (augmentGraph G.toSimpleGraph).IsDFSTreeAt T none
  /-- Heavy-light decomposition of `T`. -/
  hld : HeavyLightDecomp hDFS.isTree none
  /-- Total storage in words (`D` + fractionally cascaded `D`). -/
  wordSize : ℕ
  /-- Word-size bound `≤ 7 m + 8 n + 1`. -/
  wordSize_le : wordSize ≤ 7 * G.edgeCount + 8 * G.verts.card + 1

section BatchUpdateDFS

variable {U : Type*} [DecidableEq U]

/-- Build `DynamicBaseDS` on snapshot `G` in `≤ 17 m + 20 n + 3` steps. -/
noncomputable def buildDynamicBase (G : DynGraph U) : DynamicBaseDS U × ℕ := by
  classical
  let s := staticDFS G
  have hDFS : (augmentGraph G.toSimpleGraph).IsDFSTreeAt s.1 none := (staticDFS_spec G).1
  let hld : HeavyLightDecomp hDFS.isTree none :=
    Classical.choice (exists_heavyLightDecomp hDFS.isTree none)
  let D := buildAncestorArrays hDFS hld
  let fc := buildCascadedD hDFS hld
  have hD := theorem_D hDFS hld
  have hFC := buildCascadedD_bounds hDFS hld
  have he : (augmentGraph G.toSimpleGraph).edgeFinset.card = G.edgeCount + G.verts.card := by
    have h1 := augmentGraph_edgeFinset_card G.toSimpleGraph
    rw [Fintype.card_coe] at h1
    unfold DynGraph.edgeCount
    convert h1
  have hv : Fintype.card (Option {v : U // v ∈ G.verts}) = G.verts.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  let ds : DynamicBaseDS U :=
    { G := G
      T := s.1
      hDFS := hDFS
      hld := hld
      wordSize := (∑ u : Option {v : U // v ∈ G.verts}, (D.1 u).size) + fc.1.wordSize
      wordSize_le := by
        dsimp only [D, fc] at hD hFC ⊢
        omega }
  exact (ds, s.2 + D.2 + fc.2)

theorem buildDynamicBase_G (G : DynGraph U) : (buildDynamicBase G).1.G = G := by
  unfold buildDynamicBase; rfl

theorem buildDynamicBase_steps_le (G : DynGraph U) :
    (buildDynamicBase G).2 ≤ 17 * G.edgeCount + 20 * G.verts.card + 3 := by
  classical
  set s := staticDFS G
  set hDFS : (augmentGraph G.toSimpleGraph).IsDFSTreeAt s.1 none := (staticDFS_spec G).1
  set hld : HeavyLightDecomp hDFS.isTree none :=
    Classical.choice (exists_heavyLightDecomp hDFS.isTree none)
  have hD := theorem_D hDFS hld
  have hFC := buildCascadedD_bounds hDFS hld
  have he : (augmentGraph G.toSimpleGraph).edgeFinset.card = G.edgeCount + G.verts.card := by
    have h1 := augmentGraph_edgeFinset_card G.toSimpleGraph
    rw [Fintype.card_coe] at h1
    unfold DynGraph.edgeCount
    convert h1
  have hv : Fintype.card (Option {v : U // v ∈ G.verts}) = G.verts.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have hs : s.2 ≤ 2 * G.edgeCount + 3 * G.verts.card + 1 := (staticDFS_spec G).2
  have hEq : (buildDynamicBase G).2 =
      s.2 + (buildAncestorArrays hDFS hld).2 + (buildCascadedD hDFS hld).2 := by
    unfold buildDynamicBase; rfl
  rw [hEq]
  dsimp only at hD hFC
  omega

/-- Fault set on `Option {v // v ∈ G.verts}` induced by a batch `ops`: marks the old super-root
`none`, every vertex touched by `deleteVertex`/`insertVertex`, and every deleted edge as failed. -/
noncomputable def batchFaultSet (G : DynGraph U) (ops : List (GraphUpdate U)) :
    FaultSet (Option {v : U // v ∈ G.verts}) := by
  classical
  let fv : Finset (Option {v : U // v ∈ G.verts}) :=
    insert none (Finset.univ.filter (fun x : Option {v : U // v ∈ G.verts} ↦
      match x with
      | none => False
      | some v => v.1 ∈ touchedVerts ops))
  let fe : Finset (Sym2 (Option {v : U // v ∈ G.verts})) :=
    Finset.univ.filter (fun e : Sym2 (Option {v : U // v ∈ G.verts}) ↦
      ∃ u v : {w : U // w ∈ G.verts},
        e = s(some u, some v) ∧ s(u.1, v.1) ∈ deletedEdges ops)
  exact { failedVerts := fv, failedEdges := fe }

private lemma batchFaultSet_faultCount_le (G : DynGraph U) (ops : List (GraphUpdate U)) :
    faultCount (batchFaultSet G ops) ≤ ops.length + 1 := by
  classical
  rw [faultCount_eq_add]
  unfold batchFaultSet
  dsimp only
  set S_v : Finset (Option {v : U // v ∈ G.verts}) :=
    Finset.univ.filter (fun x : Option {v : U // v ∈ G.verts} ↦
      match x with
      | none => False
      | some v => v.1 ∈ touchedVerts ops)
  set S_e : Finset (Sym2 (Option {v : U // v ∈ G.verts})) :=
    Finset.univ.filter (fun e : Sym2 (Option {v : U // v ∈ G.verts}) ↦
      ∃ u v : {w : U // w ∈ G.verts},
        e = s(some u, some v) ∧ s(u.1, v.1) ∈ deletedEdges ops)
  have h1 : S_v.card ≤ (touchedVerts ops).card := by
    have hinj : ∀ a ∈ S_v, ∀ b ∈ S_v,
        (match a with | none => none | some v => some v.1) =
        (match b with | none => none | some v => some v.1) → a = b := by
      intro a _ b _ h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some v => simp at h
      | some u =>
        cases b with
        | none => simp at h
        | some v =>
          exact congrArg some (Subtype.ext (Option.some.inj h))
    have hcard := Finset.card_le_card_of_injOn
      (f := fun x : Option {v : U // v ∈ G.verts} ↦
        match x with | none => none | some v => some v.1)
      (s := S_v) (t := (touchedVerts ops).image some)
      (fun a ha ↦ by
        simp only [S_v, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        cases a with
        | none => exact False.elim ha
        | some v => exact Finset.mem_coe.mpr (Finset.mem_image_of_mem some ha))
      (fun a ha b hb h ↦ hinj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at hcard
    exact hcard
  have h2 : S_e.card ≤ (deletedEdges ops).card := by
    let liftE : Sym2 (Option {v : U // v ∈ G.verts}) → Option (Sym2 U) :=
      fun e ↦
        if h : ∃ u v : {w : U // w ∈ G.verts},
            e = s(some u, some v) ∧ s(u.1, v.1) ∈ deletedEdges ops then
          some s((Classical.choose h).1, (Classical.choose (Classical.choose_spec h)).1)
        else none
    have hcard := Finset.card_le_card_of_injOn
      (f := liftE) (s := S_e) (t := (deletedEdges ops).image some)
      (fun e he ↦ by
        simp only [S_e, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
        dsimp only [liftE]
        simp only [he, ↓reduceDIte]
        exact Finset.mem_coe.mpr
          (Finset.mem_image_of_mem some (Classical.choose_spec (Classical.choose_spec he)).2))
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        simp only [S_e, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        dsimp only [liftE] at heq
        simp only [he₁, he₂, ↓reduceDIte, Option.some.injEq] at heq
        have h1' := (Classical.choose_spec (Classical.choose_spec he₁)).1
        have h2' := (Classical.choose_spec (Classical.choose_spec he₂)).1
        rw [h1', h2']
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq ⊢
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨congrArg some (Subtype.ext ha), congrArg some (Subtype.ext hb)⟩
        · exact Or.inr ⟨congrArg some (Subtype.ext ha), congrArg some (Subtype.ext hb)⟩)
    rw [Finset.card_image_of_injective _ (Option.some_injective _)] at hcard
    exact hcard
  have hins := Finset.card_insert_le (none : Option {v : U // v ∈ G.verts}) S_v
  have htot := touched_add_deletedEdges_le ops
  omega

/-- New (or re-inserted) vertices in `applyUpdates G ops` outside the untouched core. -/
def batchNewVerts (G : DynGraph U) (ops : List (GraphUpdate U)) : Finset U :=
  (applyUpdates G ops).verts \ (G.verts \ touchedVerts ops)

private lemma batchNewVerts_card_le (G : DynGraph U) (ops : List (GraphUpdate U)) :
    (batchNewVerts G ops).card ≤ ops.length := by
  have hsub : batchNewVerts G ops ⊆ insertedVerts ops := by
    intro x hx
    rw [batchNewVerts, Finset.mem_sdiff] at hx
    exact mem_insertedVerts_of_new G ops hx.1 hx.2
  exact le_trans (Finset.card_le_card hsub) (insertedVerts_card_le ops)

private lemma mem_activeVerts_batch_iff (G : DynGraph U) (ops : List (GraphUpdate U))
    (x : Option {v : U // v ∈ G.verts}) :
    x ∈ activeVerts (batchFaultSet G ops) ↔
      ∃ v : {w : U // w ∈ G.verts}, x = some v ∧ v.1 ∉ touchedVerts ops := by
  classical
  simp only [mem_activeVerts_iff, batchFaultSet, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_univ, true_and, not_or]
  cases x with
  | none => simp
  | some v =>
    simp

/-- Canonical bijection between `Option {v // v ∈ G'.verts}` (vertices of `augmentGraph G'`) and
`{x // x ∈ activeVerts (batchFaultSet G ops)} ⊕ (Unit ⊕ {v // v ∈ batchNewVerts G ops})`. -/
noncomputable def batchVertEquiv (G : DynGraph U) (ops : List (GraphUpdate U)) :
    Option {v : U // v ∈ (applyUpdates G ops).verts} ≃
      {x : Option {v : U // v ∈ G.verts} // x ∈ activeVerts (batchFaultSet G ops)} ⊕
        (Unit ⊕ {v : U // v ∈ batchNewVerts G ops}) := by
  classical
  refine
    { toFun := fun
        | none => Sum.inr (Sum.inl ())
        | some ⟨v, hv'⟩ =>
            if h : v ∈ G.verts \ touchedVerts ops then
              Sum.inl ⟨some ⟨v, (Finset.mem_sdiff.mp h).1⟩,
                (mem_activeVerts_batch_iff G ops _).mpr ⟨⟨v, (Finset.mem_sdiff.mp h).1⟩, rfl,
                  (Finset.mem_sdiff.mp h).2⟩⟩
            else
              Sum.inr (Sum.inr ⟨v, Finset.mem_sdiff.mpr ⟨hv', h⟩⟩)
      invFun := fun
        | Sum.inr (Sum.inl ()) => none
        | Sum.inl ⟨x, hx⟩ =>
            match x, (mem_activeVerts_batch_iff G ops x).mp hx with
            | some v, h =>
                some ⟨v.1, mem_applyUpdates_verts_of_untouched G ops v.2 (by
                  obtain ⟨w, hw, hnt⟩ := h
                  cases hw; exact hnt)⟩
        | Sum.inr (Sum.inr ⟨v, hv⟩) =>
            some ⟨v, (Finset.mem_sdiff.mp hv).1⟩
      left_inv := fun
        | none => rfl
        | some ⟨v, hv'⟩ => by
            by_cases h : v ∈ G.verts \ touchedVerts ops
            · simp [h]
            · simp [h]
      right_inv := fun
        | Sum.inr (Sum.inl ()) => rfl
        | Sum.inr (Sum.inr ⟨v, hv⟩) => by
            have hnot : v ∉ G.verts \ touchedVerts ops := (Finset.mem_sdiff.mp hv).2
            simp [hnot]
        | Sum.inl ⟨x, hx⟩ => by
            obtain ⟨v, rfl, hnt⟩ := (mem_activeVerts_batch_iff G ops x).mp hx
            have hmem : v.1 ∈ G.verts \ touchedVerts ops := Finset.mem_sdiff.mpr ⟨v.2, hnt⟩
            simp [hmem] }

/-- Explicit extra adjacency list for a batch update `ops`, listing super-root edges, all edges
incident to `batchNewVerts`, and all `insertEdge` operations between surviving old vertices. -/
noncomputable def batchExtraAdj (G : DynGraph U) (ops : List (GraphUpdate U))
    (w : {x : Option {v : U // v ∈ G.verts} // x ∈ activeVerts (batchFaultSet G ops)} ⊕
      (Unit ⊕ {v : U // v ∈ batchNewVerts G ops})) :
    List ({x : Option {v : U // v ∈ G.verts} // x ∈ activeVerts (batchFaultSet G ops)} ⊕
      (Unit ⊕ {v : U // v ∈ batchNewVerts G ops})) := by
  classical
  let G' := applyUpdates G ops
  let act := activeVerts (batchFaultSet G ops)
  let newV := batchNewVerts G ops
  exact match w with
  | Sum.inr (Sum.inl ()) =>
      act.attach.toList.map Sum.inl ++
      newV.attach.toList.map (fun v ↦ Sum.inr (Sum.inr v))
  | Sum.inr (Sum.inr v) =>
      Sum.inr (Sum.inl ()) ::
      (act.attach.toList.filter (fun x ↦
        match x.1 with
        | none => false
        | some u => decide (G'.adj.Adj v.1 u.1))).map Sum.inl ++
      (newV.attach.toList.filter (fun v' ↦ decide (G'.adj.Adj v.1 v'.1))).map
        (fun v' ↦ Sum.inr (Sum.inr v'))
  | Sum.inl x =>
      let uVal : Option U := match x.1 with | none => none | some u => some u.1
      let oldIns : List ({x : Option {v : U // v ∈ G.verts} // x ∈ act} ⊕
          (Unit ⊕ {v : U // v ∈ newV})) :=
        ops.flatMap (fun op ↦
          match op with
          | .insertEdge a b =>
              let l1 :=
                if h1 : uVal = some a then
                  if h2 : ∃ hb : b ∈ G.verts, some ⟨b, hb⟩ ∈ act ∧ G'.adj.Adj a b then
                    [Sum.inl ⟨some ⟨b, h2.1⟩, h2.2.1⟩]
                  else []
                else []
              let l2 :=
                if h1 : uVal = some b then
                  if h2 : ∃ ha : a ∈ G.verts, some ⟨a, ha⟩ ∈ act ∧ G'.adj.Adj b a then
                    [Sum.inl ⟨some ⟨a, h2.1⟩, h2.2.1⟩]
                  else []
                else []
              l1 ++ l2
          | _ => [])
      let toNew : List ({x : Option {v : U // v ∈ G.verts} // x ∈ act} ⊕
          (Unit ⊕ {v : U // v ∈ newV})) :=
        (newV.attach.toList.filter (fun v ↦
          match x.1 with
          | none => false
          | some u => decide (G'.adj.Adj u.1 v.1))).map (fun v ↦ Sum.inr (Sum.inr v))
      Sum.inr (Sum.inl ()) :: (toNew ++ oldIns)

/-- `RerootGraph` realizing `augmentGraph (applyUpdates G ops).toSimpleGraph` over the snapshot
data structure `ds`. -/
noncomputable def batchRerootGraph (ds : DynamicBaseDS U) (ops : List (GraphUpdate U)) :
    RerootGraph ds.hDFS ds.hld (activeVerts (batchFaultSet ds.G ops))
      (faultIsAllowed ds.hld (batchFaultSet ds.G ops))
      (Unit ⊕ {v : U // v ∈ batchNewVerts ds.G ops}) := by
  classical
  let e := batchVertEquiv ds.G ops
  let G' := applyUpdates ds.G ops
  let H := augmentGraph G'.toSimpleGraph
  refine
    { G' := H.comap e.symm
      extraAdj := batchExtraAdj ds.G ops
      isAllowed_symm := faultIsAllowed_symm ds.hld (batchFaultSet ds.G ops)
      extraAdj_adj := fun u w hw ↦ ?_
      orig_adj_of_allowed := fun u v hadj hall ↦ ?_
      adj_cases_orig := fun u v hadj ↦ ?_
      adj_extra_left := fun a w hadj ↦ ?_
      adj_extra_right := fun u a hadj ↦ ?_ }
  · -- extraAdj_adj
    rcases u with ⟨x, hx⟩ | (⟨⟩ | ⟨v, hv⟩)
    · obtain ⟨u₀, rfl, hunt⟩ := (mem_activeVerts_batch_iff ds.G ops x).mp hx
      simp only [batchExtraAdj, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_flatMap] at hw
      rcases hw with rfl | ⟨⟨v, hv⟩, ⟨_, hdec⟩, rfl⟩ | ⟨op, _, hop⟩
      · simp [H, e, batchVertEquiv]
      · simp only [decide_eq_true_eq] at hdec
        simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hdec
      · cases op with
        | insertEdge a b =>
          simp only [List.mem_append] at hop
          rcases hop with h1 | h2
          · split_ifs at h1 with ha hb
            · simp only [List.mem_singleton] at h1
              subst h1
              have huEq : u₀.1 = a := Option.some.inj ha
              subst huEq
              simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hb.2.2
            · simp at h1
            · simp at h1
          · split_ifs at h2 with hb ha
            · simp only [List.mem_singleton] at h2
              subst h2
              have huEq : u₀.1 = b := Option.some.inj hb
              subst huEq
              simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using ha.2.2
            · simp at h2
            · simp at h2
        | deleteEdge _ _ | insertVertex _ _ | deleteVertex _ => simp at hop
    · simp only [batchExtraAdj, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨⟨x, hx⟩, _, rfl⟩ | ⟨⟨v, hv⟩, _, rfl⟩
      · obtain ⟨u₀, rfl, _⟩ := (mem_activeVerts_batch_iff ds.G ops x).mp hx
        simp [H, e, batchVertEquiv]
      · simp [H, e, batchVertEquiv]
    · simp only [batchExtraAdj, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_filter] at hw
      rcases hw with (rfl | ⟨⟨x, hx⟩, ⟨_, hdec'⟩, rfl⟩) | ⟨⟨v', hv'⟩, ⟨_, hdec'⟩, rfl⟩
      · simp [H, e, batchVertEquiv]
      · obtain ⟨u₀, rfl, _⟩ := (mem_activeVerts_batch_iff ds.G ops x).mp hx
        simp only [decide_eq_true_eq] at hdec'
        simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hdec'
      · simp only [decide_eq_true_eq] at hdec'
        simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hdec'
  · -- orig_adj_of_allowed
    obtain ⟨u₀, hu_eq, hunt⟩ := (mem_activeVerts_batch_iff ds.G ops u.1).mp u.2
    obtain ⟨v₀, hv_eq, hvnt⟩ := (mem_activeVerts_batch_iff ds.G ops v.1).mp v.2
    have hall' := (faultIsAllowed_eq_true_iff ds.hld (batchFaultSet ds.G ops)
      (ds.hld.dfnVal_lt_card u.1) (ds.hld.dfnVal_lt_card v.1)).mp hall
    rw [ds.hld.vertexOfDfn_dfnVal, ds.hld.vertexOfDfn_dfnVal] at hall'
    have hnd : s(u₀.1, v₀.1) ∉ deletedEdges ops := by
      intro hmem
      apply hall'.2.2
      simp only [batchFaultSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u₀, v₀, by rw [hu_eq, hv_eq], hmem⟩
    have hadjG : ds.G.adj.Adj u₀.1 v₀.1 := by
      rw [hu_eq, hv_eq] at hadj
      exact hadj
    have hadjG' := applyUpdates_adj_of_untouched_not_deleted ds.G ops hadjG hunt hvnt hnd
    rcases u with ⟨x, hx⟩
    rcases v with ⟨y, hy⟩
    dsimp only at hu_eq hv_eq
    subst hu_eq; subst hv_eq
    simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hadjG'
  · -- adj_cases_orig
    rcases u with ⟨x, hx⟩
    rcases v with ⟨y, hy⟩
    obtain ⟨u₀, rfl, hunt⟩ := (mem_activeVerts_batch_iff ds.G ops x).mp hx
    obtain ⟨v₀, rfl, hvnt⟩ := (mem_activeVerts_batch_iff ds.G ops y).mp hy
    have hadjG' : G'.adj.Adj u₀.1 v₀.1 := by
      simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hadj
    by_cases hins : s(u₀.1, v₀.1) ∈ insertedEdges ops
    · right
      have hex : ∃ a b : U, GraphUpdate.insertEdge a b ∈ ops ∧ s(u₀.1, v₀.1) = s(a, b) := by
        clear hadj hadjG' hx hy hunt hvnt
        induction ops with
        | nil => simp [insertedEdges] at hins
        | cons op rest ih =>
          cases op with
          | insertEdge a b =>
            simp only [insertedEdges, List.foldr_cons, Finset.mem_insert] at hins
            rcases hins with hEq | hrest
            · exact ⟨a, b, List.mem_cons_self .., hEq⟩
            · obtain ⟨a', b', hmem, hEq⟩ := ih hrest
              exact ⟨a', b', List.mem_cons_of_mem _ hmem, hEq⟩
          | deleteEdge _ _ | insertVertex _ _ | deleteVertex _ =>
            obtain ⟨a', b', hmem, hEq⟩ := ih hins
            exact ⟨a', b', List.mem_cons_of_mem _ hmem, hEq⟩
      obtain ⟨a, b, hop_mem, hEq⟩ := hex
      simp only [batchExtraAdj, List.mem_cons, List.mem_append, List.mem_flatMap]
      right; right
      refine ⟨GraphUpdate.insertEdge a b, hop_mem, ?_⟩
      dsimp only
      rw [List.mem_append]
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
      rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        have h1 : (some u₀.1 : Option U) = some a := congrArg some ha
        have h2 : ∃ hb' : b ∈ ds.G.verts,
            some ⟨b, hb'⟩ ∈ activeVerts (batchFaultSet ds.G ops) ∧
              (applyUpdates ds.G ops).adj.Adj a b :=
          ⟨hb ▸ v₀.2, by convert hy; exact hb.symm, ha ▸ hb ▸ hadjG'⟩
        simp only [h1, h2, ↓reduceDIte, List.mem_singleton]
        congr 1
        apply Subtype.ext
        exact congrArg some (Subtype.ext hb)
      · right
        have h1 : (some u₀.1 : Option U) = some b := congrArg some ha
        have h2 : ∃ ha' : a ∈ ds.G.verts,
            some ⟨a, ha'⟩ ∈ activeVerts (batchFaultSet ds.G ops) ∧
              (applyUpdates ds.G ops).adj.Adj b a :=
          ⟨hb ▸ v₀.2, by convert hy; exact hb.symm, ha ▸ hb ▸ hadjG'⟩
        simp only [h1, h2, ↓reduceDIte, List.mem_singleton]
        congr 1
        apply Subtype.ext
        exact congrArg some (Subtype.ext hb)
    · left
      obtain ⟨hadjG, hnd⟩ :=
        orig_adj_and_not_deleted_of_applyUpdates_adj ds.G ops hadjG' hunt hvnt hins
      refine ⟨hadjG, ?_⟩
      rw [faultIsAllowed_eq_true_iff ds.hld (batchFaultSet ds.G ops)
        (ds.hld.dfnVal_lt_card _) (ds.hld.dfnVal_lt_card _),
        ds.hld.vertexOfDfn_dfnVal, ds.hld.vertexOfDfn_dfnVal]
      refine ⟨(Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2, ?_⟩
      intro hfe
      simp only [batchFaultSet, Finset.mem_filter, Finset.mem_univ, true_and] at hfe
      obtain ⟨a, b, hab, hdel⟩ := hfe
      have hEq : s(u₀.1, v₀.1) = s(a.1, b.1) := by
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Option.some.injEq] at hab ⊢
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
      exact hnd (hEq ▸ hdel)
  · -- adj_extra_left
    rcases a with ⟨⟩ | ⟨v, hv⟩
    · rcases w with ⟨x, hx⟩ | (⟨⟩ | ⟨v', hv'⟩)
      · simp only [batchExtraAdj, List.mem_append, List.mem_map]
        left
        exact ⟨⟨x, hx⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      · simp [H, e, batchVertEquiv] at hadj
      · simp only [batchExtraAdj, List.mem_append, List.mem_map]
        right
        exact ⟨⟨v', hv'⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
    · rcases w with ⟨x, hx⟩ | (⟨⟩ | ⟨v', hv'⟩)
      · obtain ⟨u₀, rfl, _⟩ := (mem_activeVerts_batch_iff ds.G ops x).mp hx
        have hadjG' : G'.adj.Adj v u₀.1 := by
          simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hadj
        simp only [batchExtraAdj, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter]
        left; right
        refine ⟨⟨some u₀, hx⟩, ⟨Finset.mem_toList.mpr (Finset.mem_attach _ _),
          by simpa using hadjG'⟩, rfl⟩
      · simp [batchExtraAdj]
      · have hadjG' : G'.adj.Adj v v' := by
          simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hadj
        simp only [batchExtraAdj, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter]
        right
        refine ⟨⟨v', hv'⟩, ⟨Finset.mem_toList.mpr (Finset.mem_attach _ _),
          by simpa using hadjG'⟩, rfl⟩
  · -- adj_extra_right
    rcases u with ⟨x, hx⟩
    obtain ⟨u₀, rfl, _⟩ := (mem_activeVerts_batch_iff ds.G ops x).mp hx
    rcases a with ⟨⟩ | ⟨v, hv⟩
    · simp [batchExtraAdj]
    · have hadjG' : G'.adj.Adj u₀.1 v := by
        simpa [H, e, batchVertEquiv, DynGraph.toSimpleGraph] using hadj
      simp only [batchExtraAdj, List.mem_cons, List.mem_append, List.mem_map, List.mem_filter]
      right; left
      refine ⟨⟨v, hv⟩, ⟨Finset.mem_toList.mpr (Finset.mem_attach _ _),
        by simpa using hadjG'⟩, rfl⟩

private lemma batchExtraAdj_sum_le (G : DynGraph U) (ops : List (GraphUpdate U)) :
    let act := activeVerts (batchFaultSet G ops)
    let newV := batchNewVerts G ops
    (∑ w : {x : Option {v : U // v ∈ G.verts} // x ∈ act} ⊕
      (Unit ⊕ {v : U // v ∈ newV}), (batchExtraAdj G ops w).length) ≤
      2 * (G.verts.card + 1) + 4 * ops.length + 2 * G.verts.card * ops.length +
        ops.length * ops.length := by
  classical
  intro act newV
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hact_le : act.card ≤ G.verts.card := by
    have hsub : act ⊆ Finset.univ.filter (fun x : Option {v : U // v ∈ G.verts} ↦ x.isSome) := by
      intro x hx
      obtain ⟨v, rfl, _⟩ := (mem_activeVerts_batch_iff G ops x).mp hx
      simp
    have hcard : (Finset.univ.filter
        (fun x : Option {v : U // v ∈ G.verts} ↦ x.isSome)).card = G.verts.card := by
      have heq : (Finset.univ.filter (fun x : Option {v : U // v ∈ G.verts} ↦ x.isSome)) =
          Finset.univ.image some := by
        ext x; cases x <;> simp
      rw [heq, Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
        Fintype.card_coe]
    exact hcard ▸ Finset.card_le_card hsub
  have hnew_le : newV.card ≤ ops.length := batchNewVerts_card_le G ops
  -- Super-root contribution
  have hroot : (∑ x : Unit, (batchExtraAdj G ops (Sum.inr (Sum.inl x))).length) =
      act.card + newV.card := by
    simp only [Fintype.sum_unique, batchExtraAdj, List.length_append, List.length_map,
      Finset.length_toList, Finset.card_attach]
    rfl
  -- New vertices contribution
  have hnew_sum : (∑ v : {v : U // v ∈ newV},
      (batchExtraAdj G ops (Sum.inr (Sum.inr v))).length) ≤
      newV.card + newV.card * act.card + newV.card * newV.card := by
    have hpt : ∀ v : {v : U // v ∈ newV},
        (batchExtraAdj G ops (Sum.inr (Sum.inr v))).length ≤ 1 + act.card + newV.card := by
      intro v
      simp only [batchExtraAdj, List.length_append, List.length_cons, List.length_map]
      have h1 := List.length_filter_le
        (fun x : {x : Option {v : U // v ∈ G.verts} // x ∈ act} ↦
          match x.1 with | none => false | some u => decide ((applyUpdates G ops).adj.Adj v.1 u.1))
        act.attach.toList
      have h2 := List.length_filter_le
        (fun v' : {v : U // v ∈ newV} ↦ decide ((applyUpdates G ops).adj.Adj v.1 v'.1))
        newV.attach.toList
      have hc1 : act.attach.toList.length = act.card := by simp [Finset.length_toList]
      have hc2 : newV.attach.toList.length = newV.card := by simp [Finset.length_toList]
      dsimp only [act, newV] at h1 h2 hc1 hc2 ⊢
      omega
    calc ∑ v : {v : U // v ∈ newV}, (batchExtraAdj G ops (Sum.inr (Sum.inr v))).length
        ≤ ∑ _v : {v : U // v ∈ newV}, (1 + act.card + newV.card) :=
          Finset.sum_le_sum (fun v _ ↦ hpt v)
      _ = newV.card * (1 + act.card + newV.card) := by simp
      _ = newV.card + newV.card * act.card + newV.card * newV.card := by ring
  -- Active old vertices contribution
  let G' := applyUpdates G ops
  let oldInsLen (x : {x : Option {v : U // v ∈ G.verts} // x ∈ act}) (op : GraphUpdate U) : ℕ :=
    let uVal : Option U := match x.1 with | none => none | some u => some u.1
    match op with
    | .insertEdge a b =>
        (if _ : uVal = some a then
          if _ : ∃ hb : b ∈ G.verts, some ⟨b, hb⟩ ∈ act ∧ G'.adj.Adj a b then 1 else 0
        else 0) +
        (if _ : uVal = some b then
          if _ : ∃ ha : a ∈ G.verts, some ⟨a, ha⟩ ∈ act ∧ G'.adj.Adj b a then 1 else 0
        else 0)
    | _ => 0
  have hold_pt : ∀ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
      (batchExtraAdj G ops (Sum.inl x)).length ≤
        1 + newV.card + (ops.map (oldInsLen x)).sum := by
    intro x
    simp only [batchExtraAdj, List.length_cons, List.length_append, List.length_map,
      List.length_flatMap]
    have h1 := List.length_filter_le
      (fun v : {v : U // v ∈ newV} ↦
        match x.1 with | none => false | some u => decide ((applyUpdates G ops).adj.Adj u.1 v.1))
      newV.attach.toList
    have hc1 : newV.attach.toList.length = newV.card := by simp [Finset.length_toList]
    have h1' : (List.filter (fun v : {v : U // v ∈ batchNewVerts G ops} ↦
        match x.1 with | none => false | some u => decide ((applyUpdates G ops).adj.Adj u.1 v.1))
        (batchNewVerts G ops).attach.toList).length ≤ newV.card := by
      dsimp only [newV] at h1 hc1 ⊢; omega
    have hadd : ∀ a b c d : ℕ, a ≤ b → c = d → a + c + 1 ≤ 1 + b + d := by intros; omega
    apply hadd _ _ _ _ h1'
    congr 1
    apply List.map_congr_left
    intro op _
    cases op with
    | insertEdge a b =>
      dsimp only [oldInsLen, G', act]
      rw [List.length_append]
      split_ifs <;> rfl
    | deleteEdge _ _ | insertVertex _ _ | deleteVertex _ => rfl
  have hold_ins_sum : (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
      (ops.map (oldInsLen x)).sum) ≤ 2 * ops.length := by
    have hswap : ∀ l : List (GraphUpdate U),
        (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act}, (l.map (oldInsLen x)).sum) ≤
          2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons op rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_add_distrib]
        have hop : (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act}, oldInsLen x op) ≤ 2 := by
          cases op with
          | insertEdge a b =>
            dsimp only [oldInsLen]
            rw [Finset.sum_add_distrib]
            have hbound : ∀ t : U,
                (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
                  if (match x.1 with | none => none | some u => some u.1) = some t then 1 else 0) ≤
                  1 := by
              intro t
              rw [Finset.sum_boole, Nat.cast_id]
              apply Finset.card_le_one.mpr
              intro x₁ hx₁ x₂ hx₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
              rcases x₁ with ⟨o₁, ho₁⟩
              rcases x₂ with ⟨o₂, ho₂⟩
              cases o₁ with
              | none => simp at hx₁
              | some u₁ =>
                cases o₂ with
                | none => simp at hx₂
                | some u₂ =>
                  simp only [Option.some.injEq] at hx₁ hx₂
                  apply Subtype.ext
                  exact congrArg some (Subtype.ext (hx₁.trans hx₂.symm))
            have ha : (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
                if _ : (match x.1 with | none => none | some u => some u.1) = some a then
                  if _ : ∃ hb : b ∈ G.verts, some ⟨b, hb⟩ ∈ act ∧ G'.adj.Adj a b then 1 else 0
                else 0) ≤ 1 := by
              refine le_trans (Finset.sum_le_sum (fun x _ ↦ ?_)) (hbound a)
              split_ifs <;> omega
            have hb : (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
                if _ : (match x.1 with | none => none | some u => some u.1) = some b then
                  if _ : ∃ ha : a ∈ G.verts, some ⟨a, ha⟩ ∈ act ∧ G'.adj.Adj b a then 1 else 0
                else 0) ≤ 1 := by
              refine le_trans (Finset.sum_le_sum (fun x _ ↦ ?_)) (hbound b)
              split_ifs <;> omega
            omega
          | deleteEdge _ _ | insertVertex _ _ | deleteVertex _ => simp [oldInsLen]
        omega
    exact hswap ops
  have hold_sum : (∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
      (batchExtraAdj G ops (Sum.inl x)).length) ≤
      act.card + act.card * newV.card + 2 * ops.length := by
    calc ∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
          (batchExtraAdj G ops (Sum.inl x)).length
        ≤ ∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act},
            (1 + newV.card + (ops.map (oldInsLen x)).sum) :=
          Finset.sum_le_sum (fun x _ ↦ hold_pt x)
      _ = act.card * (1 + newV.card) +
            ∑ x : {x : Option {v : U // v ∈ G.verts} // x ∈ act}, (ops.map (oldInsLen x)).sum := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ act.card + act.card * newV.card + 2 * ops.length := by
          have hmul : act.card * (1 + newV.card) = act.card + act.card * newV.card := by ring
          omega
  have hm1 : act.card * newV.card ≤ G.verts.card * ops.length := Nat.mul_le_mul hact_le hnew_le
  have hm2 : newV.card * act.card ≤ G.verts.card * ops.length := by
    rw [Nat.mul_comm]; exact hm1
  have hm3 : newV.card * newV.card ≤ ops.length * ops.length := Nat.mul_le_mul hnew_le hnew_le
  have h2m : 2 * G.verts.card * ops.length = 2 * (G.verts.card * ops.length) := by ring
  omega

/-- **Batch-update DFS (`main.tex:405-409`)**: given a preprocessed snapshot `ds` and a mixed batch
`ops` of vertex/edge insertions and deletions, computes a DFS tree of
`augmentGraph (applyUpdates ds.G ops).toSimpleGraph` rooted at `none`. -/
noncomputable def batchUpdateDFS (ds : DynamicBaseDS U) (ops : List (GraphUpdate U)) :
    SimpleGraph (Option {v : U // v ∈ (applyUpdates ds.G ops).verts}) × ℕ := by
  classical
  let F := batchFaultSet ds.G ops
  let spd := splitShallowDecomp ds.hDFS ds.hld F
  let rg := batchRerootGraph ds ops
  let fc := (buildCascadedD ds.hDFS ds.hld).1
  let e := batchVertEquiv ds.G ops
  let stF := rerootExec spd rg true fc (e none)
  exact ((rerootTree spd rg true fc (e none)).map e.symm.toEmbedding,
    2 * (ds.G.verts.card + 1) + stF.steps)

/-- **Correctness and complexity of `batchUpdateDFS`** (`main.tex:405-409`): for any vertex bound
`N ≥ ds.G.verts.card` and any mixed batch `ops` of length `|ops| ≤ 2 (N + 1)`, `batchUpdateDFS`
returns a valid DFS tree of `augmentGraph (applyUpdates ds.G ops).toSimpleGraph` rooted at `none`
in `≤ 12 (N + 1) (log₂ (N + 1) + 2)² + 16 |ops| (N + 1) (log₂ (N + 1) + 2)` steps. -/
theorem batchUpdateDFS_spec (ds : DynamicBaseDS U) (ops : List (GraphUpdate U))
    {N : ℕ} (hV : ds.G.verts.card ≤ N) (hsize : ops.length ≤ 2 * (N + 1)) :
    let (Tstar, steps) := batchUpdateDFS ds ops
    let n₁ := N + 1
    let L := Nat.log 2 n₁ + 2
    (augmentGraph (applyUpdates ds.G ops).toSimpleGraph).IsDFSTreeAt Tstar none ∧
    steps ≤ 12 * n₁ * L ^ 2 + 16 * ops.length * n₁ * L := by
  classical
  dsimp only [batchUpdateDFS]
  set F := batchFaultSet ds.G ops
  set spd := splitShallowDecomp ds.hDFS ds.hld F
  set rg := batchRerootGraph ds ops
  set fc := (buildCascadedD ds.hDFS ds.hld).1
  set e := batchVertEquiv ds.G ops
  set stF := rerootExec spd rg true fc (e none)
  have hconn' : rg.G'.Connected := by
    have hconn := augmentGraph_connected (applyUpdates ds.G ops).toSimpleGraph
    have : Nonempty ({x : Option {v : U // v ∈ ds.G.verts} // x ∈ activeVerts F} ⊕
        (Unit ⊕ {v : U // v ∈ batchNewVerts ds.G ops})) := ⟨e none⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hconn (e.symm x) (e.symm y)
    have hmap : ∀ {a b : Option {v : U // v ∈ (applyUpdates ds.G ops).verts}},
        (augmentGraph (applyUpdates ds.G ops).toSimpleGraph).Walk a b →
        rg.G'.Walk (e a) (e b) := by
      intro a b q
      induction q with
      | nil => exact Walk.nil
      | @cons u v z hadj _ ih =>
        exact Walk.cons (by simpa [rg, batchRerootGraph, e] using hadj) ih
    exact ⟨by simpa only [Equiv.apply_symm_apply] using hmap p⟩
  have hDFS' := rerootExec_isDFSTreeAt spd rg true hconn' (e none)
  have hDFS_aug :
      (augmentGraph (applyUpdates ds.G ops).toSimpleGraph).IsDFSTreeAt
        ((rerootTree spd rg true fc (e none)).map e.symm.toEmbedding) none :=
    isDFSTreeAt_of_equiv e.symm (G₁ := rg.G')
      (G₂ := augmentGraph (applyUpdates ds.G ops).toSimpleGraph) (fun _ _ ↦ Iff.rfl) hDFS'
  refine ⟨hDFS_aug, ?_⟩
  have hsteps : stF.steps ≤
      10 * Fintype.card (Option {v : U // v ∈ ds.G.verts}) * spd.height *
        (Nat.log 2 (Fintype.card (Option {v : U // v ∈ ds.G.verts})) + 2) +
      2 * totalDisallowedSum ds.hDFS ds.hld (activeVerts F) (faultIsAllowed ds.hld F) +
      Fintype.card (Unit ⊕ {v : U // v ∈ batchNewVerts ds.G ops}) +
      ∑ w, (rg.extraAdj w).length := rerootExec_steps_le_FC spd rg (e none)
  have hcardV : Fintype.card (Option {v : U // v ∈ ds.G.verts}) = ds.G.verts.card + 1 := by
    rw [Fintype.card_option, Fintype.card_coe]
  have hht : spd.height =
      maxFaultsOnRootLeafPath ds.hDFS.isTree none F + Nat.log 2 (ds.G.verts.card + 1) + 1 := by
    rw [splitShallowDecomp_height, hcardV]
  have hk' : maxFaultsOnRootLeafPath ds.hDFS.isTree none F ≤ ops.length + 1 :=
    le_trans (maxFaultsOnRootLeafPath_le_faultCount ds.hDFS.isTree none F)
      (batchFaultSet_faultCount_le ds.G ops)
  have hskip : totalDisallowedSum ds.hDFS ds.hld (activeVerts F) (faultIsAllowed ds.hld F) ≤
      (N + 1) * (ops.length + 1) := by
    have h1 := totalDisallowedSum_fault_le ds.hDFS ds.hld F
    rw [hcardV] at h1
    exact le_trans h1 (Nat.mul_le_mul (by omega) hk')
  have hcardE : Fintype.card (Unit ⊕ {v : U // v ∈ batchNewVerts ds.G ops}) ≤ ops.length + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe]
    have h := batchNewVerts_card_le ds.G ops
    omega
  have hext : (∑ w, (rg.extraAdj w).length) ≤
      2 * (ds.G.verts.card + 1) + 4 * ops.length + 2 * ds.G.verts.card * ops.length +
        ops.length * ops.length :=
    batchExtraAdj_sum_le ds.G ops
  rw [hcardV, hht] at hsteps
  set n₀ := ds.G.verts.card + 1
  set n₁ := N + 1
  set L₀ := Nat.log 2 n₀ + 2
  set L := Nat.log 2 n₁ + 2
  set k := ops.length
  have hn0_le : n₀ ≤ n₁ := by omega
  have hlog_le : Nat.log 2 n₀ ≤ Nat.log 2 n₁ := Nat.log_mono_right hn0_le
  have hL0_le : L₀ ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hn1 : 1 ≤ n₁ := by omega
  have hterm1 : 10 * n₀ * (maxFaultsOnRootLeafPath ds.hDFS.isTree none F + Nat.log 2 n₀ + 1) * L₀ ≤
      10 * n₁ * L ^ 2 + 10 * k * n₁ * L := by
    have hfac : maxFaultsOnRootLeafPath ds.hDFS.isTree none F + Nat.log 2 n₀ + 1 ≤ L + k := by
      omega
    calc 10 * n₀ * (maxFaultsOnRootLeafPath ds.hDFS.isTree none F + Nat.log 2 n₀ + 1) * L₀
        ≤ 10 * n₁ * (L + k) * L :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hn0_le) hfac) hL0_le
      _ = 10 * n₁ * L ^ 2 + 10 * k * n₁ * L := by ring
  have hk2 : k * k ≤ 2 * k * n₁ := by
    calc k * k ≤ k * (2 * n₁) := Nat.mul_le_mul_left k hsize
      _ = 2 * k * n₁ := by ring
  have h2nk : 2 * ds.G.verts.card * k ≤ 2 * k * n₁ := by
    calc 2 * ds.G.verts.card * k ≤ 2 * n₁ * k := Nat.mul_le_mul_right k (by omega)
      _ = 2 * k * n₁ := by ring
  have hk_n1 : k ≤ k * n₁ := Nat.le_mul_of_pos_right k hn1
  have hkn1_L : 11 * k * n₁ ≤ 6 * k * n₁ * L := by
    have hmul : 11 * (k * n₁) ≤ 6 * L * (k * n₁) :=
      Nat.mul_le_mul_right (k * n₁) (by omega)
    have h1 : 11 * (k * n₁) = 11 * k * n₁ := by ring
    have h2 : 6 * L * (k * n₁) = 6 * k * n₁ * L := by ring
    omega
  have hn1_L2 : 7 * n₁ ≤ 2 * n₁ * L ^ 2 := by
    have hLsq : 4 ≤ L ^ 2 := by
      calc 4 = 2 * 2 := by norm_num
        _ ≤ L * L := Nat.mul_le_mul hL2 hL2
        _ = L ^ 2 := by ring
    have hmul : 7 * n₁ ≤ (2 * L ^ 2) * n₁ := Nat.mul_le_mul_right n₁ (by omega)
    have h2 : (2 * L ^ 2) * n₁ = 2 * n₁ * L ^ 2 := by ring
    omega
  have hskip_exp : 2 * (n₁ * (k + 1)) = 2 * n₁ + 2 * (k * n₁) := by ring
  have h11 : 11 * k * n₁ = 11 * (k * n₁) := by ring
  have h2kn : 2 * k * n₁ = 2 * (k * n₁) := by ring
  have htot_eq : (10 * n₁ * L ^ 2 + 2 * n₁ * L ^ 2) + (10 * k * n₁ * L + 6 * k * n₁ * L) =
      12 * n₁ * L ^ 2 + 16 * k * n₁ * L := by ring
  have hsteps_n : stF.steps ≤
      10 * n₀ * (maxFaultsOnRootLeafPath ds.hDFS.isTree none F + Nat.log 2 n₀ + 1) * L₀ +
      2 * (n₁ * (k + 1)) + (k + 1) +
      (2 * n₀ + 4 * k + 2 * ds.G.verts.card * k + k * k) := by
    omega
  omega

end BatchUpdateDFS

end Papers.arxiv_1810_01726
