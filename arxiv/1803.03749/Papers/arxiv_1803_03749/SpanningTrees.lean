module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.Graph.Subgraph
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.Tree
public import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism

import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Counting Spanning Trees in a Graph (§§1–2)

Formalization of Sections 1 and 2 of Anton Petrunin's *"Counting trees in a graph"*
(`arXiv:1803.03749v1`), developed on canonical multigraph carriers under standard Lean axioms:

- **Multigraph isomorphism invariance & tree count**: invariance of `Graph.spanningTreeSets` and
  `Graph.spanningTreeCount` under `Graph.Iso`, vanishing on disconnected multigraphs, and
  `T.spanningTreeCount = 1` for every tree `T`.
- **Airline benchmark (`airlineGraph`)**: the 4-vertex, 6-edge multigraph with parallel edges and
  a loop at `c`, its vertex degrees `(1, 4, 4, 3)`, connectedness, and exact spanning-tree count
  `airlineGraph.spanningTreeCount = 5`.
- **Cycle deletion criterion & Exercises 1–3**: equivalence between preserving connectedness under
  single-edge deletion and lying on a cycle, existence of a degree-1 vertex in a finite tree with at
  least two vertices, `E(T).ncard + 1 = V(T).ncard`, invariance of the first Betti number
  `(E(G) \ E(H)).ncard = G.cyclomaticNumber`, and multiplicative splitting
  `G.spanningTreeCount = Δ₁.spanningTreeCount * Δ₂.spanningTreeCount` across a bridge.
- **Deletion–contraction & diagram reductions**: Petrunin's recurrence `(*)` for non-loop edges,
  loop deletion invariance, leaf deletion invariance, and the double-pendant reduction
  `(attachDoublePendant Δ v₀ hv₀).spanningTreeCount = 2 * Δ.spanningTreeCount`.
-/

public section

open Set
open scoped Graph Sym2

universe u v u' v'

namespace Papers.arxiv_1803_03749

/-! ### 1. Multigraph Isomorphism Invariance and Basic Spanning-Tree Counts -/

section IsomorphismAndTrees

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'} {T : Graph α β}

/-- Restricting a multigraph isomorphism `φ : G.Iso H` to a subset `S ⊆ E(G)` yields an
isomorphism between `G.restrict S` and `H.restrict (φ.mapEdgeSet S)`. -/
def Iso.restrictIso (φ : G.Iso H) {S : Set β} (_hS : S ⊆ E(G)) :
    (G.restrict S).Iso (H.restrict (φ.mapEdgeSet S)) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨(φ.vertexEquiv ⟨x.1, by simpa using x.2⟩).1, by simp⟩
      invFun := fun y ↦ ⟨(φ.vertexEquiv.symm ⟨y.1, by simpa using y.2⟩).1, by simp⟩
      left_inv := fun x ↦ Subtype.ext <|
        congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply ⟨x.1, by simpa using x.2⟩)
      right_inv := fun y ↦ Subtype.ext <|
        congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply ⟨y.1, by simpa using y.2⟩) }
  edgeEquiv :=
    { toFun := fun e ↦
        have heG : e.1 ∈ E(G) := (by simpa using e.2 : e.1 ∈ E(G) ∩ S).1
        have heS : e.1 ∈ S := (by simpa using e.2 : e.1 ∈ E(G) ∩ S).2
        ⟨(φ.edgeEquiv ⟨e.1, heG⟩).1, ⟨(φ.edgeEquiv ⟨e.1, heG⟩).2,
          (φ.mem_mapEdgeSet_iff S (φ.edgeEquiv ⟨e.1, heG⟩)).mpr (by simpa using heS)⟩⟩
      invFun := fun e ↦
        have heH : e.1 ∈ E(H) := (by simpa using e.2 : e.1 ∈ E(H) ∩ φ.mapEdgeSet S).1
        have heM : e.1 ∈ φ.mapEdgeSet S := (by simpa using e.2 : e.1 ∈ E(H) ∩ φ.mapEdgeSet S).2
        ⟨(φ.edgeEquiv.symm ⟨e.1, heH⟩).1, ⟨(φ.edgeEquiv.symm ⟨e.1, heH⟩).2,
          (φ.mem_mapEdgeSet_iff S ⟨e.1, heH⟩).mp heM⟩⟩
      left_inv := fun e ↦ Subtype.ext <| by
        have heG : e.1 ∈ E(G) := (by simpa using e.2 : e.1 ∈ E(G) ∩ S).1
        dsimp only
        exact congrArg Subtype.val (φ.edgeEquiv.symm_apply_apply ⟨e.1, heG⟩)
      right_inv := fun e ↦ Subtype.ext <| by
        have heH : e.1 ∈ E(H) := (by simpa using e.2 : e.1 ∈ E(H) ∩ φ.mapEdgeSet S).1
        dsimp only
        exact congrArg Subtype.val (φ.edgeEquiv.apply_symm_apply ⟨e.1, heH⟩) }
  map_isLink_iff := fun e x y ↦ by
    have heG : e.1 ∈ E(G) := (by simpa using e.2 : e.1 ∈ E(G) ∩ S).1
    have heS : e.1 ∈ S := (by simpa using e.2 : e.1 ∈ E(G) ∩ S).2
    have heM : (φ.edgeEquiv ⟨e.1, heG⟩).1 ∈ φ.mapEdgeSet S :=
      (φ.mem_mapEdgeSet_iff S (φ.edgeEquiv ⟨e.1, heG⟩)).mpr (by simpa using heS)
    simp only [Graph.restrict_isLink, heS, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ (φ.map_isLink_iff ⟨e.1, heG⟩ ⟨x.1, by simpa using x.2⟩
        ⟨y.1, by simpa using y.2⟩).mp h,
      fun h ↦ ⟨heM, (φ.map_isLink_iff ⟨e.1, heG⟩ ⟨x.1, by simpa using x.2⟩
        ⟨y.1, by simpa using y.2⟩).mpr h⟩⟩

/-- A multigraph isomorphism `φ : G.Iso H` induces a bijection between spanning-tree edge sets. -/
def Iso.spanningTreeSetsEquiv (φ : G.Iso H) : G.spanningTreeSets ≃ H.spanningTreeSets where
  toFun T :=
    ⟨φ.mapEdgeSet T.1, φ.mapEdgeSet_subset_edgeSet T.1,
      (Graph.isSpanningTree_def _ _).mpr ⟨H.restrict_isSpanningSubgraph (φ.mapEdgeSet T.1),
        (Iso.restrictIso φ T.2.1).isTree_iff.mp T.2.2.isTree⟩⟩
  invFun S :=
    ⟨φ.symm.mapEdgeSet S.1, φ.symm.mapEdgeSet_subset_edgeSet S.1,
      (Graph.isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph (φ.symm.mapEdgeSet S.1),
        (Iso.restrictIso φ.symm S.2.1).isTree_iff.mp S.2.2.isTree⟩⟩
  left_inv T := Subtype.ext (φ.symm_mapEdgeSet_mapEdgeSet T.2.1)
  right_inv S := Subtype.ext <| by
    have h := φ.symm.symm_mapEdgeSet_mapEdgeSet S.2.1; rwa [φ.symm_symm] at h

/-- Isomorphic multigraphs have the same number of spanning trees. -/
theorem Iso.spanningTreeCount_eq (φ : G.Iso H) : G.spanningTreeCount = H.spanningTreeCount := by
  rw [Graph.spanningTreeCount_def, Graph.spanningTreeCount_def]
  exact Set.ncard_congr' (Iso.spanningTreeSetsEquiv φ)

/-- A disconnected multigraph has `0` spanning trees. -/
theorem spanningTreeCount_eq_zero_of_not_connected (h : ¬ G.Connected) :
    G.spanningTreeCount = 0 := by
  rw [Graph.spanningTreeCount_def, Graph.spanningTreeSets_eq_empty_of_not_connected h,
    Set.ncard_empty]

/-- Every tree `T` has a unique spanning tree (itself), so `T.spanningTreeCount = 1`. -/
theorem spanningTreeCount_eq_one_of_isTree (hT : T.IsTree) : T.spanningTreeCount = 1 := by
  have hset : T.spanningTreeSets = {E(T)} := by
    ext S
    simp only [Graph.mem_spanningTreeSets_iff, mem_singleton_iff]
    refine ⟨fun ⟨hSE, hST⟩ ↦ subset_antisymm hSE fun e he ↦ by_contra fun heS ↦ ?_, ?_⟩
    · obtain ⟨x, y, hxy⟩ := T.exists_isLink_of_mem_edgeSet he
      have hsub : T.restrict S ≤ T.deleteEdges {e} := by
        rw [← T.restrict_edgeSet_sdiff_eq_deleteEdges]
        exact T.restrict_mono_right fun f hfS ↦ ⟨hSE hfS, fun hfe ↦ heS (hfe ▸ hfS)⟩
      have hreach : (T.restrict S).Reachable x y :=
        hST.isTree.connected.reachable (by simpa using hxy.left_mem) (by simpa using hxy.right_mem)
      exact (hT.isForest.isBridge he).not_reachable_deleteEdges hxy (hreach.mono hsub)
    · rintro rfl
      refine ⟨Subset.rfl, (Graph.isSpanningTree_def _ _).mpr ?_⟩
      rw [T.restrict_self]; exact ⟨Graph.IsSpanningSubgraph.rfl, hT⟩
  rw [Graph.spanningTreeCount_def, hset, Set.ncard_singleton]

end IsomorphismAndTrees

/-! ### 2. Section 1 Airline Benchmark (`arXiv:1803.03749v1`, lines 24–138) -/

section AirlineGraph

/-- Unordered endpoint pair of each of the six flights `0, …, 5` in Petrunin's airline graph on
airports `a = 0, b = 1, c = 2, d = 3`. -/
@[expose] def airlineEnds : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(1, 3)
  | 2 => s(1, 3)
  | 3 => s(1, 2)
  | 4 => s(2, 3)
  | 5 => s(2, 2)

/-- Petrunin's 4-vertex, 6-edge airline multigraph with edge `(0, 1)`, two parallel edges `(1, 3)`,
edges `(1, 2)` and `(2, 3)`, and a loop `(2, 2)` at `c = 2`. -/
@[expose] def airlineGraph : Graph (Fin 4) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = airlineEnds e
  isLink_symm _ _ := { symm _ _ h := Sym2.eq_swap.trans h }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ by
      fin_cases e
      · exact ⟨0, 1, by decide⟩
      · exact ⟨1, 3, by decide⟩
      · exact ⟨1, 3, by decide⟩
      · exact ⟨1, 2, by decide⟩
      · exact ⟨2, 3, by decide⟩
      · exact ⟨2, 2, by decide⟩,
      fun _ ↦ mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] private theorem airlineGraph_vertexSet : V(airlineGraph) = Set.univ := rfl

@[simp] private theorem airlineGraph_edgeSet : E(airlineGraph) = Set.univ := rfl

@[simp] private theorem airlineGraph_isLink (e : Fin 6) (x y : Fin 4) :
    airlineGraph.IsLink e x y ↔ s(x, y) = airlineEnds e := Iff.rfl

@[simp] private theorem airlineGraph_inc (e : Fin 6) (x : Fin 4) :
    airlineGraph.Inc e x ↔ ∃ y : Fin 4, s(x, y) = airlineEnds e := by
  simp [Graph.Inc]

@[simp] private theorem airlineGraph_isLoopAt (e : Fin 6) (x : Fin 4) :
    airlineGraph.IsLoopAt e x ↔ s(x, x) = airlineEnds e := Iff.rfl

private def airlineIncFinset (v : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter fun e : Fin 6 ↦ ∃ y : Fin 4, s(v, y) = airlineEnds e

private def airlineLoopFinset (v : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter fun e : Fin 6 ↦ s(v, v) = airlineEnds e

private theorem airlineGraph_degree_eq_card (v : Fin 4) :
    airlineGraph.degree v = (airlineIncFinset v).card + (airlineLoopFinset v).card := by
  have hinc : airlineGraph.incidenceSet v = (airlineIncFinset v : Set (Fin 6)) := by
    ext e; simp [airlineIncFinset]
  have hloop : airlineGraph.loopSet v = (airlineLoopFinset v : Set (Fin 6)) := by
    ext e; simp [airlineLoopFinset]
  rw [airlineGraph.degree_eq_ncard_add_ncard_of_finite v, hinc, hloop,
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- Vertex degrees of `airlineGraph`: `deg(a) = 1`, `deg(b) = 4`, `deg(c) = 4`, `deg(d) = 3`,
counting the loop at `c` twice. -/
theorem airlineGraph_degree :
    airlineGraph.degree 0 = 1 ∧ airlineGraph.degree 1 = 4 ∧
      airlineGraph.degree 2 = 4 ∧ airlineGraph.degree 3 = 3 := by
  simp only [airlineGraph_degree_eq_card]
  decide

/-- Petrunin's airline multigraph is connected. -/
theorem airlineGraph_connected : airlineGraph.Connected := by
  have h01 : airlineGraph.IsLink 0 0 1 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have h13 : airlineGraph.IsLink 1 1 3 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have h12 : airlineGraph.IsLink 3 1 2 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have hreach0 : ∀ x : Fin 4, airlineGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Graph.Reachable.refl (by simp)
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
  rw [Graph.connected_iff_forall_reachable]
  exact ⟨⟨0, by simp⟩, fun x y _ _ ↦ (hreach0 x).symm.trans (hreach0 y)⟩

private def airlineTreeList : Finset (Finset (Fin 6)) :=
  {{0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 2, 3}, {0, 1, 3}}

private lemma airline_restrict_reachable {S : Finset (Fin 6)} {e : Fin 6} {x y : Fin 4}
    (heS : e ∈ S) (hlink : airlineGraph.IsLink e x y) :
    (airlineGraph.restrict (S : Set (Fin 6))).Reachable x y :=
  Graph.IsLink.reachable (e := e) (Eq.mpr (Graph.restrict_isLink _ _ _ _ _) ⟨heS, hlink⟩)

private theorem airlineTreeList_mem_spanningTreeSets {S : Finset (Fin 6)}
    (hS : S ∈ airlineTreeList) : (S : Set (Fin 6)) ∈ airlineGraph.spanningTreeSets := by
  rw [airlineGraph.mem_spanningTreeSets_iff_connected_and_ncard]
  have hV : V(airlineGraph).ncard = 4 := by simp
  simp only [airlineGraph_edgeSet, subset_univ, true_and, Set.ncard_coe_finset, hV]
  have h01 : airlineGraph.IsLink 0 0 1 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have h13_1 : airlineGraph.IsLink 1 1 3 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have h13_2 : airlineGraph.IsLink 2 1 3 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have h12 : airlineGraph.IsLink 3 1 2 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  have h23 : airlineGraph.IsLink 4 2 3 := by
    simp only [Fin.isValue, airlineGraph_isLink]; decide
  simp only [airlineTreeList, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨Graph.connected_iff_forall_reachable.mpr ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩,
      by decide⟩
    suffices h0 : ∀ z : Fin 4, (airlineGraph.restrict _).Reachable 0 z from
      (h0 x).symm.trans (h0 y)
    intro z
    fin_cases z
    · exact Graph.Reachable.refl (by simp)
    · exact airline_restrict_reachable (by decide) h01
    · first
        | exact (airline_restrict_reachable (by decide) h01).trans
            (airline_restrict_reachable (by decide) h12)
        | exact (airline_restrict_reachable (by decide) h01).trans
            ((airline_restrict_reachable (by decide) h13_1).trans
              (airline_restrict_reachable (by decide) h23).symm)
        | exact (airline_restrict_reachable (by decide) h01).trans
            ((airline_restrict_reachable (by decide) h13_2).trans
              (airline_restrict_reachable (by decide) h23).symm)
    · first
        | exact (airline_restrict_reachable (by decide) h01).trans
            (airline_restrict_reachable (by decide) h13_1)
        | exact (airline_restrict_reachable (by decide) h01).trans
            (airline_restrict_reachable (by decide) h13_2)
        | exact (airline_restrict_reachable (by decide) h01).trans
            ((airline_restrict_reachable (by decide) h12).trans
              (airline_restrict_reachable (by decide) h23))

private lemma isCycle_cons3 {α : Type u} {β : Type v} {G : Graph α β} {u v w : α} {e₁ e₂ e₃ : β}
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (h₃ : G.IsLink e₃ w u)
    (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u) (he₁₂ : e₁ ≠ e₂) (he₁₃ : e₁ ≠ e₃) (he₂₃ : e₂ ≠ e₃) :
    (Graph.Walk.cons e₁ h₁ (Graph.Walk.cons e₂ h₂ (Graph.Walk.cons e₃ h₃ .nil))).IsCycle := by
  rw [Graph.Walk.isCycle_def]
  simp [Graph.Walk.edges_cons, Graph.Walk.edges_nil, Graph.Walk.support_cons,
    Graph.Walk.support_nil, hvw, hvu, hwu, he₁₂, he₁₃, he₂₃]

private theorem mem_airlineTreeList_of_spanningTreeSets {T : Set (Fin 6)} [Fintype T]
    (hT : T ∈ airlineGraph.spanningTreeSets) : T.toFinset ∈ airlineTreeList := by
  have h5 : (5 : Fin 6) ∉ T :=
    airlineGraph.notMem_of_isLoopAt_of_mem_spanningTreeSets (x := 2)
      (by simp only [Fin.isValue, airlineGraph_isLoopAt]; decide) hT
  have h0 : (0 : Fin 6) ∈ T := by
    obtain ⟨p, -⟩ := (hT.2.isTree.connected.reachable
      (by simp : (0 : Fin 4) ∈ V(airlineGraph.restrict T))
      (by simp : (1 : Fin 4) ∈ V(airlineGraph.restrict T))).exists_isPath
    cases p with
    | cons e he _ =>
      have hinc : ∃ y : Fin 4, s(0, y) = airlineEnds e := by simpa using he.2.inc_left
      have he0 : e = 0 := by fin_cases e <;> first | rfl | exact absurd hinc (by decide)
      exact he0 ▸ he.1
  have h12 : ¬ ((1 : Fin 6) ∈ T ∧ (2 : Fin 6) ∈ T) := by
    rintro ⟨h1, h2⟩
    have heq := hT.2.isTree.isForest.eq_of_isLink
      (⟨h1, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
        (airlineGraph.restrict T).IsLink 1 1 3)
      (⟨h2, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
        (airlineGraph.restrict T).IsLink 2 1 3)
    cases heq
  have h134 : ¬ ((1 : Fin 6) ∈ T ∧ (3 : Fin 6) ∈ T ∧ (4 : Fin 6) ∈ T) := by
    rintro ⟨h1, h3, h4⟩
    exact Graph.isForest_def.mp hT.2.isTree.isForest _
      (isCycle_cons3
        (⟨h1, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
          (airlineGraph.restrict T).IsLink 1 1 3)
        (⟨h4, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
          (airlineGraph.restrict T).IsLink 4 3 2)
        (⟨h3, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
          (airlineGraph.restrict T).IsLink 3 2 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have h234 : ¬ ((2 : Fin 6) ∈ T ∧ (3 : Fin 6) ∈ T ∧ (4 : Fin 6) ∈ T) := by
    rintro ⟨h2, h3, h4⟩
    exact Graph.isForest_def.mp hT.2.isTree.isForest _
      (isCycle_cons3
        (⟨h2, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
          (airlineGraph.restrict T).IsLink 2 1 3)
        (⟨h4, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
          (airlineGraph.restrict T).IsLink 4 3 2)
        (⟨h3, by simp only [Fin.isValue, airlineGraph_isLink]; decide⟩ :
          (airlineGraph.restrict T).IsLink 3 2 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hcard : T.toFinset.card = 3 := by
    have hV : V(airlineGraph).ncard = 4 := by simp
    have hc := (airlineGraph.mem_spanningTreeSets_iff_connected_and_ncard.mp hT).2.2
    rw [← Set.coe_toFinset T, Set.ncard_coe_finset] at hc; omega
  have h0' : (0 : Fin 6) ∈ T.toFinset := Set.mem_toFinset.mpr h0
  have hcard2 : (T.toFinset.erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem h0']; omega
  obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.mp hcard2
  have ha0 : a ≠ 0 := fun h ↦ Finset.notMem_erase 0 T.toFinset (by rw [herase]; simp [h])
  have hb0 : b ≠ 0 := fun h ↦ Finset.notMem_erase 0 T.toFinset (by rw [herase]; simp [h])
  have hSeq : T.toFinset = {0, a, b} := by
    rw [← Finset.insert_erase h0', herase]
  have h5' : (5 : Fin 6) ∉ ({0, a, b} : Finset (Fin 6)) :=
    hSeq ▸ fun h ↦ h5 (Set.mem_toFinset.mp h)
  have h12' : ¬ ((1 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6)) ∧
      (2 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6))) :=
    hSeq ▸ fun ⟨x, y⟩ ↦ h12 ⟨Set.mem_toFinset.mp x, Set.mem_toFinset.mp y⟩
  have h134' : ¬ ((1 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6)) ∧
      (3 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6)) ∧
      (4 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6))) :=
    hSeq ▸ fun ⟨x, y, z⟩ ↦
      h134 ⟨Set.mem_toFinset.mp x, Set.mem_toFinset.mp y, Set.mem_toFinset.mp z⟩
  have h234' : ¬ ((2 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6)) ∧
      (3 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6)) ∧
      (4 : Fin 6) ∈ ({0, a, b} : Finset (Fin 6))) :=
    hSeq ▸ fun ⟨x, y, z⟩ ↦
      h234 ⟨Set.mem_toFinset.mp x, Set.mem_toFinset.mp y, Set.mem_toFinset.mp z⟩
  rw [hSeq]
  clear T ‹Fintype T› hT h5 h0 h12 h134 h234 hcard h0' hcard2 herase hSeq
  revert a b; decide

/-- Petrunin's airline multigraph has `τ(Γ) = 5` spanning trees. -/
theorem airlineGraph_spanningTreeCount : airlineGraph.spanningTreeCount = 5 := by
  classical
  have hset : airlineGraph.spanningTreeSets =
      (fun S : Finset (Fin 6) ↦ (S : Set (Fin 6))) ''
        (airlineTreeList : Set (Finset (Fin 6))) := by
    ext T
    simp only [mem_image, Finset.mem_coe]
    refine ⟨fun hT ↦ ⟨T.toFinset, mem_airlineTreeList_of_spanningTreeSets hT, Set.coe_toFinset T⟩,
      fun ⟨S, hS, hST⟩ ↦ hST ▸ airlineTreeList_mem_spanningTreeSets hS⟩
  rw [Graph.spanningTreeCount_def, hset,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  decide

end AirlineGraph

/-! ### 3. Section 1 Cycle Deletion Criterion and Exercises 1–3 (`trees.tex`, lines 61–175) -/

section CycleCriterionAndExercises

variable {α : Type u} {β : Type v} {G T : Graph α β}

/-- **Cycle Deletion Criterion**: deleting an edge `e` from a connected multigraph `G` preserves
connectedness if and only if `e` is not a bridge of `G`. -/
theorem connected_deleteEdges_singleton_iff_not_isBridge (hG : G.Connected) (e : β) :
    (G.deleteEdges {e}).Connected ↔ ¬ G.IsBridge e :=
  (not_iff_comm.mp hG.isBridge_iff_not_connected_deleteEdges.symm).symm

/-- Deleting an edge `e ∈ E(G)` from a connected multigraph `G` preserves connectedness if and
only if `e` lies on some cycle of `G`. -/
theorem connected_deleteEdges_singleton_iff_exists_isCycle (hG : G.Connected) {e : β}
    (he : e ∈ E(G)) :
    (G.deleteEdges {e}).Connected ↔ ∃ u : α, ∃ p : G.Walk u u, p.IsCycle ∧ e ∈ p.edges := by
  rw [connected_deleteEdges_singleton_iff_not_isBridge hG e, G.isBridge_iff_forall_cycle_notMem he]
  push Not; rfl

/-- **Section 1, Exercise 1**: Every finite tree `T` with at least two vertices has a vertex of
degree `1`. -/
theorem exists_vertex_degree_eq_one_of_isTree [Finite V(T)] (hT : T.IsTree)
    (hcard : 2 ≤ V(T).ncard) : ∃ v ∈ V(T), T.degree v = 1 := by
  have := hT.finite_edgeSet.to_subtype
  obtain ⟨u, _, -, hu, -⟩ := hT.exists_ne_isLeaf hcard
  exact ⟨u, hu.vertex_mem, (T.isLeaf_iff_degree_eq_one (T.finite_incidenceSet u)).mp hu⟩

/-- **Section 1, Exercise 2 (additive form)**: Every finite tree `T` satisfies
`E(T).ncard + 1 = V(T).ncard`, proved by induction on `V(T).ncard` via leaf deletion. -/
theorem ncard_edgeSet_add_one_eq_ncard_vertexSet_of_isTree [Finite V(T)] (hT : T.IsTree) :
    E(T).ncard + 1 = V(T).ncard := by
  suffices h : ∀ (n : ℕ) {K : Graph α β} [Finite V(K)],
      K.IsTree → V(K).ncard = n → E(K).ncard + 1 = V(K).ncard from h V(T).ncard hT rfl
  intro n
  induction n with
  | zero =>
    intro K _ hK _
    have hpos : 0 < V(K).ncard := (Set.ncard_pos (Set.toFinite V(K))).mpr hK.nonempty
    omega
  | succ n ih =>
    intro K _ hK hVn
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨v₀, hv₀⟩ := hK.nonempty
      have hVeq : V(K) = {v₀} :=
        (Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hv₀)
          (by rw [hVn, Set.ncard_singleton]) (Set.toFinite V(K))).symm
      have hEempty : E(K) = ∅ := eq_empty_of_forall_notMem fun e he ↦ by
        obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
        have hx : x = v₀ := mem_singleton_iff.mp (hVeq ▸ hxy.left_mem)
        have hy : y = v₀ := mem_singleton_iff.mp (hVeq ▸ hxy.right_mem)
        rw [hx, hy] at hxy; exact hK.loopless.not_isLoopAt e v₀ hxy
      rw [hEempty, Set.ncard_empty, hVn]
    · obtain ⟨v, hvV, hdeg⟩ := exists_vertex_degree_eq_one_of_isTree hK (by omega)
      have := hK.finite_edgeSet.to_subtype
      have hvLeaf : K.IsLeaf v := (K.isLeaf_iff_degree_eq_one (K.finite_incidenceSet v)).mpr hdeg
      have hVdiff : (V(K) \ {v}).ncard = n := by
        have hstep := Set.ncard_sdiff_singleton_add_one hvV (Set.toFinite V(K)); omega
      have hne : (V(K) \ {v}).Nonempty :=
        (Set.ncard_pos ((Set.toFinite V(K)).sdiff)).mp (by omega)
      have hK' : (K.deleteVerts {v}).IsTree := hK.isTree_deleteVerts_singleton_of_isLeaf hvLeaf hne
      have hV' : Finite V(K.deleteVerts {v}) := by
        rw [Graph.vertexSet_deleteVerts]; exact (Set.toFinite V(K)).sdiff.to_subtype
      have ih' := @ih (K.deleteVerts {v}) hV' hK'
        (by rw [Graph.vertexSet_deleteVerts]; exact hVdiff)
      rw [Graph.vertexSet_deleteVerts, hVdiff] at ih'
      obtain ⟨⟨e₀, he₀, huniq⟩, -⟩ := Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hvLeaf
      have hEsdiff : E(K) \ {e₀} = E(K.deleteVerts {v}) := by
        ext f
        simp only [mem_sdiff, mem_singleton_iff, Graph.edgeSet_deleteVerts, mem_ofPred_eq]
        refine ⟨fun ⟨hf, hfe⟩ ↦ ?_, fun ⟨x, y, hfxy, hxv, hyv⟩ ↦ ?_⟩
        · obtain ⟨x, y, hfxy⟩ := K.exists_isLink_of_mem_edgeSet hf
          exact ⟨x, y, hfxy, fun hxv ↦ hfe (huniq f (hxv ▸ hfxy.inc_left)),
            fun hyv ↦ hfe (huniq f (hyv ▸ hfxy.inc_right))⟩
        · refine ⟨hfxy.edge_mem, fun hfe ↦ ?_⟩
          subst hfe; rcases he₀.eq_or_eq_of_isLink hfxy with rfl | rfl
          exacts [hxv rfl, hyv rfl]
      have hEstep := Set.ncard_sdiff_singleton_add_one he₀.edge_mem (Set.toFinite E(K))
      rw [hEsdiff] at hEstep; omega

/-- **Section 1, Exercise 2 (subtraction form)**: Every finite tree `T` satisfies
`E(T).ncard = V(T).ncard - 1`. -/
theorem ncard_edgeSet_eq_ncard_vertexSet_sub_one_of_isTree [Finite V(T)] (hT : T.IsTree) :
    E(T).ncard = V(T).ncard - 1 := by
  have h := ncard_edgeSet_add_one_eq_ncard_vertexSet_of_isTree hT; omega

/-- **First Betti Number Invariance**: For any finite connected multigraph `G` and any spanning
tree `H` of `G`, the number of deleted edges `(E(G) \ E(H)).ncard` equals `G.cyclomaticNumber`. -/
theorem ncard_sdiff_spanningTree_eq_cyclomaticNumber [Finite V(G)] [Finite E(G)]
    {H : Graph α β} (hH : H.IsSpanningTree G) :
    (E(G) \ E(H)).ncard = G.cyclomaticNumber :=
  hH.isSpanningForest.ncard_sdiff_edgeSet_eq_cyclomaticNumber

private lemma induce_reachable_partition_of_bridge (hG : G.Connected) {e : β} {u v : α}
    (he : G.IsLink e u v) (hnreach : ¬ (G.deleteEdges {e}).Reachable u v) :
    let V₁ := {x ∈ V(G) | (G.deleteEdges {e}).Reachable u x}
    let V₂ := {x ∈ V(G) | (G.deleteEdges {e}).Reachable v x}
    u ∈ V₁ ∧ v ∈ V₂ ∧ Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = V(G) := by
  intro V₁ V₂
  refine ⟨⟨he.left_mem, Graph.Reachable.refl (by simpa using he.left_mem)⟩,
    ⟨he.right_mem, Graph.Reachable.refl (by simpa using he.right_mem)⟩,
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hnreach (hx₁.2.trans hx₂.2.symm), ?_⟩
  ext x
  simp only [mem_union, mem_ofPred_eq, V₁, V₂]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
  rcases he.symm.reachable_deleteEdges_or_reachable_deleteEdges_or
      (hG.reachable he.left_mem hx).symm with hxu | hxv | hxu
  exacts [Or.inl ⟨hx, hxu.symm⟩, Or.inr ⟨hx, hxv.symm⟩, Or.inl ⟨hx, hxu.symm⟩]

private lemma walk_stay_in_part_of_notMem_edge {V₁ : Set α} {e : β}
    (he_cross : ∀ {f x y}, G.IsLink f x y → f ≠ e → (x ∈ V₁ ↔ y ∈ V₁))
    {T : Set β} {a b : α} (ha : a ∈ V₁) (p : (G.restrict T).Walk a b) (hep : e ∉ p.edges) :
    (∀ z ∈ p.support, z ∈ V₁) ∧
      (∀ f ∈ p.edges, f ∈ E((G.induce V₁).restrict (T ∩ E(G.induce V₁)))) := by
  induction p with
  | nil => simp [ha]
  | @cons x y z f hf p ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at hep
    have hy : y ∈ V₁ := (he_cross hf.2 (Ne.symm hep.1)).mp ha
    have hfΔ : f ∈ E(G.induce V₁) := ⟨x, y, hf.2, ha, hy⟩
    obtain ⟨hsup, hedg⟩ := ih hy hep.2
    refine ⟨fun w hw ↦ ?_, fun g hg ↦ ?_⟩
    · simp only [Graph.Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun h ↦ h ▸ ha) (hsup w)
    · simp only [Graph.Walk.edges_cons, List.mem_cons] at hg
      rcases hg with rfl | hg'
      · exact ⟨hfΔ, hf.1, hfΔ⟩
      · exact hedg g hg'

private lemma induce_spanningTree_of_bridge {V₁ V₂ : Set α} (hV₁ : V₁ ⊆ V(G))
    (hdisj : Disjoint V₁ V₂) {e : β} {u v : α} (he : G.IsLink e u v) (hu : u ∈ V₁) (hv : v ∈ V₂)
    (he_cross : ∀ {f x y}, G.IsLink f x y → f ≠ e → (x ∈ V₁ ↔ y ∈ V₁))
    {T : Set β} (hT : T ∈ G.spanningTreeSets) :
    T ∩ E(G.induce V₁) ∈ (G.induce V₁).spanningTreeSets := by
  let Δ₁ := G.induce V₁
  have hle : Δ₁.restrict (T ∩ E(Δ₁)) ≤ G.restrict T :=
    ⟨fun z hz ↦ by
        simp only [Graph.vertexSet_restrict, Graph.vertexSet_induce, Δ₁] at hz
        exact by simpa using hV₁ hz,
      fun g a b hg ↦ by
        rw [Graph.restrict_isLink, Graph.induce_isLink] at hg
        rw [Graph.restrict_isLink]
        exact ⟨hg.1.1, hg.2.1⟩⟩
  refine ⟨inter_subset_right, (Graph.isSpanningTree_def _ _).mpr
    ⟨Δ₁.restrict_isSpanningSubgraph _, (Graph.isTree_def _).mpr ⟨?_, ?_⟩⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨u, by simpa [Δ₁] using hu⟩, fun x y hx hy ↦ ?_⟩
    simp only [Graph.vertexSet_restrict, Graph.vertexSet_induce] at hx hy
    obtain ⟨p, hp⟩ := (hT.2.isTree.connected.reachable
      (by simpa using hV₁ hx) (by simpa using hV₁ hy)).exists_isPath
    have hep : e ∉ p.edges := by
      intro hep
      obtain ⟨x', y', he', q, r, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hep
      have htrail := hp.isTrail
      rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons] at htrail
      have heq : e ∉ q.edges := fun hmem ↦ List.disjoint_of_nodup_append htrail hmem (by simp)
      have her : e ∉ r.edges := ((List.nodup_append.mp htrail).2.1).notMem
      have hx' : x' ∈ V₁ := (walk_stay_in_part_of_notMem_edge he_cross hx q heq).1 x' (by simp)
      have hy' : y' ∈ V₁ := by
        have her' : e ∉ r.reverse.edges := by simpa using her
        exact (walk_stay_in_part_of_notMem_edge he_cross hy r.reverse her').1 y' (by simp)
      rcases he.eq_and_eq_or_eq_and_eq he'.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.mp hdisj hy' hv
      · exact Set.disjoint_left.mp hdisj hx' hv
    obtain ⟨_, hedg⟩ := walk_stay_in_part_of_notMem_edge he_cross hx p hep
    exact (p.transfer hle hedg).reachable (by simp only [Graph.vertexSet_restrict]; exact hx)
  · exact hT.2.isTree.isForest.anti hle

private lemma union_bridge_mem_spanningTreeSets (hG : G.Connected) {e : β} {u v : α}
    (he : G.IsLink e u v) (hnreach : ¬ (G.deleteEdges {e}).Reachable u v)
    {T₁ T₂ : Set β}
    (hT₁ : T₁ ∈ (G.induce {x ∈ V(G) | (G.deleteEdges {e}).Reachable u x}).spanningTreeSets)
    (hT₂ : T₂ ∈ (G.induce {x ∈ V(G) | (G.deleteEdges {e}).Reachable v x}).spanningTreeSets) :
    insert e (T₁ ∪ T₂) ∈ G.spanningTreeSets := by
  let V₁ := {x ∈ V(G) | (G.deleteEdges {e}).Reachable u x}
  let V₂ := {x ∈ V(G) | (G.deleteEdges {e}).Reachable v x}
  let Δ₁ := G.induce V₁
  let Δ₂ := G.induce V₂
  let T := insert e (T₁ ∪ T₂)
  obtain ⟨hu, hv, hdisj, hunion⟩ := induce_reachable_partition_of_bridge hG he hnreach
  have he_cross₁ : ∀ {f x y}, G.IsLink f x y → f ≠ e → (x ∈ V₁ ↔ y ∈ V₁) := by
    intro f x y hfxy hfe
    have hr : (G.deleteEdges {e}).Reachable x y :=
      Graph.IsLink.reachable (e := f) (Eq.mpr (G.deleteEdges_isLink {e} f x y) ⟨hfxy, hfe⟩)
    exact ⟨fun hx ↦ ⟨hfxy.right_mem, hx.2.trans hr⟩, fun hy ↦ ⟨hfxy.left_mem, hy.2.trans hr.symm⟩⟩
  have he_cross₂ : ∀ {f x y}, G.IsLink f x y → f ≠ e → (x ∈ V₂ ↔ y ∈ V₂) := by
    intro f x y hfxy hfe
    have hr : (G.deleteEdges {e}).Reachable x y :=
      Graph.IsLink.reachable (e := f) (Eq.mpr (G.deleteEdges_isLink {e} f x y) ⟨hfxy, hfe⟩)
    exact ⟨fun hx ↦ ⟨hfxy.right_mem, hx.2.trans hr⟩, fun hy ↦ ⟨hfxy.left_mem, hy.2.trans hr.symm⟩⟩
  have hE_disj : Disjoint E(Δ₁) E(Δ₂) := Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    obtain ⟨x₁, _, h₁, hx₁, _⟩ := hf₁
    obtain ⟨x₂, y₂, h₂, hx₂, hy₂⟩ := hf₂
    rcases h₁.left_eq_or_eq h₂ with rfl | rfl
    exacts [Set.disjoint_left.mp hdisj hx₁ hx₂, Set.disjoint_left.mp hdisj hx₁ hy₂]
  have he_not_Δ₁ : e ∉ E(Δ₁) := fun ⟨x, y, hexy, hx, hy⟩ ↦ by
    rcases he.eq_and_eq_or_eq_and_eq hexy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.disjoint_left.mp hdisj hy hv, Set.disjoint_left.mp hdisj hx hv]
  have he_not_Δ₂ : e ∉ E(Δ₂) := fun ⟨x, y, hexy, hx, hy⟩ ↦ by
    rcases he.eq_and_eq_or_eq_and_eq hexy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.disjoint_left.mp hdisj hu hx, Set.disjoint_left.mp hdisj hu hy]
  have hle₁ : Δ₁.restrict T₁ ≤ G.restrict T :=
    ⟨fun x hx ↦ by
        simp only [Graph.vertexSet_restrict, Graph.vertexSet_induce, Δ₁, V₁, mem_sep_iff] at hx
        exact by simpa using hx.1,
      fun f a b hf ↦ by
        rw [Graph.restrict_isLink, Graph.induce_isLink] at hf
        rw [Graph.restrict_isLink]
        exact ⟨Or.inr (Or.inl hf.1), hf.2.1⟩⟩
  have hle₂ : Δ₂.restrict T₂ ≤ G.restrict T :=
    ⟨fun x hx ↦ by
        simp only [Graph.vertexSet_restrict, Graph.vertexSet_induce, Δ₂, V₂, mem_sep_iff] at hx
        exact by simpa using hx.1,
      fun f a b hf ↦ by
        rw [Graph.restrict_isLink, Graph.induce_isLink] at hf
        rw [Graph.restrict_isLink]
        exact ⟨Or.inr (Or.inr hf.1), hf.2.1⟩⟩
  refine ⟨insert_subset he.edge_mem (union_subset
    (hT₁.1.trans (G.induce_le (show V₁ ⊆ V(G) from fun _ h ↦ h.1)).edgeSet_mono)
    (hT₂.1.trans (G.induce_le (show V₂ ⊆ V(G) from fun _ h ↦ h.1)).edgeSet_mono)),
    (Graph.isSpanningTree_def _ _).mpr
      ⟨G.restrict_isSpanningSubgraph T, (Graph.isTree_def _).mpr ⟨?_, ?_⟩⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    have huv : (G.restrict T).Reachable u v :=
      Graph.IsLink.reachable (e := e) ⟨mem_insert e _, he⟩
    have hfrom_u : ∀ x ∈ V(G), (G.restrict T).Reachable u x := fun x hx ↦ by
      rcases (hunion.symm ▸ hx : x ∈ V₁ ∪ V₂) with hx₁ | hx₂
      · exact (hT₁.2.isTree.connected.reachable (by simpa [Δ₁] using hu)
          (by simpa [Δ₁] using hx₁)).mono hle₁
      · exact huv.trans
          ((hT₂.2.isTree.connected.reachable (by simpa [Δ₂] using hv)
            (by simpa [Δ₂] using hx₂)).mono hle₂)
    exact ⟨⟨u, by simpa using he.left_mem⟩, fun x y hx hy ↦
      (hfrom_u x (by simpa using hx)).symm.trans (hfrom_u y (by simpa using hy))⟩
  · refine Graph.isForest_def.mpr fun w c hc ↦ ?_
    by_cases hec : e ∈ c.edges
    · obtain ⟨x', y', he', q, r, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hec
      have htrail := hc.isTrail
      rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons] at htrail
      have heq : e ∉ q.edges := fun hmem ↦ List.disjoint_of_nodup_append htrail hmem (by simp)
      have her : e ∉ r.edges := ((List.nodup_append.mp htrail).2.1).notMem
      have hsub_del : ∀ f ∈ (r.append q).edges, f ∈ E(G.deleteEdges {e}) := fun f hf ↦ by
        rw [Graph.Walk.edges_append, List.mem_append] at hf
        have hfe : f ≠ e := fun hfe ↦
          hf.elim (fun hfr ↦ her (hfe ▸ hfr)) (fun hfq ↦ heq (hfe ▸ hfq))
        have hfE : f ∈ E(G) := ((r.append q).edges_subset_edgeSet
          (by rw [Graph.Walk.edges_append, List.mem_append]; exact hf)).1
        rw [Graph.edgeSet_deleteEdges]; exact ⟨hfE, hfe⟩
      have hreach_yx : (G.deleteEdges {e}).Reachable y' x' :=
        (((r.append q).mapLe Graph.restrict_le).transfer Graph.deleteEdges_le
          (by simpa using hsub_del)).reachable (by simpa using he'.2.right_mem)
      rcases he.eq_and_eq_or_eq_and_eq he'.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hnreach hreach_yx.symm, hnreach hreach_yx]
    · have hw_mem : w ∈ V(G) := by
        cases c with
        | nil => exact (hc.ne_nil rfl).elim
        | cons _ h _ => exact h.left_mem
      have hwV : w ∈ V₁ ∪ V₂ := hunion.symm ▸ hw_mem
      have hT_int₁ : T ∩ E(Δ₁) = T₁ := by
        ext f; simp only [T, mem_inter_iff, mem_insert_iff, mem_union]
        refine ⟨?_, fun hf ↦ ⟨Or.inr (Or.inl hf), hT₁.1 hf⟩⟩
        rintro ⟨rfl | hf₁ | hf₂, hfΔ₁⟩
        · exact (he_not_Δ₁ hfΔ₁).elim
        · exact hf₁
        · exact (Set.disjoint_left.mp hE_disj hfΔ₁ (hT₂.1 hf₂)).elim
      have hT_int₂ : T ∩ E(Δ₂) = T₂ := by
        ext f; simp only [T, mem_inter_iff, mem_insert_iff, mem_union]
        refine ⟨?_, fun hf ↦ ⟨Or.inr (Or.inr hf), hT₂.1 hf⟩⟩
        rintro ⟨rfl | hf₁ | hf₂, hfΔ₂⟩
        · exact (he_not_Δ₂ hfΔ₂).elim
        · exact (Set.disjoint_left.mp hE_disj (hT₁.1 hf₁) hfΔ₂).elim
        · exact hf₂
      rcases hwV with hw₁ | hw₂
      · obtain ⟨_, hedg⟩ := walk_stay_in_part_of_notMem_edge he_cross₁ hw₁ c hec
        have hedg₁ : ∀ f ∈ c.edges, f ∈ E(Δ₁.restrict T₁) := fun f hf ↦ by
          have hf' := hedg f hf; rwa [hT_int₁] at hf'
        exact Graph.isForest_def.mp hT₁.2.isTree.isForest (c.transfer hle₁ hedg₁)
          ((Graph.Walk.isCycle_transfer hle₁ c hedg₁).mpr hc)
      · obtain ⟨_, hedg⟩ := walk_stay_in_part_of_notMem_edge he_cross₂ hw₂ c hec
        have hedg₂ : ∀ f ∈ c.edges, f ∈ E(Δ₂.restrict T₂) := fun f hf ↦ by
          have hf' := hedg f hf; rwa [hT_int₂] at hf'
        exact Graph.isForest_def.mp hT₂.2.isTree.isForest (c.transfer hle₂ hedg₂)
          ((Graph.Walk.isCycle_transfer hle₂ c hedg₂).mpr hc)

/-- **Section 1, Exercise 3**: If `G` is a connected multigraph with a bridge `e` joining `u` and
`v` between islands `Δ₁` and `Δ₂`, then `G.spanningTreeCount = Δ₁.spanningTreeCount *
Δ₂.spanningTreeCount`. -/
theorem spanningTreeCount_eq_mul_of_isBridge (hG : G.Connected) {e : β} {u v : α}
    (he : G.IsLink e u v) (hnreach : ¬ (G.deleteEdges {e}).Reachable u v) :
    G.spanningTreeCount =
      (G.induce {x ∈ V(G) | (G.deleteEdges {e}).Reachable u x}).spanningTreeCount *
        (G.induce {x ∈ V(G) | (G.deleteEdges {e}).Reachable v x}).spanningTreeCount := by
  let V₁ := {x ∈ V(G) | (G.deleteEdges {e}).Reachable u x}
  let V₂ := {x ∈ V(G) | (G.deleteEdges {e}).Reachable v x}
  let Δ₁ := G.induce V₁
  let Δ₂ := G.induce V₂
  obtain ⟨hu, hv, hdisj, hunion⟩ := induce_reachable_partition_of_bridge hG he hnreach
  have he_cross₁ : ∀ {f x y}, G.IsLink f x y → f ≠ e → (x ∈ V₁ ↔ y ∈ V₁) := by
    intro f x y hfxy hfe
    have hr : (G.deleteEdges {e}).Reachable x y :=
      Graph.IsLink.reachable (e := f) (Eq.mpr (G.deleteEdges_isLink {e} f x y) ⟨hfxy, hfe⟩)
    exact ⟨fun hx ↦ ⟨hfxy.right_mem, hx.2.trans hr⟩, fun hy ↦ ⟨hfxy.left_mem, hy.2.trans hr.symm⟩⟩
  have he_cross₂ : ∀ {f x y}, G.IsLink f x y → f ≠ e → (x ∈ V₂ ↔ y ∈ V₂) := by
    intro f x y hfxy hfe
    have hr : (G.deleteEdges {e}).Reachable x y :=
      Graph.IsLink.reachable (e := f) (Eq.mpr (G.deleteEdges_isLink {e} f x y) ⟨hfxy, hfe⟩)
    exact ⟨fun hx ↦ ⟨hfxy.right_mem, hx.2.trans hr⟩, fun hy ↦ ⟨hfxy.left_mem, hy.2.trans hr.symm⟩⟩
  have hE_disj : Disjoint E(Δ₁) E(Δ₂) := Set.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    obtain ⟨x₁, _, h₁, hx₁, _⟩ := hf₁
    obtain ⟨x₂, y₂, h₂, hx₂, hy₂⟩ := hf₂
    rcases h₁.left_eq_or_eq h₂ with rfl | rfl
    exacts [Set.disjoint_left.mp hdisj hx₁ hx₂, Set.disjoint_left.mp hdisj hx₁ hy₂]
  have he_not_Δ₁ : e ∉ E(Δ₁) := fun ⟨x, y, hexy, hx, hy⟩ ↦ by
    rcases he.eq_and_eq_or_eq_and_eq hexy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.disjoint_left.mp hdisj hy hv, Set.disjoint_left.mp hdisj hx hv]
  have he_not_Δ₂ : e ∉ E(Δ₂) := fun ⟨x, y, hexy, hx, hy⟩ ↦ by
    rcases he.eq_and_eq_or_eq_and_eq hexy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Set.disjoint_left.mp hdisj hu hx, Set.disjoint_left.mp hdisj hu hy]
  have hT_mem_e : ∀ {T : Set β}, T ∈ G.spanningTreeSets → e ∈ T := fun {T} hT ↦ by
    by_contra heT
    have hsub : G.restrict T ≤ G.deleteEdges {e} := by
      rw [← G.restrict_edgeSet_sdiff_eq_deleteEdges]
      exact G.restrict_mono_right fun f hfT ↦ ⟨hT.1 hfT, fun hfe ↦ heT (hfe ▸ hfT)⟩
    have hr : (G.restrict T).Reachable u v :=
      hT.2.isTree.connected.reachable (by simpa using he.left_mem) (by simpa using he.right_mem)
    exact hnreach (hr.mono hsub)
  let eqv : G.spanningTreeSets ≃ Δ₁.spanningTreeSets ×ˢ Δ₂.spanningTreeSets :=
    { toFun := fun T ↦
        ⟨(T.1 ∩ E(Δ₁), T.1 ∩ E(Δ₂)),
          induce_spanningTree_of_bridge (show V₁ ⊆ V(G) from fun _ h ↦ h.1)
            hdisj he hu hv he_cross₁ T.2,
          induce_spanningTree_of_bridge (show V₂ ⊆ V(G) from fun _ h ↦ h.1)
            hdisj.symm he.symm hv hu he_cross₂ T.2⟩
      invFun := fun P ↦
        ⟨insert e (P.1.1 ∪ P.1.2), union_bridge_mem_spanningTreeSets hG he hnreach P.2.1 P.2.2⟩
      left_inv := fun T ↦ Subtype.ext <| by
        ext f; simp only [mem_insert_iff, mem_union, mem_inter_iff]
        refine ⟨?_, fun hfT ↦ ?_⟩
        · rintro (rfl | ⟨hfT, _⟩ | ⟨hfT, _⟩); exacts [hT_mem_e T.2, hfT, hfT]
        · by_cases hfe : f = e
          · exact Or.inl hfe
          · obtain ⟨x, y, hfxy⟩ := G.exists_isLink_of_mem_edgeSet (T.2.1 hfT)
            rcases (hunion.symm ▸ hfxy.left_mem : x ∈ V₁ ∪ V₂) with hx₁ | hx₂
            · exact Or.inr (Or.inl ⟨hfT, x, y, hfxy, hx₁, (he_cross₁ hfxy hfe).mp hx₁⟩)
            · exact Or.inr (Or.inr ⟨hfT, x, y, hfxy, hx₂, (he_cross₂ hfxy hfe).mp hx₂⟩)
      right_inv := fun P ↦ Subtype.ext <| by
        ext1
        · ext f; simp only [mem_inter_iff, mem_insert_iff, mem_union]
          refine ⟨?_, fun hf ↦ ⟨Or.inr (Or.inl hf), P.2.1.1 hf⟩⟩
          rintro ⟨rfl | hf₁ | hf₂, hfΔ₁⟩
          · exact (he_not_Δ₁ hfΔ₁).elim
          · exact hf₁
          · exact (Set.disjoint_left.mp hE_disj hfΔ₁ (P.2.2.1 hf₂)).elim
        · ext f; simp only [mem_inter_iff, mem_insert_iff, mem_union]
          refine ⟨?_, fun hf ↦ ⟨Or.inr (Or.inr hf), P.2.2.1 hf⟩⟩
          rintro ⟨rfl | hf₁ | hf₂, hfΔ₂⟩
          · exact (he_not_Δ₂ hfΔ₂).elim
          · exact (Set.disjoint_left.mp hE_disj (P.2.1.1 hf₁) hfΔ₂).elim
          · exact hf₂ }
  rw [Graph.spanningTreeCount_def, Graph.spanningTreeCount_def, Graph.spanningTreeCount_def,
    Set.ncard_congr' eqv, Set.ncard_prod]

end CycleCriterionAndExercises

/-! ### 4. Section 2 Deletion–Contraction and Diagram Reductions (`trees.tex`, lines 179–237) -/

section DeletionContractionAndDiagrams

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- **Section 2, Formula `(*)` (Deletion–Contraction)**: for any non-loop edge `ρ ∈ E(G)`,
`G.spanningTreeCount = (G.deleteEdges {ρ}).spanningTreeCount +
(G.contractEdges {ρ}).spanningTreeCount`. -/
theorem spanningTreeCount_deletion_contraction [Finite E(G)] {ρ : β} (hρ : ρ ∈ E(G))
    (hnloop : ∀ x, ¬ G.IsLoopAt ρ x) :
    G.spanningTreeCount =
      (G.deleteEdges {ρ}).spanningTreeCount + (G.contractEdges {ρ}).spanningTreeCount :=
  G.spanningTreeCount_eq_delete_add_contract hρ hnloop

/-- Deleting a loop `ρ` leaves the number of spanning trees unchanged. -/
theorem spanningTreeCount_delete_loop {x : α} {ρ : β} (hloop : G.IsLoopAt ρ x) :
    G.spanningTreeCount = (G.deleteEdges {ρ}).spanningTreeCount := by
  rw [Graph.spanningTreeCount_def, Graph.spanningTreeCount_def,
    G.spanningTreeSets_deleteEdges_of_isLoopAt hloop]

private lemma contractProj_singleton_eq_iff {ρ : β} {w u : α} (hρ : G.IsLink ρ w u)
    {x : α} (hx : x ∈ V(G)) (y : α) :
    G.contractProj {ρ} x = G.contractProj {ρ} y ↔
      x = y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ e he p ih =>
      have hab : (a = w ∧ b = u) ∨ (a = u ∧ b = w) := by
        rw [Graph.restrict_isLink] at he
        obtain ⟨heρ, hlink⟩ := he
        rw [mem_singleton_iff] at heρ
        subst heρ
        exact hlink.eq_and_eq_or_eq_and_eq hρ
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih with rfl | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl h₁.symm
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inl h₁.symm
  · rintro (hxy | ⟨hxw, hyu⟩ | ⟨hxu, hyw⟩)
    · subst hxy; exact Graph.Reachable.refl hx
    · subst hxw; subst hyu
      refine Graph.IsLink.reachable (e := ρ) ?_
      rw [Graph.restrict_isLink]
      exact ⟨mem_singleton ρ, hρ⟩
    · subst hxu; subst hyw
      refine Graph.IsLink.reachable (e := ρ) ?_
      rw [Graph.restrict_isLink]
      exact ⟨mem_singleton ρ, hρ.symm⟩

private noncomputable def contractLeafLift (G : Graph α β) (ρe : β)
    (z : V(G.contractEdges {ρe})) : α :=
  Classical.choose (by simpa using z.2 : ∃ a ∈ V(G), G.contractProj {ρe} a = z.1)

private lemma contractLeafLift_spec (G : Graph α β) (ρe : β) (z : V(G.contractEdges {ρe})) :
    contractLeafLift G ρe z ∈ V(G) ∧ G.contractProj {ρe} (contractLeafLift G ρe z) = z.1 :=
  Classical.choose_spec (by simpa using z.2 : ∃ a ∈ V(G), G.contractProj {ρe} a = z.1)

private noncomputable def contractLeafIso {w u : α} {ρe : β} (hρ : G.IsLink ρe w u) (hwu : w ≠ u)
    (huniq : ∀ f, G.Inc f w → f = ρe) :
    (G.deleteVerts {w}).Iso (G.contractEdges {ρe}) := by
  classical
  have hE : E(G.deleteVerts {w}) = E(G) \ {ρe} := by
    ext f; simp only [Graph.edgeSet_deleteVerts, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨x, y, hfxy, hxw, hyw⟩ ↦ ⟨hfxy.edge_mem, fun hfe ↦ ?_⟩, fun ⟨hfE, hfe⟩ ↦ ?_⟩
    · subst hfe; rcases hρ.eq_and_eq_or_eq_and_eq hfxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hxw rfl, hyw rfl]
    · obtain ⟨x, y, hfxy⟩ := G.exists_isLink_of_mem_edgeSet hfE
      exact ⟨x, y, hfxy, fun hxw ↦ hfe (huniq f (hxw ▸ hfxy.inc_left)),
        fun hyw ↦ hfe (huniq f (hyw ▸ hfxy.inc_right))⟩
  have hproj : ∀ {x y : α}, y ∈ V(G) → x ≠ w → y ≠ w →
      G.contractProj {ρe} x = G.contractProj {ρe} y → x = y := by
    intro x y hyV hxw hyw hp
    rcases (contractProj_singleton_eq_iff hρ hyV x).mp hp.symm with rfl | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · rfl
    · exact (hyw rfl).elim
    · exact (hxw rfl).elim
  refine
    { vertexEquiv :=
        { toFun := fun x ↦
            ⟨G.contractProj {ρe} x.1,
              Graph.contractProj_mem_vertexSet (by simpa using x.2 : x.1 ∈ V(G) ∧ x.1 ≠ w).1⟩
          invFun := fun z ↦
            if haw : contractLeafLift G ρe z = w then
              ⟨u, by simp [hρ.right_mem, hwu.symm]⟩
            else
              ⟨contractLeafLift G ρe z, by simp [(contractLeafLift_spec G ρe z).1, haw]⟩
          left_inv := fun x ↦ Subtype.ext <| by
            have hxV : x.1 ∈ V(G) := (by simpa using x.2 : x.1 ∈ V(G) ∧ x.1 ≠ w).1
            have hxw : x.1 ≠ w := (by simpa using x.2 : x.1 ∈ V(G) ∧ x.1 ≠ w).2
            dsimp only
            let z : V(G.contractEdges {ρe}) :=
              ⟨G.contractProj {ρe} x.1, Graph.contractProj_mem_vertexSet hxV⟩
            split_ifs with haw
            · have ha := (contractLeafLift_spec G ρe z).2
              rw [haw] at ha
              rcases (contractProj_singleton_eq_iff hρ hρ.left_mem x.1).mp ha with
                h1 | ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact (hxw h1.symm).elim
              · rfl
              · exact (hwu h1).elim
            · exact hproj hxV haw hxw (contractLeafLift_spec G ρe z).2
          right_inv := fun z ↦ Subtype.ext <| by
            dsimp only
            split_ifs with haw
            · have ha := (contractLeafLift_spec G ρe z).2
              rw [haw] at ha
              have huw : G.contractProj {ρe} u = G.contractProj {ρe} w :=
                (contractProj_singleton_eq_iff hρ hρ.right_mem w).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              exact huw.trans ha
            · exact (contractLeafLift_spec G ρe z).2 }
      edgeEquiv :=
        { toFun := fun f ↦ ⟨f.1, by rw [Graph.edgeSet_contractEdges, ← hE]; exact f.2⟩
          invFun := fun f ↦ ⟨f.1, by rw [hE, ← Graph.edgeSet_contractEdges]; exact f.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_isLink_iff := fun f x y ↦ by
        have hfE : f.1 ∈ E(G) \ {ρe} := hE ▸ f.2
        have hxV : x.1 ∈ V(G) := (by simpa using x.2 : x.1 ∈ V(G) ∧ x.1 ≠ w).1
        have hyV : y.1 ∈ V(G) := (by simpa using y.2 : y.1 ∈ V(G) ∧ y.1 ≠ w).1
        have hxw : x.1 ≠ w := (by simpa using x.2 : x.1 ∈ V(G) ∧ x.1 ≠ w).2
        have hyw : y.1 ≠ w := (by simpa using y.2 : y.1 ∈ V(G) ∧ y.1 ≠ w).2
        simp only [Graph.contractEdges_isLink, Graph.deleteVerts_isLink, mem_singleton_iff,
          hxw, hyw, not_false_eq_true, and_true]
        refine ⟨?_, fun hxy ↦ ⟨x.1, y.1, hxy, hfE.2, rfl, rfl⟩⟩
        rintro ⟨a, b, hab, hfe, ha, hb⟩
        change G.IsLink f.1 a b at hab
        change G.contractProj {ρe} a = G.contractProj {ρe} x.1 at ha
        change G.contractProj {ρe} b = G.contractProj {ρe} y.1 at hb
        have haw : a ≠ w := fun h ↦ hfe (huniq f.1 (h ▸ hab.inc_left))
        have hbw : b ≠ w := fun h ↦ hfe (huniq f.1 (h ▸ hab.inc_right))
        rw [hproj hxV haw hxw ha, hproj hyV hbw hyw hb] at hab; exact hab }

/-- Deleting a degree-`1` leaf vertex `w` from a finite multigraph with at least two vertices
leaves the number of spanning trees unchanged. -/
theorem spanningTreeCount_delete_leaf [Finite V(G)] [Finite E(G)] {w : α} (hw : w ∈ V(G))
    (hdeg : G.degree w = 1) (hcard : 2 ≤ V(G).ncard) :
    G.spanningTreeCount = (G.deleteVerts {w}).spanningTreeCount := by
  classical
  have hwLeaf : G.IsLeaf w := (G.isLeaf_iff_degree_eq_one (G.finite_incidenceSet w)).mpr hdeg
  obtain ⟨⟨ρ, hρw, huniq⟩, hno_loop_w⟩ :=
    Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hwLeaf
  obtain ⟨u, hρwu⟩ := hρw
  have hwu : w ≠ u := fun h ↦ hno_loop_w ρ (h ▸ hρwu)
  have hnloop : ∀ x, ¬ G.IsLoopAt ρ x := fun x hx ↦
    hwu (by rcases hρwu.eq_and_eq_or_eq_and_eq hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  rw [spanningTreeCount_deletion_contraction hρwu.edge_mem hnloop]
  have hdel_zero : (G.deleteEdges {ρ}).spanningTreeCount = 0 := by
    refine spanningTreeCount_eq_zero_of_not_connected fun hconn ↦ ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < V(G).ncard)
    have hex : ∃ z ∈ V(G), z ≠ w :=
      if haw : a = w then ⟨b, hb, fun hbw ↦ hab (haw.trans hbw.symm)⟩ else ⟨a, ha, haw⟩
    obtain ⟨z, hz, hzw⟩ := hex
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hconn.reachable (by simpa using hw) (by simpa using hz))
    cases p with
    | nil => exact hzw rfl
    | @cons _ y _ f hf _ =>
      rw [Graph.deleteEdges_isLink, mem_singleton_iff] at hf
      exact hf.2 (huniq f hf.1.inc_left)
  rw [hdel_zero, zero_add]
  exact Iso.spanningTreeCount_eq (contractLeafIso hρwu hwu huniq).symm

/-- Link relation for `attachDoublePendant`: `none` and `some none` join `none` to `some v₀`,
while `some (some e)` links `some x` and `some y` whenever `Δ.IsLink e x y`. -/
@[expose] def attachDoublePendantIsLink (Δ : Graph α β) (v₀ : α) :
    Option (Option β) → Option α → Option α → Prop
  | none, x, y => s(x, y) = s(none, some v₀)
  | some none, x, y => s(x, y) = s(none, some v₀)
  | some (some e), some x, some y => Δ.IsLink e x y
  | some (some _), _, _ => False

/-- Attach a new vertex `none` to `some v₀` in `Δ` by two parallel edges `none` and `some none`
(`pics/diagramma.eps`). -/
@[expose] def attachDoublePendant (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ)) :
    Graph (Option α) (Option (Option β)) where
  vertexSet := insert none (some '' V(Δ))
  edgeSet := insert none (insert (some none) ((some ∘ some) '' E(Δ)))
  IsLink := attachDoublePendantIsLink Δ v₀
  isLink_symm e _ := by
    cases e with
    | none => exact { symm _ _ h := Sym2.eq_swap.trans h }
    | some e' =>
      cases e' with
      | none => exact { symm _ _ h := Sym2.eq_swap.trans h }
      | some e =>
        refine { symm x y h := ?_ }
        cases x with
        | none => exact False.elim h
        | some a =>
          cases y with
          | none => exact False.elim h
          | some b => exact Graph.IsLink.symm h
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    cases e with
    | none => rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    | some e' =>
      cases e' with
      | none => rcases Sym2.eq_iff.mp (h.trans h'.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      | some e =>
        cases x with
        | none => exact False.elim h
        | some a =>
          cases y with
          | none => exact False.elim h
          | some b =>
            cases v with
            | none => exact False.elim h'
            | some c =>
              cases w with
              | none => exact False.elim h'
              | some d =>
                rcases h.left_eq_or_eq h' with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    cases e with
    | none => exact ⟨fun _ ↦ ⟨none, some v₀, rfl⟩, fun _ ↦ mem_insert _ _⟩
    | some e' =>
      cases e' with
      | none =>
        exact ⟨fun _ ↦ ⟨none, some v₀, rfl⟩, fun _ ↦ mem_insert_of_mem _ (mem_insert _ _)⟩
      | some e =>
        simp only [mem_insert_iff, reduceCtorEq, Option.some.injEq, mem_image,
          Function.comp_apply, false_or, attachDoublePendantIsLink]
        refine ⟨fun ⟨f, hfE, hfe⟩ ↦ ?_, ?_⟩
        · subst hfe
          obtain ⟨x, y, hxy⟩ := Δ.exists_isLink_of_mem_edgeSet hfE
          exact ⟨some x, some y, hxy⟩
        · rintro ⟨x, y, hxy⟩
          cases x with
          | none => exact False.elim hxy
          | some a =>
            cases y with
            | none => exact False.elim hxy
            | some b => exact ⟨e, hxy.edge_mem, rfl⟩
  left_mem_of_isLink e x y h := by
    cases e with
    | none =>
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_image_of_mem _ hv₀)
    | some e' =>
      cases e' with
      | none =>
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ (mem_image_of_mem _ hv₀)
      | some e =>
        cases x with
        | none => exact False.elim h
        | some a =>
          cases y with
          | none => exact False.elim h
          | some b => exact mem_insert_of_mem _ (mem_image_of_mem _ h.left_mem)

@[simp] private lemma vertexSet_attachDoublePendant (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ)) :
    V(attachDoublePendant Δ v₀ hv₀) = insert none (some '' V(Δ)) := rfl

@[simp] private lemma isLink_attachDoublePendant_none (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ))
    (x y : Option α) :
    (attachDoublePendant Δ v₀ hv₀).IsLink none x y ↔ s(x, y) = s(none, some v₀) := Iff.rfl

@[simp] private lemma isLink_attachDoublePendant_some_none (Δ : Graph α β) (v₀ : α)
    (hv₀ : v₀ ∈ V(Δ)) (x y : Option α) :
    (attachDoublePendant Δ v₀ hv₀).IsLink (some none) x y ↔ s(x, y) = s(none, some v₀) := Iff.rfl

@[simp] private lemma isLink_attachDoublePendant_some_some (Δ : Graph α β) (v₀ : α)
    (hv₀ : v₀ ∈ V(Δ)) (e : β) (x y : α) :
    (attachDoublePendant Δ v₀ hv₀).IsLink (some (some e)) (some x) (some y) ↔ Δ.IsLink e x y :=
  Iff.rfl

@[simp] private lemma not_isLink_attachDoublePendant_some_some_none_left (Δ : Graph α β) (v₀ : α)
    (hv₀ : v₀ ∈ V(Δ)) (e : β) (y : Option α) :
    ¬ (attachDoublePendant Δ v₀ hv₀).IsLink (some (some e)) none y := by
  cases y <;> exact id

@[simp] private lemma not_isLink_attachDoublePendant_some_some_none_right (Δ : Graph α β) (v₀ : α)
    (hv₀ : v₀ ∈ V(Δ)) (e : β) (x : Option α) :
    ¬ (attachDoublePendant Δ v₀ hv₀).IsLink (some (some e)) x none := by
  cases x <;> exact id

private def liftDoublePendantWalk (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ)) (b : Bool)
    (S : Set β) : {x y : α} → (Δ.restrict S).Walk x y →
      ((attachDoublePendant Δ v₀ hv₀).restrict
        (insert (cond b (some none) none) ((some ∘ some) '' S))).Walk (some x) (some y)
  | _, _, .nil => .nil
  | _, _, .cons e he p =>
    .cons (some (some e))
      (Eq.mpr (Graph.restrict_isLink _ _ _ _ _)
        ⟨Or.inr ⟨e, he.1, rfl⟩, (isLink_attachDoublePendant_some_some Δ v₀ hv₀ e _ _).mpr he.2⟩)
      (liftDoublePendantWalk Δ v₀ hv₀ b S p)

private lemma edges_liftDoublePendantWalk (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ)) (b : Bool)
    (S : Set β) : ∀ {x y : α} (p : (Δ.restrict S).Walk x y),
    (liftDoublePendantWalk Δ v₀ hv₀ b S p).edges = p.edges.map (some ∘ some)
  | _, _, .nil => by simp only [liftDoublePendantWalk, Graph.Walk.edges_nil, List.map_nil]
  | _, _, .cons _ _ p => by
    dsimp only [liftDoublePendantWalk]
    rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons, List.map_cons,
      edges_liftDoublePendantWalk Δ v₀ hv₀ b S p]
    rfl

private lemma support_liftDoublePendantWalk (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ)) (b : Bool)
    (S : Set β) : ∀ {x y : α} (p : (Δ.restrict S).Walk x y),
    (liftDoublePendantWalk Δ v₀ hv₀ b S p).support = p.support.map Option.some
  | _, _, .nil => by
    simp only [liftDoublePendantWalk, Graph.Walk.support_nil, List.map_singleton]
  | _, _, .cons _ _ p => by
    dsimp only [liftDoublePendantWalk]
    rw [Graph.Walk.support_cons, Graph.Walk.support_cons, List.map_cons,
      support_liftDoublePendantWalk Δ v₀ hv₀ b S p]

private lemma projectDoublePendantWalk {Δ : Graph α β} {v₀ : α} {hv₀ : v₀ ∈ V(Δ)}
    {T : Set (Option (Option β))} (hnot_both : ¬ (none ∈ T ∧ some none ∈ T))
    {x y : Option α} (p : ((attachDoublePendant Δ v₀ hv₀).restrict T).Walk x y)
    (hp : p.IsTrail) {a b : α} (hx : x = some a) (hy : y = some b) :
    ∃ q : (Δ.restrict {f | some (some f) ∈ T}).Walk a b,
      p.edges = q.edges.map (some ∘ some) ∧ p.support = q.support.map Option.some := by
  induction p generalizing a with
  | nil =>
    subst hx
    have hab : a = b := Option.some.inj hy
    subst hab
    exact ⟨.nil, by simp, by simp⟩
  | @cons _ m _ e he p ih =>
    subst hx
    rw [Graph.Walk.isTrail_cons] at hp
    have heT := he.1
    have he_link := he.2
    cases e with
    | none =>
      have hm : m = none := by
        rcases Sym2.eq_iff.mp he_link with ⟨h1, _⟩ | ⟨_, rfl⟩
        · cases h1
        · rfl
      subst hm
      cases p with
      | nil => contradiction
      | @cons _ _ _ f hf _ =>
        have hfT := hf.1
        have hf_link := hf.2
        cases f with
        | none => exact (hp.2 (by simp)).elim
        | some f' =>
          cases f' with
          | none => exact (hnot_both ⟨heT, hfT⟩).elim
          | some g =>
            exact (not_isLink_attachDoublePendant_some_some_none_left Δ v₀ hv₀ g _ hf_link).elim
    | some e' =>
      cases e' with
      | none =>
        have hm : m = none := by
          rcases Sym2.eq_iff.mp he_link with ⟨h1, _⟩ | ⟨_, rfl⟩
          · cases h1
          · rfl
        subst hm
        cases p with
        | nil => contradiction
        | @cons _ _ _ f hf _ =>
          have hfT := hf.1
          have hf_link := hf.2
          cases f with
          | none => exact (hnot_both ⟨hfT, heT⟩).elim
          | some f' =>
            cases f' with
            | none => exact (hp.2 (by simp)).elim
            | some g =>
              exact (not_isLink_attachDoublePendant_some_some_none_left Δ v₀ hv₀ g _ hf_link).elim
      | some f =>
        cases m with
        | none =>
          exact (not_isLink_attachDoublePendant_some_some_none_right Δ v₀ hv₀ f (some a)
            he_link).elim
        | some c =>
          obtain ⟨q, hq_edges, hq_sup⟩ := ih hp.1 rfl hy
          refine ⟨.cons f ?_ q, ?_, ?_⟩
          · exact Eq.mpr (Graph.restrict_isLink _ _ _ _ _) ⟨heT, he_link⟩
          · rw [Graph.Walk.edges_cons, Graph.Walk.edges_cons, hq_edges, List.map_cons,
              Function.comp_apply]
          · rw [Graph.Walk.support_cons, Graph.Walk.support_cons, hq_sup, List.map_cons]

private lemma insert_emb_mem_spanningTreeSets_iff (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ))
    (b : Bool) (S : Set β) :
    insert (cond b (some none) none) ((some ∘ some) '' S) ∈
      (attachDoublePendant Δ v₀ hv₀).spanningTreeSets ↔ S ∈ Δ.spanningTreeSets := by
  let Γ := attachDoublePendant Δ v₀ hv₀
  let e₀ : Option (Option β) := cond b (some none) none
  let T := insert e₀ ((some ∘ some) '' S)
  have he₀_link : Γ.IsLink e₀ none (some v₀) := by cases b <;> rfl
  have hnot_both : ¬ (none ∈ T ∧ some none ∈ T) := by
    rintro ⟨h1, h2⟩
    simp only [T, e₀, mem_insert_iff, mem_image, Function.comp_apply, reduceCtorEq,
      and_false, exists_false, or_false] at h1 h2
    cases b <;> simp at h1 h2
  have hT_sub : T ⊆ E(Γ) ↔ S ⊆ E(Δ) := by
    simp only [T, insert_subset_iff, he₀_link.edge_mem, true_and, image_subset_iff]
    refine ⟨fun h f hfS ↦ ?_, fun h f hfS ↦ mem_insert_of_mem _ (mem_insert_of_mem _
      (mem_image_of_mem _ (h hfS)))⟩
    have hfE := h hfS
    simp only [Γ, attachDoublePendant, mem_preimage, mem_insert_iff, reduceCtorEq,
      Option.some.injEq, mem_image, Function.comp_apply, false_or] at hfE
    obtain ⟨g, hgE, hgf⟩ := hfE
    exact hgf ▸ hgE
  have hpre : {f | some (some f) ∈ T} = S := by
    ext f; simp only [T, mem_ofPred_eq, mem_insert_iff, mem_image, Function.comp_apply]
    refine ⟨?_, fun hf ↦ Or.inr ⟨f, hf, rfl⟩⟩
    rintro (h | ⟨g, hg, hgf⟩)
    · dsimp only [e₀] at h; cases b <;> cases h
    · injection hgf with hgf'
      injection hgf' with hgf''
      exact hgf'' ▸ hg
  refine ⟨fun ⟨hTE, hST⟩ ↦ ⟨hT_sub.mp hTE, (Graph.isSpanningTree_def _ _).mpr
    ⟨Δ.restrict_isSpanningSubgraph S, (Graph.isTree_def _).mpr ⟨?_, ?_⟩⟩⟩,
    fun ⟨hSE, hST⟩ ↦ ⟨hT_sub.mpr hSE, (Graph.isSpanningTree_def _ _).mpr
      ⟨Γ.restrict_isSpanningSubgraph T, (Graph.isTree_def _).mpr ⟨?_, ?_⟩⟩⟩⟩
  · rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨v₀, by simpa using hv₀⟩, fun x y hx hy ↦ ?_⟩
    have hx' : x ∈ V(Δ) := by simpa using hx
    have hy' : y ∈ V(Δ) := by simpa using hy
    obtain ⟨p, hp⟩ := (hST.isTree.connected.reachable
      (by simp [Γ, hx'] : some x ∈ V(Γ.restrict T))
      (by simp [Γ, hy'] : some y ∈ V(Γ.restrict T))).exists_isPath
    obtain ⟨q, -⟩ := projectDoublePendantWalk hnot_both p hp.isTrail rfl rfl
    rw [hpre] at q
    exact q.reachable hx
  · refine Graph.isForest_def.mpr fun x c hc ↦ ?_
    let c' := liftDoublePendantWalk Δ v₀ hv₀ b S c
    obtain ⟨hc_nil, hc_e, hc_s⟩ := (Graph.Walk.isCycle_def c).mp hc
    have hc'_cyc : c'.IsCycle := by
      rw [Graph.Walk.isCycle_def, edges_liftDoublePendantWalk, support_liftDoublePendantWalk,
        ← List.map_tail]
      refine ⟨fun hnil ↦ ?_,
        hc_e.map fun _ _ h ↦ Option.some.inj (Option.some.inj h),
        hc_s.map (Option.some_injective (α := α))⟩
      cases c with
      | nil => exact hc_nil rfl
      | cons _ _ _ =>
        dsimp only [c', liftDoublePendantWalk] at hnil
        cases hnil
    exact Graph.isForest_def.mp hST.isTree.isForest c' hc'_cyc
  · rw [Graph.connected_iff_forall_reachable]
    have hnone_v₀ : (Γ.restrict T).Reachable none (some v₀) :=
      Graph.IsLink.reachable (e := e₀) ⟨mem_insert e₀ _, he₀_link⟩
    have hv₀_all : ∀ x ∈ V(Δ), (Γ.restrict T).Reachable (some v₀) (some x) := fun x hx ↦ by
      obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
        (hST.isTree.connected.reachable (by simpa using hv₀) (by simpa using hx))
      exact (liftDoublePendantWalk Δ v₀ hv₀ b S p).reachable (by simp [hv₀])
    have hfrom_none : ∀ z ∈ V(Γ.restrict T), (Γ.restrict T).Reachable none z := fun z hz ↦ by
      have hz' : z = none ∨ ∃ a ∈ V(Δ), some a = z := by simpa [Γ] using hz
      rcases hz' with rfl | ⟨a, ha, rfl⟩
      · exact Graph.Reachable.refl (by simp [Γ])
      · exact hnone_v₀.trans (hv₀_all a ha)
    refine ⟨⟨none, by simp⟩, fun x y hx hy ↦ ?_⟩
    exact (hfrom_none x hx).symm.trans (hfrom_none y hy)
  · refine Graph.isForest_def.mpr fun w c hc ↦ ?_
    obtain ⟨hc_nil, hc_e, hc_s⟩ := (Graph.Walk.isCycle_def c).mp hc
    have he₀_not_c : e₀ ∉ c.edges := by
      have hbr : (Γ.restrict T).IsBridge e₀ := by
        have hlink : (Γ.restrict T).IsLink e₀ none (some v₀) := ⟨mem_insert e₀ _, he₀_link⟩
        rw [hlink.isBridge_iff_not_reachable_deleteEdges]
        intro hr
        obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
        cases p with
        | @cons _ _ _ f hf _ =>
          obtain ⟨⟨hfT, hf_link⟩, hfe₀⟩ := hf
          rcases hfT with rfl | ⟨g, _, rfl⟩
          · exact hfe₀ rfl
          · exact not_isLink_attachDoublePendant_some_some_none_left Δ v₀ hv₀ g _ hf_link
      exact hbr.notMem_edges_of_isCycle hc
    have hw_some : ∃ a, w = some a := by
      cases w with
      | none =>
        cases c with
        | nil => exact (hc_nil rfl).elim
        | @cons _ _ _ f hf _ =>
          rcases hf with ⟨hfT, hf_link⟩
          rcases hfT with rfl | ⟨g, _, rfl⟩
          · exact (he₀_not_c (by simp [e₀])).elim
          · exact (not_isLink_attachDoublePendant_some_some_none_left Δ v₀ hv₀ g _ hf_link).elim
      | some a => exact ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := hw_some
    obtain ⟨q, hq_edges, hq_sup⟩ := projectDoublePendantWalk hnot_both c hc.isTrail rfl rfl
    have hq_cyc : q.IsCycle := by
      rw [Graph.Walk.isCycle_def]
      rw [hq_edges] at hc_e
      rw [hq_sup, ← List.map_tail] at hc_s
      refine ⟨fun hnil ↦ ?_,
        List.Nodup.of_map (some ∘ some) hc_e, List.Nodup.of_map Option.some hc_s⟩
      cases q with
      | nil =>
        cases c with
        | nil => exact hc_nil rfl
        | cons _ _ _ =>
          rw [Graph.Walk.edges_cons, Graph.Walk.edges_nil, List.map_nil] at hq_edges
          cases hq_edges
      | cons _ _ _ => cases hnil
    exact Graph.isForest_def.mp (hpre.symm ▸ hST.isTree.isForest) q hq_cyc

/-- **Section 2 Double-Pendant Diagram Reduction (`pics/diagramma.eps`)**: attaching a new vertex
via two parallel edges to `v₀ ∈ V(Δ)` doubles the spanning-tree count. -/
theorem spanningTreeCount_attachDoublePendant (Δ : Graph α β) (v₀ : α) (hv₀ : v₀ ∈ V(Δ)) :
    (attachDoublePendant Δ v₀ hv₀).spanningTreeCount = 2 * Δ.spanningTreeCount := by
  classical
  let Γ := attachDoublePendant Δ v₀ hv₀
  let emb : β → Option (Option β) := some ∘ some
  have hemb_inj : Function.Injective emb := fun a b h ↦ Option.some.inj (Option.some.inj h)
  have hT_part : ∀ {T : Set (Option (Option β))}, T ∈ Γ.spanningTreeSets →
      ∃ b : Bool, T = insert (cond b (some none) none) (emb '' {f | emb f ∈ T}) := by
    intro T hT
    obtain ⟨p, -⟩ := (hT.2.isTree.connected.reachable
      (by simp [Γ] : (none : Option α) ∈ V(Γ.restrict T))
      (by simp [Γ, hv₀] : (some v₀ : Option α) ∈ V(Γ.restrict T))).exists_isPath
    have hor : none ∈ T ∨ some none ∈ T := by
      cases p with
      | @cons _ _ _ f hf _ =>
        rcases hf with ⟨hfT, hf_link⟩
        cases f with
        | none => exact Or.inl hfT
        | some f' =>
          cases f' with
          | none => exact Or.inr hfT
          | some g =>
            exact (not_isLink_attachDoublePendant_some_some_none_left Δ v₀ hv₀ g _ hf_link).elim
    have hnot_both : ¬ (none ∈ T ∧ some none ∈ T) := by
      rintro ⟨h1, h2⟩
      have hl1 : (Γ.restrict T).IsLink none none (some v₀) := ⟨h1, rfl⟩
      have hl2 : (Γ.restrict T).IsLink (some none) none (some v₀) := ⟨h2, rfl⟩
      have heq := hT.2.isTree.isForest.eq_of_isLink hl1 hl2
      cases heq
    have hsub : T ⊆ insert none (insert (some none) (Set.range emb)) := by
      intro f hfT
      have hfE := hT.1 hfT
      simp only [Γ, attachDoublePendant, mem_insert_iff, mem_image, Function.comp_apply,
        mem_range, emb] at hfE ⊢
      rcases hfE with rfl | rfl | ⟨g, _, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨g, rfl⟩)]
    rcases hor with h1 | h2
    · refine ⟨false, Set.ext fun f ↦ ?_⟩
      simp only [Bool.cond_false, mem_insert_iff, mem_image, mem_ofPred_eq, emb]
      refine ⟨fun hfT ↦ ?_, ?_⟩
      · rcases hsub hfT with rfl | rfl | ⟨g, rfl⟩
        exacts [Or.inl rfl, (hnot_both ⟨h1, hfT⟩).elim, Or.inr ⟨g, hfT, rfl⟩]
      · rintro (rfl | ⟨g, hgT, rfl⟩)
        exacts [h1, hgT]
    · refine ⟨true, Set.ext fun f ↦ ?_⟩
      simp only [Bool.cond_true, mem_insert_iff, mem_image, mem_ofPred_eq, emb]
      refine ⟨fun hfT ↦ ?_, ?_⟩
      · rcases hsub hfT with rfl | rfl | ⟨g, rfl⟩
        exacts [(hnot_both ⟨hfT, h2⟩).elim, Or.inl rfl, Or.inr ⟨g, hfT, rfl⟩]
      · rintro (rfl | ⟨g, hgT, rfl⟩)
        exacts [h2, hgT]
  let eqv : (({false, true} : Set Bool) ×ˢ Δ.spanningTreeSets) ≃ Γ.spanningTreeSets :=
    { toFun := fun P ↦
        ⟨insert (cond P.1.1 (some none) none) (emb '' P.1.2),
          (insert_emb_mem_spanningTreeSets_iff Δ v₀ hv₀ P.1.1 P.1.2).mpr P.2.2⟩
      invFun := fun T ↦
        let b := Classical.choose (hT_part T.2)
        have hb := Classical.choose_spec (hT_part T.2)
        ⟨(b, {f | emb f ∈ T.1}), by simp,
          (insert_emb_mem_spanningTreeSets_iff Δ v₀ hv₀ b {f | emb f ∈ T.1}).mp (hb ▸ T.2)⟩
      left_inv := fun P ↦ Subtype.ext <| by
        dsimp only
        generalize_proofs hex
        have hb := Classical.choose_spec hex
        have heq_cond : cond (Classical.choose hex) (some (none : Option β)) none =
            cond P.1.1 (some none) none := by
          have hmem : cond (Classical.choose hex) (some (none : Option β)) none ∈
              insert (cond P.1.1 (some none) none) (emb '' P.1.2) :=
            Eq.ndrec
              (motive := fun S ↦ cond (Classical.choose hex) (some (none : Option β)) none ∈ S)
              (mem_insert _ _) hb.symm
          rcases hmem with h | ⟨g, _, hg⟩
          · exact h
          · cases h1 : Classical.choose hex <;> rw [h1] at hg <;> simp [emb] at hg
        have hb_eq : Classical.choose hex = P.1.1 := by
          cases h1 : Classical.choose hex <;> cases h2 : P.1.1 <;>
            rw [h1, h2] at heq_cond <;> simp at heq_cond ⊢
        refine Prod.ext hb_eq (Set.ext fun f ↦ ?_)
        simp only [mem_ofPred_eq, mem_insert_iff, mem_image]
        refine ⟨?_, fun hf ↦ Or.inr ⟨f, hf, rfl⟩⟩
        rintro (h | ⟨g, hg, hgf⟩)
        · cases h1 : P.1.1 <;> rw [h1] at h <;> simp [emb] at h
        · exact hemb_inj hgf ▸ hg
      right_inv := fun T ↦ Subtype.ext <| by
        dsimp only; generalize_proofs hex; exact (Classical.choose_spec hex).symm }
  rw [Graph.spanningTreeCount_def, Graph.spanningTreeCount_def,
    ← Set.ncard_congr' eqv, Set.ncard_prod, Set.ncard_pair Bool.false_ne_true]

end DeletionContractionAndDiagrams

end Papers.arxiv_1803_03749
