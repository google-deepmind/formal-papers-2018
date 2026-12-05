module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_1804_04574.TreeConsistency

/-!
# Foundations for Graph Reconstruction from Path Correlation Data

This module provides the foundational definitions and structural API for directed weighted network
graphs, Path Correlation Data (PCD), junctions, junction path decompositions, separability,
symmetric routing, compliance, and network graph isomorphism.

## Main declarations

- **Network graphs and PCD measurements**:
  `NetworkGraph`, `NetworkGraph.IsAllPairsTreeConsistent`, `NetworkGraph.ofAllPairsTreeConsistent`,
  `NetworkGraph.routeVertices`, `NetworkGraph.routeLength`, `NetworkGraph.pcdSource`,
  `NetworkGraph.pcdReceiver`, `NetworkGraph.sourceJunction`, `NetworkGraph.receiverJunction`,
  `NetworkGraph.eq_path_sourceJunction`, `NetworkGraph.eq_path_receiverJunction`.
- **Compliance and symmetric routing**:
  `NetworkGraph.IsUsedEdge`, `NetworkGraph.NoUnusedEdges`, `NetworkGraph.HasNoIsolatedInternal`,
  `NetworkGraph.NoUnusedEdges.one_le_inDegree_of_internal`,
  `NetworkGraph.NoUnusedEdges.one_le_outDegree_of_internal`, `NetworkGraph.IsTrivialInternal`,
  `NetworkGraph.sourcesOf`, `NetworkGraph.receiversOf`, `NetworkGraph.IsSeparable`,
  `NetworkGraph.IsCompliant`, `NetworkGraph.HasSymmetricRouting`,
  `NetworkGraph.HasSymmetricWeights`, `NetworkGraph.IsSymmTrivialInternal`,
  `NetworkGraph.IsSymmSeparable`, `NetworkGraph.IsSymmCompliant`.
- **Measurements equivalence and graph isomorphism**:
  `NetworkGraph.SamePCD`, `NetworkIso`, `NetworkIso.samePCD`.

## Source correspondence

All references are to `section2.tex` (`arXiv:1804.04574v2`):
- Section 2.1 (Definition 1, Definition 2, Equations (2)--(5), junctions, PCD):
  `NetworkGraph`, `NetworkGraph.IsAllPairsTreeConsistent`, `NetworkGraph.pcdSource`,
  `NetworkGraph.pcdReceiver`, `NetworkGraph.sourceJunction`, `NetworkGraph.receiverJunction`,
  `NetworkGraph.eq_path_sourceJunction`, `NetworkGraph.eq_path_receiverJunction`.
- Section 2.3 (Definitions 3--8 and Theorem 2.1 conditions):
  `NetworkGraph.IsUsedEdge`, `NetworkGraph.NoUnusedEdges`,
  `NetworkGraph.NoUnusedEdges.one_le_inDegree_of_internal`,
  `NetworkGraph.NoUnusedEdges.one_le_outDegree_of_internal`, `NetworkGraph.IsTrivialInternal`,
  `NetworkGraph.sourcesOf`, `NetworkGraph.receiversOf`, `NetworkGraph.IsSeparable`,
  `NetworkGraph.IsCompliant`, `NetworkGraph.HasSymmetricRouting`,
  `NetworkGraph.IsSymmTrivialInternal`, `NetworkGraph.IsSymmSeparable`,
  `NetworkGraph.IsSymmCompliant`.

## Formalization notes

1. In `section2.tex` (Section 2.1, Definition 1), tree consistency is stated for all quadruples of
   boundary vertices, whereas all reconstruction proofs in Sections 2--4 only use shared-source and
   shared-receiver tree consistency, and vertex splitting preserves the shared-endpoint condition
   without preserving all-pairs tree consistency. Consequently, `NetworkGraph` carries
   `source_tree_consistent` and `receiver_tree_consistent`, while the stronger all-pairs condition
   is captured separately by `NetworkGraph.IsAllPairsTreeConsistent`.
2. Because Definition 1 does not assume connectedness, an isolated internal vertex vacuously
   satisfies `NoUnusedEdges`, `¬ IsTrivialInternal`, and `¬ IsSeparable` yet cannot be recovered
   from PCD; `NetworkGraph.IsCompliant` therefore includes `HasNoIsolatedInternal`, while
   `IsSymmSeparable` explicitly requires non-empty partitions (left implicit in Definition 8).
   See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section NetworkGraphSection

/-- Directed weighted network graph with designated boundary vertices and fixed simple routing
paths satisfying shared-source and shared-receiver tree consistency. -/
structure NetworkGraph (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying directed graph of communication links. -/
  graph : Digraph V
  /-- The underlying digraph has no self-loops. -/
  loopless : graph.IsLoopless
  /-- Positive real edge weights along directed arcs. -/
  weight : V → V → ℝ
  /-- Every arc of `graph` has strictly positive weight. -/
  weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight u v
  /-- Finite subset of observable boundary vertices. -/
  boundary : Finset V
  /-- Fixed directed routing path between every ordered pair of distinct boundary vertices. -/
  route : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
    TauCeti.ArrowWalk graph.AdjHom b₁ b₂
  /-- Every routing walk is a simple directed path (visits no vertex twice). -/
  route_isPath : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ boundary) (hb₂ : b₂ ∈ boundary) (hne : b₁ ≠ b₂),
    (route hb₁ hb₂ hne).IsPath
  /-- No routing path passes through any boundary vertex other than its endpoints. -/
  route_no_internal_boundary : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ boundary) (hb₂ : b₂ ∈ boundary)
    (hne : b₁ ≠ b₂) {x : V}, x ∈ (route hb₁ hb₂ hne).vertices → x ∈ boundary → x = b₁ ∨ x = b₂
  /-- Shared-source tree consistency: paths with a common source have connected intersection. -/
  source_tree_consistent : ∀ {b b₁ b₂ : V} (hb : b ∈ boundary) (hb₁ : b₁ ∈ boundary)
    (hb₂ : b₂ ∈ boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂),
    PathsIntersectConnected (route hb hb₁ h₁).vertices (route hb hb₂ h₂).vertices
  /-- Shared-receiver tree consistency: paths with a common receiver have connected intersection. -/
  receiver_tree_consistent : ∀ {b b₁ b₂ : V} (hb : b ∈ boundary) (hb₁ : b₁ ∈ boundary)
    (hb₂ : b₂ ∈ boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b),
    PathsIntersectConnected (route hb₁ hb h₁).vertices (route hb₂ hb h₂).vertices

namespace NetworkGraph
section BasicAPI
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- All-pairs tree consistency: every pair of routing paths has connected intersection. -/
def IsAllPairsTreeConsistent (N : NetworkGraph V) : Prop :=
  ∀ {b₁ b₁' b₂ b₂' : V} (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁')
    (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
    PathsIntersectConnected (N.route hb₁ hb₁' hne₁).vertices (N.route hb₂ hb₂' hne₂).vertices
lemma isAllPairsTreeConsistent_def (N : NetworkGraph V) : N.IsAllPairsTreeConsistent =
    ∀ {b₁ b₁' b₂ b₂' : V} (hb₁ : b₁ ∈ N.boundary) (hb₁' : b₁' ∈ N.boundary) (hne₁ : b₁ ≠ b₁')
      (hb₂ : b₂ ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne₂ : b₂ ≠ b₂'),
      PathsIntersectConnected (N.route hb₁ hb₁' hne₁).vertices
        (N.route hb₂ hb₂' hne₂).vertices := rfl
section OfAllPairs
variable (graph : Digraph V) (loopless : graph.IsLoopless) (weight : V → V → ℝ)
  (weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight u v) (boundary : Finset V)
  (route : ∀ {b₁ b₂ : V}, b₁ ∈ boundary → b₂ ∈ boundary → b₁ ≠ b₂ →
    TauCeti.ArrowWalk graph.AdjHom b₁ b₂)
  (route_isPath : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ boundary) (hb₂ : b₂ ∈ boundary) (hne : b₁ ≠ b₂),
    (route hb₁ hb₂ hne).IsPath)
  (route_no_internal_boundary : ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ boundary) (hb₂ : b₂ ∈ boundary)
    (hne : b₁ ≠ b₂) {x : V}, x ∈ (route hb₁ hb₂ hne).vertices → x ∈ boundary → x = b₁ ∨ x = b₂)
  (all_pairs : ∀ {b₁ b₁' b₂ b₂' : V} (hb₁ : b₁ ∈ boundary) (hb₁' : b₁' ∈ boundary)
    (hne₁ : b₁ ≠ b₁') (hb₂ : b₂ ∈ boundary) (hb₂' : b₂' ∈ boundary) (hne₂ : b₂ ≠ b₂'),
    PathsIntersectConnected (route hb₁ hb₁' hne₁).vertices (route hb₂ hb₂' hne₂).vertices)
/-- Construct a `NetworkGraph` from the all-pairs tree consistency assumption. -/
def ofAllPairsTreeConsistent : NetworkGraph V where
  graph := graph; loopless := loopless; weight := weight; weight_pos := weight_pos
  boundary := boundary; route := route; route_isPath := route_isPath
  route_no_internal_boundary := route_no_internal_boundary
  source_tree_consistent hb hb₁ hb₂ h₁ h₂ := all_pairs hb hb₁ h₁ hb hb₂ h₂
  receiver_tree_consistent hb hb₁ hb₂ h₁ h₂ := all_pairs hb₁ hb h₁ hb₂ hb h₂
/-- A network graph built with `ofAllPairsTreeConsistent` satisfies `IsAllPairsTreeConsistent`. -/
theorem ofAllPairsTreeConsistent_isAllPairsTreeConsistent :
    (ofAllPairsTreeConsistent graph loopless weight weight_pos boundary route route_isPath
      route_no_internal_boundary all_pairs).IsAllPairsTreeConsistent := all_pairs
end OfAllPairs
variable (N : NetworkGraph V)

/-- The finite set of internal (non-boundary) vertices `V \ boundary`. -/
def internalVertices : Finset V := Finset.univ \ N.boundary
lemma internalVertices_def : N.internalVertices = Finset.univ \ N.boundary := rfl
@[simp, grind =] theorem mem_internalVertices_iff {x : V} :
    x ∈ N.internalVertices ↔ x ∉ N.boundary := by simp [internalVertices_def]

/-- Congruence of routing vertex lists under endpoint equalities. -/
theorem route_vertices_congr {b₁ b₂ b₁' b₂' : V} (h₁ : b₁ = b₁') (h₂ : b₂ = b₂')
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂)
    (hb₁' : b₁' ∈ N.boundary) (hb₂' : b₂' ∈ N.boundary) (hne' : b₁' ≠ b₂') :
    (N.route hb₁ hb₂ hne).vertices = (N.route hb₁' hb₂' hne').vertices := by subst h₁ h₂; rfl
/-- The vertex list of any routing path has no duplicate vertices. -/
theorem route_vertices_nodup {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : (N.route hb₁ hb₂ hne).vertices.Nodup :=
  (TauCeti.ArrowWalk.isPath_def _).1 (N.route_isPath hb₁ hb₂ hne)
/-- Every consecutive pair along a routing path is a directed edge of `N.graph`. -/
theorem route_arcs_adj {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) {e : V × V} (he : e ∈ pathArcs (N.route hb₁ hb₂ hne).vertices) :
    N.graph.Adj e.1 e.2 :=
  isChain_iff_forall_mem_pathArcs.1 (Digraph.isChain_vertices (N.route hb₁ hb₂ hne)) e he
/-- Every arc traversed by a routing path has strictly positive weight. -/
theorem route_arcs_weight_pos {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) {e : V × V} (he : e ∈ pathArcs (N.route hb₁ hb₂ hne).vertices) :
    0 < N.weight e.1 e.2 := N.weight_pos (N.route_arcs_adj hb₁ hb₂ hne he)
/-- A routing walk from `b₁` to `b₂` begins at `b₁`. -/
theorem route_vertices_head? {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : (N.route hb₁ hb₂ hne).vertices.head? = some b₁ := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.head?_cons]
/-- A routing walk from `b₁` to `b₂` ends at `b₂`. -/
theorem route_vertices_getLast? {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : (N.route hb₁ hb₂ hne).vertices.getLast? = some b₂ :=
  TauCeti.ArrowWalk.vertices_getLast? (N.route hb₁ hb₂ hne)
/-- A routing walk between distinct boundary vertices has at least two vertices. -/
theorem two_le_length_route_vertices {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : 2 ≤ (N.route hb₁ hb₂ hne).vertices.length := by
  have hh := N.route_vertices_head? hb₁ hb₂ hne; have hl := N.route_vertices_getLast? hb₁ hb₂ hne
  rcases h : (N.route hb₁ hb₂ hne).vertices with _ | ⟨_, _ | ⟨_, _⟩⟩
  · simp [h] at hh
  · simp only [h, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    exact (hne (hh.symm.trans hl)).elim
  · simp

/-- Totalized vertex sequence of the route from `b₁` to `b₂` (`[]` if invalid or equal). -/
def routeVertices (b₁ b₂ : V) : List V :=
  if h : b₁ ∈ N.boundary ∧ b₂ ∈ N.boundary ∧ b₁ ≠ b₂ then (N.route h.1 h.2.1 h.2.2).vertices
  else []
lemma routeVertices_def (b₁ b₂ : V) :
    N.routeVertices b₁ b₂ = if h : b₁ ∈ N.boundary ∧ b₂ ∈ N.boundary ∧ b₁ ≠ b₂ then
      (N.route h.1 h.2.1 h.2.2).vertices else [] := rfl
@[simp] theorem routeVertices_eq {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : N.routeVertices b₁ b₂ = (N.route hb₁ hb₂ hne).vertices := by
  simp [routeVertices_def, hb₁, hb₂, hne]
@[simp] theorem routeVertices_self (b : V) : N.routeVertices b b = [] := by simp [routeVertices_def]

/-- Total weighted length of the routing path from `b₁` to `b₂` (`0` if invalid or equal). -/
def routeLength (b₁ b₂ : V) : ℝ := pathLength N.weight (N.routeVertices b₁ b₂)
lemma routeLength_def (b₁ b₂ : V) :
    N.routeLength b₁ b₂ = pathLength N.weight (N.routeVertices b₁ b₂) := rfl
@[simp] theorem routeLength_eq {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) :
    N.routeLength b₁ b₂ = pathLength N.weight (N.route hb₁ hb₂ hne).vertices := by
  simp [routeLength_def, hb₁, hb₂, hne]
@[simp] theorem routeLength_self (b : V) : N.routeLength b b = 0 := by simp [routeLength_def]
/-- Every route between distinct boundary vertices has strictly positive length. -/
theorem routeLength_pos {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : 0 < N.routeLength b₁ b₂ := by
  rw [N.routeLength_eq hb₁ hb₂ hne]
  exact pathLength_pos_of_length_ge_two (N.two_le_length_route_vertices hb₁ hb₂ hne)
    fun e he ↦ N.route_arcs_weight_pos hb₁ hb₂ hne he

/-- Weighted length of the shared prefix of routes from `b` (`PCD(b ≺ b₁, b₂)`). -/
def pcdSource (b b₁ b₂ : V) : ℝ :=
  pathLength N.weight (commonPrefix (N.routeVertices b b₁) (N.routeVertices b b₂))
lemma pcdSource_def (b b₁ b₂ : V) : N.pcdSource b b₁ b₂ =
    pathLength N.weight (commonPrefix (N.routeVertices b b₁) (N.routeVertices b b₂)) := rfl
@[simp] theorem pcdSource_eq {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) : N.pcdSource b b₁ b₂ = pathLength
      N.weight (commonPrefix (N.route hb hb₁ h₁).vertices (N.route hb hb₂ h₂).vertices) := by
  simp [pcdSource_def, hb, hb₁, hb₂, h₁, h₂]
@[simp] theorem pcdSource_self (b b₁ : V) : N.pcdSource b b₁ b₁ = N.routeLength b b₁ := by
  simp [pcdSource_def, routeLength_def]
/-- Source PCD is symmetric in the two receivers. -/
theorem pcdSource_symm (b b₁ b₂ : V) : N.pcdSource b b₁ b₂ = N.pcdSource b b₂ b₁ := by
  simp [pcdSource_def, commonPrefix_comm]

/-- Weighted length of the shared suffix of routes into `b` (`PCD(b₁, b₂ ≻ b)`). -/
def pcdReceiver (b₁ b₂ b : V) : ℝ :=
  pathLength N.weight (commonSuffix (N.routeVertices b₁ b) (N.routeVertices b₂ b))
lemma pcdReceiver_def (b₁ b₂ b : V) : N.pcdReceiver b₁ b₂ b =
    pathLength N.weight (commonSuffix (N.routeVertices b₁ b) (N.routeVertices b₂ b)) := rfl
@[simp] theorem pcdReceiver_eq {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) : N.pcdReceiver b₁ b₂ b = pathLength
      N.weight (commonSuffix (N.route hb₁ hb h₁).vertices (N.route hb₂ hb h₂).vertices) := by
  simp [pcdReceiver_def, hb₁, hb₂, hb, h₁, h₂]
@[simp] theorem pcdReceiver_self (b₁ b : V) : N.pcdReceiver b₁ b₁ b = N.routeLength b₁ b := by
  simp [pcdReceiver_def, routeLength_def]
/-- Receiver PCD is symmetric in the two sources. -/
theorem pcdReceiver_symm (b₁ b₂ b : V) : N.pcdReceiver b₁ b₂ b = N.pcdReceiver b₂ b₁ b := by
  simp [pcdReceiver_def, commonSuffix_comm]

/-- The `(b ≺ b₁, b₂)`-junction where the routes from `b` to `b₁` and `b₂` diverge. -/
def sourceJunction {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) : V :=
  (commonPrefix (N.route hb hb₁ h₁).vertices (N.route hb hb₂ h₂).vertices).getLast
    (commonPrefix_ne_nil_of_head? (N.route_vertices_head? hb hb₁ h₁)
      (N.route_vertices_head? hb hb₂ h₂)).1
lemma sourceJunction_def {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) :
    N.sourceJunction hb hb₁ hb₂ h₁ h₂ =
      (commonPrefix (N.route hb hb₁ h₁).vertices (N.route hb hb₂ h₂).vertices).getLast
        (commonPrefix_ne_nil_of_head? (N.route_vertices_head? hb hb₁ h₁)
          (N.route_vertices_head? hb hb₂ h₂)).1 := rfl
/-- The `(b₁, b₂ ≻ b)`-junction where the routes from `b₁` and `b₂` to `b` merge. -/
def receiverJunction {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) : V :=
  (commonSuffix (N.route hb₁ hb h₁).vertices (N.route hb₂ hb h₂).vertices).head
    (commonSuffix_ne_nil_of_getLast? (N.route_vertices_getLast? hb₁ hb h₁)
      (N.route_vertices_getLast? hb₂ hb h₂)).1
lemma receiverJunction_def {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) :
    N.receiverJunction hb₁ hb₂ hb h₁ h₂ =
      (commonSuffix (N.route hb₁ hb h₁).vertices (N.route hb₂ hb h₂).vertices).head
        (commonSuffix_ne_nil_of_getLast? (N.route_vertices_getLast? hb₁ hb h₁)
          (N.route_vertices_getLast? hb₂ hb h₂)).1 := rfl
/-- The `(b ≺ b₁, b₂)`-junction lies on `P(b, b₁)`. -/
theorem sourceJunction_mem_left {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) :
    N.sourceJunction hb hb₁ hb₂ h₁ h₂ ∈ (N.route hb hb₁ h₁).vertices :=
  (commonPrefix_isPrefix_left _ _).subset (List.getLast_mem _)
/-- The `(b ≺ b₁, b₂)`-junction lies on `P(b, b₂)`. -/
theorem sourceJunction_mem_right {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) :
    N.sourceJunction hb hb₁ hb₂ h₁ h₂ ∈ (N.route hb hb₂ h₂).vertices :=
  (commonPrefix_isPrefix_right _ _).subset (List.getLast_mem _)
/-- The `(b₁, b₂ ≻ b)`-junction lies on `P(b₁, b)`. -/
theorem receiverJunction_mem_left {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) :
    N.receiverJunction hb₁ hb₂ hb h₁ h₂ ∈ (N.route hb₁ hb h₁).vertices :=
  (commonSuffix_isSuffix_left _ _).subset (List.head_mem _)
/-- The `(b₁, b₂ ≻ b)`-junction lies on `P(b₂, b)`. -/
theorem receiverJunction_mem_right {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) :
    N.receiverJunction hb₁ hb₂ hb h₁ h₂ ∈ (N.route hb₂ hb h₂).vertices :=
  (commonSuffix_isSuffix_right _ _).subset (List.head_mem _)
/-- Distance from `b` to `(b ≺ b₁, b₂)`-junction along `P(b, b₁)` equals `N.pcdSource`. -/
theorem prefixLen_sourceJunction_eq_pcdSource {b b₁ b₂ : V} (hb : b ∈ N.boundary)
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) :
    prefixLen N.weight (N.route hb hb₁ h₁).vertices (N.sourceJunction hb hb₁ hb₂ h₁ h₂) =
      N.pcdSource b b₁ b₂ := by
  rw [N.pcdSource_eq hb hb₁ hb₂ h₁ h₂, prefixLen_def, sourceJunction_def,
    prefixTo_getLast_commonPrefix (N.route_vertices_nodup hb hb₁ h₁)
      (N.route_vertices_head? hb hb₁ h₁) (N.route_vertices_head? hb hb₂ h₂)]
/-- Distance from `(b₁, b₂ ≻ b)`-junction to `b` along `P(b₁, b)` equals `N.pcdReceiver`. -/
theorem suffixLen_receiverJunction_eq_pcdReceiver {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) :
    suffixLen N.weight (N.route hb₁ hb h₁).vertices (N.receiverJunction hb₁ hb₂ hb h₁ h₂) =
      N.pcdReceiver b₁ b₂ b := by
  rw [N.pcdReceiver_eq hb₁ hb₂ hb h₁ h₂, suffixLen_def, receiverJunction_def,
    suffixFrom_head_commonSuffix (N.route_vertices_nodup hb₁ hb h₁)
      (N.route_vertices_getLast? hb₁ hb h₁) (N.route_vertices_getLast? hb₂ hb h₂)]
/-- A vertex `x` on `P(b, b₁)` also lies on `P(b, b₂)` iff its prefix distance from `b` is at
most `N.pcdSource b b₁ b₂`. -/
theorem le_pcdSource_iff_mem_route {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) {x : V}
    (hx : x ∈ (N.route hb hb₁ h₁).vertices) :
    prefixLen N.weight (N.route hb hb₁ h₁).vertices x ≤ N.pcdSource b b₁ b₂ ↔
      x ∈ (N.route hb hb₂ h₂).vertices := by
  rw [N.pcdSource_eq hb hb₁ hb₂ h₁ h₂]
  exact le_prefixLen_commonPrefix_iff N.weight (N.route_vertices_nodup hb hb₁ h₁)
    (N.route_vertices_nodup hb hb₂ h₂) (fun _ he ↦ N.route_arcs_weight_pos hb hb₁ h₁ he)
    (N.route_vertices_head? hb hb₁ h₁) (N.route_vertices_head? hb hb₂ h₂)
    (N.source_tree_consistent hb hb₁ hb₂ h₁ h₂) hx
/-- A vertex `x` on `P(b₁, b)` also lies on `P(b₂, b)` iff its suffix distance to `b` is at
most `N.pcdReceiver b₁ b₂ b`. -/
theorem le_pcdReceiver_iff_mem_route {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) {x : V}
    (hx : x ∈ (N.route hb₁ hb h₁).vertices) :
    suffixLen N.weight (N.route hb₁ hb h₁).vertices x ≤ N.pcdReceiver b₁ b₂ b ↔
      x ∈ (N.route hb₂ hb h₂).vertices := by
  have hnd₁ := N.route_vertices_nodup hb₁ hb h₁
  have hw_rev : ∀ e ∈ pathArcs (N.route hb₁ hb h₁).vertices.reverse, 0 < N.weight e.2 e.1 := by
    intro e he; rw [pathArcs_reverse, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he; rw [List.mem_reverse] at he'
    exact N.route_arcs_weight_pos hb₁ hb h₁ he'
  rw [← prefixLen_reverse_flip N.weight hnd₁ hx, N.pcdReceiver_eq hb₁ hb₂ hb h₁ h₂,
    commonSuffix_def, ← pathLength_reverse_flip N.weight]
  simpa using le_prefixLen_commonPrefix_iff (fun u v ↦ N.weight v u)
    (List.nodup_reverse.2 hnd₁) (List.nodup_reverse.2 (N.route_vertices_nodup hb₂ hb h₂)) hw_rev
    (by rw [List.head?_reverse]; exact N.route_vertices_getLast? hb₁ hb h₁)
    (by rw [List.head?_reverse]; exact N.route_vertices_getLast? hb₂ hb h₂)
    (N.receiver_tree_consistent hb hb₁ hb₂ h₁ h₂).reverse_left.reverse_right
    (List.mem_reverse.2 hx)
/-- If routes `P(b, b₁)` and `P(b, b₂)` diverge at `x` (`y₁ ≠ y₂`), then `N.pcdSource b b₁ b₂`
equals `prefixLen N.weight (P(b, b₁)) x`. -/
theorem pcdSource_eq_prefixLen_of_diverge {b b₁ b₂ : V} (hb : b ∈ N.boundary)
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂)
    {x y₁ y₂ : V} {p₁ s₁ p₂ s₂ : List V}
    (hl₁ : (N.route hb hb₁ h₁).vertices = p₁ ++ x :: y₁ :: s₁)
    (hl₂ : (N.route hb hb₂ h₂).vertices = p₂ ++ x :: y₂ :: s₂) (hne : y₁ ≠ y₂) :
    N.pcdSource b b₁ b₂ = prefixLen N.weight (N.route hb hb₁ h₁).vertices x := by
  rw [N.pcdSource_eq hb hb₁ hb₂ h₁ h₂]
  exact prefixLen_diverge_eq_commonPrefix N.weight (N.route_vertices_nodup hb hb₁ h₁)
    (N.route_vertices_nodup hb hb₂ h₂) (N.route_vertices_head? hb hb₁ h₁)
    (N.route_vertices_head? hb hb₂ h₂) (N.source_tree_consistent hb hb₁ hb₂ h₁ h₂) hl₁ hl₂ hne
/-- If routes `P(b₁, b)` and `P(b₂, b)` merge at `x` (`y₁ ≠ y₂`), then `N.pcdReceiver b₁ b₂ b`
equals `suffixLen N.weight (P(b₁, b)) x`. -/
theorem pcdReceiver_eq_suffixLen_of_merge {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b)
    {x y₁ y₂ : V} {p₁ s₁ p₂ s₂ : List V}
    (hl₁ : (N.route hb₁ hb h₁).vertices = p₁ ++ y₁ :: x :: s₁)
    (hl₂ : (N.route hb₂ hb h₂).vertices = p₂ ++ y₂ :: x :: s₂) (hne : y₁ ≠ y₂) :
    N.pcdReceiver b₁ b₂ b = suffixLen N.weight (N.route hb₁ hb h₁).vertices x := by
  have hnd₁ := N.route_vertices_nodup hb₁ hb h₁
  have hx₁ : x ∈ (N.route hb₁ hb h₁).vertices := hl₁ ▸ (by simp : x ∈ p₁ ++ y₁ :: x :: s₁)
  rw [N.pcdReceiver_eq hb₁ hb₂ hb h₁ h₂, commonSuffix_def, ← pathLength_reverse_flip N.weight,
    List.reverse_reverse, ← prefixLen_reverse_flip N.weight hnd₁ hx₁]
  exact prefixLen_diverge_eq_commonPrefix (fun u v ↦ N.weight v u)
    (List.nodup_reverse.2 hnd₁) (List.nodup_reverse.2 (N.route_vertices_nodup hb₂ hb h₂))
    (by rw [List.head?_reverse]; exact N.route_vertices_getLast? hb₁ hb h₁)
    (by rw [List.head?_reverse]; exact N.route_vertices_getLast? hb₂ hb h₂)
    (N.receiver_tree_consistent hb hb₁ hb₂ h₁ h₂).reverse_left.reverse_right
    (p₁ := s₁.reverse) (s₁ := p₁.reverse) (p₂ := s₂.reverse) (s₂ := p₂.reverse)
    (x := x) (y₁ := y₁) (y₂ := y₂)
    (by rw [hl₁]; simp [List.reverse_append, List.reverse_cons, List.append_assoc])
    (by rw [hl₂]; simp [List.reverse_append, List.reverse_cons, List.append_assoc]) hne

/-- Structural decomposition of two routes sharing source `b` at their `(b ≺ b₁, b₂)`-junction
(equations `(1)`--`(2)` of `section2.tex`). -/
theorem eq_path_sourceJunction {b b₁ b₂ : V} (hb : b ∈ N.boundary) (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (h₁ : b ≠ b₁) (h₂ : b ≠ b₂) :
    ∃ p t₁ t₂ : List V,
      (N.route hb hb₁ h₁).vertices = p ++ N.sourceJunction hb hb₁ hb₂ h₁ h₂ :: t₁ ∧
      (N.route hb hb₂ h₂).vertices = p ++ N.sourceJunction hb hb₁ hb₂ h₁ h₂ :: t₂ ∧
      p ++ [N.sourceJunction hb hb₁ hb₂ h₁ h₂] =
        commonPrefix (N.route hb hb₁ h₁).vertices (N.route hb hb₂ h₂).vertices ∧
      List.Disjoint t₁ t₂ := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hdisj⟩ := disjoint_tails_of_commonPrefix
    (N.route_vertices_nodup hb hb₁ h₁) (N.route_vertices_nodup hb hb₂ h₂)
    (N.route_vertices_head? hb hb₁ h₁) (N.route_vertices_head? hb hb₂ h₂)
    (N.source_tree_consistent hb hb₁ hb₂ h₁ h₂)
  have hne : commonPrefix (N.route hb hb₁ h₁).vertices (N.route hb hb₂ h₂).vertices ≠ [] :=
    (commonPrefix_ne_nil_of_head? (N.route_vertices_head? hb hb₁ h₁)
      (N.route_vertices_head? hb hb₂ h₂)).1
  have hsplit := (List.dropLast_append_getLast hne).symm
  refine ⟨(commonPrefix (N.route hb hb₁ h₁).vertices (N.route hb hb₂ h₂).vertices).dropLast,
    t₁, t₂, ?_, ?_, ?_, hdisj⟩
  · conv_lhs => rw [ht₁]
    rw [sourceJunction_def]; conv_rhs => rw [← List.singleton_append, ← List.append_assoc, ← hsplit]
  · conv_lhs => rw [ht₂]
    rw [sourceJunction_def]; conv_rhs => rw [← List.singleton_append, ← List.append_assoc, ← hsplit]
  · rw [sourceJunction_def, ← hsplit]

/-- Structural decomposition of two routes sharing receiver `b` at their `(b₁, b₂ ≻ b)`-junction
(equations `(3)`--`(4)` of `section2.tex`). -/
theorem eq_path_receiverJunction {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hb : b ∈ N.boundary) (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) :
    ∃ i₁ i₂ s : List V,
      (N.route hb₁ hb h₁).vertices = i₁ ++ N.receiverJunction hb₁ hb₂ hb h₁ h₂ :: s ∧
      (N.route hb₂ hb h₂).vertices = i₂ ++ N.receiverJunction hb₁ hb₂ hb h₁ h₂ :: s ∧
      N.receiverJunction hb₁ hb₂ hb h₁ h₂ :: s =
        commonSuffix (N.route hb₁ hb h₁).vertices (N.route hb₂ hb h₂).vertices ∧
      List.Disjoint i₁ i₂ := by
  obtain ⟨i₁, i₂, hi₁, hi₂, hdisj⟩ := disjoint_inits_of_commonSuffix
    (N.route_vertices_nodup hb₁ hb h₁) (N.route_vertices_nodup hb₂ hb h₂)
    (N.route_vertices_getLast? hb₁ hb h₁) (N.route_vertices_getLast? hb₂ hb h₂)
    (N.receiver_tree_consistent hb hb₁ hb₂ h₁ h₂)
  have hne : commonSuffix (N.route hb₁ hb h₁).vertices (N.route hb₂ hb h₂).vertices ≠ [] :=
    (commonSuffix_ne_nil_of_getLast? (N.route_vertices_getLast? hb₁ hb h₁)
      (N.route_vertices_getLast? hb₂ hb h₂)).1
  cases hcs : commonSuffix (N.route hb₁ hb h₁).vertices (N.route hb₂ hb h₂).vertices with
  | nil => exact (hne hcs).elim
  | cons hd s =>
    have hj : N.receiverJunction hb₁ hb₂ hb h₁ h₂ = hd := by simp [receiverJunction_def, hcs]
    refine ⟨i₁, i₂, s, ?_, ?_, ?_, hdisj⟩
    · rw [hi₁, hcs, hj]
    · rw [hi₂, hcs, hj]
    · rw [hj]

end BasicAPI

section ComplianceAndSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An edge `(u, v)` is *used* if it is traversed by at least one routing path. -/
def IsUsedEdge (N : NetworkGraph V) (u v : V) : Prop :=
  ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
    (u, v) ∈ pathArcs (N.route hb₁ hb₂ hne).vertices
lemma isUsedEdge_def (N : NetworkGraph V) (u v : V) :
    N.IsUsedEdge u v = ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
      (hne : b₁ ≠ b₂), (u, v) ∈ pathArcs (N.route hb₁ hb₂ hne).vertices := rfl
/-- No edge of `N.graph` is unused: every arc of `N.graph` belongs to some routing path. -/
def NoUnusedEdges (N : NetworkGraph V) : Prop := ∀ u v : V, N.graph.Adj u v → N.IsUsedEdge u v
lemma noUnusedEdges_def (N : NetworkGraph V) :
    N.NoUnusedEdges = ∀ u v : V, N.graph.Adj u v → N.IsUsedEdge u v := rfl
/-- Every internal vertex of `N` is incident to at least one edge of `N.graph`. -/
def HasNoIsolatedInternal (N : NetworkGraph V) : Prop :=
  ∀ x ∈ N.internalVertices, (∃ u : V, N.graph.Adj u x) ∨ (∃ w : V, N.graph.Adj x w)
lemma hasNoIsolatedInternal_def (N : NetworkGraph V) : N.HasNoIsolatedInternal =
    ∀ x ∈ N.internalVertices, (∃ u : V, N.graph.Adj u x) ∨ (∃ w : V, N.graph.Adj x w) := rfl
/-- Under `NoUnusedEdges` and `HasNoIsolatedInternal`, every internal vertex lies on at least
one routing path. -/
theorem exists_mem_route_of_internal {N : NetworkGraph V} (hno : N.NoUnusedEdges)
    (hiso : N.HasNoIsolatedInternal) {x : V} (hx : x ∈ N.internalVertices) :
    ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
      x ∈ (N.route hb₁ hb₂ hne).vertices := by
  rcases hiso x hx with ⟨u, hadj⟩ | ⟨w, hadj⟩
  · obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := hno u x hadj
    exact ⟨b₁, b₂, hb₁, hb₂, hne, (mem_of_mem_pathArcs he).2⟩
  · obtain ⟨b₁, b₂, hb₁, hb₂, hne, he⟩ := hno x w hadj
    exact ⟨b₁, b₂, hb₁, hb₂, hne, (mem_of_mem_pathArcs he).1⟩
/-- Under `NoUnusedEdges` and `HasNoIsolatedInternal`, every internal vertex has in-degree at
least `1`. -/
theorem NoUnusedEdges.one_le_inDegree_of_internal {N : NetworkGraph V} (hno : N.NoUnusedEdges)
    (hiso : N.HasNoIsolatedInternal) {x : V} (hx : x ∈ N.internalVertices) :
    1 ≤ N.graph.inDegree x := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hne, hxmem⟩ := exists_mem_route_of_internal hno hiso hx
  obtain ⟨p, s, hp⟩ := List.append_of_mem hxmem
  have hx_nb : x ∉ N.boundary := N.mem_internalVertices_iff.1 hx
  have hp_ne : p ≠ [] := by
    rintro rfl; have hh := N.route_vertices_head? hb₁ hb₂ hne
    rw [hp] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh
    exact hx_nb (hh ▸ hb₁)
  have hsplit := (List.dropLast_append_getLast hp_ne).symm
  have harc : (p.getLast hp_ne, x) ∈ pathArcs (N.route hb₁ hb₂ hne).vertices :=
    mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s, by
      rw [hp]; conv_lhs => rw [hsplit, List.append_assoc, List.singleton_append]⟩
  exact Digraph.inDegree_pos_iff.2 ⟨p.getLast hp_ne, N.route_arcs_adj hb₁ hb₂ hne harc⟩
/-- Under `NoUnusedEdges` and `HasNoIsolatedInternal`, every internal vertex has out-degree at
least `1`. -/
theorem NoUnusedEdges.one_le_outDegree_of_internal {N : NetworkGraph V} (hno : N.NoUnusedEdges)
    (hiso : N.HasNoIsolatedInternal) {x : V} (hx : x ∈ N.internalVertices) :
    1 ≤ N.graph.outDegree x := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hne, hxmem⟩ := exists_mem_route_of_internal hno hiso hx
  obtain ⟨p, s, hp⟩ := List.append_of_mem hxmem
  have hx_nb : x ∉ N.boundary := N.mem_internalVertices_iff.1 hx
  cases s with
  | nil =>
    have hl := N.route_vertices_getLast? hb₁ hb₂ hne
    rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x []), List.getLast?_singleton,
      Option.some.injEq] at hl
    exact (hx_nb (hl ▸ hb₂)).elim
  | cons w s' =>
    have harc : (x, w) ∈ pathArcs (N.route hb₁ hb₂ hne).vertices :=
      mem_pathArcs_iff_exists_append.2 ⟨p, s', hp⟩
    exact Digraph.outDegree_pos_iff.2 ⟨w, N.route_arcs_adj hb₁ hb₂ hne harc⟩
/-- An internal vertex `x` is *trivial* if it has in-degree `1` and out-degree `1`. -/
def IsTrivialInternal (N : NetworkGraph V) (x : V) : Prop :=
  x ∈ N.internalVertices ∧ N.graph.inDegree x = 1 ∧ N.graph.outDegree x = 1
lemma isTrivialInternal_def (N : NetworkGraph V) (x : V) : N.IsTrivialInternal x =
    (x ∈ N.internalVertices ∧ N.graph.inDegree x = 1 ∧ N.graph.outDegree x = 1) := rfl
/-- Boundary sources `S_x` whose routing paths pass through `x`. -/
def sourcesOf (N : NetworkGraph V) (x : V) : Finset V :=
  N.boundary.filter fun b ↦ ∃ b' ∈ N.boundary, b ≠ b' ∧ x ∈ N.routeVertices b b'
lemma sourcesOf_def (N : NetworkGraph V) (x : V) : N.sourcesOf x =
    N.boundary.filter fun b ↦ ∃ b' ∈ N.boundary, b ≠ b' ∧ x ∈ N.routeVertices b b' := rfl
@[simp, grind =] theorem mem_sourcesOf_iff {N : NetworkGraph V} {x b : V} :
    b ∈ N.sourcesOf x ↔ ∃ (hb : b ∈ N.boundary) (b' : V) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∈ (N.route hb hb' hne).vertices := by
  simp only [sourcesOf_def, Finset.mem_filter]
  exact ⟨fun ⟨hb, b', hb', hne, hx⟩ ↦ ⟨hb, b', hb', hne, N.routeVertices_eq hb hb' hne ▸ hx⟩,
    fun ⟨hb, b', hb', hne, hx⟩ ↦ ⟨hb, b', hb', hne, by rwa [N.routeVertices_eq hb hb' hne]⟩⟩
/-- Boundary receivers `R_x` whose incoming routing paths pass through `x`. -/
def receiversOf (N : NetworkGraph V) (x : V) : Finset V :=
  N.boundary.filter fun b' ↦ ∃ b ∈ N.boundary, b ≠ b' ∧ x ∈ N.routeVertices b b'
lemma receiversOf_def (N : NetworkGraph V) (x : V) : N.receiversOf x =
    N.boundary.filter fun b' ↦ ∃ b ∈ N.boundary, b ≠ b' ∧ x ∈ N.routeVertices b b' := rfl
@[simp, grind =] theorem mem_receiversOf_iff {N : NetworkGraph V} {x b' : V} :
    b' ∈ N.receiversOf x ↔
      ∃ (b : V) (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
        x ∈ (N.route hb hb' hne).vertices := by
  simp only [receiversOf_def, Finset.mem_filter]
  exact ⟨fun ⟨hb', b, hb, hne, hx⟩ ↦ ⟨b, hb, hb', hne, N.routeVertices_eq hb hb' hne ▸ hx⟩,
    fun ⟨b, hb, hb', hne, hx⟩ ↦ ⟨hb', b, hb, hne, by rwa [N.routeVertices_eq hb hb' hne]⟩⟩
/-- An internal vertex `x` is *separable* if `sourcesOf x` and `receiversOf x` admit nonempty
disjoint partitions `S₁ ∪ S₂` and `R₁ ∪ R₂` with no cross-routing paths through `x`. -/
def IsSeparable (N : NetworkGraph V) (x : V) : Prop :=
  x ∈ N.internalVertices ∧ ∃ S₁ S₂ R₁ R₂ : Finset V,
    S₁.Nonempty ∧ S₂.Nonempty ∧ R₁.Nonempty ∧ R₂.Nonempty ∧ Disjoint S₁ S₂ ∧ Disjoint R₁ R₂ ∧
    S₁ ∪ S₂ = N.sourcesOf x ∧ R₁ ∪ R₂ = N.receiversOf x ∧
    (∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices) ∧
    (∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
      x ∉ (N.route hb hb' hne).vertices)
lemma isSeparable_def (N : NetworkGraph V) (x : V) :
    N.IsSeparable x = (x ∈ N.internalVertices ∧ ∃ S₁ S₂ R₁ R₂ : Finset V,
      S₁.Nonempty ∧ S₂.Nonempty ∧ R₁.Nonempty ∧ R₂.Nonempty ∧ Disjoint S₁ S₂ ∧ Disjoint R₁ R₂ ∧
      S₁ ∪ S₂ = N.sourcesOf x ∧ R₁ ∪ R₂ = N.receiversOf x ∧
      (∀ b ∈ S₁, ∀ b' ∈ R₂, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
        x ∉ (N.route hb hb' hne).vertices) ∧
      (∀ b ∈ S₂, ∀ b' ∈ R₁, ∀ (hb : b ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b ≠ b'),
        x ∉ (N.route hb hb' hne).vertices)) := rfl
/-- Compliance for general network graphs: no unused edges, no isolated internal vertices, no
trivial internal vertices, and no separable internal vertices. -/
def IsCompliant (N : NetworkGraph V) : Prop :=
  N.NoUnusedEdges ∧ N.HasNoIsolatedInternal ∧
    (∀ x ∈ N.internalVertices, ¬ N.IsTrivialInternal x) ∧
    (∀ x ∈ N.internalVertices, ¬ N.IsSeparable x)
lemma isCompliant_def (N : NetworkGraph V) : N.IsCompliant = (N.NoUnusedEdges ∧
    N.HasNoIsolatedInternal ∧ (∀ x ∈ N.internalVertices, ¬ N.IsTrivialInternal x) ∧
    (∀ x ∈ N.internalVertices, ¬ N.IsSeparable x)) := rfl
/-- A network graph has *symmetric routing* if `N.graph` is symmetric and every route `P(b', b)`
is the vertex reversal of `P(b, b')`. -/
def HasSymmetricRouting (N : NetworkGraph V) : Prop :=
  N.graph.IsSymmetric ∧
    ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
      (N.route hb₂ hb₁ hne.symm).vertices = (N.route hb₁ hb₂ hne).vertices.reverse
lemma hasSymmetricRouting_def (N : NetworkGraph V) : N.HasSymmetricRouting =
    (N.graph.IsSymmetric ∧ ∀ {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
      (hne : b₁ ≠ b₂), (N.route hb₂ hb₁ hne.symm).vertices =
      (N.route hb₁ hb₂ hne).vertices.reverse) := rfl
/-- Edge weights are *symmetric* if `N.weight u v = N.weight v u` on every arc of `N.graph`. -/
def HasSymmetricWeights (N : NetworkGraph V) : Prop :=
  ∀ ⦃u v : V⦄, N.graph.Adj u v → N.weight u v = N.weight v u
lemma hasSymmetricWeights_def (N : NetworkGraph V) :
    N.HasSymmetricWeights = ∀ ⦃u v : V⦄, N.graph.Adj u v → N.weight u v = N.weight v u := rfl
/-- Under symmetric routing, the receiver set `R_x` coincides with the source set `S_x`. -/
theorem HasSymmetricRouting.receiversOf_eq_sourcesOf {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) (x : V) : N.receiversOf x = N.sourcesOf x := by
  ext b; simp only [mem_receiversOf_iff, mem_sourcesOf_iff]
  exact ⟨fun ⟨a, ha, hb, hne, hx⟩ ↦ ⟨hb, a, ha, hne.symm, hsym.2 ha hb hne ▸ by simpa using hx⟩,
    fun ⟨hb, a, ha, hne, hx⟩ ↦ ⟨a, ha, hb, hne.symm, hsym.2 hb ha hne ▸ by simpa using hx⟩⟩
/-- An internal vertex `x` in a symmetric-routing network is *symmetric-trivial* if it has at
most `2` adjacent neighbors. -/
def IsSymmTrivialInternal (N : NetworkGraph V) (x : V) : Prop :=
  x ∈ N.internalVertices ∧ (N.graph.outNeighborSet x ∪ N.graph.inNeighborSet x).ncard ≤ 2
lemma isSymmTrivialInternal_def (N : NetworkGraph V) (x : V) : N.IsSymmTrivialInternal x =
    (x ∈ N.internalVertices ∧ (N.graph.outNeighborSet x ∪ N.graph.inNeighborSet x).ncard ≤ 2) :=
  rfl
/-- Under symmetric routing, `IsSymmTrivialInternal x` is equivalent to `outDegree x ≤ 2`. -/
theorem HasSymmetricRouting.isSymmTrivialInternal_iff_outDegree_le_two {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) {x : V} (hx : x ∈ N.internalVertices) :
    N.IsSymmTrivialInternal x ↔ N.graph.outDegree x ≤ 2 := by
  have hin_eq : N.graph.inNeighborSet x = N.graph.outNeighborSet x := by
    ext u; simp only [Digraph.mem_inNeighborSet_iff, Digraph.mem_outNeighborSet_iff]
    exact ⟨fun h ↦ hsym.1 h, fun h ↦ hsym.1 h⟩
  rw [isSymmTrivialInternal_def, hin_eq, Set.union_self, ← Digraph.outDegree_eq_ncard]
  exact and_iff_right hx
/-- If a symmetric-routing network has no symmetric-trivial internal vertices, then it has no
isolated internal vertices. -/
theorem HasSymmetricRouting.hasNoIsolatedInternal_of_not_isSymmTrivialInternal {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) (hnt : ∀ x ∈ N.internalVertices, ¬ N.IsSymmTrivialInternal x) :
    N.HasNoIsolatedInternal := by
  intro x hx
  have hdeg : ¬ N.graph.outDegree x ≤ 2 :=
    mt (hsym.isSymmTrivialInternal_iff_outDegree_le_two hx).2 (hnt x hx)
  have hpos : 0 < N.graph.outDegree x := by omega
  obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.1 hpos; exact Or.inr ⟨w, hw⟩
/-- An internal vertex `x` in a symmetric-routing network is *symmetric-separable* if `sourcesOf x`
partitions into two nonempty disjoint subsets `S₁, S₂` with no path between them visiting `x`. -/
def IsSymmSeparable (N : NetworkGraph V) (x : V) : Prop :=
  x ∈ N.internalVertices ∧ ∃ S₁ S₂ : Finset V,
    S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = N.sourcesOf x ∧
    ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂, ∀ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
      x ∉ (N.route hb₁ hb₂ hne).vertices
lemma isSymmSeparable_def (N : NetworkGraph V) (x : V) : N.IsSymmSeparable x =
    (x ∈ N.internalVertices ∧ ∃ S₁ S₂ : Finset V,
      S₁.Nonempty ∧ S₂.Nonempty ∧ Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = N.sourcesOf x ∧
      ∀ b₁ ∈ S₁, ∀ b₂ ∈ S₂, ∀ (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
        x ∉ (N.route hb₁ hb₂ hne).vertices) := rfl
/-- Under symmetric routing, every symmetric-separable internal vertex is separable. -/
theorem HasSymmetricRouting.isSeparable_of_isSymmSeparable {N : NetworkGraph V}
    (hsym : N.HasSymmetricRouting) {x : V} (hsep : N.IsSymmSeparable x) : N.IsSeparable x := by
  rcases hsep with ⟨hx, S₁, S₂, h1, h2, hdisj, hunion, hcross⟩
  refine ⟨hx, S₁, S₂, S₁, S₂, h1, h2, h1, h2, hdisj, hdisj, hunion,
    hunion.trans (hsym.receiversOf_eq_sourcesOf x).symm, hcross, ?_⟩
  intro b hbS b' hb'S hb hb' hbb' hmem
  apply hcross b' hb'S b hbS hb' hb hbb'.symm; rw [hsym.2 hb hb' hbb', List.mem_reverse]; exact hmem
/-- Compliance for symmetric-routing network graphs. -/
def IsSymmCompliant (N : NetworkGraph V) : Prop :=
  N.HasSymmetricRouting ∧ N.NoUnusedEdges ∧
    (∀ x ∈ N.internalVertices, ¬ N.IsSymmTrivialInternal x) ∧
    (∀ x ∈ N.internalVertices, ¬ N.IsSymmSeparable x)
lemma isSymmCompliant_def (N : NetworkGraph V) : N.IsSymmCompliant =
    (N.HasSymmetricRouting ∧ N.NoUnusedEdges ∧
      (∀ x ∈ N.internalVertices, ¬ N.IsSymmTrivialInternal x) ∧
      (∀ x ∈ N.internalVertices, ¬ N.IsSymmSeparable x)) := rfl
/-- Under symmetric routing and symmetric weights, reverse route lengths coincide. -/
theorem HasSymmetricWeights.routeLength_symm {N : NetworkGraph V} (hr : N.HasSymmetricRouting)
    (hw : N.HasSymmetricWeights) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
    (hne : b₁ ≠ b₂) : N.routeLength b₂ b₁ = N.routeLength b₁ b₂ := by
  rw [N.routeLength_eq hb₂ hb₁ hne.symm, N.routeLength_eq hb₁ hb₂ hne, hr.2 hb₁ hb₂ hne]
  exact pathLength_reverse_eq fun e he ↦ hw (N.route_arcs_adj hb₁ hb₂ hne he)
/-- Under symmetric routing and symmetric weights, receiver PCD reduces to source PCD. -/
theorem HasSymmetricWeights.pcdReceiver_eq_pcdSource {N : NetworkGraph V}
    (hr : N.HasSymmetricRouting) (hw : N.HasSymmetricWeights) {b₁ b₂ b : V}
    (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hb : b ∈ N.boundary)
    (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) : N.pcdReceiver b₁ b₂ b = N.pcdSource b b₁ b₂ := by
  rw [N.pcdReceiver_eq hb₁ hb₂ hb h₁ h₂, N.pcdSource_eq hb hb₁ hb₂ h₁.symm h₂.symm,
    commonSuffix_def, hr.2 hb hb₁ h₁.symm, hr.2 hb hb₂ h₂.symm, List.reverse_reverse,
    List.reverse_reverse]
  exact pathLength_reverse_eq fun e he ↦ hw (N.route_arcs_adj hb hb₁ h₁.symm
    (pathArcs_subset_of_prefix (commonPrefix_isPrefix_left _ _) he))

end ComplianceAndSymmetry

section MorphismsAndSamePCD

variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃]

/-- Two network graphs have the *same Path Correlation Data* relative to a boundary bijection `eB`
if all route lengths, source PCDs, and receiver PCDs agree under `eB`. -/
def SamePCD (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary}) : Prop :=
  (∀ b₁ b₂ : {b // b ∈ N₁.boundary},
    N₁.routeLength b₁.1 b₂.1 = N₂.routeLength (eB b₁).1 (eB b₂).1) ∧
  (∀ b b₁ b₂ : {b // b ∈ N₁.boundary},
    N₁.pcdSource b.1 b₁.1 b₂.1 = N₂.pcdSource (eB b).1 (eB b₁).1 (eB b₂).1) ∧
  (∀ b₁ b₂ b : {b // b ∈ N₁.boundary},
    N₁.pcdReceiver b₁.1 b₂.1 b.1 = N₂.pcdReceiver (eB b₁).1 (eB b₂).1 (eB b).1)
lemma samePCD_def (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂)
    (eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary}) : SamePCD N₁ N₂ eB =
      ((∀ b₁ b₂ : {b // b ∈ N₁.boundary}, N₁.routeLength b₁.1 b₂.1 =
          N₂.routeLength (eB b₁).1 (eB b₂).1) ∧
        (∀ b b₁ b₂ : {b // b ∈ N₁.boundary}, N₁.pcdSource b.1 b₁.1 b₂.1 =
          N₂.pcdSource (eB b).1 (eB b₁).1 (eB b₂).1) ∧
        (∀ b₁ b₂ b : {b // b ∈ N₁.boundary}, N₁.pcdReceiver b₁.1 b₂.1 b.1 =
          N₂.pcdReceiver (eB b₁).1 (eB b₂).1 (eB b).1)) := rfl
/-- Reflexivity of `SamePCD`. -/
theorem SamePCD.refl (N : NetworkGraph V₁) : SamePCD N N (Equiv.refl _) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
/-- Symmetry of `SamePCD`. -/
theorem SamePCD.symm {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    {eB : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary}}
    (h : SamePCD N₁ N₂ eB) : SamePCD N₂ N₁ eB.symm :=
  ⟨fun b₁ b₂ ↦ by simpa using (h.1 (eB.symm b₁) (eB.symm b₂)).symm,
   fun b b₁ b₂ ↦ by simpa using (h.2.1 (eB.symm b) (eB.symm b₁) (eB.symm b₂)).symm,
   fun b₁ b₂ b ↦ by simpa using (h.2.2 (eB.symm b₁) (eB.symm b₂) (eB.symm b)).symm⟩
/-- Transitivity of `SamePCD`. -/
theorem SamePCD.trans {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} {N₃ : NetworkGraph V₃}
    {e₁₂ : {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary}}
    {e₂₃ : {b // b ∈ N₂.boundary} ≃ {b // b ∈ N₃.boundary}}
    (h₁₂ : SamePCD N₁ N₂ e₁₂) (h₂₃ : SamePCD N₂ N₃ e₂₃) : SamePCD N₁ N₃ (e₁₂.trans e₂₃) :=
  ⟨fun b₁ b₂ ↦ (h₁₂.1 b₁ b₂).trans (h₂₃.1 (e₁₂ b₁) (e₁₂ b₂)),
   fun b b₁ b₂ ↦ (h₁₂.2.1 b b₁ b₂).trans (h₂₃.2.1 (e₁₂ b) (e₁₂ b₁) (e₁₂ b₂)),
   fun b₁ b₂ b ↦ (h₁₂.2.2 b₁ b₂ b).trans (h₂₃.2.2 (e₁₂ b₁) (e₁₂ b₂) (e₁₂ b))⟩
end MorphismsAndSamePCD
end NetworkGraph

/-- Isomorphism of network graphs: a bijection between vertex sets preserving directed adjacency,
arc weights, boundary vertices, and routing paths. -/
@[ext]
structure NetworkIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (N₁ : NetworkGraph V₁) (N₂ : NetworkGraph V₂) where
  /-- Underlying bijection on vertex sets. -/
  toEquiv : V₁ ≃ V₂
  /-- Preservation and reflection of directed adjacency. -/
  map_adj_iff : ∀ u v : V₁, N₂.graph.Adj (toEquiv u) (toEquiv v) ↔ N₁.graph.Adj u v
  /-- Preservation of arc weights along edges. -/
  map_weight_eq : ∀ {u v : V₁}, N₁.graph.Adj u v → N₂.weight (toEquiv u) (toEquiv v) = N₁.weight u v
  /-- Preservation and reflection of boundary membership. -/
  mem_boundary_iff : ∀ v : V₁, toEquiv v ∈ N₂.boundary ↔ v ∈ N₁.boundary
  /-- Preservation of routing path vertex sequences. -/
  map_route_vertices : ∀ {b₁ b₂ : V₁} (hb₁ : b₁ ∈ N₁.boundary) (hb₂ : b₂ ∈ N₁.boundary)
    (hne : b₁ ≠ b₂),
    (N₂.route ((mem_boundary_iff b₁).2 hb₁) ((mem_boundary_iff b₂).2 hb₂)
      (toEquiv.injective.ne hne)).vertices = (N₁.route hb₁ hb₂ hne).vertices.map toEquiv

namespace NetworkIso
section
variable {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [Fintype V₃] [DecidableEq V₃]
/-- Identity isomorphism on a network graph `N`. -/
def refl (N : NetworkGraph V₁) : NetworkIso N N where
  toEquiv := Equiv.refl V₁; map_adj_iff _ _ := Iff.rfl; map_weight_eq _ := rfl
  mem_boundary_iff _ := Iff.rfl; map_route_vertices _ _ _ := by simp
/-- Inverse of a network graph isomorphism. -/
def symm {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} (φ : NetworkIso N₁ N₂) :
    NetworkIso N₂ N₁ where
  toEquiv := φ.toEquiv.symm
  map_adj_iff u v := by simpa using (φ.map_adj_iff (φ.toEquiv.symm u) (φ.toEquiv.symm v)).symm
  map_weight_eq {u v} huv := by
    have h' : N₁.graph.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) :=
      (φ.map_adj_iff _ _).1 (by simpa using huv)
    simpa using (φ.map_weight_eq h').symm
  mem_boundary_iff v := by simpa using (φ.mem_boundary_iff (φ.toEquiv.symm v)).symm
  map_route_vertices {b₁ b₂} hb₁ hb₂ hne := by
    have hcongr := congrArg (List.map φ.toEquiv.symm) (φ.map_route_vertices
      ((φ.mem_boundary_iff _).1 (by simpa using hb₁))
      ((φ.mem_boundary_iff _).1 (by simpa using hb₂)) (φ.toEquiv.symm.injective.ne hne))
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id] at hcongr; rw [← hcongr]
    exact congrArg (List.map φ.toEquiv.symm) (N₂.route_vertices_congr
      (φ.toEquiv.apply_symm_apply b₁) (φ.toEquiv.apply_symm_apply b₂) _ _ _ hb₁ hb₂ hne)
/-- Composition of two network graph isomorphisms. -/
def trans {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} {N₃ : NetworkGraph V₃}
    (φ : NetworkIso N₁ N₂) (ψ : NetworkIso N₂ N₃) : NetworkIso N₁ N₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_adj_iff u v := (ψ.map_adj_iff _ _).trans (φ.map_adj_iff u v)
  map_weight_eq {u v} huv :=
    (ψ.map_weight_eq ((φ.map_adj_iff u v).2 huv)).trans (φ.map_weight_eq huv)
  mem_boundary_iff v := (ψ.mem_boundary_iff _).trans (φ.mem_boundary_iff v)
  map_route_vertices {b₁ b₂} hb₁ hb₂ hne := by
    have h1 := φ.map_route_vertices hb₁ hb₂ hne
    have h2 := ψ.map_route_vertices ((φ.mem_boundary_iff _).2 hb₁)
      ((φ.mem_boundary_iff _).2 hb₂) (φ.toEquiv.injective.ne hne)
    exact h2.trans (by rw [h1, List.map_map]; rfl)
/-- Induced bijection on boundary vertices. -/
def boundaryEquiv {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} (φ : NetworkIso N₁ N₂) :
    {b // b ∈ N₁.boundary} ≃ {b // b ∈ N₂.boundary} where
  toFun b := ⟨φ.toEquiv b.1, (φ.mem_boundary_iff b.1).2 b.2⟩
  invFun b := ⟨φ.toEquiv.symm b.1, (φ.mem_boundary_iff _).1 (by simp)⟩
  left_inv _ := Subtype.ext (φ.toEquiv.symm_apply_apply _)
  right_inv _ := Subtype.ext (φ.toEquiv.apply_symm_apply _)
@[simp] theorem boundaryEquiv_apply_coe {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) (b : {b // b ∈ N₁.boundary}) :
    (φ.boundaryEquiv b : V₂) = φ.toEquiv b.1 := rfl
/-- Underlying `Digraph.Iso` induced by a `NetworkIso`. -/
def toDigraphIso {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} (φ : NetworkIso N₁ N₂) :
    N₁.graph.Iso N₂.graph where
  toEquiv := φ.toEquiv; map_rel_iff' := φ.map_adj_iff _ _
/-- Isomorphic network graphs have identical `routeVertices` up to `φ.toEquiv`. -/
theorem map_routeVertices {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} (φ : NetworkIso N₁ N₂)
    (b₁ b₂ : V₁) :
    N₂.routeVertices (φ.toEquiv b₁) (φ.toEquiv b₂) = (N₁.routeVertices b₁ b₂).map φ.toEquiv := by
  by_cases h : b₁ ∈ N₁.boundary ∧ b₂ ∈ N₁.boundary ∧ b₁ ≠ b₂
  · rcases h with ⟨hb₁, hb₂, hne⟩
    rw [N₁.routeVertices_eq hb₁ hb₂ hne, N₂.routeVertices_eq ((φ.mem_boundary_iff b₁).2 hb₁)
      ((φ.mem_boundary_iff b₂).2 hb₂) (φ.toEquiv.injective.ne hne)]
    exact φ.map_route_vertices hb₁ hb₂ hne
  · have h' : ¬ (φ.toEquiv b₁ ∈ N₂.boundary ∧ φ.toEquiv b₂ ∈ N₂.boundary ∧
        φ.toEquiv b₁ ≠ φ.toEquiv b₂) := fun ⟨hb₁, hb₂, hne⟩ ↦
      h ⟨(φ.mem_boundary_iff b₁).1 hb₁, (φ.mem_boundary_iff b₂).1 hb₂,
        fun heq ↦ hne (congrArg φ.toEquiv heq)⟩
    rw [N₁.routeVertices_def, N₂.routeVertices_def, dite_eq_right h, dite_eq_right h', List.map_nil]
private theorem pathLength_map_subset_eq {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂}
    (φ : NetworkIso N₁ N₂) {b₁ b₂ : V₁} (hb₁ : b₁ ∈ N₁.boundary) (hb₂ : b₂ ∈ N₁.boundary)
    (hne : b₁ ≠ b₂) {l : List V₁} (hsub : pathArcs l ⊆ pathArcs (N₁.route hb₁ hb₂ hne).vertices) :
    pathLength N₁.weight l = pathLength N₂.weight (l.map φ.toEquiv) := by
  rw [pathLength_map, pathLength_def, pathLength_def]; congr 1
  exact List.map_congr_left fun e he ↦
    (φ.map_weight_eq (N₁.route_arcs_adj hb₁ hb₂ hne (hsub he))).symm
/-- Isomorphic network graphs have identical Path Correlation Data. -/
theorem samePCD {N₁ : NetworkGraph V₁} {N₂ : NetworkGraph V₂} (φ : NetworkIso N₁ N₂) :
    NetworkGraph.SamePCD N₁ N₂ φ.boundaryEquiv := by
  have hlen : ∀ b₁ b₂ : {b // b ∈ N₁.boundary},
      N₁.routeLength b₁.1 b₂.1 = N₂.routeLength (φ.boundaryEquiv b₁).1 (φ.boundaryEquiv b₂).1 := by
    intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩; dsimp [boundaryEquiv]; by_cases hne : b₁ = b₂; · subst hne; simp
    rw [N₁.routeLength_eq hb₁ hb₂ hne, N₂.routeLength_eq ((φ.mem_boundary_iff b₁).2 hb₁)
        ((φ.mem_boundary_iff b₂).2 hb₂) (φ.toEquiv.injective.ne hne),
      φ.map_route_vertices hb₁ hb₂ hne]
    exact pathLength_map_subset_eq φ hb₁ hb₂ hne (List.Subset.refl _)
  refine ⟨hlen, fun ⟨b, hb⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ↦ ?_, fun ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ⟨b, hb⟩ ↦ ?_⟩
  · dsimp [boundaryEquiv]; by_cases h₁ : b = b₁; · subst h₁; simp [NetworkGraph.pcdSource_def]
    by_cases h₂ : b = b₂; · subst h₂; simp [NetworkGraph.pcdSource_def]
    rw [N₁.pcdSource_eq hb hb₁ hb₂ h₁ h₂, N₂.pcdSource_eq ((φ.mem_boundary_iff b).2 hb)
      ((φ.mem_boundary_iff b₁).2 hb₁) ((φ.mem_boundary_iff b₂).2 hb₂)
      (φ.toEquiv.injective.ne h₁) (φ.toEquiv.injective.ne h₂), φ.map_route_vertices hb hb₁ h₁,
      φ.map_route_vertices hb hb₂ h₂, commonPrefix_map φ.toEquiv.injective]
    exact pathLength_map_subset_eq φ hb hb₁ h₁
      (pathArcs_subset_of_prefix (commonPrefix_isPrefix_left _ _))
  · dsimp [boundaryEquiv]; by_cases h₁ : b₁ = b; · subst h₁; simp [NetworkGraph.pcdReceiver_def]
    by_cases h₂ : b₂ = b; · subst h₂; simp [NetworkGraph.pcdReceiver_def]
    rw [N₁.pcdReceiver_eq hb₁ hb₂ hb h₁ h₂, N₂.pcdReceiver_eq ((φ.mem_boundary_iff b₁).2 hb₁)
      ((φ.mem_boundary_iff b₂).2 hb₂) ((φ.mem_boundary_iff b).2 hb)
      (φ.toEquiv.injective.ne h₁) (φ.toEquiv.injective.ne h₂), φ.map_route_vertices hb₁ hb h₁,
      φ.map_route_vertices hb₂ hb h₂, commonSuffix_map φ.toEquiv.injective]
    exact pathLength_map_subset_eq φ hb₁ hb h₁
      (pathArcs_subset_of_suffix (commonSuffix_isSuffix_left _ _))
end
end NetworkIso
end NetworkGraphSection
end Papers.arxiv_1804_04574
