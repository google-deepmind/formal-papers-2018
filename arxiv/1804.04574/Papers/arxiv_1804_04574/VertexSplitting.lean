module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1804_04574.RemoveUnused
public import Papers.arxiv_1804_04574.Splitting
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup

/-!
# Maximal Vertex Splitting for Non-Symmetric Network Graphs

This module formalizes Step 2 of graph cleaning (`splitNetwork`): splitting each internal vertex
`x` of `N` into one copy per equivalence class of `sourceSetoid N x` (`SplitVertex N`), proving
that `splitNetwork N` has no unused edges, no isolated internal vertices, no separable internal
vertices, and the same Path Correlation Data as `N`.

## Main declarations

- **Split vertex type and projection**: `SplitVertex`, `splitBoundary`, `splitInternal`,
  `splitProj`, `splitLiftVertex`, `splitLiftVertex_mem_boundary`, `splitLiftVertex_of_mem_route`,
  `splitProj_splitLiftVertex_of_mem`, `splitRouteList`, `splitRouteList_map_proj`.
- **Split network construction and properties**: `splitAdj`, `splitNetwork`, `splitBoundaryEquiv`,
  `splitNetwork_route_vertices`, `splitNetwork_route_map_proj`, `splitNetwork_noUnusedEdges`,
  `splitNetwork_hasNoIsolatedInternal`, `splitNetwork_not_isSeparable`, `splitNetwork_samePCD`.

## Source correspondence

- `section3.tex` (`arXiv:1804.04574v2`, Section 3):
  - Proof of Theorem 2.1, cleaning operation (2) (splitting separable internal vertices)
    and Remark 3.2 (maximal splitting into non-separable parts via `sourceSetoid`):
    `SplitVertex`, `splitNetwork`, `splitNetwork_not_isSeparable`, `splitNetwork_samePCD`.

## Formalization notes

In `section2.tex` (Section 2.1, Definition 1), vertex splitting (`splitNetwork`) preserves
shared-source and shared-receiver tree consistency without necessarily preserving all-pairs tree
consistency (see `deltaSplitNetwork_not_isAllPairsTreeConsistent` in `Errata.lean`).
See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

universe u

section VertexSplitting

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Vertex set obtained by maximally splitting every internal vertex `x` of `N` along the
equivalence classes of `sourceSetoid N x`. -/
def SplitVertex (N : NetworkGraph V) : Type u :=
  {b : V // b ∈ N.boundary} ⊕
    Σ x : {x : V // x ∈ N.internalVertices}, Quotient (sourceSetoid N x.1)

noncomputable instance instDecidableEqSplitVertex (N : NetworkGraph V) :
    DecidableEq (SplitVertex N) := by
  classical exact inferInstanceAs (DecidableEq ({b : V // b ∈ N.boundary} ⊕
    Σ x : {x : V // x ∈ N.internalVertices}, Quotient (sourceSetoid N x.1)))

noncomputable instance instFintypeSplitVertex (N : NetworkGraph V) : Fintype (SplitVertex N) := by
  classical exact inferInstanceAs (Fintype ({b : V // b ∈ N.boundary} ⊕
    Σ x : {x : V // x ∈ N.internalVertices}, Quotient (sourceSetoid N x.1)))

/-- Construct a boundary vertex of `SplitVertex N`. -/
def splitBoundary {N : NetworkGraph V} (b : {b : V // b ∈ N.boundary}) : SplitVertex N := Sum.inl b

/-- Construct a split internal vertex of `SplitVertex N`. -/
def splitInternal {N : NetworkGraph V} (x : {x : V // x ∈ N.internalVertices})
    (q : Quotient (sourceSetoid N x.1)) : SplitVertex N := Sum.inr ⟨x, q⟩

/-- Projection forgetting the splitting copy on `SplitVertex N` back to `V`. -/
def splitProj (N : NetworkGraph V) : SplitVertex N → V
  | Sum.inl b => b.1 | Sum.inr ⟨x, _⟩ => x.1

@[simp] theorem splitProj_splitBoundary {N : NetworkGraph V} (b : {b : V // b ∈ N.boundary}) :
    splitProj N (splitBoundary b) = b.1 := rfl
@[simp] theorem splitProj_splitInternal {N : NetworkGraph V}
    (x : {x : V // x ∈ N.internalVertices}) (q : Quotient (sourceSetoid N x.1)) :
    splitProj N (splitInternal x q) = x.1 := rfl
@[simp] theorem splitBoundary_inj {N : NetworkGraph V} {b₁ b₂ : {b : V // b ∈ N.boundary}} :
    splitBoundary (N := N) b₁ = splitBoundary b₂ ↔ b₁ = b₂ := ⟨fun h ↦ Sum.inl.inj h, congrArg _⟩
@[simp] theorem splitBoundary_ne_splitInternal {N : NetworkGraph V}
    (b : {b : V // b ∈ N.boundary}) (x : {x : V // x ∈ N.internalVertices})
    (q : Quotient (sourceSetoid N x.1)) :
    splitBoundary (N := N) b ≠ splitInternal x q := Sum.inl_ne_inr

/-- Lift a vertex `v : V` along a route originating at `b₀ ∈ N.boundary` to `SplitVertex N`. -/
noncomputable def splitLiftVertex (N : NetworkGraph V) (b₀ : V) (hb₀ : b₀ ∈ N.boundary)
    (v : V) : SplitVertex N := by
  classical
  exact if hv : v ∈ N.boundary then splitBoundary ⟨v, hv⟩
  else if hs : b₀ ∈ N.sourcesOf v then
    splitInternal ⟨v, N.mem_internalVertices_iff.2 hv⟩ (Quotient.mk (sourceSetoid N v) ⟨b₀, hs⟩)
  else splitBoundary ⟨b₀, hb₀⟩

/-- Lifting a boundary vertex produces `splitBoundary`. -/
theorem splitLiftVertex_mem_boundary {N : NetworkGraph V} {b₀ : V} (hb₀ : b₀ ∈ N.boundary)
    {v : V} (hv : v ∈ N.boundary) : splitLiftVertex N b₀ hb₀ v = splitBoundary ⟨v, hv⟩ := by
  classical rw [splitLiftVertex, dite_eq_left hv]

/-- Lifting an internal vertex along a route starting at `b₀` produces `splitInternal` indexed by
the `sourceSetoid` class of `b₀`. -/
theorem splitLiftVertex_of_mem_route {N : NetworkGraph V} {b₀ b' : V}
    (hb₀ : b₀ ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b₀ ≠ b')
    {v : V} (hv_mem : v ∈ (N.route hb₀ hb' hne).vertices) (hv_nb : v ∉ N.boundary) :
    splitLiftVertex N b₀ hb₀ v =
      splitInternal ⟨v, N.mem_internalVertices_iff.2 hv_nb⟩
        (Quotient.mk (sourceSetoid N v)
          ⟨b₀, N.mem_sourcesOf_iff.2 ⟨hb₀, b', hb', hne, hv_mem⟩⟩) := by
  classical
  have hs : b₀ ∈ N.sourcesOf v := N.mem_sourcesOf_iff.2 ⟨hb₀, b', hb', hne, hv_mem⟩
  rw [splitLiftVertex, dite_eq_right hv_nb, dite_eq_left hs]

/-- Projecting a lifted route vertex back to `V` recovers the original vertex. -/
theorem splitProj_splitLiftVertex_of_mem {N : NetworkGraph V} {b₀ b' : V}
    (hb₀ : b₀ ∈ N.boundary) (hb' : b' ∈ N.boundary) (hne : b₀ ≠ b')
    {v : V} (hv : v ∈ (N.route hb₀ hb' hne).vertices) :
    splitProj N (splitLiftVertex N b₀ hb₀ v) = v := by
  by_cases hvB : v ∈ N.boundary
  · rw [splitLiftVertex_mem_boundary hb₀ hvB, splitProj_splitBoundary]
  · rw [splitLiftVertex_of_mem_route hb₀ hb' hne hv hvB, splitProj_splitInternal]

/-- Lifted route vertex list on `SplitVertex N` from `b₁` to `b₂`. -/
noncomputable def splitRouteList (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) : List (SplitVertex N) :=
  (N.route hb₁ hb₂ hne).vertices.map (splitLiftVertex N b₁ hb₁)

lemma splitRouteList_def (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    splitRouteList N hb₁ hb₂ hne = (N.route hb₁ hb₂ hne).vertices.map (splitLiftVertex N b₁ hb₁) :=
  rfl

theorem splitRouteList_map_proj (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (splitRouteList N hb₁ hb₂ hne).map (splitProj N) = (N.route hb₁ hb₂ hne).vertices := by
  rw [splitRouteList_def, List.map_map]
  exact (List.map_congr_left fun _ hv ↦ splitProj_splitLiftVertex_of_mem hb₁ hb₂ hne hv).trans
    (List.map_id _)

private lemma splitLiftVertex_eq_of_shared_receiver {N : NetworkGraph V}
    {b₁ b₂ b : V} (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hb : b ∈ N.boundary)
    (h₁ : b₁ ≠ b) (h₂ : b₂ ≠ b) {v : V}
    (hv₁ : v ∈ (N.route hb₁ hb h₁).vertices) (hv₂ : v ∈ (N.route hb₂ hb h₂).vertices) :
    splitLiftVertex N b₁ hb₁ v = splitLiftVertex N b₂ hb₂ v := by
  by_cases hvB : v ∈ N.boundary
  · rw [splitLiftVertex_mem_boundary hb₁ hvB, splitLiftVertex_mem_boundary hb₂ hvB]
  · rw [splitLiftVertex_of_mem_route hb₁ hb h₁ hv₁ hvB,
      splitLiftVertex_of_mem_route hb₂ hb h₂ hv₂ hvB]
    exact congrArg (splitInternal _) (Quotient.sound (Relation.ReflTransGen.single
      (sourceStep_iff.2 ⟨b, mem_routeVertices_iff.2 ⟨hb₁, hb, h₁, hv₁⟩,
        mem_routeVertices_iff.2 ⟨hb₂, hb, h₂, hv₂⟩⟩)))

/-- Directed adjacency of `splitNetwork N`: arcs traversed by at least one lifted route. -/
noncomputable def splitAdj (N : NetworkGraph V) (u v : SplitVertex N) : Prop :=
  ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂),
    (u, v) ∈ pathArcs (splitRouteList N hb₁ hb₂ hne)

lemma splitAdj_def (N : NetworkGraph V) (u v : SplitVertex N) :
    splitAdj N u v = ∃ (b₁ b₂ : V) (hb₁ : b₁ ∈ N.boundary) (hb₂ : b₂ ∈ N.boundary)
      (hne : b₁ ≠ b₂), (u, v) ∈ pathArcs (splitRouteList N hb₁ hb₂ hne) := rfl

theorem splitRouteList_isChain (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    List.IsChain (splitAdj N) (splitRouteList N hb₁ hb₂ hne) :=
  isChain_iff_forall_mem_pathArcs.2 fun _ he ↦ ⟨b₁, b₂, hb₁, hb₂, hne, he⟩

theorem splitRouteList_head? (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (splitRouteList N hb₁ hb₂ hne).head? = some (splitBoundary ⟨b₁, hb₁⟩) := by
  rw [splitRouteList_def, List.head?_map, N.route_vertices_head? hb₁ hb₂ hne]
  simp [splitLiftVertex_mem_boundary hb₁ hb₁]

theorem splitRouteList_getLast? (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) :
    (splitRouteList N hb₁ hb₂ hne).getLast? = some (splitBoundary ⟨b₂, hb₂⟩) := by
  rw [splitRouteList_def, List.getLast?_map, N.route_vertices_getLast? hb₁ hb₂ hne]
  simp [splitLiftVertex_mem_boundary hb₁ hb₂]

/-- Finset of boundary vertices of `splitNetwork N`. -/
noncomputable def splitBoundaryFinset (N : NetworkGraph V) : Finset (SplitVertex N) :=
  Finset.univ.image splitBoundary

@[simp] lemma mem_splitBoundaryFinset_iff (N : NetworkGraph V) (u : SplitVertex N) :
    u ∈ splitBoundaryFinset N ↔ ∃ b : {b : V // b ∈ N.boundary}, u = splitBoundary b := by
  simp [splitBoundaryFinset, eq_comm]

theorem splitRouteList_nodup (N : NetworkGraph V) {b₁ b₂ : V} (hb₁ : b₁ ∈ N.boundary)
    (hb₂ : b₂ ∈ N.boundary) (hne : b₁ ≠ b₂) : (splitRouteList N hb₁ hb₂ hne).Nodup :=
  (splitRouteList_map_proj N hb₁ hb₂ hne ▸ N.route_vertices_nodup hb₁ hb₂ hne).of_map (splitProj N)

/-- Extract the underlying boundary subtype from a member of `splitBoundaryFinset N`. -/
noncomputable def extractSplitBoundary (N : NetworkGraph V) {u : SplitVertex N}
    (hu : u ∈ splitBoundaryFinset N) : {b : {b : V // b ∈ N.boundary} // u = splitBoundary b} :=
  ⟨⟨splitProj N u, by obtain ⟨_, rfl⟩ := (mem_splitBoundaryFinset_iff N u).1 hu; simp⟩,
    by obtain ⟨_, rfl⟩ := (mem_splitBoundaryFinset_iff N u).1 hu; rfl⟩

/-- Step 2 of cleaning: split every internal vertex `x` of `N` into one copy per
`sourceSetoid N x`-equivalence class, duplicating incident edges only along active routes. -/
noncomputable def splitNetwork (N : NetworkGraph V) : NetworkGraph (SplitVertex N) where
  graph := ⟨splitAdj N⟩
  loopless := fun u ⟨_, _, hb₁, hb₂, hne, he⟩ ↦ N.loopless (splitProj N u)
    (N.route_arcs_adj hb₁ hb₂ hne (e := (splitProj N u, splitProj N u)) (by
      rw [← splitRouteList_map_proj N hb₁ hb₂ hne, pathArcs_map]
      exact List.mem_map.2 ⟨(u, u), he, rfl⟩))
  weight u v := N.weight (splitProj N u) (splitProj N v)
  weight_pos := fun {u v} ⟨_, _, hb₁, hb₂, hne, he⟩ ↦
    N.route_arcs_weight_pos hb₁ hb₂ hne (e := (splitProj N u, splitProj N v)) (by
      rw [← splitRouteList_map_proj N hb₁ hb₂ hne, pathArcs_map]
      exact List.mem_map.2 ⟨(u, v), he, rfl⟩)
  boundary := splitBoundaryFinset N
  route := fun {u₁ u₂} hu₁ hu₂ hne ↦ by
    let b₁ := (extractSplitBoundary N hu₁).1; let b₂ := (extractSplitBoundary N hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ hne (by
      rw [(extractSplitBoundary N hu₁).2, (extractSplitBoundary N hu₂).2]
      exact congrArg splitBoundary (Subtype.ext h))
    exact (mkWalkOfList ⟨splitAdj N⟩ (splitRouteList N b₁.2 b₂.2 hb₁₂)
      (splitRouteList_isChain N b₁.2 b₂.2 hb₁₂)
      (by rw [splitRouteList_head?]; exact congrArg some (extractSplitBoundary N hu₁).2.symm)
      (by rw [splitRouteList_getLast?]; exact congrArg some (extractSplitBoundary N hu₂).2.symm)).1
  route_isPath := fun {_ _} _ _ _ ↦ by
    rw [TauCeti.ArrowWalk.isPath_def, (mkWalkOfList _ _ _ _ _).2]
    exact splitRouteList_nodup N _ _ _
  route_no_internal_boundary := fun {_ _} hu₁ hu₂ hne x hx hxB ↦ by
    let b₁ := (extractSplitBoundary N hu₁).1; let b₂ := (extractSplitBoundary N hu₂).1
    have hb₁₂ : b₁.1 ≠ b₂.1 := fun h ↦ hne (by
      rw [(extractSplitBoundary N hu₁).2, (extractSplitBoundary N hu₂).2]
      exact congrArg splitBoundary (Subtype.ext h))
    rw [(mkWalkOfList _ _ _ _ _).2] at hx
    obtain ⟨b, rfl⟩ := (mem_splitBoundaryFinset_iff N x).1 hxB
    have hx' : b.1 ∈ (N.route b₁.2 b₂.2 hb₁₂).vertices := by
      rw [← splitRouteList_map_proj N b₁.2 b₂.2 hb₁₂]
      exact List.mem_map.2 ⟨splitBoundary b, hx, rfl⟩
    rcases N.route_no_internal_boundary b₁.2 b₂.2 hb₁₂ hx' b.2 with h | h
    · exact Or.inl (((extractSplitBoundary N hu₁).2.trans
        (congrArg splitBoundary (Subtype.ext h.symm))).symm)
    · exact Or.inr (((extractSplitBoundary N hu₂).2.trans
        (congrArg splitBoundary (Subtype.ext h.symm))).symm)
  source_tree_consistent := fun {_ _ _} _ _ _ _ _ ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2,
      splitRouteList_def, splitRouteList_def]
    exact pathsIntersectConnected_map_pair (fun _ ha ↦ splitProj_splitLiftVertex_of_mem _ _ _ ha)
      (fun _ ha ↦ splitProj_splitLiftVertex_of_mem _ _ _ ha) (fun _ _ _ ↦ rfl)
      (N.source_tree_consistent _ _ _ _ _)
  receiver_tree_consistent := fun {_ _ _} _ _ _ _ _ ↦ by
    rw [(mkWalkOfList _ _ _ _ _).2, (mkWalkOfList _ _ _ _ _).2,
      splitRouteList_def, splitRouteList_def]
    exact pathsIntersectConnected_map_pair (fun _ ha ↦ splitProj_splitLiftVertex_of_mem _ _ _ ha)
      (fun _ ha ↦ splitProj_splitLiftVertex_of_mem _ _ _ ha)
      (fun _ ha₁ ha₂ ↦ splitLiftVertex_eq_of_shared_receiver _ _ _ _ _ ha₁ ha₂)
      (N.receiver_tree_consistent _ _ _ _ _)

@[simp, grind =] theorem mem_splitNetwork_boundary_iff (N : NetworkGraph V) (u : SplitVertex N) :
    u ∈ (splitNetwork N).boundary ↔ ∃ b : {b : V // b ∈ N.boundary}, u = splitBoundary b :=
  mem_splitBoundaryFinset_iff N u

/-- Canonical boundary bijection between `N` and `splitNetwork N`. -/
noncomputable def splitBoundaryEquiv (N : NetworkGraph V) :
    {b // b ∈ N.boundary} ≃ {b // b ∈ (splitNetwork N).boundary} where
  toFun b := ⟨splitBoundary b, (mem_splitNetwork_boundary_iff N _).2 ⟨b, rfl⟩⟩
  invFun u := ⟨splitProj N u.1, by
    obtain ⟨b, hb⟩ := (mem_splitNetwork_boundary_iff N u.1).1 u.2
    rw [hb, splitProj_splitBoundary]; exact b.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv u := by
    apply Subtype.ext; obtain ⟨b, hb⟩ := (mem_splitNetwork_boundary_iff N u.1).1 u.2
    exact hb.symm ▸ by simp [hb]

@[simp] theorem splitBoundaryEquiv_apply_coe (N : NetworkGraph V) (b : {b // b ∈ N.boundary}) :
    (splitBoundaryEquiv N b).1 = splitBoundary b := rfl

theorem splitNetwork_route_vertices (N : NetworkGraph V) {b₁ b₂ : {b // b ∈ N.boundary}}
    (hne : b₁ ≠ b₂) :
    ((splitNetwork N).route (splitBoundaryEquiv N b₁).2 (splitBoundaryEquiv N b₂).2
      (fun h ↦ hne ((splitBoundaryEquiv N).injective (Subtype.ext h)))).vertices =
      splitRouteList N b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) := by
  change (mkWalkOfList _ _ _ _ _).1.vertices = _; rw [(mkWalkOfList _ _ _ _ _).2]
  exact congrArg (List.map _) (N.route_vertices_congr rfl rfl _ _ _ _ _ _)

theorem splitNetwork_route_map_proj (N : NetworkGraph V) {u₁ u₂ : SplitVertex N}
    (hu₁ : u₁ ∈ (splitNetwork N).boundary) (hu₂ : u₂ ∈ (splitNetwork N).boundary) (hne : u₁ ≠ u₂) :
    ((splitNetwork N).route hu₁ hu₂ hne).vertices.map (splitProj N) =
      (N.route ((splitBoundaryEquiv N).symm ⟨u₁, hu₁⟩).2 ((splitBoundaryEquiv N).symm ⟨u₂, hu₂⟩).2
        (fun h ↦ hne (congrArg Subtype.val ((splitBoundaryEquiv N).symm.injective
          (Subtype.ext h))))).vertices := by
  change ((mkWalkOfList _ _ _ _ _).1).vertices.map (splitProj N) = _
  rw [(mkWalkOfList _ _ _ _ _).2, splitRouteList_map_proj]
  exact N.route_vertices_congr rfl rfl _ _ _ _ _ _

/-- `splitNetwork N` has no unused edges. -/
theorem splitNetwork_noUnusedEdges (N : NetworkGraph V) : (splitNetwork N).NoUnusedEdges := by
  rw [NetworkGraph.noUnusedEdges_def]; rintro u v ⟨b₁, b₂, hb₁, hb₂, hne, he⟩
  have hne' : (⟨b₁, hb₁⟩ : {b // b ∈ N.boundary}) ≠ ⟨b₂, hb₂⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  refine ⟨(splitBoundaryEquiv N ⟨b₁, hb₁⟩).1, (splitBoundaryEquiv N ⟨b₂, hb₂⟩).1,
    (splitBoundaryEquiv N ⟨b₁, hb₁⟩).2, (splitBoundaryEquiv N ⟨b₂, hb₂⟩).2,
    fun h ↦ hne' (splitBoundary_inj.1 h), ?_⟩
  rwa [splitNetwork_route_vertices N hne']

/-- `splitNetwork N` has no isolated internal vertices. -/
theorem splitNetwork_hasNoIsolatedInternal (N : NetworkGraph V) :
    (splitNetwork N).HasNoIsolatedInternal := by
  rw [NetworkGraph.hasNoIsolatedInternal_def]; intro z hz
  rw [NetworkGraph.mem_internalVertices_iff, mem_splitNetwork_boundary_iff] at hz
  rcases z with b | ⟨x, q⟩
  · exact (hz ⟨b, rfl⟩).elim
  · refine Quotient.inductionOn q fun b₁ ↦ ?_
    obtain ⟨hb₁, b₂, hb₂, hne, hxmem⟩ := N.mem_sourcesOf_iff.1 b₁.2
    have hzmem : splitInternal x (Quotient.mk (sourceSetoid N x.1) b₁) ∈
        splitRouteList N hb₁ hb₂ hne := by
      rw [splitRouteList_def, List.mem_map]
      exact ⟨x.1, hxmem, splitLiftVertex_of_mem_route hb₁ hb₂ hne hxmem
        (N.mem_internalVertices_iff.1 x.2)⟩
    obtain ⟨p, s, hl⟩ := List.append_of_mem hzmem
    have hp_ne : p ≠ [] := by
      rintro rfl; have hh := splitRouteList_head? N hb₁ hb₂ hne
      rw [hl] at hh; simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh; cases hh
    have harc : (p.getLast hp_ne, splitInternal x (Quotient.mk (sourceSetoid N x.1) b₁)) ∈
        pathArcs (splitRouteList N hb₁ hb₂ hne) :=
      mem_pathArcs_iff_exists_append.2 ⟨p.dropLast, s, by
        rw [hl]; conv_lhs =>
          rw [(List.dropLast_append_getLast hp_ne).symm, List.append_assoc, List.singleton_append]⟩
    exact Or.inl ⟨p.getLast hp_ne, ⟨b₁.1, b₂, hb₁, hb₂, hne, harc⟩⟩

/-- Every internal vertex of `splitNetwork N` is non-separable. -/
theorem splitNetwork_not_isSeparable (N : NetworkGraph V) :
    ∀ z ∈ (splitNetwork N).internalVertices, ¬ (splitNetwork N).IsSeparable z := by
  intro z hz; rw [not_isSeparable_iff_sourceRel_all hz]
  rw [NetworkGraph.mem_internalVertices_iff, mem_splitNetwork_boundary_iff] at hz
  rcases z with b | ⟨x, q⟩
  · exact (hz ⟨b, rfl⟩).elim
  · intro u₁ hu₁ u₂ hu₂
    have extract_src : ∀ u ∈ (splitNetwork N).sourcesOf (splitInternal x q),
        ∃ b : {b // b ∈ N.sourcesOf x.1},
          u = splitBoundary ⟨b.1, (N.mem_sourcesOf_iff.1 b.2).1⟩ ∧
          Quotient.mk (sourceSetoid N x.1) b = q := by
      intro u hu; obtain ⟨huB, v, hvB, huv, hzmem⟩ := (splitNetwork N).mem_sourcesOf_iff.1 hu
      obtain ⟨b₁, rfl⟩ := (mem_splitNetwork_boundary_iff N u).1 huB
      obtain ⟨b₂, rfl⟩ := (mem_splitNetwork_boundary_iff N v).1 hvB
      have hne : b₁ ≠ b₂ := fun h ↦ huv (congrArg splitBoundary h)
      have hzmem' : splitInternal x q ∈ ((splitNetwork N).route (splitBoundaryEquiv N b₁).2
          (splitBoundaryEquiv N b₂).2
          (fun h ↦ hne ((splitBoundaryEquiv N).injective (Subtype.ext h)))).vertices := hzmem
      rw [splitNetwork_route_vertices N hne, splitRouteList_def, List.mem_map] at hzmem'
      obtain ⟨y, hy, hy_eq⟩ := hzmem'
      have hyx : y = x.1 := by
        simpa [splitProj_splitLiftVertex_of_mem b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) hy] using
          congrArg (splitProj N) hy_eq
      subst hyx
      rw [splitLiftVertex_of_mem_route b₁.2 b₂.2 (Subtype.coe_ne_coe.2 hne) hy
        (N.mem_internalVertices_iff.1 x.2)] at hy_eq
      exact ⟨⟨b₁.1, N.mem_sourcesOf_iff.2 ⟨b₁.2, b₂.1, b₂.2, Subtype.coe_ne_coe.2 hne, hy⟩⟩, rfl,
        eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj hy_eq)).2⟩
    obtain ⟨b₁, rfl, hq₁⟩ := extract_src u₁ hu₁; obtain ⟨b₂, rfl, hq₂⟩ := extract_src u₂ hu₂
    have hrel : sourceRel N x.1 b₁.1 b₂.1 := sourceSetoid_r.1 (Quotient.exact (hq₁.trans hq₂.symm))
    have hlift : ∀ {c : V}, sourceRel N x.1 b₁.1 c →
        ∀ hcS : c ∈ N.sourcesOf x.1,
          Quotient.mk (sourceSetoid N x.1) ⟨c, hcS⟩ = q →
          sourceRel (splitNetwork N) (splitInternal x q)
            (splitBoundary ⟨b₁.1, (N.mem_sourcesOf_iff.1 b₁.2).1⟩)
            (splitBoundary ⟨c, (N.mem_sourcesOf_iff.1 hcS).1⟩) ∧
          (∀ b' (hb'B : b' ∈ N.boundary), x.1 ∈ N.routeVertices c b' →
            splitInternal x q ∈ (splitNetwork N).routeVertices
              (splitBoundary ⟨c, (N.mem_sourcesOf_iff.1 hcS).1⟩)
              (splitBoundary ⟨b', hb'B⟩)) := by
      have hz_mem : ∀ {a b' : V} (haB : a ∈ N.boundary) (hb'B : b' ∈ N.boundary) (hne : a ≠ b')
          (haS : a ∈ N.sourcesOf x.1),
          Quotient.mk (sourceSetoid N x.1) ⟨a, haS⟩ = q → x.1 ∈ (N.route haB hb'B hne).vertices →
          splitInternal x q ∈ (splitNetwork N).routeVertices
            (splitBoundary ⟨a, haB⟩) (splitBoundary ⟨b', hb'B⟩) := by
        intro a b' haB hb'B hne haS hqa hxm
        have hne' : (⟨a, haB⟩ : {v // v ∈ N.boundary}) ≠ ⟨b', hb'B⟩ :=
          fun h ↦ hne (congrArg Subtype.val h)
        refine mem_routeVertices_iff.2 ⟨(splitBoundaryEquiv N ⟨a, haB⟩).2,
          (splitBoundaryEquiv N ⟨b', hb'B⟩).2, fun h ↦ hne' (splitBoundary_inj.1 h), ?_⟩
        change splitInternal x q ∈ ((splitNetwork N).route
          (splitBoundaryEquiv N ⟨a, haB⟩).2 (splitBoundaryEquiv N ⟨b', hb'B⟩).2
          (fun h ↦ hne' ((splitBoundaryEquiv N).injective (Subtype.ext h)))).vertices
        rw [splitNetwork_route_vertices N hne', splitRouteList_def, List.mem_map]
        exact ⟨x.1, hxm, (splitLiftVertex_of_mem_route haB hb'B hne hxm
          (N.mem_internalVertices_iff.1 x.2)).trans (congrArg (splitInternal x) hqa)⟩
      intro c hc; induction hc with
      | refl =>
        intro hcS hqc
        refine ⟨sourceRel_refl _ _ _, fun b' hb'B hrb ↦ ?_⟩
        obtain ⟨_, _, hne, hx⟩ := mem_routeVertices_iff.1 hrb
        exact hz_mem (N.mem_sourcesOf_iff.1 b₁.2).1 hb'B hne b₁.2 hq₁ hx
      | @tail d e hbd hde ih =>
        intro heS hqe
        obtain ⟨b', hd', he'⟩ := sourceStep_iff.1 hde
        obtain ⟨hdB, hb'B, hdb', hxd⟩ := mem_routeVertices_iff.1 hd'
        obtain ⟨heB, _, heb', hxe⟩ := mem_routeVertices_iff.1 he'
        have hdS : d ∈ N.sourcesOf x.1 := N.mem_sourcesOf_iff.2 ⟨hdB, b', hb'B, hdb', hxd⟩
        have hqd : Quotient.mk (sourceSetoid N x.1) ⟨d, hdS⟩ = q :=
          (Quotient.sound (sourceSetoid_r.2 (Relation.ReflTransGen.single hde))).trans hqe
        obtain ⟨ih', _⟩ := ih hdS hqd
        refine ⟨Relation.ReflTransGen.tail ih' (sourceStep_iff.2 ⟨splitBoundary ⟨b', hb'B⟩,
          hz_mem hdB hb'B hdb' hdS hqd hxd,
          hz_mem heB hb'B heb' heS hqe hxe⟩), fun b'' hb''B hrb ↦ ?_⟩
        obtain ⟨_, _, hne'', hx''⟩ := mem_routeVertices_iff.1 hrb
        exact hz_mem heB hb''B hne'' heS hqe hx''
    exact (hlift hrel b₂.2 hq₂).1

/-- `splitNetwork N` has the same Path Correlation Data as `N`. -/
theorem splitNetwork_samePCD (N : NetworkGraph V) :
    N.SamePCD (splitNetwork N) (splitBoundaryEquiv N) := by
  have hwl : ∀ l : List (SplitVertex N),
      pathLength (splitNetwork N).weight l = pathLength N.weight (l.map (splitProj N)) :=
    fun l ↦ (pathLength_map N.weight (splitProj N) l).symm
  rw [NetworkGraph.samePCD_def]; refine ⟨fun b₁ b₂ ↦ ?_, fun b b₁ b₂ ↦ ?_, fun b₁ b₂ b ↦ ?_⟩
  · by_cases h : b₁ = b₂
    · subst h; simp
    · rw [N.routeLength_eq b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h),
        (splitNetwork N).routeLength_eq (splitBoundaryEquiv N b₁).2 (splitBoundaryEquiv N b₂).2
          (fun heq ↦ h ((splitBoundaryEquiv N).injective (Subtype.ext heq))),
        hwl, splitNetwork_route_vertices N h, splitRouteList_map_proj]
  · by_cases h₁ : b = b₁
    · subst h₁; simp [NetworkGraph.pcdSource_def]
    · by_cases h₂ : b = b₂
      · subst h₂; simp [NetworkGraph.pcdSource_def]
      · rw [N.pcdSource_eq b.2 b₁.2 b₂.2 (Subtype.coe_ne_coe.2 h₁) (Subtype.coe_ne_coe.2 h₂),
          (splitNetwork N).pcdSource_eq (splitBoundaryEquiv N b).2 (splitBoundaryEquiv N b₁).2
            (splitBoundaryEquiv N b₂).2
            (fun heq ↦ h₁ ((splitBoundaryEquiv N).injective (Subtype.ext heq)))
            (fun heq ↦ h₂ ((splitBoundaryEquiv N).injective (Subtype.ext heq))),
          hwl, splitNetwork_route_vertices N h₁, splitNetwork_route_vertices N h₂,
          splitRouteList_def, splitRouteList_def,
          commonPrefix_map_of_left_inv
            (fun _ ha ↦ splitProj_splitLiftVertex_of_mem b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁) ha)
            (fun _ ha ↦ splitProj_splitLiftVertex_of_mem b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂) ha),
          List.map_map]
        rw [(List.map_congr_left fun x hv ↦ splitProj_splitLiftVertex_of_mem b.2 b₁.2
          (Subtype.coe_ne_coe.2 h₁) ((commonPrefix_isPrefix_left _ _).subset hv) :
          (commonPrefix (N.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices
              (N.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices).map
            (splitProj N ∘ splitLiftVertex N b.1 b.2) =
          (commonPrefix (N.route b.2 b₁.2 (Subtype.coe_ne_coe.2 h₁)).vertices
              (N.route b.2 b₂.2 (Subtype.coe_ne_coe.2 h₂)).vertices).map id),
          List.map_id]
  · by_cases h₁ : b₁ = b
    · subst h₁; simp [NetworkGraph.pcdReceiver_def]
    · by_cases h₂ : b₂ = b
      · subst h₂; simp [NetworkGraph.pcdReceiver_def]
      · have hb₁ := Subtype.coe_ne_coe.2 h₁; have hb₂ := Subtype.coe_ne_coe.2 h₂
        rw [N.pcdReceiver_eq b₁.2 b₂.2 b.2 hb₁ hb₂,
          (splitNetwork N).pcdReceiver_eq (splitBoundaryEquiv N b₁).2 (splitBoundaryEquiv N b₂).2
            (splitBoundaryEquiv N b).2
            (fun heq ↦ h₁ ((splitBoundaryEquiv N).injective (Subtype.ext heq)))
            (fun heq ↦ h₂ ((splitBoundaryEquiv N).injective (Subtype.ext heq))),
          hwl, splitNetwork_route_vertices N h₁, splitNetwork_route_vertices N h₂]
        obtain ⟨i₁, i₂, s, hr₁, hr₂, hcs, hdisj⟩ :=
          N.eq_path_receiverJunction b₁.2 b₂.2 b.2 hb₁ hb₂
        let j := N.receiverJunction b₁.2 b₂.2 b.2 hb₁ hb₂
        have hsuf_eq : (j :: s).map (splitLiftVertex N b₁.1 b₁.2) =
            (j :: s).map (splitLiftVertex N b₂.1 b₂.2) :=
          List.map_congr_left fun _ hv ↦ splitLiftVertex_eq_of_shared_receiver b₁.2 b₂.2 b.2
            hb₁ hb₂ (hr₁ ▸ List.mem_append_right i₁ hv) (hr₂ ▸ List.mem_append_right i₂ hv)
        have hdisj' : List.Disjoint (i₁.map (splitLiftVertex N b₁.1 b₁.2))
            (i₂.map (splitLiftVertex N b₂.1 b₂.2)) := by
          intro _ hz₁ hz₂
          obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.1 hz₁; obtain ⟨x₂, hx₂, heq⟩ := List.mem_map.1 hz₂
          have hx_eq : x₁ = x₂ :=
            (splitProj_splitLiftVertex_of_mem b₁.2 b.2 hb₁
              (hr₁ ▸ List.mem_append_left _ hx₁)).symm.trans
                ((congrArg (splitProj N) heq.symm).trans
                  (splitProj_splitLiftVertex_of_mem b₂.2 b.2 hb₂
                    (hr₂ ▸ List.mem_append_left _ hx₂)))
          exact hdisj hx₁ (hx_eq ▸ hx₂)
        rw [show commonSuffix (splitRouteList N b₁.2 b.2 hb₁) (splitRouteList N b₂.2 b.2 hb₂) =
            (j :: s).map (splitLiftVertex N b₁.1 b₁.2) by
              rw [splitRouteList_def, splitRouteList_def, hr₁, hr₂, List.map_append,
                List.map_append, hsuf_eq]; exact commonSuffix_append_of_disjoint_inits hdisj',
          ← hcs, List.map_map]
        rw [(List.map_congr_left fun x hv ↦ splitProj_splitLiftVertex_of_mem b₁.2 b.2 hb₁
          (hr₁ ▸ List.mem_append_right i₁ hv) :
          (j :: s).map (splitProj N ∘ splitLiftVertex N b₁.1 b₁.2) = (j :: s).map id), List.map_id]

end VertexSplitting

end Papers.arxiv_1804_04574
